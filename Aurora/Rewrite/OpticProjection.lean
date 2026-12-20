module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.OpenHypergraph.Adjoint
public import Aurora.Core.OpenHypergraph.Net
public import Aurora.Rewrite.CutOptimal
public import Aurora.Rewrite.CutLowering

/-!
# Scalar cut views of a graded net

The scalar backend numbers nodes by schedule position. Keep the inverse
lookup during projection, so sparse wire numbers, permutations of the
inputs and repetitions at the output do not change the meaning of a view.
Input names are the original wire IDs. Only single-target arithmetic rows
are projected. In particular pad-bearing nets stay with the optic backend.
-/

set_option backward.match.sparseCases false
public section
namespace Aurora.Rewrite.CutAssign
open Aurora.Prelude Aurora.Core Aurora.Core.Syntax Aurora.Core.OpenHypergraph
open Aurora.Proof.FoldCore Aurora.Rewrite.CutDp

variable {Sig : AlgSig}

namespace ScalarView

abbrev Slots := Array (Option Nat)

@[expose] def resolve (slots : Slots) (w : Nat) : Option Nat := slots.getD w none

/-- Decode the very same polynomial row used by the interpreter. -/
@[expose] def scalar (r : Sig.Regime) (slots : Slots) :
    List (Monomial Sig) → Option (PolNodeOp (Sig.Carrier r))
  | [.lit s c] => if h : s = r then some (.const (h ▸ c)) else none
  | [.lin s c a] => if h : s = r then do
      let i ← resolve slots a
      return .scale (h ▸ c) i
    else none
  | [.route _ a, .route _ b] => do
      let i ← resolve slots a
      let j ← resolve slots b
      return .add i j
  | [.bil s a b] => if s = r then do
      let i ← resolve slots a
      let j ← resolve slots b
      return .mul i j
    else none
  | _ => none

@[expose] def extend {R : Type} (op : PolNodeOp R) (d : PolDag R) : PolDag R :=
  ⟨⟨op,.neg⟩ :: d.nodes, d.outputs⟩

@[expose] def projectEdges (r : Sig.Regime) (os : List Nat) :
    List (HEdge Sig) → Slots → Nat → Option (PolDag (Sig.Carrier r))
  | [], slots, _ => do
    let outputs ← os.mapM (resolve slots)
    return ⟨[], outputs⟩
  | e :: es, slots, n => do
    let some [(t, ms)] := rows e | none
    let op ← scalar r slots ms
    let tail ← projectEdges r os es (slots.setIfInBounds t (some n)) (n+1)
    return extend op tail

@[expose] def projectInputs (r : Sig.Regime) (os : List Nat) (es : List (HEdge Sig)) :
    List Nat → Slots → Nat → Option (PolDag (Sig.Carrier r))
  | [], slots, n => projectEdges r os es slots n
  | i :: is, slots, n => do
    let tail ← projectInputs r os es is (slots.setIfInBounds i (some n)) (n+1)
    return extend (.input i) tail

variable {R : Type}

private def Tracks (slots : Slots) (vs : Array R) (v : Nat → R) : Prop :=
  ∀ w i, resolve slots w = some i → vs[i]? = some (v w)

private theorem blank (n : Nat) (v : Nat → R) :
    Tracks (Array.replicate n none) #[] v := by
  intro w i h
  by_cases hw : w < n <;> simp [resolve, Array.getD, hw] at h

private theorem read {slots : Slots} {vs : Array R} {v : Nat → R}
    (track : Tracks slots vs v) {w i : Nat} (h : resolve slots w = some i) (z : R) :
    vs.getD i z = v w := by
  rw [Array.getD_eq_getD_getElem?, track w i h]
  rfl

private theorem push {slots : Slots} {vs : Array R} {v : Nat → R}
    (track : Tracks slots vs v) (t : Nat) (y : R) :
    Tracks (slots.setIfInBounds t (some vs.size)) (vs.push y)
      (fun w => if w = t then y else v w) := by
  intro w i h
  by_cases eq : w = t
  · subst w
    by_cases ht : t < slots.size
    · simp only [resolve, Array.getD_eq_getD_getElem?,
        Array.getElem?_setIfInBounds_self_of_lt ht, Option.getD_some, Option.some.injEq] at h
      simp only [← h, Array.getElem?_push_size, ↓reduceIte]
    · simp [resolve, Array.getD, Array.size_setIfInBounds, ht] at h
  · simp only [resolve, Array.getD_eq_getD_getElem?,
      Array.getElem?_setIfInBounds_ne (Ne.symm eq)] at h
    have prior := track w i (by simpa only [resolve, Array.getD_eq_getD_getElem?] using h)
    have ne := Nat.ne_of_lt (Array.getElem?_eq_some_iff.mp prior).choose
    simp only [Array.getElem?_push, ne, prior, eq, ↓reduceIte]

private theorem tracks_witnessed :
    Tracks #[some 1, some 0] #[5,7] (fun w => if w = 0 then 7 else if w = 1 then 5 else (0 : Nat)) :=
  push (push (blank 2 (fun _ => 0)) 1 5) 0 7

variable {r : Sig.Regime}

private theorem scalar_eval (env : RegimeAssign Sig r) (g : Nat → Bool)
    {slots : Slots} {vs : Array (Sig.Carrier r)} {v : RegimeAssign Sig r}
    (track : Tracks slots vs v) {ms : List (Monomial Sig)} {op : PolNodeOp (Sig.Carrier r)}
    (h : scalar r slots ms = some op) :
    evalNodeOp (Sig.ring r) env g (fun i => vs.getD i (Sig.ring r).zero) op =
      ms.foldr (fun m z => (Sig.ring r).add (m.value r v) z) (Sig.ring r).zero := by
  unfold scalar at h
  split at h
  · split at h
    · rename_i eq
      cases h
      simp [evalNodeOp, Monomial.value, eq, (Sig.ring r).add_zero]
    · contradiction
  · split at h
    · rename_i eq
      obtain ⟨i, hi, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      simp [evalNodeOp, Monomial.value, eq, read track hi, (Sig.ring r).add_zero]
    · contradiction
  · obtain ⟨i, hi, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨j, hj, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp [evalNodeOp, Monomial.value, read track hi, read track hj, (Sig.ring r).add_zero]
  · split at h
    · rename_i eq
      obtain ⟨i, hi, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨j, hj, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      simp [evalNodeOp, Monomial.value, eq, read track hi, read track hj, (Sig.ring r).add_zero]
    · contradiction
  · contradiction

private theorem roots {slots : Slots} {vs : Array R} {v : Nat → R}
    (track : Tracks slots vs v) (z : R) (os is : List Nat)
    (ok : os.mapM (resolve slots) = some is) :
    is.map (fun i => vs.getD i z) = os.map v := by
  induction os generalizing is with
  | nil => cases ok; rfl
  | cons w ws ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨i, hi, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail, ht, ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    rw [List.map_cons, read track hi, ih tail ht, List.map_cons]

private theorem edges_eval (r : Sig.Regime) (env : RegimeAssign Sig r) (g : Nat → Bool)
    (os : List Nat) (es : List (HEdge Sig)) (slots : Slots) (vs : Array (Sig.Carrier r))
    (v : RegimeAssign Sig r) (track : Tracks slots vs v) (d : PolDag (Sig.Carrier r))
    (ok : projectEdges r os es slots vs.size = some d) :
    ∃ u, es.foldlM (step r) v = some u ∧
      d.outputs.map (fun i => (evalDagArray (Sig.ring r) env g vs d.nodes).getD i
        (Sig.ring r).zero) = os.map u := by
  induction es generalizing slots vs v d with
  | nil =>
    rw [projectEdges] at ok
    obtain ⟨is, hi, ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    exact ⟨v, rfl, roots track _ os is hi⟩
  | cons e es ih =>
    rw [projectEdges] at ok
    split at ok
    · rename_i t ms hr
      obtain ⟨op, hop, ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨tail, ht, ok⟩ := Option.bind_eq_some_iff.mp ok
      cases ok
      let y := evalNodeOp (Sig.ring r) env g (fun i => vs.getD i (Sig.ring r).zero) op
      obtain ⟨u, hu, out⟩ := ih _ (vs.push y) _ (push track t y) tail
        (by rw [Array.size_push]; exact ht)
      refine ⟨u, ?_, out⟩
      have first : step r v e = some (fun w => if w = t then y else v w) := by
        unfold y
        rw [scalar_eval env g track hop, step, hr]
        rfl
      rw [List.foldlM_cons, first]
      exact hu
    · contradiction

private theorem inputs_eval (r : Sig.Regime) (env : RegimeAssign Sig r) (g : Nat → Bool)
    (os : List Nat) (es : List (HEdge Sig)) (ins : List Nat)
    (slots : Slots) (vs : Array (Sig.Carrier r)) (track : Tracks slots vs env)
    (d : PolDag (Sig.Carrier r)) (ok : projectInputs r os es ins slots vs.size = some d) :
    ∃ u, es.foldlM (step r) env = some u ∧
      d.outputs.map (fun i => (evalDagArray (Sig.ring r) env g vs d.nodes).getD i
        (Sig.ring r).zero) = os.map u := by
  induction ins generalizing slots vs d with
  | nil => exact edges_eval r env g os es slots vs env track d ok
  | cons i ins ih =>
    rw [projectInputs] at ok
    obtain ⟨tail, ht, ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    have next := push track i (env i)
    have same : (fun w => if w = i then env i else env w) = env := by
      funext w
      split
      · subst w; rfl
      · rfl
    rw [same] at next
    exact ih _ _ next tail (by rw [Array.size_push]; exact ht)

end ScalarView

open ScalarView

/-- The polarized view starts with no forced cuts. -/
@[expose] def projectOpticDag (r : Sig.Regime) (net : HNet Sig) :
    Option (PolDag (Sig.Carrier r)) :=
  if wfGraded (toHg net) && net.padInputs.isEmpty then
    projectInputs r net.outputs net.edges net.inputs (Array.replicate net.wires.length none) 0
  else none

theorem projectOpticDag_eval (r : Sig.Regime) (net : HNet Sig) (d : PolDag (Sig.Carrier r))
    (ok : projectOpticDag r net = some d) (x : List (Sig.Carrier r))
    (len : x.length = net.inputs.length) (g : Nat → Bool) :
    ∃ u, evalRegime r net x = some u ∧
      evalPolDag (Sig.ring r) (scatter (Sig.ring r) net.inputs x) g d = net.outputs.map u := by
  unfold projectOpticDag at ok
  split at ok
  · rw [evalRegime, ite_eq_left len]
    exact inputs_eval r (scatter (Sig.ring r) net.inputs x) g net.outputs net.edges net.inputs
      _ #[] (blank net.wires.length _) d ok
  · contradiction

/-- Scalar backend planning, including its optional output-commitment policy.
Unlike the optic objective this price excludes residual storage. -/
@[expose] def searchProjectedCuts (r : Sig.Regime) (net : HNet Sig) (cap width : Nat)
    (force : Bool) (spec : ProofBackendSpec) : Option (PolDag (Sig.Carrier r) × Nat) := do
  let d ← projectOpticDag r net
  let (m, peak) ← (searchMinBackendCostCuts d cap width force spec).summary?
  return (applyCutMask d m, peak)

theorem searchProjectedCuts_optimal (r : Sig.Regime) (net : HNet Sig) (cap width : Nat)
    (force : Bool) (spec : ProofBackendSpec) (after : PolDag (Sig.Carrier r)) (peak : Nat)
    (ok : searchProjectedCuts r net cap width force spec = some (after, peak)) :
    ∃ d mask, projectOpticDag r net = some d ∧ after = applyCutMask d mask ∧ peak ≤ width ∧
      checkCutFeasible d after ⟨mask, cap⟩ = true ∧
      (∀ other, checkCutFeasible d (applyCutMask d other) ⟨other, cap⟩ = true →
        outputsCovered force d.outputs other = true →
        dagBackendCost spec after ≤ dagBackendCost spec (applyCutMask d other)) ∧
      ∀ x : List (Sig.Carrier r), x.length = net.inputs.length → ∀ g,
        ∃ u, evalRegime r net x = some u ∧
          evalPolDag (Sig.ring r) (scatter (Sig.ring r) net.inputs x) g after = net.outputs.map u := by
  unfold searchProjectedCuts at ok
  obtain ⟨d, proj, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨mask, k⟩, found, ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  refine ⟨d, mask, proj, rfl, (CutSearchResult.provenance _ found).2,
    (searchMinBackendCostCuts_checked width found).1,
    searchMinBackendCostCuts_optimal d cap width force spec mask _ found, ?_⟩
  intro x len g
  rw [evalPolDag_of_erasePol_eq (Sig.ring r) (erasePol_applyCutMask d mask).symm]
  exact projectOpticDag_eval r net d proj x len g

/-- The selected graph can be sent directly to the existing Core emitter.
Every input array induces an environment keyed by original wire ID. -/
theorem searchProjectedCuts_core (r : Sig.Regime) (net : HNet Sig) (cap width : Nat)
    (force : Bool) (spec : ProofBackendSpec) (after : PolDag (Sig.Carrier r)) (peak phase : Nat)
    (ok : searchProjectedCuts r net cap width force spec = some (after, peak)) :
    let mask := polMaskOfDag after
    let term := lowerCutAssign Sig r phase after ⟨mask, cap⟩
    (costStaticCircuit term).committedCells = mask.countP id ∧
    ∀ x : List (Sig.Carrier r), x.length = net.inputs.length → ∀ guard st,
      ∃ u, evalRegime r net x = some u ∧
        (outcomeVal (evalSem (Lower.inputs Sig r (Lower.ports after.nodes)
          (scatter (Sig.ring r) net.inputs x) guard) .nil st term).1).map
          (Lower.unpack Sig r after.outputs) = some (net.outputs.map u) := by
  obtain ⟨d, mask, proj, _, _, checked, _, _⟩ :=
    searchProjectedCuts_optimal r net cap width force spec after peak ok
  have hm : mask = polMaskOfDag after :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2
  rw [hm] at checked
  obtain ⟨cells, run⟩ := checkCutFeasible_lower_sound Sig r phase d after _ checked
  refine ⟨cells, ?_⟩
  intro x len guard st
  obtain ⟨u, hu, eq⟩ := projectOpticDag_eval r net d proj x len guard
  exact ⟨u, hu, (run _ guard st).trans (congrArg some eq)⟩

end Aurora.Rewrite.CutAssign
end
