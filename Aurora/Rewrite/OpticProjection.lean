module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.OpenHypergraph.Adjoint
public import Aurora.Core.OpenHypergraph.Net
public import Aurora.Rewrite.CutOptimal
public import Aurora.Rewrite.CutLowering
import all Aurora.Core.OpenHypergraph.Net
import all Aurora.Core.OpenHypergraph.Basic
import all Aurora.Core.Syntax
import all Aurora.Core.ModesAndGrades

/-!
# Scalar cut views of a graded net

The scalar backend numbers nodes by schedule position. Keep the inverse
lookup during projection, so sparse wire numbers, permutations of the
inputs and repetitions at the output do not change the meaning of a view.
Input names are the original wire IDs. A guarded projection keeps external
Boolean ports distinct from the arithmetic inputs and specializes gamma
edges to the selected arm for comparison with the polynomial interpreter.
Pad-bearing nets stay with the optic backend.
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

/-- Only Boolean input ports may drive a selector. An arithmetic wire
with the same numeric value does not determine the branch. -/
@[expose] def guardPorts (net : HNet Sig) : Array Bool :=
  let decls := net.wires.toArray
  net.inputs.foldl (fun (flags : Array Bool) (k : Nat) =>
    match (decls[k]? : Option (WireDecl Sig)) with
    | some ⟨.bool,_,_⟩ => flags.setIfInBounds k true
    | _ => flags) (Array.replicate decls.size false)

/-- The scalar vector excludes Boolean ports. The arithmetic SSA indices
are reconstructed by the same inverse table used for every other input. -/
@[expose] def dataPorts (ports : Option (Array Bool)) (ins : List Nat) : List Nat :=
  match ports with
  | none => ins
  | some bits => ins.filter fun k => !bits.getD k false

/-- A guarded gamma has the ordered inputs [selector, then, else] and one
target. Malformed edges fall through to rows, which rejects gammaSec. -/
@[expose] def gamma? (r : Sig.Regime) (ports : Option (Array Bool)) (e : HEdge Sig) :
    Option (Nat × Nat × Nat × Nat) :=
  match ports with
  | none => none
  | some bits =>
    match e with
    | ⟨.gammaSec s,[k,i,j],[t]⟩ =>
      if s = r ∧ bits.getD k false = true then some (k,i,j,t) else none
    | _ => none

/-- Supply a Boolean valuation before calling the ordinary row evaluator.
The selected branch has unit coefficient in the caller's regime. -/
@[expose] def specialize (r : Sig.Regime) (ports : Option (Array Bool)) (g : Nat → Bool)
    (e : HEdge Sig) : HEdge Sig :=
  match gamma? r ports e with
  | some (k,i,j,t) => ⟨.scale r (Sig.ring r).one,[if g k then i else j],[t]⟩
  | none => e

/-- Decode the very same polynomial row used by the interpreter. -/
@[expose] def scalarRow (r : Sig.Regime) (slots : Slots) :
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

/-- Decode one edge. Both operands must exist even when one will be
unused by a particular specialization. -/
@[expose] def scalar (r : Sig.Regime) (ports : Option (Array Bool)) (slots : Slots)
    (e : HEdge Sig) : Option (Nat × PolNodeOp (Sig.Carrier r)) := do
  match gamma? r ports e with
  | some (k,i,j,t) => return (t, .mux k (← resolve slots i) (← resolve slots j))
  | none =>
    let some [(t,ms)] := rows e | none
    return (t, ← scalarRow r slots ms)

@[expose] def extend {R : Type} (op : PolNodeOp R) (d : PolDag R) : PolDag R :=
  ⟨⟨op,.neg⟩ :: d.nodes, d.outputs⟩

@[expose] def projectEdges (r : Sig.Regime) (ports : Option (Array Bool)) (os : List Nat) :
    List (HEdge Sig) → Slots → Nat → Option (PolDag (Sig.Carrier r))
  | [], slots, _ => do
    let outputs ← os.mapM (resolve slots)
    return ⟨[], outputs⟩
  | e :: es, slots, n => do
    let (t,op) ← scalar r ports slots e
    let tail ← projectEdges r ports os es (slots.setIfInBounds t (some n)) (n+1)
    return extend op tail

@[expose] def projectInputs (r : Sig.Regime) (ports : Option (Array Bool)) (os : List Nat) (es : List (HEdge Sig)) :
    List Nat → Slots → Nat → Option (PolDag (Sig.Carrier r))
  | [], slots, n => projectEdges r ports os es slots n
  | i :: is, slots, n => do
    let tail ← projectInputs r ports os es is (slots.setIfInBounds i (some n)) (n+1)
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

private theorem scalarRow_eval (env : RegimeAssign Sig r) (g : Nat → Bool)
    {slots : Slots} {vs : Array (Sig.Carrier r)} {v : RegimeAssign Sig r}
    (track : Tracks slots vs v) {ms : List (Monomial Sig)} {op : PolNodeOp (Sig.Carrier r)}
    (h : scalarRow r slots ms = some op) :
    evalNodeOp (Sig.ring r) env g (fun i => vs.getD i (Sig.ring r).zero) op =
      ms.foldr (fun m z => (Sig.ring r).add (m.value r v) z) (Sig.ring r).zero := by
  unfold scalarRow at h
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

private theorem scalar_eval (env : RegimeAssign Sig r) (g : Nat → Bool)
    {slots : Slots} {vs : Array (Sig.Carrier r)} {v : RegimeAssign Sig r}
    (track : Tracks slots vs v) {ports : Option (Array Bool)} {e : HEdge Sig}
    {t : Nat} {op : PolNodeOp (Sig.Carrier r)} (h : scalar r ports slots e = some (t,op)) :
    let y := evalNodeOp (Sig.ring r) env g (fun i => vs.getD i (Sig.ring r).zero) op
    step r v (specialize r ports g e) = some (fun w => if w = t then y else v w) := by
  unfold scalar at h
  unfold specialize
  cases sel : gamma? r ports e with
  | some a =>
    obtain ⟨k,i,j,u⟩ := a
    rw [sel] at h
    obtain ⟨x, hi, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, hj, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    cases branch : g k <;>
      simp only [step, rows_scale, Bind.bind, Option.bind, Pure.pure, List.foldl_cons, List.foldl_nil,
        List.foldr_cons, List.foldr_nil, Monomial.value, ↓reduceDIte, (Sig.ring r).one_mul,
        (Sig.ring r).add_zero, evalNodeOp, branch, Bool.false_eq_true, ↓reduceIte,
        read track hi, read track hj] <;> rfl
  | none =>
    rw [sel] at h
    dsimp only at h ⊢
    split at h
    · rename_i u ms hr
      obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      rw [scalarRow_eval env g track hp, step, hr]
      rfl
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

private theorem edges_eval (r : Sig.Regime) (ports : Option (Array Bool)) (env : RegimeAssign Sig r) (g : Nat → Bool)
    (os : List Nat) (es : List (HEdge Sig)) (slots : Slots) (vs : Array (Sig.Carrier r))
    (v : RegimeAssign Sig r) (track : Tracks slots vs v) (d : PolDag (Sig.Carrier r))
    (ok : projectEdges r ports os es slots vs.size = some d) :
    ∃ u, (es.map (specialize r ports g)).foldlM (step r) v = some u ∧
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
    obtain ⟨⟨t,op⟩, hop, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail, ht, ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    let y := evalNodeOp (Sig.ring r) env g (fun i => vs.getD i (Sig.ring r).zero) op
    obtain ⟨u, hu, out⟩ := ih _ (vs.push y) _ (push track t y) tail
      (by rw [Array.size_push]; exact ht)
    refine ⟨u, ?_, out⟩
    rw [List.map_cons, List.foldlM_cons, scalar_eval env g track hop]
    exact hu

private theorem inputs_eval (r : Sig.Regime) (ports : Option (Array Bool)) (env : RegimeAssign Sig r) (g : Nat → Bool)
    (os : List Nat) (es : List (HEdge Sig)) (ins : List Nat)
    (slots : Slots) (vs : Array (Sig.Carrier r)) (track : Tracks slots vs env)
    (d : PolDag (Sig.Carrier r)) (ok : projectInputs r ports os es ins slots vs.size = some d) :
    ∃ u, (es.map (specialize r ports g)).foldlM (step r) env = some u ∧
      d.outputs.map (fun i => (evalDagArray (Sig.ring r) env g vs d.nodes).getD i
        (Sig.ring r).zero) = os.map u := by
  induction ins generalizing slots vs d with
  | nil => exact edges_eval r ports env g os es slots vs env track d ok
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

/-- Expose muxes when the client supplies selector ports. The ordinary
polynomial optic backend has no Boolean input vector. -/
@[expose] def projectOpticDag (r : Sig.Regime) (net : HNet Sig) (guarded : Bool := false) :
    Option (PolDag (Sig.Carrier r)) :=
  if wfGraded (toHg net) && net.padInputs.isEmpty then
    let ports := if guarded then some (guardPorts net) else none
    projectInputs r ports net.outputs net.edges (dataPorts ports net.inputs)
      (Array.replicate net.wires.length none) 0
  else none

/-- Specialization removes only Boolean inputs from the arithmetic input
vector. The original wire numbering and output order stay fixed. -/
@[expose] def specializeOptic (r : Sig.Regime) (net : HNet Sig) (g : Nat → Bool) : HNet Sig :=
  let ports := some (guardPorts net)
  {net with inputs := dataPorts ports net.inputs, edges := net.edges.map (specialize r ports g)}

/-- Every supplied Boolean environment agrees with the polynomial
interpreter after substituting its actual branch choices. -/
theorem projectOpticDag_guarded (r : Sig.Regime) (net : HNet Sig) (d : PolDag (Sig.Carrier r))
    (ok : projectOpticDag r net true = some d) (g : Nat → Bool) (x : List (Sig.Carrier r))
    (len : x.length = (specializeOptic r net g).inputs.length) :
    ∃ u, evalRegime r (specializeOptic r net g) x = some u ∧
      evalPolDag (Sig.ring r) (scatter (Sig.ring r) (specializeOptic r net g).inputs x) g d =
        net.outputs.map u := by
  unfold projectOpticDag at ok
  split at ok
  · rw [evalRegime, ite_eq_left len]
    exact inputs_eval r (some (guardPorts net)) _ g _ _ _
      _ #[] (blank net.wires.length _) d ok
  · contradiction

theorem projectOpticDag_eval (r : Sig.Regime) (net : HNet Sig) (d : PolDag (Sig.Carrier r))
    (ok : projectOpticDag r net = some d) (x : List (Sig.Carrier r))
    (len : x.length = net.inputs.length) (g : Nat → Bool) :
    ∃ u, evalRegime r net x = some u ∧
      evalPolDag (Sig.ring r) (scatter (Sig.ring r) net.inputs x) g d = net.outputs.map u := by
  unfold projectOpticDag at ok
  split at ok
  · rw [evalRegime, ite_eq_left len]
    have id' : specialize r none g = id := rfl
    have out := inputs_eval r none (scatter (Sig.ring r) net.inputs x) g net.outputs net.edges
      net.inputs _ #[] (blank net.wires.length _) d ok
    rw [id', List.map_id] at out
    exact out
  · contradiction

/-- Scalar backend planning, including its optional output-commitment policy.
Unlike the optic objective this price excludes residual storage. -/
@[expose] def searchProjectedCuts (r : Sig.Regime) (net : HNet Sig) (cap width : Nat)
    (force : Bool) (spec : ProofBackendSpec) (guarded : Bool := false) :
    Option (PolDag (Sig.Carrier r) × Nat) := do
  let d ← projectOpticDag r net guarded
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

/-- The guarded path plans the unspecialized scalar graph once. Supplying
a Boolean environment to the generated Core program produces exactly the
selected polynomial net's outputs on the corresponding arithmetic inputs.
The algebraic label is explicit. The externally supplied Boolean valuation
is an input to this specialization, which makes no secrecy claim about it. -/
theorem searchProjectedCuts_guarded (r : Sig.Regime) (net : HNet Sig) (cap width : Nat)
    (label : SecrecyLabel) (force : Bool) (spec : ProofBackendSpec) (after : PolDag (Sig.Carrier r)) (peak phase : Nat)
    (ok : searchProjectedCuts r net cap width force spec true = some (after, peak)) :
    let mask := polMaskOfDag after
    let term := lowerCutAssignAt Sig r label phase after ⟨mask, cap⟩
    (costStaticCircuit term).committedCells = mask.countP id ∧
    ∀ (g : Nat → Bool) (x : List (Sig.Carrier r)), x.length = (specializeOptic r net g).inputs.length →
      ∀ st, ∃ u, evalRegime r (specializeOptic r net g) x = some u ∧
        (outcomeVal (evalSem (Lower.inputsAt Sig r label (Lower.ports after.nodes)
          (scatter (Sig.ring r) (specializeOptic r net g).inputs x) g) .nil st term).1).map
          (Lower.unpack Sig r after.outputs) = some (net.outputs.map u) := by
  unfold searchProjectedCuts at ok
  obtain ⟨d, proj, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨mask, k⟩, found, ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  have checked := (searchMinBackendCostCuts_checked width found).1
  have hm : mask = polMaskOfDag (applyCutMask d mask) :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2
  let after := applyCutMask d mask
  have valid : checkCutFeasible d after ⟨polMaskOfDag after,cap⟩ = true :=
    congrArg (fun m => checkCutFeasible d after ⟨m,cap⟩) hm |>.symm.trans checked
  obtain ⟨_, _, _, cells, run⟩ :=
    lowerCutAssign?_sound (checkCutFeasible_lower_checked Sig r label phase d after _ valid)
  refine ⟨cells, ?_⟩
  intro g x len st
  obtain ⟨u,hu,eq⟩ := projectOpticDag_guarded r net d proj g x len
  have preserved := (checkCutFeasible_sound (Sig.ring r) d after _ valid).1
    (scatter (Sig.ring r) (specializeOptic r net g).inputs x) g
  exact ⟨u,hu,(run _ g st).trans (congrArg some (preserved.trans eq))⟩

/-- A hidden selector on a nonzero wire, with the input permutation
[2,1,0]. The two data arms resolve to slots 1 and 0 respectively. -/
theorem gamma_projection_witness :
    let net : HNet stdAlgSig :=
      ⟨[⟨.alg .intRing,.omega,.hid⟩,⟨.bool,.omega,.hid⟩,⟨.alg .intRing,.omega,.hid⟩,
        ⟨.alg .intRing,.omega,.hid⟩],
       [⟨.gammaSec .intRing,[1,0,2],[3]⟩], [2,1,0], [], [3]⟩
    let d : PolDag Int := ⟨[⟨.input 2,.neg⟩,⟨.input 0,.neg⟩,⟨.mux 1 1 0,.neg⟩],[2]⟩
    projectOpticDag (Sig := stdAlgSig) .intRing net true = some d ∧
      searchProjectedCuts (Sig := stdAlgSig) .intRing net 2 6 true defaultBinPcsSpec true =
        some (applyCutMask d [false,false,true],0) ∧
      ∀ g : Nat → Bool, evalPolDag (R := Int) (stdAlgSig.ring .intRing) (fun i => if i = 0 then 17 else 23) g d =
        [if g 1 then 17 else 23] := by
  intro net d
  refine ⟨?_, ?_, fun _ => rfl⟩ <;>
    simp only [searchProjectedCuts, projectOpticDag, wfGraded, ofHg_toHg] <;> rfl

end Aurora.Rewrite.CutAssign
end
