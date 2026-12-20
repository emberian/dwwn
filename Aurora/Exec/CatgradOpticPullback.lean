module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.CatgradAssignment
public import Aurora.Exec.CatgradOpticCompiler
public import Aurora.Exec.CatgradWavefrontSsa

set_option autoImplicit false

public section

namespace Aurora.Exec.OpenHypergraph

open Aurora.Prelude

/-! # Evaluating open hypergraphs and their compiled adjoints

The evaluator obtains an order from Kahn layering and checks the schedule as
it computes. Its postcondition gives an equation for *every* CSR row. Hence
a proof about a generated graph can reason locally, with no assumption about
the order in which independent rows are visited.
-/

variable {R : Type} (C : CommRingModel R)

@[expose] def graphOrder (g : DiffGraph R) : Option (List Nat) :=
  if monogamousHypergraphOk g && (hgEdges g).all gateShaped then
    (kahnLayering g).map fun ls => ls.toList.flatMap Array.toList
  else none

/-- Lift the run function to entire rows so that the derivative can look
up the primal values of just the ports it needs. -/
@[expose] def solveGraph (g : DiffGraph R) (x : Array R)
    (run : HgEdge R → List R → List R) : Option (Nat → R) :=
  (graphOrder g).bind fun order =>
    solveHg C.zero run g.w.size g.s.table.toList x.toList
      ((hgEdges g).map fun e => (e, e.2)) order

theorem solveGraph_sound (g : DiffGraph R) (x : Array R)
    (run : HgEdge R → List R → List R) (v : Nat → R)
    (h : solveGraph C g x run = some v) :
    g.s.table.toList.map v = x.toList ∧
      ∀ e ∈ hgEdges g, e.2.2.map v = run e (e.2.1.map v) := by
  obtain ⟨order, _, hv⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hi, he⟩ := solveHg_sound _ _ _ _ _ _ _ _ hv
  exact ⟨hi, fun e hm => he _ (List.mem_map_of_mem hm)⟩

@[expose] def evalWires (g : DiffGraph R) (x : Array R) : Option (Nat → R) :=
  solveGraph C g x (fun e => gate C e.1)

@[expose] def evalHg (g : DiffGraph R) (x : Array R) : Option (Array R) :=
  (evalWires C g x).map fun v => (g.t.table.toList.map v).toArray

theorem evalHg_sound (g : DiffGraph R) (x y : Array R) (h : evalHg C g x = some y) :
    ∃ v : Nat → R, g.s.table.toList.map v = x.toList ∧ g.t.table.toList.map v = y.toList ∧
      ∀ e ∈ hgEdges g, satisfied C v e := by
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hi, he⟩ := solveGraph_sound C g x _ v hv
  exact ⟨v, hi, List.toList_toArray.symm, he⟩

/-- Save only multiplicands across the two passes. The tangent program uses
the original incidence, including all copies and zero-fanout gates. -/
@[expose] def jvpHg (g : DiffGraph R) (x dx : Array R) : Option (Array R) :=
  (evalWires C (forwardGraph g) x).bind fun v =>
    (solveGraph C g dx (fun e => tangentGate C e.1 (e.2.1.map v))).map fun d =>
      (g.t.table.toList.map d).toArray

/-- Emit real CSR graphs over the same gate signature. Non-monogamous,
malformed and cyclic inputs have no compiled optic. -/
@[expose] def compileOptic (g : DiffGraph R) : Option (CompiledOptic Unit R) :=
  if (graphOrder g).isSome && portBalance g then some (opticLegs C g) else none

theorem compileOptic_spec (g : DiffGraph R) (opt : CompiledOptic Unit R)
    (h : compileOptic C g = some opt) :
    opt = opticLegs C g ∧ portBalance g = true ∧
      ∀ e ∈ hgEdges g, gateShaped e = true := by
  unfold compileOptic at h
  split at h
  · rename_i hc
    obtain ⟨ho, hb⟩ := Bool.and_eq_true_iff.mp hc
    refine ⟨(Option.some.inj h).symm, hb, ?_⟩
    unfold graphOrder at ho
    split at ho
    · rename_i hs
      exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp hs).2
    · contradiction
  · contradiction

/-- Decoding a checked graph visits every operation in CSR table order. -/
theorem hgEdges_ops (g : DiffGraph R) (order : List Nat) (ok : graphOrder g = some order) :
    (hgEdges g).map Prod.fst = g.x.toList := by
  have splitLen (ks vs : List Nat) : (splitPorts ks vs).length = ks.length := by
    induction ks generalizing vs with
    | nil => rfl
    | cons k ks ih => rw [splitPorts, List.length_cons, List.length_cons, ih]
  unfold graphOrder at ok
  split at ok
  · rename_i h
    letI : LawfulBEq Nat := {
      rfl := by intro x; exact decide_eq_true (rfl : x = x)
      eq_of_beq := by intro x y h; exact of_decide_eq_true h
    }
    have hv := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
    simp only [hgValid, Bool.and_eq_true, beq_iff_eq] at hv
    apply List.map_fst_zip
    simp only [List.length_zip, portRows, splitLen, Array.length_toList, hv.1.2, hv.2,
      Nat.min_self, Nat.le_refl]
  · contradiction

private theorem saved_length (es : List (HgEdge R))
    (hs : ∀ e ∈ es, gateShaped e = true) :
    (es.flatMap savedSources).length = 2 * (es.map Prod.fst).countP isProduct := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have hw := (gateShaped_sizes e (hs e List.mem_cons_self)).1
    rw [List.flatMap_cons, List.length_append, ih (fun a ha => hs a (List.mem_cons_of_mem _ ha)),
      List.map_cons, List.countP_cons, Nat.add_comm]
    cases he : e.1 with
    | mul =>
      rw [he] at hw
      simp only [savedSources, he, hw, hgInputs, isProduct, ↓reduceIte, Nat.mul_succ]
    | const _ | copy _ | add | scale _ | matVec _ _ _ =>
      simp only [savedSources, he, isProduct, Bool.false_eq_true, ↓reduceIte, List.length_nil,
        Nat.add_zero]

/-- The reverse leg needs exactly two scalar inputs per multiplication,
regardless of matrix size, fan-out or scheduling. -/
theorem optic_residual_count (g : DiffGraph R) (opt : CompiledOptic Unit R)
    (hc : compileOptic C g = some opt) :
    opt.residualCount = 2 * g.x.toList.countP isProduct := by
  obtain ⟨rfl, _, hs⟩ := compileOptic_spec C g opt hc
  have ho : (graphOrder g).isSome = true := by
    unfold compileOptic at hc
    split at hc
    · rename_i h
      exact (Bool.and_eq_true_iff.mp h).1
    · contradiction
  obtain ⟨order, ok⟩ := Option.isSome_iff_exists.mp ho
  rw [← hgEdges_ops g order ok, ← saved_length _ hs]
  exact List.length_map _

theorem optic_linear_zero_residuals (g : DiffGraph R) (opt : CompiledOptic Unit R)
    (h : ∀ op ∈ g.x.toList, op ≠ .mul) (hc : compileOptic C g = some opt) :
    opt.residualCount = 0 := by
  rw [(compileOptic_spec C g opt hc).1]
  simp only [opticLegs, residualPorts, residualSources_linear g h, List.map_nil, List.length_nil]

/-- Extracting a known suffix by following the same push loop as Array.extract. -/
private theorem extract_suffix_loop (ys zs : List R) (acc : Array R) :
    Array.extract.loop (ys ++ zs).toArray zs.length ys.length acc = acc ++ zs.toArray := by
  induction zs generalizing ys acc with
  | nil => rw [List.length_nil, Array.extract_loop_zero]; rfl
  | cons z zs ih =>
    have hi : ys.length < (ys ++ z :: zs).toArray.size := by
      rw [List.size_toArray, List.length_append, List.length_cons]
      exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)
    have hx : (ys ++ z :: zs).toArray[ys.length] = z := by
      rw [List.getElem_toArray, List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
    rw [List.length_cons, Array.extract_loop_succ hi, hx]
    have he := ih (ys ++ [z]) (acc.push z)
    rw [List.append_assoc, List.singleton_append, List.length_append, List.length_singleton] at he
    rw [he]
    apply Array.toList_inj.mp
    simp only [Array.toList_append, Array.toList_push,
      List.append_assoc, List.singleton_append]

private theorem extract_suffix (ys zs : List R) :
    let out := (ys ++ zs).toArray
    out.extract (out.size - zs.length) out.size = zs.toArray := by
  dsimp only
  rw [List.size_toArray, List.length_append, Nat.add_sub_cancel]
  unfold Array.extract
  simp only [List.size_toArray, List.length_append, Nat.min_self]
  change Array.extract.loop _ (ys.length + zs.length - ys.length) _ #[] = _
  rw [Nat.add_sub_cancel_left]
  exact (extract_suffix_loop ys zs #[]).trans Array.empty_append

private theorem reverse_readback (g : DiffGraph R) (v d : Nat → R) (dx dy q gradX : Array R)
    (hb : portBalance g = true) (hs : ∀ e ∈ hgEdges g, gateShaped e = true)
    (hi : g.s.table.toList.map d = dx.toList) (ho : g.t.table.toList.map d = dy.toList)
    (ht : ∀ e ∈ hgEdges g, e.2.2.map d = tangentGate C e.1 (e.2.1.map v) (e.2.1.map d))
    (hv : ∀ w ∈ residualSources g, v (resId g.w.size w) = v w)
    (hr : evalHg C (reverseGraph C g) (((residualPorts g).map v).toArray ++ q) = some gradX) :
    gradX.size = dx.size ∧ hgDot C q.toList dy.toList = hgDot C gradX.toList dx.toList := by
  obtain ⟨u, hu, hx, he⟩ := evalHg_sound C _ _ _ hr
  simp only [reverseGraph, packHg, List.toList_toArray, List.map_append, Array.toList_append] at hu hx
  have hl : ((residualPorts g).map u).length = ((residualPorts g).map v).length := by
    rw [List.length_map, List.length_map]
  have hq := List.append_inj_right hu hl
  have hh := List.map_inj_left.mp (List.append_inj_left hu hl)
  have hres (w : Nat) (hw : w ∈ residualSources g) : u (resId g.w.size w) = v w :=
    (hh _ (List.mem_map_of_mem hw)).trans (hv w hw)
  have hp := reverseGraph_pairing C g v d u hb hs ht hres he
  unfold portPair at hp
  rw [hq, ho, hx, hi] at hp
  refine ⟨?_, hp⟩
  have hz := congrArg List.length hx.symm
  have hz' := congrArg List.length hi
  simp only [List.length_map, Array.length_toList] at hz hz'
  exact hz.trans hz'

/-- Universal adjoint law with the residuals extracted from the actual
forward boundary and the cotangent computed by the ordinary CSR evaluator. -/
theorem optic_vjp_duality (g : DiffGraph R) (opt : CompiledOptic Unit R)
    (x dx q fwdOut dy gradX : Array R)
    (hc : compileOptic C g = some opt) (hf : evalHg C opt.fwd x = some fwdOut)
    (hj : jvpHg C g x dx = some dy) (hq : q.size = dy.size) (_hdx : dx.size = x.size)
    (hr : evalHg C opt.rev ((fwdOut.extract (fwdOut.size - opt.residualCount) fwdOut.size) ++ q) =
      some gradX) :
    gradX.size = dx.size ∧
      (List.range dy.size).foldl (fun acc k => C.add acc (C.mul (q.getD k C.zero)
        (dy.getD k C.zero))) C.zero =
      (List.range dx.size).foldl (fun acc i => C.add acc (C.mul (gradX.getD i C.zero)
        (dx.getD i C.zero))) C.zero := by
  obtain ⟨rfl, hb, hs⟩ := compileOptic_spec C g opt hc
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hf
  unfold jvpHg at hj
  change evalWires C (forwardGraph g) x = some v at hv
  rw [hv, Option.bind_some] at hj
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hj
  have hres := (forwardGraph_sound C g v (solveGraph_sound C (forwardGraph g) x _ v hv).2).2
  obtain ⟨hi, ht⟩ := solveGraph_sound C g dx _ d hd
  dsimp only [opticLegs] at hr
  rw [forwardGraph_outputs, List.map_append] at hr
  have he := extract_suffix (g.t.table.toList.map v) ((residualPorts g).map v)
  simp only [List.length_map] at he
  rw [he] at hr
  obtain ⟨hsize, hp⟩ := reverse_readback C g v d dx (g.t.table.toList.map d).toArray q gradX
    hb hs hi List.toList_toArray.symm ht hres hr
  exact ⟨hsize, by rw [← hgDot_eq_foldl C _ _ hq, ← hgDot_eq_foldl C _ _ hsize, hp]⟩

/-- Linear layers need no residual data from the prover. This excludes
nonzero constant offsets, which would contribute an extra boundary term. -/
theorem gkrLinearHypergraph_pullback_sound (g : DiffGraph R) (opt : CompiledOptic Unit R)
    (x q y gradX : Array R) (hom : ∀ op ∈ g.x.toList, homogeneousGate op = true)
    (hc : compileOptic C g = some opt) (hy : evalHg C g x = some y) (_hq : q.size = y.size)
    (hr : evalHg C opt.rev q = some gradX) :
    opt.residualCount = 0 ∧ gradX.size = x.size ∧
      hgDot C q.toList y.toList = hgDot C gradX.toList x.toList := by
  have lin (op) (ho : op ∈ g.x.toList) : op ≠ .mul := by
    intro eq
    rw [eq] at ho
    exact Bool.false_ne_true (hom .mul ho)
  refine ⟨optic_linear_zero_residuals C g opt lin hc, ?_⟩
  obtain ⟨rfl, hb, hs⟩ := compileOptic_spec C g opt hc
  obtain ⟨d, hi, ho, hd⟩ := evalHg_sound C g x y hy
  have hz := residualSources_linear g lin
  apply reverse_readback C g d d x y q gradX hb hs hi ho
  · intro e he
    rw [tangentGate_linear C _ _ _ (hom _ (hgEdge_mem g e he))]
    exact hd e he
  · rw [hz]
    exact fun _ hw => nomatch hw
  · simp only [residualPorts, hz, List.map_nil]
    change evalHg C (reverseGraph C g) (#[] ++ q) = some gradX
    rw [Array.empty_append]
    exact hr

/-- Concrete implementation of the original CSR contract. -/
@[expose] def auroraOpenHypergraphCsrContract : LockedOpenHypergraphCsrContract where
  ffValid := ffValid
  ffId := ffId
  ffComp := ffComp
  ffComp_assoc := ffComp_assoc
  ffComp_id_left := ffComp_id_left
  ffComp_id_right := ffComp_id_right
  wireFipGrade := wireFipGrade
  monogamousHypergraphOk := monogamousHypergraphOk
  parallelSsa := parallelSsa
  parallelSsa_wavefront_hazard_free := parallelSsa_wavefront_hazard_free
  compileOptic := compileOptic
  evalHg := evalHg
  jvpHg := jvpHg
  optic_linear_zero_residuals := optic_linear_zero_residuals
  optic_vjp_duality := optic_vjp_duality

end Aurora.Exec.OpenHypergraph

end
