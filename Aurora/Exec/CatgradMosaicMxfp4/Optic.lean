module
/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.CatgradTiledOptic
public import Aurora.Exec.CatgradMosaicMxfp4.Dot

set_option autoImplicit false

public section

namespace Aurora.Exec.CatgradMosaicMxfp4

open Aurora.Prelude Aurora.Exec.OpenHypergraph

/-! ## A tiled pullback for both arguments of a contraction

At a fixed primal pair (x,w), two independent matrix rows compute the
partial differentials w·dx and x·dw. On (x,w) either row gives the primal
dot. Seeding both reverse inputs with q pulls back through the sum of
the differentials. No scalar multiplication tape is needed.
The coordinates are the exact scaled lanes before the final rounding.
-/

variable {R : Type}

structure DotPullback (R : Type) where
  value : R
  gradX : Array R
  gradW : Array R
  deriving DecidableEq, Repr, Inhabited

/-- Two independent rows on disjoint source and target ports. -/
@[expose] def dotGraph (x w : Array R) : DiffGraph R :=
  let a := List.range w.size
  let b := (List.range x.size).map (w.size + ·)
  let t := w.size + x.size
  packHg (t + 2) (a ++ b) [t, t+1]
    [(.matVec 1 w.size w, a, [t]), (.matVec 1 x.size x, b, [t+1])]

variable (C : CommRingModel R)

/-- Both legs use consuming SSA. The readiness checks inspect shapes only. -/
@[expose] def tiledDot (tile : Nat) (x w : Array R) (q : R) : Option (DotPullback R) :=
  let g := dotGraph x w
  if 0 < tile ∧ x.size = w.size ∧ scheduleReady g = true then
    (compileOptic C g).bind fun opt =>
      if scheduleReady opt.rev then
        (evalSsaMimd (runGateSsa C) tile g (x ++ w)).bind fun y =>
          (evalSsaMimd (runGateSsa C) tile opt.rev #[q, q]).map fun grad =>
            ⟨y.getD 1 C.zero, (grad.toList.take x.size).toArray, (grad.toList.drop x.size).toArray⟩
      else none
  else none

/-- The same two returned vectors must work for every simultaneous perturbation. -/
@[expose] def DotAdjoint (x w : Array R) (q : R) (out : DotPullback R) : Prop :=
  x.size = w.size ∧ out.gradX.size = x.size ∧ out.gradW.size = w.size ∧
  (∃ opt, compileOptic C (dotGraph x w) = some opt ∧ opt.residualCount = 0) ∧
  ∀ dx dw : Array R, dx.size = x.size → dw.size = w.size →
    C.mul q (C.add (hgDot C w.toList dx.toList) (hgDot C x.toList dw.toList)) =
      C.add (hgDot C out.gradX.toList dx.toList) (hgDot C out.gradW.toList dw.toList)

private theorem dotRow_gate (w d : Array R) (size : d.size = w.size) :
    gate C (.matVec 1 w.size w) d.toList = [hgDot C w.toList d.toList] := by
  change [((List.range w.size).map fun j =>
    C.mul (w.getD (0 * w.size + j) C.zero) (d.toList.toArray.getD j C.zero)).foldr C.add C.zero] = _
  rw [Array.toArray_toList, hgDot]
  apply congrArg (fun zs : List R => [zs.foldr C.add C.zero])
  refine List.ext_getElem (by simp only [List.length_map, List.length_range, List.length_zipWith,
    Array.length_toList, size, Nat.min_self]) ?_
  intro i hi _
  have hw : i < w.size := by simpa only [List.length_map, List.length_range] using hi
  have hd : i < d.size := by rw [size]; exact hw
  simp only [List.getElem_map, List.getElem_range, List.getElem_zipWith, Array.getElem_toList,
    Nat.zero_mul, Nat.zero_add, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hw,
    Array.getElem?_eq_getElem hd, Option.getD_some]

private theorem dotGraph_eval (x w dx dw : Array R) (hx : dx.size = w.size)
    (hw : dw.size = x.size) (ready : scheduleReady (dotGraph x w) = true) :
    evalHg C (dotGraph x w) (dx ++ dw) =
      some #[hgDot C w.toList dx.toList, hgDot C x.toList dw.toList] := by
  obtain ⟨y, hy⟩ := scheduleReady_total C (dotGraph x w) (dx ++ dw) ready
    (by simp only [dotGraph, packHg, Array.size_append, List.size_toArray, List.length_append,
      List.length_map, List.length_range, hx, hw])
  obtain ⟨v, hi, ho, he⟩ := evalHg_sound C _ _ _ hy
  simp only [dotGraph, packHg, List.toList_toArray, List.map_append, Array.toList_append] at hi ho
  have len : ((List.range w.size).map v).length = dx.toList.length := by
    rw [List.length_map, List.length_range, Array.length_toList, hx]
  have left := List.append_inj_left hi len
  have right := List.append_inj_right hi len
  rw [dotGraph, hgEdges_pack] at he
  have ha := he _ List.mem_cons_self
  have hb := he _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [satisfied, left, dotRow_gate C w dx hx] at ha
  simp only [satisfied, right, dotRow_gate C x dw hw] at hb
  rw [hy]
  apply congrArg some
  apply Array.toList_inj.mp
  rw [← ho]
  change [v (w.size + x.size), v (w.size + x.size + 1)] =
    [hgDot C w.toList dx.toList, hgDot C x.toList dw.toList]
  rw [(List.cons.inj ha).1, (List.cons.inj hb).1]

private theorem dotGraph_linear (x w : Array R) :
    ∀ op ∈ (dotGraph x w).x.toList, homogeneousGate op = true := by
  intro op ho
  simp only [dotGraph, packHg, List.toList_toArray, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl <;> rfl

/-- Acceptance pins the primal and the full bilinear VJP. Shape-only readiness
gives a reference run for each tangent without replaying the arithmetic. -/
theorem tiledDot_sound (tile : Nat) (x w : Array R) (q : R) (out : DotPullback R)
    (ok : tiledDot C tile x w q = some out) :
    out.value = hgDot C x.toList w.toList ∧ DotAdjoint C x w q out := by
  dsimp only [tiledDot] at ok
  split at ok
  case isFalse => contradiction
  next h =>
    obtain ⟨ht, size, ready⟩ := h
    obtain ⟨opt, hc, h⟩ := Option.bind_eq_some_iff.mp ok
    split at h
    case isFalse => contradiction
    next rev =>
      obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨grad, hr, rfl⟩ := Option.map_eq_some_iff.mp h
      have primal := dotGraph_eval C x w x w size size.symm ready
      have fwd := evalSsaMimd_eq_evalHg C tile _ _ _ _ ht hy primal
      obtain ⟨hz, hg, _⟩ := gkrTiled_pullback_sound C tile _ opt _ #[q, q] _ grad ht
        (dotGraph_linear x w) hc rev primal rfl hr
      rw [Array.size_append] at hg
      have len : (grad.toList.take x.size).length = x.size := by
        rw [List.length_take, Array.length_toList, hg, Nat.min_eq_left (Nat.le_add_right ..)]
      refine ⟨?_, size, ?_, ?_, ⟨opt, hc, hz⟩, ?_⟩
      · rw [fwd] <;> rfl
      · simpa only [List.size_toArray] using len
      · simp only [List.size_toArray, List.length_drop, Array.length_toList, hg,
          Nat.add_sub_cancel_left]
      intro dx dw hdx hdw
      have tangent := dotGraph_eval C x w dx dw (hdx.trans size) (hdw.trans size.symm) ready
      have dual := (gkrTiled_pullback_sound C tile _ opt _ #[q, q] _ grad ht
        (dotGraph_linear x w) hc rev tangent rfl hr).2.2
      change C.add (C.mul q (hgDot C w.toList dx.toList))
        (C.add (C.mul q (hgDot C x.toList dw.toList)) C.zero) =
        hgDot C grad.toList (dx ++ dw).toList at dual
      rw [C.add_zero, ← C.left_distrib, Array.toList_append] at dual
      have parts := hgDot_append C (grad.toList.take x.size) dx.toList
        (grad.toList.drop x.size) dw.toList (by rw [len, Array.length_toList, hdx])
      rw [List.take_append_drop] at parts
      simpa only [List.toList_toArray] using dual.trans parts

private theorem dot_zero_right (xs : List R) (n : Nat) :
    hgDot C xs (List.replicate n C.zero) = C.zero := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [List.replicate_succ]
      change C.add (C.mul x C.zero) (hgDot C xs (List.replicate n C.zero)) = C.zero
      rw [C.mul_zero, C.zero_add, ih]

private theorem dot_covector_unique (q : R) (xs gs : List R) (size : gs.length = xs.length)
    (pair : ∀ d : List R, d.length = xs.length → C.mul q (hgDot C xs d) = hgDot C gs d) :
    gs = xs.map (C.mul q) := by
  induction xs generalizing gs with
  | nil => exact List.length_eq_zero_iff.mp size
  | cons x xs ih =>
    cases gs with
    | nil => contradiction
    | cons g gs =>
      have head := pair (C.one :: List.replicate xs.length C.zero)
        (by simp only [List.length_cons, List.length_replicate])
      change C.mul q (C.add (C.mul x C.one) (hgDot C xs (List.replicate xs.length C.zero))) =
        C.add (C.mul g C.one) (hgDot C gs (List.replicate xs.length C.zero)) at head
      simp only [dot_zero_right, C.mul_one, C.add_zero] at head
      rw [List.map_cons, head]
      apply congrArg (List.cons g)
      apply ih gs (Nat.succ.inj size)
      intro d hd
      have tail := pair (C.zero :: d) (congrArg Nat.succ hd)
      change C.mul q (C.add (C.mul x C.zero) (hgDot C xs d)) =
        C.add (C.mul g C.zero) (hgDot C gs d) at tail
      simpa only [C.mul_zero, C.zero_add] using tail

/-- Basis probes of the universal pairing determine every returned lane. -/
theorem DotAdjoint.gradients {x w : Array R} {q : R} {out : DotPullback R}
    (h : DotAdjoint C x w q out) :
    out.gradX = w.map (C.mul q) ∧ out.gradW = x.map (C.mul q) := by
  obtain ⟨size, hx, hw, _, dual⟩ := h
  constructor
  · apply Array.toList_inj.mp
    rw [Array.toList_map]
    refine dot_covector_unique C q _ _ (by simp only [Array.length_toList, hx, size]) ?_
    intro d hd
    have eq := dual d.toArray (List.replicate w.size C.zero).toArray
      (by rw [List.size_toArray, hd, Array.length_toList, size])
      (by rw [List.size_toArray, List.length_replicate])
    simpa only [List.toList_toArray, dot_zero_right, C.add_zero] using eq
  · apply Array.toList_inj.mp
    rw [Array.toList_map]
    refine dot_covector_unique C q _ _ (by simp only [Array.length_toList, hw, size]) ?_
    intro d hd
    have eq := dual (List.replicate x.size C.zero).toArray d.toArray
      (by rw [List.size_toArray, List.length_replicate])
      (by rw [List.size_toArray, hd, Array.length_toList, size])
    simpa only [List.toList_toArray, dot_zero_right, C.zero_add] using eq

/-- Unlike a bilinear `.mul` graph (which saves `2` residual scalars per product on the optic
residual tape `M`, matching `open-hypergraphs/src/strict/functor/optic.rs`), `dotGraph x w`
pre-binds `(w, x)` into two homogeneous `.matVec` partial-JVP gates, so `isProduct` count and
`opt.residualCount` are both identically `0`. -/
theorem dotGraph_zero_products_and_residuals (x w : Array R) :
    (dotGraph x w).x.toList.countP isProduct = 0 ∧
    ∀ opt, compileOptic C (dotGraph x w) = some opt → opt.residualCount = 0 := by
  have hCount : (dotGraph x w).x.toList.countP isProduct = 0 := by
    simp [dotGraph, packHg, isProduct]
  refine ⟨hCount, fun opt hc => ?_⟩
  rw [optic_residual_count C (dotGraph x w) opt hc, hCount, Nat.mul_zero]

/-- `tiledDot` rejects degenerate tile width (`tile = 0`) and mismatched operand lengths (`x.size ≠ w.size`). -/
theorem tiledDot_rejects_bad_shape (tile : Nat) (x w : Array R) (q : R)
    (bad : tile = 0 ∨ x.size ≠ w.size) :
    tiledDot C tile x w q = none := by
  unfold tiledDot
  have hNot : ¬ (0 < tile ∧ x.size = w.size ∧ scheduleReady (dotGraph x w) = true) := by
    rintro ⟨ht, hsz, _⟩
    rcases bad with rfl | hne
    · exact Nat.lt_irrefl 0 ht
    · exact hne hsz
  simp [hNot]

/-- Closed-form determinism of `tiledDot`: whenever `tiledDot` succeeds, the returned primal dot
and both cotangent vectors equal their exact algebraic values independently of `tile`. -/
theorem tiledDot_eq_closed (tile : Nat) (x w : Array R) (q : R) (out : DotPullback R)
    (ok : tiledDot C tile x w q = some out) :
    out = ⟨hgDot C x.toList w.toList, w.map (C.mul q), x.map (C.mul q)⟩ := by
  obtain ⟨hv, hadj⟩ := tiledDot_sound C tile x w q out ok
  obtain ⟨hx, hw⟩ := DotAdjoint.gradients C hadj
  cases out
  dsimp only at hv hx hw
  rw [hv, hx, hw]

end Aurora.Exec.CatgradMosaicMxfp4

end
