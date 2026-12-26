module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.ProvableCircuit
public import Aurora.Proof.MosaicHolography

/-!
# Continuation and effect wires for a mosaic of machine regions

The operational evaluator supplies the public boundary and ordered effects.
Each private port is pinned independently. The extra rank-one equation checks
the meter debit, so it still rejects a bad debit when both banks agree.
For unbounded natural meters we use the integer ring. In a finite ring the
equation alone would only certify equality in that ring.
-/

set_option autoImplicit false

public section
namespace Aurora.Lift.SkewMosaicCfg

open Aurora.Proof.MBP
open Aurora.Proof.ProvableCircuit
open Aurora.Proof.MosaicHolography

variable {R : Type}

/-- Each continuation starts with its PC and remaining meter, followed by
the architectural register bank. The charge precedes the effect payload. -/
@[expose] def portCircuit (C : CommRingModel R) (numRegs payloadSize : Nat) :
    ProvableCircuit R :=
  let width := 2 * numRegs + 5 + payloadSize
  let one := Csr.lit C.one
  let debit : SparseAffine R :=
    ⟨C.zero, [], [(numRegs + 3, C.one), (2 * numRegs + 4, C.one)]⟩
  let copyRow : Nat → GateRow R := fun i => ⟨Csr.leaf C i, one, Csr.slot C i⟩
  ⟨⟨debit, one, Csr.leaf C 1⟩ :: (List.range width).map copyRow, width⟩

theorem portCircuit_rows (C : CommRingModel R) (n k : Nat) :
    (portCircuit C n k).rows.length = 2 * n + 5 + k + 1 := by
  simp only [portCircuit, List.length_cons, List.length_map, List.length_range]

/-- Exact bank sizes exclude both implicit trailing zeros and surplus wires. -/
theorem portCircuit_exact (C : CommRingModel R) [DecidableEq R]
    (numRegs payloadSize : Nat) (p w : Array R)
    (hp : p.size = (portCircuit C numRegs payloadSize).numInputs) (hw : w.size = p.size) :
    (portCircuit C numRegs payloadSize).evalClear C p w = true ↔
      w = p ∧ C.add (p[numRegs + 3]?.getD C.zero) (p[2 * numRegs + 4]?.getD C.zero) =
        p[1]?.getD C.zero := by
  change p.size = 2 * numRegs + 5 + payloadSize at hp
  rw [ProvableCircuit.evalClear_iff_rows]
  simp only [portCircuit, List.forall_mem_cons, List.forall_mem_map, List.mem_range,
    Csr.slot, Csr.leaf, Csr.lit, SparseAffine.eval, List.foldr_nil, List.foldr_cons,
    evalCoeff, C.one_mul, C.add_zero, C.mul_one]
  constructor
  · rintro ⟨clock, pins⟩
    have same : w = p := by
      apply Array.ext hw
      intro i hi hj
      have pin := pins i (Nat.lt_of_lt_of_eq hj hp)
      rw [Array.getElem?_eq_getElem hj, Array.getElem?_eq_getElem hi] at pin
      exact pin.symm
    rw [same] at clock
    exact ⟨same, clock⟩
  · rintro ⟨rfl, clock⟩
    exact ⟨clock, fun _ _ => rfl⟩

/-- Integer serialization preserves the full word and meter values. -/
@[expose] def portValues (pc meter : Nat) (regs : List Nat) (pc' meter' : Nat)
    (regs' : List Nat) (charge : Nat) (payload : List Nat) : Array Int :=
  ((pc :: meter :: (regs ++ (pc' :: meter' :: (regs' ++ charge :: payload)))).map
    Int.ofNat).toArray

theorem portValues_size (pc meter : Nat) (regs : List Nat) (pc' meter' : Nat)
    (regs' : List Nat) (charge : Nat) (payload : List Nat)
    (hlen : regs'.length = regs.length) :
    (portValues pc meter regs pc' meter' regs' charge payload).size =
      (portCircuit intRingModel regs.length payload.length).numInputs := by
  simp only [portValues, List.size_toArray, List.length_map, List.length_cons,
    List.length_append, portCircuit]
  omega

theorem portValues_exact (pc meter : Nat) (regs : List Nat) (pc' meter' : Nat)
    (regs' : List Nat) (charge : Nat) (payload : List Nat) (w : Array Int)
    (hlen : regs'.length = regs.length)
    (hw : w.size = (portValues pc meter regs pc' meter' regs' charge payload).size) :
    (portCircuit intRingModel regs.length payload.length).evalClear intRingModel
      (portValues pc meter regs pc' meter' regs' charge payload) w = true ↔
      w = portValues pc meter regs pc' meter' regs' charge payload ∧ meter' + charge = meter := by
  rw [portCircuit_exact _ _ _ _ _ (portValues_size _ _ _ _ _ _ _ _ hlen) hw]
  apply and_congr_right
  intro _
  let tail := pc' :: meter' :: (regs' ++ charge :: payload)
  have exitAt : (regs ++ tail)[regs.length + 1]? = some meter' := by
    rw [List.getElem?_append_right (Nat.le_succ _),
      show regs.length.succ - regs.length = 1 by omega]
    rfl
  have feeAt : (regs ++ tail)[2 * regs.length + 2]? = some charge := by
    rw [List.getElem?_append_right (by omega : regs.length ≤ 2 * regs.length + 2),
      show 2 * regs.length + 2 - regs.length = regs'.length + 2 by omega]
    change (regs' ++ charge :: payload)[regs'.length]? = _
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  simp only [portValues, List.getElem?_toArray, List.getElem?_map]
  change intRingModel.add
      (((regs ++ tail)[regs.length + 1]?.map Int.ofNat).getD intRingModel.zero)
      (((regs ++ tail)[2 * regs.length + 2]?.map Int.ofNat).getD intRingModel.zero) =
    Int.ofNat meter ↔ _
  rw [exitAt, feeAt]
  change Int.ofNat (meter' + charge) = Int.ofNat meter ↔ _
  exact Int.ofNat_inj

/-! ## A binary suffix per region -/

/-- Low bits index rows inside a region. The high bits select the region.
A common row capacity permits the same assignment for paths of different lengths. -/
@[expose] def portSegment (count maxRows i : Nat) : MosaicSegmentSpec :=
  ⟨circuitDepth maxRows, ((List.range (circuitDepth count)).map i.testBit).toArray⟩

@[expose] def portLayout (count maxRows : Nat) : MosaicSubcubeLayout :=
  ⟨circuitDepth maxRows + circuitDepth count,
    ((List.range count).map (portSegment count maxRows)).toArray⟩

theorem portLayout_size (count maxRows : Nat) :
    (portLayout count maxRows).segments.size = count := by
  simp only [portLayout, List.size_toArray, List.length_map, List.length_range]

theorem portLayout_at (count maxRows i : Nat) (hi : i < count) :
    (portLayout count maxRows).segments[i]? = some (portSegment count maxRows i) := by
  simp only [portLayout, List.getElem?_toArray, List.getElem?_map, List.getElem?_range hi,
    Option.map_some]

private theorem sameSuffix (a b : List Bool) (len : a.length = b.length)
    (same : revSuffixesDiverge a b = false) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> first | rfl | cases len
  | cons x xs ih =>
    cases b with
    | nil => cases len
    | cons y ys =>
      simp only [revSuffixesDiverge, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at same
      rw [same.1, ih ys (Nat.succ.inj len) same.2]

theorem portSegment_disjoint {count maxRows i j : Nat} (hi : i < count) (hj : j < count)
    (ne : i ≠ j) :
    suffixesDisjoint (portSegment count maxRows i).suffix
      (portSegment count maxRows j).suffix = true := by
  apply Bool.ne_false_iff.mp
  intro collide
  unfold suffixesDisjoint at collide
  have len : (portSegment count maxRows i).suffix.toList.reverse.length =
      (portSegment count maxRows j).suffix.toList.reverse.length := by
    simp only [portSegment, List.length_reverse, List.length_map]
  have bits := List.reverse_inj.mp (sameSuffix _ _ len collide)
  simp only [portSegment, List.toList_toArray] at bits
  apply ne
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < circuitDepth count
  · have e := congrArg (fun t : List Bool => t[k]?) bits
    simp only [List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.some.injEq] at e
    exact e
  · have cap : count ≤ 2 ^ k := Nat.le_trans (circuitDepth_fits count)
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hk))
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hi cap),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hj cap)]

private theorem segments_disjoint (count maxRows : Nat) (xs : List Nat)
    (nd : xs.Nodup) (bound : ∀ i ∈ xs, i < count) :
    pairwiseSuffixDisjoint (xs.map (portSegment count maxRows)) = true := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    obtain ⟨absent, rest⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, pairwiseSuffixDisjoint, Bool.and_eq_true]
    refine ⟨List.all_eq_true.mpr ?_, ih rest (fun j h => bound j (.tail _ h))⟩
    intro other hm
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
    exact portSegment_disjoint (bound i (.head _)) (bound j (.tail _ hj))
      (fun eq => absent (eq ▸ hj))

theorem portLayout_ok (count maxRows : Nat) :
    checkDisjointMosaic (portLayout count maxRows) = true := by
  simp only [checkDisjointMosaic, portLayout, List.toList_toArray, Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr ?_, segments_disjoint count maxRows _ List.nodup_range
    (fun _ h => List.mem_range.mp h)⟩
  intro seg hm
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
  apply decide_eq_true
  simp only [portSegment, List.size_toArray, List.length_map, List.length_range]

/-- A slot holds the row defects of a circuit, padded by satisfied triples.
The caller computes each gate table once before packing the mosaic. -/
@[expose] def portDefects (C : CommRingModel R) (rows : Nat → Array (Words R))
    (i d : Nat) (x : Fin d → Bool) : R :=
  defect C (tableRow C (rows i) x)

/-- The multivariate extension of the packed gate defects at a selected
suffix equals the extension of that region's own padded defects. -/
theorem portLayout_lift (C : CommRingModel R) (count maxRows : Nat)
    (rows : Nat → Array (Words R)) (i : Nat) (hi : i < count)
    (pt : Array R) (hlen : pt.size = circuitDepth maxRows) :
    let L := portLayout count maxRows
    mle C (packMosaicTable C L (portDefects C rows))
      (liftMosaicEvalPoint C L.ambientVars (portSegment count maxRows i) pt) =
    mle C (portDefects C rows i (circuitDepth maxRows))
      (vecOfArray C (circuitDepth maxRows) pt) := by
  intro L
  have hi' : i < L.segments.size := Nat.lt_of_lt_of_eq hi (portLayout_size count maxRows).symm
  have eq : L.segments[i] = portSegment count maxRows i :=
    Option.some.inj ((Array.getElem?_eq_getElem hi').symm.trans (portLayout_at _ _ _ hi))
  have size : pt.size = L.segments[i].numVars := by rw [eq]; exact hlen
  have lift := mosaic_subcube_lift_exact C L (portLayout_ok count maxRows)
    (portDefects C rows) i hi' pt size
  dsimp only at lift
  rw [eq] at lift
  exact lift

/-- Testing the Boolean vertices in a region's subcube checks exactly the
claimed circuit, including when its row count is smaller than the common capacity. -/
theorem portLayout_clear_iff (C : CommRingModel R) [DecidableEq R] (count maxRows : Nat)
    (rows : Nat → Array (Words R)) (i : Nat) (hi : i < count)
    (c : ProvableCircuit R) (p w : Array R) (cap : c.rows.length ≤ maxRows)
    (assigned : rows i = gateTable C c p w) :
    let L := portLayout count maxRows
    (∀ x : Fin (circuitDepth maxRows) → Bool,
      mle C (packMosaicTable C L (portDefects C rows))
        (liftMosaicEvalPoint C L.ambientVars (portSegment count maxRows i)
          (Array.ofFn (C.ofBoolVec x))) = C.zero) ↔
    c.evalClear C p w = true := by
  intro L
  have onVertex (x : Fin (circuitDepth maxRows) → Bool) :
      mle C (packMosaicTable C L (portDefects C rows))
        (liftMosaicEvalPoint C L.ambientVars (portSegment count maxRows i)
          (Array.ofFn (C.ofBoolVec x))) = defect C (tableRow C (gateTable C c p w) x) := by
    have point : vecOfArray C (circuitDepth maxRows) (Array.ofFn (C.ofBoolVec x)) =
        C.ofBoolVec x := by
      funext j
      simp [vecOfArray, Array.getD, j.isLt]
    rw [portLayout_lift C count maxRows rows i hi _ Array.size_ofFn, point, mle_agrees_on_bool,
      portDefects, assigned]
  simp only [onVertex, evalClear_iff, triples, tableRow]
  constructor
  · intro hAll y
    have fit : c.depth ≤ circuitDepth maxRows :=
      circuitDepth_minimal (Nat.le_trans cap (circuitDepth_fits maxRows))
    obtain ⟨x, hx⟩ := cubeIndex_surjective (m := circuitDepth maxRows) (cubeIndex y)
      (Nat.lt_of_lt_of_le (Aurora.Proof.JaggedLayout.toNatBits_lt_two_pow y)
        (Nat.pow_le_pow_right (by decide) fit))
    rw [← hx]
    exact hAll x
  · intro hAll x
    by_cases inside : cubeIndex x < c.rows.length
    · obtain ⟨y, hy⟩ := cubeIndex_surjective (m := c.depth) (cubeIndex x)
        (Nat.lt_of_lt_of_le inside (circuitDepth_fits _))
      rw [← hy]
      exact hAll y
    · have oob : (gateTable C c p w).size ≤ cubeIndex x := by
        rw [gateTable, List.size_toArray, List.length_map]
        exact Nat.le_of_not_lt inside
      rw [Array.getElem?_eq_none oob]
      change C.add (C.mul C.zero C.zero) (C.neg C.zero) = C.zero
      rw [C.zero_mul, C.add_right_neg]

/-- A PC, clock, register and write payload for one region, with a different
witness at the write value and a separately inconsistent public debit. -/
theorem portCircuit_witness :
    let c := portCircuit intRingModel 1 3
    let p := portValues 0 20 [7] 8 18 [9] 2 [32, 0, 9]
    let bad := portValues 0 20 [7] 8 18 [9] 1 [32, 0, 9]
    c.evalClear intRingModel p p = true ∧
    c.evalClear intRingModel p (portValues 0 20 [7] 8 18 [9] 2 [32, 0, 8]) = false ∧
    c.evalClear intRingModel bad bad = false ∧
    checkDisjointMosaic (portLayout 3 c.rows.length) = true := by decide

end Aurora.Lift.SkewMosaicCfg
end
