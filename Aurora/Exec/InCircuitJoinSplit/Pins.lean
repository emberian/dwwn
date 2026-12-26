module

public import Aurora.Exec.InCircuitJoinSplit.Basic
public import Aurora.Exec.CircuitWholeViewZk

/-! Leaf positions use exactly 32 witness bits. Each digest is tied to four
consecutive public words by packing the computed Boolean lanes. -/

set_option autoImplicit false
public section

namespace Aurora.Exec.InCircuitJoinSplit

open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.Circuit384
open Aurora.Exec.PrivateWorkloads Aurora.Proof.ProvableCircuit

/-- The spend tag uses the zero-extended index in a full 64-bit lane. -/
@[expose] def indexLane (off : Nat) : Lane := fun j =>
  if j.val < 32 then affWire (off + j.val) else affZero

@[expose] def indexWires (i : UInt32) : Array W :=
  Array.ofFn fun j : Fin 32 => ofBit (i.toBitVec.getLsbD j.val)

theorem indexWires_size (i : UInt32) : (indexWires i).size = 32 := Array.size_ofFn

theorem index_rep (p w : Array W) (off : Nat) (i : UInt32) :
    Segment w off (indexWires i) ↔ LaneRep p w (indexLane off) i.toUInt64 := by
  rw [Segment, indexWires_size]
  constructor
  · intro h j
    change evalAff (indexLane off j) p w = ofBit (i.toBitVec.getLsbD j.val)
    by_cases hj : j.val < 32
    · rw [indexLane, ite_eq_left hj, evalAff_wire, h _ hj]
      simp [indexWires, hj]
    · rw [indexLane, ite_eq_right hj, BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt hj)]
      rfl
  · intro h j hj
    have hj' := h ⟨j, by omega⟩
    change evalAff (indexLane off ⟨j, by omega⟩) p w = ofBit (i.toBitVec.getLsbD j) at hj'
    simpa [indexLane, indexWires, hj] using hj'

theorem index_sound (p w : Array W) (off : Nat) :
    Holds p w (boolRangeRows off 32) ↔ ∃ i : UInt32, LaneRep p w (indexLane off) i.toUInt64 := by
  rw [Holds, boolRangeRows_iff]
  constructor
  · intro h
    obtain ⟨u, hu⟩ := exists_lane p w (indexLane off) (by
      intro j
      unfold indexLane
      split
      · rw [evalAff_wire]
        exact h _ ‹_›
      · exact isGf192Bit_ofBit false)
    refine ⟨u.toUInt32, ?_⟩
    intro j
    change evalAff (indexLane off j) p w = ofBit (u.toUInt32.toBitVec.getLsbD j.val)
    by_cases hj : j.val < 32
    · rw [hu j, UInt64.toBitVec_toUInt32, BitVec.getLsbD_setWidth, decide_eq_true hj, Bool.true_and]
    · rw [indexLane, ite_eq_right hj, BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt hj)]
      rfl
  · rintro ⟨i, hi⟩ j hj
    have h := hi ⟨j, by omega⟩
    simp only [indexLane, ite_eq_left hj, evalAff_wire] at h
    rw [h]
    exact isGf192Bit_ofBit _

@[expose] def PublicHash (p : Array W) (off : Nat) (x : Hash256) : Prop :=
  ∀ i : Fin 4, p[off + i.val]?.getD gf192Zero = laneWord (hLane x i)

@[expose] def atBit (a : Lane) (j : Nat) : Aff := if h : j < 64 then a ⟨j,h⟩ else affZero

private theorem pack_rep {p w : Array W} {a : Lane} {x : UInt64} (h : LaneRep p w a x) :
    evalAff (packLaneAff 64 (atBit a)) p w = laneWord x := by
  have bit (j : Nat) (hj : j < 64) :
      evalAff (atBit a j) p w = ofBit (natBit x.toNat j == 1) := by
    rw [atBit, dite_eq_left hj, h, Bool.beq_eq_decide_eq]
    exact congrArg ofBit Nat.testBit_eq_decide_div_mod_eq
  let v := natBitsArray 64 x.toNat
  have hv (j : Nat) (hj : j < 64) : v[0 + j]?.getD gf192Zero = ofBit (natBit x.toNat j == 1) := by
    simp [v, natBitsArray, hj]
  have agree (n : Nat) (hn : n ≤ 64) :
      bitsEvalNat n (atBit a) p w = bitsEvalNat n (fun j => affWire (0 + j)) p v := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [bitsEvalNat, bitsEvalNat, ih (by omega), evalAff_wire, hv n hn, bit n hn]
  rw [packLaneAff_eval 64 (by decide) _ _ _ (fun j hj => by rw [bit j hj]; exact isGf192Bit_ofBit _),
    agree 64 (Nat.le_refl _), bitsEvalNat_of_natBit 64 x.toNat 0 p v hv,
    Nat.mod_eq_of_lt x.toNat_lt, UInt64.ofNat_toNat]

/-- The input bank stores four little-endian words per digest. -/
@[expose] def pinHash (a : HashBits) (off : Nat) : Rows :=
  (List.finRange 4).map fun i =>
    eqRow (packLaneAff 64 (atBit (a i))) (affInput (off + i.val))

theorem pinHash_iff (p w : Array W) (a : HashBits) (off : Nat) (x y : Hash256)
    (ha : HashRep p w a y) (hp : PublicHash p off x) :
    Holds p w (pinHash a off) ↔ y = x := by
  have packed (i : Fin 4) :
      evalAff (packLaneAff 64 (atBit (a i))) p w = laneWord (hLane y i) := pack_rep (ha i)
  unfold PublicHash at hp
  simp only [Holds, pinHash, List.forall_mem_map, List.mem_finRange, true_implies,
    eqRow_iff, evalAff_input, hp, packed]
  constructor
  · intro h
    apply ha.unique
    intro i
    have hi : hLane y i = hLane x i := congrArg GF192Word.w0 (h i)
    rw [← hi]
    exact ha i
  · rintro rfl i
    rfl

/-- Select a limb for an inverse certificate. Even an incorrect choice
cannot certify equal nullifiers. The rank-one equation reads both words
from the public bank. -/
@[expose] def differenceSlot (x y : Hash256) : Fin 4 :=
  if x.w0 ≠ y.w0 then 0 else if x.w1 ≠ y.w1 then 1 else if x.w2 ≠ y.w2 then 2 else 3

private theorem differenceSlot_ne {x y : Hash256} (h : x ≠ y) :
    hLane x (differenceSlot x y) ≠ hLane y (differenceSlot x y) := by
  unfold differenceSlot
  split
  · exact ‹x.w0 ≠ y.w0›
  · split
    · exact ‹x.w1 ≠ y.w1›
    · split
      · exact ‹x.w2 ≠ y.w2›
      · intro eq
        change x.w3 = y.w3 at eq
        apply h
        cases x
        cases y
        simp only [Hash256.mk.injEq]
        exact ⟨Decidable.not_not.mp ‹_›, Decidable.not_not.mp ‹_›, Decidable.not_not.mp ‹_›, eq⟩

@[expose] def distinctRows (x y : Hash256) : Rows :=
  let i := differenceSlot x y
  let delta := gf192AddExec (laneWord (hLane x i)) (laneWord (hLane y i))
  [⟨affAdd (affInput (4+i.val)) (affInput (8+i.val)),affConst (gf192InvExec delta),affOne⟩]

private theorem difference_inv (a b : W) :
    gf192MulExec (gf192AddExec a b) (gf192InvExec (gf192AddExec a b)) = gf192One ↔ a ≠ b := by
  have self (v : W) : gf192AddExec v v = gf192Zero := gf192RingModel.add_left_neg v
  constructor
  · rintro h rfl
    rw [self, show ∀ v, gf192MulExec gf192Zero v = gf192Zero from gf192RingModel.zero_mul] at h
    cases congrArg GF192Word.w0 h
  · intro h
    apply gf192MulExec_inv_right
    intro eq
    apply h
    calc
      a = gf192AddExec a (gf192AddExec b b) := by rw [self]; exact (gf192RingModel.add_zero a).symm
      _ = gf192AddExec (gf192AddExec a b) b := (gf192RingModel.add_assoc a b b).symm
      _ = b := by rw [eq]; exact gf192RingModel.zero_add b

theorem distinct_iff {p : Array W} (w : Array W) {x y : Hash256}
    (hx : PublicHash p 4 x) (hy : PublicHash p 8 y) :
    Holds p w (distinctRows x y) ↔ x ≠ y := by
  unfold PublicHash at hx hy
  simp only [Holds, distinctRows, List.forall_mem_singleton, rowHolds, evalAff_add,
    evalAff_input, evalAff_const, evalAff_one, hx, hy, difference_inv]
  exact ⟨fun ne eq => ne (by rw [eq]), fun h eq => differenceSlot_ne h (congrArg GF192Word.w0 eq)⟩

end Aurora.Exec.InCircuitJoinSplit
end
