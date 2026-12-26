module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.InCircuitJoinSplit.Basic

/-!
# Keccak-f[1600] over Boolean wires in the binary extension field

The output of each χ bit is the next state wire, with ι folded into the
same row. This keeps the size of the linear forms bounded from round to
round. The schedule is shared with the scalar emitters.
-/

set_option autoImplicit false
public section
namespace Aurora.Exec.InCircuitJoinSplit
open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.Circuit384
open Aurora.Exec.PrivateWorkloads Aurora.Proof.ProvableCircuit
open Aurora.Target.ChainPackage.KeccakSchedule

namespace Keccak

@[expose] def lane (s : KState) (i : Nat) : UInt64 := (lanes s)[i]?.getD 0

private theorem lane_map (s : KState) (f : Nat → UInt64)
    (e : (List.range 25).map f = lanes s) {i : Nat} (hi : i < 25) :
    lane s i = f i := by
  rw [lane, ← e, List.getElem?_map, List.getElem?_range hi]
  rfl

@[expose] def back (j k : Nat) : Nat := if j < k then 64 - k + j else j - k

theorem back_lt {j k : Nat} (hj : j < 64) (hk : k < 64) : back j k < 64 := by
  unfold back
  split <;> omega

private theorem bit_rot (x : UInt64) {j k : Nat} (hj : j < 64) (hk : k < 64) :
    (if k = 0 then x else rotl64 x (UInt64.ofNat k) (UInt64.ofNat (64-k))).toBitVec.getLsbD j =
      x.toBitVec.getLsbD (back j k) := by
  by_cases h : k = 0
  · subst k
    simp [back]
  rw [ite_eq_right h]
  change ((x.toBitVec <<< ((UInt64.ofNat k).toNat % 64)) |||
    (x.toBitVec >>> ((UInt64.ofNat (64-k)).toNat % 64))).getLsbD j = _
  rw [UInt64.toNat_ofNat_of_lt' (by omega : k < 2^64),
    UInt64.toNat_ofNat_of_lt' (by omega : 64-k < 2^64), Nat.mod_eq_of_lt hk,
    Nat.mod_eq_of_lt (show 64-k < 64 by omega)]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    hj, decide_true, Bool.true_and, back]
  by_cases lt : j < k
  · simp [lt]
  · rw [BitVec.getLsbD_of_ge x.toBitVec (64-k+j) (by omega)]
    simp [lt]

@[expose] def source (i : Nat) := rhoPiSchedule[i]?.getD (0,0)

theorem source_ok {i : Nat} (hi : i < 25) :
    (source i).1 < 25 ∧ (source i).2 < 64 := by
  have all : ∀ i ∈ List.range 25, (source i).1 < 25 ∧ (source i).2 < 64 := by decide
  exact all _ (List.mem_range.mpr hi)

private theorem lane_rho (s : KState) {i : Nat} (hi : i < 25) :
    lane (rhoPiS s) i =
      let (l,k) := source i
      if k = 0 then lane s l else rotl64 (lane s l) (UInt64.ofNat k) (UInt64.ofNat (64-k)) := by
  have hs : i < rhoPiSchedule.length := hi
  rw [lane, ← rhoPiSchedule_eq, List.getElem?_map, source, List.getElem?_eq_getElem hs]
  rfl

private def parity (s : KState) (x : Nat) :=
  lane s x ^^^ lane s (x+5) ^^^ lane s (x+10) ^^^ lane s (x+15) ^^^ lane s (x+20)

private theorem lane_theta (s : KState) {i : Nat} (hi : i < 25) :
    lane (thetaS s) i = lane s i ^^^
      (parity s ((i+4)%5) ^^^ rotl64 (parity s ((i+1)%5)) 1 63) :=
  lane_map _ (fun i => lane s i ^^^
    (parity s ((i+4)%5) ^^^ rotl64 (parity s ((i+1)%5)) 1 63)) rfl hi

@[expose] def neighbor (i k : Nat) := i / 5 * 5 + (i + k) % 5

private theorem lane_chi (s : KState) {i : Nat} (hi : i < 25) :
    lane (chiS s) i = lane s i ^^^ ((~~~lane s (neighbor i 1)) &&& lane s (neighbor i 2)) :=
  lane_map _ (fun i => lane s i ^^^ ((~~~lane s (neighbor i 1)) &&& lane s (neighbor i 2))) rfl hi

private theorem lane_iota (s : KState) (rc : UInt64) {i : Nat} (hi : i < 25) :
    lane (iotaS s rc) i = if i = 0 then lane s i ^^^ rc else lane s i :=
  lane_map _ (fun i => if i = 0 then lane s i ^^^ rc else lane s i) rfl hi

private theorem xor_bit (x y : Bool) :
    gf192AddExec (ofBit x) (ofBit y) = ofBit (x ^^ y) := by
  cases x <;> cases y <;> rfl

private theorem and_bit (x y : Bool) :
    gf192MulExec (ofBit x) (ofBit y) = ofBit (x && y) := by
  cases x
  · exact gf192RingModel.zero_mul _
  · exact gf192RingModel.one_mul _

@[expose] def column (a : KBits) (x : Fin 5) (j : Fin 64) : Aff :=
  affAdd (affAdd (affAdd (affAdd
    (a ⟨x.val, by omega⟩ j) (a ⟨x.val+5, by omega⟩ j))
    (a ⟨x.val+10, by omega⟩ j)) (a ⟨x.val+15, by omega⟩ j)) (a ⟨x.val+20, by omega⟩ j)

variable {p w : Array W} {a : KBits} {s : KState}

private theorem column_rep (h : KRep p w a s) (x : Fin 5) :
    LaneRep p w (column a x) (parity s x.val) := by
  intro j
  have ha : ∀ i j, evalAff (a i j) p w = ofBit ((lane s i.val).toBitVec.getLsbD j.val) := h
  simp only [column, parity, evalAff_add, ha, xor_bit, UInt64.toBitVec_xor, BitVec.getLsbD_xor]

@[expose] def theta (a : KBits) : KBits := fun i j =>
  affAdd (a i j) (affAdd
    (column a ⟨(i.val+4)%5, by omega⟩ j)
    (column a ⟨(i.val+1)%5, by omega⟩ ⟨back j.val 1, back_lt j.isLt (by decide)⟩))

private theorem theta_rep (h : KRep p w a s) : KRep p w (theta a) (thetaS s) := by
  intro i j
  change evalAff _ _ _ = ofBit ((lane (thetaS s) i.val).toBitVec.getLsbD j.val)
  rw [theta, evalAff_add, evalAff_add, h i j, column_rep h _ _, column_rep h _ _,
    xor_bit, xor_bit, lane_theta s i.isLt]
  simp only [UInt64.toBitVec_xor, BitVec.getLsbD_xor]
  exact congrArg (fun b => ofBit ((lane s i.val).toBitVec.getLsbD j.val ^^
    ((parity s ((i.val+4)%5)).toBitVec.getLsbD j.val ^^ b)))
    (bit_rot _ j.isLt (show 1 < 64 by decide)).symm

@[expose] def rhoPi (a : KBits) : KBits := fun i j =>
  let src := source i.val
  a ⟨src.1, (source_ok i.isLt).1⟩ ⟨back j.val src.2, back_lt j.isLt (source_ok i.isLt).2⟩

private theorem rhoPi_rep (h : KRep p w a s) : KRep p w (rhoPi a) (rhoPiS s) := by
  intro i j
  change evalAff _ _ _ = ofBit ((lane (rhoPiS s) i.val).toBitVec.getLsbD j.val)
  rw [rhoPi, h _ _, lane_rho s i.isLt]
  exact congrArg ofBit (bit_rot _ j.isLt (source_ok i.isLt).2).symm

/-- Materialize each affine form once for the three uses in the same χ row of lanes. -/
@[expose] def share (a : KBits) : Array (Array Aff) :=
  Array.ofFn fun i => Array.ofFn (a i)

@[expose] def readShared (table : Array (Array Aff)) : KBits :=
  fun i j => (table[i.val]?.getD #[])[j.val]?.getD affZero

private theorem share_eq (a : KBits) : readShared (share a) = a := by
  funext i j
  simp only [readShared, share, Array.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some,
    dite_eq_left j.isLt]

@[expose] def near (i : Fin 25) (k : Nat) : Fin 25 := ⟨neighbor i.val k, by
  unfold neighbor
  omega⟩

@[expose] def chiRow (b : KBits) (rc : UInt64) (i : Fin 25) (j : Fin 64) (output : Aff) :
    GateRow W :=
  let bit := i.val == 0 && rc.toBitVec.getLsbD j.val
  ⟨affAdd affOne (b (near i 1) j), b (near i 2) j,
   affAdd output (affAdd (affConst (ofBit bit)) (b i j))⟩

private theorem shift_eq (x u v : W) :
    u = gf192AddExec x v ↔ x = gf192AddExec u v := by
  have inv (y : W) : gf192AddExec (gf192AddExec y v) v = y := by
    change gf192RingModel.add (gf192RingModel.add y v) (gf192RingModel.neg v) = y
    rw [gf192RingModel.add_assoc, gf192RingModel.add_right_neg, gf192RingModel.add_zero]
  constructor
  · rintro rfl
    exact (inv _).symm
  · rintro rfl
    exact (inv _).symm

private theorem chi_bit (x : W) (a b c r : Bool) :
    gf192MulExec (gf192AddExec gf192One (ofBit b)) (ofBit c) =
      gf192AddExec x (gf192AddExec (ofBit r) (ofBit a)) ↔
      x = ofBit ((a ^^ (!b && c)) ^^ r) := by
  rw [shift_eq, show gf192One = ofBit true by rfl, xor_bit, xor_bit, and_bit, xor_bit]
  cases a <;> cases b <;> cases c <;> cases r <;> rfl

private theorem chi_row {b : KBits} (h : KRep p w b s) (rc : UInt64)
    (i : Fin 25) (j : Fin 64) (out : Aff) :
    rowHolds (chiRow b rc i j out) p w ↔
      evalAff out p w = ofBit ((kLane (iotaS (chiS s) rc) i).toBitVec.getLsbD j.val) := by
  have ha : ∀ i j, evalAff (b i j) p w = ofBit ((lane s i.val).toBitVec.getLsbD j.val) := h
  simp only [rowHolds, chiRow, evalAff_add, evalAff_one, evalAff_const, ha, chi_bit]
  change _ ↔ _ = ofBit ((lane (iotaS (chiS s) rc) i.val).toBitVec.getLsbD j.val)
  rw [lane_iota (chiS s) rc i.isLt, lane_chi s i.isLt]
  have neg (x : UInt64) : (~~~x).toBitVec.getLsbD j.val = !x.toBitVec.getLsbD j.val := by
    change (~~~x.toBitVec).getLsbD j.val = _
    simp only [BitVec.getLsbD_not, j.isLt, decide_true, Bool.true_and]
  by_cases hz : i.val = 0
  · rw [ite_eq_left hz, beq_iff_eq.mpr hz, Bool.true_and]
    simp only [UInt64.toBitVec_xor, UInt64.toBitVec_and, BitVec.getLsbD_xor,
      BitVec.getLsbD_and, neg, near]
  · rw [ite_eq_right hz, beq_eq_false_iff_ne.mpr hz, Bool.false_and, Bool.xor_false]
    simp only [UInt64.toBitVec_xor, UInt64.toBitVec_and, BitVec.getLsbD_xor,
      BitVec.getLsbD_and, neg, near]

@[expose] def idx (t : Fin 1600) : Fin 25 := ⟨t.val / 64, by omega⟩
@[expose] def pos (t : Fin 1600) : Fin 64 := ⟨t.val % 64, by omega⟩

@[expose] def stateWires (s : KState) : Array W :=
  let ls := (lanes s).toArray
  Array.ofFn fun t : Fin 1600 =>
    ofBit ((ls[(idx t).val]?.getD 0).toBitVec.getLsbD (pos t).val)

private theorem state_size (s : KState) : (stateWires s).size = 1600 := Array.size_ofFn

private theorem state_seg (w : Array W) (off : Nat) (s : KState) :
    Segment w off (stateWires s) ↔ ∀ t : Fin 1600,
      w[off+t.val]?.getD gf192Zero = ofBit ((kLane s (idx t)).toBitVec.getLsbD (pos t).val) := by
  have read (t : Fin 1600) : (stateWires s)[t.val]?.getD gf192Zero =
      ofBit ((kLane s (idx t)).toBitVec.getLsbD (pos t).val) := by
    rw [stateWires, Array.getElem?_ofFn, dite_eq_left t.isLt]
    simp only [Option.getD_some, List.getElem?_toArray, kLane]
  constructor
  · intro h t
    exact (h _ (by rw [state_size]; exact t.isLt)).trans (read t)
  · intro h j hj
    rw [state_size] at hj
    exact (h ⟨j,hj⟩).trans (read ⟨j,hj⟩).symm

@[expose] def fromWires (off : Nat) : KBits :=
  fun i j => affWire (off + (64*i.val+j.val))

private theorem state_rep (off : Nat) (h : Segment w off (stateWires s)) :
    KRep p w (fromWires off) s := by
  intro i j
  rw [fromWires, evalAff_wire]
  let t : Fin 1600 := ⟨64*i.val+j.val, by omega⟩
  have a : idx t = i := Fin.ext (by simp only [idx,t]; omega)
  have b : pos t = j := Fin.ext (by simp only [pos,t]; omega)
  have hv := (state_seg w off s).mp h t
  rw [a, b] at hv
  exact hv

@[expose] def roundRows (off : Nat) (a : KBits) (rc : UInt64) : Rows :=
  let b := readShared (share (rhoPi (theta a)))
  List.ofFn fun t : Fin 1600 => chiRow b rc (idx t) (pos t) (affWire (off+t.val))

private theorem round_iff (off : Nat) (rc : UInt64) (h : KRep p w a s) :
    Holds p w (roundRows off a rc) ↔ Segment w off (stateWires (roundS s rc)) := by
  rw [state_seg, roundRows, share_eq]
  simp only [Holds, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    chi_row (rhoPi_rep (theta_rep h)), evalAff_wire, roundS]

@[expose] def constraints : List UInt64 → Nat → KBits → Rows
  | [], _, _ => []
  | rc::rest, off, a =>
    roundRows off a rc ++ constraints rest (off+1600) (fromWires off)

@[expose] def trace : List UInt64 → KState → Array W
  | [], _ => #[]
  | rc::rest, s =>
    let next := roundS s rc
    stateWires next ++ trace rest next

private theorem trace_size (cs : List UInt64) (s : KState) :
    (trace cs s).size = 1600 * cs.length := by
  induction cs generalizing s with
  | nil => rfl
  | cons rc rest ih =>
    rw [trace, Array.size_append, state_size, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]

private theorem constraints_length (cs : List UInt64) (off : Nat) (a : KBits) :
    (constraints cs off a).length = 1600 * cs.length := by
  induction cs generalizing off a with
  | nil => rfl
  | cons rc rest ih =>
    rw [constraints, List.length_append, roundRows, List.length_ofFn, ih,
      List.length_cons, Nat.mul_succ, Nat.add_comm]

private theorem constraints_iff (cs : List UInt64) (off : Nat) (h : KRep p w a s) :
    Holds p w (constraints cs off a) ↔ Segment w off (trace cs s) := by
  induction cs generalizing off a s with
  | nil => simp [constraints, trace, Holds, Segment]
  | cons rc rest ih =>
    rw [constraints, trace, holds_append, segment_append, state_size, round_iff off rc h]
    exact and_congr_right fun hnext => ih _ (state_rep _ hnext)

private theorem trace_output (rc : UInt64) (cs : List UInt64) (off : Nat)
    (h : Segment w off (trace (rc::cs) s)) :
    KRep p w (fromWires (off + 1600 * cs.length)) ((rc::cs).foldl roundS s) := by
  induction cs generalizing off rc s with
  | nil =>
    rw [trace, segment_append] at h
    exact state_rep off h.1
  | cons x xs ih =>
    rw [trace, segment_append, state_size] at h
    rw [List.length_cons, Nat.mul_succ,
      show off + (1600 * xs.length + 1600) = off + 1600 + 1600 * xs.length by omega,
      List.foldl_cons]
    exact ih x _ h.2

end Keccak

/-- A permutation consumes Boolean input forms, including arbitrary constants,
and writes its 24 successive states to fresh contiguous private wires. -/
@[expose] def compileKeccakF1600Gadget (off : Nat) (a : KBits) : Rows :=
  Keccak.constraints roundConstants off a

@[expose] def keccakWires (s : KState) : Array W := Keccak.trace roundConstants s

theorem keccakWires_size (s : KState) : (keccakWires s).size = 38400 :=
  Keccak.trace_size roundConstants s

theorem keccakRows_length (off : Nat) (a : KBits) :
    (compileKeccakF1600Gadget off a).length = 38400 :=
  Keccak.constraints_length roundConstants off a

theorem keccakWires_rep (p w : Array W) (off : Nat) (s : KState)
    (h : Segment w off (keccakWires s)) : KRep p w (kOut off) (keccakF1600 s) := by
  rw [← roundConstants_eq]
  exact Keccak.trace_output 1 roundConstants.tail off h

/-- Soundness for arbitrary supplied wires and completeness for the computed
trace. In particular every intermediate bit, as well as every output bit, is
uniquely determined by the input representation. -/
theorem keccakF1600Gadget_sound_and_complete (p w : Array W) (off : Nat)
    (a : KBits) (s : KState) (h : KRep p w a s) :
    Holds p w (compileKeccakF1600Gadget off a) ↔
      Segment w off (keccakWires s) ∧ KRep p w (kOut off) (keccakF1600 s) := by
  rw [compileKeccakF1600Gadget, Keccak.constraints_iff roundConstants off h]
  exact ⟨fun hs => ⟨hs, keccakWires_rep p w off s hs⟩, And.left⟩

/-! ## Standalone permutation

When the 1,600 input bits are independent private wires, enforce their
Booleanity once. Inside a larger circuit the gadget above can instead
consume bits already constrained by preceding rows. -/

namespace Keccak

private theorem collect_lanes {n : Nat} (F : Fin n → UInt64 → Prop)
    (h : ∀ i, ∃ x, F i x) : ∃ v : Fin n → UInt64, ∀ i, F i (v i) := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := h 0
    obtain ⟨u,hu⟩ := ih (fun j => F j.succ) (fun j => h j.succ)
    refine ⟨Fin.cases x u, ?_⟩
    intro i
    cases i using Fin.cases
    · exact hx
    · exact hu _

private theorem input_iff (p w : Array W) :
    Holds p w (boolRangeRows 0 1600) ↔
      ∃ s, Segment w 0 (stateWires s) := by
  rw [Holds, boolRangeRows_iff]
  constructor
  · intro h
    obtain ⟨v,hv⟩ := collect_lanes (fun i => LaneRep p w (fromWires 0 i)) (by
      intro i
      apply exists_lane
      intro j
      rw [fromWires, evalAff_wire]
      exact h _ (by omega))
    let s : KState :=
      ⟨v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,
       v 15,v 16,v 17,v 18,v 19,v 20,v 21,v 22,v 23,v 24⟩
    have lane_v (i : Fin 25) : kLane s i = v i := by
      have e : lanes s = List.ofFn v := rfl
      rw [kLane, e, List.getElem?_eq_getElem (by simp), List.getElem_ofFn]
      rfl
    refine ⟨s,(state_seg ..).mpr ?_⟩
    intro t
    rw [lane_v, ← hv (idx t) (pos t), fromWires, evalAff_wire, idx, pos]
    simp only [Nat.div_add_mod]
  · rintro ⟨s,hs⟩ j hj
    rw [(state_seg w 0 s).mp hs ⟨j,hj⟩]
    exact isGf192Bit_ofBit _

end Keccak

@[expose] def keccakF1600Circuit : ProvableCircuit W :=
  ⟨boolRangeRows 0 1600 ++ compileKeccakF1600Gadget 1600 (Keccak.fromWires 0), 0⟩

@[expose] def keccakF1600Wires (s : KState) : Array W :=
  Keccak.stateWires s ++ keccakWires s

theorem keccakF1600Circuit_length : keccakF1600Circuit.rows.length = 40000 := by
  simp only [keccakF1600Circuit, List.length_append, boolRangeRows, List.length_map,
    List.length_range, keccakRows_length]

theorem keccakF1600Wires_size (s : KState) : (keccakF1600Wires s).size = 40000 := by
  rw [keccakF1600Wires, Array.size_append, Keccak.state_size, keccakWires_size]

/-- Every satisfying assignment has Boolean inputs and agrees with the exact
round trace. The last 1,600 wires encode the host permutation. -/
theorem keccakF1600Circuit_sound_and_complete (w : Array W) :
    keccakF1600Circuit.evalClear gf192RingModel #[] w = true ↔
    ∃ s, Segment w 0 (keccakF1600Wires s) ∧
      KRep #[] w (Keccak.fromWires 0) s ∧ KRep #[] w (kOut 1600) (keccakF1600 s) := by
  rw [ProvableCircuit.evalClear_iff_rows]
  change Holds #[] w keccakF1600Circuit.rows ↔ _
  simp only [keccakF1600Circuit, holds_append, Keccak.input_iff, keccakF1600Wires,
    segment_append, Keccak.state_size, Nat.zero_add]
  constructor
  · rintro ⟨⟨s,hin⟩,h⟩
    have hrep := Keccak.state_rep (p := #[]) 0 hin
    have hout := (keccakF1600Gadget_sound_and_complete _ _ _ _ _ hrep).mp h
    exact ⟨s,⟨hin,hout.1⟩,hrep,hout.2⟩
  · rintro ⟨s,⟨hin,hs⟩,hrep,hout⟩
    exact ⟨⟨s,hin⟩,(keccakF1600Gadget_sound_and_complete _ _ _ _ _ hrep).mpr ⟨hs,hout⟩⟩

theorem keccakF1600Circuit_complete (s : KState) :
    let w := keccakF1600Wires s
    keccakF1600Circuit.evalClear gf192RingModel #[] w = true ∧
      KRep #[] w (Keccak.fromWires 0) s ∧ KRep #[] w (kOut 1600) (keccakF1600 s) := by
  intro w
  have h : Segment w 0 (keccakF1600Wires s) := Segment.refl w
  have seg := h
  rw [keccakF1600Wires, segment_append, Keccak.state_size, Nat.zero_add] at seg
  have hin := Keccak.state_rep (p := #[]) 0 seg.1
  have hout := keccakWires_rep #[] w 1600 s seg.2
  exact ⟨(keccakF1600Circuit_sound_and_complete w).mpr ⟨s,h,hin,hout⟩,hin,hout⟩

end Aurora.Exec.InCircuitJoinSplit
end
