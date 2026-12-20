module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.LiveSlotRuns

/-! Mounted arithmetic, 64-bit constant reconstruction and conditional rejection. -/

set_option autoImplicit false

public section
namespace Aurora.Target.SbpfV3

open Aurora.Mounts.SvmMount

theorem runsAdd (xs : List UInt64) (r : Regs) (b : ByteArray) :
    Runs xs [.add64 .r1 .r2] r b (setRegFn r 1 (r 1 + r 2)) b := by
  apply runsOne (.alu .w64 .add 1 (.reg 2))
  · simp only [decodeSvmV3, encodeInsnWord, packSbpfWord_roundtrip]
    rfl
  · intro _ _ _
    rfl

theorem runsSub (xs : List UInt64) (r : Regs) (b : ByteArray) :
    Runs xs [.sub64 .r1 .r2] r b (setRegFn r 1 (r 1 - r 2)) b := by
  apply runsOne (.alu .w64 .sub 1 (.reg 2))
  · simp only [decodeSvmV3, encodeInsnWord, packSbpfWord_roundtrip]
    rfl
  · intro _ _ _
    rfl

theorem runsMul (xs : List UInt64) (r : Regs) (b : ByteArray) :
    Runs xs [.mul64 .r1 .r2] r b (setRegFn r 1 (r 1 * r 2)) b := by
  apply runsOne (.alu .w64 .mul 1 (.reg 2))
  · simp only [decodeSvmV3, encodeInsnWord, packSbpfWord_roundtrip]
    rfl
  · intro _ _ _
    rfl

private theorem runsXor (xs : List UInt64) (r : Regs) (b : ByteArray) :
    Runs xs [.xor64 .r1 .r2] r b (setRegFn r 1 (r 1 ^^^ r 2)) b := by
  apply runsOne (.alu .w64 .xor 1 (.reg 2))
  · simp only [decodeSvmV3, encodeInsnWord, packSbpfWord_roundtrip]
    rfl
  · intro _ _ _
    rfl

private theorem runsLsh (xs : List UInt64) (r : Regs) (b : ByteArray) :
    Runs xs [.lsh64 .r1 .r2] r b (setRegFn r 1 (r 1 <<< (r 2 % 64))) b := by
  apply runsOne (.alu .w64 .lsh 1 (.reg 2))
  · simp only [decodeSvmV3, encodeInsnWord, packSbpfWord_roundtrip]
    rfl
  · intro _ _ _
    rfl

private theorem mov32_value (v : UInt32) : (sx32 v).toUInt32 = v := by
  apply UInt32.eq_of_toBitVec_eq
  change (v.toBitVec.signExtend 64).setWidth 32 = _
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi' : i < 64 := Nat.lt_trans hi (by decide)
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, hi', decide_true,
    Bool.true_and, ↓reduceIte]

private theorem runsMov32 (xs : List UInt64) (r : Regs) (b : ByteArray)
    (dst : SbpfReg) (v : UInt32) :
    Runs xs [.mov32Imm dst v] r b (setRegFn r dst.mounted v.toUInt64) b := by
  apply runsOne (.alu .w32 .mov dst.mounted (.imm v))
  · simp only [decodeSvmV3, encodeInsnWord, packSbpfWord_roundtrip]
    rfl
  · intro text pc cu
    conv => rhs; rw [← mov32_value v]
    rfl

theorem runsZero (xs : List UInt64) (r : Regs) (b : ByteArray) :
    Runs xs [.mov32Imm .r1 0] r b (setRegFn r 1 0) b :=
  runsMov32 xs r b .r1 0

theorem runsImm (xs : List UInt64) (r : Regs) (b : ByteArray) (v : UInt64) :
    ∃ r', Runs xs (emitLoadImm64 .r1 .r2 v) r b r' b ∧
      r' 0 = r 0 ∧ r' 1 = v ∧ r' 6 = r 6 ∧ r' 10 = r 10 ∧
      (r' 3 = r 3 ∧ r' 4 = r 4 ∧ r' 5 = r 5) := by
  have h := runsMov32 xs r b .r1 (v >>> 32).toUInt32
  have m := h.append (runsMov32 xs _ b .r2 32)
  have n := m.append (runsLsh xs _ b)
  have p := n.append (runsMov32 xs _ b .r2 v.toUInt32)
  refine ⟨_, p.append (runsXor xs _ b), rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
  exact loadImm64_reconstruct v

private theorem jumpTwo (pc : UInt64) :
    UInt64.ofNat (svmJumpTarget pc.toNat 1) = pc + 2 := by
  rw [svmJumpTarget, UInt64.ofNat_toNat, UInt64.ofNat_toNat, UInt64.add_assoc]
  rfl

/-- A taken zero branch skips precisely the verdict clear. A failed check
sets r0 to zero even when earlier checks had already rejected. -/
theorem runsAssert (xs : List UInt64) (r : Regs) (b : ByteArray) :
    ∃ r', Runs xs [.jeqImm .r1 0 1, .mov32Imm .r0 0] r b r' b ∧
      r' 0 = (if r 1 = 0 then r 0 else 0) ∧ r' 6 = r 6 ∧ r' 10 = r 10 ∧
      (r' 3 = r 3 ∧ r' 4 = r 4 ∧ r' 5 = r 5) := by
  have hd : decodeSvmV3 (encodeInsnWord (.jeqImm .r1 0 1)) =
      some (.jmp .w64 .eq 1 (.imm 0) 1) := by rfl
  cases h : r 1 == 0 with
  | true =>
    refine ⟨r, ?_, by rw [ite_eq_left (eq_of_beq h)], rfl, rfl, rfl, rfl, rfl⟩
    apply runsSkip _ hd
    intro text pc cu
    change Aurora.Lift.IsaStepOutcome.next (EnvReq := SvmSyscallReq)
      (slotState xs text (if r 1 == 0 then UInt64.ofNat (svmJumpTarget pc.toNat 1)
        else pc + 1) cu r b) = _
    rw [h, ite_eq_left rfl, jumpTwo]
    rfl
  | false =>
    have first : Runs xs [.jeqImm .r1 0 1] r b r b := by
      apply runsOne _ hd
      intro text pc cu
      change Aurora.Lift.IsaStepOutcome.next (EnvReq := SvmSyscallReq)
        (slotState xs text (if r 1 == 0 then UInt64.ofNat (svmJumpTarget pc.toNat 1)
          else pc + 1) cu r b) = _
      rw [h]
      rfl
    refine ⟨_, first.append (runsMov32 xs _ b .r0 0), ?_, rfl, rfl, rfl, rfl, rfl⟩
    rw [ite_eq_right (beq_eq_false_iff_ne.mp h)]
    rfl

end Aurora.Target.SbpfV3
end
