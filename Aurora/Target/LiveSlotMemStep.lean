module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.LiveSlotRuns
public import Aurora.Target.LiveSlotBytes
public import Aurora.Target.LiveSlotAddress

/-! Mounted memory instructions for a recycled frame. The decoder, memory
translator and the memory updates here all belong to the sBPF v3 mount. -/

set_option autoImplicit false
public section

namespace Aurora.Target.SbpfV3

open Aurora.Core.Syntax
open Aurora.Mounts.SvmMount

private theorem slotCfg (text : Array UInt64) :
    SvmProgram.memCfg { text } = {} := rfl

private theorem noGrow (m : SvmMemory) (a : UInt64) : m.growForWrite {} a 8 = m := rfl

/-- Read one live slot without changing any bytes. -/
theorem runsRead (xs : List UInt64) (r : Regs) (b : ByteArray) (dst : SbpfReg) (i : Nat)
    (h : i < 512) (hs : b.size = stackFrameSize)
    (hp : r 10 = stackRegionStart + UInt64.ofNat stackFrameSize) :
    Runs xs [.ldxdw dst .r10 (slotOff i - 4096)] r b
      (setRegFn r dst.mounted (loadLE64 b (8*i) 8)) b := by
  refine runsOne (.load .q dst.mounted 10 (slotOff i - 4096)) ?_ ?_
  · rw [decodeSvmV3, encodeInsnWord, packSbpfWord_roundtrip]
    rfl
  intro text pc cu
  simp only [svmV3RefExec, slotState, SvmMemSz.bytes, hp, slotCfg,
    translateLiveSlot (slotMem xs b) i false h hs]
  rfl

/-- A write stores exactly the source register, leaving input and registers unchanged. -/
theorem runsWrite (xs : List UInt64) (r : Regs) (b : ByteArray) (i : Nat)
    (h : i < 512) (hs : b.size = stackFrameSize)
    (hp : r 10 = stackRegionStart + UInt64.ofNat stackFrameSize) :
    Runs xs [.stxdw .r10 .r1 (slotOff i - 4096)] r b r (storeLE64 b (8*i) (r 1) 8) := by
  refine runsOne (.store .q 10 (slotOff i - 4096) (.reg 1)) ?_ ?_
  · rw [decodeSvmV3, encodeInsnWord, packSbpfWord_roundtrip]
    rfl
  intro text pc cu
  simp only [svmV3RefExec, slotState, SvmMemSz.bytes, hp, slotCfg, noGrow,
    translateLiveSlot (slotMem xs b) i true h hs]
  rfl

/-- The loaded raw input equals the source-level value at this index. -/
theorem runsInput (xs : List UInt64) (r : Regs) (b : ByteArray) (i : Nat)
    (h : i < 4096) (hi : i < xs.length) (hp : r 6 = inputRegionStart) :
    Runs xs [.ldxdw .r1 .r6 (slotOff i)] r b (setRegFn r 1 (vTapeGet u64RingModel xs i)) b := by
  refine runsOne (.load .q 1 6 (slotOff i)) ?_ ?_
  · rw [decodeSvmV3, encodeInsnWord, packSbpfWord_roundtrip]
    rfl
  intro text pc cu
  have hb : 8*i + 8 ≤ (ByteArray.mk (xs.flatMap wordToBytesLE).toArray).size := by
    rw [size_inputBytes, ← Nat.mul_succ]
    exact Nat.mul_le_mul_left 8 hi
  rw [← read_inputBytes xs i hi]
  simp only [svmV3RefExec, slotState, SvmMemSz.bytes, hp, slotCfg,
    translateInputSlot (slotMem xs b) _ i h hb rfl]
  rfl

end Aurora.Target.SbpfV3
end
