module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.SbpfV3Core
public import Aurora.Target.AgaveMemory

/-!
The stack grows down from r10. The immediate in a stack access is a signed
16-bit displacement, whereas the index in a live map counts unsigned words.
These lemmas cover both directions of the memory access in the first frame
and read-only loads through the input pointer in r6.
-/

set_option autoImplicit false

public section

namespace Aurora.Target.SbpfV3

open Aurora.Mounts.SvmMount

private theorem sx16_value (x : UInt16) :
    (sx16 x).toNat = x.toNat + if x.toBitVec.msb then 2^64 - 2^16 else 0 := by
  change (x.toBitVec.signExtend 64).toNat = _
  rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans x.toBitVec.isLt (by decide : 2^16 < 2^64))]
  rfl

private theorem unpackAddr (addr : UInt64) (r off : Nat)
    (ha : addr.toNat = 2^32 * r + off) (h : off < 2^32) :
    (addr >>> 32).toNat = r ∧ (addr &&& 0xffffffff).toNat = off := by
  constructor
  · rw [UInt64.toNat_shiftRight, ha, show (32 : UInt64).toNat % 64 = 32 by decide,
      Nat.shiftRight_eq_div_pow, Nat.mul_add_div (by decide : 2^32 > 0),
      Nat.div_eq_of_lt h, Nat.add_zero]
  · rw [UInt64.toNat_and, ha, show (0xffffffff : UInt64).toNat = 2^32 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt h]

private theorem stackAddr (i : Nat) (hi : 8*i < 4096) :
    (stackRegionStart + UInt64.ofNat stackFrameSize + sx16 (slotOff i - 4096)).toNat =
      2^32 * 2 + 8*i := by
  have raw : (slotOff i - 4096).toNat = 61440 + 8*i := by
    rw [UInt16.toNat_sub, slotOff, UInt16.toNat_ofNat',
      Nat.mod_eq_of_lt (Nat.lt_trans hi (by decide : 4096 < 2^16))]
    exact Nat.mod_eq_of_lt (Nat.add_lt_add_left hi 61440)
  have sign : (slotOff i - 4096).toBitVec.msb = true := by
    apply BitVec.msb_eq_true_iff_two_mul_ge.mpr
    change 2^16 ≤ 2 * (slotOff i - 4096).toNat
    rw [raw]
    exact Nat.le_trans (by decide : 2^16 ≤ 2 * 61440)
      (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  rw [UInt64.toNat_add, show (stackRegionStart + UInt64.ofNat stackFrameSize).toNat =
      8589938688 by decide, sx16_value, raw, sign, ite_eq_left rfl,
    Nat.add_right_comm 61440, ← Nat.add_assoc]
  change (2^64 + 2^32 * 2 + 8*i) % 2^64 = _
  rw [Nat.add_assoc, Nat.add_mod_left]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_left hi _) (by decide))

/-- The lowest and highest legal slots occupy exactly the first and final
eight bytes of the current 4096-byte frame. -/
theorem translateLiveSlot (m : SvmMemory) (i : Nat) (w : Bool)
    (h : i < 512) (hs : m.stack.size = stackFrameSize) :
    m.translate {} (stackRegionStart + UInt64.ofNat stackFrameSize + sx16 (slotOff i - 4096))
      8 w = some ⟨.stack, 8*i⟩ := by
  have hi : 8*i < 4096 := Nat.mul_lt_mul_of_pos_left h (by decide : 0 < 8)
  have endInFrame : 8*i + 8 ≤ 4096 := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left 8 h
  obtain ⟨hr, ho⟩ := unpackAddr _ _ _ (stackAddr i hi) (Nat.lt_trans hi (by decide))
  unfold SvmMemory.translate
  rw [hr, ho, hs]
  change (if 8 ≤ 4096 - min (8*i) 4096 then some (SvmLoc.mk .stack (8*i)) else none) = _
  rw [Nat.min_eq_left (Nat.le_of_lt hi), ite_eq_left (Nat.le_sub_of_add_le' endInFrame)]

private theorem inputAddr (i : Nat) (hi : 8*i < 32768) :
    (inputRegionStart + sx16 (slotOff i)).toNat = 2^32 * 4 + 8*i := by
  have raw : (slotOff i).toNat = 8*i := by
    rw [slotOff, UInt16.toNat_ofNat']
    exact Nat.mod_eq_of_lt (Nat.lt_trans hi (by decide))
  rw [UInt64.toNat_add, ChainPackage.sx16_nonnegative _ (raw ▸ hi), raw]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_left hi _) (by decide))

/-- A full word in the sole raw input buffer and an encodable positive
displacement suffice for a mounted read, even on the last word. -/
theorem translateInputSlot (m : SvmMemory) (b : ByteArray) (i : Nat)
    (h : i < 4096) (hb : 8*i+8 ≤ b.size)
    (hm : m.inputs = #[{ vaddrOffset := 0, data := b, addressSpaceReserved := b.size, writable := false }]) :
    m.translate {} (inputRegionStart + sx16 (slotOff i)) 8 false =
      some ⟨.input 0, 8*i⟩ := by
  have hi : 8*i < 32768 := Nat.mul_lt_mul_of_pos_left h (by decide : 0 < 8)
  obtain ⟨hr, ho⟩ := unpackAddr _ _ _ (inputAddr i hi) (Nat.lt_trans hi (by decide))
  have idx : m.inputIdx (8*i) = 0 := by
    rw [SvmMemory.inputIdx, hm, Array.findIdx?_singleton]
    split <;> rfl
  unfold SvmMemory.translate
  rw [hr, ho]
  simp only [idx, hm, Array.getElem?_singleton, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero,
    show ¬ 8 > b.size - 8*i from Nat.not_lt_of_ge (Nat.le_sub_of_add_le' hb), Bool.false_and, Bool.false_eq_true]

end Aurora.Target.SbpfV3

end
