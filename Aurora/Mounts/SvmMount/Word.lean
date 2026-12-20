module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Syntax
public import Aurora.Lift.MachineTable.Step

set_option autoImplicit false

public section

namespace Aurora.Mounts.SvmMount

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Lift

/-! ## 1. Fixed-Width Word Helpers, Little-Endian Bytes, & Murmur3 `pchash` -/

/-- Zero-extend 32-bit unsigned word to 64 bits. -/
@[expose] def zx32 (x : UInt32) : UInt64 := x.toUInt64

/-- Sign-extend 32-bit word to 64 bits. -/
@[expose] def sx32 (x : UInt32) : UInt64 := x.toInt32.toInt64.toUInt64

/-- Sign-extend 16-bit word to 64 bits. -/
@[expose] def sx16 (x : UInt16) : UInt64 := x.toInt16.toInt64.toUInt64

/-- Low 32 bits of a 64-bit word. -/
@[expose] def lo32 (x : UInt64) : UInt32 := x.toUInt32

/-- Byte swaps (Firedancer `fd_{ushort,uint,ulong}_bswap`). -/
@[expose] def bswap16 (x : UInt16) : UInt16 := (x <<< 8) ||| (x >>> 8)

@[expose] def bswap32 (x : UInt32) : UInt32 :=
  ((bswap16 x.toUInt16).toUInt32 <<< 16) ||| (bswap16 (x >>> 16).toUInt16).toUInt32

@[expose] def bswap64 (x : UInt64) : UInt64 :=
  ((bswap32 x.toUInt32).toUInt64 <<< 32) ||| (bswap32 (x >>> 32).toUInt32).toUInt64

/-- High 64 bits of unsigned 128-bit product. -/
@[expose] def umulHi (a b : UInt64) : UInt64 :=
  UInt64.ofNat ((a.toNat * b.toNat) >>> 64)

/-- High 64 bits of signed 128-bit product. -/
@[expose] def smulHi (a b : UInt64) : UInt64 :=
  (Int64.ofInt ((a.toInt64.toInt * b.toInt64.toInt) >>> 64)).toUInt64

/-- Little-endian load of `n` bytes at `off`. -/
@[expose] def loadLE (b : ByteArray) (off : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (b.get! off).toNat + 256 * loadLE b (off + 1) n

/-- Little-endian load narrowed to a 64-bit register. -/
@[expose] def loadLE64 (b : ByteArray) (off n : Nat) : UInt64 :=
  UInt64.ofNat (loadLE b off n)

/-- Little-endian store of the low `n` bytes of `v` at `off`. -/
@[expose] def storeLE (b : ByteArray) (off : Nat) (v : Nat) : Nat → ByteArray
  | 0 => b
  | n + 1 => storeLE (b.set! off (UInt8.ofNat (v % 256))) (off + 1) (v / 256) n

/-- Little-endian store from a 64-bit register. -/
@[expose] def storeLE64 (b : ByteArray) (off : Nat) (v : UInt64) (n : Nat) : ByteArray :=
  storeLE b off v.toNat n

/-- Zero-filled `ByteArray` of length `n`. -/
@[expose] def zeroBytes (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

/-- 32-bit rotate right. -/
@[expose] def rotr32 (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

/-- 32-bit rotate left. -/
@[expose] def rotl32 (x n : UInt32) : UInt32 :=
  (x <<< n) ||| (x >>> (32 - n))

/-- Firedancer `fd_pchash_inverse` (`src/ballet/murmur3/fd_murmur3.h`), ported verbatim from
`ar-lean-svm/Svm/Spec/Sbpf/Vm.lean:33–50`. Recovers target PC from pre-v3 internal call `imm`. -/
@[expose] def pchashInverse (h : UInt32) : UInt32 :=
  let rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))
  let x := h
  let x := x ^^^ (x >>> 16)
  let x := x * 0x7ed1b41d
  let x := x ^^^ (x >>> 13) ^^^ (x >>> 26)
  let x := x * 0xa5cb9243
  let x := x ^^^ (x >>> 16)
  let x := x ^^^ 8
  let x := x - 0xe6546b64
  let x := x * 0xcccccccd
  let x := rotr x 13
  let x := x - 0xe6546b64
  let x := x * 0xcccccccd
  let x := rotr x 13
  let x := x * 0x56ed309b
  let x := rotr x 15
  x * 0xdee13bb1

/-- Exact Firedancer Murmur3-32 forward hash of an 8-byte little-endian `pc` (with high 32 bits `0`). -/
@[expose] def pchashForward (pc : UInt32) : UInt32 :=
  let rotl (x n : UInt32) : UInt32 := (x <<< n) ||| (x >>> (32 - n))
  let k := rotl (pc * 0xcc9e2d51) 15 * 0x1b873593
  let h := rotl k 13 * 5 + 0xe6546b64
  let h := rotl h 13 * 5 + 0xe6546b64
  let h := h ^^^ 8
  let h := h ^^^ (h >>> 16)
  let h := h * 0x85ebca6b
  let h := h ^^^ (h >>> 13)
  let h := h * 0xc2b2ae35
  h ^^^ (h >>> 16)

private theorem u32_mul_cancel (x c cInv : UInt32) (h : c * cInv = 1) :
    (x * c) * cInv = x := by
  rw [UInt32.mul_assoc, h, UInt32.mul_one]

private theorem u32_add_sub_cancel (x k : UInt32) : (x + k) - k = x := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change ((x.toBitVec + k.toBitVec) - k.toBitVec).toNat = x.toBitVec.toNat
  simp only [BitVec.toNat_sub, BitVec.toNat_add]
  have hx := x.toBitVec.isLt
  have hk := k.toBitVec.isLt
  omega

private theorem u32_sub_add_cancel (x k : UInt32) : (x - k) + k = x := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change ((x.toBitVec - k.toBitVec) + k.toBitVec).toNat = x.toBitVec.toNat
  simp only [BitVec.toNat_add, BitVec.toNat_sub]
  have hx := x.toBitVec.isLt
  have hk := k.toBitVec.isLt
  omega

private theorem u32_xor_cancel (x k : UInt32) : (x ^^^ k) ^^^ k = x := by
  apply UInt32.eq_of_toBitVec_eq
  change (x.toBitVec ^^^ k.toBitVec) ^^^ k.toBitVec = x.toBitVec
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem u32_xorshift16_inv (x : UInt32) :
    (x ^^^ (x >>> 16)) ^^^ ((x ^^^ (x >>> 16)) >>> 16) = x := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change ((x.toBitVec ^^^ (x.toBitVec >>> (16 : Nat))) ^^^
    ((x.toBitVec ^^^ (x.toBitVec >>> (16 : Nat))) >>> (16 : Nat))).getLsbD i =
    x.toBitVec.getLsbD i
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
  have hGe : 16 + (16 + i) ≥ 32 := by omega
  have hFalse : x.toBitVec.getLsbD (16 + (16 + i)) = false :=
    BitVec.getLsbD_of_ge x.toBitVec (16 + (16 + i)) hGe
  rw [hFalse]
  cases x.toBitVec.getLsbD i <;> cases x.toBitVec.getLsbD (16 + i) <;> rfl

private theorem u32_xorshift13_inv (x : UInt32) :
    ((x ^^^ (x >>> 13)) ^^^ ((x ^^^ (x >>> 13)) >>> 13)) ^^^
      ((x ^^^ (x >>> 13)) >>> 26) = x := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (((x.toBitVec ^^^ (x.toBitVec >>> (13 : Nat))) ^^^
      ((x.toBitVec ^^^ (x.toBitVec >>> (13 : Nat))) >>> (13 : Nat))) ^^^
      ((x.toBitVec ^^^ (x.toBitVec >>> (13 : Nat))) >>> (26 : Nat))).getLsbD i =
    x.toBitVec.getLsbD i
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
  have hGe : 13 + (26 + i) ≥ 32 := by omega
  have hFalse : x.toBitVec.getLsbD (13 + (26 + i)) = false :=
    BitVec.getLsbD_of_ge x.toBitVec (13 + (26 + i)) hGe
  have hEq26 : 13 + (13 + i) = 26 + i := by omega
  rw [hFalse, hEq26]
  cases x.toBitVec.getLsbD i <;>
    cases x.toBitVec.getLsbD (13 + i) <;>
    cases x.toBitVec.getLsbD (26 + i) <;> rfl

private theorem u32_xorshift13_inv_rev (x : UInt32) :
    let y := (x ^^^ (x >>> 13)) ^^^ (x >>> 26)
    y ^^^ (y >>> 13) = x := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change ((((x.toBitVec ^^^ (x.toBitVec >>> (13 : Nat))) ^^^ (x.toBitVec >>> (26 : Nat))) ^^^
      (((x.toBitVec ^^^ (x.toBitVec >>> (13 : Nat))) ^^^ (x.toBitVec >>> (26 : Nat))) >>> (13 : Nat)))).getLsbD i =
    x.toBitVec.getLsbD i
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
  have hGe : 26 + (13 + i) ≥ 32 := by omega
  have hFalse : x.toBitVec.getLsbD (26 + (13 + i)) = false :=
    BitVec.getLsbD_of_ge x.toBitVec (26 + (13 + i)) hGe
  have hEq26 : 13 + (13 + i) = 26 + i := by omega
  rw [hFalse, hEq26]
  cases x.toBitVec.getLsbD i <;>
    cases x.toBitVec.getLsbD (13 + i) <;>
    cases x.toBitVec.getLsbD (26 + i) <;> rfl

private theorem u32_rotr_rotl (x : UInt32) (n : Nat) (hn1 : 0 < n) (hn2 : n < 32) :
    let a := (x <<< UInt32.ofNat n) ||| (x >>> UInt32.ofNat (32 - n))
    (a >>> UInt32.ofNat n) ||| (a <<< UInt32.ofNat (32 - n)) = x := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 : n % 2 ^ 32 = n := Nat.mod_eq_of_lt (by omega)
  have h2 : (32 - n) % 2 ^ 32 = 32 - n := Nat.mod_eq_of_lt (by omega)
  have hnMod : (UInt32.ofNat n).toNat % 32 = n := by
    rw [UInt32.toNat_ofNat', h1, Nat.mod_eq_of_lt hn2]
  have h32nMod : (UInt32.ofNat (32 - n)).toNat % 32 = 32 - n := by
    rw [UInt32.toNat_ofNat', h2, Nat.mod_eq_of_lt (by omega)]
  change ((((x.toBitVec <<< ((UInt32.ofNat n).toNat % 32)) |||
            (x.toBitVec >>> ((UInt32.ofNat (32 - n)).toNat % 32))) >>> ((UInt32.ofNat n).toNat % 32)) |||
          (((x.toBitVec <<< ((UInt32.ofNat n).toNat % 32)) |||
            (x.toBitVec >>> ((UInt32.ofNat (32 - n)).toNat % 32))) <<< ((UInt32.ofNat (32 - n)).toNat % 32))).getLsbD i =
    x.toBitVec.getLsbD i
  rw [hnMod, h32nMod]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi,
    decide_true, Bool.true_and]
  by_cases hLt : i < 32 - n
  · have hIn1 : n + i < 32 := by omega
    have hGe1 : ¬ (n + i < n) := by omega
    have hSub1 : n + i - n = i := by omega
    have hGe2 : 32 - n + (n + i) ≥ 32 := by omega
    have hF2 : x.toBitVec.getLsbD (32 - n + (n + i)) = false :=
      BitVec.getLsbD_of_ge x.toBitVec _ hGe2
    simp [hLt, hIn1, hGe1, hSub1, hF2]
  · have hNotIn1 : ¬ (n + i < 32) := by omega
    have hSub2 : i - (32 - n) < n := by omega
    have hEq2 : 32 - n + (i - (32 - n)) = i := by omega
    have hF1 : x.toBitVec.getLsbD (32 - n + (n + i)) = false :=
      BitVec.getLsbD_of_ge x.toBitVec _ (by omega)
    simp [hLt, hNotIn1, hSub2, hEq2, hF1]

private theorem u32_rotl_rotr (x : UInt32) (n : Nat) (hn1 : 0 < n) (hn2 : n < 32) :
    let a := (x >>> UInt32.ofNat n) ||| (x <<< UInt32.ofNat (32 - n))
    (a <<< UInt32.ofNat n) ||| (a >>> UInt32.ofNat (32 - n)) = x := by
  have h := u32_rotr_rotl x (32 - n) (by omega) (by omega)
  have hSub : 32 - (32 - n) = n := by omega
  rw [hSub] at h
  have hComm : ∀ u v : UInt32, (u ||| v) = (v ||| u) := fun u v => by
    apply UInt32.eq_of_toBitVec_eq; exact BitVec.or_comm u.toBitVec v.toBitVec
  simpa [hComm] using h

private theorem u32_rotr13_rotl13 (x : UInt32) :
    let a := (x <<< (13 : UInt32)) ||| (x >>> ((32 : UInt32) - 13))
    (a >>> (13 : UInt32)) ||| (a <<< ((32 : UInt32) - 13)) = x :=
  u32_rotr_rotl x 13 (by decide) (by decide)

private theorem u32_rotr15_rotl15 (x : UInt32) :
    let a := (x <<< (15 : UInt32)) ||| (x >>> ((32 : UInt32) - 15))
    (a >>> (15 : UInt32)) ||| (a <<< ((32 : UInt32) - 15)) = x :=
  u32_rotr_rotl x 15 (by decide) (by decide)

private theorem u32_rotl13_rotr13 (x : UInt32) :
    let a := (x >>> (13 : UInt32)) ||| (x <<< ((32 : UInt32) - 13))
    (a <<< (13 : UInt32)) ||| (a >>> ((32 : UInt32) - 13)) = x :=
  u32_rotl_rotr x 13 (by decide) (by decide)

private theorem u32_rotl15_rotr15 (x : UInt32) :
    let a := (x >>> (15 : UInt32)) ||| (x <<< ((32 : UInt32) - 15))
    (a <<< (15 : UInt32)) ||| (a >>> ((32 : UInt32) - 15)) = x :=
  u32_rotl_rotr x 15 (by decide) (by decide)

private theorem c1_inv_ok : (0xcc9e2d51 : UInt32) * 0xdee13bb1 = 1 := by decide
private theorem c2_inv_ok : (0x1b873593 : UInt32) * 0x56ed309b = 1 := by decide
private theorem c5_inv_ok : (5 : UInt32) * 0xcccccccd = 1 := by decide
private theorem f1_inv_ok : (0x85ebca6b : UInt32) * 0xa5cb9243 = 1 := by decide
private theorem f2_inv_ok : (0xc2b2ae35 : UInt32) * 0x7ed1b41d = 1 := by decide

private theorem c1_inv_ok' : (0xdee13bb1 : UInt32) * 0xcc9e2d51 = 1 := by decide
private theorem c2_inv_ok' : (0x56ed309b : UInt32) * 0x1b873593 = 1 := by decide
private theorem c5_inv_ok' : (0xcccccccd : UInt32) * 5 = 1 := by decide
private theorem f1_inv_ok' : (0xa5cb9243 : UInt32) * 0x85ebca6b = 1 := by decide
private theorem f2_inv_ok' : (0x7ed1b41d : UInt32) * 0xc2b2ae35 = 1 := by decide

/-- **Firedancer Murmur3 `pchash` Left-Inverse Bijection (`pchashInverse_pchashForward`):**
Kernel-checked (kernel reduction) proof that `pchashInverse` is the exact
left inverse of `pchashForward` for every 32-bit PC. -/
theorem pchashInverse_pchashForward : ∀ pc : UInt32, pchashInverse (pchashForward pc) = pc := by
  intro pc
  unfold pchashInverse pchashForward
  dsimp only
  rw [u32_xorshift16_inv, u32_mul_cancel _ _ _ f2_inv_ok,
      u32_xorshift13_inv, u32_mul_cancel _ _ _ f1_inv_ok,
      u32_xorshift16_inv, u32_xor_cancel,
      u32_add_sub_cancel, u32_mul_cancel _ _ _ c5_inv_ok,
      u32_rotr13_rotl13,
      u32_add_sub_cancel, u32_mul_cancel _ _ _ c5_inv_ok,
      u32_rotr13_rotl13,
      u32_mul_cancel _ _ _ c2_inv_ok,
      u32_rotr15_rotl15,
      u32_mul_cancel _ _ _ c1_inv_ok]

/-- **Firedancer Murmur3 `pchash` Right-Inverse Bijection (`pchashForward_pchashInverse`):**
Kernel-checked proof that `pchashForward` is also the exact right inverse of `pchashInverse`. -/
theorem pchashForward_pchashInverse : ∀ h : UInt32, pchashForward (pchashInverse h) = h := by
  intro h
  unfold pchashForward pchashInverse
  dsimp only
  rw [u32_mul_cancel _ _ _ c1_inv_ok',
      u32_rotl15_rotr15,
      u32_mul_cancel _ _ _ c2_inv_ok',
      u32_rotl13_rotr13,
      u32_mul_cancel _ _ _ c5_inv_ok',
      u32_sub_add_cancel,
      u32_rotl13_rotr13,
      u32_mul_cancel _ _ _ c5_inv_ok',
      u32_sub_add_cancel,
      u32_xor_cancel,
      u32_xorshift16_inv,
      u32_mul_cancel _ _ _ f1_inv_ok',
      u32_xorshift13_inv_rev,
      u32_mul_cancel _ _ _ f2_inv_ok',
      u32_xorshift16_inv]


end Aurora.Mounts.SvmMount

end
