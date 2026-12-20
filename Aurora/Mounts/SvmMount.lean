module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Syntax
public import Aurora.Lift.MachineTable

/-!
# `Aurora.Mounts.SvmMount` — Authoritative `SBPFv3` (`ar-lean-svm`) ISA Mount

Mounts the full Firedancer/Agave `SBPFv3` ISA from `ar-lean-svm` onto `Aurora.Lift.Machine`,
`Aurora.Lift.MachineSig`, `Aurora.Lift.Table`, and `Aurora.Core.Syntax.Term`:

1. **Real 64-Bit Instruction Word Decoder (`RawSvmInstr.ofWord`, `decodeSvm`, `decodeSvmV3`)**:
   Full `SBPFv3` & `SBPFv2` opcode tables covering 64-bit & 32-bit `AluOp` (`add..arsh`), `neg`,
   `hor64`, 2-word `lddw`, `endian`, `PqrOp` (`lmul, uhmul, udiv, urem, shmul, sdiv, srem`) with
   exact divide-by-zero & `INT64_MIN / -1` signed overflow fault semantics, all load/store widths
   (`1, 2, 4, 8`), all 11 conditional/unconditional branches (`ja`, 64-bit & 32-bit `jmp`),
   `call`, `callx`, and `exit`.
2. **Bounded 5-Region `SvmMemory` & Real 64-Frame Call Stack (`SvmFrame`, `maxCallDepth := 64`)**:
   `rodata` (region 0 under v3 `lowerRodata = true`, read-only), `stack` (`64 * 4096` bytes),
   `heap`, and `Array InputRegion` checking `sz ≤ r.data.size - off` and `writable`; `pushFrame`
   saving `r6..r10` & `pc` and advancing `r10`, faulting `.callDepthExceeded` at depth `64`;
   `.exit` restoring `r6..r10` and jumping to `retPc + 1` or halting with `r0` at depth `0`.
3. **Exact Firedancer Murmur3 `pchashInverse` & `pchashForward`**:
   Ported verbatim from `ar-lean-svm/Svm/Spec/Sbpf/Vm.lean:33–50` with pure kernel-checked
   bijection proof `pchashInverse_pchashForward : ∀ pc : UInt32, pchashInverse (pchashForward pc) = pc`
   (kernel reduction), plus SIMD-0178 `src = 1` PC-relative calls,
   `src = 0` syscalls (`sol_keccak256`, `sol_blake3`), and exact pre-instruction CU metering.
4. **Certified `svmV3Machine`, `svmV3Sig`, `svmV3Table` (`Table.sound` across all opcodes)**,
   multi-step `runSvmV3Block`, and `Aurora.Core.Syntax.Term` lowering for Workload `w1`.
-/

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

/-! ## 2. `SBPFv3` Versions, 64-Bit Raw Instruction Decoder, & Full Instruction AST -/

/-- sBPF version flags matching Firedancer (`fd_sbpf_loader.h`) and Agave (`SBPFVersion`). -/
inductive SvmVersion where
  | v0 | v1 | v2 | v3 | v4
  deriving DecidableEq, Repr, Inhabited

namespace SvmVersion

@[expose] def geV3 : SvmVersion → Bool
  | .v3 | .v4 => true
  | _ => false

@[expose] def manualStackFrameBump (v : SvmVersion) : Bool := v == .v1 || v == .v2
@[expose] def stackFrameGaps (v : SvmVersion) : Bool := v == .v0
@[expose] def enablePqr (v : SvmVersion) : Bool := v == .v2
@[expose] def explicitSignExtensionOfResults (v : SvmVersion) : Bool := v == .v2
@[expose] def swapSubRegImmOperands (v : SvmVersion) : Bool := v == .v2
@[expose] def disableNeg (v : SvmVersion) : Bool := v == .v2
@[expose] def callxUsesSrcReg (v : SvmVersion) : Bool := v == .v2
@[expose] def disableLddw (v : SvmVersion) : Bool := v == .v2
@[expose] def disableLe (v : SvmVersion) : Bool := v == .v2
@[expose] def moveMemoryIxClasses (v : SvmVersion) : Bool := v == .v2
@[expose] def staticSyscalls (v : SvmVersion) : Bool := v.geV3
@[expose] def lowerRodataVaddr (v : SvmVersion) : Bool := v.geV3
@[expose] def enableJmp32 (v : SvmVersion) : Bool := v.geV3
@[expose] def callxUsesDstReg (v : SvmVersion) : Bool := v.geV3

end SvmVersion

/-- 4-bit sBPF register index (`r0..r15`; `r0..r10` architectural). -/
abbrev SvmReg := Fin 16

/-- Raw 64-bit sBPF instruction word split into `(opc, dst, src, off, imm)`. -/
structure RawSvmInstr where
  opc : UInt8
  dst : SvmReg
  src : SvmReg
  off : UInt16
  imm : UInt32
  deriving DecidableEq, Repr, Inhabited

namespace RawSvmInstr

/-- Decode a little-endian 64-bit sBPF instruction word into `RawSvmInstr`. -/
@[expose] def ofWord (w : UInt64) : RawSvmInstr where
  opc := w.toUInt8
  dst := ⟨((w >>> 8) &&& 15).toNat,
    Nat.lt_of_le_of_lt (m := (15 : UInt64).toNat)
      (by rw [UInt64.toNat_and]; exact Nat.and_le_right) (by decide)⟩
  src := ⟨((w >>> 12) &&& 15).toNat,
    Nat.lt_of_le_of_lt (m := (15 : UInt64).toNat)
      (by rw [UInt64.toNat_and]; exact Nat.and_le_right) (by decide)⟩
  off := (w >>> 16).toUInt16
  imm := (w >>> 32).toUInt32

/-- Encode `RawSvmInstr` back into a little-endian 64-bit instruction word (`fd_vm_instr`). -/
@[expose] def toWord (r : RawSvmInstr) : UInt64 :=
  UInt64.ofNat
    (r.opc.toNat + r.dst.val * 2 ^ 8 + r.src.val * 2 ^ 12 + r.off.toNat * 2 ^ 16
      + r.imm.toNat * 2 ^ 32)

theorem ofWord_toWord (r : RawSvmInstr) : ofWord (toWord r) = r := by
  cases r with | mk opc dst src off imm =>
  have hOpc : opc.toNat < 256 := opc.toBitVec.isLt
  have hDst : dst.val < 16 := dst.isLt
  have hSrc : src.val < 16 := src.isLt
  have hOff : off.toNat < 65536 := off.toBitVec.isLt
  have hImm : imm.toNat < 4294967296 := imm.toBitVec.isLt
  let n : Nat := opc.toNat + dst.val * 2 ^ 8 + src.val * 2 ^ 12 +
    off.toNat * 2 ^ 16 + imm.toNat * 2 ^ 32
  have hnLt : n < 2 ^ 64 := by omega
  have hW : (UInt64.ofNat n).toNat = n := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt hnLt
  have h1 : (UInt64.ofNat n).toUInt8 = opc := by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (UInt64.ofNat n).toNat % 256 = opc.toNat
    rw [hW]; omega
  have h2 : (⟨((UInt64.ofNat n >>> 8) &&& 15).toNat,
      Nat.lt_of_le_of_lt (m := (15 : UInt64).toNat)
        (by rw [UInt64.toNat_and]; exact Nat.and_le_right) (by decide)⟩ : SvmReg) = dst := by
    apply Fin.ext
    change ((UInt64.ofNat n >>> 8) &&& 15).toNat = dst.val
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight]
    have hSh : (8 : UInt64).toNat % 64 = 8 := by decide
    have h15 : (15 : UInt64).toNat = 15 := by decide
    rw [hSh, h15, hW, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod _ 4]
    omega
  have h3 : (⟨((UInt64.ofNat n >>> 12) &&& 15).toNat,
      Nat.lt_of_le_of_lt (m := (15 : UInt64).toNat)
        (by rw [UInt64.toNat_and]; exact Nat.and_le_right) (by decide)⟩ : SvmReg) = src := by
    apply Fin.ext
    change ((UInt64.ofNat n >>> 12) &&& 15).toNat = src.val
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight]
    have hSh : (12 : UInt64).toNat % 64 = 12 := by decide
    have h15 : (15 : UInt64).toNat = 15 := by decide
    rw [hSh, h15, hW, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod _ 4]
    omega
  have h4 : (UInt64.ofNat n >>> 16).toUInt16 = off := by
    apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (UInt64.ofNat n >>> 16).toNat % 65536 = off.toNat
    rw [UInt64.toNat_shiftRight]
    have hSh : (16 : UInt64).toNat % 64 = 16 := by decide
    rw [hSh, hW, Nat.shiftRight_eq_div_pow]
    omega
  have h5 : (UInt64.ofNat n >>> 32).toUInt32 = imm := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (UInt64.ofNat n >>> 32).toNat % 4294967296 = imm.toNat
    rw [UInt64.toNat_shiftRight]
    have hSh : (32 : UInt64).toNat % 64 = 32 := by decide
    rw [hSh, hW, Nat.shiftRight_eq_div_pow]
    omega
  change RawSvmInstr.mk (UInt64.ofNat n).toUInt8 _ _ (UInt64.ofNat n >>> 16).toUInt16
      (UInt64.ofNat n >>> 32).toUInt32 = RawSvmInstr.mk opc dst src off imm
  exact RawSvmInstr.mk.injEq _ _ _ _ _ _ _ _ _ _ |>.mpr ⟨h1, h2, h3, h4, h5⟩

end RawSvmInstr

inductive SvmWidth where
  | w32 | w64
  deriving DecidableEq, Repr

inductive SvmOperand where
  | reg (r : SvmReg)
  | imm (i : UInt32)
  deriving DecidableEq, Repr

inductive SvmAluOp where
  | add | sub | mul | div | or | and | lsh | rsh | mod | xor | mov | arsh
  deriving DecidableEq, Repr

inductive SvmPqrOp where
  | lmul | uhmul | udiv | urem | shmul | sdiv | srem
  deriving DecidableEq, Repr

inductive SvmCond where
  | eq | gt | ge | set | ne | sgt | sge | lt | le | slt | sle
  deriving DecidableEq, Repr

inductive SvmMemSz where
  | b | h | w | q
  deriving DecidableEq, Repr

@[expose] def SvmMemSz.bytes : SvmMemSz → Nat
  | .b => 1 | .h => 2 | .w => 4 | .q => 8

/-- Full decoded sBPF instruction AST (13 instruction families matching `ar-lean-svm`). -/
inductive SvmInstr where
  | alu    (w : SvmWidth) (op : SvmAluOp) (dst : SvmReg) (src : SvmOperand)
  | neg    (w : SvmWidth) (dst : SvmReg)
  | pqr    (w : SvmWidth) (op : SvmPqrOp) (dst : SvmReg) (src : SvmOperand)
  | hor64  (dst : SvmReg) (imm : UInt32)
  | lddw   (dst : SvmReg) (immLo : UInt32)
  | endian (big : Bool) (dst : SvmReg) (bits : UInt32)
  | load   (sz : SvmMemSz) (dst src : SvmReg) (off : UInt16)
  | store  (sz : SvmMemSz) (dst : SvmReg) (off : UInt16) (src : SvmOperand)
  | ja     (off : UInt16)
  | jmp    (w : SvmWidth) (c : SvmCond) (dst : SvmReg) (src : SvmOperand) (off : UInt16)
  | call   (src : SvmReg) (imm : UInt32)
  | callx  (dst src : SvmReg) (imm : UInt32)
  | exit
  deriving DecidableEq, Repr

/-- Full version-parametric Firedancer/Agave sBPF opcode decoder (ported from `Decode.lean`). -/
@[expose] def decodeSvm (v : SvmVersion) (r : RawSvmInstr) : Option SvmInstr :=
  let d := r.dst
  let s := r.src
  let o := r.off
  let i := r.imm
  let R := SvmOperand.reg s
  let I := SvmOperand.imm i
  let mm := v.moveMemoryIxClasses
  let pqr := v.enablePqr
  let j32 := v.enableJmp32
  let on (c : Bool) (x : SvmInstr) : Option SvmInstr := if c then some x else none
  let shared (c : SvmCond) (src : SvmOperand) (q : SvmInstr) : Option SvmInstr :=
    if j32 then some (.jmp .w32 c d src o) else if pqr then some q else none
  match r.opc.toNat with
  | 0x04 => some (.alu .w32 .add d I)
  | 0x05 => some (.ja o)
  | 0x07 => some (.alu .w64 .add d I)
  | 0x0c => some (.alu .w32 .add d R)
  | 0x0f => some (.alu .w64 .add d R)
  | 0x14 => some (.alu .w32 .sub d I)
  | 0x15 => some (.jmp .w64 .eq d I o)
  | 0x16 => on j32 (.jmp .w32 .eq d I o)
  | 0x17 => some (.alu .w64 .sub d I)
  | 0x18 => on (!v.disableLddw) (.lddw d i)
  | 0x1c => some (.alu .w32 .sub d R)
  | 0x1d => some (.jmp .w64 .eq d R o)
  | 0x1e => on j32 (.jmp .w32 .eq d R o)
  | 0x1f => some (.alu .w64 .sub d R)
  | 0x24 => on (!pqr) (.alu .w32 .mul d I)
  | 0x25 => some (.jmp .w64 .gt d I o)
  | 0x26 => on j32 (.jmp .w32 .gt d I o)
  | 0x27 => some (if mm then .store .b d o I else .alu .w64 .mul d I)
  | 0x2c => some (if mm then .load .b d s o else .alu .w32 .mul d R)
  | 0x2d => some (.jmp .w64 .gt d R o)
  | 0x2e => on j32 (.jmp .w32 .gt d R o)
  | 0x2f => some (if mm then .store .b d o R else .alu .w64 .mul d R)
  | 0x34 => on (!pqr) (.alu .w32 .div d I)
  | 0x35 => some (.jmp .w64 .ge d I o)
  | 0x36 => shared .ge I (.pqr .w64 .uhmul d I)
  | 0x37 => some (if mm then .store .h d o I else .alu .w64 .div d I)
  | 0x3c => some (if mm then .load .h d s o else .alu .w32 .div d R)
  | 0x3d => some (.jmp .w64 .ge d R o)
  | 0x3e => shared .ge R (.pqr .w64 .uhmul d R)
  | 0x3f => some (if mm then .store .h d o R else .alu .w64 .div d R)
  | 0x44 => some (.alu .w32 .or d I)
  | 0x45 => some (.jmp .w64 .set d I o)
  | 0x46 => shared .set I (.pqr .w32 .udiv d I)
  | 0x47 => some (.alu .w64 .or d I)
  | 0x4c => some (.alu .w32 .or d R)
  | 0x4d => some (.jmp .w64 .set d R o)
  | 0x4e => shared .set R (.pqr .w32 .udiv d R)
  | 0x4f => some (.alu .w64 .or d R)
  | 0x54 => some (.alu .w32 .and d I)
  | 0x55 => some (.jmp .w64 .ne d I o)
  | 0x56 => shared .ne I (.pqr .w64 .udiv d I)
  | 0x57 => some (.alu .w64 .and d I)
  | 0x5c => some (.alu .w32 .and d R)
  | 0x5d => some (.jmp .w64 .ne d R o)
  | 0x5e => shared .ne R (.pqr .w64 .udiv d R)
  | 0x5f => some (.alu .w64 .and d R)
  | 0x61 => on (!mm) (.load .w d s o)
  | 0x62 => on (!mm) (.store .w d o I)
  | 0x63 => on (!mm) (.store .w d o R)
  | 0x64 => some (.alu .w32 .lsh d I)
  | 0x65 => some (.jmp .w64 .sgt d I o)
  | 0x66 => shared .sgt I (.pqr .w32 .urem d I)
  | 0x67 => some (.alu .w64 .lsh d I)
  | 0x69 => on (!mm) (.load .h d s o)
  | 0x6a => on (!mm) (.store .h d o I)
  | 0x6b => on (!mm) (.store .h d o R)
  | 0x6c => some (.alu .w32 .lsh d R)
  | 0x6d => some (.jmp .w64 .sgt d R o)
  | 0x6e => shared .sgt R (.pqr .w32 .urem d R)
  | 0x6f => some (.alu .w64 .lsh d R)
  | 0x71 => on (!mm) (.load .b d s o)
  | 0x72 => on (!mm) (.store .b d o I)
  | 0x73 => on (!mm) (.store .b d o R)
  | 0x74 => some (.alu .w32 .rsh d I)
  | 0x75 => some (.jmp .w64 .sge d I o)
  | 0x76 => shared .sge I (.pqr .w64 .urem d I)
  | 0x77 => some (.alu .w64 .rsh d I)
  | 0x79 => on (!mm) (.load .q d s o)
  | 0x7a => on (!mm) (.store .q d o I)
  | 0x7b => on (!mm) (.store .q d o R)
  | 0x7c => some (.alu .w32 .rsh d R)
  | 0x7d => some (.jmp .w64 .sge d R o)
  | 0x7e => shared .sge R (.pqr .w64 .urem d R)
  | 0x7f => some (.alu .w64 .rsh d R)
  | 0x84 => on (!v.disableNeg) (.neg .w32 d)
  | 0x85 => some (.call s i)
  | 0x86 => on pqr (.pqr .w32 .lmul d I)
  | 0x87 => some (if mm then .store .w d o I else .neg .w64 d)
  | 0x8c => on mm (.load .w d s o)
  | 0x8d => some (.callx d s i)
  | 0x8e => on pqr (.pqr .w32 .lmul d R)
  | 0x8f => on mm (.store .w d o R)
  | 0x94 => on (!pqr) (.alu .w32 .mod d I)
  | 0x95 => some .exit
  | 0x96 => on pqr (.pqr .w64 .lmul d I)
  | 0x97 => some (if mm then .store .q d o I else .alu .w64 .mod d I)
  | 0x9c => some (if mm then .load .q d s o else .alu .w32 .mod d R)
  | 0x9e => on pqr (.pqr .w64 .lmul d R)
  | 0x9f => some (if mm then .store .q d o R else .alu .w64 .mod d R)
  | 0xa4 => some (.alu .w32 .xor d I)
  | 0xa5 => some (.jmp .w64 .lt d I o)
  | 0xa6 => on j32 (.jmp .w32 .lt d I o)
  | 0xa7 => some (.alu .w64 .xor d I)
  | 0xac => some (.alu .w32 .xor d R)
  | 0xad => some (.jmp .w64 .lt d R o)
  | 0xae => on j32 (.jmp .w32 .lt d R o)
  | 0xaf => some (.alu .w64 .xor d R)
  | 0xb4 => some (.alu .w32 .mov d I)
  | 0xb5 => some (.jmp .w64 .le d I o)
  | 0xb6 => shared .le I (.pqr .w64 .shmul d I)
  | 0xb7 => some (.alu .w64 .mov d I)
  | 0xbc => some (.alu .w32 .mov d R)
  | 0xbd => some (.jmp .w64 .le d R o)
  | 0xbe => shared .le R (.pqr .w64 .shmul d R)
  | 0xbf => some (.alu .w64 .mov d R)
  | 0xc4 => some (.alu .w32 .arsh d I)
  | 0xc5 => some (.jmp .w64 .slt d I o)
  | 0xc6 => shared .slt I (.pqr .w32 .sdiv d I)
  | 0xc7 => some (.alu .w64 .arsh d I)
  | 0xcc => some (.alu .w32 .arsh d R)
  | 0xcd => some (.jmp .w64 .slt d R o)
  | 0xce => shared .slt R (.pqr .w32 .sdiv d R)
  | 0xcf => some (.alu .w64 .arsh d R)
  | 0xd4 => on (!v.disableLe) (.endian false d i)
  | 0xd5 => some (.jmp .w64 .sle d I o)
  | 0xd6 => shared .sle I (.pqr .w64 .sdiv d I)
  | 0xdc => some (.endian true d i)
  | 0xdd => some (.jmp .w64 .sle d R o)
  | 0xde => shared .sle R (.pqr .w64 .sdiv d R)
  | 0xe6 => on pqr (.pqr .w32 .srem d I)
  | 0xee => on pqr (.pqr .w32 .srem d R)
  | 0xf6 => on pqr (.pqr .w64 .srem d I)
  | 0xf7 => on v.disableLddw (.hor64 d i)
  | 0xfe => on pqr (.pqr .w64 .srem d R)
  | _ => none

/-- Authoritative `SBPFv3` instruction word decoder. -/
@[expose] def decodeSvmV3 (w : UInt64) : Option SvmInstr :=
  decodeSvm .v3 (RawSvmInstr.ofWord w)

/-- Authoritative `SBPFv2` instruction word decoder (enabling PQR & `hor64` slots). -/
@[expose] def decodeSvmV2 (w : UInt64) : Option SvmInstr :=
  decodeSvm .v2 (RawSvmInstr.ofWord w)

/-! ## 3. ALU, PQR, Endian, & Branch Semantics (Exact Fault Semantics) -/

/-- sBPF architectural fault tags mapped cleanly into `Aurora.Lift` fault codes. -/
@[expose] def faultDivByZero        : Nat := 10
@[expose] def faultDivOverflow      : Nat := 11
@[expose] def faultExecutionOverrun : Nat := 12
abbrev faultExecOverrun := faultExecutionOverrun
@[expose] def faultUnsupportedInstr : Nat := 13
@[expose] def faultInvalidInstr     : Nat := 14
@[expose] def faultCallOutsideText  : Nat := 15

/-- Pure 64-bit / 32-bit legacy ALU evaluation (`none` = divide-by-zero). -/
@[expose] def svmAluEval (v : SvmVersion) (w : SvmWidth) (op : SvmAluOp)
    (isImm : Bool) (d s : UInt64) : Except Nat UInt64 :=
  match w with
  | .w64 =>
    match op with
    | .add  => .ok (d + s)
    | .sub  => .ok (if isImm && v.swapSubRegImmOperands then s - d else d - s)
    | .mul  => .ok (d * s)
    | .div  => if s == 0 then .error faultDivByZero else .ok (d / s)
    | .or   => .ok (d ||| s)
    | .and  => .ok (d &&& s)
    | .lsh  => .ok (d <<< (s % 64))
    | .rsh  => .ok (d >>> (s % 64))
    | .mod  => if s == 0 then .error faultDivByZero else .ok (d % s)
    | .xor  => .ok (d ^^^ s)
    | .mov  => .ok s
    | .arsh => .ok (d.toInt64 >>> (s % 64).toInt64).toUInt64
  | .w32 =>
    let a := lo32 d
    let b := lo32 s
    let ext (x : UInt32) : UInt64 := if v.explicitSignExtensionOfResults then zx32 x else sx32 x
    match op with
    | .add  => .ok (ext (a + b))
    | .sub  => .ok (ext (if isImm && v.swapSubRegImmOperands then b - a else a - b))
    | .mul  => .ok (sx32 (a * b))
    | .div  => if b == 0 then .error faultDivByZero else .ok (zx32 (a / b))
    | .or   => .ok (zx32 (a ||| b))
    | .and  => .ok (zx32 (a &&& b))
    | .lsh  => .ok (zx32 (a <<< (b % 32)))
    | .rsh  => .ok (zx32 (a >>> (b % 32)))
    | .mod  => if b == 0 then .error faultDivByZero else .ok (zx32 (a % b))
    | .xor  => .ok (zx32 (a ^^^ b))
    | .mov  => .ok (if !isImm && v.explicitSignExtensionOfResults then sx32 b else zx32 b)
    | .arsh => .ok (zx32 (a.toInt32 >>> (b % 32).toInt32).toUInt32)

/-- `neg` evaluation (`0x84` 32-bit, `0x87` 64-bit). -/
@[expose] def svmNegEval (w : SvmWidth) (d : UInt64) : UInt64 :=
  match w with
  | .w32 => zx32 (-(lo32 d))
  | .w64 => -d

/-- Total ALU value helper returning `0` on fault (used after `gammaMux` fault checks). -/
@[expose] def svmAluVal (v : SvmVersion) (w : SvmWidth) (op : SvmAluOp)
    (isImm : Bool) (d s : UInt64) : UInt64 :=
  match svmAluEval v w op isImm d s with
  | .ok x => x
  | .error _ => 0

/-- Signed 64-bit division/remainder guarding both divide-by-zero and `INT64_MIN / -1`. -/
@[expose] def signedDiv64 (op : Int64 → Int64 → Int64) (a b : Int64) : Except Nat Int64 :=
  if b == 0 then .error faultDivByZero
  else if a == Int64.minValue && b == (-1 : Int64) then .error faultDivOverflow
  else .ok (op a b)

/-- Signed 32-bit division/remainder guarding both divide-by-zero and `INT32_MIN / -1`. -/
@[expose] def signedDiv32 (op : Int32 → Int32 → Int32) (a b : Int32) : Except Nat Int32 :=
  if b == 0 then .error faultDivByZero
  else if a == Int32.minValue && b == (-1 : Int32) then .error faultDivOverflow
  else .ok (op a b)

/-- Full `PqrOp` evaluation (`lmul, uhmul, udiv, urem, shmul, sdiv, srem`) with exact
divide-by-zero and `INT64_MIN / -1` / `INT32_MIN / -1` signed overflow fault semantics. -/
@[expose] def svmPqrEval (w : SvmWidth) (op : SvmPqrOp) (d ss sz : UInt64) : Except Nat UInt64 :=
  match w with
  | .w64 =>
    match op with
    | .lmul  => .ok (d * ss)
    | .uhmul => .ok (umulHi d sz)
    | .udiv  => if sz == 0 then .error faultDivByZero else .ok (d / sz)
    | .urem  => if sz == 0 then .error faultDivByZero else .ok (d % sz)
    | .shmul => .ok (smulHi d ss)
    | .sdiv  =>
      match signedDiv64 (· / ·) d.toInt64 ss.toInt64 with
      | .ok q => .ok q.toUInt64
      | .error e => .error e
    | .srem  =>
      match signedDiv64 (· % ·) d.toInt64 ss.toInt64 with
      | .ok r => .ok r.toUInt64
      | .error e => .error e
  | .w32 =>
    let a := lo32 d
    let b := lo32 ss
    match op with
    | .lmul  => .ok (zx32 (a * b))
    | .udiv  => if b == 0 then .error faultDivByZero else .ok (zx32 (a / b))
    | .urem  => if b == 0 then .error faultDivByZero else .ok (zx32 (a % b))
    | .sdiv  =>
      match signedDiv32 (· / ·) a.toInt32 b.toInt32 with
      | .ok q => .ok (zx32 q.toUInt32)
      | .error e => .error e
    | .srem  =>
      match signedDiv32 (· % ·) a.toInt32 b.toInt32 with
      | .ok r => .ok (zx32 r.toUInt32)
      | .error e => .error e
    | .uhmul | .shmul => .error faultUnsupportedInstr

/-- Exact `INT64_MIN / -1` signed overflow fault theorem for `PqrOp.sdiv` and `PqrOp.srem`. -/
theorem svmPqrEval_int64Min_div_neg1_faults :
    svmPqrEval .w64 .sdiv Int64.minValue.toUInt64 ((-1 : Int64).toUInt64) ((-1 : Int64).toUInt64) =
      .error faultDivOverflow ∧
    svmPqrEval .w64 .srem Int64.minValue.toUInt64 ((-1 : Int64).toUInt64) ((-1 : Int64).toUInt64) =
      .error faultDivOverflow ∧
    svmPqrEval .w64 .udiv 42 0 0 = .error faultDivByZero ∧
    svmPqrEval .w64 .sdiv 42 0 0 = .error faultDivByZero :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Byte-swap / endianness instruction evaluation (`0xd4`, `0xdc`). -/
@[expose] def svmEndianEval (big : Bool) (bits : UInt32) (d : UInt64) : Except Nat UInt64 :=
  match bits.toNat with
  | 16 => .ok (if big then bswap16 d.toUInt16 else d.toUInt16).toUInt64
  | 32 => .ok (if big then bswap32 d.toUInt32 else d.toUInt32).toUInt64
  | 64 => .ok (if big then bswap64 d else d)
  | _  => .error faultInvalidInstr

/-- Evaluate all 11 branch conditions on 64-bit operands. -/
@[expose] def svmCondEval64 (c : SvmCond) (a b : UInt64) : Bool :=
  match c with
  | .eq  => a == b
  | .gt  => b < a
  | .ge  => b ≤ a
  | .set => (a &&& b) != 0
  | .ne  => a != b
  | .sgt => b.toInt64 < a.toInt64
  | .sge => b.toInt64 ≤ a.toInt64
  | .lt  => a < b
  | .le  => a ≤ b
  | .slt => a.toInt64 < b.toInt64
  | .sle => a.toInt64 ≤ b.toInt64

/-- Evaluate all 11 branch conditions on 32-bit operands (SIMD-0377 JMP32). -/
@[expose] def svmCondEval32 (c : SvmCond) (a b : UInt32) : Bool :=
  match c with
  | .eq  => a == b
  | .gt  => b < a
  | .ge  => b ≤ a
  | .set => (a &&& b) != 0
  | .ne  => a != b
  | .sgt => b.toInt32 < a.toInt32
  | .sge => b.toInt32 ≤ a.toInt32
  | .lt  => a < b
  | .le  => a ≤ b
  | .slt => a.toInt32 < b.toInt32
  | .sle => a.toInt32 ≤ b.toInt32

/-- Evaluate branch condition at width `w`. -/
@[expose] def svmCondEval (w : SvmWidth) (c : SvmCond) (a b : UInt64) : Bool :=
  match w with
  | .w64 => svmCondEval64 c a b
  | .w32 => svmCondEval32 c (lo32 a) (lo32 b)

/-- Target PC of a relative branch (`(pc + sx16 off + 1).toNat`). -/
@[expose] def svmJumpTarget (pc : Nat) (off : UInt16) : Nat :=
  (UInt64.ofNat pc + sx16 off + 1).toNat

/-! ## 4. Bounded 5-Region `SvmMemory` & 64-Frame Call Stack -/

/-- `FD_VM_STACK_FRAME_MAX`: 64 nested call frames. -/
@[expose] def maxCallDepth : Nat := 64

/-- `FD_VM_STACK_FRAME_SZ`: 4096 bytes per stack frame. -/
@[expose] def stackFrameSize : Nat := 4096

/-- `FD_VM_STACK_MAX`: `64 * 4096 = 262,144` bytes total stack. -/
@[expose] def stackMax : Nat := maxCallDepth * stackFrameSize

/-- `FD_RUNTIME_ACC_SZ_MAX`: 10 MiB max account region size. -/
@[expose] def accSzMax : Nat := 10 * 1024 * 1024

/-- `FD_MAX_ACCOUNT_DATA_GROWTH_PER_TRANSACTION`: 20 MiB max txn growth. -/
@[expose] def maxAccountDataGrowthPerTxn : Nat := 2 * accSzMax

@[expose] def stackRegionStart : UInt64 := 0x200000000
@[expose] def inputRegionStart : UInt64 := 0x400000000

/-- One sub-region of region 4 (`inputs`), matching `ar-lean-svm/Svm/Spec/Sbpf/Memory.lean`. -/
structure InputRegion where
  vaddrOffset          : Nat
  data                 : ByteArray
  addressSpaceReserved : Nat
  writable             : Bool
  hostBase             : Nat := 0

/-- Bounded 5-region sBPF memory (`rodata`, `stack`, `heap`, `inputs` array). -/
structure SvmMemory where
  rodata      : ByteArray
  stack       : ByteArray
  heap        : ByteArray
  inputs      : Array InputRegion
  resizeDelta : Int := 0

inductive SvmRegionId where
  | unmapped
  | rodata
  | stack
  | heap
  | input (idx : Nat)
  deriving DecidableEq, Repr

structure SvmLoc where
  region : SvmRegionId
  off    : Nat
  deriving DecidableEq, Repr

structure SvmMemCfg where
  lowerRodata : Bool := true
  stackGaps   : Bool := false
  vasAdjust   : Bool := false
  deriving DecidableEq, Repr

namespace SvmMemory

@[expose] def empty : SvmMemory :=
  { rodata := .empty, stack := .empty, heap := .empty, inputs := #[] }

@[expose] def bytes (m : SvmMemory) : SvmRegionId → ByteArray
  | .unmapped => ByteArray.empty
  | .rodata   => m.rodata
  | .stack    => m.stack
  | .heap     => m.heap
  | .input i  => (m.inputs[i]?.map (·.data)).getD ByteArray.empty

@[expose] def setBytes (m : SvmMemory) (r : SvmRegionId) (b : ByteArray) : SvmMemory :=
  match r with
  | .unmapped | .rodata => m
  | .stack   => { m with stack := b }
  | .heap    => { m with heap := b }
  | .input i => { m with inputs := m.inputs.modify i fun x => { x with data := b } }

@[expose] def inputIdx (m : SvmMemory) (offset : Nat) : Nat :=
  (m.inputs.findIdx? fun r => offset < r.vaddrOffset + r.addressSpaceReserved).getD
    (m.inputs.size - 1)

/-- Bounded 5-region virtual-to-buffer translation:
- Region 0: `rodata` when `cfg.lowerRodata = true` (sBPF v3+), read-only;
- Region 1: `rodata` when `cfg.lowerRodata = false` (v0–v2), else unmapped;
- Region 2: `stack` (`64 * 4096` bytes max, with optional v0 stack gaps);
- Region 3: `heap` (`ByteArray`);
- Region 4: `inputs` (`Array InputRegion`), checking `sz ≤ r.data.size - off` and `writable`! -/
@[expose] def translate (cfg : SvmMemCfg) (m : SvmMemory) (vaddr : UInt64)
    (sz : Nat) (write : Bool) : Option SvmLoc :=
  let region := (vaddr >>> 32).toNat
  let offset := (vaddr &&& 0xffffffff).toNat
  let flat (rid : SvmRegionId) (size off : Nat) : Option SvmLoc :=
    if sz ≤ size - min off size then some ⟨rid, off⟩ else none
  let rodata : Option SvmLoc := flat .rodata (if write then 0 else m.rodata.size) offset
  let unmapped : Option SvmLoc := flat .unmapped 0 offset
  match region with
  | 0 => if cfg.lowerRodata then rodata else unmapped
  | 1 => if cfg.lowerRodata then unmapped else rodata
  | 2 =>
    let stackBound := min m.stack.size stackMax
    if cfg.stackGaps then
      if (offset / 0x1000) % 2 = 1 then none
      else flat .stack stackBound ((offset / 0x1000) * 0x800 + offset % 0x1000)
    else flat .stack stackBound offset
  | 3 => flat .heap m.heap.size offset
  | 4 =>
    let idx := m.inputIdx offset
    match m.inputs[idx]? with
    | none => none
    | some r =>
      if offset < r.vaddrOffset then none
      else
        let relOff := offset - r.vaddrOffset
        let inRegion := r.data.size - relOff
        if sz > inRegion then none
        else if write && !r.writable then none
        else some ⟨.input idx, relOff⟩
  | _ => unmapped

/-- Grow writable input sub-region on OOB write under `vasAdjust`. -/
@[expose] def growForWrite (cfg : SvmMemCfg) (m : SvmMemory) (vaddr : UInt64)
    (sz : Nat) : SvmMemory :=
  if !cfg.vasAdjust || vaddr >>> 32 ≠ 4 then m
  else
    let offset := (vaddr &&& 0xffffffff).toNat
    let idx := m.inputIdx offset
    match m.inputs[idx]? with
    | none => m
    | some r =>
      if offset < r.vaddrOffset then m
      else
        let relOff := offset - r.vaddrOffset
        let requested := relOff + sz
        if sz ≤ r.data.size - relOff then m
        else if !r.writable || requested > r.addressSpaceReserved then m
        else
          let remaining := ((maxAccountDataGrowthPerTxn : Int) - m.resizeDelta).toNat
          let newSz := min (min r.addressSpaceReserved accSzMax) (r.data.size + remaining)
          if newSz ≤ r.data.size then m
          else
            let grown := r.data ++ zeroBytes (newSz - r.data.size)
            { m with
              resizeDelta := m.resizeDelta + ((newSz - r.data.size : Nat) : Int)
              inputs := m.inputs.set! idx { r with data := grown } }

@[expose] def load (m : SvmMemory) (l : SvmLoc) (n : Nat) : UInt64 :=
  loadLE64 (m.bytes l.region) l.off n

@[expose] def store (m : SvmMemory) (l : SvmLoc) (n : Nat) (v : UInt64) : SvmMemory :=
  m.setBytes l.region (storeLE64 (m.bytes l.region) l.off v n)

end SvmMemory

/-- Writing to region 0 (`rodata` under `SBPFv3` `lowerRodata = true`) with `sz > 0` always faults. -/
theorem svmMemory_rodata_write_faults (m : SvmMemory) (off : UInt32) (sz : Nat) (hSz : 0 < sz) :
    m.translate { lowerRodata := true, stackGaps := false, vasAdjust := false }
      (zx32 off) sz true = none := by
  unfold SvmMemory.translate zx32
  have hReg : (off.toUInt64 >>> 32).toNat = 0 := by
    rw [UInt64.toNat_shiftRight]
    have hSh : (32 : UInt64).toNat % 64 = 32 := by decide
    have hLt : off.toUInt64.toNat < 2 ^ 32 := off.toBitVec.isLt
    rw [hSh, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt hLt
  rw [hReg]
  simp only [↓reduceIte, Nat.min_zero, Nat.sub_zero]
  have hNotLe : ¬ (sz ≤ 0) := by omega
  simp [hNotLe]

/-- Callee-saved call frame pushed on `call`/`callx` and restored on `exit`. -/
structure SvmFrame where
  r6    : UInt64
  r7    : UInt64
  r8    : UInt64
  r9    : UInt64
  r10   : UInt64
  retPc : Nat
  deriving DecidableEq, Repr, Inhabited

@[expose] def SvmFrame.zero : SvmFrame := ⟨0, 0, 0, 0, 0, 0⟩

/-! ## 5. Syscalls, `SvmProgram`, `SvmV3State`, & Authoritative Reference Step -/

/-- Recognized Solana runtime syscalls dispatched via SIMD-0178 `call src=0 imm`. -/
inductive SvmSyscallKind where
  | solKeccak256
  | solBlake3
  | custom (key : UInt32)
  deriving DecidableEq, Repr

/-- Murmur3-32 keys for `sol_keccak256` and `sol_blake3`. -/
@[expose] def syscallKeyKeccak256 : UInt32 := 0xd7793abb
@[expose] def syscallKeyBlake3    : UInt32 := 0x17e40350

@[expose] def classifySyscall (key : UInt32) : SvmSyscallKind :=
  if key == syscallKeyKeccak256 then .solKeccak256
  else if key == syscallKeyBlake3 then .solBlake3
  else .custom key

/-- Environment request emitted by `svmV3Machine` when executing a syscall instruction. -/
structure SvmSyscallReq where
  key  : UInt32
  kind : SvmSyscallKind
  deriving DecidableEq, Repr

@[expose] def mkSyscallReq (key : UInt32) : SvmSyscallReq :=
  { key := key, kind := classifySyscall key }

/-- Immutable sBPF program configuration (matches `ar-lean-svm` `Svm.Program`). -/
structure SvmProgram where
  version    : SvmVersion := .v3
  text       : Array UInt64
  entryPc    : Nat := 0
  textOff    : Nat := 0
  isCalldest : Nat → Bool := fun _ => false
  isSyscall  : UInt32 → Bool := fun k => k == syscallKeyKeccak256 || k == syscallKeyBlake3
  vasAdjust  : Bool := false

namespace SvmProgram

@[expose] def stackGaps (p : SvmProgram) : Bool :=
  p.version.stackFrameGaps && !p.vasAdjust

@[expose] def stackBump (p : SvmProgram) : Nat :=
  if p.stackGaps then 2 * stackFrameSize
  else if p.version.manualStackFrameBump then 0
  else stackFrameSize

@[expose] def memCfg (p : SvmProgram) : SvmMemCfg :=
  { lowerRodata := p.version.lowerRodataVaddr
    stackGaps   := p.stackGaps
    vasAdjust   := p.vasAdjust }

@[expose] def instrAt (p : SvmProgram) (pc : Nat) : Option SvmInstr :=
  match p.text[pc]? with
  | none => none
  | some w => decodeSvm p.version (RawSvmInstr.ofWord w)

end SvmProgram

/-- Full architectural `SBPFv3` VM state (`r0..r15`, 64-bit `pc`, 64-frame call stack,
5-region memory, pre-instruction `cu` meter, and program). -/
structure SvmV3State where
  regs   : SvmReg → UInt64
  pc     : UInt64
  frames : List SvmFrame
  mem    : SvmMemory
  cu     : Nat
  prog   : SvmProgram

@[expose] def setRegFn (regs : SvmReg → UInt64) (r : SvmReg) (v : UInt64) : SvmReg → UInt64 :=
  fun q => if decide (q = r) then v else regs q

@[expose] def SvmOperand.evalSx (o : SvmOperand) (regs : SvmReg → UInt64) : UInt64 :=
  match o with
  | .reg r => regs r
  | .imm i => sx32 i

@[expose] def SvmOperand.evalZx (o : SvmOperand) (regs : SvmReg → UInt64) : UInt64 :=
  match o with
  | .reg r => regs r
  | .imm i => zx32 i

@[expose] def SvmOperand.isImm : SvmOperand → Bool
  | .imm _ => true
  | .reg _ => false

/-- Push a callee-saved frame (`r6..r10`, `pc`), advancing `r10` by `p.stackBump`, or fault
`faultCallDepth` once `frames.length + 1 ≥ maxCallDepth` (`64`). -/
@[expose] def pushFrame (p : SvmProgram) (regs : SvmReg → UInt64) (pc : Nat)
    (frames : List SvmFrame) : Except Nat ((SvmReg → UInt64) × List SvmFrame) :=
  if frames.length + 1 ≥ maxCallDepth then .error faultCallDepth
  else
    let fr : SvmFrame :=
      { r6 := regs ⟨6, by decide⟩, r7 := regs ⟨7, by decide⟩,
        r8 := regs ⟨8, by decide⟩, r9 := regs ⟨9, by decide⟩,
        r10 := regs ⟨10, by decide⟩, retPc := pc }
    let regs' := setRegFn regs ⟨10, by decide⟩ (regs ⟨10, by decide⟩ + UInt64.ofNat p.stackBump)
    .ok (regs', fr :: frames)

/-- Push-frame call-depth overflow theorem: depth `63` (64th nested call) faults `faultCallDepth`. -/
theorem pushFrame_faults_at_maxCallDepth (p : SvmProgram) (regs : SvmReg → UInt64)
    (pc : Nat) (frames : List SvmFrame) (hDepth : frames.length + 1 ≥ maxCallDepth) :
    pushFrame p regs pc frames = .error faultCallDepth := by
  unfold pushFrame
  simp [hDepth]

/-- Entrypoint hash (`murmur3 "entrypoint"` = `0x71e3cf81`). -/
@[expose] def entrypointKey : UInt32 := 0x71e3cf81

/-- Resolution classification of `call src imm` (SIMD-0178 static syscalls in v3 + pre-v3 `pchashInverse`). -/
inductive CallResolution where
  | syscall      (req : SvmSyscallReq)
  | internalCall (target : Nat)
  | fault        (code : Nat)
  deriving DecidableEq, Repr

@[expose] def resolveCall (p : SvmProgram) (pc : Nat) (framesLen : Nat)
    (src : SvmReg) (imm : UInt32) : CallResolution :=
  if p.version.staticSyscalls then
    if src.val == 0 then
      if p.isSyscall imm then .syscall (mkSyscallReq imm)
      else .fault faultUnsupportedInstr
    else if src.val == 1 then
      let target : Int := (pc : Int) + imm.toInt32.toInt + 1
      if target < 0 || target ≥ (p.text.size : Int) then .fault faultUnsupportedInstr
      else if framesLen + 1 ≥ maxCallDepth then .fault faultCallDepth
      else .internalCall target.toNat
    else .fault faultUnsupportedInstr
  else if p.isSyscall imm then .syscall (mkSyscallReq imm)
  else if imm == entrypointKey then
    if framesLen + 1 ≥ maxCallDepth then .fault faultCallDepth
    else .internalCall p.entryPc
  else
    let target := (pchashInverse imm).toNat
    if target ≥ p.text.size || !p.isCalldest target then .fault faultUnsupportedInstr
    else if framesLen + 1 ≥ maxCallDepth then .fault faultCallDepth
    else .internalCall target

/-- Resolution of `callx dst src imm` target register & bounds check. -/
@[expose] def resolveCallxTarget (p : SvmProgram) (regs : SvmReg → UInt64)
    (dst src : SvmReg) (imm : UInt32) : Option Nat :=
  let vaddr :=
    if p.version.callxUsesSrcReg then regs src
    else if p.version.callxUsesDstReg then regs dst
    else regs ⟨imm.toNat % 16, Nat.mod_lt _ (by decide)⟩
  let region := (vaddr >>> 32).toNat
  let target := ((vaddr &&& 0xffffffff) - UInt64.ofNat p.textOff).toNat / 8
  if region ≠ 1 || target ≥ p.text.size then none else some target

/-- Authoritative single-step `SBPFv3` reference semantics (`cu = 0` ALWAYS faults
`faultOutOfMeter` before executing any instruction, matching `ar-lean-svm` pre-instruction metering). -/
@[expose] def svmV3RefExec (s : SvmV3State) (instr : SvmInstr) :
    IsaStepOutcome SvmV3State SvmSyscallReq :=
  if decide (1 ≤ s.cu) then
    let cu' := s.cu - 1
    let p := s.prog
    match instr with
    | .alu w op dst src =>
      match svmAluEval p.version w op src.isImm (s.regs dst) (src.evalSx s.regs) with
      | .error code => .fault code
      | .ok val =>
        .next { s with
          pc := s.pc + 1
          regs := setRegFn s.regs dst val
          cu := cu' }
    | .neg w dst =>
      .next { s with
        pc := s.pc + 1
        regs := setRegFn s.regs dst (svmNegEval w (s.regs dst))
        cu := cu' }
    | .pqr w op dst src =>
      match svmPqrEval w op (s.regs dst) (src.evalSx s.regs) (src.evalZx s.regs) with
      | .error code => .fault code
      | .ok val =>
        .next { s with
          pc := s.pc + 1
          regs := setRegFn s.regs dst val
          cu := cu' }
    | .hor64 dst imm =>
      .next { s with
        pc := s.pc + 1
        regs := setRegFn s.regs dst (s.regs dst ||| (zx32 imm <<< 32))
        cu := cu' }
    | .lddw dst lo =>
      match p.text[s.pc.toNat + 1]? with
      | none => .fault faultExecOverrun
      | some w2 =>
        let hi := (RawSvmInstr.ofWord w2).imm
        let val := zx32 lo ||| (zx32 hi <<< 32)
        .next { s with
          pc := s.pc + 2
          regs := setRegFn s.regs dst val
          cu := cu' }
    | .endian big dst bits =>
      match svmEndianEval big bits (s.regs dst) with
      | .error code => .fault code
      | .ok val =>
        .next { s with
          pc := s.pc + 1
          regs := setRegFn s.regs dst val
          cu := cu' }
    | .load sz dst src off =>
      let vaddr := s.regs src + sx16 off
      match s.mem.translate p.memCfg vaddr sz.bytes false with
      | none => .fault faultMemAccess
      | some loc =>
        let val := s.mem.load loc sz.bytes
        .next { s with
          pc := s.pc + 1
          regs := setRegFn s.regs dst val
          cu := cu' }
    | .store sz dst off src =>
      let vaddr := s.regs dst + sx16 off
      let mem1 := s.mem.growForWrite p.memCfg vaddr sz.bytes
      match mem1.translate p.memCfg vaddr sz.bytes true with
      | none => .fault faultMemAccess
      | some loc =>
        let mem2 := mem1.store loc sz.bytes (src.evalSx s.regs)
        .next { s with
          pc := s.pc + 1
          mem := mem2
          cu := cu' }
    | .ja off =>
      .next { s with
        pc := UInt64.ofNat (svmJumpTarget s.pc.toNat off)
        cu := cu' }
    | .jmp w c dst src off =>
      let taken := svmCondEval w c (s.regs dst) (src.evalSx s.regs)
      let nextPc := if taken then UInt64.ofNat (svmJumpTarget s.pc.toNat off) else s.pc + 1
      .next { s with pc := nextPc, cu := cu' }
    | .call src imm =>
      match resolveCall p s.pc.toNat s.frames.length src imm with
      | .fault code => .fault code
      | .syscall req =>
        .envCall req { s with
          pc := s.pc + 1
          cu := cu' }
      | .internalCall target =>
        let fr : SvmFrame :=
          { r6 := s.regs ⟨6, by decide⟩, r7 := s.regs ⟨7, by decide⟩,
            r8 := s.regs ⟨8, by decide⟩, r9 := s.regs ⟨9, by decide⟩,
            r10 := s.regs ⟨10, by decide⟩, retPc := s.pc.toNat }
        let regs' := setRegFn s.regs ⟨10, by decide⟩
          (s.regs ⟨10, by decide⟩ + UInt64.ofNat p.stackBump)
        .next { s with
          pc := UInt64.ofNat target
          regs := regs'
          frames := fr :: s.frames
          cu := cu' }
    | .callx dst src imm =>
      if s.frames.length + 1 ≥ maxCallDepth then .fault faultCallDepth
      else
        let fr : SvmFrame :=
          { r6 := s.regs ⟨6, by decide⟩, r7 := s.regs ⟨7, by decide⟩,
            r8 := s.regs ⟨8, by decide⟩, r9 := s.regs ⟨9, by decide⟩,
            r10 := s.regs ⟨10, by decide⟩, retPc := s.pc.toNat }
        let regs' := setRegFn s.regs ⟨10, by decide⟩
          (s.regs ⟨10, by decide⟩ + UInt64.ofNat p.stackBump)
        let tgtRegs := if p.version.callxUsesSrcReg then s.regs else regs'
        match resolveCallxTarget p tgtRegs dst src imm with
        | none => .fault faultCallOutsideText
        | some target =>
          .next { s with
            pc := UInt64.ofNat target
            regs := regs'
            frames := fr :: s.frames
            cu := cu' }
    | .exit =>
      match s.frames with
      | [] => .halted { s with cu := cu' } (s.regs 0).toNat
      | fr :: rest =>
        let r' :=
          setRegFn (setRegFn (setRegFn (setRegFn (setRegFn s.regs
            ⟨10, by decide⟩ fr.r10) ⟨9, by decide⟩ fr.r9)
            ⟨8, by decide⟩ fr.r8) ⟨7, by decide⟩ fr.r7) ⟨6, by decide⟩ fr.r6
        .next { s with
          pc := UInt64.ofNat (fr.retPc + 1)
          regs := r'
          frames := rest
          cu := cu' }
  else
    .fault faultOutOfMeter

@[expose] def svmV3RefStep (s : SvmV3State) : IsaStepOutcome SvmV3State SvmSyscallReq :=
  match s.prog.instrAt s.pc.toNat with
  | none =>
    if decide (1 ≤ s.cu) then
      .fault (if s.pc.toNat < s.prog.text.size then faultUnsupportedInstr else faultExecutionOverrun)
    else .fault faultOutOfMeter
  | some instr => svmV3RefExec s instr

/-- A metered outer return preserves the full register file and reports all 64 bits of r0. -/
theorem svmV3_exit_depth0_returns_r0 (s : SvmV3State) (hFr : s.frames = []) (hCu : 1 ≤ s.cu) :
    svmV3RefExec s .exit = .halted { s with cu := s.cu - 1 } (s.regs 0).toNat := by
  simp only [svmV3RefExec, hFr, decide_eq_true hCu, ↓reduceIte]

theorem svmV3_fetch_oob_faults_overrun (s : SvmV3State)
    (hPc : s.prog.text.size ≤ s.pc.toNat) (hCu : 1 ≤ s.cu) :
    svmV3RefStep s = .fault faultExecutionOverrun := by
  simp only [svmV3RefStep, SvmProgram.instrAt, Array.getElem?_eq_none hPc,
    decide_eq_true hCu, Nat.not_lt.mpr hPc, ↓reduceIte]

theorem svmV3_malformed_opcode_faults_unsupported (s : SvmV3State) (w : UInt64)
    (hWord : s.prog.text[s.pc.toNat]? = some w)
    (hBad : decodeSvm s.prog.version (RawSvmInstr.ofWord w) = none) (hCu : 1 ≤ s.cu) :
    svmV3RefStep s = .fault faultUnsupportedInstr := by
  have hPc : s.pc.toNat < s.prog.text.size := by
    by_cases h : s.pc.toNat < s.prog.text.size
    · exact h
    · rw [Array.getElem?_eq_none (Nat.le_of_not_lt h)] at hWord
      cases hWord
  simp only [svmV3RefStep, SvmProgram.instrAt, hWord, hBad, hPc, decide_eq_true hCu, ↓reduceIte]

/-- Authoritative `Aurora.Lift.Machine` instance for `SBPFv3`. -/
abbrev svmV3Machine : Aurora.Lift.Machine where
  State  := SvmV3State
  Op     := SvmInstr
  EnvReq := SvmSyscallReq
  fetch  := fun s => s.prog.instrAt s.pc.toNat
  step   := svmV3RefStep

/-! ## 6. `svmV3Sig : MachineSig` & Certified `svmV3Table : Table svmV3Machine svmV3Sig` -/

/-- Structured memory carrier inside `svmV3Sig.Mem` (bundles bounded 5-region `SvmMemory`,
64-frame call stack, immutable `SvmProgram`, and transient frame-staging slot). -/
structure SvmExecMem where
  mem          : SvmMemory
  frames       : List SvmFrame
  prog         : SvmProgram
  scratchFrame : SvmFrame := SvmFrame.zero

inductive SvmOp1 where
  | add1
  | add2
  | addOff       (off : UInt16)
  | neg          (w : SvmWidth)
  | hor64        (imm : UInt32)
  | lddwCombine  (lo : UInt32)
  | endian       (big : Bool) (bits : UInt32)
  | jumpTarget   (off : UInt16)
  | aluImm       (w : SvmWidth) (op : SvmAluOp) (imm : UInt32)
  | pqrImm       (w : SvmWidth) (op : SvmPqrOp) (imm : UInt32)
  | sx16Add      (off : UInt16)
  | u64Id
  deriving DecidableEq, Repr

inductive SvmOp2 where
  | addRaw
  | aluReg       (w : SvmWidth) (op : SvmAluOp)
  | aluRegV2     (w : SvmWidth) (op : SvmAluOp)
  | pqrReg       (w : SvmWidth) (op : SvmPqrOp)
  | aluVerImm    (w : SvmWidth) (op : SvmAluOp) (imm : UInt32)
  deriving DecidableEq, Repr

inductive SvmPredOp where
  | eqWord
  | neWord
  | cond          (w : SvmWidth) (c : SvmCond)
  | divByZero     (w : SvmWidth)
  | signedDivOvf  (w : SvmWidth)
  | endianValid
  deriving DecidableEq, Repr

inductive SvmFrameField where
  | r6 | r7 | r8 | r9 | r10 | retPcPlus1
  deriving DecidableEq, Repr

inductive SvmLoadOp where
  | memCanLoad   (sz : SvmMemSz)
  | memLoad      (sz : SvmMemSz)
  | memCanStore  (sz : SvmMemSz)
  | hasNextWord
  | readNextWord
  | readVersionFlag
  | readStackBump
  | callStatus   (src : SvmReg) (imm : UInt32)
  | callTarget   (src : SvmReg) (imm : UInt32)
  | callxCanPush
  | callxTarget  (dst src : SvmReg) (imm : UInt32) (usesUpdatedR10 : Bool)
  | callxTargetValid (dst src : SvmReg) (imm : UInt32) (usesUpdatedR10 : Bool)
  | callxUsesSrc
  | hasFrame
  | topFrame     (f : SvmFrameField)
  deriving DecidableEq, Repr

inductive SvmStoreOp where
  | memStore     (sz : SvmMemSz)
  | stageR6
  | stageR7
  | stageR8
  | stageR9
  | commitPushFrame
  | popFrame
  deriving DecidableEq, Repr

@[expose] def encodeVersionTag (v : SvmVersion) : UInt64 :=
  match v with
  | .v0 => 0 | .v1 => 1 | .v2 => 2 | .v3 => 3 | .v4 => 4

@[expose] def decodeVersionTag (w : UInt64) : SvmVersion :=
  match w.toNat with
  | 0 => .v0 | 1 => .v1 | 2 => .v2 | 4 => .v4 | _ => .v3

/-- Helper encoding `callx` target check given candidate register value `cand`. -/
@[expose] def callxTargetOfAddr (p : SvmProgram) (vaddr : UInt64) : Option Nat :=
  let region := (vaddr >>> 32).toNat
  let target := ((vaddr &&& 0xffffffff) - UInt64.ofNat p.textOff).toNat / 8
  if region ≠ 1 || target ≥ p.text.size then none else some target

/-- Concrete `Aurora.Lift.MachineSig` for full `SBPFv3`. -/
abbrev svmV3Sig : Aurora.Lift.MachineSig where
  Reg        := SvmReg
  Word       := UInt64
  Addr       := UInt64
  Mem        := SvmExecMem
  Op1        := SvmOp1
  Op2        := SvmOp2
  PredOp     := SvmPredOp
  LoadOp     := SvmLoadOp
  StoreOp    := SvmStoreOp
  regEq      := fun a b => decide (a = b)
  regEq_iff  := fun _ _ => decide_eq_true_iff
  addrEq     := fun a b => decide (a = b)
  addrEq_iff := fun _ _ => decide_eq_true_iff
  zeroWord   := 0
  addrOfWord := id
  wordOfAddr := id
  evalOp1    := fun op w =>
    match op with
    | .add1              => w + 1
    | .add2              => w + 2
    | .addOff off        => w + sx16 off
    | .neg wd            => svmNegEval wd w
    | .hor64 imm         => w ||| (zx32 imm <<< 32)
    | .lddwCombine lo    => zx32 lo ||| (zx32 (RawSvmInstr.ofWord w).imm <<< 32)
    | .endian big bits   =>
      match svmEndianEval big bits w with
      | .ok x => x | .error _ => 0
    | .jumpTarget off    => UInt64.ofNat (svmJumpTarget w.toNat off)
    | .aluImm wd aop imm => svmAluVal .v3 wd aop true w (sx32 imm)
    | .pqrImm wd pop imm =>
      match svmPqrEval wd pop w (sx32 imm) (zx32 imm) with
      | .ok x => x | .error _ => 0
    | .sx16Add off       => w + sx16 off
    | .u64Id             => w
  evalOp2    := fun op a b =>
    match op with
    | .addRaw               => a + b
    | .aluReg wd aop        => svmAluVal .v3 wd aop false a b
    | .aluRegV2 wd aop      => svmAluVal .v2 wd aop false a b
    | .pqrReg wd pop        =>
      match svmPqrEval wd pop a b b with
      | .ok x => x | .error _ => 0
    | .aluVerImm wd aop imm => svmAluVal (decodeVersionTag b) wd aop true a (sx32 imm)
  doitOp1    := fun op =>
    match op with
    | .aluImm _ .div _ | .aluImm _ .mod _ | .pqrImm _ .udiv _ | .pqrImm _ .urem _
    | .pqrImm _ .sdiv _ | .pqrImm _ .srem _ => false
    | _ => true
  doitOp2    := fun op =>
    match op with
    | .aluReg _ .div | .aluReg _ .mod | .aluRegV2 _ .div | .aluRegV2 _ .mod
    | .pqrReg _ .udiv | .pqrReg _ .urem | .pqrReg _ .sdiv | .pqrReg _ .srem
    | .aluVerImm _ .div _ | .aluVerImm _ .mod _ => false
    | _ => true
  evalPred   := fun p a b =>
    match p with
    | .eqWord        => a == b
    | .neWord        => a != b
    | .cond wd c     => svmCondEval wd c a b
    | .divByZero wd  =>
      match wd with
      | .w64 => b == 0
      | .w32 => lo32 b == 0
    | .signedDivOvf wd =>
      match wd with
      | .w64 => a.toInt64 == Int64.minValue && b.toInt64 == (-1 : Int64)
      | .w32 => (lo32 a).toInt32 == Int32.minValue && (lo32 b).toInt32 == (-1 : Int32)
    | .endianValid   =>
      a.toNat == 16 || a.toNat == 32 || a.toNat == 64
  doitPred   := fun _ => true
  evalLoad   := fun lop m addr =>
    match lop with
    | .memCanLoad sz =>
      match m.mem.translate m.prog.memCfg addr sz.bytes false with
      | some _ => some (1, [], 0)
      | none   => some (0, [], 0)
    | .memLoad sz =>
      match m.mem.translate m.prog.memCfg addr sz.bytes false with
      | none     => none
      | some loc => some (m.mem.load loc sz.bytes, [(addr, sz.bytes)], 0)
    | .memCanStore sz =>
      let mem1 := m.mem.growForWrite m.prog.memCfg addr sz.bytes
      match mem1.translate m.prog.memCfg addr sz.bytes true with
      | some _ => some (1, [], 0)
      | none   => some (0, [], 0)
    | .hasNextWord =>
      match m.prog.text[addr.toNat + 1]? with
      | some _ => some (1, [], 0)
      | none   => some (0, [], 0)
    | .readNextWord =>
      match m.prog.text[addr.toNat + 1]? with
      | some w => some (w, [], 0)
      | none   => some (0, [], 0)
    | .readVersionFlag =>
      some (encodeVersionTag m.prog.version, [], 0)
    | .readStackBump =>
      some (UInt64.ofNat m.prog.stackBump, [], 0)
    | .callStatus src imm =>
      let code : UInt64 :=
        match resolveCall m.prog addr.toNat m.frames.length src imm with
        | .syscall _      => 1
        | .internalCall _ => 2
        | .fault f        => if f == faultCallDepth then 3 else 0
      some (code, [], 0)
    | .callTarget src imm =>
      let tgt : UInt64 :=
        match resolveCall m.prog addr.toNat m.frames.length src imm with
        | .internalCall t => UInt64.ofNat t
        | _ => 0
      some (tgt, [], 0)
    | .callxCanPush =>
      some (if m.frames.length + 1 ≥ maxCallDepth then 0 else 1, [], 0)
    | .callxUsesSrc =>
      some (if m.prog.version.callxUsesSrcReg then 1 else if m.prog.version.callxUsesDstReg then 2 else 3, [], 0)
    | .callxTargetValid _ _ _ _ =>
      match callxTargetOfAddr m.prog addr with
      | some _ => some (1, [], 0)
      | none   => some (0, [], 0)
    | .callxTarget _ _ _ _ =>
      match callxTargetOfAddr m.prog addr with
      | some t => some (UInt64.ofNat t, [], 0)
      | none   => some (0, [], 0)
    | .hasFrame =>
      match m.frames with
      | [] => some (0, [], 0)
      | _ :: _ => some (1, [], 0)
    | .topFrame f =>
      match m.frames with
      | [] => some (0, [], 0)
      | fr :: _ =>
        let val :=
          match f with
          | .r6 => fr.r6 | .r7 => fr.r7 | .r8 => fr.r8 | .r9 => fr.r9
          | .r10 => fr.r10 | .retPcPlus1 => UInt64.ofNat (fr.retPc + 1)
        some (val, [], 0)
  evalStore  := fun sop m addr val =>
    match sop with
    | .memStore sz =>
      let mem1 := m.mem.growForWrite m.prog.memCfg addr sz.bytes
      match mem1.translate m.prog.memCfg addr sz.bytes true with
      | none => none
      | some loc =>
        let mem2 := mem1.store loc sz.bytes val
        some ({ m with mem := mem2 }, [(addr, sz.bytes)], 0)
    | .stageR6 =>
      some ({ m with scratchFrame := { m.scratchFrame with r6 := val } }, [], 0)
    | .stageR7 =>
      some ({ m with scratchFrame := { m.scratchFrame with r7 := val } }, [], 0)
    | .stageR8 =>
      some ({ m with scratchFrame := { m.scratchFrame with r8 := val } }, [], 0)
    | .stageR9 =>
      some ({ m with scratchFrame := { m.scratchFrame with r9 := val } }, [], 0)
    | .commitPushFrame =>
      let fr : SvmFrame :=
        { r6 := m.scratchFrame.r6, r7 := m.scratchFrame.r7,
          r8 := m.scratchFrame.r8, r9 := m.scratchFrame.r9,
          r10 := val, retPc := addr.toNat }
      some ({ m with frames := fr :: m.frames, scratchFrame := SvmFrame.zero }, [], 0)
    | .popFrame =>
      match m.frames with
      | [] => none
      | _ :: rest => some ({ m with frames := rest }, [], 0)

/-- Helper converting `SvmOperand` to a `StepTerm svmV3Sig` (sign-extended). -/
@[expose] def operandSxTerm : SvmOperand → StepTerm svmV3Sig
  | .reg r => .reg r
  | .imm i => .const (sx32 i)

/-- Helper converting `SvmOperand` to a `StepTerm svmV3Sig` (zero-extended). -/
@[expose] def operandZxTerm : SvmOperand → StepTerm svmV3Sig
  | .reg r => .reg r
  | .imm i => .const (zx32 i)

/-- Store batch staging `r6..r9` and pushing `(r6..r10, pc)` onto `frames`. -/
@[expose] def pushFrameStores : List (SvmStoreOp × StepTerm svmV3Sig × StepTerm svmV3Sig) :=
  [ (.stageR6, .pc, .reg ⟨6, by decide⟩),
    (.stageR7, .pc, .reg ⟨7, by decide⟩),
    (.stageR8, .pc, .reg ⟨8, by decide⟩),
    (.stageR9, .pc, .reg ⟨9, by decide⟩),
    (.commitPushFrame, .pc, .reg ⟨10, by decide⟩) ]

/-- Helper `StepRegion` for `callx` once the candidate target address term `candTerm` is computed
in environment `[mode, bump, canPush]`. -/
@[expose] def callxWithCandRegion (dst src : SvmReg) (imm : UInt32) (usesUpd : Bool)
    (candTerm : StepTerm svmV3Sig) : StepRegion svmV3Sig SvmSyscallReq :=
  .letVal .neg candTerm
    (.letLoad .neg (.callxTargetValid dst src imm usesUpd) (.bvar 0)
      (.gammaMux (.cmp .neWord (.bvar 0) (.const 0))
        (.letLoad .neg (.callxTarget dst src imm usesUpd) (.bvar 1)
          (.commit [(⟨10, by decide⟩, .bin .addRaw (.reg ⟨10, by decide⟩) (.bvar 4))]
            pushFrameStores 1 (.jump (.bvar 0))))
        (.commit [] [] 1 (.fault faultCallOutsideText))))

/-- Full reflected `StepRegion` semantics for EVERY `SvmInstr` constructor. -/
@[expose] def svmV3Sem : SvmInstr → StepRegion svmV3Sig SvmSyscallReq
  | .alu w op dst src =>
    let doDivCheck := op == .div || op == .mod
    let srcT := operandSxTerm src
    let resRegion : StepRegion svmV3Sig SvmSyscallReq :=
      match src with
      | .imm imm =>
        .letLoad .neg .readVersionFlag .pc
          (.commit [(dst, .bin (.aluVerImm w op imm) (.reg dst) (.bvar 0))] [] 1
            (.jump (.un .add1 .pc)))
      | .reg r =>
        .letLoad .neg .readVersionFlag .pc
          (.gammaMux (.cmp .eqWord (.bvar 0) (.const 2))
            (.commit [(dst, .bin (.aluRegV2 w op) (.reg dst) (.reg r))] [] 1 (.jump (.un .add1 .pc)))
            (.commit [(dst, .bin (.aluReg w op) (.reg dst) (.reg r))] [] 1 (.jump (.un .add1 .pc))))
    if doDivCheck then
      .gammaMux (.cmp (.divByZero w) (.reg dst) srcT)
        (.commit [] [] 1 (.fault faultDivByZero))
        resRegion
    else
      resRegion
  | .neg w dst =>
    .commit [(dst, .un (.neg w) (.reg dst))] [] 1 (.jump (.un .add1 .pc))
  | .pqr w op dst src =>
    let resT : StepTerm svmV3Sig :=
      match src with
      | .imm imm => .un (.pqrImm w op imm) (.reg dst)
      | .reg r   => .bin (.pqrReg w op) (.reg dst) (.reg r)
    let okCommit : StepRegion svmV3Sig SvmSyscallReq :=
      .commit [(dst, resT)] [] 1 (.jump (.un .add1 .pc))
    match w, op with
    | .w32, .uhmul | .w32, .shmul =>
      .commit [] [] 1 (.fault faultUnsupportedInstr)
    | .w64, .udiv | .w64, .urem =>
      .gammaMux (.cmp (.divByZero .w64) (.reg dst) (operandZxTerm src))
        (.commit [] [] 1 (.fault faultDivByZero))
        okCommit
    | .w32, .udiv | .w32, .urem =>
      .gammaMux (.cmp (.divByZero .w32) (.reg dst) (operandSxTerm src))
        (.commit [] [] 1 (.fault faultDivByZero))
        okCommit
    | _, .sdiv | _, .srem =>
      let srcT := operandSxTerm src
      .gammaMux (.cmp (.divByZero w) (.reg dst) srcT)
        (.commit [] [] 1 (.fault faultDivByZero))
        (.gammaMux (.cmp (.signedDivOvf w) (.reg dst) srcT)
          (.commit [] [] 1 (.fault faultDivOverflow))
          okCommit)
    | _, .lmul | .w64, .uhmul | .w64, .shmul =>
      okCommit
  | .hor64 dst imm =>
    .commit [(dst, .un (.hor64 imm) (.reg dst))] [] 1 (.jump (.un .add1 .pc))
  | .lddw dst lo =>
    .letLoad .neg .hasNextWord .pc
      (.gammaMux (.cmp .neWord (.bvar 0) (.const 0))
        (.letLoad .neg .readNextWord .pc
          (.commit [(dst, .un (.lddwCombine lo) (.bvar 0))] [] 1 (.jump (.un .add2 .pc))))
        (.commit [] [] 1 (.fault faultExecOverrun)))
  | .endian big dst bits =>
    .gammaMux (.cmp .endianValid (.const (zx32 bits)) (.const 0))
      (.commit [(dst, .un (.endian big bits) (.reg dst))] [] 1 (.jump (.un .add1 .pc)))
      (.commit [] [] 1 (.fault faultInvalidInstr))
  | .load sz dst src off =>
    let addrT : StepTerm svmV3Sig := .un (.sx16Add off) (.reg src)
    .letLoad .neg (.memCanLoad sz) addrT
      (.gammaMux (.cmp .neWord (.bvar 0) (.const 0))
        (.letLoad .pos (.memLoad sz) addrT
          (.commit [(dst, .bvar 0)] [] 1 (.jump (.un .add1 .pc))))
        (.commit [] [] 1 (.fault faultMemAccess)))
  | .store sz dst off src =>
    let addrT : StepTerm svmV3Sig := .un (.sx16Add off) (.reg dst)
    .letLoad .neg (.memCanStore sz) addrT
      (.gammaMux (.cmp .neWord (.bvar 0) (.const 0))
        (.commit [] [(.memStore sz, addrT, operandSxTerm src)] 1 (.jump (.un .add1 .pc)))
        (.commit [] [] 1 (.fault faultMemAccess)))
  | .ja off =>
    .commit [] [] 1 (.jump (.un (.jumpTarget off) .pc))
  | .jmp w c dst src off =>
    .gammaMux (.cmp (.cond w c) (.reg dst) (operandSxTerm src))
      (.commit [] [] 1 (.jump (.un (.jumpTarget off) .pc)))
      (.commit [] [] 1 (.jump (.un .add1 .pc)))
  | .call src imm =>
    .letLoad .neg (.callStatus src imm) .pc
      (.gammaMux (.cmp .eqWord (.bvar 0) (.const 1))
        (.commit [] [] 1 (.envCall (mkSyscallReq imm) (.un .add1 .pc)))
        (.gammaMux (.cmp .eqWord (.bvar 0) (.const 2))
          (.letLoad .neg (.callTarget src imm) .pc
            (.letLoad .neg .readStackBump .pc
              (.commit [(⟨10, by decide⟩, .bin .addRaw (.reg ⟨10, by decide⟩) (.bvar 0))]
                pushFrameStores 1 (.jump (.bvar 1)))))
          (.gammaMux (.cmp .eqWord (.bvar 0) (.const 3))
            (.commit [] [] 1 (.fault faultCallDepth))
            (.commit [] [] 1 (.fault faultUnsupportedInstr)))))
  | .callx dst src imm =>
    let immReg : SvmReg := ⟨imm.toNat % 16, Nat.mod_lt _ (by decide)⟩
    .letLoad .neg .callxCanPush .pc
      (.gammaMux (.cmp .neWord (.bvar 0) (.const 0))
        (.letLoad .neg .readStackBump .pc
          (.letLoad .neg .callxUsesSrc .pc
            (.gammaMux (.cmp .eqWord (.bvar 0) (.const 1))
              (callxWithCandRegion dst src imm false (.reg src))
              (.gammaMux (.cmp .eqWord (.bvar 0) (.const 2))
                (callxWithCandRegion dst src imm true
                  (if dst == ⟨10, by decide⟩ then .bin .addRaw (.reg ⟨10, by decide⟩) (.bvar 1)
                   else .reg dst))
                (callxWithCandRegion dst src imm true
                  (if immReg == ⟨10, by decide⟩ then .bin .addRaw (.reg ⟨10, by decide⟩) (.bvar 1)
                   else .reg immReg))))))
        (.commit [] [] 1 (.fault faultCallDepth)))
  | .exit =>
    .letLoad .neg .hasFrame .pc
      (.gammaMux (.cmp .eqWord (.bvar 0) (.const 0))
        (.commit [] [] 1 (.haltWord (.reg 0) UInt64.toNat))
        (.letLoad .neg (.topFrame .retPcPlus1) .pc
          (.letLoad .neg (.topFrame .r6) .pc
            (.letLoad .neg (.topFrame .r7) .pc
              (.letLoad .neg (.topFrame .r8) .pc
                (.letLoad .neg (.topFrame .r9) .pc
                  (.letLoad .neg (.topFrame .r10) .pc
                    (.commit
                      [(⟨6, by decide⟩, .bvar 4),
                       (⟨7, by decide⟩, .bvar 3),
                       (⟨8, by decide⟩, .bvar 2),
                       (⟨9, by decide⟩, .bvar 1),
                       (⟨10, by decide⟩, .bvar 0)]
                      [(.popFrame, .pc, .const 0)]
                      1 (.jump (.bvar 5))))))))))

private theorem decodeVersionTag_encode (v : SvmVersion) :
    decodeVersionTag (encodeVersionTag v) = v := by
  cases v <;> rfl

/-- Encode `SvmV3State` into `svmV3Sig.Val`. -/
@[expose] def svmV3Enc (s : SvmV3State) : svmV3Sig.Val where
  pc    := s.pc
  regs  := s.regs
  mem   := { mem := s.mem, frames := s.frames, prog := s.prog, scratchFrame := SvmFrame.zero }
  meter := s.cu

private theorem resolveCall_cases (p : SvmProgram) (pc depth : Nat) (src : SvmReg) (imm : UInt32) :
    match resolveCall p pc depth src imm with
    | .syscall req => req = mkSyscallReq imm
    | .internalCall _ => True
    | .fault code => code = faultCallDepth ∨ code = faultUnsupportedInstr := by
  unfold resolveCall
  repeat' first | split | exact Or.inl rfl | exact Or.inr rfl | rfl | trivial

private theorem reg_version (v : SvmVersion) (w : SvmWidth) (op : SvmAluOp) (d a : UInt64)
    (h : (encodeVersionTag v == 2) = false) :
    svmAluEval v w op false d a = svmAluEval .v3 w op false d a := by
  cases v <;> first | cases h | (cases w <;> cases op <;> rfl)

private theorem reg_version_two (v : SvmVersion) (h : (encodeVersionTag v == 2) = true) :
    v = .v2 := by
  cases v <;> first | rfl | cases h

set_option maxHeartbeats 4000000 in
private theorem svmV3Exec_sound (s : SvmV3State) (op : SvmInstr) :
    (svmV3RefExec s op).mapState svmV3Enc = (evalStepRegion (svmV3Sem op) (svmV3Enc s)).1 := by
  cases op with
  | alu w aop dst src =>
    cases src with
    | imm i =>
      cases aop <;> cases w <;>
        dsimp only [svmV3RefExec, SvmOperand.isImm, SvmOperand.evalSx, svmV3Sem, operandSxTerm,
          evalStepRegion, evalStepRegionAux, evalCommitStores, evalTerm, evalPred, listGetD,
          svmV3Enc, svmV3Sig, id, List.map, svmAluVal] <;>
        simp only [decodeVersionTag_encode, svmAluEval, Nat.zero_add, Nat.add_zero] <;>
        (repeat' split) <;> rfl
    | reg r =>
      cases hv : (encodeVersionTag s.prog.version == 2) with
      | true =>
        have hv' := reg_version_two _ hv
        cases aop <;> cases w <;>
          simp only [svmV3RefExec, SvmOperand.isImm, SvmOperand.evalSx, svmV3Sem, operandSxTerm,
            evalStepRegion, evalStepRegionAux, evalCommitStores, evalTerm, evalPred, listGetD,
            svmV3Enc, svmV3Sig, id, List.map, svmAluVal, hv, hv', encodeVersionTag,
            svmAluEval, Nat.zero_add, Nat.add_zero, ↓reduceIte] <;>
          (repeat' split) <;> rfl
      | false =>
        cases aop <;> cases w <;>
          simp only [svmV3RefExec, SvmOperand.isImm, SvmOperand.evalSx, svmV3Sem, operandSxTerm,
            evalStepRegion, evalStepRegionAux, evalCommitStores, evalTerm, evalPred, listGetD,
            svmV3Enc, svmV3Sig, id, List.map, svmAluVal, hv, Bool.false_eq_true, ↓reduceIte,
            reg_version _ _ _ _ _ hv, Nat.zero_add, Nat.add_zero] <;>
          dsimp only [svmAluEval] <;> (repeat' split) <;> rfl
  | pqr w pop dst src =>
    cases src <;> cases w <;> cases pop <;>
      simp only [svmV3RefExec, SvmOperand.evalSx, SvmOperand.evalZx, svmV3Sem,
        operandSxTerm, operandZxTerm, evalStepRegion, evalStepRegionAux, evalCommitStores,
        evalTerm, evalPred, listGetD, svmV3Enc, svmV3Sig, id, List.map, svmPqrEval,
        signedDiv32, signedDiv64, Nat.zero_add, Nat.add_zero] <;>
      (repeat' split) <;> rfl
  | neg .. | hor64 .. | ja .. =>
    dsimp only [svmV3RefExec, svmV3Sem, evalStepRegion, evalStepRegionAux, evalCommitStores, svmV3Enc]
    cases decide (1 ≤ s.cu) <;> rfl
  | jmp w c dst src off =>
    cases src <;>
      dsimp only [svmV3RefExec, svmV3Sem, evalStepRegion, evalStepRegionAux, evalPred, evalTerm,
        svmV3Sig, svmV3Enc, operandSxTerm, SvmOperand.evalSx, evalCommitStores] <;>
      (repeat' split) <;> rfl
  | endian big dst bits =>
    dsimp only [svmV3RefExec, svmV3Sem, evalStepRegion, evalStepRegionAux, evalPred, evalTerm,
      svmV3Sig, svmV3Enc, zx32, evalCommitStores]
    rw [UInt32.toNat_toUInt64]
    unfold svmEndianEval
    split
    · rename_i h
      simp only [h, beq_self_eq_true, Bool.true_or, ↓reduceIte]
      cases decide (1 ≤ s.cu) <;> rfl
    · rename_i h
      simp only [h, beq_self_eq_true, Bool.or_true, Bool.true_or, ↓reduceIte]
      cases decide (1 ≤ s.cu) <;> rfl
    · rename_i h
      simp only [h, beq_self_eq_true, Bool.or_true, ↓reduceIte]
      cases decide (1 ≤ s.cu) <;> rfl
    · rename_i h16 h32 h64
      simp only [beq_eq_false_iff_ne.mpr h16, beq_eq_false_iff_ne.mpr h32, beq_eq_false_iff_ne.mpr h64]
      cases decide (1 ≤ s.cu) <;> rfl
  | exit =>
    cases hf : s.frames <;> cases hm : decide (1 ≤ s.cu) <;>
      simp only [svmV3RefExec, svmV3Sem, evalStepRegion, evalStepRegionAux, evalCommitStores,
        svmV3Enc, svmV3Sig, hf, hm, Nat.zero_add, Nat.add_zero, Bool.false_eq_true, ↓reduceIte] <;> rfl
  | lddw dst lo =>
    cases hw : s.prog.text[s.pc.toNat + 1]? <;> cases hm : decide (1 ≤ s.cu) <;>
      simp only [svmV3RefExec, svmV3Sem, evalStepRegion, evalStepRegionAux, evalCommitStores,
        evalTerm, id, svmV3Enc, svmV3Sig, hw, hm, Nat.zero_add, Nat.add_zero, Bool.false_eq_true, ↓reduceIte] <;> rfl
  | load sz dst src off =>
    cases ht : s.mem.translate s.prog.memCfg (s.regs src + sx16 off) sz.bytes false <;>
      cases hm : decide (1 ≤ s.cu) <;>
      simp only [svmV3RefExec, svmV3Sem, evalStepRegion, evalStepRegionAux, evalCommitStores,
        evalTerm, id, svmV3Enc, svmV3Sig, ht, hm, Nat.zero_add, Nat.add_zero, Bool.false_eq_true, ↓reduceIte] <;> rfl
  | store sz dst off src =>
    cases ht : (s.mem.growForWrite s.prog.memCfg (s.regs dst + sx16 off) sz.bytes).translate
          s.prog.memCfg (s.regs dst + sx16 off) sz.bytes true <;>
      cases src <;> cases hm : decide (1 ≤ s.cu) <;>
      simp only [svmV3RefExec, svmV3Sem, evalStepRegion, evalStepRegionAux, evalCommitStores,
        evalTerm, id, svmV3Enc, svmV3Sig, ht, hm, Nat.zero_add, Nat.add_zero, Bool.false_eq_true, ↓reduceIte] <;> rfl
  | call src imm =>
    have h := resolveCall_cases s.prog s.pc.toNat s.frames.length src imm
    cases hc : resolveCall s.prog s.pc.toNat s.frames.length src imm <;> rw [hc] at h
    case' syscall req => change req = _ at h; subst req
    case' fault code => rcases h with rfl | rfl
    all_goals
      cases hm : decide (1 ≤ s.cu) <;>
        simp only [svmV3RefExec, svmV3Sem, evalStepRegion, evalStepRegionAux, evalCommitStores,
          evalTerm, id, svmV3Enc, svmV3Sig, hc, hm, Nat.zero_add, Nat.add_zero, Bool.false_eq_true, ↓reduceIte] <;> rfl
  | callx dst src imm =>
    dsimp only [svmV3RefExec, svmV3Sem, evalStepRegion, evalStepRegionAux, evalCommitStores,
      callxWithCandRegion, evalTerm, evalPred, listGetD, svmV3Enc, svmV3Sig, id, List.map]
    unfold resolveCallxTarget callxTargetOfAddr
    by_cases hd : s.frames.length + 1 ≥ maxCallDepth
    · simp only [hd, ↓reduceIte]
      cases decide (1 ≤ s.cu) <;> rfl
    · simp only [hd, ↓reduceIte]
      cases hv : s.prog.version <;>
        simp [SvmVersion.callxUsesSrcReg, SvmVersion.callxUsesDstReg, SvmVersion.geV3,
          setRegFn] <;> (repeat' split) <;> rfl

/-- The table refines the reference on every decoded operation, including the outer return. -/
@[expose] def svmV3Table : Aurora.Lift.Table svmV3Machine svmV3Sig where
  enc := svmV3Enc
  sem := svmV3Sem
  sound := by
    intro s op h
    change s.prog.instrAt s.pc.toNat = some op at h
    change (svmV3RefStep s).mapState svmV3Enc = _
    unfold svmV3RefStep
    rw [h]
    exact svmV3Exec_sound s op

/-- Total table dispatch, including the failures outside the successful-fetch premise of Table.sound. -/
@[expose] def svmV3FetchRegion (s : SvmV3State) : StepRegion svmV3Sig SvmSyscallReq :=
  match svmV3Machine.fetch s with
  | some op => svmV3Table.sem op
  | none => .commit [] [] 1 (.fault
      (if s.pc.toNat < s.prog.text.size then faultUnsupportedInstr else faultExecutionOverrun))

theorem svmV3_fetch_region_sound (s : SvmV3State) :
    (svmV3RefStep s).mapState svmV3Enc = (evalStepRegion (svmV3FetchRegion s) (svmV3Enc s)).1 := by
  unfold svmV3FetchRegion
  cases hf : svmV3Machine.fetch s with
  | some op => exact svmV3Table.sound s op hf
  | none =>
    change s.prog.instrAt s.pc.toNat = none at hf
    unfold svmV3RefStep
    rw [hf]
    dsimp only [evalStepRegion, evalStepRegionAux, evalCommitStores, svmV3Enc]
    cases decide (1 ≤ s.cu) <;> rfl

theorem svmV3_table_exit_depth0_returns_r0 (s : SvmV3State) (hFr : s.frames = []) (hCu : 1 ≤ s.cu) :
    (evalStepRegion (svmV3Table.sem .exit) (svmV3Enc s)).1 =
      .halted (svmV3Enc { s with cu := s.cu - 1 }) (s.regs 0).toNat := by
  change (evalStepRegion (svmV3Sem .exit) (svmV3Enc s)).1 = _
  rw [← svmV3Exec_sound, svmV3_exit_depth0_returns_r0 s hFr hCu]
  rfl

/-! ## 7. Multi-Step `runSvmV3Block` & Workload `w1` Lowering to `Aurora.Core.Syntax.Term` -/

/-- Static `SBPFv3` code image derived from an `SvmProgram`. -/
@[expose] def svmStaticImage (p : SvmProgram) : StaticImage UInt64 SvmInstr where
  lookup := fun pc => p.instrAt pc.toNat

/-- Multi-step execution of a planned PC sequence over `svmV3Table` via Stage-2 `residualize`. -/
@[expose] def runSvmV3Block (p : SvmProgram) (pcs : List UInt64) (s₀ : SvmV3State) :
    Option (svmV3Sig.Val × List (IsaStepObs UInt64)) :=
  match residualize svmV3Table (svmStaticImage p) pcs with
  | none => none
  | some blk => evalResidualSteps blk.steps (svmV3Table.enc s₀)

/-- Every state running under immutable Harvard program `p` satisfies `CodeImmutableAlong`
for arbitrary step counts `n` (free on Harvard `SBPFv3`). -/
theorem svmV3_codeImmutableAlong (p : SvmProgram) :
    (n : Nat) → (s : SvmV3State) → s.prog = p →
    CodeImmutableAlong svmV3Table (svmStaticImage p) n s
  | 0, _, _ => trivial
  | n + 1, s, hProg => by
    refine ⟨by simp [svmV3Machine, svmStaticImage, svmV3Table, svmV3Enc, hProg], ?_⟩
    intro s' hStep
    apply svmV3_codeImmutableAlong p n s'
    change svmV3RefStep s = .next s' at hStep
    simp only [svmV3RefStep] at hStep
    split at hStep
    · split at hStep <;> cases hStep
    · rename_i instr _
      unfold svmV3RefExec at hStep
      split at hStep
      · cases instr <;> (repeat' split at hStep) <;> cases hStep <;> exact hProg
      · cases hStep

/-- **Multi-Step `runSvmV3Block` Soundness (`runSvmV3Block_sound`):**
Composes `Aurora.Lift.residualize_sound` with Harvard `svmV3_codeImmutableAlong`: any successful
`runSvmV3Block p pcs s₀ = some (vFinal, tr)` certifies `pcs.length` reference `svmV3Machine` steps
reaching `sFinal` with `svmV3Enc sFinal = vFinal` and `tr.length = pcs.length`. -/
theorem runSvmV3Block_sound (p : SvmProgram) (pcs : List UInt64) (s₀ : SvmV3State)
    (vFinal : svmV3Sig.Val) (tr : List (IsaStepObs UInt64))
    (hProg : s₀.prog = p)
    (hRun : runSvmV3Block p pcs s₀ = some (vFinal, tr)) :
    ∃ sFinal : SvmV3State,
      runMachineSteps svmV3Machine pcs.length s₀ = some sFinal ∧
      svmV3Enc sFinal = vFinal ∧
      tr.length = pcs.length := by
  unfold runSvmV3Block at hRun
  cases hRes : residualize svmV3Table (svmStaticImage p) pcs with
  | none => rw [hRes] at hRun; cases hRun
  | some blk =>
    rw [hRes] at hRun
    exact residualize_sound svmV3Table (svmStaticImage p) pcs blk hRes s₀ vFinal tr
      (svmV3_codeImmutableAlong p pcs.length s₀ hProg) hRun

/-- Workload `w1` 4-instruction `SBPFv3` straight-line hash-mix / accumulator program:
1. `pc = 0`: `add64 r0, r1`   (`0x0f`)
2. `pc = 1`: `xor64 r0, r2`   (`0xaf`)
3. `pc = 2`: `add64 r1, 8`    (`0x07`)
4. `pc = 3`: `xor64 r0, r1`   (`0xaf`) -/
@[expose] def svmW1ProgramWords : Array UInt64 :=
  #[ RawSvmInstr.toWord { opc := 0x0f, dst := ⟨0, by decide⟩, src := ⟨1, by decide⟩, off := 0, imm := 0 },
     RawSvmInstr.toWord { opc := 0xaf, dst := ⟨0, by decide⟩, src := ⟨2, by decide⟩, off := 0, imm := 0 },
     RawSvmInstr.toWord { opc := 0x07, dst := ⟨1, by decide⟩, src := ⟨0, by decide⟩, off := 0, imm := 8 },
     RawSvmInstr.toWord { opc := 0xaf, dst := ⟨0, by decide⟩, src := ⟨1, by decide⟩, off := 0, imm := 0 } ]

@[expose] def svmW1Program : SvmProgram where
  version := .v3
  text    := svmW1ProgramWords
  entryPc := 0

/-- Lowered closed `Aurora.Core.Syntax.Term` for Workload `w1` (`SBPFv3` 4-instruction mix block):
snapshots `r0, r1, r2`, computes `t0 := r0 + r1`, `t1 := t0 ^^^ r2`, `r1' := r1 + 8`,
`r0' := t1 ^^^ r1'`, and commits `(r0 := r0', r1 := r1', pc := entryPc + 4)` in one `.parCommit`. -/
@[expose] def svmW1CoreTerm (entryPc : BitVec 64) :
    Aurora.Core.Syntax.Term stdAlgSig [] [] 0 0 .unit .pub :=
  .readReg 2 .omega ⟨by decide, by decide⟩ <|
  .readReg 1 .omega ⟨by decide, by decide⟩ <|
  .readReg 0 .omega ⟨by decide, by decide⟩ <|
  -- Delta slots: 0 = r0, 1 = r1, 2 = r2
  let r0e : Expr stdAlgSig [] (omegaCtx 3) (.word 64) .pub :=
    .deltaVar (deltaVarOmega 3 0 (by decide))
  let r1e : Expr stdAlgSig [] (omegaCtx 3) (.word 64) .pub :=
    .deltaVar (deltaVarOmega 3 1 (by decide))
  let r2e : Expr stdAlgSig [] (omegaCtx 3) (.word 64) .pub :=
    .deltaVar (deltaVarOmega 3 2 (by decide))
  let r1Next : Expr stdAlgSig [] (omegaCtx 3) (.word 64) .pub :=
    .bvBin .add (splitOmegaCtx 3) r1e (.litWord 8#64 (unusedOmegaCtx 3))
  let t0 : Expr stdAlgSig [] (omegaCtx 3) (.word 64) .pub :=
    .bvBin .add (splitOmegaCtx 3) r0e r1e
  let t1 : Expr stdAlgSig [] (omegaCtx 3) (.word 64) .pub :=
    .bvBin .bitXor (splitOmegaCtx 3) t0 r2e
  let r0Next : Expr stdAlgSig [] (omegaCtx 3) (.word 64) .pub :=
    .bvBin .bitXor (splitOmegaCtx 3) t1 r1Next
  let writes : RegWriteBatch stdAlgSig [] (omegaCtx 3) :=
    .cons (sec := .pub) 0 (splitOmegaCtx 3) r0Next
      (.cons (sec := .pub) 1 (splitOmegaCtx 3) r1Next
        (.nil (unusedOmegaCtx 3)))
  .parCommit (splitOmegaCtx 3) (splitOmegaCtx 3) writes
    (some (.litAddr (BitVec.add entryPc 4#64) (unusedOmegaCtx 3)))
    (fun _ => unusedOmegaCtx 3)
    (.ret (Nat.le_refl 0) (.litUnit (unusedOmegaCtx 3)))

/-- **Workload `w1` `SBPFv3` → `Aurora.Core.Syntax.Term` Exact Refinement (`svmW1CoreTerm_refines_svmV3`):**
For any initial `SBPFv3` state `s₀` at `pc = 0` with `cu ≥ 4` and any matching `MachineState` `st`,
executing `svmW1CoreTerm 0#64` in `Aurora.Core.Syntax.evalSem` produces the **exact same `r0`, `r1`,
and `pc`** as running 4 decoded `SBPFv3` steps in `svmV3Machine` (`runMachineSteps svmV3Machine 4 s₀`). -/
theorem svmW1CoreTerm_refines_svmV3 (s₀ : SvmV3State) (st : Aurora.Core.Syntax.MachineState)
    (hProg : s₀.prog = svmW1Program)
    (hPc : s₀.pc = 0)
    (hCu : 4 ≤ s₀.cu)
    (hR0 : st.regs 0 = (s₀.regs ⟨0, by decide⟩).toBitVec)
    (hR1 : st.regs 1 = (s₀.regs ⟨1, by decide⟩).toBitVec)
    (hR2 : st.regs 2 = (s₀.regs ⟨2, by decide⟩).toBitVec) :
    ∃ sFinal st',
      runMachineSteps svmV3Machine 4 s₀ = some sFinal ∧
      (Aurora.Core.Syntax.evalSem .nil .nil st (svmW1CoreTerm 0#64)).1 = .ok () st' ∧
      st'.regs 0 = (sFinal.regs ⟨0, by decide⟩).toBitVec ∧
      st'.regs 1 = (sFinal.regs ⟨1, by decide⟩).toBitVec ∧
      st'.pc = sFinal.pc.toBitVec := by
  have hDec0 : svmW1Program.instrAt 0 = some (.alu .w64 .add ⟨0, by decide⟩ (.reg ⟨1, by decide⟩)) := rfl
  have hDec1 : svmW1Program.instrAt 1 = some (.alu .w64 .xor ⟨0, by decide⟩ (.reg ⟨2, by decide⟩)) := rfl
  have hDec2 : svmW1Program.instrAt 2 = some (.alu .w64 .add ⟨1, by decide⟩ (.imm 8)) := rfl
  have hDec3 : svmW1Program.instrAt 3 = some (.alu .w64 .xor ⟨0, by decide⟩ (.reg ⟨1, by decide⟩)) := rfl
  have hCu1 : decide (1 ≤ s₀.cu) = true := decide_eq_true (by omega)
  have hCu2 : decide (1 ≤ s₀.cu - 1) = true := decide_eq_true (by omega)
  have hCu3 : decide (1 ≤ s₀.cu - 1 - 1) = true := decide_eq_true (by omega)
  have hCu4 : decide (1 ≤ s₀.cu - 1 - 1 - 1) = true := decide_eq_true (by omega)
  let r0 := s₀.regs ⟨0, by decide⟩
  let r1 := s₀.regs ⟨1, by decide⟩
  let r2 := s₀.regs ⟨2, by decide⟩
  have hRun : ∃ sFinal, runMachineSteps svmV3Machine 4 s₀ = some sFinal ∧
      sFinal.regs ⟨0, by decide⟩ = (((r0 + r1) ^^^ r2) ^^^ (r1 + 8)) ∧
      sFinal.regs ⟨1, by decide⟩ = (r1 + 8) ∧
      sFinal.pc = 4 := by
    refine ⟨_, ?_, ?_, ?_, ?_⟩
    · unfold runMachineSteps svmV3Machine svmV3RefStep
      simp only [hProg, hPc, hDec0, svmV3RefExec, hCu1, ↓reduceIte, SvmOperand.isImm,
        SvmOperand.evalSx, svmAluEval, setRegFn, hDec1, hCu2, hDec2, hCu3, hDec3, hCu4]
      rfl
    · simp only [setRegFn, r0, r1, r2]; rfl
    · simp only [setRegFn, r1]; rfl
    · rfl
  obtain ⟨sFinal, hSteps, hFR0, hFR1, hFPc⟩ := hRun
  refine ⟨sFinal, _, hSteps, rfl, ?_, ?_, ?_⟩
  · simp only [evalExpr, evalRegWriteBatch, applyRegUpdates, splitDeltaEnv,
      splitOmegaCtx, splitEntryVal, deltaVarOmega, mkEntryVal, evalBvBin,
      bvXor, hR0, hR1, hR2, hFR0, r0, r1, r2]
    rfl
  · simp only [evalExpr, evalRegWriteBatch, applyRegUpdates, splitDeltaEnv,
      splitOmegaCtx, splitEntryVal, deltaVarOmega, mkEntryVal, evalBvBin,
      hR1, hFR1, r1]
    rfl
  · simp only [evalExpr, hFPc]
    rfl

end Aurora.Mounts.SvmMount


