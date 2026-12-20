module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Syntax
public import Aurora.Lift.MachineTable
public import Aurora.Exec.KeccakBytes

/-!
# Cancun frame instructions and the Aurora portal

The single-frame interpreter follows Jaune's word, memory and storage rows
(`Jaune/Instructions/Table.lean`) and control rules. It does not model calls,
accounts, logs or block context. Unsupported instructions fault.

`MULFIELD` (0x1f, 8 gas) is Aurora's binary-tower draft extension over that
baseline. “EIP-8288” is the project's label for this experiment. Neither Jaune
nor the published EIP-8288 aggregation proposal specifies this opcode.

The StepRegion table is checked against the interpreter. The p251 sidecar,
portal rotation and packed tower proofs below execute the decoded bytes.
-/

set_option autoImplicit false

public section

namespace Aurora.Mounts.JauneEvmMount

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Lift

/-! ## 1. Authoritative `Jaune` Cancun Word Type, Gas Schedule & Arithmetic -/

/-- Canonical 256-bit EVM word (`BitVec 256`). -/
abbrev EvmWord := BitVec 256

/-- EVM operand stack height limit (`1024`, Yellow Paper §9.1 / `Jaune`). -/
@[expose] def maxStackDepth : Nat := 1024

/-- Cancun gas schedule from `Jaune/Machine.lean`, plus the local draft cost. -/
@[expose] def gasBase : Nat := 2
@[expose] def gasVeryLow : Nat := 3
@[expose] def gasLow : Nat := 5
@[expose] def gasMid : Nat := 8
@[expose] def gasHigh : Nat := 10
@[expose] def gasJumpdest : Nat := 1
@[expose] def gasMemory : Nat := 3
@[expose] def gasCopy : Nat := 3
@[expose] def gasKeccak256 : Nat := 30
@[expose] def gasKeccak256Word : Nat := 6
@[expose] def gasWarmStorageRead : Nat := 100
@[expose] def gasColdSload : Nat := 2100
@[expose] def gasSstoreSet : Nat := 20000
@[expose] def gasSstoreReset : Nat := 5000
@[expose] def gasSstoreBerlinReset : Nat := gasSstoreReset - gasColdSload
@[expose] def gasCallStipend : Nat := 2300
@[expose] def gasEip8288Mulfield : Nat := 8

/-- `Jaune` ceiling division (`Jaune/MulDiv.lean`). -/
@[expose] def ceilDiv (n d : Nat) : Nat :=
  n / d + if n % d == 0 then 0 else 1

/-- Exact `Jaune` Cancun quadratic memory cost (`Jaune/Machine.lean:846`):
`3 * words + words^2 / 512` where `words = ceilDiv memSize 32`. -/
@[expose] def calcMemoryGasCost (memSize : Nat) : Nat :=
  let words := ceilDiv memSize 32
  gasMemory * words + (words * words) / 512

/-- Exact `Jaune` monotonic 32-byte-rounded active memory size after accessing
`[offset .. offset + size)` (`Jaune/Machine.lean:2375`). -/
@[expose] def memorySizeAfterAccess (currentSize offset size : Nat) : Nat :=
  if size == 0 then currentSize
  else 32 * Nat.max (ceilDiv currentSize 32) (ceilDiv (offset + size) 32)

/-- Incremental Cancun memory-expansion gas for accessing `[offset .. offset + size)`. -/
@[expose] def memoryExpansionCost (currentSize offset size : Nat) : Nat :=
  calcMemoryGasCost (memorySizeAfterAccess currentSize offset size) -
    calcMemoryGasCost currentSize

private theorem ceilDiv_le_of_le {a b d : Nat} (h : a ≤ b) :
    ceilDiv a d ≤ ceilDiv b d := by
  unfold ceilDiv
  cases d with
  | zero =>
    simp only [Nat.div_zero, Nat.mod_zero, Nat.zero_add]
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb] <;> omega
  | succ d' =>
    have hd : 0 < d' + 1 := Nat.succ_pos d'
    have hq : a / (d' + 1) ≤ b / (d' + 1) := Nat.div_le_div_right h
    have hda := Nat.div_add_mod a (d' + 1)
    have hdb := Nat.div_add_mod b (d' + 1)
    have hma := Nat.mod_lt a hd
    have hmb := Nat.mod_lt b hd
    by_cases hra : a % (d' + 1) = 0 <;> by_cases hrb : b % (d' + 1) = 0
    · simp [hra, hrb, hq]
    · have hrb' : (b % (d' + 1) == 0) = false := beq_eq_false_iff_ne.mpr hrb
      simp [hra, hrb']; omega
    · have hra' : (a % (d' + 1) == 0) = false := beq_eq_false_iff_ne.mpr hra
      simp only [hra', hrb, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
      have hNe : a / (d' + 1) ≠ b / (d' + 1) := by
        intro hEq
        rw [hEq] at hda
        omega
      have hStrict : a / (d' + 1) < b / (d' + 1) := Nat.lt_of_le_of_ne hq hNe
      omega
    · have hra' : (a % (d' + 1) == 0) = false := beq_eq_false_iff_ne.mpr hra
      have hrb' : (b % (d' + 1) == 0) = false := beq_eq_false_iff_ne.mpr hrb
      simp [hra', hrb']; omega

private theorem le_32_mul_ceilDiv (n : Nat) : n ≤ 32 * ceilDiv n 32 := by
  unfold ceilDiv
  have h1 := Nat.div_add_mod n 32
  have h2 := Nat.mod_lt n (by decide : 0 < 32)
  by_cases hm : n % 32 = 0
  · simp [hm]; omega
  · have hm' : (n % 32 == 0) = false := beq_eq_false_iff_ne.mpr hm
    simp [hm']; omega

/-- **Cancun Memory Gas Monotonicity (`calcMemoryGasCost_mono`):**
Grounded in `Jaune/GasFacts.lean:51`. -/
theorem calcMemoryGasCost_mono {a b : Nat} (h : a ≤ b) :
    calcMemoryGasCost a ≤ calcMemoryGasCost b := by
  unfold calcMemoryGasCost gasMemory
  dsimp only
  have hw : ceilDiv a 32 ≤ ceilDiv b 32 := ceilDiv_le_of_le h
  have hMul : ceilDiv a 32 * ceilDiv a 32 ≤ ceilDiv b 32 * ceilDiv b 32 :=
    Nat.mul_le_mul hw hw
  have hDiv : (ceilDiv a 32 * ceilDiv a 32) / 512 ≤ (ceilDiv b 32 * ceilDiv b 32) / 512 :=
    Nat.div_le_div_right hMul
  omega

/-- **Cancun Memory Size Monotonicity (`memorySizeAfterAccess_ge`):**
Grounded in `Jaune/Memory.lean:8`. -/
theorem memorySizeAfterAccess_ge (current offset size : Nat) :
    current ≤ memorySizeAfterAccess current offset size := by
  unfold memorySizeAfterAccess
  by_cases hz : size = 0
  · simp [hz]
  · have hz' : (size == 0) = false := beq_eq_false_iff_ne.mpr hz
    simp only [hz', Bool.false_eq_true, ↓reduceIte]
    have h1 := le_32_mul_ceilDiv current
    have h2 := Nat.le_max_left (ceilDiv current 32) (ceilDiv (offset + size) 32)
    exact Nat.le_trans h1 (Nat.mul_le_mul_left 32 h2)

/-- Any nonempty memory access is covered by `memorySizeAfterAccess`. -/
theorem memorySizeAfterAccess_covers (current offset size : Nat) (hNz : size ≠ 0) :
    offset + size ≤ memorySizeAfterAccess current offset size := by
  unfold memorySizeAfterAccess
  have hz' : (size == 0) = false := beq_eq_false_iff_ne.mpr hNz
  simp only [hz', Bool.false_eq_true, ↓reduceIte]
  have h1 := le_32_mul_ceilDiv (offset + size)
  have h2 := Nat.le_max_right (ceilDiv current 32) (ceilDiv (offset + size) 32)
  exact Nat.le_trans h1 (Nat.mul_le_mul_left 32 h2)

/-- Exact 32-byte word alignment preserves `ceilDiv (32 * k) 32 = k`. -/
private theorem ceilDiv_32_mul (k : Nat) : ceilDiv (32 * k) 32 = k := by
  unfold ceilDiv
  have hMod : (32 * k) % 32 = 0 := by omega
  have hDiv : (32 * k) / 32 = k := by omega
  simp [hMod, hDiv]

/-- Exact Cancun EIP-2929 `SLOAD` gas (`100` warm, `2100` cold). -/
@[expose] def sloadGas (isWarm : Bool) : Nat :=
  if isWarm then gasWarmStorageRead else gasColdSload

/-- Exact Cancun EIP-2929 + EIP-2200 `SSTORE` gas (`Jaune/Machine.lean:2636`). -/
@[expose] def sstoreGas (isWarm : Bool) (origVal curVal newVal : EvmWord) : Nat :=
  let coldAdd := if isWarm then 0 else gasColdSload
  if origVal == curVal && curVal != newVal then
    if origVal == 0#256 then coldAdd + gasSstoreSet
    else coldAdd + gasSstoreBerlinReset
  else
    coldAdd + gasWarmStorageRead

/-! ### 1.1 Exact `Jaune` 256-Bit Word Arithmetic, Signed Ops & Shift `≥ 256` Semantics -/

/-- Sign bit of a two's-complement 256-bit EVM word (`Jaune/Basic.lean:675`). -/
@[expose] def evmIsNeg (x : EvmWord) : Bool := x.msb

/-- Minimum signed 256-bit integer `-(2^255)` (`0x8000...0000`). -/
@[expose] def evmSignedMin : EvmWord := BitVec.ofNat 256 (2 ^ 255)

/-- Two's-complement `-1` (`0xffff...ffff`). -/
@[expose] def evmNegOne : EvmWord := BitVec.allOnes 256

/-- Two's-complement absolute value of a 256-bit word (`Jaune/Basic.lean:1074`). -/
@[expose] def evmAbs (x : EvmWord) : EvmWord :=
  if evmIsNeg x then 0#256 - x else x

/-- Unsigned EVM `DIV` (`0` on divide-by-zero, `Jaune/Basic.lean:1055`). -/
@[expose] def evmDiv (x y : EvmWord) : EvmWord :=
  if y == 0#256 then 0#256 else BitVec.ofNat 256 (x.toNat / y.toNat)

/-- Unsigned EVM `MOD` (`0` on modulo-by-zero, `Jaune/Basic.lean:1055`). -/
@[expose] def evmMod (x y : EvmWord) : EvmWord :=
  if y == 0#256 then 0#256 else BitVec.ofNat 256 (x.toNat % y.toNat)

/-- Signed EVM `SDIV` matching `Jaune/Basic.lean:1063` (including `signedMin / -1 = signedMin`). -/
@[expose] def evmSdiv (x y : EvmWord) : EvmWord :=
  if y == 0#256 then 0#256
  else if x == evmSignedMin && y == evmNegOne then evmSignedMin
  else
    match evmIsNeg x, evmIsNeg y with
    | false, false => evmDiv x y
    | true, false  => 0#256 - evmDiv (0#256 - x) y
    | false, true  => 0#256 - evmDiv x (0#256 - y)
    | true, true   => evmDiv (0#256 - x) (0#256 - y)

/-- Signed EVM `SMOD` matching `Jaune/Basic.lean:1076`. -/
@[expose] def evmSmod (x y : EvmWord) : EvmWord :=
  if y == 0#256 then 0#256
  else
    let m := evmMod (evmAbs x) (evmAbs y)
    if evmIsNeg x then 0#256 - m else m

/-- Truncate at the word modulus throughout exponentiation, including 0^0 = 1. -/
@[expose] def evmExp (base exponent : EvmWord) : EvmWord :=
  BitVec.ofNat 256 (Nat.powMod base.toNat exponent.toNat (2 ^ 256))

@[expose] def expGas (exponent : EvmWord) : Nat :=
  10 + 50 * (if exponent == 0#256 then 0 else exponent.toNat.log2 / 8 + 1)

/-- Byte 0 is the least significant. At byte 31 the sign bit is already bit 255. -/
@[expose] def evmSignextend (i x : EvmWord) : EvmWord :=
  let shift := 8 * (31 - i.toNat)
  (x <<< shift).sshiftRight shift

/-- Exact full-width `ADDMOD` with zero intermediate truncation (`Jaune/Basic.lean:830`). -/
@[expose] def evmAddmod (x y m : EvmWord) : EvmWord :=
  if m == 0#256 then 0#256 else BitVec.ofNat 256 ((x.toNat + y.toNat) % m.toNat)

/-- Exact full-width 8-gas `MULMOD` with zero intermediate truncation (`Jaune/Basic.lean:835`). -/
@[expose] def evmMulmod (x y m : EvmWord) : EvmWord :=
  if m == 0#256 then 0#256 else BitVec.ofNat 256 ((x.toNat * y.toNat) % m.toNat)

/-- Convert boolean comparison result into canonical EVM `1#256` / `0#256`. -/
@[expose] def boolToWord (b : Bool) : EvmWord := if b then 1#256 else 0#256

@[expose] def evmLt (x y : EvmWord) : EvmWord := boolToWord (decide (x.toNat < y.toNat))
@[expose] def evmGt (x y : EvmWord) : EvmWord := boolToWord (decide (y.toNat < x.toNat))
@[expose] def evmSlt (x y : EvmWord) : EvmWord := boolToWord (BitVec.slt x y)
@[expose] def evmSgt (x y : EvmWord) : EvmWord := boolToWord (BitVec.slt y x)
@[expose] def evmEq (x y : EvmWord) : EvmWord := boolToWord (x == y)
@[expose] def evmIsZero (x : EvmWord) : EvmWord := boolToWord (x == 0#256)

/-- `BYTE`: big-endian byte `idx` of `val` (`0` when `idx ≥ 32`, `Jaune/Instructions/Table.lean:86`). -/
@[expose] def evmByte (idx val : EvmWord) : EvmWord :=
  if idx.toNat < 32 then
    BitVec.ofNat 256 ((val.toNat / (2 ^ ((31 - idx.toNat) * 8))) % 256)
  else 0#256

/-- `SHL` (`0x1b`): exact `Jaune` semantics (`shift ≥ 256` yields `0`, `Jaune/Basic.lean:662`). -/
@[expose] def evmShl (shift val : EvmWord) : EvmWord :=
  if shift.toNat < 256 then val <<< shift.toNat else 0#256

/-- `SHR` (`0x1c`): exact `Jaune` semantics (`shift ≥ 256` yields `0`, `Jaune/Basic.lean:650`). -/
@[expose] def evmShr (shift val : EvmWord) : EvmWord :=
  if shift.toNat < 256 then val >>> shift.toNat else 0#256

/-- `SAR` (`0x1d`): exact `Jaune` arithmetic shift right (`shift ≥ 256` yields `-1` if negative
else `0`, `Jaune/Basic.lean:677`). -/
@[expose] def evmSar (shift val : EvmWord) : EvmWord :=
  if shift.toNat < 256 then val.sshiftRight shift.toNat
  else if evmIsNeg val then evmNegOne else 0#256

/-- Exact `shift ≥ 256` semantics for `SHL`, `SHR`, and `SAR`. -/
theorem evmShift_ge_256 (shift val : EvmWord) (hGe : 256 ≤ shift.toNat) :
    evmShl shift val = 0#256 ∧
    evmShr shift val = 0#256 ∧
    evmSar shift val = (if evmIsNeg val then evmNegOne else 0#256) := by
  have hNotLt : ¬ shift.toNat < 256 := by omega
  simp [evmShl, evmShr, evmSar, hNotLt]

/-! ## 2. Byte-Addressed Expandable Memory, Keccak-256 Digest & Bytecode Decoder -/

/-- Extract big-endian byte `i` (`0 ≤ i < 32`) of a 256-bit EVM word. -/
@[expose] def wordByteBE (w : EvmWord) (i : Nat) : UInt8 :=
  UInt8.ofNat ((w.toNat / (2 ^ ((31 - i) * 8))) % 256)

/-- Encode a 256-bit EVM word as 32 big-endian bytes. -/
@[expose] def wordToBytes32BE (w : EvmWord) : List UInt8 :=
  (List.range 32).map (wordByteBE w)

/-- Read `n` big-endian bytes from `read` starting at `off` as a natural number. -/
@[expose] def readBytesBE (read : Nat → UInt8) (off : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (read off).toNat * (2 ^ (8 * n)) + readBytesBE read (off + 1) n

/-- Read a big-endian 256-bit word from byte memory at `off`. -/
@[expose] def readWordBE (read : Nat → UInt8) (off : Nat) : EvmWord :=
  BitVec.ofNat 256 (readBytesBE read off 32)

/-- Write a single byte at `off`. -/
@[expose] def writeByte (bytes : Nat → UInt8) (off : Nat) (b : UInt8) : Nat → UInt8 :=
  fun i => if i == off then b else bytes i

/-- Write a 256-bit word big-endian across `[off .. off + 32)`. -/
@[expose] def writeWordBE (bytes : Nat → UInt8) (off : Nat) (w : EvmWord) : Nat → UInt8 :=
  fun i => if off ≤ i ∧ i < off + 32 then wordByteBE w (i - off) else bytes i

/-- Copy `sz` bytes from `src[srcOff .. srcOff + sz)` into `dst[dstOff .. dstOff + sz)`. -/
@[expose] def copyBytes (dst : Nat → UInt8) (dstOff : Nat)
    (src : Nat → UInt8) (srcOff sz : Nat) : Nat → UInt8 :=
  fun i => if dstOff ≤ i ∧ i < dstOff + sz then src (srcOff + (i - dstOff)) else dst i

/-- Materialize `sz` bytes starting at `off` as a `List UInt8`. -/
@[expose] def sliceBytes (read : Nat → UInt8) (off : Nat) : Nat → List UInt8
  | 0 => []
  | sz + 1 => read off :: sliceBytes read (off + 1) sz

private theorem readBytesBE_congr (r₁ r₂ : Nat → UInt8) :
    (n off : Nat) →
    (∀ j, j < n → r₁ (off + j) = r₂ (off + j)) →
    readBytesBE r₁ off n = readBytesBE r₂ off n
  | 0, _, _ => rfl
  | n + 1, off, hEq => by
    simp only [readBytesBE]
    have h0 : r₁ off = r₂ off := by simpa using hEq 0 (Nat.zero_lt_succ n)
    have hTail : readBytesBE r₁ (off + 1) n = readBytesBE r₂ (off + 1) n :=
      readBytesBE_congr r₁ r₂ n (off + 1) fun j hj => by
        have := hEq (j + 1) (Nat.succ_lt_succ hj)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
    rw [h0, hTail]

private theorem nat_div_mod_pow_256 (x k m : Nat) :
    ((x % (2 ^ (8 * (k + 1 + m)))) / (2 ^ (8 * k))) % 256 =
      (x / (2 ^ (8 * k))) % 256 := by
  have hPow1 : 2 ^ (8 * (k + 1 + m)) = 2 ^ (8 * k) * (256 * 2 ^ (8 * m)) := by
    have h256 : (256 : Nat) = 2 ^ 8 := by decide
    rw [h256, ← Nat.pow_add, ← Nat.pow_add]
    congr 1; omega
  have hPosK : 0 < 2 ^ (8 * k) := Nat.pow_pos (by decide)
  have hPosM : 0 < 256 * 2 ^ (8 * m) := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have hDecomp := Nat.div_add_mod x (2 ^ (8 * (k + 1 + m)))
  have hx : x = x % (2 ^ (8 * (k + 1 + m))) +
      2 ^ (8 * k) * ((x / (2 ^ (8 * (k + 1 + m)))) * (256 * 2 ^ (8 * m))) := by
    have hAssoc : 2 ^ (8 * (k + 1 + m)) * (x / (2 ^ (8 * (k + 1 + m)))) =
        2 ^ (8 * k) * ((x / (2 ^ (8 * (k + 1 + m)))) * (256 * 2 ^ (8 * m))) := by
      rw [hPow1, Nat.mul_assoc, Nat.mul_comm (256 * 2 ^ (8 * m))]
    omega
  conv => rhs; rw [hx]
  rw [Nat.add_mul_div_left _ _ hPosK]
  have hMul256 : (x / (2 ^ (8 * (k + 1 + m)))) * (256 * 2 ^ (8 * m)) =
      ((x / (2 ^ (8 * (k + 1 + m)))) * 2 ^ (8 * m)) * 256 := by
    rw [Nat.mul_comm 256 (2 ^ (8 * m)), ← Nat.mul_assoc]
  rw [hMul256, Nat.add_mul_mod_self_right]

private theorem readBytesBE_nat_eq (read : Nat → UInt8) :
    (n off x : Nat) →
    x < 2 ^ (8 * n) →
    (∀ j, j < n → (read (off + j)).toNat = (x / (2 ^ (8 * (n - 1 - j)))) % 256) →
    readBytesBE read off n = x
  | 0, _, x, hx, _ => by
    simp only [Nat.mul_zero, Nat.pow_zero] at hx
    simp only [readBytesBE]
    omega
  | n + 1, off, x, hx, hBytes => by
    simp only [readBytesBE]
    have hHead : (read off).toNat = (x / (2 ^ (8 * n))) % 256 := by
      have h0 := hBytes 0 (Nat.zero_lt_succ n)
      simpa using h0
    have hPowSplit : 2 ^ (8 * (n + 1)) = 256 * 2 ^ (8 * n) := by
      have h256 : (256 : Nat) = 2 ^ 8 := by decide
      rw [h256, ← Nat.pow_add]
      congr 1; omega
    have hDivLt : x / (2 ^ (8 * n)) < 256 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2))]
      omega
    have hHeadExact : (read off).toNat = x / (2 ^ (8 * n)) := by
      rw [hHead, Nat.mod_eq_of_lt hDivLt]
    have hRemLt : x % (2 ^ (8 * n)) < 2 ^ (8 * n) :=
      Nat.mod_lt x (Nat.pow_pos (by decide))
    have hTail : readBytesBE read (off + 1) n = x % (2 ^ (8 * n)) := by
      apply readBytesBE_nat_eq read n (off + 1) (x % (2 ^ (8 * n))) hRemLt
      intro j hj
      have hj1 := hBytes (j + 1) (Nat.succ_lt_succ hj)
      have hOff : off + 1 + j = off + (j + 1) := by omega
      have hSub : n + 1 - 1 - (j + 1) = n - 1 - j := by omega
      rw [hOff, hj1, hSub]
      have hDivMod := nat_div_mod_pow_256 x (n - 1 - j) j
      rw [show (n - 1 - j) + 1 + j = n by omega] at hDivMod
      exact hDivMod.symm
    rw [hHeadExact, hTail]
    have hDM := Nat.div_add_mod x (2 ^ (8 * n))
    rw [Nat.mul_comm] at hDM
    exact hDM

private theorem uint8_ofNat_toNat_mod (n : Nat) : (UInt8.ofNat (n % 256)).toNat = n % 256 := by
  have hLt : n % 256 < 256 := Nat.mod_lt n (by decide)
  change (n % 256) % 256 = n % 256
  exact Nat.mod_eq_of_lt hLt

/-- Reading back a big-endian 256-bit word just written at `off` recovers `w` identically. -/
theorem readWordBE_writeWordBE_eq (bytes : Nat → UInt8) (off : Nat) (w : EvmWord) :
    readWordBE (writeWordBE bytes off w) off = w := by
  unfold readWordBE
  have hBytes : readBytesBE (writeWordBE bytes off w) off 32 = w.toNat := by
    apply readBytesBE_nat_eq (writeWordBE bytes off w) 32 off w.toNat w.isLt
    intro j hj
    have hIn : off ≤ off + j ∧ off + j < off + 32 := by omega
    simp only [writeWordBE, hIn, and_self, ↓reduceIte, wordByteBE, show off + j - off = j by omega]
    rw [uint8_ofNat_toNat_mod]
    have hExp : (31 - j) * 8 = 8 * (32 - 1 - j) := by omega
    rw [hExp]
  rw [hBytes]
  exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt w.isLt])

/-- Writing a 256-bit word at `off` leaves any disjoint 32-byte word at `off2` untouched. -/
theorem readWordBE_writeWordBE_disjoint (bytes : Nat → UInt8) (off off2 : Nat) (w : EvmWord)
    (hDisj : off2 + 32 ≤ off ∨ off + 32 ≤ off2) :
    readWordBE (writeWordBE bytes off w) off2 = readWordBE bytes off2 := by
  unfold readWordBE
  apply congrArg (BitVec.ofNat 256)
  apply readBytesBE_congr
  intro j hj
  have hOut : ¬ (off ≤ off2 + j ∧ off2 + j < off + 32) := by omega
  simp [writeWordBE, hOut]

/-- Byte-addressed expandable EVM memory (`bytes` + monotonically growing 32-byte aligned `activeSize`). -/
structure EvmMem where
  bytes      : Nat → UInt8
  activeSize : Nat

@[expose] def EvmMem.empty : EvmMem where
  bytes      := fun _ => 0
  activeSize := 0

@[expose] def EvmMem.loadWord (m : EvmMem) (off : Nat) : EvmWord × EvmMem :=
  (readWordBE m.bytes off, { m with activeSize := memorySizeAfterAccess m.activeSize off 32 })

@[expose] def EvmMem.storeWord (m : EvmMem) (off : Nat) (w : EvmWord) : EvmMem :=
  { bytes      := writeWordBE m.bytes off w
    activeSize := memorySizeAfterAccess m.activeSize off 32 }

@[expose] def EvmMem.storeByte (m : EvmMem) (off : Nat) (b : UInt8) : EvmMem :=
  { bytes      := writeByte m.bytes off b
    activeSize := memorySizeAfterAccess m.activeSize off 1 }

@[expose] def EvmMem.copyFrom (m : EvmMem) (dstOff : Nat)
    (src : Nat → UInt8) (srcOff sz : Nat) : EvmMem :=
  if sz == 0 then m
  else
    { bytes      := copyBytes m.bytes dstOff src srcOff sz
      activeSize := memorySizeAfterAccess m.activeSize dstOff sz }

@[expose] def EvmMem.readSlice (m : EvmMem) (off sz : Nat) : List UInt8 × EvmMem :=
  (sliceBytes m.bytes off sz, { m with activeSize := memorySizeAfterAccess m.activeSize off sz })

/-- EIP-5656 reads the original bytes, even when the regions overlap. Both
ranges participate in the expansion charged at the end of the instruction. -/
@[expose] def moveSize (size dst src n : Nat) : Nat :=
  memorySizeAfterAccess size (if decide (dst < src) then src else dst) n

@[expose] def moveGas (size dst src n : Nat) : Nat :=
  gasVeryLow + gasCopy * ceilDiv n 32 +
    (calcMemoryGasCost (moveSize size dst src n) - calcMemoryGasCost size)

@[expose] def EvmMem.move (m : EvmMem) (dst src n : Nat) : EvmMem :=
  ⟨copyBytes m.bytes dst m.bytes src n, moveSize m.activeSize dst src n⟩

/-- Jaune.Keccak.FIPS.keccak256 uses the first 32 sponge bytes in big-endian
order. The shared Keccak-f[1600] sponge uses 24 rounds, rate 136 and pad 0x01.
Its UInt64 lanes are little-endian, so serialize them before decoding a word. -/
@[expose] def evmKeccakBytes (bs : ByteArray) : EvmWord :=
  let h := Aurora.Exec.KeccakDuplexMerkle.keccak256Bytes bs
  let bytes := Aurora.Exec.KeccakDuplexMerkle.hash256ToBytes h
  readWordBE (Aurora.Exec.KeccakDuplexMerkle.byteGetD bytes) 0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem evmKeccakBytes_empty_kat :
    evmKeccakBytes ByteArray.empty =
      0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470#256 := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem evmKeccakBytes_abc_kat :
    evmKeccakBytes ⟨#[0x61, 0x62, 0x63]⟩ =
      0x4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45#256 := by
  decide

@[expose] def keccakSlice (bs : List UInt8) : EvmWord :=
  evmKeccakBytes ⟨bs.toArray⟩

/-! ### 2.1 Mounted Cancun Opcode Set, Bytecode Decoder & `JUMPDEST` Scanner -/

/-- Mounted Jaune instructions plus the Aurora draft opcode `MULFIELD`. -/
inductive CancunOp where
  | stop
  | add
  | mul
  | sub
  | div
  | sdiv
  | mod
  | smod
  | addmod
  | mulmod
  | exp
  | signextend
  | lt
  | gt
  | slt
  | sgt
  | eq
  | iszero
  | andOp
  | orOp
  | xorOp
  | notOp
  | byteOp
  | shl
  | shr
  | sar
  | mulfield
  | keccak256
  | calldataload
  | calldatasize
  | calldatacopy
  | pop
  | mload
  | mstore
  | mstore8
  | sload
  | sstore
  | jump
  | jumpi
  | pc
  | msize
  | gas
  | jumpdest
  | tload
  | tstore
  | mcopy
  | push     (width : Nat) (imm : EvmWord)
  | dup      (depth : Nat)
  | swap     (depth : Nat)
  | ret
  | revert
  | invalid
  deriving DecidableEq, Repr

/-- Encoded byte width of a `CancunOp` (`1 + width` for `PUSH0..PUSH32`, `1` otherwise). -/
@[expose] def cancunOpWidth : CancunOp → Nat
  | .push w _ => 1 + w
  | _         => 1

/-- Decode one instruction from raw EVM bytecode `code` at byte offset `pc`.
Matches `Jaune` / Yellow Paper: reading past `code.length` yields implicit `.stop`;
`0x5f` is `PUSH0`, `0x60..0x7f` are `PUSH1..PUSH32` (zero-padded past end of code),
`0x80..0x8f` are `DUP1..DUP16`, `0x90..0x9f` are `SWAP1..SWAP16`, `0x1f` is Aurora draft `MULFIELD`. -/
@[expose] def decodeCancunAt (code : List UInt8) (pc : Nat) : CancunOp :=
  if code.length ≤ pc then
    .stop
  else
    let b := code.getD pc 0
    if b == 0x00 then .stop
    else if b == 0x01 then .add
    else if b == 0x02 then .mul
    else if b == 0x03 then .sub
    else if b == 0x04 then .div
    else if b == 0x05 then .sdiv
    else if b == 0x06 then .mod
    else if b == 0x07 then .smod
    else if b == 0x08 then .addmod
    else if b == 0x09 then .mulmod
    else if b == 0x0a then .exp
    else if b == 0x0b then .signextend
    else if b == 0x10 then .lt
    else if b == 0x11 then .gt
    else if b == 0x12 then .slt
    else if b == 0x13 then .sgt
    else if b == 0x14 then .eq
    else if b == 0x15 then .iszero
    else if b == 0x16 then .andOp
    else if b == 0x17 then .orOp
    else if b == 0x18 then .xorOp
    else if b == 0x19 then .notOp
    else if b == 0x1a then .byteOp
    else if b == 0x1b then .shl
    else if b == 0x1c then .shr
    else if b == 0x1d then .sar
    else if b == 0x1f then .mulfield
    else if b == 0x20 then .keccak256
    else if b == 0x35 then .calldataload
    else if b == 0x36 then .calldatasize
    else if b == 0x37 then .calldatacopy
    else if b == 0x50 then .pop
    else if b == 0x51 then .mload
    else if b == 0x52 then .mstore
    else if b == 0x53 then .mstore8
    else if b == 0x54 then .sload
    else if b == 0x55 then .sstore
    else if b == 0x56 then .jump
    else if b == 0x57 then .jumpi
    else if b == 0x58 then .pc
    else if b == 0x59 then .msize
    else if b == 0x5a then .gas
    else if b == 0x5b then .jumpdest
    else if b == 0x5c then .tload
    else if b == 0x5d then .tstore
    else if b == 0x5e then .mcopy
    else if b == 0x5f then .push 0 0#256
    else if 0x60 ≤ b.toNat ∧ b.toNat ≤ 0x7f then
      let w := b.toNat - 0x5f
      let imm := BitVec.ofNat 256 (readBytesBE (fun i => code.getD i 0) (pc + 1) w)
      .push w imm
    else if 0x80 ≤ b.toNat ∧ b.toNat ≤ 0x8f then
      .dup (b.toNat - 0x7f)
    else if 0x90 ≤ b.toNat ∧ b.toNat ≤ 0x9f then
      .swap (b.toNat - 0x8f)
    else if b == 0xf3 then .ret
    else if b == 0xfd then .revert
    else .invalid

/-- Forward instruction-boundary scanner verifying that `target` is an in-bounds `JUMPDEST`
(`0x5b`) outside any `PUSH1..PUSH32` immediate payload (`Jaune/Machine.lean:3310`). -/
@[expose] def scanJumpDestsAux (code : List UInt8) (target : Nat) : Nat → Nat → Bool
  | _, 0 => false
  | pos, fuel + 1 =>
    if code.length ≤ pos then false
    else if target < pos then false
    else if pos == target then code.getD pos 0 == 0x5b
    else
      let b := code.getD pos 0
      let step := if 0x60 ≤ b.toNat ∧ b.toNat ≤ 0x7f then 1 + (b.toNat - 0x5f) else 1
      scanJumpDestsAux code target (pos + step) fuel

/-- Authoritative `JUMPDEST` validator (`isValidJumpDest`). -/
@[expose] def isValidJumpDest (code : List UInt8) (target : Nat) : Bool :=
  scanJumpDestsAux code target 0 (code.length + 1)

/-- **Push-Data `JUMPDEST` Rejection Witness (`pushData_not_validJumpDest`):**
In `[0x60, 0x5b, 0x5b]` (`PUSH1 0x5b; JUMPDEST`), offset `1` (the `0x5b` inside `PUSH1` immediate
data) is rejected while offset `2` (the real `JUMPDEST`) is accepted. -/
theorem pushData_not_validJumpDest :
    isValidJumpDest [0x60, 0x5b, 0x5b] 1 = false ∧
    isValidJumpDest [0x60, 0x5b, 0x5b] 2 = true := by
  decide

/-! ## 3. Structured Cancun World State, Stack Ops & Authoritative Step Semantics -/

/-- Total list swap of index `0` with index `depth` (`1 ≤ depth < stk.length`). -/
@[expose] def stackSwapAt (stk : List EvmWord) (depth : Nat) : Option (List EvmWord) :=
  match stk with
  | [] => none
  | top :: rest =>
    if depth == 0 then none
    else
      match rest[depth - 1]? with
      | none => none
      | some target =>
        some (target :: rest.set (depth - 1) top)

private theorem stackSwapAt_length {stk stk' : List EvmWord} {d : Nat}
    (h : stackSwapAt stk d = some stk') : stk'.length = stk.length := by
  cases stk with
  | nil => simp [stackSwapAt] at h
  | cons top rest =>
    unfold stackSwapAt at h
    by_cases hd : d = 0
    · simp [hd] at h
    · have hd' : (d == 0) = false := beq_eq_false_iff_ne.mpr hd
      simp only [hd', Bool.false_eq_true, ↓reduceIte] at h
      cases hGet : rest[d - 1]? with
      | none => rw [hGet] at h; cases h
      | some tgt =>
        rw [hGet] at h
        injection h with hEq
        subst hEq
        simp

/-- Full Cancun + EIP-8288 world state carried inside `jauneCancunSig.Mem`:
operand stack, byte-addressed expandable memory, persistent storage + transaction-start snapshot
(for exact EIP-2200 `SSTORE` pricing), EIP-2929 warm-slot set, EIP-1153 transient storage,
calldata, bytecode, return buffer, revert flag, and `isStatic` flag. -/
structure CancunWorld where
  stack       : List EvmWord
  mem         : EvmMem
  storage     : EvmWord → EvmWord
  origStorage : EvmWord → EvmWord
  warmSlots   : EvmWord → Bool
  tstorage    : EvmWord → EvmWord
  calldata    : List UInt8
  code        : List UInt8
  returnData  : List UInt8
  reverted    : Bool
  isStatic    : Bool
  /-- Immutable frame entry snapshots. origStorage belongs to the transaction. -/
  initialStorage : EvmWord → EvmWord := storage
  initialTStorage : EvmWord → EvmWord := tstorage
  initialWarmSlots : EvmWord → Bool := warmSlots

/-- Concrete reference machine state for `jauneCancunMachine`. -/
structure CancunState where
  world  : CancunWorld
  gasRem : Nat
  pc     : Nat

abbrev CancunState.initialStorage (s : CancunState) := s.world.initialStorage
abbrev CancunState.initialTStorage (s : CancunState) := s.world.initialTStorage

@[expose] def CancunWorld.rollback (w : CancunWorld) : CancunWorld :=
  { w with storage := w.initialStorage, tstorage := w.initialTStorage,
           warmSlots := w.initialWarmSlots, reverted := true }

@[expose] def storageSet (st : EvmWord → EvmWord) (k v : EvmWord) : EvmWord → EvmWord :=
  fun q => if q == k then v else st q

@[expose] def warmSlotAdd (ws : EvmWord → Bool) (k : EvmWord) : EvmWord → Bool :=
  fun q => if q == k then true else ws q

/-- Execute one pure `CancunOp` transition on `CancunWorld`, returning
`(nextWorld, accessedMemSpans, gasCost, nextPc)` or `none` on exceptional fault
(stack underflow/overflow, invalid opcode, invalid jump destination, static write, or SSTORE
2300-gas stipend sentry). -/
@[expose] def cancunApplyOp (op : CancunOp) (w : CancunWorld) (pc gasBefore : Nat) :
    Option (CancunWorld × List (Nat × Nat) × Nat × Nat) :=
  match op with
  | .stop =>
    some ({ w with returnData := [], reverted := false }, [], 0, pc)
  | .add =>
    match w.stack with
    | a :: b :: rest => some ({ w with stack := (a + b) :: rest }, [], gasVeryLow, pc + 1)
    | _ => none
  | .mul =>
    match w.stack with
    | a :: b :: rest => some ({ w with stack := (a * b) :: rest }, [], gasLow, pc + 1)
    | _ => none
  | .sub =>
    match w.stack with
    | a :: b :: rest => some ({ w with stack := (a - b) :: rest }, [], gasVeryLow, pc + 1)
    | _ => none
  | .div =>
    match w.stack with
    | a :: b :: rest => some ({ w with stack := evmDiv a b :: rest }, [], gasLow, pc + 1)
    | _ => none
  | .sdiv =>
    match w.stack with
    | a :: b :: rest => some ({ w with stack := evmSdiv a b :: rest }, [], gasLow, pc + 1)
    | _ => none
  | .mod =>
    match w.stack with
    | a :: b :: rest => some ({ w with stack := evmMod a b :: rest }, [], gasLow, pc + 1)
    | _ => none
  | .smod =>
    match w.stack with
    | a :: b :: rest => some ({ w with stack := evmSmod a b :: rest }, [], gasLow, pc + 1)
    | _ => none
  | .exp =>
    match w.stack with
    | a :: b :: rest => some ({ w with stack := evmExp a b :: rest }, [], expGas b, pc + 1)
    | _ => none
  | .signextend =>
    match w.stack with
    | a :: b :: rest => some ({ w with stack := evmSignextend a b :: rest }, [], gasLow, pc + 1)
    | _ => none
  | .mcopy =>
    match w.stack with
    | dst :: src :: n :: rest =>
      some ({ w with stack := rest, mem := w.mem.move dst.toNat src.toNat n.toNat },
        [(src.toNat, n.toNat), (dst.toNat, n.toNat)],
        moveGas w.mem.activeSize dst.toNat src.toNat n.toNat, pc + 1)
    | _ => none
  | .addmod =>
    match w.stack with
    | a :: b :: m :: rest => some ({ w with stack := evmAddmod a b m :: rest }, [], gasMid, pc + 1)
    | _ => none
  | .mulmod =>
    match w.stack with
    | a :: b :: m :: rest => some ({ w with stack := evmMulmod a b m :: rest }, [], gasMid, pc + 1)
    | _ => none
  | .lt =>
    match w.stack with
    | a :: b :: rest => some ({ w with stack := evmLt a b :: rest }, [], gasVeryLow, pc + 1)
    | _ => none
  | .gt =>
    match w.stack with
    | a :: b :: rest => some ({ w with stack := evmGt a b :: rest }, [], gasVeryLow, pc + 1)
    | _ => none
  | .slt =>
    match w.stack with
    | a :: b :: rest => some ({ w with stack := evmSlt a b :: rest }, [], gasVeryLow, pc + 1)
    | _ => none
  | .sgt =>
    match w.stack with
    | a :: b :: rest => some ({ w with stack := evmSgt a b :: rest }, [], gasVeryLow, pc + 1)
    | _ => none
  | .eq =>
    match w.stack with
    | a :: b :: rest => some ({ w with stack := evmEq a b :: rest }, [], gasVeryLow, pc + 1)
    | _ => none
  | .iszero =>
    match w.stack with
    | a :: rest => some ({ w with stack := evmIsZero a :: rest }, [], gasVeryLow, pc + 1)
    | _ => none
  | .andOp =>
    match w.stack with
    | a :: b :: rest => some ({ w with stack := (a &&& b) :: rest }, [], gasVeryLow, pc + 1)
    | _ => none
  | .orOp =>
    match w.stack with
    | a :: b :: rest => some ({ w with stack := (a ||| b) :: rest }, [], gasVeryLow, pc + 1)
    | _ => none
  | .xorOp =>
    match w.stack with
    | a :: b :: rest => some ({ w with stack := (a ^^^ b) :: rest }, [], gasVeryLow, pc + 1)
    | _ => none
  | .notOp =>
    match w.stack with
    | a :: rest => some ({ w with stack := (~~~a) :: rest }, [], gasVeryLow, pc + 1)
    | _ => none
  | .byteOp =>
    match w.stack with
    | idx :: val :: rest => some ({ w with stack := evmByte idx val :: rest }, [], gasVeryLow, pc + 1)
    | _ => none
  | .shl =>
    match w.stack with
    | sh :: val :: rest => some ({ w with stack := evmShl sh val :: rest }, [], gasVeryLow, pc + 1)
    | _ => none
  | .shr =>
    match w.stack with
    | sh :: val :: rest => some ({ w with stack := evmShr sh val :: rest }, [], gasVeryLow, pc + 1)
    | _ => none
  | .sar =>
    match w.stack with
    | sh :: val :: rest => some ({ w with stack := evmSar sh val :: rest }, [], gasVeryLow, pc + 1)
    | _ => none
  | .mulfield =>
    match w.stack with
    | a :: b :: rest =>
      let prod := gf192ToWord256 (GF2_192.mul (word256ToGf192 a) (word256ToGf192 b))
      some ({ w with stack := prod :: rest }, [], gasEip8288Mulfield, pc + 1)
    | _ => none
  | .keccak256 =>
    match w.stack with
    | offW :: szW :: rest =>
      let off := offW.toNat
      let sz := szW.toNat
      let cost := gasKeccak256 + gasKeccak256Word * ceilDiv sz 32 +
        memoryExpansionCost w.mem.activeSize off sz
      let (slice, mem') := w.mem.readSlice off sz
      let digest := keccakSlice slice
      some ({ w with stack := digest :: rest, mem := mem' }, [(off, sz)], cost, pc + 1)
    | _ => none
  | .calldataload =>
    match w.stack with
    | offW :: rest =>
      let word := readWordBE (fun i => w.calldata.getD i 0) offW.toNat
      some ({ w with stack := word :: rest }, [], gasVeryLow, pc + 1)
    | _ => none
  | .calldatasize =>
    if decide (w.stack.length < maxStackDepth) then
      some ({ w with stack := BitVec.ofNat 256 w.calldata.length :: w.stack }, [], gasBase, pc + 1)
    else none
  | .calldatacopy =>
    match w.stack with
    | dstW :: srcW :: szW :: rest =>
      let dst := dstW.toNat
      let src := srcW.toNat
      let sz := szW.toNat
      let cost := gasVeryLow + gasCopy * ceilDiv sz 32 +
        memoryExpansionCost w.mem.activeSize dst sz
      let mem' := w.mem.copyFrom dst (fun i => w.calldata.getD i 0) src sz
      some ({ w with stack := rest, mem := mem' }, [(dst, sz)], cost, pc + 1)
    | _ => none
  | .pop =>
    match w.stack with
    | _ :: rest => some ({ w with stack := rest }, [], gasBase, pc + 1)
    | [] => none
  | .mload =>
    match w.stack with
    | offW :: rest =>
      let off := offW.toNat
      let cost := gasVeryLow + memoryExpansionCost w.mem.activeSize off 32
      let (word, mem') := w.mem.loadWord off
      some ({ w with stack := word :: rest, mem := mem' }, [(off, 32)], cost, pc + 1)
    | _ => none
  | .mstore =>
    match w.stack with
    | offW :: val :: rest =>
      let off := offW.toNat
      let cost := gasVeryLow + memoryExpansionCost w.mem.activeSize off 32
      let mem' := w.mem.storeWord off val
      some ({ w with stack := rest, mem := mem' }, [(off, 32)], cost, pc + 1)
    | _ => none
  | .mstore8 =>
    match w.stack with
    | offW :: val :: rest =>
      let off := offW.toNat
      let cost := gasVeryLow + memoryExpansionCost w.mem.activeSize off 1
      let mem' := w.mem.storeByte off (UInt8.ofNat (val.toNat % 256))
      some ({ w with stack := rest, mem := mem' }, [(off, 1)], cost, pc + 1)
    | _ => none
  | .sload =>
    match w.stack with
    | key :: rest =>
      let isWarm := w.warmSlots key
      let cost := sloadGas isWarm
      let val := w.storage key
      some ({ w with stack := val :: rest, warmSlots := warmSlotAdd w.warmSlots key },
        [(key.toNat, 32)], cost, pc + 1)
    | _ => none
  | .sstore =>
    match w.stack with
    | key :: newVal :: rest =>
      if w.isStatic then none
      else if decide (gasBefore ≤ gasCallStipend) then none
      else
        let isWarm := w.warmSlots key
        let origVal := w.origStorage key
        let curVal := w.storage key
        let cost := sstoreGas isWarm origVal curVal newVal
        some ({ w with
          stack := rest
          storage := storageSet w.storage key newVal
          warmSlots := warmSlotAdd w.warmSlots key }, [(key.toNat, 32)], cost, pc + 1)
    | _ => none
  | .jump =>
    match w.stack with
    | dest :: rest =>
      if isValidJumpDest w.code dest.toNat then
        some ({ w with stack := rest }, [], gasMid, dest.toNat)
      else none
    | _ => none
  | .jumpi =>
    match w.stack with
    | dest :: cond :: rest =>
      if cond == 0#256 then
        some ({ w with stack := rest }, [], gasHigh, pc + 1)
      else if isValidJumpDest w.code dest.toNat then
        some ({ w with stack := rest }, [], gasHigh, dest.toNat)
      else none
    | _ => none
  | .pc =>
    if decide (w.stack.length < maxStackDepth) then
      some ({ w with stack := BitVec.ofNat 256 pc :: w.stack }, [], gasBase, pc + 1)
    else none
  | .msize =>
    if decide (w.stack.length < maxStackDepth) then
      some ({ w with stack := BitVec.ofNat 256 w.mem.activeSize :: w.stack }, [], gasBase, pc + 1)
    else none
  | .gas =>
    if decide (w.stack.length < maxStackDepth) then
      some ({ w with stack := BitVec.ofNat 256 (gasBefore - gasBase) :: w.stack }, [], gasBase, pc + 1)
    else none
  | .jumpdest =>
    some (w, [], gasJumpdest, pc + 1)
  | .tload =>
    match w.stack with
    | key :: rest =>
      some ({ w with stack := w.tstorage key :: rest }, [(key.toNat, 32)], gasWarmStorageRead, pc + 1)
    | _ => none
  | .tstore =>
    match w.stack with
    | key :: val :: rest =>
      if w.isStatic then none
      else
        some ({ w with stack := rest, tstorage := storageSet w.tstorage key val },
          [(key.toNat, 32)], gasWarmStorageRead, pc + 1)
    | _ => none
  | .push width imm =>
    if decide (w.stack.length < maxStackDepth) then
      let cost := if width == 0 then gasBase else gasVeryLow
      some ({ w with stack := imm :: w.stack }, [], cost, pc + 1 + width)
    else none
  | .dup depth =>
    if depth == 0 then none
    else if decide (w.stack.length < maxStackDepth) then
      match w.stack[depth - 1]? with
      | none => none
      | some v => some ({ w with stack := v :: w.stack }, [], gasVeryLow, pc + 1)
    else none
  | .swap depth =>
    match stackSwapAt w.stack depth with
    | none => none
    | some stk' => some ({ w with stack := stk' }, [], gasVeryLow, pc + 1)
  | .ret =>
    match w.stack with
    | offW :: szW :: rest =>
      let off := offW.toNat
      let sz := szW.toNat
      let cost := memoryExpansionCost w.mem.activeSize off sz
      let (out, mem') := w.mem.readSlice off sz
      some ({ w with stack := rest, mem := mem', returnData := out, reverted := false },
        [(off, sz)], cost, pc)
    | _ => none
  | .revert =>
    match w.stack with
    | offW :: szW :: rest =>
      let off := offW.toNat
      let sz := szW.toNat
      let cost := memoryExpansionCost w.mem.activeSize off sz
      let (out, mem') := w.mem.readSlice off sz
      some ({ w.rollback with stack := rest, mem := mem', returnData := out },
        [(off, sz)], cost, pc)
    | _ => none
  | .invalid => none

/-- Authoritative single-step transition for `jauneCancunMachine`.
Exit code `0` = normal `STOP`/`RETURN`, exit code `1` = `REVERT`. -/
@[expose] def jauneCancunStep (s : CancunState) : IsaStepOutcome CancunState Unit :=
  let op := decodeCancunAt s.world.code s.pc
  match op with
  | .invalid => .fault faultMemAccess
  | .stop =>
    match cancunApplyOp .stop s.world s.pc s.gasRem with
    | none => .fault faultMemAccess
    | some (w', _, cost, _) =>
      if decide (cost ≤ s.gasRem) then
        .halted { s with world := w', gasRem := s.gasRem - cost } 0
      else .fault faultOutOfMeter
  | .ret =>
    match cancunApplyOp .ret s.world s.pc s.gasRem with
    | none => .fault faultMemAccess
    | some (w', _, cost, _) =>
      if decide (cost ≤ s.gasRem) then
        .halted { s with world := w', gasRem := s.gasRem - cost } 0
      else .fault faultOutOfMeter
  | .revert =>
    match cancunApplyOp .revert s.world s.pc s.gasRem with
    | none => .fault faultMemAccess
    | some (w', _, cost, _) =>
      if decide (cost ≤ s.gasRem) then
        .halted { s with world := w', gasRem := s.gasRem - cost } 1
      else .fault faultOutOfMeter
  | _ =>
    match cancunApplyOp op s.world s.pc s.gasRem with
    | none => .fault faultMemAccess
    | some (w', _, cost, nextPc) =>
      if decide (cost ≤ s.gasRem) then
        .next { world := w', gasRem := s.gasRem - cost, pc := nextPc }
      else .fault faultOutOfMeter

/-- Reference `Aurora.Lift.Machine` for `Jaune` Cancun + EIP-8288 EVM. -/
abbrev jauneCancunMachine : Machine where
  State  := CancunState
  Op     := CancunOp
  EnvReq := Unit
  fetch  := fun s => some (decodeCancunAt s.world.code s.pc)
  step   := jauneCancunStep

/-! ## 4. Certified `jauneCancunSig` & `jauneCancunTable` (`Table.sound` Over All Opcodes) -/

/-- Exact gas charge of `op` in world `w` (independent of `gasBefore` for every `CancunOp`). -/
@[expose] def cancunOpGasOnly (op : CancunOp) (w : CancunWorld) : Nat :=
  match op with
  | .stop => 0
  | .add | .sub | .lt | .gt | .slt | .sgt | .eq | .iszero
  | .andOp | .orOp | .xorOp | .notOp | .byteOp | .shl | .shr | .sar
  | .calldataload | .dup _ | .swap _ => gasVeryLow
  | .mul | .div | .sdiv | .mod | .smod | .signextend => gasLow
  | .exp =>
    match w.stack with
    | _ :: e :: _ => expGas e
    | _ => 0
  | .mcopy =>
    match w.stack with
    | d :: a :: n :: _ => moveGas w.mem.activeSize d.toNat a.toNat n.toNat
    | _ => 0
  | .addmod | .mulmod | .jump => gasMid
  | .jumpi => gasHigh
  | .mulfield => gasEip8288Mulfield
  | .calldatasize | .pop | .pc | .msize | .gas => gasBase
  | .jumpdest => gasJumpdest
  | .tload | .tstore => gasWarmStorageRead
  | .push width _ => if width == 0 then gasBase else gasVeryLow
  | .keccak256 =>
    match w.stack with
    | offW :: szW :: _ =>
      gasKeccak256 + gasKeccak256Word * ceilDiv szW.toNat 32 +
        memoryExpansionCost w.mem.activeSize offW.toNat szW.toNat
    | _ => 0
  | .calldatacopy =>
    match w.stack with
    | dstW :: _ :: szW :: _ =>
      gasVeryLow + gasCopy * ceilDiv szW.toNat 32 +
        memoryExpansionCost w.mem.activeSize dstW.toNat szW.toNat
    | _ => 0
  | .mload =>
    match w.stack with
    | offW :: _ => gasVeryLow + memoryExpansionCost w.mem.activeSize offW.toNat 32
    | _ => 0
  | .mstore =>
    match w.stack with
    | offW :: _ :: _ => gasVeryLow + memoryExpansionCost w.mem.activeSize offW.toNat 32
    | _ => 0
  | .mstore8 =>
    match w.stack with
    | offW :: _ :: _ => gasVeryLow + memoryExpansionCost w.mem.activeSize offW.toNat 1
    | _ => 0
  | .sload =>
    match w.stack with
    | key :: _ => sloadGas (w.warmSlots key)
    | _ => 0
  | .sstore =>
    match w.stack with
    | key :: newVal :: _ =>
      sstoreGas (w.warmSlots key) (w.origStorage key) (w.storage key) newVal
    | _ => 0
  | .ret | .revert =>
    match w.stack with
    | offW :: szW :: _ => memoryExpansionCost w.mem.activeSize offW.toNat szW.toNat
    | _ => 0
  | .invalid => 0

private theorem cancunApplyOp_cost_eq (op : CancunOp) (w : CancunWorld) (pc g : Nat)
    {w' : CancunWorld} {spans : List (Nat × Nat)} {cost nextPc : Nat}
    (h : cancunApplyOp op w pc g = some (w', spans, cost, nextPc)) :
    cost = cancunOpGasOnly op w := by
  cases op <;> unfold cancunApplyOp at h <;> unfold cancunOpGasOnly <;> dsimp only at h ⊢
  all_goals
    repeat' first | split at h | contradiction | (injection h with he; cases he; rfl)

/-- Next-PC predictor for any `CancunOp` (independent of `gasBefore`!). -/
@[expose] def cancunNextPc (op : CancunOp) (w : CancunWorld) (pc : Nat) : Nat :=
  match op with
  | .jump =>
    match w.stack with
    | dest :: _ => dest.toNat
    | _ => pc
  | .jumpi =>
    match w.stack with
    | dest :: cond :: _ => if cond == 0#256 then pc + 1 else dest.toNat
    | _ => pc
  | .push width _ => pc + 1 + width
  | .stop | .ret | .revert | .invalid => pc
  | _ => pc + 1

/-- The second component carries a byte count or a second operand to an exact
ternary primitive. Intermediate products, offsets and gas stay unbounded. -/
abbrev CancunValue := Nat × Nat

inductive CancunLoad where
  | gas | height | stack | existsAt | active | memWord | digest | calldata | calldataSize
  | storage | original | transient | warm | staticMode | jumpdest

inductive CancunStore where
  | charge | drop | push | swap | expand | word | byte | copyData | move
  | storage | transient | warm | output | rollback

inductive CancunUnary where
  | notOp | iszero | expCost | copyCost | hashCost | loadCost

inductive CancunBinary where
  | pair | plus | minus | expansion | storeCost
  | add | mul | sub | div | sdiv | mod | smod | exp | signextend | addmod | mulmod
  | lt | gt | slt | sgt | eq | andOp | orOp | xorOp | byteOp | shl | shr | sar | mulfield

inductive CancunPred where
  | eq | le | lt

namespace Regions

@[expose] def num (n : Nat) : CancunValue := (n, 0)
@[expose] def word (w : EvmWord) : CancunValue := num w.toNat
@[expose] def bv (x : CancunValue) : EvmWord := BitVec.ofNat 256 x.1
@[expose] def flag (b : Bool) : CancunValue := num b.toNat

@[expose] def unary (op : CancunUnary) (x : CancunValue) : CancunValue :=
  match op with
  | .notOp => word (~~~(bv x))
  | .iszero => word (evmIsZero (bv x))
  | .expCost => num (expGas (bv x))
  | .copyCost => num (gasVeryLow + gasCopy * ceilDiv x.1 32)
  | .hashCost => num (gasKeccak256 + gasKeccak256Word * ceilDiv x.1 32)
  | .loadCost => num (sloadGas (x.1 == 1))

@[expose] def binary (op : CancunBinary) (x y : CancunValue) : CancunValue :=
  let a := bv x
  let b := bv y
  match op with
  | .pair => (x.1, y.1)
  | .plus => num (x.1 + y.1)
  | .minus => num (x.1 - y.1)
  | .expansion => num (memoryExpansionCost x.1 y.1 y.2)
  | .storeCost => num (sstoreGas (x.1 == 1) (BitVec.ofNat 256 x.2) b (BitVec.ofNat 256 y.2))
  | .add => word (a + b)
  | .mul => word (a * b)
  | .sub => word (a - b)
  | .div => word (evmDiv a b)
  | .sdiv => word (evmSdiv a b)
  | .mod => word (evmMod a b)
  | .smod => word (evmSmod a b)
  | .exp => word (evmExp a b)
  | .signextend => word (evmSignextend a b)
  | .addmod => word (evmAddmod a (BitVec.ofNat 256 x.2) b)
  | .mulmod => word (evmMulmod a (BitVec.ofNat 256 x.2) b)
  | .lt => word (evmLt a b)
  | .gt => word (evmGt a b)
  | .slt => word (evmSlt a b)
  | .sgt => word (evmSgt a b)
  | .eq => word (evmEq a b)
  | .andOp => word (a &&& b)
  | .orOp => word (a ||| b)
  | .xorOp => word (a ^^^ b)
  | .byteOp => word (evmByte a b)
  | .shl => word (evmShl a b)
  | .shr => word (evmShr a b)
  | .sar => word (evmSar a b)
  | .mulfield => word (gf192ToWord256 (GF2_192.mul (word256ToGf192 a) (word256ToGf192 b)))

@[expose] def pred (op : CancunPred) (x y : CancunValue) : Bool :=
  match op with
  | .eq => x.1 == y.1
  | .le => decide (x.1 ≤ y.1)
  | .lt => decide (x.1 < y.1)

abbrev Frame := CancunWorld × Nat
abbrev Spans := List (CancunValue × Nat)

@[expose] def load (op : CancunLoad) (m : Frame) (p : CancunValue) :
    Option (CancunValue × Spans × Nat) :=
  let w := m.1
  let a := p.1
  let get (x : CancunValue) : Option (CancunValue × Spans × Nat) := some (x, [], 0)
  match op with
  | .gas => get (num m.2)
  | .height => get (num w.stack.length)
  | .existsAt => get (flag w.stack[a]?.isSome)
  | .stack => some (word (w.stack.getD a 0#256), [(p, 32)], 0)
  | .active => get (num w.mem.activeSize)
  | .memWord => some (word (readWordBE w.mem.bytes a), [(p, 32)], 0)
  | .digest => some (word (keccakSlice (sliceBytes w.mem.bytes a p.2)), [(num a, p.2)], 0)
  | .calldata => some (word (readWordBE (fun i => w.calldata.getD i 0) a), [(p, 32)], 0)
  | .calldataSize => get (num w.calldata.length)
  | .storage => some (word (w.storage (bv p)), [(p, 32)], 0)
  | .original => get (word (w.origStorage (bv p)))
  | .transient => some (word (w.tstorage (bv p)), [(p, 32)], 0)
  | .warm => get (flag (w.warmSlots (bv p)))
  | .staticMode => get (flag w.isStatic)
  | .jumpdest => get (flag (isValidJumpDest w.code a))

/-- Each store has one effect. In particular charge only debits the meter
and its readable mirror. No store decodes or executes an instruction. -/
@[expose] def store (op : CancunStore) (m : Frame) (p x : CancunValue) :
    Option (Frame × Spans × Nat) :=
  let w := m.1
  let a := p.1
  let put (u : CancunWorld) (spans : Spans) : Option (Frame × Spans × Nat) :=
    some ((u, m.2), spans, 0)
  match op with
  | .charge => some ((w, m.2 - x.1), [], x.1)
  | .drop => put { w with stack := w.stack.drop a } []
  | .push => put { w with stack := bv x :: w.stack } [(num 0, 32)]
  | .swap =>
    match stackSwapAt w.stack a with
    | none => none
    | some stack => put { w with stack } [(num 0, 32), (p, 32)]
  | .expand => put { w with mem := { w.mem with
      activeSize := memorySizeAfterAccess w.mem.activeSize a x.1 } } []
  | .word => put { w with mem := w.mem.storeWord a (bv x) } [(p, 32)]
  | .byte => put { w with mem := w.mem.storeByte a (UInt8.ofNat (x.1 % 256)) } [(p, 1)]
  | .copyData => put { w with mem := w.mem.copyFrom a (fun i => w.calldata.getD i 0) x.1 x.2 }
      [(num x.1, x.2), (p, x.2)]
  | .move => put { w with mem := w.mem.move a x.1 x.2 } [(num x.1, x.2), (p, x.2)]
  | .storage => put { w with storage := storageSet w.storage (bv p) (bv x) } [(p, 32)]
  | .transient => put { w with tstorage := storageSet w.tstorage (bv p) (bv x) } [(p, 32)]
  | .warm => put { w with warmSlots := warmSlotAdd w.warmSlots (bv p) } []
  | .output => put { w with returnData := sliceBytes w.mem.bytes a x.1, reverted := false }
      [(p, x.1)]
  | .rollback => put w.rollback []

end Regions

abbrev jauneCancunSig : MachineSig where
  Reg        := Empty
  Word       := CancunValue
  Addr       := CancunValue
  Mem        := Regions.Frame
  Op1        := CancunUnary
  Op2        := CancunBinary
  PredOp     := CancunPred
  LoadOp     := CancunLoad
  StoreOp    := CancunStore
  regEq      := fun _ _ => true
  regEq_iff  := fun a => nomatch a
  addrEq     := fun a b => decide (a = b)
  addrEq_iff := fun _ _ => decide_eq_true_iff
  zeroWord   := (0, 0)
  addrOfWord := id
  wordOfAddr := id
  evalOp1    := Regions.unary
  evalOp2    := Regions.binary
  doitOp1    := fun _ => false
  doitOp2    := fun _ => false
  evalPred   := Regions.pred
  doitPred   := fun _ => false
  evalLoad   := Regions.load
  evalStore  := Regions.store

@[expose] def jauneCancunEnc (s : CancunState) : jauneCancunSig.Val where
  pc := Regions.num s.pc
  regs := Empty.elim
  mem := (s.world, s.gasRem)
  meter := s.gasRem

namespace Regions

abbrev T := StepTerm jauneCancunSig
abbrev R := StepRegion jauneCancunSig Unit
abbrev W := CancunStore × T × T
abbrev C := NextCtrl jauneCancunSig Unit
abbrev b (i : Nat) : T := .bvar i
abbrev k (i : Nat) : T := .const (num i)
abbrev pair (x y : T) : T := .bin .pair x y
abbrev advance : C := .jump (.bin .plus .pc (k 1))
abbrev bad : R := .commit [] [] 0 (.fault faultMemAccess)
abbrev pop (n : Nat) : W := (.drop, k n, k 0)
abbrev push (v : T) : W := (.push, k 0, v)

/-- The stack is top-first. After the arity check and loads the last
operand is b0. The entry snapshot is never read through a pending write. -/
@[expose] def operands (n : Nat) (body : R) : R :=
  let loads : R := match n with
    | 1 => StepRegion.letLoad .need .stack (k 0) body
    | 2 => .letLoad .need .stack (k 0) (.letLoad .need .stack (k 1) body)
    | _ => .letLoad .need .stack (k 0) (.letLoad .need .stack (k 1)
          (.letLoad .need .stack (k 2) body))
  .letLoad .neg .existsAt (k (n - 1)) (.gammaMux (.cmp .eq (b 0) (k 1)) loads bad)

@[expose] def room (body : R) : R :=
  .letLoad .neg .height (k 0) (.gammaMux (.cmp .lt (b 0) (k maxStackDepth)) body bad)

/-- Inside the paid arm, b0 is available gas and b1 is the charge.
The dynamic charge flows to the StepRegion meter through a debit store. -/
@[expose] def pay (cost : T) (body : R) : R :=
  .letVal .need cost (.letLoad .need .gas (k 0)
    (.gammaMux (.cmp .le (b 1) (b 0)) body (.commit [] [] 0 (.fault faultOutOfMeter))))

@[expose] def finish (extra : Nat) (writes : List W) (ctrl : C := advance) : R :=
  .commit [] ((.charge, k 0, b (extra + 1)) :: writes) 0 ctrl

@[expose] def alu (n : Nat) (cost value : T) : R :=
  operands n (pay cost (.letVal .pos value (finish 1 [pop n, push (b 0)])))

@[expose] def bin (op : CancunBinary) (cost : T := k gasVeryLow) : R :=
  alu 2 cost (.bin op (b 3) (b 2))

@[expose] def produce (value : T) : R :=
  room (pay (k gasBase) (.letVal .pos value (finish 1 [push (b 0)])))

@[expose] def validJump (dest : T) (n : Nat) : R :=
  .letLoad .neg .jumpdest dest (.gammaMux (.cmp .eq (b 0) (k 1))
    (pay (k (if n == 1 then gasMid else gasHigh)) (finish 0 [pop n] (.jump (b (n + 2))))) bad)

@[expose] def writeSlot (persistent : Bool) : R :=
  operands 2 (.letLoad .neg .staticMode (k 0) (.gammaMux (.cmp .eq (b 0) (k 1)) bad
    (if persistent then
      .letLoad .neg .gas (k 0) (.gammaMux (.cmp .le (b 0) (k gasCallStipend)) bad
        (.letLoad .need .warm (b 3) (.letLoad .need .original (b 4)
          (.letLoad .need .storage (b 5)
            (pay (.bin .storeCost (pair (b 2) (b 1)) (pair (b 0) (b 5)))
              (finish 0 [pop 2, (.storage, b 8, b 7), (.warm, b 8, k 0)]))))))
    else pay (k gasWarmStorageRead) (finish 0 [pop 2, (.transient, b 4, b 3)]))))

@[expose] def expansion (size off len : T) : T := .bin .expansion size (pair off len)

@[expose] def copy (move : Bool) : R :=
  operands 3 (.letLoad .need .active (k 0)
    (pay (.bin .plus (.un .copyCost (b 1))
      (expansion (b 0) (if move then .select .lt (b 3) (b 2) (b 2) (b 3) else b 3) (b 1)))
      (finish 0 [pop 3, (if move then .move else .copyData, b 5, pair (b 4) (b 3))])))

@[expose] def exit (revert : Bool) : R :=
  operands 2 (.letLoad .need .active (k 0)
    (pay (expansion (b 0) (b 2) (b 1))
      (finish 0 ([pop 2, (.expand, b 4, b 3), (.output, b 4, b 3)] ++
        if revert then [(.rollback, k 0, k 0)] else []) (.halt revert.toNat))))

end Regions

open Regions in
@[expose] def jauneCancunTableSem : CancunOp → StepRegion jauneCancunSig Unit
  | .stop => pay (k 0) (finish 0 [(.output, k 0, k 0)] (.halt 0))
  | .invalid => bad
  | .add => bin .add
  | .mul => bin .mul (k gasLow)
  | .sub => bin .sub
  | .div => bin .div (k gasLow)
  | .sdiv => bin .sdiv (k gasLow)
  | .mod => bin .mod (k gasLow)
  | .smod => bin .smod (k gasLow)
  | .exp => bin .exp (.un .expCost (b 0))
  | .signextend => bin .signextend (k gasLow)
  | .addmod => alu 3 (k gasMid) (.bin .addmod (pair (b 4) (b 3)) (b 2))
  | .mulmod => alu 3 (k gasMid) (.bin .mulmod (pair (b 4) (b 3)) (b 2))
  | .lt => bin .lt
  | .gt => bin .gt
  | .slt => bin .slt
  | .sgt => bin .sgt
  | .eq => bin .eq
  | .iszero => alu 1 (k gasVeryLow) (.un .iszero (b 2))
  | .andOp => bin .andOp
  | .orOp => bin .orOp
  | .xorOp => bin .xorOp
  | .notOp => alu 1 (k gasVeryLow) (.un .notOp (b 2))
  | .byteOp => bin .byteOp
  | .shl => bin .shl
  | .shr => bin .shr
  | .sar => bin .sar
  | .mulfield => bin .mulfield (k gasEip8288Mulfield)
  | .calldatasize => .letLoad .need .calldataSize (k 0) (produce (b 3))
  | .pc => produce .pc
  | .gas => produce (.bin .minus (b 0) (b 1))
  | .msize => .letLoad .need .active (k 0) (produce (b 3))
  | .push width value => room (pay (k (if width == 0 then gasBase else gasVeryLow))
      (finish 0 [push (.const (word value))] (.jump (.bin .plus (.bin .plus .pc (k 1)) (k width)))))
  | .dup d => if d == 0 then bad else room (.letLoad .neg .existsAt (k (d - 1))
      (.gammaMux (.cmp .eq (b 0) (k 1))
        (.letLoad .need .stack (k (d - 1)) (pay (k gasVeryLow) (finish 0 [push (b 2)]))) bad))
  | .swap d => .letLoad .neg .existsAt (k d) (.gammaMux (.cmp .eq (b 0) (k 1))
      (if d == 0 then bad else pay (k gasVeryLow) (finish 0 [(.swap, k d, k 0)])) bad)
  | .pop => operands 1 (pay (k gasBase) (finish 0 [pop 1]))
  | .jumpdest => pay (k gasJumpdest) (finish 0 [])
  | .jump => operands 1 (validJump (b 0) 1)
  | .jumpi => operands 2 (.gammaMux (.cmp .eq (b 0) (k 0))
      (pay (k gasHigh) (finish 0 [pop 2])) (validJump (b 1) 2))
  | .calldataload => operands 1 (pay (k gasVeryLow)
      (.letLoad .pos .calldata (b 2) (finish 1 [pop 1, push (b 0)])))
  | .sload => operands 1 (.letLoad .need .warm (b 0) (pay (.un .loadCost (b 0))
      (.letLoad .pos .storage (b 3) (finish 1 [pop 1, push (b 0), (.warm, b 4, k 0)]))))
  | .tload => operands 1 (pay (k gasWarmStorageRead)
      (.letLoad .pos .transient (b 2) (finish 1 [pop 1, push (b 0)])))
  | .sstore => writeSlot true
  | .tstore => writeSlot false
  | .mload => operands 1 (.letLoad .need .active (k 0)
      (pay (.bin .plus (k gasVeryLow) (expansion (b 0) (b 1) (k 32)))
        (.letLoad .pos .memWord (b 3) (finish 1 [pop 1, push (b 0), (.expand, b 4, k 32)]))))
  | .mstore => operands 2 (.letLoad .need .active (k 0)
      (pay (.bin .plus (k gasVeryLow) (expansion (b 0) (b 2) (k 32)))
        (finish 0 [pop 2, (.word, b 4, b 3)])))
  | .mstore8 => operands 2 (.letLoad .need .active (k 0)
      (pay (.bin .plus (k gasVeryLow) (expansion (b 0) (b 2) (k 1)))
        (finish 0 [pop 2, (.byte, b 4, b 3)])))
  | .keccak256 => operands 2 (.letLoad .need .active (k 0)
      (pay (.bin .plus (.un .hashCost (b 1)) (expansion (b 0) (b 2) (b 1)))
        (.letLoad .pos .digest (pair (b 4) (b 3))
          (finish 1 [pop 2, push (b 0), (.expand, b 5, b 4)]))))
  | .calldatacopy => copy false
  | .mcopy => copy true
  | .ret => Regions.exit false
  | .revert => Regions.exit true


private theorem flag_true (x : Bool) : (x.toNat == 1) = x := by cases x <;> rfl

private theorem word_zero (x : EvmWord) : (x.toNat == 0) = (x == 0#256) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_zero]

private theorem roundtrip (w : EvmWord) : BitVec.ofNat 256 w.toNat = w := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/- Normalize the finite instruction cases independently of the decoder. Stack
and control guards are split before evaluating the simultaneous store list. -/
open Regions in
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
private theorem jauneCancun_table_sound_step (s : CancunState) (op : CancunOp)
    (hFetch : decodeCancunAt s.world.code s.pc = op) :
    (jauneCancunStep s).mapState jauneCancunEnc =
      (evalStepRegion (jauneCancunTableSem op) (jauneCancunEnc s)).1 := by
  unfold jauneCancunStep
  rw [hFetch]
  cases op
  all_goals
    simp only [jauneCancunTableSem, bin, alu, operands, room, produce, validJump, writeSlot,
      copy, Regions.exit, expansion, pay, finish, advance, pop, push, bad, pair, k, b,
      Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append,
      evalStepRegion, evalStepRegionAux, evalPred, evalCommitStores, evalTerm,
      jauneCancunEnc, jauneCancunSig, load, store, unary, binary, pred, word, bv, num,
      flag, flag_true, List.map, updateRegs, listGetD, id_eq, Nat.zero_add, Nat.add_zero,
      Nat.zero_le, decide_true, roundtrip, word_zero, cancunApplyOp, moveGas, moveSize,
      memoryExpansionCost, EvmMem.loadWord, EvmMem.readSlice, IsaStepOutcome.mapState]
  all_goals
    repeat' first
      | rfl
      | split
      | simp_all only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, List.getElem?_nil, Option.isSome_some, Option.isSome_none,
          Option.getD_some, Option.getD_none, List.drop_succ_cons, List.drop_zero,
          flag_true, word_zero, roundtrip, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
          Nat.zero_le, IsaStepOutcome.mapState, evalStepRegionAux, evalCommitStores, evalTerm,
          evalPred, jauneCancunEnc, jauneCancunSig, load, store, unary, binary, pred, word, bv,
          num, flag, listGetD, id_eq, List.map, updateRegs, Nat.zero_add, Nat.add_zero]
      | (unfold stackSwapAt; split)
      | contradiction

@[expose] def jauneCancunTable : Table jauneCancunMachine jauneCancunSig where
  enc   := jauneCancunEnc
  sem   := jauneCancunTableSem
  sound := fun s op h => jauneCancun_table_sound_step s op (Option.some.inj h)

theorem jauneCancunTable_alu_cost :
    (stepRegionMetrics (jauneCancunTable.sem .mulmod)).loadOps = 5 ∧
    (stepRegionMetrics (jauneCancunTable.sem .mulmod)).storeOps = 3 ∧
    (stepRegionMetrics (jauneCancunTable.sem .mulmod)).committedCells = 1 := by
  decide


private theorem cancunApplyOp_stack_bound (op : CancunOp) (w : CancunWorld) (pc g : Nat)
    {w' : CancunWorld} {spans : List (Nat × Nat)} {cost nextPc : Nat}
    (hBound : w.stack.length ≤ maxStackDepth)
    (h : cancunApplyOp op w pc g = some (w', spans, cost, nextPc)) :
    w'.stack.length ≤ maxStackDepth := by
  cases op <;> unfold cancunApplyOp at h <;> dsimp only at h
  all_goals
    repeat' first | split at h | contradiction
  all_goals
    (injection h with hEq; cases hEq;
      first
      | exact hBound
      | (simp_all only [List.length_cons, decide_eq_true_eq]; omega)
      | (rename_i hSw; rw [stackSwapAt_length hSw]; exact hBound))

/-- **Bounded 1024-Deep Stack Invariant (`jauneCancun_stack_bound_invariant`):**
Every non-faulting `.next` step of `jauneCancunMachine` preserves `s.world.stack.length ≤ 1024`. -/
theorem jauneCancun_stack_bound_invariant (s s' : CancunState)
    (hBound : s.world.stack.length ≤ maxStackDepth)
    (hStep : jauneCancunMachine.step s = .next s') :
    s'.world.stack.length ≤ maxStackDepth := by
  change jauneCancunStep s = .next s' at hStep
  unfold jauneCancunStep at hStep
  cases hOp : decodeCancunAt s.world.code s.pc with
  | invalid => rw [hOp] at hStep; cases hStep
  | stop | ret | revert =>
    rw [hOp] at hStep; dsimp only at hStep
    cases hApp : cancunApplyOp _ s.world s.pc s.gasRem <;> rw [hApp] at hStep
    · cases hStep
    · dsimp only at hStep; split at hStep <;> cases hStep
  | add | mul | sub | div | sdiv | mod | smod | addmod | mulmod | exp | signextend | mcopy
  | lt | gt | slt | sgt | eq | iszero | andOp | orOp | xorOp | notOp | byteOp
  | shl | shr | sar | mulfield | keccak256 | calldataload | calldatasize | calldatacopy
  | pop | mload | mstore | mstore8 | sload | sstore | jump | jumpi
  | pc | msize | gas | jumpdest | tload | tstore | push _ _ | dup _ | swap _ =>
    rw [hOp] at hStep; dsimp only at hStep
    cases hApp : cancunApplyOp _ s.world s.pc s.gasRem with
    | none => rw [hApp] at hStep; cases hStep
    | some tup =>
      rw [hApp] at hStep
      rcases tup with ⟨w', spans, cost, nextPc⟩
      dsimp only at hStep
      split at hStep
      · injection hStep with hEq; subst hEq
        exact cancunApplyOp_stack_bound _ s.world s.pc s.gasRem hBound hApp
      · cases hStep

/-! ### 4.1 `Aurora.Core.Syntax.Term` Lowering for Cancun Step Transitions -/

/-- Canonical register IDs for lowering Cancun EVM PC & gas state into `Aurora.Core.Syntax.MachineState`. -/
@[expose] def evmCoreGasRegId : Nat := 0

/-- Lower a single `jauneCancunMachine` step's `(pc, gasRem)` transition into a closed typed
`Aurora.Core.Syntax.Term stdAlgSig [] [] 0 0 .unit .pub` using `.parCommit`. -/
@[expose] def cancunStepToCoreTerm (nextPc cost : BitVec 64) :
    Term stdAlgSig [] [] 0 0 .unit .pub :=
  .readReg evmCoreGasRegId .pub
    (.parCommit
      [(evmCoreGasRegId, .bin .sub (.var (.here : Member (.bv64, .pub) [(.bv64, .pub)])) (.const64 cost))]
      nextPc
      (.ret (.unitLit)))

/-- State correspondence relating `CancunState` `(pc, gasRem)` to `Aurora.Core.Syntax.MachineState`. -/
@[expose] def CancunCoreStateRel (s : CancunState) (st : Aurora.Core.Syntax.MachineState) : Prop :=
  st.pc = BitVec.ofNat 64 s.pc ∧
  st.regs evmCoreGasRegId = BitVec.ofNat 64 s.gasRem

/-- Closed, zero-premise witness for `CancunCoreStateRel`. -/
theorem cancunCoreStateRel_witness :
    CancunCoreStateRel
      { world :=
          { stack := [], mem := EvmMem.empty, storage := fun _ => 0#256,
            origStorage := fun _ => 0#256, warmSlots := fun _ => false,
            tstorage := fun _ => 0#256, calldata := [], code := [],
            returnData := [], reverted := false, isStatic := false }
        gasRem := 1000, pc := 0 }
      { regs := fun _ => BitVec.ofNat 64 1000
        mem := fun _ _ => 0#64
        pc := 0#64
        caps := []
        meter := 1000 } :=
  ⟨rfl, rfl⟩

/-- **Verified `Aurora.Core.Syntax.Term` Lowering Soundness (`cancunStepToCoreTerm_sound`):**
For any `.next` transition of `jauneCancunMachine` (`op = decodeCancunAt s.world.code s.pc`),
evaluating `cancunStepToCoreTerm (BitVec.ofNat 64 s'.pc) (BitVec.ofNat 64 (cancunOpGasOnly op s.world))`
under `Aurora.Core.Syntax.evalSem` preserves `CancunCoreStateRel` with exact 64-bit gas deduction. -/
theorem cancunStepToCoreTerm_sound (s s' : CancunState) (st : Aurora.Core.Syntax.MachineState)
    (hRel : CancunCoreStateRel s st)
    (hStep : jauneCancunMachine.step s = .next s')
    (hGasLt : s.gasRem < 2 ^ 64) :
    let op := decodeCancunAt s.world.code s.pc
    let term := cancunStepToCoreTerm (BitVec.ofNat 64 s'.pc) (BitVec.ofNat 64 (cancunOpGasOnly op s.world))
    match evalSem term .nil st with
    | .ok () st' => CancunCoreStateRel s' st'
    | .trapped _ _ => False := by
  change jauneCancunStep s = .next s' at hStep
  have hCostLe : cancunOpGasOnly (decodeCancunAt s.world.code s.pc) s.world ≤ s.gasRem ∧
      s'.gasRem = s.gasRem - cancunOpGasOnly (decodeCancunAt s.world.code s.pc) s.world := by
    unfold jauneCancunStep at hStep
    cases hOp : decodeCancunAt s.world.code s.pc with
    | invalid => rw [hOp] at hStep; cases hStep
    | stop | ret | revert =>
      rw [hOp] at hStep; dsimp only at hStep
      cases hApp : cancunApplyOp _ _ _ _ <;> rw [hApp] at hStep
      · cases hStep
      · dsimp only at hStep; split at hStep <;> cases hStep
    | add | mul | sub | div | sdiv | mod | smod | addmod | mulmod | exp | signextend | mcopy
    | lt | gt | slt | sgt | eq | iszero | andOp | orOp | xorOp | notOp | byteOp
    | shl | shr | sar | mulfield | keccak256 | calldataload | calldatasize | calldatacopy
    | pop | mload | mstore | mstore8 | sload | sstore | jump | jumpi
    | pc | msize | gas | jumpdest | tload | tstore | push _ _ | dup _ | swap _ =>
      rw [hOp] at hStep; dsimp only at hStep
      cases hApp : cancunApplyOp _ s.world s.pc s.gasRem with
      | none => rw [hApp] at hStep; cases hStep
      | some tup =>
        rw [hApp] at hStep
        rcases tup with ⟨w', spans, cost, nextPc⟩
        dsimp only at hStep
        split at hStep
        · rename_i hLe
          have hC := cancunApplyOp_cost_eq _ s.world s.pc s.gasRem hApp
          injection hStep with hEq; subst hEq
          exact ⟨hC ▸ of_decide_eq_true hLe, by simp [hC]⟩
        · cases hStep
  dsimp only [cancunStepToCoreTerm, evalSem, evalExpr, evalBinOp, Env.lookup, applyRegWrites]
  simp only [evmCoreGasRegId, beq_self_eq_true, ↓reduceIte, hRel.2, CancunCoreStateRel]
  refine ⟨rfl, ?_⟩
  rw [hCostLe.2]
  apply BitVec.eq_of_toNat_eq
  have hcLe := hCostLe.1
  have hcLt : cancunOpGasOnly (decodeCancunAt s.world.code s.pc) s.world < 2 ^ 64 := by omega
  change (BitVec.ofNat 64 s.gasRem - BitVec.ofNat 64 (cancunOpGasOnly (decodeCancunAt s.world.code s.pc) s.world)).toNat =
    (BitVec.ofNat 64 (s.gasRem - cancunOpGasOnly (decodeCancunAt s.world.code s.pc) s.world)).toNat
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hGasLt, Nat.mod_eq_of_lt hcLt,
    Nat.mod_eq_of_lt (by omega : s.gasRem - cancunOpGasOnly (decodeCancunAt s.world.code s.pc) s.world < 2 ^ 64)]
  have hModSub : (2 ^ 64 - cancunOpGasOnly (decodeCancunAt s.world.code s.pc) s.world + s.gasRem) =
      (s.gasRem - cancunOpGasOnly (decodeCancunAt s.world.code s.pc) s.world) + 2 ^ 64 := by omega
  rw [hModSub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-! ## 5. Multi-Step Runner & Bytecode Decoding Lemmas -/

/-- Machine faults carry only a code. Settle them at the frame boundary using
the pre-fault state. Exit codes 2 and higher retain the fault code plus two. -/
@[expose] def settleFault (s : CancunState) (reason : Nat) : IsaStepOutcome CancunState Unit :=
  .halted { s with gasRem := 0, world := { s.world.rollback with returnData := [] } } (reason + 2)

/-- Run up to n instructions, settling exceptional exits, including out of gas. -/
@[expose] def runCancunFuel : Nat → CancunState → IsaStepOutcome CancunState Unit
  | 0, s => .next s
  | n + 1, s =>
    match jauneCancunStep s with
    | .next s' => runCancunFuel n s'
    | .fault reason => settleFault s reason
    | out => out

private theorem runCancunFuel_add (a b : Nat) (s s₁ : CancunState)
    (h1 : runCancunFuel a s = .next s₁) :
    runCancunFuel (a + b) s = runCancunFuel b s₁ := by
  induction a generalizing s with
  | zero =>
    simp only [runCancunFuel] at h1
    injection h1 with hEq; subst hEq
    simp only [Nat.zero_add]
  | succ a ih =>
    rw [Nat.succ_add]
    unfold runCancunFuel at h1 ⊢
    cases hStep : jauneCancunStep s with
    | next sNext =>
      rw [hStep] at h1
      exact ih sNext h1
    | envCall _ _ | halted _ _ | fault _ =>
      rw [hStep] at h1; cases h1

/-- A caller starts with distinct transaction and frame snapshots if necessary. -/
@[expose] def startFrame (code data : List UInt8) (gas : Nat)
    (storage transient : EvmWord → EvmWord) : CancunState where
  world :=
    { stack := [], mem := EvmMem.empty, storage := storage, origStorage := storage
      warmSlots := fun _ => false, tstorage := transient, calldata := data, code := code
      returnData := [], reverted := false, isStatic := false }
  gasRem := gas
  pc := 0

private def blankFrame (code : List UInt8) (gas : Nat) : CancunState :=
  startFrame code [] gas (fun _ => 0#256) (fun _ => 0#256)

theorem evm_sstore_then_revert_rolls_back_storage :
    let s := blankFrame [0x60, 0x01, 0x5f, 0x55, 0x5f, 0x5f, 0xfd] 30000
    (match runCancunFuel 3 s with
     | .next w => w.world.storage 0#256 = 1#256
     | _ => False) ∧
    (match runCancunFuel 6 s with
     | .halted w 1 => w.world.reverted = true ∧ w.world.storage 0#256 = 0#256 ∧
         w.world.storage = s.initialStorage ∧ w.gasRem = 7891
     | _ => False) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem evm_transient_revert_returns_buffer :
    let s := startFrame [0x5f, 0x5f, 0x5d, 0x60, 0x2a, 0x5f, 0x53, 0x60, 1, 0x5f, 0xfd]
      [] 1000 (fun _ => 9#256) (fun _ => 7#256)
    match runCancunFuel 9 s with
    | .halted w 1 => w.world.tstorage = s.initialTStorage ∧
        w.world.returnData = [0x2a] ∧ w.gasRem = 880
    | _ => False := by
  exact ⟨rfl, rfl, rfl⟩

theorem evm_fault_restores_frame (s : CancunState) (n reason : Nat)
    (h : jauneCancunStep s = .fault reason) :
    ∃ u, runCancunFuel (n + 1) s = .halted u (reason + 2) ∧
      u.world.storage = s.initialStorage ∧ u.world.tstorage = s.initialTStorage ∧
      u.world.returnData = [] ∧ u.gasRem = 0 := by
  rw [runCancunFuel, h]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

theorem evm_oog_after_writes :
    let s := blankFrame [0x60, 1, 0x5f, 0x55, 0x60, 2, 0x5f, 0x5d, 0x5f] 22210
    match runCancunFuel 7 s with
    | .halted w code => code = faultOutOfMeter + 2 ∧ w.gasRem = 0 ∧
        w.world.storage = s.initialStorage ∧ w.world.tstorage = s.initialTStorage
    | _ => False := by
  exact ⟨rfl, rfl, rfl, rfl⟩

private def checkWord (byte : UInt8) (a b expected : EvmWord) (gas : Nat) : Bool :=
  let s := blankFrame [byte] gas
  match jauneCancunStep { s with world := { s.world with stack := [a, b] } } with
  | .next u => u.world.stack == [expected] && u.gasRem == 0 && u.pc == 1
  | _ => false

theorem evm_exp_signextend_smod_tests :
    checkWord 0x0a 0 0 1 10 = true ∧
    checkWord 0x0a 2 255 (BitVec.ofNat 256 (2 ^ 255)) 60 = true ∧
    checkWord 0x0a 2 256 0 110 = true ∧
    expGas evmNegOne = 1610 ∧
    checkWord 0x0b 0 0x80 (-128) 5 = true ∧
    checkWord 0x0b 32 0x80 0x80 5 = true ∧
    checkWord 0x07 (-7) 3 (-1) 5 = true ∧
    checkWord 0x07 (-7) 0 0 5 = true := by
  decide

theorem evm_mcopy_overlap_and_gas :
    let s := blankFrame [0x5e] 6
    let m : EvmMem := ⟨UInt8.ofNat, 32⟩
    match jauneCancunStep { s with world := { s.world with stack := [1, 0, 4], mem := m } } with
    | .next u => sliceBytes u.world.mem.bytes 0 6 = [0, 0, 1, 2, 3, 5] ∧
        u.gasRem = 0 ∧ u.world.mem.activeSize = 32 ∧
        moveGas 0 0 64 33 = 21 ∧ moveGas 0 (2^256 - 1) 32 0 = 3
    | _ => False := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩


/-- Emit a 33-byte `PUSH32` instruction (`0x7f` followed by 32 big-endian bytes). -/
@[expose] def emitPush32 (w : EvmWord) : List UInt8 :=
  0x7f :: wordToBytes32BE w

private theorem wordToBytes32BE_length (w : EvmWord) : (wordToBytes32BE w).length = 32 := by
  simp [wordToBytes32BE]

private theorem emitPush32_length (w : EvmWord) : (emitPush32 w).length = 33 := by
  simp [emitPush32, wordToBytes32BE_length]

private theorem list_getD_append_mid (pre mid post : List UInt8) (i : Nat) (hi : i < mid.length) :
    (pre ++ mid ++ post).getD (pre.length + i) 0 = mid.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_right (Nat.le_add_right _ _)]
  rw [show pre.length + i - pre.length = i by omega]
  rw [List.getElem?_append_left hi]

private theorem decodeCancunAt_push32 (pre post : List UInt8) (w : EvmWord) :
    decodeCancunAt (pre ++ emitPush32 w ++ post) pre.length = .push 32 w := by
  have hLen : ¬ (pre ++ emitPush32 w ++ post).length ≤ pre.length := by
    simp only [List.length_append, emitPush32_length]; omega
  unfold decodeCancunAt
  rw [ite_eq_right hLen]
  have hOp : (pre ++ emitPush32 w ++ post).getD pre.length 0 = 0x7f := by
    have := list_getD_append_mid pre (emitPush32 w) post 0 (by simp [emitPush32_length])
    simpa [emitPush32] using this
  rw [hOp]
  have hBytes : readBytesBE (fun i => (pre ++ emitPush32 w ++ post).getD i 0) (pre.length + 1) 32 = w.toNat := by
    apply readBytesBE_nat_eq _ 32 (pre.length + 1) w.toNat w.isLt
    intro j hj
    have hAt : (pre ++ emitPush32 w ++ post).getD (pre.length + 1 + j) 0 = wordByteBE w j := by
      have hMid := list_getD_append_mid pre (emitPush32 w) post (1 + j)
        (by rw [emitPush32_length]; omega)
      rw [show pre.length + 1 + j = pre.length + (1 + j) by omega, hMid]
      simp only [emitPush32, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
        wordToBytes32BE, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]
    rw [hAt, wordByteBE, uint8_ofNat_toNat_mod]
    have hExp : (31 - j) * 8 = 8 * (32 - 1 - j) := by omega
    rw [hExp]
  dsimp only
  rw [hBytes]
  exact congrArg (.push 32) (BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt w.isLt]))

private theorem decodeCancunAt_byte (pre post : List UInt8) (b : UInt8) :
    decodeCancunAt (pre ++ b :: post) pre.length =
      decodeCancunAt (b :: post) 0 := by
  have hL1 : ¬ (pre ++ b :: post).length ≤ pre.length := by simp
  have hL2 : ¬ (b :: post).length ≤ 0 := by simp
  unfold decodeCancunAt
  rw [ite_eq_right hL1, ite_eq_right hL2]
  have hB : (pre ++ b :: post).getD pre.length 0 = b := by
    have := list_getD_append_mid pre [b] post 0 (by decide)
    simpa using this
  have hB0 : (b :: post).getD 0 0 = b := rfl
  rw [hB, hB0]
  have hRead : ∀ w, readBytesBE (fun i => (pre ++ b :: post).getD i 0) (pre.length + 1) w =
      readBytesBE (fun i => (b :: post).getD i 0) 1 w := by
    intro w
    apply readBytesBE_congr
    intro j _
    simp only [List.getD_eq_getElem?_getD]
    rw [show pre.length + 1 + j = pre.length + (1 + j) by omega]
    rw [List.getElem?_append_right (Nat.le_add_right _ _)]
    rw [show pre.length + (1 + j) - pre.length = 1 + j by omega]
  simp only [hRead]

/-! ## 6. Theorem 1: 8-Gas `MULMOD` `p251 = 2^251 - 9` Authenticated-Input GKR Sidecar -/

/-- 251-bit prime modulus $p_{251} = 2^{251} - 9 < 2^{256}$ fitting one Cancun EVM word for
8-gas `ADDMOD`/`MULMOD`. -/
@[expose] def p251 : Nat := 2 ^ 251 - 9

theorem p251_gt_one : 1 < p251 := by
  unfold p251
  have h : 16 ≤ 2 ^ 251 := Nat.pow_le_pow_right (by decide) (by decide : 4 ≤ 251)
  omega

theorem p251_lt_word : p251 < 2 ^ 256 := by
  unfold p251
  have h : 2 ^ 251 < 2 ^ 256 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega

/-- Prime residue ring $\mathbb{Z}/p_{251}\mathbb{Z}$ built on `Aurora.Core.Syntax.ModRing`. -/
abbrev Fp251 := Aurora.Core.Syntax.ModRing p251 p251_gt_one

/-- Lawful `CommRingModel Fp251` from `Aurora.Core.Syntax.ModRing.ringModel`. -/
@[expose] def fp251Ring : CommRingModel Fp251 :=
  Aurora.Core.Syntax.ModRing.ringModel p251 p251_gt_one

/-- Canonical `EvmWord` representation of `p251`. -/
@[expose] def p251Word : EvmWord := BitVec.ofNat 256 p251

private theorem p251Word_toNat : p251Word.toNat = p251 := by
  unfold p251Word
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt p251_lt_word]

private theorem p251Word_ne_zero : (p251Word == 0#256) = false := by
  apply beq_eq_false_iff_ne.mpr
  intro h
  have hNat := congrArg BitVec.toNat h
  rw [p251Word_toNat] at hNat
  have hGt := p251_gt_one
  change p251 = 0 at hNat
  omega

/-- Encode authenticated `Fp251` inputs as contiguous big-endian 32-byte calldata words. -/
@[expose] def encodeFp251Calldata : List Fp251 → List UInt8
  | [] => []
  | x :: xs => wordToBytes32BE (BitVec.ofNat 256 x.val) ++ encodeFp251Calldata xs

private theorem encodeFp251Calldata_length : (xs : List Fp251) →
    (encodeFp251Calldata xs).length = 32 * xs.length
  | [] => rfl
  | x :: xs => by
    simp only [encodeFp251Calldata, List.length_append, wordToBytes32BE_length,
      encodeFp251Calldata_length xs, List.length_cons]
    omega

private theorem readWordBE_encodeFp251Calldata :
    (xs : List Fp251) → (i : Nat) →
    readWordBE (fun k => (encodeFp251Calldata xs).getD k 0) (32 * i) =
      BitVec.ofNat 256 (vTapeGet fp251Ring xs i).val
  | [], i => by
    unfold readWordBE vTapeGet fp251Ring ModRing.ringModel ModRing.zero
    have hZ : readBytesBE (fun k => ([] : List UInt8).getD k 0) (32 * i) 32 = 0 := by
      apply readBytesBE_nat_eq _ 32 (32 * i) 0 (by decide)
      intro j _; simp
    rw [hZ]; rfl
  | x :: xs, 0 => by
    unfold readWordBE vTapeGet
    simp only [Nat.mul_zero, List.getElem?_cons_zero, encodeFp251Calldata]
    have hLt : x.val < 2 ^ 256 := Nat.lt_trans x.lt p251_lt_word
    have hBytes : readBytesBE (fun k => (wordToBytes32BE (BitVec.ofNat 256 x.val) ++ encodeFp251Calldata xs).getD k 0) 0 32 =
        x.val := by
      apply readBytesBE_nat_eq _ 32 0 x.val hLt
      intro j hj
      simp only [Nat.zero_add, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by rw [wordToBytes32BE_length]; exact hj)]
      simp only [wordToBytes32BE, List.getElem?_map, List.getElem?_range hj, Option.map_some,
        Option.getD_some, wordByteBE, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt,
        uint8_ofNat_toNat_mod]
      have hExp : (31 - j) * 8 = 8 * (32 - 1 - j) := by omega
      rw [hExp]
    rw [hBytes]
  | x :: xs, i + 1 => by
    unfold readWordBE vTapeGet
    simp only [List.getElem?_cons_succ, encodeFp251Calldata]
    have hShift : readBytesBE
        (fun k => (wordToBytes32BE (BitVec.ofNat 256 x.val) ++ encodeFp251Calldata xs).getD k 0)
        (32 * (i + 1)) 32 =
      readBytesBE (fun k => (encodeFp251Calldata xs).getD k 0) (32 * i) 32 := by
      apply readBytesBE_congr
      intro j _
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by rw [wordToBytes32BE_length]; omega)]
      rw [wordToBytes32BE_length, show 32 * (i + 1) + j - 32 = 32 * i + j by omega]
    rw [hShift]
    exact readWordBE_encodeFp251Calldata xs i

/-- Compile one `VOp Fp251` at wire index `dst` (stored at memory offset `32 * (dst + 1)`, with
slot `0` accumulating `OR` of `assertZero` failures) into real Cancun EVM bytecode using 8-gas
`ADDMOD` (`0x08`) and 8-gas `MULMOD` (`0x09`). -/
@[expose] def compileVOpP251Bytes (dst : Nat) (op : VOp Fp251) : List UInt8 :=
  let dstOff := BitVec.ofNat 256 (32 * (dst + 1))
  match op with
  | .loadConst c =>
    emitPush32 (BitVec.ofNat 256 c.val) ++ emitPush32 dstOff ++ [0x52]
  | .loadInput i =>
    emitPush32 (BitVec.ofNat 256 (32 * i)) ++ [0x35] ++ emitPush32 dstOff ++ [0x52]
  | .addWires i j =>
    emitPush32 p251Word ++
      emitPush32 (BitVec.ofNat 256 (32 * (j + 1))) ++ [0x51] ++
      emitPush32 (BitVec.ofNat 256 (32 * (i + 1))) ++ [0x51] ++
      [0x08] ++ emitPush32 dstOff ++ [0x52]
  | .subWires i j =>
    emitPush32 p251Word ++
      emitPush32 (BitVec.ofNat 256 (32 * (j + 1))) ++ [0x51] ++
      emitPush32 p251Word ++ [0x03] ++
      emitPush32 (BitVec.ofNat 256 (32 * (i + 1))) ++ [0x51] ++
      [0x08] ++ emitPush32 dstOff ++ [0x52]
  | .mulWires i j =>
    emitPush32 p251Word ++
      emitPush32 (BitVec.ofNat 256 (32 * (j + 1))) ++ [0x51] ++
      emitPush32 (BitVec.ofNat 256 (32 * (i + 1))) ++ [0x51] ++
      [0x09] ++ emitPush32 dstOff ++ [0x52]
  | .negWire i =>
    emitPush32 p251Word ++ [0x5f] ++
      emitPush32 (BitVec.ofNat 256 (32 * (i + 1))) ++ [0x51] ++
      emitPush32 p251Word ++ [0x03] ++
      [0x08] ++ emitPush32 dstOff ++ [0x52]
  | .scaleWire k i =>
    emitPush32 p251Word ++
      emitPush32 (BitVec.ofNat 256 (32 * (i + 1))) ++ [0x51] ++
      emitPush32 (BitVec.ofNat 256 k.val) ++
      [0x09] ++ emitPush32 dstOff ++ [0x52]
  | .assertZero i =>
    [0x5f, 0x51] ++ emitPush32 (BitVec.ofNat 256 (32 * (i + 1))) ++ [0x51, 0x17, 0x5f, 0x52]

/-- Exact EVM instruction step count for one `VOp Fp251`. -/
@[expose] def vopP251StepCount : VOp Fp251 → Nat
  | .loadConst _   => 3
  | .loadInput _   => 4
  | .addWires _ _  => 8
  | .subWires _ _  => 10
  | .mulWires _ _  => 8
  | .negWire _     => 9
  | .scaleWire _ _ => 7
  | .assertZero _  => 7

/-- Next wire slot after executing one `VOp`. -/
@[expose] def vopNextDst {α : Type} (dst : Nat) : VOp α → Nat
  | .assertZero _ => dst
  | _             => dst + 1

/-- Compile a `List (VOp Fp251)` body starting at wire slot `dst`. -/
@[expose] def compileVProgP251Body : Nat → List (VOp Fp251) → List UInt8
  | _, [] => []
  | dst, op :: rest => compileVOpP251Bytes dst op ++ compileVProgP251Body (vopNextDst dst op) rest

/-- Total EVM step count of a `List (VOp Fp251)`. -/
@[expose] def vprogP251StepCount : List (VOp Fp251) → Nat
  | [] => 0
  | op :: rest => vopP251StepCount op + vprogP251StepCount rest

/-- Complete Cancun EVM verifier bytecode for a `p251` GKR sidecar kernel. -/
@[expose] def compileVProgP251Bytes (prog : List (VOp Fp251)) : List UInt8 :=
  compileVProgP251Body 0 prog

/-- Maximum memory word slot (exclusive) touched by a `VOp Fp251`. -/
@[expose] def vopMaxMemSlot (dst : Nat) : VOp Fp251 → Nat
  | .loadConst _   => dst + 2
  | .loadInput _   => dst + 2
  | .addWires i j  => Nat.max (dst + 2) (Nat.max (i + 2) (j + 2))
  | .subWires i j  => Nat.max (dst + 2) (Nat.max (i + 2) (j + 2))
  | .mulWires i j  => Nat.max (dst + 2) (Nat.max (i + 2) (j + 2))
  | .negWire i     => Nat.max (dst + 2) (i + 2)
  | .scaleWire _ i => Nat.max (dst + 2) (i + 2)
  | .assertZero i  => Nat.max 1 (i + 2)

/-- Maximum memory word slot (exclusive) touched across a `VOp Fp251` program. -/
@[expose] def vprogMaxMemSlotAux : Nat → List (VOp Fp251) → Nat
  | dst, [] => dst + 1
  | dst, op :: rest => Nat.max (vopMaxMemSlot dst op) (vprogMaxMemSlotAux (vopNextDst dst op) rest)

/-- Maximum memory word slot touched by `prog`. -/
@[expose] def vprogMaxMemSlot (prog : List (VOp Fp251)) : Nat :=
  vprogMaxMemSlotAux 0 prog

/-- Sufficient Cancun gas budget for executing `compileVProgP251Bytes prog`:
exact quadratic memory ceiling plus `45` gas per `VOp`. -/
@[expose] def p251GasBudget (prog : List (VOp Fp251)) : Nat :=
  calcMemoryGasCost (32 * vprogMaxMemSlot prog) + 45 * prog.length

/-- Address-range validity ensuring every calldata and memory byte offset fits in `2^256`. -/
@[expose] def VProgP251AddrValid (prog : List (VOp Fp251)) : Prop :=
  32 * vprogMaxMemSlot prog < 2 ^ 256 ∧
  ∀ op ∈ prog, match op with
    | .loadInput i => 32 * i < 2 ^ 256
    | _ => True

/-- Closed, zero-premise witness for `VProgP251AddrValid`. -/
theorem vprogP251AddrValid_witness :
    VProgP251AddrValid [.loadInput 0, .loadInput 1, .mulWires 0 1, .assertZero 2] := by
  refine ⟨by decide, ?_⟩
  intro op hMem
  rcases hMem with rfl | hMem
  · decide
  · rcases hMem with rfl | hMem
    · decide
    · rcases hMem with rfl | hMem
      · trivial
      · rcases hMem with rfl | hMem
        · trivial
        · cases hMem

/-- Initial Cancun EVM state for executing the `p251` GKR sidecar on authenticated calldata `inputs`. -/
@[expose] def initP251CancunState (inputs : List Fp251) (prog : List (VOp Fp251))
    (gas : Nat) : CancunState where
  world :=
    { stack       := []
      mem         := EvmMem.empty
      storage     := fun _ => 0#256
      origStorage := fun _ => 0#256
      warmSlots   := fun _ => false
      tstorage    := fun _ => 0#256
      calldata    := encodeFp251Calldata inputs
      code        := compileVProgP251Bytes prog
      returnData  := []
      reverted    := false
      isStatic    := false }
  gasRem := gas
  pc     := 0

private def p251SidecarInv (inputs tape : List Fp251) (ok : Bool)
    (maxSlot : Nat) (s : CancunState) : Prop :=
  s.world.stack = [] ∧
  s.world.calldata = encodeFp251Calldata inputs ∧
  s.world.mem.activeSize ≤ 32 * maxSlot ∧
  (readWordBE s.world.mem.bytes 0 == 0#256) = ok ∧
  (∀ k, readWordBE s.world.mem.bytes (32 * (k + 1)) = BitVec.ofNat 256 (vTapeGet fp251Ring tape k).val)

private theorem vTapeGet_append_single (tape : List Fp251) (v : Fp251) (k : Nat) :
    vTapeGet fp251Ring (tape ++ [v]) k =
      if k = tape.length then v else vTapeGet fp251Ring tape k := by
  unfold vTapeGet
  by_cases hEq : k = tape.length
  · subst hEq; simp
  · simp only [hEq, ↓reduceIte]
    by_cases hLt : k < tape.length
    · rw [List.getElem?_append_left hLt]
    · have h1 : (tape ++ [v])[k]? = none :=
        List.getElem?_eq_none (by simp only [List.length_append, List.length_singleton]; omega)
      have h2 : tape[k]? = none := List.getElem?_eq_none (by omega)
      rw [h1, h2]

private theorem mem_store_tape_inv (bytes : Nat → UInt8) (tape : List Fp251) (v : Fp251)
    (hSlot0 : (readWordBE bytes 0 == 0#256) = ok)
    (hWires : ∀ k, readWordBE bytes (32 * (k + 1)) = BitVec.ofNat 256 (vTapeGet fp251Ring tape k).val) :
    (readWordBE (writeWordBE bytes (32 * (tape.length + 1)) (BitVec.ofNat 256 v.val)) 0 == 0#256) = ok ∧
    (∀ k, readWordBE (writeWordBE bytes (32 * (tape.length + 1)) (BitVec.ofNat 256 v.val)) (32 * (k + 1)) =
      BitVec.ofNat 256 (vTapeGet fp251Ring (tape ++ [v]) k).val) := by
  constructor
  · rw [readWordBE_writeWordBE_disjoint bytes (32 * (tape.length + 1)) 0 _ (Or.inl (by omega))]
    exact hSlot0
  · intro k
    rw [vTapeGet_append_single]
    by_cases hEq : k = tape.length
    · subst hEq
      simp only [↓reduceIte]
      exact readWordBE_writeWordBE_eq bytes (32 * (tape.length + 1)) _
    · simp only [hEq, ↓reduceIte]
      rw [readWordBE_writeWordBE_disjoint bytes (32 * (tape.length + 1)) (32 * (k + 1)) _ (by omega)]
      exact hWires k

private theorem memSizeAfter_le_bound (cur off maxSlot : Nat)
    (hCur : cur ≤ 32 * maxSlot) (hOff : off + 32 ≤ 32 * maxSlot) :
    memorySizeAfterAccess cur off 32 ≤ 32 * maxSlot := by
  unfold memorySizeAfterAccess
  simp only [show (32 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
  have h1 : ceilDiv cur 32 ≤ maxSlot := by
    have := ceilDiv_le_of_le (d := 32) hCur
    rwa [ceilDiv_32_mul] at this
  have h2 : ceilDiv (off + 32) 32 ≤ maxSlot := by
    have := ceilDiv_le_of_le (d := 32) hOff
    rwa [ceilDiv_32_mul] at this
  have hMax : Nat.max (ceilDiv cur 32) (ceilDiv (off + 32) 32) ≤ maxSlot := Nat.max_le.mpr ⟨h1, h2⟩
  omega

private theorem memExp_telescope (cur next bound : Nat)
    (hLe1 : cur ≤ next) (hLe2 : next ≤ bound) :
    calcMemoryGasCost next - calcMemoryGasCost cur + (calcMemoryGasCost bound - calcMemoryGasCost next) =
      calcMemoryGasCost bound - calcMemoryGasCost cur := by
  have h1 := calcMemoryGasCost_mono hLe1
  have h2 := calcMemoryGasCost_mono hLe2
  omega

private theorem evm_step_push32 (pre post : List UInt8) (w : EvmWord) (s : CancunState)
    (hCode : s.world.code = pre ++ emitPush32 w ++ post)
    (hPc : s.pc = pre.length)
    (hStk : s.world.stack.length < maxStackDepth)
    (hGas : gasVeryLow ≤ s.gasRem) :
    jauneCancunStep s = .next
      { world := { s.world with stack := w :: s.world.stack }
        gasRem := s.gasRem - gasVeryLow
        pc := pre.length + 33 } := by
  unfold jauneCancunStep
  rw [hCode, hPc, decodeCancunAt_push32]
  dsimp only [cancunApplyOp]
  simp only [decide_eq_true hStk, decide_eq_true hGas, show (32 == 0) = false by decide,
    Bool.false_eq_true, ↓reduceIte]

private theorem evm_step_simple (pre post : List UInt8) (b : UInt8) (s : CancunState)
    (hCode : s.world.code = pre ++ b :: post)
    (hPc : s.pc = pre.length) :
    decodeCancunAt s.world.code s.pc = decodeCancunAt (b :: post) 0 := by
  rw [hCode, hPc, decodeCancunAt_byte]

private theorem bitvec_or_eq_zero_iff (a b : EvmWord) :
    ((a ||| b) == 0#256) = ((a == 0#256) && (b == 0#256)) := by
  cases hA : (a == 0#256) <;> cases hB : (b == 0#256)
  · simp only [Bool.false_and]
    apply beq_eq_false_iff_ne.mpr
    intro hOr
    have hNe : a ≠ 0#256 := beq_eq_false_iff_ne.mp hA
    apply hNe
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hBit := congrArg (fun x : EvmWord => x.getLsbD i) hOr
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hBit
    exact hBit.1
  · simp only [Bool.false_and]
    have hB0 : b = 0#256 := eq_of_beq hB
    subst hB0
    simpa using hA
  · simp only [Bool.true_and]
    have hA0 : a = 0#256 := eq_of_beq hA
    subst hA0
    simpa using hB
  · have hA0 : a = 0#256 := eq_of_beq hA
    have hB0 : b = 0#256 := eq_of_beq hB
    subst hA0; subst hB0
    rfl

private theorem p251_sub_word_toNat (v : Nat) (hv : v < p251) :
    (p251Word - BitVec.ofNat 256 v).toNat = p251 - v := by
  have hvLt : v < 2 ^ 256 := Nat.lt_trans hv p251_lt_word
  rw [BitVec.toNat_sub, p251Word_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvLt]
  have hEq : 2 ^ 256 - v + p251 = (p251 - v) + 2 ^ 256 := by omega
  rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem exec_single_vop_p251 (inputs tape : List Fp251) (ok : Bool)
    (op : VOp Fp251) (pre post : List UInt8) (maxSlot : Nat) (s : CancunState)
    (hInv : p251SidecarInv inputs tape ok maxSlot s)
    (hCode : s.world.code = pre ++ compileVOpP251Bytes tape.length op ++ post)
    (hPc : s.pc = pre.length)
    (hSlotBound : vopMaxMemSlot tape.length op ≤ maxSlot)
    (hMaxLt : 32 * maxSlot < 2 ^ 256)
    (hInAddr : match op with | .loadInput i => 32 * i < 2 ^ 256 | _ => True)
    (hGas : calcMemoryGasCost (32 * maxSlot) - calcMemoryGasCost s.world.mem.activeSize + 45 ≤ s.gasRem) :
    let (tape', ok') := evalVOp fp251Ring inputs (tape, ok) op
    ∃ s',
      runCancunFuel (vopP251StepCount op) s = .next s' ∧
      s'.pc = pre.length + (compileVOpP251Bytes tape.length op).length ∧
      s'.world.code = s.world.code ∧
      p251SidecarInv inputs tape' ok' maxSlot s' ∧
      calcMemoryGasCost (32 * maxSlot) - calcMemoryGasCost s'.world.mem.activeSize ≤ s'.gasRem ∧
      s.gasRem - s'.gasRem ≤
        calcMemoryGasCost s'.world.mem.activeSize - calcMemoryGasCost s.world.mem.activeSize + 45 := by
  rcases hInv with ⟨hStk, hCd, hMemLe, hSlot0, hWires⟩
  have hDstSlot : tape.length + 2 ≤ maxSlot ∨ op.ctorIdx = (VOp.assertZero 0).ctorIdx := by
    cases op <;> simp [vopMaxMemSlot] at hSlotBound ⊢ <;> omega
  cases op with
  | loadConst c =>
    have hDstLe : 32 * (tape.length + 1) + 32 ≤ 32 * maxSlot := by
      simp [vopMaxMemSlot] at hSlotBound; omega
    have hDstLt : 32 * (tape.length + 1) < 2 ^ 256 := by omega
    have hExp1 : memoryExpansionCost s.world.mem.activeSize (32 * (tape.length + 1)) 32 ≤
        calcMemoryGasCost (32 * maxSlot) - calcMemoryGasCost s.world.mem.activeSize := by
      unfold memoryExpansionCost
      have hM := memSizeAfter_le_bound s.world.mem.activeSize (32 * (tape.length + 1)) maxSlot hMemLe hDstLe
      have hC := calcMemoryGasCost_mono hM
      omega
    have hStep1 : jauneCancunStep s = .next
        { world := { s.world with stack := [BitVec.ofNat 256 c.val] }
          gasRem := s.gasRem - 3
          pc := pre.length + 33 } := by
      apply evm_step_push32 pre (emitPush32 (BitVec.ofNat 256 (32 * (tape.length + 1))) ++ [0x52] ++ post)
        _ s (by simpa [compileVOpP251Bytes, List.append_assoc] using hCode) hPc
        (by rw [hStk]; decide) (by omega)
    let s1 : CancunState :=
      { world := { s.world with stack := [BitVec.ofNat 256 c.val] }
        gasRem := s.gasRem - 3, pc := pre.length + 33 }
    have hStep2 : jauneCancunStep s1 = .next
        { world := { s.world with stack := [BitVec.ofNat 256 (32 * (tape.length + 1)), BitVec.ofNat 256 c.val] }
          gasRem := s.gasRem - 6
          pc := pre.length + 66 } := by
      have hC2 : s1.world.code = (pre ++ emitPush32 (BitVec.ofNat 256 c.val)) ++
          emitPush32 (BitVec.ofNat 256 (32 * (tape.length + 1))) ++ ([0x52] ++ post) := by
        simpa [s1, compileVOpP251Bytes, List.append_assoc] using hCode
      have hP2 : s1.pc = (pre ++ emitPush32 (BitVec.ofNat 256 c.val)).length := by
        simp [s1, emitPush32_length]
      have hRaw := evm_step_push32 (pre ++ emitPush32 (BitVec.ofNat 256 c.val)) ([0x52] ++ post)
        (BitVec.ofNat 256 (32 * (tape.length + 1))) s1 hC2 hP2 (by decide) (by omega)
      simpa [s1, emitPush32_length, gasVeryLow, Nat.sub_sub, Nat.add_assoc] using hRaw
    let s2 : CancunState :=
      { world := { s.world with stack := [BitVec.ofNat 256 (32 * (tape.length + 1)), BitVec.ofNat 256 c.val] }
        gasRem := s.gasRem - 6, pc := pre.length + 66 }
    let mem' := s.world.mem.storeWord (32 * (tape.length + 1)) (BitVec.ofNat 256 c.val)
    let cost3 := 3 + memoryExpansionCost s.world.mem.activeSize (32 * (tape.length + 1)) 32
    have hOffToNat : (BitVec.ofNat 256 (32 * (tape.length + 1))).toNat = 32 * (tape.length + 1) := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hDstLt]
    have hStep3 : jauneCancunStep s2 = .next
        { world := { s.world with stack := [], mem := mem' }
          gasRem := s2.gasRem - cost3
          pc := pre.length + 67 } := by
      have hC3 : s2.world.code =
          (pre ++ emitPush32 (BitVec.ofNat 256 c.val) ++ emitPush32 (BitVec.ofNat 256 (32 * (tape.length + 1)))) ++
          0x52 :: post := by
        simpa [s2, compileVOpP251Bytes, List.append_assoc] using hCode
      have hP3 : s2.pc =
          (pre ++ emitPush32 (BitVec.ofNat 256 c.val) ++ emitPush32 (BitVec.ofNat 256 (32 * (tape.length + 1)))).length := by
        simp [s2, emitPush32_length]; omega
      unfold jauneCancunStep
      rw [evm_step_simple _ post 0x52 s2 hC3 hP3]
      dsimp only [decodeCancunAt, List.getD, cancunApplyOp, s2, gasVeryLow]
      rw [hOffToNat]
      have hG3 : cost3 ≤ s.gasRem - 6 := by omega
      simp only [decide_eq_true hG3, ↓reduceIte, mem', cost3, Nat.add_assoc]
    refine ⟨{ world := { s.world with stack := [], mem := mem' }
              gasRem := s2.gasRem - cost3, pc := pre.length + 67 }, ?_, ?_, rfl, ?_, ?_, ?_⟩
    · simp only [vopP251StepCount, runCancunFuel, hStep1, hStep2, hStep3]
    · simp [compileVOpP251Bytes, emitPush32_length]
    · have hInvW := mem_store_tape_inv s.world.mem.bytes tape c hSlot0 hWires
      exact ⟨rfl, hCd,
        memSizeAfter_le_bound s.world.mem.activeSize (32 * (tape.length + 1)) maxSlot hMemLe hDstLe,
        hInvW.1, hInvW.2⟩
    · have hTele := memExp_telescope s.world.mem.activeSize mem'.activeSize (32 * maxSlot)
        (memorySizeAfterAccess_ge _ _ _)
        (memSizeAfter_le_bound s.world.mem.activeSize (32 * (tape.length + 1)) maxSlot hMemLe hDstLe)
      dsimp only [s2, cost3, memoryExpansionCost] at hTele ⊢
      omega
    · dsimp only [s2, cost3, memoryExpansionCost]
      omega
  | loadInput i =>
    have hDstLe : 32 * (tape.length + 1) + 32 ≤ 32 * maxSlot := by
      simp [vopMaxMemSlot] at hSlotBound; omega
    have hDstLt : 32 * (tape.length + 1) < 2 ^ 256 := by omega
    have hInLt : 32 * i < 2 ^ 256 := hInAddr
    have hInToNat : (BitVec.ofNat 256 (32 * i)).toNat = 32 * i := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hInLt]
    have hDstToNat : (BitVec.ofNat 256 (32 * (tape.length + 1))).toNat = 32 * (tape.length + 1) := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hDstLt]
    have hExp1 : memoryExpansionCost s.world.mem.activeSize (32 * (tape.length + 1)) 32 ≤
        calcMemoryGasCost (32 * maxSlot) - calcMemoryGasCost s.world.mem.activeSize := by
      unfold memoryExpansionCost
      have hM := memSizeAfter_le_bound s.world.mem.activeSize (32 * (tape.length + 1)) maxSlot hMemLe hDstLe
      have hC := calcMemoryGasCost_mono hM
      omega
    let vIn := vTapeGet fp251Ring inputs i
    let inW := BitVec.ofNat 256 vIn.val
    let s1 : CancunState :=
      { world := { s.world with stack := [BitVec.ofNat 256 (32 * i)] }
        gasRem := s.gasRem - 3, pc := pre.length + 33 }
    let s2 : CancunState :=
      { world := { s.world with stack := [inW] }
        gasRem := s.gasRem - 6, pc := pre.length + 34 }
    let s3 : CancunState :=
      { world := { s.world with stack := [BitVec.ofNat 256 (32 * (tape.length + 1)), inW] }
        gasRem := s.gasRem - 9, pc := pre.length + 67 }
    let mem' := s.world.mem.storeWord (32 * (tape.length + 1)) inW
    let cost4 := 3 + memoryExpansionCost s.world.mem.activeSize (32 * (tape.length + 1)) 32
    have hStep1 : jauneCancunStep s = .next s1 := by
      apply evm_step_push32 pre ([0x35] ++ emitPush32 (BitVec.ofNat 256 (32 * (tape.length + 1))) ++ [0x52] ++ post)
        _ s (by simpa [compileVOpP251Bytes, List.append_assoc] using hCode) hPc
        (by rw [hStk]; decide) (by omega)
    have hStep2 : jauneCancunStep s1 = .next s2 := by
      have hC2 : s1.world.code = (pre ++ emitPush32 (BitVec.ofNat 256 (32 * i))) ++
          0x35 :: (emitPush32 (BitVec.ofNat 256 (32 * (tape.length + 1))) ++ [0x52] ++ post) := by
        simpa [s1, compileVOpP251Bytes, List.append_assoc] using hCode
      have hP2 : s1.pc = (pre ++ emitPush32 (BitVec.ofNat 256 (32 * i))).length := by
        simp [s1, emitPush32_length]
      unfold jauneCancunStep
      rw [evm_step_simple _ _ 0x35 s1 hC2 hP2]
      dsimp only [decodeCancunAt, List.getD, cancunApplyOp, s1, gasVeryLow]
      rw [hInToNat, hCd, readWordBE_encodeFp251Calldata]
      have hG2 : 3 ≤ s.gasRem - 3 := by omega
      simp only [decide_eq_true hG2, ↓reduceIte, s2, inW, vIn, Nat.sub_sub]
    have hStep3 : jauneCancunStep s2 = .next s3 := by
      have hC3 : s2.world.code = (pre ++ emitPush32 (BitVec.ofNat 256 (32 * i)) ++ [0x35]) ++
          emitPush32 (BitVec.ofNat 256 (32 * (tape.length + 1))) ++ ([0x52] ++ post) := by
        simpa [s2, compileVOpP251Bytes, List.append_assoc] using hCode
      have hP3 : s2.pc = (pre ++ emitPush32 (BitVec.ofNat 256 (32 * i)) ++ [0x35]).length := by
        simp [s2, emitPush32_length]
      have hRaw := evm_step_push32 (pre ++ emitPush32 (BitVec.ofNat 256 (32 * i)) ++ [0x35])
        ([0x52] ++ post) _ s2 hC3 hP3 (by decide) (by omega)
      simpa [s2, s3, emitPush32_length, gasVeryLow, Nat.sub_sub, Nat.add_assoc] using hRaw
    have hStep4 : jauneCancunStep s3 = .next
        { world := { s.world with stack := [], mem := mem' }
          gasRem := s3.gasRem - cost4, pc := pre.length + 68 } := by
      have hC4 : s3.world.code =
          (pre ++ emitPush32 (BitVec.ofNat 256 (32 * i)) ++ [0x35] ++
            emitPush32 (BitVec.ofNat 256 (32 * (tape.length + 1)))) ++ 0x52 :: post := by
        simpa [s3, compileVOpP251Bytes, List.append_assoc] using hCode
      have hP4 : s3.pc =
          (pre ++ emitPush32 (BitVec.ofNat 256 (32 * i)) ++ [0x35] ++
            emitPush32 (BitVec.ofNat 256 (32 * (tape.length + 1)))).length := by
        simp [s3, emitPush32_length]; omega
      unfold jauneCancunStep
      rw [evm_step_simple _ post 0x52 s3 hC4 hP4]
      dsimp only [decodeCancunAt, List.getD, cancunApplyOp, s3, gasVeryLow]
      rw [hDstToNat]
      have hG4 : cost4 ≤ s.gasRem - 9 := by omega
      simp only [decide_eq_true hG4, ↓reduceIte, mem', cost4]
    refine ⟨{ world := { s.world with stack := [], mem := mem' }
              gasRem := s3.gasRem - cost4, pc := pre.length + 68 }, ?_, ?_, rfl, ?_, ?_, ?_⟩
    · simp only [vopP251StepCount, runCancunFuel, hStep1, hStep2, hStep3, hStep4]
    · simp [compileVOpP251Bytes, emitPush32_length]
    · have hInvW := mem_store_tape_inv s.world.mem.bytes tape vIn hSlot0 hWires
      exact ⟨rfl, hCd,
        memSizeAfter_le_bound s.world.mem.activeSize (32 * (tape.length + 1)) maxSlot hMemLe hDstLe,
        hInvW.1, hInvW.2⟩
    · have hTele := memExp_telescope s.world.mem.activeSize mem'.activeSize (32 * maxSlot)
        (memorySizeAfterAccess_ge _ _ _)
        (memSizeAfter_le_bound s.world.mem.activeSize (32 * (tape.length + 1)) maxSlot hMemLe hDstLe)
      dsimp only [s3, cost4, memoryExpansionCost] at hTele ⊢
      omega
    · dsimp only [s3, cost4, memoryExpansionCost]
      omega
  | addWires i j =>
    simp only [vopMaxMemSlot, Nat.max_le] at hSlotBound
    obtain ⟨hDstS, hiS, hjS⟩ := hSlotBound
    have hDstLe : 32 * (tape.length + 1) + 32 ≤ 32 * maxSlot := by omega
    have hiLe : 32 * (i + 1) + 32 ≤ 32 * maxSlot := by omega
    have hjLe : 32 * (j + 1) + 32 ≤ 32 * maxSlot := by omega
    have hDstToNat : (BitVec.ofNat 256 (32 * (tape.length + 1))).toNat = 32 * (tape.length + 1) := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 32 * (tape.length + 1) < 2 ^ 256)]
    have hiToNat : (BitVec.ofNat 256 (32 * (i + 1))).toNat = 32 * (i + 1) := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 32 * (i + 1) < 2 ^ 256)]
    have hjToNat : (BitVec.ofNat 256 (32 * (j + 1))).toNat = 32 * (j + 1) := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 32 * (j + 1) < 2 ^ 256)]
    let vi := vTapeGet fp251Ring tape i
    let vj := vTapeGet fp251Ring tape j
    let vRes := fp251Ring.add vi vj
    let wi := BitVec.ofNat 256 vi.val
    let wj := BitVec.ofNat 256 vj.val
    let wRes := BitVec.ofNat 256 vRes.val
    have hAddMod : evmAddmod wi wj p251Word = wRes := by
      unfold evmAddmod
      rw [p251Word_ne_zero, p251Word_toNat]
      simp only [Bool.false_eq_true, ↓reduceIte, wi, wj, wRes, vRes, fp251Ring, ModRing.ringModel,
        ModRing.add, ModRing.ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_trans vi.lt p251_lt_word),
        Nat.mod_eq_of_lt (Nat.lt_trans vj.lt p251_lt_word)]
    let mem1 := (s.world.mem.loadWord (32 * (j + 1))).2
    let mem2 := (mem1.loadWord (32 * (i + 1))).2
    let mem3 := mem2.storeWord (32 * (tape.length + 1)) wRes
    have hSz1Ge : s.world.mem.activeSize ≤ mem1.activeSize := memorySizeAfterAccess_ge _ _ _
    have hSz1Le : mem1.activeSize ≤ 32 * maxSlot := memSizeAfter_le_bound _ _ _ hMemLe hjLe
    have hSz2Ge : mem1.activeSize ≤ mem2.activeSize := memorySizeAfterAccess_ge _ _ _
    have hSz2Le : mem2.activeSize ≤ 32 * maxSlot := memSizeAfter_le_bound _ _ _ hSz1Le hiLe
    have hSz3Ge : mem2.activeSize ≤ mem3.activeSize := memorySizeAfterAccess_ge _ _ _
    have hSz3Le : mem3.activeSize ≤ 32 * maxSlot := memSizeAfter_le_bound _ _ _ hSz2Le hDstLe
    have hC01 := calcMemoryGasCost_mono hSz1Ge
    have hC12 := calcMemoryGasCost_mono hSz2Ge
    have hC23 := calcMemoryGasCost_mono hSz3Ge
    have hC3M := calcMemoryGasCost_mono hSz3Le
    let e1 := memoryExpansionCost s.world.mem.activeSize (32 * (j + 1)) 32
    let e2 := memoryExpansionCost mem1.activeSize (32 * (i + 1)) 32
    let e3 := memoryExpansionCost mem2.activeSize (32 * (tape.length + 1)) 32
    have hExpSum : e1 + e2 + e3 = calcMemoryGasCost mem3.activeSize - calcMemoryGasCost s.world.mem.activeSize := by
      dsimp only [e1, e2, e3, memoryExpansionCost, mem1, mem2, mem3, EvmMem.loadWord, EvmMem.storeWord]
      omega
    let g1 := s.gasRem - 3
    let g2 := g1 - 3
    let g3 := g2 - (3 + e1)
    let g4 := g3 - 3
    let g5 := g4 - (3 + e2)
    let g6 := g5 - 8
    let g7 := g6 - 3
    let g8 := g7 - (3 + e3)
    let s1 : CancunState := { world := { s.world with stack := [p251Word] }, gasRem := g1, pc := pre.length + 33 }
    let s2 : CancunState := { world := { s.world with stack := [BitVec.ofNat 256 (32 * (j + 1)), p251Word] }, gasRem := g2, pc := pre.length + 66 }
    let s3 : CancunState := { world := { s.world with stack := [wj, p251Word], mem := mem1 }, gasRem := g3, pc := pre.length + 67 }
    let s4 : CancunState := { world := { s.world with stack := [BitVec.ofNat 256 (32 * (i + 1)), wj, p251Word], mem := mem1 }, gasRem := g4, pc := pre.length + 100 }
    let s5 : CancunState := { world := { s.world with stack := [wi, wj, p251Word], mem := mem2 }, gasRem := g5, pc := pre.length + 101 }
    let s6 : CancunState := { world := { s.world with stack := [wRes], mem := mem2 }, gasRem := g6, pc := pre.length + 102 }
    let s7 : CancunState := { world := { s.world with stack := [BitVec.ofNat 256 (32 * (tape.length + 1)), wRes], mem := mem2 }, gasRem := g7, pc := pre.length + 135 }
    let s8 : CancunState := { world := { s.world with stack := [], mem := mem3 }, gasRem := g8, pc := pre.length + 136 }
    have hSt1 : jauneCancunStep s = .next s1 := by
      apply evm_step_push32 pre _ _ s (by simpa [compileVOpP251Bytes, List.append_assoc] using hCode) hPc (by rw [hStk]; decide) (by omega)
    have hSt2 : jauneCancunStep s1 = .next s2 := by
      have hRaw := evm_step_push32 (pre ++ emitPush32 p251Word) _ _ s1
        (by simpa [s1, compileVOpP251Bytes, List.append_assoc] using hCode) (by simp [s1, emitPush32_length]) (by decide) (by omega)
      simpa [s1, s2, emitPush32_length, gasVeryLow, g2, Nat.add_assoc] using hRaw
    have hSt3 : jauneCancunStep s2 = .next s3 := by
      unfold jauneCancunStep
      rw [evm_step_simple (pre ++ emitPush32 p251Word ++ emitPush32 (BitVec.ofNat 256 (32 * (j + 1)))) _ 0x51 s2
        (by simpa [s2, compileVOpP251Bytes, List.append_assoc] using hCode) (by simp [s2, emitPush32_length]; omega)]
      dsimp only [decodeCancunAt, List.getD, cancunApplyOp, s2, gasVeryLow]
      rw [hjToNat]
      have hG : 3 + e1 ≤ g2 := by omega
      simp only [decide_eq_true hG, ↓reduceIte, EvmMem.loadWord, hWires j, s3, mem1, wj, vj, g3, e1]
    have hSt4 : jauneCancunStep s3 = .next s4 := by
      have hRaw := evm_step_push32 (pre ++ emitPush32 p251Word ++ emitPush32 (BitVec.ofNat 256 (32 * (j + 1))) ++ [0x51]) _ _ s3
        (by simpa [s3, compileVOpP251Bytes, List.append_assoc] using hCode) (by simp [s3, emitPush32_length]; omega) (by decide) (by omega)
      simpa [s3, s4, emitPush32_length, gasVeryLow, g4, Nat.add_assoc] using hRaw
    have hSt5 : jauneCancunStep s4 = .next s5 := by
      unfold jauneCancunStep
      rw [evm_step_simple (pre ++ emitPush32 p251Word ++ emitPush32 (BitVec.ofNat 256 (32 * (j + 1))) ++ [0x51] ++ emitPush32 (BitVec.ofNat 256 (32 * (i + 1)))) _ 0x51 s4
        (by simpa [s4, compileVOpP251Bytes, List.append_assoc] using hCode) (by simp [s4, emitPush32_length]; omega)]
      dsimp only [decodeCancunAt, List.getD, cancunApplyOp, s4, gasVeryLow]
      rw [hiToNat]
      have hG : 3 + e2 ≤ g4 := by omega
      simp only [decide_eq_true hG, ↓reduceIte, EvmMem.loadWord, mem1, hWires i, s5, mem2, wi, vi, g5, e2]
    have hSt6 : jauneCancunStep s5 = .next s6 := by
      unfold jauneCancunStep
      rw [evm_step_simple (pre ++ emitPush32 p251Word ++ emitPush32 (BitVec.ofNat 256 (32 * (j + 1))) ++ [0x51] ++ emitPush32 (BitVec.ofNat 256 (32 * (i + 1))) ++ [0x51]) _ 0x08 s5
        (by simpa [s5, compileVOpP251Bytes, List.append_assoc] using hCode) (by simp [s5, emitPush32_length]; omega)]
      dsimp only [decodeCancunAt, List.getD, cancunApplyOp, s5, gasMid]
      rw [hAddMod]
      have hG : 8 ≤ g5 := by omega
      simp only [decide_eq_true hG, ↓reduceIte, s6, g6]
    have hSt7 : jauneCancunStep s6 = .next s7 := by
      have hRaw := evm_step_push32 (pre ++ emitPush32 p251Word ++ emitPush32 (BitVec.ofNat 256 (32 * (j + 1))) ++ [0x51] ++ emitPush32 (BitVec.ofNat 256 (32 * (i + 1))) ++ [0x51, 0x08]) _ _ s6
        (by simpa [s6, compileVOpP251Bytes, List.append_assoc] using hCode) (by simp [s6, emitPush32_length]; omega) (by decide) (by omega)
      simpa [s6, s7, emitPush32_length, gasVeryLow, g7, Nat.add_assoc] using hRaw
    have hSt8 : jauneCancunStep s7 = .next s8 := by
      unfold jauneCancunStep
      rw [evm_step_simple (pre ++ emitPush32 p251Word ++ emitPush32 (BitVec.ofNat 256 (32 * (j + 1))) ++ [0x51] ++ emitPush32 (BitVec.ofNat 256 (32 * (i + 1))) ++ [0x51, 0x08] ++ emitPush32 (BitVec.ofNat 256 (32 * (tape.length + 1)))) _ 0x52 s7
        (by simpa [s7, compileVOpP251Bytes, List.append_assoc] using hCode) (by simp [s7, emitPush32_length]; omega)]
      dsimp only [decodeCancunAt, List.getD, cancunApplyOp, s7, gasVeryLow]
      rw [hDstToNat]
      have hG : 3 + e3 ≤ g7 := by omega
      simp only [decide_eq_true hG, ↓reduceIte, s8, mem3, g8, e3]
    refine ⟨s8, ?_, ?_, rfl, ?_, ?_, ?_⟩
    · simp only [vopP251StepCount, runCancunFuel, hSt1, hSt2, hSt3, hSt4, hSt5, hSt6, hSt7, hSt8]
    · simp [s8, compileVOpP251Bytes, emitPush32_length]
    · have hInvW := mem_store_tape_inv s.world.mem.bytes tape vRes hSlot0 hWires
      exact ⟨rfl, hCd, hSz3Le, hInvW.1, hInvW.2⟩
    · dsimp only [s8, g8, g7, g6, g5, g4, g3, g2, g1]; omega
    · dsimp only [s8, g8, g7, g6, g5, g4, g3, g2, g1]; omega
  | subWires i j =>
    simp only [vopMaxMemSlot, Nat.max_le] at hSlotBound
    obtain ⟨hDstS, hiS, hjS⟩ := hSlotBound
    have hDstLe : 32 * (tape.length + 1) + 32 ≤ 32 * maxSlot := by omega
    have hiLe : 32 * (i + 1) + 32 ≤ 32 * maxSlot := by omega
    have hjLe : 32 * (j + 1) + 32 ≤ 32 * maxSlot := by omega
    have hDstToNat : (BitVec.ofNat 256 (32 * (tape.length + 1))).toNat = 32 * (tape.length + 1) := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 32 * (tape.length + 1) < 2 ^ 256)]
    have hiToNat : (BitVec.ofNat 256 (32 * (i + 1))).toNat = 32 * (i + 1) := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 32 * (i + 1) < 2 ^ 256)]
    have hjToNat : (BitVec.ofNat 256 (32 * (j + 1))).toNat = 32 * (j + 1) := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 32 * (j + 1) < 2 ^ 256)]
    let vi := vTapeGet fp251Ring tape i
    let vj := vTapeGet fp251Ring tape j
    let vRes := fp251Ring.add vi (fp251Ring.neg vj)
    let wi := BitVec.ofNat 256 vi.val
    let wj := BitVec.ofNat 256 vj.val
    let wNegJ := p251Word - wj
    let wRes := BitVec.ofNat 256 vRes.val
    have hSubMod : evmAddmod wi wNegJ p251Word = wRes := by
      unfold evmAddmod
      rw [p251Word_ne_zero, p251Word_toNat]
      simp only [Bool.false_eq_true, ↓reduceIte, wi, wNegJ, wj, wRes, vRes, fp251Ring, ModRing.ringModel,
        ModRing.add, ModRing.neg, ModRing.ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_trans vi.lt p251_lt_word),
        p251_sub_word_toNat vj.val vj.lt]
      rw [Nat.add_mod_mod]
    let mem1 := (s.world.mem.loadWord (32 * (j + 1))).2
    let mem2 := (mem1.loadWord (32 * (i + 1))).2
    let mem3 := mem2.storeWord (32 * (tape.length + 1)) wRes
    have hSz1Ge : s.world.mem.activeSize ≤ mem1.activeSize := memorySizeAfterAccess_ge _ _ _
    have hSz1Le : mem1.activeSize ≤ 32 * maxSlot := memSizeAfter_le_bound _ _ _ hMemLe hjLe
    have hSz2Ge : mem1.activeSize ≤ mem2.activeSize := memorySizeAfterAccess_ge _ _ _
    have hSz2Le : mem2.activeSize ≤ 32 * maxSlot := memSizeAfter_le_bound _ _ _ hSz1Le hiLe
    have hSz3Ge : mem2.activeSize ≤ mem3.activeSize := memorySizeAfterAccess_ge _ _ _
    have hSz3Le : mem3.activeSize ≤ 32 * maxSlot := memSizeAfter_le_bound _ _ _ hSz2Le hDstLe
    have hC01 := calcMemoryGasCost_mono hSz1Ge
    have hC12 := calcMemoryGasCost_mono hSz2Ge
    have hC23 := calcMemoryGasCost_mono hSz3Ge
    have hC3M := calcMemoryGasCost_mono hSz3Le
    let e1 := memoryExpansionCost s.world.mem.activeSize (32 * (j + 1)) 32
    let e2 := memoryExpansionCost mem1.activeSize (32 * (i + 1)) 32
    let e3 := memoryExpansionCost mem2.activeSize (32 * (tape.length + 1)) 32
    have hExpSum : e1 + e2 + e3 = calcMemoryGasCost mem3.activeSize - calcMemoryGasCost s.world.mem.activeSize := by
      dsimp only [e1, e2, e3, memoryExpansionCost, mem1, mem2, mem3, EvmMem.loadWord, EvmMem.storeWord]
      omega
    let g1 := s.gasRem - 3
    let g2 := g1 - 3
    let g3 := g2 - (3 + e1)
    let g4 := g3 - 3
    let g5 := g4 - 3
    let g6 := g5 - 3
    let g7 := g6 - (3 + e2)
    let g8 := g7 - 8
    let g9 := g8 - 3
    let g10 := g9 - (3 + e3)
    let s1 : CancunState := { world := { s.world with stack := [p251Word] }, gasRem := g1, pc := pre.length + 33 }
    let s2 : CancunState := { world := { s.world with stack := [BitVec.ofNat 256 (32 * (j + 1)), p251Word] }, gasRem := g2, pc := pre.length + 66 }
    let s3 : CancunState := { world := { s.world with stack := [wj, p251Word], mem := mem1 }, gasRem := g3, pc := pre.length + 67 }
    let s4 : CancunState := { world := { s.world with stack := [p251Word, wj, p251Word], mem := mem1 }, gasRem := g4, pc := pre.length + 100 }
    let s5 : CancunState := { world := { s.world with stack := [wNegJ, p251Word], mem := mem1 }, gasRem := g5, pc := pre.length + 101 }
    let s6 : CancunState := { world := { s.world with stack := [BitVec.ofNat 256 (32 * (i + 1)), wNegJ, p251Word], mem := mem1 }, gasRem := g6, pc := pre.length + 134 }
    let s7 : CancunState := { world := { s.world with stack := [wi, wNegJ, p251Word], mem := mem2 }, gasRem := g7, pc := pre.length + 135 }
    let s8 : CancunState := { world := { s.world with stack := [wRes], mem := mem2 }, gasRem := g8, pc := pre.length + 136 }
    let s9 : CancunState := { world := { s.world with stack := [BitVec.ofNat 256 (32 * (tape.length + 1)), wRes], mem := mem2 }, gasRem := g9, pc := pre.length + 169 }
    let s10 : CancunState := { world := { s.world with stack := [], mem := mem3 }, gasRem := g10, pc := pre.length + 170 }
    have hSt1 : jauneCancunStep s = .next s1 := by
      apply evm_step_push32 pre _ _ s (by simpa [compileVOpP251Bytes, List.append_assoc] using hCode) hPc (by rw [hStk]; decide) (by omega)
    have hSt2 : jauneCancunStep s1 = .next s2 := by
      have hRaw := evm_step_push32 (pre ++ emitPush32 p251Word) _ _ s1
        (by simpa [s1, compileVOpP251Bytes, List.append_assoc] using hCode) (by simp [s1, emitPush32_length]) (by decide) (by omega)
      simpa [s1, s2, emitPush32_length, gasVeryLow, g2, Nat.add_assoc] using hRaw
    have hSt3 : jauneCancunStep s2 = .next s3 := by
      unfold jauneCancunStep
      rw [evm_step_simple (pre ++ emitPush32 p251Word ++ emitPush32 (BitVec.ofNat 256 (32 * (j + 1)))) _ 0x51 s2
        (by simpa [s2, compileVOpP251Bytes, List.append_assoc] using hCode) (by simp [s2, emitPush32_length]; omega)]
      dsimp only [decodeCancunAt, List.getD, cancunApplyOp, s2, gasVeryLow]
      rw [hjToNat]
      have hG : 3 + e1 ≤ g2 := by omega
      simp only [decide_eq_true hG, ↓reduceIte, EvmMem.loadWord, hWires j, s3, mem1, wj, vj, g3, e1]
    have hSt4 : jauneCancunStep s3 = .next s4 := by
      have hRaw := evm_step_push32 (pre ++ emitPush32 p251Word ++ emitPush32 (BitVec.ofNat 256 (32 * (j + 1))) ++ [0x51]) _ _ s3
        (by simpa [s3, compileVOpP251Bytes, List.append_assoc] using hCode) (by simp [s3, emitPush32_length]; omega) (by decide) (by omega)
      simpa [s3, s4, emitPush32_length, gasVeryLow, g4, Nat.add_assoc] using hRaw
    have hSt5 : jauneCancunStep s4 = .next s5 := by
      unfold jauneCancunStep
      rw [evm_step_simple (pre ++ emitPush32 p251Word ++ emitPush32 (BitVec.ofNat 256 (32 * (j + 1))) ++ [0x51] ++ emitPush32 p251Word) _ 0x03 s4
        (by simpa [s4, compileVOpP251Bytes, List.append_assoc] using hCode) (by simp [s4, emitPush32_length]; omega)]
      dsimp only [decodeCancunAt, List.getD, cancunApplyOp, s4, gasVeryLow]
      have hG : 3 ≤ g4 := by omega
      simp only [decide_eq_true hG, ↓reduceIte, s5, wNegJ, g5]
    have hSt6 : jauneCancunStep s5 = .next s6 := by
      have hRaw := evm_step_push32 (pre ++ emitPush32 p251Word ++ emitPush32 (BitVec.ofNat 256 (32 * (j + 1))) ++ [0x51] ++ emitPush32 p251Word ++ [0x03]) _ _ s5
        (by simpa [s5, compileVOpP251Bytes, List.append_assoc] using hCode) (by simp [s5, emitPush32_length]; omega) (by decide) (by omega)
      simpa [s5, s6, emitPush32_length, gasVeryLow, g6, Nat.add_assoc] using hRaw
    have hSt7 : jauneCancunStep s6 = .next s7 := by
      unfold jauneCancunStep
      rw [evm_step_simple (pre ++ emitPush32 p251Word ++ emitPush32 (BitVec.ofNat 256 (32 * (j + 1))) ++ [0x51] ++ emitPush32 p251Word ++ [0x03] ++ emitPush32 (BitVec.ofNat 256 (32 * (i + 1)))) _ 0x51 s6
        (by simpa [s6, compileVOpP251Bytes, List.append_assoc] using hCode) (by simp [s6, emitPush32_length]; omega)]
      dsimp only [decodeCancunAt, List.getD, cancunApplyOp, s6, gasVeryLow]
      rw [hiToNat]
      have hG : 3 + e2 ≤ g6 := by omega
      simp only [decide_eq_true hG, ↓reduceIte, EvmMem.loadWord, mem1, hWires i, s7, mem2, wi, vi, g7, e2]
    have hSt8 : jauneCancunStep s7 = .next s8 := by
      unfold jauneCancunStep
      rw [evm_step_simple (pre ++ emitPush32 p251Word ++ emitPush32 (BitVec.ofNat 256 (32 * (j + 1))) ++ [0x51] ++ emitPush32 p251Word ++ [0x03] ++ emitPush32 (BitVec.ofNat 256 (32 * (i + 1))) ++ [0x51]) _ 0x08 s7
        (by simpa [s7, compileVOpP251Bytes, List.append_assoc] using hCode) (by simp [s7, emitPush32_length]; omega)]
      dsimp only [decodeCancunAt, List.getD, cancunApplyOp, s7, gasMid]
      rw [hSubMod]
      have hG : 8 ≤ g7 := by omega
      simp only [decide_eq_true hG, ↓reduceIte, s8, g8]
    have hSt9 : jauneCancunStep s8 = .next s9 := by
      have hRaw := evm_step_push32 (pre ++ emitPush32 p251Word ++ emitPush32 (BitVec.ofNat 256 (32 * (j + 1))) ++ [0x51] ++ emitPush32 p251Word ++ [0x03] ++ emitPush32 (BitVec.ofNat 256 (32 * (i + 1))) ++ [0x51, 0x08]) _ _ s8
        (by simpa [s8, compileVOpP251Bytes, List.append_assoc] using hCode) (by simp [s8, emitPush32_length]; omega) (by decide) (by omega)
      simpa [s8, s9, emitPush32_length, gasVeryLow, g9, Nat.add_assoc] using hRaw
    have hSt10 : jauneCancunStep s9 = .next s10 := by
      unfold jauneCancunStep
      rw [evm_step_simple (pre ++ emitPush32 p251Word ++ emitPush32 (BitVec.ofNat 256 (32 * (j + 1))) ++ [0x51] ++ emitPush32 p251Word ++ [0x03] ++ emitPush32 (BitVec.ofNat 256 (32 * (i + 1))) ++ [0x51, 0x08] ++ emitPush32 (BitVec.ofNat 256 (32 * (tape.length + 1)))) _ 0x52 s9
        (by simpa [s9, compileVOpP251Bytes, List.append_assoc] using hCode) (by simp [s9, emitPush32_length]; omega)]
      dsimp only [decodeCancunAt, List.getD, cancunApplyOp, s9, gasVeryLow]
      rw [hDstToNat]
      have hG : 3 + e3 ≤ g9 := by omega
      simp only [decide_eq_true hG, ↓reduceIte, s10, mem3, g10, e3]
    refine ⟨s10, ?_, ?_, rfl, ?_, ?_, ?_⟩
    · simp only [vopP251StepCount, runCancunFuel, hSt1, hSt2, hSt3, hSt4, hSt5, hSt6, hSt7, hSt8, hSt9, hSt10]
    · simp [s10, compileVOpP251Bytes, emitPush32_length]
    · have hInvW := mem_store_tape_inv s.world.mem.bytes tape vRes hSlot0 hWires
      exact ⟨rfl, hCd, hSz3Le, hInvW.1, hInvW.2⟩
    · dsimp only [s10, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1]; omega
    · dsimp only [s10, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1]; omega
  | mulWires i j =>
    simp only [vopMaxMemSlot, Nat.max_le] at hSlotBound
    obtain ⟨hDstS, hiS, hjS⟩ := hSlotBound
    have hDstLe : 32 * (tape.length + 1) + 32 ≤ 32 * maxSlot := by omega
    have hiLe : 32 * (i + 1) + 32 ≤ 32 * maxSlot := by omega
    have hjLe : 32 * (j + 1) + 32 ≤ 32 * maxSlot := by omega
    have hDstToNat : (BitVec.ofNat 256 (32 * (tape.length + 1))).toNat = 32 * (tape.length + 1) := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 32 * (tape.length + 1) < 2 ^ 256)]
    have hiToNat : (BitVec.ofNat 256 (32 * (i + 1))).toNat = 32 * (i + 1) := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 32 * (i + 1) < 2 ^ 256)]
    have hjToNat : (BitVec.ofNat 256 (32 * (j + 1))).toNat = 32 * (j + 1) := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 32 * (j + 1) < 2 ^ 256)]
    let vi := vTapeGet fp251Ring tape i
    let vj := vTapeGet fp251Ring tape j
    let vRes := fp251Ring.mul vi vj
    let wi := BitVec.ofNat 256 vi.val
    let wj := BitVec.ofNat 256 vj.val
    let wRes := BitVec.ofNat 256 vRes.val
    have hMulMod : evmMulmod wi wj p251Word = wRes := by
      unfold evmMulmod
      rw [p251Word_ne_zero, p251Word_toNat]
      simp only [Bool.false_eq_true, ↓reduceIte, wi, wj, wRes, vRes, fp251Ring, ModRing.ringModel,
        ModRing.mul, ModRing.ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_trans vi.lt p251_lt_word),
        Nat.mod_eq_of_lt (Nat.lt_trans vj.lt p251_lt_word)]
    let mem1 := (s.world.mem.loadWord (32 * (j + 1))).2
    let mem2 := (mem1.loadWord (32 * (i + 1))).2
    let mem3 := mem2.storeWord (32 * (tape.length + 1)) wRes
    have hSz1Ge : s.world.mem.activeSize ≤ mem1.activeSize := memorySizeAfterAccess_ge _ _ _
    have hSz1Le : mem1.activeSize ≤ 32 * maxSlot := memSizeAfter_le_bound _ _ _ hMemLe hjLe
    have hSz2Ge : mem1.activeSize ≤ mem2.activeSize := memorySizeAfterAccess_ge _ _ _
    have hSz2Le : mem2.activeSize ≤ 32 * maxSlot := memSizeAfter_le_bound _ _ _ hSz1Le hiLe
    have hSz3Ge : mem2.activeSize ≤ mem3.activeSize := memorySizeAfterAccess_ge _ _ _
    have hSz3Le : mem3.activeSize ≤ 32 * maxSlot := memSizeAfter_le_bound _ _ _ hSz2Le hDstLe
    have hC01 := calcMemoryGasCost_mono hSz1Ge
    have hC12 := calcMemoryGasCost_mono hSz2Ge
    have hC23 := calcMemoryGasCost_mono hSz3Ge
    have hC3M := calcMemoryGasCost_mono hSz3Le
    let e1 := memoryExpansionCost s.world.mem.activeSize (32 * (j + 1)) 32
    let e2 := memoryExpansionCost mem1.activeSize (32 * (i + 1)) 32
    let e3 := memoryExpansionCost mem2.activeSize (32 * (tape.length + 1)) 32
    have hExpSum : e1 + e2 + e3 = calcMemoryGasCost mem3.activeSize - calcMemoryGasCost s.world.mem.activeSize := by
      dsimp only [e1, e2, e3, memoryExpansionCost, mem1, mem2, mem3, EvmMem.loadWord, EvmMem.storeWord]
      omega
    let g1 := s.gasRem - 3
    let g2 := g1 - 3
    let g3 := g2 - (3 + e1)
    let g4 := g3 - 3
    let g5 := g4 - (3 + e2)
    let g6 := g5 - 8
    let g7 := g6 - 3
    let g8 := g7 - (3 + e3)
    let s1 : CancunState := { world := { s.world with stack := [p251Word] }, gasRem := g1, pc := pre.length + 33 }
    let s2 : CancunState := { world := { s.world with stack := [BitVec.ofNat 256 (32 * (j + 1)), p251Word] }, gasRem := g2, pc := pre.length + 66 }
    let s3 : CancunState := { world := { s.world with stack := [wj, p251Word], mem := mem1 }, gasRem := g3, pc := pre.length + 67 }
    let s4 : CancunState := { world := { s.world with stack := [BitVec.ofNat 256 (32 * (i + 1)), wj, p251Word], mem := mem1 }, gasRem := g4, pc := pre.length + 100 }
    let s5 : CancunState := { world := { s.world with stack := [wi, wj, p251Word], mem := mem2 }, gasRem := g5, pc := pre.length + 101 }
    let s6 : CancunState := { world := { s.world with stack := [wRes], mem := mem2 }, gasRem := g6, pc := pre.length + 102 }
    let s7 : CancunState := { world := { s.world with stack := [BitVec.ofNat 256 (32 * (tape.length + 1)), wRes], mem := mem2 }, gasRem := g7, pc := pre.length + 135 }
    let s8 : CancunState := { world := { s.world with stack := [], mem := mem3 }, gasRem := g8, pc := pre.length + 136 }
    have hSt1 : jauneCancunStep s = .next s1 := by
      apply evm_step_push32 pre _ _ s (by simpa [compileVOpP251Bytes, List.append_assoc] using hCode) hPc (by rw [hStk]; decide) (by omega)
    have hSt2 : jauneCancunStep s1 = .next s2 := by
      have hRaw := evm_step_push32 (pre ++ emitPush32 p251Word) _ _ s1
        (by simpa [s1, compileVOpP251Bytes, List.append_assoc] using hCode) (by simp [s1, emitPush32_length]) (by decide) (by omega)
      simpa [s1, s2, emitPush32_length, gasVeryLow, g2, Nat.add_assoc] using hRaw
    have hSt3 : jauneCancunStep s2 = .next s3 := by
      unfold jauneCancunStep
      rw [evm_step_simple (pre ++ emitPush32 p251Word ++ emitPush32 (BitVec.ofNat 256 (32 * (j + 1)))) _ 0x51 s2
        (by simpa [s2, compileVOpP251Bytes, List.append_assoc] using hCode) (by simp [s2, emitPush32_length]; omega)]
      dsimp only [decodeCancunAt, List.getD, cancunApplyOp, s2, gasVeryLow]
      rw [hjToNat]
      have hG : 3 + e1 ≤ g2 := by omega
      simp only [decide_eq_true hG, ↓reduceIte, EvmMem.loadWord, hWires j, s3, mem1, wj, vj, g3, e1]
    have hSt4 : jauneCancunStep s3 = .next s4 := by
      have hRaw := evm_step_push32 (pre ++ emitPush32 p251Word ++ emitPush32 (BitVec.ofNat 256 (32 * (j + 1))) ++ [0x51]) _ _ s3
        (by simpa [s3, compileVOpP251Bytes, List.append_assoc] using hCode) (by simp [s3, emitPush32_length]; omega) (by decide) (by omega)
      simpa [s3, s4, emitPush32_length, gasVeryLow, g4, Nat.add_assoc] using hRaw
    have hSt5 : jauneCancunStep s4 = .next s5 := by
      unfold jauneCancunStep
      rw [evm_step_simple (pre ++ emitPush32 p251Word ++ emitPush32 (BitVec.ofNat 256 (32 * (j + 1))) ++ [0x51] ++ emitPush32 (BitVec.ofNat 256 (32 * (i + 1)))) _ 0x51 s4
        (by simpa [s4, compileVOpP251Bytes, List.append_assoc] using hCode) (by simp [s4, emitPush32_length]; omega)]
      dsimp only [decodeCancunAt, List.getD, cancunApplyOp, s4, gasVeryLow]
      rw [hiToNat]
      have hG : 3 + e2 ≤ g4 := by omega
      simp only [decide_eq_true hG, ↓reduceIte, EvmMem.loadWord, mem1, hWires i, s5, mem2, wi, vi, g5, e2]
    have hSt6 : jauneCancunStep s5 = .next s6 := by
      unfold jauneCancunStep
      rw [evm_step_simple (pre ++ emitPush32 p251Word ++ emitPush32 (BitVec.ofNat 256 (32 * (j + 1))) ++ [0x51] ++ emitPush32 (BitVec.ofNat 256 (32 * (i + 1))) ++ [0x51]) _ 0x09 s5
        (by simpa [s5, compileVOpP251Bytes, List.append_assoc] using hCode) (by simp [s5, emitPush32_length]; omega)]
      dsimp only [decodeCancunAt, List.getD, cancunApplyOp, s5, gasMid]
      rw [hMulMod]
      have hG : 8 ≤ g5 := by omega
      simp only [decide_eq_true hG, ↓reduceIte, s6, g6]
    have hSt7 : jauneCancunStep s6 = .next s7 := by
      have hRaw := evm_step_push32 (pre ++ emitPush32 p251Word ++ emitPush32 (BitVec.ofNat 256 (32 * (j + 1))) ++ [0x51] ++ emitPush32 (BitVec.ofNat 256 (32 * (i + 1))) ++ [0x51, 0x09]) _ _ s6
        (by simpa [s6, compileVOpP251Bytes, List.append_assoc] using hCode) (by simp [s6, emitPush32_length]; omega) (by decide) (by omega)
      simpa [s6, s7, emitPush32_length, gasVeryLow, g7, Nat.add_assoc] using hRaw
    have hSt8 : jauneCancunStep s7 = .next s8 := by
      unfold jauneCancunStep
      rw [evm_step_simple (pre ++ emitPush32 p251Word ++ emitPush32 (BitVec.ofNat 256 (32 * (j + 1))) ++ [0x51] ++ emitPush32 (BitVec.ofNat 256 (32 * (i + 1))) ++ [0x51, 0x09] ++ emitPush32 (BitVec.ofNat 256 (32 * (tape.length + 1)))) _ 0x52 s7
        (by simpa [s7, compileVOpP251Bytes, List.append_assoc] using hCode) (by simp [s7, emitPush32_length]; omega)]
      dsimp only [decodeCancunAt, List.getD, cancunApplyOp, s7, gasVeryLow]
      rw [hDstToNat]
      have hG : 3 + e3 ≤ g7 := by omega
      simp only [decide_eq_true hG, ↓reduceIte, s8, mem3, g8, e3]
    refine ⟨s8, ?_, ?_, rfl, ?_, ?_, ?_⟩
    · simp only [vopP251StepCount, runCancunFuel, hSt1, hSt2, hSt3, hSt4, hSt5, hSt6, hSt7, hSt8]
    · simp [s8, compileVOpP251Bytes, emitPush32_length]
    · have hInvW := mem_store_tape_inv s.world.mem.bytes tape vRes hSlot0 hWires
      exact ⟨rfl, hCd, hSz3Le, hInvW.1, hInvW.2⟩
    · dsimp only [s8, g8, g7, g6, g5, g4, g3, g2, g1]; omega
    · dsimp only [s8, g8, g7, g6, g5, g4, g3, g2, g1]; omega
  | negWire i =>
    simp only [vopMaxMemSlot, Nat.max_le] at hSlotBound
    obtain ⟨hDstS, hiS⟩ := hSlotBound
    have hDstLe : 32 * (tape.length + 1) + 32 ≤ 32 * maxSlot := by omega
    have hiLe : 32 * (i + 1) + 32 ≤ 32 * maxSlot := by omega
    have hDstToNat : (BitVec.ofNat 256 (32 * (tape.length + 1))).toNat = 32 * (tape.length + 1) := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 32 * (tape.length + 1) < 2 ^ 256)]
    have hiToNat : (BitVec.ofNat 256 (32 * (i + 1))).toNat = 32 * (i + 1) := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 32 * (i + 1) < 2 ^ 256)]
    let vi := vTapeGet fp251Ring tape i
    let vRes := fp251Ring.neg vi
    let wi := BitVec.ofNat 256 vi.val
    let wNegI := p251Word - wi
    let wRes := BitVec.ofNat 256 vRes.val
    have hNegMod : evmAddmod wNegI 0#256 p251Word = wRes := by
      unfold evmAddmod
      rw [p251Word_ne_zero, p251Word_toNat]
      simp only [Bool.false_eq_true, ↓reduceIte, wNegI, wi, wRes, vRes, fp251Ring, ModRing.ringModel,
        ModRing.neg, ModRing.ofNat, p251_sub_word_toNat vi.val vi.lt, BitVec.toNat_ofNat, Nat.add_zero]
    let mem1 := (s.world.mem.loadWord (32 * (i + 1))).2
    let mem2 := mem1.storeWord (32 * (tape.length + 1)) wRes
    have hSz1Ge : s.world.mem.activeSize ≤ mem1.activeSize := memorySizeAfterAccess_ge _ _ _
    have hSz1Le : mem1.activeSize ≤ 32 * maxSlot := memSizeAfter_le_bound _ _ _ hMemLe hiLe
    have hSz2Ge : mem1.activeSize ≤ mem2.activeSize := memorySizeAfterAccess_ge _ _ _
    have hSz2Le : mem2.activeSize ≤ 32 * maxSlot := memSizeAfter_le_bound _ _ _ hSz1Le hDstLe
    have hC01 := calcMemoryGasCost_mono hSz1Ge
    have hC12 := calcMemoryGasCost_mono hSz2Ge
    have hC2M := calcMemoryGasCost_mono hSz2Le
    let e1 := memoryExpansionCost s.world.mem.activeSize (32 * (i + 1)) 32
    let e2 := memoryExpansionCost mem1.activeSize (32 * (tape.length + 1)) 32
    have hExpSum : e1 + e2 = calcMemoryGasCost mem2.activeSize - calcMemoryGasCost s.world.mem.activeSize := by
      dsimp only [e1, e2, memoryExpansionCost, mem1, mem2, EvmMem.loadWord, EvmMem.storeWord]
      omega
    let g1 := s.gasRem - 3
    let g2 := g1 - 2
    let g3 := g2 - 3
    let g4 := g3 - (3 + e1)
    let g5 := g4 - 3
    let g6 := g5 - 3
    let g7 := g6 - 8
    let g8 := g7 - 3
    let g9 := g8 - (3 + e2)
    let s1 : CancunState := { world := { s.world with stack := [p251Word] }, gasRem := g1, pc := pre.length + 33 }
    let s2 : CancunState := { world := { s.world with stack := [0#256, p251Word] }, gasRem := g2, pc := pre.length + 34 }
    let s3 : CancunState := { world := { s.world with stack := [BitVec.ofNat 256 (32 * (i + 1)), 0#256, p251Word] }, gasRem := g3, pc := pre.length + 67 }
    let s4 : CancunState := { world := { s.world with stack := [wi, 0#256, p251Word], mem := mem1 }, gasRem := g4, pc := pre.length + 68 }
    let s5 : CancunState := { world := { s.world with stack := [p251Word, wi, 0#256, p251Word], mem := mem1 }, gasRem := g5, pc := pre.length + 101 }
    let s6 : CancunState := { world := { s.world with stack := [wNegI, 0#256, p251Word], mem := mem1 }, gasRem := g6, pc := pre.length + 102 }
    let s7 : CancunState := { world := { s.world with stack := [wRes], mem := mem1 }, gasRem := g7, pc := pre.length + 103 }
    let s8 : CancunState := { world := { s.world with stack := [BitVec.ofNat 256 (32 * (tape.length + 1)), wRes], mem := mem1 }, gasRem := g8, pc := pre.length + 136 }
    let s9 : CancunState := { world := { s.world with stack := [], mem := mem2 }, gasRem := g9, pc := pre.length + 137 }
    have hSt1 : jauneCancunStep s = .next s1 := by
      apply evm_step_push32 pre _ _ s (by simpa [compileVOpP251Bytes, List.append_assoc] using hCode) hPc (by rw [hStk]; decide) (by omega)
    have hSt2 : jauneCancunStep s1 = .next s2 := by
      unfold jauneCancunStep
      rw [evm_step_simple (pre ++ emitPush32 p251Word) _ 0x5f s1
        (by simpa [s1, compileVOpP251Bytes, List.append_assoc] using hCode) (by simp [s1, emitPush32_length])]
      dsimp only [decodeCancunAt, List.getD, cancunApplyOp, s1, gasBase]
      have hG : 2 ≤ g1 := by omega
      simp only [decide_eq_true hG, ↓reduceIte, s2, g2]
    have hSt3 : jauneCancunStep s2 = .next s3 := by
      have hRaw := evm_step_push32 (pre ++ emitPush32 p251Word ++ [0x5f]) _ _ s2
        (by simpa [s2, compileVOpP251Bytes, List.append_assoc] using hCode) (by simp [s2, emitPush32_length]) (by decide) (by omega)
      simpa [s2, s3, emitPush32_length, gasVeryLow, g3, Nat.add_assoc] using hRaw
    have hSt4 : jauneCancunStep s3 = .next s4 := by
      unfold jauneCancunStep
      rw [evm_step_simple (pre ++ emitPush32 p251Word ++ [0x5f] ++ emitPush32 (BitVec.ofNat 256 (32 * (i + 1)))) _ 0x51 s3
        (by simpa [s3, compileVOpP251Bytes, List.append_assoc] using hCode) (by simp [s3, emitPush32_length]; omega)]
      dsimp only [decodeCancunAt, List.getD, cancunApplyOp, s3, gasVeryLow]
      rw [hiToNat]
      have hG : 3 + e1 ≤ g3 := by omega
      simp only [decide_eq_true hG, ↓reduceIte, EvmMem.loadWord, hWires i, s4, mem1, wi, vi, g4, e1]
    have hSt5 : jauneCancunStep s4 = .next s5 := by
      have hRaw := evm_step_push32 (pre ++ emitPush32 p251Word ++ [0x5f] ++ emitPush32 (BitVec.ofNat 256 (32 * (i + 1))) ++ [0x51]) _ _ s4
        (by simpa [s4, compileVOpP251Bytes, List.append_assoc] using hCode) (by simp [s4, emitPush32_length]; omega) (by decide) (by omega)
      simpa [s4, s5, emitPush32_length, gasVeryLow, g5, Nat.add_assoc] using hRaw
    have hSt6 : jauneCancunStep s5 = .next s6 := by
      unfold jauneCancunStep
      rw [evm_step_simple (pre ++ emitPush32 p251Word ++ [0x5f] ++ emitPush32 (BitVec.ofNat 256 (32 * (i + 1))) ++ [0x51] ++ emitPush32 p251Word) _ 0x03 s5
        (by simpa [s5, compileVOpP251Bytes, List.append_assoc] using hCode) (by simp [s5, emitPush32_length]; omega)]
      dsimp only [decodeCancunAt, List.getD, cancunApplyOp, s5, gasVeryLow]
      have hG : 3 ≤ g5 := by omega
      simp only [decide_eq_true hG, ↓reduceIte, s6, wNegI, g6]
    have hSt7 : jauneCancunStep s6 = .next s7 := by
      unfold jauneCancunStep
      rw [evm_step_simple (pre ++ emitPush32 p251Word ++ [0x5f] ++ emitPush32 (BitVec.ofNat 256 (32 * (i + 1))) ++ [0x51] ++ emitPush32 p251Word ++ [0x03]) _ 0x08 s6
        (by simpa [s6, compileVOpP251Bytes, List.append_assoc] using hCode) (by simp [s6, emitPush32_length]; omega)]
      dsimp only [decodeCancunAt, List.getD, cancunApplyOp, s6, gasMid]
      rw [hNegMod]
      have hG : 8 ≤ g6 := by omega
      simp only [decide_eq_true hG, ↓reduceIte, s7, g7]
    have hSt8 : jauneCancunStep s7 = .next s8 := by
      have hRaw := evm_step_push32 (pre ++ emitPush32 p251Word ++ [0x5f] ++ emitPush32 (BitVec.ofNat 256 (32 * (i + 1))) ++ [0x51] ++ emitPush32 p251Word ++ [0x03, 0x08]) _ _ s7
        (by simpa [s7, compileVOpP251Bytes, List.append_assoc] using hCode) (by simp [s7, emitPush32_length]; omega) (by decide) (by omega)
      simpa [s7, s8, emitPush32_length, gasVeryLow, g8, Nat.add_assoc] using hRaw
    have hSt9 : jauneCancunStep s8 = .next s9 := by
      unfold jauneCancunStep
      rw [evm_step_simple (pre ++ emitPush32 p251Word ++ [0x5f] ++ emitPush32 (BitVec.ofNat 256 (32 * (i + 1))) ++ [0x51] ++ emitPush32 p251Word ++ [0x03, 0x08] ++ emitPush32 (BitVec.ofNat 256 (32 * (tape.length + 1)))) _ 0x52 s8
        (by simpa [s8, compileVOpP251Bytes, List.append_assoc] using hCode) (by simp [s8, emitPush32_length]; omega)]
      dsimp only [decodeCancunAt, List.getD, cancunApplyOp, s8, gasVeryLow]
      rw [hDstToNat]
      have hG : 3 + e2 ≤ g8 := by omega
      simp only [decide_eq_true hG, ↓reduceIte, s9, mem2, g9, e2]
    refine ⟨s9, ?_, ?_, rfl, ?_, ?_, ?_⟩
    · simp only [vopP251StepCount, runCancunFuel, hSt1, hSt2, hSt3, hSt4, hSt5, hSt6, hSt7, hSt8, hSt9]
    · simp [s9, compileVOpP251Bytes, emitPush32_length]
    · have hInvW := mem_store_tape_inv s.world.mem.bytes tape vRes hSlot0 hWires
      exact ⟨rfl, hCd, hSz2Le, hInvW.1, hInvW.2⟩
    · dsimp only [s9, g9, g8, g7, g6, g5, g4, g3, g2, g1]; omega
    · dsimp only [s9, g9, g8, g7, g6, g5, g4, g3, g2, g1]; omega
  | scaleWire k i =>
    simp only [vopMaxMemSlot, Nat.max_le] at hSlotBound
    obtain ⟨hDstS, hiS⟩ := hSlotBound
    have hDstLe : 32 * (tape.length + 1) + 32 ≤ 32 * maxSlot := by omega
    have hiLe : 32 * (i + 1) + 32 ≤ 32 * maxSlot := by omega
    have hDstToNat : (BitVec.ofNat 256 (32 * (tape.length + 1))).toNat = 32 * (tape.length + 1) := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 32 * (tape.length + 1) < 2 ^ 256)]
    have hiToNat : (BitVec.ofNat 256 (32 * (i + 1))).toNat = 32 * (i + 1) := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 32 * (i + 1) < 2 ^ 256)]
    let vi := vTapeGet fp251Ring tape i
    let vRes := fp251Ring.mul k vi
    let wk := BitVec.ofNat 256 k.val
    let wi := BitVec.ofNat 256 vi.val
    let wRes := BitVec.ofNat 256 vRes.val
    have hScaleMod : evmMulmod wk wi p251Word = wRes := by
      unfold evmMulmod
      rw [p251Word_ne_zero, p251Word_toNat]
      simp only [Bool.false_eq_true, ↓reduceIte, wk, wi, wRes, vRes, fp251Ring, ModRing.ringModel,
        ModRing.mul, ModRing.ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_trans k.lt p251_lt_word),
        Nat.mod_eq_of_lt (Nat.lt_trans vi.lt p251_lt_word)]
    let mem1 := (s.world.mem.loadWord (32 * (i + 1))).2
    let mem2 := mem1.storeWord (32 * (tape.length + 1)) wRes
    have hSz1Ge : s.world.mem.activeSize ≤ mem1.activeSize := memorySizeAfterAccess_ge _ _ _
    have hSz1Le : mem1.activeSize ≤ 32 * maxSlot := memSizeAfter_le_bound _ _ _ hMemLe hiLe
    have hSz2Ge : mem1.activeSize ≤ mem2.activeSize := memorySizeAfterAccess_ge _ _ _
    have hSz2Le : mem2.activeSize ≤ 32 * maxSlot := memSizeAfter_le_bound _ _ _ hSz1Le hDstLe
    have hC01 := calcMemoryGasCost_mono hSz1Ge
    have hC12 := calcMemoryGasCost_mono hSz2Ge
    have hC2M := calcMemoryGasCost_mono hSz2Le
    let e1 := memoryExpansionCost s.world.mem.activeSize (32 * (i + 1)) 32
    let e2 := memoryExpansionCost mem1.activeSize (32 * (tape.length + 1)) 32
    have hExpSum : e1 + e2 = calcMemoryGasCost mem2.activeSize - calcMemoryGasCost s.world.mem.activeSize := by
      dsimp only [e1, e2, memoryExpansionCost, mem1, mem2, EvmMem.loadWord, EvmMem.storeWord]
      omega
    let g1 := s.gasRem - 3
    let g2 := g1 - 3
    let g3 := g2 - (3 + e1)
    let g4 := g3 - 3
    let g5 := g4 - 8
    let g6 := g5 - 3
    let g7 := g6 - (3 + e2)
    let s1 : CancunState := { world := { s.world with stack := [p251Word] }, gasRem := g1, pc := pre.length + 33 }
    let s2 : CancunState := { world := { s.world with stack := [BitVec.ofNat 256 (32 * (i + 1)), p251Word] }, gasRem := g2, pc := pre.length + 66 }
    let s3 : CancunState := { world := { s.world with stack := [wi, p251Word], mem := mem1 }, gasRem := g3, pc := pre.length + 67 }
    let s4 : CancunState := { world := { s.world with stack := [wk, wi, p251Word], mem := mem1 }, gasRem := g4, pc := pre.length + 100 }
    let s5 : CancunState := { world := { s.world with stack := [wRes], mem := mem1 }, gasRem := g5, pc := pre.length + 101 }
    let s6 : CancunState := { world := { s.world with stack := [BitVec.ofNat 256 (32 * (tape.length + 1)), wRes], mem := mem1 }, gasRem := g6, pc := pre.length + 134 }
    let s7 : CancunState := { world := { s.world with stack := [], mem := mem2 }, gasRem := g7, pc := pre.length + 135 }
    have hSt1 : jauneCancunStep s = .next s1 := by
      apply evm_step_push32 pre _ _ s (by simpa [compileVOpP251Bytes, List.append_assoc] using hCode) hPc (by rw [hStk]; decide) (by omega)
    have hSt2 : jauneCancunStep s1 = .next s2 := by
      have hRaw := evm_step_push32 (pre ++ emitPush32 p251Word) _ _ s1
        (by simpa [s1, compileVOpP251Bytes, List.append_assoc] using hCode) (by simp [s1, emitPush32_length]) (by decide) (by omega)
      simpa [s1, s2, emitPush32_length, gasVeryLow, g2, Nat.add_assoc] using hRaw
    have hSt3 : jauneCancunStep s2 = .next s3 := by
      unfold jauneCancunStep
      rw [evm_step_simple (pre ++ emitPush32 p251Word ++ emitPush32 (BitVec.ofNat 256 (32 * (i + 1)))) _ 0x51 s2
        (by simpa [s2, compileVOpP251Bytes, List.append_assoc] using hCode) (by simp [s2, emitPush32_length]; omega)]
      dsimp only [decodeCancunAt, List.getD, cancunApplyOp, s2, gasVeryLow]
      rw [hiToNat]
      have hG : 3 + e1 ≤ g2 := by omega
      simp only [decide_eq_true hG, ↓reduceIte, EvmMem.loadWord, hWires i, s3, mem1, wi, vi, g3, e1]
    have hSt4 : jauneCancunStep s3 = .next s4 := by
      have hRaw := evm_step_push32 (pre ++ emitPush32 p251Word ++ emitPush32 (BitVec.ofNat 256 (32 * (i + 1))) ++ [0x51]) _ _ s3
        (by simpa [s3, compileVOpP251Bytes, List.append_assoc] using hCode) (by simp [s3, emitPush32_length]; omega) (by decide) (by omega)
      simpa [s3, s4, emitPush32_length, gasVeryLow, g4, Nat.add_assoc] using hRaw
    have hSt5 : jauneCancunStep s4 = .next s5 := by
      unfold jauneCancunStep
      rw [evm_step_simple (pre ++ emitPush32 p251Word ++ emitPush32 (BitVec.ofNat 256 (32 * (i + 1))) ++ [0x51] ++ emitPush32 wk) _ 0x09 s4
        (by simpa [s4, compileVOpP251Bytes, List.append_assoc] using hCode) (by simp [s4, emitPush32_length]; omega)]
      dsimp only [decodeCancunAt, List.getD, cancunApplyOp, s4, gasMid]
      rw [hScaleMod]
      have hG : 8 ≤ g4 := by omega
      simp only [decide_eq_true hG, ↓reduceIte, s5, g5]
    have hSt6 : jauneCancunStep s5 = .next s6 := by
      have hRaw := evm_step_push32 (pre ++ emitPush32 p251Word ++ emitPush32 (BitVec.ofNat 256 (32 * (i + 1))) ++ [0x51] ++ emitPush32 wk ++ [0x09]) _ _ s5
        (by simpa [s5, compileVOpP251Bytes, List.append_assoc] using hCode) (by simp [s5, emitPush32_length]; omega) (by decide) (by omega)
      simpa [s5, s6, emitPush32_length, gasVeryLow, g6, Nat.add_assoc] using hRaw
    have hSt7 : jauneCancunStep s6 = .next s7 := by
      unfold jauneCancunStep
      rw [evm_step_simple (pre ++ emitPush32 p251Word ++ emitPush32 (BitVec.ofNat 256 (32 * (i + 1))) ++ [0x51] ++ emitPush32 wk ++ [0x09] ++ emitPush32 (BitVec.ofNat 256 (32 * (tape.length + 1)))) _ 0x52 s6
        (by simpa [s6, compileVOpP251Bytes, List.append_assoc] using hCode) (by simp [s6, emitPush32_length]; omega)]
      dsimp only [decodeCancunAt, List.getD, cancunApplyOp, s6, gasVeryLow]
      rw [hDstToNat]
      have hG : 3 + e2 ≤ g6 := by omega
      simp only [decide_eq_true hG, ↓reduceIte, s7, mem2, g7, e2]
    refine ⟨s7, ?_, ?_, rfl, ?_, ?_, ?_⟩
    · simp only [vopP251StepCount, runCancunFuel, hSt1, hSt2, hSt3, hSt4, hSt5, hSt6, hSt7]
    · simp [s7, compileVOpP251Bytes, emitPush32_length]
    · have hInvW := mem_store_tape_inv s.world.mem.bytes tape vRes hSlot0 hWires
      exact ⟨rfl, hCd, hSz2Le, hInvW.1, hInvW.2⟩
    · dsimp only [s7, g7, g6, g5, g4, g3, g2, g1]; omega
    · dsimp only [s7, g7, g6, g5, g4, g3, g2, g1]; omega
  | assertZero i =>
    simp only [vopMaxMemSlot, Nat.max_le] at hSlotBound
    obtain ⟨h0S, hiS⟩ := hSlotBound
    have h0Le : 0 + 32 ≤ 32 * maxSlot := by omega
    have hiLe : 32 * (i + 1) + 32 ≤ 32 * maxSlot := by omega
    have hiToNat : (BitVec.ofNat 256 (32 * (i + 1))).toNat = 32 * (i + 1) := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 32 * (i + 1) < 2 ^ 256)]
    let vi := vTapeGet fp251Ring tape i
    let wi := BitVec.ofNat 256 vi.val
    let acc0 := readWordBE s.world.mem.bytes 0
    let accNew := wi ||| acc0
    let mem1 := (s.world.mem.loadWord 0).2
    let mem2 := (mem1.loadWord (32 * (i + 1))).2
    let mem3 := mem2.storeWord 0 accNew
    have hSz1Ge : s.world.mem.activeSize ≤ mem1.activeSize := memorySizeAfterAccess_ge _ _ _
    have hSz1Le : mem1.activeSize ≤ 32 * maxSlot := memSizeAfter_le_bound _ _ _ hMemLe h0Le
    have hSz2Ge : mem1.activeSize ≤ mem2.activeSize := memorySizeAfterAccess_ge _ _ _
    have hSz2Le : mem2.activeSize ≤ 32 * maxSlot := memSizeAfter_le_bound _ _ _ hSz1Le hiLe
    have hSz3Ge : mem2.activeSize ≤ mem3.activeSize := memorySizeAfterAccess_ge _ _ _
    have hSz3Le : mem3.activeSize ≤ 32 * maxSlot := memSizeAfter_le_bound _ _ _ hSz2Le h0Le
    have hC01 := calcMemoryGasCost_mono hSz1Ge
    have hC12 := calcMemoryGasCost_mono hSz2Ge
    have hC23 := calcMemoryGasCost_mono hSz3Ge
    have hC3M := calcMemoryGasCost_mono hSz3Le
    let e1 := memoryExpansionCost s.world.mem.activeSize 0 32
    let e2 := memoryExpansionCost mem1.activeSize (32 * (i + 1)) 32
    let e3 := memoryExpansionCost mem2.activeSize 0 32
    have hExpSum : e1 + e2 + e3 = calcMemoryGasCost mem3.activeSize - calcMemoryGasCost s.world.mem.activeSize := by
      dsimp only [e1, e2, e3, memoryExpansionCost, mem1, mem2, mem3, EvmMem.loadWord, EvmMem.storeWord]
      omega
    let g1 := s.gasRem - 2
    let g2 := g1 - (3 + e1)
    let g3 := g2 - 3
    let g4 := g3 - (3 + e2)
    let g5 := g4 - 3
    let g6 := g5 - 2
    let g7 := g6 - (3 + e3)
    let s1 : CancunState := { world := { s.world with stack := [0#256] }, gasRem := g1, pc := pre.length + 1 }
    let s2 : CancunState := { world := { s.world with stack := [acc0], mem := mem1 }, gasRem := g2, pc := pre.length + 2 }
    let s3 : CancunState := { world := { s.world with stack := [BitVec.ofNat 256 (32 * (i + 1)), acc0], mem := mem1 }, gasRem := g3, pc := pre.length + 35 }
    let s4 : CancunState := { world := { s.world with stack := [wi, acc0], mem := mem2 }, gasRem := g4, pc := pre.length + 36 }
    let s5 : CancunState := { world := { s.world with stack := [accNew], mem := mem2 }, gasRem := g5, pc := pre.length + 37 }
    let s6 : CancunState := { world := { s.world with stack := [0#256, accNew], mem := mem2 }, gasRem := g6, pc := pre.length + 38 }
    let s7 : CancunState := { world := { s.world with stack := [], mem := mem3 }, gasRem := g7, pc := pre.length + 39 }
    have hSt1 : jauneCancunStep s = .next s1 := by
      unfold jauneCancunStep
      rw [evm_step_simple pre _ 0x5f s (by simpa [compileVOpP251Bytes, List.append_assoc] using hCode) hPc]
      dsimp only [decodeCancunAt, List.getD, cancunApplyOp, gasBase]
      have hG : 2 ≤ s.gasRem := by omega
      simp only [hStk, decide_eq_true (by decide : 0 < maxStackDepth), decide_eq_true hG, ↓reduceIte, s1, g1]
    have hSt2 : jauneCancunStep s1 = .next s2 := by
      unfold jauneCancunStep
      rw [evm_step_simple (pre ++ [0x5f]) _ 0x51 s1
        (by simpa [s1, compileVOpP251Bytes, List.append_assoc] using hCode) (by simp [s1])]
      dsimp only [decodeCancunAt, List.getD, cancunApplyOp, s1, gasVeryLow]
      have hG : 3 + e1 ≤ g1 := by omega
      simp only [decide_eq_true hG, ↓reduceIte, EvmMem.loadWord, s2, mem1, acc0, g2, e1, BitVec.toNat_ofNat]
    have hSt3 : jauneCancunStep s2 = .next s3 := by
      have hRaw := evm_step_push32 (pre ++ [0x5f, 0x51]) _ _ s2
        (by simpa [s2, compileVOpP251Bytes, List.append_assoc] using hCode) (by simp [s2]) (by decide) (by omega)
      simpa [s2, s3, emitPush32_length, gasVeryLow, g3, Nat.add_assoc] using hRaw
    have hSt4 : jauneCancunStep s3 = .next s4 := by
      unfold jauneCancunStep
      rw [evm_step_simple (pre ++ [0x5f, 0x51] ++ emitPush32 (BitVec.ofNat 256 (32 * (i + 1)))) _ 0x51 s3
        (by simpa [s3, compileVOpP251Bytes, List.append_assoc] using hCode) (by simp [s3, emitPush32_length]; omega)]
      dsimp only [decodeCancunAt, List.getD, cancunApplyOp, s3, gasVeryLow]
      rw [hiToNat]
      have hG : 3 + e2 ≤ g3 := by omega
      simp only [decide_eq_true hG, ↓reduceIte, EvmMem.loadWord, mem1, hWires i, s4, mem2, wi, vi, g4, e2]
    have hSt5 : jauneCancunStep s4 = .next s5 := by
      unfold jauneCancunStep
      rw [evm_step_simple (pre ++ [0x5f, 0x51] ++ emitPush32 (BitVec.ofNat 256 (32 * (i + 1))) ++ [0x51]) _ 0x17 s4
        (by simpa [s4, compileVOpP251Bytes, List.append_assoc] using hCode) (by simp [s4, emitPush32_length]; omega)]
      dsimp only [decodeCancunAt, List.getD, cancunApplyOp, s4, gasVeryLow]
      have hG : 3 ≤ g4 := by omega
      simp only [decide_eq_true hG, ↓reduceIte, s5, accNew, g5]
    have hSt6 : jauneCancunStep s5 = .next s6 := by
      unfold jauneCancunStep
      rw [evm_step_simple (pre ++ [0x5f, 0x51] ++ emitPush32 (BitVec.ofNat 256 (32 * (i + 1))) ++ [0x51, 0x17]) _ 0x5f s5
        (by simpa [s5, compileVOpP251Bytes, List.append_assoc] using hCode) (by simp [s5, emitPush32_length]; omega)]
      dsimp only [decodeCancunAt, List.getD, cancunApplyOp, s5, gasBase]
      have hG : 2 ≤ g5 := by omega
      simp only [decide_eq_true (by decide : 1 < maxStackDepth), decide_eq_true hG, ↓reduceIte, s6, g6]
    have hSt7 : jauneCancunStep s6 = .next s7 := by
      unfold jauneCancunStep
      rw [evm_step_simple (pre ++ [0x5f, 0x51] ++ emitPush32 (BitVec.ofNat 256 (32 * (i + 1))) ++ [0x51, 0x17, 0x5f]) _ 0x52 s6
        (by simpa [s6, compileVOpP251Bytes, List.append_assoc] using hCode) (by simp [s6, emitPush32_length]; omega)]
      dsimp only [decodeCancunAt, List.getD, cancunApplyOp, s6, gasVeryLow]
      have hG : 3 + e3 ≤ g6 := by omega
      simp only [decide_eq_true hG, ↓reduceIte, s7, mem3, g7, e3, BitVec.toNat_ofNat]
    have hWiZero : (wi == 0#256) = decide (vi = fp251Ring.zero) := by
      have hViLt : vi.val < 2 ^ 256 := Nat.lt_trans vi.lt p251_lt_word
      cases hZ : decide (vi = fp251Ring.zero) with
      | true =>
        have hEq : vi = fp251Ring.zero := of_decide_eq_true hZ
        have hVal : vi.val = 0 := by rw [hEq]; rfl
        simp [wi, hVal]
      | false =>
        have hNe : vi ≠ fp251Ring.zero := of_decide_eq_false hZ
        apply beq_eq_false_iff_ne.mpr
        intro hW0
        apply hNe
        apply ModRing.mk_eq
        have hNat := congrArg BitVec.toNat hW0
        simpa [wi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hViLt] using hNat
    refine ⟨s7, ?_, ?_, rfl, ?_, ?_, ?_⟩
    · simp only [vopP251StepCount, runCancunFuel, hSt1, hSt2, hSt3, hSt4, hSt5, hSt6, hSt7]
    · simp [s7, compileVOpP251Bytes, emitPush32_length]
    · refine ⟨rfl, hCd, hSz3Le, ?_, ?_⟩
      · dsimp only [s7, mem3, EvmMem.storeWord, mem2, mem1, EvmMem.loadWord]
        rw [readWordBE_writeWordBE_eq, bitvec_or_eq_zero_iff, hWiZero, hSlot0, Bool.and_comm]
      · intro k
        dsimp only [s7, mem3, EvmMem.storeWord, mem2, mem1, EvmMem.loadWord]
        rw [readWordBE_writeWordBE_disjoint s.world.mem.bytes 0 (32 * (k + 1)) accNew (Or.inr (by omega))]
        exact hWires k
    · dsimp only [s7, g7, g6, g5, g4, g3, g2, g1]; omega
    · dsimp only [s7, g7, g6, g5, g4, g3, g2, g1]; omega

private theorem exec_vprog_p251_body (inputs : List Fp251) (maxSlot : Nat)
    (hMaxLt : 32 * maxSlot < 2 ^ 256) :
    (ops : List (VOp Fp251)) → (tape : List Fp251) → (ok : Bool) →
    (pre post : List UInt8) → (s : CancunState) →
    p251SidecarInv inputs tape ok maxSlot s →
    s.world.code = pre ++ compileVProgP251Body tape.length ops ++ post →
    s.pc = pre.length →
    vprogMaxMemSlotAux tape.length ops ≤ maxSlot →
    (∀ op ∈ ops, match op with | .loadInput i => 32 * i < 2 ^ 256 | _ => True) →
    calcMemoryGasCost (32 * maxSlot) - calcMemoryGasCost s.world.mem.activeSize + 45 * ops.length ≤ s.gasRem →
    let (tape', ok') := ops.foldl (evalVOp fp251Ring inputs) (tape, ok)
    ∃ s',
      runCancunFuel (vprogP251StepCount ops) s = .next s' ∧
      s'.pc = pre.length + (compileVProgP251Body tape.length ops).length ∧
      p251SidecarInv inputs tape' ok' maxSlot s'
  | [], tape, ok, pre, _, s, hInv, _, hPc, _, _, _ =>
    ⟨s, rfl, by simpa using hPc, hInv⟩
  | op :: rest, tape, ok, pre, post, s, hInv, hCode, hPc, hSlotB, hInAddrs, hGas => by
    simp only [vprogMaxMemSlotAux, Nat.max_le] at hSlotB
    obtain ⟨hOpSlot, hRestSlot⟩ := hSlotB
    have hCode1 : s.world.code = pre ++ compileVOpP251Bytes tape.length op ++
        (compileVProgP251Body (vopNextDst tape.length op) rest ++ post) := by
      simpa [compileVProgP251Body, List.append_assoc] using hCode
    have hGas1 : calcMemoryGasCost (32 * maxSlot) - calcMemoryGasCost s.world.mem.activeSize + 45 ≤ s.gasRem := by
      simp only [List.length_cons] at hGas; omega
    obtain ⟨s₁, hRun1, hPc1, hCodeEq1, hInv1, hGasRem1, hSpent1⟩ :=
      exec_single_vop_p251 inputs tape ok op pre
        (compileVProgP251Body (vopNextDst tape.length op) rest ++ post)
        maxSlot s hInv hCode1 hPc hOpSlot hMaxLt (hInAddrs op (.head _)) hGas1
    let r₁ := evalVOp fp251Ring inputs (tape, ok) op
    have hLen₁ : r₁.1.length = vopNextDst tape.length op := by
      cases op <;> simp [r₁, evalVOp, vopNextDst]
    have hCodeRest : s₁.world.code = (pre ++ compileVOpP251Bytes tape.length op) ++
        compileVProgP251Body r₁.1.length rest ++ post := by
      rw [hCodeEq1, hLen₁]
      simpa [compileVProgP251Body, List.append_assoc] using hCode
    have hPcRest : s₁.pc = (pre ++ compileVOpP251Bytes tape.length op).length := by
      simp [hPc1]
    have hGasRest : calcMemoryGasCost (32 * maxSlot) - calcMemoryGasCost s₁.world.mem.activeSize +
        45 * rest.length ≤ s₁.gasRem := by
      have hMono : calcMemoryGasCost s.world.mem.activeSize ≤ calcMemoryGasCost s₁.world.mem.activeSize := by
        -- Compare against bound using hSpent1 and hGas
        have hB1 : calcMemoryGasCost s.world.mem.activeSize ≤ calcMemoryGasCost (32 * maxSlot) :=
          calcMemoryGasCost_mono hInv.2.2.1
        have hB2 : calcMemoryGasCost s₁.world.mem.activeSize ≤ calcMemoryGasCost (32 * maxSlot) :=
          calcMemoryGasCost_mono hInv1.2.2.1
        omega
      have hB1 : calcMemoryGasCost s.world.mem.activeSize ≤ calcMemoryGasCost (32 * maxSlot) :=
        calcMemoryGasCost_mono hInv.2.2.1
      have hB2 : calcMemoryGasCost s₁.world.mem.activeSize ≤ calcMemoryGasCost (32 * maxSlot) :=
        calcMemoryGasCost_mono hInv1.2.2.1
      simp only [List.length_cons] at hGas
      omega
    obtain ⟨s₂, hRun2, hPc2, hInv2⟩ :=
      exec_vprog_p251_body inputs maxSlot hMaxLt rest r₁.1 r₁.2
        (pre ++ compileVOpP251Bytes tape.length op) post s₁
        hInv1 hCodeRest hPcRest (hLen₁.symm ▸ hRestSlot)
        (fun o ho => hInAddrs o (.tail _ ho)) hGasRest
    refine ⟨s₂, ?_, ?_, hInv2⟩
    · dsimp only [vprogP251StepCount]
      rw [runCancunFuel_add (vopP251StepCount op) (vprogP251StepCount rest) s s₁ hRun1]
      exact hRun2
    · simp only [compileVProgP251Body, List.length_append, hLen₁] at hPc2 ⊢
      omega

/-- **Theorem 1 — 8-Gas `MULMOD` `p251 = 2^251 - 9` Authenticated-Input GKR Sidecar Soundness
(`p251_mulmod_sidecar_sound`):**
For any `prog : List (VOp Fp251)` satisfying `VProgP251AddrValid prog` and any calldata-authenticated
inputs `inputs : List Fp251`, executing the compiled Cancun bytecode `compileVProgP251Bytes prog`
on `jauneCancunMachine` (using 8-gas `MULMOD` `0x09` and `ADDMOD` `0x08` with exact Cancun quadratic
memory-expansion gas) agrees **identically** with `Aurora.Core.Syntax.evalVProg fp251Ring inputs prog`:
- every wire `k` in EVM memory slot `32 * (k + 1)` equals `(vTapeGet fp251Ring tape k).val`, and
- the accumulated error flag at memory slot `0` is zero **iff** `ok = true`. -/
theorem p251_mulmod_sidecar_sound (inputs : List Fp251) (prog : List (VOp Fp251))
    (gas : Nat)
    (hAddr : VProgP251AddrValid prog)
    (hGas : p251GasBudget prog ≤ gas) :
    let (tape, ok) := evalVProg fp251Ring inputs prog
    ∃ sFinal : CancunState,
      runCancunFuel (vprogP251StepCount prog) (initP251CancunState inputs prog gas) = .next sFinal ∧
      (readWordBE sFinal.world.mem.bytes 0 == 0#256) = ok ∧
      (∀ k, readWordBE sFinal.world.mem.bytes (32 * (k + 1)) =
        BitVec.ofNat 256 (vTapeGet fp251Ring tape k).val) := by
  have hInitInv : p251SidecarInv inputs [] true (vprogMaxMemSlot prog)
      (initP251CancunState inputs prog gas) := by
    refine ⟨rfl, rfl, Nat.zero_le _, ?_, ?_⟩
    · have hZ : readWordBE (fun _ => 0) 0 = 0#256 := by
        unfold readWordBE
        have hB : readBytesBE (fun _ => 0) 0 32 = 0 := by
          apply readBytesBE_nat_eq _ 32 0 0 (by decide); intro j _; simp
        rw [hB]; rfl
      simp [initP251CancunState, EvmMem.empty, hZ]
    · intro k
      have hZ : readWordBE (fun _ => 0) (32 * (k + 1)) = 0#256 := by
        unfold readWordBE
        have hB : readBytesBE (fun _ => 0) (32 * (k + 1)) 32 = 0 := by
          apply readBytesBE_nat_eq _ 32 (32 * (k + 1)) 0 (by decide); intro j _; simp
        rw [hB]; rfl
      simp [initP251CancunState, EvmMem.empty, hZ, vTapeGet, fp251Ring, ModRing.ringModel, ModRing.zero]
  have hGas0 : calcMemoryGasCost (32 * vprogMaxMemSlot prog) -
      calcMemoryGasCost (initP251CancunState inputs prog gas).world.mem.activeSize + 45 * prog.length ≤
      (initP251CancunState inputs prog gas).gasRem := by
    have hZ0 : calcMemoryGasCost 0 = 0 := by decide
    simpa [initP251CancunState, EvmMem.empty, hZ0, p251GasBudget] using hGas
  obtain ⟨sFinal, hRun, _, hInvEnd⟩ :=
    exec_vprog_p251_body inputs (vprogMaxMemSlot prog) hAddr.1 prog [] true [] []
      (initP251CancunState inputs prog gas) hInitInv
      (by simp [initP251CancunState, compileVProgP251Bytes]) rfl (Nat.le_refl _) hAddr.2 hGas0
  exact ⟨sFinal, hRun, hInvEnd.2.2.2.1, hInvEnd.2.2.2.2⟩

/-! ## 7. Theorem 2: `Mode B` `RotateStmt` (`SLOAD → KECCAK256 → verifyReceipt → SSTORE`) Soundness & Chaining -/

/-- The era and roots a Dregg portal pins in persistent EVM storage (`Dreggference/Evm/VaultRefine.lean:310`). -/
structure PortalRoots where
  era       : EvmWord
  stateRoot : EvmWord
  gapRoot   : EvmWord
  wheelRoot : EvmWord
  deriving DecidableEq, Repr, Inhabited

/-- What a spine rotation claims beyond its starting roots (`Dreggference/Evm/VaultRefine.lean:318`). -/
structure RotateNext where
  next         : PortalRoots
  batchDaRoot  : EvmWord
  outboxRoot   : EvmWord
  reserveDelta : EvmWord
  deriving DecidableEq, Repr, Inhabited

/-- The statement `DreggPortal.rotateSpineTip` packs in order (`Dreggference/Evm/VaultRefine.lean:326`). -/
structure RotateStmt where
  scope : EvmWord
  vk    : EvmWord
  prev  : PortalRoots
  step  : RotateNext
  deriving DecidableEq, Repr, Inhabited

/-- Persistent storage slot indices for the 4 pinned portal roots. -/
@[expose] def slotEra       : EvmWord := 0#256
@[expose] def slotStateRoot : EvmWord := 1#256
@[expose] def slotGapRoot   : EvmWord := 2#256
@[expose] def slotWheelRoot : EvmWord := 3#256

/-- Project the 4 pinned `PortalRoots` from persistent EVM storage. -/
@[expose] def readPortalRoots (st : EvmWord → EvmWord) : PortalRoots where
  era       := st slotEra
  stateRoot := st slotStateRoot
  gapRoot   := st slotGapRoot
  wheelRoot := st slotWheelRoot

/-- Canonical 416-byte (`13 × 32` bytes) big-endian serialization of `RotateStmt` matching the
exact EVM memory buffer `[0x00 .. 0x1a0)` hashed by `KECCAK256` inside `portalRotateCode`. -/
@[expose] def encodeRotateStmtBytes (stmt : RotateStmt) : List UInt8 :=
  wordToBytes32BE stmt.scope ++
  wordToBytes32BE stmt.vk ++
  wordToBytes32BE stmt.prev.era ++
  wordToBytes32BE stmt.prev.stateRoot ++
  wordToBytes32BE stmt.prev.gapRoot ++
  wordToBytes32BE stmt.prev.wheelRoot ++
  wordToBytes32BE stmt.step.next.era ++
  wordToBytes32BE stmt.step.next.stateRoot ++
  wordToBytes32BE stmt.step.next.gapRoot ++
  wordToBytes32BE stmt.step.next.wheelRoot ++
  wordToBytes32BE stmt.step.batchDaRoot ++
  wordToBytes32BE stmt.step.outboxRoot ++
  wordToBytes32BE stmt.step.reserveDelta

/-- Concrete EVM `KECCAK256` digest of `RotateStmt`. -/
@[expose] def portalStmtDigest (stmt : RotateStmt) : EvmWord :=
  keccakSlice (encodeRotateStmtBytes stmt)

/-- Encode `rotateSpineTip` calldata (`288` bytes = `9 × 32` words):
7 words of `step : RotateNext`, followed by `attestedDigest` at `0xe0`, and `verifyOk` (`1`/`0`)
at `0x100`. -/
@[expose] def encodePortalCalldata (step : RotateNext)
    (attestedDigest : EvmWord) (verifyOk : Bool) : List UInt8 :=
  wordToBytes32BE step.next.era ++
  wordToBytes32BE step.next.stateRoot ++
  wordToBytes32BE step.next.gapRoot ++
  wordToBytes32BE step.next.wheelRoot ++
  wordToBytes32BE step.batchDaRoot ++
  wordToBytes32BE step.outboxRoot ++
  wordToBytes32BE step.reserveDelta ++
  wordToBytes32BE attestedDigest ++
  wordToBytes32BE (boolToWord verifyOk)

/-- Fixed bytecode body of `portalRotateCode` after the two 33-byte `PUSH32` immediates (`scope`, `vk`)
and their two `MSTORE`s (`0x00`, `0x20`). Total prefix before this tail = `71` bytes. -/
@[expose] def portalRotateTail : List UInt8 :=
  -- [71..94]: SLOAD slots 0, 1, 2, 3 -> MSTORE at 0x40, 0x60, 0x80, 0xa0 (23 bytes)
  [0x5f, 0x54, 0x60, 0x40, 0x52,
   0x60, 0x01, 0x54, 0x60, 0x60, 0x52,
   0x60, 0x02, 0x54, 0x60, 0x80, 0x52,
   0x60, 0x03, 0x54, 0x60, 0xa0, 0x52] ++
  -- [94..100]: CALLDATACOPY dst=0xc0, src=0x00, sz=0xe0 (6 bytes)
  [0x60, 0xe0, 0x5f, 0x60, 0xc0, 0x37] ++
  -- [100..108]: guard1 := !(next.era < cur.era) (8 bytes)
  [0x60, 0x40, 0x51, 0x60, 0xc0, 0x51, 0x10, 0x15] ++
  -- [108..114]: guard2 := (next.stateRoot != 0); AND (6 bytes)
  [0x60, 0xe0, 0x51, 0x15, 0x15, 0x16] ++
  -- [114..124]: guard3 := (KECCAK256(0, 0x1a0) == CALLDATALOAD(0xe0)); AND (10 bytes)
  [0x61, 0x01, 0xa0, 0x5f, 0x20, 0x60, 0xe0, 0x35, 0x14, 0x16] ++
  -- [124..132]: guard4 := (CALLDATALOAD(0x100) == 1); AND (8 bytes)
  [0x61, 0x01, 0x00, 0x35, 0x60, 0x01, 0x14, 0x16] ++
  -- [132..135]: JUMPI to commit target 138 (0x8a) (3 bytes)
  [0x60, 0x8a, 0x57] ++
  -- [135..138]: revert path: PUSH0; PUSH0; REVERT (3 bytes)
  [0x5f, 0x5f, 0xfd] ++
  -- [138..167]: commit path: JUMPDEST; 4x (MLOAD -> SSTORE); STOP (29 bytes)
  [0x5b,
   0x60, 0xc0, 0x51, 0x5f, 0x55,
   0x60, 0xe0, 0x51, 0x60, 0x01, 0x55,
   0x61, 0x01, 0x00, 0x51, 0x60, 0x02, 0x55,
   0x61, 0x01, 0x20, 0x51, 0x60, 0x03, 0x55,
   0x00]

/-- Authoritative Cancun EVM bytecode for `DreggPortal.rotateSpineTip` (`167` bytes):
packs `(scope, vk, SLOAD 0..3, CALLDATACOPY 0..0xe0)` into `[0x00..0x1a0)`, hashes with `KECCAK256`,
verifies `(cur.era ≤ next.era) ∧ (next.stateRoot ≠ 0) ∧ (stmtHash == attestedDigest) ∧ (verifyOk == 1)`,
reverts with zero storage mutations on failure, and commits 4 `SSTORE`s on success. -/
@[expose] def portalRotateCode (scope vk : EvmWord) : List UInt8 :=
  emitPush32 scope ++ [0x5f, 0x52] ++
  emitPush32 vk ++ [0x60, 0x20, 0x52] ++
  portalRotateTail

/-- Fixed `JUMPDEST` offset of the `SSTORE` commit block inside `portalRotateCode`. -/
@[expose] def portalCommitJumpDest : Nat := 138

private theorem portalRotateCode_length (scope vk : EvmWord) :
    (portalRotateCode scope vk).length = 165 := by
  simp [portalRotateCode, emitPush32_length, portalRotateTail]

private theorem portalRotateCode_jumpDest_valid (scope vk : EvmWord) :
    isValidJumpDest (portalRotateCode scope vk) portalCommitJumpDest = true := by
  have hLen : (portalRotateCode scope vk).length = 165 := portalRotateCode_length scope vk
  unfold isValidJumpDest portalCommitJumpDest
  rw [hLen]
  -- Step past PUSH32 scope (pos 0 -> 33), PUSH0 (33 -> 34), MSTORE (34 -> 35),
  -- PUSH32 vk (35 -> 68), PUSH1 0x20 (68 -> 70), MSTORE (70 -> 71),
  -- after which every byte is a literal byte of `portalRotateTail`!
  have hAt : ∀ i, i < portalRotateTail.length →
      (portalRotateCode scope vk).getD (71 + i) 0 = portalRotateTail.getD i 0 := by
    intro i hi
    have hPreLen : (emitPush32 scope ++ [0x5f, 0x52] ++ emitPush32 vk ++ [0x60, 0x20, 0x52]).length = 71 := by
      simp [emitPush32_length]
    have hEq : portalRotateCode scope vk =
        (emitPush32 scope ++ [0x5f, 0x52] ++ emitPush32 vk ++ [0x60, 0x20, 0x52]) ++ portalRotateTail := by
      simp [portalRotateCode, List.append_assoc]
    rw [hEq, ← hPreLen]
    have := list_getD_append_mid (emitPush32 scope ++ [0x5f, 0x52] ++ emitPush32 vk ++ [0x60, 0x20, 0x52])
      portalRotateTail [] i hi
    simpa using this
  have hB0 : (portalRotateCode scope vk).getD 0 0 = 0x7f := by
    simp [portalRotateCode, emitPush32]
  have hB33 : (portalRotateCode scope vk).getD 33 0 = 0x5f := by
    have := list_getD_append_mid (emitPush32 scope) [0x5f, 0x52]
      (emitPush32 vk ++ [0x60, 0x20, 0x52] ++ portalRotateTail) 0 (by decide)
    simpa [portalRotateCode, emitPush32_length, List.append_assoc] using this
  have hB34 : (portalRotateCode scope vk).getD 34 0 = 0x52 := by
    have := list_getD_append_mid (emitPush32 scope) [0x5f, 0x52]
      (emitPush32 vk ++ [0x60, 0x20, 0x52] ++ portalRotateTail) 1 (by decide)
    simpa [portalRotateCode, emitPush32_length, List.append_assoc] using this
  have hB35 : (portalRotateCode scope vk).getD 35 0 = 0x7f := by
    have := list_getD_append_mid (emitPush32 scope ++ [0x5f, 0x52]) (emitPush32 vk)
      ([0x60, 0x20, 0x52] ++ portalRotateTail) 0 (by simp [emitPush32_length])
    simpa [portalRotateCode, emitPush32, emitPush32_length, List.append_assoc] using this
  have hB68 : (portalRotateCode scope vk).getD 68 0 = 0x60 := by
    have := list_getD_append_mid (emitPush32 scope ++ [0x5f, 0x52] ++ emitPush32 vk) [0x60, 0x20, 0x52]
      portalRotateTail 0 (by decide)
    simpa [portalRotateCode, emitPush32_length, List.append_assoc] using this
  have hB70 : (portalRotateCode scope vk).getD 70 0 = 0x52 := by
    have := list_getD_append_mid (emitPush32 scope ++ [0x5f, 0x52] ++ emitPush32 vk) [0x60, 0x20, 0x52]
      portalRotateTail 2 (by decide)
    simpa [portalRotateCode, emitPush32_length, List.append_assoc] using this
  -- Advance `scanJumpDestsAux` from pos 0 to pos 71 in 6 steps
  have hSkip : scanJumpDestsAux (portalRotateCode scope vk) 138 0 166 =
      scanJumpDestsAux (portalRotateCode scope vk) 138 71 160 := by
    simp only [scanJumpDestsAux, hLen, hB0, hB33, hB34, hB35, hB68, hB70]
    rfl
  rw [hSkip]
  -- From pos 71 onward, `scanJumpDestsAux` depends ONLY on `portalRotateTail`!
  have hTailEq : ∀ fuel pos, 71 ≤ pos →
      scanJumpDestsAux (portalRotateCode scope vk) 138 pos fuel =
      scanJumpDestsAux portalRotateTail 67 (pos - 71) fuel := by
    intro fuel
    induction fuel with
    | zero => intro _ _; rfl
    | succ f ih =>
      intro pos hPos
      simp only [scanJumpDestsAux, hLen, show portalRotateTail.length = 94 by rfl]
      by_cases hOut : 165 ≤ pos
      · have hOut2 : 94 ≤ pos - 71 := by omega
        simp [hOut, hOut2]
      · have hOut2 : ¬ 94 ≤ pos - 71 := by omega
        have hLtTail : pos - 71 < portalRotateTail.length := by
          change pos - 71 < 94; omega
        have hByte := hAt (pos - 71) hLtTail
        rw [show 71 + (pos - 71) = pos by omega] at hByte
        simp only [hOut, hOut2, ↓reduceIte, hByte]
        by_cases hGt : 138 < pos
        · have hGt2 : 67 < pos - 71 := by omega
          simp [hGt, hGt2]
        · have hGt2 : ¬ 67 < pos - 71 := by omega
          simp only [hGt, hGt2, ↓reduceIte]
          by_cases hEq : pos = 138
          · subst hEq; rfl
          · have hEq1 : (pos == 138) = false := beq_eq_false_iff_ne.mpr hEq
            have hEq2 : (pos - 71 == 67) = false := beq_eq_false_iff_ne.mpr (by omega)
            simp only [hEq1, hEq2, Bool.false_eq_true, ↓reduceIte]
            have hNext := ih (pos + if 96 ≤ (portalRotateTail.getD (pos - 71) 0).toNat ∧
                (portalRotateTail.getD (pos - 71) 0).toNat ≤ 127 then
                  1 + ((portalRotateTail.getD (pos - 71) 0).toNat - 95) else 1) (by omega)
            rw [hNext]
            congr 1; omega
  rw [hTailEq 160 71 (Nat.le_refl 71)]
  decide

/-- Initial Cancun EVM state for executing one `DreggPortal.rotateSpineTip` transaction from
persistent storage `st`. -/
@[expose] def initPortalState (scope vk : EvmWord) (st : EvmWord → EvmWord)
    (step : RotateNext) (attestedDigest : EvmWord) (verifyOk : Bool) (gas : Nat) : CancunState where
  world :=
    { stack       := []
      mem         := EvmMem.empty
      storage     := st
      origStorage := st
      warmSlots   := fun _ => false
      tstorage    := fun _ => 0#256
      calldata    := encodePortalCalldata step attestedDigest verifyOk
      code        := portalRotateCode scope vk
      returnData  := []
      reverted    := false
      isStatic    := false }
  gasRem := gas
  pc     := 0

/-- Gas budget sufficient for a full cold `DreggPortal.rotateSpineTip` execution
(4 cold `SLOAD`s + 4 `SSTORE`s + `KECCAK256` over 416 bytes + 416-byte memory expansion + opcodes). -/
@[expose] def portalRotateGasBudget : Nat := 120000

/-- Fuel sufficient to execute `portalRotateCode` to `STOP` or `REVERT`. -/
@[expose] def portalRotateFuel : Nat := 120

private theorem sliceBytes_writeWordBE_chain (scope vk : EvmWord) (cur : PortalRoots) (step : RotateNext)
    (attestedDigest : EvmWord) (verifyOk : Bool) :
    let m0 := EvmMem.empty
    let m1 := m0.storeWord 0 scope
    let m2 := m1.storeWord 32 vk
    let m3 := m2.storeWord 64 cur.era
    let m4 := m3.storeWord 96 cur.stateRoot
    let m5 := m4.storeWord 128 cur.gapRoot
    let m6 := m5.storeWord 160 cur.wheelRoot
    let cd := encodePortalCalldata step attestedDigest verifyOk
    let m7 := m6.copyFrom 192 (fun i => cd.getD i 0) 0 224
    sliceBytes m7.bytes 0 416 = encodeRotateStmtBytes ⟨scope, vk, cur, step⟩ := by
  -- Prove byte-by-byte equality via `List.ext_getElem`!
  dsimp only [EvmMem.storeWord, EvmMem.copyFrom, EvmMem.empty]
  have hLenL : ∀ (r : Nat → UInt8) (off n : Nat), (sliceBytes r off n).length = n := by
    intro r off n
    induction n generalizing off with
    | zero => rfl
    | succ n ih => simp [sliceBytes, ih]
  have hGetSlice : ∀ (r : Nat → UInt8) (off n i : Nat) (hi : i < n),
      (sliceBytes r off n)[i]'(by rw [hLenL]; exact hi) = r (off + i) := by
    intro r off n
    induction n generalizing off with
    | zero => intro i hi; omega
    | succ n ih =>
      intro i hi
      cases i with
      | zero => simp [sliceBytes]
      | succ i' =>
        simp only [sliceBytes, List.getElem_cons_succ]
        rw [ih (off + 1) i' (by omega), show off + 1 + i' = off + (i' + 1) by omega]
  have hLenR : (encodeRotateStmtBytes ⟨scope, vk, cur, step⟩).length = 416 := by
    simp [encodeRotateStmtBytes, wordToBytes32BE_length]
  apply List.ext_getElem (by rw [hLenL, hLenR])
  intro i hi _
  rw [hGetSlice _ 0 416 i (by rw [hLenL] at hi; exact hi), Nat.zero_add]
  have hi416 : i < 416 := by rw [hLenL] at hi; exact hi
  -- Helper for indexing into concatenated 32-byte words
  have hWordGet : ∀ (w : EvmWord) (k : Nat) (hk : k < 32),
      (wordToBytes32BE w)[k]'(by rw [wordToBytes32BE_length]; exact hk) = wordByteBE w k := by
    intro w k hk
    simp [wordToBytes32BE]
  have hCat : ∀ (a b : List UInt8) (idx : Nat) (h : idx < (a ++ b).length),
      (a ++ b)[idx]'h =
        if h1 : idx < a.length then a[idx]'h1
        else b[idx - a.length]'(by simp at h; omega) := by
    intro a b idx h
    split
    · exact List.getElem_append_left ‹_›
    · exact List.getElem_append_right (Nat.le_of_not_lt ‹_›)
  have hCdGet : ∀ k, k < 224 →
      (encodePortalCalldata step attestedDigest verifyOk).getD k 0 =
        (wordToBytes32BE step.next.era ++ wordToBytes32BE step.next.stateRoot ++
         wordToBytes32BE step.next.gapRoot ++ wordToBytes32BE step.next.wheelRoot ++
         wordToBytes32BE step.batchDaRoot ++ wordToBytes32BE step.outboxRoot ++
         wordToBytes32BE step.reserveDelta)[k]'(by simp [wordToBytes32BE_length]; omega) := by
    intro k hk
    have hEqCd : encodePortalCalldata step attestedDigest verifyOk =
        (wordToBytes32BE step.next.era ++ wordToBytes32BE step.next.stateRoot ++
         wordToBytes32BE step.next.gapRoot ++ wordToBytes32BE step.next.wheelRoot ++
         wordToBytes32BE step.batchDaRoot ++ wordToBytes32BE step.outboxRoot ++
         wordToBytes32BE step.reserveDelta) ++
        (wordToBytes32BE attestedDigest ++ wordToBytes32BE (boolToWord verifyOk)) := by
      simp [encodePortalCalldata, List.append_assoc]
    rw [hEqCd, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simp [wordToBytes32BE_length]; omega)]
    rw [List.getElem?_eq_getElem (by simp [wordToBytes32BE_length]; omega)]
    rfl
  by_cases h192 : i < 192
  · have hNotCopy : ¬ (192 ≤ i ∧ i < 192 + 224) := by omega
    simp only [show (224 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
      copyBytes, hNotCopy]
    have hEqR : encodeRotateStmtBytes ⟨scope, vk, cur, step⟩ =
        (wordToBytes32BE scope ++ wordToBytes32BE vk ++ wordToBytes32BE cur.era ++
         wordToBytes32BE cur.stateRoot ++ wordToBytes32BE cur.gapRoot ++ wordToBytes32BE cur.wheelRoot) ++
        (wordToBytes32BE step.next.era ++ wordToBytes32BE step.next.stateRoot ++
         wordToBytes32BE step.next.gapRoot ++ wordToBytes32BE step.next.wheelRoot ++
         wordToBytes32BE step.batchDaRoot ++ wordToBytes32BE step.outboxRoot ++
         wordToBytes32BE step.reserveDelta) := by
      simp [encodeRotateStmtBytes, List.append_assoc]
    have hPreLen : (wordToBytes32BE scope ++ wordToBytes32BE vk ++ wordToBytes32BE cur.era ++
        wordToBytes32BE cur.stateRoot ++ wordToBytes32BE cur.gapRoot ++ wordToBytes32BE cur.wheelRoot).length = 192 := by
      simp [wordToBytes32BE_length]
    conv => rhs; rw [List.getElem_of_eq hEqR, List.getElem_append_left (by rw [hPreLen]; exact h192)]
    by_cases h32 : i < 32
    · simp only [writeWordBE, show ¬(160 ≤ i ∧ i < 192) by omega, show ¬(128 ≤ i ∧ i < 160) by omega,
        show ¬(96 ≤ i ∧ i < 128) by omega, show ¬(64 ≤ i ∧ i < 96) by omega,
        show ¬(32 ≤ i ∧ i < 64) by omega, show (0 ≤ i ∧ i < 32) by omega, ↓reduceIte, Nat.sub_zero]
      simp only [List.append_assoc]
      rw [List.getElem_append_left (by rw [wordToBytes32BE_length]; exact h32), hWordGet]
    · by_cases h64 : i < 64
      · simp only [writeWordBE, show ¬(160 ≤ i ∧ i < 192) by omega, show ¬(128 ≤ i ∧ i < 160) by omega,
          show ¬(96 ≤ i ∧ i < 128) by omega, show ¬(64 ≤ i ∧ i < 96) by omega,
          show (32 ≤ i ∧ i < 64) by omega, ↓reduceIte]
        simp only [List.append_assoc]
        rw [List.getElem_append_right (by rw [wordToBytes32BE_length]; omega)]
        rw [List.getElem_append_left (by simp [wordToBytes32BE_length]; omega)]
        simp [wordToBytes32BE_length, hWordGet]
      · by_cases h96 : i < 96
        · simp only [writeWordBE, show ¬(160 ≤ i ∧ i < 192) by omega, show ¬(128 ≤ i ∧ i < 160) by omega,
            show ¬(96 ≤ i ∧ i < 128) by omega, show (64 ≤ i ∧ i < 96) by omega, ↓reduceIte]
          simp only [List.append_assoc]
          rw [List.getElem_append_right (by rw [wordToBytes32BE_length]; omega)]
          rw [List.getElem_append_right (by simp [wordToBytes32BE_length]; omega)]
          rw [List.getElem_append_left (by simp [wordToBytes32BE_length]; omega)]
          simp [wordToBytes32BE_length, hWordGet, show i - 32 - 32 = i - 64 by omega]
        · by_cases h128 : i < 128
          · simp only [writeWordBE, show ¬(160 ≤ i ∧ i < 192) by omega, show ¬(128 ≤ i ∧ i < 160) by omega,
              show (96 ≤ i ∧ i < 128) by omega, ↓reduceIte]
            simp only [List.append_assoc]
            rw [List.getElem_append_right (by rw [wordToBytes32BE_length]; omega)]
            rw [List.getElem_append_right (by simp [wordToBytes32BE_length]; omega)]
            rw [List.getElem_append_right (by simp [wordToBytes32BE_length]; omega)]
            rw [List.getElem_append_left (by simp [wordToBytes32BE_length]; omega)]
            simp [wordToBytes32BE_length, hWordGet, show i - 32 - 32 - 32 = i - 96 by omega]
          · by_cases h160 : i < 160
            · simp only [writeWordBE, show ¬(160 ≤ i ∧ i < 192) by omega,
                show (128 ≤ i ∧ i < 160) by omega, ↓reduceIte]
              simp only [List.append_assoc]
              rw [List.getElem_append_right (by rw [wordToBytes32BE_length]; omega)]
              rw [List.getElem_append_right (by simp [wordToBytes32BE_length]; omega)]
              rw [List.getElem_append_right (by simp [wordToBytes32BE_length]; omega)]
              rw [List.getElem_append_right (by simp [wordToBytes32BE_length]; omega)]
              rw [List.getElem_append_left (by simp [wordToBytes32BE_length]; omega)]
              simp [wordToBytes32BE_length, hWordGet, show i - 32 - 32 - 32 - 32 = i - 128 by omega]
            · simp only [writeWordBE, show (160 ≤ i ∧ i < 192) by omega, ↓reduceIte]
              simp only [List.append_assoc]
              rw [List.getElem_append_right (by rw [wordToBytes32BE_length]; omega)]
              rw [List.getElem_append_right (by simp [wordToBytes32BE_length]; omega)]
              rw [List.getElem_append_right (by simp [wordToBytes32BE_length]; omega)]
              rw [List.getElem_append_right (by simp [wordToBytes32BE_length]; omega)]
              rw [List.getElem_append_right (by simp [wordToBytes32BE_length]; omega)]
              simp [wordToBytes32BE_length, hWordGet, show i - 32 - 32 - 32 - 32 - 32 = i - 160 by omega]
  · have hInCopy : 192 ≤ i ∧ i < 192 + 224 := by omega
    simp only [show (224 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
      copyBytes, hInCopy, Nat.zero_add]
    rw [hCdGet (i - 192) (by omega)]
    have hEqR : encodeRotateStmtBytes ⟨scope, vk, cur, step⟩ =
        (wordToBytes32BE scope ++ wordToBytes32BE vk ++ wordToBytes32BE cur.era ++
         wordToBytes32BE cur.stateRoot ++ wordToBytes32BE cur.gapRoot ++ wordToBytes32BE cur.wheelRoot) ++
        (wordToBytes32BE step.next.era ++ wordToBytes32BE step.next.stateRoot ++
         wordToBytes32BE step.next.gapRoot ++ wordToBytes32BE step.next.wheelRoot ++
         wordToBytes32BE step.batchDaRoot ++ wordToBytes32BE step.outboxRoot ++
         wordToBytes32BE step.reserveDelta) := by
      simp [encodeRotateStmtBytes, List.append_assoc]
    have hPreLen : (wordToBytes32BE scope ++ wordToBytes32BE vk ++ wordToBytes32BE cur.era ++
        wordToBytes32BE cur.stateRoot ++ wordToBytes32BE cur.gapRoot ++ wordToBytes32BE cur.wheelRoot).length = 192 := by
      simp [wordToBytes32BE_length]
    conv => rhs; rw [List.getElem_of_eq hEqR, List.getElem_append_right (by rw [hPreLen]; omega)]
    simp [hPreLen]

private theorem readWordBE_wordToBytes32BE_in_concat (pre post : List UInt8) (w : EvmWord) :
    readWordBE (fun k => (pre ++ wordToBytes32BE w ++ post).getD k 0) pre.length = w := by
  unfold readWordBE
  have hBytes : readBytesBE (fun k => (pre ++ wordToBytes32BE w ++ post).getD k 0) pre.length 32 = w.toNat := by
    apply readBytesBE_nat_eq _ 32 pre.length w.toNat w.isLt
    intro j hj
    have hAt := list_getD_append_mid pre (wordToBytes32BE w) post j (by rw [wordToBytes32BE_length]; exact hj)
    rw [hAt]
    simp only [wordToBytes32BE, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hj, Option.map_some, Option.getD_some, wordByteBE, uint8_ofNat_toNat_mod]
    have hExp : (31 - j) * 8 = 8 * (32 - 1 - j) := by omega
    rw [hExp]
  rw [hBytes]
  exact BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt w.isLt])

private theorem portalRotate_decode_tail (scope vk : EvmWord) (i : Nat) (hi : i < portalRotateTail.length) :
    decodeCancunAt (portalRotateCode scope vk) (71 + i) = decodeCancunAt portalRotateTail i := by
  have hPreLen : (emitPush32 scope ++ [0x5f, 0x52] ++ emitPush32 vk ++ [0x60, 0x20, 0x52]).length = 71 := by
    simp [emitPush32_length]
  have hEq : portalRotateCode scope vk =
      (emitPush32 scope ++ [0x5f, 0x52] ++ emitPush32 vk ++ [0x60, 0x20, 0x52]) ++ portalRotateTail := by
    simp [portalRotateCode, List.append_assoc]
  rw [hEq]
  have hL1 : ¬ ((emitPush32 scope ++ [0x5f, 0x52] ++ emitPush32 vk ++ [0x60, 0x20, 0x52]) ++ portalRotateTail).length ≤ 71 + i := by
    rw [List.length_append, hPreLen]; omega
  have hL2 : ¬ portalRotateTail.length ≤ i := by omega
  unfold decodeCancunAt
  rw [ite_eq_right hL1, ite_eq_right hL2]
  have hGet : ∀ j, ((emitPush32 scope ++ [0x5f, 0x52] ++ emitPush32 vk ++ [0x60, 0x20, 0x52]) ++ portalRotateTail).getD (71 + j) 0 =
      portalRotateTail.getD j 0 := by
    intro j
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by rw [hPreLen]; omega), hPreLen, show 71 + j - 71 = j by omega]
  rw [hGet i]
  have hRead : ∀ w, readBytesBE
      (fun k => ((emitPush32 scope ++ [0x5f, 0x52] ++ emitPush32 vk ++ [0x60, 0x20, 0x52]) ++ portalRotateTail).getD k 0)
      (71 + i + 1) w =
      readBytesBE (fun k => portalRotateTail.getD k 0) (i + 1) w := by
    intro w
    apply readBytesBE_congr
    intro j _
    rw [show 71 + i + 1 + j = 71 + (i + 1 + j) by omega]
    exact hGet (i + 1 + j)
  simp only [hRead]

/-- **Theorem 2a — `Mode B` Portal Rotation EVM Execution Exact Characterization (`portalRotate_evm_iff`):**
Executing `portalRotateCode scope vk` on `jauneCancunMachine` from persistent storage `st`
(with `cur := readPortalRoots st`), calldata `(step, attestedDigest, verifyOk)`, and
`portalRotateGasBudget ≤ gas` halts cleanly (exit code `0`, `reverted = false`) **if and only if**:
1. `cur.era.toNat ≤ step.next.era.toNat` (monotonic era),
2. `step.next.stateRoot ≠ 0#256` (nonzero next state root),
3. `portalStmtDigest ⟨scope, vk, cur, step⟩ = attestedDigest` (`SLOAD`-sourced `prev` matches the
   `KECCAK256` statement digest), and
4. `verifyOk = true` (receipt verifier accepted).
On acceptance, persistent storage slots `(0, 1, 2, 3)` transition to `step.next` while every other
slot `k ∉ {0, 1, 2, 3}` is preserved; on rejection, `REVERT` halts with exit code `1` and leaves
**every** persistent storage slot untouched! -/
theorem portalRotate_evm_iff (scope vk : EvmWord) (st : EvmWord → EvmWord)
    (step : RotateNext) (attestedDigest : EvmWord) (verifyOk : Bool) (gas : Nat)
    (hGas : portalRotateGasBudget ≤ gas) :
    let cur := readPortalRoots st
    let cond : Bool :=
      decide (cur.era.toNat ≤ step.next.era.toNat) &&
      decide (step.next.stateRoot ≠ 0#256) &&
      (portalStmtDigest ⟨scope, vk, cur, step⟩ == attestedDigest) &&
      verifyOk
    ∃ sFinal : CancunState,
      runCancunFuel portalRotateFuel (initPortalState scope vk st step attestedDigest verifyOk gas) =
        .halted sFinal (if cond then 0 else 1) ∧
      sFinal.world.reverted = !cond ∧
      readPortalRoots sFinal.world.storage = (if cond then step.next else cur) ∧
      (∀ k, k ≠ slotEra → k ≠ slotStateRoot → k ≠ slotGapRoot → k ≠ slotWheelRoot →
        sFinal.world.storage k = st k) := by
  let cur := readPortalRoots st
  let cd := encodePortalCalldata step attestedDigest verifyOk
  -- Construct the exact intermediate memory after packing all 13 words [0x00 .. 0x1a0)
  let m0 := EvmMem.empty
  let m1 := m0.storeWord 0 scope
  let m2 := m1.storeWord 32 vk
  let m3 := m2.storeWord 64 cur.era
  let m4 := m3.storeWord 96 cur.stateRoot
  let m5 := m4.storeWord 128 cur.gapRoot
  let m6 := m5.storeWord 160 cur.wheelRoot
  let m7 := m6.copyFrom 192 (fun i => cd.getD i 0) 0 224
  -- Memory read-back facts on `m7`
  have hM7Size : m7.activeSize = 416 := by decide
  have hM7CurEra : readWordBE m7.bytes 64 = cur.era := by
    have hNotCopy : ∀ j, j < 32 → ¬(192 ≤ 64 + j ∧ 64 + j < 416) := by omega
    have hBytes : readBytesBE m7.bytes 64 32 = readBytesBE m6.bytes 64 32 := by
      apply readBytesBE_congr; intro j hj
      simp [m7, EvmMem.copyFrom, copyBytes, hNotCopy j hj]
    unfold readWordBE; rw [hBytes]
    change readWordBE m6.bytes 64 = cur.era
    simp only [m6, m5, m4, m3, EvmMem.storeWord]
    rw [readWordBE_writeWordBE_disjoint _ 160 64 _ (Or.inl (by omega)),
        readWordBE_writeWordBE_disjoint _ 128 64 _ (Or.inl (by omega)),
        readWordBE_writeWordBE_disjoint _ 96 64 _ (Or.inl (by omega)),
        readWordBE_writeWordBE_eq]
  have hM7WordFromCd : ∀ (k : Nat) (hk : k < 7),
      readWordBE m7.bytes (192 + 32 * k) = readWordBE (fun i => cd.getD i 0) (32 * k) := by
    intro k hk
    unfold readWordBE; congr 1
    apply readBytesBE_congr; intro j hj
    have hIn : 192 ≤ 192 + 32 * k + j ∧ 192 + 32 * k + j < 192 + 224 := by omega
    simp only [m7, EvmMem.copyFrom, show (224 == 0) = false by decide, Bool.false_eq_true,
      ↓reduceIte, copyBytes, hIn, Nat.zero_add, show 192 + 32 * k + j - 192 = 32 * k + j by omega]
  have hCdEra : readWordBE (fun i => cd.getD i 0) 0 = step.next.era := by
    have h := readWordBE_wordToBytes32BE_in_concat []
      (wordToBytes32BE step.next.stateRoot ++ wordToBytes32BE step.next.gapRoot ++
       wordToBytes32BE step.next.wheelRoot ++ wordToBytes32BE step.batchDaRoot ++
       wordToBytes32BE step.outboxRoot ++ wordToBytes32BE step.reserveDelta ++
       wordToBytes32BE attestedDigest ++ wordToBytes32BE (boolToWord verifyOk)) step.next.era
    simpa [cd, encodePortalCalldata, List.append_assoc] using h
  have hCdState : readWordBE (fun i => cd.getD i 0) 32 = step.next.stateRoot := by
    have h := readWordBE_wordToBytes32BE_in_concat (wordToBytes32BE step.next.era)
      (wordToBytes32BE step.next.gapRoot ++
       wordToBytes32BE step.next.wheelRoot ++ wordToBytes32BE step.batchDaRoot ++
       wordToBytes32BE step.outboxRoot ++ wordToBytes32BE step.reserveDelta ++
       wordToBytes32BE attestedDigest ++ wordToBytes32BE (boolToWord verifyOk)) step.next.stateRoot
    simpa [cd, encodePortalCalldata, wordToBytes32BE_length, List.append_assoc] using h
  have hCdGap : readWordBE (fun i => cd.getD i 0) 64 = step.next.gapRoot := by
    have h := readWordBE_wordToBytes32BE_in_concat
      (wordToBytes32BE step.next.era ++ wordToBytes32BE step.next.stateRoot)
      (wordToBytes32BE step.next.wheelRoot ++ wordToBytes32BE step.batchDaRoot ++
       wordToBytes32BE step.outboxRoot ++ wordToBytes32BE step.reserveDelta ++
       wordToBytes32BE attestedDigest ++ wordToBytes32BE (boolToWord verifyOk)) step.next.gapRoot
    simpa [cd, encodePortalCalldata, wordToBytes32BE_length, List.append_assoc] using h
  have hCdWheel : readWordBE (fun i => cd.getD i 0) 96 = step.next.wheelRoot := by
    have h := readWordBE_wordToBytes32BE_in_concat
      (wordToBytes32BE step.next.era ++ wordToBytes32BE step.next.stateRoot ++ wordToBytes32BE step.next.gapRoot)
      (wordToBytes32BE step.batchDaRoot ++ wordToBytes32BE step.outboxRoot ++
       wordToBytes32BE step.reserveDelta ++ wordToBytes32BE attestedDigest ++
       wordToBytes32BE (boolToWord verifyOk)) step.next.wheelRoot
    simpa [cd, encodePortalCalldata, wordToBytes32BE_length, List.append_assoc] using h
  have hCdDigest : readWordBE (fun i => cd.getD i 0) 224 = attestedDigest := by
    have h := readWordBE_wordToBytes32BE_in_concat
      (wordToBytes32BE step.next.era ++ wordToBytes32BE step.next.stateRoot ++
       wordToBytes32BE step.next.gapRoot ++ wordToBytes32BE step.next.wheelRoot ++
       wordToBytes32BE step.batchDaRoot ++ wordToBytes32BE step.outboxRoot ++
       wordToBytes32BE step.reserveDelta)
      (wordToBytes32BE (boolToWord verifyOk)) attestedDigest
    simpa [cd, encodePortalCalldata, wordToBytes32BE_length, List.append_assoc] using h
  have hCdVerify : readWordBE (fun i => cd.getD i 0) 256 = boolToWord verifyOk := by
    have h := readWordBE_wordToBytes32BE_in_concat
      (wordToBytes32BE step.next.era ++ wordToBytes32BE step.next.stateRoot ++
       wordToBytes32BE step.next.gapRoot ++ wordToBytes32BE step.next.wheelRoot ++
       wordToBytes32BE step.batchDaRoot ++ wordToBytes32BE step.outboxRoot ++
       wordToBytes32BE step.reserveDelta ++ wordToBytes32BE attestedDigest)
      [] (boolToWord verifyOk)
    simpa [cd, encodePortalCalldata, wordToBytes32BE_length, List.append_assoc] using h
  have hM7NextEra : readWordBE m7.bytes 192 = step.next.era := by
    simpa using (hM7WordFromCd 0 (by decide)).trans hCdEra
  have hM7NextState : readWordBE m7.bytes 224 = step.next.stateRoot := by
    simpa using (hM7WordFromCd 1 (by decide)).trans hCdState
  have hM7NextGap : readWordBE m7.bytes 256 = step.next.gapRoot := by
    simpa using (hM7WordFromCd 2 (by decide)).trans hCdGap
  have hM7NextWheel : readWordBE m7.bytes 288 = step.next.wheelRoot := by
    simpa using (hM7WordFromCd 3 (by decide)).trans hCdWheel
  have hM7Digest : evmKeccakBytes (sliceBytes m7.bytes 0 416) = portalStmtDigest ⟨scope, vk, cur, step⟩ := by
    unfold portalStmtDigest
    rw [sliceBytes_writeWordBE_chain scope vk cur step attestedDigest verifyOk]
  -- Boolean guard arithmetic identities
  let b1 : Bool := decide (cur.era.toNat ≤ step.next.era.toNat)
  let b2 : Bool := decide (step.next.stateRoot ≠ 0#256)
  let b3 : Bool := (portalStmtDigest ⟨scope, vk, cur, step⟩ == attestedDigest)
  let cond : Bool := b1 && b2 && b3 && verifyOk
  have hG1 : evmIsZero (evmLt step.next.era cur.era) = boolToWord b1 := by
    unfold evmIsZero evmLt boolToWord b1
    by_cases hLe : cur.era.toNat ≤ step.next.era.toNat
    · have hNotLt : ¬ step.next.era.toNat < cur.era.toNat := by omega
      simp [hLe, hNotLt]
    · have hLt : step.next.era.toNat < cur.era.toNat := by omega
      simp [hLe, hLt]
  have hG2 : evmIsZero (evmIsZero step.next.stateRoot) = boolToWord b2 := by
    unfold evmIsZero boolToWord b2
    cases hZ : (step.next.stateRoot == 0#256)
    · have hNe : step.next.stateRoot ≠ 0#256 := beq_eq_false_iff_ne.mp hZ
      simp [hNe]
    · have hEq : step.next.stateRoot = 0#256 := eq_of_beq hZ
      simp [hEq]
  have hG4 : evmEq (1#256) (boolToWord verifyOk) = boolToWord verifyOk := by
    cases verifyOk <;> decide
  have hBoolAnd : ∀ x y : Bool, (boolToWord x &&& boolToWord y) = boolToWord (x && y) := by
    intro x y; cases x <;> cases y <;> decide
  have hEqSym : ∀ x y : EvmWord, (x == y) = (y == x) := by
    intro x y
    cases h : (x == y)
    · have hNe : x ≠ y := beq_eq_false_iff_ne.mp h
      exact (beq_eq_false_iff_ne.mpr (Ne.symm hNe)).symm
    · have hEq : x = y := eq_of_beq h
      subst hEq; simp
  have hCondWord : (boolToWord verifyOk &&& (evmEq attestedDigest (portalStmtDigest ⟨scope, vk, cur, step⟩) &&&
      (boolToWord b2 &&& boolToWord b1))) = boolToWord cond := by
    unfold evmEq
    rw [hEqSym attestedDigest (portalStmtDigest ⟨scope, vk, cur, step⟩)]
    change (boolToWord verifyOk &&& (boolToWord b3 &&& (boolToWord b2 &&& boolToWord b1))) = boolToWord cond
    rw [hBoolAnd, hBoolAnd, hBoolAnd]
    congr 1
    cases b1 <;> cases b2 <;> cases b3 <;> cases verifyOk <;> rfl
  -- Helper lemmas for prefix steps (offsets 0..70)
  have hDec0 : decodeCancunAt (portalRotateCode scope vk) 0 = .push 32 scope := by
    have := decodeCancunAt_push32 [] ([0x5f, 0x52] ++ emitPush32 vk ++ [0x60, 0x20, 0x52] ++ portalRotateTail) scope
    simpa [portalRotateCode, List.append_assoc] using this
  have hDec33 : decodeCancunAt (portalRotateCode scope vk) 33 = .push 0 0#256 := by
    have := decodeCancunAt_byte (emitPush32 scope)
      ([0x52] ++ emitPush32 vk ++ [0x60, 0x20, 0x52] ++ portalRotateTail) 0x5f
    simpa [portalRotateCode, emitPush32_length, List.append_assoc, decodeCancunAt] using this
  have hDec34 : decodeCancunAt (portalRotateCode scope vk) 34 = .mstore := by
    have := decodeCancunAt_byte (emitPush32 scope ++ [0x5f])
      (emitPush32 vk ++ [0x60, 0x20, 0x52] ++ portalRotateTail) 0x52
    simpa [portalRotateCode, emitPush32_length, List.append_assoc, decodeCancunAt] using this
  have hDec35 : decodeCancunAt (portalRotateCode scope vk) 35 = .push 32 vk := by
    have := decodeCancunAt_push32 (emitPush32 scope ++ [0x5f, 0x52]) ([0x60, 0x20, 0x52] ++ portalRotateTail) vk
    simpa [portalRotateCode, emitPush32_length, List.append_assoc] using this
  have hDec68 : decodeCancunAt (portalRotateCode scope vk) 68 = .push 1 32#256 := by
    have := decodeCancunAt_byte (emitPush32 scope ++ [0x5f, 0x52] ++ emitPush32 vk)
      ([0x20, 0x52] ++ portalRotateTail) 0x60
    simpa [portalRotateCode, emitPush32_length, List.append_assoc, decodeCancunAt, readBytesBE] using this
  have hDec70 : decodeCancunAt (portalRotateCode scope vk) 70 = .mstore := by
    have := decodeCancunAt_byte (emitPush32 scope ++ [0x5f, 0x52] ++ emitPush32 vk ++ [0x60, 0x20])
      portalRotateTail 0x52
    simpa [portalRotateCode, emitPush32_length, List.append_assoc, decodeCancunAt] using this
  -- Warm slots after the 4 SLOADs on slots 0, 1, 2, 3
  let ws4 : EvmWord → Bool :=
    warmSlotAdd (warmSlotAdd (warmSlotAdd (warmSlotAdd (fun _ => false) slotEra) slotStateRoot) slotGapRoot) slotWheelRoot
  have hWs0 : ws4 slotEra = true := by decide
  have hWs1 : ws4 slotStateRoot = true := by decide
  have hWs2 : ws4 slotGapRoot = true := by decide
  have hWs3 : ws4 slotWheelRoot = true := by decide
  -- Advance 42 steps from pc = 0 to pc = 134 (right before JUMPI)
  -- Notice every gas cost up to JUMPI is a fixed constant!
  -- Let's evaluate the first 6 steps (pc 0 -> 71) cleanly:
  have hRun6 : runCancunFuel 6 (initPortalState scope vk st step attestedDigest verifyOk gas) =
      .next { world := { (initPortalState scope vk st step attestedDigest verifyOk gas).world with
                mem := m2 }
              gasRem := gas - 23
              pc := 71 } := by
    simp only [runCancunFuel, jauneCancunStep, initPortalState, hDec0, hDec33, hDec34, hDec35,
      hDec68, hDec70, cancunApplyOp, gasBase, gasVeryLow, maxStackDepth,
      memoryExpansionCost, memorySizeAfterAccess, calcMemoryGasCost, ceilDiv, gasMemory,
      EvmMem.storeWord, EvmMem.empty, m2, m1, m0]
    have hG : 120000 ≤ gas := hGas
    repeat (first | rw [decide_eq_true (by omega)] | simp only [↓reduceIte, Nat.sub_sub])
  -- Next 16 steps (pc 71 -> 94): 4x SLOAD + MSTORE
  let wBase := (initPortalState scope vk st step attestedDigest verifyOk gas).world
  let sAt71 : CancunState := { world := { wBase with mem := m2 }, gasRem := gas - 23, pc := 71 }
  let sAt94 : CancunState := { world := { wBase with mem := m6, warmSlots := ws4 }, gasRem := gas - 8456, pc := 94 }
  have hRun16 : runCancunFuel 16 sAt71 = .next sAt94 := by
    have hT := portalRotate_decode_tail scope vk
    have hG : 120000 ≤ gas := hGas
    -- Step through the 16 instructions at offsets 71 + {0,1,2,4,5,7,8,10,11,13,14,16,17,19,20,22}
    simp only [runCancunFuel, jauneCancunStep, sAt71, wBase, initPortalState,
      show (71 : Nat) = 71 + 0 by rfl, hT 0 (by decide),
      show (72 : Nat) = 71 + 1 by rfl, show (73 : Nat) = 71 + 2 by rfl,
      show (75 : Nat) = 71 + 4 by rfl, show (76 : Nat) = 71 + 5 by rfl,
      show (78 : Nat) = 71 + 7 by rfl, show (79 : Nat) = 71 + 8 by rfl,
      show (81 : Nat) = 71 + 10 by rfl, show (82 : Nat) = 71 + 11 by rfl,
      show (84 : Nat) = 71 + 13 by rfl, show (85 : Nat) = 71 + 14 by rfl,
      show (87 : Nat) = 71 + 16 by rfl, show (88 : Nat) = 71 + 17 by rfl,
      show (90 : Nat) = 71 + 19 by rfl, show (91 : Nat) = 71 + 20 by rfl,
      show (93 : Nat) = 71 + 22 by rfl]
    simp only [hT 1 (by decide), hT 2 (by decide), hT 4 (by decide), hT 5 (by decide),
      hT 7 (by decide), hT 8 (by decide), hT 10 (by decide), hT 11 (by decide),
      hT 13 (by decide), hT 14 (by decide), hT 16 (by decide), hT 17 (by decide),
      hT 19 (by decide), hT 20 (by decide), hT 22 (by decide)]
    dsimp only [portalRotateTail, decodeCancunAt, readBytesBE, List.getD, cancunApplyOp,
      sloadGas, gasColdSload, gasWarmStorageRead, gasBase, gasVeryLow, maxStackDepth,
      memoryExpansionCost, memorySizeAfterAccess, calcMemoryGasCost, ceilDiv, gasMemory,
      warmSlotAdd, EvmMem.storeWord, EvmMem.empty, m6, m5, m4, m3, m2, m1, m0, cur, readPortalRoots,
      slotEra, slotStateRoot, slotGapRoot, slotWheelRoot, ws4]
    repeat (first | rw [decide_eq_true (by omega)] | simp only [↓reduceIte, Bool.false_eq_true, Nat.sub_sub])
    rfl
  -- Next 4 steps (pc 94 -> 100): CALLDATACOPY dst=0xc0 src=0 sz=0xe0
  let sAt100 : CancunState := { world := { wBase with mem := m7, warmSlots := ws4 }, gasRem := gas - 8510, pc := 100 }
  have hRun4 : runCancunFuel 4 sAt94 = .next sAt100 := by
    have hT := portalRotate_decode_tail scope vk
    have hG : 120000 ≤ gas := hGas
    simp only [runCancunFuel, jauneCancunStep, sAt94,
      show (94 : Nat) = 71 + 23 by rfl, hT 23 (by decide),
      show (96 : Nat) = 71 + 25 by rfl, hT 25 (by decide),
      show (97 : Nat) = 71 + 26 by rfl, hT 26 (by decide),
      show (99 : Nat) = 71 + 28 by rfl, hT 28 (by decide)]
    dsimp only [portalRotateTail, decodeCancunAt, readBytesBE, List.getD, cancunApplyOp,
      gasBase, gasVeryLow, gasCopy, maxStackDepth, memoryExpansionCost, memorySizeAfterAccess,
      calcMemoryGasCost, ceilDiv, gasMemory, EvmMem.copyFrom, EvmMem.storeWord, EvmMem.empty,
      m7, m6, m5, m4, m3, m2, m1, m0, wBase, initPortalState, cd]
    repeat (first | rw [decide_eq_true (by omega)] | simp only [↓reduceIte, Bool.false_eq_true, Nat.sub_sub])
    rfl
  -- Next 24 steps (pc 100 -> 134): compute all 4 guards + PUSH1 0x8a (target 138)
  -- Stack at pc 134 is `[138#256, boolToWord cond]`!
  let sAt134 : CancunState :=
    { world := { wBase with stack := [138#256, boolToWord cond], mem := m7, warmSlots := ws4 }
      gasRem := gas - 8686
      pc := 134 }
  have hRun24 : runCancunFuel 24 sAt100 = .next sAt134 := by
    have hT := portalRotate_decode_tail scope vk
    have hG : 120000 ≤ gas := hGas
    have hMemExp0 : ∀ off sz, off + sz ≤ 416 → memoryExpansionCost m7.activeSize off sz = 0 := by
      intro off sz hLe
      rw [hM7Size]
      unfold memoryExpansionCost memorySizeAfterAccess
      by_cases hz : sz = 0
      · simp [hz]
      · have hz' : (sz == 0) = false := beq_eq_false_iff_ne.mpr hz
        simp only [hz', Bool.false_eq_true, ↓reduceIte]
        have h1 : ceilDiv (off + sz) 32 ≤ ceilDiv 416 32 := ceilDiv_le_of_le hLe
        rw [Nat.max_eq_left h1]
        have hEq : 32 * ceilDiv 416 32 = 416 := by decide
        rw [hEq, Nat.sub_self]
    have hM7Load : ∀ off, off + 32 ≤ 416 → (m7.loadWord off).2 = m7 := by
      intro off hLe
      unfold EvmMem.loadWord
      have hSz : memorySizeAfterAccess m7.activeSize off 32 = m7.activeSize := by
        rw [hM7Size]; unfold memorySizeAfterAccess
        simp only [show (32 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.max_eq_left (ceilDiv_le_of_le hLe)]; decide
      cases m7; simpa using hSz
    have hM7Slice : (m7.readSlice 0 416).2 = m7 := by
      unfold EvmMem.readSlice
      have hSz : memorySizeAfterAccess m7.activeSize 0 416 = m7.activeSize := by
        rw [hM7Size]; decide
      cases m7; simpa using hSz
    simp only [runCancunFuel, jauneCancunStep, sAt100,
      show (100 : Nat) = 71 + 29 by rfl, hT 29 (by decide),
      show (102 : Nat) = 71 + 31 by rfl, hT 31 (by decide),
      show (103 : Nat) = 71 + 32 by rfl, hT 32 (by decide),
      show (105 : Nat) = 71 + 34 by rfl, hT 34 (by decide),
      show (106 : Nat) = 71 + 35 by rfl, hT 35 (by decide),
      show (107 : Nat) = 71 + 36 by rfl, hT 36 (by decide),
      show (108 : Nat) = 71 + 37 by rfl, hT 37 (by decide),
      show (110 : Nat) = 71 + 39 by rfl, hT 39 (by decide),
      show (111 : Nat) = 71 + 40 by rfl, hT 40 (by decide),
      show (112 : Nat) = 71 + 41 by rfl, hT 41 (by decide),
      show (113 : Nat) = 71 + 42 by rfl, hT 42 (by decide),
      show (114 : Nat) = 71 + 43 by rfl, hT 43 (by decide),
      show (117 : Nat) = 71 + 46 by rfl, hT 46 (by decide),
      show (118 : Nat) = 71 + 47 by rfl, hT 47 (by decide),
      show (119 : Nat) = 71 + 48 by rfl, hT 48 (by decide),
      show (121 : Nat) = 71 + 50 by rfl, hT 50 (by decide),
      show (122 : Nat) = 71 + 51 by rfl, hT 51 (by decide),
      show (123 : Nat) = 71 + 52 by rfl, hT 52 (by decide),
      show (124 : Nat) = 71 + 53 by rfl, hT 53 (by decide),
      show (127 : Nat) = 71 + 56 by rfl, hT 56 (by decide),
      show (128 : Nat) = 71 + 57 by rfl, hT 57 (by decide),
      show (130 : Nat) = 71 + 59 by rfl, hT 59 (by decide),
      show (131 : Nat) = 71 + 60 by rfl, hT 60 (by decide),
      show (132 : Nat) = 71 + 61 by rfl, hT 61 (by decide)]
    dsimp only [portalRotateTail, decodeCancunAt, readBytesBE, List.getD, cancunApplyOp,
      gasBase, gasVeryLow, gasKeccak256, gasKeccak256Word, ceilDiv, maxStackDepth,
      wBase, initPortalState]
    simp only [hMemExp0 64 32 (by decide), hMemExp0 192 32 (by decide),
      hMemExp0 224 32 (by decide), hMemExp0 0 416 (by decide),
      hM7Load 64 (by decide), hM7Load 192 (by decide), hM7Load 224 (by decide), hM7Slice,
      EvmMem.loadWord, EvmMem.readSlice, hM7CurEra, hM7NextEra, hM7NextState, hM7Digest,
      hCdDigest, hCdVerify, hG1, hG2, hG4, hCondWord, cd]
    repeat (first | rw [decide_eq_true (by omega)] | simp only [↓reduceIte, Bool.false_eq_true, Nat.sub_sub])
    rfl
  -- Combine the 50 prefix steps (`6 + 16 + 4 + 24 = 50`)
  have hRun50 : runCancunFuel 50 (initPortalState scope vk st step attestedDigest verifyOk gas) = .next sAt134 := by
    have h1 := runCancunFuel_add 6 16 _ _ hRun6
    have h2 := runCancunFuel_add 22 4 _ _ (h1.trans hRun16)
    have h3 := runCancunFuel_add 26 24 _ _ (h2.trans hRun4)
    exact h3.trans hRun24
  have hFuelSplit : portalRotateFuel = 50 + 70 := rfl
  rw [hFuelSplit, runCancunFuel_add 50 70 _ _ hRun50]
  -- Now branch on `cond : Bool` at `JUMPI` (pc = 134)!
  cases hCond : cond with
  | false =>
    -- JUMPI falls through to pc = 135 (`PUSH0; PUSH0; REVERT`) -> `.halted sFinal 1`!
    have hT := portalRotate_decode_tail scope vk
    have hG : 120000 ≤ gas := hGas
    let sRev : CancunState :=
      { world := { wBase with mem := m7, warmSlots := ws4, returnData := [], reverted := true }
        gasRem := gas - 8700
        pc := 137 }
    have hRunRev : runCancunFuel 70 sAt134 = .halted sRev 1 := by
      have h4 : runCancunFuel 4 sAt134 = .halted sRev 1 := by
        simp only [runCancunFuel, jauneCancunStep, sAt134, hCond, boolToWord,
          show (134 : Nat) = 71 + 63 by rfl, hT 63 (by decide),
          show (135 : Nat) = 71 + 64 by rfl, hT 64 (by decide),
          show (136 : Nat) = 71 + 65 by rfl, hT 65 (by decide),
          show (137 : Nat) = 71 + 66 by rfl, hT 66 (by decide)]
        dsimp only [portalRotateTail, decodeCancunAt, readBytesBE, List.getD, cancunApplyOp,
          gasBase, gasHigh, maxStackDepth, memoryExpansionCost, memorySizeAfterAccess,
          EvmMem.readSlice, sliceBytes, wBase, initPortalState]
        repeat (first | rw [decide_eq_true (by omega)] | simp only [↓reduceIte, Bool.false_eq_true, Nat.sub_sub])
        rfl
      -- Since `runCancunFuel 4` already halted, `runCancunFuel (4 + 66)` halts at the exact same state!
      have hLift : ∀ k, runCancunFuel (4 + k) sAt134 = .halted sRev 1 := by
        intro k
        simp only [runCancunFuel, jauneCancunStep, sAt134, hCond, boolToWord,
          show (134 : Nat) = 71 + 63 by rfl, hT 63 (by decide),
          show (135 : Nat) = 71 + 64 by rfl, hT 64 (by decide),
          show (136 : Nat) = 71 + 65 by rfl, hT 65 (by decide),
          show (137 : Nat) = 71 + 66 by rfl, hT 66 (by decide)] at h4 ⊢
        exact h4
      exact hLift 66
    refine ⟨sRev, hRunRev, rfl, rfl, fun _ _ _ _ _ => rfl⟩
  | true =>
    -- JUMPI jumps to `portalCommitJumpDest = 138` (`JUMPDEST`), writes 4 SSTOREs, then `STOP`!
    have hT := portalRotate_decode_tail scope vk
    have hJd : isValidJumpDest (portalRotateCode scope vk) 138 = true :=
      portalRotateCode_jumpDest_valid scope vk
    have hG : 120000 ≤ gas := hGas
    have hMemExp0 : ∀ off, off + 32 ≤ 416 → memoryExpansionCost m7.activeSize off 32 = 0 := by
      intro off hLe; rw [hM7Size]
      unfold memoryExpansionCost memorySizeAfterAccess
      simp only [show (32 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.max_eq_left (ceilDiv_le_of_le hLe)]
      have hEq : 32 * ceilDiv 416 32 = 416 := by decide
      rw [hEq, Nat.sub_self]
    have hM7Load : ∀ off, off + 32 ≤ 416 → (m7.loadWord off).2 = m7 := by
      intro off hLe; unfold EvmMem.loadWord
      have hSz : memorySizeAfterAccess m7.activeSize off 32 = m7.activeSize := by
        rw [hM7Size]; unfold memorySizeAfterAccess
        simp only [show (32 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.max_eq_left (ceilDiv_le_of_le hLe)]; decide
      cases m7; simpa using hSz
    -- Bound each warm SSTORE gas cost (`≤ 20000`)
    have hSstoreLe : ∀ o c n, sstoreGas true o c n ≤ 20000 := by
      intro o c n
      unfold sstoreGas gasColdSload gasSstoreSet gasSstoreBerlinReset gasSstoreReset gasWarmStorageRead
      split <;> split <;> omega
    let st1 := storageSet st slotEra step.next.era
    let st2 := storageSet st1 slotStateRoot step.next.stateRoot
    let st3 := storageSet st2 slotGapRoot step.next.gapRoot
    let st4 := storageSet st3 slotWheelRoot step.next.wheelRoot
    let c0 := sstoreGas true (st slotEra) (st slotEra) step.next.era
    let c1 := sstoreGas true (st slotStateRoot) (st1 slotStateRoot) step.next.stateRoot
    let c2 := sstoreGas true (st slotGapRoot) (st2 slotGapRoot) step.next.gapRoot
    let c3 := sstoreGas true (st slotWheelRoot) (st3 slotWheelRoot) step.next.wheelRoot
    have hc0 : c0 ≤ 20000 := hSstoreLe _ _ _
    have hc1 : c1 ≤ 20000 := hSstoreLe _ _ _
    have hc2 : c2 ≤ 20000 := hSstoreLe _ _ _
    have hc3 : c3 ≤ 20000 := hSstoreLe _ _ _
    have hWsAdd : ∀ k, ws4 k = true → warmSlotAdd ws4 k = ws4 := by
      intro k hk; funext q; unfold warmSlotAdd
      cases hEq : (q == k)
      · simp
      · have hQ : q = k := eq_of_beq hEq; subst hQ; simp [hk]
    -- 19 steps: JUMPI(1) + JUMPDEST(1) + 4×(PUSH;MLOAD;PUSH;SSTORE)(16) + STOP(1) = 19 steps!
    let sDone : CancunState :=
      { world := { wBase with mem := m7, storage := st4, warmSlots := ws4, returnData := [], reverted := false }
        gasRem := gas - 8686 - 10 - 1 - 3 - 3 - 2 - c0 - 3 - 3 - 3 - c1 - 3 - 3 - 3 - c2 - 3 - 3 - 3 - c3 - 0
        pc := 164 }
    have hRun19 : runCancunFuel 70 sAt134 = .halted sDone 0 := by
      simp only [runCancunFuel, jauneCancunStep, sAt134, hCond, boolToWord,
        show (134 : Nat) = 71 + 63 by rfl, hT 63 (by decide),
        show (138 : Nat) = 71 + 67 by rfl, hT 67 (by decide),
        show (139 : Nat) = 71 + 68 by rfl, hT 68 (by decide),
        show (141 : Nat) = 71 + 70 by rfl, hT 70 (by decide),
        show (142 : Nat) = 71 + 71 by rfl, hT 71 (by decide),
        show (143 : Nat) = 71 + 72 by rfl, hT 72 (by decide),
        show (144 : Nat) = 71 + 73 by rfl, hT 73 (by decide),
        show (146 : Nat) = 71 + 75 by rfl, hT 75 (by decide),
        show (147 : Nat) = 71 + 76 by rfl, hT 76 (by decide),
        show (149 : Nat) = 71 + 78 by rfl, hT 78 (by decide),
        show (150 : Nat) = 71 + 79 by rfl, hT 79 (by decide),
        show (153 : Nat) = 71 + 82 by rfl, hT 82 (by decide),
        show (154 : Nat) = 71 + 83 by rfl, hT 83 (by decide),
        show (156 : Nat) = 71 + 85 by rfl, hT 85 (by decide),
        show (157 : Nat) = 71 + 86 by rfl, hT 86 (by decide),
        show (160 : Nat) = 71 + 89 by rfl, hT 89 (by decide),
        show (161 : Nat) = 71 + 90 by rfl, hT 90 (by decide),
        show (163 : Nat) = 71 + 92 by rfl, hT 92 (by decide),
        show (164 : Nat) = 71 + 93 by rfl, hT 93 (by decide)]
      dsimp only [portalRotateTail, decodeCancunAt, readBytesBE, List.getD, cancunApplyOp,
        gasBase, gasVeryLow, gasHigh, gasJumpdest, gasCallStipend, maxStackDepth,
        wBase, initPortalState]
      simp only [hJd, hMemExp0 192 (by decide), hMemExp0 224 (by decide),
        hMemExp0 256 (by decide), hMemExp0 288 (by decide),
        hM7Load 192 (by decide), hM7Load 224 (by decide),
        hM7Load 256 (by decide), hM7Load 288 (by decide),
        EvmMem.loadWord, hM7NextEra, hM7NextState, hM7NextGap, hM7NextWheel,
        hWs0, hWs1, hWs2, hWs3, hWsAdd _ hWs0, hWsAdd _ hWs1, hWsAdd _ hWs2, hWsAdd _ hWs3,
        slotEra, slotStateRoot, slotGapRoot, slotWheelRoot]
      change runCancunFuel 70 _ = _
      -- Discharge all `decide` gas/sentry/stack guards cleanly!
      have hd1 : decide (10 ≤ gas - 8686) = true := decide_eq_true (by omega)
      have hd2 : decide (1 ≤ gas - 8686 - 10) = true := decide_eq_true (by omega)
      have hd3 : decide (3 ≤ gas - 8686 - 10 - 1) = true := decide_eq_true (by omega)
      have hd4 : decide (3 + 0 ≤ gas - 8686 - 10 - 1 - 3) = true := decide_eq_true (by omega)
      have hd5 : decide (2 ≤ gas - 8686 - 10 - 1 - 3 - (3 + 0)) = true := decide_eq_true (by omega)
      have hs0 : decide (gas - 8686 - 10 - 1 - 3 - (3 + 0) - 2 ≤ 2300) = false := decide_eq_false (by omega)
      have hg0 : decide (c0 ≤ gas - 8686 - 10 - 1 - 3 - (3 + 0) - 2) = true := decide_eq_true (by omega)
      have hd6 : decide (3 ≤ gas - 8686 - 10 - 1 - 3 - (3 + 0) - 2 - c0) = true := decide_eq_true (by omega)
      have hd7 : decide (3 + 0 ≤ gas - 8686 - 10 - 1 - 3 - (3 + 0) - 2 - c0 - 3) = true := decide_eq_true (by omega)
      have hd8 : decide (3 ≤ gas - 8686 - 10 - 1 - 3 - (3 + 0) - 2 - c0 - 3 - (3 + 0)) = true := decide_eq_true (by omega)
      have hs1 : decide (gas - 8686 - 10 - 1 - 3 - (3 + 0) - 2 - c0 - 3 - (3 + 0) - 3 ≤ 2300) = false := decide_eq_false (by omega)
      have hg1 : decide (c1 ≤ gas - 8686 - 10 - 1 - 3 - (3 + 0) - 2 - c0 - 3 - (3 + 0) - 3) = true := decide_eq_true (by omega)
      have hd9 : decide (3 ≤ gas - 8686 - 10 - 1 - 3 - (3 + 0) - 2 - c0 - 3 - (3 + 0) - 3 - c1) = true := decide_eq_true (by omega)
      have hd10 : decide (3 + 0 ≤ gas - 8686 - 10 - 1 - 3 - (3 + 0) - 2 - c0 - 3 - (3 + 0) - 3 - c1 - 3) = true := decide_eq_true (by omega)
      have hd11 : decide (3 ≤ gas - 8686 - 10 - 1 - 3 - (3 + 0) - 2 - c0 - 3 - (3 + 0) - 3 - c1 - 3 - (3 + 0)) = true := decide_eq_true (by omega)
      have hs2 : decide (gas - 8686 - 10 - 1 - 3 - (3 + 0) - 2 - c0 - 3 - (3 + 0) - 3 - c1 - 3 - (3 + 0) - 3 ≤ 2300) = false := decide_eq_false (by omega)
      have hg2 : decide (c2 ≤ gas - 8686 - 10 - 1 - 3 - (3 + 0) - 2 - c0 - 3 - (3 + 0) - 3 - c1 - 3 - (3 + 0) - 3) = true := decide_eq_true (by omega)
      have hd12 : decide (3 ≤ gas - 8686 - 10 - 1 - 3 - (3 + 0) - 2 - c0 - 3 - (3 + 0) - 3 - c1 - 3 - (3 + 0) - 3 - c2) = true := decide_eq_true (by omega)
      have hd13 : decide (3 + 0 ≤ gas - 8686 - 10 - 1 - 3 - (3 + 0) - 2 - c0 - 3 - (3 + 0) - 3 - c1 - 3 - (3 + 0) - 3 - c2 - 3) = true := decide_eq_true (by omega)
      have hd14 : decide (3 ≤ gas - 8686 - 10 - 1 - 3 - (3 + 0) - 2 - c0 - 3 - (3 + 0) - 3 - c1 - 3 - (3 + 0) - 3 - c2 - 3 - (3 + 0)) = true := decide_eq_true (by omega)
      have hs3 : decide (gas - 8686 - 10 - 1 - 3 - (3 + 0) - 2 - c0 - 3 - (3 + 0) - 3 - c1 - 3 - (3 + 0) - 3 - c2 - 3 - (3 + 0) - 3 ≤ 2300) = false := decide_eq_false (by omega)
      have hg3 : decide (c3 ≤ gas - 8686 - 10 - 1 - 3 - (3 + 0) - 2 - c0 - 3 - (3 + 0) - 3 - c1 - 3 - (3 + 0) - 3 - c2 - 3 - (3 + 0) - 3) = true := decide_eq_true (by omega)
      have hdStop : decide (0 ≤ gas - 8686 - 10 - 1 - 3 - (3 + 0) - 2 - c0 - 3 - (3 + 0) - 3 - c1 - 3 - (3 + 0) - 3 - c2 - 3 - (3 + 0) - 3 - c3) = true := decide_eq_true (Nat.zero_le _)
      simp only [c0, c1, c2, c3, st1, st2, st3, st4, slotEra, slotStateRoot, slotGapRoot, slotWheelRoot] at hd1 hd2 hd3 hd4 hd5 hs0 hg0 hd6 hd7 hd8 hs1 hg1 hd9 hd10 hd11 hs2 hg2 hd12 hd13 hd14 hs3 hg3 hdStop ⊢
      simp only [hd1, hd2, hd3, hd4, hd5, hs0, hg0, hd6, hd7, hd8, hs1, hg1, hd9, hd10, hd11,
        hs2, hg2, hd12, hd13, hd14, hs3, hg3, hdStop, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rfl
    refine ⟨sDone, hRun19, rfl, ?_, ?_⟩
    · simp only [sDone, readPortalRoots, st4, st3, st2, st1, storageSet,
        slotEra, slotStateRoot, slotGapRoot, slotWheelRoot]
      rfl
    · intro k h0 h1 h2 h3
      have hb0 : (k == slotEra) = false := beq_eq_false_iff_ne.mpr h0
      have hb1 : (k == slotStateRoot) = false := beq_eq_false_iff_ne.mpr h1
      have hb2 : (k == slotGapRoot) = false := beq_eq_false_iff_ne.mpr h2
      have hb3 : (k == slotWheelRoot) = false := beq_eq_false_iff_ne.mpr h3
      simp [sDone, st4, st3, st2, st1, storageSet, hb0, hb1, hb2, hb3]

/-- **Theorem 2b — Single-Era Chained Rotation Soundness (`rotate_chained_sound`):**
Grounded in `Dreggference/Evm/VaultRefine.lean:348`: if `proof` attests `made : RotateStmt`
(under a sound receipt verifier `verify` and collision-resistant digest `portalStmtDigest`),
and executing `portalRotateCode scope vk` on `jauneCancunMachine` from persistent storage `st`
succeeds with exit code `0`, then `made = ⟨scope, vk, readPortalRoots st, step⟩`,
`made.prev = readPortalRoots st`, and the post-state storage holds `made.step.next`! -/
theorem rotate_chained_sound {P : Type}
    (verify : EvmWord → EvmWord → P → Bool)
    (attest : P → EvmWord)
    (hSound : ∀ vk d p, verify vk d p = true → d = attest p)
    (hCr : ∀ a b, portalStmtDigest a = portalStmtDigest b → a = b)
    (scope vk : EvmWord) (st : EvmWord → EvmWord) (step : RotateNext)
    (proof : P) (made : RotateStmt) (hMade : attest proof = portalStmtDigest made)
    (gas : Nat) (hGas : portalRotateGasBudget ≤ gas)
    (sFinal : CancunState)
    (hExec : runCancunFuel portalRotateFuel
      (initPortalState scope vk st step (attest proof) (verify vk (attest proof) proof) gas) =
        .halted sFinal 0) :
    made = ⟨scope, vk, readPortalRoots st, step⟩ ∧
    made.prev = readPortalRoots st ∧
    readPortalRoots sFinal.world.storage = made.step.next ∧
    (readPortalRoots st).era.toNat ≤ made.step.next.era.toNat ∧
    made.step.next.stateRoot ≠ 0#256 := by
  obtain ⟨sF, hRun, _, hRoots, _⟩ :=
    portalRotate_evm_iff scope vk st step (attest proof) (verify vk (attest proof) proof) gas hGas
  rw [hRun] at hExec
  cases hC : (decide ((readPortalRoots st).era.toNat ≤ step.next.era.toNat) &&
      decide (step.next.stateRoot ≠ 0#256) &&
      (portalStmtDigest ⟨scope, vk, readPortalRoots st, step⟩ == attest proof) &&
      verify vk (attest proof) proof) with
  | false =>
    simp [hC] at hExec
  | true =>
    simp only [hC, ↓reduceIte] at hExec hRoots
    injection hExec with hSEq
    subst hSEq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
    obtain ⟨⟨⟨hEra, hNz⟩, hDigEq⟩, hVer⟩ := hC
    have hDig : portalStmtDigest ⟨scope, vk, readPortalRoots st, step⟩ = portalStmtDigest made :=
      (eq_of_beq hDigEq).trans hMade
    have hStmtEq : ⟨scope, vk, readPortalRoots st, step⟩ = made := hCr _ _ hDig
    have hSoundCheck := hSound vk (attest proof) proof hVer
    subst hStmtEq
    exact ⟨rfl, rfl, hRoots, hEra, hNz⟩

/-- One step entry in a multi-era portal rotation chain. -/
structure PortalChainEntry (P : Type) where
  step  : RotateNext
  proof : P
  made  : RotateStmt

/-- Execute a multi-era chain of `portalRotateCode` transactions sequentially on persistent storage
`st₀`, returning the final persistent storage iff every era rotation halts cleanly with exit code `0`. -/
@[expose] def runPortalChain {P : Type}
    (verify : EvmWord → EvmWord → P → Bool)
    (attest : P → EvmWord)
    (scope vk : EvmWord) (gas : Nat) :
    (Evms : List (PortalChainEntry P)) → (st : EvmWord → EvmWord) → Option (EvmWord → EvmWord)
  | [], st => some st
  | e :: rest, st =>
    match runCancunFuel portalRotateFuel
      (initPortalState scope vk st e.step (attest e.proof) (verify vk (attest e.proof) e.proof) gas) with
    | .halted sFinal 0 => runPortalChain verify attest scope vk gas rest sFinal.world.storage
    | _ => none

/-- **Theorem 2c — Transitive Multi-Era Chaining (`rotate_chain_sound`):**
For any chain `entries : List (PortalChainEntry P)` where every proof attests `e.made`, if
`runPortalChain` succeeds from persistent storage `st₀` to `stEnd`, then:
- `readPortalRoots st₀` has era `≤ (readPortalRoots stEnd).era` (transitive era monotonicity),
- every entry `e` links `prev → next` continuously from `readPortalRoots st₀` to `readPortalRoots stEnd`,
- and when `entries` is nonempty, `(readPortalRoots stEnd).stateRoot ≠ 0#256`. -/
theorem rotate_chain_sound {P : Type}
    (verify : EvmWord → EvmWord → P → Bool)
    (attest : P → EvmWord)
    (hSound : ∀ vk d p, verify vk d p = true → d = attest p)
    (hCr : ∀ a b, portalStmtDigest a = portalStmtDigest b → a = b)
    (scope vk : EvmWord) (gas : Nat) (hGas : portalRotateGasBudget ≤ gas) :
    (entries : List (PortalChainEntry P)) →
    (∀ e ∈ entries, attest e.proof = portalStmtDigest e.made) →
    (st₀ stEnd : EvmWord → EvmWord) →
    runPortalChain verify attest scope vk gas entries st₀ = some stEnd →
    (readPortalRoots st₀).era.toNat ≤ (readPortalRoots stEnd).era.toNat ∧
    (entries ≠ [] → (readPortalRoots stEnd).stateRoot ≠ 0#256) ∧
    (∀ e₁ e₂ rest, entries = e₁ :: e₂ :: rest → e₁.made.prev = readPortalRoots st₀ ∧
      e₂.made.prev = e₁.made.step.next)
  | [], _, st₀, stEnd, hRun => by
    unfold runPortalChain at hRun
    injection hRun with hEq; subst hEq
    exact ⟨Nat.le_refl _, fun h => absurd rfl h, fun _ _ _ h => by cases h⟩
  | e :: rest, hAtt, st₀, stEnd, hRun => by
    unfold runPortalChain at hRun
    cases hExec : runCancunFuel portalRotateFuel
        (initPortalState scope vk st₀ e.step (attest e.proof) (verify vk (attest e.proof) e.proof) gas) with
    | next _ | envCall _ _ | fault _ => rw [hExec] at hRun; cases hRun
    | halted s₁ code =>
      rw [hExec] at hRun
      cases code with
      | succ _ => cases hRun
      | zero =>
        obtain ⟨hMadeEq, hPrevEq, hRoots1, hEra1, hNz1⟩ :=
          rotate_chained_sound verify attest hSound hCr scope vk st₀ e.step e.proof e.made
            (hAtt e (.head _)) gas hGas s₁ hExec
        obtain ⟨hEraTail, hNzTail, _⟩ :=
          rotate_chain_sound verify attest hSound hCr scope vk gas hGas rest
            (fun x hx => hAtt x (.tail _ hx)) s₁.world.storage stEnd hRun
        refine ⟨?_, ?_, ?_⟩
        · rw [← hRoots1] at hEra1
          exact Nat.le_trans hEra1 hEraTail
        · intro _
          cases rest with
          | nil =>
            unfold runPortalChain at hRun
            injection hRun with hEq; subst hEq
            rw [hRoots1]; exact hNz1
          | cons e₂ rest' =>
            exact hNzTail (by simp)
        · intro e₁ e₂ rest' hCons
          injection hCons with hE1 hRestEq
          subst hE1; subst hRestEq
          refine ⟨hPrevEq, ?_⟩
          unfold runPortalChain at hRun
          cases hExec2 : runCancunFuel portalRotateFuel
              (initPortalState scope vk s₁.world.storage e₂.step (attest e₂.proof)
                (verify vk (attest e₂.proof) e₂.proof) gas) with
          | next _ | envCall _ _ | fault _ => rw [hExec2] at hRun; cases hRun
          | halted s₂ code2 =>
            rw [hExec2] at hRun
            cases code2 with
            | succ _ => cases hRun
            | zero =>
              obtain ⟨_, hPrev2, _, _, _⟩ :=
                rotate_chained_sound verify attest hSound hCr scope vk s₁.world.storage e₂.step
                  e₂.proof e₂.made (hAtt e₂ (.tail _ (.head _))) gas hGas s₂ hExec2
              exact hPrev2.trans hRoots1

/-- **Negative Witness (Tooth) — Foreign `prev` Rejected by `portalRotateCode` (`portalRotate_rejects_foreign_prev`):**
Closed, zero-premise witness mirroring `Dreggference/Evm/VaultRefine.lean:383`: when persistent
storage holds `cur ≠ prev`, passing a digest of `⟨scope, vk, prev, step⟩` causes `portalRotateCode`
to `REVERT` (exit code `1`) and leave `cur` untouched, whereas passing `⟨scope, vk, cur, step⟩`
rotates cleanly to `step.next` (exit code `0`)! -/
theorem portalRotate_rejects_foreign_prev :
    let scope : EvmWord := 7#256
    let vk : EvmWord := 9#256
    let prev : PortalRoots := ⟨5#256, 11#256, 12#256, 13#256⟩
    let cur  : PortalRoots := ⟨5#256, 21#256, 22#256, 23#256⟩
    let step : RotateNext  := ⟨⟨6#256, 31#256, 32#256, 33#256⟩, 1#256, 2#256, 3#256⟩
    let st : EvmWord → EvmWord :=
      storageSet (storageSet (storageSet (storageSet (fun _ => 0#256)
        slotEra cur.era) slotStateRoot cur.stateRoot) slotGapRoot cur.gapRoot) slotWheelRoot cur.wheelRoot
    let foreignDigest := portalStmtDigest ⟨scope, vk, prev, step⟩
    let validDigest   := portalStmtDigest ⟨scope, vk, cur, step⟩
    foreignDigest ≠ validDigest ∧
    (∃ sBad, runCancunFuel portalRotateFuel
        (initPortalState scope vk st step foreignDigest true portalRotateGasBudget) = .halted sBad 1 ∧
        readPortalRoots sBad.world.storage = cur) ∧
    (∃ sOk, runCancunFuel portalRotateFuel
        (initPortalState scope vk st step validDigest true portalRotateGasBudget) = .halted sOk 0 ∧
        readPortalRoots sOk.world.storage = step.next) := by
  let scope : EvmWord := 7#256
  let vk : EvmWord := 9#256
  let prev : PortalRoots := ⟨5#256, 11#256, 12#256, 13#256⟩
  let cur  : PortalRoots := ⟨5#256, 21#256, 22#256, 23#256⟩
  let step : RotateNext  := ⟨⟨6#256, 31#256, 32#256, 33#256⟩, 1#256, 2#256, 3#256⟩
  let st : EvmWord → EvmWord :=
    storageSet (storageSet (storageSet (storageSet (fun _ => 0#256)
      slotEra cur.era) slotStateRoot cur.stateRoot) slotGapRoot cur.gapRoot) slotWheelRoot cur.wheelRoot
  have hCur : readPortalRoots st = cur := by rfl
  have hNe : portalStmtDigest ⟨scope, vk, prev, step⟩ ≠ portalStmtDigest ⟨scope, vk, cur, step⟩ := by
    decide
  have hBad := portalRotate_evm_iff scope vk st step
    (portalStmtDigest ⟨scope, vk, prev, step⟩) true portalRotateGasBudget (Nat.le_refl _)
  have hOk := portalRotate_evm_iff scope vk st step
    (portalStmtDigest ⟨scope, vk, cur, step⟩) true portalRotateGasBudget (Nat.le_refl _)
  have hBeqFalse : (portalStmtDigest ⟨scope, vk, cur, step⟩ == portalStmtDigest ⟨scope, vk, prev, step⟩) = false :=
    beq_eq_false_iff_ne.mpr (Ne.symm hNe)
  refine ⟨hNe, ?_, ?_⟩
  · obtain ⟨sBad, hRun, _, hRoots, _⟩ := hBad
    rw [hCur] at hRun hRoots
    simp only [hBeqFalse, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hRun hRoots
    exact ⟨sBad, hRun, hRoots⟩
  · obtain ⟨sOk, hRun, _, hRoots, _⟩ := hOk
    rw [hCur] at hRun hRoots
    have hEra : decide (cur.era.toNat ≤ step.next.era.toNat) = true := by decide
    have hNz : decide (step.next.stateRoot ≠ 0#256) = true := by decide
    simp only [hEra, hNz, beq_self_eq_true, Bool.and_true, ↓reduceIte] at hRun hRoots
    exact ⟨sOk, hRun, hRoots⟩

/-! ## 8. Theorem 3: EIP-8288 `MULFIELD` (`0x1f`) Refinement & Exact Limb Roundtrip -/

/-- **Exact `GF2_192 ↔ EvmWord` Limb Roundtrip (`word256ToGf192_gf192ToWord256`):**
Reusing `Aurora.Lift.word256ToGf192` and `Aurora.Lift.gf192ToWord256`, unpacking a packed
`Aurora.Core.Syntax.GF2_192` element recovers all three 64-bit tower limbs identically. -/
theorem word256ToGf192_gf192ToWord256 (x : GF2_192) :
    word256ToGf192 (gf192ToWord256 x) = x := by
  cases x with | mk c0 c1 c2 =>
  cases c0 with | mk v0 =>
  cases c1 with | mk v1 =>
  cases c2 with | mk v2 =>
  unfold word256ToGf192 gf192ToWord256
  have h0 : v0.toNat < 2 ^ 64 := v0.isLt
  have h1 : v1.toNat < 2 ^ 64 := v1.isLt
  have h2 : v2.toNat < 2 ^ 64 := v2.isLt
  let n := v0.toNat + v1.toNat * 2 ^ 64 + v2.toNat * 2 ^ 128
  have hn : n < 2 ^ 256 := by omega
  simp only [GF2_192.mk.injEq, GF2_64.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    change ((BitVec.ofNat 256 n).extractLsb' 0 64).toNat = v0.toNat
    simp only [BitVec.toNat_extractLsb', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
      Nat.shiftRight_zero]
    omega
  · apply BitVec.eq_of_toNat_eq
    change ((BitVec.ofNat 256 n).extractLsb' 64 64).toNat = v1.toNat
    simp only [BitVec.toNat_extractLsb', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
      Nat.shiftRight_eq_div_pow]
    omega
  · apply BitVec.eq_of_toNat_eq
    change ((BitVec.ofNat 256 n).extractLsb' 128 64).toNat = v2.toNat
    simp only [BitVec.toNat_extractLsb', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
      Nat.shiftRight_eq_div_pow]
    omega

/-- Packed `GF2_192` words have zero upper 64 bits (`bits [192..255] = 0`). -/
theorem gf192ToWord256_high64_zero (x : GF2_192) :
    (gf192ToWord256 x).extractLsb' 192 64 = 0#64 := by
  unfold gf192ToWord256
  have h0 : x.c0.val.toNat < 2 ^ 64 := x.c0.val.isLt
  have h1 : x.c1.val.toNat < 2 ^ 64 := x.c1.val.isLt
  have h2 : x.c2.val.toNat < 2 ^ 64 := x.c2.val.isLt
  let n := x.c0.val.toNat + x.c1.val.toNat * 2 ^ 64 + x.c2.val.toNat * 2 ^ 128
  have hn : n < 2 ^ 192 := by omega
  have hn256 : n < 2 ^ 256 := by omega
  apply BitVec.eq_of_toNat_eq
  change ((BitVec.ofNat 256 n).extractLsb' 192 64).toNat = (0#64).toNat
  simp only [BitVec.toNat_extractLsb', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn256,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.div_eq_of_lt hn]
  rfl

/-- Inverse roundtrip on any canonical low-192-bit `EvmWord` (high 64 bits zero). -/
theorem gf192ToWord256_word256ToGf192_of_low192 (w : EvmWord)
    (hHi : w.extractLsb' 192 64 = 0#64) :
    gf192ToWord256 (word256ToGf192 w) = w := by
  unfold gf192ToWord256 word256ToGf192
  have hHiNat := congrArg BitVec.toNat hHi
  simp only [BitVec.toNat_extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] at hHiNat
  have hw : w.toNat < 2 ^ 256 := w.isLt
  have hDiv192Lt : w.toNat / 2 ^ 192 < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2))]
    have hP : 2 ^ 256 = 2 ^ 64 * 2 ^ 192 := by decide
    omega
  rw [Nat.mod_eq_of_lt hDiv192Lt] at hHiNat
  have hw192 : w.toNat < 2 ^ 192 := by
    have hDM := Nat.div_add_mod w.toNat (2 ^ 192)
    have hMod := Nat.mod_lt w.toNat (Nat.pow_pos (by decide : 0 < 2) : 0 < 2 ^ 192)
    change w.toNat / 2 ^ 192 = 0 at hHiNat
    omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_extractLsb', Nat.shiftRight_zero,
    Nat.shiftRight_eq_div_pow]
  have hSum : w.toNat % 2 ^ 64 + (w.toNat / 2 ^ 64) % 2 ^ 64 * 2 ^ 64 +
      (w.toNat / 2 ^ 128) % 2 ^ 64 * 2 ^ 128 = w.toNat := by omega
  rw [hSum, Nat.mod_eq_of_lt hw]

/-- **Theorem 3 — EIP-8288 `MULFIELD` (`0x1f`) Stack Refinement (`evmMulfield_refines_gf192Mul`):**
Whenever `jauneCancunMachine` fetches opcode byte `0x1f` (`MULFIELD`) with stack `a :: b :: rest`
and at least `8` gas (`gasEip8288Mulfield`), `jauneCancunMachine.step` transitions deterministically
to `s'` with:
1. `s'.world.stack = gf192ToWord256 (GF2_192.mul (word256ToGf192 a) (word256ToGf192 b)) :: rest`,
2. exact limb roundtrip: `word256ToGf192 (s'.world.stack.headD 0#256) = GF2_192.mul (word256ToGf192 a) (word256ToGf192 b)`,
3. high 64 bits cleared: `(s'.world.stack.headD 0#256).extractLsb' 192 64 = 0#64`,
4. exact 8-gas charge `s'.gasRem = s.gasRem - 8`, and `s'.pc = s.pc + 1`. -/
theorem evmMulfield_refines_gf192Mul (s : CancunState) (a b : EvmWord) (rest : List EvmWord)
    (hInBounds : s.pc < s.world.code.length)
    (hByte : s.world.code.getD s.pc 0 = 0x1f)
    (hStack : s.world.stack = a :: b :: rest)
    (hGas : gasEip8288Mulfield ≤ s.gasRem) :
    ∃ s' : CancunState,
      jauneCancunMachine.step s = .next s' ∧
      s'.world.stack =
        gf192ToWord256 (GF2_192.mul (word256ToGf192 a) (word256ToGf192 b)) :: rest ∧
      word256ToGf192 (s'.world.stack.headD 0#256) =
        GF2_192.mul (word256ToGf192 a) (word256ToGf192 b) ∧
      (s'.world.stack.headD 0#256).extractLsb' 192 64 = 0#64 ∧
      s'.gasRem = s.gasRem - gasEip8288Mulfield ∧
      s'.pc = s.pc + 1 := by
  have hDec : decodeCancunAt s.world.code s.pc = .mulfield := by
    unfold decodeCancunAt
    rw [ite_eq_right (by omega), hByte]
    rfl
  let prod := GF2_192.mul (word256ToGf192 a) (word256ToGf192 b)
  refine ⟨{ world := { s.world with stack := gf192ToWord256 prod :: rest }
            gasRem := s.gasRem - gasEip8288Mulfield
            pc := s.pc + 1 }, ?_, rfl, ?_, ?_, rfl, rfl⟩
  · change jauneCancunStep s = _
    unfold jauneCancunStep
    rw [hDec]
    dsimp only [cancunApplyOp]
    rw [hStack]
    simp only [decide_eq_true hGas, ↓reduceIte, prod]
  · exact word256ToGf192_gf192ToWord256 prod
  · exact gf192ToWord256_high64_zero prod

/-- Corollary on pre-packed `GF2_192` operands: `0x1f` executes `GF2_192.mul x y` directly with
zero limb loss. -/
theorem evmMulfield_packed_exact (s : CancunState) (x y : GF2_192) (rest : List EvmWord)
    (hInBounds : s.pc < s.world.code.length)
    (hByte : s.world.code.getD s.pc 0 = 0x1f)
    (hStack : s.world.stack = gf192ToWord256 x :: gf192ToWord256 y :: rest)
    (hGas : gasEip8288Mulfield ≤ s.gasRem) :
    ∃ s' : CancunState,
      jauneCancunMachine.step s = .next s' ∧
      s'.world.stack = gf192ToWord256 (GF2_192.mul x y) :: rest ∧
      s'.gasRem = s.gasRem - gasEip8288Mulfield := by
  obtain ⟨s', hStep, hStk, _, _, hGasEq, _⟩ :=
    evmMulfield_refines_gf192Mul s (gf192ToWord256 x) (gf192ToWord256 y) rest
      hInBounds hByte hStack hGas
  rw [word256ToGf192_gf192ToWord256, word256ToGf192_gf192ToWord256] at hStk
  exact ⟨s', hStep, hStk, hGasEq⟩

end Aurora.Mounts.JauneEvmMount
