module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.KeccakBytes

set_option autoImplicit false
set_option maxRecDepth 8192

public section

namespace Aurora.Mounts.JauneEvmMount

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

theorem ceilDiv_le_of_le {a b d : Nat} (h : a ≤ b) :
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
theorem ceilDiv_32_mul (k : Nat) : ceilDiv (32 * k) 32 = k := by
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

/-! ## 2. Byte-Addressed Expandable Memory and Keccak-256 Digest -/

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

theorem readBytesBE_nat_eq (read : Nat → UInt8) :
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

theorem wordByteBE_toNat (w : EvmWord) (i : Nat) :
    (wordByteBE w i).toNat = (w.toNat / (2 ^ ((31 - i) * 8))) % 256 :=
  uint8_ofNat_toNat_mod _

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

open Aurora.Exec.KeccakDuplexMerkle in
/-- The EVM stack holds the big-endian interpretation of the sponge byte
stream. The four digest lanes themselves are serialized little-endian. -/
theorem evmKeccakBytes_eq_keccak256Bytes (bs : ByteArray) :
    evmKeccakBytes bs =
      readWordBE (byteGetD (hash256ToBytes (keccak256Bytes bs))) 0 := rfl

private theorem readBytesBE_digits (r : Nat → UInt8) (off n : Nat) :
    readBytesBE r off n < 2 ^ (8 * n) ∧ ∀ i, i < n →
      readBytesBE r off n / 2 ^ (8 * (n - 1 - i)) % 256 = (r (off + i)).toNat := by
  induction n generalizing off with
  | zero => simp [readBytesBE]
  | succ n ih =>
    obtain ⟨lt, tail⟩ := ih (off + 1)
    have pos : 0 < 2 ^ (8 * n) := Nat.pow_pos (by decide)
    have qr : readBytesBE r off (n + 1) / 2 ^ (8 * n) = (r off).toNat ∧
        readBytesBE r off (n + 1) % 2 ^ (8 * n) = readBytesBE r (off + 1) n :=
      (Nat.div_mod_unique pos).mpr ⟨by rw [readBytesBE, Nat.mul_comm, Nat.add_comm], lt⟩
    constructor
    · rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2 ^ (8 * n)), ← Nat.div_lt_iff_lt_mul pos,
        qr.1]
      exact (r off).toNat_lt
    rintro (_ | i) hi
    · rw [Nat.succ_sub_one, Nat.sub_zero, qr.1, Nat.mod_eq_of_lt (r off).toNat_lt, Nat.add_zero]
    · have h := nat_div_mod_pow_256 (readBytesBE r off (n + 1)) (n - 1 - i) i
      rw [show n - 1 - i + 1 + i = n by omega, qr.2, tail i (by omega)] at h
      rw [show n + 1 - 1 - (i + 1) = n - 1 - i by omega,
          ← h, show off + 1 + i = off + (i + 1) by omega]

/-- A memory load preserves all 32 source bytes in their original order. -/
theorem wordByteBE_readWordBE (r : Nat → UInt8) (off i : Nat) (hi : i < 32) :
    wordByteBE (readWordBE r off) i = r (off + i) := by
  obtain ⟨lt, digits⟩ := readBytesBE_digits r off 32
  apply UInt8.toNat.inj
  rw [wordByteBE_toNat, readWordBE, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt, Nat.mul_comm]
  exact digits i hi

open Aurora.Exec.KeccakDuplexMerkle in
/-- The digest observed byte-by-byte in EVM order is the shared sponge output. -/
theorem wordByteBE_evmKeccakBytes (bs : ByteArray) (i : Nat) (hi : i < 32) :
    wordByteBE (evmKeccakBytes bs) i = byteGetD (hash256ToBytes (keccak256Bytes bs)) i := by
  rw [evmKeccakBytes_eq_keccak256Bytes, wordByteBE_readWordBE _ _ _ hi, Nat.zero_add]

@[expose] def keccakSlice (bs : List UInt8) : EvmWord :=
  evmKeccakBytes ⟨bs.toArray⟩

/-! ## 3. Frame State and Stack Operations -/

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

theorem stackSwapAt_length {stk stk' : List EvmWord} {d : Nat}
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

/-- Single-frame world state carried inside `jauneCancunSig.Mem`:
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
  /-- Immediate caller of this frame (Jaune.Instructions.Table, CALLER). -/
  caller      : BitVec 160 := 0
  /-- Value in wei transferred to this frame, as exposed by CALLVALUE. -/
  callvalue   : EvmWord := 0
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

/-- 251-bit prime modulus $p_{251} = 2^{251} - 9 < 2^{256}$ fitting one Cancun EVM word for
8-gas `ADDMOD`/`MULMOD`. -/
@[expose] def p251 : Nat := 2 ^ 251 - 9

theorem p251_gt_one : 1 < p251 := by decide

theorem p251_lt_word : p251 < 2 ^ 256 := by decide

end Aurora.Mounts.JauneEvmMount

end
