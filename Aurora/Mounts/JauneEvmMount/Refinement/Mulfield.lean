module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.JauneEvmMount.Runtime

set_option autoImplicit false
set_option maxRecDepth 8192

public section

namespace Aurora.Mounts.JauneEvmMount

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Lift

@[expose] def checkWord (byte : UInt8) (a b expected : EvmWord) (gas : Nat) : Bool :=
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
    match jauneCancunStep ({ s with world := { s.world with stack := [1, 0, 4], mem := m } } : CancunState) with
    | .next u => sliceBytes u.world.mem.bytes 0 6 = [0, 0, 1, 2, 3, 5] ∧
        u.gasRem = 0 ∧ u.world.mem.activeSize = 32 ∧
        moveGas 0 0 64 33 = 21 ∧ moveGas 0 (2^256 - 1) 32 0 = 3
    | _ => False := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩


/-! ## 8. Theorem 3: Aurora draft `MULFIELD` (`0x1f`) Refinement & Exact Limb Roundtrip -/

private theorem pack_limbs (x y z : Nat) (hx : x < 2^64) (hy : y < 2^64) (hz : z < 2^64) :
    let n := x + y * 2^64 + z * 2^128
    n < 2^192 ∧ n % 2^64 = x ∧ (n / 2^64) % 2^64 = y ∧ (n / 2^128) % 2^64 = z := by
  intro n
  have h1 : n = x + (y + z * 2^64) * 2^64 := by unfold n; omega
  have h2 : n / 2^64 = y + z * 2^64 := by
    rw [h1, Nat.add_mul_div_right _ _ (by decide : 0 < 2^64), Nat.div_eq_of_lt hx, Nat.zero_add]
  refine ⟨by unfold n; omega, ?_, ?_, ?_⟩
  · rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
  · rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
  · rw [show (2:Nat)^128 = 2^64 * 2^64 by decide, ← Nat.div_div_eq_div_mul, h2,
        Nat.add_mul_div_right _ _ (by decide : 0 < 2^64), Nat.div_eq_of_lt hy, Nat.zero_add,
        Nat.mod_eq_of_lt hz]

private theorem packed_slice (w i n : Nat) (hn : n < 2 ^ w) :
    ((BitVec.ofNat w n).extractLsb' i 64).toNat = (n / 2 ^ i) % 2 ^ 64 := by
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.shiftRight_eq_div_pow]

private theorem low_slice (w n : Nat) (hn : n < 2 ^ w) :
    ((BitVec.ofNat w n).extractLsb' 0 64).toNat = n % 2 ^ 64 := by
  rw [packed_slice w 0 n hn, Nat.pow_zero, Nat.div_one]

private theorem high_slice (w i n : Nat) (hn : n < 2 ^ w) (hi : n < 2 ^ i) :
    (BitVec.ofNat w n).extractLsb' i 64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [packed_slice w i n hn, Nat.div_eq_of_lt hi]
  rfl

/-- Packing and extracting all three 64-bit field limbs is exact. -/
theorem word256ToGf192_gf192ToWord256 (x : GF2_192) :
    word256ToGf192 (gf192ToWord256 x) = x := by
  obtain ⟨⟨x⟩, ⟨y⟩, ⟨z⟩⟩ := x
  obtain ⟨bound, lo, mid, hi⟩ := pack_limbs _ _ _ x.isLt y.isLt z.isLt
  have hn := Nat.lt_trans bound (by decide : (2:Nat)^192 < 2^256)
  let w := BitVec.ofNat 256 (x.toNat + y.toNat * 2^64 + z.toNat * 2^128)
  have pair : (w.extractLsb' 0 64, w.extractLsb' 64 64, w.extractLsb' 128 64) = (x, y, z) :=
    Prod.ext (BitVec.eq_of_toNat_eq ((low_slice 256 _ hn).trans lo))
      (Prod.ext (BitVec.eq_of_toNat_eq ((packed_slice 256 64 _ hn).trans mid))
        (BitVec.eq_of_toNat_eq ((packed_slice 256 128 _ hn).trans hi)))
  exact congrArg (fun t : BitVec 64 × BitVec 64 × BitVec 64 =>
    GF2_192.mk ⟨t.1⟩ ⟨t.2.1⟩ ⟨t.2.2⟩) pair

/-- The upper 64 bits of a packed element are zero. -/
theorem gf192ToWord256_high64_zero (x : GF2_192) :
    (gf192ToWord256 x).extractLsb' 192 64 = 0#64 := by
  have hn := (pack_limbs _ _ _ x.c0.val.isLt x.c1.val.isLt x.c2.val.isLt).1
  exact high_slice 256 192 _ (Nat.lt_trans hn (by decide)) hn

/-- Inverse roundtrip on any canonical low-192-bit `EvmWord` (high 64 bits zero). -/
theorem gf192ToWord256_word256ToGf192_of_low192 (w : EvmWord)
    (hHi : w.extractLsb' 192 64 = 0#64) :
    gf192ToWord256 (word256ToGf192 w) = w := by
  unfold gf192ToWord256 word256ToGf192
  have hHiNat := congrArg BitVec.toNat hHi
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] at hHiNat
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
  simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
  have hSum : w.toNat % 2 ^ 64 + (w.toNat / 2 ^ 64) % 2 ^ 64 * 2 ^ 64 +
      (w.toNat / 2 ^ 128) % 2 ^ 64 * 2 ^ 128 = w.toNat := by omega
  rw [hSum, Nat.mod_eq_of_lt hw]

/-- **Theorem 3 — Aurora draft `MULFIELD` (`0x1f`) Stack Refinement (`evmMulfield_refines_gf192Mul`):**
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
