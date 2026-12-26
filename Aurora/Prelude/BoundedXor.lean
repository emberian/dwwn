module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Init

set_option autoImplicit false

public section

namespace Aurora.Prelude.BoundedXor

/-- Structural width-indexed bitwise XOR on `Nat` using pure `Nat.mod`/`Nat.div`
(avoids `Nat.bitwise`, which pulls in `Classical.choice` in Lean `v4.37.1`!). -/
@[expose] def natXorFuel : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | w + 1, a, b =>
    (if (a % 2 != b % 2) then 1 else 0) + 2 * natXorFuel w (a / 2) (b / 2)

private theorem nat_mod_two_cases (a : Nat) : a % 2 = 0 ∨ a % 2 = 1 := by
  have hlt : a % 2 < 2 := Nat.mod_lt a (by decide)
  match h : a % 2 with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl
  | k + 2 =>
    rw [h] at hlt
    exact False.elim (Nat.not_lt_zero k (Nat.lt_of_add_lt_add_right hlt))

private theorem natXorFuel_lt : ∀ (w a b : Nat), natXorFuel w a b < 2 ^ w
  | 0, _, _ => Nat.zero_lt_one
  | w + 1, a, b => by
    unfold natXorFuel
    have ih := natXorFuel_lt w (a / 2) (b / 2)
    have hpow : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have hstep : 1 + 2 * natXorFuel w (a / 2) (b / 2) < 2 * 2 ^ w := by
      have hle : natXorFuel w (a / 2) (b / 2) + 1 ≤ 2 ^ w := ih
      have hmul := Nat.mul_le_mul_left 2 hle
      rw [Nat.mul_add, Nat.mul_one] at hmul
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right (by decide : 1 < 2) _) (Nat.add_comm _ _ ▸ hmul)
    split
    · exact hstep
    · rw [Nat.zero_add]
      exact Nat.lt_of_le_of_lt (Nat.le_add_left _ 1) hstep

private theorem natXorFuel_mod2 (w a b : Nat) :
    natXorFuel (w + 1) a b % 2 = if (a % 2 != b % 2) then 1 else 0 := by
  conv => lhs; unfold natXorFuel
  rw [Nat.add_mul_mod_self_left]
  split <;> decide

private theorem natXorFuel_div2 (w a b : Nat) :
    natXorFuel (w + 1) a b / 2 = natXorFuel w (a / 2) (b / 2) := by
  conv => lhs; unfold natXorFuel
  rw [Nat.add_mul_div_left _ _ (by decide)]
  split
  · rw [show (1 : Nat) / 2 = 0 by decide, Nat.zero_add]
  · rw [show (0 : Nat) / 2 = 0 by decide, Nat.zero_add]

private theorem natXorFuel_comm : ∀ (w a b : Nat), natXorFuel w a b = natXorFuel w b a
  | 0, _, _ => rfl
  | w + 1, a, b => by
    unfold natXorFuel
    rw [natXorFuel_comm w (a / 2) (b / 2)]
    have hbit : (if (a % 2 != b % 2) then (1 : Nat) else 0) =
                (if (b % 2 != a % 2) then 1 else 0) := by
      rcases nat_mod_two_cases a with ha | ha <;> rcases nat_mod_two_cases b with hb | hb <;> simp [ha, hb]
    rw [hbit]

private theorem natXorFuel_assoc : ∀ (w a b c : Nat),
    natXorFuel w (natXorFuel w a b) c = natXorFuel w a (natXorFuel w b c)
  | 0, _, _, _ => rfl
  | w + 1, a, b, c => by
    conv => lhs; unfold natXorFuel
    conv => rhs; unfold natXorFuel
    rw [natXorFuel_mod2, natXorFuel_div2, natXorFuel_mod2, natXorFuel_div2,
        natXorFuel_assoc w (a / 2) (b / 2) (c / 2)]
    rcases nat_mod_two_cases a with ha | ha <;> rcases nat_mod_two_cases b with hb | hb <;>
      rcases nat_mod_two_cases c with hc | hc <;> simp [ha, hb, hc]

private theorem natXorFuel_self_right : ∀ (w a b : Nat),
    natXorFuel w (natXorFuel w a b) b = a % (2 ^ w)
  | 0, a, _ => by
    unfold natXorFuel
    rw [Nat.pow_zero, Nat.mod_one]
  | w + 1, a, b => by
    conv => lhs; unfold natXorFuel
    rw [natXorFuel_mod2, natXorFuel_div2, natXorFuel_self_right w (a / 2) (b / 2)]
    have hbit : (if ((if (a % 2 != b % 2) then (1 : Nat) else 0) != b % 2) then (1 : Nat) else 0) = a % 2 := by
      rcases nat_mod_two_cases a with ha | ha <;> rcases nat_mod_two_cases b with hb | hb <;> simp [ha, hb]
    rw [hbit]
    have hpow : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have hq := Nat.div_add_mod (a / 2) (2 ^ w)
    have ha := Nat.div_add_mod a 2
    have hlt1 : (a / 2) % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hlt2 : a % 2 < 2 := Nat.mod_lt a (by decide)
    have hltSum : a % 2 + 2 * ((a / 2) % 2 ^ w) < 2 * 2 ^ w := by
      have hle : (a / 2) % 2 ^ w + 1 ≤ 2 ^ w := hlt1
      have hmul := Nat.mul_le_mul_left 2 hle
      rw [Nat.mul_add, Nat.mul_one] at hmul
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hlt2 _) (Nat.add_comm _ _ ▸ hmul)
    have hdecomp : a = 2 * 2 ^ w * ((a / 2) / 2 ^ w) + (a % 2 + 2 * ((a / 2) % 2 ^ w)) := by
      calc a = 2 * (a / 2) + a % 2 := ha.symm
        _ = 2 * (2 ^ w * ((a / 2) / 2 ^ w) + (a / 2) % 2 ^ w) + a % 2 := by rw [hq]
        _ = 2 * (2 ^ w * ((a / 2) / 2 ^ w)) + 2 * ((a / 2) % 2 ^ w) + a % 2 := by rw [Nat.mul_add]
        _ = 2 * 2 ^ w * ((a / 2) / 2 ^ w) + (a % 2 + 2 * ((a / 2) % 2 ^ w)) := by
              rw [Nat.mul_assoc, Nat.add_assoc, Nat.add_comm (2 * ((a / 2) % 2 ^ w)) (a % 2)]
    conv => rhs; rw [hdecomp]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hltSum]

/-- Zero-choice fixed-width `BitVec` XOR (`0 Classical.choice`, `0 propext`, `0 Quot.sound`). -/
@[expose] def bvXor {w : Nat} (a b : BitVec w) : BitVec w :=
  BitVec.ofNat w (natXorFuel w a.toNat b.toNat)

private theorem bvXor_toNat {w : Nat} (a b : BitVec w) :
    (bvXor a b).toNat = natXorFuel w a.toNat b.toNat := by
  unfold bvXor
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (natXorFuel_lt w a.toNat b.toNat)

theorem bvXor_comm {w : Nat} (a b : BitVec w) : bvXor a b = bvXor b a := by
  apply BitVec.eq_of_toNat_eq
  rw [bvXor_toNat, bvXor_toNat]
  exact natXorFuel_comm w a.toNat b.toNat

theorem bvXor_assoc {w : Nat} (a b c : BitVec w) :
    bvXor (bvXor a b) c = bvXor a (bvXor b c) := by
  apply BitVec.eq_of_toNat_eq
  rw [bvXor_toNat, bvXor_toNat, bvXor_toNat, bvXor_toNat]
  exact natXorFuel_assoc w a.toNat b.toNat c.toNat

theorem bvXor_shift_shift {w : Nat} (x pad : BitVec w) :
    bvXor (bvXor x pad) pad = x := by
  apply BitVec.eq_of_toNat_eq
  rw [bvXor_toNat, bvXor_toNat, natXorFuel_self_right]
  exact Nat.mod_eq_of_lt x.isLt

private theorem natXorFuel_self (w a : Nat) : natXorFuel w a a = 0 := by
  induction w generalizing a with
  | zero => rfl
  | succ w ih =>
    rw [natXorFuel, ih]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero]

theorem bvXor_self {w : Nat} (x : BitVec w) : bvXor x x = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [bvXor_toNat, natXorFuel_self]
  rfl

end Aurora.Prelude.BoundedXor

namespace Aurora.Prelude

open BoundedXor

/-- A zero input needs no bit recursion. Besides saving work on fresh
lanes this keeps symbolic input words opaque during kernel reduction. -/
@[expose] def boundedXor64 (a b : UInt64) :=
  if a = 0 then b else if b = 0 then a else UInt64.ofBitVec (bvXor a.toBitVec b.toBitVec)

theorem boundedXor64_spec (a b : UInt64) :
    boundedXor64 a b = UInt64.ofBitVec (bvXor a.toBitVec b.toBitVec) := by
  have hz (x : BitVec 64) : bvXor (0 : UInt64).toBitVec x = x := by
    have he := bvXor_shift_shift x x
    rw [bvXor_self] at he
    exact he
  unfold boundedXor64
  split
  · next h => rw [h, hz]
  split
  · next h => rw [h, bvXor_comm, hz]
  rfl

theorem boundedXor64_comm (a b : UInt64) : boundedXor64 a b = boundedXor64 b a := by
  rw [boundedXor64_spec, boundedXor64_spec, bvXor_comm]

theorem boundedXor64_assoc (a b c : UInt64) :
    boundedXor64 (boundedXor64 a b) c = boundedXor64 a (boundedXor64 b c) := by
  simp only [boundedXor64_spec, bvXor_assoc]

theorem boundedXor64_self (a : UInt64) : boundedXor64 a a = 0 := by
  rw [boundedXor64_spec, bvXor_self]
  rfl

theorem boundedXor64_cancel (a b : UInt64) : boundedXor64 (boundedXor64 a b) b = a := by
  rw [boundedXor64_spec, boundedXor64_spec, UInt64.toBitVec_ofBitVec, bvXor_shift_shift]

theorem boundedXor64_zero (a : UInt64) : boundedXor64 a 0 = a := by
  have h := boundedXor64_cancel a a
  rw [boundedXor64_self, boundedXor64_comm] at h
  exact h

private theorem xorFuel_native (w a b : Nat) :
    BoundedXor.natXorFuel w a b = (a ^^^ b) % 2^w := by
  induction w generalizing a b with
  | zero => rw [BoundedXor.natXorFuel, Nat.pow_zero, Nat.mod_one]
  | succ w ih =>
    rw [BoundedXor.natXorFuel, ih, Nat.pow_succ, Nat.mul_comm (2 ^ w) 2,
      Nat.mod_mul, Nat.xor_div_two]
    have low : (a ^^^ b) % 2 = a % 2 ^^^ b % 2 := Nat.xor_mod_two_pow (n := 1)
    rw [low]
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> rw [ha,hb] <;> rfl

/-- The structural executable semantics agrees with the native operation
at every width. The proof can use the library bitwise API. -/
theorem BoundedXor.bvXor_eq_native {w : Nat} (a b : BitVec w) :
    BoundedXor.bvXor a b = a ^^^ b := by
  apply BitVec.eq_of_toNat_eq
  rw [BoundedXor.bvXor, BitVec.toNat_ofNat, xorFuel_native, Nat.mod_mod,
    Nat.mod_eq_of_lt (Nat.xor_lt_two_pow a.isLt b.isLt), BitVec.toNat_xor]

/-- Bounded conjunction for the word evaluator and capability masks. -/
@[expose] def natAndFuel : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | w + 1, a, b =>
    (if a % 2 == 1 && b % 2 == 1 then 1 else 0) + 2 * natAndFuel w (a / 2) (b / 2)

@[expose] def boundedAnd {w : Nat} (a b : BitVec w) : BitVec w :=
  BitVec.ofNat w (natAndFuel w a.toNat b.toNat)

private theorem andFuel_native (w a b : Nat) :
    natAndFuel w a b = (a &&& b) % 2^w := by
  induction w generalizing a b with
  | zero => rw [natAndFuel, Nat.pow_zero, Nat.mod_one]
  | succ w ih =>
    rw [natAndFuel, ih, Nat.pow_succ, Nat.mul_comm (2 ^ w) 2,
      Nat.mod_mul, Nat.and_div_two]
    have low : (a &&& b) % 2 = a % 2 &&& b % 2 := Nat.and_mod_two_pow (n := 1)
    rw [low]
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> rw [ha,hb] <;> rfl

theorem boundedAnd_eq_native {w : Nat} (a b : BitVec w) :
    boundedAnd a b = a &&& b := by
  apply BitVec.eq_of_toNat_eq
  rw [boundedAnd, BitVec.toNat_ofNat, andFuel_native, Nat.mod_mod,
    Nat.mod_eq_of_lt (Nat.and_lt_two_pow _ b.isLt), BitVec.toNat_and]

/-- Bounded disjunction for choice-free bitwise word operations. -/
@[expose] def natOrFuel : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | w + 1, a, b =>
    (if a % 2 == 1 || b % 2 == 1 then 1 else 0) + 2 * natOrFuel w (a / 2) (b / 2)

@[expose] def boundedOr {w : Nat} (a b : BitVec w) : BitVec w :=
  BitVec.ofNat w (natOrFuel w a.toNat b.toNat)

private theorem orFuel_native (w a b : Nat) :
    natOrFuel w a b = (a ||| b) % 2^w := by
  induction w generalizing a b with
  | zero => rw [natOrFuel, Nat.pow_zero, Nat.mod_one]
  | succ w ih =>
    rw [natOrFuel, ih, Nat.pow_succ, Nat.mul_comm (2 ^ w) 2,
      Nat.mod_mul, Nat.or_div_two]
    have low : (a ||| b) % 2 = a % 2 ||| b % 2 := Nat.or_mod_two_pow (n := 1)
    rw [low]
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> rw [ha, hb] <;> rfl

theorem boundedOr_eq_native {w : Nat} (a b : BitVec w) :
    boundedOr a b = a ||| b := by
  apply BitVec.eq_of_toNat_eq
  rw [boundedOr, BitVec.toNat_ofNat, orFuel_native, Nat.mod_mod,
    Nat.mod_eq_of_lt (Nat.or_lt_two_pow a.isLt b.isLt), BitVec.toNat_or]

/-- Choice-free 64-bit conjunction compiled to native `UInt64.land`. -/
@[expose] def boundedAnd64 (a b : UInt64) : UInt64 :=
  if a = 0 then 0 else if b = 0 then 0 else UInt64.ofBitVec (boundedAnd a.toBitVec b.toBitVec)

/-- Choice-free 64-bit disjunction compiled to native `UInt64.lor`. -/
@[expose] def boundedOr64 (a b : UInt64) : UInt64 :=
  if a = 0 then b else if b = 0 then a else UInt64.ofBitVec (boundedOr a.toBitVec b.toBitVec)

/-- Choice-free 64-bit bitwise complement compiled to native `UInt64.complement`. -/
@[inline, expose] def boundedNot64 (a : UInt64) : UInt64 :=
  (0xffffffffffffffff : UInt64) - a

theorem boundedAnd64_eq_native (a b : UInt64) : boundedAnd64 a b = a &&& b := by
  unfold boundedAnd64
  split
  · next h => rw [h]; apply UInt64.eq_of_toBitVec_eq; simp
  split
  · next h => rw [h]; apply UInt64.eq_of_toBitVec_eq; simp
  rw [boundedAnd_eq_native]; rfl

theorem boundedOr64_eq_native (a b : UInt64) : boundedOr64 a b = a ||| b := by
  unfold boundedOr64
  split
  · next h => rw [h]; apply UInt64.eq_of_toBitVec_eq; simp
  split
  · next h => rw [h]; apply UInt64.eq_of_toBitVec_eq; simp
  rw [boundedOr_eq_native]; rfl

private theorem sub_mask_mod (m n : Nat) (hn : n < m + 1) :
    (m + 1 - n + m) % (m + 1) = m + 1 - 1 - n := by
  have hle : n ≤ m := Nat.le_of_lt_succ hn
  have hsum : m + 1 - n + m = (m - n) + (m + 1) := by
    rw [Nat.succ_sub hle, Nat.succ_add]
    rfl
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_succ_of_le (Nat.sub_le m n)),
    Nat.add_sub_cancel m 1]

theorem boundedNot64_eq_native (a : UInt64) : boundedNot64 a = ~~~a := by
  apply UInt64.eq_of_toBitVec_eq
  change (0xffffffffffffffff#64 - a.toBitVec) = ~~~a.toBitVec
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_not]
  have hPow : 2 ^ 64 = 0xffffffffffffffff + 1 := by decide
  have hTop : (0xffffffffffffffff#64).toNat = 0xffffffffffffffff := by decide
  have hlt : a.toBitVec.toNat < 0xffffffffffffffff + 1 := hPow ▸ a.toBitVec.isLt
  rw [hPow, hTop]
  exact sub_mask_mod 0xffffffffffffffff a.toBitVec.toNat hlt

/-- The proof-side bounded word operation agrees with the native XOR used
by the unboxed Keccak state. No bit recursion is needed by the executable. -/
theorem boundedXor64_eq_native (a b : UInt64) : boundedXor64 a b = a ^^^ b := by
  rw [boundedXor64_spec, BoundedXor.bvXor_eq_native]
  rfl

/-- Compile the bounded semantics to the library word operations. These
rewrites are proved for every input and pinned by the executable linter. -/
@[csimp] theorem BoundedXor.bvXor_csimp : @BoundedXor.bvXor = @BitVec.xor := by
  funext w a b
  exact BoundedXor.bvXor_eq_native a b

@[csimp] theorem boundedAnd_csimp : @boundedAnd = @BitVec.and := by
  funext w a b
  exact boundedAnd_eq_native a b

@[csimp] theorem boundedOr_csimp : @boundedOr = @BitVec.or := by
  funext w a b
  exact boundedOr_eq_native a b

@[csimp] theorem boundedXor64_csimp : boundedXor64 = UInt64.xor := by
  funext a b
  exact boundedXor64_eq_native a b

@[csimp] theorem boundedAnd64_csimp : boundedAnd64 = UInt64.land := by
  funext a b
  exact boundedAnd64_eq_native a b

@[csimp] theorem boundedOr64_csimp : boundedOr64 = UInt64.lor := by
  funext a b
  exact boundedOr64_eq_native a b

@[csimp] theorem boundedNot64_csimp : boundedNot64 = UInt64.complement := by
  funext a
  exact boundedNot64_eq_native a

end Aurora.Prelude

end
