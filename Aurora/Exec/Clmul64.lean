module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Syntax
public import Aurora.Exec.FieldsSoA.GF64Inverse

set_option autoImplicit false
set_option maxRecDepth 8192

public section

namespace Aurora.Exec.FieldsSoA

open Aurora.Core.Syntax

/-! # Carryless multiplication and squaring for `GF64Exec` ($\mathbb{F}_{2^{64}}$ mod $X^{64} + X^4 + X^3 + X + 1$) -/

/-- Reduce the high 64 bits `hi` (representing $X^{64} \cdot \mathrm{hi}$) modulo
$X^{64} + X^4 + X^3 + X + 1$ (`0x1b`) using 9 shifts and XORs. -/
@[inline, expose] def reduceHi_0x1b (hi : UInt64) : UInt64 :=
  let midLo := (hi <<< 4) ^^^ (hi <<< 3) ^^^ (hi <<< 1) ^^^ hi
  let ov := (hi >>> 60) ^^^ (hi >>> 61) ^^^ (hi >>> 63)
  let topFold := (ov <<< 4) ^^^ (ov <<< 3) ^^^ (ov <<< 1) ^^^ ov
  midLo ^^^ topFold

/-- 9-shift polynomial reduction of a 128-bit carryless product `(lo, hi)` modulo
$X^{64} + X^4 + X^3 + X + 1$ (`0x1b`). -/
@[inline, expose] def reduce128_0x1b (lo hi : UInt64) : UInt64 :=
  let midLo := (hi <<< 4) ^^^ (hi <<< 3) ^^^ (hi <<< 1) ^^^ hi
  let ov := (hi >>> 60) ^^^ (hi >>> 61) ^^^ (hi >>> 63)
  let topFold := (ov <<< 4) ^^^ (ov <<< 3) ^^^ (ov <<< 1) ^^^ ov
  lo ^^^ midLo ^^^ topFold

/-- Tail-recursive shift-accumulate carryless multiplication loop producing `(lo, hi)`. -/
@[expose] def clmul64Loop : Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 × UInt64
  | 0, _, _, _, lo, hi => (lo, hi)
  | k + 1, a, bLo, bHi, lo, hi =>
    let bit := (a &&& 1) != 0
    let lo' := if bit then lo ^^^ bLo else lo
    let hi' := if bit then hi ^^^ bHi else hi
    clmul64Loop k (a >>> 1) (bLo <<< 1) ((bHi <<< 1) ^^^ (bLo >>> 63)) lo' hi'

/-- Wide 64×64 → 128-bit carryless multiplication `(lo, hi)` over `UInt64`. -/
@[inline, expose] def clmul64 (a b : UInt64) : UInt64 × UInt64 :=
  clmul64Loop 64 a b 0 0 0

/-- Unboxed `UInt64` multiplication in $\mathbb{F}_{2^{64}} = \mathbb{F}_2[X]/(X^{64}+X^4+X^3+X+1)$. -/
@[inline, expose] def gf64MulExec (a b : UInt64) : UInt64 :=
  let p := clmul64 a b
  reduce128_0x1b p.1 p.2

/-- Spread the low 32 bits of `x` into even bit positions `0, 2, …, 62` of a 64-bit word. -/
@[inline, expose] def spread32To64 (x : UInt64) : UInt64 :=
  let x0 := x &&& 0x00000000FFFFFFFF
  let x1 := (x0 ^^^ (x0 <<< 16)) &&& 0x0000FFFF0000FFFF
  let x2 := (x1 ^^^ (x1 <<< 8))  &&& 0x00FF00FF00FF00FF
  let x3 := (x2 ^^^ (x2 <<< 4))  &&& 0x0F0F0F0F0F0F0F0F
  let x4 := (x3 ^^^ (x3 <<< 2))  &&& 0x3333333333333333
  (x4 ^^^ (x4 <<< 1)) &&& 0x5555555555555555

/-- Fast bit-interleave squaring in $\mathbb{F}_{2^{64}}$ (0 loops, 1 reduction). -/
@[inline, expose] def gf64SqExec (a : UInt64) : UInt64 :=
  reduce128_0x1b (spread32To64 a) (spread32To64 (a >>> 32))

/-- Iterated squaring $a^{2^n}$ in $\mathbb{F}_{2^{64}}$. -/
@[expose] def gf64SqN : Nat → UInt64 → UInt64
  | 0, a => a
  | n + 1, a => gf64SqN n (gf64SqExec a)

/-- Binary square-and-multiply exponentiation loop in $\mathbb{F}_{2^{64}}$. -/
@[expose] def gf64PowLoop : Nat → UInt64 → UInt64 → UInt64 → UInt64
  | 0, _, _, acc => acc
  | k + 1, base, exp, acc =>
    let acc' := if (exp &&& 1) != 0 then gf64MulExec acc base else acc
    gf64PowLoop k (gf64SqExec base) (exp >>> 1) acc'

/-- Compute $a^{\mathrm{exp}}$ in $\mathbb{F}_{2^{64}}$. -/
@[inline, expose] def gf64PowExec (a exp : UInt64) : UInt64 :=
  gf64PowLoop 64 a exp 1

/-- Multiplicative inverse $a^{2^{64} - 2}$ in $\mathbb{F}_{2^{64}}$ via Itoh–Tsujii addition chain
(only 10 multiplications + 63 fast bit-interleave squarings; returns `0` on `0`). -/
@[expose] def gf64InvExec (a : UInt64) : UInt64 :=
  GF64Inverse.itoh gf64MulExec gf64SqExec gf64SqN a

/-! ## $\mathbb{F}_2$-Linearity & `BitVec 64` Bridge Lemmas -/

private local instance : Std.Associative GF2_64.add := ⟨GF2_64.add_assoc⟩
private local instance : Std.Commutative GF2_64.add := ⟨GF2_64.add_comm⟩
private local instance : Std.Associative GF2_64.mul := ⟨GF2_64.mul_assoc⟩
private local instance : Std.Commutative GF2_64.mul := ⟨GF2_64.mul_comm⟩

private theorem u64_toBitVec_shl (x s : UInt64) :
    (x <<< s).toBitVec = x.toBitVec <<< (s.toNat % 64) := by
  rw [UInt64.toBitVec_shiftLeft]; rfl

private theorem u64_toBitVec_shr (x s : UInt64) :
    (x >>> s).toBitVec = x.toBitVec >>> (s.toNat % 64) := by
  rw [UInt64.toBitVec_shiftRight]; rfl

open UInt64 renaming xor_zero → u64_xor_zero
open UInt64 renaming shiftRight_xor → u64_shiftRight_xor
open BitVec renaming shiftLeft_xor_distrib → bv64_shiftLeft_xor

private theorem u64_and_xor (a b m : UInt64) :
    (a ^^^ b) &&& m = (a &&& m) ^^^ (b &&& m) := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_xor, BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> cases m.toBitVec.getLsbD i <;> rfl

private def gf64PrefixXor (v : BitVec 64) : Nat → GF2_64
  | 0 => GF2_64.zero
  | k + 1 =>
    let prev := gf64PrefixXor v k
    if v.getLsbD k then GF2_64.add prev ⟨1#64 <<< k⟩ else prev

private theorem gf64PrefixXor_getLsbD (v : BitVec 64) :
    (k j : Nat) → j < 64 →
    (gf64PrefixXor v k).val.getLsbD j = (decide (j < k) && v.getLsbD j)
  | 0, j, _ => by simp [gf64PrefixXor, GF2_64.zero]
  | k + 1, j, hj => by
    dsimp only [gf64PrefixXor]
    have ih := gf64PrefixXor_getLsbD v k j hj
    cases hv : v.getLsbD k with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ih]
      by_cases hjk : j = k
      · subst hjk; simp [hv]
      · have hIff : (j < k + 1) ↔ (j < k) := by omega
        by_cases hlt : j < k
        · simp [hlt, hIff.mpr hlt]
        · have hlt' : ¬ (j < k + 1) := fun h => hlt (hIff.mp h)
          simp [hlt, hlt']
    | true =>
      simp only [↓reduceIte, GF2_64.add, BitVec.getLsbD_xor, ih]
      by_cases hjk : j = k
      · subst hjk
        have hBit1 : (1#64 <<< j).getLsbD j = true := by simp [hj]
        simp [Nat.lt_irrefl, hBit1, hv]
      · have hBit0 : (1#64 <<< k).getLsbD j = false := by
          simp only [BitVec.getLsbD_shiftLeft, hj, decide_true, Bool.true_and]
          by_cases hlt : j < k
          · simp [hlt]
          · have hNe : j - k ≠ 0 := by omega
            simp [hlt, BitVec.getLsbD_one, hNe]
        have hIff : (j < k + 1) ↔ (j < k) := by omega
        by_cases hlt : j < k
        · simp [hlt, hIff.mpr hlt, hBit0]
        · have hlt' : ¬ (j < k + 1) := fun h => hlt (hIff.mp h)
          simp [hlt, hlt', hBit0]

private theorem gf64PrefixXor_full (a : GF2_64) : gf64PrefixXor a.val 64 = a := by
  rcases a with ⟨av⟩
  change GF2_64.mk (gf64PrefixXor av 64).val = ⟨av⟩
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [gf64PrefixXor_getLsbD av 64 j hj]
  simp [hj]

private theorem gf64_linear_eq_on_prefix (f g : GF2_64 → GF2_64)
    (hf0 : f GF2_64.zero = GF2_64.zero) (hg0 : g GF2_64.zero = GF2_64.zero)
    (hfAdd : ∀ x y, f (GF2_64.add x y) = GF2_64.add (f x) (f y))
    (hgAdd : ∀ x y, g (GF2_64.add x y) = GF2_64.add (g x) (g y))
    (hBasis : ∀ k : Fin 64, f ⟨1#64 <<< k.val⟩ = g ⟨1#64 <<< k.val⟩)
    (v : BitVec 64) :
    (k : Nat) → k ≤ 64 → f (gf64PrefixXor v k) = g (gf64PrefixXor v k)
  | 0, _ => by dsimp only [gf64PrefixXor]; rw [hf0, hg0]
  | k + 1, hk => by
    dsimp only [gf64PrefixXor]
    have ih := gf64_linear_eq_on_prefix f g hf0 hg0 hfAdd hgAdd hBasis v k (Nat.le_of_succ_le hk)
    cases v.getLsbD k with
    | false => exact ih
    | true => simp only [↓reduceIte, hfAdd, hgAdd, ih, hBasis ⟨k, hk⟩]

theorem gf64_linear_eq (f g : GF2_64 → GF2_64)
    (hf0 : f GF2_64.zero = GF2_64.zero) (hg0 : g GF2_64.zero = GF2_64.zero)
    (hfAdd : ∀ x y, f (GF2_64.add x y) = GF2_64.add (f x) (f y))
    (hgAdd : ∀ x y, g (GF2_64.add x y) = GF2_64.add (g x) (g y))
    (hBasis : ∀ k : Fin 64, f ⟨1#64 <<< k.val⟩ = g ⟨1#64 <<< k.val⟩)
    (a : GF2_64) : f a = g a := by
  have h := gf64_linear_eq_on_prefix f g hf0 hg0 hfAdd hgAdd hBasis a.val 64 (Nat.le_refl 64)
  rwa [gf64PrefixXor_full] at h

private theorem reduceHi_0x1b_zero : reduceHi_0x1b 0 = 0 := by decide

private theorem reduceHi_0x1b_xor (a b : UInt64) :
    reduceHi_0x1b (a ^^^ b) = reduceHi_0x1b a ^^^ reduceHi_0x1b b := by
  unfold reduceHi_0x1b
  dsimp only
  simp only [UInt64.shiftLeft_xor, UInt64.shiftRight_xor]
  ac_rfl

private theorem reduce128_0x1b_eq_xor (lo hi : UInt64) :
    reduce128_0x1b lo hi = lo ^^^ reduceHi_0x1b hi := by
  unfold reduce128_0x1b reduceHi_0x1b
  dsimp only
  ac_rfl

/-- Linearity of `reduce128_0x1b` under 128-bit XOR accumulation (enables 3-reduction Karatsuba). -/
theorem reduce128_0x1b_xor (lo₁ hi₁ lo₂ hi₂ : UInt64) :
    reduce128_0x1b (lo₁ ^^^ lo₂) (hi₁ ^^^ hi₂) =
      reduce128_0x1b lo₁ hi₁ ^^^ reduce128_0x1b lo₂ hi₂ := by
  rw [reduce128_0x1b_eq_xor, reduce128_0x1b_eq_xor, reduce128_0x1b_eq_xor, reduceHi_0x1b_xor]
  ac_rfl

private theorem reduceHi_0x1b_basis :
    ∀ k : Fin 64,
      (⟨(reduceHi_0x1b (UInt64.ofBitVec (1#64 <<< k.val))).toBitVec⟩ : GF2_64) =
        GF2_64.mul ⟨0x1b#64⟩ ⟨1#64 <<< k.val⟩ := by
  have hBv : ∀ k : Fin 64,
      (reduceHi_0x1b (UInt64.ofBitVec (1#64 <<< k.val))).toBitVec =
        (GF2_64.mul ⟨0x1b#64⟩ ⟨1#64 <<< k.val⟩).val := by
    decide
  intro k
  exact congrArg GF2_64.mk (hBv k)

private theorem reduceHi_0x1b_eq_mul_0x1b (hi : UInt64) :
    (⟨(reduceHi_0x1b hi).toBitVec⟩ : GF2_64) = GF2_64.mul ⟨0x1b#64⟩ ⟨hi.toBitVec⟩ := by
  let f : GF2_64 → GF2_64 := fun x => ⟨(reduceHi_0x1b (UInt64.ofBitVec x.val)).toBitVec⟩
  let g : GF2_64 → GF2_64 := fun x => GF2_64.mul ⟨0x1b#64⟩ x
  have hfg : f ⟨hi.toBitVec⟩ = g ⟨hi.toBitVec⟩ := by
    apply gf64_linear_eq f g
    · exact congrArg GF2_64.mk (by decide)
    · exact GF2_64.mul_zero ⟨0x1b#64⟩
    · intro x y
      dsimp only [f, GF2_64.add]
      have hOf : UInt64.ofBitVec (x.val ^^^ y.val) =
          UInt64.ofBitVec x.val ^^^ UInt64.ofBitVec y.val :=
        UInt64.toBitVec_inj.mp (by simp)
      rw [hOf, reduceHi_0x1b_xor]
      simp only [UInt64.toBitVec_xor]
    · intro x y
      exact GF2_64.left_distrib ⟨0x1b#64⟩ x y
    · exact reduceHi_0x1b_basis
  simpa [f, g] using hfg

private theorem mulX_eq_mul_two (a : GF2_64) :
    (⟨GF2_64.mulX a.val⟩ : GF2_64) = GF2_64.mul ⟨2#64⟩ a := by
  let f : GF2_64 → GF2_64 := fun x => ⟨GF2_64.mulX x.val⟩
  let g : GF2_64 → GF2_64 := fun x => GF2_64.mul ⟨2#64⟩ x
  have hBasis : ∀ k : Fin 64, GF2_64.mulX (1#64 <<< k.val) = (GF2_64.mul ⟨2#64⟩ ⟨1#64 <<< k.val⟩).val := by
    decide
  apply gf64_linear_eq f g
  · exact congrArg GF2_64.mk (by decide)
  · exact GF2_64.mul_zero ⟨2#64⟩
  · intro x y
    dsimp only [f, GF2_64.add]
    congr 1
    unfold GF2_64.mulX
    rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last,
      BitVec.getLsbD_xor, bv64_shiftLeft_xor]
    cases x.val.getLsbD 63 <;> cases y.val.getLsbD 63
    · simp
    · simp only [Bool.false_xor, ↓reduceIte, Bool.false_eq_true]; ac_rfl
    · simp only [Bool.true_xor, Bool.not_false, ↓reduceIte, Bool.false_eq_true]; ac_rfl
    · simp only [Bool.true_xor, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hSelf : (GF2_64.polyRed ^^^ GF2_64.polyRed) = 0#64 := BitVec.xor_self
      calc (x.val <<< 1) ^^^ (y.val <<< 1)
          = (x.val <<< 1) ^^^ (y.val <<< 1) ^^^ 0#64 := BitVec.xor_zero.symm
        _ = (x.val <<< 1) ^^^ (y.val <<< 1) ^^^ (GF2_64.polyRed ^^^ GF2_64.polyRed) := by rw [hSelf]
        _ = ((x.val <<< 1) ^^^ GF2_64.polyRed) ^^^ ((y.val <<< 1) ^^^ GF2_64.polyRed) := by ac_rfl
  · intro x y; exact GF2_64.left_distrib ⟨2#64⟩ x y
  · intro k; exact congrArg GF2_64.mk (hBasis k)

private theorem reduceHi_mulX_comm (x : GF2_64) :
    GF2_64.mul ⟨0x1b#64⟩ ⟨GF2_64.mulX x.val⟩ = ⟨GF2_64.mulX (GF2_64.mul ⟨0x1b#64⟩ x).val⟩ := by
  rw [mulX_eq_mul_two x, mulX_eq_mul_two (GF2_64.mul ⟨0x1b#64⟩ x)]
  rw [← GF2_64.mul_assoc, GF2_64.mul_comm ⟨0x1b#64⟩ ⟨2#64⟩, GF2_64.mul_assoc]

private theorem u64_shr63_eq (x : UInt64) :
    (x >>> 63) = if x.toBitVec.msb then 1 else 0 := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [u64_toBitVec_shr]
  have hMod : (63 : UInt64).toNat % 64 = 63 := by decide
  rw [hMod, BitVec.getLsbD_ushiftRight, BitVec.msb_eq_getLsbD_last]
  by_cases hi0 : i = 0
  · subst hi0
    cases x.toBitVec.getLsbD 63 <;> simp
  · have hGe : 64 ≤ 63 + i := by omega
    have hOut : x.toBitVec.getLsbD (63 + i) = false := BitVec.getLsbD_of_ge _ _ hGe
    cases x.toBitVec.getLsbD 63
    · simp [hOut]
    · simp [hOut, hi0]

private theorem reduce128_step_mulX (bLo bHi : UInt64) (hHiMsb : bHi.toBitVec.msb = false) :
    (⟨(reduce128_0x1b (bLo <<< 1) ((bHi <<< 1) ^^^ (bLo >>> 63))).toBitVec⟩ : GF2_64) =
      ⟨GF2_64.mulX (reduce128_0x1b bLo bHi).toBitVec⟩ := by
  rw [reduce128_0x1b_eq_xor, reduce128_0x1b_eq_xor, reduceHi_0x1b_xor]
  have hMod1 : (1 : UInt64).toNat % 64 = 1 := by decide
  have hLoPart :
      (⟨((bLo <<< 1) ^^^ reduceHi_0x1b (bLo >>> 63)).toBitVec⟩ : GF2_64) =
        ⟨GF2_64.mulX bLo.toBitVec⟩ := by
    rw [u64_shr63_eq]
    unfold GF2_64.mulX
    cases hMsb : bLo.toBitVec.msb
    · simp only [Bool.false_eq_true, ↓reduceIte, reduceHi_0x1b_zero, u64_xor_zero]
      congr 1
    · simp only [↓reduceIte]
      have hRed1 : (reduceHi_0x1b 1).toBitVec = GF2_64.polyRed := by decide
      congr 1
  have hHiShift : (⟨(bHi <<< 1).toBitVec⟩ : GF2_64) = ⟨GF2_64.mulX bHi.toBitVec⟩ := by
    unfold GF2_64.mulX
    rw [hHiMsb]
    simp only [Bool.false_eq_true, ↓reduceIte]
    congr 1
  have hHiPart :
      (⟨(reduceHi_0x1b (bHi <<< 1)).toBitVec⟩ : GF2_64) =
        ⟨GF2_64.mulX (reduceHi_0x1b bHi).toBitVec⟩ := by
    rw [reduceHi_0x1b_eq_mul_0x1b (bHi <<< 1), hHiShift, reduceHi_mulX_comm ⟨bHi.toBitVec⟩,
        ← reduceHi_0x1b_eq_mul_0x1b bHi]
  have hMulXXor :
      (⟨GF2_64.mulX (bLo ^^^ reduceHi_0x1b bHi).toBitVec⟩ : GF2_64) =
        GF2_64.add ⟨GF2_64.mulX bLo.toBitVec⟩ ⟨GF2_64.mulX (reduceHi_0x1b bHi).toBitVec⟩ := by
    have h1 := mulX_eq_mul_two (GF2_64.add ⟨bLo.toBitVec⟩ ⟨(reduceHi_0x1b bHi).toBitVec⟩)
    rw [GF2_64.left_distrib, ← mulX_eq_mul_two, ← mulX_eq_mul_two] at h1
    simpa [GF2_64.add, UInt64.toBitVec_xor] using h1
  rw [hMulXXor, ← hLoPart, ← hHiPart]
  simp only [GF2_64.add, UInt64.toBitVec_xor]
  congr 1
  ac_rfl

private theorem u64_bit0_eq (a : UInt64) : ((a &&& 1) != 0) = a.toBitVec.getLsbD 0 := by
  have hMask : a &&& 1 = if a.toBitVec.getLsbD 0 then 1 else 0 := by
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and]
    by_cases hi0 : i = 0
    · subst hi0
      have h1 : (1 : UInt64).toBitVec.getLsbD 0 = true := by decide
      rw [h1, Bool.and_true]
      cases a.toBitVec.getLsbD 0 <;> decide
    · have h1 : (1 : UInt64).toBitVec.getLsbD i = false := by
        change (1#64 : BitVec 64).getLsbD i = false
        rw [BitVec.getLsbD_one]
        simp [hi0]
      rw [h1, Bool.and_false]
      cases a.toBitVec.getLsbD 0
      · simp
      · exact h1.symm
  rw [hMask]
  cases a.toBitVec.getLsbD 0 <;> decide

private theorem clmul64Loop_refines :
    (k : Nat) → k ≤ 64 →
    (a bLo bHi lo hi : UInt64) →
    (∀ j : Nat, 64 - k ≤ j → bHi.toBitVec.getLsbD j = false) →
    (⟨(reduce128_0x1b (clmul64Loop k a bLo bHi lo hi).1
        (clmul64Loop k a bLo bHi lo hi).2).toBitVec⟩ : GF2_64) =
      GF2_64.add ⟨(reduce128_0x1b lo hi).toBitVec⟩
        ⟨GF2_64.mulAux k a.toBitVec (reduce128_0x1b bLo bHi).toBitVec⟩
  | 0, _, _, _, _, lo, hi, _ => by
    simp only [clmul64Loop, GF2_64.mulAux, GF2_64.add, BitVec.xor_zero]
  | k + 1, hk, a, bLo, bHi, lo, hi, hHiZero => by
    unfold clmul64Loop
    dsimp only
    have hHiMsb : bHi.toBitVec.msb = false := by
      rw [BitVec.msb_eq_getLsbD_last]
      exact hHiZero 63 (by omega)
    have hMod1 : (1 : UInt64).toNat % 64 = 1 := by decide
    have hMod63 : (63 : UInt64).toNat % 64 = 63 := by decide
    have hNextZero : ∀ j : Nat, 64 - k ≤ j →
        ((bHi <<< 1) ^^^ (bLo >>> 63)).toBitVec.getLsbD j = false := by
      intro j hj
      have hjPos : 1 ≤ j := by omega
      rw [UInt64.toBitVec_xor, u64_toBitVec_shl, u64_toBitVec_shr, hMod1, hMod63,
          BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
      have hNotLt : ¬ (j < 1) := by omega
      have hLeft : bHi.toBitVec.getLsbD (j - 1) = false := hHiZero (j - 1) (by omega)
      have hRight : bLo.toBitVec.getLsbD (63 + j) = false :=
        BitVec.getLsbD_of_ge _ _ (by omega)
      simp [hNotLt, hLeft, hRight]
    have ih := clmul64Loop_refines k (Nat.le_of_succ_le hk)
      (a >>> 1) (bLo <<< 1) ((bHi <<< 1) ^^^ (bLo >>> 63))
      (if ((a &&& 1) != 0) then lo ^^^ bLo else lo)
      (if ((a &&& 1) != 0) then hi ^^^ bHi else hi)
      hNextZero
    rw [ih]
    have hStep := reduce128_step_mulX bLo bHi hHiMsb
    have hStepVal : (reduce128_0x1b (bLo <<< 1) ((bHi <<< 1) ^^^ (bLo >>> 63))).toBitVec =
        GF2_64.mulX (reduce128_0x1b bLo bHi).toBitVec := congrArg GF2_64.val hStep
    have hShrA : (a >>> 1).toBitVec = a.toBitVec >>> 1 := by
      rw [u64_toBitVec_shr, hMod1]
    rw [hStepVal, hShrA, u64_bit0_eq]
    cases hBit : a.toBitVec.getLsbD 0
    · simp only [GF2_64.mulAux, hBit, Bool.false_eq_true, ↓reduceIte]
    · simp only [GF2_64.mulAux, hBit, ↓reduceIte, reduce128_0x1b_xor, GF2_64.add, UInt64.toBitVec_xor]
      congr 1
      ac_rfl

/-- **Exact `GF2_64` Multiplication Refinement (`gf64MulExec_eq_syntax`):**
Unboxed `clmul64` + 5-shift `reduce128_0x1b` computes the exact same product as
`Aurora.Core.Syntax.GF2_64.mul` for all `a b : UInt64` (zero `bv_decide`). -/
theorem gf64MulExec_eq_syntax (a b : UInt64) :
    GF2_64.mul ⟨a.toBitVec⟩ ⟨b.toBitVec⟩ = ⟨(gf64MulExec a b).toBitVec⟩ := by
  unfold gf64MulExec clmul64
  have hZero : ∀ j : Nat, 64 - 64 ≤ j → (0 : UInt64).toBitVec.getLsbD j = false := by
    intro j _
    simp
  have hRef := clmul64Loop_refines 64 (Nat.le_refl 64) a b 0 0 0 hZero
  have hRed00 : reduce128_0x1b 0 0 = 0 := by decide
  have hRedB0 : reduce128_0x1b b 0 = b := by
    rw [reduce128_0x1b_eq_xor, reduceHi_0x1b_zero, u64_xor_zero]
  rw [hRed00, hRedB0] at hRef
  rw [hRef]
  simp only [GF2_64.mul, GF2_64.add, UInt64.toBitVec_zero, BitVec.zero_xor]

private theorem spread32To64_zero : spread32To64 0 = 0 := by decide

private theorem spreadStep_xor (k m a b : UInt64) :
    (((a ^^^ b) ^^^ ((a ^^^ b) <<< k)) &&& m) =
      ((a ^^^ (a <<< k)) &&& m) ^^^ ((b ^^^ (b <<< k)) &&& m) := by
  rw [UInt64.shiftLeft_xor]
  have hRearr : (a ^^^ b) ^^^ ((a <<< k) ^^^ (b <<< k)) = (a ^^^ (a <<< k)) ^^^ (b ^^^ (b <<< k)) := by
    ac_rfl
  rw [hRearr, u64_and_xor]

private theorem spread32To64_xor (a b : UInt64) :
    spread32To64 (a ^^^ b) = spread32To64 a ^^^ spread32To64 b := by
  unfold spread32To64
  dsimp only
  rw [u64_and_xor a b, spreadStep_xor, spreadStep_xor, spreadStep_xor, spreadStep_xor, spreadStep_xor]

set_option maxRecDepth 4096 in
private theorem gf64SqExec_basis :
    ∀ k : Fin 64,
      (gf64SqExec (UInt64.ofBitVec (1#64 <<< k.val))).toBitVec =
        (GF2_64.mul ⟨1#64 <<< k.val⟩ ⟨1#64 <<< k.val⟩).val := by
  decide

/-- **Bit-Interleave Squaring Refinement (`gf64SqExec_eq_mul_self`):**
Fast 0-loop `gf64SqExec a` equals `gf64MulExec a a` for every `a : UInt64`. -/
theorem gf64SqExec_eq_mul_self (a : UInt64) : gf64SqExec a = gf64MulExec a a := by
  apply UInt64.toBitVec_inj.mp
  have hSq : (⟨(gf64SqExec a).toBitVec⟩ : GF2_64) = GF2_64.mul ⟨a.toBitVec⟩ ⟨a.toBitVec⟩ := by
    let f : GF2_64 → GF2_64 := fun x => ⟨(gf64SqExec (UInt64.ofBitVec x.val)).toBitVec⟩
    let g : GF2_64 → GF2_64 := fun x => GF2_64.mul x x
    have hfg : f ⟨a.toBitVec⟩ = g ⟨a.toBitVec⟩ := by
      apply gf64_linear_eq f g
      · exact congrArg GF2_64.mk (by decide)
      · exact GF2_64.mul_zero GF2_64.zero
      · intro x y
        dsimp only [f, GF2_64.add]
        have hOf : UInt64.ofBitVec (x.val ^^^ y.val) =
            UInt64.ofBitVec x.val ^^^ UInt64.ofBitVec y.val :=
          UInt64.toBitVec_inj.mp (by simp)
        rw [hOf]
        unfold gf64SqExec
        rw [u64_shiftRight_xor, spread32To64_xor, spread32To64_xor, reduce128_0x1b_xor]
        simp only [UInt64.toBitVec_xor]
      · intro x y
        dsimp only [g]
        rw [GF2_64.left_distrib, GF2_64.right_distrib, GF2_64.right_distrib, GF2_64.mul_comm y x]
        have hCancel :
            GF2_64.add (GF2_64.add (GF2_64.mul x x) (GF2_64.mul x y))
              (GF2_64.add (GF2_64.mul x y) (GF2_64.mul y y)) =
            GF2_64.add (GF2_64.mul x x) (GF2_64.mul y y) := by
          rw [GF2_64.add_assoc, ← GF2_64.add_assoc (GF2_64.mul x y), GF2_64.char2_add_self,
              GF2_64.zero_add]
        exact hCancel
      · intro k; exact congrArg GF2_64.mk (gf64SqExec_basis k)
    simpa [f, g] using hfg
  rw [gf64MulExec_eq_syntax] at hSq
  exact congrArg GF2_64.val hSq

set_option maxRecDepth 8192 in
/-- Concrete Itoh–Tsujii inversion verification witnesses in $\mathbb{F}_{2^{64}}$. -/
theorem gf64InvExec_witness :
    gf64MulExec 2 (gf64InvExec 2) = 1 ∧
    gf64MulExec 0xdeadbeefcafebabe (gf64InvExec 0xdeadbeefcafebabe) = 1 ∧
    gf64InvExec 0 = 0 := by
  decide

end Aurora.Exec.FieldsSoA
end
