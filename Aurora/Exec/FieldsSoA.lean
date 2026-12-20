module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Syntax
public import Aurora.Proof.MBP
public import Aurora.Prelude.Basic
public import Aurora.Proof.FoldCore

/-!
# `Aurora.Exec.FieldsSoA` — Fast Unboxed `UInt64` / `Array UInt64` Binary-Tower & `Fp61` Field Engine

Provides Brick C-Prove Layer 1's allocation-free, unboxed `UInt64` / `Array UInt64` arithmetic and
Structure-of-Arrays (SoA) vector kernels directly refining `Aurora.Core.Syntax` and
`Aurora.Proof.MBP` with **zero `Lean` imports, zero `sorry`, zero `bv_decide`, zero
`native_decide`, and zero `Classical.choice` in `Type`**:

1. **Unboxed `GF64Exec` ($\mathbb{F}_{2^{64}} = \mathbb{F}_2[X]/(X^{64} + X^4 + X^3 + X + 1)$):**
   - Allocation-free `clmul64 : UInt64 → UInt64 → UInt64 × UInt64`, 5-shift polynomial reduction
     `reduce128_0x1b`, `gf64MulExec`, bit-interleave `gf64SqExec`, `gf64PowExec`, and 10-mul
     Itoh–Tsujii `gf64InvExec`;
   - Exact refinement `gf64MulExec_eq_syntax` and `gf64SqExec_eq_mul_self` proved purely by
     $\mathbb{F}_2$-linearity and loop induction in the kernel.

2. **Packed `GF192Word` & `SoA3GF192` ($\mathbb{F}_{2^{192}} = \mathbb{F}_{2^{64}}[Z]/(Z^3 + Z + 1)$):**
   - 6-`clmul64` Karatsuba `gf192MulExec` accumulating 128-bit `(lo, hi)` XORs before calling
     `reduce128_0x1b` only 3 times, proved exact in `gf192MulExec_eq_syntax`;
   - 3-lane unboxed `SoA3GF192` (`l0 l1 l2 : Array UInt64`) with `soa3Xor`, `soa3Mul`, `soa3Scale`,
     `soa3Dot`, `soa3FoldLayer`, and rate-$1/2$ additive LCH Reed–Solomon encoding
     `soa3EncodeRsRateHalf` / `soa3AdditiveNtt` / `soa3AdditiveIntt`.

3. **Artin–Schreier `GF128AS`, `GF256Word`, & `SoA4GF256` ($\mathbb{F}_{2^{256}}$):**
   - Zero-constant-CLMUL `mulX63Exec`, 3-`clmul64` `gf128AsMulExec` ($U^2 + U + X^{63} = 0$),
     9-`clmul64` `gf256MulExec` ($V^2 + V + X^{63} U = 0$);
   - Lawful `gf128AsRingModel`, `gf256RingModel : CommRingModel GF256Word`, `gf256_char2_add_self`,
     and 4-lane `SoA4GF256` (`soa4Xor`, `soa4Mul`, `soa4Scale`, `soa4Dot`, `soa4FoldLayer`).

4. **Unboxed `Fp61Exec` ($p_{61} = 2^{61} - 2^{54} + 1 = 127 \cdot 2^{54} + 1$):**
   - Zero-`Nat` 32-bit split `u64 × u64 → 122-bit` product + exact base-$2^{54}$ division-by-127
     modular reduction (`fp61MulExec`, `fp61AddExec`, `fp61SubExec`, `fp61NegExec`), proved exact
     against `Aurora.Core.Syntax.Fp61` (`fp61AddExec_eq_syntax`, `fp61MulExec_eq_syntax`), plus
     `Array UInt64` vector kernels (`fp61VecAdd`, `fp61VecMul`, `fp61VecDot`, `fp61FoldLayer`).
-/

set_option autoImplicit false
set_option maxRecDepth 8192

public section

namespace Aurora.Exec.FieldsSoA

open Aurora.Core.Syntax
open Aurora.Proof.MBP

/-! ## 1. Unboxed `GF64Exec` ($\mathbb{F}_{2^{64}}$ mod $X^{64} + X^4 + X^3 + X + 1$) -/

/-- Reduce the high 64 bits `hi` (representing $X^{64} \cdot \mathrm{hi}$) modulo
$X^{64} + X^4 + X^3 + X + 1$ (`0x1b`) using 5 shifts and XORs. -/
@[inline, expose] def reduceHi_0x1b (hi : UInt64) : UInt64 :=
  let midLo := (hi <<< 4) ^^^ (hi <<< 3) ^^^ (hi <<< 1) ^^^ hi
  let ov := (hi >>> 60) ^^^ (hi >>> 61) ^^^ (hi >>> 63)
  let topFold := (ov <<< 4) ^^^ (ov <<< 3) ^^^ (ov <<< 1) ^^^ ov
  midLo ^^^ topFold

/-- 5-shift polynomial reduction of a 128-bit carryless product `(lo, hi)` modulo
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

/-- Allocation-free 64×64 → 128-bit carryless multiplication `(lo, hi)` over `UInt64`. -/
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
  let t2  := gf64MulExec (gf64SqExec a) a
  let t3  := gf64MulExec (gf64SqExec t2) a
  let t6  := gf64MulExec (gf64SqN 3 t3) t3
  let t7  := gf64MulExec (gf64SqExec t6) a
  let t14 := gf64MulExec (gf64SqN 7 t7) t7
  let t15 := gf64MulExec (gf64SqExec t14) a
  let t30 := gf64MulExec (gf64SqN 15 t15) t15
  let t31 := gf64MulExec (gf64SqExec t30) a
  let t62 := gf64MulExec (gf64SqN 31 t31) t31
  let t63 := gf64MulExec (gf64SqExec t62) a
  gf64SqExec t63

/-! ### Private $\mathbb{F}_2$-Linearity & `BitVec 64` Bridge Lemmas -/

private local instance : Std.Associative (α := BitVec 64) (· ^^^ ·) := ⟨BitVec.xor_assoc⟩
private local instance : Std.Commutative (α := BitVec 64) (· ^^^ ·) := ⟨BitVec.xor_comm⟩
private local instance : Std.Associative (α := UInt64) (· ^^^ ·) :=
  ⟨fun a b c => UInt64.toBitVec_inj.mp (by simp only [UInt64.toBitVec_xor, BitVec.xor_assoc])⟩
private local instance : Std.Commutative (α := UInt64) (· ^^^ ·) :=
  ⟨fun a b => UInt64.toBitVec_inj.mp (by simp only [UInt64.toBitVec_xor, BitVec.xor_comm])⟩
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

private theorem u64_xor_zero (a : UInt64) : a ^^^ 0 = a :=
  UInt64.toBitVec_inj.mp (by simp only [UInt64.toBitVec_xor, UInt64.toBitVec_zero, BitVec.xor_zero])

private theorem u64_zero_xor (a : UInt64) : 0 ^^^ a = a :=
  UInt64.toBitVec_inj.mp (by simp only [UInt64.toBitVec_xor, UInt64.toBitVec_zero, BitVec.zero_xor])

private theorem u64_xor_self (a : UInt64) : a ^^^ a = 0 :=
  UInt64.toBitVec_inj.mp (by simp only [UInt64.toBitVec_xor, UInt64.toBitVec_zero, BitVec.xor_self])

private theorem bv64_shiftLeft_xor (a b : BitVec 64) (s : Nat) :
    (a ^^^ b) <<< s = (a <<< s) ^^^ (b <<< s) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
  by_cases h : i < s <;> simp [h]

private theorem bv64_ushiftRight_xor (a b : BitVec 64) (s : Nat) :
    (a ^^^ b) >>> s = (a >>> s) ^^^ (b >>> s) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]

private theorem u64_shiftLeft_xor (a b s : UInt64) :
    (a ^^^ b) <<< s = (a <<< s) ^^^ (b <<< s) := by
  apply UInt64.toBitVec_inj.mp
  simp only [u64_toBitVec_shl, UInt64.toBitVec_xor]
  exact bv64_shiftLeft_xor a.toBitVec b.toBitVec (s.toNat % 64)

private theorem u64_shiftRight_xor (a b s : UInt64) :
    (a ^^^ b) >>> s = (a >>> s) ^^^ (b >>> s) := by
  apply UInt64.toBitVec_inj.mp
  simp only [u64_toBitVec_shr, UInt64.toBitVec_xor]
  exact bv64_ushiftRight_xor a.toBitVec b.toBitVec (s.toNat % 64)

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

private theorem gf64_linear_eq (f g : GF2_64 → GF2_64)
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
  simp only [u64_shiftLeft_xor, u64_shiftRight_xor]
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
  rw [u64_shiftLeft_xor]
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

/-! ## 2. Packed `GF192Word` & Unboxed `SoA3GF192` ($\mathbb{F}_{2^{192}} = \mathbb{F}_{2^{64}}[Z]/(Z^3 + Z + 1)$) -/

/-- Packed 3-limb unboxed $\mathbb{F}_{2^{192}}$ element ($w_0 + w_1 Z + w_2 Z^2$). -/
structure GF192Word where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- Convert `GF192Word` to `Aurora.Core.Syntax.GF2_192`. -/
@[inline, expose] def toSyntaxGF192 (a : GF192Word) : GF2_192 :=
  ⟨⟨a.w0.toBitVec⟩, ⟨a.w1.toBitVec⟩, ⟨a.w2.toBitVec⟩⟩

/-- Convert `Aurora.Core.Syntax.GF2_192` to packed `GF192Word`. -/
@[inline, expose] def ofSyntaxGF192 (a : GF2_192) : GF192Word :=
  ⟨UInt64.ofBitVec a.c0.val, UInt64.ofBitVec a.c1.val, UInt64.ofBitVec a.c2.val⟩

theorem toSyntaxGF192_ofSyntaxGF192 (a : GF2_192) :
    toSyntaxGF192 (ofSyntaxGF192 a) = a := by
  rcases a with ⟨⟨c0⟩, ⟨c1⟩, ⟨c2⟩⟩
  simp [toSyntaxGF192, ofSyntaxGF192]

theorem ofSyntaxGF192_toSyntaxGF192 (a : GF192Word) :
    ofSyntaxGF192 (toSyntaxGF192 a) = a := by
  rcases a with ⟨w0, w1, w2⟩
  simp [toSyntaxGF192, ofSyntaxGF192]

@[inline, expose] def gf192Zero : GF192Word := ⟨0, 0, 0⟩
@[inline, expose] def gf192One  : GF192Word := ⟨1, 0, 0⟩

@[inline, expose] def gf192AddExec (a b : GF192Word) : GF192Word :=
  ⟨a.w0 ^^^ b.w0, a.w1 ^^^ b.w1, a.w2 ^^^ b.w2⟩

/-- 6-`clmul64` Karatsuba multiplication in $\mathbb{F}_{2^{192}} = \mathbb{F}_{2^{64}}[Z]/(Z^3 + Z + 1)$,
accumulating 128-bit `(lo, hi)` XORs before performing only 3 `reduce128_0x1b` reductions. -/
@[inline, expose] def gf192MulExec (a b : GF192Word) : GF192Word :=
  let p0  := clmul64 a.w0 b.w0
  let p1  := clmul64 a.w1 b.w1
  let p2  := clmul64 a.w2 b.w2
  let p01 := clmul64 (a.w0 ^^^ a.w1) (b.w0 ^^^ b.w1)
  let p02 := clmul64 (a.w0 ^^^ a.w2) (b.w0 ^^^ b.w2)
  let p12 := clmul64 (a.w1 ^^^ a.w2) (b.w1 ^^^ b.w2)
  let d0 := reduce128_0x1b (p0.1 ^^^ p12.1 ^^^ p1.1 ^^^ p2.1) (p0.2 ^^^ p12.2 ^^^ p1.2 ^^^ p2.2)
  let d1 := reduce128_0x1b (p01.1 ^^^ p0.1 ^^^ p12.1) (p01.2 ^^^ p0.2 ^^^ p12.2)
  let d2 := reduce128_0x1b (p02.1 ^^^ p0.1 ^^^ p1.1) (p02.2 ^^^ p0.2 ^^^ p1.2)
  ⟨d0, d1, d2⟩

/-- Fast 3-squaring Frobenius square in $\mathbb{F}_{2^{192}}$ ($Z^4 = Z^2 + Z$). -/
@[inline, expose] def gf192SqExec (a : GF192Word) : GF192Word :=
  let s0 := gf64SqExec a.w0
  let s1 := gf64SqExec a.w1
  let s2 := gf64SqExec a.w2
  ⟨s0, s2, s1 ^^^ s2⟩

/-- Scalar multiplication of a `GF192Word` by a subfield element `s ∈ GF(2^64)` (3 `clmul64`s). -/
@[inline, expose] def gf192ScaleGF64Exec (s : UInt64) (a : GF192Word) : GF192Word :=
  ⟨gf64MulExec s a.w0, gf64MulExec s a.w1, gf64MulExec s a.w2⟩

theorem gf192AddExec_eq_syntax (a b : GF192Word) :
    toSyntaxGF192 (gf192AddExec a b) = GF2_192.add (toSyntaxGF192 a) (toSyntaxGF192 b) := by
  rcases a with ⟨a0, a1, a2⟩
  rcases b with ⟨b0, b1, b2⟩
  simp [toSyntaxGF192, gf192AddExec, GF2_192.add, GF2_64.add]

private theorem gf64_xor_cancel_eq (a b : GF2_64) :
    GF2_64.add (GF2_64.add a b) b = a := by
  rw [GF2_64.add_assoc, GF2_64.char2_add_self, GF2_64.add_zero]

/-- **Exact 6-`clmul64` Karatsuba Refinement (`gf192MulExec_eq_syntax`):**
6-`clmul64` / 3-reduction `gf192MulExec` equals `Aurora.Core.Syntax.GF2_192.mul` identically. -/
theorem gf192MulExec_eq_syntax (a b : GF192Word) :
    toSyntaxGF192 (gf192MulExec a b) = GF2_192.mul (toSyntaxGF192 a) (toSyntaxGF192 b) := by
  rcases a with ⟨a0, a1, a2⟩
  rcases b with ⟨b0, b1, b2⟩
  unfold gf192MulExec toSyntaxGF192 GF2_192.mul
  dsimp only
  simp only [reduce128_0x1b_xor]
  have hRed : ∀ x y : UInt64,
      (⟨(reduce128_0x1b (clmul64 x y).1 (clmul64 x y).2).toBitVec⟩ : GF2_64) =
        GF2_64.mul ⟨x.toBitVec⟩ ⟨y.toBitVec⟩ := fun x y => (gf64MulExec_eq_syntax x y).symm
  have hAddLift : ∀ x y : UInt64,
      (⟨(x ^^^ y).toBitVec⟩ : GF2_64) = GF2_64.add ⟨x.toBitVec⟩ ⟨y.toBitVec⟩ := by
    intro x y; simp [GF2_64.add]
  change GF2_192.mk
      (GF2_64.add (GF2_64.add (GF2_64.add
        ⟨(reduce128_0x1b (clmul64 a0 b0).1 (clmul64 a0 b0).2).toBitVec⟩
        ⟨(reduce128_0x1b (clmul64 (a1 ^^^ a2) (b1 ^^^ b2)).1 (clmul64 (a1 ^^^ a2) (b1 ^^^ b2)).2).toBitVec⟩)
        ⟨(reduce128_0x1b (clmul64 a1 b1).1 (clmul64 a1 b1).2).toBitVec⟩)
        ⟨(reduce128_0x1b (clmul64 a2 b2).1 (clmul64 a2 b2).2).toBitVec⟩)
      (GF2_64.add (GF2_64.add
        ⟨(reduce128_0x1b (clmul64 (a0 ^^^ a1) (b0 ^^^ b1)).1 (clmul64 (a0 ^^^ a1) (b0 ^^^ b1)).2).toBitVec⟩
        ⟨(reduce128_0x1b (clmul64 a0 b0).1 (clmul64 a0 b0).2).toBitVec⟩)
        ⟨(reduce128_0x1b (clmul64 (a1 ^^^ a2) (b1 ^^^ b2)).1 (clmul64 (a1 ^^^ a2) (b1 ^^^ b2)).2).toBitVec⟩)
      (GF2_64.add (GF2_64.add
        ⟨(reduce128_0x1b (clmul64 (a0 ^^^ a2) (b0 ^^^ b2)).1 (clmul64 (a0 ^^^ a2) (b0 ^^^ b2)).2).toBitVec⟩
        ⟨(reduce128_0x1b (clmul64 a0 b0).1 (clmul64 a0 b0).2).toBitVec⟩)
        ⟨(reduce128_0x1b (clmul64 a1 b1).1 (clmul64 a1 b1).2).toBitVec⟩) = _
  simp only [hRed, hAddLift, GF2_64.right_distrib]
  simp only [GF2_64.left_distrib]
  let m00 := GF2_64.mul ⟨a0.toBitVec⟩ ⟨b0.toBitVec⟩
  let m01 := GF2_64.mul ⟨a0.toBitVec⟩ ⟨b1.toBitVec⟩
  let m02 := GF2_64.mul ⟨a0.toBitVec⟩ ⟨b2.toBitVec⟩
  let m10 := GF2_64.mul ⟨a1.toBitVec⟩ ⟨b0.toBitVec⟩
  let m11 := GF2_64.mul ⟨a1.toBitVec⟩ ⟨b1.toBitVec⟩
  let m12 := GF2_64.mul ⟨a1.toBitVec⟩ ⟨b2.toBitVec⟩
  let m20 := GF2_64.mul ⟨a2.toBitVec⟩ ⟨b0.toBitVec⟩
  let m21 := GF2_64.mul ⟨a2.toBitVec⟩ ⟨b1.toBitVec⟩
  let m22 := GF2_64.mul ⟨a2.toBitVec⟩ ⟨b2.toBitVec⟩
  congr 1
  · calc GF2_64.add (GF2_64.add (GF2_64.add m00
            (GF2_64.add (GF2_64.add m11 m12) (GF2_64.add m21 m22))) m11) m22
        = GF2_64.add (GF2_64.add (GF2_64.add (GF2_64.add m00 m12) m21)
            (GF2_64.add m11 m11)) (GF2_64.add m22 m22) := by ac_rfl
      _ = GF2_64.add (GF2_64.add m00 m12) m21 := by
            rw [GF2_64.char2_add_self, GF2_64.char2_add_self, GF2_64.add_zero, GF2_64.add_zero]
  · have hP01 : GF2_64.add (GF2_64.add (GF2_64.add m00 m01) (GF2_64.add m10 m11)) m00 =
        GF2_64.add (GF2_64.add m01 m10) m11 := by
      calc GF2_64.add (GF2_64.add (GF2_64.add m00 m01) (GF2_64.add m10 m11)) m00
          = GF2_64.add (GF2_64.add (GF2_64.add m01 m10) m11) (GF2_64.add m00 m00) := by ac_rfl
        _ = GF2_64.add (GF2_64.add m01 m10) m11 := by rw [GF2_64.char2_add_self, GF2_64.add_zero]
    rw [hP01]
    calc GF2_64.add (GF2_64.add (GF2_64.add m01 m10) m11)
            (GF2_64.add (GF2_64.add m11 m12) (GF2_64.add m21 m22))
        = GF2_64.add (GF2_64.add (GF2_64.add (GF2_64.add m01 m10) m12) (GF2_64.add m21 m22))
            (GF2_64.add m11 m11) := by ac_rfl
      _ = GF2_64.add (GF2_64.add (GF2_64.add (GF2_64.add m01 m10) m12) m21) m22 := by
            rw [GF2_64.char2_add_self, GF2_64.add_zero]; ac_rfl
  · calc GF2_64.add (GF2_64.add
            (GF2_64.add (GF2_64.add m00 m02) (GF2_64.add m20 m22)) m00) m11
        = GF2_64.add (GF2_64.add (GF2_64.add (GF2_64.add m02 m11) m20) m22)
            (GF2_64.add m00 m00) := by ac_rfl
      _ = GF2_64.add (GF2_64.add (GF2_64.add m02 m11) m20) m22 := by
            rw [GF2_64.char2_add_self, GF2_64.add_zero]

theorem gf192SqExec_eq_mul_self (a : GF192Word) :
    gf192SqExec a = gf192MulExec a a := by
  rw [← ofSyntaxGF192_toSyntaxGF192 (gf192SqExec a),
      ← ofSyntaxGF192_toSyntaxGF192 (gf192MulExec a a)]
  congr 1
  rw [gf192MulExec_eq_syntax]
  rcases a with ⟨a0, a1, a2⟩
  unfold gf192SqExec toSyntaxGF192 GF2_192.mul
  dsimp only
  simp only [gf64SqExec_eq_mul_self]
  have hM : ∀ x y : UInt64,
      (⟨(gf64MulExec x y).toBitVec⟩ : GF2_64) = GF2_64.mul ⟨x.toBitVec⟩ ⟨y.toBitVec⟩ :=
    fun x y => (gf64MulExec_eq_syntax x y).symm
  have hAdd : ∀ x y : UInt64,
      (⟨(x ^^^ y).toBitVec⟩ : GF2_64) = GF2_64.add ⟨x.toBitVec⟩ ⟨y.toBitVec⟩ := by
    intro x y; simp [GF2_64.add]
  rw [hAdd, hM, hM, hM]
  let p00 := GF2_64.mul ⟨a0.toBitVec⟩ ⟨a0.toBitVec⟩
  let p01 := GF2_64.mul ⟨a0.toBitVec⟩ ⟨a1.toBitVec⟩
  let p02 := GF2_64.mul ⟨a0.toBitVec⟩ ⟨a2.toBitVec⟩
  let p11 := GF2_64.mul ⟨a1.toBitVec⟩ ⟨a1.toBitVec⟩
  let p12 := GF2_64.mul ⟨a1.toBitVec⟩ ⟨a2.toBitVec⟩
  let p22 := GF2_64.mul ⟨a2.toBitVec⟩ ⟨a2.toBitVec⟩
  have h10 : GF2_64.mul ⟨a1.toBitVec⟩ ⟨a0.toBitVec⟩ = p01 := GF2_64.mul_comm _ _
  have h20 : GF2_64.mul ⟨a2.toBitVec⟩ ⟨a0.toBitVec⟩ = p02 := GF2_64.mul_comm _ _
  have h21 : GF2_64.mul ⟨a2.toBitVec⟩ ⟨a1.toBitVec⟩ = p12 := GF2_64.mul_comm _ _
  rw [h10, h20, h21]
  congr 1
  · rw [GF2_64.add_assoc, GF2_64.char2_add_self, GF2_64.add_zero]
  · rw [GF2_64.char2_add_self, GF2_64.zero_add, GF2_64.char2_add_self, GF2_64.zero_add]
  · calc GF2_64.add p11 p22
        = GF2_64.add (GF2_64.add p11 p22) (GF2_64.add p02 p02) := by
            rw [GF2_64.char2_add_self, GF2_64.add_zero]
      _ = GF2_64.add (GF2_64.add (GF2_64.add p02 p11) p02) p22 := by ac_rfl

theorem gf192ScaleGF64Exec_eq_syntax (s : UInt64) (a : GF192Word) :
    toSyntaxGF192 (gf192ScaleGF64Exec s a) =
      GF2_192.mul ⟨⟨s.toBitVec⟩, GF2_64.zero, GF2_64.zero⟩ (toSyntaxGF192 a) := by
  rcases a with ⟨a0, a1, a2⟩
  unfold gf192ScaleGF64Exec toSyntaxGF192 GF2_192.mul
  dsimp only
  simp only [GF2_64.zero_mul, GF2_64.add_zero, gf64MulExec_eq_syntax]

theorem gf192_eq_of_toSyntax {a b : GF192Word}
    (h : toSyntaxGF192 a = toSyntaxGF192 b) : a = b := by
  have h' := congrArg ofSyntaxGF192 h
  simpa only [ofSyntaxGF192_toSyntaxGF192] using h'

/-- Lawful `CommRingModel` on packed `GF192Word` transported from `GF2_192.ringModel`. -/
@[expose] def gf192RingModel : CommRingModel GF192Word where
  zero := gf192Zero
  one  := gf192One
  add  := gf192AddExec
  mul  := gf192MulExec
  neg  := fun a => a
  add_assoc := fun a b c => gf192_eq_of_toSyntax (by simp [gf192AddExec_eq_syntax, GF2_192.add_assoc])
  add_comm  := fun a b => gf192_eq_of_toSyntax (by simp [gf192AddExec_eq_syntax, GF2_192.add_comm])
  zero_add  := fun a => gf192_eq_of_toSyntax (by
    rw [gf192AddExec_eq_syntax]
    exact GF2_192.zero_add (toSyntaxGF192 a))
  add_zero  := fun a => gf192_eq_of_toSyntax (by
    rw [gf192AddExec_eq_syntax]
    exact GF2_192.add_zero (toSyntaxGF192 a))
  add_left_neg := fun a => gf192_eq_of_toSyntax (by
    rw [gf192AddExec_eq_syntax]
    exact GF2_192.char2_add_self (toSyntaxGF192 a))
  mul_assoc := fun a b c => gf192_eq_of_toSyntax (by simp [gf192MulExec_eq_syntax, GF2_192.mul_assoc])
  mul_comm  := fun a b => gf192_eq_of_toSyntax (by simp [gf192MulExec_eq_syntax, GF2_192.mul_comm])
  one_mul   := fun a => gf192_eq_of_toSyntax (by
    rw [gf192MulExec_eq_syntax]
    exact GF2_192.one_mul (toSyntaxGF192 a))
  mul_one   := fun a => gf192_eq_of_toSyntax (by
    rw [gf192MulExec_eq_syntax]
    exact GF2_192.mul_one (toSyntaxGF192 a))
  zero_mul  := fun a => gf192_eq_of_toSyntax (by
    rw [gf192MulExec_eq_syntax]
    exact GF2_192.zero_mul (toSyntaxGF192 a))
  mul_zero  := fun a => gf192_eq_of_toSyntax (by
    rw [gf192MulExec_eq_syntax]
    exact GF2_192.mul_zero (toSyntaxGF192 a))
  left_distrib := fun a b c => gf192_eq_of_toSyntax (by
    simp [gf192MulExec_eq_syntax, gf192AddExec_eq_syntax, GF2_192.left_distrib])
  right_distrib := fun a b c => gf192_eq_of_toSyntax (by
    simp [gf192MulExec_eq_syntax, gf192AddExec_eq_syntax, GF2_192.right_distrib])

/-- Structure-of-Arrays (SoA-3) unboxed storage for `GF(2^192)` vectors (`3 × Array UInt64`). -/
structure SoA3GF192 where
  l0 : Array UInt64
  l1 : Array UInt64
  l2 : Array UInt64
  deriving DecidableEq, Repr, Inhabited

/-- Well-formedness invariant: all 3 limb lanes of a `SoA3GF192` have equal length. -/
@[expose] def SoA3GF192.wf (s : SoA3GF192) : Prop :=
  s.l0.size = s.l1.size ∧ s.l1.size = s.l2.size

@[inline, expose] def soa3Empty : SoA3GF192 := ⟨#[], #[], #[]⟩

/-- Closed zero-premise witness for `SoA3GF192.wf`. -/
theorem soa3_wf_witness : soa3Empty.wf := ⟨rfl, rfl⟩

@[inline, expose] def soa3MkEmpty (cap : Nat) : SoA3GF192 :=
  ⟨Array.emptyWithCapacity cap, Array.emptyWithCapacity cap, Array.emptyWithCapacity cap⟩

@[inline, expose] def soa3Size (s : SoA3GF192) : Nat :=
  Nat.min s.l0.size (Nat.min s.l1.size s.l2.size)

@[inline, expose] def soa3Get (s : SoA3GF192) (i : Nat) : GF192Word :=
  ⟨s.l0.getD i 0, s.l1.getD i 0, s.l2.getD i 0⟩

@[inline, expose] def soa3Set (s : SoA3GF192) (i : Nat) (v : GF192Word) : SoA3GF192 :=
  ⟨s.l0.setIfInBounds i v.w0, s.l1.setIfInBounds i v.w1, s.l2.setIfInBounds i v.w2⟩

@[inline, expose] def soa3Push (s : SoA3GF192) (v : GF192Word) : SoA3GF192 :=
  ⟨s.l0.push v.w0, s.l1.push v.w1, s.l2.push v.w2⟩

@[expose] def soa3OfWordsLoop (ws : Array GF192Word) (i : Nat)
    (l0 l1 l2 : Array UInt64) : SoA3GF192 :=
  if h : i < ws.size then
    let w := ws[i]
    soa3OfWordsLoop ws (i + 1) (l0.push w.w0) (l1.push w.w1) (l2.push w.w2)
  else
    ⟨l0, l1, l2⟩
termination_by ws.size - i

@[expose] def soa3OfWords (ws : Array GF192Word) : SoA3GF192 :=
  let n := ws.size
  soa3OfWordsLoop ws 0
    (Array.emptyWithCapacity n) (Array.emptyWithCapacity n) (Array.emptyWithCapacity n)

@[expose] def soa3ToWordsLoop (s : SoA3GF192) (n i : Nat)
    (acc : Array GF192Word) : Array GF192Word :=
  if _ : i < n then
    soa3ToWordsLoop s n (i + 1) (acc.push (soa3Get s i))
  else
    acc
termination_by n - i

@[expose] def soa3ToWords (s : SoA3GF192) : Array GF192Word :=
  let n := soa3Size s
  soa3ToWordsLoop s n 0 (Array.emptyWithCapacity n)

@[expose] def soa3XorLaneLoop (a b : Array UInt64) (n i : Nat) (out : Array UInt64) : Array UInt64 :=
  if _ : i < n then
    soa3XorLaneLoop a b n (i + 1) (out.push (a.getD i 0 ^^^ b.getD i 0))
  else
    out
termination_by n - i

/-- Coordinate-wise $\mathbb{F}_{2^{192}}$ addition (XOR) over `SoA3GF192`. -/
@[expose] def soa3Xor (a b : SoA3GF192) : SoA3GF192 :=
  let n := Nat.min (soa3Size a) (soa3Size b)
  ⟨soa3XorLaneLoop a.l0 b.l0 n 0 (Array.emptyWithCapacity n),
   soa3XorLaneLoop a.l1 b.l1 n 0 (Array.emptyWithCapacity n),
   soa3XorLaneLoop a.l2 b.l2 n 0 (Array.emptyWithCapacity n)⟩

@[expose] def soa3MulLoop (a b : SoA3GF192) (n i : Nat)
    (o0 o1 o2 : Array UInt64) : SoA3GF192 :=
  if _ : i < n then
    let aw0 := a.l0.getD i 0; let aw1 := a.l1.getD i 0; let aw2 := a.l2.getD i 0
    let bw0 := b.l0.getD i 0; let bw1 := b.l1.getD i 0; let bw2 := b.l2.getD i 0
    let p := gf192MulExec ⟨aw0, aw1, aw2⟩ ⟨bw0, bw1, bw2⟩
    soa3MulLoop a b n (i + 1) (o0.push p.w0) (o1.push p.w1) (o2.push p.w2)
  else
    ⟨o0, o1, o2⟩
termination_by n - i

/-- Coordinate-wise $\mathbb{F}_{2^{192}}$ multiplication over `SoA3GF192`. -/
@[expose] def soa3Mul (a b : SoA3GF192) : SoA3GF192 :=
  let n := Nat.min (soa3Size a) (soa3Size b)
  soa3MulLoop a b n 0
    (Array.emptyWithCapacity n) (Array.emptyWithCapacity n) (Array.emptyWithCapacity n)

@[expose] def soa3ScaleLoop (s : GF192Word) (a : SoA3GF192) (n i : Nat)
    (o0 o1 o2 : Array UInt64) : SoA3GF192 :=
  if _ : i < n then
    let p := gf192MulExec s ⟨a.l0.getD i 0, a.l1.getD i 0, a.l2.getD i 0⟩
    soa3ScaleLoop s a n (i + 1) (o0.push p.w0) (o1.push p.w1) (o2.push p.w2)
  else
    ⟨o0, o1, o2⟩
termination_by n - i

/-- Scale every element of a `SoA3GF192` vector by `s : GF192Word`. -/
@[expose] def soa3Scale (s : GF192Word) (a : SoA3GF192) : SoA3GF192 :=
  let n := soa3Size a
  soa3ScaleLoop s a n 0
    (Array.emptyWithCapacity n) (Array.emptyWithCapacity n) (Array.emptyWithCapacity n)

@[expose] def soa3DotLoop (a b : SoA3GF192) (n i : Nat)
    (acc0 acc1 acc2 : UInt64) : GF192Word :=
  if _ : i < n then
    let p := gf192MulExec
      ⟨a.l0.getD i 0, a.l1.getD i 0, a.l2.getD i 0⟩
      ⟨b.l0.getD i 0, b.l1.getD i 0, b.l2.getD i 0⟩
    soa3DotLoop a b n (i + 1) (acc0 ^^^ p.w0) (acc1 ^^^ p.w1) (acc2 ^^^ p.w2)
  else
    ⟨acc0, acc1, acc2⟩
termination_by n - i

/-- Unboxed inner product $\sum_i a_i \cdot b_i \in \mathbb{F}_{2^{192}}$ over `SoA3GF192`. -/
@[expose] def soa3Dot (a b : SoA3GF192) : GF192Word :=
  let n := Nat.min (soa3Size a) (soa3Size b)
  soa3DotLoop a b n 0 0 0 0

@[expose] def soa3FoldLayerLoop (tbl : SoA3GF192) (chal : GF192Word) (half i : Nat)
    (o0 o1 o2 : Array UInt64) : SoA3GF192 :=
  if _ : i < half then
    let i0 := 2 * i
    let i1 := i0 + 1
    let p := gf192MulExec chal ⟨tbl.l0.getD i1 0, tbl.l1.getD i1 0, tbl.l2.getD i1 0⟩
    soa3FoldLayerLoop tbl chal half (i + 1)
      (o0.push (tbl.l0.getD i0 0 ^^^ p.w0))
      (o1.push (tbl.l1.getD i0 0 ^^^ p.w1))
      (o2.push (tbl.l2.getD i0 0 ^^^ p.w2))
  else
    ⟨o0, o1, o2⟩
termination_by half - i

/-- Sumcheck / BaseFold / GentleWHIR folding layer: collapses length $2m \to m$ via
`out[i] := even[i] ⊕ chal * odd[i]` with zero boxed per-element allocations. -/
@[expose] def soa3FoldLayer (tbl : SoA3GF192) (chal : GF192Word) : SoA3GF192 :=
  let half := soa3Size tbl / 2
  soa3FoldLayerLoop tbl chal half 0
    (Array.emptyWithCapacity half) (Array.emptyWithCapacity half) (Array.emptyWithCapacity half)

/-! ### Rate-$1/2$ Additive LCH Reed–Solomon Encoding over `SoA3GF192` -/

/-- Forward LCH additive butterfly over `GF(2^64)` twiddle `w` (only 3 `clmul64`s). -/
@[inline, expose] def lchButterflyFwd (w : UInt64) (u v : GF192Word) : GF192Word × GF192Word :=
  let u' := gf192AddExec u (gf192ScaleGF64Exec w v)
  let v' := gf192AddExec u' v
  (u', v')

/-- Exact inverse LCH additive butterfly over `GF(2^64)` twiddle `w`. -/
@[inline, expose] def lchButterflyInv (w : UInt64) (u' v' : GF192Word) : GF192Word × GF192Word :=
  let v := gf192AddExec u' v'
  let u := gf192AddExec u' (gf192ScaleGF64Exec w v)
  (u, v)

/-- **Exact LCH Butterfly Invertibility (`lchButterflyInv_fwd`):**
Every LCH additive butterfly is strictly invertible for all twiddles `w : UInt64`. -/
theorem lchButterflyInv_fwd (w : UInt64) (u v : GF192Word) :
    let p := lchButterflyFwd w u v
    lchButterflyInv w p.1 p.2 = (u, v) := by
  rcases u with ⟨u0, u1, u2⟩
  rcases v with ⟨v0, v1, v2⟩
  unfold lchButterflyFwd lchButterflyInv gf192AddExec gf192ScaleGF64Exec
  dsimp only
  have hCancel : ∀ x y : UInt64, (x ^^^ y) ^^^ y = x := fun x y => by
    rw [show (x ^^^ y) ^^^ y = x ^^^ (y ^^^ y) by ac_rfl, u64_xor_self, u64_xor_zero]
  have hCancelL : ∀ x y : UInt64, x ^^^ (x ^^^ y) = y := fun x y => by
    rw [show x ^^^ (x ^^^ y) = (x ^^^ x) ^^^ y by ac_rfl, u64_xor_self, u64_zero_xor]
  simp only [hCancel, hCancelL]

@[expose] def lchNormalizeLoop (cur : Array UInt64) (norm : UInt64) :
    Nat → Nat → Array UInt64 → Array UInt64
  | 0, _, out => out
  | rem + 1, idx, out =>
    lchNormalizeLoop cur norm rem (idx + 1) (out.push (gf64MulExec (cur.getD idx 0) norm))

@[expose] def lchSquareMapLoop (normalized : Array UInt64) :
    Nat → Nat → Array UInt64 → Array UInt64
  | 0, _, out => out
  | rem + 1, idx, out =>
    let b := normalized.getD idx 0
    lchSquareMapLoop normalized rem (idx + 1) (out.push (gf64SqExec b ^^^ b))

/-- Precompute the normalized LCH subspace basis images `q_layer(v_i)` for `i = 0 .. logN - 1`. -/
@[expose] def lchBuildLayerBasesLoop (logN : Nat) :
    Nat → Nat → Array UInt64 → Array (Array UInt64) → Array (Array UInt64)
  | 0, _, _, acc => acc
  | rem + 1, layer, cur, acc =>
    let norm := gf64InvExec (cur.getD layer 1)
    let normalized := lchNormalizeLoop cur norm logN 0 (Array.emptyWithCapacity logN)
    let nextCur := lchSquareMapLoop normalized logN 0 (Array.emptyWithCapacity logN)
    lchBuildLayerBasesLoop logN rem (layer + 1) nextCur (acc.push normalized)

@[expose] def lchInitBasisLoop : Nat → Nat → Array UInt64 → Array UInt64
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    lchInitBasisLoop rem (i + 1) (acc.push ((1 : UInt64) <<< UInt64.ofNat i))

@[expose] def lchBuildLayerBases (logN : Nat) : Array (Array UInt64) :=
  let init := lchInitBasisLoop logN 0 (Array.emptyWithCapacity logN)
  lchBuildLayerBasesLoop logN logN 0 init (Array.emptyWithCapacity logN)

@[expose] def lchCosetTwiddleLoop (layerBasis : Array UInt64) :
    Nat → Nat → Nat → UInt64 → UInt64
  | 0, _, _, w => w
  | rem + 1, idx, m, w =>
    let w' := if m % 2 == 1 then w ^^^ layerBasis.getD idx 0 else w
    lchCosetTwiddleLoop layerBasis rem (idx + 1) (m / 2) w'

/-- Evaluate the linear coset twiddle $q_{\mathrm{layer}}(\beta_b) \in \mathbb{F}_{2^{64}}$
from the normalized basis images for block index `b`. -/
@[inline, expose] def lchCosetTwiddle (layerBasis : Array UInt64) (layer logN b : Nat) : UInt64 :=
  lchCosetTwiddleLoop layerBasis (logN - (layer + 1)) (layer + 1) b 0

@[expose] def soa3LchInnerLoop (fwd : Bool) (w : UInt64) (base halfStride : Nat) :
    Nat → Nat → Array UInt64 → Array UInt64 → Array UInt64 → SoA3GF192
  | 0, _, l0, l1, l2 => ⟨l0, l1, l2⟩
  | rem + 1, off, l0, l1, l2 =>
    let i0 := base + off
    let i1 := i0 + halfStride
    let u : GF192Word := ⟨l0.getD i0 0, l1.getD i0 0, l2.getD i0 0⟩
    let v : GF192Word := ⟨l0.getD i1 0, l1.getD i1 0, l2.getD i1 0⟩
    let res := if fwd then lchButterflyFwd w u v else lchButterflyInv w u v
    soa3LchInnerLoop fwd w base halfStride rem (off + 1)
      ((l0.setIfInBounds i0 res.1.w0).setIfInBounds i1 res.2.w0)
      ((l1.setIfInBounds i0 res.1.w1).setIfInBounds i1 res.2.w1)
      ((l2.setIfInBounds i0 res.1.w2).setIfInBounds i1 res.2.w2)

@[expose] def soa3LchBlockLoop (fwd : Bool) (layerBasis : Array UInt64)
    (logN layer halfStride blockSize : Nat) : Nat → Nat → SoA3GF192 → SoA3GF192
  | 0, _, s => s
  | rem + 1, b, s =>
    let w := lchCosetTwiddle layerBasis layer logN b
    let s' := soa3LchInnerLoop fwd w (b * blockSize) halfStride halfStride 0 s.l0 s.l1 s.l2
    soa3LchBlockLoop fwd layerBasis logN layer halfStride blockSize rem (b + 1) s'

/-- Apply one LCH additive butterfly stage (forward or inverse) at `layer` across `SoA3GF192`. -/
@[expose] def soa3LchStage (fwd : Bool) (bases : Array (Array UInt64))
    (logN layer : Nat) (s : SoA3GF192) : SoA3GF192 :=
  let halfStride := 1 <<< layer
  let blockSize := halfStride * 2
  let numBlocks := 1 <<< (logN - 1 - layer)
  let layerBasis := bases.getD layer #[]
  soa3LchBlockLoop fwd layerBasis logN layer halfStride blockSize numBlocks 0 s

@[expose] def soa3AdditiveNttLoop (bases : Array (Array UInt64)) (logN : Nat) :
    Nat → Nat → SoA3GF192 → SoA3GF192
  | 0, _, cur => cur
  | rem + 1, step, cur =>
    let layer := logN - 1 - step
    soa3AdditiveNttLoop bases logN rem (step + 1) (soa3LchStage true bases logN layer cur)

/-- Top-down $O(N \log N)$ LCH additive NTT evaluating novel-basis coefficients on $W_{\mathrm{logN}}$. -/
@[expose] def soa3AdditiveNtt (logN : Nat) (coeffs : SoA3GF192) : SoA3GF192 :=
  let bases := lchBuildLayerBases logN
  soa3AdditiveNttLoop bases logN logN 0 coeffs

@[expose] def soa3AdditiveInttLoop (bases : Array (Array UInt64)) (logN : Nat) :
    Nat → Nat → SoA3GF192 → SoA3GF192
  | 0, _, cur => cur
  | rem + 1, layer, cur =>
    soa3AdditiveInttLoop bases logN rem (layer + 1) (soa3LchStage false bases logN layer cur)

/-- Bottom-up $O(N \log N)$ inverse LCH additive NTT interpolating evaluations on $W_{\mathrm{logN}}$. -/
@[expose] def soa3AdditiveIntt (logN : Nat) (evals : SoA3GF192) : SoA3GF192 :=
  let bases := lchBuildLayerBases logN
  soa3AdditiveInttLoop bases logN logN 0 evals

@[expose] def soa3PadZeroLoop : Nat → Array UInt64 → Array UInt64 → Array UInt64 → SoA3GF192
  | 0, l0, l1, l2 => ⟨l0, l1, l2⟩
  | rem + 1, l0, l1, l2 => soa3PadZeroLoop rem (l0.push 0) (l1.push 0) (l2.push 0)

/-- Pad a `SoA3GF192` vector with zeros to target length `targetLen`. -/
@[expose] def soa3PadZero (s : SoA3GF192) (targetLen : Nat) : SoA3GF192 :=
  soa3PadZeroLoop (targetLen - soa3Size s) s.l0 s.l1 s.l2

/-- Structural floor-$\log_2$ (up to $2^{63}$, kernel-reducible by `decide`). -/
@[expose] def log2FloorFuel : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    if n < 2 then acc else log2FloorFuel fuel (n / 2) (acc + 1)

@[inline, expose] def log2Floor64 (n : Nat) : Nat :=
  log2FloorFuel 64 n 0

/-- Rate-$1/2$ LCH Reed–Solomon encoder over `SoA3GF192`: pads `coeffs` of length $N = 2^k$
with $N$ zeros and evaluates on $W_{k+1}$ (length $2N$) via `soa3AdditiveNtt`. -/
@[expose] def soa3EncodeRsRateHalf (coeffs : SoA3GF192) : SoA3GF192 :=
  let n := soa3Size coeffs
  if n == 0 then
    soa3Empty
  else
    let k := log2Floor64 n
    let pow2 := 1 <<< k
    let msgLen := if pow2 < n then pow2 * 2 else pow2
    let logMsg := if pow2 < n then k + 1 else k
    let padded := soa3PadZero coeffs (msgLen * 2)
    soa3AdditiveNtt (logMsg + 1) padded

/-- Rate-$1/2$ LCH Reed–Solomon decoder recovering `(lowCoeffs, highSyndrome)` via `soa3AdditiveIntt`. -/
@[expose] def soa3DecodeRsRateHalf (codeword : SoA3GF192) : SoA3GF192 :=
  let m := soa3Size codeword
  if m == 0 then
    soa3Empty
  else
    soa3AdditiveIntt (log2Floor64 m) codeword

set_option maxRecDepth 16384 in
/-- Concrete round-trip verification witness for `soa3EncodeRsRateHalf` / `soa3DecodeRsRateHalf`
on a degree-`< 2` polynomial over $\mathbb{F}_{2^{192}}$ (rate $1/2$, codeword length 4). -/
theorem soa3EncodeRsRateHalf_roundtrip_witness :
    let coeffs : SoA3GF192 :=
      ⟨#[1, 2], #[5, 6], #[9, 10]⟩
    let cw := soa3EncodeRsRateHalf coeffs
    let dec := soa3DecodeRsRateHalf cw
    soa3Size cw = 4 ∧
    dec = soa3PadZero coeffs 4 := by
  decide

/-! ## 3. Artin–Schreier `GF128AS`, `GF256Word`, & `SoA4GF256` ($\mathbb{F}_{2^{256}}$) -/

/-- Artin–Schreier trace-1 constant $\beta = X^{63} = \mathtt{0x8000000000000000} \in \mathbb{F}_{2^{64}}$. -/
@[inline, expose] def asBeta64 : UInt64 := 0x8000000000000000

/-- Zero-CLMUL shift-XOR multiplication by $X^{63}$ in $\mathbb{F}_{2^{64}}$. -/
@[inline, expose] def mulX63Exec (v : UInt64) : UInt64 :=
  let lo0 := (v &&& 1) <<< 63
  let hi := v >>> 1
  let p := (hi <<< 4) ^^^ (hi <<< 3) ^^^ (hi <<< 1) ^^^ hi
  let ov := (hi >>> 60) ^^^ (hi >>> 61)
  let red := (ov <<< 4) ^^^ (ov <<< 3) ^^^ (ov <<< 1) ^^^ ov
  lo0 ^^^ p ^^^ red

private theorem u64_xor_swap4 (a b c d : UInt64) :
    (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  ac_rfl

private theorem mulX63Exec_xor (a b : UInt64) :
    mulX63Exec (a ^^^ b) = mulX63Exec a ^^^ mulX63Exec b := by
  unfold mulX63Exec
  dsimp only
  have h1 : (((a ^^^ b) &&& 1) <<< 63) = ((a &&& 1) <<< 63) ^^^ ((b &&& 1) <<< 63) := by
    rw [u64_and_xor, u64_shiftLeft_xor]
  have h2 : (a ^^^ b) >>> 1 = (a >>> 1) ^^^ (b >>> 1) := u64_shiftRight_xor a b 1
  rw [h1, h2]
  generalize (a &&& 1) <<< 63 = l0a
  generalize (b &&& 1) <<< 63 = l0b
  generalize a >>> 1 = ha
  generalize b >>> 1 = hb
  have hp : (((ha ^^^ hb) <<< 4) ^^^ ((ha ^^^ hb) <<< 3) ^^^ ((ha ^^^ hb) <<< 1) ^^^ (ha ^^^ hb)) =
      ((ha <<< 4) ^^^ (ha <<< 3) ^^^ (ha <<< 1) ^^^ ha) ^^^
      ((hb <<< 4) ^^^ (hb <<< 3) ^^^ (hb <<< 1) ^^^ hb) := by
    rw [u64_shiftLeft_xor, u64_shiftLeft_xor, u64_shiftLeft_xor]; ac_rfl
  have hov : (((ha ^^^ hb) >>> 60) ^^^ ((ha ^^^ hb) >>> 61)) =
      ((ha >>> 60) ^^^ (ha >>> 61)) ^^^ ((hb >>> 60) ^^^ (hb >>> 61)) := by
    rw [u64_shiftRight_xor, u64_shiftRight_xor]; ac_rfl
  rw [hp, hov]
  generalize (ha >>> 60) ^^^ (ha >>> 61) = ova
  generalize (hb >>> 60) ^^^ (hb >>> 61) = ovb
  have hred : (((ova ^^^ ovb) <<< 4) ^^^ ((ova ^^^ ovb) <<< 3) ^^^ ((ova ^^^ ovb) <<< 1) ^^^ (ova ^^^ ovb)) =
      ((ova <<< 4) ^^^ (ova <<< 3) ^^^ (ova <<< 1) ^^^ ova) ^^^
      ((ovb <<< 4) ^^^ (ovb <<< 3) ^^^ (ovb <<< 1) ^^^ ovb) := by
    rw [u64_shiftLeft_xor, u64_shiftLeft_xor, u64_shiftLeft_xor]; ac_rfl
  rw [hred]
  ac_rfl

set_option maxRecDepth 4096 in
private theorem mulX63Exec_basis :
    ∀ k : Fin 64,
      (mulX63Exec (UInt64.ofBitVec (1#64 <<< k.val))).toBitVec =
        (GF2_64.mul ⟨asBeta64.toBitVec⟩ ⟨1#64 <<< k.val⟩).val := by
  decide

/-- **Zero-CLMUL $X^{63}$-Multiplication Refinement (`mulX63Exec_eq_syntax`):**
`mulX63Exec v` computes `GF2_64.mul ⟨asBeta64.toBitVec⟩ ⟨v.toBitVec⟩` identically. -/
theorem mulX63Exec_eq_syntax (v : UInt64) :
    (⟨(mulX63Exec v).toBitVec⟩ : GF2_64) = GF2_64.mul ⟨asBeta64.toBitVec⟩ ⟨v.toBitVec⟩ := by
  let f : GF2_64 → GF2_64 := fun x => ⟨(mulX63Exec (UInt64.ofBitVec x.val)).toBitVec⟩
  let g : GF2_64 → GF2_64 := fun x => GF2_64.mul ⟨asBeta64.toBitVec⟩ x
  have hfg : f ⟨v.toBitVec⟩ = g ⟨v.toBitVec⟩ := by
    apply gf64_linear_eq f g
    · exact congrArg GF2_64.mk (by decide)
    · exact GF2_64.mul_zero ⟨asBeta64.toBitVec⟩
    · intro x y
      dsimp only [f, GF2_64.add]
      have hOf : UInt64.ofBitVec (x.val ^^^ y.val) =
          UInt64.ofBitVec x.val ^^^ UInt64.ofBitVec y.val :=
        UInt64.toBitVec_inj.mp (by simp)
      rw [hOf, mulX63Exec_xor]
      simp only [UInt64.toBitVec_xor]
    · intro x y
      exact GF2_64.left_distrib ⟨asBeta64.toBitVec⟩ x y
    · intro k; exact congrArg GF2_64.mk (mulX63Exec_basis k)
  simpa [f, g] using hfg

/-- Packed Artin–Schreier $\mathbb{F}_{2^{128}} = \mathbb{F}_{2^{64}}[U]/(U^2 + U + X^{63})$ word. -/
structure GF128AS where
  w0 : UInt64
  w1 : UInt64
  deriving DecidableEq, Repr, Inhabited

@[inline, expose] def gf128AsZero : GF128AS := ⟨0, 0⟩
@[inline, expose] def gf128AsOne  : GF128AS := ⟨1, 0⟩
@[inline, expose] def gf128AsBetaU : GF128AS := ⟨0, asBeta64⟩

@[inline, expose] def gf128AsAddExec (a b : GF128AS) : GF128AS :=
  ⟨a.w0 ^^^ b.w0, a.w1 ^^^ b.w1⟩

/-- Zero-CLMUL multiplication by $X^{63} U \in \mathbb{F}_{2^{128}}$ (`gf128AsBetaU`). -/
@[inline, expose] def gf128AsMulBetaX63U (a : GF128AS) : GF128AS :=
  ⟨mulX63Exec (mulX63Exec a.w1), mulX63Exec (a.w0 ^^^ a.w1)⟩

/-- 3-`clmul64` Karatsuba multiplication in $\mathbb{F}_{2^{128}} = \mathbb{F}_{2^{64}}[U]/(U^2+U+X^{63})$. -/
@[inline, expose] def gf128AsMulExec (a b : GF128AS) : GF128AS :=
  let p0  := clmul64 a.w0 b.w0
  let p1  := clmul64 a.w1 b.w1
  let p01 := clmul64 (a.w0 ^^^ a.w1) (b.w0 ^^^ b.w1)
  let z0  := reduce128_0x1b p0.1 p0.2
  let z1  := reduce128_0x1b p1.1 p1.2
  let zHi := reduce128_0x1b (p01.1 ^^^ p0.1) (p01.2 ^^^ p0.2)
  ⟨z0 ^^^ mulX63Exec z1, zHi⟩

theorem gf128AsMulExec_coords (a b : GF128AS) :
    (⟨(gf128AsMulExec a b).w0.toBitVec⟩ : GF2_64) =
      GF2_64.add (GF2_64.mul ⟨a.w0.toBitVec⟩ ⟨b.w0.toBitVec⟩)
        (GF2_64.mul ⟨asBeta64.toBitVec⟩ (GF2_64.mul ⟨a.w1.toBitVec⟩ ⟨b.w1.toBitVec⟩)) ∧
    (⟨(gf128AsMulExec a b).w1.toBitVec⟩ : GF2_64) =
      GF2_64.add
        (GF2_64.add (GF2_64.mul ⟨a.w0.toBitVec⟩ ⟨b.w1.toBitVec⟩)
          (GF2_64.mul ⟨a.w1.toBitVec⟩ ⟨b.w0.toBitVec⟩))
        (GF2_64.mul ⟨a.w1.toBitVec⟩ ⟨b.w1.toBitVec⟩) := by
  rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩
  unfold gf128AsMulExec
  dsimp only
  have hRed : ∀ x y : UInt64,
      (⟨(reduce128_0x1b (clmul64 x y).1 (clmul64 x y).2).toBitVec⟩ : GF2_64) =
        GF2_64.mul ⟨x.toBitVec⟩ ⟨y.toBitVec⟩ := fun x y => (gf64MulExec_eq_syntax x y).symm
  have hAddLift : ∀ x y : UInt64,
      (⟨(x ^^^ y).toBitVec⟩ : GF2_64) = GF2_64.add ⟨x.toBitVec⟩ ⟨y.toBitVec⟩ := by
    intro x y; simp [GF2_64.add]
  constructor
  · rw [hAddLift, mulX63Exec_eq_syntax, hRed, hRed]
  · rw [reduce128_0x1b_xor, hAddLift, hRed, hRed, hAddLift, hAddLift,
        GF2_64.left_distrib, GF2_64.right_distrib, GF2_64.right_distrib]
    let m00 := GF2_64.mul ⟨a0.toBitVec⟩ ⟨b0.toBitVec⟩
    let m01 := GF2_64.mul ⟨a0.toBitVec⟩ ⟨b1.toBitVec⟩
    let m10 := GF2_64.mul ⟨a1.toBitVec⟩ ⟨b0.toBitVec⟩
    let m11 := GF2_64.mul ⟨a1.toBitVec⟩ ⟨b1.toBitVec⟩
    calc GF2_64.add (GF2_64.add (GF2_64.add m00 m10) (GF2_64.add m01 m11)) m00
        = GF2_64.add (GF2_64.add (GF2_64.add m01 m10) m11) (GF2_64.add m00 m00) := by ac_rfl
      _ = GF2_64.add (GF2_64.add m01 m10) m11 := by rw [GF2_64.char2_add_self, GF2_64.add_zero]

theorem gf128As_ext {a b : GF128AS}
    (h0 : (⟨a.w0.toBitVec⟩ : GF2_64) = ⟨b.w0.toBitVec⟩)
    (h1 : (⟨a.w1.toBitVec⟩ : GF2_64) = ⟨b.w1.toBitVec⟩) : a = b := by
  rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩
  have e0 : a0 = b0 := UInt64.toBitVec_inj.mp (congrArg GF2_64.val h0)
  have e1 : a1 = b1 := UInt64.toBitVec_inj.mp (congrArg GF2_64.val h1)
  subst e0; subst e1; rfl

theorem gf128AsMulBetaX63U_eq_mul (a : GF128AS) :
    gf128AsMulBetaX63U a = gf128AsMulExec gf128AsBetaU a := by
  apply gf128As_ext
  · rw [(gf128AsMulExec_coords gf128AsBetaU a).1]
    unfold gf128AsMulBetaX63U gf128AsBetaU
    dsimp only
    rw [mulX63Exec_eq_syntax, mulX63Exec_eq_syntax]
    have hZ : (⟨(0 : UInt64).toBitVec⟩ : GF2_64) = GF2_64.zero := rfl
    rw [hZ, GF2_64.zero_mul, GF2_64.zero_add]
  · rw [(gf128AsMulExec_coords gf128AsBetaU a).2]
    unfold gf128AsMulBetaX63U gf128AsBetaU
    dsimp only
    rw [mulX63Exec_eq_syntax]
    have hZ : (⟨(0 : UInt64).toBitVec⟩ : GF2_64) = GF2_64.zero := rfl
    have hAdd : (⟨(a.w0 ^^^ a.w1).toBitVec⟩ : GF2_64) = GF2_64.add ⟨a.w0.toBitVec⟩ ⟨a.w1.toBitVec⟩ := by
      simp [GF2_64.add]
    rw [hZ, hAdd, GF2_64.zero_mul, GF2_64.zero_add, GF2_64.left_distrib]

theorem gf128As_add_assoc (a b c : GF128AS) :
    gf128AsAddExec (gf128AsAddExec a b) c = gf128AsAddExec a (gf128AsAddExec b c) := by
  rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩; rcases c with ⟨c0, c1⟩
  unfold gf128AsAddExec; dsimp only; congr 1 <;> ac_rfl

theorem gf128As_add_comm (a b : GF128AS) :
    gf128AsAddExec a b = gf128AsAddExec b a := by
  rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩
  unfold gf128AsAddExec; dsimp only; congr 1 <;> ac_rfl

theorem gf128As_zero_add (a : GF128AS) : gf128AsAddExec gf128AsZero a = a := by
  rcases a with ⟨a0, a1⟩; simp only [gf128AsAddExec, gf128AsZero, u64_zero_xor]

theorem gf128As_add_zero (a : GF128AS) : gf128AsAddExec a gf128AsZero = a := by
  rcases a with ⟨a0, a1⟩; simp only [gf128AsAddExec, gf128AsZero, u64_xor_zero]

theorem gf128As_char2_add_self (a : GF128AS) : gf128AsAddExec a a = gf128AsZero := by
  rcases a with ⟨a0, a1⟩; simp only [gf128AsAddExec, gf128AsZero, u64_xor_self]

theorem gf128As_one_mul (a : GF128AS) : gf128AsMulExec gf128AsOne a = a := by
  apply gf128As_ext
  · rw [(gf128AsMulExec_coords gf128AsOne a).1]
    change GF2_64.add (GF2_64.mul GF2_64.one ⟨a.w0.toBitVec⟩)
      (GF2_64.mul ⟨asBeta64.toBitVec⟩ (GF2_64.mul GF2_64.zero ⟨a.w1.toBitVec⟩)) = _
    simp only [GF2_64.one_mul, GF2_64.zero_mul, GF2_64.mul_zero, GF2_64.add_zero]
  · rw [(gf128AsMulExec_coords gf128AsOne a).2]
    change GF2_64.add (GF2_64.add (GF2_64.mul GF2_64.one ⟨a.w1.toBitVec⟩)
      (GF2_64.mul GF2_64.zero ⟨a.w0.toBitVec⟩)) (GF2_64.mul GF2_64.zero ⟨a.w1.toBitVec⟩) = _
    simp only [GF2_64.one_mul, GF2_64.zero_mul, GF2_64.add_zero]

theorem gf128As_zero_mul (a : GF128AS) : gf128AsMulExec gf128AsZero a = gf128AsZero := by
  apply gf128As_ext
  · rw [(gf128AsMulExec_coords gf128AsZero a).1]
    change GF2_64.add (GF2_64.mul GF2_64.zero ⟨a.w0.toBitVec⟩)
      (GF2_64.mul ⟨asBeta64.toBitVec⟩ (GF2_64.mul GF2_64.zero ⟨a.w1.toBitVec⟩)) = GF2_64.zero
    simp only [GF2_64.zero_mul, GF2_64.mul_zero, GF2_64.add_zero]
  · rw [(gf128AsMulExec_coords gf128AsZero a).2]
    change GF2_64.add (GF2_64.add (GF2_64.mul GF2_64.zero ⟨a.w1.toBitVec⟩)
      (GF2_64.mul GF2_64.zero ⟨a.w0.toBitVec⟩)) (GF2_64.mul GF2_64.zero ⟨a.w1.toBitVec⟩) = GF2_64.zero
    simp only [GF2_64.zero_mul, GF2_64.add_zero]

theorem gf128As_mul_comm (a b : GF128AS) : gf128AsMulExec a b = gf128AsMulExec b a := by
  apply gf128As_ext
  · rw [(gf128AsMulExec_coords a b).1, (gf128AsMulExec_coords b a).1]; ac_rfl
  · rw [(gf128AsMulExec_coords a b).2, (gf128AsMulExec_coords b a).2]; ac_rfl

theorem gf128As_mul_one (a : GF128AS) : gf128AsMulExec a gf128AsOne = a := by
  rw [gf128As_mul_comm, gf128As_one_mul]

theorem gf128As_mul_zero (a : GF128AS) : gf128AsMulExec a gf128AsZero = gf128AsZero := by
  rw [gf128As_mul_comm, gf128As_zero_mul]

theorem gf128As_left_distrib (a b c : GF128AS) :
    gf128AsMulExec a (gf128AsAddExec b c) =
      gf128AsAddExec (gf128AsMulExec a b) (gf128AsMulExec a c) := by
  have hAddLift : ∀ x y : UInt64,
      (⟨(x ^^^ y).toBitVec⟩ : GF2_64) = GF2_64.add ⟨x.toBitVec⟩ ⟨y.toBitVec⟩ := by
    intro x y; simp [GF2_64.add]
  apply gf128As_ext
  · rw [(gf128AsMulExec_coords a (gf128AsAddExec b c)).1]
    dsimp only [gf128AsAddExec]
    rw [hAddLift, hAddLift, hAddLift,
        (gf128AsMulExec_coords a b).1, (gf128AsMulExec_coords a c).1,
        GF2_64.left_distrib, GF2_64.left_distrib, GF2_64.left_distrib]
    ac_rfl
  · rw [(gf128AsMulExec_coords a (gf128AsAddExec b c)).2]
    dsimp only [gf128AsAddExec]
    rw [hAddLift, hAddLift, hAddLift,
        (gf128AsMulExec_coords a b).2, (gf128AsMulExec_coords a c).2,
        GF2_64.left_distrib, GF2_64.left_distrib, GF2_64.left_distrib]
    ac_rfl

theorem gf128As_right_distrib (a b c : GF128AS) :
    gf128AsMulExec (gf128AsAddExec a b) c =
      gf128AsAddExec (gf128AsMulExec a c) (gf128AsMulExec b c) := by
  rw [gf128As_mul_comm, gf128As_left_distrib, gf128As_mul_comm c a, gf128As_mul_comm c b]

theorem gf128As_mul_assoc (a b c : GF128AS) :
    gf128AsMulExec (gf128AsMulExec a b) c = gf128AsMulExec a (gf128AsMulExec b c) := by
  apply gf128As_ext
  · rw [(gf128AsMulExec_coords (gf128AsMulExec a b) c).1,
        (gf128AsMulExec_coords a (gf128AsMulExec b c)).1,
        (gf128AsMulExec_coords a b).1, (gf128AsMulExec_coords a b).2,
        (gf128AsMulExec_coords b c).1, (gf128AsMulExec_coords b c).2]
    simp only [GF2_64.left_distrib, GF2_64.right_distrib]
    ac_rfl
  · rw [(gf128AsMulExec_coords (gf128AsMulExec a b) c).2,
        (gf128AsMulExec_coords a (gf128AsMulExec b c)).2,
        (gf128AsMulExec_coords a b).1, (gf128AsMulExec_coords a b).2,
        (gf128AsMulExec_coords b c).1, (gf128AsMulExec_coords b c).2]
    simp only [GF2_64.left_distrib, GF2_64.right_distrib]
    ac_rfl

private local instance : Std.Associative gf128AsAddExec := ⟨gf128As_add_assoc⟩
private local instance : Std.Commutative gf128AsAddExec := ⟨gf128As_add_comm⟩
private local instance : Std.Associative gf128AsMulExec := ⟨gf128As_mul_assoc⟩
private local instance : Std.Commutative gf128AsMulExec := ⟨gf128As_mul_comm⟩

/-- Lawful `CommRingModel` for packed Artin–Schreier `GF128AS`. -/
@[expose] def gf128AsRingModel : CommRingModel GF128AS where
  zero := gf128AsZero
  one  := gf128AsOne
  add  := gf128AsAddExec
  mul  := gf128AsMulExec
  neg  := fun a => a
  add_assoc := gf128As_add_assoc
  add_comm  := gf128As_add_comm
  zero_add  := gf128As_zero_add
  add_zero  := gf128As_add_zero
  add_left_neg := gf128As_char2_add_self
  mul_assoc := gf128As_mul_assoc
  mul_comm  := gf128As_mul_comm
  one_mul   := gf128As_one_mul
  mul_one   := gf128As_mul_one
  zero_mul  := gf128As_zero_mul
  mul_zero  := gf128As_mul_zero
  left_distrib  := gf128As_left_distrib
  right_distrib := gf128As_right_distrib

/-- Packed 4-limb Artin–Schreier $\mathbb{F}_{2^{256}} = \mathbb{F}_{2^{128}}[V]/(V^2 + V + X^{63} U)$ word. -/
structure GF256Word where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  deriving DecidableEq, Repr, Inhabited

@[inline, expose] def gf256Zero : GF256Word := ⟨0, 0, 0, 0⟩
@[inline, expose] def gf256One  : GF256Word := ⟨1, 0, 0, 0⟩

@[inline, expose] def gf256Lo (a : GF256Word) : GF128AS := ⟨a.w0, a.w1⟩
@[inline, expose] def gf256Hi (a : GF256Word) : GF128AS := ⟨a.w2, a.w3⟩

@[inline, expose] def gf256AddExec (a b : GF256Word) : GF256Word :=
  ⟨a.w0 ^^^ b.w0, a.w1 ^^^ b.w1, a.w2 ^^^ b.w2, a.w3 ^^^ b.w3⟩

/-- 9-`clmul64` Karatsuba multiplication in $\mathbb{F}_{2^{256}}$ (0 constant CLMULs). -/
@[inline, expose] def gf256MulExec (a b : GF256Word) : GF256Word :=
  let aLo : GF128AS := ⟨a.w0, a.w1⟩
  let aHi : GF128AS := ⟨a.w2, a.w3⟩
  let bLo : GF128AS := ⟨b.w0, b.w1⟩
  let bHi : GF128AS := ⟨b.w2, b.w3⟩
  let q0  := gf128AsMulExec aLo bLo
  let q1  := gf128AsMulExec aHi bHi
  let q01 := gf128AsMulExec (gf128AsAddExec aLo aHi) (gf128AsAddExec bLo bHi)
  let lo  := gf128AsAddExec q0 (gf128AsMulBetaX63U q1)
  let hi  := gf128AsAddExec q01 q0
  ⟨lo.w0, lo.w1, hi.w0, hi.w1⟩

theorem gf256MulExec_halves (a b : GF256Word) :
    gf256Lo (gf256MulExec a b) =
      gf128AsAddExec (gf128AsMulExec (gf256Lo a) (gf256Lo b))
        (gf128AsMulExec gf128AsBetaU (gf128AsMulExec (gf256Hi a) (gf256Hi b))) ∧
    gf256Hi (gf256MulExec a b) =
      gf128AsAddExec
        (gf128AsAddExec (gf128AsMulExec (gf256Lo a) (gf256Hi b))
          (gf128AsMulExec (gf256Hi a) (gf256Lo b)))
        (gf128AsMulExec (gf256Hi a) (gf256Hi b)) := by
  rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
  unfold gf256MulExec gf256Lo gf256Hi
  dsimp only
  constructor
  · rw [gf128AsMulBetaX63U_eq_mul]
  · simp only [gf128As_left_distrib, gf128As_right_distrib]
    let m00 := gf128AsMulExec ⟨a0, a1⟩ ⟨b0, b1⟩
    let m01 := gf128AsMulExec ⟨a0, a1⟩ ⟨b2, b3⟩
    let m10 := gf128AsMulExec ⟨a2, a3⟩ ⟨b0, b1⟩
    let m11 := gf128AsMulExec ⟨a2, a3⟩ ⟨b2, b3⟩
    calc gf128AsAddExec (gf128AsAddExec (gf128AsAddExec m00 m10) (gf128AsAddExec m01 m11)) m00
        = gf128AsAddExec (gf128AsAddExec (gf128AsAddExec m01 m10) m11) (gf128AsAddExec m00 m00) := by ac_rfl
      _ = gf128AsAddExec (gf128AsAddExec m01 m10) m11 := by
            rw [gf128As_char2_add_self, gf128As_add_zero]

theorem gf256_ext {a b : GF256Word}
    (hLo : gf256Lo a = gf256Lo b) (hHi : gf256Hi a = gf256Hi b) : a = b := by
  rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
  unfold gf256Lo at hLo
  unfold gf256Hi at hHi
  cases hLo; cases hHi; rfl

/-- Characteristic-2 self-cancellation identity for packed `GF256Word`. -/
theorem gf256_char2_add_self (a : GF256Word) : gf256AddExec a a = gf256Zero := by
  rcases a with ⟨w0, w1, w2, w3⟩
  simp only [gf256AddExec, gf256Zero, u64_xor_self]

/-- Lawful `CommRingModel` on packed Artin–Schreier `GF256Word`
($\mathbb{F}_{2^{256}} = \mathbb{F}_{2^{128}}[V]/(V^2 + V + X^{63} U)$). -/
@[expose] def gf256RingModel : CommRingModel GF256Word where
  zero := gf256Zero
  one  := gf256One
  add  := gf256AddExec
  mul  := gf256MulExec
  neg  := fun a => a
  add_assoc := fun a b c => by
    rcases a with ⟨_, _, _, _⟩; rcases b with ⟨_, _, _, _⟩; rcases c with ⟨_, _, _, _⟩
    unfold gf256AddExec; dsimp only; congr 1 <;> ac_rfl
  add_comm := fun a b => by
    rcases a with ⟨_, _, _, _⟩; rcases b with ⟨_, _, _, _⟩
    unfold gf256AddExec; dsimp only; congr 1 <;> ac_rfl
  zero_add := fun a => by
    rcases a with ⟨_, _, _, _⟩; simp only [gf256AddExec, gf256Zero, u64_zero_xor]
  add_zero := fun a => by
    rcases a with ⟨_, _, _, _⟩; simp only [gf256AddExec, gf256Zero, u64_xor_zero]
  add_left_neg := gf256_char2_add_self
  mul_assoc := fun a b c => by
    apply gf256_ext
    · rw [(gf256MulExec_halves (gf256MulExec a b) c).1,
          (gf256MulExec_halves a (gf256MulExec b c)).1,
          (gf256MulExec_halves a b).1, (gf256MulExec_halves a b).2,
          (gf256MulExec_halves b c).1, (gf256MulExec_halves b c).2]
      simp only [gf128As_left_distrib, gf128As_right_distrib]
      ac_rfl
    · rw [(gf256MulExec_halves (gf256MulExec a b) c).2,
          (gf256MulExec_halves a (gf256MulExec b c)).2,
          (gf256MulExec_halves a b).1, (gf256MulExec_halves a b).2,
          (gf256MulExec_halves b c).1, (gf256MulExec_halves b c).2]
      simp only [gf128As_left_distrib, gf128As_right_distrib]
      ac_rfl
  mul_comm := fun a b => by
    apply gf256_ext
    · rw [(gf256MulExec_halves a b).1, (gf256MulExec_halves b a).1]; ac_rfl
    · rw [(gf256MulExec_halves a b).2, (gf256MulExec_halves b a).2]; ac_rfl
  one_mul := fun a => by
    apply gf256_ext
    · rw [(gf256MulExec_halves gf256One a).1]
      change gf128AsAddExec (gf128AsMulExec gf128AsOne (gf256Lo a))
        (gf128AsMulExec gf128AsBetaU (gf128AsMulExec gf128AsZero (gf256Hi a))) = gf256Lo a
      simp only [gf128As_one_mul, gf128As_zero_mul, gf128As_mul_zero, gf128As_add_zero]
    · rw [(gf256MulExec_halves gf256One a).2]
      change gf128AsAddExec (gf128AsAddExec (gf128AsMulExec gf128AsOne (gf256Hi a))
        (gf128AsMulExec gf128AsZero (gf256Lo a))) (gf128AsMulExec gf128AsZero (gf256Hi a)) = gf256Hi a
      simp only [gf128As_one_mul, gf128As_zero_mul, gf128As_add_zero]
  mul_one := fun a => by
    apply gf256_ext
    · rw [(gf256MulExec_halves a gf256One).1]
      change gf128AsAddExec (gf128AsMulExec (gf256Lo a) gf128AsOne)
        (gf128AsMulExec gf128AsBetaU (gf128AsMulExec (gf256Hi a) gf128AsZero)) = gf256Lo a
      simp only [gf128As_mul_one, gf128As_mul_zero, gf128As_add_zero]
    · rw [(gf256MulExec_halves a gf256One).2]
      change gf128AsAddExec (gf128AsAddExec (gf128AsMulExec (gf256Lo a) gf128AsZero)
        (gf128AsMulExec (gf256Hi a) gf128AsOne)) (gf128AsMulExec (gf256Hi a) gf128AsZero) = gf256Hi a
      simp only [gf128As_mul_zero, gf128As_mul_one, gf128As_zero_add, gf128As_add_zero]
  zero_mul := fun a => by
    apply gf256_ext
    · rw [(gf256MulExec_halves gf256Zero a).1]
      change gf128AsAddExec (gf128AsMulExec gf128AsZero (gf256Lo a))
        (gf128AsMulExec gf128AsBetaU (gf128AsMulExec gf128AsZero (gf256Hi a))) = gf128AsZero
      simp only [gf128As_zero_mul, gf128As_mul_zero, gf128As_add_zero]
    · rw [(gf256MulExec_halves gf256Zero a).2]
      change gf128AsAddExec (gf128AsAddExec (gf128AsMulExec gf128AsZero (gf256Hi a))
        (gf128AsMulExec gf128AsZero (gf256Lo a))) (gf128AsMulExec gf128AsZero (gf256Hi a)) = gf128AsZero
      simp only [gf128As_zero_mul, gf128As_add_zero]
  mul_zero := fun a => by
    apply gf256_ext
    · rw [(gf256MulExec_halves a gf256Zero).1]
      change gf128AsAddExec (gf128AsMulExec (gf256Lo a) gf128AsZero)
        (gf128AsMulExec gf128AsBetaU (gf128AsMulExec (gf256Hi a) gf128AsZero)) = gf128AsZero
      simp only [gf128As_mul_zero, gf128As_add_zero]
    · rw [(gf256MulExec_halves a gf256Zero).2]
      change gf128AsAddExec (gf128AsAddExec (gf128AsMulExec (gf256Lo a) gf128AsZero)
        (gf128AsMulExec (gf256Hi a) gf128AsZero)) (gf128AsMulExec (gf256Hi a) gf128AsZero) = gf128AsZero
      simp only [gf128As_mul_zero, gf128As_add_zero]
  left_distrib := fun a b c => by
    apply gf256_ext
    · rw [(gf256MulExec_halves a (gf256AddExec b c)).1]
      change gf128AsAddExec (gf128AsMulExec (gf256Lo a) (gf128AsAddExec (gf256Lo b) (gf256Lo c)))
        (gf128AsMulExec gf128AsBetaU (gf128AsMulExec (gf256Hi a) (gf128AsAddExec (gf256Hi b) (gf256Hi c)))) =
        gf128AsAddExec (gf256Lo (gf256MulExec a b)) (gf256Lo (gf256MulExec a c))
      rw [(gf256MulExec_halves a b).1, (gf256MulExec_halves a c).1,
          gf128As_left_distrib, gf128As_left_distrib, gf128As_left_distrib]
      ac_rfl
    · rw [(gf256MulExec_halves a (gf256AddExec b c)).2]
      change gf128AsAddExec
        (gf128AsAddExec (gf128AsMulExec (gf256Lo a) (gf128AsAddExec (gf256Hi b) (gf256Hi c)))
          (gf128AsMulExec (gf256Hi a) (gf128AsAddExec (gf256Lo b) (gf256Lo c))))
        (gf128AsMulExec (gf256Hi a) (gf128AsAddExec (gf256Hi b) (gf256Hi c))) =
        gf128AsAddExec (gf256Hi (gf256MulExec a b)) (gf256Hi (gf256MulExec a c))
      rw [(gf256MulExec_halves a b).2, (gf256MulExec_halves a c).2,
          gf128As_left_distrib, gf128As_left_distrib, gf128As_left_distrib]
      ac_rfl
  right_distrib := fun a b c => by
    apply gf256_ext
    · rw [(gf256MulExec_halves (gf256AddExec a b) c).1]
      change gf128AsAddExec (gf128AsMulExec (gf128AsAddExec (gf256Lo a) (gf256Lo b)) (gf256Lo c))
        (gf128AsMulExec gf128AsBetaU (gf128AsMulExec (gf128AsAddExec (gf256Hi a) (gf256Hi b)) (gf256Hi c))) =
        gf128AsAddExec (gf256Lo (gf256MulExec a c)) (gf256Lo (gf256MulExec b c))
      rw [(gf256MulExec_halves a c).1, (gf256MulExec_halves b c).1,
          gf128As_right_distrib, gf128As_right_distrib, gf128As_left_distrib]
      ac_rfl
    · rw [(gf256MulExec_halves (gf256AddExec a b) c).2]
      change gf128AsAddExec
        (gf128AsAddExec (gf128AsMulExec (gf128AsAddExec (gf256Lo a) (gf256Lo b)) (gf256Hi c))
          (gf128AsMulExec (gf128AsAddExec (gf256Hi a) (gf256Hi b)) (gf256Lo c)))
        (gf128AsMulExec (gf128AsAddExec (gf256Hi a) (gf256Hi b)) (gf256Hi c)) =
        gf128AsAddExec (gf256Hi (gf256MulExec a c)) (gf256Hi (gf256MulExec b c))
      rw [(gf256MulExec_halves a c).2, (gf256MulExec_halves b c).2,
          gf128As_right_distrib, gf128As_right_distrib, gf128As_right_distrib]
      ac_rfl

/-- Structure-of-Arrays (SoA-4) unboxed storage for `GF(2^256)` vectors (`4 × Array UInt64`). -/
structure SoA4GF256 where
  l0 : Array UInt64
  l1 : Array UInt64
  l2 : Array UInt64
  l3 : Array UInt64
  deriving DecidableEq, Repr, Inhabited

/-- Well-formedness invariant: all 4 limb lanes of a `SoA4GF256` have equal length. -/
@[expose] def SoA4GF256.wf (s : SoA4GF256) : Prop :=
  s.l0.size = s.l1.size ∧ s.l1.size = s.l2.size ∧ s.l2.size = s.l3.size

@[inline, expose] def soa4Empty : SoA4GF256 := ⟨#[], #[], #[], #[]⟩

/-- Closed zero-premise witness for `SoA4GF256.wf`. -/
theorem soa4_wf_witness : soa4Empty.wf := ⟨rfl, rfl, rfl⟩

@[inline, expose] def soa4Size (s : SoA4GF256) : Nat :=
  Nat.min (Nat.min s.l0.size s.l1.size) (Nat.min s.l2.size s.l3.size)

@[inline, expose] def soa4Get (s : SoA4GF256) (i : Nat) : GF256Word :=
  ⟨s.l0.getD i 0, s.l1.getD i 0, s.l2.getD i 0, s.l3.getD i 0⟩

@[inline, expose] def soa4Set (s : SoA4GF256) (i : Nat) (v : GF256Word) : SoA4GF256 :=
  ⟨s.l0.setIfInBounds i v.w0, s.l1.setIfInBounds i v.w1,
   s.l2.setIfInBounds i v.w2, s.l3.setIfInBounds i v.w3⟩

@[inline, expose] def soa4Push (s : SoA4GF256) (v : GF256Word) : SoA4GF256 :=
  ⟨s.l0.push v.w0, s.l1.push v.w1, s.l2.push v.w2, s.l3.push v.w3⟩

@[expose] def soa4Xor (a b : SoA4GF256) : SoA4GF256 :=
  let n := Nat.min (soa4Size a) (soa4Size b)
  ⟨soa3XorLaneLoop a.l0 b.l0 n 0 (Array.emptyWithCapacity n),
   soa3XorLaneLoop a.l1 b.l1 n 0 (Array.emptyWithCapacity n),
   soa3XorLaneLoop a.l2 b.l2 n 0 (Array.emptyWithCapacity n),
   soa3XorLaneLoop a.l3 b.l3 n 0 (Array.emptyWithCapacity n)⟩

@[expose] def soa4MulLoop (a b : SoA4GF256) (n i : Nat)
    (o0 o1 o2 o3 : Array UInt64) : SoA4GF256 :=
  if _ : i < n then
    let p := gf256MulExec
      ⟨a.l0.getD i 0, a.l1.getD i 0, a.l2.getD i 0, a.l3.getD i 0⟩
      ⟨b.l0.getD i 0, b.l1.getD i 0, b.l2.getD i 0, b.l3.getD i 0⟩
    soa4MulLoop a b n (i + 1) (o0.push p.w0) (o1.push p.w1) (o2.push p.w2) (o3.push p.w3)
  else
    ⟨o0, o1, o2, o3⟩
termination_by n - i

@[expose] def soa4Mul (a b : SoA4GF256) : SoA4GF256 :=
  let n := Nat.min (soa4Size a) (soa4Size b)
  soa4MulLoop a b n 0
    (Array.emptyWithCapacity n) (Array.emptyWithCapacity n)
    (Array.emptyWithCapacity n) (Array.emptyWithCapacity n)

@[expose] def soa4DotLoop (a b : SoA4GF256) (n i : Nat)
    (acc0 acc1 acc2 acc3 : UInt64) : GF256Word :=
  if _ : i < n then
    let p := gf256MulExec
      ⟨a.l0.getD i 0, a.l1.getD i 0, a.l2.getD i 0, a.l3.getD i 0⟩
      ⟨b.l0.getD i 0, b.l1.getD i 0, b.l2.getD i 0, b.l3.getD i 0⟩
    soa4DotLoop a b n (i + 1) (acc0 ^^^ p.w0) (acc1 ^^^ p.w1) (acc2 ^^^ p.w2) (acc3 ^^^ p.w3)
  else
    ⟨acc0, acc1, acc2, acc3⟩
termination_by n - i

@[expose] def soa4Dot (a b : SoA4GF256) : GF256Word :=
  let n := Nat.min (soa4Size a) (soa4Size b)
  soa4DotLoop a b n 0 0 0 0 0

@[expose] def soa4FoldLayerLoop (tbl : SoA4GF256) (chal : GF256Word) (half i : Nat)
    (o0 o1 o2 o3 : Array UInt64) : SoA4GF256 :=
  if _ : i < half then
    let i0 := 2 * i
    let i1 := i0 + 1
    let p := gf256MulExec chal
      ⟨tbl.l0.getD i1 0, tbl.l1.getD i1 0, tbl.l2.getD i1 0, tbl.l3.getD i1 0⟩
    soa4FoldLayerLoop tbl chal half (i + 1)
      (o0.push (tbl.l0.getD i0 0 ^^^ p.w0))
      (o1.push (tbl.l1.getD i0 0 ^^^ p.w1))
      (o2.push (tbl.l2.getD i0 0 ^^^ p.w2))
      (o3.push (tbl.l3.getD i0 0 ^^^ p.w3))
  else
    ⟨o0, o1, o2, o3⟩
termination_by half - i

/-- Sumcheck / BaseFold folding layer over `SoA4GF256`: collapses $2m \to m$ via `even ⊕ chal * odd`. -/
@[expose] def soa4FoldLayer (tbl : SoA4GF256) (chal : GF256Word) : SoA4GF256 :=
  let half := soa4Size tbl / 2
  soa4FoldLayerLoop tbl chal half 0
    (Array.emptyWithCapacity half) (Array.emptyWithCapacity half)
    (Array.emptyWithCapacity half) (Array.emptyWithCapacity half)

/-! ## 4. Unboxed `Fp61Exec` ($p_{61} = 2^{61} - 2^{54} + 1 = 127 \cdot 2^{54} + 1$) -/

/-- Prime modulus $p_{61} = 2^{61} - 2^{54} + 1 = 2287828610704211969$ as an unboxed `UInt64`. -/
@[inline, expose] def fp61ModU64 : UInt64 := 0x1fc0000000000001

theorem fp61ModU64_toNat : fp61ModU64.toNat = fp61Mod := by decide

/-- Convert canonical `a < fp61ModU64` (or arbitrary `UInt64`) to `Aurora.Core.Syntax.Fp61`. -/
@[inline, expose] def toSyntaxFp61 (a : UInt64) : Fp61 :=
  Fp61.ofNat a.toNat

/-- Convert `Aurora.Core.Syntax.Fp61` to canonical unboxed `UInt64`. -/
@[inline, expose] def ofSyntaxFp61 (a : Fp61) : UInt64 :=
  UInt64.ofNat a.val

/-- Unboxed addition modulo $p_{61}$ for canonical inputs $a, b < p_{61}$. -/
@[inline, expose] def fp61AddExec (a b : UInt64) : UInt64 :=
  let s := a + b
  if s >= fp61ModU64 then s - fp61ModU64 else s

/-- Unboxed subtraction modulo $p_{61}$ for canonical inputs $a, b < p_{61}$. -/
@[inline, expose] def fp61SubExec (a b : UInt64) : UInt64 :=
  if a >= b then a - b else (a + fp61ModU64) - b

/-- Unboxed negation modulo $p_{61}$ for canonical input $a < p_{61}$. -/
@[inline, expose] def fp61NegExec (a : UInt64) : UInt64 :=
  if a == 0 then 0 else fp61ModU64 - a

/-- Zero-`Nat` allocation-free multiplication modulo $p_{61} = 127 \cdot 2^{54} + 1$ for canonical
inputs $a, b < p_{61}$:
1. 32-bit split computes exact 122-bit product `lo + 2^64 * hi = a * b`;
2. Base-$2^{54}$ split yields `x0 + 2^54 * x1 + 2^108 * x2 = a * b` with `x0, x1 < 2^54`, `x2 ≤ 127^2`;
3. Two exact `UInt64` divisions by `127` exploit $127 \cdot 2^{54} = p_{61} - 1 \equiv -1 \pmod{p_{61}}$
   yielding canonical `pos, q1, q2 <<< 54 < p_{61}` and final answer `pos - q1 - (q2 <<< 54) (mod p_{61})`. -/
@[inline, expose] def fp61MulExec (a b : UInt64) : UInt64 :=
  let a0 := a &&& 0xFFFFFFFF
  let a1 := a >>> 32
  let b0 := b &&& 0xFFFFFFFF
  let b1 := b >>> 32
  let p00 := a0 * b0
  let p01 := a0 * b1
  let p10 := a1 * b0
  let p11 := a1 * b1
  let mid := p01 + p10
  let midLo := mid <<< 32
  let midHi := mid >>> 32
  let lo := p00 + midLo
  let carry : UInt64 := if lo < p00 then 1 else 0
  let hi := p11 + midHi + carry
  let x0 := lo &&& 0x003FFFFFFFFFFFFF
  let x1 := ((hi &&& 0x00000FFFFFFFFFFF) <<< 10) + (lo >>> 54)
  let x2 := hi >>> 44
  let q2 := x2 / 127
  let r2 := x2 % 127
  let y1 := (r2 <<< 54) + x1
  let q1 := y1 / 127
  let r1 := y1 % 127
  let pos := x0 + (r1 <<< 54)
  fp61SubExec (fp61SubExec pos q1) (q2 <<< 54)

private theorem u64_and_mask_toNat (x : UInt64) (k : Nat) (hk : k ≤ 64) :
    (x &&& UInt64.ofNat (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
  have hMod : (2 ^ k - 1) % 2 ^ 64 = 2 ^ k - 1 := by
    apply Nat.mod_eq_of_lt
    have hPow : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hk
    have hPos : 0 < 2 ^ k := Nat.two_pow_pos k
    omega
  rw [UInt64.toNat_and, UInt64.toNat_ofNat', hMod, Nat.and_two_pow_sub_one_eq_mod]

private theorem u64_and_32_toNat (x : UInt64) :
    (x &&& 0xFFFFFFFF).toNat = x.toNat % 2 ^ 32 := by
  have h := u64_and_mask_toNat x 32 (by decide)
  simpa using h

private theorem u64_and_54_toNat (x : UInt64) :
    (x &&& 0x003FFFFFFFFFFFFF).toNat = x.toNat % 2 ^ 54 := by
  have h := u64_and_mask_toNat x 54 (by decide)
  simpa using h

private theorem u64_and_44_toNat (x : UInt64) :
    (x &&& 0x00000FFFFFFFFFFF).toNat = x.toNat % 2 ^ 44 := by
  have h := u64_and_mask_toNat x 44 (by decide)
  simpa using h

private theorem u64_shr_lit_toNat (x s : UInt64) :
    (x >>> s).toNat = x.toNat / 2 ^ (s.toNat % 64) := by
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]

private theorem u64_shl_lit_toNat (x s : UInt64) :
    (x <<< s).toNat = (x.toNat * 2 ^ (s.toNat % 64)) % 2 ^ 64 := by
  rw [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem fp61AddExec_lt (a b : UInt64) (ha : a.toNat < fp61Mod) (hb : b.toNat < fp61Mod) :
    (fp61AddExec a b).toNat < fp61Mod := by
  unfold fp61AddExec
  dsimp only
  have hSum : (a + b).toNat = a.toNat + b.toNat := by
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt (by unfold fp61Mod at *; omega)
  by_cases hGe : a + b ≥ fp61ModU64
  · simp only [hGe, ↓reduceIte]
    have hGeNat : fp61Mod ≤ (a + b).toNat := by
      have h1 : fp61ModU64.toNat ≤ (a + b).toNat := hGe
      rwa [fp61ModU64_toNat] at h1
    rw [UInt64.toNat_sub_of_le _ _ hGe, fp61ModU64_toNat, hSum]
    unfold fp61Mod at *; omega
  · simp only [hGe, ↓reduceIte]
    have hLtNat : (a + b).toNat < fp61Mod := by
      have h1 : ¬ (fp61ModU64.toNat ≤ (a + b).toNat) := hGe
      rw [fp61ModU64_toNat] at h1
      omega
    exact hLtNat

theorem fp61SubExec_lt (a b : UInt64) (ha : a.toNat < fp61Mod) (hb : b.toNat < fp61Mod) :
    (fp61SubExec a b).toNat < fp61Mod := by
  unfold fp61SubExec
  by_cases hGe : a ≥ b
  · simp only [hGe, ↓reduceIte]
    rw [UInt64.toNat_sub_of_le _ _ hGe]
    omega
  · simp only [hGe, ↓reduceIte]
    have hLt : a.toNat < b.toNat := by
      have h1 : ¬ (b.toNat ≤ a.toNat) := hGe
      omega
    have hAdd : (a + fp61ModU64).toNat = a.toNat + fp61Mod := by
      rw [UInt64.toNat_add, fp61ModU64_toNat]
      exact Nat.mod_eq_of_lt (by unfold fp61Mod at *; omega)
    have hLe : b ≤ a + fp61ModU64 := by
      show b.toNat ≤ (a + fp61ModU64).toNat
      rw [hAdd]; omega
    rw [UInt64.toNat_sub_of_le _ _ hLe, hAdd]
    omega

theorem fp61AddExec_eq_syntax (a b : UInt64) (ha : a.toNat < fp61Mod) (hb : b.toNat < fp61Mod) :
    toSyntaxFp61 (fp61AddExec a b) = Fp61.add (toSyntaxFp61 a) (toSyntaxFp61 b) := by
  apply ModRing.mk_eq
  change (fp61AddExec a b).toNat % fp61Mod = (a.toNat % fp61Mod + b.toNat % fp61Mod) % fp61Mod
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (fp61AddExec_lt a b ha hb)]
  unfold fp61AddExec
  dsimp only
  have hSum : (a + b).toNat = a.toNat + b.toNat := by
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt (by unfold fp61Mod at *; omega)
  by_cases hGe : a + b ≥ fp61ModU64
  · simp only [hGe, ↓reduceIte]
    rw [UInt64.toNat_sub_of_le _ _ hGe, fp61ModU64_toNat, hSum]
    have hGeNat : fp61Mod ≤ a.toNat + b.toNat := by
      have h1 : fp61ModU64.toNat ≤ (a + b).toNat := hGe
      rw [fp61ModU64_toNat, hSum] at h1; exact h1
    have hSub : (a.toNat + b.toNat) = (a.toNat + b.toNat - fp61Mod) + fp61Mod := by omega
    calc a.toNat + b.toNat - fp61Mod
        = (a.toNat + b.toNat - fp61Mod) % fp61Mod := (Nat.mod_eq_of_lt (by omega)).symm
      _ = ((a.toNat + b.toNat - fp61Mod) + fp61Mod) % fp61Mod := (Nat.add_mod_right _ _).symm
      _ = (a.toNat + b.toNat) % fp61Mod := by rw [← hSub]
  · simp only [hGe, ↓reduceIte, hSum]
    have hLtNat : a.toNat + b.toNat < fp61Mod := by
      have h1 : ¬ (fp61ModU64.toNat ≤ (a + b).toNat) := hGe
      rw [fp61ModU64_toNat, hSum] at h1; omega
    exact (Nat.mod_eq_of_lt hLtNat).symm

theorem fp61SubExec_eq_syntax (a b : UInt64) (ha : a.toNat < fp61Mod) (hb : b.toNat < fp61Mod) :
    toSyntaxFp61 (fp61SubExec a b) = Fp61.add (toSyntaxFp61 a) (Fp61.neg (toSyntaxFp61 b)) := by
  apply ModRing.mk_eq
  change (fp61SubExec a b).toNat % fp61Mod =
    (a.toNat % fp61Mod + (fp61Mod - b.toNat % fp61Mod) % fp61Mod) % fp61Mod
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (fp61SubExec_lt a b ha hb),
      Nat.add_mod_mod]
  unfold fp61SubExec
  by_cases hGe : a ≥ b
  · simp only [hGe, ↓reduceIte]
    have hGeNat : b.toNat ≤ a.toNat := hGe
    rw [UInt64.toNat_sub_of_le _ _ hGe]
    have hEq : a.toNat + (fp61Mod - b.toNat) = (a.toNat - b.toNat) + fp61Mod := by omega
    rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · simp only [hGe, ↓reduceIte]
    have hLt : a.toNat < b.toNat := by
      have h1 : ¬ (b.toNat ≤ a.toNat) := hGe
      omega
    have hAdd : (a + fp61ModU64).toNat = a.toNat + fp61Mod := by
      rw [UInt64.toNat_add, fp61ModU64_toNat]
      exact Nat.mod_eq_of_lt (by unfold fp61Mod at *; omega)
    have hLe : b ≤ a + fp61ModU64 := by
      show b.toNat ≤ (a + fp61ModU64).toNat
      rw [hAdd]; omega
    rw [UInt64.toNat_sub_of_le _ _ hLe, hAdd]
    have hEq : a.toNat + (fp61Mod - b.toNat) = a.toNat + fp61Mod - b.toNat := by omega
    rw [hEq, Nat.mod_eq_of_lt (by omega)]

theorem fp61NegExec_eq_syntax (a : UInt64) (ha : a.toNat < fp61Mod) :
    toSyntaxFp61 (fp61NegExec a) = Fp61.neg (toSyntaxFp61 a) := by
  apply ModRing.mk_eq
  change (fp61NegExec a).toNat % fp61Mod = (fp61Mod - a.toNat % fp61Mod) % fp61Mod
  rw [Nat.mod_eq_of_lt ha]
  unfold fp61NegExec
  by_cases h0 : a == 0
  · simp only [h0, ↓reduceIte]
    have ha0 : a.toNat = 0 := by
      have : a = 0 := beq_iff_eq.mp h0
      subst this; rfl
    simp [ha0]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have haPos : 0 < a.toNat := by
      have hNe : a ≠ 0 := fun h => h0 (beq_iff_eq.mpr h)
      cases hEq : a.toNat with
      | zero =>
        exfalso
        apply hNe
        exact UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hEq)
      | succ _ => omega
    have hLe : a ≤ fp61ModU64 := by
      show a.toNat ≤ fp61ModU64.toNat
      rw [fp61ModU64_toNat]; omega
    rw [UInt64.toNat_sub_of_le _ _ hLe, fp61ModU64_toNat]

private theorem fp61Sub_val (x y : UInt64) (hx : x.toNat < fp61Mod) (hy : y.toNat < fp61Mod) :
    (fp61SubExec x y).toNat % fp61Mod = (x.toNat + (fp61Mod - y.toNat)) % fp61Mod := by
  have h := congrArg ModRing.val (fp61SubExec_eq_syntax x y hx hy)
  change (fp61SubExec x y).toNat % fp61Mod =
    (x.toNat % fp61Mod + (fp61Mod - y.toNat % fp61Mod) % fp61Mod) % fp61Mod at h
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.add_mod_mod] at h
  exact h

/-- **Exact Unboxed `Fp61` Multiplication Refinement (`fp61MulExec_eq_syntax`):**
Allocation-free `fp61MulExec` produces the exact canonical residue `< fp61Mod` matching
`Aurora.Core.Syntax.Fp61.mul` for all canonical `a, b < fp61Mod`. -/
theorem fp61MulExec_eq_syntax (a b : UInt64) (ha : a.toNat < fp61Mod) (hb : b.toNat < fp61Mod) :
    toSyntaxFp61 (fp61MulExec a b) = Fp61.mul (toSyntaxFp61 a) (toSyntaxFp61 b) ∧
    (fp61MulExec a b).toNat < fp61Mod := by
  have hpVal : fp61Mod = 127 * 2 ^ 54 + 1 := by decide
  have ha29 : a.toNat / 2 ^ 32 < 2 ^ 29 := by omega
  have hb29 : b.toNat / 2 ^ 32 < 2 ^ 29 := by omega
  unfold fp61MulExec
  dsimp only
  let a0 := a &&& 0xFFFFFFFF
  let a1 := a >>> 32
  let b0 := b &&& 0xFFFFFFFF
  let b1 := b >>> 32
  have ha0 : a0.toNat = a.toNat % 2 ^ 32 := u64_and_32_toNat a
  have hb0 : b0.toNat = b.toNat % 2 ^ 32 := u64_and_32_toNat b
  have ha1 : a1.toNat = a.toNat / 2 ^ 32 := u64_shr_lit_toNat a 32
  have hb1 : b1.toNat = b.toNat / 2 ^ 32 := u64_shr_lit_toNat b 32
  have ha0Lt : a0.toNat < 2 ^ 32 := by rw [ha0]; exact Nat.mod_lt _ (by decide)
  have hb0Lt : b0.toNat < 2 ^ 32 := by rw [hb0]; exact Nat.mod_lt _ (by decide)
  have ha1Lt : a1.toNat < 2 ^ 29 := by omega
  have hb1Lt : b1.toNat < 2 ^ 29 := by omega
  have haSplit : a.toNat = a0.toNat + 2 ^ 32 * a1.toNat := by
    rw [ha0, ha1]; have := Nat.div_add_mod a.toNat (2 ^ 32); omega
  have hbSplit : b.toNat = b0.toNat + 2 ^ 32 * b1.toNat := by
    rw [hb0, hb1]; have := Nat.div_add_mod b.toNat (2 ^ 32); omega
  let p00 := a0 * b0
  let p01 := a0 * b1
  let p10 := a1 * b0
  let p11 := a1 * b1
  have hp00Lt : a0.toNat * b0.toNat < 2 ^ 64 := by
    have : a0.toNat * b0.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hp01Lt : a0.toNat * b1.toNat < 2 ^ 61 := by
    have : a0.toNat * b1.toNat ≤ (2 ^ 32 - 1) * (2 ^ 29 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hp10Lt : a1.toNat * b0.toNat < 2 ^ 61 := by
    have : a1.toNat * b0.toNat ≤ (2 ^ 29 - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hp11Lt : a1.toNat * b1.toNat < 2 ^ 58 := by
    have : a1.toNat * b1.toNat ≤ (2 ^ 29 - 1) * (2 ^ 29 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hp00 : p00.toNat = a0.toNat * b0.toNat := by
    rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt hp00Lt
  have hp01 : p01.toNat = a0.toNat * b1.toNat := by
    rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by omega)
  have hp10 : p10.toNat = a1.toNat * b0.toNat := by
    rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by omega)
  have hp11 : p11.toNat = a1.toNat * b1.toNat := by
    rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by omega)
  let mid := p01 + p10
  have hMid : mid.toNat = p01.toNat + p10.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have hMidLt : mid.toNat < 2 ^ 62 := by omega
  let midLo := mid <<< 32
  let midHi := mid >>> 32
  have hMidHi : midHi.toNat = mid.toNat / 2 ^ 32 := u64_shr_lit_toNat mid 32
  have hMidLo : midLo.toNat = (mid.toNat % 2 ^ 32) * 2 ^ 32 := by
    have hShl : midLo.toNat = (mid.toNat * 2 ^ 32) % 2 ^ 64 := u64_shl_lit_toNat mid 32
    rw [hShl]
    have hDiv := Nat.div_add_mod mid.toNat (2 ^ 32)
    have hEq : mid.toNat * 2 ^ 32 = (mid.toNat % 2 ^ 32) * 2 ^ 32 + (mid.toNat / 2 ^ 32) * 2 ^ 64 := by
      omega
    rw [hEq, Nat.add_mul_mod_self_right]
    apply Nat.mod_eq_of_lt
    have : mid.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    omega
  let lo := p00 + midLo
  let carry : UInt64 := if lo < p00 then 1 else 0
  let hi := p11 + midHi + carry
  have hLoCarry : lo.toNat + 2 ^ 64 * carry.toNat = p00.toNat + midLo.toNat := by
    have hSum := UInt64.toNat_add p00 midLo
    have hp00B : p00.toNat < 2 ^ 64 := p00.toBitVec.isLt
    have hmlB : midLo.toNat < 2 ^ 64 := midLo.toBitVec.isLt
    by_cases hWrap : p00.toNat + midLo.toNat < 2 ^ 64
    · have hLoEq : lo.toNat = p00.toNat + midLo.toNat := by
        rw [hSum]; exact Nat.mod_eq_of_lt hWrap
      have hNotLt : ¬ (lo < p00) := by
        show ¬ (lo.toNat < p00.toNat); omega
      simp [carry, hNotLt, hLoEq]
    · have hLoEq : lo.toNat = p00.toNat + midLo.toNat - 2 ^ 64 := by
        have hSub : p00.toNat + midLo.toNat = (p00.toNat + midLo.toNat - 2 ^ 64) + 2 ^ 64 := by omega
        calc lo.toNat = (p00.toNat + midLo.toNat) % 2 ^ 64 := hSum
          _ = ((p00.toNat + midLo.toNat - 2 ^ 64) + 2 ^ 64) % 2 ^ 64 := by rw [← hSub]
          _ = (p00.toNat + midLo.toNat - 2 ^ 64) % 2 ^ 64 := Nat.add_mod_right _ _
          _ = p00.toNat + midLo.toNat - 2 ^ 64 := Nat.mod_eq_of_lt (by omega)
      have hIsLt : lo < p00 := by
        show lo.toNat < p00.toNat; omega
      simp [carry, hIsLt, hLoEq]; omega
  have hCarryLe : carry.toNat ≤ 1 := by
    dsimp only [carry]; split <;> decide
  have hHi : hi.toNat = p11.toNat + midHi.toNat + carry.toNat := by
    have h1 : (p11 + midHi).toNat = p11.toNat + midHi.toNat := by
      rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [UInt64.toNat_add, h1]
    exact Nat.mod_eq_of_lt (by omega)
  have hProd128 : lo.toNat + 2 ^ 64 * hi.toNat = a.toNat * b.toNat := by
    have hMidSplit : mid.toNat = mid.toNat % 2 ^ 32 + 2 ^ 32 * (mid.toNat / 2 ^ 32) := by
      have := Nat.div_add_mod mid.toNat (2 ^ 32); omega
    have hMulExpand : (a0.toNat + 2 ^ 32 * a1.toNat) * (b0.toNat + 2 ^ 32 * b1.toNat) =
        a0.toNat * b0.toNat + 2 ^ 32 * (a0.toNat * b1.toNat + a1.toNat * b0.toNat) +
          2 ^ 64 * (a1.toNat * b1.toNat) := by
      simp only [Nat.add_mul, Nat.mul_add]
      have h1 : a0.toNat * (2 ^ 32 * b1.toNat) = 2 ^ 32 * (a0.toNat * b1.toNat) := by
        rw [Nat.mul_left_comm]
      have h2 : 2 ^ 32 * a1.toNat * b0.toNat = 2 ^ 32 * (a1.toNat * b0.toNat) := by
        rw [Nat.mul_assoc]
      have h3 : 2 ^ 32 * a1.toNat * (2 ^ 32 * b1.toNat) = 2 ^ 64 * (a1.toNat * b1.toNat) := by
        calc 2 ^ 32 * a1.toNat * (2 ^ 32 * b1.toNat)
            = (2 ^ 32 * 2 ^ 32) * (a1.toNat * b1.toNat) := by
                rw [Nat.mul_assoc, Nat.mul_left_comm a1.toNat (2 ^ 32) b1.toNat, ← Nat.mul_assoc]
          _ = 2 ^ 64 * (a1.toNat * b1.toNat) := by rfl
      rw [h1, h2, h3]
      omega
    calc lo.toNat + 2 ^ 64 * hi.toNat
        = (lo.toNat + 2 ^ 64 * carry.toNat) + 2 ^ 64 * p11.toNat + 2 ^ 64 * midHi.toNat := by
            rw [hHi]; omega
      _ = p00.toNat + (mid.toNat % 2 ^ 32) * 2 ^ 32 + 2 ^ 64 * p11.toNat +
            2 ^ 64 * (mid.toNat / 2 ^ 32) := by rw [hLoCarry, hMidLo, hMidHi]
      _ = p00.toNat + 2 ^ 32 * mid.toNat + 2 ^ 64 * p11.toNat := by omega
      _ = a0.toNat * b0.toNat + 2 ^ 32 * (a0.toNat * b1.toNat + a1.toNat * b0.toNat) +
            2 ^ 64 * (a1.toNat * b1.toNat) := by rw [hp00, hMid, hp01, hp10, hp11]
      _ = (a0.toNat + 2 ^ 32 * a1.toNat) * (b0.toNat + 2 ^ 32 * b1.toNat) := hMulExpand.symm
      _ = a.toNat * b.toNat := by rw [← haSplit, ← hbSplit]
  -- Now analyze the base-2^54 decomposition of lo + 2^64 * hi
  let x0 := lo &&& 0x003FFFFFFFFFFFFF
  let x1 := ((hi &&& 0x00000FFFFFFFFFFF) <<< 10) + (lo >>> 54)
  let x2 := hi >>> 44
  have hx0 : x0.toNat = lo.toNat % 2 ^ 54 := u64_and_54_toNat lo
  have hx0Lt : x0.toNat < 2 ^ 54 := by rw [hx0]; exact Nat.mod_lt _ (by decide)
  have hLoShr54 : (lo >>> 54).toNat = lo.toNat / 2 ^ 54 := u64_shr_lit_toNat lo 54
  have hLoShr54Lt : (lo >>> 54).toNat < 2 ^ 10 := by
    have hLoB : lo.toNat < 2 ^ 64 := lo.toBitVec.isLt
    rw [hLoShr54]; omega
  have hHiAnd44 : (hi &&& 0x00000FFFFFFFFFFF).toNat = hi.toNat % 2 ^ 44 := u64_and_44_toNat hi
  have hHiAnd44Lt : (hi &&& 0x00000FFFFFFFFFFF).toNat < 2 ^ 44 := by
    rw [hHiAnd44]; exact Nat.mod_lt _ (by decide)
  have hHiShl10 : ((hi &&& 0x00000FFFFFFFFFFF) <<< 10).toNat = (hi.toNat % 2 ^ 44) * 2 ^ 10 := by
    rw [u64_shl_lit_toNat _ 10]
    change ((hi &&& 0x00000FFFFFFFFFFF).toNat * 2 ^ 10) % 2 ^ 64 = _
    rw [hHiAnd44]
    exact Nat.mod_eq_of_lt (by omega)
  have hx1 : x1.toNat = (hi.toNat % 2 ^ 44) * 2 ^ 10 + lo.toNat / 2 ^ 54 := by
    rw [UInt64.toNat_add, hHiShl10, hLoShr54]
    exact Nat.mod_eq_of_lt (by omega)
  have hx1Lt : x1.toNat < 2 ^ 54 := by omega
  have hx2 : x2.toNat = hi.toNat / 2 ^ 44 := u64_shr_lit_toNat hi 44
  have hBase54 : x0.toNat + 2 ^ 54 * x1.toNat + 2 ^ 108 * x2.toNat = a.toNat * b.toNat := by
    have hLoDiv := Nat.div_add_mod lo.toNat (2 ^ 54)
    have hHiDiv := Nat.div_add_mod hi.toNat (2 ^ 44)
    rw [← hProd128, hx0, hx1, hx2]
    calc lo.toNat % 2 ^ 54 + 2 ^ 54 * ((hi.toNat % 2 ^ 44) * 2 ^ 10 + lo.toNat / 2 ^ 54) +
            2 ^ 108 * (hi.toNat / 2 ^ 44)
        = (2 ^ 54 * (lo.toNat / 2 ^ 54) + lo.toNat % 2 ^ 54) +
            2 ^ 64 * (2 ^ 44 * (hi.toNat / 2 ^ 44) + hi.toNat % 2 ^ 44) := by omega
      _ = lo.toNat + 2 ^ 64 * hi.toNat := by rw [hLoDiv, hHiDiv]
  have hProdBound : a.toNat * b.toNat ≤ (127 * 2 ^ 54) * (127 * 2 ^ 54) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hx2Le : x2.toNat ≤ 127 * 127 := by
    have h1 : 2 ^ 108 * x2.toNat ≤ 127 * 127 * 2 ^ 108 := by
      calc 2 ^ 108 * x2.toNat ≤ x0.toNat + 2 ^ 54 * x1.toNat + 2 ^ 108 * x2.toNat := by omega
        _ = a.toNat * b.toNat := hBase54
        _ ≤ (127 * 2 ^ 54) * (127 * 2 ^ 54) := hProdBound
        _ = 127 * 127 * 2 ^ 108 := by decide
    omega
  let q2 := x2 / 127
  let r2 := x2 % 127
  have hq2 : q2.toNat = x2.toNat / 127 := by rw [UInt64.toNat_div]; rfl
  have hr2 : r2.toNat = x2.toNat % 127 := by rw [UInt64.toNat_mod]; rfl
  have hq2Le : q2.toNat ≤ 127 := by omega
  have hr2Lt : r2.toNat < 127 := by rw [hr2]; exact Nat.mod_lt _ (by decide)
  have hx2Div : 127 * q2.toNat + r2.toNat = x2.toNat := by
    rw [hq2, hr2]; exact Nat.div_add_mod x2.toNat 127
  let y1 := (r2 <<< 54) + x1
  have hr2Shl : (r2 <<< 54).toNat = r2.toNat * 2 ^ 54 := by
    rw [u64_shl_lit_toNat r2 54, show (54 : UInt64).toNat % 64 = 54 by decide]
    exact Nat.mod_eq_of_lt (by omega)
  have hy1 : y1.toNat = r2.toNat * 2 ^ 54 + x1.toNat := by
    rw [UInt64.toNat_add, hr2Shl]
    exact Nat.mod_eq_of_lt (by omega)
  have hy1Lt : y1.toNat < 127 * 2 ^ 54 := by omega
  let q1 := y1 / 127
  let r1 := y1 % 127
  have hq1 : q1.toNat = y1.toNat / 127 := by rw [UInt64.toNat_div]; rfl
  have hr1 : r1.toNat = y1.toNat % 127 := by rw [UInt64.toNat_mod]; rfl
  have hq1Lt : q1.toNat < fp61Mod := by omega
  have hr1Lt : r1.toNat < 127 := by rw [hr1]; exact Nat.mod_lt _ (by decide)
  have hy1Div : 127 * q1.toNat + r1.toNat = y1.toNat := by
    rw [hq1, hr1]; exact Nat.div_add_mod y1.toNat 127
  let pos := x0 + (r1 <<< 54)
  have hr1Shl : (r1 <<< 54).toNat = r1.toNat * 2 ^ 54 := by
    rw [u64_shl_lit_toNat r1 54, show (54 : UInt64).toNat % 64 = 54 by decide]
    exact Nat.mod_eq_of_lt (by omega)
  have hPos : pos.toNat = x0.toNat + r1.toNat * 2 ^ 54 := by
    rw [UInt64.toNat_add, hr1Shl]
    exact Nat.mod_eq_of_lt (by omega)
  have hPosLt : pos.toNat < fp61Mod := by omega
  have hq2Shl : (q2 <<< 54).toNat = q2.toNat * 2 ^ 54 := by
    rw [u64_shl_lit_toNat q2 54, show (54 : UInt64).toNat % 64 = 54 by decide]
    exact Nat.mod_eq_of_lt (by omega)
  have hq2ShlLt : (q2 <<< 54).toNat < fp61Mod := by omega
  have hStep1Lt : (fp61SubExec pos q1).toNat < fp61Mod := fp61SubExec_lt pos q1 hPosLt hq1Lt
  have hFinalLt : (fp61SubExec (fp61SubExec pos q1) (q2 <<< 54)).toNat < fp61Mod :=
    fp61SubExec_lt _ _ hStep1Lt hq2ShlLt
  refine ⟨?_, hFinalLt⟩
  apply ModRing.mk_eq
  change (fp61SubExec (fp61SubExec pos q1) (q2 <<< 54)).toNat % fp61Mod =
    (a.toNat % fp61Mod * (b.toNat % fp61Mod)) % fp61Mod
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  -- Exact algebraic congruence: a*b + q1 + q2*2^54 = pos + (q1 + q2*2^54) * fp61Mod
  have hCong : a.toNat * b.toNat + q1.toNat + (q2 <<< 54).toNat =
      pos.toNat + (q1.toNat + (q2 <<< 54).toNat) * fp61Mod := by
    rw [← hBase54, hPos, hq2Shl, hpVal]
    have hY1' : 127 * q1.toNat + r1.toNat = r2.toNat * 2 ^ 54 + x1.toNat := by
      rw [hy1Div, hy1]
    have hStep : x1.toNat + r2.toNat * 2 ^ 54 = 127 * q1.toNat + r1.toNat := by omega
    calc x0.toNat + 2 ^ 54 * x1.toNat + 2 ^ 108 * x2.toNat + q1.toNat + q2.toNat * 2 ^ 54
        = x0.toNat + 2 ^ 54 * x1.toNat + 2 ^ 108 * (127 * q2.toNat + r2.toNat) +
            q1.toNat + q2.toNat * 2 ^ 54 := by rw [hx2Div]
      _ = x0.toNat + 2 ^ 54 * (x1.toNat + r2.toNat * 2 ^ 54) +
            127 * q2.toNat * 2 ^ 108 + q1.toNat + q2.toNat * 2 ^ 54 := by omega
      _ = x0.toNat + 2 ^ 54 * (127 * q1.toNat + r1.toNat) +
            127 * q2.toNat * 2 ^ 108 + q1.toNat + q2.toNat * 2 ^ 54 := by rw [hStep]
      _ = x0.toNat + r1.toNat * 2 ^ 54 +
            (q1.toNat + q2.toNat * 2 ^ 54) * (127 * 2 ^ 54 + 1) := by omega
  -- Evaluate LHS modulo fp61Mod via fp61Sub_val
  rw [fp61Sub_val (fp61SubExec pos q1) (q2 <<< 54) hStep1Lt hq2ShlLt]
  have hSub1 : (fp61SubExec pos q1).toNat % fp61Mod =
      (pos.toNat + (fp61Mod - q1.toNat)) % fp61Mod := fp61Sub_val pos q1 hPosLt hq1Lt
  have hLhsEq : ((fp61SubExec pos q1).toNat + (fp61Mod - (q2 <<< 54).toNat)) % fp61Mod =
      (pos.toNat + (fp61Mod - q1.toNat) + (fp61Mod - (q2 <<< 54).toNat)) % fp61Mod := by
    rw [← Nat.mod_add_mod, hSub1, Nat.mod_add_mod]
  rw [hLhsEq]
  -- Show both sides are congruent mod fp61Mod by adding (q1 + q2*2^54)
  have hExact : pos.toNat + (fp61Mod - q1.toNat) + (fp61Mod - (q2 <<< 54).toNat) +
      (q1.toNat + (q2 <<< 54).toNat) * fp61Mod =
      a.toNat * b.toNat + 2 * fp61Mod := by omega
  have hMod1 : (pos.toNat + (fp61Mod - q1.toNat) + (fp61Mod - (q2 <<< 54).toNat)) % fp61Mod =
      (pos.toNat + (fp61Mod - q1.toNat) + (fp61Mod - (q2 <<< 54).toNat) +
        (q1.toNat + (q2 <<< 54).toNat) * fp61Mod) % fp61Mod := by
    rw [Nat.add_mul_mod_self_right]
  rw [hMod1, hExact, Nat.add_mul_mod_self_right]

/-! ### `Fp61Exec` Vector Kernels over `Array UInt64` -/

@[expose] def fp61VecAddLoop (a b : Array UInt64) (n i : Nat) (out : Array UInt64) : Array UInt64 :=
  if _ : i < n then
    fp61VecAddLoop a b n (i + 1) (out.push (fp61AddExec (a.getD i 0) (b.getD i 0)))
  else
    out
termination_by n - i

@[expose] def fp61VecAdd (a b : Array UInt64) : Array UInt64 :=
  let n := Nat.min a.size b.size
  fp61VecAddLoop a b n 0 (Array.emptyWithCapacity n)

@[expose] def fp61VecMulLoop (a b : Array UInt64) (n i : Nat) (out : Array UInt64) : Array UInt64 :=
  if _ : i < n then
    fp61VecMulLoop a b n (i + 1) (out.push (fp61MulExec (a.getD i 0) (b.getD i 0)))
  else
    out
termination_by n - i

@[expose] def fp61VecMul (a b : Array UInt64) : Array UInt64 :=
  let n := Nat.min a.size b.size
  fp61VecMulLoop a b n 0 (Array.emptyWithCapacity n)

@[expose] def fp61VecScaleLoop (s : UInt64) (a : Array UInt64) (n i : Nat)
    (out : Array UInt64) : Array UInt64 :=
  if _ : i < n then
    fp61VecScaleLoop s a n (i + 1) (out.push (fp61MulExec s (a.getD i 0)))
  else
    out
termination_by n - i

@[expose] def fp61VecScale (s : UInt64) (a : Array UInt64) : Array UInt64 :=
  fp61VecScaleLoop s a a.size 0 (Array.emptyWithCapacity a.size)

@[expose] def fp61VecDotLoop (a b : Array UInt64) (n i : Nat) (acc : UInt64) : UInt64 :=
  if _ : i < n then
    fp61VecDotLoop a b n (i + 1) (fp61AddExec acc (fp61MulExec (a.getD i 0) (b.getD i 0)))
  else
    acc
termination_by n - i

@[expose] def fp61VecDot (a b : Array UInt64) : UInt64 :=
  let n := Nat.min a.size b.size
  fp61VecDotLoop a b n 0 0

@[expose] def fp61FoldLayerLoop (tbl : Array UInt64) (chal : UInt64) (half i : Nat)
    (out : Array UInt64) : Array UInt64 :=
  if _ : i < half then
    let i0 := 2 * i
    let i1 := i0 + 1
    let v := fp61AddExec (tbl.getD i0 0) (fp61MulExec chal (tbl.getD i1 0))
    fp61FoldLayerLoop tbl chal half (i + 1) (out.push v)
  else
    out
termination_by half - i

/-- Sumcheck / BaseFold folding layer over `Fp61` (`Array UInt64`): `even + chal * odd (mod p_61)`. -/
@[expose] def fp61FoldLayer (tbl : Array UInt64) (chal : UInt64) : Array UInt64 :=
  let half := tbl.size / 2
  fp61FoldLayerLoop tbl chal half 0 (Array.emptyWithCapacity half)

/-- Concrete `Fp61` corner-case multiplication witness: $(-1) \cdot (-1) \equiv 1 \pmod{p_{61}}$. -/
theorem fp61MulExec_minus_one_sq_witness :
    fp61MulExec (fp61ModU64 - 1) (fp61ModU64 - 1) = 1 ∧
    fp61AddExec (fp61ModU64 - 1) 1 = 0 := by
  decide

end Aurora.Exec.FieldsSoA
