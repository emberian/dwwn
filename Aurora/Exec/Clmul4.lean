module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.FieldsSoA

/-!
A straight-line carryless product. The four masks of each nibble are independent.
Shift the original multiplicand at *fixed* offsets, avoiding the loop-carried
two-word shift and any lookup table indexed by the input.
-/

set_option autoImplicit false
public section

namespace Aurora.Exec

open FieldsSoA

namespace Clmul4

/-- High limb of the 128-bit shift by `i < 64`. Splitting the right shift
makes the zero offset work even on machines masking shift counts modulo 64. -/
@[always_inline, expose] def high (b i : UInt64) : UInt64 :=
  (b >>> 1) >>> (63 - i)

@[always_inline, expose] def term (a b i : UInt64) (s : UInt64 × UInt64) : UInt64 × UInt64 :=
  let mask := -((a >>> i) &&& 1)
  (s.1 ^^^ ((b <<< i) &&& mask), s.2 ^^^ (high b i &&& mask))

/-- Inline a group of four adjacent blocks of width `d`. -/
@[always_inline, expose] def four {α β : Type} [Add α] (f : α → β → β)
    (d i : α) (s : β) : β :=
  f (i + d + d + d) (f (i + d + d) (f (i + d) (f i s)))

end Clmul4

open Clmul4

@[always_inline, expose] def clmul64Nibble (a b i : UInt64) (s : UInt64 × UInt64) : UInt64 × UInt64 :=
  four (term a b) 1 i s

/-- Sixteen fully unrolled four-bit groups. Returns the low limb first. -/
@[inline, expose] def clmul64Word (a b : UInt64) : UInt64 × UInt64 :=
  four (four (clmul64Nibble a b) 4) 16 0 (0, 0)

namespace Clmul4

private theorem masked (x y z : UInt64) :
    z ^^^ (y &&& -(x &&& 1)) = if (x &&& 1) != 0 then z ^^^ y else z := by
  have le : (x &&& 1).toNat ≤ 1 := UInt64.and_le_right (a := x) (b := 1)
  have h : x &&& 1 = 0 ∨ x &&& 1 = 1 := by
    rcases Nat.eq_zero_or_pos (x &&& 1).toNat with h | h
    · exact .inl (UInt64.toNat.inj h)
    · exact .inr (UInt64.toNat.inj (Nat.le_antisymm le h))
  rcases h with h | h
  · rw [h, UInt64.neg_zero, UInt64.and_zero, UInt64.xor_zero]
    rfl
  · rw [h, UInt64.and_neg_one]
    rfl

private theorem shl (x : UInt64) (i : Nat) (hi : i < 64) :
    (x <<< UInt64.ofNat i).toBitVec = x.toBitVec <<< i := by
  have e : (UInt64.ofNat i).toNat % 64 = i := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show i < 2^64 by omega), Nat.mod_eq_of_lt hi]
  exact (congrArg (fun k : Nat => x.toBitVec <<< k) e)

private theorem shr (x : UInt64) (i : Nat) (hi : i < 64) :
    (x >>> UInt64.ofNat i).toBitVec = x.toBitVec >>> i := by
  have e : (UInt64.ofNat i).toNat % 64 = i := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show i < 2^64 by omega), Nat.mod_eq_of_lt hi]
  exact (congrArg (fun k : Nat => x.toBitVec >>> k) e)

private theorem high_bit (x : UInt64) (i j : Nat) (hi : i < 64) :
    (high x (UInt64.ofNat i)).toBitVec.getLsbD j =
      x.toBitVec.getLsbD (64 - i + j) := by
  unfold high
  erw [show (63 : UInt64) - UInt64.ofNat i = UInt64.ofNat (63-i) from
        (UInt64.ofNat_sub (show i ≤ 63 by omega)).symm,
      shr _ _ (by omega), shr x 1 (by decide),
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight,
      show 1 + (63 - i + j) = 64 - i + j by omega]

private theorem high_succ (x : UInt64) (i : Nat) (hi : i + 1 < 64) :
    (high x (UInt64.ofNat i) <<< 1) ^^^ ((x <<< UInt64.ofNat i) >>> 63) =
      high x (UInt64.ofNat (i + 1)) := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  erw [UInt64.toBitVec_xor, shl _ 1 (by decide), shr _ 63 (by decide),
      shl x i (by omega)]
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, high_bit _ _ _ (by omega),
      high_bit _ _ _ hi]
  cases j with
  | zero =>
    simp only [Nat.add_zero, show ¬ 63 < i by omega, show 64 - (i+1) = 63 - i by omega,
      decide_false, Bool.not_false]
    exact Bool.false_xor _
  | succ j =>
    have h : ¬ 63 + (j+1) < 64 := by omega
    simp only [hj, show ¬ j+1 < 1 by omega, h, decide_true, decide_false, Bool.not_false,
      Bool.true_and, Bool.false_and, Bool.xor_false, show 64 - i + (j+1-1) =
      64 - (i+1) + (j+1) by omega]

private def run (a b : UInt64) (n i : Nat) (s : UInt64 × UInt64) : UInt64 × UInt64 :=
  clmul64Loop n (a >>> UInt64.ofNat i) (b <<< UInt64.ofNat i) (high b (UInt64.ofNat i)) s.1 s.2

private theorem run_term (a b : UInt64) (n i : Nat) (s : UInt64 × UInt64)
    (h : i + (n + 1) ≤ 64) :
    run a b n (i + 1) (term a b (UInt64.ofNat i) s) = run a b (n + 1) i s := by
  simp only [run, term, masked, clmul64Loop]
  cases n with
  | zero => rfl
  | succ n =>
    have hi : i + 1 < 64 := by omega
    rw [high_succ b i hi]
    have e : (a >>> UInt64.ofNat i) >>> 1 = a >>> UInt64.ofNat (i+1) := by
      apply UInt64.toBitVec_inj.mp
      erw [shr _ 1 (by decide), shr a _ (by omega), shr a _ hi]
      apply BitVec.eq_of_getLsbD_eq
      intro j _
      simp only [BitVec.getLsbD_ushiftRight, Nat.add_assoc]
    have f : (b <<< UInt64.ofNat i) <<< 1 = b <<< UInt64.ofNat (i+1) := by
      apply UInt64.toBitVec_inj.mp
      erw [shl _ 1 (by decide), shl b _ (by omega), shl b _ hi, BitVec.shiftLeft_add]
    rw [e, f]

private theorem run_four (a b : UInt64) (d : Nat)
    (f : UInt64 → UInt64 × UInt64 → UInt64 × UInt64)
    (hf : ∀ n i s, i + (n + d) ≤ 64 →
      run a b n (i + d) (f (UInt64.ofNat i) s) = run a b (n + d) i s)
    (n i : Nat) (s : UInt64 × UInt64) (h : i + (n + d*4) ≤ 64) :
    run a b n (i + d*4) (four f (UInt64.ofNat d) (UInt64.ofNat i) s) =
      run a b (n + d*4) i s := by
  unfold four
  rw [← UInt64.ofNat_add, ← UInt64.ofNat_add, ← UInt64.ofNat_add,
      show i + d*4 = i + d + d + d + d by omega,
      hf n _ _ (by omega), hf _ _ _ (by omega), hf _ _ _ (by omega), hf _ _ _ (by omega),
      show n + d + d + d + d = n + d*4 by omega]

private theorem high_zero (b : UInt64) : high b 0 = 0 := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j _
  erw [high_bit b 0 j (by decide), BitVec.getLsbD_of_ge _ _ (by omega)]
  simp only [UInt64.toBitVec_zero, BitVec.getLsbD_zero]

/-- A single natural number lets kernel reduction use primitive shifts, XOR and
multiplication by a bit, without reconstructing both limbs after every term. -/
@[expose] def monomial (a b i s : Nat) : Nat :=
  s ^^^ ((b <<< i) * ((a >>> i) &&& 1))

@[expose] def limbs (s : Nat) : UInt64 × UInt64 :=
  (UInt64.ofNat s, UInt64.ofNat (s >>> 64))

private theorem high_limb (b : UInt64) (i : Nat) (hi : i < 64) :
    UInt64.ofNat ((b.toNat <<< i) >>> 64) = high b (UInt64.ofNat i) := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [UInt64.toBitVec_ofNat', BitVec.getLsbD_ofNat, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
    high_bit b i j hi, show 64+j-i = 64-i+j by omega]
  simp only [hj, show 64+j ≥ i by omega, decide_true, Bool.true_and]
  rfl

private theorem limbs_monomial (a b : UInt64) (i s : Nat) (hi : i + 1 ≤ 64) :
    limbs (monomial a.toNat b.toNat i s) = term a b (UInt64.ofNat i) (limbs s) := by
  have e : (a.toNat >>> i) &&& 1 = ((a >>> UInt64.ofNat i) &&& 1).toNat := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (show i < 2^64 by omega), Nat.mod_eq_of_lt (show i < 64 from hi)]
    rfl
  simp only [term, masked, monomial, e, limbs]
  split
  · rename_i h
    have le : ((a >>> UInt64.ofNat i) &&& 1).toNat ≤ 1 := UInt64.and_le_right
    have ne : ((a >>> UInt64.ofNat i) &&& 1).toNat ≠ 0 :=
      fun he => (bne_iff_ne.mp h) (UInt64.toNat.inj he)
    rw [Nat.le_antisymm le (Nat.pos_of_ne_zero ne), Nat.mul_one, Nat.shiftRight_xor_distrib,
      UInt64.ofNat_xor, UInt64.ofNat_xor, UInt64.ofNat_shiftLeft _ _ hi, UInt64.ofNat_toNat,
      high_limb b i hi]
  · rename_i h
    have eq := Decidable.byContradiction (fun hne => h (bne_iff_ne.mpr hne))
    rw [eq, UInt64.toNat_zero, Nat.mul_zero, Nat.xor_zero]

private theorem limbs_four (d : Nat) (f : Nat → Nat → Nat)
    (g : UInt64 → UInt64 × UInt64 → UInt64 × UInt64)
    (hf : ∀ i s, i + d ≤ 64 → limbs (f i s) = g (UInt64.ofNat i) (limbs s))
    (i s : Nat) (h : i + d*4 ≤ 64) :
    limbs (four f d i s) = four g (UInt64.ofNat d) (UInt64.ofNat i) (limbs s) := by
  unfold four
  rw [hf _ _ (by omega), hf _ _ (by omega), hf _ _ (by omega), hf _ _ (by omega)]
  simp only [UInt64.ofNat_add]

end Clmul4

/-- Carryless product in sixteen groups. Compiled callers use the same unrolling
on machine words by the exact equality below. -/
@[expose] def clmul64Fast (a b : UInt64) : UInt64 × UInt64 :=
  limbs (four (four (four (monomial a.toNat b.toNat) 1) 4) 16 0 0)

@[csimp] theorem clmul64Fast_csimp : clmul64Fast = clmul64Word := by
  funext a b
  have nib := limbs_four 1 (monomial a.toNat b.toNat) (term a b) (limbs_monomial a b)
  have block := limbs_four 4 _ (clmul64Nibble a b) nib
  exact limbs_four 16 _ (four (clmul64Nibble a b) 4) block 0 0 (by decide)

/-- Equality before any modular reduction, for arbitrary words. -/
theorem clmul64Fast_eq_clmul64 (a b : UInt64) : clmul64Fast a b = clmul64 a b := by
  rw [clmul64Fast_csimp]
  have nib := run_four a b 1 (term a b) (run_term a b)
  have block := run_four a b 4 (clmul64Nibble a b) nib
  have whole := run_four a b 16 (four (clmul64Nibble a b) 4) block 0 0 (0, 0) (by decide)
  change clmul64Word a b = clmul64Loop 64 (a >>> 0) (b <<< 0) (high b 0) 0 0 at whole
  rwa [UInt64.shiftRight_zero, UInt64.shiftLeft_zero, high_zero] at whole

end Aurora.Exec

end
