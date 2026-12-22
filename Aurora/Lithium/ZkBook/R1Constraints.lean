module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.CircuitField
public import Aurora.Proof.ProvableCircuit.Compiler

/-! # Rank-one gadgets over GF(2^192)

Every row is one `left * right = out` constraint of a `ProvableCircuit`.
The field has characteristic two, so a natural number is carried as a
vector of Boolean wires and a wire-level word is their sum against fixed
basis elements, one bit position of one limb each. The basis is injective
on 192 positions, which is the only property of the embedding used.

Each gadget comes with the exact set of wire assignments satisfying it.
The forward direction is used for soundness of the circuits built from
them and the reverse direction for their witness generators.
-/

set_option autoImplicit false

public section

namespace Aurora.Lithium.ZkCircuit

open Aurora.Prelude (CommRingModel)
open Aurora.Exec.FieldsSoA
open Aurora.Proof.ProvableCircuit
open Aurora.Exec.Circuit384

abbrev W := GF192Word
abbrev F : CommRingModel W := gf192RingModel

/-! ## Field facts -/

theorem add_self (a : W) : F.add a a = F.zero := F.add_left_neg a

theorem add_eq_zero {a b : W} (h : F.add a b = F.zero) : a = b :=
  calc a = F.add a F.zero := (F.add_zero a).symm
    _ = F.add a (F.add b b) := by rw [add_self]
    _ = F.add (F.add a b) b := (F.add_assoc a b b).symm
    _ = F.add F.zero b := by rw [h]
    _ = b := F.zero_add b

theorem add_right_iff {x c d : W} : F.add x c = d ↔ x = F.add d c := by
  constructor
  · intro h
    rw [← h, F.add_assoc, add_self, F.add_zero]
  · intro h
    rw [h, F.add_assoc, add_self, F.add_zero]

theorem add4 (a b c d : W) : F.add (F.add a b) (F.add c d) = F.add (F.add a c) (F.add b d) := by
  rw [F.add_assoc a b (F.add c d), ← F.add_assoc b c d, F.add_comm b c, F.add_assoc c b d,
    ← F.add_assoc a c (F.add b d)]

theorem one_ne_zero : F.one ≠ F.zero := by
  intro h
  have e : (1 : UInt64) = 0 := congrArg GF192Word.w0 h
  exact absurd e (by decide)

theorem sq_eq (x : W) : gf192SqExec x = F.mul x x := gf192SqExec_eq_mul_self x

theorem ne_zero_of_mul_eq_one {a b : W} (h : F.mul a b = F.one) : a ≠ F.zero := by
  intro z
  rw [z, F.zero_mul] at h
  exact one_ne_zero h.symm

theorem eq_zero_of_mul_eq_zero {a b : W} (h : F.mul a b = F.zero) (nz : b ≠ F.zero) :
    a = F.zero :=
  gf192_cancel a F.zero b nz (h.trans (F.zero_mul b).symm)

/-- The product of the first `n` iterated squares, `x^(2^n - 1)`. -/
@[expose] def sqChain : Nat → W → W
  | 0, _ => F.one
  | n+1, x => F.mul x (sqChain n (gf192SqExec x))

theorem sqChain_succ (n : Nat) (x : W) :
    sqChain (n+1) x = F.mul x (sqChain n (gf192SqExec x)) := rfl

theorem sqChain_mul (n : Nat) (x : W) :
    F.mul (sqChain n x) x = Frobenius.iterate gf192SqExec n x := by
  induction n generalizing x with
  | zero => exact F.one_mul x
  | succ n ih =>
    show F.mul (F.mul x (sqChain n (gf192SqExec x))) x =
      Frobenius.iterate gf192SqExec n (gf192SqExec x)
    rw [← ih (gf192SqExec x), F.mul_comm x (sqChain n (gf192SqExec x)), F.mul_assoc, ← sq_eq]

/-- Inverse by the Frobenius period: `x^(2^192 - 2)`. -/
@[expose] def invW (x : W) : W := sqChain 191 (gf192SqExec x)

theorem mul_invW {x : W} (nz : x ≠ F.zero) : F.mul x (invW x) = F.one := by
  have p : Frobenius.iterate gf192SqExec 192 x = x := Frobenius.period x
  have h := (sqChain_mul 192 x).trans p
  have one : sqChain (191+1) x = F.one := gf192_cancel _ _ x nz (h.trans (F.one_mul x).symm)
  rw [sqChain_succ] at one
  exact one

/-! ## Bits -/

@[expose] def bit : Bool → W
  | true => F.one
  | false => F.zero

/-- Read a wire value back as a Boolean. -/
@[expose] def rd (x : W) : Bool := decide (x = F.one)

theorem rd_bit (b : Bool) : rd (bit b) = b := by
  cases b
  · exact decide_eq_false (fun h => one_ne_zero h.symm)
  · exact decide_eq_true rfl

theorem bit_inj {a b : Bool} (h : bit a = bit b) : a = b := by
  rw [← rd_bit a, ← rd_bit b, h]

theorem bit_mul (a b : Bool) : F.mul (bit a) (bit b) = bit (a && b) := by
  cases a
  · exact F.zero_mul _
  · exact F.one_mul _

theorem bit_add (a b : Bool) : F.add (bit a) (bit b) = bit (a ^^ b) := by
  cases a <;> cases b
  · exact F.zero_add _
  · exact F.zero_add _
  · exact F.add_zero _
  · exact add_self _

theorem bit_not (a : Bool) : F.add F.one (bit a) = bit (!a) := by
  cases a
  · exact F.add_zero _
  · exact add_self _

theorem bit_of_sq {x : W} (h : F.mul x x = x) : ∃ b, x = bit b := by
  rcases Frobenius.fixed x ((sq_eq x).trans h) with z | o
  · exact ⟨false, z⟩
  · exact ⟨true, o⟩

theorem mul_bit_true (c : W) : F.mul c (bit true) = c := F.mul_one c
theorem mul_bit_false (c : W) : F.mul c (bit false) = F.zero := F.mul_zero c

/-! ## Bit positions of a field element -/

/-- One bit of one limb. Positions 0 to 191 are distinct field elements. -/
@[expose] def basis (j : Nat) : W :=
  if j < 64 then ⟨UInt64.ofNat (2^j), 0, 0⟩
  else if j < 128 then ⟨0, UInt64.ofNat (2^(j-64)), 0⟩
  else ⟨0, 0, UInt64.ofNat (2^(j-128))⟩

@[expose] def tb (x : W) (j : Nat) : Bool :=
  if j < 64 then x.w0.toNat.testBit j
  else if j < 128 then x.w1.toNat.testBit (j-64)
  else x.w2.toNat.testBit (j-128)

theorem tb_zero (j : Nat) : tb F.zero j = false := by
  show tb gf192Zero j = false
  simp [tb, gf192Zero]

theorem tb_add (a b : W) (j : Nat) : tb (F.add a b) j = (tb a j ^^ tb b j) := by
  show tb (gf192AddExec a b) j = _
  by_cases h1 : j < 64
  · simp [tb, gf192AddExec, h1]
  · by_cases h2 : j < 128 <;> simp [tb, gf192AddExec, h1, h2]

private theorem pow_toNat (a : Nat) (ha : a < 64) : (UInt64.ofNat (2^a)).toNat = 2^a :=
  UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_eq (Nat.pow_lt_pow_right (by decide) ha) rfl)

private theorem zero_tb (m : Nat) : (0 : UInt64).toNat.testBit m = false := by simp

theorem tb_basis {j k : Nat} (hj : j < 192) (hk : k < 192) :
    tb (basis j) k = decide (j = k) := by
  by_cases j1 : j < 64
  · by_cases k1 : k < 64
    · simp only [tb, basis, j1, k1, ↓reduceIte, pow_toNat j j1, Nat.testBit_two_pow]
    · have ne : j ≠ k := by omega
      by_cases k2 : k < 128
      · simp only [tb, basis, j1, k1, k2, ↓reduceIte, zero_tb]
        exact (decide_eq_false ne).symm
      · simp only [tb, basis, j1, k1, k2, ↓reduceIte, zero_tb]
        exact (decide_eq_false ne).symm
  · by_cases j2 : j < 128
    · by_cases k1 : k < 64
      · have ne : j ≠ k := by omega
        simp only [tb, basis, j1, j2, k1, ↓reduceIte, zero_tb]
        exact (decide_eq_false ne).symm
      · by_cases k2 : k < 128
        · have e : (j - 64 = k - 64) ↔ (j = k) := by omega
          simp only [tb, basis, j1, j2, k1, k2, ↓reduceIte, pow_toNat (j-64) (by omega),
            Nat.testBit_two_pow]
          exact decide_eq_decide.mpr e
        · have ne : j ≠ k := by omega
          simp only [tb, basis, j1, j2, k1, k2, ↓reduceIte, zero_tb]
          exact (decide_eq_false ne).symm
    · by_cases k1 : k < 64
      · have ne : j ≠ k := by omega
        simp only [tb, basis, j1, j2, k1, ↓reduceIte, zero_tb]
        exact (decide_eq_false ne).symm
      · by_cases k2 : k < 128
        · have ne : j ≠ k := by omega
          simp only [tb, basis, j1, j2, k1, k2, ↓reduceIte, zero_tb]
          exact (decide_eq_false ne).symm
        · have e : (j - 128 = k - 128) ↔ (j = k) := by omega
          simp only [tb, basis, j1, j2, k1, k2, ↓reduceIte, pow_toNat (j-128) (by omega),
            Nat.testBit_two_pow]
          exact decide_eq_decide.mpr e

/-- The word whose bit `off + k` is `f k`, for `k < n`. -/
@[expose] def pack (f : Nat → Bool) (off : Nat) : Nat → W
  | 0 => F.zero
  | n+1 => F.add (pack f off n) (F.mul (basis (off+n)) (bit (f n)))

theorem tb_pack (f : Nat → Bool) (off n : Nat) (fit : off + n ≤ 192) (j : Nat) (hj : j < 192) :
    tb (pack f off n) j = (decide (off ≤ j ∧ j < off + n) && f (j - off)) := by
  induction n with
  | zero =>
    have no : ¬ (off ≤ j ∧ j < off + 0) := by omega
    rw [pack, tb_zero, decide_eq_false no]
    rfl
  | succ n ih =>
    rw [pack, tb_add, ih (by omega)]
    by_cases e : j = off + n
    · have a : ¬ (off ≤ j ∧ j < off + n) := by omega
      have b : off ≤ j ∧ j < off + (n+1) := by omega
      have c : j - off = n := by omega
      rw [decide_eq_false a, decide_eq_true b, c]
      cases f n
      · rw [mul_bit_false, tb_zero]; rfl
      · rw [mul_bit_true, e, tb_basis (by omega) (by omega), decide_eq_true rfl]; rfl
    · have a : (off ≤ j ∧ j < off + (n+1)) ↔ (off ≤ j ∧ j < off + n) := by omega
      rw [decide_eq_decide.mpr a]
      cases f n
      · rw [mul_bit_false, tb_zero, Bool.xor_false]
      · rw [mul_bit_true, tb_basis (by omega) hj, decide_eq_false (p := off + n = j) (fun h => e h.symm),
          Bool.xor_false]

theorem pack_congr {f g : Nat → Bool} {off n : Nat} (h : ∀ k < n, f k = g k) :
    pack f off n = pack g off n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pack, pack, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

theorem pack_inj {f g : Nat → Bool} {off n : Nat} (fit : off + n ≤ 192)
    (h : pack f off n = pack g off n) : ∀ k < n, f k = g k := by
  intro k hk
  have e : tb (pack f off n) (off + k) = tb (pack g off n) (off + k) := by rw [h]
  have a : off ≤ off + k ∧ off + k < off + n := by omega
  have c : off + k - off = k := by omega
  rw [tb_pack f off n fit (off+k) (by omega), tb_pack g off n fit (off+k) (by omega),
    decide_eq_true a, c, Bool.true_and, Bool.true_and] at e
  exact e

theorem pack_false (off n : Nat) : pack (fun _ => false) off n = F.zero := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pack, ih, mul_bit_false, F.add_zero]

theorem pack_eq_zero {f : Nat → Bool} {off n : Nat} (fit : off + n ≤ 192)
    (h : pack f off n = F.zero) : ∀ k < n, f k = false :=
  pack_inj (g := fun _ => false) fit (h.trans (pack_false off n).symm)

/-! ## Naturals as bit vectors -/

@[expose] def natOf (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => natOf f n + (if f n then 2^n else 0)

theorem natOf_lt (f : Nat → Bool) (n : Nat) : natOf f n < 2^n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih =>
    rw [natOf, Nat.pow_succ]
    split <;> omega

theorem natOf_congr {f g : Nat → Bool} {n : Nat} (h : ∀ k < n, f k = g k) :
    natOf f n = natOf g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [natOf, natOf, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

theorem natOf_inj {f g : Nat → Bool} {n : Nat} (h : natOf f n = natOf g n) :
    ∀ k < n, f k = g k := by
  induction n with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    have lf := natOf_lt f n
    have lg := natOf_lt g n
    rw [natOf, natOf] at h
    have both : natOf f n = natOf g n ∧ f n = g n := by
      cases hf : f n <;> cases hg : g n <;> rw [hf, hg] at h <;> simp at h
      · exact ⟨h, rfl⟩
      · omega
      · omega
      · exact ⟨h, rfl⟩
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with lt | eq
    · exact ih both.1 k lt
    · rw [eq]; exact both.2

theorem natOf_testBit (i n : Nat) : natOf (fun k => i.testBit k) n = i % 2^n := by
  induction n with
  | zero => rw [natOf, Nat.pow_zero, Nat.mod_one]
  | succ n ih =>
    rw [natOf, ih, Nat.pow_succ, Nat.mod_mul, ← Nat.toNat_testBit]
    cases i.testBit n <;> simp

theorem natOf_testBit_of_lt {i n : Nat} (h : i < 2^n) : natOf (fun k => i.testBit k) n = i := by
  rw [natOf_testBit, Nat.mod_eq_of_lt h]

/-- Constant for a table position or an index. -/
@[expose] def embNat (j : Nat) : W := ⟨UInt64.ofNat j, 0, 0⟩

/-- The natural number carried by an index wire. -/
@[expose] def idxOf (x : W) : Nat := x.w0.toNat

theorem idxOf_embNat {j : Nat} (h : j < UInt64.size) : idxOf (embNat j) = j :=
  UInt64.toNat_ofNat_of_lt' h

theorem embNat_inj {a b : Nat} (ha : a < UInt64.size) (hb : b < UInt64.size)
    (h : embNat a = embNat b) : a = b := by
  rw [← idxOf_embNat ha, ← idxOf_embNat hb, h]

theorem natOf_get (f : Nat → Bool) {n k : Nat} (hk : k < n) : (natOf f n).testBit k = f k :=
  natOf_inj (f := fun k => (natOf f n).testBit k) (natOf_testBit_of_lt (natOf_lt f n)) k hk

/-- Field elements with the same bits are equal. -/
theorem ext_tb {a b : W} (h : ∀ j < 192, tb a j = tb b j) : a = b := by
  have limb (x y : UInt64) (e : ∀ j < 64, x.toNat.testBit j = y.toNat.testBit j) : x = y := by
    apply UInt64.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < 64
    · exact e j hj
    · have big : (2:Nat)^64 ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toNat_lt big),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le y.toNat_lt big)]
  obtain ⟨a0, a1, a2⟩ := a
  obtain ⟨b0, b1, b2⟩ := b
  have e0 : a0 = b0 := limb _ _ (fun j hj => by
    have e := h j (by omega)
    simpa only [tb, hj, ↓reduceIte] using e)
  have e1 : a1 = b1 := limb _ _ (fun j hj => by
    have e := h (64 + j) (by omega)
    have n1 : ¬ 64 + j < 64 := by omega
    have n2 : 64 + j < 128 := by omega
    simpa only [tb, n1, n2, ↓reduceIte, Nat.add_sub_cancel_left] using e)
  have e2 : a2 = b2 := limb _ _ (fun j hj => by
    have e := h (128 + j) (by omega)
    have n1 : ¬ 128 + j < 64 := by omega
    have n2 : ¬ 128 + j < 128 := by omega
    simpa only [tb, n1, n2, ↓reduceIte, Nat.add_sub_cancel_left] using e)
  rw [e0, e1, e2]

/-- An index in the second limb, so that a pair of indices is one word. -/
@[expose] def embHi (j : Nat) : W := ⟨0, UInt64.ofNat j, 0⟩

/-- A pair of indices as one field element. -/
@[expose] def pairW (l r : Nat) : W := F.add (embNat l) (embHi r)

theorem pairW_inj {a b c d : Nat} (ha : a < UInt64.size) (hb : b < UInt64.size)
    (hc : c < UInt64.size) (hd : d < UInt64.size) (h : pairW a b = pairW c d) : a = c ∧ b = d := by
  have e : (⟨UInt64.ofNat a ^^^ 0, 0 ^^^ UInt64.ofNat b, 0 ^^^ 0⟩ : W) =
      ⟨UInt64.ofNat c ^^^ 0, 0 ^^^ UInt64.ofNat d, 0 ^^^ 0⟩ := h
  injection e with e0 e1 _
  rw [UInt64.xor_zero, UInt64.xor_zero] at e0
  rw [UInt64.zero_xor, UInt64.zero_xor] at e1
  exact ⟨embNat_inj ha hc (congrArg (fun x => (⟨x, 0, 0⟩ : W)) e0),
    embNat_inj hb hd (congrArg (fun x => (⟨x, 0, 0⟩ : W)) e1)⟩

theorem pack_lo (f : Nat → Bool) (n : Nat) (cap : n ≤ 64) : pack f 0 n = embNat (natOf f n) := by
  have small : natOf f n < UInt64.size :=
    Nat.lt_of_lt_of_le (natOf_lt f n) (Nat.pow_le_pow_right (by decide) cap)
  apply ext_tb
  intro j hj
  rw [tb_pack f 0 n (by omega) j hj]
  by_cases h1 : j < 64
  · simp only [tb, embNat, h1, ↓reduceIte, UInt64.toNat_ofNat_of_lt' small, Nat.zero_le, true_and,
      Nat.zero_add, Nat.sub_zero]
    by_cases hn : j < n
    · rw [natOf_get f hn, decide_eq_true hn, Bool.true_and]
    · rw [decide_eq_false hn, Bool.false_and, Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le (natOf_lt f n) (Nat.pow_le_pow_right (by decide) (by omega)))]
  · have hn : ¬ (0 ≤ j ∧ j < 0 + n) := by omega
    rw [decide_eq_false hn, Bool.false_and]
    by_cases h2 : j < 128 <;> simp [tb, embNat, h1, h2]

theorem pack_hi (f : Nat → Bool) (n : Nat) (cap : n ≤ 64) : pack f 64 n = embHi (natOf f n) := by
  have small : natOf f n < UInt64.size :=
    Nat.lt_of_lt_of_le (natOf_lt f n) (Nat.pow_le_pow_right (by decide) cap)
  apply ext_tb
  intro j hj
  rw [tb_pack f 64 n (by omega) j hj]
  by_cases h1 : j < 64
  · have hn : ¬ (64 ≤ j ∧ j < 64 + n) := by omega
    rw [decide_eq_false hn, Bool.false_and]
    simp [tb, embHi, h1]
  · by_cases h2 : j < 128
    · simp only [tb, embHi, h1, h2, ↓reduceIte, UInt64.toNat_ofNat_of_lt' small]
      by_cases hn : j - 64 < n
      · have r : 64 ≤ j ∧ j < 64 + n := by omega
        rw [natOf_get f hn, decide_eq_true r, Bool.true_and]
      · have r : ¬ (64 ≤ j ∧ j < 64 + n) := by omega
        rw [decide_eq_false r, Bool.false_and, Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le (natOf_lt f n) (Nat.pow_le_pow_right (by decide) (by omega)))]
    · have hn : ¬ (64 ≤ j ∧ j < 64 + n) := by omega
      rw [decide_eq_false hn, Bool.false_and]
      simp [tb, embHi, h1, h2]

/-- Strict comparison of two little-endian bit vectors, scanned upward. -/
@[expose] def ltB (a b : Nat → Bool) : Nat → Bool
  | 0 => false
  | k+1 => if a k != b k then b k else ltB a b k

theorem ltB_iff (a b : Nat → Bool) (n : Nat) : ltB a b n = true ↔ natOf a n < natOf b n := by
  induction n with
  | zero => simp [ltB, natOf]
  | succ n ih =>
    have la := natOf_lt a n
    have lb := natOf_lt b n
    rw [ltB, natOf, natOf]
    cases hA : a n <;> cases hB : b n <;> simp [ih] <;> omega

/-! ## Wires, affine forms and rows -/

@[expose] def wv (w : Array W) (i : Nat) : W := w[i]?.getD F.zero

@[expose] def sumT (w : Array W) (ts : List (Nat × W)) : W :=
  ts.foldr (fun t z => F.add (F.mul t.2 (wv w t.1)) z) F.zero

theorem sumT_cons (w : Array W) (t : Nat × W) (ts : List (Nat × W)) :
    sumT w (t :: ts) = F.add (F.mul t.2 (wv w t.1)) (sumT w ts) := rfl

theorem sumT_append (w : Array W) (xs ys : List (Nat × W)) :
    sumT w (xs ++ ys) = F.add (sumT w xs) (sumT w ys) := by
  induction xs with
  | nil => exact (F.zero_add _).symm
  | cons t xs ih =>
    show F.add (F.mul t.2 (wv w t.1)) (sumT w (xs ++ ys)) =
      F.add (F.add (F.mul t.2 (wv w t.1)) (sumT w xs)) (sumT w ys)
    rw [ih, F.add_assoc]

@[expose] def sumR : Nat → (Nat → W) → W
  | 0, _ => F.zero
  | n+1, f => F.add (sumR n f) (f n)

theorem sumR_congr {f g : Nat → W} {n : Nat} (h : ∀ k < n, f k = g k) : sumR n f = sumR n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumR, sumR, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

theorem sumR_zero {f : Nat → W} {n : Nat} (h : ∀ k < n, f k = F.zero) : sumR n f = F.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumR, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n), F.add_zero]

theorem sumR_single {f : Nat → W} {n j : Nat} (hj : j < n)
    (h : ∀ k < n, k ≠ j → f k = F.zero) : sumR n f = f j := by
  induction n with
  | zero => exact absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
    rw [sumR]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt | eq
    · rw [ih lt (fun k hk => h k (Nat.lt_succ_of_lt hk)),
        h n (Nat.lt_succ_self n) (Nat.ne_of_gt lt), F.add_zero]
    · rw [sumR_zero (fun k hk => h k (Nat.lt_succ_of_lt hk) (by omega)), F.zero_add, eq]

theorem sumR_pack (b : Nat → Bool) (off n : Nat) :
    sumR n (fun k => F.mul (basis (off+k)) (bit (b k))) = pack b off n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show F.add (sumR n (fun k => F.mul (basis (off+k)) (bit (b k)))) _ = F.add (pack b off n) _
    rw [ih]

theorem sumT_range (w : Array W) (n : Nat) (g : Nat → Nat × W) :
    sumT w ((List.range n).map g) = sumR n (fun k => F.mul (g k).2 (wv w (g k).1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, sumT_append, ih]
    exact congrArg (F.add _) (F.add_zero _)

/-- An affine form in the private wires. -/
structure Aff where
  c : W
  ts : List (Nat × W) := []

namespace Aff

@[expose] def val (a : Aff) (w : Array W) : W := F.add (sumT w a.ts) a.c
@[expose] def sa (a : Aff) : SparseAffine W := { offset := a.c, wires := a.ts }
@[expose] def const (c : W) : Aff := ⟨c, []⟩
@[expose] def wire (i : Nat) : Aff := ⟨F.zero, [(i, F.one)]⟩
@[expose] def add (a b : Aff) : Aff := ⟨F.add a.c b.c, a.ts ++ b.ts⟩
/-- A block of `n` weighted wires. -/
@[expose] def block (n : Nat) (g : Nat → Nat × W) : Aff := ⟨F.zero, (List.range n).map g⟩

theorem eval_sa (a : Aff) (p w : Array W) : a.sa.eval F p w = a.val w := by
  obtain ⟨c, ts⟩ := a
  simp only [Aff.sa, Aff.val, SparseAffine.eval, List.foldr_nil]
  induction ts with
  | nil => exact (F.zero_add _).symm
  | cons t ts ih =>
    rw [List.foldr_cons, ih, sumT_cons, F.add_assoc]
    rfl

theorem val_const (c : W) (w : Array W) : (const c).val w = c := F.zero_add c

theorem val_wire (i : Nat) (w : Array W) : (wire i).val w = wv w i := by
  show F.add (F.add (F.mul F.one (wv w i)) F.zero) F.zero = wv w i
  rw [F.add_zero, F.add_zero, F.one_mul]

theorem val_add (a b : Aff) (w : Array W) : (add a b).val w = F.add (a.val w) (b.val w) := by
  show F.add (sumT w (a.ts ++ b.ts)) (F.add a.c b.c) = _
  rw [sumT_append]
  exact add4 _ _ _ _

theorem val_block (n : Nat) (g : Nat → Nat × W) (w : Array W) :
    (block n g).val w = sumR n (fun k => F.mul (g k).2 (wv w (g k).1)) := by
  show F.add (sumT w ((List.range n).map g)) F.zero = _
  rw [F.add_zero, sumT_range]

/-- A block with one coefficient per position. -/
theorem val_coef (n : Nat) (ix : Nat → Nat) (c : Nat → W) (w : Array W) :
    (block n (fun k => (ix k, c k))).val w = sumR n (fun k => F.mul (c k) (wv w (ix k))) :=
  val_block n _ w

/-- A plain sum of wires. -/
theorem val_ones (n : Nat) (ix : Nat → Nat) (w : Array W) :
    (block n (fun k => (ix k, F.one))).val w = sumR n (fun k => wv w (ix k)) :=
  (val_coef n ix (fun _ => F.one) w).trans (sumR_congr (fun k _ => F.one_mul (wv w (ix k))))

end Aff

/-- One satisfied rank-one row. -/
@[expose] def Holds (p w : Array W) (g : GateRow W) : Prop :=
  F.mul (g.left.eval F p w) (g.right.eval F p w) = g.out.eval F p w

theorem evalClear_iff (rows : List (GateRow W)) (n : Nat) (p w : Array W) :
    (ProvableCircuit.mk rows n).evalClear F p w = true ↔ ∀ g ∈ rows, Holds p w g :=
  ProvableCircuit.evalClear_iff_rows F _ p w

/-- `a * b = c` over private wires. -/
@[expose] def mk3 (a b c : Aff) : GateRow W := ⟨a.sa, b.sa, c.sa⟩

theorem holds_mk3 (a b c : Aff) (p w : Array W) :
    Holds p w (mk3 a b c) ↔ F.mul (a.val w) (b.val w) = c.val w := by
  show F.mul (a.sa.eval F p w) (b.sa.eval F p w) = c.sa.eval F p w ↔ _
  rw [Aff.eval_sa, Aff.eval_sa, Aff.eval_sa]

/-- `a * input i = c`. Public inputs enter rows only through this form. -/
@[expose] def mkIn (a : Aff) (i : Nat) (c : Aff) : GateRow W :=
  ⟨a.sa, { offset := F.zero, inputs := [(i, F.one)] }, c.sa⟩

theorem holds_mkIn (a : Aff) (i : Nat) (c : Aff) (p w : Array W) :
    Holds p w (mkIn a i c) ↔ F.mul (a.val w) (wv p i) = c.val w := by
  show F.mul (a.sa.eval F p w) (F.add (F.mul F.one (wv p i)) F.zero) = c.sa.eval F p w ↔ _
  rw [Aff.eval_sa, Aff.eval_sa, F.add_zero, F.one_mul]

/-- `a = 0`. -/
@[expose] def zeroRow (a : Aff) : GateRow W := mk3 a (.const F.one) (.const F.zero)

theorem holds_zeroRow (a : Aff) (p w : Array W) : Holds p w (zeroRow a) ↔ a.val w = F.zero := by
  rw [zeroRow, holds_mk3, Aff.val_const, Aff.val_const, F.mul_one]

theorem forall_fam (n : Nat) (f : Nat → GateRow W) (p w : Array W) :
    (∀ g ∈ (List.range n).map f, Holds p w g) ↔ ∀ k < n, Holds p w (f k) := by
  constructor
  · intro h k hk
    exact h _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
  · intro h g hg
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
    exact h k (List.mem_range.mp hk)

theorem forall_famL (n : Nat) (f : Nat → List (GateRow W)) (p w : Array W) :
    (∀ g ∈ (List.range n).flatMap f, Holds p w g) ↔ ∀ k < n, ∀ g ∈ f k, Holds p w g := by
  constructor
  · intro h k hk g hg
    exact h g (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, hg⟩)
  · intro h g hg
    obtain ⟨k, hk, mem⟩ := List.mem_flatMap.mp hg
    exact h k (List.mem_range.mp hk) g mem

/-! ## Boolean wires -/

@[expose] def boolRow (i : Nat) : GateRow W := mk3 (.wire i) (.wire i) (.wire i)

theorem holds_boolRow (i : Nat) (p w : Array W) :
    Holds p w (boolRow i) ↔ wv w i = bit (rd (wv w i)) := by
  rw [boolRow, holds_mk3, Aff.val_wire]
  constructor
  · intro h
    obtain ⟨b, hb⟩ := bit_of_sq h
    rw [hb, rd_bit]
  · intro h
    rw [h, bit_mul, Bool.and_self]

/-- A weighted block of Boolean wires is the packed word of their values. -/
theorem val_bits (w : Array W) (ix : Nat → Nat) (off n : Nat)
    (bits : ∀ k < n, wv w (ix k) = bit (rd (wv w (ix k)))) :
    (Aff.block n (fun k => (ix k, basis (off+k)))).val w =
      pack (fun k => rd (wv w (ix k))) off n := by
  rw [Aff.val_coef, ← sumR_pack]
  exact sumR_congr (fun k hk => congrArg (F.mul (basis (off+k))) (bits k hk))

/-! ## One-hot selector with an index wire

Selector wires `ix k` for `k < n`, index wire `x`. In characteristic two
the sum of Boolean wires only fixes their parity. Each selected position
also pins the index wire to its own constant, so two selected positions
are contradictory. -/

@[expose] def onehotRows (ix : Nat → Nat) (n x : Nat) : List (GateRow W) :=
  (List.range n).map (fun k => boolRow (ix k)) ++
  (List.range n).map (fun k =>
    mk3 (.wire (ix k)) (.add (.wire x) (.const (embNat k))) (.const F.zero)) ++
  [zeroRow (.add (.block n (fun k => (ix k, F.one))) (.const F.one))]

/-- Position `j` is selected and the index wire carries `j`. -/
@[expose] def OneHot (w : Array W) (ix : Nat → Nat) (n x j : Nat) : Prop :=
  j < n ∧ wv w x = embNat j ∧ ∀ k < n, wv w (ix k) = bit (decide (k = j))

theorem onehot_sound {ix : Nat → Nat} {n x : Nat} {p w : Array W} (cap : n ≤ UInt64.size)
    (h : ∀ g ∈ onehotRows ix n x, Holds p w g) : ∃ j, OneHot w ix n x j := by
  rw [onehotRows, List.forall_mem_append, List.forall_mem_append, forall_fam, forall_fam] at h
  obtain ⟨⟨bits, index⟩, total⟩ := h
  have sum := (holds_zeroRow _ p w).mp (total _ (List.mem_singleton.mpr rfl))
  rw [Aff.val_add, Aff.val_const, Aff.val_ones] at sum
  have one : sumR n (fun k => wv w (ix k)) = F.one := add_eq_zero sum
  have ex : ∃ j, j < n ∧ wv w (ix j) = F.one := by
    apply Classical.byContradiction
    intro no
    have allz : ∀ k < n, wv w (ix k) = F.zero := by
      intro k hk
      have hb := (holds_boolRow (ix k) p w).mp (bits k hk)
      cases e : rd (wv w (ix k)) with
      | false => rw [hb, e]; rfl
      | true => rw [e] at hb; exact absurd ⟨k, hk, hb⟩ no
    exact one_ne_zero (one.symm.trans (sumR_zero allz))
  obtain ⟨j, hj, sel⟩ := ex
  have at_ (k : Nat) (hk : k < n) (on : wv w (ix k) = F.one) : wv w x = embNat k := by
    have r := (holds_mk3 _ _ _ p w).mp (index k hk)
    rw [Aff.val_wire, Aff.val_add, Aff.val_wire, Aff.val_const, Aff.val_const, on, F.one_mul] at r
    exact add_eq_zero r
  refine ⟨j, hj, at_ j hj sel, ?_⟩
  intro k hk
  have hb := (holds_boolRow (ix k) p w).mp (bits k hk)
  cases e : rd (wv w (ix k)) with
  | false =>
    have ne : k ≠ j := by
      intro same
      have on : rd (wv w (ix j)) = true := by rw [sel]; exact rd_bit true
      rw [same] at e
      rw [e] at on
      cases on
    rw [hb, e, decide_eq_false ne]
  | true =>
    rw [e] at hb
    have same : k = j := embNat_inj (Nat.lt_of_lt_of_le hk cap) (Nat.lt_of_lt_of_le hj cap)
      ((at_ k hk hb).symm.trans (at_ j hj sel))
    rw [hb, decide_eq_true same]

/-- The plain sum of a one-hot block is one. -/
theorem onehot_sum {ix : Nat → Nat} {n x j : Nat} {w : Array W} (h : OneHot w ix n x j)
    (c : Nat → W) : sumR n (fun k => F.mul (c k) (wv w (ix k))) = c j := by
  have other : ∀ k < n, k ≠ j → (fun k => F.mul (c k) (wv w (ix k))) k = F.zero := by
    intro k hk ne
    show F.mul (c k) (wv w (ix k)) = F.zero
    rw [h.2.2 k hk, decide_eq_false ne]
    exact F.mul_zero _
  rw [sumR_single h.1 other]
  show F.mul (c j) (wv w (ix j)) = c j
  rw [h.2.2 j h.1, decide_eq_true rfl]
  exact F.mul_one _

theorem onehot_complete {ix : Nat → Nat} {n x j : Nat} {p w : Array W}
    (h : OneHot w ix n x j) : ∀ g ∈ onehotRows ix n x, Holds p w g := by
  have total := onehot_sum h (fun _ => F.one)
  obtain ⟨hj, hx, sel⟩ := h
  rw [onehotRows, List.forall_mem_append, List.forall_mem_append, forall_fam, forall_fam]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro k hk
    rw [holds_boolRow, sel k hk, rd_bit]
  · intro k hk
    rw [holds_mk3, Aff.val_wire, Aff.val_add, Aff.val_wire, Aff.val_const, Aff.val_const,
      sel k hk, hx]
    by_cases e : k = j
    · rw [e, add_self]; exact F.mul_zero _
    · rw [decide_eq_false e]; exact F.zero_mul _
  · intro g hg
    rw [List.mem_singleton.mp hg, holds_zeroRow, Aff.val_add, Aff.val_const, Aff.val_coef, total]
    exact add_self _

/-- Lookup of a constant table through the selector. -/
theorem onehot_lookup {ix : Nat → Nat} {n x j : Nat} {w : Array W}
    (h : OneHot w ix n x j) (c : Nat → W) :
    (Aff.block n (fun k => (ix k, c k))).val w = c j := by
  rw [Aff.val_coef, onehot_sum h c]

/-- Lookup of a table of wire-level values: one product wire per entry. -/
theorem product_lookup {ix tx : Nat → Nat} {n x j : Nat} {w : Array W}
    (h : OneHot w ix n x j) (v : Nat → W)
    (prod : ∀ k < n, wv w (tx k) = F.mul (wv w (ix k)) (v k)) :
    (Aff.block n (fun k => (tx k, F.one))).val w = v j := by
  have other : ∀ k < n, k ≠ j → (fun k => wv w (tx k)) k = F.zero := by
    intro k hk ne
    show wv w (tx k) = F.zero
    rw [prod k hk, h.2.2 k hk, decide_eq_false ne]
    exact F.zero_mul _
  rw [Aff.val_ones, sumR_single h.1 other]
  show wv w (tx j) = v j
  rw [prod j h.1, h.2.2 j h.1, decide_eq_true rfl]
  exact F.one_mul _

/-- One product row and one product wire per table entry. -/
@[expose] def prodRows (ix tx : Nat → Nat) (n : Nat) (v : Nat → Aff) : List (GateRow W) :=
  (List.range n).map (fun k => mk3 (.wire (ix k)) (v k) (.wire (tx k)))

theorem prodRows_iff {ix tx : Nat → Nat} {n : Nat} {v : Nat → Aff} {p w : Array W} :
    (∀ g ∈ prodRows ix tx n v, Holds p w g) ↔
      ∀ k < n, wv w (tx k) = F.mul (wv w (ix k)) ((v k).val w) := by
  rw [prodRows, forall_fam]
  constructor <;> intro h k hk
  · have r := (holds_mk3 _ _ _ p w).mp (h k hk)
    rw [Aff.val_wire, Aff.val_wire] at r
    exact r.symm
  · rw [holds_mk3, Aff.val_wire, Aff.val_wire]
    exact (h k hk).symm

/-- A table whose first `C` entries are constants of the circuit and whose
other `m` entries are private. Only the private ones need product wires. -/
@[expose] def mixedA (ix tx : Nat → Nat) (c : Nat → W) (C m : Nat) : Aff :=
  .add (.block C (fun k => (ix k, c k))) (.block m (fun k => (tx k, F.one)))

theorem mixed_lookup {ix tx : Nat → Nat} {C m x j : Nat} {c v : Nat → W} {w : Array W}
    (h : OneHot w ix (C + m) x j)
    (prod : ∀ k < m, wv w (tx k) = F.mul (wv w (ix (C + k))) (v k)) :
    (mixedA ix tx c C m).val w = if j < C then c j else v (j - C) := by
  have off (k : Nat) (hk : k < C + m) (ne : k ≠ j) : wv w (ix k) = F.zero := by
    rw [h.2.2 k hk, decide_eq_false ne]
    rfl
  have on : wv w (ix j) = F.one := by
    rw [h.2.2 j h.1, decide_eq_true rfl]
    rfl
  rw [mixedA, Aff.val_add, Aff.val_coef, Aff.val_ones]
  by_cases lt : j < C
  · rw [ite_eq_left lt, sumR_zero (f := fun k => wv w (tx k)) (fun k hk => by
        rw [prod k hk, off (C + k) (by omega) (by omega)]
        exact F.zero_mul _),
      sumR_single lt (fun k hk ne => by
        show F.mul (c k) (wv w (ix k)) = F.zero
        rw [off k (by omega) ne]
        exact F.mul_zero _), F.add_zero, on]
    exact F.mul_one _
  · have hj := h.1
    have back : C + (j - C) = j := by omega
    rw [ite_eq_right lt, sumR_zero (f := fun k => F.mul (c k) (wv w (ix k))) (fun k hk => by
        show F.mul (c k) (wv w (ix k)) = F.zero
        rw [off k (by omega) (by omega)]
        exact F.mul_zero _), F.zero_add,
      sumR_single (f := fun k => wv w (tx k)) (j := j - C) (by omega) (fun k hk ne => by
        show wv w (tx k) = F.zero
        rw [prod k hk, off (C + k) (by omega) (by omega)]
        exact F.zero_mul _)]
    show wv w (tx (j - C)) = v (j - C)
    rw [prod (j - C) (by omega), back, on]
    exact F.one_mul _

/-! ## Strict comparison of bit vectors -/

/-- Carry wire before position `k`. -/
@[expose] def ltPrev (lx : Nat → Nat) : Nat → Aff
  | 0 => .const F.zero
  | k+1 => .wire (lx k)

/-- `n` rows and `n` carry wires `lx k`. The last carry is the result. -/
@[expose] def ltRows (a b : Nat → Aff) (lx : Nat → Nat) (n : Nat) : List (GateRow W) :=
  (List.range n).map fun k =>
    mk3 (.add (a k) (b k)) (.add (b k) (ltPrev lx k)) (.add (.wire (lx k)) (ltPrev lx k))

private theorem lt_bool (a b l : Bool) :
    (((a ^^ b) && (b ^^ l)) ^^ l) = (if a != b then b else l) := by
  cases a <;> cases b <;> cases l <;> rfl

theorem lt_step {a b l : Bool} {x : W} :
    F.mul (F.add (bit a) (bit b)) (F.add (bit b) (bit l)) = F.add x (bit l) ↔
      x = bit (if a != b then b else l) := by
  rw [bit_add, bit_add, bit_mul, eq_comm, add_right_iff, bit_add, lt_bool]

theorem ltRows_iff {a b : Nat → Aff} {lx : Nat → Nat} {n : Nat} {p w : Array W}
    (A B : Nat → Bool) (ha : ∀ k < n, (a k).val w = bit (A k))
    (hb : ∀ k < n, (b k).val w = bit (B k)) :
    (∀ g ∈ ltRows a b lx n, Holds p w g) ↔ ∀ k < n, wv w (lx k) = bit (ltB A B (k+1)) := by
  rw [ltRows, forall_fam]
  have prev (k : Nat) (h : ∀ i < k, wv w (lx i) = bit (ltB A B (i+1))) :
      (ltPrev lx k).val w = bit (ltB A B k) := by
    cases k with
    | zero => exact Aff.val_const _ _
    | succ k => rw [ltPrev, Aff.val_wire]; exact h k (Nat.lt_succ_self k)
  have step (k : Nat) (hk : k < n) (h : ∀ i < k, wv w (lx i) = bit (ltB A B (i+1))) :
      Holds p w (mk3 (.add (a k) (b k)) (.add (b k) (ltPrev lx k))
        (.add (.wire (lx k)) (ltPrev lx k))) ↔ wv w (lx k) = bit (ltB A B (k+1)) := by
    rw [holds_mk3, Aff.val_add, Aff.val_add, Aff.val_add, Aff.val_wire, ha k hk, hb k hk,
      prev k h]
    exact lt_step
  constructor
  · intro rows k
    induction k using Nat.strongRecOn with
    | _ k ih =>
      intro hk
      exact (step k hk (fun i hi => ih i hi (Nat.lt_trans hi hk))).mp (rows k hk)
  · intro vals k hk
    exact (step k hk (fun i hi => vals i (Nat.lt_trans hi hk))).mpr (vals k hk)

/-! ## Addition of bit vectors -/

/-- Carry into position `k` of the sum of two little-endian bit vectors. -/
@[expose] def carryB (a b : Nat → Bool) : Nat → Bool
  | 0 => false
  | k+1 => ((a k ^^ carryB a b k) && (b k ^^ carryB a b k)) ^^ carryB a b k

/-- `s = a + b` modulo `2^n`, with one carry wire `cx k` per position. -/
@[expose] def addRows (a b s : Nat → Nat) (cx : Nat → Nat) (n : Nat) : List (GateRow W) :=
  (List.range n).map (fun k =>
    mk3 (.add (.wire (a k)) (ltPrev cx k)) (.add (.wire (b k)) (ltPrev cx k))
      (.add (.wire (cx k)) (ltPrev cx k))) ++
  (List.range n).map (fun k =>
    zeroRow (.add (.add (.wire (a k)) (.wire (b k))) (.add (ltPrev cx k) (.wire (s k)))))

theorem addRows_sound {a b s cx : Nat → Nat} {n : Nat} {p w : Array W}
    (ha : ∀ k < n, wv w (a k) = bit (rd (wv w (a k))))
    (hb : ∀ k < n, wv w (b k) = bit (rd (wv w (b k))))
    (h : ∀ g ∈ addRows a b s cx n, Holds p w g) :
    ∀ k < n, wv w (s k) = bit (rd (wv w (a k)) ^^ rd (wv w (b k)) ^^
      carryB (fun k => rd (wv w (a k))) (fun k => rd (wv w (b k))) k) := by
  rw [addRows, List.forall_mem_append, forall_fam, forall_fam] at h
  obtain ⟨step, sum⟩ := h
  have prev : ∀ k, k ≤ n → (ltPrev cx k).val w =
      bit (carryB (fun k => rd (wv w (a k))) (fun k => rd (wv w (b k))) k) := by
    intro k
    induction k with
    | zero => intro _; exact Aff.val_const _ _
    | succ k ih =>
      intro hk
      have r := (holds_mk3 _ _ _ p w).mp (step k (by omega))
      simp only [Aff.val_add, Aff.val_wire] at r
      rw [ih (by omega), ha k (by omega), hb k (by omega), bit_add, bit_add, bit_mul, eq_comm,
        add_right_iff, bit_add] at r
      rw [ltPrev, Aff.val_wire]
      exact r
  intro k hk
  have r := (holds_zeroRow _ p w).mp (sum k hk)
  simp only [Aff.val_add, Aff.val_wire] at r
  rw [prev k (by omega), ha k hk, hb k hk, bit_add, ← F.add_assoc, bit_add] at r
  exact (add_eq_zero r).symm

/-- The carry chain computes addition of naturals modulo a power of two. -/
theorem carryB_spec (a b : Nat → Bool) (n : Nat) :
    natOf (fun k => a k ^^ b k ^^ carryB a b k) n + (if carryB a b n then 2^n else 0) =
      natOf a n + natOf b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have step : ∀ (S A B P : Nat) (x y c : Bool), S + (if c then P else 0) = A + B →
        S + (if x ^^ y ^^ c then P else 0) +
            (if ((x ^^ c) && (y ^^ c)) ^^ c then P * 2 else 0) =
          A + (if x then P else 0) + (B + (if y then P else 0)) := by
      intro S A B P x y c h
      cases x <;> cases y <;> cases c <;> simp at h ⊢ <;> omega
    simp only [natOf, carryB, Nat.pow_succ]
    exact step _ _ _ _ _ _ _ ih

/-! ## Nonzero and equality tests with an inverse witness -/

/-- `d * inv = 1`. -/
@[expose] def nzRow (d : Aff) (inv : Nat) : GateRow W := mk3 d (.wire inv) (.const F.one)

theorem nzRow_sound {d : Aff} {inv : Nat} {p w : Array W} (h : Holds p w (nzRow d inv)) :
    d.val w ≠ F.zero := by
  rw [nzRow, holds_mk3, Aff.val_const] at h
  exact ne_zero_of_mul_eq_one h

theorem nzRow_complete {d : Aff} {inv : Nat} {p w : Array W} (nz : d.val w ≠ F.zero)
    (hi : wv w inv = invW (d.val w)) : Holds p w (nzRow d inv) := by
  rw [nzRow, holds_mk3, Aff.val_const, Aff.val_wire, hi]
  exact mul_invW nz

/-- Flag wire `z` for `x = c`, with inverse witness `inv`:
`z * (x + c) = 0` and `(x + c) * inv = 1 + z`. -/
@[expose] def eqConstRows (x : Aff) (c : W) (z inv : Nat) : List (GateRow W) :=
  [mk3 (.wire z) (.add x (.const c)) (.const F.zero),
   mk3 (.add x (.const c)) (.wire inv) (.add (.const F.one) (.wire z))]

theorem eqConst_sound {x : Aff} {c : W} {z inv : Nat} {p w : Array W}
    (h : ∀ g ∈ eqConstRows x c z inv, Holds p w g) :
    wv w z = bit (decide (x.val w = c)) := by
  have r1 := (holds_mk3 _ _ _ p w).mp (h _ (List.mem_cons_self))
  have r2 := (holds_mk3 _ _ _ p w).mp (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
  rw [Aff.val_wire, Aff.val_add, Aff.val_const, Aff.val_const] at r1
  rw [Aff.val_add, Aff.val_const, Aff.val_wire, Aff.val_add, Aff.val_const, Aff.val_wire] at r2
  by_cases e : x.val w = c
  · rw [e, add_self, F.zero_mul] at r2
    rw [decide_eq_true e]
    exact (add_eq_zero r2.symm).symm
  · have nz : F.add (x.val w) c ≠ F.zero := fun z0 => e (add_eq_zero z0)
    rw [decide_eq_false e]
    exact eq_zero_of_mul_eq_zero r1 nz

theorem eqConst_complete {x : Aff} {c : W} {z inv : Nat} {p w : Array W}
    (hz : wv w z = bit (decide (x.val w = c)))
    (hi : wv w inv = invW (F.add (x.val w) c)) :
    ∀ g ∈ eqConstRows x c z inv, Holds p w g := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | hg
  · rw [holds_mk3, Aff.val_wire, Aff.val_add, Aff.val_const, Aff.val_const, hz]
    by_cases e : x.val w = c
    · rw [e, add_self]; exact F.mul_zero _
    · rw [decide_eq_false e]; exact F.zero_mul _
  · rw [List.mem_singleton.mp hg, holds_mk3, Aff.val_add, Aff.val_const, Aff.val_wire,
      Aff.val_add, Aff.val_const, Aff.val_wire, hz, hi]
    by_cases e : x.val w = c
    · rw [e, add_self, F.zero_mul, decide_eq_true rfl]
      exact (add_self F.one).symm
    · have nz : F.add (x.val w) c ≠ F.zero := fun z0 => e (add_eq_zero z0)
      rw [mul_invW nz, decide_eq_false e]
      exact (F.add_zero F.one).symm

end Aurora.Lithium.ZkCircuit
end
