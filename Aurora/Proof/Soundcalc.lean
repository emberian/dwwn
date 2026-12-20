module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

/-!
# `Aurora.Proof.Soundcalc` — Zero-Mathlib, Zero-`Classical.choice` Concrete Security Accounting

Self-contained exact nonnegative rational arithmetic (`ExactRat`), certified integer/rational
square-root and base-2 logarithm enclosures, and kernel-proved `secBits` security bit bounds for
Aurora's straight-line QROM proof-system portfolio and cryptographic firewalls:

1. **Binary BaseFold (`[CWYZ26]` + `[DP24]`)**: proves the `GF(2^128)` `N = 2^28` folding ceiling
   (`≤ 100b` interactive / `≤ 70b` ROM at `Q_RO = 2^30` regardless of query count), concrete
   `GF(2^192)` `Everyday80` and `GF(2^320)` `Qrom128` profiles, and the `K = 1024` single-coin
   vs. independent-coin claim-batch width floor.
2. **`[DKT26]` Linear-`n` Johnson WHIR, `LiftWHIR` (`m = 8` DEEP Pre-Lift), & `ChaiFan` Refutation**:
   proves SEAL-parity `Johnson106` (`43` queries, `22b` PoW), `Johnson128`, `LiftWHIR` `m = 8`
   DEEP list-pinning bounds, and universal domination of `ChaiFan` by Unique Decoding across
   rates `ρ = 1/4, 1/2`.
3. **`[CDHZ25]` Salted-Merkle QROM State-Restoration & 256-Bit Digest Cliff**: proves that
   256-bit digests hard-cap proven `[CDHZ25]` security at `≤ 51` bits for `Q = 2^64` quantum
   queries, whereas 384-bit (`Digest48`) and 400-bit digests paired with `≥ 265b` RBR clear
   `≥ 128` bits QROM.
4. **`[DKTZ26]` Binary-Additive Beyond-Johnson Firewall**: locks Aurora's `DecodingRegime` to
   `.uniqueDecoding | .provenJohnsonDkt26` and mechanizes the `< 30b` (`N = 2^27`) and `≤ 20b`
   (`N = 2^22`) beyond-Johnson attack witnesses.

Zero `Lean.*` imports, zero Mathlib, zero floats, zero `Classical.choice`, zero `sorryAx`, and
zero compiler-trust hooks (`0` `native_decide`).
-/

public section

set_option exponentiation.threshold 600

namespace Aurora.Proof.Soundcalc

/-! ## 1. Exact Nonnegative Rational Arithmetic (`ExactRat`) -/

/-- Exact nonnegative rational `num / den` with kernel-checked `0 < den`. -/
structure ExactRat where
  num    : Nat
  den    : Nat
  denPos : 0 < den
  deriving DecidableEq, Repr

namespace ExactRat

/-- Rational `0 = 0/1`. -/
@[expose] def zero : ExactRat := ⟨0, 1, Nat.zero_lt_one⟩

/-- Rational `1 = 1/1`. -/
@[expose] def one : ExactRat := ⟨1, 1, Nat.zero_lt_one⟩

/-- Embed a natural number `n` as `n / 1`. -/
@[expose] def ofNat (n : Nat) : ExactRat := ⟨n, 1, Nat.zero_lt_one⟩

/-- Construct `num / den` with a proof `0 < den`. -/
@[expose] def mkPos (num den : Nat) (h : 0 < den := by decide) : ExactRat :=
  ⟨num, den, h⟩

/-- Scale a nonnegative rational by a natural number `k`. -/
@[expose] def scaleNat (k : Nat) (r : ExactRat) : ExactRat :=
  ⟨k * r.num, r.den, r.denPos⟩

/-- Divide a nonnegative rational by a positive natural `k`. -/
@[expose] def divNat (r : ExactRat) (k : Nat) (hk : 0 < k := by decide) : ExactRat :=
  ⟨r.num, r.den * k, Nat.mul_pos r.denPos hk⟩

/-- Divide a nonnegative rational by `2^bits` (classical PoW grinding / field-size denominator). -/
@[expose] def divPow2 (r : ExactRat) (bits : Nat) : ExactRat :=
  ⟨r.num, r.den * (2 ^ bits), Nat.mul_pos r.denPos (Nat.pow_pos (by decide))⟩

/-- Exact rational addition. -/
@[expose] def add (a b : ExactRat) : ExactRat :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.denPos b.denPos⟩

/-- Exact rational multiplication. -/
@[expose] def mul (a b : ExactRat) : ExactRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.denPos b.denPos⟩

/-- Exact rational natural-number exponentiation. -/
@[expose] def pow (r : ExactRat) (e : Nat) : ExactRat :=
  ⟨r.num ^ e, r.den ^ e, Nat.pow_pos r.denPos⟩

/-- Exact nonnegative rational equality `a = b` via cross-multiplication. -/
@[expose] def eq (a b : ExactRat) : Prop :=
  a.num * b.den = b.num * a.den

/-- Exact nonnegative rational order `a ≤ b` via cross-multiplication. -/
@[expose] def le (a b : ExactRat) : Prop :=
  a.num * b.den ≤ b.num * a.den

/-- Exact strict nonnegative rational order `a < b` via cross-multiplication. -/
@[expose] def lt (a b : ExactRat) : Prop :=
  a.num * b.den < b.num * a.den

instance (a b : ExactRat) : Decidable (a.eq b) :=
  inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))

instance (a b : ExactRat) : Decidable (a.le b) :=
  inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))

instance (a b : ExactRat) : Decidable (a.lt b) :=
  inferInstanceAs (Decidable (a.num * b.den < b.num * a.den))

/-- Maximum of two nonnegative rationals. -/
@[expose] def max (a b : ExactRat) : ExactRat :=
  if a.le b then b else a

/-- Minimum of two nonnegative rationals. -/
@[expose] def min (a b : ExactRat) : ExactRat :=
  if a.le b then a else b

/-- Closed witness for `ExactRat.eq`. -/
theorem eq_witness : (mkPos 2 4).eq (mkPos 1 2) := by decide

/-- Closed witness for `ExactRat.le`. -/
theorem le_witness : zero.le one := by decide

/-- Closed witness for `ExactRat.lt`. -/
theorem lt_witness : zero.lt one := by decide

theorem eq_refl (a : ExactRat) : a.eq a := rfl

theorem eq_comm (a b : ExactRat) : a.eq b ↔ b.eq a :=
  ⟨fun h => h.symm, fun h => h.symm⟩

/-- Compatibility with the original directional API. -/
theorem eq_symm {a b : ExactRat} (h : a.eq b) : b.eq a := (eq_comm a b).mp h

theorem le_of_eq {a b : ExactRat} (h : a.eq b) : a.le b :=
  Nat.le_of_eq h

theorem eq_iff_le_and_le (a b : ExactRat) : a.eq b ↔ a.le b ∧ b.le a :=
  ⟨fun h => ⟨Nat.le_of_eq h, Nat.le_of_eq h.symm⟩, fun ⟨h1, h2⟩ => Nat.le_antisymm h1 h2⟩

theorem eq_trans {a b c : ExactRat} (hab : a.eq b) (hbc : b.eq c) : a.eq c := by
  unfold eq at *
  have h1 : a.num * b.den * c.den = b.num * a.den * c.den := congrArg (· * c.den) hab
  have h2 : b.num * c.den * a.den = c.num * b.den * a.den := congrArg (· * a.den) hbc
  have heq1 : b.num * a.den * c.den = b.num * c.den * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
  have heq2 : a.num * b.den * c.den = (a.num * c.den) * b.den := by
    rw [Nat.mul_assoc, Nat.mul_comm b.den c.den, ← Nat.mul_assoc]
  have heq3 : c.num * b.den * a.den = (c.num * a.den) * b.den := by
    rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
  have h3 : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    rw [← heq2, ← heq3]
    exact h1.trans (heq1.trans h2)
  exact Nat.eq_of_mul_eq_mul_right b.denPos h3

theorem le_refl (a : ExactRat) : a.le a :=
  Nat.le_refl _

theorem le_of_lt {a b : ExactRat} (h : a.lt b) : a.le b :=
  Nat.le_of_lt h

theorem le_trans {a b c : ExactRat} (hab : a.le b) (hbc : b.le c) : a.le c := by
  unfold le at *
  have h1 : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
    Nat.mul_le_mul_right c.den hab
  have h2 : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
    Nat.mul_le_mul_right a.den hbc
  have heq1 : b.num * a.den * c.den = b.num * c.den * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
  have heq2 : a.num * b.den * c.den = (a.num * c.den) * b.den := by
    rw [Nat.mul_assoc, Nat.mul_comm b.den c.den, ← Nat.mul_assoc]
  have heq3 : c.num * b.den * a.den = (c.num * a.den) * b.den := by
    rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
  have h3 : (a.num * c.den) * b.den ≤ (c.num * a.den) * b.den := by
    rw [← heq2, ← heq3]
    exact Nat.le_trans h1 (heq1 ▸ h2)
  exact Nat.le_of_mul_le_mul_right h3 b.denPos

theorem le_add_left (a b : ExactRat) : a.le (a.add b) := by
  unfold le add
  simp only []
  rw [Nat.add_mul, ← Nat.mul_assoc, Nat.mul_assoc a.num a.den b.den,
      Nat.mul_comm a.den b.den, ← Nat.mul_assoc]
  exact Nat.le_add_right _ _

theorem le_add_right (a b : ExactRat) : b.le (a.add b) := by
  unfold le add
  simp only []
  rw [Nat.add_mul]
  have h : b.num * (a.den * b.den) = b.num * a.den * b.den := by
    rw [Nat.mul_assoc]
  rw [h]
  exact Nat.le_add_left _ _

theorem mul_le_mul {a b c d : ExactRat} (hab : a.le b) (hcd : c.le d) :
    (a.mul c).le (b.mul d) := by
  unfold le mul at *
  simp only []
  have h1 : (a.num * b.den) * (c.num * d.den) ≤ (b.num * a.den) * (d.num * c.den) :=
    Nat.mul_le_mul hab hcd
  have hl : (a.num * c.num) * (b.den * d.den) = (a.num * b.den) * (c.num * d.den) := by
    rw [Nat.mul_assoc, ← Nat.mul_assoc c.num b.den d.den, Nat.mul_comm c.num b.den,
        Nat.mul_assoc b.den c.num d.den, ← Nat.mul_assoc]
  have hr : (b.num * d.num) * (a.den * c.den) = (b.num * a.den) * (d.num * c.den) := by
    rw [Nat.mul_assoc, ← Nat.mul_assoc d.num a.den c.den, Nat.mul_comm d.num a.den,
        Nat.mul_assoc a.den d.num c.den, ← Nat.mul_assoc]
  rw [hl, hr]
  exact h1

theorem pow_le_pow {a b : ExactRat} (hab : a.le b) : ∀ e : Nat, (a.pow e).le (b.pow e)
  | 0 => by unfold le pow; exact Nat.le_refl 1
  | e + 1 => by
    have ih := pow_le_pow hab e
    have hstep := mul_le_mul ih hab
    unfold le mul pow at hstep
    unfold le pow
    simpa only [Nat.pow_succ] using hstep

theorem pow_lt_pow {a b : ExactRat} (hab : a.lt b) (e : Nat) (he : 0 < e) :
    (a.pow e).lt (b.pow e) := by
  match e with
  | 0 => exact False.elim (Nat.lt_irrefl 0 he)
  | 1 =>
    unfold lt at hab
    unfold lt pow
    simpa only [Nat.pow_one] using hab
  | k + 2 =>
    have ih := pow_lt_pow hab (k + 1) (Nat.succ_pos k)
    unfold lt pow at ih
    unfold lt at hab
    unfold lt pow
    have hbn : 0 < b.num := by
      cases h : b.num with
      | zero =>
        rw [h, Nat.zero_mul] at hab
        exact False.elim (Nat.not_lt_zero _ hab)
      | succ m => exact Nat.succ_pos m
    have hbPow : 0 < b.num ^ (k + 1) := Nat.pow_pos hbn
    have haDenPow : 0 < a.den ^ (k + 1) := Nat.pow_pos a.denPos
    have h1 : (a.num ^ (k + 1) * b.den ^ (k + 1)) * (a.num * b.den) ≤
              (b.num ^ (k + 1) * a.den ^ (k + 1)) * (a.num * b.den) :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt ih)
    have h2 : (b.num ^ (k + 1) * a.den ^ (k + 1)) * (a.num * b.den) <
              (b.num ^ (k + 1) * a.den ^ (k + 1)) * (b.num * a.den) :=
      Nat.mul_lt_mul_of_pos_left hab (Nat.mul_pos hbPow haDenPow)
    have hlt := Nat.lt_of_le_of_lt h1 h2
    have hl : a.num ^ (k + 2) * b.den ^ (k + 2) =
              (a.num ^ (k + 1) * b.den ^ (k + 1)) * (a.num * b.den) := by
      simp only [Nat.pow_succ]
      rw [Nat.mul_assoc, ← Nat.mul_assoc a.num (b.den ^ k * b.den) b.den,
          Nat.mul_comm a.num (b.den ^ k * b.den),
          Nat.mul_assoc (b.den ^ k * b.den) a.num b.den, ← Nat.mul_assoc]
    have hr : b.num ^ (k + 2) * a.den ^ (k + 2) =
              (b.num ^ (k + 1) * a.den ^ (k + 1)) * (b.num * a.den) := by
      simp only [Nat.pow_succ]
      rw [Nat.mul_assoc, ← Nat.mul_assoc b.num (a.den ^ k * a.den) a.den,
          Nat.mul_comm b.num (a.den ^ k * a.den),
          Nat.mul_assoc (a.den ^ k * a.den) b.num a.den, ← Nat.mul_assoc]
    rw [hl, hr]
    exact hlt

end ExactRat

/-! ## 2. Certified Integer & Rational Square-Root and Log2 Enclosures -/

/-- Structural dyadic binary search for `⌊√n⌋` on `[lo, lo + 2^k]` (`0 Classical.choice`). -/
@[expose] def isqrtBin : Nat → Nat → Nat → Nat
  | 0, _, lo => lo
  | k + 1, n, lo =>
    if (lo + 2 ^ k) * (lo + 2 ^ k) ≤ n then isqrtBin k n (lo + 2 ^ k) else isqrtBin k n lo

private theorem isqrtBin_bounds :
    ∀ (k n lo : Nat),
      lo * lo ≤ n → n < (lo + 2 ^ k) * (lo + 2 ^ k) →
      isqrtBin k n lo * isqrtBin k n lo ≤ n ∧ n < (isqrtBin k n lo + 1) * (isqrtBin k n lo + 1)
  | 0, n, lo, hlo, hhi => by
    unfold isqrtBin
    rw [Nat.pow_zero] at hhi
    exact ⟨hlo, hhi⟩
  | k + 1, n, lo, hlo, hhi => by
    unfold isqrtBin
    have hpow : lo + 2 ^ (k + 1) = (lo + 2 ^ k) + 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_two, ← Nat.add_assoc]
    cases hdec : decide ((lo + 2 ^ k) * (lo + 2 ^ k) ≤ n) with
    | true =>
      have hmid : (lo + 2 ^ k) * (lo + 2 ^ k) ≤ n := of_decide_eq_true hdec
      simp only [hmid, ↓reduceIte]
      apply isqrtBin_bounds k n (lo + 2 ^ k) hmid
      rw [← hpow]
      exact hhi
    | false =>
      have hmid : ¬ ((lo + 2 ^ k) * (lo + 2 ^ k) ≤ n) := of_decide_eq_false hdec
      simp only [hmid, ↓reduceIte]
      exact isqrtBin_bounds k n lo hlo (Nat.lt_of_not_le hmid)

/-- Certified integer floor square root `⌊√n⌋` (`0 Classical.choice`). -/
@[expose] def isqrtLB (n : Nat) : Nat :=
  isqrtBin (Nat.log2 n / 2 + 1) n 0

/-- Certified strict integer upper square root `⌊√n⌋ + 1` (`0 Classical.choice`). -/
@[expose] def isqrtUB (n : Nat) : Nat := isqrtLB n + 1

private theorem isqrtLB_bounds (n : Nat) :
    isqrtLB n * isqrtLB n ≤ n ∧ n < isqrtUB n * isqrtUB n := by
  unfold isqrtLB isqrtUB
  apply isqrtBin_bounds (Nat.log2 n / 2 + 1) n 0 (Nat.zero_le n)
  rw [Nat.zero_add]
  have hlt1 : n < 2 ^ (Nat.log2 n + 1) := by
    cases n with
    | zero => decide
    | succ m => exact Nat.lt_log2_self
  have hexp : Nat.log2 n + 1 ≤ (Nat.log2 n / 2 + 1) + (Nat.log2 n / 2 + 1) := by
    have hdm := Nat.div_add_mod (Nat.log2 n) 2
    have hmod : Nat.log2 n % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    have h2 : 2 * (Nat.log2 n / 2) = Nat.log2 n / 2 + Nat.log2 n / 2 := Nat.two_mul _
    rw [h2] at hdm
    calc Nat.log2 n + 1
        = (Nat.log2 n / 2 + Nat.log2 n / 2 + Nat.log2 n % 2) + 1 := by rw [hdm]
      _ ≤ (Nat.log2 n / 2 + Nat.log2 n / 2 + 1) + 1 :=
            Nat.add_le_add_right (Nat.add_le_add_left hmod _) 1
      _ = (Nat.log2 n / 2 + 1) + (Nat.log2 n / 2 + 1) := by
            rw [Nat.add_assoc (Nat.log2 n / 2) 1 (Nat.log2 n / 2 + 1),
                Nat.add_comm 1 (Nat.log2 n / 2 + 1),
                ← Nat.add_assoc (Nat.log2 n / 2) (Nat.log2 n / 2 + 1) 1,
                ← Nat.add_assoc (Nat.log2 n / 2) (Nat.log2 n / 2) 1]
  have hpowLe : 2 ^ (Nat.log2 n + 1) ≤ 2 ^ (Nat.log2 n / 2 + 1) * 2 ^ (Nat.log2 n / 2 + 1) := by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) hexp
  exact Nat.lt_of_lt_of_le hlt1 hpowLe

/-- `isqrtLB n` squared never exceeds `n` (`0 Classical.choice`). -/
theorem isqrtLB_sq_le (n : Nat) : isqrtLB n * isqrtLB n ≤ n :=
  (isqrtLB_bounds n).1

/-- `isqrtUB n` squared strictly exceeds `n` (`0 Classical.choice`). -/
theorem lt_isqrtUB_sq (n : Nat) : n < isqrtUB n * isqrtUB n :=
  (isqrtLB_bounds n).2

/-- Certified rational lower square root `⌊√(r · g²)⌋ / g` at positive granularity `g`. -/
@[expose] def ratSqrtLB (r : ExactRat) (g : Nat) (hg : 0 < g) : ExactRat :=
  ⟨isqrtLB (r.num * (g * g) / r.den), g, hg⟩

/-- Certified rational upper square root `(⌊√(r · g²)⌋ + 1) / g` at positive granularity `g`. -/
@[expose] def ratSqrtUB (r : ExactRat) (g : Nat) (hg : 0 < g) : ExactRat :=
  ⟨isqrtUB (r.num * (g * g) / r.den), g, hg⟩

/-- `(ratSqrtLB r g hg)² ≤ r`. -/
theorem ratSqrtLB_sq_le (r : ExactRat) (g : Nat) (hg : 0 < g) :
    ((ratSqrtLB r g hg).mul (ratSqrtLB r g hg)).le r := by
  unfold ExactRat.le ExactRat.mul ratSqrtLB
  simp only []
  have h1 : isqrtLB (r.num * (g * g) / r.den) * isqrtLB (r.num * (g * g) / r.den) ≤
            r.num * (g * g) / r.den :=
    isqrtLB_sq_le _
  have h2 := Nat.mul_le_mul_right r.den h1
  have h3 : (r.num * (g * g) / r.den) * r.den ≤ r.num * (g * g) :=
    Nat.div_mul_le_self _ _
  exact Nat.le_trans h2 h3

/-- `r < (ratSqrtUB r g hg)²`. -/
theorem rat_lt_ratSqrtUB_sq (r : ExactRat) (g : Nat) (hg : 0 < g) :
    r.lt ((ratSqrtUB r g hg).mul (ratSqrtUB r g hg)) := by
  unfold ExactRat.lt ExactRat.mul ratSqrtUB
  simp only []
  let q := r.num * (g * g) / r.den
  have hlt1 : q < isqrtUB q * isqrtUB q := lt_isqrtUB_sq q
  have hle1 : q + 1 ≤ isqrtUB q * isqrtUB q := Nat.succ_le_of_lt hlt1
  have hlt2 : r.num * (g * g) < (q + 1) * r.den :=
    (Nat.div_lt_iff_lt_mul r.denPos).mp (Nat.lt_succ_self q)
  have hle2 : (q + 1) * r.den ≤ (isqrtUB q * isqrtUB q) * r.den :=
    Nat.mul_le_mul_right r.den hle1
  exact Nat.lt_of_lt_of_le hlt2 hle2

/-- Certified floor base-2 logarithm `⌊log₂ n⌋`. -/
@[expose] def natLog2Floor (n : Nat) : Nat := Nat.log2 n

/-- Certified ceiling base-2 logarithm `⌈log₂ n⌉` (0 for `n ≤ 1`). -/
@[expose] def natLog2Ceil (n : Nat) : Nat :=
  if n ≤ 1 then 0
  else if n == 2 ^ (Nat.log2 n) then Nat.log2 n
  else Nat.log2 n + 1

theorem pow2_natLog2Floor_le (n : Nat) (hn : 0 < n) :
    2 ^ (natLog2Floor n) ≤ n :=
  (Nat.le_log2 (Nat.ne_of_gt hn)).mp (Nat.le_refl _)

theorem lt_pow2_natLog2Floor_succ (n : Nat) :
    n < 2 ^ (natLog2Floor n + 1) := by
  cases n with
  | zero => decide
  | succ m =>
    exact Nat.lt_log2_self

theorem le_pow2_natLog2Ceil (n : Nat) :
    n ≤ 2 ^ (natLog2Ceil n) := by
  unfold natLog2Ceil
  split
  · next h1 =>
    rw [Nat.pow_zero]
    exact h1
  · split
    · next h2 =>
      have heq : n = 2 ^ Nat.log2 n := beq_iff_eq.mp h2
      exact heq ▸ Nat.le_refl _
    · exact Nat.le_of_lt (lt_pow2_natLog2Floor_succ n)

/-! ## 3. Exact `secBits` & Kernel-Proved Characterization -/

/-- Exact security-bit ceiling: the largest `k ≤ 512` such that `err.num * 2^k ≤ err.den`
(returning `512` when `err.num = 0`, and `0` when `err > 1`). -/
@[expose] def secBits (err : ExactRat) : Nat :=
  match err.num with
  | 0 => 512
  | m + 1 =>
    let lg := Nat.log2 (err.den / (m + 1))
    if lg ≤ 512 then lg else 512

/-- `secBits` is always capped at `512`. -/
theorem secBits_le_cap (err : ExactRat) : secBits err ≤ 512 := by
  unfold secBits
  cases err.num with
  | zero => exact Nat.le_refl 512
  | succ m =>
    dsimp only
    split
    · next h => exact h
    · exact Nat.le_refl 512

/-- Unconditional positive-`k` characterization of `secBits`:
for every `1 ≤ k ≤ 512`, `k ≤ secBits err ↔ err.num * 2^k ≤ err.den`. -/
theorem pos_le_secBits_iff (err : ExactRat) (k : Nat) (hk1 : 1 ≤ k) (hk : k ≤ 512) :
    k ≤ secBits err ↔ err.num * 2 ^ k ≤ err.den := by
  unfold secBits
  cases err.num with
  | zero =>
    dsimp only
    rw [Nat.zero_mul]
    exact ⟨fun _ => Nat.zero_le _, fun _ => hk⟩
  | succ m =>
    dsimp only
    have hnumPos : 0 < Nat.succ m := Nat.succ_pos m
    constructor
    · intro hle
      have hlog : k ≤ Nat.log2 (err.den / Nat.succ m) := by
        cases hdec : decide (Nat.log2 (err.den / Nat.succ m) ≤ 512) with
        | true =>
          have h512 : Nat.log2 (err.den / Nat.succ m) ≤ 512 := of_decide_eq_true hdec
          simp only [h512, ↓reduceIte] at hle
          exact hle
        | false =>
          have h512 : ¬ (Nat.log2 (err.den / Nat.succ m) ≤ 512) := of_decide_eq_false hdec
          exact Nat.le_trans hk (Nat.le_of_lt (Nat.lt_of_not_le h512))
      have hqNe : err.den / Nat.succ m ≠ 0 := by
        intro hq0
        rw [hq0] at hlog
        have hlog0 : Nat.log2 0 = 0 := by decide
        rw [hlog0] at hlog
        exact Nat.not_lt_zero 0 (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1) hlog)
      have hpow : 2 ^ k ≤ err.den / Nat.succ m := (Nat.le_log2 hqNe).mp hlog
      have hmul : 2 ^ k * Nat.succ m ≤ err.den :=
        (Nat.le_div_iff_mul_le hnumPos).mp hpow
      rw [Nat.mul_comm] at hmul
      exact hmul
    · intro hmul
      have hpow : 2 ^ k ≤ err.den / Nat.succ m := by
        rw [Nat.le_div_iff_mul_le hnumPos, Nat.mul_comm]
        exact hmul
      have hpowPos : 0 < 2 ^ k := Nat.pow_pos (by decide)
      have hqNe : err.den / Nat.succ m ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le hpowPos hpow)
      have hlog : k ≤ Nat.log2 (err.den / Nat.succ m) := (Nat.le_log2 hqNe).mpr hpow
      cases hdec : decide (Nat.log2 (err.den / Nat.succ m) ≤ 512) with
      | true =>
        have h512 : Nat.log2 (err.den / Nat.succ m) ≤ 512 := of_decide_eq_true hdec
        simp only [h512, ↓reduceIte]
        exact hlog
      | false =>
        have h512 : ¬ (Nat.log2 (err.den / Nat.succ m) ≤ 512) := of_decide_eq_false hdec
        simp only [h512, ↓reduceIte]
        exact hk

/-- **Central Kernel-Proved Characterization (`le_secBits_iff`):**
For any error `err ≤ 1` and `k ≤ 512`, `k ≤ secBits err ↔ err.num * 2^k ≤ err.den`. -/
theorem le_secBits_iff (err : ExactRat) (hle1 : err.le ExactRat.one) (k : Nat) (hk : k ≤ 512) :
    k ≤ secBits err ↔ err.num * 2 ^ k ≤ err.den := by
  cases k with
  | zero =>
    unfold ExactRat.le ExactRat.one at hle1
    simp only [Nat.pow_zero, Nat.mul_one, Nat.one_mul] at hle1 ⊢
    exact ⟨fun _ => hle1, fun _ => Nat.zero_le _⟩
  | succ m =>
    exact pos_le_secBits_iff err (m + 1) (Nat.succ_pos m) hk

/-- **Monotonicity (`secBits_mono`):**
Smaller rational error implies at least as many bits of security. -/
theorem secBits_mono {a b : ExactRat} (hab : a.le b) : secBits b ≤ secBits a := by
  cases hsb : secBits b with
  | zero => exact Nat.zero_le _
  | succ m =>
    have hcap : m + 1 ≤ 512 := hsb ▸ secBits_le_cap b
    have hbmul : b.num * 2 ^ (m + 1) ≤ b.den :=
      (pos_le_secBits_iff b (m + 1) (Nat.succ_pos m) hcap).mp (hsb ▸ Nat.le_refl _)
    unfold ExactRat.le at hab
    have h1 : (a.num * b.den) * 2 ^ (m + 1) ≤ (b.num * a.den) * 2 ^ (m + 1) :=
      Nat.mul_le_mul_right (2 ^ (m + 1)) hab
    have h2 : (b.num * 2 ^ (m + 1)) * a.den ≤ b.den * a.den :=
      Nat.mul_le_mul_right a.den hbmul
    have heqL : (a.num * 2 ^ (m + 1)) * b.den = (a.num * b.den) * 2 ^ (m + 1) := by
      rw [Nat.mul_assoc, Nat.mul_comm (2 ^ (m + 1)) b.den, ← Nat.mul_assoc]
    have heqM : (b.num * a.den) * 2 ^ (m + 1) = (b.num * 2 ^ (m + 1)) * a.den := by
      rw [Nat.mul_assoc, Nat.mul_comm a.den (2 ^ (m + 1)), ← Nat.mul_assoc]
    have heqR : b.den * a.den = a.den * b.den := Nat.mul_comm _ _
    have h3 : (a.num * 2 ^ (m + 1)) * b.den ≤ a.den * b.den := by
      rw [heqL, ← heqR]
      exact Nat.le_trans h1 (heqM ▸ h2)
    have hamul : a.num * 2 ^ (m + 1) ≤ a.den :=
      Nat.le_of_mul_le_mul_right h3 b.denPos
    exact (pos_le_secBits_iff a (m + 1) (Nat.succ_pos m) hcap).mpr hamul

/-- **Sum Bound (`secBits_sum_bound`):**
Adding two errors costs at most 1 bit below `min (secBits a) (secBits b)` and never exceeds it. -/
theorem secBits_sum_bound (a b : ExactRat) :
    Nat.min (secBits a) (secBits b) - 1 ≤ secBits (a.add b) ∧
    secBits (a.add b) ≤ Nat.min (secBits a) (secBits b) := by
  constructor
  · cases hm : Nat.min (secBits a) (secBits b) with
    | zero => exact Nat.zero_le _
    | succ k =>
      cases k with
      | zero => exact Nat.zero_le _
      | succ j =>
        have hk1 : j + 2 ≤ secBits a := hm ▸ Nat.min_le_left _ _
        have hk2 : j + 2 ≤ secBits b := hm ▸ Nat.min_le_right _ _
        have hcap2 : j + 2 ≤ 512 := Nat.le_trans hk1 (secBits_le_cap a)
        have hcap1 : j + 1 ≤ 512 := Nat.le_trans (Nat.le_succ _) hcap2
        have ha : a.num * 2 ^ (j + 2) ≤ a.den :=
          (pos_le_secBits_iff a (j + 2) (Nat.succ_pos _) hcap2).mp hk1
        have hb : b.num * 2 ^ (j + 2) ≤ b.den :=
          (pos_le_secBits_iff b (j + 2) (Nat.succ_pos _) hcap2).mp hk2
        have hA : a.num * 2 ^ (j + 2) * b.den ≤ a.den * b.den :=
          Nat.mul_le_mul_right b.den ha
        have hB : b.num * 2 ^ (j + 2) * a.den ≤ b.den * a.den :=
          Nat.mul_le_mul_right a.den hb
        have hsum2 : (a.num * b.den + b.num * a.den) * 2 ^ (j + 2) ≤ 2 * (a.den * b.den) := by
          rw [Nat.add_mul]
          have h1 : a.num * b.den * 2 ^ (j + 2) = a.num * 2 ^ (j + 2) * b.den := by
            rw [Nat.mul_assoc, Nat.mul_comm b.den (2 ^ (j + 2)), ← Nat.mul_assoc]
          have h2 : b.num * a.den * 2 ^ (j + 2) = b.num * 2 ^ (j + 2) * a.den := by
            rw [Nat.mul_assoc, Nat.mul_comm a.den (2 ^ (j + 2)), ← Nat.mul_assoc]
          rw [h1, h2]
          have hcomm : b.den * a.den = a.den * b.den := Nat.mul_comm _ _
          have h2eq : 2 * (a.den * b.den) = a.den * b.den + a.den * b.den := by
            rw [Nat.succ_mul, Nat.one_mul]
          rw [h2eq]
          exact Nat.add_le_add hA (hcomm ▸ hB)
        have hpow : 2 ^ (j + 2) = 2 ^ (j + 1) * 2 := Nat.pow_succ 2 (j + 1)
        rw [hpow, ← Nat.mul_assoc, Nat.mul_comm 2 (a.den * b.den)] at hsum2
        have hsum1 : (a.num * b.den + b.num * a.den) * 2 ^ (j + 1) ≤ a.den * b.den :=
          Nat.le_of_mul_le_mul_right hsum2 (by decide)
        exact (pos_le_secBits_iff (a.add b) (j + 1) (Nat.succ_pos j) hcap1).mpr hsum1
  · exact Nat.le_min.mpr ⟨secBits_mono (ExactRat.le_add_left a b),
                          secBits_mono (ExactRat.le_add_right a b)⟩

/-! ## 4. Decoding Regimes & `[DKTZ26]` Binary-Additive Beyond-Johnson Firewall -/

/-- Decoding regimes permitted in Aurora proof-system profiles.
Beyond-Johnson decoding on binary additive domains is unrepresentable by construction. -/
inductive DecodingRegime where
  | uniqueDecoding
  | provenJohnsonDkt26
  deriving DecidableEq, Repr, Inhabited

/-- Recorded `[DKTZ26]` counterexample witness refuting beyond-Johnson proximity gaps on
binary additive (`𝔽₂`-subspace) domains. -/
structure BinaryAdditiveAttackWitness where
  id              : String
  codeLogN        : Nat
  rateInv         : Nat
  fieldBits       : Nat
  exceptionalProb : ExactRat
  reference       : String
  deriving Repr

/-- `[DKTZ26]` Cor 5.18 (`V_27 ⊂ 𝔽_{2^32} ⊂ 𝔽_{2^128}`, `N = 2^27`, rate `1/4`):
`> 3.42 × 10^29` bad challenges out of `2^128` (`> 2^{-29.89}` ⇒ `< 30` bits). -/
@[expose] def dktz26Binius64V27Witness : BinaryAdditiveAttackWitness where
  id              := "dktz26_binius64_v27_beyond_johnson"
  codeLogN        := 27
  rateInv         := 4
  fieldBits       := 128
  exceptionalProb := ⟨342 * Nat.pow 10 27, Nat.pow 2 128, Nat.pow_pos (by decide)⟩
  reference       := "[DKTZ26] Cor 5.18 / Table 6 (V_27 binary additive domain)"

/-- `[DKTZ26]` Thm 6.10 (`N = 2^22`, rate `1/2`, `𝔽_{2^192}`):
sparse additive domain hits `53.125%` agreement with exceptional probability `≥ 2^{-20}` (`≤ 20` bits). -/
@[expose] def dktz26SparseV22Witness : BinaryAdditiveAttackWitness where
  id              := "dktz26_sparse_v22_beyond_johnson"
  codeLogN        := 22
  rateInv         := 2
  fieldBits       := 192
  exceptionalProb := ⟨1, Nat.pow 2 20, Nat.pow_pos (by decide)⟩
  reference       := "[DKTZ26] Thm 6.10 / §6.4 (N=2^22 sparse binary additive domain)"

/-- **`[DKTZ26]` Beyond-Johnson Binary-Additive Refutation (`binary_additive_beyond_johnson_unsound_witness`):**
Proves that beyond-Johnson proximity gaps on binary additive domains collapse to `< 30` bits at
`N = 2^27` (`Binius64` `V_27`) and `≤ 20` bits at `N = 2^22` (sparse additive domains). -/
theorem binary_additive_beyond_johnson_unsound_witness :
    secBits dktz26Binius64V27Witness.exceptionalProb < 30 ∧
    secBits dktz26SparseV22Witness.exceptionalProb ≤ 20 := by
  decide

/-! ## 5. `[CDHZ25]` Salted-Merkle QROM State-Restoration & 256-Bit Digest Cliff -/

/-- Closed-form `[CDHZ25]` salted-Merkle QROM bit ceiling `digestBits - 13 - 3·log₂ Q`. -/
@[expose] def cdhz25MerkleBits (digestBits logQ : Nat) : Nat :=
  digestBits - 13 - 3 * logQ

/-- Conservative exact rational `[CDHZ25]` salted-Merkle collision/binding error
`6500 · Q³ / 2^{digestBits}` (bounding `2^{0.023} · 6380 ≈ 6482.5 < 6500`). -/
@[expose] def cdhz25MerkleErr (digestBits logQ : Nat) : ExactRat :=
  ⟨6500 * Nat.pow 2 (3 * logQ), Nat.pow 2 digestBits, Nat.pow_pos (by decide)⟩

/-- Round budget used to simplify the state-restoration loss in CDHZ §6.3.
The cutoff belongs to this calculator's prefactor estimate. -/
@[expose] def cdhz25RoundsAdmissible (roundsK : Nat) : Bool := decide (roundsK < 512)

/-- Exact integer margin for the state-restoration factor. With Q at least
2^24, even allowing 33/32 overhead on 320 (Q+k)² stays within 340 Q². -/
theorem cdhz25_prefactor_bound (roundsK Q : Nat)
    (hk : cdhz25RoundsAdmissible roundsK = true) (hq : 2 ^ 24 ≤ Q) :
    33 * 320 * (Q + roundsK) ^ 2 ≤ 32 * 340 * Q ^ 2 := by
  have small : 100 * roundsK ≤ Q := Nat.le_trans
    (Nat.mul_le_mul_left 100 (Nat.le_of_lt (show roundsK < 512 from of_decide_eq_true hk)))
    (Nat.le_trans (by decide : 100 * 512 ≤ 2 ^ 24) hq)
  have h : 100 * (Q + roundsK) ≤ 101 * Q := by
    rw [Nat.mul_add, Nat.succ_mul 100]
    exact Nat.add_le_add_left small _
  have sq := Nat.pow_le_pow_left h 2
  rw [Nat.mul_pow, Nat.mul_pow] at sq
  refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 100 ^ 2)
  rw [← Nat.mul_assoc, Nat.mul_comm (100^2) (33 * 320), Nat.mul_assoc,
      ← Nat.mul_assoc (100^2)]
  refine Nat.le_trans (Nat.mul_le_mul_left (33 * 320) sq) ?_
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by decide)

/-- Conservative exact rational `[CDHZ25]` state-restoration error `340 · Q² · ε_RBR`
(bounding `2^{0.023} · 320 · (1 + k/Q)² < 340` for `k < 2^9`, `Q ≥ 2^24`). -/
@[expose] def cdhz25StateRestorErr (rbrErr : ExactRat) (logQ : Nat) : ExactRat :=
  rbrErr.mul (ExactRat.ofNat (340 * Nat.pow 2 (2 * logQ)))

/-- Combined `[CDHZ25]` QROM soundness error `ε_QROM(Q) = 340·Q²·ε_RBR + 6500·Q³/2^{digestBits}`. -/
@[expose] def cdhz25QromTotalErr (digestBits logQ : Nat) (rbrErr : ExactRat) : ExactRat :=
  (cdhz25StateRestorErr rbrErr logQ).add (cdhz25MerkleErr digestBits logQ)

/-- **Trap 5 — 256-Bit Keccak QROM Cliff (`keccak256_qrom_q64_cliff_le_51b`):**
At `Q = 2^64` quantum oracle queries, 256-bit digests hard-cap proven `[CDHZ25]` QROM security
at `≤ 51` bits for **every** RBR error `rbrErr` (even `rbrErr = 0`). -/
theorem keccak256_qrom_q64_cliff_le_51b (rbrErr : ExactRat) :
    cdhz25MerkleBits 256 64 = 51 ∧
    secBits (cdhz25QromTotalErr 256 64 rbrErr) ≤ 51 := by
  constructor
  · decide
  · have hle : (cdhz25MerkleErr 256 64).le (cdhz25QromTotalErr 256 64 rbrErr) :=
      ExactRat.le_add_right _ _
    have hmono := secBits_mono hle
    have h51 : secBits (cdhz25MerkleErr 256 64) = 51 := by decide
    rw [h51] at hmono
    exact hmono

/-- **384-Bit (`Digest48`) & 400-Bit QROM Clearance (`digest384_qrom_q64_clears_128b`):**
For **every** protocol with `≥ 265` bits of RBR security, pairing with 384-bit (`Digest48`) or
400-bit digests clears `≥ 128` bits of proven `[CDHZ25]` QROM security at `Q = 2^64` queries. -/
theorem digest384_qrom_q64_clears_128b (rbrErr : ExactRat) (hrbr : 265 ≤ secBits rbrErr) :
    128 ≤ secBits (cdhz25QromTotalErr 384 64 rbrErr) ∧
    128 ≤ secBits (cdhz25QromTotalErr 400 64 rbrErr) := by
  have hrbrMul : rbrErr.num * 2 ^ 265 ≤ rbrErr.den :=
    (pos_le_secBits_iff rbrErr 265 (by decide) (by decide)).mp hrbr
  have proveFor : ∀ (d : Nat), 384 ≤ d → 128 ≤ secBits (cdhz25QromTotalErr d 64 rbrErr) := by
    intro d hd
    have hconst : 340 * 2 ^ 256 * 2 ^ d + 6500 * 2 ^ 320 * 2 ^ 265 ≤ 2 ^ d * 2 ^ 265 := by
      have hpow1 : (2 : Nat) ^ 265 = 2 ^ 256 * 512 := by
        have h9 : (512 : Nat) = 2 ^ 9 := by decide
        rw [h9, ← Nat.pow_add]
      have hpow2 : (2 : Nat) ^ 320 * 2 ^ 265 = 2 ^ 256 * 2 ^ 329 :=
        (Nat.pow_add 2 320 265).symm.trans (Nat.pow_add 2 256 329)
      have hpow3 : 2 ^ 329 * 2 ^ 55 ≤ 2 ^ d := by
        rw [← Nat.pow_add]
        exact Nat.pow_le_pow_right (by decide) hd
      have h6500 : 6500 ≤ 172 * 2 ^ 55 := by decide
      have htail : 6500 * 2 ^ 329 ≤ 172 * 2 ^ d := by
        have h1 := Nat.mul_le_mul_right (2 ^ 329) h6500
        have h2 := Nat.mul_le_mul_left 172 hpow3
        have hcomm : 172 * 2 ^ 55 * 2 ^ 329 = 172 * (2 ^ 329 * 2 ^ 55) := by
          rw [Nat.mul_assoc, Nat.mul_comm (2 ^ 55) (2 ^ 329)]
        exact Nat.le_trans h1 (hcomm ▸ h2)
      have hcomb : 340 * 2 ^ d + 6500 * 2 ^ 329 ≤ 512 * 2 ^ d := by
        have h512 : 512 * 2 ^ d = 340 * 2 ^ d + 172 * 2 ^ d := by
          rw [← Nat.add_mul]
        rw [h512]
        exact Nat.add_le_add_left htail _
      have hscaled := Nat.mul_le_mul_left (2 ^ 256) hcomb
      rw [Nat.mul_add] at hscaled
      have hl1 : 2 ^ 256 * (340 * 2 ^ d) = 340 * 2 ^ 256 * 2 ^ d := by
        rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ 256) 340]
      have hl2 : 2 ^ 256 * (6500 * 2 ^ 329) = 6500 * 2 ^ 320 * 2 ^ 265 := by
        have hp : 2 ^ 256 * (6500 * 2 ^ 329) = 6500 * (2 ^ 256 * 2 ^ 329) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ 256) 6500, Nat.mul_assoc]
        rw [hp, ← hpow2, ← Nat.mul_assoc]
      have hr : 2 ^ 256 * (512 * 2 ^ d) = 2 ^ d * 2 ^ 265 := by
        rw [hpow1, ← Nat.mul_assoc, Nat.mul_comm (2 ^ 256 * 512) (2 ^ d)]
      rw [hl1, hl2, hr] at hscaled
      exact hscaled
    apply (pos_le_secBits_iff (cdhz25QromTotalErr d 64 rbrErr) 128 (by decide) (by decide)).mpr
    unfold cdhz25QromTotalErr cdhz25StateRestorErr cdhz25MerkleErr ExactRat.add ExactRat.mul ExactRat.ofNat
    simp only [Nat.mul_one]
    have hmul : ((rbrErr.num * (340 * Nat.pow 2 (2 * 64)) * Nat.pow 2 d +
        6500 * Nat.pow 2 (3 * 64) * rbrErr.den) * 2 ^ 128) * 2 ^ 265 ≤
        (rbrErr.den * Nat.pow 2 d) * 2 ^ 265 := by
      rw [Nat.add_mul, Nat.add_mul]
      have hterm1 : rbrErr.num * (340 * Nat.pow 2 (2 * 64)) * Nat.pow 2 d * 2 ^ 128 * 2 ^ 265 =
          (rbrErr.num * 2 ^ 265) * (340 * 2 ^ 256 * 2 ^ d) := by
        have h1 : Nat.pow 2 (2 * 64) = 2 ^ 128 := rfl
        have h2 : Nat.pow 2 d = 2 ^ d := rfl
        have h3 : (2 : Nat) ^ 128 * 2 ^ 128 = 2 ^ 256 := (Nat.pow_add 2 128 128).symm
        rw [h1, h2]
        calc
          rbrErr.num * (340 * 2 ^ 128) * 2 ^ d * 2 ^ 128 * 2 ^ 265
              = rbrErr.num * ((340 * 2 ^ 128) * (2 ^ d * 2 ^ 128)) * 2 ^ 265 := by
                  rw [Nat.mul_assoc rbrErr.num (340 * 2 ^ 128) (2 ^ d),
                      Nat.mul_assoc rbrErr.num ((340 * 2 ^ 128) * 2 ^ d) (2 ^ 128),
                      Nat.mul_assoc (340 * 2 ^ 128) (2 ^ d) (2 ^ 128)]
          _ = rbrErr.num * (340 * (2 ^ 128 * 2 ^ 128) * 2 ^ d) * 2 ^ 265 := by
                  rw [Nat.mul_comm (2 ^ d) (2 ^ 128), ← Nat.mul_assoc (340 * 2 ^ 128) (2 ^ 128) (2 ^ d),
                      Nat.mul_assoc 340 (2 ^ 128) (2 ^ 128)]
          _ = (rbrErr.num * 2 ^ 265) * (340 * 2 ^ 256 * 2 ^ d) := by
                  rw [h3, Nat.mul_assoc rbrErr.num (340 * 2 ^ 256 * 2 ^ d) (2 ^ 265),
                      Nat.mul_comm (340 * 2 ^ 256 * 2 ^ d) (2 ^ 265), ← Nat.mul_assoc]
      have hterm2 : 6500 * Nat.pow 2 (3 * 64) * rbrErr.den * 2 ^ 128 * 2 ^ 265 =
          rbrErr.den * (6500 * 2 ^ 320 * 2 ^ 265) := by
        have h1 : Nat.pow 2 (3 * 64) * 2 ^ 128 = 2 ^ 320 := (Nat.pow_add 2 192 128).symm
        calc
          6500 * Nat.pow 2 (3 * 64) * rbrErr.den * 2 ^ 128 * 2 ^ 265
              = rbrErr.den * (6500 * Nat.pow 2 (3 * 64)) * 2 ^ 128 * 2 ^ 265 := by
                  rw [Nat.mul_comm (6500 * Nat.pow 2 (3 * 64)) rbrErr.den]
          _ = rbrErr.den * (6500 * (Nat.pow 2 (3 * 64) * 2 ^ 128) * 2 ^ 265) := by
                  rw [Nat.mul_assoc rbrErr.den (6500 * Nat.pow 2 (3 * 64)) (2 ^ 128),
                      Nat.mul_assoc 6500 (Nat.pow 2 (3 * 64)) (2 ^ 128),
                      Nat.mul_assoc rbrErr.den (6500 * (Nat.pow 2 (3 * 64) * 2 ^ 128)) (2 ^ 265)]
          _ = rbrErr.den * (6500 * 2 ^ 320 * 2 ^ 265) := by
                  rw [h1]
      rw [hterm1, hterm2]
      have hle1 := Nat.mul_le_mul_right (340 * 2 ^ 256 * 2 ^ d) hrbrMul
      have hsum := Nat.add_le_add_right hle1 (rbrErr.den * (6500 * 2 ^ 320 * 2 ^ 265))
      rw [← Nat.mul_add] at hsum
      have hle2 : rbrErr.den * (340 * 2 ^ 256 * 2 ^ d + 6500 * 2 ^ 320 * 2 ^ 265) ≤
          rbrErr.den * 2 ^ d * 2 ^ 265 := by
        rw [Nat.mul_assoc rbrErr.den (2 ^ d) (2 ^ 265)]
        exact Nat.mul_le_mul_left rbrErr.den hconst
      have hpowd : Nat.pow 2 d = 2 ^ d := rfl
      rw [hpowd]
      exact Nat.le_trans hsum hle2
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (a := 2) (n := 265) (by decide))
  exact ⟨proveFor 384 (Nat.le_refl 384), proveFor 400 (by decide)⟩

/-! ## 6. Binary BaseFold (`[CWYZ26]` + `[DP24]`) & Single-Coin Batching Floor -/

/-- Exact Unique-Decoding per-query factor `1 - θ_UDR = (rateInv + 1) / (2 · rateInv)`. -/
@[expose] def udrQueryFactor (rateInv : Nat) (hRate : 1 < rateInv) : ExactRat :=
  ⟨rateInv + 1, 2 * rateInv, Nat.mul_pos (by decide) (Nat.lt_trans Nat.zero_lt_one hRate)⟩

/-- Classical ROM error charging `Q_RO = 2^{logQRo}` random-oracle queries. -/
@[expose] def romErr (rbrErr : ExactRat) (logQRo : Nat) : ExactRat :=
  rbrErr.mul (ExactRat.ofNat (Nat.pow 2 logQRo))

/-- Trap 6.4 single-coin powers claim-batching error `(K - 1) · ℓ / 2^b`. -/
@[expose] def singleCoinBatchErr (fieldBits batchClaims numVars : Nat) : ExactRat :=
  ⟨(batchClaims - 1) * numVars, Nat.pow 2 fieldBits, Nat.pow_pos (by decide)⟩

/-- Independent-coin claim-batching error `ℓ / 2^b`. -/
@[expose] def indepCoinBatchErr (fieldBits numVars : Nat) : ExactRat :=
  ⟨numVars, Nat.pow 2 fieldBits, Nat.pow_pos (by decide)⟩

/-- Binary BaseFold concrete profile parameters. -/
structure BaseFoldParams where
  fieldBits             : Nat
  codeLogN              : Nat
  rateInv               : Nat
  rateInvGt1            : 1 < rateInv := by decide
  queries               : Nat
  powBits               : Nat
  batchClaims           : Nat
  numVars               : Nat
  independentBatchCoins : Bool
  deriving Repr

/-- `[DP24]` / `[CWYZ26]` un-repeated binary BaseFold folding error `N_code / 2^{fieldBits}`. -/
@[expose] def baseFoldFoldErr (p : BaseFoldParams) : ExactRat :=
  ⟨Nat.pow 2 p.codeLogN, Nat.pow 2 p.fieldBits, Nat.pow_pos (by decide)⟩

/-- Classical ROM PoW grinding: divides error by `2 ^ powBits`. -/
@[expose] def applyClassicalGrind (r : ExactRat) (powBits : Nat) : ExactRat :=
  r.divPow2 powBits

/-- QROM Grover-safe PoW grinding: under quantum oracle adversaries, `powBits` of proof-of-work
only divides error by `2 ^ (powBits / 2)` (Grover half-credit `⌊powBits / 2⌋`, never full `powBits`). -/
@[expose] def applyQromGrind (r : ExactRat) (powBits : Nat) : ExactRat :=
  r.divPow2 (powBits / 2)

/-- Grover half-credit grinding is always conservatively larger (never stronger) than classical PoW grinding. -/
theorem applyQromGrind_ge_classicalGrind (r : ExactRat) (powBits : Nat) :
    (applyClassicalGrind r powBits).le (applyQromGrind r powBits) ∧
    secBits (applyQromGrind r powBits) ≤ secBits (applyClassicalGrind r powBits) := by
  have hLe : (applyClassicalGrind r powBits).le (applyQromGrind r powBits) := by
    unfold applyClassicalGrind applyQromGrind ExactRat.divPow2 ExactRat.le
    dsimp only
    have hHalf : powBits / 2 ≤ powBits := Nat.div_le_self powBits 2
    have hPow : 2 ^ (powBits / 2) ≤ 2 ^ powBits := Nat.pow_le_pow_right (by decide) hHalf
    have hDen : r.den * 2 ^ (powBits / 2) ≤ r.den * 2 ^ powBits := Nat.mul_le_mul_left r.den hPow
    exact Nat.mul_le_mul_left r.num hDen
  exact ⟨hLe, secBits_mono hLe⟩

/-- Closed witness confirming `20`-bit PoW yields only `10` bits under Grover half-credit vs `20` classical. -/
theorem applyQromGrind_half_credit_strict :
    secBits (applyQromGrind ExactRat.one 20) = 10 ∧
    secBits (applyClassicalGrind ExactRat.one 20) = 20 := by
  decide

/-- Unique-decoding query error `(1 - θ_UDR)^queries / 2^{powBits}` (classical ROM PoW credit). -/
@[expose] def baseFoldQueryErr (p : BaseFoldParams) : ExactRat :=
  applyClassicalGrind ((udrQueryFactor p.rateInv p.rateInvGt1).pow p.queries) p.powBits

/-- Unique-decoding QROM query error `(1 - θ_UDR)^queries / 2^{⌊powBits / 2⌋}` (Grover half-credit). -/
@[expose] def baseFoldQueryErrQrom (p : BaseFoldParams) : ExactRat :=
  applyQromGrind ((udrQueryFactor p.rateInv p.rateInvGt1).pow p.queries) p.powBits

/-- Claim-batching error selecting single-coin powers vs. independent coins. -/
@[expose] def baseFoldBatchErr (p : BaseFoldParams) : ExactRat :=
  if p.independentBatchCoins then
    indepCoinBatchErr p.fieldBits p.numVars
  else
    singleCoinBatchErr p.fieldBits p.batchClaims p.numVars

/-- Combined interactive RBR error for Binary BaseFold (classical ROM grinding). -/
@[expose] def baseFoldTotalErr (p : BaseFoldParams) : ExactRat :=
  (baseFoldFoldErr p).add ((baseFoldQueryErr p).add (baseFoldBatchErr p))

/-- Combined QROM-safe interactive RBR error for Binary BaseFold (Grover `⌊powBits / 2⌋` grinding). -/
@[expose] def baseFoldTotalErrQrom (p : BaseFoldParams) : ExactRat :=
  (baseFoldFoldErr p).add ((baseFoldQueryErrQrom p).add (baseFoldBatchErr p))

/-- Proven `[DKT26]`/`[CWYZ26]` Johnson rate-1/4 per-query factor `1/2 + 1/64 = 33/64`. -/
@[expose] def johnsonRate4QueryFactor : ExactRat :=
  ExactRat.mkPos 33 64

/-- Combined QROM-safe Binary BaseFold RBR error under proven `[DKT26]`/`[CWYZ26]` Johnson queries
at rate `1/4` with Grover `⌊powBits / 2⌋` PoW credit. -/
@[expose] def baseFoldJohnsonTotalErrQrom (p : BaseFoldParams) : ExactRat :=
  let qErr := applyQromGrind (johnsonRate4QueryFactor.pow p.queries) p.powBits
  (baseFoldFoldErr p).add (qErr.add (baseFoldBatchErr p))

/-- **Binius64 `GF(2^128)` Folding Ceiling (`binius64_gf128_udr_capped_at_100b`):**
At `N_code = 2^28`, un-repeated `GF(2^128)` folding error `2^28 / 2^128 = 2^{-100}` hard-caps
interactive RBR security at `≤ 100` bits and classical ROM security at `Q_RO = 2^30` at `≤ 70`
bits for **every** query count `queries`, rate, PoW grinding budget, and batch configuration. -/
theorem binius64_gf128_udr_capped_at_100b
    (rateInv queries powBits batchClaims numVars : Nat)
    (hRate : 1 < rateInv) (indep : Bool) :
    let p : BaseFoldParams :=
      { fieldBits := 128, codeLogN := 28, rateInv := rateInv, rateInvGt1 := hRate,
        queries := queries, powBits := powBits, batchClaims := batchClaims,
        numVars := numVars, independentBatchCoins := indep }
    secBits (baseFoldTotalErr p) ≤ 100 ∧
    secBits (romErr (baseFoldTotalErr p) 30) ≤ 70 := by
  intro p
  have hFoldLe : (baseFoldFoldErr p).le (baseFoldTotalErr p) :=
    ExactRat.le_add_left _ _
  have h1 : secBits (baseFoldTotalErr p) ≤ secBits (baseFoldFoldErr p) :=
    secBits_mono hFoldLe
  have hFold100 : secBits (baseFoldFoldErr p) = 100 := by
    change secBits ⟨Nat.pow 2 28, Nat.pow 2 128, Nat.pow_pos (by decide)⟩ = 100
    decide
  have hRomLe : (romErr (baseFoldFoldErr p) 30).le (romErr (baseFoldTotalErr p) 30) :=
    ExactRat.mul_le_mul hFoldLe (ExactRat.le_refl _)
  have h2 : secBits (romErr (baseFoldTotalErr p) 30) ≤ secBits (romErr (baseFoldFoldErr p) 30) :=
    secBits_mono hRomLe
  have hRom70 : secBits (romErr (baseFoldFoldErr p) 30) = 70 := by
    change secBits (romErr ⟨Nat.pow 2 28, Nat.pow 2 128, Nat.pow_pos (by decide)⟩ 30) = 70
    decide
  exact ⟨hFold100 ▸ h1, hRom70 ▸ h2⟩

/-- Reference `Binius64` `GF(2^128)` profile for the exported catalog (`N = 2^28`, `q = 200`). -/
@[expose] def binius64Gf128CeilingProfile : BaseFoldParams where
  fieldBits             := 128
  codeLogN              := 28
  rateInv               := 4
  queries               := 200
  powBits               := 0
  batchClaims           := 64
  numVars               := 26
  independentBatchCoins := true

/-- Aurora `GF(2^192)` (`Ext3`) `Everyday80` BaseFold UDR profile (`N = 2^23`, rate `1/4`,
`q = 237` UDR queries, `20b` PoW = `10b` Grover half-credit). -/
@[expose] def auroraGf192Everyday80 : BaseFoldParams where
  fieldBits             := 192
  codeLogN              := 23
  rateInv               := 4
  queries               := 237
  powBits               := 20
  batchClaims           := 64
  numVars               := 21
  independentBatchCoins := true

/-- Aurora `GF(2^192)` (`Ext3`) `Everyday80` BaseFold `[DKT26]`/`[CWYZ26]` Johnson profile
(`N = 2^23`, rate `1/4`, `q = 168` Johnson queries, `20b` PoW = `10b` Grover half-credit). -/
@[expose] def auroraGf192Everyday80Johnson : BaseFoldParams where
  fieldBits             := 192
  codeLogN              := 23
  rateInv               := 4
  queries               := 168
  powBits               := 20
  batchClaims           := 64
  numVars               := 21
  independentBatchCoins := true

/-- Aurora Artin–Schreier `GF(2^256)` `Classical128` BaseFold UDR profile
(`N = 2^28`, rate `1/4`, `q = 264` UDR queries, `20b` PoW). -/
@[expose] def auroraGf256Classical128 : BaseFoldParams where
  fieldBits             := 256
  codeLogN              := 28
  rateInv               := 4
  queries               := 264
  powBits               := 20
  batchClaims           := 64
  numVars               := 26
  independentBatchCoins := true

/-- Legacy `GF(2^320)` (`Ext5`, 40B) `Qrom128` BaseFold UDR profile updated for Grover half-credit
(`N = 2^28`, rate `1/4`, `q = 384`, `20b` PoW = `10b` Grover credit; retired by 2-lane `GF(2^192)^2`). -/
@[expose] def auroraGf320Qrom128 : BaseFoldParams where
  fieldBits             := 320
  codeLogN              := 28
  rateInv               := 4
  queries               := 384
  powBits               := 20
  batchClaims           := 64
  numVars               := 26
  independentBatchCoins := true

/-- **Aurora `GF(2^192)` `Everyday80` Clearance under Grover Half-Credit (`aurora_gf192_clears_everyday80`):**
Proves `≥ 168` bits Grover-corrected RBR, `≥ 80` bits classical ROM at `Q_RO = 2^64`, and
`≥ 80` bits `[CDHZ25]` QROM at `Q = 2^40` for both UDR (`q = 237`) and `[DKT26]`/`[CWYZ26]`
Johnson (`q = 168`) profiles over `GF(2^192)` (`Ext3`). -/
theorem aurora_gf192_clears_everyday80 :
    160 ≤ secBits (baseFoldTotalErr auroraGf192Everyday80) ∧
    80 ≤ secBits (romErr (baseFoldTotalErr auroraGf192Everyday80) 64) ∧
    168 ≤ secBits (baseFoldTotalErrQrom auroraGf192Everyday80) ∧
    80 ≤ secBits (cdhz25QromTotalErr 256 40 (baseFoldTotalErrQrom auroraGf192Everyday80)) ∧
    168 ≤ secBits (baseFoldJohnsonTotalErrQrom auroraGf192Everyday80Johnson) ∧
    80 ≤ secBits (cdhz25QromTotalErr 256 40 (baseFoldJohnsonTotalErrQrom auroraGf192Everyday80Johnson)) := by
  decide

/-- **Artin–Schreier `GF(2^256)` `Classical128` Clearance (`aurora_gf256_clears_classical128`):**
Proves `≥ 192` bits RBR and `≥ 128` bits classical ROM at `Q_RO = 2^64` over Artin–Schreier `GF(2^256)`. -/
theorem aurora_gf256_clears_classical128 :
    192 ≤ secBits (baseFoldTotalErr auroraGf256Classical128) ∧
    128 ≤ secBits (romErr (baseFoldTotalErr auroraGf256Classical128) 64) := by
  decide

/-- **Aurora `GF(2^320)` `Qrom128` Clearance under Grover Half-Credit (`aurora_gf320_clears_qrom128`):**
Proves `≥ 265` bits Grover-corrected RBR and `≥ 128` bits `[CDHZ25]` QROM at `Q = 2^64`
with 384-bit (`Digest48`) Merkle commitments over `GF(2^320)` (`Ext5`). -/
theorem aurora_gf320_clears_qrom128 :
    265 ≤ secBits (baseFoldTotalErrQrom auroraGf320Qrom128) ∧
    128 ≤ secBits (cdhz25QromTotalErr 384 64 (baseFoldTotalErrQrom auroraGf320Qrom128)) := by
  have hrbr : 265 ≤ secBits (baseFoldTotalErrQrom auroraGf320Qrom128) := by decide
  exact ⟨hrbr, (digest384_qrom_q64_clears_128b _ hrbr).1⟩

/-- **Trap 6.4 — Narrow-Field Single-Coin Claim-Batch Floor (`narrow_field_single_coin_batch_floor`):**
Batching `K = 1024` claims with powers of a single coin incurs an exact `1023×` (`~10`-bit) error
penalty over independent coins, capping `GF(2^192)` (`ℓ = 32`) at `≤ 177` bits (`< 192b`
`Classical128` RBR target) and `GF(2^256)` (`ℓ = 32`) at `≤ 241` bits (`< 256b` `Qrom128` floor). -/
theorem narrow_field_single_coin_batch_floor (fieldBits numVars : Nat) :
    (singleCoinBatchErr fieldBits 1024 numVars).num =
      1023 * (indepCoinBatchErr fieldBits numVars).num ∧
    secBits (singleCoinBatchErr 192 1024 32) ≤ 177 ∧
    secBits (singleCoinBatchErr 192 1024 32) + 10 ≤ secBits (indepCoinBatchErr 192 32) ∧
    secBits (singleCoinBatchErr 256 1024 32) ≤ 241 := by
  refine ⟨rfl, by decide, by decide, by decide⟩

/-! ## 7. `[DKT26]` Linear-`n` Johnson WHIR, `LiftWHIR` (`m = 8`), & `ChaiFan` Refutation -/

/-- `[DKT26]` Theorem 5.12 linear-`n` Johnson correlated-agreement error:
`8 · n · (m + 1/2)³ / (3 · ρ_- · |𝔽|) = n · (2m + 1)³ · ρ_-.den / (3 · ρ_-.num · 2^{fieldBits})`. -/
@[expose] def dkt26JohnsonErr (codeN jbrM : Nat) (rhoMinus : ExactRat) (hRhoNum : 0 < rhoMinus.num)
    (fieldBits : Nat) : ExactRat :=
  let oddCube := Nat.pow (2 * jbrM + 1) 3
  ⟨codeN * oddCube * rhoMinus.den,
   3 * rhoMinus.num * Nat.pow 2 fieldBits,
   Nat.mul_pos (Nat.mul_pos (by decide) hRhoNum) (Nat.pow_pos (by decide))⟩

/-- Concrete WHIR profile under `[DKT26]` proven Johnson decoding. -/
structure WhirParams where
  fieldBits     : Nat
  codeLogN      : Nat
  rateInv       : Nat
  rateInvGt1    : 1 < rateInv := by decide
  sqrtRateUB    : ExactRat
  eta           : ExactRat
  jbrM          : Nat
  queries       : Nat
  powBits       : Nat
  deriving Repr

/-- Conservative WHIR `[DKT26]` proximity-gap error at `n = 2^{codeLogN}` and `ρ_- = 1 / rateInv`. -/
@[expose] def whirDkt26Err (p : WhirParams) : ExactRat :=
  let rhoMinus : ExactRat := ⟨1, p.rateInv, Nat.lt_trans Nat.zero_lt_one p.rateInvGt1⟩
  dkt26JohnsonErr (Nat.pow 2 p.codeLogN) p.jbrM rhoMinus Nat.zero_lt_one p.fieldBits

/-- Conservative Johnson per-query factor `1 - δ_LB = sqrtRateUB + η`. -/
@[expose] def whirQueryFactor (p : WhirParams) : ExactRat :=
  p.sqrtRateUB.add p.eta

/-- WHIR query-phase error `(sqrtRateUB + η)^queries / 2^{powBits}` (classical ROM PoW credit). -/
@[expose] def whirQueryErr (p : WhirParams) : ExactRat :=
  applyClassicalGrind ((whirQueryFactor p).pow p.queries) p.powBits

/-- WHIR QROM query-phase error `(sqrtRateUB + η)^queries / 2^{⌊powBits / 2⌋}` (Grover half-credit). -/
@[expose] def whirQueryErrQrom (p : WhirParams) : ExactRat :=
  applyQromGrind ((whirQueryFactor p).pow p.queries) p.powBits

/-- Combined `[DKT26]` Johnson WHIR RBR error (`ε_DKT26 + ε_query`, classical ROM PoW credit). -/
@[expose] def whirTotalErr (p : WhirParams) : ExactRat :=
  (whirDkt26Err p).add (whirQueryErr p)

/-- Combined `[DKT26]` Johnson WHIR QROM RBR error (`ε_DKT26 + ε_query_qrom`, Grover half-credit). -/
@[expose] def whirTotalErrQrom (p : WhirParams) : ExactRat :=
  (whirDkt26Err p).add (whirQueryErrQrom p)

/-- SEAL-parity EVM `Johnson106` WHIR profile (`rate = 1/16`, `√ρ = 1/4`, `η = 1/200`, `m = 25`,
`43` queries, `22b` PoW over `GF(2^192)`). -/
@[expose] def whirEvmJohnson106 : WhirParams where
  fieldBits  := 192
  codeLogN   := 20
  rateInv    := 16
  sqrtRateUB := ExactRat.mkPos 1 4
  eta        := ExactRat.mkPos 1 200
  jbrM       := 25
  queries    := 43
  powBits    := 22

/-- EVM `Johnson128` WHIR profile (`rate = 1/16`, `√ρ = 1/4`, `η = 1/200`, `m = 25`,
`54` queries, `22b` PoW over `GF(2^192)`). -/
@[expose] def whirEvmJohnson128 : WhirParams where
  fieldBits  := 192
  codeLogN   := 20
  rateInv    := 16
  sqrtRateUB := ExactRat.mkPos 1 4
  eta        := ExactRat.mkPos 1 200
  jbrM       := 25
  queries    := 54
  powBits    := 22

/-- **SEAL-Parity EVM `Johnson106` Clearance (`whir_evm_johnson106_clears_106b`):**
Proves `43` queries + `22b` PoW clears `≥ 106` bits RBR under `[DKT26]` linear-`n` Johnson bounds. -/
theorem whir_evm_johnson106_clears_106b :
    whirEvmJohnson106.queries = 43 ∧
    whirEvmJohnson106.powBits = 22 ∧
    106 ≤ secBits (whirTotalErr whirEvmJohnson106) := by
  decide

/-- **EVM `Johnson128` Clearance (`whir_evm_johnson128_clears_128b`):**
Proves `54` queries + `22b` PoW clears `≥ 128` bits RBR under `[DKT26]` linear-`n` Johnson bounds. -/
theorem whir_evm_johnson128_clears_128b :
    128 ≤ secBits (whirTotalErr whirEvmJohnson128) := by
  decide

/-- `LiftWHIR` (`ePrint 2026/1561`) `m`-row DEEP pre-lift parameters over a `[DKT26]` Johnson oracle. -/
structure LiftWhirParams where
  mLift       : Nat
  logK        : Nat
  rateInv     : Nat
  rateInvGt1  : 1 < rateInv := by decide
  fieldBits   : Nat
  sqrtRateUB  : ExactRat
  eta         : ExactRat
  listBoundB  : Nat
  jbrM        : Nat
  queries     : Nat
  powBits     : Nat
  fieldGtDom  : Nat.pow 2 logK * rateInv < Nat.pow 2 fieldBits := by decide
  deriving Repr

/-- `LiftWHIR` Lemma A.7 charges pairwise collisions on the OOD domain
and the linear row-selection test over the full field. -/
@[expose] def liftWhirDeepPinningErr (p : LiftWhirParams) : ExactRat :=
  let k := Nat.pow 2 p.logK
  let domN := k * p.rateInv
  let pairs := (p.listBoundB * (p.listBoundB - 1)) / 2
  let ood : ExactRat := ⟨pairs * (k - 1), Nat.pow 2 p.fieldBits - domN, Nat.sub_pos_of_lt p.fieldGtDom⟩
  ood.add ⟨p.listBoundB, 2 ^ p.fieldBits, Nat.pow_pos (by decide)⟩

theorem liftWhirDeepPinningErr_includes_batching_term (p : LiftWhirParams) :
    ExactRat.le ⟨p.listBoundB, 2 ^ p.fieldBits, Nat.pow_pos (by decide)⟩ (liftWhirDeepPinningErr p) :=
  ExactRat.le_add_right _ _

/-- A.9 also charges A.5 constraint batching and the folded evaluation.
Together with A.7 the full-field numerator is 2B + 1. -/
@[expose] def liftWhirOuterErr (p : LiftWhirParams) : ExactRat :=
  (liftWhirDeepPinningErr p).add ⟨p.listBoundB + 1, 2 ^ p.fieldBits, Nat.pow_pos (by decide)⟩

/-- Combined `LiftWHIR` RBR error (classical ROM PoW credit): outer tests + `[DKT26]` + query error. -/
@[expose] def liftWhirTotalErr (p : LiftWhirParams) : ExactRat :=
  let domN := Nat.pow 2 p.logK * p.rateInv
  let rhoMinus : ExactRat := ⟨1, p.rateInv, Nat.lt_trans Nat.zero_lt_one p.rateInvGt1⟩
  let dktErr := dkt26JohnsonErr domN p.jbrM rhoMinus Nat.zero_lt_one p.fieldBits
  let qErr := applyClassicalGrind ((p.sqrtRateUB.add p.eta).pow p.queries) p.powBits
  (liftWhirOuterErr p).add (dktErr.add qErr)

/-- Combined `LiftWHIR` QROM RBR error (Grover `⌊powBits / 2⌋` PoW credit): outer tests + `[DKT26]` + query error. -/
@[expose] def liftWhirTotalErrQrom (p : LiftWhirParams) : ExactRat :=
  let domN := Nat.pow 2 p.logK * p.rateInv
  let rhoMinus : ExactRat := ⟨1, p.rateInv, Nat.lt_trans Nat.zero_lt_one p.rateInvGt1⟩
  let dktErr := dkt26JohnsonErr domN p.jbrM rhoMinus Nat.zero_lt_one p.fieldBits
  let qErr := applyQromGrind ((p.sqrtRateUB.add p.eta).pow p.queries) p.powBits
  (liftWhirOuterErr p).add (dktErr.add qErr)

/-- `LiftWHIR` `m = 8` profile over `GF(2^192)` (`n = 2^20 = 8 · 2^17`, rate `1/4`, `q = 114`, `20b` PoW). -/
@[expose] def liftWhirM8Gf192 : LiftWhirParams where
  mLift      := 8
  logK       := 17
  rateInv    := 4
  fieldBits  := 192
  sqrtRateUB := ExactRat.mkPos 1 2
  eta        := ExactRat.mkPos 1 64
  listBoundB := 64
  jbrM       := 16
  queries    := 114
  powBits    := 20

/-- `LiftWHIR` `m = 8` QROM profile over `GF(2^320)` updated for Grover half-credit
(`n = 2^20 = 8 · 2^17`, rate `1/4`, `q = 266` Johnson queries, `22b` PoW = `11b` Grover credit). -/
@[expose] def liftWhirM8Gf320Qrom : LiftWhirParams where
  mLift      := 8
  logK       := 17
  rateInv    := 4
  fieldBits  := 320
  sqrtRateUB := ExactRat.mkPos 1 2
  eta        := ExactRat.mkPos 1 64
  listBoundB := 64
  jbrM       := 16
  queries    := 266
  powBits    := 22

/-- **`LiftWHIR` `m = 8` DEEP List-Pinning Soundness under Grover Half-Credit (`liftWhir_m8_johnson_sound_bits`):**
Proves `≥ 128` bits classical RBR over `GF(2^192)` and `≥ 265` bits Grover-corrected RBR
(`≥ 128` bits `[CDHZ25]` QROM with 384-bit digests) over `GF(2^320)` at `q = 266` Johnson queries. -/
theorem liftWhir_m8_johnson_sound_bits :
    liftWhirM8Gf192.mLift = 8 ∧
    128 ≤ secBits (liftWhirTotalErr liftWhirM8Gf192) ∧
    265 ≤ secBits (liftWhirTotalErrQrom liftWhirM8Gf320Qrom) ∧
    128 ≤ secBits (cdhz25QromTotalErr 384 64 (liftWhirTotalErrQrom liftWhirM8Gf320Qrom)) := by
  have h192 : 128 ≤ secBits (liftWhirTotalErr liftWhirM8Gf192) := by decide
  have h320 : 265 ≤ secBits (liftWhirTotalErrQrom liftWhirM8Gf320Qrom) := by decide
  exact ⟨rfl, h192, h320, (digest384_qrom_q64_clears_128b _ h320).1⟩

/-! ## 7b. Standardized 2-Lane `GF(2^192)^2` (`Qrom128`), `GentleWHIR` (`m0=1, k=4, d=3`), & `Akita + Whiteout` -/

/-- 2-Lane `GF(2^192)^2` (`384`-bit challenge pair, `12 CLMUL`s) `Qrom128` Johnson profile
(`q = 266`, `22b` PoW = `11b` Grover half-credit, `rate = 1/4`, `jbrM = 16`), retiring 40-byte
`GF(2^320)` (`Ext5`) while delivering `> 370b` algebraic challenge-pair RBR. -/
@[expose] def auroraGf192x2Qrom128 : WhirParams where
  fieldBits  := 384
  codeLogN   := 20
  rateInv    := 4
  sqrtRateUB := ExactRat.mkPos 1 2
  eta        := ExactRat.mkPos 1 64
  jbrM       := 16
  queries    := 266
  powBits    := 22

/-- Algebraic sumcheck/folding challenge-pair error `numVars * deg / 2^384` for 2-lane `GF(2^192)^2`. -/
@[expose] def gf192x2AlgebraicRbrErr (numVars deg : Nat) : ExactRat :=
  ⟨numVars * deg, Nat.pow 2 384, Nat.pow_pos (by decide)⟩

/-- **2-Lane `GF(2^192)^2` `Qrom128` Clearance (`aurora_gf192x2_qrom128_retires_gf320`):**
Proves that the 2-lane `GF(2^192)^2` (`384`-bit, `12 CLMUL`) challenge pair delivers `> 370` bits
of algebraic challenge RBR (`377b` at `28` vars, deg `3`), clears `≥ 265` bits Grover-corrected
Johnson RBR at `q = 266, powBits = 22`, and clears `≥ 128` bits `[CDHZ25]` QROM at `Q = 2^64` with
384-bit `Digest48` — retiring 40-byte `GF(2^320)` (`Ext5`). -/
theorem aurora_gf192x2_qrom128_retires_gf320 :
    370 < secBits (gf192x2AlgebraicRbrErr 28 3) ∧
    265 ≤ secBits (whirTotalErrQrom auroraGf192x2Qrom128) ∧
    128 ≤ secBits (cdhz25QromTotalErr 384 64 (whirTotalErrQrom auroraGf192x2Qrom128)) := by
  have hAlg : 371 ≤ secBits (gf192x2AlgebraicRbrErr 28 3) :=
    (pos_le_secBits_iff _ 371 (by decide) (by decide)).mpr (by decide)
  have hRbr : 265 ≤ secBits (whirTotalErrQrom auroraGf192x2Qrom128) :=
    (pos_le_secBits_iff _ 265 (by decide) (by decide)).mpr (by decide)
  exact ⟨hAlg, hRbr, (digest384_qrom_q64_clears_128b _ hRbr).1⟩

/-- `GentleWHIR` (`m0 = 1, k = 4, d = 3`) profile parameters pairing schedule `(m0, kStep, dStep)`
with its `[DKT26]` Johnson WHIR query schedule. -/
structure GentleWhirParams where
  m0    : Nat
  kStep : Nat
  dStep : Nat
  whir  : WhirParams
  deriving Repr

/-- Canonical `GentleWHIR` (`m0 = 1, k = 4, d = 3`) profile over `GF(2^192)` (`rate = 1/16`,
`q = 60` queries, `22b` PoW = `11b` Grover half-credit). -/
@[expose] def gentleWhirM1K4D3Gf192 : GentleWhirParams where
  m0    := 1
  kStep := 4
  dStep := 3
  whir  :=
    { fieldBits  := 192
      codeLogN   := 20
      rateInv    := 16
      sqrtRateUB := ExactRat.mkPos 1 4
      eta        := ExactRat.mkPos 1 200
      jbrM       := 25
      queries    := 60
      powBits    := 22 }

/-- **`GentleWHIR` (`m0 = 1, k = 4, d = 3`) Security Clearance (`gentleWhir_m1_k4_d3_clears_128b`):**
Proves `m0 = 1, kStep = 4, dStep = 3` clears `≥ 128` bits RBR both classically and under Grover
half-credit (`powBits / 2 = 11`). -/
theorem gentleWhir_m1_k4_d3_clears_128b :
    gentleWhirM1K4D3Gf192.m0 = 1 ∧
    gentleWhirM1K4D3Gf192.kStep = 4 ∧
    gentleWhirM1K4D3Gf192.dStep = 3 ∧
    128 ≤ secBits (whirTotalErr gentleWhirM1K4D3Gf192.whir) ∧
    128 ≤ secBits (whirTotalErrQrom gentleWhirM1K4D3Gf192.whir) := by
  decide

/-- Lattice `Akita + Whiteout` extension-challenge folding profile parameters (`ext256` / `ext512`,
`κ ≥ 2` Module-SIS rank). -/
structure AkitaWhiteoutParams where
  challengeBits : Nat
  numVars       : Nat
  maxDegree     : Nat
  rankKappa     : Nat
  ringDimD      : Nat
  deriving DecidableEq, Repr

/-- Algebraic sumcheck/folding error `numVars * maxDegree / 2^{challengeBits}` for `Akita + Whiteout`. -/
@[expose] def akitaWhiteoutAlgebraicErr (p : AkitaWhiteoutParams) : ExactRat :=
  ⟨p.numVars * p.maxDegree, Nat.pow 2 p.challengeBits, Nat.pow_pos (by decide)⟩

/-- `Akita + Whiteout` `ext256` `Everyday80` profile (`256`-bit extension challenge, `28` vars, `κ = 4`). -/
@[expose] def akitaWhiteoutExt256Everyday80 : AkitaWhiteoutParams where
  challengeBits := 256
  numVars       := 28
  maxDegree     := 4
  rankKappa     := 4
  ringDimD      := 256

/-- `Akita + Whiteout` `ext512` `Standard128` profile (`512`-bit extension challenge, `34` vars, `κ = 6`,
`d * κ = 1536 ≥ 1336` Micciancio–Regev `Standard128` floor). -/
@[expose] def akitaWhiteoutExt512Standard128 : AkitaWhiteoutParams where
  challengeBits := 512
  numVars       := 34
  maxDegree     := 4
  rankKappa     := 6
  ringDimD      := 256

set_option maxRecDepth 2048 in
/-- **`Akita + Whiteout` `ext256` (`Everyday80`) & `ext512` (`Standard128`) Clearance (`akitaWhiteout_ext256_ext512_sound_bits`):**
Proves `ext256` clears `≥ 160b` RBR and `≥ 80b` ROM (`Q_RO = 2^64`), and `ext512` clears
`≥ 265b` RBR, `≥ 128b` ROM (`Q_RO = 2^64`), and `d * κ ≥ 1336` for `Standard128`. -/
theorem akitaWhiteout_ext256_ext512_sound_bits :
    160 ≤ secBits (akitaWhiteoutAlgebraicErr akitaWhiteoutExt256Everyday80) ∧
    80 ≤ secBits (romErr (akitaWhiteoutAlgebraicErr akitaWhiteoutExt256Everyday80) 64) ∧
    265 ≤ secBits (akitaWhiteoutAlgebraicErr akitaWhiteoutExt512Standard128) ∧
    128 ≤ secBits (romErr (akitaWhiteoutAlgebraicErr akitaWhiteoutExt512Standard128) 64) ∧
    1336 ≤ akitaWhiteoutExt512Standard128.ringDimD * akitaWhiteoutExt512Standard128.rankKappa := by
  refine ⟨(pos_le_secBits_iff _ 160 (by decide) (by decide)).mpr (by decide),
          (pos_le_secBits_iff _ 80 (by decide) (by decide)).mpr (by decide),
          (pos_le_secBits_iff _ 265 (by decide) (by decide)).mpr (by decide),
          (pos_le_secBits_iff _ 128 (by decide) (by decide)).mpr (by decide),
          by decide⟩

/-- `ChaiFan` (`ePrint 2026/858`) per-query factor `1 - δ/2` at admissible distance
`δ = (1 - 1/rateInv) · (1 - 1/slackDen)`. -/
@[expose] def chaiFanQueryFactor (rateInv slackDen : Nat)
    (hRate : 1 < rateInv) (hSlack : 1 < slackDen) : ExactRat :=
  let num := 2 * rateInv * slackDen - (rateInv - 1) * (slackDen - 1)
  let den := 2 * rateInv * slackDen
  ⟨num, den, Nat.mul_pos (Nat.mul_pos (by decide) (Nat.lt_trans Nat.zero_lt_one hRate))
                         (Nat.lt_trans Nat.zero_lt_one hSlack)⟩

/-- Universal domination lemma: for every rate `1 / rateInv` (`rateInv > 1`), every slack
`slackDen > 1`, and every query count `q ≥ 1`, Unique Decoding has strictly smaller per-query
error than `ChaiFan`, hence `secBits(ChaiFan^q) ≤ secBits(UDR^q)`. -/
theorem chaiFan_strictly_worse_than_udr_universal
    (rateInv slackDen queries : Nat)
    (hRate : 1 < rateInv) (hSlack : 1 < slackDen) (hq : 0 < queries) :
    (udrQueryFactor rateInv hRate).lt (chaiFanQueryFactor rateInv slackDen hRate hSlack) ∧
    secBits ((chaiFanQueryFactor rateInv slackDen hRate hSlack).pow queries) ≤
      secBits ((udrQueryFactor rateInv hRate).pow queries) := by
  have hFactor : (udrQueryFactor rateInv hRate).lt (chaiFanQueryFactor rateInv slackDen hRate hSlack) := by
    unfold ExactRat.lt udrQueryFactor chaiFanQueryFactor
    simp only []
    have h1 : (rateInv - 1) * (slackDen - 1) < (rateInv - 1) * slackDen :=
      Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one hSlack) Nat.zero_lt_one)
        (Nat.sub_pos_of_lt hRate)
    have hadd : (rateInv + 1) + (rateInv - 1) = 2 * rateInv := by
      have hge1 : 1 ≤ rateInv := Nat.le_of_lt hRate
      calc (rateInv + 1) + (rateInv - 1)
          = rateInv + (1 + (rateInv - 1)) := Nat.add_assoc _ _ _
        _ = rateInv + ((rateInv - 1) + 1) := by rw [Nat.add_comm 1 (rateInv - 1)]
        _ = rateInv + rateInv := by rw [Nat.sub_add_cancel hge1]
        _ = 2 * rateInv := by rw [Nat.two_mul]
    have hdiff : (rateInv + 1) * slackDen + (rateInv - 1) * slackDen = 2 * rateInv * slackDen := by
      rw [← Nat.add_mul, hadd]
    have hnum : (rateInv + 1) * slackDen < 2 * rateInv * slackDen - (rateInv - 1) * (slackDen - 1) := by
      apply Nat.lt_sub_of_add_lt
      rw [← hdiff]
      exact Nat.add_lt_add_left h1 _
    have hpos : 0 < 2 * rateInv := Nat.mul_pos (by decide) (Nat.lt_trans Nat.zero_lt_one hRate)
    have hmul := Nat.mul_lt_mul_of_pos_left hnum hpos
    have hl : (rateInv + 1) * (2 * rateInv * slackDen) = (2 * rateInv) * ((rateInv + 1) * slackDen) := by
      rw [Nat.mul_comm (rateInv + 1) (2 * rateInv * slackDen), Nat.mul_assoc,
          Nat.mul_comm slackDen (rateInv + 1), ← Nat.mul_assoc]
    have hr : (2 * rateInv * slackDen - (rateInv - 1) * (slackDen - 1)) * (2 * rateInv) =
              (2 * rateInv) * (2 * rateInv * slackDen - (rateInv - 1) * (slackDen - 1)) :=
      Nat.mul_comm _ _
    rw [hl, hr]
    exact hmul
  have hPow := ExactRat.pow_lt_pow hFactor queries hq
  exact ⟨hFactor, secBits_mono (ExactRat.le_of_lt hPow)⟩

/-- **`ChaiFan` Dominated by Unique Decoding (`chaifan_dominated_by_unique_decoding`):**
Proves across rates `ρ = 1/4` and `ρ = 1/2` that `ChaiFan` achieves `≤` security bits of Unique
Decoding at **every** query count `q ≥ 1` (requiring `≥` queries for every target), and concretely
witnesses strict inferiority at `128b` (`q = 309` at `ρ = 1/2`, `q = 189` at `ρ = 1/4` with
`δ = (1 - ρ)(1 - 2^{-8})`). -/
theorem chaifan_dominated_by_unique_decoding (queries : Nat) (hq : 0 < queries) :
    secBits ((chaiFanQueryFactor 4 256 (by decide) (by decide)).pow queries) ≤
      secBits ((udrQueryFactor 4 (by decide)).pow queries) ∧
    secBits ((chaiFanQueryFactor 2 256 (by decide) (by decide)).pow queries) ≤
      secBits ((udrQueryFactor 2 (by decide)).pow queries) ∧
    (128 ≤ secBits ((udrQueryFactor 2 (by decide)).pow 309) ∧
      secBits ((chaiFanQueryFactor 2 256 (by decide) (by decide)).pow 309) < 128) ∧
    (128 ≤ secBits ((udrQueryFactor 4 (by decide)).pow 189) ∧
      secBits ((chaiFanQueryFactor 4 256 (by decide) (by decide)).pow 189) < 128) := by
  refine ⟨(chaiFan_strictly_worse_than_udr_universal 4 256 queries (by decide) (by decide) hq).2,
          (chaiFan_strictly_worse_than_udr_universal 2 256 queries (by decide) (by decide) hq).2,
          ⟨by decide, by decide⟩,
          ⟨by decide, by decide⟩⟩

/-! ## 8. Theorem-Backed Catalog & Pure Constructive JSON Export (`catalogToJsonString`) -/

/-- One verified security profile row exported into `build/auroradoc/lean_env.json`. -/
structure ProfileRow where
  id          : String
  scheme      : String
  field       : String
  codeLogN    : Nat
  rateInv     : Nat
  queries     : Nat
  powBits     : Nat
  digestBits  : Nat
  qromLogQ    : Nat
  rbrBits     : Nat
  romBits     : Nat
  qromBits    : Nat
  theoremName : String
  verdict     : String
  deriving DecidableEq, Repr, Inhabited

/-- Conservative BCS schedule budget for these profiles. Allow two rounds per
binary level, a separate round per query even when sent together, and four
extra rounds for commitment, OOD sampling, batching and final opening.
A concrete transcript must fit the budget to use the advertised estimate. -/
@[expose] def ProfileRow.bcsRoundBudget (r : ProfileRow) : Nat :=
  2 * r.codeLogN + r.queries + 4

/-- Both side conditions of the 340 prefactor must hold to report QROM bits. -/
@[expose] def ProfileRow.guardQrom (r : ProfileRow) : ProfileRow :=
  if cdhz25RoundsAdmissible r.bcsRoundBudget && decide (24 ≤ r.qromLogQ) then r
  else { r with qromBits := 0 }

/-- Master list of 19 theorem-backed profile rows (all bit counts computed directly by `secBits`,
with Grover `⌊powBits / 2⌋` PoW half-credit enforced on every QROM entry). -/
@[expose] def verifiedCatalog : List ProfileRow :=
  let bf128Err     := baseFoldTotalErr binius64Gf128CeilingProfile
  let bf128Qrom    := baseFoldTotalErrQrom binius64Gf128CeilingProfile
  let bf192Err     := baseFoldTotalErr auroraGf192Everyday80
  let bf192Qrom    := baseFoldTotalErrQrom auroraGf192Everyday80
  let bf192JQrom   := baseFoldJohnsonTotalErrQrom auroraGf192Everyday80Johnson
  let bf256Err     := baseFoldTotalErr auroraGf256Classical128
  let bf256Qrom    := baseFoldTotalErrQrom auroraGf256Classical128
  let bf320Err     := baseFoldTotalErr auroraGf320Qrom128
  let bf320Qrom    := baseFoldTotalErrQrom auroraGf320Qrom128
  let gf192x2Err   := whirTotalErr auroraGf192x2Qrom128
  let gf192x2Qrom  := whirTotalErrQrom auroraGf192x2Qrom128
  let gw192Err     := whirTotalErr gentleWhirM1K4D3Gf192.whir
  let gw192Qrom    := whirTotalErrQrom gentleWhirM1K4D3Gf192.whir
  let ak256Err     := akitaWhiteoutAlgebraicErr akitaWhiteoutExt256Everyday80
  let ak512Err     := akitaWhiteoutAlgebraicErr akitaWhiteoutExt512Standard128
  let batch192     := singleCoinBatchErr 192 1024 32
  let w106Err      := whirTotalErr whirEvmJohnson106
  let w106Qrom     := whirTotalErrQrom whirEvmJohnson106
  let w128Err      := whirTotalErr whirEvmJohnson128
  let w128Qrom     := whirTotalErrQrom whirEvmJohnson128
  let lw192Err     := liftWhirTotalErr liftWhirM8Gf192
  let lw192Qrom    := liftWhirTotalErrQrom liftWhirM8Gf192
  let lw320Err     := liftWhirTotalErr liftWhirM8Gf320Qrom
  let lw320Qrom    := liftWhirTotalErrQrom liftWhirM8Gf320Qrom
  let cfHalfErr    := (chaiFanQueryFactor 2 256 (by decide) (by decide)).pow 309
  let k256Err      := cdhz25QromTotalErr 256 64 bf320Qrom
  let d384Err      := cdhz25QromTotalErr 384 64 bf320Qrom
  let rows : List ProfileRow := [
    { id          := "binius64_gf128_udr_ceiling"
      scheme      := "Binary BaseFold UDR ([DP24]/[CWYZ26])"
      field       := "GF(2^128)"
      codeLogN    := 28
      rateInv     := 4
      queries     := 200
      powBits     := 0
      digestBits  := 256
      qromLogQ    := 64
      rbrBits     := secBits bf128Err
      romBits     := secBits (romErr bf128Err 30)
      qromBits    := secBits (cdhz25QromTotalErr 256 64 bf128Qrom)
      theoremName := "Aurora.Proof.Soundcalc.binius64_gf128_udr_capped_at_100b"
      verdict     := "REJECTED_FOLD_CEILING" }
  , { id          := "aurora_basefold_gf192_everyday80"
      scheme      := "Binary BaseFold UDR ([CWYZ26], Grover pow/2)"
      field       := "GF(2^192) Ext3"
      codeLogN    := 23
      rateInv     := 4
      queries     := 237
      powBits     := 20
      digestBits  := 256
      qromLogQ    := 40
      rbrBits     := secBits bf192Qrom
      romBits     := secBits (romErr bf192Err 64)
      qromBits    := secBits (cdhz25QromTotalErr 256 40 bf192Qrom)
      theoremName := "Aurora.Proof.Soundcalc.aurora_gf192_clears_everyday80"
      verdict     := "PASS_EVERYDAY80" }
  , { id          := "aurora_basefold_gf192_everyday80_johnson"
      scheme      := "Binary BaseFold Johnson ([DKT26]/[CWYZ26], Grover pow/2)"
      field       := "GF(2^192) Ext3"
      codeLogN    := 23
      rateInv     := 4
      queries     := 168
      powBits     := 20
      digestBits  := 256
      qromLogQ    := 40
      rbrBits     := secBits bf192JQrom
      romBits     := secBits (romErr bf192JQrom 64)
      qromBits    := secBits (cdhz25QromTotalErr 256 40 bf192JQrom)
      theoremName := "Aurora.Proof.Soundcalc.aurora_gf192_clears_everyday80"
      verdict     := "PASS_EVERYDAY80_JOHNSON" }
  , { id          := "aurora_gf192x2_qrom128_johnson"
      scheme      := "2-Lane GF(2^192)^2 Johnson QROM128 (12 CLMUL, Grover pow/2)"
      field       := "GF(2^192)^2 (384b Pair)"
      codeLogN    := 20
      rateInv     := 4
      queries     := 266
      powBits     := 22
      digestBits  := 384
      qromLogQ    := 64
      rbrBits     := secBits gf192x2Qrom
      romBits     := secBits (romErr gf192x2Err 64)
      qromBits    := secBits (cdhz25QromTotalErr 384 64 gf192x2Qrom)
      theoremName := "Aurora.Proof.Soundcalc.aurora_gf192x2_qrom128_retires_gf320"
      verdict     := "PASS_QROM128_GF192X2" }
  , { id          := "aurora_gf256_artin_schreier_classical128"
      scheme      := "Artin-Schreier GF(2^256) BaseFold UDR (0-Const-CLMUL)"
      field       := "GF(2^256) Artin-Schreier"
      codeLogN    := 28
      rateInv     := 4
      queries     := 264
      powBits     := 20
      digestBits  := 256
      qromLogQ    := 40
      rbrBits     := secBits bf256Err
      romBits     := secBits (romErr bf256Err 64)
      qromBits    := secBits (cdhz25QromTotalErr 256 40 bf256Qrom)
      theoremName := "Aurora.Proof.Soundcalc.aurora_gf256_clears_classical128"
      verdict     := "PASS_CLASSICAL128" }
  , { id          := "aurora_basefold_gf320_qrom128"
      scheme      := "Binary BaseFold UDR ([CWYZ26], Grover pow/2, legacy Ext5)"
      field       := "GF(2^320) Ext5"
      codeLogN    := 28
      rateInv     := 4
      queries     := 384
      powBits     := 20
      digestBits  := 384
      qromLogQ    := 64
      rbrBits     := secBits bf320Qrom
      romBits     := secBits (romErr bf320Err 64)
      qromBits    := secBits d384Err
      theoremName := "Aurora.Proof.Soundcalc.aurora_gf320_clears_qrom128"
      verdict     := "PASS_QROM128" }
  , { id          := "gentlewhir_m1_k4_d3_gf192"
      scheme      := "GentleWHIR (m0=1, k=4, d=3, [DKT26], Grover pow/2)"
      field       := "GF(2^192) Ext3"
      codeLogN    := 20
      rateInv     := 16
      queries     := 60
      powBits     := 22
      digestBits  := 256
      qromLogQ    := 40
      rbrBits     := secBits gw192Qrom
      romBits     := secBits (romErr gw192Err 30)
      qromBits    := secBits (cdhz25QromTotalErr 256 40 gw192Qrom)
      theoremName := "Aurora.Proof.Soundcalc.gentleWhir_m1_k4_d3_clears_128b"
      verdict     := "PASS_GENTLEWHIR128" }
  , { id          := "akita_whiteout_ext256_everyday80"
      scheme      := "Akita + Whiteout Module-SIS (kappa=4, ext256)"
      field       := "Ext256 (Module-SIS)"
      codeLogN    := 28
      rateInv     := 2
      queries     := 0
      powBits     := 0
      digestBits  := 256
      qromLogQ    := 40
      rbrBits     := secBits ak256Err
      romBits     := secBits (romErr ak256Err 64)
      qromBits    := 0
      theoremName := "Aurora.Proof.Soundcalc.akitaWhiteout_ext256_ext512_sound_bits"
      verdict     := "PASS_AKITA_EVERYDAY80" }
  , { id          := "akita_whiteout_ext512_standard128"
      scheme      := "Akita + Whiteout Module-SIS (kappa=6, d*k=1536, ext512)"
      field       := "Ext512 (Module-SIS)"
      codeLogN    := 34
      rateInv     := 2
      queries     := 0
      powBits     := 0
      digestBits  := 384
      qromLogQ    := 64
      rbrBits     := secBits ak512Err
      romBits     := secBits (romErr ak512Err 64)
      qromBits    := 0
      theoremName := "Aurora.Proof.Soundcalc.akitaWhiteout_ext256_ext512_sound_bits"
      verdict     := "PASS_AKITA_STANDARD128" }
  , { id          := "narrow_gf192_single_coin_1024"
      scheme      := "Single-Coin Powers Claim Batch (K=1024)"
      field       := "GF(2^192) Ext3"
      codeLogN    := 32
      rateInv     := 4
      queries     := 0
      powBits     := 0
      digestBits  := 256
      qromLogQ    := 64
      rbrBits     := secBits batch192
      romBits     := secBits (romErr batch192 64)
      qromBits    := secBits (cdhz25QromTotalErr 256 64 batch192)
      theoremName := "Aurora.Proof.Soundcalc.narrow_field_single_coin_batch_floor"
      verdict     := "REJECTED_BATCH_FLOOR" }
  , { id          := "whir_evm_johnson106_seal"
      scheme      := "WHIR [DKT26] Linear-n Johnson (SEAL Parity)"
      field       := "GF(2^192) Ext3"
      codeLogN    := 20
      rateInv     := 16
      queries     := 43
      powBits     := 22
      digestBits  := 256
      qromLogQ    := 40
      rbrBits     := secBits w106Err
      romBits     := secBits (romErr w106Err 30)
      qromBits    := secBits (cdhz25QromTotalErr 256 40 w106Qrom)
      theoremName := "Aurora.Proof.Soundcalc.whir_evm_johnson106_clears_106b"
      verdict     := "PASS_SEAL106" }
  , { id          := "whir_evm_johnson128"
      scheme      := "WHIR [DKT26] Linear-n Johnson"
      field       := "GF(2^192) Ext3"
      codeLogN    := 20
      rateInv     := 16
      queries     := 54
      powBits     := 22
      digestBits  := 256
      qromLogQ    := 40
      rbrBits     := secBits w128Err
      romBits     := secBits (romErr w128Err 30)
      qromBits    := secBits (cdhz25QromTotalErr 256 40 w128Qrom)
      theoremName := "Aurora.Proof.Soundcalc.whir_evm_johnson128_clears_128b"
      verdict     := "PASS_JOHNSON128" }
  , { id          := "liftwhir_m8_gf192_johnson128"
      scheme      := "LiftWHIR (m=8 DEEP Pre-Lift, [DKT26])"
      field       := "GF(2^192) Ext3"
      codeLogN    := 20
      rateInv     := 4
      queries     := 114
      powBits     := 20
      digestBits  := 256
      qromLogQ    := 40
      rbrBits     := secBits lw192Err
      romBits     := secBits (romErr lw192Err 30)
      qromBits    := secBits (cdhz25QromTotalErr 256 40 lw192Qrom)
      theoremName := "Aurora.Proof.Soundcalc.liftWhir_m8_johnson_sound_bits"
      verdict     := "PASS_LIFTWHIR128" }
  , { id          := "liftwhir_m8_gf320_qrom128"
      scheme      := "LiftWHIR (m=8 DEEP Pre-Lift, [DKT26], Grover pow/2)"
      field       := "GF(2^320) Ext5"
      codeLogN    := 20
      rateInv     := 4
      queries     := 266
      powBits     := 22
      digestBits  := 384
      qromLogQ    := 64
      rbrBits     := secBits lw320Qrom
      romBits     := secBits (romErr lw320Err 64)
      qromBits    := secBits (cdhz25QromTotalErr 384 64 lw320Qrom)
      theoremName := "Aurora.Proof.Soundcalc.liftWhir_m8_johnson_sound_bits"
      verdict     := "PASS_LIFTWHIR_QROM128" }
  , { id          := "chaifan_rate_half_dominated"
      scheme      := "ChaiFan (2026/858) vs Unique Decoding"
      field       := "Rate 1/2 Query Term"
      codeLogN    := 20
      rateInv     := 2
      queries     := 309
      powBits     := 0
      digestBits  := 256
      qromLogQ    := 64
      rbrBits     := secBits cfHalfErr
      romBits     := secBits (romErr cfHalfErr 30)
      qromBits    := 0
      theoremName := "Aurora.Proof.Soundcalc.chaifan_dominated_by_unique_decoding"
      verdict     := "REJECTED_DOMINATED_BY_UDR" }
  , { id          := "keccak256_qrom_q64_cliff"
      scheme      := "Salted-Merkle QROM ([CDHZ25], 256b Digest)"
      field       := "GF(2^320) Ext5"
      codeLogN    := 28
      rateInv     := 4
      queries     := 384
      powBits     := 20
      digestBits  := 256
      qromLogQ    := 64
      rbrBits     := secBits bf320Qrom
      romBits     := secBits (romErr bf320Err 64)
      qromBits    := secBits k256Err
      theoremName := "Aurora.Proof.Soundcalc.keccak256_qrom_q64_cliff_le_51b"
      verdict     := "REJECTED_QROM_CLIFF" }
  , { id          := "digest384_qrom_q64_safe"
      scheme      := "Salted-Merkle QROM ([CDHZ25], Digest48, Grover pow/2)"
      field       := "GF(2^320) Ext5"
      codeLogN    := 28
      rateInv     := 4
      queries     := 384
      powBits     := 20
      digestBits  := 384
      qromLogQ    := 64
      rbrBits     := secBits bf320Qrom
      romBits     := secBits (romErr bf320Err 64)
      qromBits    := secBits d384Err
      theoremName := "Aurora.Proof.Soundcalc.digest384_qrom_q64_clears_128b"
      verdict     := "PASS_QROM128" }
  , { id          := "dktz26_binius64_v27_beyond_johnson"
      scheme      := "Binary-Additive Beyond-Johnson ([DKTZ26])"
      field       := "GF(2^128) V_27"
      codeLogN    := 27
      rateInv     := 4
      queries     := 0
      powBits     := 0
      digestBits  := 256
      qromLogQ    := 64
      rbrBits     := secBits dktz26Binius64V27Witness.exceptionalProb
      romBits     := 0
      qromBits    := 0
      theoremName := "Aurora.Proof.Soundcalc.binary_additive_beyond_johnson_unsound_witness"
      verdict     := "REJECTED_BEYOND_JOHNSON" }
  , { id          := "dktz26_sparse_v22_beyond_johnson"
      scheme      := "Binary-Additive Beyond-Johnson ([DKTZ26])"
      field       := "GF(2^192) Sparse V_22"
      codeLogN    := 22
      rateInv     := 2
      queries     := 0
      powBits     := 0
      digestBits  := 256
      qromLogQ    := 64
      rbrBits     := secBits dktz26SparseV22Witness.exceptionalProb
      romBits     := 0
      qromBits    := 0
      theoremName := "Aurora.Proof.Soundcalc.binary_additive_beyond_johnson_unsound_witness"
      verdict     := "REJECTED_BEYOND_JOHNSON" }
  ]
  rows.map ProfileRow.guardQrom

/-- The entire catalog fits the BCS accounting limits, including rejected rows. -/
theorem verifiedCatalog_bcs_rounds_under_512 :
    verifiedCatalog.all (fun r => cdhz25RoundsAdmissible r.bcsRoundBudget &&
      decide (24 ≤ r.qromLogQ)) = true ∧
    cdhz25RoundsAdmissible 511 = true ∧ cdhz25RoundsAdmissible 512 = false := by
  decide

/-- Every transcript fitting its row's schedule has the claimed integer margin. -/
theorem verifiedCatalog_bcs_prefactor (r : ProfileRow) (mem : r ∈ verifiedCatalog) :
    ∀ k ≤ r.bcsRoundBudget, 33 * 320 * (2 ^ r.qromLogQ + k) ^ 2 ≤
      32 * 340 * (2 ^ r.qromLogQ) ^ 2 := by
  intro k within
  have row := List.all_eq_true.mp verifiedCatalog_bcs_rounds_under_512.1 r mem
  obtain ⟨rounds, queries⟩ := Bool.and_eq_true_iff.mp row
  have budget : r.bcsRoundBudget < 512 := of_decide_eq_true rounds
  have logQ : 24 ≤ r.qromLogQ := of_decide_eq_true queries
  exact cdhz25_prefactor_bound _ _ (decide_eq_true (Nat.lt_of_le_of_lt within budget))
    (Nat.pow_le_pow_right (by decide) logQ)

set_option maxRecDepth 2048 in
/-- Rewinding Module-SIS extraction has no straight-line Merkle BCS estimate.
Check presence and classical ROM bits for both rows as well as zero QROM credit. -/
theorem akita_rewinding_catalog_zero_straightline_qrom :
    ((verifiedCatalog.filter (fun r => r.id == "akita_whiteout_ext256_everyday80" ||
      r.id == "akita_whiteout_ext512_standard128")).map
        (fun r => (r.id, r.romBits, r.qromBits))) =
      [("akita_whiteout_ext256_everyday80", 185, 0),
       ("akita_whiteout_ext512_standard128", 440, 0)] := by
  decide

@[expose] def jsonQuote (s : String) : String :=
  "\"" ++ s ++ "\""

@[expose] def jsonArray (items : List String) : String :=
  "[" ++ String.intercalate "," items ++ "]"

@[expose] def jsonObj (fields : List (String × String)) : String :=
  let pairs := fields.map fun (k, v) => jsonQuote k ++ ":" ++ v
  "{" ++ String.intercalate "," pairs ++ "}"

/-- Serialize one `ProfileRow` to JSON. -/
@[expose] def ProfileRow.toJsonString (r : ProfileRow) : String :=
  jsonObj [ ("id", jsonQuote r.id)
          , ("scheme", jsonQuote r.scheme)
          , ("field", jsonQuote r.field)
          , ("codeLogN", toString r.codeLogN)
          , ("rateInv", toString r.rateInv)
          , ("queries", toString r.queries)
          , ("powBits", toString r.powBits)
          , ("digestBits", toString r.digestBits)
          , ("qromLogQ", toString r.qromLogQ)
          , ("bcsRoundBudget", toString r.bcsRoundBudget)
          , ("rbrBits", toString r.rbrBits)
          , ("romBits", toString r.romBits)
          , ("qromBits", toString r.qromBits)
          , ("theoremName", jsonQuote r.theoremName)
          , ("verdict", jsonQuote r.verdict) ]

/-- Serialize all verified `Soundcalc` profile rows to JSON for `DocExtractMain` and `auroradoc`. -/
@[expose] def catalogToJsonString : String :=
  jsonObj [ ("profiles", jsonArray (verifiedCatalog.map ProfileRow.toJsonString))
          , ("allowedRegimes", jsonArray [jsonQuote "uniqueDecoding", jsonQuote "provenJohnsonDkt26"]) ]

/-- Sanity theorem: `verifiedCatalog` is nonempty and every row has a nonempty `theoremName`. -/
theorem verifiedCatalog_all_named :
    verifiedCatalog.length = 19 ∧
    verifiedCatalog.all (fun r => !r.theoremName.isEmpty) = true := by
  decide

end Aurora.Proof.Soundcalc

end
