module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Aurora.Proof.QromDuplex
public import AuroraSoundness.SchwartzZippelAndProximity

/-!
# `AuroraSoundness.MutualCorrelatedAgreement` — Guruswami–Sudan / Johnson List Bounds & `[CWYZ26]` / Unique-Decoding Mutual Correlated Agreement Over `Mathlib`

Closes the proximity-gap and list-decoding obligations left open in
`AuroraSoundness.SchwartzZippelAndProximity`:

1. **Guruswami–Sudan / Corrádi / Johnson Combinatorial List-Size Bound via Double-Counting & Cauchy–Schwarz:**
   - `johnson_incidence_double_counting`: proves `|T| * (A^2 - n * D) ≤ n * (A - D)` for any
     family of agreement sets of size `≥ A` with pairwise intersections `≤ D`, via double-counting
     column sums and Mathlib's Cauchy–Schwarz inequality `sq_sum_le_card_mul_sum_sq`;
   - `johnson_list_card_le_inv_two_eta_sqrt_rho`: derives the closed-form Guruswami–Sudan / `[DKT26]`
     Johnson list-size bound `B ≤ ⌊1 / (2 * η * √ρ)⌋₊` whenever `D ≤ ρ * n` and `A ≥ (√ρ + η) * n`;
   - `interleaved_rs_johnson_list_le_inv_two_eta_sqrt_rho`: proves that `m₀`-interleaved
     Reed–Solomon candidate vectors `U : Fin m₀ → F[X]` (`deg < k`) agreeing with `f` on `≥ A`
     shared domain points have pairwise agreement intersection `≤ k - 1` and hence list size
     `B ≤ ⌊1 / (2 * η * √ρ)⌋₊` (independent of `m₀`).

2. **Unique-Decoding Mutual Correlated Agreement (MCA) for Linear & Reed–Solomon Codes:**
   - `linearCode_unique_decoding_mca`: general `[AHIV22]` linear-code MCA (`3 * e < d_min`,
     threshold `> d_min` challenges) extracting a single shared agreement set `S` (`|S| ≥ n - e`)
     and codewords `(c₀, c₁) ∈ C²`;
   - `polyMatrix_exists_kernelVec_degreeLT` & `reedSolomon_full_udr_mca`: symbolic Berlekamp–Welch
     kernel-height MCA up to the **full unique-decoding radius** `2 * e < n - (k - 1)`
     (`δ < d_min / (2 n)`), extracting unique polynomials `(P₀, P₁)` (`deg < k`) and a single
     shared agreement set `S` (`|S| ≥ n - e`) outside an explicit exceptional set;
   - `reedSolomon_multiword_fold_udr_mca`: `r`-round iterated tree-folding MCA over `2^r` words
     yielding a single shared agreement set `S` (`|S| ≥ n - e`) across all `2^r` codewords.

3. **`[CWYZ26]` Affine Combiners `f + (α + β x) g` & Characteristic-2 Novel-Basis `CwyzHalvingTower`:**
   - `cwyz26_affine_combiner_udr_mca` & `cwyz26_affine_combiner_udr_badPairs_bound`: unique-decoding
     MCA for `[CWYZ26]`'s degree-preserving affine combiner `f(y) + (α + β y) g(y)`, proving
     `deg F₀ ≤ d` and `deg G₀ ≤ d - 1` with zero agreement loss on a single shared set `S`
     (`|S| ≥ n - e`), and bounding the exact `Finset` of bad pairs `(α, β)` by
     `≤ (lineEx + 1) * Fintype.card F`;
   - `cwyz26_exceptional_sharedClose_card_le` & `cwyz26_exceptional_udr_badPairs_bound`: bounds
     `CwyzExceptional` by `≤ e * (e - 1) / 2` under shared UDR proximity (quadratic double-cancellation)
     and unconditionally by `≤ (lineEx + 1) * Fintype.card F` across all `(f, g)`;
   - `cwyz26_halving_pullback_step`, `cwyz26_tower_backward_extract` &
     `cwyz26_tower_extract_or_bad_event`: characteristic-2 novel-basis `foldPair` ↔
     `f_e + (α + β Y) f_o` correspondence, `CwyzHalvingTower` `s`-round backward extraction
     propagating `1`-point per-level loss to `#B₀ ≤ 2^s * #B_s + (2^(s + 1) - 2)`, and unconditional
     multi-round extraction discharging `AllLevelsNonExceptional` outside an explicitly
     cardinality-bounded bad-coin event `BadCh`.
   - Scope. These results use the combiner and the one-point-loss witness notion of
     `[CWYZ26]` (Chiesa, Weissenberg, Yogev, Zheng, arXiv:2611.15128) inside the
     unique-decoding radius, with at most `(lineEx + 1) * |F|` bad pairs out of `|F|^2`,
     where `lineEx ≥ n - (d + 1)`: an error linear in the block length over `|F|`. Their
     Theorem 1.1 (error `4/(ηq) + 2^14 n^2/(ρ^3 η^10 q^2)` at agreement `(√ρ + η) n`,
     beyond unique decoding) is not proved here. No `CwyzHalvingTower` is constructed in
     this library, and the executable WHIR verifier folds with the scalar combiner of
     `ExecWhirFold`, not with this one.

4. **The fold MCA restated with a candidate list (`multiword_fold_udr_candidate_pinning`):**
   - packages `reedSolomon_multiword_fold_udr_mca` with the Johnson list bound and
     `SchwartzZippelAndProximity.deep_ood_list_pinning_union_bound`. Its hypotheses place it
     inside the unique-decoding radius, where `rsInterleaved_udr_candidate_unique` shows the
     candidate list has at most one element. The list bound and the out-of-domain pinning
     therefore add nothing to the MCA conclusion there. Nothing in this module reaches beyond
     unique decoding.
-/

public section

namespace AuroraSoundness

open Polynomial Finset
open scoped Matrix

/-! ## 1. Guruswami–Sudan / Johnson List-Size Bound via Double-Counting & Cauchy–Schwarz -/

/-- **Division-Free Combinatorial Johnson / Corrádi Incidence Bound (`johnson_incidence_double_counting`):**
Over any finite coordinate domain `ι` (`n = Fintype.card ι`), let `T : Finset κ` index candidates
with agreement sets `S : κ → Finset ι` such that every `x ∈ T` satisfies `A ≤ (S x).card` and every
distinct pair `x ≠ y` in `T` satisfies `(S x ∩ S y).card ≤ D`. Double-counting the `|T| × n`
agreement indicator matrix and applying Mathlib's Cauchy–Schwarz inequality
`sq_sum_le_card_mul_sum_sq` yields `T.card * (A * A - n * D) ≤ n * (A - D)`. -/
theorem johnson_incidence_double_counting
    {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Finset κ) (S : κ → Finset ι) (A D : ℕ)
    (hClose : ∀ x ∈ T, A ≤ (S x).card)
    (hPair : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (S x ∩ S y).card ≤ D) :
    T.card * (A * A - Fintype.card ι * D) ≤ Fintype.card ι * (A - D) := by
  classical
  by_cases hDen : A * A ≤ Fintype.card ι * D
  · simp [Nat.sub_eq_zero_of_le hDen]
  rcases T.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have hDA : D ≤ A := by
    have hAn : A ≤ Fintype.card ι := (hClose x₀ hx₀).trans (Finset.card_le_univ _)
    by_contra hNot
    have hLt : A < D := Nat.lt_of_not_ge hNot
    exact hDen ((Nat.mul_le_mul_left A hLt.le).trans (Nat.mul_le_mul_right D hAn))
  let L : ℝ := T.card
  let n : ℝ := Fintype.card ι
  let a : ℝ := A
  let d : ℝ := D
  let colDeg : ι → ℝ := fun i => ((T.filter fun x => i ∈ S x).card : ℝ)
  let Z : ℝ := ∑ x ∈ T, ((S x).card : ℝ)
  let Q : ℝ := ∑ x ∈ T, ∑ y ∈ T, ((S x ∩ S y).card : ℝ)
  have hSumEq : Z = ∑ i : ι, colDeg i := by
    dsimp only [Z, colDeg]
    calc
      (∑ x ∈ T, ((S x).card : ℝ))
          = ∑ x ∈ T, ∑ i : ι, (if i ∈ S x then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              symm; simp
      _ = ∑ i : ι, ∑ x ∈ T, (if i ∈ S x then (1 : ℝ) else 0) := Finset.sum_comm
      _ = ∑ i : ι, ((T.filter fun x => i ∈ S x).card : ℝ) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              exact Finset.sum_boole (R := ℝ) (fun x => i ∈ S x) T
  have hSqEq : (∑ i : ι, (colDeg i) ^ 2) = Q := by
    dsimp only [Q, colDeg]
    symm
    calc
      (∑ x ∈ T, ∑ y ∈ T, ((S x ∩ S y).card : ℝ))
          = ∑ x ∈ T, ∑ y ∈ T, ∑ i : ι, (if i ∈ S x ∩ S y then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
              have hB := Finset.sum_boole (R := ℝ) (fun i : ι => i ∈ S x ∩ S y) Finset.univ
              have hF : (Finset.univ.filter fun i : ι => i ∈ S x ∩ S y) = S x ∩ S y := by
                ext i; simp
              rw [hF] at hB
              exact hB.symm
      _ = ∑ x ∈ T, ∑ i : ι, ∑ y ∈ T, (if i ∈ S x ∩ S y then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : ι, ∑ x ∈ T, ∑ y ∈ T, (if i ∈ S x ∩ S y then (1 : ℝ) else 0) :=
              Finset.sum_comm
      _ = ∑ i : ι, ∑ x ∈ T, ∑ y ∈ T,
            (if i ∈ S x then (1 : ℝ) else 0) * (if i ∈ S y then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun i _ =>
                Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
              by_cases hx : i ∈ S x <;> by_cases hy : i ∈ S y <;> simp [hx, hy]
      _ = ∑ i : ι, (∑ x ∈ T, if i ∈ S x then (1 : ℝ) else 0) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [sq, Finset.sum_mul_sum]
      _ = ∑ i : ι, ((T.filter fun x => i ∈ S x).card : ℝ) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_boole (R := ℝ) (fun x => i ∈ S x) T]
  have hZLower : L * a ≤ Z := by
    have h := Finset.sum_le_sum (fun x hx => (by exact_mod_cast hClose x hx : (A : ℝ) ≤ (S x).card))
    simpa [L, a, Z] using h
  have hQUpper : Q ≤ Z + L * (L - 1) * d := by
    have hRow : ∀ x ∈ T,
        (∑ y ∈ T, ((S x ∩ S y).card : ℝ)) ≤ (S x).card + (L - 1) * d := by
      intro x hx
      rw [← Finset.add_sum_erase T (fun y => ((S x ∩ S y).card : ℝ)) hx]
      have hErase : (∑ y ∈ T.erase x, ((S x ∩ S y).card : ℝ)) ≤ (L - 1) * d := by
        have hTerms : ∀ y ∈ T.erase x, (((S x ∩ S y).card : ℕ) : ℝ) ≤ d := fun y hy => by
          dsimp only [d]
          exact_mod_cast hPair x hx y (Finset.mem_of_mem_erase hy)
            (Ne.symm (Finset.ne_of_mem_erase hy))
        have hSum := Finset.sum_le_card_nsmul (T.erase x)
          (fun y => ((S x ∩ S y).card : ℝ)) d hTerms
        rw [nsmul_eq_mul, Finset.card_erase_of_mem hx] at hSum
        have hOne : 1 ≤ T.card := Finset.card_pos.mpr ⟨x, hx⟩
        push_cast [Nat.cast_sub hOne] at hSum
        simpa [L] using hSum
      simpa using add_le_add_left hErase ((S x).card : ℝ)
    calc
      Q ≤ ∑ x ∈ T, (((S x).card : ℝ) + (L - 1) * d) := Finset.sum_le_sum hRow
      _ = Z + L * (L - 1) * d := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        dsimp only [L, Z]
        ring
  have hCauchy : Z ^ 2 ≤ n * Q := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := colDeg)
    rw [← hSumEq, hSqEq] at h
    simpa [n] using h
  have hLPos : 0 < L := by
    dsimp only [L]
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x₀, hx₀⟩)
  have hLOne : 1 ≤ L := by
    dsimp only [L]
    exact_mod_cast Finset.card_pos.mpr ⟨x₀, hx₀⟩
  have hANonneg : 0 ≤ a := by positivity
  have hnNonneg : 0 ≤ n := by positivity
  have hdNonneg : 0 ≤ d := by positivity
  have hReal : L * (a ^ 2 - n * d) ≤ n * (a - d) := by
    by_cases hSmall : L * a ≤ n
    · have h1 : 0 ≤ a * (n - L * a) := mul_nonneg hANonneg (sub_nonneg.mpr hSmall)
      have h2 : 0 ≤ n * d * (L - 1) :=
        mul_nonneg (mul_nonneg hnNonneg hdNonneg) (sub_nonneg.mpr hLOne)
      nlinarith only [hSmall, h1, h2]
    · have hLarge : n < L * a := lt_of_not_ge hSmall
      have hMono : (L * a) ^ 2 - n * (L * a) ≤ Z ^ 2 - n * Z := by
        have hSub : 0 ≤ Z - L * a := sub_nonneg.mpr hZLower
        have hSum : 0 ≤ Z + L * a - n := by nlinarith
        nlinarith only [mul_nonneg hSub hSum]
      have hKey : Z ^ 2 - n * Z ≤ n * (L * (L - 1) * d) := by
        calc
          Z ^ 2 - n * Z ≤ n * Q - n * Z := sub_le_sub_right hCauchy _
          _ ≤ n * (Z + L * (L - 1) * d) - n * Z :=
                sub_le_sub_right (mul_le_mul_of_nonneg_left hQUpper hnNonneg) _
          _ = n * (L * (L - 1) * d) := by ring
      have hMulGoal : L * (L * (a ^ 2 - n * d)) ≤ L * (n * (a - d)) := by
        nlinarith only [hMono.trans hKey]
      exact le_of_mul_le_mul_left hMulGoal hLPos
  have hCastDen : ((A * A - Fintype.card ι * D : ℕ) : ℝ) = a ^ 2 - n * d := by
    rw [Nat.cast_sub (Nat.le_of_not_ge hDen)]
    simp [a, n, d, pow_two]
  have hCastGap : ((A - D : ℕ) : ℝ) = a - d := Nat.cast_sub hDA
  exact_mod_cast (show (T.card : ℝ) * (A * A - Fintype.card ι * D : ℕ) ≤
      (Fintype.card ι : ℝ) * (A - D : ℕ) by
    rw [hCastDen, hCastGap]
    simpa [L, n] using hReal)

/-- **Floored Integer Johnson List-Size Bound (`johnson_list_card_le_floor`):**
When `n * D < A * A`, at most `⌊n * (A - D) / (A^2 - n * D)⌋` candidates have agreement `≥ A` and
pairwise agreement intersection `≤ D`. -/
theorem johnson_list_card_le_floor
    {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Finset κ) (S : κ → Finset ι) (A D : ℕ)
    (hPosDen : Fintype.card ι * D < A * A)
    (hClose : ∀ x ∈ T, A ≤ (S x).card)
    (hPair : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (S x ∩ S y).card ≤ D) :
    T.card ≤ Fintype.card ι * (A - D) / (A * A - Fintype.card ι * D) := by
  have hMul := johnson_incidence_double_counting T S A D hClose hPair
  exact (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hPosDen)).mpr hMul

/-- **Guruswami–Sudan / `[DKT26]` Closed-Form Johnson List-Size Bound (`B ≤ ⌊1 / (2 η √ρ)⌋₊`):**
Over any nonempty domain `ι` (`n = Fintype.card ι > 0`), for any rate `ρ > 0` and slack `η > 0`
with `(D : ℝ) ≤ ρ * n` and `(√ρ + η) * n ≤ A`, any finite family `T` of candidates with agreement
`|S(x)| ≥ A` and pairwise agreement intersection `|S(x) ∩ S(y)| ≤ D` has cardinality
`T.card ≤ ⌊1 / (2 * η * Real.sqrt ρ)⌋₊`. -/
theorem johnson_list_card_le_inv_two_eta_sqrt_rho
    {κ ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (T : Finset κ) (S : κ → Finset ι) (A D : ℕ) (ρ η : ℝ)
    (hρ : 0 < ρ) (hη : 0 < η)
    (hD : (D : ℝ) ≤ ρ * Fintype.card ι)
    (hA : (Real.sqrt ρ + η) * Fintype.card ι ≤ A)
    (hClose : ∀ x ∈ T, A ≤ (S x).card)
    (hPair : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (S x ∩ S y).card ≤ D) :
    T.card ≤ ⌊1 / (2 * η * Real.sqrt ρ)⌋₊ := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  set n : ℝ := (Fintype.card ι : ℝ)
  have hnPosNat : 0 < Fintype.card ι := Fintype.card_pos
  have hnPos : 0 < n := Nat.cast_pos.mpr hnPosNat
  set s : ℝ := Real.sqrt ρ
  have hsPos : 0 < s := Real.sqrt_pos.mpr hρ
  have hsSq : s ^ 2 = ρ := Real.sq_sqrt hρ.le
  have hAnNat : A ≤ Fintype.card ι := (hClose x₀ hx₀).trans (Finset.card_le_univ _)
  have hAn : (A : ℝ) ≤ n := by unfold n; exact_mod_cast hAnNat
  set α : ℝ := (A : ℝ) / n
  set r : ℝ := (D : ℝ) / n
  have hαGe : s + η ≤ α := (le_div_iff₀ hnPos).mpr hA
  have hαLe1 : α ≤ 1 := (div_le_one hnPos).mpr hAn
  have hrLe : r ≤ s ^ 2 := by
    rw [hsSq]
    exact (div_le_iff₀ hnPos).mpr hD
  have hrNonneg : 0 ≤ r := div_nonneg (Nat.cast_nonneg D) hnPos.le
  have hsPlusEtaLe1 : s + η ≤ 1 := hαGe.trans hαLe1
  have hDenRealPos : n * (D : ℝ) < (A : ℝ) * (A : ℝ) := by
    have h1 : n * (D : ℝ) ≤ n ^ 2 * s ^ 2 := by
      rw [hsSq]
      nlinarith [hD, hnPos]
    have h2 : n ^ 2 * s ^ 2 < n ^ 2 * (s + η) ^ 2 := by
      have hSqLt : s ^ 2 < (s + η) ^ 2 := by nlinarith [hsPos, hη]
      exact mul_lt_mul_of_pos_left hSqLt (pow_pos hnPos 2)
    have h3 : n ^ 2 * (s + η) ^ 2 ≤ (A : ℝ) * (A : ℝ) := by
      have hAs : (s + η) * n ≤ A := hA
      have hNonneg : 0 ≤ (s + η) * n := by positivity
      nlinarith [mul_self_le_mul_self hNonneg hAs]
    linarith
  have hDenNat : Fintype.card ι * D < A * A := by unfold n at hDenRealPos; exact_mod_cast hDenRealPos
  have hDA : D ≤ A := by
    by_contra hNot
    have hLt : A < D := Nat.lt_of_not_ge hNot
    have : A * A ≤ Fintype.card ι * D :=
      (Nat.mul_le_mul_left A hLt.le).trans (Nat.mul_le_mul_right D hAnNat)
    omega
  have hIncNat := johnson_incidence_double_counting T S A D hClose hPair
  have hIncReal : (T.card : ℝ) * ((A : ℝ) ^ 2 - n * (D : ℝ)) ≤ n * ((A : ℝ) - (D : ℝ)) := by
    have hCast : ((T.card * (A * A - Fintype.card ι * D) : ℕ) : ℝ) ≤
        ((Fintype.card ι * (A - D) : ℕ) : ℝ) := by exact_mod_cast hIncNat
    push_cast [Nat.cast_sub hDenNat.le, Nat.cast_sub hDA] at hCast
    simpa [n, sq] using hCast
  have hIncNorm : (T.card : ℝ) * (α ^ 2 - r) ≤ α - r := by
    have hDiv := div_le_div_of_nonneg_right hIncReal (pow_nonneg hnPos.le 2)
    have hL : (T.card : ℝ) * ((A : ℝ) ^ 2 - n * (D : ℝ)) / n ^ 2 =
        (T.card : ℝ) * (α ^ 2 - r) := by
      dsimp only [α, r]
      field_simp [hnPos.ne']
    have hR : n * ((A : ℝ) - (D : ℝ)) / n ^ 2 = α - r := by
      dsimp only [α, r]
      field_simp [hnPos.ne']
    rwa [hL, hR] at hDiv
  have hTwoEtaSLeHalf : 2 * η * s ≤ 1 / 2 := by
    have hSq : 0 ≤ (s - η) ^ 2 := sq_nonneg (s - η)
    have hSumSq : (s + η) ^ 2 ≤ 1 := by
      nlinarith [hsPlusEtaLe1, hsPos, hη]
    linarith
  have hKeyPoly : (α - r) * (2 * η * s) ≤ α ^ 2 - r := by
    have hIdentity : (α ^ 2 - r) - (α - r) * (2 * η * s) =
        ((α ^ 2 - s ^ 2) - (α - s ^ 2) * (2 * η * s)) +
          (s ^ 2 - r) * (1 - 2 * η * s) := by ring
    have hTerm2 : 0 ≤ (s ^ 2 - r) * (1 - 2 * η * s) :=
      mul_nonneg (sub_nonneg.mpr hrLe) (by linarith)
    have hαSubS2Le1 : α - s ^ 2 ≤ 1 := by nlinarith [hαLe1, sq_nonneg s]
    have hαSqGe : s ^ 2 + 2 * η * s + η ^ 2 ≤ α ^ 2 := by
      have hNonneg : 0 ≤ s + η := by positivity
      calc s ^ 2 + 2 * η * s + η ^ 2 = (s + η) ^ 2 := by ring
        _ ≤ α ^ 2 := by nlinarith [mul_self_le_mul_self hNonneg hαGe]
    have hTerm1 : 0 ≤ (α ^ 2 - s ^ 2) - (α - s ^ 2) * (2 * η * s) := by
      have hProdLe : (α - s ^ 2) * (2 * η * s) ≤ 1 * (2 * η * s) :=
        mul_le_mul_of_nonneg_right hαSubS2Le1 (by positivity)
      linarith [sq_nonneg η]
    linarith
  have hα2SubRPos : 0 < α ^ 2 - r := by
    have h1 : s ^ 2 < (s + η) ^ 2 := by nlinarith [hsPos, hη]
    have h2 : (s + η) ^ 2 ≤ α ^ 2 := by nlinarith [hαGe, hsPos, hη]
    linarith
  have hDenEtaPos : 0 < 2 * η * s := by positivity
  have hCardReal : (T.card : ℝ) ≤ 1 / (2 * η * s) := by
    rw [le_div_iff₀ hDenEtaPos]
    have hMul1 := mul_le_mul_of_nonneg_right hIncNorm hDenEtaPos.le
    have hTrans : (T.card : ℝ) * (α ^ 2 - r) * (2 * η * s) ≤ α ^ 2 - r :=
      hMul1.trans hKeyPoly
    have hRearr : (T.card : ℝ) * (2 * η * s) * (α ^ 2 - r) ≤ 1 * (α ^ 2 - r) := by
      linarith
    exact le_of_mul_le_mul_right hRearr hα2SubRPos
  exact Nat.le_floor hCardReal

/-! ### 1.1 Interleaved Reed–Solomon Agreement Sets & Johnson List Size -/

/-- Coordinate indices where polynomial `P` agrees with received word `w` along `dom : ι → F`. -/
@[expose] def rsWordAgreeSet {F ι : Type*} [CommRing F] [DecidableEq F] [Fintype ι]
    (dom : ι → F) (w : ι → F) (P : F[X]) : Finset ι :=
  Finset.univ.filter fun i => P.eval (dom i) = w i

/-- Joint agreement set of an `m₀`-tuple of polynomials `U : Fin m₀ → F[X]` with an `m₀`-interleaved
received word `f : Fin m₀ → ι → F` along `dom : ι → F`. -/
def rsInterleavedAgreeSet {F ι : Type*} [CommRing F] [DecidableEq F] [Fintype ι] {m₀ : ℕ}
    (dom : ι → F) (f : Fin m₀ → ι → F) (U : Fin m₀ → F[X]) : Finset ι :=
  Finset.univ.filter fun i => ∀ r : Fin m₀, (U r).eval (dom i) = f r i

/-- Distinct degree-`< k` polynomial vectors `U₁ ≠ U₂ : Fin m₀ → F[X]` share at most `k - 1`
joint agreement coordinates with `f` on any injective domain `dom : ι → F`. -/
theorem rsInterleavedAgreeSet_inter_card_le
    {F : Type} [Field F] [DecidableEq F]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {m₀ k : ℕ} {dom : ι → F} (hInj : Function.Injective dom)
    (f : Fin m₀ → ι → F) (U₁ U₂ : Fin m₀ → F[X])
    (hNe : U₁ ≠ U₂)
    (hDeg₁ : ∀ r : Fin m₀, (U₁ r).natDegree < k)
    (hDeg₂ : ∀ r : Fin m₀, (U₂ r).natDegree < k) :
    (rsInterleavedAgreeSet dom f U₁ ∩ rsInterleavedAgreeSet dom f U₂).card ≤ k - 1 := by
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin m₀, U₁ r₀ ≠ U₂ r₀ := Function.ne_iff.mp hNe
  let D : Finset F := Finset.univ.image dom
  have hMapCard :
      (rsInterleavedAgreeSet dom f U₁ ∩ rsInterleavedAgreeSet dom f U₂).card =
        ((rsInterleavedAgreeSet dom f U₁ ∩ rsInterleavedAgreeSet dom f U₂).image dom).card :=
    (Finset.card_image_of_injective _ hInj).symm
  rw [hMapCard]
  have hSub :
      (rsInterleavedAgreeSet dom f U₁ ∩ rsInterleavedAgreeSet dom f U₂).image dom ⊆
        D.filter (fun x => (U₁ r₀).eval x = (U₂ r₀).eval x) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rcases Finset.mem_inter.mp hi with ⟨hi1, hi2⟩
    have h1 := (Finset.mem_filter.mp hi1).2 r₀
    have h2 := (Finset.mem_filter.mp hi2).2 r₀
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem dom (Finset.mem_univ i), h1.trans h2.symm⟩
  exact (Finset.card_le_card hSub).trans
    (reedSolomon_agree_le (U₁ r₀) (U₂ r₀) k hr₀ (hDeg₁ r₀) (hDeg₂ r₀) D)

/-- Inside the unique-decoding radius there is at most one candidate: two degree-`< k`
vectors that each agree jointly with `f` on at least `n - e` coordinates are equal. -/
theorem rsInterleaved_udr_candidate_unique
    {F : Type} [Field F] [DecidableEq F]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {m₀ k e : ℕ} {dom : ι → F} (hInj : Function.Injective dom)
    (hUdr : 2 * e < Fintype.card ι - (k - 1))
    (f : Fin m₀ → ι → F) (U₁ U₂ : Fin m₀ → F[X])
    (hDeg₁ : ∀ r : Fin m₀, (U₁ r).natDegree < k)
    (hDeg₂ : ∀ r : Fin m₀, (U₂ r).natDegree < k)
    (h₁ : Fintype.card ι - e ≤ (rsInterleavedAgreeSet dom f U₁).card)
    (h₂ : Fintype.card ι - e ≤ (rsInterleavedAgreeSet dom f U₂).card) : U₁ = U₂ := by
  by_contra hNe
  have hInter := rsInterleavedAgreeSet_inter_card_le hInj f U₁ U₂ hNe hDeg₁ hDeg₂
  have hUnion : (rsInterleavedAgreeSet dom f U₁ ∪ rsInterleavedAgreeSet dom f U₂).card ≤
      Fintype.card ι := Finset.card_le_univ _
  have hSplit := Finset.card_union_add_card_inter (rsInterleavedAgreeSet dom f U₁)
    (rsInterleavedAgreeSet dom f U₂)
  omega

/-- **`m₀`-Interleaved Reed–Solomon Johnson List-Size Bound (`interleaved_rs_johnson_list_le_inv_two_eta_sqrt_rho`):**
For any finite family `Cand` of degree-`< k` polynomial vectors `U : Fin m₀ → F[X]` each agreeing
jointly with `f : Fin m₀ → ι → F` on at least `A ≥ (√ρ + η) * n` coordinates (`(k - 1 : ℝ) ≤ ρ * n`,
in particular at `ρ = k / n`), `Cand.card ≤ ⌊1 / (2 * η * Real.sqrt ρ)⌋₊`. -/
theorem interleaved_rs_johnson_list_le_inv_two_eta_sqrt_rho
    {F : Type} [Field F] [DecidableEq F]
    {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {m₀ k A : ℕ} {dom : ι → F} (hInj : Function.Injective dom)
    (f : Fin m₀ → ι → F) (Cand : Finset (Fin m₀ → F[X]))
    (ρ η : ℝ) (hρ : 0 < ρ) (hη : 0 < η)
    (hRate : ((k - 1 : ℕ) : ℝ) ≤ ρ * Fintype.card ι)
    (hAgreeReal : (Real.sqrt ρ + η) * Fintype.card ι ≤ A)
    (hDeg : ∀ U ∈ Cand, ∀ r : Fin m₀, (U r).natDegree < k)
    (hAgree : ∀ U ∈ Cand, A ≤ (rsInterleavedAgreeSet dom f U).card) :
    Cand.card ≤ ⌊1 / (2 * η * Real.sqrt ρ)⌋₊ :=
  johnson_list_card_le_inv_two_eta_sqrt_rho Cand (rsInterleavedAgreeSet dom f) A (k - 1) ρ η
    hρ hη hRate hAgreeReal hAgree fun U₁ h₁ U₂ h₂ hNe =>
      rsInterleavedAgreeSet_inter_card_le hInj f U₁ U₂ hNe (hDeg U₁ h₁) (hDeg U₂ h₂)

/-! ## 2. Unique-Decoding Mutual Correlated Agreement for General Linear & Reed–Solomon Codes -/

/-- Hamming disagreement count between two words `u, v : ι → F`. -/
def wordHammingDist {F ι : Type*} [DecidableEq F] [Fintype ι] (u v : ι → F) : ℕ :=
  (Finset.univ.filter fun i => u i ≠ v i).card

theorem wordHammingDist_symm {F ι : Type*} [DecidableEq F] [Fintype ι] (u v : ι → F) :
    wordHammingDist u v = wordHammingDist v u := by
  unfold wordHammingDist
  refine congrArg Finset.card (Finset.filter_congr fun i _ => ne_comm)

theorem wordHammingDist_triangle {F ι : Type*} [DecidableEq F] [Fintype ι] [DecidableEq ι]
    (u v w : ι → F) :
    wordHammingDist u w ≤ wordHammingDist u v + wordHammingDist v w := by
  unfold wordHammingDist
  have hSub :
      (Finset.univ.filter fun i => u i ≠ w i) ⊆
        (Finset.univ.filter fun i => u i ≠ v i) ∪ (Finset.univ.filter fun i => v i ≠ w i) := by
    intro i hi
    have hNe : u i ≠ w i := (Finset.mem_filter.mp hi).2
    by_cases huv : u i = v i
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, huv ▸ hNe⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, huv⟩)
  exact (Finset.card_le_card hSub).trans (Finset.card_union_le _ _)

/-- **General Linear-Code `[AHIV22]` Mutual Correlated Agreement (`linearCode_unique_decoding_mca`):**
For any `F`-linear code `C : Submodule F (ι → F)` of minimum distance `dMin` (`3 * e < dMin`), if
strictly more than `dMin` challenges `γ ∈ F` place `f₀ + γ • f₁` within Hamming distance `e` of `C`,
then there exist codewords `c₀ ∈ C`, `c₁ ∈ C` and a **single shared agreement set `S : Finset ι`**
with `Fintype.card ι - e ≤ S.card` such that `∀ i ∈ S, f₀ i = c₀ i ∧ f₁ i = c₁ i`. -/
theorem linearCode_unique_decoding_mca
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (C : Submodule F (ι → F)) (dMin e : ℕ)
    (hMinDist : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → dMin ≤ wordHammingDist c₁ c₂)
    (h3e : 3 * e < dMin)
    (f₀ f₁ : ι → F)
    (Good : Finset F)
    (hGoodCard : dMin < Good.card)
    (hClose : ∀ γ ∈ Good, ∃ c ∈ C, wordHammingDist (f₀ + γ • f₁) c ≤ e) :
    ∃ c₀ ∈ C, ∃ c₁ ∈ C, ∃ S : Finset ι,
      Fintype.card ι - e ≤ S.card ∧
      ∀ i ∈ S, f₀ i = c₀ i ∧ f₁ i = c₁ i := by
  classical
  have hOneLt : 1 < Good.card := by omega
  obtain ⟨γ₀, hγ₀, γ₁, hγ₁, hγNe⟩ := Finset.one_lt_card.mp hOneLt
  have hChoice : ∀ γ : {γ : F // γ ∈ Good}, ∃ c ∈ C, wordHammingDist (f₀ + γ.1 • f₁) c ≤ e :=
    fun γ => hClose γ.1 γ.2
  choose c hcMem hcDist using hChoice
  let E : {γ : F // γ ∈ Good} → Finset ι :=
    fun γ => Finset.univ.filter fun i => (f₀ + γ.1 • f₁) i ≠ c γ i
  have hECard : ∀ γ, (E γ).card ≤ e := hcDist
  have hEAgree : ∀ γ i, i ∉ E γ → f₀ i + γ.1 * f₁ i = c γ i := fun γ i hi => by
    have hNotNe : ¬ ((f₀ + γ.1 • f₁) i ≠ c γ i) := fun h =>
      hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using not_ne_iff.mp hNotNe
  let g₀ : {γ : F // γ ∈ Good} := ⟨γ₀, hγ₀⟩
  let g₁ : {γ : F // γ ∈ Good} := ⟨γ₁, hγ₁⟩
  let c₁ : ι → F := (γ₁ - γ₀)⁻¹ • (c g₁ - c g₀)
  let c₀ : ι → F := c g₀ - γ₀ • c₁
  have hc₁Mem : c₁ ∈ C := C.smul_mem _ (C.sub_mem (hcMem g₁) (hcMem g₀))
  have hc₀Mem : c₀ ∈ C := C.sub_mem (hcMem g₀) (C.smul_mem _ hc₁Mem)
  have hNe10 : γ₁ - γ₀ ≠ 0 := sub_ne_zero.mpr hγNe.symm
  have hBaseAgree : ∀ i, i ∉ E g₀ → i ∉ E g₁ → f₀ i = c₀ i ∧ f₁ i = c₁ i := by
    intro i h0 h1
    have heq0 := hEAgree g₀ i h0
    have heq1 := hEAgree g₁ i h1
    have hf1 : f₁ i = c₁ i := by
      dsimp only [c₁, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [← heq0, ← heq1]
      field_simp [hNe10]
      ring
    refine ⟨?_, hf1⟩
    dsimp only [c₀, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [← hf1, ← heq0]
    ring
  have hCodewordLine : ∀ γ : {γ : F // γ ∈ Good}, c γ = c₀ + γ.1 • c₁ := by
    intro γ
    by_contra hNeCw
    have hDistGe := hMinDist (c γ) (hcMem γ) (c₀ + γ.1 • c₁)
      (C.add_mem hc₀Mem (C.smul_mem _ hc₁Mem)) hNeCw
    have hSub :
        (Finset.univ.filter fun i => c γ i ≠ (c₀ + γ.1 • c₁) i) ⊆
          (E g₀ ∪ E g₁) ∪ E γ := by
      intro i hi
      by_contra hNotU
      simp only [Finset.mem_union, not_or] at hNotU
      obtain ⟨⟨h0, h1⟩, hγi⟩ := hNotU
      obtain ⟨hu0, hu1⟩ := hBaseAgree i h0 h1
      have hLine := hEAgree γ i hγi
      have hEq : c γ i = (c₀ + γ.1 • c₁) i := by
        rw [← hLine]
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu0, hu1]
      exact (Finset.mem_filter.mp hi).2 hEq
    have hCardLe : wordHammingDist (c γ) (c₀ + γ.1 • c₁) ≤ 3 * e := by
      calc
        wordHammingDist (c γ) (c₀ + γ.1 • c₁)
            ≤ ((E g₀ ∪ E g₁) ∪ E γ).card := Finset.card_le_card hSub
        _ ≤ (E g₀ ∪ E g₁).card + (E γ).card := Finset.card_union_le _ _
        _ ≤ (E g₀).card + (E g₁).card + (E γ).card :=
              Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ e + e + e := Nat.add_le_add (Nat.add_le_add (hECard g₀) (hECard g₁)) (hECard γ)
        _ = 3 * e := by omega
    omega
  let Bad : Finset ι := Finset.univ.filter fun i => f₀ i ≠ c₀ i ∨ f₁ i ≠ c₁ i
  have hGoodSubtypeCard : Fintype.card {γ : F // γ ∈ Good} = Good.card :=
    Fintype.card_coe Good
  have hErrPerBad : ∀ i ∈ Bad,
      Good.card - 1 ≤ (Finset.univ.filter fun γ : {γ : F // γ ∈ Good} => i ∈ E γ).card := by
    intro i hi
    have hCleanLe1 :
        (Finset.univ.filter fun γ : {γ : F // γ ∈ Good} => i ∉ E γ).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb => Subtype.ext ?_
      by_contra hab
      have haE := hEAgree a i (Finset.mem_filter.mp ha).2
      have hbE := hEAgree b i (Finset.mem_filter.mp hb).2
      rw [hCodewordLine a] at haE
      rw [hCodewordLine b] at hbE
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at haE hbE
      have hDiff : (a.1 - b.1) * (f₁ i - c₁ i) = 0 := by
        calc (a.1 - b.1) * (f₁ i - c₁ i)
            = ((f₀ i + a.1 * f₁ i) - (c₀ i + a.1 * c₁ i)) -
              ((f₀ i + b.1 * f₁ i) - (c₀ i + b.1 * c₁ i)) := by ring
          _ = 0 := by rw [haE, hbE]; ring
      have hf1Eq : f₁ i = c₁ i :=
        sub_eq_zero.mp ((mul_eq_zero.mp hDiff).resolve_left (sub_ne_zero.mpr hab))
      have hf0Eq : f₀ i = c₀ i := by
        rw [hf1Eq] at haE
        exact add_right_cancel haE
      exact (Finset.mem_filter.mp hi).2.elim (· hf0Eq) (· hf1Eq)
    have hSplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset {γ : F // γ ∈ Good})) (p := fun γ => i ∈ E γ)
    rw [Finset.card_univ, hGoodSubtypeCard] at hSplit
    omega
  have hDoubleCount :
      Bad.card * (Good.card - 1) ≤ Good.card * e := by
    calc
      Bad.card * (Good.card - 1)
          ≤ ∑ i ∈ Bad, (Finset.univ.filter fun γ : {γ : F // γ ∈ Good} => i ∈ E γ).card := by
            rw [← smul_eq_mul]
            exact Finset.card_nsmul_le_sum Bad _ _ hErrPerBad
      _ ≤ ∑ i : ι, (Finset.univ.filter fun γ : {γ : F // γ ∈ Good} => i ∈ E γ).card :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ Bad)
      _ = ∑ γ : {γ : F // γ ∈ Good}, (E γ).card := by
            simp only [Finset.card_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun γ _ => ?_
            rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ ≤ ∑ _γ : {γ : F // γ ∈ Good}, e := Finset.sum_le_sum fun γ _ => hECard γ
      _ = Good.card * e := by
            rw [Finset.sum_const, Finset.card_univ, hGoodSubtypeCard, smul_eq_mul]
  have hBadLe : Bad.card ≤ e := by
    by_contra hGt
    have hGe : e + 1 ≤ Bad.card := Nat.succ_le_of_lt (Nat.lt_of_not_ge hGt)
    obtain ⟨m, hm⟩ : ∃ m, Good.card = m + 1 := ⟨Good.card - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel] at hDoubleCount
    have h1 : (e + 1) * m ≤ (m + 1) * e := (Nat.mul_le_mul_right m hGe).trans hDoubleCount
    have hPosM : 0 < m := by omega
    nlinarith
  let S : Finset ι := Finset.univ.filter fun i => ¬ (f₀ i ≠ c₀ i ∨ f₁ i ≠ c₁ i)
  have hPart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset ι)) (p := fun i => f₀ i ≠ c₀ i ∨ f₁ i ≠ c₁ i)
  rw [Finset.card_univ] at hPart
  refine ⟨c₀, hc₀Mem, c₁, hc₁Mem, S, by dsimp only [Bad, S] at hPart hBadLe ⊢; omega, ?_⟩
  intro i hi
  have hNot := (Finset.mem_filter.mp hi).2
  push Not at hNot
  exact hNot

/-! ### 2.1 Symbolic Berlekamp–Welch Kernel-Height MCA at Full Unique-Decoding Radius (`2 e < d_min`) -/

/-- **Polynomial-Matrix Bounded-Degree Right-Kernel Existence (`polyMatrix_exists_kernelVec_degreeLT`):**
Every wide polynomial matrix `M : Matrix rows cols F[X]` (`|rows| < |cols|`) with entry degrees
`≤ b` has a nonzero kernel vector `v ≠ 0` (`M *ᵥ v = 0`) with every coordinate of degree strictly
below `|rows| * b / (|cols| - |rows|) + 1` (i.e. `natDegree ≤ |rows| * b / (|cols| - |rows|)`). -/
theorem polyMatrix_exists_kernelVec_degreeLT
    {F : Type*} [Field F] {rows cols : Type*} [Fintype rows] [Fintype cols] {b : ℕ}
    (M : Matrix rows cols F[X])
    (hDeg : ∀ i j, (M i j).natDegree ≤ b)
    (hWide : Fintype.card rows < Fintype.card cols) :
    ∃ v : cols → F[X],
      v ≠ 0 ∧ M *ᵥ v = 0 ∧
      ∀ j, v j ∈ Polynomial.degreeLT F
        (Fintype.card rows * b / (Fintype.card cols - Fintype.card rows) + 1) := by
  let h := Fintype.card rows * b / (Fintype.card cols - Fintype.card rows)
  let decode : (Fin (h + 1) → F) →ₗ[F] F[X] :=
    (Polynomial.degreeLT F (h + 1)).subtype ∘ₗ
      (Polynomial.degreeLTEquiv F (h + 1)).symm.toLinearMap
  let decodeVec : (cols → Fin (h + 1) → F) →ₗ[F] (cols → F[X]) :=
    LinearMap.pi fun j => decode ∘ₗ LinearMap.proj j
  let takeCoeffs : (rows → F[X]) →ₗ[F] (rows → Fin (h + b + 1) → F) :=
    LinearMap.pi fun i => LinearMap.pi fun k =>
      Polynomial.lcoeff F k ∘ₗ LinearMap.proj i
  let coeffMap : (cols → Fin (h + 1) → F) →ₗ[F] (rows → Fin (h + b + 1) → F) :=
    takeCoeffs ∘ₗ (M.mulVecLin.restrictScalars F) ∘ₗ decodeVec
  have hDenPos : 0 < Fintype.card cols - Fintype.card rows := Nat.sub_pos_of_lt hWide
  have hLtMul :
      Fintype.card rows * b < (h + 1) * (Fintype.card cols - Fintype.card rows) :=
    (Nat.div_lt_iff_lt_mul hDenPos).mp (Nat.lt_succ_self h)
  have hDim :
      Module.finrank F (rows → Fin (h + b + 1) → F) <
        Module.finrank F (cols → Fin (h + 1) → F) := by
    simp only [Module.finrank_pi_fintype, Finset.sum_const, nsmul_eq_mul,
      Module.finrank_self, mul_one, Finset.card_univ, Fintype.card_fin, Nat.cast_id]
    have hSplit : Fintype.card rows + (Fintype.card cols - Fintype.card rows) = Fintype.card cols :=
      Nat.add_sub_of_le hWide.le
    nlinarith [congrArg (fun u => (h + 1) * u) hSplit]
  have hKer : LinearMap.ker coeffMap ≠ ⊥ := coeffMap.ker_ne_bot_of_finrank_lt hDim
  obtain ⟨c, hcKer, hcNe⟩ := (LinearMap.ker coeffMap).ne_bot_iff.mp hKer
  let v : cols → F[X] := fun j => decode (c j)
  have hvMem : ∀ j, v j ∈ Polynomial.degreeLT F (h + 1) :=
    fun j => ((Polynomial.degreeLTEquiv F (h + 1)).symm (c j)).property
  have hvNatDeg : ∀ j, (v j).natDegree ≤ h := fun j => by
    have hDegLt : (v j).degree < (h + 1 : ℕ) := Polynomial.mem_degreeLT.mp (hvMem j)
    by_cases hv0 : v j = 0
    · simp [hv0]
    · have hLt : (v j).natDegree < h + 1 := (Polynomial.natDegree_lt_iff_degree_lt hv0).mpr hDegLt
      omega
  have hMulDeg : ∀ i : rows, ((M *ᵥ v) i).natDegree ≤ h + b := fun i => by
    change (∑ j : cols, M i j * v j).natDegree ≤ h + b
    refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun j _ => ?_
    by_cases hM0 : M i j = 0
    · simp [hM0]
    · by_cases hv0 : v j = 0
      · simp [hv0]
      · rw [Polynomial.natDegree_mul hM0 hv0]
        have := hDeg i j
        have := hvNatDeg j
        omega
  have hMulZero : M *ᵥ v = 0 := by
    funext i
    ext k : 2
    by_cases hk : k < h + b + 1
    · let kFin : Fin (h + b + 1) := ⟨k, hk⟩
      have hZero := congrFun (congrFun (LinearMap.mem_ker.mp hcKer) i) kFin
      have hDec : decodeVec c = v := by ext j; rfl
      simp only [coeffMap, LinearMap.comp_apply] at hZero
      rw [hDec] at hZero
      simpa [takeCoeffs, kFin] using hZero
    · simp only [Pi.zero_apply, coeff_zero]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hMulDeg i) (by omega))
  have hvNe : v ≠ 0 := by
    intro hv0
    apply hcNe
    funext j
    apply (Polynomial.degreeLTEquiv F (h + 1)).symm.injective
    apply Subtype.ext
    rw [Pi.zero_apply, map_zero]
    exact congrFun hv0 j
  exact ⟨v, hvNe, hMulZero, hvMem⟩

/-- Symbolic Berlekamp–Welch constraint matrix for affine line `f₀ + Z * f₁` at threshold `A` and
message length `k`: `A` numerator columns `x_i^j` (`j < A`) and `A - k + 1` denominator columns
`(f₀(i) + Z * f₁(i)) * x_i^j` (`j ≤ A - k`). -/
private noncomputable def udrBwMatrix {F ι : Type*} [Field F] (k A : ℕ)
    (dom : ι → F) (f₀ f₁ : ι → F) :
    Matrix ι (Fin (A + (A - k + 1))) F[X] := fun i =>
  Fin.addCases
    (fun j : Fin A => C (dom i) ^ (j : ℕ))
    (fun j : Fin (A - k + 1) => (C (f₀ i) + X * C (f₁ i)) * C (dom i) ^ (j : ℕ))

private theorem udrBwMatrix_natDegree_le {F ι : Type*} [Field F] (k A : ℕ)
    (dom : ι → F) (f₀ f₁ : ι → F) (i : ι) (j : Fin (A + (A - k + 1))) :
    (udrBwMatrix k A dom f₀ f₁ i j).natDegree ≤ 1 := by
  refine Fin.addCases (fun a => ?_) (fun b => ?_) j
  · simp [udrBwMatrix]
  · simp only [udrBwMatrix, Fin.addCases_right]
    have h1 : (C (f₀ i) + X * C (f₁ i)).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp)))
    have h2 : (C (dom i) ^ (b : ℕ)).natDegree = 0 := by simp
    exact Polynomial.natDegree_mul_le.trans (by omega)

/-- Build a bivariate polynomial `∑ j : Fin m, monomial j (v j) ∈ R[X]` from `m` coefficients. -/
private noncomputable def polyFromFin {R : Type*} [Semiring R] (m : ℕ) (v : Fin m → R) : R[X] :=
  ∑ j : Fin m, Polynomial.monomial (j : ℕ) (v j)

private theorem polyFromFin_coeff_lt {R : Type*} [Semiring R] {m : ℕ} (v : Fin m → R)
    {k : ℕ} (hk : k < m) :
    (polyFromFin m v).coeff k = v ⟨k, hk⟩ := by
  classical
  simp only [polyFromFin, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro j _ hjNe
    have hValNe : (j : ℕ) ≠ k := fun hEq => hjNe (Fin.ext hEq)
    simp [hValNe]
  · intro hNotMem
    exact False.elim (hNotMem (Finset.mem_univ _))

private theorem polyFromFin_coeff_ge {R : Type*} [Semiring R] {m : ℕ} (v : Fin m → R)
    {k : ℕ} (hk : m ≤ k) :
    (polyFromFin m v).coeff k = 0 := by
  classical
  simp only [polyFromFin, finsetSum_coeff, coeff_monomial]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hNe : (j : ℕ) ≠ k := Nat.ne_of_lt (lt_of_lt_of_le j.isLt hk)
  simp [hNe]

private theorem polyFromFin_degree_lt {R : Type*} [Semiring R] {m : ℕ} (_hm : 0 < m)
    (v : Fin m → R) :
    (polyFromFin m v).degree < (m : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro k hk
  exact polyFromFin_coeff_ge v hk

private theorem polyFromFin_natDegree_le {R : Type*} [Semiring R] {m : ℕ}
    (v : Fin m → R) :
    (polyFromFin m v).natDegree ≤ m - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  exact polyFromFin_coeff_ge v (by omega)

private theorem polyFromFin_injective {R : Type*} [Semiring R] (m : ℕ) :
    Function.Injective (polyFromFin (R := R) m) := by
  intro v₁ v₂ hEq
  funext j
  have h1 := polyFromFin_coeff_lt v₁ j.isLt
  have h2 := polyFromFin_coeff_lt v₂ j.isLt
  rw [← h1, ← h2, hEq]

/-- **Full Unique-Decoding Radius Reed–Solomon Mutual Correlated Agreement (`reedSolomon_full_udr_mca`):**
Let `dom : ι → F` be an injective evaluation domain of size `n = Fintype.card ι` with `0 < k ≤ n`,
and let `e : ℕ` satisfy the **full unique-decoding bound `2 * e < n - (k - 1)`**
(`δ = e / n < d_min / (2 n)`). For any received words `f₀, f₁ : ι → F`, there exist degree-`< k`
polynomials `F₀, G₀ : F[X]` and an exceptional challenge set `Ex : Finset F` of cardinality at most
`k * (n / (n + 1 - k - 2 * e)) + (n - k)` (at most `2 * n - k` when `2 * e ≤ n - 2 * k`) such that:
at every challenge `γ ∉ Ex`, any polynomial `P` (`deg P < k`) agreeing with `f₀ + γ • f₁` on at
least `A := n - e` coordinates equals `F₀ + C γ * G₀` and its agreement set equals the **single
shared agreement set** `{i : ι | F₀.eval (dom i) = f₀ i ∧ G₀.eval (dom i) = f₁ i}`!

Consequently, if at least one `γ ∉ Ex` (in particular, if strictly more than `Ex.card` challenges
`γ ∈ F`) makes `f₀ + γ • f₁` `e`-close to `RS[F, dom, < k]`, then `F₀` and `G₀` agree
simultaneously with `f₀` and `f₁` on a single shared set `S` of cardinality `|S| ≥ n - e`! -/
theorem reedSolomon_full_udr_mca
    {F : Type} [Field F] [DecidableEq F]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {k e : ℕ} {dom : ι → F} (hInj : Function.Injective dom)
    (hkPos : 0 < k) (hkn : k ≤ Fintype.card ι)
    (hUdr : 2 * e < Fintype.card ι - (k - 1))
    (f₀ f₁ : ι → F) :
    let n := Fintype.card ι
    let A := n - e
    let height := n / (2 * A - k + 1 - n)
    ∃ (F₀ G₀ : F[X]) (Ex : Finset F),
      F₀.natDegree < k ∧ G₀.natDegree < k ∧
      Ex.card ≤ k * height + (n - k) ∧
      (∀ γ ∉ Ex, ∀ P : F[X], P.natDegree < k →
        A ≤ (rsWordAgreeSet dom (fun i => f₀ i + γ * f₁ i) P).card →
        P = F₀ + C γ * G₀ ∧
        rsWordAgreeSet dom (fun i => f₀ i + γ * f₁ i) P =
          Finset.univ.filter (fun i => F₀.eval (dom i) = f₀ i ∧ G₀.eval (dom i) = f₁ i)) := by
  classical
  intro n A height
  have hAPos : 0 < A := by dsimp only [A, n]; omega
  have hkLeA : k ≤ A := by dsimp only [A, n]; omega
  let colCount := A + (A - k + 1)
  have hColEq : colCount = 2 * A - k + 1 := by dsimp only [colCount]; omega
  have hWide : Fintype.card ι < Fintype.card (Fin colCount) := by
    rw [Fintype.card_fin]
    dsimp only [colCount, A, n]
    omega
  obtain ⟨coeffs, hCoeffsNe, hKernel, hCoeffsDeg⟩ :=
    polyMatrix_exists_kernelVec_degreeLT (udrBwMatrix k A dom f₀ f₁)
      (udrBwMatrix_natDegree_le k A dom f₀ f₁) hWide
  simp only [Fintype.card_fin, mul_one] at hCoeffsDeg
  have hHeightEq : Fintype.card ι / (colCount - Fintype.card ι) = height := by
    dsimp only [height, n]
    rw [hColEq]
  let numCoeffs : Fin A → F[X] := fun j => coeffs (Fin.castAdd (A - k + 1) j)
  let denCoeffs : Fin (A - k + 1) → F[X] := fun j => coeffs (Fin.natAdd A j)
  let numPoly : F[X][X] := polyFromFin A numCoeffs
  let denPoly : F[X][X] := polyFromFin (A - k + 1) denCoeffs
  have hCoeffNatDeg : ∀ {m : ℕ} (v : Fin m → F[X]),
      (∀ j, v j ∈ Polynomial.degreeLT F (height + 1)) →
      ∀ j, ((polyFromFin m v).coeff j).natDegree ≤ height := by
    intro m v hv j
    by_cases hj : j < m
    · rw [polyFromFin_coeff_lt v hj]
      have hMem := hv ⟨j, hj⟩
      by_cases h0 : v ⟨j, hj⟩ = 0
      · simp [h0]
      · have hLt := (Polynomial.natDegree_lt_iff_degree_lt h0).mpr (Polynomial.mem_degreeLT.mp hMem)
        omega
    · rw [polyFromFin_coeff_ge v (Nat.le_of_not_gt hj)]
      simp
  have hNumCoeffDeg : ∀ j, (numPoly.coeff j).natDegree ≤ height :=
    hCoeffNatDeg numCoeffs fun j => hHeightEq ▸ hCoeffsDeg _
  have hDenCoeffDeg : ∀ j, (denPoly.coeff j).natDegree ≤ height :=
    hCoeffNatDeg denCoeffs fun j => hHeightEq ▸ hCoeffsDeg _
  have hBwId : ∀ i : ι,
      numPoly.eval (C (dom i)) + denPoly.eval (C (dom i)) * (C (f₀ i) + X * C (f₁ i)) = 0 := by
    intro i
    have hi := congrFun hKernel i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
    rw [Fin.sum_univ_add] at hi
    simp only [udrBwMatrix, Fin.addCases_left, Fin.addCases_right] at hi
    simp only [numPoly, denPoly, polyFromFin, eval_finsetSum, eval_monomial, Finset.sum_mul]
    rw [← hi]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;> ring
  have hDenNeZero : denPoly ≠ 0 := by
    intro hDen0
    have hNum0 : numPoly = 0 := by
      have hImgCard : ((Finset.univ : Finset ι).image (fun i => (C (dom i) : F[X]))).card = n :=
        (Finset.card_image_of_injective _ (Polynomial.C_injective.comp hInj)).trans Finset.card_univ
      refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' numPoly
        ((Finset.univ : Finset ι).image (fun i => (C (dom i) : F[X]))) ?_ ?_
      · intro p hp
        rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
        simpa [hDen0] using hBwId i
      · rw [hImgCard]
        have hNd := polyFromFin_natDegree_le numCoeffs
        dsimp only [numPoly]
        dsimp only [A, n] at hNd ⊢
        omega
    have hnc0 : numCoeffs = 0 := polyFromFin_injective A (by simpa [numPoly, polyFromFin] using hNum0)
    have hdc0 : denCoeffs = 0 := polyFromFin_injective (A - k + 1) (by simpa [denPoly, polyFromFin] using hDen0)
    apply hCoeffsNe
    funext j
    rcases Fin.addCases (m := A) (n := A - k + 1)
      (motive := fun idx => coeffs idx = 0)
      (fun a => congrFun hnc0 a) (fun b => congrFun hdc0 b) j with h
    exact h
  have hDenNatDeg : denPoly.natDegree ≤ A - k := by
    have h1 := polyFromFin_natDegree_le denCoeffs
    dsimp only [denPoly]
    omega
  have hBadDenPts : (Finset.univ.filter fun i : ι => denPoly.eval (C (dom i)) = 0).card ≤ A - k := by
    let badPts := Finset.univ.filter fun i : ι => denPoly.eval (C (dom i)) = 0
    have hInjC : Function.Injective (fun i : ι => (C (dom i) : F[X])) :=
      Polynomial.C_injective.comp hInj
    rw [← Finset.card_image_of_injective badPts hInjC]
    have hSubRoots : badPts.image (fun i => (C (dom i) : F[X])) ⊆ denPoly.roots.toFinset := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hDenNeZero, Polynomial.IsRoot.def]
      exact (Finset.mem_filter.mp hi).2
    calc
      (badPts.image (fun i => (C (dom i) : F[X]))).card
          ≤ denPoly.roots.toFinset.card := Finset.card_le_card hSubRoots
      _ ≤ denPoly.roots.card := Multiset.toFinset_card_le _
      _ ≤ denPoly.natDegree := Polynomial.card_roots' denPoly
      _ ≤ A - k := hDenNatDeg
  have hUsableCard : k ≤ (Finset.univ.filter fun i : ι => ¬ denPoly.eval (C (dom i)) = 0).card := by
    have hPart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset ι)) (p := fun i => denPoly.eval (C (dom i)) = 0)
    rw [Finset.card_univ] at hPart
    dsimp only [A, n] at hBadDenPts hPart ⊢
    omega
  obtain ⟨sample, hSampleSub, hSampleCard⟩ := Finset.exists_subset_card_eq hUsableCard
  have hInjOnSample : Set.InjOn dom sample := hInj.injOn
  let F₀ : F[X] := Lagrange.interpolate sample dom f₀
  let G₀ : F[X] := Lagrange.interpolate sample dom f₁
  have hF₀DegLt : F₀.degree < (k : WithBot ℕ) := by
    rw [← hSampleCard]
    exact Lagrange.degree_interpolate_lt f₀ hInjOnSample
  have hG₀DegLt : G₀.degree < (k : WithBot ℕ) := by
    rw [← hSampleCard]
    exact Lagrange.degree_interpolate_lt f₁ hInjOnSample
  have hF₀NatLt : F₀.natDegree < k := by
    by_cases h0 : F₀ = 0
    · simpa [h0] using hkPos
    · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hF₀DegLt
  have hG₀NatLt : G₀.natDegree < k := by
    by_cases h0 : G₀ = 0
    · simpa [h0] using hkPos
    · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hG₀DegLt
  have hSampleEval : ∀ i ∈ sample, F₀.eval (dom i) = f₀ i ∧ G₀.eval (dom i) = f₁ i :=
    fun i hi => ⟨Lagrange.eval_interpolate_at_node f₀ hInjOnSample hi,
                 Lagrange.eval_interpolate_at_node f₁ hInjOnSample hi⟩
  -- Exceptional set 1: roots of `guard(Z) = ∏_{i ∈ sample} denPoly(x_i)(Z) ≠ 0`, degree `≤ k * height`.
  let guard : F[X] := ∏ i ∈ sample, denPoly.eval (C (dom i))
  have hGuardNe : guard ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi => (Finset.mem_filter.mp (hSampleSub hi)).2
  have hEvalCDeg : ∀ i : ι, (denPoly.eval (C (dom i))).natDegree ≤ height := by
    intro i
    rw [Polynomial.eval_eq_sum_range]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    have hMul : (denPoly.coeff j * (C (dom i) : F[X]) ^ j).natDegree ≤ (denPoly.coeff j).natDegree := by
      rw [← Polynomial.C_pow]
      exact Polynomial.natDegree_mul_C_le _ _
    exact hMul.trans (hDenCoeffDeg j)
  have hGuardDeg : guard.natDegree ≤ k * height := by
    refine (Polynomial.natDegree_prod_le sample _).trans ?_
    have hSum := Finset.sum_le_card_nsmul sample (fun i => (denPoly.eval (C (dom i))).natDegree)
      height (fun i _ => hEvalCDeg i)
    rwa [hSampleCard, smul_eq_mul] at hSum
  -- Exceptional set 2: accidental graph cancellations outside `sample` (`≤ n - k` points).
  let nonSample := (Finset.univ : Finset ι).filter fun i => G₀.eval (dom i) ≠ f₁ i
  have hNonSampleDisj : Disjoint sample nonSample := by
    rw [Finset.disjoint_left]
    intro i hiS hiNS
    exact (Finset.mem_filter.mp hiNS).2 (hSampleEval i hiS).2
  have hNonSampleCard : nonSample.card ≤ n - k := by
    have hU : (sample ∪ nonSample).card ≤ n := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hNonSampleDisj, hSampleCard] at hU
    omega
  let cancelAt : ι → F := fun i => (f₀ i - F₀.eval (dom i)) * (G₀.eval (dom i) - f₁ i)⁻¹
  let graphEx : Finset F := nonSample.image cancelAt
  let Ex : Finset F := guard.roots.toFinset ∪ graphEx
  have hExCard : Ex.card ≤ k * height + (n - k) := by
    calc
      Ex.card ≤ guard.roots.toFinset.card + graphEx.card := Finset.card_union_le _ _
      _ ≤ guard.roots.card + nonSample.card :=
            Nat.add_le_add (Multiset.toFinset_card_le _) Finset.card_image_le
      _ ≤ guard.natDegree + (n - k) :=
            Nat.add_le_add (Polynomial.card_roots' guard) hNonSampleCard
      _ ≤ k * height + (n - k) := Nat.add_le_add_right hGuardDeg _
  refine ⟨F₀, G₀, Ex, hF₀NatLt, hG₀NatLt, hExCard, ?_⟩
  intro γ hγNotEx P hPDeg hPAgree
  have hγNotGuard : guard.eval γ ≠ 0 := fun hRoot =>
    hγNotEx (Finset.mem_union_left _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hGuardNe).mpr hRoot)))
  have hγNotGraph : γ ∉ graphEx := fun hIn => hγNotEx (Finset.mem_union_right _ hIn)
  have hDenSampleNe : ∀ i ∈ sample, (denPoly.eval (C (dom i))).eval γ ≠ 0 := by
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff] at hγNotGuard
    exact hγNotGuard
  have hSpec : ∀ i : ι,
      (numPoly.eval (C (dom i))).eval γ +
        (denPoly.eval (C (dom i))).eval γ * (f₀ i + γ * f₁ i) = 0 := by
    intro i
    have hEvalγ := congrArg (Polynomial.eval γ) (hBwId i)
    simpa [mul_comm (f₁ i) γ] using hEvalγ
  let idPoly : F[X] := numPoly.map (Polynomial.evalRingHom γ) +
    denPoly.map (Polynomial.evalRingHom γ) * P
  have hMapEval : ∀ (Q : F[X][X]) (x : F),
      (Q.map (Polynomial.evalRingHom γ)).eval x = (Q.eval (C x)).eval γ := by
    intro Q x
    induction Q using Polynomial.induction_on' with
    | add p q ihp ihq => simp [ihp, ihq]
    | monomial m a => simp
  have hIdEval : ∀ x : F,
      idPoly.eval x = (numPoly.eval (C x)).eval γ + (denPoly.eval (C x)).eval γ * P.eval x := by
    intro x
    simp [idPoly, hMapEval]
  have hIdDegLtA : idPoly.degree < (A : WithBot ℕ) := by
    refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · exact Polynomial.degree_map_le.trans_lt (polyFromFin_degree_lt hAPos numCoeffs)
    · by_cases hP0 : P = 0
      · simp [hP0]
      · by_cases hDm0 : denPoly.map (Polynomial.evalRingHom γ) = 0
        · simp [hDm0]
        · have hDmNat : (denPoly.map (Polynomial.evalRingHom γ)).natDegree ≤ A - k :=
            Polynomial.natDegree_map_le.trans hDenNatDeg
          refine Polynomial.degree_le_natDegree.trans_lt ?_
          rw [Polynomial.natDegree_mul hDm0 hP0]
          exact_mod_cast (by omega :
            (denPoly.map (Polynomial.evalRingHom γ)).natDegree + P.natDegree < A)
  have hIdZero : idPoly = 0 := by
    let agreePts := (rsWordAgreeSet dom (fun i => f₀ i + γ * f₁ i) P).image dom
    have hAgreeCard : A ≤ agreePts.card := by
      rwa [Finset.card_image_of_injective _ hInj]
    by_cases hId0 : idPoly = 0
    · exact hId0
    · exfalso
      have hIdNatLt : idPoly.natDegree < A :=
        (Polynomial.natDegree_lt_iff_degree_lt hId0).mpr hIdDegLtA
      have hZero := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' idPoly agreePts
        (fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          have hPAtI : P.eval (dom i) = f₀ i + γ * f₁ i := (Finset.mem_filter.mp hi).2
          rw [hIdEval, hPAtI, hSpec i])
        (lt_of_lt_of_le hIdNatLt hAgreeCard)
      exact hId0 hZero
  have hPOnSample : ∀ i ∈ sample, P.eval (dom i) = (F₀ + C γ * G₀).eval (dom i) := by
    intro i hi
    have h0 : idPoly.eval (dom i) = 0 := by simp [hIdZero]
    rw [hIdEval] at h0
    have hSub : (denPoly.eval (C (dom i))).eval γ * (P.eval (dom i) - (f₀ i + γ * f₁ i)) = 0 := by
      linear_combination h0 - hSpec i
    have hPVal : P.eval (dom i) = f₀ i + γ * f₁ i :=
      sub_eq_zero.mp ((mul_eq_zero.mp hSub).resolve_left (hDenSampleNe i hi))
    obtain ⟨hF0i, hG0i⟩ := hSampleEval i hi
    simp [hPVal, hF0i, hG0i]
  have hPEq : P = F₀ + C γ * G₀ := by
    by_contra hDiffNe
    have hSubNe : P - (F₀ + C γ * G₀) ≠ 0 := sub_ne_zero.mpr hDiffNe
    have hCombNat : (F₀ + C γ * G₀).natDegree < k := by
      refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt hF₀NatLt ?_)
      exact (Polynomial.natDegree_C_mul_le γ G₀).trans_lt hG₀NatLt
    have hDiffDeg : (P - (F₀ + C γ * G₀)).natDegree < (sample.image dom).card := by
      rw [Finset.card_image_of_injective _ hInj, hSampleCard]
      exact (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt hPDeg hCombNat)
    have hZero := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero'
      (P - (F₀ + C γ * G₀)) (sample.image dom)
      (fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        simp [hPOnSample i hi])
      hDiffDeg
    exact hSubNe hZero
  refine ⟨hPEq, ?_⟩
  rw [hPEq]
  ext i
  simp only [rsWordAgreeSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  constructor
  · intro hCombEq
    by_cases hGi : G₀.eval (dom i) = f₁ i
    · refine ⟨?_, hGi⟩
      rw [hGi] at hCombEq
      exact add_right_cancel hCombEq
    · exfalso
      have hiNS : i ∈ nonSample := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hGi⟩
      have hDiffG : G₀.eval (dom i) - f₁ i ≠ 0 := sub_ne_zero.mpr hGi
      have hγEq : γ = cancelAt i := by
        dsimp only [cancelAt]
        have hLin : γ * (G₀.eval (dom i) - f₁ i) = f₀ i - F₀.eval (dom i) := by
          linear_combination hCombEq
        rw [← hLin, mul_inv_cancel_right₀ hDiffG]
      exact hγNotGraph (hγEq ▸ Finset.mem_image_of_mem cancelAt hiNS)
  · rintro ⟨hF0i, hG0i⟩
    rw [hF0i, hG0i]

/-- **`r`-Round Multi-Word Tree-Folding Unique-Decoding MCA (`reedSolomon_multiword_fold_udr_mca`):**
Iterates `reedSolomon_full_udr_mca` across an `r`-layer binary fold tree over `2^r` received words
`f : Fin (2^r) → ι → F` (`2 * e < n - (k - 1)`): if at each layer `t < r` the challenge `γ_t` lies
outside that layer's exceptional union (of size at most `2^(r - 1 - t) * (k * height + (n - k))`),
and the final folded word is `e`-close to `RS[F, dom, < k]`, then there exist `2^r` degree-`< k`
polynomials `U : Fin (2^r) → F[X]` and a **single shared agreement set `S : Finset ι`** with
`n - e ≤ S.card` on which all `2^r` polynomials agree simultaneously with `f`! -/
@[expose] def foldWordTree {F ι : Type*} [CommRing F] :
    (r : ℕ) → (Fin r → F) → (Fin (2 ^ r) → ι → F) → (ι → F)
  | 0, _, f => f ⟨0, Nat.two_pow_pos 0⟩
  | r + 1, γ, f =>
    let next : Fin (2 ^ r) → ι → F := fun j i =>
      f ⟨2 * j.val, by simp [Nat.pow_succ]; omega⟩ i +
        γ 0 * f ⟨2 * j.val + 1, by simp [Nat.pow_succ]; omega⟩ i
    foldWordTree r (γ ∘ Fin.succ) next

theorem reedSolomon_multiword_fold_udr_mca
    {F : Type} [Field F] [DecidableEq F]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {k e : ℕ} {dom : ι → F} (hInj : Function.Injective dom)
    (hkPos : 0 < k) (hkn : k ≤ Fintype.card ι)
    (hUdr : 2 * e < Fintype.card ι - (k - 1)) :
    let n := Fintype.card ι
    let A := n - e
    let height := n / (2 * A - k + 1 - n)
    let pairExBound := k * height + (n - k)
    ∀ (r : ℕ) (f : Fin (2 ^ r) → ι → F),
      ∃ (ExLayer : ∀ t : Fin r, (Fin t.val → F) → Finset F),
        (∀ (t : Fin r) (pref : Fin t.val → F),
          (ExLayer t pref).card ≤ 2 ^ (r - 1 - t.val) * pairExBound) ∧
        ∀ (γ : Fin r → F),
          (∀ t : Fin r, γ t ∉ ExLayer t (fun s => γ ⟨s.val, lt_trans s.isLt t.isLt⟩)) →
          (∃ P : F[X], P.natDegree < k ∧ A ≤ (rsWordAgreeSet dom (foldWordTree r γ f) P).card) →
          ∃ (U : Fin (2 ^ r) → F[X]) (S : Finset ι),
            (∀ m : Fin (2 ^ r), (U m).natDegree < k) ∧
            A ≤ S.card ∧
            ∀ i ∈ S, ∀ m : Fin (2 ^ r), (U m).eval (dom i) = f m i := by
  classical
  intro n A height pairExBound r
  induction r with
  | zero =>
    intro f
    refine ⟨fun t => Fin.elim0 t, fun t => Fin.elim0 t, ?_⟩
    intro γ _ ⟨P, hPDeg, hPAgree⟩
    refine ⟨fun _ => P, rsWordAgreeSet dom (f ⟨0, Nat.two_pow_pos 0⟩) P,
      fun _ => hPDeg, hPAgree, fun i hi m => ?_⟩
    have hm0 : m = ⟨0, Nat.two_pow_pos 0⟩ := Fin.ext (by have := m.isLt; simp at this; omega)
    subst hm0
    exact (Finset.mem_filter.mp hi).2
  | succ r ih =>
    intro f
    let fEven : Fin (2 ^ r) → ι → F := fun j => f ⟨2 * j.val, by simp [Nat.pow_succ]; omega⟩
    let fOdd  : Fin (2 ^ r) → ι → F := fun j => f ⟨2 * j.val + 1, by simp [Nat.pow_succ]; omega⟩
    have hPairMca : ∀ j : Fin (2 ^ r),
        ∃ (F₀ G₀ : F[X]) (Ex : Finset F),
          F₀.natDegree < k ∧ G₀.natDegree < k ∧
          Ex.card ≤ pairExBound ∧
          (∀ c₀ ∉ Ex, ∀ P : F[X], P.natDegree < k →
            A ≤ (rsWordAgreeSet dom (fun i => fEven j i + c₀ * fOdd j i) P).card →
            P = F₀ + C c₀ * G₀ ∧
            rsWordAgreeSet dom (fun i => fEven j i + c₀ * fOdd j i) P =
              Finset.univ.filter (fun i =>
                F₀.eval (dom i) = fEven j i ∧ G₀.eval (dom i) = fOdd j i)) :=
      fun j => reedSolomon_full_udr_mca hInj hkPos hkn hUdr (fEven j) (fOdd j)
    choose F₀ G₀ Ex₀ hF₀Deg hG₀Deg hEx₀Card hEx₀Spec using hPairMca
    let nextWords : F → Fin (2 ^ r) → ι → F := fun c₀ j i => fEven j i + c₀ * fOdd j i
    choose ExRest hExRestCard hExRestSpec using fun c₀ => ih (nextWords c₀)
    let ExLayer : ∀ t : Fin (r + 1), (Fin t.val → F) → Finset F := fun t pref =>
      if ht0 : t.val = 0 then
        (Finset.univ : Finset (Fin (2 ^ r))).biUnion Ex₀
      else
        let c₀ : F := pref ⟨0, Nat.pos_of_ne_zero ht0⟩
        let tPred : Fin r := ⟨t.val - 1, by omega⟩
        let prefTail : Fin tPred.val → F := fun s => pref ⟨s.val + 1, by have h := s.isLt; dsimp [tPred] at h; omega⟩
        ExRest c₀ tPred prefTail
    refine ⟨ExLayer, ?_, ?_⟩
    · intro t pref
      dsimp only [ExLayer]
      split_ifs with ht0
      · have hSub : r + 1 - 1 - t.val = r := by omega
        rw [hSub]
        calc
          ((Finset.univ : Finset (Fin (2 ^ r))).biUnion Ex₀).card
              ≤ ∑ j : Fin (2 ^ r), (Ex₀ j).card := Finset.card_biUnion_le
          _ ≤ ∑ _j : Fin (2 ^ r), pairExBound := Finset.sum_le_sum fun j _ => hEx₀Card j
          _ = 2 ^ r * pairExBound := by simp
      · have hEqPow : r + 1 - 1 - t.val = r - 1 - (t.val - 1) := by omega
        rw [hEqPow]
        exact hExRestCard _ ⟨t.val - 1, by omega⟩ _
    · intro γ hNoEx hFinalClose
      have hγ0NotEx : ∀ j : Fin (2 ^ r), γ 0 ∉ Ex₀ j := by
        intro j hIn
        have h0 := hNoEx 0
        dsimp only [ExLayer, ↓reduceDIte] at h0
        exact h0 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hIn⟩)
      have hTailNoEx :
          ∀ t' : Fin r, (γ ∘ Fin.succ) t' ∉
            ExRest (γ 0) t' (fun s => (γ ∘ Fin.succ) ⟨s.val, lt_trans s.isLt t'.isLt⟩) := by
        intro t'
        have hSucc := hNoEx t'.succ
        dsimp only [ExLayer] at hSucc
        have hNe0 : t'.succ.val ≠ 0 := Fin.succ_ne_zero t' |> fun h e => h (Fin.ext e)
        simp only [hNe0, ↓reduceDIte] at hSucc
        exact hSucc
      obtain ⟨U₁, S₁, hU₁Deg, hS₁Card, hS₁Agree⟩ :=
        hExRestSpec (γ 0) (γ ∘ Fin.succ) hTailNoEx hFinalClose
      have hEachPair : ∀ j : Fin (2 ^ r),
          S₁ ⊆ Finset.univ.filter (fun i =>
            (F₀ j).eval (dom i) = fEven j i ∧ (G₀ j).eval (dom i) = fOdd j i) := by
        intro j
        have hSub : S₁ ⊆ rsWordAgreeSet dom (nextWords (γ 0) j) (U₁ j) := fun i hi =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hS₁Agree i hi j⟩
        have hCardA : A ≤ (rsWordAgreeSet dom (nextWords (γ 0) j) (U₁ j)).card :=
          hS₁Card.trans (Finset.card_le_card hSub)
        have hEqSet := (hEx₀Spec j (γ 0) (hγ0NotEx j) (U₁ j) (hU₁Deg j) hCardA).2
        rwa [← hEqSet]
      let U₀ : Fin (2 ^ (r + 1)) → F[X] := fun m =>
        if hm : m.val % 2 = 0 then
          F₀ ⟨m.val / 2, by simp [Nat.pow_succ] at m; omega⟩
        else
          G₀ ⟨m.val / 2, by simp [Nat.pow_succ] at m; omega⟩
      refine ⟨U₀, S₁, ?_, hS₁Card, ?_⟩
      · intro m
        dsimp only [U₀]
        split_ifs
        · exact hF₀Deg _
        · exact hG₀Deg _
      · intro i hi m
        dsimp only [U₀]
        let j : Fin (2 ^ r) := ⟨m.val / 2, by have := m.isLt; simp [Nat.pow_succ] at this; omega⟩
        have hjPair := (Finset.mem_filter.mp (hEachPair j hi)).2
        rcases Nat.mod_two_eq_zero_or_one m.val with hMod0 | hMod1
        · simp only [hMod0, ↓reduceDIte]
          have hmEq : m = ⟨2 * j.val, by simp [Nat.pow_succ]; omega⟩ :=
            Fin.ext (by dsimp only [j]; omega)
          exact hjPair.1.trans (congrArg (fun z => f z i) hmEq.symm)
        · have hNot0 : ¬ m.val % 2 = 0 := by omega
          simp only [hNot0, ↓reduceDIte]
          have hmEq : m = ⟨2 * j.val + 1, by simp [Nat.pow_succ]; omega⟩ :=
            Fin.ext (by dsimp only [j]; omega)
          exact hjPair.2.trans (congrArg (fun z => f z i) hmEq.symm)

/-! ## 3. `[CWYZ26]` Affine Combiners `f + (α + β x) g` & Characteristic-2 `HalvingTower` -/

/-- `[CWYZ26]` Section 1.1 affine combiner `f(i) + (α + β * dom(i)) * g(i)`. -/
def cwyzAffineWord {F ι : Type*} [CommRing F] (dom f g : ι → F) (α β : F) : ι → F :=
  fun i => f i + (α + β * dom i) * g i

/-- `[CWYZ26]` Section 1.1 admissible witness predicate at degree bound `d` and loss `lossMax`:
`deg F₀ ≤ d`, `deg G₀ ≤ d - 1`, `P = F₀ + (α + β X) G₀`, and at most `lossMax` agreement points of
`P` fail joint witness agreement. -/
def CwyzAdmissible {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    (dom f g : ι → F) (d lossMax : ℕ) (α β : F) (P F₀ G₀ : F[X]) : Prop :=
  F₀.natDegree ≤ d ∧ G₀.natDegree ≤ d - 1 ∧
  P = F₀ + (C α + C β * X) * G₀ ∧
  ((rsWordAgreeSet dom (cwyzAffineWord dom f g α β) P).filter
    fun i => F₀.eval (dom i) ≠ f i ∨ G₀.eval (dom i) ≠ g i).card ≤ lossMax

/-- `[CWYZ26]` Definition 3.1 exceptional challenge pair `(α, β)` at threshold `A` and loss `1`. -/
def CwyzExceptional {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    (dom f g : ι → F) (d A : ℕ) (α β : F) : Prop :=
  ∃ P : F[X], P.natDegree ≤ d ∧
    A ≤ (rsWordAgreeSet dom (cwyzAffineWord dom f g α β) P).card ∧
    ¬ ∃ F₀ G₀ : F[X], CwyzAdmissible dom f g d 1 α β P F₀ G₀

/-- **Unique-Decoding `[CWYZ26]` Affine Combiner Mutual Correlated Agreement (`cwyz26_affine_combiner_udr_mca`):**
Let `dom : ι → F` be injective of size `n = Fintype.card ι` (`1 ≤ d`, `d + 1 ≤ n`), and let `e : ℕ`
satisfy `2 * e < n - (d + 1)`. If strictly more than
`((d + 1) * (n / (n - d - 2 * e)) + (n - (d + 1))) * Fintype.card F + Fintype.card F` challenge
pairs `(α, β) ∈ F × F` place `cwyzAffineWord dom f g α β` within distance `e` of `RS[≤ d]`, then
there exist a **single shared agreement set `S : Finset ι`** with **`n - e ≤ S.card`** and
admissible witnesses **`F₀` (`deg F₀ ≤ d`) and `G₀` (`deg G₀ ≤ d - 1`)** agreeing simultaneously
with `(f, g)` on `S` (`0` agreement loss)! -/
theorem cwyz26_affine_combiner_udr_mca
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {d e : ℕ} {dom : ι → F} (hInj : Function.Injective dom)
    (hdPos : 1 ≤ d) (hdn : d + 1 ≤ Fintype.card ι)
    (hUdr : 2 * e < Fintype.card ι - (d + 1))
    (f g : ι → F)
    (GoodPairs : Finset (F × F))
    (hGoodCard :
      let n := Fintype.card ι
      let A := n - e
      let height := n / (2 * A - (d + 1) + 1 - n)
      let lineEx := (d + 1) * height + (n - (d + 1))
      (lineEx + 1) * Fintype.card F < GoodPairs.card)
    (hClose : ∀ p ∈ GoodPairs, ∃ P : F[X], P.natDegree ≤ d ∧
      Fintype.card ι - e ≤ (rsWordAgreeSet dom (cwyzAffineWord dom f g p.1 p.2) P).card) :
    ∃ (F₀ G₀ : F[X]) (S : Finset ι),
      F₀.natDegree ≤ d ∧ G₀.natDegree ≤ d - 1 ∧
      Fintype.card ι - e ≤ S.card ∧
      ∀ i ∈ S, F₀.eval (dom i) = f i ∧ G₀.eval (dom i) = g i := by
  classical
  set n := Fintype.card ι
  set A := n - e
  set height := n / (2 * A - (d + 1) + 1 - n)
  set lineEx := (d + 1) * height + (n - (d + 1))
  have hLineUdr : 2 * e < Fintype.card ι - ((d + 1) - 1) := by omega
  -- Group `GoodPairs` by `β = p.2`: at least two distinct `β₁ ≠ β₂` have `> lineEx` good `α`s.
  let fiberα : F → Finset F := fun β =>
    (GoodPairs.filter fun p => p.2 = β).image Prod.fst
  have hFiberCardEq : ∀ β : F, (fiberα β).card = (GoodPairs.filter fun p => p.2 = β).card := by
    intro β
    refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ hFst => ?_
    have h1 := (Finset.mem_filter.mp hp₁).2
    have h2 := (Finset.mem_filter.mp hp₂).2
    exact Prod.ext hFst (h1.trans h2.symm)
  have hSumFibers : ∑ β : F, (fiberα β).card = GoodPairs.card := by
    simp_rw [hFiberCardEq]
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp
    · intro b₁ _ b₂ _ hbNe
      apply Finset.disjoint_left.mpr
      intro p hp₁ hp₂
      exact hbNe ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
  let richβ : Finset F := Finset.univ.filter fun β => lineEx < (fiberα β).card
  have hTwoRich : 1 < richβ.card := by
    by_contra hLe1
    have hCardLe1 : richβ.card ≤ 1 := Nat.le_of_not_gt hLe1
    have hBoundSum :
        ∑ β : F, (fiberα β).card ≤ richβ.card * Fintype.card F + Fintype.card F * lineEx := by
      calc
        ∑ β : F, (fiberα β).card
            = (∑ β ∈ richβ, (fiberα β).card) + (∑ β ∈ richβᶜ, (fiberα β).card) := by
              rw [Finset.sum_add_sum_compl]
        _ ≤ (∑ _β ∈ richβ, Fintype.card F) + (∑ _β ∈ richβᶜ, lineEx) := by
              refine add_le_add (Finset.sum_le_sum fun β _ => Finset.card_le_univ _)
                (Finset.sum_le_sum fun β hβ => ?_)
              have hNot : ¬ (lineEx < (fiberα β).card) := by
                simpa [richβ] using hβ
              omega
        _ ≤ richβ.card * Fintype.card F + Fintype.card F * lineEx := by
              simp only [Finset.sum_const, smul_eq_mul]
              exact Nat.add_le_add_left (Nat.mul_le_mul_right lineEx (Finset.card_le_univ _)) _
    rw [hSumFibers] at hBoundSum
    have h1 : richβ.card * Fintype.card F ≤ 1 * Fintype.card F :=
      Nat.mul_le_mul_right _ hCardLe1
    change (lineEx + 1) * Fintype.card F < GoodPairs.card at hGoodCard
    nlinarith [hGoodCard, hBoundSum, h1]
  obtain ⟨β₁, hβ₁Rich, β₂, hβ₂Rich, hβNe⟩ := Finset.one_lt_card.mp hTwoRich
  -- Apply full-UDR line MCA to `u_β(i) + α * g(i)` at `β₁` and `β₂` (`k = d + 1`).
  let uβ : F → ι → F := fun β i => f i + β * dom i * g i
  have hRewWord : ∀ α β : F, (fun i => uβ β i + α * g i) = cwyzAffineWord dom f g α β := by
    intro α β; funext i; dsimp only [uβ, cwyzAffineWord]; ring
  have extractAt : ∀ β ∈ richβ,
      ∃ (U G : F[X]) (S : Finset ι),
        U.natDegree ≤ d ∧ G.natDegree ≤ d ∧ A ≤ S.card ∧
        ∀ i ∈ S, U.eval (dom i) = uβ β i ∧ G.eval (dom i) = g i := by
    intro β hβ
    have hRich : lineEx < (fiberα β).card := (Finset.mem_filter.mp hβ).2
    obtain ⟨U, G, Ex, hUDeg, hGDeg, hExLe, hSpec⟩ :=
      reedSolomon_full_udr_mca hInj (Nat.succ_pos d) hdn hLineUdr (uβ β) g
    have hLtCard : Ex.card < (fiberα β).card := lt_of_le_of_lt hExLe hRich
    obtain ⟨α, hαIn, hαNotEx⟩ := Finset.exists_mem_notMem_of_card_lt_card hLtCard
    rcases Finset.mem_image.mp hαIn with ⟨p, hpFilt, rfl⟩
    obtain ⟨hpGood, rfl⟩ := Finset.mem_filter.mp hpFilt
    obtain ⟨P, hPDeg, hPAgree⟩ := hClose p hpGood
    rw [← hRewWord p.1 p.2] at hPAgree
    have hEqSet := (hSpec p.1 hαNotEx P (Nat.lt_succ_of_le hPDeg) hPAgree).2
    let S := Finset.univ.filter fun i => U.eval (dom i) = uβ p.2 i ∧ G.eval (dom i) = g i
    rw [hEqSet] at hPAgree
    exact ⟨U, G, S, Nat.le_of_lt_succ hUDeg, Nat.le_of_lt_succ hGDeg, hPAgree,
      fun i hi => (Finset.mem_filter.mp hi).2⟩
  obtain ⟨U₁, G₁, S₁, hU₁Deg, hG₁Deg, hS₁Card, hS₁Agree⟩ := extractAt β₁ hβ₁Rich
  obtain ⟨U₂, G₂, S₂, hU₂Deg, hG₂Deg, hS₂Card, hS₂Agree⟩ := extractAt β₂ hβ₂Rich
  have hInterCard : d + 2 ≤ (S₁ ∩ S₂).card := by
    have hU : (S₁ ∪ S₂).card ≤ n := Finset.card_le_univ _
    have hIU := Finset.card_union_add_card_inter S₁ S₂
    dsimp only [A, n] at hS₁Card hS₂Card hU ⊢
    omega
  -- `G₁` and `G₂` (both `deg ≤ d`) agree with `g` on `S₁ ∩ S₂` (`≥ d + 2 > d` points), so `G₁ = G₂`.
  have hG12Eq : G₁ = G₂ := by
    by_contra hGNe
    have hDiffDeg : (G₁ - G₂).natDegree < ((S₁ ∩ S₂).image dom).card := by
      rw [Finset.card_image_of_injective _ hInj]
      have hLe : (G₁ - G₂).natDegree ≤ d :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le hG₁Deg hG₂Deg)
      omega
    have hZero := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero'
      (G₁ - G₂) ((S₁ ∩ S₂).image dom)
      (fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        rcases Finset.mem_inter.mp hi with ⟨hi1, hi2⟩
        simp [(hS₁Agree i hi1).2, (hS₂Agree i hi2).2])
      hDiffDeg
    exact hGNe (sub_eq_zero.mp hZero)
  subst hG12Eq
  -- On `S₁ ∩ S₂` (`≥ d + 2` points), `(U₁ - U₂)(x) = (β₁ - β₂) * x * G₁(x)`.
  -- Since `deg(U₁ - U₂) ≤ d` and `β₁ ≠ β₂`, `deg(X * G₁) ≤ d`, forcing `deg G₁ ≤ d - 1`!
  have hLinEq : U₁ - U₂ = C (β₁ - β₂) * X * G₁ := by
    by_contra hNePoly
    have hPolyDeg : (U₁ - U₂ - C (β₁ - β₂) * X * G₁).natDegree ≤ d + 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact ((Polynomial.natDegree_sub_le _ _).trans (max_le hU₁Deg hU₂Deg)).trans (Nat.le_succ d)
      · refine Polynomial.natDegree_mul_le.trans ?_
        have hCX : (C (β₁ - β₂) * X).natDegree ≤ 1 :=
          (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
        omega
    have hLtCard : (U₁ - U₂ - C (β₁ - β₂) * X * G₁).natDegree < ((S₁ ∩ S₂).image dom).card := by
      rw [Finset.card_image_of_injective _ hInj]
      omega
    have hZero := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero'
      (U₁ - U₂ - C (β₁ - β₂) * X * G₁) ((S₁ ∩ S₂).image dom)
      (fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        rcases Finset.mem_inter.mp hi with ⟨hi1, hi2⟩
        obtain ⟨hu1, hg1⟩ := hS₁Agree i hi1
        obtain ⟨hu2, _⟩ := hS₂Agree i hi2
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, hu1, hu2, hg1, uβ]
        ring)
      hLtCard
    exact hNePoly (sub_eq_zero.mp hZero)
  have hG₁DegSub1 : G₁.natDegree ≤ d - 1 := by
    by_cases hG0 : G₁ = 0
    · simp [hG0]
    · have hCXNe : (C (β₁ - β₂) * X : F[X]) ≠ 0 :=
        mul_ne_zero (Polynomial.C_ne_zero.mpr (sub_ne_zero.mpr hβNe)) Polynomial.X_ne_zero
      have hCXDeg : (C (β₁ - β₂) * X : F[X]).natDegree = 1 := by
        rw [Polynomial.natDegree_C_mul (sub_ne_zero.mpr hβNe), Polynomial.natDegree_X]
      have hProdDeg : (C (β₁ - β₂) * X * G₁).natDegree = 1 + G₁.natDegree := by
        rw [Polynomial.natDegree_mul hCXNe hG0, hCXDeg]
      have hSubDeg : (U₁ - U₂).natDegree ≤ d :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le hU₁Deg hU₂Deg)
      rw [hLinEq, hProdDeg] at hSubDeg
      omega
  let F₀ : F[X] := U₁ - C β₁ * X * G₁
  have hF₀Deg : F₀.natDegree ≤ d := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le hU₁Deg ?_)
    by_cases hG0 : G₁ = 0
    · simp [hG0]
    · refine Polynomial.natDegree_mul_le.trans ?_
      have hCX : (C β₁ * X).natDegree ≤ 1 :=
        (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
      omega
  refine ⟨F₀, G₁, S₁, hF₀Deg, hG₁DegSub1, hS₁Card, ?_⟩
  intro i hi
  obtain ⟨hu1, hg1⟩ := hS₁Agree i hi
  refine ⟨?_, hg1⟩
  dsimp only [F₀]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    hu1, hg1, uβ]
  ring

open Classical in
/-- **UDR Bad-Pair Cardinality Upper Bound for `[CWYZ26]` Affine Combiners
(`cwyz26_affine_combiner_udr_badPairs_bound`):**
Inside the unique-decoding radius `2 * e < Fintype.card ι - (d + 1)`, if `(f, g)` fail shared
agreement `≥ Fintype.card ι - e` with admissible witnesses `(F₀, G₀)` (`deg F₀ ≤ d`,
`deg G₀ ≤ d - 1`), then the `Finset` of bad challenge pairs `(α, β) ∈ F × F` for which
`cwyzAffineWord dom f g α β` lies within distance `e` of `RS[≤ d]` has cardinality at most
`(lineEx + 1) * Fintype.card F`. -/
theorem cwyz26_affine_combiner_udr_badPairs_bound
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {d e : ℕ} {dom : ι → F} (hInj : Function.Injective dom)
    (hdPos : 1 ≤ d) (hdn : d + 1 ≤ Fintype.card ι)
    (hUdr : 2 * e < Fintype.card ι - (d + 1))
    (f g : ι → F)
    (hFailShared : ¬ ∃ (F₀ G₀ : F[X]) (S : Finset ι),
      F₀.natDegree ≤ d ∧ G₀.natDegree ≤ d - 1 ∧
      Fintype.card ι - e ≤ S.card ∧
      ∀ i ∈ S, F₀.eval (dom i) = f i ∧ G₀.eval (dom i) = g i) :
    let n := Fintype.card ι
    let A := n - e
    let height := n / (2 * A - (d + 1) + 1 - n)
    let lineEx := (d + 1) * height + (n - (d + 1))
    let BadPairs : Finset (F × F) :=
      Finset.univ.filter fun p => ∃ P : F[X],
        P.natDegree < d + 1 ∧
        Fintype.card ι - e ≤ (rsWordAgreeSet dom (cwyzAffineWord dom f g p.1 p.2) P).card
    BadPairs.card ≤ (lineEx + 1) * Fintype.card F := by
  intro n A height lineEx BadPairs
  by_contra hGt
  have hLt : (lineEx + 1) * Fintype.card F < BadPairs.card := Nat.lt_of_not_ge hGt
  refine hFailShared (cwyz26_affine_combiner_udr_mca hInj hdPos hdn hUdr f g BadPairs hLt ?_)
  intro p hp
  dsimp only [BadPairs] at hp
  obtain ⟨P, hPDegLt, hPAgree⟩ := (Finset.mem_filter.mp hp).2
  exact ⟨P, Nat.le_of_lt_succ hPDegLt, hPAgree⟩

open Classical in
/-- **Quadratic Double-Cancellation Bound on `CwyzExceptional` Under Shared UDR Proximity
(`cwyz26_exceptional_sharedClose_card_le`):**
Inside the unique-decoding radius `2 * e < Fintype.card ι - (d + 1)`, when `(f, g)` *does* satisfy
shared `e`-proximity to admissible witnesses `(F₀, G₀)` (`deg F₀ ≤ d`, `deg G₀ ≤ d - 1`), any
`CwyzExceptional` pair `(α, β)` forces `P = F₀ + (C α + C β * X) * G₀` and requires the affine line
`α + β * dom i` to cancel `(f i - F₀(dom i)) / (G₀(dom i) - g i)` at **two distinct** corrupted
points `i₁ ≠ i₂` outside `S`. Two distinct abscissae uniquely determine `(α, β)`, so at most
`e * (e - 1) / 2` pairs `(α, β) ∈ F × F` can be `CwyzExceptional`. -/
theorem cwyz26_exceptional_sharedClose_card_le
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {d e : ℕ} {dom : ι → F} (hInj : Function.Injective dom)
    (hdPos : 1 ≤ d) (hdn : d + 1 ≤ Fintype.card ι)
    (hUdr : 2 * e < Fintype.card ι - (d + 1))
    (f g : ι → F)
    (hShared : ∃ (F₀ G₀ : F[X]) (S : Finset ι),
      F₀.natDegree ≤ d ∧ G₀.natDegree ≤ d - 1 ∧
      Fintype.card ι - e ≤ S.card ∧
      ∀ i ∈ S, F₀.eval (dom i) = f i ∧ G₀.eval (dom i) = g i) :
    (Finset.univ.filter fun p : F × F =>
      CwyzExceptional dom f g d (Fintype.card ι - e) p.1 p.2).card ≤ e * (e - 1) / 2 := by
  obtain ⟨F₀, G₀, S, hF₀Deg, hG₀Deg, hSCard, hSAgree⟩ := hShared
  let D' : Finset ι := Finset.univ.filter fun i => G₀.eval (dom i) ≠ g i
  have hDisj : Disjoint S D' :=
    Finset.disjoint_left.mpr fun i hiS hiD => (Finset.mem_filter.mp hiD).2 (hSAgree i hiS).2
  have hD'Card : D'.card ≤ e := by
    have hU : (S ∪ D').card ≤ Fintype.card ι := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hDisj] at hU
    omega
  let r : ι → F := fun i => (f i - F₀.eval (dom i)) * (G₀.eval (dom i) - g i)⁻¹
  let βOf : ι × ι → F := fun q => (r q.1 - r q.2) * (dom q.1 - dom q.2)⁻¹
  let solvePair : ι × ι → F × F := fun q => (r q.1 - βOf q * dom q.1, βOf q)
  let BadEx : Finset (F × F) :=
    Finset.univ.filter fun p : F × F => CwyzExceptional dom f g d (Fintype.card ι - e) p.1 p.2
  have hTwoPre : ∀ p ∈ BadEx, 2 ≤ (D'.offDiag.filter fun q => solvePair q = p).card := by
    intro p hp
    obtain ⟨P, hPDeg, hPAgree, hNotAdm⟩ := (Finset.mem_filter.mp hp).2
    let Q : F[X] := F₀ + (C p.1 + C p.2 * X) * G₀
    have hQDeg : Q.natDegree ≤ d := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le hF₀Deg ?_)
      by_cases hG0 : G₀ = 0
      · simp [hG0]
      · refine Polynomial.natDegree_mul_le.trans ?_
        have hLin : (C p.1 + C p.2 * X).natDegree ≤ 1 :=
          (Polynomial.natDegree_add_le _ _).trans
            (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
        omega
    let A_P := rsWordAgreeSet dom (cwyzAffineWord dom f g p.1 p.2) P
    have hInterCard : d + 2 ≤ (S ∩ A_P).card := by
      have hU : (S ∪ A_P).card ≤ Fintype.card ι := Finset.card_le_univ _
      have hIU := Finset.card_union_add_card_inter S A_P
      change Fintype.card ι - e ≤ A_P.card at hPAgree
      omega
    have hPQ : P = Q := by
      by_contra hNe
      have hDiffDeg : (P - Q).natDegree < ((S ∩ A_P).image dom).card := by
        rw [Finset.card_image_of_injective _ hInj]
        have hLe : (P - Q).natDegree ≤ d :=
          (Polynomial.natDegree_sub_le _ _).trans (max_le hPDeg hQDeg)
        omega
      have hZero := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero'
        (P - Q) ((S ∩ A_P).image dom)
        (fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          rcases Finset.mem_inter.mp hi with ⟨hiS, hiP⟩
          have hPi : P.eval (dom i) = cwyzAffineWord dom f g p.1 p.2 i :=
            (Finset.mem_filter.mp hiP).2
          obtain ⟨hf0, hg0⟩ := hSAgree i hiS
          simp [Q, cwyzAffineWord, hPi, hf0, hg0])
        hDiffDeg
      exact hNe (sub_eq_zero.mp hZero)
    let Loss := A_P.filter fun i => F₀.eval (dom i) ≠ f i ∨ G₀.eval (dom i) ≠ g i
    have hLossGt1 : 1 < Loss.card := by
      by_contra hLe1
      exact hNotAdm ⟨F₀, G₀, hF₀Deg, hG₀Deg, hPQ, Nat.le_of_not_gt hLe1⟩
    obtain ⟨i₁, hi₁, i₂, hi₂, hNe12⟩ := Finset.one_lt_card.mp hLossGt1
    have hLineAt : ∀ i ∈ Loss, i ∈ D' ∧ p.1 + p.2 * dom i = r i := by
      intro i hiL
      obtain ⟨hiA, hMiss⟩ := Finset.mem_filter.mp hiL
      have hEval : P.eval (dom i) = cwyzAffineWord dom f g p.1 p.2 i :=
        (Finset.mem_filter.mp hiA).2
      rw [hPQ] at hEval
      simp only [Q, cwyzAffineWord, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X] at hEval
      have hLinEq : (p.1 + p.2 * dom i) * (G₀.eval (dom i) - g i) = f i - F₀.eval (dom i) := by
        linear_combination hEval
      have hGNe : G₀.eval (dom i) ≠ g i := by
        intro hGEq
        have hFEq : F₀.eval (dom i) = f i := by
          rw [hGEq, sub_self, mul_zero] at hLinEq
          exact (sub_eq_zero.mp hLinEq.symm).symm
        rcases hMiss with hFNe | hGNe'
        · exact hFNe hFEq
        · exact hGNe' hGEq
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hGNe⟩, ?_⟩
      dsimp only [r]
      rw [← hLinEq, mul_inv_cancel_right₀ (sub_ne_zero.mpr hGNe)]
    have hSolve : ∀ a b : ι, a ≠ b →
        p.1 + p.2 * dom a = r a → p.1 + p.2 * dom b = r b → solvePair (a, b) = p := by
      intro a b hab ha hb
      have hDomSub : dom a - dom b ≠ 0 := sub_ne_zero.mpr (hInj.ne hab)
      have hβ : p.2 = βOf (a, b) := by
        dsimp only [βOf]
        have hSub : p.2 * (dom a - dom b) = r a - r b := by linear_combination ha - hb
        rw [← hSub, mul_inv_cancel_right₀ hDomSub]
      have hα : p.1 = r a - βOf (a, b) * dom a := by
        rw [← hβ]
        linear_combination ha
      exact Prod.ext hα.symm hβ.symm
    obtain ⟨hi₁D, hEq₁⟩ := hLineAt i₁ hi₁
    obtain ⟨hi₂D, hEq₂⟩ := hLineAt i₂ hi₂
    have hMem1 : (i₁, i₂) ∈ D'.offDiag.filter (fun q => solvePair q = p) :=
      Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hi₁D, hi₂D, hNe12⟩,
        hSolve i₁ i₂ hNe12 hEq₁ hEq₂⟩
    have hMem2 : (i₂, i₁) ∈ D'.offDiag.filter (fun q => solvePair q = p) :=
      Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hi₂D, hi₁D, hNe12.symm⟩,
        hSolve i₂ i₁ hNe12.symm hEq₂ hEq₁⟩
    have hPairNe : (i₁, i₂) ≠ (i₂, i₁) := fun h => hNe12 (Prod.mk.inj h).1
    exact Finset.one_lt_card.mpr ⟨(i₁, i₂), hMem1, (i₂, i₁), hMem2, hPairNe⟩
  have hDisjFibers : ∀ p₁ ∈ BadEx, ∀ p₂ ∈ BadEx, p₁ ≠ p₂ →
      Disjoint (D'.offDiag.filter fun q => solvePair q = p₁)
        (D'.offDiag.filter fun q => solvePair q = p₂) := by
    intro p₁ _ p₂ _ hpNe
    exact Finset.disjoint_left.mpr fun q hq₁ hq₂ =>
      hpNe ((Finset.mem_filter.mp hq₁).2.symm.trans (Finset.mem_filter.mp hq₂).2)
  have hBiSub : BadEx.biUnion (fun p => D'.offDiag.filter fun q => solvePair q = p) ⊆
      D'.offDiag := by
    intro q hq
    rcases Finset.mem_biUnion.mp hq with ⟨_, _, hqF⟩
    exact (Finset.mem_filter.mp hqF).1
  have hTwoMul : BadEx.card * 2 ≤ D'.offDiag.card := by
    calc
      BadEx.card * 2 = ∑ _p ∈ BadEx, 2 := by simp
      _ ≤ ∑ p ∈ BadEx, (D'.offDiag.filter fun q => solvePair q = p).card :=
            Finset.sum_le_sum hTwoPre
      _ = (BadEx.biUnion fun p => D'.offDiag.filter fun q => solvePair q = p).card :=
            (Finset.card_biUnion hDisjFibers).symm
      _ ≤ D'.offDiag.card := Finset.card_le_card hBiSub
  have hDiagSub : D'.offDiag ∪ D'.image (fun x => (x, x)) ⊆ D' ×ˢ D' := by
    intro q hq
    rcases Finset.mem_union.mp hq with h1 | h2
    · obtain ⟨hq1, hq2, _⟩ := Finset.mem_offDiag.mp h1
      exact Finset.mem_product.mpr ⟨hq1, hq2⟩
    · rcases Finset.mem_image.mp h2 with ⟨x, hx, rfl⟩
      exact Finset.mem_product.mpr ⟨hx, hx⟩
  have hDiagDisj : Disjoint D'.offDiag (D'.image fun x => (x, x)) :=
    Finset.disjoint_left.mpr fun q hq1 hq2 => by
      rcases Finset.mem_image.mp hq2 with ⟨x, _, rfl⟩
      exact (Finset.mem_offDiag.mp hq1).2.2 rfl
  have hOffPlus : D'.offDiag.card + D'.card ≤ D'.card * D'.card := by
    have h := Finset.card_le_card hDiagSub
    rw [Finset.card_union_of_disjoint hDiagDisj,
      Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
      Finset.card_product] at h
    exact h
  have hOffLe : D'.offDiag.card ≤ e * (e - 1) := by
    have hId : D'.card * (D'.card - 1) + D'.card = D'.card * D'.card := by
      rcases D'.card with _ | m
      · simp
      · simp [Nat.mul_succ, Nat.add_comm]
    have h1 : D'.offDiag.card ≤ D'.card * (D'.card - 1) := by omega
    exact h1.trans (Nat.mul_le_mul hD'Card (Nat.sub_le_sub_right hD'Card 1))
  have hFinal : BadEx.card * 2 ≤ e * (e - 1) := hTwoMul.trans hOffLe
  show BadEx.card ≤ e * (e - 1) / 2
  omega

open Classical in
/-- **Unconditional UDR Bad-Pair Cardinality Bound on `CwyzExceptional`
(`cwyz26_exceptional_udr_badPairs_bound`):**
Unites `cwyz26_affine_combiner_udr_badPairs_bound` (when `(f, g)` fails shared `e`-proximity) with
`cwyz26_exceptional_sharedClose_card_le` (when `(f, g)` satisfies shared `e`-proximity, where at
most `e * (e - 1) / 2 ≤ (lineEx + 1) * |F|` pairs double-cancel): for **every** pair of words
`(f, g : ι → F)` inside the unique-decoding radius `2 * e < Fintype.card ι - (d + 1)`, at most
`(lineEx + 1) * Fintype.card F` pairs `(α, β) ∈ F × F` satisfy
`CwyzExceptional dom f g d (Fintype.card ι - e) α β`. -/
theorem cwyz26_exceptional_udr_badPairs_bound
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {d e : ℕ} {dom : ι → F} (hInj : Function.Injective dom)
    (hdPos : 1 ≤ d) (hdn : d + 1 ≤ Fintype.card ι)
    (hUdr : 2 * e < Fintype.card ι - (d + 1))
    (f g : ι → F) :
    let n := Fintype.card ι
    let A := n - e
    let height := n / (2 * A - (d + 1) + 1 - n)
    let lineEx := (d + 1) * height + (n - (d + 1))
    (Finset.univ.filter fun p : F × F =>
      CwyzExceptional dom f g d (Fintype.card ι - e) p.1 p.2).card ≤
      (lineEx + 1) * Fintype.card F := by
  intro n A height lineEx
  by_cases hShared : ∃ (F₀ G₀ : F[X]) (S : Finset ι),
      F₀.natDegree ≤ d ∧ G₀.natDegree ≤ d - 1 ∧
      Fintype.card ι - e ≤ S.card ∧
      ∀ i ∈ S, F₀.eval (dom i) = f i ∧ G₀.eval (dom i) = g i
  · have h1 := cwyz26_exceptional_sharedClose_card_le hInj hdPos hdn hUdr f g hShared
    have hnF : Fintype.card ι ≤ Fintype.card F := Fintype.card_le_of_injective dom hInj
    have he1 : e - 1 ≤ lineEx + 1 := by dsimp only [lineEx, n]; omega
    have he2 : e ≤ Fintype.card F := by omega
    have hDiv : e * (e - 1) / 2 ≤ (e - 1) * e := by
      rw [Nat.mul_comm]
      exact Nat.div_le_self _ 2
    exact h1.trans (hDiv.trans (Nat.mul_le_mul he1 he2))
  · have h2 := cwyz26_affine_combiner_udr_badPairs_bound hInj hdPos hdn hUdr f g hShared
    have hSub :
        (Finset.univ.filter fun p : F × F =>
          CwyzExceptional dom f g d (Fintype.card ι - e) p.1 p.2) ⊆
        (Finset.univ.filter fun p : F × F => ∃ P : F[X],
          P.natDegree < d + 1 ∧
          Fintype.card ι - e ≤ (rsWordAgreeSet dom (cwyzAffineWord dom f g p.1 p.2) P).card) := by
      intro p hp
      obtain ⟨P, hPDeg, hPAgree, _⟩ := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, P, Nat.lt_succ_of_le hPDeg, hPAgree⟩
    exact (Finset.card_le_card hSub).trans h2

/-! ### 3.1 Characteristic-2 Novel-Basis `HalvingStep` & `s`-Round Backward Extraction -/

/-- Normalized characteristic-2 subspace quotient map `q_a(x) = (x^2 + x) / a`. -/
noncomputable def cwyzSubspaceStep {F : Type*} [Field F] (a x : F) : F :=
  (x ^ 2 + x) / a

/-- Polynomial form `q_a(X) = a⁻¹ (X^2 + X)` of one domain-halving step. -/
noncomputable def cwyzSubspaceStepPoly {F : Type*} [Field F] (a : F) : F[X] :=
  C a⁻¹ * (X ^ 2 + X)

/-- Novel-basis fiber fold `lo + (x + α + β y)(lo + hi)` matching `BinPcsVerify.foldPair`. -/
def cwyzFoldPair {R : Type*} [CommRing R] (lo hi x y α β : R) : R :=
  lo + (x + α + β * y) * (lo + hi)

/-- Pointwise identity linking `cwyzFoldPair` to `[CWYZ26]`'s affine combiner `f_e + (α + β y) f_o`. -/
theorem cwyzFoldPair_eq_affineCombiner {R : Type*} [CommRing R] (lo hi x y α β : R) :
    cwyzFoldPair lo hi x y α β = (lo + x * (lo + hi)) + (α + β * y) * (lo + hi) := by
  unfold cwyzFoldPair; ring

/-- Lift `(P_e, P_o)` on the halved variable `Y = q_a(X)` to `P(X) = P_e(q_a(X)) + X P_o(q_a(X))`. -/
noncomputable def cwyzLiftPoly {F : Type*} [Field F] (a : F) (Pe Po : F[X]) : F[X] :=
  Pe.comp (cwyzSubspaceStepPoly a) + X * Po.comp (cwyzSubspaceStepPoly a)

/-- One domain-halving step from `2 * n` points to `n` points in characteristic 2. -/
structure CwyzHalvingStep (F : Type*) [Field F] (n : ℕ) where
  dom₀  : Fin (2 * n) → F
  dom₁  : Fin n → F
  a     : F
  ha    : a ≠ 0
  hdom₀ : Function.Injective dom₀
  hpair : ∀ j : Fin n, dom₀ ⟨2 * j.val + 1, by omega⟩ = dom₀ ⟨2 * j.val, by omega⟩ + 1
  hhalve : ∀ j : Fin n, dom₁ j = cwyzSubspaceStep a (dom₀ ⟨2 * j.val, by omega⟩)

section Char2Pullback

variable {F : Type*} [Field F] [CharP F 2]

private theorem char2_add_self (x : F) : x + x = 0 := by
  have h2 : (2 : F) = 0 := by simpa using (CharP.cast_eq_zero F 2)
  calc x + x = (2 : F) * x := (two_mul x).symm
    _ = 0 := by rw [h2, zero_mul]

theorem cwyzSubspaceStep_add_one (a x : F) :
    cwyzSubspaceStep a (x + 1) = cwyzSubspaceStep a x := by
  unfold cwyzSubspaceStep
  have hSq : (x + 1) ^ 2 + (x + 1) = (x ^ 2 + x) + ((x + x) + (1 + 1)) := by ring
  rw [hSq, char2_add_self x, char2_add_self 1, add_zero, add_zero]

omit [CharP F 2] in
theorem cwyzLiftPoly_eval (a : F) (Pe Po : F[X]) (x : F) :
    (cwyzLiftPoly a Pe Po).eval x =
      Pe.eval (cwyzSubspaceStep a x) + x * Po.eval (cwyzSubspaceStep a x) := by
  simp [cwyzLiftPoly, cwyzSubspaceStepPoly, cwyzSubspaceStep, Polynomial.eval_comp, div_eq_inv_mul]

omit [CharP F 2] in
theorem cwyzLiftPoly_natDegree_le {a : F} (ha : a ≠ 0) {d : ℕ} (hd : 1 ≤ d)
    {Pe Po : F[X]} (hPe : Pe.natDegree ≤ d) (hPo : Po.natDegree ≤ d - 1) :
    (cwyzLiftPoly a Pe Po).natDegree ≤ 2 * d := by
  have hStepDeg : (cwyzSubspaceStepPoly a).natDegree = 2 := by
    unfold cwyzSubspaceStepPoly
    rw [Polynomial.natDegree_C_mul (inv_ne_zero ha)]
    have hLt : (X : F[X]).natDegree < (X ^ 2 : F[X]).natDegree := by simp
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hLt, Polynomial.natDegree_X_pow]
  unfold cwyzLiftPoly
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · rw [Polynomial.natDegree_comp, hStepDeg]; omega
  · refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_X, Polynomial.natDegree_comp, hStepDeg]
    omega

/-- **One-Step `[CWYZ26]` Halving Pullback (`cwyz26_halving_pullback_step`):**
Off `CwyzExceptional`, a degree-`≤ d` candidate `P₁` agreeing with the folded word on `R₁ \ B₁`
(`|R₁ \ B₁| ≥ A`) lifts to a parent polynomial `P₀ = cwyzLiftPoly H.a F₀ G₀` of degree `≤ 2 * d`
whose miss set `B₀` satisfies `#B₀ ≤ 2 * (#B₁ + 1)`. -/
theorem cwyz26_halving_pullback_step [DecidableEq F] {n d A : ℕ}
    (H : CwyzHalvingStep F n) (hd : 1 ≤ d)
    (w₀ : Fin (2 * n) → F) (w₁ : Fin n → F) (α β : F)
    (R₁ B₁ : Finset (Fin n)) (P₁ : F[X]) (hP₁ : P₁.natDegree ≤ d)
    (hFold : ∀ j ∈ R₁, w₁ j = cwyzFoldPair (w₀ ⟨2 * j.val, by omega⟩)
      (w₀ ⟨2 * j.val + 1, by omega⟩) (H.dom₀ ⟨2 * j.val, by omega⟩) (H.dom₁ j) α β)
    (hAgree : ∀ j ∈ R₁ \ B₁, P₁.eval (H.dom₁ j) = w₁ j)
    (hCardA : A ≤ (R₁ \ B₁).card)
    (hNoEx : ¬ CwyzExceptional H.dom₁
      (fun j => w₀ ⟨2 * j.val, by omega⟩ +
        H.dom₀ ⟨2 * j.val, by omega⟩ * (w₀ ⟨2 * j.val, by omega⟩ + w₀ ⟨2 * j.val + 1, by omega⟩))
      (fun j => w₀ ⟨2 * j.val, by omega⟩ + w₀ ⟨2 * j.val + 1, by omega⟩) d A α β) :
    ∃ (F₀ G₀ : F[X]) (B₀ : Finset (Fin (2 * n))),
      (cwyzLiftPoly H.a F₀ G₀).natDegree ≤ 2 * d ∧
      P₁ = F₀ + (C α + C β * X) * G₀ ∧
      B₀.card ≤ 2 * (B₁.card + 1) ∧
      ∀ i : Fin (2 * n), ⟨i.val / 2, by omega⟩ ∈ R₁ → i ∉ B₀ →
        (cwyzLiftPoly H.a F₀ G₀).eval (H.dom₀ i) = w₀ i := by
  let fe : Fin n → F := fun j =>
    w₀ ⟨2 * j.val, by omega⟩ +
      H.dom₀ ⟨2 * j.val, by omega⟩ * (w₀ ⟨2 * j.val, by omega⟩ + w₀ ⟨2 * j.val + 1, by omega⟩)
  let fo : Fin n → F := fun j =>
    w₀ ⟨2 * j.val, by omega⟩ + w₀ ⟨2 * j.val + 1, by omega⟩
  have hSub : R₁ \ B₁ ⊆ rsWordAgreeSet H.dom₁ (cwyzAffineWord H.dom₁ fe fo α β) P₁ := by
    intro j hj
    have hjR := (Finset.mem_sdiff.mp hj).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
    rw [hAgree j hj, hFold j hjR, cwyzFoldPair_eq_affineCombiner]
    rfl
  have hAdm : ∃ F₀ G₀ : F[X], CwyzAdmissible H.dom₁ fe fo d 1 α β P₁ F₀ G₀ := by
    by_contra hNo
    exact hNoEx ⟨P₁, hP₁, hCardA.trans (Finset.card_le_card hSub), hNo⟩
  obtain ⟨F₀, G₀, hF₀, hG₀, hP₁Eq, hLoss⟩ := hAdm
  let Loss := (rsWordAgreeSet H.dom₁ (cwyzAffineWord H.dom₁ fe fo α β) P₁).filter
    fun j => F₀.eval (H.dom₁ j) ≠ fe j ∨ G₀.eval (H.dom₁ j) ≠ fo j
  let expandPair : Fin n → Finset (Fin (2 * n)) :=
    fun j => {⟨2 * j.val, by omega⟩, ⟨2 * j.val + 1, by omega⟩}
  let B₀ : Finset (Fin (2 * n)) := (B₁ ∪ Loss).biUnion expandPair
  refine ⟨F₀, G₀, B₀, cwyzLiftPoly_natDegree_le H.ha hd hF₀ hG₀, hP₁Eq, ?_, ?_⟩
  · calc
      B₀.card ≤ ∑ j ∈ B₁ ∪ Loss, (expandPair j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ B₁ ∪ Loss, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
      _ = (B₁ ∪ Loss).card * 2 := by simp
      _ ≤ (B₁.card + Loss.card) * 2 := Nat.mul_le_mul_right 2 (Finset.card_union_le B₁ Loss)
      _ ≤ 2 * (B₁.card + 1) := by have hl : Loss.card ≤ 1 := hLoss; omega
  · intro i hiR hiNotB₀
    let j : Fin n := ⟨i.val / 2, by omega⟩
    have hjNot : j ∉ B₁ ∪ Loss := by
      intro hjIn
      refine hiNotB₀ (Finset.mem_biUnion.mpr ⟨j, hjIn, ?_⟩)
      simp only [expandPair, Finset.mem_insert, Finset.mem_singleton]
      rcases Nat.mod_two_eq_zero_or_one i.val with h0 | h1
      · left; exact Fin.ext (by dsimp only [j]; omega)
      · right; exact Fin.ext (by dsimp only [j]; omega)
    have hjNotB₁ : j ∉ B₁ := fun h => hjNot (Finset.mem_union_left _ h)
    have hjNotLoss : j ∉ Loss := fun h => hjNot (Finset.mem_union_right _ h)
    have hjAgree : j ∈ rsWordAgreeSet H.dom₁ (cwyzAffineWord H.dom₁ fe fo α β) P₁ :=
      hSub (Finset.mem_sdiff.mpr ⟨hiR, hjNotB₁⟩)
    have hFG : F₀.eval (H.dom₁ j) = fe j ∧ G₀.eval (H.dom₁ j) = fo j := by
      by_contra hNotBoth
      push Not at hNotBoth
      refine hjNotLoss (Finset.mem_filter.mpr ⟨hjAgree, ?_⟩)
      by_cases h1 : F₀.eval (H.dom₁ j) = fe j
      · exact Or.inr (hNotBoth h1)
      · exact Or.inl h1
    let lo := w₀ ⟨2 * j.val, by omega⟩
    let hi := w₀ ⟨2 * j.val + 1, by omega⟩
    let x := H.dom₀ ⟨2 * j.val, by omega⟩
    rcases Nat.mod_two_eq_zero_or_one i.val with h0 | h1
    · have hiEq : i = ⟨2 * j.val, by omega⟩ := Fin.ext (by dsimp only [j]; omega)
      rw [hiEq, cwyzLiftPoly_eval, ← H.hhalve j, hFG.1, hFG.2]
      dsimp only [fe, fo]
      calc lo + x * (lo + hi) + x * (lo + hi)
          = lo + (x * (lo + hi) + x * (lo + hi)) := by ring
        _ = lo := by rw [char2_add_self, add_zero]
    · have hiEq : i = ⟨2 * j.val + 1, by omega⟩ := Fin.ext (by dsimp only [j]; omega)
      rw [hiEq, cwyzLiftPoly_eval, H.hpair j, cwyzSubspaceStep_add_one, ← H.hhalve j, hFG.1, hFG.2]
      dsimp only [fe, fo]
      calc lo + x * (lo + hi) + (x + 1) * (lo + hi)
          = (lo + lo) + hi + (x * (lo + hi) + x * (lo + hi)) := by ring
        _ = hi := by rw [char2_add_self lo, char2_add_self (x * (lo + hi))]; simp

end Char2Pullback

/-- `s`-level characteristic-2 domain-halving tower from `2^s * n_s` down to `n_s` points,
indexed directly by its top-level evaluation domain `dom₀ : Fin (2^s * n_s) → F`. -/
inductive CwyzHalvingTower (F : Type*) [Field F] (n_s : ℕ) :
    (s : ℕ) → (Fin (2 ^ s * n_s) → F) → Type _ where
  | base (dom : Fin (2 ^ 0 * n_s) → F) (hInj : Function.Injective dom) :
      CwyzHalvingTower F n_s 0 dom
  | step {s : ℕ} {tailDom : Fin (2 ^ s * n_s) → F}
      (head : CwyzHalvingStep F (2 ^ s * n_s))
      (tail : CwyzHalvingTower F n_s s tailDom)
      (hGlue : head.dom₁ = tailDom) :
      CwyzHalvingTower F n_s (s + 1)
        (fun i => head.dom₀ ⟨i.val, by
          have := i.isLt
          simp [Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm] at this ⊢
          omega⟩)

namespace CwyzHalvingTower

/-- Top-level evaluation domain `Fin (2^s * n_s) → F` of a `CwyzHalvingTower`. -/
def dom₀ {F : Type*} [Field F] {n_s s : ℕ} {domTop : Fin (2 ^ s * n_s) → F}
    (_T : CwyzHalvingTower F n_s s domTop) : Fin (2 ^ s * n_s) → F :=
  domTop

/-- Terminal evaluation domain `Fin n_s → F` at the bottom of a `CwyzHalvingTower`. -/
def domTerminal {F : Type*} [Field F] {n_s : ℕ} :
    {s : ℕ} → {domTop : Fin (2 ^ s * n_s) → F} → CwyzHalvingTower F n_s s domTop → (Fin n_s → F)
  | 0, _, .base dom _ => fun i => dom ⟨i.val, by simp⟩
  | _ + 1, _, .step _ tail _ => tail.domTerminal

/-- One-level folded word along `head : CwyzHalvingStep F m` at challenge `(α, β)`. -/
def foldStepWord {F : Type*} [Field F] {m : ℕ}
    (head : CwyzHalvingStep F m) (w : Fin (2 * m) → F) (α β : F) : Fin m → F :=
  fun j => cwyzFoldPair (w ⟨2 * j.val, by omega⟩) (w ⟨2 * j.val + 1, by omega⟩)
    (head.dom₀ ⟨2 * j.val, by omega⟩) (head.dom₁ j) α β

/-- `s`-round iterated folded word at the bottom of a `CwyzHalvingTower`. -/
def foldWord {F : Type*} [Field F] {n_s : ℕ} :
    {s : ℕ} → {domTop : Fin (2 ^ s * n_s) → F} →
    (T : CwyzHalvingTower F n_s s domTop) →
    (Fin (2 ^ s * n_s) → F) → (Fin s → F × F) → (Fin n_s → F)
  | 0, _, .base _ _, w₀, _ => fun i => w₀ ⟨i.val, by simp⟩
  | _ + 1, _, .step head tail _, w₀, ch =>
      let wCast : Fin (2 * (2 ^ _ * n_s)) → F := fun i =>
        w₀ ⟨i.val, by have := i.isLt; simp [Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm] at this ⊢; omega⟩
      tail.foldWord (foldStepWord head wCast (ch 0).1 (ch 0).2) (ch ∘ Fin.succ)

/-- Conjunction of non-exceptionality (`¬ CwyzExceptional`) across all `s` halving levels,
with degree ceiling `2^(s - 1 - l) * d_s` and threshold `A l` at level `l < s`. -/
def AllLevelsNonExceptional {F : Type*} [Field F] [DecidableEq F] {n_s : ℕ} :
    {s : ℕ} → {domTop : Fin (2 ^ s * n_s) → F} →
    (T : CwyzHalvingTower F n_s s domTop) →
    (d_s : ℕ) → (Fin s → ℕ) → (Fin (2 ^ s * n_s) → F) → (Fin s → F × F) → Prop
  | 0, _, .base _ _, _, _, _, _ => True
  | s + 1, _, .step head tail _, d_s, A, w₀, ch =>
      let wCast : Fin (2 * (2 ^ s * n_s)) → F := fun i =>
        w₀ ⟨i.val, by have := i.isLt; simp [Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm] at this ⊢; omega⟩
      let fe : Fin (2 ^ s * n_s) → F := fun j =>
        wCast ⟨2 * j.val, by omega⟩ +
          head.dom₀ ⟨2 * j.val, by omega⟩ *
            (wCast ⟨2 * j.val, by omega⟩ + wCast ⟨2 * j.val + 1, by omega⟩)
      let fo : Fin (2 ^ s * n_s) → F := fun j =>
        wCast ⟨2 * j.val, by omega⟩ + wCast ⟨2 * j.val + 1, by omega⟩
      (¬ CwyzExceptional head.dom₁ fe fo (2 ^ s * d_s) (A 0) (ch 0).1 (ch 0).2) ∧
      tail.AllLevelsNonExceptional d_s (A ∘ Fin.succ)
        (foldStepWord head wCast (ch 0).1 (ch 0).2) (ch ∘ Fin.succ)

/-- Minimum surviving agreement budget required at every halving level `l < s`:
after `s - 1 - l` backward pullbacks from `B_s`, the miss set at level `l + 1` has size at most
`2^(s - 1 - l) * B_s.card + (2^(s - l) - 2)`, leaving at least `A l` agreeing points in
`2^(s - 1 - l) * n_s`. -/
def BudgetsValid {n_s : ℕ} (s b_s : ℕ) (A : Fin s → ℕ) : Prop :=
  ∀ l : Fin s,
    A l + (2 ^ (s - 1 - l.val) * b_s + (2 ^ (s - l.val) - 2)) ≤ 2 ^ (s - 1 - l.val) * n_s

/-- Every `CwyzHalvingTower` has an injective top-level (and hence every intermediate) evaluation
domain, inherited from `CwyzHalvingStep.hdom₀` and `CwyzHalvingTower.base`. -/
theorem dom₀_injective {F : Type*} [Field F] {n_s : ℕ} :
    ∀ {s : ℕ} {domTop : Fin (2 ^ s * n_s) → F} (T : CwyzHalvingTower F n_s s domTop),
      Function.Injective T.dom₀
  | 0, _, .base _ hInj => hInj
  | _ + 1, _, .step head _ _ => fun _ _ h => Fin.ext (Fin.mk.inj (head.hdom₀ h))

/-- Per-level unique-decoding regime `deg_l + 1 ≤ m_l`, `A l ≤ m_l`, and
`2 * (m_l - A l) < m_l - (deg_l + 1)` across all `s` halving levels
(`m_l = 2^(s - 1 - l) * n_s`, `deg_l = 2^(s - 1 - l) * d_s`). -/
def UdrBudgets {n_s : ℕ} (s d_s : ℕ) (A : Fin s → ℕ) : Prop :=
  ∀ l : Fin s,
    let m := 2 ^ (s - 1 - l.val) * n_s
    let deg := 2 ^ (s - 1 - l.val) * d_s
    deg + 1 ≤ m ∧ A l ≤ m ∧ 2 * (m - A l) < m - (deg + 1)

/-- Per-level `[CWYZ26]` line-exception factor `lineEx_l + 1` bounding bad `(α, β)` pairs by
`levelBadFactor n_s s d_s A l * |F|` at halving level `l < s`. -/
def levelBadFactor (n_s s d_s : ℕ) (A : Fin s → ℕ) (l : Fin s) : ℕ :=
  let m := 2 ^ (s - 1 - l.val) * n_s
  let deg := 2 ^ (s - 1 - l.val) * d_s
  let height := m / (2 * A l - (deg + 1) + 1 - m)
  (deg + 1) * height + (m - (deg + 1)) + 1

end CwyzHalvingTower

/-- **`[CWYZ26]` `s`-Round `HalvingTower` Backward Extraction (`cwyz26_tower_backward_extract`):**
Given a terminal polynomial `P_s` of degree `≤ d_s` (`1 ≤ d_s`) agreeing with the `s`-folded word
`T.foldWord w₀ ch` outside `B_s : Finset (Fin n_s)`, valid per-level agreement budgets
`CwyzHalvingTower.BudgetsValid s B_s.card A`, and `s` non-exceptional halving challenges
`T.AllLevelsNonExceptional d_s A w₀ ch`, inductively pulls back across all `s` characteristic-2
novel-basis halving steps to produce a top-level polynomial `P₀ : F[X]` of degree `≤ 2^s * d_s`
and a top-level disagreement set `B₀ : Finset (Fin (2^s * n_s))` satisfying
**`B₀.card ≤ 2^s * B_s.card + (2^(s + 1) - 2)`** (and `≤ 2^(s + 1) - 2` when `B_s = ∅`) such that
`P₀.eval (T.dom₀ i) = w₀ i` for every `i ∉ B₀`! -/
theorem cwyz26_tower_backward_extract
    {F : Type*} [Field F] [CharP F 2] [DecidableEq F]
    {n_s : ℕ} :
    ∀ {s : ℕ} {domTop : Fin (2 ^ s * n_s) → F}
      (T : CwyzHalvingTower F n_s s domTop) {d_s : ℕ} (hd : 1 ≤ d_s)
      (w₀ : Fin (2 ^ s * n_s) → F) (ch : Fin s → F × F)
      (A : Fin s → ℕ) (B_s : Finset (Fin n_s)) (P_s : F[X])
      (hPsDeg : P_s.natDegree ≤ d_s)
      (hTermAgree : ∀ j : Fin n_s, j ∉ B_s → P_s.eval (T.domTerminal j) = T.foldWord w₀ ch j)
      (hBudgets : CwyzHalvingTower.BudgetsValid (n_s := n_s) s B_s.card A)
      (hNoEx : T.AllLevelsNonExceptional d_s A w₀ ch),
      ∃ (P₀ : F[X]) (B₀ : Finset (Fin (2 ^ s * n_s))),
        P₀.natDegree ≤ 2 ^ s * d_s ∧
        B₀.card ≤ 2 ^ s * B_s.card + (2 ^ (s + 1) - 2) ∧
        ∀ i : Fin (2 ^ s * n_s), i ∉ B₀ → P₀.eval (T.dom₀ i) = w₀ i
  | 0, _, .base dom _, _, _, w₀, ch, _, B_s, P_s, hPsDeg, hTermAgree, _, _ => by
    let castFin : Fin n_s ↪ Fin (2 ^ 0 * n_s) :=
      ⟨fun j => ⟨j.val, by simp⟩, fun j₁ j₂ h => Fin.ext (Fin.mk.inj h)⟩
    refine ⟨P_s, B_s.map castFin, by simpa using hPsDeg, ?_, ?_⟩
    · simp
    · intro i hiNot
      let j : Fin n_s := ⟨i.val, by have := i.isLt; simp at this; exact this⟩
      have hjNot : j ∉ B_s := fun hj => hiNot (Finset.mem_map.mpr ⟨j, hj, Fin.ext rfl⟩)
      exact hTermAgree j hjNot
  | s + 1, _, .step head tail hGlue, d_s, hd, w₀, ch, A, B_s, P_s, hPsDeg, hTermAgree, hBudgets, hNoEx => by
    let wCast : Fin (2 * (2 ^ s * n_s)) → F := fun i =>
      w₀ ⟨i.val, by have := i.isLt; simp [Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm] at this ⊢; omega⟩
    let w₁ := CwyzHalvingTower.foldStepWord head wCast (ch 0).1 (ch 0).2
    have hSubBudgets : CwyzHalvingTower.BudgetsValid (n_s := n_s) s B_s.card (A ∘ Fin.succ) := by
      intro l
      have hl : A l.succ + (2 ^ (s + 1 - 1 - l.succ.val) * B_s.card + (2 ^ (s + 1 - l.succ.val) - 2)) ≤
          2 ^ (s + 1 - 1 - l.succ.val) * n_s := hBudgets l.succ
      have h1 : s + 1 - 1 - l.succ.val = s - 1 - l.val := by simp only [Fin.val_succ]; omega
      have h2 : s + 1 - l.succ.val = s - l.val := by simp only [Fin.val_succ]; omega
      rw [h1, h2] at hl
      exact hl
    obtain ⟨P₁, B₁, hP₁Deg, hB₁Card, hP₁Agree⟩ :=
      cwyz26_tower_backward_extract tail hd w₁ (ch ∘ Fin.succ) (A ∘ Fin.succ) B_s P_s
        hPsDeg hTermAgree hSubBudgets hNoEx.2
    have hdLevel : 1 ≤ 2 ^ s * d_s :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.ne_of_gt (Nat.two_pow_pos s)) (by omega))
    have hB0Budget := hBudgets 0
    simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel] at hB0Budget
    have hSdiffCard : A 0 ≤ ((Finset.univ : Finset (Fin (2 ^ s * n_s))) \ B₁).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ B₁), Finset.card_univ, Fintype.card_fin]
      omega
    have hAgreeSdiff : ∀ j ∈ (Finset.univ : Finset (Fin (2 ^ s * n_s))) \ B₁,
        P₁.eval (head.dom₁ j) = w₁ j := by
      intro j hj
      rw [hGlue]
      exact hP₁Agree j (Finset.mem_sdiff.mp hj).2
    obtain ⟨F₀, G₀, B₀Raw, hLiftDeg, _, hB₀RawCard, hLiftAgree⟩ :=
      cwyz26_halving_pullback_step head hdLevel wCast w₁ (ch 0).1 (ch 0).2
        Finset.univ B₁ P₁ hP₁Deg (fun _ _ => rfl) hAgreeSdiff hSdiffCard hNoEx.1
    let toTop : Fin (2 * (2 ^ s * n_s)) ↪ Fin (2 ^ (s + 1) * n_s) :=
      ⟨fun i => ⟨i.val, by have := i.isLt; simp [Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm] at this ⊢; omega⟩,
       fun i₁ i₂ h => Fin.ext (Fin.mk.inj h)⟩
    refine ⟨cwyzLiftPoly head.a F₀ G₀, B₀Raw.map toTop, ?_, ?_, ?_⟩
    · have hPowMul : 2 * (2 ^ s * d_s) = 2 ^ (s + 1) * d_s := by
        rw [Nat.pow_succ]; ring
      exact hLiftDeg.trans (le_of_eq hPowMul)
    · rw [Finset.card_map]
      have hTwoPos : 2 ≤ 2 ^ (s + 1) := by
        rw [Nat.pow_succ]
        have := Nat.two_pow_pos s
        omega
      have hStepArith :
          2 * ((2 ^ s * B_s.card + (2 ^ (s + 1) - 2)) + 1) =
            2 ^ (s + 1) * B_s.card + (2 ^ (s + 2) - 2) := by
        have hP1 : 2 * (2 ^ s * B_s.card) = 2 ^ (s + 1) * B_s.card := by
          rw [Nat.pow_succ]; ring
        have hP2 : 2 ^ (s + 2) = 2 * 2 ^ (s + 1) := by
          rw [Nat.pow_succ 2 (s + 1), Nat.mul_comm]
        omega
      calc
        B₀Raw.card ≤ 2 * (B₁.card + 1) := hB₀RawCard
        _ ≤ 2 * ((2 ^ s * B_s.card + (2 ^ (s + 1) - 2)) + 1) :=
              Nat.mul_le_mul_left 2 (Nat.add_le_add_right hB₁Card 1)
        _ = 2 ^ (s + 1) * B_s.card + (2 ^ (s + 2) - 2) := hStepArith
    · intro i hiNot
      let iRaw : Fin (2 * (2 ^ s * n_s)) :=
        ⟨i.val, by have := i.isLt; simp [Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm] at this ⊢; omega⟩
      have hiRawNot : iRaw ∉ B₀Raw := fun hIn =>
        hiNot (Finset.mem_map.mpr ⟨iRaw, hIn, Fin.ext rfl⟩)
      exact hLiftAgree iRaw (Finset.mem_univ _) hiRawNot

/-- Zero-terminal-error corollary of `cwyz26_tower_backward_extract`: when `B_s = ∅` (exact terminal
codeword `P_s`), the `s`-round backward extraction miss set satisfies `B₀.card ≤ 2 ^ (s + 1) - 2`. -/
theorem cwyz26_tower_backward_extract_exact_terminal
    {F : Type*} [Field F] [CharP F 2] [DecidableEq F]
    {n_s s d_s : ℕ} {domTop : Fin (2 ^ s * n_s) → F}
    (T : CwyzHalvingTower F n_s s domTop) (hd : 1 ≤ d_s)
    (w₀ : Fin (2 ^ s * n_s) → F) (ch : Fin s → F × F)
    (A : Fin s → ℕ) (P_s : F[X]) (hPsDeg : P_s.natDegree ≤ d_s)
    (hTermExact : ∀ j : Fin n_s, P_s.eval (T.domTerminal j) = T.foldWord w₀ ch j)
    (hBudgets : CwyzHalvingTower.BudgetsValid (n_s := n_s) s 0 A)
    (hNoEx : T.AllLevelsNonExceptional d_s A w₀ ch) :
    ∃ (P₀ : F[X]) (B₀ : Finset (Fin (2 ^ s * n_s))),
      P₀.natDegree ≤ 2 ^ s * d_s ∧
      B₀.card ≤ 2 ^ (s + 1) - 2 ∧
      ∀ i : Fin (2 ^ s * n_s), i ∉ B₀ → P₀.eval (T.dom₀ i) = w₀ i := by
  obtain ⟨P₀, B₀, hDeg, hCard, hAgree⟩ :=
    cwyz26_tower_backward_extract T hd w₀ ch A ∅ P_s hPsDeg
      (fun j _ => hTermExact j) (by simpa using hBudgets) hNoEx
  exact ⟨P₀, B₀, hDeg, by simpa using hCard, hAgree⟩

private theorem adaptive_schedule_bad_card_le
    {α : Type} [Fintype α] [DecidableEq α] :
    ∀ {s : ℕ} (ExLayer : ∀ l : Fin s, (Fin l.val → α) → Finset α)
      (b : Fin s → ℕ)
      (_hEx : ∀ (l : Fin s) (pref : Fin l.val → α), (ExLayer l pref).card ≤ b l),
      (Finset.univ.filter fun ch : Fin s → α =>
        ∃ l : Fin s, ch l ∈ ExLayer l (fun r => ch ⟨r.val, lt_trans r.isLt l.isLt⟩)).card ≤
        (∑ l : Fin s, b l) * Fintype.card α ^ (s - 1) := by
  intro s
  induction s with
  | zero =>
    intro ExLayer b _
    have hEmpty : (Finset.univ.filter fun ch : Fin 0 → α =>
        ∃ l : Fin 0, ch l ∈ ExLayer l (fun r => ch ⟨r.val, lt_trans r.isLt l.isLt⟩)) = ∅ := by
      ext ch
      simp
    rw [hEmpty]
    simp
  | succ s ih =>
    intro ExLayer b hEx
    let BadAll := Finset.univ.filter fun ch : Fin (s + 1) → α =>
      ∃ l : Fin (s + 1), ch l ∈ ExLayer l (fun r => ch ⟨r.val, lt_trans r.isLt l.isLt⟩)
    let Ex₀ : Finset α := ExLayer 0 Fin.elim0
    let ExTail : α → ∀ l : Fin s, (Fin l.val → α) → Finset α :=
      fun a₀ l pref => ExLayer l.succ (Fin.cons a₀ pref)
    let BadTail : α → Finset (Fin s → α) := fun a₀ =>
      Finset.univ.filter fun tail : Fin s → α =>
        ∃ l : Fin s, tail l ∈ ExTail a₀ l (fun r => tail ⟨r.val, lt_trans r.isLt l.isLt⟩)
    let pack : α × (Fin s → α) → (Fin (s + 1) → α) := fun q => Fin.cons q.1 q.2
    have hSub : BadAll ⊆
        ((Ex₀ ×ˢ (Finset.univ : Finset (Fin s → α))) ∪
          (Finset.univ : Finset α).biUnion (fun a₀ => (BadTail a₀).image (fun t => (a₀, t)))).image
          pack := by
      intro ch hch
      obtain ⟨l, hl⟩ := (Finset.mem_filter.mp hch).2
      refine Finset.mem_image.mpr ⟨(ch 0, ch ∘ Fin.succ), ?_, Fin.cons_self_tail ch⟩
      refine Fin.cases (motive := fun l : Fin (s + 1) =>
        ch l ∈ ExLayer l (fun r => ch ⟨r.val, lt_trans r.isLt l.isLt⟩) → _) ?_ ?_ l hl
      · intro h0
        have hpref : (fun r : Fin (0 : Fin (s + 1)).val =>
            ch ⟨r.val, lt_trans r.isLt (0 : Fin (s + 1)).isLt⟩) = Fin.elim0 :=
          funext fun r => Fin.elim0 r
        rw [hpref] at h0
        exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨h0, Finset.mem_univ _⟩)
      · intro l' hl'
        have hpref : (fun r : Fin l'.succ.val =>
            ch ⟨r.val, lt_trans r.isLt l'.succ.isLt⟩) =
            Fin.cons (ch 0) (fun r : Fin l'.val =>
              (ch ∘ Fin.succ) ⟨r.val, lt_trans r.isLt l'.isLt⟩) := by
          funext r
          refine Fin.cases rfl (fun _ => rfl) r
        rw [hpref] at hl'
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨ch 0, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨ch ∘ Fin.succ, ?_, rfl⟩⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l', hl'⟩
    have hFirst : (Ex₀ ×ˢ (Finset.univ : Finset (Fin s → α))).card ≤
        b 0 * Fintype.card α ^ s := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (hEx 0 Fin.elim0)
    have hSecond :
        ((Finset.univ : Finset α).biUnion
          (fun a₀ => (BadTail a₀).image (fun t => (a₀, t)))).card ≤
          (∑ l : Fin s, b l.succ) * Fintype.card α ^ s := by
      rcases s with _ | m
      · have hBiEmpty :
            (Finset.univ : Finset α).biUnion
              (fun a₀ => (BadTail a₀).image (fun t => (a₀, t))) = ∅ := by
          ext p
          simp [BadTail]
        rw [hBiEmpty]
        simp
      · have hTailBound : ∀ a₀ : α,
            (BadTail a₀).card ≤ (∑ l : Fin (m + 1), b l.succ) * Fintype.card α ^ m :=
          fun a₀ => ih (ExTail a₀) (fun l => b l.succ) (fun l pref => hEx l.succ (Fin.cons a₀ pref))
        calc
          ((Finset.univ : Finset α).biUnion
            (fun a₀ => (BadTail a₀).image (fun t => (a₀, t)))).card
              ≤ ∑ a₀ : α, ((BadTail a₀).image (fun t => (a₀, t))).card := Finset.card_biUnion_le
          _ ≤ ∑ _a₀ : α, (∑ l : Fin (m + 1), b l.succ) * Fintype.card α ^ m :=
                Finset.sum_le_sum fun a₀ _ => Finset.card_image_le.trans (hTailBound a₀)
          _ = (∑ l : Fin (m + 1), b l.succ) * Fintype.card α ^ (m + 1) := by
                rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, pow_succ]
                ring
    calc
      BadAll.card
          ≤ ((Ex₀ ×ˢ (Finset.univ : Finset (Fin s → α))) ∪
              (Finset.univ : Finset α).biUnion
                (fun a₀ => (BadTail a₀).image (fun t => (a₀, t)))).card :=
            (Finset.card_le_card hSub).trans Finset.card_image_le
      _ ≤ (Ex₀ ×ˢ (Finset.univ : Finset (Fin s → α))).card +
            ((Finset.univ : Finset α).biUnion
              (fun a₀ => (BadTail a₀).image (fun t => (a₀, t)))).card := Finset.card_union_le _ _
      _ ≤ b 0 * Fintype.card α ^ s + (∑ l : Fin s, b l.succ) * Fintype.card α ^ s :=
            Nat.add_le_add hFirst hSecond
      _ = (∑ l : Fin (s + 1), b l) * Fintype.card α ^ ((s + 1) - 1) := by
            rw [Fin.sum_univ_succ, Nat.add_sub_cancel, add_mul]

open Classical in
/-- **Unconditional Multi-Round `CwyzExceptional` Bad-Challenge Bound Across `CwyzHalvingTower`
(`cwyz26_tower_exceptional_challenges_bound`):**
For any `s`-level `CwyzHalvingTower`, committed word `w₀`, and per-level UDR budgets `A`, there
are adaptive per-round exceptional sets `ExLayer l pref ⊆ F × F` of cardinality at most
`levelBadFactor n_s s d_s A l * |F|` (so the full bad schedule set in `Fin s → F × F` has
cardinality at most `(∑ l, levelBadFactor n_s s d_s A l) * |F| * (|F|^2)^(s - 1)`) outside which
`T.AllLevelsNonExceptional d_s A w₀ ch` holds unconditionally. -/
theorem cwyz26_tower_exceptional_challenges_bound
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n_s : ℕ} :
    ∀ {s : ℕ} {domTop : Fin (2 ^ s * n_s) → F}
      (T : CwyzHalvingTower F n_s s domTop) {d_s : ℕ} (hd : 1 ≤ d_s)
      (w₀ : Fin (2 ^ s * n_s) → F) (A : Fin s → ℕ)
      (hUdr : CwyzHalvingTower.UdrBudgets (n_s := n_s) s d_s A),
      ∃ (ExLayer : ∀ l : Fin s, (Fin l.val → F × F) → Finset (F × F)),
        (∀ (l : Fin s) (pref : Fin l.val → F × F),
          (ExLayer l pref).card ≤
            CwyzHalvingTower.levelBadFactor n_s s d_s A l * Fintype.card F) ∧
        (∀ ch : Fin s → F × F,
          (∀ l : Fin s, ch l ∉ ExLayer l (fun r => ch ⟨r.val, lt_trans r.isLt l.isLt⟩)) →
          T.AllLevelsNonExceptional d_s A w₀ ch) ∧
        (Finset.univ.filter fun ch : Fin s → F × F =>
          ¬ T.AllLevelsNonExceptional d_s A w₀ ch).card ≤
          (∑ l : Fin s, CwyzHalvingTower.levelBadFactor n_s s d_s A l) *
            Fintype.card F * (Fintype.card F ^ 2) ^ (s - 1) := by
  suffices hCore :
      ∀ {s : ℕ} {domTop : Fin (2 ^ s * n_s) → F}
        (T : CwyzHalvingTower F n_s s domTop) {d_s : ℕ} (hd : 1 ≤ d_s)
        (w₀ : Fin (2 ^ s * n_s) → F) (A : Fin s → ℕ)
        (hUdr : CwyzHalvingTower.UdrBudgets (n_s := n_s) s d_s A),
        ∃ (ExLayer : ∀ l : Fin s, (Fin l.val → F × F) → Finset (F × F)),
          (∀ (l : Fin s) (pref : Fin l.val → F × F),
            (ExLayer l pref).card ≤
              CwyzHalvingTower.levelBadFactor n_s s d_s A l * Fintype.card F) ∧
          (∀ ch : Fin s → F × F,
            (∀ l : Fin s, ch l ∉ ExLayer l (fun r => ch ⟨r.val, lt_trans r.isLt l.isLt⟩)) →
            T.AllLevelsNonExceptional d_s A w₀ ch) by
    intro s domTop T d_s hd w₀ A hUdr
    obtain ⟨ExLayer, hCard, hOk⟩ := hCore T hd w₀ A hUdr
    refine ⟨ExLayer, hCard, hOk, ?_⟩
    have hSub :
        (Finset.univ.filter fun ch : Fin s → F × F =>
          ¬ T.AllLevelsNonExceptional d_s A w₀ ch) ⊆
        (Finset.univ.filter fun ch : Fin s → F × F =>
          ∃ l : Fin s, ch l ∈ ExLayer l (fun r => ch ⟨r.val, lt_trans r.isLt l.isLt⟩)) := by
      intro ch hch
      have hNot := (Finset.mem_filter.mp hch).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ ch, ?_⟩
      by_contra hNone
      push Not at hNone
      exact hNot (hOk ch hNone)
    have hUnion := adaptive_schedule_bad_card_le ExLayer
      (fun l => CwyzHalvingTower.levelBadFactor n_s s d_s A l * Fintype.card F) hCard
    have hCardProd : Fintype.card (F × F) = Fintype.card F ^ 2 := by
      rw [Fintype.card_prod, sq]
    rw [hCardProd, ← Finset.sum_mul] at hUnion
    exact (Finset.card_le_card hSub).trans hUnion
  intro s domTop T
  induction T with
  | base dom hInj =>
    intro d_s _ w₀ A _
    refine ⟨fun l => Fin.elim0 l, fun l => Fin.elim0 l, fun _ _ => True.intro⟩
  | @step s tailDom head tail hGlue ih =>
    intro d_s hd w₀ A hUdr
    let wCast : Fin (2 * (2 ^ s * n_s)) → F := fun i =>
      w₀ ⟨i.val, by have := i.isLt; simp [Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm] at this ⊢; omega⟩
    let fe : Fin (2 ^ s * n_s) → F := fun j =>
      wCast ⟨2 * j.val, by omega⟩ +
        head.dom₀ ⟨2 * j.val, by omega⟩ *
          (wCast ⟨2 * j.val, by omega⟩ + wCast ⟨2 * j.val + 1, by omega⟩)
    let fo : Fin (2 ^ s * n_s) → F := fun j =>
      wCast ⟨2 * j.val, by omega⟩ + wCast ⟨2 * j.val + 1, by omega⟩
    have hDom₁Inj : Function.Injective head.dom₁ := by
      rw [hGlue]
      exact CwyzHalvingTower.dom₀_injective tail
    have hdLevel : 1 ≤ 2 ^ s * d_s :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.ne_of_gt (Nat.two_pow_pos s)) (by omega))
    have h0 := hUdr 0
    simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel] at h0
    obtain ⟨hdn0, hALe0, hUdr0⟩ := h0
    let e₀ := 2 ^ s * n_s - A 0
    have hCardFin : Fintype.card (Fin (2 ^ s * n_s)) = 2 ^ s * n_s := Fintype.card_fin _
    have hSubEq2 : 2 ^ s * n_s - e₀ = A 0 := by dsimp only [e₀]; omega
    let Ex₀ : Finset (F × F) :=
      Finset.univ.filter fun p : F × F => CwyzExceptional head.dom₁ fe fo (2 ^ s * d_s) (A 0) p.1 p.2
    have hEx₀Card : Ex₀.card ≤
        CwyzHalvingTower.levelBadFactor n_s (s + 1) d_s A 0 * Fintype.card F := by
      have hB := cwyz26_exceptional_udr_badPairs_bound (e := e₀) hDom₁Inj hdLevel
        (by rw [hCardFin]; exact hdn0) (by rw [hCardFin]; exact hUdr0) fe fo
      dsimp only [Ex₀, CwyzHalvingTower.levelBadFactor] at hB ⊢
      simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel]
      rw [hCardFin, hSubEq2] at hB
      exact hB
    have hUdrTail : CwyzHalvingTower.UdrBudgets (n_s := n_s) s d_s (A ∘ Fin.succ) := by
      intro l
      have hl := hUdr l.succ
      dsimp only [CwyzHalvingTower.UdrBudgets, Function.comp_apply] at hl ⊢
      have hIdx : s + 1 - 1 - l.succ.val = s - 1 - l.val := by
        simp only [Fin.val_succ]; omega
      rwa [hIdx] at hl
    choose ExTail hExTailCard hExTailOk using fun p₀ : F × F =>
      ih hd (CwyzHalvingTower.foldStepWord head wCast p₀.1 p₀.2) (A ∘ Fin.succ) hUdrTail
    let ExLayer : ∀ l : Fin (s + 1), (Fin l.val → F × F) → Finset (F × F) := fun l pref =>
      if hl0 : l.val = 0 then
        Ex₀
      else
        let p₀ : F × F := pref ⟨0, Nat.pos_of_ne_zero hl0⟩
        let lPred : Fin s := ⟨l.val - 1, by omega⟩
        let prefTail : Fin lPred.val → F × F :=
          fun r => pref ⟨r.val + 1, by have h := r.isLt; dsimp [lPred] at h; omega⟩
        ExTail p₀ lPred prefTail
    refine ⟨ExLayer, ?_, ?_⟩
    · intro l pref
      dsimp only [ExLayer]
      split_ifs with hl0
      · have hlEq : l = 0 := Fin.ext hl0
        subst hlEq
        exact hEx₀Card
      · let lPred : Fin s := ⟨l.val - 1, by omega⟩
        have hSuccEq : lPred.succ = l := Fin.ext (by dsimp [lPred]; omega)
        have hFacEq : CwyzHalvingTower.levelBadFactor n_s s d_s (A ∘ Fin.succ) lPred =
            CwyzHalvingTower.levelBadFactor n_s (s + 1) d_s A l := by
          rw [← hSuccEq]
          dsimp only [CwyzHalvingTower.levelBadFactor, Function.comp_apply]
          have hIdx : s + 1 - 1 - lPred.succ.val = s - 1 - lPred.val := by
            simp only [Fin.val_succ]; omega
          rw [hIdx]
        rw [← hFacEq]
        exact hExTailCard _ lPred _
    · intro ch hNoEx
      have h0Not : ¬ CwyzExceptional head.dom₁ fe fo (2 ^ s * d_s) (A 0) (ch 0).1 (ch 0).2 := by
        intro hBad0
        have h0 := hNoEx 0
        dsimp only [ExLayer, ↓reduceDIte] at h0
        exact h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ (ch 0), hBad0⟩)
      have hTailNoEx : ∀ l' : Fin s,
          (ch ∘ Fin.succ) l' ∉ ExTail (ch 0) l'
            (fun r => (ch ∘ Fin.succ) ⟨r.val, lt_trans r.isLt l'.isLt⟩) := by
        intro l'
        have hSucc := hNoEx l'.succ
        dsimp only [ExLayer] at hSucc
        have hNe0 : l'.succ.val ≠ 0 := Nat.succ_ne_zero l'.val
        simp only [hNe0, ↓reduceDIte] at hSucc
        exact hSucc
      exact ⟨h0Not, hExTailOk (ch 0) (ch ∘ Fin.succ) hTailNoEx⟩

open Classical in
/-- **`[CWYZ26]` `s`-Round `HalvingTower` Extraction Outside Bounded Bad Challenges
(`cwyz26_tower_extract_or_bad_event`):**
Composes `cwyz26_tower_exceptional_challenges_bound` (built on `cwyz26_exceptional_udr_badPairs_bound`,
uniting `cwyz26_affine_combiner_udr_badPairs_bound` and `cwyz26_exceptional_sharedClose_card_le`)
with `cwyz26_tower_backward_extract` across all `s` characteristic-2 novel-basis halving levels,
discharging `AllLevelsNonExceptional` completely!

For any committed top-level word `w₀` and per-level UDR budgets `A`, there exist adaptive
per-round exceptional sets `ExLayer` (`|ExLayer l pref| ≤ levelBadFactor n_s s d_s A l * |F|`) and
an explicit pre-terminal bad schedule set `BadCh : Finset (Fin s → F × F)` (depending only on
`T`, `d_s`, `A`, and `w₀`, independent of `P_s` and `B_s`) of size at most
`(∑ l, levelBadFactor n_s s d_s A l) * |F| * (|F|^2)^(s - 1)` out of `(|F|^2)^s`, such that for
every challenge schedule `ch` and every terminal witness `(P_s, B_s)` agreeing with
`T.foldWord w₀ ch` outside `B_s` under `BudgetsValid s B_s.card A`:
**either** `ch ∈ BadCh`, **or** `w₀` agrees with a degree-`≤ 2^s * d_s` polynomial `P₀` outside a
miss set `B₀` of size `≤ 2^s * B_s.card + (2^(s + 1) - 2)`!

As a fraction of all schedules, `BadCh` is at most `(∑ l, levelBadFactor n_s s d_s A l) / |F|`,
and each `levelBadFactor` is at least the level's block length minus its degree bound. The
statement is over an abstract tower: it is not instantiated at any domain the executable code
uses. -/
theorem cwyz26_tower_extract_or_bad_event
    {F : Type} [Field F] [CharP F 2] [Fintype F] [DecidableEq F]
    {n_s s d_s : ℕ} {domTop : Fin (2 ^ s * n_s) → F}
    (T : CwyzHalvingTower F n_s s domTop) (hd : 1 ≤ d_s)
    (w₀ : Fin (2 ^ s * n_s) → F) (A : Fin s → ℕ)
    (hUdr : CwyzHalvingTower.UdrBudgets (n_s := n_s) s d_s A) :
    ∃ (BadCh : Finset (Fin s → F × F))
      (ExLayer : ∀ l : Fin s, (Fin l.val → F × F) → Finset (F × F)),
      BadCh.card ≤
        (∑ l : Fin s, CwyzHalvingTower.levelBadFactor n_s s d_s A l) *
          Fintype.card F * (Fintype.card F ^ 2) ^ (s - 1) ∧
      (∀ (l : Fin s) (pref : Fin l.val → F × F),
        (ExLayer l pref).card ≤
          CwyzHalvingTower.levelBadFactor n_s s d_s A l * Fintype.card F) ∧
      ∀ (ch : Fin s → F × F),
        (ch ∈ BadCh ↔
          ∃ l : Fin s, ch l ∈ ExLayer l (fun r => ch ⟨r.val, lt_trans r.isLt l.isLt⟩)) ∧
        ∀ (B_s : Finset (Fin n_s)) (P_s : F[X]),
          P_s.natDegree ≤ d_s →
          (∀ j : Fin n_s, j ∉ B_s → P_s.eval (T.domTerminal j) = T.foldWord w₀ ch j) →
          CwyzHalvingTower.BudgetsValid (n_s := n_s) s B_s.card A →
          ch ∈ BadCh ∨
          ∃ (P₀ : F[X]) (B₀ : Finset (Fin (2 ^ s * n_s))),
            P₀.natDegree ≤ 2 ^ s * d_s ∧
            B₀.card ≤ 2 ^ s * B_s.card + (2 ^ (s + 1) - 2) ∧
            ∀ i : Fin (2 ^ s * n_s), i ∉ B₀ → P₀.eval (T.dom₀ i) = w₀ i := by
  obtain ⟨ExLayer, hExCard, hOk, _⟩ :=
    cwyz26_tower_exceptional_challenges_bound T hd w₀ A hUdr
  let BadCh : Finset (Fin s → F × F) :=
    Finset.univ.filter fun ch : Fin s → F × F =>
      ∃ l : Fin s, ch l ∈ ExLayer l (fun r => ch ⟨r.val, lt_trans r.isLt l.isLt⟩)
  have hBadCard : BadCh.card ≤
      (∑ l : Fin s, CwyzHalvingTower.levelBadFactor n_s s d_s A l) *
        Fintype.card F * (Fintype.card F ^ 2) ^ (s - 1) := by
    have hU := adaptive_schedule_bad_card_le ExLayer
      (fun l => CwyzHalvingTower.levelBadFactor n_s s d_s A l * Fintype.card F) hExCard
    have hCardProd : Fintype.card (F × F) = Fintype.card F ^ 2 := by
      rw [Fintype.card_prod, sq]
    rwa [hCardProd, ← Finset.sum_mul] at hU
  refine ⟨BadCh, ExLayer, hBadCard, hExCard, fun ch => ⟨by simp [BadCh], ?_⟩⟩
  intro B_s P_s hPsDeg hTermAgree hBudgets
  by_cases hBad : ch ∈ BadCh
  · exact Or.inl hBad
  · right
    have hNoEx : T.AllLevelsNonExceptional d_s A w₀ ch := by
      refine hOk ch (fun l hl => hBad ?_)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ ch, l, hl⟩
    exact cwyz26_tower_backward_extract T hd w₀ ch A B_s P_s hPsDeg hTermAgree hBudgets hNoEx

/-! ## 4. The fold MCA with a candidate list, inside the unique-decoding radius -/

/-- The fold MCA with an explicit candidate list. Outside the exceptional challenge sets of
`reedSolomon_multiword_fold_udr_mca`, a folded word that is close to a codeword yields a
degree-`< k` vector `UStar` agreeing jointly with `f` on at least `A = n - e` points. The
statement then adds the set `CandList` of all such vectors, the Johnson bound on its size,
and a set `BadOod` of out-of-domain points off which evaluation at `α` singles out `UStar`.

Scope. The hypothesis `hUdr : 2 * e < n - (k - 1)` puts the statement inside the
unique-decoding radius. There `rsInterleaved_udr_candidate_unique` shows `CandList` has at
most one element, so the bound `CandList.card ≤ B_max`, the bound on `BadOod` and the
uniqueness clause hold for trivial reasons, and the hypothesis `hAgreeJohnson` only narrows
the theorem. The content is the first conjunct, which is `reedSolomon_multiword_fold_udr_mca`.
This is not a soundness theorem for LiftWHIR or any other protocol, and it is not a
proximity-gap result up to the Johnson radius. -/
theorem multiword_fold_udr_candidate_pinning
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {r k e : ℕ} {dom : ι → F} (hInj : Function.Injective dom)
    (hkPos : 0 < k) (hkn : k ≤ Fintype.card ι)
    (hUdr : 2 * e < Fintype.card ι - (k - 1))
    (ρ η : ℝ) (hρ : 0 < ρ) (hη : 0 < η)
    (hRate : ((k - 1 : ℕ) : ℝ) ≤ ρ * Fintype.card ι)
    (hAgreeJohnson : (Real.sqrt ρ + η) * Fintype.card ι ≤ (Fintype.card ι - e : ℕ))
    (f : Fin (2 ^ r) → ι → F) (S_ood : Finset F) :
    let n := Fintype.card ι
    let A := n - e
    let height := n / (2 * A - k + 1 - n)
    let pairExBound := k * height + (n - k)
    let B_max := ⌊1 / (2 * η * Real.sqrt ρ)⌋₊
    ∃ (ExLayer : ∀ t : Fin r, (Fin t.val → F) → Finset F),
      (∀ (t : Fin r) (pref : Fin t.val → F),
        (ExLayer t pref).card ≤ 2 ^ (r - 1 - t.val) * pairExBound) ∧
      ∀ (γ : Fin r → F),
        (∀ t : Fin r, γ t ∉ ExLayer t (fun s => γ ⟨s.val, lt_trans s.isLt t.isLt⟩)) →
        (∃ P : F[X], P.natDegree < k ∧ A ≤ (rsWordAgreeSet dom (foldWordTree r γ f) P).card) →
        ∃ (CandList : Finset (Fin (2 ^ r) → F[X])) (UStar : Fin (2 ^ r) → F[X])
          (BadOod : Finset F),
          CandList.card ≤ B_max ∧
          UStar ∈ CandList ∧
          A ≤ (rsInterleavedAgreeSet dom f UStar).card ∧
          BadOod ⊆ S_ood ∧
          BadOod.card ≤ (B_max * (B_max - 1) / 2) * (k - 1) ∧
          ∀ α ∈ S_ood \ BadOod,
            ∃! U : Fin (2 ^ r) → F[X],
              U ∈ CandList ∧ (fun m => (U m).eval α) = (fun m => (UStar m).eval α) := by
  classical
  intro n A height pairExBound B_max
  obtain ⟨ExLayer, hExLayerCard, hMca⟩ :=
    reedSolomon_multiword_fold_udr_mca hInj hkPos hkn hUdr r f
  refine ⟨ExLayer, hExLayerCard, ?_⟩
  intro γ hNoEx hFoldClose
  obtain ⟨UStar, SStar, hUStarDeg, hSStarCard, hSStarAgree⟩ := hMca γ hNoEx hFoldClose
  -- Finite universe of all `Fin (2^r) → F[X]` vectors with each coordinate in `degreeLT F k`.
  let vecEquiv : (Fin (2 ^ r) → (Fin k → F)) ≃ (Fin (2 ^ r) → Polynomial.degreeLT F k) :=
    Equiv.arrowCongr (Equiv.refl _) (Polynomial.degreeLTEquiv F k).symm
  let allBoundedVecs : Finset (Fin (2 ^ r) → F[X]) :=
    (Finset.univ : Finset (Fin (2 ^ r) → (Fin k → F))).image
      (fun c m => (vecEquiv c m).1)
  have hMemAllBounded : ∀ U : Fin (2 ^ r) → F[X],
      (∀ m, (U m).natDegree < k) ↔ U ∈ allBoundedVecs := by
    intro U
    constructor
    · intro hDeg
      have hDegLt : ∀ m, U m ∈ Polynomial.degreeLT F k := fun m => by
        rw [Polynomial.mem_degreeLT]
        exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast hDeg m)
      let c : Fin (2 ^ r) → (Fin k → F) := fun m => Polynomial.degreeLTEquiv F k ⟨U m, hDegLt m⟩
      refine Finset.mem_image.mpr ⟨c, Finset.mem_univ c, ?_⟩
      funext m
      exact congrArg Subtype.val ((Polynomial.degreeLTEquiv F k).symm_apply_apply ⟨U m, hDegLt m⟩)
    · intro hIn m
      rcases Finset.mem_image.mp hIn with ⟨c, _, rfl⟩
      have hMem := (vecEquiv c m).2
      rw [Polynomial.mem_degreeLT] at hMem
      by_cases h0 : (vecEquiv c m).1 = 0
      · simpa [h0] using hkPos
      · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hMem
  let CandList : Finset (Fin (2 ^ r) → F[X]) :=
    allBoundedVecs.filter fun U => A ≤ (rsInterleavedAgreeSet dom f U).card
  have hUStarAgreeCard : A ≤ (rsInterleavedAgreeSet dom f UStar).card := by
    have hSub : SStar ⊆ rsInterleavedAgreeSet dom f UStar := fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hSStarAgree i hi⟩
    exact hSStarCard.trans (Finset.card_le_card hSub)
  have hUStarMem : UStar ∈ CandList :=
    Finset.mem_filter.mpr ⟨(hMemAllBounded UStar).mp hUStarDeg, hUStarAgreeCard⟩
  have hCandDeg : ∀ U ∈ CandList, ∀ m : Fin (2 ^ r), (U m).natDegree < k :=
    fun U hU => (hMemAllBounded U).mpr (Finset.mem_filter.mp hU).1
  have hCandAgree : ∀ U ∈ CandList, A ≤ (rsInterleavedAgreeSet dom f U).card :=
    fun U hU => (Finset.mem_filter.mp hU).2
  have hCandLeB : CandList.card ≤ B_max :=
    interleaved_rs_johnson_list_le_inv_two_eta_sqrt_rho hInj f CandList ρ η hρ hη hRate
      hAgreeJohnson hCandDeg hCandAgree
  -- Enumerate `CandList` injectively as `L : Fin CandList.card → Fin (2^r) → F[X]`.
  let eFin : Fin CandList.card ≃ {U // U ∈ CandList} := CandList.equivFin.symm
  let L : Fin CandList.card → Fin (2 ^ r) → F[X] := fun idx => (eFin idx).1
  have hLInj : Function.Injective L := fun i₁ i₂ hEq => eFin.injective (Subtype.ext hEq)
  have hLDeg : ∀ (idx : Fin CandList.card) (m : Fin (2 ^ r)), (L idx m).natDegree < k :=
    fun idx => hCandDeg (L idx) (eFin idx).2
  let BadOod : Finset F :=
    S_ood.filter fun α => ∃ i j : Fin CandList.card, i < j ∧
      (fun m => (L i m).eval α) = (fun m => (L j m).eval α)
  have hBadOodCard := deep_ood_list_pinning_union_bound L hLInj hLDeg S_ood
  have hPairsMono : CandList.card * (CandList.card - 1) / 2 ≤ B_max * (B_max - 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hCandLeB (Nat.sub_le_sub_right hCandLeB 1))
  have hBadOodLeMax : BadOod.card ≤ (B_max * (B_max - 1) / 2) * (k - 1) :=
    hBadOodCard.trans (Nat.mul_le_mul_right (k - 1) hPairsMono)
  refine ⟨CandList, UStar, BadOod, hCandLeB, hUStarMem, hUStarAgreeCard,
    Finset.filter_subset _ _, hBadOodLeMax, ?_⟩
  intro α hα
  obtain ⟨hαS, hαNotBad⟩ := Finset.mem_sdiff.mp hα
  refine ⟨UStar, ⟨hUStarMem, rfl⟩, ?_⟩
  rintro U ⟨hUMem, hUEvalEq⟩
  by_contra hUNe
  let idxU : Fin CandList.card := CandList.equivFin ⟨U, hUMem⟩
  let idxStar : Fin CandList.card := CandList.equivFin ⟨UStar, hUStarMem⟩
  have hLU : L idxU = U := by
    dsimp only [L, eFin, idxU]; simp
  have hLStar : L idxStar = UStar := by
    dsimp only [L, eFin, idxStar]; simp
  have hIdxNe : idxU ≠ idxStar := fun hEq => hUNe (by rw [← hLU, ← hLStar, hEq])
  refine hαNotBad (Finset.mem_filter.mpr ⟨hαS, ?_⟩)
  rcases lt_or_gt_of_ne hIdxNe with hLt | hGt
  · exact ⟨idxU, idxStar, hLt, by rw [hLU, hLStar]; exact hUEvalEq⟩
  · exact ⟨idxStar, idxU, hGt, by rw [hLU, hLStar]; exact hUEvalEq.symm⟩

/-- `multiword_fold_udr_candidate_pinning` at three fold rounds and eight interleaved rows.
The same scope note applies. -/
theorem multiword_fold_m8_udr_candidate_pinning
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {k e : ℕ} {dom : ι → F} (hInj : Function.Injective dom)
    (hkPos : 0 < k) (hkn : k ≤ Fintype.card ι)
    (hUdr : 2 * e < Fintype.card ι - (k - 1))
    (ρ η : ℝ) (hρ : 0 < ρ) (hη : 0 < η)
    (hRate : ((k - 1 : ℕ) : ℝ) ≤ ρ * Fintype.card ι)
    (hAgreeJohnson : (Real.sqrt ρ + η) * Fintype.card ι ≤ (Fintype.card ι - e : ℕ))
    (f : Fin 8 → ι → F) (S_ood : Finset F) :
    let n := Fintype.card ι
    let A := n - e
    let height := n / (2 * A - k + 1 - n)
    let pairExBound := k * height + (n - k)
    let B_max := ⌊1 / (2 * η * Real.sqrt ρ)⌋₊
    ∃ (ExLayer : ∀ t : Fin 3, (Fin t.val → F) → Finset F),
      (∀ (t : Fin 3) (pref : Fin t.val → F),
        (ExLayer t pref).card ≤ 2 ^ (3 - 1 - t.val) * pairExBound) ∧
      ∀ (γ : Fin 3 → F),
        (∀ t : Fin 3, γ t ∉ ExLayer t (fun s => γ ⟨s.val, lt_trans s.isLt t.isLt⟩)) →
        (∃ P : F[X], P.natDegree < k ∧ A ≤ (rsWordAgreeSet dom (foldWordTree 3 γ f) P).card) →
        ∃ (CandList : Finset (Fin 8 → F[X])) (UStar : Fin 8 → F[X]) (BadOod : Finset F),
          CandList.card ≤ B_max ∧
          UStar ∈ CandList ∧
          A ≤ (rsInterleavedAgreeSet dom f UStar).card ∧
          BadOod ⊆ S_ood ∧
          BadOod.card ≤ (B_max * (B_max - 1) / 2) * (k - 1) ∧
          ∀ α ∈ S_ood \ BadOod,
            ∃! U : Fin 8 → F[X],
              U ∈ CandList ∧ (fun m => (U m).eval α) = (fun m => (UStar m).eval α) :=
  multiword_fold_udr_candidate_pinning (r := 3) hInj hkPos hkn hUdr ρ η hρ hη hRate
    hAgreeJohnson f S_ood

/-- **Bridge to `Aurora.Proof.QromDuplex.withinJohnsonBound` (`withinJohnsonBound_iff_real_sqrt`):**
Verifies that `Aurora.Proof.QromDuplex.withinJohnsonBound`'s executable integer inequality
`(proxDen - proxNum)^2 * blockLen ≥ proxDen^2 * msgLen` (`0 < blockLen`, `0 < proxDen`) holds if and
only if the real proximity fraction `δ = proxNum / proxDen` satisfies `δ ≤ 1 - √(msgLen / blockLen)`. -/
theorem withinJohnsonBound_iff_real_sqrt (c : Aurora.Proof.QromDuplex.ArkLibProximityContract)
    (hBlockPos : 0 < c.blockLen) :
    Aurora.Proof.QromDuplex.withinJohnsonBound c = true ↔
      c.proxNum ≤ c.proxDen ∧
      (c.proxNum : ℝ) / (c.proxDen : ℝ) ≤ 1 - Real.sqrt ((c.msgLen : ℝ) / (c.blockLen : ℝ)) := by
  unfold Aurora.Proof.QromDuplex.withinJohnsonBound
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have hdPos : (0 : ℝ) < (c.proxDen : ℝ) := Nat.cast_pos.mpr c.proxDenPos
  have hbPos : (0 : ℝ) < (c.blockLen : ℝ) := Nat.cast_pos.mpr hBlockPos
  have hRhoNonneg : (0 : ℝ) ≤ (c.msgLen : ℝ) / (c.blockLen : ℝ) := by positivity
  constructor
  · rintro ⟨hLe, hMul⟩
    refine ⟨hLe, ?_⟩
    have hSubNonneg : (0 : ℝ) ≤ 1 - (c.proxNum : ℝ) / (c.proxDen : ℝ) := by
      rw [sub_nonneg, div_le_one hdPos]
      exact_mod_cast hLe
    have hRealMul : ((c.proxDen - c.proxNum : ℕ) : ℝ) ^ 2 * (c.blockLen : ℝ) ≥
        (c.proxDen : ℝ) ^ 2 * (c.msgLen : ℝ) := by
      have hCast : (((c.proxDen - c.proxNum) * (c.proxDen - c.proxNum) * c.blockLen : ℕ) : ℝ) ≥
          ((c.proxDen * c.proxDen * c.msgLen : ℕ) : ℝ) := by exact_mod_cast hMul
      simpa [sq] using hCast
    rw [Nat.cast_sub hLe] at hRealMul
    have hSqIneq : (c.msgLen : ℝ) / (c.blockLen : ℝ) ≤ (1 - (c.proxNum : ℝ) / (c.proxDen : ℝ)) ^ 2 := by
      rw [div_le_iff₀ hbPos]
      have hExpand : (1 - (c.proxNum : ℝ) / (c.proxDen : ℝ)) ^ 2 * (c.blockLen : ℝ) =
          ((c.proxDen : ℝ) - (c.proxNum : ℝ)) ^ 2 * (c.blockLen : ℝ) / (c.proxDen : ℝ) ^ 2 := by
        field_simp [hdPos.ne']
      rw [hExpand, le_div_iff₀ (pow_pos hdPos 2)]
      linarith
    have hSqrtLe : Real.sqrt ((c.msgLen : ℝ) / (c.blockLen : ℝ)) ≤
        1 - (c.proxNum : ℝ) / (c.proxDen : ℝ) := by
      rw [← Real.sqrt_sq hSubNonneg]
      exact Real.sqrt_le_sqrt hSqIneq
    linarith
  · rintro ⟨hLe, hReal⟩
    refine ⟨hLe, ?_⟩
    have hSqrtLe : Real.sqrt ((c.msgLen : ℝ) / (c.blockLen : ℝ)) ≤
        1 - (c.proxNum : ℝ) / (c.proxDen : ℝ) := by linarith
    have hSqIneq : (c.msgLen : ℝ) / (c.blockLen : ℝ) ≤
        (1 - (c.proxNum : ℝ) / (c.proxDen : ℝ)) ^ 2 := by
      have h0 := Real.sqrt_nonneg ((c.msgLen : ℝ) / (c.blockLen : ℝ))
      have hMulSelf := mul_self_le_mul_self h0 hSqrtLe
      rwa [Real.mul_self_sqrt hRhoNonneg, ← sq] at hMulSelf
    have hRealMul : (c.proxDen : ℝ) ^ 2 * (c.msgLen : ℝ) ≤
        ((c.proxDen : ℝ) - (c.proxNum : ℝ)) ^ 2 * (c.blockLen : ℝ) := by
      have h1 := (div_le_iff₀ hbPos).mp hSqIneq
      have hExpand : (1 - (c.proxNum : ℝ) / (c.proxDen : ℝ)) ^ 2 * (c.blockLen : ℝ) =
          ((c.proxDen : ℝ) - (c.proxNum : ℝ)) ^ 2 * (c.blockLen : ℝ) / (c.proxDen : ℝ) ^ 2 := by
        field_simp [hdPos.ne']
      rw [hExpand, le_div_iff₀ (pow_pos hdPos 2)] at h1
      linarith
    rw [← Nat.cast_sub hLe] at hRealMul
    have hNatCast : ((c.proxDen * c.proxDen * c.msgLen : ℕ) : ℝ) ≤
        (((c.proxDen - c.proxNum) * (c.proxDen - c.proxNum) * c.blockLen : ℕ) : ℝ) := by
      simpa [sq, mul_comm, mul_left_comm, mul_assoc] using hRealMul
    exact_mod_cast hNatCast

end AuroraSoundness
