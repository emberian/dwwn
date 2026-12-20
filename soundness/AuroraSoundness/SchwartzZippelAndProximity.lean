module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Finset.Card
public import Mathlib.GroupTheory.OrderOfElement
public import Aurora.Proof.PresSquares
public import Aurora.Proof.MoeFold
public import Aurora.Proof.BridgeCut
public import AuroraSoundness.CommRingBridge

/-!
# `AuroraSoundness.SchwartzZippelAndProximity` — Mathlib `Polynomial` / `IsDomain` / `Rˣ` Soundness

Discharges Ghost-`G` algebraic soundness obligations directly from Mathlib first principles:

1. **Univariate & Sumcheck Round Root Bound (`sumcheck_round_bad_challenges_le_degree`):**
   Over any integral domain `[CommRing F] [IsDomain F] [DecidableEq F]`, two distinct polynomials
   `P ≠ Q` with `(P - Q).natDegree ≤ d` agree on at most `d` points of any challenge `Finset S`,
   directly discharging `Aurora.Proof.PresSquares.RbrGhost`'s `ListNodup` `flip_bound`
   (`sumcheck_round_rbr_flip_bound`).
2. **Reed–Solomon Unique-Decoding & `LiftWHIR` / `GentleWHIR` DEEP OOD List-Pinning Uniqueness:**
   - `reedSolomon_min_distance_bound`: distinct degree-`< k` polynomials disagree on at least
     `|D| - (k - 1)` points of any domain `D : Finset F`, constructing a verified
     `Aurora.Proof.MoeFold.TensorZodaCode` instance (`reedSolomonTensorZodaCode`) and proving
     end-to-end unique recovery (`reedSolomon_unique_decoding_recovery`);
   - `deep_ood_pinning_collision_bound` & `deep_ood_list_pinning_union_bound`: for any two distinct
     folded candidate vectors `U₁ ≠ U₂ : Fin m₀ → F[X]` (`deg < k`), at most `k - 1` OOD points
     `α ∈ S` satisfy `U₁(α) = U₂(α)`, and across a Johnson list of size `B` at most
     `B * (B - 1) / 2 * (k - 1)` OOD points collide on any distinct pair (instantiated at `m₀ = 8`
     for `LiftWHIR`).
3. **Exact Goldilocks Cyclic Subgroup Isomorphism in `Rˣ` (`goldilocks_units_add_to_mul_inj`):**
   Using Mathlib `orderOf` and `pow_eq_pow_iff_modEq`, proves exact injectivity on
   `{0, ..., p_GL - 1}` and modular additive/multiplicative homomorphism for any unit `g : Rˣ` of
   exact order `Aurora.Proof.BridgeCut.goldilocksPrime`, bridging directly to
   `Aurora.Proof.BridgeCut.HasOrderAtLeast` and `goldilocks_divides_gf2_192_unit_order`.
-/

public section

namespace AuroraSoundness

open Polynomial
open Aurora.Proof.PresSquares
open Aurora.Proof.MoeFold
open Aurora.Proof.BridgeCut

/-! ## 1. Univariate & Sumcheck Round Root Bound (`RbrGhost` `flip_bound`) -/

/-- Equivalence between Aurora's constructive `ListNodup` and Mathlib's `List.Nodup`. -/
theorem listNodup_iff_nodup {α : Type} [DecidableEq α] :
    ∀ L : List α, ListNodup L ↔ L.Nodup
  | [] => by simp [ListNodup]
  | x :: xs => by
    simp [ListNodup, List.nodup_cons, listNodup_iff_nodup xs]

/-- **Univariate / Sumcheck Round Root Bound (`sumcheck_round_bad_challenges_le_degree`):**
Over any integral domain `F`, two distinct polynomials `P ≠ Q ∈ F[X]` with `(P - Q).natDegree ≤ d`
agree on at most `d` challenges of any finite challenge set `S : Finset F`. -/
theorem sumcheck_round_bad_challenges_le_degree
    {F : Type} [CommRing F] [IsDomain F] [DecidableEq F]
    (P Q : F[X]) (d : Nat) (hNe : P ≠ Q) (hDeg : (P - Q).natDegree ≤ d)
    (S : Finset F) :
    (S.filter (fun r => P.eval r = Q.eval r)).card ≤ d := by
  have hDiffNe : P - Q ≠ 0 := sub_ne_zero.mpr hNe
  have hSub : S.filter (fun r => P.eval r = Q.eval r) ⊆ (P - Q).roots.toFinset := by
    intro r hr
    have hEq : P.eval r = Q.eval r := (Finset.mem_filter.mp hr).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hDiffNe, Polynomial.IsRoot.def,
        Polynomial.eval_sub, hEq, sub_self]
  calc
    (S.filter (fun r => P.eval r = Q.eval r)).card
        ≤ (P - Q).roots.toFinset.card := Finset.card_le_card hSub
    _ ≤ (P - Q).roots.card := Multiset.toFinset_card_le (P - Q).roots
    _ ≤ (P - Q).natDegree := Polynomial.card_roots' (P - Q)
    _ ≤ d := hDeg

/-- Corollary when both `P` and `Q` have degree at most `d`. -/
theorem sumcheck_round_bad_challenges_le_degree_of_deg_le
    {F : Type} [CommRing F] [IsDomain F] [DecidableEq F]
    (P Q : F[X]) (d : Nat) (hNe : P ≠ Q) (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d)
    (S : Finset F) :
    (S.filter (fun r => P.eval r = Q.eval r)).card ≤ d := by
  apply sumcheck_round_bad_challenges_le_degree P Q d hNe
  exact le_trans (Polynomial.natDegree_sub_le P Q) (max_le hP hQ)

/-- **Direct `Aurora.Proof.PresSquares.RbrGhost` `flip_bound` Bridge (`sumcheck_round_rbr_flip_bound`):**
Every duplicate-free list `L` (`ListNodup L`) of challenges on which two distinct degree-`≤ d`
round polynomials `P ≠ Q` agree has length at most `d`. -/
theorem sumcheck_round_rbr_flip_bound
    {F : Type} [CommRing F] [IsDomain F] [DecidableEq F]
    (P Q : F[X]) (d : Nat) (hNe : P ≠ Q) (hDeg : (P - Q).natDegree ≤ d)
    (L : List F) (hNodup : ListNodup L) (hAgree : ∀ c ∈ L, P.eval c = Q.eval c) :
    L.length ≤ d := by
  have hMNodup : L.Nodup := (listNodup_iff_nodup L).mp hNodup
  have hFilt : L.toFinset.filter (fun r => P.eval r = Q.eval r) = L.toFinset := by
    ext r
    simp only [Finset.mem_filter, List.mem_toFinset, and_iff_left_iff_imp]
    exact hAgree r
  have hCard : L.length = (L.toFinset.filter (fun r => P.eval r = Q.eval r)).card := by
    rw [hFilt, List.toFinset_card_of_nodup hMNodup]
  rw [hCard]
  exact sumcheck_round_bad_challenges_le_degree P Q d hNe hDeg L.toFinset

/-! ## 2. Reed–Solomon Unique-Decoding & `LiftWHIR` / `GentleWHIR` DEEP OOD List-Pinning -/

/-- **Reed–Solomon Agreement Bound (`reedSolomon_agree_le`):**
Over any field `F`, two distinct polynomials `P ≠ Q` of degree `< k` agree on at most `k - 1`
points of any evaluation domain `D : Finset F`. -/
theorem reedSolomon_agree_le
    {F : Type} [Field F] [DecidableEq F]
    (P Q : F[X]) (k : Nat) (hNe : P ≠ Q) (hP : P.natDegree < k) (hQ : Q.natDegree < k)
    (D : Finset F) :
    (D.filter (fun x => P.eval x = Q.eval x)).card ≤ k - 1 := by
  apply sumcheck_round_bad_challenges_le_degree_of_deg_le P Q (k - 1) hNe
  · omega
  · omega

/-- **Reed–Solomon Minimum-Distance Bound (`reedSolomon_min_distance_bound`):**
Over any field `F`, two distinct polynomials `P ≠ Q` of degree `< k` disagree on at least
`|D| - (k - 1)` points of any evaluation domain `D : Finset F`. -/
theorem reedSolomon_min_distance_bound
    {F : Type} [Field F] [DecidableEq F]
    (P Q : F[X]) (k : Nat) (hNe : P ≠ Q) (hP : P.natDegree < k) (hQ : Q.natDegree < k)
    (D : Finset F) :
    D.card - (k - 1) ≤ (D.filter (fun x => P.eval x ≠ Q.eval x)).card := by
  have hAgree : (D.filter (fun x => P.eval x = Q.eval x)).card ≤ k - 1 :=
    reedSolomon_agree_le P Q k hNe hP hQ D
  have hSplit :
      (D.filter (fun x => P.eval x = Q.eval x)).card +
        (D.filter (fun x => ¬ P.eval x = Q.eval x)).card = D.card :=
    Finset.card_filter_add_card_filter_not (s := D) (p := fun x => P.eval x = Q.eval x)
  change D.card - (k - 1) ≤ (D.filter (fun x => ¬ P.eval x = Q.eval x)).card
  omega

/-- Bridge `Aurora.Proof.MoeFold.countFin` to Mathlib `Finset.filter.card` on `Fin n`. -/
theorem countFin_eq_card_filter :
    ∀ {n : Nat} (p : Fin n → Bool),
      countFin p = (Finset.univ.filter (fun i : Fin n => p i = true)).card
  | 0, p => by
    simp [countFin]
  | n + 1, p => by
    unfold countFin
    rw [countFin_eq_card_filter (Aurora.Proof.MBP.tailFin p)]
    have hSplit :
        (Finset.univ.filter (fun i : Fin (n + 1) => p i = true)).card =
          (if p 0 = true then 1 else 0) +
            (Finset.univ.filter (fun j : Fin n => p j.succ = true)).card := by
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    rw [hSplit]
    rfl

/-- **First-Principles Reed–Solomon `TensorZodaCode` Instance (`reedSolomonTensorZodaCode`):**
Discharges `Aurora.Proof.MoeFold.TensorZodaCode.dist_ge` from Mathlib's polynomial root bound for
any injective length-`n` evaluation domain `domain : Fin n → F` and message length `k`. -/
@[expose] def reedSolomonTensorZodaCode
    {F : Type} [Field F] [DecidableEq F]
    (n k : Nat) (domain : Fin n → F) (hInj : Function.Injective domain) :
    TensorZodaCode F n where
  Cortex := { P : F[X] // P.natDegree < k }
  decEqCortex := inferInstance
  encode P := fun i => P.val.eval (domain i)
  minDist := n - (k - 1)
  dist_ge P Q hNe := by
    have hPolyNe : P.val ≠ Q.val := fun h => hNe (Subtype.ext h)
    let D : Finset F := Finset.univ.image domain
    have hDCard : D.card = n := by
      rw [Finset.card_image_of_injective _ hInj, Finset.card_fin]
    have hMinD := reedSolomon_min_distance_bound P.val Q.val k hPolyNe P.property Q.property D
    rw [hDCard] at hMinD
    unfold hammingDist
    rw [countFin_eq_card_filter]
    have hCardEq :
        (Finset.univ.filter (fun i : Fin n =>
            decide (P.val.eval (domain i) ≠ Q.val.eval (domain i)) = true)).card =
          (D.filter (fun x => P.val.eval x ≠ Q.val.eval x)).card := by
      refine Finset.card_bij (fun i _ => domain i) ?_ ?_ ?_
      · intro i hi
        have hiNe : P.val.eval (domain i) ≠ Q.val.eval (domain i) := by
          simpa using (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem domain (Finset.mem_univ i), hiNe⟩
      · intro i₁ _ i₂ _ hEq
        exact hInj hEq
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxD, hxNe⟩
        rcases Finset.mem_image.mp hxD with ⟨i, _, rfl⟩
        refine ⟨i, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        exact hxNe
    rw [hCardEq]
    exact hMinD

/-- **End-to-End Reed–Solomon Unique-Decoding Recovery (`reedSolomon_unique_decoding_recovery`):**
Combines `reedSolomonTensorZodaCode` with `Aurora.Proof.MoeFold.commonsMind_stage0_da_unique_recovery`:
whenever `2 * errBound < n - (k - 1)`, any observed view with at most `errBound` erasures/errors
uniquely pins the underlying degree-`< k` message polynomial. -/
theorem reedSolomon_unique_decoding_recovery
    {F : Type} [Field F] [DecidableEq F]
    (n k : Nat) (domain : Fin n → F) (hInj : Function.Injective domain)
    (obs : Fin n → Option F) (errBound : Nat)
    (hRadius : 2 * errBound < n - (k - 1))
    (P₁ P₂ : { P : F[X] // P.natDegree < k })
    (hView₁ : CorruptedView (reedSolomonTensorZodaCode n k domain hInj) P₁ obs errBound)
    (hView₂ : CorruptedView (reedSolomonTensorZodaCode n k domain hInj) P₂ obs errBound) :
    P₁ = P₂ :=
  commonsMind_stage0_da_unique_recovery (reedSolomonTensorZodaCode n k domain hInj)
    obs errBound hRadius P₁ P₂ hView₁ hView₂

/-- **Pairwise `LiftWHIR` / `GentleWHIR` DEEP OOD Pinning Collision Bound (`deep_ood_pinning_collision_bound`):**
For any two distinct folded polynomial vectors `U₁ ≠ U₂ : Fin m₀ → F[X]` with every coordinate of
degree `< k`, at most `k - 1` OOD points `α ∈ S` satisfy `U₁(α) = U₂(α)` as vectors in `F^{m₀}`. -/
theorem deep_ood_pinning_collision_bound
    {F : Type} [Field F] [DecidableEq F]
    {m₀ k : Nat} (U₁ U₂ : Fin m₀ → F[X])
    (hNe : U₁ ≠ U₂)
    (hDeg₁ : ∀ j : Fin m₀, (U₁ j).natDegree < k)
    (hDeg₂ : ∀ j : Fin m₀, (U₂ j).natDegree < k)
    (S : Finset F) :
    (S.filter (fun α => (fun j => (U₁ j).eval α) = (fun j => (U₂ j).eval α))).card ≤ k - 1 := by
  have ⟨j₀, hj₀⟩ : ∃ j₀ : Fin m₀, U₁ j₀ ≠ U₂ j₀ := Function.ne_iff.mp hNe
  have hSub :
      S.filter (fun α => (fun j => (U₁ j).eval α) = (fun j => (U₂ j).eval α)) ⊆
        S.filter (fun α => (U₁ j₀).eval α = (U₂ j₀).eval α) := by
    intro α hα
    rcases Finset.mem_filter.mp hα with ⟨hS, hVec⟩
    exact Finset.mem_filter.mpr ⟨hS, congrFun hVec j₀⟩
  exact le_trans (Finset.card_le_card hSub)
    (reedSolomon_agree_le (U₁ j₀) (U₂ j₀) k hj₀ (hDeg₁ j₀) (hDeg₂ j₀) S)

private theorem card_orderedPairs_fin (B : Nat) :
    ((Finset.univ : Finset (Fin B × Fin B)).filter (fun p => p.1 < p.2)).card = B * (B - 1) / 2 := by
  let ltSet : Finset (Fin B × Fin B) := Finset.univ.filter (fun p => p.1 < p.2)
  let gtSet : Finset (Fin B × Fin B) := Finset.univ.filter (fun p => p.2 < p.1)
  have hDisj : Disjoint ltSet gtSet := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 : p.1 < p.2 := (Finset.mem_filter.mp hp1).2
    have h2 : p.2 < p.1 := (Finset.mem_filter.mp hp2).2
    exact lt_asymm h1 h2
  have hUnion : ltSet ∪ gtSet = (Finset.univ : Finset (Fin B)).offDiag := by
    ext p
    simp only [ltSet, gtSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_offDiag]
    exact ne_iff_lt_or_gt.symm
  have hSwapCard : gtSet.card = ltSet.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [ltSet, gtSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ hEq
      cases p₁; cases p₂
      simp only [Prod.mk.injEq] at hEq
      exact Prod.ext hEq.2 hEq.1
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [ltSet, gtSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
  have hOffCard : (Finset.univ : Finset (Fin B)).offDiag.card = B * (B - 1) := by
    rw [Finset.offDiag_card, Finset.card_fin]
    cases B with
    | zero => rfl
    | succ m =>
      simp only [Nat.add_sub_cancel]
      rw [Nat.mul_succ, Nat.add_sub_cancel]
  have hSum : ltSet.card + gtSet.card = B * (B - 1) := by
    rw [← Finset.card_union_of_disjoint hDisj, hUnion, hOffCard]
  rw [hSwapCard] at hSum
  change ltSet.card = B * (B - 1) / 2
  omega

/-- **Johnson-List `LiftWHIR` / `GentleWHIR` DEEP OOD Union Bound (`deep_ood_list_pinning_union_bound`):**
Given `B` pairwise distinct candidate vectors `L : Fin B → Fin m₀ → F[X]` (each coordinate of
degree `< k`), the set of OOD points `α ∈ S` that fail to separate all distinct pairs in `L` has
cardinality at most `(B * (B - 1) / 2) * (k - 1)`. -/
theorem deep_ood_list_pinning_union_bound
    {F : Type} [Field F] [DecidableEq F]
    {m₀ k B : Nat} (L : Fin B → Fin m₀ → F[X])
    (hInj : Function.Injective L)
    (hDeg : ∀ (i : Fin B) (j : Fin m₀), (L i j).natDegree < k)
    (S : Finset F) :
    (S.filter (fun α => ∃ i j : Fin B, i < j ∧
        (fun r => (L i r).eval α) = (fun r => (L j r).eval α))).card
      ≤ (B * (B - 1) / 2) * (k - 1) := by
  let pairs : Finset (Fin B × Fin B) := Finset.univ.filter (fun p => p.1 < p.2)
  have hSub :
      S.filter (fun α => ∃ i j : Fin B, i < j ∧
          (fun r => (L i r).eval α) = (fun r => (L j r).eval α))
        ⊆ pairs.biUnion (fun p =>
          S.filter (fun α => (fun r => (L p.1 r).eval α) = (fun r => (L p.2 r).eval α))) := by
    intro α hα
    rcases Finset.mem_filter.mp hα with ⟨hS, i, j, hij, hEq⟩
    exact Finset.mem_biUnion.mpr
      ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, Finset.mem_filter.mpr ⟨hS, hEq⟩⟩
  calc
    (S.filter (fun α => ∃ i j : Fin B, i < j ∧
        (fun r => (L i r).eval α) = (fun r => (L j r).eval α))).card
        ≤ (pairs.biUnion (fun p =>
            S.filter (fun α => (fun r => (L p.1 r).eval α) = (fun r => (L p.2 r).eval α)))).card :=
          Finset.card_le_card hSub
    _ ≤ ∑ p ∈ pairs,
          (S.filter (fun α => (fun r => (L p.1 r).eval α) = (fun r => (L p.2 r).eval α))).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ pairs, (k - 1) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hLt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
          have hNe : L p.1 ≠ L p.2 := fun hEq => ne_of_lt hLt (hInj hEq)
          exact deep_ood_pinning_collision_bound (L p.1) (L p.2) hNe (hDeg p.1) (hDeg p.2) S
    _ = pairs.card * (k - 1) := by simp
    _ = (B * (B - 1) / 2) * (k - 1) := by rw [card_orderedPairs_fin B]

/-- Concrete `LiftWHIR` (`m₀ = 8`) DEEP OOD list-pinning specialization. -/
theorem liftWhir_m8_deep_ood_pinning_bound
    {F : Type} [Field F] [DecidableEq F]
    {k B : Nat} (L : Fin B → Fin 8 → F[X])
    (hInj : Function.Injective L)
    (hDeg : ∀ (i : Fin B) (j : Fin 8), (L i j).natDegree < k)
    (S : Finset F) :
    (S.filter (fun α => ∃ i j : Fin B, i < j ∧
        (fun r => (L i r).eval α) = (fun r => (L j r).eval α))).card
      ≤ (B * (B - 1) / 2) * (k - 1) :=
  deep_ood_list_pinning_union_bound L hInj hDeg S

/-! ## 3. Exact Goldilocks Cyclic Subgroup Isomorphism in `Rˣ` -/

/-- **Exact Goldilocks Cyclic Subgroup Injectivity in `Rˣ` (`goldilocks_units_add_to_mul_inj`):**
For any commutative ring `R` and any unit `g : Rˣ` of exact multiplicative order
`Aurora.Proof.BridgeCut.goldilocksPrime` (`2^64 - 2^32 + 1`, dividing `|GF(2^192)^×|` via
`Aurora.Proof.BridgeCut.goldilocks_divides_gf2_192_unit_order`), exponentiation `a ↦ g ^ a` is
strictly injective on `{0, ..., goldilocksPrime - 1}`. -/
theorem goldilocks_units_add_to_mul_inj
    {R : Type} [CommRing R] (g : Rˣ)
    (hOrd : orderOf g = goldilocksPrime)
    {a b : Nat} (ha : a < goldilocksPrime) (hb : b < goldilocksPrime) :
    g ^ a = g ^ b ↔ a = b := by
  rw [pow_eq_pow_iff_modEq, hOrd, Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- **Goldilocks Unit-Group Modular Additive Homomorphism (`goldilocks_units_add_mod_eq_mul`):**
`g ^ ((a + b) % goldilocksPrime) = g ^ a * g ^ b` in `Rˣ` with zero carry or quotient bits. -/
theorem goldilocks_units_add_mod_eq_mul
    {R : Type} [CommRing R] (g : Rˣ)
    (hOrd : orderOf g = goldilocksPrime) (a b : Nat) :
    g ^ ((a + b) % goldilocksPrime) = g ^ a * g ^ b := by
  rw [← hOrd, pow_mod_orderOf, pow_add]

/-- **Goldilocks Unit-Group Modular Multiplicative Homomorphism (`goldilocks_units_mul_mod_eq_pow`):**
`g ^ ((a * b) % goldilocksPrime) = (g ^ a) ^ b` in `Rˣ`. -/
theorem goldilocks_units_mul_mod_eq_pow
    {R : Type} [CommRing R] (g : Rˣ)
    (hOrd : orderOf g = goldilocksPrime) (a b : Nat) :
    g ^ ((a * b) % goldilocksPrime) = (g ^ a) ^ b := by
  rw [← hOrd, pow_mod_orderOf, pow_mul]

/-- **Weld to `Aurora.Proof.BridgeCut.goldilocks_bridge_zero_carry_sound`:**
Any unit `g : Rˣ` (in `commRingOfModel C`) of Mathlib `orderOf g = goldilocksPrime` discharges
both hypotheses (`rpow C g goldilocksPrime = C.one` and `HasOrderAtLeast C g goldilocksPrime`) of
Aurora's zero-carry Goldilocks bridge theorem, alongside `goldilocks_divides_gf2_192_unit_order`. -/
theorem goldilocks_unit_discharges_bridgeCut
    {R : Type} (C : Aurora.Proof.MBP.CommRingModel R) :
    let _ : CommRing R := commRingOfModel C
    ∀ (g : Rˣ), orderOf g = goldilocksPrime →
      rpow C (g : R) goldilocksPrime = C.one ∧
      HasOrderAtLeast C (g : R) goldilocksPrime ∧
      goldilocksCofactor * goldilocksPrime = gf2_192UnitOrder := by
  intro _ g hOrd
  refine ⟨?_, ?_, goldilocks_divides_gf2_192_unit_order.2⟩
  · rw [rpow_eq_pow C (g : R) goldilocksPrime]
    have hPow : g ^ goldilocksPrime = 1 := by
      rw [← hOrd, pow_orderOf_eq_one]
    exact (Units.val_pow_eq_pow_val g goldilocksPrime).symm.trans (congrArg Units.val hPow)
  · intro i j hi hj hEq
    rw [rpow_eq_pow C (g : R) i, rpow_eq_pow C (g : R) j] at hEq
    have hUnitEq : g ^ i = g ^ j := by
      apply Units.ext
      simpa using hEq
    exact (goldilocks_units_add_to_mul_inj g hOrd hi hj).mp hUnitEq

end AuroraSoundness
