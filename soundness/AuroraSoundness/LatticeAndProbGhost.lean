module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Aurora.Proof.Soundcalc
public import Aurora.Proof.PresSquares
public import Aurora.Prob.FinProb

/-!
# `AuroraSoundness.LatticeAndProbGhost` — Mathlib `ℚ` Probability Bridge & 88-Ring Leftover-Hash Bound

1. **Exact `ℚ` Probability Bridge for `Aurora.Proof.Soundcalc.ExactRat`,
   `Aurora.Prob.FinProb.QProb`, & `Aurora.Proof.PresSquares.HvzkStep`**:
   - Embeds `ExactRat` into Mathlib `ℚ` (`ExactRat.toRat q := (q.num : ℚ) / (q.den : ℚ)`) and proves
     `toRat_nonneg`, `toRat_zero`, `toRat_one`, `toRat_add`, `toRat_mul`, `toRat_pow`, and the
     order-reflecting equivalence `toRat_le_iff : q₁.le q₂ ↔ q₁.toRat ≤ q₂.toRat`;
   - Embeds `QProb` into Mathlib `ℚ` (`QProb.toRat`), lifting `Aurora.Prob.FinProb.sampleDist_tv_map_le`
     (Data-Processing Inequality), `sampleDistTv_triangle` (TV Triangle Inequality), and
     `HvzkStep.hvzk_l1_bound` / `hvzk_comp_defect_add` directly into Mathlib `ℚ`.

2. **2-Universal Inner-Product Collision / Leftover-Hash Orthogonality Lemma over `[Field F] [Fintype F]`**:
   - Proves that for any nonzero witness/salt difference `Δr : Fin m → F` (`Δr ≠ 0`) and any target
     scalar `t : F`, the exact number of hash keys `h : Fin m → F` with `∑ j, h j * Δr j = t` is
     `|F|^(m - 1)` (`innerProduct_hash_fiber_card`), giving exact uniform `1 / |F|` collision
     probability (`innerProduct_hash_collision_prob_eq_inv_card`), instantiated at `m = 88` for
     Aurora's 88-ring `Whiteout` salt-blinding construction (`whiteout_88ring_lhl_collision_card`,
     `whiteout_88ring_lhl_collision_prob`).
-/

public section

namespace Aurora.Proof.Soundcalc.ExactRat

/-! ## 1. `Aurora.Proof.Soundcalc.ExactRat` → Mathlib `ℚ` Bridge -/

/-- Exact embedding of Aurora's nonnegative rational `ExactRat` into Mathlib `ℚ`. -/
@[expose] def toRat (q : ExactRat) : ℚ :=
  (q.num : ℚ) / (q.den : ℚ)

theorem toRat_den_pos (q : ExactRat) : (0 : ℚ) < (q.den : ℚ) :=
  Nat.cast_pos.mpr q.denPos

theorem toRat_nonneg (q : ExactRat) : 0 ≤ q.toRat := by
  unfold toRat
  exact div_nonneg (Nat.cast_nonneg q.num) (Nat.cast_nonneg q.den)

theorem toRat_zero : ExactRat.zero.toRat = 0 := by
  simp [toRat, ExactRat.zero]

theorem toRat_one : ExactRat.one.toRat = 1 := by
  simp [toRat, ExactRat.one]

theorem toRat_ofNat (n : Nat) : (ExactRat.ofNat n).toRat = (n : ℚ) := by
  simp [toRat, ExactRat.ofNat]

theorem toRat_add (q₁ q₂ : ExactRat) :
    (q₁.add q₂).toRat = q₁.toRat + q₂.toRat := by
  unfold toRat ExactRat.add
  have hd₁ : (q₁.den : ℚ) ≠ 0 := ne_of_gt (toRat_den_pos q₁)
  have hd₂ : (q₂.den : ℚ) ≠ 0 := ne_of_gt (toRat_den_pos q₂)
  push_cast
  field_simp

theorem toRat_mul (q₁ q₂ : ExactRat) :
    (q₁.mul q₂).toRat = q₁.toRat * q₂.toRat := by
  unfold toRat ExactRat.mul
  push_cast
  ring

theorem toRat_pow (q : ExactRat) (e : Nat) :
    (q.pow e).toRat = q.toRat ^ e := by
  unfold toRat ExactRat.pow
  push_cast
  rw [div_pow]

/-- Exact order-preserving & order-reflecting bridge `q₁.le q₂ ↔ q₁.toRat ≤ q₂.toRat`. -/
theorem toRat_le_iff (q₁ q₂ : ExactRat) :
    q₁.le q₂ ↔ q₁.toRat ≤ q₂.toRat := by
  unfold ExactRat.le toRat
  have hd₁ : (0 : ℚ) < (q₁.den : ℚ) := toRat_den_pos q₁
  have hd₂ : (0 : ℚ) < (q₂.den : ℚ) := toRat_den_pos q₂
  rw [div_le_div_iff₀ hd₁ hd₂]
  exact_mod_cast Iff.rfl

/-- Exact strict-order bridge `q₁.lt q₂ ↔ q₁.toRat < q₂.toRat`. -/
theorem toRat_lt_iff (q₁ q₂ : ExactRat) :
    q₁.lt q₂ ↔ q₁.toRat < q₂.toRat := by
  unfold ExactRat.lt toRat
  have hd₁ : (0 : ℚ) < (q₁.den : ℚ) := toRat_den_pos q₁
  have hd₂ : (0 : ℚ) < (q₂.den : ℚ) := toRat_den_pos q₂
  rw [div_lt_div_iff₀ hd₁ hd₂]
  exact_mod_cast Iff.rfl

end Aurora.Proof.Soundcalc.ExactRat

namespace Aurora.Prob.FinProb.QProb

/-! ## 2. `Aurora.Prob.FinProb.QProb` (`= ExactRat`) → Mathlib `ℚ` Bridge -/

theorem toRat_eq_iff (p q : QProb) :
    QProb.eq p q ↔ p.toRat = q.toRat := by
  unfold QProb.eq Aurora.Proof.Soundcalc.ExactRat.toRat
  have hp : (p.den : ℚ) ≠ 0 := ne_of_gt (Aurora.Proof.Soundcalc.ExactRat.toRat_den_pos p)
  have hq : (q.den : ℚ) ≠ 0 := ne_of_gt (Aurora.Proof.Soundcalc.ExactRat.toRat_den_pos q)
  rw [div_eq_div_iff hp hq]
  exact_mod_cast Iff.rfl

end Aurora.Prob.FinProb.QProb

namespace AuroraSoundness

open Aurora.Proof.Soundcalc
open Aurora.Proof.PresSquares
open Aurora.Prob.FinProb

/-! ## 2b. Lifting `SampleDist.tv` & `HvzkStep` into Mathlib `ℚ` -/

/-- Lift `Aurora.Prob.FinProb.sampleDist_tv_map_le` (Data-Processing Inequality) into Mathlib `ℚ`. -/
theorem sampleDist_tv_map_le_rat {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (d₁ d₂ : SampleDist α) :
    (SampleDist.tv (d₁.map f) (d₂.map f)).toRat ≤ (SampleDist.tv d₁ d₂).toRat :=
  (ExactRat.toRat_le_iff _ _).mp (sampleDist_tv_map_le f d₁ d₂)

/-- Lift `Aurora.Prob.FinProb.sampleDistTv_triangle` (TV Triangle Inequality) into Mathlib `ℚ`. -/
theorem sampleDist_tv_triangle_rat {α : Type} [DecidableEq α]
    (d₁ d₂ d₃ : SampleDist α) :
    (SampleDist.tv d₁ d₃).toRat ≤
      (SampleDist.tv d₁ d₂).toRat + (SampleDist.tv d₂ d₃).toRat := by
  rw [← ExactRat.toRat_add]
  exact (ExactRat.toRat_le_iff _ _).mp (sampleDistTv_triangle d₁ d₂ d₃)

/-- Lift `Aurora.Proof.PresSquares.HvzkStep`'s scaled integer L1 bound into an exact Mathlib `ℚ`
rational simulation-defect bound. -/
theorem hvzkStep_l1_bound_rat {padCard scale : Nat} {A B PubA PubB View : Type}
    [DecidableEq PubB] [DecidableEq View]
    (h : HvzkStep padCard scale A B PubA PubB View) (base : PadEnv padCard) (a : A) :
    let realDist := (enumPads base h.padSlots).map fun ρ => (h.realView a ρ, h.pubOut (h.nextClaim a ρ))
    let simDist  := (enumPads base h.padSlots).map fun ρ => h.sim (h.pubIn a) ρ
    (l1Count realDist simDist : ℚ) / ((padCard : ℚ) ^ h.padSlots.length) ≤
      (h.simBound : ℚ) / (scale : ℚ) := by
  intro realDist simDist
  have hBound : l1Count realDist simDist * scale ≤ h.simBound * padCard ^ h.padSlots.length :=
    h.hvzk_l1_bound base a
  have hPadPos : (0 : ℚ) < (padCard : ℚ) ^ h.padSlots.length :=
    pow_pos (Nat.cast_pos.mpr h.padCardPos) _
  have hScalePos : (0 : ℚ) < (scale : ℚ) := Nat.cast_pos.mpr h.scalePos
  rw [div_le_div_iff₀ hPadPos hScalePos]
  exact_mod_cast hBound

/-- Sequential `HvzkStep` composition adds rational simulation defects in Mathlib `ℚ`. -/
theorem hvzk_comp_defect_add_rat {padCard scale : Nat}
    {A B C PubA PubB PubC V₁ V₂ : Type}
    [DecidableEq PubB] [DecidableEq PubC] [DecidableEq V₁] [DecidableEq V₂]
    (h₁ : HvzkStep padCard scale A B PubA PubB V₁)
    (h₂ : HvzkStep padCard scale B C PubB PubC V₂)
    (hPubMatch : ∀ b : B, h₁.pubOut b = h₂.pubIn b)
    (hDisj : PadsDisjoint h₁.padSlots h₂.padSlots)
    (base : PadEnv padCard) (a : A) :
    let comp := hvzk_comp_defect_add h₁ h₂ hPubMatch hDisj
    let realDist := (enumPads base comp.padSlots).map fun ρ => (comp.realView a ρ, comp.pubOut (comp.nextClaim a ρ))
    let simDist  := (enumPads base comp.padSlots).map fun ρ => comp.sim (comp.pubIn a) ρ
    (l1Count realDist simDist : ℚ) / ((padCard : ℚ) ^ comp.padSlots.length) ≤
      (h₁.simBound : ℚ) / (scale : ℚ) + (h₂.simBound : ℚ) / (scale : ℚ) := by
  intro comp realDist simDist
  have hMain := hvzkStep_l1_bound_rat comp base a
  have hAdd : (comp.simBound : ℚ) / (scale : ℚ) =
      (h₁.simBound : ℚ) / (scale : ℚ) + (h₂.simBound : ℚ) / (scale : ℚ) := by
    change ((h₁.simBound + h₂.simBound : Nat) : ℚ) / (scale : ℚ) = _
    push_cast
    rw [add_div]
  exact hAdd ▸ hMain

/-! ## 3. 2-Universal Inner-Product Leftover-Hash Lemma & 88-Ring `Whiteout` Bound -/

/-- **2-Universal Inner-Product Fiber Cardinality (`innerProduct_hash_fiber_card`):**
Over any finite field `[Field F] [Fintype F] [DecidableEq F]`, for any nonzero witness/salt
difference `Δr : Fin m → F` (`Δr ≠ 0`) and any target scalar `t : F`, the exact number of hash keys
`h : Fin m → F` satisfying `∑ j : Fin m, h j * Δr j = t` is `|F| ^ (m - 1)`. -/
theorem innerProduct_hash_fiber_card
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m : Nat} (Δr : Fin m → F) (hNe : Δr ≠ 0) (t : F) :
    (Finset.univ.filter (fun h : Fin m → F => ∑ j : Fin m, h j * Δr j = t)).card =
      (Fintype.card F) ^ (m - 1) := by
  have ⟨j₀, hj₀⟩ : ∃ j₀ : Fin m, Δr j₀ ≠ 0 := Function.ne_iff.mp hNe
  let Rest := { j : Fin m // j ≠ j₀ }
  have hCardRest : Fintype.card Rest = m - 1 := by
    have hEq : (Finset.univ.filter (fun j : Fin m => j ≠ j₀)) = Finset.univ.erase j₀ := by
      ext j
      simp [Finset.mem_erase]
    rw [Fintype.card_subtype, hEq, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin]
  have hFunCard : Fintype.card (Rest → F) = (Fintype.card F) ^ (m - 1) := by
    rw [Fintype.card_fun, hCardRest]
  rw [← hFunCard, ← Finset.card_univ]
  refine Finset.card_bij
    (fun (h : Fin m → F) _ (j : Rest) => h j.1)
    (fun _ _ => Finset.mem_univ _)
    ?_ ?_
  · intro h₁ hh₁ h₂ hh₂ hRestEq
    have hSum₁ : ∑ j : Fin m, h₁ j * Δr j = t := (Finset.mem_filter.mp hh₁).2
    have hSum₂ : ∑ j : Fin m, h₂ j * Δr j = t := (Finset.mem_filter.mp hh₂).2
    have hSplit₁ := Finset.add_sum_erase Finset.univ (fun j => h₁ j * Δr j) (Finset.mem_univ j₀)
    have hSplit₂ := Finset.add_sum_erase Finset.univ (fun j => h₂ j * Δr j) (Finset.mem_univ j₀)
    have hEraseEq :
        ∑ j ∈ Finset.univ.erase j₀, h₁ j * Δr j = ∑ j ∈ Finset.univ.erase j₀, h₂ j * Δr j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjNe : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      have hVal := congrFun hRestEq ⟨j, hjNe⟩
      dsimp only at hVal
      rw [hVal]
    have hPivotMul : h₁ j₀ * Δr j₀ = h₂ j₀ * Δr j₀ := by
      have h1 : h₁ j₀ * Δr j₀ + ∑ j ∈ Finset.univ.erase j₀, h₁ j * Δr j = t := by
        rw [hSplit₁]; exact hSum₁
      have h2 : h₂ j₀ * Δr j₀ + ∑ j ∈ Finset.univ.erase j₀, h₂ j * Δr j = t := by
        rw [hSplit₂]; exact hSum₂
      rw [hEraseEq] at h1
      exact add_right_cancel (h1.trans h2.symm)
    have hPivot : h₁ j₀ = h₂ j₀ := mul_right_cancel₀ hj₀ hPivotMul
    funext j
    by_cases hj : j = j₀
    · rw [hj, hPivot]
    · exact congrFun hRestEq ⟨j, hj⟩
  · intro u _
    let restSum : F :=
      ∑ k ∈ Finset.univ.erase j₀,
        (if hk : k = j₀ then (0 : F) else u ⟨k, hk⟩) * Δr k
    let h : Fin m → F := fun j =>
      if hj : j = j₀ then (t - restSum) * (Δr j₀)⁻¹ else u ⟨j, hj⟩
    refine ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [← Finset.add_sum_erase Finset.univ (fun j => h j * Δr j) (Finset.mem_univ j₀)]
      have hRestEq : ∑ k ∈ Finset.univ.erase j₀, h k * Δr k = restSum := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkNe : k ≠ j₀ := (Finset.mem_erase.mp hk).1
        simp [h, hkNe]
      rw [hRestEq]
      have hAtPivot : h j₀ * Δr j₀ = t - restSum := by
        simp [h, inv_mul_cancel_right₀ hj₀]
      rw [hAtPivot, sub_add_cancel]
    · funext j
      simp [h, j.2]

/-- **Exact Uniform `1 / |F|` Collision Probability (`innerProduct_hash_collision_prob_eq_inv_card`):**
For any nonzero `Δr : Fin m → F` and target `t : F`, a uniformly chosen key `h : Fin m → F` hits
`⟨h, Δr⟩ = t` with exact probability `(|F| : ℚ)⁻¹`. -/
theorem innerProduct_hash_collision_prob_eq_inv_card
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m : Nat} (Δr : Fin m → F) (hNe : Δr ≠ 0) (t : F) :
    ((Finset.univ.filter (fun h : Fin m → F => ∑ j : Fin m, h j * Δr j = t)).card : ℚ) /
        ((Fintype.card (Fin m → F) : ℚ)) =
      (Fintype.card F : ℚ)⁻¹ := by
  have ⟨j₀, _⟩ : ∃ j₀ : Fin m, Δr j₀ ≠ 0 := Function.ne_iff.mp hNe
  have hmPos : 1 ≤ m := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le j₀.val) j₀.isLt)
  have hFPos : (0 : ℚ) < (Fintype.card F : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hFNe : (Fintype.card F : ℚ) ≠ 0 := ne_of_gt hFPos
  rw [innerProduct_hash_fiber_card Δr hNe t, Fintype.card_fun, Fintype.card_fin]
  push_cast
  have hPow : (Fintype.card F : ℚ) ^ m = (Fintype.card F : ℚ) ^ (m - 1) * (Fintype.card F : ℚ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hmPos, pow_succ]
  rw [hPow]
  have hPowNe : (Fintype.card F : ℚ) ^ (m - 1) ≠ 0 := pow_ne_zero _ hFNe
  field_simp

/-- **88-Ring `Whiteout` Leftover-Hash Exact Fiber Count (`whiteout_88ring_lhl_collision_card`):**
For any nonzero 88-ring salt difference `Δr : Fin 88 → F` and scalar target `t : F`, exactly
`|F|^87` hash keys collide on `⟨h, Δr⟩ = t`. -/
theorem whiteout_88ring_lhl_collision_card
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (Δr : Fin 88 → F) (hNe : Δr ≠ 0) (t : F) :
    (Finset.univ.filter (fun h : Fin 88 → F => ∑ j : Fin 88, h j * Δr j = t)).card =
      (Fintype.card F) ^ 87 :=
  innerProduct_hash_fiber_card Δr hNe t

/-- **88-Ring `Whiteout` Leftover-Hash Uniform `1 / |F|` Collision Probability (`whiteout_88ring_lhl_collision_prob`):**
For any nonzero 88-ring salt difference `Δr : Fin 88 → F`, the inner-product universal hash achieves
exact uniform collision probability `1 / |F|`. -/
theorem whiteout_88ring_lhl_collision_prob
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (Δr : Fin 88 → F) (hNe : Δr ≠ 0) (t : F) :
    ((Finset.univ.filter (fun h : Fin 88 → F => ∑ j : Fin 88, h j * Δr j = t)).card : ℚ) /
        ((Fintype.card (Fin 88 → F) : ℚ)) =
      1 / (Fintype.card F : ℚ) := by
  rw [innerProduct_hash_collision_prob_eq_inv_card Δr hNe t, one_div]

end AuroraSoundness
