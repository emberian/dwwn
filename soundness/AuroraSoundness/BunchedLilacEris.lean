module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.NNRat.BigOperators
public import Mathlib.Data.NNRat.Defs
public import Mathlib.Data.NNRat.Lemmas
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Aurora.Link.BiCTree
public import Aurora.Prob.OwlAgility
public import Aurora.Proof.FoldCore
public import AuroraSoundness.CommRingBridge

/-!
# `AuroraSoundness.BunchedLilacEris` — True Lilac Probabilistic Separation Logic (`P ∗ Q`) + Eris Rational Error Credits (`↯(ε)`) Over `Mathlib`

Eliminates `Aurora.Prob.OwlAgility`'s flat `Fin (a * b)` `packPair`/`unpackPair` global coin
re-indexing by mechanizing **Lilac** (`Li, Ahmed, Holtzen`, PLDI 2023) and **Eris / Alerus**
(`Aguirre et al.` 2024; `Bai, Tassarotti` `arXiv:2607.12282`) over fixed ambient finite rational
probability spaces `(Ω, P : Ω → ℚ≥0)` bridged directly to Mathlib `PMF Ω`:

1. **Finite Sub-`σ`-Algebra Kripke Resource Monoid (`FinSubAlg Ω`, `LilacErisRes Ω`):**
   - Represents finite sub-`σ`-algebras on `Ω` via decidable equivalence partitions (`FinSubAlg Ω`)
     with lattice join `F₁ ⊔ F₂` (partition refinement) and trivial unit `⊥ = {∅, Ω}`;
   - Proves the fixed-measure finite form of **Lilac Theorem 2.4** (`indepSubAlg_assoc_iff`, `LilacErisRes.op_assoc`,
     `op_comm`, `op_unit_left`, `op_mono`), establishing that independent sub-`σ`-algebra
     combination paired with additive rational error credits `(F, ε : ℚ≥0)` forms a Kripke
     Resource Monoid with **zero** sample-space type change `Ω`!

2. **Bunched Assertion Model (`ProbProp S`), Lilac Lemma 2.5, & Product Coordinate Footprints:**
   - Defines upward-closed assertions `ProbProp S`, separating conjunction `P ∗ₚ Q`, magic wand
     `P -∗ₚ Q` (proving BI residuation `sep_wand_adj`), random-variable ownership `ownRv S X`,
     and marginal distribution `hasDist S X d`;
   - Proves **Lilac Lemma 2.5 (`sep_hasDist_iff_joint_factors`)**: `((X ~ dX) ∗ₚ (Y ~ dY))` holds
     on `(⊤, 0)` iff `P_{X,Y}(x, y) = dX(x) * dY(y)` (marginal factorization on fixed `Ω`);
   - Proves **`coordSubAlg_disjoint_indep`**: disjoint coordinate footprints `Disjoint J₁ J₂` on a
     cylinder product space `Ω = ∀ i : I, α i` factor independently with `0` index re-packing.

3. **Eris Rational Error Credits (`errCredit ε` = `↯(ε)`), Wander Framing, & `OpeningShipped` HVZK:**
   - Proves credit splitting **`errCredit (ε₁ + ε₂) ⊣⊢ₚ errCredit ε₁ ∗ₚ errCredit ε₂`**
     (`errCredit_split_iff`), credit exhaustion **`errCredit 1` ⇒ `False`** on valid resources
     (`credit < 1`), and random bad-set exclusion (`approxWander_err_rand_spend`);
   - Proves **`approxWander_frame`** (approximate probabilistic Hoare/wander framing from
     `LilacErisRes.op_assoc`), framing untouched OTP / random banks across `Aurora.Link.BiCTree`
     and `Aurora.Prob.OwlAgility.UcModule` transitions with `0` coin re-indexing;
   - Proves **`lilac_otp_frame`** (`(K ~ Unif G) ∗ₚ R ⊢ₚ (K + M ~ Unif G) ∗ₚ R`) and discharges
     multi-round / `OpeningShipped` (`UniformPlanLayout`) OTP HVZK via `P ∗ₚ Q` framing!
-/

@[expose] public section

namespace AuroraSoundness

open Finset
open scoped BigOperators NNRat

/-! ## 1. Finite Rational Probability Spaces `(Ω, P : Ω → ℚ≥0)` & Mathlib `PMF Ω` Bridge -/

/-- Ambient finite probability space `(Ω, P : Ω → ℚ≥0)` with exact total mass `1`. -/
structure FinProbSpace (Ω : Type) [Fintype Ω] [DecidableEq Ω] where
  P          : Ω → ℚ≥0
  sum_eq_one : ∑ ω : Ω, P ω = 1

namespace FinProbSpace

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

/-- Probability mass `P(E) = ∑_{ω ∈ E} P(ω)` of an event `E : Finset Ω`. -/
def eventProb (S : FinProbSpace Ω) (E : Finset Ω) : ℚ≥0 :=
  ∑ ω ∈ E, S.P ω

@[simp]
theorem eventProb_empty (S : FinProbSpace Ω) : S.eventProb ∅ = 0 := by
  simp [eventProb]

@[simp]
theorem eventProb_univ (S : FinProbSpace Ω) : S.eventProb Finset.univ = 1 :=
  S.sum_eq_one

theorem eventProb_union_disjoint (S : FinProbSpace Ω) {E₁ E₂ : Finset Ω}
    (hDisj : Disjoint E₁ E₂) :
    S.eventProb (E₁ ∪ E₂) = S.eventProb E₁ + S.eventProb E₂ :=
  Finset.sum_union hDisj

theorem eventProb_le_one (S : FinProbSpace Ω) (E : Finset Ω) :
    S.eventProb E ≤ 1 := by
  rw [← S.eventProb_univ]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ E)

/-- Marginal probability mass of random variable `X : Ω → A` at value `a : A`. -/
def marginal {A : Type} [DecidableEq A] (S : FinProbSpace Ω) (X : Ω → A) (a : A) : ℚ≥0 :=
  S.eventProb (Finset.univ.filter fun ω => X ω = a)

theorem sum_marginal_eq_one {A : Type} [Fintype A] [DecidableEq A]
    (S : FinProbSpace Ω) (X : Ω → A) :
    ∑ a : A, S.marginal X a = 1 := by
  unfold marginal eventProb
  rw [← Finset.sum_biUnion]
  · have hAll : (Finset.univ : Finset A).biUnion
        (fun a => Finset.univ.filter fun ω : Ω => X ω = a) = Finset.univ := by
      ext ω
      simp
    rw [hAll]
    exact S.sum_eq_one
  · intro a₁ _ a₂ _ hNe
    rw [Function.onFun, Finset.disjoint_left]
    intro ω h1 h2
    exact hNe ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

/-- Exact embedding of `FinProbSpace Ω` into Mathlib's `PMF Ω`. -/
noncomputable def toPMF (S : FinProbSpace Ω) : PMF Ω :=
  ⟨fun ω => ((S.P ω : NNReal) : ENNReal), by
    have hCastSum : (∑ ω : Ω, ((S.P ω : NNReal) : ENNReal)) = 1 := by
      have castSum (t : Finset Ω) :
          (∑ ω ∈ t, ((S.P ω : NNReal) : ENNReal)) =
          ((∑ ω ∈ t, (S.P ω : NNReal) : NNReal) : ENNReal) := by
        induction t using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, ENNReal.coe_add]
      rw [castSum]
      have hNN : (∑ ω : Ω, (S.P ω : NNReal)) = ((∑ ω : Ω, S.P ω : ℚ≥0) : NNReal) := by
        push_cast; rfl
      rw [hNN, S.sum_eq_one]
      simp
    rw [← hCastSum]
    exact hasSum_fintype _⟩

theorem toPMF_apply (S : FinProbSpace Ω) (ω : Ω) :
    S.toPMF ω = ((S.P ω : NNReal) : ENNReal) := rfl

end FinProbSpace

/-! ## 2. Finite Sub-`σ`-Algebras (`FinSubAlg Ω`) & Lilac's Kripke Resource Monoid -/

/-- Finite sub-`σ`-algebra on `Ω`, represented canonically by its decidable atomic equivalence
relation `rel : Ω → Ω → Bool` (`ω₁ ~_F ω₂` iff `F` cannot separate `ω₁` from `ω₂`). -/
structure FinSubAlg (Ω : Type) where
  rel   : Ω → Ω → Bool
  refl  : ∀ ω, rel ω ω = true
  symm  : ∀ ω₁ ω₂, rel ω₁ ω₂ = rel ω₂ ω₁
  trans : ∀ ω₁ ω₂ ω₃, rel ω₁ ω₂ = true → rel ω₂ ω₃ = true → rel ω₁ ω₃ = true

namespace FinSubAlg

@[ext]
theorem ext {Ω : Type} {F₁ F₂ : FinSubAlg Ω} (h : F₁.rel = F₂.rel) : F₁ = F₂ := by
  cases F₁; cases F₂; cases h; rfl

/-- Sub-`σ`-algebra inclusion `F₁ ≤ F₂`: every event measurable in `F₁` is measurable in `F₂`
(equivalently, `F₂`'s partition refines `F₁`'s partition). -/
instance {Ω : Type} : LE (FinSubAlg Ω) where
  le F₁ F₂ := ∀ ω₁ ω₂, F₂.rel ω₁ ω₂ = true → F₁.rel ω₁ ω₂ = true

instance {Ω : Type} : PartialOrder (FinSubAlg Ω) where
  le := (· ≤ ·)
  le_refl _ _ _ h := h
  le_trans _ _ _ h12 h23 ω₁ ω₂ h := h12 ω₁ ω₂ (h23 ω₁ ω₂ h)
  le_antisymm F₁ F₂ h12 h21 := ext <| funext fun ω₁ => funext fun ω₂ => by
    cases h1 : F₁.rel ω₁ ω₂ <;> cases h2 : F₂.rel ω₁ ω₂
    · rfl
    · have := h12 ω₁ ω₂ h2; rw [h1] at this; cases this
    · have := h21 ω₁ ω₂ h1; rw [h2] at this; cases this
    · rfl

/-- Trivial sub-`σ`-algebra `⊥ = {∅, Ω}` (Lilac's unit probability space `1`). -/
def bot (Ω : Type) : FinSubAlg Ω where
  rel _ _ := true
  refl _ := rfl
  symm _ _ := rfl
  trans _ _ _ _ _ := rfl

instance {Ω : Type} : OrderBot (FinSubAlg Ω) where
  bot := bot Ω
  bot_le _ _ _ _ := rfl

/-- Full discrete `σ`-algebra `⊤ = 𝒫(Ω)`. -/
def top (Ω : Type) [DecidableEq Ω] : FinSubAlg Ω where
  rel ω₁ ω₂ := decide (ω₁ = ω₂)
  refl ω := decide_eq_true rfl
  symm ω₁ ω₂ := by simp [eq_comm]
  trans ω₁ ω₂ ω₃ h1 h2 := decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2))

theorem le_top {Ω : Type} [DecidableEq Ω] (F : FinSubAlg Ω) : F ≤ top Ω := by
  intro ω₁ ω₂ h
  have hEq : ω₁ = ω₂ := of_decide_eq_true h
  subst hEq
  exact F.refl ω₁

/-- Sub-`σ`-algebra join `F₁ ⊔ F₂` (smallest `σ`-algebra containing both `F₁` and `F₂`). -/
def sup {Ω : Type} (F₁ F₂ : FinSubAlg Ω) : FinSubAlg Ω where
  rel ω₁ ω₂ := F₁.rel ω₁ ω₂ && F₂.rel ω₁ ω₂
  refl ω := by simp [F₁.refl ω, F₂.refl ω]
  symm ω₁ ω₂ := by simp [F₁.symm ω₁ ω₂, F₂.symm ω₁ ω₂]
  trans ω₁ ω₂ ω₃ h12 h23 := by
    simp only [Bool.and_eq_true] at h12 h23 ⊢
    exact ⟨F₁.trans _ _ _ h12.1 h23.1, F₂.trans _ _ _ h12.2 h23.2⟩

instance {Ω : Type} : Max (FinSubAlg Ω) := ⟨sup⟩

theorem sup_comm {Ω : Type} (F₁ F₂ : FinSubAlg Ω) : F₁ ⊔ F₂ = F₂ ⊔ F₁ := by
  ext ω₁ ω₂; exact Bool.and_comm _ _

theorem sup_assoc {Ω : Type} (F₁ F₂ F₃ : FinSubAlg Ω) :
    (F₁ ⊔ F₂) ⊔ F₃ = F₁ ⊔ (F₂ ⊔ F₃) := by
  ext ω₁ ω₂; exact Bool.and_assoc _ _ _

@[simp]
theorem bot_sup {Ω : Type} (F : FinSubAlg Ω) : ⊥ ⊔ F = F := by
  ext ω₁ ω₂; exact Bool.true_and _

@[simp]
theorem sup_bot {Ω : Type} (F : FinSubAlg Ω) : F ⊔ ⊥ = F := by
  ext ω₁ ω₂; exact Bool.and_true _

theorem le_sup_left {Ω : Type} (F₁ F₂ : FinSubAlg Ω) : F₁ ≤ F₁ ⊔ F₂ :=
  fun _ _ h => (Bool.and_eq_true _ _).mp h |>.1

theorem le_sup_right {Ω : Type} (F₁ F₂ : FinSubAlg Ω) : F₂ ≤ F₁ ⊔ F₂ :=
  fun _ _ h => (Bool.and_eq_true _ _).mp h |>.2

theorem sup_le {Ω : Type} {F₁ F₂ G : FinSubAlg Ω} (h₁ : F₁ ≤ G) (h₂ : F₂ ≤ G) :
    F₁ ⊔ F₂ ≤ G :=
  fun ω₁ ω₂ h => Bool.and_eq_true _ _ |>.mpr ⟨h₁ ω₁ ω₂ h, h₂ ω₁ ω₂ h⟩

/-- Event `E : Finset Ω` is `F`-measurable when it is closed under `F`'s equivalence classes. -/
def MeasurableEvent {Ω : Type} (F : FinSubAlg Ω) (E : Finset Ω) : Prop :=
  ∀ ω₁ ω₂, F.rel ω₁ ω₂ = true → (ω₁ ∈ E ↔ ω₂ ∈ E)

theorem measurableEvent_empty {Ω : Type} (F : FinSubAlg Ω) : F.MeasurableEvent ∅ := by
  intro _ _ _; simp

theorem measurableEvent_univ {Ω : Type} [Fintype Ω] (F : FinSubAlg Ω) :
    F.MeasurableEvent Finset.univ := by
  intro _ _ _; simp

theorem measurableEvent_inter {Ω : Type} [DecidableEq Ω] {F : FinSubAlg Ω} {E₁ E₂ : Finset Ω}
    (h₁ : F.MeasurableEvent E₁) (h₂ : F.MeasurableEvent E₂) :
    F.MeasurableEvent (E₁ ∩ E₂) := by
  intro ω₁ ω₂ hRel
  simp [h₁ ω₁ ω₂ hRel, h₂ ω₁ ω₂ hRel]

theorem measurableEvent_mono {Ω : Type} {F₁ F₂ : FinSubAlg Ω} (hLe : F₁ ≤ F₂)
    {E : Finset Ω} (hE : F₁.MeasurableEvent E) : F₂.MeasurableEvent E :=
  fun ω₁ ω₂ hRel => hE ω₁ ω₂ (hLe ω₁ ω₂ hRel)

/-- Atomic equivalence class `[ω]_F` of `ω` in `F`. -/
def atomOf {Ω : Type} [Fintype Ω] (F : FinSubAlg Ω) (ω : Ω) : Finset Ω :=
  Finset.univ.filter fun ω' => F.rel ω ω' = true

theorem mem_atomOf {Ω : Type} [Fintype Ω] (F : FinSubAlg Ω) (ω ω' : Ω) :
    ω' ∈ F.atomOf ω ↔ F.rel ω ω' = true := by
  simp [atomOf]

theorem self_mem_atomOf {Ω : Type} [Fintype Ω] (F : FinSubAlg Ω) (ω : Ω) :
    ω ∈ F.atomOf ω :=
  (F.mem_atomOf ω ω).mpr (F.refl ω)

theorem measurableEvent_atomOf {Ω : Type} [Fintype Ω] (F : FinSubAlg Ω) (ω : Ω) :
    F.MeasurableEvent (F.atomOf ω) := by
  intro ω₁ ω₂ h12
  simp only [mem_atomOf]
  constructor
  · intro h1; exact F.trans ω ω₁ ω₂ h1 h12
  · intro h2
    have h21 : F.rel ω₂ ω₁ = true := by rw [F.symm ω₂ ω₁]; exact h12
    exact F.trans ω ω₂ ω₁ h2 h21

theorem atomOf_sup {Ω : Type} [Fintype Ω] [DecidableEq Ω] (F₁ F₂ : FinSubAlg Ω) (ω : Ω) :
    (F₁ ⊔ F₂).atomOf ω = F₁.atomOf ω ∩ F₂.atomOf ω := by
  ext ω'
  simp [atomOf, Max.max, sup, Bool.and_eq_true]

/-- Finite set of all distinct atoms partitioning `Ω` under `F`. -/
def atoms {Ω : Type} [Fintype Ω] [DecidableEq Ω] (F : FinSubAlg Ω) : Finset (Finset Ω) :=
  (Finset.univ : Finset Ω).image F.atomOf

theorem atoms_pairwise_disjoint {Ω : Type} [Fintype Ω] [DecidableEq Ω] (F : FinSubAlg Ω) :
    Set.PairwiseDisjoint (F.atoms : Set (Finset Ω)) id := by
  intro A₁ hA₁ A₂ hA₂ hNe
  rcases Finset.mem_image.mp hA₁ with ⟨ω₁, _, rfl⟩
  rcases Finset.mem_image.mp hA₂ with ⟨ω₂, _, rfl⟩
  change Disjoint (F.atomOf ω₁) (F.atomOf ω₂)
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  apply hNe
  ext y
  simp only [mem_atomOf] at hx₁ hx₂ ⊢
  have h12 : F.rel ω₁ ω₂ = true := by
    have hx2' : F.rel x ω₂ = true := by rw [F.symm x ω₂]; exact hx₂
    exact F.trans ω₁ x ω₂ hx₁ hx2'
  have h21 : F.rel ω₂ ω₁ = true := by rw [F.symm ω₂ ω₁]; exact h12
  exact ⟨fun h => F.trans ω₂ ω₁ y h21 h, fun h => F.trans ω₁ ω₂ y h12 h⟩

/-- Every `F`-measurable event `E` is the exact disjoint union of the `F`-atoms contained in `E`. -/
theorem measurableEvent_eq_biUnion_atoms {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (F : FinSubAlg Ω) {E : Finset Ω} (hE : F.MeasurableEvent E) :
    E = (F.atoms.filter fun A => A ⊆ E).biUnion id := by
  ext ω
  simp only [Finset.mem_biUnion, Finset.mem_filter, id_eq]
  constructor
  · intro hω
    refine ⟨F.atomOf ω, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ ω), ?_⟩, F.self_mem_atomOf ω⟩
    intro ω' hω'
    exact (hE ω ω' ((F.mem_atomOf ω ω').mp hω')).mp hω
  · rintro ⟨A, ⟨_, hSub⟩, hωA⟩
    exact hSub hωA

end FinSubAlg

/-! ### 2.1 Probabilistic Independence of Sub-`σ`-Algebras & Lilac Theorem 2.4 -/

/-- Two sub-`σ`-algebras `F₁, F₂` on `(Ω, S)` are probabilistically independent when
`S.eventProb (E₁ ∩ E₂) = S.eventProb E₁ * S.eventProb E₂` for all measurable `E₁ ∈ F₁, E₂ ∈ F₂`. -/
def IndepSubAlg {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (S : FinProbSpace Ω) (F₁ F₂ : FinSubAlg Ω) : Prop :=
  ∀ E₁ E₂ : Finset Ω, F₁.MeasurableEvent E₁ → F₂.MeasurableEvent E₂ →
    S.eventProb (E₁ ∩ E₂) = S.eventProb E₁ * S.eventProb E₂

section IndepLaws

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (S : FinProbSpace Ω)

theorem indepSubAlg_symm {F₁ F₂ : FinSubAlg Ω} (h : IndepSubAlg S F₁ F₂) :
    IndepSubAlg S F₂ F₁ := by
  intro E₂ E₁ hE₂ hE₁
  rw [Finset.inter_comm, mul_comm]
  exact h E₁ E₂ hE₁ hE₂

theorem indepSubAlg_mono {F₁ F₁' F₂ F₂' : FinSubAlg Ω}
    (h₁ : F₁' ≤ F₁) (h₂ : F₂' ≤ F₂) (hInd : IndepSubAlg S F₁ F₂) :
    IndepSubAlg S F₁' F₂' :=
  fun E₁ E₂ hE₁ hE₂ => hInd E₁ E₂ (FinSubAlg.measurableEvent_mono h₁ hE₁) (FinSubAlg.measurableEvent_mono h₂ hE₂)

theorem indepSubAlg_bot_left (F : FinSubAlg Ω) : IndepSubAlg S ⊥ F := by
  intro E₁ E₂ hE₁ _
  rcases E₁.eq_empty_or_nonempty with rfl | ⟨ω₀, hω₀⟩
  · simp
  · have hUniv : E₁ = Finset.univ := by
      ext ω
      simp only [Finset.mem_univ, iff_true]
      exact (hE₁ ω₀ ω rfl).mp hω₀
    subst hUniv
    simp [S.eventProb_univ]

theorem indepSubAlg_bot_right (F : FinSubAlg Ω) : IndepSubAlg S F ⊥ :=
  indepSubAlg_symm S (indepSubAlg_bot_left S F)

/-- **Atom-Factorization Characterization of `IndepSubAlg` (`indepSubAlg_iff_atoms`):**
`F₁` and `F₂` are `S`-independent iff `S.eventProb` factors across every pair of atoms
`F₁.atomOf ω₁` and `F₂.atomOf ω₂`. -/
theorem indepSubAlg_iff_atoms (F₁ F₂ : FinSubAlg Ω) :
    IndepSubAlg S F₁ F₂ ↔
      ∀ ω₁ ω₂ : Ω,
        S.eventProb (F₁.atomOf ω₁ ∩ F₂.atomOf ω₂) =
          S.eventProb (F₁.atomOf ω₁) * S.eventProb (F₂.atomOf ω₂) := by
  constructor
  · intro h ω₁ ω₂
    exact h _ _ (F₁.measurableEvent_atomOf ω₁) (F₂.measurableEvent_atomOf ω₂)
  · intro hAtoms E₁ E₂ hE₁ hE₂
    let A₁ := F₁.atoms.filter fun A => A ⊆ E₁
    let A₂ := F₂.atoms.filter fun B => B ⊆ E₂
    have hEq1 : E₁ = A₁.biUnion id := F₁.measurableEvent_eq_biUnion_atoms hE₁
    have hEq2 : E₂ = A₂.biUnion id := F₂.measurableEvent_eq_biUnion_atoms hE₂
    have hDisj1 : Set.PairwiseDisjoint (A₁ : Set (Finset Ω)) id :=
      F₁.atoms_pairwise_disjoint.subset (Finset.filter_subset _ _)
    have hDisj2 : Set.PairwiseDisjoint (A₂ : Set (Finset Ω)) id :=
      F₂.atoms_pairwise_disjoint.subset (Finset.filter_subset _ _)
    have hProb1 : S.eventProb E₁ = ∑ A ∈ A₁, S.eventProb A := by
      conv_lhs => rw [hEq1]
      unfold FinProbSpace.eventProb
      rw [Finset.sum_biUnion hDisj1]
      rfl
    have hProb2 : S.eventProb E₂ = ∑ B ∈ A₂, S.eventProb B := by
      conv_lhs => rw [hEq2]
      unfold FinProbSpace.eventProb
      rw [Finset.sum_biUnion hDisj2]
      rfl
    have hInterDecomp : E₁ ∩ E₂ = (A₁ ×ˢ A₂).biUnion (fun p => p.1 ∩ p.2) := by
      conv_lhs => rw [hEq1, hEq2]
      ext ω
      simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_product, id_eq, Prod.exists]
      constructor
      · rintro ⟨⟨a, ha, hωa⟩, ⟨b, hb, hωb⟩⟩
        exact ⟨a, b, ⟨ha, hb⟩, hωa, hωb⟩
      · rintro ⟨a, b, ⟨ha, hb⟩, hωa, hωb⟩
        exact ⟨⟨a, ha, hωa⟩, ⟨b, hb, hωb⟩⟩
    have hDisjProd : Set.PairwiseDisjoint (↑(A₁ ×ˢ A₂) : Set (Finset Ω × Finset Ω))
        (fun p => p.1 ∩ p.2) := by
      intro p₁ hp₁ p₂ hp₂ hNe
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hp₁ hp₂
      rw [Function.onFun, Finset.disjoint_left]
      intro ω hω₁ hω₂
      rcases Finset.mem_inter.mp hω₁ with ⟨h1L, h1R⟩
      rcases Finset.mem_inter.mp hω₂ with ⟨h2L, h2R⟩
      apply hNe
      have hEqL : p₁.1 = p₂.1 := by
        by_contra hNeL
        exact Finset.disjoint_left.mp (hDisj1 hp₁.1 hp₂.1 hNeL) h1L h2L
      have hEqR : p₁.2 = p₂.2 := by
        by_contra hNeR
        exact Finset.disjoint_left.mp (hDisj2 hp₁.2 hp₂.2 hNeR) h1R h2R
      exact Prod.ext hEqL hEqR
    have hEachPair : ∀ p ∈ A₁ ×ˢ A₂,
        S.eventProb (p.1 ∩ p.2) = S.eventProb p.1 * S.eventProb p.2 := by
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hp1).1 with ⟨ω₁, _, hEqA⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hp2).1 with ⟨ω₂, _, hEqB⟩
      rw [← hEqA, ← hEqB]
      exact hAtoms ω₁ ω₂
    calc
      S.eventProb (E₁ ∩ E₂)
          = ∑ p ∈ A₁ ×ˢ A₂, S.eventProb (p.1 ∩ p.2) := by
              rw [hInterDecomp]
              unfold FinProbSpace.eventProb
              rw [Finset.sum_biUnion hDisjProd]
      _ = ∑ p ∈ A₁ ×ˢ A₂, S.eventProb p.1 * S.eventProb p.2 :=
            Finset.sum_congr rfl hEachPair
      _ = (∑ A ∈ A₁, S.eventProb A) * (∑ B ∈ A₂, S.eventProb B) := by
            rw [Finset.sum_product, Finset.sum_mul_sum]
      _ = S.eventProb E₁ * S.eventProb E₂ := by rw [← hProb1, ← hProb2]

/-- **Lilac Theorem 2.4 — Associativity of Independent Sub-`σ`-Algebra Combination
(`indepSubAlg_assoc_iff`):**
`(F₁ ⊥_S F₂ ∧ (F₁ ⊔ F₂) ⊥_S F₃) ↔ (F₂ ⊥_S F₃ ∧ F₁ ⊥_S (F₂ ⊔ F₃))`. -/
theorem indepSubAlg_assoc_iff (F₁ F₂ F₃ : FinSubAlg Ω) :
    (IndepSubAlg S F₁ F₂ ∧ IndepSubAlg S (F₁ ⊔ F₂) F₃) ↔
      (IndepSubAlg S F₂ F₃ ∧ IndepSubAlg S F₁ (F₂ ⊔ F₃)) := by
  have forward : ∀ G₁ G₂ G₃ : FinSubAlg Ω,
      IndepSubAlg S G₁ G₂ → IndepSubAlg S (G₁ ⊔ G₂) G₃ →
      IndepSubAlg S G₂ G₃ ∧ IndepSubAlg S G₁ (G₂ ⊔ G₃) := by
    intro G₁ G₂ G₃ h12 h12_3
    have h23 : IndepSubAlg S G₂ G₃ :=
      indepSubAlg_mono S (FinSubAlg.le_sup_right G₁ G₂) le_rfl h12_3
    refine ⟨h23, (indepSubAlg_iff_atoms S G₁ (G₂ ⊔ G₃)).mpr fun ω₁ ω₂₃ => ?_⟩
    rw [FinSubAlg.atomOf_sup G₂ G₃ ω₂₃]
    have hA1 : G₁.MeasurableEvent (G₁.atomOf ω₁) := G₁.measurableEvent_atomOf ω₁
    have hA2 : G₂.MeasurableEvent (G₂.atomOf ω₂₃) := G₂.measurableEvent_atomOf ω₂₃
    have hA3 : G₃.MeasurableEvent (G₃.atomOf ω₂₃) := G₃.measurableEvent_atomOf ω₂₃
    have hA12 : (G₁ ⊔ G₂).MeasurableEvent (G₁.atomOf ω₁ ∩ G₂.atomOf ω₂₃) :=
      FinSubAlg.measurableEvent_inter
        (G₁.measurableEvent_mono (FinSubAlg.le_sup_left G₁ G₂) hA1)
        (G₂.measurableEvent_mono (FinSubAlg.le_sup_right G₁ G₂) hA2)
    rw [← Finset.inter_assoc,
        h12_3 (G₁.atomOf ω₁ ∩ G₂.atomOf ω₂₃) (G₃.atomOf ω₂₃) hA12 hA3,
        h12 (G₁.atomOf ω₁) (G₂.atomOf ω₂₃) hA1 hA2,
        mul_assoc,
        ← h23 (G₂.atomOf ω₂₃) (G₃.atomOf ω₂₃) hA2 hA3]
  constructor
  · rintro ⟨h12, h12_3⟩
    exact forward F₁ F₂ F₃ h12 h12_3
  · rintro ⟨h23, h1_23⟩
    have h32 := indepSubAlg_symm S h23
    have h32_1 : IndepSubAlg S (F₃ ⊔ F₂) F₁ := by
      rw [FinSubAlg.sup_comm F₃ F₂]
      exact indepSubAlg_symm S h1_23
    obtain ⟨h21, h3_21⟩ := forward F₃ F₂ F₁ h32 h32_1
    refine ⟨indepSubAlg_symm S h21, ?_⟩
    rw [FinSubAlg.sup_comm F₁ F₂]
    exact indepSubAlg_symm S h3_21

end IndepLaws

/-! ### 2.2 Unified Lilac + Eris Resource Monoid (`LilacErisRes Ω`) -/

/-- Unified Lilac + Eris resource: an owned sub-`σ`-algebra `subAlg : FinSubAlg Ω` paired with an
affine rational error-credit budget `credit : ℚ≥0`. -/
structure LilacErisRes (Ω : Type) where
  subAlg : FinSubAlg Ω
  credit : ℚ≥0

namespace LilacErisRes

instance {Ω : Type} : LE (LilacErisRes Ω) where
  le r₁ r₂ := r₁.subAlg ≤ r₂.subAlg ∧ r₁.credit ≤ r₂.credit

instance {Ω : Type} : PartialOrder (LilacErisRes Ω) where
  le := (· ≤ ·)
  le_refl r := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h12 h23 := ⟨h12.1.trans h23.1, h12.2.trans h23.2⟩
  le_antisymm r₁ r₂ h12 h21 := by
    cases r₁; cases r₂
    congr
    · exact le_antisymm h12.1 h21.1
    · exact le_antisymm h12.2 h21.2

/-- Empty / unit resource `(⊥, 0)`. -/
def unit (Ω : Type) : LilacErisRes Ω := ⟨⊥, 0⟩

/-- Resource validity predicate (`credit < 1`, validating Eris's `↯(1) ⊢ False` rule). -/
def Valid {Ω : Type} (r : LilacErisRes Ω) : Prop := r.credit < 1

open Classical in
/-- Partial commutative monoid composition `r₁ • r₂`: combines independent sub-`σ`-algebras by
`⊔` and sums Eris error credits `credit₁ + credit₂`. -/
noncomputable def op {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (S : FinProbSpace Ω) (r₁ r₂ : LilacErisRes Ω) : Option (LilacErisRes Ω) :=
  if IndepSubAlg S r₁.subAlg r₂.subAlg then
    some ⟨r₁.subAlg ⊔ r₂.subAlg, r₁.credit + r₂.credit⟩
  else
    none

section PcmLaws

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (S : FinProbSpace Ω)

theorem op_eq_some_iff {r₁ r₂ r : LilacErisRes Ω} :
    op S r₁ r₂ = some r ↔
      IndepSubAlg S r₁.subAlg r₂.subAlg ∧
      r = ⟨r₁.subAlg ⊔ r₂.subAlg, r₁.credit + r₂.credit⟩ := by
  classical
  unfold op
  split_ifs with h
  · simp [h, eq_comm]
  · simp [h]

theorem op_comm (r₁ r₂ : LilacErisRes Ω) : op S r₁ r₂ = op S r₂ r₁ := by
  classical
  unfold op
  by_cases h : IndepSubAlg S r₁.subAlg r₂.subAlg
  · have hSym := indepSubAlg_symm S h
    simp [h, hSym, FinSubAlg.sup_comm, add_comm]
  · have hSym : ¬ IndepSubAlg S r₂.subAlg r₁.subAlg := fun h' => h (indepSubAlg_symm S h')
    simp [h, hSym]

theorem op_unit_left (r : LilacErisRes Ω) : op S (unit Ω) r = some r := by
  rw [op_eq_some_iff]
  refine ⟨indepSubAlg_bot_left S r.subAlg, ?_⟩
  cases r
  simp [unit]

theorem op_unit_right (r : LilacErisRes Ω) : op S r (unit Ω) = some r := by
  rw [op_comm, op_unit_left]

/-- **Full Kripke Resource Monoid Associativity (`op_assoc`):**
`(r₁ • r₂) • r₃ = r₁ • (r₂ • r₃)` on `LilacErisRes Ω`. -/
theorem op_assoc (r₁ r₂ r₃ : LilacErisRes Ω) :
    (op S r₁ r₂).bind (fun r₁₂ => op S r₁₂ r₃) =
      (op S r₂ r₃).bind (fun r₂₃ => op S r₁ r₂₃) := by
  classical
  by_cases hL : IndepSubAlg S r₁.subAlg r₂.subAlg ∧ IndepSubAlg S (r₁.subAlg ⊔ r₂.subAlg) r₃.subAlg
  · have hR := (indepSubAlg_assoc_iff S r₁.subAlg r₂.subAlg r₃.subAlg).mp hL
    simp [op, hL.1, hL.2, hR.1, hR.2, FinSubAlg.sup_assoc, add_assoc]
  · have hNotR : ¬ (IndepSubAlg S r₂.subAlg r₃.subAlg ∧
        IndepSubAlg S r₁.subAlg (r₂.subAlg ⊔ r₃.subAlg)) :=
      fun hR => hL ((indepSubAlg_assoc_iff S r₁.subAlg r₂.subAlg r₃.subAlg).mpr hR)
    by_cases h12 : IndepSubAlg S r₁.subAlg r₂.subAlg
    · have hNot12_3 : ¬ IndepSubAlg S (r₁.subAlg ⊔ r₂.subAlg) r₃.subAlg := fun h => hL ⟨h12, h⟩
      by_cases h23 : IndepSubAlg S r₂.subAlg r₃.subAlg
      · have hNot1_23 : ¬ IndepSubAlg S r₁.subAlg (r₂.subAlg ⊔ r₃.subAlg) := fun h => hNotR ⟨h23, h⟩
        simp [op, h12, hNot12_3, h23, hNot1_23]
      · simp [op, h12, hNot12_3, h23]
    · by_cases h23 : IndepSubAlg S r₂.subAlg r₃.subAlg
      · have hNot1_23 : ¬ IndepSubAlg S r₁.subAlg (r₂.subAlg ⊔ r₃.subAlg) := fun h => hNotR ⟨h23, h⟩
        simp [op, h12, h23, hNot1_23]
      · simp [op, h12, h23]

/-- **Kripke Monotonicity (`op_mono`):**
If `r₁' ≤ r₁`, `r₂' ≤ r₂`, and `r₁ • r₂ = some r₁₂`, then `r₁' • r₂' = some r₁₂'` with `r₁₂' ≤ r₁₂`. -/
theorem op_mono {r₁ r₁' r₂ r₂' r₁₂ : LilacErisRes Ω}
    (h₁ : r₁' ≤ r₁) (h₂ : r₂' ≤ r₂) (hOp : op S r₁ r₂ = some r₁₂) :
    ∃ r₁₂', op S r₁' r₂' = some r₁₂' ∧ r₁₂' ≤ r₁₂ := by
  obtain ⟨hInd, rfl⟩ := (op_eq_some_iff S).mp hOp
  have hInd' := indepSubAlg_mono S h₁.1 h₂.1 hInd
  refine ⟨⟨r₁'.subAlg ⊔ r₂'.subAlg, r₁'.credit + r₂'.credit⟩,
    (op_eq_some_iff S).mpr ⟨hInd', rfl⟩, ?_⟩
  exact ⟨FinSubAlg.sup_le (h₁.1.trans (FinSubAlg.le_sup_left _ _))
    (h₂.1.trans (FinSubAlg.le_sup_right _ _)), add_le_add h₁.2 h₂.2⟩

end PcmLaws

end LilacErisRes

/-! ## 3. Bunched Assertion Model (`ProbProp S`), Lilac Lemma 2.5, & Eris Error Credits -/

/-- Upward-closed Bunched Implications (BI) assertion over `LilacErisRes Ω` on `(Ω, S)`. -/
structure ProbProp {Ω : Type} [Fintype Ω] [DecidableEq Ω] (S : FinProbSpace Ω) where
  holds : LilacErisRes Ω → Prop
  mono  : ∀ {r₁ r₂ : LilacErisRes Ω}, r₁ ≤ r₂ → holds r₁ → holds r₂

namespace ProbProp

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {S : FinProbSpace Ω}

/-- Semantic BI entailment `P ⊢ Q`. -/
def Entails (P Q : ProbProp S) : Prop :=
  ∀ r : LilacErisRes Ω, P.holds r → Q.holds r

/-- Semantic BI logical equivalence `P ⊣⊢ Q`. -/
def Equiv (P Q : ProbProp S) : Prop :=
  ∀ r : LilacErisRes Ω, P.holds r ↔ Q.holds r

theorem equiv_iff_entails_and_entails (P Q : ProbProp S) :
    Equiv P Q ↔ Entails P Q ∧ Entails Q P :=
  ⟨fun h => ⟨fun r hr => (h r).mp hr, fun r hr => (h r).mpr hr⟩,
   fun ⟨h1, h2⟩ r => ⟨h1 r, h2 r⟩⟩

/-- Spatial/affine unit assertion `emp` (holds on all resources since `unit Ω ≤ r`). -/
def emp (S : FinProbSpace Ω) : ProbProp S where
  holds _ := True
  mono _ _ := trivial

/-- Pure proposition `⌜φ⌝` lifted into `ProbProp S`. -/
def pure (S : FinProbSpace Ω) (φ : Prop) : ProbProp S where
  holds _ := φ
  mono _ h := h

/-- Separating conjunction `P ∗ Q` (independent sub-`σ`-algebra combination + error-credit sum). -/
def sep (P Q : ProbProp S) : ProbProp S where
  holds r := ∃ r₁ r₂ r₁₂,
    LilacErisRes.op S r₁ r₂ = some r₁₂ ∧ r₁₂ ≤ r ∧ P.holds r₁ ∧ Q.holds r₂
  mono hLe := by
    rintro ⟨r₁, r₂, r₁₂, hOp, h12, hP, hQ⟩
    exact ⟨r₁, r₂, r₁₂, hOp, h12.trans hLe, hP, hQ⟩

/-- Magic wand `P -∗ Q` (right adjoint to `sep`). -/
def wand (P Q : ProbProp S) : ProbProp S where
  holds r := ∀ r' r₁ r₁₂,
    r ≤ r' → LilacErisRes.op S r' r₁ = some r₁₂ → P.holds r₁ → Q.holds r₁₂
  mono hLe hW r' r₁ r₁₂ hLe' hOp hP := hW r' r₁ r₁₂ (hLe.trans hLe') hOp hP

theorem sep_comm (P Q : ProbProp S) : Equiv (sep P Q) (sep Q P) := by
  intro r
  constructor <;> rintro ⟨r₁, r₂, r₁₂, hOp, hLe, h1, h2⟩
  all_goals exact ⟨r₂, r₁, r₁₂, (LilacErisRes.op_comm S r₂ r₁).trans hOp, hLe, h2, h1⟩

theorem sep_assoc (P Q R : ProbProp S) : Equiv (sep (sep P Q) R) (sep P (sep Q R)) := by
  intro r
  constructor
  · rintro ⟨r₁₂', r₃, r₁₂₃, hOp12_3, hLe, ⟨r₁, r₂, r₁₂, hOp12, hLe12, hP, hQ⟩, hR⟩
    obtain ⟨r₁₂₃', hOp12_3', hLe123⟩ := LilacErisRes.op_mono S hLe12 le_rfl hOp12_3
    have hBindL : ((LilacErisRes.op S r₁ r₂).bind fun x => LilacErisRes.op S x r₃) = some r₁₂₃' := by
      rw [hOp12]; exact hOp12_3'
    rw [LilacErisRes.op_assoc S r₁ r₂ r₃] at hBindL
    rcases hOp23 : LilacErisRes.op S r₂ r₃ with _ | r₂₃
    · simp [hOp23] at hBindL
    · simp only [hOp23, Option.bind_some] at hBindL
      exact ⟨r₁, r₂₃, r₁₂₃', hBindL, hLe123.trans hLe, hP, r₂, r₃, r₂₃, hOp23, le_rfl, hQ, hR⟩
  · rintro ⟨r₁, r₂₃', r₁₂₃, hOp1_23, hLe, hP, ⟨r₂, r₃, r₂₃, hOp23, hLe23, hQ, hR⟩⟩
    obtain ⟨r₁₂₃', hOp1_23', hLe123⟩ := LilacErisRes.op_mono S le_rfl hLe23 hOp1_23
    have hBindR : ((LilacErisRes.op S r₂ r₃).bind fun x => LilacErisRes.op S r₁ x) = some r₁₂₃' := by
      rw [hOp23]; exact hOp1_23'
    rw [← LilacErisRes.op_assoc S r₁ r₂ r₃] at hBindR
    rcases hOp12 : LilacErisRes.op S r₁ r₂ with _ | r₁₂
    · simp [hOp12] at hBindR
    · simp only [hOp12, Option.bind_some] at hBindR
      exact ⟨r₁₂, r₃, r₁₂₃', hBindR, hLe123.trans hLe, ⟨r₁, r₂, r₁₂, hOp12, le_rfl, hP, hQ⟩, hR⟩

theorem sep_emp (P : ProbProp S) : Equiv (sep P (emp S)) P := by
  intro r
  constructor
  · rintro ⟨r₁, r₂, r₁₂, hOp, hLe, hP, -⟩
    obtain ⟨_, rfl⟩ := (LilacErisRes.op_eq_some_iff S).mp hOp
    refine P.mono ?_ hP
    exact ⟨(FinSubAlg.le_sup_left _ _).trans hLe.1, (le_self_add).trans hLe.2⟩
  · intro hP
    exact ⟨r, LilacErisRes.unit Ω, r, LilacErisRes.op_unit_right S r, le_rfl, hP, trivial⟩

theorem sep_mono {P P' Q Q' : ProbProp S} (hP : Entails P P') (hQ : Entails Q Q') :
    Entails (sep P Q) (sep P' Q') := by
  rintro r ⟨r₁, r₂, r₁₂, hOp, hLe, hr₁, hr₂⟩
  exact ⟨r₁, r₂, r₁₂, hOp, hLe, hP r₁ hr₁, hQ r₂ hr₂⟩

/-- **BI Separating-Conjunction / Magic-Wand Adjunction (`sep_wand_adj`):**
`(P ∗ Q ⊢ R) ↔ (P ⊢ Q -∗ R)`. -/
theorem sep_wand_adj (P Q R : ProbProp S) :
    Entails (sep P Q) R ↔ Entails P (wand Q R) := by
  constructor
  · intro h r hrP r' r₁ r₁₂ hLe hOp hrQ
    exact h r₁₂ ⟨r', r₁, r₁₂, hOp, le_rfl, P.mono hLe hrP, hrQ⟩
  · rintro h r ⟨r₁, r₂, r₁₂, hOp, hLe, hrP, hrQ⟩
    exact R.mono hLe (h r₁ hrP r₁ r₂ r₁₂ le_rfl hOp hrQ)

/-! ### 3.1 Eris Rational Error Credits `↯(ε)` (`errCredit`) -/

/-- **Eris Rational Error Credit Assertion `↯(ε)` (`errCredit S ε`):**
Asserts ownership of at least `ε : ℚ≥0` rational error credits. -/
def errCredit (S : FinProbSpace Ω) (ε : ℚ≥0) : ProbProp S where
  holds r := ε ≤ r.credit
  mono hLe hε := hε.trans hLe.2

/-- **Eris `Err-Split` Theorem (`errCredit_split_iff`):**
`↯(ε₁ + ε₂) ⊣⊢ ↯(ε₁) ∗ ↯(ε₂)`. -/
theorem errCredit_split_iff (S : FinProbSpace Ω) (ε₁ ε₂ : ℚ≥0) :
    Equiv (errCredit S (ε₁ + ε₂)) (sep (errCredit S ε₁) (errCredit S ε₂)) := by
  intro r
  constructor
  · intro hSum
    let r₁ : LilacErisRes Ω := ⟨⊥, ε₁⟩
    let r₂ : LilacErisRes Ω := ⟨⊥, ε₂⟩
    let r₁₂ : LilacErisRes Ω := ⟨⊥, ε₁ + ε₂⟩
    have hOp : LilacErisRes.op S r₁ r₂ = some r₁₂ := by
      rw [LilacErisRes.op_eq_some_iff]
      exact ⟨indepSubAlg_bot_left S ⊥, by simp [r₁, r₂, r₁₂]⟩
    exact ⟨r₁, r₂, r₁₂, hOp, ⟨bot_le, hSum⟩, le_rfl, le_rfl⟩
  · rintro ⟨r₁, r₂, r₁₂, hOp, hLe, h1, h2⟩
    obtain ⟨_, rfl⟩ := (LilacErisRes.op_eq_some_iff S).mp hOp
    exact (add_le_add h1 h2).trans hLe.2

/-- **Eris `Err-1` Exhaustion Soundness (`errCredit_one_false`):**
No valid resource (`r.Valid`, i.e. `r.credit < 1`) can satisfy `↯(1)`. -/
theorem errCredit_one_false (S : FinProbSpace Ω) {r : LilacErisRes Ω}
    (hValid : r.Valid) (hOne : (errCredit S 1).holds r) : False :=
  not_le_of_gt hValid hOne

end ProbProp

/-! ## 4. Random-Variable Ownership (`ownRv`), `hasDist`, Lilac Lemma 2.5, & Coordinate Footprints -/

/-- Sub-`σ`-algebra `σ(X)` generated by a random variable `X : Ω → A`. -/
def rvSubAlg {Ω A : Type} [DecidableEq A] (X : Ω → A) : FinSubAlg Ω where
  rel ω₁ ω₂ := decide (X ω₁ = X ω₂)
  refl _ := decide_eq_true rfl
  symm _ _ := by simp [eq_comm]
  trans _ _ _ h1 h2 := decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2))

theorem rvSubAlg_atomOf {Ω A : Type} [Fintype Ω] [DecidableEq A] (X : Ω → A) (ω : Ω) :
    (rvSubAlg X).atomOf ω = Finset.univ.filter (fun ω' => X ω' = X ω) := by
  ext ω'
  simp [FinSubAlg.atomOf, rvSubAlg, eq_comm]

theorem rvSubAlg_measurable_fiber {Ω A : Type} [Fintype Ω] [DecidableEq A]
    (X : Ω → A) (a : A) :
    (rvSubAlg X).MeasurableEvent (Finset.univ.filter fun ω => X ω = a) := by
  intro ω₁ ω₂ hRel
  have hEq : X ω₁ = X ω₂ := of_decide_eq_true hRel
  simp [hEq]

/-- Probabilistic ownership `own X` (`ownRv S X`): `X` is measurable in the owned sub-`σ`-algebra. -/
def ownRv {Ω A : Type} [Fintype Ω] [DecidableEq Ω] [DecidableEq A]
    (S : FinProbSpace Ω) (X : Ω → A) : ProbProp S where
  holds r := rvSubAlg X ≤ r.subAlg
  mono hLe hOwn := hOwn.trans hLe.1

/-- Distribution assertion `X ~ d` (`hasDist S X d`): `own X` plus exact marginal `P_X = d`. -/
def hasDist {Ω A : Type} [Fintype Ω] [DecidableEq Ω] [DecidableEq A]
    (S : FinProbSpace Ω) (X : Ω → A) (d : A → ℚ≥0) : ProbProp S where
  holds r := rvSubAlg X ≤ r.subAlg ∧ ∀ a : A, S.marginal X a = d a
  mono hLe hD := ⟨hD.1.trans hLe.1, hD.2⟩

/-- Deterministic postprocessing needs no additional random-variable ownership. -/
theorem hasDist_entails_ownRv_comp {Ω A B : Type} [Fintype Ω] [DecidableEq Ω]
    [DecidableEq A] [DecidableEq B] (S : FinProbSpace Ω) (X : Ω → A)
    (d : A → ℚ≥0) (g : A → B) :
    ProbProp.Entails (hasDist S X d) (ownRv S (g ∘ X)) := by
  intro r h ω₁ ω₂ hr
  have e : X ω₁ = X ω₂ := of_decide_eq_true (h.1 ω₁ ω₂ hr)
  exact decide_eq_true (congrArg g e)

theorem hasDist_entails_ownRv {Ω A : Type} [Fintype Ω] [DecidableEq Ω] [DecidableEq A]
    (S : FinProbSpace Ω) (X : Ω → A) (d : A → ℚ≥0) :
    ProbProp.Entails (hasDist S X d) (ownRv S X) :=
  hasDist_entails_ownRv_comp S X d id

/-- **Lilac Lemma 2.5 — Separating Conjunction Captures Exact Marginal Factorization
(`sep_hasDist_iff_joint_factors`) with ZERO Sample-Space Type Change `Ω`:**
`((X ~ dX) ∗ (Y ~ dY))` holds on `(⊤, 0)` if and only if `X` has marginal `dX`, `Y` has marginal
`dY`, and their joint distribution factors independently as `P_{X,Y}(x, y) = dX(x) * dY(y)`! -/
theorem sep_hasDist_iff_joint_factors
    {Ω A B : Type} [Fintype Ω] [DecidableEq Ω] [DecidableEq A] [DecidableEq B]
    (S : FinProbSpace Ω) (X : Ω → A) (Y : Ω → B) (dX : A → ℚ≥0) (dY : B → ℚ≥0) :
    (ProbProp.sep (hasDist S X dX) (hasDist S Y dY)).holds ⟨FinSubAlg.top Ω, 0⟩ ↔
      (∀ x : A, S.marginal X x = dX x) ∧
      (∀ y : B, S.marginal Y y = dY y) ∧
      (∀ (x : A) (y : B),
        S.marginal (fun ω => (X ω, Y ω)) (x, y) = dX x * dY y) := by
  have hJointEqInter : ∀ (x : A) (y : B),
      (Finset.univ.filter fun ω : Ω => (X ω, Y ω) = (x, y)) =
        (Finset.univ.filter fun ω : Ω => X ω = x) ∩
        (Finset.univ.filter fun ω : Ω => Y ω = y) := by
    intro x y; ext ω; simp
  constructor
  · rintro ⟨r₁, r₂, r₁₂, hOp, _, ⟨hXSub, hXMarg⟩, ⟨hYSub, hYMarg⟩⟩
    obtain ⟨hInd, _⟩ := (LilacErisRes.op_eq_some_iff S).mp hOp
    refine ⟨hXMarg, hYMarg, fun x y => ?_⟩
    unfold FinProbSpace.marginal
    rw [hJointEqInter x y]
    have h1 := (rvSubAlg X).measurableEvent_mono hXSub (rvSubAlg_measurable_fiber X x)
    have h2 := (rvSubAlg Y).measurableEvent_mono hYSub (rvSubAlg_measurable_fiber Y y)
    rw [hInd _ _ h1 h2]
    change S.marginal X x * S.marginal Y y = dX x * dY y
    rw [hXMarg x, hYMarg y]
  · rintro ⟨hXMarg, hYMarg, hJoint⟩
    let r₁ : LilacErisRes Ω := ⟨rvSubAlg X, 0⟩
    let r₂ : LilacErisRes Ω := ⟨rvSubAlg Y, 0⟩
    have hInd : IndepSubAlg S (rvSubAlg X) (rvSubAlg Y) := by
      rw [indepSubAlg_iff_atoms]
      intro ω₁ ω₂
      rw [rvSubAlg_atomOf X ω₁, rvSubAlg_atomOf Y ω₂, ← hJointEqInter (X ω₁) (Y ω₂)]
      change S.marginal (fun ω => (X ω, Y ω)) (X ω₁, Y ω₂) =
        S.marginal X (X ω₁) * S.marginal Y (Y ω₂)
      rw [hJoint (X ω₁) (Y ω₂), hXMarg (X ω₁), hYMarg (Y ω₂)]
    refine ⟨r₁, r₂, ⟨rvSubAlg X ⊔ rvSubAlg Y, 0⟩,
      (LilacErisRes.op_eq_some_iff S).mpr ⟨hInd, by simp [r₁, r₂]⟩,
      ⟨FinSubAlg.le_top _, le_rfl⟩, ⟨le_rfl, hXMarg⟩, ⟨le_rfl, hYMarg⟩⟩

/-! ### 4.1 Disjoint Coordinate Footprints on Product Cylinder Spaces (Zero `packPair`/`unpackPair`) -/

/-- Product probability space `Ω = ∀ i : I, α i` of independent per-coordinate distributions. -/
def productProbSpace {I : Type} [Fintype I] [DecidableEq I]
    {α : I → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (S_i : ∀ i : I, FinProbSpace (α i)) : FinProbSpace (∀ i : I, α i) where
  P ω := ∏ i : I, (S_i i).P (ω i)
  sum_eq_one := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => (S_i i).sum_eq_one

/-- Coordinate-footprint sub-`σ`-algebra generated by restricting `ω : ∀ i : I, α i` to `J : Finset I`. -/
def coordSubAlg {I : Type} [DecidableEq I]
    {α : I → Type} [∀ i, DecidableEq (α i)]
    (J : Finset I) : FinSubAlg (∀ i : I, α i) :=
  rvSubAlg (fun (ω : ∀ i : I, α i) (j : {i : I // i ∈ J}) => ω j.1)

/-- **Disjoint Coordinate-Footprint Independence (`coordSubAlg_disjoint_indep`):**
On `productProbSpace S_i`, any two disjoint coordinate footprints `Disjoint J₁ J₂` generate
independent sub-`σ`-algebras with **zero** `Fin (a * b)` index packing! -/
theorem coordSubAlg_disjoint_indep
    {I : Type} [Fintype I] [DecidableEq I]
    {α : I → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (S_i : ∀ i : I, FinProbSpace (α i))
    {J₁ J₂ : Finset I} (hDisj : Disjoint J₁ J₂) :
    IndepSubAlg (productProbSpace S_i) (coordSubAlg (α := α) J₁) (coordSubAlg (α := α) J₂) := by
  let S := productProbSpace S_i
  have cylProb : ∀ (K : Finset I) (ω₀ : ∀ i : I, α i),
      S.eventProb (Finset.univ.filter fun ω : ∀ i : I, α i => ∀ i ∈ K, ω i = ω₀ i) =
        ∏ i ∈ K, (S_i i).P (ω₀ i) := by
    intro K ω₀
    unfold FinProbSpace.eventProb
    dsimp only [S, productProbSpace]
    -- Factor `∏ i : I` across `K` and `Kᶜ`: fixing `ω|_K = ω₀|_K` sums freely over `Kᶜ`.
    have hSplitProd : ∀ ω : ∀ i : I, α i,
        (∏ i : I, (S_i i).P (ω i)) =
          (∏ i ∈ K, (S_i i).P (ω i)) * (∏ i ∈ Kᶜ, (S_i i).P (ω i)) :=
      fun ω => (Finset.prod_mul_prod_compl K (fun i => (S_i i).P (ω i))).symm
    let Rest := ∀ j : {i : I // i ∈ Kᶜ}, α j.1
    let stitch : Rest → (∀ i : I, α i) := fun r i =>
      if hi : i ∈ Kᶜ then r ⟨i, hi⟩ else ω₀ i
    have hBij :
        ∑ ω ∈ (Finset.univ.filter fun ω : ∀ i : I, α i => ∀ i ∈ K, ω i = ω₀ i),
            (∏ i : I, (S_i i).P (ω i)) =
          ∑ r : Rest, ((∏ i ∈ K, (S_i i).P (ω₀ i)) *
            (∏ j : {i : I // i ∈ Kᶜ}, (S_i j.1).P (r j))) := by
      refine Finset.sum_bij (fun ω _ (j : {i : I // i ∈ Kᶜ}) => ω j.1) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro ω₁ h₁ ω₂ h₂ hEqRest
        funext i
        by_cases hi : i ∈ K
        · have h1 := (Finset.mem_filter.mp h₁).2 i hi
          have h2 := (Finset.mem_filter.mp h₂).2 i hi
          exact h1.trans h2.symm
        · have hiC : i ∈ Kᶜ := Finset.mem_compl.mpr hi
          exact congrFun hEqRest ⟨i, hiC⟩
      · intro r _
        refine ⟨stitch r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩, ?_⟩
        · have hiNotC : i ∉ Kᶜ := by simp [hi]
          simp only [stitch, hiNotC, ↓reduceDIte]
        · funext j
          simp only [stitch, j.2, ↓reduceDIte]
      · intro ω hω
        have hOnK : ∀ i ∈ K, (S_i i).P (ω i) = (S_i i).P (ω₀ i) :=
          fun i hi => congrArg (S_i i).P ((Finset.mem_filter.mp hω).2 i hi)
        rw [hSplitProd ω, Finset.prod_congr rfl hOnK]
        congr 1
        rw [← Finset.prod_coe_sort Kᶜ (fun i => (S_i i).P (ω i))]
    rw [hBij, ← Finset.mul_sum, ← Fintype.prod_sum]
    have hRestOne : (∏ j : {i : I // i ∈ Kᶜ}, ∑ a : α j.1, (S_i j.1).P a) = 1 :=
      Finset.prod_eq_one fun j _ => (S_i j.1).sum_eq_one
    rw [hRestOne, mul_one]
  rw [indepSubAlg_iff_atoms]
  intro ω₁ ω₂
  let ωJoint : ∀ i : I, α i := fun i => if i ∈ J₁ then ω₁ i else ω₂ i
  have hAtomEq : ∀ (K : Finset I) (ω₀ : ∀ i : I, α i),
      (coordSubAlg (α := α) K).atomOf ω₀ =
        Finset.univ.filter (fun ω => ∀ i ∈ K, ω i = ω₀ i) := by
    intro K ω₀
    ext ω
    simp only [coordSubAlg, rvSubAlg_atomOf, Finset.mem_filter, Finset.mem_univ, true_and,
      funext_iff, Subtype.forall]
  rw [hAtomEq J₁ ω₁, hAtomEq J₂ ω₂]
  have hInter :
      (Finset.univ.filter fun ω : ∀ i : I, α i => ∀ i ∈ J₁, ω i = ω₁ i) ∩
        (Finset.univ.filter fun ω : ∀ i : I, α i => ∀ i ∈ J₂, ω i = ω₂ i) =
      Finset.univ.filter (fun ω : ∀ i : I, α i => ∀ i ∈ J₁ ∪ J₂, ω i = ωJoint i) := by
    ext ω
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩ i (hi1 | hi2)
      · simp [ωJoint, hi1, h1 i hi1]
      · have hiNot1 : i ∉ J₁ := Finset.disjoint_right.mp hDisj hi2
        simp [ωJoint, hiNot1, h2 i hi2]
    · intro h
      refine ⟨fun i hi1 => ?_, fun i hi2 => ?_⟩
      · have := h i (Or.inl hi1); simpa [ωJoint, hi1] using this
      · have hiNot1 : i ∉ J₁ := Finset.disjoint_right.mp hDisj hi2
        have := h i (Or.inr hi2); simpa [ωJoint, hiNot1] using this
  rw [hInter, cylProb (J₁ ∪ J₂) ωJoint, cylProb J₁ ω₁, cylProb J₂ ω₂,
      Finset.prod_union hDisj]
  congr 1
  · refine Finset.prod_congr rfl fun i hi1 => ?_
    simp [ωJoint, hi1]
  · refine Finset.prod_congr rfl fun i hi2 => ?_
    have hiNot1 : i ∉ J₁ := Finset.disjoint_right.mp hDisj hi2
    simp [ωJoint, hiNot1]

/-! ## 5. Bunched One-Time-Pad Frame Theorem (`lilac_otp_frame`), Approximate Wander Framing,
          `BiCTree` / `UcModule` Bank Framing, & 10-Line `OpeningShipped` HVZK -/

/-- Exact uniform distribution `1 / |G|` over any finite type `G`. -/
def unifDist (G : Type) [Fintype G] : G → ℚ≥0 :=
  fun _ => (Fintype.card G : ℚ≥0)⁻¹

/-- **Bunched One-Time-Pad Frame Law (`lilac_otp_frame`):**
Over any nonempty finite additive group `G`, if `K ~ unifDist G` is `*`-separated from an assertion
`R` that owns `M` (`R ⊢ ownRv S M`), then `K + M ~ unifDist G` remains `*`-separated from the
**entire** assertion `R` (including `own M` and any outer frame!) with **zero** change to `Ω`! -/
theorem lilac_otp_frame
    {Ω G : Type} [Fintype Ω] [DecidableEq Ω]
    [AddGroup G] [Fintype G] [Nonempty G] [DecidableEq G]
    (S : FinProbSpace Ω) (K M : Ω → G) (R : ProbProp S)
    (hOwnM : ProbProp.Entails R (ownRv S M)) :
    ProbProp.Entails
      (ProbProp.sep (hasDist S K (unifDist G)) R)
      (ProbProp.sep (hasDist S (fun ω => K ω + M ω) (unifDist G)) R) := by
  rintro r ⟨r₁, r₂, r₁₂, hOp, hLe, ⟨hKSub, hKMarg⟩, hR⟩
  obtain ⟨hInd12, rfl⟩ := (LilacErisRes.op_eq_some_iff S).mp hOp
  have hMSub : rvSubAlg M ≤ r₂.subAlg := hOwnM r₂ hR
  let C : Ω → G := fun ω => K ω + M ω
  have hCSub : rvSubAlg C ≤ r₁.subAlg ⊔ r₂.subAlg := by
    intro ω₁ ω₂ hRel
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hRel
    have hK12 : K ω₁ = K ω₂ := of_decide_eq_true (hKSub ω₁ ω₂ h1)
    have hM12 : M ω₁ = M ω₂ := of_decide_eq_true (hMSub ω₁ ω₂ h2)
    exact decide_eq_true (by dsimp only [C]; rw [hK12, hM12])
  -- Key calculation: for ANY `r₂`-measurable event `E₂` and ANY `c : G`,
  -- `P({K + M = c} ∩ E₂) = (1 / |G|) * P(E₂)`.
  have hKeyFactor : ∀ (c : G) (E₂ : Finset Ω), r₂.subAlg.MeasurableEvent E₂ →
      S.eventProb ((Finset.univ.filter fun ω => C ω = c) ∩ E₂) =
        unifDist G c * S.eventProb E₂ := by
    intro c E₂ hE₂
    let slice : G → Finset Ω := fun m => E₂.filter fun ω => M ω = m
    have hE₂Partition : E₂ = (Finset.univ : Finset G).biUnion slice := by
      ext ω
      simp [slice]
    have hSliceDisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset G) : Set G) slice := by
      intro m₁ _ m₂ _ hNe
      rw [Function.onFun, Finset.disjoint_left]
      intro ω h1 h2
      exact hNe ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hInterSliceDisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset G) : Set G)
        (fun m => (Finset.univ.filter fun ω => C ω = c) ∩ slice m) := by
      intro m₁ hm₁ m₂ hm₂ hNe
      rw [Function.onFun, Finset.disjoint_left]
      intro ω h1 h2
      exact Finset.disjoint_left.mp (hSliceDisj hm₁ hm₂ hNe)
        (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
    have hInterUnion :
        (Finset.univ.filter fun ω => C ω = c) ∩ E₂ =
          (Finset.univ : Finset G).biUnion
            (fun m => (Finset.univ.filter fun ω => C ω = c) ∩ slice m) := by
      conv_lhs => rw [hE₂Partition]
      ext ω
      simp [Finset.mem_inter, Finset.mem_biUnion]
    have hEachSlice : ∀ m : G,
        S.eventProb ((Finset.univ.filter fun ω => C ω = c) ∩ slice m) =
          (Fintype.card G : ℚ≥0)⁻¹ * S.eventProb (slice m) := by
      intro m
      have hRewrite :
          (Finset.univ.filter fun ω => C ω = c) ∩ slice m =
            (Finset.univ.filter fun ω => K ω = c - m) ∩ slice m := by
        ext ω
        simp only [slice, C, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hkm, hE, hm⟩
          refine ⟨?_, hE, hm⟩
          rw [hm] at hkm
          exact eq_sub_of_add_eq hkm
        · rintro ⟨hk, hE, hm⟩
          refine ⟨?_, hE, hm⟩
          rw [hk, hm, sub_add_cancel]
      have hKMeas : r₁.subAlg.MeasurableEvent (Finset.univ.filter fun ω => K ω = c - m) :=
        (rvSubAlg K).measurableEvent_mono hKSub (rvSubAlg_measurable_fiber K (c - m))
      have hSliceMeas : r₂.subAlg.MeasurableEvent (slice m) := by
        have hEq : slice m = E₂ ∩ (Finset.univ.filter fun ω => M ω = m) := by
          ext ω; simp [slice]
        rw [hEq]
        exact FinSubAlg.measurableEvent_inter hE₂
          ((rvSubAlg M).measurableEvent_mono hMSub (rvSubAlg_measurable_fiber M m))
      rw [hRewrite, hInd12 _ _ hKMeas hSliceMeas]
      have hKM : S.eventProb (Finset.univ.filter fun ω => K ω = c - m) =
          (Fintype.card G : ℚ≥0)⁻¹ := hKMarg (c - m)
      rw [hKM]
    calc
      S.eventProb ((Finset.univ.filter fun ω => C ω = c) ∩ E₂)
          = ∑ m : G, S.eventProb ((Finset.univ.filter fun ω => C ω = c) ∩ slice m) := by
              rw [hInterUnion]
              unfold FinProbSpace.eventProb
              rw [Finset.sum_biUnion hInterSliceDisj]
      _ = ∑ m : G, (Fintype.card G : ℚ≥0)⁻¹ * S.eventProb (slice m) :=
            Finset.sum_congr rfl fun m _ => hEachSlice m
      _ = (Fintype.card G : ℚ≥0)⁻¹ * ∑ m : G, S.eventProb (slice m) :=
            (Finset.mul_sum _ _ _).symm
      _ = unifDist G c * S.eventProb E₂ := by
            congr 1
            conv_rhs => rw [hE₂Partition]
            unfold FinProbSpace.eventProb
            rw [Finset.sum_biUnion hSliceDisj]
  have hCMarg : ∀ c : G, S.marginal C c = unifDist G c := by
    intro c
    have h := hKeyFactor c Finset.univ (r₂.subAlg.measurableEvent_univ)
    rw [Finset.inter_univ, S.eventProb_univ, mul_one] at h
    exact h
  have hIndC : IndepSubAlg S (rvSubAlg C) r₂.subAlg := by
    rw [indepSubAlg_iff_atoms]
    intro ω₁ ω₂
    rw [rvSubAlg_atomOf C ω₁,
        hKeyFactor (C ω₁) (r₂.subAlg.atomOf ω₂) (r₂.subAlg.measurableEvent_atomOf ω₂),
        ← hCMarg (C ω₁)]
    rfl
  let r₁' : LilacErisRes Ω := ⟨rvSubAlg C, r₁.credit⟩
  let r₁₂' : LilacErisRes Ω := ⟨rvSubAlg C ⊔ r₂.subAlg, r₁.credit + r₂.credit⟩
  refine ⟨r₁', r₂, r₁₂', (LilacErisRes.op_eq_some_iff S).mpr ⟨hIndC, rfl⟩, ?_,
    ⟨le_rfl, hCMarg⟩, hR⟩
  exact ⟨(FinSubAlg.sup_le hCSub (FinSubAlg.le_sup_right _ _)).trans hLe.1, hLe.2⟩

/-! ### 5.1 Approximate Probabilistic Hoare / Wander Framing & `Err-Rand-Spend` -/

/-- **Approximate Probabilistic Hoare / Wander Triple with Eris Error Credits
(`ApproxWanderTriple`):**
Executing randomized computation `prog : Ω → α` under precondition `Pre` transforms any compatible
resource+frame `r_pre • r_fr` into `r_post • r_fr` while excluding an error event `Bad : Finset Ω`
paid for directly out of `r_pre`'s Eris error-credit budget (`S.eventProb Bad + r_post.credit ≤ r_pre.credit`)
with **zero** modification to `r_fr` and **zero** sample-space type change `Ω`! -/
def ApproxWanderTriple {Ω α : Type} [Fintype Ω] [DecidableEq Ω]
    (S : FinProbSpace Ω) (Pre : ProbProp S) (prog : Ω → α)
    (Post : (Ω → α) → Finset Ω → ProbProp S) : Prop :=
  ∀ r_pre r_fr r_tot,
    LilacErisRes.op S r_pre r_fr = some r_tot →
    Pre.holds r_pre →
    ∃ (Bad : Finset Ω) (r_post r_tot' : LilacErisRes Ω),
      S.eventProb Bad + r_post.credit ≤ r_pre.credit ∧
      LilacErisRes.op S r_post r_fr = some r_tot' ∧
      r_tot'.subAlg ≤ r_tot.subAlg ∧
      (Post prog Bad).holds r_post

/-- **Probabilistic Wander Frame Rule (`approxWander_frame`):**
Derived directly from `LilacErisRes.op_assoc` with **zero** coin re-indexing! -/
theorem approxWander_frame {Ω α : Type} [Fintype Ω] [DecidableEq Ω]
    (S : FinProbSpace Ω) {Pre : ProbProp S} {prog : Ω → α}
    {Post : (Ω → α) → Finset Ω → ProbProp S} (Frame : ProbProp S)
    (hTriple : ApproxWanderTriple S Pre prog Post) :
    ApproxWanderTriple S (ProbProp.sep Pre Frame) prog
      (fun out Bad => ProbProp.sep (Post out Bad) Frame) := by
  rintro r_pf r_outer r_tot hOpOuter ⟨r_p, r_f, r_pf', hOpPF, hLePF, hPre, hFrame⟩
  obtain ⟨r_tot0, hOpOuter0, hLeTot0⟩ := LilacErisRes.op_mono S hLePF le_rfl hOpOuter
  have hAssoc : ((LilacErisRes.op S r_p r_f).bind fun x => LilacErisRes.op S x r_outer) =
      some r_tot0 := by
    rw [hOpPF]; exact hOpOuter0
  rw [LilacErisRes.op_assoc S r_p r_f r_outer] at hAssoc
  rcases hOpFO : LilacErisRes.op S r_f r_outer with _ | r_fo
  · simp [hOpFO] at hAssoc
  simp only [hOpFO, Option.bind_some] at hAssoc
  obtain ⟨Bad, r_post, r_tot', hCredit, hOpPostFO, hSubLe, hPost⟩ :=
    hTriple r_p r_fo r_tot0 hAssoc hPre
  have hReassoc : ((LilacErisRes.op S r_f r_outer).bind fun x => LilacErisRes.op S r_post x) =
      some r_tot' := by
    rw [hOpFO]; exact hOpPostFO
  rw [← LilacErisRes.op_assoc S r_post r_f r_outer] at hReassoc
  rcases hOpPostF : LilacErisRes.op S r_post r_f with _ | r_post_f
  · simp [hOpPostF] at hReassoc
  simp only [hOpPostF, Option.bind_some] at hReassoc
  obtain ⟨_, hEqPF'⟩ := (LilacErisRes.op_eq_some_iff S).mp hOpPF
  obtain ⟨_, hEqPostF⟩ := (LilacErisRes.op_eq_some_iff S).mp hOpPostF
  refine ⟨Bad, r_post_f, r_tot', ?_, hReassoc, hSubLe.trans hLeTot0.1,
    ⟨r_post, r_f, r_post_f, hOpPostF, le_rfl, hPost, hFrame⟩⟩
  have hCr1 : r_post_f.credit = r_post.credit + r_f.credit := by rw [hEqPostF]
  have hCr2 : r_p.credit + r_f.credit ≤ r_pf.credit := by
    have : r_pf'.credit = r_p.credit + r_f.credit := by rw [hEqPF']
    exact this ▸ hLePF.2
  rw [hCr1, ← add_assoc]
  exact (add_le_add hCredit (le_refl r_f.credit)).trans hCr2

/-- **Eris `Err-Rand-Spend` Rule (`approxWander_err_rand_spend`, `arXiv:2607.12282` §2.2):**
Spending `↯(|BadSet| / |A|)` rational error credits on a uniform sample `U ~ unifDist A` excludes
`BadSet : Finset A` (`∀ ω ∉ Bad, U ω ∉ BadSet`) while preserving `own U` and all frames! -/
theorem approxWander_err_rand_spend
    {Ω A : Type} [Fintype Ω] [DecidableEq Ω] [Fintype A] [Nonempty A] [DecidableEq A]
    (S : FinProbSpace Ω) (U : Ω → A) (BadSet : Finset A) :
    ApproxWanderTriple S
      (ProbProp.sep (hasDist S U (unifDist A))
        (ProbProp.errCredit S ((BadSet.card : ℚ≥0) / (Fintype.card A : ℚ≥0))))
      U
      (fun out Bad =>
        ProbProp.sep (ownRv S out) (ProbProp.pure S (∀ ω ∉ Bad, out ω ∉ BadSet))) := by
  rintro r_pre r_fr r_tot hOp ⟨r_u, r_c, r_uc, hOpUC, hLeUC, ⟨hUSub, hUMarg⟩, hCr⟩
  obtain ⟨_, hEqTot⟩ := (LilacErisRes.op_eq_some_iff S).mp hOp
  obtain ⟨_, hEqUC⟩ := (LilacErisRes.op_eq_some_iff S).mp hOpUC
  let Bad : Finset Ω := Finset.univ.filter fun ω => U ω ∈ BadSet
  have hBadProb : S.eventProb Bad = (BadSet.card : ℚ≥0) / (Fintype.card A : ℚ≥0) := by
    have hDecomp : Bad = BadSet.biUnion (fun a => Finset.univ.filter fun ω => U ω = a) := by
      ext ω; simp [Bad]
    have hDisj : Set.PairwiseDisjoint (BadSet : Set A)
        (fun a => Finset.univ.filter fun ω : Ω => U ω = a) := by
      intro a₁ _ a₂ _ hNe
      rw [Function.onFun, Finset.disjoint_left]
      intro ω h1 h2
      exact hNe ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hDecomp]
    unfold FinProbSpace.eventProb
    rw [Finset.sum_biUnion hDisj]
    have hEach : ∀ a ∈ BadSet,
        (∑ ω ∈ Finset.univ.filter (fun ω => U ω = a), S.P ω) = (Fintype.card A : ℚ≥0)⁻¹ :=
      fun a _ => hUMarg a
    rw [Finset.sum_congr rfl hEach, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  let r_post : LilacErisRes Ω := ⟨r_pre.subAlg, r_pre.credit - S.eventProb Bad⟩
  have hIndPreFr : IndepSubAlg S r_pre.subAlg r_fr.subAlg :=
    ((LilacErisRes.op_eq_some_iff S).mp hOp).1
  let r_tot' : LilacErisRes Ω := ⟨r_pre.subAlg ⊔ r_fr.subAlg, r_post.credit + r_fr.credit⟩
  have hSpentLe : S.eventProb Bad ≤ r_pre.credit := by
    rw [hBadProb]
    have h1 : r_c.credit ≤ r_uc.credit := by rw [hEqUC]; exact le_add_self
    exact hCr.trans (h1.trans hLeUC.2)
  refine ⟨Bad, r_post, r_tot', ?_, (LilacErisRes.op_eq_some_iff S).mpr ⟨hIndPreFr, rfl⟩, ?_, ?_⟩
  · dsimp only [r_post]
    rw [add_tsub_cancel_of_le hSpentLe]
  · rw [hEqTot]
  · have hUSubPre : rvSubAlg U ≤ r_pre.subAlg := by
      have h1 : r_u.subAlg ≤ r_uc.subAlg := by rw [hEqUC]; exact FinSubAlg.le_sup_left _ _
      exact hUSub.trans (h1.trans hLeUC.1)
    refine ⟨r_post, LilacErisRes.unit Ω, r_post, LilacErisRes.op_unit_right S r_post, le_rfl,
      hUSubPre, ?_⟩
    intro ω hNotBad hIn
    exact hNotBad (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hIn⟩)

/-! ### 5.2 Framing Untouched Random Banks Across `BiCTree` & `UcModule` (Zero `packPair`) -/

-- Output equality is used only to define the semantic partition.
open scoped Classical

/-- Run a `Aurora.Link.BiCTree` on cylinder coin space `Ω = Fin numSlots → Nat` using
only coin slots `[0, cmdSlots)` (`cmdSlots ≤ numSlots`). -/
def runBiCTreeOnCylinder {Ev Ans Wit R : Type} {numSlots : ℕ}
    (envOracle : Ev → Ans) (defaultWit : Wit) (cmdSlots : ℕ) (hSlots : cmdSlots ≤ numSlots)
    (t : Aurora.Link.BiCTree Ev Ans Wit R)
    (ω : Fin numSlots → ℕ) : Option R :=
  let tape : List ℕ := (List.finRange cmdSlots).map fun j => ω ⟨j.val, lt_of_lt_of_le j.isLt hSlots⟩
  Aurora.Link.execVoprBiCTree envOracle defaultWit tape t

/-- **Framing an Untouched OTP / Random Bank Across a `BiCTree` Execution (`biCTree_frame_untouched_bank`):**
On a cylinder product space `Ω = Fin numSlots → Fin card`, any `BiCTree` execution reading coins in
`[0, cmdSlots)` is `*`-independent of every OTP / random bank slot `b ≥ cmdSlots` with **zero**
`Fin (a * b)` index re-packing! -/
theorem biCTree_frame_untouched_bank
    {Ev Ans Wit R : Type} {numSlots card : ℕ} [NeZero card]
    (S_slot : Fin numSlots → FinProbSpace (Fin card))
    (envOracle : Ev → Ans) (defaultWit : Wit)
    (cmdSlots : ℕ) (hSlots : cmdSlots ≤ numSlots)
    (t : Aurora.Link.BiCTree Ev Ans Wit R)
    (bankIdx : Fin numSlots) (hBankDisj : cmdSlots ≤ bankIdx.val)
    (dBank : Fin card → ℚ≥0)
    (hBankMarg : ∀ a : Fin card, (S_slot bankIdx).P a = dBank a) :
    let S := productProbSpace S_slot
    let outRv : (Fin numSlots → Fin card) → Option R :=
      fun ω => runBiCTreeOnCylinder envOracle defaultWit cmdSlots hSlots t (fun i => (ω i).val)
    let bankRv : (Fin numSlots → Fin card) → Fin card := fun ω => ω bankIdx
    (ProbProp.sep (ownRv S outRv) (hasDist S bankRv dBank)).holds ⟨FinSubAlg.top _, 0⟩ := by
  intro S outRv bankRv
  let J₁ : Finset (Fin numSlots) := Finset.univ.filter fun i => i.val < cmdSlots
  let J₂ : Finset (Fin numSlots) := {bankIdx}
  have hDisj : Disjoint J₁ J₂ := by
    rw [Finset.disjoint_singleton_right, Finset.mem_filter]
    rintro ⟨_, hLt⟩
    omega
  have hIndJ := coordSubAlg_disjoint_indep S_slot hDisj
  have hOutSub : rvSubAlg outRv ≤ coordSubAlg J₁ := by
    intro ω₁ ω₂ hRel
    have hEqJ₁ := of_decide_eq_true hRel
    have hEqTape :
        ((List.finRange cmdSlots).map fun j => (ω₁ ⟨j.val, lt_of_lt_of_le j.isLt hSlots⟩).val) =
        ((List.finRange cmdSlots).map fun j => (ω₂ ⟨j.val, lt_of_lt_of_le j.isLt hSlots⟩).val) := by
      refine List.map_congr_left fun j _ => ?_
      let idx : Fin numSlots := ⟨j.val, lt_of_lt_of_le j.isLt hSlots⟩
      have hMem : idx ∈ J₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ idx, j.isLt⟩
      exact congrArg Fin.val (congrFun hEqJ₁ ⟨idx, hMem⟩)
    exact decide_eq_true (by dsimp only [outRv, runBiCTreeOnCylinder]; rw [hEqTape])
  have hBankSub : rvSubAlg bankRv ≤ coordSubAlg J₂ := by
    intro ω₁ ω₂ hRel
    have hEqJ₂ := of_decide_eq_true hRel
    exact decide_eq_true (congrFun hEqJ₂ ⟨bankIdx, Finset.mem_singleton_self bankIdx⟩)
  have hInd : IndepSubAlg S (rvSubAlg outRv) (rvSubAlg bankRv) :=
    indepSubAlg_mono S hOutSub hBankSub hIndJ
  have hMargBank : ∀ a : Fin card, S.marginal bankRv a = dBank a := by
    intro a
    rw [← hBankMarg a]
    -- Re-use `coordSubAlg` single-slot marginal on `productProbSpace`.
    unfold FinProbSpace.marginal FinProbSpace.eventProb
    dsimp only [S, productProbSpace, bankRv]
    let Rest := ∀ j : {i : Fin numSlots // i ≠ bankIdx}, Fin card
    let stitch : Rest → (Fin numSlots → Fin card) := fun r i =>
      if h : i = bankIdx then a else r ⟨i, h⟩
    have hBij :
        ∑ ω ∈ (Finset.univ.filter fun ω : Fin numSlots → Fin card => ω bankIdx = a),
            (∏ i : Fin numSlots, (S_slot i).P (ω i)) =
          ∑ r : Rest, ((S_slot bankIdx).P a *
            (∏ j : {i : Fin numSlots // i ≠ bankIdx}, (S_slot j.1).P (r j))) := by
      refine Finset.sum_bij (fun ω _ (j : {i : Fin numSlots // i ≠ bankIdx}) => ω j.1)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro ω₁ h₁ ω₂ h₂ hEq
        funext i
        by_cases hi : i = bankIdx
        · subst hi
          exact (Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm
        · exact congrFun hEq ⟨i, hi⟩
      · intro r _
        refine ⟨stitch r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [stitch]⟩, ?_⟩
        funext j; simp [stitch, j.2]
      · intro ω hω
        have hAt : ω bankIdx = a := (Finset.mem_filter.mp hω).2
        rw [← Finset.mul_prod_erase Finset.univ (fun i => (S_slot i).P (ω i))
          (Finset.mem_univ bankIdx), hAt]
        congr 1
        have hEraseEq : Finset.univ.erase bankIdx = Finset.univ.filter (· ≠ bankIdx) := by
          ext i; simp [Finset.mem_erase]
        rw [hEraseEq, ← Finset.prod_subtype (Finset.univ.filter (· ≠ bankIdx))
          (fun _ => by simp) (fun i => (S_slot i).P (ω i))]
    rw [hBij, ← Finset.mul_sum, ← Fintype.prod_sum]
    have hOne : (∏ j : {i : Fin numSlots // i ≠ bankIdx},
        ∑ x : Fin card, (S_slot j.1).P x) = 1 :=
      Finset.prod_eq_one fun j _ => (S_slot j.1).sum_eq_one
    rw [hOne, mul_one]
  exact ⟨⟨rvSubAlg outRv, 0⟩, ⟨rvSubAlg bankRv, 0⟩, ⟨rvSubAlg outRv ⊔ rvSubAlg bankRv, 0⟩,
    (LilacErisRes.op_eq_some_iff S).mpr ⟨hInd, by simp⟩,
    ⟨FinSubAlg.le_top _, le_rfl⟩, le_rfl, ⟨le_rfl, hMargBank⟩⟩

/-- **Framing an Untouched Service / Bank Across a `UcModule` Trace (`ucModule_frame_zero_repack`):**
Running `M : Aurora.Prob.OwlAgility.UcModule In Out` on coin slot `0` of `Ω = Fin 2 → Fin M.coins`
preserves any framed random key/bank on slot `1` under `∗` with **zero** `packPair`/`unpackPair`! -/
theorem ucModule_frame_zero_repack
    {In Out : Type} (M : Aurora.Prob.OwlAgility.UcModule In Out)
    (inputs : List In)
    (S₀ : FinProbSpace (Fin M.coins)) (S₁ : FinProbSpace (Fin M.coins)) :
    let S := productProbSpace (fun b : Fin 2 => if b.val = 0 then S₀ else S₁)
    let traceOut : (Fin 2 → Fin M.coins) → List Out := fun ω => (M.runTrace inputs (ω 0)).2
    let framedBank : (Fin 2 → Fin M.coins) → Fin M.coins := fun ω => ω 1
    (ProbProp.sep (ownRv S traceOut) (hasDist S framedBank S₁.P)).holds ⟨FinSubAlg.top _, 0⟩ := by
  have : NeZero M.coins := ⟨Nat.ne_of_gt M.coinsPos⟩
  let S_slot : Fin 2 → FinProbSpace (Fin M.coins) := fun b => if b.val = 0 then S₀ else S₁
  let S := productProbSpace S_slot
  let J₀ : Finset (Fin 2) := {0}
  let J₁ : Finset (Fin 2) := {1}
  have hDisj : Disjoint J₀ J₁ := by decide
  have hInd := indepSubAlg_mono S
    (show rvSubAlg (fun ω : Fin 2 → Fin M.coins => (M.runTrace inputs (ω 0)).2) ≤ coordSubAlg J₀ from by
      intro ω₁ ω₂ hRel
      have h0 : ω₁ 0 = ω₂ 0 := congrFun (of_decide_eq_true hRel) ⟨0, Finset.mem_singleton_self 0⟩
      exact decide_eq_true (congrArg (fun c => (M.runTrace inputs c).2) h0))
    (show rvSubAlg (fun ω : Fin 2 → Fin M.coins => ω 1) ≤ coordSubAlg J₁ from by
      intro ω₁ ω₂ hRel
      exact decide_eq_true (congrFun (of_decide_eq_true hRel) ⟨1, Finset.mem_singleton_self 1⟩))
    (coordSubAlg_disjoint_indep S_slot hDisj)
  have hMarg1 : ∀ a : Fin M.coins, S.marginal (fun ω => ω 1) a = S₁.P a := by
    intro a
    unfold FinProbSpace.marginal FinProbSpace.eventProb
    dsimp only [S, productProbSpace, S_slot]
    have hFilter : (Finset.univ.filter fun ω : Fin 2 → Fin M.coins => ω 1 = a) =
        (Finset.univ : Finset (Fin M.coins)).image
          (fun c₀ (b : Fin 2) => if b.val = 0 then c₀ else a) := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h1
        refine ⟨ω 0, funext fun b => ?_⟩
        fin_cases b
        · rfl
        · exact h1.symm
      · rintro ⟨c₀, rfl⟩; rfl
    rw [hFilter, Finset.sum_image]
    · have hProd : ∀ c₀ : Fin M.coins,
          (∏ b : Fin 2, (if b.val = 0 then S₀ else S₁).P (if b.val = 0 then c₀ else a)) =
            S₀.P c₀ * S₁.P a := by
        intro c₀
        rw [Fin.prod_univ_two]
        rfl
      simp_rw [hProd, ← Finset.sum_mul, S₀.sum_eq_one, one_mul]
    · intro x _ y _ hEq
      exact congrFun hEq 0
  let F := rvSubAlg (fun ω : Fin 2 → Fin M.coins => (M.runTrace inputs (ω 0)).2)
  let G := rvSubAlg (fun ω : Fin 2 → Fin M.coins => ω 1)
  exact ⟨⟨F, 0⟩, ⟨G, 0⟩, ⟨F ⊔ G, 0⟩,
    (LilacErisRes.op_eq_some_iff S).mpr ⟨hInd, by simp⟩,
    ⟨FinSubAlg.le_top _, le_rfl⟩, le_rfl, ⟨le_rfl, hMarg1⟩⟩

/-- **Framing an Untouched Random Bank Across a Budgeted `OracleComp` Execution
(`oracleComp_frame_zero_repack`):**
Running any `c : Aurora.Prob.OwlAgility.OracleComp In (fun _ => Out) α` against a deterministic
handler `M : Aurora.Prob.OwlAgility.UcModule In Out` on coin slot `0` of `Ω = Fin 2 → Fin M.coins`
preserves any framed random key/bank on slot `1` under `∗` with **zero** `packPair`/`unpackPair`! -/
def runOracleCompOnUcState {In Out α : Type}
    (M : Aurora.Prob.OwlAgility.UcModule In Out) :
    M.State → Aurora.Prob.OwlAgility.OracleComp In (fun _ => Out) α → M.State × α
  | st, .pure a => (st, a)
  | st, .query inp cont =>
      let (st', out) := M.step st inp
      runOracleCompOnUcState M st' (cont out)

theorem oracleComp_frame_zero_repack
    {In Out α : Type} [DecidableEq α]
    (M : Aurora.Prob.OwlAgility.UcModule In Out)
    (c : Aurora.Prob.OwlAgility.OracleComp In (fun _ => Out) α)
    (S₀ : FinProbSpace (Fin M.coins)) (S₁ : FinProbSpace (Fin M.coins)) :
    let S := productProbSpace (fun b : Fin 2 => if b.val = 0 then S₀ else S₁)
    let compOut : (Fin 2 → Fin M.coins) → α :=
      fun ω => (runOracleCompOnUcState M (M.init (ω 0)) c).2
    let framedBank : (Fin 2 → Fin M.coins) → Fin M.coins := fun ω => ω 1
    (ProbProp.sep (ownRv S compOut) (hasDist S framedBank S₁.P)).holds ⟨FinSubAlg.top _, 0⟩ := by
  have : NeZero M.coins := ⟨Nat.ne_of_gt M.coinsPos⟩
  let S_slot : Fin 2 → FinProbSpace (Fin M.coins) := fun b => if b.val = 0 then S₀ else S₁
  let S := productProbSpace S_slot
  let J₀ : Finset (Fin 2) := {0}
  let J₁ : Finset (Fin 2) := {1}
  have hDisj : Disjoint J₀ J₁ := by decide
  have hInd := indepSubAlg_mono S
    (show rvSubAlg (fun ω : Fin 2 → Fin M.coins => (runOracleCompOnUcState M (M.init (ω 0)) c).2) ≤
        coordSubAlg J₀ from by
      intro ω₁ ω₂ hRel
      have h0 : ω₁ 0 = ω₂ 0 := congrFun (of_decide_eq_true hRel) ⟨0, Finset.mem_singleton_self 0⟩
      exact decide_eq_true (congrArg (fun coin => (runOracleCompOnUcState M (M.init coin) c).2) h0))
    (show rvSubAlg (fun ω : Fin 2 → Fin M.coins => ω 1) ≤ coordSubAlg J₁ from by
      intro ω₁ ω₂ hRel
      exact decide_eq_true (congrFun (of_decide_eq_true hRel) ⟨1, Finset.mem_singleton_self 1⟩))
    (coordSubAlg_disjoint_indep S_slot hDisj)
  have hMarg1 : ∀ a : Fin M.coins, S.marginal (fun ω => ω 1) a = S₁.P a := by
    intro a
    unfold FinProbSpace.marginal FinProbSpace.eventProb
    dsimp only [S, productProbSpace, S_slot]
    have hFilter : (Finset.univ.filter fun ω : Fin 2 → Fin M.coins => ω 1 = a) =
        (Finset.univ : Finset (Fin M.coins)).image
          (fun c₀ (b : Fin 2) => if b.val = 0 then c₀ else a) := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h1
        refine ⟨ω 0, funext fun b => ?_⟩
        fin_cases b
        · rfl
        · exact h1.symm
      · rintro ⟨c₀, rfl⟩; rfl
    rw [hFilter, Finset.sum_image]
    · have hProd : ∀ c₀ : Fin M.coins,
          (∏ b : Fin 2, (if b.val = 0 then S₀ else S₁).P (if b.val = 0 then c₀ else a)) =
            S₀.P c₀ * S₁.P a := by
        intro c₀
        rw [Fin.prod_univ_two]
        rfl
      simp_rw [hProd, ← Finset.sum_mul, S₀.sum_eq_one, one_mul]
    · intro x _ y _ hEq
      exact congrFun hEq 0
  let F := rvSubAlg (fun ω : Fin 2 → Fin M.coins => (runOracleCompOnUcState M (M.init (ω 0)) c).2)
  let G := rvSubAlg (fun ω : Fin 2 → Fin M.coins => ω 1)
  exact ⟨⟨F, 0⟩, ⟨G, 0⟩, ⟨F ⊔ G, 0⟩,
    (LilacErisRes.op_eq_some_iff S).mpr ⟨hInd, by simp⟩,
    ⟨FinSubAlg.le_top _, le_rfl⟩, le_rfl, ⟨le_rfl, hMarg1⟩⟩

/-! ### 5.3 `OpeningShipped` / Multi-Round OTP HVZK Proof via `P ∗ Q` Framing -/

/-- Recursive bunched assertion that `pads : List (Ω → G)` are mutually `*`-independent uniform pads. -/
def unifPadBank {Ω G : Type} [Fintype Ω] [DecidableEq Ω] [Fintype G] [DecidableEq G]
    (S : FinProbSpace Ω) : List (Ω → G) → ProbProp S
  | [] => ProbProp.emp S
  | p :: ps => ProbProp.sep (hasDist S p (unifDist G)) (unifPadBank S ps)

/-- **`OpeningShipped` / Multi-Round One-Time-Pad HVZK via `P ∗ Q` Framing
(`openingShipped_multiRound_otp_hvzk`):**
For any `R`-round witness message stream `msgs : List (Ω → G)` (all measurable in an assertion `W`,
e.g. `W = ownRv S witnessTable`) and `R` mutually `*`-independent uniform pads
`pads : List (Ω → G)` (as in `Aurora.Proof.FoldCore.UniformPlanLayout` `Supp` pad slots), the masked
transcript `List.zipWith (fun p m ω => p ω + m ω) pads msgs` is a bank of mutually `*`-independent
uniform pads `*`-separated from `W` — proved via `lilac_otp_frame` with **zero**
`Fin (a * b)` coin re-indexing! -/
theorem openingShipped_multiRound_otp_hvzk
    {Ω G : Type} [Fintype Ω] [DecidableEq Ω]
    [AddGroup G] [Fintype G] [Nonempty G] [DecidableEq G]
    (S : FinProbSpace Ω) (W : ProbProp S) :
    ∀ (pads msgs : List (Ω → G)),
      (∀ m ∈ msgs, ProbProp.Entails W (ownRv S m)) →
      ProbProp.Entails
        (ProbProp.sep (unifPadBank S pads) W)
        (ProbProp.sep (unifPadBank S (List.zipWith (fun p m ω => p ω + m ω) pads msgs)) W)
  | [], _, _ => fun _ h => h
  | p :: ps, [], _ => fun r h => by
    -- No messages consume the remaining pads. Weaken only that resource.
    exact ProbProp.sep_mono (P := unifPadBank S (p :: ps)) (P' := ProbProp.emp S)
      (Q := W) (Q' := W) (fun _ _ => trivial) (fun _ hw => hw) r h
  | p :: ps, m :: ms, hOwn => fun r h => by
    have h1 := (ProbProp.sep_assoc _ _ _ _).mp h
    have hOwnTail : ProbProp.Entails (ProbProp.sep (unifPadBank S ps) W) (ownRv S m) :=
      fun _ ⟨_, rW, _, hOp, hLe, _, hW⟩ =>
        (hOwn m (.head _) rW hW).trans
          ((FinSubAlg.le_sup_right _ _).trans (((LilacErisRes.op_eq_some_iff S).mp hOp).2 ▸ hLe.1))
    have h2 := lilac_otp_frame S p m _ hOwnTail r h1
    have h3 := (ProbProp.sep_comm _ _ _).mp h2
    have h4 := ProbProp.sep_mono (openingShipped_multiRound_otp_hvzk S W ps ms
      (fun x hx => hOwn x (.tail _ hx))) (fun _ hx => hx) r h3
    exact (ProbProp.sep_assoc _ _ _ _).mpr ((ProbProp.sep_comm _ _ _).mp h4)

/-- Direct weld to `Aurora.Proof.FoldCore.maskCodeword` (via `CommRingBridge.commRingOfModel`):
masking any single-slot codeword entry `cw(ω)(idx)` with an independent uniform pad `pad(ω)(idx)`
over any finite `Aurora.Proof.MBP.CommRingModel R` produces an exact uniform value `*`-independent
of `own cw`! -/
theorem openingShipped_foldCore_maskCodeword_hvzk
    {Ω Idx R : Type} [Fintype Ω] [DecidableEq Ω]
    [Fintype R] [Nonempty R] [DecidableEq R]
    (C : Aurora.Proof.MBP.CommRingModel R)
    (S : FinProbSpace Ω) (idx : Idx)
    (pad cw : Ω → Idx → R) :
    let _ : CommRing R := commRingOfModel C
    ProbProp.Entails
      (ProbProp.sep (hasDist S (fun ω => pad ω idx) (unifDist R)) (ownRv S cw))
      (ProbProp.sep
        (hasDist S (fun ω => Aurora.Proof.FoldCore.maskCodeword C (pad ω) (cw ω) idx) (unifDist R))
        (ownRv S cw)) := by
  let _ : CommRing R := commRingOfModel C
  have hOwnIdx : ProbProp.Entails (ownRv S cw) (ownRv S (fun ω => cw ω idx)) := by
    intro r hSub ω₁ ω₂ hRel
    have hCwEq : cw ω₁ = cw ω₂ := of_decide_eq_true (hSub ω₁ ω₂ hRel)
    exact decide_eq_true (congrFun hCwEq idx)
  have hStep := lilac_otp_frame S (fun ω => pad ω idx) (fun ω => cw ω idx) (ownRv S cw) hOwnIdx
  have hCommEq : (fun ω => pad ω idx + cw ω idx) =
      (fun ω => Aurora.Proof.FoldCore.maskCodeword C (pad ω) (cw ω) idx) := by
    funext ω
    unfold Aurora.Proof.FoldCore.maskCodeword
    rw [C.add_comm]
    rfl
  rwa [hCommEq] at hStep

end AuroraSoundness
