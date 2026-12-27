module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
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

/-- Execute `c : Aurora.Prob.OwlAgility.OracleComp In (fun _ => Out) α` against a deterministic-step
handler `M : Aurora.Prob.OwlAgility.UcModule In Out` whose randomness enters only via `M.init`.
`oracleComp_frame_zero_repack` below frames a single untouched bank slot `1` on `Fin 2 → Fin M.coins`
under `∗`. For randomized per-query `OracleHandler I O` executions under `WithinTotalQueries q c`
framing a multi-slot bank and matching `OracleHandler.evalDist`, see
`oracleComp_budgeted_handler_frame_multiBank` and `runBudgetedOracleComp_marginal_eq_evalDist`. -/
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

/-! ### 5.2b Budgeted Randomized `OracleHandler` Execution & Multi-Slot Bank Framing -/

/-- Exact uniform `FinProbSpace` over any nonempty finite type `A` (`∑_{a : A} |A|⁻¹ = 1`). -/
def unifProbSpace (A : Type) [Fintype A] [Nonempty A] [DecidableEq A] : FinProbSpace A where
  P := unifDist A
  sum_eq_one := by
    unfold unifDist
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hPos : (0 : ℚ≥0) < (Fintype.card A : ℚ≥0) :=
      Nat.cast_pos.mpr Fintype.card_pos
    exact mul_inv_cancel₀ hPos.ne'

/-- Sub-coordinate marginal projection on `productProbSpace`: restricting `ω : ∀ i : I, α i` along
any embedding `emb : J ↪ I` recovers the exact product distribution `∏ j : J, (S_i (emb j)).P (v j)`. -/
theorem productProbSpace_subtuple_marginal
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {α : I → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (S_i : ∀ i : I, FinProbSpace (α i)) (emb : J ↪ I)
    (v : ∀ j : J, α (emb j)) :
    (productProbSpace S_i).marginal (fun ω (j : J) => ω (emb j)) v =
      ∏ j : J, (S_i (emb j)).P (v j) := by
  let S := productProbSpace S_i
  let K : Finset I := Finset.univ.image emb
  unfold FinProbSpace.marginal FinProbSpace.eventProb
  dsimp only [S, productProbSpace]
  let Rest := ∀ u : {i : I // i ∉ K}, α u.1
  let pickOnK : ∀ i : I, i ∈ K → α i := fun i hi =>
    let j : J := Classical.choose (Finset.mem_image.mp hi)
    have hj : emb j = i := (Classical.choose_spec (Finset.mem_image.mp hi)).2
    Eq.recOn (motive := fun x _ => α x) hj (v j)
  have hRec : ∀ {j₁ j₂ : J} (h : emb j₁ = emb j₂),
      Eq.recOn (motive := fun x _ => α x) h (v j₁) = v j₂ := by
    intro j₁ j₂ h
    obtain rfl : j₁ = j₂ := emb.injective h
    rfl
  have hPickAt : ∀ j : J, pickOnK (emb j) (Finset.mem_image_of_mem emb (Finset.mem_univ j)) = v j :=
    fun j => hRec (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem emb (Finset.mem_univ j)))).2
  let stitch : Rest → (∀ i : I, α i) := fun r i =>
    if hi : i ∈ K then pickOnK i hi else r ⟨i, hi⟩
  have hSplitProd : ∀ ω : ∀ i : I, α i,
      (∏ i : I, (S_i i).P (ω i)) =
        (∏ i ∈ K, (S_i i).P (ω i)) * (∏ i ∈ Kᶜ, (S_i i).P (ω i)) :=
    fun ω => (Finset.prod_mul_prod_compl K (fun i => (S_i i).P (ω i))).symm
  have hBij :
      ∑ ω ∈ (Finset.univ.filter fun ω : ∀ i : I, α i => (fun j : J => ω (emb j)) = v),
          (∏ i : I, (S_i i).P (ω i)) =
        ∑ r : Rest, ((∏ j : J, (S_i (emb j)).P (v j)) *
          (∏ u : {i : I // i ∉ K}, (S_i u.1).P (r u))) := by
    refine Finset.sum_bij (fun ω _ (u : {i : I // i ∉ K}) => ω u.1)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro ω₁ h₁ ω₂ h₂ hEqRest
      have hv₁ := (Finset.mem_filter.mp h₁).2
      have hv₂ := (Finset.mem_filter.mp h₂).2
      funext i
      by_cases hi : i ∈ K
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
        exact (congrFun hv₁ j).trans (congrFun hv₂ j).symm
      · exact congrFun hEqRest ⟨i, hi⟩
    · intro r _
      refine ⟨stitch r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun j => ?_⟩, ?_⟩
      · have hi : emb j ∈ K := Finset.mem_image_of_mem emb (Finset.mem_univ j)
        simp only [stitch, hi, ↓reduceDIte, hPickAt j]
      · funext u
        simp only [stitch, u.2, ↓reduceDIte]
    · intro ω hω
      have hvω := (Finset.mem_filter.mp hω).2
      rw [hSplitProd ω]
      congr 1
      · dsimp only [K]
        rw [Finset.prod_image (fun j₁ _ j₂ _ hEq => emb.injective hEq)]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [congrFun hvω j]
      · have hc : Kᶜ = Finset.univ.filter (· ∉ K) := by ext i; simp
        rw [hc, ← Finset.prod_subtype (Finset.univ.filter (· ∉ K))
          (fun _ => by simp) (fun i => (S_i i).P (ω i))]
  rw [hBij, ← Finset.mul_sum, ← Fintype.prod_sum]
  have hRestOne : (∏ u : {i : I // i ∉ K}, ∑ a : α u.1, (S_i u.1).P a) = 1 :=
    Finset.prod_eq_one fun u _ => (S_i u.1).sum_eq_one
  rw [hRestOne, mul_one]

/-- Coordinate index type for a `qMax`-query budgeted randomized `OracleHandler` cylinder paired
with a `bankSlots`-slot random bank:
- `.inl none`: initial handler state coin `Fin H.initDist.card`,
- `.inl (some t)`: per-query randomized handler coin `Fin stepPeriod` at step `t : Fin qMax`,
- `.inr j`: untouched random bank slot `j : Fin bankSlots`. -/
abbrev HandlerCylinderIdx (qMax bankSlots : ℕ) :=
  Sum (Option (Fin qMax)) (Fin bankSlots)

/-- Per-coordinate carrier type on `HandlerCylinderIdx qMax bankSlots`. -/
def HandlerCylinderCarrier {I : Type} {O : I → Type}
    (H : Aurora.Prob.OwlAgility.OracleHandler I O) (stepPeriod : ℕ)
    {qMax bankSlots : ℕ} (Bank : Fin bankSlots → Type) :
    HandlerCylinderIdx qMax bankSlots → Type
  | .inl none => Fin H.initDist.card
  | .inl (some _) => Fin stepPeriod
  | .inr j => Bank j

instance instFintypeHandlerCylinderCarrier {I : Type} {O : I → Type}
    (H : Aurora.Prob.OwlAgility.OracleHandler I O) (stepPeriod : ℕ)
    {qMax bankSlots : ℕ} (Bank : Fin bankSlots → Type)
    [∀ j, Fintype (Bank j)] :
    ∀ s : HandlerCylinderIdx qMax bankSlots,
      Fintype (HandlerCylinderCarrier H stepPeriod Bank s)
  | .inl none => inferInstanceAs (Fintype (Fin H.initDist.card))
  | .inl (some _) => inferInstanceAs (Fintype (Fin stepPeriod))
  | .inr j => inferInstanceAs (Fintype (Bank j))

instance instDecidableEqHandlerCylinderCarrier {I : Type} {O : I → Type}
    (H : Aurora.Prob.OwlAgility.OracleHandler I O) (stepPeriod : ℕ)
    {qMax bankSlots : ℕ} (Bank : Fin bankSlots → Type)
    [∀ j, DecidableEq (Bank j)] :
    ∀ s : HandlerCylinderIdx qMax bankSlots,
      DecidableEq (HandlerCylinderCarrier H stepPeriod Bank s)
  | .inl none => inferInstanceAs (DecidableEq (Fin H.initDist.card))
  | .inl (some _) => inferInstanceAs (DecidableEq (Fin stepPeriod))
  | .inr j => inferInstanceAs (DecidableEq (Bank j))

/-- Step-indexed budgeted interpreter executing `Aurora.Prob.OwlAgility.OracleComp I O α` against a
randomized `OracleHandler I O` using per-query coins `tape : Fin qMax → Fin stepPeriod`.
Returns `none` only if `c` exceeds the remaining query budget `qMax - cursor`. -/
def runBudgetedOracleFrom {I : Type} {O : I → Type} {α : Type}
    (H : Aurora.Prob.OwlAgility.OracleHandler I O) {qMax stepPeriod : ℕ}
    (cursor : ℕ) (st : H.State) :
    Aurora.Prob.OwlAgility.OracleComp I O α →
    (Fin qMax → Fin stepPeriod) → Option (H.State × α)
  | .pure a, _ => some (st, a)
  | .query op cont, tape =>
      if hLt : cursor < qMax then
        let d := H.handle st op
        let coin := tape ⟨cursor, hLt⟩
        let (st', out) := d.sample ⟨coin.val % d.card, Nat.mod_lt coin.val d.cardPos⟩
        runBudgetedOracleFrom H (cursor + 1) st' (cont out) tape
      else
        none

/-- Top-level cylinder execution of `c : OracleComp I O α` against randomized `H : OracleHandler I O`. -/
def runBudgetedOracleComp {I : Type} {O : I → Type} {α : Type}
    (H : Aurora.Prob.OwlAgility.OracleHandler I O) {qMax stepPeriod bankSlots : ℕ}
    {Bank : Fin bankSlots → Type}
    (c : Aurora.Prob.OwlAgility.OracleComp I O α)
    (ω : ∀ s : HandlerCylinderIdx qMax bankSlots,
      HandlerCylinderCarrier H stepPeriod Bank s) : Option α :=
  (runBudgetedOracleFrom H 0 (H.initDist.sample (ω (.inl none))) c
    (fun t => ω (.inl (some t)))).map Prod.snd

/-- Every `OracleComp` satisfying `WithinTotalQueries q c` with `cursor + q ≤ qMax` terminates with
`some (st', a)` (never exhausting the `qMax`-query coin tape) and depends only on tape slots
`[cursor, cursor + q)`. -/
theorem runBudgetedOracleFrom_withinTotalQueries
    {I : Type} {O : I → Type} {α : Type}
    (H : Aurora.Prob.OwlAgility.OracleHandler I O) {qMax stepPeriod : ℕ} :
    ∀ {q : ℕ} {c : Aurora.Prob.OwlAgility.OracleComp I O α},
      Aurora.Prob.OwlAgility.WithinTotalQueries q c →
      ∀ (cursor : ℕ) (_hBudget : cursor + q ≤ qMax) (st : H.State)
        (tape₁ tape₂ : Fin qMax → Fin stepPeriod),
        (∀ t : Fin qMax, cursor ≤ t.val → t.val < cursor + q → tape₁ t = tape₂ t) →
        (runBudgetedOracleFrom H cursor st c tape₁).isSome = true ∧
          runBudgetedOracleFrom H cursor st c tape₁ =
            runBudgetedOracleFrom H cursor st c tape₂
  | _, _, .pure _ a, _, _, st, _, _, _ => ⟨rfl, rfl⟩
  | _, _, .query (n := n) op cont _hCont, cursor, hBudget, st, tape₁, tape₂, hAgree => by
    have hLt : cursor < qMax := by omega
    simp only [runBudgetedOracleFrom, hLt, ↓reduceDIte]
    have hAtCursor : tape₁ ⟨cursor, hLt⟩ = tape₂ ⟨cursor, hLt⟩ :=
      hAgree ⟨cursor, hLt⟩ le_rfl (Nat.lt_add_of_pos_right (Nat.succ_pos n))
    have hIdxEq :
        (⟨(tape₁ ⟨cursor, hLt⟩).val % (H.handle st op).card,
          Nat.mod_lt (tape₁ ⟨cursor, hLt⟩).val (H.handle st op).cardPos⟩ :
            Fin (H.handle st op).card) =
        ⟨(tape₂ ⟨cursor, hLt⟩).val % (H.handle st op).card,
          Nat.mod_lt (tape₂ ⟨cursor, hLt⟩).val (H.handle st op).cardPos⟩ :=
      Fin.ext (by rw [hAtCursor])
    rw [hIdxEq]
    let d := H.handle st op
    let coin := tape₂ ⟨cursor, hLt⟩
    let p := d.sample ⟨coin.val % d.card, Nat.mod_lt coin.val d.cardPos⟩
    exact runBudgetedOracleFrom_withinTotalQueries H (_hCont p.2) (cursor + 1) (by omega) p.1
      tape₁ tape₂ (fun t hLo hHi => hAgree t (by omega) (by omega))

/-- For any randomized stateful `H : Aurora.Prob.OwlAgility.OracleHandler I O`, any
`c : OracleComp I O α` satisfying `WithinTotalQueries q c` (`q ≤ qMax`), any coin distributions on
`[0, qMax]`, and any per-slot bank distributions `S_bank : ∀ j : Fin bankSlots, FinProbSpace (Bank j)`:
1. `runBudgetedOracleComp H c ω` always succeeds (`isSome = true`);
2. its output `compOut` is `∗`-separated (`ProbProp.sep`) from both the `qMax - q` unspent
   query-coin slots `{t : Fin qMax // q ≤ t.val}` and the joint `bankSlots`-wide random bank
   `fun ω (j : Fin bankSlots) => ω (.inr j)` with joint product distribution
   `(productProbSpace S_bank).P`, without `packPair`/`unpackPair` re-indexing. -/
theorem oracleComp_budgeted_handler_frame_multiBank
    {I : Type} {O : I → Type} {α : Type} [DecidableEq α]
    (H : Aurora.Prob.OwlAgility.OracleHandler I O)
    {q qMax stepPeriod bankSlots : ℕ} (hq : q ≤ qMax)
    {Bank : Fin bankSlots → Type}
    [∀ j, Fintype (Bank j)] [∀ j, DecidableEq (Bank j)]
    (c : Aurora.Prob.OwlAgility.OracleComp I O α)
    (hWithin : Aurora.Prob.OwlAgility.WithinTotalQueries q c)
    (S_init : FinProbSpace (Fin H.initDist.card))
    (S_step : Fin qMax → FinProbSpace (Fin stepPeriod))
    (S_bank : ∀ j : Fin bankSlots, FinProbSpace (Bank j)) :
    let S_all : ∀ s : HandlerCylinderIdx qMax bankSlots,
        FinProbSpace (HandlerCylinderCarrier H stepPeriod Bank s) := fun s =>
      match s with
      | .inl none => S_init
      | .inl (some t) => S_step t
      | .inr j => S_bank j
    let S := productProbSpace S_all
    let compOut := runBudgetedOracleComp H (Bank := Bank) c
    let unspentCoins : (∀ s, HandlerCylinderCarrier H stepPeriod Bank s) →
        ({t : Fin qMax // q ≤ t.val} → Fin stepPeriod) :=
      fun ω t => ω (.inl (some t.1))
    let jointBank : (∀ s, HandlerCylinderCarrier H stepPeriod Bank s) →
        (∀ j : Fin bankSlots, Bank j) :=
      fun ω j => ω (.inr j)
    (∀ ω, (compOut ω).isSome = true) ∧
    (ProbProp.sep (ownRv S compOut)
      (ProbProp.sep
        (hasDist S unspentCoins (productProbSpace (fun t : {t : Fin qMax // q ≤ t.val} => S_step t.1)).P)
        (hasDist S jointBank (productProbSpace S_bank).P))).holds ⟨FinSubAlg.top _, 0⟩ := by
  intro S_all S compOut unspentCoins jointBank
  refine ⟨fun ω => ?_, ?_⟩
  · have hTerm := (runBudgetedOracleFrom_withinTotalQueries H hWithin 0 (by omega)
      (H.initDist.sample (ω (.inl none)))
      (fun t => ω (.inl (some t))) (fun t => ω (.inl (some t))) (fun _ _ _ => rfl)).1
    dsimp only [compOut, runBudgetedOracleComp]
    cases hRun : runBudgetedOracleFrom H 0 (H.initDist.sample (ω (.inl none))) c
      (fun t => ω (.inl (some t))) with
    | none => rw [hRun] at hTerm; cases hTerm
    | some _ => rfl
  · let J_used : Finset (HandlerCylinderIdx qMax bankSlots) :=
      insert (.inl none) ((Finset.univ.filter fun t : Fin qMax => t.val < q).image (fun t => .inl (some t)))
    let J_unspent : Finset (HandlerCylinderIdx qMax bankSlots) :=
      (Finset.univ.filter fun t : Fin qMax => q ≤ t.val).image (fun t => .inl (some t))
    let J_bank : Finset (HandlerCylinderIdx qMax bankSlots) :=
      Finset.univ.image Sum.inr
    have hDisjUB : Disjoint J_unspent J_bank := by
      rw [Finset.disjoint_left]
      intro s hsU hsB
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hsU
      obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp hsB
      cases hEq
    have hDisjUsedRest : Disjoint J_used (J_unspent ∪ J_bank) := by
      rw [Finset.disjoint_left]
      intro s hsUsed hsRest
      rcases Finset.mem_insert.mp hsUsed with rfl | hsImg
      · rcases Finset.mem_union.mp hsRest with hsU | hsB
        · obtain ⟨t, _, hEq⟩ := Finset.mem_image.mp hsU; cases hEq
        · obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp hsB; cases hEq
      · obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hsImg
        have hLt : t₁.val < q := (Finset.mem_filter.mp ht₁).2
        rcases Finset.mem_union.mp hsRest with hsU | hsB
        · obtain ⟨t₂, ht₂, hEq⟩ := Finset.mem_image.mp hsU
          cases hEq
          have hGe : q ≤ t₁.val := (Finset.mem_filter.mp ht₂).2
          omega
        · obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp hsB; cases hEq
    have hCompSub : rvSubAlg compOut ≤ coordSubAlg J_used := by
      intro ω₁ ω₂ hRel
      have hOnUsed := of_decide_eq_true hRel
      have hInitEq : ω₁ (.inl none) = ω₂ (.inl none) :=
        congrFun hOnUsed ⟨.inl none, Finset.mem_insert_self _ _⟩
      have hTapeEq : ∀ t : Fin qMax, 0 ≤ t.val → t.val < 0 + q →
          ω₁ (.inl (some t)) = ω₂ (.inl (some t)) := by
        intro t _ hLt
        have hMem : (.inl (some t) : HandlerCylinderIdx qMax bankSlots) ∈ J_used :=
          Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, by omega⟩, rfl⟩)
        exact congrFun hOnUsed ⟨.inl (some t), hMem⟩
      have hRunEq := (runBudgetedOracleFrom_withinTotalQueries H hWithin 0 (by omega)
        (H.initDist.sample (ω₁ (.inl none)))
        (fun t => ω₁ (.inl (some t))) (fun t => ω₂ (.inl (some t))) hTapeEq).2
      apply decide_eq_true
      dsimp only [compOut, runBudgetedOracleComp]
      rw [← hInitEq, hRunEq]
    have hUnspentSub : rvSubAlg unspentCoins ≤ coordSubAlg J_unspent := by
      intro ω₁ ω₂ hRel
      have hOnU := of_decide_eq_true hRel
      apply decide_eq_true
      funext ⟨t, ht⟩
      have hMem : (.inl (some t) : HandlerCylinderIdx qMax bankSlots) ∈ J_unspent :=
        Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩, rfl⟩
      exact congrFun hOnU ⟨.inl (some t), hMem⟩
    have hBankSub : rvSubAlg jointBank ≤ coordSubAlg J_bank := by
      intro ω₁ ω₂ hRel
      have hOnB := of_decide_eq_true hRel
      apply decide_eq_true
      funext j
      have hMem : (.inr j : HandlerCylinderIdx qMax bankSlots) ∈ J_bank :=
        Finset.mem_image_of_mem Sum.inr (Finset.mem_univ j)
      exact congrFun hOnB ⟨.inr j, hMem⟩
    have hSubRest : rvSubAlg unspentCoins ⊔ rvSubAlg jointBank ≤ coordSubAlg (J_unspent ∪ J_bank) := by
      refine FinSubAlg.sup_le (hUnspentSub.trans ?_) (hBankSub.trans ?_)
      · intro ω₁ ω₂ hRel
        have hEq := of_decide_eq_true hRel
        exact decide_eq_true (funext fun ⟨s, hs⟩ => congrFun hEq ⟨s, Finset.mem_union_left _ hs⟩)
      · intro ω₁ ω₂ hRel
        have hEq := of_decide_eq_true hRel
        exact decide_eq_true (funext fun ⟨s, hs⟩ => congrFun hEq ⟨s, Finset.mem_union_right _ hs⟩)
    have hIndUB : IndepSubAlg S (rvSubAlg unspentCoins) (rvSubAlg jointBank) :=
      indepSubAlg_mono S hUnspentSub hBankSub (coordSubAlg_disjoint_indep S_all hDisjUB)
    have hIndOuter : IndepSubAlg S (rvSubAlg compOut) (rvSubAlg unspentCoins ⊔ rvSubAlg jointBank) :=
      indepSubAlg_mono S hCompSub hSubRest (coordSubAlg_disjoint_indep S_all hDisjUsedRest)
    have hUnspentMarg : ∀ v : {t : Fin qMax // q ≤ t.val} → Fin stepPeriod,
        S.marginal unspentCoins v =
          (productProbSpace (fun t : {t : Fin qMax // q ≤ t.val} => S_step t.1)).P v := by
      intro v
      let embU : {t : Fin qMax // q ≤ t.val} ↪ HandlerCylinderIdx qMax bankSlots :=
        ⟨fun t => .inl (some t.1), fun _ _ h => Subtype.ext (Option.some.inj (Sum.inl.inj h))⟩
      exact productProbSpace_subtuple_marginal S_all embU v
    have hBankMarg : ∀ v : ∀ j : Fin bankSlots, Bank j,
        S.marginal jointBank v = (productProbSpace S_bank).P v := by
      intro v
      let embB : Fin bankSlots ↪ HandlerCylinderIdx qMax bankSlots :=
        ⟨Sum.inr, fun _ _ h => Sum.inr.inj h⟩
      exact productProbSpace_subtuple_marginal S_all embB v
    let rC : LilacErisRes _ := ⟨rvSubAlg compOut, 0⟩
    let rU : LilacErisRes _ := ⟨rvSubAlg unspentCoins, 0⟩
    let rB : LilacErisRes _ := ⟨rvSubAlg jointBank, 0⟩
    let rUB : LilacErisRes _ := ⟨rvSubAlg unspentCoins ⊔ rvSubAlg jointBank, 0⟩
    let rTot : LilacErisRes _ := ⟨rvSubAlg compOut ⊔ (rvSubAlg unspentCoins ⊔ rvSubAlg jointBank), 0⟩
    refine ⟨rC, rUB, rTot,
      (LilacErisRes.op_eq_some_iff S).mpr ⟨hIndOuter, by simp [rC, rUB, rTot]⟩,
      ⟨FinSubAlg.le_top _, le_rfl⟩, le_rfl,
      ⟨rU, rB, rUB,
        (LilacErisRes.op_eq_some_iff S).mpr ⟨hIndUB, by simp [rU, rB, rUB]⟩,
        le_rfl, ⟨le_rfl, hUnspentMarg⟩, ⟨le_rfl, hBankMarg⟩⟩⟩

/-- Exact rational point-mass of `d : SampleDist β` at outcome `b : β` (`= (d.probOf (· == b)).toRat`). -/
def sampleDistMass {β : Type} [DecidableEq β]
    (d : Aurora.Prob.FinProb.SampleDist β) (b : β) : ℚ≥0 :=
  ((Finset.univ.filter fun i : Fin d.card => d.sample i = b).card : ℚ≥0) / (d.card : ℚ≥0)

private theorem mod_wrap_fiber_card {m c : ℕ} (hm : 0 < m) (hc : 0 < c) (j : Fin c) :
    (Finset.univ.filter fun i : Fin (m * c) =>
      (⟨i.val % c, Nat.mod_lt i.val hc⟩ : Fin c) = j).card = m := by
  let mkIdx : Fin m ↪ Fin (m * c) :=
    ⟨fun q => ⟨q.val * c + j.val, by
        have h1 : q.val * c + j.val < q.val * c + c := Nat.add_lt_add_left j.isLt _
        have h2 : (q.val + 1) * c ≤ m * c := Nat.mul_le_mul_right c q.isLt
        rw [Nat.add_mul, Nat.one_mul] at h2
        exact lt_of_lt_of_le h1 h2⟩,
     fun q₁ q₂ h => Fin.ext <| by
        have hv : q₁.val * c + j.val = q₂.val * c + j.val := congrArg Fin.val h
        exact Nat.eq_of_mul_eq_mul_right hc (Nat.add_right_cancel hv)⟩
  have hEqSet :
      (Finset.univ.filter fun i : Fin (m * c) =>
        (⟨i.val % c, Nat.mod_lt i.val hc⟩ : Fin c) = j) =
      (Finset.univ : Finset (Fin m)).map mkIdx := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.ext_iff, mkIdx]
    constructor
    · intro hMod
      have hDivLt : i.val / c < m := (Nat.div_lt_iff_lt_mul hc).mpr i.isLt
      refine ⟨⟨i.val / c, hDivLt⟩, ?_⟩
      have hDecomp := Nat.div_add_mod i.val c
      rw [Nat.mul_comm c (i.val / c), hMod] at hDecomp
      exact hDecomp
    · rintro ⟨q, hEq⟩
      rw [← hEq]
      change (q.val * c + j.val) % c = j.val
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  have _ := hm
  rw [hEqSet, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem sum_mod_draw_eq {β : Type}
    (d : Aurora.Prob.FinProb.SampleDist β) {P : ℕ} (hP : 0 < P) (hDvd : d.card ∣ P)
    (f : β → ℚ≥0) :
    ((P : ℚ≥0)⁻¹ * ∑ i : Fin P, f (d.sample ⟨i.val % d.card, Nat.mod_lt i.val d.cardPos⟩)) =
      (d.card : ℚ≥0)⁻¹ * ∑ j : Fin d.card, f (d.sample j) := by
  obtain ⟨m, hmEq⟩ := hDvd
  rw [Nat.mul_comm] at hmEq
  have hmPos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    rw [hm0, Nat.zero_mul] at hmEq
    omega
  subst P
  have hGroup :
      (∑ i : Fin (m * d.card),
        f (d.sample ⟨i.val % d.card, Nat.mod_lt i.val d.cardPos⟩)) =
      ∑ j : Fin d.card, (m : ℚ≥0) * f (d.sample j) := by
    have hPart :
        (∑ i : Fin (m * d.card),
          f (d.sample ⟨i.val % d.card, Nat.mod_lt i.val d.cardPos⟩)) =
        ∑ j : Fin d.card,
          ∑ i ∈ Finset.univ.filter (fun i : Fin (m * d.card) =>
            (⟨i.val % d.card, Nat.mod_lt i.val d.cardPos⟩ : Fin d.card) = j),
            f (d.sample ⟨i.val % d.card, Nat.mod_lt i.val d.cardPos⟩) := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext i; simp
      · intro j₁ _ j₂ _ hNe
        rw [Function.onFun, Finset.disjoint_left]
        intro i h1 h2
        exact hNe ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hPart]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hCongr :
        (∑ i ∈ Finset.univ.filter (fun i : Fin (m * d.card) =>
          (⟨i.val % d.card, Nat.mod_lt i.val d.cardPos⟩ : Fin d.card) = j),
          f (d.sample ⟨i.val % d.card, Nat.mod_lt i.val d.cardPos⟩)) =
        ∑ _i ∈ Finset.univ.filter (fun i : Fin (m * d.card) =>
          (⟨i.val % d.card, Nat.mod_lt i.val d.cardPos⟩ : Fin d.card) = j),
          f (d.sample j) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2]
    rw [hCongr, Finset.sum_const, mod_wrap_fiber_card hmPos d.cardPos j, nsmul_eq_mul]
  rw [hGroup, ← Finset.mul_sum]
  have hmNe : (m : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hmPos)
  have hcNe : (d.card : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt d.cardPos)
  push_cast
  field_simp [hmNe, hcNe]

private theorem sampleDistMass_bind_eq {α β : Type} [DecidableEq β]
    (d : Aurora.Prob.FinProb.SampleDist α)
    (k : α → Aurora.Prob.FinProb.SampleDist β) (b : β) :
    sampleDistMass (d.bind k) b =
      (d.card : ℚ≥0)⁻¹ * ∑ i : Fin d.card, sampleDistMass (k (d.sample i)) b := by
  unfold sampleDistMass
  let P := d.period k
  have hPPos : 0 < P := Aurora.Prob.FinProb.period_pos d k
  have hCardEq : (d.bind k).card = d.card * P := rfl
  have hSumBind :
      ((Finset.univ.filter fun idx : Fin (d.bind k).card => (d.bind k).sample idx = b).card : ℚ≥0) /
        ((d.bind k).card : ℚ≥0) =
      ((d.card * P : ℕ) : ℚ≥0)⁻¹ *
        ∑ idx : Fin (d.card * P),
          (if (k (d.sample ⟨idx.val / P, (Nat.div_lt_iff_lt_mul hPPos).mpr idx.isLt⟩)).sample
                ⟨(idx.val % P) %
                  (k (d.sample ⟨idx.val / P, (Nat.div_lt_iff_lt_mul hPPos).mpr idx.isLt⟩)).card,
                  Nat.mod_lt _ (k _).cardPos⟩ = b
           then (1 : ℚ≥0) else 0) := by
    rw [div_eq_inv_mul, Finset.card_filter, Nat.cast_sum]
    dsimp only [Aurora.Prob.FinProb.SampleDist.bind, Aurora.Prob.FinProb.SampleDist.map,
      Aurora.Prob.FinProb.seqStep, Aurora.Prob.FinProb.SampleDist.draw, P]
    congr 1
    refine Finset.sum_congr rfl fun idx _ => ?_
    by_cases h :
        (k (d.sample ⟨idx.val / d.period k, (Nat.div_lt_iff_lt_mul hPPos).mpr idx.isLt⟩)).sample
          ⟨(idx.val % d.period k) %
            (k (d.sample ⟨idx.val / d.period k, (Nat.div_lt_iff_lt_mul hPPos).mpr idx.isLt⟩)).card,
            Nat.mod_lt _ (k _).cardPos⟩ = b <;> simp [h]
  rw [hSumBind]
  -- Re-index `Fin (d.card * P)` via `Fin d.card × Fin P`.
  let pairEquiv : Fin d.card × Fin P ≃ Fin (d.card * P) :=
    { toFun := fun ⟨i, j⟩ =>
        ⟨i.val * P + j.val, by
          have h1 : i.val * P + j.val < i.val * P + P := Nat.add_lt_add_left j.isLt _
          have h2 : (i.val + 1) * P ≤ d.card * P := Nat.mul_le_mul_right P i.isLt
          rw [Nat.add_mul, Nat.one_mul] at h2
          exact lt_of_lt_of_le h1 h2⟩
      invFun := fun idx =>
        (⟨idx.val / P, (Nat.div_lt_iff_lt_mul hPPos).mpr idx.isLt⟩,
         ⟨idx.val % P, Nat.mod_lt idx.val hPPos⟩)
      left_inv := fun ⟨i, j⟩ => by
        ext
        · dsimp only
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hPPos, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
        · dsimp only
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      right_inv := fun idx => Fin.ext (by dsimp only; exact (Nat.div_add_mod' idx.val P)) }
  rw [← Equiv.sum_comp pairEquiv, Fintype.sum_prod_type]
  have hFactorInv : (((d.card * P : ℕ) : ℚ≥0))⁻¹ = (d.card : ℚ≥0)⁻¹ * (P : ℚ≥0)⁻¹ := by
    push_cast; rw [mul_inv]
  rw [hFactorInv, mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hDvd : (k (d.sample i)).card ∣ P :=
    Aurora.Prob.FinProb.period_dvd (List.mem_map.mpr ⟨i, Aurora.Proof.MBP.mem_finRange i, rfl⟩)
  have hSimpPair : ∀ j : Fin P,
      (⟨(pairEquiv (i, j)).val / P, (Nat.div_lt_iff_lt_mul hPPos).mpr (pairEquiv (i, j)).isLt⟩ :
        Fin d.card) = i ∧
      (pairEquiv (i, j)).val % P = j.val := by
    intro j
    exact ⟨congrArg Prod.fst (pairEquiv.left_inv (i, j)),
      congrArg (fun p => p.2.val) (pairEquiv.left_inv (i, j))⟩
  have hRewriteInner :
      (∑ j : Fin P,
        if (k (d.sample ⟨(pairEquiv (i, j)).val / P,
              (Nat.div_lt_iff_lt_mul hPPos).mpr (pairEquiv (i, j)).isLt⟩)).sample
              ⟨((pairEquiv (i, j)).val % P) % (k _).card, Nat.mod_lt _ (k _).cardPos⟩ = b
        then (1 : ℚ≥0) else 0) =
      ∑ j : Fin P,
        if (k (d.sample i)).sample ⟨j.val % (k (d.sample i)).card, Nat.mod_lt _ (k (d.sample i)).cardPos⟩ = b
        then (1 : ℚ≥0) else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨hFst, hSnd⟩ := hSimpPair j
    revert hSnd
    rw [hFst]
    intro hSnd
    simp only [hSnd]
  rw [hRewriteInner,
    sum_mod_draw_eq (k (d.sample i)) hPPos hDvd (fun y => if y = b then (1 : ℚ≥0) else 0),
    div_eq_inv_mul, Finset.card_filter, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

private theorem sampleDist_map_bind_eq {α β γ : Type}
    (d : Aurora.Prob.FinProb.SampleDist α)
    (k : α → Aurora.Prob.FinProb.SampleDist β) (f : β → γ) :
    (d.bind k).map f = d.bind (fun x => (k x).map f) := by
  have hAux : ∀ (P₁ P₂ : ℕ) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂), P₁ = P₂ →
      ((Aurora.Prob.FinProb.seqStep d P₁ hP₁ (fun x => (k x).draw P₁)).map Prod.snd).map f =
      (Aurora.Prob.FinProb.seqStep d P₂ hP₂ (fun x => ((k x).map f).draw P₂)).map Prod.snd := by
    rintro P _ hP₁ hP₂ rfl
    rfl
  exact hAux (d.period k) (d.period (fun x => (k x).map f))
    (Aurora.Prob.FinProb.period_pos d k)
    (Aurora.Prob.FinProb.period_pos d (fun x => (k x).map f))
    (by rw [Aurora.Prob.FinProb.SampleDist.period_def, Aurora.Prob.FinProb.SampleDist.period_def]; rfl)

/-- When the initial state coin `.inl none` and per-query coins `.inl (some t)` carry uniform
distributions and `stepPeriod` is divisible by `(H.handle st op).card` for all `(st, op)`, for every
`c : OracleComp I O α` satisfying `WithinTotalQueries q c` (`q ≤ qMax`) and every `a : α`,
`S.marginal (runBudgetedOracleComp H c) (some a) = sampleDistMass (H.evalDist c) a`. -/
theorem runBudgetedOracleComp_marginal_eq_evalDist
    {I : Type} {O : I → Type} {α : Type} [DecidableEq α]
    (H : Aurora.Prob.OwlAgility.OracleHandler I O)
    {q qMax stepPeriod bankSlots : ℕ} (hq : q ≤ qMax) (hStepPos : 0 < stepPeriod)
    (hStepDvd : ∀ (st : H.State) (op : I), (H.handle st op).card ∣ stepPeriod)
    {Bank : Fin bankSlots → Type}
    [∀ j, Fintype (Bank j)] [∀ j, DecidableEq (Bank j)]
    (S_bank : ∀ j : Fin bankSlots, FinProbSpace (Bank j))
    (c : Aurora.Prob.OwlAgility.OracleComp I O α)
    (hWithin : Aurora.Prob.OwlAgility.WithinTotalQueries q c) (a : α) :
    let _ : Nonempty (Fin H.initDist.card) := ⟨⟨0, H.initDist.cardPos⟩⟩
    let _ : Nonempty (Fin stepPeriod) := ⟨⟨0, hStepPos⟩⟩
    let S_all : ∀ s : HandlerCylinderIdx qMax bankSlots,
        FinProbSpace (HandlerCylinderCarrier H stepPeriod Bank s) := fun s =>
      match s with
      | .inl none => unifProbSpace (Fin H.initDist.card)
      | .inl (some _) => unifProbSpace (Fin stepPeriod)
      | .inr j => S_bank j
    (productProbSpace S_all).marginal (runBudgetedOracleComp H (Bank := Bank) c) (some a) =
      sampleDistMass (H.evalDist c) a := by
  intro _ _ S_all
  let S_tape := productProbSpace (fun _ : Fin qMax => unifProbSpace (Fin stepPeriod))
  -- Project cylinder `(initCoin, tape)` marginal first via `productProbSpace_subtuple_marginal`.
  have hStepInd :
      ∀ {q' : ℕ} {c' : Aurora.Prob.OwlAgility.OracleComp I O α},
        Aurora.Prob.OwlAgility.WithinTotalQueries q' c' →
        ∀ (cursor : ℕ) (_hCur : cursor + q' ≤ qMax) (st : H.State),
          S_tape.marginal
            (fun tape => (runBudgetedOracleFrom H cursor st c' tape).map Prod.snd) (some a) =
          sampleDistMass ((H.evalFrom st c').map Prod.snd) a := by
    intro q' c' hW
    induction hW with
    | pure n x =>
      intro cursor _ st
      unfold FinProbSpace.marginal FinProbSpace.eventProb sampleDistMass
      simp only [runBudgetedOracleFrom, Option.map_some, Option.some.injEq,
        Aurora.Prob.OwlAgility.OracleHandler.evalFrom,
        Aurora.Prob.FinProb.SampleDist.map, Aurora.Prob.FinProb.SampleDist.pure]
      by_cases hxa : x = a
      · subst hxa
        simp [S_tape.sum_eq_one]
        change (1 : ℚ≥0) = ((Finset.univ : Finset (Fin 1)).card : ℚ≥0)
        simp
      · simp [hxa]
    | @query n op cont hCont ih =>
      intro cursor hCur st
      have hLt : cursor < qMax := by omega
      -- Split `S_tape` at coordinate `t₀ = ⟨cursor, hLt⟩` vs remaining coordinates.
      let t₀ : Fin qMax := ⟨cursor, hLt⟩
      -- Express `S_tape.marginal` by summing over `coin : Fin stepPeriod`, while for each fixed
      -- `(st', out)` the event `{tape | tape t₀ = coin ∧ ...}` is the intersection of `{tape t₀ = coin}`
      -- and `{tape | runBudgetedOracleFrom H (cursor+1) st' (cont out) tape = some (_, a)}`, which are
      -- independent under `coordSubAlg_disjoint_indep`!
      have hDisjT : Disjoint ({t₀} : Finset (Fin qMax))
          (Finset.univ.filter fun t : Fin qMax => cursor + 1 ≤ t.val) := by
        rw [Finset.disjoint_singleton_left, Finset.mem_filter]
        rintro ⟨_, hGe⟩
        change cursor + 1 ≤ cursor at hGe
        omega
      have hIndT := coordSubAlg_disjoint_indep
        (fun _ : Fin qMax => unifProbSpace (Fin stepPeriod)) hDisjT
      have hDecompEvent :
          (Finset.univ.filter fun tape : Fin qMax → Fin stepPeriod =>
            (runBudgetedOracleFrom H cursor st (.query op cont) tape).map Prod.snd = some a) =
          (Finset.univ : Finset (Fin stepPeriod)).biUnion (fun coin =>
            (Finset.univ.filter fun tape : Fin qMax → Fin stepPeriod => tape t₀ = coin) ∩
            (Finset.univ.filter fun tape : Fin qMax → Fin stepPeriod =>
              let d := H.handle st op
              let (st', out) := d.sample ⟨coin.val % d.card, Nat.mod_lt coin.val d.cardPos⟩
              (runBudgetedOracleFrom H (cursor + 1) st' (cont out) tape).map Prod.snd = some a)) := by
        ext tape
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter,
          Finset.mem_filter]
        constructor
        · intro hOk
          refine ⟨tape t₀, rfl, ?_⟩
          simpa only [runBudgetedOracleFrom, hLt, ↓reduceDIte] using hOk
        · rintro ⟨coin, hAt, hTail⟩
          have hAt' : tape ⟨cursor, hLt⟩ = coin := hAt
          simpa only [runBudgetedOracleFrom, hLt, ↓reduceDIte, hAt'] using hTail
      have hDisjBi : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin stepPeriod)) : Set (Fin stepPeriod))
          (fun coin =>
            (Finset.univ.filter fun tape : Fin qMax → Fin stepPeriod => tape t₀ = coin) ∩
            (Finset.univ.filter fun tape : Fin qMax → Fin stepPeriod =>
              let d := H.handle st op
              let (st', out) := d.sample ⟨coin.val % d.card, Nat.mod_lt coin.val d.cardPos⟩
              (runBudgetedOracleFrom H (cursor + 1) st' (cont out) tape).map Prod.snd = some a)) := by
        intro c₁ _ c₂ _ hNe
        rw [Function.onFun, Finset.disjoint_left]
        intro tape h1 h2
        have hc1 := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).2
        have hc2 := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).2
        exact hNe (hc1.symm.trans hc2)
      change S_tape.eventProb _ = _
      rw [hDecompEvent]
      unfold FinProbSpace.eventProb
      rw [Finset.sum_biUnion hDisjBi]
      have hEachCoin : ∀ coin : Fin stepPeriod,
          S_tape.eventProb
            ((Finset.univ.filter fun tape : Fin qMax → Fin stepPeriod => tape t₀ = coin) ∩
             (Finset.univ.filter fun tape : Fin qMax → Fin stepPeriod =>
              let d := H.handle st op
              let (st', out) := d.sample ⟨coin.val % d.card, Nat.mod_lt coin.val d.cardPos⟩
              (runBudgetedOracleFrom H (cursor + 1) st' (cont out) tape).map Prod.snd = some a)) =
          (stepPeriod : ℚ≥0)⁻¹ *
            let d := H.handle st op
            let (st', out) := d.sample ⟨coin.val % d.card, Nat.mod_lt coin.val d.cardPos⟩
            sampleDistMass ((H.evalFrom st' (cont out)).map Prod.snd) a := by
        intro coin
        let d := H.handle st op
        let p := d.sample ⟨coin.val % d.card, Nat.mod_lt coin.val d.cardPos⟩
        have hMeas1 : (coordSubAlg ({t₀} : Finset (Fin qMax))).MeasurableEvent
            (Finset.univ.filter fun tape : Fin qMax → Fin stepPeriod => tape t₀ = coin) := by
          intro τ₁ τ₂ hRel
          have hEq := congrFun (of_decide_eq_true hRel) ⟨t₀, Finset.mem_singleton_self t₀⟩
          simp [hEq]
        have hMeas2 : (coordSubAlg (Finset.univ.filter fun t : Fin qMax => cursor + 1 ≤ t.val)).MeasurableEvent
            (Finset.univ.filter fun tape : Fin qMax → Fin stepPeriod =>
              (runBudgetedOracleFrom H (cursor + 1) p.1 (cont p.2) tape).map Prod.snd = some a) := by
          intro τ₁ τ₂ hRel
          have hOn := of_decide_eq_true hRel
          have hRunEq := (runBudgetedOracleFrom_withinTotalQueries H (hCont p.2) (cursor + 1) (by omega) p.1
            τ₁ τ₂ (fun t hLo _ => congrFun hOn ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hLo⟩⟩)).2
          simp [hRunEq]
        rw [hIndT _ _ hMeas1 hMeas2]
        have hCoinProb : S_tape.eventProb
            (Finset.univ.filter fun tape : Fin qMax → Fin stepPeriod => tape t₀ = coin) =
            (stepPeriod : ℚ≥0)⁻¹ := by
          let emb1 : Unit ↪ Fin qMax := ⟨fun _ => t₀, fun _ _ _ => Subsingleton.elim _ _⟩
          have hSub : S_tape.eventProb
              (Finset.univ.filter fun tape : Fin qMax → Fin stepPeriod =>
                (fun _ : Unit => tape t₀) = fun _ => coin) =
              ∏ _ : Unit, (unifProbSpace (Fin stepPeriod)).P coin :=
            productProbSpace_subtuple_marginal
              (fun _ : Fin qMax => unifProbSpace (Fin stepPeriod)) emb1 (fun _ => coin)
          have hFiltEq :
              (Finset.univ.filter fun tape : Fin qMax → Fin stepPeriod => (fun _ : Unit => tape t₀) = fun _ => coin) =
              (Finset.univ.filter fun tape : Fin qMax → Fin stepPeriod => tape t₀ = coin) := by
            ext τ; simp [funext_iff]
          rw [hFiltEq] at hSub
          simpa [unifProbSpace, unifDist] using hSub
        rw [hCoinProb]
        exact congrArg ((stepPeriod : ℚ≥0)⁻¹ * ·) (ih p.2 (cursor + 1) (by omega) p.1)
      refine (Finset.sum_congr rfl fun coin _ => hEachCoin coin).trans ?_
      rw [← Finset.mul_sum,
        sum_mod_draw_eq (H.handle st op) hStepPos (hStepDvd st op)
          (fun p => sampleDistMass ((H.evalFrom p.1 (cont p.2)).map Prod.snd) a)]
      -- Match `((H.handle st op).bind (fun p => H.evalFrom p.1 (cont p.2))).map Prod.snd`.
      have hMapBind : ∀ (d₀ : Aurora.Prob.FinProb.SampleDist (H.State × O op))
          (k₀ : H.State × O op → Aurora.Prob.FinProb.SampleDist (H.State × α)),
          sampleDistMass ((d₀.bind k₀).map Prod.snd) a =
            sampleDistMass (d₀.bind (fun p => (k₀ p).map Prod.snd)) a :=
        fun d₀ k₀ => congrArg (fun d => sampleDistMass d a) (sampleDist_map_bind_eq d₀ k₀ Prod.snd)
      rw [Aurora.Prob.OwlAgility.OracleHandler.evalFrom, hMapBind,
        sampleDistMass_bind_eq (H.handle st op) (fun p => (H.evalFrom p.1 (cont p.2)).map Prod.snd) a]
  -- Lift from `(initCoin, tape)` to the full cylinder `S = productProbSpace S_all`!
  let S := productProbSpace S_all
  let embActive : Option (Fin qMax) ↪ HandlerCylinderIdx qMax bankSlots :=
    ⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩
  let S_active := productProbSpace (fun o : Option (Fin qMax) => S_all (.inl o))
  have hProjectToActive :
      S.marginal (runBudgetedOracleComp H (Bank := Bank) c) (some a) =
      S_active.marginal
        (fun act => (runBudgetedOracleFrom H 0 (H.initDist.sample (act none)) c
          (fun t => act (some t))).map Prod.snd) (some a) := by
    unfold FinProbSpace.marginal FinProbSpace.eventProb
    let F_act : Finset (∀ o : Option (Fin qMax), HandlerCylinderCarrier H stepPeriod Bank (.inl o)) :=
      Finset.univ.filter fun act =>
        (runBudgetedOracleFrom H 0 (H.initDist.sample (act none)) c
          (fun t => act (some t))).map Prod.snd = some a
    have hPartition :
        (Finset.univ.filter fun ω : ∀ s, HandlerCylinderCarrier H stepPeriod Bank s =>
          runBudgetedOracleComp H (Bank := Bank) c ω = some a) =
        F_act.biUnion (fun act => Finset.univ.filter fun ω => (fun o => ω (.inl o)) = act) := by
      ext ω
      simp [F_act, runBudgetedOracleComp]
    have hDisjAct : Set.PairwiseDisjoint
        (↑F_act : Set (∀ o : Option (Fin qMax), HandlerCylinderCarrier H stepPeriod Bank (.inl o)))
        (fun act => Finset.univ.filter fun ω : ∀ s, HandlerCylinderCarrier H stepPeriod Bank s =>
          (fun o => ω (.inl o)) = act) := by
      intro a₁ _ a₂ _ hNe
      rw [Function.onFun, Finset.disjoint_left]
      intro ω h1 h2
      exact hNe ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hPartition, Finset.sum_biUnion hDisjAct]
    refine Finset.sum_congr rfl fun act _ => ?_
    exact productProbSpace_subtuple_marginal S_all embActive act
  rw [hProjectToActive]
  unfold FinProbSpace.marginal FinProbSpace.eventProb
  rw [Finset.sum_filter]
  let activeEquiv :
      (Fin H.initDist.card × (Fin qMax → Fin stepPeriod)) ≃
      (∀ o : Option (Fin qMax), HandlerCylinderCarrier H stepPeriod Bank (.inl o)) :=
    { toFun := fun ⟨ic, tape⟩ o =>
        match o with
        | none => ic
        | some t => tape t
      invFun := fun act => (act none, fun t => act (some t))
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun act => funext fun o => by cases o <;> rfl }
  have hActiveProd : ∀ (ic : Fin H.initDist.card) (tape : Fin qMax → Fin stepPeriod),
      S_active.P (activeEquiv (ic, tape)) = (H.initDist.card : ℚ≥0)⁻¹ * S_tape.P tape := by
    intro ic tape
    dsimp only [S_active, S_tape, productProbSpace]
    rw [Fintype.prod_option]
    congr 1
    simp [S_all, unifProbSpace, unifDist]
  rw [← Equiv.sum_comp activeEquiv, Fintype.sum_prod_type]
  have hFactorIc : ∀ ic : Fin H.initDist.card,
      (∑ tape : Fin qMax → Fin stepPeriod,
        if (runBudgetedOracleFrom H 0 (H.initDist.sample ic) c tape).map Prod.snd = some a
        then S_active.P (activeEquiv (ic, tape)) else 0) =
      (H.initDist.card : ℚ≥0)⁻¹ *
        sampleDistMass ((H.evalFrom (H.initDist.sample ic) c).map Prod.snd) a := by
    intro ic
    have hMul : ∀ tape : Fin qMax → Fin stepPeriod,
        (if (runBudgetedOracleFrom H 0 (H.initDist.sample ic) c tape).map Prod.snd = some a
         then S_active.P (activeEquiv (ic, tape)) else 0) =
        (H.initDist.card : ℚ≥0)⁻¹ *
          (if (runBudgetedOracleFrom H 0 (H.initDist.sample ic) c tape).map Prod.snd = some a
           then S_tape.P tape else 0) := by
      intro tape
      rw [hActiveProd ic tape]
      split_ifs <;> simp
    simp_rw [hMul, ← Finset.mul_sum, ← Finset.sum_filter]
    exact congrArg ((H.initDist.card : ℚ≥0)⁻¹ * ·)
      (hStepInd hWithin 0 (by omega) (H.initDist.sample ic))
  have hSumEq :
      (∑ ic : Fin H.initDist.card, ∑ tape : Fin qMax → Fin stepPeriod,
        if (runBudgetedOracleFrom H 0 (H.initDist.sample (activeEquiv (ic, tape) none)) c
              (fun t => activeEquiv (ic, tape) (some t))).map Prod.snd = some a
        then S_active.P (activeEquiv (ic, tape)) else 0) =
      (H.initDist.card : ℚ≥0)⁻¹ *
        ∑ ic : Fin H.initDist.card,
          sampleDistMass ((H.evalFrom (H.initDist.sample ic) c).map Prod.snd) a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ic _ => hFactorIc ic
  refine hSumEq.trans ?_
  have hEvalDistMap :
      sampleDistMass (H.evalDist c) a =
        sampleDistMass (H.initDist.bind (fun st => (H.evalFrom st c).map Prod.snd)) a :=
    congrArg (fun d => sampleDistMass d a)
      (sampleDist_map_bind_eq H.initDist (fun st => H.evalFrom st c) Prod.snd)
  rw [hEvalDistMap, sampleDistMass_bind_eq H.initDist (fun st => (H.evalFrom st c).map Prod.snd) a]

/-! ### 5.3 `OpeningShipped` / Multi-Round & Multi-Projection OTP HVZK via `P ∗ Q` Framing -/

/-- Across every Kripke resource `r : LilacErisRes Ω` (not only `(⊤, 0)`), when `∑ a, dX a = 1`
and `∑ b, dY b = 1`, `(X ~ dX) ∗ (Y ~ dY)` is logically equivalent (`ProbProp.Equiv`) to joint
product distribution ownership `(X, Y) ~ dX × dY` (Lilac Lemma 2.5). -/
theorem sep_hasDist_equiv_joint
    {Ω A B : Type} [Fintype Ω] [DecidableEq Ω]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (S : FinProbSpace Ω) (X : Ω → A) (Y : Ω → B)
    (dX : A → ℚ≥0) (dY : B → ℚ≥0)
    (hdX : ∑ a : A, dX a = 1) (hdY : ∑ b : B, dY b = 1) :
    ProbProp.Equiv
      (ProbProp.sep (hasDist S X dX) (hasDist S Y dY))
      (hasDist S (fun ω => (X ω, Y ω)) (fun p => dX p.1 * dY p.2)) := by
  have hSubPair : rvSubAlg (fun ω => (X ω, Y ω)) = rvSubAlg X ⊔ rvSubAlg Y := by
    ext ω₁ ω₂
    simp [rvSubAlg, Max.max, FinSubAlg.sup]
  have hJointInter : ∀ (a : A) (b : B),
      (Finset.univ.filter fun ω : Ω => (X ω, Y ω) = (a, b)) =
        (Finset.univ.filter fun ω : Ω => X ω = a) ∩
        (Finset.univ.filter fun ω : Ω => Y ω = b) := by
    intro a b; ext ω; simp
  intro r
  constructor
  · rintro ⟨r₁, r₂, r₁₂, hOp, hLe, ⟨hXSub, hXMarg⟩, ⟨hYSub, hYMarg⟩⟩
    obtain ⟨hInd, rfl⟩ := (LilacErisRes.op_eq_some_iff S).mp hOp
    refine ⟨?_, fun ⟨a, b⟩ => ?_⟩
    · rw [hSubPair]
      exact (FinSubAlg.sup_le (hXSub.trans (FinSubAlg.le_sup_left _ _))
        (hYSub.trans (FinSubAlg.le_sup_right _ _))).trans hLe.1
    · unfold FinProbSpace.marginal
      rw [hJointInter a b]
      have h1 := (rvSubAlg X).measurableEvent_mono hXSub (rvSubAlg_measurable_fiber X a)
      have h2 := (rvSubAlg Y).measurableEvent_mono hYSub (rvSubAlg_measurable_fiber Y b)
      rw [hInd _ _ h1 h2]
      change S.marginal X a * S.marginal Y b = dX a * dY b
      rw [hXMarg a, hYMarg b]
  · rintro ⟨hPairSub, hJoint⟩
    have hXMarg : ∀ a : A, S.marginal X a = dX a := by
      intro a
      have hPart : (Finset.univ.filter fun ω : Ω => X ω = a) =
          (Finset.univ : Finset B).biUnion
            (fun b => Finset.univ.filter fun ω : Ω => (X ω, Y ω) = (a, b)) := by
        ext ω; simp
      have hDisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset B) : Set B)
          (fun b => Finset.univ.filter fun ω : Ω => (X ω, Y ω) = (a, b)) := by
        intro b₁ _ b₂ _ hNe
        rw [Function.onFun, Finset.disjoint_left]
        intro ω h1 h2
        have e1 := (Prod.mk.inj (Finset.mem_filter.mp h1).2).2
        have e2 := (Prod.mk.inj (Finset.mem_filter.mp h2).2).2
        exact hNe (e1.symm.trans e2)
      unfold FinProbSpace.marginal
      rw [hPart]
      unfold FinProbSpace.eventProb
      rw [Finset.sum_biUnion hDisj]
      have hEach : ∀ b : B,
          (∑ x ∈ Finset.univ.filter (fun ω : Ω => (X ω, Y ω) = (a, b)), S.P x) = dX a * dY b :=
        fun b => hJoint (a, b)
      simp_rw [hEach, ← Finset.mul_sum, hdY, mul_one]
    have hYMarg : ∀ b : B, S.marginal Y b = dY b := by
      intro b
      have hPart : (Finset.univ.filter fun ω : Ω => Y ω = b) =
          (Finset.univ : Finset A).biUnion
            (fun a => Finset.univ.filter fun ω : Ω => (X ω, Y ω) = (a, b)) := by
        ext ω; simp
      have hDisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset A) : Set A)
          (fun a => Finset.univ.filter fun ω : Ω => (X ω, Y ω) = (a, b)) := by
        intro a₁ _ a₂ _ hNe
        rw [Function.onFun, Finset.disjoint_left]
        intro ω h1 h2
        have e1 := (Prod.mk.inj (Finset.mem_filter.mp h1).2).1
        have e2 := (Prod.mk.inj (Finset.mem_filter.mp h2).2).1
        exact hNe (e1.symm.trans e2)
      unfold FinProbSpace.marginal
      rw [hPart]
      unfold FinProbSpace.eventProb
      rw [Finset.sum_biUnion hDisj]
      have hEach : ∀ a : A,
          (∑ x ∈ Finset.univ.filter (fun ω : Ω => (X ω, Y ω) = (a, b)), S.P x) = dX a * dY b :=
        fun a => hJoint (a, b)
      simp_rw [hEach, ← Finset.sum_mul, hdX, one_mul]
    have hInd : IndepSubAlg S (rvSubAlg X) (rvSubAlg Y) := by
      rw [indepSubAlg_iff_atoms]
      intro ω₁ ω₂
      rw [rvSubAlg_atomOf X ω₁, rvSubAlg_atomOf Y ω₂, ← hJointInter (X ω₁) (Y ω₂)]
      change S.marginal (fun ω => (X ω, Y ω)) (X ω₁, Y ω₂) =
        S.marginal X (X ω₁) * S.marginal Y (Y ω₂)
      rw [hJoint (X ω₁, Y ω₂), hXMarg (X ω₁), hYMarg (Y ω₂)]
    rw [hSubPair] at hPairSub
    refine ⟨⟨rvSubAlg X, 0⟩, ⟨rvSubAlg Y, r.credit⟩, ⟨rvSubAlg X ⊔ rvSubAlg Y, r.credit⟩,
      (LilacErisRes.op_eq_some_iff S).mpr ⟨hInd, by simp⟩,
      ⟨hPairSub, le_rfl⟩, ⟨le_rfl, hXMarg⟩, ⟨le_rfl, hYMarg⟩⟩

/-- Recursive bunched assertion that `pads : List (Ω → G)` are mutually `*`-independent uniform pads. -/
def unifPadBank {Ω G : Type} [Fintype Ω] [DecidableEq Ω] [Fintype G] [DecidableEq G]
    (S : FinProbSpace Ω) : List (Ω → G) → ProbProp S
  | [] => ProbProp.emp S
  | p :: ps => ProbProp.sep (hasDist S p (unifDist G)) (unifPadBank S ps)

/-- Over any nonempty finite type `G`, `unifPadBank S (List.ofFn P)` (`P : Fin k → Ω → G`) is
logically equivalent (`ProbProp.Equiv`) to joint vector uniformity
`(fun ω i => P i ω) ~ unifDist (Fin k → G)` (`|G|^{-k}` on every `k`-tuple). -/
theorem unifPadBank_ofFn_equiv_joint_unifDist
    {Ω G : Type} [Fintype Ω] [DecidableEq Ω] [Fintype G] [Nonempty G] [DecidableEq G]
    (S : FinProbSpace Ω) :
    ∀ {k : ℕ} (P : Fin k → Ω → G),
      ProbProp.Equiv
        (unifPadBank S (List.ofFn P))
        (hasDist S (fun ω (i : Fin k) => P i ω) (unifDist (Fin k → G)))
  | 0, P => by
    intro r
    simp only [List.ofFn_zero, unifPadBank]
    constructor
    · intro _
      refine ⟨?_, fun v => ?_⟩
      · intro ω₁ ω₂ _
        apply decide_eq_true
        funext i; exact Fin.elim0 i
      · have hAll : (Finset.univ.filter fun ω : Ω => (fun i : Fin 0 => P i ω) = v) = Finset.univ := by
          ext ω
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          funext i; exact Fin.elim0 i
        unfold FinProbSpace.marginal unifDist
        rw [hAll, S.eventProb_univ, Fintype.card_fun, Fintype.card_fin, pow_zero, Nat.cast_one, inv_one]
    · intro _; trivial
  | k + 1, P => by
    have hIH := unifPadBank_ofFn_equiv_joint_unifDist S (fun i : Fin k => P i.succ)
    have hSumG : ∑ g : G, unifDist G g = 1 := (unifProbSpace G).sum_eq_one
    have hSumVec : ∑ v : Fin k → G, unifDist (Fin k → G) v = 1 :=
      (unifProbSpace (Fin k → G)).sum_eq_one
    have hPair := sep_hasDist_equiv_joint S (P 0) (fun ω (j : Fin k) => P j.succ ω)
      (unifDist G) (unifDist (Fin k → G)) hSumG hSumVec
    intro r
    rw [List.ofFn_succ, unifPadBank]
    have hStep1 :
        (ProbProp.sep (hasDist S (P 0) (unifDist G))
          (unifPadBank S (List.ofFn (fun i : Fin k => P i.succ)))).holds r ↔
        (ProbProp.sep (hasDist S (P 0) (unifDist G))
          (hasDist S (fun ω (j : Fin k) => P j.succ ω) (unifDist (Fin k → G)))).holds r := by
      constructor
      · exact ProbProp.sep_mono (fun _ h => h) (fun r' h => (hIH r').mp h) r
      · exact ProbProp.sep_mono (fun _ h => h) (fun r' h => (hIH r').mpr h) r
    rw [hStep1, hPair r]
    have hSubEq :
        rvSubAlg (fun ω => (P 0 ω, fun j : Fin k => P j.succ ω)) =
          rvSubAlg (fun ω (i : Fin (k + 1)) => P i ω) := by
      ext ω₁ ω₂
      simp only [rvSubAlg, decide_eq_decide, Prod.mk.injEq, funext_iff]
      exact ⟨fun ⟨h0, hs⟩ i => Fin.cases h0 hs i, fun h => ⟨h 0, fun j => h j.succ⟩⟩
    have hUnifProd : ∀ p : G × (Fin k → G),
        unifDist G p.1 * unifDist (Fin k → G) p.2 = unifDist (Fin (k + 1) → G) (Fin.cons p.1 p.2) := by
      intro _
      unfold unifDist
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
        pow_succ', Nat.cast_mul, mul_inv]
    simp only [hasDist, hSubEq]
    refine and_congr_right fun _ => ?_
    constructor
    · intro hM v
      have hv := hM (v 0, fun j => v j.succ)
      rw [hUnifProd (v 0, fun j => v j.succ)] at hv
      change S.marginal (fun ω => (P 0 ω, fun (j : Fin k) => P j.succ ω)) (v 0, fun (j : Fin k) => v j.succ) =
        unifDist (Fin (k + 1) → G) (Fin.cons (v 0) (Fin.tail v)) at hv
      rw [Fin.cons_self_tail] at hv
      rw [← hv]
      unfold FinProbSpace.marginal
      congr 1
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, funext_iff]
      exact ⟨fun h => ⟨h 0, fun j => h j.succ⟩, fun ⟨h0, hs⟩ i => Fin.cases h0 hs i⟩
    · intro hM p
      rw [hUnifProd p, ← hM (Fin.cons p.1 p.2)]
      unfold FinProbSpace.marginal
      congr 1
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff, funext_iff]
      exact ⟨fun ⟨h0, hs⟩ i => Fin.cases (by simpa using h0) (fun j => by simpa using hs j) i,
        fun h => ⟨by simpa using h 0, fun j => by simpa using h j.succ⟩⟩

/-- For any `R`-round witness message stream `msgs : List (Ω → G)` measurable in an assertion `W`
and an equal-or-longer bank of mutually `*`-independent uniform pads `pads : List (Ω → G)`
(`msgs.length ≤ pads.length`, preventing truncation of unmasked messages), the masked transcript
`List.zipWith (fun p m ω => p ω + m ω) pads msgs` has length `msgs.length` and forms a bank of
mutually `*`-independent uniform pads `*`-separated from `W`. -/
theorem openingShipped_multiRound_otp_hvzk
    {Ω G : Type} [Fintype Ω] [DecidableEq Ω]
    [AddGroup G] [Fintype G] [Nonempty G] [DecidableEq G]
    (S : FinProbSpace Ω) (W : ProbProp S) :
    ∀ (pads msgs : List (Ω → G)),
      msgs.length ≤ pads.length →
      (∀ m ∈ msgs, ProbProp.Entails W (ownRv S m)) →
      (List.zipWith (fun p m ω => p ω + m ω) pads msgs).length = msgs.length ∧
      ProbProp.Entails
        (ProbProp.sep (unifPadBank S pads) W)
        (ProbProp.sep (unifPadBank S (List.zipWith (fun p m ω => p ω + m ω) pads msgs)) W)
  | [], [], _, _ => ⟨rfl, fun _ h => h⟩
  | [], _ :: _, hLen, _ => by simp at hLen
  | p :: ps, [], _, _ =>
    ⟨rfl, fun r h =>
      ProbProp.sep_mono (P := unifPadBank S (p :: ps)) (P' := ProbProp.emp S)
        (Q := W) (Q' := W) (fun _ _ => trivial) (fun _ hw => hw) r h⟩
  | p :: ps, m :: ms, hLen, hOwn => by
    have hSubLen : ms.length ≤ ps.length := Nat.le_of_succ_le_succ hLen
    obtain ⟨hZipLen, hRec⟩ := openingShipped_multiRound_otp_hvzk S W ps ms hSubLen
      (fun x hx => hOwn x (.tail _ hx))
    refine ⟨by simp [hZipLen], fun r h => ?_⟩
    have h1 := (ProbProp.sep_assoc _ _ _ _).mp h
    have hOwnTail : ProbProp.Entails (ProbProp.sep (unifPadBank S ps) W) (ownRv S m) :=
      fun _ ⟨_, rW, _, hOp, hLe, _, hW⟩ =>
        (hOwn m (.head _) rW hW).trans
          ((FinSubAlg.le_sup_right _ _).trans (((LilacErisRes.op_eq_some_iff S).mp hOp).2 ▸ hLe.1))
    have h2 := lilac_otp_frame S p m _ hOwnTail r h1
    have h3 := (ProbProp.sep_comm _ _ _).mp h2
    have h4 := ProbProp.sep_mono hRec (fun _ hx => hx) r h3
    exact (ProbProp.sep_assoc _ _ _ _).mpr ((ProbProp.sep_comm _ _ _).mp h4)

/-- Given `k` mutually `∗`-independent uniform pads `pads : Fin k → Ω → G` `∗`-separated from `W`,
any `k` witness messages `msgs : Fin k → Ω → G` owned by `W`, and any witness or environment view
`V : Ω → β` owned by `W`, the joint `k`-round masked transcript `ω ↦ fun i => pads i ω + msgs i ω`
has joint uniform distribution `unifDist (Fin k → G)` `∗`-separated from `W`, and on `(⊤, 0)` its
joint distribution with `V` factors as `(|G|^k)⁻¹ * S.marginal V v`, independent of `msgs`. -/
theorem openingShipped_multiRound_otp_joint_sim
    {Ω G β : Type} [Fintype Ω] [DecidableEq Ω]
    [AddGroup G] [Fintype G] [Nonempty G] [DecidableEq G]
    [DecidableEq β]
    (S : FinProbSpace Ω) (W : ProbProp S) {k : ℕ}
    (pads msgs : Fin k → Ω → G) (V : Ω → β)
    (hOwnMsgs : ∀ i : Fin k, ProbProp.Entails W (ownRv S (msgs i)))
    (hOwnV : ProbProp.Entails W (ownRv S V)) :
    ProbProp.Entails
      (ProbProp.sep (unifPadBank S (List.ofFn pads)) W)
      (ProbProp.sep
        (hasDist S (fun ω (i : Fin k) => pads i ω + msgs i ω) (unifDist (Fin k → G))) W) ∧
    ((ProbProp.sep (unifPadBank S (List.ofFn pads)) W).holds ⟨FinSubAlg.top Ω, 0⟩ →
      ∀ (t : Fin k → G) (v : β),
        S.marginal (fun ω => (fun i => pads i ω + msgs i ω, V ω)) (t, v) =
          ((Fintype.card G : ℚ≥0) ^ k)⁻¹ * S.marginal V v) := by
  have hOwnMsgVec : ProbProp.Entails W (ownRv S (fun ω (i : Fin k) => msgs i ω)) := by
    intro r hW ω₁ ω₂ hRel
    apply decide_eq_true
    funext i
    exact of_decide_eq_true (hOwnMsgs i r hW ω₁ ω₂ hRel)
  have hEntails :
      ProbProp.Entails
        (ProbProp.sep (unifPadBank S (List.ofFn pads)) W)
        (ProbProp.sep
          (hasDist S (fun ω (i : Fin k) => pads i ω + msgs i ω) (unifDist (Fin k → G))) W) := by
    intro r h
    have hVec := ProbProp.sep_mono
      (fun r' h' => (unifPadBank_ofFn_equiv_joint_unifDist S pads r').mp h')
      (fun _ h' => h') r h
    exact lilac_otp_frame (G := Fin k → G) S
      (fun ω i => pads i ω) (fun ω i => msgs i ω) W hOwnMsgVec r hVec
  refine ⟨hEntails, fun hTop t v => ?_⟩
  obtain ⟨r₁, r₂, _, hOp, _, ⟨hTSub, hTMarg⟩, hW₂⟩ := hEntails ⟨FinSubAlg.top Ω, 0⟩ hTop
  obtain ⟨hInd, _⟩ := (LilacErisRes.op_eq_some_iff S).mp hOp
  have hVSub : rvSubAlg V ≤ r₂.subAlg := hOwnV r₂ hW₂
  have hInter :
      (Finset.univ.filter fun ω : Ω => (fun i => pads i ω + msgs i ω, V ω) = (t, v)) =
        (Finset.univ.filter fun ω : Ω => (fun i => pads i ω + msgs i ω) = t) ∩
        (Finset.univ.filter fun ω : Ω => V ω = v) := by
    ext ω; simp
  unfold FinProbSpace.marginal
  rw [hInter]
  have h1 := (rvSubAlg (fun ω i => pads i ω + msgs i ω)).measurableEvent_mono hTSub
    (rvSubAlg_measurable_fiber (fun ω i => pads i ω + msgs i ω) t)
  have h2 := (rvSubAlg V).measurableEvent_mono hVSub (rvSubAlg_measurable_fiber V v)
  rw [hInd _ _ h1 h2]
  change S.marginal (fun ω i => pads i ω + msgs i ω) t * S.marginal V v =
    ((Fintype.card G : ℚ≥0) ^ k)⁻¹ * S.marginal V v
  rw [hTMarg t]
  simp [unifDist, Fintype.card_fin]

/-- Direct weld to `Aurora.Proof.FoldCore.maskCodeword` (via `CommRingBridge.commRingOfModel`):
masking any single-slot codeword entry `cw(ω)(idx)` with an independent uniform pad `pad(ω)(idx)`
over any finite `Aurora.Proof.MBP.CommRingModel R` produces a uniform value `*`-independent
of `own cw`. -/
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

/-- Multi-projection codeword masking HVZK for an arbitrary `q`-point opening tuple
`Q : Fin q → Idx`: when the `q` pad coordinates `j ↦ pad ω (Q j)` form a `unifPadBank`
(equivalently, are jointly uniform on `Fin q → R`) `∗`-separated from `ownRv S cw`, the `q`-tuple
of opened masked evaluations `j ↦ maskCodeword C (pad ω) (cw ω) (Q j)` is jointly uniform
(`|R|^{-q}` on every `v : Fin q → R`) and `∗`-independent of `cw`, factoring on `(⊤, 0)` as
`S.marginal (openedTuple, cw) (v, w) = (|R|^q)⁻¹ * S.marginal cw w`. -/
theorem openingShipped_foldCore_multiProj_hvzk
    {Ω Idx R : Type} [Fintype Ω] [DecidableEq Ω]
    [Fintype R] [Nonempty R] [DecidableEq R]
    (C : Aurora.Proof.MBP.CommRingModel R)
    (S : FinProbSpace Ω) {q : ℕ} (Q : Fin q → Idx)
    (pad cw : Ω → Idx → R) :
    let _ : CommRing R := commRingOfModel C
    let opened : Ω → (Fin q → R) :=
      fun ω j => Aurora.Proof.FoldCore.maskCodeword C (pad ω) (cw ω) (Q j)
    ProbProp.Entails
      (ProbProp.sep (unifPadBank S (List.ofFn fun j ω => pad ω (Q j))) (ownRv S cw))
      (ProbProp.sep (hasDist S opened (unifDist (Fin q → R))) (ownRv S cw)) ∧
    (∀ [DecidableEq (Idx → R)],
      (ProbProp.sep (unifPadBank S (List.ofFn fun j ω => pad ω (Q j))) (ownRv S cw)).holds
        ⟨FinSubAlg.top Ω, 0⟩ →
      ∀ (v : Fin q → R) (w : Idx → R),
        S.marginal (fun ω => (opened ω, cw ω)) (v, w) =
          ((Fintype.card R : ℚ≥0) ^ q)⁻¹ * S.marginal cw w) := by
  intro _ opened
  have hOwnSlice : ∀ j : Fin q, ProbProp.Entails (ownRv S cw) (ownRv S (fun ω => cw ω (Q j))) := by
    intro j r hSub ω₁ ω₂ hRel
    have hCwEq : cw ω₁ = cw ω₂ := of_decide_eq_true (hSub ω₁ ω₂ hRel)
    exact decide_eq_true (congrFun hCwEq (Q j))
  have hOpenedEq : (fun ω (j : Fin q) => pad ω (Q j) + cw ω (Q j)) = opened := by
    funext ω j
    dsimp only [opened]
    unfold Aurora.Proof.FoldCore.maskCodeword
    rw [C.add_comm]
    rfl
  refine ⟨?_, fun hTop v w => ?_⟩
  · have h1 := (openingShipped_multiRound_otp_joint_sim S (ownRv S cw)
      (fun j ω => pad ω (Q j)) (fun j ω => cw ω (Q j)) (fun _ => ())
      hOwnSlice (fun _ _ _ _ _ => decide_eq_true rfl)).1
    rwa [hOpenedEq] at h1
  · have hOwnSlice' : ∀ j : Fin q, ProbProp.Entails (ownRv S cw) (ownRv S (fun ω => cw ω (Q j))) := by
      intro j r hSub ω₁ ω₂ hRel
      have hCwEq : cw ω₁ = cw ω₂ := of_decide_eq_true (hSub ω₁ ω₂ hRel)
      exact decide_eq_true (congrFun hCwEq (Q j))
    have h2 := (openingShipped_multiRound_otp_joint_sim S (ownRv S cw)
      (fun j ω => pad ω (Q j)) (fun j ω => cw ω (Q j)) cw
      hOwnSlice' (fun _ h => h)).2 hTop v w
    have hPairEq :
        (fun ω => (fun i : Fin q => pad ω (Q i) + cw ω (Q i), cw ω)) =
          (fun ω => (opened ω, cw ω)) :=
      funext fun ω => Prod.ext (congrFun hOpenedEq ω) rfl
    rwa [hPairEq] at h2

/-! ### 5.4 Concrete Non-Vacuity Witnesses & Single-Slot Alias Separation -/

/-- Non-binary finite commutative ring model on `Fin 3` ($\mathbb{F}_3$) for concrete HVZK witnesses. -/
def fin3RingModel : Aurora.Proof.MBP.CommRingModel (Fin 3) where
  zero          := ⟨0, by decide⟩
  one           := ⟨1, by decide⟩
  add a b       := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
  mul a b       := ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩
  neg a         := ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩
  add_assoc     := by decide
  add_comm      := by decide
  zero_add      := by decide
  add_zero      := by decide
  add_left_neg  := by decide
  mul_assoc     := by decide
  mul_comm      := by decide
  one_mul       := by decide
  mul_one       := by decide
  zero_mul      := by decide
  mul_zero      := by decide
  left_distrib  := by decide
  right_distrib := by decide

/-- Concrete non-vacuity and alias-separation witness on a 3-slot `Fin 3` probability space
`Ω = Fin 3 → Fin 3` (slots `0, 1` independent pads, slot `2` secret codeword choice):
1. All premises of `openingShipped_foldCore_multiProj_hvzk` hold simultaneously for opening both
   positions `Q = ![0, 1]`, yielding joint probability `(1 / 9) * S.marginal cw w` on every
   2-element opening `v : Fin 2 → Fin 3` (in particular `S.marginal opened v = 1 / 9`).
2. By contrast, an aliased pad `padAlias ω _ := ω 0` satisfies the single-slot precondition of
   `openingShipped_foldCore_maskCodeword_hvzk` at `idx = 0` and at `idx = 1` individually, yet
   opening `(0, 1)` against constant codeword `cwZero _ _ = 0` yields
   `S.marginal openedAlias ![0, 1] = 0 ≠ 1 / 9`, showing that joint multi-projection HVZK strictly
   strengthens single-slot marginal HVZK. -/
theorem openingShipped_multiProj_nonvacuity_and_alias_separation :
    let S := productProbSpace (fun _ : Fin 3 => unifProbSpace (Fin 3))
    let padGood : (Fin 3 → Fin 3) → (Fin 2 → Fin 3) := fun ω i =>
      if i.val = 0 then ω 0 else ω 1
    let cw : (Fin 3 → Fin 3) → (Fin 2 → Fin 3) := fun ω i =>
      if i.val = 0 then ω 2 else ⟨(ω 2 + 1).val % 3, Nat.mod_lt _ (by decide)⟩
    let openedGood : (Fin 3 → Fin 3) → (Fin 2 → Fin 3) :=
      fun ω j => Aurora.Proof.FoldCore.maskCodeword fin3RingModel (padGood ω) (cw ω) j
    let padAlias : (Fin 3 → Fin 3) → (Fin 2 → Fin 3) := fun ω _ => ω 0
    let cwZero : (Fin 3 → Fin 3) → (Fin 2 → Fin 3) := fun _ _ => ⟨0, by decide⟩
    let openedAlias : (Fin 3 → Fin 3) → (Fin 2 → Fin 3) :=
      fun ω j => Aurora.Proof.FoldCore.maskCodeword fin3RingModel (padAlias ω) (cwZero ω) j
    (ProbProp.sep (unifPadBank S (List.ofFn fun j ω => padGood ω j)) (ownRv S cw)).holds
      ⟨FinSubAlg.top _, 0⟩ ∧
    (∀ v : Fin 2 → Fin 3, S.marginal openedGood v = (1 : ℚ≥0) / 9) ∧
    (∀ idx : Fin 2,
      (ProbProp.sep (hasDist S (fun ω => padAlias ω idx) (unifDist (Fin 3))) (ownRv S cwZero)).holds
        ⟨FinSubAlg.top _, 0⟩) ∧
    S.marginal openedAlias (fun j : Fin 2 => if j.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩) = 0 := by
  intro S padGood cw openedGood padAlias cwZero openedAlias
  have hGoodPrem :
      (ProbProp.sep (unifPadBank S (List.ofFn fun j ω => padGood ω j)) (ownRv S cw)).holds
        ⟨FinSubAlg.top _, 0⟩ := by
    let J_pad : Finset (Fin 3) := {0, 1}
    let J_cw : Finset (Fin 3) := {2}
    have hDisj : Disjoint J_pad J_cw := by decide
    have hInd := indepSubAlg_mono S
      (show rvSubAlg (fun ω (j : Fin 2) => padGood ω j) ≤ coordSubAlg J_pad from by
        intro ω₁ ω₂ hRel
        have hOn := of_decide_eq_true hRel
        apply decide_eq_true
        funext j
        fin_cases j
        · exact congrFun hOn ⟨0, by decide⟩
        · exact congrFun hOn ⟨1, by decide⟩)
      (show rvSubAlg cw ≤ coordSubAlg J_cw from by
        intro ω₁ ω₂ hRel
        have h2 : ω₁ 2 = ω₂ 2 := congrFun (of_decide_eq_true hRel) ⟨2, by decide⟩
        apply decide_eq_true
        funext j
        dsimp only [cw]
        rw [h2])
      (coordSubAlg_disjoint_indep (fun _ : Fin 3 => unifProbSpace (Fin 3)) hDisj)
    have hPadMarg : ∀ v : Fin 2 → Fin 3,
        S.marginal (fun ω (j : Fin 2) => padGood ω j) v = unifDist (Fin 2 → Fin 3) v := by
      intro v
      let embP : Fin 2 ↪ Fin 3 :=
        ⟨fun j => if j.val = 0 then 0 else 1, fun j₁ j₂ h => by
          fin_cases j₁ <;> fin_cases j₂ <;> first | rfl | cases h⟩
      have hSub := productProbSpace_subtuple_marginal
        (fun _ : Fin 3 => unifProbSpace (Fin 3)) embP v
      have hEqFn : (fun ω (j : Fin 2) => ω (embP j)) = (fun ω (j : Fin 2) => padGood ω j) := by
        funext ω j; fin_cases j <;> rfl
      rw [← hEqFn, hSub]
      simp [unifProbSpace, unifDist]
      norm_num
    have hPadVec : (hasDist S (fun ω (j : Fin 2) => padGood ω j) (unifDist (Fin 2 → Fin 3))).holds
        ⟨rvSubAlg (fun ω (j : Fin 2) => padGood ω j), 0⟩ := ⟨le_rfl, hPadMarg⟩
    have hPadBank := (unifPadBank_ofFn_equiv_joint_unifDist S (fun j ω => padGood ω j) _).mpr hPadVec
    exact ⟨⟨rvSubAlg (fun ω (j : Fin 2) => padGood ω j), 0⟩, ⟨rvSubAlg cw, 0⟩,
      ⟨rvSubAlg (fun ω (j : Fin 2) => padGood ω j) ⊔ rvSubAlg cw, 0⟩,
      (LilacErisRes.op_eq_some_iff S).mpr ⟨hInd, by simp⟩,
      ⟨FinSubAlg.le_top _, le_rfl⟩, hPadBank, le_rfl⟩
  have hGoodPrem' :
      (ProbProp.sep (unifPadBank S (List.ofFn fun j ω => padGood ω (id j)))
        (@ownRv _ _ _ _ (fun a b => Classical.propDecidable (a = b)) S cw)).holds
        ⟨FinSubAlg.top _, 0⟩ := by
    have hDecEq : (fun a b : Fin 2 → Fin 3 => Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (Fin 2 → Fin 3)) :=
      Subsingleton.elim _ _
    rw [hDecEq]
    exact hGoodPrem
  have hMulti := (openingShipped_foldCore_multiProj_hvzk fin3RingModel S id padGood cw).1
    ⟨FinSubAlg.top _, 0⟩ hGoodPrem'
  obtain ⟨r₁, _, _, _, _, ⟨_, hOpenedMarg⟩, _⟩ := hMulti
  refine ⟨hGoodPrem, fun v => ?_, fun idx => ?_, ?_⟩
  · have hv := hOpenedMarg v
    dsimp only [unifDist] at hv
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hv
    norm_num at hv
    exact hv
  · have hBotCw : rvSubAlg cwZero = ⊥ := by
      ext ω₁ ω₂; rfl
    have hMarg0 : ∀ a : Fin 3, S.marginal (fun ω => padAlias ω idx) a = unifDist (Fin 3) a := by
      intro a
      let emb0 : Unit ↪ Fin 3 := ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩
      have hSub : S.eventProb
          (Finset.univ.filter fun ω : Fin 3 → Fin 3 => (fun _ : Unit => ω 0) = fun _ => a) =
          ∏ _ : Unit, (unifProbSpace (Fin 3)).P a :=
        productProbSpace_subtuple_marginal
          (fun _ : Fin 3 => unifProbSpace (Fin 3)) emb0 (fun _ => a)
      have hFilt :
          (Finset.univ.filter fun ω : Fin 3 → Fin 3 => (fun _ : Unit => ω 0) = fun _ => a) =
          (Finset.univ.filter fun ω : Fin 3 → Fin 3 => padAlias ω idx = a) := by
        ext ω; simp [funext_iff, padAlias]
      unfold FinProbSpace.marginal
      rw [← hFilt, hSub]
      simp [unifProbSpace, unifDist]
    exact ⟨⟨rvSubAlg (fun ω => padAlias ω idx), 0⟩, ⟨⊥, 0⟩,
      ⟨rvSubAlg (fun ω => padAlias ω idx) ⊔ ⊥, 0⟩,
      (LilacErisRes.op_eq_some_iff S).mpr ⟨indepSubAlg_bot_right S _, by simp⟩,
      ⟨FinSubAlg.le_top _, le_rfl⟩, ⟨le_rfl, hMarg0⟩, by change rvSubAlg cwZero ≤ ⊥; rw [hBotCw]⟩
  · have hEmpty :
        (Finset.univ.filter fun ω : Fin 3 → Fin 3 =>
          openedAlias ω = (fun j : Fin 2 => if j.val = 0 then (⟨0, by decide⟩ : Fin 3) else ⟨1, by decide⟩)) =
        ∅ := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hEq
      have h0 := congrFun hEq 0
      have h1 := congrFun hEq 1
      dsimp only [openedAlias, Aurora.Proof.FoldCore.maskCodeword, cwZero, padAlias] at h0 h1
      rw [h0] at h1
      exact absurd h1 (by decide)
    unfold FinProbSpace.marginal
    rw [hEmpty, S.eventProb_empty]

/-- Concrete non-vacuity witness for budgeted randomized `OracleHandler` multi-slot bank framing:
an adaptive 2-query `OracleComp Bool (fun _ => Bool) Bool` (second query branches on the first
query's randomized output) satisfying `WithinTotalQueries 2` (`q = 2 ≤ qMax = 3`) against a
randomized stateful `OracleHandler Bool (fun _ => Bool)` (`stepPeriod = 2`), establishing joint
`∗`-framing against both the unspent 3rd query slot and a 2-slot `Fin 3` OTP bank, together with
distributional agreement with `H.evalDist`. -/
theorem oracleComp_budgeted_handler_nonvacuity_witness :
    let H : Aurora.Prob.OwlAgility.OracleHandler Bool (fun _ => Bool) :=
      { State := Bool
        initDist := { card := 2, cardPos := by decide, sample := fun i => i.val == 1 }
        handle := fun st op =>
          { card := 2
            cardPos := by decide
            sample := fun c =>
              let bit := xor st (xor op (c.val == 1))
              (bit, bit) } }
    let c : Aurora.Prob.OwlAgility.OracleComp Bool (fun _ => Bool) Bool :=
      .query false (fun b₁ =>
        if b₁ then .query true (fun b₂ => .pure b₂)
        else .pure false)
    let Bank : Fin 2 → Type := fun _ => Fin 3
    let S_bank : ∀ j : Fin 2, FinProbSpace (Bank j) := fun _ => unifProbSpace (Fin 3)
    let _ : Nonempty (Fin H.initDist.card) := ⟨⟨0, H.initDist.cardPos⟩⟩
    let _ : Nonempty (Fin 2) := ⟨⟨0, by decide⟩⟩
    let S_all : ∀ s : HandlerCylinderIdx 3 2,
        FinProbSpace (HandlerCylinderCarrier H 2 Bank s) := fun s =>
      match s with
      | .inl none => unifProbSpace (Fin H.initDist.card)
      | .inl (some _) => unifProbSpace (Fin 2)
      | .inr j => S_bank j
    let S := productProbSpace S_all
    Aurora.Prob.OwlAgility.WithinTotalQueries 2 c ∧
    (∀ ω, (runBudgetedOracleComp H (qMax := 3) (stepPeriod := 2) (Bank := Bank) c ω).isSome = true) ∧
    S.marginal (runBudgetedOracleComp H (qMax := 3) (stepPeriod := 2) (Bank := Bank) c) (some true) =
      sampleDistMass (H.evalDist c) true := by
  intro H c Bank S_bank _ _ S_all S
  have hWithin : Aurora.Prob.OwlAgility.WithinTotalQueries 2 c := by
    refine .query false _ fun b₁ => ?_
    cases b₁
    · exact .pure 1 false
    · exact .query true _ fun b₂ => .pure 0 b₂
  have hFrame := oracleComp_budgeted_handler_frame_multiBank H (q := 2) (qMax := 3)
    (stepPeriod := 2) (bankSlots := 2) (by decide) c hWithin
    (unifProbSpace (Fin H.initDist.card)) (fun _ => unifProbSpace (Fin 2)) S_bank
  have hDist := runBudgetedOracleComp_marginal_eq_evalDist H (q := 2) (qMax := 3)
    (stepPeriod := 2) (bankSlots := 2) (by decide) (by decide)
    (fun _ _ => dvd_refl 2) S_bank c hWithin true
  exact ⟨hWithin, hFrame.1, hDist⟩

end AuroraSoundness
