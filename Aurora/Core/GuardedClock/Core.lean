module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prelude.Basic
public import Aurora.Core.ModesAndGrades
public import Aurora.Core.JudgeSpec.DerivDag
public import Aurora.Link.BiCTree
public import Aurora.Core.GuardedClock.Towers

public section

namespace Aurora.Core.GuardedClock

open Aurora.Core
open Aurora.Core.Judge
open Aurora.Link

/-! ## 1. Guarded Löb Induction (`guarded_lob`) & Connection to `Aurora.Core.Judge.lob_cost_necessary` -/

/-- Downward-closed step-indexed proposition (`P : Nat → Prop` with `m ≤ n → P n → P m`). -/
structure StepProp where
  holdsAt : Nat → Prop
  mono    : ∀ {m n : Nat}, m ≤ n → holdsAt n → holdsAt m

namespace StepProp

/-- Delay modality $\triangleright P$ on step-indexed propositions (`True` at `0`, `P n` at `n + 1`). -/
@[expose] def LaterProp (P : StepProp) : StepProp where
  holdsAt
    | 0     => True
    | n + 1 => P.holdsAt n
  mono {m n} hLe h := by
    cases m with
    | zero => exact True.intro
    | succ m' =>
      cases n with
      | zero => exact False.elim (Nat.not_succ_le_zero m' hLe)
      | succ n' => exact P.mono (Nat.le_of_succ_le_succ hLe) h

/-- Stepwise implication `P ⇒ Q` across all step indices. -/
@[expose] def Implies (P Q : StepProp) : Prop :=
  ∀ n : Nat, P.holdsAt n → Q.holdsAt n

/-- Global truth (`∀ n, P.holdsAt n`). -/
@[expose] def Valid (P : StepProp) : Prop :=
  ∀ n : Nat, P.holdsAt n

end StepProp

/-- **Guarded Löb Induction (`guarded_lob`):**
If `(▷P ⇒ P)` holds at every step index, then `P` holds globally at all step indices (`∀ n, P n`),
establishing `P.holdsAt 0` and `P.holdsAt (n + 1)` simultaneously without circularity. -/
theorem guarded_lob (P : StepProp) (hStep : StepProp.Implies (StepProp.LaterProp P) P) :
    StepProp.Valid P ∧ P.holdsAt 0 := by
  have hAll : ∀ n : Nat, P.holdsAt n := by
    intro n
    induction n with
    | zero => exact hStep 0 True.intro
    | succ m ih => exact hStep (m + 1) ih
  exact ⟨hAll, hAll 0⟩

/-- Canonical modal `▷` tag matching `boxTag := 10` in `Aurora.Core.Judge.lob_cost_necessary`. -/
@[expose] def guardedBoxTag : Nat := 10

/-- Step-indexed ground judgment interpretation over `Aurora.Core.Judge.GroundTerm` where
`.sym guardedBoxTag [g]` is interpreted directly by the guarded `Later` modality (`n = 0` is
trivially true, `n + 1` requires truth at `n`), while atomic `.sym 1 []` holds everywhere and
`.sym 0 []` (`atomFalse`) is uninhabited (`False`). -/
@[expose] def guardedGroundSem (step : Nat) : GroundTerm → Prop
  | .sym 1 [] => True
  | .sym 10 [g] =>
    match step with
    | 0     => True
    | n + 1 => guardedGroundSem n g
  | _ => False

theorem guardedGroundSem_mono :
    ∀ {m n : Nat}, m ≤ n → ∀ g : GroundTerm, guardedGroundSem n g → guardedGroundSem m g := by
  intro m n hLe g h
  induction n generalizing m g with
  | zero =>
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hLe
    subst hm0
    exact h
  | succ n' ih =>
    unfold guardedGroundSem at h ⊢
    split at h
    · exact True.intro
    · rename_i inner
      cases m with
      | zero => exact True.intro
      | succ m' => exact ih (Nat.le_of_succ_le_succ hLe) inner h
    · exact False.elim h

/-- Step-indexed soundness contract for `RuleSchema` tables with `lobStepCost`:
each application of `rule` shifts the required premise step index upward by `rule.lobStepCost`
(`(∀ p ∈ prems, Sem (n + rule.lobStepCost) p) → Sem n concl`). -/
@[expose] def SoundGuardedRules (Sem : Nat → GroundTerm → Prop)
    (rules : List RuleSchema) (maxTrust : ExecModel) : Prop :=
  (∀ {m n : Nat}, m ≤ n → ∀ g, Sem n g → Sem m g) ∧
  ∀ (ruleIdx : Nat) (rule : RuleSchema) (σ : List (Nat × GroundTerm))
    (premTerms : List GroundTerm) (concl : GroundTerm) (n : Nat),
    nthStep? rules ruleIdx = some rule →
    rule.minTrust.le maxTrust = true →
    instSchemaList σ rule.premises = some premTerms →
    instSchema σ rule.conclusion = some concl →
    (∀ g, g ∈ premTerms → Sem (n + rule.lobStepCost) g) →
    Sem n concl

/-- A successful check establishes the conclusion at every horizon. The rule
cost shifts the horizon of the premises, independently of checker fuel. -/
theorem guardedDeriv_sound_at_all_n (Sem : Nat → GroundTerm → Prop)
    (rules : List RuleSchema) (maxTrust : ExecModel)
    (hRules : SoundGuardedRules Sem rules maxTrust)
    (dag : List DerivStep) :
    (fuel lobBudget nodeIdx n : Nat) → {concl : GroundTerm} →
    checkDerivDag rules maxTrust dag fuel lobBudget nodeIdx = some concl →
    Sem n concl := by
  -- Universal closure absorbs each rule's particular horizon shift. Reuse
  -- the checker's structural soundness argument instead of replaying its cases.
  have closed : SoundRules (fun g => ∀ i, Sem i g) rules maxTrust := by
    intro idx rule σ ps out found trusted prems result valid i
    exact hRules.2 idx rule σ ps out i found trusted prems result
      (fun p hp => valid p hp (i + rule.lobStepCost))
  intro fuel budget node n concl checked
  exact checkDerivDag_sound (fun g => ∀ i, Sem i g) rules maxTrust closed dag
    fuel budget node checked n

/-- The original entry point now also exposes the direct conclusion. -/
theorem checkDerivDag_guarded_clock_sound (Sem : Nat → GroundTerm → Prop)
    (rules : List RuleSchema) (maxTrust : ExecModel)
    (hRules : SoundGuardedRules Sem rules maxTrust)
    (dag : List DerivStep) :
    (fuel lobBudget nodeIdx n : Nat) → {concl : GroundTerm} →
    checkDerivDag rules maxTrust dag fuel lobBudget nodeIdx = some concl →
    Sem n concl :=
  guardedDeriv_sound_at_all_n Sem rules maxTrust hRules dag

/-- Concrete rule table from `Aurora.Core.Judge.lob_cost_necessary`:
`axBoxA` (`⊢ ▷A`, `lobStepCost = 0`) and `lobElim` (`▷(?0) ⊢ ?0`, `lobStepCost = 1`). -/
@[expose] def guardedLobRuleTable : List RuleSchema :=
  [ { ruleId := 0, minTrust := .kernelOnly, lobStepCost := 0,
      premises := [], conclusion := .sym guardedBoxTag [.sym 1 []] },
    { ruleId := 1, minTrust := .kernelOnly, lobStepCost := 1,
      premises := [.sym guardedBoxTag [.mvar 0]], conclusion := .mvar 0 } ]

/-- **Direct Semantic Bridge to `Aurora.Core.Judge.lob_cost_necessary`
(`guarded_lob_explains_lob_cost_necessary`):**
1. With `lobStepCost = 1`, `guardedLobRuleTable` is **step-index sound** (`SoundGuardedRules`),
   and `Aurora.Core.Judge.lob_cost_necessary` rejects `lobBudget = 0` while accepting `lobBudget = 1`;
2. Setting `lobStepCost := 0` on `▷(?0) ⊢ ?0` **violates `SoundGuardedRules guardedGroundSem`**
   at step `n = 0` on `.sym 0 []` (`guardedGroundSem 0 (▷False) = True` whereas
   `guardedGroundSem 0 False = False`), proving `lobStepCost ≥ 1` is semantically necessary! -/
theorem guarded_lob_explains_lob_cost_necessary :
    SoundGuardedRules guardedGroundSem guardedLobRuleTable .kernelOnly ∧
    (let badZeroCostElim : RuleSchema :=
       { ruleId := 1, minTrust := .kernelOnly, lobStepCost := 0,
         premises := [.sym guardedBoxTag [.mvar 0]], conclusion := .mvar 0 }
     ¬ SoundGuardedRules guardedGroundSem [badZeroCostElim] .kernelOnly) ∧
    (checkDerivDag guardedLobRuleTable .kernelOnly
       [ { ruleIdx := 0, bindings := [], premiseNodes := [] },
         { ruleIdx := 1, bindings := [(0, .sym 1 [])], premiseNodes := [0] } ] 3 0 1 = none ∧
     checkDerivDag guardedLobRuleTable .kernelOnly
       [ { ruleIdx := 0, bindings := [], premiseNodes := [] },
         { ruleIdx := 1, bindings := [(0, .sym 1 [])], premiseNodes := [0] } ] 3 1 1 = some (.sym 1 [])) := by
  refine ⟨⟨guardedGroundSem_mono, ?_⟩, ?_, Aurora.Core.Judge.lob_cost_necessary⟩
  · intro rIdx rule σ premTerms concl n hLk _ hPrems hConcl hSemP
    cases rIdx with
    | zero =>
      unfold nthStep? guardedLobRuleTable at hLk
      injection hLk with hEq; subst hEq
      simp only [instSchema, instSchemaList] at hConcl
      injection hConcl with hc; subst concl
      cases n with
      | zero => exact True.intro
      | succ m =>
        change guardedGroundSem m (.sym 1 [])
        cases m <;> exact True.intro
    | succ k =>
      cases k with
      | zero =>
        unfold nthStep? guardedLobRuleTable at hLk
        injection hLk with hEq; subst hEq
        simp only [instSchema, instSchemaList] at hPrems hConcl
        cases h0 : lookupBinding σ 0 with
        | none => simp [h0] at hPrems
        | some g0 =>
          simp only [h0] at hPrems hConcl
          injection hPrems with hp; subst premTerms
          injection hConcl with hc; subst g0
          have boxedPremise := hSemP (.sym guardedBoxTag [concl]) (.head _)
          exact boxedPremise
      | succ _ =>
        unfold nthStep? guardedLobRuleTable at hLk
        cases hLk
  · intro badZeroCostElim hBad
    have hFalse := hBad.2 0 badZeroCostElim [(0, .sym 0 [])]
      [.sym guardedBoxTag [.sym 0 []]] (.sym 0 []) 0
      rfl rfl rfl rfl
      (fun g hg => by
        cases List.mem_singleton.mp hg
        exact True.intro)
    exact hFalse

/-! ## 2. Constructive `GPaco` Parameterized Coinduction & Fuel-Free Reactive `BiCTree` Linking -/

/-- Binary relations over `α`. -/
abbrev Rel (α : Type) : Type := α → α → Prop

namespace Rel

abbrev bot {α : Type} : Rel α := fun _ _ => False
abbrev union {α : Type} (R S : Rel α) : Rel α := fun x y => R x y ∨ S x y
abbrev le {α : Type} (R S : Rel α) : Prop := ∀ x y, R x y → S x y

theorem le_trans {α : Type} {R S T : Rel α} (h₁ : le R S) (h₂ : le S T) : le R T :=
  fun x y h => h₂ x y (h₁ x y h)

theorem le_antisymm {α : Type} {R S : Rel α} (h₁ : le R S) (h₂ : le S R) : R = S :=
  funext fun x => funext fun y => propext ⟨h₁ x y, h₂ x y⟩

theorem bot_le {α : Type} (R : Rel α) : le bot R := fun _ _ h => False.elim h

theorem sup_le {α : Type} {R S T : Rel α} (h₁ : le R T) (h₂ : le S T) : le (union R S) T :=
  fun x y h => h.elim (h₁ x y) (h₂ x y)

theorem sup_le_sup {α : Type} {R₁ R₂ S₁ S₂ : Rel α} (h₁ : le R₁ R₂) (h₂ : le S₁ S₂) :
    le (union R₁ S₁) (union R₂ S₂) :=
  fun x y h => h.elim (fun hr => Or.inl (h₁ x y hr)) (fun hs => Or.inr (h₂ x y hs))

theorem sup_bot {α : Type} (R : Rel α) : union R bot = R :=
  le_antisymm (sup_le (fun _ _ h => h) (bot_le R)) (fun _ _ h => Or.inl h)

end Rel

/-- Monotone binary relation transformer (`MonoRel α`). -/
structure MonoRel (α : Type) where
  fn   : Rel α → Rel α
  mono : ∀ {R S : Rel α}, Rel.le R S → Rel.le (fn R) (fn S)

namespace MonoRel

/-- Greatest fixed point (Knaster–Tarski union of post-fixpoints). -/
@[expose] def gfp {α : Type} (F : MonoRel α) : Rel α :=
  fun x y => ∃ R : Rel α, Rel.le R (F.fn R) ∧ R x y

theorem le_gfp {α : Type} (F : MonoRel α) {R : Rel α} (hPost : Rel.le R (F.fn R)) :
    Rel.le R F.gfp :=
  fun _ _ h => ⟨R, hPost, h⟩

theorem gfp_unfold {α : Type} (F : MonoRel α) : Rel.le F.gfp (F.fn F.gfp) :=
  fun x y ⟨_, hPost, hxy⟩ => F.mono (le_gfp F hPost) x y (hPost x y hxy)

theorem gfp_fold {α : Type} (F : MonoRel α) : Rel.le (F.fn F.gfp) F.gfp :=
  le_gfp F (F.mono (gfp_unfold F))

theorem gfp_fixed {α : Type} (F : MonoRel α) : F.gfp = F.fn F.gfp :=
  Rel.le_antisymm (gfp_unfold F) (gfp_fold F)

end MonoRel

/-- Parameterized greatest fixed point `paco F r := ν R. F (R ∪ r)` (Hur et al., POPL 2013). -/
@[expose] def paco {α : Type} (F : MonoRel α) (r : Rel α) : Rel α :=
  fun x y => ∃ R : Rel α, Rel.le R (F.fn (Rel.union R r)) ∧ R x y

abbrev upaco {α : Type} (F : MonoRel α) (r : Rel α) : Rel α :=
  Rel.union (paco F r) r

/-- Generalized parameterized coinduction `gpaco F r g := paco F (r ∪ g) ∪ r` (Zakowski et al., CPP 2020). -/
abbrev gpaco {α : Type} (F : MonoRel α) (r g : Rel α) : Rel α :=
  Rel.union (paco F (Rel.union r g)) r

abbrev gupaco {α : Type} (F : MonoRel α) (r g : Rel α) : Rel α :=
  Rel.union (gpaco F r g) g

theorem paco_mon {α : Type} (F : MonoRel α) {r s : Rel α} (hrs : Rel.le r s) :
    Rel.le (paco F r) (paco F s) :=
  fun _ _ ⟨R, hPost, hxy⟩ =>
    ⟨R, fun a b hab => F.mono (Rel.sup_le_sup (fun _ _ h => h) hrs) a b (hPost a b hab), hxy⟩

theorem paco_unfold {α : Type} (F : MonoRel α) (r : Rel α) :
    Rel.le (paco F r) (F.fn (upaco F r)) :=
  fun x y ⟨R, hPost, hxy⟩ =>
    F.mono (Rel.sup_le_sup (fun _ _ h => ⟨R, hPost, h⟩) (fun _ _ h => h)) x y (hPost x y hxy)

theorem paco_fold {α : Type} (F : MonoRel α) (r : Rel α) :
    Rel.le (F.fn (upaco F r)) (paco F r) :=
  fun _ _ hF =>
    ⟨F.fn (upaco F r),
     fun a b hab => F.mono (Rel.sup_le_sup (paco_unfold F r) (fun _ _ h => h)) a b hab, hF⟩

theorem paco_init {α : Type} (F : MonoRel α) : paco F Rel.bot = F.gfp := by
  apply Rel.le_antisymm
  · intro _ _ ⟨R, hPost, hxy⟩
    exact ⟨R, fun a b hab => by have h := hPost a b hab; rw [Rel.sup_bot] at h; exact h, hxy⟩
  · intro _ _ ⟨R, hPost, hxy⟩
    exact ⟨R, fun a b hab => by rw [Rel.sup_bot]; exact hPost a b hab, hxy⟩

theorem paco_acc_upaco {α : Type} (F : MonoRel α) (r : Rel α) :
    Rel.le (paco F (upaco F r)) (paco F r) := by
  intro x y ⟨R, hPost, hxy⟩
  refine ⟨Rel.union R (paco F r), fun a b hab => ?_, Or.inl hxy⟩
  cases hab with
  | inl hR =>
    refine F.mono (fun _ _ huv => ?_) a b (hPost a b hR)
    rcases huv with hRu | (hp | hr)
    · exact Or.inl (Or.inl hRu)
    · exact Or.inl (Or.inr hp)
    · exact Or.inr hr
  | inr hp =>
    refine F.mono (fun _ _ huv => ?_) a b (paco_unfold F r a b hp)
    rcases huv with hp' | hr
    · exact Or.inl (Or.inr hp')
    · exact Or.inr hr

theorem paco_final {α : Type} (F : MonoRel α) (r : Rel α) (hr : Rel.le r F.gfp) :
    Rel.le (paco F r) F.gfp := by
  intro x y hp
  have h1 : paco F F.gfp x y := paco_mon F hr x y hp
  rw [← paco_init F] at h1 ⊢
  exact paco_acc_upaco F Rel.bot x y (paco_mon F (fun _ _ h => Or.inl h) x y h1)

theorem gupaco_eq_upaco {α : Type} (F : MonoRel α) (r g : Rel α) :
    gupaco F r g = upaco F (Rel.union r g) := by
  apply Rel.le_antisymm
  · intro _ _ h
    rcases h with (hp | hr) | hg
    · exact Or.inl hp
    · exact Or.inr (Or.inl hr)
    · exact Or.inr (Or.inr hg)
  · intro _ _ h
    rcases h with hp | (hr | hg)
    · exact Or.inl (Or.inl hp)
    · exact Or.inl (Or.inr hr)
    · exact Or.inr hg

theorem gpaco_init {α : Type} (F : MonoRel α) : gpaco F Rel.bot Rel.bot = F.gfp := by
  change Rel.union (paco F (Rel.union Rel.bot Rel.bot)) Rel.bot = F.gfp
  rw [Rel.sup_bot, Rel.sup_bot, paco_init]

theorem gpaco_acc {α : Type} (F : MonoRel α) (r g : Rel α) :
    Rel.le (gpaco F r (gupaco F r g)) (gpaco F r g) := by
  intro x y hxy
  cases hxy with
  | inl hp =>
    left
    have hLe : Rel.le (Rel.union r (gupaco F r g)) (upaco F (Rel.union r g)) := by
      intro a b hab
      rcases hab with hr | hgu
      · exact Or.inr (Or.inl hr)
      · rw [gupaco_eq_upaco] at hgu; exact hgu
    exact paco_acc_upaco F (Rel.union r g) x y (paco_mon F hLe x y hp)
  | inr hr => exact Or.inr hr

/-- **Constructive `gpaco` Coinduction Principle (`gpaco_coind`, `0 Classical.choice`).** -/
theorem gpaco_coind {α : Type} (F : MonoRel α) (R r g : Rel α) {x y : α}
    (hPost : ∀ a b, R a b → F.fn (Rel.union R (gupaco F r g)) a b ∨ r a b)
    (hxy : R x y) : gpaco F r g x y := by
  cases hPost x y hxy with
  | inr hr => exact Or.inr hr
  | inl hFxy =>
    left
    let R' : Rel α := fun a b => R a b ∧ F.fn (Rel.union R (gupaco F r g)) a b
    refine ⟨Rel.union R' (paco F (Rel.union r g)), fun a b hab => ?_, Or.inl ⟨hxy, hFxy⟩⟩
    cases hab with
    | inl hR' =>
      refine F.mono (fun u v huv => ?_) a b hR'.2
      cases huv with
      | inl hRuv =>
        cases hPost u v hRuv with
        | inl hFuv => exact Or.inl (Or.inl ⟨hRuv, hFuv⟩)
        | inr hruv => exact Or.inr (Or.inl hruv)
      | inr hgu =>
        rw [gupaco_eq_upaco] at hgu
        cases hgu with
        | inl hp => exact Or.inl (Or.inr hp)
        | inr hrg => exact Or.inr hrg
    | inr hp =>
      refine F.mono (fun _ _ huv => ?_) a b (paco_unfold F (Rel.union r g) a b hp)
      cases huv with
      | inl hp' => exact Or.inl (Or.inr hp')
      | inr hrg => exact Or.inr hrg

theorem gpaco_final {α : Type} (F : MonoRel α) (r g : Rel α)
    (hr : Rel.le r F.gfp) (hg : Rel.le g F.gfp) :
    Rel.le (gpaco F r g) F.gfp :=
  Rel.sup_le (paco_final F (Rel.union r g) (Rel.sup_le hr hg)) hr

/-- Up-to closure compatibility `clo (F R) ≤ F (clo R)`. -/
@[expose] def Compatible {α : Type} (F : MonoRel α) (clo : Rel α → Rel α) : Prop :=
  ∀ R : Rel α, Rel.le (clo (F.fn R)) (F.fn (clo R))

theorem gfp_closed_clo {α : Type} (F : MonoRel α) (clo : Rel α → Rel α)
    (hCompat : Compatible F clo) : Rel.le (clo F.gfp) F.gfp := by
  intro x y hClo
  have hPost : Rel.le (Rel.union (clo F.gfp) F.gfp) (F.fn (Rel.union (clo F.gfp) F.gfp)) := by
    apply Rel.sup_le
    · intro a b hab
      have h1 : clo (F.fn F.gfp) a b := F.gfp_fixed ▸ hab
      exact F.mono (fun _ _ h => Or.inl h) a b (hCompat F.gfp a b h1)
    · intro a b hab
      exact F.mono (fun _ _ h => Or.inr h) a b (F.gfp_unfold a b hab)
  exact F.le_gfp hPost x y (Or.inl hClo)

end Aurora.Core.GuardedClock

end
