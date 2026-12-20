module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.DependentTyping.Confluence
public import Aurora.Core.DependentTyping.Runtime
import all Aurora.Core.ABTAndCAM.Kernel
import all Aurora.Core.ModesAndGrades

public section

namespace Aurora.Core.DependentTyping

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Judge

/-! ### Type-Former Head Preservation Under `ParStepsABT` & Canonical Type-Former Injectivities -/

theorem parSteps_univ_inv {E : GlobalEnv} {U : UnfoldSet} {l : Nat} {g : Bool} {C : ABT}
    (h : ParStepsABT E U (mkUniv l g) C) : C = mkUniv l g := by
  suffices ∀ {src C : ABT}, ParStepsABT E U src C → src = mkUniv l g → C = mkUniv l g from this h rfl
  intro src C hs
  induction hs with
  | refl _ => exact id
  | step hr _ ih =>
    intro hSrc
    subst hSrc
    cases hr with
    | congNode _ hk =>
      cases parRedKids_nil_inv hk
      exact ih rfl

theorem univ_conv_inj {E : GlobalEnv} {U : UnfoldSet} {l₁ l₂ : Nat} {g₁ g₂ : Bool}
    (h : ConvABT E U (mkUniv l₁ g₁) (mkUniv l₂ g₂)) : l₁ = l₂ ∧ g₁ = g₂ := by
  obtain ⟨C, h₁, h₂⟩ := h
  have e₁ := parSteps_univ_inv h₁
  have e₂ := parSteps_univ_inv h₂
  rw [e₁] at e₂
  injection e₂ with hOp _
  cases hOp
  exact ⟨rfl, rfl⟩

private theorem parSteps_scope1_inv {E : GlobalEnv} {U : UnfoldSet} {B C : ABT}
    (h : ParStepsABT E U (mkScope1 B) C) :
    ∃ B', C = mkScope1 B' ∧ ParStepsABT E U B B' := by
  generalize hSrc : mkScope1 B = src at h
  induction h generalizing B with
  | refl _ => exact ⟨B, hSrc.symm, .refl B⟩
  | step hr _ ih =>
    subst hSrc
    obtain ⟨B₁, rfl, hB₁⟩ := parRed_scope1_inv hr
    obtain ⟨B', rfl, hB'⟩ := ih rfl
    exact ⟨B', rfl, .step hB₁ hB'⟩

private theorem parSteps_codata2_scoped_inv {E : GlobalEnv} {U : UnfoldSet}
    {id : Nat} {A B C : ABT}
    (h : ParStepsABT E U (.node (.Codata id 2) (.cons 0 A (.cons 0 (mkScope1 B) .nil))) C) :
    ∃ id' A' B', id' = id ∧
      C = .node (.Codata id 2) (.cons 0 A' (.cons 0 (mkScope1 B') .nil)) ∧
      ParStepsABT E U A A' ∧ ParStepsABT E U B B' := by
  generalize hSrc : ABT.node (.Codata id 2) (.cons 0 A (.cons 0 (mkScope1 B) .nil)) = src at h
  induction h generalizing A B with
  | refl _ => exact ⟨id, A, B, rfl, hSrc.symm, .refl A, .refl B⟩
  | step hr _ ih =>
    subst hSrc
    cases hr with
    | congNode _ hk =>
      obtain ⟨A₁, r1, rfl, hA₁, hr1⟩ := parRedKids_cons_inv hk
      obtain ⟨sc₁, r2, rfl, hsc₁, hr2⟩ := parRedKids_cons_inv hr1
      cases parRedKids_nil_inv hr2
      obtain ⟨B₁, rfl, hB₁⟩ := parRed_scope1_inv hsc₁
      obtain ⟨_, A', B', _, hC, hAs, hBs⟩ := ih rfl
      exact ⟨id, A', B', rfl, hC, .step hA₁ hAs, .step hB₁ hBs⟩

theorem pi_conv_inj {E : GlobalEnv} {U : UnfoldSet} {q₁ q₂ : FIPGrade} {A₁ B₁ A₂ B₂ : ABT}
    (h : ConvABT E U (mkPi q₁ A₁ B₁) (mkPi q₂ A₂ B₂)) :
    q₁ = q₂ ∧ ConvABT E U A₁ A₂ ∧ ConvABT E U B₁ B₂ := by
  obtain ⟨C, h₁, h₂⟩ := h
  obtain ⟨_, A₁', B₁', _, hC₁, hA₁, hB₁⟩ := parSteps_codata2_scoped_inv h₁
  obtain ⟨_, A₂', B₂', _, hC₂, hA₂, hB₂⟩ := parSteps_codata2_scoped_inv h₂
  rw [hC₁] at hC₂
  injection hC₂ with hOp hK
  have hq : q₁ = q₂ := by
    injection hOp with hId _
    exact gradeToCode_inj (Nat.add_left_cancel hId)
  subst hq
  injection hK with _ _ hAeq hK1
  injection hK1 with _ _ hScEq _
  injection hScEq with _ hKSc
  injection hKSc with _ _ hBeq _
  subst hAeq; subst hBeq
  exact ⟨rfl, ⟨A₁', hA₁, hA₂⟩, ⟨B₁', hB₁, hB₂⟩⟩

theorem coPi_conv_inj {E : GlobalEnv} {U : UnfoldSet} {q₁ q₂ : FIPGrade} {A₁ B₁ A₂ B₂ : ABT}
    (h : ConvABT E U (mkCoPi q₁ A₁ B₁) (mkCoPi q₂ A₂ B₂)) :
    q₁ = q₂ ∧ ConvABT E U A₁ A₂ ∧ ConvABT E U B₁ B₂ := by
  obtain ⟨C, h₁, h₂⟩ := h
  obtain ⟨_, A₁', B₁', _, hC₁, hA₁, hB₁⟩ := parSteps_codata2_scoped_inv h₁
  obtain ⟨_, A₂', B₂', _, hC₂, hA₂, hB₂⟩ := parSteps_codata2_scoped_inv h₂
  rw [hC₁] at hC₂
  injection hC₂ with hOp hK
  have hq : q₁ = q₂ := by
    injection hOp with hId _
    exact gradeToCode_inj (Nat.add_left_cancel hId)
  subst hq
  injection hK with _ _ hAeq hK1
  injection hK1 with _ _ hScEq _
  injection hScEq with _ hKSc
  injection hKSc with _ _ hBeq _
  subst hAeq; subst hBeq
  exact ⟨rfl, ⟨A₁', hA₁, hA₂⟩, ⟨B₁', hB₁, hB₂⟩⟩

private theorem parSteps_sigma_inv {E : GlobalEnv} {U : UnfoldSet}
    {q : FIPGrade} {A B C : ABT}
    (h : ParStepsABT E U (mkSigma q A B) C) :
    ∃ A' B', C = mkSigma q A' B' ∧ ParStepsABT E U A A' ∧ ParStepsABT E U B B' := by
  generalize hSrc : mkSigma q A B = src at h
  induction h generalizing A B with
  | refl _ => exact ⟨A, B, hSrc.symm, .refl A, .refl B⟩
  | step hr _ ih =>
    subst hSrc
    cases hr with
    | congNode _ hk =>
      obtain ⟨A₁, r1, rfl, hA₁, hr1⟩ := parRedKids_cons_inv hk
      obtain ⟨sc₁, r2, rfl, hsc₁, hr2⟩ := parRedKids_cons_inv hr1
      cases parRedKids_nil_inv hr2
      obtain ⟨B₁, rfl, hB₁⟩ := parRed_scope1_inv hsc₁
      obtain ⟨A', B', hC, hAs, hBs⟩ := ih rfl
      exact ⟨A', B', hC, .step hA₁ hAs, .step hB₁ hBs⟩

theorem sigma_conv_inj {E : GlobalEnv} {U : UnfoldSet} {q₁ q₂ : FIPGrade} {A₁ B₁ A₂ B₂ : ABT}
    (h : ConvABT E U (mkSigma q₁ A₁ B₁) (mkSigma q₂ A₂ B₂)) :
    q₁ = q₂ ∧ ConvABT E U A₁ A₂ ∧ ConvABT E U B₁ B₂ := by
  obtain ⟨C, h₁, h₂⟩ := h
  obtain ⟨A₁', B₁', hC₁, hA₁, hB₁⟩ := parSteps_sigma_inv h₁
  obtain ⟨A₂', B₂', hC₂, hA₂, hB₂⟩ := parSteps_sigma_inv h₂
  rw [hC₁] at hC₂
  injection hC₂ with hOp hK
  have hq : q₁ = q₂ := by
    injection hOp with hId _
    exact gradeToCode_inj (Nat.add_left_cancel hId)
  subst hq
  injection hK with _ _ hAeq hK1
  injection hK1 with _ _ hScEq _
  injection hScEq with _ hKSc
  injection hKSc with _ _ hBeq _
  subst hAeq; subst hBeq
  exact ⟨rfl, ⟨A₁', hA₁, hA₂⟩, ⟨B₁', hB₁, hB₂⟩⟩

private theorem parSteps_isect_inv {E : GlobalEnv} {U : UnfoldSet} {A B C : ABT}
    (h : ParStepsABT E U (mkIsect A B) C) :
    ∃ A' B', C = mkIsect A' B' ∧ ParStepsABT E U A A' ∧ ParStepsABT E U B B' := by
  generalize hSrc : mkIsect A B = src at h
  induction h generalizing A B with
  | refl _ => exact ⟨A, B, hSrc.symm, .refl A, .refl B⟩
  | step hr _ ih =>
    subst hSrc
    cases hr with
    | congNode _ hk =>
      obtain ⟨A₁, r1, rfl, hA₁, hr1⟩ := parRedKids_cons_inv hk
      obtain ⟨sc₁, r2, rfl, hsc₁, hr2⟩ := parRedKids_cons_inv hr1
      cases parRedKids_nil_inv hr2
      obtain ⟨B₁, rfl, hB₁⟩ := parRed_scope1_inv hsc₁
      obtain ⟨A', B', hC, hAs, hBs⟩ := ih rfl
      exact ⟨A', B', hC, .step hA₁ hAs, .step hB₁ hBs⟩

theorem isect_conv_inj {E : GlobalEnv} {U : UnfoldSet} {A₁ B₁ A₂ B₂ : ABT}
    (h : ConvABT E U (mkIsect A₁ B₁) (mkIsect A₂ B₂)) :
    ConvABT E U A₁ A₂ ∧ ConvABT E U B₁ B₂ := by
  obtain ⟨C, h₁, h₂⟩ := h
  obtain ⟨A₁', B₁', hC₁, hA₁, hB₁⟩ := parSteps_isect_inv h₁
  obtain ⟨A₂', B₂', hC₂, hA₂, hB₂⟩ := parSteps_isect_inv h₂
  rw [hC₁] at hC₂
  injection hC₂ with _ hK
  injection hK with _ _ hAeq hK1
  injection hK1 with _ _ hScEq _
  injection hScEq with _ hKSc
  injection hKSc with _ _ hBeq _
  subst hAeq; subst hBeq
  exact ⟨⟨A₁', hA₁, hA₂⟩, ⟨B₁', hB₁, hB₂⟩⟩

private theorem parSteps_eq_inv {E : GlobalEnv} {U : UnfoldSet} {A u v C : ABT}
    (h : ParStepsABT E U (mkEq A u v) C) :
    ∃ A' u' v', C = mkEq A' u' v' ∧
      ParStepsABT E U A A' ∧ ParStepsABT E U u u' ∧ ParStepsABT E U v v' := by
  generalize hSrc : mkEq A u v = src at h
  induction h generalizing A u v with
  | refl _ => exact ⟨A, u, v, hSrc.symm, .refl A, .refl u, .refl v⟩
  | step hr _ ih =>
    subst hSrc
    cases hr with
    | congNode _ hk =>
      obtain ⟨A₁, r1, rfl, hA₁, hr1⟩ := parRedKids_cons_inv hk
      obtain ⟨u₁, r2, rfl, hu₁, hr2⟩ := parRedKids_cons_inv hr1
      obtain ⟨v₁, r3, rfl, hv₁, hr3⟩ := parRedKids_cons_inv hr2
      cases parRedKids_nil_inv hr3
      obtain ⟨A', u', v', hC, hAs, hus, hvs⟩ := ih rfl
      exact ⟨A', u', v', hC, .step hA₁ hAs, .step hu₁ hus, .step hv₁ hvs⟩

theorem eq_conv_inj {E : GlobalEnv} {U : UnfoldSet} {A₁ u₁ v₁ A₂ u₂ v₂ : ABT}
    (h : ConvABT E U (mkEq A₁ u₁ v₁) (mkEq A₂ u₂ v₂)) :
    ConvABT E U A₁ A₂ ∧ ConvABT E U u₁ u₂ ∧ ConvABT E U v₁ v₂ := by
  obtain ⟨C, h₁, h₂⟩ := h
  obtain ⟨A₁', u₁', v₁', hC₁, hA₁, hu₁, hv₁⟩ := parSteps_eq_inv h₁
  obtain ⟨A₂', u₂', v₂', hC₂, hA₂, hu₂, hv₂⟩ := parSteps_eq_inv h₂
  rw [hC₁] at hC₂
  injection hC₂ with _ hK
  injection hK with _ _ hAeq hK1
  injection hK1 with _ _ hueq hK2
  injection hK2 with _ _ hveq _
  subst hAeq; subst hueq; subst hveq
  exact ⟨⟨A₁', hA₁, hA₂⟩, ⟨u₁', hu₁, hu₂⟩, ⟨v₁', hv₁, hv₂⟩⟩

private theorem parSteps_sum_inv {E : GlobalEnv} {U : UnfoldSet} {A B C : ABT}
    (h : ParStepsABT E U (mkSumTy A B) C) :
    ∃ A' B', C = mkSumTy A' B' ∧ ParStepsABT E U A A' ∧ ParStepsABT E U B B' := by
  generalize hSrc : mkSumTy A B = src at h
  induction h generalizing A B with
  | refl _ => exact ⟨A, B, hSrc.symm, .refl A, .refl B⟩
  | step hr _ ih =>
    subst hSrc
    cases hr with
    | congNode _ hk =>
      obtain ⟨A₁, r1, rfl, hA₁, hr1⟩ := parRedKids_cons_inv hk
      obtain ⟨B₁, r2, rfl, hB₁, hr2⟩ := parRedKids_cons_inv hr1
      cases parRedKids_nil_inv hr2
      obtain ⟨A', B', hC, hAs, hBs⟩ := ih rfl
      exact ⟨A', B', hC, .step hA₁ hAs, .step hB₁ hBs⟩

theorem sum_conv_inj {E : GlobalEnv} {U : UnfoldSet} {A₁ B₁ A₂ B₂ : ABT}
    (h : ConvABT E U (mkSumTy A₁ B₁) (mkSumTy A₂ B₂)) :
    ConvABT E U A₁ A₂ ∧ ConvABT E U B₁ B₂ := by
  obtain ⟨C, h₁, h₂⟩ := h
  obtain ⟨A₁', B₁', hC₁, hA₁, hB₁⟩ := parSteps_sum_inv h₁
  obtain ⟨A₂', B₂', hC₂, hA₂, hB₂⟩ := parSteps_sum_inv h₂
  rw [hC₁] at hC₂
  injection hC₂ with _ hK
  injection hK with _ _ hAeq hK1
  injection hK1 with _ _ hBeq _
  subst hAeq; subst hBeq
  exact ⟨⟨A₁', hA₁, hA₂⟩, ⟨B₁', hB₁, hB₂⟩⟩

/-! ### Renaming & Substitution Closure of Empty-Env `Judge.ConvRel` (for `CertCut 0` Ring Certificates) -/

/-- Ring certificates can only be instantiated by pure words. Positive and
call-by-need cuts also require values. Both properties must survive under binders. -/
@[expose] def ConvWordSubst (σ : Nat → ABT) : Prop :=
  (∀ i, isPurePrim64Term (σ i) = true) ∧ (∀ i, isCutValue (σ i) = true)

theorem ConvWordSubst.lift {σ : Nat → ABT} (h : ConvWordSubst σ) (k : Nat) :
    ConvWordSubst (liftSubst k σ) :=
  ⟨isPurePrim64Term_liftSubst k σ h.1, isCutValue_liftSubst k σ h.2⟩

theorem convWordSubst_literal_witness : ConvWordSubst (fun _ => mkPrimLit 42) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

private theorem subst_mkPrimBin (σ : Nat → ABT) (op : BinPrim64) (a b : ABT) :
    ABT.subst σ (mkPrimBin op a b) = mkPrimBin op (ABT.subst σ a) (ABT.subst σ b) := by
  simp only [mkPrimBin, ABT.subst, substKids, liftSubst_zero]

mutual
  theorem convRelEmpty_subst (σ : Nat → ABT) (hσ : ConvWordSubst σ) {a b : ABT} :
      ConvRel (fun _ => none) (fun _ => false) a b →
      ConvRel (fun _ => none) (fun _ => false) (ABT.subst σ a) (ABT.subst σ b)
    | .refl t => .refl (ABT.subst σ t)
    | .symm h => .symm (convRelEmpty_subst σ hσ h)
    | .trans h₁ h₂ => .trans (convRelEmpty_subst σ hσ h₁) (convRelEmpty_subst σ hσ h₂)
    | .congNode op hk => .congNode op (convRelKidsEmpty_subst σ hσ hk)
    | .betaCut pol prod ty consBody hAllowed => by
      rw [subst_substAt0_comm]
      simp only [ABT.subst, substKids, liftSubst_zero]
      exact .betaCut pol _ _ _ (betaCutAllowed_subst σ hσ.2 pol prod hAllowed)
    | .deltaUnfold _ _ _ hDef _ => by cases hDef
    | .prim64Bin op w₁ w₂ => .prim64Bin op w₁ w₂
    | .prim64AddComm x y hx hy => by
      simp only [subst_mkPrimBin]
      exact .prim64AddComm _ _ (isPurePrim64Term_subst σ hσ.1 hx) (isPurePrim64Term_subst σ hσ.1 hy)
    | .prim64AddAssoc x y z hx hy hz => by
      simp only [subst_mkPrimBin]
      exact .prim64AddAssoc _ _ _ (isPurePrim64Term_subst σ hσ.1 hx)
        (isPurePrim64Term_subst σ hσ.1 hy) (isPurePrim64Term_subst σ hσ.1 hz)
    | .prim64AddZero x hx => by
      rw [subst_mkPrimBin]
      exact .prim64AddZero _ (isPurePrim64Term_subst σ hσ.1 hx)
    | .prim64MulComm x y hx hy => by
      simp only [subst_mkPrimBin]
      exact .prim64MulComm _ _ (isPurePrim64Term_subst σ hσ.1 hx) (isPurePrim64Term_subst σ hσ.1 hy)
    | .prim64MulAssoc x y z hx hy hz => by
      simp only [subst_mkPrimBin]
      exact .prim64MulAssoc _ _ _ (isPurePrim64Term_subst σ hσ.1 hx)
        (isPurePrim64Term_subst σ hσ.1 hy) (isPurePrim64Term_subst σ hσ.1 hz)
    | .prim64MulOne x hx => by
      rw [subst_mkPrimBin]
      exact .prim64MulOne _ (isPurePrim64Term_subst σ hσ.1 hx)
    | .prim64MulZero x hx => by
      rw [subst_mkPrimBin]
      exact .prim64MulZero _ (isPurePrim64Term_subst σ hσ.1 hx)
    | .prim64LeftDistrib x y z hx hy hz => by
      simp only [subst_mkPrimBin]
      exact .prim64LeftDistrib _ _ _ (isPurePrim64Term_subst σ hσ.1 hx)
        (isPurePrim64Term_subst σ hσ.1 hy) (isPurePrim64Term_subst σ hσ.1 hz)
    | .prim64SubAsAddNeg x y hx hy => by
      simp only [subst_mkPrimBin]
      exact .prim64SubAsAddNeg _ _ (isPurePrim64Term_subst σ hσ.1 hx) (isPurePrim64Term_subst σ hσ.1 hy)

  theorem convRelKidsEmpty_subst (σ : Nat → ABT) (hσ : ConvWordSubst σ)
      {ks : List Nat} {k₁ k₂ : ScopedKids ks} :
      ConvRelKids (fun _ => none) (fun _ => false) k₁ k₂ →
      ConvRelKids (fun _ => none) (fun _ => false) (substKids σ k₁) (substKids σ k₂)
    | .nil => .nil
    | .cons k hb hr =>
      .cons k (convRelEmpty_subst (liftSubst k σ) (hσ.lift k) hb)
        (convRelKidsEmpty_subst σ hσ hr)
end

/-- Renaming is the special case where all images are variables. -/
theorem convRelEmpty_rename (ξ : Nat → Nat) {a b : ABT}
    (h : ConvRel (fun _ => none) (fun _ => false) a b) :
    ConvRel (fun _ => none) (fun _ => false) (ABT.rename ξ a) (ABT.rename ξ b) := by
  have hr := convRelEmpty_subst (fun i => .bvar (ξ i)) ⟨fun _ => rfl, fun _ => rfl⟩ h
  rwa [← subst_rename ABT.bvar ξ a, ← subst_rename ABT.bvar ξ b, subst_id, subst_id] at hr

theorem convRelKidsEmpty_rename (ξ : Nat → Nat) {ks : List Nat} {k₁ k₂ : ScopedKids ks}
    (h : ConvRelKids (fun _ => none) (fun _ => false) k₁ k₂) :
    ConvRelKids (fun _ => none) (fun _ => false) (renameKids ξ k₁) (renameKids ξ k₂) := by
  have hr := convRelKidsEmpty_subst (fun i => .bvar (ξ i)) ⟨fun _ => rfl, fun _ => rfl⟩ h
  rwa [← substKids_renameKids ABT.bvar ξ k₁, ← substKids_renameKids ABT.bvar ξ k₂,
    substKids_id, substKids_id] at hr

/-! ## 5. Cumulative Universe Subtyping (`SubTypeABT`) & Intrinsic Polarized Dependent Typing (`HasType`) -/

/-- Top-level $\bar{\lambda}\mu\tilde{\mu}$ root output command `tp P` inside `ABT(KernelOp)`. -/
@[expose] def mkKCmdHalt (P : ABT) : ABT :=
  .node (.Obs 310 0) (.cons 0 P .nil)

/-- Thunked negative consumer observation type $\uparrow^{M_0}_{K^-} A^-$ inside `ABT(KernelOp)`:
The outer negative tag distinguishes a consumer observation from a producer thunk.
The inner mode shift suspends the consumer before embedding it as a pure value. Thunked consumer
observations $\hat{\alpha} : \text{mkCoThunkTy } A^-$ are pure `isSubstSafeABT = true` values in `M_0`. -/
@[expose] def mkCoThunkTy (negA : ABT) : ABT :=
  mkShift .upNeg (mkShift .upM0K negA)

/-- Thunked negative consumer observation value $\hat{\alpha} := \uparrow^{M_0}_{K^-} C$ inside `ABT(KernelOp)`. -/
@[expose] def mkCoThunk (consCoterm : ABT) : ABT :=
  mkShift .upNeg (mkShift .upM0K consCoterm)

/-- The producer β-rule cannot mistake a consumer observation for a producer. -/
theorem coThunk_ne_producer_thunk (C P : ABT) :
    mkCoThunk C ≠ mkShift .upM0K P := by
  intro eq
  cases eq

theorem erase_coThunk (C : ABT) : eraseABT (mkCoThunk C) = .rThunk (eraseABT C) := rfl

private theorem parSteps_shift_nonDown_inv {E : GlobalEnv} {U : UnfoldSet}
    {adj : ShiftAdj} (hAdj : adj ≠ .downM0K ∧ adj ≠ .downM0L) {X C : ABT}
    (h : ParStepsABT E U (mkShift adj X) C) :
    ∃ X', C = mkShift adj X' ∧ ParStepsABT E U X X' := by
  generalize hSrc : mkShift adj X = src at h
  induction h generalizing X with
  | refl _ => exact ⟨X, hSrc.symm, .refl X⟩
  | step hr _ ih =>
    subst hSrc
    cases hr with
    | congNode _ hk =>
      obtain ⟨X₁, r1, rfl, hX₁, hr1⟩ := parRedKids_cons_inv hk
      cases parRedKids_nil_inv hr1
      obtain ⟨X', hC, hXs⟩ := ih rfl
      exact ⟨X', hC, .step hX₁ hXs⟩
    | betaDownUpK _ => exact absurd rfl hAdj.1
    | betaDownUpL _ => exact absurd rfl hAdj.2

theorem shift_conv_inj {E : GlobalEnv} {U : UnfoldSet}
    {adj : ShiftAdj} (hAdj : adj ≠ .downM0K ∧ adj ≠ .downM0L) {X Y : ABT}
    (h : ConvABT E U (mkShift adj X) (mkShift adj Y)) : ConvABT E U X Y := by
  obtain ⟨C, h₁, h₂⟩ := h
  obtain ⟨X', hC₁, hXs⟩ := parSteps_shift_nonDown_inv hAdj h₁
  obtain ⟨Y', hC₂, hYs⟩ := parSteps_shift_nonDown_inv hAdj h₂
  rw [hC₁] at hC₂
  injection hC₂ with _ hK
  injection hK with _ _ hEq _
  subst hEq
  exact ⟨X', hXs, hYs⟩

theorem coThunkTy_conv_inj {E : GlobalEnv} {U : UnfoldSet} {A B : ABT}
    (h : ConvABT E U (mkCoThunkTy A) (mkCoThunkTy B)) : ConvABT E U A B :=
  shift_conv_inj ⟨by decide, by decide⟩ (shift_conv_inj ⟨by decide, by decide⟩ h)

/-- Cumulative stratified universe subtyping `SubTypeABT E U A B` on `ABT(KernelOp)`:
- `conv`: any two `ConvABT`-convertible types are subtypes;
- `univCumul`: `Univ l₁ g ≤ Univ l₂ g` whenever `l₁ ≤ l₂` (with matching `isGhostProp` flag `g`,
  preserving Ghost `Prop_G` vs runtime `Type_ℓ` separation). -/
inductive SubTypeABT (E : GlobalEnv) (U : UnfoldSet) : ABT → ABT → Prop where
  | conv {A B : ABT} (h : ConvABT E U A B) : SubTypeABT E U A B
  | univCumul {A B : ABT} {l₁ l₂ : Nat} {g : Bool}
      (hA : ConvABT E U A (mkUniv l₁ g))
      (hB : ConvABT E U B (mkUniv l₂ g))
      (hLe : l₁ ≤ l₂) :
      SubTypeABT E U A B

theorem SubTypeABT.refl {E : GlobalEnv} {U : UnfoldSet} (A : ABT) : SubTypeABT E U A A :=
  .conv (.refl A)

theorem SubTypeABT.trans {E : GlobalEnv} {U : UnfoldSet} {A B C : ABT}
    (h₁ : SubTypeABT E U A B) (h₂ : SubTypeABT E U B C) : SubTypeABT E U A C := by
  cases h₁ with
  | conv hc₁ =>
    cases h₂ with
    | conv hc₂ => exact .conv (hc₁.trans hc₂)
    | univCumul hB hC hLe => exact .univCumul (hc₁.trans hB) hC hLe
  | univCumul hA hB₁ hLe₁ =>
    cases h₂ with
    | conv hc₂ => exact .univCumul hA (hc₂.symm.trans hB₁) hLe₁
    | univCumul hB₂ hC hLe₂ =>
      obtain ⟨rfl, rfl⟩ := univ_conv_inj (hB₁.symm.trans hB₂)
      exact .univCumul hA hC (Nat.le_trans hLe₁ hLe₂)

theorem SubTypeABT.rename {E : GlobalEnv} {U : UnfoldSet} (ξ : Nat → Nat) {A B : ABT}
    (h : SubTypeABT E U A B) : SubTypeABT E U (ABT.rename ξ A) (ABT.rename ξ B) := by
  cases h with
  | conv hc => exact .conv (hc.rename ξ)
  | univCumul hA hB hLe =>
    exact .univCumul (hA.rename ξ) (hB.rename ξ) hLe

theorem SubTypeABT.subst_fixed {E : GlobalEnv} {U : UnfoldSet} (σ : Nat → ABT)
    (hSafe : ∀ i, isSubstSafeABT (σ i) = true) {A B : ABT}
    (h : SubTypeABT E U A B) : SubTypeABT E U (ABT.subst σ A) (ABT.subst σ B) := by
  cases h with
  | conv hc => exact .conv (hc.subst_fixed σ hSafe)
  | univCumul hA hB hLe =>
    exact .univCumul (hA.subst_fixed σ hSafe) (hB.subst_fixed σ hSafe) hLe

/-- Classifier for canonical non-`Univ` type heads (`Data`, `Codata`, `Isect .ty`, `Hom`, and
non-downward `Shift` type formers), none of which can ever reduce to `mkUniv l g`. -/
@[expose] def isNonUnivTypeHead : ABT → Bool
  | .node (.Data _ _) _ => true
  | .node (.Codata _ _) _ => true
  | .node (.Isect .ty) _ => true
  | .node .Hom _ => true
  | .node (.Shift .upM0K) _ => true
  | .node (.Shift .upM0L) _ => true
  | .node (.Shift .upGM0) _ => true
  | .node (.Shift .upNeg) _ => true
  | _ => false

private theorem parRed_preserves_nonUnivHead {E : GlobalEnv} {U : UnfoldSet} {A B : ABT}
    (h : ParRedABT E U A B) (hH : isNonUnivTypeHead A = true) :
    isNonUnivTypeHead B = true := by
  cases h with
  | congNode op _ =>
    cases op with
    | Isect f => cases f <;> exact hH
    | Shift adj => cases adj <;> exact hH
    | _ => exact hH
  | _ => cases hH

private theorem parSteps_preserves_nonUnivHead {E : GlobalEnv} {U : UnfoldSet} {A C : ABT}
    (h : ParStepsABT E U A C) (hH : isNonUnivTypeHead A = true) :
    isNonUnivTypeHead C = true := by
  induction h with
  | refl _ => exact hH
  | step hr _ ih => exact ih (parRed_preserves_nonUnivHead hr hH)

theorem not_conv_nonUniv_univ {E : GlobalEnv} {U : UnfoldSet} {T : ABT} {l : Nat} {g : Bool}
    (hH : isNonUnivTypeHead T = true) : ¬ ConvABT E U T (mkUniv l g) := by
  intro ⟨C, hTC, hUC⟩
  have hEq := parSteps_univ_inv hUC
  have hC := parSteps_preserves_nonUnivHead hTC hH
  rw [hEq] at hC
  cases hC

theorem subType_right_nonUniv {E : GlobalEnv} {U : UnfoldSet} {A T : ABT}
    (h : SubTypeABT E U A T) (hH : isNonUnivTypeHead T = true) : ConvABT E U A T := by
  cases h with
  | conv hc => exact hc
  | univCumul _ hB _ => exact absurd hB (not_conv_nonUniv_univ hH)

theorem subType_left_nonUniv {E : GlobalEnv} {U : UnfoldSet} {T B : ABT}
    (h : SubTypeABT E U T B) (hH : isNonUnivTypeHead T = true) : ConvABT E U T B := by
  cases h with
  | conv hc => exact hc
  | univCumul hA _ _ => exact absurd hA (not_conv_nonUniv_univ hH)

/-! ### Multi-Conclusion `K` Co-Variable Erasure View (`eraseCoVarsToZero`) -/

/-- Index-preserving view replacing classical `.coVar` entries in `Ξ` with inert `.zero`-graded
`mkUnitTy` placeholders so value-variable indices and types in `Ξ` remain 100% unshifted when
checking types or pure subterms inside multi-conclusion mode-`K` derivations. -/
@[expose] def eraseCoVarsToZero : DepCtx → DepCtx
  | [] => []
  | .valVar ty m q :: rest => .valVar ty m q :: eraseCoVarsToZero rest
  | .coVar _ :: rest => .valVar mkUnitTy .M0 .zero :: eraseCoVarsToZero rest

@[simp] theorem eraseCoVarsToZero_length (Ξ : DepCtx) :
    (eraseCoVarsToZero Ξ).length = Ξ.length := by
  induction Ξ with
  | nil => rfl
  | cons s rest ih => cases s <;> exact congrArg Nat.succ ih

theorem noCoVars_eraseCoVarsToZero (Ξ : DepCtx) : NoCoVars (eraseCoVarsToZero Ξ) := by
  induction Ξ with
  | nil => trivial
  | cons s rest ih => cases s <;> exact ih

theorem eraseCoVarsToZero_eq_self {Ξ : DepCtx} (h : NoCoVars Ξ) :
    eraseCoVarsToZero Ξ = Ξ := by
  induction Ξ with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | valVar _ _ _ => exact congrArg (_ :: ·) (ih h)
    | coVar _ => cases h

end Aurora.Core.DependentTyping

end
