module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.DependentTyping.Invariants
import all Aurora.Core.ABTAndCAM.Kernel
import all Aurora.Core.ModesAndGrades

public section

namespace Aurora.Core.DependentTyping

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Judge

/-! ### Canonical-Form Typing Inversions & Subject Reduction (`stepABT_preserves_hasType`) -/

theorem wrap_subType_target {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ₀ γ : FIPVec} {t T₁ T₀ T : ABT}
    (ht : HasType E U Ξ σ m γ₀ t T₁)
    (hSubV : SubFVec σ Ξ.length γ₀ γ)
    (hConv10 : SubTypeABT E U T₁ T₀)
    (hSubT : SubTypeABT E U T₀ T)
    (hWfT0 : ∃ l g, HasType E U Ξ .zero m (zeroFVec Ξ.length) T₀ (mkUniv l g))
    (hTWf : T₀ = T ∨ ∃ l g, HasType E U Ξ .zero m (zeroFVec Ξ.length) T (mkUniv l g)) :
    HasType E U Ξ σ m γ t T := by
  have ht1 : HasType E U Ξ σ m γ t T₁ := .subUsage ht hSubV
  rcases hTWf with rfl | ⟨l, g, hWfT⟩
  · obtain ⟨l₀, g₀, hWf0⟩ := hWfT0
    exact .subType ht1 hConv10 hWf0
  · exact .subType ht1 (hConv10.trans hSubT) hWfT

theorem pi_type_inv {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec}
    {q : FIPGrade} {A B U_ty : ABT}
    (h : HasType E U Ξ σ m γ (mkPi q A B) U_ty) :
    q ≠ .bot ∧ ∃ l₁ l₂ g,
      HasType E U Ξ .zero m (zeroFVec Ξ.length) A (mkUniv l₁ g) ∧
      HasType E U ((.valVar A m q) :: Ξ) .zero m (.zero :: zeroFVec Ξ.length) B (mkUniv l₂ g) := by
  generalize hTm : mkPi q A B = tm at h
  induction h using HasType.induct with
  | @pi _ _ _ q' A' B' l₁ l₂ g hq' hA hB =>
    have eq := hTm
    injection eq with hOp _; injection hOp with hId _
    have hqEq : q = q' := gradeToCode_inj (Nat.add_left_cancel hId)
    subst hqEq
    cases hTm
    exact ⟨hq', l₁, l₂, g, hA, hB⟩
  | @coPi _ _ _ q' _ _ _ _ _ _ _ _ =>
    injection hTm with hOp _; injection hOp with hId _
    have hlt : gradeToCode q < 6 := by cases q <;> decide
    have hlt' : gradeToCode q' < 6 := by cases q' <;> decide
    omega
  | subUsage _ _ ih => exact ih hTm
  | subType _ _ _ ih _ => exact ih hTm
  | _ => cases hTm

theorem coPi_type_inv {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec}
    {q : FIPGrade} {A B U_ty : ABT}
    (h : HasType E U Ξ σ m γ (mkCoPi q A B) U_ty) :
    q ≠ .bot ∧ ∃ l₁ l₂ g,
      HasType E U Ξ .zero m (zeroFVec Ξ.length) A (mkUniv l₁ false) ∧
      HasType E U ((.valVar (mkCoThunkTy A) m q) :: Ξ) .zero m (.zero :: zeroFVec Ξ.length) B (mkUniv l₂ g) := by
  generalize hTm : mkCoPi q A B = tm at h
  induction h using HasType.induct with
  | @coPi _ _ _ q' A' B' l₁ l₂ g hq' hA hB =>
    have eq := hTm
    injection eq with hOp _; injection hOp with hId _
    have hqEq : q = q' := gradeToCode_inj (Nat.add_left_cancel hId)
    subst hqEq
    cases hTm
    exact ⟨hq', l₁, l₂, g, hA, hB⟩
  | @pi _ _ _ q' _ _ _ _ _ _ _ _ =>
    injection hTm with hOp _; injection hOp with hId _
    have hlt : gradeToCode q < 6 := by cases q <;> decide
    have hlt' : gradeToCode q' < 6 := by cases q' <;> decide
    omega
  | subUsage _ _ ih => exact ih hTm
  | subType _ _ _ ih _ => exact ih hTm
  | _ => cases hTm

theorem isect_type_inv {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec} {A B U_ty : ABT}
    (h : HasType E U Ξ σ m γ (mkIsect A B) U_ty) :
    ∃ l₁ l₂ g,
      HasType E U Ξ .zero m (zeroFVec Ξ.length) A (mkUniv l₁ g) ∧
      HasType E U ((.valVar A m .omega) :: Ξ) .zero m (.zero :: zeroFVec Ξ.length) B (mkUniv l₂ g) := by
  generalize hTm : mkIsect A B = tm at h
  induction h using HasType.induct with
  | isect hA hB =>
    cases hTm
    exact ⟨_, _, _, hA, hB⟩
  | subUsage _ _ ih => exact ih hTm
  | subType _ _ _ ih _ => exact ih hTm
  | _ => cases hTm

theorem lam_typing_inv {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec}
    {q : FIPGrade} {A₀ body T : ABT}
    (h : HasType E U Ξ σ m γ (mkLam q A₀ body) T) :
    ∃ γ₀ d B₀ l₁ l₂ g,
      q ≠ .bot ∧
      headDemandOk σ d q = true ∧
      SubFVec σ Ξ.length γ₀ γ ∧
      SubTypeABT E U (mkPi q A₀ B₀) T ∧
      HasType E U Ξ .zero m (zeroFVec Ξ.length) A₀ (mkUniv l₁ g) ∧
      HasType E U ((.valVar A₀ m q) :: Ξ) .zero m (.zero :: zeroFVec Ξ.length) B₀ (mkUniv l₂ g) ∧
      HasType E U ((.valVar A₀ m q) :: Ξ) σ m (d :: γ₀) body B₀ ∧
      (mkPi q A₀ B₀ = T ∨ ∃ lT gT, HasType E U Ξ .zero m (zeroFVec Ξ.length) T (mkUniv lT gT)) := by
  generalize hTm : mkLam q A₀ body = tm at h
  induction h using HasType.induct with
  | @lam _ _ _ γ₀ q' d A' B₀ bd' l₁ l₂ g hq' hHead hA hB hBody =>
    have eq := hTm
    injection eq with _ hK; injection hK with _ _ hTg _
    injection hTg with hOp _; injection hOp with hId _
    have hqEq : q = q' := gradeToCode_inj (Nat.add_left_cancel hId)
    subst hqEq
    cases hTm
    exact ⟨γ₀, d, B₀, l₁, l₂, g, hq', hHead, (hasType_invariants (.lam hq' hHead hA hB hBody)).2.2.1,
           .refl _, hA, hB, hBody, Or.inl rfl⟩
  | @coLam _ _ _ _ q' _ _ _ _ _ _ _ _ _ _ _ _ =>
    injection hTm with _ hK; injection hK with _ _ hTg _
    injection hTg with hOp _; injection hOp with hId _
    have hlt : gradeToCode q < 6 := by cases q <;> decide
    have hlt' : gradeToCode q' < 6 := by cases q' <;> decide
    omega
  | subUsage _ hSub ih =>
    obtain ⟨γ₀, d, B₀, l₁, l₂, g, hq, hHd, hSub0, hSubT, hA, hB, hBd, hTWf⟩ := ih hTm
    exact ⟨γ₀, d, B₀, l₁, l₂, g, hq, hHd, subFVec_trans hSub0 hSub, hSubT, hA, hB, hBd, hTWf⟩
  | subType _ hSubT' hWfB ih _ =>
    obtain ⟨γ₀, d, B₀, l₁, l₂, g, hq, hHd, hSub0, hSubT, hA, hB, hBd, _⟩ := ih hTm
    exact ⟨γ₀, d, B₀, l₁, l₂, g, hq, hHd, hSub0, hSubT.trans hSubT', hA, hB, hBd, Or.inr ⟨_, _, hWfB⟩⟩
  | _ => cases hTm

theorem coLam_typing_inv {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec}
    {q : FIPGrade} {A₀ body T : ABT}
    (h : HasType E U Ξ σ m γ (mkCoLam q A₀ body) T) :
    ∃ γ₀ d B₀ l₁ l₂ g,
      q ≠ .bot ∧
      headDemandOk σ d q = true ∧
      SubFVec σ Ξ.length γ₀ γ ∧
      SubTypeABT E U (mkCoPi q A₀ B₀) T ∧
      HasType E U Ξ .zero m (zeroFVec Ξ.length) A₀ (mkUniv l₁ false) ∧
      HasType E U ((.valVar (mkCoThunkTy A₀) m q) :: Ξ) .zero m (.zero :: zeroFVec Ξ.length) B₀ (mkUniv l₂ g) ∧
      HasType E U ((.valVar (mkCoThunkTy A₀) m q) :: Ξ) σ m (d :: γ₀) body B₀ ∧
      (mkCoPi q A₀ B₀ = T ∨ ∃ lT gT, HasType E U Ξ .zero m (zeroFVec Ξ.length) T (mkUniv lT gT)) := by
  generalize hTm : mkCoLam q A₀ body = tm at h
  induction h using HasType.induct with
  | @coLam _ _ _ γ₀ q' d A' B₀ bd' l₁ l₂ g hq' hHead hA hB hBody =>
    have eq := hTm
    injection eq with _ hK; injection hK with _ _ hTg _
    injection hTg with hOp _; injection hOp with hId _
    have hqEq : q = q' := gradeToCode_inj (Nat.add_left_cancel hId)
    subst hqEq
    cases hTm
    exact ⟨γ₀, d, B₀, l₁, l₂, g, hq', hHead, (hasType_invariants (.coLam hq' hHead hA hB hBody)).2.2.1,
           .refl _, hA, hB, hBody, Or.inl rfl⟩
  | @lam _ _ _ _ q' _ _ _ _ _ _ _ _ _ _ _ _ =>
    injection hTm with _ hK; injection hK with _ _ hTg _
    injection hTg with hOp _; injection hOp with hId _
    have hlt : gradeToCode q < 6 := by cases q <;> decide
    have hlt' : gradeToCode q' < 6 := by cases q' <;> decide
    omega
  | subUsage _ hSub ih =>
    obtain ⟨γ₀, d, B₀, l₁, l₂, g, hq, hHd, hSub0, hSubT, hA, hB, hBd, hTWf⟩ := ih hTm
    exact ⟨γ₀, d, B₀, l₁, l₂, g, hq, hHd, subFVec_trans hSub0 hSub, hSubT, hA, hB, hBd, hTWf⟩
  | subType _ hSubT' hWfB ih _ =>
    obtain ⟨γ₀, d, B₀, l₁, l₂, g, hq, hHd, hSub0, hSubT, hA, hB, hBd, _⟩ := ih hTm
    exact ⟨γ₀, d, B₀, l₁, l₂, g, hq, hHd, hSub0, hSubT.trans hSubT', hA, hB, hBd, Or.inr ⟨_, _, hWfB⟩⟩
  | _ => cases hTm

theorem app_typing_inv {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec}
    {q : FIPGrade} {f a T : ABT}
    (h : HasType E U Ξ σ m γ (mkApp q f a) T) :
    ∃ γ₁ γ₂ A B,
      q ≠ .bot ∧
      HasType E U Ξ σ m γ₁ f (mkPi q A B) ∧
      HasType E U Ξ (argStratum σ q) m γ₂ a A ∧
      ValidFVec σ Ξ.length (scaleFVec (effUsage σ q) γ₂) ∧
      ValidFVec σ Ξ.length (addFVec γ₁ (scaleFVec (effUsage σ q) γ₂)) ∧
      SubFVec σ Ξ.length (addFVec γ₁ (scaleFVec (effUsage σ q) γ₂)) γ ∧
      SubTypeABT E U (substAt 0 a B) T ∧
      (substAt 0 a B = T ∨ ∃ l g, HasType E U Ξ .zero m (zeroFVec Ξ.length) T (mkUniv l g)) := by
  generalize hTm : mkApp q f a = tm at h
  induction h using HasType.induct with
  | @app _ _ _ γ₁ γ₂ q' A B f' a' hq' hf ha hSc hAd =>
    have eq := hTm
    injection eq with hOp _; injection hOp with hId _
    have hqEq : q = q' := gradeToCode_inj (Nat.add_left_cancel hId)
    subst hqEq
    cases hTm
    exact ⟨γ₁, γ₂, A, B, hq', hf, ha, hSc, hAd, hAd, .refl _, Or.inl rfl⟩
  | @coApp _ _ _ _ _ q' _ _ _ _ _ _ _ _ _ =>
    injection hTm with hOp _; injection hOp with hId _
    have hlt : gradeToCode q < 6 := by cases q <;> decide
    have hlt' : gradeToCode q' < 6 := by cases q' <;> decide
    omega
  | subUsage _ hSub ih =>
    obtain ⟨γ₁, γ₂, A, B, hq, hf, ha, hSc, hAd, hSub0, hSubT, hTWf⟩ := ih hTm
    exact ⟨γ₁, γ₂, A, B, hq, hf, ha, hSc, hAd, subFVec_trans hSub0 hSub, hSubT, hTWf⟩
  | subType _ hSubT' hWfB ih _ =>
    obtain ⟨γ₁, γ₂, A, B, hq, hf, ha, hSc, hAd, hSub0, hSubT, _⟩ := ih hTm
    exact ⟨γ₁, γ₂, A, B, hq, hf, ha, hSc, hAd, hSub0, hSubT.trans hSubT', Or.inr ⟨_, _, hWfB⟩⟩
  | _ => cases hTm

theorem coApp_typing_inv {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec}
    {q : FIPGrade} {f a T : ABT}
    (h : HasType E U Ξ σ m γ (mkCoApp q f a) T) :
    ∃ γ₁ γ₂ A B,
      q ≠ .bot ∧
      HasType E U Ξ σ m γ₁ f (mkCoPi q A B) ∧
      HasType E U Ξ (argStratum σ q) m γ₂ a (mkCoThunkTy A) ∧
      ValidFVec σ Ξ.length (scaleFVec (effUsage σ q) γ₂) ∧
      ValidFVec σ Ξ.length (addFVec γ₁ (scaleFVec (effUsage σ q) γ₂)) ∧
      SubFVec σ Ξ.length (addFVec γ₁ (scaleFVec (effUsage σ q) γ₂)) γ ∧
      SubTypeABT E U (substAt 0 a B) T ∧
      (substAt 0 a B = T ∨ ∃ l g, HasType E U Ξ .zero m (zeroFVec Ξ.length) T (mkUniv l g)) := by
  generalize hTm : mkCoApp q f a = tm at h
  induction h using HasType.induct with
  | @coApp _ _ _ γ₁ γ₂ q' A B f' a' hq' hf ha hSc hAd =>
    have eq := hTm
    injection eq with hOp _; injection hOp with hId _
    have hqEq : q = q' := gradeToCode_inj (Nat.add_left_cancel hId)
    subst hqEq
    cases hTm
    exact ⟨γ₁, γ₂, A, B, hq', hf, ha, hSc, hAd, hAd, .refl _, Or.inl rfl⟩
  | @app _ _ _ _ _ q' _ _ _ _ _ _ _ _ _ =>
    injection hTm with hOp _; injection hOp with hId _
    have hlt : gradeToCode q < 6 := by cases q <;> decide
    have hlt' : gradeToCode q' < 6 := by cases q' <;> decide
    omega
  | subUsage _ hSub ih =>
    obtain ⟨γ₁, γ₂, A, B, hq, hf, ha, hSc, hAd, hSub0, hSubT, hTWf⟩ := ih hTm
    exact ⟨γ₁, γ₂, A, B, hq, hf, ha, hSc, hAd, subFVec_trans hSub0 hSub, hSubT, hTWf⟩
  | subType _ hSubT' hWfB ih _ =>
    obtain ⟨γ₁, γ₂, A, B, hq, hf, ha, hSc, hAd, hSub0, hSubT, _⟩ := ih hTm
    exact ⟨γ₁, γ₂, A, B, hq, hf, ha, hSc, hAd, hSub0, hSubT.trans hSubT', Or.inr ⟨_, _, hWfB⟩⟩
  | _ => cases hTm

theorem cut_typing_inv {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec}
    {pol : SysDPolarity} {p A consBody T : ABT}
    (h : HasType E U Ξ σ m γ (mkCut pol p A consBody) T) :
    ∃ γ_p γ_c q d B l₁ l₂ g₁ g₂,
      q ≠ .bot ∧
      headDemandOk σ d q = true ∧
      HasType E U Ξ .zero m (zeroFVec Ξ.length) A (mkUniv l₁ g₁) ∧
      HasType E U ((.valVar A m q) :: Ξ) .zero m (.zero :: zeroFVec Ξ.length) B (mkUniv l₂ g₂) ∧
      HasType E U Ξ (argStratum σ q) m γ_p p A ∧
      HasType E U ((.valVar A m q) :: Ξ) σ m (d :: γ_c) consBody B ∧
      ValidFVec σ Ξ.length (scaleFVec (effUsage σ q) γ_p) ∧
      ValidFVec σ Ξ.length (addFVec (scaleFVec (effUsage σ q) γ_p) γ_c) ∧
      SubFVec σ Ξ.length (addFVec (scaleFVec (effUsage σ q) γ_p) γ_c) γ ∧
      SubTypeABT E U (substAt 0 p B) T ∧
      (substAt 0 p B = T ∨ ∃ l g, HasType E U Ξ .zero m (zeroFVec Ξ.length) T (mkUniv l g)) := by
  generalize hTm : mkCut pol p A consBody = tm at h
  induction h using HasType.induct with
  | cut hq hHd hA hB hp hC hSc hAd =>
    cases hTm
    exact ⟨_, _, _, _, _, _, _, _, _, hq, hHd, hA, hB, hp, hC, hSc, hAd, hAd, .refl _, Or.inl rfl⟩
  | subUsage _ hSub ih =>
    obtain ⟨γ_p, γ_c, q, d, B, l₁, l₂, g₁, g₂, hq, hHd, hA, hB, hp, hC, hSc, hAd, hSub0, hSubT, hTWf⟩ := ih hTm
    exact ⟨γ_p, γ_c, q, d, B, l₁, l₂, g₁, g₂, hq, hHd, hA, hB, hp, hC, hSc, hAd, subFVec_trans hSub0 hSub, hSubT, hTWf⟩
  | subType _ hSubT' hWfB ih _ =>
    obtain ⟨γ_p, γ_c, q, d, B, l₁, l₂, g₁, g₂, hq, hHd, hA, hB, hp, hC, hSc, hAd, hSub0, hSubT, _⟩ := ih hTm
    exact ⟨γ_p, γ_c, q, d, B, l₁, l₂, g₁, g₂, hq, hHd, hA, hB, hp, hC, hSc, hAd, hSub0, hSubT.trans hSubT', Or.inr ⟨_, _, hWfB⟩⟩
  | _ => cases hTm

theorem ipair_typing_inv {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec}
    {A₀ B₀ w p T : ABT}
    (h : HasType E U Ξ σ m γ (mkIPair A₀ B₀ w p) T) :
    ∃ γ₀ l₁ l₂ g,
      SubFVec σ Ξ.length γ₀ γ ∧
      SubTypeABT E U (mkIsect A₀ B₀) T ∧
      HasType E U Ξ .zero m (zeroFVec Ξ.length) A₀ (mkUniv l₁ g) ∧
      HasType E U ((.valVar A₀ m .omega) :: Ξ) .zero m (.zero :: zeroFVec Ξ.length) B₀ (mkUniv l₂ g) ∧
      HasType E U Ξ σ m γ₀ w A₀ ∧
      HasType E U Ξ σ m γ₀ p (substAt 0 w B₀) ∧
      eraseABT w = eraseABT p ∧
      (mkIsect A₀ B₀ = T ∨ ∃ lT gT, HasType E U Ξ .zero m (zeroFVec Ξ.length) T (mkUniv lT gT)) := by
  generalize hTm : mkIPair A₀ B₀ w p = tm at h
  induction h using HasType.induct with
  | isectIntro hA hB hw hp hEr =>
    cases hTm
    exact ⟨_, _, _, _, (hasType_invariants hw).2.2.1, .refl _, hA, hB, hw, hp, hEr, Or.inl rfl⟩
  | subUsage _ hSub ih =>
    obtain ⟨γ₀, l₁, l₂, g, hSub0, hSubT, hA, hB, hw, hp, hEr, hTWf⟩ := ih hTm
    exact ⟨γ₀, l₁, l₂, g, subFVec_trans hSub0 hSub, hSubT, hA, hB, hw, hp, hEr, hTWf⟩
  | subType _ hSubT' hWfB ih _ =>
    obtain ⟨γ₀, l₁, l₂, g, hSub0, hSubT, hA, hB, hw, hp, hEr, _⟩ := ih hTm
    exact ⟨γ₀, l₁, l₂, g, hSub0, hSubT.trans hSubT', hA, hB, hw, hp, hEr, Or.inr ⟨_, _, hWfB⟩⟩
  | _ => cases hTm

theorem iprojL_typing_inv {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec} {tm T : ABT}
    (h : HasType E U Ξ σ m γ (mkIProjL tm) T) :
    ∃ γ₀ A B,
      HasType E U Ξ σ m γ₀ tm (mkIsect A B) ∧
      SubFVec σ Ξ.length γ₀ γ ∧
      SubTypeABT E U A T ∧
      (A = T ∨ ∃ l g, HasType E U Ξ .zero m (zeroFVec Ξ.length) T (mkUniv l g)) := by
  generalize hTm : mkIProjL tm = u at h
  induction h using HasType.induct with
  | isectProjL hm =>
    cases hTm
    exact ⟨_, _, _, hm, (hasType_invariants hm).2.2.1, .refl _, Or.inl rfl⟩
  | subUsage _ hSub ih =>
    obtain ⟨γ₀, A, B, hm, hSub0, hSubT, hTWf⟩ := ih hTm
    exact ⟨γ₀, A, B, hm, subFVec_trans hSub0 hSub, hSubT, hTWf⟩
  | subType _ hSubT' hWfB ih _ =>
    obtain ⟨γ₀, A, B, hm, hSub0, hSubT, _⟩ := ih hTm
    exact ⟨γ₀, A, B, hm, hSub0, hSubT.trans hSubT', Or.inr ⟨_, _, hWfB⟩⟩
  | _ => cases hTm

theorem iprojR_typing_inv {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec} {tm T : ABT}
    (h : HasType E U Ξ σ m γ (mkIProjR tm) T) :
    ∃ γ₀ A B,
      HasType E U Ξ σ m γ₀ tm (mkIsect A B) ∧
      SubFVec σ Ξ.length γ₀ γ ∧
      SubTypeABT E U (substAt 0 (mkIProjL tm) B) T ∧
      (substAt 0 (mkIProjL tm) B = T ∨ ∃ l g, HasType E U Ξ .zero m (zeroFVec Ξ.length) T (mkUniv l g)) := by
  generalize hTm : mkIProjR tm = u at h
  induction h using HasType.induct with
  | isectProjR hm =>
    cases hTm
    exact ⟨_, _, _, hm, (hasType_invariants hm).2.2.1, .refl _, Or.inl rfl⟩
  | subUsage _ hSub ih =>
    obtain ⟨γ₀, A, B, hm, hSub0, hSubT, hTWf⟩ := ih hTm
    exact ⟨γ₀, A, B, hm, subFVec_trans hSub0 hSub, hSubT, hTWf⟩
  | subType _ hSubT' hWfB ih _ =>
    obtain ⟨γ₀, A, B, hm, hSub0, hSubT, _⟩ := ih hTm
    exact ⟨γ₀, A, B, hm, hSub0, hSubT.trans hSubT', Or.inr ⟨_, _, hWfB⟩⟩
  | _ => cases hTm

theorem refl_typing_inv {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec} {A₀ u₀ T : ABT}
    (h : HasType E U Ξ σ m γ (mkRefl A₀ u₀) T) :
    SubTypeABT E U (mkEq A₀ u₀ u₀) T := by
  generalize hTm : mkRefl A₀ u₀ = tm at h
  induction h using HasType.induct with
  | refl _ _ =>
    cases hTm
    exact .refl _
  | subUsage _ _ ih => exact ih hTm
  | subType _ hSubT' _ ih _ => exact (ih hTm).trans hSubT'
  | _ => cases hTm

theorem eqElim_typing_inv {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec} {scrutP M reflBr T : ABT}
    (h : HasType E U Ξ σ m γ (mkEqElim scrutP M reflBr) T) :
    ∃ γ₀ A u v l₂ g₂,
      HasType E U Ξ .zero m (zeroFVec Ξ.length) u A ∧
      HasType E U Ξ .zero m (zeroFVec Ξ.length) v A ∧
      HasType E U Ξ .zero m (zeroFVec Ξ.length) scrutP (mkEq A u v) ∧
      HasType E U ((.valVar A m .zero) :: Ξ) .zero m (.zero :: zeroFVec Ξ.length) M (mkUniv l₂ g₂) ∧
      HasType E U Ξ σ m γ₀ reflBr (substAt 0 u M) ∧
      SubFVec σ Ξ.length γ₀ γ ∧
      SubTypeABT E U (substAt 0 v M) T ∧
      (substAt 0 v M = T ∨ ∃ l g, HasType E U Ξ .zero m (zeroFVec Ξ.length) T (mkUniv l g)) := by
  generalize hTm : mkEqElim scrutP M reflBr = tm at h
  induction h using HasType.induct with
  | eqElim _ _ hu hv hP hM hR =>
    cases hTm
    exact ⟨_, _, _, _, _, _, hu, hv, hP, hM, hR, (hasType_invariants hR).2.2.1, .refl _, Or.inl rfl⟩
  | subUsage _ hSub ih =>
    obtain ⟨γ₀, A, u, v, l₂, g₂, hu, hv, hP, hM, hR, hSub0, hSubT, hTWf⟩ := ih hTm
    exact ⟨γ₀, A, u, v, l₂, g₂, hu, hv, hP, hM, hR, subFVec_trans hSub0 hSub, hSubT, hTWf⟩
  | subType _ hSubT' hWfB ih _ =>
    obtain ⟨γ₀, A, u, v, l₂, g₂, hu, hv, hP, hM, hR, hSub0, hSubT, _⟩ := ih hTm
    exact ⟨γ₀, A, u, v, l₂, g₂, hu, hv, hP, hM, hR, hSub0, hSubT.trans hSubT', Or.inr ⟨_, _, hWfB⟩⟩
  | _ => cases hTm

theorem unitElim_typing_inv {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec} {scrut M starBr T : ABT}
    (h : HasType E U Ξ σ m γ (mkUnitElim scrut M starBr) T) :
    ∃ γ_s γ_b l g,
      HasType E U ((.valVar mkUnitTy m .omega) :: Ξ) .zero m (.zero :: zeroFVec Ξ.length) M (mkUniv l g) ∧
      HasType E U Ξ σ m γ_s scrut mkUnitTy ∧
      HasType E U Ξ σ m γ_b starBr (substAt 0 mkStar M) ∧
      SubFVec σ Ξ.length (addFVec γ_s γ_b) γ ∧
      SubTypeABT E U (substAt 0 scrut M) T ∧
      (substAt 0 scrut M = T ∨ ∃ l' g', HasType E U Ξ .zero m (zeroFVec Ξ.length) T (mkUniv l' g')) := by
  generalize hTm : mkUnitElim scrut M starBr = tm at h
  induction h using HasType.induct with
  | unitElim _ hM hS hBr hAd =>
    cases hTm
    exact ⟨_, _, _, _, hM, hS, hBr, hAd, .refl _, Or.inl rfl⟩
  | subUsage _ hSub ih =>
    obtain ⟨γ_s, γ_b, l, g, hM, hS, hBr, hSub0, hSubT, hTWf⟩ := ih hTm
    exact ⟨γ_s, γ_b, l, g, hM, hS, hBr, subFVec_trans hSub0 hSub, hSubT, hTWf⟩
  | subType _ hSubT' hWfB ih _ =>
    obtain ⟨γ_s, γ_b, l, g, hM, hS, hBr, hSub0, hSubT, _⟩ := ih hTm
    exact ⟨γ_s, γ_b, l, g, hM, hS, hBr, hSub0, hSubT.trans hSubT', Or.inr ⟨_, _, hWfB⟩⟩
  | _ => cases hTm

theorem star_zero_subFVec {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec} {T : ABT}
    (h : HasType E U Ξ σ m γ mkStar T) : SubFVec σ Ξ.length (zeroFVec Ξ.length) γ := by
  generalize hTm : mkStar = tm at h
  induction h using HasType.induct with
  | star _ _ => exact validFVec_zeroFVec _ _
  | boolVal _ _ b => cases b <;> cases hTm
  | subUsage _ hSub ih => exact subFVec_trans (ih hTm) hSub
  | subType _ _ _ ih _ => exact ih hTm
  | _ => first | cases hTm | (injection hTm with hop _; injection hop with _ hArity; cases hArity)

theorem boolVal_zero_subFVec {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec} {b : Bool} {T : ABT}
    (h : HasType E U Ξ σ m γ (mkBool b) T) : SubFVec σ Ξ.length (zeroFVec Ξ.length) γ := by
  generalize hTm : mkBool b = tm at h
  induction h using HasType.induct with
  | boolVal _ _ _ => exact validFVec_zeroFVec _ _
  | star | natZero => cases b <;> cases hTm
  | subUsage _ hSub ih => exact subFVec_trans (ih hTm) hSub
  | subType _ _ _ ih _ => exact ih hTm
  | _ => first | cases hTm | (injection hTm with hop _; injection hop with _ hArity; cases hArity)

theorem primLit_zero_subFVec {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec} {w : UInt64} {T : ABT}
    (h : HasType E U Ξ σ m γ (mkPrimLit w) T) : SubFVec σ Ξ.length (zeroFVec Ξ.length) γ := by
  generalize hTm : mkPrimLit w = tm at h
  induction h using HasType.induct with
  | primLit _ _ _ => exact validFVec_zeroFVec _ _
  | subUsage _ hSub ih => exact subFVec_trans (ih hTm) hSub
  | subType _ _ _ ih _ => exact ih hTm
  | _ => cases hTm

theorem subFVec_add_zero_eliminator {σ : Stratum} {n : Nat} {γ_s γ_b γ : FIPVec}
    (hZ : SubFVec σ n (zeroFVec n) γ_s)
    (hValB : ValidFVec σ n γ_b)
    (hSub : SubFVec σ n (addFVec γ_s γ_b) γ) :
    SubFVec σ n γ_b γ := by
  have hLb : γ_b.length = n := (subFVec_lengths hValB).1
  have hEq : addFVec (zeroFVec n) γ_b = γ_b := addFVec_zero_left n hLb
  have hMono := subFVec_add_mono hZ hValB (subFVec_valid_ends hSub).1
  rw [hEq] at hMono
  exact subFVec_trans hMono hSub

theorem boolElim_typing_inv {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec}
    {pol : SysDPolarity} {scrut M tBr fBr T : ABT}
    (h : HasType E U Ξ σ m γ (mkBoolElim pol scrut M tBr fBr) T) :
    ∃ γ_s γ_br l g,
      ((∃ C, M = ABT.rename (· + 1) C ∧ HasType E U Ξ .zero m (zeroFVec Ξ.length) C (mkUniv l g)) ∨
       (m.capabilities.allowsDepElim = true ∧
        HasType E U ((.valVar mkBoolTy m .omega) :: Ξ) .zero m (.zero :: zeroFVec Ξ.length) M (mkUniv l g))) ∧
      HasType E U Ξ σ m γ_s scrut mkBoolTy ∧
      HasType E U Ξ σ m γ_br tBr (substAt 0 (mkBool true) M) ∧
      HasType E U Ξ σ m γ_br fBr (substAt 0 (mkBool false) M) ∧
      ValidFVec σ Ξ.length (addFVec γ_s γ_br) ∧
      SubFVec σ Ξ.length (addFVec γ_s γ_br) γ ∧
      SubTypeABT E U (substAt 0 scrut M) T ∧
      (substAt 0 scrut M = T ∨ ∃ l' g', HasType E U Ξ .zero m (zeroFVec Ξ.length) T (mkUniv l' g')) := by
  generalize hTm : mkBoolElim pol scrut M tBr fBr = tm at h
  induction h using HasType.induct with
  | @boolIf _ _ _ _ _ _ _ C _ _ l g hC hS hT hF hAd =>
    cases hTm
    refine ⟨_, _, l, g, Or.inl ⟨C, rfl, hC⟩, hS, ?_, ?_, hAd, hAd, ?_, ?_⟩
    · rw [substAt0_rename1]; exact hT
    · rw [substAt0_rename1]; exact hF
    · rw [substAt0_rename1]; exact .refl C
    · rw [substAt0_rename1]; exact Or.inl rfl
  | boolElim hDep hM hS hT hF hAd =>
    cases hTm
    exact ⟨_, _, _, _, Or.inr ⟨hDep, hM⟩, hS, hT, hF, hAd, hAd, .refl _, Or.inl rfl⟩
  | subUsage _ hSub ih =>
    obtain ⟨γ_s, γ_br, l, g, hKind, hS, hT, hF, hAd, hSub0, hSubT, hTWf⟩ := ih hTm
    exact ⟨γ_s, γ_br, l, g, hKind, hS, hT, hF, hAd, subFVec_trans hSub0 hSub, hSubT, hTWf⟩
  | subType _ hSubT' hWfB ih _ =>
    obtain ⟨γ_s, γ_br, l, g, hKind, hS, hT, hF, hAd, hSub0, hSubT, _⟩ := ih hTm
    exact ⟨γ_s, γ_br, l, g, hKind, hS, hT, hF, hAd, hSub0, hSubT.trans hSubT', Or.inr ⟨_, _, hWfB⟩⟩
  | _ => cases hTm

theorem inl_typing_inv {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec} {A₀ B₀ a T : ABT}
    (h : HasType E U Ξ σ m γ (mkInl A₀ B₀ a) T) :
    ∃ γ₀, SubFVec σ Ξ.length γ₀ γ ∧ SubTypeABT E U (mkSumTy A₀ B₀) T ∧
      HasType E U Ξ σ m γ₀ a A₀ := by
  generalize hTm : mkInl A₀ B₀ a = tm at h
  induction h using HasType.induct with
  | inl _ _ ha =>
    cases hTm
    exact ⟨_, (hasType_invariants ha).2.2.1, .refl _, ha⟩
  | subUsage _ hSub ih =>
    obtain ⟨γ₀, hSub0, hSubT, ha⟩ := ih hTm
    exact ⟨γ₀, subFVec_trans hSub0 hSub, hSubT, ha⟩
  | subType _ hSubT' _ ih _ =>
    obtain ⟨γ₀, hSub0, hSubT, ha⟩ := ih hTm
    exact ⟨γ₀, hSub0, hSubT.trans hSubT', ha⟩
  | _ => first | cases hTm | (injection hTm with hop _; injection hop with _ hArity; cases hArity)

theorem inr_typing_inv {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec} {A₀ B₀ b T : ABT}
    (h : HasType E U Ξ σ m γ (mkInr A₀ B₀ b) T) :
    ∃ γ₀, SubFVec σ Ξ.length γ₀ γ ∧ SubTypeABT E U (mkSumTy A₀ B₀) T ∧
      HasType E U Ξ σ m γ₀ b B₀ := by
  generalize hTm : mkInr A₀ B₀ b = tm at h
  induction h using HasType.induct with
  | inr _ _ hb =>
    cases hTm
    exact ⟨_, (hasType_invariants hb).2.2.1, .refl _, hb⟩
  | subUsage _ hSub ih =>
    obtain ⟨γ₀, hSub0, hSubT, hb⟩ := ih hTm
    exact ⟨γ₀, subFVec_trans hSub0 hSub, hSubT, hb⟩
  | subType _ hSubT' _ ih _ =>
    obtain ⟨γ₀, hSub0, hSubT, hb⟩ := ih hTm
    exact ⟨γ₀, hSub0, hSubT.trans hSubT', hb⟩
  | _ => first | cases hTm | (injection hTm with hop _; injection hop with _ hArity; cases hArity)

theorem sumElim_typing_inv {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec}
    {pol : SysDPolarity} {scrut M lBr rBr T : ABT}
    (h : HasType E U Ξ σ m γ (mkSumElim pol scrut M lBr rBr) T) :
    ∃ γ_s γ_br d_l d_r A B l₁ l₂ l₃ g₁ g₂,
      headDemandOk σ d_l .lin = true ∧
      headDemandOk σ d_r .lin = true ∧
      HasType E U Ξ .zero m (zeroFVec Ξ.length) A (mkUniv l₁ g₁) ∧
      HasType E U Ξ .zero m (zeroFVec Ξ.length) B (mkUniv l₂ g₁) ∧
      HasType E U ((.valVar (mkSumTy A B) m .lin) :: Ξ) .zero m (.zero :: zeroFVec Ξ.length) M (mkUniv l₃ g₂) ∧
      HasType E U Ξ σ m γ_s scrut (mkSumTy A B) ∧
      HasType E U ((.valVar A m .lin) :: Ξ) σ m (d_l :: γ_br) lBr (inlMotiveABT A B M) ∧
      HasType E U ((.valVar B m .lin) :: Ξ) σ m (d_r :: γ_br) rBr (inrMotiveABT A B M) ∧
      ValidFVec σ Ξ.length (addFVec γ_s γ_br) ∧
      SubFVec σ Ξ.length (addFVec γ_s γ_br) γ ∧
      SubTypeABT E U (substAt 0 scrut M) T ∧
      (substAt 0 scrut M = T ∨ ∃ l g, HasType E U Ξ .zero m (zeroFVec Ξ.length) T (mkUniv l g)) := by
  generalize hTm : mkSumElim pol scrut M lBr rBr = tm at h
  induction h using HasType.induct with
  | sumElim _ hHl hHr hA hB hM hS hL hR hAd =>
    cases hTm
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, hHl, hHr, hA, hB, hM, hS, hL, hR, hAd, hAd, .refl _, Or.inl rfl⟩
  | subUsage _ hSub ih =>
    obtain ⟨γ_s, γ_br, d_l, d_r, A, B, l₁, l₂, l₃, g₁, g₂, hHl, hHr, hA, hB, hM, hS, hL, hR, hAd, hSub0, hSubT, hTWf⟩ := ih hTm
    exact ⟨γ_s, γ_br, d_l, d_r, A, B, l₁, l₂, l₃, g₁, g₂, hHl, hHr, hA, hB, hM, hS, hL, hR, hAd, subFVec_trans hSub0 hSub, hSubT, hTWf⟩
  | subType _ hSubT' hWfB ih _ =>
    obtain ⟨γ_s, γ_br, d_l, d_r, A, B, l₁, l₂, l₃, g₁, g₂, hHl, hHr, hA, hB, hM, hS, hL, hR, hAd, hSub0, hSubT, _⟩ := ih hTm
    exact ⟨γ_s, γ_br, d_l, d_r, A, B, l₁, l₂, l₃, g₁, g₂, hHl, hHr, hA, hB, hM, hS, hL, hR, hAd, hSub0, hSubT.trans hSubT', Or.inr ⟨_, _, hWfB⟩⟩
  | _ => cases hTm

theorem pair_typing_inv {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec}
    {q : FIPGrade} {A₀ B₀ a b T : ABT}
    (h : HasType E U Ξ σ m γ (mkPair q A₀ B₀ a b) T) :
    ∃ γ₁ γ₂,
      q ≠ .bot ∧
      HasType E U Ξ (argStratum σ q) m γ₁ a A₀ ∧
      HasType E U Ξ σ m γ₂ b (substAt 0 a B₀) ∧
      ValidFVec σ Ξ.length (scaleFVec (effUsage σ q) γ₁) ∧
      ValidFVec σ Ξ.length (addFVec (scaleFVec (effUsage σ q) γ₁) γ₂) ∧
      SubFVec σ Ξ.length (addFVec (scaleFVec (effUsage σ q) γ₁) γ₂) γ ∧
      SubTypeABT E U (mkSigma q A₀ B₀) T := by
  generalize hTm : mkPair q A₀ B₀ a b = tm at h
  induction h using HasType.induct with
  | @pair _ _ _ γ₁ γ₂ q' _ _ _ _ _ _ _ hq' _ _ ha hb hSc hAd =>
    have eq := hTm
    injection eq with hOp _; injection hOp with hId _
    have hqEq : q = q' := gradeToCode_inj (Nat.add_left_cancel hId)
    subst hqEq
    cases hTm
    exact ⟨γ₁, γ₂, hq', ha, hb, hSc, hAd, hAd, .refl _⟩
  | subUsage _ hSub ih =>
    obtain ⟨γ₁, γ₂, hq, ha, hb, hSc, hAd, hSub0, hSubT⟩ := ih hTm
    exact ⟨γ₁, γ₂, hq, ha, hb, hSc, hAd, subFVec_trans hSub0 hSub, hSubT⟩
  | subType _ hSubT' _ ih _ =>
    obtain ⟨γ₁, γ₂, hq, ha, hb, hSc, hAd, hSub0, hSubT⟩ := ih hTm
    exact ⟨γ₁, γ₂, hq, ha, hb, hSc, hAd, hSub0, hSubT.trans hSubT'⟩
  | _ => first | cases hTm | (injection hTm with hop _; injection hop with _ hArity; cases hArity)

theorem letPair_typing_inv {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec}
    {pol : SysDPolarity} {scrut M body T : ABT}
    (h : HasType E U Ξ σ m γ (mkLetPair pol scrut M body) T) :
    ∃ γ_s γ_b q d_a d_b A B l₁ l₂ l₃ g₁ g₂,
      q ≠ .bot ∧
      headDemandOk σ d_a q = true ∧
      headDemandOk σ d_b .lin = true ∧
      HasType E U Ξ .zero m (zeroFVec Ξ.length) A (mkUniv l₁ g₁) ∧
      HasType E U ((.valVar A m q) :: Ξ) .zero m (.zero :: zeroFVec Ξ.length) B (mkUniv l₂ g₁) ∧
      HasType E U ((.valVar (mkSigma q A B) m .lin) :: Ξ) .zero m (.zero :: zeroFVec Ξ.length) M (mkUniv l₃ g₂) ∧
      HasType E U Ξ σ m γ_s scrut (mkSigma q A B) ∧
      HasType E U ((.valVar B m .lin) :: (.valVar A m q) :: Ξ) σ m (d_b :: d_a :: γ_b) body (pairMotiveABT q A B M) ∧
      ValidFVec σ Ξ.length (addFVec γ_s γ_b) ∧
      SubFVec σ Ξ.length (addFVec γ_s γ_b) γ ∧
      SubTypeABT E U (substAt 0 scrut M) T ∧
      (substAt 0 scrut M = T ∨ ∃ l g, HasType E U Ξ .zero m (zeroFVec Ξ.length) T (mkUniv l g)) := by
  generalize hTm : mkLetPair pol scrut M body = tm at h
  induction h using HasType.induct with
  | letPair _ hq hHa hHb hA hB hM hS hBd hAd =>
    cases hTm
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, hq, hHa, hHb, hA, hB, hM, hS, hBd, hAd, hAd, .refl _, Or.inl rfl⟩
  | subUsage _ hSub ih =>
    obtain ⟨γ_s, γ_b, q, d_a, d_b, A, B, l₁, l₂, l₃, g₁, g₂, hq, hHa, hHb, hA, hB, hM, hS, hBd, hAd, hSub0, hSubT, hTWf⟩ := ih hTm
    exact ⟨γ_s, γ_b, q, d_a, d_b, A, B, l₁, l₂, l₃, g₁, g₂, hq, hHa, hHb, hA, hB, hM, hS, hBd, hAd, subFVec_trans hSub0 hSub, hSubT, hTWf⟩
  | subType _ hSubT' hWfB ih _ =>
    obtain ⟨γ_s, γ_b, q, d_a, d_b, A, B, l₁, l₂, l₃, g₁, g₂, hq, hHa, hHb, hA, hB, hM, hS, hBd, hAd, hSub0, hSubT, _⟩ := ih hTm
    exact ⟨γ_s, γ_b, q, d_a, d_b, A, B, l₁, l₂, l₃, g₁, g₂, hq, hHa, hHb, hA, hB, hM, hS, hBd, hAd, hSub0, hSubT.trans hSubT', Or.inr ⟨_, _, hWfB⟩⟩
  | _ => cases hTm

theorem primBin_typing_inv {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec}
    {op : BinPrim64} {a b T : ABT}
    (h : HasType E U Ξ σ m γ (mkPrimBin op a b) T) :
    ∃ γ₁ γ₂,
      HasType E U Ξ σ m γ₁ a mkWord64Ty ∧
      HasType E U Ξ σ m γ₂ b mkWord64Ty ∧
      ValidFVec σ Ξ.length (addFVec γ₁ γ₂) ∧
      SubFVec σ Ξ.length (addFVec γ₁ γ₂) γ ∧
      SubTypeABT E U mkWord64Ty T ∧
      (mkWord64Ty = T ∨ ∃ l g, HasType E U Ξ .zero m (zeroFVec Ξ.length) T (mkUniv l g)) := by
  generalize hTm : mkPrimBin op a b = tm at h
  induction h using HasType.induct with
  | primBin _ ha hb hAd =>
    cases hTm
    exact ⟨_, _, ha, hb, hAd, hAd, .refl _, Or.inl rfl⟩
  | subUsage _ hSub ih =>
    obtain ⟨γ₁, γ₂, ha, hb, hAd, hSub0, hSubT, hTWf⟩ := ih hTm
    exact ⟨γ₁, γ₂, ha, hb, hAd, subFVec_trans hSub0 hSub, hSubT, hTWf⟩
  | subType _ hSubT' hWfB ih _ =>
    obtain ⟨γ₁, γ₂, ha, hb, hAd, hSub0, hSubT, _⟩ := ih hTm
    exact ⟨γ₁, γ₂, ha, hb, hAd, hSub0, hSubT.trans hSubT', Or.inr ⟨_, _, hWfB⟩⟩
  | _ => cases hTm

theorem downM0L_typing_inv {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec} {v T : ABT}
    (h : HasType E U Ξ σ m γ (mkShift .downM0L v) T) :
    ∃ γ₀ A l,
      m = .L ∧
      HasType E U Ξ .zero .L (zeroFVec Ξ.length) A (mkUniv l false) ∧
      HasType E U Ξ σ .M0 γ₀ v (mkShift .upM0L A) ∧
      SubFVec σ Ξ.length γ₀ γ ∧
      SubTypeABT E U A T ∧
      (A = T ∨ ∃ l' g', HasType E U Ξ .zero m (zeroFVec Ξ.length) T (mkUniv l' g')) := by
  generalize hTm : mkShift .downM0L v = tm at h
  induction h using HasType.induct with
  | downM0L hA hv =>
    cases hTm
    exact ⟨_, _, _, rfl, hA, hv, (hasType_invariants hv).2.2.1, .refl _, Or.inl rfl⟩
  | subUsage _ hSub ih =>
    obtain ⟨γ₀, A, l, hm, hA, hv, hSub0, hSubT, hTWf⟩ := ih hTm
    exact ⟨γ₀, A, l, hm, hA, hv, subFVec_trans hSub0 hSub, hSubT, hTWf⟩
  | subType _ hSubT' hWfB ih _ =>
    obtain ⟨γ₀, A, l, hm, hA, hv, hSub0, hSubT, _⟩ := ih hTm
    exact ⟨γ₀, A, l, hm, hA, hv, hSub0, hSubT.trans hSubT', Or.inr ⟨_, _, hWfB⟩⟩
  | _ => cases hTm

theorem upM0L_typing_inv {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec} {t T : ABT}
    (h : HasType E U Ξ σ m γ (mkShift .upM0L t) T)
    (hNotUniv : ∀ l g, ¬ ConvABT E U T (mkUniv l g)) :
    ∃ γ₀ A₀,
      HasType E U Ξ σ .L γ₀ t A₀ ∧
      SubFVec σ Ξ.length γ₀ γ ∧
      ConvABT E U (mkShift .upM0L A₀) T := by
  generalize hTm : mkShift .upM0L t = tm at h
  induction h using HasType.induct with
  | upM0LTy _ =>
    exfalso; exact hNotUniv _ _ (.refl _)
  | upM0L ht =>
    cases hTm
    exact ⟨_, _, ht, (hasType_invariants ht).2.2.1, .refl _⟩
  | subUsage _ hSub ih =>
    obtain ⟨γ₀, A₀, ht, hSub0, hConv⟩ := ih hNotUniv hTm
    exact ⟨γ₀, A₀, ht, subFVec_trans hSub0 hSub, hConv⟩
  | subType _ hSubT' _ ih _ =>
    cases hSubT' with
    | conv hc =>
      obtain ⟨γ₀, A₀, ht, hSub0, hConv⟩ :=
        ih (fun l g hCU => hNotUniv l g (hc.symm.trans hCU)) hTm
      exact ⟨γ₀, A₀, ht, hSub0, hConv.trans hc⟩
    | univCumul _ hBU _ =>
      exfalso; exact hNotUniv _ _ hBU
  | _ => cases hTm

theorem constGlobal_typing_inv {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec} {sym : SymRef} {T : ABT}
    (h : HasType E U Ξ σ m γ (.node (.Const sym) .nil) T) :
    ∃ body ty envSealed,
      E sym.id = some (body, envSealed) ∧
      (summaryOf body).looseB = false ∧
      (summaryOf ty).looseB = false ∧
      HasType E U [] σ m [] body ty ∧
      SubFVec σ Ξ.length (zeroFVec Ξ.length) γ ∧
      SubTypeABT E U ty T ∧
      (ty = T ∨ ∃ l g, HasType E U Ξ .zero m (zeroFVec Ξ.length) T (mkUniv l g)) := by
  generalize hTm : ABT.node (.Const sym) .nil = tm at h
  induction h using HasType.induct with
  | constGlobal _ _ hDef _ hClB hClT hBody =>
    cases hTm
    exact ⟨_, _, _, hDef, hClB, hClT, hBody, validFVec_zeroFVec _ _, .refl _, Or.inl rfl⟩
  | subUsage _ hSub ih =>
    obtain ⟨body, ty, es, hDef, hClB, hClT, hBody, hSub0, hSubT, hTWf⟩ := ih hTm
    exact ⟨body, ty, es, hDef, hClB, hClT, hBody, subFVec_trans hSub0 hSub, hSubT, hTWf⟩
  | subType _ hSubT' hWfB ih _ =>
    obtain ⟨body, ty, es, hDef, hClB, hClT, hBody, hSub0, hSubT, _⟩ := ih hTm
    exact ⟨body, ty, es, hDef, hClB, hClT, hBody, hSub0, hSubT.trans hSubT', Or.inr ⟨_, _, hWfB⟩⟩
  | _ => cases hTm

end Aurora.Core.DependentTyping

end
