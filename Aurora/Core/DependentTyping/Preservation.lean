module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.DependentTyping.Substitution
public import Aurora.Core.DependentTyping.Inversion
public import Aurora.Core.DependentTyping.Erasure
import all Aurora.Core.ABTAndCAM.Kernel
import all Aurora.Core.ModesAndGrades

public section

namespace Aurora.Core.DependentTyping

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Judge

private theorem conv_mkInl {E : GlobalEnv} {U : UnfoldSet} {A₁ A₂ B₁ B₂ a : ABT}
    (hA : ConvABT E U A₁ A₂) (hB : ConvABT E U B₁ B₂) :
    ConvABT E U (mkInl A₁ B₁ a) (mkInl A₂ B₂ a) := by
  obtain ⟨CA, hA₁, hA₂⟩ := hA
  obtain ⟨CB, hB₁, hB₂⟩ := hB
  have liftInl : ∀ {X₁ X₂ Y₁ Y₂ : ABT},
      ParStepsABT E U X₁ X₂ → ParStepsABT E U Y₁ Y₂ →
      ParStepsABT E U (mkInl X₁ Y₁ a) (mkInl X₂ Y₂ a) := by
    intro X₁ X₂ Y₁ Y₂ hx hy
    have stepX : ParStepsABT E U (mkInl X₁ Y₁ a) (mkInl X₂ Y₁ a) := by
      induction hx with
      | refl _ => exact .refl _
      | step r _ ih =>
        exact .step (.congNode _ (.cons 0 r (.cons 0 (.refl _) (.cons 0 (.refl _) .nil)))) ih
    have stepY : ParStepsABT E U (mkInl X₂ Y₁ a) (mkInl X₂ Y₂ a) := by
      clear stepX
      induction hy with
      | refl _ => exact .refl _
      | step r _ ih =>
        exact .step (.congNode _ (.cons 0 (.refl _) (.cons 0 r (.cons 0 (.refl _) .nil)))) ih
    exact stepX.trans stepY
  exact ⟨mkInl CA CB a, liftInl hA₁ hB₁, liftInl hA₂ hB₂⟩

private theorem conv_mkInr {E : GlobalEnv} {U : UnfoldSet} {A₁ A₂ B₁ B₂ b : ABT}
    (hA : ConvABT E U A₁ A₂) (hB : ConvABT E U B₁ B₂) :
    ConvABT E U (mkInr A₁ B₁ b) (mkInr A₂ B₂ b) := by
  obtain ⟨CA, hA₁, hA₂⟩ := hA
  obtain ⟨CB, hB₁, hB₂⟩ := hB
  have liftInr : ∀ {X₁ X₂ Y₁ Y₂ : ABT},
      ParStepsABT E U X₁ X₂ → ParStepsABT E U Y₁ Y₂ →
      ParStepsABT E U (mkInr X₁ Y₁ b) (mkInr X₂ Y₂ b) := by
    intro X₁ X₂ Y₁ Y₂ hx hy
    have stepX : ParStepsABT E U (mkInr X₁ Y₁ b) (mkInr X₂ Y₁ b) := by
      induction hx with
      | refl _ => exact .refl _
      | step r _ ih =>
        exact .step (.congNode _ (.cons 0 r (.cons 0 (.refl _) (.cons 0 (.refl _) .nil)))) ih
    have stepY : ParStepsABT E U (mkInr X₂ Y₁ b) (mkInr X₂ Y₂ b) := by
      clear stepX
      induction hy with
      | refl _ => exact .refl _
      | step r _ ih =>
        exact .step (.congNode _ (.cons 0 (.refl _) (.cons 0 r (.cons 0 (.refl _) .nil)))) ih
    exact stepX.trans stepY
  exact ⟨mkInr CA CB b, liftInr hA₁ hB₁, liftInr hA₂ hB₂⟩

private theorem conv_mkPair_types {E : GlobalEnv} {U : UnfoldSet}
    (q : FIPGrade) {A₁ A₂ B₁ B₂ : ABT} (a b : ABT)
    (hA : ConvABT E U A₁ A₂) (hB : ConvABT E U B₁ B₂) :
    ConvABT E U (mkPair q A₁ B₁ a b) (mkPair q A₂ B₂ a b) := by
  obtain ⟨CA, hA₁, hA₂⟩ := hA
  obtain ⟨CB, hB₁, hB₂⟩ := hB
  have liftPair : ∀ {X₁ X₂ Y₁ Y₂ : ABT},
      ParStepsABT E U X₁ X₂ → ParStepsABT E U Y₁ Y₂ →
      ParStepsABT E U (mkPair q X₁ Y₁ a b) (mkPair q X₂ Y₂ a b) := by
    intro X₁ X₂ Y₁ Y₂ hx hy
    have stepX : ParStepsABT E U (mkPair q X₁ Y₁ a b) (mkPair q X₂ Y₁ a b) := by
      induction hx with
      | refl _ => exact .refl _
      | step r _ ih =>
        exact .step (.congNode _ (.cons 0 r (.cons 0 (.refl _) (.cons 0 (.refl _) (.cons 0 (.refl _) .nil))))) ih
    have stepY : ParStepsABT E U (mkPair q X₂ Y₁ a b) (mkPair q X₂ Y₂ a b) := by
      clear stepX
      induction hy with
      | refl _ => exact .refl _
      | step r _ ih =>
        exact .step (.congNode _ (.cons 0 (.refl _) (.cons 0 (.congNode _ (.cons 1 r .nil))
          (.cons 0 (.refl _) (.cons 0 (.refl _) .nil))))) ih
    exact stepX.trans stepY
  exact ⟨mkPair q CA CB a b, liftPair hA₁ hB₁, liftPair hA₂ hB₂⟩

private theorem subFVec_subst0_beta {σ : Stratum} {n : Nat} {d q : FIPGrade}
    {γ₁₀ γ₁ γ₂ γ : FIPVec}
    (hHead : headDemandOk σ d q = true)
    (hSub1 : SubFVec σ n γ₁₀ γ₁)
    (hScOk : ValidFVec σ n (scaleFVec (effUsage σ q) γ₂))
    (hAdOk : ValidFVec σ n (addFVec γ₁ (scaleFVec (effUsage σ q) γ₂)))
    (hSubTop : SubFVec σ n (addFVec γ₁ (scaleFVec (effUsage σ q) γ₂)) γ) :
    ValidFVec σ n (match (generalizing := false) σ with
                   | .zero => zeroFVec n
                   | .one  => addFVec (scaleFVec (usageOfGrade d) γ₂) γ₁₀) ∧
    SubFVec σ n (match (generalizing := false) σ with
                 | .zero => zeroFVec n
                 | .one  => addFVec (scaleFVec (usageOfGrade d) γ₂) γ₁₀) γ := by
  cases σ with
  | zero =>
    obtain ⟨_, rfl⟩ := subFVec_eq_zeroFVec hSubTop
    exact ⟨validFVec_zeroFVec .zero n, validFVec_zeroFVec .zero n⟩
  | one =>
    dsimp only [headDemandOk, effUsage] at hHead hScOk hAdOk hSubTop ⊢
    have hL10 : γ₁₀.length = n := (subFVec_lengths hSub1).1
    have hLSc : (scaleFVec (usageOfGrade q) γ₂).length = n := (subFVec_lengths hScOk).1
    have hLd : (scaleFVec (usageOfGrade d) γ₂).length = n := by
      simp only [scaleFVec, List.length_map] at hLSc ⊢; exact hLSc
    have hScSub : SubFVec .one n (scaleFVec (usageOfGrade d) γ₂) (scaleFVec (usageOfGrade q) γ₂) :=
      subFVec_act_grade_mono hHead hScOk
    have hCommEq : addFVec (scaleFVec (usageOfGrade d) γ₂) γ₁₀ =
        addFVec γ₁₀ (scaleFVec (usageOfGrade d) γ₂) :=
      addFVec_comm (hLd.trans hL10.symm)
    have hAddSub : SubFVec .one n
        (addFVec (scaleFVec (usageOfGrade d) γ₂) γ₁₀)
        (addFVec γ₁ (scaleFVec (usageOfGrade q) γ₂)) := by
      rw [hCommEq]
      exact subFVec_add_mono hSub1 hScSub hAdOk
    exact ⟨(subFVec_valid_ends hAddSub).1, subFVec_trans hAddSub hSubTop⟩

private theorem subFVec_sum_payload {σ : Stratum} {n : Nat} {d : FIPGrade}
    {γ₀ γ_s γ_br γ : FIPVec}
    (hd : headDemandOk σ d .lin = true)
    (hp : SubFVec σ n γ₀ γ_s)
    (hb : ValidFVec σ (n + 1) (d :: γ_br))
    (h : SubFVec σ n (addFVec γ_s γ_br) γ) :
    SubFVec σ n (match (generalizing := false) σ with
      | .zero => zeroFVec n
      | .one => addFVec (scaleFVec (usageOfGrade d) γ₀) γ_br) γ := by
  cases σ with
  | zero =>
    rw [(subFVec_eq_zeroFVec h).2]
    exact validFVec_zeroFVec .zero n
  | one =>
    have he : d = .lin := eq_of_beq hd
    subst d
    change SubFVec .one n (addFVec (scaleFVec .one γ₀) γ_br) γ
    rw [scaleFVec_one]
    cases hb with
    | cons _ tail => exact subFVec_trans (subFVec_add_mono hp tail (subFVec_valid_ends h).1) h

/-- **Type Preservation / Subject Reduction on `ABT(KernelOp)` (`stepABT_preserves_hasType`):**
Operational reduction `StepABT E U t t'` preserves intrinsic dependent polarized typing
`HasType E U Ξ σ m γ t T` across all $\beta\delta\iota$ and `Prim64` reductions on `ABT`. -/
theorem stepABT_preserves_hasType {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec} {t t' T : ABT}
    (hStep : StepABT E U t t') (hTy : HasType E U Ξ σ m γ t T) :
    HasType E U Ξ σ m γ t' T := by
  induction hStep generalizing Ξ σ m γ T with
  | betaApp q A₀ body a _ =>
    obtain ⟨γ₁, γ₂, A, B, _, hf, ha, hSc, hAd, hSubV, hSubT, hTWf⟩ := app_typing_inv hTy
    obtain ⟨γ₁₀, d, B₀, _, _, _, _, hHead, hSub1, hSubPi, hA₀, _, hBody, hPiWf⟩ := lam_typing_inv hf
    have hPiConv := subType_right_nonUniv hSubPi rfl
    obtain ⟨_, hAConv, hBConv⟩ := pi_conv_inj hPiConv
    have ha' : HasType E U Ξ (argStratum σ q) m γ₂ a A₀ :=
      .subType ha (.conv hAConv.symm) hA₀
    obtain ⟨hOutOk, hOutSub⟩ := subFVec_subst0_beta hHead hSub1 hSc hAd hSubV
    have hSubstBd := subst0_hasType hHead hBody ha' hOutOk
    have hSafeEnv : ∀ i, isSubstSafeABT (substAtEnv 0 a i) = true := by
      intro i; cases i with
      | zero => simp [substAtEnv, hasType_isSubstSafe ha]
      | succ _ => rfl
    have hTyConv : ConvABT E U (substAt 0 a B₀) (substAt 0 a B) :=
      hBConv.subst_fixed _ hSafeEnv
    rcases hTWf with rfl | ⟨_, _, hWfT⟩
    · rcases hPiWf with hPiEq | ⟨_, _, hPiWf'⟩
      · cases hPiEq
        exact .subUsage hSubstBd hOutSub
      · obtain ⟨_, _, _, _, _, hBWf⟩ := pi_type_inv hPiWf'
        have hWfSubB := subst0_hasType (σ := .zero) (q := q) (d := .zero) rfl hBWf
          (demote_to_zero ha) (validFVec_zeroFVec .zero _)
        exact .subType (.subUsage hSubstBd hOutSub) (.conv hTyConv) hWfSubB
    · exact .subType (.subUsage hSubstBd hOutSub) ((SubTypeABT.conv hTyConv).trans hSubT) hWfT
  | betaCoApp q A₀ body th _ =>
    obtain ⟨γ₁, γ₂, A, B, _, hf, ha, hSc, hAd, hSubV, hSubT, hTWf⟩ := coApp_typing_inv hTy
    obtain ⟨γ₁₀, d, B₀, _, _, _, _, hHead, hSub1, hSubPi, hA₀, _, hBody, hCoPiWf⟩ := coLam_typing_inv hf
    have hPiConv := subType_right_nonUniv hSubPi rfl
    obtain ⟨_, hAConv, hBConv⟩ := coPi_conv_inj hPiConv
    have hCoAConv : ConvABT E U (mkCoThunkTy A) (mkCoThunkTy A₀) := by
      obtain ⟨CA, h1, h2⟩ := hAConv.symm
      have liftCo : ∀ {X Y : ABT}, ParStepsABT E U X Y →
          ParStepsABT E U (mkCoThunkTy X) (mkCoThunkTy Y) := by
        intro X Y hs; induction hs with
        | refl _ => exact .refl _
        | step r _ ih =>
          exact .step (.congNode _ (.cons 0 (.congNode _ (.cons 0 r .nil)) .nil)) ih
      exact ⟨mkCoThunkTy CA, liftCo h1, liftCo h2⟩
    have ha' : HasType E U Ξ (argStratum σ q) m γ₂ th (mkCoThunkTy A₀) :=
      .subType ha (.conv hCoAConv) (.coThunkTy hA₀)
    obtain ⟨hOutOk, hOutSub⟩ := subFVec_subst0_beta hHead hSub1 hSc hAd hSubV
    have hSubstBd := subst0_hasType hHead hBody ha' hOutOk
    have hSafeEnv : ∀ i, isSubstSafeABT (substAtEnv 0 th i) = true := by
      intro i; cases i with
      | zero => simp [substAtEnv, hasType_isSubstSafe ha]
      | succ _ => rfl
    have hTyConv : ConvABT E U (substAt 0 th B₀) (substAt 0 th B) :=
      hBConv.subst_fixed _ hSafeEnv
    rcases hTWf with rfl | ⟨_, _, hWfT⟩
    · rcases hCoPiWf with hPiEq | ⟨_, _, hPiWf'⟩
      · cases hPiEq
        exact .subUsage hSubstBd hOutSub
      · obtain ⟨_, _, _, _, _, hBWf⟩ := coPi_type_inv hPiWf'
        have hWfSubB := subst0_hasType (σ := .zero) (q := q) (d := .zero) rfl hBWf
          (demote_to_zero ha) (validFVec_zeroFVec .zero _)
        exact .subType (.subUsage hSubstBd hOutSub) (.conv hTyConv) hWfSubB
    · exact .subType (.subUsage hSubstBd hOutSub) ((SubTypeABT.conv hTyConv).trans hSubT) hWfT
  | betaCutPos pol v A consBody _ _ _ =>
    obtain ⟨γ_p, γ_c, q, d, B, _, _, _, _, _, hHead, _, _, hp, hC, hSc, hAd, hSubV, hSubT, hTWf⟩ :=
      cut_typing_inv hTy
    have hCommAd : addFVec (scaleFVec (effUsage σ q) γ_p) γ_c =
        addFVec γ_c (scaleFVec (effUsage σ q) γ_p) :=
      addFVec_comm ((subFVec_lengths hSc).1.trans (subFVec_lengths (by
        cases (hasType_invariants hC).2.2.1 with | cons _ tl => exact tl)).1.symm)
    rw [hCommAd] at hAd hSubV
    obtain ⟨hOutOk, hOutSub⟩ :=
      subFVec_subst0_beta hHead (by cases (hasType_invariants hC).2.2.1 with | cons _ tl => exact tl)
        hSc hAd hSubV
    have hSubstC := subst0_hasType hHead hC hp hOutOk
    rcases hTWf with rfl | ⟨_, _, hWfT⟩
    · exact .subUsage hSubstC hOutSub
    · exact .subType (.subUsage hSubstC hOutSub) hSubT hWfT
  | @cutProd pol p p' A c _ _ hs ih =>
    obtain ⟨_, _, q, _, B, _, _, _, _, hq, hd, hA, hB, hp, hc, hSc, hAd, hSubV, hSubT, hTWf⟩ :=
      cut_typing_inv hTy
    have hp' := ih hp
    have hNew := HasType.cut (pol := pol) hq hd hA hB hp' hc hSc hAd
    have eq := ConvABT.substAt0_arg (hasType_isSubstSafe hp') (hasType_isSubstSafe hp)
      hs.toConv.symm B
    have wf := subst0_hasType (σ := .zero) (q := q) (d := .zero) rfl hB
      (demote_to_zero hp) (validFVec_zeroFVec .zero _)
    exact wrap_subType_target hNew hSubV (.conv eq) hSubT ⟨_, _, wf⟩ hTWf
  | betaCutNeg pol p A consBody _ _ =>
    obtain ⟨γ_p, γ_c, q, d, B, _, _, _, _, _, hHead, _, _, hp, hC, hSc, hAd, hSubV, hSubT, hTWf⟩ :=
      cut_typing_inv hTy
    have hCommAd : addFVec (scaleFVec (effUsage σ q) γ_p) γ_c =
        addFVec γ_c (scaleFVec (effUsage σ q) γ_p) :=
      addFVec_comm ((subFVec_lengths hSc).1.trans (subFVec_lengths (by
        cases (hasType_invariants hC).2.2.1 with | cons _ tl => exact tl)).1.symm)
    rw [hCommAd] at hAd hSubV
    obtain ⟨hOutOk, hOutSub⟩ :=
      subFVec_subst0_beta hHead (by cases (hasType_invariants hC).2.2.1 with | cons _ tl => exact tl)
        hSc hAd hSubV
    have hSubstC := subst0_hasType hHead hC hp hOutOk
    rcases hTWf with rfl | ⟨_, _, hWfT⟩
    · exact .subUsage hSubstC hOutSub
    · exact .subType (.subUsage hSubstC hOutSub) hSubT hWfT
  | betaDownUpK P =>
    exfalso
    have hS := hasType_isSubstSafe hTy
    cases hS
  | betaDownUpL t₀ =>
    obtain ⟨γ₀, A, _, rfl, hA, hv, hSubV, hSubT, hTWf⟩ := downM0L_typing_inv hTy
    obtain ⟨γ₁, A₀, ht₀, hSub1, hShiftConv⟩ :=
      upM0L_typing_inv hv (fun _ _ => not_conv_nonUniv_univ rfl)
    have hAConv := shift_conv_inj ⟨by decide, by decide⟩ hShiftConv
    have htA : HasType E U Ξ σ .L γ t₀ A :=
      .subType (.subUsage ht₀ (subFVec_trans hSub1 hSubV)) (.conv hAConv) hA
    rcases hTWf with rfl | ⟨_, _, hWfT⟩
    · exact htA
    · exact .subType htA hSubT hWfT
  | betaIProjL A₀ B₀ w p =>
    obtain ⟨γ₀, A, B, hm, hSubV, hSubT, hTWf⟩ := iprojL_typing_inv hTy
    obtain ⟨γ₁, _, _, _, hSub1, hSubIs, _, _, hw, _, _, hIsWf⟩ := ipair_typing_inv hm
    have hIsConv := subType_right_nonUniv hSubIs rfl
    obtain ⟨hAConv, _⟩ := isect_conv_inj hIsConv
    have hw1 : HasType E U Ξ σ m γ w A₀ := .subUsage hw (subFVec_trans hSub1 hSubV)
    rcases hTWf with rfl | ⟨_, _, hWfT⟩
    · rcases hIsWf with hIsEq | ⟨_, _, hIsWf'⟩
      · cases hIsEq; exact hw1
      · obtain ⟨_, _, _, hAWf, _⟩ := isect_type_inv hIsWf'
        exact .subType hw1 (.conv hAConv) hAWf
    · exact .subType hw1 ((SubTypeABT.conv hAConv).trans hSubT) hWfT
  | betaIProjR A₀ B₀ w p =>
    obtain ⟨γ₀, A, B, hm, hSubV, hSubT, hTWf⟩ := iprojR_typing_inv hTy
    obtain ⟨γ₁, _, _, _, hSub1, hSubIs, _, hB₀Wf, hw, hp, _, hIsWf⟩ := ipair_typing_inv hm
    have hIsConv := subType_right_nonUniv hSubIs rfl
    obtain ⟨_, hBConv⟩ := isect_conv_inj hIsConv
    have hp1 : HasType E U Ξ σ m γ p (substAt 0 w B₀) :=
      .subUsage hp (subFVec_trans hSub1 hSubV)
    have hSafeEnv : ∀ i, isSubstSafeABT (substAtEnv 0 w i) = true := by
      intro i; cases i with
      | zero => simp [substAtEnv, hasType_isSubstSafe hw]
      | succ _ => rfl
    have hConv1 : ConvABT E U (substAt 0 w B₀) (substAt 0 w B) :=
      hBConv.subst_fixed _ hSafeEnv
    have hStepProj : StepABT E U (mkIProjL (mkIPair A₀ B₀ w p)) w := .betaIProjL A₀ B₀ w p
    have hConv2 : ConvABT E U (substAt 0 w B) (substAt 0 (mkIProjL (mkIPair A₀ B₀ w p)) B) :=
      ConvABT.substAt0_arg (hasType_isSubstSafe hw)
        (hasType_isSubstSafe (.isectProjL hm)) hStepProj.toConv.symm B
    have hTyConv := hConv1.trans hConv2
    rcases hTWf with rfl | ⟨_, _, hWfT⟩
    · rcases hIsWf with hIsEq | ⟨_, _, hIsWf'⟩
      · cases hIsEq
        have hWfTarget := subst0_hasType (σ := .zero) (q := .omega) (d := .zero) rfl hB₀Wf
          (demote_to_zero (.isectProjL hm)) (validFVec_zeroFVec .zero _)
        exact .subType hp1 (.conv hTyConv) hWfTarget
      · obtain ⟨_, _, _, _, hBWf⟩ := isect_type_inv hIsWf'
        have hWfTarget := subst0_hasType (σ := .zero) (q := .omega) (d := .zero) rfl hBWf
          (demote_to_zero (.isectProjL hm)) (validFVec_zeroFVec .zero _)
        exact .subType hp1 (.conv hTyConv) hWfTarget
    · exact .subType hp1 ((SubTypeABT.conv hTyConv).trans hSubT) hWfT
  | iotaUnit M starBr =>
    obtain ⟨γ_s, γ_b, _, _, _, hS, hBr, hSubV, hSubT, hTWf⟩ := unitElim_typing_inv hTy
    have hSubB := subFVec_add_zero_eliminator (star_zero_subFVec hS)
      (hasType_invariants hBr).2.2.1 hSubV
    rcases hTWf with rfl | ⟨_, _, hWfT⟩
    · exact .subUsage hBr hSubB
    · exact .subType (.subUsage hBr hSubB) hSubT hWfT
  | iotaEqRefl A₀ u₀ M reflBr =>
    obtain ⟨γ₀, A, u, v, _, _, hu, hv, hP, hM, hR, hSubV, hSubT, hTWf⟩ := eqElim_typing_inv hTy
    have hEqSub := refl_typing_inv hP
    have hEqConv := subType_right_nonUniv hEqSub rfl
    obtain ⟨_, hu0u, hu0v⟩ := eq_conv_inj hEqConv
    have huv : ConvABT E U u v := hu0u.symm.trans hu0v
    have hTyConv : ConvABT E U (substAt 0 u M) (substAt 0 v M) :=
      ConvABT.substAt0_arg (hasType_isSubstSafe hu) (hasType_isSubstSafe hv) huv M
    have hWfSubV := subst0_hasType (σ := .zero) (q := .zero) (d := .zero) rfl hM
      hv (validFVec_zeroFVec .zero _)
    exact wrap_subType_target hR hSubV (.conv hTyConv) hSubT ⟨_, _, hWfSubV⟩ hTWf
  | iotaBoolTrue pol M tBr fBr =>
    obtain ⟨γ_s, γ_br, _, _, _, hS, hT, _, _, hSubV, hSubT, hTWf⟩ := boolElim_typing_inv hTy
    have hSubBr := subFVec_add_zero_eliminator (boolVal_zero_subFVec hS)
      (hasType_invariants hT).2.2.1 hSubV
    rcases hTWf with rfl | ⟨_, _, hWfT⟩
    · exact .subUsage hT hSubBr
    · exact .subType (.subUsage hT hSubBr) hSubT hWfT
  | iotaBoolFalse pol M tBr fBr =>
    obtain ⟨γ_s, γ_br, _, _, _, hS, _, hF, _, hSubV, hSubT, hTWf⟩ := boolElim_typing_inv hTy
    have hSubBr := subFVec_add_zero_eliminator (boolVal_zero_subFVec hS)
      (hasType_invariants hF).2.2.1 hSubV
    rcases hTWf with rfl | ⟨_, _, hWfT⟩
    · exact .subUsage hF hSubBr
    · exact .subType (.subUsage hF hSubBr) hSubT hWfT
  | iotaSumInl pol A₀ B₀ a M lBr rBr _ =>
    obtain ⟨γ_s, γ_br, d_l, _, A, B, _, _, _, _, _, hHl, _, hA, hB, hM, hS, hL, _, hAd, hSubV, hSubT, hTWf⟩ :=
      sumElim_typing_inv hTy
    obtain ⟨γ_a, hSubSa, hSubSum, ha⟩ := inl_typing_inv hS
    obtain ⟨hAConv, hBConv⟩ := sum_conv_inj (subType_right_nonUniv hSubSum rfl)
    have haA : HasType E U Ξ (argStratum σ .lin) m γ_a a A := by
      have hAs : argStratum σ .lin = σ := by cases σ <;> rfl
      rw [hAs]; exact .subType ha (.conv hAConv) hA
    have hOutSub := subFVec_sum_payload hHl hSubSa (hasType_invariants hL).2.2.1 hSubV
    have hSubstL := subst0_hasType hHl hL haA (subFVec_valid_ends hOutSub).1
    rw [substAt0_inlMotive] at hSubstL
    have hTyConv : ConvABT E U (substAt 0 (mkInl A B a) M) (substAt 0 (mkInl A₀ B₀ a) M) :=
      ConvABT.substAt0_arg
        (hasType_isSubstSafe (.inl hA hB haA))
        (hasType_isSubstSafe hS)
        (conv_mkInl hAConv.symm hBConv.symm) M
    have hWfSubS := subst0_hasType (σ := .zero) (q := .lin) (d := .zero) rfl hM
      (demote_to_zero hS) (validFVec_zeroFVec .zero _)
    exact wrap_subType_target hSubstL hOutSub (.conv hTyConv) hSubT ⟨_, _, hWfSubS⟩ hTWf
  | iotaSumInr pol A₀ B₀ b M lBr rBr _ =>
    obtain ⟨γ_s, γ_br, _, d_r, A, B, _, _, _, _, _, _, hHr, hA, hB, hM, hS, _, hR, hAd, hSubV, hSubT, hTWf⟩ :=
      sumElim_typing_inv hTy
    obtain ⟨γ_b, hSubSb, hSubSum, hb⟩ := inr_typing_inv hS
    obtain ⟨hAConv, hBConv⟩ := sum_conv_inj (subType_right_nonUniv hSubSum rfl)
    have hbB : HasType E U Ξ (argStratum σ .lin) m γ_b b B := by
      have hAs : argStratum σ .lin = σ := by cases σ <;> rfl
      rw [hAs]; exact .subType hb (.conv hBConv) hB
    have hOutSub := subFVec_sum_payload hHr hSubSb (hasType_invariants hR).2.2.1 hSubV
    have hSubstR := subst0_hasType hHr hR hbB (subFVec_valid_ends hOutSub).1
    rw [substAt0_inrMotive] at hSubstR
    have hTyConv : ConvABT E U (substAt 0 (mkInr A B b) M) (substAt 0 (mkInr A₀ B₀ b) M) :=
      ConvABT.substAt0_arg
        (hasType_isSubstSafe (.inr hA hB hbB))
        (hasType_isSubstSafe hS)
        (conv_mkInr hAConv.symm hBConv.symm) M
    have hWfSubS := subst0_hasType (σ := .zero) (q := .lin) (d := .zero) rfl hM
      (demote_to_zero hS) (validFVec_zeroFVec .zero _)
    exact wrap_subType_target hSubstR hOutSub (.conv hTyConv) hSubT ⟨_, _, hWfSubS⟩ hTWf
  | iotaLetPair pol q A₀ B₀ a b M body _ _ =>
    obtain ⟨γ_s, γ_b, q', d_a, d_b, A, B, _, _, _, _, _, _, hHa, hHb, hA, hB, hM, hS, hBd, hAd, hSubV, hSubT, hTWf⟩ :=
      letPair_typing_inv hTy
    obtain ⟨γ₁, γ₂, hq, ha, hb, hSc1, hAd12, hSubPair, hSubSig⟩ := pair_typing_inv hS
    obtain ⟨rfl, hAConv, hBConv⟩ := sigma_conv_inj (subType_right_nonUniv hSubSig rfl)
    have haA : HasType E U Ξ (argStratum σ q) m γ₁ a A :=
      .subType ha (.conv hAConv) hA
    have hSafeEnvA : ∀ i, isSubstSafeABT (substAtEnv 0 a i) = true := by
      intro i; cases i with
      | zero => simp [substAtEnv, hasType_isSubstSafe ha]
      | succ _ => rfl
    have hWfSubBA := subst0_hasType (σ := .zero) (q := q) (d := .zero) rfl hB
      (demote_to_zero haA) (validFVec_zeroFVec .zero _)
    have hbB : HasType E U Ξ σ m γ₂ b (substAt 0 a B) :=
      .subType hb (.conv (hBConv.subst_fixed _ hSafeEnvA)) hWfSubBA
    have hL1 : γ₁.length = Ξ.length := (subFVec_lengths (hasType_invariants haA).2.2.1).1
    have hL2 : γ₂.length = Ξ.length := (subFVec_lengths (hasType_invariants hbB).2.2.1).1
    have hValBd := (hasType_invariants hBd).2.2.1
    have hLb : γ_b.length = Ξ.length := by
      cases hValBd with | cons _ t1 => cases t1 with | cons _ t2 => exact (subFVec_lengths t2).1
    have hTyConv : ConvABT E U (substAt 0 (mkPair q A B a b) M) (substAt 0 (mkPair q A₀ B₀ a b) M) :=
      ConvABT.substAt0_arg
        (hasType_isSubstSafe (.pair hq hA hB haA hbB hSc1 hAd12))
        (hasType_isSubstSafe hS)
        (conv_mkPair_types q a b hAConv.symm hBConv.symm) M
    have hWfSubS := subst0_hasType (σ := .zero) (q := .lin) (d := .zero) rfl hM
      (demote_to_zero hS) (validFVec_zeroFVec .zero _)
    cases σ with
    | zero =>
      have hStep1 := substAt_hasType hBd [.valVar B m .lin] Ξ rfl hL1 (demote_to_zero haA)
        (fun h => by cases h) (validFVec_zeroFVec .zero (1 + Ξ.length))
      simp only [substCtxPrefix, substSlot, outSubstFVec, List.length_cons, List.length_nil, List.cons_append, List.nil_append] at hStep1
      have h1Eq : zeroFVec (1 + Ξ.length) = .zero :: zeroFVec Ξ.length := by
        have : 1 + Ξ.length = Ξ.length + 1 := by omega
        rw [this]; rfl
      rw [h1Eq] at hStep1
      have hStep2 := subst0_hasType (σ := .zero) (q := .lin) (d := .zero) rfl hStep1 hbB
        (validFVec_zeroFVec .zero Ξ.length)
      change HasType E U Ξ .zero m (zeroFVec Ξ.length) (subst2ABT a b body)
        (subst2ABT a b (pairMotiveABT q A B M)) at hStep2
      rw [subst2ABT_pairMotive] at hStep2
      rw [(subFVec_eq_zeroFVec hSubV).1] at hSubV
      exact wrap_subType_target hStep2 hSubV (.conv hTyConv) hSubT ⟨_, _, hWfSubS⟩ hTWf
    | one =>
      dsimp only [headDemandOk, effUsage] at hHa hHb hSc1 hAd12 hSubPair
      have hdbEq : d_b = .lin := by revert hHb; cases d_b <;> decide
      subst hdbEq
      have hMonoDa : SubFVec .one Ξ.length (scaleFVec (usageOfGrade d_a) γ₁) (scaleFVec (usageOfGrade q) γ₁) :=
        subFVec_act_grade_mono hHa hSc1
      have hSubPair' : SubFVec .one Ξ.length
          (addFVec (scaleFVec (usageOfGrade d_a) γ₁) γ₂) γ_s :=
        subFVec_trans (subFVec_add_mono hMonoDa (hasType_invariants hbB).2.2.1 hAd12) hSubPair
      have hValGb : ValidFVec .one Ξ.length γ_b := by
        cases hValBd with | cons _ t1 => cases t1 with | cons _ t2 => exact t2
      have hCombSub : SubFVec .one Ξ.length
          (addFVec (addFVec (scaleFVec (usageOfGrade d_a) γ₁) γ₂) γ_b)
          (addFVec γ_s γ_b) :=
        subFVec_add_mono hSubPair' hValGb hAd
      have hLScd : (scaleFVec (usageOfGrade d_a) γ₁).length = Ξ.length := by simp [scaleFVec, hL1]
      have hReassoc : addFVec γ₂ (addFVec (scaleFVec (usageOfGrade d_a) γ₁) γ_b) =
          addFVec (addFVec (scaleFVec (usageOfGrade d_a) γ₁) γ₂) γ_b := by
        rw [← addFVec_assoc (hL2.trans hLScd.symm) (hLScd.trans hLb.symm),
            addFVec_comm (hL2.trans hLScd.symm)]
      have hValidStep2 : ValidFVec .one Ξ.length
          (addFVec γ₂ (addFVec (scaleFVec (usageOfGrade d_a) γ₁) γ_b)) := by
        rw [hReassoc]; exact (subFVec_valid_ends hCombSub).1
      have hValidDaGb : ValidFVec .one Ξ.length
          (addFVec (scaleFVec (usageOfGrade d_a) γ₁) γ_b) :=
        (validFVec_add_parts hValidStep2 hL2 (addFVec_length_eq hLScd hLb)).2
      have hValidStep1 : ValidFVec .one (1 + Ξ.length)
          (.lin :: addFVec (scaleFVec (usageOfGrade d_a) γ₁) γ_b) := by
        have : 1 + Ξ.length = Ξ.length + 1 := by omega
        rw [this]; exact .cons rfl hValidDaGb
      have hStep1 := substAt_hasType hBd [.valVar B m .lin] Ξ rfl hL1 (demote_to_zero haA)
        (fun _ hdaNe => by
          have hqNe : q ≠ .zero := by intro hq0; subst hq0; exact hdaNe (eq_of_beq hHa)
          have hAs : argStratum .one q = .one := by cases q <;> first | exact absurd rfl hqNe | rfl
          rw [hAs] at haA; exact haA)
        (by simpa [outSubstFVec, substFVecAt] using hValidStep1)
      simp only [substCtxPrefix, substSlot, outSubstFVec, substFVecAt, List.length_cons, List.length_nil, List.cons_append, List.nil_append] at hStep1
      have hStep2 := subst0_hasType (σ := .one) (q := .lin) (d := .lin) rfl hStep1 hbB
        (by simpa [usageOfGrade, scaleFVec_one] using hValidStep2)
      simp only [usageOfGrade, scaleFVec_one] at hStep2
      change HasType E U Ξ .one m (addFVec γ₂ (addFVec (scaleFVec (usageOfGrade d_a) γ₁) γ_b))
        (subst2ABT a b body) (subst2ABT a b (pairMotiveABT q A B M)) at hStep2
      rw [subst2ABT_pairMotive, hReassoc] at hStep2
      exact wrap_subType_target hStep2 (subFVec_trans hCombSub hSubV)
        (.conv hTyConv) hSubT ⟨_, _, hWfSubS⟩ hTWf
  | prim64Bin op w₁ w₂ =>
    obtain ⟨γ₁, γ₂, ha, hb, _, hSubV, hSubT, hTWf⟩ := primBin_typing_inv hTy
    obtain ⟨hNoCo, hMode, _, _⟩ := hasType_invariants hTy
    have hZSub := subFVec_trans (subFVec_zero_add (primLit_zero_subFVec ha) (primLit_zero_subFVec hb)) hSubV
    have hLit : HasType E U Ξ σ m (zeroFVec Ξ.length) (mkPrimLit (op.eval w₁ w₂)) mkWord64Ty :=
      .primLit hNoCo hMode (op.eval w₁ w₂)
    exact wrap_subType_target hLit hZSub (.refl _) hSubT
      ⟨0, false, .word64Ty hNoCo hMode⟩ hTWf
  | deltaConst sym body envSealed hDef _ _ _ =>
    obtain ⟨body', ty, _, hDef', hClB, hClT, hBody, hSubV, hSubT, hTWf⟩ := constGlobal_typing_inv hTy
    rw [hDef] at hDef'; injection hDef' with hPair; injection hPair with hBEq _; subst hBEq
    obtain ⟨hNoCo, _, _, _⟩ := hasType_invariants hTy
    have hw := weakenPrefix_hasType Ξ hNoCo hBody
    simp only [List.append_nil] at hw
    rw [closed_rename_eq _ hClB, closed_rename_eq _ hClT] at hw
    rcases hTWf with rfl | ⟨_, _, hWfT⟩
    · exact .subUsage hw hSubV
    · exact .subType (.subUsage hw hSubV) hSubT hWfT
  | appFun _ ih =>
    obtain ⟨γ₁, γ₂, A, B, hq, hf, ha, hSc, hAd, hSubV, hSubT, hTWf⟩ := app_typing_inv hTy
    have hNew := HasType.app hq (ih hf) ha hSc hAd
    rcases hTWf with rfl | ⟨_, _, hWfT⟩
    · exact .subUsage hNew hSubV
    · exact .subType (.subUsage hNew hSubV) hSubT hWfT
  | coAppFun _ ih =>
    obtain ⟨γ₁, γ₂, A, B, hq, hf, ha, hSc, hAd, hSubV, hSubT, hTWf⟩ := coApp_typing_inv hTy
    have hNew := HasType.coApp hq (ih hf) ha hSc hAd
    rcases hTWf with rfl | ⟨_, _, hWfT⟩
    · exact .subUsage hNew hSubV
    · exact .subType (.subUsage hNew hSubV) hSubT hWfT
  | iprojLCong _ ih =>
    obtain ⟨γ₀, A, B, hm, hSubV, hSubT, hTWf⟩ := iprojL_typing_inv hTy
    have hNew := HasType.isectProjL (ih hm)
    rcases hTWf with rfl | ⟨_, _, hWfT⟩
    · exact .subUsage hNew hSubV
    · exact .subType (.subUsage hNew hSubV) hSubT hWfT
  | @boolElimScrut pol s s' M _ _ hsStep hsSafe ih =>
    obtain ⟨γ_s, γ_br, _, _, hKind, hS, hT, hF, hAd, hSubV, hSubT, hTWf⟩ := boolElim_typing_inv hTy
    have hS' := ih hS
    rcases hKind with ⟨C, rfl, hC⟩ | ⟨hDep, hM⟩
    · rw [substAt0_rename1] at hT hF hSubT hTWf
      have hNew := HasType.boolIf (pol := pol) hC hS' hT hF hAd
      rcases hTWf with rfl | ⟨_, _, hWfT⟩
      · exact .subUsage hNew hSubV
      · exact .subType (.subUsage hNew hSubV) hSubT hWfT
    · have hNew := HasType.boolElim (pol := pol) hDep hM hS' hT hF hAd
      have hTyConv : ConvABT E U (substAt 0 s' M) (substAt 0 s M) :=
        ConvABT.substAt0_arg hsSafe (hasType_isSubstSafe hS) hsStep.toConv.symm M
      have hWfSubS := subst0_hasType (σ := .zero) (q := .omega) (d := .zero) rfl hM
        (demote_to_zero hS) (validFVec_zeroFVec .zero _)
      exact wrap_subType_target hNew hSubV (.conv hTyConv) hSubT ⟨_, _, hWfSubS⟩ hTWf
  | @primBinL op _ _ _ _ ih =>
    obtain ⟨γ₁, γ₂, ha, hb, hAd, hSubV, hSubT, hTWf⟩ := primBin_typing_inv hTy
    have hNew := HasType.primBin op (ih ha) hb hAd
    rcases hTWf with rfl | ⟨_, _, hWfT⟩
    · exact .subUsage hNew hSubV
    · exact .subType (.subUsage hNew hSubV) hSubT hWfT
  | @primBinR op _ _ _ _ ih =>
    obtain ⟨γ₁, γ₂, ha, hb, hAd, hSubV, hSubT, hTWf⟩ := primBin_typing_inv hTy
    have hNew := HasType.primBin op ha (ih hb) hAd
    rcases hTWf with rfl | ⟨_, _, hWfT⟩
    · exact .subUsage hNew hSubV
    · exact .subType (.subUsage hNew hSubV) hSubT hWfT

private theorem upM0K_typing_inv {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec} {P T : ABT}
    (h : HasType E U Ξ σ m γ (mkShift .upM0K P) T)
    (hNotUniv : ∀ l g, ¬ ConvABT E U T (mkUniv l g)) :
    ∃ A₀, HasKProducer E U Ξ σ γ P A₀ ∧ ConvABT E U (mkShift .upM0K A₀) T := by
  generalize hTm : mkShift .upM0K P = tm at h
  induction h using HasType.induct with
  | upM0KTy _ => exact absurd (.refl _) (hNotUniv _ _)
  | upM0K _ _ hP =>
    cases hTm
    exact ⟨_, hP, .refl _⟩
  | subUsage _ hSub ih =>
    obtain ⟨A₀, ht, hc⟩ := ih hNotUniv hTm
    exact ⟨A₀, .subUsage ht hSub, hc⟩
  | subType _ hSub _ ih _ =>
    cases hSub with
    | conv hc =>
      obtain ⟨A₀, ht, hc'⟩ := ih (fun l g he => hNotUniv l g (hc.symm.trans he)) hTm
      exact ⟨A₀, ht, hc'.trans hc⟩
    | univCumul _ hBU _ => exact absurd hBU (hNotUniv _ _)
  | _ => cases hTm

/-- **Force-Thunk Adjoint $\beta$-Preservation in Mode `K` (`betaDownUpK_preserves_hasKProducer`):**
Forcing a thunked single-conclusion `K` producer `mkShift .downM0K (mkShift .upM0K P) ⟶ P`
preserves `HasKProducer`. -/
theorem betaDownUpK_preserves_hasKProducer {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {γ : FIPVec} {P A : ABT}
    (hNoCo : NoCoVars Ξ)
    (h : HasKProducer E U Ξ σ γ (mkShift .downM0K (mkShift .upM0K P)) A) :
    ∃ A₀, ConvABT E U A₀ A ∧ HasKProducer E U Ξ σ γ P A₀ := by
  apply HasKProducer.recOn h
    (motive_1 := fun _ _ _ _ _ _ _ => True)
    (motive_2 := fun Ξ σ γ tm A _ => NoCoVars Ξ →
      mkShift .downM0K (mkShift .upM0K P) = tm →
      ∃ A₀, ConvABT E U A₀ A ∧ HasKProducer E U Ξ σ γ P A₀)
    (motive_3 := fun _ _ _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True)
  all_goals intros
  all_goals first | exact True.intro | exact hNoCo | rfl | skip
  case valToK =>
    rename_i hv _ _ he
    rw [← he] at hv
    cases hasType_isSubstSafe hv
  case forceM0K =>
    rename_i hv _ _ hn he
    cases he
    rw [eraseCoVarsToZero_eq_self hn] at hv
    obtain ⟨A₀, hp, hc⟩ := upM0K_typing_inv hv (fun _ _ => not_conv_nonUniv_univ rfl)
    exact ⟨A₀, shift_conv_inj ⟨by decide, by decide⟩ hc, hp⟩
  case mu =>
    rename_i he
    cases he
  case subUsage =>
    rename_i hSub ih hn he
    obtain ⟨A₀, hc, hp⟩ := ih hn he
    exact ⟨A₀, hc, .subUsage hp hSub⟩

/-- A closed command routed to its continuation remains a producer after
suspension and force. The same producer witnesses each word payload. -/
theorem force_suspended_mu (w : UInt64) :
    let p := mkMu mkWord64Ty (mkKCmdCut .pos (mkPrimLit w) mkWord64Ty (.bvar 0))
    let t := mkShift .downM0K (mkShift .upM0K p)
    StepABT emptyGlobalEnv emptyUnfoldSet t p ∧
    HasKProducer emptyGlobalEnv emptyUnfoldSet [] .one [] t mkWord64Ty ∧
    ∃ A, ConvABT emptyGlobalEnv emptyUnfoldSet A mkWord64Ty ∧
      HasKProducer emptyGlobalEnv emptyUnfoldSet [] .one [] p A := by
  intro p t
  have hw : HasType emptyGlobalEnv emptyUnfoldSet [] .zero .M0 [] mkWord64Ty (mkUniv 0) :=
    .word64Ty trivial (by decide)
  have hp : HasKProducer emptyGlobalEnv emptyUnfoldSet [] .one [] p mkWord64Ty :=
    .mu hw (haltViaCoVar .one w)
  have ht : HasKProducer emptyGlobalEnv emptyUnfoldSet [] .one [] t mkWord64Ty :=
    .forceM0K hw (.upM0K trivial hw hp)
  exact ⟨.betaDownUpK p, ht, betaDownUpK_preserves_hasKProducer trivial ht⟩

/-- For operational steps, subject reduction supplies the second check. -/
theorem HasType.eraseChecked_step {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec} {t t' A : ABT}
    (ht : HasType E U Ξ σ m γ t A)
    (h : StepABT E U t t') (safe : ErasureSafe E U t) :
    ∃ x y, eraseChecked t = some x ∧ eraseChecked t' = some y ∧ RPar E U x y :=
  eraseChecked_commutes_parRed h.toParRed safe ht.erasable (stepABT_preserves_hasType h ht).erasable

/-- An arbitrary well-typed intersection pair projects to two terms with one
successful runtime representation. Recovering the equality by inversion
includes introductions underneath usage subsumption and conversion. -/
theorem HasType.eraseChecked_ipair_beta {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec} {A B w p T : ABT}
    (ht : HasType E U Ξ σ m γ (mkIPair A B w p) T) :
    let t := mkIPair A B w p
    StepABT E U (mkIProjL t) w ∧ StepABT E U (mkIProjR t) p ∧
    ∃ e, eraseChecked (mkIProjL t) = some e ∧ eraseChecked w = some e ∧
      eraseChecked (mkIProjR t) = some e ∧ eraseChecked p = some e := by
  obtain ⟨_, _, _, _, _, _, _, _, hw, hp, hEr, _⟩ := ipair_typing_inv ht
  have left := hw.erasable.checked
  have right := hp.erasable.checked
  rw [← hEr] at right
  exact ⟨.betaIProjL A B w p, .betaIProjR A B w p, eraseABT w, left, left, left, right⟩

/-- Both direct refinement projections preserve typing and erase to the
same code as their reducts, with no assumptions on the witness or proof. -/
theorem HasType.eraseChecked_refinement_beta {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec} {A P w cert : ABT}
    (ht : HasType E U Ξ σ m γ (mkRefineIntro A P w cert) (mkRefined A P)) :
    let t := mkRefineIntro A P w cert
    let p := mkPair .zero (substAt 0 w P) (rename (· + 1) A) cert w
    StepABT E U (mkIProjL t) w ∧ StepABT E U (mkIProjR t) p ∧
    HasType E U Ξ σ m γ w A ∧
    HasType E U Ξ σ m γ p (substAt 0 (mkIProjL t) (mkSigma .zero P (rename (· + 2) A))) ∧
    ∃ e, eraseChecked (mkIProjL t) = some e ∧ eraseChecked w = some e ∧
      eraseChecked (mkIProjR t) = some e ∧ eraseChecked p = some e := by
  unfold mkRefineIntro mkRefined at ht
  obtain ⟨hl, hr, hchecks⟩ := ht.eraseChecked_ipair_beta
  have hL := stepABT_preserves_hasType hl (HasType.isectProjL ht)
  have hR := stepABT_preserves_hasType hr (HasType.isectProjR ht)
  exact ⟨hl, hr, hL, hR, hchecks⟩

end Aurora.Core.DependentTyping

end
