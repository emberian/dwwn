module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.DependentTyping.SubstitutionGrades
import all Aurora.Core.ABTAndCAM.Kernel
import all Aurora.Core.ModesAndGrades

public section

namespace Aurora.Core.DependentTyping

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Judge

theorem substCtx_lengths (arg : ABT) (xs ys : DepCtx) (slot : BinderSlot) :
    (xs ++ [slot] ++ ys).length = xs.length + 1 + ys.length ∧
    (substCtxPrefix arg xs ++ ys).length = xs.length + ys.length := by
  constructor
  · simp only [List.length_append]; rfl
  · simp only [List.length_append, substCtxPrefix_length]

/-- Induction hypothesis for one derivation, before choosing the binder
to eliminate. The live argument is required only at nonzero demand. -/
abbrev Substitutes {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec} {t B : ABT}
    (_h : HasType E U Ξ σ m γ t B) : Prop :=
    ∀ (Ξ_pre Ξ_post : DepCtx) {A_cut arg : ABT} {m_cut : AuroraMode} {q_cut : FIPGrade}
    {γ_arg : FIPVec}
    (_hΞ : Ξ = Ξ_pre ++ [BinderSlot.valVar A_cut m_cut q_cut] ++ Ξ_post)
    (_hArgLen : γ_arg.length = Ξ_post.length)
    (_hArgZero : HasType E U Ξ_post .zero m_cut (zeroFVec Ξ_post.length) arg A_cut)
    (_hArgOne : σ = .one → gradeAt Ξ_pre.length γ ≠ .zero →
               HasType E U Ξ_post .one m_cut γ_arg arg A_cut)
    (_hSubstOk : ValidFVec σ (Ξ_pre.length + Ξ_post.length)
                  (outSubstFVec σ Ξ_pre.length Ξ_post.length γ_arg γ)),
    HasType E U (substCtxPrefix arg Ξ_pre ++ Ξ_post) σ m
      (outSubstFVec σ Ξ_pre.length Ξ_post.length γ_arg γ)
      (substAt Ξ_pre.length arg t) (substAt Ξ_pre.length arg B)

theorem Substitutes.var {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ₀ : Stratum} {m m₀ : AuroraMode} {i : Nat}
    {A₀ : ABT} {q₀ g : FIPGrade} {l : Nat} {gProp : Bool}
    (hNoCo : NoCoVars Ξ)
    (hMode : m ≠ .K)
    (hLk : Ξ[i]? = some (.valVar A₀ m₀ q₀))
    (hSame : m₀ = m)
    (hFlow : AuroraMode.CanFlowRuntime m₀ m = true)
    (hq : q₀ ≠ .bot)
    (hgOk : (match σ₀ with
             | .zero => g == .zero
             | .one  => decide (g ≠ .zero) && subDemand g q₀) = true)
    (hWf : HasType E U Ξ .zero m (zeroFVec Ξ.length)
               (ABT.rename (· + (i + 1)) A₀) (mkUniv l gProp))
    (subWf : Substitutes hWf) :
    Substitutes (@HasType.var E U Ξ σ₀ m m₀ i A₀ q₀ g l gProp
      hNoCo hMode hLk hSame hFlow hq hgOk hWf) := by
  intro Ξ_pre Ξ_post A_cut arg m_cut q_cut γ_arg hΞ hArgLen hArgZero hArgOne hSubstOk
  subst hΞ
  have hNoCoPre : NoCoVars (substCtxPrefix arg Ξ_pre) :=
    noCoVars_substCtxPrefix arg (noCoVars_append.mp (noCoVars_append.mp hNoCo).1).1
  have hNoCoPost : NoCoVars Ξ_post := (noCoVars_append.mp hNoCo).2
  have hNoCo' : NoCoVars (substCtxPrefix arg Ξ_pre ++ Ξ_post) :=
    noCoVars_append.mpr ⟨hNoCoPre, hNoCoPost⟩
  obtain ⟨hLenOld, hLenNew⟩ := substCtx_lengths arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut)
  have ihWf := subWf Ξ_pre Ξ_post rfl hArgLen hArgZero
    (fun h => by cases h) (validFVec_zeroFVec .zero _)
  dsimp only [outSubstFVec] at ihWf
  rw [← hLenNew] at ihWf
  by_cases hlt : i < Ξ_pre.length
  · rw [substAt_bvar_lt _ _ _ hlt]
    obtain ⟨A₁, hLk1, hEq1⟩ :=
      lookup_subst_valVar_lt arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut) hlt hLk
    rw [← hEq1] at ihWf ⊢
    cases σ₀ with
    | zero =>
      dsimp only [outSubstFVec]; rw [← hLenNew]
      exact .var hNoCo' hMode hLk1 hSame hFlow hq hgOk ihWf
    | one =>
      dsimp only [outSubstFVec]
      rw [hLenOld, substFVecAt_unitFVec_lt _ _ _ _ hArgLen hlt, ← hLenNew]
      exact .var hNoCo' hMode hLk1 hSame hFlow hq hgOk ihWf
  · by_cases heq : i = Ξ_pre.length
    · subst heq
      have hAt : (Ξ_pre ++ [BinderSlot.valVar A_cut m_cut q_cut] ++ Ξ_post)[Ξ_pre.length]? =
          some (.valVar A_cut m_cut q_cut) := by
        rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      rw [hAt] at hLk
      injection hLk with hSl; injection hSl with hAEq hMEq hQEq
      subst hAEq; subst hMEq; subst hQEq; subst hSame
      rw [substAt_bvar_eq, substAt_rename_shift_gt Ξ_pre.length (Ξ_pre.length + 1) (by omega),
          Nat.add_sub_cancel]
      cases σ₀ with
      | zero =>
        have hw0 := weakenPrefix_hasType (substCtxPrefix arg Ξ_pre) hNoCoPre hArgZero
        simp only [substCtxPrefix_length] at hw0
        have hZ : zeroFVec Ξ_pre.length ++ zeroFVec Ξ_post.length =
            zeroFVec (Ξ_pre.length + Ξ_post.length) := by
          exact List.replicate_append_replicate
        rw [hZ] at hw0
        exact hw0
      | one =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hgOk
        have hGradeAt : gradeAt Ξ_pre.length (unitFVec (Ξ_pre.length + 1 + Ξ_post.length) Ξ_pre.length g) = g :=
          gradeAt_unitFVec_eq _ _ g
        have hArg1 := hArgOne rfl (by rw [hLenOld, hGradeAt]; exact hgOk.1)
        have hw1 := weakenPrefix_hasType (substCtxPrefix arg Ξ_pre) hNoCoPre hArg1
        simp only [substCtxPrefix_length] at hw1
        dsimp only [outSubstFVec] at hSubstOk ⊢
        rw [hLenOld, substFVecAt_unitFVec_eq _ _ g hArgLen] at hSubstOk ⊢
        have hgNotBot : g ≠ .bot := (subDemand_ne_bot hgOk.2).1
        cases hUg : usageOfGrade g with
        | zero =>
          exfalso
          revert hUg; have hgz := hgOk.1; cases g <;> intros <;> contradiction
        | bot =>
          exfalso
          revert hUg; cases g <;> intros <;> contradiction
        | one =>
          rw [scaleFVec_one]
          exact hw1
        | omega =>
          have hScOmega : ValidFVec .one Ξ_post.length (scaleFVec .omega γ_arg) := by
            rw [hUg] at hSubstOk
            have hSp := subFVec_split Ξ_pre.length hSubstOk
            obtain ⟨α', β', α, β, hEq1, hEq2, hSubA, hSubB⟩ := hSp
            have hLα : α.length = Ξ_pre.length := (subFVec_lengths hSubA).2
            have hL0 : (zeroFVec Ξ_pre.length).length = Ξ_pre.length := List.length_replicate
            have hTlEq : β = scaleFVec .omega γ_arg :=
              (List.append_inj hEq2 (hL0.trans hLα.symm)).2.symm
            rw [← hTlEq]
            exact (subFVec_valid_ends hSubB).2
          exact .subUsage hw1 (by
            rw [hLenNew]
            exact subFVec_append (validFVec_zeroFVec .one Ξ_pre.length)
              (subFVec_into_omega_scale hScOmega))
    · have hgt : Ξ_pre.length < i := by omega
      rw [substAt_bvar_gt _ _ _ hgt]
      have hLk1 := lookup_subst_valVar_gt arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut) hgt hLk
      have hTyEq : substAt Ξ_pre.length arg (ABT.rename (· + (i + 1)) A₀) =
          ABT.rename (· + ((i - 1) + 1)) A₀ := by
        rw [substAt_rename_shift_gt Ξ_pre.length (i + 1) (by omega)]
        have hAr : i + 1 - 1 = (i - 1) + 1 := by omega
        rw [hAr]
      rw [hTyEq] at ihWf ⊢
      cases σ₀ with
      | zero =>
        dsimp only [outSubstFVec]; rw [← hLenNew]
        exact .var hNoCo' hMode hLk1 hSame hFlow hq hgOk ihWf
      | one =>
        dsimp only [outSubstFVec]
        rw [hLenOld, substFVecAt_unitFVec_gt _ _ _ _ hArgLen hgt, ← hLenNew]
        exact .var hNoCo' hMode hLk1 hSame hFlow hq hgOk ihWf

theorem Substitutes.lam {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec} {q d : FIPGrade}
    {A₀ B₀ bd : ABT} {l₁ l₂ : Nat} {g : Bool}
    (hq : q ≠ .bot)
    (hHead : headDemandOk σ d q = true)
    (hA : HasType E U Ξ .zero m (zeroFVec Ξ.length) A₀ (mkUniv l₁ g))
    (hB : HasType E U ((.valVar A₀ m q) :: Ξ) .zero m (.zero :: zeroFVec Ξ.length) B₀ (mkUniv l₂ g))
    (hBody : HasType E U ((.valVar A₀ m q) :: Ξ) σ m (d :: γ) bd B₀)
    (subA : Substitutes hA) (subB : Substitutes hB) (subBody : Substitutes hBody) :
    Substitutes (@HasType.lam E U Ξ σ m γ q d A₀ B₀ bd l₁ l₂ g
      hq hHead hA hB hBody) := by
  intro Ξ_pre Ξ_post A_cut arg m_cut q_cut γ_arg hΞ hArgLen hArgZero hArgOne hSubstOk
  subst hΞ
  have hZ0 := outSubstFVec_zero .zero arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut) hArgLen
  have ihA := subA Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _)
  rw [hZ0] at ihA
  have ihB := subB ((.valVar A₀ m q) :: Ξ_pre) Ξ_post rfl hArgLen hArgZero
    (fun h => by cases h) (validFVec_zeroFVec .zero _)
  rw [List.length_cons, outSubstFVec_cons .zero .zero _ _ _ _ (fun _ => rfl), hZ0] at ihB
  have hdZ : σ == .zero → d = .zero := by
    intro hσ; cases σ with | zero => exact eq_of_beq hHead | one => cases hσ
  have hConsOk : ValidFVec σ ((Ξ_pre.length + 1) + Ξ_post.length)
      (outSubstFVec σ (Ξ_pre.length + 1) Ξ_post.length γ_arg (d :: γ)) := by
    rw [outSubstFVec_cons σ d _ _ _ _ hdZ]
    have h1 : (Ξ_pre.length + 1) + Ξ_post.length = (Ξ_pre.length + Ξ_post.length) + 1 := by omega
    rw [h1]
    cases (hasType_invariants hBody).2.2.1 with
    | cons hdOk _ => exact .cons hdOk hSubstOk
  have ihBody := subBody ((.valVar A₀ m q) :: Ξ_pre) Ξ_post rfl hArgLen hArgZero
    (fun hσ hne => hArgOne hσ hne) hConsOk
  simp only [List.length_cons] at ihBody
  rw [outSubstFVec_cons σ d _ _ _ _ hdZ] at ihBody
  have hLamEq : substAt Ξ_pre.length arg (mkLam q A₀ bd) =
      mkLam q (substAt Ξ_pre.length arg A₀) (substAt (Ξ_pre.length + 1) arg bd) := by
    simp [mkLam, mkGradeTagNode, substAt, ABT.subst, substKids, liftSubst_substAtEnv]
  have hPiEq : substAt Ξ_pre.length arg (mkPi q A₀ B₀) =
      mkPi q (substAt Ξ_pre.length arg A₀) (substAt (Ξ_pre.length + 1) arg B₀) := by
    simp [mkPi, mkScope1, substAt, ABT.subst, substKids, liftSubst_substAtEnv]
  rw [hLamEq, hPiEq]
  exact .lam hq hHead ihA ihB ihBody

theorem Substitutes.app {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ₁ γ₂ : FIPVec} {q : FIPGrade}
    {A₀ B₀ f₀ a₀ : ABT}
    (hq : q ≠ .bot)
    (hf : HasType E U Ξ σ m γ₁ f₀ (mkPi q A₀ B₀))
    (ha : HasType E U Ξ (argStratum σ q) m γ₂ a₀ A₀)
    (hScOk : ValidFVec σ Ξ.length (scaleFVec (effUsage σ q) γ₂))
    (hAdOk : ValidFVec σ Ξ.length (addFVec γ₁ (scaleFVec (effUsage σ q) γ₂)))
    (subf : Substitutes hf) (suba : Substitutes ha) :
    Substitutes (@HasType.app E U Ξ σ m γ₁ γ₂ q A₀ B₀ f₀ a₀
      hq hf ha hScOk hAdOk) := by
  intro Ξ_pre Ξ_post A_cut arg m_cut q_cut γ_arg hΞ hArgLen hArgZero hArgOne hSubstOk
  subst hΞ
  obtain ⟨hLenOld, hLenNew⟩ := substCtx_lengths arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut)
  have hL1 : γ₁.length = Ξ_pre.length + 1 + Ξ_post.length := by
    rw [(subFVec_lengths (hasType_invariants hf).2.2.1).1, hLenOld]
  have hL2 : γ₂.length = Ξ_pre.length + 1 + Ξ_post.length := by
    rw [(subFVec_lengths (hasType_invariants ha).2.2.1).1, hLenOld]
  have hLSc : (scaleFVec (effUsage σ q) γ₂).length = Ξ_pre.length + 1 + Ξ_post.length := by
    simp [scaleFVec, hL2]
  obtain ⟨hEqAdd, hV1, hVSc, hImp1, hImpSc⟩ :=
    outSubstFVec_add_split σ Ξ_pre.length Ξ_post.length hArgLen hL1 hLSc
      (hLenOld ▸ hAdOk) hSubstOk
  obtain ⟨hEqSc, hV2, hImp2⟩ :=
    outSubstFVec_scale_split σ q hq Ξ_pre.length Ξ_post.length hArgLen hL2
      (hLenOld ▸ hScOk) hVSc
  have ihf := subf Ξ_pre Ξ_post rfl hArgLen hArgZero
    (fun hσ hne => hArgOne hσ (hImp1 hσ hne)) hV1
  have hPiEq : substAt Ξ_pre.length arg (mkPi q A₀ B₀) =
      mkPi q (substAt Ξ_pre.length arg A₀) (substAt (Ξ_pre.length + 1) arg B₀) := by
    simp [mkPi, mkScope1, substAt, ABT.subst, substKids, liftSubst_substAtEnv]
  rw [hPiEq] at ihf
  have iha := suba Ξ_pre Ξ_post rfl hArgLen hArgZero
    (fun hσa hne => by
      obtain ⟨hσ, hneSc⟩ := hImp2 hσa hne
      exact hArgOne hσ (hImpSc hσ hneSc)) hV2
  rw [hEqAdd, hEqSc, substAt_substAt0_comm Ξ_pre.length arg a₀ B₀]
  simp only [mkApp, substAt, ABT.subst, substKids, liftSubst_zero]
  exact .app hq ihf iha
    (by rw [hLenNew, ← hEqSc]; exact hVSc)
    (by rw [hLenNew, ← hEqSc, ← hEqAdd]; exact hSubstOk)

theorem Substitutes.coLam {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec} {q d : FIPGrade}
    {A₀ B₀ bd : ABT} {l₁ l₂ : Nat} {g : Bool}
    (hq : q ≠ .bot)
    (hHead : headDemandOk σ d q = true)
    (hA : HasType E U Ξ .zero m (zeroFVec Ξ.length) A₀ (mkUniv l₁ false))
    (hB : HasType E U ((.valVar (mkCoThunkTy A₀) m q) :: Ξ) .zero m
            (.zero :: zeroFVec Ξ.length) B₀ (mkUniv l₂ g))
    (hBody : HasType E U ((.valVar (mkCoThunkTy A₀) m q) :: Ξ) σ m (d :: γ) bd B₀)
    (subA : Substitutes hA) (subB : Substitutes hB) (subBody : Substitutes hBody) :
    Substitutes (@HasType.coLam E U Ξ σ m γ q d A₀ B₀ bd l₁ l₂ g
      hq hHead hA hB hBody) := by
  intro Ξ_pre Ξ_post A_cut arg m_cut q_cut γ_arg hΞ hArgLen hArgZero hArgOne hSubstOk
  subst hΞ
  have hZ0 := outSubstFVec_zero .zero arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut) hArgLen
  have ihA := subA Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _)
  rw [hZ0] at ihA
  have ihB := subB ((.valVar (mkCoThunkTy A₀) m q) :: Ξ_pre) Ξ_post rfl
    hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _)
  rw [List.length_cons, outSubstFVec_cons .zero .zero _ _ _ _ (fun _ => rfl), hZ0] at ihB
  have hdZ : σ == .zero → d = .zero := by
    intro hσ; cases σ with | zero => exact eq_of_beq hHead | one => cases hσ
  have hConsOk : ValidFVec σ ((Ξ_pre.length + 1) + Ξ_post.length)
      (outSubstFVec σ (Ξ_pre.length + 1) Ξ_post.length γ_arg (d :: γ)) := by
    rw [outSubstFVec_cons σ d _ _ _ _ hdZ]
    have h1 : (Ξ_pre.length + 1) + Ξ_post.length = (Ξ_pre.length + Ξ_post.length) + 1 := by omega
    rw [h1]
    cases (hasType_invariants hBody).2.2.1 with
    | cons hdOk _ => exact .cons hdOk hSubstOk
  have ihBody := subBody ((.valVar (mkCoThunkTy A₀) m q) :: Ξ_pre) Ξ_post rfl
    hArgLen hArgZero (fun hσ hne => hArgOne hσ hne) hConsOk
  simp only [List.length_cons] at ihBody
  rw [outSubstFVec_cons σ d _ _ _ _ hdZ] at ihBody
  have hLamEq : substAt Ξ_pre.length arg (mkCoLam q A₀ bd) =
      mkCoLam q (substAt Ξ_pre.length arg A₀) (substAt (Ξ_pre.length + 1) arg bd) := by
    simp [mkCoLam, mkGradeTagNode, substAt, ABT.subst, substKids, liftSubst_substAtEnv]
  have hCoPiEq : substAt Ξ_pre.length arg (mkCoPi q A₀ B₀) =
      mkCoPi q (substAt Ξ_pre.length arg A₀) (substAt (Ξ_pre.length + 1) arg B₀) := by
    simp [mkCoPi, mkScope1, substAt, ABT.subst, substKids, liftSubst_substAtEnv]
  rw [hLamEq, hCoPiEq]
  simp only [substCtxPrefix, substSlot, mkCoThunkTy, mkShift, substAt, ABT.subst, substKids, liftSubst_zero] at ihB ihBody
  exact .coLam hq hHead ihA ihB ihBody

theorem Substitutes.coApp {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ₁ γ₂ : FIPVec} {q : FIPGrade}
    {A₀ B₀ coProc a₀ : ABT}
    (hq : q ≠ .bot)
    (hf : HasType E U Ξ σ m γ₁ coProc (mkCoPi q A₀ B₀))
    (ha : HasType E U Ξ (argStratum σ q) m γ₂ a₀ (mkCoThunkTy A₀))
    (hScOk : ValidFVec σ Ξ.length (scaleFVec (effUsage σ q) γ₂))
    (hAdOk : ValidFVec σ Ξ.length (addFVec γ₁ (scaleFVec (effUsage σ q) γ₂)))
    (subf : Substitutes hf) (suba : Substitutes ha) :
    Substitutes (@HasType.coApp E U Ξ σ m γ₁ γ₂ q A₀ B₀ coProc a₀
      hq hf ha hScOk hAdOk) := by
  intro Ξ_pre Ξ_post A_cut arg m_cut q_cut γ_arg hΞ hArgLen hArgZero hArgOne hSubstOk
  subst hΞ
  obtain ⟨hLenOld, hLenNew⟩ := substCtx_lengths arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut)
  have hL1 : γ₁.length = Ξ_pre.length + 1 + Ξ_post.length := by
    rw [(subFVec_lengths (hasType_invariants hf).2.2.1).1, hLenOld]
  have hL2 : γ₂.length = Ξ_pre.length + 1 + Ξ_post.length := by
    rw [(subFVec_lengths (hasType_invariants ha).2.2.1).1, hLenOld]
  have hLSc : (scaleFVec (effUsage σ q) γ₂).length = Ξ_pre.length + 1 + Ξ_post.length := by
    simp [scaleFVec, hL2]
  obtain ⟨hEqAdd, hV1, hVSc, hImp1, hImpSc⟩ :=
    outSubstFVec_add_split σ Ξ_pre.length Ξ_post.length hArgLen hL1 hLSc
      (hLenOld ▸ hAdOk) hSubstOk
  obtain ⟨hEqSc, hV2, hImp2⟩ :=
    outSubstFVec_scale_split σ q hq Ξ_pre.length Ξ_post.length hArgLen hL2
      (hLenOld ▸ hScOk) hVSc
  have ihf := subf Ξ_pre Ξ_post rfl hArgLen hArgZero
    (fun hσ hne => hArgOne hσ (hImp1 hσ hne)) hV1
  have hCoPiEq : substAt Ξ_pre.length arg (mkCoPi q A₀ B₀) =
      mkCoPi q (substAt Ξ_pre.length arg A₀) (substAt (Ξ_pre.length + 1) arg B₀) := by
    simp [mkCoPi, mkScope1, substAt, ABT.subst, substKids, liftSubst_substAtEnv]
  rw [hCoPiEq] at ihf
  have iha := suba Ξ_pre Ξ_post rfl hArgLen hArgZero
    (fun hσa hne => by
      obtain ⟨hσ, hneSc⟩ := hImp2 hσa hne
      exact hArgOne hσ (hImpSc hσ hneSc)) hV2
  rw [hEqAdd, hEqSc, substAt_substAt0_comm Ξ_pre.length arg a₀ B₀]
  simp only [mkCoApp, substAt, ABT.subst, substKids, liftSubst_zero]
  simp only [mkCoThunkTy, mkShift, substAt, ABT.subst, substKids, liftSubst_zero] at iha
  exact .coApp hq ihf iha
    (by rw [hLenNew, ← hEqSc]; exact hVSc)
    (by rw [hLenNew, ← hEqSc, ← hEqAdd]; exact hSubstOk)

theorem Substitutes.pair {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ₁ γ₂ : FIPVec} {q : FIPGrade}
    {A₀ B₀ a₀ b₀ : ABT} {l₁ l₂ : Nat} {g : Bool}
    (hq : q ≠ .bot)
    (hA : HasType E U Ξ .zero m (zeroFVec Ξ.length) A₀ (mkUniv l₁ g))
    (hB : HasType E U ((.valVar A₀ m q) :: Ξ) .zero m (.zero :: zeroFVec Ξ.length) B₀ (mkUniv l₂ g))
    (ha : HasType E U Ξ (argStratum σ q) m γ₁ a₀ A₀)
    (hb : HasType E U Ξ σ m γ₂ b₀ (substAt 0 a₀ B₀))
    (hScOk : ValidFVec σ Ξ.length (scaleFVec (effUsage σ q) γ₁))
    (hAdOk : ValidFVec σ Ξ.length (addFVec (scaleFVec (effUsage σ q) γ₁) γ₂))
    (subA : Substitutes hA) (subB : Substitutes hB) (suba : Substitutes ha) (subb : Substitutes hb) :
    Substitutes (@HasType.pair E U Ξ σ m γ₁ γ₂ q A₀ B₀ a₀ b₀ l₁ l₂ g
      hq hA hB ha hb hScOk hAdOk) := by
  intro Ξ_pre Ξ_post A_cut arg m_cut q_cut γ_arg hΞ hArgLen hArgZero hArgOne hSubstOk
  subst hΞ
  have hZ0 := outSubstFVec_zero .zero arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut) hArgLen
  have ihA := subA Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _)
  rw [hZ0] at ihA
  have ihB := subB ((.valVar A₀ m q) :: Ξ_pre) Ξ_post rfl hArgLen hArgZero
    (fun h => by cases h) (validFVec_zeroFVec .zero _)
  rw [List.length_cons, outSubstFVec_cons .zero .zero _ _ _ _ (fun _ => rfl), hZ0] at ihB
  obtain ⟨hLenOld, hLenNew⟩ := substCtx_lengths arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut)
  have hL1 : γ₁.length = Ξ_pre.length + 1 + Ξ_post.length := by
    rw [(subFVec_lengths (hasType_invariants ha).2.2.1).1, hLenOld]
  have hL2 : γ₂.length = Ξ_pre.length + 1 + Ξ_post.length := by
    rw [(subFVec_lengths (hasType_invariants hb).2.2.1).1, hLenOld]
  have hLSc : (scaleFVec (effUsage σ q) γ₁).length = Ξ_pre.length + 1 + Ξ_post.length := by
    simp [scaleFVec, hL1]
  obtain ⟨hEqAdd, hVSc, hV2, hImpSc, hImp2⟩ :=
    outSubstFVec_add_split σ Ξ_pre.length Ξ_post.length hArgLen hLSc hL2
      (hLenOld ▸ hAdOk) hSubstOk
  obtain ⟨hEqSc, hV1, hImp1⟩ :=
    outSubstFVec_scale_split σ q hq Ξ_pre.length Ξ_post.length hArgLen hL1
      (hLenOld ▸ hScOk) hVSc
  have iha := suba Ξ_pre Ξ_post rfl hArgLen hArgZero
    (fun hσa hne => by
      obtain ⟨hσ, hneSc⟩ := hImp1 hσa hne
      exact hArgOne hσ (hImpSc hσ hneSc)) hV1
  have ihb := subb Ξ_pre Ξ_post rfl hArgLen hArgZero
    (fun hσ hne => hArgOne hσ (hImp2 hσ hne)) hV2
  rw [substAt_substAt0_comm Ξ_pre.length arg a₀ B₀] at ihb
  have hPairEq : substAt Ξ_pre.length arg (mkPair q A₀ B₀ a₀ b₀) =
      mkPair q (substAt Ξ_pre.length arg A₀) (substAt (Ξ_pre.length + 1) arg B₀)
        (substAt Ξ_pre.length arg a₀) (substAt Ξ_pre.length arg b₀) := by
    simp [mkPair, mkScope1, substAt, ABT.subst, substKids, liftSubst_substAtEnv]
  have hSigEq : substAt Ξ_pre.length arg (mkSigma q A₀ B₀) =
      mkSigma q (substAt Ξ_pre.length arg A₀) (substAt (Ξ_pre.length + 1) arg B₀) := by
    simp [mkSigma, mkScope1, substAt, ABT.subst, substKids, liftSubst_substAtEnv]
  rw [hPairEq, hSigEq, hEqAdd, hEqSc]
  exact .pair hq ihA ihB iha ihb
    (by rw [hLenNew, ← hEqSc]; exact hVSc)
    (by rw [hLenNew, ← hEqSc, ← hEqAdd]; exact hSubstOk)

theorem Substitutes.letPair {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ_s γ_b : FIPVec}
    {pol : SysDPolarity} {q d_a d_b : FIPGrade}
    {A₀ B₀ M₀ s₀ bd : ABT} {l₁ l₂ l₃ : Nat} {g₁ g₂ : Bool}
    (hDep : m.capabilities.allowsDepElim = true)
    (hq : q ≠ .bot)
    (hHa : headDemandOk σ d_a q = true)
    (hHb : headDemandOk σ d_b .lin = true)
    (hA : HasType E U Ξ .zero m (zeroFVec Ξ.length) A₀ (mkUniv l₁ g₁))
    (hB : HasType E U ((.valVar A₀ m q) :: Ξ) .zero m (.zero :: zeroFVec Ξ.length) B₀ (mkUniv l₂ g₁))
    (hM : HasType E U ((.valVar (mkSigma q A₀ B₀) m .lin) :: Ξ) .zero m
            (.zero :: zeroFVec Ξ.length) M₀ (mkUniv l₃ g₂))
    (hScrut : HasType E U Ξ σ m γ_s s₀ (mkSigma q A₀ B₀))
    (hBody : HasType E U
               ((.valVar B₀ m .lin) :: (.valVar A₀ m q) :: Ξ) σ m
               (d_b :: d_a :: γ_b) bd (pairMotiveABT q A₀ B₀ M₀))
    (hAdOk : ValidFVec σ Ξ.length (addFVec γ_s γ_b))
    (subA : Substitutes hA) (subB : Substitutes hB) (subM : Substitutes hM) (subScrut : Substitutes
    hScrut) (subBody : Substitutes hBody) :
    Substitutes (@HasType.letPair E U Ξ σ m γ_s γ_b pol q d_a d_b A₀ B₀ M₀ s₀ bd l₁ l₂ l₃ g₁ g₂
      hDep hq hHa hHb hA hB hM hScrut hBody hAdOk) := by
  intro Ξ_pre Ξ_post A_cut arg m_cut q_cut γ_arg hΞ hArgLen hArgZero hArgOne hSubstOk
  subst hΞ
  have hZ0 := outSubstFVec_zero .zero arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut) hArgLen
  have ihA := subA Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _)
  rw [hZ0] at ihA
  have ihB := subB ((.valVar A₀ m q) :: Ξ_pre) Ξ_post rfl hArgLen hArgZero
    (fun h => by cases h) (validFVec_zeroFVec .zero _)
  rw [List.length_cons, outSubstFVec_cons .zero .zero _ _ _ _ (fun _ => rfl), hZ0] at ihB
  have hSigEq : substAt Ξ_pre.length arg (mkSigma q A₀ B₀) =
      mkSigma q (substAt Ξ_pre.length arg A₀) (substAt (Ξ_pre.length + 1) arg B₀) := by
    simp [mkSigma, mkScope1, substAt, ABT.subst, substKids, liftSubst_substAtEnv]
  have ihM := subM ((.valVar (mkSigma q A₀ B₀) m .lin) :: Ξ_pre) Ξ_post rfl
    hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _)
  rw [List.length_cons, outSubstFVec_cons .zero .zero _ _ _ _ (fun _ => rfl), hZ0] at ihM
  change HasType E U
    ((.valVar (substAt Ξ_pre.length arg (mkSigma q A₀ B₀)) m .lin) :: _) .zero m _ _ _ at ihM
  rw [hSigEq] at ihM
  obtain ⟨hLenOld, hLenNew⟩ := substCtx_lengths arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut)
  have hLs : γ_s.length = Ξ_pre.length + 1 + Ξ_post.length := by
    rw [(subFVec_lengths (hasType_invariants hScrut).2.2.1).1, hLenOld]
  have hLb : γ_b.length = Ξ_pre.length + 1 + Ξ_post.length := by
    have h1 := (subFVec_lengths (hasType_invariants hBody).2.2.1).1
    simp only [List.length_cons, List.length_append, List.length_nil] at h1; omega
  obtain ⟨hEqAdd, hVs, hVb, hImpS, hImpB⟩ :=
    outSubstFVec_add_split σ Ξ_pre.length Ξ_post.length hArgLen hLs hLb
      (hLenOld ▸ hAdOk) hSubstOk
  have ihS := subScrut Ξ_pre Ξ_post rfl hArgLen hArgZero
    (fun hσ hne => hArgOne hσ (hImpS hσ hne)) hVs
  rw [hSigEq] at ihS
  have hdaZ : σ == .zero → d_a = .zero := by
    intro hσ; cases σ with | zero => exact eq_of_beq hHa | one => cases hσ
  have hdbZ : σ == .zero → d_b = .zero := by
    intro hσ; cases σ with | zero => exact eq_of_beq hHb | one => cases hσ
  have hCons2Ok : ValidFVec σ ((Ξ_pre.length + 2) + Ξ_post.length)
      (outSubstFVec σ (Ξ_pre.length + 2) Ξ_post.length γ_arg (d_b :: d_a :: γ_b)) := by
    rw [outSubstFVec_cons σ d_b _ _ _ _ hdbZ, outSubstFVec_cons σ d_a _ _ _ _ hdaZ]
    have h1 : (Ξ_pre.length + 2) + Ξ_post.length = (Ξ_pre.length + Ξ_post.length) + 1 + 1 := by omega
    rw [h1]
    cases (hasType_invariants hBody).2.2.1 with
    | cons hdbOk tl1 =>
      cases tl1 with
      | cons hdaOk _ => exact .cons hdbOk (.cons hdaOk hVb)
  have ihBd := subBody ((.valVar B₀ m .lin) :: (.valVar A₀ m q) :: Ξ_pre) Ξ_post rfl
    hArgLen hArgZero (fun hσ hne => hArgOne hσ (hImpB hσ hne)) hCons2Ok
  simp only [List.length_cons] at ihBd
  rw [outSubstFVec_cons σ d_b _ _ _ _ hdbZ, outSubstFVec_cons σ d_a _ _ _ _ hdaZ] at ihBd
  have hMotEq : substAt (Ξ_pre.length + 2) arg (pairMotiveABT q A₀ B₀ M₀) =
      pairMotiveABT q (substAt Ξ_pre.length arg A₀)
        (substAt (Ξ_pre.length + 1) arg B₀) (substAt (Ξ_pre.length + 1) arg M₀) := by
    unfold substAt
    rw [← liftSubst_substAtEnv 2 Ξ_pre.length arg, ← liftSubst_substAtEnv 1 Ξ_pre.length arg]
    exact subst_pairMotive (substAtEnv Ξ_pre.length arg) q A₀ B₀ M₀
  change HasType E U
    ((.valVar (substAt (Ξ_pre.length + 1) arg B₀) m .lin) ::
      (.valVar (substAt Ξ_pre.length arg A₀) m q) :: _) σ m _
    (substAt (Ξ_pre.length + 2) arg bd)
    (substAt (Ξ_pre.length + 2) arg (pairMotiveABT q A₀ B₀ M₀)) at ihBd
  rw [hMotEq] at ihBd
  have hLpEq : substAt Ξ_pre.length arg (mkLetPair pol s₀ M₀ bd) =
      mkLetPair pol (substAt Ξ_pre.length arg s₀)
        (substAt (Ξ_pre.length + 1) arg M₀) (substAt (Ξ_pre.length + 2) arg bd) := by
    simp [mkLetPair, substAt, ABT.subst, substKids, liftSubst_substAtEnv]
  rw [hLpEq, substAt_substAt0_comm Ξ_pre.length arg s₀ M₀, hEqAdd]
  exact .letPair hDep hq hHa hHb ihA ihB ihM ihS ihBd
    (by rw [hLenNew, ← hEqAdd]; exact hSubstOk)

end Aurora.Core.DependentTyping

end
