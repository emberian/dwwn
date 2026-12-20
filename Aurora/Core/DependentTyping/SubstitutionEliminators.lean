module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.DependentTyping.SubstitutionBinders
import all Aurora.Core.ABTAndCAM.Kernel
import all Aurora.Core.ModesAndGrades

public section

namespace Aurora.Core.DependentTyping

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Judge

theorem Substitutes.eqElim {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec}
    {A₀ u₀ v₀ p₀ M₀ r₀ : ABT} {l₁ l₂ : Nat} {g₁ g₂ : Bool}
    (hDep : m.capabilities.allowsDepElim = true)
    (hA : HasType E U Ξ .zero m (zeroFVec Ξ.length) A₀ (mkUniv l₁ g₁))
    (hu : HasType E U Ξ .zero m (zeroFVec Ξ.length) u₀ A₀)
    (hv : HasType E U Ξ .zero m (zeroFVec Ξ.length) v₀ A₀)
    (hP : HasType E U Ξ .zero m (zeroFVec Ξ.length) p₀ (mkEq A₀ u₀ v₀))
    (hM : HasType E U ((.valVar A₀ m .zero) :: Ξ) .zero m
            (.zero :: zeroFVec Ξ.length) M₀ (mkUniv l₂ g₂))
    (hRefl : HasType E U Ξ σ m γ r₀ (substAt 0 u₀ M₀))
    (subA : Substitutes hA) (subu : Substitutes hu) (subv : Substitutes hv) (subP : Substitutes hP)
    (subM : Substitutes hM) (subRefl : Substitutes hRefl) :
    Substitutes (@HasType.eqElim E U Ξ σ m γ A₀ u₀ v₀ p₀ M₀ r₀ l₁ l₂ g₁ g₂
      hDep hA hu hv hP hM hRefl) := by
  intro Ξ_pre Ξ_post A_cut arg m_cut q_cut γ_arg hΞ hArgLen hArgZero hArgOne hSubstOk
  subst hΞ
  have hZ0 := outSubstFVec_zero .zero arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut) hArgLen
  have ihA := subA Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _)
  rw [hZ0] at ihA
  have ihu := subu Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _)
  rw [hZ0] at ihu
  have ihv := subv Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _)
  rw [hZ0] at ihv
  have ihP := subP Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _)
  rw [hZ0] at ihP
  have ihM := subM ((.valVar A₀ m .zero) :: Ξ_pre) Ξ_post rfl hArgLen hArgZero
    (fun h => by cases h) (validFVec_zeroFVec .zero _)
  rw [List.length_cons, outSubstFVec_cons .zero .zero _ _ _ _ (fun _ => rfl), hZ0] at ihM
  have ihR := subRefl Ξ_pre Ξ_post rfl hArgLen hArgZero hArgOne hSubstOk
  rw [substAt_substAt0_comm Ξ_pre.length arg u₀ M₀] at ihR
  have hEqEl : substAt Ξ_pre.length arg (mkEqElim p₀ M₀ r₀) =
      mkEqElim (substAt Ξ_pre.length arg p₀)
        (substAt (Ξ_pre.length + 1) arg M₀) (substAt Ξ_pre.length arg r₀) := by
    simp [mkEqElim, substAt, ABT.subst, substKids, liftSubst_substAtEnv]
  rw [hEqEl, substAt_substAt0_comm Ξ_pre.length arg v₀ M₀]
  simp only [mkEq, substAt, ABT.subst, substKids, liftSubst_zero] at ihP
  exact .eqElim hDep ihA ihu ihv ihP ihM ihR

theorem Substitutes.isectIntro {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec}
    {A₀ B₀ w₀ p₀ : ABT} {l₁ l₂ : Nat} {g : Bool}
    (hA : HasType E U Ξ .zero m (zeroFVec Ξ.length) A₀ (mkUniv l₁ g))
    (hB : HasType E U ((.valVar A₀ m .omega) :: Ξ) .zero m
            (.zero :: zeroFVec Ξ.length) B₀ (mkUniv l₂ g))
    (hw : HasType E U Ξ σ m γ w₀ A₀)
    (hp : HasType E U Ξ σ m γ p₀ (substAt 0 w₀ B₀))
    (hEr : eraseABT w₀ = eraseABT p₀)
    (subA : Substitutes hA) (subB : Substitutes hB) (subw : Substitutes hw) (subp : Substitutes hp) :
    Substitutes (@HasType.isectIntro E U Ξ σ m γ A₀ B₀ w₀ p₀ l₁ l₂ g
      hA hB hw hp hEr) := by
  intro Ξ_pre Ξ_post A_cut arg m_cut q_cut γ_arg hΞ hArgLen hArgZero hArgOne hSubstOk
  subst hΞ
  have hZ0 := outSubstFVec_zero .zero arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut) hArgLen
  have ihA := subA Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _)
  rw [hZ0] at ihA
  have ihB := subB ((.valVar A₀ m .omega) :: Ξ_pre) Ξ_post rfl hArgLen hArgZero
    (fun h => by cases h) (validFVec_zeroFVec .zero _)
  rw [List.length_cons, outSubstFVec_cons .zero .zero _ _ _ _ (fun _ => rfl), hZ0] at ihB
  have ihw := subw Ξ_pre Ξ_post rfl hArgLen hArgZero hArgOne hSubstOk
  have ihp := subp Ξ_pre Ξ_post rfl hArgLen hArgZero hArgOne hSubstOk
  rw [substAt_substAt0_comm Ξ_pre.length arg w₀ B₀] at ihp
  have hIpEq : substAt Ξ_pre.length arg (mkIPair A₀ B₀ w₀ p₀) =
      mkIPair (substAt Ξ_pre.length arg A₀) (substAt (Ξ_pre.length + 1) arg B₀)
        (substAt Ξ_pre.length arg w₀) (substAt Ξ_pre.length arg p₀) := by
    simp [mkIPair, mkIsect, mkScope1, mkIPairInner, substAt, ABT.subst, substKids, liftSubst_substAtEnv]
  have hIsEq : substAt Ξ_pre.length arg (mkIsect A₀ B₀) =
      mkIsect (substAt Ξ_pre.length arg A₀) (substAt (Ξ_pre.length + 1) arg B₀) := by
    simp [mkIsect, mkScope1, substAt, ABT.subst, substKids, liftSubst_substAtEnv]
  rw [hIpEq, hIsEq]
  exact .isectIntro ihA ihB ihw ihp
    (by unfold substAt; rw [eraseABT_subst, eraseABT_subst, hEr])

theorem Substitutes.unitElim {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ_s γ_b : FIPVec}
    {s₀ M₀ br₀ : ABT} {l : Nat} {g : Bool}
    (hDep : m.capabilities.allowsDepElim = true)
    (hM : HasType E U ((.valVar mkUnitTy m .omega) :: Ξ) .zero m
            (.zero :: zeroFVec Ξ.length) M₀ (mkUniv l g))
    (hScrut : HasType E U Ξ σ m γ_s s₀ mkUnitTy)
    (hBr : HasType E U Ξ σ m γ_b br₀ (substAt 0 mkStar M₀))
    (hAdOk : ValidFVec σ Ξ.length (addFVec γ_s γ_b))
    (subM : Substitutes hM) (subBr : Substitutes hBr) (subScrut : Substitutes hScrut) :
    Substitutes (@HasType.unitElim E U Ξ σ m γ_s γ_b s₀ M₀ br₀ l g
      hDep hM hScrut hBr hAdOk) := by
  intro Ξ_pre Ξ_post A_cut arg m_cut q_cut γ_arg hΞ hArgLen hArgZero hArgOne hSubstOk
  subst hΞ
  have hZ0 := outSubstFVec_zero .zero arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut) hArgLen
  have ihM := subM ((.valVar mkUnitTy m .omega) :: Ξ_pre) Ξ_post rfl
    hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _)
  rw [List.length_cons, outSubstFVec_cons .zero .zero _ _ _ _ (fun _ => rfl), hZ0] at ihM
  obtain ⟨hLenOld, hLenNew⟩ := substCtx_lengths arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut)
  have hLs : γ_s.length = Ξ_pre.length + 1 + Ξ_post.length := by
    rw [(subFVec_lengths (hasType_invariants hScrut).2.2.1).1, hLenOld]
  have hLb : γ_b.length = Ξ_pre.length + 1 + Ξ_post.length := by
    rw [(subFVec_lengths (hasType_invariants hBr).2.2.1).1, hLenOld]
  obtain ⟨hEqAdd, hVs, hVb, hImpS, hImpB⟩ :=
    outSubstFVec_add_split σ Ξ_pre.length Ξ_post.length hArgLen hLs hLb
      (hLenOld ▸ hAdOk) hSubstOk
  have ihBr := subBr Ξ_pre Ξ_post rfl hArgLen hArgZero
    (fun hσ hne => hArgOne hσ (hImpB hσ hne)) hVb
  rw [substAt_substAt0_comm Ξ_pre.length arg mkStar M₀] at ihBr
  have hUeEq : substAt Ξ_pre.length arg (mkUnitElim s₀ M₀ br₀) =
      mkUnitElim (substAt Ξ_pre.length arg s₀)
        (substAt (Ξ_pre.length + 1) arg M₀) (substAt Ξ_pre.length arg br₀) := by
    simp [mkUnitElim, substAt, ABT.subst, substKids, liftSubst_substAtEnv]
  rw [hUeEq, substAt_substAt0_comm Ξ_pre.length arg s₀ M₀, hEqAdd]
  exact .unitElim hDep ihM
    (subScrut Ξ_pre Ξ_post rfl hArgLen hArgZero
      (fun hσ hne => hArgOne hσ (hImpS hσ hne)) hVs)
    ihBr (by rw [hLenNew, ← hEqAdd]; exact hSubstOk)

theorem Substitutes.boolIf {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ_s γ_br : FIPVec}
    {pol : SysDPolarity} {s₀ C₀ t₀ f₀ : ABT} {l : Nat} {g : Bool}
    (hC : HasType E U Ξ .zero m (zeroFVec Ξ.length) C₀ (mkUniv l g))
    (hScrut : HasType E U Ξ σ m γ_s s₀ mkBoolTy)
    (hT : HasType E U Ξ σ m γ_br t₀ C₀)
    (hF : HasType E U Ξ σ m γ_br f₀ C₀)
    (hAdOk : ValidFVec σ Ξ.length (addFVec γ_s γ_br))
    (subC : Substitutes hC) (subScrut : Substitutes hScrut) (subT : Substitutes hT) (subF :
    Substitutes hF) :
    Substitutes (@HasType.boolIf E U Ξ σ m γ_s γ_br pol s₀ C₀ t₀ f₀ l g
      hC hScrut hT hF hAdOk) := by
  intro Ξ_pre Ξ_post A_cut arg m_cut q_cut γ_arg hΞ hArgLen hArgZero hArgOne hSubstOk
  subst hΞ
  have hZ0 := outSubstFVec_zero .zero arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut) hArgLen
  have ihC := subC Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _)
  rw [hZ0] at ihC
  obtain ⟨hLenOld, hLenNew⟩ := substCtx_lengths arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut)
  have hLs : γ_s.length = Ξ_pre.length + 1 + Ξ_post.length := by
    rw [(subFVec_lengths (hasType_invariants hScrut).2.2.1).1, hLenOld]
  have hLbr : γ_br.length = Ξ_pre.length + 1 + Ξ_post.length := by
    rw [(subFVec_lengths (hasType_invariants hT).2.2.1).1, hLenOld]
  obtain ⟨hEqAdd, hVs, hVbr, hImpS, hImpBr⟩ :=
    outSubstFVec_add_split σ Ξ_pre.length Ξ_post.length hArgLen hLs hLbr
      (hLenOld ▸ hAdOk) hSubstOk
  have hIfEq : substAt Ξ_pre.length arg (mkBoolElim pol s₀ (ABT.rename (· + 1) C₀) t₀ f₀) =
      mkBoolElim pol (substAt Ξ_pre.length arg s₀)
        (ABT.rename (· + 1) (substAt Ξ_pre.length arg C₀))
        (substAt Ξ_pre.length arg t₀) (substAt Ξ_pre.length arg f₀) := by
    unfold mkBoolElim substAt
    simp [ABT.subst, substKids, subst_liftSubst1_shift1]
  rw [hIfEq, hEqAdd]
  exact .boolIf ihC
    (subScrut Ξ_pre Ξ_post rfl hArgLen hArgZero
      (fun hσ hne => hArgOne hσ (hImpS hσ hne)) hVs)
    (subT Ξ_pre Ξ_post rfl hArgLen hArgZero
      (fun hσ hne => hArgOne hσ (hImpBr hσ hne)) hVbr)
    (subF Ξ_pre Ξ_post rfl hArgLen hArgZero
      (fun hσ hne => hArgOne hσ (hImpBr hσ hne)) hVbr)
    (by rw [hLenNew, ← hEqAdd]; exact hSubstOk)

theorem Substitutes.boolElim {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ_s γ_br : FIPVec}
    {pol : SysDPolarity} {s₀ M₀ t₀ f₀ : ABT} {l : Nat} {g : Bool}
    (hDep : m.capabilities.allowsDepElim = true)
    (hM : HasType E U ((.valVar mkBoolTy m .omega) :: Ξ) .zero m
            (.zero :: zeroFVec Ξ.length) M₀ (mkUniv l g))
    (hScrut : HasType E U Ξ σ m γ_s s₀ mkBoolTy)
    (hT : HasType E U Ξ σ m γ_br t₀ (substAt 0 (mkBool true) M₀))
    (hF : HasType E U Ξ σ m γ_br f₀ (substAt 0 (mkBool false) M₀))
    (hAdOk : ValidFVec σ Ξ.length (addFVec γ_s γ_br))
    (subM : Substitutes hM) (subT : Substitutes hT) (subF : Substitutes hF) (subScrut : Substitutes
    hScrut) :
    Substitutes (@HasType.boolElim E U Ξ σ m γ_s γ_br pol s₀ M₀ t₀ f₀ l g
      hDep hM hScrut hT hF hAdOk) := by
  intro Ξ_pre Ξ_post A_cut arg m_cut q_cut γ_arg hΞ hArgLen hArgZero hArgOne hSubstOk
  subst hΞ
  have hZ0 := outSubstFVec_zero .zero arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut) hArgLen
  have ihM := subM ((.valVar mkBoolTy m .omega) :: Ξ_pre) Ξ_post rfl
    hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _)
  rw [List.length_cons, outSubstFVec_cons .zero .zero _ _ _ _ (fun _ => rfl), hZ0] at ihM
  obtain ⟨hLenOld, hLenNew⟩ := substCtx_lengths arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut)
  have hLs : γ_s.length = Ξ_pre.length + 1 + Ξ_post.length := by
    rw [(subFVec_lengths (hasType_invariants hScrut).2.2.1).1, hLenOld]
  have hLbr : γ_br.length = Ξ_pre.length + 1 + Ξ_post.length := by
    rw [(subFVec_lengths (hasType_invariants hT).2.2.1).1, hLenOld]
  obtain ⟨hEqAdd, hVs, hVbr, hImpS, hImpBr⟩ :=
    outSubstFVec_add_split σ Ξ_pre.length Ξ_post.length hArgLen hLs hLbr
      (hLenOld ▸ hAdOk) hSubstOk
  have ihT := subT Ξ_pre Ξ_post rfl hArgLen hArgZero
    (fun hσ hne => hArgOne hσ (hImpBr hσ hne)) hVbr
  rw [substAt_substAt0_comm Ξ_pre.length arg (mkBool true) M₀] at ihT
  have ihF := subF Ξ_pre Ξ_post rfl hArgLen hArgZero
    (fun hσ hne => hArgOne hσ (hImpBr hσ hne)) hVbr
  rw [substAt_substAt0_comm Ξ_pre.length arg (mkBool false) M₀] at ihF
  have hBeEq : substAt Ξ_pre.length arg (mkBoolElim pol s₀ M₀ t₀ f₀) =
      mkBoolElim pol (substAt Ξ_pre.length arg s₀)
        (substAt (Ξ_pre.length + 1) arg M₀)
        (substAt Ξ_pre.length arg t₀) (substAt Ξ_pre.length arg f₀) := by
    simp [mkBoolElim, substAt, ABT.subst, substKids, liftSubst_substAtEnv]
  rw [hBeEq, substAt_substAt0_comm Ξ_pre.length arg s₀ M₀, hEqAdd]
  exact .boolElim hDep ihM
    (subScrut Ξ_pre Ξ_post rfl hArgLen hArgZero
      (fun hσ hne => hArgOne hσ (hImpS hσ hne)) hVs)
    ihT ihF (by rw [hLenNew, ← hEqAdd]; exact hSubstOk)

theorem Substitutes.sumElim {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ_s γ_br : FIPVec}
    {pol : SysDPolarity} {d_l d_r : FIPGrade}
    {A₀ B₀ M₀ s₀ l₀ r₀ : ABT} {l₁ l₂ l₃ : Nat} {g₁ g₂ : Bool}
    (hDep : m.capabilities.allowsDepElim = true)
    (hHl : headDemandOk σ d_l .lin = true)
    (hHr : headDemandOk σ d_r .lin = true)
    (hA : HasType E U Ξ .zero m (zeroFVec Ξ.length) A₀ (mkUniv l₁ g₁))
    (hB : HasType E U Ξ .zero m (zeroFVec Ξ.length) B₀ (mkUniv l₂ g₁))
    (hM : HasType E U ((.valVar (mkSumTy A₀ B₀) m .lin) :: Ξ) .zero m
            (.zero :: zeroFVec Ξ.length) M₀ (mkUniv l₃ g₂))
    (hScrut : HasType E U Ξ σ m γ_s s₀ (mkSumTy A₀ B₀))
    (hL : HasType E U ((.valVar A₀ m .lin) :: Ξ) σ m (d_l :: γ_br) l₀ (inlMotiveABT A₀ B₀ M₀))
    (hR : HasType E U ((.valVar B₀ m .lin) :: Ξ) σ m (d_r :: γ_br) r₀ (inrMotiveABT A₀ B₀ M₀))
    (hAdOk : ValidFVec σ Ξ.length (addFVec γ_s γ_br))
    (subA : Substitutes hA) (subB : Substitutes hB) (subM : Substitutes hM) (subL : Substitutes hL)
    (subR : Substitutes hR) (subScrut : Substitutes hScrut) :
    Substitutes (@HasType.sumElim E U Ξ σ m γ_s γ_br pol d_l d_r A₀ B₀ M₀ s₀ l₀ r₀ l₁ l₂ l₃ g₁ g₂
      hDep hHl hHr hA hB hM hScrut hL hR hAdOk) := by
  intro Ξ_pre Ξ_post A_cut arg m_cut q_cut γ_arg hΞ hArgLen hArgZero hArgOne hSubstOk
  subst hΞ
  have hZ0 := outSubstFVec_zero .zero arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut) hArgLen
  have ihA := subA Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _)
  rw [hZ0] at ihA
  have ihB := subB Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _)
  rw [hZ0] at ihB
  have ihM := subM ((.valVar (mkSumTy A₀ B₀) m .lin) :: Ξ_pre) Ξ_post rfl
    hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _)
  rw [List.length_cons, outSubstFVec_cons .zero .zero _ _ _ _ (fun _ => rfl), hZ0] at ihM
  obtain ⟨hLenOld, hLenNew⟩ := substCtx_lengths arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut)
  have hLs : γ_s.length = Ξ_pre.length + 1 + Ξ_post.length := by
    rw [(subFVec_lengths (hasType_invariants hScrut).2.2.1).1, hLenOld]
  have hLbr : γ_br.length = Ξ_pre.length + 1 + Ξ_post.length := by
    have h1 := (subFVec_lengths (hasType_invariants hL).2.2.1).1
    simp only [List.length_cons, List.length_append, List.length_nil] at h1; omega
  obtain ⟨hEqAdd, hVs, hVbr, hImpS, hImpBr⟩ :=
    outSubstFVec_add_split σ Ξ_pre.length Ξ_post.length hArgLen hLs hLbr
      (hLenOld ▸ hAdOk) hSubstOk
  have hdlZ : σ == .zero → d_l = .zero := by
    intro hσ; cases σ with | zero => exact eq_of_beq hHl | one => cases hσ
  have hdrZ : σ == .zero → d_r = .zero := by
    intro hσ; cases σ with | zero => exact eq_of_beq hHr | one => cases hσ
  have hConsLOk : ValidFVec σ ((Ξ_pre.length + 1) + Ξ_post.length)
      (outSubstFVec σ (Ξ_pre.length + 1) Ξ_post.length γ_arg (d_l :: γ_br)) := by
    rw [outSubstFVec_cons σ d_l _ _ _ _ hdlZ]
    have h1 : (Ξ_pre.length + 1) + Ξ_post.length = (Ξ_pre.length + Ξ_post.length) + 1 := by omega
    rw [h1]
    cases (hasType_invariants hL).2.2.1 with | cons hdOk _ => exact .cons hdOk hVbr
  have hConsROk : ValidFVec σ ((Ξ_pre.length + 1) + Ξ_post.length)
      (outSubstFVec σ (Ξ_pre.length + 1) Ξ_post.length γ_arg (d_r :: γ_br)) := by
    rw [outSubstFVec_cons σ d_r _ _ _ _ hdrZ]
    have h1 : (Ξ_pre.length + 1) + Ξ_post.length = (Ξ_pre.length + Ξ_post.length) + 1 := by omega
    rw [h1]
    cases (hasType_invariants hR).2.2.1 with | cons hdOk _ => exact .cons hdOk hVbr
  have ihL := subL ((.valVar A₀ m .lin) :: Ξ_pre) Ξ_post rfl
    hArgLen hArgZero (fun hσ hne => hArgOne hσ (hImpBr hσ hne)) hConsLOk
  simp only [List.length_cons] at ihL
  rw [outSubstFVec_cons σ d_l _ _ _ _ hdlZ] at ihL
  have hInlMotEq : substAt (Ξ_pre.length + 1) arg (inlMotiveABT A₀ B₀ M₀) =
      inlMotiveABT (substAt Ξ_pre.length arg A₀)
        (substAt Ξ_pre.length arg B₀) (substAt (Ξ_pre.length + 1) arg M₀) := by
    unfold substAt
    rw [← liftSubst_substAtEnv 1 Ξ_pre.length arg]
    exact subst_inlMotive (substAtEnv Ξ_pre.length arg) A₀ B₀ M₀
  change HasType E U _ σ m _ (substAt (Ξ_pre.length + 1) arg l₀)
    (substAt (Ξ_pre.length + 1) arg (inlMotiveABT A₀ B₀ M₀)) at ihL
  rw [hInlMotEq] at ihL
  have ihR := subR ((.valVar B₀ m .lin) :: Ξ_pre) Ξ_post rfl
    hArgLen hArgZero (fun hσ hne => hArgOne hσ (hImpBr hσ hne)) hConsROk
  simp only [List.length_cons] at ihR
  rw [outSubstFVec_cons σ d_r _ _ _ _ hdrZ] at ihR
  have hInrMotEq : substAt (Ξ_pre.length + 1) arg (inrMotiveABT A₀ B₀ M₀) =
      inrMotiveABT (substAt Ξ_pre.length arg A₀)
        (substAt Ξ_pre.length arg B₀) (substAt (Ξ_pre.length + 1) arg M₀) := by
    unfold substAt
    rw [← liftSubst_substAtEnv 1 Ξ_pre.length arg]
    exact subst_inrMotive (substAtEnv Ξ_pre.length arg) A₀ B₀ M₀
  change HasType E U _ σ m _ (substAt (Ξ_pre.length + 1) arg r₀)
    (substAt (Ξ_pre.length + 1) arg (inrMotiveABT A₀ B₀ M₀)) at ihR
  rw [hInrMotEq] at ihR
  have hSeEq : substAt Ξ_pre.length arg (mkSumElim pol s₀ M₀ l₀ r₀) =
      mkSumElim pol (substAt Ξ_pre.length arg s₀)
        (substAt (Ξ_pre.length + 1) arg M₀)
        (substAt (Ξ_pre.length + 1) arg l₀) (substAt (Ξ_pre.length + 1) arg r₀) := by
    simp [mkSumElim, substAt, ABT.subst, substKids, liftSubst_substAtEnv]
  rw [hSeEq, substAt_substAt0_comm Ξ_pre.length arg s₀ M₀, hEqAdd]
  simp only [substCtxPrefix, substSlot, mkSumTy, substAt, ABT.subst, substKids, liftSubst_zero] at ihM
  have ihS := subScrut Ξ_pre Ξ_post rfl hArgLen hArgZero
    (fun hσ hne => hArgOne hσ (hImpS hσ hne)) hVs
  simp only [mkSumTy, substAt, ABT.subst, substKids, liftSubst_zero] at ihS
  exact .sumElim hDep hHl hHr ihA ihB ihM ihS ihL ihR (by rw [hLenNew, ← hEqAdd]; exact hSubstOk)

theorem Substitutes.cut {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ_p γ_c : FIPVec}
    {pol : SysDPolarity} {q d : FIPGrade} {p₀ A₀ B₀ c₀ : ABT} {l₁ l₂ : Nat} {g₁ g₂ : Bool}
    (hq : q ≠ .bot)
    (hHead : headDemandOk σ d q = true)
    (hA : HasType E U Ξ .zero m (zeroFVec Ξ.length) A₀ (mkUniv l₁ g₁))
    (hB : HasType E U ((.valVar A₀ m q) :: Ξ) .zero m (.zero :: zeroFVec Ξ.length) B₀ (mkUniv l₂ g₂))
    (hp : HasType E U Ξ (argStratum σ q) m γ_p p₀ A₀)
    (hCons : HasType E U ((.valVar A₀ m q) :: Ξ) σ m (d :: γ_c) c₀ B₀)
    (hScOk : ValidFVec σ Ξ.length (scaleFVec (effUsage σ q) γ_p))
    (hAdOk : ValidFVec σ Ξ.length (addFVec (scaleFVec (effUsage σ q) γ_p) γ_c))
    (subA : Substitutes hA) (subB : Substitutes hB) (subp : Substitutes hp) (subCons : Substitutes
    hCons) :
    Substitutes (@HasType.cut E U Ξ σ m γ_p γ_c pol q d p₀ A₀ B₀ c₀ l₁ l₂ g₁ g₂
      hq hHead hA hB hp hCons hScOk hAdOk) := by
  intro Ξ_pre Ξ_post A_cut arg m_cut q_cut γ_arg hΞ hArgLen hArgZero hArgOne hSubstOk
  subst hΞ
  have hZ0 := outSubstFVec_zero .zero arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut) hArgLen
  have ihA := subA Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _)
  rw [hZ0] at ihA
  have ihB := subB ((.valVar A₀ m q) :: Ξ_pre) Ξ_post rfl hArgLen hArgZero
    (fun h => by cases h) (validFVec_zeroFVec .zero _)
  rw [List.length_cons, outSubstFVec_cons .zero .zero _ _ _ _ (fun _ => rfl), hZ0] at ihB
  obtain ⟨hLenOld, hLenNew⟩ := substCtx_lengths arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut)
  have hLp : γ_p.length = Ξ_pre.length + 1 + Ξ_post.length := by
    rw [(subFVec_lengths (hasType_invariants hp).2.2.1).1, hLenOld]
  have hLc : γ_c.length = Ξ_pre.length + 1 + Ξ_post.length := by
    have h1 := (subFVec_lengths (hasType_invariants hCons).2.2.1).1
    simp only [List.length_cons, List.length_append, List.length_nil] at h1; omega
  have hLSc : (scaleFVec (effUsage σ q) γ_p).length = Ξ_pre.length + 1 + Ξ_post.length := by
    simp [scaleFVec, hLp]
  obtain ⟨hEqAdd, hVSc, hVc, hImpSc, hImpC⟩ :=
    outSubstFVec_add_split σ Ξ_pre.length Ξ_post.length hArgLen hLSc hLc
      (hLenOld ▸ hAdOk) hSubstOk
  obtain ⟨hEqSc, hVp, hImpP⟩ :=
    outSubstFVec_scale_split σ q hq Ξ_pre.length Ξ_post.length hArgLen hLp
      (hLenOld ▸ hScOk) hVSc
  have ihp := subp Ξ_pre Ξ_post rfl hArgLen hArgZero
    (fun hσa hne => by
      obtain ⟨hσ, hneSc⟩ := hImpP hσa hne
      exact hArgOne hσ (hImpSc hσ hneSc)) hVp
  have hdZ : σ == .zero → d = .zero := by
    intro hσ; cases σ with | zero => exact eq_of_beq hHead | one => cases hσ
  have hConsOk : ValidFVec σ ((Ξ_pre.length + 1) + Ξ_post.length)
      (outSubstFVec σ (Ξ_pre.length + 1) Ξ_post.length γ_arg (d :: γ_c)) := by
    rw [outSubstFVec_cons σ d _ _ _ _ hdZ]
    have h1 : (Ξ_pre.length + 1) + Ξ_post.length = (Ξ_pre.length + Ξ_post.length) + 1 := by omega
    rw [h1]
    cases (hasType_invariants hCons).2.2.1 with | cons hdOk _ => exact .cons hdOk hVc
  have ihC := subCons ((.valVar A₀ m q) :: Ξ_pre) Ξ_post rfl
    hArgLen hArgZero (fun hσ hne => hArgOne hσ (hImpC hσ hne)) hConsOk
  simp only [List.length_cons] at ihC
  rw [outSubstFVec_cons σ d _ _ _ _ hdZ] at ihC
  have hCutEq : substAt Ξ_pre.length arg (mkCut pol p₀ A₀ c₀) =
      mkCut pol (substAt Ξ_pre.length arg p₀)
        (substAt Ξ_pre.length arg A₀) (substAt (Ξ_pre.length + 1) arg c₀) := by
    simp [mkCut, substAt, ABT.subst, substKids, liftSubst_substAtEnv]
  rw [hCutEq, substAt_substAt0_comm Ξ_pre.length arg p₀ B₀, hEqAdd, hEqSc]
  exact .cut hq hHead ihA ihB ihp ihC
    (by rw [hLenNew, ← hEqSc]; exact hVSc)
    (by rw [hLenNew, ← hEqSc, ← hEqAdd]; exact hSubstOk)

end Aurora.Core.DependentTyping

end
