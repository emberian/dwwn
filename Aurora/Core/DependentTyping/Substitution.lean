module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.DependentTyping.SubstitutionEliminators
import all Aurora.Core.ABTAndCAM.Kernel
import all Aurora.Core.ModesAndGrades

public section

namespace Aurora.Core.DependentTyping

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Judge

private theorem erase_substCtx_append (arg : ABT) (xs ys : DepCtx) :
    eraseCoVarsToZero (substCtxPrefix arg xs ++ ys) =
      substCtxPrefix arg (eraseCoVarsToZero xs) ++ eraseCoVarsToZero ys := by
  simp [eraseCoVars_append, eraseCoVars_substCtxPrefix]

private theorem noCoVars_after_subst {xs ys : DepCtx} {slot : BinderSlot} (arg : ABT)
    (h : NoCoVars (xs ++ [slot] ++ ys)) : NoCoVars (substCtxPrefix arg xs ++ ys) :=
  noCoVars_append.mpr ⟨noCoVars_substCtxPrefix arg (noCoVars_append.mp (noCoVars_append.mp h).1).1,
    (noCoVars_append.mp h).2⟩

/- Bind each recursive hypothesis before transporting the context across hΞ.
   The termination checker sees the original derivation, even in erased K contexts. -/
set_option maxHeartbeats 3500000 in
mutual
  /-- **General Dependent Substitution Soundness (`substAt_hasType`):**
  Substituting a well-typed argument `arg : A_cut` across any dependent telescope prefix `Ξ_pre`
  at cut depth `c = Ξ_pre.length` preserves `HasType`, `HasKProducer`, `HasKConsumer`, and `HasKCmd`
  with exact `UsageGrade ↷ FIPGrade` resource demand composition `outSubstFVec`. -/
  theorem substAt_hasType {E : GlobalEnv} {U : UnfoldSet}
      {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec} {t B : ABT}
      (h : HasType E U Ξ σ m γ t B)
      (Ξ_pre Ξ_post : DepCtx) {A_cut arg : ABT} {m_cut : AuroraMode} {q_cut : FIPGrade}
      {γ_arg : FIPVec}
      (hΞ : Ξ = Ξ_pre ++ [BinderSlot.valVar A_cut m_cut q_cut] ++ Ξ_post)
      (hArgLen : γ_arg.length = Ξ_post.length)
      (hArgZero : HasType E U Ξ_post .zero m_cut (zeroFVec Ξ_post.length) arg A_cut)
      (hArgOne : σ = .one → gradeAt Ξ_pre.length γ ≠ .zero →
                 HasType E U Ξ_post .one m_cut γ_arg arg A_cut)
      (hSubstOk : ValidFVec σ (Ξ_pre.length + Ξ_post.length)
                    (outSubstFVec σ Ξ_pre.length Ξ_post.length γ_arg γ)) :
      HasType E U (substCtxPrefix arg Ξ_pre ++ Ξ_post) σ m
        (outSubstFVec σ Ξ_pre.length Ξ_post.length γ_arg γ)
        (substAt Ξ_pre.length arg t) (substAt Ξ_pre.length arg B) := by
    match (generalizing := true) h with
    | .var (σ := σ₀) (m₀ := m₀) (i := i) (A₀ := A₀) (q₀ := q₀) (g := g)
        hNoCo hMode hLk hSame hFlow hq hgOk hWf =>
      exact Substitutes.var (σ₀ := σ₀)
        hNoCo hMode hLk hSame hFlow hq hgOk hWf
        (substAt_hasType hWf)
        Ξ_pre Ξ_post hΞ hArgLen hArgZero hArgOne hSubstOk
    | .univ l isG hNoCo hMode hGM =>
      subst hΞ
      have hNoCo' := noCoVars_after_subst arg hNoCo
      rw [outSubstFVec_zero σ arg Ξ_pre Ξ_post _ hArgLen]
      exact .univ l isG hNoCo' hMode hGM
    | .emptyTy hNoCo hMode =>
      subst hΞ
      have hNoCo' := noCoVars_after_subst arg hNoCo
      rw [outSubstFVec_zero σ arg Ξ_pre Ξ_post _ hArgLen]
      exact .emptyTy hNoCo' hMode
    | .unitTy hNoCo hMode =>
      subst hΞ
      have hNoCo' := noCoVars_after_subst arg hNoCo
      rw [outSubstFVec_zero σ arg Ξ_pre Ξ_post _ hArgLen]
      exact .unitTy hNoCo' hMode
    | .boolTy hNoCo hMode =>
      subst hΞ
      have hNoCo' := noCoVars_after_subst arg hNoCo
      rw [outSubstFVec_zero σ arg Ξ_pre Ξ_post _ hArgLen]
      exact .boolTy hNoCo' hMode
    | .word64Ty hNoCo hMode =>
      subst hΞ
      have hNoCo' := noCoVars_after_subst arg hNoCo
      rw [outSubstFVec_zero σ arg Ξ_pre Ξ_post _ hArgLen]
      exact .word64Ty hNoCo' hMode
    | .natTy hNoCo hMode =>
      subst hΞ
      have hNoCo' := noCoVars_after_subst arg hNoCo
      rw [outSubstFVec_zero σ arg Ξ_pre Ξ_post _ hArgLen]
      exact .natTy hNoCo' hMode
    | .star hNoCo hMode =>
      subst hΞ
      have hNoCo' := noCoVars_after_subst arg hNoCo
      rw [outSubstFVec_zero σ arg Ξ_pre Ξ_post _ hArgLen]
      exact .star hNoCo' hMode
    | .boolVal hNoCo hMode b =>
      subst hΞ
      have hNoCo' := noCoVars_after_subst arg hNoCo
      rw [outSubstFVec_zero σ arg Ξ_pre Ξ_post _ hArgLen]
      exact .boolVal hNoCo' hMode b
    | .primLit hNoCo hMode w =>
      subst hΞ
      have hNoCo' := noCoVars_after_subst arg hNoCo
      rw [outSubstFVec_zero σ arg Ξ_pre Ξ_post _ hArgLen]
      exact .primLit hNoCo' hMode w
    | .primBin (γ₁ := γ₁) (γ₂ := γ₂) op ha hb hAddOk =>
      have suba := substAt_hasType ha
      have subb := substAt_hasType hb
      subst hΞ
      obtain ⟨hLenOld, hLenNew⟩ := substCtx_lengths arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut)
      have hL1 : γ₁.length = Ξ_pre.length + 1 + Ξ_post.length := by
        rw [(subFVec_lengths (hasType_invariants ha).2.2.1).1, hLenOld]
      have hL2 : γ₂.length = Ξ_pre.length + 1 + Ξ_post.length := by
        rw [(subFVec_lengths (hasType_invariants hb).2.2.1).1, hLenOld]
      obtain ⟨hEq, hV1, hV2, hImp1, hImp2⟩ :=
        outSubstFVec_add_split σ Ξ_pre.length Ξ_post.length hArgLen hL1 hL2
          (hLenOld ▸ hAddOk) hSubstOk
      rw [hEq]
      simp only [mkPrimBin, substAt, ABT.subst, substKids, liftSubst_zero]
      exact .primBin op
        (suba Ξ_pre Ξ_post rfl hArgLen hArgZero
          (fun hσ hne => hArgOne hσ (hImp1 hσ hne)) hV1)
        (subb Ξ_pre Ξ_post rfl hArgLen hArgZero
          (fun hσ hne => hArgOne hσ (hImp2 hσ hne)) hV2)
        (by rw [hLenNew, ← hEq]; exact hSubstOk)
    | .natZero hNoCo hMode =>
      subst hΞ
      have hNoCo' := noCoVars_after_subst arg hNoCo
      rw [outSubstFVec_zero σ arg Ξ_pre Ξ_post _ hArgLen]
      exact .natZero hNoCo' hMode
    | .natSucc hn =>
      have subn := substAt_hasType hn
      subst hΞ
      simp only [mkNatSucc, substAt, ABT.subst, substKids, liftSubst_zero]
      exact .natSucc (subn Ξ_pre Ξ_post rfl hArgLen hArgZero hArgOne hSubstOk)
    | .sumTy hA hB =>
      have subA := substAt_hasType hA
      have subB := substAt_hasType hB
      subst hΞ
      have hZ0 := outSubstFVec_zero .zero arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut) hArgLen
      rw [outSubstFVec_zero σ arg Ξ_pre Ξ_post _ hArgLen]
      simp only [mkSumTy, substAt, ABT.subst, substKids, liftSubst_zero]
      exact .sumTy
        (by rw [← hZ0]; exact subA Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _))
        (by rw [← hZ0]; exact subB Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _))
    | .inl hA hB ha =>
      have subA := substAt_hasType hA
      have subB := substAt_hasType hB
      have suba := substAt_hasType ha
      subst hΞ
      have hZ0 := outSubstFVec_zero .zero arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut) hArgLen
      simp only [mkInl, mkSumTy, substAt, ABT.subst, substKids, liftSubst_zero]
      exact .inl
        (by rw [← hZ0]; exact subA Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _))
        (by rw [← hZ0]; exact subB Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _))
        (suba Ξ_pre Ξ_post rfl hArgLen hArgZero hArgOne hSubstOk)
    | .inr hA hB hb =>
      have subA := substAt_hasType hA
      have subB := substAt_hasType hB
      have subb := substAt_hasType hb
      subst hΞ
      have hZ0 := outSubstFVec_zero .zero arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut) hArgLen
      simp only [mkInr, mkSumTy, substAt, ABT.subst, substKids, liftSubst_zero]
      exact .inr
        (by rw [← hZ0]; exact subA Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _))
        (by rw [← hZ0]; exact subB Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _))
        (subb Ξ_pre Ξ_post rfl hArgLen hArgZero hArgOne hSubstOk)
    | .pi (q := q) (A := A₀) (B := B₀) hq hA hB =>
      have subA := substAt_hasType hA
      have subB := substAt_hasType hB
      subst hΞ
      have hZ0 := outSubstFVec_zero .zero arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut) hArgLen
      have ihA := subA Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _)
      rw [hZ0] at ihA
      have ihB := subB ((.valVar A₀ m q) :: Ξ_pre) Ξ_post rfl hArgLen hArgZero
        (fun h => by cases h) (validFVec_zeroFVec .zero _)
      rw [List.length_cons, outSubstFVec_cons .zero .zero _ _ _ _ (fun _ => rfl), hZ0] at ihB
      rw [outSubstFVec_zero σ arg Ξ_pre Ξ_post _ hArgLen]
      have hPiEq : substAt Ξ_pre.length arg (mkPi q A₀ B₀) =
          mkPi q (substAt Ξ_pre.length arg A₀) (substAt (Ξ_pre.length + 1) arg B₀) := by
        simp [mkPi, mkScope1, substAt, ABT.subst, substKids, liftSubst_substAtEnv]
      rw [hPiEq]
      exact .pi hq ihA ihB
    | .lam (q := q) (d := d) (A := A₀) (B := B₀) (body := bd) hq hHead hA hB hBody =>
      exact Substitutes.lam (q := q) (d := d)
        hq hHead hA hB hBody
        (substAt_hasType hA) (substAt_hasType hB) (substAt_hasType hBody)
        Ξ_pre Ξ_post hΞ hArgLen hArgZero hArgOne hSubstOk
    | .app (γ₁ := γ₁) (γ₂ := γ₂) (q := q) (A := A₀) (B := B₀) (f := f₀) (a := a₀)
        hq hf ha hScOk hAdOk =>
      exact Substitutes.app (q := q)
        hq hf ha hScOk hAdOk
        (substAt_hasType hf) (substAt_hasType ha)
        Ξ_pre Ξ_post hΞ hArgLen hArgZero hArgOne hSubstOk
    | .coPi (q := q) (negA := A₀) (negB := B₀) hq hA hB =>
      have subA := substAt_hasType hA
      have subB := substAt_hasType hB
      subst hΞ
      have hZ0 := outSubstFVec_zero .zero arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut) hArgLen
      have ihA := subA Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _)
      rw [hZ0] at ihA
      have ihB := subB ((.valVar (mkCoThunkTy A₀) m q) :: Ξ_pre) Ξ_post rfl
        hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _)
      rw [List.length_cons, outSubstFVec_cons .zero .zero _ _ _ _ (fun _ => rfl), hZ0] at ihB
      rw [outSubstFVec_zero σ arg Ξ_pre Ξ_post _ hArgLen]
      have hCoPiEq : substAt Ξ_pre.length arg (mkCoPi q A₀ B₀) =
          mkCoPi q (substAt Ξ_pre.length arg A₀) (substAt (Ξ_pre.length + 1) arg B₀) := by
        simp [mkCoPi, mkScope1, substAt, ABT.subst, substKids, liftSubst_substAtEnv]
      rw [hCoPiEq]
      simp only [substCtxPrefix, substSlot, mkCoThunkTy, mkShift, substAt, ABT.subst, substKids, liftSubst_zero] at ihB
      exact .coPi hq ihA ihB
    | .coLam (q := q) (d := d) (negA := A₀) (negB := B₀) (body := bd) hq hHead hA hB hBody =>
      exact Substitutes.coLam (q := q) (d := d)
        hq hHead hA hB hBody
        (substAt_hasType hA) (substAt_hasType hB) (substAt_hasType hBody)
        Ξ_pre Ξ_post hΞ hArgLen hArgZero hArgOne hSubstOk
    | .coApp (γ₁ := γ₁) (γ₂ := γ₂) (q := q) (negA := A₀) (negB := B₀) (th := a₀)
        hq hf ha hScOk hAdOk =>
      exact Substitutes.coApp (q := q)
        hq hf ha hScOk hAdOk
        (substAt_hasType hf) (substAt_hasType ha)
        Ξ_pre Ξ_post hΞ hArgLen hArgZero hArgOne hSubstOk
    | .sigma (q := q) (A := A₀) (B := B₀) hq hA hB =>
      have subA := substAt_hasType hA
      have subB := substAt_hasType hB
      subst hΞ
      have hZ0 := outSubstFVec_zero .zero arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut) hArgLen
      have ihA := subA Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _)
      rw [hZ0] at ihA
      have ihB := subB ((.valVar A₀ m q) :: Ξ_pre) Ξ_post rfl hArgLen hArgZero
        (fun h => by cases h) (validFVec_zeroFVec .zero _)
      rw [List.length_cons, outSubstFVec_cons .zero .zero _ _ _ _ (fun _ => rfl), hZ0] at ihB
      rw [outSubstFVec_zero σ arg Ξ_pre Ξ_post _ hArgLen]
      have hSigEq : substAt Ξ_pre.length arg (mkSigma q A₀ B₀) =
          mkSigma q (substAt Ξ_pre.length arg A₀) (substAt (Ξ_pre.length + 1) arg B₀) := by
        simp [mkSigma, mkScope1, substAt, ABT.subst, substKids, liftSubst_substAtEnv]
      rw [hSigEq]
      exact .sigma hq ihA ihB
    | .pair (γ₁ := γ₁) (γ₂ := γ₂) (q := q) (A := A₀) (B := B₀) (a := a₀) (b := b₀)
        hq hA hB ha hb hScOk hAdOk =>
      exact Substitutes.pair (q := q)
        hq hA hB ha hb hScOk hAdOk
        (substAt_hasType hA) (substAt_hasType hB) (substAt_hasType ha) (substAt_hasType hb)
        Ξ_pre Ξ_post hΞ hArgLen hArgZero hArgOne hSubstOk
    | .letPair (γ_s := γ_s) (γ_b := γ_b) (pol := pol) (q := q) (d_a := d_a) (d_b := d_b)
        (A := A₀) (B := B₀) (M := M₀) (scrut := s₀) (body := bd)
        hDep hq hHa hHb hA hB hM hScrut hBody hAdOk =>
      exact Substitutes.letPair (pol := pol) (q := q) (d_a := d_a) (d_b := d_b)
        hDep hq hHa hHb hA hB hM hScrut hBody hAdOk
        (substAt_hasType hA) (substAt_hasType hB) (substAt_hasType hM) (substAt_hasType hScrut) (substAt_hasType hBody)
        Ξ_pre Ξ_post hΞ hArgLen hArgZero hArgOne hSubstOk
    | .eqTy hA hu hv =>
      have subA := substAt_hasType hA
      have subu := substAt_hasType hu
      have subv := substAt_hasType hv
      subst hΞ
      have hZ0 := outSubstFVec_zero .zero arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut) hArgLen
      rw [outSubstFVec_zero σ arg Ξ_pre Ξ_post _ hArgLen]
      simp only [mkEq, substAt, ABT.subst, substKids, liftSubst_zero]
      exact .eqTy
        (by rw [← hZ0]; exact subA Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _))
        (by rw [← hZ0]; exact subu Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _))
        (by rw [← hZ0]; exact subv Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _))
    | .refl hA hu =>
      have subA := substAt_hasType hA
      have subu := substAt_hasType hu
      subst hΞ
      have hZ0 := outSubstFVec_zero .zero arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut) hArgLen
      rw [outSubstFVec_zero σ arg Ξ_pre Ξ_post _ hArgLen]
      simp only [mkRefl, mkEq, substAt, ABT.subst, substKids, liftSubst_zero]
      exact .refl
        (by rw [← hZ0]; exact subA Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _))
        (by rw [← hZ0]; exact subu Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _))
    | .certRing64 hL hR hRing =>
      have subL := substAt_hasType hL
      have subR := substAt_hasType hR
      subst hΞ
      have hZ0 := outSubstFVec_zero .zero arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut) hArgLen
      obtain ⟨lhs₀, rhs₀, θ, hSafeθ, rfl, rfl, hPoly₀⟩ := hRing
      have hSafeArg := hasType_isSubstSafe hArgZero
      rw [outSubstFVec_zero σ arg Ξ_pre Ξ_post _ hArgLen]
      simp only [mkCertRing64, mkEq, substAt, ABT.subst, substKids, liftSubst_zero]
      refine .certRing64
        (by rw [← hZ0]; exact subL Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _))
        (by rw [← hZ0]; exact subR Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _))
        ⟨lhs₀, rhs₀, fun i => substAt Ξ_pre.length arg (θ i),
          fun i => isSubstSafe_substAt _ hSafeArg (hSafeθ i),
          by unfold substAt; exact ABT.subst_subst _ _ _,
          by unfold substAt; exact ABT.subst_subst _ _ _, hPoly₀⟩
    | .eqElim (A := A₀) (u := u₀) (v := v₀) (scrutP := p₀) (motive := M₀) (reflBr := r₀)
        hDep hA hu hv hP hM hRefl =>
      exact Substitutes.eqElim
        hDep hA hu hv hP hM hRefl
        (substAt_hasType hA) (substAt_hasType hu) (substAt_hasType hv) (substAt_hasType hP) (substAt_hasType hM) (substAt_hasType hRefl)
        Ξ_pre Ξ_post hΞ hArgLen hArgZero hArgOne hSubstOk
    | .isect (A := A₀) (B := B₀) hA hB =>
      have subA := substAt_hasType hA
      have subB := substAt_hasType hB
      subst hΞ
      have hZ0 := outSubstFVec_zero .zero arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut) hArgLen
      have ihA := subA Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _)
      rw [hZ0] at ihA
      have ihB := subB ((.valVar A₀ m .omega) :: Ξ_pre) Ξ_post rfl hArgLen hArgZero
        (fun h => by cases h) (validFVec_zeroFVec .zero _)
      rw [List.length_cons, outSubstFVec_cons .zero .zero _ _ _ _ (fun _ => rfl), hZ0] at ihB
      rw [outSubstFVec_zero σ arg Ξ_pre Ξ_post _ hArgLen]
      have hIsEq : substAt Ξ_pre.length arg (mkIsect A₀ B₀) =
          mkIsect (substAt Ξ_pre.length arg A₀) (substAt (Ξ_pre.length + 1) arg B₀) := by
        simp [mkIsect, mkScope1, substAt, ABT.subst, substKids, liftSubst_substAtEnv]
      rw [hIsEq]
      exact .isect ihA ihB
    | .isectIntro (A := A₀) (B := B₀) (w := w₀) (p := p₀) hA hB hw hp hEr =>
      exact Substitutes.isectIntro
        hA hB hw hp hEr
        (substAt_hasType hA) (substAt_hasType hB) (substAt_hasType hw) (substAt_hasType hp)
        Ξ_pre Ξ_post hΞ hArgLen hArgZero hArgOne hSubstOk
    | .isectProjL (A := A₀) (B := B₀) hm =>
      have subm := substAt_hasType hm
      subst hΞ
      have ihm := subm Ξ_pre Ξ_post rfl hArgLen hArgZero hArgOne hSubstOk
      have hIsEq : substAt Ξ_pre.length arg (mkIsect A₀ B₀) =
          mkIsect (substAt Ξ_pre.length arg A₀) (substAt (Ξ_pre.length + 1) arg B₀) := by
        simp [mkIsect, mkScope1, substAt, ABT.subst, substKids, liftSubst_substAtEnv]
      rw [hIsEq] at ihm
      simp only [mkIProjL, substAt, ABT.subst, substKids, liftSubst_zero]
      exact .isectProjL ihm
    | .isectProjR (A := A₀) (B := B₀) (tm := tm₀) hm =>
      have subm := substAt_hasType hm
      subst hΞ
      have ihm := subm Ξ_pre Ξ_post rfl hArgLen hArgZero hArgOne hSubstOk
      have hIsEq : substAt Ξ_pre.length arg (mkIsect A₀ B₀) =
          mkIsect (substAt Ξ_pre.length arg A₀) (substAt (Ξ_pre.length + 1) arg B₀) := by
        simp [mkIsect, mkScope1, substAt, ABT.subst, substKids, liftSubst_substAtEnv]
      rw [hIsEq] at ihm
      rw [substAt_substAt0_comm Ξ_pre.length arg (mkIProjL tm₀) B₀]
      simp only [mkIProjL, mkIProjR, substAt, ABT.subst, substKids, liftSubst_zero]
      exact .isectProjR ihm
    | .absurd (scrut := s₀) (C := C₀) hScrut hC =>
      have subC := substAt_hasType hC
      have subScrut := substAt_hasType hScrut
      subst hΞ
      have hZ0 := outSubstFVec_zero .zero arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut) hArgLen
      have ihC := subC Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _)
      rw [hZ0] at ihC
      have hAbsEq : substAt Ξ_pre.length arg (mkAbsurd s₀ (ABT.rename (· + 1) C₀)) =
          mkAbsurd (substAt Ξ_pre.length arg s₀) (ABT.rename (· + 1) (substAt Ξ_pre.length arg C₀)) := by
        simp only [mkAbsurd, substAt, ABT.subst, substKids, liftSubst_zero, subst_liftSubst1_shift1]
      rw [hAbsEq]
      exact .absurd (subScrut Ξ_pre Ξ_post rfl hArgLen hArgZero hArgOne hSubstOk) ihC
    | .unitElim (γ_s := γ_s) (γ_b := γ_b) (scrut := s₀) (M := M₀) (starBr := br₀)
        hDep hM hScrut hBr hAdOk =>
      exact Substitutes.unitElim
        hDep hM hScrut hBr hAdOk
        (substAt_hasType hM) (substAt_hasType hBr) (substAt_hasType hScrut)
        Ξ_pre Ξ_post hΞ hArgLen hArgZero hArgOne hSubstOk
    | .boolIf (γ_s := γ_s) (γ_br := γ_br) (pol := pol) (scrut := s₀) (C := C₀) (tBr := t₀) (fBr := f₀)
        hC hScrut hT hF hAdOk =>
      exact Substitutes.boolIf (pol := pol)
        hC hScrut hT hF hAdOk
        (substAt_hasType hC) (substAt_hasType hScrut) (substAt_hasType hT) (substAt_hasType hF)
        Ξ_pre Ξ_post hΞ hArgLen hArgZero hArgOne hSubstOk
    | .boolElim (γ_s := γ_s) (γ_br := γ_br) (pol := pol) (scrut := s₀) (M := M₀) (tBr := t₀) (fBr := f₀)
        hDep hM hScrut hT hF hAdOk =>
      exact Substitutes.boolElim (pol := pol)
        hDep hM hScrut hT hF hAdOk
        (substAt_hasType hM) (substAt_hasType hT) (substAt_hasType hF) (substAt_hasType hScrut)
        Ξ_pre Ξ_post hΞ hArgLen hArgZero hArgOne hSubstOk
    | .sumElim (γ_s := γ_s) (γ_br := γ_br) (pol := pol) (d_l := d_l) (d_r := d_r)
        (A := A₀) (B := B₀) (M := M₀) (scrut := s₀) (lBr := l₀) (rBr := r₀)
        hDep hHl hHr hA hB hM hScrut hL hR hAdOk =>
      exact Substitutes.sumElim (pol := pol) (d_l := d_l) (d_r := d_r)
        hDep hHl hHr hA hB hM hScrut hL hR hAdOk
        (substAt_hasType hA) (substAt_hasType hB) (substAt_hasType hM) (substAt_hasType hL) (substAt_hasType hR) (substAt_hasType hScrut)
        Ξ_pre Ξ_post hΞ hArgLen hArgZero hArgOne hSubstOk
    | .cut (γ_p := γ_p) (γ_c := γ_c) (pol := pol) (q := q) (d := d)
        (p := p₀) (A := A₀) (B := B₀) (consBody := c₀)
        hq hHead hA hB hp hCons hScOk hAdOk =>
      exact Substitutes.cut (pol := pol) (q := q) (d := d)
        hq hHead hA hB hp hCons hScOk hAdOk
        (substAt_hasType hA) (substAt_hasType hB) (substAt_hasType hp) (substAt_hasType hCons)
        Ξ_pre Ξ_post hΞ hArgLen hArgZero hArgOne hSubstOk
    | .upM0LTy hA =>
      have subA := substAt_hasType hA
      subst hΞ
      have hZ0 := outSubstFVec_zero .zero arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut) hArgLen
      rw [outSubstFVec_zero σ arg Ξ_pre Ξ_post _ hArgLen]
      simp only [mkShift, substAt, ABT.subst, substKids, liftSubst_zero]
      exact .upM0LTy
        (by rw [← hZ0]; exact subA Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _))
    | .upM0L ht =>
      have subt := substAt_hasType ht
      subst hΞ
      simp only [mkShift, substAt, ABT.subst, substKids, liftSubst_zero]
      exact .upM0L (subt Ξ_pre Ξ_post rfl hArgLen hArgZero hArgOne hSubstOk)
    | .downM0L hA hv =>
      have subA := substAt_hasType hA
      have subv := substAt_hasType hv
      subst hΞ
      have hZ0 := outSubstFVec_zero .zero arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut) hArgLen
      simp only [mkShift, substAt, ABT.subst, substKids, liftSubst_zero]
      exact .downM0L
        (by rw [← hZ0]; exact subA Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _))
        (by simpa only [mkShift, substAt, ABT.subst, substKids, liftSubst_zero] using
          subv Ξ_pre Ξ_post rfl hArgLen hArgZero hArgOne hSubstOk)
    | .upM0KTy hA =>
      have subA := substAt_hasType hA
      subst hΞ
      have hZ0 := outSubstFVec_zero .zero arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut) hArgLen
      rw [outSubstFVec_zero σ arg Ξ_pre Ξ_post _ hArgLen]
      simp only [mkShift, substAt, ABT.subst, substKids, liftSubst_zero]
      exact .upM0KTy
        (by rw [← hZ0]; exact subA Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _))
    | .upM0K hNoCo hA hP =>
      have subA := substAt_hasType hA
      have subP := substAt_hasKProducer hP
      subst hΞ
      have hNoCo' := noCoVars_after_subst arg hNoCo
      have hZ0 := outSubstFVec_zero .zero arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut) hArgLen
      have ihA := subA Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _)
      rw [hZ0] at ihA
      simp only [mkShift, substAt, ABT.subst, substKids, liftSubst_zero]
      exact .upM0K hNoCo' ihA
        (subP Ξ_pre Ξ_post rfl hArgLen
          (by rw [eraseCoVarsToZero_eq_self (hasType_invariants hArgZero).1]; exact hArgZero)
          (by rw [eraseCoVarsToZero_eq_self (hasType_invariants hArgZero).1]; exact hArgOne) hSubstOk)
    | .coThunkTy hA =>
      have subA := substAt_hasType hA
      subst hΞ
      have hZ0 := outSubstFVec_zero .zero arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut) hArgLen
      rw [outSubstFVec_zero σ arg Ξ_pre Ξ_post _ hArgLen]
      simp only [mkCoThunkTy, mkShift, substAt, ABT.subst, substKids, liftSubst_zero]
      exact .coThunkTy
        (by rw [← hZ0]; exact subA Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _))
    | .coThunk hNoCo hA hC =>
      have subA := substAt_hasType hA
      have subC := substAt_hasKConsumer hC
      subst hΞ
      have hNoCo' := noCoVars_after_subst arg hNoCo
      have hZ0 := outSubstFVec_zero .zero arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut) hArgLen
      have ihA := subA Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _)
      rw [hZ0] at ihA
      simp only [mkCoThunkTy, mkCoThunk, mkShift, substAt, ABT.subst, substKids, liftSubst_zero]
      exact .coThunk hNoCo' ihA
        (subC Ξ_pre Ξ_post rfl hArgLen
          (by rw [eraseCoVarsToZero_eq_self (hasType_invariants hArgZero).1]; exact hArgZero)
          (by rw [eraseCoVarsToZero_eq_self (hasType_invariants hArgZero).1]; exact hArgOne) hSubstOk)
    | .upGM0Ty hA =>
      have subA := substAt_hasType hA
      subst hΞ
      have hZ0 := outSubstFVec_zero .zero arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut) hArgLen
      rw [outSubstFVec_zero σ arg Ξ_pre Ξ_post _ hArgLen]
      simp only [mkShift, substAt, ABT.subst, substKids, liftSubst_zero]
      exact .upGM0Ty
        (by rw [← hZ0]; exact subA Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _))
    | .upGM0 hA ht =>
      have subA := substAt_hasType hA
      have subt := substAt_hasType ht
      subst hΞ
      have hZ0 := outSubstFVec_zero .zero arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut) hArgLen
      rw [outSubstFVec_zero σ arg Ξ_pre Ξ_post _ hArgLen]
      simp only [mkShift, substAt, ABT.subst, substKids, liftSubst_zero]
      exact .upGM0
        (by rw [← hZ0]; exact subA Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _))
        (by rw [← hZ0]; exact subt Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _))
    | .constGlobal hNoCo hMode hDef hFlow hClB hClT hBody =>
      subst hΞ
      have hNoCo' := noCoVars_after_subst arg hNoCo
      rw [outSubstFVec_zero σ arg Ξ_pre Ξ_post _ hArgLen,
          substAt, substAt, closed_subst_bypass _ _ hClT]
      exact .constGlobal hNoCo' hMode hDef hFlow hClB hClT hBody
    | .subUsage (γ' := γ') ht hSub =>
      have subt := substAt_hasType ht
      subst hΞ
      obtain ⟨hLenOld, hLenNew⟩ := substCtx_lengths arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut)
      cases σ with
      | zero =>
        dsimp only [outSubstFVec] at hSubstOk ⊢
        exact subt Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) hSubstOk
      | one =>
        dsimp only [outSubstFVec] at hSubstOk ⊢
        have hLG : γ.length = Ξ_pre.length + 1 + Ξ_post.length := by
          rw [(subFVec_lengths hSub).2, hLenOld]
        have hScOk := validFVec_scale_of_substFVecAt _ _ hArgLen hLG hSubstOk
        have hSubOut := subFVec_substFVecAt_valid _ _ (hLenOld ▸ hSub) hScOk hSubstOk
        have hImpSub := subFVec_live hSub Ξ_pre.length
        exact .subUsage
          (subt Ξ_pre Ξ_post rfl hArgLen hArgZero
            (fun _ hne => hArgOne rfl (hImpSub hne)) (subFVec_valid_ends hSubOut).1)
          (by rw [hLenNew]; exact hSubOut)
    | .subType ht hSub hWfB =>
      have subt := substAt_hasType ht
      have subWfB := substAt_hasType hWfB
      subst hΞ
      have hZ0 := outSubstFVec_zero .zero arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut) hArgLen
      have hSafeEnv : ∀ i, isSubstSafeABT (substAtEnv Ξ_pre.length arg i) = true := by
        intro i; unfold substAtEnv
        by_cases h1 : i < Ξ_pre.length
        · simp [h1, isSubstSafeABT]
        · by_cases h2 : i = Ξ_pre.length
          · simp [h2, isSubstSafe_rename _ _ (hasType_isSubstSafe hArgZero)]
          · simp [h1, h2, isSubstSafeABT]
      exact .subType
        (subt Ξ_pre Ξ_post rfl hArgLen hArgZero hArgOne hSubstOk)
        (hSub.subst_fixed _ hSafeEnv)
        (by rw [← hZ0]; exact subWfB Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) (validFVec_zeroFVec .zero _))

  theorem substAt_hasKProducer {E : GlobalEnv} {U : UnfoldSet}
      {Ξ : DepCtx} {σ : Stratum} {γ : FIPVec} {P A : ABT}
      (h : HasKProducer E U Ξ σ γ P A)
      (Ξ_pre Ξ_post : DepCtx) {A_cut arg : ABT} {m_cut : AuroraMode} {q_cut : FIPGrade}
      {γ_arg : FIPVec}
      (hΞ : Ξ = Ξ_pre ++ [BinderSlot.valVar A_cut m_cut q_cut] ++ Ξ_post)
      (hArgLen : γ_arg.length = Ξ_post.length)
      (hArgZero : HasType E U (eraseCoVarsToZero Ξ_post) .zero m_cut (zeroFVec Ξ_post.length) arg A_cut)
      (hArgOne : σ = .one → gradeAt Ξ_pre.length γ ≠ .zero →
                 HasType E U (eraseCoVarsToZero Ξ_post) .one m_cut γ_arg arg A_cut)
      (hSubstOk : ValidFVec σ (Ξ_pre.length + Ξ_post.length)
                    (outSubstFVec σ Ξ_pre.length Ξ_post.length γ_arg γ)) :
      HasKProducer E U (substCtxPrefix arg Ξ_pre ++ Ξ_post) σ
        (outSubstFVec σ Ξ_pre.length Ξ_post.length γ_arg γ)
        (substAt Ξ_pre.length arg P) (substAt Ξ_pre.length arg A) := by
    match (generalizing := true) h with
    | .valToK hm hv =>
      have subv := substAt_hasType hv
      subst hΞ
      have hArgL' : γ_arg.length = (eraseCoVarsToZero Ξ_post).length := by
        rw [eraseCoVarsToZero_length]; exact hArgLen
      have hArgZ' : HasType E U (eraseCoVarsToZero Ξ_post) .zero m_cut
          (zeroFVec (eraseCoVarsToZero Ξ_post).length) arg A_cut := by
        rw [eraseCoVarsToZero_length]; exact hArgZero
      have ihv := subv (eraseCoVarsToZero Ξ_pre) (eraseCoVarsToZero Ξ_post)
        (q_cut := q_cut) (by simp only [eraseCoVars_append, eraseCoVarsToZero])
        hArgL' hArgZ'
        (fun hσ hne => hArgOne hσ (by simpa [eraseCoVarsToZero_length] using hne))
        (by simpa [eraseCoVarsToZero_length] using hSubstOk)
      simp only [eraseCoVarsToZero_length] at ihv
      have hCtxEq := erase_substCtx_append arg Ξ_pre Ξ_post
      rw [← hCtxEq] at ihv
      exact .valToK hm ihv
    | .forceM0K hA hV =>
      have subA := substAt_hasType hA
      have subV := substAt_hasType hV
      subst hΞ
      have hArgL' : γ_arg.length = (eraseCoVarsToZero Ξ_post).length := by
        rw [eraseCoVarsToZero_length]; exact hArgLen
      have hArgZ' : HasType E U (eraseCoVarsToZero Ξ_post) .zero m_cut
          (zeroFVec (eraseCoVarsToZero Ξ_post).length) arg A_cut := by
        rw [eraseCoVarsToZero_length]; exact hArgZero
      have hZ0 := outSubstFVec_zero .zero arg (eraseCoVarsToZero Ξ_pre) (eraseCoVarsToZero Ξ_post)
        (.valVar A_cut m_cut q_cut) hArgL'
      have ihA := subA (eraseCoVarsToZero Ξ_pre) (eraseCoVarsToZero Ξ_post)
        (q_cut := q_cut) (by simp only [eraseCoVars_append, eraseCoVarsToZero])
        hArgL' hArgZ' (fun h => by cases h) (validFVec_zeroFVec .zero _)
      have ihV := subV (eraseCoVarsToZero Ξ_pre) (eraseCoVarsToZero Ξ_post)
        (q_cut := q_cut) (by simp only [eraseCoVars_append, eraseCoVarsToZero])
        hArgL' hArgZ'
        (fun hσ hne => hArgOne hσ (by simpa [eraseCoVarsToZero_length] using hne))
        (by simpa [eraseCoVarsToZero_length] using hSubstOk)
      have hCtxEq := erase_substCtx_append arg Ξ_pre Ξ_post
      have hZLen : zeroFVec (Ξ_pre ++ [BinderSlot.valVar A_cut m_cut q_cut] ++ Ξ_post).length =
          zeroFVec (eraseCoVarsToZero Ξ_pre ++ [BinderSlot.valVar A_cut m_cut q_cut] ++ eraseCoVarsToZero Ξ_post).length := by
        simp [List.length_append]
      have ihA' := ihA
      rw [hZLen] at ihA'
      rw [hZ0] at ihA'
      simp only [eraseCoVarsToZero_length] at ihA' ihV
      rw [← hCtxEq] at ihA' ihV
      rw [eraseCoVarsToZero_length] at ihA'
      simp only [mkShift, substAt, ABT.subst, substKids, liftSubst_zero]
      simp only [mkShift, substAt, ABT.subst, substKids, liftSubst_zero] at ihV
      exact .forceM0K ihA' ihV
    | .mu (A := A₀) (cmd := cmd₀) hA hCmd =>
      have subA := substAt_hasType hA
      have subCmd := substAt_hasKCmd hCmd
      subst hΞ
      have hArgL' : γ_arg.length = (eraseCoVarsToZero Ξ_post).length := by
        rw [eraseCoVarsToZero_length]; exact hArgLen
      have hArgZ' : HasType E U (eraseCoVarsToZero Ξ_post) .zero m_cut
          (zeroFVec (eraseCoVarsToZero Ξ_post).length) arg A_cut := by
        rw [eraseCoVarsToZero_length]; exact hArgZero
      have hZLen : zeroFVec (Ξ_pre ++ [BinderSlot.valVar A_cut m_cut q_cut] ++ Ξ_post).length =
          zeroFVec (eraseCoVarsToZero Ξ_pre ++ [BinderSlot.valVar A_cut m_cut q_cut] ++ eraseCoVarsToZero Ξ_post).length := by
        simp [List.length_append]
      have ihA := subA
        (eraseCoVarsToZero Ξ_pre) (eraseCoVarsToZero Ξ_post)
        (q_cut := q_cut) (by simp only [eraseCoVars_append, eraseCoVarsToZero])
        hArgL' hArgZ' (fun h => by cases h) (validFVec_zeroFVec .zero _)
      rw [hZLen, outSubstFVec_zero .zero arg _ _ _ hArgL'] at ihA
      simp only [eraseCoVarsToZero_length] at ihA
      have hCtxEq := erase_substCtx_append arg Ξ_pre Ξ_post
      have hZNew : zeroFVec (substCtxPrefix arg (eraseCoVarsToZero Ξ_pre) ++ eraseCoVarsToZero Ξ_post).length =
          zeroFVec (substCtxPrefix arg Ξ_pre ++ Ξ_post).length := by simp [List.length_append]
      rw [hZNew, ← hCtxEq] at ihA
      have hConsOk : ValidFVec σ ((Ξ_pre.length + 1) + Ξ_post.length)
          (outSubstFVec σ (Ξ_pre.length + 1) Ξ_post.length γ_arg (.zero :: γ)) := by
        rw [outSubstFVec_cons σ .zero _ _ _ _ (fun _ => rfl)]
        have h1 : (Ξ_pre.length + 1) + Ξ_post.length = (Ξ_pre.length + Ξ_post.length) + 1 := by omega
        rw [h1]
        exact .cons (by cases σ <;> rfl) hSubstOk
      have ihCmd := subCmd ((.coVar A₀) :: Ξ_pre) Ξ_post rfl
        hArgLen hArgZero (fun hσ hne => hArgOne hσ hne) hConsOk
      simp only [List.length_cons] at ihCmd
      rw [outSubstFVec_cons σ .zero _ _ _ _ (fun _ => rfl)] at ihCmd
      have hMuEq : substAt Ξ_pre.length arg (mkMu A₀ cmd₀) =
          mkMu (substAt Ξ_pre.length arg A₀) (substAt (Ξ_pre.length + 1) arg cmd₀) := by
        simp [mkMu, substAt, ABT.subst, substKids, liftSubst_substAtEnv]
      rw [hMuEq]
      exact .mu ihA ihCmd
    | .subUsage (γ' := γ') hP hSub =>
      have subP := substAt_hasKProducer hP
      subst hΞ
      obtain ⟨hLenOld, hLenNew⟩ := substCtx_lengths arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut)
      cases σ with
      | zero =>
        dsimp only [outSubstFVec] at hSubstOk ⊢
        exact subP Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) hSubstOk
      | one =>
        dsimp only [outSubstFVec] at hSubstOk ⊢
        have hLG : γ.length = Ξ_pre.length + 1 + Ξ_post.length := by
          rw [(subFVec_lengths hSub).2, hLenOld]
        have hScOk := validFVec_scale_of_substFVecAt _ _ hArgLen hLG hSubstOk
        have hSubOut := subFVec_substFVecAt_valid _ _ (hLenOld ▸ hSub) hScOk hSubstOk
        have hImpSub := subFVec_live hSub Ξ_pre.length
        exact .subUsage
          (subP Ξ_pre Ξ_post rfl hArgLen hArgZero
            (fun _ hne => hArgOne rfl (hImpSub hne)) (subFVec_valid_ends hSubOut).1)
          (by rw [hLenNew]; exact hSubOut)

  theorem substAt_hasKConsumer {E : GlobalEnv} {U : UnfoldSet}
      {Ξ : DepCtx} {σ : Stratum} {γ : FIPVec} {C A : ABT}
      (h : HasKConsumer E U Ξ σ γ C A)
      (Ξ_pre Ξ_post : DepCtx) {A_cut arg : ABT} {m_cut : AuroraMode} {q_cut : FIPGrade}
      {γ_arg : FIPVec}
      (hΞ : Ξ = Ξ_pre ++ [BinderSlot.valVar A_cut m_cut q_cut] ++ Ξ_post)
      (hArgLen : γ_arg.length = Ξ_post.length)
      (hArgZero : HasType E U (eraseCoVarsToZero Ξ_post) .zero m_cut (zeroFVec Ξ_post.length) arg A_cut)
      (hArgOne : σ = .one → gradeAt Ξ_pre.length γ ≠ .zero →
                 HasType E U (eraseCoVarsToZero Ξ_post) .one m_cut γ_arg arg A_cut)
      (hSubstOk : ValidFVec σ (Ξ_pre.length + Ξ_post.length)
                    (outSubstFVec σ Ξ_pre.length Ξ_post.length γ_arg γ)) :
      HasKConsumer E U (substCtxPrefix arg Ξ_pre ++ Ξ_post) σ
        (outSubstFVec σ Ξ_pre.length Ξ_post.length γ_arg γ)
        (substAt Ξ_pre.length arg C) (substAt Ξ_pre.length arg A) := by
    match (generalizing := true) h with
    | .coVar hLk hWfA =>
      have subWfA := substAt_hasType hWfA
      subst hΞ
      obtain ⟨j, A₁, hBvEq, hLk1, hTyEq⟩ := lookup_subst_coVar arg Ξ_pre Ξ_post hLk
      have hArgL' : γ_arg.length = (eraseCoVarsToZero Ξ_post).length := by
        rw [eraseCoVarsToZero_length]; exact hArgLen
      have hArgZ' : HasType E U (eraseCoVarsToZero Ξ_post) .zero m_cut
          (zeroFVec (eraseCoVarsToZero Ξ_post).length) arg A_cut := by
        rw [eraseCoVarsToZero_length]; exact hArgZero
      have hZLen : zeroFVec (Ξ_pre ++ [BinderSlot.valVar A_cut m_cut q_cut] ++ Ξ_post).length =
          zeroFVec (eraseCoVarsToZero Ξ_pre ++ [BinderSlot.valVar A_cut m_cut q_cut] ++ eraseCoVarsToZero Ξ_post).length := by
        simp [List.length_append]
      have ihWf := subWfA
        (eraseCoVarsToZero Ξ_pre) (eraseCoVarsToZero Ξ_post)
        (q_cut := q_cut) (by simp only [eraseCoVars_append, eraseCoVarsToZero])
        hArgL' hArgZ' (fun h => by cases h) (validFVec_zeroFVec .zero _)
      rw [hZLen, outSubstFVec_zero .zero arg _ _ _ hArgL'] at ihWf
      simp only [eraseCoVarsToZero_length] at ihWf
      have hCtxEq := erase_substCtx_append arg Ξ_pre Ξ_post
      have hZNew : zeroFVec (substCtxPrefix arg (eraseCoVarsToZero Ξ_pre) ++ eraseCoVarsToZero Ξ_post).length =
          zeroFVec (substCtxPrefix arg Ξ_pre ++ Ξ_post).length := by simp [List.length_append]
      rw [hZNew, ← hCtxEq, ← hTyEq] at ihWf
      rw [outSubstFVec_zero σ arg Ξ_pre Ξ_post _ hArgLen, hBvEq, ← hTyEq]
      exact .coVar hLk1 ihWf
    | .muTilde (q := q) (d := d) (A := A₀) (cmd := cmd₀) hq hHead hA hCmd =>
      have subA := substAt_hasType hA
      have subCmd := substAt_hasKCmd hCmd
      subst hΞ
      have hArgL' : γ_arg.length = (eraseCoVarsToZero Ξ_post).length := by
        rw [eraseCoVarsToZero_length]; exact hArgLen
      have hArgZ' : HasType E U (eraseCoVarsToZero Ξ_post) .zero m_cut
          (zeroFVec (eraseCoVarsToZero Ξ_post).length) arg A_cut := by
        rw [eraseCoVarsToZero_length]; exact hArgZero
      have hZLen : zeroFVec (Ξ_pre ++ [BinderSlot.valVar A_cut m_cut q_cut] ++ Ξ_post).length =
          zeroFVec (eraseCoVarsToZero Ξ_pre ++ [BinderSlot.valVar A_cut m_cut q_cut] ++ eraseCoVarsToZero Ξ_post).length := by
        simp [List.length_append]
      have ihA := subA
        (eraseCoVarsToZero Ξ_pre) (eraseCoVarsToZero Ξ_post)
        (q_cut := q_cut) (by simp only [eraseCoVars_append, eraseCoVarsToZero])
        hArgL' hArgZ' (fun h => by cases h) (validFVec_zeroFVec .zero _)
      rw [hZLen, outSubstFVec_zero .zero arg _ _ _ hArgL'] at ihA
      simp only [eraseCoVarsToZero_length] at ihA
      have hCtxEq := erase_substCtx_append arg Ξ_pre Ξ_post
      have hZNew : zeroFVec (substCtxPrefix arg (eraseCoVarsToZero Ξ_pre) ++ eraseCoVarsToZero Ξ_post).length =
          zeroFVec (substCtxPrefix arg Ξ_pre ++ Ξ_post).length := by simp [List.length_append]
      rw [hZNew, ← hCtxEq] at ihA
      have hdZ : σ == .zero → d = .zero := by
        intro hσ; cases σ with | zero => exact eq_of_beq hHead | one => cases hσ
      have hConsOk : ValidFVec σ ((Ξ_pre.length + 1) + Ξ_post.length)
          (outSubstFVec σ (Ξ_pre.length + 1) Ξ_post.length γ_arg (d :: γ)) := by
        rw [outSubstFVec_cons σ d _ _ _ _ hdZ]
        have h1 : (Ξ_pre.length + 1) + Ξ_post.length = (Ξ_pre.length + Ξ_post.length) + 1 := by omega
        rw [h1]
        cases hasKCmd_validFVec hCmd with | cons hdOk _ => exact .cons hdOk hSubstOk
      have ihCmd := subCmd ((.valVar A₀ .M0 q) :: Ξ_pre) Ξ_post rfl
        hArgLen hArgZero (fun hσ hne => hArgOne hσ hne) hConsOk
      simp only [List.length_cons] at ihCmd
      rw [outSubstFVec_cons σ d _ _ _ _ hdZ] at ihCmd
      have hMtEq : substAt Ξ_pre.length arg (mkMuTilde A₀ cmd₀) =
          mkMuTilde (substAt Ξ_pre.length arg A₀) (substAt (Ξ_pre.length + 1) arg cmd₀) := by
        simp [mkMuTilde, substAt, ABT.subst, substKids, liftSubst_substAtEnv]
      rw [hMtEq]
      exact .muTilde hq hHead ihA ihCmd
    | .subUsage (γ' := γ') hC hSub =>
      have subC := substAt_hasKConsumer hC
      subst hΞ
      obtain ⟨hLenOld, hLenNew⟩ := substCtx_lengths arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut)
      cases σ with
      | zero =>
        dsimp only [outSubstFVec] at hSubstOk ⊢
        exact subC Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) hSubstOk
      | one =>
        dsimp only [outSubstFVec] at hSubstOk ⊢
        have hLG : γ.length = Ξ_pre.length + 1 + Ξ_post.length := by
          rw [(subFVec_lengths hSub).2, hLenOld]
        have hScOk := validFVec_scale_of_substFVecAt _ _ hArgLen hLG hSubstOk
        have hSubOut := subFVec_substFVecAt_valid _ _ (hLenOld ▸ hSub) hScOk hSubstOk
        have hImpSub := subFVec_live hSub Ξ_pre.length
        exact .subUsage
          (subC Ξ_pre Ξ_post rfl hArgLen hArgZero
            (fun _ hne => hArgOne rfl (hImpSub hne)) (subFVec_valid_ends hSubOut).1)
          (by rw [hLenNew]; exact hSubOut)

  theorem substAt_hasKCmd {E : GlobalEnv} {U : UnfoldSet}
      {Ξ : DepCtx} {σ : Stratum} {γ : FIPVec} {cmd : ABT}
      (h : HasKCmd E U Ξ σ γ cmd)
      (Ξ_pre Ξ_post : DepCtx) {A_cut arg : ABT} {m_cut : AuroraMode} {q_cut : FIPGrade}
      {γ_arg : FIPVec}
      (hΞ : Ξ = Ξ_pre ++ [BinderSlot.valVar A_cut m_cut q_cut] ++ Ξ_post)
      (hArgLen : γ_arg.length = Ξ_post.length)
      (hArgZero : HasType E U (eraseCoVarsToZero Ξ_post) .zero m_cut (zeroFVec Ξ_post.length) arg A_cut)
      (hArgOne : σ = .one → gradeAt Ξ_pre.length γ ≠ .zero →
                 HasType E U (eraseCoVarsToZero Ξ_post) .one m_cut γ_arg arg A_cut)
      (hSubstOk : ValidFVec σ (Ξ_pre.length + Ξ_post.length)
                    (outSubstFVec σ Ξ_pre.length Ξ_post.length γ_arg γ)) :
      HasKCmd E U (substCtxPrefix arg Ξ_pre ++ Ξ_post) σ
        (outSubstFVec σ Ξ_pre.length Ξ_post.length γ_arg γ)
        (substAt Ξ_pre.length arg cmd) := by
    match (generalizing := true) h with
    | .cutCmd (γ₁ := γ₁) (γ₂ := γ₂) (pol := pol) (P := P₀) (A := A₀) (C := C₀) hP hC hAdOk =>
      have subP := substAt_hasKProducer hP
      have subC := substAt_hasKConsumer hC
      subst hΞ
      obtain ⟨hLenOld, hLenNew⟩ := substCtx_lengths arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut)
      have hL1 : γ₁.length = Ξ_pre.length + 1 + Ξ_post.length := by
        rw [(subFVec_lengths (hasKProducer_validFVec hP)).1, hLenOld]
      have hL2 : γ₂.length = Ξ_pre.length + 1 + Ξ_post.length := by
        rw [(subFVec_lengths (hasKConsumer_validFVec hC)).1, hLenOld]
      obtain ⟨hEqAdd, hV1, hV2, hImp1, hImp2⟩ :=
        outSubstFVec_add_split σ Ξ_pre.length Ξ_post.length hArgLen hL1 hL2
          (hLenOld ▸ hAdOk) hSubstOk
      have hKcEq : substAt Ξ_pre.length arg (mkKCmdCut pol P₀ A₀ C₀) =
          mkKCmdCut pol (substAt Ξ_pre.length arg P₀)
            (substAt Ξ_pre.length arg A₀) (substAt Ξ_pre.length arg C₀) := by
        simp [mkKCmdCut, substAt, ABT.subst, substKids, liftSubst_substAtEnv]
      rw [hKcEq, hEqAdd]
      exact .cutCmd
        (subP Ξ_pre Ξ_post rfl hArgLen hArgZero
          (fun hσ hne => hArgOne hσ (hImp1 hσ hne)) hV1)
        (subC Ξ_pre Ξ_post rfl hArgLen hArgZero
          (fun hσ hne => hArgOne hσ (hImp2 hσ hne)) hV2)
        (by rw [hLenNew, ← hEqAdd]; exact hSubstOk)
    | .haltCmd (P := P₀) hP =>
      have subP := substAt_hasKProducer hP
      subst hΞ
      have hKhEq : substAt Ξ_pre.length arg (mkKCmdHalt P₀) =
          mkKCmdHalt (substAt Ξ_pre.length arg P₀) := by
        simp [mkKCmdHalt, substAt, ABT.subst, substKids, liftSubst_substAtEnv]
      rw [hKhEq]
      exact .haltCmd (subP Ξ_pre Ξ_post rfl hArgLen hArgZero hArgOne hSubstOk)
    | .subUsage (γ' := γ') hCmd hSub =>
      have subCmd := substAt_hasKCmd hCmd
      subst hΞ
      obtain ⟨hLenOld, hLenNew⟩ := substCtx_lengths arg Ξ_pre Ξ_post (.valVar A_cut m_cut q_cut)
      cases σ with
      | zero =>
        dsimp only [outSubstFVec] at hSubstOk ⊢
        exact subCmd Ξ_pre Ξ_post rfl hArgLen hArgZero (fun h => by cases h) hSubstOk
      | one =>
        dsimp only [outSubstFVec] at hSubstOk ⊢
        have hLG : γ.length = Ξ_pre.length + 1 + Ξ_post.length := by
          rw [(subFVec_lengths hSub).2, hLenOld]
        have hScOk := validFVec_scale_of_substFVecAt _ _ hArgLen hLG hSubstOk
        have hSubOut := subFVec_substFVecAt_valid _ _ (hLenOld ▸ hSub) hScOk hSubstOk
        have hImpSub := subFVec_live hSub Ξ_pre.length
        exact .subUsage
          (subCmd Ξ_pre Ξ_post rfl hArgLen hArgZero
            (fun _ hne => hArgOne rfl (hImpSub hne)) (subFVec_valid_ends hSubOut).1)
          (by rw [hLenNew]; exact hSubOut)
end

/-- An open typing derivation in a one-binder linear context `Ξ = [.valVar mkWord64Ty .M0 .lin]`
typing `x + 1 : Word64` (`mkPrimBin .add (.bvar 0) (mkPrimLit 1)`). -/
theorem hasType_open_witness :
    HasType emptyGlobalEnv emptyUnfoldSet [.valVar mkWord64Ty .M0 .lin]
      .one .M0 [.lin] (mkPrimBin .add (.bvar 0) (mkPrimLit 1)) mkWord64Ty :=
  have hx : HasType emptyGlobalEnv emptyUnfoldSet [.valVar mkWord64Ty .M0 .lin]
      .one .M0 [.lin] (.bvar 0) mkWord64Ty :=
    .var (Ξ := [.valVar mkWord64Ty .M0 .lin]) (σ := .one) (m := .M0) (m₀ := .M0)
      (i := 0) (A₀ := mkWord64Ty) (q₀ := .lin) (g := .lin) (l := 0) (gProp := false)
      trivial (by decide) rfl rfl rfl (by decide) rfl
      (.word64Ty (Ξ := [.valVar mkWord64Ty .M0 .lin]) (m := .M0) trivial (by decide))
  have h1 : HasType emptyGlobalEnv emptyUnfoldSet [.valVar mkWord64Ty .M0 .lin]
      .one .M0 [.zero] (mkPrimLit 1) mkWord64Ty :=
    .primLit (Ξ := [.valVar mkWord64Ty .M0 .lin]) (m := .M0) trivial (by decide) 1
  .primBin (γ₁ := [.lin]) (γ₂ := [.zero]) .add hx h1 (.cons rfl .nil)

theorem substitutes_witness : Substitutes hasType_open_witness :=
  substAt_hasType hasType_open_witness

/-- **Top-Binder Dependent Substitution (`subst0_hasType`):**
Specializes `substAt_hasType` to `c = 0` (`Ξ_pre = []`): given `body : B` in `(.valVar A m q) :: Ξ`
with head demand `d` (`headDemandOk σ d q = true`) and `arg : A` in `Ξ` at `argStratum σ q`,
`substAt 0 arg body` has type `substAt 0 arg B` in `Ξ`! -/
theorem subst0_hasType {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ_body γ_arg : FIPVec}
    {q d : FIPGrade} {A B body arg : ABT}
    (hHead : headDemandOk σ d q = true)
    (hBody : HasType E U ((.valVar A m q) :: Ξ) σ m (d :: γ_body) body B)
    (hArg : HasType E U Ξ (argStratum σ q) m γ_arg arg A)
    (hOutOk : ValidFVec σ Ξ.length
      (match (generalizing := false) σ with
       | .zero => zeroFVec Ξ.length
       | .one  => addFVec (scaleFVec (usageOfGrade d) γ_arg) γ_body)) :
    HasType E U Ξ σ m
      (match (generalizing := false) σ with
       | .zero => zeroFVec Ξ.length
       | .one  => addFVec (scaleFVec (usageOfGrade d) γ_arg) γ_body)
      (substAt 0 arg body) (substAt 0 arg B) := by
  have hArgLen : γ_arg.length = Ξ.length := (subFVec_lengths (hasType_invariants hArg).2.2.1).1
  have hArgZ := demote_to_zero hArg
  have hSub := substAt_hasType hBody [] Ξ rfl hArgLen hArgZ
    (fun hσ hdNe => by
      subst hσ
      have hqNe : q ≠ .zero := by
        intro hq0; subst hq0
        exact hdNe (eq_of_beq hHead)
      have hAs : argStratum .one q = .one := by
        cases q <;> first | exact absurd rfl hqNe | rfl
      rw [hAs] at hArg; exact hArg)
    (by cases σ <;> simpa [outSubstFVec, substFVecAt] using hOutOk)
  cases σ <;> simpa [substCtxPrefix, outSubstFVec, substFVecAt] using hSub

/-- Applies `subst0_hasType` (and `substitutes_witness`) to the open linear derivation
`hasType_open_witness` (`x : Word64 ⊢ x + 1 : Word64`) with closed argument `mkPrimLit 41`,
giving the closed judgment `[] ; .one ; .M0 ; [] ⊢ 41 + 1 : Word64`. -/
theorem subst0_hasType_closed_witness :
    HasType emptyGlobalEnv emptyUnfoldSet [] .one .M0 []
      (mkPrimBin .add (mkPrimLit 41) (mkPrimLit 1)) mkWord64Ty :=
  subst0_hasType (Ξ := []) (σ := .one) (m := .M0) (γ_body := []) (γ_arg := [])
    (q := .lin) (d := .lin) rfl hasType_open_witness
    (.primLit (Ξ := []) (m := .M0) trivial (by decide) 41)
    .nil

/-- Direct instantiation of `substitutes_witness` at `Ξ_pre = [], Ξ_post = []` with closed argument
`mkPrimLit 41`: the context split `hΞ` holds by `rfl`. -/
theorem substitutes_witness_closed_instantiation :
    HasType emptyGlobalEnv emptyUnfoldSet [] .one .M0 []
      (mkPrimBin .add (mkPrimLit 41) (mkPrimLit 1)) mkWord64Ty :=
  substitutes_witness [] [] (γ_arg := []) rfl rfl
    (.primLit (Ξ := []) (m := .M0) trivial (by decide) 41)
    (fun _ _ => .primLit (Ξ := []) (m := .M0) trivial (by decide) 41)
    .nil

end Aurora.Core.DependentTyping

end
