module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.DependentTyping.Typing
import all Aurora.Core.ABTAndCAM.Kernel
import all Aurora.Core.ModesAndGrades

public section

namespace Aurora.Core.DependentTyping

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Judge

/-! ### Structural Typing Invariants, Fire-Triangle Resolution, Ghost Isolation, & Co-Telescope Witnesses -/

mutual
  /-- **Structural & Fire-Triangle Invariant (`hasType_invariants`):**
  Every `HasType E U Ξ σ m γ t A` derivation guarantees:
  1. `NoCoVars Ξ` and `m ≠ .K` (single-conclusion context),
  2. `ValidFVec σ Ξ.length γ` (well-formed, `.bot`-free resource demand vector of length `Ξ.length`),
  3. **`isSubstSafeABT t = true`** (every well-typed `L`/`M0`/`G` term is substitution-safe for
     dependent type families `B(x)`, whereas raw active `K` processes `mkMu` / `mkShift .downM0K`
     have `isSubstSafeABT = false` and are excluded until thunked via `mkShift .upM0K`!). -/
  theorem hasType_invariants {E : GlobalEnv} {U : UnfoldSet}
      {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec} {t A : ABT} :
      HasType E U Ξ σ m γ t A →
      NoCoVars Ξ ∧ m ≠ .K ∧ ValidFVec σ Ξ.length γ ∧ isSubstSafeABT t = true
    | .var (Ξ := Ξ) (σ := σ) (i := i) (g := g) hNoCo hMode _ _ _ _ hgOk _ => by
      refine ⟨hNoCo, hMode, ?_, rfl⟩
      cases σ with
      | zero => exact validFVec_zeroFVec .zero Ξ.length
      | one =>
        simp only [Bool.and_eq_true] at hgOk
        exact validFVec_unitFVec Ξ.length i (subDemand_ne_bot hgOk.2).1
    | .univ _ _ hNoCo hMode _ => ⟨hNoCo, hMode, validFVec_zeroFVec _ _, rfl⟩
    | .emptyTy hNoCo hMode => ⟨hNoCo, hMode, validFVec_zeroFVec _ _, rfl⟩
    | .unitTy hNoCo hMode => ⟨hNoCo, hMode, validFVec_zeroFVec _ _, rfl⟩
    | .boolTy hNoCo hMode => ⟨hNoCo, hMode, validFVec_zeroFVec _ _, rfl⟩
    | .word64Ty hNoCo hMode => ⟨hNoCo, hMode, validFVec_zeroFVec _ _, rfl⟩
    | .natTy hNoCo hMode => ⟨hNoCo, hMode, validFVec_zeroFVec _ _, rfl⟩
    | .star hNoCo hMode => ⟨hNoCo, hMode, validFVec_zeroFVec _ _, rfl⟩
    | .boolVal hNoCo hMode _ => ⟨hNoCo, hMode, validFVec_zeroFVec _ _, rfl⟩
    | .primLit hNoCo hMode _ => ⟨hNoCo, hMode, validFVec_zeroFVec _ _, rfl⟩
    | .primBin _ ha hb hAddOk => by
      obtain ⟨hNoCo, hMode, _, hSa⟩ := hasType_invariants ha
      obtain ⟨_, _, _, hSb⟩ := hasType_invariants hb
      refine ⟨hNoCo, hMode, hAddOk, ?_⟩
      simp [mkPrimBin, isSubstSafeABT, isSubstSafeHead, isSubstSafeKids, hSa, hSb]
    | .natZero hNoCo hMode => ⟨hNoCo, hMode, validFVec_zeroFVec _ _, rfl⟩
    | .natSucc hn => by
      obtain ⟨hNoCo, hMode, hVal, hSn⟩ := hasType_invariants hn
      refine ⟨hNoCo, hMode, hVal, ?_⟩
      simp [mkNatSucc, isSubstSafeABT, isSubstSafeHead, isSubstSafeKids, hSn]
    | .sumTy hA hB => by
      obtain ⟨hNoCo, hMode, _, hSA⟩ := hasType_invariants hA
      obtain ⟨_, _, _, hSB⟩ := hasType_invariants hB
      refine ⟨hNoCo, hMode, validFVec_zeroFVec _ _, ?_⟩
      simp [mkSumTy, isSubstSafeABT, isSubstSafeHead, isSubstSafeKids, hSA, hSB]
    | .inl hA hB ha => by
      obtain ⟨hNoCo, hMode, _, hSA⟩ := hasType_invariants hA
      obtain ⟨_, _, _, hSB⟩ := hasType_invariants hB
      obtain ⟨_, _, hVal, hSa⟩ := hasType_invariants ha
      refine ⟨hNoCo, hMode, hVal, ?_⟩
      simp [mkInl, isSubstSafeABT, isSubstSafeHead, isSubstSafeKids, hSA, hSB, hSa]
    | .inr hA hB hb => by
      obtain ⟨hNoCo, hMode, _, hSA⟩ := hasType_invariants hA
      obtain ⟨_, _, _, hSB⟩ := hasType_invariants hB
      obtain ⟨_, _, hVal, hSb⟩ := hasType_invariants hb
      refine ⟨hNoCo, hMode, hVal, ?_⟩
      simp [mkInr, isSubstSafeABT, isSubstSafeHead, isSubstSafeKids, hSA, hSB, hSb]
    | .pi _ hA hB => by
      obtain ⟨hNoCo, hMode, _, hSA⟩ := hasType_invariants hA
      obtain ⟨_, _, _, hSB⟩ := hasType_invariants hB
      refine ⟨hNoCo, hMode, validFVec_zeroFVec _ _, ?_⟩
      simp [mkPi, mkScope1, isSubstSafeABT, isSubstSafeHead, isSubstSafeKids, hSA, hSB]
    | .lam _ _ hA _ hBody => by
      obtain ⟨hNoCo, hMode, _, hSA⟩ := hasType_invariants hA
      obtain ⟨_, _, hValB, hSBody⟩ := hasType_invariants hBody
      cases hValB with
      | cons _ hValTl =>
        refine ⟨hNoCo, hMode, hValTl, ?_⟩
        simp [mkLam, mkGradeTagNode, isSubstSafeABT, isSubstSafeHead, isSubstSafeKids, hSA, hSBody]
    | .app _ hf ha _ hAddOk => by
      obtain ⟨hNoCo, hMode, _, hSf⟩ := hasType_invariants hf
      obtain ⟨_, _, _, hSa⟩ := hasType_invariants ha
      refine ⟨hNoCo, hMode, hAddOk, ?_⟩
      simp [mkApp, isSubstSafeABT, isSubstSafeHead, isSubstSafeKids, hSf, hSa]
    | .coPi _ hA hB => by
      obtain ⟨hNoCo, hMode, _, hSA⟩ := hasType_invariants hA
      obtain ⟨_, _, _, hSB⟩ := hasType_invariants hB
      refine ⟨hNoCo, hMode, validFVec_zeroFVec _ _, ?_⟩
      simp [mkCoPi, mkScope1, isSubstSafeABT, isSubstSafeHead, isSubstSafeKids, hSA, hSB]
    | .coLam _ _ hA _ hBody => by
      obtain ⟨hNoCo, hMode, _, hSA⟩ := hasType_invariants hA
      obtain ⟨_, _, hValB, hSBody⟩ := hasType_invariants hBody
      cases hValB with
      | cons _ hValTl =>
        refine ⟨hNoCo, hMode, hValTl, ?_⟩
        simp [mkCoLam, mkGradeTagNode, isSubstSafeABT, isSubstSafeHead, isSubstSafeKids, hSA, hSBody]
    | .coApp _ hf ha _ hAddOk => by
      obtain ⟨hNoCo, hMode, _, hSf⟩ := hasType_invariants hf
      obtain ⟨_, _, _, hSa⟩ := hasType_invariants ha
      refine ⟨hNoCo, hMode, hAddOk, ?_⟩
      simp [mkCoApp, isSubstSafeABT, isSubstSafeHead, isSubstSafeKids, hSf, hSa]
    | .sigma _ hA hB => by
      obtain ⟨hNoCo, hMode, _, hSA⟩ := hasType_invariants hA
      obtain ⟨_, _, _, hSB⟩ := hasType_invariants hB
      refine ⟨hNoCo, hMode, validFVec_zeroFVec _ _, ?_⟩
      simp [mkSigma, mkScope1, isSubstSafeABT, isSubstSafeHead, isSubstSafeKids, hSA, hSB]
    | .pair _ hA hB ha hb _ hAddOk => by
      obtain ⟨hNoCo, hMode, _, hSA⟩ := hasType_invariants hA
      obtain ⟨_, _, _, hSB⟩ := hasType_invariants hB
      obtain ⟨_, _, _, hSa⟩ := hasType_invariants ha
      obtain ⟨_, _, _, hSb⟩ := hasType_invariants hb
      refine ⟨hNoCo, hMode, hAddOk, ?_⟩
      simp [mkPair, mkScope1, isSubstSafeABT, isSubstSafeHead, isSubstSafeKids, hSA, hSB, hSa, hSb]
    | .letPair _ _ _ _ hA _ hM hScrut hBody hAddOk => by
      obtain ⟨hNoCo, hMode, _, _⟩ := hasType_invariants hA
      obtain ⟨_, _, _, hSM⟩ := hasType_invariants hM
      obtain ⟨_, _, _, hSS⟩ := hasType_invariants hScrut
      obtain ⟨_, _, _, hSBd⟩ := hasType_invariants hBody
      refine ⟨hNoCo, hMode, hAddOk, ?_⟩
      simp [mkLetPair, isSubstSafeABT, isSubstSafeHead, isSubstSafeKids, hSS, hSM, hSBd]
    | .eqTy hA hu hv => by
      obtain ⟨hNoCo, hMode, _, hSA⟩ := hasType_invariants hA
      obtain ⟨_, _, _, hSu⟩ := hasType_invariants hu
      obtain ⟨_, _, _, hSv⟩ := hasType_invariants hv
      refine ⟨hNoCo, hMode, validFVec_zeroFVec _ _, ?_⟩
      simp [mkEq, isSubstSafeABT, isSubstSafeHead, isSubstSafeKids, hSA, hSu, hSv]
    | .refl hA hu => by
      obtain ⟨hNoCo, hMode, _, hSA⟩ := hasType_invariants hA
      obtain ⟨_, _, _, hSu⟩ := hasType_invariants hu
      refine ⟨hNoCo, hMode, validFVec_zeroFVec _ _, ?_⟩
      simp [mkRefl, isSubstSafeABT, isSubstSafeHead, isSubstSafeKids, hSA, hSu]
    | .certRing64 hL hR _ => by
      obtain ⟨hNoCo, hMode, _, hSL⟩ := hasType_invariants hL
      obtain ⟨_, _, _, hSR⟩ := hasType_invariants hR
      refine ⟨hNoCo, hMode, validFVec_zeroFVec _ _, ?_⟩
      simp [mkCertRing64, isSubstSafeABT, isSubstSafeHead, isSubstSafeKids, hSL, hSR]
    | .eqElim _ hA _ _ hP hM hRefl => by
      obtain ⟨hNoCo, hMode, _, _⟩ := hasType_invariants hA
      obtain ⟨_, _, _, hSP⟩ := hasType_invariants hP
      obtain ⟨_, _, _, hSM⟩ := hasType_invariants hM
      obtain ⟨_, _, hVal, hSR⟩ := hasType_invariants hRefl
      refine ⟨hNoCo, hMode, hVal, ?_⟩
      simp [mkEqElim, isSubstSafeABT, isSubstSafeHead, isSubstSafeKids, hSP, hSM, hSR]
    | .isect hA hB => by
      obtain ⟨hNoCo, hMode, _, hSA⟩ := hasType_invariants hA
      obtain ⟨_, _, _, hSB⟩ := hasType_invariants hB
      refine ⟨hNoCo, hMode, validFVec_zeroFVec _ _, ?_⟩
      simp [mkIsect, mkScope1, isSubstSafeABT, isSubstSafeHead, isSubstSafeKids, hSA, hSB]
    | .isectIntro hA hB hw hp _ => by
      obtain ⟨hNoCo, hMode, _, hSA⟩ := hasType_invariants hA
      obtain ⟨_, _, _, hSB⟩ := hasType_invariants hB
      obtain ⟨_, _, hVal, hSw⟩ := hasType_invariants hw
      obtain ⟨_, _, _, hSp⟩ := hasType_invariants hp
      refine ⟨hNoCo, hMode, hVal, ?_⟩
      simp [mkIPair, mkIsect, mkScope1, mkIPairInner, isSubstSafeABT, isSubstSafeHead, isSubstSafeKids, hSA, hSB, hSw, hSp]
    | .isectProjL hm => by
      obtain ⟨hNoCo, hMode, hVal, hSm⟩ := hasType_invariants hm
      refine ⟨hNoCo, hMode, hVal, ?_⟩
      simp [mkIProjL, isSubstSafeABT, isSubstSafeHead, isSubstSafeKids, hSm]
    | .isectProjR hm => by
      obtain ⟨hNoCo, hMode, hVal, hSm⟩ := hasType_invariants hm
      refine ⟨hNoCo, hMode, hVal, ?_⟩
      simp [mkIProjR, isSubstSafeABT, isSubstSafeHead, isSubstSafeKids, hSm]
    | .absurd hScrut hC => by
      obtain ⟨hNoCo, hMode, hVal, hSS⟩ := hasType_invariants hScrut
      obtain ⟨_, _, _, hSC⟩ := hasType_invariants hC
      have hSC' : isSubstSafeABT (ABT.rename (· + 1) _) = true := isSubstSafe_rename (· + 1) _ hSC
      refine ⟨hNoCo, hMode, hVal, ?_⟩
      simp [mkAbsurd, isSubstSafeABT, isSubstSafeHead, isSubstSafeKids, hSS, hSC']
    | .unitElim _ hM hScrut hBr hAddOk => by
      obtain ⟨hNoCo, hMode, _, hSS⟩ := hasType_invariants hScrut
      obtain ⟨_, _, _, hSM⟩ := hasType_invariants hM
      obtain ⟨_, _, _, hSBr⟩ := hasType_invariants hBr
      refine ⟨hNoCo, hMode, hAddOk, ?_⟩
      simp [mkUnitElim, isSubstSafeABT, isSubstSafeHead, isSubstSafeKids, hSS, hSM, hSBr]
    | .boolIf hC hScrut hT hF hAddOk => by
      obtain ⟨hNoCo, hMode, _, hSC⟩ := hasType_invariants hC
      obtain ⟨_, _, _, hSS⟩ := hasType_invariants hScrut
      obtain ⟨_, _, _, hST⟩ := hasType_invariants hT
      obtain ⟨_, _, _, hSF⟩ := hasType_invariants hF
      have hSC' := isSubstSafe_rename (· + 1) _ hSC
      refine ⟨hNoCo, hMode, hAddOk, ?_⟩
      simp [mkBoolElim, isSubstSafeABT, isSubstSafeHead, isSubstSafeKids, hSS, hSC', hST, hSF]
    | .boolElim _ hM hScrut hT hF hAddOk => by
      obtain ⟨hNoCo, hMode, _, hSS⟩ := hasType_invariants hScrut
      obtain ⟨_, _, _, hSM⟩ := hasType_invariants hM
      obtain ⟨_, _, _, hST⟩ := hasType_invariants hT
      obtain ⟨_, _, _, hSF⟩ := hasType_invariants hF
      refine ⟨hNoCo, hMode, hAddOk, ?_⟩
      simp [mkBoolElim, isSubstSafeABT, isSubstSafeHead, isSubstSafeKids, hSS, hSM, hST, hSF]
    | .sumElim _ _ _ hA _ hM hScrut hL hR hAddOk => by
      obtain ⟨hNoCo, hMode, _, _⟩ := hasType_invariants hA
      obtain ⟨_, _, _, hSM⟩ := hasType_invariants hM
      obtain ⟨_, _, _, hSS⟩ := hasType_invariants hScrut
      obtain ⟨_, _, _, hSL⟩ := hasType_invariants hL
      obtain ⟨_, _, _, hSR⟩ := hasType_invariants hR
      refine ⟨hNoCo, hMode, hAddOk, ?_⟩
      simp [mkSumElim, isSubstSafeABT, isSubstSafeHead, isSubstSafeKids, hSS, hSM, hSL, hSR]
    | .cut _ _ hA _ hp hCons _ hAddOk => by
      obtain ⟨hNoCo, hMode, _, hSA⟩ := hasType_invariants hA
      obtain ⟨_, _, _, hSp⟩ := hasType_invariants hp
      obtain ⟨_, _, _, hSC⟩ := hasType_invariants hCons
      refine ⟨hNoCo, hMode, hAddOk, ?_⟩
      simp [mkCut, isSubstSafeABT, isSubstSafeHead, isSubstSafeKids, hSp, hSA, hSC]
    | .upM0LTy hA => by
      obtain ⟨hNoCo, _, _, hSA⟩ := hasType_invariants hA
      refine ⟨hNoCo, by decide, validFVec_zeroFVec _ _, ?_⟩
      simp [mkShift, isSubstSafeABT, isSubstSafeHead, isSubstSafeKids, hSA]
    | .upM0L ht => by
      obtain ⟨hNoCo, _, hVal, hSt⟩ := hasType_invariants ht
      refine ⟨hNoCo, by decide, hVal, ?_⟩
      simp [mkShift, isSubstSafeABT, isSubstSafeHead, isSubstSafeKids, hSt]
    | .downM0L _ hv => by
      obtain ⟨hNoCo, _, hVal, hSv⟩ := hasType_invariants hv
      refine ⟨hNoCo, by decide, hVal, ?_⟩
      simp [mkShift, isSubstSafeABT, isSubstSafeHead, isSubstSafeKids, hSv]
    | .upM0KTy hA => by
      obtain ⟨hNoCo, _, _, _⟩ := hasType_invariants hA
      exact ⟨hNoCo, by decide, validFVec_zeroFVec _ _, rfl⟩
    | .upM0K hNoCo _ hP => ⟨hNoCo, by decide, hasKProducer_validFVec hP, rfl⟩
    | .coThunkTy hA => by
      obtain ⟨hNoCo, hMode, _, _⟩ := hasType_invariants hA
      exact ⟨hNoCo, hMode, validFVec_zeroFVec _ _, rfl⟩
    | .coThunk hNoCo _ hC => ⟨hNoCo, by decide, hasKConsumer_validFVec hC, rfl⟩
    | .upGM0Ty hA => by
      obtain ⟨hNoCo, _, _, _⟩ := hasType_invariants hA
      exact ⟨hNoCo, by decide, validFVec_zeroFVec _ _, rfl⟩
    | .upGM0 hA _ => by
      obtain ⟨hNoCo, _, _, _⟩ := hasType_invariants hA
      exact ⟨hNoCo, by decide, validFVec_zeroFVec _ _, rfl⟩
    | .constGlobal hNoCo hMode _ _ _ _ hBody => by
      obtain ⟨_, _, _, _⟩ := hasType_invariants hBody
      exact ⟨hNoCo, hMode, validFVec_zeroFVec _ _, rfl⟩
    | .subUsage ht hSub => by
      obtain ⟨hNoCo, hMode, _, hSt⟩ := hasType_invariants ht
      exact ⟨hNoCo, hMode, (subFVec_valid_ends hSub).2, hSt⟩
    | .subType ht _ _ => hasType_invariants ht

  theorem hasKProducer_validFVec {E : GlobalEnv} {U : UnfoldSet}
      {Ξ : DepCtx} {σ : Stratum} {γ : FIPVec} {P A : ABT} :
      HasKProducer E U Ξ σ γ P A → ValidFVec σ Ξ.length γ
    | .valToK (Ξ := Ξ) _ hv => by
      have h := (hasType_invariants hv).2.2.1
      rw [eraseCoVarsToZero_length] at h
      exact h
    | .forceM0K (Ξ := Ξ) _ hV => by
      have h := (hasType_invariants hV).2.2.1
      rw [eraseCoVarsToZero_length] at h
      exact h
    | .mu _ hCmd => by
      cases hasKCmd_validFVec hCmd with
      | cons _ hTl => exact hTl
    | .subUsage _ hSub => (subFVec_valid_ends hSub).2

  theorem hasKConsumer_validFVec {E : GlobalEnv} {U : UnfoldSet}
      {Ξ : DepCtx} {σ : Stratum} {γ : FIPVec} {C A : ABT} :
      HasKConsumer E U Ξ σ γ C A → ValidFVec σ Ξ.length γ
    | .coVar _ _ => validFVec_zeroFVec _ _
    | .muTilde _ _ _ hCmd => by
      cases hasKCmd_validFVec hCmd with
      | cons _ hTl => exact hTl
    | .subUsage _ hSub => (subFVec_valid_ends hSub).2

  theorem hasKCmd_validFVec {E : GlobalEnv} {U : UnfoldSet}
      {Ξ : DepCtx} {σ : Stratum} {γ : FIPVec} {cmd : ABT} :
      HasKCmd E U Ξ σ γ cmd → ValidFVec σ Ξ.length γ
    | .cutCmd _ _ hAddOk => hAddOk
    | .haltCmd hP => hasKProducer_validFVec hP
    | .subUsage _ hSub => (subFVec_valid_ends hSub).2
end

theorem hasType_isSubstSafe {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec} {t A : ABT}
    (h : HasType E U Ξ σ m γ t A) : isSubstSafeABT t = true :=
  (hasType_invariants h).2.2.2

/-- Suspending an active process is safe. Exposing it again is a
computation, even when the process is syntactically a value. -/
theorem force_not_an_index {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec} {t A : ABT}
    (ht : HasType E U Ξ σ m γ t A) (p : ABT) :
    ¬ ParStepsABT E U t (mkShift .downM0K (mkShift .upM0K p)) := by
  intro steps
  exact Bool.false_ne_true (steps.preserves_isSubstSafe (hasType_isSubstSafe ht))

/-- Every fork from a typed index joins inside the substitution-safe fragment. -/
theorem HasType.stable_join {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec} {t A b c : ABT}
    (ht : HasType E U Ξ σ m γ t A) (hb : ParStepsABT E U t b) (hc : ParStepsABT E U t c) :
    ∃ d, ParStepsABT E U b d ∧ ParStepsABT E U c d ∧ isSubstSafeABT d = true := by
  obtain ⟨d, hbd, hcd⟩ := ParRedABT.confluent hb hc
  exact ⟨d, hbd, hcd, (hb.trans hbd).preserves_isSubstSafe (hasType_isSubstSafe ht)⟩

/-- **Ghost Mode Isolation in `HasType` (`ghost_var_cannot_flow_to_runtime_modes`):**
A mode-`G` ghost variable `.valVar A₀ .G q₀` in `Ξ` can NEVER be referenced in `HasType` at any
runtime mode `m ∈ {.L, .M0}` (`m ≠ .G`), and `Prop_G` (`mkUniv l true`) cannot be formed outside `.G`. -/
theorem ghost_var_cannot_flow_to_runtime_modes {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec} {i : Nat}
    {A₀ T : ABT} {q₀ : FIPGrade}
    (hm : m ≠ .G)
    (hLookup : Ξ[i]? = some (.valVar A₀ .G q₀)) :
    ¬ HasType E U Ξ σ m γ (.bvar i) T := by
  generalize ht : ABT.bvar i = tm
  intro hDeriv
  induction hDeriv using HasType.induct
  case var hNoCo hMode hLk hSame hFlow hq hg hWf ih =>
    cases ht
    rw [hLookup] at hLk
    cases hLk
    exact hm hSame.symm
  case subUsage _ _ ih => exact ih hm hLookup ht
  case subType _ _ _ ih _ => exact ih hm hLookup ht
  all_goals cases ht

/-- **Closure Lock in `HasType` (`closure_lock_rejects_uniq_and_linExact_under_omega_app`):**
Passing an argument `a` whose demand vector `γ₂` holds a sole-pointer `.uniq` cell or an exact-once
`.linExact` obligation into an `.omega`-graded dependent application `mkApp .omega f a` at `σ = .one`
violates `ValidFVec .one _ (scaleFVec (effUsage .one .omega) γ₂)`. -/
theorem closure_lock_rejects_uniq_and_linExact_under_omega_app :
    ¬ ValidFVec .one 1 (scaleFVec (effUsage .one .omega) [.uniq]) ∧
    ¬ ValidFVec .one 1 (scaleFVec (effUsage .one .omega) [.linExact]) := by
  refine ⟨?_, ?_⟩
  · intro h; cases h with | cons hd _ => cases hd
  · intro h; cases h with | cons hd _ => cases hd

/-- **Pédrot–Tabareau / Hăvărneanu Fire-Triangle Resolution on `ABT(KernelOp)`
(`fire_triangle_mu_vs_thunk_on_abt`):**
1. A classical `K` producer `P_K = mkMu mkWord64Ty (mkKCmdCut .pos (mkPrimLit 7) mkWord64Ty (.bvar 0))`
   (using multi-conclusion `.coVar mkWord64Ty` in `K`) is well-typed in `HasKProducer`,
2. Raw active `P_K` is statically **forbidden** from `HasType` and has `isSubstSafeABT P_K = false`
   (so raw `μ` processes can never substitute directly into dependent `M_0` type families `B(x)`!),
3. Once `Δ` is closed (`NoCoVars []`), `mkShift .upM0K P_K` is a well-typed mode-`M0` value of type
   `mkShift .upM0K mkWord64Ty` with `isSubstSafeABT = true`, and **validly indexes** the dependent
   `M_0` type family `B(x) := mkEq (mkShift .upM0K mkWord64Ty) x x` via `mkRefl`! -/
theorem fire_triangle_mu_vs_thunk_on_abt :
    let P_K := mkMu mkWord64Ty (mkKCmdCut .pos (mkPrimLit 7) mkWord64Ty (.bvar 0))
    let thunkP := mkShift .upM0K P_K
    let thunkTy := mkShift .upM0K mkWord64Ty
    let depFam := mkEq (ABT.rename (· + 1) thunkTy) (.bvar 0) (.bvar 0)
    HasKProducer emptyGlobalEnv emptyUnfoldSet [] .one [] P_K mkWord64Ty ∧
    isSubstSafeABT P_K = false ∧
    (∀ σ m γ T, ¬ HasType emptyGlobalEnv emptyUnfoldSet [] σ m γ P_K T) ∧
    isSubstSafeABT thunkP = true ∧
    HasType emptyGlobalEnv emptyUnfoldSet [] .one .M0 [] thunkP thunkTy ∧
    HasType emptyGlobalEnv emptyUnfoldSet [] .one .M0 []
      (mkRefl thunkTy thunkP) (substAt 0 thunkP depFam) := by
  dsimp only
  have hW64 : HasType emptyGlobalEnv emptyUnfoldSet [] .zero .M0 [] mkWord64Ty (mkUniv 0 false) :=
    .word64Ty trivial (by decide)
  have hPK : HasKProducer emptyGlobalEnv emptyUnfoldSet [] .one []
      (mkMu mkWord64Ty (mkKCmdCut .pos (mkPrimLit 7) mkWord64Ty (.bvar 0))) mkWord64Ty :=
    .mu hW64 (haltViaCoVar .one 7)
  have hPK0 : HasKProducer emptyGlobalEnv emptyUnfoldSet [] .zero []
      (mkMu mkWord64Ty (mkKCmdCut .pos (mkPrimLit 7) mkWord64Ty (.bvar 0))) mkWord64Ty :=
    .mu hW64 (haltViaCoVar .zero 7)
  have hNoRaw : ∀ σ m γ T,
      ¬ HasType emptyGlobalEnv emptyUnfoldSet [] σ m γ
          (mkMu mkWord64Ty (mkKCmdCut .pos (mkPrimLit 7) mkWord64Ty (.bvar 0))) T := by
    intro σ m γ T hTy
    have hSafe := hasType_isSubstSafe hTy
    cases hSafe
  have hThunk1 : HasType emptyGlobalEnv emptyUnfoldSet [] .one .M0 []
      (mkShift .upM0K (mkMu mkWord64Ty (mkKCmdCut .pos (mkPrimLit 7) mkWord64Ty (.bvar 0))))
      (mkShift .upM0K mkWord64Ty) :=
    .upM0K trivial hW64 hPK
  have hThunk0 : HasType emptyGlobalEnv emptyUnfoldSet [] .zero .M0 []
      (mkShift .upM0K (mkMu mkWord64Ty (mkKCmdCut .pos (mkPrimLit 7) mkWord64Ty (.bvar 0))))
      (mkShift .upM0K mkWord64Ty) :=
    .upM0K trivial hW64 hPK0
  have hThunkTy : HasType emptyGlobalEnv emptyUnfoldSet [] .zero .M0 []
      (mkShift .upM0K mkWord64Ty) (mkUniv 0 false) :=
    .upM0KTy hW64
  refine ⟨hPK, rfl, hNoRaw, rfl, hThunk1, ?_⟩
  exact .refl hThunkTy hThunk0

private theorem parSteps_primLit_inv {E : GlobalEnv} {U : UnfoldSet} {w : UInt64} {C : ABT}
    (h : ParStepsABT E U (mkPrimLit w) C) : C = mkPrimLit w := by
  generalize hSrc : mkPrimLit w = src at h
  induction h with
  | refl _ => rfl
  | step hr _ ih =>
    subst hSrc
    rw [parRed_primLit_inv hr] at ih
    exact ih rfl

private theorem parSteps_haltCmd_inv {E : GlobalEnv} {U : UnfoldSet} {P C : ABT}
    (h : ParStepsABT E U (mkKCmdHalt P) C) :
    ∃ P', C = mkKCmdHalt P' ∧ ParStepsABT E U P P' := by
  generalize hSrc : mkKCmdHalt P = src at h
  induction h generalizing P with
  | refl _ => exact ⟨P, hSrc.symm, .refl P⟩
  | step hr _ ih =>
    cases hr with
    | congNode _ hk =>
      cases hSrc
      obtain ⟨P₁, r1, rfl, hP₁, hr1⟩ := parRedKids_cons_inv hk
      cases parRedKids_nil_inv hr1
      obtain ⟨P', hC, hPs⟩ := ih rfl
      exact ⟨P', hC, .step hP₁ hPs⟩
    | betaApp q _ _ _ | betaCoApp q _ _ _ => cases q <;> cases hSrc
    | _ => cases hSrc

private theorem parSteps_muTilde_inv {E : GlobalEnv} {U : UnfoldSet} {A cmd C : ABT}
    (h : ParStepsABT E U (mkMuTilde A cmd) C) :
    ∃ A' cmd', C = mkMuTilde A' cmd' ∧ ParStepsABT E U cmd cmd' := by
  generalize hSrc : mkMuTilde A cmd = src at h
  induction h generalizing A cmd with
  | refl _ => exact ⟨A, cmd, hSrc.symm, .refl cmd⟩
  | step hr _ ih =>
    subst hSrc
    cases hr with
    | congNode _ hk =>
      obtain ⟨cmd₁, r1, rfl, hCmd₁, hr1⟩ := parRedKids_cons_inv hk
      obtain ⟨A₁, r2, rfl, _, hr2⟩ := parRedKids_cons_inv hr1
      cases parRedKids_nil_inv hr2
      obtain ⟨A', cmd', hC, hCs⟩ := ih rfl
      exact ⟨A', cmd', hC, .step hCmd₁ hCs⟩

/-- **True Dependent Negative Co-Telescope Witness (`coPi_facet_dependent_protocol_typed`):**
Constructs and checks a consumer-indexed negative co-telescope
`coServer : mkCoPi .omega mkWord64Ty negB` where `negB := mkEq (mkCoThunkTy mkWord64Ty) (.bvar 0) (.bvar 0)`
genuinely depends on `bvar 0 : mkCoThunkTy mkWord64Ty` (the thunked consumer observation coterm
$\hat{\alpha} : \uparrow^{M_0}_{K^-} \text{Word64}$), and proves that observing `coServer` against two
distinct thunked `μ̃` consumer coterms `th₁` vs `th₂` yields two well-typed responses at
**genuinely non-convertible residual types** (`¬ ConvABT _ _ (substAt 0 th₁ negB) (substAt 0 th₂ negB)`)! -/
theorem coPi_facet_dependent_protocol_typed :
    let negB := mkEq (mkCoThunkTy mkWord64Ty) (.bvar 0) (.bvar 0)
    let coServer := mkCoLam .omega mkWord64Ty (mkRefl (mkCoThunkTy mkWord64Ty) (.bvar 0))
    let cons₁ := mkMuTilde mkWord64Ty (mkKCmdHalt (mkPrimLit 10))
    let cons₂ := mkMuTilde mkWord64Ty (mkKCmdHalt (mkPrimLit 20))
    let th₁ := mkCoThunk cons₁
    let th₂ := mkCoThunk cons₂
    HasType emptyGlobalEnv emptyUnfoldSet [] .one .M0 [] coServer (mkCoPi .omega mkWord64Ty negB) ∧
    HasType emptyGlobalEnv emptyUnfoldSet [] .one .M0 []
      (mkCoApp .omega coServer th₁) (substAt 0 th₁ negB) ∧
    HasType emptyGlobalEnv emptyUnfoldSet [] .one .M0 []
      (mkCoApp .omega coServer th₂) (substAt 0 th₂ negB) ∧
    ¬ ConvABT emptyGlobalEnv emptyUnfoldSet (substAt 0 th₁ negB) (substAt 0 th₂ negB) := by
  dsimp only
  have hW64 : HasType emptyGlobalEnv emptyUnfoldSet [] .zero .M0 [] mkWord64Ty (mkUniv 0 false) :=
    .word64Ty trivial (by decide)
  have hCoTy0 : HasType emptyGlobalEnv emptyUnfoldSet [] .zero .M0 []
      (mkCoThunkTy mkWord64Ty) (mkUniv 0 false) :=
    .coThunkTy hW64
  let ctx1 : DepCtx := [.valVar (mkCoThunkTy mkWord64Ty) .M0 .omega]
  have hCoTy1 : HasType emptyGlobalEnv emptyUnfoldSet ctx1 .zero .M0 [.zero]
      (mkCoThunkTy mkWord64Ty) (mkUniv 0 false) :=
    .coThunkTy (.word64Ty (Ξ := ctx1) (m := .M0) trivial (by decide))
  have hVar0 : HasType emptyGlobalEnv emptyUnfoldSet ctx1 .zero .M0 [.zero]
      (.bvar 0) (mkCoThunkTy mkWord64Ty) :=
    .var (Ξ := ctx1) (σ := .zero) (i := 0) (m := .M0) (m₀ := .M0) (q₀ := .omega)
      (A₀ := mkCoThunkTy mkWord64Ty) (g := .zero) trivial (by decide) rfl rfl rfl (by decide) rfl hCoTy1
  have hNegBWf : HasType emptyGlobalEnv emptyUnfoldSet ctx1 .zero .M0 [.zero]
      (mkEq (mkCoThunkTy mkWord64Ty) (.bvar 0) (.bvar 0)) (mkUniv 0 false) :=
    .eqTy hCoTy1 hVar0 hVar0
  have hServer : HasType emptyGlobalEnv emptyUnfoldSet [] .one .M0 []
      (mkCoLam .omega mkWord64Ty (mkRefl (mkCoThunkTy mkWord64Ty) (.bvar 0)))
      (mkCoPi .omega mkWord64Ty (mkEq (mkCoThunkTy mkWord64Ty) (.bvar 0) (.bvar 0))) :=
    .coLam (q := .omega) (d := .zero) (by decide) rfl hW64 hNegBWf (.refl hCoTy1 hVar0)
  have hCons1 : HasKConsumer emptyGlobalEnv emptyUnfoldSet [] .one []
      (mkMuTilde mkWord64Ty (mkKCmdHalt (mkPrimLit 10))) mkWord64Ty :=
    .muTilde (q := .omega) (d := .zero) (by decide) rfl hW64
      (.haltCmd (.valToK (Or.inr rfl)
        (.primLit (Ξ := [.valVar mkWord64Ty .M0 .omega]) (m := .M0) trivial (by decide) 10)))
  have hCons2 : HasKConsumer emptyGlobalEnv emptyUnfoldSet [] .one []
      (mkMuTilde mkWord64Ty (mkKCmdHalt (mkPrimLit 20))) mkWord64Ty :=
    .muTilde (q := .omega) (d := .zero) (by decide) rfl hW64
      (.haltCmd (.valToK (Or.inr rfl)
        (.primLit (Ξ := [.valVar mkWord64Ty .M0 .omega]) (m := .M0) trivial (by decide) 20)))
  have hTh1 : HasType emptyGlobalEnv emptyUnfoldSet [] .one .M0 []
      (mkCoThunk (mkMuTilde mkWord64Ty (mkKCmdHalt (mkPrimLit 10))))
      (mkCoThunkTy mkWord64Ty) :=
    .coThunk trivial hW64 hCons1
  have hTh2 : HasType emptyGlobalEnv emptyUnfoldSet [] .one .M0 []
      (mkCoThunk (mkMuTilde mkWord64Ty (mkKCmdHalt (mkPrimLit 20))))
      (mkCoThunkTy mkWord64Ty) :=
    .coThunk trivial hW64 hCons2
  refine ⟨hServer, .coApp (q := .omega) (γ₁ := []) (γ₂ := []) (by decide) hServer hTh1 .nil .nil,
          .coApp (q := .omega) (γ₁ := []) (γ₂ := []) (by decide) hServer hTh2 .nil .nil, ?_⟩
  intro hConv
  have hSubEq1 : substAt 0 (mkCoThunk (mkMuTilde mkWord64Ty (mkKCmdHalt (mkPrimLit 10))))
      (mkEq (mkCoThunkTy mkWord64Ty) (.bvar 0) (.bvar 0)) =
      mkEq (mkCoThunkTy mkWord64Ty)
        (mkCoThunk (mkMuTilde mkWord64Ty (mkKCmdHalt (mkPrimLit 10))))
        (mkCoThunk (mkMuTilde mkWord64Ty (mkKCmdHalt (mkPrimLit 10)))) := rfl
  have hSubEq2 : substAt 0 (mkCoThunk (mkMuTilde mkWord64Ty (mkKCmdHalt (mkPrimLit 20))))
      (mkEq (mkCoThunkTy mkWord64Ty) (.bvar 0) (.bvar 0)) =
      mkEq (mkCoThunkTy mkWord64Ty)
        (mkCoThunk (mkMuTilde mkWord64Ty (mkKCmdHalt (mkPrimLit 20))))
        (mkCoThunk (mkMuTilde mkWord64Ty (mkKCmdHalt (mkPrimLit 20)))) := rfl
  rw [hSubEq1, hSubEq2] at hConv
  have hThConv := (eq_conv_inj hConv).2.1
  have hMuConv := coThunkTy_conv_inj hThConv
  obtain ⟨C, h1, h2⟩ := hMuConv
  obtain ⟨_, cmd1, hC1, hCmdS1⟩ := parSteps_muTilde_inv h1
  obtain ⟨_, cmd2, hC2, hCmdS2⟩ := parSteps_muTilde_inv h2
  rw [hC1] at hC2
  injection hC2 with _ hK
  injection hK with _ _ hCmdEq _
  subst hCmdEq
  obtain ⟨P1, hH1, hPS1⟩ := parSteps_haltCmd_inv hCmdS1
  obtain ⟨P2, hH2, hPS2⟩ := parSteps_haltCmd_inv hCmdS2
  rw [hH1] at hH2
  injection hH2 with _ hKP
  injection hKP with _ _ hPEq _
  subst hPEq
  have e1 := parSteps_primLit_inv hPS1
  have e2 := parSteps_primLit_inv hPS2
  rw [e1] at e2
  cases e2

end Aurora.Core.DependentTyping

end
