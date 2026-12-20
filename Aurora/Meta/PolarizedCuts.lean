module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Meta.PolarizedReduction
public import Aurora.Meta.PolarizedCompile
public import Aurora.Meta.GradedSubst

/-!
# System D cut elimination and compilation under substitution
-/

public section
namespace Aurora.Meta.PolarizedMetatheory
open Aurora.Core Aurora.Core.Syntax
set_option backward.match.sparseCases false


/-! ## Compiling reindexed programs -/

section
variable {S : AlgSig} {Φ Ψ : List (Ty S × SecrecyLabel)}
  {D T : List (BindEntry S)} {a : Ty S} {s : SecrecyLabel} {p q : Nat}
  {R : CtxRel S} {A : CtxAction R}

/-- The target fragment is closed under every split-preserving action.
This is a syntactic fact, independent of the interpretation of variables. -/
theorem CompilableD.action (hA : CtxAction R) (r : R Φ D Ψ T)
    {t : Term S Φ D p q a s} (h : CompilableD t) : CompilableD (hA.term r t) := by
  induction t generalizing Ψ T with
  | letNeed _ _ sp _ _ ih | shiftCommit _ _ _ _ sp _ _ ih =>
    exact ih (hA.bindDelta (hA.split r sp).snd) h
  | letPair _ _ _ _ sp _ _ ih =>
    exact ih (hA.bindDelta (hA.bindDelta (hA.split r sp).snd)) h
  | letPhi sp _ _ ih jk =>
    exact ⟨ih (hA.split r sp).fst h.1, jk (hA.bindPhi (hA.split r sp).snd) h.2⟩
  | gammaMux sp _ _ _ ih jk =>
    exact ⟨ih (hA.split r sp).snd h.1, jk (hA.split r sp).snd h.2⟩
  | caseSum _ _ _ _ sp _ _ _ ih jk =>
    exact ⟨ih (hA.bindDelta (hA.split r sp).snd) h.1, jk (hA.bindDelta (hA.split r sp).snd) h.2⟩
  | _ => exact h

/-- Any sound variable action preserves every reachable terminal observation,
even though the two System D commands can perform different amounts of work. -/
theorem compileTermToCmdD_action {C : EnvRel R} (ok : ActionSound A C)
    {r : R Φ D Ψ T} {φ δ ψ ε} (hr : C r φ δ ψ ε) (st : MachineState)
    (t : Term S Φ D p q a s) (h : CompilableD t)
    (observe : StepOutcome a.denote × StepObs → Nat) (n : Nat) :
    StepsD (compileTermToCmdD ψ ε st (A.term r t) (h.action A r) observe) (.done n) ↔
      StepsD (compileTermToCmdD φ δ st t h observe) (.done n) := by
  rw [compileTermToCmdD_iff, compileTermToCmdD_iff, ok.evalSem hr]

/-- The resource side condition for eliminating a need cut remains visible
to the compiler. Both the original and inlined commands have the same answer. -/
theorem compileTermToCmdD_letNeed {X : List (BindEntry S)} {b : Ty S} {l : SecrecyLabel}
    {g : FIPGrade} (φ : PhiEnv Φ) (δ : DeltaEnv T) (st : MachineState)
    (hg : (g ≠ .zero ∧ g ≠ .bot) ∧ tyAllowsGrade a g = true)
    (arg : Expr S Φ X a s) (body : Term S Φ (⟨a,g,s⟩ :: D) p q b l)
    (h : CompilableD body) (sp : SplitCtx X D T)
    (scaled : SplitCtx (scaleDeltaCtx (binderDemand g) X) D T)
    (observe : StepOutcome b.denote × StepObs → Nat) (n : Nat) :
    let inlineBody := substDeltaHeadTerm arg body (UsageGrade.usageLe_refl _) scaled
    let hi : CompilableD inlineBody :=
      h.action DeltaRoute.action (.plug arg (shrinkSplit (UsageGrade.usageLe_refl _) X scaled))
    StepsD (compileTermToCmdD φ δ st (.letNeed g hg sp arg body) h observe) (.done n) ↔
      StepsD (compileTermToCmdD φ δ st inlineBody hi observe) (.done n) := by
  intro inlineBody hi
  refine (compileTermToCmdD_iff φ δ st (.letNeed g hg sp arg body) h observe n).trans ?_
  rw [letNeed_beta_term φ δ st hg arg body sp scaled]
  exact (compileTermToCmdD_iff φ δ st inlineBody hi observe n).symm

end

end Aurora.Meta.PolarizedMetatheory
end
