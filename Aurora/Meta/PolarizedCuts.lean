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

/-- Any sound variable action preserves every reachable terminal observation,
even though the two compiled commands differ and do different amounts of work.
The rewritten term must itself be in the fragment: an action can plug in an
arbitrary expression. -/
theorem runTermD_action {C : EnvRel R} (ok : ActionSound A C) (n : Nat)
    {r : R Φ D Ψ T} {φ δ ψ ε} (hr : C r φ δ ψ ε) (st : MachineState)
    (t : Term S Φ D p q a s) (h : SupportedT n t = true) (h' : SupportedT n (A.term r t) = true)
    (f : a.denote → Nat) (m : Nat) :
    StepsD (runTermD n (A.term r t) ψ ε st f) (.done m) ↔ StepsD (runTermD n t φ δ st f) (.done m) := by
  rw [runTermD_iff n _ h', runTermD_iff n _ h, ok.evalSem hr]

/-- The resource side condition for eliminating a need cut remains visible
to the compiler. Both the original and inlined commands have the same answer. -/
theorem runTermD_letNeed {X : List (BindEntry S)} {b : Ty S} {l : SecrecyLabel}
    {g : FIPGrade} (n : Nat) (φ : PhiEnv Φ) (δ : DeltaEnv T) (st : MachineState)
    (hg : (g ≠ .zero ∧ g ≠ .bot) ∧ tyAllowsGrade a g = true)
    (arg : Expr S Φ X a s) (body : Term S Φ (⟨a,g,s⟩ :: D) p q b l) (sp : SplitCtx X D T)
    (scaled : SplitCtx (scaleDeltaCtx (binderDemand g) X) D T)
    (h : SupportedT n (.letNeed g hg sp arg body) = true)
    (hi : SupportedT n (substDeltaHeadTerm arg body (UsageGrade.usageLe_refl _) scaled) = true)
    (f : b.denote → Nat) (m : Nat) :
    StepsD (runTermD n (.letNeed g hg sp arg body) φ δ st f) (.done m) ↔
      StepsD (runTermD n (substDeltaHeadTerm arg body (UsageGrade.usageLe_refl _) scaled) φ δ st f)
        (.done m) := by
  rw [runTermD_iff n _ h, runTermD_iff n _ hi, letNeed_beta_term φ δ st hg arg body sp scaled]

end

end Aurora.Meta.PolarizedMetatheory
end
