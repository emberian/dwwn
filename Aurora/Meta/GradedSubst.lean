module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Meta.HeadSubst
public import Aurora.Meta.PhiSubst
public import Aurora.Meta.DeltaSubst

/-!
# Composition of persistent and graded linear substitutions
-/

public section
namespace Aurora.Meta.PolarizedMetatheory
open Aurora.Core Aurora.Core.Syntax
set_option backward.match.sparseCases false

variable {S : AlgSig} {Φ Ψ : List (Ty S × SecrecyLabel)}
  {A D T : List (BindEntry S)} {a b : Ty S} {s t : SecrecyLabel}
  {g : FIPGrade} {p q : Nat} {u : UsageGrade}

/-- Reindexing persistent variables commutes observationally with
eliminating a linear binding. Both paths use the same physical split,
including erasure, and agree on the entire machine result and trace. -/
theorem substPhiDelta_commute (φ : PhiEnv Ψ) (env : PhiSubstEnv S Ψ Φ)
    (δ : DeltaEnv T) (st : MachineState)
    (arg : Expr S Φ A a s) (body : Term S Φ (⟨a,g,s⟩ :: D) p q b t)
    (hu : UsageGrade.UsageLe u (binderDemand g)) (sp : SplitCtx (scaleDeltaCtx u A) D T) :
    evalSem φ δ st (substPhiTerm (lookupPhiSubst env) (substDeltaHeadTerm arg body hu sp)) =
      evalSem φ δ st (substDeltaHeadTerm (substPhiExpr (lookupPhiSubst env) arg)
        (substPhiTerm (lookupPhiSubst env) body) hu sp) := by
  rw [substPhiTerm_evalSem, substDeltaHeadTerm_evalSem, substDeltaHeadTerm_evalSem,
    substPhiTerm_evalSem, substPhiExpr_sound]

/-- The dynamic worst-case fold counts effects, not expression nodes.
A substitution may change static degrees, while leaving this fold fixed. -/
theorem substDeltaHeadTerm_wcet (arg : Expr S Φ A a s) (body : Term S Φ (⟨a,g,s⟩ :: D) p q b t)
    (hu : UsageGrade.UsageLe u (binderDemand g)) (sp : SplitCtx (scaleDeltaCtx u A) D T) :
    costDynamicWcet (substDeltaHeadTerm arg body hu sp) = costDynamicWcet body :=
  DeltaRoute.action.dynamic (.plug arg (shrinkSplit hu A sp)) body

/-- A shared read crosses a fresh exact binder. The argument borrows a
single word, and the caller must provide the shared supply for both reads.
The PC remains in scope on the left of the pair. -/
theorem scaled_read_twice :
    let A : List (BindEntry stdAlgSig) := [⟨.word 64,.lin,.pub⟩]
    let D : List (BindEntry stdAlgSig) := [⟨.word 64,.zero,.pub⟩]
    let T : List (BindEntry stdAlgSig) := [⟨.word 64,.omega,.pub⟩]
    let arg : Expr stdAlgSig [] A (.word 64) .pub := .deltaVar (.here rfl rfl .nil)
    let body : Term stdAlgSig [] (⟨.word 64,.omega,.pub⟩ :: D) 0 0
        (.prod .addr (.prod (.word 64) (.word 64))) .pub :=
      .readPc .linExact ⟨by decide, by decide⟩ (.ret (Nat.le_refl 0) (.pair
        (.cons (g₁ := .linExact) (g₂ := .zero) (by decide) rfl
          (.cons (g₁ := .zero) (g₂ := .omega) (by decide) rfl
            (.cons (g₁ := .zero) (g₂ := .zero) (by decide) rfl .nil)))
        (.deltaVar (.here (by decide) rfl (.cons rfl (.cons rfl .nil))))
        (.pair (.cons (g₁ := .zero) (g₂ := .zero) (by decide) rfl
          (.cons (g₁ := .lin) (g₂ := .lin) (by decide) rfl
            (.cons (g₁ := .zero) (g₂ := .zero) (by decide) rfl .nil)))
          (.deltaVar (.there rfl (.here rfl rfl (.cons rfl .nil))))
          (.deltaVar (.there rfl (.here rfl rfl (.cons rfl .nil)))))))
    let scaled : SplitCtx (scaleDeltaCtx .omega A) D T := .cons (by decide) rfl .nil
    ∀ (x : BitVec 64) (st : MachineState),
      evalSem .nil (.cons (e := ⟨.word 64,.omega,.pub⟩) x .nil) st
        (substDeltaHeadTerm arg body (UsageGrade.usageLe_refl .omega) scaled) =
          (.ok (st.pc,x,x) st, StepObs.empty) := by
  intro A D T arg body scaled x st
  let sp : SplitCtx A D T := .cons (by decide) rfl .nil
  let δ : DeltaEnv T := .cons x .nil
  exact (letNeed_beta_term .nil δ st ⟨by decide, rfl⟩ arg body sp scaled).symm.trans rfl

end Aurora.Meta.PolarizedMetatheory
end
