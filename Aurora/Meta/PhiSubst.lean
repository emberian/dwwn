module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Meta.Traversal
public import Aurora.Meta.GradedFrame

/-!
# Simultaneous persistent substitution

A persistent argument is a pure expression with empty linear resources.
Persistent binders weaken the old images and map the fresh variable to itself.
Linear binders preserve the substitution, including in write batches and loops.
-/

public section

namespace Aurora.Meta.PolarizedMetatheory
open Aurora.Core Aurora.Core.Syntax
set_option backward.match.sparseCases false

variable {S : AlgSig} {Φ Ψ : List (Ty S × SecrecyLabel)}
  {D : List (BindEntry S)} {a b : Ty S} {s t : SecrecyLabel} {p q : Nat}

abbrev PhiFamily (S : AlgSig) :=
  List (Ty S × SecrecyLabel) → List (Ty S × SecrecyLabel) → Type

inductive PhiStep (Op : PhiFamily S) :
    List (Ty S × SecrecyLabel) → List (BindEntry S) →
    List (Ty S × SecrecyLabel) → List (BindEntry S) → Type where
  | mk {Φ Ψ : List (Ty S × SecrecyLabel)} {D : List (BindEntry S)} (σ : Op Φ Ψ) : PhiStep Op Φ D Ψ D

variable {Op : PhiFamily S}

structure PhiKit (Op : PhiFamily S) where
  apply : ∀ {Φ Ψ D a s}, Op Φ Ψ → PhiVar Φ a s → UnusedCtx D → Expr S Ψ D a s
  lift : ∀ {Φ Ψ a s}, Op Φ Ψ → Op ((a,s) :: Φ) ((a,s) :: Ψ)

@[expose] def PhiKit.action (k : PhiKit Op) : CtxAction (PhiStep Op) where
  unused := fun r => match r with | .mk _ => id
  phi := fun r => match r with | .mk σ => k.apply σ
  delta := fun r => match r with | .mk _ => Expr.deltaVar
  split := fun r => match r with | .mk σ => fun sp => ⟨_, _, sp, .mk σ, .mk σ⟩
  bindPhi := fun r => match r with | .mk σ => .mk (k.lift σ)
  bindDelta := fun r => match r with | .mk σ => .mk σ
  reset := fun r => match r with | .mk σ => .mk σ

abbrev PhiRel (Op : PhiFamily S) :=
  ∀ {Φ Ψ}, Op Φ Ψ → PhiEnv Φ → PhiEnv Ψ → Prop

@[expose] def phiRelated (P : PhiRel Op) : EnvRel (PhiStep Op)
  | _, _, _, _, .mk σ, φ, δ, ψ, ε => P σ φ ψ ∧ δ = ε

theorem PhiKit.sound (k : PhiKit Op) (P : PhiRel Op)
    (apply : ∀ {Φ Ψ} {σ : Op Φ Ψ} {φ ψ}, P σ φ ψ →
      ∀ {a s D} (v : PhiVar Φ a s) (u : UnusedCtx D) (δ : DeltaEnv D),
        evalExpr ψ δ (k.apply σ v u) = lookupPhi φ v)
    (lift : ∀ {Φ Ψ} {σ : Op Φ Ψ} {φ ψ}, P σ φ ψ →
      ∀ {a : Ty S} {s : SecrecyLabel} (x : a.denote),
        P (k.lift (a := a) (s := s) σ) (.cons x φ) (.cons x ψ)) :
    ActionSound k.action (phiRelated P) := by
  constructor <;> intro Φ D Ψ T r <;> cases r <;> intro φ δ ψ ε h <;>
    change _ ∧ δ = ε at h <;> obtain ⟨h, rfl⟩ := h
  · exact fun v u => apply h v u δ
  · exact fun _ => rfl
  · exact fun _ => ⟨⟨h, rfl⟩, ⟨h, rfl⟩⟩
  · exact fun x => ⟨lift h x, rfl⟩
  · exact fun _ => ⟨h, rfl⟩
  · exact ⟨h, rfl⟩

abbrev PhiRen (Φ Ψ : List (Ty S × SecrecyLabel)) :=
  ∀ ty sec, PhiVar Φ ty sec → PhiVar Ψ ty sec

@[expose] def liftPhiRen (σ : PhiRen Φ Ψ) : PhiRen ((a,s) :: Φ) ((a,s) :: Ψ)
  | _, _, .here h => .here h
  | ty, sec, .there v => .there (σ ty sec v)

@[expose] def renameKit : PhiKit (S := S) PhiRen where
  apply σ v u := .phiVar (σ _ _ v) u
  lift σ := liftPhiRen σ

@[expose] def renRelated : PhiRel (S := S) PhiRen :=
  fun σ φ ψ => ∀ {a s} (v : PhiVar _ a s), lookupPhi ψ (σ _ _ v) = lookupPhi φ v

theorem renameSound : ActionSound (renameKit (S := S)).action (phiRelated renRelated) := by
  apply PhiKit.sound
  · intro Φ Ψ σ φ ψ h a s D v _ _
    exact h v
  · intro Φ Ψ σ φ ψ h a s x b t v
    cases v with
    | here => rfl
    | there w => exact h w

@[expose] def shiftRen : PhiRen Φ ((a,s) :: Φ) := fun _ _ v => .there v

@[expose] def weakenPhiExpr {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {ty0 ty : Ty Sig} {sec0 sec : SecrecyLabel}
    (e : Expr Sig Φ Δ ty sec) : Expr Sig ((ty0, sec0) :: Φ) Δ ty sec :=
  renameKit.action.expr (.mk shiftRen) e

@[expose] def weakenPhiTerm {ty0 : Ty S} {sec0 : SecrecyLabel} (e : Term S Φ D p q a s) :
    Term S ((ty0, sec0) :: Φ) D p q a s :=
  renameKit.action.term (.mk shiftRen) e

theorem weakenPhiExpr_eval_eq {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {ty0 ty : Ty Sig} {sec0 sec : SecrecyLabel}
    (v0 : ty0.denote) (φ : PhiEnv Φ) (δ : DeltaEnv Δ) :
    (e : Expr Sig Φ Δ ty sec) →
    evalExpr (PhiEnv.cons (sec := sec0) v0 φ) δ (weakenPhiExpr e) = evalExpr φ δ e :=
  fun e => renameSound.evalExpr (r := PhiStep.mk (Op := PhiRen) (shiftRen (a := ty0) (s := sec0))) (φ := φ) (δ := δ)
    (ψ := .cons (sec := sec0) v0 φ) (ε := δ) (by exact ⟨fun _ => rfl, rfl⟩) e

theorem weakenPhiTerm_evalSem {ty0 : Ty S} {sec0 : SecrecyLabel}
    (v0 : ty0.denote) (φ : PhiEnv Φ) (δ : DeltaEnv D) (st : MachineState)
    (e : Term S Φ D p q a s) :
    evalSem (PhiEnv.cons (sec := sec0) v0 φ) δ st (weakenPhiTerm e) = evalSem φ δ st e :=
  renameSound.evalSem (r := PhiStep.mk (Op := PhiRen) (shiftRen (a := ty0) (s := sec0))) (φ := φ) (δ := δ)
    (ψ := .cons (sec := sec0) v0 φ) (ε := δ) (by exact ⟨fun _ => rfl, rfl⟩) st e

@[expose] def renDegrees : DegreeRel (S := S) (PhiStep PhiRen)
  | _, _, _, _, .mk σ, φ, δ, ψ, ε =>
    (∀ {a s} (v : PhiVar _ a s), phiVarDeg ψ (σ _ _ v) = phiVarDeg φ v) ∧ δ = ε

theorem renameDegreeSound : DegreeSound (renameKit (S := S)).action renDegrees := by
  constructor <;> intro Φ D Ψ T r <;> cases r <;> intro φ δ ψ ε h <;>
    simp only [renDegrees] at h <;> obtain ⟨h, rfl⟩ := h
  · exact fun v _ => h v
  · exact fun _ => rfl
  · exact fun _ => ⟨⟨h, rfl⟩, ⟨h, rfl⟩⟩
  · intro a s d
    refine ⟨?_, rfl⟩
    intro b t v
    cases v with
    | here => rfl
    | there w => exact h w
  · exact fun _ => ⟨h, rfl⟩
  · exact ⟨h, rfl⟩

theorem weakenPhiExpr_degree {ty0 : Ty S} {sec0 : SecrecyLabel}
    (d : Nat) (φ δ : List Nat) (e : Expr S Φ D a s) :
    exprDegreeEnv (d :: φ) δ (weakenPhiExpr (ty0 := ty0) (sec0 := sec0) e) =
      exprDegreeEnv φ δ e :=
  renameDegreeSound.degree (r := PhiStep.mk (Op := PhiRen) (D := D) (shiftRen (Φ := Φ) (a := ty0) (s := sec0)))
    (φ := φ) (δ := δ) (ψ := d :: φ) (ε := δ) (by exact ⟨fun _ => rfl, rfl⟩) e

abbrev PhiSub (Φ Ψ : List (Ty S × SecrecyLabel)) :=
  ∀ ty sec, PhiVar Φ ty sec → Expr S Ψ [] ty sec

@[expose] def liftPhiSub (σ : PhiSub Φ Ψ) : PhiSub ((a,s) :: Φ) ((a,s) :: Ψ)
  | _, _, .here h => .phiVar (.here h) .nil
  | ty, sec, .there v => weakenPhiExpr (σ ty sec v)

@[expose] def substKit : PhiKit (S := S) PhiSub where
  apply σ v u := frameUnusedDeltaExpr u (σ _ _ v)
  lift σ := liftPhiSub σ

@[expose] def substPhiAction : CtxAction (S := S) (PhiStep PhiSub) := substKit.action

@[expose] def substPhiExpr {Sig : AlgSig} {Φ₁ Φ₂ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {ty : Ty Sig} {sec : SecrecyLabel}
    (σ : ∀ ty sec, PhiVar Φ₁ ty sec → Expr Sig Φ₂ [] ty sec)
    (e : Expr Sig Φ₁ Δ ty sec) : Expr Sig Φ₂ Δ ty sec :=
  substPhiAction.expr (.mk σ) e

@[expose] def substPhiTerm (σ : PhiSub Φ Ψ) (e : Term S Φ D p q a s) : Term S Ψ D p q a s :=
  substPhiAction.term (.mk σ) e

/-- Evaluate a simultaneous `Φ`-substitution `σ` in ambient environment `φ₂` to build `PhiEnv Φ₁`. -/
@[expose] def evalSubstEnv {Sig : AlgSig} {Φ₂ : List (Ty Sig × SecrecyLabel)}
    (φ₂ : PhiEnv Φ₂) :
    {Φ₁ : List (Ty Sig × SecrecyLabel)} →
    (∀ ty sec, PhiVar Φ₁ ty sec → Expr Sig Φ₂ [] ty sec) → PhiEnv Φ₁
  | [], _ => .nil
  | (ty, sec) :: _, σ =>
    .cons (evalExpr φ₂ .nil (σ ty sec (.here (SecrecyLabel.le_refl sec))))
      (evalSubstEnv φ₂ (fun t s v => σ t s (.there v)))
termination_by structural Φ₁ _ => Φ₁

/-- First-order `Φ`-substitution environment (`PhiSubstEnv`), guaranteeing automatic secrecy
coherence across `.here hSec` lookups. -/
inductive PhiSubstEnv (Sig : AlgSig) (Φ₂ : List (Ty Sig × SecrecyLabel)) :
    List (Ty Sig × SecrecyLabel) → Type where
  | nil : PhiSubstEnv Sig Φ₂ []
  | cons {ty : Ty Sig} {sec : SecrecyLabel} {Φ₁ : List (Ty Sig × SecrecyLabel)}
      (e : Expr Sig Φ₂ [] ty sec) (rest : PhiSubstEnv Sig Φ₂ Φ₁) :
      PhiSubstEnv Sig Φ₂ ((ty, sec) :: Φ₁)

@[expose] def lookupPhiSubst {Sig : AlgSig} {Φ₂ : List (Ty Sig × SecrecyLabel)} :
    {Φ₁ : List (Ty Sig × SecrecyLabel)} → PhiSubstEnv Sig Φ₂ Φ₁ →
    ∀ ty sec, PhiVar Φ₁ ty sec → Expr Sig Φ₂ [] ty sec
  | _, .cons e _, _, _, .here hSec => .weakenSec hSec e
  | _, .cons _ rest, _, _, .there v => lookupPhiSubst rest _ _ v
termination_by structural _ env _ _ _ => env

theorem lookupPhi_evalSubstEnv_of_env {Sig : AlgSig} {Φ₂ : List (Ty Sig × SecrecyLabel)}
    (φ₂ : PhiEnv Φ₂) :
    {Φ₁ : List (Ty Sig × SecrecyLabel)} → (env : PhiSubstEnv Sig Φ₂ Φ₁) →
    ∀ {ty : Ty Sig} {sec : SecrecyLabel} (v : PhiVar Φ₁ ty sec),
      evalExpr φ₂ .nil (lookupPhiSubst env ty sec v) =
        lookupPhi (evalSubstEnv φ₂ (lookupPhiSubst env)) v
  | _, .cons _ _, _, _, .here _ => rfl
  | _, .cons _ rest, _, _, .there v => lookupPhi_evalSubstEnv_of_env φ₂ rest v
termination_by structural _ env _ _ _ => env


@[expose] def substRelated : PhiRel (S := S) PhiSub :=
  fun σ φ ψ => ∀ {a s} (v : PhiVar _ a s), evalExpr ψ .nil (σ _ _ v) = lookupPhi φ v

theorem substPhiSound : ActionSound (substPhiAction (S := S)) (phiRelated substRelated) := by
  apply PhiKit.sound
  · intro Φ Ψ σ φ ψ h a s D v u δ
    exact (frameUnusedDeltaExpr_eval_eq u ψ .nil δ (σ _ _ v)).trans (h v)
  · intro Φ Ψ σ φ ψ h a s x b t v
    cases v with
    | here => rfl
    | there w => exact (weakenPhiExpr_eval_eq (sec0 := s) x ψ .nil (σ _ _ w)).trans (h w)

/-- Simultaneous substitution is sound whenever the images respect
secrecy weakening. A first-order environment discharges this pointwise law. -/
theorem substPhiTerm_evalSem_of_related (σ : PhiSub Φ Ψ) {φ : PhiEnv Φ} {ψ : PhiEnv Ψ}
    (h : substRelated σ φ ψ) (δ : DeltaEnv D) (st : MachineState) (e : Term S Φ D p q a s) :
    evalSem ψ δ st (substPhiTerm σ e) = evalSem φ δ st e :=
  substPhiSound.evalSem (r := PhiStep.mk (Op := PhiSub) σ) (φ := φ) (δ := δ) (ψ := ψ) (ε := δ)
    (by exact ⟨h, rfl⟩) st e

theorem substPhiExpr_sound {Sig : AlgSig} {Φ₁ Φ₂ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {ty : Ty Sig} {sec : SecrecyLabel}
    (φ : PhiEnv Φ₂) (env : PhiSubstEnv Sig Φ₂ Φ₁) (δ : DeltaEnv Δ)
    (e : Expr Sig Φ₁ Δ ty sec) :
    evalExpr φ δ (substPhiExpr (lookupPhiSubst env) e) =
      evalExpr (evalSubstEnv φ (lookupPhiSubst env)) δ e :=
  substPhiSound.evalExpr (r := PhiStep.mk (Op := PhiSub) (lookupPhiSubst env))
    (φ := evalSubstEnv φ (lookupPhiSubst env)) (δ := δ) (ψ := φ) (ε := δ)
    (by exact ⟨lookupPhi_evalSubstEnv_of_env φ env, rfl⟩) e

theorem substPhiTerm_evalSem (φ : PhiEnv Ψ) (env : PhiSubstEnv S Ψ Φ)
    (δ : DeltaEnv D) (st : MachineState) (e : Term S Φ D p q a s) :
    evalSem φ δ st (substPhiTerm (lookupPhiSubst env) e) =
      evalSem (evalSubstEnv φ (lookupPhiSubst env)) δ st e :=
  substPhiTerm_evalSem_of_related (lookupPhiSubst env)
    (lookupPhi_evalSubstEnv_of_env φ env) δ st e

/-- Closed instances test both actions and an actual persistent substitution.
The public Boolean may also be read at a higher secrecy label. -/
theorem phi_action_witness :
    ActionSound (substPhiAction (S := stdAlgSig)) (phiRelated substRelated) ∧
    DegreeSound (renameKit (S := stdAlgSig)).action renDegrees ∧
    let env : PhiSubstEnv stdAlgSig [] [(.bool, .pub)] := .cons (.litBool true .nil) .nil
    substRelated (lookupPhiSubst env) (.cons true .nil) .nil :=
  ⟨substPhiSound, renameDegreeSound, by
    intro env
    exact lookupPhi_evalSubstEnv_of_env .nil env⟩

end Aurora.Meta.PolarizedMetatheory
