module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Syntax

/-!
# Weakening open code by an erased linear frame

An ambient bunch can grow by the zero demand on an arbitrary list of slots.
The original split stays intact and both premises receive only zeroes from
the new frame. In particular a framed subterm cannot read a sibling's
unique resource or discharge a sibling's exact obligation.
-/

public section

set_option backward.match.sparseCases false

namespace Aurora.Meta.ContextualDeLaM

open Aurora.Core Aurora.Core.Syntax

variable {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
  {Δ L R : List (BindEntry Sig)} {p q : Nat} {a : Ty Sig} {s : SecrecyLabel}

@[expose] def frameZeroSplit : (Γ : List (BindEntry Sig)) →
    SplitCtx (zeroizeCtx Γ) (zeroizeCtx Γ) (zeroizeCtx Γ)
  | [] => .nil
  | ⟨_, _, _⟩ :: xs => .cons (by decide) rfl (frameZeroSplit xs)
termination_by structural Γ => Γ

@[expose] def frameSplit (Γ : List (BindEntry Sig)) {L R Δ : List (BindEntry Sig)} :
    SplitCtx L R Δ →
    SplitCtx (L ++ zeroizeCtx Γ) (R ++ zeroizeCtx Γ) (Δ ++ zeroizeCtx Γ)
  | .nil => frameZeroSplit Γ
  | .cons nb sub sp => .cons nb sub (frameSplit Γ sp)
termination_by structural sp => sp

@[expose] def frameUnused (Γ : List (BindEntry Sig)) {Δ : List (BindEntry Sig)} :
    UnusedCtx Δ → UnusedCtx (Δ ++ zeroizeCtx Γ)
  | .nil => unusedOfZeroized Γ
  | .cons h u => .cons h (frameUnused Γ u)
termination_by structural u => u

@[expose] def frameVar (Γ : List (BindEntry Sig)) {Δ : List (BindEntry Sig)} :
    DeltaVar Δ a s → DeltaVar (Δ ++ zeroizeCtx Γ) a s
  | .here h l u => .here h l (frameUnused Γ u)
  | .there h v => .there h (frameVar Γ v)
termination_by structural v => v

/-- Project a valuation in the extended world to the old linear environment. -/
@[expose] def frameEnv (Γ : List (BindEntry Sig)) :
    {Δ : List (BindEntry Sig)} → DeltaEnv (Δ ++ zeroizeCtx Γ) → DeltaEnv Δ
  | [], _ => .nil
  | _ :: _, .cons x δ => .cons x (frameEnv Γ δ)
termination_by structural Δ _ => Δ

theorem frameEnv_cons (Γ : List (BindEntry Sig)) {e : BindEntry Sig}
    (x : EntryDenote e) (δ : DeltaEnv (Δ ++ zeroizeCtx Γ)) :
    frameEnv (Δ := e :: Δ) Γ (.cons x δ) = .cons x (frameEnv Γ δ) := rfl

theorem frameEnv_cons₂ (Γ : List (BindEntry Sig)) {e f : BindEntry Sig}
    (x : EntryDenote e) (y : EntryDenote f) (δ : DeltaEnv (Δ ++ zeroizeCtx Γ)) :
    frameEnv (Δ := e :: f :: Δ) Γ (.cons x (.cons y δ)) =
      .cons x (.cons y (frameEnv Γ δ)) := rfl

/-- Projection commutes with both sides of a split, for any extended environment. -/
theorem frameEnv_split (Γ : List (BindEntry Sig)) (sp : SplitCtx L R Δ)
    (δ : DeltaEnv (Δ ++ zeroizeCtx Γ)) :
    frameEnv Γ (splitDeltaEnv (frameSplit Γ sp) δ).1 = (splitDeltaEnv sp (frameEnv Γ δ)).1 ∧
    frameEnv Γ (splitDeltaEnv (frameSplit Γ sp) δ).2 = (splitDeltaEnv sp (frameEnv Γ δ)).2 := by
  induction sp with
  | nil => exact ⟨rfl, rfl⟩
  | cons nb sub rest ih =>
    cases δ with
    | cons x δ =>
      simp only [frameSplit, splitDeltaEnv, frameEnv_cons, (ih δ).1, (ih δ).2, and_self]

theorem frameEnv_left (Γ : List (BindEntry Sig)) (sp : SplitCtx L R Δ)
    (δ : DeltaEnv (Δ ++ zeroizeCtx Γ)) :
    frameEnv Γ (splitDeltaEnv (frameSplit Γ sp) δ).1 = (splitDeltaEnv sp (frameEnv Γ δ)).1 :=
  (frameEnv_split Γ sp δ).1

theorem frameEnv_right (Γ : List (BindEntry Sig)) (sp : SplitCtx L R Δ)
    (δ : DeltaEnv (Δ ++ zeroizeCtx Γ)) :
    frameEnv Γ (splitDeltaEnv (frameSplit Γ sp) δ).2 = (splitDeltaEnv sp (frameEnv Γ δ)).2 :=
  (frameEnv_split Γ sp δ).2

theorem lookup_frameVar (Γ : List (BindEntry Sig)) (δ : DeltaEnv (Δ ++ zeroizeCtx Γ))
    (v : DeltaVar Δ a s) :
    lookupDelta δ (frameVar Γ v) = lookupDelta (frameEnv Γ δ) v := by
  induction v with
  | here => cases δ; rfl
  | there h v ih => cases δ; exact ih _

@[expose] def frameExpr (Γ : List (BindEntry Sig)) {Δ : List (BindEntry Sig)}
    {a : Ty Sig} {s : SecrecyLabel} :
    Expr Sig Φ Δ a s → Expr Sig Φ (Δ ++ zeroizeCtx Γ) a s
  | .litUnit u => .litUnit (frameUnused Γ u)
  | .litBool x u => .litBool x (frameUnused Γ u)
  | .litWord x u => .litWord x (frameUnused Γ u)
  | .litAddr x u => .litAddr x (frameUnused Γ u)
  | .litCap x u => .litCap x (frameUnused Γ u)
  | .litAlg i x u => .litAlg i x (frameUnused Γ u)
  | .phiVar v u => .phiVar v (frameUnused Γ u)
  | .deltaVar v => .deltaVar (frameVar Γ v)
  | .weakenSec h e => .weakenSec h (frameExpr Γ e)
  | .bvBin op sp x y => .bvBin op (frameSplit Γ sp) (frameExpr Γ x) (frameExpr Γ y)
  | .bvUlt sp x y => .bvUlt (frameSplit Γ sp) (frameExpr Γ x) (frameExpr Γ y)
  | .wordToAddr e => .wordToAddr (frameExpr Γ e)
  | .addrOffset k e => .addrOffset k (frameExpr Γ e)
  | .algNeg e => .algNeg (frameExpr Γ e)
  | .algScale k e => .algScale k (frameExpr Γ e)
  | .algBin op sp x y => .algBin op (frameSplit Γ sp) (frameExpr Γ x) (frameExpr Γ y)
  | .pair sp x y => .pair (frameSplit Γ sp) (frameExpr Γ x) (frameExpr Γ y)
  | .inl e => .inl (frameExpr Γ e)
  | .inr e => .inr (frameExpr Γ e)
  | .readCommitted e => .readCommitted (frameExpr Γ e)
  | .virtLift d e => .virtLift d (frameExpr Γ e)
  | .virtPullbackLin k e => .virtPullbackLin k (frameExpr Γ e)
  | .virtAdd sp x y => .virtAdd (frameSplit Γ sp) (frameExpr Γ x) (frameExpr Γ y)
  | .virtMul sp x y => .virtMul (frameSplit Γ sp) (frameExpr Γ x) (frameExpr Γ y)
  | .forceVirt e => .forceVirt (frameExpr Γ e)
termination_by structural e => e

theorem eval_frameExpr (Γ : List (BindEntry Sig)) (φ : PhiEnv Φ)
    (δ : DeltaEnv (Δ ++ zeroizeCtx Γ)) (e : Expr Sig Φ Δ a s) :
    evalExpr φ δ (frameExpr Γ e) = evalExpr φ (frameEnv Γ δ) e := by
  induction e <;>
    simp only [frameExpr, evalExpr, lookup_frameVar, frameEnv_left, frameEnv_right, *] <;> rfl

@[expose] def frameWrites (Γ : List (BindEntry Sig)) {Δ : List (BindEntry Sig)} :
    RegWriteBatch Sig Φ Δ → RegWriteBatch Sig Φ (Δ ++ zeroizeCtx Γ)
  | .nil u => .nil (frameUnused Γ u)
  | .cons i sp e rest => .cons i (frameSplit Γ sp) (frameExpr Γ e) (frameWrites Γ rest)
termination_by structural ws => ws

theorem frameWrites_ids (Γ : List (BindEntry Sig)) (ws : RegWriteBatch Sig Φ Δ) :
    regWriteIds (frameWrites Γ ws) = regWriteIds ws := by
  induction ws <;> simp only [frameWrites, regWriteIds, *]

theorem eval_frameWrites (Γ : List (BindEntry Sig)) (φ : PhiEnv Φ)
    (δ : DeltaEnv (Δ ++ zeroizeCtx Γ)) (ws : RegWriteBatch Sig Φ Δ) :
    evalRegWriteBatch φ δ (frameWrites Γ ws) = evalRegWriteBatch φ (frameEnv Γ δ) ws := by
  induction ws <;>
    simp only [frameWrites, evalRegWriteBatch, eval_frameExpr, frameEnv_left, frameEnv_right, *]

/-- Weaken every open child at its own split. A loop's step sees only the
accumulator, so only the initializer and continuation receive the frame. -/
@[expose] def frameTerm (Γ : List (BindEntry Sig)) {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {p q : Nat} {a : Ty Sig} {s : SecrecyLabel} :
    Term Sig Φ Δ p q a s → Term Sig Φ (Δ ++ zeroizeCtx Γ) p q a s
  | .ret h e => .ret h (frameExpr Γ e)
  | .letNeed g h sp x k => .letNeed g h (frameSplit Γ sp) (frameExpr Γ x) (frameTerm Γ k)
  | .letPhi sp x k => .letPhi (frameSplit Γ sp) (frameTerm Γ x) (frameTerm Γ k)
  | .letPair g j h i sp x k =>
    .letPair g j h i (frameSplit Γ sp) (frameExpr Γ x) (frameTerm Γ k)
  | .shiftCommit v t g h sp x k =>
    .shiftCommit v t g h (frameSplit Γ sp) (frameExpr Γ x) (frameTerm Γ k)
  | .squeezeChallenge i h c k => .squeezeChallenge i h c (frameTerm Γ k)
  | .readReg i g h k => .readReg i g h (frameTerm Γ k)
  | .readPc g h k => .readPc g h (frameTerm Γ k)
  | .memLoad i w g h sp x k =>
    .memLoad i w g h (frameSplit Γ sp) (frameExpr Γ x) (frameTerm Γ k)
  | .memStore i w sp₁ sp₂ x y k =>
    .memStore i w (frameSplit Γ sp₁) (frameSplit Γ sp₂)
      (frameExpr Γ x) (frameExpr Γ y) (frameTerm Γ k)
  | .specCapCheck i m sp x k =>
    .specCapCheck i m (frameSplit Γ sp) (frameExpr Γ x) (frameTerm Γ k)
  | .parCommit sp₁ sp₂ ws pc h k =>
    .parCommit (frameSplit Γ sp₁) (frameSplit Γ sp₂) (frameWrites Γ ws) (pc.map (frameExpr Γ))
      (fun eq => frameUnused Γ (h (by simpa only [Option.isNone_map] using eq))) (frameTerm Γ k)
  | .caseSum g j h i sp x l r =>
    .caseSum g j h i (frameSplit Γ sp) (frameExpr Γ x) (frameTerm Γ l) (frameTerm Γ r)
  | .gammaMux sp c t e =>
    .gammaMux (frameSplit Γ sp) (frameExpr Γ c) (frameTerm Γ t) (frameTerm Γ e)
  | .thetaLoop n sp x step k =>
    .thetaLoop n (frameSplit Γ sp) (frameExpr Γ x) step (frameTerm Γ k)
  | .bridgeCut i j g l h m sp x k =>
    .bridgeCut i j g l h m (frameSplit Γ sp) (frameExpr Γ x) (frameTerm Γ k)
  | .parkCut i j d b x y h e => .parkCut i j d b x y h (frameExpr Γ e)
  | .fillCut g j h i sp₁ sp₂ x y k =>
    .fillCut g j h i (frameSplit Γ sp₁) (frameSplit Γ sp₂)
      (frameExpr Γ x) (frameExpr Γ y) (frameTerm Γ k)
termination_by structural t => t

set_option maxHeartbeats 1000000 in
theorem eval_frameTerm (Γ : List (BindEntry Sig)) (φ : PhiEnv Φ)
    (δ : DeltaEnv (Δ ++ zeroizeCtx Γ)) (st : MachineState) (t : Term Sig Φ Δ p q a s) :
    evalSem φ δ st (frameTerm Γ t) = evalSem φ (frameEnv Γ δ) st t := by
  induction t generalizing st with
  | parCommit _ _ _ pc _ _ _ =>
    cases pc <;> simp only [frameTerm, evalSem, frameWrites_ids, eval_frameWrites,
      Option.map, eval_frameExpr, frameEnv_left, frameEnv_right, *]
  | caseSum _ _ _ _ sp x _ _ il ir =>
    simp only [frameTerm, evalSem]
    rw [eval_frameExpr Γ φ (splitDeltaEnv (frameSplit Γ sp) δ).1 x, frameEnv_left]
    cases evalExpr φ (splitDeltaEnv sp (frameEnv Γ δ)).1 x <;>
      simp only [il, ir, frameEnv_cons, frameEnv_right]
  | gammaMux sp c _ _ _ _ =>
    simp only [frameTerm, evalSem, *]
    rw [eval_frameExpr Γ φ (splitDeltaEnv (frameSplit Γ sp) δ).1 c,
      frameEnv_left, frameEnv_right]
  | _ => simp only [frameTerm, evalSem, eval_frameExpr, frameEnv_cons, frameEnv_cons₂,
      frameEnv_left, frameEnv_right, *] <;> rfl

end Aurora.Meta.ContextualDeLaM
