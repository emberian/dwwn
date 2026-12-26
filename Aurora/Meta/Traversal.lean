module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Syntax

/-!
# Structural action on a pair of contexts

The action distributes its resources at each proof-relevant split. It normally
extends under a binder, but enters a loop step with an empty linear context
before adding the accumulator. Persistent variables remain in scope there.
-/

public section

namespace Aurora.Meta.PolarizedMetatheory
open Aurora.Core Aurora.Core.Syntax
set_option backward.match.sparseCases false

abbrev CtxRel (S : AlgSig) :=
  List (Ty S × SecrecyLabel) → List (BindEntry S) →
  List (Ty S × SecrecyLabel) → List (BindEntry S) → Type

variable {S : AlgSig} {R : CtxRel S}
  {Φ Ψ : List (Ty S × SecrecyLabel)} {D T L K : List (BindEntry S)}
  {a : Ty S} {s : SecrecyLabel} {p q : Nat}

structure ActionSplit (R : CtxRel S) (Φ : List (Ty S × SecrecyLabel)) (L K : List (BindEntry S))
    (Ψ : List (Ty S × SecrecyLabel)) (T : List (BindEntry S)) where
  left : List (BindEntry S)
  right : List (BindEntry S)
  outer : SplitCtx left right T
  fst : R Φ L Ψ left
  snd : R Φ K Ψ right

structure CtxAction (R : CtxRel S) where
  unused : ∀ {Φ D Ψ T}, R Φ D Ψ T → UnusedCtx D → UnusedCtx T
  phi : ∀ {Φ D Ψ T a s}, R Φ D Ψ T → PhiVar Φ a s → UnusedCtx D → Expr S Ψ T a s
  delta : ∀ {Φ D Ψ T a s}, R Φ D Ψ T → DeltaVar D a s → Expr S Ψ T a s
  split : ∀ {Φ D Ψ T L K}, R Φ D Ψ T → SplitCtx L K D → ActionSplit R Φ L K Ψ T
  bindPhi : ∀ {Φ D Ψ T a s}, R Φ D Ψ T → R ((a,s) :: Φ) D ((a,s) :: Ψ) T
  bindDelta : ∀ {Φ D Ψ T e}, R Φ D Ψ T → R Φ (e :: D) Ψ (e :: T)
  reset : ∀ {Φ D Ψ T}, R Φ D Ψ T → R Φ [] Ψ []

abbrev EnvRel (R : CtxRel S) :=
  ∀ {Φ D Ψ T}, R Φ D Ψ T → PhiEnv Φ → DeltaEnv D → PhiEnv Ψ → DeltaEnv T → Prop

/-- Local laws suffice. A closed computation need only supply related input
environments. No term-level simulation is assumed. -/
structure ActionSound (A : CtxAction R) (C : EnvRel R) : Prop where
  phi : ∀ {Φ D Ψ T} {r : R Φ D Ψ T} {φ δ ψ ε}, C r φ δ ψ ε →
    ∀ {a s} (v : PhiVar Φ a s) (u : UnusedCtx D),
      evalExpr ψ ε (A.phi r v u) = lookupPhi φ v
  delta : ∀ {Φ D Ψ T} {r : R Φ D Ψ T} {φ δ ψ ε}, C r φ δ ψ ε →
    ∀ {a s} (v : DeltaVar D a s), evalExpr ψ ε (A.delta r v) = lookupDelta δ v
  split : ∀ {Φ D Ψ T} {r : R Φ D Ψ T} {φ δ ψ ε}, C r φ δ ψ ε →
    ∀ {L K} (sp : SplitCtx L K D),
      C (A.split r sp).fst φ (splitDeltaEnv sp δ).1 ψ (splitDeltaEnv (A.split r sp).outer ε).1 ∧
      C (A.split r sp).snd φ (splitDeltaEnv sp δ).2 ψ (splitDeltaEnv (A.split r sp).outer ε).2
  bindPhi : ∀ {Φ D Ψ T} {r : R Φ D Ψ T} {φ δ ψ ε}, C r φ δ ψ ε →
    ∀ {a : Ty S} {s : SecrecyLabel} (x : a.denote),
      C (A.bindPhi (a := a) (s := s) r) (.cons x φ) δ (.cons x ψ) ε
  bindDelta : ∀ {Φ D Ψ T} {r : R Φ D Ψ T} {φ δ ψ ε}, C r φ δ ψ ε →
    ∀ {e : BindEntry S} (x : EntryDenote e),
      C (A.bindDelta (e := e) r) φ (.cons x δ) ψ (.cons x ε)
  reset : ∀ {Φ D Ψ T} {r : R Φ D Ψ T} {φ δ ψ ε}, C r φ δ ψ ε →
    C (A.reset r) φ .nil ψ .nil

abbrev DegreeRel (R : CtxRel S) :=
  ∀ {Φ D Ψ T}, R Φ D Ψ T → List Nat → List Nat → List Nat → List Nat → Prop

/-- The static cost square is indexed by the *replaced* degrees. An arbitrary
substitution need not preserve the unit-degree initial environment. -/
structure DegreeSound (A : CtxAction R) (C : DegreeRel R) : Prop where
  phi : ∀ {Φ D Ψ T} {r : R Φ D Ψ T} {φ δ ψ ε}, C r φ δ ψ ε →
    ∀ {a s} (v : PhiVar Φ a s) (u : UnusedCtx D), exprDegreeEnv ψ ε (A.phi r v u) = phiVarDeg φ v
  delta : ∀ {Φ D Ψ T} {r : R Φ D Ψ T} {φ δ ψ ε}, C r φ δ ψ ε →
    ∀ {a s} (v : DeltaVar D a s), exprDegreeEnv ψ ε (A.delta r v) = deltaVarDeg δ v
  split : ∀ {Φ D Ψ T} {r : R Φ D Ψ T} {φ δ ψ ε}, C r φ δ ψ ε →
    ∀ {L K} (sp : SplitCtx L K D), C (A.split r sp).fst φ δ ψ ε ∧ C (A.split r sp).snd φ δ ψ ε
  bindPhi : ∀ {Φ D Ψ T} {r : R Φ D Ψ T} {φ δ ψ ε}, C r φ δ ψ ε →
    ∀ {a : Ty S} {s : SecrecyLabel} (x : Nat), C (A.bindPhi (a := a) (s := s) r) (x :: φ) δ (x :: ψ) ε
  bindDelta : ∀ {Φ D Ψ T} {r : R Φ D Ψ T} {φ δ ψ ε}, C r φ δ ψ ε →
    ∀ {e : BindEntry S} (x : Nat), C (A.bindDelta (e := e) r) φ (x :: δ) ψ (x :: ε)
  reset : ∀ {Φ D Ψ T} {r : R Φ D Ψ T} {φ δ ψ ε}, C r φ δ ψ ε → C (A.reset r) φ [] ψ []

namespace CtxAction
variable (A : CtxAction R)

@[expose] def expr {Φ Ψ : List (Ty S × SecrecyLabel)} {D T : List (BindEntry S)}
    {a : Ty S} {s : SecrecyLabel} (r : R Φ D Ψ T) :
    Expr S Φ D a s → Expr S Ψ T a s
  | .litUnit u => .litUnit (A.unused r u)
  | .litBool b u => .litBool b (A.unused r u)
  | .litWord v u => .litWord v (A.unused r u)
  | .litAddr a u => .litAddr a (A.unused r u)
  | .litCap c u => .litCap c (A.unused r u)
  | .litAlg i x u => .litAlg i x (A.unused r u)
  | .phiVar v u => A.phi r v u
  | .deltaVar v => A.delta r v
  | .weakenSec h e => .weakenSec h (expr r e)
  | .bvBin op sp x y =>
    let z := A.split r sp
    .bvBin op z.outer (expr z.fst x) (expr z.snd y)
  | .bvUlt sp x y =>
    let z := A.split r sp
    .bvUlt z.outer (expr z.fst x) (expr z.snd y)
  | .wordToAddr e => .wordToAddr (expr r e)
  | .addrOffset k e => .addrOffset k (expr r e)
  | .algNeg e => .algNeg (expr r e)
  | .algScale k e => .algScale k (expr r e)
  | .algBin op sp x y =>
    let z := A.split r sp
    .algBin op z.outer (expr z.fst x) (expr z.snd y)
  | .pair sp x y =>
    let z := A.split r sp
    .pair z.outer (expr z.fst x) (expr z.snd y)
  | .inl e => .inl (expr r e)
  | .inr e => .inr (expr r e)
  | .readCommitted e => .readCommitted (expr r e)
  | .virtLift d e => .virtLift d (expr r e)
  | .virtPullbackLin k e => .virtPullbackLin k (expr r e)
  | .virtAdd sp x y =>
    let z := A.split r sp
    .virtAdd z.outer (expr z.fst x) (expr z.snd y)
  | .virtMul sp x y =>
    let z := A.split r sp
    .virtMul z.outer (expr z.fst x) (expr z.snd y)
  | .forceVirt e => .forceVirt (expr r e)
termination_by structural e => e

@[expose] def writes {D T : List (BindEntry S)} (r : R Φ D Ψ T) :
    RegWriteBatch S Φ D → RegWriteBatch S Ψ T
  | .nil u => .nil (A.unused r u)
  | .cons i sp x w =>
    let z := A.split r sp
    .cons i z.outer (A.expr z.fst x) (writes z.snd w)
termination_by structural w => w

-- Reduce only the action at the root. This avoids generating the full
-- family of equation lemmas for the dependent split and binder cases.
theorem writes_ids (r : R Φ D Ψ T) (w : RegWriteBatch S Φ D) :
    regWriteIds (A.writes r w) = regWriteIds w := by
  induction w generalizing T <;>
    (conv => lhs; arg 1; whnf) <;> simp only [regWriteIds, *]

@[expose] def term {Φ Ψ : List (Ty S × SecrecyLabel)} {D T : List (BindEntry S)}
    {p q : Nat} {a : Ty S} {s : SecrecyLabel} (r : R Φ D Ψ T) :
    Term S Φ D p q a s → Term S Ψ T p q a s
  | .ret h e => .ret h (A.expr r e)
  | .letNeed g h sp x k =>
    let z := A.split r sp
    .letNeed g h z.outer (A.expr z.fst x) (term (A.bindDelta z.snd) k)
  | .letPhi sp x k =>
    let z := A.split r sp
    .letPhi z.outer (term z.fst x) (term (A.bindPhi z.snd) k)
  | .letPair g j h i sp x k =>
    let z := A.split r sp
    .letPair g j h i z.outer (A.expr z.fst x) (term (A.bindDelta (A.bindDelta z.snd)) k)
  | .shiftCommit v t g h sp x k =>
    let z := A.split r sp
    .shiftCommit v t g h z.outer (A.expr z.fst x) (term (A.bindDelta z.snd) k)
  | .squeezeChallenge i h c k => .squeezeChallenge i h c (term (A.bindPhi r) k)
  | .readReg i g h k => .readReg i g h (term (A.bindDelta r) k)
  | .readPc g h k => .readPc g h (term (A.bindDelta r) k)
  | .memLoad i w g h sp x k =>
    let z := A.split r sp
    .memLoad i w g h z.outer (A.expr z.fst x) (term (A.bindDelta z.snd) k)
  | .memStore i w sp₁ sp₂ x y k =>
    let z := A.split r sp₂
    let b := A.split z.fst sp₁
    .memStore i w b.outer z.outer (A.expr b.fst x) (A.expr b.snd y) (term z.snd k)
  | .specCapCheck i m sp x k =>
    let z := A.split r sp
    .specCapCheck i m z.outer (A.expr z.fst x) (term z.snd k)
  | .parCommit sp₁ sp₂ ws pc h k =>
    let z := A.split r sp₂
    let b := A.split z.fst sp₁
    .parCommit b.outer z.outer (A.writes b.fst ws) (pc.map (A.expr b.snd))
      (fun eq => A.unused b.snd (h (by simpa only [Option.isNone_map] using eq))) (term z.snd k)
  | .caseSum g j h i sp x t e =>
    let z := A.split r sp
    .caseSum g j h i z.outer (A.expr z.fst x) (term (A.bindDelta z.snd) t)
      (term (A.bindDelta z.snd) e)
  | .gammaMux sp c t e =>
    let z := A.split r sp
    .gammaMux z.outer (A.expr z.fst c) (term z.snd t) (term z.snd e)
  | .thetaLoop n sp x step k =>
    let z := A.split r sp
    .thetaLoop n z.outer (A.expr z.fst x) (term (A.bindDelta (A.reset r)) step)
      (term (A.bindDelta z.snd) k)
  | .bridgeCut i j g l h m sp x k =>
    let z := A.split r sp
    .bridgeCut i j g l h m z.outer (A.expr z.fst x) (term (A.bindDelta (A.bindDelta z.snd)) k)
  | .parkCut i j d b x y h e => .parkCut i j d b x y h (A.expr r e)
  | .fillCut g j h i sp₁ sp₂ x y k =>
    let z := A.split r sp₁
    let b := A.split z.snd sp₂
    .fillCut g j h i z.outer b.outer (A.expr z.fst x) (A.expr b.fst y)
      (term (A.bindDelta (A.bindDelta b.snd)) k)
termination_by structural t => t

theorem dynamic (r : R Φ D Ψ T) (t : Term S Φ D p q a s) :
    costDynamicWcet (A.term r t) = costDynamicWcet t := by
  induction t generalizing Ψ T <;>
    (conv => lhs; arg 1; whnf) <;> simp only [costDynamicWcet, writes_ids, *]

end CtxAction

section
variable {A : CtxAction R} {C : EnvRel R} {r : R Φ D Ψ T}

theorem ActionSound.evalExpr (h : ActionSound A C) {φ δ ψ ε} (hr : C r φ δ ψ ε)
    (e : Expr S Φ D a s) : evalExpr ψ ε (A.expr r e) = evalExpr φ δ e := by
  induction e generalizing Ψ T with
  | phiVar v u => exact h.phi hr v u
  | deltaVar v => exact h.delta hr v
  | weakenSec _ x ih | wordToAddr x ih | addrOffset _ x ih | algNeg x ih | algScale _ x ih
  | inl x ih | inr x ih | readCommitted x ih | virtLift _ x ih | virtPullbackLin _ x ih
  | forceVirt x ih =>
    conv => lhs; arg 3; whnf
    simp only [evalExpr, ih hr] <;> rfl
  | bvBin _ sp _ _ ih jk | bvUlt sp _ _ ih jk | pair sp _ _ ih jk | virtAdd sp _ _ ih jk | virtMul sp _ _ ih jk | algBin _ sp _ _ ih jk =>
    conv => lhs; arg 3; whnf
    simp only [evalExpr, ih (h.split hr sp).1, jk (h.split hr sp).2] <;> rfl
  | _ => rfl

theorem ActionSound.evalWrites (h : ActionSound A C) {φ δ ψ ε} (hr : C r φ δ ψ ε)
    (w : RegWriteBatch S Φ D) :
    evalRegWriteBatch ψ ε (A.writes r w) = evalRegWriteBatch φ δ w := by
  induction w generalizing T with
  | nil => rfl
  | cons _ sp _ _ ih =>
    conv => lhs; arg 3; whnf
    simp only [evalRegWriteBatch, h.evalExpr (h.split hr sp).1,
      ih (h.split hr sp).2]

set_option maxHeartbeats 1000000 in
theorem ActionSound.evalSem (h : ActionSound A C) {φ δ ψ ε} (hr : C r φ δ ψ ε) (st : MachineState)
    (t : Term S Φ D p q a s) :
    evalSem ψ ε st (A.term r t) = evalSem φ δ st t := by
  induction t generalizing Ψ T st with
  | ret _ e | parkCut _ _ _ _ _ _ _ e =>
    conv => lhs; arg 4; whnf
    simp only [evalSem, h.evalExpr hr]
  | letNeed _ _ sp x k ih | shiftCommit _ _ _ _ sp x k ih =>
    conv => lhs; arg 4; whnf
    simp only [evalSem, h.evalExpr (h.split hr sp).1, fun v => ih (h.bindDelta (h.split hr sp).2 v)]
  | letPhi sp _ _ ih jk =>
    conv => lhs; arg 4; whnf
    simp only [evalSem, ih (h.split hr sp).1, fun v => jk (h.bindPhi (h.split hr sp).2 v)]
  | letPair _ _ _ _ sp x k ih | bridgeCut _ _ _ _ _ _ sp x k ih =>
    conv => lhs; arg 4; whnf
    simp only [evalSem, h.evalExpr (h.split hr sp).1,
      fun v w => ih (h.bindDelta (h.bindDelta (h.split hr sp).2 w) v)]
  | squeezeChallenge i _ _ _ ih =>
    conv => lhs; arg 4; whnf
    simp only [evalSem]
    rw [ih (h.bindPhi (a := .alg i) (s := .pub) hr (S.decodeChallengeWords i
      (squeezeWords st.sponge st.transcript st.squeezeCursor (S.challengeWords i))))]
  | readReg _ _ _ _ ih | readPc _ _ _ ih =>
    conv => lhs; arg 4; whnf
    simp only [evalSem, fun v => ih (h.bindDelta hr v)]
  | memLoad _ _ _ _ sp _ _ ih =>
    conv => lhs; arg 4; whnf
    simp only [evalSem, h.evalExpr (h.split hr sp).1, fun v => ih (h.bindDelta (h.split hr sp).2 v)]
  | memStore _ _ sp₁ sp₂ _ _ _ ih =>
    conv => lhs; arg 4; whnf
    simp only [evalSem, h.evalExpr (h.split (h.split hr sp₂).1 sp₁).1,
      h.evalExpr (h.split (h.split hr sp₂).1 sp₁).2, ih (h.split hr sp₂).2]
  | specCapCheck _ _ sp _ _ ih =>
    conv => lhs; arg 4; whnf
    simp only [evalSem, h.evalExpr (h.split hr sp).1, ih (h.split hr sp).2]
  | parCommit sp₁ sp₂ _ pc _ _ ih =>
    conv => lhs; arg 4; whnf
    cases pc <;> simp only [evalSem, CtxAction.writes_ids, Option.map,
      h.evalWrites (h.split (h.split hr sp₂).1 sp₁).1,
      h.evalExpr (h.split (h.split hr sp₂).1 sp₁).2, ih (h.split hr sp₂).2]
  | caseSum _ _ _ _ sp _ _ _ ih jk =>
    conv => lhs; arg 4; whnf
    simp only [evalSem, h.evalExpr (h.split hr sp).1,
      fun v => ih (h.bindDelta (h.split hr sp).2 v),
      fun v => jk (h.bindDelta (h.split hr sp).2 v)]
  | gammaMux sp c _ _ ih jk =>
    conv => lhs; arg 4; whnf
    simp only [evalSem, ih (h.split hr sp).2, jk (h.split hr sp).2]
    rw [h.evalExpr (h.split hr sp).1 c]
  | thetaLoop _ sp _ _ _ ih jk =>
    conv => lhs; arg 4; whnf
    simp only [evalSem, h.evalExpr (h.split hr sp).1, fun v => ih (h.bindDelta (h.reset hr) v),
      fun v => jk (h.bindDelta (h.split hr sp).2 v)]
  | fillCut _ _ _ _ sp₁ sp₂ _ _ _ ih =>
    conv => lhs; arg 4; whnf
    simp only [evalSem, h.evalExpr (h.split hr sp₁).1,
      h.evalExpr (h.split (h.split hr sp₁).2 sp₂).1,
      fun v w => ih (h.bindDelta (h.bindDelta (h.split (h.split hr sp₁).2 sp₂).2 w) v)]

end

section
variable {A : CtxAction R} {C : DegreeRel R} {r : R Φ D Ψ T}

theorem DegreeSound.degree (h : DegreeSound A C) {φ δ ψ ε} (hr : C r φ δ ψ ε)
    (e : Expr S Φ D a s) : exprDegreeEnv ψ ε (A.expr r e) = exprDegreeEnv φ δ e := by
  induction e generalizing Ψ T with
  | phiVar v u => exact h.phi hr v u
  | deltaVar v => exact h.delta hr v
  | weakenSec _ x ih | wordToAddr x ih | addrOffset _ x ih | algNeg x ih | algScale _ x ih
  | inl x ih | inr x ih | readCommitted x ih | virtLift _ x ih | virtPullbackLin _ x ih
  | forceVirt x ih =>
    conv => lhs; arg 3; whnf
    simp only [exprDegreeEnv, ih hr] <;> rfl
  | algBin op sp _ _ ih jk =>
    conv => lhs; arg 3; whnf
    cases op <;> simp only [exprDegreeEnv, ih (h.split hr sp).1, jk (h.split hr sp).2]
  | bvBin _ sp _ _ ih jk | bvUlt sp _ _ ih jk | pair sp _ _ ih jk
  | virtAdd sp _ _ ih jk | virtMul sp _ _ ih jk =>
    conv => lhs; arg 3; whnf
    simp only [exprDegreeEnv, ih (h.split hr sp).1, jk (h.split hr sp).2] <;> rfl
  | _ => rfl

set_option maxHeartbeats 1000000 in
theorem DegreeSound.static (h : DegreeSound A C) {φ δ ψ ε} (hr : C r φ δ ψ ε)
    (t : Term S Φ D p q a s) :
    costStaticCircuitEnv ψ ε (A.term r t) = costStaticCircuitEnv φ δ t := by
  induction t generalizing Ψ T φ δ ψ ε with
  | ret _ e | parkCut _ _ _ _ _ _ _ e =>
    conv => lhs; arg 3; whnf
    simp only [costStaticCircuitEnv, h.degree hr]
  | letNeed _ _ sp x k ih | shiftCommit _ _ _ _ sp x k ih =>
    conv => lhs; arg 3; whnf
    simp only [costStaticCircuitEnv, h.degree (h.split hr sp).1, fun v => ih (h.bindDelta (h.split hr sp).2 v)]
  | letPhi sp _ _ ih jk =>
    conv => lhs; arg 3; whnf
    simp only [costStaticCircuitEnv, ih (h.split hr sp).1, fun v => jk (h.bindPhi (h.split hr sp).2 v)]
  | letPair _ _ _ _ sp x k ih | bridgeCut _ _ _ _ _ _ sp x k ih =>
    conv => lhs; arg 3; whnf
    simp only [costStaticCircuitEnv, h.degree (h.split hr sp).1,
      fun v w => ih (h.bindDelta (h.bindDelta (h.split hr sp).2 w) v)]
  | squeezeChallenge i _ _ _ ih =>
    conv => lhs; arg 3; whnf
    simp only [costStaticCircuitEnv, fun v => ih (h.bindPhi hr v)]
  | readReg _ _ _ _ ih | readPc _ _ _ ih =>
    conv => lhs; arg 3; whnf
    simp only [costStaticCircuitEnv, fun v => ih (h.bindDelta hr v)]
  | memLoad _ _ _ _ sp _ _ ih =>
    conv => lhs; arg 3; whnf
    simp only [costStaticCircuitEnv, fun v => ih (h.bindDelta (h.split hr sp).2 v)]
  | memStore _ _ sp₁ sp₂ _ _ _ ih =>
    conv => lhs; arg 3; whnf
    simp only [costStaticCircuitEnv, ih (h.split hr sp₂).2]
  | specCapCheck _ _ sp _ _ ih =>
    conv => lhs; arg 3; whnf
    simp only [costStaticCircuitEnv, ih (h.split hr sp).2]
  | parCommit sp₁ sp₂ _ pc _ _ ih =>
    conv => lhs; arg 3; whnf
    simp only [costStaticCircuitEnv, CtxAction.writes_ids, ih (h.split hr sp₂).2]
  | caseSum _ _ _ _ sp _ _ _ ih jk =>
    conv => lhs; arg 3; whnf
    simp only [costStaticCircuitEnv, h.degree (h.split hr sp).1,
      fun v => ih (h.bindDelta (h.split hr sp).2 v),
      fun v => jk (h.bindDelta (h.split hr sp).2 v)]
  | gammaMux sp _ _ _ ih jk =>
    conv => lhs; arg 3; whnf
    simp only [costStaticCircuitEnv, ih (h.split hr sp).2, jk (h.split hr sp).2]
  | thetaLoop _ sp _ _ _ ih jk =>
    conv => lhs; arg 3; whnf
    simp only [costStaticCircuitEnv, h.degree (h.split hr sp).1,
      fun v => ih (h.bindDelta (h.reset hr) v),
      fun v => jk (h.bindDelta (h.split hr sp).2 v)]
  | fillCut _ _ _ _ sp₁ sp₂ _ _ _ ih =>
    conv => lhs; arg 3; whnf
    simp only [costStaticCircuitEnv, h.degree (h.split hr sp₁).1,
      h.degree (h.split (h.split hr sp₁).2 sp₂).1,
      fun v w => ih (h.bindDelta (h.bindDelta (h.split (h.split hr sp₁).2 sp₂).2 w) v)]

end

end Aurora.Meta.PolarizedMetatheory
