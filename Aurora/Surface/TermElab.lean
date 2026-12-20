module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Surface.ExprElab

public section

namespace Aurora.Surface.Core

open Aurora.Core
open Aurora.Core.Syntax
set_option backward.match.sparseCases false

/-- Named-variable polarized adjoint surface terms. -/
inductive SurfTerm where
  | ret         (e : SurfExpr)
  | letPhi      (name : String) (ty : SurfTy) (rhs : SurfTerm) (body : SurfTerm)
  | letNeed     (name : String) (grade : FIPGrade) (sec : SecrecyLabel)
                (ty : SurfTy) (rhs : SurfExpr) (body : SurfTerm)
  | shiftCommit (holder : CommitHolder) (tag : UInt64)
                (name : String) (grade : FIPGrade) (sec : SecrecyLabel)
                (ty : SurfTy) (rhs : SurfExpr) (body : SurfTerm)
  | ifMux       (cond : SurfExpr) (thenBr elseBr : SurfTerm)
  | capLoad     (expectedBank space : Nat) (capExpr addrExpr : SurfExpr)
                (byteWidth : Nat) (bindName : String) (grade : FIPGrade) (body : SurfTerm)
  | capStore    (expectedBank space : Nat) (capExpr addrExpr valExpr : SurfExpr)
                (byteWidth : Nat) (body : SurfTerm)
  | parkCut     (slotIdx gen demandTag : Nat) (negTy : SurfTy) (posExpr : SurfExpr)
  | fillCut     (halfExpr plugExpr : SurfExpr) (posName negName : String)
                (gPos gNeg : FIPGrade) (body : SurfTerm)
  | squeezeChallenge (regime : SurfTy) (tag : UInt64) (name : String)
                (grade : FIPGrade) (body : SurfTerm)
  | bridgeCut   (r₁ r₂ : SurfTy) (e : SurfExpr) (x y : String)
                (gx gy : FIPGrade) (body : SurfTerm)
  | letPair     (e : SurfExpr) (x y : String) (gx gy : FIPGrade) (body : SurfTerm)
  | caseSum     (e : SurfExpr) (x : String) (gx : FIPGrade) (left : SurfTerm)
                (y : String) (gy : FIPGrade) (right : SurfTerm)
  | capCheck    (bank space : Nat) (cap addr : SurfExpr) (width : Nat)
                (write : Bool) (body : SurfTerm)
  | parkCutExpected (slotIdx gen demandTag : Nat) (neg : SurfTy) (pos exp : SurfExpr)
  | thetaLoop   (fuel stride : Nat) (init : SurfExpr)
                (x : String) (gx : FIPGrade) (step : SurfTerm)
                (y : String) (gy : FIPGrade) (cont : SurfTerm)
  | letInfer    (name : String) (rhs : SurfExpr) (body : SurfTerm)
  deriving DecidableEq, Repr, Inhabited

/-- The caller supplies the current phase. The elaborator synthesizes the last phase,
the type, the result label and an exact demand vector on the outer scope. -/
structure ElabTermRes (φs : PhiScope) (δs : DeltaScope) (pIn : Nat)
    (bound : List (BindEntry stdAlgSig) := []) where
  ty      : SurfTy
  sec     : SecrecyLabel
  demands : List FIPGrade
  pOut    : Nat
  hPhase  : pIn ≤ pOut
  term    : Term stdAlgSig (phiCtxOf φs) (bound ++ withDemands δs demands) pIn pOut ty.toCore sec

/-- Top-level result with an empty graded context and an explicit protocol interval. -/
structure ElaboratedTerm (Φ : List (Ty stdAlgSig × SecrecyLabel)) where
  ty     : SurfTy
  sec    : SecrecyLabel
  pIn    : Nat
  pOut   : Nat
  hPhase : pIn ≤ pOut
  term   : Term stdAlgSig Φ [] pIn pOut ty.toCore sec

theorem withDemands_cons_split (entry : String × SurfTy × FIPGrade × SecrecyLabel)
    (δs : DeltaScope) (ds : List FIPGrade) :
    withDemands (entry :: δs) ds =
      ⟨entry.2.1.toCore, ds.headD .zero, entry.2.2.2⟩ :: withDemands δs ds.tail := by
  cases ds <;> rfl

theorem withDemands_cons2_split (e₁ e₂ : String × SurfTy × FIPGrade × SecrecyLabel)
    (δs : DeltaScope) (ds : List FIPGrade) :
    withDemands (e₁ :: e₂ :: δs) ds =
      ⟨e₁.2.1.toCore, ds.headD .zero, e₁.2.2.2⟩ ::
      ⟨e₂.2.1.toCore, ds.tail.headD .zero, e₂.2.2.2⟩ ::
      withDemands δs ds.tail.tail := by
  cases ds with
  | nil => rfl
  | cons _ rest => cases rest <;> rfl

/-- Reserve unused phases at an exit without moving any existing effect.
Only terminal instructions and the exits of continuations are widened.
In particular the stride of nested loops and the phase of each commit stay fixed. -/
@[expose] def padExit {Φ : List (Ty stdAlgSig × SecrecyLabel)}
    {Δ : List (BindEntry stdAlgSig)} {p q r : Nat} {a : Ty stdAlgSig} {s : SecrecyLabel}
    (h : q ≤ r) : Term stdAlgSig Φ Δ p q a s → Term stdAlgSig Φ Δ p r a s
  | .ret hp e => .ret (Nat.le_trans hp h) e
  | .letNeed g hg sp e k => .letNeed g hg sp e (padExit h k)
  | .letPhi sp e k => .letPhi sp e (padExit h k)
  | .letPair g j hg hj sp e k => .letPair g j hg hj sp e (padExit h k)
  | .shiftCommit v t g hg sp e k => .shiftCommit v t g hg sp e (padExit h k)
  | .squeezeChallenge i hp c k => .squeezeChallenge i hp c (padExit h k)
  | .readReg i g hg k => .readReg i g hg (padExit h k)
  | .readPc g hg k => .readPc g hg (padExit h k)
  | .memLoad i w g hg sp e k => .memLoad i w g hg sp e (padExit h k)
  | .memStore i w sp sq x y k => .memStore i w sp sq x y (padExit h k)
  | .specCapCheck b m sp e k => .specCapCheck b m sp e (padExit h k)
  | .parCommit sp sq ws pc u k => .parCommit sp sq ws pc u (padExit h k)
  | .gammaMux sp c l k => .gammaMux sp c (padExit h l) (padExit h k)
  | .caseSum g j hg hj sp e l k => .caseSum g j hg hj sp e (padExit h l) (padExit h k)
  | .thetaLoop n sp e step k => .thetaLoop n sp e step (padExit h k)
  | .bridgeCut i j g l hg hl sp e k => .bridgeCut i j g l hg hl sp e (padExit h k)
  | .parkCut i j d b x y hp e => .parkCut i j d b x y (Nat.le_trans hp h) e
  | .fillCut g j hg hj sp sq x y k => .fillCut g j hg hj sp sq x y (padExit h k)

/-- Widening the exit to a branch join or loop stride preserves the result,
machine state, trace and any trap for every input. -/
theorem padExit_eval {Φ : List (Ty stdAlgSig × SecrecyLabel)}
    {Δ : List (BindEntry stdAlgSig)} {p q r : Nat} {a : Ty stdAlgSig} {s : SecrecyLabel}
    (h : q ≤ r) (t : Term stdAlgSig Φ Δ p q a s)
    (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState) :
    evalSem φ δ st (padExit h t) = evalSem φ δ st t := by
  induction t generalizing r st <;> simp only [padExit, evalSem, *]

/-- A binder supply carries the checks required by the typed constructors. -/
structure SurfSupply (ty : SurfTy) where
  grade : FIPGrade
  live : grade ≠ .zero ∧ grade ≠ .bot
  allowed : tyAllowsGrade ty.toCore grade = true

@[expose] def checkSupply (name : String) (ty : SurfTy) (grade : FIPGrade) :
    Except String (SurfSupply ty) :=
  match h : gradeIsLive grade with
  | false => .error s!"cannot bind '{name}' with runtime grade {repr grade}"
  | true =>
    match ha : surfAllowsRuntimeGrade ty grade with
    | false => .error s!"grade violation on '{name}': {repr ty} forbids {repr grade}"
    | true => .ok ⟨coreRuntimeGrade ty grade, coreRuntimeGrade_live ty (grade_live_ne h),
        (surfAllowsRuntimeGrade_admissible ty grade ha).1⟩

@[expose] def checkDemand (name : String) (ty : SurfTy) (demand supply : FIPGrade) :
    Except String (PLift (FIPGrade.SubFIP demand supply)) :=
  match h : FIPGrade.subB demand supply with
  | true => .ok ⟨h⟩
  | false =>
    if ty.toCore.mustBeExact then .error s!"exact binding '{name}' must be used once"
    else .error s!"resource grade violation on '{name}': body demands {repr demand} from supply {repr supply}"

abbrev SurfElab := (φ : PhiScope) → (δ : DeltaScope) → (p : Nat) → Except String (ElabTermRes φ δ p)

/-- Close an elaborated binder at the checked supply. The grade used during
lookup is absent from the typed term, which records the actual demand. -/
@[expose] def closeOne {φ δ p name a lookup s}
    (r : ElabTermRes φ ((name, a, lookup, s) :: δ) p)
    (g : FIPGrade) (use : FIPGrade.SubFIP (r.demands.headD .zero) g) :
    ElabTermRes φ δ p [⟨a.toCore, g, s⟩] :=
  let t : Term stdAlgSig (phiCtxOf φ)
      (⟨a.toCore, r.demands.headD .zero, s⟩ :: withDemands δ r.demands.tail)
      p r.pOut r.ty.toCore r.sec :=
    (withDemands_cons_split (name, a, lookup, s) δ r.demands) ▸ r.term
  ⟨r.ty, r.sec, r.demands.tail, r.pOut, r.hPhase,
    subCtxTerm (.cons use (subCtxRefl _)) t⟩

/-- Discharge one newly introduced slot and keep the outer demand vector exact. -/
@[expose] def bindOne (φ : PhiScope) (δ : DeltaScope) (p : Nat) (name : String)
    (a : SurfTy) (g : FIPGrade) (s : SecrecyLabel) (body : SurfElab) :
    Except String (ElabTermRes φ δ p [⟨a.toCore, g, s⟩]) := do
  let r ← body φ ((name, a, g, s) :: δ) p
  let use ← checkDemand name a (r.demands.headD .zero) g
  return closeOne r g use.down

/-- Synthesize the initializer and elaborate the body once. Ordinary reads
are permitted during lookup, but only the checked supply reaches letNeed. -/
@[expose] def elabLetInfer (x : String) (rhs : SurfExpr) (body : SurfElab) : SurfElab :=
  fun φ δ p => do
    let r ← elabSurfExpr φ δ rhs
    let b ← body φ ((x, r.ty, coreRuntimeGrade r.ty .omega, r.sec) :: δ) p
    let g := inferLetGrade r.ty (b.demands.headD .zero)
    let use ← checkDemand x r.ty (b.demands.headD .zero) g
    have hg : (g ≠ .zero ∧ g ≠ .bot) ∧ tyAllowsGrade r.ty.toCore g = true := by
      unfold g inferLetGrade tyAllowsGrade
      cases h : r.ty.toCore.mustBeExact <;> cases b.demands.headD .zero <;> decide
    let k := closeOne b g use.down
    let sp ← buildSplitCtx δ r.demands k.demands
    return ⟨k.ty, k.sec, addDemands r.demands k.demands, k.pOut, k.hPhase,
      .letNeed g hg sp r.expr k.term⟩

/-- Product, bridge and fill bind the same two-slot frame. -/
@[expose] def bindTwo (φ : PhiScope) (δ : DeltaScope) (p : Nat)
    (x y : String) (a b : SurfTy) (g j : FIPGrade) (s : SecrecyLabel) (body : SurfElab) :
    Except String (ElabTermRes φ δ p [⟨a.toCore, g, s⟩, ⟨b.toCore, j, s⟩]) := do
  let r ← body φ ((x,a,g,s) :: (y,b,j,s) :: δ) p
  let ux ← checkDemand x a (r.demands.headD .zero) g
  let uy ← checkDemand y b (r.demands.tail.headD .zero) j
  let t : Term stdAlgSig (phiCtxOf φ)
      (⟨a.toCore, r.demands.headD .zero, s⟩ :: ⟨b.toCore, r.demands.tail.headD .zero, s⟩ ::
        withDemands δ r.demands.tail.tail) p r.pOut r.ty.toCore r.sec :=
    (withDemands_cons2_split (x,a,g,s) (y,b,j,s) δ r.demands) ▸ r.term
  return ⟨r.ty, r.sec, r.demands.tail.tail, r.pOut, r.hPhase,
    subCtxTerm (.cons ux.down (.cons uy.down (subCtxRefl _))) t⟩

@[expose] def checkInitializer {φ δ} (name : String) (ty : SurfTy) (sec : SecrecyLabel)
    (r : ElabExprRes φ δ) :
    Except String (Expr stdAlgSig (phiCtxOf φ) (withDemands δ r.demands) ty.toCore sec) := do
  let e ← r.checkTy ty
  -- Keep the direct Φ read visible to Term.transfersHead on an exact move.
  if he : r.sec = sec then return he ▸ e
  match hs : r.sec.le sec with
  | true => return .weakenSec hs e
  | false => throw s!"secrecy violation on '{name}': cannot flow {repr r.sec} into {repr sec}"

@[expose] def elabLetPhi (x : String) (a : SurfTy) (lhs body : SurfElab) : SurfElab :=
  fun φ δ p => do
    let r ← lhs φ δ p
    match r with
    | ⟨_, .hid, _, _, _, _⟩ => throw s!"secrecy violation in let_phi '{x}'"
    | ⟨ty, .pub, ds, q, hp, t⟩ =>
      if h : ty = a then
        let k ← body ((x, a, .pub) :: φ) δ q
        if a.toCore.mustBeExact && !k.term.transfersHead then
          throw s!"exact-once result '{x}' must be returned or moved immediately to a linear binding"
        let sp ← buildSplitCtx δ ds k.demands
        return ⟨k.ty, k.sec, addDemands ds k.demands, k.pOut, Nat.le_trans hp k.hPhase,
          .letPhi sp (h ▸ t) k.term⟩
      else throw s!"type mismatch in let_phi '{x}': expected {repr a}, got {repr ty}"

/-- The core squeeze takes its domain from the transcript and returns an unrestricted
Φ variable. Absorb the requested tag on a public unit, then move the new challenge
into the declared Δ supply. The continuation cannot access the raw Φ slot. -/
@[expose] def elabSqueeze (regime : SurfTy) (tag : UInt64) (x : String)
    (g : FIPGrade) (body : SurfElab) : SurfElab :=
  fun φ δ p => do
    let .alg r := regime | throw "squeeze_challenge expects an algebraic regime"
    let supply ← checkSupply x (.alg r) g
    let k ← bindOne ((x, .alg r, .pub) :: φ) δ (p + 1) x (.alg r) supply.grade .pub body
    if k.term.phiReads 0 != 0 then throw "challenge escaped its graded scope"
    let empty ← buildSplitCtx δ [] []
    let sp ← buildSplitCtx δ [] k.demands
    let u := unusedEmptyDemands δ
    let prompt : Term stdAlgSig (phiCtxOf φ) (withDemands δ []) p (p+1) (.alg r) .pub :=
      .shiftCommit .localProver tag .omega (by decide) empty (.litUnit (sec := .pub) u)
        (.squeezeChallenge r (Nat.lt_succ_self p) ⟨_, rfl⟩
          (.ret (Nat.le_refl _) (.phiVar (.here rfl) (.cons rfl u))))
    return ⟨k.ty, k.sec, k.demands, k.pOut, Nat.le_trans (Nat.le_succ p) k.hPhase,
      .letPhi sp prompt (.letNeed supply.grade ⟨supply.live, supply.allowed⟩ sp
        (.phiVar (.here rfl) u) k.term)⟩

/-- Branches join both resource and secrecy information. A hidden guard is legal
only if both arms are effect-free returns and the result is hidden. -/
@[expose] def branchSec {φ δ p q t s} (cond : SecrecyLabel) (h : SecrecyLabel.le s t = true)
    {a : Ty stdAlgSig} (e : Term stdAlgSig φ δ p q a s) :
    Except String (Term stdAlgSig φ δ p q a t) := do
  if cond == .hid && !e.justReturns then throw "hidden choice requires two pure returns"
  let some k := weakenTermSec h e | throw "cannot align branch secrecy"
  return k

theorem joinsLeft (a b c : SecrecyLabel) : a.le (c.join (a.join b)) = true := by
  cases a <;> cases b <;> cases c <;> rfl

theorem joinsRight (a b c : SecrecyLabel) : b.le (c.join (a.join b)) = true := by
  cases a <;> cases b <;> cases c <;> rfl

@[expose] def elabMux (cond : SurfExpr) (left right : SurfElab) : SurfElab :=
  fun φ δ p => do
    let ⟨.bool, s, ds, c⟩ ← elabSurfExpr φ δ cond | throw "if_mux condition must be bool"
    let l ← left φ δ p
    let r ← right φ δ p
    if h : r.ty = l.ty then
      let q := max l.pOut r.pOut
      let joined ← buildJoinSubCtxs δ l.demands r.demands
      let ds' := joinDemandsFor δ l.demands r.demands
      let sp ← buildSplitCtx δ ds ds'
      let tl ← branchSec s (joinsLeft l.sec r.sec s) (subCtxTerm joined.subL l.term)
      let tr ← branchSec s (joinsRight l.sec r.sec s) (subCtxTerm joined.subR r.term)
      let kr : Term stdAlgSig (phiCtxOf φ) (withDemands δ ds') p q l.ty.toCore
          (s.join (l.sec.join r.sec)) := h ▸ padExit (Nat.le_max_right _ _) tr
      return ⟨l.ty, s.join (l.sec.join r.sec), addDemands ds ds', q,
        Nat.le_trans l.hPhase (Nat.le_max_left _ _),
        .gammaMux sp c (padExit (Nat.le_max_left _ _) tl) kr⟩
    else throw s!"if_mux branch type mismatch: {repr l.ty} and {repr r.ty}"

@[expose] def elabCase (e : SurfExpr) (x : String) (gx : FIPGrade) (left : SurfElab)
    (y : String) (gy : FIPGrade) (right : SurfElab) : SurfElab :=
  fun φ δ p => do
    let ⟨.sum a b, s, ds, scrut⟩ ← elabSurfExpr φ δ e | throw "case_sum expects a sum"
    let g ← checkSupply x a gx
    let j ← checkSupply y b gy
    let l ← bindOne φ δ p x a g.grade s left
    let r ← bindOne φ δ p y b j.grade s right
    if h : r.ty = l.ty then
      let q := max l.pOut r.pOut
      let joined ← buildJoinSubCtxs δ l.demands r.demands
      let ds' := joinDemandsFor δ l.demands r.demands
      let sp ← buildSplitCtx δ ds ds'
      let tl ← branchSec s (joinsLeft l.sec r.sec s)
        (subCtxTerm (.cons (FIPGrade.sub_refl _) joined.subL) l.term)
      let tr ← branchSec s (joinsRight l.sec r.sec s)
        (subCtxTerm (.cons (FIPGrade.sub_refl _) joined.subR) r.term)
      let kr : Term stdAlgSig (phiCtxOf φ) (⟨b.toCore, j.grade, s⟩ :: withDemands δ ds')
          p q l.ty.toCore (s.join (l.sec.join r.sec)) := h ▸ padExit (Nat.le_max_right _ _) tr
      return ⟨l.ty, s.join (l.sec.join r.sec), addDemands ds ds', q,
        Nat.le_trans l.hPhase (Nat.le_max_left _ _),
        .caseSum g.grade j.grade g.live j.live sp scrut (padExit (Nat.le_max_left _ _) tl) kr⟩
    else throw s!"case_sum branch type mismatch: {repr l.ty} and {repr r.ty}"

/-- A parked contract contains a value and its canonical encoding, so elaborate
the expectation as a closed expression. Open plugs are supplied by fill_cut. -/
@[expose] def elabPark (idx gen tag : Nat) (neg : SurfTy) (pos : SurfExpr)
    (expected : Option SurfExpr) : SurfElab :=
  fun φ δ p => do
    let e ← elabSurfExpr φ δ pos
    let check : Option neg.toCore.denote ← match expected with
      | none => pure none
      | some exp => do
        let r ← elabSurfExpr [] [] exp
        let t ← checkInitializer "park_cut expectation" neg .pub r
        pure (some (evalExpr .nil .nil t))
    return ⟨.coCut e.ty neg, e.sec, e.demands, p, Nat.le_refl p,
      .parkCut idx gen tag neg.toCore check (check.map neg.toCore.encodeWords) (Nat.le_refl p) e.expr⟩

@[expose] def elabFill (half plug : SurfExpr) (x y : String) (gx gy : FIPGrade)
    (body : SurfElab) : SurfElab :=
  fun φ δ p => do
    let h ← elabSurfExpr φ δ half
    let v ← elabSurfExpr φ δ plug
    if v.sec == .hid then
      throw "secrecy violation in fill_cut: plug expression must be @Pub to prevent demand-trap leakage"
    if h.sec == .hid then
      throw "secrecy violation in fill_cut: half-cut demand must be @Pub to prevent demand-trap leakage"
    let ⟨.coCut a b, .pub, dh, he⟩ := h | throw "fill_cut expects a public half-cut"
    let ve ← checkInitializer "fill_cut plug" b .pub v
    let g ← checkSupply x a gx
    let j ← checkSupply y b gy
    let ⟨ty, .pub, dk, q, hp, k⟩ ← bindTwo φ δ p x y a b g.grade j.grade .pub body
      | throw "fill_cut requires a public continuation"
    let sq ← buildSplitCtx δ v.demands dk
    let sp ← buildSplitCtx δ dh (addDemands v.demands dk)
    return ⟨ty, .pub, addDemands dh (addDemands v.demands dk), q, hp,
      .fillCut g.grade j.grade g.live j.live sp sq he ve k⟩

@[expose] def checkBankWidth (bank space width : Nat) : Except String ByteWidth := do
  if bank != space then throw s!"capability bank {bank} does not match memory space {space}"
  if bank >= 2 ^ 64 then throw "capability bank must fit in UInt64"
  parseByteWidth width

@[expose] def elabLoad (bank space : Nat) (cap addr : SurfExpr) (width : Nat)
    (x : String) (gx : FIPGrade) (body : SurfElab) : SurfElab :=
  fun φ δ p => do
    let w ← checkBankWidth bank space width
    let g ← checkSupply x .word64 gx
    let ⟨.cap, .pub, dc, c⟩ ← elabSurfExpr φ δ cap | throw "cap_load expects a public capability"
    let ⟨.addr, .pub, da, a⟩ ← elabSurfExpr φ δ addr | throw "cap_load expects a public address"
    let k ← bindOne φ δ p x .word64 g.grade .pub body
    let sq ← buildSplitCtx δ da k.demands
    let sp ← buildSplitCtx δ dc (addDemands da k.demands)
    return ⟨k.ty, k.sec, addDemands dc (addDemands da k.demands), k.pOut, k.hPhase,
      .specCapCheck bank 0x01 sp c (.memLoad space w g.grade g.live sq a k.term)⟩

@[expose] def elabStore (bank space : Nat) (cap addr val : SurfExpr) (width : Nat)
    (body : SurfElab) : SurfElab :=
  fun φ δ p => do
    let w ← checkBankWidth bank space width
    let ⟨.cap, .pub, dc, c⟩ ← elabSurfExpr φ δ cap | throw "cap_store expects a public capability"
    let ⟨.addr, .pub, da, a⟩ ← elabSurfExpr φ δ addr | throw "cap_store expects a public address"
    let v ← elabSurfExpr φ δ val
    if v.sec == .hid then throw "secrecy violation in cap_store: stored value must be @Pub"
    let ⟨.word64, .pub, dv, value⟩ := v | throw "cap_store expects a public word64"
    let k ← body φ δ p
    let sr ← buildSplitCtx δ da dv
    let dav := addDemands da dv
    let sq ← buildSplitCtx δ dav k.demands
    let sp ← buildSplitCtx δ dc (addDemands dav k.demands)
    return ⟨k.ty, k.sec, addDemands dc (addDemands dav k.demands), k.pOut, k.hPhase,
      .specCapCheck bank 0x03 sp c (.memStore space w sr sq a value k.term)⟩

/-- A read requires bit 0. As with cap_store, a write requires bits 0 and 1.
The bank permission predicate only inspects the capability. A literal address
can be discarded, while an open address must retain its resource demand.
No memory operation is emitted. -/
@[expose] def elabCapCheck (bank space : Nat) (cap addr : SurfExpr) (width : Nat)
    (write : Bool) (body : SurfElab) : SurfElab :=
  fun φ δ p => do
    let _ ← checkBankWidth bank space width
    let ⟨.cap, .pub, dc, c⟩ ← elabSurfExpr φ δ cap | throw "cap_check expects a public capability"
    let ⟨.addr, .pub, da, a⟩ ← elabSurfExpr φ δ addr | throw "cap_check expects a public address"
    let rights : UInt8 := if write then 0x03 else 0x01
    if let .litAddr _ := addr then
      let k ← body φ δ p
      let sp ← buildSplitCtx δ dc k.demands
      return ⟨k.ty, k.sec, addDemands dc k.demands, k.pOut, k.hPhase,
        .specCapCheck bank rights sp c k.term⟩
    -- The empty string is reserved for erased internal slots. Never grow
    -- a fresh name by concatenating previous binders in nested checks.
    let k ← bindOne φ δ p "" .addr .omega .pub fun φ' δ' p' => do
      let k ← body φ' δ' p'
      if k.demands.headD .zero != .zero then throw "cap_check address binder is inaccessible"
      return k
    let sq ← buildSplitCtx δ da k.demands
    let sp ← buildSplitCtx δ dc (addDemands da k.demands)
    return ⟨k.ty, k.sec, addDemands dc (addDemands da k.demands), k.pOut, k.hPhase,
      .specCapCheck bank rights sp c
        (.letNeed .omega (by decide) sq a k.term)⟩

/-- The core hands the exit value to a linear slot. A single move into a
checked need binder realizes the requested output grade. The second entry in
the recursive scope is the erased source of that move. -/
@[expose] def bindExit (φ : PhiScope) (δ : DeltaScope) (p : Nat)
    (y : String) (b : SurfTy) (g : FIPGrade) (s : SecrecyLabel) (body : SurfElab) :
    Except String (ElabTermRes φ δ p [⟨b.toCore,.lin,s⟩]) := do
  if g == .lin then return ← bindOne φ δ p y b .lin s body
  let j ← checkSupply y b g
  let k ← bindTwo φ δ p y y b b j.grade .zero s body
  let sp ← buildSplitCtx δ [] k.demands
  let move : Expr stdAlgSig (phiCtxOf φ) (⟨b.toCore,.lin,s⟩ :: withDemands δ []) b.toCore s :=
    .deltaVar (.here rfl (SecrecyLabel.le_refl s) (unusedEmptyDemands δ))
  return ⟨k.ty, k.sec, k.demands, k.pOut, k.hPhase, .letNeed j.grade ⟨j.live, j.allowed⟩
    (.cons (g₁ := .lin) (g₂ := .zero) (by decide) rfl sp) move k.term⟩

@[expose] def elabTheta (fuel stride : Nat) (init : SurfExpr)
    (x : String) (gx : FIPGrade) (step : SurfElab)
    (y : String) (gy : FIPGrade) (cont : SurfElab) : SurfElab :=
  fun φ δ p => do
    if gx != .lin then throw "theta_loop step requires a linear state"
    let e ← elabSurfExpr φ δ init
    -- Exit timing, traps and writes are observable even under a hidden result.
    if e.sec == .hid then throw "theta_loop requires a public state to prevent secret-dependent termination"
    let ⟨.sum a b, ss, _, q, _, t⟩ ← bindOne φ [] p x e.ty .lin e.sec step
      | throw "theta_loop step must return a sum of state and exit value"
    if ht : a = e.ty then
      if hp : q ≤ p + stride then
        let k ← bindExit φ δ (p + fuel * stride) y b gy e.sec cont
        let sp ← buildSplitCtx δ e.demands k.demands
        match h₁ : ss.le e.sec, h₂ : k.sec.le e.sec with
        | true, true =>
          let some st := weakenTermSec h₁ t | throw "theta_loop step secrecy mismatch"
          let some kt := weakenTermSec h₂ k.term | throw "theta_loop exit secrecy mismatch"
          let st' : Term stdAlgSig (phiCtxOf φ) [⟨e.ty.toCore,.lin,e.sec⟩] p (p + stride)
              (.sum e.ty.toCore b.toCore) e.sec := by subst a; exact padExit hp st
          return ⟨k.ty, e.sec, addDemands e.demands k.demands, k.pOut,
            Nat.le_trans (Nat.le_add_right _ _) k.hPhase,
            .thetaLoop (phaseStride := stride) fuel sp e.expr st' kt⟩
        | _, _ => throw "theta_loop step and exit cannot exceed the state label"
      else throw "theta_loop step advances beyond its reserved phase stride"
    else throw "theta_loop step left summand must have the state type"

/-- Every recursive call consumes a strict subterm. Binders receive the
elaboration function for their continuation and choose its scope and phase. -/
@[expose] def elabSurfTermAux : SurfTerm → SurfElab
  | .ret e => fun φ δ p => do
    let r ← elabSurfExpr φ δ e
    return ⟨r.ty, r.sec, r.demands, p, Nat.le_refl p, .ret (Nat.le_refl p) r.expr⟩
  | .letPhi x a rhs body => elabLetPhi x a (elabSurfTermAux rhs) (elabSurfTermAux body)
  | .letInfer x e body => elabLetInfer x e (elabSurfTermAux body)
  | .letNeed x gx s a e body => fun φ δ p => do
    let g ← checkSupply x a gx
    let r ← elabSurfExpr φ δ e
    let v ← checkInitializer x a s r
    let k ← bindOne φ δ p x a g.grade s (elabSurfTermAux body)
    let sp ← buildSplitCtx δ r.demands k.demands
    return ⟨k.ty, k.sec, addDemands r.demands k.demands, k.pOut, k.hPhase,
      .letNeed g.grade ⟨g.live, g.allowed⟩ sp v k.term⟩
  | .shiftCommit holder tag x gx s a e body => fun φ δ p => do
    let g ← checkSupply x (.downPos a) gx
    if holder == .localProver && s == .hid then
      throw "hidden commitments require a blinded or DA holder"
    let r ← elabSurfExpr φ δ e
    let v ← checkInitializer x a s r
    let k ← bindOne φ δ p x (.downPos a) g.grade s (elabSurfTermAux body)
    let sp ← buildSplitCtx δ r.demands k.demands
    return ⟨k.ty, k.sec, addDemands r.demands k.demands, k.pOut, k.hPhase,
      .shiftCommit holder tag g.grade g.live sp v k.term⟩
  | .ifMux c l r => elabMux c (elabSurfTermAux l) (elabSurfTermAux r)
  | .capLoad bank space cap addr w x g body =>
    elabLoad bank space cap addr w x g (elabSurfTermAux body)
  | .capStore bank space cap addr v w body =>
    elabStore bank space cap addr v w (elabSurfTermAux body)
  | .capCheck bank space cap addr w write body =>
    elabCapCheck bank space cap addr w write (elabSurfTermAux body)
  | .parkCut i gen tag b e => elabPark i gen tag b e none
  | .parkCutExpected i gen tag b e exp => elabPark i gen tag b e (some exp)
  | .fillCut h v x y g j body => elabFill h v x y g j (elabSurfTermAux body)
  | .squeezeChallenge r tag name grade body =>
    elabSqueeze r tag name grade (elabSurfTermAux body)
  | .bridgeCut r₁ r₂ e x y gx gy body => fun φ δ p => do
    let .alg i := r₁ | throw "bridge_cut expects algebraic regimes"
    let .alg j := r₂ | throw "bridge_cut expects algebraic regimes"
    let ⟨.word64, s, ds, v⟩ ← elabSurfExpr φ δ e | throw "bridge_cut expects a word64"
    let g ← checkSupply x (.alg i) gx
    let h ← checkSupply y (.alg j) gy
    let k ← bindTwo φ δ p x y (.alg i) (.alg j) g.grade h.grade s (elabSurfTermAux body)
    let sp ← buildSplitCtx δ ds k.demands
    return ⟨k.ty, k.sec, addDemands ds k.demands, k.pOut, k.hPhase,
      .bridgeCut i j g.grade h.grade g.live h.live sp v k.term⟩
  | .letPair e x y gx gy body => fun φ δ p => do
    let ⟨.prod a b, s, ds, v⟩ ← elabSurfExpr φ δ e | throw "let_pair expects a product"
    let g ← checkSupply x a gx
    let h ← checkSupply y b gy
    let k ← bindTwo φ δ p x y a b g.grade h.grade s (elabSurfTermAux body)
    let sp ← buildSplitCtx δ ds k.demands
    return ⟨k.ty, k.sec, addDemands ds k.demands, k.pOut, k.hPhase,
      .letPair g.grade h.grade g.live.2 h.live.2 sp v k.term⟩
  | .caseSum e x gx l y gy r =>
    elabCase e x gx (elabSurfTermAux l) y gy (elabSurfTermAux r)
  | .thetaLoop fuel stride init x gx step y gy cont =>
    elabTheta fuel stride init x gx (elabSurfTermAux step) y gy (elabSurfTermAux cont)
termination_by structural t => t

/-- Check lexical names separately from resource demands. A loop step does
not inherit outer Δ at run time, but may not reuse one of its names either. -/
@[expose] def checkFresh (seen : List String) (x : String) : Except String Unit :=
  if seen.contains x || x.isEmpty || x == "true" || x == "false" then
    .error s!"duplicate, shadowed or reserved binder '{x}'"
  else .ok ()

@[expose] def checkBinders (seen : List String) : SurfTerm → Except String Unit
  | .ret _ | .parkCut .. | .parkCutExpected .. => .ok ()
  | .letPhi x _ e body => do
    checkFresh seen x
    checkBinders seen e
    checkBinders (x :: seen) body
  | .letInfer x _ body | .letNeed x _ _ _ _ body | .shiftCommit _ _ x _ _ _ _ body
  | .squeezeChallenge _ _ x _ body | .capLoad _ _ _ _ _ x _ body => do
    checkFresh seen x
    checkBinders (x :: seen) body
  | .letPair _ x y _ _ body | .bridgeCut _ _ _ x y _ _ body | .fillCut _ _ x y _ _ body => do
    checkFresh seen x
    checkFresh (x :: seen) y
    checkBinders (x :: y :: seen) body
  | .ifMux _ l r => do
    checkBinders seen l
    checkBinders seen r
  | .caseSum _ x _ l y _ r | .thetaLoop _ _ _ x _ l y _ r => do
    checkFresh seen x
    checkFresh seen y
    checkBinders (x :: seen) l
    checkBinders (y :: seen) r
  | .capStore _ _ _ _ _ _ body | .capCheck _ _ _ _ _ _ body => checkBinders seen body

/-- Reserve a slot and generation once across the whole syntax tree,
including opposite branches of a choice. Repeated steps cannot allocate
a fixed slot more than once. -/
@[expose] def collectParkSlots (seen : List (Nat × Nat)) :
    SurfTerm → Except String (List (Nat × Nat))
  | .ret _ => .ok seen
  | .parkCut idx gen _ _ _ | .parkCutExpected idx gen _ _ _ _ =>
    if seen.contains (idx, gen) then
      .error s!"duplicate park_cut slot ({idx}, {gen})"
    else .ok ((idx, gen) :: seen)
  | .letPhi _ _ lhs rhs | .ifMux _ lhs rhs | .caseSum _ _ _ lhs _ _ rhs => do
    let seen' ← collectParkSlots seen lhs
    collectParkSlots seen' rhs
  | .thetaLoop fuel _ _ _ _ step _ _ cont => do
    let seen' ← collectParkSlots seen step
    if fuel > 1 && seen'.length != seen.length then
      throw "a repeated theta_loop step cannot reserve a fixed park_cut slot"
    collectParkSlots seen' cont
  | .letInfer _ _ body | .letNeed _ _ _ _ _ body | .shiftCommit _ _ _ _ _ _ _ body | .squeezeChallenge _ _ _ _ body
  | .capLoad _ _ _ _ _ _ _ body | .capStore _ _ _ _ _ _ body | .capCheck _ _ _ _ _ _ body
  | .bridgeCut _ _ _ _ _ _ _ body | .letPair _ _ _ _ _ body
  | .fillCut _ _ _ _ _ _ body => collectParkSlots seen body

/-- List reservations in source order, rejecting repeated (slot, generation) keys. -/
@[expose] def checkUniqueParkSlots (t : SurfTerm) : Except String (List (Nat × Nat)) :=
  (collectParkSlots [] t).map List.reverse

/-- Validate surface names once. The core's path-sensitive Φ read counts
in exactBindings discharge the exact parameter check with the same typed
derivation, including across squeezes, choices and repeated loop steps. -/
@[expose] def checkSurfaceNames (φ : PhiScope) (t : SurfTerm) : Except String Unit := do
  let names := φ.map Prod.fst
  if names.eraseDups.length != names.length then throw "duplicate parameter in Φ"
  if names.contains "" || names.contains "true" || names.contains "false" then
    throw "reserved parameter in Φ"
  checkBinders names t

/-- Elaborate with an explicit entry phase. The public boundary admits only
programs satisfying both core checks. -/
@[expose] def elabSurfTermAt (φ : PhiScope) (p : Nat) (t : SurfTerm) :
    Except String (ElaboratedTerm (phiCtxOf φ)) := do
  let r ← elabSurfTermAux t φ [] p
  let _ ← checkUniqueParkSlots t
  checkSurfaceNames φ t
  if r.term.exactBindings then
    if r.sec == .pub && !r.term.isIfcSafe then .error "unsafe information flow in public program"
    else .ok ⟨r.ty, r.sec, p, r.pOut, r.hPhase, r.term⟩
  else .error "exact-use violation in the elaborated program"

@[expose] def elabSurfTerm (φ : PhiScope) (t : SurfTerm) :
    Except String (ElaboratedTerm (phiCtxOf φ)) :=
  elabSurfTermAt φ 0 t

theorem elabSurfTermAt_admitted {φ p t e} (h : elabSurfTermAt φ p t = .ok e) :
    e.pIn = p ∧ e.term.exactBindings = true ∧ (e.sec = .pub → e.term.isIfcSafe = true) := by
  unfold elabSurfTermAt at h
  simp only [Bind.bind, Except.bind] at h
  repeat' split at h
  all_goals cases h
  simp_all
  exact ⟨by assumption, by assumption⟩

/-- An accepted unannotated let has a synthesized initializer, a checked
body demand within the inferred supply, and the core exactness and IFC guarantees. -/
theorem elabSurfTerm_letInfer_sound {φ x rhs body e}
    (h : elabSurfTerm φ (.letInfer x rhs body) = .ok e) :
    e.term.exactBindings = true ∧ (e.sec = .pub → e.term.isIfcSafe = true) ∧
    ∃ r, elabSurfExpr φ [] rhs = .ok r ∧
      ∃ b, elabSurfTermAux body φ [(x, r.ty, coreRuntimeGrade r.ty .omega, r.sec)] 0 = .ok b ∧
        FIPGrade.SubFIP (b.demands.headD .zero) (inferLetGrade r.ty (b.demands.headD .zero)) := by
  have adm := elabSurfTermAt_admitted h
  refine ⟨adm.2.1, adm.2.2, ?_⟩
  unfold elabSurfTerm elabSurfTermAt at h
  simp only [elabSurfTermAux, elabLetInfer, Bind.bind, Except.bind] at h
  split at h
  · contradiction
  next _ aux =>
    split at aux
    · contradiction
    next r hr =>
      refine ⟨r, hr, ?_⟩
      split at aux
      · contradiction
      next b hb =>
        refine ⟨b, hb, ?_⟩
        split at aux
        · contradiction
        next use _ => exact use.down

theorem elabSurfTerm_exact {φCtx t e} (h : elabSurfTerm φCtx t = .ok e) :
    e.term.exactBindings = true := (elabSurfTermAt_admitted h).2.1

theorem elabSurfTerm_exactPhi {φ t e} (h : elabSurfTerm φ t = .ok e)
    {x} (entry : x ∈ (phiCtxOf φ).zipIdx) (exactTy : x.1.1.mustBeExact = true) :
    e.term.phiReads x.2 = 1 := by
  have adm := elabSurfTerm_exact h
  unfold Term.exactBindings at adm
  have uses := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp adm).1).2 x entry
  simpa [exactTy] using uses

theorem elabSurfTerm_ifc {φCtx t e} (h : elabSurfTerm φCtx t = .ok e) :
    e.sec = .pub → e.term.isIfcSafe = true := (elabSurfTermAt_admitted h).2.2

/-- Every well-elaborated public result passes the execution boundary,
including the case where the machine itself traps. -/
theorem elabSurfTerm_public_eval {φCtx t ty p q} {hp : p ≤ q}
    {prog : Term stdAlgSig (phiCtxOf φCtx) [] p q (SurfTy.toCore ty) .pub}
    (h : elabSurfTerm φCtx t = .ok ⟨ty, .pub, p, q, hp, prog⟩)
    (φ : PhiEnv (phiCtxOf φCtx)) (st : MachineState) :
    prog.evalPublic? φ .nil st = some (evalSem φ .nil st prog) :=
  (evalPublic?_accepts_iff _ _ _ _ _).mpr
    ⟨elabSurfTerm_ifc h rfl, elabSurfTerm_exact h, rfl⟩

/-- Execute a surface word program at the public boundary. Type errors,
non-public results and rejected core programs all fail before execution. -/
@[expose] def evalPublicSurfWord? (φCtx : PhiScope) (t : SurfTerm)
    (φ : PhiEnv (phiCtxOf φCtx)) (st : MachineState) : Option (StepOutcome (BitVec 64) × StepObs) :=
  match elabSurfTerm φCtx t with
  | .ok ⟨.word64, .pub, _, _, _, e⟩ => e.evalPublic? φ .nil st
  | _ => none

theorem evalPublicSurfWord_noninterference (φCtx : PhiScope) (t : SurfTerm)
    (φ ψ : PhiEnv (phiCtxOf φCtx)) (hp : PhiPubEq φ ψ) (st : MachineState) :
    evalPublicSurfWord? φCtx t φ st = evalPublicSurfWord? φCtx t ψ st := by
  unfold evalPublicSurfWord?
  cases h : elabSurfTerm φCtx t with
  | error _ => rfl
  | ok r =>
    rcases r with ⟨ty, sec, p, q, pq, e⟩
    cases ty <;> cases sec <;> try rfl
    exact (elabSurfTerm_public_eval h φ st).trans
      ((congrArg some (evalSem_isIfcSafe_pub_noninterference e
        (elabSurfTerm_ifc h rfl) φ ψ hp .nil .nil trivial st)).trans
          (elabSurfTerm_public_eval h ψ st).symm)

theorem evalPublicSurfWord_store_load (st : MachineState) :
    let ctx : PhiScope := [("secret",.word64,.hid)]
    let φ : PhiEnv (phiCtxOf ctx) := .cons (42#64) .nil
    let source (v : SurfExpr) := SurfTerm.capStore 7 7 (.litCap 1 7 3) (.litAddr 4096) v 8
      (.capLoad 7 7 (.litCap 1 7 1) (.litAddr 4096) 8 "x" .lin (.ret (.var "x")))
    let s := { st with meter := 2 }
    evalPublicSurfWord? ctx (source (.var "secret")) φ s = none ∧
      (match evalPublicSurfWord? ctx (source (.litWord64 37)) φ s with
       | some (.ok x after, _) => x = 37#64 ∧ after.meter = 0
       | _ => False) :=
  ⟨rfl, rfl, rfl⟩


end Aurora.Surface.Core
