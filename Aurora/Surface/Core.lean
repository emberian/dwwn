module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Core.Syntax
public import Aurora.Core.ABTAndCAM

/-!
# `Aurora.Surface.Core` — Verified Named-Variable Polarized Adjoint Surface Elaborator Core

Mechanizes the total named-to-de-Bruijn `(Φ ; Δ)` scope, `SecrecyLabel` (`pub ⊑ hid`),
`tyAllowsGrade` exact-once enforcement, and `SkewRig` `SplitCtx` usage-checking surface elaborator
(`0` `Lean.*` imports, `0 sorry`, `0 partial`, `0 Classical.choice` in `Type`):

1. **Named-Variable Polarized Adjoint ASTs (`SurfTy`, `SurfExpr`, `SurfTerm`)**:
   - Multi-sorted types including `.downPos` committed cells and `.coCut` exact-once parked half-cuts;
   - Named variables, `.uniq` exclusive consumption (`consumeUniq`), 64-bit word/bitwise ops,
     multi-regime ring arithmetic (`gf2_64`, `gf2_192`, `fp61`), and committed cell reads (`readCell`);
   - Polarized terms: `ret`, `letPhi`, `letNeed`, `shiftCommit`, `ifMux`, hardware-faithful
     capability-checked memory ops (`capLoad` / `capStore` emitting real `specCapCheck` +
     `memLoad`/`memStore` with `expectedBank`, `space`, `ByteWidth`, and live `addrExpr`), and
     asynchronous subtractive half-cuts (`parkCut` / `fillCut`).
2. **Intrinsic `SplitCtx`, `tyAllowsGrade`, & Information-Flow Elaborator (`elabSurfTerm`)**:
   Supports both closed (`Φ = []`) and open ambient `Φ` parameter scopes, statically enforcing:
   - `.zero` / `.bot` runtime binding rejection (`elabSurfTerm_zero_grade_rejected`),
   - `.hid → .pub` secrecy noninterference (`elabSurfTerm_hid_to_pub_rejected`),
   - `linExact` non-droppability & non-duplication (`elabSurfTerm_linExact_enforced`),
   - `.coCut` exact-once `tyAllowsGrade` rejection of `.omega` (`elabSurfTerm_coCut_forbids_omega`),
   - `.uniq` exclusive double-consume rejection (`elabSurfTerm_uniq_double_consume_rejected`),
   - live `capStore`/`capLoad` `MemAccess` trace & `evalSem` / `costStaticCircuit` witnesses.
3. **Honest `AuroraCAM` Lowering (`elabSurfToCam`)**:
   - Deterministic 64-bit FNV-1a UTF-8 symbol hashing (`fnv1a64`, zero `name.length` collisions);
   - Regime-faithful finite-field lowering (`gf2_64` add/sub → `Prim64 (.bin .bitXor)`, and
     domain-tagged `Const` algebraic operators for `gf2_64` mul, `gf2_192`, and `fp61`, never
     aliasing finite-field operations onto wrapping `UInt64` integer addition/multiplication).
-/

public section

namespace Aurora.Surface.Core

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Core.ABT

/-! ## 1. Named-Variable Polarized Adjoint Surface ASTs -/

/-- Human-readable surface types mapping into `Aurora.Core.Syntax.Ty stdAlgSig`. -/
inductive SurfTy where
  | unit
  | bool
  | word64
  | addr
  | cap
  | gf2_64
  | gf2_192
  | fp61
  | prod    (a b : SurfTy)
  | downPos (a : SurfTy)
  | coCut   (posA negB : SurfTy)
  deriving DecidableEq, Repr, Inhabited

namespace SurfTy

/-- Lower a surface type to its core multi-sorted `Syntax.Ty stdAlgSig`. -/
@[expose] def toCore : SurfTy → Ty stdAlgSig
  | .unit         => .unit
  | .bool         => .bool
  | .word64       => .word 64
  | .addr         => .addr
  | .cap          => .cap
  | .gf2_64       => .alg .gf2_64
  | .gf2_192      => .alg .gf2_192
  | .fp61         => .alg .fp61
  | .prod a b     => .prod a.toCore b.toCore
  | .downPos a    => .downPos a.toCore
  | .coCut a b    => .coCut a.toCore b.toCore

end SurfTy

/-- Named-variable surface expressions. -/
inductive SurfExpr where
  | litUnit
  | litBool     (b : Bool)
  | litWord64   (v : UInt64)
  | litAddr     (a : UInt64)
  | litCap      (nodeId bankId : Nat) (rights : UInt8)
  | litGf64     (v : UInt64)
  | litGf192    (c0 c1 c2 : UInt64)
  | litFp61     (n : Nat)
  | var         (name : String)
  | consumeUniq (name : String)
  | xor64       (a b : SurfExpr)
  | and64       (a b : SurfExpr)
  | add64       (a b : SurfExpr)
  | sub64       (a b : SurfExpr)
  | mul64       (a b : SurfExpr)
  | ult64       (a b : SurfExpr)
  | ringAdd     (a b : SurfExpr)
  | ringSub     (a b : SurfExpr)
  | ringMul     (a b : SurfExpr)
  | ringScale   (coeff : Nat) (e : SurfExpr)
  | pair        (a b : SurfExpr)
  | readCell    (name : String)
  deriving DecidableEq, Repr, Inhabited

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
  deriving DecidableEq, Repr, Inhabited

/-! ## 2. Context Subsumption (`SubCtx`) & `SkewRig` Demand Splitting Infrastructure -/

/-- Named ambient persistent scope `Φ`. -/
abbrev PhiScope := List (String × SurfTy × SecrecyLabel)

/-- Named substructural graded scope `Δ`. -/
abbrev DeltaScope := List (String × SurfTy × FIPGrade × SecrecyLabel)

/-- Erase surface names from `PhiScope` to obtain core `Φ`. -/
@[expose] def phiCtxOf (φs : PhiScope) : List (Ty stdAlgSig × SecrecyLabel) :=
  φs.map fun (_, t, s) => (t.toCore, s)

/-- Build a core `Δ` from `DeltaScope` with explicit per-slot demand grades (zero-padded). -/
@[expose] def withDemands : DeltaScope → List FIPGrade → List (BindEntry stdAlgSig)
  | [], _ => []
  | (_, t, _, s) :: rest, [] => ⟨t.toCore, .zero, s⟩ :: withDemands rest []
  | (_, t, _, s) :: rest, g :: gs => ⟨t.toCore, g, s⟩ :: withDemands rest gs

theorem gradeSub_trans {a b c : FIPGrade}
    (h1 : FIPGrade.SubFIP a b) (h2 : FIPGrade.SubFIP b c) : FIPGrade.SubFIP a c := by
  revert h1 h2
  cases a <;> cases b <;> cases c <;> decide

theorem grade_add_zero_right (g : FIPGrade) : g.add .zero = g := by
  cases g <;> rfl

theorem sec_le_join_left (a b : SecrecyLabel) : a.le (a.join b) = true := by
  cases a <;> cases b <;> rfl

theorem sec_le_join_right (a b : SecrecyLabel) : b.le (a.join b) = true := by
  cases a <;> cases b <;> rfl

/-- Map byte-width integer `{1, 2, 4, 8}` to exact `Syntax.ByteWidth`. -/
@[expose] def parseByteWidth : Nat → Except String ByteWidth
  | 1 => .ok .b1
  | 2 => .ok .b2
  | 4 => .ok .b4
  | 8 => .ok .b8
  | w => .error s!"invalid memory byteWidth {w}: expected 1, 2, 4, or 8"

/-- Pointwise `SubFIP` context subsumption `Δ₁ ⊑ Δ₂`. -/
inductive SubCtx {Sig : AlgSig} : List (BindEntry Sig) → List (BindEntry Sig) → Type where
  | nil : SubCtx [] []
  | cons {ty : Ty Sig} {g₁ g₂ : FIPGrade} {sec : SecrecyLabel}
      {Δ₁ Δ₂ : List (BindEntry Sig)}
      (hSub : FIPGrade.SubFIP g₁ g₂)
      (rest : SubCtx Δ₁ Δ₂) :
      SubCtx (⟨ty, g₁, sec⟩ :: Δ₁) (⟨ty, g₂, sec⟩ :: Δ₂)

@[expose] def subCtxRefl {Sig : AlgSig} : (Δ : List (BindEntry Sig)) → SubCtx Δ Δ
  | [] => .nil
  | ⟨_, g, _⟩ :: rest => .cons (FIPGrade.sub_refl g) (subCtxRefl rest)

@[expose] def subCtxUnused {Sig : AlgSig} :
    {Δ₁ Δ₂ : List (BindEntry Sig)} → SubCtx Δ₁ Δ₂ → UnusedCtx Δ₁ → UnusedCtx Δ₂
  | _, _, .nil, .nil => .nil
  | _, _, .cons hSub rest, .cons hZ uRest =>
    .cons (gradeSub_trans hZ hSub) (subCtxUnused rest uRest)

@[expose] def subCtxDeltaVar {Sig : AlgSig} {ty : Ty Sig} {sec : SecrecyLabel} :
    {Δ₁ Δ₂ : List (BindEntry Sig)} → SubCtx Δ₁ Δ₂ → DeltaVar Δ₁ ty sec → DeltaVar Δ₂ ty sec
  | _, _, .cons hSub rest, .here hLin hSec uRest =>
    .here (gradeSub_trans hLin hSub) hSec (subCtxUnused rest uRest)
  | _, _, .cons hSub rest, .there hDrop vRest =>
    .there (gradeSub_trans hDrop hSub) (subCtxDeltaVar rest vRest)

@[expose] def subCtxSplit {Sig : AlgSig} {ΔL ΔR : List (BindEntry Sig)} :
    {Δ₁ Δ₂ : List (BindEntry Sig)} → SubCtx Δ₁ Δ₂ → SplitCtx ΔL ΔR Δ₁ → SplitCtx ΔL ΔR Δ₂
  | _, _, .nil, .nil => .nil
  | _, _, .cons hSub rest, .cons hNb hS spRest =>
    .cons hNb (gradeSub_trans hS hSub) (subCtxSplit rest spRest)

@[expose] def subCtxExpr {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {ty : Ty Sig} {sec : SecrecyLabel} :
    {Δ₁ Δ₂ : List (BindEntry Sig)} → SubCtx Δ₁ Δ₂ →
    Expr Sig Φ Δ₁ ty sec → Expr Sig Φ Δ₂ ty sec
  | _, _, hSub, .litUnit u => .litUnit (subCtxUnused hSub u)
  | _, _, hSub, .litBool b u => .litBool b (subCtxUnused hSub u)
  | _, _, hSub, .litWord v u => .litWord v (subCtxUnused hSub u)
  | _, _, hSub, .litAddr a u => .litAddr a (subCtxUnused hSub u)
  | _, _, hSub, .litCap c u => .litCap c (subCtxUnused hSub u)
  | _, _, hSub, .litAlg r x u => .litAlg r x (subCtxUnused hSub u)
  | _, _, hSub, .phiVar v u => .phiVar v (subCtxUnused hSub u)
  | _, _, hSub, .deltaVar v => .deltaVar (subCtxDeltaVar hSub v)
  | _, _, hSub, .weakenSec hLe e => .weakenSec hLe (subCtxExpr hSub e)
  | _, _, hSub, .bvBin op sp a b => .bvBin op (subCtxSplit hSub sp) a b
  | _, _, hSub, .bvUlt sp a b => .bvUlt (subCtxSplit hSub sp) a b
  | _, _, hSub, .wordToAddr e => .wordToAddr (subCtxExpr hSub e)
  | _, _, hSub, .addrOffset off e => .addrOffset off (subCtxExpr hSub e)
  | _, _, hSub, .algNeg e => .algNeg (subCtxExpr hSub e)
  | _, _, hSub, .algScale k e => .algScale k (subCtxExpr hSub e)
  | _, _, hSub, .algBin op sp a b => .algBin op (subCtxSplit hSub sp) a b
  | _, _, hSub, .pair sp a b => .pair (subCtxSplit hSub sp) a b
  | _, _, hSub, .inl e => .inl (subCtxExpr hSub e)
  | _, _, hSub, .inr e => .inr (subCtxExpr hSub e)
  | _, _, hSub, .readCommitted e => .readCommitted (subCtxExpr hSub e)
  | _, _, hSub, .virtLift deg e => .virtLift deg (subCtxExpr hSub e)
  | _, _, hSub, .virtPullbackLin w e => .virtPullbackLin w (subCtxExpr hSub e)
  | _, _, hSub, .virtAdd sp u v => .virtAdd (subCtxSplit hSub sp) u v
  | _, _, hSub, .virtMul sp u v => .virtMul (subCtxSplit hSub sp) u v
  | _, _, hSub, .forceVirt e => .forceVirt (subCtxExpr hSub e)

@[expose] def subCtxTerm {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {pIn pOut : Nat} {ty : Ty Sig} {sec : SecrecyLabel} :
    {Δ₁ Δ₂ : List (BindEntry Sig)} → SubCtx Δ₁ Δ₂ →
    Term Sig Φ Δ₁ pIn pOut ty sec → Term Sig Φ Δ₂ pIn pOut ty sec
  | _, _, hSub, .ret hPh e => .ret hPh (subCtxExpr hSub e)
  | _, _, hSub, .letNeed g hg sp rhs body => .letNeed g hg (subCtxSplit hSub sp) rhs body
  | _, _, hSub, .letPhi sp rhs body => .letPhi (subCtxSplit hSub sp) rhs body
  | _, _, hSub, .letPair g₁ g₂ hg₁ hg₂ sp scrut body =>
    .letPair g₁ g₂ hg₁ hg₂ (subCtxSplit hSub sp) scrut body
  | _, _, hSub, .shiftCommit hld tag g hg sp rhs body =>
    .shiftCommit hld tag g hg (subCtxSplit hSub sp) rhs body
  | _, _, hSub, .squeezeChallenge r hAdv dec body =>
    .squeezeChallenge r hAdv dec (subCtxTerm hSub body)
  | _, _, hSub, .readReg r g hg body =>
    .readReg r g hg (subCtxTerm (.cons (FIPGrade.sub_refl g) hSub) body)
  | _, _, hSub, .readPc g hg body =>
    .readPc g hg (subCtxTerm (.cons (FIPGrade.sub_refl g) hSub) body)
  | _, _, hSub, .memLoad spc w g hg sp addr body =>
    .memLoad spc w g hg (subCtxSplit hSub sp) addr body
  | _, _, hSub, .memStore spc w spAV spR addr val body =>
    .memStore spc w spAV (subCtxSplit hSub spR) addr val body
  | _, _, hSub, .specCapCheck bank req sp cap onPass =>
    .specCapCheck bank req (subCtxSplit hSub sp) cap onPass
  | _, _, hSub, .parCommit spRP spR rws npc uPc body =>
    .parCommit spRP (subCtxSplit hSub spR) rws npc uPc body
  | _, _, hSub, .gammaMux sp cond tBr eBr =>
    .gammaMux (subCtxSplit hSub sp) cond tBr eBr
  | _, _, hSub, .thetaLoop fuel sp init step cont =>
    .thetaLoop fuel (subCtxSplit hSub sp) init step cont
  | _, _, hSub, .bridgeCut r₁ r₂ g₁ g₂ hg₁ hg₂ sp bits body =>
    .bridgeCut r₁ r₂ g₁ g₂ hg₁ hg₂ (subCtxSplit hSub sp) bits body
  | _, _, hSub, .parkCut sIdx gen dTag negD expP dWs hPh posW =>
    .parkCut sIdx gen dTag negD expP dWs hPh (subCtxExpr hSub posW)
  | _, _, hSub, .fillCut g₁ g₂ hg₁ hg₂ sp₁ sp₂ half plug body =>
    .fillCut g₁ g₂ hg₁ hg₂ (subCtxSplit hSub sp₁) sp₂ half plug body

/-- Lift secrecy of a surface-generated core `Term` along `s₁ ⊑ s₂`. -/
@[expose] def weakenTermSec {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {ty : Ty Sig} {s₁ s₂ : SecrecyLabel}
    (hLe : s₁.le s₂ = true) :
    Term Sig Φ Δ pIn pOut ty s₁ → Option (Term Sig Φ Δ pIn pOut ty s₂)
  | .ret hPh e => some (.ret hPh (.weakenSec hLe e))
  | .letNeed g hg sp rhs body =>
    (weakenTermSec hLe body).map (.letNeed g hg sp rhs)
  | .letPhi sp rhs body =>
    (weakenTermSec hLe body).map (.letPhi sp rhs)
  | .letPair g₁ g₂ hg₁ hg₂ sp scrut body =>
    (weakenTermSec hLe body).map (.letPair g₁ g₂ hg₁ hg₂ sp scrut)
  | .shiftCommit hld tag g hg sp rhs body =>
    (weakenTermSec hLe body).map (.shiftCommit hld tag g hg sp rhs)
  | .memLoad spc w g hg sp addr body =>
    (weakenTermSec hLe body).map (.memLoad spc w g hg sp addr)
  | .memStore spc w spAV spR addr val body =>
    (weakenTermSec hLe body).map (.memStore spc w spAV spR addr val)
  | .specCapCheck bank req sp cap onPass =>
    (weakenTermSec hLe onPass).map (.specCapCheck bank req sp cap)
  | .gammaMux sp cond tBr eBr =>
    match weakenTermSec hLe tBr, weakenTermSec hLe eBr with
    | some t', some e' => some (.gammaMux sp cond t' e')
    | _, _ => none
  | .parkCut sIdx gen dTag negD expP dWs hPh posW =>
    some (.parkCut sIdx gen dTag negD expP dWs hPh (.weakenSec hLe posW))
  | .squeezeChallenge _ _ _ _ | .readReg _ _ _ _ | .readPc _ _ _
  | .parCommit _ _ _ _ _ _ | .thetaLoop _ _ _ _ _
  | .bridgeCut _ _ _ _ _ _ _ _ _ | .fillCut _ _ _ _ _ _ _ _ _ => none

@[expose] def unusedEmptyDemands : (δs : DeltaScope) → UnusedCtx (withDemands δs [])
  | [] => .nil
  | _ :: rest => .cons rfl (unusedEmptyDemands rest)

@[expose] def addDemands : List FIPGrade → List FIPGrade → List FIPGrade
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => x.add y :: addDemands xs ys

theorem addDemands_nil_right (xs : List FIPGrade) : addDemands xs [] = xs := by
  cases xs <;> rfl

/-- Exposed Boolean check for `.bot` (reduces by `rfl` across module boundaries). -/
@[expose] def gradeIsBot : FIPGrade → Bool
  | .bot => true
  | .zero | .uniq | .lin | .linExact | .omega => false

theorem grade_ne_bot_of_isBot_false {g : FIPGrade} (h : gradeIsBot g = false) : g ≠ .bot := by
  cases g <;> cases h <;> decide

/-- Exposed Boolean check for runtime-live grades (`≠ .zero ∧ ≠ .bot`). -/
@[expose] def gradeIsLive : FIPGrade → Bool
  | .zero | .bot => false
  | .uniq | .lin | .linExact | .omega => true

theorem grade_live_ne {g : FIPGrade} (h : gradeIsLive g = true) : g ≠ .zero ∧ g ≠ .bot := by
  cases g <;> cases h <;> decide

/-- Exposed structural equality on `SurfTy` (reduces by `rfl` across module boundaries). -/
@[expose] def surfTyEq : SurfTy → SurfTy → Bool
  | .unit, .unit => true
  | .bool, .bool => true
  | .word64, .word64 => true
  | .addr, .addr => true
  | .cap, .cap => true
  | .gf2_64, .gf2_64 => true
  | .gf2_192, .gf2_192 => true
  | .fp61, .fp61 => true
  | .prod a₁ b₁, .prod a₂ b₂ => surfTyEq a₁ a₂ && surfTyEq b₁ b₂
  | .downPos a₁, .downPos a₂ => surfTyEq a₁ a₂
  | .coCut a₁ b₁, .coCut a₂ b₂ => surfTyEq a₁ a₂ && surfTyEq b₁ b₂
  | _, _ => false

theorem eq_of_surfTyEq : {a b : SurfTy} → surfTyEq a b = true → a = b
  | .unit, .unit, _ => rfl
  | .bool, .bool, _ => rfl
  | .word64, .word64, _ => rfl
  | .addr, .addr, _ => rfl
  | .cap, .cap, _ => rfl
  | .gf2_64, .gf2_64, _ => rfl
  | .gf2_192, .gf2_192, _ => rfl
  | .fp61, .fp61, _ => rfl
  | .prod a₁ b₁, .prod a₂ b₂, h => by
    simp only [surfTyEq, Bool.and_eq_true] at h
    rw [eq_of_surfTyEq h.1, eq_of_surfTyEq h.2]
  | .downPos a₁, .downPos a₂, h =>
    congrArg SurfTy.downPos (eq_of_surfTyEq h)
  | .coCut a₁ b₁, .coCut a₂ b₂, h => by
    simp only [surfTyEq, Bool.and_eq_true] at h
    rw [eq_of_surfTyEq h.1, eq_of_surfTyEq h.2]
  | .unit, .bool, h | .unit, .word64, h | .unit, .addr, h | .unit, .cap, h
  | .unit, .gf2_64, h | .unit, .gf2_192, h | .unit, .fp61, h
  | .unit, .prod _ _, h | .unit, .downPos _, h | .unit, .coCut _ _, h
  | .bool, .unit, h | .bool, .word64, h | .bool, .addr, h | .bool, .cap, h
  | .bool, .gf2_64, h | .bool, .gf2_192, h | .bool, .fp61, h
  | .bool, .prod _ _, h | .bool, .downPos _, h | .bool, .coCut _ _, h
  | .word64, .unit, h | .word64, .bool, h | .word64, .addr, h | .word64, .cap, h
  | .word64, .gf2_64, h | .word64, .gf2_192, h | .word64, .fp61, h
  | .word64, .prod _ _, h | .word64, .downPos _, h | .word64, .coCut _ _, h
  | .addr, .unit, h | .addr, .bool, h | .addr, .word64, h | .addr, .cap, h
  | .addr, .gf2_64, h | .addr, .gf2_192, h | .addr, .fp61, h
  | .addr, .prod _ _, h | .addr, .downPos _, h | .addr, .coCut _ _, h
  | .cap, .unit, h | .cap, .bool, h | .cap, .word64, h | .cap, .addr, h
  | .cap, .gf2_64, h | .cap, .gf2_192, h | .cap, .fp61, h
  | .cap, .prod _ _, h | .cap, .downPos _, h | .cap, .coCut _ _, h
  | .gf2_64, .unit, h | .gf2_64, .bool, h | .gf2_64, .word64, h | .gf2_64, .addr, h
  | .gf2_64, .cap, h | .gf2_64, .gf2_192, h | .gf2_64, .fp61, h
  | .gf2_64, .prod _ _, h | .gf2_64, .downPos _, h | .gf2_64, .coCut _ _, h
  | .gf2_192, .unit, h | .gf2_192, .bool, h | .gf2_192, .word64, h | .gf2_192, .addr, h
  | .gf2_192, .cap, h | .gf2_192, .gf2_64, h | .gf2_192, .fp61, h
  | .gf2_192, .prod _ _, h | .gf2_192, .downPos _, h | .gf2_192, .coCut _ _, h
  | .fp61, .unit, h | .fp61, .bool, h | .fp61, .word64, h | .fp61, .addr, h
  | .fp61, .cap, h | .fp61, .gf2_64, h | .fp61, .gf2_192, h
  | .fp61, .prod _ _, h | .fp61, .downPos _, h | .fp61, .coCut _ _, h
  | .prod _ _, .unit, h | .prod _ _, .bool, h | .prod _ _, .word64, h | .prod _ _, .addr, h
  | .prod _ _, .cap, h | .prod _ _, .gf2_64, h | .prod _ _, .gf2_192, h | .prod _ _, .fp61, h
  | .prod _ _, .downPos _, h | .prod _ _, .coCut _ _, h
  | .downPos _, .unit, h | .downPos _, .bool, h | .downPos _, .word64, h | .downPos _, .addr, h
  | .downPos _, .cap, h | .downPos _, .gf2_64, h | .downPos _, .gf2_192, h | .downPos _, .fp61, h
  | .downPos _, .prod _ _, h | .downPos _, .coCut _ _, h
  | .coCut _ _, .unit, h | .coCut _ _, .bool, h | .coCut _ _, .word64, h | .coCut _ _, .addr, h
  | .coCut _ _, .cap, h | .coCut _ _, .gf2_64, h | .coCut _ _, .gf2_192, h | .coCut _ _, .fp61, h
  | .coCut _ _, .prod _ _, h | .coCut _ _, .downPos _, h => by cases h

@[expose] def buildSplitCtx :
    (δs : DeltaScope) → (d₁ d₂ : List FIPGrade) →
    Except String (SplitCtx (withDemands δs d₁) (withDemands δs d₂) (withDemands δs (addDemands d₁ d₂)))
  | [], _, _ => .ok .nil
  | (_, _, _, _) :: rest, [], [] =>
    match buildSplitCtx rest [] [] with
    | .error e => .error e
    | .ok spRest => .ok (.cons (by decide) (FIPGrade.sub_refl .zero) spRest)
  | (name, _, _, _) :: rest, [], g₂ :: r₂ =>
    match h : gradeIsBot g₂ with
    | true => .error s!"ill-moded resource demand (.bot) on '{name}'"
    | false =>
      match buildSplitCtx rest [] r₂ with
      | .error e => .error e
      | .ok spRest => .ok (.cons (grade_ne_bot_of_isBot_false h) (FIPGrade.sub_refl g₂) spRest)
  | (name, ty, _, sec) :: rest, g₁ :: r₁, [] =>
    match h : gradeIsBot g₁ with
    | true => .error s!"ill-moded resource demand (.bot) on '{name}'"
    | false =>
      match buildSplitCtx rest r₁ [] with
      | .error e => .error e
      | .ok spRest =>
        have hNb : g₁.add .zero ≠ .bot := by
          rw [grade_add_zero_right]; exact grade_ne_bot_of_isBot_false h
        have hSub : FIPGrade.SubFIP (g₁.add .zero) g₁ := by
          rw [grade_add_zero_right]; exact FIPGrade.sub_refl g₁
        have spCast : SplitCtx (withDemands rest r₁) (withDemands rest []) (withDemands rest r₁) := by
          simpa only [addDemands_nil_right] using spRest
        .ok (@SplitCtx.cons _ ty.toCore g₁ .zero g₁ sec _ _ _ hNb hSub spCast)
  | (name, _, _, _) :: rest, g₁ :: r₁, g₂ :: r₂ =>
    match h : gradeIsBot (g₁.add g₂) with
    | true => .error s!"resource conflict combining demands {repr g₁} and {repr g₂} on '{name}'"
    | false =>
      match buildSplitCtx rest r₁ r₂ with
      | .error e => .error e
      | .ok spRest => .ok (.cons (grade_ne_bot_of_isBot_false h) (FIPGrade.sub_refl (g₁.add g₂)) spRest)

/-- Least upper bound of two `FIPGrade` demands in `SubFIP` (used to join `ifMux` branches). -/
@[expose] def gradeJoin (a b : FIPGrade) : FIPGrade :=
  match a, b with
  | .bot, _ | _, .bot => .bot
  | .uniq, _ | _, .uniq => .uniq
  | .zero, .zero => .zero
  | .zero, .omega | .omega, .zero | .omega, .omega => .omega
  | .zero, .lin | .lin, .zero => .omega
  | .lin, .lin => .lin
  | .lin, .omega | .omega, .lin => .omega
  | .lin, .linExact | .linExact, .lin | .linExact, .linExact => .linExact
  | .zero, .linExact | .linExact, .zero | .omega, .linExact | .linExact, .omega => .uniq

theorem gradeJoin_sub_left {a b : FIPGrade} (ha : a ≠ .bot) (hb : b ≠ .bot) :
    FIPGrade.SubFIP a (gradeJoin a b) := by
  revert ha hb; cases a <;> cases b <;> decide

theorem gradeJoin_sub_right {a b : FIPGrade} (ha : a ≠ .bot) (hb : b ≠ .bot) :
    FIPGrade.SubFIP b (gradeJoin a b) := by
  revert ha hb; cases a <;> cases b <;> decide

@[expose] def joinDemandsFor : DeltaScope → List FIPGrade → List FIPGrade → List FIPGrade
  | [], _, _ => []
  | _ :: rest, d₁, d₂ =>
    gradeJoin (d₁.headD .zero) (d₂.headD .zero) :: joinDemandsFor rest d₁.tail d₂.tail

/-- Pair of `SubCtx` witnesses lifting two branch demand contexts into their pointwise join. -/
structure JoinSubCtxPair (δs : DeltaScope) (d₁ d₂ : List FIPGrade) where
  subL : SubCtx (withDemands δs d₁) (withDemands δs (joinDemandsFor δs d₁ d₂))
  subR : SubCtx (withDemands δs d₂) (withDemands δs (joinDemandsFor δs d₁ d₂))

@[expose] def buildJoinSubCtxs :
    (δs : DeltaScope) → (d₁ d₂ : List FIPGrade) → Except String (JoinSubCtxPair δs d₁ d₂)
  | [], _, _ => .ok ⟨.nil, .nil⟩
  | (name, ty, _, sec) :: rest, d₁, d₂ =>
    let g₁ := d₁.headD .zero
    let g₂ := d₂.headD .zero
    match h1 : gradeIsBot g₁ with
    | true => .error s!"ill-moded branch demand (.bot) on '{name}'"
    | false =>
      match h2 : gradeIsBot g₂ with
      | true => .error s!"ill-moded branch demand (.bot) on '{name}'"
      | false =>
        match buildJoinSubCtxs rest d₁.tail d₂.tail with
        | .error e => .error e
        | .ok p =>
          let subL' : SubCtx (⟨ty.toCore, g₁, sec⟩ :: withDemands rest d₁.tail)
              (⟨ty.toCore, gradeJoin g₁ g₂, sec⟩ :: withDemands rest (joinDemandsFor rest d₁.tail d₂.tail)) :=
            .cons (gradeJoin_sub_left (grade_ne_bot_of_isBot_false h1) (grade_ne_bot_of_isBot_false h2)) p.subL
          let subR' : SubCtx (⟨ty.toCore, g₂, sec⟩ :: withDemands rest d₂.tail)
              (⟨ty.toCore, gradeJoin g₁ g₂, sec⟩ :: withDemands rest (joinDemandsFor rest d₁.tail d₂.tail)) :=
            .cons (gradeJoin_sub_right (grade_ne_bot_of_isBot_false h1) (grade_ne_bot_of_isBot_false h2)) p.subR
          .ok { subL := by cases d₁ <;> exact subL'
                subR := by cases d₂ <;> exact subR' }

/-! ## 3. Named-to-de-Bruijn Scope, `tyAllowsGrade`, Secrecy, & `SplitCtx` Elaborator -/

/-- Elaborated expression result with exact substructural demand vector on `δs`. -/
structure ElabExprRes (φs : PhiScope) (δs : DeltaScope) where
  ty      : SurfTy
  sec     : SecrecyLabel
  demands : List FIPGrade
  expr    : Expr stdAlgSig (phiCtxOf φs) (withDemands δs demands) ty.toCore sec

/-- Elaborated term result with exact substructural demand vector on `δs`. -/
structure ElabTermRes (φs : PhiScope) (δs : DeltaScope) where
  ty      : SurfTy
  sec     : SecrecyLabel
  demands : List FIPGrade
  term    : Term stdAlgSig (phiCtxOf φs) (withDemands δs demands) 0 0 ty.toCore sec

/-- Top-level closed-`Δ` elaborated surface term packaging a real
`Aurora.Core.Syntax.Term Syntax.stdAlgSig Φ [] 0 0 ty.toCore sec`. -/
structure ElaboratedTerm (Φ : List (Ty stdAlgSig × SecrecyLabel)) where
  ty   : SurfTy
  sec  : SecrecyLabel
  term : Term stdAlgSig Φ [] 0 0 ty.toCore sec

/-- Proof-carrying extractor used by the `aurora%` elaborator to expose the concrete typed
`Syntax.Term` directly to Lean's kernel (`0 sorry`, `0 axiom`, `0 Classical.choice`). -/
@[expose] def extractElabTerm {Φ : List (Ty stdAlgSig × SecrecyLabel)}
    (res : Except String (ElaboratedTerm Φ))
    (ty : SurfTy) (sec : SecrecyLabel)
    (hOk : match res with
           | .ok r => r.ty = ty ∧ r.sec = sec
           | .error _ => False) :
    Term stdAlgSig Φ [] 0 0 ty.toCore sec :=
  match res, hOk with
  | .ok r, ⟨hTy, hSec⟩ => hTy ▸ hSec ▸ r.term

/-- Lookup a named variable in `Φ` (persistent ambient scope). -/
@[expose] def lookupPhiScope (name : String) :
    (φs : PhiScope) → Option (Σ ty : SurfTy, Σ sec : SecrecyLabel, PhiVar (phiCtxOf φs) ty.toCore sec)
  | [] => none
  | (n, ty, sec) :: rest =>
    if n == name then
      some ⟨ty, sec, .here (SecrecyLabel.le_refl sec)⟩
    else
      match lookupPhiScope name rest with
      | none => none
      | some ⟨ty', sec', v⟩ => some ⟨ty', sec', .there v⟩

/-- Lookup a named variable in `Δ` (substructural scope) at requested demand grade `reqDemand`
(`.lin` for normal reads, `.uniq` for exclusive in-place consumption). -/
@[expose] def lookupDeltaScope (name : String) (reqDemand : FIPGrade)
    (hLinReq : FIPGrade.SubFIP .lin reqDemand) :
    (δs : DeltaScope) →
    Except String (Option (Σ ty : SurfTy, Σ sec : SecrecyLabel, Σ ds : List FIPGrade,
      DeltaVar (withDemands δs ds) ty.toCore sec))
  | [] => .ok none
  | (n, ty, supplyGrade, sec) :: rest =>
    if n == name then
      if !(gradeIsLive supplyGrade) then
        .error s!"cannot read erased/ill-moded binding '{name}' of grade {repr supplyGrade}"
      else if !(FIPGrade.subB reqDemand supplyGrade) then
        .error s!"exclusive demand {repr reqDemand} on '{name}' cannot be satisfied by supply {repr supplyGrade}"
      else
        .ok (some ⟨ty, sec, [reqDemand],
          .here hLinReq (SecrecyLabel.le_refl sec) (unusedEmptyDemands rest)⟩)
    else do
      match ← lookupDeltaScope name reqDemand hLinReq rest with
      | none => .ok none
      | some ⟨ty', sec', ds, v⟩ =>
        .ok (some ⟨ty', sec', .zero :: ds, .there rfl v⟩)

/-- Elaborate a named variable lookup against `(φs, δs)`. -/
@[expose] def elabSurfVar (φs : PhiScope) (δs : DeltaScope) (name : String) :
    Except String (ElabExprRes φs δs) := do
  match ← lookupDeltaScope name .lin (FIPGrade.sub_refl .lin) δs with
  | some ⟨ty, sec, ds, dv⟩ =>
    .ok ⟨ty, sec, ds, .deltaVar dv⟩
  | none =>
    match lookupPhiScope name φs with
    | some ⟨ty, sec, pv⟩ =>
      .ok ⟨ty, sec, [], .phiVar pv (unusedEmptyDemands δs)⟩
    | none =>
      .error s!"unbound variable '{name}'"

/-- Elaborate a named-variable `SurfExpr` against `(φs, δs)`. -/
@[expose] def elabSurfExpr (φs : PhiScope) (δs : DeltaScope) :
    SurfExpr → Except String (ElabExprRes φs δs)
  | .litUnit =>
    .ok ⟨.unit, .pub, [], .litUnit (unusedEmptyDemands δs)⟩
  | .litBool b =>
    .ok ⟨.bool, .pub, [], .litBool b (unusedEmptyDemands δs)⟩
  | .litWord64 v =>
    .ok ⟨.word64, .pub, [], .litWord v.toBitVec (unusedEmptyDemands δs)⟩
  | .litAddr a =>
    .ok ⟨.addr, .pub, [], .litAddr a.toBitVec (unusedEmptyDemands δs)⟩
  | .litCap nodeId bankId rights =>
    .ok ⟨.cap, .pub, [], .litCap
      { nodeId := nodeId, bankId := bankId, rightsBits := rights, guardBits := 0, guardLen := 0 }
      (unusedEmptyDemands δs)⟩
  | .litGf64 v =>
    .ok ⟨.gf2_64, .pub, [], .litAlg StdRegime.gf2_64 (GF2_64.mk v.toBitVec) (unusedEmptyDemands δs)⟩
  | .litGf192 c0 c1 c2 =>
    .ok ⟨.gf2_192, .pub, [],
      .litAlg StdRegime.gf2_192
        (GF2_192.mk (GF2_64.mk c0.toBitVec) (GF2_64.mk c1.toBitVec) (GF2_64.mk c2.toBitVec))
      (unusedEmptyDemands δs)⟩
  | .litFp61 n =>
    .ok ⟨.fp61, .pub, [], .litAlg StdRegime.fp61 (Fp61.ofNat n) (unusedEmptyDemands δs)⟩
  | .var name => elabSurfVar φs δs name
  | .consumeUniq name => do
    match ← lookupDeltaScope name .uniq (by decide) δs with
    | some ⟨ty, sec, ds, dv⟩ =>
      .ok ⟨ty, sec, ds, .deltaVar dv⟩
    | none =>
      .error s!"consume_uniq '{name}' requires a .uniq-graded binding in Δ"
  | .readCell name => do
    let res ← elabSurfVar φs δs name
    match res with
    | ⟨.downPos inner, sec, ds, e⟩ =>
      .ok ⟨inner, sec, ds, .readCommitted e⟩
    | ⟨otherTy, _, _, _⟩ =>
      .error s!"read_cell expects committed cell type (downPos A) on '{name}', got {repr otherTy}"
  | .xor64 a b => do
    let ra ← elabSurfExpr φs δs a
    let rb ← elabSurfExpr φs δs b
    match ra, rb with
    | ⟨.word64, sa, da, ea⟩, ⟨.word64, sb, db, eb⟩ =>
      let sp ← buildSplitCtx δs da db
      .ok ⟨.word64, sa.join sb, addDemands da db,
        .bvBin .bitXor sp (.weakenSec (sec_le_join_left sa sb) ea)
                          (.weakenSec (sec_le_join_right sa sb) eb)⟩
    | ⟨ta, _, _, _⟩, ⟨tb, _, _, _⟩ =>
      .error s!"^64 expects (word64, word64), got ({repr ta}, {repr tb})"
  | .and64 a b => do
    let ra ← elabSurfExpr φs δs a
    let rb ← elabSurfExpr φs δs b
    match ra, rb with
    | ⟨.word64, sa, da, ea⟩, ⟨.word64, sb, db, eb⟩ =>
      let sp ← buildSplitCtx δs da db
      .ok ⟨.word64, sa.join sb, addDemands da db,
        .bvBin .bitAnd sp (.weakenSec (sec_le_join_left sa sb) ea)
                          (.weakenSec (sec_le_join_right sa sb) eb)⟩
    | ⟨ta, _, _, _⟩, ⟨tb, _, _, _⟩ =>
      .error s!"&64 expects (word64, word64), got ({repr ta}, {repr tb})"
  | .add64 a b => do
    let ra ← elabSurfExpr φs δs a
    let rb ← elabSurfExpr φs δs b
    match ra, rb with
    | ⟨.word64, sa, da, ea⟩, ⟨.word64, sb, db, eb⟩ =>
      let sp ← buildSplitCtx δs da db
      .ok ⟨.word64, sa.join sb, addDemands da db,
        .bvBin .add sp (.weakenSec (sec_le_join_left sa sb) ea)
                       (.weakenSec (sec_le_join_right sa sb) eb)⟩
    | ⟨ta, _, _, _⟩, ⟨tb, _, _, _⟩ =>
      .error s!"+64 expects (word64, word64), got ({repr ta}, {repr tb})"
  | .sub64 a b => do
    let ra ← elabSurfExpr φs δs a
    let rb ← elabSurfExpr φs δs b
    match ra, rb with
    | ⟨.word64, sa, da, ea⟩, ⟨.word64, sb, db, eb⟩ =>
      let sp ← buildSplitCtx δs da db
      .ok ⟨.word64, sa.join sb, addDemands da db,
        .bvBin .sub sp (.weakenSec (sec_le_join_left sa sb) ea)
                       (.weakenSec (sec_le_join_right sa sb) eb)⟩
    | ⟨ta, _, _, _⟩, ⟨tb, _, _, _⟩ =>
      .error s!"-64 expects (word64, word64), got ({repr ta}, {repr tb})"
  | .mul64 a b => do
    let ra ← elabSurfExpr φs δs a
    let rb ← elabSurfExpr φs δs b
    match ra, rb with
    | ⟨.word64, sa, da, ea⟩, ⟨.word64, sb, db, eb⟩ =>
      let sp ← buildSplitCtx δs da db
      .ok ⟨.word64, sa.join sb, addDemands da db,
        .bvBin .mul sp (.weakenSec (sec_le_join_left sa sb) ea)
                       (.weakenSec (sec_le_join_right sa sb) eb)⟩
    | ⟨ta, _, _, _⟩, ⟨tb, _, _, _⟩ =>
      .error s!"*64 expects (word64, word64), got ({repr ta}, {repr tb})"
  | .ult64 a b => do
    let ra ← elabSurfExpr φs δs a
    let rb ← elabSurfExpr φs δs b
    match ra, rb with
    | ⟨.word64, sa, da, ea⟩, ⟨.word64, sb, db, eb⟩ =>
      let sp ← buildSplitCtx δs da db
      .ok ⟨.bool, sa.join sb, addDemands da db,
        .bvUlt sp (.weakenSec (sec_le_join_left sa sb) ea)
                  (.weakenSec (sec_le_join_right sa sb) eb)⟩
    | ⟨ta, _, _, _⟩, ⟨tb, _, _, _⟩ =>
      .error s!"<64 expects (word64, word64), got ({repr ta}, {repr tb})"
  | .ringAdd a b => do
    let ra ← elabSurfExpr φs δs a
    let rb ← elabSurfExpr φs δs b
    match ra, rb with
    | ⟨.gf2_64, sa, da, ea⟩, ⟨.gf2_64, sb, db, eb⟩ =>
      let sp ← buildSplitCtx δs da db
      .ok ⟨.gf2_64, sa.join sb, addDemands da db,
        .algBin .add sp (.weakenSec (sec_le_join_left sa sb) ea)
                        (.weakenSec (sec_le_join_right sa sb) eb)⟩
    | ⟨.gf2_192, sa, da, ea⟩, ⟨.gf2_192, sb, db, eb⟩ =>
      let sp ← buildSplitCtx δs da db
      .ok ⟨.gf2_192, sa.join sb, addDemands da db,
        .algBin .add sp (.weakenSec (sec_le_join_left sa sb) ea)
                        (.weakenSec (sec_le_join_right sa sb) eb)⟩
    | ⟨.fp61, sa, da, ea⟩, ⟨.fp61, sb, db, eb⟩ =>
      let sp ← buildSplitCtx δs da db
      .ok ⟨.fp61, sa.join sb, addDemands da db,
        .algBin .add sp (.weakenSec (sec_le_join_left sa sb) ea)
                        (.weakenSec (sec_le_join_right sa sb) eb)⟩
    | ⟨ta, _, _, _⟩, ⟨tb, _, _, _⟩ =>
      .error s!"+r expects matching ring operands (gf2_64, gf2_192, or fp61), got ({repr ta}, {repr tb})"
  | .ringSub a b => do
    let ra ← elabSurfExpr φs δs a
    let rb ← elabSurfExpr φs δs b
    match ra, rb with
    | ⟨.gf2_64, sa, da, ea⟩, ⟨.gf2_64, sb, db, eb⟩ =>
      let sp ← buildSplitCtx δs da db
      .ok ⟨.gf2_64, sa.join sb, addDemands da db,
        .algBin .sub sp (.weakenSec (sec_le_join_left sa sb) ea)
                        (.weakenSec (sec_le_join_right sa sb) eb)⟩
    | ⟨.gf2_192, sa, da, ea⟩, ⟨.gf2_192, sb, db, eb⟩ =>
      let sp ← buildSplitCtx δs da db
      .ok ⟨.gf2_192, sa.join sb, addDemands da db,
        .algBin .sub sp (.weakenSec (sec_le_join_left sa sb) ea)
                        (.weakenSec (sec_le_join_right sa sb) eb)⟩
    | ⟨.fp61, sa, da, ea⟩, ⟨.fp61, sb, db, eb⟩ =>
      let sp ← buildSplitCtx δs da db
      .ok ⟨.fp61, sa.join sb, addDemands da db,
        .algBin .sub sp (.weakenSec (sec_le_join_left sa sb) ea)
                        (.weakenSec (sec_le_join_right sa sb) eb)⟩
    | ⟨ta, _, _, _⟩, ⟨tb, _, _, _⟩ =>
      .error s!"-r expects matching ring operands (gf2_64, gf2_192, or fp61), got ({repr ta}, {repr tb})"
  | .ringMul a b => do
    let ra ← elabSurfExpr φs δs a
    let rb ← elabSurfExpr φs δs b
    match ra, rb with
    | ⟨.gf2_64, sa, da, ea⟩, ⟨.gf2_64, sb, db, eb⟩ =>
      let sp ← buildSplitCtx δs da db
      .ok ⟨.gf2_64, sa.join sb, addDemands da db,
        .algBin .mul sp (.weakenSec (sec_le_join_left sa sb) ea)
                        (.weakenSec (sec_le_join_right sa sb) eb)⟩
    | ⟨.gf2_192, sa, da, ea⟩, ⟨.gf2_192, sb, db, eb⟩ =>
      let sp ← buildSplitCtx δs da db
      .ok ⟨.gf2_192, sa.join sb, addDemands da db,
        .algBin .mul sp (.weakenSec (sec_le_join_left sa sb) ea)
                        (.weakenSec (sec_le_join_right sa sb) eb)⟩
    | ⟨.fp61, sa, da, ea⟩, ⟨.fp61, sb, db, eb⟩ =>
      let sp ← buildSplitCtx δs da db
      .ok ⟨.fp61, sa.join sb, addDemands da db,
        .algBin .mul sp (.weakenSec (sec_le_join_left sa sb) ea)
                        (.weakenSec (sec_le_join_right sa sb) eb)⟩
    | ⟨ta, _, _, _⟩, ⟨tb, _, _, _⟩ =>
      .error s!"*r expects matching ring operands (gf2_64, gf2_192, or fp61), got ({repr ta}, {repr tb})"
  | .ringScale coeff e => do
    let re ← elabSurfExpr φs δs e
    match re with
    | ⟨.gf2_64, s, d, ec⟩ =>
      .ok ⟨.gf2_64, s, d, .algScale (GF2_64.mk (BitVec.ofNat 64 coeff)) ec⟩
    | ⟨.gf2_192, s, d, ec⟩ =>
      .ok ⟨.gf2_192, s, d, .algScale (GF2_192.mk (GF2_64.mk (BitVec.ofNat 64 coeff)) GF2_64.zero GF2_64.zero) ec⟩
    | ⟨.fp61, s, d, ec⟩ =>
      .ok ⟨.fp61, s, d, .algScale (Fp61.ofNat coeff) ec⟩
    | ⟨otherTy, _, _, _⟩ =>
      .error s!"ringScale expects algebraic ring type (gf2_64, gf2_192, or fp61), got {repr otherTy}"
  | .pair a b => do
    let ra ← elabSurfExpr φs δs a
    let rb ← elabSurfExpr φs δs b
    let sp ← buildSplitCtx δs ra.demands rb.demands
    let s := ra.sec.join rb.sec
    .ok ⟨.prod ra.ty rb.ty, s, addDemands ra.demands rb.demands,
      .pair sp (.weakenSec (sec_le_join_left ra.sec rb.sec) ra.expr)
               (.weakenSec (sec_le_join_right ra.sec rb.sec) rb.expr)⟩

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

/-- Elaborate a named-variable `SurfTerm` against `(φs, δs)`. -/
@[expose] def elabSurfTermAux (φs : PhiScope) (δs : DeltaScope) :
    SurfTerm → Except String (ElabTermRes φs δs)
  | .ret e => do
    let re ← elabSurfExpr φs δs e
    .ok ⟨re.ty, re.sec, re.demands, .ret (Nat.le_refl 0) re.expr⟩
  | .letPhi name ty rhs body => do
    if ty.toCore.mustBeExact then
      .error s!"exact-once type {repr ty} cannot be bound in persistent let_phi '{name}'"
    else
      let rRhs ← elabSurfTermAux φs δs rhs
      match hTyB : surfTyEq rRhs.ty ty with
      | false =>
        .error s!"type mismatch in let_phi '{name}': expected {repr ty}, got {repr rRhs.ty}"
      | true =>
        have hTy : rRhs.ty = ty := eq_of_surfTyEq hTyB
        match hSec : rRhs.sec with
        | .hid =>
          .error s!"secrecy violation in let_phi '{name}': cannot flow @Hid value into @Pub persistent binding"
        | .pub =>
          let rhsCore : Term stdAlgSig (phiCtxOf φs) (withDemands δs rRhs.demands) 0 0 ty.toCore .pub :=
            hTy ▸ hSec ▸ rRhs.term
          let rBody ← elabSurfTermAux ((name, ty, .pub) :: φs) δs body
          let sp ← buildSplitCtx δs rRhs.demands rBody.demands
          .ok ⟨rBody.ty, rBody.sec, addDemands rRhs.demands rBody.demands,
            .letPhi sp rhsCore rBody.term⟩
  | .letNeed name grade sec ty rhs body => do
    match hLive : gradeIsLive grade with
    | false =>
      .error s!"grade violation in need '{name}': cannot bind .zero or .bot at runtime (got {repr grade})"
    | true =>
      have hG : grade ≠ .zero ∧ grade ≠ .bot := grade_live_ne hLive
      if !(tyAllowsGrade ty.toCore grade) then
        .error s!"grade admissibility violation in need '{name}': exact-once type {repr ty} forbids grade {repr grade}"
      else
        let rRhs ← elabSurfExpr φs δs rhs
        match hTyB : surfTyEq rRhs.ty ty with
        | false =>
          .error s!"type mismatch in need '{name}': expected {repr ty}, got {repr rRhs.ty}"
        | true =>
          have hTy : rRhs.ty = ty := eq_of_surfTyEq hTyB
          match hSec : rRhs.sec.le sec with
          | false =>
            .error s!"secrecy violation in need '{name}': cannot flow {repr rRhs.sec} into {repr sec}"
          | true =>
            let rhsCore : Expr stdAlgSig (phiCtxOf φs) (withDemands δs rRhs.demands) ty.toCore sec :=
              .weakenSec hSec (hTy ▸ rRhs.expr)
            let rBody ← elabSurfTermAux φs ((name, ty, grade, sec) :: δs) body
            let gHead := rBody.demands.headD .zero
            let dTail := rBody.demands.tail
            match hSubHead : FIPGrade.subB gHead grade with
            | false =>
              .error s!"resource grade violation on '{name}': body demands {repr gHead} from supply {repr grade}"
            | true =>
              let bodyCast : Term stdAlgSig (phiCtxOf φs)
                  (⟨ty.toCore, gHead, sec⟩ :: withDemands δs dTail) 0 0 rBody.ty.toCore rBody.sec :=
                (withDemands_cons_split (name, ty, grade, sec) δs rBody.demands) ▸ rBody.term
              let bodyLifted := subCtxTerm (.cons hSubHead (subCtxRefl _)) bodyCast
              let sp ← buildSplitCtx δs rRhs.demands dTail
              .ok ⟨rBody.ty, rBody.sec, addDemands rRhs.demands dTail,
                .letNeed grade hG sp rhsCore bodyLifted⟩
  | .shiftCommit holder tag name grade sec ty rhs body => do
    match hLive : gradeIsLive grade with
    | false =>
      .error s!"grade violation in commit '{name}': cannot bind .zero or .bot at runtime (got {repr grade})"
    | true =>
      have hG : grade ≠ .zero ∧ grade ≠ .bot := grade_live_ne hLive
      if !(tyAllowsGrade (SurfTy.downPos ty).toCore grade) then
        .error s!"grade admissibility violation in commit '{name}': exact-once type {repr ty} forbids grade {repr grade}"
      else
        let rRhs ← elabSurfExpr φs δs rhs
        match hTyB : surfTyEq rRhs.ty ty with
        | false =>
          .error s!"type mismatch in commit '{name}': expected {repr ty}, got {repr rRhs.ty}"
        | true =>
          have hTy : rRhs.ty = ty := eq_of_surfTyEq hTyB
          match hSec : rRhs.sec.le sec with
          | false =>
            .error s!"secrecy violation in commit '{name}': cannot flow {repr rRhs.sec} into {repr sec}"
          | true =>
            let rhsCore : Expr stdAlgSig (phiCtxOf φs) (withDemands δs rRhs.demands) ty.toCore sec :=
              .weakenSec hSec (hTy ▸ rRhs.expr)
            let rBody ← elabSurfTermAux φs ((name, .downPos ty, grade, sec) :: δs) body
            let gHead := rBody.demands.headD .zero
            let dTail := rBody.demands.tail
            match hSubHead : FIPGrade.subB gHead grade with
            | false =>
              .error s!"resource grade violation on committed cell '{name}': body demands {repr gHead} from supply {repr grade}"
            | true =>
              let bodyCast : Term stdAlgSig (phiCtxOf φs)
                  (⟨(SurfTy.downPos ty).toCore, gHead, sec⟩ :: withDemands δs dTail) 0 0
                  rBody.ty.toCore rBody.sec :=
                (withDemands_cons_split (name, .downPos ty, grade, sec) δs rBody.demands) ▸ rBody.term
              let bodyLifted := subCtxTerm (.cons hSubHead (subCtxRefl _)) bodyCast
              let sp ← buildSplitCtx δs rRhs.demands dTail
              .ok ⟨rBody.ty, rBody.sec, addDemands rRhs.demands dTail,
                .shiftCommit holder tag grade hG sp rhsCore bodyLifted⟩
  | .ifMux cond thenBr elseBr => do
    let rCond ← elabSurfExpr φs δs cond
    match rCond with
    | ⟨.bool, _, dCond, condCore⟩ =>
      let rThen ← elabSurfTermAux φs δs thenBr
      let rElse ← elabSurfTermAux φs δs elseBr
      match hTyB : surfTyEq rThen.ty rElse.ty with
      | false =>
        .error s!"if_mux branch type mismatch: then has {repr rThen.ty}, else has {repr rElse.ty}"
      | true =>
        have hTy : rThen.ty = rElse.ty := eq_of_surfTyEq hTyB
        let sOut := rThen.sec.join rElse.sec
        let jp ← buildJoinSubCtxs δs rThen.demands rElse.demands
        let dBr := joinDemandsFor δs rThen.demands rElse.demands
        let tCtx := subCtxTerm jp.subL rThen.term
        let eCtx : Term stdAlgSig (phiCtxOf φs) (withDemands δs dBr) 0 0 rThen.ty.toCore rElse.sec :=
          hTy ▸ subCtxTerm jp.subR rElse.term
        match weakenTermSec (sec_le_join_left rThen.sec rElse.sec) tCtx,
              weakenTermSec (sec_le_join_right rThen.sec rElse.sec) eCtx with
        | some tFin, some eFin =>
          let sp ← buildSplitCtx δs dCond dBr
          .ok ⟨rThen.ty, sOut, addDemands dCond dBr, .gammaMux sp condCore tFin eFin⟩
        | _, _ =>
          .error "internal error: cannot weaken secrecy across branch term"
    | ⟨otherTy, _, _, _⟩ =>
      .error s!"if_mux condition must have type bool, got {repr otherTy}"
  | .capLoad expectedBank space capExpr addrExpr byteWidth bindName grade body => do
    let bw ← parseByteWidth byteWidth
    match hLive : gradeIsLive grade with
    | false =>
      .error s!"grade violation in cap_load '{bindName}': cannot bind .zero or .bot at runtime"
    | true =>
      have hG : grade ≠ .zero ∧ grade ≠ .bot := grade_live_ne hLive
      let rCap ← elabSurfExpr φs δs capExpr
      let rAddr ← elabSurfExpr φs δs addrExpr
      match rCap, rAddr with
      | ⟨.cap, .pub, dCap, capCore⟩, ⟨.addr, .pub, dAddr, addrCore⟩ =>
        let rBody ← elabSurfTermAux φs ((bindName, .word64, grade, .pub) :: δs) body
        let gHead := rBody.demands.headD .zero
        let dTail := rBody.demands.tail
        match hSubHead : FIPGrade.subB gHead grade with
        | false =>
          .error s!"resource grade violation on cap_load '{bindName}': body demands {repr gHead} from supply {repr grade}"
        | true =>
          let bodyCast : Term stdAlgSig (phiCtxOf φs)
              (⟨.word 64, gHead, .pub⟩ :: withDemands δs dTail) 0 0 rBody.ty.toCore rBody.sec :=
            (withDemands_cons_split (bindName, .word64, grade, .pub) δs rBody.demands) ▸ rBody.term
          let bodyLifted := subCtxTerm (.cons hSubHead (subCtxRefl _)) bodyCast
          let spLoad ← buildSplitCtx δs dAddr dTail
          let loadTerm : Term stdAlgSig (phiCtxOf φs)
              (withDemands δs (addDemands dAddr dTail)) 0 0 rBody.ty.toCore rBody.sec :=
            .memLoad space bw grade hG spLoad addrCore bodyLifted
          let spCap ← buildSplitCtx δs dCap (addDemands dAddr dTail)
          .ok ⟨rBody.ty, rBody.sec, addDemands dCap (addDemands dAddr dTail),
            .specCapCheck expectedBank 0x01 spCap capCore loadTerm⟩
      | ⟨.cap, .hid, _, _⟩, _ =>
        .error "secrecy violation in cap_load: capability handle must be @Pub"
      | _, ⟨.addr, .hid, _, _⟩ =>
        .error "secrecy violation in cap_load: address must be @Pub"
      | ⟨tCap, _, _, _⟩, ⟨tAddr, _, _, _⟩ =>
        .error s!"cap_load expects (cap, addr), got ({repr tCap}, {repr tAddr})"
  | .capStore expectedBank space capExpr addrExpr valExpr byteWidth body => do
    let bw ← parseByteWidth byteWidth
    let rCap ← elabSurfExpr φs δs capExpr
    let rAddr ← elabSurfExpr φs δs addrExpr
    let rVal ← elabSurfExpr φs δs valExpr
    match rCap, rAddr, rVal with
    | ⟨.cap, .pub, dCap, capCore⟩, ⟨.addr, .pub, dAddr, addrCore⟩, ⟨.word64, _, dVal, valCore⟩ =>
      let rBody ← elabSurfTermAux φs δs body
      let spAV ← buildSplitCtx δs dAddr dVal
      let dAV := addDemands dAddr dVal
      let spRest ← buildSplitCtx δs dAV rBody.demands
      let storeTerm : Term stdAlgSig (phiCtxOf φs)
          (withDemands δs (addDemands dAV rBody.demands)) 0 0 rBody.ty.toCore rBody.sec :=
        .memStore space bw spAV spRest addrCore valCore rBody.term
      let spCap ← buildSplitCtx δs dCap (addDemands dAV rBody.demands)
      .ok ⟨rBody.ty, rBody.sec, addDemands dCap (addDemands dAV rBody.demands),
        .specCapCheck expectedBank 0x03 spCap capCore storeTerm⟩
    | ⟨.cap, .hid, _, _⟩, _, _ =>
      .error "secrecy violation in cap_store: capability handle must be @Pub"
    | _, ⟨.addr, .hid, _, _⟩, _ =>
      .error "secrecy violation in cap_store: address must be @Pub"
    | ⟨tCap, _, _, _⟩, ⟨tAddr, _, _, _⟩, ⟨tVal, _, _, _⟩ =>
      .error s!"cap_store expects (cap, addr, word64), got ({repr tCap}, {repr tAddr}, {repr tVal})"
  | .parkCut slotIdx gen demandTag negTy posExpr => do
    let rPos ← elabSurfExpr φs δs posExpr
    .ok ⟨.coCut rPos.ty negTy, rPos.sec, rPos.demands,
      .parkCut slotIdx gen demandTag negTy.toCore none none (Nat.le_refl 0) rPos.expr⟩
  | .fillCut halfExpr plugExpr posName negName gPos gNeg body => do
    match hLive1 : gradeIsLive gPos with
    | false => .error s!"grade violation in fill_cut '{posName}': cannot bind .zero or .bot"
    | true =>
      match hLive2 : gradeIsLive gNeg with
      | false => .error s!"grade violation in fill_cut '{negName}': cannot bind .zero or .bot"
      | true =>
        have hG1 : gPos ≠ .zero ∧ gPos ≠ .bot := grade_live_ne hLive1
        have hG2 : gNeg ≠ .zero ∧ gNeg ≠ .bot := grade_live_ne hLive2
        let rHalf ← elabSurfExpr φs δs halfExpr
        let rPlug ← elabSurfExpr φs δs plugExpr
        match rHalf with
        | ⟨.coCut posA negB, secH, dHalf, halfCore⟩ =>
          match hPlugTyB : surfTyEq rPlug.ty negB with
          | false =>
            .error s!"type mismatch in fill_cut plug: expected {repr negB}, got {repr rPlug.ty}"
          | true =>
            have hPlugTy : rPlug.ty = negB := eq_of_surfTyEq hPlugTyB
            if !(tyAllowsGrade posA.toCore gPos) then
              .error s!"grade admissibility violation in fill_cut '{posName}': {repr posA} forbids {repr gPos}"
            else if !(tyAllowsGrade negB.toCore gNeg) then
              .error s!"grade admissibility violation in fill_cut '{negName}': {repr negB} forbids {repr gNeg}"
            else
              let secCut := secH.join rPlug.sec
              let halfCore' : Expr stdAlgSig (phiCtxOf φs) (withDemands δs dHalf)
                  (.coCut posA.toCore negB.toCore) secCut :=
                .weakenSec (sec_le_join_left secH rPlug.sec) halfCore
              let plugCore' : Expr stdAlgSig (phiCtxOf φs) (withDemands δs rPlug.demands)
                  negB.toCore secCut :=
                .weakenSec (sec_le_join_right secH rPlug.sec) (hPlugTy ▸ rPlug.expr)
              let rBody ← elabSurfTermAux φs
                ((posName, posA, gPos, secCut) :: (negName, negB, gNeg, secCut) :: δs) body
              match hBodySec : rBody.sec.le secCut with
              | false =>
                .error s!"secrecy violation in fill_cut: body secrecy {repr rBody.sec} exceeds cut secrecy {repr secCut}"
              | true =>
                match weakenTermSec hBodySec rBody.term with
                | none => .error "fill_cut internal error: cannot align body secrecy"
                | some bodySecAligned =>
                  let g1 := rBody.demands.headD .zero
                  let g2 := rBody.demands.tail.headD .zero
                  let dTail := rBody.demands.tail.tail
                  match hSub1 : FIPGrade.subB g1 gPos with
                  | false =>
                    .error s!"resource grade violation on fill_cut '{posName}': body demands {repr g1} from {repr gPos}"
                  | true =>
                    match hSub2 : FIPGrade.subB g2 gNeg with
                    | false =>
                      .error s!"resource grade violation on fill_cut '{negName}': body demands {repr g2} from {repr gNeg}"
                    | true =>
                      let bodyCast : Term stdAlgSig (phiCtxOf φs)
                          (⟨posA.toCore, g1, secCut⟩ :: ⟨negB.toCore, g2, secCut⟩ :: withDemands δs dTail)
                          0 0 rBody.ty.toCore secCut :=
                        (withDemands_cons2_split (posName, posA, gPos, secCut)
                          (negName, negB, gNeg, secCut) δs rBody.demands) ▸ bodySecAligned
                      let bodyLifted :=
                        subCtxTerm (.cons hSub1 (.cons hSub2 (subCtxRefl _))) bodyCast
                      let sp₂ ← buildSplitCtx δs rPlug.demands dTail
                      let sp₁ ← buildSplitCtx δs dHalf (addDemands rPlug.demands dTail)
                      .ok ⟨rBody.ty, secCut, addDemands dHalf (addDemands rPlug.demands dTail),
                        .fillCut gPos gNeg hG1 hG2 sp₁ sp₂ halfCore' plugCore' bodyLifted⟩
        | ⟨otherTy, _, _, _⟩ =>
          .error s!"fill_cut expects coCut half-cut expression, got {repr otherTy}"

/-- **Main Surface-to-Core Elaborator (`elabSurfTerm`):**
Elaborates a named-variable `SurfTerm` under persistent scope `φCtx` (closed or open) into a real
intrinsically typed `Aurora.Core.Syntax.Term Syntax.stdAlgSig (phiCtxOf φCtx) [] 0 0 ty.toCore sec`. -/
@[expose] def elabSurfTerm (φCtx : PhiScope) (t : SurfTerm) :
    Except String (ElaboratedTerm (phiCtxOf φCtx)) := do
  let res ← elabSurfTermAux φCtx [] t
  .ok ⟨res.ty, res.sec, res.term⟩

/-! ## 4. Honest `AuroraCAM` Lowering (`fnv1a64` + Regime-Faithful Ring Ops) -/

/-- Deterministic 64-bit FNV-1a UTF-8 symbol hash (zero `name.length` collisions). -/
@[expose] def fnv1a64 (s : String) : UInt64 :=
  s.toUTF8.data.foldl
    (fun h b => (h ^^^ UInt64.ofNat b.toNat) * (0x100000001b3 : UInt64))
    (0xcbf29ce484222325 : UInt64)

/-- `fnv1a64` strictly separates same-length identifiers (`"x"` vs `"y"`, `"add"` vs `"mul"`). -/
theorem fnv1a64_distinguishes_same_length_names :
    fnv1a64 "x" ≠ fnv1a64 "y" ∧ fnv1a64 "add" ≠ fnv1a64 "mul" := by
  decide

/-- Result of lowering a `SurfTerm` into `AuroraCAM` (`ABT(KernelOp)` + 64-bit `CamSummary64`). -/
structure CamLoweringResult where
  abt        : ABT
  summary    : CamSummary64
  headerWord : UInt64
  deriving DecidableEq

@[expose] def lookupNameIdx (name : String) : List (String × SurfTy) → Option (Nat × SurfTy)
  | [] => none
  | (n, ty) :: rest =>
    if n == name then some (0, ty)
    else (lookupNameIdx name rest).map fun (i, t) => (i + 1, t)

/-- Lightweight type inference for `SurfExpr` used during `AuroraCAM` lowering so finite-field
operations (`gf2_64`, `gf2_192`, `fp61`) never alias onto wrapping 64-bit integer `Prim64`. -/
@[expose] def inferSurfExprTy (env : List (String × SurfTy)) : SurfExpr → Option SurfTy
  | .litUnit => some .unit
  | .litBool _ => some .bool
  | .litWord64 _ => some .word64
  | .litAddr _ => some .addr
  | .litCap _ _ _ => some .cap
  | .litGf64 _ => some .gf2_64
  | .litGf192 _ _ _ => some .gf2_192
  | .litFp61 _ => some .fp61
  | .var name | .consumeUniq name => (lookupNameIdx name env).map Prod.snd
  | .readCell name =>
    match lookupNameIdx name env with
    | some (_, .downPos inner) => some inner
    | _ => none
  | .xor64 _ _ | .and64 _ _ | .add64 _ _ | .sub64 _ _ | .mul64 _ _ => some .word64
  | .ult64 _ _ => some .bool
  | .ringAdd a _ | .ringSub a _ | .ringMul a _ | .ringScale _ a => inferSurfExprTy env a
  | .pair a b =>
    match inferSurfExprTy env a, inferSurfExprTy env b with
    | some ta, some tb => some (.prod ta tb)
    | _, _ => none

@[expose] def domainOpNode (opName : String) (a b : ABT) : ABT :=
  let opSym : ABT := .node (.Const { id := (fnv1a64 opName).toNat, isSealed := false, mode := .L }) .nil
  .node (.Con (fnv1a64 opName).toNat 3) (.cons 0 opSym (.cons 0 a (.cons 0 b .nil)))

@[expose] def lowerSurfTyToAbt : SurfTy → ABT
  | .unit       => .node (.Data 1 0) .nil
  | .bool       => .node (.Data 2 0) .nil
  | .word64     => .node (.Data 3 0) .nil
  | .addr       => .node (.Data 4 0) .nil
  | .cap        => .node (.Data 5 0) .nil
  | .gf2_64     => .node (.Data 6 0) .nil
  | .gf2_192    => .node (.Data 7 0) .nil
  | .fp61       => .node (.Data 8 0) .nil
  | .prod a b   => .node (.Data 9 2) (.cons 0 (lowerSurfTyToAbt a) (.cons 0 (lowerSurfTyToAbt b) .nil))
  | .downPos a  => .node (.Shift .downPos) (.cons 0 (lowerSurfTyToAbt a) .nil)
  | .coCut a b  => .node (.Data 11 2) (.cons 0 (lowerSurfTyToAbt a) (.cons 0 (lowerSurfTyToAbt b) .nil))

@[expose] def lowerVarAbt (env : List (String × SurfTy)) (name : String) : ABT :=
  match lookupNameIdx name env with
  | some (idx, _) => .bvar idx
  | none => .node (.Const { id := (fnv1a64 name).toNat, isSealed := false, mode := .L }) .nil

@[expose] def lowerSurfExprToAbt (env : List (String × SurfTy)) : SurfExpr → ABT
  | .litUnit => .node (.Prim64 (.lit 0)) .nil
  | .litBool b => .node (.Prim64 (.lit (if b then 1 else 0))) .nil
  | .litWord64 v => .node (.Prim64 (.lit v)) .nil
  | .litAddr a => .node (.Prim64 (.lit a)) .nil
  | .litCap nid bid r =>
    .node (.Con nid 2)
      (.cons 0 (.node (.Prim64 (.lit (UInt64.ofNat bid))) .nil)
        (.cons 0 (.node (.Prim64 (.lit (UInt64.ofNat r.toNat))) .nil) .nil))
  | .litGf64 v =>
    .node (.Con (fnv1a64 "Aurora.Alg.gf2_64.lit").toNat 1)
      (.cons 0 (.node (.Prim64 (.lit v)) .nil) .nil)
  | .litGf192 c0 c1 c2 =>
    .node (.Con (fnv1a64 "Aurora.Alg.gf2_192.lit").toNat 3)
      (.cons 0 (.node (.Prim64 (.lit c0)) .nil)
        (.cons 0 (.node (.Prim64 (.lit c1)) .nil)
          (.cons 0 (.node (.Prim64 (.lit c2)) .nil) .nil)))
  | .litFp61 n =>
    .node (.Con (fnv1a64 "Aurora.Alg.fp61.lit").toNat 1)
      (.cons 0 (.node (.Prim64 (.lit (UInt64.ofNat (n % fp61Mod)))) .nil) .nil)
  | .var name => lowerVarAbt env name
  | .consumeUniq name => .node (.Shift .upM0L) (.cons 0 (lowerVarAbt env name) .nil)
  | .xor64 a b =>
    .node (.Prim64 (.bin .bitXor))
      (.cons 0 (lowerSurfExprToAbt env a) (.cons 0 (lowerSurfExprToAbt env b) .nil))
  | .and64 a b =>
    .node (.Prim64 (.bin .bitAnd))
      (.cons 0 (lowerSurfExprToAbt env a) (.cons 0 (lowerSurfExprToAbt env b) .nil))
  | .add64 a b =>
    .node (.Prim64 (.bin .add))
      (.cons 0 (lowerSurfExprToAbt env a) (.cons 0 (lowerSurfExprToAbt env b) .nil))
  | .sub64 a b =>
    .node (.Prim64 (.bin .sub))
      (.cons 0 (lowerSurfExprToAbt env a) (.cons 0 (lowerSurfExprToAbt env b) .nil))
  | .mul64 a b =>
    .node (.Prim64 (.bin .mul))
      (.cons 0 (lowerSurfExprToAbt env a) (.cons 0 (lowerSurfExprToAbt env b) .nil))
  | .ult64 a b =>
    domainOpNode "Aurora.Word64.ult" (lowerSurfExprToAbt env a) (lowerSurfExprToAbt env b)
  | .ringAdd a b =>
    let la := lowerSurfExprToAbt env a
    let lb := lowerSurfExprToAbt env b
    match inferSurfExprTy env a with
    | some .gf2_64  => .node (.Prim64 (.bin .bitXor)) (.cons 0 la (.cons 0 lb .nil))
    | some .gf2_192 => domainOpNode "Aurora.Alg.gf2_192.add" la lb
    | some .fp61    => domainOpNode "Aurora.Alg.fp61.add" la lb
    | _             => domainOpNode "Aurora.Alg.ring.add" la lb
  | .ringSub a b =>
    let la := lowerSurfExprToAbt env a
    let lb := lowerSurfExprToAbt env b
    match inferSurfExprTy env a with
    | some .gf2_64  => .node (.Prim64 (.bin .bitXor)) (.cons 0 la (.cons 0 lb .nil))
    | some .gf2_192 => domainOpNode "Aurora.Alg.gf2_192.sub" la lb
    | some .fp61    => domainOpNode "Aurora.Alg.fp61.sub" la lb
    | _             => domainOpNode "Aurora.Alg.ring.sub" la lb
  | .ringMul a b =>
    let la := lowerSurfExprToAbt env a
    let lb := lowerSurfExprToAbt env b
    match inferSurfExprTy env a with
    | some .gf2_64  => domainOpNode "Aurora.Alg.gf2_64.mul" la lb
    | some .gf2_192 => domainOpNode "Aurora.Alg.gf2_192.mul" la lb
    | some .fp61    => domainOpNode "Aurora.Alg.fp61.mul" la lb
    | _             => domainOpNode "Aurora.Alg.ring.mul" la lb
  | .ringScale coeff e =>
    let k := if inferSurfExprTy env e == some .fp61 then coeff % fp61Mod else coeff
    let kc : ABT := .node (.Prim64 (.lit (UInt64.ofNat k))) .nil
    let le := lowerSurfExprToAbt env e
    match inferSurfExprTy env e with
    | some .gf2_64  => domainOpNode "Aurora.Alg.gf2_64.scale" kc le
    | some .gf2_192 => domainOpNode "Aurora.Alg.gf2_192.scale" kc le
    | some .fp61    => domainOpNode "Aurora.Alg.fp61.scale" kc le
    | _             => domainOpNode "Aurora.Alg.ring.scale" kc le
  | .pair a b =>
    .node (.Con 2 2)
      (.cons 0 (lowerSurfExprToAbt env a) (.cons 0 (lowerSurfExprToAbt env b) .nil))
  | .readCell name =>
    .node (.Shift .downPos) (.cons 0 (lowerVarAbt env name) .nil)

@[expose] def lowerSurfTermToAbt (env : List (String × SurfTy)) : SurfTerm → ABT
  | .ret e => lowerSurfExprToAbt env e
  | .letPhi name ty rhs body =>
    .node (.Cut .pos)
      (.cons 0 (lowerSurfTermToAbt env rhs)
        (.cons 0 (lowerSurfTyToAbt ty)
          (.cons 1 (lowerSurfTermToAbt ((name, ty) :: env) body) .nil)))
  | .letNeed name _ _ ty rhs body =>
    .node (.Cut .need)
      (.cons 0 (.node (.Shift .downNeed) (.cons 0 (lowerSurfExprToAbt env rhs) .nil))
        (.cons 0 (lowerSurfTyToAbt ty)
          (.cons 1 (lowerSurfTermToAbt ((name, ty) :: env) body) .nil)))
  | .shiftCommit _ _ name _ _ ty rhs body =>
    .node (.Cut .pos)
      (.cons 0 (.node (.Shift .downPos) (.cons 0 (lowerSurfExprToAbt env rhs) .nil))
        (.cons 0 (lowerSurfTyToAbt (.downPos ty))
          (.cons 1 (lowerSurfTermToAbt ((name, .downPos ty) :: env) body) .nil)))
  | .ifMux cond tBr eBr =>
    .node (.ElimPos .pos [0, 0])
      (.cons 0 (lowerSurfExprToAbt env cond)
        (.cons 1 (lowerSurfTyToAbt .bool)
          (.cons 0 (lowerSurfTermToAbt env tBr)
            (.cons 0 (lowerSurfTermToAbt env eBr) .nil))))
  | .capLoad bank space cap addr bw bindName _ body =>
    let loadTag := (fnv1a64 s!"Aurora.CapLoad.{bank}.{space}.{bw}").toNat
    .node (.Cut .pos)
      (.cons 0 (.node (.Con loadTag 2)
          (.cons 0 (lowerSurfExprToAbt env cap) (.cons 0 (lowerSurfExprToAbt env addr) .nil)))
        (.cons 0 (lowerSurfTyToAbt .word64)
          (.cons 1 (lowerSurfTermToAbt ((bindName, .word64) :: env) body) .nil)))
  | .capStore bank space cap addr val bw body =>
    let storeTag := (fnv1a64 s!"Aurora.CapStore.{bank}.{space}.{bw}").toNat
    .node (.Cut .pos)
      (.cons 0 (.node (.Con storeTag 3)
          (.cons 0 (lowerSurfExprToAbt env cap)
            (.cons 0 (lowerSurfExprToAbt env addr)
              (.cons 0 (lowerSurfExprToAbt env val) .nil))))
        (.cons 0 (lowerSurfTyToAbt .unit)
          (.cons 1 (lowerSurfTermToAbt (("__cap_store", .unit) :: env) body) .nil)))
  | .parkCut slotIdx gen demandTag negTy posExpr =>
    let parkTag := (fnv1a64 s!"Aurora.ParkCut.{slotIdx}.{gen}.{demandTag}").toNat
    .node (.Con parkTag 2)
      (.cons 0 (lowerSurfExprToAbt env posExpr) (.cons 0 (lowerSurfTyToAbt negTy) .nil))
  | .fillCut halfExpr plugExpr posName negName _ _ body =>
    .node (.Cut .pos)
      (.cons 0 (lowerSurfExprToAbt env halfExpr)
        (.cons 0 (lowerSurfExprToAbt env plugExpr)
          (.cons 1 (lowerSurfTermToAbt ((posName, .word64) :: (negName, .word64) :: env) body) .nil)))

/-- Lower a `SurfTerm` directly into an `Aurora.Core.ABT` (`KernelOp`) node together with its
homomorphic `CamSummary64` and packed 64-bit hardware header word. -/
@[expose] def elabSurfToCam (φCtx : PhiScope) (t : SurfTerm) : CamLoweringResult :=
  let env := φCtx.map fun (n, ty, _) => (n, ty)
  let abt := lowerSurfTermToAbt env t
  let summary := summaryOf abt
  { abt := abt, summary := summary, headerWord := summary.toWord64 }

/- Intern a scoped kernel tree bottom up. A child edge retains its binder
count. Only references outside those binders consult the ambient secrecy map. -/
mutual
  @[expose] def internCamAbt (arena : HomoiconicArena) (hidden : Nat → Bool) :
      ABT → HomoiconicArena × CamHandle
    | .bvar i => arena.internNode24 (.bvar i (hidden i))
    | .node op kids =>
      let (next, edges) := internCamKids arena hidden kids
      next.internNode24 (.opNode (.kernel op) edges)

  @[expose] def internCamKids (arena : HomoiconicArena) (hidden : Nat → Bool) :
      {ks : List Nat} → ScopedKids ks → HomoiconicArena × List (Nat × Nat)
    | _, .nil => (arena, [])
    | _, .cons k body rest =>
      let (next, h) := internCamAbt arena (fun i => k ≤ i && hidden (i - k)) body
      let (finalArena, edges) := internCamKids next hidden rest
      (finalArena, (k, h.toNat) :: edges)
end

@[expose] def internSurfToCam (arena : HomoiconicArena) (φ : PhiScope) (t : SurfTerm) :
    HomoiconicArena × CamHandle :=
  internCamAbt arena (fun i => match φ[i]? with
    | some (_, _, .hid) => true
    | _ => false) (elabSurfToCam φ t).abt

theorem free_symbol_ids_distinct :
    lowerVarAbt [] "x" ≠ lowerVarAbt [] "y" := by
  intro eq
  have h := congrArg (fun t => match t with
    | ABT.node (.Const sym) _ => UInt64.ofNat sym.id
    | _ => 0) eq
  exact fnv1a64_distinguishes_same_length_names.1 (by
    change UInt64.ofNat (fnv1a64 "x").toNat = UInt64.ofNat (fnv1a64 "y").toNat at h
    simpa using h)

theorem subFIP_witness : FIPGrade.SubFIP .lin .linExact := by decide

/-! ## Word-result projection for the C99 and WebAssembly verifiers

The verifier observes the returned word. Specialize literal capabilities and
addresses, forward preceding writes by (space, address), and consume the same
meter as the source. An uninitialized read, fault, or unsupported operation
fails compilation. No sample input or evaluation of the source supplies a wire.
-/

@[expose] def phiIndex {Φ : List (Ty stdAlgSig × SecrecyLabel)} {a s} :
    PhiVar Φ a s → Nat
  | .here _ => 0
  | .there v => phiIndex v + 1

@[expose] def deltaIndex {Δ : List (BindEntry stdAlgSig)} {a s} :
    DeltaVar Δ a s → Nat
  | .here _ _ _ => 0
  | .there _ v => deltaIndex v + 1

@[expose] def projectWordExpr (φ δ : List ABT) :
    {Φ : List (Ty stdAlgSig × SecrecyLabel)} → {Δ : List (BindEntry stdAlgSig)} →
    {a : Ty stdAlgSig} → {s : SecrecyLabel} → Expr stdAlgSig Φ Δ a s → Option ABT
  | _, _, _, _, .litWord (w := w) v _ =>
    if w == 64 then some (.node (.Prim64 (.lit (UInt64.ofNat v.toNat))) .nil) else none
  | _, _, _, _, .phiVar v _ => φ[phiIndex v]?
  | _, _, _, _, .deltaVar v => δ[deltaIndex v]?
  | _, _, _, _, .weakenSec _ e => projectWordExpr φ δ e
  | _, _, _, _, .bvBin op _ lhs rhs => do
    let l ← projectWordExpr φ δ lhs
    let r ← projectWordExpr φ δ rhs
    let op' : BinPrim64 ← match op with
      | .add => some .add
      | .sub => some .sub
      | .mul => some .mul
      | .bitXor | .bitAnd => none
    return .node (.Prim64 (.bin op')) (.cons 0 l (.cons 0 r .nil))
  | _, _, _, _, _ => none

@[expose] def maskStaticWord (w : ByteWidth) (value : ABT) : Option ABT :=
  match w, value with
  | .b8, _ => some value
  | _, .node (.Prim64 (.lit x)) .nil =>
    some (.node (.Prim64 (.lit (UInt64.ofBitVec (w.maskWord64 x.toBitVec)))) .nil)
  | _, _ => none

structure WordStore where
  meter : Nat
  writes : List ((Nat × BitVec 64) × ABT) := []

@[expose] def projectWordTerm (φ δ : List ABT) (st : WordStore) :
    {Φ : List (Ty stdAlgSig × SecrecyLabel)} → {Δ : List (BindEntry stdAlgSig)} →
    {p q : Nat} → {a : Ty stdAlgSig} → {s : SecrecyLabel} →
    Term stdAlgSig Φ Δ p q a s → Option (ABT × WordStore)
  | _, _, _, _, _, _, .ret _ e => do return (← projectWordExpr φ δ e, st)
  | _, _, _, _, _, _, .letNeed _ _ _ rhs body => do
    let v ← projectWordExpr φ δ rhs
    projectWordTerm φ (v :: δ) st body
  | _, _, _, _, _, _, .letPhi _ rhs body => do
    let (v, mid) ← projectWordTerm φ δ st rhs
    projectWordTerm (v :: φ) δ mid body
  | _, _, _, _, _, _, .specCapCheck bank rights _ c body => do
    let .litCap val _ := c | none
    guard (val.bankId == bank && u8And val.rightsBits rights == rights)
    projectWordTerm φ δ st body
  | _, _, _, _, _, _, .memStore space width _ _ addr val body => do
    let .litAddr key _ := addr | none
    guard (st.meter != 0)
    let v ← maskStaticWord width (← projectWordExpr φ δ val)
    projectWordTerm φ δ ⟨st.meter - 1, ((space, key), v) :: st.writes⟩ body
  | _, _, _, _, _, _, .memLoad space width _ _ _ addr body => do
    let .litAddr key _ := addr | none
    guard (st.meter != 0)
    let v ← maskStaticWord width (← st.writes.lookup (space, key))
    projectWordTerm φ (v :: δ) { st with meter := st.meter - 1 } body
  | _, _, _, _, _, _, _ => none

/-- Public word input slots use the exact order of Φ. -/
@[expose] def internWordResult {Φ : List (Ty stdAlgSig × SecrecyLabel)} (meter : Nat)
    (t : Term stdAlgSig Φ [] 0 0 (.word 64) .pub) :
    Option (HomoiconicArena × CamHandle) := do
  guard (Φ.all fun entry => match entry with
    | (.word 64, .pub) => true
    | _ => false)
  let (result, _) ← projectWordTerm ((List.range Φ.length).map ABT.bvar) [] { meter } t
  return internCamAbt .empty (fun _ => false) result

/-- The output of each arithmetic node is wire number equal to its arena index. -/
@[expose] def wordNodeOp : ArenaNode24 → Option (VOp UInt64)
  | .bvar i false => some (.loadInput i)
  | .opNode (.kernel (.Prim64 (.lit x))) [] 1 false => some (.loadConst x)
  | .opNode (.kernel (.Prim64 (.bin op))) [(0, l), (0, r)] 1 false =>
    match op with
    | .add => some (.addWires l r)
    | .sub => some (.subWires l r)
    | .mul => some (.mulWires l r)
    | .bitXor | .bitAnd => none
  | _ => none

/-- Check the computed root against a claimed return value. The final assertion
drives the verdict exported by both native verifier backends. -/
@[expose] def compileWordVerifier {Φ : List (Ty stdAlgSig × SecrecyLabel)} (meter : Nat)
    (t : Term stdAlgSig Φ [] 0 0 (.word 64) .pub) (claim : UInt64) :
    Option (List (VOp UInt64)) := do
  let (arena, root) ← internWordResult meter t
  let ops ← arena.nodes.toList.mapM wordNodeOp
  return ops ++ [.loadConst claim, .subWires root.toNat ops.length, .assertZero (ops.length + 1)]

/-! ## 5. Verified Metatheorems: Grade Safety, Secrecy, `tyAllowsGrade`, & Execution Soundness -/

/-- **Zero/Bot Runtime Grade Rejection (`elabSurfTerm_zero_grade_rejected`):**
Attempting to bind `.zero` or `.bot` in runtime `letNeed` or `shiftCommit` unconditionally fails
elaboration (`Except.error`). -/
theorem elabSurfTerm_zero_grade_rejected
    (φCtx : PhiScope) (holder : CommitHolder) (tag : UInt64)
    (name : String) (sec : SecrecyLabel) (ty : SurfTy) (rhs : SurfExpr) (body : SurfTerm) :
    (elabSurfTerm φCtx (.letNeed name .zero sec ty rhs body)).isOk = false ∧
    (elabSurfTerm φCtx (.letNeed name .bot sec ty rhs body)).isOk = false ∧
    (elabSurfTerm φCtx (.shiftCommit holder tag name .zero sec ty rhs body)).isOk = false ∧
    (elabSurfTerm φCtx (.shiftCommit holder tag name .bot sec ty rhs body)).isOk = false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold elabSurfTerm elabSurfTermAux; rfl
  · unfold elabSurfTerm elabSurfTermAux; rfl
  · unfold elabSurfTerm elabSurfTermAux; rfl
  · unfold elabSurfTerm elabSurfTermAux; rfl

/-- **Secrecy Flow Noninterference (`elabSurfTerm_hid_to_pub_rejected`):**
Attempting to flow a `@Hid` variable into a `@Pub` `letPhi` persistent binding unconditionally
fails elaboration (`Except.error`). -/
theorem elabSurfTerm_hid_to_pub_rejected
    (φCtx : PhiScope) (hidName outName : String) (hidTy : SurfTy) (body : SurfTerm)
    (hNotExact : hidTy.toCore.mustBeExact = false) :
    (elabSurfTerm ((hidName, hidTy, .hid) :: φCtx)
      (.letPhi outName hidTy (.ret (.var hidName)) body)).isOk = false := by
  unfold elabSurfTerm
  dsimp only [elabSurfTermAux, elabSurfExpr, elabSurfVar, lookupDeltaScope, lookupPhiScope]
  simp [hNotExact, Bind.bind, Except.bind]
  cases surfTyEq hidTy hidTy <;> rfl

/-- **Exact-Once Linearity Enforcement (`elabSurfTerm_linExact_enforced`):**
1. Silently dropping a `linExact` binding fails elaboration (`Except.error`);
2. Duplicating a `linExact` binding across both sides of `+64` fails elaboration (`Except.error`). -/
theorem elabSurfTerm_linExact_enforced :
    (elabSurfTerm []
      (.letNeed "x" .linExact .pub .word64 (.litWord64 7) (.ret (.litWord64 0)))).isOk = false ∧
    (elabSurfTerm []
      (.letNeed "x" .linExact .pub .word64 (.litWord64 7) (.ret (.add64 (.var "x") (.var "x"))))).isOk = false := by
  exact ⟨rfl, rfl⟩

/-- **`.coCut` Exact-Once Grade Enforcement (`elabSurfTerm_coCut_forbids_omega`):**
Attempting to bind a parked subtractive half-cut `.coCut` at duplicable grade `.omega` is
statically rejected by `tyAllowsGrade`. -/
theorem elabSurfTerm_coCut_forbids_omega
    (φCtx : PhiScope) (name : String) (posA negB : SurfTy) (rhs : SurfExpr) (body : SurfTerm) :
    (elabSurfTerm φCtx (.letNeed name .omega .pub (.coCut posA negB) rhs body)).isOk = false := by
  unfold elabSurfTerm elabSurfTermAux
  simp [SurfTy.toCore, tyAllowsGrade, Ty.mustBeExact, Bind.bind, Except.bind]
  rfl

/-- **`.uniq` Exclusive Double-Consume Rejection (`elabSurfTerm_uniq_double_consume_rejected`):**
Consuming a `.uniq`-graded binding twice via `consumeUniq` produces `.uniq.add .uniq = .bot` and
statically fails elaboration (`Except.error`). -/
theorem elabSurfTerm_uniq_double_consume_rejected :
    (elabSurfTerm []
      (.letNeed "u" .uniq .pub .word64 (.litWord64 9)
        (.ret (.add64 (.consumeUniq "u") (.consumeUniq "u"))))).isOk = false :=
  rfl

/-- Honest finite-field CAM lowering witnesses:
- `gf2_64` addition lowers to `Prim64 (.bin .bitXor)` (characteristic-2 XOR, never integer add);
- `fp61` addition lowers to a domain-tagged `fp61` operator distinct from wrapping `word64` add. -/
theorem elabSurfToCam_ring_honesty :
    (elabSurfToCam [] (.ret (.ringAdd (.litGf64 2) (.litGf64 3)))).abt =
      .node (.Prim64 (.bin .bitXor))
        (.cons 0 (lowerSurfExprToAbt [] (.litGf64 2))
          (.cons 0 (lowerSurfExprToAbt [] (.litGf64 3)) .nil)) ∧
    (elabSurfToCam [] (.ret (.ringAdd (.litFp61 2) (.litFp61 3)))).abt ≠
      (elabSurfToCam [] (.ret (.add64 (.litWord64 2) (.litWord64 3)))).abt := by
  refine ⟨rfl, ?_⟩
  intro h
  cases h

/-- Canonical sample surface program exercising `letPhi`, `shiftCommit`, `+64`, and `readCell`. -/
@[expose] def sampleCommitProg : SurfTerm :=
  .letPhi "x" .word64 (.ret (.litWord64 40))
    (.shiftCommit .localProver 0x1001 "c" .lin .pub .word64 (.add64 (.var "x") (.litWord64 2))
      (.ret (.readCell "c")))

/-- Canonical idle `MachineState` for surface execution witnesses. -/
@[expose] def sampleInitMachine : MachineState where
  pc            := 0#64
  regs          := fun _ => 0#64
  mem           := fun _ _ => 0#64
  transcript    := []
  squeezeCursor := 0
  meter         := 64

/-- **Well-Typed Surface Elaboration, `evalSem`, & `costStaticCircuit` Soundness (`elabSurfTerm_wellTyped_evalSem`):**
1. Every literal word program `.ret (.litWord64 v)` elaborates cleanly to a typed `Syntax.Term`
   evaluating under `evalSem` to `.ok v.toBitVec st` with `committedCells = 0`;
2. `sampleCommitProg` elaborates cleanly to a typed `Syntax.Term` whose `evalSem` evaluates to
   `42#64`, absorbs the live Fiat-Shamir commitment `[0x1001, 0, 42]`, and prices deterministically
   under `costStaticCircuit` (`committedCells = 1`, `maxDegree = 1`). -/
theorem elabSurfTerm_wellTyped_evalSem (v : UInt64) (st : MachineState) :
    (match elabSurfTerm [] (.ret (.litWord64 v)) with
     | .ok r =>
       (match r.ty, r.term with
        | .word64, t =>
          (evalSem .nil .nil st t).1 = .ok v.toBitVec st ∧
          (costStaticCircuit t).committedCells = 0
        | _, _ => False)
     | .error _ => False) ∧
    (match elabSurfTerm [] sampleCommitProg with
     | .ok r =>
       (match r.ty, r.term with
        | .word64, t =>
          (match (evalSem .nil .nil sampleInitMachine t).1 with
           | .ok outVal st' => outVal = 42#64 ∧ st'.transcript = [0x1001, 0, 42]
           | .trapped _ _ => False) ∧
          (costStaticCircuit t).committedCells = 1 ∧
          (costStaticCircuit t).maxDegree = 1
        | _, _ => False)
     | .error _ => False) := by
  constructor
  · exact ⟨rfl, rfl⟩
  · exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- **`AuroraCAM` Closed-Term Bypass Witness (`elabSurfToCam_closed_bypass`):**
Lowering closed `sampleCommitProg` via `elabSurfToCam` yields `looseB = false`, so `ABT.subst`
bypasses traversal identically (`subst σ cam.abt = cam.abt`) for every substitution `σ`. -/
theorem elabSurfToCam_closed_bypass (σ : Nat → ABT) :
    let cam := elabSurfToCam [] sampleCommitProg
    cam.summary.looseB = false ∧ subst σ cam.abt = cam.abt := by
  refine ⟨rfl, ?_⟩
  exact closed_subst_bypass σ (elabSurfToCam [] sampleCommitProg).abt rfl

end Aurora.Surface.Core

end
