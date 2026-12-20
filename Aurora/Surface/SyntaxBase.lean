module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Core.Syntax
public import Aurora.Meta.LinearFrame

public section

set_option backward.match.sparseCases false

namespace Aurora.Surface.Core

open Aurora.Core
open Aurora.Core.Syntax

/-! ## 1. Named-Variable Polarized Adjoint Surface ASTs -/

@[expose] section
/-- Surface types interpreted in the standard multi-sorted algebra. -/
inductive SurfTy where
  | unit
  | bool
  | word64
  | addr
  | cap
  | alg     (r : StdRegime)
  | upNeg   (r : StdRegime)
  | sum     (a b : SurfTy)
  | prod    (a b : SurfTy)
  | downPos (a : SurfTy)
  | coCut   (posA negB : SurfTy)
  deriving DecidableEq, Repr, Inhabited

end

namespace SurfTy

@[match_pattern] abbrev gf2_64 := alg .gf2_64
@[match_pattern] abbrev gf2_192 := alg .gf2_192
@[match_pattern] abbrev fp61 := alg .fp61

abbrev ofRegime (r : StdRegime) := alg r

@[expose] def regime? : SurfTy → Option StdRegime
  | .alg r => some r
  | _ => none

/-- Lower a surface type to its core multi-sorted `Syntax.Ty stdAlgSig`. -/
@[expose] def toCore : SurfTy → Ty stdAlgSig
  | .unit         => .unit
  | .bool         => .bool
  | .word64       => .word 64
  | .addr         => .addr
  | .cap          => .cap
  | .alg r        => .alg r
  | .upNeg r      => .upNeg r
  | .sum a b      => .sum a.toCore b.toCore
  | .prod a b     => .prod a.toCore b.toCore
  | .downPos a    => .downPos a.toCore
  | .coCut a b    => .coCut a.toCore b.toCore

@[simp] theorem toCore_ofRegime (r : StdRegime) : (ofRegime r).toCore = .alg r := rfl

end SurfTy

/-- The source spelling may request a single linear read. Exact types
always receive a non-droppable, non-duplicable supply in the core. -/
@[expose] def surfAllowsRuntimeGrade (ty : SurfTy) (g : FIPGrade) : Bool :=
  if ty.toCore.mustBeExact then g == .linExact || g == .lin
  else tyAllowsGrade ty.toCore g

/-- A linear read is a legal demand on an exact slot. Represent the supply
as `linExact` in the core, whose `tyAllowsGrade` excludes plain `lin` there. -/
@[expose] def coreRuntimeGrade (ty : SurfTy) (g : FIPGrade) : FIPGrade :=
  if ty.toCore.mustBeExact then .linExact else g

theorem surfAllowsRuntimeGrade_admissible (ty : SurfTy) (g : FIPGrade)
    (accepted : surfAllowsRuntimeGrade ty g = true) :
    tyAllowsGrade ty.toCore (coreRuntimeGrade ty g) = true ∧
    FIPGrade.subB g (coreRuntimeGrade ty g) = true := by
  unfold surfAllowsRuntimeGrade at accepted
  unfold coreRuntimeGrade tyAllowsGrade
  cases h : ty.toCore.mustBeExact <;> rw [h] at accepted <;>
    cases g <;> first | exact ⟨rfl, rfl⟩ | cases accepted

theorem coreRuntimeGrade_live (ty : SurfTy) {g : FIPGrade}
    (live : g ≠ .zero ∧ g ≠ .bot) :
    coreRuntimeGrade ty g ≠ .zero ∧ coreRuntimeGrade ty g ≠ .bot := by
  unfold coreRuntimeGrade
  split
  · decide
  · exact live

/-- The body determines the supply for an unannotated let. A single read
can use a linear slot. Exact types always require a non-droppable slot. -/
@[expose] def inferLetGrade (ty : SurfTy) (demand : FIPGrade) : FIPGrade :=
  if ty.toCore.mustBeExact then .linExact else if demand == .lin then .lin else .omega

theorem inferLetGrade_exact_uses {ty : SurfTy} {d : FIPGrade}
    (h : ty.toCore.mustBeExact = true) (ok : FIPGrade.SubFIP d (inferLetGrade ty d)) :
    d = .lin ∨ d = .linExact := by
  simp only [inferLetGrade, h, ↓reduceIte] at ok
  cases d <;> first | exact .inl rfl | exact .inr rfl | cases ok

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
  | bvBin       (op : BvBinOp) (a b : SurfExpr)
  | ult64       (a b : SurfExpr)
  | wordToAddr  (a : SurfExpr)
  | addrOffset  (a : SurfExpr) (off : UInt64)
  | ringBin     (op : AlgBinOp) (a b : SurfExpr)
  | ringScale   (coeff : Nat) (e : SurfExpr)
  | gf64Scale   (coeff : UInt64) (e : SurfExpr)
  | pair        (a b : SurfExpr)
  | inl         (e : SurfExpr) (b : SurfTy)
  | inr         (a : SurfTy) (e : SurfExpr)
  | readCell    (name : String)
  | virtLift    (e : SurfExpr)
  | virtAdd     (a b : SurfExpr)
  | virtMul     (a b : SurfExpr)
  | forceVirt   (e : SurfExpr)
  | ringNeg     (e : SurfExpr)
  deriving DecidableEq, Repr, Inhabited

namespace SurfExpr

-- Source-level names remain available for hand-written programs.
@[match_pattern] abbrev xor64 := bvBin .bitXor
@[match_pattern] abbrev and64 := bvBin .bitAnd
@[match_pattern] abbrev add64 := bvBin .add
@[match_pattern] abbrev sub64 := bvBin .sub
@[match_pattern] abbrev mul64 := bvBin .mul
@[match_pattern] abbrev ringAdd := ringBin .add
@[match_pattern] abbrev ringSub := ringBin .sub
@[match_pattern] abbrev ringMul := ringBin .mul

end SurfExpr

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
    (h1 : FIPGrade.SubFIP a b) (h2 : FIPGrade.SubFIP b c) : FIPGrade.SubFIP a c :=
  FIPGrade.sub_trans h1 h2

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

export Aurora.Meta.LinearFrame
  (SubCtx subCtxRefl subCtxUnused subCtxDeltaVar subCtxSplit subCtxExpr subCtxTerm
   subCtxEnv evalExpr_subCtxExpr_eq evalSem_subCtxTerm_eq)

namespace SubCtx
export Aurora.Meta.LinearFrame.SubCtx
  (nil cons rec recOn casesOn brecOn below noConfusion noConfusionType
   brecOn.eq cons.congr_simp cons.inj cons.injEq)
end SubCtx

theorem supply_ne_bot {d g : FIPGrade} (hd : d ≠ .bot)
    (hs : FIPGrade.SubFIP d g) : g ≠ .bot := by
  intro h
  subst g
  cases d <;> first | exact hd rfl | cases hs

/-- Reuse a valid split to route the entire context into a computation,
leaving only erased slots for its return continuation. -/
@[expose] def splitAllLeft {Sig : AlgSig} :
    {Δ₁ Δ₂ Δ : List (BindEntry Sig)} → SplitCtx Δ₁ Δ₂ Δ → SplitCtx Δ (zeroizeCtx Δ) Δ
  | _, _, _, .nil => .nil
  | _, _, _, .cons hNb hSub rest =>
    .cons (by rw [grade_add_zero_right]; exact supply_ne_bot hNb hSub)
      (by rw [grade_add_zero_right]; exact FIPGrade.sub_refl _) (splitAllLeft rest)

/-- In fill and loop terms the input and result share a label. Lift only
the returned value, forwarding it exactly once after the computation. -/
@[expose] def liftFillResult {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ₁ Δ₂ Δ : List (BindEntry Sig)} {pIn pOut : Nat} {ty : Ty Sig}
    {s₁ s₂ : SecrecyLabel} (hLe : s₁.le s₂ = true) (sp : SplitCtx Δ₁ Δ₂ Δ)
    (t : Term Sig Φ Δ pIn pOut ty s₁) : Term Sig Φ Δ pIn pOut ty s₂ :=
  match s₁, s₂ with
  | .pub, .pub => t
  | .hid, .hid => t
  | .pub, .hid =>
    .letPhi (splitAllLeft sp) t
      (.ret (Nat.le_refl _) (.phiVar (.here rfl) (unusedOfZeroized _)))
  | .hid, .pub => nomatch hLe

/-- Keeping the input label as an index allows structural recursion on
`Term`, so the generated elaboration certificates reduce in the kernel. -/
@[expose] def liftTermSec {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {ty : Ty Sig} {s₁ s₂ : SecrecyLabel}
    (hLe : s₁.le s₂ = true) :
    Term Sig Φ Δ pIn pOut ty s₁ → Option (Term Sig Φ Δ pIn pOut ty s₂)
  | .ret hPh e => some (.ret hPh (.weakenSec hLe e))
  | .letNeed g hg sp rhs body =>
    (liftTermSec hLe body).map (.letNeed g hg sp rhs)
  | .letPhi sp rhs body =>
    (liftTermSec hLe body).map (.letPhi sp rhs)
  | .letPair g₁ g₂ hg₁ hg₂ sp scrut body =>
    (liftTermSec hLe body).map (.letPair g₁ g₂ hg₁ hg₂ sp scrut)
  | .shiftCommit hld tag g hg sp rhs body =>
    (liftTermSec hLe body).map (.shiftCommit hld tag g hg sp rhs)
  | .memLoad spc w g hg sp addr body =>
    (liftTermSec hLe body).map (.memLoad spc w g hg sp addr)
  | .memStore spc w spAV spR addr val body =>
    (liftTermSec hLe body).map (.memStore spc w spAV spR addr val)
  | .specCapCheck bank req sp cap onPass =>
    (liftTermSec hLe onPass).map (.specCapCheck bank req sp cap)
  | .gammaMux sp cond tBr eBr =>
    match liftTermSec hLe tBr, liftTermSec hLe eBr with
    | some t', some e' => some (.gammaMux sp cond t' e')
    | _, _ => none
  | .caseSum g₁ g₂ hg₁ hg₂ sp scrut l r => do
    return .caseSum g₁ g₂ hg₁ hg₂ sp scrut (← liftTermSec hLe l) (← liftTermSec hLe r)
  | .parkCut sIdx gen dTag negD expP dWs hPh posW =>
    some (.parkCut sIdx gen dTag negD expP dWs hPh (.weakenSec hLe posW))
  | .squeezeChallenge r hAdv codec body =>
    (liftTermSec hLe body).map (.squeezeChallenge r hAdv codec)
  | .readReg r g hg body => (liftTermSec hLe body).map (.readReg r g hg)
  | .readPc g hg body => (liftTermSec hLe body).map (.readPc g hg)
  | .parCommit spRP spR rws npc uPc body =>
    (liftTermSec hLe body).map (.parCommit spRP spR rws npc uPc)
  | .bridgeCut r₁ r₂ g₁ g₂ hg₁ hg₂ sp bits body =>
    (liftTermSec hLe body).map (.bridgeCut r₁ r₂ g₁ g₂ hg₁ hg₂ sp bits)
  | t@(.thetaLoop _ sp _ _ _) => some (liftFillResult hLe sp t)
  | t@(.fillCut _ _ _ _ sp _ _ _ _) => some (liftFillResult hLe sp t)

/-- Equal labels preserve the original term, including nested cut resumptions. -/
@[expose] def weakenTermSec {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {ty : Ty Sig} {s₁ s₂ : SecrecyLabel}
    (hLe : s₁.le s₂ = true) (t : Term Sig Φ Δ pIn pOut ty s₁) :
    Option (Term Sig Φ Δ pIn pOut ty s₂) :=
  match s₁, s₂ with
  | .pub, .pub => some t
  | .hid, .hid => some t
  | .pub, .hid => liftTermSec rfl t
  | .hid, .pub => nomatch hLe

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
@[expose] def surfTyEq (a b : SurfTy) : Bool := decide (a = b)

theorem eq_of_surfTyEq {a b : SurfTy} (h : surfTyEq a b = true) : a = b :=
  of_decide_eq_true h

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

/-- The exact binder test on a mux succeeds precisely when both arms
have a single-use demand. In particular, no nested join can hide a drop. -/
theorem gradeJoin_exact_iff (a b : FIPGrade) :
    FIPGrade.subB (gradeJoin a b) .linExact = true ↔
      FIPGrade.subB a .linExact = true ∧ FIPGrade.subB b .linExact = true := by
  cases a <;> cases b <;> decide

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

section
open Aurora.Meta.LinearFrame (subCtxEnv_cons subCtxEnv_restrict)
open Aurora.Meta.PolarizedMetatheory (Valuation restrictEnv)

variable {δs : DeltaScope} {d₁ d₂ : List FIPGrade} {Φ : List (Ty stdAlgSig × SecrecyLabel)}
  {p q r : Nat} {a b : Ty stdAlgSig} {s t : SecrecyLabel}

/-- The two coercions in `elabMux` keep each branch's meaning when the
evaluation environment supplies the join of their inferred demands. -/
theorem JoinSubCtxPair.evalSem_arms (j : JoinSubCtxPair δs d₁ d₂)
    (φ : PhiEnv Φ) (ρ : Valuation stdAlgSig) (st : MachineState)
    (l : Term stdAlgSig Φ (withDemands δs d₁) p q a s)
    (k : Term stdAlgSig Φ (withDemands δs d₂) p r b t) :
    let δ := restrictEnv ρ (withDemands δs (joinDemandsFor δs d₁ d₂))
    evalSem φ δ st (subCtxTerm j.subL l) = evalSem φ (restrictEnv ρ (withDemands δs d₁)) st l ∧
    evalSem φ δ st (subCtxTerm j.subR k) = evalSem φ (restrictEnv ρ (withDemands δs d₂)) st k := by
  simp only [evalSem_subCtxTerm_eq, subCtxEnv_restrict, and_self]

/-- `elabCase` also introduces a distinct payload slot in each branch.
Widening the common tail preserves both evaluations for every payload. -/
theorem JoinSubCtxPair.evalSem_payloads (j : JoinSubCtxPair δs d₁ d₂)
    (φ : PhiEnv Φ) (ρ : Valuation stdAlgSig) (st : MachineState)
    {u v : Ty stdAlgSig} {g h : FIPGrade} {z : SecrecyLabel}
    (x : EntryDenote ⟨u, g, z⟩) (y : EntryDenote ⟨v, h, z⟩)
    (l : Term stdAlgSig Φ (⟨u, g, z⟩ :: withDemands δs d₁) p q a s)
    (k : Term stdAlgSig Φ (⟨v, h, z⟩ :: withDemands δs d₂) p r b t) :
    let δ := restrictEnv ρ (withDemands δs (joinDemandsFor δs d₁ d₂))
    evalSem φ (.cons x δ) st (subCtxTerm (.cons (FIPGrade.sub_refl g) j.subL) l) =
      evalSem φ (.cons x (restrictEnv ρ (withDemands δs d₁))) st l ∧
    evalSem φ (.cons y δ) st (subCtxTerm (.cons (FIPGrade.sub_refl h) j.subR) k) =
      evalSem φ (.cons y (restrictEnv ρ (withDemands δs d₂))) st k := by
  simp only [evalSem_subCtxTerm_eq, subCtxEnv_cons, subCtxEnv_restrict, and_self]

end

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


end Aurora.Surface.Core
