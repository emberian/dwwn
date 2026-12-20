module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Meta.FrameWeakening

/-!
# Changing linear supply

A single witness for the surface elaborator and the core metatheory.
Expression and term coercions only traverse as far as the first split.
Denotations commute with weakening for arbitrary physical environments.
-/

public section

set_option backward.match.sparseCases false

namespace Aurora.Meta.LinearFrame

open Aurora.Core Aurora.Core.Syntax

/-! ## Pointwise widening of a graded context

After the first split on a path, the children retain exactly their original
demands. Only the proof that their sum fits the available supply changes.
This also covers the loop step and the nested splits of a parallel commit.
-/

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
termination_by structural Δ => Δ

@[expose] def subCtxUnused {Sig : AlgSig} :
    {Δ₁ Δ₂ : List (BindEntry Sig)} → SubCtx Δ₁ Δ₂ → UnusedCtx Δ₁ → UnusedCtx Δ₂
  | _, _, .nil, .nil => .nil
  | _, _, .cons hSub rest, .cons hZ uRest =>
    .cons (FIPGrade.sub_trans hZ hSub) (subCtxUnused rest uRest)
termination_by structural _ _ sub _ => sub

@[expose] def subCtxDeltaVar {Sig : AlgSig} {ty : Ty Sig} {sec : SecrecyLabel} :
    {Δ₁ Δ₂ : List (BindEntry Sig)} → SubCtx Δ₁ Δ₂ → DeltaVar Δ₁ ty sec → DeltaVar Δ₂ ty sec
  | _, _, .cons hSub rest, .here hLin hSec uRest =>
    .here (FIPGrade.sub_trans hLin hSub) hSec (subCtxUnused rest uRest)
  | _, _, .cons hSub rest, .there hDrop vRest =>
    .there (FIPGrade.sub_trans hDrop hSub) (subCtxDeltaVar rest vRest)
termination_by structural _ _ sub _ => sub

@[expose] def subCtxSplit {Sig : AlgSig} {ΔL ΔR : List (BindEntry Sig)} :
    {Δ₁ Δ₂ : List (BindEntry Sig)} → SubCtx Δ₁ Δ₂ → SplitCtx ΔL ΔR Δ₁ → SplitCtx ΔL ΔR Δ₂
  | _, _, .nil, .nil => .nil
  | _, _, .cons hSub rest, .cons hNb hS spRest =>
    .cons hNb (FIPGrade.sub_trans hS hSub) (subCtxSplit rest spRest)
termination_by structural _ _ sub _ => sub

@[expose] def subCtxExpr {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {ty : Ty Sig} {sec : SecrecyLabel}
    {Δ₁ Δ₂ : List (BindEntry Sig)} (hSub : SubCtx Δ₁ Δ₂) :
    Expr Sig Φ Δ₁ ty sec → Expr Sig Φ Δ₂ ty sec
  | .litUnit u => .litUnit (subCtxUnused hSub u)
  | .litBool b u => .litBool b (subCtxUnused hSub u)
  | .litWord v u => .litWord v (subCtxUnused hSub u)
  | .litAddr a u => .litAddr a (subCtxUnused hSub u)
  | .litCap c u => .litCap c (subCtxUnused hSub u)
  | .litAlg r x u => .litAlg r x (subCtxUnused hSub u)
  | .phiVar v u => .phiVar v (subCtxUnused hSub u)
  | .deltaVar v => .deltaVar (subCtxDeltaVar hSub v)
  | .weakenSec hLe e => .weakenSec hLe (subCtxExpr hSub e)
  | .bvBin op sp a b => .bvBin op (subCtxSplit hSub sp) a b
  | .bvUlt sp a b => .bvUlt (subCtxSplit hSub sp) a b
  | .wordToAddr e => .wordToAddr (subCtxExpr hSub e)
  | .addrOffset off e => .addrOffset off (subCtxExpr hSub e)
  | .algNeg e => .algNeg (subCtxExpr hSub e)
  | .algScale k e => .algScale k (subCtxExpr hSub e)
  | .algBin op sp a b => .algBin op (subCtxSplit hSub sp) a b
  | .pair sp a b => .pair (subCtxSplit hSub sp) a b
  | .inl e => .inl (subCtxExpr hSub e)
  | .inr e => .inr (subCtxExpr hSub e)
  | .readCommitted e => .readCommitted (subCtxExpr hSub e)
  | .virtLift deg e => .virtLift deg (subCtxExpr hSub e)
  | .virtPullbackLin w e => .virtPullbackLin w (subCtxExpr hSub e)
  | .virtAdd sp u v => .virtAdd (subCtxSplit hSub sp) u v
  | .virtMul sp u v => .virtMul (subCtxSplit hSub sp) u v
  | .forceVirt e => .forceVirt (subCtxExpr hSub e)
termination_by structural e => e

@[expose] def subCtxTerm {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {pIn pOut : Nat} {ty : Ty Sig} {sec : SecrecyLabel}
    {Δ₁ Δ₂ : List (BindEntry Sig)} (hSub : SubCtx Δ₁ Δ₂) :
    Term Sig Φ Δ₁ pIn pOut ty sec → Term Sig Φ Δ₂ pIn pOut ty sec
  | .ret hPh e => .ret hPh (subCtxExpr hSub e)
  | .letNeed g hg sp rhs body => .letNeed g hg (subCtxSplit hSub sp) rhs body
  | .letPhi sp rhs body => .letPhi (subCtxSplit hSub sp) rhs body
  | .letPair g₁ g₂ hg₁ hg₂ sp scrut body =>
    .letPair g₁ g₂ hg₁ hg₂ (subCtxSplit hSub sp) scrut body
  | .shiftCommit hld tag g hg sp rhs body =>
    .shiftCommit hld tag g hg (subCtxSplit hSub sp) rhs body
  | .squeezeChallenge r hAdv dec body =>
    .squeezeChallenge r hAdv dec (subCtxTerm hSub body)
  | .readReg r g hg body =>
    .readReg r g hg (subCtxTerm (.cons (FIPGrade.sub_refl g) hSub) body)
  | .readPc g hg body =>
    .readPc g hg (subCtxTerm (.cons (FIPGrade.sub_refl g) hSub) body)
  | .memLoad spc w g hg sp addr body =>
    .memLoad spc w g hg (subCtxSplit hSub sp) addr body
  | .memStore spc w spAV spR addr val body =>
    .memStore spc w spAV (subCtxSplit hSub spR) addr val body
  | .specCapCheck bank req sp cap onPass =>
    .specCapCheck bank req (subCtxSplit hSub sp) cap onPass
  | .parCommit spRP spR rws npc uPc body =>
    .parCommit spRP (subCtxSplit hSub spR) rws npc uPc body
  | .caseSum g j h i sp x l r =>
    .caseSum g j h i (subCtxSplit hSub sp) x l r
  | .gammaMux sp cond tBr eBr =>
    .gammaMux (subCtxSplit hSub sp) cond tBr eBr
  | .thetaLoop fuel sp init step cont =>
    .thetaLoop fuel (subCtxSplit hSub sp) init step cont
  | .bridgeCut r₁ r₂ g₁ g₂ hg₁ hg₂ sp bits body =>
    .bridgeCut r₁ r₂ g₁ g₂ hg₁ hg₂ (subCtxSplit hSub sp) bits body
  | .parkCut sIdx gen dTag negD expP dWs hPh posW =>
    .parkCut sIdx gen dTag negD expP dWs hPh (subCtxExpr hSub posW)
  | .fillCut g₁ g₂ hg₁ hg₂ sp₁ sp₂ half plug body =>
    .fillCut g₁ g₂ hg₁ hg₂ (subCtxSplit hSub sp₁) sp₂ half plug body
termination_by structural t => t

end Aurora.Meta.LinearFrame

namespace Aurora.Meta.PolarizedMetatheory

open Aurora.Core Aurora.Core.Syntax

/-! Keep the original coercion API, including the split-first argument order. -/

export Aurora.Meta.LinearFrame
  (SubCtx subCtxRefl subCtxUnused subCtxDeltaVar subCtxSplit subCtxExpr subCtxTerm)


abbrev coerceUnusedCtx {Sig : AlgSig} {Δ₁ Δ₂ : List (BindEntry Sig)} :
    SubCtx Δ₁ Δ₂ → UnusedCtx Δ₁ → UnusedCtx Δ₂ :=
  subCtxUnused

abbrev coerceDeltaVar {Sig : AlgSig} {ty : Ty Sig} {sec : SecrecyLabel}
    {Δ₁ Δ₂ : List (BindEntry Sig)} :
    SubCtx Δ₁ Δ₂ → DeltaVar Δ₁ ty sec → DeltaVar Δ₂ ty sec :=
  subCtxDeltaVar

abbrev coerceSplitCtx {Sig : AlgSig} {Δ₁ Δ₂ Δ Δ' : List (BindEntry Sig)}
    (sp : SplitCtx Δ₁ Δ₂ Δ) (sub : SubCtx Δ Δ') : SplitCtx Δ₁ Δ₂ Δ' :=
  subCtxSplit sub sp

abbrev coerceExpr {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ₁ Δ₂ : List (BindEntry Sig)} {ty : Ty Sig} {sec : SecrecyLabel}
    (sub : SubCtx Δ₁ Δ₂) : Expr Sig Φ Δ₁ ty sec → Expr Sig Φ Δ₂ ty sec :=
  subCtxExpr sub

section
variable {S : AlgSig} {Φ : List (Ty S × SecrecyLabel)}
  {D L R F T : List (BindEntry S)} {a b : Ty S} {s t : SecrecyLabel}

/-- A common valuation for the two sides of a split. Zero slots in the
physical environments still contain only unit. -/
abbrev Valuation (S : AlgSig) := Nat → (a : Ty S) → a.denote

@[expose] def restrictEnv (ρ : Valuation S) : (Δ : List (BindEntry S)) → DeltaEnv Δ
  | [] => .nil
  | ⟨ty, g, _⟩ :: rest =>
    .cons (mkEntryVal g (ρ 0 ty)) (restrictEnv (fun i => ρ (i+1)) rest)
termination_by structural Δ => Δ

theorem split_mkEntry (x : a.denote) {l r g : FIPGrade}
    (hn : l.add r ≠ .bot) (hs : FIPGrade.SubFIP (l.add r) g) :
    splitEntryVal (ty := a) (sec := s) hn hs (mkEntryVal g x) =
      (mkEntryVal l x, mkEntryVal r x) := by
  apply Prod.ext
  · cases hl : (l == .zero) with
    | true => unfold splitEntryVal mkEntryVal; dsimp only; rw [dite_eq_left hl, dite_eq_left hl]
    | false =>
      unfold splitEntryVal mkEntryVal
      dsimp only
      have hg := split_left_nonzero hl hn hs
      rw [dite_eq_right (Bool.eq_false_iff.mp hl), dite_eq_right (Bool.eq_false_iff.mp hg),
        dite_eq_right (Bool.eq_false_iff.mp hl), cast_cast]
  · cases hr : (r == .zero) with
    | true => unfold splitEntryVal mkEntryVal; dsimp only; rw [dite_eq_left hr, dite_eq_left hr]
    | false =>
      unfold splitEntryVal mkEntryVal
      dsimp only
      have hg := split_right_nonzero hr hn hs
      rw [dite_eq_right (Bool.eq_false_iff.mp hr), dite_eq_right (Bool.eq_false_iff.mp hg),
        dite_eq_right (Bool.eq_false_iff.mp hr), cast_cast]

theorem restrict_split (sp : SplitCtx L R D) (ρ : Valuation S) :
    splitDeltaEnv sp (restrictEnv ρ D) = (restrictEnv ρ L, restrictEnv ρ R) := by
  induction sp generalizing ρ with
  | nil => rfl
  | cons hn hs sp ih =>
    simp only [restrictEnv, splitDeltaEnv, split_mkEntry, ih]

theorem lookup_restrict_here (ρ : Valuation S) {g : FIPGrade}
    (h : FIPGrade.SubFIP .lin g) (l : s.le t = true) (u : UnusedCtx D) :
    lookupDelta (restrictEnv ρ (⟨a,g,s⟩ :: D)) (.here h l u) = ρ 0 a := by
  cases g <;> first | rfl | cases h

theorem lookup_coerce (sub : SubCtx D T) (v : DeltaVar D a s) (ρ : Valuation S) :
    lookupDelta (restrictEnv ρ T) (coerceDeltaVar sub v) =
      lookupDelta (restrictEnv ρ D) v := by
  induction v generalizing T ρ with
  | here => cases sub; simp only [coerceDeltaVar, subCtxDeltaVar, lookup_restrict_here]
  | there h v ih => cases sub; exact ih _ _

theorem eval_coerce (sub : SubCtx D T) (φ : PhiEnv Φ) (ρ : Valuation S)
    (e : Expr S Φ D a s) :
    evalExpr φ (restrictEnv ρ T) (coerceExpr sub e) =
    evalExpr φ (restrictEnv ρ D) e := by
  unfold coerceExpr
  induction e generalizing T <;>
    simp only [subCtxExpr, evalExpr, restrict_split, lookup_coerce, *] <;> rfl

/-- Every physical valuation has a completion. No term can read the
arbitrary coordinates filled in for zero-demand or absent slots. -/
@[expose] def fillAbsent : (ty : Ty S) → ty.denote
  | .unit => ()
  | .bool => false
  | .word w => (0 : BitVec w)
  | .addr => 0#64
  | .cap => (default : CapVal)
  | .alg r => (S.ring r).zero
  | .prod x y => (fillAbsent x, fillAbsent y)
  | .sum x _ => Sum.inl (fillAbsent x)
  | .downPos x => ⟨fillAbsent x, 0⟩
  | .upNeg r => ⟨(S.ring r).zero, 0⟩
  | .sharedNeed x => fillAbsent x
  | .coCut x _ => ⟨0, 0, fillAbsent x, 0, none, none, none⟩
termination_by structural ty => ty

@[expose] def completeEntry (e : BindEntry S) (v : EntryDenote e) : e.ty.denote :=
  if h : (e.grade == .zero) = true then fillAbsent e.ty
  else cast (by simp only [EntryDenote, h, Bool.false_eq_true, ↓reduceIte]) v

@[expose] def completeEnv : {Δ : List (BindEntry S)} → DeltaEnv Δ → Valuation S
  | [], .nil, _, ty => fillAbsent ty
  | e :: _, .cons v _, 0, ty =>
    if h : e.ty = ty then h ▸ completeEntry e v else fillAbsent ty
  | _ :: _, .cons _ δ, i+1, ty => completeEnv δ i ty
termination_by structural _ δ _ _ => δ

theorem restrict_complete (δ : DeltaEnv D) : restrictEnv (completeEnv δ) D = δ := by
  induction δ with
  | nil => rfl
  | @cons e Δ v δ ih =>
    rcases e with ⟨ty,g,sec⟩
    simp only [restrictEnv, completeEnv, ↓reduceDIte]
    change DeltaEnv.cons _ (restrictEnv (completeEnv δ) Δ) = _
    rw [ih]
    cases g <;> rfl

end

end Aurora.Meta.PolarizedMetatheory

namespace Aurora.Meta.LinearFrame

open Aurora.Core Aurora.Core.Syntax
open Aurora.Meta.PolarizedMetatheory

variable {S : AlgSig} {Φ : List (Ty S × SecrecyLabel)}
  {D T L R : List (BindEntry S)} {a : Ty S} {s : SecrecyLabel} {p q : Nat}

/-- Restrict the actual supply, dropping values at zero-demand slots. -/
@[expose] def subCtxEnv {D T : List (BindEntry S)} (sub : SubCtx D T) (δ : DeltaEnv T) : DeltaEnv D :=
  match sub, δ with
  | .nil, .nil => .nil
  | .cons (ty := a) (g₁ := g) (g₂ := h) (sec := s) _ rest, .cons x xs =>
    .cons (mkEntryVal g (completeEntry ⟨a, h, s⟩ x)) (subCtxEnv rest xs)
termination_by structural sub

theorem subCtxEnv_restrict (sub : SubCtx D T) (ρ : Valuation S) :
    subCtxEnv sub (restrictEnv ρ T) = restrictEnv ρ D := by
  induction sub generalizing ρ with
  | nil => rfl
  | @cons a g h s D T hs rest ih =>
    simp only [restrictEnv, subCtxEnv, ih]
    cases g <;> cases h <;> first | rfl | cases hs

theorem subCtxEnv_split (sub : SubCtx D T) (sp : SplitCtx L R D) (δ : DeltaEnv T) :
    splitDeltaEnv (subCtxSplit sub sp) δ = splitDeltaEnv sp (subCtxEnv sub δ) := by
  rw [← restrict_complete δ, subCtxEnv_restrict, restrict_split, restrict_split]

theorem subCtxEnv_cons (sub : SubCtx D T) {g : FIPGrade}
    (x : EntryDenote ⟨a, g, s⟩) (δ : DeltaEnv T) :
    subCtxEnv (.cons (FIPGrade.sub_refl g) sub) (.cons x δ) = .cons x (subCtxEnv sub δ) := by
  cases g <;> rfl

theorem evalExpr_subCtxExpr_eq (sub : SubCtx D T) (φ : PhiEnv Φ) (δ : DeltaEnv T)
    (e : Expr S Φ D a s) :
    evalExpr φ δ (subCtxExpr sub e) = evalExpr φ (subCtxEnv sub δ) e := by
  rw [← restrict_complete δ, subCtxEnv_restrict]
  exact eval_coerce sub φ _ e

/-- The full evaluator, including traps, state and observations, commutes
with context widening even at the binders without an explicit split. -/
theorem evalSem_subCtxTerm_eq (sub : SubCtx D T) (φ : PhiEnv Φ) (δ : DeltaEnv T)
    (st : MachineState) (t : Term S Φ D p q a s) :
    evalSem φ δ st (subCtxTerm sub t) = evalSem φ (subCtxEnv sub δ) st t := by
  induction t generalizing T st with
  | gammaMux sp _ _ _ _ _ | caseSum _ _ _ _ sp _ _ _ _ _ =>
    simp only [subCtxTerm, evalSem]
    rw [subCtxEnv_split sub sp]
  | _ =>
    simp only [subCtxTerm, evalSem, subCtxEnv_split, evalExpr_subCtxExpr_eq, *, subCtxEnv_cons]

end Aurora.Meta.LinearFrame

namespace Aurora.Meta.PolarizedMetatheory
namespace SubCtx
export Aurora.Meta.LinearFrame.SubCtx
  (nil cons rec recOn casesOn brecOn below noConfusion noConfusionType
   brecOn.eq cons.congr_simp cons.inj cons.injEq)
end SubCtx

export Aurora.Meta.LinearFrame (subCtxEnv evalExpr_subCtxExpr_eq evalSem_subCtxTerm_eq)
end Aurora.Meta.PolarizedMetatheory
