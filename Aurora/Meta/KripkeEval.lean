module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Meta.KripkeSyntax
public import Aurora.Meta.PolyTrace

/-!
# Evaluation in future object contexts

Object renamings act on free syntax. A separate level bound tracks how many
committed wires are available. A closure must accept arguments in *every*
future world, including under both kinds of binder. The pointwise reference
interpreter below has ordinary mathematical functions and no wire store.
-/

public section

-- Use direct eliminators, avoiding the dependency of sparse dispatch on Nat.land.
set_option backward.match.sparseCases false

namespace Aurora.Meta.HigherOrderNbe

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Proof.MBP
open Aurora.Meta.Stage
open Aurora.Meta.ContextualDeLaM


@[expose] def HoSemAt (Sig : AlgSig) (Φ : IntCtx Sig) (k : Nat) : HoMTy Sig → Type
  | .mUnit       => Unit
  | .mBool       => Bool
  | .mNat        => Nat
  | .mWord64     => BitVec 64
  | .mRing r     => Sig.Carrier r
  | .mRingDict r => RingDictVal (Sig.Carrier r)
  | .mProd a b => HoSemAt Sig Φ k a × HoSemAt Sig Φ k b
  | .mSum a b => Sum (HoSemAt Sig Φ k a) (HoSemAt Sig Φ k b)
  | .mArr a b => ∀ {Ψ l}, PhiRen Φ Ψ → k ≤ l → HoSemAt Sig Ψ l a → HoSemAt Sig Ψ l b
  | .code t => Term Sig Φ [] 0 0 t .pub
  | .pureCode t => Expr Sig Φ [] t .pub
  | .hubAtom .. => Fin k
  | .polyGen r s t => PolyGen Φ k r s t
  | .box Ψ Δ p q a s => Term Sig Ψ Δ p q a s

abbrev HoSem (Sig : AlgSig) (Φ : IntCtx Sig) := HoSemAt Sig Φ 0
abbrev KripkeArr (Sig : AlgSig) (Φ : IntCtx Sig) (a b : HoMTy Sig) :=
  HoSem Sig Φ (.mArr a b)

@[expose] def HoDen (Sig : AlgSig) : HoMTy Sig → Type
  | .mUnit       => Unit
  | .mBool       => Bool
  | .mNat        => Nat
  | .mWord64     => BitVec 64
  | .mRing r     => Sig.Carrier r
  | .mRingDict r => RingDictVal (Sig.Carrier r)
  | .mProd a b => HoDen Sig a × HoDen Sig b
  | .mSum a b => Sum (HoDen Sig a) (HoDen Sig b)
  | .mArr a b => HoDen Sig a → HoDen Sig b
  | .code t => MachineState → StepOutcome t.denote × StepObs
  | .pureCode t => t.denote
  | .polyGen _ _ t => PolyDen t.denote
  | .hubAtom r _ => Sig.Carrier r
  | .box Ψ Δ p q a s => Term Sig Ψ Δ p q a s

variable {Sig : AlgSig} {Φ Ψ : IntCtx Sig} {k l : Nat}
  {τ : HoMTy Sig} {Γ : List (HoMTy Sig)}

inductive MetaEnv (D : HoMTy Sig → Type) : List (HoMTy Sig) → Type where
  | nil : MetaEnv D []
  | cons {a Γ} (x : D a) (xs : MetaEnv D Γ) : MetaEnv D (a :: Γ)

@[expose] def MetaEnv.get {Γ : List (HoMTy Sig)} {τ : HoMTy Sig} {D : HoMTy Sig → Type} :
    MetaEnv D Γ → HoMVar Sig Γ τ → D τ
  | .cons x _, .here => x
  | .cons _ xs, .there v => xs.get v

abbrev HoSemEnvAt (Sig : AlgSig) (Φ : IntCtx Sig) (k : Nat) := MetaEnv (HoSemAt Sig Φ k)
abbrev HoSemEnv (Sig : AlgSig) (Φ : IntCtx Sig) := HoSemEnvAt Sig Φ 0
abbrev HoDenEnv (Sig : AlgSig) := MetaEnv (HoDen Sig)

@[expose] def wkAt (ρ : PhiRen Φ Ψ) (h : k ≤ l) :
    (a : HoMTy Sig) → HoSemAt Sig Φ k a → HoSemAt Sig Ψ l a
  | .mUnit, v | .mBool, v | .mNat, v | .mWord64, v | .mRing _, v | .mRingDict _, v
  | .box .., v => v
  | .mProd a b, v => (wkAt ρ h a v.1, wkAt ρ h b v.2)
  | .mSum a b, v => Sum.map (wkAt ρ h a) (wkAt ρ h b) v
  | .mArr _ _, f => fun σ h' => f (σ.comp ρ) (Nat.le_trans h h')
  | .pureCode _, e => elimBoxExpr copy ρ e
  | .code _, t => walk copy ρ t
  | .hubAtom .., i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩
  | .polyGen .., g => PolyGen.wk ρ h g

@[expose] def wkHoSem (ρ : PhiRen Φ Ψ) (x : HoSem Sig Φ τ) : HoSem Sig Ψ τ :=
  wkAt ρ (Nat.le_refl 0) τ x

@[expose] def wkEnv {Γ : List (HoMTy Sig)} (ρ : PhiRen Φ Ψ) (h : k ≤ l) :
    HoSemEnvAt Sig Φ k Γ → HoSemEnvAt Sig Ψ l Γ
  | .nil => .nil
  | .cons (a := a) x xs => .cons (wkAt ρ h a x) (wkEnv ρ h xs)

/-- Evaluate the syntax from Φ under its current substitution ι into Ψ.
In particular codeLet lifts ι for the syntax and drops the new variable
when transporting the *old* meta environment. -/
@[expose] def evalAt {Φ Ψ : IntCtx Sig} {k : Nat} {Γ : List (HoMTy Sig)} {τ : HoMTy Sig}
    (ι : PhiRen Φ Ψ) (ρ : HoSemEnvAt Sig Ψ k Γ) :
    HoMTerm Sig Φ Γ τ → HoSemAt Sig Ψ k τ
  | .var v => ρ.get v
  | .litUnit => ()
  | .litBool b => b
  | .litNat n => n
  | .addNat a b => Nat.add (evalAt ι ρ a) (evalAt ι ρ b)
  | .litWord64 w => w
  | .mixWord64 a b => journalMix64 (evalAt ι ρ a) (evalAt ι ρ b)
  | .litRing _ x => x
  | .ringDictOf r => RingDictVal.ofModel (Sig.ring r)
  | .dictZero d => (evalAt ι ρ d).zero
  | .dictOne d => (evalAt ι ρ d).one
  | .dictAdd d a b => (evalAt ι ρ d).add (evalAt ι ρ a) (evalAt ι ρ b)
  | .dictNeg d a => (evalAt ι ρ d).neg (evalAt ι ρ a)
  | .dictMul d a b => (evalAt ι ρ d).mul (evalAt ι ρ a) (evalAt ι ρ b)
  | .lam body => fun σ h x => evalAt (σ.comp ι) (.cons x (wkEnv σ h ρ)) body
  | .app fn arg => evalAt ι ρ fn (.refl Ψ) (Nat.le_refl k) (evalAt ι ρ arg)
  | .pair a b => (evalAt ι ρ a, evalAt ι ρ b)
  | .fst p => (evalAt ι ρ p).1
  | .snd p => (evalAt ι ρ p).2
  | .inl x => .inl (evalAt ι ρ x)
  | .inr y => .inr (evalAt ι ρ y)
  | .caseSum scrut onL onR =>
    Sum.elim (fun x => evalAt ι (.cons x ρ) onL)
      (fun y => evalAt ι (.cons y ρ) onR) (evalAt ι ρ scrut)
  | .iteBool cond tBr eBr =>
    if (show Bool from evalAt ι ρ cond) then evalAt ι ρ tBr else evalAt ι ρ eBr
  | .foldNat n init step => iterateN n (evalAt ι ρ step (.refl Ψ) (Nat.le_refl k)) (evalAt ι ρ init)
  | .codePhiVar v => PolyGen.input (ι.var v)
  | .codeConst c => PolyGen.const (evalAt ι ρ c)
  | .codeHub x => PolyGen.hub (evalAt ι ρ x)
  | .codeNeg x => PolyGen.neg (evalAt ι ρ x)
  | .codeScale c x => PolyGen.scale (evalAt ι ρ c) (evalAt ι ρ x)
  | .codePair x y => PolyGen.pair (evalAt ι ρ x) (evalAt ι ρ y)
  | .codeBin op tl tr x y => PolyGen.bin op tl tr (evalAt ι ρ x) (evalAt ι ρ y)
  | .codeLetHub (r := r) (sec := s) tag rhs body =>
    PolyGen.letHub tag (evalAt ι ρ rhs) fun {_ _} σ h i =>
      evalAt (σ.comp ι) (.cons (a := .hubAtom r s) i (wkEnv σ h ρ)) body
  | .ifZeroNat n yes no =>
    if (show Nat from evalAt ι ρ n) == 0 then evalAt ι ρ yes else evalAt ι ρ no
  | .splice σ x => walk copy (woodRen (ι.comp σ)) (evalAt ι ρ x)
  | .codeLet rhs body _ => .letPhi .nil (evalAt ι ρ rhs)
      (evalAt ι.lift (wkEnv .wk (Nat.le_refl k) ρ) body)
  | .boxQuote t => t
  | .boxMap x => (optimizeOpenBoxTerm ⟨evalAt ι ρ x⟩).unbox
  | .boxInspect f x => foldBoxTerm f (evalAt ι ρ x)
  | .boxLetPhi sp rhs body _ => .letPhi sp (evalAt ι ρ rhs) (evalAt ι ρ body)
  | .boxGammaMux sp c x y => .gammaMux sp c (evalAt ι ρ x) (evalAt ι ρ y)
  | .codeQuote e => elimBoxExpr copy ι e

@[expose] def evalHoM (ρ : HoSemEnv Sig Φ Γ) (t : HoMTerm Sig Φ Γ τ) : HoSem Sig Φ τ :=
  evalAt (.refl Φ) ρ t

/-- Denote variables at their actual value. A let-bound hub is just the
mathematical value of its right-hand side. This interpreter does not
compile, allocate slots or execute a polynomial generator. -/
@[expose] def denoteHoM {Φ : IntCtx Sig} {Γ : List (HoMTy Sig)} {τ : HoMTy Sig}
    (φ : PhiEnv Φ) (ρ : HoDenEnv Sig Γ) :
    HoMTerm Sig Φ Γ τ → HoDen Sig τ
  | .var v => ρ.get v
  | .litUnit => ()
  | .litBool b => b
  | .litNat n => n
  | .addNat a b => Nat.add (denoteHoM φ ρ a) (denoteHoM φ ρ b)
  | .litWord64 w => w
  | .mixWord64 a b => journalMix64 (denoteHoM φ ρ a) (denoteHoM φ ρ b)
  | .litRing _ x => x
  | .ringDictOf r => RingDictVal.ofModel (Sig.ring r)
  | .dictZero d => (denoteHoM φ ρ d).zero
  | .dictOne d => (denoteHoM φ ρ d).one
  | .dictAdd d a b => (denoteHoM φ ρ d).add (denoteHoM φ ρ a) (denoteHoM φ ρ b)
  | .dictNeg d a => (denoteHoM φ ρ d).neg (denoteHoM φ ρ a)
  | .dictMul d a b => (denoteHoM φ ρ d).mul (denoteHoM φ ρ a) (denoteHoM φ ρ b)
  | .lam body => fun x => denoteHoM φ (.cons x ρ) body
  | .app fn arg => (denoteHoM φ ρ fn) (denoteHoM φ ρ arg)
  | .pair a b => (denoteHoM φ ρ a, denoteHoM φ ρ b)
  | .fst p => (denoteHoM φ ρ p).1
  | .snd p => (denoteHoM φ ρ p).2
  | .inl x => .inl (denoteHoM φ ρ x)
  | .inr y => .inr (denoteHoM φ ρ y)
  | .caseSum scrut onL onR =>
    Sum.elim (fun x => denoteHoM φ (.cons x ρ) onL)
      (fun y => denoteHoM φ (.cons y ρ) onR) (denoteHoM φ ρ scrut)
  | .iteBool cond tBr eBr =>
    if (show Bool from denoteHoM φ ρ cond) then denoteHoM φ ρ tBr else denoteHoM φ ρ eBr
  | .foldNat n init step => iterateN n (denoteHoM φ ρ step) (denoteHoM φ ρ init)
  | .codePhiVar v => ⟨lookupPhi φ v, .pure 1⟩
  | .codeConst c => ⟨denoteHoM φ ρ c, .pure 0⟩
  | .codeHub x => ⟨denoteHoM φ ρ x, .hub⟩
  | .codeNeg (r := r) x =>
    let a := denoteHoM φ ρ x
    ⟨(Sig.ring r).neg a.value, a.plan⟩
  | .codeScale (r := r) c x =>
    let a := denoteHoM φ ρ x
    ⟨(Sig.ring r).mul (denoteHoM φ ρ c) a.value, a.plan⟩
  | .codePair x y =>
    let a := denoteHoM φ ρ x
    let b := denoteHoM φ ρ y
    ⟨(a.value, b.value), a.plan.pair b.plan⟩
  | .codeBin (r := r) op tl tr x y =>
    let a := denoteHoM φ ρ x
    let b := denoteHoM φ ρ y
    ⟨evalAlgBin r op a.value b.value, .bin op tl tr (Sig.encodeWords r a.value)
      (Sig.encodeWords r b.value) a.plan b.plan⟩
  | .codeLetHub (r := r) (sec := s) tag rhs body =>
    let x := denoteHoM φ ρ rhs
    let b := denoteHoM φ (.cons (a := .hubAtom r s) x.value ρ) body
    ⟨b.value, .letHub tag (Sig.encodeWords r x.value) x.plan b.plan⟩
  | .ifZeroNat n yes no =>
    if (show Nat from denoteHoM φ ρ n) == 0 then denoteHoM φ ρ yes else denoteHoM φ ρ no
  | .splice σ x => fun st => evalSem (σ.pull φ) .nil st (denoteHoM φ ρ x)
  | .codeLet (a := a) rhs body _ => fun st =>
    let (out, obs) := denoteHoM φ ρ rhs st
    match out with
    | .trapped reason stopped => (.trapped reason stopped, obs)
    | .ok v next =>
      let (ans, more) := denoteHoM (.cons (ty := a) (sec := .pub) v φ) ρ body next
      (ans, StepObs.append obs more)
  | .boxQuote t => t
  | .boxMap x => (optimizeOpenBoxTerm ⟨denoteHoM φ ρ x⟩).unbox
  | .boxInspect f x => foldBoxTerm f (denoteHoM φ ρ x)
  | .boxLetPhi sp rhs body _ => .letPhi sp (denoteHoM φ ρ rhs) (denoteHoM φ ρ body)
  | .boxGammaMux sp c x y => .gammaMux sp c (denoteHoM φ ρ x) (denoteHoM φ ρ y)
  | .codeQuote e => evalExpr φ .nil e

@[expose] def stageHoM {r : Sig.Regime} {s : SecrecyLabel} {a : Ty Sig}
    (p : Nat) (holder : CommitHolder) (t : HoMTerm Sig Φ [] (.polyGen r s a)) :
    Term Sig Φ [] p p a s :=
  PolyGen.stage p holder (evalHoM .nil t)

end Aurora.Meta.HigherOrderNbe
