module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Meta.Wood

/-!
# Higher-order staging with two distinct object binders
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

/-- First-class Mode-`M_s` polymorphic ring dictionary value (vanishes 100% during NbE). -/
structure RingDictVal (R : Type) where
  zero : R
  one  : R
  add  : R → R → R
  neg  : R → R
  mul  : R → R → R

@[expose] def RingDictVal.ofModel {R : Type} (C : CommRingModel R) : RingDictVal R where
  zero := C.zero
  one  := C.one
  add  := C.add
  neg  := C.neg
  mul  := C.mul

inductive HoMTy (Sig : AlgSig) : Type where
  | mUnit
  | mBool
  | mNat
  | mWord64
  | mRing     (r : Sig.Regime)
  | mRingDict (r : Sig.Regime)
  | mProd     (a b : HoMTy Sig)
  | mSum      (a b : HoMTy Sig)
  | mArr      (dom cod : HoMTy Sig)
  | pureCode  (t : Ty Sig)
  /-- General residual computations include arbitrary lets and effects. -/
  | code      (t : Ty Sig)

  /-- An existing wire, usable many times without generating any code. -/
  | hubAtom (r : Sig.Regime) (sec : SecrecyLabel)
  /-- A virtual computation, indexed by its wire sort, label and answer. -/
  | polyGen (r : Sig.Regime) (sec : SecrecyLabel) (answer : Ty Sig)
  /-- Quoted open syntax with its own object world. The host world need not extend it. -/
  | box (Ψ : IntCtx Sig) (Δ : LinCtx Sig) (p q : Nat) (a : Ty Sig) (s : SecrecyLabel)
  deriving DecidableEq

/-- Derived Mode-`M_s` `StateT` monad type (`S ⇒ A × S`), erased completely by NbE. -/
abbrev HoStateT {Sig : AlgSig} (S A : HoMTy Sig) : HoMTy Sig :=
  .mArr S (.mProd A S)

/-- Derived Mode-`M_s` `WriterT` monad type (`A × W`), erased completely by NbE. -/
abbrev HoWriterT {Sig : AlgSig} (W A : HoMTy Sig) : HoMTy Sig :=
  .mProd A W

/-- Derived Mode-`M_s` `ReaderT` monad type (`E ⇒ A`), erased completely by NbE. -/
abbrev HoReaderT {Sig : AlgSig} (E A : HoMTy Sig) : HoMTy Sig :=
  .mArr E A

/-- Derived Mode-`M_s` `ContT` / CPS monad type (`(A ⇒ R) ⇒ R`), erased completely by NbE. -/
abbrev HoContT {Sig : AlgSig} (R A : HoMTy Sig) : HoMTy Sig :=
  .mArr (.mArr A R) R


/-- The answer type is chosen by the continuation (Kovács §3.2). -/
abbrev HoGenM {Sig : AlgSig} (R : Ty Sig) (A : HoMTy Sig) := HoContT (.code R) A
abbrev HoStateGenM {Sig : AlgSig} (R : Ty Sig) (S A : HoMTy Sig) :=
  HoMTy.mArr S (HoGenM R (.mProd A S))

/-- Predicate separating strictly meta-level `M_s` types (closures, sums, ring dictionaries, monad
stacks) that have NO representation in `Syntax.Ty` from lifted object code types. -/
@[expose] def HoMTy.isMetaOnly {Sig : AlgSig} : HoMTy Sig → Bool
  | .pureCode _ | .code _ => false
  | .polyGen .. | .hubAtom .. => false
  | _ => true

/-- Typed de Bruijn variable into a Mode-`M_s` context `Γ : List (HoMTy Sig)`. -/
inductive HoMVar (Sig : AlgSig) : List (HoMTy Sig) → HoMTy Sig → Type where
  | here  {τ : HoMTy Sig} {Γ : List (HoMTy Sig)} : HoMVar Sig (τ :: Γ) τ
  | there {hd τ : HoMTy Sig} {Γ : List (HoMTy Sig)} (v : HoMVar Sig Γ τ) :
      HoMVar Sig (hd :: Γ) τ
  deriving DecidableEq

/-- Intrinsically-typed higher-order Mode-`M_s` 2LTT meta-calculus over open multi-sorted `Φ`. -/
inductive HoMTerm (Sig : AlgSig) : IntCtx Sig →
    List (HoMTy Sig) → HoMTy Sig → Type where
  | var {Φ Γ τ} (v : HoMVar Sig Γ τ) : HoMTerm Sig Φ Γ τ
  | litUnit   {Φ Γ} : HoMTerm Sig Φ Γ .mUnit
  | litBool   {Φ Γ} (b : Bool) : HoMTerm Sig Φ Γ .mBool
  | litNat    {Φ Γ} (n : Nat) : HoMTerm Sig Φ Γ .mNat
  | addNat    {Φ Γ} (a b : HoMTerm Sig Φ Γ .mNat) : HoMTerm Sig Φ Γ .mNat
  | litWord64 {Φ Γ} (w : BitVec 64) : HoMTerm Sig Φ Γ .mWord64
  | mixWord64 {Φ Γ} (a b : HoMTerm Sig Φ Γ .mWord64) : HoMTerm Sig Φ Γ .mWord64
  | litRing   {Φ Γ} (r : Sig.Regime) (x : Sig.Carrier r) : HoMTerm Sig Φ Γ (.mRing r)
  | ringDictOf {Φ Γ} (r : Sig.Regime) : HoMTerm Sig Φ Γ (.mRingDict r)
  | dictZero {Φ Γ r} (d : HoMTerm Sig Φ Γ (.mRingDict r)) : HoMTerm Sig Φ Γ (.mRing r)
  | dictOne  {Φ Γ r} (d : HoMTerm Sig Φ Γ (.mRingDict r)) : HoMTerm Sig Φ Γ (.mRing r)
  | dictAdd  {Φ Γ r} (d : HoMTerm Sig Φ Γ (.mRingDict r))
      (a b : HoMTerm Sig Φ Γ (.mRing r)) : HoMTerm Sig Φ Γ (.mRing r)
  | dictNeg  {Φ Γ r} (d : HoMTerm Sig Φ Γ (.mRingDict r))
      (a : HoMTerm Sig Φ Γ (.mRing r)) : HoMTerm Sig Φ Γ (.mRing r)
  | dictMul  {Φ Γ r} (d : HoMTerm Sig Φ Γ (.mRingDict r))
      (a b : HoMTerm Sig Φ Γ (.mRing r)) : HoMTerm Sig Φ Γ (.mRing r)
  | lam {Φ Γ dom cod} (body : HoMTerm Sig Φ (dom :: Γ) cod) : HoMTerm Sig Φ Γ (.mArr dom cod)
  | app {Φ Γ dom cod} (fn : HoMTerm Sig Φ Γ (.mArr dom cod))
      (arg : HoMTerm Sig Φ Γ dom) : HoMTerm Sig Φ Γ cod
  | pair {Φ Γ a b} (fst : HoMTerm Sig Φ Γ a) (snd : HoMTerm Sig Φ Γ b) :
      HoMTerm Sig Φ Γ (.mProd a b)
  | fst {Φ Γ a b} (p : HoMTerm Sig Φ Γ (.mProd a b)) : HoMTerm Sig Φ Γ a
  | snd {Φ Γ a b} (p : HoMTerm Sig Φ Γ (.mProd a b)) : HoMTerm Sig Φ Γ b
  | inl {Φ Γ a b} (x : HoMTerm Sig Φ Γ a) : HoMTerm Sig Φ Γ (.mSum a b)
  | inr {Φ Γ a b} (y : HoMTerm Sig Φ Γ b) : HoMTerm Sig Φ Γ (.mSum a b)
  | caseSum {Φ Γ a b c} (scrut : HoMTerm Sig Φ Γ (.mSum a b))
      (onLeft : HoMTerm Sig Φ (a :: Γ) c) (onRight : HoMTerm Sig Φ (b :: Γ) c) :
      HoMTerm Sig Φ Γ c
  | iteBool {Φ Γ τ} (cond : HoMTerm Sig Φ Γ .mBool)
      (tBr eBr : HoMTerm Sig Φ Γ τ) : HoMTerm Sig Φ Γ τ
  | foldNat {Φ Γ τ} (n : Nat) (init : HoMTerm Sig Φ Γ τ)
      (step : HoMTerm Sig Φ Γ (.mArr τ τ)) : HoMTerm Sig Φ Γ τ

  | codePhiVar {Φ Γ r sec} (v : PhiVar Φ (.alg r) sec) : HoMTerm Sig Φ Γ (.polyGen r sec (.alg r))
  | codeConst {Φ Γ r sec} (c : HoMTerm Sig Φ Γ (.mRing r)) : HoMTerm Sig Φ Γ (.polyGen r sec (.alg r))
  | codeHub {Φ Γ r sec} (wire : HoMTerm Sig Φ Γ (.hubAtom r sec)) :
      HoMTerm Sig Φ Γ (.polyGen r sec (.alg r))
  | codeBin {Φ Γ r sec} (op : AlgBinOp) (tagL tagR : UInt64)
      (a b : HoMTerm Sig Φ Γ (.polyGen r sec (.alg r))) : HoMTerm Sig Φ Γ (.polyGen r sec (.alg r))
  | codeNeg {Φ Γ r sec} (a : HoMTerm Sig Φ Γ (.polyGen r sec (.alg r))) :
      HoMTerm Sig Φ Γ (.polyGen r sec (.alg r))
  | codeScale {Φ Γ r sec} (c : HoMTerm Sig Φ Γ (.mRing r))
      (x : HoMTerm Sig Φ Γ (.polyGen r sec (.alg r))) : HoMTerm Sig Φ Γ (.polyGen r sec (.alg r))
  | codePair {Φ Γ r sec a b} (x : HoMTerm Sig Φ Γ (.polyGen r sec a))
      (y : HoMTerm Sig Φ Γ (.polyGen r sec b)) : HoMTerm Sig Φ Γ (.polyGen r sec (.prod a b))
  | codeLetHub {Φ Γ r sec a} (tag : UInt64) (rhs : HoMTerm Sig Φ Γ (.polyGen r sec (.alg r)))
      (body : HoMTerm Sig Φ (.hubAtom r sec :: Γ) (.polyGen r sec a)) :
      HoMTerm Sig Φ Γ (.polyGen r sec a)
  /-- Unlike generative code, quotation retains the original syntax and all binder indices. -/
  | boxQuote {Φ Γ Ψ Δ p q a s} (t : Term Sig Ψ Δ p q a s) :
      HoMTerm Sig Φ Γ (.box Ψ Δ p q a s)
  /-- The only residual rewrite is the certified pass. No user callback receives raw syntax. -/
  | boxMap {Φ Γ Ψ Δ p q a s} (x : HoMTerm Sig Φ Γ (.box Ψ Δ p q a s)) :
      HoMTerm Sig Φ Γ (.box Ψ Δ p q a s)
  /-- Fold over the public binder structure. Even a public result may have hidden operands. -/
  | boxInspect {Φ Γ Ψ Δ p q a}
      (f : NatAlgebra Sig) (x : HoMTerm Sig Φ Γ (.box Ψ Δ p q a .pub)) :
      HoMTerm Sig Φ Γ .mNat

  | boxLetPhi {Φ Γ Ψ Δ₁ Δ₂ Δ p q u a b sec} (sp : SplitCtx Δ₁ Δ₂ Δ)
      (rhs : HoMTerm Sig Φ Γ (.box Ψ Δ₁ p q a .pub))
      (k : HoMTerm Sig Φ Γ (.box ((a,.pub) :: Ψ) Δ₂ q u b sec))
      (share : a.mustBeExact = false) :
      HoMTerm Sig Φ Γ (.box Ψ Δ p u b sec)
  | boxGammaMux {Φ Γ Ψ Δ₁ Δ₂ Δ p q b secCond sec} (sp : SplitCtx Δ₁ Δ₂ Δ)
      (cond : Expr Sig Ψ Δ₁ .bool secCond)
      (l r : HoMTerm Sig Φ Γ (.box Ψ Δ₂ p q b sec)) : HoMTerm Sig Φ Γ (.box Ψ Δ p q b sec)
  | codeQuote {Φ Γ a} (e : Expr Sig Φ [] a .pub) : HoMTerm Sig Φ Γ (.pureCode a)
  | ifZeroNat {Φ Γ τ} (n : HoMTerm Sig Φ Γ .mNat)
      (yes no : HoMTerm Sig Φ Γ τ) : HoMTerm Sig Φ Γ τ
  /-- Splicing uses a typed renaming from the quoted world into the host. -/
  | splice {Φ Γ Ψ a} (ρ : PhiRen Ψ Φ) (x : HoMTerm Sig Φ Γ (.box Ψ [] 0 0 a .pub)) :
      HoMTerm Sig Φ Γ (.code a)
  /-- The core persistent binder takes public computations. The body is
  open in the extended object world, with arbitrary object answer type. -/
  | codeLet {Φ Γ a b} (rhs : HoMTerm Sig Φ Γ (.code a))
      (body : HoMTerm Sig ((a,.pub) :: Φ) Γ (.code b))
      (share : a.mustBeExact = false) : HoMTerm Sig Φ Γ (.code b)

namespace HoMTerm
variable {Sig : AlgSig} {Φ Ψ : IntCtx Sig} {Γ : List (HoMTy Sig)} {r : Sig.Regime} {sec : SecrecyLabel}

abbrev codeAdd (a b : HoMTerm Sig Φ Γ (.polyGen r sec (.alg r))) := codeBin .add 0 0 a b
abbrev codeSub (a b : HoMTerm Sig Φ Γ (.polyGen r sec (.alg r))) := codeBin .sub 0 0 a b
abbrev codeMulAuto (tl tr : UInt64) (a b : HoMTerm Sig Φ Γ (.polyGen r sec (.alg r))) :=
  codeBin .mul tl tr a b
abbrev letBox {Δ p q a τ} (x : HoMTerm Sig Φ Γ (.box Ψ Δ p q a sec))
    (k : HoMTerm Sig Φ (.box Ψ Δ p q a sec :: Γ) τ) : HoMTerm Sig Φ Γ τ := .app (.lam k) x
end HoMTerm

/-- Let insertion supplies the continuation with a reference under the new binder.
The closure and its captured environment are weakened by the evaluator. -/
@[expose] def genLet {Sig : AlgSig} {Φ : IntCtx Sig} {Γ : List (HoMTy Sig)} {a b : Ty Sig}
    (rhs : HoMTerm Sig Φ Γ (.code a))
    (body : HoMTerm Sig ((a,.pub) :: Φ) (.code a :: Γ) (.code b))
    (share : a.mustBeExact = false) : HoMTerm Sig Φ Γ (.code b) :=
  .codeLet rhs (.app (.lam body) (.splice (.refl _) (.boxQuote
    (.ret (Nat.le_refl 0) (.phiVar (.here (SecrecyLabel.le_refl .pub)) .nil))))) share

@[expose] def hoStatePure {Sig : AlgSig} {Φ : IntCtx Sig} {Γ : List (HoMTy Sig)}
    {S A : HoMTy Sig} (a : HoMTerm Sig Φ (S :: Γ) A) : HoMTerm Sig Φ Γ (HoStateT S A) :=
  .lam (.pair a (.var .here))

@[expose] def hoContPure {Sig : AlgSig} {Φ : IntCtx Sig} {Γ : List (HoMTy Sig)}
    {R A : HoMTy Sig} (a : HoMTerm Sig Φ (.mArr A R :: Γ) A) : HoMTerm Sig Φ Γ (HoContT R A) :=
  .lam (.app (.var .here) a)

@[expose] def hoContRunId {Sig : AlgSig} {Φ : IntCtx Sig} {Γ : List (HoMTy Sig)}
    {A : HoMTy Sig} (m : HoMTerm Sig Φ Γ (HoContT A A)) : HoMTerm Sig Φ Γ A :=
  .app m (.lam (.var .here))

end Aurora.Meta.HigherOrderNbe
