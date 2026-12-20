module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Core.Syntax
public import Aurora.Choreo.HidVal
public import Aurora.Proof.MBP
public import Aurora.Proof.PresSquares
public import Aurora.Proof.Soundcalc

public section

namespace Aurora.Choreo

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Proof.MBP
open Aurora.Proof.PresSquares

/-! ## Constructive Nonnegative Rational Bounds (`RatBound`, de-twinned to `ExactRat`, `0 ENNReal`) -/

/-- Canonical nonnegative rational bound unified with `Aurora.Proof.Soundcalc.ExactRat`
(`0` duplicate struct twins, `0` floats, `0 ENNReal`). -/
abbrev RatBound := Aurora.Proof.Soundcalc.ExactRat

namespace RatBound

abbrev zero : RatBound := ⟨0, 1, Nat.zero_lt_one⟩
abbrev one : RatBound := ⟨1, 1, Nat.zero_lt_one⟩

/-- Numerator contribution after bringing two rational bounds to a common denominator. -/
abbrev crossTerm (num otherDen : Nat) : Nat := num * otherDen

abbrev add (a b : RatBound) : RatBound :=
  ⟨crossTerm a.num b.den + crossTerm b.num a.den, a.den * b.den, Nat.mul_pos a.denPos b.denPos⟩

abbrev scaleNat (k : Nat) (a : RatBound) : RatBound :=
  ⟨k * a.num, a.den, a.denPos⟩

abbrev le (a b : RatBound) : Prop :=
  a.num * b.den ≤ b.num * a.den

abbrev eq (a b : RatBound) : Prop :=
  crossTerm a.num b.den = crossTerm b.num a.den

theorem eq_refl (a : RatBound) : eq a a := rfl

theorem le_of_eq {a b : RatBound} (h : eq a b) : le a b :=
  Nat.le_of_eq h

theorem le_refl (a : RatBound) : le a a :=
  Nat.le_refl (a.num * a.den)

theorem zero_le (a : RatBound) : le zero a := by
  unfold le zero
  dsimp only
  rw [Nat.zero_mul]
  exact Nat.zero_le _

theorem le_trans {a b c : RatBound} (hab : le a b) (hbc : le b c) : le a c :=
  Aurora.Proof.Soundcalc.ExactRat.le_trans hab hbc

/-- Distribute the two denominator factors across the scaled numerator.
This is definitionally the original four-factor interchange. -/
theorem mul_four_swap (p q r s : Nat) :
    crossTerm p q * (r * s) = crossTerm p r * (q * s) :=
  Nat.mul_mul_mul_comm p q r s

theorem add_le_add {a₁ b₁ a₂ b₂ : RatBound} (h₁ : le a₁ b₁) (h₂ : le a₂ b₂) :
    le (add a₁ a₂) (add b₁ b₂) := by
  unfold le add crossTerm
  dsimp only
  have t₁ : (a₁.num * b₁.den) * (a₂.den * b₂.den) ≤ (b₁.num * a₁.den) * (a₂.den * b₂.den) :=
    Nat.mul_le_mul_right (a₂.den * b₂.den) h₁
  have t₂ : (a₂.num * b₂.den) * (a₁.den * b₁.den) ≤ (b₂.num * a₂.den) * (a₁.den * b₁.den) :=
    Nat.mul_le_mul_right (a₁.den * b₁.den) h₂
  have eL : (a₁.num * a₂.den + a₂.num * a₁.den) * (b₁.den * b₂.den) =
      (a₁.num * b₁.den) * (a₂.den * b₂.den) + (a₂.num * b₂.den) * (a₁.den * b₁.den) := by
    rw [Nat.right_distrib]
    congr 1
    · exact mul_four_swap a₁.num a₂.den b₁.den b₂.den
    · rw [Nat.mul_comm b₁.den b₂.den, mul_four_swap a₂.num a₁.den b₂.den b₁.den,
          Nat.mul_comm a₁.den b₁.den]
  have eR : (b₁.num * b₂.den + b₂.num * b₁.den) * (a₁.den * a₂.den) =
      (b₁.num * a₁.den) * (a₂.den * b₂.den) + (b₂.num * a₂.den) * (a₁.den * b₁.den) := by
    rw [Nat.right_distrib]
    congr 1
    · rw [mul_four_swap b₁.num b₂.den a₁.den a₂.den, Nat.mul_comm b₂.den a₂.den]
    · rw [Nat.mul_comm a₁.den a₂.den, mul_four_swap b₂.num b₁.den a₂.den a₁.den,
          Nat.mul_comm b₁.den a₁.den]
  rw [eL, eR]
  exact Nat.add_le_add t₁ t₂

end RatBound

/-! ## Self-Contained `MovePoly` / `FreeTree` Protocol Spine & Zero-Cast `Mode` -/

/-- Query interface for a committed oracle table `X`. -/
structure OracleInterface (X : Type) : Type 1 where
  Query  : Type
  Resp   : Query → Type
  answer : X → (q : Query) → Resp q

/-- Polynomial functor `PFunctor.{1, 0}` representing protocol move shapes. -/
structure MovePoly : Type 2 where
  Head  : Type 1
  Child : Head → Type

/-- Free interaction tree over `P : MovePoly` (`α` held as a `Type 0` parameter). -/
inductive FreeTree (P : MovePoly) (α : Type) : Type 1 where
  | pure (a : α) : FreeTree P α
  | liftBind (a : P.Head) (next : P.Child a → FreeTree P α) : FreeTree P α

@[expose] def FreeTree.append {P : MovePoly} :
    FreeTree P Unit → FreeTree P Unit → FreeTree P Unit
  | .pure (), q => q
  | .liftBind a next, q => .liftBind a fun b => FreeTree.append (next b) q

inductive PlainHead : Type 1 where
  | message (X : Type)
  | challenge (C : Type)

@[expose, reducible] def PlainChild : PlainHead → Type
  | .message X => X
  | .challenge _ => Unit

@[expose, reducible] def PlainPoly : MovePoly := ⟨PlainHead, PlainChild⟩

inductive OracleHead : Type 1 where
  | message (X : Type)
  | oracle (X : Type) (I : OracleInterface X)
  | challenge (C : Type)

@[expose, reducible] def OracleChild : OracleHead → Type
  | .message X => X
  | .oracle _ _ => Unit
  | .challenge _ => Unit

@[expose, reducible] def OraclePoly : MovePoly := ⟨OracleHead, OracleChild⟩

abbrev ProtocolSpec : Type 1 := FreeTree PlainPoly Unit
abbrev OracleProtocolSpec : Type 1 := FreeTree OraclePoly Unit

/-- Choreography protocol mode: `.plain` (`ProtocolSpec`) or `.oracle` (`OracleProtocolSpec`). -/
inductive Mode : Type where
  | plain
  | oracle
  deriving DecidableEq, Repr

namespace Mode

@[expose, reducible] def Poly : Mode → MovePoly
  | .plain  => PlainPoly
  | .oracle => OraclePoly

abbrev Tree (m : Mode) : Type 1 := FreeTree m.Poly Unit

@[expose, reducible] def message : (m : Mode) → (X : Type) → (X → m.Tree) → m.Tree
  | .plain, X, rest => .liftBind (.message X) rest
  | .oracle, X, rest => .liftBind (.message X) rest

@[expose, reducible] def challenge : (m : Mode) → (C : Type) → m.Tree → m.Tree
  | .plain, C, rest => .liftBind (.challenge C) fun () => rest
  | .oracle, C, rest => .liftBind (.challenge C) fun () => rest

@[expose, reducible] def oracleStep (X : Type) (I : OracleInterface X)
    (rest : OracleProtocolSpec) : OracleProtocolSpec :=
  .liftBind (.oracle X I) fun () => rest

@[expose, reducible] def movePayload : (m : Mode) → m.Poly.Head → Type
  | .plain, .message X => X
  | .plain, .challenge C => C
  | .oracle, .message X => X
  | .oracle, .oracle X _ => X
  | .oracle, .challenge C => C

@[expose, reducible] def moveBranch :
    (m : Mode) → (a : m.Poly.Head) → movePayload m a → m.Poly.Child a
  | .plain, .message _, x => x
  | .plain, .challenge _, _ => ()
  | .oracle, .message _, x => x
  | .oracle, .oracle _ _, _ => ()
  | .oracle, .challenge _, _ => ()

end Mode

/-- Semantics dictionary classifying protocol moves over `P : MovePoly` into prover payloads vs.
verifier challenges, keeping `P` fixed for structural recursion over `FreeTree P Unit`. -/
structure MoveSemantics (P : MovePoly) : Type 2 where
  isChallenge : P.Head → Bool
  Payload     : P.Head → Type
  branch      : (a : P.Head) → Payload a → P.Child a

/-- Structurally recursive transcript over `FreeTree P Unit` (`P` and `sem` fixed). -/
@[expose, reducible] def FreeTranscript {P : MovePoly} (sem : MoveSemantics P) :
    FreeTree P Unit → Type
  | .pure () => Unit
  | .liftBind a next => (x : sem.Payload a) × FreeTranscript sem (next (sem.branch a x))

@[expose] def FreeTranscript.append {P : MovePoly} {sem : MoveSemantics P} :
    (p₁ p₂ : FreeTree P Unit) →
    FreeTranscript sem p₁ → FreeTranscript sem p₂ → FreeTranscript sem (p₁.append p₂)
  | .pure (), _, (), tr₂ => tr₂
  | .liftBind _ next, p₂, ⟨x, tr₁⟩, tr₂ =>
      ⟨x, FreeTranscript.append (next _) p₂ tr₁ tr₂⟩

namespace Mode

@[expose, reducible] def isChallenge : (m : Mode) → m.Poly.Head → Bool
  | .plain, .message _ => false
  | .plain, .challenge _ => true
  | .oracle, .message _ => false
  | .oracle, .oracle _ _ => false
  | .oracle, .challenge _ => true

@[expose, reducible] def sem (m : Mode) : MoveSemantics m.Poly :=
  ⟨m.isChallenge, m.movePayload, m.moveBranch⟩

end Mode

/-- Full interaction transcript in `Type 0` (`FullTranscript m (.pure ())` is `Unit` by `rfl`). -/
abbrev FullTranscript (m : Mode) (p : m.Tree) : Type :=
  FreeTranscript m.sem p

@[expose] def FullTranscript.append {m : Mode} (p₁ p₂ : m.Tree)
    (tr₁ : FullTranscript m p₁) (tr₂ : FullTranscript m p₂) :
    FullTranscript m (p₁.append p₂) :=
  FreeTranscript.append p₁ p₂ tr₁ tr₂

/-! ## `OracleBundle`, `OracleMap`, Right-Growing `OracleScope`, & Linear `PrefixOf` -/

inductive OracleBundle : Type 1 where
  | empty : OracleBundle
  | of (X : Type) (I : OracleInterface X) : OracleBundle
  | sum (B₁ B₂ : OracleBundle) : OracleBundle

namespace OracleBundle

@[expose, reducible] def Data : OracleBundle → Type
  | .empty => Unit
  | .of X _ => X
  | .sum B₁ B₂ => B₁.Data × B₂.Data

@[expose, reducible] def Query : OracleBundle → Type
  | .empty => Empty
  | .of _ I => I.Query
  | .sum B₁ B₂ => B₁.Query ⊕ B₂.Query

@[expose, reducible] def Resp : (B : OracleBundle) → B.Query → Type
  | .empty, q => Empty.elim q
  | .of _ I, q => I.Resp q
  | .sum B₁ _, .inl q₁ => B₁.Resp q₁
  | .sum _ B₂, .inr q₂ => B₂.Resp q₂

@[expose] def answer : (B : OracleBundle) → B.Data → (q : B.Query) → B.Resp q
  | .empty, _, q => Empty.elim q
  | .of _ I, d, q => I.answer d q
  | .sum B₁ _, (d₁, _), .inl q₁ => B₁.answer d₁ q₁
  | .sum _ B₂, (_, d₂), .inr q₂ => B₂.answer d₂ q₂

end OracleBundle

inductive QueryProg (A : OracleBundle) (α : Type) : Type where
  | pure (a : α) : QueryProg A α
  | ask (q : A.Query) (k : A.Resp q → QueryProg A α) : QueryProg A α

namespace QueryProg

@[expose] def eval {A : OracleBundle} {α : Type} (d : A.Data) : QueryProg A α → α
  | .pure a => a
  | .ask q k => eval d (k (A.answer d q))

@[expose] def bindProg {A : OracleBundle} {α β : Type} :
    QueryProg A β → (β → QueryProg A α) → QueryProg A α
  | .pure b, f => f b
  | .ask qa ka, f => .ask qa fun ra => bindProg (ka ra) f

private theorem eval_bindProg {A : OracleBundle} {α β : Type} (d : A.Data) :
    (p : QueryProg A β) → (f : β → QueryProg A α) →
    (bindProg p f).eval d = (f (p.eval d)).eval d
  | .pure _, _ => rfl
  | .ask q k, f => eval_bindProg d (k (A.answer d q)) f

@[expose] def translate {A B : OracleBundle} {α : Type}
    (step : (q : B.Query) → QueryProg A (B.Resp q)) : QueryProg B α → QueryProg A α
  | .pure a => .pure a
  | .ask q k => bindProg (step q) fun r => translate step (k r)

theorem eval_translate {A B : OracleBundle} {α : Type}
    (fData : A.Data → B.Data)
    (step : (q : B.Query) → QueryProg A (B.Resp q))
    (hLaw : ∀ (d : A.Data) (q : B.Query), (step q).eval d = B.answer (fData d) q)
    (d : A.Data) :
    (p : QueryProg B α) → (p.translate step).eval d = p.eval (fData d)
  | .pure _ => rfl
  | .ask q k => by
    dsimp only [translate, eval]
    rw [eval_bindProg, hLaw d q]
    exact eval_translate fData step hLaw d (k (B.answer (fData d) q))

@[expose] def mapLeft {A₁ A₂ : OracleBundle} {α : Type} :
    QueryProg A₁ α → QueryProg (A₁.sum A₂) α
  | .pure a => .pure a
  | .ask q k => .ask (.inl q) fun r => mapLeft (k r)

@[expose] def mapRight {A₁ A₂ : OracleBundle} {α : Type} :
    QueryProg A₂ α → QueryProg (A₁.sum A₂) α
  | .pure a => .pure a
  | .ask q k => .ask (.inr q) fun r => mapRight (k r)

theorem eval_mapLeft {A₁ A₂ : OracleBundle} {α : Type} (d₁ : A₁.Data) (d₂ : A₂.Data) :
    (p : QueryProg A₁ α) → (p.mapLeft (A₂ := A₂)).eval (d₁, d₂) = p.eval d₁
  | .pure _ => rfl
  | .ask q k => eval_mapLeft d₁ d₂ (k (A₁.answer d₁ q))

theorem eval_mapRight {A₁ A₂ : OracleBundle} {α : Type} (d₁ : A₁.Data) (d₂ : A₂.Data) :
    (p : QueryProg A₂ α) → (p.mapRight (A₁ := A₁)).eval (d₁, d₂) = p.eval d₂
  | .pure _ => rfl
  | .ask q k => eval_mapRight d₁ d₂ (k (A₂.answer d₂ q))

end QueryProg

structure OracleMap (A B : OracleBundle) : Type where
  f    : A.Data → B.Data
  impl : (q : B.Query) → QueryProg A (B.Resp q)
  law  : ∀ (d : A.Data) (q : B.Query), (impl q).eval d = B.answer (f d) q

namespace OracleMap

@[expose] def id (A : OracleBundle) : OracleMap A A where
  f d := d
  impl q := .ask q .pure
  law _ _ := rfl

@[expose] def fst (A B : OracleBundle) : OracleMap (A.sum B) A where
  f d := d.1
  impl q := .ask (.inl q) .pure
  law _ _ := rfl

@[expose] def snd (A B : OracleBundle) : OracleMap (A.sum B) B where
  f d := d.2
  impl q := .ask (.inr q) .pure
  law _ _ := rfl

@[expose] def comp {A B C : OracleBundle} (g : OracleMap B C) (h : OracleMap A B) :
    OracleMap A C where
  f d := g.f (h.f d)
  impl q := (g.impl q).translate h.impl
  law d q := (QueryProg.eval_translate h.f h.impl h.law d (g.impl q)).trans (g.law (h.f d) q)

@[expose] def par {A₁ A₂ B₁ B₂ : OracleBundle}
    (m₁ : OracleMap A₁ B₁) (m₂ : OracleMap A₂ B₂) :
    OracleMap (A₁.sum A₂) (B₁.sum B₂) where
  f d := (m₁.f d.1, m₂.f d.2)
  impl
    | .inl q₁ => (m₁.impl q₁).mapLeft
    | .inr q₂ => (m₂.impl q₂).mapRight
  law d
    | .inl q₁ => (QueryProg.eval_mapLeft d.1 d.2 (m₁.impl q₁)).trans (m₁.law d.1 q₁)
    | .inr q₂ => (QueryProg.eval_mapRight d.1 d.2 (m₂.impl q₂)).trans (m₂.law d.2 q₂)

end OracleMap

structure OracleSlot : Type 1 where
  X : Type
  I : OracleInterface X

namespace OracleSlot

abbrev Query (o : OracleSlot) : Type := o.I.Query
abbrev Resp (o : OracleSlot) (q : o.Query) : Type := o.I.Resp q
@[expose, reducible] def bundle (o : OracleSlot) : OracleBundle := .of o.X o.I

end OracleSlot

inductive OracleScope : Type 1 where
  | base (B : OracleBundle) : OracleScope
  | extend (c : OracleScope) (B : OracleBundle) : OracleScope

namespace OracleScope

@[expose, reducible] def bundle : OracleScope → OracleBundle
  | .base B => B
  | .extend c B => c.bundle.sum B

end OracleScope

abbrev OracleHandle (c : OracleScope) (o : OracleSlot) : Type :=
  OracleMap c.bundle o.bundle

class PrefixOf (c₁ c₂ : OracleScope) : Type where
  map : OracleMap c₂.bundle c₁.bundle

instance (priority := high) PrefixOf.refl (c : OracleScope) : PrefixOf c c where
  map := OracleMap.id c.bundle

instance PrefixOf.left {c₁ c₂ : OracleScope} {B : OracleBundle} [h : PrefixOf c₁ c₂] :
    PrefixOf c₁ (.extend c₂ B) where
  map := h.map.comp (OracleMap.fst c₂.bundle B)

@[expose, reducible] def OracleMap.weaken {c₀ c : OracleScope} {B : OracleBundle}
    [inst : PrefixOf c₀ c] (h : OracleMap c₀.bundle B) : OracleMap c.bundle B :=
  h.comp inst.map

/-! ## Plain verifier operations and their circuit metrics -/

/-- Straight-line verifier algebraic operations parameterized by `SecrecyLabel` from `Aurora.Core.Syntax`. -/
inductive VerifierOp (R : Type) where
  | input      (sec : SecrecyLabel) (idx : Nat)
  | const      (v : R)
  | add        (x y : Nat)
  | sub        (x y : Nat)
  | lin        (c : R) (x : Nat)
  | mul        (x y : Nat)
  | select     (c t f : Nat)
  | assertZero (x : Nat)
  | assertWord (bits : Nat) (x : Nat)
  deriving DecidableEq, Repr

/-- Indexed assignment `(dst, op)` in a straight-line algebraic verifier block. -/
structure VerifierStep (R : Type) where
  dst : Nat
  op  : VerifierOp R
  deriving DecidableEq, Repr

/-- Authenticated verifier input streams driving `VerifierOp R`. -/
structure AlgebraicStreams (R : Type) where
  streamAt  : SecrecyLabel → Nat → R
  selectFn  : R → R → R → R
  fitsWidth : Nat → R → Bool

/-- Functional wire environment for straight-line algebraic verifier evaluation. -/
abbrev WireEnv (R : Type) := Nat → R

@[expose] def setWire {R : Type} (env : WireEnv R) (dst : Nat) (v : R) : WireEnv R :=
  fun y => if y = dst then v else env y

/-- Plain verifier execution state. -/
structure VerifierPlainState (R : Type) where
  env : WireEnv R
  ok  : Bool

@[expose] def stepVerifierPlain {R : Type} [DecidableEq R] (C : CommRingModel R)
    (S : AlgebraicStreams R) (st : VerifierPlainState R) (s : VerifierStep R) :
    VerifierPlainState R :=
  match s.op with
  | .input sec idx => { st with env := setWire st.env s.dst (S.streamAt sec idx) }
  | .const v => { st with env := setWire st.env s.dst v }
  | .add x y => { st with env := setWire st.env s.dst (C.add (st.env x) (st.env y)) }
  | .sub x y =>
      { st with env := setWire st.env s.dst (CommRingAlgebra.sub C (st.env x) (st.env y)) }
  | .lin c x => { st with env := setWire st.env s.dst (C.mul c (st.env x)) }
  | .mul x y => { st with env := setWire st.env s.dst (C.mul (st.env x) (st.env y)) }
  | .select c t f =>
      { st with env := setWire st.env s.dst (S.selectFn (st.env c) (st.env t) (st.env f)) }
  | .assertZero x =>
      { env := setWire st.env s.dst C.zero
        ok  := st.ok && decide (st.env x = C.zero) }
  | .assertWord bits x =>
      { env := setWire st.env s.dst (st.env x)
        ok  := st.ok && S.fitsWidth bits (st.env x) }

@[expose] def runVerifierPlain {R : Type} [DecidableEq R] (C : CommRingModel R)
    (S : AlgebraicStreams R) (prog : List (VerifierStep R)) : VerifierPlainState R :=
  prog.foldl (stepVerifierPlain C S) { env := fun _ => C.zero, ok := true }

/-- Alias naming `runVerifierPlain` as the straight-line evaluator over `List (VerifierStep R)`. -/
abbrev evalVerifierSteps {R : Type} [DecidableEq R] (C : CommRingModel R)
    (S : AlgebraicStreams R) (prog : List (VerifierStep R)) : VerifierPlainState R :=
  runVerifierPlain C S prog

set_option backward.match.sparseCases false in
/-- Static `Aurora.Core.Syntax.CircuitMetrics` accounting for a `List (VerifierStep R)` block. -/
@[expose] def verifierStepsMetrics {R : Type} : List (VerifierStep R) → CircuitMetrics
  | [] => CircuitMetrics.zero
  | s :: rest =>
      let headM : CircuitMetrics :=
        match s.op with
        | .mul _ _ | .select _ _ _ => { CircuitMetrics.zero with committedCells := 1, maxDegree := 2 }
        | .assertWord _ _ => { CircuitMetrics.zero with lookupPorts := 1 }
        | _ => CircuitMetrics.zero
      CircuitMetrics.seq headM (verifierStepsMetrics rest)

/-! ## `VerifierComp`, `Choreo`, `Public` (`C.toPublic`), & Real `CircuitMetrics` Accounting -/

structure VerifierCheck where
  name  : String
  holds : Bool
  deriving DecidableEq, Repr

/-- First-order verifier computation over `c : OracleScope` embedding straight-line `VerifierStep R` blocks. -/
inductive VerifierComp (c : OracleScope) (R : Type) : Type → Type 1 where
  | pure {α : Type} (a : α) : VerifierComp c R α
  | queryThen {o : OracleSlot} (h : OracleHandle c o) (q : o.Query) {α : Type}
      (k : o.Resp q → VerifierComp c R α) : VerifierComp c R α
  | vopBlock (name : String) (ops : List (VerifierStep R)) {α : Type}
      (k : WireEnv R → VerifierComp c R α) : VerifierComp c R α
  | checkThen (name : String) (ok : Bool) {α : Type}
      (k : VerifierComp c R α) : VerifierComp c R α

namespace VerifierComp

@[expose] def query {c₀ c : OracleScope} [PrefixOf c₀ c] {R : Type} {o : OracleSlot}
    (h : OracleHandle c₀ o) (q : o.Query) : VerifierComp c R (o.Resp q) :=
  .queryThen (OracleMap.weaken h) q .pure

@[expose] def check {c : OracleScope} {R : Type} (name : String) (ok : Bool) :
    VerifierComp c R Unit :=
  .checkThen name ok (.pure ())

@[expose] def mapBundle {c c' : OracleScope} {R α : Type} :
    VerifierComp c R α → OracleMap c'.bundle c.bundle → VerifierComp c' R α
  | .pure a, _ => .pure a
  | .queryThen h q k, m => .queryThen (h.comp m) q fun r => (k r).mapBundle m
  | .vopBlock name ops k, m => .vopBlock name ops fun env => (k env).mapBundle m
  | .checkThen name ok k, m => .checkThen name ok (k.mapBundle m)

/-- Pure computable evaluation returning `(checks, circuitMetrics, value)` with `0` dummy wire-0 ops. -/
@[expose] def eval {c : OracleScope} {R α : Type} [DecidableEq R]
    (C : CommRingModel R) (S : AlgebraicStreams R) (d : c.bundle.Data) :
    VerifierComp c R α → List VerifierCheck × CircuitMetrics × α
  | .pure a => ([], CircuitMetrics.zero, a)
  | .queryThen (o := o) h q k =>
      let ans : o.Resp q := o.I.answer (h.f d) q
      let ev := (k ans).eval C S d
      (ev.1, CircuitMetrics.seq { CircuitMetrics.zero with lookupPorts := 1 } ev.2.1, ev.2.2)
  | .vopBlock name ops k =>
      let stP := runVerifierPlain C S ops
      let ev := (k stP.env).eval C S d
      ({ name := name, holds := stP.ok } :: ev.1,
        CircuitMetrics.seq (verifierStepsMetrics ops) ev.2.1, ev.2.2)
  | .checkThen name ok k =>
      let ev := k.eval C S d
      ({ name := name, holds := ok } :: ev.1, ev.2.1, ev.2.2)

theorem eval_mapBundle {c c' : OracleScope} {R α : Type} [DecidableEq R]
    (C : CommRingModel R) (S : AlgebraicStreams R)
    (m : OracleMap c'.bundle c.bundle) (d' : c'.bundle.Data) :
    (prog : VerifierComp c R α) →
    (prog.mapBundle m).eval C S d' = prog.eval C S (m.f d')
  | .pure _ => rfl
  | .queryThen _ _ k => by
      simp only [mapBundle, eval, OracleMap.comp, eval_mapBundle C S m d' (k _)]
  | .vopBlock _ _ k => by
      simp only [mapBundle, eval, eval_mapBundle C S m d' (k _)]
  | .checkThen _ _ k => by
      simp only [mapBundle, eval, eval_mapBundle C S m d' k]

end VerifierComp

/-- **The public projection of a choreography (`Choreo.Public`):**
Contains zero prover private-state types `P, Q` and zero prover closures. -/
inductive Public :
    (m : Mode) → (c : OracleScope) → (R : Type) → (Out : OracleBundle) →
    (StmtOut : Type) → m.Tree → Type 1 where
  | finish {m : Mode} {c : OracleScope} {R : Type} {Out : OracleBundle} {StmtOut : Type}
      (outputOracles : OracleMap c.bundle Out)
      (decision : VerifierComp c R StmtOut) :
      Public m c R Out StmtOut (.pure ())
  | send {m : Mode} {c : OracleScope} {R : Type} {Out : OracleBundle} {StmtOut : Type}
      (X : Type) {rest : X → m.Tree}
      (k : (x : X) → Public m c R Out StmtOut (rest x)) :
      Public m c R Out StmtOut (m.message X rest)
  | sendOracle {c : OracleScope} {R : Type} {Out : OracleBundle} {StmtOut : Type}
      (X : Type) (I : OracleInterface X) {rest : OracleProtocolSpec}
      (k : OracleHandle (.extend c (OracleBundle.of X I)) ⟨X, I⟩ →
           Public .oracle (.extend c (OracleBundle.of X I)) R Out StmtOut rest) :
      Public .oracle c R Out StmtOut (Mode.oracleStep X I rest)
  | challenge {m : Mode} {c : OracleScope} {R : Type} {Out : OracleBundle} {StmtOut : Type}
      (C : Type) {rest : m.Tree}
      (k : C → Public m c R Out StmtOut rest) :
      Public m c R Out StmtOut (m.challenge C rest)
  | verifierRun {m : Mode} {c : OracleScope} {R : Type} {Out : OracleBundle} {StmtOut α : Type}
      {p : m.Tree}
      (prog : VerifierComp c R α)
      (k : α → Public m c R Out StmtOut p) :
      Public m c R Out StmtOut p

/-- **Mode-indexed two-party choreography (`Aurora.Choreo.Choreo`):**
Private prover states `P, Q : Type` appear solely as type indices. -/
inductive Choreo :
    (m : Mode) → (c : OracleScope) → (R : Type) → (Out : OracleBundle) →
    (P Q StmtOut : Type) → m.Tree → Type 1 where
  | finish {m : Mode} {c : OracleScope} {R : Type} {Out : OracleBundle} {Q StmtOut : Type}
      (outputOracles : OracleMap c.bundle Out)
      (decision : VerifierComp c R StmtOut) :
      Choreo m c R Out Q Q StmtOut (.pure ())
  | send {m : Mode} {c : OracleScope} {R : Type} {Out : OracleBundle} {P Q StmtOut : Type}
      (X : Type) {P' : X → Type} {rest : X → m.Tree}
      (msg : P → c.bundle.Data → (x : X) × P' x)
      (k : (x : X) → Choreo m c R Out (P' x) Q StmtOut (rest x)) :
      Choreo m c R Out P Q StmtOut (m.message X rest)
  | sendOracle {c : OracleScope} {R : Type} {Out : OracleBundle} {P Q StmtOut : Type}
      (X : Type) (I : OracleInterface X) {P' : Type} {rest : OracleProtocolSpec}
      (msg : P → c.bundle.Data → X × P')
      (k : OracleHandle (.extend c (OracleBundle.of X I)) ⟨X, I⟩ →
           Choreo .oracle (.extend c (OracleBundle.of X I)) R Out P' Q StmtOut rest) :
      Choreo .oracle c R Out P Q StmtOut (Mode.oracleStep X I rest)
  | challenge {m : Mode} {c : OracleScope} {R : Type} {Out : OracleBundle} {P Q StmtOut : Type}
      (C : Type) {rest : m.Tree}
      (k : C → Choreo m c R Out P Q StmtOut rest) :
      Choreo m c R Out P Q StmtOut (m.challenge C rest)
  | proverUpdate {m : Mode} {c : OracleScope} {R : Type} {Out : OracleBundle}
      {P P' Q StmtOut : Type} {p : m.Tree}
      (step : P → c.bundle.Data → P')
      (k : Choreo m c R Out P' Q StmtOut p) :
      Choreo m c R Out P Q StmtOut p
  | verifierRun {m : Mode} {c : OracleScope} {R : Type} {Out : OracleBundle}
      {P Q StmtOut α : Type} {p : m.Tree}
      (prog : VerifierComp c R α)
      (k : α → Choreo m c R Out P Q StmtOut p) :
      Choreo m c R Out P Q StmtOut p

abbrev PlainChoreo (R P Q StmtOut : Type) (p : ProtocolSpec) : Type 1 :=
  Choreo .plain (.base .empty) R .empty P Q StmtOut p

/-- Open Data-Availability commitment record produced by projecting an offline sender choreography
alongside its parked co-dependent `Aurora.Core.Syntax.PendingCutVal`, stripped of all private
prover state `P, Q`, with `cutBoundInTranscript` certifying that `(Ty.coCut posA negB).encodeWords pc`
is bound into the verified public statement/transcript words rather than sitting unverified beside it. -/
structure FrozenCutDARecord (Sig : AlgSig) (posA negB : Ty Sig) (m : Mode)
    (c : OracleScope) (R : Type) (Out : OracleBundle) (StmtOut : Type) (p : m.Tree) : Type 1 where
  holder               : CommitHolder
  pendingCut           : PendingCutVal posA.denote negB.denote
  cutWords             : List UInt64
  cutBoundInTranscript : Bool
  publicScript         : Public m c R Out StmtOut p
  transcript           : FullTranscript m p
  verdict              : Option (StmtOut × Out.Data)

/-! ## Endpoint types and joint execution -/

namespace Choreo

@[expose, reducible] def FreeProverEndpoint {P : MovePoly} (sem : MoveSemantics P)
    (OutVal Q : Type) : FreeTree P Unit → Type
  | .pure () => OutVal × Q
  | .liftBind a next =>
      match sem.isChallenge a with
      | false => (x : sem.Payload a) × FreeProverEndpoint sem OutVal Q (next (sem.branch a x))
      | true  => (ch : sem.Payload a) → FreeProverEndpoint sem OutVal Q (next (sem.branch a ch))

@[expose, reducible] def FreeChallengeSupply {P : MovePoly} (sem : MoveSemantics P) :
    FreeTree P Unit → Type
  | .pure () => Unit
  | .liftBind a next =>
      match sem.isChallenge a with
      | false => (x : sem.Payload a) → FreeChallengeSupply sem (next (sem.branch a x))
      | true  => (ch : sem.Payload a) × FreeChallengeSupply sem (next (sem.branch a ch))

abbrev ProverEndpoint (OutVal Q : Type) (m : Mode) (p : m.Tree) : Type :=
  FreeProverEndpoint m.sem OutVal Q p

abbrev ChallengeSupply (m : Mode) (p : m.Tree) : Type :=
  FreeChallengeSupply m.sem p

@[expose] def toProver : {m : Mode} → {c : OracleScope} → {R : Type} → [DecidableEq R] →
    {Out : OracleBundle} → {P Q StmtOut : Type} → {p : m.Tree} →
    CommRingModel R → AlgebraicStreams R →
    Choreo m c R Out P Q StmtOut p → P → c.bundle.Data →
    ProverEndpoint (StmtOut × Out.Data) Q m p
  | _, _, _, _, _, _, _, _, _, C, S, .finish out decision, q, d =>
      (((decision.eval C S d).2.2, out.f d), q)
  | .plain, _, _, _, _, _, _, _, _, C, S, .send _ msg k, pState, d =>
      let ⟨x, p'⟩ := msg pState d
      ⟨x, (k x).toProver C S p' d⟩
  | .oracle, _, _, _, _, _, _, _, _, C, S, .send _ msg k, pState, d =>
      let ⟨x, p'⟩ := msg pState d
      ⟨x, (k x).toProver C S p' d⟩
  | .oracle, c, _, _, _, _, _, _, _, C, S, .sendOracle X I msg k, pState, d =>
      let (x, p') := msg pState d
      ⟨x, (k (OracleMap.snd c.bundle (OracleBundle.of X I))).toProver C S p' (d, x)⟩
  | .plain, _, _, _, _, _, _, _, _, C, S, .challenge _ k, pState, d =>
      fun ch => (k ch).toProver C S pState d
  | .oracle, _, _, _, _, _, _, _, _, C, S, .challenge _ k, pState, d =>
      fun ch => (k ch).toProver C S pState d
  | _, _, _, _, _, _, _, _, _, C, S, .proverUpdate step k, pState, d =>
      k.toProver C S (step pState d) d
  | _, _, _, _, _, _, _, _, _, C, S, .verifierRun prog k, pState, d =>
      (k (prog.eval C S d).2.2).toProver C S pState d

structure RunOutcome (m : Mode) (p : m.Tree) (StmtOut OutData Q : Type) where
  transcript : FullTranscript m p
  proverOut  : (StmtOut × OutData) × Q
  verdict    : Option (StmtOut × OutData)

@[expose] def jointRunAux {Out : OracleBundle} {Q StmtOut : Type} :
    {m : Mode} → {c : OracleScope} → {R : Type} → [DecidableEq R] → {P : Type} → {p : m.Tree} →
    CommRingModel R → AlgebraicStreams R →
    Choreo m c R Out P Q StmtOut p → P → c.bundle.Data → Bool → ChallengeSupply m p →
    RunOutcome m p StmtOut Out.Data Q
  | _, _, _, _, _, _, C, S, .finish out decision, q, d, okSoFar, () =>
      let ev := decision.eval C S d
      let outPair := (ev.2.2, out.f d)
      let verd := if okSoFar && ev.1.all VerifierCheck.holds then some outPair else none
      { transcript := (), proverOut := (outPair, q), verdict := verd }
  | .plain, _, _, _, _, _, C, S, .send _ msg k, pState, d, okSoFar, chals =>
      let ⟨x, p'⟩ := msg pState d
      let res := (k x).jointRunAux C S p' d okSoFar (chals x)
      { transcript := ⟨x, res.transcript⟩, proverOut := res.proverOut, verdict := res.verdict }
  | .oracle, _, _, _, _, _, C, S, .send _ msg k, pState, d, okSoFar, chals =>
      let ⟨x, p'⟩ := msg pState d
      let res := (k x).jointRunAux C S p' d okSoFar (chals x)
      { transcript := ⟨x, res.transcript⟩, proverOut := res.proverOut, verdict := res.verdict }
  | .oracle, c, _, _, _, _, C, S, .sendOracle X I msg k, pState, d, okSoFar, chals =>
      let (x, p') := msg pState d
      let res := (k (OracleMap.snd c.bundle (OracleBundle.of X I))).jointRunAux
        C S p' (d, x) okSoFar (chals x)
      { transcript := ⟨x, res.transcript⟩, proverOut := res.proverOut, verdict := res.verdict }
  | .plain, _, _, _, _, _, C, S, .challenge _ k, pState, d, okSoFar, ⟨ch, chals⟩ =>
      let res := (k ch).jointRunAux C S pState d okSoFar chals
      { transcript := ⟨ch, res.transcript⟩, proverOut := res.proverOut, verdict := res.verdict }
  | .oracle, _, _, _, _, _, C, S, .challenge _ k, pState, d, okSoFar, ⟨ch, chals⟩ =>
      let res := (k ch).jointRunAux C S pState d okSoFar chals
      { transcript := ⟨ch, res.transcript⟩, proverOut := res.proverOut, verdict := res.verdict }
  | _, _, _, _, _, _, C, S, .proverUpdate step k, pState, d, okSoFar, chals =>
      k.jointRunAux C S (step pState d) d okSoFar chals
  | _, _, _, _, _, _, C, S, .verifierRun prog k, pState, d, okSoFar, chals =>
      let ev := prog.eval C S d
      (k ev.2.2).jointRunAux C S pState d (okSoFar && ev.1.all VerifierCheck.holds) chals

@[expose] def jointRun {m : Mode} {c : OracleScope} {R : Type} [DecidableEq R]
    {Out : OracleBundle} {P Q StmtOut : Type} {p : m.Tree}
    (C : CommRingModel R) (S : AlgebraicStreams R)
    (s : Choreo m c R Out P Q StmtOut p) (wit : P) (d : c.bundle.Data)
    (chals : ChallengeSupply m p) : RunOutcome m p StmtOut Out.Data Q :=
  s.jointRunAux C S wit d true chals

end Choreo

/-! ## Constructive `RBRSoundnessTree` -/

@[expose, reducible] def FreeAdvProver {P : MovePoly} (sem : MoveSemantics P) :
    FreeTree P Unit → Type
  | .pure () => Unit
  | .liftBind a next =>
      match sem.isChallenge a with
      | false => (x : sem.Payload a) × FreeAdvProver sem (next (sem.branch a x))
      | true  => (ch : sem.Payload a) → FreeAdvProver sem (next (sem.branch a ch))

abbrev AdvProver (m : Mode) (p : m.Tree) : Type :=
  FreeAdvProver m.sem p

inductive RBRSoundnessTree :
    (m : Mode) → (p : m.Tree) → (curState : Prop) →
    (accepts : FullTranscript m p → Bool) → Type 1 where
  | done {m : Mode} {curState : Prop} {accepts : FullTranscript m (.pure ()) → Bool}
      (hfull : ¬ curState → accepts () = false) :
      RBRSoundnessTree m (.pure ()) curState accepts
  | plainMsg {X : Type} {next : X → ProtocolSpec} {curState : Prop}
      {accepts : FullTranscript .plain (.liftBind (.message X) next) → Bool}
      (nextState : X → Prop)
      (hmove : ¬ curState → ∀ x : X, ¬ nextState x)
      (k : ∀ x : X, RBRSoundnessTree .plain (next x) (nextState x) (fun tr => accepts ⟨x, tr⟩)) :
      RBRSoundnessTree .plain (.liftBind (.message X) next) curState accepts
  | oracleMsg {X : Type} {next : X → OracleProtocolSpec} {curState : Prop}
      {accepts : FullTranscript .oracle (.liftBind (.message X) next) → Bool}
      (nextState : X → Prop)
      (hmove : ¬ curState → ∀ x : X, ¬ nextState x)
      (k : ∀ x : X, RBRSoundnessTree .oracle (next x) (nextState x) (fun tr => accepts ⟨x, tr⟩)) :
      RBRSoundnessTree .oracle (.liftBind (.message X) next) curState accepts
  | oracleCommit {X : Type} {I : OracleInterface X} {rest : OracleProtocolSpec} {curState : Prop}
      {accepts : FullTranscript .oracle (Mode.oracleStep X I rest) → Bool}
      (nextState : X → Prop)
      (hmove : ¬ curState → ∀ x : X, ¬ nextState x)
      (k : ∀ x : X, RBRSoundnessTree .oracle rest (nextState x) (fun tr => accepts ⟨x, tr⟩)) :
      RBRSoundnessTree .oracle (Mode.oracleStep X I rest) curState accepts
  | plainChallenge {C : Type} [DecidableEq C] {rest : ProtocolSpec} {curState : Prop}
      {accepts : FullTranscript .plain (Mode.challenge .plain C rest) → Bool}
      (coins : List C) (hNodup : ListNodup coins) (hPos : 0 < coins.length)
      (badCard : Nat)
      (nextState : C → Prop)
      (hflip : ¬ curState → ∀ (L : List C), ListNodup L →
                 (∀ ch ∈ L, ¬¬ nextState ch) → L.length ≤ badCard)
      (k : ∀ ch : C, RBRSoundnessTree .plain rest (nextState ch) (fun tr => accepts ⟨ch, tr⟩)) :
      RBRSoundnessTree .plain (Mode.challenge .plain C rest) curState accepts
  | oracleChallenge {C : Type} [DecidableEq C] {rest : OracleProtocolSpec} {curState : Prop}
      {accepts : FullTranscript .oracle (Mode.challenge .oracle C rest) → Bool}
      (coins : List C) (hNodup : ListNodup coins) (hPos : 0 < coins.length)
      (badCard : Nat)
      (nextState : C → Prop)
      (hflip : ¬ curState → ∀ (L : List C), ListNodup L →
                 (∀ ch ∈ L, ¬¬ nextState ch) → L.length ≤ badCard)
      (k : ∀ ch : C, RBRSoundnessTree .oracle rest (nextState ch) (fun tr => accepts ⟨ch, tr⟩)) :
      RBRSoundnessTree .oracle (Mode.challenge .oracle C rest) curState accepts

namespace RBRSoundnessTree

@[expose] def listSumNat {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + listSumNat f xs

private theorem add_four_swap (p q r s : Nat) :
    (p + q) + (r + s) = (p + r) + (q + s) := by
  rw [Nat.add_assoc p q (r + s), ← Nat.add_assoc q r s, Nat.add_comm q r,
      Nat.add_assoc r q s, ← Nat.add_assoc p r (q + s)]

private theorem listSumNat_le {α : Type} (f g : α → Nat) :
    (l : List α) → (∀ x ∈ l, f x ≤ g x) → listSumNat f l ≤ listSumNat g l
  | [], _ => Nat.le_refl 0
  | x :: xs, h =>
      Nat.add_le_add (h x (.head _)) (listSumNat_le f g xs (fun y hy => h y (.tail _ hy)))

private theorem listSumNat_const {α : Type} (c : Nat) :
    (l : List α) → listSumNat (fun _ => c) l = l.length * c
  | [] => (Nat.zero_mul c).symm
  | _ :: xs => by
      simp only [listSumNat, listSumNat_const c xs, List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem listSumNat_indicator {α : Type} (p : α → Bool) (w : Nat) :
    (l : List α) →
    listSumNat (fun x => (if p x then 1 else 0) * w) l = (l.filter p).length * w
  | [] => (Nat.zero_mul w).symm
  | x :: xs => by
      cases hpx : p x with
      | false =>
          dsimp only [listSumNat, List.filter]
          rw [hpx]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add,
            listSumNat_indicator p w xs]
      | true =>
          dsimp only [listSumNat, List.filter]
          rw [hpx]
          have hIf : (if true = true then 1 else 0) = 1 := rfl
          rw [hIf, Nat.one_mul, listSumNat_indicator p w xs, List.length_cons,
              Nat.succ_mul, Nat.add_comm]

private theorem listSumNat_add {α : Type} (f g : α → Nat) :
    (l : List α) → listSumNat (fun x => f x + g x) l = listSumNat f l + listSumNat g l
  | [] => rfl
  | x :: xs => by
      simp only [listSumNat, listSumNat_add f g xs]
      exact add_four_swap (f x) (g x) (listSumNat f xs) (listSumNat g xs)

private theorem listSumNat_mul_right {α : Type} (f : α → Nat) (c : Nat) :
    (l : List α) → listSumNat (fun x => f x * c) l = listSumNat f l * c
  | [] => (Nat.zero_mul c).symm
  | x :: xs => by
      simp only [listSumNat, listSumNat_mul_right f c xs, Nat.right_distrib]

private theorem mem_of_filter {α : Type} (p : α → Bool) {x : α} :
    {l : List α} → x ∈ l.filter p → x ∈ l
  | [], h => by cases h
  | y :: ys, h => by
      dsimp only [List.filter] at h
      cases hpy : p y with
      | false =>
          rw [hpy] at h
          exact .tail _ (mem_of_filter p h)
      | true =>
          rw [hpy] at h
          cases h with
          | head => exact .head _
          | tail _ hTl => exact .tail _ (mem_of_filter p hTl)

private theorem pred_of_filter {α : Type} (p : α → Bool) {x : α} :
    {l : List α} → x ∈ l.filter p → p x = true
  | [], h => by cases h
  | y :: ys, h => by
      dsimp only [List.filter] at h
      cases hpy : p y with
      | false =>
          rw [hpy] at h
          exact pred_of_filter p h
      | true =>
          rw [hpy] at h
          cases h with
          | head => exact hpy
          | tail _ hTl => exact pred_of_filter p hTl

private theorem filter_nodup {α : Type} [DecidableEq α] (p : α → Bool) :
    {l : List α} → ListNodup l → ListNodup (l.filter p)
  | [], _ => trivial
  | x :: xs, ⟨hNot, hTl⟩ => by
      dsimp only [List.filter]
      cases p x with
      | false => exact filter_nodup p hTl
      | true =>
          exact ⟨fun hMem => hNot (mem_of_filter p hMem), filter_nodup p hTl⟩

inductive GradedBound :
    {m : Mode} → {p : m.Tree} → {cur : Prop} → {acc : FullTranscript m p → Bool} →
    RBRSoundnessTree m p cur acc → AdvProver m p → Nat → Nat → RatBound → Prop where
  | done {m : Mode} {cur : Prop} {acc : FullTranscript m (.pure ()) → Bool}
      (hfull : ¬ cur → acc () = false) :
      GradedBound (.done hfull) () (if acc () then 1 else 0) 1 RatBound.zero
  | plainMsg {X : Type} {next : X → ProtocolSpec} {cur : Prop}
      {acc : FullTranscript .plain (.liftBind (.message X) next) → Bool}
      {ns : X → Prop} {hm : ¬ cur → ∀ x, ¬ ns x}
      {k : ∀ x, RBRSoundnessTree .plain (next x) (ns x) (fun tr => acc ⟨x, tr⟩)}
      {x : X} {advRest : AdvProver .plain (next x)} {cnt card : Nat} {err : RatBound}
      (hChild : GradedBound (k x) advRest cnt card err) :
      GradedBound (.plainMsg ns hm k) ⟨x, advRest⟩ cnt card err
  | oracleMsg {X : Type} {next : X → OracleProtocolSpec} {cur : Prop}
      {acc : FullTranscript .oracle (.liftBind (.message X) next) → Bool}
      {ns : X → Prop} {hm : ¬ cur → ∀ x, ¬ ns x}
      {k : ∀ x, RBRSoundnessTree .oracle (next x) (ns x) (fun tr => acc ⟨x, tr⟩)}
      {x : X} {advRest : AdvProver .oracle (next x)} {cnt card : Nat} {err : RatBound}
      (hChild : GradedBound (k x) advRest cnt card err) :
      GradedBound (.oracleMsg ns hm k) ⟨x, advRest⟩ cnt card err
  | oracleCommit {X : Type} {I : OracleInterface X} {rest : OracleProtocolSpec} {cur : Prop}
      {acc : FullTranscript .oracle (Mode.oracleStep X I rest) → Bool}
      {ns : X → Prop} {hm : ¬ cur → ∀ x, ¬ ns x}
      {k : ∀ x, RBRSoundnessTree .oracle rest (ns x) (fun tr => acc ⟨x, tr⟩)}
      {x : X} {advRest : AdvProver .oracle rest} {cnt card : Nat} {err : RatBound}
      (hChild : GradedBound (k x) advRest cnt card err) :
      GradedBound (.oracleCommit ns hm k) ⟨x, advRest⟩ cnt card err
  | plainChallenge {C : Type} [DecidableEq C] {rest : ProtocolSpec} {cur : Prop}
      {acc : FullTranscript .plain (Mode.challenge .plain C rest) → Bool}
      {coins : List C} {hNd : ListNodup coins} {hPos : 0 < coins.length}
      {bad : Nat} {ns : C → Prop}
      {hf : ¬ cur → ∀ (L : List C), ListNodup L → (∀ ch ∈ L, ¬¬ ns ch) → L.length ≤ bad}
      {k : ∀ ch : C, RBRSoundnessTree .plain rest (ns ch) (fun tr => acc ⟨ch, tr⟩)}
      {advNext : C → AdvProver .plain rest}
      {cntOf : C → Nat} {restCard : Nat} {restErr : RatBound}
      (hCardPos : 0 < restCard)
      (hChildren : ∀ ch ∈ coins, GradedBound (k ch) (advNext ch) (cntOf ch) restCard restErr) :
      GradedBound (.plainChallenge coins hNd hPos bad ns hf k) advNext
        (listSumNat cntOf coins) (coins.length * restCard)
        (RatBound.add ⟨bad, coins.length, hPos⟩ restErr)
  | oracleChallenge {C : Type} [DecidableEq C] {rest : OracleProtocolSpec} {cur : Prop}
      {acc : FullTranscript .oracle (Mode.challenge .oracle C rest) → Bool}
      {coins : List C} {hNd : ListNodup coins} {hPos : 0 < coins.length}
      {bad : Nat} {ns : C → Prop}
      {hf : ¬ cur → ∀ (L : List C), ListNodup L → (∀ ch ∈ L, ¬¬ ns ch) → L.length ≤ bad}
      {k : ∀ ch : C, RBRSoundnessTree .oracle rest (ns ch) (fun tr => acc ⟨ch, tr⟩)}
      {advNext : C → AdvProver .oracle rest}
      {cntOf : C → Nat} {restCard : Nat} {restErr : RatBound}
      (hCardPos : 0 < restCard)
      (hChildren : ∀ ch ∈ coins, GradedBound (k ch) (advNext ch) (cntOf ch) restCard restErr) :
      GradedBound (.oracleChallenge coins hNd hPos bad ns hf k) advNext
        (listSumNat cntOf coins) (coins.length * restCard)
        (RatBound.add ⟨bad, coins.length, hPos⟩ restErr)

private theorem gradedBound_cnt_le_card
    {m : Mode} {p : m.Tree} {cur : Prop} {acc : FullTranscript m p → Bool}
    {T : RBRSoundnessTree m p cur acc} {adv : AdvProver m p}
    {cnt card : Nat} {err : RatBound}
    (hg : GradedBound T adv cnt card err) : cnt ≤ card := by
  induction hg with
  | @done _ _ acc _ =>
      cases acc () <;> decide
  | plainMsg _ ih => exact ih
  | oracleMsg _ ih => exact ih
  | oracleCommit _ ih => exact ih
  | @plainChallenge _ _ _ _ _ coins _ _ _ _ _ _ _ cntOf restCard _ _ _ ih =>
      calc
        listSumNat cntOf coins ≤ listSumNat (fun _ => restCard) coins :=
          listSumNat_le cntOf (fun _ => restCard) coins ih
        _ = coins.length * restCard := listSumNat_const restCard coins
  | @oracleChallenge _ _ _ _ _ coins _ _ _ _ _ _ _ cntOf restCard _ _ _ ih =>
      calc
        listSumNat cntOf coins ≤ listSumNat (fun _ => restCard) coins :=
          listSumNat_le cntOf (fun _ => restCard) coins ih
        _ = coins.length * restCard := listSumNat_const restCard coins

theorem gradedBound_card_pos
    {m : Mode} {p : m.Tree} {cur : Prop} {acc : FullTranscript m p → Bool}
    {T : RBRSoundnessTree m p cur acc} {adv : AdvProver m p}
    {cnt card : Nat} {err : RatBound}
    (hg : GradedBound T adv cnt card err) : 0 < card := by
  induction hg with
  | done => exact Nat.zero_lt_one
  | plainMsg _ ih => exact ih
  | oracleMsg _ ih => exact ih
  | oracleCommit _ ih => exact ih
  | @plainChallenge _ _ _ _ _ _ _ hPos _ _ _ _ _ _ _ _ hCardPos _ _ =>
      exact Nat.mul_pos hPos hCardPos
  | @oracleChallenge _ _ _ _ _ _ _ hPos _ _ _ _ _ _ _ _ hCardPos _ _ =>
      exact Nat.mul_pos hPos hCardPos

private theorem challenge_pigeonhole_step {C : Type} [DecidableEq C]
    {cur : Prop} (hDoom : ¬ cur)
    (coins : List C) (hNd : ListNodup coins)
    (bad : Nat) (ns : C → Prop)
    (hf : ¬ cur → ∀ (L : List C), ListNodup L → (∀ ch ∈ L, ¬¬ ns ch) → L.length ≤ bad)
    (cntOf : C → Nat) (restCard : Nat) (restErr : RatBound) (hCardPos : 0 < restCard)
    (hCntUpper : ∀ ch ∈ coins, cntOf ch ≤ restCard)
    (ih : ∀ ch ∈ coins, ¬ ns ch → RatBound.le ⟨cntOf ch, restCard, hCardPos⟩ restErr) :
    listSumNat cntOf coins * (coins.length * restErr.den) ≤
      (bad * restErr.den + restErr.num * coins.length) * (coins.length * restCard) := by
  let exceeds : C → Bool := fun ch =>
    decide (restErr.num * restCard < cntOf ch * restErr.den)
  have hExceedsNotNot : ∀ ch ∈ coins, exceeds ch = true → ¬¬ ns ch := by
    intro ch hMem hEx hNotNs
    have hSub : RatBound.le ⟨cntOf ch, restCard, hCardPos⟩ restErr := ih ch hMem hNotNs
    unfold RatBound.le at hSub
    have hLt : restErr.num * restCard < cntOf ch * restErr.den := of_decide_eq_true hEx
    exact Nat.not_le_of_gt hLt hSub
  have hFilterLen : (coins.filter exceeds).length ≤ bad := by
    refine hf hDoom (coins.filter exceeds) (filter_nodup exceeds hNd) ?_
    intro ch hInF
    exact hExceedsNotNot ch (mem_of_filter exceeds hInF) (pred_of_filter exceeds hInF)
  have hPoint : ∀ ch ∈ coins,
      cntOf ch * restErr.den ≤
        (if exceeds ch then 1 else 0) * (restCard * restErr.den) + restErr.num * restCard := by
    intro ch hMem
    cases hEx : exceeds ch with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
        have hNotLt : ¬ (restErr.num * restCard < cntOf ch * restErr.den) :=
          of_decide_eq_false hEx
        exact Nat.le_of_not_lt hNotLt
    | true =>
        simp only [↓reduceIte, Nat.one_mul]
        exact Nat.le_trans (Nat.mul_le_mul_right restErr.den (hCntUpper ch hMem))
          (Nat.le_add_right _ _)
  have hSum : listSumNat cntOf coins * restErr.den ≤
      bad * (restCard * restErr.den) + coins.length * (restErr.num * restCard) := by
    calc
      listSumNat cntOf coins * restErr.den
          = listSumNat (fun ch => cntOf ch * restErr.den) coins :=
              (listSumNat_mul_right cntOf restErr.den coins).symm
      _   ≤ listSumNat (fun ch =>
              (if exceeds ch then 1 else 0) * (restCard * restErr.den) +
                restErr.num * restCard) coins :=
              listSumNat_le _ _ coins hPoint
      _   = listSumNat (fun ch => (if exceeds ch then 1 else 0) * (restCard * restErr.den)) coins +
              listSumNat (fun _ => restErr.num * restCard) coins :=
              listSumNat_add _ _ coins
      _   = (coins.filter exceeds).length * (restCard * restErr.den) +
              coins.length * (restErr.num * restCard) := by
              rw [listSumNat_indicator, listSumNat_const]
      _   ≤ bad * (restCard * restErr.den) + coins.length * (restErr.num * restCard) :=
              Nat.add_le_add_right (Nat.mul_le_mul_right _ hFilterLen) _
  have hMulC := Nat.mul_le_mul_left coins.length hSum
  have eL : listSumNat cntOf coins * (coins.length * restErr.den) =
      coins.length * (listSumNat cntOf coins * restErr.den) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (listSumNat cntOf coins) coins.length, Nat.mul_assoc]
  have eR : (bad * restErr.den + restErr.num * coins.length) * (coins.length * restCard) =
      coins.length * (bad * (restCard * restErr.den) + coins.length * (restErr.num * restCard)) := by
    rw [Nat.right_distrib, Nat.left_distrib]
    congr 1
    · rw [Nat.mul_mul_mul_comm bad restErr.den coins.length restCard,
          Nat.mul_comm bad coins.length, Nat.mul_comm restErr.den restCard, Nat.mul_assoc]
    · rw [Nat.mul_comm restErr.num coins.length,
          Nat.mul_mul_mul_comm coins.length restErr.num coins.length restCard, Nat.mul_assoc]
  rw [eL, eR]
  exact hMulC

/-- **Constructive Interactive RBR Pigeonhole Counting Theorem (`rbrTree_accept_count_le`).** -/
theorem rbrTree_accept_count_le
    {m : Mode} {p : m.Tree} {curState : Prop} {accepts : FullTranscript m p → Bool}
    {T : RBRSoundnessTree m p curState accepts} {adv : AdvProver m p}
    {cnt card : Nat} {err : RatBound}
    (hg : GradedBound T adv cnt card err)
    (hDoom : ¬ curState) :
    RatBound.le ⟨cnt, card, gradedBound_card_pos hg⟩ err := by
  induction hg with
  | done hfull =>
      unfold RatBound.le RatBound.zero
      dsimp only
      rw [hfull hDoom]
      exact Nat.zero_le _
  | @plainMsg _ _ _ _ _ hm _ x _ _ _ _ _ ih =>
      exact ih (hm hDoom x)
  | @oracleMsg _ _ _ _ _ hm _ x _ _ _ _ _ ih =>
      exact ih (hm hDoom x)
  | @oracleCommit _ _ _ _ _ _ hm _ x _ _ _ _ _ ih =>
      exact ih (hm hDoom x)
  | @plainChallenge _ _ _ _ _ coins hNd _ bad ns hf _ _ cntOf restCard restErr hCardPos hCh ih =>
      unfold RatBound.le RatBound.add
      dsimp only
      exact challenge_pigeonhole_step hDoom coins hNd bad ns hf cntOf restCard restErr hCardPos
        (fun ch hMem => gradedBound_cnt_le_card (hCh ch hMem)) ih
  | @oracleChallenge _ _ _ _ _ coins hNd _ bad ns hf _ _ cntOf restCard restErr hCardPos hCh ih =>
      unfold RatBound.le RatBound.add
      dsimp only
      exact challenge_pigeonhole_step hDoom coins hNd bad ns hf cntOf restCard restErr hCardPos
        (fun ch hMem => gradedBound_cnt_le_card (hCh ch hMem)) ih

end RBRSoundnessTree

/-- Streams for `witnessVeilProg` with algebraic multiplexer `selectFn`. -/
@[expose] def witnessGf2_64Streams : AlgebraicStreams GF2_64 where
  streamAt  := fun _ _ => GF2_64.zero
  selectFn  := fun c t f =>
    GF2_64.add (GF2_64.mul c t) (GF2_64.mul (GF2_64.add GF2_64.one c) f)
  fitsWidth := fun _ _ => true

end Aurora.Choreo

end
