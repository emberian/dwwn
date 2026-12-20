module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Core.Syntax
public import Aurora.Proof.MBP
public import Aurora.Proof.PresSquares

/-!
# `Aurora.Choreo.Core` — Mode-Indexed Choreographic EPP, `VEIL` Homomorphism, & Constructive `RBRSoundnessTree`

Mechanizes mode-indexed two-party interactive choreographies (`PlainPoly` / `OraclePoly`),
private prover state as type indices `P → Q`, public messages and challenges as lexical binders,
`Choreo.toPublic`, `Choreo.erase` definitional oracle erasure, and constructive `RBRSoundnessTree`
directly atop `Aurora.Core.ModesAndGrades`, `Aurora.Core.Syntax`, `Aurora.Proof.MBP`, and
`Aurora.Proof.PresSquares` (`0` Mathlib, `0 Classical.choice`, `0 ENNReal`, `0` dummy wire-0 statements):

1. **Constructive `RatBound` & Zero-Cast `Mode` (`PlainPoly` / `OraclePoly`) + Right-Growing `OracleScope` (`PrefixOf`)**.
2. **Once-Proved `VEIL` Affine-Pad Homomorphism (`veil_verifierOp_hom_sound`)**, QuickSilver 2-equation
   product soundness (`quicksilver_product_check_sound`), and pad-reuse secret-difference recovery
   (`reused_pad_recovers_secret_diff`).
3. **Unconditional Endpoint Projection (`epp_runEndpoints_eq_jointRun`)**, definitional oracle erasure
   (`eval_erase_eq`), countdown `repeatDown` (`repeatDown_succ_eq`), and `Aurora.Core.Syntax.CircuitMetrics`
   accounting on `Public.eval`.
4. **Constructive Interactive `RBRSoundnessTree` Pigeonhole Counting Bound (`rbrTree_accept_count_le`)**,
   lexical challenge scoping causality (`coin_order_causality`), and composable `pullWit_choreo_bind`.
-/

public section

namespace Aurora.Choreo

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Proof.MBP
open Aurora.Proof.PresSquares

/-! ## 1. Constructive Nonnegative Rational Bounds (`RatBound`, `0 ENNReal`) -/

/-- Exact nonnegative rational bound `num / den` (`den > 0`, `0` floats, `0 ENNReal`). -/
structure RatBound where
  num    : Nat
  den    : Nat
  denPos : 0 < den
  deriving DecidableEq, Repr

namespace RatBound

@[expose] def zero : RatBound := ⟨0, 1, Nat.zero_lt_one⟩
@[expose] def one : RatBound := ⟨1, 1, Nat.zero_lt_one⟩

@[expose] def add (a b : RatBound) : RatBound :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.denPos b.denPos⟩

@[expose] def scaleNat (k : Nat) (a : RatBound) : RatBound :=
  ⟨k * a.num, a.den, a.denPos⟩

@[expose] def le (a b : RatBound) : Prop :=
  a.num * b.den ≤ b.num * a.den

instance instDecidableLe (a b : RatBound) : Decidable (a.le b) :=
  inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))

theorem le_refl (a : RatBound) : a.le a :=
  Nat.le_refl (a.num * a.den)

theorem zero_le (a : RatBound) : zero.le a := by
  unfold le zero
  dsimp only
  rw [Nat.zero_mul]
  exact Nat.zero_le _

private theorem mul_four_swap (p q r s : Nat) :
    (p * q) * (r * s) = (p * r) * (q * s) := by
  rw [Nat.mul_assoc p q (r * s), ← Nat.mul_assoc q r s, Nat.mul_comm q r,
      Nat.mul_assoc r q s, ← Nat.mul_assoc p r (q * s)]

theorem le_trans {a b c : RatBound} (hab : a.le b) (hbc : b.le c) : a.le c := by
  unfold le at hab hbc ⊢
  have h₁ : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den :=
    Nat.mul_le_mul_right c.den hab
  have h₂ : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den :=
    Nat.mul_le_mul_right a.den hbc
  have e₁ : (a.num * c.den) * b.den = (a.num * b.den) * c.den := by
    rw [Nat.mul_assoc a.num c.den b.den, Nat.mul_comm c.den b.den,
        ← Nat.mul_assoc a.num b.den c.den]
  have e₂ : (b.num * a.den) * c.den = (b.num * c.den) * a.den := by
    rw [Nat.mul_assoc b.num a.den c.den, Nat.mul_comm a.den c.den,
        ← Nat.mul_assoc b.num c.den a.den]
  have e₃ : (c.num * b.den) * a.den = (c.num * a.den) * b.den := by
    rw [Nat.mul_assoc c.num b.den a.den, Nat.mul_comm b.den a.den,
        ← Nat.mul_assoc c.num a.den b.den]
  have hChain : (a.num * c.den) * b.den ≤ (c.num * a.den) * b.den := by
    rw [e₁, ← e₃]
    exact Nat.le_trans h₁ (by rwa [e₂])
  exact Nat.le_of_mul_le_mul_right hChain b.denPos

theorem add_le_add {a₁ b₁ a₂ b₂ : RatBound} (h₁ : a₁.le b₁) (h₂ : a₂.le b₂) :
    (a₁.add a₂).le (b₁.add b₂) := by
  unfold le add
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

/-! ## 2. Self-Contained `MovePoly` / `FreeTree` Protocol Spine & Zero-Cast `Mode` -/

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

@[expose] def toPlainSpec : OracleProtocolSpec → ProtocolSpec
  | .pure () => .pure ()
  | .liftBind (.message X) next => .liftBind (.message X) fun x => toPlainSpec (next x)
  | .liftBind (.oracle X _) next => .liftBind (.message X) fun _ => toPlainSpec (next ())
  | .liftBind (.challenge C) next => .liftBind (.challenge C) fun () => toPlainSpec (next ())

@[expose] def toPlainTranscript :
    (p : OracleProtocolSpec) → FullTranscript .oracle p → FullTranscript .plain (toPlainSpec p)
  | .pure (), () => ()
  | .liftBind (.message _) next, ⟨x, tr⟩ => ⟨x, toPlainTranscript (next x) tr⟩
  | .liftBind (.oracle _ _) next, ⟨x, tr⟩ => ⟨x, toPlainTranscript (next ()) tr⟩
  | .liftBind (.challenge _) next, ⟨ch, tr⟩ => ⟨ch, toPlainTranscript (next ()) tr⟩

@[expose] def ofPlainTranscript :
    (p : OracleProtocolSpec) → FullTranscript .plain (toPlainSpec p) → FullTranscript .oracle p
  | .pure (), () => ()
  | .liftBind (.message _) next, ⟨x, tr⟩ => ⟨x, ofPlainTranscript (next x) tr⟩
  | .liftBind (.oracle _ _) next, ⟨x, tr⟩ => ⟨x, ofPlainTranscript (next ()) tr⟩
  | .liftBind (.challenge _) next, ⟨ch, tr⟩ => ⟨ch, ofPlainTranscript (next ()) tr⟩

theorem toPlainTranscript_ofPlainTranscript :
    (p : OracleProtocolSpec) → (tr : FullTranscript .plain (toPlainSpec p)) →
    toPlainTranscript p (ofPlainTranscript p tr) = tr
  | .pure (), () => rfl
  | .liftBind (.message _) next, ⟨x, tr⟩ =>
      congrArg (Sigma.mk x) (toPlainTranscript_ofPlainTranscript (next x) tr)
  | .liftBind (.oracle _ _) next, ⟨x, tr⟩ =>
      congrArg (Sigma.mk x) (toPlainTranscript_ofPlainTranscript (next ()) tr)
  | .liftBind (.challenge _) next, ⟨ch, tr⟩ =>
      congrArg (Sigma.mk ch) (toPlainTranscript_ofPlainTranscript (next ()) tr)

theorem ofPlainTranscript_toPlainTranscript :
    (p : OracleProtocolSpec) → (tr : FullTranscript .oracle p) →
    ofPlainTranscript p (toPlainTranscript p tr) = tr
  | .pure (), () => rfl
  | .liftBind (.message _) next, ⟨x, tr⟩ =>
      congrArg (Sigma.mk x) (ofPlainTranscript_toPlainTranscript (next x) tr)
  | .liftBind (.oracle _ _) next, ⟨x, tr⟩ =>
      congrArg (Sigma.mk x) (ofPlainTranscript_toPlainTranscript (next ()) tr)
  | .liftBind (.challenge _) next, ⟨ch, tr⟩ =>
      congrArg (Sigma.mk ch) (ofPlainTranscript_toPlainTranscript (next ()) tr)

/-! ## 3. `OracleBundle`, `OracleMap`, Right-Growing `OracleScope`, & Linear `PrefixOf` -/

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

/-! ## 4. Constructive Ring Algebra & Once-Proved `VEIL` Affine-Pad Homomorphism -/

namespace CommRingAlgebra

variable {R : Type} (C : CommRingModel R)

@[expose] def sub (a b : R) : R :=
  C.add a (C.neg b)

theorem sub_self (a : R) : sub C a a = C.zero :=
  C.add_right_neg a

theorem eq_of_sub_eq_zero {a b : R} (h : sub C a b = C.zero) : a = b := by
  calc
    a = C.add a C.zero := (C.add_zero a).symm
    _ = C.add a (C.add (C.neg b) b) := by rw [C.add_left_neg b]
    _ = C.add (sub C a b) b := (C.add_assoc a (C.neg b) b).symm
    _ = C.add C.zero b := by rw [h]
    _ = b := C.zero_add b

theorem mul_neg_right (a b : R) : C.mul a (C.neg b) = C.neg (C.mul a b) := by
  have hSum : C.add (C.mul a b) (C.mul a (C.neg b)) = C.zero := by
    rw [← C.left_distrib, C.add_right_neg, C.mul_zero]
  calc
    C.mul a (C.neg b) = C.add C.zero (C.mul a (C.neg b)) := (C.zero_add _).symm
    _ = C.add (C.add (C.neg (C.mul a b)) (C.mul a b)) (C.mul a (C.neg b)) := by
          rw [C.add_left_neg]
    _ = C.add (C.neg (C.mul a b)) (C.add (C.mul a b) (C.mul a (C.neg b))) :=
          C.add_assoc _ _ _
    _ = C.add (C.neg (C.mul a b)) C.zero := by rw [hSum]
    _ = C.neg (C.mul a b) := C.add_zero _

theorem mul_neg_left (a b : R) : C.mul (C.neg a) b = C.neg (C.mul a b) := by
  rw [C.mul_comm, mul_neg_right, C.mul_comm]

theorem neg_add (a b : R) : C.neg (C.add a b) = C.add (C.neg a) (C.neg b) := by
  have hSum : C.add (C.add a b) (C.add (C.neg a) (C.neg b)) = C.zero := by
    rw [C.add_four_interchange, C.add_right_neg, C.add_right_neg, C.add_zero]
  calc
    C.neg (C.add a b) = C.add (C.neg (C.add a b)) C.zero := (C.add_zero _).symm
    _ = C.add (C.neg (C.add a b)) (C.add (C.add a b) (C.add (C.neg a) (C.neg b))) := by
          rw [hSum]
    _ = C.add (C.add (C.neg (C.add a b)) (C.add a b)) (C.add (C.neg a) (C.neg b)) :=
          (C.add_assoc _ _ _).symm
    _ = C.add C.zero (C.add (C.neg a) (C.neg b)) := by rw [C.add_left_neg]
    _ = C.add (C.neg a) (C.neg b) := C.zero_add _

theorem sub_add_cancel_right (x y t : R) :
    sub C (C.add x t) (C.add y t) = sub C x y := by
  dsimp only [sub]
  rw [neg_add C y t, C.add_four_interchange x (C.neg y) t (C.neg t),
      C.add_right_neg t, C.add_zero]

theorem mul_sub_right (a b c : R) :
    C.mul (sub C a b) c = sub C (C.mul a c) (C.mul b c) := by
  dsimp only [sub]
  rw [C.right_distrib, mul_neg_left]

end CommRingAlgebra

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

/-- Symbolic `VEIL` affine value `constPart + Σ_{(s, κ) ∈ padTerms} κ · pads(s)`. -/
structure HidVal (R : Type) where
  constPart : R
  padTerms  : List (Nat × R)
  deriving DecidableEq, Repr

@[expose] def evalPadTerms {R : Type} (C : CommRingModel R) (pads : Nat → R) :
    List (Nat × R) → R
  | [] => C.zero
  | (slot, κ) :: rest => C.add (C.mul κ (pads slot)) (evalPadTerms C pads rest)

theorem evalPadTerms_append {R : Type} (C : CommRingModel R) (pads : Nat → R) :
    (xs ys : List (Nat × R)) →
    evalPadTerms C pads (xs ++ ys) = C.add (evalPadTerms C pads xs) (evalPadTerms C pads ys)
  | [], ys => (C.zero_add (evalPadTerms C pads ys)).symm
  | (slot, κ) :: xs, ys => by
    simp only [List.cons_append, evalPadTerms, evalPadTerms_append C pads xs ys, C.add_assoc]

theorem evalPadTerms_scale {R : Type} (C : CommRingModel R) (pads : Nat → R) (c : R) :
    (xs : List (Nat × R)) →
    evalPadTerms C pads (xs.map fun p => (p.1, C.mul c p.2)) =
      C.mul c (evalPadTerms C pads xs)
  | [] => (C.mul_zero c).symm
  | (slot, κ) :: xs => by
    simp only [List.map_cons, evalPadTerms, evalPadTerms_scale C pads c xs,
      C.left_distrib, C.mul_assoc]

theorem evalPadTerms_neg {R : Type} (C : CommRingModel R) (pads : Nat → R) :
    (xs : List (Nat × R)) →
    evalPadTerms C pads (xs.map fun p => (p.1, C.neg p.2)) =
      C.neg (evalPadTerms C pads xs)
  | [] => C.neg_zero.symm
  | (slot, κ) :: xs => by
    simp only [List.map_cons, evalPadTerms, evalPadTerms_neg C pads xs,
      CommRingAlgebra.mul_neg_left, CommRingAlgebra.neg_add]

namespace HidVal

@[expose] def eval {R : Type} (C : CommRingModel R) (pads : Nat → R) (h : HidVal R) : R :=
  C.add h.constPart (evalPadTerms C pads h.padTerms)

@[expose] def ofConst {R : Type} (c : R) : HidVal R :=
  { constPart := c, padTerms := [] }

@[expose] def add {R : Type} (C : CommRingModel R) (x y : HidVal R) : HidVal R :=
  { constPart := C.add x.constPart y.constPart
    padTerms  := x.padTerms ++ y.padTerms }

@[expose] def neg {R : Type} (C : CommRingModel R) (x : HidVal R) : HidVal R :=
  { constPart := C.neg x.constPart
    padTerms  := x.padTerms.map fun p => (p.1, C.neg p.2) }

@[expose] def sub {R : Type} (C : CommRingModel R) (x y : HidVal R) : HidVal R :=
  add C x (neg C y)

@[expose] def scale {R : Type} (C : CommRingModel R) (k : R) (x : HidVal R) : HidVal R :=
  { constPart := C.mul k x.constPart
    padTerms  := x.padTerms.map fun p => (p.1, C.mul k p.2) }

theorem eval_ofConst {R : Type} (C : CommRingModel R) (pads : Nat → R) (c : R) :
    (ofConst c).eval C pads = c :=
  C.add_zero c

theorem eval_add {R : Type} (C : CommRingModel R) (pads : Nat → R) (x y : HidVal R) :
    (add C x y).eval C pads = C.add (x.eval C pads) (y.eval C pads) := by
  unfold eval add
  dsimp only
  rw [evalPadTerms_append]
  exact C.add_four_interchange _ _ _ _

theorem eval_neg {R : Type} (C : CommRingModel R) (pads : Nat → R) (x : HidVal R) :
    (neg C x).eval C pads = C.neg (x.eval C pads) := by
  unfold eval neg
  dsimp only
  rw [evalPadTerms_neg, CommRingAlgebra.neg_add]

theorem eval_sub {R : Type} (C : CommRingModel R) (pads : Nat → R) (x y : HidVal R) :
    (sub C x y).eval C pads = CommRingAlgebra.sub C (x.eval C pads) (y.eval C pads) := by
  unfold sub CommRingAlgebra.sub
  rw [eval_add, eval_neg]

theorem eval_scale {R : Type} (C : CommRingModel R) (pads : Nat → R) (k : R) (x : HidVal R) :
    (scale C k x).eval C pads = C.mul k (x.eval C pads) := by
  unfold eval scale
  dsimp only
  rw [evalPadTerms_scale, C.left_distrib]

end HidVal

/-- Advice tape for `VEIL` hiding execution over `VerifierOp R`. -/
structure VeilTape (R : Type) where
  maskedInput  : SecrecyLabel → Nat → HidVal R
  maskedMul    : Nat → HidVal R
  maskedSelect : Nat → HidVal R
  wordCheck    : Nat → Nat → Bool

structure VerifierVeilState (R : Type) where
  henv         : Nat → HidVal R
  bankQueries  : List (HidVal R)
  nonlinIdx    : Nat
  padSlotsUsed : Nat
  wordsOk      : Bool

@[expose] def setHidEnv {R : Type} (henv : Nat → HidVal R) (x : Nat) (v : HidVal R) :
    Nat → HidVal R :=
  fun y => if y = x then v else henv y

@[expose] def stepVerifierVeil {R : Type} (C : CommRingModel R) (T : VeilTape R)
    (st : VerifierVeilState R) (s : VerifierStep R) : VerifierVeilState R :=
  match s.op with
  | .input sec idx =>
      let padsDelta := if sec == .pub then 0 else 1
      { st with henv := setHidEnv st.henv s.dst (T.maskedInput sec idx)
                padSlotsUsed := st.padSlotsUsed + padsDelta }
  | .const v =>
      { st with henv := setHidEnv st.henv s.dst (HidVal.ofConst v) }
  | .add x y =>
      { st with henv := setHidEnv st.henv s.dst (HidVal.add C (st.henv x) (st.henv y)) }
  | .sub x y =>
      { st with henv := setHidEnv st.henv s.dst (HidVal.sub C (st.henv x) (st.henv y)) }
  | .lin c x =>
      { st with henv := setHidEnv st.henv s.dst (HidVal.scale C c (st.henv x)) }
  | .mul _ _ =>
      { st with henv := setHidEnv st.henv s.dst (T.maskedMul st.nonlinIdx)
                nonlinIdx := st.nonlinIdx + 1
                padSlotsUsed := st.padSlotsUsed + 3 }
  | .select _ _ _ =>
      { st with henv := setHidEnv st.henv s.dst (T.maskedSelect st.nonlinIdx)
                nonlinIdx := st.nonlinIdx + 1
                padSlotsUsed := st.padSlotsUsed + 3 }
  | .assertZero x =>
      { st with henv := setHidEnv st.henv s.dst (HidVal.ofConst C.zero)
                bankQueries := st.henv x :: st.bankQueries }
  | .assertWord bits x =>
      { st with henv := setHidEnv st.henv s.dst (st.henv x)
                wordsOk := st.wordsOk && T.wordCheck bits x }

@[expose] def initVeilState {R : Type} (C : CommRingModel R) : VerifierVeilState R :=
  { henv := fun _ => HidVal.ofConst C.zero
    bankQueries := []
    nonlinIdx := 0
    padSlotsUsed := 0
    wordsOk := true }

@[expose] def runVerifierVeil {R : Type} (C : CommRingModel R) (T : VeilTape R)
    (prog : List (VerifierStep R)) : VerifierVeilState R :=
  prog.foldl (stepVerifierVeil C T) (initVeilState C)

/-- Consistency contract between `VeilTape` (evaluated at `pads`) and `AlgebraicStreams`. -/
structure VeilConsistent {R : Type} (C : CommRingModel R) (pads : Nat → R)
    (T : VeilTape R) (S : AlgebraicStreams R) (prog : List (VerifierStep R)) : Prop where
  input_eq  : ∀ sec idx, (T.maskedInput sec idx).eval C pads = S.streamAt sec idx
  mul_eq    : ∀ (pre : List (VerifierStep R)) (dst x y : Nat) (suf : List (VerifierStep R)),
                prog = pre ++ ({ dst := dst, op := .mul x y } :: suf) →
                let st := pre.foldl (stepVerifierVeil C T) (initVeilState C)
                (T.maskedMul st.nonlinIdx).eval C pads =
                  C.mul ((st.henv x).eval C pads) ((st.henv y).eval C pads)
  select_eq : ∀ (pre : List (VerifierStep R)) (dst c t f : Nat) (suf : List (VerifierStep R)),
                prog = pre ++ ({ dst := dst, op := .select c t f } :: suf) →
                let st := pre.foldl (stepVerifierVeil C T) (initVeilState C)
                (T.maskedSelect st.nonlinIdx).eval C pads =
                  S.selectFn ((st.henv c).eval C pads) ((st.henv t).eval C pads)
                    ((st.henv f).eval C pads)
  word_eq   : ∀ (pre : List (VerifierStep R)) (dst bits x : Nat) (suf : List (VerifierStep R)),
                prog = pre ++ ({ dst := dst, op := .assertWord bits x } :: suf) →
                let st := pre.foldl (stepVerifierVeil C T) (initVeilState C)
                T.wordCheck bits x = S.fitsWidth bits ((st.henv x).eval C pads)

private theorem setHidEnv_eval_eq {R : Type} (C : CommRingModel R) (pads : Nat → R)
    (henv : Nat → HidVal R) (env : WireEnv R)
    (hEnv : ∀ v, (henv v).eval C pads = env v)
    (dst : Nat) (hv : HidVal R) (pv : R) (hVal : hv.eval C pads = pv) :
    ∀ v, (setHidEnv henv dst hv v).eval C pads = setWire env dst pv v := by
  intro v
  unfold setHidEnv setWire
  if hEq : v = dst then
    simp only [hEq, ↓reduceIte, hVal]
  else
    simp only [hEq, ↓reduceIte, hEnv v]

private theorem veil_hom_aux {R : Type} [DecidableEq R] (C : CommRingModel R)
    (pads : Nat → R) (T : VeilTape R) (S : AlgebraicStreams R)
    (hIn : ∀ sec idx, (T.maskedInput sec idx).eval C pads = S.streamAt sec idx) :
    (rem : List (VerifierStep R)) → (stV : VerifierVeilState R) → (stP : VerifierPlainState R) →
    (∀ v, (stV.henv v).eval C pads = stP.env v) →
    (stV.wordsOk = true → (∀ q ∈ stV.bankQueries, q.eval C pads = C.zero) → stP.ok = true) →
    (∀ pre dst x y suf, rem = pre ++ ({ dst := dst, op := .mul x y } :: suf) →
      let mid := pre.foldl (stepVerifierVeil C T) stV
      (T.maskedMul mid.nonlinIdx).eval C pads =
        C.mul ((mid.henv x).eval C pads) ((mid.henv y).eval C pads)) →
    (∀ pre dst c t f suf, rem = pre ++ ({ dst := dst, op := .select c t f } :: suf) →
      let mid := pre.foldl (stepVerifierVeil C T) stV
      (T.maskedSelect mid.nonlinIdx).eval C pads =
        S.selectFn ((mid.henv c).eval C pads) ((mid.henv t).eval C pads) ((mid.henv f).eval C pads)) →
    (∀ pre dst bits x suf, rem = pre ++ ({ dst := dst, op := .assertWord bits x } :: suf) →
      let mid := pre.foldl (stepVerifierVeil C T) stV
      T.wordCheck bits x = S.fitsWidth bits ((mid.henv x).eval C pads)) →
    let endV := rem.foldl (stepVerifierVeil C T) stV
    let endP := rem.foldl (stepVerifierPlain C S) stP
    (∀ v, (endV.henv v).eval C pads = endP.env v) ∧
    (endV.wordsOk = true → (∀ q ∈ endV.bankQueries, q.eval C pads = C.zero) → endP.ok = true)
  | [], _, _, hEnv, hOk, _, _, _ => ⟨hEnv, hOk⟩
  | s :: rest, stV, stP, hEnv, hOk, hMul, hSel, hWd => by
      have hMul' : ∀ pre dst x y suf, rest = pre ++ ({ dst := dst, op := .mul x y } :: suf) →
          let mid := pre.foldl (stepVerifierVeil C T) (stepVerifierVeil C T stV s)
          (T.maskedMul mid.nonlinIdx).eval C pads =
            C.mul ((mid.henv x).eval C pads) ((mid.henv y).eval C pads) :=
        fun pre dst x y suf hEq => hMul (s :: pre) dst x y suf (by rw [hEq]; rfl)
      have hSel' : ∀ pre dst c t f suf, rest = pre ++ ({ dst := dst, op := .select c t f } :: suf) →
          let mid := pre.foldl (stepVerifierVeil C T) (stepVerifierVeil C T stV s)
          (T.maskedSelect mid.nonlinIdx).eval C pads =
            S.selectFn ((mid.henv c).eval C pads) ((mid.henv t).eval C pads) ((mid.henv f).eval C pads) :=
        fun pre dst c t f suf hEq => hSel (s :: pre) dst c t f suf (by rw [hEq]; rfl)
      have hWd' : ∀ pre dst bits x suf, rest = pre ++ ({ dst := dst, op := .assertWord bits x } :: suf) →
          let mid := pre.foldl (stepVerifierVeil C T) (stepVerifierVeil C T stV s)
          T.wordCheck bits x = S.fitsWidth bits ((mid.henv x).eval C pads) :=
        fun pre dst bits x suf hEq => hWd (s :: pre) dst bits x suf (by rw [hEq]; rfl)
      rcases s with ⟨dst, op⟩
      cases op with
      | input sec idx =>
          exact veil_hom_aux C pads T S hIn rest _ _
            (setHidEnv_eval_eq C pads stV.henv stP.env hEnv dst _ _ (hIn sec idx))
            hOk hMul' hSel' hWd'
      | const v =>
          exact veil_hom_aux C pads T S hIn rest _ _
            (setHidEnv_eval_eq C pads stV.henv stP.env hEnv dst _ _ (HidVal.eval_ofConst C pads v))
            hOk hMul' hSel' hWd'
      | add x y =>
          exact veil_hom_aux C pads T S hIn rest _ _
            (setHidEnv_eval_eq C pads stV.henv stP.env hEnv dst _ _
              (by rw [HidVal.eval_add, hEnv x, hEnv y]))
            hOk hMul' hSel' hWd'
      | sub x y =>
          exact veil_hom_aux C pads T S hIn rest _ _
            (setHidEnv_eval_eq C pads stV.henv stP.env hEnv dst _ _
              (by rw [HidVal.eval_sub, hEnv x, hEnv y]))
            hOk hMul' hSel' hWd'
      | lin c x =>
          exact veil_hom_aux C pads T S hIn rest _ _
            (setHidEnv_eval_eq C pads stV.henv stP.env hEnv dst _ _
              (by rw [HidVal.eval_scale, hEnv x]))
            hOk hMul' hSel' hWd'
      | mul x y =>
          have hHead := hMul [] dst x y rest rfl
          dsimp only [List.foldl] at hHead
          exact veil_hom_aux C pads T S hIn rest _ _
            (setHidEnv_eval_eq C pads stV.henv stP.env hEnv dst _ _
              (by rw [hHead, hEnv x, hEnv y]))
            hOk hMul' hSel' hWd'
      | select c t f =>
          have hHead := hSel [] dst c t f rest rfl
          dsimp only [List.foldl] at hHead
          exact veil_hom_aux C pads T S hIn rest _ _
            (setHidEnv_eval_eq C pads stV.henv stP.env hEnv dst _ _
              (by rw [hHead, hEnv c, hEnv t, hEnv f]))
            hOk hMul' hSel' hWd'
      | assertZero x =>
          refine veil_hom_aux C pads T S hIn rest _ _
            (setHidEnv_eval_eq C pads stV.henv stP.env hEnv dst _ _
              (HidVal.eval_ofConst C pads C.zero)) ?_ hMul' hSel' hWd'
          intro hW hQ
          have hPrev := hOk hW (fun q hq => hQ q (.tail _ hq))
          have hThis := hQ (stV.henv x) (.head _)
          rw [hEnv x] at hThis
          simp only [stepVerifierPlain, hPrev, hThis, decide_true, Bool.and_self]
      | assertWord bits x =>
          have hHead := hWd [] dst bits x rest rfl
          dsimp only [List.foldl] at hHead
          refine veil_hom_aux C pads T S hIn rest _ _
            (setHidEnv_eval_eq C pads stV.henv stP.env hEnv dst _ _ (hEnv x)) ?_
            hMul' hSel' hWd'
          intro hW hQ
          simp only [stepVerifierVeil, Bool.and_eq_true] at hW
          have hPrev := hOk hW.1 hQ
          rw [hHead, hEnv x] at hW
          simp only [stepVerifierPlain, hPrev, hW.2, Bool.and_self]

/-- **Universal `VEIL` Affine-Pad Homomorphism (`veil_verifierOp_hom_sound`):**
Proved once by structural induction over `List (VerifierStep R)`: satisfaction of `VEIL`'s
public word checks and linear pad-bank queries implies acceptance of `runVerifierPlain` with
identical wire values. -/
theorem veil_verifierOp_hom_sound {R : Type} [DecidableEq R] (C : CommRingModel R)
    (pads : Nat → R) (T : VeilTape R) (S : AlgebraicStreams R) (prog : List (VerifierStep R))
    (hCons : VeilConsistent C pads T S prog) :
    (∀ v, ((runVerifierVeil C T prog).henv v).eval C pads = (runVerifierPlain C S prog).env v) ∧
    ((runVerifierVeil C T prog).wordsOk = true →
      (∀ q ∈ (runVerifierVeil C T prog).bankQueries, q.eval C pads = C.zero) →
      (runVerifierPlain C S prog).ok = true) :=
  veil_hom_aux C pads T S hCons.input_eq prog (initVeilState C)
    { env := fun _ => C.zero, ok := true }
    (fun _ => HidVal.eval_ofConst C pads C.zero)
    (fun _ _ => rfl)
    hCons.mul_eq hCons.select_eq hCons.word_eq

/-- **QuickSilver 2-Equation Product Soundness (`quicksilver_product_check_sound`):**
Over any `CommRingModel R`, if `z = e·a + α ∧ z·b = e·w + t` holds at two challenges `e, e'`
whose difference `e - e'` has multiplicative inverse `inv`, then `w = a · b`. -/
theorem quicksilver_product_check_sound {R : Type} (C : CommRingModel R)
    (e e' inv a b w α t z z' : R)
    (hInv : C.mul (CommRingAlgebra.sub C e e') inv = C.one)
    (h₁ : z = C.add (C.mul e a) α ∧ C.mul z b = C.add (C.mul e w) t)
    (h₂ : z' = C.add (C.mul e' a) α ∧ C.mul z' b = C.add (C.mul e' w) t) :
    w = C.mul a b := by
  have eq₁ : C.add (C.mul e (C.mul a b)) (C.mul α b) = C.add (C.mul e w) t := by
    calc
      C.add (C.mul e (C.mul a b)) (C.mul α b)
          = C.add (C.mul (C.mul e a) b) (C.mul α b) := by rw [C.mul_assoc]
      _   = C.mul (C.add (C.mul e a) α) b := (C.right_distrib _ _ _).symm
      _   = C.mul z b := by rw [← h₁.1]
      _   = C.add (C.mul e w) t := h₁.2
  have eq₂ : C.add (C.mul e' (C.mul a b)) (C.mul α b) = C.add (C.mul e' w) t := by
    calc
      C.add (C.mul e' (C.mul a b)) (C.mul α b)
          = C.add (C.mul (C.mul e' a) b) (C.mul α b) := by rw [C.mul_assoc]
      _   = C.mul (C.add (C.mul e' a) α) b := (C.right_distrib _ _ _).symm
      _   = C.mul z' b := by rw [← h₂.1]
      _   = C.add (C.mul e' w) t := h₂.2
  have hDiff : C.mul (CommRingAlgebra.sub C e e') (C.mul a b) =
      C.mul (CommRingAlgebra.sub C e e') w := by
    calc
      C.mul (CommRingAlgebra.sub C e e') (C.mul a b)
          = CommRingAlgebra.sub C (C.mul e (C.mul a b)) (C.mul e' (C.mul a b)) :=
              CommRingAlgebra.mul_sub_right C e e' (C.mul a b)
      _   = CommRingAlgebra.sub C
              (C.add (C.mul e (C.mul a b)) (C.mul α b))
              (C.add (C.mul e' (C.mul a b)) (C.mul α b)) :=
              (CommRingAlgebra.sub_add_cancel_right C _ _ (C.mul α b)).symm
      _   = CommRingAlgebra.sub C (C.add (C.mul e w) t) (C.add (C.mul e' w) t) := by
              rw [eq₁, eq₂]
      _   = CommRingAlgebra.sub C (C.mul e w) (C.mul e' w) :=
              CommRingAlgebra.sub_add_cancel_right C _ _ t
      _   = C.mul (CommRingAlgebra.sub C e e') w :=
              (CommRingAlgebra.mul_sub_right C e e' w).symm
  have hInvL : C.mul inv (CommRingAlgebra.sub C e e') = C.one := by
    rw [C.mul_comm]
    exact hInv
  calc
    w = C.mul C.one w := (C.one_mul w).symm
    _ = C.mul (C.mul inv (CommRingAlgebra.sub C e e')) w := by rw [hInvL]
    _ = C.mul inv (C.mul (CommRingAlgebra.sub C e e') w) := C.mul_assoc _ _ _
    _ = C.mul inv (C.mul (CommRingAlgebra.sub C e e') (C.mul a b)) := by rw [← hDiff]
    _ = C.mul (C.mul inv (CommRingAlgebra.sub C e e')) (C.mul a b) := (C.mul_assoc _ _ _).symm
    _ = C.mul C.one (C.mul a b) := by rw [hInvL]
    _ = C.mul a b := C.one_mul _

/-- **Pad-Reuse Secret-Difference Recovery (`reused_pad_recovers_secret_diff`):**
Masking two secret messages `(m₀, m₁)` under the same affine pad `p` recovers `m₀ - m₁` identically
across every observationally indistinguishable `(m₀', m₁', p')`. -/
theorem reused_pad_recovers_secret_diff {R : Type} (C : CommRingModel R)
    (m₀ m₁ m₀' m₁' p p' : R)
    (h₀ : C.add m₀ p = C.add m₀' p')
    (h₁ : C.add m₁ p = C.add m₁' p') :
    CommRingAlgebra.sub C m₀ m₁ = CommRingAlgebra.sub C m₀' m₁' := by
  calc
    CommRingAlgebra.sub C m₀ m₁
        = CommRingAlgebra.sub C (C.add m₀ p) (C.add m₁ p) :=
            (CommRingAlgebra.sub_add_cancel_right C m₀ m₁ p).symm
    _   = CommRingAlgebra.sub C (C.add m₀' p') (C.add m₁' p') := by rw [h₀, h₁]
    _   = CommRingAlgebra.sub C m₀' m₁' :=
            CommRingAlgebra.sub_add_cancel_right C m₀' m₁' p'

/-! ## 5. `VerifierComp`, `Choreo`, `Public` (`C.toPublic`), & Real `CircuitMetrics` Accounting -/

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

@[expose] def bind {c : OracleScope} {R : Type} {α β : Type} :
    VerifierComp c R α → (α → VerifierComp c R β) → VerifierComp c R β
  | .pure a, f => f a
  | .queryThen h q k, f => .queryThen h q fun r => bind (k r) f
  | .vopBlock name ops k, f => .vopBlock name ops fun env => bind (k env) f
  | .checkThen name ok k, f => .checkThen name ok (bind k f)

instance (c : OracleScope) (R : Type) : Monad (VerifierComp c R) where
  pure := VerifierComp.pure
  bind := VerifierComp.bind

private theorem bind_pure_right {c : OracleScope} {R α : Type} :
    (p : VerifierComp c R α) → p.bind VerifierComp.pure = p
  | .pure _ => rfl
  | .queryThen _ _ k => congrArg _ (funext fun r => bind_pure_right (k r))
  | .vopBlock _ _ k => congrArg _ (funext fun env => bind_pure_right (k env))
  | .checkThen _ _ k => congrArg _ (bind_pure_right k)

private theorem bind_assoc_law {c : OracleScope} {R α β γ : Type} :
    (p : VerifierComp c R α) → (f : α → VerifierComp c R β) → (g : β → VerifierComp c R γ) →
    (p.bind f).bind g = p.bind fun a => (f a).bind g
  | .pure _, _, _ => rfl
  | .queryThen _ _ k, f, g => congrArg _ (funext fun r => bind_assoc_law (k r) f g)
  | .vopBlock _ _ k, f, g => congrArg _ (funext fun env => bind_assoc_law (k env) f g)
  | .checkThen _ _ k, f, g => congrArg _ (bind_assoc_law k f g)

instance (c : OracleScope) (R : Type) : LawfulMonad (VerifierComp c R) :=
  LawfulMonad.mk'
    (id_map := bind_pure_right)
    (pure_bind := fun _ _ => rfl)
    (bind_assoc := bind_assoc_law)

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

namespace Public

/-- Evaluate a public choreography, accumulating verifier checks, `Aurora.Core.Syntax.CircuitMetrics`,
and output `(StmtOut × Out.Data)` without any dummy wire-0 statements. -/
@[expose] def eval : {m : Mode} → {c : OracleScope} → {R : Type} → [DecidableEq R] →
    {Out : OracleBundle} → {StmtOut : Type} → {p : m.Tree} →
    CommRingModel R → AlgebraicStreams R →
    Public m c R Out StmtOut p → c.bundle.Data → FullTranscript m p →
    List VerifierCheck × CircuitMetrics × StmtOut × Out.Data
  | _, _, _, _, _, _, _, C, S, .finish out decision, d, () =>
      let ev := decision.eval C S d
      (ev.1, ev.2.1, ev.2.2, out.f d)
  | .plain, _, _, _, _, _, _, C, S, .send _ k, d, ⟨x, tr⟩ =>
      let ev := (k x).eval C S d tr
      (ev.1, CircuitMetrics.seq { CircuitMetrics.zero with committedCells := 1 } ev.2.1, ev.2.2)
  | .oracle, _, _, _, _, _, _, C, S, .send _ k, d, ⟨x, tr⟩ =>
      let ev := (k x).eval C S d tr
      (ev.1, CircuitMetrics.seq { CircuitMetrics.zero with committedCells := 1 } ev.2.1, ev.2.2)
  | .oracle, c, _, _, _, _, _, C, S, .sendOracle X I k, d, ⟨x, tr⟩ =>
      let ev := (k (OracleMap.snd c.bundle (OracleBundle.of X I))).eval C S (d, x) tr
      (ev.1, CircuitMetrics.seq { CircuitMetrics.zero with committedCells := 1 } ev.2.1, ev.2.2)
  | .plain, _, _, _, _, _, _, C, S, .challenge _ k, d, ⟨ch, tr⟩ =>
      let ev := (k ch).eval C S d tr
      (ev.1, CircuitMetrics.seq { CircuitMetrics.zero with transcriptSqueezes := 1 } ev.2.1, ev.2.2)
  | .oracle, _, _, _, _, _, _, C, S, .challenge _ k, d, ⟨ch, tr⟩ =>
      let ev := (k ch).eval C S d tr
      (ev.1, CircuitMetrics.seq { CircuitMetrics.zero with transcriptSqueezes := 1 } ev.2.1, ev.2.2)
  | _, _, _, _, _, _, _, C, S, .verifierRun prog k, d, tr =>
      let ev₁ := prog.eval C S d
      let ev₂ := (k ev₁.2.2).eval C S d tr
      (ev₁.1 ++ ev₂.1, CircuitMetrics.seq ev₁.2.1 ev₂.2.1, ev₂.2.2)

@[expose] def verify {m : Mode} {c : OracleScope} {R : Type} [DecidableEq R]
    {Out : OracleBundle} {StmtOut : Type} {p : m.Tree}
    (C : CommRingModel R) (S : AlgebraicStreams R)
    (s : Public m c R Out StmtOut p) (d : c.bundle.Data) (tr : FullTranscript m p) :
    Option (StmtOut × Out.Data) :=
  let ev := s.eval C S d tr
  if ev.1.all VerifierCheck.holds then some ev.2.2 else none

end Public

namespace Choreo

@[expose] def check {m : Mode} {c : OracleScope} {R : Type} {Out : OracleBundle}
    {P Q StmtOut : Type} {p : m.Tree} (name : String) (ok : Bool)
    (k : Choreo m c R Out P Q StmtOut p) : Choreo m c R Out P Q StmtOut p :=
  .verifierRun (VerifierComp.check name ok) fun () => k

@[expose] def mapBundle : {m : Mode} → {c c' : OracleScope} → {R : Type} → {Out : OracleBundle} →
    {P Q StmtOut : Type} → {p : m.Tree} →
    Choreo m c R Out P Q StmtOut p → OracleMap c'.bundle c.bundle →
    Choreo m c' R Out P Q StmtOut p
  | _, _, _, _, _, _, _, _, _, .finish out decision, m =>
      .finish (out.comp m) (decision.mapBundle m)
  | _, _, _, _, _, _, _, _, _, .send X msg k, m =>
      .send X (fun p d' => msg p (m.f d')) fun x => (k x).mapBundle m
  | .oracle, c, c', _, _, _, _, _, _, .sendOracle X I msg k, m =>
      .sendOracle X I (fun p d' => msg p (m.f d')) fun _ =>
        (k (OracleMap.snd c.bundle (OracleBundle.of X I))).mapBundle
          (c' := .extend c' (OracleBundle.of X I))
          (m.par (OracleMap.id (OracleBundle.of X I)))
  | _, _, _, _, _, _, _, _, _, .challenge C k, m =>
      .challenge C fun ch => (k ch).mapBundle m
  | _, _, _, _, _, _, _, _, _, .proverUpdate step k, m =>
      .proverUpdate (fun p d' => step p (m.f d')) (k.mapBundle m)
  | _, _, _, _, _, _, _, _, _, .verifierRun prog k, m =>
      .verifierRun (prog.mapBundle m) fun a => (k a).mapBundle m

@[expose] def toPublic : {m : Mode} → {c : OracleScope} → {R : Type} → {Out : OracleBundle} →
    {P Q StmtOut : Type} → {p : m.Tree} →
    Choreo m c R Out P Q StmtOut p → Public m c R Out StmtOut p
  | _, _, _, _, _, _, _, _, .finish out decision => .finish out decision
  | _, _, _, _, _, _, _, _, .send X _ k => .send X fun x => (k x).toPublic
  | _, _, _, _, _, _, _, _, .sendOracle X I _ k => .sendOracle X I fun h => (k h).toPublic
  | _, _, _, _, _, _, _, _, .challenge C k => .challenge C fun ch => (k ch).toPublic
  | _, _, _, _, _, _, _, _, .proverUpdate _ k => k.toPublic
  | _, _, _, _, _, _, _, _, .verifierRun prog k => .verifierRun prog fun a => (k a).toPublic

@[expose] def eval : {m : Mode} → {c : OracleScope} → {R : Type} → [DecidableEq R] →
    {Out : OracleBundle} → {P Q StmtOut : Type} → {p : m.Tree} →
    CommRingModel R → AlgebraicStreams R →
    Choreo m c R Out P Q StmtOut p → c.bundle.Data → FullTranscript m p →
    List VerifierCheck × StmtOut × Out.Data
  | _, _, _, _, _, _, _, _, _, C, S, .finish out decision, d, () =>
      let ev := decision.eval C S d
      (ev.1, ev.2.2, out.f d)
  | .plain, _, _, _, _, _, _, _, _, C, S, .send _ _ k, d, ⟨x, tr⟩ => (k x).eval C S d tr
  | .oracle, _, _, _, _, _, _, _, _, C, S, .send _ _ k, d, ⟨x, tr⟩ => (k x).eval C S d tr
  | .oracle, c, _, _, _, _, _, _, _, C, S, .sendOracle X I _ k, d, ⟨x, tr⟩ =>
      (k (OracleMap.snd c.bundle (OracleBundle.of X I))).eval C S (d, x) tr
  | .plain, _, _, _, _, _, _, _, _, C, S, .challenge _ k, d, ⟨ch, tr⟩ => (k ch).eval C S d tr
  | .oracle, _, _, _, _, _, _, _, _, C, S, .challenge _ k, d, ⟨ch, tr⟩ => (k ch).eval C S d tr
  | _, _, _, _, _, _, _, _, _, C, S, .proverUpdate _ k, d, tr => k.eval C S d tr
  | _, _, _, _, _, _, _, _, _, C, S, .verifierRun prog k, d, tr =>
      let ev₁ := prog.eval C S d
      let ev₂ := (k ev₁.2.2).eval C S d tr
      (ev₁.1 ++ ev₂.1, ev₂.2)

theorem eval_toPublic : {m : Mode} → {c : OracleScope} → {R : Type} → [DecidableEq R] →
    {Out : OracleBundle} → {P Q StmtOut : Type} → {p : m.Tree} →
    (C : CommRingModel R) → (S : AlgebraicStreams R) →
    (s : Choreo m c R Out P Q StmtOut p) → (d : c.bundle.Data) → (tr : FullTranscript m p) →
    (s.toPublic.eval C S d tr).1 = (s.eval C S d tr).1 ∧
    (s.toPublic.eval C S d tr).2.2 = (s.eval C S d tr).2
  | _, _, _, _, _, _, _, _, _, _, _, .finish _ _, _, () => ⟨rfl, rfl⟩
  | .plain, _, _, _, _, _, _, _, _, C, S, .send _ _ k, d, ⟨x, tr⟩ => eval_toPublic C S (k x) d tr
  | .oracle, _, _, _, _, _, _, _, _, C, S, .send _ _ k, d, ⟨x, tr⟩ => eval_toPublic C S (k x) d tr
  | .oracle, c, _, _, _, _, _, _, _, C, S, .sendOracle X I _ k, d, ⟨x, tr⟩ =>
      eval_toPublic C S (k (OracleMap.snd c.bundle (OracleBundle.of X I))) (d, x) tr
  | .plain, _, _, _, _, _, _, _, _, C, S, .challenge _ k, d, ⟨ch, tr⟩ =>
      eval_toPublic C S (k ch) d tr
  | .oracle, _, _, _, _, _, _, _, _, C, S, .challenge _ k, d, ⟨ch, tr⟩ =>
      eval_toPublic C S (k ch) d tr
  | _, _, _, _, _, _, _, _, _, C, S, .proverUpdate _ k, d, tr => eval_toPublic C S k d tr
  | _, _, _, _, _, _, _, _, _, C, S, .verifierRun prog k, d, tr => by
      have ih := eval_toPublic C S (k (prog.eval C S d).2.2) d tr
      dsimp only [toPublic, Public.eval, eval]
      exact ⟨congrArg (_ ++ ·) ih.1, ih.2⟩

@[expose] def verify {m : Mode} {In Out : OracleBundle} {R : Type} [DecidableEq R]
    {StmtIn P Q StmtOut : Type} {p : m.Tree}
    (C : CommRingModel R) (S : AlgebraicStreams R)
    (s : StmtIn → Choreo m (.base In) R Out P Q StmtOut p)
    (stmt : StmtIn) (inData : In.Data) (tr : FullTranscript m p) :
    Option (StmtOut × Out.Data) :=
  (s stmt).toPublic.verify C S inData tr

theorem verifier_eq_of_toPublic_eq {m : Mode} {In Out : OracleBundle} {R : Type} [DecidableEq R]
    {StmtIn P Q P' Q' StmtOut : Type} {p : m.Tree}
    (C : CommRingModel R) (S : AlgebraicStreams R)
    (s₁ : StmtIn → Choreo m (.base In) R Out P Q StmtOut p)
    (s₂ : StmtIn → Choreo m (.base In) R Out P' Q' StmtOut p)
    (hPub : ∀ x, (s₁ x).toPublic = (s₂ x).toPublic) :
    verify C S s₁ = verify C S s₂ := by
  funext stmt inData tr
  unfold verify
  rw [hPub stmt]

/-! ## 6. Sequential Composition (`bind`), Countdown `repeatDown`, EPP, & Definitional `erase` -/

@[expose] def bind {m : Mode} {c : OracleScope} {R : Type} {Mid Out : OracleBundle}
    {P Q W StmtMid StmtOut : Type} {p₁ p₂ : m.Tree}
    (s₁ : Choreo m c R Mid P Q StmtMid p₁)
    (s₂ : StmtMid → Choreo m (.base Mid) R Out Q W StmtOut p₂) :
    Choreo m c R Out P W StmtOut (p₁.append p₂) :=
  match m, c, P, p₁, s₁ with
  | _, _, _, _, .finish out decision =>
      .verifierRun decision fun mid => (s₂ mid).mapBundle out
  | .plain, _, _, _, .send X msg k =>
      .send X msg fun x => (k x).bind s₂
  | .oracle, _, _, _, .send X msg k =>
      .send X msg fun x => (k x).bind s₂
  | .oracle, _, _, _, .sendOracle X I msg k =>
      .sendOracle X I msg fun h => (k h).bind s₂
  | .plain, _, _, _, .challenge C k =>
      .challenge C fun ch => (k ch).bind s₂
  | .oracle, _, _, _, .challenge C k =>
      .challenge C fun ch => (k ch).bind s₂
  | _, _, _, _, .proverUpdate step k =>
      .proverUpdate step (k.bind s₂)
  | _, _, _, _, .verifierRun prog k =>
      .verifierRun prog fun a => (k a).bind s₂

@[expose] def repeatDownTree {m : Mode} (roundTree : Nat → m.Tree) : Nat → m.Tree
  | 0 => .pure ()
  | k + 1 => (roundTree k).append (repeatDownTree roundTree k)

@[expose] def repeatDown {m : Mode} {B : OracleBundle} {R P Stmt : Type}
    {roundTree : Nat → m.Tree}
    (step : (k : Nat) → Stmt → Choreo m (.base B) R B P P Stmt (roundTree k)) :
    (n : Nat) → Stmt → Choreo m (.base B) R B P P Stmt (repeatDownTree roundTree n)
  | 0, st => .finish (OracleMap.id B) (.pure st)
  | k + 1, st => (step k st).bind (repeatDown step k)

theorem repeatDown_succ_eq {m : Mode} {B : OracleBundle} {R P Stmt : Type}
    {roundTree : Nat → m.Tree}
    (step : (k : Nat) → Stmt → Choreo m (.base B) R B P P Stmt (roundTree k))
    (k : Nat) (st : Stmt) :
    repeatDown step (k + 1) st = (step k st).bind (repeatDown step k) ∧
    repeatDown step 0 st = .finish (OracleMap.id B) (.pure st) :=
  ⟨rfl, rfl⟩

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

@[expose] def execPlainEndpoint {OutVal Q : Type} :
    {p : ProtocolSpec} →
    ProverEndpoint OutVal Q .plain p → ChallengeSupply .plain p →
    FullTranscript .plain p × (OutVal × Q)
  | .pure (), res, () => ((), res)
  | .liftBind (.message _) _, ⟨x, k⟩, cs =>
      let ep := execPlainEndpoint k (cs x)
      (⟨x, ep.1⟩, ep.2)
  | .liftBind (.challenge _) _, k, ⟨ch, cs⟩ =>
      let ep := execPlainEndpoint (k ch) cs
      (⟨ch, ep.1⟩, ep.2)

@[expose] def execOracleEndpoint {OutVal Q : Type} :
    {p : OracleProtocolSpec} →
    ProverEndpoint OutVal Q .oracle p → ChallengeSupply .oracle p →
    FullTranscript .oracle p × (OutVal × Q)
  | .pure (), res, () => ((), res)
  | .liftBind (.message _) _, ⟨x, k⟩, cs =>
      let ep := execOracleEndpoint k (cs x)
      (⟨x, ep.1⟩, ep.2)
  | .liftBind (.oracle _ _) _, ⟨x, k⟩, cs =>
      let ep := execOracleEndpoint k (cs x)
      (⟨x, ep.1⟩, ep.2)
  | .liftBind (.challenge _) _, k, ⟨ch, cs⟩ =>
      let ep := execOracleEndpoint (k ch) cs
      (⟨ch, ep.1⟩, ep.2)

@[expose] def execProverEndpoint {OutVal Q : Type} :
    {m : Mode} → {p : m.Tree} →
    ProverEndpoint OutVal Q m p → ChallengeSupply m p →
    FullTranscript m p × (OutVal × Q)
  | .plain, _, prov, cs => execPlainEndpoint prov cs
  | .oracle, _, prov, cs => execOracleEndpoint prov cs

structure RunOutcome (m : Mode) (p : m.Tree) (StmtOut OutData Q : Type) where
  transcript : FullTranscript m p
  proverOut  : (StmtOut × OutData) × Q
  verdict    : Option (StmtOut × OutData)

@[expose] def runEndpoints {m : Mode} {c : OracleScope} {R : Type} [DecidableEq R]
    {Out : OracleBundle} {Q StmtOut : Type} {p : m.Tree}
    (C : CommRingModel R) (S : AlgebraicStreams R)
    (prov : ProverEndpoint (StmtOut × Out.Data) Q m p)
    (pub : Public m c R Out StmtOut p)
    (d : c.bundle.Data) (chals : ChallengeSupply m p) :
    RunOutcome m p StmtOut Out.Data Q :=
  let ep := execProverEndpoint prov chals
  { transcript := ep.1, proverOut := ep.2, verdict := pub.verify C S d ep.1 }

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

private theorem epp_aux {Out : OracleBundle} {Q StmtOut : Type} :
    {m : Mode} → {c : OracleScope} → {R : Type} → [DecidableEq R] → {P : Type} → {p : m.Tree} →
    (C : CommRingModel R) → (S : AlgebraicStreams R) →
    (s : Choreo m c R Out P Q StmtOut p) → (pState : P) → (d : c.bundle.Data) →
    (okSoFar : Bool) → (chals : ChallengeSupply m p) →
    (let ep := execProverEndpoint (s.toProver C S pState d) chals
     let ev := s.toPublic.eval C S d ep.1
     ({ transcript := ep.1
        proverOut  := ep.2
        verdict    := if okSoFar && ev.1.all VerifierCheck.holds then some ev.2.2 else none } :
       RunOutcome m p StmtOut Out.Data Q)) =
    s.jointRunAux C S pState d okSoFar chals
  | m, _, _, _, _, _, _, _, .finish _ _, _, _, _, () => by
      cases m <;> rfl
  | .plain, _, _, _, _, _, C, S, .send _ msg k, pState, d, okSoFar, chals => by
      rcases hMsg : msg pState d with ⟨x, p'⟩
      have ih := epp_aux C S (k x) p' d okSoFar (chals x)
      dsimp only [toProver, toPublic, jointRunAux]
      rw [hMsg]
      dsimp only [execProverEndpoint, execPlainEndpoint, Public.eval]
      change _ = _ at ih
      dsimp only [execProverEndpoint] at ih
      rw [← ih]
      rfl
  | .oracle, _, _, _, _, _, C, S, .send _ msg k, pState, d, okSoFar, chals => by
      rcases hMsg : msg pState d with ⟨x, p'⟩
      have ih := epp_aux C S (k x) p' d okSoFar (chals x)
      dsimp only [toProver, toPublic, jointRunAux]
      rw [hMsg]
      dsimp only [execProverEndpoint, execOracleEndpoint, Public.eval]
      change _ = _ at ih
      dsimp only [execProverEndpoint] at ih
      rw [← ih]
      rfl
  | .oracle, c, _, _, _, _, C, S, .sendOracle X I msg k, pState, d, okSoFar, chals => by
      rcases hMsg : msg pState d with ⟨x, p'⟩
      have ih := epp_aux C S (k (OracleMap.snd c.bundle (OracleBundle.of X I))) p' (d, x)
        okSoFar (chals x)
      dsimp only [toProver, toPublic, jointRunAux]
      rw [hMsg]
      dsimp only [execProverEndpoint, execOracleEndpoint, Public.eval]
      change _ = _ at ih
      dsimp only [execProverEndpoint] at ih
      rw [← ih]
      rfl
  | .plain, _, _, _, _, _, C, S, .challenge _ k, pState, d, okSoFar, ⟨ch, chals⟩ => by
      have ih := epp_aux C S (k ch) pState d okSoFar chals
      dsimp only [toProver, toPublic, jointRunAux, execProverEndpoint, execPlainEndpoint, Public.eval]
      change _ = _ at ih
      dsimp only [execProverEndpoint] at ih
      rw [← ih]
  | .oracle, _, _, _, _, _, C, S, .challenge _ k, pState, d, okSoFar, ⟨ch, chals⟩ => by
      have ih := epp_aux C S (k ch) pState d okSoFar chals
      dsimp only [toProver, toPublic, jointRunAux, execProverEndpoint, execOracleEndpoint, Public.eval]
      change _ = _ at ih
      dsimp only [execProverEndpoint] at ih
      rw [← ih]
  | _, _, _, _, _, _, C, S, .proverUpdate step k, pState, d, okSoFar, chals =>
      epp_aux C S k (step pState d) d okSoFar chals
  | _, _, _, _, _, _, C, S, .verifierRun prog k, pState, d, okSoFar, chals => by
      have ih := epp_aux C S (k (prog.eval C S d).2.2) pState d
        (okSoFar && (prog.eval C S d).1.all VerifierCheck.holds) chals
      dsimp only [toProver, toPublic, jointRunAux, Public.eval]
      rw [← ih]
      simp only [List.all_append, Bool.and_assoc]

/-- **Unconditional Endpoint Projection Theorem (`epp_runEndpoints_eq_jointRun`).** -/
theorem epp_runEndpoints_eq_jointRun
    {m : Mode} {c : OracleScope} {R : Type} [DecidableEq R]
    {Out : OracleBundle} {P Q StmtOut : Type} {p : m.Tree}
    (C : CommRingModel R) (S : AlgebraicStreams R)
    (s : Choreo m c R Out P Q StmtOut p) (wit : P) (d : c.bundle.Data)
    (chals : ChallengeSupply m p) :
    runEndpoints C S (s.toProver C S wit d) s.toPublic d chals = s.jointRun C S wit d chals := by
  have h := epp_aux C S s wit d true chals
  unfold runEndpoints Public.verify jointRun
  dsimp only at h ⊢
  rw [Bool.true_and] at h
  exact h

@[expose] def emitPlainChecks {R P Q α : Type} {p : ProtocolSpec} :
    List VerifierCheck → PlainChoreo R P Q α p → PlainChoreo R P Q α p
  | [], k => k
  | chk :: cs, k => check chk.name chk.holds (emitPlainChecks cs k)

theorem eval_emitPlainChecks {R P Q α : Type} [DecidableEq R] {p : ProtocolSpec}
    (C : CommRingModel R) (S : AlgebraicStreams R)
    (cs : List VerifierCheck) (k : PlainChoreo R P Q α p) (tr : FullTranscript .plain p) :
    (emitPlainChecks cs k).eval C S () tr =
      let ev := k.eval C S () tr
      (cs ++ ev.1, ev.2) := by
  induction cs with
  | nil => rfl
  | cons chk rest ih =>
      dsimp only [emitPlainChecks, check, eval, VerifierComp.check, VerifierComp.eval]
      rw [ih]
      cases chk
      rfl

@[expose, reducible] def EraseAuxType (c : OracleScope) (R : Type) (Out : OracleBundle)
    (P Q StmtOut : Type) : (m : Mode) → m.Tree → Type 1
  | .plain, _ => PUnit.{2}
  | .oracle, p => c.bundle.Data → PlainChoreo R P Q (StmtOut × Out.Data) (toPlainSpec p)

@[expose] def eraseAux {R : Type} [DecidableEq R] {Out : OracleBundle} {P Q StmtOut : Type}
    (C : CommRingModel R) (S : AlgebraicStreams R) :
    {m : Mode} → {c : OracleScope} → {p : m.Tree} →
    Choreo m c R Out P Q StmtOut p → EraseAuxType c R Out P Q StmtOut m p
  | .plain, _, _, _ => PUnit.unit
  | .oracle, _, _, .finish out decision => fun d =>
      let ev := decision.eval C S d
      emitPlainChecks ev.1 (.finish (OracleMap.id .empty) (.pure (ev.2.2, out.f d)))
  | .oracle, _, _, .send X msg k => fun d =>
      .send X (fun pState _ => msg pState d) fun x => eraseAux C S (k x) d
  | .oracle, c, _, .sendOracle X I msg k => fun d =>
      .send X (fun pState _ => let (x, p') := msg pState d; ⟨x, p'⟩) fun x =>
        eraseAux C S (k (OracleMap.snd c.bundle (OracleBundle.of X I))) (d, x)
  | .oracle, _, _, .challenge Ch k => fun d =>
      .challenge Ch fun ch => eraseAux C S (k ch) d
  | .oracle, _, _, .proverUpdate step k => fun d =>
      .proverUpdate (fun pState _ => step pState d) (eraseAux C S k d)
  | .oracle, _, _, .verifierRun prog k => fun d =>
      let ev := prog.eval C S d
      emitPlainChecks ev.1 (eraseAux C S (k ev.2.2) d)

@[expose] def erase {In Out : OracleBundle} {R : Type} [DecidableEq R]
    {StmtIn P Q StmtOut : Type} {p : OracleProtocolSpec}
    (C : CommRingModel R) (S : AlgebraicStreams R)
    (s : StmtIn → Choreo .oracle (.base In) R Out P Q StmtOut p) :
    (StmtIn × In.Data) → PlainChoreo R P Q (StmtOut × Out.Data) (toPlainSpec p) :=
  fun (stmt, inData) => (s stmt).eraseAux C S inData

private def EvalEraseProp {R : Type} [DecidableEq R] (C : CommRingModel R)
    (S : AlgebraicStreams R) (Out : OracleBundle) (P Q StmtOut : Type) :
    {m : Mode} → {c : OracleScope} → {p : m.Tree} → Choreo m c R Out P Q StmtOut p → Prop
  | .plain, _, _, _ => True
  | .oracle, c, p, s =>
      ∀ (d : c.bundle.Data) (tr : FullTranscript .oracle p),
        (s.eraseAux C S d).eval C S () (toPlainTranscript p tr) =
          ((s.eval C S d tr).1, (s.eval C S d tr).2, ())

private theorem eval_eraseAux_prop {R : Type} [DecidableEq R] (C : CommRingModel R)
    (S : AlgebraicStreams R) {Out : OracleBundle} {P Q StmtOut : Type} :
    {m : Mode} → {c : OracleScope} → {p : m.Tree} →
    (s : Choreo m c R Out P Q StmtOut p) → EvalEraseProp C S Out P Q StmtOut s
  | .plain, _, _, _ => trivial
  | .oracle, _, _, .finish _ _ => fun d () => by
      dsimp only [eraseAux, toPlainSpec, toPlainTranscript]
      rw [eval_emitPlainChecks]
      dsimp only [eval, VerifierComp.eval, OracleMap.id]
      rw [List.append_nil]
  | .oracle, _, _, .send _ _ k => fun d ⟨x, tr⟩ => eval_eraseAux_prop C S (k x) d tr
  | .oracle, c, _, .sendOracle X I _ k => fun d ⟨x, tr⟩ =>
      eval_eraseAux_prop C S (k (OracleMap.snd c.bundle (OracleBundle.of X I))) (d, x) tr
  | .oracle, _, _, .challenge _ k => fun d ⟨ch, tr⟩ => eval_eraseAux_prop C S (k ch) d tr
  | .oracle, _, _, .proverUpdate _ k => fun d tr => eval_eraseAux_prop C S k d tr
  | .oracle, _, _, .verifierRun prog k => fun d tr => by
      have ih := eval_eraseAux_prop C S (k (prog.eval C S d).2.2) d tr
      dsimp only [eraseAux, EvalEraseProp] at ih ⊢
      rw [eval_emitPlainChecks, ih]
      rfl

theorem eval_erase_eq {In Out : OracleBundle} {R : Type} [DecidableEq R]
    {StmtIn P Q StmtOut : Type} {p : OracleProtocolSpec}
    (C : CommRingModel R) (S : AlgebraicStreams R)
    (s : StmtIn → Choreo .oracle (.base In) R Out P Q StmtOut p)
    (stmt : StmtIn) (inData : In.Data) (tr : FullTranscript .oracle p) :
    ((erase C S s (stmt, inData)).eval C S () (toPlainTranscript p tr)).1 =
      ((s stmt).eval C S inData tr).1 ∧
    ((erase C S s (stmt, inData)).eval C S () (toPlainTranscript p tr)).2.1 =
      ((s stmt).eval C S inData tr).2 := by
  have h := eval_eraseAux_prop C S (s stmt) inData tr
  unfold erase
  dsimp only
  rw [h]
  exact ⟨rfl, rfl⟩

end Choreo

/-! ## 7. Lexical Challenge Scoping Causality, Constructive `RBRSoundnessTree`, & `pullWit` -/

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
    (coins : List C) (hNd : ListNodup coins) (_hPos : 0 < coins.length)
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
    · rw [RatBound.mul_four_swap bad restErr.den coins.length restCard,
          Nat.mul_comm bad coins.length, Nat.mul_comm restErr.den restCard, Nat.mul_assoc]
    · rw [Nat.mul_comm restErr.num coins.length,
          RatBound.mul_four_swap coins.length restErr.num coins.length restCard, Nat.mul_assoc]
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
  | @plainChallenge _ _ _ _ _ coins hNd hPos bad ns hf _ _ cntOf restCard restErr hCardPos hCh ih =>
      unfold RatBound.le RatBound.add
      dsimp only
      exact challenge_pigeonhole_step hDoom coins hNd hPos bad ns hf cntOf restCard restErr hCardPos
        (fun ch hMem => gradedBound_cnt_le_card (hCh ch hMem)) ih
  | @oracleChallenge _ _ _ _ _ coins hNd hPos bad ns hf _ _ cntOf restCard restErr hCardPos hCh ih =>
      unfold RatBound.le RatBound.add
      dsimp only
      exact challenge_pigeonhole_step hDoom coins hNd hPos bad ns hf cntOf restCard restErr hCardPos
        (fun ch hMem => gradedBound_cnt_le_card (hCh ch hMem)) ih

end RBRSoundnessTree

/-- **Lexical Challenge Scoping Causality (`coin_order_causality`):**
A prover's first message in `send X msg (fun x => challenge C (k x))` cannot depend on the
subsequent challenge `c₁` vs `c₂`. -/
theorem coin_order_causality {c : OracleScope} {R : Type} [DecidableEq R]
    {Out : OracleBundle} {P Q StmtOut X C : Type} {P' : X → Type} {rest : X → ProtocolSpec}
    (ring : CommRingModel R) (S : AlgebraicStreams R)
    (msg : P → c.bundle.Data → (x : X) × P' x)
    (k : (x : X) → C → Choreo .plain c R Out (P' x) Q StmtOut (rest x))
    (wit : P) (d : c.bundle.Data)
    (c₁ c₂ : C) (tailChals : (x : X) → Choreo.ChallengeSupply .plain (rest x)) :
    let script : Choreo .plain c R Out P Q StmtOut
        (Mode.message .plain X fun x => Mode.challenge .plain C (rest x)) :=
      .send X msg fun x => .challenge C (k x)
    (script.jointRun ring S wit d (fun x => ⟨c₁, tailChals x⟩)).transcript.1 =
    (script.jointRun ring S wit d (fun x => ⟨c₂, tailChals x⟩)).transcript.1 :=
  rfl

structure ExtractedChoreo (m : Mode) (In Out : OracleBundle) (R : Type) [DecidableEq R]
    (ring : CommRingModel R) (S : AlgebraicStreams R)
    (PIn POut : PresObj) (PState QState : Type) (p : m.Tree) where
  script  : PIn.Stmt → Choreo m (.base In) R Out PState QState POut.Stmt p
  pullWit : ∀ (a : PIn.Stmt) (inD : In.Data) (tr : FullTranscript m p)
              (b : POut.Stmt) (outD : Out.Data),
              Choreo.verify ring S script a inD tr = some (b, outD) →
              POut.Wit b → PIn.Wit a

private theorem eval_mapBundle_choreo :
    {m : Mode} → {c c' : OracleScope} → {R : Type} → [DecidableEq R] →
    {Out : OracleBundle} → {P Q StmtOut : Type} → {p : m.Tree} →
    (C : CommRingModel R) → (S : AlgebraicStreams R) →
    (s : Choreo m c R Out P Q StmtOut p) → (om : OracleMap c'.bundle c.bundle) →
    (d' : c'.bundle.Data) → (tr : FullTranscript m p) →
    (s.mapBundle om).eval C S d' tr = s.eval C S (om.f d') tr
  | _, _, _, _, _, _, _, _, _, _, C, S, .finish _ _, om, d', () => by
      simp only [Choreo.mapBundle, Choreo.eval, VerifierComp.eval_mapBundle, OracleMap.comp]
  | .plain, _, _, _, _, _, _, _, _, _, C, S, .send _ _ k, om, d', ⟨x, tr⟩ =>
      eval_mapBundle_choreo C S (k x) om d' tr
  | .oracle, _, _, _, _, _, _, _, _, _, C, S, .send _ _ k, om, d', ⟨x, tr⟩ =>
      eval_mapBundle_choreo C S (k x) om d' tr
  | .oracle, c, c', _, _, _, _, _, _, _, C, S, .sendOracle X I _ k, om, d', ⟨x, tr⟩ =>
      eval_mapBundle_choreo C S (k (OracleMap.snd c.bundle (OracleBundle.of X I)))
        (c' := .extend c' (OracleBundle.of X I))
        (om.par (OracleMap.id (OracleBundle.of X I))) (d', x) tr
  | .plain, _, _, _, _, _, _, _, _, _, C, S, .challenge _ k, om, d', ⟨ch, tr⟩ =>
      eval_mapBundle_choreo C S (k ch) om d' tr
  | .oracle, _, _, _, _, _, _, _, _, _, C, S, .challenge _ k, om, d', ⟨ch, tr⟩ =>
      eval_mapBundle_choreo C S (k ch) om d' tr
  | _, _, _, _, _, _, _, _, _, _, C, S, .proverUpdate _ k, om, d', tr =>
      eval_mapBundle_choreo C S k om d' tr
  | _, _, _, _, _, _, _, _, _, _, C, S, .verifierRun prog k, om, d', tr => by
      simp only [Choreo.mapBundle, Choreo.eval, VerifierComp.eval_mapBundle]
      exact congrArg (fun res => ((prog.eval C S (om.f d')).1 ++ res.1, res.2))
        (eval_mapBundle_choreo C S (k (prog.eval C S (om.f d')).2.2) om d' tr)

theorem eval_bind_choreo :
    {m : Mode} → {c : OracleScope} → {R : Type} → [DecidableEq R] →
    {Mid Out : OracleBundle} → {P Q W StmtMid StmtOut : Type} → {p₁ p₂ : m.Tree} →
    (C : CommRingModel R) → (S : AlgebraicStreams R) →
    (s₁ : Choreo m c R Mid P Q StmtMid p₁) →
    (s₂ : StmtMid → Choreo m (.base Mid) R Out Q W StmtOut p₂) →
    (d : c.bundle.Data) → (tr₁ : FullTranscript m p₁) → (tr₂ : FullTranscript m p₂) →
    (s₁.bind s₂).eval C S d (FullTranscript.append p₁ p₂ tr₁ tr₂) =
      let (cs₁, midS, midD) := s₁.eval C S d tr₁
      let (cs₂, outS, outD) := (s₂ midS).eval C S midD tr₂
      (cs₁ ++ cs₂, outS, outD)
  | _, _, _, _, _, _, _, _, _, _, _, _, _, C, S, .finish out decision, s₂, d, (), tr₂ => by
      dsimp only [Choreo.bind, FreeTree.append, FullTranscript.append, FreeTranscript.append,
        Choreo.eval]
      rw [eval_mapBundle_choreo C S (s₂ (decision.eval C S d).2.2) out d tr₂]
  | .plain, _, _, _, _, _, _, _, _, _, _, _, _, C, S, .send _ _ k, s₂, d, ⟨x, tr₁⟩, tr₂ =>
      eval_bind_choreo C S (k x) s₂ d tr₁ tr₂
  | .oracle, _, _, _, _, _, _, _, _, _, _, _, _, C, S, .send _ _ k, s₂, d, ⟨x, tr₁⟩, tr₂ =>
      eval_bind_choreo C S (k x) s₂ d tr₁ tr₂
  | .oracle, c, _, _, _, _, _, _, _, _, _, _, _, C, S, .sendOracle X I _ k, s₂, d, ⟨x, tr₁⟩, tr₂ =>
      eval_bind_choreo C S (k (OracleMap.snd c.bundle (OracleBundle.of X I))) s₂ (d, x) tr₁ tr₂
  | .plain, _, _, _, _, _, _, _, _, _, _, _, _, C, S, .challenge _ k, s₂, d, ⟨ch, tr₁⟩, tr₂ =>
      eval_bind_choreo C S (k ch) s₂ d tr₁ tr₂
  | .oracle, _, _, _, _, _, _, _, _, _, _, _, _, C, S, .challenge _ k, s₂, d, ⟨ch, tr₁⟩, tr₂ =>
      eval_bind_choreo C S (k ch) s₂ d tr₁ tr₂
  | _, _, _, _, _, _, _, _, _, _, _, _, _, C, S, .proverUpdate _ k, s₂, d, tr₁, tr₂ =>
      eval_bind_choreo C S k s₂ d tr₁ tr₂
  | _, _, _, _, _, _, _, _, _, _, _, _, _, C, S, .verifierRun prog k, s₂, d, tr₁, tr₂ => by
      have ih := eval_bind_choreo C S (k (prog.eval C S d).2.2) s₂ d tr₁ tr₂
      simp only [Choreo.bind, Choreo.eval, ih, List.append_assoc]

@[expose] def pullWit_choreo_bind {m : Mode} {In Mid Out : OracleBundle} {R : Type} [DecidableEq R]
    {ring : CommRingModel R} {S : AlgebraicStreams R}
    {PIn PMid POut : PresObj} {P Q W : Type} {p₁ p₂ : m.Tree}
    (e₁ : ExtractedChoreo m In Mid R ring S PIn PMid P Q p₁)
    (e₂ : ExtractedChoreo m Mid Out R ring S PMid POut Q W p₂)
    (a : PIn.Stmt) (inD : In.Data) (tr₁ : FullTranscript m p₁) (tr₂ : FullTranscript m p₂)
    (cOut : POut.Stmt) (outD : Out.Data)
    (hAcc : Choreo.verify ring S (fun x => (e₁.script x).bind e₂.script) a inD
              (FullTranscript.append p₁ p₂ tr₁ tr₂) = some (cOut, outD))
    (wOut : POut.Wit cOut) : PIn.Wit a := by
  have h₁ := Choreo.eval_toPublic ring S ((e₁.script a).bind e₂.script) inD
    (FullTranscript.append p₁ p₂ tr₁ tr₂)
  have h₂ := eval_bind_choreo ring S (e₁.script a) e₂.script inD tr₁ tr₂
  cases hEv₁ : (e₁.script a).eval ring S inD tr₁ with
  | mk cs₁ midPair =>
    cases midPair with
    | mk midS midD =>
      cases hEv₂ : (e₂.script midS).eval ring S midD tr₂ with
      | mk cs₂ outPair =>
        cases outPair with
        | mk outS outDP =>
          rw [hEv₁] at h₂
          dsimp only at h₂
          rw [hEv₂] at h₂
          dsimp only at h₂
          have hPub₁ : (((e₁.script a).bind e₂.script).toPublic.eval ring S inD
              (FullTranscript.append p₁ p₂ tr₁ tr₂)).1 = cs₁ ++ cs₂ :=
            h₁.1.trans (congrArg Prod.fst h₂)
          have hPub₂ : (((e₁.script a).bind e₂.script).toPublic.eval ring S inD
              (FullTranscript.append p₁ p₂ tr₁ tr₂)).2.2 = (outS, outDP) :=
            h₁.2.trans (congrArg Prod.snd h₂)
          unfold Choreo.verify Public.verify at hAcc
          cases hPubFull : ((e₁.script a).bind e₂.script).toPublic.eval ring S inD
              (FullTranscript.append p₁ p₂ tr₁ tr₂) with
          | mk pCs pRest =>
            cases pRest with
            | mk pMetrics pOut =>
              cases pOut with
              | mk pOutS pOutD =>
                rw [hPubFull] at hPub₁ hPub₂ hAcc
                dsimp only at hPub₁ hPub₂ hAcc
                rw [hPub₁, hPub₂] at hAcc
                cases hAll : (cs₁ ++ cs₂).all VerifierCheck.holds with
                | false =>
                    rw [hAll] at hAcc
                    cases hAcc
                | true =>
                    rw [hAll] at hAcc
                    simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hAcc
                    rw [List.all_append, Bool.and_eq_true] at hAll
                    have hV₁ : Choreo.verify ring S e₁.script a inD tr₁ = some (midS, midD) := by
                      unfold Choreo.verify Public.verify
                      have he₁ := Choreo.eval_toPublic ring S (e₁.script a) inD tr₁
                      dsimp only
                      rw [he₁.1, he₁.2, hEv₁]
                      dsimp only
                      rw [hAll.1]
                      rfl
                    have hV₂ : Choreo.verify ring S e₂.script midS midD tr₂ = some (cOut, outD) := by
                      unfold Choreo.verify Public.verify
                      have he₂ := Choreo.eval_toPublic ring S (e₂.script midS) midD tr₂
                      dsimp only
                      rw [he₂.1, he₂.2, hEv₂]
                      dsimp only
                      rw [hAll.2, hAcc.1, hAcc.2]
                      rfl
                    exact e₁.pullWit a inD tr₁ midS midD hV₁
                      (e₂.pullWit midS midD tr₂ cOut outD hV₂ wOut)

/-! ## 8. Closed Non-Schematic Inhabitedness Witnesses (`aurora-lint` Gate 4) -/

@[expose] def emptyGf2Streams : AlgebraicStreams Bool where
  streamAt  := fun _ _ => false
  selectFn  := fun _ _ _ => false
  fitsWidth := fun _ _ => true

@[expose] def emptyGf2VeilTape : VeilTape Bool where
  maskedInput  := fun _ _ => HidVal.ofConst false
  maskedMul    := fun _ => HidVal.ofConst false
  maskedSelect := fun _ => HidVal.ofConst false
  wordCheck    := fun _ _ => true

@[expose] def trivialDoneRbrTree :
    RBRSoundnessTree .plain (.pure ()) False (fun _ => false) :=
  .done (fun _ => rfl)

/-- Closed inhabitedness witness for `RatBound.le`, `VeilConsistent`, and `RBRSoundnessTree.GradedBound`. -/
theorem choreo_predicates_witnessed :
    RatBound.le RatBound.zero RatBound.one ∧
    VeilConsistent gf2RingModel (fun _ => false) emptyGf2VeilTape emptyGf2Streams [] ∧
    RBRSoundnessTree.GradedBound trivialDoneRbrTree () 0 1 RatBound.zero := by
  refine ⟨Nat.zero_le 1, ?_, RBRSoundnessTree.GradedBound.done (fun _ => rfl)⟩
  exact
    { input_eq  := fun _ _ => rfl
      mul_eq    := fun pre _ _ _ _ hEq => by cases pre <;> cases hEq
      select_eq := fun pre _ _ _ _ _ hEq => by cases pre <;> cases hEq
      word_eq   := fun pre _ _ _ _ hEq => by cases pre <;> cases hEq }

end Aurora.Choreo

end
