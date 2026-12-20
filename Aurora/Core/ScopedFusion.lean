module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Meta.ContextualFold
public import Aurora.Meta.FrameWeakening

/-!
# Scoped relational folds

The local laws are indexed by the *actual* children of each intrinsic constructor.
In particular an accumulator body has no ambient linear tail, and the next PC of
a parallel commit is an expression child even when the write batch is empty.
Carriers may be Kripke functions, so an induction hypothesis at a binder is
available at every fresh extension and each side of a split.
-/

public section
set_option backward.match.sparseCases false

namespace Aurora.Core.ScopedFoldEngine

open Aurora.Core.Syntax Aurora.Core.ABT Aurora.Meta.ContextualDeLaM
open Aurora.Meta.HigherOrderNbe

structure Transfer (A B : Type) where
  rel : A → B → Prop

@[expose] def Respects {A B C D : Type} (R : Transfer A B) (T : Transfer C D)
    (f : A → C) (g : B → D) : Prop :=
  ∀ a b, R.rel a b → T.rel (f a) (g b)

theorem PullAll {A B : Type} (R : Transfer A B) (P : A → Prop) (Q : B → Prop)
    (cover : ∀ a, ∃ b, R.rel a b)
    (back : ∀ a b, R.rel a b → Q b → P a)
    (proofB : ∀ b, Q b) : ∀ a, P a := by
  intro a
  obtain ⟨b,h⟩ := cover a
  exact back a b h (proofB b)

@[expose] def Paired {A B : Type} (R : Transfer A B) : List A → List B → Prop
  | [], [] => True
  | x :: xs, y :: ys => R.rel x y ∧ Paired R xs ys
  | _, _ => False

structure Fusion (A B : Type) (R : Transfer A B)
    (stepA : ArenaNode24 → List A → A)
    (stepB : ArenaNode24 → List B → B) : Prop where
  localLaw : ∀ op xs ys, Paired R xs ys → R.rel (stepA op xs) (stepB op ys)

/-- Each local square yields the function-space relation for the whole
vector of operands. This direction needs neither injectivity nor coverage. -/
theorem Fusion.respects {A B : Type} {R : Transfer A B}
    {f : ArenaNode24 → List A → A} {g : ArenaNode24 → List B → B}
    (h : Fusion A B R f g) (op : ArenaNode24) :
    Respects ⟨Paired R⟩ R (f op) (g op) := h.localLaw op

/-- Observing the same nonbinding operation at both ends is always admissible. -/
theorem diagonalFusion {A : Type} (step : ArenaNode24 → List A → A) :
    Fusion A A ⟨Eq⟩ step step := by
  constructor
  intro op xs ys h
  have e : xs = ys := by
    induction xs generalizing ys with
    | nil => cases ys with
      | nil => rfl
      | cons => exact False.elim h
    | cons x xs ih => cases ys with
      | nil => exact False.elim h
      | cons y ys => exact congr (congrArg List.cons (show x = y from h.1)) (ih ys h.2)
  exact congrArg (step op) e

theorem nodeFusion : Fusion ArenaNode24 ArenaNode24 ⟨Eq⟩
    (fun op xs => xs.headD op) (fun op xs => xs.headD op) := diagonalFusion _

variable {S : AlgSig} {Φ Ψ : IntCtx S} {Δ L R Γ : LinCtx S}
  {p q : Nat} {a b : Ty S} {s : SecrecyLabel}

/-- A typed reading, with distinct result families at each judgment. -/
structure ScopedInterp (S : AlgSig) where
  E : IntCtx S → LinCtx S → Ty S → SecrecyLabel → Type
  W : IntCtx S → LinCtx S → Type
  T : TermMotive S
  expr : ∀ {Φ Δ a s}, Expr S Φ Δ a s → E Φ Δ a s
  writes : ∀ {Φ Δ}, RegWriteBatch S Φ Δ → W Φ Δ
  term : ∀ {Φ Δ p q a s}, Term S Φ Δ p q a s → T Φ Δ p q a s

structure ScopedTransfer (I J : ScopedInterp S) where
  expr : ∀ Φ Δ a s, Transfer (I.E Φ Δ a s) (J.E Φ Δ a s)
  writes : ∀ Φ Δ, Transfer (I.W Φ Δ) (J.W Φ Δ)
  term : ∀ Φ Δ p q a s, Transfer (I.T Φ Δ p q a s) (J.T Φ Δ p q a s)

variable {I J : ScopedInterp S} (F : ScopedTransfer I J)

namespace ScopedTransfer

abbrev E (x : Expr S Φ Δ a s) := (F.expr Φ Δ a s).rel (I.expr x) (J.expr x)
abbrev W (w : RegWriteBatch S Φ Δ) := (F.writes Φ Δ).rel (I.writes w) (J.writes w)
abbrev T (t : Term S Φ Δ p q a s) := (F.term Φ Δ p q a s).rel (I.term t) (J.term t)

@[expose] def exprKids : Expr S Φ Δ a s → Prop
  | .litUnit .. | .litBool .. | .litWord .. | .litAddr .. | .litCap ..
  | .litAlg .. | .phiVar .. | .deltaVar .. => True
  | .weakenSec _ x | .wordToAddr x | .addrOffset _ x | .algNeg x
  | .algScale _ x | .inl x | .inr x | .readCommitted x | .virtLift _ x
  | .virtPullbackLin _ x | .forceVirt x => F.E x
  | .bvBin _ _ x y | .bvUlt _ x y | .algBin _ _ x y | .pair _ x y
  | .virtAdd _ x y | .virtMul _ x y => F.E x ∧ F.E y

@[expose] def writeKids : RegWriteBatch S Φ Δ → Prop
  | .nil _ => True
  | .cons _ _ e ws => F.E e ∧ F.W ws

@[expose] def termKids : Term S Φ Δ p q a s → Prop
  | .ret _ e | .parkCut _ _ _ _ _ _ _ e => F.E e
  | .letNeed _ _ _ x k | .letPair _ _ _ _ _ x k | .shiftCommit _ _ _ _ _ x k
  | .memLoad _ _ _ _ _ x k | .specCapCheck _ _ _ x k | .bridgeCut _ _ _ _ _ _ _ x k =>
      F.E x ∧ F.T k
  | .letPhi _ x k => F.T x ∧ F.T k
  | .squeezeChallenge _ _ _ k | .readReg _ _ _ k | .readPc _ _ k => F.T k
  | .memStore _ _ _ _ x y k | .fillCut _ _ _ _ _ _ x y k => F.E x ∧ F.E y ∧ F.T k
  | .parCommit _ _ w pc _ k => F.W w ∧ (∀ e ∈ pc, F.E e) ∧ F.T k
  | .gammaMux _ c l r | .caseSum _ _ _ _ _ c l r => F.E c ∧ F.T l ∧ F.T r
  | .thetaLoop _ _ x step k => F.E x ∧ F.T step ∧ F.T k

end ScopedTransfer

structure ScopedFusion : Prop where
  exprLaw : ∀ {Φ Δ a s} (e : Expr S Φ Δ a s), F.exprKids e → F.E e
  writeLaw : ∀ {Φ Δ} (w : RegWriteBatch S Φ Δ), F.writeKids w → F.W w
  termLaw : ∀ {Φ Δ p q a s} (t : Term S Φ Δ p q a s), F.termKids t → F.T t

namespace ScopedFusion
variable {F} (h : ScopedFusion F)
include h

theorem expression (e : Expr S Φ Δ a s) : F.E e := by
  induction e <;> apply h.exprLaw <;> simp only [ScopedTransfer.exprKids, *, and_self]

theorem batch (w : RegWriteBatch S Φ Δ) : F.W w := by
  induction w with
  | nil => exact h.writeLaw _ trivial
  | cons _ _ x _ ih => exact h.writeLaw _ ⟨h.expression x, ih⟩

/-- The only induction on the language of commands. -/
theorem fundamental (t : Term S Φ Δ p q a s) : F.T t := by
  induction t <;> apply h.termLaw <;>
    simp only [ScopedTransfer.termKids, h.expression, h.batch, *, and_self,
      implies_true]

end ScopedFusion

/-- Read the source unchanged. Each target reading returns a function
over admissible future contexts. -/
@[expose] def source (S : AlgSig) : ScopedInterp S where
  E := Expr S
  W := RegWriteBatch S
  T := Term S
  expr := id
  writes := id
  term := id

@[expose] def renamed (S : AlgSig) : ScopedInterp S where
  E := fun Φ Δ a s => ∀ {Ψ}, PhiRen Φ Ψ → Expr S Ψ Δ a s
  W := fun Φ Δ => ∀ {Ψ}, PhiRen Φ Ψ → RegWriteBatch S Ψ Δ
  T := fun Φ Δ p q a s => ∀ {Ψ}, PhiRen Φ Ψ → Term S Ψ Δ p q a s
  expr := fun {_ _ _ _} e {_} ρ => elimBoxExpr copy ρ e
  writes := fun {_ _} w {_} ρ => mapWrites copy ρ w
  term := fun {_ _ _ _ _ _} t {_} ρ => walk copy ρ t

@[expose] def renameTransfer (S : AlgSig) : ScopedTransfer (source S) (renamed S) where
  expr := fun _ _ _ _ => ⟨fun x y => ∀ {Ψ} (ρ : PhiRen _ Ψ) φ δ,
    evalExpr φ δ (y ρ) = evalExpr (ρ.pull φ) δ x⟩
  writes := fun _ _ => ⟨fun x y => ∀ {Ψ} (ρ : PhiRen _ Ψ),
    regWriteIds (y ρ) = regWriteIds x ∧ ∀ φ δ,
      evalRegWriteBatch φ δ (y ρ) = evalRegWriteBatch (ρ.pull φ) δ x⟩
  term := fun _ _ _ _ _ _ => ⟨fun x y => ∀ {Ψ} (ρ : PhiRen _ Ψ) φ δ st,
    evalSem φ δ st (y ρ) = evalSem (ρ.pull φ) δ st x⟩

open ScopedTransfer

set_option maxHeartbeats 1600000 in
theorem renamingFusion (S : AlgSig) : ScopedFusion (renameTransfer S) where
  exprLaw := by
    intro Φ Δ a s e
    cases e <;> simp only [exprKids, E, renameTransfer, source, renamed, id] <;>
      intro h Ψ ρ φ δ <;>
      (repeat' obtain ⟨hx, h⟩ := h) <;> simp only [elimBoxExpr, copy_expr, evalExpr, PhiRen.lookup, *] <;> rfl
  writeLaw := by
    intro Φ Δ w
    cases w with
    | nil => exact fun _ {_} _ => ⟨rfl, fun _ _ => rfl⟩
    | cons i sp e w =>
      simp only [writeKids, W, E, renameTransfer, source, renamed, id]
      rintro ⟨he, hw⟩ Ψ ρ
      simp only [mapWrites, regWriteIds, evalRegWriteBatch, (hw ρ).1, (hw ρ).2, he, and_self,
        implies_true]
  termLaw := by
    intro Φ Δ p q a s t
    cases t <;> simp only [termKids, E, W, T, renameTransfer, source, renamed, id] <;>
      intro h Ψ ρ φ δ st
    case parCommit _ _ pc _ _ _ =>
      obtain ⟨hw, he, hk⟩ := h
      cases pc with
      | none => simp only [walk, copy_term, evalSem, (hw ρ).1, (hw ρ).2, hk, Option.map]
      | some e =>
        have hx := he e rfl ρ
        simp only [walk, copy_term, evalSem, (hw ρ).1, (hw ρ).2, hx, hk, Option.map]
    case caseSum =>
      simp only [walk, copy_term, evalSem]
      rw [h.1 ρ φ _]
      split <;> simp only [h.2.1, h.2.2]
    case gammaMux c sp _ _ =>
      simp only [walk, copy_term, evalSem, h.2.1, h.2.2]
      rw [h.1 ρ φ (splitDeltaEnv sp δ).1]
    all_goals
      repeat' obtain ⟨hx, h⟩ := h
      simp only [walk, copy_term, evalSem, PhiRen.pull_lift, *] <;> rfl

theorem PhiRenamingSim (ρ : PhiRen Φ Ψ) (φ : PhiEnv Ψ) (δ : DeltaEnv Δ)
    (st : MachineState) (t : Term S Φ Δ p q a s) :
    evalSem φ δ st (walk copy ρ t) = evalSem (ρ.pull φ) δ st t :=
  (renamingFusion S).fundamental t ρ φ δ st

@[expose] def framed (S : AlgSig) : ScopedInterp S where
  E := fun Φ Δ a s => ∀ Γ, Expr S Φ (Δ ++ zeroizeCtx Γ) a s
  W := fun Φ Δ => ∀ Γ, RegWriteBatch S Φ (Δ ++ zeroizeCtx Γ)
  T := fun Φ Δ p q a s => ∀ Γ, Term S Φ (Δ ++ zeroizeCtx Γ) p q a s
  expr := fun e Γ => frameExpr Γ e
  writes := fun w Γ => frameWrites Γ w
  term := fun t Γ => frameTerm Γ t

@[expose] def frameTransfer (S : AlgSig) : ScopedTransfer (source S) (framed S) where
  expr := fun _ _ _ _ => ⟨fun x y => ∀ Γ φ δ,
    evalExpr φ δ (y Γ) = evalExpr φ (frameEnv Γ δ) x⟩
  writes := fun _ _ => ⟨fun x y => ∀ Γ, regWriteIds (y Γ) = regWriteIds x ∧ ∀ φ δ,
    evalRegWriteBatch φ δ (y Γ) = evalRegWriteBatch φ (frameEnv Γ δ) x⟩
  term := fun _ _ _ _ _ _ => ⟨fun x y => ∀ Γ φ δ st,
    evalSem φ δ st (y Γ) = evalSem φ (frameEnv Γ δ) st x⟩

set_option maxHeartbeats 1600000 in
theorem frameFusion (S : AlgSig) : ScopedFusion (frameTransfer S) where
  exprLaw := by
    intro Φ Δ a s e
    cases e <;> simp only [exprKids, E, frameTransfer, source, framed, id] <;>
      intro h Γ φ δ <;> (repeat' obtain ⟨hx, h⟩ := h) <;>
      simp only [frameExpr, evalExpr, lookup_frameVar, frameEnv_left, frameEnv_right, *] <;> rfl
  writeLaw := by
    intro Φ Δ w
    cases w with
    | nil => exact fun _ _ => ⟨rfl, fun _ _ => rfl⟩
    | cons i sp e w =>
      simp only [writeKids, W, E, frameTransfer, source, framed, id]
      rintro ⟨he, hw⟩ Γ
      simp only [frameWrites, regWriteIds, evalRegWriteBatch, (hw Γ).1, (hw Γ).2, he,
        frameEnv_left, frameEnv_right, and_self, implies_true]
  termLaw := by
    intro Φ Δ p q a s t
    cases t <;> simp only [termKids, E, W, T, frameTransfer, source, framed, id] <;>
      intro h Γ φ δ st
    case parCommit _ _ pc _ _ _ =>
      obtain ⟨hw, he, hk⟩ := h
      cases pc with
      | none => simp only [frameTerm, evalSem, (hw Γ).1, (hw Γ).2, hk,
          frameEnv_left, frameEnv_right, Option.map]
      | some e =>
        have hx := he e rfl
        simp only [frameTerm, evalSem, (hw Γ).1, (hw Γ).2, hx, hk,
          frameEnv_left, frameEnv_right, Option.map]
    case caseSum =>
      simp only [frameTerm, evalSem]
      rw [h.1 Γ φ _, frameEnv_left]
      split <;> simp only [h.2.1, h.2.2, frameEnv_cons, frameEnv_right]
    case gammaMux c sp _ _ =>
      simp only [frameTerm, evalSem, h.2.1, h.2.2]
      rw [h.1 Γ φ (splitDeltaEnv (frameSplit Γ sp) δ).1, frameEnv_left, frameEnv_right]
    all_goals
      repeat' obtain ⟨hx, h⟩ := h
      simp only [frameTerm, evalSem, frameEnv_cons, frameEnv_cons₂,
        frameEnv_left, frameEnv_right, *] <;> rfl

theorem ZeroFrameWeakeningSim (Γ : LinCtx S) (φ : PhiEnv Φ)
    (δ : DeltaEnv (Δ ++ zeroizeCtx Γ)) (st : MachineState) (t : Term S Φ Δ p q a s) :
    evalSem φ δ st (frameTerm Γ t) = evalSem φ (frameEnv Γ δ) st t :=
  (frameFusion S).fundamental t Γ φ δ st

/-- Framing and contextual transport compose on open programs at every machine state. -/
theorem frameRenameSim (Γ : LinCtx S) (ρ : PhiRen Φ Ψ) (φ : PhiEnv Ψ)
    (δ : DeltaEnv (Δ ++ zeroizeCtx Γ)) (st : MachineState) (t : Term S Φ Δ p q a s) :
    evalSem φ δ st (frameTerm Γ (walk copy ρ t)) =
      evalSem (ρ.pull φ) (frameEnv Γ δ) st t :=
  (ZeroFrameWeakeningSim _ _ _ _ _).trans (PhiRenamingSim _ _ _ _ _)

end Aurora.Core.ScopedFoldEngine
