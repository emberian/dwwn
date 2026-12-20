module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Meta.ContextualFold
public import Aurora.Meta.HubContext
public import Aurora.Meta.FullTermSize
public import Aurora.Core.ScalarWidth

/-!
# Typed polynomial generation with answer-polymorphic let insertion

A form reifies directly to an expression under any number of later commits.
Its persistent atoms are typed variables in a heterogeneous world. Its hub
atoms are de Bruijn levels in the homogeneous list of committed wires. Both
sorts are total, even if the surrounding world also contains capabilities,
words, and values of other regimes and labels.

The continuation of a generator (Kovács §3.2) only receives the *result*
form. A commit runs its producer once, then passes a fresh level to the
body. Applying a meta-function to that level cannot rerun the producer.
-/

public section
set_option backward.match.sparseCases false

namespace Aurora.Meta.HigherOrderNbe
open Aurora.Core Aurora.Core.Syntax Aurora.Meta.ContextualDeLaM

variable {Sig : AlgSig} {Φ Ψ : IntCtx Sig} {k l : Nat} {r : Sig.Regime}
  {s : SecrecyLabel} {t a b : Ty Sig}

/-- Turn a level into an intrinsic variable. There is no out-of-scope case. -/
@[expose] def hubVar (r : Sig.Regime) (s : SecrecyLabel) :
    (k i : Nat) → i < k → DeltaVar (mkCellDeltaCtxSec Sig r s k) (.downPos (.alg r)) s
  | 0, _, h => False.elim (Nat.not_lt_zero _ h)
  | k+1, i, _ =>
    if h : i < k then .there rfl (hubVar r s k i h)
    else .here rfl (SecrecyLabel.le_refl s) (omegaUnusedCtxSec Sig r s k)

/-- A virtual value and its algebraic degree. Extension is by weakening
the level bound. No adjacent slot can change the sort of a captured atom. -/
structure PolyForm {Sig : AlgSig} (Φ : IntCtx Sig) (k : Nat) (r : Sig.Regime)
    (s : SecrecyLabel) (t : Ty Sig) where
  degree : Nat
  expr : ∀ {j}, k ≤ j → Expr Sig Φ (mkCellDeltaCtxSec Sig r s j) t s

namespace PolyForm

@[expose] def wk (h : k ≤ l) (q : PolyForm Φ k r s t) : PolyForm Φ l r s t :=
  ⟨q.degree, fun {_} h' => q.expr (Nat.le_trans h h')⟩

@[expose] def input (v : PhiVar Φ (.alg r) s) : PolyForm Φ k r s (.alg r) :=
  ⟨1, fun {j} _ => .phiVar v (omegaUnusedCtxSec Sig r s j)⟩

@[expose] def const (x : Sig.Carrier r) : PolyForm Φ k r s (.alg r) :=
  ⟨0, fun {j} _ => .litAlg r x (omegaUnusedCtxSec Sig r s j)⟩

@[expose] def hub (i : Fin k) : PolyForm Φ k r s (.alg r) :=
  ⟨1, fun {j} h => .readCommitted (.deltaVar (hubVar r s j i.val (Nat.lt_of_lt_of_le i.isLt h)))⟩

@[expose] def pair (x : PolyForm Φ k r s a) (y : PolyForm Φ k r s b) :
    PolyForm Φ k r s (.prod a b) :=
  ⟨Nat.max x.degree y.degree, fun {j} h => .pair (omegaSplitCtxSec Sig r s j) (x.expr h) (y.expr h)⟩

@[expose] def neg (x : PolyForm Φ k r s (.alg r)) : PolyForm Φ k r s (.alg r) :=
  ⟨x.degree, fun {_} h => .algNeg (x.expr h)⟩

@[expose] def scale (c : Sig.Carrier r) (x : PolyForm Φ k r s (.alg r)) : PolyForm Φ k r s (.alg r) :=
  ⟨x.degree, fun {_} h => .algScale c (x.expr h)⟩

@[expose] def bin (op : AlgBinOp) (x y : PolyForm Φ k r s (.alg r)) :
    PolyForm Φ k r s (.alg r) :=
  ⟨match op with
   | .add | .sub => Nat.max x.degree y.degree
   | .mul => x.degree + y.degree,
   fun {j} h => .algBin op (omegaSplitCtxSec Sig r s j) (x.expr h) (y.expr h)⟩

@[expose] def commit (p : Nat) (holder : CommitHolder) (tag : UInt64)
    (q : PolyForm Φ k r s (.alg r))
    (body : Term Sig Φ (mkCellDeltaCtxSec Sig r s (k+1)) p p t s) :
    Term Sig Φ (mkCellDeltaCtxSec Sig r s k) p p t s :=
  .shiftCommit holder tag .omega ⟨by decide, by decide⟩ (omegaSplitCtxSec Sig r s k)
    (q.expr (Nat.le_refl k)) body

end PolyForm

/-- A pure, persistent affine form. Each stored atom is typed at its use
label and regime. Equal slot indices are merged before another iteration
of a meta-level fold can use the form. -/
structure TypedAffine {Sig : AlgSig} (Φ : IntCtx Sig) (r : Sig.Regime) (s : SecrecyLabel) where
  c : Sig.Carrier r
  terms : List (PhiVar Φ (.alg r) s × Sig.Carrier r)

namespace TypedAffine
open Aurora.Meta.TowerCollapse

abbrev Terms {Sig : AlgSig} (Φ : IntCtx Sig) (r : Sig.Regime) (s : SecrecyLabel) :=
  List (PhiVar Φ (.alg r) s × Sig.Carrier r)

@[expose] def atom (v : PhiVar Φ (.alg r) s) : TypedAffine Φ r s :=
  ⟨(Sig.ring r).zero, [(v, (Sig.ring r).one)]⟩

@[expose] def rename (ρ : PhiRen Φ Ψ) (q : TypedAffine Φ r s) : TypedAffine Ψ r s :=
  ⟨q.c, q.terms.map fun (v, a) => (ρ.var v, a)⟩

@[expose] def insert (v : PhiVar Φ (.alg r) s) (c : Sig.Carrier r) :
    Terms Φ r s → Terms Φ r s
  | [] => [(v, c)]
  | (w,d) :: xs =>
    if phiVarNodes v = phiVarNodes w then (w, (Sig.ring r).add c d) :: xs
    else (w,d) :: insert v c xs

@[expose] def merge : Terms Φ r s → Terms Φ r s → Terms Φ r s
  | [], ys => ys
  | (v,c) :: xs, ys => insert v c (merge xs ys)

@[expose] def add (x y : TypedAffine Φ r s) : TypedAffine Φ r s :=
  ⟨(Sig.ring r).add x.c y.c, merge x.terms y.terms⟩

@[expose] def scale (c : Sig.Carrier r) (q : TypedAffine Φ r s) : TypedAffine Φ r s :=
  ⟨(Sig.ring r).mul c q.c, q.terms.map fun (v,a) => (v,(Sig.ring r).mul c a)⟩

@[expose] def neg (q : TypedAffine Φ r s) : TypedAffine Φ r s :=
  q.scale ((Sig.ring r).neg (Sig.ring r).one)

@[expose] def termsExpr (n : Nat) (c : Sig.Carrier r) :
    Terms Φ r s → Expr Sig Φ (mkCellDeltaCtxSec Sig r s n) (.alg r) s
  | [] => .litAlg r c (omegaUnusedCtxSec Sig r s n)
  | (v,d) :: xs => .algBin .add (omegaSplitCtxSec Sig r s n)
      (.algScale d (.phiVar v (omegaUnusedCtxSec Sig r s n))) (termsExpr n c xs)

@[expose] def form (q : TypedAffine Φ r s) : PolyForm Φ k r s (.alg r) :=
  ⟨if q.terms.isEmpty then 0 else 1, fun {j} _ => termsExpr j q.c q.terms⟩

end TypedAffine

/-- The pure alternative is data. An effectful continuation never carries
a reusable affine representation, so merging cannot suppress commits. -/
inductive PolyRoute {Sig : AlgSig} (Φ : IntCtx Sig) (k : Nat) (r : Sig.Regime)
    (s : SecrecyLabel) : Ty Sig → Type where
  | input (v : PhiVar Φ (.alg r) s) : PolyRoute Φ k r s (.alg r)
  | affine (q : TypedAffine Φ r s) : PolyRoute Φ k r s (.alg r)
  | emit {t : Ty Sig} (run : ∀ {u}, (p : Nat) → CommitHolder →
      (∀ {j}, k ≤ j → PolyForm Φ j r s t → Term Sig Φ (mkCellDeltaCtxSec Sig r s j) p p u s) →
      Term Sig Φ (mkCellDeltaCtxSec Sig r s k) p p u s) : PolyRoute Φ k r s t

@[expose] def PolyRoute.view : PolyRoute Φ k r s (.alg r) → Option (TypedAffine Φ r s)
  | .input v => some (.atom v)
  | .affine q => some q
  | .emit _ => none

@[expose] def PolyRoute.run {t u : Ty Sig} (route : PolyRoute Φ k r s t) (p : Nat)
    (holder : CommitHolder)
    (f : ∀ {j}, k ≤ j → PolyForm Φ j r s t → Term Sig Φ (mkCellDeltaCtxSec Sig r s j) p p u s) :
    Term Sig Φ (mkCellDeltaCtxSec Sig r s k) p p u s :=
  match route with
  | .input v => f (Nat.le_refl k) (.input v)
  | .affine q => f (Nat.le_refl k) q.form
  | .emit g => g p holder f

/-- Kripke CPS over fresh object variables and fresh committed levels. -/
structure PolyGen {Sig : AlgSig} (Φ : IntCtx Sig) (k : Nat) (r : Sig.Regime)
    (s : SecrecyLabel) (t : Ty Sig) where
  route : ∀ {Ψ l}, PhiRen Φ Ψ → k ≤ l → PolyRoute Ψ l r s t

namespace PolyGen

@[expose] def run (g : PolyGen Φ k r s t) {Ψ l u} (ρ : PhiRen Φ Ψ)
    (h : k ≤ l) (p : Nat) (holder : CommitHolder)
    (f : ∀ {j}, l ≤ j → PolyForm Ψ j r s t → Term Sig Ψ (mkCellDeltaCtxSec Sig r s j) p p u s) :
    Term Sig Ψ (mkCellDeltaCtxSec Sig r s l) p p u s :=
  (g.route ρ h).run p holder f

@[expose] def wk (ρ : PhiRen Φ Ψ) (h : k ≤ l) (g : PolyGen Φ k r s t) : PolyGen Ψ l r s t :=
  ⟨fun {_ _} σ h' => g.route (σ.comp ρ) (Nat.le_trans h h')⟩

@[expose] def input (v : PhiVar Φ (.alg r) s) : PolyGen Φ k r s (.alg r) :=
  ⟨fun {_ _} ρ _ => .input (ρ.var v)⟩

@[expose] def affine (q : TypedAffine Φ r s) : PolyGen Φ k r s (.alg r) :=
  ⟨fun {_ _} ρ _ => .affine (q.rename ρ)⟩

@[expose] def const (x : Sig.Carrier r) : PolyGen Φ k r s (.alg r) :=
  affine ⟨x, []⟩

@[expose] def view (g : PolyGen Φ k r s (.alg r)) : Option (TypedAffine Φ r s) :=
  (g.route (.refl Φ) (Nat.le_refl k)).view

@[expose] def hub (i : Fin k) : PolyGen Φ k r s (.alg r) :=
  ⟨fun {_ l} _ h => .emit fun {_} _ _ f => f (Nat.le_refl l) (.hub ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩)⟩

@[expose] def negCps (x : PolyGen Φ k r s (.alg r)) : PolyGen Φ k r s (.alg r) :=
  ⟨fun {_ _} ρ h => .emit fun {_} p holder f => x.run ρ h p holder fun h' q => f h' q.neg⟩

@[expose] def neg (x : PolyGen Φ k r s (.alg r)) : PolyGen Φ k r s (.alg r) :=
  match x.view with
  | some q => affine (q.neg)
  | none => negCps x

@[expose] def scaleCps (c : Sig.Carrier r) (x : PolyGen Φ k r s (.alg r)) : PolyGen Φ k r s (.alg r) :=
  ⟨fun {_ _} ρ h => .emit fun {_} p holder f => x.run ρ h p holder fun h' q => f h' (q.scale c)⟩

@[expose] def scale (c : Sig.Carrier r) (x : PolyGen Φ k r s (.alg r)) : PolyGen Φ k r s (.alg r) :=
  match x.view with
  | some q => affine (q.scale c)
  | none => scaleCps c x

/-- Composition orders both computations, extending the left value over
any commits that the right operand emitted. -/
@[expose] def zipWith (op : ∀ {Ψ j}, PolyForm Ψ j r s a → PolyForm Ψ j r s b → PolyForm Ψ j r s t)
    (x : PolyGen Φ k r s a) (y : PolyGen Φ k r s b) : PolyGen Φ k r s t :=
  ⟨fun {_ _} ρ h => .emit fun {_} p holder f =>
    x.run ρ h p holder fun h₁ q =>
    y.run ρ (Nat.le_trans h h₁) p holder fun h₂ q' =>
    f (Nat.le_trans h₁ h₂) (op (q.wk h₂) q')⟩

@[expose] def pair (x : PolyGen Φ k r s a) (y : PolyGen Φ k r s b) :
    PolyGen Φ k r s (.prod a b) :=
  zipWith PolyForm.pair x y

/-- Spills are needed only for nonlinear factors of a product. -/
@[expose] def prepare (op : AlgBinOp) (tag : UInt64) (g : PolyGen Φ k r s (.alg r)) :
    PolyGen Φ k r s (.alg r) :=
  ⟨fun {_ _} ρ h => .emit fun {_} p holder f =>
    g.run ρ h p holder fun {j} h' q =>
    if op == .mul && decide (1 < q.degree) then
      q.commit p holder tag (f (Nat.le.step h') (.hub ⟨j, Nat.lt_succ_self j⟩))
    else f h' q⟩

@[expose] def binCps (op : AlgBinOp) (tl tr : UInt64) (x y : PolyGen Φ k r s (.alg r)) :
    PolyGen Φ k r s (.alg r) :=
  zipWith (PolyForm.bin op) (prepare op tl x) (prepare op tr y)

@[expose] def bin (op : AlgBinOp) (tl tr : UInt64) (x y : PolyGen Φ k r s (.alg r)) :
    PolyGen Φ k r s (.alg r) :=
  match op, x.view, y.view with
  | .add, some a, some b => affine (a.add b)
  | .sub, some a, some b => affine (a.add b.neg)
  | .mul, some ⟨c, []⟩, _ => scale c y
  | .mul, _, some ⟨c, []⟩ => scale c x
  | _, _, _ => binCps op tl tr x y

@[expose] def letHub (tag : UInt64) (x : PolyGen Φ k r s (.alg r))
    (body : ∀ {Ψ l}, PhiRen Φ Ψ → k ≤ l → Fin l → PolyGen Ψ l r s t) : PolyGen Φ k r s t :=
  ⟨fun {Ψ _} ρ h => .emit fun {_} p holder f =>
    x.run ρ h p holder fun {j} h' q =>
      q.commit p holder tag <|
        (body ρ (Nat.le.step (Nat.le_trans h h')) ⟨j, Nat.lt_succ_self j⟩).run
          (.refl Ψ) (Nat.le_refl _) p holder fun h'' z => f (Nat.le_trans (Nat.le.step h') h'') z⟩

@[expose] def stage (p : Nat) (holder : CommitHolder) (g : PolyGen Φ 0 r s t) :
    Term Sig Φ [] p p t s :=
  g.run (.refl Φ) (Nat.le_refl 0) p holder fun {_} _ q => .ret (Nat.le_refl p) (q.expr (Nat.le_refl _))

end PolyGen

/-- Semantic de Bruijn levels. Only the prefix of length k is in scope. -/
abbrev HubWorld (Sig : AlgSig) := ∀ r : Sig.Regime, Nat → Sig.Carrier r

@[expose] def HubExt (k : Nat) (W V : HubWorld Sig) : Prop := ∀ r i, i < k → V r i = W r i

theorem HubExt.refl (k : Nat) (W : HubWorld Sig) : HubExt k W W := fun _ _ _ => rfl

theorem HubExt.trans {W V U : HubWorld Sig} (h : k ≤ l) (h₁ : HubExt k W V) (h₂ : HubExt l V U) :
    HubExt k W U := fun r i hi => (h₂ r i (Nat.lt_of_lt_of_le hi h)).trans (h₁ r i hi)

theorem hubExt_witness :
    let W : HubWorld stdAlgSig := fun r _ => (stdAlgSig.ring r).one
    HubExt 1 W W :=
  .refl _ _

end Aurora.Meta.HigherOrderNbe
