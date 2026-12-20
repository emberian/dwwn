module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Meta.Traversal

/-!
# Inserting an unused linear slot

A substitution crossing a binder must shift the expression supplied at a
variable leaf. The new slot can be skipped exactly when its grade admits
weakening. Both premises of a split see a physically erased placeholder.
-/

public section
namespace Aurora.Meta.PolarizedMetatheory

open Aurora.Core Aurora.Core.Syntax
set_option backward.match.sparseCases false

variable {S : AlgSig} {Φ Ψ : List (Ty S × SecrecyLabel)}
  {D T L K : List (BindEntry S)} {a : Ty S} {s : SecrecyLabel} {p q : Nat}

/-- A single insertion beneath any number of binders. The identity case is
used in a loop step, where the accumulator is the only linear input. -/
inductive InsertFrame {S : AlgSig} : List (BindEntry S) → List (BindEntry S) → Type where
  | same {D : _} : InsertFrame D D
  | prepend {e : BindEntry S} {D : _} (h : FIPGrade.SubFIP .zero e.grade) : InsertFrame D (e :: D)
  | lift {e : BindEntry S} {D T : _} : InsertFrame D T → InsertFrame (e :: D) (e :: T)

namespace InsertFrame

@[expose] def unused {D T : List (BindEntry S)} : InsertFrame D T → UnusedCtx D → UnusedCtx T
  | .same, u => u
  | .prepend h, u => .cons h u
  | .lift i, .cons h u => .cons h (unused i u)
termination_by structural i _ => i

@[expose] def rename {D T : List (BindEntry S)} : InsertFrame D T → DeltaVar D a s → DeltaVar T a s
  | .same, v => v
  | .prepend h, v => .there h v
  | .lift i, .here h l u => .here h l (unused i u)
  | .lift i, .there h v => .there h (rename i v)
termination_by structural i _ => i

@[expose] def project {D T : List (BindEntry S)} : InsertFrame D T → DeltaEnv T → DeltaEnv D
  | .same, ε => ε
  | .prepend _, .cons _ ε => ε
  | .lift i, .cons x ε => .cons x (project i ε)
termination_by structural i _ => i

theorem lookup (i : InsertFrame D T) (ε : DeltaEnv T) (v : DeltaVar D a s) :
    lookupDelta ε (i.rename v) = lookupDelta (i.project ε) v := by
  induction i with
  | same => rfl
  | prepend => cases ε; rfl
  | lift i ih =>
    cases ε
    cases v with
    | here => rfl
    | there => exact ih _ _

/-- The persistent context stays fixed throughout the insertion. -/
inductive AtPhi {S : AlgSig} : List (Ty S × SecrecyLabel) → List (BindEntry S) →
    List (Ty S × SecrecyLabel) → List (BindEntry S) → Type where
  | mk {Φ : _} {D T : _} : InsertFrame D T → AtPhi Φ D Φ T

@[expose] def AtPhi.frame : AtPhi Φ D Ψ T → InsertFrame D T
  | .mk i => i

@[expose] def split (Φ : List (Ty S × SecrecyLabel)) {D T L K : List (BindEntry S)} :
    InsertFrame D T → SplitCtx L K D → ActionSplit AtPhi Φ L K Φ T
  | .same, sp => ⟨_, _, sp, .mk .same, .mk .same⟩
  | .prepend (e := e) h, sp =>
    ⟨⟨e.ty,.zero,e.sec⟩ :: L, ⟨e.ty,.zero,e.sec⟩ :: K,
      .cons (by decide) h sp, .mk (.prepend rfl), .mk (.prepend rfl)⟩
  | .lift i, .cons (g₁ := l) (g₂ := r) hn hs sp =>
    let z := split Φ i sp
    ⟨_, _, .cons (g₁ := l) (g₂ := r) hn hs z.outer,
      .mk (.lift z.fst.frame), .mk (.lift z.snd.frame)⟩
termination_by structural i _ => i

theorem project_split (Φ : List (Ty S × SecrecyLabel)) (i : InsertFrame D T)
    (sp : SplitCtx L K D) (ε : DeltaEnv T) :
    splitDeltaEnv sp (i.project ε) =
      ((split Φ i sp).fst.frame.project (splitDeltaEnv (split Φ i sp).outer ε).1,
       (split Φ i sp).snd.frame.project (splitDeltaEnv (split Φ i sp).outer ε).2) := by
  induction i generalizing L K with
  | same => rfl
  | prepend => cases ε; rfl
  | lift i ih =>
    cases sp
    cases ε
    simp only [project, splitDeltaEnv, ih]
    rfl

@[expose] def action : CtxAction (AtPhi (S := S)) where
  unused r := r.frame.unused
  phi r v u := match r with | .mk i => .phiVar v (i.unused u)
  delta r v := .deltaVar (r.frame.rename v)
  split r sp := match r with | .mk i => i.split _ sp
  bindPhi r := match r with | .mk i => .mk i
  bindDelta r := match r with | .mk i => .mk (.lift i)
  reset r := match r with | .mk _ => .mk .same

inductive Related {S : AlgSig} : ∀ {Φ D Ψ T}, AtPhi (S := S) Φ D Ψ T →
    PhiEnv Φ → DeltaEnv D → PhiEnv Ψ → DeltaEnv T → Prop where
  | mk {Φ : _} {D T : _} {i : InsertFrame D T} {φ : PhiEnv Φ} {ε : DeltaEnv T} :
    Related (.mk i) φ (i.project ε) φ ε

theorem related_project (r : AtPhi Φ D Φ T) (φ : PhiEnv Φ) (ε : DeltaEnv T) :
    Related r φ (r.frame.project ε) φ ε := by
  cases r
  exact .mk

theorem sound : ActionSound (action (S := S)) Related where
  phi h := by cases h; intros; rfl
  delta h := by cases h; intro _ _ v; exact lookup _ _ v
  split h := by
    cases h with
    | @mk _ i _ _ =>
      rename_i Φ _ _ _ ε
      intro L K sp
      rw [project_split Φ i sp ε]
      exact ⟨related_project _ _ _, related_project _ _ _⟩
  bindPhi h := by cases h; intros; exact .mk
  bindDelta h := by
    cases h with
    | @mk _ i _ _ =>
      rename_i ε
      intro e x
      exact Related.mk (i := .lift i) (ε := .cons x ε)
  reset h := by cases h; exact .mk

end InsertFrame

@[expose] def prependExpr {e : BindEntry S} (h : FIPGrade.SubFIP .zero e.grade)
    (x : Expr S Φ D a s) : Expr S Φ (e :: D) a s :=
  InsertFrame.action.expr (.mk (.prepend h)) x

theorem eval_prependExpr (φ : PhiEnv Φ) (δ : DeltaEnv D) {e : BindEntry S}
    (v : EntryDenote e) (h : FIPGrade.SubFIP .zero e.grade) (x : Expr S Φ D a s) :
    evalExpr φ (.cons v δ) (prependExpr h x) = evalExpr φ δ x :=
  InsertFrame.sound.evalExpr (InsertFrame.Related.mk (i := .prepend h)
    (φ := φ) (ε := .cons v δ)) x

@[expose] def prependTerm {e : BindEntry S} (h : FIPGrade.SubFIP .zero e.grade)
    (t : Term S Φ D p q a s) : Term S Φ (e :: D) p q a s :=
  InsertFrame.action.term (.mk (.prepend h)) t

theorem eval_prependTerm (φ : PhiEnv Φ) (δ : DeltaEnv D) (st : MachineState)
    {e : BindEntry S} (v : EntryDenote e) (h : FIPGrade.SubFIP .zero e.grade)
    (t : Term S Φ D p q a s) :
    evalSem φ (.cons v δ) st (prependTerm h t) = evalSem φ δ st t :=
  InsertFrame.sound.evalSem (InsertFrame.Related.mk (i := .prepend h)
    (φ := φ) (ε := .cons v δ)) st t

end Aurora.Meta.PolarizedMetatheory
end
