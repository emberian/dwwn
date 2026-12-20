module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Meta.HeadSubst
public import Aurora.Meta.InsertFrame
public import Aurora.Meta.PhiSubst

/-!
# Graded substitution under linear and persistent binders
-/

public section
namespace Aurora.Meta.PolarizedMetatheory
open Aurora.Core Aurora.Core.Syntax
set_option backward.match.sparseCases false

/-- The demand an arbitrary body may put on a binding. A unique supply
can be dropped, used directly, or split into shared borrows. At expression
leaves the more precise occurrence-based operation is still available. -/
@[expose] def binderDemand : FIPGrade → UsageGrade
  | .zero => .zero
  | .lin | .linExact => .one
  | .uniq | .omega => .omega
  | .bot => .bot

theorem binderDemand_live (g : FIPGrade) :
    (binderDemand g = .one ↔ g = .lin ∨ g = .linExact) ∧
    (binderDemand g = .omega ↔ g = .uniq ∨ g = .omega) := by
  cases g <;> decide

namespace DeltaRoute

variable {S : AlgSig} {Φ Ψ : List (Ty S × SecrecyLabel)}
  {A D T L K : List (BindEntry S)} {a b : Ty S} {s t : SecrecyLabel}
  {g l r : FIPGrade}

theorem demand_split (hn : l.add r ≠ .bot) (hs : FIPGrade.SubFIP (l.add r) g) :
    UsageGrade.UsageLe (binderDemand g) ((binderDemand l).add (binderDemand r)) := by
  revert hn hs
  cases g <;> cases l <;> cases r <;> decide

theorem demand_unused (h : FIPGrade.SubFIP .zero g) :
    UsageGrade.UsageLe (binderDemand g) .zero := by
  revert h
  cases g <;> decide

theorem demand_read (h : FIPGrade.SubFIP .lin g) :
    UsageGrade.UsageLe (binderDemand g) .one := by
  revert h
  cases g <;> decide

/-- A route through a sequence of local binders to the substituted slot.
The identity case handles the independent accumulator scope of a loop. -/
inductive Route (S : AlgSig) : List (Ty S × SecrecyLabel) → List (BindEntry S) →
    List (Ty S × SecrecyLabel) → List (BindEntry S) → Type where
  | ident {Φ : List (Ty S × SecrecyLabel)} {D : List (BindEntry S)} : Route S Φ D Φ D
  | plug {Φ : List (Ty S × SecrecyLabel)} {A D T : List (BindEntry S)}
      {a : Ty S} {g : FIPGrade} {s : SecrecyLabel} (arg : Expr S Φ A a s)
      (sp : SplitCtx (scaleDeltaCtx (binderDemand g) A) D T) :
      Route S Φ (⟨a,g,s⟩ :: D) Φ T
  | under {Φ Ψ : List (Ty S × SecrecyLabel)} {D T : List (BindEntry S)}
      {e : BindEntry S} (r : Route S Φ D Ψ T) : Route S Φ (e :: D) Ψ (e :: T)

@[expose] def unused {Φ : List (Ty S × SecrecyLabel)} :
    {D : List (BindEntry S)} → {Ψ : List (Ty S × SecrecyLabel)} → {T : List (BindEntry S)} →
    Route S Φ D Ψ T → UnusedCtx D → UnusedCtx T
  | _, _, _, .ident, u => u
  | _, _, _, .plug (A := A) _ sp, .cons h u =>
    coerceUnusedCtx (noUse A (shrinkSplit (demand_unused h) A sp)) u
  | _, _, _, .under r, .cons h u => .cons h (unused r u)
termination_by structural _ _ _ r _ => r

@[expose] def read {Φ : List (Ty S × SecrecyLabel)} :
    {D : List (BindEntry S)} → {Ψ : List (Ty S × SecrecyLabel)} → {T : List (BindEntry S)} →
    Route S Φ D Ψ T → DeltaVar D b t → Expr S Ψ T b t
  | _, _, _, .ident, v => .deltaVar v
  | _, _, _, .plug (A := A) arg sp, .here h hl u =>
    .weakenSec hl (coerceExpr (oneUse A (shrinkSplit (demand_read h) A sp) u) arg)
  | _, _, _, .plug (A := A) _ sp, .there h v =>
    .deltaVar (coerceDeltaVar (noUse A (shrinkSplit (demand_unused h) A sp)) v)
  | _, _, _, .under r, .here h hl u => .deltaVar (.here h hl (unused r u))
  | _, _, _, .under (e := e) r, .there h v => prependExpr (e := e) h (read r v)
termination_by structural _ _ _ r _ => r

@[expose] def distribute {Φ : List (Ty S × SecrecyLabel)} :
    {D : List (BindEntry S)} → {Ψ : List (Ty S × SecrecyLabel)} → {T L K : List (BindEntry S)} →
    Route S Φ D Ψ T → SplitCtx L K D →
    ActionSplit (Route S) Φ L K Ψ T
  | _, _, _, _, _, .ident, sp => ⟨_, _, sp, .ident, .ident⟩
  | _, _, _, _, _, .plug (A := A) arg sp, .cons (g₁ := l) (g₂ := r) hn hs rest =>
    let z := splitFrame (binderDemand l) (binderDemand r) A
      (shrinkSplit (demand_split hn hs) A sp) rest
    ⟨_, _, z.outer, .plug arg z.fst, .plug arg z.snd⟩
  | _, _, _, _, _, .under route, .cons (g₁ := l) (g₂ := r) hn hs rest =>
    let z := distribute route rest
    ⟨_, _, .cons (g₁ := l) (g₂ := r) hn hs z.outer, .under z.fst, .under z.snd⟩
termination_by structural _ _ _ _ _ r _ => r

@[expose] def liftPhi {Φ : List (Ty S × SecrecyLabel)} :
    {D : List (BindEntry S)} → {Ψ : List (Ty S × SecrecyLabel)} → {T : List (BindEntry S)} →
    Route S Φ D Ψ T →
    Route S ((a,s) :: Φ) D ((a,s) :: Ψ) T
  | _, _, _, .ident => .ident
  | _, _, _, .plug arg sp => .plug (weakenPhiExpr arg) sp
  | _, _, _, .under r => .under (liftPhi r)
termination_by structural _ _ _ r => r

@[expose] def rename {Φ : List (Ty S × SecrecyLabel)} :
    {D : List (BindEntry S)} → {Ψ : List (Ty S × SecrecyLabel)} → {T : List (BindEntry S)} →
    Route S Φ D Ψ T → PhiVar Φ a s → PhiVar Ψ a s
  | _, _, _, .ident, v => v
  | _, _, _, .plug .., v => v
  | _, _, _, .under r, v => rename r v
termination_by structural _ _ _ r _ => r

@[expose] def reset {Φ : List (Ty S × SecrecyLabel)} :
    {D : List (BindEntry S)} → {Ψ : List (Ty S × SecrecyLabel)} → {T : List (BindEntry S)} →
    Route S Φ D Ψ T → Route S Φ [] Ψ []
  | _, _, _, .ident => .ident
  | _, _, _, .plug .. => .ident
  | _, _, _, .under r => reset r
termination_by structural _ _ _ r => r

@[expose] def action : CtxAction (Route S) where
  unused := unused
  phi r v u := .phiVar (rename r v) (unused r u)
  delta := read
  split := distribute
  bindPhi := liftPhi
  bindDelta := .under
  reset := reset

/-- The common valuation is local to the substitution. New binders carry
identical physical values, including the erased slots. -/
inductive Supplies : {Φ : List (Ty S × SecrecyLabel)} → {D : List (BindEntry S)} →
    {Ψ : List (Ty S × SecrecyLabel)} → {T : List (BindEntry S)} →
    Route S Φ D Ψ T → PhiEnv Φ → DeltaEnv D → PhiEnv Ψ → DeltaEnv T → Prop where
  | ident {Φ : List (Ty S × SecrecyLabel)} {D : List (BindEntry S)} {φ : PhiEnv Φ} {δ : DeltaEnv D} : Supplies .ident φ δ φ δ
  | plug {Φ : List (Ty S × SecrecyLabel)} {A D T : List (BindEntry S)}
      {a : Ty S} {g : FIPGrade} {s : SecrecyLabel} (φ : PhiEnv Φ) (arg : Expr S Φ A a s)
      (sp : SplitCtx (scaleDeltaCtx (binderDemand g) A) D T) (ρ : Valuation S) :
      Supplies (.plug arg sp) φ
        (.cons (mkEntryVal g (evalExpr φ (restrictEnv ρ A) arg)) (restrictEnv ρ D))
        φ (restrictEnv ρ T)
  | under {Φ Ψ : List (Ty S × SecrecyLabel)} {D T : List (BindEntry S)}
      {r : Route S Φ D Ψ T} {φ δ ψ ε}
      (h : Supplies r φ δ ψ ε) {e : BindEntry S} (x : EntryDenote e) :
      Supplies (.under r) φ (.cons x δ) ψ (.cons x ε)

variable {rte : Route S Φ D Ψ T} {φ : PhiEnv Φ} {δ : DeltaEnv D}
  {ψ : PhiEnv Ψ} {ε : DeltaEnv T}

/-- Crossing a binder does not identify distinct values of the bound slot. -/
theorem Supplies.under_iff {e : BindEntry S} {x y : EntryDenote e} :
    Supplies (.under rte) φ (.cons x δ) ψ (.cons y ε) ↔
      x = y ∧ Supplies rte φ δ ψ ε := by
  constructor
  · intro h
    cases h with
    | under h _ => exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩
    exact .under h x

theorem Supplies.read_eq (h : Supplies rte φ δ ψ ε) (v : DeltaVar D b t) :
    evalExpr ψ ε (read rte v) = lookupDelta δ v := by
  induction h with
  | ident => rfl
  | @plug _ _ _ _ g _ φ arg sp ρ =>
    cases v with
    | here h hl u =>
      simp only [read, evalExpr, eval_coerce]
      cases g <;> first | rfl | cases h
    | there h v => simp only [read, evalExpr, lookup_coerce, lookupDelta]
  | under h x ih =>
    cases v with
    | here => rfl
    | there h v => exact (eval_prependExpr _ _ x h _).trans (ih v)

theorem Supplies.distribute_eq (h : Supplies rte φ δ ψ ε) (sp : SplitCtx L K D) :
    Supplies (distribute rte sp).fst φ (splitDeltaEnv sp δ).1
      ψ (splitDeltaEnv (distribute rte sp).outer ε).1 ∧
    Supplies (distribute rte sp).snd φ (splitDeltaEnv sp δ).2
      ψ (splitDeltaEnv (distribute rte sp).outer ε).2 := by
  induction h generalizing L K with
  | ident => exact ⟨.ident, .ident⟩
  | plug φ arg supply ρ =>
    cases sp with
    | cons hn hs rest =>
      simp only [splitDeltaEnv, split_mkEntry, restrict_split]
      exact ⟨.plug _ _ _ ρ, .plug _ _ _ ρ⟩
  | under h x ih =>
    cases sp with
    | cons hn hs rest =>
      have z := ih rest
      exact ⟨.under z.1 _, .under z.2 _⟩

theorem sound : ActionSound (action (S := S)) Supplies where
  phi h := by
    intro a s v u
    change lookupPhi _ (rename _ v) = _
    clear u
    induction h with
    | ident | plug => rfl
    | under _ _ ih => exact ih
  delta h := fun v => h.read_eq v
  split h := fun sp => h.distribute_eq sp
  bindPhi h := by
    intro a s x
    change Supplies (liftPhi _) _ _ _ _
    induction h with
    | ident => exact .ident
    | plug φ arg sp ρ =>
      simp only [liftPhi]
      have he := Supplies.plug (.cons (sec := s) x φ) (weakenPhiExpr arg) sp ρ
      rw [weakenPhiExpr_eval_eq] at he
      exact he
    | under _ _ ih => exact .under ih _
  bindDelta h := fun x => .under h x
  reset h := by
    induction h with
    | ident | plug => exact .ident
    | under _ _ ih => exact ih

/-- A concrete environment for a duplicated word. The substituted slot
at the source is shared, while the only slot remaining there is erased. -/
theorem shared_supply_witness :
    let A : List (BindEntry stdAlgSig) := [⟨.word 64,.lin,.pub⟩]
    let D : List (BindEntry stdAlgSig) := [⟨.word 64,.zero,.pub⟩]
    let T : List (BindEntry stdAlgSig) := [⟨.word 64,.omega,.pub⟩]
    let x : Expr stdAlgSig [] A (.word 64) .pub := .deltaVar (.here rfl rfl .nil)
    let sp : SplitCtx (scaleDeltaCtx .omega A) D T := .cons (by decide) rfl .nil
    let ρ := completeEnv (Δ := T) (.cons 42#64 .nil)
    Supplies (.plug (g := .omega) x sp) .nil
      (.cons (mkEntryVal .omega (evalExpr .nil (restrictEnv ρ A) x)) (restrictEnv ρ D))
      .nil (restrictEnv ρ T) := by
  intro A D T x sp ρ
  exact Supplies.plug (g := .omega) .nil x sp ρ

end DeltaRoute

section
variable {S : AlgSig} {Φ : List (Ty S × SecrecyLabel)}
  {A D T : List (BindEntry S)} {a b : Ty S} {s t : SecrecyLabel}
  {g : FIPGrade} {p q : Nat} {u : UsageGrade}

/-- Substitute throughout a term, including both branches and all effectful
continuations. The caller supplies the scaled footprint of the argument. -/
@[expose] def substDeltaHeadTerm (arg : Expr S Φ A a s)
    (body : Term S Φ (⟨a,g,s⟩ :: D) p q b t) (hu : UsageGrade.UsageLe u (binderDemand g))
    (sp : SplitCtx (scaleDeltaCtx u A) D T) : Term S Φ T p q b t :=
  DeltaRoute.action.term (.plug arg (shrinkSplit hu A sp)) body

theorem substDeltaHeadTerm_evalSem (φ : PhiEnv Φ) (δ : DeltaEnv T) (st : MachineState)
    (arg : Expr S Φ A a s) (body : Term S Φ (⟨a,g,s⟩ :: D) p q b t)
    (hu : UsageGrade.UsageLe u (binderDemand g)) (sp : SplitCtx (scaleDeltaCtx u A) D T) :
    evalSem φ δ st (substDeltaHeadTerm arg body hu sp) =
      evalSem φ (.cons (mkEntryVal g (evalExpr φ (restrictEnv (completeEnv δ) A) arg))
        (splitDeltaEnv sp δ).2) st body := by
  have h := DeltaRoute.sound.evalSem
    (DeltaRoute.Supplies.plug φ arg (g := g) (shrinkSplit hu A sp) (completeEnv δ)) st body
  have hs := restrict_split sp (completeEnv δ)
  rw [restrict_complete] at h hs
  rw [hs]
  exact h

/-- A let can be inlined when the original resources also admit the
scaled split. The new proof accounts for duplicated or discarded reads. -/
theorem letNeed_beta_term (φ : PhiEnv Φ) (δ : DeltaEnv T) (st : MachineState)
    (hg : (g ≠ .zero ∧ g ≠ .bot) ∧ tyAllowsGrade a g = true)
    (arg : Expr S Φ A a s) (body : Term S Φ (⟨a,g,s⟩ :: D) p q b t)
    (sp : SplitCtx A D T) (scaled : SplitCtx (scaleDeltaCtx (binderDemand g) A) D T) :
    evalSem φ δ st (.letNeed g hg sp arg body) =
      evalSem φ δ st (substDeltaHeadTerm arg body (UsageGrade.usageLe_refl _) scaled) := by
  have hs := restrict_split sp (completeEnv δ)
  have ht := restrict_split scaled (completeEnv δ)
  rw [restrict_complete] at hs ht
  rw [substDeltaHeadTerm_evalSem]
  simp only [evalSem, hs, ht]

end

end Aurora.Meta.PolarizedMetatheory
end
