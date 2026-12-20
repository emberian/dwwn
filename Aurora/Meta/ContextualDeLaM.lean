module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Meta.KripkeNbe
public import Aurora.Meta.LinearFrame
public import Aurora.Meta.ContextualSupport

/-!
# Intensional contextual code and linear state

Hu & Pientka §2 distinguish weakening a contextual judgement from splicing
a local substitution into it. Here the persistent world is reindexed under
binders. The linear world is supplied by explicit, split lets. All recursive
positions are those of the core syntax, including the closed step of a loop.

Wood, Defs. 1, 3–4, and Kovács §3 motivate the separation of the environment
of a reusable generator from the resources of its generated continuation.
-/

public section

-- Sparse matches use Nat.land in generated case discriminators.
set_option backward.match.sparseCases false

namespace Aurora.Meta.ContextualDeLaM

open Aurora.Core Aurora.Core.Syntax Aurora.Meta.HigherOrderNbe

variable {Sig : AlgSig}
  {Φ Ψ Χ : List (Ty Sig × SecrecyLabel)}
  {Δ Γ Θ : List (BindEntry Sig)} {p q r : Nat} {a b : Ty Sig} {s : SecrecyLabel}

/-! ## Explicit linear substitutions

A telescope acts by simultaneous sharing. Each new argument gets one side
of a split and the remaining code the other. It can depend on earlier
arguments. The identity tail forwards untouched resources, including erased
slots. In particular no head-variable substitution traverses or duplicates
the argument under a loop. The scaling check is against the *actual* side
of the split, so an omega binding cannot capture even a single-use borrow.
-/

@[expose] def scaledFits (u : UsageGrade) (Δ : List (BindEntry Sig)) : Bool :=
  Δ.all fun e => (u.act e.grade != .bot) && (u.act e.grade).subB e.grade

/-- A shared binding must be stable under contraction. An exact binding
must be consumed. We do not turn arbitrary expressions into ownership
proofs. A unique resource can be forwarded or consumed by the argument. -/
@[expose] def binderUsage : FIPGrade → UsageGrade
  | .lin | .linExact => .one
  | .omega => .omega
  | .zero => .zero
  | .uniq | .bot => .bot

/-- SubFIP permits freezing an owner to a shared value. That is useful
in the core, but a substitution may not exploit it to launder a capture:
protect both sides, including the residual frame of the next argument. -/
@[expose] def protectsOwners :
    LinCtx Sig → LinCtx Sig → LinCtx Sig → Bool
  | l :: ls, r :: rs, x :: xs =>
    (x.grade != .uniq || (l.grade != .omega && r.grade != .omega &&
      (l.grade == .zero || r.grade == .zero))) && protectsOwners ls rs xs
  | [], [], [] => true
  | _, _, _ => false

theorem cannot_hide_owner_as_shared (a : Ty Sig) (s : SecrecyLabel) :
    protectsOwners [⟨a,.omega,s⟩] [⟨a,.zero,s⟩] [⟨a,.uniq,s⟩] = false ∧
    protectsOwners [⟨a,.lin,s⟩] [⟨a,.lin,s⟩] [⟨a,.uniq,s⟩] = false := ⟨rfl, rfl⟩

theorem frame_expr_natural (L : LinCtx Sig) (ρ : PhiRen Φ Ψ) (e : Expr Sig Φ Δ a s) :
    frameExpr L (elimBoxExpr copy ρ e) = elimBoxExpr copy ρ (frameExpr L e) := by
  induction e <;> simp only [frameExpr, elimBoxExpr, copy_expr, *]

theorem frame_writes_natural (L : LinCtx Sig) (ρ : PhiRen Φ Ψ) (w : RegWriteBatch Sig Φ Δ) :
    frameWrites L (mapWrites copy ρ w) = mapWrites copy ρ (frameWrites L w) := by
  induction w <;> simp only [frameWrites, mapWrites, frame_expr_natural, *]

theorem frame_term_natural (L : LinCtx Sig) (ρ : PhiRen Φ Ψ) (t : Term Sig Φ Δ p q a s) :
    frameTerm L (walk copy ρ t) = walk copy ρ (frameTerm L t) := by
  induction t generalizing Ψ with
  | parCommit _ _ _ pc _ _ _ =>
    cases pc <;> simp only [walk, copy_term, frameTerm, Option.map, frame_writes_natural, *]
    exact commit_some (frame_expr_natural L ρ _)
  | _ => simp only [walk, copy_term, frameTerm, frame_expr_natural, *]

/-- An ownership transfer needs the original slot, not just a borrow. -/
@[expose] def isOwner {Δ : LinCtx Sig} : DeltaVar Δ a s → Bool
  | .here (g := g) _ _ _ => g == .uniq
  | .there _ x => isOwner x

inductive LinearDeltaSub (Sig : AlgSig) (Φ : List (Ty Sig × SecrecyLabel)) :
    List (BindEntry Sig) → List (BindEntry Sig) → Type where
  | refl {Δ : List (BindEntry Sig)} : LinearDeltaSub Sig Φ Δ Δ
  | frame {Δ Γ : LinCtx Sig} (L : LinCtx Sig)
      (prev : LinearDeltaSub Sig Φ Δ (Γ ++ zeroizeCtx L)) :
      LinearDeltaSub Sig Φ Δ Γ
  | move {Δ Γ L R : LinCtx Sig} {a : Ty Sig} {s : SecrecyLabel}
      (prev : LinearDeltaSub Sig Φ Δ Γ) (sp : SplitCtx L R Γ)
      (safe : protectsOwners L R Γ = true) (v : DeltaVar L a s)
      (hv : isOwner v = true ∧ tyAllowsGrade a .uniq = true) : LinearDeltaSub Sig Φ Δ (⟨a,.uniq,s⟩ :: R)
  | snoc {Δ Γ L R : List (BindEntry Sig)} {a : Ty Sig} {s : SecrecyLabel} (prev : LinearDeltaSub Sig Φ Δ Γ)
      (g : FIPGrade) (hg : g ≠ .zero ∧ g ≠ .bot)
      (ok : binderUsage g ≠ .bot ∧ tyAllowsGrade a g = true ∧
        scaledFits (binderUsage g) L = true ∧ protectsOwners L R Γ = true)
      (sp : SplitCtx L R Γ) (arg : Expr Sig Φ L a s) :
      LinearDeltaSub Sig Φ Δ (⟨a,g,s⟩ :: R)

namespace LinearDeltaSub

@[expose] def apply {Δ : List (BindEntry Sig)} : LinearDeltaSub Sig Φ Γ Δ →
    Term Sig Φ Δ p q a s → Term Sig Φ Γ p q a s
  | .refl, t => t
  | .frame L prev, t => prev.apply (frameTerm L t)
  | .move prev sp _ v hv, t => prev.apply (.letNeed .uniq ⟨by decide, hv.2⟩ sp (.deltaVar v) t)
  | .snoc prev g hg ok sp e, t => prev.apply (.letNeed g ⟨hg, ok.2.1⟩ sp e t)

/-- Interpret the argument telescope with a supplied expression evaluator.
The commutation law below instantiates this with the core evaluator. -/
@[expose] def pull {Δ : List (BindEntry Sig)}
    (ev : ∀ {L t l}, DeltaEnv L → Expr Sig Φ L t l → t.denote) (δ : DeltaEnv Γ) :
    LinearDeltaSub Sig Φ Γ Δ → DeltaEnv Δ
  | .refl => δ
  | .frame L prev => frameEnv L (pull ev δ prev)
  | .move (a := t) (s := l) prev sp _ v _ =>
    let ds := splitDeltaEnv sp (pull ev δ prev)
    .cons (mkEntryVal (ty := t) (sec := l) .uniq (lookupDelta ds.1 v)) ds.2
  | .snoc (a := t) (s := l) prev g _ _ sp e =>
    let ds := splitDeltaEnv sp (pull ev δ prev)
    .cons (mkEntryVal (ty := t) (sec := l) g (ev ds.1 e)) ds.2

theorem eval_apply (φ : PhiEnv Φ) (δ : DeltaEnv Γ) (st : MachineState)
    (σ : LinearDeltaSub Sig Φ Γ Δ) (t : Term Sig Φ Δ p q a s) :
    evalSem φ δ st (σ.apply t) = evalSem φ (pull (fun δ e => evalExpr φ δ e) δ σ) st t := by
  induction σ with
  | refl => rfl
  | frame L prev ih => rw [apply, ih, eval_frameTerm, pull]
  | move prev sp _ v _ ih => rw [apply, ih]; rfl
  | snoc prev g hg _ sp arg ih =>
    rw [apply, ih]
    rfl

/-- Compose by reindexing the earlier telescope into the new persistent world. -/
@[expose] def comp (σ : LinearDeltaSub Sig Ψ Θ Γ) {Δ : List (BindEntry Sig)} (ρ : PhiRen Φ Ψ) :
    LinearDeltaSub Sig Φ Γ Δ → LinearDeltaSub Sig Ψ Θ Δ
  | .refl => σ
  | .frame L prev => .frame L (comp σ ρ prev)
  | .move prev sp ok v hv => .move (comp σ ρ prev) sp ok v hv
  | .snoc prev g hg h sp arg =>
    .snoc (comp σ ρ prev) g hg h sp (elimBoxExpr copy ρ arg)

theorem apply_comp (σ : LinearDeltaSub Sig Ψ Θ Γ) (ρ : PhiRen Φ Ψ)
    (τ : LinearDeltaSub Sig Φ Γ Δ) (t : Term Sig Φ Δ p q a s) :
    (σ.comp ρ τ).apply (walk copy ρ t) = σ.apply (walk copy ρ (τ.apply t)) := by
  induction τ with
  | refl => rfl
  | frame L prev ih =>
    rw [comp, apply, frame_term_natural, ih, apply]
  | move prev sp _ v hv ih => exact ih (.letNeed .uniq ⟨by decide, hv.2⟩ sp (.deltaVar v) t)
  | snoc prev g hg ok sp arg ih => exact ih (.letNeed g ⟨hg, ok.2.1⟩ sp arg t)

end LinearDeltaSub

structure BunchedSub (Sig : AlgSig) (Φ : List (Ty Sig × SecrecyLabel)) (Δ : List (BindEntry Sig))
    (Ψ : List (Ty Sig × SecrecyLabel)) (Γ : List (BindEntry Sig)) where
  renPhi : PhiRen Φ Ψ
  subDelta : LinearDeltaSub Sig Ψ Γ Δ

@[expose] def BunchedSub.refl : BunchedSub Sig Φ Δ Φ Δ := ⟨.refl Φ, .refl⟩

@[expose] def BunchedSub.comp (σ : BunchedSub Sig Ψ Γ Χ Θ) (ρ : BunchedSub Sig Φ Δ Ψ Γ) :
    BunchedSub Sig Φ Δ Χ Θ :=
  ⟨σ.renPhi.comp ρ.renPhi, σ.subDelta.comp σ.renPhi ρ.subDelta⟩

@[expose] def transportBoxTerm (σ : BunchedSub Sig Φ Δ Ψ Γ) (x : BoxCode Sig Φ Δ p q a s) :
    BoxCode Sig Ψ Γ p q a s :=
  ⟨σ.subDelta.apply (walk copy σ.renPhi x.unbox)⟩

theorem evalSem_transportBoxTerm_eq (σ : BunchedSub Sig Φ Δ Ψ Γ) (x : BoxCode Sig Φ Δ p q a s)
    (φ : PhiEnv Ψ) (δ : DeltaEnv Γ) (st : MachineState) :
    evalSem φ δ st (transportBoxTerm σ x).unbox =
      evalSem (σ.renPhi.pull φ) (LinearDeltaSub.pull (fun δ e => evalExpr φ δ e) δ σ.subDelta) st x.unbox := by
  rw [transportBoxTerm, LinearDeltaSub.eval_apply, walk_sound copy_sound]

theorem transportBoxTerm_id (x : BoxCode Sig Φ Δ p q a s) :
    transportBoxTerm .refl x = x := by
  simp only [transportBoxTerm, BunchedSub.refl, LinearDeltaSub.apply, walk_id]

theorem transportBoxTerm_comp (σ : BunchedSub Sig Ψ Γ Χ Θ) (ρ : BunchedSub Sig Φ Δ Ψ Γ)
    (x : BoxCode Sig Φ Δ p q a s) :
    transportBoxTerm (σ.comp ρ) x = transportBoxTerm σ (transportBoxTerm ρ x) := by
  simp only [transportBoxTerm, BunchedSub.comp, ← walk_comp, LinearDeltaSub.apply_comp]

/-- Transfer an owner through a fresh binder. Padding absorbs the spent
slot so the interface remains a single exclusive variable. -/
@[expose] def moveSingle (a : Ty Sig) (s : SecrecyLabel) (allowed : tyAllowsGrade a .uniq = true) :
    BunchedSub Sig Φ [⟨a,.uniq,s⟩] Φ [⟨a,.uniq,s⟩] :=
  ⟨.refl Φ, .frame [⟨a,.uniq,s⟩]
    (.move (L := [⟨a,.uniq,s⟩]) .refl (.cons (by decide) rfl .nil)
      rfl (.here rfl (SecrecyLabel.le_refl s) .nil) ⟨rfl, allowed⟩)⟩

theorem moveSingle_sound (allowed : tyAllowsGrade a .uniq = true)
    (t : BoxCode Sig Φ [⟨a,.uniq,s⟩] p q b s)
    (φ : PhiEnv Φ) (x : a.denote) (st : MachineState) :
    let δ : DeltaEnv [⟨a,.uniq,s⟩] := .cons x .nil
    evalSem φ δ st (transportBoxTerm (moveSingle a s allowed) t).unbox = evalSem φ δ st t.unbox := by
  dsimp only
  rw [evalSem_transportBoxTerm_eq]
  rfl

/-! ## Deep meta programs

The argument of the optimizer is a meta variable. Applying it to a quote
uses ordinary meta beta reduction. The quoted judgement can be open even
when the evaluating meta environment is empty.
-/

@[expose] def optimizeHoM :
    HoMTerm Sig Φ [] (.mArr (.box Ψ Δ p q a s) (.box Ψ Δ p q a s)) :=
  .lam (.boxMap (.var .here))

@[expose] def runOptimizer (x : BoxCode Sig Φ Δ p q a s) : BoxCode Sig Φ Δ p q a s :=
  ⟨evalHoM (Φ := Φ) .nil (.app optimizeHoM (.boxQuote x.unbox))⟩

theorem runOptimizer_sound (x : BoxCode Sig Φ Δ p q a s)
    (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState) :
    evalSem φ δ st (runOptimizer x).unbox = evalSem φ δ st x.unbox :=
  optimizeOpenBoxTerm_evalSem_eq x φ δ st

/-- An actual intensional observation of a public residual head. -/
@[expose] def headFuel : HoMTerm Sig Φ [] (.mArr (.box Ψ Δ p q a .pub) .mNat) :=
  .lam (.boxInspect headFuelAlgebra (.var .here))

/-! ## Indexed state generation -/

/-- Linear state transitions cannot introduce a shared handle into an
exclusive store. Reusable inputs come from a separate, locked family. -/
@[expose] def unshared (Δ : LinCtx Sig) := Δ.all fun e => e.grade != .omega

structure LnlLinearStageM (Sig : AlgSig) (Φ : IntCtx Sig) (Δin Δout : LinCtx Sig)
    (pIn pOut : Nat) (sec : SecrecyLabel) (A : Type) where
  private mk ::
  value : A
  wrap : ∀ {r : Nat} {b : Ty Sig},
    Term Sig Φ Δout pOut r b sec → Term Sig Φ Δin pIn r b sec
  lock : unshared Δin = true → unshared Δout = true

abbrev LnlStateGenM := LnlLinearStageM

namespace LnlLinearStageM
variable {A B C : Type}

@[expose] def run (m : LnlLinearStageM Sig Φ Δ Γ p q s A)
    (k : A → Term Sig Φ Γ q r a s) : Term Sig Φ Δ p r a s := m.wrap (k m.value)

def pure (x : A) : LnlLinearStageM Sig Φ Δ Δ p p s A := ⟨x, fun k => k, id⟩

def bind (m : LnlLinearStageM Sig Φ Δ Γ p q s A)
    (f : A → LnlLinearStageM Sig Φ Γ Θ q r s B) : LnlLinearStageM Sig Φ Δ Θ p r s B :=
  ⟨(f m.value).value, fun k => m.wrap ((f m.value).wrap k),
   fun h => (f m.value).lock (m.lock h)⟩

theorem pure_bind (f : A → LnlLinearStageM Sig Φ Δ Γ p q s B) (x : A) :
    (pure x).bind f = f x := by rfl

theorem bind_pure (m : LnlLinearStageM Sig Φ Δ Γ p q s A) : m.bind pure = m := by rfl

theorem bind_assoc {Ξ : LinCtx Sig} {i : Nat} (m : LnlLinearStageM Sig Φ Δ Γ p q s A)
    (f : A → LnlLinearStageM Sig Φ Γ Θ q r s B)
    (g : B → LnlLinearStageM Sig Φ Θ Ξ r i s C) :
    (m.bind f).bind g = m.bind (fun x => (f x).bind g) := by rfl

/-- Emit an entire substitution, preserving the continuation's answer type. -/
def emit (σ : LinearDeltaSub Sig Φ Δ Γ)
    (safe : unshared Δ = true → unshared Γ = true) :
    LnlLinearStageM Sig Φ Δ Γ p p s Unit := ⟨(), fun k => σ.apply k, safe⟩

end LnlLinearStageM

/-- The object free variables of a reusable generator live in Φ. Nothing
here restricts the linear inputs of a continuation that uses its result. -/
structure Reusable (Φ : IntCtx Sig) (A : Type) (a : Ty Sig) (s : SecrecyLabel)
    extends WoodMetaG (fun Ψ Δ => A → Expr Sig Ψ Δ a s) Φ where
  shareable : a.mustBeExact = false

@[expose] def promote {A : Type} (f : A → Expr Sig Φ [] a s) (h : a.mustBeExact = false) : Reusable Φ A a s :=
  ⟨⟨f⟩, h⟩

theorem no_reusable_ticket {A : Type} (v : Reusable Φ A (.coCut a b) s) : False := by
  have h := v.shareable
  cases h

theorem linear_stage_preserves_lock {A : Type} (m : LnlLinearStageM Sig Φ Γ Δ p q s A)
    (h : unshared Γ = true) (x : BindEntry Sig) (hx : x ∈ Δ) : x.grade ≠ .omega := by
  have g := List.all_eq_true.mp (m.lock h) x hx
  exact of_decide_eq_true (by simpa using g)

/-- Both the modal introduction rule and the more permissive graded test
reject capture at any depth. In particular UnusedCtx alone is insufficient
because a unique address is droppable. -/
theorem wood_closure_lock_enforced (a : Ty Sig) (s : SecrecyLabel) (Γ Δ : LinCtx Sig) :
    scaledFits .omega (Γ ++ ⟨a,.uniq,s⟩ :: Δ) = false ∧
    scaledFits .omega (Γ ++ ⟨a,.linExact,s⟩ :: Δ) = false ∧
    (∀ t l, DeltaVar (Sig := Sig) [] t l → False) := by
  refine ⟨?_, ?_, fun _ _ v => nomatch v⟩ <;>
    simp only [scaledFits, List.all_append, List.all_cons, UsageGrade.act, FIPGrade.subB,
      Bool.and_false, Bool.false_and]

/-- Closed in the linear world, arbitrary in the persistent world. -/
@[expose] def reusableWord (f : HoMTerm Sig Φ [] (.mArr .mNat (.pureCode (.word 64)))) :
    Reusable Φ Nat (.word 64) .pub := promote (evalHoM .nil f (.refl Φ) (Nat.le_refl 0)) rfl

/-- G-elimination, framed only with erased slots. -/
@[expose] def frameClosed (Γ : LinCtx Sig) {a : Ty Sig} {s : SecrecyLabel} (e : Expr Sig Φ [] a s) :
    Expr Sig Φ (zeroizeCtx Γ) a s := frameExpr Γ e

theorem frameClosed_eval (φ : PhiEnv Φ) (Γ : LinCtx Sig) (δ : DeltaEnv (zeroizeCtx Γ))
    (e : Expr Sig Φ [] a s) :
    evalExpr φ δ (frameClosed Γ e) = evalExpr φ .nil e :=
  eval_frameExpr Γ φ δ e

/-- Extensional form of the closure lock. A reusable generator cannot
observe which private or linear frame its splice is placed next to. -/
theorem reusable_frame_independent {A : Type} (f : Reusable Φ A a s) (x : A) (φ : PhiEnv Φ)
    (δ : DeltaEnv (zeroizeCtx Δ)) (γ : DeltaEnv (zeroizeCtx Γ)) :
    evalExpr φ δ (frameClosed Δ (f.locked x)) =
      evalExpr φ γ (frameClosed Γ (f.locked x)) := by
  rw [frameClosed_eval, frameClosed_eval]

theorem frame_protects (sp : SplitCtx Γ Θ Δ) (h : Θ = Δ) :
    protectsOwners Γ Θ Δ = true := by
  induction sp with
  | nil => rfl
  | @cons ty x y z sec L R T nb sub rest ih =>
    obtain ⟨e,tail⟩ := List.cons.inj h
    cases e
    rw [protectsOwners, ih tail, Bool.and_true]
    dsimp only
    revert nb
    cases x <;> cases y <;> decide

theorem unused_fits (u : UnusedCtx Δ) : scaledFits .one Δ = true := by
  induction u with
  | nil => rfl
  | @cons e _ h _ ih =>
    unfold scaledFits at *
    rw [List.all_cons, ih, Bool.and_true]
    cases e with
    | mk _ g _ =>
      dsimp only at h ⊢
      revert h
      cases g <;> decide

/-- The substitution used to cross the short-lived public binder. -/
@[expose] def exactTransfer {E : LinCtx Sig} (frame : SplitCtx E Θ Θ) (u : UnusedCtx E) :
    BunchedSub Sig Φ (⟨a,.linExact,.pub⟩ :: Θ) ((a,.pub) :: Φ) Θ :=
  ⟨.wk, .snoc .refl .linExact (by decide)
    ⟨by decide, by unfold tyAllowsGrade; cases a.mustBeExact <;> rfl,
      unused_fits u, frame_protects frame rfl⟩ frame (.phiVar (.here rfl) u)⟩

/-- The only effectful sequencing binder of Term is letPhi. Use its result
exactly once, immediately moving it to an exact slot. The continuation is
typed in the *old* Φ. Renaming it with wk makes the temporary inaccessible.
In particular the caller never gets a PhiVar for a parked cut. -/
@[expose] def bindOnce {E : LinCtx Sig} (sp : SplitCtx Γ Θ Δ)
    (frame : SplitCtx E Θ Θ) (u : UnusedCtx E)
    (rhs : Term Sig Φ Γ p q a .pub)
    (k : Term Sig Φ (⟨a,.linExact,.pub⟩ :: Θ) q r b s) : Term Sig Φ Δ p r b s :=
  .letPhi sp rhs (transportBoxTerm (exactTransfer frame u) ⟨k⟩).unbox

theorem eval_bindOnce {E : LinCtx Sig} (sp : SplitCtx Γ Θ Δ)
    (frame : SplitCtx E Θ Θ) (u : UnusedCtx E)
    (rhs : Term Sig Φ Γ p q a .pub)
    (k : Term Sig Φ (⟨a,.linExact,.pub⟩ :: Θ) q r b s)
    (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState) :
    evalSem φ δ st (bindOnce sp frame u rhs k) =
      (let ds := splitDeltaEnv sp δ
       let res := evalSem φ ds.1 st rhs
       match res.1 with
       | .trapped reason stopped => (.trapped reason stopped, res.2)
       | .ok v next =>
         let out := evalSem φ (.cons (mkEntryVal (ty := a) (sec := .pub) .linExact v)
           (splitDeltaEnv frame ds.2).2) next k
         (out.1, StepObs.append res.2 out.2)) := by
  simp only [bindOnce, evalSem, evalSem_transportBoxTerm_eq, exactTransfer, LinearDeltaSub.pull, evalExpr]
  cases (evalSem φ (splitDeltaEnv sp δ).1 st rhs).1 <;> rfl

/-- Park in the producer's split. The continuation owns one exact ticket
alongside the untouched frame. No requirement that Δ be empty or shareable. -/
def park {E : LinCtx Sig} (sp : SplitCtx Γ Θ Δ)
    (frame : SplitCtx E Θ Θ) (u : UnusedCtx E)
    (slot generation tag : Nat) (expected : Option b.denote)
    (words : Option (List UInt64)) (advance : p ≤ q) (payload : Expr Sig Φ Γ a .pub)
    (_origins : protectsOwners Γ Θ Δ = true)
    (safe : unshared Δ = true → unshared Θ = true) :
    LnlLinearStageM Sig Φ Δ (⟨.coCut a b,.linExact,.pub⟩ :: Θ) p q s Unit :=
  ⟨(), fun k => bindOnce sp frame u
    (.parkCut slot generation tag b expected words advance payload) k, safe⟩

@[expose] def isExact {Δ : LinCtx Sig} : DeltaVar Δ a s → Bool
  | .here (g := g) _ _ _ => g == .linExact
  | .there _ x => isExact x

/-- Resume both halves as linear inputs. A failed demand traps before k. -/
def resume {L R : LinCtx Sig} (sp : SplitCtx Γ Θ Δ) (rest : SplitCtx L R Θ)
    (ticket : DeltaVar Γ (.coCut a b) s) (_exact : isExact ticket = true)
    (plug : Expr Sig Φ L b s)
    (_origins : protectsOwners Γ Θ Δ = true ∧ protectsOwners L R Θ = true)
    (safe : unshared Δ = true → unshared R = true) :
    LnlLinearStageM Sig Φ Δ (⟨a,.linExact,s⟩ :: ⟨b,.linExact,s⟩ :: R) p p s Unit :=
  ⟨(), fun k => .fillCut .linExact .linExact (by decide) (by decide) sp rest (.deltaVar ticket) plug k, safe⟩

/-- Destructive stores require an actual ownership witness, so the more
permissive borrow rule of the core memory operation cannot be used here. -/
def store (space : Nat) {L R : LinCtx Sig}
    (av : SplitCtx L R Γ) (rest : SplitCtx Γ Θ Δ)
    (addr : DeltaVar L .addr .pub) (_owned : isOwner addr = true) (value : Expr Sig Φ R (.word 64) .pub)
    (_origins : protectsOwners Γ Θ Δ = true ∧ protectsOwners L R Γ = true)
    (safe : unshared Δ = true → unshared Θ = true) :
    LnlLinearStageM Sig Φ Δ Θ p p s Unit :=
  ⟨(), fun k => .memStore space .b8 av rest (.deltaVar addr) value k, safe⟩

/-! ## A mixed-state buffer update

The positive payload and the unique address come from Δ. The negative
plug is generated from Φ by a reusable higher-order meta program. Only
after successful resumption can the caller write the payload plus the plug.
The context abbreviations show the erased slots left by each split.
-/

abbrev ticketTy (Sig : AlgSig) : Ty Sig := .coCut (.word 64) (.word 64)

abbrev inputs (Sig : AlgSig) (v addr : FIPGrade) : LinCtx Sig :=
  [⟨.word 64,v,.pub⟩, ⟨.addr,addr,.pub⟩]

abbrev parked (Sig : AlgSig) (t addr : FIPGrade) : LinCtx Sig :=
  ⟨ticketTy Sig,t,.pub⟩ :: inputs Sig .zero addr

abbrev resumed (Sig : AlgSig) (v w addr : FIPGrade) : LinCtx Sig :=
  ⟨.word 64,v,.pub⟩ :: ⟨.word 64,w,.pub⟩ :: parked Sig .zero addr

@[expose] def parkBuffer (slot generation tag : Nat) (expected : BitVec 64) :
    LnlLinearStageM Sig Φ (inputs Sig .linExact .uniq) (parked Sig .linExact .uniq) 0 1 .pub Unit :=
  park (Γ := inputs Sig .linExact .zero) (Θ := inputs Sig .zero .uniq)
    (E := inputs Sig .zero .zero) (a := .word 64) (b := .word 64)
    (.cons (by decide) rfl (.cons (by decide) rfl .nil))
    (.cons (by decide) rfl (.cons (by decide) rfl .nil))
    (.cons rfl (.cons rfl .nil)) slot generation tag (some expected) none (by decide)
    (.deltaVar (.here rfl rfl (.cons rfl .nil))) rfl (fun _ => rfl)

@[expose] def fillBuffer (e : Expr Sig Φ [] (.word 64) .pub) :
    LnlLinearStageM Sig Φ (parked Sig .linExact .uniq)
      (resumed Sig .linExact .linExact .uniq) 1 1 .pub Unit :=
  resume (Γ := parked Sig .linExact .zero) (Θ := parked Sig .zero .uniq)
    (L := parked Sig .zero .zero) (R := parked Sig .zero .uniq)
    (a := .word 64) (b := .word 64)
    (.cons (by decide) rfl (.cons (by decide) rfl (.cons (by decide) rfl .nil)))
    (.cons (by decide) rfl (.cons (by decide) rfl (.cons (by decide) rfl .nil)))
    (.here rfl rfl (.cons rfl (.cons rfl .nil))) rfl
    (frameClosed (parked Sig .zero .uniq) e) ⟨rfl,rfl⟩ (fun _ => rfl)

@[expose] def updateBuffer (space : Nat) :
    LnlLinearStageM Sig Φ (resumed Sig .linExact .linExact .uniq)
      (resumed Sig .zero .zero .zero) 1 1 .pub Unit :=
  let addr : DeltaVar (resumed Sig .zero .zero .uniq) .addr .pub :=
    .there rfl (.there rfl (.there rfl (.there rfl (.here rfl rfl .nil))))
  let v : Expr Sig Φ (resumed Sig .linExact .zero .zero) (.word 64) .pub :=
    .deltaVar (.here rfl rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl .nil)))))
  let w : Expr Sig Φ (resumed Sig .zero .linExact .zero) (.word 64) .pub :=
    .deltaVar (.there rfl (.here rfl rfl (.cons rfl (.cons rfl (.cons rfl .nil)))))
  let halves : SplitCtx (resumed Sig .linExact .zero .zero)
      (resumed Sig .zero .linExact .zero) (resumed Sig .linExact .linExact .zero) :=
    .cons (by decide) rfl (.cons (by decide) rfl (frameZeroSplit (parked Sig .zero .zero)))
  store (Γ := resumed Sig .linExact .linExact .uniq) (L := resumed Sig .zero .zero .uniq)
    (R := resumed Sig .linExact .linExact .zero) space
    (.cons (by decide) rfl (.cons (by decide) rfl
      (.cons (by decide) rfl (.cons (by decide) rfl (.cons (by decide) rfl .nil)))))
    (.cons (by decide) rfl (.cons (by decide) rfl
      (.cons (by decide) rfl (.cons (by decide) rfl (.cons (by decide) rfl .nil)))))
    addr rfl (.bvBin .add halves v w) ⟨rfl,rfl⟩ (fun _ => rfl)

/-- At the park/resume boundary the ticket and destination coexist.
Both positions are covered by the state generator's lock. -/
theorem linear_stage_preserves_lock_witness :
    ∀ x ∈ parked stdAlgSig .linExact .uniq, x.grade ≠ .omega := by
  intro x hx
  exact linear_stage_preserves_lock (parkBuffer (Φ := []) 7 1 42 2#64) rfl x hx

/-- No runtime closures. The generator is applied at the selected slot
at stage time. The answer type and continuation remain polymorphic. -/
@[expose] def pipeline (space slot generation tag : Nat) (expected : BitVec 64)
    (gen : Reusable Φ Nat (.word 64) .pub) :
    LnlLinearStageM Sig Φ (inputs Sig .linExact .uniq)
      (resumed Sig .zero .zero .zero) 0 1 .pub Unit :=
  (parkBuffer slot generation tag expected).bind fun _ =>
    (fillBuffer (gen.locked slot)).bind fun _ => updateBuffer space

@[expose] def stageLnlLinear (space slot generation tag : Nat) (expected : BitVec 64)
    (f : HoMTerm Sig Φ [] (.mArr .mNat (.pureCode (.word 64)))) :
    Term Sig Φ (inputs Sig .linExact .uniq) 0 1 .unit .pub :=
  (pipeline space slot generation tag expected (reusableWord f)).run fun _ =>
    .ret (Nat.le_refl 1) (.litUnit (unusedOfZeroized (resumed Sig .linExact .linExact .uniq)))

@[expose] def bufferEnv (payload addr : BitVec 64) : DeltaEnv (inputs Sig .linExact .uniq) :=
  .cons (mkEntryVal (ty := .word 64) (sec := .pub) .linExact payload)
    (.cons (mkEntryVal (ty := .addr) (sec := .pub) .uniq addr) .nil)

@[expose] def sameWord (x y : BitVec 64) := x.toNat == y.toNat

theorem sameWord_eq (x y : BitVec 64) : sameWord x y = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  rw [sameWord, beq_iff_eq, beq_iff_eq]
  exact ⟨BitVec.eq_of_toNat_eq, congrArg BitVec.toNat⟩

/-- Direct specification. Demand failure takes precedence over an empty meter. -/
@[expose] def updateSpec (space : Nat) (expected payload addr plug : BitVec 64)
    (st : MachineState) : StepOutcome Unit × StepObs :=
  if sameWord plug expected then
    if st.meter == 0 then (.trapped .outOfMeter st, StepObs.empty)
    else
      let mem := fun sp a => if sp == space && sameWord a addr then payload + plug else st.mem sp a
      (.ok () { st with mem, meter := st.meter - 1 },
        { StepObs.empty with memAccesses := [⟨space, addr, 8, true⟩] })
  else (.trapped .cutDemandMismatch st, StepObs.empty)

private theorem check64 (Sig : AlgSig) (v w : BitVec 64) :
    decide ((Ty.word (Sig := Sig) 64).encodeWords v = (Ty.word (Sig := Sig) 64).encodeWords w) =
      (v == w) := by
  change decide ([UInt64.ofNat v.toNat] = [UInt64.ofNat w.toNat]) = _
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, beq_iff_eq, List.cons.injEq]
  constructor
  · intro h
    have he := congrArg UInt64.toBitVec h.1
    simpa using he
  · intro h
    subst v
    exact ⟨rfl, rfl⟩

private theorem empty_append (o : StepObs) : StepObs.append StepObs.empty o = o := by
  cases o
  simp only [StepObs.append, StepObs.empty, Prelude.StepObs.append, Prelude.StepObs.empty,
    List.nil_append, Nat.zero_add, Bool.false_or]

private def parkedEnv (Sig : AlgSig) (slot generation tag : Nat)
    (expected payload addr : BitVec 64) : DeltaEnv (parked Sig .linExact .uniq) :=
  .cons ⟨slot, generation, payload, tag, some expected, none, none⟩ (.cons () (.cons addr .nil))

private def resumedEnv (Sig : AlgSig) (payload plug addr : BitVec 64) :
    DeltaEnv (resumed Sig .linExact .linExact .uniq) :=
  .cons payload (.cons plug (.cons () (.cons () (.cons addr .nil))))

private theorem parkBuffer_eval (slot generation tag : Nat) (expected payload addr : BitVec 64)
    (φ : PhiEnv Φ) (st : MachineState) (k : Term Sig Φ (parked Sig .linExact .uniq) 1 1 .unit .pub) :
    evalSem φ (bufferEnv payload addr) st ((parkBuffer slot generation tag expected).wrap k) =
      evalSem φ (parkedEnv Sig slot generation tag expected payload addr) st k := by
  simp only [parkBuffer, park, eval_bindOnce, evalSem, evalExpr, empty_append]
  rfl

private theorem fillBuffer_eval (slot generation tag : Nat) (expected payload addr : BitVec 64)
    (φ : PhiEnv Φ) (st : MachineState) (e : Expr Sig Φ [] (.word 64) .pub)
    (k : Term Sig Φ (resumed Sig .linExact .linExact .uniq) 1 1 .unit .pub) :
    evalSem φ (parkedEnv Sig slot generation tag expected payload addr) st ((fillBuffer e).wrap k) =
      if sameWord (evalExpr φ .nil e) expected then
        evalSem φ (resumedEnv Sig payload (evalExpr φ .nil e) addr) st k
      else (.trapped .cutDemandMismatch st, StepObs.empty) := by
  simp only [fillBuffer, resume, evalSem, evalExpr]
  erw [frameClosed_eval φ (parked Sig .zero .uniq)]
  erw [sameWord_eq (evalExpr φ .nil e) expected, ← check64 Sig (evalExpr φ .nil e) expected]
  rfl

private theorem updateBuffer_eval (space : Nat) (payload plug addr : BitVec 64)
    (φ : PhiEnv Φ) (st : MachineState) :
    evalSem φ (resumedEnv Sig payload plug addr) st
      ((updateBuffer space).wrap
        (.ret (Nat.le_refl 1) (.litUnit (unusedOfZeroized (resumed Sig .linExact .linExact .uniq))))) =
      (if st.meter == 0 then (.trapped .outOfMeter st, StepObs.empty) else
        (.ok () { st with
          mem := fun sp a => if sp == space && sameWord a addr then payload + plug else st.mem sp a
          meter := st.meter - 1 },
          { StepObs.empty with memAccesses := [⟨space, addr, 8, true⟩] })) := by
  simp only [sameWord_eq]
  rfl

/-- The denotation of *any* deep meta generator, including higher-order
functions and static folds, determines both the demand and the stored word. -/
theorem stageLnlLinear_evalSem_sound
    (space slot generation tag : Nat) (expected payload addr : BitVec 64)
    (f : HoMTerm Sig Φ [] (.mArr .mNat (.pureCode (.word 64))))
    (φ : PhiEnv Φ) (st : MachineState) :
    evalSem φ (bufferEnv payload addr) st (stageLnlLinear space slot generation tag expected f) =
      updateSpec space expected payload addr (denoteHoM φ .nil f slot) st := by
  have hf : evalExpr φ .nil ((reusableWord f).locked slot) = denoteHoM φ .nil f slot :=
    evalHoM_rel (.app f (.litNat slot)) φ .nil .nil .nil
  simp only [stageLnlLinear, pipeline, LnlLinearStageM.run, LnlLinearStageM.bind,
    parkBuffer_eval, fillBuffer_eval, hf, updateSpec]
  erw [updateBuffer_eval space payload (denoteHoM φ .nil f slot) addr φ st]
  rfl

/-! ## End-to-end checks on open syntax -/

/-- Quote the object program as the body of a closed meta program. This
second box carries the deep quotation, still with both object contexts. -/
@[expose] def quoteAgain (x : BoxCode Sig Φ Δ p q a s) :
    Box (HoMTerm Sig [] [] (.box Φ Δ p q a s)) := ⟨.boxQuote x.unbox⟩

theorem quoteAgain_splice (x : BoxCode Sig Φ Δ p q a s)
    (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState) :
    evalHoM .nil (quoteAgain x).unbox = x.unbox ∧
    evalSem φ δ st (evalHoM .nil (.app optimizeHoM (quoteAgain x).unbox)) =
      evalSem φ δ st x.unbox :=
  ⟨rfl, optimizeOpenBoxTerm_evalSem_eq x φ δ st⟩

/-- Static branch count, computed using only structural information. -/
@[expose] def branchAlgebra : NatAlgebra Sig where
  ret := 0
  letNeed := fun _ n => n
  letPhi := fun _ n m => n + m
  letPair := fun _ n => n
  shiftCommit := fun _ n => n
  squeezeChallenge := fun _ n => n
  readReg := fun n => n
  readPc := fun n => n
  memLoad := fun _ n => n
  memStore := fun _ _ n => n
  specCapCheck := fun _ n => n
  parCommit := fun _ _ n => n
  caseSum := fun _ n m => n + m + 1
  gammaMux := fun _ n m => n + m + 1
  thetaLoop := fun _ _ n m => n + m
  bridgeCut := fun _ n => n
  parkCut := 0
  fillCut := fun _ _ n => n

/-- The guard folds beneath letNeed. Each arm uses both the
exact input and a new exact binding obtained from the persistent world. -/
@[expose] def branchExample (l : SecrecyLabel) :
    BoxCode Sig [(.word 64,.pub)] [⟨.word 64,.linExact,.pub⟩] 0 0 (.word 64) .pub :=
  let z : BindEntry Sig := ⟨.word 64,.zero,.pub⟩
  let x : BindEntry Sig := ⟨.word 64,.linExact,.pub⟩
  let sp : SplitCtx [z] [x] [x] := .cons (by decide) rfl .nil
  let sp₂ : SplitCtx [z,z] [x,x] [x,x] := .cons (by decide) rfl sp
  let both : SplitCtx [x,z] [z,x] [x,x] :=
    .cons (by decide) rfl sp
  let u : UnusedCtx [z,z] := .cons rfl (.cons rfl .nil)
  let c : Expr Sig [(.word 64,.pub)] [z,z] .bool l :=
    .bvUlt (frameZeroSplit [x,x]) (.litWord 1#8 u) (.litWord 2#8 u)
  let left : Expr Sig [(.word 64,.pub)] [x,z] (.word 64) .pub :=
    .deltaVar (.here rfl rfl (.cons rfl .nil))
  let right : Expr Sig [(.word 64,.pub)] [z,x] (.word 64) .pub :=
    .deltaVar (.there rfl (.here rfl rfl .nil))
  ⟨.letNeed .linExact ⟨by decide, by rfl⟩ sp (.phiVar (.here rfl) (.cons rfl .nil))
    (.gammaMux sp₂ c
      (.ret (Nat.le_refl 0) (.bvBin .add both left right))
      (.ret (Nat.le_refl 0) (.bvBin .sub both left right)))⟩

theorem deep_optimizer_changes_open_syntax (Sig : AlgSig) :
    evalHoM .nil (.boxInspect branchAlgebra (quoteAgain (branchExample (Sig := Sig) .pub)).unbox) = (1 : Nat) ∧
    evalHoM .nil (.boxInspect branchAlgebra
      (.app optimizeHoM (quoteAgain (branchExample (Sig := Sig) .pub)).unbox)) = (0 : Nat) ∧
    evalHoM .nil (.boxInspect branchAlgebra
      (.app optimizeHoM (quoteAgain (branchExample (Sig := Sig) .hid)).unbox)) = (1 : Nat) := by
  exact ⟨rfl, rfl, rfl⟩

/-- Inspect once, then splice the original term or the result of the
certified pass. Neither branch evaluates the object program at generation. -/
@[expose] def inspectAndSplice (x : HoMTerm Sig Φ [] (.box Φ [] 0 0 a .pub)) :
    HoMTerm Sig Φ [] (.code a) :=
  .letBox x (.ifZeroNat (.boxInspect branchAlgebra (.var .here))
    (.splice (.refl Φ) (.var .here))
    (.splice (.refl Φ) (.boxMap (.var .here))))

theorem inspectAndSplice_sound (x : HoMTerm Sig Φ [] (.box Φ [] 0 0 a .pub))
    (φ : PhiEnv Φ) (st : MachineState) :
    evalSem φ .nil st (evalHoM .nil (inspectAndSplice x)) =
      evalSem φ .nil st (evalHoM .nil x) := by
  let t : Term Sig Φ [] 0 0 a .pub := evalHoM .nil x
  let ρ := woodRen (PhiRen.refl Φ)
  change evalSem φ .nil st
    (if (show Nat from foldBoxTerm branchAlgebra t) == 0 then walk copy ρ t
     else walk copy ρ (optimizeOpenBoxTerm ⟨t⟩).unbox) = evalSem φ .nil st t
  unfold ρ
  rw [woodRen_eq, walk_id, walk_id]
  split
  · rfl
  · exact optimizeOpenBoxTerm_evalSem_eq ⟨t⟩ φ .nil st

/-- Zero branches leave a foldable expression intact. One branch selects
the optimizer, which prunes the false arm and retains the public binder. -/
theorem inspectAndSplice_witness :
    let e : Expr stdAlgSig [] [] (.word 64) .pub :=
      .bvBin .add .nil (.litWord 1#64 .nil) (.litWord 2#64 .nil)
    let t : Term stdAlgSig [] [] 0 0 (.word 64) .pub := .ret (Nat.le_refl 0) e
    let mux := Term.gammaMux .nil (.litBool (sec := .pub) true .nil) t t
    evalHoM .nil (inspectAndSplice (.boxQuote t)) = t ∧
      evalHoM .nil (inspectAndSplice (.boxQuote mux)) =
        .letPhi .nil (.ret (Nat.le_refl 0) (.litBool true .nil))
          (.ret (Nat.le_refl 0) (.litWord 3#64 .nil)) := by
  exact ⟨rfl,rfl⟩

theorem optimized_pipeline_sound
    (space slot generation tag : Nat) (expected payload addr : BitVec 64)
    (f : HoMTerm Sig Φ [] (.mArr .mNat (.pureCode (.word 64))))
    (φ : PhiEnv Φ) (st : MachineState) :
    evalSem φ (bufferEnv payload addr) st
      (runOptimizer ⟨stageLnlLinear space slot generation tag expected f⟩).unbox =
      updateSpec space expected payload addr (denoteHoM φ .nil f slot) st := by
  rw [runOptimizer_sound]
  exact stageLnlLinear_evalSem_sound _ _ _ _ _ _ _ _ _ _

/-! ## Inspection at an open linear boundary -/

open Aurora.Core.Umem

variable {M : List (HoMTy Sig)} {mode : Privilege}

/-- The linear continuation receives syntax, never a duplicable code value.
The meta environment, result label and both phase endpoints are unrestricted. -/
@[expose] def inspectAndSpliceLinear (F : Inspection Sig mode) (ρ : HoSemEnv Sig Φ M)
    (x : HoMTerm Sig Φ M (.box Φ Δ p q a s)) : Term Sig Φ Δ p q a s :=
  let t := evalHoM ρ x
  if F.run t == 0 then t else (optimizeOpenBoxTerm ⟨t⟩).unbox

theorem eval_inspectAndSpliceLinear (F : Inspection Sig mode) (ρ : HoSemEnv Sig Φ M)
    (x : HoMTerm Sig Φ M (.box Φ Δ p q a s)) (φ : PhiEnv Φ)
    (δ : DeltaEnv Δ) (st : MachineState) :
    evalSem φ δ st (inspectAndSpliceLinear F ρ x) = evalSem φ δ st (evalHoM ρ x) := by
  let t : Term Sig Φ Δ p q a s := evalHoM ρ x
  change evalSem φ δ st (if F.run t == 0 then t else (optimizeOpenBoxTerm ⟨t⟩).unbox) =
    evalSem φ δ st t
  split
  · rfl
  · exact optimizeOpenBoxTerm_evalSem_eq ⟨t⟩ φ δ st

/-- Every physical environment and every source substitution. The splice
uses the left Wood environment, returns the right one untouched and preserves
the full execution. Every linear input read by the emitted code is routed to
the selected guarded subtree. -/
theorem inspectAndSpliceLinear_sound
    {I : IntCtx Sig → Ty Sig → SecrecyLabel → Type}
    {V : LinCtx Sig → BindEntry Sig → Type} {X : LinCtx Sig}
    (F : Inspection Sig mode) (ρ : HoSemEnv Sig Φ M)
    (x : HoMTerm Sig Φ M (.box Φ Δ p q a s)) (φ : PhiEnv Φ)
    (loc : Nat → NibPath) (v : UmemView) (split : Distribute V)
    (env : LinEnv I (Realized V) Ψ X Φ Γ) (m : FrameMatch loc v Δ Γ) (st : MachineState) :
    let pair := (extractFrame loc v split env m).sources
    let ds := splitDeltaEnv m.split (payloads env)
    let t := inspectAndSpliceLinear F ρ x
    evalSem φ (payloads pair.fst) st t = evalSem φ ds.1 st (evalHoM ρ x) ∧
      payloads pair.snd = ds.2 ∧ p ≤ q ∧
      SplitView v (restrictView (patternSupport loc Δ) v) (complementView (patternSupport loc Δ) v) ∧
      ∀ i path, i < Δ.length → t.deltaPathReads i path ≠ 0 →
        ∃ k, guardedExclAt (loc i) v = some k ∧
        guardedExclAt (loc i) (restrictView (patternSupport loc Δ) v) = some k ∧
        guardedExclAt (loc i) (complementView (patternSupport loc Δ) v) = none := by
  let result := extractFrame loc v split env m
  have left : payloads result.sources.fst = (splitDeltaEnv m.split (payloads env)).1 :=
    congrArg Prod.fst result.coherent
  refine ⟨?_, congrArg Prod.snd result.coherent, term_phase_mono (evalHoM ρ x), result.spatial, ?_⟩
  · rw [eval_inspectAndSpliceLinear, left]
  · intro i path hi reads
    have member := patternSupport_covers loc _ i path hi reads
    obtain ⟨k, hk⟩ := slotsPresent_owner m.owned member
    refine ⟨k, ?_, hk, overlapping_support_rejected _ _ _ _ hk⟩
    rw [exclAt_restrictView, ite_eq_left (selected_of_mem member)] at hk
    exact hk

/-- Count degree and register destinations, including work hidden from the
public algebra. A positive score invokes the verified bottom-up optimizer. -/
@[expose] def inspectWork : Inspection Sig .intensional :=
  .pattern exprDegree (fun w => (regWriteIds w).length)


/-- On the same exact input the squeeze observer requests no pass. The
expression-sensitive pass sees the input read and prunes the constant
public branch. A hidden comparison still retains both alternatives. -/
theorem inspection_selects_linear_pass (Sig : AlgSig) :
    let x := fun label => HoMTerm.boxQuote (Φ := [(.word 64,.pub)]) (Γ := [])
      (branchExample (Sig := Sig) label).unbox
    foldBoxTerm branchAlgebra
      (inspectAndSpliceLinear (.publicFold squeezeFrontier) .nil (x .pub)) = 1 ∧
    foldBoxTerm branchAlgebra (inspectAndSpliceLinear inspectWork .nil (x .pub)) = 0 ∧
    foldBoxTerm branchAlgebra (inspectAndSpliceLinear inspectWork .nil (x .hid)) = 1 :=
  ⟨rfl, rfl, rfl⟩

/-- Inspect open code in its lexical world, then splice into a host that
may already hold later coins. The frame stays with the caller and neither
inspection mode exposes a dependence on those later assignments. -/
theorem inspectAndSpliceLinear_prefix_independent
    {I : IntCtx Sig → Ty Sig → SecrecyLabel → Type}
    {V : LinCtx Sig → BindEntry Sig → Type} {X : LinCtx Sig}
    (F : Inspection Sig mode) (ρ : HoSemEnv Sig Φ M)
    (x : HoMTerm Sig Φ M (.box Φ Δ p q a s))
    (loc : Nat → NibPath) (v : UmemView) (split : Distribute V)
    (env : LinEnv I (Realized V) Ψ X Φ Γ) (m : FrameMatch loc v Δ Γ) (st : MachineState)
    {limit : Nat} {born : PhiPhases Χ} {ι : PhiRen Φ Χ}
    (ok : BoxCausalAt limit born ι (⟨evalHoM ρ x⟩ : BoxCode Sig Φ Δ p q a s))
    {χ χ' : PhiEnv Χ} (agree : AgreeThrough limit born χ χ') :
    let pair := (extractFrame loc v split env m).sources
    let t := walk copy ι (inspectAndSpliceLinear F ρ x)
    evalSem χ (payloads pair.fst) st t = evalSem χ' (payloads pair.fst) st t ∧
      payloads pair.snd = (splitDeltaEnv m.split (payloads env)).2 := by
  have left := inspectAndSpliceLinear_sound F ρ x (ι.pull χ) loc v split env m st
  have right := inspectAndSpliceLinear_sound F ρ x (ι.pull χ') loc v split env m st
  refine ⟨?_, left.2.1⟩
  rw [walk_sound copy_sound, walk_sound copy_sound, left.1, right.1,
    delam_no_acausal_foresight ok agree]

theorem inspectAndSpliceLinear_prefix_witness :
    let Φ : IntCtx stdAlgSig := [(.word 64,.pub)]
    let Δ : LinCtx stdAlgSig := [⟨.word 64,.linExact,.pub⟩]
    let Ψ : IntCtx stdAlgSig := (.alg .gf2_64,.pub) :: Φ
    let x : HoMTerm stdAlgSig Φ [] (.box Φ Δ 0 0 (.word 64) .pub) :=
      .boxQuote (branchExample .pub).unbox
    let born : PhiPhases Ψ := .cons 2 (.cons 0 .nil)
    let env : GF2_64 → PhiEnv Ψ := fun c => .cons c (.cons 7#64 .nil)
    BoxCausalAt 0 born .wk (⟨evalHoM .nil x⟩ : BoxCode stdAlgSig Φ Δ 0 0 (.word 64) .pub) ∧
      AgreeThrough 0 born (env ⟨0⟩) (env ⟨1⟩) := by
  refine ⟨rfl, ?_⟩
  intro a s v hv
  cases v with
  | here => exact False.elim (Nat.not_succ_le_zero 1 hv)
  | there v => rfl

/-- Checked object-code admission. A zero demand in a split is a physical
placeholder, so the exact supply check is performed on the ambient telescope.
The emitted program is checked for persistent reuse and internal binders. -/
@[expose] def checkedLinear? (F : Inspection Sig mode) (ρ : HoSemEnv Sig Φ M)
    (x : HoMTerm Sig Φ M (.box Φ Δ p q a s))
    (limit : Nat) (born : PhiPhases Χ) (ι : PhiRen Φ Χ)
    (loc : Nat → NibPath) (v : UmemView) (Γ : LinCtx Sig) :=
  let t := walk copy ι (inspectAndSpliceLinear F ρ x)
  if checkCausalBox limit born ι (⟨evalHoM ρ x⟩ : BoxCode Sig Φ Δ p q a s) &&
      t.exactBinders && Χ.zipIdx.all (fun i => !i.1.1.mustBeExact || t.phiReads i.2 == 1) &&
      Δ.all (fun e => e.grade == .zero || tyAllowsGrade e.ty e.grade) then
    (matchFrame? loc v Δ Γ).map (fun m => (t, m))
  else none

theorem checkedLinear?_sound
    (F : Inspection Sig mode) (ρ : HoSemEnv Sig Φ M)
    (x : HoMTerm Sig Φ M (.box Φ Δ p q a s))
    (limit : Nat) (born : PhiPhases Χ) (ι : PhiRen Φ Χ)
    (loc : Nat → NibPath) (v : UmemView) (t : Term Sig Χ Δ p q a s)
    (m : FrameMatch loc v Δ Γ) (ok : checkedLinear? F ρ x limit born ι loc v Γ = some (t,m)) :
    t = walk copy ι (inspectAndSpliceLinear F ρ x) ∧
      BoxCausalAt limit born ι (⟨evalHoM ρ x⟩ : BoxCode Sig Φ Δ p q a s) ∧
      t.exactBinders = true ∧
      ∀ i e, Δ[i]? = some e → e.grade ≠ .zero → e.ty.mustBeExact = true →
        ∀ path, t.deltaPathReads i path = 1 := by
  simp only [checkedLinear?] at ok
  split at ok
  · rename_i admitted
    simp only [Bool.and_eq_true] at admitted
    cases h : matchFrame? loc v Δ Γ <;> simp only [h, Option.map, Option.some.injEq, Prod.mk.injEq] at ok
    · contradiction
    obtain ⟨rfl,rfl⟩ := ok
    refine ⟨rfl, admitted.1.1.1, admitted.1.1.2, ?_⟩
    intro i e index nz exactTy
    have grade := List.all_eq_true.mp admitted.2 e (List.mem_of_getElem? index)
    simp only [beq_iff_eq, nz, Bool.or_eq_true, false_or] at grade
    exact Term.deltaPathReads_linear _ index (.inr ((tyAllowsGrade_exact_iff exactTy _).mp grade))
  · contradiction

/-- The executable admission result can run under either assignment.
The unused payloads and their exclusive owners are available to the caller. -/
theorem checkedLinear?_prefix_independent
    {I : IntCtx Sig → Ty Sig → SecrecyLabel → Type}
    {V : LinCtx Sig → BindEntry Sig → Type} {X : LinCtx Sig}
    (F : Inspection Sig mode) (ρ : HoSemEnv Sig Φ M)
    (x : HoMTerm Sig Φ M (.box Φ Δ p q a s))
    (limit : Nat) (born : PhiPhases Χ) (ι : PhiRen Φ Χ)
    (loc : Nat → NibPath) (v : UmemView) (t : Term Sig Χ Δ p q a s)
    (m : FrameMatch loc v Δ Γ) (ok : checkedLinear? F ρ x limit born ι loc v Γ = some (t,m))
    (split : Distribute V) (env : LinEnv I (Realized V) Ψ X Φ Γ) (st : MachineState)
    {χ χ' : PhiEnv Χ} (agree : AgreeThrough limit born χ χ') :
    let pair := (extractFrame loc v split env m).sources
    evalSem χ (payloads pair.fst) st t = evalSem χ' (payloads pair.fst) st t ∧
      payloads pair.snd = (splitDeltaEnv m.split (payloads env)).2 ∧
      slotsPresent (complementView (patternSupport loc Δ) v)
        (patternSupport loc (frameDemand Δ Γ)) = true := by
  obtain ⟨rfl, causal, _⟩ := checkedLinear?_sound F ρ x limit born ι loc v t m ok
  have result := inspectAndSpliceLinear_prefix_independent F ρ x loc v split env m st causal agree
  exact ⟨result.1, result.2, m.saved⟩

/-! The third word belongs to the frame. The code receives no value at
that coordinate and reuses the unique buffer after the demand check. -/
namespace BufferSplice

abbrev extra (Sig : AlgSig) : LinCtx Sig := [⟨.word 64,.linExact,.pub⟩]
abbrev ambient (Sig : AlgSig) := inputs Sig .linExact .uniq ++ extra Sig
abbrev demand (Sig : AlgSig) := inputs Sig .linExact .uniq ++ zeroizeCtx (extra Sig)

@[expose] def loc : Nat → NibPath
  | 0 => [0]
  | 1 => [1]
  | _ => [2]

@[expose] def heap : UmemView :=
  .capNode 0 0 0 fun i =>
    if i = 0 then .exclLeaf (.soonSlot 7 1)
    else if i = 1 then .exclLeaf (.reuseCredit 1)
    else if i = 2 then .exclLeaf (.soonSlot 8 2) else .hole

@[expose] def matched (Sig : AlgSig) : FrameMatch loc heap (demand Sig) (ambient Sig) :=
  ⟨rfl,rfl,rfl,rfl,.cons (by decide) rfl (.cons (by decide) rfl (.cons (by decide) rfl .nil))⟩

@[expose] def code (Sig : AlgSig) :
    HoMTerm Sig [] [] (.box [] (demand Sig) 0 1 .unit .pub) :=
  .boxQuote (frameTerm (extra Sig) (stageLnlLinear (Φ := []) 3 7 1 42 2#64
    (.lam (.codeQuote (.litWord 2#64 .nil)))))

theorem checked_buffer_splice :
    let x := code stdAlgSig
    checkedLinear? inspectWork .nil x 1 .nil (.refl []) loc heap (ambient stdAlgSig) =
      some (inspectAndSpliceLinear inspectWork .nil x, matched stdAlgSig) ∧
    matchFrame? loc .hole (demand stdAlgSig) (ambient stdAlgSig) = none ∧
    guardedExclAt [2] (complementView (patternSupport loc (demand stdAlgSig)) heap) =
      some (.soonSlot 8 2) := by
  refine ⟨?_, rfl, rfl⟩
  unfold checkedLinear?
  simp only [matchFrame?_eq (matched stdAlgSig), walk_id]
  rfl

/-- The same one-slot open pattern accepts the entry-time input and
rejects a later challenge in the very same host position. -/
theorem rejects_future_input :
    let Φ : IntCtx stdAlgSig := [(.word 64,.pub)]
    let Δ : LinCtx stdAlgSig := [⟨.word 64,.linExact,.pub⟩]
    let x : HoMTerm stdAlgSig Φ [] (.box Φ Δ 0 0 (.word 64) .pub) :=
      .boxQuote (branchExample .pub).unbox
    let check := fun n => checkedLinear? inspectWork .nil x 0 (.cons n .nil) (.refl Φ) loc heap Δ
    (check 0).isSome = true ∧ check 1 = none := by
  intro Φ Δ x check
  let m : FrameMatch loc heap Δ Δ := ⟨rfl, rfl, rfl, rfl, .cons (by decide) rfl .nil⟩
  unfold check checkedLinear?
  simp only [matchFrame?_eq m, walk_id]
  exact ⟨rfl, rfl⟩

abbrev Slot (X : LinCtx stdAlgSig) (_ : BindEntry stdAlgSig) := PLift (X = [])

@[expose] def divide : Distribute Slot :=
  fun _ _ v => v.down.symm ▸ ⟨[], [], .nil, ⟨rfl⟩, ⟨rfl⟩⟩

@[expose] def values (x addr saved : BitVec 64) :
    LinEnv (fun _ a _ => a.denote) (Realized Slot) [] [] [] (ambient stdAlgSig) :=
  .consLin .nil (.consLin .nil (.oneLin (⟨rfl⟩,saved)) (⟨rfl⟩,addr)) (⟨rfl⟩,x)

theorem park_fill_reuse (x addr saved : BitVec 64) (st : MachineState) :
    let pair := (extractFrame loc heap divide (values x addr saved) (matched stdAlgSig)).sources
    evalSem .nil (payloads pair.fst) st (inspectAndSpliceLinear inspectWork .nil (code stdAlgSig)) =
      updateSpec 3 2#64 x addr 2#64 st ∧
      payloads pair.snd = .cons () (.cons () (.cons saved .nil)) := by
  have sound := inspectAndSpliceLinear_sound inspectWork .nil (code stdAlgSig) .nil loc heap
    divide (values x addr saved) (matched stdAlgSig) st
  refine ⟨sound.1.trans ?_, sound.2.1⟩
  change evalSem .nil _ st (frameTerm (extra stdAlgSig) _) = _
  rw [eval_frameTerm]
  exact stageLnlLinear_evalSem_sound (Sig := stdAlgSig) (Φ := []) 3 7 1 42 2#64 x addr
    (.lam (.codeQuote (.litWord 2#64 .nil))) .nil st

end BufferSplice

end Aurora.Meta.ContextualDeLaM
