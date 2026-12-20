module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Syntax

/-!
# Typed contextual transformations and public structural observations

Hu & Pientka §2 requires recursion at the world of each child. Transformations
rebuild intrinsically typed expressions and terms. Observers instead consume
the static binder structure and recursive results only. No expression or
parked demand payload is passed to an observer.
-/

public section

-- Sparse matcher dispatch uses Nat.land even when no bitwise operation is present.
set_option backward.match.sparseCases false

namespace Aurora.Meta.HigherOrderNbe
open Aurora.Core Aurora.Core.Syntax

/-- Intuitionistic persistent context family (`Θ`, `Λ`, `Φ`). -/
abbrev IntCtx (Sig : AlgSig) : Type := List (Ty Sig × SecrecyLabel)

/-- Substructural linear/unique context family (`Γ`, `Δ`). -/
abbrev LinCtx (Sig : AlgSig) : Type := List (BindEntry Sig)

theorem fipGrade_zero_of_split {g₁ g₂ g : FIPGrade}
    (hNb : g₁.add g₂ ≠ .bot) (hSub : FIPGrade.SubFIP (g₁.add g₂) g)
    (hZ1 : FIPGrade.SubFIP .zero g₁) (hZ2 : FIPGrade.SubFIP .zero g₂) :
    FIPGrade.SubFIP .zero g := by
  revert hNb hSub hZ1 hZ2
  cases g₁ <;> cases g₂ <;> cases g <;> decide

@[expose] def splitCtx_unused_of_both {Sig : AlgSig} :
    {Γ₁ Γ₂ Γ : LinCtx Sig} →
    SplitCtx Γ₁ Γ₂ Γ → UnusedCtx Γ₁ → UnusedCtx Γ₂ → UnusedCtx Γ
  | [], [], [], .nil, .nil, .nil => .nil
  | ⟨_, _, _⟩ :: _, ⟨_, _, _⟩ :: _, ⟨_, _, _⟩ :: _,
    .cons hNb hSub spRest, .cons hZ1 u1, .cons hZ2 u2 =>
    .cons (fipGrade_zero_of_split hNb hSub hZ1 hZ2) (splitCtx_unused_of_both spRest u1 u2)

end Aurora.Meta.HigherOrderNbe

namespace Aurora.Meta.ContextualDeLaM

open Aurora.Core Aurora.Core.Syntax Aurora.Meta.HigherOrderNbe

variable {Sig : AlgSig}
  {Φ Ψ Χ : List (Ty Sig × SecrecyLabel)}
  {Δ Γ Θ : List (BindEntry Sig)} {p q r : Nat} {a b : Ty Sig} {s : SecrecyLabel}

/-- A stage boundary. Iterating it quotes syntax without running the object program. -/
structure Box (A : Type) where
  unbox : A

abbrev BoxCode (Sig : AlgSig) (Φ : List (Ty Sig × SecrecyLabel)) (Δ : List (BindEntry Sig))
    (pIn pOut : Nat) (τ : Ty Sig) (sec : SecrecyLabel) :=
  Box (Term Sig Φ Δ pIn pOut τ sec)

/-- The closed eliminator accepts an operational interpretation of the closed judgement. -/
@[expose] def boxEval (run : MachineState → Term Sig [] [] p q a s →
    StepOutcome a.denote × StepObs) (t : BoxCode Sig [] [] p q a s) (st : MachineState) :=
  run st t.unbox

theorem boxEval_counit_sound (t : Term Sig [] [] p q a s) (st : MachineState) :
    boxEval (evalSem .nil .nil) ⟨t⟩ st = evalSem .nil .nil st t := rfl

@[expose] def Box.map {A B : Type} (f : A → B) (x : Box A) : Box B := ⟨f x.unbox⟩
@[expose] def boxComult {A : Type} (x : Box A) : Box (Box A) := ⟨x⟩

/-- Each core derivation respects its phase endpoints, including a loop
which reserves fuel times its stride and a squeeze which advances strictly. -/
theorem term_phase_mono (t : Term Sig Φ Δ p q a s) : p ≤ q := by
  induction t <;> first | assumption | omega

/-- A renaming is coherent across all secrecy weakenings of the same variable.
Merely quantifying a function over the use label does not ensure this. -/
structure PhiRen (Φ Ψ : List (Ty Sig × SecrecyLabel)) where
  var : ∀ {a s}, PhiVar Φ a s → PhiVar Ψ a s
  pull : PhiEnv Ψ → PhiEnv Φ
  lookup : ∀ {a s} (v : PhiVar Φ a s) (φ : PhiEnv Ψ),
    lookupPhi φ (var v) = lookupPhi (pull φ) v

namespace PhiRen
@[expose] def refl (Φ : List (Ty Sig × SecrecyLabel)) : PhiRen Φ Φ :=
  ⟨fun v => v, id, fun _ _ => rfl⟩

@[expose] def comp (σ : PhiRen Ψ Χ) (ρ : PhiRen Φ Ψ) : PhiRen Φ Χ :=
  ⟨fun v => σ.var (ρ.var v), fun φ => ρ.pull (σ.pull φ),
    fun v φ => (σ.lookup _ φ).trans (ρ.lookup v _)⟩

@[expose] def wk : PhiRen Φ ((a,s) :: Φ) where
  var := .there
  pull := fun | .cons _ φ => φ
  lookup := by intro _ _ v φ; cases φ; rfl

@[expose] def lift (ρ : PhiRen Φ Ψ) : PhiRen ((a,s) :: Φ) ((a,s) :: Ψ) where
  var := fun
    | .here h => .here h
    | .there v => .there (ρ.var v)
  pull := fun | .cons x φ => .cons x (ρ.pull φ)
  lookup := by
    intro _ _ v φ
    cases φ
    cases v with
    | here => rfl
    | there v => exact ρ.lookup v _

theorem pull_lift (ρ : PhiRen Φ Ψ) (x : a.denote) (φ : PhiEnv Ψ) :
    (ρ.lift (a := a) (s := s)).pull (.cons x φ) = .cons x (ρ.pull φ) := rfl

end PhiRen

/-- A bottom-up algebra. A clause sees the rebuilt head and the already
processed children at their own context, phase, sort and secrecy indices. -/
structure Algebra (Sig : AlgSig) where
  expr : ∀ {Φ Δ a s}, Expr Sig Φ Δ a s → Expr Sig Φ Δ a s := fun e => e
  term : ∀ {Φ Δ p q a s}, Term Sig Φ Δ p q a s → Term Sig Φ Δ p q a s := fun t => t

structure Sound (F : Algebra Sig) : Prop where
  expr : ∀ {Φ Δ a s} (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (e : Expr Sig Φ Δ a s),
    evalExpr φ δ (F.expr e) = evalExpr φ δ e
  term : ∀ {Φ Δ p q a s} (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState)
    (t : Term Sig Φ Δ p q a s), evalSem φ δ st (F.term t) = evalSem φ δ st t

@[expose] def copy : Algebra Sig := {}

theorem copy_sound : Sound (copy (Sig := Sig)) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

@[expose] def elimBoxExpr {Δ : List (BindEntry Sig)} {a : Ty Sig} {s : SecrecyLabel} (F : Algebra Sig) (ρ : PhiRen Φ Ψ) :
    Expr Sig Φ Δ a s → Expr Sig Ψ Δ a s
  | .litUnit u => F.expr (.litUnit u)
  | .litBool x u => F.expr (.litBool x u)
  | .litWord x u => F.expr (.litWord x u)
  | .litAddr x u => F.expr (.litAddr x u)
  | .litCap x u => F.expr (.litCap x u)
  | .litAlg i x u => F.expr (.litAlg i x u)
  | .phiVar v u => F.expr (.phiVar (ρ.var v) u)
  | .deltaVar v => F.expr (.deltaVar v)
  | .weakenSec h e => F.expr (.weakenSec h (elimBoxExpr F ρ e))
  | .wordToAddr e => F.expr (.wordToAddr (elimBoxExpr F ρ e))
  | .bvBin op sp x y => F.expr (.bvBin op sp (elimBoxExpr F ρ x) (elimBoxExpr F ρ y))
  | .bvUlt sp x y => F.expr (.bvUlt sp (elimBoxExpr F ρ x) (elimBoxExpr F ρ y))
  | .addrOffset k e => F.expr (.addrOffset k (elimBoxExpr F ρ e))
  | .algNeg e => F.expr (.algNeg (elimBoxExpr F ρ e))
  | .algScale k e => F.expr (.algScale k (elimBoxExpr F ρ e))
  | .algBin op sp x y => F.expr (.algBin op sp (elimBoxExpr F ρ x) (elimBoxExpr F ρ y))
  | .pair sp x y => F.expr (.pair sp (elimBoxExpr F ρ x) (elimBoxExpr F ρ y))
  | .inl e => F.expr (.inl (elimBoxExpr F ρ e))
  | .inr e => F.expr (.inr (elimBoxExpr F ρ e))
  | .readCommitted e => F.expr (.readCommitted (elimBoxExpr F ρ e))
  | .virtLift d e => F.expr (.virtLift d (elimBoxExpr F ρ e))
  | .virtPullbackLin k e => F.expr (.virtPullbackLin k (elimBoxExpr F ρ e))
  | .virtAdd sp x y => F.expr (.virtAdd sp (elimBoxExpr F ρ x) (elimBoxExpr F ρ y))
  | .virtMul sp x y => F.expr (.virtMul sp (elimBoxExpr F ρ x) (elimBoxExpr F ρ y))
  | .forceVirt e => F.expr (.forceVirt (elimBoxExpr F ρ e))

theorem elimBoxExpr_sound {F : Algebra Sig} (h : Sound F) (ρ : PhiRen Φ Ψ)
    (φ : PhiEnv Ψ) (δ : DeltaEnv Δ) (e : Expr Sig Φ Δ a s) :
    evalExpr φ δ (elimBoxExpr F ρ e) = evalExpr (ρ.pull φ) δ e := by
  induction e generalizing Ψ <;>
    simp only [elimBoxExpr, h.expr, evalExpr, PhiRen.lookup, *] <;> rfl

@[expose] def mapWrites {Δ : List (BindEntry Sig)} (F : Algebra Sig) (ρ : PhiRen Φ Ψ) :
    RegWriteBatch Sig Φ Δ → RegWriteBatch Sig Ψ Δ
  | .nil u => .nil u
  | .cons i sp e es => .cons i sp (elimBoxExpr F ρ e) (mapWrites F ρ es)

theorem mapWrites_ids (F : Algebra Sig) (ρ : PhiRen Φ Ψ) (w : RegWriteBatch Sig Φ Δ) :
    regWriteIds (mapWrites F ρ w) = regWriteIds w := by
  induction w <;> simp only [mapWrites, regWriteIds, *]

theorem mapWrites_sound {F : Algebra Sig} (h : Sound F) (ρ : PhiRen Φ Ψ)
    (φ : PhiEnv Ψ) (δ : DeltaEnv Δ) (w : RegWriteBatch Sig Φ Δ) :
    evalRegWriteBatch φ δ (mapWrites F ρ w) = evalRegWriteBatch (ρ.pull φ) δ w := by
  induction w <;> simp only [mapWrites, evalRegWriteBatch, elimBoxExpr_sound h, *]

@[expose] def walk {Φ Ψ : List (Ty Sig × SecrecyLabel)} {Δ : List (BindEntry Sig)} {p q : Nat} {a : Ty Sig} {s : SecrecyLabel} (F : Algebra Sig) (ρ : PhiRen Φ Ψ) :
    Term Sig Φ Δ p q a s → Term Sig Ψ Δ p q a s
  | .ret h e => F.term (.ret h (elimBoxExpr F ρ e))
  | .letNeed g h sp x k => F.term (.letNeed g h sp (elimBoxExpr F ρ x) (walk F ρ k))
  | .letPhi sp x k => F.term (.letPhi sp (walk F ρ x) (walk F ρ.lift k))
  | .letPair g j h i sp x k => F.term (.letPair g j h i sp (elimBoxExpr F ρ x) (walk F ρ k))
  | .shiftCommit v t g h sp x k =>
    F.term (.shiftCommit v t g h sp (elimBoxExpr F ρ x) (walk F ρ k))
  | .squeezeChallenge i h c k => F.term (.squeezeChallenge i h c (walk F ρ.lift k))
  | .readReg i g h k => F.term (.readReg i g h (walk F ρ k))
  | .readPc g h k => F.term (.readPc g h (walk F ρ k))
  | .memLoad i w g h sp x k => F.term (.memLoad i w g h sp (elimBoxExpr F ρ x) (walk F ρ k))
  | .memStore i w sp₁ sp₂ x y k =>
    F.term (.memStore i w sp₁ sp₂ (elimBoxExpr F ρ x) (elimBoxExpr F ρ y) (walk F ρ k))
  | .specCapCheck i m sp x k => F.term (.specCapCheck i m sp (elimBoxExpr F ρ x) (walk F ρ k))
  | .parCommit sp₁ sp₂ ws pc h k =>
    F.term (.parCommit sp₁ sp₂ (mapWrites F ρ ws) (pc.map (elimBoxExpr F ρ))
      (fun eq => h (by simpa only [Option.isNone_map] using eq)) (walk F ρ k))
  | .caseSum g j h i sp x l r =>
    F.term (.caseSum g j h i sp (elimBoxExpr F ρ x) (walk F ρ l) (walk F ρ r))
  | .gammaMux sp c t e => F.term (.gammaMux sp (elimBoxExpr F ρ c) (walk F ρ t) (walk F ρ e))
  | .thetaLoop n sp x step k =>
    F.term (.thetaLoop n sp (elimBoxExpr F ρ x) (walk F ρ step) (walk F ρ k))
  | .bridgeCut i j g l h m sp x k =>
    F.term (.bridgeCut i j g l h m sp (elimBoxExpr F ρ x) (walk F ρ k))
  | .parkCut i j d b x y h e => F.term (.parkCut i j d b x y h (elimBoxExpr F ρ e))
  | .fillCut g j h i sp₁ sp₂ x y k =>
    F.term (.fillCut g j h i sp₁ sp₂ (elimBoxExpr F ρ x) (elimBoxExpr F ρ y) (walk F ρ k))

@[expose] def elimBoxTerm (F : Algebra Sig) (ρ : PhiRen Φ Ψ)
    (x : BoxCode Sig Φ Δ p q a s) : BoxCode Sig Ψ Δ p q a s := ⟨walk F ρ x.unbox⟩

set_option maxHeartbeats 1200000 in
theorem walk_sound {F : Algebra Sig} (h : Sound F) (ρ : PhiRen Φ Ψ)
    (φ : PhiEnv Ψ) (δ : DeltaEnv Δ) (st : MachineState) (t : Term Sig Φ Δ p q a s) :
    evalSem φ δ st (walk F ρ t) = evalSem (ρ.pull φ) δ st t := by
  induction t generalizing Ψ st with
  | parCommit _ _ _ pc _ _ _ =>
    cases pc <;> simp only [walk, h.term, evalSem, mapWrites_ids, Option.map,
      mapWrites_sound h, elimBoxExpr_sound h, *]
  | caseSum _ _ _ _ sp x _ _ il ir =>
    simp only [walk, h.term, evalSem]
    rw [elimBoxExpr_sound h ρ φ (splitDeltaEnv sp δ).1 x]
    cases evalExpr (ρ.pull φ) (splitDeltaEnv sp δ).1 x <;> simp only [il, ir]
  | gammaMux sp c _ _ _ _ =>
    simp only [walk, h.term, evalSem, *]
    rw [elimBoxExpr_sound h ρ φ (splitDeltaEnv sp δ).1 c]
  | _ => simp only [walk, h.term, evalSem, elimBoxExpr_sound h, PhiRen.pull_lift, *] <;> rfl


/-! Renaming laws hold on syntax, so subsequent intensional analyses may use them. -/

theorem PhiRen.ext {ρ σ : PhiRen Φ Ψ}
    (hv : ∀ {a s} (v : PhiVar Φ a s), ρ.var v = σ.var v)
    (he : ∀ φ, ρ.pull φ = σ.pull φ) : ρ = σ := by
  have h₁ : @ρ.var = @σ.var := by funext a s v; exact hv v
  have h₂ := funext he
  cases ρ; cases σ; cases h₁; cases h₂; rfl

theorem PhiRen.lift_refl :
    (PhiRen.refl Φ).lift (a := a) (s := s) = .refl ((a,s) :: Φ) := by
  apply PhiRen.ext
  · intro _ _ v; cases v <;> rfl
  · intro φ; cases φ; rfl

theorem PhiRen.lift_comp (ρ : PhiRen Φ Ψ) (σ : PhiRen Ψ Χ) :
    (σ.lift (a := a) (s := s)).comp ρ.lift = (σ.comp ρ).lift := by
  apply PhiRen.ext
  · intro _ _ v; cases v <;> rfl
  · intro φ; cases φ; rfl

theorem copy_expr (e : Expr Sig Φ Δ a s) : copy.expr e = e := rfl
theorem copy_term (t : Term Sig Φ Δ p q a s) : copy.term t = t := rfl

theorem expr_id (e : Expr Sig Φ Δ a s) : elimBoxExpr copy (.refl Φ) e = e := by
  induction e <;> simp only [elimBoxExpr, copy_expr, *] <;> rfl

theorem expr_comp (σ : PhiRen Ψ Χ) (ρ : PhiRen Φ Ψ) (e : Expr Sig Φ Δ a s) :
    elimBoxExpr copy σ (elimBoxExpr copy ρ e) = elimBoxExpr copy (σ.comp ρ) e := by
  induction e generalizing Ψ Χ <;> simp only [elimBoxExpr, copy_expr, *] <;> rfl

theorem writes_id (w : RegWriteBatch Sig Φ Δ) : mapWrites copy (.refl Φ) w = w := by
  induction w <;> simp only [mapWrites, expr_id, *]

theorem writes_comp (σ : PhiRen Ψ Χ) (ρ : PhiRen Φ Ψ) (w : RegWriteBatch Sig Φ Δ) :
    mapWrites copy σ (mapWrites copy ρ w) = mapWrites copy (σ.comp ρ) w := by
  induction w <;> simp only [mapWrites, expr_comp, *]

theorem commit_some {L R T : List (BindEntry Sig)}
    {sp : SplitCtx L R T} {rest : SplitCtx T Γ Δ} {ws : RegWriteBatch Sig Φ L}
    {x y : Expr Sig Φ R .addr .pub} {k : Term Sig Φ Γ p q a s}
    {h : false = true → UnusedCtx R}
    (e : x = y) : Term.parCommit sp rest ws (some x) h k = .parCommit sp rest ws (some y) h k := by
  cases e
  rfl

theorem walk_id (t : Term Sig Φ Δ p q a s) : walk copy (.refl Φ) t = t := by
  induction t with
  | parCommit _ _ _ pc _ _ _ =>
    cases pc <;> simp only [walk, copy_term, Option.map, writes_id, *]
    exact commit_some (expr_id _)
  | _ => simp only [walk, copy_term, PhiRen.lift_refl, expr_id, *]

theorem walk_comp (σ : PhiRen Ψ Χ) (ρ : PhiRen Φ Ψ) (t : Term Sig Φ Δ p q a s) :
    walk copy σ (walk copy ρ t) = walk copy (σ.comp ρ) t := by
  induction t generalizing Ψ Χ with
  | parCommit _ _ _ pc _ _ _ =>
    cases pc <;> simp only [walk, copy_term, Option.map, writes_comp, *]
    exact commit_some (expr_comp σ ρ _)
  | _ => simp only [walk, copy_term, expr_comp, *, PhiRen.lift_comp]

/-- Renaming under a second quotation composes on actual syntax, including
the lifted renamings under persistent binders. Evaluation pulls the two
environments back in the opposite order. -/
theorem boxComult_quote_sound (σ : PhiRen Ψ Χ) (ρ : PhiRen Φ Ψ)
    (x : BoxCode Sig Φ Δ p q a s) (φ : PhiEnv Χ) (δ : DeltaEnv Δ) (st : MachineState) :
    ((boxComult x).map (elimBoxTerm copy ρ)).map (elimBoxTerm copy σ) =
      boxComult (elimBoxTerm copy (σ.comp ρ) x) ∧
    evalSem φ δ st (walk copy σ (walk copy ρ x.unbox)) =
      evalSem (ρ.pull (σ.pull φ)) δ st x.unbox := by
  constructor
  · simp only [boxComult, Box.map, elimBoxTerm, walk_comp]
  · rw [walk_sound copy_sound, walk_sound copy_sound]

/-! ## A verified intensional pass

Eliminate a known public branch with an explicit public let. This retains
the condition's exact split while moving only the selected arm under a new
binder. A hidden test must still set the secret-dependent-branch observation.
-/

@[expose] def foldAddr (off : BitVec 64) (x : Expr Sig Φ Δ .addr s) : Expr Sig Φ Δ .addr s :=
  match x with
  | .litAddr v u => .litAddr (v + off) u
  | .addrOffset k e => .addrOffset (k + off) e
  | e => if off.toNat == 0 then e else .addrOffset off e

theorem foldAddr_sound (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (off : BitVec 64)
    (x : Expr Sig Φ Δ .addr s) :
    evalExpr φ δ (foldAddr off x) = evalExpr φ δ (.addrOffset off x) := by
  cases x with
  | litAddr => rfl
  | addrOffset => exact (BitVec.add_assoc _ _ _).symm
  | _ =>
    simp only [foldAddr]
    split
    · rename_i he
      have ho : off = 0#64 := BitVec.eq_of_toNat_eq (eq_of_beq he)
      subst off
      exact (BitVec.add_zero _).symm
    · rfl

/-! ## Constant folding uses the same bounded evaluator as object execution. -/

@[expose] def foldHead : Expr Sig Φ Δ a s → Expr Sig Φ Δ a s
  | .bvBin op sp (.litWord x u) (.litWord y v) =>
    .litWord (evalBvBin op x y) (splitCtx_unused_of_both sp u v)
  | .bvUlt sp (.litWord x u) (.litWord y v) =>
    .litBool (BitVec.ult x y) (splitCtx_unused_of_both sp u v)
  | .algBin (r := i) op sp (.litAlg .(i) x u) (.litAlg .(i) y v) =>
    .litAlg i (evalAlgBin i op x y) (splitCtx_unused_of_both sp u v)
  | .addrOffset off e => foldAddr off e
  | .wordToAddr (.litWord v u) => .litAddr v u
  | .algNeg (.litAlg i x u) => .litAlg i ((Sig.ring i).neg x) u
  | .algScale (r := i) k (.litAlg .(i) x u) => .litAlg i ((Sig.ring i).mul k x) u
  | e => e

theorem foldHead_sound (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (e : Expr Sig Φ Δ a s) :
    evalExpr φ δ (foldHead e) = evalExpr φ δ e := by
  cases e with
  | bvBin _ _ x y | bvUlt _ x y | algBin _ _ x y =>
    cases x <;> first | rfl | cases y <;> rfl
  | addrOffset => exact foldAddr_sound _ _ _ _
  | wordToAddr x | algNeg x | algScale _ x => cases x <;> rfl
  | _ => rfl

@[expose] def foldBranch (sp : SplitCtx Γ Θ Δ) (c : Expr Sig Φ Γ .bool .pub)
    (yes no : Term Sig Φ Θ p q a s) : Term Sig Φ Δ p q a s :=
  match c with
  | .litBool b u => .letPhi sp (.ret (Nat.le_refl p) (.litBool b u))
      (walk copy .wk (if b then yes else no))
  | e => .gammaMux sp e yes no

theorem foldBranch_sound (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState)
    (sp : SplitCtx Γ Θ Δ) (c : Expr Sig Φ Γ .bool .pub) (yes no : Term Sig Φ Θ p q a s) :
    evalSem φ δ st (foldBranch sp c yes no) = evalSem φ δ st (.gammaMux sp c yes no) := by
  cases c with
  | litBool b u =>
    cases b <;> simp only [foldBranch, evalSem, evalExpr, walk_sound copy_sound,
      Bool.false_eq_true, ↓reduceIte] <;> rfl
  | _ => rfl

/-- A known public injection selects a single continuation. The payload still
uses the scrutinee's split and the original binder grade. Unchecked inputs
that would violate the need binder's grade condition remain unchanged. -/
@[expose] def foldCase {c : Ty Sig} (g j : FIPGrade)
    (hg : g ≠ .zero ∧ g ≠ .bot) (hj : j ≠ .zero ∧ j ≠ .bot)
    (sp : SplitCtx Γ Θ Δ) (x : Expr Sig Φ Γ (.sum a b) .pub)
    (l : Term Sig Φ (⟨a, g, .pub⟩ :: Θ) p q c s)
    (r : Term Sig Φ (⟨b, j, .pub⟩ :: Θ) p q c s) : Term Sig Φ Δ p q c s :=
  match x with
  | .inl e => if h : tyAllowsGrade a g then .letNeed g ⟨hg, h⟩ sp e l
    else .caseSum g j hg hj sp (.inl e) l r
  | .inr e => if h : tyAllowsGrade b j then .letNeed j ⟨hj, h⟩ sp e r
    else .caseSum g j hg hj sp (.inr e) l r
  | y => .caseSum g j hg hj sp y l r

theorem foldCase_sound {c : Ty Sig} (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState)
    (g j : FIPGrade) (hg : g ≠ .zero ∧ g ≠ .bot) (hj : j ≠ .zero ∧ j ≠ .bot)
    (sp : SplitCtx Γ Θ Δ) (x : Expr Sig Φ Γ (.sum a b) .pub)
    (l : Term Sig Φ (⟨a, g, .pub⟩ :: Θ) p q c s)
    (r : Term Sig Φ (⟨b, j, .pub⟩ :: Θ) p q c s) :
    evalSem φ δ st (foldCase g j hg hj sp x l r) =
      evalSem φ δ st (.caseSum g j hg hj sp x l r) := by
  cases x with
  | inl e | inr e =>
    simp only [foldCase]
    split
    · simp only [evalSem, evalExpr, StepObs.append, Prelude.StepObs.append,
        StepObs.empty, Prelude.StepObs.empty, List.nil_append, Nat.zero_add]
      rfl
    · rfl
  | _ => rfl

@[expose] def foldControl : Term Sig Φ Δ p q a s → Term Sig Φ Δ p q a s
  | .caseSum (secP := .pub) g j hg hj sp x l r => foldCase g j hg hj sp x l r
  | .gammaMux (secCond := .pub) sp c yes no => foldBranch sp c yes no
  | t => t

@[expose] def optimize : Algebra Sig := ⟨foldHead, foldControl⟩

theorem optimize_sound : Sound (optimize (Sig := Sig)) := by
  constructor
  · exact fun φ δ e => foldHead_sound φ δ e
  · intro Φ Δ p q a s φ δ st t
    cases t with
    | @caseSum _ _ _ _ _ _ _ _ _ label _ g j hg hj sp x l r =>
      cases label with
      | pub => exact foldCase_sound φ δ st g j hg hj sp x l r
      | hid => rfl
    | @gammaMux _ _ _ _ _ _ _ label _ sp c yes no =>
      cases label with
      | pub => exact foldBranch_sound _ _ _ _ _ _ _
      | hid => rfl
    | _ => rfl

theorem optimizer_witness : Sound (optimize (Sig := stdAlgSig)) := optimize_sound

@[expose] def optimizeOpenBoxTerm (x : BoxCode Sig Φ Δ p q a s) : BoxCode Sig Φ Δ p q a s :=
  elimBoxTerm optimize (.refl Φ) x

theorem optimizeOpenBoxTerm_evalSem_eq (x : BoxCode Sig Φ Δ p q a s)
    (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState) :
    evalSem φ δ st (optimizeOpenBoxTerm x).unbox = evalSem φ δ st x.unbox :=
  walk_sound optimize_sound (.refl Φ) φ δ st x.unbox

/-! ## A public fold with a context-indexed result family

The motive is independent of the input syntax. In particular a clause cannot
project a value from a hidden child through its index. The only term data
given to clauses are binder indices, splits and the static loop bound. -/

abbrev TermMotive (Sig : AlgSig) :=
  IntCtx Sig → LinCtx Sig → Nat → Nat → Ty Sig → SecrecyLabel → Type

structure TermAlgebra (Sig : AlgSig) (M : TermMotive Sig) : Type where
  ret : ∀ {Φ Δ p q a s}, M Φ Δ p q a s
  letNeed : ∀ {Φ L R Δ p q a b g u s}, SplitCtx L R Δ →
    M Φ (⟨a, g, u⟩ :: R) p q b s → M Φ Δ p q b s
  letPhi : ∀ {Φ L R Δ p m q a b s}, SplitCtx L R Δ →
    M Φ L p m a .pub → M ((a, .pub) :: Φ) R m q b s → M Φ Δ p q b s
  letPair : ∀ {Φ L R Δ p q a b c g h u s}, SplitCtx L R Δ →
    M Φ (⟨a, g, u⟩ :: ⟨b, h, u⟩ :: R) p q c s → M Φ Δ p q c s
  shiftCommit : ∀ {Φ L R Δ p q a b g u s}, SplitCtx L R Δ →
    M Φ (⟨.downPos a, g, u⟩ :: R) p q b s → M Φ Δ p q b s
  squeezeChallenge : ∀ {Φ Δ p m q i b s}, p < m →
    M ((.alg i, .pub) :: Φ) Δ m q b s → M Φ Δ p q b s
  readReg : ∀ {Φ Δ p q b g s}, M Φ (⟨.word 64, g, .pub⟩ :: Δ) p q b s → M Φ Δ p q b s
  readPc : ∀ {Φ Δ p q b g s}, M Φ (⟨.addr, g, .pub⟩ :: Δ) p q b s → M Φ Δ p q b s
  memLoad : ∀ {Φ L R Δ p q b g s}, SplitCtx L R Δ →
    M Φ (⟨.word 64, g, .pub⟩ :: R) p q b s → M Φ Δ p q b s
  memStore : ∀ {Φ A B L R Δ p q b s}, SplitCtx A B L → SplitCtx L R Δ →
    M Φ R p q b s → M Φ Δ p q b s
  specCapCheck : ∀ {Φ L R Δ p q b s}, SplitCtx L R Δ → M Φ R p q b s → M Φ Δ p q b s
  parCommit : ∀ {Φ A B L R Δ p q b s}, SplitCtx A B L → SplitCtx L R Δ →
    M Φ R p q b s → M Φ Δ p q b s
  caseSum : ∀ {Φ L R Δ p q a b c g h u s}, SplitCtx L R Δ →
    M Φ (⟨a, g, u⟩ :: R) p q c s → M Φ (⟨b, h, u⟩ :: R) p q c s → M Φ Δ p q c s
  gammaMux : ∀ {Φ L R Δ p q b s}, SplitCtx L R Δ →
    M Φ R p q b s → M Φ R p q b s → M Φ Δ p q b s
  thetaLoop : ∀ {Φ L R Δ p q a b c d s} (fuel : Nat), SplitCtx L R Δ →
    M Φ [⟨a, .lin, s⟩] p (p + d) (.sum a b) s →
    M Φ (⟨b, .lin, s⟩ :: R) (p + fuel * d) q c s → M Φ Δ p q c s
  bridgeCut : ∀ {Φ L R Δ p q i j b g h u s}, SplitCtx L R Δ →
    M Φ (⟨.alg i, g, u⟩ :: ⟨.alg j, h, u⟩ :: R) p q b s → M Φ Δ p q b s
  parkCut : ∀ {Φ Δ p q a b s}, M Φ Δ p q (.coCut a b) s
  fillCut : ∀ {Φ L R A B Δ p q a b c g h s}, SplitCtx L R Δ → SplitCtx A B R →
    M Φ (⟨a, g, s⟩ :: ⟨b, h, s⟩ :: B) p q c s → M Φ Δ p q c s

@[expose] def foldBoxTerm {M : TermMotive Sig} (F : TermAlgebra Sig M)
    {Φ : IntCtx Sig} {Δ : LinCtx Sig} {p q : Nat} {a : Ty Sig} {s : SecrecyLabel} :
    Term Sig Φ Δ p q a s → M Φ Δ p q a s
  | .ret .. => F.ret
  | .letNeed _ _ sp _ k => F.letNeed sp (foldBoxTerm F k)
  | .letPhi sp x k => F.letPhi sp (foldBoxTerm F x) (foldBoxTerm F k)
  | .letPair _ _ _ _ sp _ k => F.letPair sp (foldBoxTerm F k)
  | .shiftCommit _ _ _ _ sp _ k => F.shiftCommit sp (foldBoxTerm F k)
  | .squeezeChallenge _ h _ k => F.squeezeChallenge h (foldBoxTerm F k)
  | .readReg _ _ _ k => F.readReg (foldBoxTerm F k)
  | .readPc _ _ k => F.readPc (foldBoxTerm F k)
  | .memLoad _ _ _ _ sp _ k => F.memLoad sp (foldBoxTerm F k)
  | .memStore _ _ sp st _ _ k => F.memStore sp st (foldBoxTerm F k)
  | .specCapCheck _ _ sp _ k => F.specCapCheck sp (foldBoxTerm F k)
  | .parCommit sp st _ _ _ k => F.parCommit sp st (foldBoxTerm F k)
  | .caseSum _ _ _ _ sp _ l r => F.caseSum sp (foldBoxTerm F l) (foldBoxTerm F r)
  | .gammaMux sp _ yes no => F.gammaMux sp (foldBoxTerm F yes) (foldBoxTerm F no)
  | .thetaLoop n sp _ step k => F.thetaLoop n sp (foldBoxTerm F step) (foldBoxTerm F k)
  | .bridgeCut _ _ _ _ _ _ sp _ k => F.bridgeCut sp (foldBoxTerm F k)
  | .parkCut .. => F.parkCut
  | .fillCut _ _ _ _ sp st _ _ k => F.fillCut sp st (foldBoxTerm F k)

/-- Replacements are indexed by the actual world of every child. A hidden
expression may change shape and value, including in a nested loop body. -/
abbrev PrivateEdit (Sig : AlgSig) :=
  ∀ {Φ Δ a}, Expr Sig Φ Δ a .hid → Expr Sig Φ Δ a .hid

@[expose] def editHidden (f : PrivateEdit Sig) : Algebra Sig where
  expr := fun {_Φ _Δ _a s} => match s with
    | .hid => fun e => f e
    | .pub => fun e => e

/-- The two programs have a common public skeleton after private edits. -/
@[expose] def LowEq (x y : Term Sig Φ Δ p q a s) : Prop :=
  ∃ f g : PrivateEdit Sig, walk (editHidden f) (.refl Φ) x = walk (editHidden g) (.refl Φ) y

theorem lowEq_witness :
    LowEq (Sig := stdAlgSig) (Φ := []) (Δ := []) (a := .word 64) (s := .hid)
      (.ret (Nat.le_refl 0) (.litWord 1#64 .nil))
      (.ret (Nat.le_refl 0) (.litWord 2#64 .nil)) := by
  let f : PrivateEdit stdAlgSig := fun e => match e with
    | .litWord _ u => .litWord 0 u
    | t => t
  exact ⟨f,f,rfl⟩

theorem fold_editHidden {M : TermMotive Sig} (F : TermAlgebra Sig M)
    (f : PrivateEdit Sig) (x : Term Sig Φ Δ p q a s) :
    foldBoxTerm F (walk (editHidden f) (.refl Φ) x) = foldBoxTerm F x := by
  have ht : ∀ {Φ Δ p q a s} (t : Term Sig Φ Δ p q a s), (editHidden f).term t = t :=
    fun _ => rfl
  induction x <;> simp only [walk, foldBoxTerm, PhiRen.lift_refl, *]

theorem foldBoxTerm_noninterference {M : TermMotive Sig} (F : TermAlgebra Sig M)
    {x y : Term Sig Φ Δ p q a s} (h : LowEq x y) :
    foldBoxTerm F x = foldBoxTerm F y := by
  obtain ⟨f,g,e⟩ := h
  rw [← fold_editHidden F f x, e, fold_editHidden]

abbrev NatAlgebra (Sig : AlgSig) := TermAlgebra Sig (fun _ _ _ _ _ _ => Nat)

@[expose] def headFuelAlgebra : NatAlgebra Sig where
  ret := 0
  letNeed := fun _ _ => 0
  letPhi := fun _ _ _ => 0
  letPair := fun _ _ => 0
  shiftCommit := fun _ _ => 0
  squeezeChallenge := fun _ _ => 0
  readReg := fun _ => 0
  readPc := fun _ => 0
  memLoad := fun _ _ => 0
  memStore := fun _ _ _ => 0
  specCapCheck := fun _ _ => 0
  parCommit := fun _ _ _ => 0
  caseSum := fun _ _ _ => 0
  gammaMux := fun _ _ _ => 0
  thetaLoop := fun n _ _ _ => n
  bridgeCut := fun _ _ => 0
  parkCut := 0
  fillCut := fun _ _ _ => 0

/-! ## Phase provenance for contextual substitution

Phases are relative to the caller's initial machine offset. Initial stamps
come from the trusted producer, since bare scalars cannot attest to their
origin. Inside a box the binder itself fixes the stamp. The prefix is a core
derivation ending by the frontier. Its persistent inputs must already exist
*on entry*. A later continuation may extend that context with fresh coins.
In particular the host world need not itself be an early world. -/

/-- The producer stamps each slot when extending the persistent world.
This covers derived inputs as well as raw challenges, at any use label. -/
inductive PhiPhases {Sig : AlgSig} : IntCtx Sig → Type where
  | nil : PhiPhases []
  | cons {a : Ty Sig} {s : SecrecyLabel} {Φ : IntCtx Sig}
      (born : Nat) (tail : PhiPhases Φ) : PhiPhases ((a,s) :: Φ)

@[expose] def PhiPhases.birth {Φ : IntCtx Sig} {a : Ty Sig} {s : SecrecyLabel} :
    PhiPhases Φ → PhiVar Φ a s → Nat
  | .cons n _, .here _ => n
  | .cons _ rest, .there v => rest.birth v

/-- Check all images of the substitution, including hidden uses of public
slots. A renaming carries a lookup law, but no provenance law. -/
@[expose] def PhiPhaseScoped (p : Nat) (born : PhiPhases Ψ) :
    {Φ : IntCtx Sig} → (∀ {a s}, PhiVar Φ a s → PhiVar Ψ a s) → Bool
  | [], _ => true
  | (_, .pub) :: _, f =>
    decide (born.birth (f (.here (sUse := .pub) rfl)) ≤ p) &&
    decide (born.birth (f (.here (sUse := .hid) rfl)) ≤ p) &&
    PhiPhaseScoped p born (fun v => f (.there v))
  | (_, .hid) :: _, f =>
    decide (born.birth (f (.here (sUse := .hid) rfl)) ≤ p) &&
    PhiPhaseScoped p born (fun v => f (.there v))

theorem PhiPhaseScoped.lookup (born : PhiPhases Ψ)
    (f : ∀ {a s}, PhiVar Φ a s → PhiVar Ψ a s)
    (ok : PhiPhaseScoped p born f = true) (v : PhiVar Φ a s) :
    born.birth (f v) ≤ p := by
  induction v with
  | @here _ label use _ h =>
    cases label <;> cases use <;>
      simp only [PhiPhaseScoped, Bool.and_eq_true, decide_eq_true_eq] at ok <;>
      first | exact ok.1.1 | exact ok.1.2 | exact ok.1 | cases h
  | @there hd _ _ _ v ih =>
    obtain ⟨_, label⟩ := hd
    apply ih (fun x => f (.there x))
    cases label <;> simp only [PhiPhaseScoped, Bool.and_eq_true] at ok <;> exact ok.2

/-- Largest relative squeeze phase in the whole syntax, including both
branches and even a dormant loop body. Budget the last possible iteration's
offset conservatively, whether or not the step actually squeezes. -/
@[expose] def squeezeFrontier : NatAlgebra Sig where
  ret := 0
  letNeed := fun _ k => k
  letPhi := fun _ x k => max x k
  letPair := fun _ k => k
  shiftCommit := fun _ k => k
  squeezeChallenge := fun {_ _ _ m _ _ _ _} _ k => max m k
  readReg := id
  readPc := id
  memLoad := fun _ k => k
  memStore := fun _ _ k => k
  specCapCheck := fun _ k => k
  parCommit := fun _ _ k => k
  caseSum := fun _ l r => max l r
  gammaMux := fun _ l r => max l r
  thetaLoop := fun {_ _ _ _ _ _ _ _ _ d _} n _ step k => max (step + (n-1)*d) k
  bridgeCut := fun _ k => k
  parkCut := 0
  fillCut := fun _ _ k => k

@[expose] def checkCausalBox (limit : Nat) (born : PhiPhases Ψ) (ρ : PhiRen Φ Ψ)
    (x : BoxCode Sig Φ Δ p q a s) : Bool :=
  PhiPhaseScoped p born ρ.var && decide (q ≤ limit) &&
    decide (foldBoxTerm squeezeFrontier x.unbox ≤ limit)

@[expose] def BoxCausalAt (limit : Nat) (born : PhiPhases Ψ) (ρ : PhiRen Φ Ψ)
    (x : BoxCode Sig Φ Δ p q a s) : Prop :=
  checkCausalBox limit born ρ x = true

/-- Agreement is only on available bindings of the *host* world. -/
@[expose] def AgreeThrough (limit : Nat) (born : PhiPhases Ψ) (ψ ψ' : PhiEnv Ψ) : Prop :=
  ∀ {a s} (v : PhiVar Ψ a s), born.birth v ≤ limit → lookupPhi ψ v = lookupPhi ψ' v

private theorem PhiPhaseScoped.of_lookup (born : PhiPhases Ψ)
    (f : ∀ {a s}, PhiVar Φ a s → PhiVar Ψ a s)
    (h : ∀ {a s} (v : PhiVar Φ a s), born.birth (f v) ≤ p) :
    PhiPhaseScoped p born f = true := by
  induction Φ with
  | nil => rfl
  | cons head _ ih =>
    obtain ⟨_, label⟩ := head
    cases label <;> simp only [PhiPhaseScoped, Bool.and_eq_true, decide_eq_true_eq]
    · exact ⟨⟨h _, h _⟩, ih (fun x => f (.there x)) (fun v => h (.there v))⟩
    · exact ⟨h _, ih (fun x => f (.there x)) (fun v => h (.there v))⟩

/-- Exposing a squeeze extends the world with the creation phase from
the actual core binder. The lifted substitution may use the new coin
from that phase onward, with all old creation phases unchanged. -/
theorem BoxCausalAt.squeeze_body {limit : Nat} {born : PhiPhases Ψ} {ρ : PhiRen Φ Ψ}
    {i : Sig.Regime} {advance : p < q}
    {codec : { c : ChallengeCodec // c = Sig.challengeCodec i }}
    {body : Term Sig ((.alg i,.pub) :: Φ) Δ q r a s}
    (ok : BoxCausalAt limit born ρ ⟨.squeezeChallenge i advance codec body⟩) :
    q ≤ limit ∧ BoxCausalAt limit (.cons q born) ρ.lift ⟨body⟩ := by
  simp only [BoxCausalAt, checkCausalBox, Bool.and_eq_true, decide_eq_true_eq] at ok ⊢
  have limits : q ≤ limit ∧ foldBoxTerm squeezeFrontier body ≤ limit := Nat.max_le.mp ok.2
  refine ⟨limits.1, ⟨?_, ok.1.2⟩, limits.2⟩
  apply PhiPhaseScoped.of_lookup
  intro _ _ v
  cases v with
  | here => exact Nat.le_refl q
  | there v =>
    exact Nat.le_trans (PhiPhaseScoped.lookup born ρ.var ok.1.1 v) (Nat.le_of_lt advance)

private theorem phiEnv_ext (φ φ' : PhiEnv Φ)
    (h : ∀ {a s} (v : PhiVar Φ a s), lookupPhi φ v = lookupPhi φ' v) :
    φ = φ' := by
  induction φ with
  | nil => cases φ'; rfl
  | @cons ty sec _ x rest ih =>
    cases φ' with
    | cons y tail =>
      have e : x = y := h (.here (SecrecyLabel.le_refl sec))
      exact congr (congrArg PhiEnv.cons e) (ih tail (fun v => h (.there v)))

/-- A checked splice can only pull back values created by its entry
phase. This still holds when the ambient environment contains later coins. -/
theorem delam_no_acausal_foresight {limit : Nat} {born : PhiPhases Ψ} {ρ : PhiRen Φ Ψ}
    {x : BoxCode Sig Φ Δ p q a s} (ok : BoxCausalAt limit born ρ x)
    {ψ ψ' : PhiEnv Ψ} (agree : AgreeThrough limit born ψ ψ') :
    ρ.pull ψ = ρ.pull ψ' := by
  simp only [BoxCausalAt, checkCausalBox, Bool.and_eq_true, decide_eq_true_eq] at ok
  apply phiEnv_ext
  intro _ _ v
  rw [← ρ.lookup, ← ρ.lookup]
  exact agree _ (Nat.le_trans (PhiPhaseScoped.lookup born ρ.var ok.1.1 v)
    (Nat.le_trans (term_phase_mono x.unbox) ok.1.2))

/-- Equality of full executions of the spliced prefix, including traps,
post-state (memory, registers, transcript and cursor) and ordered observations.
The initial machine and linear inputs are shared. Core squeezes derive from
that running transcript, independently of the ambient future assignments. -/
theorem box_eval_prefix_independent_of_future_challenges
    {limit : Nat} {born : PhiPhases Ψ} {ρ : PhiRen Φ Ψ}
    {x : BoxCode Sig Φ Δ p q a s} (ok : BoxCausalAt limit born ρ x)
    {ψ ψ' : PhiEnv Ψ} (agree : AgreeThrough limit born ψ ψ')
    (δ : DeltaEnv Δ) (st : MachineState) :
    evalSem ψ δ st (walk copy ρ x.unbox) = evalSem ψ' δ st (walk copy ρ x.unbox) := by
  rw [walk_sound copy_sound, walk_sound copy_sound, delam_no_acausal_foresight ok agree]

theorem early_hole_rejects_future_squeeze_supply (limit : Nat)
    (born : PhiPhases Ψ) (ρ : PhiRen Φ Ψ) (x : BoxCode Sig Φ Δ p q a s)
    {i : Sig.Regime} {l : SecrecyLabel} (v : PhiVar Φ (.alg i) l)
    (future : p < born.birth (ρ.var v)) :
    checkCausalBox limit born ρ x = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [checkCausalBox, Bool.and_eq_true] at h
  exact Nat.not_le_of_lt future (PhiPhaseScoped.lookup born ρ.var h.1.1 v)

theorem early_hole_rejects_weakened_supply {i : Sig.Regime}
    (x : BoxCode Sig ((.alg i,.pub) :: Φ) Δ p r a s) (born : PhiPhases Φ)
    (later : p < q) (n : Nat) :
    checkCausalBox r (.cons (a := b) (s := s) n (.cons q born)) .wk x = false :=
  early_hole_rejects_future_squeeze_supply _ _ _ x (.here (sUse := .pub) rfl) later

/-- The open prefix commits the old word and squeezes at phase 1.
Weakening past a phase-2 coin is harmless. Selecting that coin as an
input at phase 0 fails admission, even under a further weakening. -/
theorem causal_prefix_witness :
    let Φ : IntCtx stdAlgSig := [(.word 64,.pub)]
    let Ψ : IntCtx stdAlgSig := (.alg .gf2_64,.pub) :: Φ
    let x : BoxCode stdAlgSig Φ [] 0 1 (.alg .gf2_64) .pub :=
      ⟨.shiftCommit .localProver 9 .omega ⟨by decide, by decide⟩ .nil
        (.phiVar (.here (sUse := .pub) rfl) .nil)
        (.squeezeChallenge .gf2_64 (by decide) ⟨.gf2_64,rfl⟩
          (.ret (Nat.le_refl 1) (.phiVar (.here rfl) (.cons rfl .nil))))⟩
    let born : PhiPhases Ψ := .cons 2 (.cons 0 .nil)
    let env : GF2_64 → PhiEnv Ψ := fun c => .cons c (.cons 7#64 .nil)
    let bad : BoxCode stdAlgSig Ψ [] 0 1 (.alg .gf2_64) .pub :=
      ⟨.ret (by decide) (.phiVar (.here rfl) .nil)⟩
    BoxCausalAt 1 born .wk x ∧ AgreeThrough 1 born (env ⟨0⟩) (env ⟨1⟩) ∧
      checkCausalBox 1 (.cons (a := .bool) (s := .pub) 0 born) .wk bad = false := by
  refine ⟨rfl, ?_, rfl⟩
  intro a s v hv
  cases v with
  | here => exact False.elim (Nat.not_succ_le_self 1 hv)
  | there v => rfl

end Aurora.Meta.ContextualDeLaM

end
