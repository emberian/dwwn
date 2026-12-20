module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Core.GIDesc
public import Aurora.Core.ABTAndCAM
public import Aurora.Core.BunchedUmem
public import Aurora.Core.Syntax
public import Aurora.Core.Polygraph
public import Aurora.Meta.PhiSubst

/-!
# Synthetic phases, persistent snapshots and cost observations

The open and closed components vary in opposite directions in a
phase implication. A decidable phase lets a client glue the components
without supplying an agreement on their overlap.
-/

set_option backward.match.sparseCases false

public section

namespace Aurora.Meta.PolarizedMetatheory

open Aurora.Core
open Aurora.Core.GIDesc
open Aurora.Core.ABT
open Aurora.Core.Umem
open Aurora.Core.Syntax
open Aurora.Core.Polygraph

/-! ## Branch rights and one-shot resumption -/

section
variable {S : AlgSig} {Φ : List (Ty S × SecrecyLabel)} {a b c : Ty S}
  {s : SecrecyLabel} {p q : Nat}

/-- A suspended local expression closes over persistent variables only.
The snapshot view must be persistent and the result must admit contraction. -/
structure SuspendedSnapshot (Φ : List (Ty S × SecrecyLabel)) (a : Ty S) (s : SecrecyLabel) where
  rhs : Expr S Φ [] a s
  rights : BranchRights
  persistent : hasExcl rights.heldView = false
  share : tyAllowsGrade a .omega = true

/-- Strip only exclusive leaves, preserving the requested arms. -/
@[expose] def snapshotCore (v : UmemView) (arms : BitVec 64)
    (rhs : Expr S Φ [] a s) (ok : tyAllowsGrade a .omega = true) :
    SuspendedSnapshot Φ a s :=
  ⟨rhs, ⟨arms, pcmCore v⟩, (pcmCore_eq_self_iff_no_excl _).mp (pcmCore_idem v), ok⟩

/-- A word of any width is shareable. No persistence or grading
witness is required from the client, even for an exclusive input view. -/
@[expose] def mkSuspendedSnapshot_of_pcmCore {w : Nat} (v : UmemView) (arms : BitVec 64)
    (rhs : Expr S Φ [] (.word w) s) : SuspendedSnapshot Φ (.word w) s :=
  snapshotCore v arms rhs rfl

/-- Check arbitrary payloads before producing a multi-shot snapshot.
In particular a pending half-cut can never be captured this way. -/
@[expose] def checkedSnapshot (v : UmemView) (arms : BitVec 64)
    (rhs : Expr S Φ [] a s) : Option (SuspendedSnapshot Φ a s) :=
  if h : tyAllowsGrade a .omega = true then some (snapshotCore v arms rhs h) else none

theorem checkedSnapshot_exact (v : UmemView) (arms : BitVec 64)
    (rhs : Expr S Φ [] a s) :
    (checkedSnapshot v arms rhs).isNone = a.mustBeExact := by
  cases he : a.mustBeExact <;> simp [checkedSnapshot, tyAllowsGrade, he]

theorem checkedSnapshot_payload (v : UmemView) (arms : BitVec 64) (rhs : Expr S Φ [] a s)
    {snap : SuspendedSnapshot Φ a s} (h : checkedSnapshot v arms rhs = some snap) :
    snap.rhs = rhs ∧ snap.rights = ⟨arms, pcmCore v⟩ := by
  unfold checkedSnapshot at h
  split at h <;> cases h
  exact ⟨rfl, rfl⟩

@[expose] def forkSnapshot (snap : SuspendedSnapshot Φ a s) (p : Nat) :
    Term S Φ [] p p (.prod a a) s :=
  .letNeed .omega ⟨by decide, snap.share⟩ .nil snap.rhs
    (.ret (Nat.le_refl p)
      (.pair (.cons (g₁ := .lin) (g₂ := .lin) (by decide) (by decide) .nil)
        (.deltaVar (.here (by decide) (SecrecyLabel.le_refl s) .nil))
        (.deltaVar (.here (by decide) (SecrecyLabel.le_refl s) .nil))))

theorem snapshot_duplicable_of_pcmCore (snap : SuspendedSnapshot Φ a s)
    (φ : PhiEnv Φ) (st : MachineState) (p : Nat) :
    let v := evalExpr φ .nil snap.rhs
    let Δ := snap.rights.heldView
    pcmCore Δ = Δ ∧ viewOp Δ Δ = some Δ ∧ canSnapshotMultiShot snap.rights = true ∧
    a.mustBeExact = false ∧ (evalSem φ .nil st (forkSnapshot snap p)).1 = .ok (v,v) st := by
  intro v Δ
  have h := (pcmCore_eq_self_iff_no_excl Δ).mpr snap.persistent
  have op := viewOp_self_pcmCore Δ
  rw [h] at op
  refine ⟨h, op, (branchRights_snapshot_iff_pcmCore _).mpr h, ?_, rfl⟩
  have hg := snap.share
  cases he : a.mustBeExact with
  | false => rfl
  | true => simp [tyAllowsGrade, he] at hg

theorem forkSnapshot_of_pcmCore {w : Nat} (v : UmemView) (arms : BitVec 64)
    (rhs : Expr S Φ [] (.word w) s) (φ : PhiEnv Φ) (st : MachineState) (p : Nat) :
    let snap := mkSuspendedSnapshot_of_pcmCore v arms rhs
    let x := evalExpr φ .nil rhs
    viewOp v snap.rights.heldView = some v ∧ canSnapshotMultiShot snap.rights = true ∧
      (evalSem φ .nil st (forkSnapshot snap p)).1 = .ok (x, x) st := by
  intro snap x
  have h := snapshot_duplicable_of_pcmCore snap φ st p
  exact ⟨viewOp_self_pcmCore v, h.2.2.1, h.2.2.2.2⟩

end

/-! ## 4. Harper–Sterling / Theocharis–Brady Unified Phase Lattice Across All 5 Aurora Axes -/

/-- Unified 5-axis Harper–Sterling / Theocharis–Brady phase point coordinating Ghost `G` visibility,
`.zero`-field erasure marker `●` (`keepZeroFields`), Controlled-Unfolding allowlist, `@Hid` witness
visibility, and `calf` behavior retention (refining `Aurora.Core.PhaseEnv`). -/
structure UnifiedPhase where
  keepGhostG     : Bool
  keepZeroFields : Bool
  unfoldSet      : Nat → Bool
  publicOnly      : Bool
  behaviorOnly   : Bool

/-- Functorial projection from 5-axis `UnifiedPhase` into `Aurora.Core.PhaseEnv`. -/
@[expose] def UnifiedPhase.toCorePhaseEnv (ph : UnifiedPhase) : PhaseEnv where
  era       := ph.keepZeroFields
  unfoldSet := ph.unfoldSet
  pubView   := ph.publicOnly
  behavOnly := ph.behaviorOnly
/-- Bottom (strictly erased, sealed, unrestricted, cost-visible) phase. -/
@[expose] def botPhase : UnifiedPhase :=
  { keepGhostG     := false
    keepZeroFields := false, unfoldSet := fun _ => false
    publicOnly := false, behaviorOnly := false }

/-- Top (full ghost, proof-relevant, unfolded, public-only, behavioral) phase. -/
@[expose] def topPhase : UnifiedPhase :=
  { keepGhostG     := true
    keepZeroFields := true, unfoldSet := fun _ => true
    publicOnly := true, behaviorOnly := true }

/-- Runtime phase (`behaviorOnly = false`, ghost/zero/sealed/hid hidden). -/
@[expose] def runtimePhase : UnifiedPhase :=
  { keepGhostG     := false
    keepZeroFields := false, unfoldSet := fun _ => false
    publicOnly := true, behaviorOnly := false }

theorem runtime_projection : runtimePhase.toCorePhaseEnv = PhaseEnv.runtime := rfl

/-- Greatest lower bound (`p ⊓ q`) in `UnifiedPhase`. -/
@[expose] def meetPhase (p q : UnifiedPhase) : UnifiedPhase :=
  { keepGhostG     := p.keepGhostG && q.keepGhostG
    keepZeroFields := p.keepZeroFields && q.keepZeroFields
    unfoldSet      := fun s => p.unfoldSet s && q.unfoldSet s
    publicOnly      := p.publicOnly && q.publicOnly
    behaviorOnly   := p.behaviorOnly && q.behaviorOnly }

/-- Least upper bound (`p ⊔ q`) in `UnifiedPhase`. -/
@[expose] def joinPhase (p q : UnifiedPhase) : UnifiedPhase :=
  { keepGhostG     := p.keepGhostG || q.keepGhostG
    keepZeroFields := p.keepZeroFields || q.keepZeroFields
    unfoldSet      := fun s => p.unfoldSet s || q.unfoldSet s
    publicOnly      := p.publicOnly || q.publicOnly
    behaviorOnly   := p.behaviorOnly || q.behaviorOnly }

/-- Pointwise order on the five phase predicates `PhaseLe p q` (`p ≤ q`). -/
@[expose] def PhaseLe (p q : UnifiedPhase) : Prop :=
  (p.keepGhostG = true → q.keepGhostG = true) ∧
  (p.keepZeroFields = true → q.keepZeroFields = true) ∧
  (∀ s : Nat, p.unfoldSet s = true → q.unfoldSet s = true) ∧
  (p.publicOnly = true → q.publicOnly = true) ∧
  (p.behaviorOnly = true → q.behaviorOnly = true)

/-- Closed zero-hypothesis witness establishing `PhaseLe botPhase topPhase` (Gate 4). -/
theorem phaseLe_bot_top_witness : PhaseLe botPhase topPhase :=
  ⟨(fun h => by cases h), (fun h => by cases h), (fun _ h => by cases h),
   (fun h => by cases h), (fun h => by cases h)⟩

theorem phaseLe_refl (p : UnifiedPhase) : PhaseLe p p :=
  ⟨fun h => h, fun h => h, fun _ h => h, fun h => h, fun h => h⟩

theorem phaseLe_trans {p q r : UnifiedPhase} (hpq : PhaseLe p q) (hqr : PhaseLe q r) :
    PhaseLe p r :=
  ⟨fun h => hqr.1 (hpq.1 h),
   fun h => hqr.2.1 (hpq.2.1 h),
   fun s h => hqr.2.2.1 s (hpq.2.2.1 s h),
   fun h => hqr.2.2.2.1 (hpq.2.2.2.1 h),
   fun h => hqr.2.2.2.2 (hpq.2.2.2.2 h)⟩

theorem phaseLe_bot (p : UnifiedPhase) : PhaseLe botPhase p :=
  ⟨(fun h => by cases h), (fun h => by cases h), (fun _ h => by cases h),
   (fun h => by cases h), (fun h => by cases h)⟩

theorem phaseLe_top (p : UnifiedPhase) : PhaseLe p topPhase :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem phaseMeet_comm (p q : UnifiedPhase) : meetPhase p q = meetPhase q p := by
  cases p; cases q
  simp only [meetPhase, Bool.and_comm]

theorem phaseMeet_idem (p : UnifiedPhase) : meetPhase p p = p := by
  cases p
  simp only [meetPhase, Bool.and_self]

theorem phaseJoin_comm (p q : UnifiedPhase) : joinPhase p q = joinPhase q p := by
  cases p; cases q
  simp only [joinPhase, Bool.or_comm]

theorem phaseJoin_idem (p : UnifiedPhase) : joinPhase p p = p := by
  cases p
  simp only [joinPhase, Bool.or_self]

private theorem bool_and_or_absorb (a b : Bool) : (a && (a || b)) = a := by
  cases a <;> cases b <;> rfl

private theorem bool_or_and_absorb (a b : Bool) : (a || (a && b)) = a := by
  cases a <;> cases b <;> rfl

theorem phase_absorption (p q : UnifiedPhase) :
    meetPhase p (joinPhase p q) = p ∧ joinPhase p (meetPhase p q) = p := by
  cases p; cases q
  exact ⟨by simp only [meetPhase, joinPhase, bool_and_or_absorb],
         by simp only [meetPhase, joinPhase, bool_or_and_absorb]⟩

/-- Core phases order predicates by inclusion of their truth sets.
Ghost visibility is a separate refinement of the four core predicates. -/
@[expose] def phaseAnd (p q : PhaseEnv) : PhaseEnv :=
  ⟨p.era && q.era, fun i => p.unfoldSet i && q.unfoldSet i,
    p.pubView && q.pubView, p.behavOnly && q.behavOnly⟩

@[expose] def phaseOr (p q : PhaseEnv) : PhaseEnv :=
  ⟨p.era || q.era, fun i => p.unfoldSet i || q.unfoldSet i,
    p.pubView || q.pubView, p.behavOnly || q.behavOnly⟩

theorem unifiedPhase_toCorePhaseEnv_homomorphism (p q : UnifiedPhase) :
    (meetPhase p q).toCorePhaseEnv = phaseAnd p.toCorePhaseEnv q.toCorePhaseEnv ∧
    (joinPhase p q).toCorePhaseEnv = phaseOr p.toCorePhaseEnv q.toCorePhaseEnv ∧
    (PhaseLe p q → PhaseEnv.Entails q.toCorePhaseEnv p.toCorePhaseEnv ∧
      ∀ prop : PhaseProp, prop.holds p.toCorePhaseEnv = true →
        prop.holds q.toCorePhaseEnv = true) := by
  refine ⟨rfl, rfl, fun h => ?_⟩
  have h' : PhaseEnv.Entails q.toCorePhaseEnv p.toCorePhaseEnv :=
    ⟨h.2.1, h.2.2.1, h.2.2.2⟩
  exact ⟨h', PhaseProp.holds_mono h'⟩

/-- The erasure marker is a proposition, with no token at runtime. -/
@[expose] def ErasedPhase (p : PhaseEnv) : Prop := PhaseProp.erased.holds p = true

theorem erasedPhase_witness : ErasedPhase (PhaseEnv.ghost (fun _ => false)) := rfl

theorem erasedPhase_subsingleton (p : PhaseEnv) (x y : ErasedPhase p) : x = y :=
  Subsingleton.elim x y

universe u v w
structure ErasedModal (P : Prop) (A : Type u) where
  unmark : P → A

@[expose] def mark {P : Prop} {A : Type u} (f : P → A) : ErasedModal P A := ⟨f⟩

@[expose] def liftErased {P : Prop} {A : Type u} (x : A) : ErasedModal P A := mark (fun _ => x)

theorem theocharis_brady_erased_phase_modality (p : PhaseEnv) (A : Type u) :
    (∀ f : ErasedPhase p → A, (mark f).unmark = f) ∧
    (∀ x : ErasedModal (ErasedPhase p) A, mark x.unmark = x) ∧
    (∀ (x : ErasedModal (ErasedPhase p) A) (h : ErasedPhase p),
      liftErased (x.unmark h) = x) := by
  exact ⟨fun _ => rfl, fun _ => rfl, fun ⟨_⟩ _ => rfl⟩

/-- In the phase model, zeroing a context replaces its values by marked
values. Lift an erased term by opening the context at the same marker. -/
@[expose] def zeroTerm {P : Prop} {Γ : Type u} {A : Type v}
    (e : Γ → ErasedModal P A) (γ : ErasedModal P Γ) : ErasedModal P A :=
  mark (fun h => (e (γ.unmark h)).unmark h)

/-- Theocharis–Brady (2605.00655), Theorem 14, in the phase model. Reindexing along the unit and zeroing
are inverse on erased sections, including type-valued sections. -/
theorem zeroing_iso (p : PhaseEnv) (Γ : Type u) (A : Type v) :
    (∀ e : Γ → ErasedModal (ErasedPhase p) A, zeroTerm e ∘ liftErased = e) ∧
    (∀ e : ErasedModal (ErasedPhase p) Γ → ErasedModal (ErasedPhase p) A,
      zeroTerm (e ∘ liftErased) = e) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro e
  funext x
  cases x
  apply congrArg ErasedModal.mk
  funext h
  rfl

/-- Theocharis–Brady (2605.00655), Theorem 27. In the runtime phase an
observation of an erased argument is constant in that argument. -/
theorem erased_runtime_noninterference {A : Type u} {B : Type v}
    (f : ErasedModal (ErasedPhase PhaseEnv.runtime) A → B) (x y : A) :
    f (liftErased x) = f (liftErased y) := by
  apply congrArg f
  apply congrArg ErasedModal.mk
  funext h
  cases h
/-! ### Axis 1: Ghost `G` Isolation (`projectModeFlow` + `AuroraMode.ghost_no_downward_flow`) -/

/-- Functorial mode-flow projection across `UnifiedPhase`:
when `ph.keepGhostG = false`, enforces `AuroraMode.CanFlowRuntime src dst` (blocking all
downward flows from Ghost mode `G` into `L`, `K`, or `M0`); when `ph.keepGhostG = true`,
ghost proof obligations are visible across modes. -/
@[expose] def projectModeFlow (ph : UnifiedPhase) (src dst : AuroraMode) : Bool :=
  if ph.keepGhostG then true else AuroraMode.CanFlowRuntime src dst

theorem projectModeFlow_monotone {p q : UnifiedPhase} (hle : PhaseLe p q)
    (src dst : AuroraMode) (h : projectModeFlow p src dst = true) :
    projectModeFlow q src dst = true := by
  unfold projectModeFlow at h ⊢
  cases hp : p.keepGhostG with
  | true =>
    have hq : q.keepGhostG = true := hle.1 hp
    simp only [hq, ↓reduceIte]
  | false =>
    simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
    cases hq : q.keepGhostG with
    | true => rfl
    | false => exact h

/-- **Axis 1 — Ghost `G` Isolation Under Runtime Phase Restriction:**
For any phase with `ph.keepGhostG = false`, no downward flow exits Ghost mode `.G` to any
executable mode `m ≠ .G`, and transitive chains from `.G` stay trapped in `.G`. -/
theorem phase_ghost_isolation (ph : UnifiedPhase) (hNoGhost : ph.keepGhostG = false) :
    (∀ m : AuroraMode, m ≠ .G → projectModeFlow ph .G m = false) ∧
    (∀ m n : AuroraMode, projectModeFlow ph .G m = true → projectModeFlow ph m n = true → n = .G) := by
  refine ⟨?_, ?_⟩
  · intro m hm
    unfold projectModeFlow
    simp only [hNoGhost, Bool.false_eq_true, ↓reduceIte]
    exact AuroraMode.ghost_no_downward_flow m hm
  · intro m n h1 h2
    unfold projectModeFlow at h1 h2
    simp only [hNoGhost, Bool.false_eq_true, ↓reduceIte] at h1 h2
    exact AuroraMode.ghost_isolated_transitively h1 h2

theorem runtime_ghost_isolation (m : AuroraMode) :
    projectModeFlow runtimePhase .G m = true ↔ m = .G := by
  cases m <;> decide

/-! ### Axis 2: `.zero` Runtime Erasure Preserving `Type`-Valued `CaTT` / `Rewrite3` Proof Relevance -/

/-- Empty 0-word physical base branch (`GIBranch.branchWords = 0`). -/
@[expose] def zeroWordBaseBranch : GIBranch Unit PUnit :=
  .done (fun _ => ())

/-- Ornamented branch carrying a proof-relevant `Type`-valued `Polygraph.Rewrite3` 3-cell at
grade `FIPGrade.zero` (`GIBranch.branchWords = 0`). -/
@[expose] def zeroWordRewrite3Branch : GIBranch Unit PUnit :=
  .field .zero (fun _ => Rewrite3 swapDiagramSpec swapDiagramSpec) (.done (fun _ => ()))

/-- Zero-cost `Orn₀` erasing the `.zero`-graded `Rewrite3` 3-cell directly to the 0-word base branch. -/
@[expose] def zeroWordRewrite3Orn0 :
    Orn₀ (fun u : Unit => u) (fun γ : PUnit => γ) zeroWordRewrite3Branch zeroWordBaseBranch :=
  .insert (fun _ => Rewrite3 swapDiagramSpec swapDiagramSpec) (.done (fun _ => rfl))

/-- Phase restriction on `.zero`-ornamented `Type`-valued 3-cell layers:
- under `ph.keepZeroFields = true`, retains the `Type`-valued 3-cell witness alongside its word trace;
- under `ph.keepZeroFields = false`, forgets the `.zero`-graded 3-cell via `Orn₀.forget`,
  erasing to the exact 0-word physical runtime representation `[]`. -/
@[expose] def projectZeroRewrite3 (ph : UnifiedPhase)
    (l : GIBranch.Interp (fun _ => Unit) zeroWordRewrite3Branch PUnit.unit) :
    Option (Rewrite3 swapDiagramSpec swapDiagramSpec) ×
    List (GIBranch.RWord (fun _ : Unit => Unit)) :=
  if ph.keepZeroFields then
    (some l.1, GIBranch.words zeroWordRewrite3Branch PUnit.unit l)
  else
    (none, GIBranch.words zeroWordBaseBranch PUnit.unit
      (Orn₀.forget (fun _ => Unit) zeroWordRewrite3Orn0 PUnit.unit l))

/-- **Axis 2 — `.zero` Runtime Erasure Preserving `Type`-Valued 3-Cell Proof Relevance
(`phase_zero_erasure_preserves_type_3cell_relevance`):**
1. Exhibits two explicitly distinct `Type`-valued 3-cells `r₁, r₂ : Rewrite3 swapDiagramSpec swapDiagramSpec`
   with provably distinct witness transformers (`r₁.pushWit (true, false) ≠ r₂.pushWit (true, false)`,
   hence `r₁ ≠ r₂` in `Type` — zero `Prop` subsingleton collapse!);
2. In any phase with `ph.keepZeroFields = true`, `projectZeroRewrite3` distinguishes them;
3. In any runtime phase with `ph.keepZeroFields = false`, BOTH erase via `Orn₀.words_forget`
   and `Polygraph.rewrite3_orn0_zero_runtime_words` to the exact same `0`-word physical runtime
   representation `(none, [])` (with `GIBranch.branchWords zeroWordRewrite3Branch = 0`)! -/
theorem phase_zero_erasure_preserves_type_3cell_relevance :
    let r₁ : Rewrite3 swapDiagramSpec swapDiagramSpec := idSwapRewrite3 4
    let r₂ : Rewrite3 swapDiagramSpec swapDiagramSpec := flipSwapRewrite3 4
    let l₁ : GIBranch.Interp (fun _ => Unit) zeroWordRewrite3Branch PUnit.unit := ⟨r₁, PUnit.unit⟩
    let l₂ : GIBranch.Interp (fun _ => Unit) zeroWordRewrite3Branch PUnit.unit := ⟨r₂, PUnit.unit⟩
    r₁.pushWit (true, false) ≠ r₂.pushWit (true, false) ∧
    r₁.pushWit ≠ r₂.pushWit ∧ r₁ ≠ r₂ ∧
    GIBranch.branchWords zeroWordRewrite3Branch = 0 ∧
    GIBranch.branchWords rewrite3GhostBranch = GIBranch.branchWords basePayloadBranch ∧
    (∀ ph : UnifiedPhase, ph.keepZeroFields = true →
      projectZeroRewrite3 ph l₁ ≠ projectZeroRewrite3 ph l₂) ∧
    (∀ ph : UnifiedPhase, ph.keepZeroFields = false →
      projectZeroRewrite3 ph l₁ = projectZeroRewrite3 ph l₂ ∧
      projectZeroRewrite3 ph l₁ = (none, [])) := by
  intro r₁ r₂ l₁ l₂
  have hPushNe : r₁.pushWit (true, false) ≠ r₂.pushWit (true, false) := by decide
  have hNe : r₁ ≠ r₂ := by
    intro hEq
    exact hPushNe (congrFun (congrArg Rewrite3.pushWit hEq) (true, false))
  refine ⟨hPushNe, fun he => hPushNe (congrFun he _), hNe, Orn₀.branchWords_eq zeroWordRewrite3Orn0,
    rewrite3_orn0_zero_runtime_words.1, ?_, ?_⟩
  · intro ph hKeep hProjEq
    unfold projectZeroRewrite3 at hProjEq
    simp only [hKeep, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at hProjEq
    exact hNe hProjEq.1
  · intro ph hErase
    unfold projectZeroRewrite3
    simp only [hErase, Bool.false_eq_true, ↓reduceIte,
      Orn₀.words_forget (fun _ => Unit) zeroWordRewrite3Orn0 PUnit.unit]
    exact ⟨rfl, rfl⟩

/-! ### Axis 3: Controlled Unfolding (`sealSym`) Across `UnifiedPhase` -/

/-- Evaluate an `ABT` term under the Controlled-Unfolding allowlist carried by `ph : UnifiedPhase`. -/
@[expose] def evalABTInPhase (ph : UnifiedPhase) (E : GlobalEnv) (fuel : Nat) (t : ABT) : ABT :=
  evalControlled E ph.unfoldSet fuel t

/-- **Axis 3 — Controlled Unfolding Monotonicity & `sealSym == false` Phase Invariance:**
1. Along `PhaseLe p q`, every sealed symbol unlocked in `p` remains unlocked in `q`;
2. Whenever `(summaryOf t).sealSym = false`, `evalABTInPhase` is completely invariant across ALL
   phases `p q : UnifiedPhase` (lifting `ABT.phase_invariant_of_no_sealSym`). -/
theorem phase_controlled_unfolding_sound
    (E : GlobalEnv) (hEnv : EnvSealConsistent E) (p q : UnifiedPhase) (fuel : Nat) :
    (PhaseLe p q → ∀ sym : SymRef, sym.isSealed = true → p.unfoldSet sym.id = true →
      q.unfoldSet sym.id = true) ∧
    (∀ t : ABT, (summaryOf t).sealSym = false →
      evalABTInPhase p E fuel t = evalABTInPhase q E fuel t) := by
  refine ⟨fun hle sym _ hOpen => hle.2.2.1 sym.id hOpen, ?_⟩
  intro t hNoSeal
  exact phase_invariant_of_no_sealSym E hEnv p.unfoldSet q.unfoldSet fuel t hNoSeal

/-! ### Axis 5: `calf` Cost-vs-Behavior Projection & `letPhi` Monoid Homomorphism -/

/-- The behavior-only phase forgets both cost folds. -/
structure CalfPhaseObs (α : Type) where
  behavior      : StepOutcome α × StepObs
  dynamicWcet   : Option Nat
  staticCircuit : Option CircuitMetrics

@[expose] def projectCalfTerm {Sig : AlgSig}
    {Φ : List (Ty Sig × SecrecyLabel)} {Δ : List (BindEntry Sig)}
    {pIn pOut : Nat} {ty : Ty Sig} {sec : SecrecyLabel}
    (ph : UnifiedPhase) (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState)
    (t : Term Sig Φ Δ pIn pOut ty sec) : CalfPhaseObs ty.denote where
  behavior      := evalSem φ δ st t
  dynamicWcet   := if ph.toCorePhaseEnv.behavOnly then none else some (costDynamicWcet t)
  staticCircuit := if ph.toCorePhaseEnv.behavOnly then none else some (costStaticCircuit t)

private theorem splitCtx_lengths {Sig : AlgSig} :
    {Δ₁ Δ₂ Δ : List (BindEntry Sig)} → SplitCtx Δ₁ Δ₂ Δ →
    Δ₁.length = Δ.length ∧ Δ₂.length = Δ.length
  | _, _, _, .nil => ⟨rfl, rfl⟩
  | _, _, _, .cons _ _ rest => by
    obtain ⟨h1, h2⟩ := splitCtx_lengths rest
    exact ⟨congrArg Nat.succ h1, congrArg Nat.succ h2⟩
termination_by structural _ _ _ sp => sp

theorem behavior_forgets_costs {S : AlgSig} {Φ : List (Ty S × SecrecyLabel)}
    {D : List (BindEntry S)} {p q : Nat} {a : Ty S} {s : SecrecyLabel}
    (φ : PhiEnv Φ) (δ : DeltaEnv D) (st : MachineState) (e : Term S Φ D p q a s) :
    projectCalfTerm { runtimePhase with behaviorOnly := true } φ δ st e =
      ⟨evalSem φ δ st e,none,none⟩ ∧
    projectCalfTerm runtimePhase φ δ st e =
      ⟨evalSem φ δ st e,some (costDynamicWcet e),some (costStaticCircuit e)⟩ :=
  ⟨rfl,rfl⟩

/-- Static composition threads the incoming degree. Forgetting the
degree environment is sound for degree-at-most-one producers. -/
theorem calf_letPhi_cost_homomorphism {Sig : AlgSig}
    {Φ : List (Ty Sig × SecrecyLabel)} {Δ₁ Δ₂ Δ : List (BindEntry Sig)}
    {pIn pMid pOut : Nat} {a b : Ty Sig} {sec : SecrecyLabel}
    (sp : SplitCtx Δ₁ Δ₂ Δ)
    (t₁ : Term Sig Φ Δ₁ pIn pMid a .pub)
    (t₂ : Term Sig ((a, .pub) :: Φ) Δ₂ pMid pOut b sec) :
    costDynamicWcet (.letPhi sp t₁ t₂) = costDynamicWcet t₁ + costDynamicWcet t₂ ∧
    costStaticCircuit (.letPhi sp t₁ t₂) =
      CircuitMetrics.seq (costStaticCircuit t₁)
        (costStaticCircuitEnv (Nat.max 1 (costStaticCircuit t₁).maxDegree :: List.replicate Φ.length 1)
          (List.replicate Δ₂.length 1) t₂) ∧
    ((costStaticCircuit t₁).maxDegree ≤ 1 →
      costStaticCircuit (.letPhi sp t₁ t₂) =
        CircuitMetrics.seq (costStaticCircuit t₁) (costStaticCircuit t₂)) := by
  obtain ⟨hLen1, hLen2⟩ := splitCtx_lengths sp
  refine ⟨rfl, ?_, ?_⟩
  · simp only [costStaticCircuit, costStaticCircuitEnv, hLen1, hLen2]
  · intro hDeg
    have hMax : Nat.max 1 (costStaticCircuit t₁).maxDegree = 1 :=
      Nat.max_eq_left hDeg
    simp only [costStaticCircuit, costStaticCircuitEnv, hLen1, hLen2] at hMax ⊢
    rw [hMax]
    rfl

/-- Dependent form of zeroing. A mixed telescope is interpreted by Γ.
The same marker opens the telescope and the dependent section. -/
@[expose] def zeroSection {P : Prop} {Γ : Type u} {A : Γ → Type v}
    (e : (γ : Γ) → ErasedModal P (A γ)) (env : ErasedModal P Γ) (h : P) :
    A (env.unmark h) := (e (env.unmark h)).unmark h

@[expose] def reindexSection {P : Prop} {Γ : Type u} {A : Γ → Type v}
    (e : (env : ErasedModal P Γ) → (h : P) → A (env.unmark h))
    (γ : Γ) : ErasedModal P (A γ) :=
  mark (fun h => e (liftErased γ) h)

theorem zeroing_dependent_iso (p : PhaseEnv) (Γ : Type u) (A : Γ → Type v) :
    (∀ e : (γ : Γ) → ErasedModal (ErasedPhase p) (A γ),
      reindexSection (A := A) (zeroSection (A := A) e) = e) ∧
    (∀ e : (env : ErasedModal (ErasedPhase p) Γ) → (h : ErasedPhase p) → A (env.unmark h),
      zeroSection (A := A) (reindexSection (A := A) e) = e) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro e
  funext env h
  cases env
  rfl

/-! ## Open and closed phases

Sterling–Harper, Constructions 3.1 and 3.5. The extra point under `P`
is essential for empty carriers. A quotient of `A` alone would leave
`ClosedModal True Empty` empty. -/

structure PhaseIso (A : Type u) (B : Type v) where
  toFun : A → B
  invFun : B → A
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

@[expose] def ClosedModal (P : Prop) (A : Type u) : Type u :=
  Quot (fun _ _ : A ⊕ PLift P => P)

section
variable {P Q R : Prop} {A : Type u} {B : Type v}

@[expose] def etaClosed (a : A) : ClosedModal P A := Quot.mk _ (.inl a)

@[expose] def ClosedModal.point (h : P) : ClosedModal P A := Quot.mk _ (.inr ⟨h⟩)

theorem closedModal_subsingleton (h : P) : Subsingleton (ClosedModal P A) := by
  constructor
  intro x y
  induction x using Quot.ind
  induction y using Quot.ind
  exact Quot.sound h

/-- The ordinary quotient presentation works as soon as there is a
chosen representative for the point. -/
@[expose] def closedModal_quot (P : Prop) (a : A) :
    PhaseIso (ClosedModal P A) (Quot (fun _ _ : A => P)) where
  toFun := Quot.lift (fun x => Quot.mk _ (Sum.elim id (fun _ => a) x))
    (fun _ _ h => Quot.sound h)
  invFun := Quot.lift etaClosed (fun _ _ h => Quot.sound h)
  left_inv := by
    intro x
    induction x using Quot.ind with
    | _ x =>
      cases x with
      | inl => rfl
      | inr h => exact (closedModal_subsingleton h.down).elim _ _
  right_inv := Quot.ind fun _ => rfl

@[expose] def closedModal_of_not (hn : ¬P) : PhaseIso (ClosedModal P A) A where
  toFun := Quot.lift (Sum.elim id (fun h => False.elim (hn h.down)))
    (fun _ _ h => False.elim (hn h))
  invFun := etaClosed
  left_inv := by
    intro x
    induction x using Quot.ind with
    | _ x =>
      cases x with
      | inl => rfl
      | inr h => exact False.elim (hn h.down)
  right_inv := fun _ => rfl

/-- Closed components vary covariantly in both arguments. -/
@[expose] def ClosedModal.transport (i : P → Q) (f : A → B) : ClosedModal P A → ClosedModal Q B :=
  Quot.lift (Sum.elim (etaClosed ∘ f) (fun h => ClosedModal.point (i h.down)))
    (fun _ _ h => (closedModal_subsingleton (i h)).elim _ _)

@[expose] def ClosedModal.map (f : A → B) : ClosedModal P A → ClosedModal P B :=
  ClosedModal.transport id f

theorem ClosedModal.transport_id (x : ClosedModal P A) :
    ClosedModal.transport id id x = x := by
  induction x using Quot.ind with
  | _ x => cases x <;> rfl

theorem ClosedModal.transport_comp {C : Type w} (i : P → Q) (j : Q → R)
    (f : A → B) (g : B → C) (x : ClosedModal P A) :
    ClosedModal.transport j g (ClosedModal.transport i f x) =
      ClosedModal.transport (j ∘ i) (g ∘ f) x := by
  induction x using Quot.ind with
  | _ x => cases x <;> rfl

theorem ClosedModal.map_id (x : ClosedModal P A) : x.map id = x :=
  ClosedModal.transport_id x

theorem ClosedModal.map_comp {C : Type w} (f : A → B) (g : B → C) (x : ClosedModal P A) :
    (x.map f).map g = x.map (g ∘ f) :=
  ClosedModal.transport_comp id id f g x

@[expose] def ErasedModal.restrict (i : P → Q) (x : ErasedModal Q A) : ErasedModal P A :=
  mark (x.unmark ∘ i)

@[expose] def ErasedModal.map (f : A → B) (x : ErasedModal P A) : ErasedModal P B :=
  mark (f ∘ x.unmark)

theorem phase_maps_natural (i : P → Q) (f : A → B)
    (x : ErasedModal Q A) (y : ClosedModal P A) :
    (x.restrict i).map f = (x.map f).restrict i ∧
    ClosedModal.transport i id (y.map f) = (ClosedModal.transport i id y).map f := by
  refine ⟨rfl, ?_⟩
  induction y using Quot.ind with
  | _ y => cases y <;> rfl

/-- Sterling–Harper Lemma 3.6. No decision about the phase is needed. -/
@[expose] def open_closed_orthogonal (P : Prop) (A : Type u) :
    PhaseIso (ErasedModal P (ClosedModal P A)) Unit where
  toFun := fun _ => ()
  invFun := fun _ => mark ClosedModal.point
  left_inv := by
    intro x
    apply congrArg ErasedModal.mk
    funext h
    exact (closedModal_subsingleton h).elim _ _
  right_inv := fun _ => rfl

theorem erasedModal_of_not (hn : ¬P) (x y : ErasedModal P A) : x = y := by
  apply congrArg ErasedModal.mk
  funext h
  exact False.elim (hn h)

/-- The opposite composite contracts at a decidable phase. This
uses excluded middle only for the supplied marker. -/
@[expose] def closed_open_orthogonal (P : Prop) [Decidable P] (A : Type u) :
    PhaseIso (ClosedModal P (ErasedModal P A)) Unit where
  toFun := fun _ => ()
  invFun := fun _ => if h : P then ClosedModal.point h else etaClosed (mark (fun p => (h p).elim))
  left_inv := by
    intro x
    split
    · rename_i h
      exact (closedModal_subsingleton h).elim _ _
    · rename_i hn
      induction x using Quot.ind with
      | _ x =>
        cases x with
        | inl y => exact congrArg etaClosed (erasedModal_of_not hn _ y)
        | inr h => exact False.elim (hn h.down)
  right_inv := fun _ => rfl

/-- Any marker has this orthogonality property classically. The executable
version above asks the caller to supply the decision procedure. -/
theorem closed_open_orthogonal_exists (P : Prop) (A : Type u) :
    Nonempty (PhaseIso (ClosedModal P (ErasedModal P A)) Unit) := by
  classical
  exact ⟨closed_open_orthogonal P A⟩

@[expose] def fracture (a : A) : ErasedModal P A × ClosedModal P A :=
  (liftErased a, etaClosed a)

@[expose] def glue [Decidable P] (x : ErasedModal P A × ClosedModal P A) : A :=
  if h : P then x.1.unmark h else (closedModal_of_not h).toFun x.2

/-- With a decidable phase the overlap is terminal. The two
projections therefore reconstruct their source by a product. -/
@[expose] def phase_fracture (P : Prop) [Decidable P] (A : Type u) :
    PhaseIso A (ErasedModal P A × ClosedModal P A) where
  toFun := fracture
  invFun := glue
  left_inv := by
    intro a
    unfold glue
    split <;> rfl
  right_inv := by
    rintro ⟨x, y⟩
    unfold glue
    split
    · rename_i h
      exact Prod.ext rfl ((closedModal_subsingleton h).elim _ _)
    · rename_i hn
      exact Prod.ext (erasedModal_of_not hn _ _) ((closedModal_of_not hn).left_inv y)

theorem fracture_natural (P : Prop) (f : A → B) (a : A) :
    fracture (P := P) (f a) =
      ((fracture (P := P) a).1.map f, (fracture (P := P) a).2.map f) := rfl

/-- Reconstruct after changing both components, or change the reconstructed
payload. These two paths agree even for unrelated input components. -/
theorem glue_natural [Decidable P] (f : A → B)
    (x : ErasedModal P A × ClosedModal P A) :
    (phase_fracture P B).invFun (x.1.map f, x.2.map f) = f ((phase_fracture P A).invFun x) := by
  let e := phase_fracture P A
  have h : fracture (P := P) (e.invFun x) = x := e.right_inv x
  have k := fracture_natural P f (e.invFun x)
  rw [h] at k
  rw [← k]
  exact (phase_fracture P B).left_inv _

theorem erased_restrict_comp (i : P → Q) (j : Q → R) (x : ErasedModal R A) :
    (x.restrict j).restrict i = x.restrict (j ∘ i) := rfl

theorem phase_restrict_maps {p q : UnifiedPhase} (h : PhaseLe p q)
    (m : PhaseProp) (f : A → B)
    (x : ErasedModal (m.holds q.toCorePhaseEnv = true) A)
    (y : ClosedModal (m.holds p.toCorePhaseEnv = true) A) :
    let i := ((unifiedPhase_toCorePhaseEnv_homomorphism p q).2.2 h).2 m
    (x.restrict i).map f = (x.map f).restrict i ∧
    ClosedModal.transport i id (y.map f) = (ClosedModal.transport i id y).map f :=
  phase_maps_natural (((unifiedPhase_toCorePhaseEnv_homomorphism p q).2.2 h).2 m) f x y

end

/-! ## Reindexing observations -/

section

variable {α : Type} {p q r : UnifiedPhase}

/-- Moving to behavior-only observations discards both cost folds.
No restriction can recover information that was already lost. -/
@[expose] def CalfPhaseObs.restrict (q : UnifiedPhase) (o : CalfPhaseObs α) :
    CalfPhaseObs α :=
  if q.behaviorOnly then ⟨o.behavior, none, none⟩ else o

theorem CalfPhaseObs.restrict_comp (h : PhaseLe p q) (o : CalfPhaseObs α) :
    (o.restrict p).restrict q = o.restrict q := by
  cases hp : p.behaviorOnly with
  | false => simp only [restrict, hp, Bool.false_eq_true, ↓reduceIte]
  | true => simp only [restrict, hp, h.2.2.2.2 hp, ↓reduceIte]

/-- Observable part of a closed datum at a decidable phase. -/
@[expose] def ClosedModal.visible {P : Prop} [Decidable P] (x : ClosedModal P α) : Option α :=
  if h : P then none else some ((closedModal_of_not h).toFun x)

theorem ClosedModal.visible_unit (b : Bool) (x : α) :
    (etaClosed (P := b = true) x).visible = if b then none else some x := by
  cases b <;> rfl

theorem ClosedModal.visible_transport (hpq : PhaseLe p q)
    (x : ClosedModal (p.behaviorOnly = true) α) :
    (ClosedModal.transport hpq.2.2.2.2 id x).visible =
      if q.behaviorOnly then none else x.visible := by
  induction x using Quot.ind with
  | _ x =>
    cases x with
    | inl a =>
      change (etaClosed (P := q.behaviorOnly = true) a).visible =
        if q.behaviorOnly then none else (etaClosed (P := p.behaviorOnly = true) a).visible
      rw [visible_unit, visible_unit]
      cases hp : p.behaviorOnly with
      | false => rfl
      | true => rw [hpq.2.2.2.2 hp]; rfl
    | inr h =>
      simp only [visible, hpq.2.2.2.2 h.down, ↓reduceDIte, ↓reduceIte]

end

section
variable {S : AlgSig} {Φ Ψ : List (Ty S × SecrecyLabel)}
  {D T : List (BindEntry S)} {a : Ty S} {s : SecrecyLabel} {i j : Nat}
  {p q : UnifiedPhase}

/-- A phase observation retains the outcome and trace. Its cost fields
are exactly the visible parts of the two closed components. -/
theorem projectCalfTerm_closed (p : UnifiedPhase) (φ : PhiEnv Φ)
    (δ : DeltaEnv D) (st : MachineState) (t : Term S Φ D i j a s) :
    projectCalfTerm p φ δ st t =
      ⟨evalSem φ δ st t,
        (etaClosed (P := p.behaviorOnly = true) (costDynamicWcet t)).visible,
        (etaClosed (P := p.behaviorOnly = true) (costStaticCircuit t)).visible⟩ := by
  rw [ClosedModal.visible_unit, ClosedModal.visible_unit]
  rfl

theorem projectCalfTerm_restrict (h : PhaseLe p q) (φ : PhiEnv Φ)
    (δ : DeltaEnv D) (st : MachineState) (t : Term S Φ D i j a s) :
    (projectCalfTerm p φ δ st t).restrict q = projectCalfTerm q φ δ st t := by
  cases hp : p.behaviorOnly with
  | true =>
    simp only [CalfPhaseObs.restrict, projectCalfTerm, UnifiedPhase.toCorePhaseEnv,
      h.2.2.2.2 hp, ↓reduceIte]
  | false =>
    cases hq : q.behaviorOnly <;>
      simp only [CalfPhaseObs.restrict, projectCalfTerm, UnifiedPhase.toCorePhaseEnv,
        hp, hq, Bool.false_eq_true, ↓reduceIte]

open Aurora.Meta.ContextualDeLaM

private theorem degree_subCtxVar (sub : SubCtx D T) (δ : List Nat) (v : DeltaVar D a s) :
    deltaVarDeg δ (subCtxDeltaVar sub v) = deltaVarDeg δ v := by
  induction v generalizing T δ with
  | here => cases sub; cases δ <;> rfl
  | there h v ih =>
    cases sub
    cases δ with
    | nil => rfl
    | cons => exact ih _ _

theorem degree_subCtxExpr (sub : SubCtx D T) (φ δ : List Nat) (e : Expr S Φ D a s) :
    exprDegreeEnv φ δ (subCtxExpr sub e) = exprDegreeEnv φ δ e := by
  induction e generalizing T with
  | algBin op => cases op <;> rfl
  | _ => simp only [subCtxExpr, exprDegreeEnv, degree_subCtxVar, *]

/-- A persistent expression acquires no degree from the threaded
linear context. Every split of the empty context is empty. -/
theorem degree_frameExpr_nil (T : List (BindEntry S)) (φ δ : List Nat)
    (e : Expr S Φ [] a s) :
    exprDegreeEnv φ δ (frameExpr T e) = exprDegreeEnv φ [] e := by
  generalize h : ([] : List (BindEntry S)) = D' at e
  induction e with
  | deltaVar v => cases h; cases v
  | algBin op sp _ _ ih₁ ih₂ =>
    cases h; cases sp
    cases op <;> simp only [frameExpr, exprDegreeEnv, ih₁ rfl, ih₂ rfl]
  | bvBin _ sp _ _ ih₁ ih₂ | bvUlt sp _ _ ih₁ ih₂ | pair sp _ _ ih₁ ih₂
  | virtAdd sp _ _ ih₁ ih₂ | virtMul sp _ _ ih₁ ih₂ =>
    cases h; cases sp
    simp only [frameExpr, exprDegreeEnv, ih₁ rfl, ih₂ rfl]
  | _ => simp only [frameExpr, exprDegreeEnv, *]

theorem degree_frame_unused (u : UnusedCtx D) (φ δ : List Nat) (e : Expr S Φ [] a s) :
    exprDegreeEnv φ δ (frameUnusedDeltaExpr u e) = exprDegreeEnv φ [] e :=
  (degree_subCtxExpr (frameSub u []) φ δ (frameExpr D e)).trans (degree_frameExpr_nil D φ δ e)

/-- The degree interpretation of the persistent substitution. Unlike evaluation,
this can detect a constant replacement or a repeated multiplication. -/
@[expose] def substDegrees (ψ : List Nat) : {Φ : List (Ty S × SecrecyLabel)} →
    PhiSubstEnv S Ψ Φ → List Nat
  | _, .nil => []
  | _, .cons e rest => exprDegreeEnv ψ [] e :: substDegrees ψ rest
termination_by structural _ env => env

theorem degree_lookup (ψ : List Nat) (env : PhiSubstEnv S Ψ Φ) (v : PhiVar Φ a s) :
    exprDegreeEnv ψ [] (lookupPhiSubst env a s v) = phiVarDeg (substDegrees ψ env) v := by
  induction v with
  | here => cases env; rfl
  | there v ih => cases env; exact ih _

@[expose] def substDegreeRel : DegreeRel (PhiStep (S := S) PhiSub)
  | _, _, _, _, .mk σ, φ, δ, ψ, ε =>
    δ = ε ∧ ∀ {b t} (v : PhiVar _ b t), exprDegreeEnv ψ [] (σ b t v) = phiVarDeg φ v

theorem substDegreeSound : DegreeSound (substPhiAction (S := S)) substDegreeRel where
  phi := by
    intro Φ D Ψ T r φ δ ψ ε hr a s v u
    cases r with
    | mk σ => exact (degree_frame_unused u ψ ε (σ a s v)).trans (hr.2 v)
  delta := by
    intro Φ D Ψ T r φ δ ψ ε hr a s v
    cases r
    exact congrArg (fun d => deltaVarDeg d v) hr.1.symm
  split := by
    intro Φ D Ψ T r φ δ ψ ε hr L K sp
    cases r
    exact ⟨hr, hr⟩
  bindPhi := by
    intro Φ D Ψ T r φ δ ψ ε hr a s d
    cases r with
    | mk σ =>
      refine ⟨hr.1, ?_⟩
      intro b t v
      cases v with
      | here => rfl
      | there v => exact (weakenPhiExpr_degree (ty0 := a) (sec0 := s) d ψ [] (σ b t v)).trans (hr.2 v)
  bindDelta := by
    intro Φ D Ψ T r φ δ ψ ε hr e x
    cases r
    exact ⟨congrArg (List.cons x) hr.1, hr.2⟩
  reset := by
    intro Φ D Ψ T r φ δ ψ ε hr
    cases r
    exact ⟨rfl, hr.2⟩

theorem substPhiTerm_dynamic (σ : PhiSub Φ Ψ) (t : Term S Φ D i j a s) :
    costDynamicWcet (substPhiTerm σ t) = costDynamicWcet t :=
  substPhiAction.dynamic (.mk σ) t

theorem substPhiTerm_static (ψ δ : List Nat) (env : PhiSubstEnv S Ψ Φ)
    (t : Term S Φ D i j a s) :
    costStaticCircuitEnv ψ δ (substPhiTerm (lookupPhiSubst env) t) =
      costStaticCircuitEnv (substDegrees ψ env) δ t := by
  exact substDegreeSound.static (r := PhiStep.mk (Op := PhiSub) (lookupPhiSubst env))
    (φ := substDegrees ψ env) (δ := δ) (ψ := ψ) (ε := δ) (by exact ⟨rfl, degree_lookup ψ env⟩) t

/-- Restricting the substituted term to a later phase agrees with
evaluating the original term in the reindexed value and degree environments.
Only the persistent degrees change. Linear slots keep their input degrees. -/
theorem projectCalfTerm_substPhiTerm (h : PhaseLe p q) (env : PhiSubstEnv S Ψ Φ)
    (ψ : PhiEnv Ψ) (δ : DeltaEnv D) (st : MachineState) (t : Term S Φ D i j a s) :
    (projectCalfTerm p ψ δ st (substPhiTerm (lookupPhiSubst env) t)).restrict q =
      ⟨evalSem (evalSubstEnv ψ (lookupPhiSubst env)) δ st t,
       (etaClosed (P := q.behaviorOnly = true) (costDynamicWcet t)).visible,
       (etaClosed (P := q.behaviorOnly = true) (costStaticCircuitEnv
          (substDegrees (List.replicate Ψ.length 1) env) (List.replicate D.length 1) t)).visible⟩ := by
  rw [projectCalfTerm_restrict h, projectCalfTerm_closed, substPhiTerm_evalSem,
    substPhiTerm_dynamic, costStaticCircuit, substPhiTerm_static]

theorem projectCalfTerm_subst_unit_degree (h : PhaseLe p q) (env : PhiSubstEnv S Ψ Φ)
    (hd : substDegrees (List.replicate Ψ.length 1) env = List.replicate Φ.length 1)
    (ψ : PhiEnv Ψ) (δ : DeltaEnv D) (st : MachineState) (t : Term S Φ D i j a s) :
    (projectCalfTerm p ψ δ st (substPhiTerm (lookupPhiSubst env) t)).restrict q =
      projectCalfTerm q (evalSubstEnv ψ (lookupPhiSubst env)) δ st t := by
  rw [projectCalfTerm_substPhiTerm h, projectCalfTerm_closed, hd]
  rfl

/-- At the behavior-only endpoint, even a degree-changing substitution
can only affect the initial environment. -/
theorem projectCalfTerm_behavior_subst (env : PhiSubstEnv S Ψ Φ)
    (ψ : PhiEnv Ψ) (δ : DeltaEnv D) (st : MachineState) (t : Term S Φ D i j a s) :
    let z := (projectCalfTerm runtimePhase ψ δ st
      (substPhiTerm (lookupPhiSubst env) t)).restrict topPhase
    z.behavior = evalSem (evalSubstEnv ψ (lookupPhiSubst env)) δ st t ∧
      z.dynamicWcet = none ∧ z.staticCircuit = none := by
  intro z
  unfold z
  rw [projectCalfTerm_substPhiTerm (phaseLe_top runtimePhase)]
  exact ⟨rfl, rfl, rfl⟩

/-- Replacing a degree-one input by a literal drops the output degree.
The dynamic bound is unaffected, so the two cost squares must differ. -/
theorem substPhiTerm_degree_change :
    let t : Term stdAlgSig [(.word 32, .pub)] [] 0 0 (.word 32) .pub :=
      .ret (Nat.le_refl _) (.phiVar (.here rfl) .nil)
    let env : PhiSubstEnv stdAlgSig [] [(.word 32, .pub)] :=
      .cons (.litWord 0#32 .nil) .nil
    let u := substPhiTerm (lookupPhiSubst env) t
    (costStaticCircuit t).maxDegree = 1 ∧ (costStaticCircuit u).maxDegree = 0 ∧
      costDynamicWcet u = costDynamicWcet t := by
  intro t env u
  refine ⟨rfl, ?_, substPhiTerm_dynamic _ _⟩
  unfold u costStaticCircuit
  rw [substPhiTerm_static]
  rfl

end

end Aurora.Meta.PolarizedMetatheory
