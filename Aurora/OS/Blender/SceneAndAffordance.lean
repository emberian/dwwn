module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Std.Data.ExtTreeSet
public import Aurora.Core.ModesAndGrades
public import Aurora.Core.GIDesc
public import Aurora.Core.ABTAndCAM
public import Aurora.Proof.PresSquares
public import Aurora.OS.Soonvar.Projection

public section

namespace Aurora.OS.BlenderGrove

open Aurora.Core
open Aurora.Core.GIDesc
open Aurora.Core.ABT
open Aurora.Proof.PresSquares
open Aurora.OS.Soonvar

/-! ## 1. Four-Layer Homoiconic Workspace Spine -/

/-- Arena handle pairing a collision-resolved `CamArena` slot index with its packed 64-bit summary. -/
structure CamHandle where
  arenaIdx : Nat
  summary  : CamSummary64
  deriving DecidableEq, Repr, Inhabited

@[expose] section

/-- Domain categories cohabiting inside one authoritative `SceneArena`. -/
inductive SceneNodeKind where
  | meshGeometry
  | materialShader
  | proofGoalDag
  | timelineTrack
  | protocolBoard
  deriving DecidableEq, Repr, Inhabited

/-- One typed, capability-partitioned node in the unified scene & proof graph. -/
structure SceneNode where
  nodeId      : Nat
  kind        : SceneNodeKind
  capBank     : Nat
  handle      : CamHandle
  payloadWord : UInt64
  schemaTagId : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Authoritative capability-partitioned scene & proof arena backed by a hash-consed `CamArena`. -/
structure SceneArena where
  cam          : CamArena
  nodes        : Nat → Option SceneNode
  handlesValid : ∀ (nid : Nat) (nd : SceneNode), nodes nid = some nd → nd.handle.arenaIdx < cam.size
  /-- Heterogeneous child sorts by schema tag. Without an override, all
  positions in the CAM operator's valence have the enclosing node's kind. -/
  schemaChildSorts : Nat → Option (List SceneNodeKind) := fun _ => none

end

/-- Lookup a scene node's underlying `ABT` term from `SceneArena.cam` via its validated `CamHandle`. -/
@[expose] def SceneArena.lookupTerm (A : SceneArena) (nid : Nat) : Option ABT :=
  match h : A.nodes nid with
  | none => none
  | some nd => some (A.cam.nodeAt ⟨nd.handle.arenaIdx, A.handlesValid nid nd h⟩)

/-- Embedded `GIDesc` schema descriptor tagging binary workspace snapshots for zero-parser `mmap`. -/
structure EmbeddedSchemaTag (I : Type) where
  version   : Nat
  desc      : GIDesc I
  magicWord : UInt64

/-- A zero-copy upgrade needs matching file magic and a typed, order-preserving
embedding of every field. `Orn₀.keep` checks the dependent field type and grade,
`recur` preserves child indices, and only erased fields can be inserted. -/
@[expose] def EmbeddedSchemaTag.compatibleLayout {I₁ I₂ : Type}
    (tNew : EmbeddedSchemaTag I₁) (tOld : EmbeddedSchemaTag I₂) : Prop :=
  tNew.magicWord = tOld.magicWord ∧
  runtimeWords tNew.desc = runtimeWords tOld.desc ∧
  ∃ e : I₁ → I₂, Nonempty (DescOrn₀ e tNew.desc.branches tOld.desc.branches)

/-- Sample v1 scene-node `GIDesc` carrying a single `uniq` 64-bit payload word. -/
@[expose] def sceneNodeDescV1 : GIDesc PUnit :=
  { branches := [.field .uniq (fun _ => UInt64) (.done (fun _ => PUnit.unit))] }

/-- Sample v2 `Orn₀`-upgraded `GIDesc` attaching a `.zero`-graded proof witness alongside the v1 word. -/
@[expose] def sceneNodeDescV2 : GIDesc PUnit :=
  { branches := [.field .zero (fun _ => Nat)
                  (.field .uniq (fun _ => UInt64) (.done (fun _ => PUnit.unit)))] }

/-- Explicit `DescOrn₀` witness relating `sceneNodeDescV2` to `sceneNodeDescV1`. -/
@[expose] def sceneNodeDescUpgradeOrn :
    DescOrn₀ (fun u : PUnit => u) sceneNodeDescV2.branches sceneNodeDescV1.branches :=
  .cons (.insert (fun _ => Nat) (.keep .uniq (fun _ => UInt64) (.done (fun _ => rfl)))) .nil

/-- **Zero-Copy `Orn₀` Snapshot Upgrade (`embeddedSchema_orn0_zero_copy_upgrade`):**
Any `DescOrn₀` upgrade (adding `.zero`-graded proof/refinement fields or refining index types)
preserves the exact runtime word layout of `EmbeddedSchemaTag`, enabling zero-parser `mmap`
persistence across schema version bumps. -/
theorem embeddedSchema_orn0_zero_copy_upgrade {I₁ I₂ : Type} (e : I₁ → I₂)
    (tNew : EmbeddedSchemaTag I₁) (tOld : EmbeddedSchemaTag I₂)
    (magic : tNew.magicWord = tOld.magicWord)
    (orn : DescOrn₀ e tNew.desc.branches tOld.desc.branches) :
    tNew.compatibleLayout tOld :=
  ⟨magic, orn₀_runtimeWords_invariance orn, e, ⟨orn⟩⟩

/-- Closed non-vacuous witness establishing `EmbeddedSchemaTag.compatibleLayout` for a v1 → v2
`Orn₀` scene-node schema upgrade. -/
theorem embeddedSchemaTag_compatibleLayout_witness :
    ({ version := 2, desc := sceneNodeDescV2, magicWord := 0x4155524F } : EmbeddedSchemaTag PUnit).compatibleLayout
      ({ version := 1, desc := sceneNodeDescV1, magicWord := 0x4155524F } : EmbeddedSchemaTag PUnit) :=
  embeddedSchema_orn0_zero_copy_upgrade (fun u => u)
    { version := 2, desc := sceneNodeDescV2, magicWord := 0x4155524F }
    { version := 1, desc := sceneNodeDescV1, magicWord := 0x4155524F }
    rfl sceneNodeDescUpgradeOrn

/-- An inhabited unit field costs a word but cannot hold an arbitrary UInt64. -/
theorem compatibleLayout_rejects_equal_width_type_change :
    let changed : EmbeddedSchemaTag PUnit :=
      ⟨2, ⟨[.field .uniq (fun _ => Unit) (.done (fun _ => PUnit.unit))]⟩, 0x4155524F⟩
    let original : EmbeddedSchemaTag PUnit := ⟨1, sceneNodeDescV1, 0x4155524F⟩
    runtimeWords changed.desc = runtimeWords original.desc ∧
      ¬ changed.compatibleLayout original := by
  refine ⟨rfl, ?_⟩
  rintro ⟨_, _, e, ⟨orn⟩⟩
  cases orn with
  | cons field _ =>
    have hw := field.words_forget (fun _ => Unit) PUnit.unit ⟨(), PUnit.unit⟩
    simp only [GIBranch.words, show FIPGrade.uniq ≠ .zero from by decide, ↓reduceIte,
      List.map_cons, List.map_nil, GIBranch.RWord.reindex, List.cons.injEq,
      GIBranch.RWord.payload.injEq] at hw
    have heq : UInt64 = Unit := hw.1.2.1
    have hs : Subsingleton UInt64 := heq.symm ▸ (inferInstance : Subsingleton Unit)
    exact (by decide : (0 : UInt64) ≠ 1) (hs.elim _ _)

/-- Canonical reflective address identifying a node and field slot inside the workspace registry. -/
structure ReflectivePath where
  nodeId    : Nat
  fieldSlot : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Lawful get/put optic shared uniformly by inspector widgets, timeline keyframers, and scripts. -/
structure ReflectiveLens (S A : Type) where
  get     : S → A
  put     : S → A → S
  get_put : ∀ (s : S) (a : A), get (put s a) = a
  put_get : ∀ (s : S), put s (get s) = s
  put_put : ∀ (s : S) (a₁ a₂ : A), put (put s a₁) a₂ = put s a₂

/-- Apply a pure transformation through a `ReflectiveLens`. -/
@[expose] def ReflectiveLens.modify {S A : Type} (L : ReflectiveLens S A) (f : A → A) (s : S) : S :=
  L.put s (f (L.get s))

theorem lens_get_put {S A : Type} (L : ReflectiveLens S A) (s : S) (a : A) :
    L.get (L.put s a) = a :=
  L.get_put s a

theorem lens_put_put {S A : Type} (L : ReflectiveLens S A) (s : S) (a₁ a₂ : A) :
    L.put (L.put s a₁) a₂ = L.put s a₂ :=
  L.put_put s a₁ a₂

theorem lens_modify_comp {S A : Type} (L : ReflectiveLens S A) (f g : A → A) (s : S) :
    L.modify g (L.modify f s) = L.modify (fun a => g (f a)) s := by
  unfold ReflectiveLens.modify
  rw [L.get_put, L.put_put]

/-- Concrete `ReflectiveLens` focusing on any `ReflectivePath` inside a keyed workspace field map. -/
@[expose] def workspacePathLens (p : ReflectivePath) :
    ReflectiveLens (ReflectivePath → UInt64) UInt64 where
  get s := s p
  put s a := updateKey s p a
  get_put s a := by
    simp only [updateKey, Aurora.Prelude.updateKey, ↓reduceIte]
  put_get s := by
    funext q
    unfold updateKey Aurora.Prelude.updateKey
    by_cases h : q = p
    · subst h; simp only [↓reduceIte]
    · simp only [h, ↓reduceIte]
  put_put s a₁ a₂ := by
    funext q
    unfold updateKey Aurora.Prelude.updateKey
    by_cases h : q = p
    · subst h; simp only [↓reduceIte]
    · simp only [h, ↓reduceIte]

/-- One cached projection entry in the `EvalDepGraph` / `SupportSheaf`, pairing its recorded
`readKeys` and cached output with the read tree that produced both. -/
structure EvalProjectionEntry (Key Val Out : Type) where
  projId    : Nat
  readKeys  : List Key
  cachedOut : Out
  spec      : Umem.MonotoneRecordedProjection Key Val Out

/-- Copy-on-write evaluation graph separating authoritative `origGraph` from cached viewport/pane
projections (`evalCache`). -/
structure EvalDepGraph (Key Val Out : Type) where
  origGraph : Key → Val
  evalCache : List (EvalProjectionEntry Key Val Out)

/-- Return the exact downstream `SupportSheaf` cone invalidated by mutating `mutatedKey`. -/
@[expose] def dirtyCone {Key Val Out : Type} [DecidableEq Key]
    (g : EvalDepGraph Key Val Out) (mutatedKey : Key) : List Nat :=
  (g.evalCache.filter (fun e => e.readKeys.contains mutatedKey)).map (·.projId)

/-- Refresh both parts of a projection from the same execution. A clean entry
retains its old output and dependency log without evaluating the projection. -/
@[expose] def evalDepGraphStep {Key Val Out : Type} [DecidableEq Key]
    (e : EvalProjectionEntry Key Val Out) (newState : Key → Val) (mutatedKey : Key) :
    EvalProjectionEntry Key Val Out × Nat :=
  if mutatedKey ∈ e.readKeys then
    let (out, keys) := e.spec.evalWithLog newState
    ({ e with cachedOut := out, readKeys := keys }, 1)
  else (e, 0)

/-- After either a cache hit or a recomputation, both the output and read log
agree with a fresh evaluation. The result is a valid input for the next step. -/
theorem evalDepGraph_cow_cache_exact {Key Val Out : Type} [DecidableEq Key]
    (origGraph : Key → Val) (e : EvalProjectionEntry Key Val Out) (k : Key) (newVal : Val)
    (hCache : (e.cachedOut, e.readKeys) = e.spec.evalWithLog origGraph) :
    let fresh := updateKey origGraph k newVal
    let (next, cost) := evalDepGraphStep e fresh k
    (next.cachedOut, next.readKeys) = next.spec.evalWithLog fresh ∧
      cost = (if k ∈ e.readKeys then 1 else 0) := by
  dsimp only [evalDepGraphStep]
  by_cases h : k ∈ e.readKeys
  · simp only [h, ↓reduceIte, and_self]
  · have hKeys := congrArg Prod.snd hCache
    have hFrame := Umem.recordedProjection_frame_invariance e.spec origGraph
      (updateKey origGraph k newVal)
      (agreesOnKeys_update_disjoint origGraph _ k newVal (hKeys ▸ h))
    simp only [h, ↓reduceIte, hCache, hFrame, and_self]

/-- Switching a dependency from key 1 to key 2 must invalidate the *next* write to 2. -/
theorem evalDepGraphStep_refreshes_read_keys :
    let e : EvalProjectionEntry Nat Nat Nat :=
      ⟨7, [0, 1], 10, ⟨.read 0 (fun i => .read i .ret)⟩⟩
    let state : Nat → Nat := fun k => if k == 0 then 2 else 10
    let changed := evalDepGraphStep e state 0
    let next := evalDepGraphStep changed.1 (updateKey state 2 37) 2
    changed.1.readKeys = [0, 2] ∧ next.1.cachedOut = 37 ∧ next.2 = 1 := by
  decide

/-- **Exact `SupportSheaf` Dirty-Cone Characterization (`evalDepGraph_dirty_cone_exact`):**
A projection ID `pid` appears in `dirtyCone g k` iff `g.evalCache` contains an entry with
`projId = pid` whose recorded `readKeys` contain `k`. -/
theorem evalDepGraph_dirty_cone_exact {Key Val Out : Type} [DecidableEq Key]
    (g : EvalDepGraph Key Val Out) (k : Key) (pid : Nat) :
    pid ∈ dirtyCone g k ↔
      ∃ e : EvalProjectionEntry Key Val Out,
        e ∈ g.evalCache ∧ e.projId = pid ∧ k ∈ e.readKeys := by
  unfold dirtyCone
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨e, ⟨heMem, heCont⟩, heId⟩
    exact ⟨e, heMem, heId, List.elem_iff.mp heCont⟩
  · rintro ⟨e, heMem, heId, hkMem⟩
    exact ⟨e, ⟨heMem, List.elem_iff.mpr hkMem⟩, heId⟩

/-! ## 2. Unified `law` / `rule` / `want` Capability-Polled Operator Layer (`GatedAffordance`) -/

/-- The three operator classes unified across interactive UI handles and agent scripts:
- `law`: refusal-only invariant gate (never forges modified state);
- `rule`: stranger-pays transition with explicit worst-case execution cost `wcetCost`;
- `want`: state-only standing goal/lack projection. -/
inductive OperatorKind where
  | law
  | rule (wcetCost : Nat)
  | want
  deriving DecidableEq, Repr, Inhabited

/-- Caller identity — deliberately erased by `invokeAffordance` so humans and agents share the
exact same capability-gated operator boundary. -/
inductive PrincipalRole where
  | humanUser
  | automatedAgent
  deriving DecidableEq, Repr, Inhabited

/-- Capability-polled workspace affordance (`poll` checks authority + state guard; `exec` applies
rule transitions; `isAmendable` flags root recovery/upgrade operators). -/
structure GatedAffordance (S : Type) where
  opId        : Nat
  kind        : OperatorKind
  requiredCap : Nat
  isAmendable : Bool
  poll        : Nat → S → Bool
  exec        : S → Option S

/-- The caller keeps the budget, so an operator cannot replenish its own credit.
Successful rules debit WCET exactly once. Laws and wants can only observe. -/
@[expose] def invokeAffordance {S : Type} (_role : PrincipalRole) (cap : Nat)
    (aff : GatedAffordance S) (s : S) (budget : Nat) : Option (S × Nat) :=
  if cap == aff.requiredCap && aff.poll cap s then
    match aff.kind with
    | .law | .want => some (s, budget)
    | .rule cost =>
      if cost ≤ budget then (aff.exec s).map (fun next => (next, budget - cost))
      else none
  else none

theorem law_can_only_refuse_never_forge_state {S : Type}
    (role : PrincipalRole) (cap : Nat) (aff : GatedAffordance S) (s : S) (budget : Nat)
    (result : S × Nat) (hLaw : aff.kind = .law)
    (hOk : invokeAffordance role cap aff s budget = some result) :
    result = (s, budget) := by
  unfold invokeAffordance at hOk
  rw [hLaw] at hOk
  split at hOk
  · exact (Option.some.inj hOk).symm
  · contradiction

theorem rule_charges_wcet {S : Type}
    (role : PrincipalRole) (cap : Nat) (aff : GatedAffordance S) (s : S) (budget cost : Nat)
    (result : S × Nat) (hRule : aff.kind = .rule cost)
    (hOk : invokeAffordance role cap aff s budget = some result) :
    cost ≤ budget ∧ result.2 + cost = budget ∧ aff.exec s = some result.1 := by
  simp only [invokeAffordance, hRule] at hOk
  split at hOk
  · split at hOk
    · rename_i hEnough
      cases he : aff.exec s with
      | none => rw [he] at hOk; contradiction
      | some x =>
        rw [he] at hOk
        cases hOk
        exact ⟨hEnough, Nat.sub_add_cancel hEnough, rfl⟩
    · contradiction
  · contradiction

theorem human_and_agent_share_identical_operator_gate {S : Type}
    (cap : Nat) (aff : GatedAffordance S) (s : S) (budget : Nat) :
    invokeAffordance .humanUser cap aff s budget =
      invokeAffordance .automatedAgent cap aff s budget := rfl

/-- Metarule preservation predicate: a transition step preserves the pollability of an amendable
root recovery/upgrade affordance `rootAff`. -/
@[expose] def PreservesAmendableRoot {S : Type} (rootAff : GatedAffordance S) (rootCap : Nat)
    (step : S → Option S) : Prop :=
  ∀ s s' : S,
    rootAff.isAmendable = true →
    rootAff.poll rootCap s = true →
    step s = some s' →
    rootAff.poll rootCap s' = true

/-- Recovery resets a nonzero workspace revision under its owner's capability. -/
@[expose] def resetRevision : GatedAffordance Nat where
  opId := 0
  kind := .rule 3
  requiredCap := 1
  isAmendable := true
  poll cap st := cap == 1 && decide (0 < st)
  exec _ := some 0

theorem resetRevision_poll_iff (cap revision : Nat) :
    resetRevision.poll cap revision = true ↔ cap = 1 ∧ 0 < revision := by
  simp only [resetRevision, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]

theorem preservesAmendableRoot_witness :
    PreservesAmendableRoot resetRevision 1 (fun st => some (st + 1)) := by
  intro s s' _ _ hStep
  cases hStep
  exact decide_eq_true (Nat.zero_lt_succ s)

/-- Sequentially execute a list of operator transitions, halting on the first refusal. -/
@[expose] def applyOperatorSeq {S : Type} : List (S → Option S) → S → Option S
  | [], s => some s
  | step :: rest, s =>
    match step s with
    | none => none
    | some s' => applyOperatorSeq rest s'

/-- The recovery budget is reserved independently of ordinary workspace steps.
Poll preservation lifts a rule's local postcondition to every reachable state. -/
theorem amendable_metarule_prevents_lockout {S : Type}
    (rootAff : GatedAffordance S) (rootCap budget w : Nat) (Recovered : S → Prop)
    (hAmend : rootAff.isAmendable = true) (hCap : rootCap = rootAff.requiredCap)
    (hKind : rootAff.kind = .rule w) (hCredit : w ≤ budget)
    (hExec : ∀ s, rootAff.poll rootCap s = true →
      ∃ next, rootAff.exec s = some next ∧ Recovered next)
    (steps : List (S → Option S)) (s₀ sFinal : S)
    (hPoll : rootAff.poll rootCap s₀ = true)
    (hPres : ∀ step ∈ steps, PreservesAmendableRoot rootAff rootCap step)
    (hSeq : applyOperatorSeq steps s₀ = some sFinal) :
    rootAff.poll rootCap sFinal = true ∧
      ∃ s', invokeAffordance .humanUser rootCap rootAff sFinal budget =
          some (s', budget - w) ∧ Recovered s' := by
  have hFinal : rootAff.poll rootCap sFinal = true := by
    induction steps generalizing s₀ with
    | nil => cases hSeq; exact hPoll
    | cons step rest ih =>
      unfold applyOperatorSeq at hSeq
      cases hStep : step s₀ with
      | none => rw [hStep] at hSeq; contradiction
      | some mid =>
        rw [hStep] at hSeq
        exact ih mid (hPres step (.head _) _ _ hAmend hPoll hStep)
          (fun st h => hPres st (.tail _ h)) hSeq
  obtain ⟨s', hStep, hRecovered⟩ := hExec sFinal hFinal
  refine ⟨hFinal, s', ?_, hRecovered⟩
  simp only [invokeAffordance, beq_iff_eq.mpr hCap, hFinal, Bool.and_self,
    ↓reduceIte, hKind, hCredit, hStep, Option.map_some]

/-- Recovery after a nonempty trace changes the final state. Merely switching
the same operator to a law or withholding one budget unit prevents this result. -/
theorem amendable_rule_recovers_after_edit :
    (∃ s', invokeAffordance .humanUser 1 resetRevision 5 4 = some (s', 1) ∧
      s' = 0 ∧ s' ≠ 5) ∧
    invokeAffordance .humanUser 1 { resetRevision with kind := .law } 5 4 ≠ some (0, 1) ∧
    invokeAffordance .humanUser 1 resetRevision 5 2 = none := by
  have h := amendable_metarule_prevents_lockout resetRevision 1 4 3
    (fun s => s = 0 ∧ s ≠ 5) rfl rfl rfl (by decide)
    (fun _ _ => ⟨0, rfl, rfl, by decide⟩) [fun s => some (s + 1)] 4 5 rfl
    (by intro step h; simp only [List.mem_singleton] at h; subst step
        exact preservesAmendableRoot_witness) rfl
  exact ⟨h.2, by decide, rfl⟩

/-! ## 3. `λ_Widget` `FIPGrade.uniq` Zero-Idle-CPU Push Surfaces & `Grove` `SemidirectGsp` -/

/-- Live mutable viewport/pane surface owned at `FIPGrade.uniq` (single-pointer in-place updates). -/
structure WidgetSurface where
  surfaceId     : Nat
  grade         : FIPGrade
  frameRevision : Nat
  pixelChecksum : UInt64
  stepsExecuted : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Incoming push event targeting a specific `WidgetSurface`. -/
structure WidgetEvent where
  targetSurface : Nat
  deltaWord     : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- Push-driven single-event update executing in place strictly on `FIPGrade.uniq` surfaces. -/
@[expose] def applyWidgetEvent (w : WidgetSurface) (ev : WidgetEvent) : WidgetSurface :=
  if w.grade == .uniq && ev.targetSurface == w.surfaceId then
    { w with
      frameRevision := w.frameRevision + 1
      pixelChecksum := w.pixelChecksum ^^^ ev.deltaWord
      stepsExecuted := w.stepsExecuted + 1 }
  else
    w

/-- Matching a unique surface advances exactly one frame and applies the
event delta. Every other combination leaves all fields untouched. -/
theorem applyWidgetEvent_spec (w : WidgetSurface) (ev : WidgetEvent) :
    applyWidgetEvent w ev =
      if w.grade = .uniq ∧ ev.targetSurface = w.surfaceId then
        ⟨w.surfaceId, w.grade, w.frameRevision + 1, w.pixelChecksum ^^^ ev.deltaWord,
          w.stepsExecuted + 1⟩
      else w := by
  simp only [applyWidgetEvent, Bool.and_eq_true, beq_iff_eq]

/-- Process a push `EventStream` diff batch on a `WidgetSurface`. -/
@[expose] def stepWidgetPush (w : WidgetSurface) (events : List WidgetEvent) : WidgetSurface :=
  events.foldl applyWidgetEvent w

/-- **Zero-Idle-CPU Quiescent Stream (`lambdaWidget_zero_idle_steps_on_quiescent_stream`):**
When the incoming `EventStream` diff is empty (`[]`), `stepWidgetPush` performs **`0` steps** and
leaves the surface byte-identical. -/
theorem lambdaWidget_zero_idle_steps_on_quiescent_stream (w : WidgetSurface) :
    stepWidgetPush w [] = w ∧ (stepWidgetPush w []).stepsExecuted = w.stepsExecuted :=
  ⟨rfl, rfl⟩

/-- **`FIPGrade.uniq` Surface Ownership Lock (`lambdaWidget_uniq_surface_closure_locked`):**
Any `FIPGrade.uniq` widget surface triggers the `SkewRig` closure lock under many-shot `.omega`
capture (`omega * uniq = bot`), statically guaranteeing single-pointer in-place frame updates. -/
theorem lambdaWidget_uniq_surface_closure_locked (w : WidgetSurface) (hUniq : w.grade = .uniq) :
    FIPGrade.omega.mul w.grade = .bot := by
  rw [hUniq]
  exact (FIPGrade.closure_lock .omega).mpr (Or.inl rfl)

end Aurora.OS.BlenderGrove

end
