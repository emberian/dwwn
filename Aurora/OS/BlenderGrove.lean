module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Core.GIDesc
public import Aurora.Core.ABTAndCAM
public import Aurora.Proof.PresSquares
public import Aurora.OS.SoonvarAndMembrane

/-!
# `Aurora.OS.BlenderGrove` — Homoiconic Scene Arena, Reflective Lenses, `SupportSheaf`, & `SemidirectGsp`

Mechanizes the four-layer capability-partitioned multiplayer workspace, unified operator layer,
push-driven `λ_Widget` surfaces, and `Grove` commutative structure editing:

1. **Four-Layer Homoiconic Workspace Spine**:
   - Canonical capability-partitioned `SceneArena` over `CamHandle` (unifying 3D geometry/material
     nodes, proof-goal DAGs, timeline tracks, and protocol boards);
   - `EmbeddedSchemaTag` schema-tagged binary snapshot compatibility proving
     `embeddedSchema_orn0_zero_copy_upgrade` via `Aurora.Core.GIDesc.orn₀_runtimeWords_invariance`;
   - Uniform `ReflectivePath` / `ReflectiveLens` registry proving `lens_get_put` and `lens_put_put`;
   - Recorded-read CoW `EvalDepGraph` / `SupportSheaf` proving `evalDepGraph_cow_cache_exact`
     and `evalDepGraph_dirty_cone_exact`.

2. **Unified `law` / `rule` / `want` Capability-Polled Operator Layer (`GatedAffordance`)**:
   Proves `law_can_only_refuse_never_forge_state`, `human_and_agent_share_identical_operator_gate`,
   and `amendable_metarule_prevents_lockout` (guarded by `PreservesAmendableRoot`).

3. **`λ_Widget` `FIPGrade.uniq` Zero-Idle-CPU Push Surfaces & `Grove` `SemidirectGsp` CRDT**:
   Proves `lambdaWidget_zero_idle_steps_on_quiescent_stream`, `lambdaWidget_uniq_surface_closure_locked`,
   `grove_preserves_conflicting_branches`, `semidirectGsp_merge_comm`, `semidirectGsp_merge_assoc`,
   `semidirectGsp_merge_idem`, and `revoked_grant_edits_annihilated_on_convergence`.
-/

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

/-- Binary layout compatibility between two embedded schema tags: identical per-constructor physical
runtime word widths. -/
@[expose] def EmbeddedSchemaTag.compatibleLayout {I₁ I₂ : Type}
    (tNew : EmbeddedSchemaTag I₁) (tOld : EmbeddedSchemaTag I₂) : Prop :=
  runtimeWords tNew.desc = runtimeWords tOld.desc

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
    (orn : DescOrn₀ e tNew.desc.branches tOld.desc.branches) :
    tNew.compatibleLayout tOld :=
  orn₀_runtimeWords_invariance orn

/-- Closed non-vacuous witness establishing `EmbeddedSchemaTag.compatibleLayout` for a v1 → v2
`Orn₀` scene-node schema upgrade. -/
theorem embeddedSchemaTag_compatibleLayout_witness :
    ({ version := 2, desc := sceneNodeDescV2, magicWord := 0x4155524F } : EmbeddedSchemaTag PUnit).compatibleLayout
      ({ version := 1, desc := sceneNodeDescV1, magicWord := 0x4155524F } : EmbeddedSchemaTag PUnit) :=
  embeddedSchema_orn0_zero_copy_upgrade (fun u => u)
    { version := 2, desc := sceneNodeDescV2, magicWord := 0x4155524F }
    { version := 1, desc := sceneNodeDescV1, magicWord := 0x4155524F }
    sceneNodeDescUpgradeOrn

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
    simp only [updateKey, ↓reduceIte]
  put_get s := by
    funext q
    unfold updateKey
    by_cases h : q = p
    · subst h; simp only [↓reduceIte]
    · simp only [h, ↓reduceIte]
  put_put s a₁ a₂ := by
    funext q
    unfold updateKey
    by_cases h : q = p
    · subst h; simp only [↓reduceIte]
    · simp only [h, ↓reduceIte]

/-- One cached projection entry in the `EvalDepGraph` / `SupportSheaf`, pairing its recorded
`readKeys` and cached output with its authoritative `RecordedProjection`. -/
structure EvalProjectionEntry (Key Val Out : Type) where
  projId    : Nat
  readKeys  : List Key
  cachedOut : Out
  spec      : RecordedProjection Key Val Out

/-- Copy-on-write evaluation graph separating authoritative `origGraph` from cached viewport/pane
projections (`evalCache`). -/
structure EvalDepGraph (Key Val Out : Type) where
  origGraph : Key → Val
  evalCache : List (EvalProjectionEntry Key Val Out)

/-- Return the exact downstream `SupportSheaf` cone invalidated by mutating `mutatedKey`. -/
@[expose] def dirtyCone {Key Val Out : Type} [DecidableEq Key]
    (g : EvalDepGraph Key Val Out) (mutatedKey : Key) : List Nat :=
  (g.evalCache.filter (fun e => e.readKeys.contains mutatedKey)).map (·.projId)

/-- Re-evaluate one projection entry after mutating `mutatedKey`, returning `(output, recomputeCost)`:
reuses `e.cachedOut` at cost `0` whenever `mutatedKey ∉ e.readKeys`, and recomputes at cost `1`
only if `mutatedKey` lies in `e.readKeys`. -/
@[expose] def evalDepGraphStep {Key Val Out : Type} [DecidableEq Key]
    (e : EvalProjectionEntry Key Val Out) (newState : Key → Val) (mutatedKey : Key) : Out × Nat :=
  if e.readKeys.contains mutatedKey then
    ((e.spec.eval newState).1, 1)
  else
    (e.cachedOut, 0)

/-- **Recorded-Read CoW Cache Exactness (`evalDepGraph_cow_cache_exact`):**
When `e` holds an up-to-date snapshot of `origGraph`, mutating any key `k ∉ e.readKeys` reuses
`e.cachedOut` with **`0` recomputation** and **exact semantic agreement** with fresh evaluation on
`updateKey origGraph k newVal`. -/
theorem evalDepGraph_cow_cache_exact {Key Val Out : Type} [DecidableEq Key]
    (origGraph : Key → Val) (e : EvalProjectionEntry Key Val Out)
    (k : Key) (newVal : Val)
    (hCache : e.cachedOut = (e.spec.eval origGraph).1)
    (hReads : e.readKeys = (e.spec.eval origGraph).2)
    (hDisj : k ∉ e.readKeys) :
    evalDepGraphStep e (updateKey origGraph k newVal) k =
      ((e.spec.eval (updateKey origGraph k newVal)).1, 0) := by
  have hNotContains : e.readKeys.contains k = false := by
    cases hC : e.readKeys.contains k with
    | false => rfl
    | true =>
      exact absurd (List.elem_iff.mp hC) hDisj
  have hFrame := recordedProjection_frame_invariant e.spec origGraph k newVal (hReads ▸ hDisj)
  unfold evalDepGraphStep
  rw [hNotContains]
  simp only [Bool.false_eq_true, ↓reduceIte, hCache, hFrame]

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

/-- Uniform operator dispatch shared identically by human UI gestures and LLM/tactic scripts.
A `.law` or `.want` affordance can only accept the existing state unchanged or refuse (`none`);
only `.rule` invokes `exec`. -/
@[expose] def invokeAffordance {S : Type} (_role : PrincipalRole) (cap : Nat)
    (aff : GatedAffordance S) (s : S) : Option S :=
  if (cap == aff.requiredCap) && aff.poll cap s then
    match aff.kind with
    | .law    => some s
    | .want   => some s
    | .rule _ => aff.exec s
  else
    none

/-- **Refusal-Only Law Invariant (`law_can_only_refuse_never_forge_state`):**
A `.law` affordance can refuse (`none`) or pass the state unchanged (`some s`), and can NEVER
forge a modified state `s' ≠ s`. -/
theorem law_can_only_refuse_never_forge_state {S : Type}
    (role : PrincipalRole) (cap : Nat) (aff : GatedAffordance S) (s s' : S)
    (hLaw : aff.kind = .law)
    (hOk : invokeAffordance role cap aff s = some s') :
    s' = s := by
  unfold invokeAffordance at hOk
  cases hCond : ((cap == aff.requiredCap) && aff.poll cap s) with
  | false =>
    rw [hCond] at hOk
    simp only [Bool.false_eq_true, ↓reduceIte] at hOk
    cases hOk
  | true =>
    rw [hCond, hLaw] at hOk
    simp only [↓reduceIte, Option.some.injEq] at hOk
    exact hOk.symm

/-- **Identical Human & Agent Gate (`human_and_agent_share_identical_operator_gate`):**
Human UI gestures and automated agent scripts obey the exact same capability and poll gate. -/
theorem human_and_agent_share_identical_operator_gate {S : Type}
    (cap : Nat) (aff : GatedAffordance S) (s : S) :
    invokeAffordance .humanUser cap aff s = invokeAffordance .automatedAgent cap aff s :=
  rfl

/-- Metarule preservation predicate: a transition step preserves the pollability of an amendable
root recovery/upgrade affordance `rootAff`. -/
@[expose] def PreservesAmendableRoot {S : Type} (rootAff : GatedAffordance S) (rootCap : Nat)
    (step : S → Option S) : Prop :=
  ∀ s s' : S,
    rootAff.isAmendable = true →
    rootAff.poll rootCap s = true →
    step s = some s' →
    rootAff.poll rootCap s' = true

/-- Closed non-vacuous witness establishing `PreservesAmendableRoot`. -/
theorem preservesAmendableRoot_witness :
    PreservesAmendableRoot
      { opId := 0
        kind := .law
        requiredCap := 1
        isAmendable := true
        poll := fun cap st => (cap == 1) && decide (0 < st)
        exec := fun st => some st }
      1
      (fun st : Nat => some (st + 1)) := by
  intro s s' _ hPoll hStep
  injection hStep with hEq
  subst hEq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hPoll ⊢
  exact ⟨trivial, Nat.zero_lt_succ s⟩

/-- Sequentially execute a list of operator transitions, halting on the first refusal. -/
@[expose] def applyOperatorSeq {S : Type} : List (S → Option S) → S → Option S
  | [], s => some s
  | step :: rest, s =>
    match step s with
    | none => none
    | some s' => applyOperatorSeq rest s'

/-- **Amendable Metarule Anti-Lockout (`amendable_metarule_prevents_lockout`):**
Any sequence of operator steps preserving `rootAff` never drives the workspace into a deadlocked
state where the amendable root recovery/upgrade affordance becomes unpollable or uncallable. -/
theorem amendable_metarule_prevents_lockout {S : Type}
    (rootAff : GatedAffordance S) (rootCap : Nat)
    (hAmend : rootAff.isAmendable = true)
    (hCap : rootCap = rootAff.requiredCap)
    (hKind : rootAff.kind = .law) :
    (steps : List (S → Option S)) →
    (s₀ sFinal : S) →
    rootAff.poll rootCap s₀ = true →
    (∀ step : S → Option S, step ∈ steps → PreservesAmendableRoot rootAff rootCap step) →
    applyOperatorSeq steps s₀ = some sFinal →
    rootAff.poll rootCap sFinal = true ∧
    invokeAffordance .humanUser rootCap rootAff sFinal = some sFinal
  | [], s₀, sFinal, hPoll0, _, hSeq => by
    simp only [applyOperatorSeq, Option.some.injEq] at hSeq
    subst hSeq
    refine ⟨hPoll0, ?_⟩
    unfold invokeAffordance
    rw [hPoll0, hCap, hKind]
    simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
  | step :: rest, s₀, sFinal, hPoll0, hPres, hSeq => by
    unfold applyOperatorSeq at hSeq
    cases hStep : step s₀ with
    | none =>
      rw [hStep] at hSeq
      cases hSeq
    | some s₁ =>
      rw [hStep] at hSeq
      have hPoll1 : rootAff.poll rootCap s₁ = true :=
        hPres step (.head _) s₀ s₁ hAmend hPoll0 hStep
      exact amendable_metarule_prevents_lockout rootAff rootCap hAmend hCap hKind
        rest s₁ sFinal hPoll1 (fun st hst => hPres st (.tail _ hst)) hSeq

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

/-- UID-addressed directed labeled edge in a `Grove` collaborative multi-graph, tagged with its
authoring capability grant ID (`authorGrant`). -/
structure GroveEdgeId where
  src         : Nat
  dst         : Nat
  label       : Nat
  authorGrant : Nat
  deriving DecidableEq, Repr, Inhabited

/-- `Grove` 2P-Set collaborative multi-graph CRDT preserving concurrent value conflicts explicitly
in `conflictBranches` rather than silently overwriting or dropping edits. -/
structure GroveGraphCrdt where
  addedVerts       : Nat → Bool
  removedVerts     : Nat → Bool
  addedEdges       : GroveEdgeId → Bool
  removedEdges     : GroveEdgeId → Bool
  conflictBranches : Nat → Nat → Bool

namespace GroveGraphCrdt

/-- Pointwise join-semilattice merge on `GroveGraphCrdt`. -/
@[expose] def merge (a b : GroveGraphCrdt) : GroveGraphCrdt where
  addedVerts       := fun v => a.addedVerts v || b.addedVerts v
  removedVerts     := fun v => a.removedVerts v || b.removedVerts v
  addedEdges       := fun e => a.addedEdges e || b.addedEdges e
  removedEdges     := fun e => a.removedEdges e || b.removedEdges e
  conflictBranches := fun slot val => a.conflictBranches slot val || b.conflictBranches slot val

/-- Live edge predicate in the 2P-Set (`added ∧ ¬removed`). -/
@[expose] def liveEdge (g : GroveGraphCrdt) (e : GroveEdgeId) : Bool :=
  g.addedEdges e && !(g.removedEdges e)

/-- Explicit typed `ConflictBranch` witness when two distinct values coexist at `slotId`. -/
@[expose] def hasConflictBranch (g : GroveGraphCrdt) (slotId v₁ v₂ : Nat) : Bool :=
  decide (v₁ ≠ v₂) && g.conflictBranches slotId v₁ && g.conflictBranches slotId v₂

theorem merge_comm (a b : GroveGraphCrdt) : a.merge b = b.merge a := by
  cases a; cases b
  simp only [merge]
  congr 1
  · funext v; exact Bool.or_comm _ _
  · funext v; exact Bool.or_comm _ _
  · funext e; exact Bool.or_comm _ _
  · funext e; exact Bool.or_comm _ _
  · funext s v; exact Bool.or_comm _ _

theorem merge_assoc (a b c : GroveGraphCrdt) :
    (a.merge b).merge c = a.merge (b.merge c) := by
  cases a; cases b; cases c
  simp only [merge]
  congr 1
  · funext v; exact Bool.or_assoc _ _ _
  · funext v; exact Bool.or_assoc _ _ _
  · funext e; exact Bool.or_assoc _ _ _
  · funext e; exact Bool.or_assoc _ _ _
  · funext s v; exact Bool.or_assoc _ _ _

theorem merge_idem (a : GroveGraphCrdt) : a.merge a = a := by
  cases a
  simp only [merge]
  congr 1
  · funext v; exact Bool.or_self _
  · funext v; exact Bool.or_self _
  · funext e; exact Bool.or_self _
  · funext e; exact Bool.or_self _
  · funext s v; exact Bool.or_self _

/-- **Total Conflict Preservation (`grove_preserves_conflicting_branches`):**
Merging two replicas carrying distinct edits `v₁ ≠ v₂` at the same `slotId` surfaces both values
as an explicit `ConflictBranch` without dropping either branch. -/
theorem grove_preserves_conflicting_branches (g₁ g₂ : GroveGraphCrdt)
    (slotId v₁ v₂ : Nat) (hNe : v₁ ≠ v₂)
    (h1 : g₁.conflictBranches slotId v₁ = true)
    (h2 : g₂.conflictBranches slotId v₂ = true) :
    (g₁.merge g₂).hasConflictBranch slotId v₁ v₂ = true := by
  have hDec : decide (v₁ ≠ v₂) = true := decide_eq_true hNe
  simp only [hasConflictBranch, merge, hDec, h1, h2, Bool.true_or, Bool.or_true, Bool.and_self]

end GroveGraphCrdt

/-- Monotone capability-revocation ACL CRDT (`C_acl`). -/
structure RevocationSet where
  revoked : Nat → Bool

namespace RevocationSet

@[expose] def merge (r₁ r₂ : RevocationSet) : RevocationSet where
  revoked := fun gid => r₁.revoked gid || r₂.revoked gid

theorem merge_comm (r₁ r₂ : RevocationSet) : r₁.merge r₂ = r₂.merge r₁ := by
  cases r₁; cases r₂
  simp only [merge]
  congr 1
  funext gid
  exact Bool.or_comm _ _

theorem merge_assoc (r₁ r₂ r₃ : RevocationSet) :
    (r₁.merge r₂).merge r₃ = r₁.merge (r₂.merge r₃) := by
  cases r₁; cases r₂; cases r₃
  simp only [merge]
  congr 1
  funext gid
  exact Bool.or_assoc _ _ _

theorem merge_idem (r : RevocationSet) : r.merge r = r := by
  cases r
  simp only [merge]
  congr 1
  funext gid
  exact Bool.or_self _

end RevocationSet

/-- Semidirect revocation action `ρ_r(g)`: annihilates all graph edges authored under any grant
ID revoked in `r`. -/
@[expose] def revokeAction (r : RevocationSet) (g : GroveGraphCrdt) : GroveGraphCrdt where
  addedVerts       := g.addedVerts
  removedVerts     := g.removedVerts
  addedEdges       := fun e => g.addedEdges e && !(r.revoked e.authorGrant)
  removedEdges     := fun e => g.removedEdges e && !(r.revoked e.authorGrant)
  conflictBranches := g.conflictBranches

/-- **Semidirect Action Homomorphism (`revokeAction_distrib`):**
`ρ_r(g₁ ⊔ g₂) = ρ_r(g₁) ⊔ ρ_r(g₂)` for every revocation set `r` and graphs `g₁, g₂`. -/
theorem revokeAction_distrib (r : RevocationSet) (g₁ g₂ : GroveGraphCrdt) :
    revokeAction r (g₁.merge g₂) = (revokeAction r g₁).merge (revokeAction r g₂) := by
  rcases r with ⟨rev⟩
  rcases g₁ with ⟨av1, rv1, ae1, re1, cb1⟩
  rcases g₂ with ⟨av2, rv2, ae2, re2, cb2⟩
  simp only [revokeAction, GroveGraphCrdt.merge]
  congr 1
  · funext e; cases ae1 e <;> cases ae2 e <;> cases rev e.authorGrant <;> rfl
  · funext e; cases re1 e <;> cases re2 e <;> cases rev e.authorGrant <;> rfl

/-- Action composition law: `ρ_(r₁ ⊔ r₂)(g) = ρ_r₁(ρ_r₂(g))`. -/
theorem revokeAction_comp (r₁ r₂ : RevocationSet) (g : GroveGraphCrdt) :
    revokeAction (r₁.merge r₂) g = revokeAction r₁ (revokeAction r₂ g) := by
  rcases r₁ with ⟨rev1⟩
  rcases r₂ with ⟨rev2⟩
  rcases g with ⟨av, rv, ae, re, cb⟩
  simp only [revokeAction, RevocationSet.merge]
  congr 1
  · funext e
    cases ae e <;> cases rev1 e.authorGrant <;> cases rev2 e.authorGrant <;> rfl
  · funext e
    cases re e <;> cases rev1 e.authorGrant <;> cases rev2 e.authorGrant <;> rfl

/-- Semidirect product CRDT `SemidirectGsp` (`C_data ⋊_ρ C_acl`) pairing graph edits with a
monotone capability-revocation set. -/
structure SemidirectGsp where
  rawData : GroveGraphCrdt
  acl     : RevocationSet

namespace SemidirectGsp

/-- Join-semilattice merge on `SemidirectGsp`. -/
@[expose] def merge (s₁ s₂ : SemidirectGsp) : SemidirectGsp where
  rawData := s₁.rawData.merge s₂.rawData
  acl     := s₁.acl.merge s₂.acl

/-- Effective observable graph obtained by applying the semidirect revocation action `ρ_acl`. -/
@[expose] def effectiveGraph (s : SemidirectGsp) : GroveGraphCrdt :=
  revokeAction s.acl s.rawData

/-- **Commutativity (`semidirectGsp_merge_comm`).** -/
theorem semidirectGsp_merge_comm (s₁ s₂ : SemidirectGsp) :
    s₁.merge s₂ = s₂.merge s₁ := by
  cases s₁; cases s₂
  simp only [merge, GroveGraphCrdt.merge_comm, RevocationSet.merge_comm]

/-- **Associativity (`semidirectGsp_merge_assoc`).** -/
theorem semidirectGsp_merge_assoc (s₁ s₂ s₃ : SemidirectGsp) :
    (s₁.merge s₂).merge s₃ = s₁.merge (s₂.merge s₃) := by
  cases s₁; cases s₂; cases s₃
  simp only [merge, GroveGraphCrdt.merge_assoc, RevocationSet.merge_assoc]

/-- **Idempotence (`semidirectGsp_merge_idem`).** -/
theorem semidirectGsp_merge_idem (s : SemidirectGsp) :
    s.merge s = s := by
  cases s
  simp only [merge, GroveGraphCrdt.merge_idem, RevocationSet.merge_idem]

/-- Exact semidirect effective-graph convergence identity:
`effectiveGraph (s₁ ⊔ s₂) = ρ_{acl₂}(effectiveGraph s₁) ⊔ ρ_{acl₁}(effectiveGraph s₂)`. -/
theorem effectiveGraph_merge_eq (s₁ s₂ : SemidirectGsp) :
    (s₁.merge s₂).effectiveGraph =
      (revokeAction s₂.acl s₁.effectiveGraph).merge (revokeAction s₁.acl s₂.effectiveGraph) := by
  unfold effectiveGraph merge
  rw [revokeAction_distrib]
  congr 1
  · rw [RevocationSet.merge_comm, revokeAction_comp]
  · rw [revokeAction_comp]

/-- **Revoked Grant Annihilation (`revoked_grant_edits_annihilated_on_convergence`):**
If either replica revokes `grantId`, then upon convergence (`s₁.merge s₂`), EVERY edge authored
under `grantId` is deterministically annihilated (`liveEdge e = false`). -/
theorem revoked_grant_edits_annihilated_on_convergence (s₁ s₂ : SemidirectGsp)
    (e : GroveEdgeId)
    (hRev : s₁.acl.revoked e.authorGrant = true ∨ s₂.acl.revoked e.authorGrant = true) :
    (s₁.merge s₂).effectiveGraph.liveEdge e = false := by
  unfold effectiveGraph merge revokeAction RevocationSet.merge GroveGraphCrdt.liveEdge
  dsimp only
  cases hRev with
  | inl h1 =>
    simp only [h1, Bool.true_or, Bool.not_true, Bool.and_false, Bool.false_and]
  | inr h2 =>
    simp only [h2, Bool.or_true, Bool.not_true, Bool.and_false, Bool.false_and]

end SemidirectGsp

end Aurora.OS.BlenderGrove

end
