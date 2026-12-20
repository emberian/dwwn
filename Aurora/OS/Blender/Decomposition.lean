module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Std.Data.TreeMap
public import Aurora.OS.Blender.SceneAndAffordance
public import Aurora.OS.Blender.GroveCalculus

/-!
# From live scene patches to a Grove

Adams et al., POPL 2025, §3.2. A normal child carries its edge in `via`.
A conflict carries all alternatives. A shared or cyclic child becomes a
reference to another tree whose root is available in `decomposeForest`.
-/

public section

namespace Aurora.OS.BlenderGrove

open Aurora.Core.ABT
open Aurora.Proof.PresSquares
open Std

abbrev GroveSort := SceneNodeKind
abbrev SceneNodeHandle := CamHandle

/-- The arena handle retains the full constructor identity, even for
different operators with the same signature and packed summary. -/
structure GroveCtorSig where
  handle : SceneNodeHandle
  childSorts : List GroveSort
  resultSort : GroveSort
  deriving DecidableEq, Repr, Inhabited

@[expose] def groveArity : ABT → Nat
  | .bvar _ => 0
  | .node op _ => op.valence.length

/-- Resolve the *scene* vertex, never a constructor supplied by the editor.
Arity is fixed by the scoped CAM term. A stale schema cannot truncate it. -/
@[expose] def SceneArena.groveCtor? (scene : SceneArena) (uid : Nat) : Option GroveCtorSig :=
  (scene.nodes uid).bind fun nd =>
  (scene.lookupTerm uid).bind fun term =>
  let arity := groveArity term
  let sorts := (scene.schemaChildSorts nd.schemaTagId).getD (List.replicate arity nd.kind)
  if nd.nodeId = uid ∧ sorts.length = arity then
    some ⟨nd.handle, sorts, nd.kind⟩
  else none

theorem SceneArena.groveCtor_sound (scene : SceneArena) (uid : Nat) (ctor : GroveCtorSig)
    (h : scene.groveCtor? uid = some ctor) :
    ∃ nd term, scene.nodes uid = some nd ∧ scene.lookupTerm uid = some term ∧
      nd.nodeId = uid ∧ ctor.handle = nd.handle ∧ ctor.resultSort = nd.kind ∧
      ctor.childSorts.length = groveArity term := by
  cases hn : scene.nodes uid with
  | none => simp [groveCtor?, hn] at h
  | some nd =>
    cases ht : scene.lookupTerm uid with
    | none => simp [groveCtor?, hn, ht] at h
    | some t =>
      simp only [groveCtor?, hn, ht, Option.bind_some] at h
      split at h
      · rename_i hvalid
        cases h
        exact ⟨nd, t, rfl, rfl, hvalid.1, rfl, rfl, hvalid.2⟩
      · contradiction

inductive GroveTerm where
  | node (uid : Nat) (ctor : GroveCtorSig) (children : List GroveTerm)
  | hole (expectedSort : GroveSort)
  | localConflict (branches : List GroveTerm)
  | relocationRef (edgeUid childVertex : Nat)
  | unicycleRef (cutEdgeUid vertex : Nat)
  | via (edge : GroveEdge) (body : GroveTerm)

namespace GroveGraphCrdt

/-- Delivery histories normalize to the same finite set used by merge and
revocation. Branch order follows the canonical traversal of this set. -/
@[expose] def ofEdits (xs : List GroveEdit) : GroveGraphCrdt :=
  ⟨.ofList xs (compareOn GroveEdit.key)⟩

theorem ofEdits_perm {xs ys : List GroveEdit} (h : xs.Perm ys) :
    ofEdits xs = ofEdits ys := by
  apply congrArg GroveGraphCrdt.mk
  apply ExtTreeSet.ext_mem
  intro op
  simp only [ExtTreeSet.mem_ofList, List.contains_iff_mem]
  exact h.mem_iff

end GroveGraphCrdt

/-- Keep both incidence directions in canonical live-edge order. -/
structure GroveIndex where
  incoming : TreeMap Nat (List GroveEdge)
  outgoing : TreeMap Nat (List GroveEdge)
  edgeCount : Nat

namespace GroveIndex

@[expose] def groupByVertex (key : GroveEdge → Nat) (edges : List GroveEdge) :
    TreeMap Nat (List GroveEdge) :=
  edges.foldr (fun e m => m.insert (key e) (e :: m.getD (key e) [])) ∅

theorem groupByVertex_exact (key : GroveEdge → Nat) (edges : List GroveEdge) (v : Nat) :
    (groupByVertex key edges).getD v [] = edges.filter (fun e => key e == v) := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    simp only [groupByVertex, List.foldr_cons, TreeMap.getD_insert, compare_eq_iff_eq,
      List.filter_cons, beq_iff_eq] at *
    by_cases h : key e = v <;> simp only [h, ↓reduceIte, ih]

@[expose] def build (edges : List GroveEdge) : GroveIndex :=
  ⟨groupByVertex GroveEdge.child edges, groupByVertex GroveEdge.parent edges, edges.length⟩

/-- Choose a canonical representative of a nonempty group. -/
@[expose] def leastUid (best : GroveEdge) : List GroveEdge → GroveEdge
  | [] => best
  | e :: es => leastUid (if e.uid ≤ best.uid then e else best) es

theorem leastUid_spec (best : GroveEdge) (es : List GroveEdge) :
    leastUid best es ∈ best :: es ∧ ∀ e ∈ best :: es, (leastUid best es).uid ≤ e.uid := by
  induction es generalizing best with
  | nil =>
    refine ⟨.head _, ?_⟩
    intro e he
    cases List.mem_singleton.mp he
    exact Nat.le_refl _
  | cons e es ih =>
    rw [leastUid]
    split
    next h =>
      have ⟨hm, hl⟩ := ih e
      refine ⟨.tail _ hm, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.le_trans (hl e (.head _)) h
      · exact hl _ hx
    next h =>
      have ⟨hm, hl⟩ := ih best
      constructor
      · rcases List.mem_cons.mp hm with heq | hm
        · exact List.mem_cons.mpr (.inl heq)
        · exact .tail _ (.tail _ hm)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hl _ (.head _)
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Nat.le_trans (hl best (.head _)) (Nat.le_of_not_le h)
        · exact hl _ (.tail _ hx)

/-- Multiple edits by *one* parent can create a local conflict, but cannot
create a relocation (Def. 3.3). Represent each such arc by its least UID. -/
@[expose] def singleParent? (i : GroveIndex) (v : Nat) : Option GroveEdge :=
  let incoming := i.incoming.getD v []
  if GroveGraphCrdt.divergentParents incoming then none else
  match incoming with
  | [] => none
  | e :: es => some (leastUid e es)

theorem singleParent_minimal {i : GroveIndex} {v : Nat} {e : GroveEdge}
    (h : i.singleParent? v = some e) :
    e ∈ i.incoming.getD v [] ∧ ∀ f ∈ i.incoming.getD v [], e.uid ≤ f.uid := by
  unfold singleParent? at h
  dsimp only at h
  split at h
  · contradiction
  split at h
  · contradiction
  next first rest he =>
    cases h
    rw [he]
    exact leastUid_spec first rest

/-- Walk the unique parent chain backwards. A return must be to the
starting vertex. A chain entering a different cycle is not itself cyclic.
Stopping at an ambiguous placement removes relocation cycles first. -/
@[expose] def traceCycle (i : GroveIndex) (start : Nat) :
    Nat → Nat → Option (List GroveEdge)
  | 0, _ => none
  | fuel + 1, v =>
    match i.singleParent? v with
    | some e =>
      if e.parent = start then some [e]
      else (i.traceCycle start fuel e.parent).map (e :: ·)
    | none => none

/-- Independent path specification. Each step has exactly one parent
vertex. The first return to the start ends the path. -/
inductive UniqueReturn (i : GroveIndex) (start : Nat) : Nat → List GroveEdge → Prop where
  | close {v e} (one : i.singleParent? v = some e) (last : e.parent = start) :
      UniqueReturn i start v [e]
  | step {v e es} (one : i.singleParent? v = some e) (more : e.parent ≠ start)
      (tail : UniqueReturn i start e.parent es) :
      UniqueReturn i start v (e :: es)

theorem traceCycle_sound {i : GroveIndex} {start v fuel : Nat} {cycle : List GroveEdge}
    (h : i.traceCycle start fuel v = some cycle) :
    i.UniqueReturn start v cycle ∧ cycle.length ≤ fuel := by
  induction fuel generalizing v cycle with
  | zero => contradiction
  | succ n ih =>
    rw [traceCycle] at h
    split at h
    next e he =>
      split at h
      next last =>
        cases h
        exact ⟨.close he last, Nat.succ_le_succ (Nat.zero_le _)⟩
      next more =>
        cases ht : i.traceCycle start n e.parent with
        | none => rw [ht] at h; contradiction
        | some es =>
          rw [ht, Option.map_some] at h
          cases h
          have ⟨tail, len⟩ := ih ht
          exact ⟨.step he more tail, Nat.succ_le_succ len⟩
    · contradiction

theorem UniqueReturn.complete {i : GroveIndex} {start v fuel : Nat} {cycle : List GroveEdge}
    (p : i.UniqueReturn start v cycle) (len : cycle.length ≤ fuel) :
    i.traceCycle start fuel v = some cycle := by
  induction p generalizing fuel with
  | close one last =>
    cases fuel with
    | zero => cases len
    | succ => simp only [traceCycle, one, last, ↓reduceIte]
  | step one more _ ih =>
    cases fuel with
    | zero => cases len
    | succ =>
      simp only [traceCycle, one, more, ↓reduceIte, ih (Nat.le_of_succ_le_succ len),
        Option.map_some]

/-- Choose the smallest *edge* UID on the return path, independent of the
vertex at which the caller starts rendering (Adams et al., Fig. 10). -/
@[expose] def cutUid? (i : GroveIndex) (v : Nat) : Option Nat :=
  (i.traceCycle v i.edgeCount v).bind fun cycle => (cycle.map GroveEdge.uid).min?

theorem cutUid_minimal (i : GroveIndex) (v uid : Nat) (h : i.cutUid? v = some uid) :
    ∃ cycle, i.traceCycle v i.edgeCount v = some cycle ∧
      (∃ e ∈ cycle, e.uid = uid) ∧ ∀ e ∈ cycle, uid ≤ e.uid := by
  unfold cutUid? at h
  cases ht : i.traceCycle v i.edgeCount v with
  | none => rw [ht] at h; contradiction
  | some cycle =>
    rw [ht, Option.bind_some, List.min?_eq_some_iff] at h
    exact ⟨cycle, rfl, List.mem_map.mp h.1,
      fun e he => h.2 e.uid (List.mem_map.mpr ⟨e, he, rfl⟩)⟩

theorem UniqueReturn.single_each {i : GroveIndex} {start v : Nat} {cycle : List GroveEdge}
    (p : i.UniqueReturn start v cycle) {e : GroveEdge} (mem : e ∈ cycle) :
    ∃ w, i.singleParent? w = some e := by
  induction p with
  | close one _ =>
    cases List.mem_singleton.mp mem
    exact ⟨_, one⟩
  | step one _ _ ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, one⟩
    · exact ih mem

/-- The minimum over canonical representatives is the minimum among *all*
live edges entering cycle vertices, including parallel edges. -/
theorem cutUid_all_parallel (edges : List GroveEdge) (v uid : Nat)
    (h : (build edges).cutUid? v = some uid) :
    ∃ cycle, (build edges).UniqueReturn v v cycle ∧ (∃ e ∈ cycle, e.uid = uid) ∧
      ∀ e ∈ cycle, ∀ f ∈ edges, f.child = e.child → uid ≤ f.uid := by
  obtain ⟨cycle, ht, member, least⟩ := cutUid_minimal _ _ _ h
  have path := (traceCycle_sound ht).1
  refine ⟨cycle, path, member, ?_⟩
  intro e he f hf same
  obtain ⟨w, one⟩ := path.single_each he
  have ⟨hem, hmin⟩ := singleParent_minimal one
  simp only [build, groupByVertex_exact, List.mem_filter, beq_iff_eq] at hem hmin
  exact Nat.le_trans (least e he) (hmin f ⟨hf, same.trans hem.2⟩)

inductive Placement where
  | orphan
  | ordinary
  | shared
  | unicycle (edgeUid : Nat)
  deriving DecidableEq, Repr

/-- At a cycle root, all parallel edges from the selected parent cross
the same cut. Each reference still carries its original edge identity. -/
@[expose] def placement (i : GroveIndex) (v : Nat) : Placement :=
  match i.singleParent? v with
  | none => if (i.incoming.getD v []).isEmpty then .orphan else .shared
  | some e => if i.cutUid? v = some e.uid then .unicycle e.uid else .ordinary

theorem placement_shared_iff (g : GroveGraphCrdt) (v : Nat) :
    (build g.liveEdges).placement v = .shared ↔ g.multiParentConflict v = true := by
  have aux (i : GroveIndex) :
      i.placement v = .shared ↔ GroveGraphCrdt.divergentParents (i.incoming.getD v []) = true := by
    unfold placement singleParent?
    cases i.incoming.getD v [] with
    | nil => simp [GroveGraphCrdt.divergentParents]
    | cons e es =>
      cases h : GroveGraphCrdt.divergentParents (e :: es) with
      | true => simp [h]
      | false =>
        simp only [h, Bool.false_eq_true, ↓reduceIte]
        split <;> simp
  simp only [aux, build, groupByVertex_exact, GroveGraphCrdt.multiParentConflict]

/-- Characterize exactly when cutting a given incoming edge is warranted.
In particular a trace through an unrelated smaller cycle or a multiply
placed vertex cannot supply a cut for this one. -/
theorem unicycle_iff (i : GroveIndex) (v : Nat) (e : GroveEdge)
    (one : i.singleParent? v = some e) :
    i.placement v = .unicycle e.uid ↔
      ∃ cycle, i.UniqueReturn v v cycle ∧ cycle.length ≤ i.edgeCount ∧
        e ∈ cycle ∧ ∀ f ∈ cycle, e.uid ≤ f.uid := by
  simp only [placement, one]
  constructor
  · intro h
    split at h
    next hcut =>
      obtain ⟨cycle, ht, _, least⟩ := i.cutUid_minimal _ _ hcut
      have ⟨path, len⟩ := traceCycle_sound ht
      refine ⟨cycle, path, len, ?_, least⟩
      cases path with
      | close he _ | step he _ _ =>
        rw [one] at he
        cases he
        exact .head _
    · contradiction
  · rintro ⟨cycle, path, len, he, least⟩
    have hcut : i.cutUid? v = some e.uid := by
      rw [cutUid?, path.complete len, Option.bind_some, List.min?_eq_some_iff]
      refine ⟨List.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩
      intro uid hu
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hu
      exact least f hf
    simp only [hcut, ↓reduceIte]

/-- Empty, ordinary and conflicted locations (Def. 3.10). -/
@[expose] def location (expected : GroveSort) : List GroveTerm → GroveTerm
  | [] => .hole expected
  | [t] => t
  | t :: u :: rest => .localConflict (t :: u :: rest)

/-- Never pad out to a remote edit's arbitrary position. Group out-of-arity
edits after the real slots, so marking reports the malformed arity while
keeping the offending edges available for repair. -/
@[expose] def slots (ctor : GroveCtorSig) (out : List GroveEdge) : List (GroveSort × Nat) :=
  let declared := ctor.childSorts.zipIdx
  let extras := (out.filter (fun e => ctor.childSorts.length ≤ e.position)).map (·.position)
  declared ++ extras.eraseDups.map (ctor.resultSort, ·)

/-- A well-formed reference obtains its position from the enclosing
slot. Extra positions and unknown constructors have no such context,
so keep the complete edge on those references too. -/
@[expose] def branch (i : GroveIndex) (keepPosition : Bool)
    (descend : Nat → GroveTerm) (e : GroveEdge) : GroveTerm :=
  let ref (t : GroveTerm) := if keepPosition then GroveTerm.via e t else t
  match i.placement e.child with
  | .shared => ref (.relocationRef e.uid e.child)
  | .unicycle _ => ref (.unicycleRef e.uid e.child)
  | _ => .via e (descend e.child)

/-- Recurse through ordinary children only. The path guard is local to
one branch. The public entry point grants one visit for the root plus
one for each live edge. A missing scene handle yields a hole, in conflict
with any edits which nevertheless designate that vertex as their parent. -/
@[expose] def visit (i : GroveIndex) (scene : SceneArena) :
    Nat → List Nat → Nat → GroveSort → GroveTerm
  | 0, _, _, expected => .hole expected
  | fuel + 1, seen, v, expected =>
    if v ∈ seen then .hole expected else
    let out := i.outgoing.getD v []
    let render (sort : GroveSort) (extra : Bool) :=
      i.branch extra (fun child => i.visit scene fuel (v :: seen) child sort)
    match scene.groveCtor? v with
    | none => location expected (.hole expected :: out.map (render expected true))
    | some ctor =>
      .node v ctor ((slots ctor out).map fun (sort, pos) =>
        let edges := out.filter (fun e => e.position == pos)
        location sort (edges.map (render sort (decide (ctor.childSorts.length ≤ pos)))))

end GroveIndex

/-- Project a requested vertex, including when it is not a component root. -/
@[expose] def decomposeGrove (scene : SceneArena) (g : GroveGraphCrdt)
    (root : Nat) (expected : GroveSort) : GroveTerm :=
  let i := GroveIndex.build g.liveEdges
  i.visit scene (i.edgeCount + 1) [] root expected

/-- Orphans, relocated subtrees and disconnected unicycles each have
their own entry. Include leaf vertices appearing only as destinations. -/
@[expose] def decomposeForest (scene : SceneArena) (g : GroveGraphCrdt)
    (expected : GroveSort) : List (Nat × GroveTerm) :=
  let live := g.liveEdges
  let i := GroveIndex.build live
  let vertices := (live.flatMap (fun e => [e.parent, e.child])).eraseDups
  vertices.filterMap fun v =>
    match i.placement v with
    | .ordinary => none
    | _ => some (v, i.visit scene (i.edgeCount + 1) [] v expected)

theorem decomposeGrove_root (scene : SceneArena) (g : GroveGraphCrdt)
    (root : Nat) (expected : GroveSort) (ctor : GroveCtorSig)
    (h : scene.groveCtor? root = some ctor) :
    ∃ children, decomposeGrove scene g root expected = .node root ctor children ∧
      ctor.childSorts.length ≤ children.length := by
  simp only [decomposeGrove, GroveIndex.visit, List.not_mem_nil, ↓reduceIte, h]
  refine ⟨_, rfl, ?_⟩
  rw [List.length_map, GroveIndex.slots, List.length_append, List.length_zipIdx]
  exact Nat.le_add_right _ _

theorem decomposeGrove_perm (scene : SceneArena) {xs ys : List GroveEdit}
    (h : xs.Perm ys) (root : Nat) (expected : GroveSort) :
    decomposeGrove scene (.ofEdits xs) root expected =
      decomposeGrove scene (.ofEdits ys) root expected := by
  rw [GroveGraphCrdt.ofEdits_perm h]

theorem decomposeForest_perm (scene : SceneArena) {xs ys : List GroveEdit}
    (h : xs.Perm ys) (expected : GroveSort) :
    decomposeForest scene (.ofEdits xs) expected =
      decomposeForest scene (.ofEdits ys) expected := by
  rw [GroveGraphCrdt.ofEdits_perm h]

namespace GroveExamples

/-- Two collision-resolved handles for a unary constructor and a leaf. -/
@[expose] def sceneUnaryTerm : ABT := .node (.Con 1 1) (.cons 0 (.bvar 0) .nil)

@[expose] def sceneCam : CamArena where
  size := 2
  nodeAt i := if i.val = 0 then sceneUnaryTerm else .bvar 0
  noDupNodes := by
    intro i j heq
    apply Fin.ext
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · exact hi.trans hj.symm
    · simp only [hi, hj, ↓reduceIte, sceneUnaryTerm] at heq
      cases heq
    · simp only [hi, hj, ↓reduceIte, sceneUnaryTerm] at heq
      cases heq
    · omega

@[expose] def unaryCtor : GroveCtorSig :=
  ⟨⟨0, summaryOf sceneUnaryTerm⟩, [.meshGeometry], .meshGeometry⟩

@[expose] def leafCtor : GroveCtorSig :=
  ⟨⟨1, summaryOf (.bvar 0)⟩, [], .meshGeometry⟩

@[expose] def unaryScene : SceneArena where
  cam := sceneCam
  nodes v := some ⟨v, .meshGeometry, 0, unaryCtor.handle, 0, 0⟩
  handlesValid _ _ h := by cases h; change 0 < 2; decide

@[expose] def treeScene : SceneArena where
  cam := sceneCam
  nodes v := some ⟨v, .meshGeometry, 0, if v = 1 then unaryCtor.handle else leafCtor.handle, 0, 0⟩
  handlesValid v _ h := by
    cases h
    by_cases hv : v = 1 <;> simp only [hv, ↓reduceIte] <;> decide

theorem grove_hole_uses_schema :
    let scene := { unaryScene with schemaChildSorts := fun _ => some [.materialShader] }
    decomposeGrove scene ⟨∅⟩ 1 .meshGeometry =
      .node 1 { unaryCtor with childSorts := [.materialShader] } [.hole .materialShader] := by rfl

theorem grove_tree_resolves_cam :
    decomposeGrove treeScene (insertAt leftEdge 0) 1 .meshGeometry =
      .node 1 unaryCtor [.via leftEdge (.node 2 leafCtor [])] := by rfl

theorem grove_local_preserves_edges :
    let g := (insertAt rightEdge 1).merge (insertAt leftEdge 0)
    decomposeGrove treeScene g 1 .meshGeometry =
      .node 1 unaryCtor [.localConflict [
        .via leftEdge (.node 2 leafCtor []), .via rightEdge (.node 3 leafCtor [])]] := by rfl

theorem grove_shared_detached :
    let g := (insertAt leftEdge 0).merge (insertAt ⟨2, 3, 0, 2⟩ 1)
    decomposeGrove unaryScene g 1 .meshGeometry = .node 1 unaryCtor [.relocationRef 1 2] ∧
    decomposeGrove unaryScene g 3 .meshGeometry = .node 3 unaryCtor [.relocationRef 2 2] ∧
    (decomposeForest unaryScene g .meshGeometry).map Prod.fst = [1, 2, 3] :=
  ⟨rfl, rfl, rfl⟩

theorem grove_unique_return_witness :
    let back : GroveEdge := ⟨9, 2, 0, 1⟩
    (GroveIndex.build [leftEdge, back]).UniqueReturn 2 2 [leftEdge, back] :=
  .step rfl (by decide) (.close rfl rfl)

/-- The first edge is the cut even when the back edge has a larger UID.
Starting from the selected component root preserves the rest of the cycle. -/
theorem grove_unicycle_not_first_back_edge :
    let back : GroveEdge := ⟨9, 2, 0, 1⟩
    let g := (insertAt leftEdge 0).merge (insertAt back 1)
    decomposeGrove unaryScene g 1 .meshGeometry = .node 1 unaryCtor [.unicycleRef 1 2] ∧
    decomposeForest unaryScene g .meshGeometry =
      [(2, .node 2 unaryCtor [.via back (.node 1 unaryCtor [.unicycleRef 1 2])])] :=
  ⟨rfl, rfl⟩

theorem grove_parallel_same_parent :
    let second : GroveEdge := { leftEdge with uid := 10 }
    let g := (insertAt leftEdge 0).merge (insertAt second 1)
    decomposeGrove treeScene g 1 .meshGeometry =
      .node 1 unaryCtor [.localConflict [
        .via leftEdge (.node 2 leafCtor []), .via second (.node 2 leafCtor [])]] ∧
      decomposeGrove unaryScene (g.merge (insertAt ⟨9, 2, 0, 1⟩ 2)) 1 .meshGeometry =
        .node 1 unaryCtor [.localConflict [.unicycleRef 1 2, .unicycleRef 10 2]] :=
  ⟨rfl, rfl⟩

theorem grove_stale_schema_retains_edits :
    let stale := { treeScene with schemaChildSorts := fun _ => some [] }
    decomposeGrove stale (insertAt leftEdge 0) 1 .meshGeometry =
      .localConflict [.hole .meshGeometry, .via leftEdge (.node 2 leafCtor [])] := by rfl

theorem grove_sparse_extra_reference_retains_position :
    let bad : GroveEdge := { leftEdge with position := 1000000 }
    let g := (insertAt bad 0).merge (insertAt ⟨2, 3, 0, 2⟩ 1)
    decomposeGrove treeScene g 1 .meshGeometry =
      .node 1 unaryCtor [.hole .meshGeometry, .via bad (.relocationRef 1 2)] := by rfl

theorem grove_authorized_removal_leaves_hole :
    let del := removeLeft ⟨1, [1, 1], by decide⟩
    let rev := revokeNine ⟨2, [1, 1, 1], by decide⟩
    decomposeGrove treeScene (del.merge rev).effectiveGraph 1 .meshGeometry =
      .node 1 unaryCtor [.hole .meshGeometry] := by
  dsimp only [removeLeft, revokeNine, decomposeGrove]
  rw [SemidirectGsp.merge_ofGraph]
  unfold GroveGraphCrdt.liveEdges GroveGraphCrdt.liveEdge GroveGraphCrdt.blocked revokeAction
  simp only [ExtTreeSet.toList_filter]
  rfl

end GroveExamples

end Aurora.OS.BlenderGrove

end
