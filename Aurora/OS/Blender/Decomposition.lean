module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Std.Data.TreeMap
public import Aurora.OS.Blender.SceneAndAffordance
public import Aurora.OS.Blender.GroveAuthority

/-!
# From live scene patches to a Grove

Adams et al., POPL 2025, §3.2. A normal child carries its edge in `via`.
A conflict carries all alternatives. A shared or cyclic child becomes a
reference to another tree whose root is available in `decomposeForest`.

`recompForest` reads the edges back out of the terms (Defs. 3.14–3.17), and
`recompose_decompose` is Theorem 3.18: the forest loses no live edge and
invents none.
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

/-- Whether a child is rendered in place, rather than as a reference to
its own entry in the forest. -/
@[expose] def inlined (i : GroveIndex) (v : Nat) : Bool :=
  match i.placement v with
  | .shared => false
  | .unicycle _ => false
  | _ => true

/-- One slot of a constructor: the edges at that position, each rendered
with the slot's sort. Positions beyond the arity keep their edge. -/
@[expose] def slotTerm (i : GroveIndex) (descend : Nat → GroveSort → GroveTerm) (arity : Nat)
    (out : List GroveEdge) (q : GroveSort × Nat) : GroveTerm :=
  location q.1 ((out.filter fun e => e.position == q.2).map
    (i.branch (decide (arity ≤ q.2)) fun child => descend child q.1))

/-- Recurse through ordinary children only. The path guard is local to
one branch. The public entry point grants one visit for the root plus
one for each live edge, which `recompose_decompose` shows is always enough.
A missing scene handle yields a hole, in conflict with any edits which
nevertheless designate that vertex as their parent. -/
@[expose] def visit (i : GroveIndex) (scene : SceneArena) :
    Nat → List Nat → Nat → GroveSort → GroveTerm
  | 0, _, _, expected => .hole expected
  | fuel + 1, seen, v, expected =>
    if v ∈ seen then .hole expected else
    match scene.groveCtor? v with
    | none => location expected (.hole expected :: (i.outgoing.getD v []).map
        (i.branch true fun child => i.visit scene fuel (v :: seen) child expected))
    | some ctor => .node v ctor ((slots ctor (i.outgoing.getD v [])).map
        (i.slotTerm (fun child sort => i.visit scene fuel (v :: seen) child sort)
          ctor.childSorts.length (i.outgoing.getD v [])))

/-- The subterm of each distinct inlined child of `es`, each rendered once.
Children rendered as references are never descended into. -/
@[expose] def childTable (i : GroveIndex) (descend : Nat → GroveTerm) (es : List GroveEdge) :
    List (Nat × GroveTerm) :=
  ((es.map GroveEdge.child).eraseDups.filter i.inlined).map fun c => (c, descend c)

/-- Read a child's subterm from `table`, rendering it only when absent. -/
@[expose] def lookupOr (table : List (Nat × GroveTerm)) (descend : Nat → GroveTerm) (c : Nat) :
    GroveTerm :=
  match table.lookup c with
  | some t => t
  | none => descend c

theorem lookupOr_childTable (i : GroveIndex) (descend : Nat → GroveTerm) (es : List GroveEdge) :
    lookupOr (i.childTable descend es) descend = descend := by
  have look : ∀ (cs : List Nat) (c : Nat) (t : GroveTerm),
      (cs.map fun c => (c, descend c)).lookup c = some t → t = descend c := by
    intro cs c t
    induction cs with
    | nil => intro h; cases h
    | cons d ds ih =>
      rw [List.map_cons, List.lookup]
      cases hcd : c == d
      · exact ih
      · intro h
        cases h
        rw [eq_of_beq hcd]
  funext c
  unfold lookupOr childTable
  split
  · next t h => exact look _ c t h
  · rfl

/-- `visit` rendering the child of a group of parallel edges once per slot. The
table is a value of the slot, so every edge to that child shares one subterm:
`d` calls instead of `2^d` on a chain of doubled edges. -/
@[expose] def visitFast (i : GroveIndex) (scene : SceneArena) :
    Nat → List Nat → Nat → GroveSort → GroveTerm
  | 0, _, _, expected => .hole expected
  | fuel + 1, seen, v, expected =>
    if v ∈ seen then .hole expected else
    let out := i.outgoing.getD v []
    match scene.groveCtor? v with
    | none =>
      let descend := fun child => i.visitFast scene fuel (v :: seen) child expected
      let table := i.childTable descend out
      location expected (.hole expected :: out.map (i.branch true (lookupOr table descend)))
    | some ctor => .node v ctor ((slots ctor out).map fun q =>
        let here := out.filter fun e => e.position == q.2
        let descend := fun child => i.visitFast scene fuel (v :: seen) child q.1
        let table := i.childTable descend here
        location q.1 (here.map (i.branch (decide (ctor.childSorts.length ≤ q.2))
          (lookupOr table descend))))

@[csimp] theorem visit_csimp : @visit = @visitFast := by
  funext i scene fuel
  induction fuel with
  | zero => funext seen v expected; rfl
  | succ fuel ih =>
    funext seen v expected
    by_cases hs : v ∈ seen
    · simp only [visit, visitFast, hs, ↓reduceIte]
    · cases hc : scene.groveCtor? v <;>
        simp only [visit, visitFast, hs, hc, ↓reduceIte, ih, lookupOr_childTable] <;> rfl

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

/-! ## Recomposition (Adams et al., Defs. 3.14–3.17 and Theorem 3.18) -/

/-- A reference standing in a declared slot takes its origin from the slot. -/
@[expose] def refEdge (loc : Option (Nat × Nat)) (edgeUid child : Nat) : List GroveEdge :=
  match loc with
  | some (parent, position) => [⟨edgeUid, parent, position, child⟩]
  | none => []

namespace GroveTerm

mutual
  /-- The edges a term records, given the location of the slot it fills
  when that is known (Defs. 3.14, 3.15). The graph is not consulted. -/
  @[expose] def recompAt : GroveTerm → Option (Nat × Nat) → List GroveEdge
    | .node uid _ children, _ => recompSlots children uid 0
    | .hole _, _ => []
    | .localConflict branches, loc => recompBranches branches loc
    | .relocationRef w v, loc => refEdge loc w v
    | .unicycleRef w v, loc => refEdge loc w v
    | .via e body, _ => e :: recompAt body none

  /-- The children of a constructor, slot by slot. -/
  @[expose] def recompSlots : List GroveTerm → Nat → Nat → List GroveEdge
    | [], _, _ => []
    | t :: ts, parent, pos => recompAt t (some (parent, pos)) ++ recompSlots ts parent (pos + 1)

  /-- The alternatives of a conflict share one location. -/
  @[expose] def recompBranches : List GroveTerm → Option (Nat × Nat) → List GroveEdge
    | [], _ => []
    | t :: ts, loc => recompAt t loc ++ recompBranches ts loc
end

mutual
  /-- `recompAt t loc ++ acc`, consing each edge once. The nested appends of
  `recompAt` copy every edge once per enclosing slot or branch. -/
  @[expose] def recompAtAcc : GroveTerm → Option (Nat × Nat) → List GroveEdge → List GroveEdge
    | .node uid _ children, _, acc => recompSlotsAcc children uid 0 acc
    | .hole _, _, acc => acc
    | .localConflict branches, loc, acc => recompBranchesAcc branches loc acc
    | .relocationRef w v, loc, acc => refEdge loc w v ++ acc
    | .unicycleRef w v, loc, acc => refEdge loc w v ++ acc
    | .via e body, _, acc => e :: recompAtAcc body none acc

  @[expose] def recompSlotsAcc : List GroveTerm → Nat → Nat → List GroveEdge → List GroveEdge
    | [], _, _, acc => acc
    | t :: ts, parent, pos, acc =>
      recompAtAcc t (some (parent, pos)) (recompSlotsAcc ts parent (pos + 1) acc)

  @[expose] def recompBranchesAcc : List GroveTerm → Option (Nat × Nat) → List GroveEdge →
      List GroveEdge
    | [], _, acc => acc
    | t :: ts, loc, acc => recompAtAcc t loc (recompBranchesAcc ts loc acc)
end

mutual
  theorem recompAtAcc_eq : ∀ (t : GroveTerm) (loc : Option (Nat × Nat)) (acc : List GroveEdge),
      recompAtAcc t loc acc = recompAt t loc ++ acc
    | .node uid _ children, _, acc => by
      rw [recompAtAcc, recompAt, recompSlotsAcc_eq]
    | .hole _, _, acc => by rw [recompAtAcc, recompAt, List.nil_append]
    | .localConflict branches, loc, acc => by
      rw [recompAtAcc, recompAt, recompBranchesAcc_eq]
    | .relocationRef w v, loc, acc => by rw [recompAtAcc, recompAt]
    | .unicycleRef w v, loc, acc => by rw [recompAtAcc, recompAt]
    | .via e body, _, acc => by rw [recompAtAcc, recompAt, recompAtAcc_eq, List.cons_append]

  theorem recompSlotsAcc_eq : ∀ (ts : List GroveTerm) (parent pos : Nat) (acc : List GroveEdge),
      recompSlotsAcc ts parent pos acc = recompSlots ts parent pos ++ acc
    | [], _, _, acc => by rw [recompSlotsAcc, recompSlots, List.nil_append]
    | t :: ts, parent, pos, acc => by
      rw [recompSlotsAcc, recompSlots, recompSlotsAcc_eq, recompAtAcc_eq, List.append_assoc]

  theorem recompBranchesAcc_eq : ∀ (ts : List GroveTerm) (loc : Option (Nat × Nat))
      (acc : List GroveEdge), recompBranchesAcc ts loc acc = recompBranches ts loc ++ acc
    | [], _, acc => by rw [recompBranchesAcc, recompBranches, List.nil_append]
    | t :: ts, loc, acc => by
      rw [recompBranchesAcc, recompBranches, recompBranchesAcc_eq, recompAtAcc_eq, List.append_assoc]
end

@[expose] def recompAtFast (t : GroveTerm) (loc : Option (Nat × Nat)) : List GroveEdge :=
  recompAtAcc t loc []

@[csimp] theorem recompAt_csimp : @recompAt = @recompAtFast := by
  funext t loc
  rw [recompAtFast, recompAtAcc_eq, List.append_nil]

theorem mem_recompBranches {x : GroveEdge} {loc : Option (Nat × Nat)} :
    ∀ {ts : List GroveTerm}, x ∈ recompBranches ts loc ↔ ∃ t ∈ ts, x ∈ recompAt t loc
  | [] => by simp [recompBranches]
  | t :: ts => by
    rw [recompBranches, List.mem_append, mem_recompBranches (ts := ts)]
    constructor
    · rintro (h | ⟨u, hu, hx⟩)
      · exact ⟨t, .head _, h⟩
      · exact ⟨u, .tail _ hu, hx⟩
    · rintro ⟨u, hu, hx⟩
      rcases List.mem_cons.mp hu with heq | hu
      · exact .inl (heq ▸ hx)
      · exact .inr ⟨u, hu, hx⟩

theorem mem_recompAt_location {x : GroveEdge} {loc : Option (Nat × Nat)} (s : GroveSort)
    (ts : List GroveTerm) :
    x ∈ recompAt (GroveIndex.location s ts) loc ↔ ∃ t ∈ ts, x ∈ recompAt t loc := by
  match ts with
  | [] => simp [GroveIndex.location, recompAt]
  | [t] => simp [GroveIndex.location]
  | t :: u :: rest => rw [GroveIndex.location, recompAt, mem_recompBranches]

/-- A rendered child records its own edge, and the edges of the subtree
when the child is rendered in place. -/
theorem mem_recompAt_branch (i : GroveIndex) (keep : Bool) (descend : Nat → GroveTerm)
    (e x : GroveEdge) (loc : Option (Nat × Nat))
    (hloc : keep = true ∨ loc = some (e.parent, e.position)) :
    x ∈ recompAt (i.branch keep descend e) loc ↔
      x = e ∨ (i.inlined e.child = true ∧ x ∈ recompAt (descend e.child) none) := by
  rcases e with ⟨uid, parent, position, child⟩
  unfold GroveIndex.branch GroveIndex.inlined
  cases hp : i.placement child with
  | orphan => simp [recompAt]
  | ordinary => simp [recompAt]
  | shared =>
    rcases hloc with hk | hl
    · subst hk
      simp [recompAt, refEdge]
    · subst hl
      cases keep <;> simp [recompAt, refEdge]
  | unicycle cut =>
    rcases hloc with hk | hl
    · subst hk
      simp [recompAt, refEdge]
    · subst hl
      cases keep <;> simp [recompAt, refEdge]

theorem mem_recompAt_slot (i : GroveIndex) (keep : Bool) (descend : Nat → GroveTerm)
    (s : GroveSort) (out : List GroveEdge) (v pos : Nat) (loc : Option (Nat × Nat))
    (x : GroveEdge) (hOut : ∀ e ∈ out, e.parent = v) (hloc : keep = true ∨ loc = some (v, pos)) :
    x ∈ recompAt (GroveIndex.location s
        ((out.filter fun e => e.position == pos).map (i.branch keep descend))) loc ↔
      ∃ e ∈ out, e.position = pos ∧
        (x = e ∨ (i.inlined e.child = true ∧ x ∈ recompAt (descend e.child) none)) := by
  rw [mem_recompAt_location]
  constructor
  · rintro ⟨t, ht, hx⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    obtain ⟨heo, hpos⟩ := List.mem_filter.mp he
    have hpos' : e.position = pos := beq_iff_eq.mp hpos
    refine ⟨e, heo, hpos', (mem_recompAt_branch i keep descend e x loc ?_).mp hx⟩
    rcases hloc with h | h
    · exact .inl h
    · exact .inr (by rw [h, hOut e heo, hpos'])
  · rintro ⟨e, heo, hpos, hx⟩
    refine ⟨i.branch keep descend e,
      List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨heo, beq_iff_eq.mpr hpos⟩, rfl⟩, ?_⟩
    refine (mem_recompAt_branch i keep descend e x loc ?_).mpr hx
    rcases hloc with h | h
    · exact .inl h
    · exact .inr (by rw [h, hOut e heo, hpos])

theorem recompSlots_append (as bs : List GroveTerm) (parent : Nat) :
    ∀ pos : Nat, recompSlots (as ++ bs) parent pos =
      recompSlots as parent pos ++ recompSlots bs parent (pos + as.length) := by
  induction as with
  | nil =>
    intro pos
    simp [recompSlots]
  | cons a as ih =>
    intro pos
    have e : pos + 1 + as.length = pos + (as.length + 1) := by omega
    simp only [List.cons_append, recompSlots, ih (pos + 1), List.append_assoc, List.length_cons, e]

/-- In the declared slots the list index is the position. -/
theorem mem_recompSlots_zipIdx (F : GroveSort × Nat → GroveTerm) (parent : Nat) (x : GroveEdge) :
    ∀ (cs : List GroveSort) (k : Nat),
      x ∈ recompSlots ((cs.zipIdx k).map F) parent k ↔
        ∃ q ∈ cs.zipIdx k, x ∈ recompAt (F q) (some (parent, q.2))
  | [], k => by simp [recompSlots]
  | c :: cs, k => by
    rw [List.zipIdx_cons, List.map_cons, recompSlots, List.mem_append,
      mem_recompSlots_zipIdx F parent x cs (k + 1)]
    constructor
    · rintro (h | ⟨q, hq, hx⟩)
      · exact ⟨(c, k), .head _, h⟩
      · exact ⟨q, .tail _ hq, hx⟩
    · rintro ⟨q, hq, hx⟩
      rcases List.mem_cons.mp hq with heq | hq
      · subst heq
        exact .inl hx
      · exact .inr ⟨q, hq, hx⟩

/-- Slots whose terms record the same edges at every location. -/
theorem mem_recompSlots_map {α : Type} (F : α → GroveTerm) (parent : Nat) (x : GroveEdge)
    (P : α → Prop) :
    ∀ (qs : List α) (k : Nat), (∀ q ∈ qs, ∀ loc, x ∈ recompAt (F q) loc ↔ P q) →
      (x ∈ recompSlots (qs.map F) parent k ↔ ∃ q ∈ qs, P q)
  | [], k, _ => by simp [recompSlots]
  | q :: qs, k, h => by
    rw [List.map_cons, recompSlots, List.mem_append, h q (.head _),
      mem_recompSlots_map F parent x P qs (k + 1) fun q' hq' => h q' (.tail _ hq')]
    constructor
    · rintro (hq | ⟨q', hq', hp⟩)
      · exact ⟨q, .head _, hq⟩
      · exact ⟨q', .tail _ hq', hp⟩
    · rintro ⟨q', hq', hp⟩
      rcases List.mem_cons.mp hq' with heq | hq'
      · exact .inl (heq ▸ hp)
      · exact .inr ⟨q', hq', hp⟩

/-- Every outgoing edge of a constructor is recorded in exactly the slot
of its position, with the sort of that slot. -/
theorem mem_recompSlots_slots (i : GroveIndex) (descend : Nat → GroveSort → GroveTerm)
    (ctor : GroveCtorSig) (out : List GroveEdge) (v : Nat) (x : GroveEdge)
    (hOut : ∀ e ∈ out, e.parent = v) :
    x ∈ recompSlots ((GroveIndex.slots ctor out).map
        (i.slotTerm descend ctor.childSorts.length out)) v 0 ↔
      ∃ e ∈ out, x = e ∨ (i.inlined e.child = true ∧ x ∈ recompAt
        (descend e.child ((ctor.childSorts[e.position]?).getD ctor.resultSort)) none) := by
  have slot : ∀ (q : GroveSort × Nat) (loc : Option (Nat × Nat)),
      (ctor.childSorts.length ≤ q.2 ∨ loc = some (v, q.2)) →
      (x ∈ recompAt (i.slotTerm descend ctor.childSorts.length out q) loc ↔
        ∃ e ∈ out, e.position = q.2 ∧ (x = e ∨ (i.inlined e.child = true ∧
          x ∈ recompAt (descend e.child q.1) none))) := by
    intro q loc hq
    unfold GroveIndex.slotTerm
    apply mem_recompAt_slot i _ (fun child => descend child q.1) q.1 out v q.2 loc x hOut
    rcases hq with h | h
    · exact .inl (decide_eq_true h)
    · exact .inr h
  unfold GroveIndex.slots
  rw [List.map_append, recompSlots_append, List.mem_append,
    mem_recompSlots_zipIdx _ v x ctor.childSorts 0,
    mem_recompSlots_map _ v x (fun q => ∃ e ∈ out, e.position = q.2 ∧
      (x = e ∨ (i.inlined e.child = true ∧ x ∈ recompAt (descend e.child q.1) none)))]
  · constructor
    · rintro (⟨q, hq, hx⟩ | ⟨q, hq, hx⟩)
      · obtain ⟨e, he, hpos, hxe⟩ := (slot q _ (.inr rfl)).mp hx
        have hs : ctor.childSorts[q.2]? = some q.1 := List.mk_mem_zipIdx_iff_getElem?.mp hq
        refine ⟨e, he, ?_⟩
        rw [hpos, hs]
        exact hxe
      · obtain ⟨e, he, hpos, hxe⟩ := hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hp)
        have hge : ctor.childSorts.length ≤ e₀.position :=
          of_decide_eq_true (List.mem_filter.mp he₀).2
        refine ⟨e, he, ?_⟩
        rw [hpos, List.getElem?_eq_none hge]
        exact hxe
    · rintro ⟨e, he, hxe⟩
      by_cases hlt : e.position < ctor.childSorts.length
      · have hs : ctor.childSorts[e.position]? = some ctor.childSorts[e.position] :=
          List.getElem?_eq_getElem hlt
        rw [hs] at hxe
        exact .inl ⟨(ctor.childSorts[e.position], e.position),
          List.mk_mem_zipIdx_iff_getElem?.mpr hs,
          (slot _ _ (.inr rfl)).mpr ⟨e, he, rfl, hxe⟩⟩
      · have hge : ctor.childSorts.length ≤ e.position := Nat.le_of_not_lt hlt
        rw [List.getElem?_eq_none hge] at hxe
        exact .inr ⟨(ctor.resultSort, e.position),
          List.mem_map.mpr ⟨e.position, List.mem_eraseDups.mpr (List.mem_map.mpr
            ⟨e, List.mem_filter.mpr ⟨he, decide_eq_true hge⟩, rfl⟩), rfl⟩,
          e, he, rfl, hxe⟩
  · intro q hq loc
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hp)
    exact slot _ loc (.inl (of_decide_eq_true (List.mem_filter.mp he₀).2))

end GroveTerm

/-- The edges of a term standing at the root of a forest entry (Def. 3.14). -/
@[expose] def recompTerm (t : GroveTerm) : List GroveEdge := t.recompAt none

/-- The union over the forest (Def. 3.17). -/
@[expose] def recompForest (forest : List (Nat × GroveTerm)) : List GroveEdge :=
  forest.flatMap fun entry => recompTerm entry.2

namespace GroveIndex

open GroveTerm

/-- One level of `visit`: the edges recorded are the outgoing edges of the
vertex together with whatever the in-place children record. -/
theorem mem_recompTerm_visit (i : GroveIndex) (scene : SceneArena) (fuel : Nat)
    (seen : List Nat) (v : Nat) (expected : GroveSort) (hv : v ∉ seen)
    (hOut : ∀ e ∈ i.outgoing.getD v [], e.parent = v) :
    ∃ sortOf : Nat → GroveSort, ∀ x : GroveEdge,
      x ∈ recompTerm (i.visit scene (fuel + 1) seen v expected) ↔
        ∃ e ∈ i.outgoing.getD v [], x = e ∨ (i.inlined e.child = true ∧
          x ∈ recompTerm (i.visit scene fuel (v :: seen) e.child (sortOf e.position))) := by
  cases hc : scene.groveCtor? v with
  | none =>
    refine ⟨fun _ => expected, fun x => ?_⟩
    rw [recompTerm, visit]
    simp only [hv, ↓reduceIte, hc]
    rw [mem_recompAt_location]
    constructor
    · rintro ⟨t, ht, hx⟩
      rcases List.mem_cons.mp ht with heq | ht
      · rw [heq, recompAt] at hx
        cases hx
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
        exact ⟨e, he, (mem_recompAt_branch i true _ e x none (.inl rfl)).mp hx⟩
    · rintro ⟨e, he, hx⟩
      exact ⟨_, .tail _ (List.mem_map.mpr ⟨e, he, rfl⟩),
        (mem_recompAt_branch i true _ e x none (.inl rfl)).mpr hx⟩
  | some ctor =>
    refine ⟨fun pos => (ctor.childSorts[pos]?).getD ctor.resultSort, fun x => ?_⟩
    rw [recompTerm, visit]
    simp only [hv, ↓reduceIte, hc]
    rw [recompAt]
    exact mem_recompSlots_slots i _ ctor _ v x hOut

/-! ### The index of a list of edges -/

theorem build_outgoing (edges : List GroveEdge) (v : Nat) :
    (build edges).outgoing.getD v [] = edges.filter fun e => e.parent == v :=
  groupByVertex_exact _ _ _

theorem build_incoming (edges : List GroveEdge) (v : Nat) :
    (build edges).incoming.getD v [] = edges.filter fun e => e.child == v :=
  groupByVertex_exact _ _ _

theorem build_outgoing_parent (edges : List GroveEdge) (v : Nat) :
    ∀ e ∈ (build edges).outgoing.getD v [], e.parent = v := by
  intro e he
  rw [build_outgoing] at he
  exact beq_iff_eq.mp (List.mem_filter.mp he).2

theorem mem_build_outgoing {edges : List GroveEdge} {e : GroveEdge} (he : e ∈ edges) :
    e ∈ (build edges).outgoing.getD e.parent [] := by
  rw [build_outgoing]
  exact List.mem_filter.mpr ⟨he, beq_iff_eq.mpr rfl⟩

theorem build_singleParent {edges : List GroveEdge} {v : Nat} {e : GroveEdge}
    (h : (build edges).singleParent? v = some e) : e ∈ edges ∧ e.child = v := by
  have hm := (singleParent_minimal h).1
  rw [build_incoming] at hm
  exact ⟨(List.mem_filter.mp hm).1, beq_iff_eq.mp (List.mem_filter.mp hm).2⟩

theorem ordinary_singleParent {i : GroveIndex} {v : Nat} (h : i.placement v = .ordinary) :
    ∃ e, i.singleParent? v = some e := by
  cases hs : i.singleParent? v with
  | none =>
    simp only [placement, hs] at h
    split at h <;> cases h
  | some e => exact ⟨e, rfl⟩

theorem inlined_of_ordinary {i : GroveIndex} {v : Nat} (h : i.placement v = .ordinary) :
    i.inlined v = true := by
  unfold inlined
  rw [h]

/-- No term records an edge that is not in the graph. -/
theorem visit_sound (edges : List GroveEdge) (scene : SceneArena) :
    ∀ (fuel : Nat) (seen : List Nat) (v : Nat) (s : GroveSort) (x : GroveEdge),
      x ∈ recompTerm ((build edges).visit scene fuel seen v s) → x ∈ edges
  | 0, _, _, _, x, hx => by
    rw [recompTerm, visit, recompAt] at hx
    cases hx
  | fuel + 1, seen, v, s, x, hx => by
    by_cases hv : v ∈ seen
    · rw [recompTerm, visit] at hx
      simp only [hv, ↓reduceIte, recompAt] at hx
      cases hx
    · obtain ⟨sortOf, h⟩ := mem_recompTerm_visit (build edges) scene fuel seen v s hv
        (build_outgoing_parent edges v)
      obtain ⟨e, he, hxe⟩ := (h x).mp hx
      rcases hxe with rfl | ⟨_, hsub⟩
      · rw [build_outgoing] at he
        exact (List.mem_filter.mp he).1
      · exact visit_sound edges scene fuel (v :: seen) e.child _ x hsub

/-! ### Walking up unique parents -/

/-- Follow the single-parent edge from `v` upward to `w`. Unlike
`UniqueReturn` the walk may pass through `w` before it stops. -/
inductive Walk (i : GroveIndex) : Nat → Nat → List GroveEdge → Prop where
  | nil (v : Nat) : Walk i v v []
  | cons {v w : Nat} {e : GroveEdge} {es : List GroveEdge} :
      i.singleParent? v = some e → Walk i e.parent w es → Walk i v w (e :: es)

namespace Walk

variable {i : GroveIndex}

theorem append {u v w : Nat} {es fs : List GroveEdge}
    (h₁ : Walk i u v es) (h₂ : Walk i v w fs) : Walk i u w (es ++ fs) := by
  induction h₁ with
  | nil => exact h₂
  | cons one _ ih => exact .cons one (ih h₂)

theorem split {v w : Nat} {es : List GroveEdge} {f : GroveEdge}
    (h : Walk i v w es) (hf : f ∈ es) :
    ∃ u es₁ es₂, es = es₁ ++ f :: es₂ ∧ Walk i v u es₁ ∧ i.singleParent? u = some f ∧
      Walk i f.parent w es₂ := by
  induction h with
  | nil => cases hf
  | @cons v w e es one tail ih =>
    rcases List.mem_cons.mp hf with heq | hf
    · subst heq
      exact ⟨v, [], es, rfl, .nil v, one, tail⟩
    · obtain ⟨u, es₁, es₂, hes, hw, hu, ht⟩ := ih hf
      exact ⟨u, e :: es₁, es₂, by rw [hes]; rfl, .cons one hw, hu, ht⟩

/-- A closed walk can be restarted at any of its edges. -/
theorem rotate {v : Nat} {es : List GroveEdge} {f : GroveEdge}
    (h : Walk i v v es) (hf : f ∈ es) :
    ∃ u es', i.singleParent? u = some f ∧ Walk i u u (f :: es') ∧ ∀ g ∈ f :: es', g ∈ es := by
  obtain ⟨u, es₁, es₂, hes, hw, hu, ht⟩ := h.split hf
  refine ⟨u, es₂ ++ es₁, hu, .cons hu (ht.append hw), ?_⟩
  intro g hg
  rw [hes]
  rcases List.mem_cons.mp hg with heq | hg
  · exact List.mem_append_right _ (heq ▸ .head _)
  · rcases List.mem_append.mp hg with hg | hg
    · exact List.mem_append_right _ (.tail _ hg)
    · exact List.mem_append_left _ hg

/-- A nonempty walk to `start` contains the first return to `start`. -/
theorem toReturn {v start : Nat} {es : List GroveEdge} (h : Walk i v start es) (ne : es ≠ []) :
    ∃ cycle, i.UniqueReturn start v cycle ∧ ∀ g ∈ cycle, g ∈ es := by
  induction h with
  | nil => exact absurd rfl ne
  | @cons v w e es one tail ih =>
    by_cases last : e.parent = w
    · exact ⟨[e], .close one last, fun g hg => by
        cases List.mem_singleton.mp hg
        exact .head _⟩
    · have ne' : es ≠ [] := by
        intro hnil
        subst hnil
        cases tail
        exact last rfl
      obtain ⟨cycle, path, sub⟩ := ih ne'
      exact ⟨e :: cycle, .step one last path, fun g hg => by
        rcases List.mem_cons.mp hg with heq | hg
        · exact heq ▸ .head _
        · exact .tail _ (sub g hg)⟩

end Walk

theorem UniqueReturn.unique {i : GroveIndex} {start v : Nat} {c₁ c₂ : List GroveEdge}
    (p₁ : i.UniqueReturn start v c₁) (p₂ : i.UniqueReturn start v c₂) : c₁ = c₂ := by
  induction p₁ generalizing c₂ with
  | close one last =>
    cases p₂ with
    | close one' _ =>
      rw [one] at one'
      cases one'
      rfl
    | step one' more _ =>
      rw [one] at one'
      cases one'
      exact absurd last more
  | step one more _ ih =>
    cases p₂ with
    | close one' last =>
      rw [one] at one'
      cases one'
      exact absurd last more
    | step one' _ tail' =>
      rw [one] at one'
      cases one'
      rw [ih tail']

/-- The rest of a return path, from any of its edges on, is the return
path of that edge's child. -/
theorem UniqueReturn.suffix {i : GroveIndex} {start v : Nat} {cycle : List GroveEdge}
    (child : ∀ w e, i.singleParent? w = some e → e.child = w)
    (p : i.UniqueReturn start v cycle) {f : GroveEdge} (hf : f ∈ cycle) :
    ∃ cycle', i.UniqueReturn start f.child cycle' ∧ cycle'.length ≤ cycle.length := by
  induction p with
  | @close v e one last =>
    rw [List.mem_singleton.mp hf, child v e one]
    exact ⟨[e], .close one last, Nat.le_refl _⟩
  | @step v e es one more tail ih =>
    rcases List.mem_cons.mp hf with heq | hf
    · rw [heq, child v e one]
      exact ⟨e :: es, .step one more tail, Nat.le_refl _⟩
    · obtain ⟨cycle', path, len⟩ := ih hf
      exact ⟨cycle', path, Nat.le_succ_of_le len⟩

theorem UniqueReturn.nodup {i : GroveIndex} {start v : Nat} {cycle : List GroveEdge}
    (child : ∀ w e, i.singleParent? w = some e → e.child = w)
    (p : i.UniqueReturn start v cycle) : cycle.Nodup := by
  induction p with
  | close _ _ => exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | @step v e es one more tail ih =>
    refine List.nodup_cons.mpr ⟨fun he => ?_, ih⟩
    obtain ⟨cycle', path, len⟩ := tail.suffix child he
    rw [child v e one] at path
    have same := path.unique (.step one more tail)
    rw [same, List.length_cons] at len
    omega

/-- A closed walk along unique parents always contains a unicycle root:
the child of its least edge. So the vertices of such a walk are never all
rendered in place. -/
theorem closed_walk_has_unicycle_root (edges : List GroveEdge) {v : Nat} {es : List GroveEdge}
    (h : Walk (build edges) v v es) (ne : es ≠ []) :
    ∃ f ∈ es, ∃ u, (build edges).singleParent? u = some f ∧
      (build edges).placement u = .unicycle f.uid := by
  have child : ∀ w e, (build edges).singleParent? w = some e → e.child = w :=
    fun _ _ hw => (build_singleParent hw).2
  cases es with
  | nil => exact absurd rfl ne
  | cons b rest =>
    obtain ⟨hmem, hmin⟩ := leastUid_spec b rest
    obtain ⟨u, es', hu, loop, sub⟩ := h.rotate hmem
    obtain ⟨cycle, path, inLoop⟩ := loop.toReturn (List.cons_ne_nil _ _)
    refine ⟨_, hmem, u, hu, ?_⟩
    have first : leastUid b rest ∈ cycle := by
      cases path with
      | close one _ | step one _ _ =>
        rw [hu] at one
        cases one
        exact .head _
    have inEdges : ∀ g ∈ cycle, g ∈ edges := by
      intro g hg
      obtain ⟨w, hw⟩ := path.single_each hg
      exact (build_singleParent hw).1
    have len : cycle.length ≤ (build edges).edgeCount :=
      (path.nodup child).length_le_of_subset inEdges
    exact (unicycle_iff (build edges) u _ hu).mpr
      ⟨cycle, path, len, first, fun g hg => hmin g (sub g (inLoop g hg))⟩

/-! ### The path from a root down to a vertex -/

/-- `Desc i p v path`: `path` lists the vertices from `v` down to `p`, each
below the first rendered in place under its unique parent. -/
inductive Desc (i : GroveIndex) (p : Nat) : Nat → List Nat → Prop where
  | here : Desc i p p [p]
  | step {v c : Nat} {e : GroveEdge} {path : List Nat} :
      i.singleParent? c = some e → e.parent = v → i.placement c = .ordinary →
      Desc i p c path → Desc i p v (v :: path)

namespace Desc

variable {i : GroveIndex} {p v : Nat} {path : List Nat}

theorem shape (d : Desc i p v path) :
    ∃ rest, path = v :: rest ∧ ∀ u ∈ rest, i.placement u = .ordinary := by
  induction d with
  | here => exact ⟨[], rfl, fun _ hu => by cases hu⟩
  | @step v c e path _ _ ord _ ih =>
    obtain ⟨rest, hpath, hord⟩ := ih
    refine ⟨path, rfl, ?_⟩
    intro u hu
    rw [hpath] at hu
    rcases List.mem_cons.mp hu with heq | hu
    · exact heq ▸ ord
    · exact hord u hu

/-- From any vertex of the path there is a walk up to its top, through
single-parent edges of vertices rendered in place. -/
theorem walk (d : Desc i p v path) {w : Nat} (hw : w ∈ path) :
    ∃ es, Walk i w v es ∧ ∀ f ∈ es, ∃ u ∈ path,
      i.singleParent? u = some f ∧ i.placement u = .ordinary := by
  induction d with
  | here =>
    cases List.mem_singleton.mp hw
    exact ⟨[], .nil _, fun _ hf => by cases hf⟩
  | @step v c e path one par ord tail ih =>
    rcases List.mem_cons.mp hw with heq | hw
    · subst heq
      exact ⟨[], .nil _, fun _ hf => by cases hf⟩
    · obtain ⟨es, walk, facts⟩ := ih hw
      obtain ⟨rest, hpath, _⟩ := tail.shape
      have last : Walk i c v [e] := .cons one (par ▸ .nil _)
      refine ⟨es ++ [e], walk.append last, ?_⟩
      intro f hf
      rcases List.mem_append.mp hf with hf | hf
      · obtain ⟨u, hu, hsp, ho⟩ := facts f hf
        exact ⟨u, .tail _ hu, hsp, ho⟩
      · cases List.mem_singleton.mp hf
        exact ⟨c, .tail _ (hpath ▸ .head _), one, ord⟩

end Desc

/-- Distinct vertices rendered in place have distinct incoming edges. -/
theorem ordinary_count (edges : List GroveEdge) :
    ∀ vs : List Nat, vs.Nodup → (∀ u ∈ vs, (build edges).placement u = .ordinary) →
      vs.length ≤ edges.length := by
  have aux : ∀ vs : List Nat, vs.Nodup →
      (∀ u ∈ vs, (build edges).placement u = .ordinary) →
      ∃ es : List GroveEdge, es.length = vs.length ∧ es.Nodup ∧
        ∀ e ∈ es, e ∈ edges ∧ e.child ∈ vs := by
    intro vs
    induction vs with
    | nil => exact fun _ _ => ⟨[], rfl, List.nodup_nil, fun _ he => by cases he⟩
    | cons u us ih =>
      intro nd ord
      obtain ⟨hu, nd'⟩ := List.nodup_cons.mp nd
      obtain ⟨es, len, esNd, facts⟩ := ih nd' fun w hw => ord w (.tail _ hw)
      obtain ⟨e, he⟩ := ordinary_singleParent (ord u (.head _))
      obtain ⟨heE, heC⟩ := build_singleParent he
      refine ⟨e :: es, by rw [List.length_cons, List.length_cons, len],
        List.nodup_cons.mpr ⟨fun hin => hu (heC ▸ (facts e hin).2), esNd⟩, ?_⟩
      intro g hg
      rcases List.mem_cons.mp hg with heq | hg
      · subst heq
        exact ⟨heE, heC ▸ .head _⟩
      · exact ⟨(facts g hg).1, .tail _ (facts g hg).2⟩
  intro vs nd ord
  obtain ⟨es, len, esNd, facts⟩ := aux vs nd ord
  rw [← len]
  exact esNd.length_le_of_subset fun e he => (facts e he).1

/-- Climbing unique parents from any vertex reaches, without repeating a
vertex, one that is not rendered in place: an entry of the forest. -/
theorem climb (edges : List GroveEdge) (p : Nat) :
    ∀ (n t : Nat) (path : List Nat), Desc (build edges) p t path → path.Nodup →
      (∃ e ∈ edges, e.parent = t) → edges.length + 1 ≤ path.length + n →
      ∃ r path', Desc (build edges) p r path' ∧ path'.Nodup ∧
        (build edges).placement r ≠ .ordinary ∧ (∃ e ∈ edges, e.parent = r) ∧
        path'.length ≤ edges.length + 1 := by
  intro n
  induction n with
  | zero =>
    intro t path d nd par budget
    obtain ⟨rest, hpath, hord⟩ := d.shape
    have ndRest : rest.Nodup := (List.nodup_cons.mp (hpath ▸ nd)).2
    have restLen := ordinary_count edges rest ndRest hord
    refine ⟨t, path, d, nd, ?_, par, by rw [hpath, List.length_cons]; omega⟩
    intro ho
    have all : ∀ u ∈ path, (build edges).placement u = .ordinary := by
      intro u hu
      rw [hpath] at hu
      rcases List.mem_cons.mp hu with heq | hu
      · exact heq ▸ ho
      · exact hord u hu
    have := ordinary_count edges path nd all
    omega
  | succ m ih =>
    intro t path d nd par budget
    obtain ⟨rest, hpath, hord⟩ := d.shape
    have ndRest : rest.Nodup := (List.nodup_cons.mp (hpath ▸ nd)).2
    have restLen := ordinary_count edges rest ndRest hord
    by_cases ho : (build edges).placement t = .ordinary
    · obtain ⟨e, he⟩ := ordinary_singleParent ho
      obtain ⟨heE, heC⟩ := build_singleParent he
      have fresh : e.parent ∉ path := by
        intro hin
        obtain ⟨es, walk, facts⟩ := d.walk hin
        have loop : Walk (build edges) e.parent e.parent (es ++ [e]) :=
          walk.append (.cons he (.nil _))
        obtain ⟨f, hf, u, hu, huni⟩ := closed_walk_has_unicycle_root edges loop
          (by intro h; cases es <;> cases h)
        have huChild := (build_singleParent hu).2
        rcases List.mem_append.mp hf with hf | hf
        · obtain ⟨u', _, hsp, hou⟩ := facts f hf
          have : u' = u := (build_singleParent hsp).2.symm.trans huChild
          rw [this, huni] at hou
          cases hou
        · cases List.mem_singleton.mp hf
          rw [← huChild, heC, ho] at huni
          cases huni
      exact ih e.parent (e.parent :: path) (.step he rfl ho d)
        (List.nodup_cons.mpr ⟨fresh, nd⟩) ⟨e, heE, rfl⟩
        (by rw [List.length_cons]; omega)
    · exact ⟨t, path, d, nd, ho, par, by rw [hpath, List.length_cons]; omega⟩

/-- A visit that starts above a vertex and has fuel for the path records
every edge leaving that vertex. -/
theorem Desc.visit_covers (edges : List GroveEdge) (scene : SceneArena) {p v : Nat}
    {path : List Nat} (d : Desc (build edges) p v path) :
    ∀ (fuel : Nat) (seen : List Nat), (∀ x ∈ path, x ∉ seen) → path.Nodup →
      path.length ≤ fuel → ∀ e₀ ∈ edges, e₀.parent = p → ∀ s : GroveSort,
        e₀ ∈ recompTerm ((build edges).visit scene fuel seen v s) := by
  induction d with
  | here =>
    intro fuel seen notSeen _ len e₀ he₀ hp s
    cases fuel with
    | zero => cases len
    | succ fuel =>
      obtain ⟨sortOf, h⟩ := mem_recompTerm_visit (build edges) scene fuel seen p s
        (notSeen p (.head _)) (build_outgoing_parent edges p)
      exact (h e₀).mpr ⟨e₀, hp ▸ mem_build_outgoing he₀, .inl rfl⟩
  | @step v c e path one par ord tail ih =>
    intro fuel seen notSeen nd len e₀ he₀ hp s
    cases fuel with
    | zero => cases len
    | succ fuel =>
      obtain ⟨hvPath, ndPath⟩ := List.nodup_cons.mp nd
      obtain ⟨sortOf, h⟩ := mem_recompTerm_visit (build edges) scene fuel seen v s
        (notSeen v (.head _)) (build_outgoing_parent edges v)
      obtain ⟨heE, heC⟩ := build_singleParent one
      have below := ih fuel (v :: seen)
        (fun x hx hin => by
          rcases List.mem_cons.mp hin with heq | hin
          · exact hvPath (heq ▸ hx)
          · exact notSeen x (.tail _ hx) hin)
        ndPath (Nat.le_of_succ_le_succ len) e₀ he₀ hp (sortOf e.position)
      refine (h e₀).mpr ⟨e, par ▸ mem_build_outgoing heE, .inr ⟨?_, ?_⟩⟩
      · rw [heC]
        exact inlined_of_ordinary ord
      · rw [heC]
        exact below

end GroveIndex

theorem mem_decomposeForest {scene : SceneArena} {g : GroveGraphCrdt} {expected : GroveSort}
    {entry : Nat × GroveTerm} :
    entry ∈ decomposeForest scene g expected ↔
      ∃ v, (∃ e ∈ g.liveEdges, v = e.parent ∨ v = e.child) ∧
        (GroveIndex.build g.liveEdges).placement v ≠ .ordinary ∧
        entry = (v, (GroveIndex.build g.liveEdges).visit scene
          ((GroveIndex.build g.liveEdges).edgeCount + 1) [] v expected) := by
  simp only [decomposeForest, List.mem_filterMap, List.mem_eraseDups, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨v, hv, hm⟩
    refine ⟨v, hv, ?_⟩
    cases hp : (GroveIndex.build g.liveEdges).placement v <;> simp [hp] at hm ⊢ <;> exact hm.symm
  · rintro ⟨v, hv, ho, rfl⟩
    refine ⟨v, hv, ?_⟩
    cases hp : (GroveIndex.build g.liveEdges).placement v <;> simp [hp] at ho ⊢

/-- **Recomposability** (Adams et al., Theorem 3.18). Reading the edges
back out of the decomposed forest gives exactly the live edges of the graph:
for every scene, every graph and every expected sort, no live edge is lost to
a fuel bound or a path guard, and no edge is invented. -/
theorem recompose_decompose (scene : SceneArena) (g : GroveGraphCrdt) (expected : GroveSort)
    (e : GroveEdge) :
    e ∈ recompForest (decomposeForest scene g expected) ↔ g.liveEdge e = true := by
  rw [← GroveGraphCrdt.mem_liveEdges, recompForest, List.mem_flatMap]
  constructor
  · rintro ⟨entry, hentry, he⟩
    obtain ⟨v, _, _, rfl⟩ := mem_decomposeForest.mp hentry
    exact GroveIndex.visit_sound g.liveEdges scene _ _ _ _ e he
  · intro he
    obtain ⟨r, path, d, nd, notOrd, ⟨e', he', hr⟩, len⟩ :=
      GroveIndex.climb g.liveEdges e.parent g.liveEdges.length e.parent [e.parent] .here
        (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩) ⟨e, he, rfl⟩
        (by rw [List.length_singleton]; omega)
    refine ⟨_, mem_decomposeForest.mpr ⟨r, ⟨e', he', .inl hr.symm⟩, notOrd, rfl⟩, ?_⟩
    exact d.visit_covers g.liveEdges scene _ [] (fun _ _ h => by cases h) nd len e he rfl expected

/-- The decomposition of a replica's admitted graph recomposes to exactly
its live edges, for every digest function and every set of blocks. -/
theorem GroveReplica.recompose_decompose (H : GroveBlock → Nat) (root : GroveScene)
    (rep : GroveReplica) (scene : SceneArena) (expected : GroveSort) (e : GroveEdge) :
    e ∈ recompForest (decomposeForest scene (rep.effectiveGraph H root) expected) ↔
      (rep.effectiveGraph H root).liveEdge e = true :=
  BlenderGrove.recompose_decompose scene _ expected e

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
    decomposeGrove treeScene (insertAt leftEdge) 1 .meshGeometry =
      .node 1 unaryCtor [.via leftEdge (.node 2 leafCtor [])] := by rfl

theorem grove_local_preserves_edges :
    let g := (insertAt rightEdge).merge (insertAt leftEdge)
    decomposeGrove treeScene g 1 .meshGeometry =
      .node 1 unaryCtor [.localConflict [
        .via leftEdge (.node 2 leafCtor []), .via rightEdge (.node 3 leafCtor [])]] := by rfl

theorem grove_shared_detached :
    let g := (insertAt leftEdge).merge (insertAt ⟨2, 3, 0, 2⟩)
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
    let g := (insertAt leftEdge).merge (insertAt back)
    decomposeGrove unaryScene g 1 .meshGeometry = .node 1 unaryCtor [.unicycleRef 1 2] ∧
    decomposeForest unaryScene g .meshGeometry =
      [(2, .node 2 unaryCtor [.via back (.node 1 unaryCtor [.unicycleRef 1 2])])] :=
  ⟨rfl, rfl⟩

theorem grove_parallel_same_parent :
    let second : GroveEdge := { leftEdge with uid := 10 }
    let g := (insertAt leftEdge).merge (insertAt second)
    decomposeGrove treeScene g 1 .meshGeometry =
      .node 1 unaryCtor [.localConflict [
        .via leftEdge (.node 2 leafCtor []), .via second (.node 2 leafCtor [])]] ∧
      decomposeGrove unaryScene (g.merge (insertAt ⟨9, 2, 0, 1⟩)) 1 .meshGeometry =
        .node 1 unaryCtor [.localConflict [.unicycleRef 1 2, .unicycleRef 10 2]] :=
  ⟨rfl, rfl⟩

theorem grove_stale_schema_retains_edits :
    let stale := { treeScene with schemaChildSorts := fun _ => some [] }
    decomposeGrove stale (insertAt leftEdge) 1 .meshGeometry =
      .localConflict [.hole .meshGeometry, .via leftEdge (.node 2 leafCtor [])] := by rfl

theorem grove_sparse_extra_reference_retains_position :
    let bad : GroveEdge := { leftEdge with position := 1000000 }
    let g := (insertAt bad).merge (insertAt ⟨2, 3, 0, 2⟩)
    decomposeGrove treeScene g 1 .meshGeometry =
      .node 1 unaryCtor [.hole .meshGeometry, .via bad (.relocationRef 1 2)] := by rfl

set_option exponentiation.threshold 500 in
theorem grove_authorized_removal_leaves_hole :
    decomposeGrove treeScene
        (effectiveGraph demoDigest demoScene demoHistory) 1 .meshGeometry =
      .node 1 unaryCtor [.hole .meshGeometry] := by
  rfl

/-- The cut forest of a two-cycle, a relocation next to a local conflict,
and an out-of-arity edge all read back as their live edges. -/
theorem grove_recomposition_regressions :
    let back : GroveEdge := ⟨9, 2, 0, 1⟩
    let cyc := (insertAt leftEdge).merge (insertAt back)
    let moved := ((insertAt leftEdge).merge (insertAt ⟨2, 3, 0, 2⟩)).merge (insertAt ⟨5, 1, 0, 3⟩)
    let bad : GroveEdge := { leftEdge with position := 1000000 }
    recompForest (decomposeForest unaryScene cyc .meshGeometry) = [back, leftEdge] ∧
      recompForest (decomposeForest unaryScene moved .meshGeometry) =
        [leftEdge, ⟨5, 1, 0, 3⟩, ⟨2, 3, 0, 2⟩] ∧
      recompForest (decomposeForest treeScene (insertAt bad) .meshGeometry) = [bad] := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

end GroveExamples

end Aurora.OS.BlenderGrove

end
