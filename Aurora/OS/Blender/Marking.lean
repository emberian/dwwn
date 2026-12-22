module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.OS.Blender.Decomposition

/-!
# Bidirectional marking of scene terms

Adams et al. §5, instantiated with the first-order sorts of the scene arena.
A missing expected sort requests synthesis. An unknown result sort represents
recovery. In particular, a conflict never borrows the type of its first branch.
The marked term retains the context of every reference so a user can select
one occurrence and check the referenced tree against that occurrence's sort.
-/

public section

namespace Aurora.OS.BlenderGrove

/-- Inputs of a constructor are checked position by position. Alternatives at
one position inherit a single mode, including when that mode is synthesis. -/
inductive GroveModes where
  | inputs (sorts : List GroveSort)
  | alternatives (expected : Option GroveSort)

@[expose] def GroveModes.current : GroveModes → Option GroveSort
  | .inputs sorts => sorts.head?
  | .alternatives expected => expected

@[expose] def GroveModes.next : GroveModes → GroveModes
  | .inputs sorts => .inputs sorts.tail
  | .alternatives expected => .alternatives expected

/-- Marks are local. A result-sort mismatch and an arity mismatch can coexist
on the same node. Neither prevents checking the children. -/
inductive MarkedGroveTerm where
  | node (uid : Nat) (ctor : GroveCtorSig) (expected : Option GroveSort)
      (wrongSort wrongArity : Bool) (children : List MarkedGroveTerm)
  | hole (declared : GroveSort) (expected : Option GroveSort)
  | localConflict (expected : Option GroveSort) (branches : List MarkedGroveTerm)
  | relocationRef (edgeUid childVertex : Nat) (expected : Option GroveSort)
  | unicycleRef (cutEdgeUid vertex : Nat) (expected : Option GroveSort)
  | via (edge : GroveEdge) (body : MarkedGroveTerm)

@[expose] def groveSortMismatch (actual : GroveSort) : Option GroveSort → Bool
  | some expected => decide (actual ≠ expected)
  | none => false

mutual
  /-- Analyze with an expected sort or synthesize in its absence. A node
  with excess children still traverses them in synthetic mode. -/
  @[expose] def markWithMode : GroveTerm → Option GroveSort → MarkedGroveTerm
    | .node uid ctor children, mode =>
      .node uid ctor mode (groveSortMismatch ctor.resultSort mode)
        (decide (children.length ≠ ctor.childSorts.length))
        (markChildren children (.inputs ctor.childSorts))
    | .hole s, mode => .hole s mode
    | .localConflict branches, mode =>
      .localConflict mode (markChildren branches (.alternatives mode))
    | .relocationRef e v, mode => .relocationRef e v mode
    | .unicycleRef e v, mode => .unicycleRef e v mode
    | .via e t, mode => .via e (markWithMode t mode)

  @[expose] def markChildren : List GroveTerm → GroveModes → List MarkedGroveTerm
    | [], _ => []
    | t :: ts, modes => markWithMode t modes.current :: markChildren ts modes.next
end

@[expose] def markGrove (t : GroveTerm) (expected : GroveSort) : MarkedGroveTerm :=
  markWithMode t (some expected)

@[expose] def synthesizeGrove (t : GroveTerm) : MarkedGroveTerm :=
  markWithMode t none

namespace MarkedGroveTerm

/-- An inconsistent result is masked locally. Its original sort remains
available on the constructor for displaying the mismatch. -/
@[expose] def resultSort : MarkedGroveTerm → Option GroveSort
  | .node _ ctor _ wrongSort _ _ => if wrongSort then none else some ctor.resultSort
  | .via _ body => body.resultSort
  | _ => none

mutual
  /-- Count type and arity errors, and optionally unresolved structural issues.
  A hole or a reference alone is consistent with every expected sort. -/
  @[expose] def countIssues : MarkedGroveTerm → Bool → Nat
    | .node _ _ _ wrongSort wrongArity children, includeConflicts =>
      wrongSort.toNat + wrongArity.toNat + countChildren children includeConflicts
    | .via _ body, includeConflicts => body.countIssues includeConflicts
    | .localConflict _ branches, includeConflicts =>
      countChildren branches includeConflicts + includeConflicts.toNat
    | _, includeConflicts => includeConflicts.toNat

  @[expose] def countChildren : List MarkedGroveTerm → Bool → Nat
    | [], _ => 0
    | t :: ts, includeConflicts =>
      t.countIssues includeConflicts + countChildren ts includeConflicts
end

@[expose] def errorCount (t : MarkedGroveTerm) : Nat := t.countIssues true
@[expose] def typeErrorCount (t : MarkedGroveTerm) : Nat := t.countIssues false

mutual
  @[expose] def erase : MarkedGroveTerm → GroveTerm
    | .node uid ctor _ _ _ children => .node uid ctor (eraseChildren children)
    | .hole s _ => .hole s
    | .localConflict _ branches => .localConflict (eraseChildren branches)
    | .relocationRef e v _ => .relocationRef e v
    | .unicycleRef e v _ => .unicycleRef e v
    | .via e body => .via e body.erase

  @[expose] def eraseChildren : List MarkedGroveTerm → List GroveTerm
    | [] => []
    | t :: ts => t.erase :: eraseChildren ts
end

mutual
  /-- Independent judgment on the marked tree. At each node the recorded
  mode must match the context and both diagnostic flags must be exact. -/
  @[expose] def WellMarked : MarkedGroveTerm → Option GroveSort → Prop
    | .node _ ctor recorded wrongSort wrongArity children, mode =>
      recorded = mode ∧
      (wrongSort = true ↔ ∃ s, mode = some s ∧ ctor.resultSort ≠ s) ∧
      (wrongArity = true ↔ children.length ≠ ctor.childSorts.length) ∧
      WellMarkedChildren children (.inputs ctor.childSorts)
    | .hole _ recorded, mode => recorded = mode
    | .localConflict recorded branches, mode =>
      recorded = mode ∧ WellMarkedChildren branches (.alternatives mode)
    | .relocationRef _ _ recorded, mode => recorded = mode
    | .unicycleRef _ _ recorded, mode => recorded = mode
    | .via _ body, mode => body.WellMarked mode

  @[expose] def WellMarkedChildren : List MarkedGroveTerm → GroveModes → Prop
    | [], _ => True
    | t :: ts, modes => t.WellMarked modes.current ∧ WellMarkedChildren ts modes.next
end

end MarkedGroveTerm

open MarkedGroveTerm

theorem groveSortMismatch_exact (s : GroveSort) (mode : Option GroveSort) :
    groveSortMismatch s mode = true ↔ ∃ r, mode = some r ∧ s ≠ r := by
  cases mode <;> simp [groveSortMismatch]

mutual
  theorem markWithMode_exact : (t : GroveTerm) → (mode : Option GroveSort) →
      (markWithMode t mode).erase = t ∧ (markWithMode t mode).WellMarked mode
    | .node uid ctor ts, mode => by
      obtain ⟨he, hv, hl⟩ := markChildren_exact ts (.inputs ctor.childSorts)
      refine ⟨congrArg (GroveTerm.node uid ctor) he, rfl, groveSortMismatch_exact _ _, ?_, hv⟩
      change decide (ts.length ≠ ctor.childSorts.length) = true ↔
        (markChildren ts (.inputs ctor.childSorts)).length ≠ ctor.childSorts.length
      rw [hl, decide_eq_true_eq]
    | .hole _, _ => ⟨rfl, rfl⟩
    | .localConflict ts, mode => by
      obtain ⟨he, hv, _⟩ := markChildren_exact ts (.alternatives mode)
      exact ⟨congrArg GroveTerm.localConflict he, rfl, hv⟩
    | .relocationRef _ _, _ => ⟨rfl, rfl⟩
    | .unicycleRef _ _, _ => ⟨rfl, rfl⟩
    | .via e t, mode => by
      obtain ⟨he, hv⟩ := markWithMode_exact t mode
      exact ⟨congrArg (GroveTerm.via e) he, hv⟩

  theorem markChildren_exact : (ts : List GroveTerm) → (modes : GroveModes) →
      eraseChildren (markChildren ts modes) = ts ∧
      WellMarkedChildren (markChildren ts modes) modes ∧
      (markChildren ts modes).length = ts.length
    | [], _ => ⟨rfl, trivial, rfl⟩
    | t :: ts, modes => by
      obtain ⟨he, hv⟩ := markWithMode_exact t modes.current
      obtain ⟨hes, hvs, hl⟩ := markChildren_exact ts modes.next
      exact ⟨congr (congrArg List.cons he) hes, ⟨hv, hvs⟩, congrArg Nat.succ hl⟩
end

theorem markGrove_recovers : (t : GroveTerm) → (s : GroveSort) →
    (markGrove t s).resultSort = some s ∨ (markGrove t s).resultSort = none
  | .node _ ctor _, s => by
    by_cases h : ctor.resultSort = s
    · left
      simp [markGrove, markWithMode, resultSort, groveSortMismatch, h]
    · right
      simp [markGrove, markWithMode, resultSort, groveSortMismatch, h]
  | .via _ t, s => markGrove_recovers t s
  | .hole _, _ | .localConflict _, _ | .relocationRef _ _, _ | .unicycleRef _ _, _ =>
    Or.inr rfl

/-- Analysis is total and recovers locally at the unknown sort. Erasure retains
every position and every edge UID, even for malformed terms. -/
theorem markGrove_total (t : GroveTerm) (s : GroveSort) :
    ∃ m, markGrove t s = m ∧ m.erase = t ∧ m.WellMarked (some s) ∧
      (m.resultSort = some s ∨ m.resultSort = none) := by
  obtain ⟨he, hv⟩ := markWithMode_exact t (some s)
  exact ⟨markGrove t s, rfl, he, hv, markGrove_recovers t s⟩

/-- Constructor result sorts are inferred without using the shape of a
conflicted sibling or selecting a candidate inside a conflict. -/
@[expose] def GroveTerm.inferSort : GroveTerm → Option GroveSort
  | .node _ ctor _ => some ctor.resultSort
  | .via _ body => body.inferSort
  | _ => none

theorem synthesizeGrove_result : (t : GroveTerm) →
    (synthesizeGrove t).resultSort = t.inferSort
  | .via _ t => synthesizeGrove_result t
  | .node _ _ _ | .hole _ | .localConflict _ | .relocationRef _ _ | .unicycleRef _ _ => rfl

theorem synthesizeGrove_total (t : GroveTerm) :
    ∃ m, synthesizeGrove t = m ∧ m.erase = t ∧ m.WellMarked none ∧
      m.resultSort = t.inferSort := by
  obtain ⟨he, hv⟩ := markWithMode_exact t none
  exact ⟨synthesizeGrove t, rfl, he, hv, synthesizeGrove_result t⟩

/-! ## An independent static criterion for resolved scene syntax -/

mutual
  /-- Only constructor applications with exactly the specified sorts of
  subtrees and edge-labelled occurrences of such trees are resolved. -/
  @[expose] def CleanTree : GroveTerm → GroveSort → Prop
    | .node _ ctor children, expected =>
      ctor.resultSort = expected ∧ CleanInputs children ctor.childSorts
    | .via _ t, expected => CleanTree t expected
    | _, _ => False

  @[expose] def CleanInputs : List GroveTerm → List GroveSort → Prop
    | [], [] => True
    | t :: ts, s :: ss => CleanTree t s ∧ CleanInputs ts ss
    | _, _ => False
end

mutual
  theorem cleanTree_iff_zero_errors : (t : GroveTerm) → (s : GroveSort) →
      CleanTree t s ↔ (markGrove t s).errorCount = 0
    | .node _ ctor ts, s => by
      rw [CleanTree, cleanInputs_iff_zero_errors ts ctor.childSorts]
      simp only [markGrove, markWithMode, errorCount, countIssues, groveSortMismatch,
        Nat.add_eq_zero_iff, Bool.toNat_eq_zero, decide_eq_false_iff_not, ne_eq, Decidable.not_not,
        and_assoc]
    | .via _ t, s => cleanTree_iff_zero_errors t s
    | .localConflict ts, s => by
      change False ↔ countChildren (markChildren ts (.alternatives (some s))) true + 1 = 0
      exact ⟨False.elim, Nat.succ_ne_zero _⟩
    | .hole _, _ | .relocationRef _ _, _ | .unicycleRef _ _, _ =>
      ⟨False.elim, Nat.succ_ne_zero 0⟩

  theorem cleanInputs_iff_zero_errors : (ts : List GroveTerm) → (ss : List GroveSort) →
      CleanInputs ts ss ↔ ts.length = ss.length ∧
        countChildren (markChildren ts (.inputs ss)) true = 0
    | [], [] => by simp [CleanInputs, markChildren, countChildren]
    | [], _ :: _ | _ :: _, [] => by simp [CleanInputs]
    | t :: ts, s :: ss => by
      rw [CleanInputs, cleanTree_iff_zero_errors t s, cleanInputs_iff_zero_errors ts ss]
      simp only [markGrove, errorCount, List.length_cons, Nat.succ.injEq, markChildren,
        GroveModes.current, GroveModes.next, List.head?_cons, List.tail_cons, countChildren,
        Nat.add_eq_zero_iff, and_left_comm]
end

theorem cleanTree_marks_zero_errors {t : GroveTerm} {s : GroveSort} (h : CleanTree t s) :
    (markGrove t s).errorCount = 0 :=
  (cleanTree_iff_zero_errors t s).mp h

/-- The editor always works from live edges of the effective graph. -/
@[expose] def decomposeAndMarkGrove (scene : SceneArena) (g : GroveGraphCrdt)
    (root : Nat) (expected : GroveSort) : MarkedGroveTerm :=
  markGrove (decomposeGrove scene g root expected) expected

/-- All delivery orders yield the same well-marked term, including the
same children, conflict branches, reference contexts and edge identities. -/
theorem decomposeAndMarkGrove_total_and_deterministic (scene : SceneArena)
    {xs ys : List GroveEdit} (h : xs.Perm ys) (root : Nat) (expected : GroveSort) :
    ∃ m, decomposeAndMarkGrove scene (.ofEdits xs) root expected = m ∧
      decomposeAndMarkGrove scene (.ofEdits ys) root expected = m ∧
      m.erase = decomposeGrove scene (.ofEdits xs) root expected ∧
      m.WellMarked (some expected) ∧
      (m.resultSort = some expected ∨ m.resultSort = none) := by
  obtain ⟨m, hm, he, hv, hr⟩ := markGrove_total (decomposeGrove scene (.ofEdits xs) root expected) expected
  refine ⟨m, hm, ?_, he, hv, hr⟩
  unfold decomposeAndMarkGrove
  rw [← decomposeGrove_perm scene h root expected, hm]

@[expose] def GroveReplica.markRoot (H : GroveBlock → Nat) (origin : GroveScene)
    (state : GroveReplica) (scene : SceneArena) (root : Nat) (expected : GroveSort) : MarkedGroveTerm :=
  decomposeAndMarkGrove scene (state.effectiveGraph H origin) root expected

/-- The editor of a merged replica agrees with a single pass over the
union of both delivery histories, admitted under every revocation in either. -/
theorem GroveReplica.markRoot_merge (H : GroveBlock → Nat) (origin : GroveScene)
    (xs ys : List GroveBlock) (scene : SceneArena) (root : Nat) (expected : GroveSort) :
    ((GroveReplica.ofBlocks xs).merge (.ofBlocks ys)).markRoot H origin scene root expected =
      decomposeAndMarkGrove scene (BlenderGrove.effectiveGraph H origin (xs ++ ys)) root expected := by
  rw [markRoot, GroveReplica.effectiveGraph_merge_ofBlocks]

/-- A location constraint from Adams §5.2.5. Two occurrences of the same
vertex can have distinct expected sorts. They remain independently selectable
by their incoming edge UIDs. -/
structure GroveReference where
  edgeUid : Nat
  vertex : Nat
  expected : Option GroveSort
  deriving DecidableEq, Repr

namespace MarkedGroveTerm

mutual
  /-- Gather the reference contexts in traversal order without chasing cycles. -/
  @[expose] def collectReferences : MarkedGroveTerm → List GroveReference → List GroveReference
    | .node _ _ _ _ _ ts, acc | .localConflict _ ts, acc => collectChildReferences ts acc
    | .via _ t, acc => t.collectReferences acc
    | .relocationRef e v mode, acc | .unicycleRef e v mode, acc => ⟨e, v, mode⟩ :: acc
    | .hole _ _, acc => acc

  @[expose] def collectChildReferences :
      List MarkedGroveTerm → List GroveReference → List GroveReference
    | [], acc => acc
    | t :: ts, acc => t.collectReferences (collectChildReferences ts acc)
end

@[expose] def references (m : MarkedGroveTerm) : List GroveReference :=
  m.collectReferences []

end MarkedGroveTerm

/-- Provisional checking at one selected placement never modifies the graph.
A fallback sort is only needed to label a missing root during synthesis. -/
@[expose] def GroveReference.preview (r : GroveReference) (scene : SceneArena)
    (g : GroveGraphCrdt) (fallback : GroveSort) : MarkedGroveTerm :=
  markWithMode (decomposeGrove scene g r.vertex (r.expected.getD fallback)) r.expected

theorem GroveReference.preview_exact (r : GroveReference) (scene : SceneArena)
    (g : GroveGraphCrdt) (fallback : GroveSort) :
    (r.preview scene g fallback).erase =
      decomposeGrove scene g r.vertex (r.expected.getD fallback) ∧
    (r.preview scene g fallback).WellMarked r.expected :=
  markWithMode_exact _ _

/-- A workspace view includes disconnected roots. Synthesize each root before
the user chooses one of the available contexts for a preview. -/
@[expose] def GroveReplica.markForest (H : GroveBlock → Nat) (origin : GroveScene)
    (state : GroveReplica) (scene : SceneArena) (fallback : GroveSort) : List (Nat × MarkedGroveTerm) :=
  (decomposeForest scene (state.effectiveGraph H origin) fallback).map fun (v, t) =>
    (v, synthesizeGrove t)

theorem GroveReplica.markForest_erase (H : GroveBlock → Nat) (origin : GroveScene)
    (state : GroveReplica) (scene : SceneArena) (fallback : GroveSort) :
    ((state.markForest H origin scene fallback).map fun (v, t) => (v, t.erase)) =
      decomposeForest scene (state.effectiveGraph H origin) fallback := by
  rw [markForest, List.map_map]
  apply List.map_id''
  intro p
  exact congrArg (Prod.mk p.1) (markWithMode_exact p.2 none).1

/-- Marking forgets nothing the graph needs: erase the marks of the
workspace view and its edges are exactly the live edges of the admitted graph. -/
theorem GroveReplica.markForest_recomposes (H : GroveBlock → Nat) (origin : GroveScene)
    (state : GroveReplica) (scene : SceneArena) (fallback : GroveSort) (e : GroveEdge) :
    e ∈ recompForest ((state.markForest H origin scene fallback).map fun (v, t) => (v, t.erase)) ↔
      (state.effectiveGraph H origin).liveEdge e = true := by
  rw [GroveReplica.markForest_erase]
  exact GroveReplica.recompose_decompose H origin state scene fallback e

namespace GroveExamples

@[expose] def sceneLeaf (uid : Nat) (s : GroveSort) : GroveTerm :=
  .node uid ⟨default, [], s⟩ []

@[expose] def materialSlot (body : GroveTerm) : GroveTerm :=
  .node 1 ⟨default, [.materialShader], .meshGeometry⟩ [body]

theorem cleanTree_witness :
    CleanTree (materialSlot (.via leftEdge (sceneLeaf 2 .materialShader))) .meshGeometry := by
  exact ⟨rfl, ⟨rfl, trivial⟩, trivial⟩

theorem materialSlot_zero_errors :
    (markGrove (materialSlot (.via leftEdge (sceneLeaf 2 .materialShader))) .meshGeometry).errorCount = 0 :=
  cleanTree_marks_zero_errors cleanTree_witness

/-- Synthesis leaves the candidates independent. Checking the same conflict in
a material slot must detect the second branch's mismatch. -/
theorem grove_alternatives_mark_every_branch :
    let conflict := GroveTerm.localConflict [
      .via leftEdge (sceneLeaf 2 .materialShader), .via rightEdge (sceneLeaf 3 .timelineTrack)]
    (synthesizeGrove conflict).resultSort = none ∧
      (synthesizeGrove conflict).typeErrorCount = 0 ∧
      (markGrove (materialSlot conflict) .meshGeometry).typeErrorCount = 1 ∧
      (markGrove (materialSlot conflict) .meshGeometry).errorCount = 2 := by decide

/-- Recovery continues past the first bad arity. The excess child has
a missing input of its own. Holes and both kinds of references remain distinct. -/
theorem grove_bad_arity_and_references :
    let t := GroveTerm.node 1 ⟨default, [], .meshGeometry⟩ [
      .hole .proofGoalDag, .relocationRef 8 2, .unicycleRef 7 3,
      .node 4 ⟨default, [.materialShader], .meshGeometry⟩ []]
    (markGrove t .timelineTrack).resultSort = none ∧
      (markGrove t .timelineTrack).typeErrorCount = 3 ∧
      (markGrove t .timelineTrack).errorCount = 6 := by decide

theorem grove_preserves_reference_contexts :
    let t := GroveTerm.node 1 ⟨default, [.materialShader, .timelineTrack], .meshGeometry⟩
      [.relocationRef 8 2, .relocationRef 9 2]
    (synthesizeGrove t).references =
      [⟨8, 2, some .materialShader⟩, ⟨9, 2, some .timelineTrack⟩] := by decide

/-- Trace two concurrent edits from the canonical CRDT traversal through
the scene arena. The extra issue is the local conflict itself. -/
theorem grove_scene_marks_after_merge :
    let a := insertAt leftEdge
    let b := insertAt rightEdge
    (decomposeAndMarkGrove treeScene a 1 .meshGeometry).errorCount = 0 ∧
      (decomposeAndMarkGrove treeScene (b.merge a) 1 .meshGeometry).errorCount = 1 ∧
      (decomposeAndMarkGrove treeScene (b.merge a) 1 .meshGeometry).typeErrorCount = 0 := by
  dsimp only [decomposeAndMarkGrove]
  rw [grove_tree_resolves_cam, grove_local_preserves_edges]
  decide

end GroveExamples

end Aurora.OS.BlenderGrove

end
