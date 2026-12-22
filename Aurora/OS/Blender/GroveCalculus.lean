module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Std.Data.ExtTreeSet

@[expose] public section

namespace Aurora.OS.BlenderGrove

/-! ## 4. Grove patches and live conflicts (Adams et al., §§2.4, 3.1) -/

open Std

/-- A location is a parent and a position in its constructor. Distinct UIDs
allow parallel edges even when the two locations and both children agree. -/
structure GroveEdge where
  uid      : Nat
  parent   : Nat
  position : Nat
  child    : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Both addition and deletion name the grant under which they are made, by the
digest of the grant's block (`GroveAuthority`). The edge identity is stable
across removal by a different principal. An edit carries no clock: when it
happened is decided by the block history (`GroveHistory`). -/
structure GroveEdit where
  edge   : GroveEdge
  remove : Bool
  grant  : Nat
  deriving DecidableEq

/-- Ordered finite support. The key includes every field, so two removers'
tombstones for the same edge under different grants stay distinct. -/
def GroveEdit.key (x : GroveEdit) : List Nat :=
  [x.edge.uid, x.edge.parent, x.edge.position, x.edge.child, x.remove.toNat, x.grant]

theorem GroveEdit.key_injective {x y : GroveEdit} (h : x.key = y.key) : x = y := by
  rcases x with ⟨⟨_, _, _, _⟩, d, _⟩
  rcases y with ⟨⟨_, _, _, _⟩, e, _⟩
  simp only [GroveEdit.key, List.cons.injEq, and_true] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, hde, rfl⟩
  cases d <;> cases e <;> first | rfl | contradiction

instance : LawfulEqCmp (compareOn GroveEdit.key) where
  eq_of_compare {x y} h := by
    change compare x.key y.key = .eq at h
    rw [compare_eq_iff_eq] at h
    exact GroveEdit.key_injective h

/-- A finite set of graph patches. Vertices are identified by the endpoints
of realized edges and survive relocation. Tombstones never disappear here. -/
structure GroveGraphCrdt where
  edits : ExtTreeSet GroveEdit (compareOn GroveEdit.key)

namespace GroveGraphCrdt

def patch (op : GroveEdit) : GroveGraphCrdt := ⟨{op}⟩

def merge (a b : GroveGraphCrdt) : GroveGraphCrdt := ⟨a.edits ∪ b.edits⟩

theorem merge_comm (a b : GroveGraphCrdt) : a.merge b = b.merge a := by
  apply congrArg GroveGraphCrdt.mk
  apply ExtTreeSet.ext_mem
  intro e
  simp only [ExtTreeSet.mem_union_iff, or_comm]

theorem merge_assoc (a b c : GroveGraphCrdt) :
    (a.merge b).merge c = a.merge (b.merge c) := by
  unfold merge
  apply congrArg GroveGraphCrdt.mk
  apply ExtTreeSet.ext_mem
  intro e
  simp only [ExtTreeSet.mem_union_iff, or_assoc]

theorem merge_idem (a : GroveGraphCrdt) : a.merge a = a := by
  suffices a.edits ∪ a.edits = a.edits from congrArg GroveGraphCrdt.mk this
  apply ExtTreeSet.ext_mem
  intro e
  simp only [ExtTreeSet.mem_union_iff, or_self]

/-- Reject ambiguous reuse of a UID for different coordinates. A tombstone
also blocks any subsequent insertion of the same UID, in either merge order. -/
def blocked (g : GroveGraphCrdt) (e : GroveEdge) : Bool :=
  g.edits.toList.any fun op =>
    op.edge.uid == e.uid && (op.remove || decide (op.edge ≠ e))

def liveEdge (g : GroveGraphCrdt) (e : GroveEdge) : Bool :=
  (g.edits.toList.any fun op => decide (op.edge = e) && !op.remove) && !g.blocked e

def liveEdges (g : GroveGraphCrdt) : List GroveEdge :=
  ((g.edits.toList.map (·.edge)).eraseDups).filter g.liveEdge

theorem mem_liveEdges (g : GroveGraphCrdt) (e : GroveEdge) :
    e ∈ g.liveEdges ↔ g.liveEdge e = true := by
  rw [liveEdges, List.mem_filter, List.mem_eraseDups, List.mem_map]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  simp only [liveEdge, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨op, hop, he, _⟩, _⟩ := h
  exact ⟨op, hop, he⟩

/-- A single admitted deletion excludes every payload using that UID,
even if another replica simultaneously inserts a different payload. -/
theorem tombstone_blocks (g : GroveGraphCrdt) (op : GroveEdit)
    (hm : op ∈ g.edits) (hd : op.remove = true)
    (e : GroveEdge) (hu : e.uid = op.edge.uid) : g.liveEdge e = false := by
  have h : g.blocked e = true := by
    apply List.any_eq_true.mpr
    exact ⟨op, ExtTreeSet.mem_toList.mpr hm, by simp only [hd, hu, beq_self_eq_true, Bool.true_or, Bool.and_self]⟩
  simp only [liveEdge, h, Bool.not_true, Bool.and_false]

theorem live_uid_unique (g : GroveGraphCrdt) (e f : GroveEdge)
    (he : g.liveEdge e = true) (hf : g.liveEdge f = true) (hUid : e.uid = f.uid) : e = f := by
  simp only [liveEdge, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at he hf
  obtain ⟨⟨op, hop, hEdge, _⟩, _⟩ := he
  by_cases h : e = f
  · exact h
  · have hb : g.blocked f = true := by
      apply List.any_eq_true.mpr
      exact ⟨op, hop, by simp only [hEdge, hUid, beq_self_eq_true, decide_eq_true h,
        Bool.or_true, Bool.and_self]⟩
    exact absurd hb (by rw [hf.2]; decide)

/-- Distinct edges, not distinct child values, are the units of conflict. -/
def hasTwo (edges : List GroveEdge) (atLocation : GroveEdge → Bool) : Bool :=
  edges.any fun a => atLocation a && edges.any fun b => atLocation b && a.uid != b.uid

/-- The conflict detector is exact for any location or child query. -/
theorem hasTwo_live_iff (g : GroveGraphCrdt) (test : GroveEdge → Bool) :
    hasTwo g.liveEdges test = true ↔ ∃ e f, g.liveEdge e = true ∧ g.liveEdge f = true ∧
      test e = true ∧ test f = true ∧ e.uid ≠ f.uid := by
  simp only [hasTwo, List.any_eq_true, mem_liveEdges, Bool.and_eq_true, bne_iff_ne]
  constructor
  · rintro ⟨e, he, hte, f, hf, htf, hne⟩
    exact ⟨e, f, he, hf, hte, htf, hne⟩
  · rintro ⟨e, f, he, hf, hte, htf, hne⟩
    exact ⟨e, he, hte, f, hf, htf, hne⟩

def localConflict (g : GroveGraphCrdt) (parent position : Nat) : Bool :=
  hasTwo g.liveEdges fun e => e.parent == parent && e.position == position

/-- Adams et al., Def. 3.3 counts *vertices* in the parent set. Parallel
incoming edges from one parent still count as one, even across positions.
A single comparison against the head suffices for each remaining edge. -/
def divergentParents : List GroveEdge → Bool
  | [] => false
  | e :: es => es.any fun f => e.parent != f.parent

theorem divergentParents_iff (incoming : List GroveEdge) :
    divergentParents incoming = true ↔
      ∃ e ∈ incoming, ∃ f ∈ incoming, e.parent ≠ f.parent := by
  cases incoming with
  | nil => simp [divergentParents]
  | cons e es =>
    simp only [divergentParents, List.any_eq_true, bne_iff_ne]
    constructor
    · rintro ⟨f, hf, h⟩
      exact ⟨e, .head _, f, .tail _ hf, h⟩
    · rintro ⟨x, hx, y, hy, hne⟩
      have other : ∃ z ∈ e :: es, e.parent ≠ z.parent := by
        by_cases h : e.parent = x.parent
        · exact ⟨y, hy, fun he => hne (h.symm.trans he)⟩
        · exact ⟨x, hx, h⟩
      obtain ⟨z, hz, hd⟩ := other
      rcases List.mem_cons.mp hz with rfl | ht
      · exact absurd rfl hd
      · exact ⟨z, ht, hd⟩

def multiParentConflict (g : GroveGraphCrdt) (child : Nat) : Bool :=
  divergentParents (g.liveEdges.filter fun e => e.child == child)

theorem multiParentConflict_iff (g : GroveGraphCrdt) (child : Nat) :
    g.multiParentConflict child = true ↔
      ∃ e, (g.liveEdge e = true ∧ e.child = child) ∧
      ∃ f, (g.liveEdge f = true ∧ f.child = child) ∧ e.parent ≠ f.parent := by
  simp only [multiParentConflict, divergentParents_iff, List.mem_filter, mem_liveEdges, beq_iff_eq]

/-- Bounded breadth-first search for a nonempty return path. A shortest
cycle through a vertex uses at most one traversal of each live edge. -/
def returnsTo (edges : List GroveEdge) (start : Nat) :
    Nat → List Nat → Bool
  | 0, _ => false
  | fuel + 1, frontier =>
    let next := ((edges.filter fun e => frontier.contains e.parent).map (·.child)).eraseDups
    next.contains start || (!next.isEmpty && returnsTo edges start fuel next)

def cyclicConflict (g : GroveGraphCrdt) (vertex : Nat) : Bool :=
  let edges := g.liveEdges
  returnsTo edges vertex edges.length [vertex]

/-- A cycle that survives the first decomposition step, which cuts all
incoming edges at relocation conflicts, is a disconnected unicycle. -/
def unicyclicConflict (g : GroveGraphCrdt) (vertex : Nat) : Bool :=
  let live := g.liveEdges
  let edges := live.filter fun e => !divergentParents (live.filter fun f => f.child == e.child)
  returnsTo edges vertex edges.length [vertex]

/-- On a graph with no relocation conflicts, the residual cycle test
agrees with the full test. Parallel edges from one parent are permitted. -/
theorem unicyclicConflict_of_unique_parents (g : GroveGraphCrdt) (vertex : Nat)
    (unique : ∀ e ∈ g.liveEdges, g.multiParentConflict e.child = false) :
    g.unicyclicConflict vertex = g.cyclicConflict vertex := by
  have kept : (g.liveEdges.filter fun e => !g.multiParentConflict e.child) = g.liveEdges :=
    List.filter_eq_self.mpr fun e he => by simp only [unique e he, Bool.not_false]
  unfold multiParentConflict at kept
  simp only [unicyclicConflict, kept, cyclicConflict]

private theorem any_merge (a b : GroveGraphCrdt) (p : GroveEdit → Bool) :
    (a.merge b).edits.toList.any p = (a.edits.toList.any p || b.edits.toList.any p) := by
  apply Bool.eq_iff_iff.mpr
  simp only [merge, List.any_eq_true, ExtTreeSet.mem_toList, ExtTreeSet.mem_union_iff,
    Bool.or_eq_true, or_and_right, exists_or]

theorem live_merge_left (a b : GroveGraphCrdt) (e : GroveEdge)
    (ha : a.liveEdge e = true) (hb : b.blocked e = false) :
    (a.merge b).liveEdge e = true := by
  unfold liveEdge at ha ⊢
  unfold blocked at ha hb ⊢
  rw [any_merge, any_merge, hb, Bool.or_false]
  rw [Bool.and_eq_true] at ha
  rw [ha.1, Bool.true_or, ha.2, Bool.and_self]

/-- Patches to other identifiers never change whether an edge is live. This
is what makes an edge identifier the right object for a grant to range over. -/
theorem liveEdge_merge_of_uid_ne (a b : GroveGraphCrdt) (e : GroveEdge)
    (other : ∀ op ∈ b.edits, op.edge.uid ≠ e.uid) : (a.merge b).liveEdge e = a.liveEdge e := by
  have none : ∀ p : GroveEdit → Bool, (∀ op, p op = true → op.edge.uid = e.uid) →
      b.edits.toList.any p = false := by
    intro p hp
    apply List.any_eq_false.mpr
    intro op hop h
    exact other op (ExtTreeSet.mem_toList.mp hop) (hp op h)
  unfold liveEdge blocked
  rw [any_merge, any_merge, none _ fun op h => ?_, none _ fun op h => ?_, Bool.or_false,
    Bool.or_false]
  · exact beq_iff_eq.mp ((Bool.and_eq_true _ _).mp h).1
  · rw [of_decide_eq_true ((Bool.and_eq_true _ _).mp h).1]

/-- Two branches at one location survive convergence unless the other replica
supplies a tombstone or an inconsistent UID for one of them. -/
theorem grove_preserves_conflicting_branches (a b : GroveGraphCrdt) (e f : GroveEdge)
    (he : a.liveEdge e = true) (hf : b.liveEdge f = true)
    (hb : b.blocked e = false) (ha : a.blocked f = false)
    (hu : e.uid ≠ f.uid) (hp : e.parent = f.parent) (hs : e.position = f.position) :
    (a.merge b).localConflict e.parent e.position = true := by
  have hf' := live_merge_left b a f hf ha
  rw [merge_comm b a] at hf'
  rw [localConflict, hasTwo_live_iff]
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨e, f, live_merge_left a b e he hb, hf', ⟨rfl, rfl⟩, ⟨hp.symm, hs.symm⟩, hu⟩

end GroveGraphCrdt


namespace GroveGraphCrdt

theorem ext_mem {a b : GroveGraphCrdt} (h : ∀ op, op ∈ a.edits ↔ op ∈ b.edits) : a = b := by
  cases a
  cases b
  exact congrArg GroveGraphCrdt.mk (ExtTreeSet.ext_mem h)

/-- Delivery histories normalize to the same finite set used by merge.
Branch order follows the canonical traversal of this set. -/
def ofEdits (xs : List GroveEdit) : GroveGraphCrdt :=
  ⟨.ofList xs (compareOn GroveEdit.key)⟩

theorem mem_ofEdits {xs : List GroveEdit} {op : GroveEdit} :
    op ∈ (ofEdits xs).edits ↔ op ∈ xs := by
  simp only [ofEdits, ExtTreeSet.mem_ofList, List.contains_iff_mem]

theorem ofEdits_congr {xs ys : List GroveEdit} (h : ∀ op, op ∈ xs ↔ op ∈ ys) :
    ofEdits xs = ofEdits ys :=
  ext_mem fun op => by rw [mem_ofEdits, mem_ofEdits, h]

theorem ofEdits_perm {xs ys : List GroveEdit} (h : xs.Perm ys) :
    ofEdits xs = ofEdits ys :=
  ofEdits_congr fun _ => h.mem_iff

end GroveGraphCrdt

/-! ## Executable regressions -/

namespace GroveExamples

def leftEdge : GroveEdge := ⟨1, 1, 0, 2⟩
def rightEdge : GroveEdge := ⟨2, 1, 0, 3⟩
def insertAt (edge : GroveEdge) : GroveGraphCrdt :=
  .patch ⟨edge, false, 7⟩

theorem grove_local_conflict_converges :
    let a := insertAt leftEdge
    let b := insertAt rightEdge
    a.localConflict 1 0 = false ∧ b.localConflict 1 0 = false ∧
      (a.merge b).localConflict 1 0 = true ∧
      (a.merge b).liveEdge leftEdge = true ∧ (a.merge b).liveEdge rightEdge = true ∧
      a.merge b = b.merge a := by
  refine ⟨?_, ?_, ?_, ?_, ?_, GroveGraphCrdt.merge_comm _ _⟩ <;> decide

theorem grove_parallel_edges_and_tombstone :
    let a := insertAt leftEdge
    let b := insertAt { leftEdge with uid := 2 }
    let removal := GroveGraphCrdt.patch ⟨leftEdge, true, 8⟩
    (a.merge b).localConflict 1 0 = true ∧
      ((a.merge b).merge removal).localConflict 1 0 = false ∧
      ((a.merge removal).merge a).liveEdge leftEdge = false := by decide

/-- Distinct edge UIDs compete at a location. Their common parent is
unique, so a cycle through that location still needs a unicycle cut. -/
theorem grove_parallel_edges_on_cycle :
    let a := insertAt leftEdge
    let b := insertAt { leftEdge with uid := 2 }
    let back := insertAt ⟨3, 2, 0, 1⟩
    let g := (a.merge b).merge back
    g.localConflict 1 0 = true ∧ g.multiParentConflict 2 = false ∧
      g.unicyclicConflict 1 = true ∧ g.unicyclicConflict 2 = true := by decide

theorem grove_relocation_and_cycle :
    let a := insertAt leftEdge
    let b := insertAt ⟨2, 3, 0, 2⟩
    let c := insertAt ⟨3, 2, 0, 1⟩
    (a.merge b).multiParentConflict 2 = true ∧
      (a.merge b).cyclicConflict 2 = false ∧
      (a.merge c).unicyclicConflict 1 = true ∧
      ((a.merge b).merge c).cyclicConflict 1 = true ∧
      ((a.merge b).merge c).unicyclicConflict 1 = false := by decide

end GroveExamples

end Aurora.OS.BlenderGrove

end
