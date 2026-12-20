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

/-- A vector timestamp *after* the sender increments its own component
(Weidner et al., Remark 2.4). Trailing zeroes are implicit. The delivery
layer must authenticate the sender and its history. The type rules out zero dots. -/
structure CausalStamp where
  replica : Nat
  seen    : List Nat
  positive : 0 < seen[replica]?.getD 0
  deriving DecidableEq

namespace CausalStamp

def get (s : CausalStamp) (k : Nat) : Nat := s.seen[k]?.getD 0

theorem self_positive (s : CausalStamp) : 0 < s.get s.replica := s.positive

/-- Validate an incoming timestamp without silently incrementing or repairing it. -/
def ofVector? (replica : Nat) (seen : List Nat) : Option CausalStamp :=
  if h : 0 < seen[replica]?.getD 0 then some ⟨replica, seen, h⟩ else none

/-- The validator is complete and preserves every coordinate, including
trailing zeroes and the identity of the issuing replica. -/
theorem ofVector_roundtrip (stamp : CausalStamp) :
    ofVector? stamp.replica stamp.seen = some stamp := by
  unfold ofVector?
  rw [dite_eq_left stamp.positive]

def initial (replica : Nat) : CausalStamp :=
  ⟨replica, List.replicate replica 0 ++ [1], by
    rw [List.getElem?_append_right (by rw [List.length_replicate]; exact Nat.le_refl _),
        List.length_replicate, Nat.sub_self]
    exact Nat.zero_lt_succ _⟩

def sameDot (a b : CausalStamp) : Bool :=
  a.replica == b.replica && a.get a.replica == b.get b.replica

/-- Linear scan of the left support, zero-extending the right clock.
No coordinate outside the left support can violate the upper bound. -/
def vectorLe : List Nat → List Nat → Bool
  | [], _ => true
  | x :: xs, ys => decide (x ≤ ys.headD 0) && vectorLe xs ys.tail

theorem vectorLe_iff (xs ys : List Nat) :
    vectorLe xs ys = true ↔ ∀ k : Nat, xs[k]?.getD 0 ≤ ys[k]?.getD 0 := by
  induction xs generalizing ys with
  | nil => exact ⟨fun _ _ => Nat.zero_le _, fun _ => rfl⟩
  | cons x xs ih =>
    rw [vectorLe, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨h, hs⟩ k
      cases k with
      | zero => cases ys <;> exact h
      | succ i => cases ys <;> exact hs i
    · intro h
      cases ys <;> exact ⟨h 0, fun i => h (i + 1)⟩

/-- A failed scan yields an actual offending coordinate. -/
theorem vectorLe_false_iff (xs ys : List Nat) :
    vectorLe xs ys = false ↔ ∃ k : Nat, ys[k]?.getD 0 < xs[k]?.getD 0 := by
  refine ⟨?_, fun ⟨k, hk⟩ => Bool.eq_false_iff.mpr fun h =>
    Nat.not_le_of_lt hk ((vectorLe_iff xs ys).mp h k)⟩
  induction xs generalizing ys with
  | nil => simp only [vectorLe, Bool.true_eq_false, false_implies]
  | cons x xs ih =>
    rw [vectorLe, Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le]
    rintro (h | hs)
    · cases ys <;> exact ⟨0, h⟩
    · obtain ⟨k, hk⟩ := ih _ hs
      cases ys <;> exact ⟨k + 1, hk⟩

def before (a b : CausalStamp) : Bool :=
  vectorLe a.seen b.seen && !vectorLe b.seen a.seen

def concurrent (a b : CausalStamp) : Bool :=
  !vectorLe a.seen b.seen && !vectorLe b.seen a.seen

theorem before_iff (a b : CausalStamp) :
    a.before b = true ↔ (∀ k, a.get k ≤ b.get k) ∧ ∃ k, a.get k < b.get k := by
  simp only [before, vectorLe_iff, Bool.and_eq_true, Bool.not_eq_true', vectorLe_false_iff, get]

theorem concurrent_iff (a b : CausalStamp) :
    a.concurrent b = true ↔ (∃ k, b.get k < a.get k) ∧ ∃ k, a.get k < b.get k := by
  simp only [concurrent, Bool.and_eq_true, Bool.not_eq_true', vectorLe_false_iff, get]

theorem before_trans {a b c : CausalStamp} (hab : a.before b = true) (hbc : b.before c = true) :
    a.before c = true := by
  obtain ⟨ab, k, hk⟩ := (before_iff a b).mp hab
  have bc := ((before_iff b c).mp hbc).1
  exact (before_iff _ _).mpr ⟨fun i => Nat.le_trans (ab i) (bc i),
    k, Nat.lt_of_lt_of_le hk (bc k)⟩

end CausalStamp

theorem causalStamp_before_asymmetric (a b : CausalStamp) (h : a.before b = true) :
    ¬ b.before a = true := by
  obtain ⟨k, hk⟩ := ((CausalStamp.before_iff a b).mp h).2
  exact fun h' => Nat.not_le_of_lt hk (((CausalStamp.before_iff b a).mp h').1 k)

/-- Both addition and deletion carry the grant and time of the *operation*.
The edge identity is stable across removal by a different principal. -/
structure GroveEdit where
  edge   : GroveEdge
  remove : Bool
  grant  : Nat
  stamp  : CausalStamp
  deriving DecidableEq

/-- Ordered finite support. The key includes every field, so two removers'
independent tombstones for the same edge cannot overwrite each other. -/
def GroveEdit.key (x : GroveEdit) : List Nat :=
  x.edge.uid :: x.edge.parent :: x.edge.position :: x.edge.child ::
  x.remove.toNat :: x.grant :: x.stamp.replica :: x.stamp.seen

instance : LawfulEqCmp (compareOn GroveEdit.key) where
  eq_of_compare {x y} h := by
    change compare x.key y.key = .eq at h
    rw [compare_eq_iff_eq] at h
    rcases x with ⟨⟨_, _, _, _⟩, d, _, ⟨_, _, _⟩⟩
    rcases y with ⟨⟨_, _, _, _⟩, e, _, ⟨_, _, _⟩⟩
    simp only [GroveEdit.key, List.cons.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, hde, rfl, rfl, rfl⟩
    cases d <;> cases e <;> first | rfl | contradiction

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

/-! ## 5. Concurrent revocation action (Weidner et al., §3.1) -/

structure GrantRevocation where
  grant : Nat
  stamp : CausalStamp
  deriving DecidableEq

def GrantRevocation.key (r : GrantRevocation) : List Nat :=
  r.grant :: r.stamp.replica :: r.stamp.seen

instance : LawfulEqCmp (compareOn GrantRevocation.key) where
  eq_of_compare {x y} h := by
    change compare x.key y.key = .eq at h
    rw [compare_eq_iff_eq] at h
    rcases x with ⟨_, ⟨_, _, _⟩⟩
    rcases y with ⟨_, ⟨_, _, _⟩⟩
    simp only [GrantRevocation.key, List.cons.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl

/-- Under a revoked grant, only events strictly preceding the revocation
survive. Reject reuse of the same event dot with a different context.
The same policy applies to both additions and tombstones. -/
def GrantRevocation.allows (r : GrantRevocation) (op : GroveEdit) : Bool :=
  op.grant != r.grant || (!r.stamp.sameDot op.stamp && op.stamp.before r.stamp)

theorem GrantRevocation.allows_iff (r : GrantRevocation) (op : GroveEdit) :
    r.allows op = true ↔ (op.grant = r.grant →
      r.stamp.sameDot op.stamp = false ∧ op.stamp.before r.stamp = true) := by
  by_cases h : op.grant = r.grant
  · simp only [allows, h, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
      true_implies]
  · simp [allows, h]

structure RevocationSet where
  events : ExtTreeSet GrantRevocation (compareOn GrantRevocation.key)

namespace RevocationSet

def merge (a b : RevocationSet) : RevocationSet := ⟨a.events ∪ b.events⟩

def allows (r : RevocationSet) (op : GroveEdit) : Bool :=
  r.events.toList.all fun rev => rev.allows op

theorem merge_comm (a b : RevocationSet) : a.merge b = b.merge a := by
  apply congrArg RevocationSet.mk
  apply ExtTreeSet.ext_mem
  intro e
  simp only [ExtTreeSet.mem_union_iff, or_comm]

theorem merge_assoc (a b c : RevocationSet) :
    (a.merge b).merge c = a.merge (b.merge c) := by
  unfold merge
  apply congrArg RevocationSet.mk
  apply ExtTreeSet.ext_mem
  intro e
  simp only [ExtTreeSet.mem_union_iff, or_assoc]

theorem merge_idem (a : RevocationSet) : a.merge a = a := by
  suffices a.events ∪ a.events = a.events from congrArg RevocationSet.mk this
  apply ExtTreeSet.ext_mem
  intro e
  simp only [ExtTreeSet.mem_union_iff, or_self]

theorem allows_merge (a b : RevocationSet) (op : GroveEdit) :
    (a.merge b).allows op = (a.allows op && b.allows op) := by
  apply Bool.eq_iff_iff.mpr
  simp only [allows, merge, List.all_eq_true, ExtTreeSet.mem_toList, ExtTreeSet.mem_union_iff,
    Bool.and_eq_true, or_imp, forall_and]

end RevocationSet

/-- The action filters operations, including the remover's own tombstones.
The edge's original author has no role in deciding a removal's authority. -/
def revokeAction (r : RevocationSet) (g : GroveGraphCrdt) : GroveGraphCrdt :=
  ⟨g.edits.filter r.allows⟩

theorem mem_revokeAction (op : GroveEdit) (r : RevocationSet) (g : GroveGraphCrdt) :
    op ∈ (revokeAction r g).edits ↔ op ∈ g.edits ∧ r.allows op = true := by
  unfold revokeAction
  rw [← ExtTreeSet.mem_toList, ExtTreeSet.toList_filter, List.mem_filter, ExtTreeSet.mem_toList]

/-- An unauthorized patch has no effect at all, even on the tombstone set. -/
theorem revokeAction_rejects_denied_patch (r : RevocationSet) (g : GroveGraphCrdt)
    (op : GroveEdit) (h : r.allows op = false) :
    revokeAction r (g.merge (.patch op)) = revokeAction r g := by
  suffices he : (revokeAction r (g.merge (.patch op))).edits =
      (revokeAction r g).edits from congrArg GroveGraphCrdt.mk he
  apply ExtTreeSet.ext_mem
  intro x
  simp only [mem_revokeAction, GroveGraphCrdt.merge, ExtTreeSet.mem_union_iff,
    GroveGraphCrdt.patch, ExtTreeSet.singleton_eq_insert, ExtTreeSet.mem_insert,
    ExtTreeSet.not_mem_empty, or_false]
  constructor
  · rintro ⟨hx | hx, ok⟩
    · exact ⟨hx, ok⟩
    · have eq : op = x := LawfulEqCmp.eq_of_compare hx
      rw [← eq, h] at ok
      contradiction
  · exact fun ⟨hx, ok⟩ => ⟨Or.inl hx, ok⟩

theorem revokeAction_distrib (r : RevocationSet) (a b : GroveGraphCrdt) :
    revokeAction r (a.merge b) = (revokeAction r a).merge (revokeAction r b) := by
  suffices he : (revokeAction r (a.merge b)).edits =
      (revokeAction r a).edits ∪ (revokeAction r b).edits from congrArg GroveGraphCrdt.mk he
  apply ExtTreeSet.ext_mem
  intro e
  rw [mem_revokeAction, GroveGraphCrdt.merge]
  simp only [ExtTreeSet.mem_union_iff, mem_revokeAction, or_and_right]

theorem revokeAction_comp (r s : RevocationSet) (g : GroveGraphCrdt) :
    revokeAction (r.merge s) g = revokeAction r (revokeAction s g) := by
  suffices he : (revokeAction (r.merge s) g).edits =
      (revokeAction r (revokeAction s g)).edits from congrArg GroveGraphCrdt.mk he
  apply ExtTreeSet.ext_mem
  intro e
  simp only [mem_revokeAction, RevocationSet.allows_merge, Bool.and_eq_true,
    and_left_comm, and_comm]

/-- Every state is already normalized under its ACL. This makes the
semidirect merge idempotent even as an equality of concrete states. -/
structure SemidirectGsp where
  effectiveGraph : GroveGraphCrdt
  acl            : RevocationSet
  stable         : revokeAction acl effectiveGraph = effectiveGraph

namespace SemidirectGsp

def ofGraph (g : GroveGraphCrdt) (r : RevocationSet) : SemidirectGsp where
  effectiveGraph := revokeAction r g
  acl := r
  stable := by rw [← revokeAction_comp, RevocationSet.merge_idem]

def merge (a b : SemidirectGsp) : SemidirectGsp :=
  ofGraph (a.effectiveGraph.merge b.effectiveGraph) (a.acl.merge b.acl)

theorem effectiveGraph_merge_eq (a b : SemidirectGsp) :
    (a.merge b).effectiveGraph =
      (revokeAction b.acl a.effectiveGraph).merge (revokeAction a.acl b.effectiveGraph) := by
  change revokeAction (a.acl.merge b.acl) (a.effectiveGraph.merge b.effectiveGraph) = _
  rw [revokeAction_distrib]
  congr 1
  · rw [RevocationSet.merge_comm, revokeAction_comp, a.stable]
  · rw [revokeAction_comp, b.stable]

/-- Normalizing each operand before merge gives the same result as applying
all revocations once to the union of both operation histories. -/
theorem merge_ofGraph (x y : GroveGraphCrdt) (r s : RevocationSet) :
    ((ofGraph x r).merge (ofGraph y s)).effectiveGraph =
      revokeAction (r.merge s) (x.merge y) := by
  rw [effectiveGraph_merge_eq]
  change (revokeAction s (revokeAction r x)).merge (revokeAction r (revokeAction s y)) = _
  rw [← revokeAction_comp, ← revokeAction_comp, RevocationSet.merge_comm s r, revokeAction_distrib]

theorem semidirectGsp_merge_comm (a b : SemidirectGsp) : a.merge b = b.merge a := by
  unfold merge
  rw [GroveGraphCrdt.merge_comm, RevocationSet.merge_comm]

private theorem ext (a b : SemidirectGsp)
    (hg : a.effectiveGraph = b.effectiveGraph) (hr : a.acl = b.acl) : a = b := by
  cases a; cases b
  cases hg; cases hr; rfl

theorem merge_acl (a b : SemidirectGsp) :
    (a.merge b).acl = a.acl.merge b.acl := rfl

theorem semidirectGsp_merge_assoc (a b c : SemidirectGsp) :
    (a.merge b).merge c = a.merge (b.merge c) := by
  apply ext
  · simp only [effectiveGraph_merge_eq, merge_acl, revokeAction_distrib,
      ← revokeAction_comp, GroveGraphCrdt.merge_assoc]
    rw [RevocationSet.merge_comm c.acl b.acl, RevocationSet.merge_comm c.acl a.acl]
  · exact RevocationSet.merge_assoc _ _ _

theorem semidirectGsp_merge_idem (a : SemidirectGsp) : a.merge a = a := by
  apply ext
  · rw [effectiveGraph_merge_eq, a.stable, GroveGraphCrdt.merge_idem]
  · exact RevocationSet.merge_idem _

/-- Every merged replica already enforces all its revocations. For an
existing tombstone, only newly seen revocations of its grant matter.
If each is later, the deletion survives an arbitrary batch of merges,
and no edge with that UID can appear in the decomposer's live input. -/
theorem authorized_pre_revocation_tombstone_permanent (a b : SemidirectGsp) (op : GroveEdit)
    (hm : op ∈ a.effectiveGraph.edits) (hd : op.remove = true)
    (hPrior : ∀ r ∈ b.acl.events, op.grant = r.grant →
      r.stamp.sameDot op.stamp = false ∧ op.stamp.before r.stamp = true) :
    op ∈ (a.merge b).effectiveGraph.edits ∧
    ∀ e : GroveEdge, e.uid = op.edge.uid →
      (a.merge b).effectiveGraph.liveEdge e = false ∧
      e ∉ (a.merge b).effectiveGraph.liveEdges := by
  have ok : b.acl.allows op = true := List.all_eq_true.mpr fun r hr =>
    (r.allows_iff op).mpr (hPrior r (ExtTreeSet.mem_toList.mp hr))
  have keep : op ∈ (a.merge b).effectiveGraph.edits := by
    rw [effectiveGraph_merge_eq, GroveGraphCrdt.merge]
    exact ExtTreeSet.mem_union_iff.mpr (Or.inl ((mem_revokeAction _ _ _).mpr ⟨hm, ok⟩))
  refine ⟨keep, fun e hu => ?_⟩
  have dead := GroveGraphCrdt.tombstone_blocks _ _ keep hd e hu
  exact ⟨dead, fun h => Bool.false_ne_true (dead.symm.trans
    ((GroveGraphCrdt.mem_liveEdges _ _).mp h))⟩

theorem denied_edit_absent_on_convergence (a b : SemidirectGsp)
    (op : GroveEdit) (rev : GrantRevocation)
    (hRev : rev ∈ a.acl.events ∨ rev ∈ b.acl.events) (h : rev.allows op = false) :
    op ∉ (a.merge b).effectiveGraph.edits := by
  intro hm
  have hm' : op ∈ (revokeAction (a.acl.merge b.acl) (a.effectiveGraph.merge b.effectiveGraph)).edits := hm
  have ok := (mem_revokeAction _ _ _).mp hm' |>.2
  have hOk := List.all_eq_true.mp ok rev
    (ExtTreeSet.mem_toList.mpr (ExtTreeSet.mem_union_iff.mpr hRev))
  exact Bool.false_ne_true (h.symm.trans hOk)

theorem revoked_grant_edits_annihilated_on_convergence (a b : SemidirectGsp)
    (op : GroveEdit) (rev : GrantRevocation)
    (hRev : rev ∈ a.acl.events ∨ rev ∈ b.acl.events)
    (hg : op.grant = rev.grant) (hc : rev.stamp.concurrent op.stamp = true) :
    op ∉ (a.merge b).effectiveGraph.edits := by
  apply denied_edit_absent_on_convergence a b op rev hRev
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨k, hk⟩ := ((CausalStamp.concurrent_iff _ _).mp hc).2
  have hPrior := ((rev.allows_iff op).mp h hg).2
  exact Nat.not_le_of_lt hk (((CausalStamp.before_iff _ _).mp hPrior).1 k)

/-- A sender that has already observed its own grant being revoked
cannot add or delete, regardless of delivery order. -/
theorem subsequent_edits_rejected_on_convergence (a b : SemidirectGsp)
    (op : GroveEdit) (rev : GrantRevocation)
    (hRev : rev ∈ a.acl.events ∨ rev ∈ b.acl.events)
    (hg : op.grant = rev.grant) (hAfter : rev.stamp.before op.stamp = true) :
    op ∉ (a.merge b).effectiveGraph.edits := by
  apply denied_edit_absent_on_convergence a b op rev hRev
  exact Bool.eq_false_iff.mpr fun h =>
    causalStamp_before_asymmetric _ _ hAfter (((rev.allows_iff op).mp h hg).2)

end SemidirectGsp

/-! ## 6. Executable merge regressions -/

namespace GroveExamples

def leftEdge : GroveEdge := ⟨1, 1, 0, 2⟩
def rightEdge : GroveEdge := ⟨2, 1, 0, 3⟩
def insertAt (edge : GroveEdge) (replica : Nat) : GroveGraphCrdt :=
  .patch ⟨edge, false, 7, .initial replica⟩

theorem grove_local_conflict_converges :
    let a := insertAt leftEdge 0
    let b := insertAt rightEdge 1
    a.localConflict 1 0 = false ∧ b.localConflict 1 0 = false ∧
      (a.merge b).localConflict 1 0 = true ∧
      (a.merge b).liveEdge leftEdge = true ∧ (a.merge b).liveEdge rightEdge = true ∧
      a.merge b = b.merge a := by
  refine ⟨?_, ?_, ?_, ?_, ?_, GroveGraphCrdt.merge_comm _ _⟩ <;> decide

theorem grove_parallel_edges_and_tombstone :
    let a := insertAt leftEdge 0
    let b := insertAt { leftEdge with uid := 2 } 1
    let removal := GroveGraphCrdt.patch ⟨leftEdge, true, 8, ⟨2, [1, 1, 1], by decide⟩⟩
    (a.merge b).localConflict 1 0 = true ∧
      ((a.merge b).merge removal).localConflict 1 0 = false ∧
      ((a.merge removal).merge a).liveEdge leftEdge = false := by decide

/-- Distinct edge UIDs compete at a location. Their common parent is
unique, so a cycle through that location still needs a unicycle cut. -/
theorem grove_parallel_edges_on_cycle :
    let a := insertAt leftEdge 0
    let b := insertAt { leftEdge with uid := 2 } 1
    let back := insertAt ⟨3, 2, 0, 1⟩ 2
    let g := (a.merge b).merge back
    g.localConflict 1 0 = true ∧ g.multiParentConflict 2 = false ∧
      g.unicyclicConflict 1 = true ∧ g.unicyclicConflict 2 = true := by decide

theorem grove_relocation_and_cycle :
    let a := insertAt leftEdge 0
    let b := insertAt ⟨2, 3, 0, 2⟩ 1
    let c := insertAt ⟨3, 2, 0, 1⟩ 2
    (a.merge b).multiParentConflict 2 = true ∧
      (a.merge b).cyclicConflict 2 = false ∧
      (a.merge c).unicyclicConflict 1 = true ∧
      ((a.merge b).merge c).cyclicConflict 1 = true ∧
      ((a.merge b).merge c).unicyclicConflict 1 = false := by decide

def removeLeft (stamp : CausalStamp) : SemidirectGsp :=
  .ofGraph ((insertAt leftEdge 0).merge (.patch ⟨leftEdge, true, 9, stamp⟩)) ⟨∅⟩

def revokeNine (stamp : CausalStamp) : SemidirectGsp :=
  .ofGraph ⟨∅⟩ ⟨{⟨9, stamp⟩}⟩

/-- Replica one removes a grant-seven edge using grant nine. Replica two
revokes nine. If the deletion happened first, the edge stays deleted. If
the events are concurrent, the deletion is annulled in either delivery order.
A deletion after observing the revocation fails authorization. -/
theorem grove_causal_removal_arbitration :
    let del := removeLeft ⟨1, [1, 1], by decide⟩
    let rev := revokeNine ⟨2, [1, 0, 1], by decide⟩
    let later := revokeNine ⟨2, [1, 1, 1], by decide⟩
    let stale := removeLeft ⟨1, [1, 1, 1], by decide⟩
    del.effectiveGraph.liveEdge leftEdge = false ∧
      (del.merge later).effectiveGraph.liveEdge leftEdge = false ∧
      (del.merge rev).effectiveGraph.liveEdge leftEdge = true ∧
      (rev.merge del).effectiveGraph.liveEdge leftEdge = true ∧
      (stale.merge rev).effectiveGraph.liveEdge leftEdge = true := by
  dsimp only [removeLeft, revokeNine]
  simp only [SemidirectGsp.merge_ofGraph]
  simp only [GroveGraphCrdt.liveEdge, GroveGraphCrdt.blocked,
    SemidirectGsp.ofGraph, revokeAction, ExtTreeSet.toList_filter]
  decide

/-- The third coordinate rules out precedence despite the missing second one.
An invalid issuer with no local event is rejected at the input boundary. -/
theorem forged_post_revocation_vector_clock_rejected :
    let rev : GrantRevocation := ⟨9, ⟨1, [0, 1, 5], by decide⟩⟩
    let op : GroveEdit := ⟨leftEdge, true, 9, ⟨2, [0, 0, 99], by decide⟩⟩
    op.stamp.before rev.stamp = false ∧ rev.allows op = false ∧
      CausalStamp.ofVector? 0 [0, 0, 99] = none := by decide

/-- The old single-coordinate test would have accepted this deletion:
the sender's counter is smaller, yet its third component exceeds the
revocation's. Both the policy and the merged graph must reject it. -/
theorem smaller_sender_component_is_insufficient :
    let rev : GrantRevocation := ⟨9, ⟨1, [2, 1, 5], by decide⟩⟩
    let op : GroveEdit := ⟨leftEdge, true, 9, ⟨0, [1, 0, 99], by decide⟩⟩
    op.stamp.get op.stamp.replica < rev.stamp.get op.stamp.replica ∧
      op.stamp.before rev.stamp = false ∧ rev.allows op = false ∧
      ((removeLeft op.stamp).merge (revokeNine rev.stamp)).effectiveGraph.liveEdge leftEdge = true := by
  dsimp only [removeLeft, revokeNine]
  simp only [SemidirectGsp.merge_ofGraph, GroveGraphCrdt.liveEdge, GroveGraphCrdt.blocked,
    revokeAction, ExtTreeSet.toList_filter]
  decide

/-- Reusing the same sender/sequence pair with a shortened context
does not turn it into a distinct event. -/
theorem same_dot_with_different_context_denied :
    let rev : GrantRevocation := ⟨9, ⟨0, [1, 1], by decide⟩⟩
    let op : GroveEdit := ⟨leftEdge, true, 9, ⟨0, [1], by decide⟩⟩
    op.stamp.before rev.stamp = true ∧ rev.allows op = false := by decide

theorem missing_components_are_zero :
    let a : CausalStamp := ⟨0, [1], by decide⟩
    let b : CausalStamp := ⟨0, [1, 0], by decide⟩
    let c : CausalStamp := ⟨1, [1, 1], by decide⟩
    a.before b = false ∧ b.before a = false ∧ a.concurrent b = false ∧
      a.before c = true ∧ c.before a = false := by decide

end GroveExamples

end Aurora.OS.BlenderGrove

end
