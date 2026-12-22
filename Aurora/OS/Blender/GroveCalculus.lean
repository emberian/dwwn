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

/-- Both addition and deletion carry the grant under which they are made.
The edge identity is stable across removal by a different principal. An
edit carries no clock: when it happened is decided by the block history of §5. -/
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

/-! ## 5. Hash-linked causal history and revocation

Causal order is never declared by a sender. Each operation travels in a block
that names its causal predecessors by digest (Almeida–Shapiro, the blocklace,
§2), and "`a` happened before `b`" means that `a` is reached from `b` through
pointers that resolve in the reader's own store. A revocation is a block too.
Its pointers commit to the history its author had seen, and an edit under the
revoked grant is admitted exactly when the revocation observes it. An edit the
revocation does not observe is rejected, whether it was made later or
concurrently (Jacob–Stuber–Hartenstein 2026, revocation safety).

The digest function `H` is a parameter. Every security statement below either
holds outright or exhibits two distinct blocks with the same digest, one from
each of the two histories being compared. -/

inductive GrovePayload where
  | edit (op : GroveEdit)
  | revoke (grant : Nat)
  deriving DecidableEq

/-- The author and the predecessor digests are part of what is hashed. -/
structure GroveBlock where
  author  : Nat
  payload : GrovePayload
  preds   : List Nat
  deriving DecidableEq

namespace GroveBlock

/-- A prefix-free serialization: the tag fixes the width before `preds`. -/
def key (b : GroveBlock) : List Nat :=
  match b.payload with
  | .edit op =>
    b.author :: 0 :: op.edge.uid :: op.edge.parent :: op.edge.position :: op.edge.child ::
      op.remove.toNat :: op.grant :: b.preds
  | .revoke g => b.author :: 1 :: g :: b.preds

theorem key_injective {x y : GroveBlock} (h : x.key = y.key) : x = y := by
  rcases x with ⟨ax, px, psx⟩
  rcases y with ⟨ay, py, psy⟩
  cases px with
  | edit ox =>
    cases py with
    | edit oy =>
      rcases ox with ⟨⟨_, _, _, _⟩, d, _⟩
      rcases oy with ⟨⟨_, _, _, _⟩, e, _⟩
      simp only [key, List.cons.injEq, true_and] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl, hde, rfl, rfl⟩
      cases d <;> cases e <;> first | rfl | contradiction
    | revoke gy => simp [key] at h
  | revoke gx =>
    cases py with
    | edit oy => simp [key] at h
    | revoke gy =>
      simp only [key, List.cons.injEq, true_and] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      rfl

instance : LawfulEqCmp (compareOn GroveBlock.key) where
  eq_of_compare {x y} h := by
    change compare x.key y.key = .eq at h
    rw [compare_eq_iff_eq] at h
    exact key_injective h

/-- The edit a block proposes, if it is not a revocation. -/
def edit? (b : GroveBlock) : Option GroveEdit :=
  match b.payload with
  | .edit op => some op
  | .revoke _ => none

theorem edit?_eq_some {b : GroveBlock} {op : GroveEdit} :
    b.edit? = some op ↔ b.payload = .edit op := by
  unfold edit?
  cases b.payload with
  | edit op' => simp
  | revoke g => simp

/-- `b` names `a` as a direct predecessor. The reader computes the digest
of `a` itself. Nothing `a` says about its own position is consulted. -/
def pointsTo (H : GroveBlock → Nat) (b a : GroveBlock) : Bool :=
  decide (H a ∈ b.preds)

end GroveBlock

/-- `Observes H S b a`: `a` is `b`, or `a` is reached from `b` by following
pointers that resolve to blocks held in the store `S`. -/
inductive Observes (H : GroveBlock → Nat) (S : List GroveBlock) (b : GroveBlock) :
    GroveBlock → Prop where
  | refl : Observes H S b b
  | step {a c : GroveBlock} : Observes H S b a → c ∈ S → a.pointsTo H c = true →
      Observes H S b c

namespace Observes

variable {H : GroveBlock → Nat} {S S' : List GroveBlock} {b a : GroveBlock}

/-- Receiving more blocks never removes an observation. -/
theorem mono (sub : ∀ x ∈ S, x ∈ S') (h : Observes H S b a) : Observes H S' b a := by
  induction h with
  | refl => exact .refl
  | step _ hc hp ih => exact .step ih (sub _ hc) hp

/-- Only membership in the store matters, not delivery order or duplicates. -/
theorem congr (h : ∀ x, x ∈ S ↔ x ∈ S') : Observes H S b a ↔ Observes H S' b a :=
  ⟨mono fun x hx => (h x).mp hx, mono fun x hx => (h x).mpr hx⟩

/-- It is enough to have received the blocks of the history itself. -/
theorem of_history_received (recv : ∀ x, Observes H S b x → x ∈ S → x ∈ S')
    (h : Observes H S b a) : Observes H S' b a := by
  induction h with
  | refl => exact .refl
  | step hab hc hp ih => exact .step ih (recv _ (.step hab hc hp) hc) hp

end Observes

/-! ### Executable ancestry -/

/-- Blocks of the store not yet collected that some collected block points to. -/
def freshPreds (H : GroveBlock → Nat) (S seen : List GroveBlock) : List GroveBlock :=
  S.filter fun c => decide (c ∉ seen) && seen.any fun a => a.pointsTo H c

theorem mem_freshPreds {H : GroveBlock → Nat} {S seen : List GroveBlock} {c : GroveBlock} :
    c ∈ freshPreds H S seen ↔ c ∈ S ∧ c ∉ seen ∧ ∃ a ∈ seen, a.pointsTo H c = true := by
  simp only [freshPreds, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]

/-- Saturate under the pointer relation. Each productive round moves at
least one block of the store into the collected set, so `S.length` rounds
always reach the fixed point, even if the pointers form a cycle. -/
def closeUnder (H : GroveBlock → Nat) (S : List GroveBlock) :
    Nat → List GroveBlock → List GroveBlock
  | 0, seen => seen
  | fuel + 1, seen =>
    if (freshPreds H S seen).isEmpty then seen
    else closeUnder H S fuel (seen ++ freshPreds H S seen)

/-- Everything `b` observes in `S`, starting with `b` itself. -/
def ancestry (H : GroveBlock → Nat) (S : List GroveBlock) (b : GroveBlock) : List GroveBlock :=
  closeUnder H S S.length [b]

private theorem closeUnder_sound (H : GroveBlock → Nat) (S : List GroveBlock) (b : GroveBlock) :
    ∀ (fuel : Nat) (seen : List GroveBlock), (∀ x ∈ seen, Observes H S b x) →
      ∀ c ∈ closeUnder H S fuel seen, Observes H S b c
  | 0, _, hs, c, hc => hs c hc
  | fuel + 1, seen, hs, c, hc => by
    rw [closeUnder] at hc
    split at hc
    · exact hs c hc
    · refine closeUnder_sound H S b fuel _ ?_ c hc
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hs x hx
      · obtain ⟨hxS, _, a, ha, hp⟩ := mem_freshPreds.mp hx
        exact .step (hs a ha) hxS hp

private theorem filter_length_le {α : Type} (p q : α → Bool)
    (sub : ∀ x, q x = true → p x = true) (S : List α) :
    (S.filter q).length ≤ (S.filter p).length := by
  induction S with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
    cases hq : q a with
    | true =>
      have hp := sub a hq
      simp only [List.filter_cons, hq, hp, ↓reduceIte, List.length_cons]
      omega
    | false =>
      cases hp : p a with
      | true =>
        simp only [List.filter_cons, hq, hp, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
      | false =>
        simp only [List.filter_cons, hq, hp, Bool.false_eq_true, ↓reduceIte]
        exact ih

private theorem filter_length_lt {α : Type} (p q : α → Bool)
    (sub : ∀ x, q x = true → p x = true) (S : List α)
    (strict : ∃ x ∈ S, p x = true ∧ q x = false) :
    (S.filter q).length < (S.filter p).length := by
  induction S with
  | nil =>
    obtain ⟨x, hx, _⟩ := strict
    cases hx
  | cons a as ih =>
    have le := filter_length_le p q sub as
    cases hq : q a with
    | true =>
      have hp := sub a hq
      have tail : ∃ x ∈ as, p x = true ∧ q x = false := by
        obtain ⟨x, hx, hpx, hqx⟩ := strict
        rcases List.mem_cons.mp hx with heq | hx
        · rw [heq, hq] at hqx
          cases hqx
        · exact ⟨x, hx, hpx, hqx⟩
      have lt := ih tail
      simp only [List.filter_cons, hq, hp, ↓reduceIte, List.length_cons]
      omega
    | false =>
      cases hp : p a with
      | true =>
        simp only [List.filter_cons, hq, hp, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
      | false =>
        have tail : ∃ x ∈ as, p x = true ∧ q x = false := by
          obtain ⟨x, hx, hpx, hqx⟩ := strict
          rcases List.mem_cons.mp hx with heq | hx
          · rw [heq, hp] at hpx
            cases hpx
          · exact ⟨x, hx, hpx, hqx⟩
        have lt := ih tail
        simp only [List.filter_cons, hq, hp, Bool.false_eq_true, ↓reduceIte]
        exact lt

private theorem closeUnder_closed (H : GroveBlock → Nat) (S : List GroveBlock) :
    ∀ (fuel : Nat) (seen : List GroveBlock),
      (S.filter fun c => decide (c ∉ seen)).length ≤ fuel →
      (∀ x ∈ seen, x ∈ closeUnder H S fuel seen) ∧
      ∀ a ∈ closeUnder H S fuel seen, ∀ c ∈ S, a.pointsTo H c = true →
        c ∈ closeUnder H S fuel seen
  | 0, seen, hm => by
    have all : ∀ c ∈ S, c ∈ seen := by
      intro c hc
      apply Decidable.byContradiction
      intro hn
      have mem : c ∈ S.filter fun c => decide (c ∉ seen) :=
        List.mem_filter.mpr ⟨hc, decide_eq_true hn⟩
      have pos := List.length_pos_of_mem mem
      omega
    exact ⟨fun _ hx => hx, fun _ _ c hc _ => all c hc⟩
  | fuel + 1, seen, hm => by
    generalize hR : closeUnder H S (fuel + 1) seen = R
    rw [closeUnder] at hR
    split at hR
    next empty =>
      subst hR
      refine ⟨fun _ hx => hx, fun a ha c hc hp => ?_⟩
      apply Decidable.byContradiction
      intro hn
      have mem : c ∈ freshPreds H S seen := mem_freshPreds.mpr ⟨hc, hn, a, ha, hp⟩
      rw [List.isEmpty_iff.mp empty] at mem
      cases mem
    next nonempty =>
      subst hR
      have lt : (S.filter fun c => decide (c ∉ seen ++ freshPreds H S seen)).length <
          (S.filter fun c => decide (c ∉ seen)).length := by
        apply filter_length_lt
        · intro x hx
          have hx' := of_decide_eq_true hx
          exact decide_eq_true fun hm => hx' (List.mem_append_left _ hm)
        · cases hf : freshPreds H S seen with
          | nil =>
            rw [hf] at nonempty
            exact absurd rfl nonempty
          | cons x xs =>
            have hx : x ∈ freshPreds H S seen := by
              rw [hf]
              exact .head _
            obtain ⟨hxS, hxn, _⟩ := mem_freshPreds.mp hx
            exact ⟨x, hxS, decide_eq_true hxn,
              decide_eq_false fun hn => hn (List.mem_append_right _ (.head _))⟩
      have ⟨keep, closed⟩ :=
        closeUnder_closed H S fuel (seen ++ freshPreds H S seen) (by omega)
      exact ⟨fun x hx => keep x (List.mem_append_left _ hx), closed⟩

/-- The executable ancestry is exactly the observation relation. -/
theorem mem_ancestry {H : GroveBlock → Nat} {S : List GroveBlock} {b c : GroveBlock} :
    c ∈ ancestry H S b ↔ Observes H S b c := by
  constructor
  · refine closeUnder_sound H S b S.length [b] (fun x hx => ?_) c
    cases List.mem_singleton.mp hx
    exact .refl
  · intro h
    have ⟨keep, closed⟩ :=
      closeUnder_closed H S S.length [b] (List.length_filter_le _ _)
    induction h with
    | refl => exact keep b (.head _)
    | step _ hc hp ih => exact closed _ ih _ hc hp

/-! ### Admission -/

/-- An edit block is admitted iff every revocation of its grant that the
replica holds observes it. The block's own pointers, author and any other
metadata it declares are not consulted: only pointers *to* it count, and those
are found by hashing. A revocation block is always in force. -/
def admits (H : GroveBlock → Nat) (S : List GroveBlock) (b : GroveBlock) : Bool :=
  match b.payload with
  | .revoke _ => true
  | .edit op =>
    S.all fun r => decide (r.payload ≠ .revoke op.grant) || decide (b ∈ ancestry H S r)

theorem admits_edit_iff {H : GroveBlock → Nat} {S : List GroveBlock} {b : GroveBlock}
    {op : GroveEdit} (hb : b.payload = .edit op) :
    admits H S b = true ↔
      ∀ r ∈ S, r.payload = .revoke op.grant → Observes H S r b := by
  unfold admits
  rw [hb]
  simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, mem_ancestry]
  constructor
  · intro h r hr hrev
    rcases h r hr with hn | ho
    · exact absurd hrev hn
    · exact ho
  · intro h r hr
    by_cases hrev : r.payload = .revoke op.grant
    · exact .inr (h r hr hrev)
    · exact .inl hrev

/-- Admission is a function of the *set* of blocks held. -/
theorem admits_congr {H : GroveBlock → Nat} {S S' : List GroveBlock}
    (h : ∀ x, x ∈ S ↔ x ∈ S') (b : GroveBlock) : admits H S b = admits H S' b := by
  cases hb : b.payload with
  | revoke g => simp only [admits, hb]
  | edit op =>
    apply Bool.eq_iff_iff.mpr
    rw [admits_edit_iff hb, admits_edit_iff hb]
    constructor
    · intro k r hr hrev
      exact (Observes.congr h).mp (k r ((h r).mpr hr) hrev)
    · intro k r hr hrev
      exact (Observes.congr h).mpr (k r ((h r).mp hr) hrev)

/-- The grant and observed history of each revocation block held. -/
def revocationHistories (H : GroveBlock → Nat) (S : List GroveBlock) :
    List (Nat × List GroveBlock) :=
  S.filterMap fun r =>
    match r.payload with
    | .revoke g => some (g, ancestry H S r)
    | .edit _ => none

theorem mem_revocationHistories {H : GroveBlock → Nat} {S : List GroveBlock}
    {h : Nat × List GroveBlock} :
    h ∈ revocationHistories H S ↔
      ∃ r ∈ S, r.payload = .revoke h.1 ∧ h.2 = ancestry H S r := by
  unfold revocationHistories
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, hm⟩
    cases hp : r.payload with
    | edit op => simp [hp] at hm
    | revoke g =>
      simp only [hp, Option.some.injEq] at hm
      subst hm
      exact ⟨r, hr, hp, rfl⟩
  · rintro ⟨r, hr, hp, hanc⟩
    refine ⟨r, hr, ?_⟩
    simp only [hp]
    rw [← hanc]

/-- The blocks of the store that are admitted. Each revocation's history
is computed once and shared by every edit it is asked about. -/
def admittedBlocks (H : GroveBlock → Nat) (S : List GroveBlock) : List GroveBlock :=
  let histories := revocationHistories H S
  S.filter fun b =>
    match b.payload with
    | .revoke _ => true
    | .edit op => histories.all fun h => decide (h.1 ≠ op.grant) || decide (b ∈ h.2)

theorem mem_admittedBlocks {H : GroveBlock → Nat} {S : List GroveBlock} {b : GroveBlock} :
    b ∈ admittedBlocks H S ↔ b ∈ S ∧ admits H S b = true := by
  unfold admittedBlocks
  rw [List.mem_filter]
  refine and_congr_right fun _ => ?_
  cases hb : b.payload with
  | revoke g => simp [admits, hb]
  | edit op =>
    rw [admits_edit_iff hb]
    simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · intro k r hr hrev
      rcases k (op.grant, ancestry H S r) (mem_revocationHistories.mpr ⟨r, hr, hrev, rfl⟩)
        with hn | ho
      · exact absurd rfl hn
      · exact mem_ancestry.mp ho
    · intro k h hh
      obtain ⟨r, hr, hrev, hanc⟩ := mem_revocationHistories.mp hh
      by_cases hg : h.1 = op.grant
      · exact .inr (hanc ▸ mem_ancestry.mpr (k r hr (hg ▸ hrev)))
      · exact .inl hg

def admittedEdits (H : GroveBlock → Nat) (S : List GroveBlock) : List GroveEdit :=
  (admittedBlocks H S).filterMap GroveBlock.edit?

/-- The graph an editor works on: the edits of admitted blocks. -/
def effectiveGraph (H : GroveBlock → Nat) (S : List GroveBlock) : GroveGraphCrdt :=
  .ofEdits (admittedEdits H S)

theorem mem_effectiveGraph {H : GroveBlock → Nat} {S : List GroveBlock} {op : GroveEdit} :
    op ∈ (effectiveGraph H S).edits ↔
      ∃ b ∈ S, b.payload = .edit op ∧ admits H S b = true := by
  simp only [effectiveGraph, GroveGraphCrdt.mem_ofEdits, admittedEdits, List.mem_filterMap,
    mem_admittedBlocks, GroveBlock.edit?_eq_some]
  constructor
  · rintro ⟨b, ⟨hb, adm⟩, hp⟩
    exact ⟨b, hb, hp, adm⟩
  · rintro ⟨b, hb, hp, adm⟩
    exact ⟨b, ⟨hb, adm⟩, hp⟩

/-- Two stores holding the same blocks, received in any order and with any
repetition, yield the same editor graph. -/
theorem effectiveGraph_congr {H : GroveBlock → Nat} {S S' : List GroveBlock}
    (h : ∀ x, x ∈ S ↔ x ∈ S') : effectiveGraph H S = effectiveGraph H S' := by
  apply GroveGraphCrdt.ext_mem
  intro op
  rw [mem_effectiveGraph, mem_effectiveGraph]
  constructor
  · rintro ⟨b, hb, hp, adm⟩
    exact ⟨b, (h b).mp hb, hp, (admits_congr h b).symm.trans adm⟩
  · rintro ⟨b, hb, hp, adm⟩
    exact ⟨b, (h b).mpr hb, hp, (admits_congr h b).trans adm⟩

/-! ### What a revocation commits to -/

/-- The store holds the whole history `r` commits to: every pointer met
while walking back from `r` resolves to a held block with that digest. An
honest author's own store has this property for the block it creates. -/
def HistoryClosed (H : GroveBlock → Nat) (S : List GroveBlock) (r : GroveBlock) : Prop :=
  ∀ a, Observes H S r a → ∀ d ∈ a.preds, ∃ c ∈ S, H c = d

/-- Two distinct blocks with one digest: `x` from the history of `r` in the
first store and `y` from the history of `r` in the second. -/
def HistoryCollision (H : GroveBlock → Nat) (S₁ S₂ : List GroveBlock) (r : GroveBlock) : Prop :=
  ∃ x y, Observes H S₁ r x ∧ Observes H S₂ r y ∧ x ≠ y ∧ H x = H y

theorem HistoryCollision.symm {H : GroveBlock → Nat} {S₁ S₂ : List GroveBlock} {r : GroveBlock}
    (h : HistoryCollision H S₁ S₂ r) : HistoryCollision H S₂ S₁ r := by
  obtain ⟨x, y, hx, hy, ne, e⟩ := h
  exact ⟨y, x, hy, hx, ne.symm, e.symm⟩

/-- The blocklace closure axiom: every pointer of every held block
resolves to a held block. -/
def PointerClosed (H : GroveBlock → Nat) (S : List GroveBlock) : Prop :=
  ∀ a ∈ S, ∀ d ∈ a.preds, ∃ c ∈ S, H c = d

theorem Observes.eq_or_mem {H : GroveBlock → Nat} {S : List GroveBlock} {b a : GroveBlock}
    (h : Observes H S b a) : a = b ∨ a ∈ S := by
  cases h with
  | refl => exact .inl rfl
  | step _ hc _ => exact .inr hc

/-- An author who holds a closed store and points a new block only at
blocks it holds has, in that store, the whole history of the new block. -/
theorem historyClosed_of_pointerClosed {H : GroveBlock → Nat} {S : List GroveBlock}
    {r : GroveBlock} (closed : PointerClosed H S) (own : ∀ d ∈ r.preds, ∃ c ∈ S, H c = d) :
    HistoryClosed H S r := by
  intro a ha d hd
  rcases ha.eq_or_mem with heq | hm
  · exact own d (heq ▸ hd)
  · exact closed a hm d hd

/-- Whether the store holds a block for every pointer of `b`. -/
def holdsPreds (H : GroveBlock → Nat) (S : List GroveBlock) (b : GroveBlock) : Bool :=
  b.preds.all fun d => S.any fun c => H c == d

theorem holdsPreds_iff {H : GroveBlock → Nat} {S : List GroveBlock} {b : GroveBlock} :
    holdsPreds H S b = true ↔ ∀ d ∈ b.preds, ∃ c ∈ S, H c = d := by
  unfold holdsPreds
  simp only [List.all_eq_true, List.any_eq_true, beq_iff_eq]

/-- How an honest replica receives a block: it keeps the block only once
it holds every block the new one points at, and otherwise waits for a
redelivery (the blocklace's buffering rule). -/
def incorporate (H : GroveBlock → Nat) (S : List GroveBlock) (b : GroveBlock) : List GroveBlock :=
  if holdsPreds H S b then b :: S else S

theorem PointerClosed.incorporate {H : GroveBlock → Nat} {S : List GroveBlock}
    (closed : PointerClosed H S) (b : GroveBlock) : PointerClosed H (incorporate H S b) := by
  unfold BlenderGrove.incorporate
  split
  next holds =>
    intro a ha d hd
    rcases List.mem_cons.mp ha with heq | ha
    · obtain ⟨c, hc, hH⟩ := holdsPreds_iff.mp holds d (heq ▸ hd)
      exact ⟨c, .tail _ hc, hH⟩
    · obtain ⟨c, hc, hH⟩ := closed a ha d hd
      exact ⟨c, .tail _ hc, hH⟩
  next => exact closed

/-- Whatever is delivered to it, in whatever order, an honest replica's
store is pointer-closed. -/
theorem pointerClosed_of_deliveries (H : GroveBlock → Nat) (delivered : List GroveBlock) :
    PointerClosed H (delivered.foldl (incorporate H) []) := by
  have step : ∀ (bs S : List GroveBlock), PointerClosed H S →
      PointerClosed H (bs.foldl (incorporate H) S) := by
    intro bs
    induction bs with
    | nil => exact fun _ h => h
    | cons b bs ih => exact fun S h => ih _ (h.incorporate b)
  exact step delivered [] fun _ ha => by cases ha

/-- Closed stores stay closed when two honest replicas merge. -/
theorem PointerClosed.append {H : GroveBlock → Nat} {S T : List GroveBlock}
    (hS : PointerClosed H S) (hT : PointerClosed H T) : PointerClosed H (S ++ T) := by
  intro a ha d hd
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨c, hc, hH⟩ := hS a ha d hd
    exact ⟨c, List.mem_append_left _ hc, hH⟩
  · obtain ⟨c, hc, hH⟩ := hT a ha d hd
    exact ⟨c, List.mem_append_right _ hc, hH⟩

/-- A block an honest replica authors, pointing only at blocks it holds,
has its whole history in that replica's store. No premise about the hash or
about any other party remains. -/
theorem honest_author_history_closed (H : GroveBlock → Nat) (delivered : List GroveBlock)
    (r : GroveBlock) (own : holdsPreds H (delivered.foldl (incorporate H) []) r = true) :
    HistoryClosed H (delivered.foldl (incorporate H) []) r :=
  historyClosed_of_pointerClosed (pointerClosed_of_deliveries H delivered) (holdsPreds_iff.mp own)

/-- A replica can check that it holds the whole history of a block. -/
def historyClosed (H : GroveBlock → Nat) (S : List GroveBlock) (r : GroveBlock) : Bool :=
  (ancestry H S r).all fun a => a.preds.all fun d => S.any fun c => H c == d

theorem historyClosed_iff {H : GroveBlock → Nat} {S : List GroveBlock} {r : GroveBlock} :
    historyClosed H S r = true ↔ HistoryClosed H S r := by
  unfold historyClosed HistoryClosed
  simp only [List.all_eq_true, List.any_eq_true, mem_ancestry, beq_iff_eq]

/-- The digest of `r` pins its history. Whatever any other store `S`
resolves the pointers below `r` to was already in the closed history, or the
two histories contain an explicit collision. `S` is unconstrained: it may
hold any blocks an adversary constructs after seeing `r`. -/
theorem observes_pinned_by_digest {H : GroveBlock → Nat} {S₀ S : List GroveBlock}
    {r b : GroveBlock} (closed : HistoryClosed H S₀ r) (h : Observes H S r b) :
    Observes H S₀ r b ∨ HistoryCollision H S₀ S r := by
  induction h with
  | refl => exact .inl .refl
  | @step a c hab hc hp ih =>
    rcases ih with ha | hcol
    · obtain ⟨x, hx, hH⟩ := closed a ha (H c) (of_decide_eq_true hp)
      have hpx : a.pointsTo H x = true := by
        unfold GroveBlock.pointsTo at hp ⊢
        rw [hH]
        exact hp
      have hox : Observes H S₀ r x := .step ha hx hpx
      by_cases e : x = c
      · exact .inl (e ▸ hox)
      · exact .inr ⟨x, c, hox, .step hab hc hp, e, hH⟩
    · exact .inr hcol

/-- Two stores that each hold the whole history of `r` agree on it. If
some block is in one history and not the other, the proof produces the
colliding pair. -/
theorem history_differs_only_by_collision {H : GroveBlock → Nat} {S₁ S₂ : List GroveBlock}
    {r b : GroveBlock} (closed₂ : HistoryClosed H S₂ r)
    (h₁ : Observes H S₁ r b) (h₂ : ¬ Observes H S₂ r b) : HistoryCollision H S₁ S₂ r := by
  rcases observes_pinned_by_digest closed₂ h₁ with h | hcol
  · exact absurd h h₂
  · exact hcol.symm

theorem history_determined_by_digest {H : GroveBlock → Nat} {S₁ S₂ : List GroveBlock}
    {r : GroveBlock} (closed₁ : HistoryClosed H S₁ r) (closed₂ : HistoryClosed H S₂ r) :
    (∀ b, Observes H S₁ r b ↔ Observes H S₂ r b) ∨ HistoryCollision H S₁ S₂ r := by
  by_cases hcol : HistoryCollision H S₁ S₂ r
  · exact .inr hcol
  · refine .inl fun b => ⟨fun h => ?_, fun h => ?_⟩
    · rcases observes_pinned_by_digest closed₂ h with k | k
      · exact k
      · exact absurd k.symm hcol
    · rcases observes_pinned_by_digest closed₁ h with k | k
      · exact k
      · exact absurd k hcol

/-! ### Revocation: no backdating, and no over-rejection -/

/-- **No backdating.** `S₀` is the store in which the revocation `r` was
created. `S` is any store at all that holds `r`: it may contain any blocks,
with any pointers, authors and payloads, built after seeing `r` and delivered
in any order. If an edit block under the revoked grant is admitted in `S`,
then it was already in the history `r` committed to, or the proof exhibits a
collision between the two histories. -/
theorem no_backdating {H : GroveBlock → Nat} {S₀ S : List GroveBlock} {r b : GroveBlock}
    {op : GroveEdit} (closed : HistoryClosed H S₀ r)
    (hr : r ∈ S) (hrev : r.payload = .revoke op.grant) (hb : b.payload = .edit op)
    (adm : admits H S b = true) :
    Observes H S₀ r b ∨ HistoryCollision H S₀ S r :=
  observes_pinned_by_digest closed ((admits_edit_iff hb).mp adm r hr hrev)

/-- No backdating against an honest revoker, with every premise a check
the revoker itself can run. The revoker received `delivered` in some order
and authored the revocation `r` over blocks it held. Then at any replica
holding `r`, with any further blocks at all, an admitted edit under the
revoked grant is one the revoker had already incorporated and `r` observed. -/
theorem no_backdating_against_honest_revoker (H : GroveBlock → Nat)
    (delivered S : List GroveBlock) {r b : GroveBlock} {op : GroveEdit}
    (own : holdsPreds H (delivered.foldl (incorporate H) []) r = true)
    (hr : r ∈ S) (hrev : r.payload = .revoke op.grant) (hb : b.payload = .edit op)
    (adm : admits H S b = true) :
    Observes H (delivered.foldl (incorporate H) []) r b ∨
      HistoryCollision H (delivered.foldl (incorporate H) []) S r :=
  no_backdating (honest_author_history_closed H delivered r own) hr hrev hb adm

/-- The same at the level of the graph: an edit under a revoked grant is in
the editor's graph only if a block carrying that very edit was in the
revocation's committed history. -/
theorem revoked_edit_in_graph_only_from_history {H : GroveBlock → Nat}
    {S₀ S : List GroveBlock} {r : GroveBlock} {op : GroveEdit}
    (closed : HistoryClosed H S₀ r) (hr : r ∈ S) (hrev : r.payload = .revoke op.grant)
    (hop : op ∈ (effectiveGraph H S).edits) :
    (∃ b, b.payload = .edit op ∧ Observes H S₀ r b) ∨ HistoryCollision H S₀ S r := by
  obtain ⟨b, _, hb, adm⟩ := mem_effectiveGraph.mp hop
  rcases no_backdating closed hr hrev hb adm with h | h
  · exact .inl ⟨b, hb, h⟩
  · exact .inr h

/-- An edit that a held revocation of its grant does not observe is not
admitted. This covers edits made after the revocation and edits concurrent
with it alike. -/
theorem unobserved_edit_rejected {H : GroveBlock → Nat} {S : List GroveBlock}
    {r b : GroveBlock} {op : GroveEdit} (hr : r ∈ S) (hrev : r.payload = .revoke op.grant)
    (hb : b.payload = .edit op) (h : ¬ Observes H S r b) : admits H S b = false :=
  Bool.eq_false_iff.mpr fun adm => h ((admits_edit_iff hb).mp adm r hr hrev)

theorem unobserved_edit_absent {H : GroveBlock → Nat} {S : List GroveBlock}
    {r : GroveBlock} {op : GroveEdit} (hr : r ∈ S) (hrev : r.payload = .revoke op.grant)
    (h : ∀ b ∈ S, b.payload = .edit op → ¬ Observes H S r b) :
    op ∉ (effectiveGraph H S).edits := by
  intro hop
  obtain ⟨b, hbS, hb, adm⟩ := mem_effectiveGraph.mp hop
  exact h b hbS hb ((admits_edit_iff hb).mp adm r hr hrev)

/-- **No over-rejection.** `S₀` is the store in which the revocations were
created. Once a replica has received the history those revocations commit to,
every edit in that history is admitted, whatever else the replica holds, as
long as each revocation of the grant it holds is one of those. -/
theorem pre_revocation_edit_admitted {H : GroveBlock → Nat} {S₀ S : List GroveBlock}
    {b : GroveBlock} {op : GroveEdit} (hb : b.payload = .edit op)
    (hist : ∀ r ∈ S, r.payload = .revoke op.grant →
      Observes H S₀ r b ∧ ∀ x, Observes H S₀ r x → x ∈ S₀ → x ∈ S) :
    admits H S b = true :=
  (admits_edit_iff hb).mpr fun r hr hrev =>
    (hist r hr hrev).1.of_history_received (hist r hr hrev).2

/-- With no revocation of its grant in the store, an edit is admitted. -/
theorem unrevoked_edit_admitted {H : GroveBlock → Nat} {S : List GroveBlock}
    {b : GroveBlock} {op : GroveEdit} (hb : b.payload = .edit op)
    (none : ∀ r ∈ S, r.payload ≠ .revoke op.grant) : admits H S b = true :=
  (admits_edit_iff hb).mpr fun r hr hrev => absurd hrev (none r hr)

/-- An admitted block stays admitted under any further deliveries that bring
no revocation of its grant failing to observe it. In particular a deletion
made before every revocation stays in force, and no edge with that UID can
appear in the decomposer's live input. -/
theorem observed_tombstone_permanent {H : GroveBlock → Nat} (S T : List GroveBlock)
    (b : GroveBlock) (op : GroveEdit) (hm : b ∈ S) (hb : b.payload = .edit op)
    (hd : op.remove = true)
    (hObs : ∀ r ∈ S ++ T, r.payload = .revoke op.grant → Observes H (S ++ T) r b) :
    op ∈ (effectiveGraph H (S ++ T)).edits ∧
    ∀ e : GroveEdge, e.uid = op.edge.uid →
      (effectiveGraph H (S ++ T)).liveEdge e = false ∧
      e ∉ (effectiveGraph H (S ++ T)).liveEdges := by
  have keep : op ∈ (effectiveGraph H (S ++ T)).edits :=
    mem_effectiveGraph.mpr ⟨b, List.mem_append_left _ hm, hb, (admits_edit_iff hb).mpr hObs⟩
  refine ⟨keep, fun e hu => ?_⟩
  have dead := GroveGraphCrdt.tombstone_blocks _ _ keep hd e hu
  exact ⟨dead, fun h => Bool.false_ne_true (dead.symm.trans
    ((GroveGraphCrdt.mem_liveEdges _ _).mp h))⟩

/-! ### Replicas -/

/-- A replica is the set of blocks it has received. Everything an editor
sees is a function of that set. -/
structure GroveReplica where
  blocks : ExtTreeSet GroveBlock (compareOn GroveBlock.key)

namespace GroveReplica

def ofBlocks (xs : List GroveBlock) : GroveReplica :=
  ⟨.ofList xs (compareOn GroveBlock.key)⟩

def merge (a b : GroveReplica) : GroveReplica := ⟨a.blocks ∪ b.blocks⟩

def store (r : GroveReplica) : List GroveBlock := r.blocks.toList

theorem mem_store {r : GroveReplica} {b : GroveBlock} : b ∈ r.store ↔ b ∈ r.blocks :=
  ExtTreeSet.mem_toList

theorem mem_ofBlocks {xs : List GroveBlock} {b : GroveBlock} :
    b ∈ (ofBlocks xs).blocks ↔ b ∈ xs := by
  simp only [ofBlocks, ExtTreeSet.mem_ofList, List.contains_iff_mem]

theorem mem_merge {a b : GroveReplica} {x : GroveBlock} :
    x ∈ (a.merge b).blocks ↔ x ∈ a.blocks ∨ x ∈ b.blocks :=
  ExtTreeSet.mem_union_iff

private theorem ext {a b : GroveReplica} (h : ∀ x, x ∈ a.blocks ↔ x ∈ b.blocks) : a = b := by
  cases a
  cases b
  exact congrArg GroveReplica.mk (ExtTreeSet.ext_mem h)

theorem merge_comm (a b : GroveReplica) : a.merge b = b.merge a :=
  ext fun _ => by simp only [mem_merge, or_comm]

theorem merge_assoc (a b c : GroveReplica) : (a.merge b).merge c = a.merge (b.merge c) :=
  ext fun _ => by simp only [mem_merge, or_assoc]

theorem merge_idem (a : GroveReplica) : a.merge a = a :=
  ext fun _ => by simp only [mem_merge, or_self]

/-- Replicas that received the same blocks are equal, whatever the order
of delivery and however often a block was repeated. -/
theorem ofBlocks_congr {xs ys : List GroveBlock} (h : ∀ b, b ∈ xs ↔ b ∈ ys) :
    ofBlocks xs = ofBlocks ys :=
  ext fun b => by rw [mem_ofBlocks, mem_ofBlocks, h]

theorem ofBlocks_perm {xs ys : List GroveBlock} (h : xs.Perm ys) : ofBlocks xs = ofBlocks ys :=
  ofBlocks_congr fun _ => h.mem_iff

theorem ofBlocks_append (xs ys : List GroveBlock) :
    ofBlocks (xs ++ ys) = (ofBlocks xs).merge (ofBlocks ys) :=
  ext fun _ => by simp only [mem_ofBlocks, mem_merge, List.mem_append]

def admits (H : GroveBlock → Nat) (r : GroveReplica) (b : GroveBlock) : Bool :=
  BlenderGrove.admits H r.store b

def effectiveGraph (H : GroveBlock → Nat) (r : GroveReplica) : GroveGraphCrdt :=
  BlenderGrove.effectiveGraph H r.store

theorem admits_ofBlocks (H : GroveBlock → Nat) (xs : List GroveBlock) (b : GroveBlock) :
    (ofBlocks xs).admits H b = BlenderGrove.admits H xs b :=
  admits_congr (fun _ => mem_store.trans mem_ofBlocks) b

theorem effectiveGraph_ofBlocks (H : GroveBlock → Nat) (xs : List GroveBlock) :
    (ofBlocks xs).effectiveGraph H = BlenderGrove.effectiveGraph H xs :=
  effectiveGraph_congr fun _ => mem_store.trans mem_ofBlocks

/-- Merging two replicas gives the graph of one pass over the union of
both delivery histories. -/
theorem effectiveGraph_merge_ofBlocks (H : GroveBlock → Nat) (xs ys : List GroveBlock) :
    ((ofBlocks xs).merge (ofBlocks ys)).effectiveGraph H =
      BlenderGrove.effectiveGraph H (xs ++ ys) := by
  rw [← ofBlocks_append, effectiveGraph_ofBlocks]

/-- **Convergence.** Two replicas that received the same blocks, in any
order, admit the same blocks and compute the same graph. -/
theorem converge (H : GroveBlock → Nat) {xs ys : List GroveBlock} (h : xs.Perm ys) :
    (∀ b, (ofBlocks xs).admits H b = (ofBlocks ys).admits H b) ∧
    (ofBlocks xs).effectiveGraph H = (ofBlocks ys).effectiveGraph H := by
  rw [ofBlocks_perm h]
  exact ⟨fun _ => rfl, rfl⟩

/-- The no-backdating theorem at a replica. The replica holds the
revocation. The adversary then delivers any list of blocks. -/
theorem no_backdating_after_delivery (H : GroveBlock → Nat) (S₀ : List GroveBlock)
    (rep : GroveReplica) (delivered : List GroveBlock) {r b : GroveBlock} {op : GroveEdit}
    (closed : HistoryClosed H S₀ r) (hr : r ∈ rep.blocks)
    (hrev : r.payload = .revoke op.grant) (hb : b.payload = .edit op)
    (adm : (rep.merge (ofBlocks delivered)).admits H b = true) :
    Observes H S₀ r b ∨ HistoryCollision H S₀ (rep.merge (ofBlocks delivered)).store r :=
  BlenderGrove.no_backdating closed (mem_store.mpr (mem_merge.mpr (.inl hr))) hrev hb adm

/-- A revocation held by either replica rejects the unobserved edit after
they merge, in either merge order. -/
theorem unobserved_edit_rejected_on_convergence (H : GroveBlock → Nat) (a b : GroveReplica)
    {r blk : GroveBlock} {op : GroveEdit} (hr : r ∈ a.blocks ∨ r ∈ b.blocks)
    (hrev : r.payload = .revoke op.grant) (hb : blk.payload = .edit op)
    (h : ¬ Observes H (a.merge b).store r blk) :
    (a.merge b).admits H blk = false ∧ (b.merge a).admits H blk = false := by
  have rej := unobserved_edit_rejected (mem_store.mpr (mem_merge.mpr hr)) hrev hb h
  exact ⟨rej, by rw [merge_comm]; exact rej⟩

end GroveReplica

/-! ## 6. Executable regressions -/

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

/-- A positional fold of the block key. It stands in for a cryptographic
hash in the closed examples of this section and nowhere else. -/
def demoDigest (b : GroveBlock) : Nat :=
  b.key.foldl (fun acc x => acc * 1000003 + x + 1) 0

/-- Replica 0 inserts the edge under grant seven. -/
def insertBlock : GroveBlock := ⟨0, .edit ⟨leftEdge, false, 7⟩, []⟩

/-- Replica 1 deletes it under grant nine, having seen the insertion. -/
def deleteBlock : GroveBlock := ⟨1, .edit ⟨leftEdge, true, 9⟩, [demoDigest insertBlock]⟩

/-- Replica 2 revokes grant nine after seeing the deletion. -/
def revokeAfterDelete : GroveBlock := ⟨2, .revoke 9, [demoDigest deleteBlock]⟩

/-- Replica 2 revokes grant nine having seen only the insertion. -/
def revokeConcurrent : GroveBlock := ⟨2, .revoke 9, [demoDigest insertBlock]⟩

/-- A deletion the revocation observes stays in force. A deletion the
revocation does not observe is annulled, in either delivery order. A
deletion made after seeing the revocation is annulled too. -/
theorem grove_causal_removal_arbitration :
    let late : GroveBlock := ⟨1, .edit ⟨leftEdge, true, 9⟩, [demoDigest revokeConcurrent]⟩
    (effectiveGraph demoDigest [insertBlock, deleteBlock]).liveEdge leftEdge = false ∧
      (effectiveGraph demoDigest
        [insertBlock, deleteBlock, revokeAfterDelete]).liveEdge leftEdge = false ∧
      (effectiveGraph demoDigest
        [insertBlock, deleteBlock, revokeConcurrent]).liveEdge leftEdge = true ∧
      (effectiveGraph demoDigest
        [revokeConcurrent, deleteBlock, insertBlock]).liveEdge leftEdge = true ∧
      (effectiveGraph demoDigest
        [insertBlock, revokeConcurrent, late]).liveEdge leftEdge = true := by decide

/-- The audit's backdating probe. The holder of revoked grant nine sees
the revocation and then issues new edits. It may point them at old blocks,
at nothing, at the same predecessors as its admitted deletion, or copy the
revocation's own pointers. None is admitted, and none of the new edges is
live, in any delivery order. The deletion the revocation had seen survives. -/
theorem backdated_edits_after_revocation_rejected :
    let atOld : GroveBlock := ⟨1, .edit ⟨rightEdge, false, 9⟩, [demoDigest insertBlock]⟩
    let atNothing : GroveBlock := ⟨1, .edit ⟨⟨3, 1, 0, 4⟩, false, 9⟩, []⟩
    let asRevoker : GroveBlock := ⟨2, .edit ⟨⟨4, 1, 0, 5⟩, false, 9⟩, [demoDigest deleteBlock]⟩
    let honest := [insertBlock, deleteBlock, revokeAfterDelete]
    let attacked := honest ++ [atOld, atNothing, asRevoker]
    let reordered := [asRevoker, atNothing, atOld, revokeAfterDelete, deleteBlock, insertBlock]
    admits demoDigest attacked deleteBlock = true ∧
      admits demoDigest attacked atOld = false ∧
      admits demoDigest attacked atNothing = false ∧
      admits demoDigest attacked asRevoker = false ∧
      (effectiveGraph demoDigest attacked).liveEdges = [] ∧
      effectiveGraph demoDigest attacked = effectiveGraph demoDigest honest ∧
      effectiveGraph demoDigest reordered = effectiveGraph demoDigest attacked := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · exact congrArg GroveGraphCrdt.ofEdits (by decide)
  · exact effectiveGraph_congr fun x => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc]
      constructor <;> intro h <;>
        rcases h with h | h | h | h | h | h <;> simp only [h, true_or, or_true]

/-- `no_backdating` instantiated at the honest history above, with the
attacked store universally quantified. Whatever blocks a replica holding the
revocation receives, the only edit under grant nine it can ever admit is the
deletion the revocation had seen, unless the proof is handed a collision. -/
theorem demo_revocation_pins_history (S : List GroveBlock) (b : GroveBlock) (op : GroveEdit)
    (hr : revokeAfterDelete ∈ S) (hg : op.grant = 9) (hb : b.payload = .edit op)
    (adm : admits demoDigest S b = true) :
    b = deleteBlock ∨
      HistoryCollision demoDigest [insertBlock, deleteBlock] S revokeAfterDelete := by
  have closed : HistoryClosed demoDigest [insertBlock, deleteBlock] revokeAfterDelete :=
    historyClosed_iff.mp (by decide)
  have hrev : revokeAfterDelete.payload = .revoke op.grant := by rw [hg]; rfl
  rcases no_backdating closed hr hrev hb adm with hobs | hcol
  · have hist : ancestry demoDigest [insertBlock, deleteBlock] revokeAfterDelete =
        [revokeAfterDelete, deleteBlock, insertBlock] := by decide
    have hm := mem_ancestry.mpr hobs
    rw [hist] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h
    · rw [h] at hb
      cases hb
    · exact .inl h
    · rw [h] at hb
      cases hb
      cases hg
  · exact .inr hcol

/-- The collision alternative is not empty: under a constant digest a
second store can resolve the revocation's pointer to a different block. -/
theorem constant_digest_gives_history_collision :
    HistoryCollision (fun _ => 0) [insertBlock] [deleteBlock] ⟨2, .revoke 9, [0]⟩ :=
  ⟨insertBlock, deleteBlock, .step .refl (.head _) (by decide),
    .step .refl (.head _) (by decide), by decide, rfl⟩

end GroveExamples

end Aurora.OS.BlenderGrove

end
