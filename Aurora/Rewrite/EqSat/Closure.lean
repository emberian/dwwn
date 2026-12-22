module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Rewrite.EqSat.Core
public import Std.Data.HashMap

/-!
# Congruence closure

`rebuild` merges identifiers whose nodes agree up to child representatives
until none are left, and `rebuild_closed` says so: in the result, two
identifiers with the same operator and pairwise equivalent children have the
same representative.

One round groups the identifiers by signature in a hash map (`congPairs`).
`congPairs_spec` says every proposed pair is congruent and in two classes;
`congClosed_of_congPairs_nil` says an empty proposal means the bank is
closed. Each proposed pair is merged by `congUnion`, which rechecks it. The
loop ends because every effective merge lowers the sum of the parent array:
a link replaces a root's self-reference by a smaller identifier.
-/

public section

namespace Aurora.Rewrite.EqSat

open Aurora.Core Aurora.Core.ABT Aurora.Core.Judge

instance : Hashable ENode := ⟨fun n => UInt64.ofNat (EGraph.hashNode n)⟩

namespace EGraph

variable {E : Judge.GlobalEnv} {U : UnfoldSet}

/-! ## Representatives as an array -/

@[expose] def rootsOf (g : EGraph E U) : Array Nat := (Array.range g.nodes.size).map g.find

@[expose] def rootAt (roots : Array Nat) (i : Nat) : Nat := (roots[i]?).getD i

theorem rootAt_rootsOf (g : EGraph E U) : rootAt (rootsOf g) = g.find := by
  funext i
  unfold rootAt rootsOf
  rw [Array.getElem?_map, Array.getElem?_range]
  by_cases lt : i < g.nodes.size
  · rw [ite_eq_left lt]
    rfl
  · rw [ite_eq_right lt, g.find_ge (Nat.le_of_not_lt lt)]
    rfl

/-! ## One round: group by signature -/

/-- Signatures seen so far with the first identifier that had each, and the
later identifiers that share a signature with an identifier of another class. -/
structure CongScan where
  seen : Std.HashMap ENode Nat
  pairs : List (Nat × Nat)

@[expose] def congStep (g : EGraph E U) (root : Nat → Nat) (st : CongScan) (i : Nat) : CongScan :=
  let sig := sigOf root (g.nodeOf i)
  match st.seen[sig]? with
  | some j => if root i = root j then st else { st with pairs := (i, j) :: st.pairs }
  | none => { st with seen := st.seen.insert sig i }

@[expose] def congScan (g : EGraph E U) (root : Nat → Nat) : CongScan :=
  (List.range g.nodes.size).foldl (congStep g root) ⟨∅, []⟩

/-- Pairs of identifiers in different classes whose nodes agree up to child
representatives. -/
@[expose] def congPairs (g : EGraph E U) : List (Nat × Nat) :=
  (congScan g (rootAt (rootsOf g))).pairs.reverse

/-- What the scan knows after the identifiers in `done`. -/
structure ScanInv (g : EGraph E U) (st : CongScan) (done : Nat → Prop) : Prop where
  seen : ∀ sig j, st.seen[sig]? = some j →
    j < g.nodes.size ∧ sigOf g.find (g.nodeOf j) = sig
  covered : ∀ i, done i → ∃ j, st.seen[sigOf g.find (g.nodeOf i)]? = some j ∧
    (g.find i = g.find j ∨ (i, j) ∈ st.pairs)
  pairs : ∀ p, p ∈ st.pairs →
    sigOf g.find (g.nodeOf p.1) = sigOf g.find (g.nodeOf p.2) ∧
      g.find p.1 ≠ g.find p.2 ∧ p.1 < g.nodes.size ∧ p.2 < g.nodes.size

theorem congStep_inv (g : EGraph E U) {st : CongScan} {done : Nat → Prop}
    (inv : ScanInv g st done) {i : Nat} (lt : i < g.nodes.size) :
    ScanInv g (congStep g g.find st i) (fun k => done k ∨ k = i) := by
  unfold congStep
  dsimp only
  split
  · rename_i j hs
    split
    · rename_i same
      refine ⟨inv.seen, ?_, inv.pairs⟩
      intro k hk
      rcases hk with d | e
      · exact inv.covered k d
      · rw [e]
        exact ⟨j, hs, Or.inl same⟩
    · rename_i diff
      refine ⟨inv.seen, ?_, ?_⟩
      · intro k hk
        rcases hk with d | e
        · obtain ⟨j', hj', h⟩ := inv.covered k d
          exact ⟨j', hj', h.elim Or.inl (fun m => Or.inr (List.mem_cons_of_mem _ m))⟩
        · rw [e]
          exact ⟨j, hs, Or.inr List.mem_cons_self⟩
      · intro p hp
        rcases List.mem_cons.mp hp with e | old
        · rw [e]
          exact ⟨(inv.seen _ j hs).2.symm, diff, lt, (inv.seen _ j hs).1⟩
        · exact inv.pairs p old
  · rename_i hs
    refine ⟨?_, ?_, inv.pairs⟩
    · intro k j' h
      rw [Std.HashMap.getElem?_insert] at h
      split at h
      · rename_i eq
        cases h
        exact ⟨lt, eq_of_beq eq⟩
      · exact inv.seen k j' h
    · intro k hk
      rcases hk with d | e
      · obtain ⟨j', hj', h⟩ := inv.covered k d
        refine ⟨j', ?_, h⟩
        rw [Std.HashMap.getElem?_insert]
        split
        · rename_i eq
          rw [eq_of_beq eq, hj'] at hs
          cases hs
        · exact hj'
      · rw [e]
        exact ⟨i, Std.HashMap.getElem?_insert_self, Or.inl rfl⟩

theorem congFold_inv (g : EGraph E U) : (l : List Nat) → (st : CongScan) → (done : Nat → Prop) →
    (∀ i ∈ l, i < g.nodes.size) → ScanInv g st done →
    ScanInv g (l.foldl (congStep g g.find) st) (fun k => done k ∨ k ∈ l)
  | [], _, _, _, inv =>
    ⟨inv.seen, fun k hk => inv.covered k (hk.elim id (fun m => by cases m)), inv.pairs⟩
  | i :: rest, st, done, hl, inv => by
    have one := congStep_inv g inv (hl i List.mem_cons_self)
    have all := congFold_inv g rest _ _ (fun k hk => hl k (List.mem_cons_of_mem _ hk)) one
    refine ⟨all.seen, fun k hk => all.covered k ?_, all.pairs⟩
    rcases hk with d | m
    · exact Or.inl (Or.inl d)
    · rcases List.mem_cons.mp m with e | m
      · exact Or.inl (Or.inr e)
      · exact Or.inr m

theorem congScan_inv (g : EGraph E U) :
    ScanInv g (congScan g g.find) (fun k => False ∨ k ∈ List.range g.nodes.size) := by
  unfold congScan
  refine congFold_inv g _ _ _ (fun i hi => List.mem_range.mp hi) ⟨?_, ?_, ?_⟩
  · intro sig j h
    rw [Std.HashMap.getElem?_empty] at h
    cases h
  · intro i no
    exact no.elim
  · intro p hp
    cases hp

/-- Every proposed pair is congruent, lies in two classes, and names two
identifiers of the bank. -/
theorem congPairs_spec (g : EGraph E U) {p : Nat × Nat} (h : p ∈ congPairs g) :
    sigOf g.find (g.nodeOf p.1) = sigOf g.find (g.nodeOf p.2) ∧
      g.find p.1 ≠ g.find p.2 ∧ p.1 < g.nodes.size ∧ p.2 < g.nodes.size := by
  unfold congPairs at h
  rw [rootAt_rootsOf] at h
  exact (congScan_inv g).pairs p (List.mem_reverse.mp h)

/-- Two identifiers whose nodes have the same operator and children with
pairwise equal representatives have the same representative. -/
@[expose] def CongClosed (g : EGraph E U) : Prop :=
  ∀ i j, i < g.nodes.size → j < g.nodes.size →
    sigOf g.find (g.nodeOf i) = sigOf g.find (g.nodeOf j) → g.find i = g.find j

theorem CongClosed.app {g : EGraph E U} (closed : CongClosed g) {i j : Nat} {op : KernelOp}
    {is js : List Nat} (hi : i < g.nodes.size) (hj : j < g.nodes.size)
    (ni : g.nodeOf i = .app op is) (nj : g.nodeOf j = .app op js)
    (kids : is.map g.find = js.map g.find) : g.find i = g.find j := by
  apply closed i j hi hj
  rw [ni, nj]
  simp only [sigOf, kids]

/-- The scan is complete: when it proposes nothing the bank is closed. -/
theorem congClosed_of_congPairs_nil (g : EGraph E U) (h : congPairs g = []) : CongClosed g := by
  unfold congPairs at h
  rw [rootAt_rootsOf] at h
  have none : (congScan g g.find).pairs = [] := List.reverse_eq_nil_iff.mp h
  have inv := congScan_inv g
  intro i j hi hj same
  obtain ⟨a, ha, ra⟩ := inv.covered i (Or.inr (List.mem_range.mpr hi))
  obtain ⟨b, hb, rb⟩ := inv.covered j (Or.inr (List.mem_range.mpr hj))
  rw [same] at ha
  cases Option.some.inj (ha.symm.trans hb)
  rw [none] at ra rb
  rcases ra with ra | no
  · rcases rb with rb | no
    · exact ra.trans rb.symm
    · cases no
  · cases no

/-! ## The loop and its measure -/

/-- Sum of the parent array. Every link lowers it. -/
@[expose] def parentSum (g : EGraph E U) : Nat := sumTo (parentAt g.parent) g.parent.size

theorem parentSum_link (g : EGraph E U) (hi lo : Nat) (lt : lo < hi) (inb : hi < g.nodes.size)
    (ev : ConvRel E U (g.termOf hi) (g.termOf lo)) (event : Event)
    (root : parentAt g.parent hi = hi) :
    parentSum (g.link hi lo lt inb ev event) < parentSum g := by
  unfold parentSum
  change sumTo (parentAt (g.parent.setIfInBounds hi lo)) (g.parent.setIfInBounds hi lo).size < _
  rw [Array.size_setIfInBounds]
  have inb' : hi < g.parent.size := by rw [g.size_p]; exact inb
  refine sumTo_lt (x := hi) ?_ ?_ _ inb'
  · intro i
    rw [parentAt_set _ _ inb']
    split
    · rename_i e
      rw [e, root]
      exact Nat.le_of_lt lt
    · exact Nat.le_refl _
  · rw [parentAt_set _ _ inb', ite_eq_left rfl, root]
    exact lt

theorem parentSum_unionEv_le (g : EGraph E U) (a b : Nat) (ev) (kind : EvKind) :
    parentSum (g.unionEv a b ev kind) ≤ parentSum g := by
  unfold unionEv
  split
  · exact Nat.le_of_lt (parentSum_link g _ _ _ _ _ _ (g.find_root b))
  · split
    · exact Nat.le_of_lt (parentSum_link g _ _ _ _ _ _ (g.find_root a))
    · exact Nat.le_refl _

theorem parentSum_unionEv_lt (g : EGraph E U) (a b : Nat) (ev) (kind : EvKind)
    (ne : g.find a ≠ g.find b) (ha : a < g.nodes.size) (hb : b < g.nodes.size) :
    parentSum (g.unionEv a b ev kind) < parentSum g := by
  unfold unionEv
  split
  · exact parentSum_link g _ _ _ _ _ _ (g.find_root b)
  · rename_i no
    split
    · exact parentSum_link g _ _ _ _ _ _ (g.find_root a)
    · rename_i no'
      exfalso
      have fa := g.find_lt ha
      have fb := g.find_lt hb
      omega

theorem parentSum_congUnion_le (g : EGraph E U) (i j : Nat) :
    parentSum (g.congUnion i j) ≤ parentSum g := by
  unfold congUnion
  split
  · exact parentSum_unionEv_le ..
  · exact Nat.le_refl _

theorem parentSum_congUnion_lt (g : EGraph E U) {i j : Nat}
    (same : sigOf g.find (g.nodeOf i) = sigOf g.find (g.nodeOf j))
    (ne : g.find i ≠ g.find j) (hi : i < g.nodes.size) (hj : j < g.nodes.size) :
    parentSum (g.congUnion i j) < parentSum g := by
  unfold congUnion
  split
  · exact parentSum_unionEv_lt g i j _ _ ne hi hj
  · rename_i no
    exact absurd same no

/-- Merge every pair one scan proposes. -/
@[expose] def congRound (g : EGraph E U) : EGraph E U :=
  (congPairs g).foldl (fun g p => g.congUnion p.1 p.2) g

theorem foldl_congUnion_le : (l : List (Nat × Nat)) → (g : EGraph E U) →
    parentSum (l.foldl (fun g p => g.congUnion p.1 p.2) g) ≤ parentSum g
  | [], _ => Nat.le_refl _
  | p :: rest, g =>
    Nat.le_trans (foldl_congUnion_le rest _) (parentSum_congUnion_le g p.1 p.2)

theorem foldl_congUnion_ext : (l : List (Nat × Nat)) → (g : EGraph E U) →
    Ext g (l.foldl (fun g p => g.congUnion p.1 p.2) g)
  | [], g => Ext.refl g
  | p :: rest, g => (congUnion_ext g p.1 p.2).trans (foldl_congUnion_ext rest _)

theorem parentSum_congRound_lt (g : EGraph E U) (h : congPairs g ≠ []) :
    parentSum (congRound g) < parentSum g := by
  unfold congRound
  cases hl : congPairs g with
  | nil => exact absurd hl h
  | cons p rest =>
    have spec := congPairs_spec g (p := p) (by rw [hl]; exact List.mem_cons_self)
    exact Nat.lt_of_le_of_lt (foldl_congUnion_le rest _)
      (parentSum_congUnion_lt g spec.1 spec.2.1 spec.2.2.1 spec.2.2.2)

@[expose] def rebuildLoop : Nat → EGraph E U → EGraph E U
  | 0, g => g
  | fuel + 1, g => if (congPairs g).isEmpty then g else rebuildLoop fuel (congRound g)

/-- Congruence closure: repeat the scan-and-merge round until a scan
proposes nothing. The fuel is one more than the parent sum, which every
round with a proposal lowers, so the loop always ends on an empty scan. -/
@[expose] def rebuild (g : EGraph E U) : EGraph E U := rebuildLoop (parentSum g + 1) g

theorem rebuildLoop_closed : (fuel : Nat) → (g : EGraph E U) → parentSum g < fuel →
    CongClosed (rebuildLoop fuel g)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, g, h => by
    simp only [rebuildLoop]
    split
    · rename_i empty
      exact congClosed_of_congPairs_nil g (List.isEmpty_iff.mp empty)
    · rename_i nonempty
      have ne : congPairs g ≠ [] := fun e => nonempty (by rw [e]; rfl)
      exact rebuildLoop_closed fuel _
        (Nat.lt_of_lt_of_le (parentSum_congRound_lt g ne) (Nat.le_of_lt_succ h))

/-- After `rebuild` the bank is congruence closed, for every bank. -/
theorem rebuild_closed (g : EGraph E U) : CongClosed (rebuild g) :=
  rebuildLoop_closed _ g (Nat.lt_succ_self _)

theorem rebuildLoop_ext : (fuel : Nat) → (g : EGraph E U) → Ext g (rebuildLoop fuel g)
  | 0, g => Ext.refl g
  | fuel + 1, g => by
    simp only [rebuildLoop]
    split
    · exact Ext.refl g
    · exact (foldl_congUnion_ext _ g).trans (rebuildLoop_ext fuel _)

theorem rebuild_ext (g : EGraph E U) : Ext g (rebuild g) := rebuildLoop_ext _ g

end EGraph

end Aurora.Rewrite.EqSat
end
