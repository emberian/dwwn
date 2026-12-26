module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Rewrite.EqSat.Core
public import Std.Data.HashMap
public import Std.Data.TreeSet.Lemmas
public import Std.Data.HashSet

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

/-! ## Incremental congruence closure

After a round, all members of each old signature agree. Only users of
merged classes can change signature. Reindex those users and replay the
affected signature groups in identifier order. This preserves even the
choice and order of edges in the evidence forest. -/

namespace Rebuild

private def key (g : EGraph E U) (i : Nat) := sigOf g.find (g.nodeOf i)

private theorem find_link (g : EGraph E U) (hi lo : Nat) (lt : lo < hi) (hb : hi < g.nodes.size)
    (ev : ConvRel E U (g.termOf hi) (g.termOf lo)) (e : Event)
    (hh : parentAt g.parent hi = hi) (hl : parentAt g.parent lo = lo) (i : Nat) :
    (g.link hi lo lt hb ev e).find i = if g.find i = hi then lo else g.find i := by
  let h := g.link hi lo lt hb ev e
  have par (x : Nat) : parentAt h.parent x = if x = hi then lo else parentAt g.parent x :=
    parentAt_set _ _ (by rw [g.size_p]; exact hb)
  change h.find i = _
  induction i using Nat.strongRecOn with
  | _ i ih =>
    rw [h.find_eq i, par, g.find_eq i]
    by_cases same : i = hi
    · subst i
      have root : h.find lo = lo := by
        rw [h.find_eq lo, par, ite_eq_right (Nat.ne_of_lt lt), hl, ite_eq_left rfl]
      simp only [hh, ↓reduceIte, ite_eq_right (Nat.ne_of_lt lt), root]
    · rw [ite_eq_right same]
      by_cases p : parentAt g.parent i = i
      · simp only [p, ↓reduceIte, ite_eq_right same]
      · rw [ite_eq_right p, ite_eq_right p]
        exact ih _ (Nat.lt_of_le_of_ne (g.parent_le i) p)

private def endpoints (ps : List (Nat × Nat)) : List Nat :=
  ps.flatMap fun p => [p.1, p.2]

private structure Merged (g h : EGraph E U) (ps : List (Nat × Nat)) : Prop where
  nodes : h.nodes = g.nodes
  keep : ∀ i j, g.find i = g.find j → h.find i = h.find j
  join : ∀ p ∈ ps, h.find p.1 = h.find p.2
  stable : ∀ i, (∀ j ∈ endpoints ps, g.find i ≠ g.find j) → h.find i = g.find i ∧
      ∀ k, h.find i = h.find k → g.find i = g.find k

private theorem merged_one (g : EGraph E U) (i j : Nat) (hi : i < g.nodes.size)
    (hj : j < g.nodes.size) (s : key g i = key g j) :
    Merged g (g.congUnion i j) [(i,j)] := by
  unfold key at s
  rw [congUnion, dite_eq_left s, unionEv]
  split
  · rename_i a
    have hf := find_link g _ _ a.1 a.2 (.trans (.symm (g.find_conv j))
      (.trans (.symm (g.conv_of_sig_eq s)) (g.find_conv i))) ⟨.cong,i,j⟩ (g.find_root j) (g.find_root i)
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro x y e
      rw [hf, hf, e]
    · intro p hp
      cases List.mem_singleton.mp hp
      rw [hf, hf, ite_eq_right (Nat.ne_of_lt a.1), ite_eq_left rfl]
    · intro x ne
      rw [hf, ite_eq_right (ne j (by simp [endpoints]))]
      refine ⟨rfl, ?_⟩
      intro k eq
      rw [hf] at eq
      split at eq
      · exact absurd eq (ne i (by simp [endpoints]))
      · exact eq
  · rename_i a
    split
    · rename_i b
      have hf := find_link g _ _ b.1 b.2 (.trans (.symm (g.find_conv i))
        (.trans (g.conv_of_sig_eq s) (g.find_conv j))) ⟨.cong,i,j⟩ (g.find_root i) (g.find_root j)
      refine ⟨rfl, ?_, ?_, ?_⟩
      · intro x y e
        rw [hf, hf, e]
      · intro p hp
        cases List.mem_singleton.mp hp
        rw [hf, hf, ite_eq_left rfl, ite_eq_right (Nat.ne_of_lt b.1)]
      · intro x ne
        rw [hf, ite_eq_right (ne i (by simp [endpoints]))]
        refine ⟨rfl, ?_⟩
        intro k eq
        rw [hf] at eq
        split at eq
        · exact absurd eq (ne j (by simp [endpoints]))
        · exact eq
    · rename_i b
      refine ⟨rfl, fun _ _ => id, ?_, fun _ _ => ⟨rfl, fun _ => id⟩⟩
      intro p hp
      cases List.mem_singleton.mp hp
      have := g.find_lt hi
      have := g.find_lt hj
      dsimp
      omega

private theorem Merged.key_eq {g h : EGraph E U} {ps} (m : Merged g h ps)
    (i j : Nat) (eq : key g i = key g j) : key h i = key h j := by
  have aux (i : Nat) : key h i = sigOf h.find (key g i) := by
    simp only [key, nodeOf, m.nodes]
    cases nodeAt g.nodes i with
    | bvar => rfl
    | app op ks =>
      simp only [sigOf, List.map_map]
      exact congrArg (ENode.app op) (List.map_congr_left fun k _ =>
        m.keep k (g.find k) (g.find_find k).symm)
  rw [aux, aux, eq]

private theorem merged_fold (ps : List (Nat × Nat)) (g : EGraph E U)
    (hp : ∀ p ∈ ps, p.1 < g.nodes.size ∧ p.2 < g.nodes.size ∧ key g p.1 = key g p.2) :
    Merged g (ps.foldl (fun h p => h.congUnion p.1 p.2) g) ps := by
  induction ps generalizing g with
  | nil => exact ⟨rfl, fun _ _ => id, (fun _ h => by cases h), fun _ _ => ⟨rfl, fun _ => id⟩⟩
  | cons p ps ih =>
    obtain ⟨a,b,c⟩ := hp p List.mem_cons_self
    have m := merged_one g _ _ a b c
    have n := ih (g.congUnion p.1 p.2) (by
      intro q hq
      obtain ⟨x,y,z⟩ := hp q (List.mem_cons_of_mem p hq)
      rw [m.nodes]
      exact ⟨x,y,m.key_eq _ _ z⟩)
    refine ⟨n.nodes.trans m.nodes, fun i j e => n.keep _ _ (m.keep i j e), ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact n.keep _ _ (m.join _ List.mem_cons_self)
      · exact n.join q hq
    · intro i ne
      have e := m.stable i (by
        intro j hj
        apply ne j
        simp only [endpoints, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hj ⊢
        exact List.mem_append_left _ hj)
      have e' := n.stable i (by
        intro j hj eq
        apply ne j _ (e.2 _ eq)
        exact List.mem_append_right _ hj)
      exact ⟨e'.1.trans e.1, fun k eq => e.2 k (e'.2 k eq)⟩

private theorem merged_round (g : EGraph E U) : Merged g g.congRound g.congPairs :=
  merged_fold _ _ fun _ hp =>
    let h := congPairs_spec g hp
    ⟨h.2.2.1, h.2.2.2, h.1⟩

private theorem round_agree (g : EGraph E U) (i j : Nat) (hi : i < g.nodes.size)
    (hj : j < g.nodes.size) (e : key g i = key g j) :
    g.congRound.find i = g.congRound.find j := by
  have step (k : Nat) (hk : k < g.nodes.size) :
      ∃ a, (congScan g g.find).seen[key g k]? = some a ∧
        g.congRound.find k = g.congRound.find a := by
    obtain ⟨a, ha, r⟩ := (congScan_inv g).covered k (Or.inr (List.mem_range.mpr hk))
    refine ⟨a, ha, ?_⟩
    rcases r with r | r
    · exact (merged_round g).keep _ _ r
    · apply (merged_round g).join (k,a)
      rw [congPairs, rootAt_rootsOf, List.mem_reverse]
      exact r
  obtain ⟨a,ha,ea⟩ := step i hi
  obtain ⟨b,hb,eb⟩ := step j hj
  rw [e, hb] at ha
  cases ha
  exact ea.trans eb.symm

/-- One reverse index, keyed by a child class or by a whole signature.
Old entries are harmless. Membership is only a reason to rescan a node. -/
private inductive Dep where
  | child (r : Nat)
  | shape (s : ENode)
  deriving DecidableEq, Hashable

private abbrev Index := Std.HashMap Dep (Std.TreeSet Nat)

private def deps (g : EGraph E U) (i : Nat) : List Dep :=
  .shape (key g i) :: (g.nodeOf i).kids.map (fun k => .child (g.find k))

private def users (b : Index) (d : Dep) : Std.TreeSet Nat := b[d]?.getD ∅

private def record (b : Index) (entry : Dep × Nat) : Index :=
  b.insert entry.1 ((users b entry.1).insert entry.2)

private def register (g : EGraph E U) (b : Index) (xs : List Nat) : Index :=
  (xs.flatMap fun i => (deps g i).map fun d => (d,i)).foldl record b

private theorem registered (entries : List (Dep × Nat)) (b : Index) (d : Dep) (i : Nat)
    (hit : i ∈ users b d ∨ (d,i) ∈ entries) : i ∈ users (entries.foldl record b) d := by
  induction entries generalizing b with
  | nil => exact hit.resolve_right (by simp)
  | cons p ps ih =>
    apply ih
    rcases hit with h | h
    · left
      simp only [record, users, Std.HashMap.getElem?_insert]
      split
      · rename_i e
        rw [eq_of_beq e]
        exact Std.TreeSet.mem_insert.mpr (Or.inr h)
      · exact h
    · rcases List.mem_cons.mp h with rfl | h
      · left
        simp [record, users]
      · exact Or.inr h

private def Indexed (g : EGraph E U) (b : Index) : Prop :=
  ∀ i, i < g.nodes.size → ∀ d ∈ deps g i, i ∈ users b d

private theorem register_spec (g : EGraph E U) (b : Index) (xs : List Nat)
    (old : ∀ i, i < g.nodes.size → i ∉ xs → ∀ d ∈ deps g i, i ∈ users b d) :
    Indexed g (register g b xs) := by
  intro i hi d hd
  apply registered
  by_cases m : i ∈ xs
  · exact Or.inr (List.mem_flatMap.mpr ⟨i,m,List.mem_map.mpr ⟨d,hd,rfl⟩⟩)
  · exact Or.inl (old i hi m d hd)

/-- Deduplicate both the lookup keys and their combined answer. Sorting by
identifier keeps the first witness of each signature and the merge order. -/
private def gather (b : Index) (ks : List Dep) : List Nat :=
  (Std.TreeSet.ofList ((Std.HashSet.ofList ks).toList.flatMap
    (fun d => (users b d).toList))).toList

private theorem gather_hit (b : Index) (ks : List Dep) {d : Dep} {i : Nat}
    (hd : d ∈ ks) (hi : i ∈ users b d) : i ∈ gather b ks := by
  simp only [gather, Std.TreeSet.mem_toList, Std.TreeSet.mem_ofList, List.contains_iff_mem]
  apply List.mem_flatMap.mpr
  refine ⟨d, ?_, ?_⟩
  · rw [Std.HashSet.mem_toList, Std.HashSet.mem_ofList, List.contains_iff_mem]
    exact hd
  · exact Std.TreeSet.mem_toList.mpr hi

private def dirty (g : EGraph E U) (b : Index) (ps : List (Nat × Nat)) :=
  gather b ((endpoints ps).map fun k => .child (g.find k))

private theorem untouched (g : EGraph E U) (b : Index) (h : Indexed g b)
    (i : Nat) (hi : i < g.nodes.size) (miss : i ∉ dirty g b g.congPairs) :
    key g.congRound i = key g i ∧ deps g.congRound i = deps g i := by
  have m := merged_round g
  have same (k : Nat) (hk : k ∈ (g.nodeOf i).kids) : g.congRound.find k = g.find k := by
    refine (m.stable k ?_).1
    intro j hj eq
    apply miss
    apply gather_hit b _ (d := .child (g.find j)) (List.mem_map.mpr ⟨j,hj,rfl⟩)
    apply h i hi
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k,hk,congrArg Dep.child eq⟩)
  have node : g.congRound.nodeOf i = g.nodeOf i := by rw [nodeOf, m.nodes]; rfl
  have shape : key g.congRound i = key g i := by
    rw [key, key, node]
    cases hn : g.nodeOf i with
    | bvar => rfl
    | app op ks =>
      rw [hn] at same
      exact congrArg (ENode.app op) (List.map_congr_left same)
  refine ⟨shape, ?_⟩
  rw [deps, deps, shape, node]
  exact congrArg (List.cons _) (List.map_congr_left fun k hk => congrArg Dep.child (same k hk))

/-- A signature with a possible proposal. The two folds need agree only on
these keys. A single-class signature can never contribute a pair. -/
private def Active (g : EGraph E U) (s : ENode) : Prop :=
  ∃ i j, i < g.nodes.size ∧ j < g.nodes.size ∧ key g i = s ∧ key g j = s ∧ g.find i ≠ g.find j

private def Covers (g : EGraph E U) (xs : List Nat) : Prop :=
  ∀ i, i < g.nodes.size → Active g (key g i) → i ∈ xs

private def Aligned (g : EGraph E U) (a b : CongScan) : Prop :=
  a.pairs = b.pairs ∧ ∀ s, Active g s → a.seen[s]? = b.seen[s]?

private theorem idle (g : EGraph E U) (a : CongScan) {done} (inv : ScanInv g a done)
    (i : Nat) (hi : i < g.nodes.size) (inactive : ¬ Active g (key g i)) :
    Aligned g (congStep g g.find a i) a := by
  unfold congStep
  dsimp only
  split
  · rename_i j hj
    have same : g.find i = g.find j := by
      obtain ⟨lt,e⟩ := inv.seen _ _ hj
      by_cases ne : g.find i = g.find j
      · exact ne
      · exact absurd ⟨i,j,hi,lt,rfl,e,ne⟩ inactive
    rw [ite_eq_left same]
    exact ⟨rfl, fun _ _ => rfl⟩
  · refine ⟨rfl, ?_⟩
    intro s hs
    rw [Std.HashMap.getElem?_insert]
    split
    · rename_i e
      exact absurd ((show key g i = s from eq_of_beq e).symm ▸ hs) inactive
    · rfl

private theorem scan_eq (g : EGraph E U) (xs : List Nat) (cover : Covers g xs)
    (ys : List Nat) (bound : ∀ i ∈ ys, i < g.nodes.size) (a b : CongScan) {p q}
    (ia : ScanInv g a p) (ib : ScanInv g b q) (ab : Aligned g a b) :
    (ys.foldl (congStep g g.find) a).pairs =
      ((ys.filter (· ∈ xs)).foldl (congStep g g.find) b).pairs := by
  induction ys generalizing a b p q with
  | nil => exact ab.1
  | cons i ys ih =>
    have hi := bound i List.mem_cons_self
    have rest := fun k hk => bound k (List.mem_cons_of_mem i hk)
    have ai := congStep_inv g ia hi
    rw [List.foldl_cons, List.filter_cons]
    by_cases active : Active g (key g i)
    · rw [ite_eq_left (decide_eq_true (cover i hi active)), List.foldl_cons]
      apply ih rest _ _ ai (congStep_inv g ib hi)
      have eq := ab.2 _ active
      unfold key at eq
      unfold congStep
      dsimp only
      rw [eq]
      split
      · split
        · exact ab
        · exact ⟨congrArg (List.cons _) ab.1, ab.2⟩
      · refine ⟨ab.1, ?_⟩
        intro s hs
        rw [Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert, ab.2 s hs]
    · have aa := idle g a ia i hi active
      split
      · have bb := idle g b ib i hi active
        rw [List.foldl_cons]
        exact ih rest _ _ ai (congStep_inv g ib hi)
          ⟨aa.1.trans (ab.1.trans bb.1.symm),
           fun s h => (aa.2 s h).trans ((ab.2 s h).trans (bb.2 s h).symm)⟩
      · exact ih rest _ _ ai ib
          ⟨aa.1.trans ab.1, fun s h => (aa.2 s h).trans (ab.2 s h)⟩

private def work (g : EGraph E U) (b : Index) (xs : List Nat) :=
  (gather b (xs.map fun i => .shape (key g i))).filter (· < g.nodes.size)

private theorem work_sorted (g : EGraph E U) (b : Index) (xs : List Nat) :
    (work g b xs).Pairwise (· < ·) := by
  apply List.Pairwise.filter
  exact Std.TreeSet.ordered_toList.imp fun h => Nat.compare_eq_lt.mp h

private theorem next_cover (g : EGraph E U) (b b' : Index) (h : Indexed g b)
    (h' : Indexed g.congRound b') :
    Covers g.congRound (work g.congRound b' (dirty g b g.congPairs)) := by
  intro i hi act
  obtain ⟨j,k,hj,hk,ej,ek,ne⟩ := act
  have nodes := (merged_round g).nodes
  rw [nodes] at hj hk
  have someDirty : j ∈ dirty g b g.congPairs ∨ k ∈ dirty g b g.congPairs := by
    by_cases a : j ∈ dirty g b g.congPairs
    · exact Or.inl a
    by_cases c : k ∈ dirty g b g.congPairs
    · exact Or.inr c
    exfalso
    apply ne
    apply round_agree _ _ _ hj hk
    rw [← (untouched g b h j hj a).1, ← (untouched g b h k hk c).1, ej, ek]
  apply List.mem_filter.mpr
  refine ⟨gather_hit _ _ (d := .shape (key g.congRound i)) ?_
    (h' i hi _ List.mem_cons_self), decide_eq_true hi⟩
  rcases someDirty with a | a
  · exact List.mem_map.mpr ⟨j,a,congrArg Dep.shape ej⟩
  · exact List.mem_map.mpr ⟨k,a,congrArg Dep.shape ek⟩

private def proposals (g : EGraph E U) (xs : List Nat) :=
  (xs.foldl (congStep g g.find) ⟨∅, []⟩).pairs.reverse

private theorem proposals_eq (g : EGraph E U) (xs : List Nat) (cover : Covers g xs)
    (lt : ∀ i ∈ xs, i < g.nodes.size) (ord : xs.Pairwise (· < ·)) :
    proposals g xs = g.congPairs := by
  have same : (List.range g.nodes.size).filter (· ∈ xs) = xs := by
    have sorted : ((List.range g.nodes.size).filter (· ∈ xs)).Pairwise (· < ·) :=
      List.pairwise_lt_range.filter _
    apply List.Perm.eq_of_pairwise (le := (· < ·)) (fun _ _ _ _ a b => by omega) sorted ord
    apply (List.perm_ext_iff_of_nodup (sorted.imp Nat.ne_of_lt) (ord.imp Nat.ne_of_lt)).mpr
    intro i
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨lt i h,h⟩⟩
  have init : ScanInv g ⟨∅, []⟩ (fun _ => False) :=
    ⟨by intro s j h; simp at h, fun _ h => h.elim, (fun _ h => by cases h)⟩
  rw [congPairs, rootAt_rootsOf, congScan, scan_eq g xs cover _ (fun _ hi => List.mem_range.mp hi)
    _ _ init init ⟨rfl, fun _ _ => rfl⟩, same]
  rfl

private def drive : Nat → EGraph E U → Index → List (Nat × Nat) → EGraph E U
  | 0, g, _, _ => g
  | _+1, g, _, [] => g
  | n+1, g, idx, p :: ps =>
    let xs := dirty g idx (p :: ps)
    let h := (p :: ps).foldl (fun s pair => s.congUnion pair.1 pair.2) g
    let idx' := register h idx xs
    let todo := work h idx' xs
    drive n h idx' (proposals h todo)

private theorem drive_eq (n : Nat) (g : EGraph E U) (b : Index) (h : Indexed g b) :
    drive n g b g.congPairs = rebuildLoop n g := by
  induction n generalizing g b with
  | zero => rfl
  | succ n ih =>
    let xs := dirty g b g.congPairs
    let idx := register g.congRound b xs
    have upd : Indexed g.congRound idx := by
      apply register_spec
      intro i hi miss d hd
      rw [(merged_round g).nodes] at hi
      rw [(untouched g b h i hi miss).2] at hd
      exact h _ hi _ hd
    have step : proposals g.congRound (work g.congRound idx xs) = g.congRound.congPairs :=
      proposals_eq _ _ (next_cover g b _ h upd) (fun _ he =>
        of_decide_eq_true (List.mem_filter.mp he).2) (work_sorted ..)
    rw [rebuildLoop]
    cases pairs : g.congPairs with
    | nil => rfl
    | cons p ps =>
      rw [drive, ite_eq_right (by simp)]
      rw [← ih _ idx upd, ← step]
      unfold idx xs congRound
      rw [pairs]

/-- Build the reverse index only if the first scan proposes a merge. -/
def run (g : EGraph E U) (ps : List (Nat × Nat)) :=
  if ps.isEmpty then g
  else drive (parentSum g + 1) g (register g ∅ (List.range g.nodes.size)) ps

theorem run_eq (g : EGraph E U) : run g (congPairs g) = rebuild g := by
  unfold run rebuild
  split
  · rename_i done
    rw [rebuildLoop, ite_eq_left done]
  · apply drive_eq
    apply register_spec
    intro i hi miss
    exact absurd (List.mem_range.mpr hi) miss

end Rebuild

def rebuildFast (g : EGraph E U) := Rebuild.run g (congPairs g)

@[csimp] theorem rebuild_csimp : @rebuild = @rebuildFast :=
  funext fun _ => funext fun _ => funext fun g => (Rebuild.run_eq g).symm

end EGraph

end Aurora.Rewrite.EqSat
end
