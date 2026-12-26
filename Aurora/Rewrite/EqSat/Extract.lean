module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Rewrite.EqSat.Closure

/-!
# Cost-guided extraction with a minimality theorem

`bestTable` computes, for every class, the cost of a cheapest tree the class
represents and the member that starts it. `extractBest` reads a term out of
that table. `extractBest_minimal`: when every operator has positive cost, a
term comes back for every identifier of the bank, the class represents it,
and no term the class represents is cheaper.

The table is a fixed point of `relax`, which lets a member offer its class
the sum of its own cost and its children's current class costs.

* An entry never claims less than its member costs under the current table
  (`Sound`, preserved by every `relax`). With positive operator costs the
  children of an entry are strictly cheaper than the entry, so following
  entries ends, within a fuel of the entry's cost.
* At a fixed point no member can offer less than its class has (`Stable`),
  so by induction on a represented term its class costs at most the term.
* The loop reaches a fixed point: every offer that is taken lowers the sum
  of the entries, and the fuel is one more than that sum.

A tie is never taken, so an entry changes only when its cost drops.
-/

public section

namespace Aurora.Rewrite.EqSat

open Aurora.Core Aurora.Core.ABT Aurora.Core.Judge

variable {E : Judge.GlobalEnv} {U : UnfoldSet}

/-- Per class representative: `(cost, member)` of the cheapest tree found. -/
abbrev CostTable := Array (Option (Nat × Nat))

@[expose] def entryAt (best : CostTable) (r : Nat) : Option (Nat × Nat) := (best[r]?).getD none
@[expose] def costAt (best : CostTable) (r : Nat) : Option Nat := (entryAt best r).map (·.1)
@[expose] def memberAt (best : CostTable) (r : Nat) : Nat := ((entryAt best r).map (·.2)).getD r

/-- Cost of a child list under class costs, with the padding of `kidsOf`:
a missing child is the variable `.bvar 0`, of cost one. -/
@[expose] def kidsCostIn (cst : Nat → Option Nat) : List Nat → List Nat → Option Nat
  | [], _ => some 0
  | _ :: ks, [] => (kidsCostIn cst ks []).map (1 + ·)
  | _ :: ks, i :: is =>
    match cst i, kidsCostIn cst ks is with
    | some a, some b => some (a + b)
    | _, _ => none

/-- Cost of the tree a member starts, when all its child classes have one. -/
@[expose] def memberCost (opCost : KernelOp → Nat) (cst : Nat → Option Nat) : ENode → Option Nat
  | .bvar _ => some 1
  | .app op is => (kidsCostIn cst op.valence is).map (opCost op + ·)

/-- What member `m` offers its class: its cost, if the class has no entry
or a strictly dearer one. -/
@[expose] def offer (opCost : KernelOp → Nat) (g : EGraph E U) (root : Nat → Nat)
    (best : CostTable) (m : Nat) : Option Nat :=
  match memberCost opCost (fun k => costAt best (root k)) (g.nodeOf m) with
  | none => none
  | some c =>
    match costAt best (root m) with
    | some c₀ => if c < c₀ then some c else none
    | none => some c

@[expose] def relax (opCost : KernelOp → Nat) (g : EGraph E U) (root : Nat → Nat)
    (best : CostTable) (m : Nat) : CostTable :=
  match offer opCost g root best m with
  | none => best
  | some c => best.setIfInBounds (root m) (some (c, m))

/-! ## Reading and writing entries -/

theorem entryAt_set (best : CostTable) (r₀ : Nat) (v : Nat × Nat) (r : Nat) :
    entryAt (best.setIfInBounds r₀ (some v)) r =
      if r = r₀ ∧ r₀ < best.size then some v else entryAt best r := by
  unfold entryAt
  by_cases e : r = r₀
  · subst e
    by_cases lt : r < best.size
    · have cond : r = r ∧ r < best.size := ⟨rfl, lt⟩
      rw [Array.getElem?_setIfInBounds_self_of_lt lt, ite_eq_left cond] <;> rfl
    · have ncond : ¬(r = r ∧ r < best.size) := fun h => lt h.2
      have out : (best.setIfInBounds r (some v)).size ≤ r := by
        rw [Array.size_setIfInBounds]
        exact Nat.le_of_not_lt lt
      rw [ite_eq_right ncond, Array.getElem?_eq_none out,
        Array.getElem?_eq_none (Nat.le_of_not_lt lt)]
  · have ncond : ¬(r = r₀ ∧ r₀ < best.size) := fun h => e h.1
    rw [Array.getElem?_setIfInBounds_ne (fun h => e h.symm), ite_eq_right ncond]

theorem entryAt_lt {best : CostTable} {r : Nat} {v : Nat × Nat} (h : entryAt best r = some v) :
    r < best.size := by
  apply Nat.lt_of_not_le
  intro ge
  unfold entryAt at h
  rw [Array.getElem?_eq_none ge] at h
  cases h

theorem costAt_some {best : CostTable} {r c : Nat} (h : costAt best r = some c) :
    ∃ m, entryAt best r = some (c, m) := by
  unfold costAt at h
  cases he : entryAt best r with
  | none => rw [he] at h; cases h
  | some v =>
    rw [he] at h
    cases h
    exact ⟨v.2, rfl⟩

theorem costAt_of_entry {best : CostTable} {r c m : Nat} (h : entryAt best r = some (c, m)) :
    costAt best r = some c := by
  unfold costAt
  rw [h]
  rfl

theorem entryAt_replicate (n r : Nat) : entryAt (Array.replicate n none) r = none := by
  unfold entryAt
  rw [Array.getElem?_replicate]
  split <;> rfl

/-! ## Offers -/

section Table

variable (opCost : KernelOp → Nat) (g : EGraph E U)

theorem offer_some {root : Nat → Nat} {best : CostTable} {m c : Nat}
    (h : offer opCost g root best m = some c) :
    memberCost opCost (fun k => costAt best (root k)) (g.nodeOf m) = some c ∧
      ∀ c₀, costAt best (root m) = some c₀ → c < c₀ := by
  unfold offer at h
  cases hm : memberCost opCost (fun k => costAt best (root k)) (g.nodeOf m) with
  | none => rw [hm] at h; cases h
  | some c' =>
    rw [hm] at h
    dsimp only at h
    cases hc : costAt best (root m) with
    | none =>
      rw [hc] at h
      cases h
      exact ⟨rfl, fun _ no => by cases no⟩
    | some c₀ =>
      rw [hc] at h
      dsimp only at h
      split at h
      · rename_i lt
        cases h
        refine ⟨rfl, fun c₁ e => ?_⟩
        cases e
        exact lt
      · cases h

/-- No offer: whatever the member costs, its class already has that or less. -/
theorem offer_none {root : Nat → Nat} {best : CostTable} {m : Nat}
    (h : offer opCost g root best m = none) {c : Nat}
    (hm : memberCost opCost (fun k => costAt best (root k)) (g.nodeOf m) = some c) :
    ∃ c₀, costAt best (root m) = some c₀ ∧ c₀ ≤ c := by
  unfold offer at h
  rw [hm] at h
  dsimp only at h
  cases hc : costAt best (root m) with
  | none => rw [hc] at h; cases h
  | some c₀ =>
    rw [hc] at h
    dsimp only at h
    split at h
    · cases h
    · rename_i nlt
      exact ⟨c₀, rfl, Nat.le_of_not_lt nlt⟩

/-! ## Monotonicity -/

/-- Every class cost of `best` is matched or beaten in `best'`. -/
@[expose] def Below (best' best : CostTable) : Prop :=
  ∀ r a, costAt best r = some a → ∃ a', costAt best' r = some a' ∧ a' ≤ a

theorem kidsCostIn_mono {cst cst' : Nat → Option Nat}
    (le : ∀ i a, cst i = some a → ∃ a', cst' i = some a' ∧ a' ≤ a) :
    (ks is : List Nat) → {kc : Nat} → kidsCostIn cst ks is = some kc →
      ∃ kc', kidsCostIn cst' ks is = some kc' ∧ kc' ≤ kc
  | [], _, _, h => by
    simp only [kidsCostIn] at h ⊢
    cases h
    exact ⟨0, rfl, Nat.le_refl _⟩
  | _ :: ks, [], _, h => by
    simp only [kidsCostIn, Option.map_eq_some_iff] at h ⊢
    obtain ⟨b, hb, rfl⟩ := h
    obtain ⟨b', hb', le'⟩ := kidsCostIn_mono le ks [] hb
    exact ⟨1 + b', ⟨b', hb', rfl⟩, Nat.add_le_add_left le' 1⟩
  | _ :: ks, i :: is, kc, h => by
    simp only [kidsCostIn] at h ⊢
    cases ha : cst i with
    | none => rw [ha] at h; cases h
    | some a =>
      cases hb : kidsCostIn cst ks is with
      | none => rw [ha, hb] at h; cases h
      | some b =>
        rw [ha, hb] at h
        cases h
        obtain ⟨a', ha', lea⟩ := le i a ha
        obtain ⟨b', hb', leb⟩ := kidsCostIn_mono le ks is hb
        rw [ha', hb']
        exact ⟨a' + b', rfl, Nat.add_le_add lea leb⟩

theorem memberCost_mono {cst cst' : Nat → Option Nat}
    (le : ∀ i a, cst i = some a → ∃ a', cst' i = some a' ∧ a' ≤ a) (nd : ENode) {c : Nat}
    (h : memberCost opCost cst nd = some c) :
    ∃ c', memberCost opCost cst' nd = some c' ∧ c' ≤ c := by
  cases nd with
  | bvar i => exact ⟨c, h, Nat.le_refl _⟩
  | app op is =>
    simp only [memberCost, Option.map_eq_some_iff] at h ⊢
    obtain ⟨kc, hk, rfl⟩ := h
    obtain ⟨kc', hk', le'⟩ := kidsCostIn_mono le op.valence is hk
    exact ⟨opCost op + kc', ⟨kc', hk', rfl⟩, Nat.add_le_add_left le' _⟩

theorem relax_size (root : Nat → Nat) (best : CostTable) (m : Nat) :
    (relax opCost g root best m).size = best.size := by
  unfold relax
  split
  · rfl
  · exact Array.size_setIfInBounds

theorem relax_below (root : Nat → Nat) (best : CostTable) (m : Nat) :
    Below (relax opCost g root best m) best := by
  intro r a ha
  unfold relax
  cases ho : offer opCost g root best m with
  | none => exact ⟨a, ha, Nat.le_refl _⟩
  | some c =>
    dsimp only
    obtain ⟨m₀, he⟩ := costAt_some ha
    by_cases cond : r = root m ∧ root m < best.size
    · refine ⟨c, costAt_of_entry (m := m) ?_, ?_⟩
      · rw [entryAt_set, ite_eq_left cond]
      · have := (offer_some opCost g ho).2 a (by rw [← cond.1]; exact ha)
        exact Nat.le_of_lt this
    · refine ⟨a, costAt_of_entry (m := m₀) ?_, Nat.le_refl _⟩
      rw [entryAt_set, ite_eq_right cond]
      exact he

/-! ## Entries never undercut their members -/

/-- Each entry names a member of its class whose cost under the current
table is at most the entry. -/
structure Sound (best : CostTable) : Prop where
  size : best.size = g.nodes.size
  entry : ∀ r c m, entryAt best r = some (c, m) → g.find m = r ∧
    ∃ kc, memberCost opCost (fun k => costAt best (g.find k)) (g.nodeOf m) = some kc ∧ kc ≤ c

theorem relax_sound {best : CostTable} (sound : Sound opCost g best) (m : Nat) :
    Sound opCost g (relax opCost g g.find best m) := by
  have below := relax_below opCost g g.find best m
  have mono : ∀ i a, costAt best (g.find i) = some a →
      ∃ a', costAt (relax opCost g g.find best m) (g.find i) = some a' ∧ a' ≤ a :=
    fun i a h => below (g.find i) a h
  refine ⟨(relax_size opCost g g.find best m).trans sound.size, ?_⟩
  · intro r c m' he
    cases ho : offer opCost g g.find best m with
    | none =>
      have same : relax opCost g g.find best m = best := by
        unfold relax
        rw [ho]
      rw [same] at he ⊢
      exact sound.entry r c m' he
    | some c₁ =>
      have shape : relax opCost g g.find best m =
          best.setIfInBounds (g.find m) (some (c₁, m)) := by
        unfold relax
        rw [ho]
      by_cases cond : r = g.find m ∧ g.find m < best.size
      · rw [shape, entryAt_set, ite_eq_left cond] at he
        cases he
        obtain ⟨kc', hk', le'⟩ := memberCost_mono opCost mono _ (offer_some opCost g ho).1
        exact ⟨cond.1.symm, kc', hk', le'⟩
      · have old : entryAt best r = some (c, m') := by
          rw [shape, entryAt_set, ite_eq_right cond] at he
          exact he
        obtain ⟨cls, kc, hk, le⟩ := sound.entry r c m' old
        obtain ⟨kc', hk', le'⟩ := memberCost_mono opCost mono _ hk
        exact ⟨cls, kc', hk', Nat.le_trans le' le⟩

theorem foldl_relax_sound : (l : List Nat) → {best : CostTable} → Sound opCost g best →
    Sound opCost g (l.foldl (relax opCost g g.find) best)
  | [], _, s => s
  | m :: rest, _, s => foldl_relax_sound rest (relax_sound opCost g s m)

/-! ## Every class gets an entry -/

/-- The classes of the first `k` identifiers have entries. -/
@[expose] def CoveredTo (best : CostTable) (k : Nat) : Prop :=
  ∀ m, m < k → ∃ c, costAt best (g.find m) = some c

private theorem coveredTo_singleton_witness :
    CoveredTo ((EGraph.empty (E := fun _ => none) (U := fun _ => false)).push (.bvar 0) (fun _ h => nomatch h))
      #[some (1, 0)] 1 := by
  intro m hm
  obtain rfl : m = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hm)
  exact ⟨1, rfl⟩

theorem CoveredTo.below {best best' : CostTable} {k : Nat} (cov : CoveredTo g best k)
    (below : Below best' best) : CoveredTo g best' k := by
  intro m lt
  obtain ⟨c, hc⟩ := cov m lt
  obtain ⟨c', hc', _⟩ := below _ c hc
  exact ⟨c', hc'⟩

theorem kidsCostIn_some {cst : Nat → Option Nat} : (ks is : List Nat) →
    (∀ i ∈ is, ∃ a, cst i = some a) → ∃ kc, kidsCostIn cst ks is = some kc
  | [], _, _ => ⟨0, rfl⟩
  | _ :: ks, [], _ => by
    obtain ⟨b, hb⟩ := kidsCostIn_some (cst := cst) ks [] (fun _ no => by cases no)
    simp only [kidsCostIn, hb]
    exact ⟨1 + b, rfl⟩
  | _ :: ks, i :: is, h => by
    obtain ⟨a, ha⟩ := h i List.mem_cons_self
    obtain ⟨b, hb⟩ := kidsCostIn_some ks is (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simp only [kidsCostIn, ha, hb]
    exact ⟨a + b, rfl⟩

/-- Identifiers are in dependency order, so relaxing them in order gives
each class an entry by the time its first member is reached. -/
theorem relax_covers {best : CostTable} {k : Nat} (cov : CoveredTo g best k)
    (size : best.size = g.nodes.size) (lt : k < g.nodes.size) :
    CoveredTo g (relax opCost g g.find best k) (k + 1) := by
  intro m hm
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with old | e
  · exact (cov.below g (relax_below opCost g g.find best k)) m old
  · subst e
    have kids : ∃ c, memberCost opCost (fun j => costAt best (g.find j)) (g.nodeOf m) = some c := by
      cases hn : g.nodeOf m with
      | bvar i => exact ⟨1, rfl⟩
      | app op is =>
        obtain ⟨kc, hk⟩ := kidsCostIn_some (cst := fun j => costAt best (g.find j)) op.valence is
          (fun j hj => cov j (g.kids_lt m j (by
            change j ∈ (g.nodeOf m).kids
            rw [hn]
            exact hj)))
        simp only [memberCost, hk]
        exact ⟨opCost op + kc, rfl⟩
    obtain ⟨c, hc⟩ := kids
    cases ho : offer opCost g g.find best m with
    | none =>
      obtain ⟨c₀, h₀, _⟩ := offer_none opCost g ho hc
      have same : relax opCost g g.find best m = best := by
        unfold relax
        rw [ho]
      rw [same]
      exact ⟨c₀, h₀⟩
    | some c₁ =>
      have shape : relax opCost g g.find best m =
          best.setIfInBounds (g.find m) (some (c₁, m)) := by
        unfold relax
        rw [ho]
      have inb : g.find m = g.find m ∧ g.find m < best.size :=
        ⟨rfl, by rw [size]; exact g.find_lt lt⟩
      refine ⟨c₁, costAt_of_entry (m := m) ?_⟩
      rw [shape, entryAt_set, ite_eq_left inb]

theorem foldl_relax_covers : (n k : Nat) → {best : CostTable} → CoveredTo g best k →
    best.size = g.nodes.size → k + n ≤ g.nodes.size →
    CoveredTo g ((List.range' k n).foldl (relax opCost g g.find) best) (k + n)
  | 0, _, _, cov, _, _ => cov
  | n + 1, k, best, cov, size, le => by
    have step := relax_covers opCost g cov size (by omega)
    have size' : (relax opCost g g.find best k).size = g.nodes.size :=
      (relax_size opCost g g.find best k).trans size
    have all := foldl_relax_covers n (k + 1) step size' (by omega)
    have e : k + 1 + n = k + (n + 1) := by omega
    rw [e] at all
    exact all

/-! ## The loop ends at a fixed point -/

/-- Sum of the entries: the measure of `settle`. -/
@[expose] def tableSum (best : CostTable) : Nat :=
  sumTo (fun r => (costAt best r).getD 0) best.size

theorem relax_sum_lt {best : CostTable} {m c : Nat}
    (ho : offer opCost g g.find best m = some c)
    (has : ∃ c₀, costAt best (g.find m) = some c₀) :
    tableSum (relax opCost g g.find best m) < tableSum best := by
  obtain ⟨c₀, h₀⟩ := has
  obtain ⟨m₀, he⟩ := costAt_some h₀
  have inb := entryAt_lt he
  have shape : relax opCost g g.find best m = best.setIfInBounds (g.find m) (some (c, m)) := by
    unfold relax
    rw [ho]
  have lt := (offer_some opCost g ho).2 c₀ h₀
  have at_r : ∀ r, costAt (best.setIfInBounds (g.find m) (some (c, m))) r =
      if r = g.find m then some c else costAt best r := by
    intro r
    unfold costAt
    rw [entryAt_set]
    by_cases e : r = g.find m
    · have cond : r = g.find m ∧ g.find m < best.size := ⟨e, inb⟩
      rw [ite_eq_left cond, ite_eq_left e]
      rfl
    · have ncond : ¬(r = g.find m ∧ g.find m < best.size) := fun h => e h.1
      rw [ite_eq_right ncond, ite_eq_right e]
  rw [shape]
  unfold tableSum
  rw [Array.size_setIfInBounds]
  refine sumTo_lt (x := g.find m) ?_ ?_ _ inb
  · intro r
    rw [at_r]
    by_cases e : r = g.find m
    · rw [ite_eq_left e, e, h₀]
      exact Nat.le_of_lt lt
    · rw [ite_eq_right e]
      exact Nat.le_refl _
  · rw [at_r, ite_eq_left rfl, h₀]
    exact lt

/-- One pass over a list of identifiers never raises the sum, and lowers it
if any of them had an offer at the start. -/
theorem foldl_relax_sum : (l : List Nat) → {best : CostTable} →
    CoveredTo g best g.nodes.size → (∀ m ∈ l, m < g.nodes.size) →
    tableSum (l.foldl (relax opCost g g.find) best) ≤ tableSum best ∧
      ((∃ m ∈ l, offer opCost g g.find best m ≠ none) →
        tableSum (l.foldl (relax opCost g g.find) best) < tableSum best)
  | [], _, _, _ => ⟨Nat.le_refl _, fun ⟨_, no, _⟩ => by cases no⟩
  | x :: rest, best, cov, hl => by
    have hrest : ∀ m ∈ rest, m < g.nodes.size := fun m hm => hl m (List.mem_cons_of_mem _ hm)
    cases ho : offer opCost g g.find best x with
    | none =>
      have same : relax opCost g g.find best x = best := by
        unfold relax
        rw [ho]
      have ih := foldl_relax_sum rest cov hrest
      simp only [List.foldl_cons, same]
      refine ⟨ih.1, fun ⟨m, hm, off⟩ => ih.2 ?_⟩
      rcases List.mem_cons.mp hm with e | hm
      · rw [e] at off
        exact absurd ho off
      · exact ⟨m, hm, off⟩
    | some c =>
      have drop := relax_sum_lt opCost g ho (cov x (hl x List.mem_cons_self))
      have ih := foldl_relax_sum rest
        (cov.below g (relax_below opCost g g.find best x)) hrest
      simp only [List.foldl_cons]
      exact ⟨Nat.le_of_lt (Nat.lt_of_le_of_lt ih.1 drop), fun _ => Nat.lt_of_le_of_lt ih.1 drop⟩

/-- No member of the bank has an offer. -/
@[expose] def stable (root : Nat → Nat) (best : CostTable) : Bool :=
  (List.range g.nodes.size).all fun m => (offer opCost g root best m).isNone

@[expose] def pass (root : Nat → Nat) (best : CostTable) : CostTable :=
  (List.range g.nodes.size).foldl (relax opCost g root) best

@[expose] def settle (root : Nat → Nat) : Nat → CostTable → CostTable
  | 0, best => best
  | fuel + 1, best =>
    if stable opCost g root best then best else settle root fuel (pass opCost g root best)

theorem foldl_relax_below : (l : List Nat) → (root : Nat → Nat) → (best : CostTable) →
    Below (l.foldl (relax opCost g root) best) best
  | [], _, _ => fun _ a h => ⟨a, h, Nat.le_refl _⟩
  | m :: rest, root, best => fun r a h => by
    obtain ⟨a₁, h₁, le₁⟩ := relax_below opCost g root best m r a h
    obtain ⟨a₂, h₂, le₂⟩ := foldl_relax_below rest root _ r a₁ h₁
    exact ⟨a₂, h₂, Nat.le_trans le₂ le₁⟩

theorem settle_spec : (fuel : Nat) → {best : CostTable} → Sound opCost g best →
    CoveredTo g best g.nodes.size → tableSum best < fuel →
    Sound opCost g (settle opCost g g.find fuel best) ∧
      stable opCost g g.find (settle opCost g g.find fuel best) = true
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, best, sound, cov, h => by
    simp only [settle]
    split
    · rename_i st
      exact ⟨sound, st⟩
    · rename_i unst
      have some : ∃ m ∈ List.range g.nodes.size, offer opCost g g.find best m ≠ none := by
        apply Classical.byContradiction
        intro no
        apply unst
        unfold stable
        rw [List.all_eq_true]
        intro m hm
        cases ho : offer opCost g g.find best m with
        | none => rfl
        | some c => exact absurd ⟨m, hm, by rw [ho]; exact Option.some_ne_none c⟩ no
      have drop := (foldl_relax_sum opCost g (List.range g.nodes.size) cov
        (fun m hm => List.mem_range.mp hm)).2 some
      exact settle_spec fuel (foldl_relax_sound opCost g _ sound)
        (cov.below g (foldl_relax_below opCost g _ g.find best))
        (Nat.lt_of_lt_of_le drop (Nat.le_of_lt_succ h))

/-! ## The table -/

/-- Relax one member and note its class if the class entry changed. -/
@[expose] def relaxNote (root : Nat → Nat) (st : CostTable × List Nat) (m : Nat) :
    CostTable × List Nat :=
  match st with
  | (best, queue) =>
    let old := costAt best (root m)
    let best' := relax opCost g root best m
    if costAt best' (root m) == old then (best', queue) else (best', root m :: queue)

theorem foldl_relaxNote_fst (root : Nat → Nat) : (l : List Nat) → (st : CostTable × List Nat) →
    (l.foldl (relaxNote opCost g root) st).1 = l.foldl (relax opCost g root) st.1
  | [], _ => rfl
  | m :: rest, (best, queue) => by
    simp only [List.foldl_cons]
    rw [foldl_relaxNote_fst root rest]
    congr 1
    unfold relaxNote
    dsimp only
    split <;> rfl

/-- Revisit only the members that use a class whose entry changed. This is
an accelerator: `settle` runs after it and decides when the table is final. -/
@[expose] def costLoop (root : Nat → Nat) (users : Array (List Nat)) :
    Nat → CostTable × List Nat → CostTable
  | 0, st => st.1
  | _ + 1, (best, []) => best
  | fuel + 1, (best, r :: rest) =>
    costLoop root users fuel (((users[r]?).getD []).foldl (relaxNote opCost g root) (best, rest))

/-- Whatever holds of a table and survives `relax` holds after the worklist. -/
theorem costLoop_induct (root : Nat → Nat) (users : Array (List Nat)) (P : CostTable → Prop)
    (keep : ∀ best m, P best → P (relax opCost g root best m)) :
    (fuel : Nat) → (st : CostTable × List Nat) → P st.1 → P (costLoop opCost g root users fuel st)
  | 0, _, h => h
  | _ + 1, (_, []), h => h
  | fuel + 1, (best, r :: rest), h => by
    simp only [costLoop]
    apply costLoop_induct root users P keep fuel
    rw [foldl_relaxNote_fst]
    generalize (users[r]?).getD [] = l
    induction l generalizing best with
    | nil => exact h
    | cons m more ih => exact ih _ (keep best m h)

theorem settle_costLoop_spec (users : Array (List Nat)) (fuel : Nat) (st : CostTable × List Nat)
    (h : Sound opCost g st.1 ∧ CoveredTo g st.1 g.nodes.size) :
    Sound opCost g (settle opCost g g.find
        (tableSum (costLoop opCost g g.find users fuel st) + 1)
        (costLoop opCost g g.find users fuel st)) ∧
      stable opCost g g.find (settle opCost g g.find
        (tableSum (costLoop opCost g g.find users fuel st) + 1)
        (costLoop opCost g g.find users fuel st)) = true := by
  have quick := costLoop_induct opCost g g.find users
    (fun best => Sound opCost g best ∧ CoveredTo g best g.nodes.size)
    (fun best m h => ⟨relax_sound opCost g h.1 m,
      h.2.below g (relax_below opCost g g.find best m)⟩) fuel st h
  exact settle_spec opCost g _ quick.1 quick.2 (Nat.lt_succ_self _)

/-- The cost table of the bank: one pass in identifier order, the worklist,
then full passes until no member has an offer. -/
@[expose] def bestTable (opCost : KernelOp → Nat) (g : EGraph E U) : CostTable :=
  let n := g.nodes.size
  let root := EGraph.rootAt (EGraph.rootsOf g)
  let users := (List.range n).foldl (fun (us : Array (List Nat)) m =>
    (g.nodeOf m).kids.foldl (fun us k => us.modify (root k) (m :: ·)) us)
    (Array.replicate n [])
  let first := (List.range' 0 n).foldl (relaxNote opCost g root) (Array.replicate n none, [])
  let quick := costLoop opCost g root users (n * n + 1024) first
  settle opCost g root (tableSum quick + 1) quick

theorem bestTable_spec :
    Sound opCost g (bestTable opCost g) ∧
      stable opCost g g.find (bestTable opCost g) = true := by
  unfold bestTable
  dsimp only
  rw [EGraph.rootAt_rootsOf]
  have empty : Sound opCost g (Array.replicate g.nodes.size none) :=
    ⟨Array.size_replicate, fun r c m h => by rw [entryAt_replicate] at h; cases h⟩
  have first : Sound opCost g ((List.range' 0 g.nodes.size).foldl
      (relaxNote opCost g g.find) (Array.replicate g.nodes.size none, [])).1 ∧
      CoveredTo g ((List.range' 0 g.nodes.size).foldl
        (relaxNote opCost g g.find) (Array.replicate g.nodes.size none, [])).1 g.nodes.size := by
    rw [foldl_relaxNote_fst]
    refine ⟨foldl_relax_sound opCost g _ empty, ?_⟩
    have cov := foldl_relax_covers opCost g g.nodes.size 0
      (best := Array.replicate g.nodes.size none) (fun _ no => absurd no (Nat.not_lt_zero _))
      Array.size_replicate (by omega)
    rw [Nat.zero_add] at cov
    exact cov
  exact settle_costLoop_spec opCost g _ _ _ first

end Table

/-! ## Extraction from the table -/

namespace EGraph

/-- Read a term for the class of `c` out of a cost table. The fuel covers
the claimed cost of the class and the size of the bank. -/
@[expose] def extractFrom (g : EGraph E U) (best : CostTable) (c : Nat) : Option ABT :=
  g.extract (memberAt best) (((costAt best (g.find c)).getD 0) + g.nodes.size + 1) c

/-- Cost-guided extraction: the cheapest tree the class of `c` represents. -/
@[expose] def extractBest (opCost : KernelOp → Nat) (g : EGraph E U) (c : Nat) : Option ABT :=
  g.extractFrom (bestTable opCost g) c

theorem extractFrom_conv (g : EGraph E U) (best : CostTable) (c : Nat) {t : ABT}
    (h : g.extractFrom best c = some t) : ConvRel E U t (g.termOf c) :=
  g.extract_conv _ _ _ h

end EGraph

section Minimal

variable (opCost : KernelOp → Nat) (g : EGraph E U)

theorem sound_member_lt {best : CostTable} (sound : Sound opCost g best) {r c m : Nat}
    (h : entryAt best r = some (c, m)) : m < g.nodes.size := by
  apply Nat.lt_of_not_le
  intro ge
  have cls := (sound.entry r c m h).1
  rw [g.find_ge ge] at cls
  have inb := entryAt_lt h
  rw [sound.size, ← cls] at inb
  exact absurd inb (Nat.not_lt_of_le ge)

theorem extractKids_of_cost {ex : Nat → Option ABT} {cst : Nat → Option Nat} {fuel : Nat}
    (h : ∀ i a, cst i = some a → a < fuel →
      ∃ t, ex i = some t ∧ treeCost opCost t ≤ a ∧ g.Represents t i) :
    (ks is : List Nat) → {kc : Nat} → kidsCostIn cst ks is = some kc → kc < fuel →
      ∃ kids, EGraph.extractKidsWith ex ks is = some kids ∧
        kidsCost opCost kids ≤ kc ∧ g.RepresentsKids kids is
  | [], _, _, hk, _ => by
    simp only [kidsCostIn] at hk
    cases hk
    exact ⟨.nil, rfl, Nat.le_refl _, trivial⟩
  | k :: ks, [], _, hk, lt => by
    simp only [kidsCostIn, Option.map_eq_some_iff] at hk
    obtain ⟨b, hb, rfl⟩ := hk
    obtain ⟨rest, hr, cr, rr⟩ := extractKids_of_cost h ks [] hb (by omega)
    refine ⟨.cons k (.bvar 0) rest, ?_, ?_, ?_⟩
    · simp only [EGraph.extractKidsWith, hr, Option.map_some]
    · simp only [kidsCost, treeCost]
      omega
    · simp only [EGraph.RepresentsKids]
      exact ⟨trivial, rr⟩
  | k :: ks, i :: is, kc, hk, lt => by
    simp only [kidsCostIn] at hk
    cases ha : cst i with
    | none => rw [ha] at hk; cases hk
    | some a =>
      cases hb : kidsCostIn cst ks is with
      | none => rw [ha, hb] at hk; cases hk
      | some b =>
        rw [ha, hb] at hk
        cases hk
        obtain ⟨t, ht, ct, rt⟩ := h i a ha (by omega)
        obtain ⟨rest, hr, cr, rr⟩ := extractKids_of_cost h ks is hb (by omega)
        refine ⟨.cons k t rest, ?_, ?_, ?_⟩
        · simp only [EGraph.extractKidsWith, ht, hr]
        · simp only [kidsCost]
          omega
        · simp only [EGraph.RepresentsKids]
          exact ⟨rt, rr⟩

/-- Following sound entries ends: with positive operator costs a child class
is strictly cheaper than the entry that uses it. -/
theorem extract_of_sound (pos : ∀ op, 0 < opCost op) {best : CostTable}
    (sound : Sound opCost g best) : (fuel x c m : Nat) →
    entryAt best (g.find x) = some (c, m) → c < fuel →
    ∃ t, g.extract (memberAt best) fuel x = some t ∧ treeCost opCost t ≤ c ∧ g.Represents t x
  | 0, _, _, _, _, lt => absurd lt (Nat.not_lt_zero _)
  | fuel + 1, x, c, m, he, lt => by
    obtain ⟨cls, kc, hk, le⟩ := sound.entry _ c m he
    have mlt := sound_member_lt opCost g sound he
    have pick : memberAt best (g.find x) = m := by
      unfold memberAt
      rw [he]
      rfl
    simp only [EGraph.extract, pick]
    rw [ite_eq_left cls]
    cases hn : g.nodeOf m with
    | bvar i =>
      rw [hn] at hk
      cases hk
      refine ⟨.bvar i, rfl, le, ?_⟩
      simp only [EGraph.Represents]
      exact ⟨m, mlt, cls, hn⟩
    | app op is =>
      rw [hn] at hk
      simp only [memberCost, Option.map_eq_some_iff] at hk
      obtain ⟨kk, hkk, rfl⟩ := hk
      have opPos := pos op
      obtain ⟨kids, hx, ck, rk⟩ := extractKids_of_cost opCost g
        (ex := fun k => g.extract (memberAt best) fuel k)
        (cst := fun k => costAt best (g.find k)) (fuel := fuel)
        (fun i a ha alt => by
          obtain ⟨mi, hei⟩ := costAt_some ha
          exact extract_of_sound pos sound fuel i a mi hei alt)
        op.valence is hkk (by omega)
      refine ⟨.node op kids, ?_, ?_, ?_⟩
      · simp only [hx, Option.map_some]
      · simp only [treeCost]
        omega
      · simp only [EGraph.Represents]
        exact ⟨m, is, mlt, cls, hn, rk⟩

mutual
  /-- At a fixed point a class costs at most any term it represents. -/
  theorem cost_le_of_represents {best : CostTable}
      (st : ∀ m, m < g.nodes.size → offer opCost g g.find best m = none) :
      (t : ABT) → (x : Nat) → g.Represents t x →
        ∃ c, costAt best (g.find x) = some c ∧ c ≤ treeCost opCost t
    | .bvar i, x, h => by
      simp only [EGraph.Represents] at h
      obtain ⟨m, mlt, cls, hn⟩ := h
      have mc : memberCost opCost (fun k => costAt best (g.find k)) (g.nodeOf m) = some 1 := by
        rw [hn]
        rfl
      obtain ⟨c₀, h₀, le⟩ := offer_none opCost g (st m mlt) mc
      rw [cls] at h₀
      exact ⟨c₀, h₀, le⟩
    | .node op kids, x, h => by
      simp only [EGraph.Represents] at h
      obtain ⟨m, is, mlt, cls, hn, hk⟩ := h
      obtain ⟨kc, hkc, lek⟩ := kidsCost_le_of_represents st kids is hk
      have mc : memberCost opCost (fun k => costAt best (g.find k)) (g.nodeOf m) =
          some (opCost op + kc) := by
        rw [hn]
        simp only [memberCost, hkc, Option.map_some]
      obtain ⟨c₀, h₀, le⟩ := offer_none opCost g (st m mlt) mc
      rw [cls] at h₀
      refine ⟨c₀, h₀, ?_⟩
      simp only [treeCost]
      omega

  theorem kidsCost_le_of_represents {best : CostTable}
      (st : ∀ m, m < g.nodes.size → offer opCost g g.find best m = none) :
      {ks : List Nat} → (kids : ScopedKids ks) → (is : List Nat) → g.RepresentsKids kids is →
        ∃ kc, kidsCostIn (fun k => costAt best (g.find k)) ks is = some kc ∧
          kc ≤ kidsCost opCost kids
    | _, .nil, _, _ => ⟨0, rfl, Nat.le_refl _⟩
    | _, .cons k t rest, [], h => by
      simp only [EGraph.RepresentsKids] at h
      obtain ⟨rfl, hr⟩ := h
      obtain ⟨b, hb, le⟩ := kidsCost_le_of_represents st rest [] hr
      refine ⟨1 + b, ?_, ?_⟩
      · simp only [kidsCostIn, hb, Option.map_some]
      · simp only [kidsCost, treeCost]
        omega
    | _, .cons k t rest, i :: is, h => by
      simp only [EGraph.RepresentsKids] at h
      obtain ⟨a, ha, lea⟩ := cost_le_of_represents st t i h.1
      obtain ⟨b, hb, leb⟩ := kidsCost_le_of_represents st rest is h.2
      refine ⟨a + b, ?_, ?_⟩
      · simp only [kidsCostIn, ha, hb]
      · simp only [kidsCost]
        omega
end

/-- **Extraction returns a cheapest represented term.** For every bank and
every identifier in it, when every operator has positive cost: a term comes
back, the identifier's class represents it, and it costs no more than any
term that class represents. -/
theorem extractBest_minimal (pos : ∀ op, 0 < opCost op) {c : Nat} (lt : c < g.nodes.size) :
    ∃ t, g.extractBest opCost c = some t ∧ g.Represents t c ∧
      ∀ u, g.Represents u c → treeCost opCost t ≤ treeCost opCost u := by
  obtain ⟨sound, st⟩ := bestTable_spec opCost g
  have fixed : ∀ m, m < g.nodes.size → offer opCost g g.find (bestTable opCost g) m = none := by
    intro m hm
    unfold stable at st
    rw [List.all_eq_true] at st
    exact Option.isNone_iff_eq_none.mp (st m (List.mem_range.mpr hm))
  obtain ⟨c₀, h₀, _⟩ := cost_le_of_represents opCost g fixed _ c (g.represents_termOf c lt)
  obtain ⟨m₀, he⟩ := costAt_some h₀
  obtain ⟨t, ht, ct, rt⟩ := extract_of_sound opCost g pos sound
    (c₀ + g.nodes.size + 1) c c₀ m₀ he (by omega)
  refine ⟨t, ?_, rt, ?_⟩
  · unfold EGraph.extractBest EGraph.extractFrom
    rw [h₀]
    exact ht
  · intro u hu
    obtain ⟨c₁, h₁, le₁⟩ := cost_le_of_represents opCost g fixed u c hu
    cases Option.some.inj (h₀.symm.trans h₁)
    exact Nat.le_trans ct le₁

/-- The extracted term costs no more than the identifier's own term. -/
theorem extractBest_le_term (pos : ∀ op, 0 < opCost op) {c : Nat} (lt : c < g.nodes.size)
    {t : ABT} (h : g.extractBest opCost c = some t) :
    treeCost opCost t ≤ treeCost opCost (g.termOf c) := by
  obtain ⟨t', ht', _, least⟩ := extractBest_minimal opCost g pos lt
  cases Option.some.inj (h.symm.trans ht')
  exact least _ (g.represents_termOf c lt)

end Minimal

end Aurora.Rewrite.EqSat
end
