module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Rewrite.CutSearch

public section
namespace Aurora.Rewrite.CutDp
open Aurora.Rewrite.CutAssign
variable {R : Type}

private theorem lookup_cons (nodes : Array (PolNode R)) (f : List (Nat × Nat)) (k d i : Nat) :
    lookupFrontierDeg nodes ((k,d)::f) i =
      if k == i then d else lookupFrontierDeg nodes f i := by
  unfold lookupFrontierDeg
  rw [lookupFrontierDeg.go]
  cases (k == i) <;> rfl

private theorem prune_live (nodes : Array (PolNode R)) (f : List (Nat × Nat))
    (keep : Nat → Bool) (i : Nat) (live : keep i = true) :
    lookupFrontierDeg nodes (f.filter (fun p => keep p.1)) i =
      lookupFrontierDeg nodes f i := by
  induction f with
  | nil => rfl
  | cons h f ih =>
    obtain ⟨k,d⟩ := h
    rw [List.filter_cons, lookup_cons]
    cases Nat.decEq k i with
    | isTrue he =>
      subst k
      rw [ite_eq_left (show keep (i,d).1 = true from live), lookup_cons,
        show (i == i) = true from Nat.beq_refl i]
      rfl
    | isFalse he =>
      have ne := beq_eq_false_iff_ne.mpr he
      rw [ne]
      cases keep k with
      | false => exact ih
      | true =>
        rw [ite_eq_left rfl, lookup_cons, ne]
        exact ih

private theorem append_fresh (nodes : Array (PolNode R)) (f : List (Nat × Nat))
    (idx out i : Nat) (lt : i < idx) :
    lookupFrontierDeg nodes (f ++ [(idx,out)]) i = lookupFrontierDeg nodes f i := by
  have opp := beq_eq_false_iff_ne.mpr (Nat.ne_of_gt lt)
  induction f with
  | nil => rw [List.nil_append, lookup_cons, opp]; rfl
  | cons h f ih =>
    obtain ⟨k,d⟩ := h
    rw [List.cons_append, lookup_cons, lookup_cons nodes f, ih]

private theorem lookup_new (nodes : Array (PolNode R)) (f tail : List (Nat × Nat))
    (i : Nat) (h : ∀ p ∈ f, p.1 < i) :
    lookupFrontierDeg nodes (f ++ tail) i = lookupFrontierDeg nodes tail i := by
  induction f with
  | nil => rfl
  | cons x f ih =>
    obtain ⟨k,d⟩ := x
    have he : k ≠ i := Nat.ne_of_lt (h _ (.head _))
    rw [List.cons_append, lookup_cons, beq_eq_false_iff_ne.mpr he]
    exact ih (fun p hp => h p (.tail _ hp))

/-- The same live-wire argument transports both the order needed for
competitor dominance and equality needed to reconstruct the winning mask. -/
theorem frontier_extend_rel (rel : Nat → Nat → Prop) (nodes : Array (PolNode R)) (lastUse : Array Nat) (idx : Nat)
    (front : List (Nat × Nat)) (old : Array Nat) (nd : PolNode R) (force : Bool)
    (out target : Nat) (sz : old.size = idx)
    (bound : ∀ p ∈ front, p.1 < idx)
    (prior : ∀ i, i < idx → idx ≤ lastUse.getD i 0 →
      rel (lookupFrontierDeg nodes front i) (old.getD i 0))
    (le : rel out target)
    (base : isCompoundOp nd.op = false → force = false → rel (baseWireDeg nodes idx) target) :
    let f := nextFront lastUse idx front nd.op force out
    (∀ p ∈ f, p.1 < idx + 1) ∧
      (∀ i, i < idx+1 → idx+1 ≤ lastUse.getD i 0 →
        rel (lookupFrontierDeg nodes f i) ((old.push target).getD i 0)) := by
  let keep := fun i => decide (idx < lastUse.getD i 0)
  let pruned := front.filter (fun p => keep p.1)
  have pb : ∀ p ∈ pruned, p.1 < idx :=
    fun p hp => bound p (List.mem_filter.mp hp).1
  have pb' : ∀ p ∈ pruned, p.1 < idx + 1 :=
    fun p hp => Nat.lt_succ_of_lt (pb p hp)
  dsimp only [nextFront]
  constructor
  · split
    · intro p hp
      rcases List.mem_append.mp hp with h | h
      · exact pb' p h
      · rw [List.mem_singleton.mp h]
        exact Nat.lt_succ_self _
    · exact pb'
  intro i hi live
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | hi'
  · have hread : i < old.size := by rw [sz]; exact lt
    have old_le := prior i lt (Nat.le_of_lt live)
    have eq := prune_live nodes front keep i (decide_eq_true live)
    change lookupFrontierDeg nodes pruned i = _ at eq
    have get : (old.push target).getD i 0 = old.getD i 0 := by
      have hpush : i < (old.push target).size := by rw [Array.size_push]; exact Nat.lt_succ_of_lt hread
      unfold Array.getD
      rw [dite_eq_left hpush, dite_eq_left hread]
      exact Array.getElem_push_lt hread
    rw [get]
    suffices lookupFrontierDeg nodes (nextFront lastUse idx front nd.op force out) i =
        lookupFrontierDeg nodes front i by
      rw [← this] at old_le
      exact old_le
    unfold nextFront
    dsimp only
    split
    · rw [append_fresh _ _ _ _ _ lt]
      exact eq
    · exact eq
  · subst i
    have get : (old.push target).getD idx 0 = target := by
      have hpush : old.size < (old.push target).size := by rw [Array.size_push]; exact Nat.lt_succ_self _
      rw [← sz, Array.getD, dite_eq_left hpush]
      exact Array.getElem_push_eq
    rw [get]
    split
    · rw [lookup_new nodes _ _ idx pb, lookup_cons,
        show (idx == idx) = true from Nat.beq_refl idx]
      exact le
    · rename_i skip
      have missing : lookupFrontierDeg nodes pruned idx = baseWireDeg nodes idx := by
        have empty := lookup_new nodes pruned [] idx pb
        rw [List.append_nil] at empty
        exact empty
      rw [missing]
      have no : (isCompoundOp nd.op || force) = false := by
        apply Bool.eq_false_iff.mpr
        intro yes
        exact skip (Bool.and_eq_true_iff.mpr ⟨decide_eq_true live,yes⟩)
      exact base (Bool.or_eq_false_iff.mp no).1 (Bool.or_eq_false_iff.mp no).2

/-- The compressed frontier still bounds every reference read needed in the
remaining suffix. The newly defined wire either occupies a frontier slot or is
an unforced base wire whose implicit degree already gives the bound. -/
theorem frontier_extend (nodes : Array (PolNode R)) (lastUse : Array Nat) (idx : Nat)
    (front : List (Nat × Nat)) (old : Array Nat) (nd : PolNode R) (force : Bool)
    (out target : Nat) (sz : old.size = idx)
    (bound : ∀ p ∈ front, p.1 < idx)
    (prior : ∀ i, i < idx → idx ≤ lastUse.getD i 0 →
      lookupFrontierDeg nodes front i ≤ old.getD i 0)
    (le : out ≤ target)
    (base : isCompoundOp nd.op = false → force = false → baseWireDeg nodes idx ≤ target) :
    let f := nextFront lastUse idx front nd.op force out
    (∀ p ∈ f, p.1 < idx + 1) ∧
      (∀ i, i < idx+1 → idx+1 ≤ lastUse.getD i 0 →
        lookupFrontierDeg nodes f i ≤ (old.push target).getD i 0) :=
  frontier_extend_rel (· ≤ ·) nodes lastUse idx front old nd force out target sz bound prior le base

end Aurora.Rewrite.CutDp
end
