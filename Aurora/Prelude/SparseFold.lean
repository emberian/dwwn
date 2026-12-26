module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Init

/-! Stable sorting for sparse coordinate folds. Sorting preserves the order
of updates to each key, including cancellations. After sorting, the right
fold only ever compares a new key with the first surviving entry. -/

set_option autoImplicit false
public section
namespace Aurora.Prelude

open Std

/-- Sort once, then coalesce equal coordinates in right-fold order.
The input can include cached key data that the output discards. -/
@[expose, inline] def sparseFold {α β κ : Type} [Ord κ] (key : α → κ)
    (ins : α → List β → List β) (ts : List α) : List β :=
  let ordered := ts.toArray.mergeSort fun a b => (compare (key a) (key b)).isLE
  ordered.foldr ins []

/-- Insertions may drop zero entries and replace or remove the first equal
key. No algebraic laws on coefficients are needed. -/
theorem sparseFold_sort {α κ : Type} [Ord κ] [TransOrd κ]
    (key : α → κ) (zero : α → Bool) (combine : α → α → α)
    (ins : α → List α → List α)
    (keep : ∀ a b, key (combine a b) = key b)
    (empty : ∀ a, ins a [] = if zero a then [] else [a])
    (step : ∀ a b bs, ins a (b :: bs) =
      if zero a then b :: bs
      else if compare (key a) (key b) = .eq then
        if zero (combine a b) then bs else combine a b :: bs
      else if compare (key a) (key b) = .lt then a :: b :: bs
      else b :: ins a bs)
    (ts : List α) :
    ts.foldr ins [] = sparseFold key ins ts := by
  simp only [sparseFold, ← Array.foldr_toList, Array.toList_mergeSort]
  let le := fun a b => (compare (key a) (key b)).isLE
  have trans : ∀ a b c, le a b → le b c → le a c := fun _ _ _ => TransOrd.isLE_trans
  have total : ∀ a b, le a b || le b a := by
    intro a b
    unfold le
    rw [OrientedOrd.eq_swap (a := key a)]
    cases compare (key b) (key a) <;> rfl
  -- An update never introduces a new coordinate.
  have closed (P : κ → Prop) (a : α) (as : List α)
      (ha : P (key a)) (hs : ∀ b ∈ as, P (key b)) : ∀ b ∈ ins a as, P (key b) := by
    induction as with
    | nil => rw [empty]; split <;> simp [ha]
    | cons b bs ih =>
      simp only [List.forall_mem_cons] at hs
      specialize ih hs.2
      rw [step]
      split
      · exact List.forall_mem_cons.mpr hs
      split
      · split
        · exact hs.2
        · exact List.forall_mem_cons.mpr ⟨by rw [keep]; exact hs.1, hs.2⟩
      split
      · exact List.forall_mem_cons.mpr ⟨ha, List.forall_mem_cons.mpr hs⟩
      · exact List.forall_mem_cons.mpr ⟨hs.1, ih⟩
  have stays (P : κ → Prop) (xs : List α) (h : ∀ a ∈ xs, P (key a)) :
      ∀ a ∈ xs.foldr ins [], P (key a) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.forall_mem_cons] at h
      exact closed P x _ h.1 (ih h.2)
  -- A strictly smaller update can never enter the right-hand block.
  have append (a : α) (left right : List α)
      (lt : ∀ b ∈ right, compare (key a) (key b) = .lt) :
      ins a (left ++ right) = ins a left ++ right := by
    induction left with
    | nil =>
      rw [List.nil_append, empty]
      cases right with
      | nil => simp [empty]
      | cons b bs =>
        rw [step, lt b List.mem_cons_self]
        cases zero a <;> rfl
    | cons b bs ih =>
      rw [List.cons_append, step, step, ih]
      split
      · rfl
      split
      · split <;> rfl
      split <;> rfl
  induction ts with
  | nil => simp
  | cons a ts ih =>
    obtain ⟨left, right, before, after, less⟩ := List.mergeSort_cons trans total a ts
    have ord := List.pairwise_mergeSort trans total (a :: ts)
    rw [before, List.pairwise_append] at ord
    have ge := (List.pairwise_cons.mp ord.2.1).1
    have low : ∀ b ∈ left, compare (key a) (key b) = .gt := by
      intro b hb
      simpa only [le, Bool.not_eq_true', Ordering.isLE_eq_false] using less b hb
    have separate (rs : List α) (hrs : ∀ b ∈ rs, le a b) :
        left.foldr ins (rs.foldr ins []) = left.foldr ins [] ++ rs.foldr ins [] := by
      have high := stays (fun k => (compare (key a) k).isLE) rs hrs
      clear before after less ord
      induction left with
      | nil => rfl
      | cons x xs ih =>
        rw [List.forall_mem_cons] at low
        rw [List.foldr_cons, ih low.2, List.foldr_cons]
        exact append x _ _ fun b hb =>
          TransCmp.lt_of_lt_of_isLE (OrientedCmp.lt_of_gt low.1) (high b hb)
    have cross (ys : List α) (xs : List α) (small : ∀ b ∈ xs, compare (key a) (key b) = .gt) :
        ins a (xs ++ ys) = xs ++ ins a ys := by
      induction xs with
      | nil => rfl
      | cons b bs ih =>
        rw [List.forall_mem_cons] at small
        rw [List.cons_append, List.cons_append, step, small.1]
        cases hz : zero a
        · exact congrArg (List.cons b) (ih small.2)
        · cases ys <;> simp [empty, step, hz]
    rw [List.foldr_cons, ih, after, before, List.foldr_append, List.foldr_append,
      separate right ge, separate (a :: right) (List.forall_mem_cons.mpr ⟨ReflOrd.isLE_rfl, ge⟩),
      List.foldr_cons]
    exact cross _ _ (stays (fun k => compare (key a) k = .gt) left low)

end Aurora.Prelude
end
