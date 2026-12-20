module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Init

/-! Constructive counterparts of the standard array induction and generation
lemmas. Natural indices and explicit bounds keep the choice-free kernel
dependencies of the corresponding executables. -/

set_option autoImplicit false

public section
namespace Aurora.Prelude

/-- Induct with the exact suffix length in the array fold. -/
private theorem arrayFoldlInduction {α β : Type} {as : Array α} (motive : Nat → β → Prop)
    {init : β} (h0 : motive 0 init) {f : β → α → β}
    (hf : ∀ i : Fin as.size, ∀ b, motive i.val b → motive (i.val + 1) (f b (as[i.val]'i.isLt))) :
    motive as.size (as.foldl f init) := by
  have go (i j : Nat) (b : β) (h : j + i = as.size) (H : motive j b) :
      motive as.size (Array.foldlM.loop (m := Id) f as as.size (Nat.le_refl _) i j b) := by
    induction i generalizing j b with
    | zero =>
      rw [Nat.add_zero] at h
      subst j
      rw [Array.foldlM.loop, dite_eq_right (Nat.lt_irrefl _)]
      exact H
    | succ i ih =>
      have lt : j < as.size := h ▸ Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)
      rw [Array.foldlM.loop, dite_eq_left lt]
      exact ih (j+1) _ ((Nat.succ_add j i).trans h) (hf ⟨j,lt⟩ b H)
  rw [Array.foldl, Array.foldlM, dite_eq_left (Nat.le_refl as.size)]
  exact go _ 0 _ (Nat.zero_add _) h0

/-- The accumulator agrees pointwise with f up to the current frontier. -/
private theorem arrayGetOfFn {n : Nat} {α : Type} {f : Fin n → α} {j : Nat}
    (hj : j < (Array.ofFn f).size) : (Array.ofFn f)[j] = f ⟨j, Array.size_ofFn (f := f) ▸ hj⟩ := by
  have go (i : Nat) (acc : Array α) (hi : i ≤ n) (size : acc.size + i = n)
      (agree : ∀ k : Fin n, ∀ h : k.val < acc.size, acc[k.val]'h = f k)
      (k : Fin n) (h : k.val < (Array.ofFn.go f acc i hi).size) :
      (Array.ofFn.go f acc i hi)[k.val]'h = f k := by
    induction i generalizing acc with
    | zero => exact agree k h
    | succ i ih =>
      unfold Array.ofFn.go
      apply ih
      · rw [Array.size_push, Nat.succ_add]
        exact size
      · intro k hk
        rw [Array.size_push] at hk
        cases Nat.lt_or_ge k.val acc.size with
        | inl lt =>
          rw [Array.getElem_push_lt lt]
          exact agree k lt
        | inr ge =>
          have eq := Nat.le_antisymm (Nat.le_of_lt_succ hk) ge
          obtain ⟨m,hm⟩ := k
          change m = acc.size at eq
          subst m
          rw [Array.getElem_push_eq]
          apply congrArg f
          apply Fin.ext
          exact (Nat.sub_sub n i 1).trans (Nat.sub_eq_of_eq_add size.symm)
  exact go n (Array.emptyWithCapacity n) (Nat.le_refl _) (Nat.zero_add _)
    (fun k h => (Nat.not_lt_zero _ h).elim) ⟨j,Array.size_ofFn (f := f) ▸ hj⟩ hj

end Aurora.Prelude

end
