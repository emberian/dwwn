module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prelude.Basic

set_option autoImplicit false

public section

namespace Aurora.Protocol.DreggFiSpine

/-! Quotes carry one factor of `ray`. A user receives floor units and
owes ceil units. Aggregated books mark receivables down and claims up.
All products and division remainders are computed before narrowing. -/

@[expose] def ray : Nat := 10^27
@[expose] def divFloor (n d : Nat) := n / d
-- The symbolic numerator must stay on the recursive side of Nat.add.
-- Otherwise kernel conversion may expose 10^27 unary successors.
@[expose] def divCeil (n d : Nat) := ((d - 1) + n) / d

theorem ray_pos : 0 < ray := by decide

theorem divCeil_le_iff {n d q : Nat} (pos : 0 < d) : divCeil n d ≤ q ↔ n ≤ q * d := by
  rw [divCeil, Nat.add_comm (d - 1) n, Nat.div_le_iff_le_mul_add_pred pos, Nat.add_le_add_iff_right, Nat.mul_comm d]

theorem divCeil_covers (n : Nat) {d : Nat} (pos : 0 < d) : n ≤ divCeil n d * d :=
  (divCeil_le_iff pos).mp (Nat.le_refl _)

theorem divCeil_add_le {a b d : Nat} (pos : 0 < d) :
    divCeil (a + b) d ≤ divCeil a d + divCeil b d := by
  rw [divCeil_le_iff pos, Nat.add_mul]
  exact Nat.add_le_add (divCeil_covers _ pos) (divCeil_covers _ pos)

theorem divCeil_mono {n m : Nat} (d : Nat) (le : n ≤ m) : divCeil n d ≤ divCeil m d :=
  Nat.div_le_div_right (Nat.add_le_add_left le _)

theorem divFloor_mono {n m : Nat} (d : Nat) (le : n ≤ m) : divFloor n d ≤ divFloor m d :=
  Nat.div_le_div_right le

theorem divCeil_add_multiple (x y : Nat) {d : Nat} (pos : 0 < d) :
    divCeil (x + y * d) d = divCeil x d + y := by
  rw [divCeil, ← Nat.add_assoc, Nat.add_mul_div_right _ _ pos]
  rfl

/-- Splitting the input can never round claims up or obligations down. -/
theorem shareRounding_split (xs : List Nat) (i : Nat) {d : Nat} (pos : 0 < d) :
    (xs.map fun x => divFloor (x * i) d).sum ≤ divFloor (xs.sum * i) d ∧
    divCeil (xs.sum * i) d ≤ (xs.map fun x => divCeil (x * i) d).sum := by
  constructor
  · apply (Nat.le_div_iff_mul_le pos).mpr
    induction xs with
    | nil => simp only [List.map_nil, List.sum_nil, Nat.zero_mul, Nat.le_refl]
    | cons x xs ih =>
      rw [List.map_cons, List.sum_cons, List.sum_cons, Nat.add_mul, Nat.add_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self _ _) ih
  · apply (divCeil_le_iff pos).mpr
    induction xs with
    | nil => simp only [List.map_nil, List.sum_nil, Nat.zero_mul, Nat.le_refl]
    | cons x xs ih =>
      rw [List.map_cons, List.sum_cons, List.sum_cons, Nat.add_mul, Nat.add_mul]
      exact Nat.add_le_add (divCeil_covers _ pos) ih

/-- Independent partitions on entry and exit, in arbitrary order and
with arbitrary merging. Arithmetic profit is impossible at a fixed index.
Real changes in the index (interest or write-downs) are priced separately. -/
theorem shareRounding_no_dust_extraction (i : Nat) (pos : 0 < i)
    (deposits redemptions borrows repayments : List Nat) :
    (redemptions.sum ≤ (deposits.map fun x => divFloor (x * ray) i).sum →
      (redemptions.map fun s => divFloor (s * i) ray).sum ≤ deposits.sum) ∧
    ((borrows.map fun x => divCeil (x * ray) i).sum ≤ repayments.sum →
      borrows.sum ≤ (repayments.map fun s => divCeil (s * i) ray).sum) := by
  constructor
  · intro funded
    have h := (Nat.le_div_iff_mul_le pos).mp
      (Nat.le_trans funded (shareRounding_split deposits ray pos).1)
    exact Nat.le_trans (shareRounding_split redemptions i ray_pos).1
      (Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.div_mul_le_self _ _) h) ray_pos)
  · intro repaid
    have h := (divCeil_le_iff pos).mp
      (Nat.le_trans (shareRounding_split borrows ray pos).2 repaid)
    exact Nat.le_trans (Nat.le_of_mul_le_mul_right
      (Nat.le_trans h (divCeil_covers _ ray_pos)) ray_pos)
      (shareRounding_split repayments i ray_pos).2

/-! These four inequalities use the old *aggregate* position. Each
conversion charges enough to cover a possible carry in the aggregate. -/

theorem deposit_claim_bound (s q i : Nat) :
    divCeil ((s + divFloor (q * ray) i) * i) ray ≤ divCeil (s * i) ray + q := by
  rw [Nat.add_mul, ← divCeil_add_multiple _ _ ray_pos]
  exact divCeil_mono _ (Nat.add_le_add_left (Nat.div_mul_le_self ..) _)

theorem redeem_claim_bound (s t i : Nat) (funded : t ≤ s) :
    divCeil ((s - t) * i) ray + divFloor (t * i) ray ≤ divCeil (s * i) ray := by
  rw [← divCeil_add_multiple _ _ ray_pos]
  apply divCeil_mono
  apply Nat.le_trans (Nat.add_le_add_left (Nat.div_mul_le_self (t * i) ray) ((s - t) * i))
  rw [← Nat.add_mul, Nat.sub_add_cancel funded]
  exact Nat.le_refl _

theorem borrow_receivable_bound (s q i : Nat) (pos : 0 < i) :
    divFloor (s * i) ray + q ≤ divFloor ((s + divCeil (q * ray) i) * i) ray := by
  rw [divFloor, ← Nat.add_mul_div_right _ _ ray_pos, Nat.add_mul s]
  exact Nat.div_le_div_right (Nat.add_le_add_left (divCeil_covers _ pos) _)

theorem repay_receivable_bound (s t i : Nat) (funded : t ≤ s) :
    divFloor (s * i) ray ≤ divFloor ((s - t) * i) ray + divCeil (t * i) ray := by
  rw [divFloor, divFloor, ← Nat.add_mul_div_right _ _ ray_pos]
  apply Nat.div_le_div_right
  apply Nat.le_trans _ (Nat.add_le_add_left (divCeil_covers (t * i) ray_pos) ((s - t) * i))
  rw [← Nat.add_mul, Nat.sub_add_cancel funded]
  exact Nat.le_refl _

theorem shareRounding_witness :
    divFloor (3 * ray) (2 * ray) = 1 ∧ divCeil (3 * ray) (2 * ray) = 2 ∧
    divFloor (1 * (2 * ray)) ray < 3 ∧ 3 < divCeil (2 * (2 * ray)) ray := by decide

/-- At index 1.5, two deposits of two issue one share each. Two draws
of two issue two debt units each. Redeem the shares separately and repay
the debt in unequal pieces. Both entry/exit partitions are fully funded. -/
theorem shareRounding_partition_replay :
    let i := 3 * ray / 2
    let deposits := [2, 2]
    let burns := [1, 1]
    let repayments := [1, 3]
    (deposits.map fun x => divFloor (x * ray) i).sum = burns.sum ∧
    (deposits.map fun x => divCeil (x * ray) i).sum = repayments.sum ∧
    (burns.map fun s => divFloor (s * i) ray).sum ≤ deposits.sum ∧
    deposits.sum ≤ (repayments.map fun s => divCeil (s * i) ray).sum ∧
    (burns.map fun s => divFloor (s * i) ray).sum ≤ divFloor (burns.sum * i) ray ∧
    divCeil (burns.sum * i) ray ≤ (burns.map fun s => divCeil (s * i) ray).sum := by
  letI i := 3 * ray / 2
  haveI loop := shareRounding_no_dust_extraction i (by decide +revert) [2,2] [1,1] [2,2] [1,3]
  exact ⟨by decide, by decide, loop.1 (by decide +revert), loop.2 (by decide +revert),
    shareRounding_split [1,1] i ray_pos⟩

/-- The same fractional quote applied to an existing book. The last three
inequalities check a one-unit redemption, a draw and a repayment, respectively. -/
theorem shareRounding_carry_replay :
    let i := 3 * ray / 2
    divCeil i ray ≤ 2 ∧ i + i ≤ (divCeil i ray + divCeil i ray) * ray ∧
    divFloor i ray ≤ divFloor (i + i) ray ∧
    divCeil ((3 - 1) * i) ray + divFloor (1 * i) ray ≤ divCeil (3 * i) ray ∧
    divFloor (3 * i) ray + 2 ≤ divFloor ((3 + divCeil (2 * ray) i) * i) ray ∧
    divFloor (3 * i) ray ≤ divFloor ((3 - 1) * i) ray + divCeil (1 * i) ray := by
  letI i := 3 * ray / 2
  exact ⟨(divCeil_le_iff (n := i) (q := 2) ray_pos).mpr (by decide +revert),
    Nat.le_trans (divCeil_covers (i+i) ray_pos) (Nat.mul_le_mul_right ray
      (divCeil_add_le (a := i) (b := i) ray_pos)),
    divFloor_mono ray (Nat.le_add_right i i), redeem_claim_bound 3 1 i (by decide),
    borrow_receivable_bound 3 2 i (by decide +revert), repay_receivable_bound 3 1 i (by decide)⟩

end Aurora.Protocol.DreggFiSpine

end
