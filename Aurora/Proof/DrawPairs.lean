module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/
public import Aurora.Exec.WhirSampling384
public import Aurora.Proof.ProvableCircuit.Separation
import all Aurora.Exec.WhirSampling384

/-! # Composing finite public-coin experiments -/

set_option autoImplicit false
public section

namespace Aurora.Proof.PresSquares

open Aurora.Proof.ProvableCircuit
open Aurora.Exec.Scaled384 (pairs pair_length pairs_mem mem_pairs)

variable {α β : Type}

/-- Every second tape occurs once per occurrence of a first tape. -/
abbrev drawPairs (xs : List α) (ys : List β) := pairs xs ys

theorem length_drawPairs (xs : List α) (ys : List β) :
    (drawPairs xs ys).length = xs.length * ys.length := pair_length xs ys

theorem mem_drawPairs {xs : List α} {ys : List β} {t : α × β} :
    t ∈ drawPairs xs ys ↔ t.1 ∈ xs ∧ t.2 ∈ ys :=
  ⟨pairs_mem, fun h => mem_pairs h.1 h.2⟩

private theorem drawPairs_count (xs : List α) (ys : List β) (test : α × β → Bool) :
    ((drawPairs xs ys).filter test).length = countPairs xs ys (fun x y => test (x,y)) := by
  unfold drawPairs pairs countPairs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.filter_append, List.filter_map, List.length_append,
      List.length_map, ih, List.flatMap_cons, List.length_append]
    rfl

/-- Count every suffix of an exceptional first tape. For all other first tapes
the sender can choose its second strategy after seeing the entire first tape. -/
theorem drawPairs_bound (xs : List α) (ys : List β) (bad : α → Bool)
    (test : α × β → Bool) (k a b : Nat)
    (first : (xs.filter bad).length * k ≤ a * xs.length)
    (next : ∀ x ∈ xs, bad x = false →
      (ys.filter fun y => test (x,y)).length * k ≤ b * ys.length) :
    ((drawPairs xs ys).filter test).length * k ≤ (a + b) * (drawPairs xs ys).length := by
  rw [drawPairs_count, length_drawPairs]
  exact conditional_count_rows xs ys bad _ k a b first next

end Aurora.Proof.PresSquares

end
