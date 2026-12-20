module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Std

set_option autoImplicit false

public section

namespace Aurora.Protocol.DreggFiSpine

/-! Budish, Cramton, Kyle, Lee & Malec, *Flow Trading*, equations (8)–(14).
A single tranche has marginal as-bid value `b - s q` for rates in `[0, cap]`.
Price and rate have a common positive denominator at the market boundary.
The two implications test the two inward derivatives, including at a kink.
For `s = 0` this is ordinary box-constrained linear clearing. -/

@[expose] def flowResponse (b : Int) (s cap d x : Nat) (p : Int) : Bool :=
  decide (x ≤ d * cap ∧
    (0 < x → p + (s : Int) * x ≤ (d : Int) * b) ∧
    (x < d * cap → (d : Int) * b ≤ p + (s : Int) * x))

/-- Twice the integral of marginal value up to `x/d`, scaled by `d²`. -/
@[expose] def flowUtility (b : Int) (s d x : Nat) : Int :=
  (2 * (d : Int) * b - (s : Int) * x) * x

private def localScore (B S P X : Int) :=
  (2 * B - S * X) * X - 2 * P * X

private theorem score_factor (B S P X Y : Int) :
    localScore B S P X - localScore B S P Y =
      ((B - (P + S * X)) + (B - (P + S * Y))) * (X - Y) := by
  have square : (X + Y) * (X - Y) = X * X - Y * Y := by
    rw [Int.mul_sub, Int.add_mul, Int.add_mul, Int.mul_comm Y X,
      Int.add_comm (X * Y) (Y * Y), Int.add_sub_add_right]
  have factor :
      (B - (P + S * X)) + (B - (P + S * Y)) =
      2 * B - S * (X + Y) - 2 * P := by
    simp only [Int.two_mul, Int.mul_add, Int.sub_eq_add_neg, Int.neg_add]
    simp only [Int.add_assoc, Int.add_comm, Int.add_left_comm]
  rw [factor, Int.sub_mul, Int.sub_mul, Int.mul_assoc S, square]
  simp only [localScore, Int.mul_sub, Int.sub_mul]
  simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc]
  simp only [Int.add_assoc, Int.add_comm, Int.add_left_comm]

private theorem score_max {B S P X Y : Int} (hs : 0 ≤ S)
    (decrease : Y < X → P + S * X ≤ B)
    (increase : X < Y → B ≤ P + S * X) :
    localScore B S P Y ≤ localScore B S P X ∧
      (localScore B S P Y = localScore B S P X → 0 < S → Y = X) := by
  suffices h : 0 ≤ localScore B S P X - localScore B S P Y ∧
      (localScore B S P X - localScore B S P Y = 0 → 0 < S → Y = X) from
    ⟨Int.le_of_sub_nonneg h.1, fun he => h.2 (Int.sub_eq_zero_of_eq he.symm)⟩
  rw [score_factor]
  rcases Int.lt_trichotomy Y X with lt | eq | gt
  · have hx := decrease lt
    have hy := Int.le_trans (Int.add_le_add_left
      (Int.mul_le_mul_of_nonneg_left (Int.le_of_lt lt) hs) P) hx
    have p := Int.sub_pos_of_lt lt
    have a := Int.sub_nonneg_of_le hx
    refine ⟨Int.mul_nonneg (Int.add_nonneg a (Int.sub_nonneg_of_le hy)) (Int.le_of_lt p),
      fun h hp => ?_⟩
    have strict := Int.lt_of_lt_of_le (Int.add_lt_add_left
      (Int.mul_lt_mul_of_pos_left lt hp) P) hx
    exact False.elim (Int.ne_of_gt (Int.mul_pos
      (Int.add_pos_of_nonneg_of_pos a (Int.sub_pos_of_lt strict)) p) h)
  · rw [eq, Int.sub_self, Int.mul_zero]
    exact ⟨Int.le_refl _, fun _ _ => rfl⟩
  · have hx := increase gt
    have hy := Int.le_trans hx (Int.add_le_add_left
      (Int.mul_le_mul_of_nonneg_left (Int.le_of_lt gt) hs) P)
    have p := Int.sub_neg_of_lt gt
    have a := Int.sub_nonpos_of_le hx
    refine ⟨Int.mul_nonneg_of_nonpos_of_nonpos
      (Int.add_nonpos a (Int.sub_nonpos_of_le hy)) (Int.le_of_lt p), fun h hp => ?_⟩
    have strict := Int.lt_of_le_of_lt hx (Int.add_lt_add_left
      (Int.mul_lt_mul_of_pos_left gt hp) P)
    exact False.elim (Int.ne_of_gt (Int.mul_pos_of_neg_of_neg
      (Int.add_neg_of_nonpos_of_neg a (Int.sub_neg_of_lt strict)) p) h)

private theorem score_scale (b p : Int) (s d e x k : Nat) :
    (k : Int) * k * flowUtility b s d x - 2 * e * k * (p * (x : Int)) =
      localScore ((k : Int) * (d * b)) s ((e : Int) * p) ((k : Int) * x) := by
  simp only [flowUtility, localScore, Int.sub_mul, Int.mul_sub]
  simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

/-- Optimality after subtracting the *same* portfolio price from both
utilities. Common scale is twice (d e)². The competitor uses its own
denominator and needs only the box constraint. -/
theorem flowResponse_optimal {b : Int} {s cap d x e y : Nat} {p : Int}
    (ok : flowResponse b s cap d x p = true) (hy : y ≤ e * cap) :
    (d : Int) * d * flowUtility b s e y - 2 * e * d * (p * (y : Int)) ≤
      (e : Int) * e * flowUtility b s d x - 2 * e * e * (p * (x : Int)) ∧
    ((d : Int) * d * flowUtility b s e y - 2 * e * d * (p * (y : Int)) =
      (e : Int) * e * flowUtility b s d x - 2 * e * e * (p * (x : Int)) →
      0 < s → d * y = e * x) := by
  have facts := of_decide_eq_true ok
  rw [score_scale b p s e e y d, score_scale b p s d e x e,
    Int.mul_left_comm (d : Int) (e : Int) b]
  have r := score_max (B := (e : Int) * (d * b)) (S := (s : Int)) (P := (e : Int) * p)
    (X := (e : Int) * x) (Y := (d : Int) * y) (Int.natCast_nonneg _) (by
      intro lt
      have xpos : 0 < x := by
        apply Nat.lt_of_not_ge
        intro zero
        have bound := Nat.mul_le_mul_left e zero
        rw [Nat.mul_zero] at bound
        exact Nat.not_lt_of_ge (Nat.le_trans bound (Nat.zero_le _)) (Int.ofNat_lt.mp lt)
      have h := facts.2.1 xpos
      rw [Int.mul_left_comm (s : Int) (e : Int), ← Int.mul_add]
      exact Int.mul_le_mul_of_nonneg_left h (Int.natCast_nonneg _)) (by
      intro lt
      have hcap : d * y ≤ e * (d * cap) := by
        rw [Nat.mul_left_comm]
        exact Nat.mul_le_mul_left d hy
      have room : x < d * cap := Nat.lt_of_not_ge fun full =>
        Nat.not_lt_of_ge (Nat.le_trans hcap (Nat.mul_le_mul_left e full)) (Int.ofNat_lt.mp lt)
      have h := facts.2.2 room
      rw [Int.mul_left_comm (s : Int) (e : Int), ← Int.mul_add]
      exact Int.mul_le_mul_of_nonneg_left h (Int.natCast_nonneg _))
  exact ⟨r.1, fun h hs => Int.ofNat_inj.mp (r.2 h (Int.natCast_pos.mpr hs))⟩

theorem flowResponse_fractional_witness :
    flowResponse 9 2 4 3 7 13 = true ∧ 1 ≤ 2 * 4 := by decide

end Aurora.Protocol.DreggFiSpine

end
