module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.DreggFi.DreggLend

set_option autoImplicit false

public section
namespace Aurora.Protocol.DreggFiSpine

open Aurora.Prelude
open Aurora.Protocol.CustodyAndDreggFi

/-!
The two prices use the same depth on a branch. A unit of exposure is one
staked, cleared lot. The reference is fixed before the reporting window.
For branch depth C, reference P/C, report Q/C and realized KPI Y/C, the
extra quadratic loss on C lots is (Q-P)(Q+P-2Y)/C. We debit its mark at
the reference from a separate bond, in whole complete sets rounded up.
This is an explicit market rule. Neither an off-condition refund nor a
wash-invariant cost function alone makes a deterministic vote costly.
-/

structure CoveredScore where
  depth : Nat
  reference : Int
  reported : Int
  deriving DecidableEq, Repr

@[expose] def CoveredScore.beats (a b : CoveredScore) (scaledHurdle : Nat) : Bool :=
  decide (0 < a.depth ∧ 0 < b.depth ∧
    (b.reported + (scaledHurdle : Int) * b.depth) * a.depth ≤ a.reported * b.depth)

@[expose] def CoveredScore.move (s : CoveredScore) := (s.reported - s.reference).natAbs

@[expose] def CoveredScore.toll (s : CoveredScore) : Nat :=
  (s.move * s.move + (s.depth - 1)) / s.depth

theorem CoveredScore.toll_bound (s : CoveredScore) (depth : 0 < s.depth) :
    s.move * s.move ≤ s.toll * s.depth := by
  have h := (Nat.div_lt_iff_lt_mul depth).mp (Nat.lt_succ_self s.toll)
  rw [Nat.succ_mul] at h
  have h' : s.move * s.move + s.depth ≤ s.toll * s.depth + s.depth := by
    change s.move * s.move + (s.depth - 1) + 1 ≤ _ at h
    rw [Nat.add_assoc, Nat.sub_add_cancel depth] at h
    exact h
  exact Nat.le_of_add_le_add_right h'

/-- Realized excess quadratic loss, before division by depth. -/
@[expose] def CoveredScore.scoreLoss (s : CoveredScore) (y : Int) : Int :=
  (s.reported - s.reference) * ((s.reported + s.reference) - (y + y))

theorem scoreLoss_is_squared_error (s : CoveredScore) (y : Int) :
    s.scoreLoss y = (s.reported - y) * (s.reported - y) -
      (s.reference - y) * (s.reference - y) := by
  have factor (x z : Int) : (x - z) * (x + z) = x * x - z * z := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm z x,
      Int.add_comm (x*z) (z*z), Int.add_sub_add_right]
  rw [← factor, Int.sub_eq_add_neg (a := s.reported) (b := y),
    Int.sub_eq_add_neg (a := s.reference) (b := y), Int.add_sub_add_right]
  unfold CoveredScore.scoreLoss
  rw [Int.sub_eq_add_neg (a := s.reported + s.reference), Int.neg_add,
    Int.add_assoc, Int.add_left_comm s.reference, ← Int.add_assoc]

/-- An arbitrary finite distribution of KPI numerators, with nonnegative masses. -/
@[expose] def scoreMoment (law : List (Nat × Int)) (f : Int → Int) : Int :=
  (law.map fun a => (a.1 : Int) * f a.2).sum

private theorem score_affine (law : List (Nat × Int)) (s : CoveredScore) :
    scoreMoment law s.scoreLoss =
      (s.reported - s.reference) * ((s.reported + s.reference) *
        ((law.map Prod.fst).sum : Int) - (scoreMoment law id + scoreMoment law id)) := by
  induction law with
  | nil => simp only [scoreMoment, List.map_nil, List.sum_nil, Int.natCast_zero, Int.mul_zero,
      Int.zero_add, Int.sub_self]
  | cons a l ih =>
    change (a.1 : Int) * s.scoreLoss a.2 + scoreMoment l s.scoreLoss = _
    rw [ih]
    have combine (d x w y t u : Int) :
        w * (d * (x - (y + y))) + d * (x * t - (u + u)) =
        d * (x * (w + t) - (w * y + u + (w * y + u))) := by
      rw [Int.mul_left_comm w d, ← Int.mul_add, Int.mul_sub, Int.mul_add w,
        Int.mul_comm w x, Int.mul_add x]
      simp only [Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc, Int.add_comm, Int.add_left_comm]
    simp only [scoreMoment, CoveredScore.scoreLoss, List.map_cons, List.sum_cons,
      id_eq, Int.natCast_add]
    exact combine _ _ _ _ _ _

/-- Exact expectation at the calibrated reference, plus an unconditional
debit bound. With Δ = move / C, division of the second inequality by C
gives toll ≥ C Δ². No flooring of either mean or of Δ occurs. -/
theorem futarchy_wash_manipulation_cost_lower_bound (s : CoveredScore)
    (law : List (Nat × Int)) (depth : 0 < s.depth) (mass : 0 < (law.map Prod.fst).sum)
    (fair : scoreMoment law id = s.reference * ((law.map Prod.fst).sum : Int))
    (moved : s.reported ≠ s.reference) :
    scoreMoment law s.scoreLoss = ((law.map Prod.fst).sum : Int) * ↑(s.move * s.move) ∧
    s.move * s.move ≤ s.toll * s.depth ∧
    0 < scoreMoment law s.scoreLoss ∧ 0 < s.toll := by
  have eq : scoreMoment law s.scoreLoss =
      ((law.map Prod.fst).sum : Int) * ↑(s.move * s.move) := by
    rw [score_affine, fair, Int.add_mul, Int.add_sub_add_right, ← Int.sub_mul,
      ← Int.mul_assoc, Int.mul_comm _ ((law.map Prod.fst).sum : Int)]
    exact congrArg (fun z : Int => ((law.map Prod.fst).sum : Int) * z) Int.natAbs_mul_self.symm
  have pos : 0 < s.move := Int.natAbs_pos.mpr (fun h => moved (Int.sub_eq_zero.mp h))
  have sq := Nat.mul_pos pos pos
  have bound := s.toll_bound depth
  refine ⟨eq, bound, eq.symm ▸ Int.mul_pos (Int.natCast_pos.mpr mass) (Int.natCast_pos.mpr sq), ?_⟩
  exact Nat.pos_of_ne_zero fun zero => by
    rw [zero, Nat.zero_mul] at bound
    exact Nat.not_le_of_gt sq bound

theorem score_cost_witness :
    let s : CoveredScore := ⟨5, 12, 15⟩
    let law : List (Nat × Int) := [(3, 10), (2, 15)]
    scoreMoment law id = s.reference * ((law.map Prod.fst).sum : Int) ∧
      scoreMoment law s.scoreLoss = 45 ∧ s.toll = 2 ∧
      s.beats ⟨2, 3, 4⟩ 1 = true ∧ s.beats ⟨2, 3, 5⟩ 1 = false := by
  decide

end Aurora.Protocol.DreggFiSpine

end
