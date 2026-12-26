module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prelude.Basic

/-!
# Exact Bernstein outcome markets

For the clamped knot vector with endpoints 0 and 1 each repeated p+1
times, the basis is Bernstein. Outcomes x/d use a common positive
denominator d. All p+1 payouts and quotes are numerators in units of
1/d^p. A witness must mix real payoff vectors at registered outcomes,
since a vector of positive quotes summing to one alone allows arbitrage.
-/

set_option autoImplicit false
public section
namespace Aurora.Protocol.Markets

/-- One degree elevation. The extra left neighbor is zero at the first
column and the extra right neighbor is zero at the last column. -/
@[expose] def bernsteinStep (l r : Nat) : Nat → List Nat → List Nat
  | v, [] => [r * v]
  | v, w :: ws => (r * v + l * w) :: bernsteinStep l r w ws

/-- Scaled Cox–de Boor recursion on a single clamped span. The entire
row is computed once per degree, without division or rounding. -/
@[expose] def bernsteinBasis : Nat → Nat → Nat → List Nat
  | 0, _, _ => [1]
  | p+1, d, x => bernsteinStep (d - x) x 0 (bernsteinBasis p d x)

@[expose] def bernsteinNumerator (p d x j : Nat) : Nat :=
  (bernsteinBasis p d x)[j]?.getD 0

theorem bernstein_zero (d x j : Nat) :
    bernsteinNumerator 0 d x j = if j = 0 then 1 else 0 := by
  cases j <;> rfl

private theorem bernsteinStep_head (l r v : Nat) (ws : List Nat) :
    (bernsteinStep l r v ws)[0]?.getD 0 = r * v + l * ws[0]?.getD 0 := by
  cases ws <;> simp [bernsteinStep]

private theorem bernsteinStep_tail (l r v : Nat) (ws : List Nat) (j : Nat) :
    (bernsteinStep l r v ws)[j+1]?.getD 0 =
      r * ws[j]?.getD 0 + l * ws[j+1]?.getD 0 := by
  induction ws generalizing j v with
  | nil => simp [bernsteinStep]
  | cons w ws ih =>
    cases j with
    | zero => exact bernsteinStep_head l r w ws
    | succ i => exact ih w i

theorem bernstein_succ_zero (p d x : Nat) :
    bernsteinNumerator (p+1) d x 0 = (d-x) * bernsteinNumerator p d x 0 := by
  simp only [bernsteinNumerator, bernsteinBasis, bernsteinStep_head, Nat.mul_zero, Nat.zero_add]

theorem bernstein_succ_succ (p d x j : Nat) :
    bernsteinNumerator (p+1) d x (j+1) =
      x * bernsteinNumerator p d x j + (d-x) * bernsteinNumerator p d x (j+1) :=
  bernsteinStep_tail (d-x) x 0 (bernsteinBasis p d x) j

private theorem bernsteinStep_sum (l r v : Nat) (ws : List Nat) :
    (bernsteinStep l r v ws).sum = r * v + (l+r) * ws.sum := by
  induction ws generalizing v with
  | nil => simp [bernsteinStep]
  | cons w ws ih =>
    rw [bernsteinStep, List.sum_cons, ih, List.sum_cons, Nat.mul_add, Nat.add_mul l r w]
    omega

/-- Partition of unity at every representable point, including endpoints
and points absent from the submitted support. Nonnegativity holds by type. -/
theorem bernstein_partition (p d x : Nat) (hx : x ≤ d) :
    (bernsteinBasis p d x).sum = d ^ p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [bernsteinBasis, bernsteinStep_sum, ih, Nat.mul_zero, Nat.zero_add,
      Nat.sub_add_cancel hx, Nat.pow_succ, Nat.mul_comm]

/-- Accumulate the first moment of a row indexed from i. The Greville
abscissae for this clamped span are j/p for positive degree p. -/
@[expose] def grevilleMoment : Nat → List Nat → Nat
  | _, [] => 0
  | i, w :: ws => i * w + grevilleMoment (i+1) ws

private theorem bernsteinStep_moment (l r v i : Nat) (ws : List Nat) :
    grevilleMoment i (bernsteinStep l r v ws) =
      i * (r * v) + (l+r) * grevilleMoment i ws + r * ws.sum := by
  induction ws generalizing v i with
  | nil => simp [bernsteinStep, grevilleMoment]
  | cons w ws ih =>
    rw [bernsteinStep, grevilleMoment, ih, grevilleMoment, List.sum_cons]
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]
    ac_rfl

/-- Linear precision. After dividing by p times d^(p+1), evaluating
the Greville abscissae at x/d reproduces x/d exactly. -/
theorem bernstein_greville (p d x : Nat) (hx : x ≤ d) :
    d * grevilleMoment 0 (bernsteinBasis p d x) = p * x * d ^ p := by
  induction p with
  | zero => simp [bernsteinBasis, grevilleMoment]
  | succ p ih =>
    rw [bernsteinBasis, bernsteinStep_moment, Nat.zero_mul, Nat.zero_add,
      Nat.sub_add_cancel hx, bernstein_partition p d x hx, Nat.mul_add, ih,
      Nat.pow_succ, Nat.succ_mul, Nat.add_mul]
    ac_rfl

/-- A support point x/d with positive multiplicity. -/
structure SplineAtom where
  x : Nat
  weight : Nat
  deriving DecidableEq, Repr

structure BSplineHull where
  degree : Nat
  denominator : Nat
  quotes : List Int
  atoms : List SplineAtom
  deriving DecidableEq, Repr

@[expose] def BSplineHull.quote (c : BSplineHull) (j : Nat) : Int := c.quotes[j]?.getD 0

@[expose] def BSplineHull.pay (c : BSplineHull) (x j : Nat) : Int :=
  (bernsteinNumerator c.degree c.denominator x j : Int)

@[expose] def BSplineHull.mass (c : BSplineHull) : Int :=
  (c.atoms.map fun a => (a.weight : Int)).sum

/-- Materialize each atom's row before traversing the columns. -/
@[expose] def BSplineHull.moment (c : BSplineHull) : Nat → Int :=
  let rows := c.atoms.map fun a =>
    (a.weight, (bernsteinBasis c.degree c.denominator a.x).toArray)
  fun j => (rows.map fun row => (row.1 : Int) * ((row.2[j]?.getD 0 : Nat) : Int)).sum

theorem BSplineHull.moment_eq (c : BSplineHull) (j : Nat) :
    c.moment j = (c.atoms.map fun a => (a.weight : Int) * c.pay a.x j).sum := by
  simp only [BSplineHull.moment, List.map_map, Function.comp_def, List.getElem?_toArray,
    BSplineHull.pay, bernsteinNumerator]

/-- All payoff rows lie in the affine hyperplane of constant total
payout. Its dimension is at most p, so p+1 atoms suffice. -/
@[expose] def checkBSplineHullNoArbitrage (c : BSplineHull) : Bool :=
  decide (0 < c.denominator) && decide (c.quotes.length = c.degree + 1) &&
  decide (c.atoms.length ≤ c.degree + 1) && decide (0 < c.mass) &&
  c.quotes.all (fun q => decide (0 ≤ q)) &&
  decide (c.quotes.sum = ((c.denominator ^ c.degree : Nat) : Int)) &&
  c.atoms.all (fun a => decide (a.x ≤ c.denominator) && decide (0 < a.weight) &&
    decide ((bernsteinBasis c.degree c.denominator a.x).sum = c.denominator ^ c.degree)) &&
  let moments := c.moment
  (List.range (c.degree+1)).all (fun j => decide (c.mass * c.quote j = moments j))

theorem checkBSplineHullNoArbitrage_iff (c : BSplineHull) :
    checkBSplineHullNoArbitrage c = true ↔
      0 < c.denominator ∧ c.quotes.length = c.degree + 1 ∧ c.atoms.length ≤ c.degree + 1 ∧
      0 < c.mass ∧ (∀ q ∈ c.quotes, 0 ≤ q) ∧
      c.quotes.sum = ((c.denominator ^ c.degree : Nat) : Int) ∧
      (∀ a ∈ c.atoms, a.x ≤ c.denominator ∧ 0 < a.weight ∧
        (bernsteinBasis c.degree c.denominator a.x).sum = c.denominator ^ c.degree) ∧
      (∀ j ∈ List.range (c.degree+1), c.mass * c.quote j = c.moment j) := by
  simp only [checkBSplineHullNoArbitrage, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, and_assoc]

theorem bSplineHull_certified (c : BSplineHull) (ok : checkBSplineHullNoArbitrage c = true) :
    0 < c.denominator ∧ c.quotes.length = c.degree + 1 ∧ c.atoms.length ≤ c.degree + 1 ∧
    0 < (c.atoms.map (fun a => (a.weight : Int))).sum ∧
    (∀ a ∈ c.atoms, a.x ≤ c.denominator ∧ 0 < a.weight) ∧
    (∀ j : Nat, j < c.degree + 1 →
      (c.atoms.map (fun a => (a.weight : Int))).sum * c.quote j =
        (c.atoms.map (fun a => (a.weight : Int) * c.pay a.x j)).sum) := by
  obtain ⟨hd, hn, hk, hp, _, _, valid, moments⟩ := (checkBSplineHullNoArbitrage_iff c).mp ok
  exact ⟨hd, hn, hk, hp, fun a ha => ⟨(valid a ha).1, (valid a ha).2.1⟩,
    fun j hj => (moments j (List.mem_range.mpr hj)).trans (c.moment_eq j)⟩

@[expose] def splineCost (c : BSplineHull) (position : Nat → Int) : Int :=
  ((List.range (c.degree+1)).map (fun j => position j * c.quote j)).sum

@[expose] def splinePayoff (c : BSplineHull) (position : Nat → Int) (x : Nat) : Int :=
  ((List.range (c.degree+1)).map (fun j => position j * c.pay x j)).sum

/-- Equal weights at x = 1/4 and 3/4. The mean differs from either row. -/
@[expose] def quadraticHull : BSplineHull :=
  ⟨2, 4, [5,6,5], [⟨1,1⟩,⟨3,1⟩]⟩

theorem quadraticHull_accepted : checkBSplineHullNoArbitrage quadraticHull = true := by
  decide +kernel

/-! ## Pricing every signed portfolio under one and the same measure -/

private theorem atom_linear (atoms : List SplineAtom) (q : Int) (f g : Nat → Int) :
    q * (atoms.map fun a => (a.weight : Int) * f a.x).sum +
      (atoms.map fun a => (a.weight : Int) * g a.x).sum =
    (atoms.map fun a => (a.weight : Int) * (q * f a.x + g a.x)).sum := by
  induction atoms with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Int.mul_add q, Int.mul_add (a.weight : Int), Int.mul_left_comm q (a.weight : Int)]
    omega

private theorem atom_const (atoms : List SplineAtom) (v : Int) :
    (atoms.map fun a => (a.weight : Int) * v).sum =
    (atoms.map fun a => (a.weight : Int)).sum * v := by
  induction atoms with
  | nil => simp
  | cons a as ih => rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih, Int.add_mul]

private theorem atom_mono (atoms : List SplineAtom) (f g : Nat → Int)
    (le : ∀ a ∈ atoms, f a.x ≤ g a.x) :
    (atoms.map fun a => (a.weight : Int) * f a.x).sum ≤
      (atoms.map fun a => (a.weight : Int) * g a.x).sum := by
  induction atoms with
  | nil => exact Int.le_refl _
  | cons a as ih =>
    exact Int.add_le_add
      (Int.mul_le_mul_of_nonneg_left (le a List.mem_cons_self) (Int.natCast_nonneg _))
      (ih fun b hb => le b (List.mem_cons_of_mem a hb))

/-- The supports for all legs must coincide. This equality would fail
if each component could be independently certified against its own hull. -/
theorem bSplineHull_cost_eq (c : BSplineHull) (ok : checkBSplineHullNoArbitrage c = true)
    (position : Nat → Int) :
    c.mass * splineCost c position =
      (c.atoms.map fun a => (a.weight : Int) * splinePayoff c position a.x).sum := by
  obtain ⟨_, _, _, _, _, _, _, mom⟩ := (checkBSplineHullNoArbitrage_iff c).mp ok
  unfold splineCost splinePayoff
  generalize List.range (c.degree+1) = js at mom ⊢
  induction js with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    rw [atom_const, Int.mul_zero, Int.mul_zero]
  | cons j js ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Int.mul_add, Int.mul_left_comm, mom j List.mem_cons_self, c.moment_eq,
      ih (fun i hi => mom i (List.mem_cons_of_mem j hi))]
    exact atom_linear c.atoms (position j) (fun x => c.pay x j)
      (fun x => (js.map fun i => position i * c.pay x i).sum)

/-- Every pair of bounds on the portfolio's statewise payoffs also bounds
its price. Positions can include arbitrary shorts and complete sets. -/
theorem bSplineHull_bounds (c : BSplineHull) (ok : checkBSplineHullNoArbitrage c = true)
    (position : Nat → Int) (lo hi : Int)
    (bound : ∀ x, x ≤ c.denominator →
      lo ≤ splinePayoff c position x ∧ splinePayoff c position x ≤ hi) :
    lo ≤ splineCost c position ∧ splineCost c position ≤ hi := by
  obtain ⟨_, _, _, pos, valid, _⟩ := bSplineHull_certified c ok
  have lower := atom_mono c.atoms (fun _ => lo) (splinePayoff c position)
    (fun a ha => (bound a.x (valid a ha).1).1)
  have upper := atom_mono c.atoms (splinePayoff c position) (fun _ => hi)
    (fun a ha => (bound a.x (valid a ha).1).2)
  rw [atom_const, ← bSplineHull_cost_eq c ok] at lower upper
  exact ⟨Int.le_of_mul_le_mul_left lower pos, Int.le_of_mul_le_mul_left upper pos⟩

theorem bSplineHull_blocks_dutch_book (c : BSplineHull)
    (ok : checkBSplineHullNoArbitrage c = true) (position : Nat → Int)
    (safe : ∀ x, x ≤ c.denominator → 0 ≤ splinePayoff c position x) :
    0 ≤ splineCost c position := by
  obtain ⟨_, _, _, pos, valid, _⟩ := bSplineHull_certified c ok
  have lower := atom_mono c.atoms (fun _ => 0) (splinePayoff c position)
    (fun a ha => safe a.x (valid a ha).1)
  rw [atom_const, Int.mul_zero, ← bSplineHull_cost_eq c ok] at lower
  exact Int.nonneg_of_mul_nonneg_right lower pos

/-- Long both end legs, short the middle leg. The payoff numerator is
the square of (d-x) - x at every x/d, even away from a proposed support. -/
@[expose] def quadraticSpread (j : Nat) : Int := if j = 1 then -1 else 1

theorem quadraticSpread_nonnegative (d x : Nat) (q : List Int) (as : List SplineAtom) :
    0 ≤ splinePayoff ⟨2,d,q,as⟩ quadraticSpread x := by
  let l := d - x
  change 0 ≤ 1 * ((x*0 + l*(x*0+l*1) : Nat) : Int) +
    ((-1) * ((x*(x*0+l*1) + l*(x*1) : Nat) : Int) + (1 * ((x*(x*1) : Nat) : Int) + 0))
  simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, Int.natCast_add, Int.natCast_mul,
    Int.one_mul, Int.add_zero]
  have square := Int.sq_nonneg ((l : Int) - (x : Int))
  rw [Int.pow_succ, Int.pow_one, Int.sub_mul, Int.mul_sub, Int.mul_sub] at square
  omega

/-- The positive normalized quote (2,12,2)/16 pays the trader 8/16 up
front for a nonnegative payoff. No choice of support can certify it. -/
theorem quadraticSpread_dutch_book :
    let bad := fun as => BSplineHull.mk 2 4 [2,12,2] as
    (∀ x, x ≤ 4 → 0 ≤ splinePayoff (bad []) quadraticSpread x) ∧
    splineCost (bad []) quadraticSpread = -8 ∧
    (∀ as, checkBSplineHullNoArbitrage (bad as) = false) ∧
    checkBSplineHullNoArbitrage quadraticHull = true := by
  intro bad
  refine ⟨fun x _ => quadraticSpread_nonnegative 4 x [2,12,2] [], rfl, ?_, quadraticHull_accepted⟩
  intro as
  cases h : checkBSplineHullNoArbitrage (bad as) with
  | false => rfl
  | true =>
    have cost := bSplineHull_blocks_dutch_book (bad as) h quadraticSpread
      (fun x _ => quadraticSpread_nonnegative 4 x [2,12,2] as)
    exact absurd (show (0 : Int) ≤ -8 from cost) (by decide)

end Aurora.Protocol.Markets
end
