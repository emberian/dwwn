module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.DreggFi.FlowLocal

set_option autoImplicit false

public section

namespace Aurora.Protocol.DreggFiSpine

/-! ## Multilateral Flow

Budish, Cramton, Kyle, Lee & Malec, *Flow Trading*, equations (7)–(13).
An order buys one signed portfolio at a variable nonnegative rate. Sales
use negative weights. Prices, portfolio costs and intercepts can have
either sign. Scaling the book to common units makes weights, intercepts
and inverse-demand slopes integral. One denominator suffices to encode
all prices and fills of a rational solution. It is independent of the
denominator used by a competing allocation.
-/

/-- Signed columns of the portfolio matrix and its dual. Rows range over
assets for a quote, or over orders for a single-asset settlement ledger. -/
abbrev BasketColumn (n : Nat) := Fin n → Int

structure BasketOrder (m : Nat) where
  weight : BasketColumn m
  intercept : Int
  slope : Nat
  cap : Nat

structure BasketCert (m n : Nat) where
  den : Nat
  price : BasketColumn m
  fill : Fin n → Nat

variable {m n : Nat}

@[expose] def BasketOrder.cost (o : BasketOrder m) (p : BasketColumn m) : Int :=
  ((List.finRange m).map fun a => p a * o.weight a).sum

@[expose] def basketNet (book : Fin n → BasketOrder m) (x : Fin n → Nat) (a : Fin m) : Int :=
  ((List.finRange n).map fun i => (book i).weight a * (x i : Int)).sum

/-- Twice aggregate as-bid utility times the square of the common denominator. -/
@[expose] def basketWelfare (book : Fin n → BasketOrder m) (d : Nat) (x : Fin n → Nat) : Int :=
  ((List.finRange n).map fun i => flowUtility (book i).intercept (book i).slope d (x i)).sum

@[expose] def BasketFeasible (book : Fin n → BasketOrder m) (d : Nat) (x : Fin n → Nat) : Prop :=
  0 < d ∧ (∀ a, basketNet book x a = 0) ∧ ∀ i, x i ≤ d * (book i).cap

/-- Check every asset balance, then KKT at the common dual price vector.
The sign of each reduced marginal value gives the active box multiplier.
This uses two passes over the weight matrix and no division or optimization. -/
@[expose] def checkMultilateralKktCert (book : Fin n → BasketOrder m) (c : BasketCert m n) : Bool :=
  decide (0 < c.den ∧ (∀ a, basketNet book c.fill a = 0) ∧
    ∀ i, flowResponse (book i).intercept (book i).slope (book i).cap c.den (c.fill i)
      ((book i).cost c.price) = true)

theorem checkMultilateralKktCert.feasible {book : Fin n → BasketOrder m} {c : BasketCert m n}
    (ok : checkMultilateralKktCert book c = true) : BasketFeasible book c.den c.fill := by
  obtain ⟨pos, net, best⟩ := of_decide_eq_true ok
  exact ⟨pos, net, fun i => (of_decide_eq_true (best i)).1⟩

namespace BasketSum

theorem scale (k : Int) (f : BasketColumn n) (is : List (Fin n)) :
    (is.map fun i => k * f i).sum = k * (is.map f).sum := by
  induction is with
  | nil => exact (Int.mul_zero _).symm
  | cons i is ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, Int.mul_add]

theorem add (f g : BasketColumn n) (is : List (Fin n)) :
    (is.map fun i => f i + g i).sum = (is.map f).sum + (is.map g).sum := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [Int.add_assoc, Int.add_left_comm (g i), ← Int.add_assoc]

theorem sub (f g : BasketColumn n) (is : List (Fin n)) :
    (is.map fun i => f i - g i).sum = (is.map f).sum - (is.map g).sum := by
  have h := scale (-1) g is
  simp only [Int.neg_mul, Int.one_mul] at h
  simp only [Int.sub_eq_add_neg, add, h]

private theorem zero (is : List (Fin n)) : (is.map fun _ => (0 : Int)).sum = 0 := by
  induction is with
  | nil => rfl
  | cons _ _ ih => exact (Int.zero_add _).trans ih

private theorem transpose (f : Fin n → BasketColumn m) (is : List (Fin n)) (as : List (Fin m)) :
    (is.map fun i => (as.map (f i)).sum).sum =
      (as.map fun a => (is.map fun i => f i a).sum).sum := by
  induction is with
  | nil => exact (zero as).symm
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact (add (f i) (fun a => (is.map fun j => f j a).sum) as).symm

private theorem compare (f g : BasketColumn n) (h : ∀ i, f i ≤ g i) (is : List (Fin n)) :
    (is.map f).sum ≤ (is.map g).sum ∧
    ((is.map f).sum = (is.map g).sum → ∀ i ∈ is, f i = g i) := by
  induction is with
  | nil => exact ⟨Int.le_refl _, fun _ i hi => False.elim (List.not_mem_nil hi)⟩
  | cons i is ih =>
    refine ⟨Int.add_le_add (h i) ih.1, ?_⟩
    intro eq j hj
    have head : f i = g i := by
      rcases Int.lt_trichotomy (f i) (g i) with lt | he | gt
      · exact False.elim (Int.ne_of_lt (Int.add_lt_add_of_lt_of_le lt ih.1) eq)
      · exact he
      · exact Int.le_antisymm (h i) (Int.le_of_lt gt)
    rcases List.mem_cons.mp hj with rfl | hj
    · exact head
    · rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, head] at eq
      exact ih.2 (Int.add_left_cancel eq) j hj

end BasketSum

/-- The aggregate numeraire bill vanishes for *every* dual vector, by
transposing the sum and using conservation separately for each asset. -/
theorem basket_cost_cancels (book : Fin n → BasketOrder m) (x : Fin n → Nat) (p : BasketColumn m)
    (net : ∀ a, basketNet book x a = 0) :
    ((List.finRange n).map fun i => (book i).cost p * (x i : Int)).sum = 0 := by
  have row (i : Fin n) : (book i).cost p * (x i : Int) =
      ((List.finRange m).map fun a => p a * ((book i).weight a * (x i : Int))).sum := by
    unfold BasketOrder.cost
    rw [Int.mul_comm, ← BasketSum.scale]
    simp only [Int.mul_left_comm (x i : Int), Int.mul_comm (x i : Int)]
  have col (a : Fin m) :
      ((List.finRange n).map fun i => p a * ((book i).weight a * (x i : Int))).sum = 0 := by
    rw [BasketSum.scale]
    change p a * basketNet book x a = 0
    rw [net, Int.mul_zero]
  simp only [row]
  rw [BasketSum.transpose (fun i a => p a * ((book i).weight a * (x i : Int)))]
  simp only [col]
  exact BasketSum.zero _

private theorem basket_shift (book : Fin n → BasketOrder m) (d : Nat) (x : Fin n → Nat)
    (p : BasketColumn m) (k t : Int) (net : ∀ a, basketNet book x a = 0) :
    ((List.finRange n).map fun i => k * flowUtility (book i).intercept (book i).slope d (x i) -
      t * ((book i).cost p * (x i : Int))).sum = k * basketWelfare book d x := by
  rw [BasketSum.sub, BasketSum.scale k, BasketSum.scale t, basket_cost_cancels _ _ _ net,
    Int.mul_zero, Int.sub_zero]
  rfl

/-- Dual value from the supporting tangent at the certified flow. The
positive reduced marginal prices the upper bound, and the lower bound
is zero. The scale is twice the square of the common denominator. -/
@[expose] def basketDualValue (book : Fin n → BasketOrder m) (c : BasketCert m n) : Int :=
  ((List.finRange n).map fun i =>
    let o := book i
    let x := (c.fill i : Int)
    let d := (c.den : Int)
    let r := d * o.intercept - (o.cost c.price + o.slope * x)
    o.slope * x * x + 2 * (if 0 < r then r else 0) * (d * o.cap)).sum

private theorem tangent_exact {b p : Int} {s cap d x : Nat}
    (ok : flowResponse b s cap d x p = true) :
    let r := (d : Int) * b - (p + s * (x : Int))
    flowUtility b s d x - 2 * (p * (x : Int)) =
      (s : Int) * x * x + 2 * (if 0 < r then r else 0) * ((d : Int) * cap) := by
  intro r
  obtain ⟨le, sell, buy⟩ := of_decide_eq_true ok
  have slack : (if 0 < r then r else 0) * ((d : Int) * cap) = r * x := by
    split
    · next pos =>
      have full := Nat.le_antisymm le (Nat.le_of_not_gt fun lt =>
        Int.not_lt_of_ge (Int.sub_nonpos_of_le (buy lt)) pos)
      rw [full]
      rfl
    · next np =>
      rw [Int.zero_mul]
      rcases Nat.eq_zero_or_pos x with h | h
      · rw [h, Int.ofNat_zero, Int.mul_zero]
      · have zero := Int.le_antisymm (Int.not_lt.mp np) (Int.sub_nonneg_of_le (sell h))
        rw [zero, Int.zero_mul]
  have algebra (B P S : Int) : 2 * B - S - 2 * P = S + 2 * (B - (P + S)) := by
    rw [Int.two_mul, Int.two_mul, Int.two_mul, ← Int.sub_sub B,
      ← Int.add_assoc, Int.add_comm S, Int.sub_add_cancel]
    simp only [Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc, Int.add_comm, Int.add_left_comm]
  unfold flowUtility
  rw [Int.mul_assoc 2 _ ((d : Int) * cap), slack, ← Int.mul_assoc 2 r,
    ← Int.add_mul, ← Int.mul_assoc 2 p, ← Int.sub_mul, Int.mul_assoc 2 (d : Int) b, algebra]

/-- Explicit primal-dual zero gap. No additional objective scan is
needed in the verifier. Complementarity forces equality term by term. -/
theorem multilateral_zeroGap {book : Fin n → BasketOrder m} {c : BasketCert m n}
    (ok : checkMultilateralKktCert book c = true) :
    basketWelfare book c.den c.fill = basketDualValue book c := by
  obtain ⟨_, net, best⟩ := of_decide_eq_true ok
  have h := basket_shift book c.den c.fill c.price 1 2 net
  simp only [Int.one_mul] at h
  rw [← h]
  exact congrArg List.sum (List.map_congr_left fun i _ => tangent_exact (best i))

/-- The dual bounds sum with zero gap at the certificate. Any feasible
rational competitor attaining the same value agrees on every strictly
sloped tranche. Prices can be nonunique when the weights fail to span. -/
theorem multilateral_kkt_zeroGap_implies_globalOptimum
    {book : Fin n → BasketOrder m} {c : BasketCert m n}
    (ok : checkMultilateralKktCert book c = true) {e : Nat} {y : Fin n → Nat}
    (hy : BasketFeasible book e y) :
    (c.den : Int) * c.den * basketWelfare book e y ≤
      (e : Int) * e * basketWelfare book c.den c.fill ∧
    ((c.den : Int) * c.den * basketWelfare book e y =
      (e : Int) * e * basketWelfare book c.den c.fill →
      ∀ i, 0 < (book i).slope → c.den * y i = e * c.fill i) := by
  obtain ⟨_, net, best⟩ := of_decide_eq_true ok
  have localMax (i : Fin n) := flowResponse_optimal (best i) (hy.2.2 i)
  rw [← basket_shift book e y c.price _ (2 * (e : Int) * c.den) hy.2.1,
      ← basket_shift book c.den c.fill c.price _ (2 * (e : Int) * e) net]
  have bound := BasketSum.compare _ _ (fun i => (localMax i).1) (List.finRange n)
  exact ⟨bound.1, fun eq i => (localMax i).2 (bound.2 eq i (List.mem_finRange i))⟩

/-- Three portfolios A→B, B→C and C→A. Each trades 3/2 units per
slot. Signed portfolio prices are 1, -2 and 1 respectively. -/
@[expose] def basketRing (i : Fin 3) : BasketOrder 3 :=
  ⟨fun a => if a = i then -1 else if a = i + 1 then 1 else 0,
    if i = 1 then 1 else 4, 2, 2⟩

@[expose] def basketRingCert : BasketCert 3 3 :=
  ⟨2, fun a => if a = 0 then 5 else if a = 1 then 7 else 3, fun _ => 3⟩

theorem basket_ring_accepted :
    checkMultilateralKktCert basketRing basketRingCert = true ∧
    BasketFeasible basketRing 3 (fun _ => 4) ∧
    basketWelfare basketRing 2 basketRingCert.fill = 54 ∧
    basketDualValue basketRing basketRingCert = 54 ∧
    checkMultilateralKktCert basketRing {basketRingCert with fill := fun _ => 2} = false ∧
    checkMultilateralKktCert basketRing {basketRingCert with price := fun _ => 5} = false := by
  unfold BasketFeasible
  decide

/-- A zero aggregate price bill alone would accept this unbalanced
exchange. Each weight vector must actually clear in every coordinate. -/
theorem basket_rejects_unbalanced_and_zero_denominator :
    let o : BasketOrder 2 := ⟨fun a => if a = 0 then 1 else -1, 2, 1, 1⟩
    let b : Fin 1 → BasketOrder 2 := fun _ => o
    o.cost (fun _ => 1) = 0 ∧ flowResponse 2 1 1 1 1 0 = true ∧
      checkMultilateralKktCert b ⟨1, fun _ => 1, fun _ => 1⟩ = false ∧
      checkMultilateralKktCert b ⟨0, fun _ => 0, fun _ => 0⟩ = false := by
  decide

end Aurora.Protocol.DreggFiSpine

end
