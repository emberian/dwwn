module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.DreggFi.Multilateral

set_option autoImplicit false

public section

namespace Aurora.Protocol.DreggFiSpine

/-! ## Exact rational, uniform-price Flow orders

Budish, Cramton, Kyle, Lee & Malec, *Flow Trading*, equations (1)–(2),
(8)–(13). One order is one clipped linear tranche. Traders can superpose
tranches. All rates use a common unit per auction interval. Choose a common
price unit fine enough to clear the denominators of all inverse slopes.
The signed portfolio has weight +1 for a bid, -1 for an ask.

The finite book is fixed before price discovery. The checker makes a
constant number of linear passes, with no divisions, grid scans or
tie-breaking. This is a count of arithmetic operations. Bit costs depend
on the sizes of the supplied integers.
-/

structure PwlOrder where
  isBuy : Bool
  lo : Nat
  slope : Nat
  cap : Nat
  deriving DecidableEq, Repr

@[expose] def PwlOrder.hi (o : PwlOrder) := o.lo + o.slope * o.cap

@[expose] def PwlOrder.net (o : PwlOrder) (x : Nat) : Int :=
  if o.isBuy then (x : Int) else -(x : Int)

@[expose] def PwlOrder.intercept (o : PwlOrder) : Int :=
  if o.isBuy then (o.hi : Int) else -(o.lo : Int)

@[expose] def PwlOrder.basket (o : PwlOrder) : BasketOrder 1 :=
  ⟨fun _ => if o.isBuy then 1 else -1, o.intercept, o.slope, o.cap⟩

/-- The last interval may permit less than the original rate. Preserve
the intercept and inverse slope (footnote 10). Drop exhausted orders. -/
@[expose] def PwlOrder.restrict (o : PwlOrder) (remaining : Nat) : PwlOrder :=
  let q := min o.cap remaining
  { o with cap := q, lo := if o.isBuy then o.hi - o.slope * q else o.lo }

theorem PwlOrder.restrict_spec (o : PwlOrder) (remaining : Nat) :
    let z := o.restrict remaining
    z.cap ≤ remaining ∧ z.cap ≤ o.cap ∧ z.slope = o.slope ∧ z.intercept = o.intercept := by
  refine ⟨Nat.min_le_right .., Nat.min_le_left .., rfl, ?_⟩
  have h : o.slope * min o.cap remaining ≤ o.hi :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.min_le_left ..)) (Nat.le_add_left ..)
  cases side : o.isBuy <;>
    simp only [restrict, intercept, side, Bool.false_eq_true, ↓reduceIte]
  change ((o.hi - o.slope * min o.cap remaining + o.slope * min o.cap remaining : Nat) : Int) = _
  rw [Nat.sub_add_cancel h]

/-- A common denominator for price and all rates can encode any finite
rational solution. Reduction to lowest terms is unnecessary. -/
structure PwlCert (n : Nat) where
  num : Nat
  den : Nat
  fill : Fin n → Nat

variable {n : Nat}

@[expose] def PwlCert.basket (c : PwlCert n) : BasketCert 1 n :=
  ⟨c.den, fun _ => c.num, c.fill⟩

@[expose] def checkFlowPwlCert (book : Fin n → PwlOrder) (c : PwlCert n) : Bool :=
  decide (0 < c.num ∧ (∀ i, 0 < (book i).slope ∧ 0 < (book i).cap)) &&
    checkMultilateralKktCert (fun i => (book i).basket) c.basket

/-- Twice as-bid welfare times d². A purchase contributes the integral
of hi − slope·q, a sale the negative integral of lo + slope·q. -/
@[expose] def flowPwlWelfare (book : Fin n → PwlOrder) (d : Nat) (x : Fin n → Nat) : Int :=
  basketWelfare (fun i => (book i).basket) d x

@[expose] def PwlFeasible (book : Fin n → PwlOrder) (d : Nat) (x : Fin n → Nat) : Prop :=
  0 < d ∧ ((List.finRange n).map fun i => (book i).net (x i)).sum = 0 ∧
    ∀ i, x i ≤ d * (book i).cap

variable {book : Fin n → PwlOrder} {c : PwlCert n}

private theorem pwl_cost (o : PwlOrder) (p : Nat) :
    o.basket.cost (fun _ => p) = o.net p := by
  change (p : Int) * (if o.isBuy then 1 else -1) + 0 = _
  cases h : o.isBuy <;>
    simp only [PwlOrder.net, h, ↓reduceIte, Bool.false_eq_true, Int.add_zero, Int.mul_one,
      Int.mul_neg]

private theorem pwl_sum (orders : Fin n → PwlOrder) (x : Fin n → Nat) (a : Fin 1) :
    basketNet (fun i => (orders i).basket) x a =
      ((List.finRange n).map fun i => (orders i).net (x i)).sum := by
  have entry (i : Fin n) : (orders i).basket.weight a * (x i : Int) = (orders i).net (x i) := by
    cases h : (orders i).isBuy <;>
      simp only [PwlOrder.basket, PwlOrder.net, h, ↓reduceIte, Bool.false_eq_true, Int.neg_mul,
        Int.one_mul]
  simp only [basketNet, entry]

theorem checkFlowPwlCert.facts (ok : checkFlowPwlCert book c = true) :
    (0 < c.num ∧ ∀ i, 0 < (book i).slope ∧ 0 < (book i).cap) ∧
    checkMultilateralKktCert (fun i => (book i).basket) c.basket = true := by
  have h := Bool.and_eq_true_iff.mp ok
  exact ⟨of_decide_eq_true h.1, h.2⟩

theorem flowPwl_positive (ok : checkFlowPwlCert book c = true) :
    0 < c.num ∧ 0 < c.den := by
  have h := checkFlowPwlCert.facts ok
  exact ⟨h.1.1, (checkMultilateralKktCert.feasible h.2).1⟩

theorem flowPwl_balanced (ok : checkFlowPwlCert book c = true) :
    ((List.finRange n).map fun i => (book i).net (c.fill i)).sum = 0 := by
  rw [← pwl_sum book c.fill 0]
  exact (checkMultilateralKktCert.feasible (checkFlowPwlCert.facts ok).2).2.1 0

theorem flowPwl_response (ok : checkFlowPwlCert book c = true) (i : Fin n) :
    flowResponse (book i).intercept (book i).slope (book i).cap c.den (c.fill i)
      ((book i).net c.num) = true := by
  rw [← pwl_cost]
  exact (of_decide_eq_true (checkFlowPwlCert.facts ok).2).2.2 i

theorem flowPwl_bounds (ok : checkFlowPwlCert book c = true) (i : Fin n) :
    c.fill i ≤ c.den * (book i).cap ∧
    (0 < c.fill i → (book i).isBuy = true → c.num ≤ c.den * (book i).hi) := by
  have h := of_decide_eq_true (flowPwl_response ok i)
  refine ⟨h.1, fun pos buy => ?_⟩
  have price := h.2.1 pos
  simp only [PwlOrder.net, PwlOrder.intercept, buy, ↓reduceIte, Int.ofNat_mul_ofNat,
    ← Int.natCast_add, Int.ofNat_le] at price
  exact Nat.le_trans (Nat.le_add_right ..) price

theorem flowPwl_feasible (ok : checkFlowPwlCert book c = true) :
    PwlFeasible book c.den c.fill :=
  ⟨(flowPwl_positive ok).2, flowPwl_balanced ok, fun i => (flowPwl_bounds ok i).1⟩

theorem flowPwl_welfare (ok : checkFlowPwlCert book c = true)
    {e : Nat} {y : Fin n → Nat} (hy : PwlFeasible book e y) :
    (c.den : Int) * c.den * flowPwlWelfare book e y ≤
      (e : Int) * e * flowPwlWelfare book c.den c.fill ∧
    ((c.den : Int) * c.den * flowPwlWelfare book e y =
      (e : Int) * e * flowPwlWelfare book c.den c.fill →
      ∀ i, c.den * y i = e * c.fill i) := by
  have h := checkFlowPwlCert.facts ok
  have feasible : BasketFeasible (fun i => (book i).basket) e y :=
    ⟨hy.1, fun a => (pwl_sum book y a).trans hy.2.1, hy.2.2⟩
  have opt := multilateral_kkt_zeroGap_implies_globalOptimum h.2 feasible
  exact ⟨opt.1, fun eq i => opt.2 eq i (h.1.2 i).1⟩

/-- The actual schedule, stated independently of the dual checker.
Use the price of the signed portfolio, so an ask sees the negative quote.
An interior bid satisfies slope·x = d·hi − p. An interior ask satisfies
slope·x = p − d·lo. The two flat tails include the knots. -/
@[expose] def PwlOrder.onCurve (o : PwlOrder) (p d x : Nat) : Prop :=
  (x = 0 ∧ (d : Int) * o.intercept ≤ o.net p) ∨
  (0 < x ∧ x < d * o.cap ∧ o.net p + (o.slope : Int) * x = (d : Int) * o.intercept) ∨
  (x = d * o.cap ∧ o.net p + (o.slope : Int) * x ≤ (d : Int) * o.intercept)

@[expose] def PwlEquilibrium (orders : Fin n → PwlOrder) (z : PwlCert n) : Prop :=
  0 < z.num ∧ 0 < z.den ∧
    ((List.finRange n).map fun i => (orders i).net (z.fill i)).sum = 0 ∧
    ∀ i, 0 < (orders i).slope ∧ 0 < (orders i).cap ∧
      (orders i).onCurve z.num z.den (z.fill i)

private theorem response_curve (o : PwlOrder) {p d x : Nat} (hd : 0 < d) (hq : 0 < o.cap) :
    flowResponse o.intercept o.slope o.cap d x (o.net p) = true ↔ o.onCurve p d x := by
  rw [flowResponse, decide_eq_true_eq]
  constructor
  · rintro ⟨valid,lo,hi⟩
    rcases Nat.eq_zero_or_pos x with rfl | h
    · have zero := hi (Nat.mul_pos hd hq)
      rw [Int.ofNat_zero, Int.mul_zero, Int.add_zero] at zero
      exact .inl ⟨rfl,zero⟩
    rcases Nat.lt_or_ge x (d * o.cap) with lt | ge
    · exact .inr (.inl ⟨h,lt,Int.le_antisymm (lo h) (hi lt)⟩)
    · exact .inr (.inr ⟨Nat.le_antisymm valid ge, lo h⟩)
  · rintro (⟨rfl,h⟩ | ⟨_,lt,h⟩ | ⟨rfl,h⟩)
    · exact ⟨Nat.zero_le _, fun hp => False.elim (Nat.lt_irrefl _ hp), fun _ => by
        rw [Int.ofNat_zero, Int.mul_zero, Int.add_zero]
        exact h⟩
    · exact ⟨Nat.le_of_lt lt, fun _ => Int.le_of_eq h, fun _ => Int.le_of_eq h.symm⟩
    · exact ⟨Nat.le_refl _, fun _ => h, fun lt => False.elim (Nat.lt_irrefl _ lt)⟩

theorem checkFlowPwlCert_iff_equilibrium :
    checkFlowPwlCert book c = true ↔ PwlEquilibrium book c := by
  constructor
  · intro ok
    obtain ⟨hp,hd⟩ := flowPwl_positive ok
    refine ⟨hp,hd,flowPwl_balanced ok,fun i => ?_⟩
    have h := (checkFlowPwlCert.facts ok).1.2 i
    exact ⟨h.1,h.2,(response_curve _ hd h.2).mp (flowPwl_response ok i)⟩
  · rintro ⟨hp,hd,net,curves⟩
    refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨hp,fun i =>
      ⟨(curves i).1,(curves i).2.1⟩⟩,decide_eq_true ⟨hd,fun a =>
        (pwl_sum book c.fill a).trans net,fun i => ?_⟩⟩
    have h := (response_curve _ hd (curves i).2.1).mpr (curves i).2.2
    rw [← pwl_cost] at h
    exact h

/-- A binding tranche blocks a price increase if it is a positive bid or
an ask with room. The opposite two cases block a decrease. -/
@[expose] def PwlOrder.blocks (o : PwlOrder) (up : Bool) (p d x : Nat) : Prop :=
  o.net p + (o.slope : Int) * x = (d : Int) * o.intercept ∧
    if o.isBuy = up then 0 < x else x < d * o.cap

/-- Strict slopes on both sides of the clearing price. At a knot two
different orders may supply the two slopes. A single interior order
suffices. A flat clearing interval does not meet this condition. -/
@[expose] def PwlCrossing (orders : Fin n → PwlOrder) (z : PwlCert n) : Prop :=
  ∀ up, ∃ i, (orders i).blocks up z.num z.den (z.fill i)

theorem flowPwl_interior_crosses (ok : checkFlowPwlCert book c = true)
    (i : Fin n) (interior : 0 < c.fill i ∧ c.fill i < c.den * (book i).cap) :
    PwlCrossing book c := by
  have h := of_decide_eq_true (flowPwl_response ok i)
  intro up
  refine ⟨i,Int.le_antisymm (h.2.1 interior.1) (h.2.2 interior.2),?_⟩
  split
  · exact interior.1
  · exact interior.2

/-- Transport a binding price constraint to any second solution with
the same rational rate. Cross multiplication uses only natural and
integer order laws. -/
private theorem pwl_price_block {z : PwlCert n}
    (ok : checkFlowPwlCert book z = true) (i : Fin n)
    (same : c.den * z.fill i = z.den * c.fill i) (up : Bool)
    (block : (book i).blocks up c.num c.den (c.fill i)) :
    if up then c.den * z.num ≤ z.den * c.num else z.den * c.num ≤ c.den * z.num := by
  have hd := (flowPwl_positive ok).2
  have resp := of_decide_eq_true (flowPwl_response ok i)
  have scale : (c.den : Int) * (z.den * (book i).intercept) =
      z.den * (book i).net c.num + (c.den : Int) * ((book i).slope * (z.fill i : Int)) := by
    rw [Int.mul_left_comm, ← block.1, Int.mul_add, Int.mul_left_comm (z.den : Int)
      ((book i).slope : Int), Int.mul_left_comm (c.den : Int) ((book i).slope : Int),
      Int.ofNat_mul_ofNat z.den, Int.ofNat_mul_ofNat c.den, same]
  have lower (pos : 0 < c.fill i) :
      (c.den : Int) * (book i).net z.num ≤ (z.den : Int) * (book i).net c.num := by
    have px : 0 < z.fill i := by
      apply Nat.lt_of_not_ge
      intro h
      have h' := Nat.mul_le_mul_left c.den h
      rw [same,Nat.mul_zero] at h'
      exact Nat.not_lt_of_ge h' (Nat.mul_pos hd pos)
    have h := Int.mul_le_mul_of_nonneg_left (resp.2.1 px) (Int.natCast_nonneg c.den)
    rw [scale,Int.mul_add] at h
    exact Int.le_of_add_le_add_right h
  have upper (lt : c.fill i < c.den * (book i).cap) :
      (z.den : Int) * (book i).net c.num ≤ (c.den : Int) * (book i).net z.num := by
    have room : z.fill i < z.den * (book i).cap := by
      apply Nat.lt_of_not_ge
      intro h
      have h' := Nat.mul_le_mul_left c.den h
      rw [same,Nat.mul_left_comm] at h'
      exact Nat.not_lt_of_ge h' (Nat.mul_lt_mul_of_pos_left lt hd)
    have h := Int.mul_le_mul_of_nonneg_left (resp.2.2 room) (Int.natCast_nonneg c.den)
    rw [scale,Int.mul_add] at h
    exact Int.le_of_add_le_add_right h
  have side := block.2
  cases dir : (book i).isBuy <;> cases up <;>
    simp only [PwlOrder.net, dir, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      Int.mul_neg, Int.neg_le_neg_iff, Int.ofNat_mul_ofNat, Int.ofNat_le] at side lower upper ⊢
  · exact lower side
  · exact upper side
  · exact upper side
  · exact lower side

/-- All equilibria agree on every rational fill. At a strict crossing
they agree on price too. The maximization compares *all* balanced box
allocations, including ones that do not follow anyone's schedule. -/
theorem flowPwl_unique_equilibrium_and_kkt_optimal (ok : checkFlowPwlCert book c = true) :
    PwlEquilibrium book c ∧
    (∀ z, PwlEquilibrium book z →
      (∀ i, c.den * z.fill i = z.den * c.fill i) ∧
      (PwlCrossing book c → c.den * z.num = z.den * c.num)) ∧
    (∀ e y, PwlFeasible book e y →
      (c.den : Int) * c.den * flowPwlWelfare book e y ≤
        (e : Int) * e * flowPwlWelfare book c.den c.fill ∧
      ((c.den : Int) * c.den * flowPwlWelfare book e y =
        (e : Int) * e * flowPwlWelfare book c.den c.fill →
        ∀ i, c.den * y i = e * c.fill i)) := by
  refine ⟨checkFlowPwlCert_iff_equilibrium.mp ok,?_,fun _ _ hy => flowPwl_welfare ok hy⟩
  intro z hz
  have ok' := checkFlowPwlCert_iff_equilibrium.mpr hz
  have bound := flowPwl_welfare ok (flowPwl_feasible ok')
  have reverse := flowPwl_welfare ok' (flowPwl_feasible ok)
  have same := bound.2 (Int.le_antisymm bound.1 reverse.1)
  refine ⟨same,fun crosses => ?_⟩
  obtain ⟨i,h⟩ := crosses true
  obtain ⟨j,g⟩ := crosses false
  exact Nat.le_antisymm (pwl_price_block ok' i (same i) true h)
    (pwl_price_block ok' j (same j) false g)

/-- Bid 9 − 2q and ask 2 + q meet at 13/3 and q = 7/3. -/
@[expose] def pwlCrossBook (i : Fin 2) : PwlOrder :=
  if i.val = 0 then ⟨true,1,2,4⟩ else ⟨false,2,1,3⟩

@[expose] def pwlCrossCert : PwlCert 2 := ⟨13,3,fun _ => 7⟩

theorem pwl_rational_accepted :
    checkFlowPwlCert pwlCrossBook pwlCrossCert = true ∧
    checkFlowPwlCert pwlCrossBook {pwlCrossCert with num := 14} = false ∧
    checkFlowPwlCert pwlCrossBook {pwlCrossCert with fill := fun _ => 6} = false ∧
    flowPwlWelfare pwlCrossBook 3 pwlCrossCert.fill = 147 ∧
    PwlFeasible pwlCrossBook 2 (fun _ => 5) := by
  unfold PwlFeasible
  decide

theorem pwl_crossing_witness :
    PwlEquilibrium pwlCrossBook pwlCrossCert ∧ PwlCrossing pwlCrossBook pwlCrossCert :=
  ⟨(flowPwl_unique_equilibrium_and_kkt_optimal pwl_rational_accepted.1).1,
    flowPwl_interior_crosses pwl_rational_accepted.1 0 (by decide)⟩

/-- At price 3 both orders are full, with opposite binding endpoints.
Raising the bid's lower knot to 4 gives a flat clearing interval. -/
theorem pwl_knot_and_flat :
    let pair := fun (lo : Nat) (i : Fin 2) =>
      if i.val = 0 then (⟨true,lo,1,2⟩ : PwlOrder) else ⟨false,1,1,2⟩
    let full := fun p => (⟨p,1,fun _ => 2⟩ : PwlCert 2)
    checkFlowPwlCert (pair 3) (full 3) = true ∧
    (pair 3 0).blocks true 3 1 2 ∧ (pair 3 1).blocks false 3 1 2 ∧
    checkFlowPwlCert (pair 3) (full 4) = false ∧
    checkFlowPwlCert (pair 4) (full 3) = true ∧ checkFlowPwlCert (pair 4) (full 4) = true := by
  dsimp only
  unfold PwlOrder.blocks
  decide

/-! ## Constructing the rational root in a crossing interval

The solver may locate an interval between successive knots by any method.
The two endpoint rate vectors need not clear. On the interval each order
is either flat or follows the *same* marginal line at both endpoints.
Thus strict opposite signs at the ends imply an exact rational solution.
The ordinary checker needs none of these discovery inputs. -/

structure PwlCell (n : Nat) where
  den : Nat
  lo : Nat
  hi : Nat
  left : Fin n → Nat
  right : Fin n → Nat
  excessBuy : Nat
  excessSell : Nat

/-- Endpoint demands in a common rate unit. Positive signs on the left
and negative on the right exclude all-flat intervals. -/
@[expose] def PwlCell.brackets (r : PwlCell n) (orders : Fin n → PwlOrder) : Prop :=
  0 < r.den ∧ r.lo < r.hi ∧ 0 < r.excessBuy ∧ 0 < r.excessSell ∧
    ((List.finRange n).map fun i => (orders i).net (r.left i)).sum = (r.excessBuy : Int) ∧
    ((List.finRange n).map fun i => (orders i).net (r.right i)).sum = -(r.excessSell : Int) ∧
    ∀ i, let o := orders i
      0 < o.slope ∧ 0 < o.cap ∧
      flowResponse o.intercept o.slope o.cap r.den (r.left i) (o.net r.lo) = true ∧
      flowResponse o.intercept o.slope o.cap r.den (r.right i) (o.net r.hi) = true ∧
      (r.left i = r.right i ∨
        (o.net r.lo + (o.slope : Int) * r.left i = (r.den : Int) * o.intercept ∧
         o.net r.hi + (o.slope : Int) * r.right i = (r.den : Int) * o.intercept))

@[expose] def PwlCell.solve (r : PwlCell n) : PwlCert n :=
  ⟨r.excessSell * r.lo + r.excessBuy * r.hi,
   r.excessSell * r.den + r.excessBuy * r.den,
   fun i => r.excessSell * r.left i + r.excessBuy * r.right i⟩

private theorem pwl_linear (o : PwlOrder) (a b x y : Nat) :
    o.net (a*x+b*y) = (a : Int) * o.net x + (b : Int) * o.net y := by
  cases h : o.isBuy <;> simp only [PwlOrder.net, h, Bool.false_eq_true, ↓reduceIte,
    Int.natCast_add, Int.natCast_mul, Int.neg_add, Int.mul_neg]

private theorem pwl_segment (o : PwlOrder) {p q d x y : Nat} (a b : Nat)
    (hx : flowResponse o.intercept o.slope o.cap d x (o.net p) = true)
    (hy : flowResponse o.intercept o.slope o.cap d y (o.net q) = true)
    (same : x = y ∨ (o.net p + (o.slope : Int) * x = (d : Int) * o.intercept ∧
      o.net q + (o.slope : Int) * y = (d : Int) * o.intercept)) :
    flowResponse o.intercept o.slope o.cap (a*d+b*d) (a*x+b*y) (o.net (a*p+b*q)) = true := by
  have left := of_decide_eq_true hx
  have right := of_decide_eq_true hy
  have linear : o.net (a*p+b*q) + (o.slope : Int) * (a*x+b*y : Nat) =
      (a : Int) * (o.net p + (o.slope : Int) * x) +
      (b : Int) * (o.net q + (o.slope : Int) * y) := by
    simp only [pwl_linear, Int.natCast_add, Int.natCast_mul, Int.mul_add,
      Int.mul_left_comm (o.slope : Int)]
    rw [Int.add_assoc, Int.add_left_comm ((b : Int) * o.net q), ← Int.add_assoc]
  have combined : ((a*d+b*d : Nat) : Int) * o.intercept =
      (a : Int) * (d * o.intercept) + (b : Int) * (d * o.intercept) := by
    rw [Int.natCast_add,Int.add_mul,Int.natCast_mul,Int.natCast_mul,Int.mul_assoc,Int.mul_assoc]
  rw [flowResponse,decide_eq_true_eq,linear,combined,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc]
  refine ⟨Nat.add_le_add (Nat.mul_le_mul_left a left.1) (Nat.mul_le_mul_left b right.1),?_⟩
  rcases same with eq | ⟨l,r⟩
  · subst y
    constructor
    · intro pos
      have xp : 0 < x := by
        rcases Nat.eq_zero_or_pos x with z | h
        · rw [z,Nat.mul_zero,Nat.mul_zero,Nat.zero_add] at pos
          exact False.elim (Nat.lt_irrefl _ pos)
        · exact h
      exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left (left.2.1 xp) (Int.natCast_nonneg _))
        (Int.mul_le_mul_of_nonneg_left (right.2.1 xp) (Int.natCast_nonneg _))
    · intro room
      have xr : x < d * o.cap := Nat.lt_of_not_ge fun full => Nat.not_lt_of_ge
        (Nat.add_le_add (Nat.mul_le_mul_left a full) (Nat.mul_le_mul_left b full)) room
      exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left (left.2.2 xr) (Int.natCast_nonneg _))
        (Int.mul_le_mul_of_nonneg_left (right.2.2 xr) (Int.natCast_nonneg _))
  · rw [l,r]
    exact ⟨fun _ => Int.le_refl _,fun _ => Int.le_refl _⟩

private theorem pwl_interior {a b x y cap : Nat} (ha : 0 < a) (hb : 0 < b)
    (left : x ≤ cap) (right : y ≤ cap) (diff : x ≠ y) :
    0 < a*x+b*y ∧ a*x+b*y < a*cap+b*cap := by
  rcases Nat.lt_trichotomy x y with h | h | h
  · exact ⟨Nat.lt_of_lt_of_le (Nat.mul_pos hb (Nat.lt_of_le_of_lt (Nat.zero_le _) h))
      (Nat.le_add_left ..),Nat.lt_of_lt_of_le
      (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le h right) ha) _)
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ right) _)⟩
  · exact False.elim (diff h)
  · exact ⟨Nat.lt_of_lt_of_le (Nat.mul_pos ha (Nat.lt_of_le_of_lt (Nat.zero_le _) h))
      (Nat.le_add_right ..),Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le h left) hb) _)
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ left) _)⟩

theorem flowPwl_rational_crossing {r : PwlCell n} (h : r.brackets book) :
    checkFlowPwlCert book r.solve = true ∧ PwlCrossing book r.solve ∧
    ∀ z, PwlEquilibrium book z → r.solve.den * z.num = z.den * r.solve.num ∧
      ∀ i, r.solve.den * z.fill i = z.den * r.solve.fill i := by
  obtain ⟨hd,ordered,hb,ha,left,right,segments⟩ := h
  have den : 0 < r.solve.den :=
    Nat.lt_of_lt_of_le (Nat.mul_pos ha hd) (Nat.le_add_right ..)
  have price : 0 < r.solve.num :=
    Nat.lt_of_lt_of_le (Nat.mul_pos hb (Nat.lt_of_le_of_lt (Nat.zero_le _) ordered))
      (Nat.le_add_left ..)
  have ok : checkFlowPwlCert book r.solve = true := by
    apply checkFlowPwlCert_iff_equilibrium.mpr
    refine ⟨price,den,?_,fun i => ?_⟩
    · simp only [PwlCell.solve,pwl_linear,BasketSum.add,BasketSum.scale,left,right,
        Int.mul_neg, Int.mul_comm (r.excessBuy : Int) (r.excessSell : Int),Int.add_right_neg]
    · obtain ⟨s,q,l,t,same⟩ := segments i
      exact ⟨s,q,(response_curve _ den q).mp (pwl_segment _ _ _ l t same)⟩
  have diff : ∃ i, r.left i ≠ r.right i := by
    if yes : ∃ i, r.left i ≠ r.right i then exact yes
    else
      have identical : r.left = r.right := funext fun i => by
        if eq : r.left i = r.right i then exact eq
        else exact False.elim (yes ⟨i,eq⟩)
      rw [identical,right] at left
      exact False.elim (Int.ne_of_lt (Int.lt_trans
        (Int.neg_neg_of_pos (Int.natCast_pos.mpr ha)) (Int.natCast_pos.mpr hb)) left)
  obtain ⟨i,different⟩ := diff
  have bounds := (segments i).2.2
  have inter := pwl_interior ha hb (of_decide_eq_true bounds.1).1
    (of_decide_eq_true bounds.2.1).1 different
  have cross : PwlCrossing book r.solve := by
    apply flowPwl_interior_crosses ok i
    simp only [PwlCell.solve,Nat.add_mul,Nat.mul_assoc]
    exact inter
  refine ⟨ok,cross,fun z hz => ?_⟩
  have result := (flowPwl_unique_equilibrium_and_kkt_optimal ok).2.1 z hz
  exact ⟨result.2 cross,result.1⟩

/-- On [4,5] the bid rates are 5/2 and 2, the asks 2 and 3.
The endpoint imbalances 1/2 and −1 give interpolation weights 2 and 1. -/
@[expose] def pwlSampleCell : PwlCell 2 :=
  ⟨2,8,10,fun i => if i.val = 0 then 5 else 4,fun i => if i.val = 0 then 4 else 6,1,2⟩

theorem pwlSampleCell_brackets :
    pwlSampleCell.brackets pwlCrossBook ∧ pwlSampleCell.solve.num = 26 ∧
    pwlSampleCell.solve.den = 6 ∧ (∀ i, pwlSampleCell.solve.fill i = 14) := by
  unfold PwlCell.brackets
  decide

theorem pwlSampleCell_solves :
    checkFlowPwlCert pwlCrossBook pwlSampleCell.solve = true ∧
    pwlSampleCell.solve.den * pwlCrossCert.num = pwlCrossCert.den * pwlSampleCell.solve.num := by
  have root := flowPwl_rational_crossing pwlSampleCell_brackets.1
  exact ⟨root.1,(root.2.2 _ pwl_crossing_witness.1).1⟩

end Aurora.Protocol.DreggFiSpine

end
