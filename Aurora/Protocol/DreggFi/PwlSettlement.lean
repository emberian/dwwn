module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.DreggFi.SeniorShares
public import Aurora.Protocol.DreggFi.FlowPwl

set_option autoImplicit false

public section

namespace Aurora.Protocol.DreggFiSpine

open Aurora.Prelude Aurora.Protocol.CustodyAndDreggFi

/-! Settlement for a fixed interval of Flow. The same tick scale applies
to every price and slope. Each owner funds the whole interval before it
starts. In particular a solver cannot shorten it to make a transfer fit.
Rational rates and prices need not be integral. Only the actual delivered
share atoms and payment must be. -/

structure PwlWindow (m : Nat) where
  good : Fin m
  quote : Fin m
  start : Nat
  slots : Nat
  ticks : Nat
  deriving DecidableEq

structure PwlDelivery (n : Nat) where
  units : Fin n → ShareAmount
  cost : Fin n → ShareAmount

variable {m n : Nat}

@[expose] def PwlWindow.funded (w : PwlWindow m) (o : PwlOrder) (budget : ShareAmount) :=
  if o.isBuy then w.slots * o.cap * o.hi ≤ w.ticks * budget
  else w.slots * o.cap ≤ budget

instance (w : PwlWindow m) (o : PwlOrder) (budget : ShareAmount) :
    Decidable (w.funded o budget) := by unfold PwlWindow.funded; split <;> infer_instance

@[expose] def PwlWindow.admits (w : PwlWindow m) (o : PwlOrder) (e : Escrow m) : Bool :=
  decide (w.good ≠ w.quote ∧ 0 < w.slots ∧ 0 < w.ticks ∧
    w.start + w.slots < e.expirySlot ∧ e.asset = (if o.isBuy then w.quote else w.good) ∧
    w.funded o e.principal)

@[expose] def checkPwlDelivery (w : PwlWindow m) (book : Fin n → PwlOrder) (c : PwlCert n)
    (budget : Fin n → ShareAmount) (d : PwlDelivery n) : Bool :=
  checkFlowPwlCert book c && decide (w.good ≠ w.quote ∧ 0 < w.slots ∧ 0 < w.ticks ∧
    ∀ i, w.funded (book i) (budget i) ∧
      c.den * d.units i = w.slots * c.fill i ∧
      (c.den * w.ticks) * d.cost i = c.num * d.units i)

/-- Unspent principal is returned to the live wallet along with the acquisition. -/
@[expose] def PwlWindow.credit (w : PwlWindow m) (o : PwlOrder)
    (budget units cost : ShareAmount) (a : Fin m) : ShareAmount :=
  if a = w.good then (if o.isBuy then units else budget - units)
  else if a = w.quote then (if o.isBuy then budget - cost else cost)
  else 0

@[expose] def PwlWindow.reserved (w : PwlWindow m) (o : PwlOrder)
    (budget : ShareAmount) (a : Fin m) : ShareAmount :=
  if a = (if o.isBuy then w.quote else w.good) then budget else 0

variable {w : PwlWindow m} {book : Fin n → PwlOrder} {c : PwlCert n}
  {budget : Fin n → ShareAmount} {d : PwlDelivery n}

/-- Derive sufficiency from the rate and price bounds. No post-hoc
availability test can clip a fill or manufacture change via subtraction. -/
theorem pwlDelivery_funded (ok : checkPwlDelivery w book c budget d = true) (i : Fin n) :
    d.units i ≤ w.slots * (book i).cap ∧
    (if (book i).isBuy then d.cost i ≤ budget i else d.units i ≤ budget i) := by
  obtain ⟨clears, valid⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_, _, ticks, exacts⟩ := of_decide_eq_true valid
  obtain ⟨funds, quantity, bill⟩ := exacts i
  have pos := (flowPwl_positive clears).2
  obtain ⟨bound, limit⟩ := flowPwl_bounds clears i
  have cap : d.units i ≤ w.slots * (book i).cap := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [quantity, Nat.mul_left_comm c.den]
    exact Nat.mul_le_mul_left w.slots bound
  refine ⟨cap, ?_⟩
  unfold PwlWindow.funded at funds
  split
  · next buy =>
    rw [ite_eq_left buy] at funds
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos pos ticks)
    rw [bill, Nat.mul_assoc c.den]
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ funds)
    cases Nat.eq_zero_or_pos (c.fill i) with
    | inl zero =>
      rw [zero, Nat.mul_zero] at quantity
      rw [(Nat.mul_eq_zero.mp quantity).resolve_left (Nat.ne_of_gt pos), Nat.mul_zero]
      exact Nat.zero_le _
    | inr positive =>
      rw [Nat.mul_comm (w.slots * _), ← Nat.mul_assoc c.den]
      exact Nat.mul_le_mul (limit positive buy) cap
  · next sell =>
    rw [ite_eq_right sell] at funds
    exact Nat.le_trans cap funds

private theorem net_transfer {x y : Fin n → Nat} {u v : Nat}
    (positive : 0 < u) (eq : ∀ i, u * y i = v * x i)
    (balanced : ((List.finRange n).map fun i => (book i).net (x i)).sum = 0) :
    ((List.finRange n).map fun i => (book i).net (y i)).sum = 0 := by
  have h (i : Fin n) : (u : Int) * (book i).net (y i) = (v : Int) * (book i).net (x i) := by
    cases b : (book i).isBuy <;>
      simp only [PwlOrder.net, b, Bool.false_eq_true, ↓reduceIte, Int.mul_neg,
        Int.ofNat_mul_ofNat, eq i]
  apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (Int.natCast_pos.mpr positive))
  rw [Int.mul_zero, ← BasketSum.scale]
  simp only [h, BasketSum.scale, balanced, Int.mul_zero]

/-- Componentwise signed transfers, including non-traded asset columns. -/
theorem pwlDelivery_column (ok : checkPwlDelivery w book c budget d = true) (a : Fin m) :
    ((List.finRange n).map fun i =>
      (w.credit (book i) (budget i) (d.units i) (d.cost i) a : Int)).sum =
    ((List.finRange n).map fun i => (w.reserved (book i) (budget i) a : Int)).sum := by
  obtain ⟨clears, valid⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨pair, _, ticks, exacts⟩ := of_decide_eq_true valid
  have den := (flowPwl_positive clears).2
  have goods := net_transfer den (fun i => (exacts i).2.1) (flowPwl_balanced clears)
  have money := net_transfer (Nat.mul_pos den ticks) (fun i => (exacts i).2.2) goods
  if hg : a = w.good then
    subst a
    have issue (i : Fin n) :
        (w.credit (book i) (budget i) (d.units i) (d.cost i) w.good : Int) =
        (w.reserved (book i) (budget i) w.good : Int) + (book i).net (d.units i) := by
      have enough := (pwlDelivery_funded ok i).2
      cases b : (book i).isBuy <;>
        simp only [b, Bool.false_eq_true, ↓reduceIte] at enough <;>
        simp only [PwlWindow.credit, PwlWindow.reserved, PwlOrder.net, b, pair, Bool.false_eq_true,
          ↓reduceIte, Int.ofNat_zero, Int.zero_add, Int.ofNat_sub enough, Int.sub_eq_add_neg]
    simp only [issue, BasketSum.add, goods, Int.add_zero]
  else if hq : a = w.quote then
    subst a
    have issue (i : Fin n) :
        (w.credit (book i) (budget i) (d.units i) (d.cost i) w.quote : Int) =
        (w.reserved (book i) (budget i) w.quote : Int) - (book i).net (d.cost i) := by
      have enough := (pwlDelivery_funded ok i).2
      cases b : (book i).isBuy <;>
        simp only [b, Bool.false_eq_true, ↓reduceIte] at enough <;>
        simp only [PwlWindow.credit, PwlWindow.reserved, PwlOrder.net, b, hg, Bool.false_eq_true,
          ↓reduceIte, Int.ofNat_zero, Int.zero_add, Int.ofNat_sub enough, Int.sub_eq_add_neg, Int.neg_neg]
    simp only [issue, BasketSum.sub, money, Int.sub_zero]
  else
    have h (i : Fin n) : w.reserved (book i) (budget i) a = 0 := by
      cases side : (book i).isBuy <;>
        simp only [PwlWindow.reserved, side, Bool.false_eq_true, ↓reduceIte, hg, hq]
    simp only [PwlWindow.credit, hg, hq, ↓reduceIte, h]

@[expose] def pwlCreditWallet (H : Compress) (w : PwlWindow m) (o : PwlOrder)
    (s : Account m) (budget units cost : ShareAmount) : Account m :=
  refresh H {s with cash := fun a => s.cash a + w.credit o budget units cost a}

/-- Conservation on current wallets plus escrow. Exact in ray-token
units at *any* senior index, including across loss events. -/
theorem pwlDelivery_wallets (ok : checkPwlDelivery w book c budget d = true)
    (H : Compress) (s : Fin n → Account m) (a : Fin m) (idx : Nat) :
    ((List.finRange n).map fun i => (seniorValueRay idx
      ((pwlCreditWallet H w (book i) (s i) (budget i) (d.units i) (d.cost i)).cash a) : Int)).sum =
    ((List.finRange n).map fun i => (seniorValueRay idx
      ((s i).cash a + w.reserved (book i) (budget i) a) : Int)).sum := by
  have cast (x : Nat) : (seniorValueRay idx x : Int) = (idx : Int) * x := by
    rw [seniorValueRay, Nat.mul_comm, Int.ofNat_mul_ofNat]
  simp only [pwlCreditWallet, refresh, cast, BasketSum.scale, Int.natCast_add,
    BasketSum.add, pwlDelivery_column ok]

/-- Rates 5/2 for four slots at 11/2 ticks. A share costs five ticks.
The buyer spends 11 of 26, the seller delivers 10 of 16. -/
theorem pwlDelivery_fractional_witness :
    let market : PwlWindow 2 := ⟨0, 1, 1, 4, 5⟩
    let orders := fun i : Fin 2 => if i.val = 0 then (⟨true,4,1,4⟩ : PwlOrder) else ⟨false,3,1,4⟩
    let c : PwlCert 2 := ⟨11,2,fun _ => 5⟩
    let funds := fun i : Fin 2 => if i.val = 0 then 26 else 16
    let leg := fun (y : Nat) => (⟨fun _ => 10, fun _ => y⟩ : PwlDelivery 2)
    checkPwlDelivery market orders c funds (leg 11) = true ∧
    checkPwlDelivery market orders c funds (leg 10) = false ∧
    checkPwlDelivery market orders c (fun _ => 25) (leg 11) = false ∧
    market.credit (orders 0) (funds 0) 10 11 1 = 15 ∧
    market.credit (orders 1) (funds 1) 10 11 0 = 6 := by decide

end Aurora.Protocol.DreggFiSpine
end
