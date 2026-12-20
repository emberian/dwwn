module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.DreggFi.DarkVenues

set_option autoImplicit false
public section

namespace Aurora.Protocol.DreggFiSpine

open Aurora.Prelude Aurora.Protocol.CustodyAndDreggFi

/-! A share market lists senior claims as assets in the account registry.
One atom in a listed cash column or its escrow is one share atom. The
underlying cash column has a distinct asset id. Only the lender mints or
redeems. Moving shares never rounds the individual claims to token units. -/

abbrev ShareAmount := Nat

/-- Exact token numerator. Keep the common ray denominator through settlement. -/
@[expose] def seniorValueRay (index : Nat) (shares : ShareAmount) := shares * index

theorem seniorValueRay_add (index : Nat) (x y : ShareAmount) :
    seniorValueRay index (x + y) = seniorValueRay index x + seniorValueRay index y :=
  Nat.add_mul x y index

theorem senior_earns (early late : Nat) (q : ShareAmount) (h : early ≤ late) :
    seniorValueRay late q = seniorValueRay early q + q * (late - early) := by
  unfold seniorValueRay
  rw [← Nat.mul_add, Nat.add_sub_of_le h]

/-- The exact gain for an asset column, including the full resting reserve
and the full funded order. A change in allocation cannot change the claim.
Loss epochs still obey conservation at their current index. -/
theorem superfluid_amm_earns_lending_index (early late : Nat)
    (reserve resting reserve' resting' : ShareAmount)
    (balanced : reserve' + resting' = reserve + resting) (growth : early ≤ late) :
    seniorValueRay late reserve' + seniorValueRay late resting' =
      seniorValueRay late reserve + seniorValueRay late resting ∧
    seniorValueRay late reserve = seniorValueRay early reserve + reserve * (late - early) ∧
    seniorValueRay late resting = seniorValueRay early resting + resting * (late - early) := by
  refine ⟨?_, senior_earns _ _ _ growth, senior_earns _ _ _ growth⟩
  rw [← seniorValueRay_add, balanced, seniorValueRay_add]

section
variable {m : Nat} {H : Compress} {now expiry : Nat} {s z : Account m}
  {keys : List Hash256} {a : Fin m} {q : ShareAmount} {e : Escrow m}

/-- Funding moves the whole interest-bearing position, even if the lender
changes the index between admission and the observation. -/
theorem senior_escrow_debited
    (h : fundEscrow H now expiry s keys a q = some (z,e)) (index : Nat) :
    e.asset = a ∧ seniorValueRay index (z.cash a) + seniorValueRay index e.principal =
      seniorValueRay index (s.cash a) := by
  obtain ⟨bal, same, _⟩ := escrow_debited h
  exact ⟨same, by rw [← seniorValueRay_add, bal]⟩

theorem senior_escrow_expired (h : selfRefund H now e s = some z)
    (early late : Nat) (growth : early ≤ late) :
    e.expirySlot ≤ now ∧ seniorValueRay late (z.cash e.asset) =
      seniorValueRay late (s.cash e.asset) +
        (seniorValueRay early e.principal + e.principal * (late - early)) := by
  obtain ⟨time, _, _, _, cash⟩ := selfRefund_principal h
  refine ⟨time, ?_⟩
  rw [cash, addAt, ite_eq_left rfl, seniorValueRay_add, ← senior_earns _ _ _ growth]

/-- A share-denominated swap conserves each underlying claim separately at
any index, independently of the maker's curve and the execution price. -/
theorem senior_swap_conserves {t u : Account m} {marks : Fin m → Nat}
    {p : MandateSpec} {ts : List Hash256} {quote : MandateQuote m}
    (h : mandateSwap H now marks p s t keys ts quote = some (z,u))
    (idx : Fin m → Nat) (i : Fin m) :
    seniorValueRay (idx i) (z.cash i) + seniorValueRay (idx i) (u.cash i) =
      seniorValueRay (idx i) (s.cash i) + seniorValueRay (idx i) (t.cash i) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bal⟩ :=
    mandate_breach_unconstructable h
  rw [← seniorValueRay_add, bal i, seniorValueRay_add]
end

theorem senior_transfer_witness :
    103 + 7 = (100 + 10 : ShareAmount) ∧ (100 : Nat) ≤ 103 ∧
    seniorValueRay 103 103 + seniorValueRay 103 7 = 11000 + 330 := by decide

end Aurora.Protocol.DreggFiSpine
end
