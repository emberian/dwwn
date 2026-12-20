module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.DreggFi.Multilateral
public import Aurora.Protocol.DreggFi.SeniorShares

set_option autoImplicit false

public section

namespace Aurora.Protocol.DreggFiSpine

open Aurora.Prelude

/-! ## Atomic basket settlement

Asset zero is the payment share, and asset `a.succ` is the share for
portfolio row `a`. The venue binds an ordered roster of distinct vaults,
a signed order per vault, the duration and a common asset registry.
A fractional solution may require a longer duration or finer units to
settle exactly. The solver supplies natural post-balances. Signed equations
check the entire transition before any refreshed account is returned.
No division or per-trader rounding is used.
-/

variable {m n : Nat}

/-- A basket leg integrates the certified rate over the batch. The
numeraire payment has two denominator factors, one for the rate and one
for the price. Signed costs allow receiving cash for a short portfolio. -/
@[expose] def basketLeg (slots : Nat) (o : BasketOrder m) (d x : Nat)
    (p : Fin m → Int) (before after : Fin (m+1) → ShareAmount) : Bool :=
  decide ((d : Int) * d * ((after 0 : Int) - before 0) =
      -(slots : Int) * (o.cost p * (x : Int)) ∧
    ∀ a : Fin m, (d : Int) * ((after a.succ : Int) - before a.succ) =
      (slots : Int) * (o.weight a * (x : Int)))

/-- The adapter verifies signatures against the exact batch and installs
the returned accounts together. Each debit is an equation on available
share balances. Posted collateral and borrowings cannot fund a leg. -/
@[expose] def settleBasket (H : Compress) (slots : Nat) (s : Fin n → Account (m+1))
    (sigs : Fin n → List Hash256) (book : Fin n → BasketOrder m) (c : BasketCert m n)
    (cash : Fin n → Fin (m+1) → ShareAmount) : Option (Fin n → Account (m+1)) :=
  if checkMultilateralKktCert book c = true ∧ 0 < slots ∧
      ((List.finRange n).map fun i => (s i).vault.vaultId).Nodup ∧
      ∀ i, ownerAuthorized H (s i) (sigs i) = true ∧
        basketLeg slots (book i) c.den (c.fill i) c.price (s i).cash (cash i) = true then
    some fun i => refresh H {s i with cash := cash i}
  else none

private theorem castShareSum (f : Fin n → ShareAmount) (is : List (Fin n)) :
    ((is.map f).sum : Int) = (is.map fun i => (f i : Int)).sum := by
  induction is with
  | nil => rfl
  | cons _ _ ih => rw [List.map_cons, List.sum_cons, Int.natCast_add, ih]; rfl

private theorem basketColumn (old new : Fin n → ShareAmount) (k t : Int) (f : Fin n → Int)
    (nz : k ≠ 0) (balanced : ((List.finRange n).map f).sum = 0)
    (leg : ∀ i, k * ((new i : Int) - old i) = t * f i) :
    ((List.finRange n).map new).sum = ((List.finRange n).map old).sum := by
  apply Int.ofNat_inj.mp
  rw [castShareSum, castShareSum]
  apply Int.eq_of_sub_eq_zero
  apply Int.eq_of_mul_eq_mul_left nz
  rw [← BasketSum.sub, ← BasketSum.scale]
  simp only [leg]
  rw [BasketSum.scale, balanced, Int.mul_zero, Int.mul_zero]

@[expose] def basketHoldings {r : Nat} (w : Fin n → Account r) (a : Fin r) : ShareAmount :=
  ((List.finRange n).map fun i => (w i).cash a).sum

/-- Accepted transfers conserve the actual cash columns, including the
payment share. The same equality holds in exact token numerators under
any common lending index. Welfare is over rates and the original book,
even when a competing rational allocation cannot settle in these units. -/
theorem settled_basket_sound {H : Compress} {slots : Nat} {s z : Fin n → Account (m+1)}
    {sigs : Fin n → List Hash256} {book : Fin n → BasketOrder m} {c : BasketCert m n}
    {cash : Fin n → Fin (m+1) → ShareAmount}
    (ok : settleBasket H slots s sigs book c cash = some z) :
    BasketFeasible book c.den c.fill ∧ basketWelfare book c.den c.fill = basketDualValue book c ∧
    0 < slots ∧
    ((List.finRange n).map fun i => (s i).vault.vaultId).Nodup ∧
    (∀ i, ownerAuthorized H (s i) (sigs i) = true ∧ accountOk H (z i) = true ∧
      z i = refresh H {s i with cash := cash i} ∧
      basketLeg slots (book i) c.den (c.fill i) c.price (s i).cash (z i).cash = true) ∧
    (∀ a, basketHoldings z a = basketHoldings s a ∧
      ∀ index, seniorValueRay index (basketHoldings z a) =
        seniorValueRay index (basketHoldings s a)) ∧
    ∀ e y, BasketFeasible book e y →
      (c.den : Int) * c.den * basketWelfare book e y ≤
        (e : Int) * e * basketWelfare book c.den c.fill := by
  unfold settleBasket at ok
  split at ok
  · next valid =>
    cases ok
    obtain ⟨clear, elapsed, ids, legs⟩ := valid
    have feasible := checkMultilateralKktCert.feasible clear
    have nz := Int.ne_of_gt (Int.natCast_pos.mpr feasible.1)
    refine ⟨feasible, multilateral_zeroGap clear, elapsed, ids, fun i =>
      ⟨(legs i).1, accountOk_refresh _ _, rfl, (legs i).2⟩, ?_,
      fun _ _ h => (multilateral_kkt_zeroGap_implies_globalOptimum clear h).1⟩
    intro a
    suffices bal : ((List.finRange n).map fun i => cash i a).sum = basketHoldings s a from
      ⟨bal, fun index => congrArg (seniorValueRay index) bal⟩
    cases a using Fin.cases with
    | zero =>
      exact basketColumn _ _ _ (-(slots : Int)) _ (Int.mul_ne_zero nz nz)
        (basket_cost_cancels book c.fill c.price feasible.2.1)
        (fun i => (of_decide_eq_true (legs i).2).1)
    | succ a =>
      exact basketColumn _ _ _ (slots : Int) _ nz (feasible.2.1 a)
        (fun i => (of_decide_eq_true (legs i).2).2 a)
  · cases ok

/-- Across two slots, each account delivers three shares of its old
asset and receives three of the next. The B→C account receives six
payment shares, exactly the two three-share bills on the other legs. -/
theorem basket_ring_funded (H : Compress) :
    let keys : ThreeKeyCustody := ⟨⟨0,0,0,0⟩,⟨1,0,0,0⟩,⟨2,0,0,0⟩⟩
    let sigs := fun _ : Fin 3 => [keys.ownerKey, keys.peerOrRecoveryKey]
    let w := fun i : Fin 3 =>
      let v : BonsaiVault := ⟨i.val.toUInt64,keys,default,default,0,0,0,default⟩
      let cash := fun a : Fin 4 => if a = 0 then 10 else if a = i.succ then 3 else 0
      refresh H (⟨v,cash,fun _ => 0,fun _ => 0,0,0,0⟩ : Account 4)
    let cash := fun (i : Fin 3) (a : Fin 4) =>
      if a = 0 then (if i = 1 then 16 else 7) else if a = (i + 1).succ then 3 else 0
    settleBasket H 2 w sigs basketRing basketRingCert cash =
      some (fun i => refresh H {w i with cash := cash i}) ∧
    settleBasket H 1 w sigs basketRing basketRingCert cash = none := by
  intro keys sigs w cash
  have valid : keys.valid = true := by
    rw [ThreeKeyCustody.valid, decide_eq_true_eq]
    exact ⟨fun e => absurd (congrArg Hash256.w0 e) (by decide : (0 : UInt64) ≠ 1),
      fun e => absurd (congrArg Hash256.w0 e) (by decide : (0 : UInt64) ≠ 2),
      fun e => absurd (congrArg Hash256.w0 e) (by decide : (1 : UInt64) ≠ 2)⟩
  have signed (i : Fin 3) : ownerAuthorized H (w i) (sigs i) = true := by
    rw [ownerAuthorized, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨accountOk_refresh _ _, (parties_quorum (w i).vault valid).2⟩,
      List.mem_cons_self⟩
  constructor
  · unfold settleBasket
    apply ite_eq_left
    refine ⟨basket_ring_accepted.1, by decide, ?_, fun i => ⟨signed i, ?_⟩⟩
    · exact (show [(0 : UInt64), 1, 2].Nodup by decide)
    · dsimp only [w, refresh, cash]
      decide +revert
  · unfold settleBasket
    apply ite_eq_right
    intro h
    have bad := (h.2.2.2 0).2
    dsimp only [w, refresh, cash] at bad
    exact absurd bad (by decide)

end Aurora.Protocol.DreggFiSpine

end
