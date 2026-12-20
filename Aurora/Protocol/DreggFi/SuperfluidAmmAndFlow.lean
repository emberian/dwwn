module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.DreggFi.LendVault
public import Aurora.Protocol.DreggFi.PwlSettlement
public import Aurora.Protocol.DreggFi.BasketSettlement
public import Aurora.Protocol.DreggFi.DiscoveryPrice
public import Aurora.Protocol.DreggFi.HarbergerSettlement
public import Aurora.Protocol.DreggFi.Orbital
public import Aurora.Protocol.DreggFi.PropVault
import all Aurora.Prelude.Basic
import all Aurora.Protocol.DreggFi.PwlSettlement
import all Aurora.Protocol.DreggFi.FractionalPool

set_option autoImplicit false
set_option backward.match.sparseCases false

public section

namespace Aurora.Protocol.DreggFiSpine

open Aurora.Prelude Aurora.Protocol.CustodyAndDreggFi

/-! # Lending-backed markets

A venue consumes an authenticated lender opening. In the temporary market
view the spending columns are exactly the unstripped senior shares. Only
that field is installed on return. The vault's cash, posted collateral,
debt, junior tranche and strip lots are never available for market debits.
The ledger authenticates the full lender digest, live locks, slot, policies
and signers for the exact operation and atomically replaces all openings.
Projected accounts must never be installed as independently spendable funds.

The lending epoch supplies attested, frozen indices and scenario marks.
Its inventory check is relative to the participating roster. Other
holders and exclusive ownership of the starting claims remain part of
the lending ledger invariant. A sale cannot rely on a new loan or on the
value of its own unfilled order for maintenance margin.
-/

variable {m n S : Nat}

/-- The owner of a locked lot is debited before the clearing price is known.
The approval binds the window and order as well as the amount and expiry. -/
@[expose] def fundSeniorPwl (H : Compress) (e : LendEpoch m S) (s : LendVault m)
    (w : PwlWindow m) (o : PwlOrder) (expiry : Nat) (q : ShareAmount) (keys : List Hash256) :
    Option (LendVault m × Escrow m) :=
  let a := if o.isBuy then w.quote else w.good
  match fundEscrow H e.slot expiry (s.seniorView H) keys a q with
  | some (v, lock) =>
    let z := {s with senior := v.cash}
    if e.marketOpen = true ∧ e.slot ≤ w.start ∧ 0 < o.slope ∧ 0 < o.cap ∧
        w.admits o lock = true ∧ z.healthy e = true ∧
        (∀ i, s.seniorTotal i ≤ (e.after i).seniorShares) then some (z,lock)
    else none
  | none => none

/-- A real lender debit followed by an accepted interest journal.
The full amount of both the remaining inventory and the funded order
participates. The exact numerator remains bounded by the booked liability. -/
theorem funded_market_earns {H : Compress} {e : LendEpoch m S} {s z : LendVault m}
    {w : PwlWindow m} {o : PwlOrder} {expiry : Nat} {q : ShareAmount}
    {keys : List Hash256} {lock : Escrow m} {after : PoolAsset} {b r j : Nat}
    (fund : fundSeniorPwl H e s w o expiry q keys = some (z,lock))
    (journal : (e.after lock.asset).step (.accrue b r j) = some after) :
    let a := lock.asset
    let before := e.after a
    z.wallet = s.wallet ∧ z.strips = s.strips ∧ z.junior = s.junior ∧ z.healthy e = true ∧
    z.senior a + lock.principal = s.senior a ∧
    seniorValueRay after.seniorIndex (z.senior a) =
      seniorValueRay before.seniorIndex (z.senior a) + z.senior a * r ∧
    seniorValueRay after.seniorIndex lock.principal =
      seniorValueRay before.seniorIndex lock.principal + lock.principal * r ∧
    seniorValueRay after.seniorIndex (z.senior a) + seniorValueRay after.seniorIndex lock.principal ≤
      after.seniorDue * ray := by
  unfold fundSeniorPwl at fund
  dsimp only at fund
  split at fund
  · next v l paid =>
    split at fund
    · next checks =>
      cases fund
      obtain ⟨bal, asset, _⟩ := escrow_debited paid
      have same : v.cash lock.asset + lock.principal = s.senior lock.asset := by rw [asset]; exact bal
      have hr : after.seniorIndex = (e.after lock.asset).seniorIndex + r ∧
          after.seniorShares = (e.after lock.asset).seniorShares := by
        rw [PoolAsset.step] at journal
        split at journal
        · cases journal; exact ⟨rfl,rfl⟩
        · cases journal
      obtain ⟨_, _, _, _, _, margin, issuance⟩ := checks
      let early := (e.after lock.asset).seniorIndex
      have rise : early ≤ after.seniorIndex := hr.1.symm ▸ Nat.le_add_right early r
      have grows := superfluid_amm_earns_lending_index early after.seniorIndex
        (v.cash lock.asset) lock.principal (s.senior lock.asset) 0 same.symm rise
      have gap : after.seniorIndex - early = r := by rw [hr.1, Nat.add_sub_cancel_left]
      rw [gap] at grows
      refine ⟨rfl,rfl,rfl,margin,same,grows.2.1,grows.2.2,?_⟩
      · change seniorValueRay after.seniorIndex (v.cash lock.asset) + _ ≤ _
        rw [← seniorValueRay_add, same]
        have cap : s.senior lock.asset ≤ after.seniorShares := by
          rw [hr.2]
          exact Nat.le_trans (Nat.le_add_right ..) (issuance lock.asset)
        exact Nat.le_trans (Nat.mul_le_mul_right _ cap) (divCeil_covers _ ray_pos)
    · cases fund
  · cases fund

/-- Expiry returns the original shares to their current owner even after
a loss or a margin breach. Consumption of the live slot is mandatory. -/
@[expose] def refundSenior (H : Compress) (now : Nat) (s : LendVault m) (l : Escrow m) :=
  (selfRefund H now l (s.seniorView H)).map fun v => {s with senior := v.cash}

theorem refundSenior_exact {H : Compress} {now : Nat} {s z : LendVault m} {l : Escrow m}
    (ok : refundSenior H now s l = some z) (index : Nat) :
    l.expirySlot ≤ now ∧ z.wallet = s.wallet ∧ z.strips = s.strips ∧ z.junior = s.junior ∧
    seniorValueRay index (z.senior l.asset) =
      seniorValueRay index (s.senior l.asset) + seniorValueRay index l.principal := by
  obtain ⟨v,paid,h⟩ := Option.map_eq_some_iff.mp ok
  subst z
  obtain ⟨time,_,_,_,cash⟩ := selfRefund_principal paid
  refine ⟨time,rfl,rfl,rfl,?_⟩
  change seniorValueRay index (v.cash l.asset) = _
  rw [cash, addAt, ite_eq_left rfl, seniorValueRay_add]
  rfl

/-- Settle all portfolio legs against the actual unstripped balances.
Supply is tested with outstanding strips included. -/
@[expose] def seniorBasket (H : Compress) (e : LendEpoch (m+1) S) (slots : Nat)
    (s : Fin n → LendVault (m+1)) (keys : Fin n → List Hash256)
    (book : Fin n → BasketOrder m) (c : BasketCert m n)
    (cash : Fin n → Fin (m+1) → ShareAmount) : Option (Fin n → LendVault (m+1)) :=
  match settleBasket H slots (fun i => (s i).seniorView H) keys book c cash with
  | none => none
  | some v =>
    let z := fun i => {s i with senior := (v i).cash}
    if e.marketOpen = true ∧ (∀ i, (z i).healthy e = true) ∧
        (∀ a, ((List.finRange n).map fun i => (s i).seniorTotal a).sum ≤
          (e.after a).seniorShares) then some z else none

theorem seniorBasket_sound {H : Compress} {e : LendEpoch (m+1) S} {slots : Nat}
    {s z : Fin n → LendVault (m+1)} {keys : Fin n → List Hash256}
    {book : Fin n → BasketOrder m} {c : BasketCert m n} {cash : Fin n → Fin (m+1) → ShareAmount}
    (ok : seniorBasket H e slots s keys book c cash = some z) :
    basketWelfare book c.den c.fill = basketDualValue book c ∧
    (∀ i, (z i).wallet = (s i).wallet ∧ (z i).strips = (s i).strips ∧
      (z i).junior = (s i).junior ∧ (z i).healthy e = true) ∧
    ∀ a, ((List.finRange n).map fun i => (z i).senior a).sum =
      ((List.finRange n).map fun i => (s i).senior a).sum := by
  unfold seniorBasket at ok
  split at ok
  · cases ok
  · next v clear =>
    dsimp only at ok
    split at ok
    · next valid =>
      cases ok
      obtain ⟨_, dual, _, _, _, balance, _⟩ := settled_basket_sound clear
      exact ⟨dual,fun i => ⟨rfl,rfl,rfl,valid.2.1 i⟩,fun a => (balance a).1⟩
    · cases ok

/-- The isolated pool retains its approved boundary policy across swaps. -/
structure IsolatedPool (m : Nat) where
  policy : OrbitalIsolation m
  reserves : Fin m → ShareAmount

@[expose] def isolatedTrade (H : Compress) (e : LendEpoch m S)
    (p : IsolatedPool m) (t : LendVault m) (keys : List Hash256)
    (pool taker : Fin m → ShareAmount) : Option (IsolatedPool m × LendVault m) :=
  let z := {t with senior := taker}
  if checkOrbitalSwap p.policy p.reserves t.senior pool taker = true ∧
      ownerAuthorized H t.wallet keys = true ∧ e.marketOpen = true ∧ z.healthy e = true ∧
      (∀ a, p.reserves a + t.seniorTotal a ≤ (e.after a).seniorShares) then
    some ({p with reserves := pool}, z)
  else none

theorem isolatedTrade_sound {H : Compress} {e : LendEpoch m S} {p q : IsolatedPool m}
    {t u : LendVault m} {keys : List Hash256} {pool taker : Fin m → ShareAmount}
    (ok : isolatedTrade H e p t keys pool taker = some (q,u)) :
    q.policy = p.policy ∧ q.reserves p.policy.bad = p.policy.saturated ∧
    u.senior p.policy.bad = t.senior p.policy.bad ∧
    u.wallet = t.wallet ∧ u.healthy e = true ∧
    ∀ a, p.reserves a + t.seniorTotal a = q.reserves a + u.seniorTotal a := by
  unfold isolatedTrade at ok
  dsimp only at ok
  split at ok
  · next gate =>
    cases ok
    obtain ⟨pin,keep,_,_,balance,_⟩ := orbital_swap_sound gate.1
    refine ⟨rfl,pin,keep,rfl,gate.2.2.2.1,fun a => ?_⟩
    dsimp only [LendVault.seniorTotal]
    rw [← Nat.add_assoc, balance, Nat.add_assoc]
  · cases ok

/-! The public-LP pool is segregated from generic mandate accounts. Only
the taker or LP projects a lender balance. The manager cannot use the
maker as the taker, the exit requires a real claim and both owner quorums,
and the trading phase cannot change the cohort. -/

inductive PropAction (m : Nat) where
  | subscribe (amount : ShareAmount)
  | swap (order : PropOrder m)
  | exit (left right : List PropClaim) (claim : PropClaim)

@[expose] def propAction (H : Compress) (f : PropFrame m n) (p : PropVault m)
    (u : Account m) (ms us : List Hash256) : PropAction m → Option (PropVault m × Account m)
  | .subscribe q => propDeposit H f.slot p u ms us q
  | .swap w => propSwap H f p u ms us w
  | .exit l r c => propRedeem H f.slot p u ms us l r c

/-- The two cones may have different numbers of scenarios. The lender
marks underlying units, the LP stress frame prices shares. The host
authenticates both against the same header and slot. -/
@[expose] def seniorProp (H : Compress) (e : LendEpoch m S) (f : PropFrame m n)
    (p : PropVault m) (u : LendVault m) (ms us : List Hash256) (action : PropAction m) :
    Option (PropVault m × LendVault m) :=
  match propAction H f p (u.seniorView H) ms us action with
  | none => none
  | some (q,t) =>
    let v := {u with senior := t.cash}
    if e.marketOpen = true ∧ e.slot = f.slot ∧ (∀ a, f.header a = e.after a) ∧
        (∀ a, p.pool.cash a + u.seniorTotal a ≤ (e.after a).seniorShares) ∧
        v.healthy e = true then some (q,v) else none

theorem seniorProp_sound {H : Compress} {e : LendEpoch m S} {f : PropFrame m n}
    {p q : PropVault m} {u v : LendVault m} {ms us : List Hash256} {action : PropAction m}
    (ok : seniorProp H e f p u ms us action = some (q,v)) :
    v.wallet = u.wallet ∧ v.strips = u.strips ∧ v.junior = u.junior ∧ v.healthy e = true ∧
    (∀ a, q.pool.cash a + v.seniorTotal a = p.pool.cash a + u.seniorTotal a ∧
      q.pool.cash a + v.seniorTotal a ≤ (e.after a).seniorShares) ∧
    (∀ w, action = .swap w →
      ∃ t : Account m, t.cash = v.senior ∧ PropProtection f p q (u.seniorView H) t ms us w.quote) := by
  unfold seniorProp at ok
  split at ok
  · cases ok
  · next pool t accepted =>
    dsimp only at ok
    split at ok
    · next gate =>
      cases ok
      obtain ⟨_,_,_,backed,margin⟩ := gate
      refine ⟨rfl,rfl,rfl,margin,fun a => ?_,fun w act => ?_⟩
      · have bal : q.pool.cash a + t.cash a = p.pool.cash a + u.senior a := by
          cases action with
          | subscribe amount => exact (propDeposit_funded accepted).2.2.2.2.2.2 a
          | exit l r c => exact ((propRedeem_burn accepted).2.2.2.2.2.2 a).2
          | swap w =>
            have same := (propAmm_no_toxic_drain accepted).conserved (fun _ => 1) a
            simp only [seniorValueRay, Nat.mul_one] at same
            exact same
        dsimp only [LendVault.seniorTotal]
        rw [← Nat.add_assoc, bal, Nat.add_assoc]
        exact ⟨rfl, backed a⟩
      · subst action
        exact ⟨t,rfl,propAmm_no_toxic_drain accepted⟩
    · cases ok

/-- Twenty-six of forty shares back a four-slot bid. Interest on a
quarter-utilized pool raises the whole senior book by 25%. At expiry
all forty shares are again spendable and redeemable for fifty tokens.
The failed alternatives check early exercise and unfunded yield. -/
theorem funded_interest_witness :
  let H : Compress := fun a _ => a
  let keys : ThreeKeyCustody := ⟨⟨1,0,0,0⟩,⟨2,0,0,0⟩,⟨3,0,0,0⟩⟩
  let vault : BonsaiVault := ⟨7,keys,default,default,0,0,0,default⟩
  let wallet := refresh H (⟨vault,fun _ => 0,fun _ => 0,fun _ => 0,0,0,0⟩ : Account 2)
  let u : LendVault 2 := ⟨wallet,fun _ => 40,fun _ => 0,fun _ => none⟩
  let mark : StressVertex 2 := ⟨fun _ => 1,fun _ => 1,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩
  let p : PoolAsset := ⟨75,25,100,0,0,ray,ray,ray⟩
  let e : LendEpoch 2 1 := ⟨fun _ => p,fun _ => p,⟨fun _ => mark⟩,0,10,default⟩
  let enter := fundSeniorPwl H e u ⟨0,1,1,4,5⟩ ⟨true,4,1,4⟩ 6
  let sigs := [keys.ownerKey,keys.peerOrRecoveryKey]
  (match enter 26 sigs, p.step (.accrue ray (ray / 4) 0) with
   | some (v,l), some z =>
     (refundSenior H 6 v l).map fun x =>
       (v.senior 1, l.principal, x.senior 1, z.redeemCash false (x.senior 1), z.seniorDue,
        (refundSenior H 5 v l).isNone)
   | _, _ => none) = some (14,26,40,50,125,true) ∧
  (enter 25 sigs).isNone = true ∧ (enter 26 [keys.programPda]).isNone = true ∧
  (p.step (.accrue 0 (ray / 4) 0)).isNone = true := by decide +kernel

end Aurora.Protocol.DreggFiSpine
end
