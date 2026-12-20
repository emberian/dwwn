module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.DreggFi.ShareAndConeCredit
public import Aurora.Protocol.DreggFi.SuperfluidAmmAndFlow

set_option autoImplicit false
set_option backward.match.sparseCases false

public section
namespace Aurora.Protocol.DreggFiSpine

open Aurora.Prelude Aurora.Protocol.CustodyAndDreggFi

/-! ## Atomic cross-venue composition

A wallet can have an open funded offer and trade its remaining cash in
another venue. All actions read the current wallet roster. Settlement and
local refund consume the same slot. A rejected proposal changes nothing.
Credit roots and public venue balances occupy separate custody domains.
A deployment fixes one launch, registry and oracle policy per ledger. -/

inductive Reservation (m n : Nat) where
  | flow (funds : Escrow m) (good quote : Fin m) (order : FlowOrder) (start grid : Nat)
  | pwl (funds : Escrow m) (window : PwlWindow m) (order : PwlOrder)
  | cover (quote : CoveredQuote m)
  | supplier (funds : Escrow m) (payment : Fin m) (ask : Nat)
  | proposal (e : DecisionLock m n) (claimsVault : UInt64)
  | pending (e : DecisionLock m n) (claimsVault : UInt64)

structure SharedLedger (m k n : Nat) where
  venue : LaunchState m k
  credit : ShareLedger m
  live : Fin k → Option (Reservation m n)

section Shared
variable {m k n : Nat}

@[expose] def Reservation.locked : Reservation m n → Escrow m
  | .flow e .. => e
  | .pwl e .. => e
  | .cover q => q.inventory
  | .supplier e _ _ => e
  | .proposal e _ | .pending e _ => e.funds

@[expose] def SharedLedger.replace (s : SharedLedger m k n) (i : Fin k) (a : Account m) :=
  {s with venue := {s.venue with wallets := fun j => if j = i then a else s.venue.wallets j}}

@[expose] def SharedLedger.setLock (s : SharedLedger m k n) (i : Fin k)
    (v : Option (Reservation m n)) :=
  {s with live := fun j => if j = i then v else s.live j}

@[expose] def supplierBook (s : SharedLedger m k n) (payment : Fin m) :=
  (List.finRange k).filterMap fun i =>
    match s.live i with
    | some (.supplier e a ask) =>
      if a = payment then some (e, ask, s.venue.wallets i) else none
    | _ => none

/-- Hold exactly the limit funding of each order. The venue freezes the
pair, grid, start and key. All accounts in this batch own one live order. -/
@[expose] def orderFunded (e : Escrow m) (good quote : Fin m) (o : FlowOrder) : Bool :=
  decide (good ≠ quote ∧ o.order.orderId = e.vaultId ∧
    e.asset = (if o.order.isBuy then quote else good) ∧
    e.principal = (if o.order.isBuy then (reserveFlow o).2 else (reserveFlow o).1))

@[expose] def liveFlow (s : SharedLedger m k n) (H : Compress) (start now grid : Nat)
    (good quote : Fin m) (book : Fin k → FlowOrder) (i : Fin k) : Bool :=
  match s.live i with
  | some (.flow e a b o first ticks) =>
    e.matchesOwner H (s.venue.wallets i) && orderFunded e a b o && settleOpen now e.expirySlot &&
      decide (a = good ∧ b = quote ∧ o = book i ∧ first = start ∧ ticks = grid)
  | _ => false

@[expose] def settleFlow (s : SharedLedger m k n) (H : Compress) (start now grid : Nat)
    (good quote : Fin m) (book : Fin k → FlowOrder) (c : TwoTickCert) (fills : Fin k → Nat) :
    Option (SharedLedger m k n) :=
  if start < now ∧ (∀ i, liveFlow s H start now grid good quote book i = true) ∧
      checkTwoTickClearing (now - start) grid book c fills = true then
    let issued := fun i =>
      let u := s.venue.wallets i
      let p := issueFlow c (book i) (fills i)
      refresh H {u with cash := addAt (addAt u.cash good p.1) quote p.2}
    some {s with venue := {s.venue with wallets := issued}, live := fun _ => none}
  else none

theorem settled_flow_optimal {H : Compress} {s z : SharedLedger m k n} {start now grid : Nat}
    {good quote : Fin m} {book : Fin k → FlowOrder} {c : TwoTickCert} {fills : Fin k → Nat}
    (ok : settleFlow s H start now grid good quote book c fills = some z) :
    (∀ i, z.live i = none ∧ fills i ≤ (book i).cap (now - start) ∧
      let p := issueFlow c (book i) (fills i)
      (z.venue.wallets i).cash = addAt (addAt (s.venue.wallets i).cash good p.1) quote p.2) ∧
    (∀ den x, RationalCompetitor (now - start) book den x →
      reportedSurplus book x ≤ (den : Int) * reportedSurplus book fills) ∧
    ((List.finRange k).map fun i => ((issueFlow c (book i) (fills i)).1 : Int)).sum =
      ((List.finRange k).map fun i => ((reserveFlow (book i)).1 : Int)).sum ∧
    ((List.finRange k).map fun i => ((issueFlow c (book i) (fills i)).2 : Int)).sum =
      ((List.finRange k).map fun i => ((reserveFlow (book i)).2 : Int)).sum := by
  unfold settleFlow at ok
  split at ok
  · next gate =>
    cases ok
    exact ⟨fun i => ⟨rfl,twoTick_rate gate.2.2 i,rfl⟩,
      twoTick_maximal_surplus gate.2.2,twoTick_funded gate.2.2⟩
  · cases ok

/-! An interval can be cleared once. The current account may differ from
the admission account, so the order stores an escrow and immutable terms.
The same reclaim operation as for a tick order recovers expired claims. -/

@[expose] def SharedLedger.resting (s : SharedLedger m k n) (i : Fin k) : ShareAmount :=
  match s.live i with
  | some r => r.locked.principal
  | none => 0

@[expose] def SharedLedger.held (s : SharedLedger m k n) (a : Fin m) (i : Fin k) : ShareAmount :=
  match s.live i with
  | some r => if a = r.locked.asset then r.locked.principal else 0
  | none => 0

@[expose] def livePwl (s : SharedLedger m k n) (H : Compress) (now : Nat)
    (w : PwlWindow m) (book : Fin k → PwlOrder) (i : Fin k) : Bool :=
  match s.live i with
  | some (.pwl e v o) =>
    e.matchesOwner H (s.venue.wallets i) && settleOpen now e.expirySlot &&
      w.admits (book i) e && decide (w = v ∧ book i = o)
  | _ => false

private theorem livePwl_held {s : SharedLedger m k n} {H : Compress} {now : Nat}
    {w : PwlWindow m} {book : Fin k → PwlOrder} {i : Fin k}
    (live : livePwl s H now w book i = true) (a : Fin m) :
    s.held a i = w.reserved (book i) (s.resting i) a := by
  cases h : s.live i with
  | none => rw [livePwl, h] at live; cases live
  | some r =>
    cases r <;> simp only [livePwl, h, Bool.false_eq_true, Bool.and_eq_true,
      PwlWindow.admits, decide_eq_true_eq] at live
    obtain ⟨_, _, _, _, asset, _⟩ := live.1.2
    simp only [SharedLedger.held, SharedLedger.resting, h, Reservation.locked, asset,
      PwlWindow.reserved]

@[expose] def settleLivePwl (s : SharedLedger m k n) (H : Compress) (now : Nat)
    (w : PwlWindow m) (book : Fin k → PwlOrder) (c : PwlCert k) (d : PwlDelivery k) :
    Option (SharedLedger m k n) :=
  if 0 < k ∧ w.start + w.slots ≤ now ∧ (∀ i, livePwl s H now w book i = true) ∧
      checkPwlDelivery w book c s.resting d = true then
    let wallets := fun i => pwlCreditWallet H w (book i) (s.venue.wallets i)
      (s.resting i) (d.units i) (d.cost i)
    some {s with venue := {s.venue with wallets}, live := fun _ => none}
  else none

/-- All actual wallet and locked claims balance, including uninvolved columns.
Every accepted fill is the welfare optimum, and consumes all funding. -/
theorem settled_pwl_optimal {H : Compress} {s z : SharedLedger m k n} {now : Nat}
    {w : PwlWindow m} {book : Fin k → PwlOrder} {c : PwlCert k} {d : PwlDelivery k}
    (ok : settleLivePwl s H now w book c d = some z) :
    (∀ i, z.live i = none ∧ d.units i ≤ w.slots * (book i).cap ∧
      c.den * d.units i = w.slots * c.fill i ∧ c.den * w.ticks * d.cost i = c.num * d.units i) ∧
    (∀ e y, PwlFeasible book e y → (c.den : Int) * c.den * flowPwlWelfare book e y ≤
      (e : Int) * e * flowPwlWelfare book c.den c.fill) ∧
    ∀ a idx, ((List.finRange k).map fun i =>
      (seniorValueRay idx ((z.venue.wallets i).cash a) : Int)).sum =
      ((List.finRange k).map fun i =>
        (seniorValueRay idx ((s.venue.wallets i).cash a + s.held a i) : Int)).sum := by
  unfold settleLivePwl at ok
  split at ok
  · next gate =>
    cases ok
    obtain ⟨_, _, live, valid⟩ := gate
    obtain ⟨clears, legs⟩ := Bool.and_eq_true_iff.mp valid
    refine ⟨fun i => ⟨rfl, (pwlDelivery_funded valid i).1,
      ((of_decide_eq_true legs).2.2.2 i).2⟩, fun _ _ hy => (
        (flowPwl_unique_equilibrium_and_kkt_optimal clears).2.2 _ _ hy).1, ?_⟩
    intro a idx
    simp only [fun i => livePwl_held (live i) a]
    exact pwlDelivery_wallets valid H _ a idx
  · cases ok

/-- For an actual lending roster the wallet table is a temporary view,
never an extra account balance. Compare original owner keys, identifiers
and the whole projected share vector before installing the output.
The market lock table and lending roster advance atomically. -/
@[expose] def seniorRoster (s : SharedLedger m k n) (u : Fin k → LendVault m)
    (header : SharePoolHeader m) : Bool :=
  decide (((List.finRange k).map fun i => (u i).wallet.vault.vaultId).Nodup ∧
    (∀ i, let x := s.venue.wallets i
          x.vault.vaultId = (u i).wallet.vault.vaultId ∧
          x.vault.custody.ownerKey = (u i).wallet.vault.custody.ownerKey ∧
          ∀ a, x.cash a = (u i).senior a) ∧
    ∀ a, ((List.finRange k).map fun i => (u i).seniorTotal a + s.held a i).sum ≤
      (header a).seniorShares)

@[expose] def settleSeniorPwl {S : Nat} (s : SharedLedger m k n) (H : Compress)
    (e : LendEpoch m S) (u : Fin k → LendVault m) (w : PwlWindow m)
    (book : Fin k → PwlOrder) (c : PwlCert k) (d : PwlDelivery k) :
    Option (SharedLedger m k n × (Fin k → LendVault m)) :=
  match settleLivePwl s H e.slot w book c d with
  | none => none
  | some z =>
    let v := fun i => {u i with senior := (z.venue.wallets i).cash}
    if e.marketOpen = true ∧ seniorRoster s u e.after = true ∧
        (∀ i, (v i).healthy e = true) then some (z,v) else none

theorem settled_senior_pwl {S : Nat} {s z : SharedLedger m k n} {H : Compress}
    {e : LendEpoch m S} {u v : Fin k → LendVault m} {w : PwlWindow m}
    {book : Fin k → PwlOrder} {c : PwlCert k} {d : PwlDelivery k}
    (ok : settleSeniorPwl s H e u w book c d = some (z,v)) :
    (∀ i, z.live i = none ∧ (v i).healthy e = true ∧ (v i).wallet = (u i).wallet ∧
      (v i).junior = (u i).junior ∧ (v i).strips = (u i).strips) ∧
    (∀ den y, PwlFeasible book den y → (c.den : Int) * c.den * flowPwlWelfare book den y ≤
      (den : Int) * den * flowPwlWelfare book c.den c.fill) ∧
    ∀ a idx, ((List.finRange k).map fun i => (seniorValueRay idx ((v i).senior a) : Int)).sum =
      ((List.finRange k).map fun i =>
        (seniorValueRay idx ((u i).senior a + s.held a i) : Int)).sum := by
  unfold settleSeniorPwl at ok
  split at ok
  · cases ok
  · next state clear =>
    dsimp only at ok
    split at ok
    · next valid =>
      cases ok
      obtain ⟨slots, opt, bal⟩ := settled_pwl_optimal clear
      refine ⟨fun i => ⟨(slots i).1, valid.2.2 i, rfl, rfl, rfl⟩, opt, ?_⟩
      intro a idx
      have same (i : Fin k) := ((of_decide_eq_true valid.2.1).2.1 i).2.2 a
      have eq := bal a idx
      simp only [same] at eq
      exact eq
    · cases ok

/-- Settlement cannot substitute a fresh escrow for the registered
owner or silently change the pair, price grid or start time. -/
theorem liveFlow_registered {s : SharedLedger m k n} {H : Compress} {first now grid : Nat}
    {good quote : Fin m} {book : Fin k → FlowOrder} {i : Fin k}
    (ok : liveFlow s H first now grid good quote book i = true) :
    ∃ e, s.live i = some (.flow e good quote (book i) first grid) ∧
      e.matchesOwner H (s.venue.wallets i) = true ∧ orderFunded e good quote (book i) = true ∧
      now < e.expirySlot := by
  unfold liveFlow at ok
  split at ok
  · next e a b o start ticks same =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨owner,funds⟩,time⟩,rfl,rfl,rfl,rfl,rfl⟩ := ok
    exact ⟨e,same,owner,funds,of_decide_eq_true time⟩
  · cases ok

end Shared
end Aurora.Protocol.DreggFiSpine
end
