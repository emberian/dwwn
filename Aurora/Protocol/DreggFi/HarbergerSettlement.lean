module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.DreggFi.Harberger
public import Aurora.Protocol.DreggFi.LendVault

set_option autoImplicit false
public section

namespace Aurora.Protocol.DreggFiSpine
open Aurora.Prelude Aurora.Protocol.CustodyAndDreggFi Aurora.Proof.LatticeBackends

/-! ## Manager escrow and senior-share settlement

Each manager registers a custody policy. The ledger authenticates its
signers for the exact transaction and replaces all affected openings
together. Quote earnings go directly into free bidding funds. Base
earnings have a separate withdrawal balance. Rent and locked bids are
never available for withdrawal. Pool inventory excludes every manager
balance when pricing a swap, and includes all of them for conservation.
-/

structure ManagedPool (m n : Nat) where
  base : Fin m
  quote : Fin m
  terms : LeaseTerms
  slot : Nat
  keys : Fin n → ThreeKeyCustody
  reserves : Fin m → ShareAmount
  baseFees : Fin n → ShareAmount
  lease : LeaseState n

variable {m n S : Nat}

namespace ManagedPool

@[expose] def signed (p : ManagedPool m n) (i : Fin n) (ks : List Hash256) :=
  (p.keys i).authorizes ks && decide ((p.keys i).ownerKey ∈ ks)

theorem signed_iff (p : ManagedPool m n) (i : Fin n) (ks : List Hash256) :
    p.signed i ks = true ↔
    (p.keys i).authorizes ks = true ∧ (p.keys i).ownerKey ∈ ks := by
  simp only [signed, Bool.and_eq_true, decide_eq_true_eq]

@[expose] def escrow (p : ManagedPool m n) (a : Fin m) :=
  if a = p.base then finSumNat p.baseFees
  else if a = p.quote then leaseTotal p.lease else 0

@[expose] def held (p : ManagedPool m n) (a : Fin m) :=
  p.reserves a + p.escrow a

@[expose] def free (p : ManagedPool m n) (a : Fin m) :=
  if a = p.base then p.baseFees else p.lease.liquid

@[expose] def put (p : ManagedPool m n) (a : Fin m) (v : Fin n → ShareAmount) :=
  if a = p.base then {p with baseFees := v}
  else {p with lease := {p.lease with liquid := v}}

@[expose] def ready (p : ManagedPool m n) (e : LendEpoch m S) (u : LendVault m) :=
  e.marketOpen && leaseTermsOk p.terms && decide (p.slot = e.slot ∧ p.base ≠ p.quote ∧
    ∀ a, p.held a + u.seniorTotal a ≤ (e.after a).seniorShares)

private theorem put_escrow {p : ManagedPool m n} {a : Fin m} {v : Fin n → Nat}
    {x y : Nat} (listed : a = p.base ∨ a = p.quote)
    (eqn : finSumNat v + x = finSumNat (p.free a) + y) (j : Fin m) :
    (p.put a v).escrow j + (if j = a then x else 0) =
      p.escrow j + (if j = a then y else 0) := by
  if h : a = p.base then
    subst a
    simp only [put, free, escrow, ↓reduceIte] at eqn ⊢
    if g : j = p.base then rw [ite_eq_left g, ite_eq_left g, ite_eq_left g, ite_eq_left g]; exact eqn
    else simp only [g, ↓reduceIte]
  else
    have e := listed.resolve_left h
    subst a
    simp only [free, put, escrow, h, ↓reduceIte] at eqn ⊢
    if g : j = p.quote then
      subst j
      simp only [h, ↓reduceIte, leaseTotal, LeaseState.plan]
      rw [Nat.add_right_comm _ _ x, Nat.add_right_comm _ _ x, Nat.add_right_comm _ _ x,
        Nat.add_right_comm _ _ y, Nat.add_right_comm _ _ y, Nat.add_right_comm _ _ y, eqn]
    else simp only [g, ↓reduceIte]

end ManagedPool

/-- A missing or invalid signature discards only the corresponding message.
Even a silent incumbent cannot block the mandatory slot transition. -/
@[expose] def rollManaged (p : ManagedPool m n) (op : LeaseAction n)
    (bidKeys feeKeys : List Hash256) : ManagedPool m n :=
  let b := op.bid.filter fun bid => p.signed bid.seat.manager bidKeys
  let q := op.quote.filter fun msg => p.signed msg.1 feeKeys
  {p with lease := leaseStep p.terms p.lease b q, slot := p.slot + 1}

theorem rollManaged_sound (p : ManagedPool m n) (op : LeaseAction n)
    (bidKeys feeKeys : List Hash256) :
    let z := rollManaged p op bidKeys feeKeys
    z.slot = p.slot + 1 ∧ z.lease.lpAssets = p.lease.lpAssets + seatRent p.lease.active ∧
    ∀ a, z.held a = p.held a := by
  refine ⟨rfl,rfl,fun a => ?_⟩
  simp only [ManagedPool.held, ManagedPool.escrow, rollManaged, amAmm_rent_conserved]

/-- Every fee pair different from the public fallback was authorized by
the manager who actually owns the new slot. -/
theorem rollManaged_fee_authorized (p : ManagedPool m n) (op : LeaseAction n)
    (bidKeys feeKeys : List Hash256) :
    let z := rollManaged p op bidKeys feeKeys
    z.lease.fees = (p.terms.floorBps, p.terms.floorBps) ∨
      ∃ r, z.lease.active = some r ∧ op.quote = some (r.manager, z.lease.fees) ∧
        (p.keys r.manager).authorizes feeKeys = true ∧ (p.keys r.manager).ownerKey ∈ feeKeys := by
  have signed := amAmm_fee_authorized p.terms p.lease
    (op.bid.filter fun b => p.signed b.seat.manager bidKeys)
    (op.quote.filter fun q => p.signed q.1 feeKeys)
  rcases signed with fallback | ⟨r,active,fee⟩
  · exact .inl fallback
  · obtain ⟨msg,auth⟩ := Option.filter_eq_some_iff.mp fee
    exact .inr ⟨r,active,msg,(p.signed_iff ..).mp auth⟩

/-- Fund or withdraw free manager shares from a registered senior account.
Both capabilities must authorize the transfer, including when they coincide. -/
@[expose] def manageFunds (H : Compress) (e : LendEpoch m S) (p : ManagedPool m n)
    (u : LendVault m) (i : Fin n) (a : Fin m) (ks : List Hash256)
    (fund : Bool) (x : ShareAmount) : Option (ManagedPool m n × LendVault m) :=
  let v := if fund then addAt (p.free a) i x else subAt (p.free a) i x
  let z := {u with senior := if fund then subAt u.senior a x else addAt u.senior a x}
  if p.ready e u = true ∧ (a = p.base ∨ a = p.quote) ∧ 0 < x ∧
      x ≤ (if fund then u.senior a else p.free a i) ∧
      ownerAuthorized H u.wallet ks = true ∧ p.signed i ks = true ∧ z.healthy e = true then
    some (p.put a v,z)
  else none

private theorem some_gate {α : Type} {cond : Prop} [Decidable cond] {v w : α}
    (ok : (if cond then some v else none) = some w) : cond ∧ v = w := by
  split at ok
  · next h => exact ⟨h,Option.some.inj ok⟩
  · cases ok

theorem manageFunds_sound {H : Compress} {e : LendEpoch m S} {p q : ManagedPool m n}
    {u z : LendVault m} {i : Fin n} {a : Fin m} {ks : List Hash256}
    {fund : Bool} {x : ShareAmount} (ok : manageFunds H e p u i a ks fund x = some (q,z)) :
    z.wallet = u.wallet ∧ z.healthy e = true ∧ p.signed i ks = true ∧
    q.lease.calendar = p.lease.calendar ∧ q.lease.tailBid = p.lease.tailBid ∧
    q.lease.lpAssets = p.lease.lpAssets ∧
    ∀ j, q.held j + z.seniorTotal j = p.held j + u.seniorTotal j := by
  unfold manageFunds at ok
  dsimp only at ok
  obtain ⟨h, eqn⟩ := some_gate ok
  cases eqn
  · obtain ⟨_,listed,_,paid,_,signed,healthy⟩ := h
    refine ⟨rfl, healthy, signed, ?_, ?_, ?_, fun j => ?_⟩
    · unfold ManagedPool.put; split <;> rfl
    · unfold ManagedPool.put; split <;> rfl
    · unfold ManagedPool.put; split <;> rfl
    have reserves (v : Fin n → Nat) : (p.put a v).reserves = p.reserves := by
      unfold ManagedPool.put; split <;> rfl
    simp only [ManagedPool.held, reserves, LendVault.seniorTotal,
      Nat.add_assoc, Nat.add_left_cancel_iff]
    rw [← Nat.add_assoc, ← Nat.add_assoc (p.escrow j)]
    apply congrArg (fun k => k + lockedShares (u.strips j))
    cases fund with
    | true =>
      simp only [↓reduceIte] at paid ⊢
      have hh := ManagedPool.put_escrow (x := 0) listed (lease_liquid_credit (p.free a) i x) j
      if eq : j = a then
        subst j
        simp only [↓reduceIte, Nat.add_zero] at hh
        rw [hh]
        simp only [↓reduceIte, subAt, Nat.add_assoc, Nat.add_sub_of_le paid]
      else simp only [eq, ↓reduceIte, Nat.add_zero, subAt] at hh ⊢; rw [hh]
    | false =>
      have hh := ManagedPool.put_escrow (y := 0) listed (lease_liquid_debit (p.free a) i x paid) j
      if eq : j = a then
        subst j
        simp only [↓reduceIte, Nat.add_zero] at hh
        simp only [Bool.false_eq_true, ↓reduceIte, addAt]
        rw [Nat.add_comm (u.senior a), ← Nat.add_assoc, hh]
      else simp only [eq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, addAt] at hh ⊢; rw [hh]

namespace ManagedPool

@[expose] def rebate (p : ManagedPool m n) (a : Fin m) (f : LeaseFill n) :=
  match f.manager with
  | none => p
  | some i => p.put a (addAt (p.free a) i f.payout)

private theorem rebate_escrow {p : ManagedPool m n} {a : Fin m} {f : LeaseFill n}
    (listed : a = p.base ∨ a = p.quote) (empty : f.manager = none → f.payout = 0)
    (j : Fin m) :
    (p.rebate a f).escrow j = p.escrow j + (if j = a then f.payout else 0) := by
  unfold rebate
  cases hm : f.manager with
  | none => simp only [empty hm, ite_self, Nat.add_zero]
  | some i =>
    have h := put_escrow (x := 0) listed (lease_liquid_credit (p.free a) i f.payout) j
    simpa only [ite_self,Nat.add_zero] using h

@[expose] def payAsset (p : ManagedPool m n) (buy : Bool) := if buy then p.quote else p.base
@[expose] def getAsset (p : ManagedPool m n) (buy : Bool) := if buy then p.base else p.quote

@[expose] def deliver (p : ManagedPool m n) (u : LendVault m)
    (a b : Fin m) (f : LeaseFill n) : ManagedPool m n × LendVault m :=
  ({p.rebate a f with reserves := fun j =>
      if j = a then f.poolIn else if j = b then f.poolOut else p.reserves j},
    {u with senior := fun j =>
      if j = a then f.clientIn else if j = b then f.clientOut else u.senior j})

private theorem deliver_funded {p : ManagedPool m n} {u : LendVault m} {a b : Fin m}
    {f : LeaseFill n} (listed : a = p.base ∨ a = p.quote)
    (empty : f.manager = none → f.payout = 0)
    (pay : f.poolIn + f.payout + f.clientIn = p.reserves a + u.senior a)
    (get : f.poolOut + f.clientOut = p.reserves b + u.senior b) (j : Fin m) :
    let z := p.deliver u a b f
    z.1.held j + z.2.seniorTotal j = p.held j + u.seniorTotal j := by
  have h := rebate_escrow listed empty j
  change (_ + (p.rebate a f).escrow j) + (_ + lockedShares (u.strips j)) =
    (p.reserves j + p.escrow j) + (u.senior j + lockedShares (u.strips j))
  rw [h, ← Nat.add_assoc, ← Nat.add_assoc (p.reserves j + p.escrow j)]
  apply congrArg (fun k => k + lockedShares (u.strips j))
  dsimp only [deliver]
  if ha : j = a then
    subst j
    simp only [↓reduceIte]
    rw [Nat.add_left_comm f.poolIn, Nat.add_assoc (p.escrow a),
      pay, Nat.add_left_comm, Nat.add_assoc]
  else
    simp only [ha, ↓reduceIte, Nat.add_zero]
    if hb : j = b then
      subst j
      simp only [↓reduceIte]
      rw [Nat.add_comm f.poolOut, Nat.add_assoc, get, Nat.add_left_comm, Nat.add_assoc]
    else simp only [hb, ↓reduceIte]

end ManagedPool

/-- The manager receives an immediately spendable internal credit. A
manager trading its own account consequently recovers its trading fee. -/
@[expose] def managedSwap (H : Compress) (e : LendEpoch m S) (p : ManagedPool m n)
    (u : LendVault m) (ks : List Hash256) (buy : Bool) (gross out : ShareAmount) :
    Option (ManagedPool m n × LendVault m) :=
  let a := p.payAsset buy
  let b := p.getAsset buy
  let fee := p.lease.bps buy
  match leaseSwap p.lease buy (p.reserves a) (p.reserves b) (u.senior a) (u.senior b) gross out with
  | none => none
  | some f =>
    let z := p.deliver u a b f
    if p.ready e u = true ∧ ownerAuthorized H u.wallet ks = true ∧ z.2.healthy e = true ∧
        p.terms.floorBps ≤ fee ∧ fee ≤ p.terms.capBps then some z else none

theorem managedSwap_sound {H : Compress} {e : LendEpoch m S} {p q : ManagedPool m n}
    {u z : LendVault m} {ks : List Hash256} {buy : Bool} {gross out : ShareAmount}
    (ok : managedSwap H e p u ks buy gross out = some (q,z)) :
    let a := p.payAsset buy
    let b := p.getAsset buy
    z.wallet = u.wallet ∧ z.healthy e = true ∧
    p.reserves a * p.reserves b ≤ q.reserves a * q.reserves b ∧
    p.terms.floorBps ≤ p.lease.bps buy ∧ p.lease.bps buy ≤ p.terms.capBps ∧
    ∀ j, q.held j + z.seniorTotal j = p.held j + u.seniorTotal j := by
  unfold managedSwap at ok
  dsimp only at ok
  split at ok
  · cases ok
  · next f cleared =>
    obtain ⟨gate, eqn⟩ := some_gate ok
    cases eqn
    obtain ⟨ready,_,health,low,high⟩ := gate
    have distinct := (of_decide_eq_true (Bool.and_eq_true_iff.mp ready).2).2.1
    have pair : p.getAsset buy ≠ p.payAsset buy := by
      cases buy
      · exact Ne.symm distinct
      · exact distinct
    have listed : p.payAsset buy = p.base ∨ p.payAsset buy = p.quote := by
      cases buy
      · exact .inl rfl
      · exact .inr rfl
    obtain ⟨_,paid,left,right,product,_⟩ := amAmm_swap_funded cleared
    refine ⟨rfl, health, ?_, low, high,
      ManagedPool.deliver_funded listed (fun h => by rw [paid,h]; rfl) left right⟩
    simp only [pair, ↓reduceIte]
    exact product

/-- A manager locks six shares, wins two prepaid slots and trades against
its own pool. Two input shares return as fee credit, while its first
three-share rent goes exclusively to passive LPs at the next boundary. -/
theorem managed_roundtrip_witness (H : Compress) :
    let c : ThreeKeyCustody := ⟨⟨1,0,0,0⟩,⟨2,0,0,0⟩,⟨3,0,0,0⟩⟩
    let ks := [c.ownerKey,c.peerOrRecoveryKey]
    let v : BonsaiVault := ⟨1,c,default,default,0,0,0,default⟩
    let w := refresh H (⟨v,fun _ => 0,fun _ => 0,fun _ => 0,0,0,0⟩ : Account 2)
    let u : LendVault 2 := ⟨w,fun i => if i.val = 0 then 0 else 106,fun _ => 0,fun _ => none⟩
    let mark : StressVertex 2 := ⟨fun _ => 1,fun _ => 1,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩
    let pool : SharePoolHeader 2 := fun _ => ⟨300,0,300,0,0,ray,ray,ray⟩
    let e : LendEpoch 2 1 := ⟨pool,pool,⟨fun _ => mark⟩,0,5,default⟩
    let t : LeaseTerms := ⟨1,1,10,100,300⟩
    let p : ManagedPool 2 1 :=
      ⟨0,1,t,0,fun _ => c,fun _ => 100,fun _ => 0,startLease t (fun _ => 0) 0⟩
    let q := p.put 1 (addAt (p.free 1) 0 6)
    let z := {u with senior := subAt u.senior 1 6}
    let a : LeaseAction 1 := ⟨some ⟨⟨0,3⟩,2⟩,some (0,200,300)⟩
    let r := rollManaged q a ks ks
    manageFunds H e p u 0 1 ks true 6 = some (q,z) ∧
    (managedSwap H {e with slot := 1} r z ks true 100 49).map (fun pair =>
      let next := rollManaged pair.1 ⟨none,none⟩ [] []
      (next.lease.liquid 0, next.lease.lpAssets, pair.2.senior 0, pair.2.senior 1)) =
      some (2,3,49,0) := by
  intro c ks v w u mark pool e t p q z a r
  have auth : c.authorizes ks = true ∧ c.ownerKey ∈ ks := by
    simp only [ThreeKeyCustody.authorizes, ThreeKeyCustody.valid, c, ks, Bool.and_eq_true,
      decide_eq_true_eq, List.mem_cons, List.not_mem_nil, ne_eq, Hash256.mk.injEq]
    decide
  have signed : ownerAuthorized H w ks = true := by
    rw [ownerAuthorized, accountOk_refresh]
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,auth.1⟩, decide_eq_true auth.2⟩
  have ms : p.signed 0 ks = true := (p.signed_iff ..).mpr auth
  have live (i : Nat) (h : i < 5) : ({e with slot := i} : LendEpoch 2 1).marketOpen = true := by
    rw [LendEpoch.marketOpen, decide_eq_true_eq]
    have safe : (⟨300,0,300,0,0,ray,ray,ray⟩ : PoolAsset).solvent := by decide +kernel
    exact ⟨h,fun _ => ⟨rfl,safe,ray_pos⟩⟩
  constructor
  · unfold manageFunds
    dsimp only
    rw [show ownerAuthorized H u.wallet ks = true from signed, ms]
    apply ite_eq_left
    refine ⟨?_,.inr rfl,by decide,of_decide_eq_true rfl,rfl,rfl,?_⟩
    · rw [ManagedPool.ready,show e.marketOpen = true from live 0 (by decide)]
      rfl
    · dsimp +instances only [LendVault.healthy, LendVault.fundedLong, e, pool, mark, u, w, refresh]
      decide +kernel
  · have eqr : r = {q with lease := leaseStep t q.lease a.bid a.quote, slot := 1} := by
      simp only [r, rollManaged, a, Option.filter, show q.signed 0 ks = true from ms, ↓reduceIte]
      rfl
    rw [eqr]
    unfold managedSwap
    dsimp only
    rw [show ownerAuthorized H z.wallet ks = true from signed]
    have fill : leaseSwap (leaseStep t q.lease a.bid a.quote) true 100 100 100 0 100 49 =
        some ⟨198,51,0,49,some 0,2⟩ := by
      dsimp +instances only [t, q, p, c, a]
      unfold leaseSwap
      dsimp only
      rw [ite_eq_left (by decide +kernel)]
      simp only [Option.some.injEq, LeaseFill.mk.injEq]
      decide +kernel
    split
    · next h => cases (h.symm.trans fill)
    · next f h =>
      cases Option.some.inj (h.symm.trans fill)
      rw [ite_eq_left (by
        refine ⟨?_,rfl,?_,of_decide_eq_true rfl,of_decide_eq_true rfl⟩
        · rw [ManagedPool.ready,live 1 (by decide)]
          rfl
        · dsimp +instances only [LendVault.healthy, LendVault.fundedLong, ManagedPool.deliver,
            e, pool, mark, z, u, w, refresh, p, q, t, c, a]
          decide +kernel)]
      rfl

end Aurora.Protocol.DreggFiSpine
end
