module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.DreggFi.LendBatch
public import Aurora.Protocol.DreggFi.ConeLiquidation
public import Aurora.Protocol.DreggFi.CreditCompartment

set_option autoImplicit false

public section

namespace Aurora.Protocol.DreggFiSpine

open Aurora.Prelude
open Aurora.Protocol.CustodyAndDreggFi
open Aurora.Proof.LatticeBackends

open Aurora.Proof.PresSquares

/-!
# Indexed credit settlement

The live credit state consists only of pool totals, an authenticated vault
index, the rate cursor per asset, and prepaid backstop inventory. An epoch
consumes the current header. No proposer can select its own proof verifier,
earlier pool image or oracle. A deployment supplies the verification keys,
clock, attested marks, settled rate book and signature recovery in SharePolicy.
-/

structure ShareLedger (m : Nat) where
  header : SharePoolHeader m
  roots : VaultIndex
  domain : Hash256
  through : Fin m → Nat
  backstop : Fin m → Nat
  backstopKeys : ThreeKeyCustody

/-- A funded book has a single public contra account. Issuing its receipt
requires both the seller's committed mandate and the contra quorum. -/
structure SaleTicket (m : Nat) where
  id : UInt64
  previous : Hash256
  successor : Hash256
  good : Fin m
  quote : Fin m
  sold : Nat
  proceeds : Nat
  bookRoot : Hash256
  deriving DecidableEq

structure SaleOpening (m k : Nat) where
  lender : LendVault m
  sale : ConeSale m k
  signatures : List UInt8

variable {κ m S r d k : Nat}

@[expose] def saleWire (x : ConeSale m k) : Bool :=
  let b := x.band
  decide (k < 2^128 ∧ x.grid < 2^128 ∧ x.proceeds < 2^128 ∧ b.maxRatePerSlot < 2^128 ∧
    b.limitPrice < 2^128 ∧ b.crit.natAbs < 2^128 ∧ b.warn.natAbs < 2^128 ∧
    x.cert.priceTick < 2^128 ∧ x.cert.refTick < 2^128 ∧ x.cert.volume < 2^128 ∧
    x.cert.gridSize < 2^128 ∧ ∀ i, (x.book i).order.limitPrice < 2^128 ∧
      (x.book i).order.quantity < 2^128 ∧ (x.book i).maxRatePerSlot < 2^128 ∧ x.fills i < 2^128)

@[expose] def saleBookRoot (H : Compress) (x : ConeSale m k) :=
  let c := x.cert
  let bindWords := fun (h : Hash256) (xs : List Nat) => xs.foldl (fun a n => H a (natDigest H n)) h
  (List.finRange k).foldl (fun h i =>
    let o := x.book i
    bindWords (H h ⟨o.order.orderId,o.order.revenueCap,o.order.isBuy.toNat.toUInt64,0⟩)
      [o.order.limitPrice,o.order.quantity,o.maxRatePerSlot,x.fills i])
    (bindWords ⟨0x53414c4542,1,0,0⟩ [k,x.seller.val,x.grid,c.priceTick,c.refTick,c.volume,c.gridSize])

@[expose] def saleMessage (H : Compress) (e : LendEpoch m S) (t : SaleTicket m) :=
  let terms := [t.good.val,t.quote.val,t.sold,t.proceeds].foldl
    (fun h q => H h (natDigest H q)) (H ⟨0x53414c45,t.id,0,0⟩ t.bookRoot)
  H (H (e.clearingCert H) terms) (H t.previous t.successor)

/-- Every account and every share count used by the auction is derived
from one authenticated opening. A debt write-off also requires exhaustion
of sub-atom senior lots, which could otherwise round to zero in the cone. -/
@[expose] def checkSaleOpening (H : Compress) (auth : RecoverSigners)
    (e : LendEpoch m S) (t : SaleTicket m) (w : SaleOpening m k) : Bool :=
  let x := w.sale
  let u := w.lender
  let long := u.fundedLong e.before
  let p := e.before x.band.quote
  match clearConeSale H e.cone e.before e.slot u.wallet long x with
  | none => false
  | some (v,z) =>
    decide (t = ⟨u.wallet.vault.vaultId,u.digest H,({u with wallet := v} : LendVault m).digest H,
        x.band.good,x.band.quote,x.fills x.seller,x.proceeds,saleBookRoot H x⟩ ∧
      (e.wire && u.wire && wireAccount v && saleWire x) = true ∧
      x.signers = auth (saleMessage H e t) w.signatures ∧
      (x.soft e.cone e.before u.wallet long = true ∨
        p.repayCash (u.wallet.debt x.band.quote) ≤ x.proceeds ∨ ∀ a, u.seniorTotal a = 0) ∧
      ∀ a, e.after a = if a = x.band.quote then z else e.before a)

@[expose] def salePresentation (k : Nat) (H : Compress) (auth : RecoverSigners)
    (e : LendEpoch m S) : PresObj where
  Stmt := SaleTicket m
  Wit _ := SaleOpening m k
  Meaning t := ∃ w : SaleOpening m k, checkSaleOpening H auth e t w = true

/-- Bind the entire bid book and every fill before transferring custody.
Large quantities cannot alias a shorter, signed word. -/
theorem saleOpening_funded {H : Compress} {auth : RecoverSigners} {e : LendEpoch m S}
    {t : SaleTicket m} {w : SaleOpening m k} (ok : checkSaleOpening H auth e t w = true) :
    t.bookRoot = saleBookRoot H w.sale ∧ t.proceeds = w.sale.proceeds ∧
    t.sold = w.sale.fills w.sale.seller ∧ saleWire w.sale = true ∧
    ∀ i, (w.sale.book i).order.limitPrice < 2^128 ∧
      (w.sale.book i).order.quantity < 2^128 ∧ (w.sale.book i).maxRatePerSlot < 2^128 ∧
      w.sale.fills i < 2^128 := by
  unfold checkSaleOpening at ok
  dsimp only at ok
  split at ok
  · cases ok
  · obtain ⟨ht,wire,_,_,_⟩ := of_decide_eq_true ok
    have bounded := (Bool.and_eq_true_iff.mp wire).2
    subst t
    exact ⟨rfl,rfl,rfl,bounded,(of_decide_eq_true bounded).2.2.2.2.2.2.2.2.2.2.2⟩

theorem saleOpening_solvent {H : Compress} {auth : RecoverSigners}
    {e : LendEpoch m S} {t : SaleTicket m} {w : SaleOpening m k}
    (initial : ∀ a, (e.before a).solvent) (ok : checkSaleOpening H auth e t w = true) :
    ∀ a, (e.after a).solvent := by
  unfold checkSaleOpening at ok
  dsimp only at ok
  split at ok
  · cases ok
  · next v z h =>
    intro a
    rw [(of_decide_eq_true ok).2.2.2.2 a]
    split
    · exact clearConeSale_solvent (initial _) h
    · exact initial _

/-- Deployment parameters. The local verifier can close over the proofs
indexed by the packet. Its soundness obligation is stated in
`localLend_fold_solvent`. Clock, risk and rate admission are authenticated
ledger inputs, independent of the solver's chosen successor header. -/
structure SharePolicy (κ m S r d : Nat) where
  matrix : ModuleSisMatrix κ (lendWidth m+r) d
  maskBound : Nat
  now : Nat
  cone : RiskCone m S
  check : RecoverSigners → LendEpoch m S → LendPacket κ d → Bool
  checkSale : RecoverSigners → LendEpoch m S → SaleTicket m → Bool
  rateBook : Fin m → RateFrame S
  auth : RecoverSigners

inductive ShareRound (κ m r d : Nat) where
  | retail (after : SharePoolHeader m) (expiry : Nat) (batch : LendBatch κ r d)
  | resetRate (asset : Fin m)
  | auction (after : SharePoolHeader m) (expiry : Nat) (t : SaleTicket m)
      (bidSignatures : List UInt8)

namespace ShareLedger

variable (s : ShareLedger m) (policy : SharePolicy κ m S r d)

@[expose] def epoch (after : SharePoolHeader m) (expiry : Nat) : LendEpoch m S :=
  ⟨s.header,after,policy.cone,policy.now,expiry,s.domain⟩

/-- A rate book is a quote for the entire interval, with each asset
advanced once through the current slot. Reject replay and skipped time. -/
@[expose] def resetRate (a : Fin m) : Option (ShareLedger m) := do
  let f := policy.rateBook a
  guard (s.through a + f.slots = policy.now)
  let z ← f.settle (s.header a)
  guard z.wire
  return {s with
    header := fun i => if i = a then z else s.header i
    through := fun i => if i = a then policy.now else s.through i}

theorem resetRate_solvent (a : Fin m) {z : ShareLedger m}
    (initial : ∀ i, (s.header i).solvent) (ok : s.resetRate policy a = some z) :
    z.through a = policy.now ∧ ∀ i, (z.header i).solvent := by
  unfold resetRate at ok
  dsimp only at ok
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨p,h,valid⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp valid
  cases out
  refine ⟨ite_eq_left rfl,fun i => ?_⟩
  dsimp only
  split
  · exact (rate_settlement_sound (initial a) h).1
  · exact initial _

@[expose] def ready : Bool :=
  decide (∀ a, s.through a = policy.now)

/-- A stale quote permits only recovery when its authenticated, accepted
accrual cannot be represented by the wire. A missing or malformed quote
never opens this exception. Do not advance the cursor or wrap an index. -/
@[expose] def serviceable : Bool :=
  (List.finRange m).all fun a =>
    if s.through a = policy.now then true
    else
      let f := policy.rateBook a
      decide (s.through a + f.slots = policy.now) &&
        match f.settle (s.header a) with
        | some z => !z.wire
        | none => false

@[expose] def canClear (after : SharePoolHeader m) : Bool :=
  s.ready policy || (s.serviceable policy && decide (∀ a,
    (s.header a).idleCash ≤ (after a).idleCash ∧
    (after a).scaledDebt ≤ (s.header a).scaledDebt ∧
    (after a).seniorShares = (s.header a).seniorShares ∧
    (after a).juniorShares = (s.header a).juniorShares))

theorem stale_clearance (after : SharePoolHeader m) (stale : s.ready policy = false)
    (ok : s.canClear policy after = true) : ∀ a,
    (s.header a).idleCash ≤ (after a).idleCash ∧
    (after a).scaledDebt ≤ (s.header a).scaledDebt ∧
    (after a).seniorShares = (s.header a).seniorShares ∧
    (after a).juniorShares = (s.header a).juniorShares := by
  rw [canClear, stale, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ok.2

/-- All fields used by an interval reset, including the selected asset
and last reset slot. The order keys and fills are in canonical book order. -/
@[expose] def rateWords (a : Fin m) : List Nat :=
  let r := policy.rateBook a
  let c := r.cert
  [a.val,s.through a,S,r.varianceRay,r.cushionSq,r.tickRay,r.slots,r.grid,r.juniorPremium,
    c.priceTick,c.refTick,c.volume,c.gridSize] ++
  (List.finRange S).flatMap fun i =>
    let o := r.book i
    [o.order.orderId.toNat,o.order.revenueCap.toNat,o.order.isBuy.toNat,
      o.order.limitPrice,o.order.quantity,o.maxRatePerSlot,r.fills i]

@[expose] def oracleWords (op : ShareRound κ m r d) : List Nat :=
  match op with
  | .resetRate a => 1 :: s.rateWords policy a
  | .retail .. => 2 :: (if s.ready policy then [] else (List.finRange m).flatMap (s.rateWords policy))
  | .auction .. => 3 :: (if s.ready policy then [] else (List.finRange m).flatMap (s.rateWords policy))

@[expose] def oracleMessage (H : Compress) (e : LendEpoch m S) (op : ShareRound κ m r d) :=
  (s.oracleWords policy op).foldl (fun h q => H h (natDigest H q)) (e.clearingCert H)

/-- Public quote cash leaves the backstop at the same instant the new
borrower and pool commitments install. There is no unsecured buyer IOU. -/
@[expose] def auction (H : Compress) (after : SharePoolHeader m) (expiry : Nat)
    (t : SaleTicket m) (sigs : List UInt8) : Option (ShareLedger m) :=
  let e := s.epoch policy after expiry
  if (s.serviceable policy && e.wire) && decide (policy.now < expiry ∧ s.roots t.id = some t.previous ∧
      t.previous ≠ t.successor ∧ t.good ≠ t.quote ∧ t.proceeds ≤ s.backstop t.quote) &&
      s.backstopKeys.authorizes (policy.auth (saleMessage H e t) sigs) &&
      policy.checkSale policy.auth e t then
    some {s with
      header := after
      roots := fun i => if i = t.id then some t.successor else s.roots i
      backstop := addAt (subAt s.backstop t.quote t.proceeds) t.good t.sold}
  else none

theorem auction_accepted (H : Compress) (after : SharePoolHeader m) (expiry : Nat)
    (t : SaleTicket m) (sigs : List UInt8) :
    (s.auction policy H after expiry t sigs).isSome = true ↔
      s.serviceable policy = true ∧ (s.epoch policy after expiry).wire = true ∧
      policy.now < expiry ∧ s.roots t.id = some t.previous ∧ t.previous ≠ t.successor ∧
      t.good ≠ t.quote ∧ t.proceeds ≤ s.backstop t.quote ∧
      s.backstopKeys.authorizes (policy.auth
        (saleMessage H (s.epoch policy after expiry) t) sigs) = true ∧
      policy.checkSale policy.auth (s.epoch policy after expiry) t = true := by
  unfold auction
  dsimp only
  split
  · next h =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
    exact ⟨fun _ => h, fun _ => rfl⟩
  · next h =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
    exact ⟨fun p => Bool.noConfusion p, fun p => False.elim (h p)⟩

/-- Settlement cannot install a caller-selected stress cone. -/
theorem auction_attested (H : Compress) (after : SharePoolHeader m) (expiry : Nat)
    (t : SaleTicket m) (sigs : List UInt8) {z : ShareLedger m}
    (ok : s.auction policy H after expiry t sigs = some z) :
    policy.cone.valid = true ∧ policy.now < expiry ∧ s.roots t.id = some t.previous := by
  have h := (s.auction_accepted policy H after expiry t sigs).mp (by rw [ok]; rfl)
  have wire := (Bool.and_eq_true_iff.mp h.2.1).1
  exact ⟨(Bool.and_eq_true_iff.mp wire).2,h.2.2.1,h.2.2.2.1⟩

theorem auction_funded (H : Compress) (after : SharePoolHeader m) (expiry : Nat)
    (t : SaleTicket m) (sigs : List UInt8) {z : ShareLedger m}
    (ok : s.auction policy H after expiry t sigs = some z) :
    z.backstop t.quote + t.proceeds = s.backstop t.quote ∧
    z.backstop t.good = s.backstop t.good + t.sold ∧
    z.roots t.id = some t.successor ∧
    policy.checkSale policy.auth (s.epoch policy after expiry) t = true := by
  unfold auction at ok
  dsimp only at ok
  split at ok
  · next h =>
    cases ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have ne := h.1.1.2.2.2.2.1
    have cap := h.1.1.2.2.2.2.2
    simp only [addAt, subAt, ne, Ne.symm ne, ↓reduceIte, Nat.sub_add_cancel cap]
    exact ⟨True.intro,True.intro,True.intro,h.2⟩
  · cases ok

@[expose] def settle (H : Compress) (op : ShareRound κ m r d) : Option (ShareLedger m) :=
  match op with
  | .retail after expiry b =>
    let e := s.epoch policy after expiry
    if s.canClear policy after && e.wire then
      (settleLendBatch policy.matrix policy.maskBound s.roots e (policy.check policy.auth e) b).map
        fun p => {s with header := p.1, roots := p.2}
    else none
  | .resetRate a => s.resetRate policy a
  | .auction after expiry t sigs => s.auction policy H after expiry t sigs


/-- Inductively useful for any mix of accrual, foreclosure and retail
batches. The two assumptions belong to the deployment's proof system.
Neither one asserts a balance sheet inequality or a matching mask. -/
theorem settle_solvent (H : Compress) (op : ShareRound κ m r d) {z : ShareLedger m}
    (initial : ∀ a, (s.header a).solvent)
    (retail : ∀ e x, policy.check policy.auth e x = true →
      (localLendPresentation H policy.auth policy.matrix policy.maskBound e).Meaning x)
    (sales : ∀ e t, policy.checkSale policy.auth e t = true →
      ∃ k, (salePresentation k H policy.auth e).Meaning t)
    (ok : s.settle policy H op = some z) :
    (∀ a, (z.header a).solvent) ∨
    ∃ count diff, count ≤ batchCap ∧
      IsModuleSisKernelSol qBdlop policy.matrix (2 * (count * flowCap)) diff ∧
        2 * vecInfNorm diff < qBdlop := by
  cases op with
  | resetRate a => exact .inl (s.resetRate_solvent policy a initial ok).2
  | auction after expiry t sigs =>
    have good := (s.auction_funded policy H after expiry t sigs ok).2.2.2
    obtain ⟨k,w,hw⟩ := sales _ _ good
    have solvent := saleOpening_solvent initial hw
    rw [settle, auction] at ok
    dsimp only at ok
    split at ok
    · cases ok
      exact .inl solvent
    · cases ok
  | retail after expiry b =>
    rw [settle] at ok
    dsimp only at ok
    split at ok
    · obtain ⟨⟨p,roots⟩,settled,out⟩ := Option.map_eq_some_iff.mp ok
      cases out
      have proof := localLend_fold_solvent H policy.auth policy.matrix policy.maskBound
        (s.epoch policy after expiry) s.roots _ b initial (fun x _ => retail _ x) settled
      obtain ⟨ls,he,_,sol | collision⟩ := proof.2.2
      · exact .inl sol.2.2
      · unfold settleLendBatch at settled
        split at settled
        · next gate =>
          have valid := (Bool.and_eq_true_iff.mp gate).2
          rw [he] at valid
          have len := (checkBdlopAggregate.bounds _ _ _ _ _ valid).2.2.2.2.1
          rw [List.length_map] at len
          exact .inr ⟨ls.length,_,len,collision⟩
        · cases settled
    · cases ok

/-- The cursor cannot be moved twice for the same time interval. -/
theorem resetRate_once (a : Fin m) {z : ShareLedger m}
    (initial : ∀ i, (s.header i).solvent) (ok : s.resetRate policy a = some z) :
    z.resetRate policy a = none := by
  have cursor := (s.resetRate_solvent policy a initial ok).1
  unfold resetRate at ok
  dsimp only at ok
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨p,h,_⟩ := Option.bind_eq_some_iff.mp rest
  have live := (rate_settlement_price h).1
  have positive := (of_decide_eq_true (Bool.and_eq_true_iff.mp live).1).2.2.1
  have ne : z.through a + (policy.rateBook a).slots ≠ policy.now := by
    rw [cursor]
    exact Nat.ne_of_gt (Nat.lt_add_of_pos_right positive)
  unfold resetRate
  dsimp only
  rw [guard, ite_eq_right ne]
  rfl

end ShareLedger

/-- No credit-line operation, including an uncured default, changes a
public lender claim, the liquidation account, or the vault index. -/
theorem compartment_preserves_lending (H : Compress) (terms : CreditTerms)
    (verify : PqtlsnCashVerifier) (s : ShareLedger m × CreditState)
    (orders : List (CreditFrame × CreditOrder)) (initial : ∀ a, (s.1.header a).solvent) :
    let z := runCredit H terms verify s orders
    (∀ a, (z.1.header a).solvent) ∧ z.1.roots = s.1.roots ∧
    z.2.line.junior.cash 0 + z.2.line.due + z.2.line.writtenOff =
      s.2.line.junior.cash 0 + s.2.line.due + s.2.line.writtenOff := by
  have h := seniorGeneralPool_zero_unbacked_exposure H terms verify s orders
  exact ⟨fun a => by rw [h.1]; exact initial a,congrArg ShareLedger.roots h.1,h.2.1⟩

end Aurora.Protocol.DreggFiSpine

end
