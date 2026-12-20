module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.DreggFi.VaultAndBdlop
public import Aurora.Protocol.DreggFi.Receipts
public import Aurora.Protocol.DreggFi.VenueAuthority
public import Aurora.Protocol.DreggFi.DreggLend
public import Aurora.Protocol.DreggFi.ShareAndConeCredit
public import Aurora.Protocol.DreggFi.LendExamples
public import Aurora.Protocol.DreggFi.DarkVenues
public import Aurora.Protocol.DreggFi.FutarchySharpeProvenance
public import Aurora.Protocol.DreggFi.SuperfluidAmmAndFlow
public import Aurora.Protocol.DreggFi.FlowLedger
public import Aurora.Proof.FoldCore.BackendAndBinaryTowers

set_option autoImplicit false
set_option backward.match.sparseCases false

public section

namespace Aurora.Protocol.DreggFiSpine

open Aurora.Prelude
open Aurora.Protocol.CustodyAndDreggFi
open Aurora.Proof.LatticeBackends

/-!
# DreggFi

Lending consumes owner-local proofs and a public ShareLedger. Other venue
accounts are public execution state and never serve as a credit roster.
The adapter authenticates the current ledger, oracle and policy and
atomically installs the successor. The covered account reference model
remains available for single-venue accounting comparisons.
-/

open Aurora.Proof.PresSquares Aurora.Proof.FoldCore

/-- Use the receiver pullback at each packet independently. Only a
commitment vector and its claimed aggregate mask reach public settlement. -/
theorem lendReceiver_solvent {κ m S n d : Nat} (H : Compress)
    (p : SharePolicy κ m S n d) (s : ShareLedger m) (after : SharePoolHeader m)
    (expiry : Nat) (b : LendBatch κ n d) {Q : PresObj} (q : Realizes Q)
    (stmt : LendPacket κ d → Q.Stmt)
    (pull : ∀ x, Q.Wit (stmt x) → Option (LocalLendTransition m n d))
    (initial : ∀ a, (s.header a).solvent)
    (verified : ∀ x ∈ b.packets,
      Pulls (localLendRealization H p.auth p.matrix p.maskBound (s.epoch p after expiry))
        q x (stmt x) (pull x))
    (target : ∀ x ∈ b.packets, p.check p.auth (s.epoch p after expiry) x = true → Q.Meaning (stmt x))
    (z : ShareLedger m)
    (ok : s.settle p H (.retail after expiry b) = some z) :
    (∀ a, (z.header a).solvent) ∨
    ∃ count diff, count = b.packets.length ∧
      IsModuleSisKernelSol qBdlop p.matrix (2 * (count * flowCap)) diff ∧
        2 * vecInfNorm diff < qBdlop := by
  rw [ShareLedger.settle] at ok
  dsimp only at ok
  split at ok
  · obtain ⟨⟨pool,roots⟩,settled,out⟩ := Option.map_eq_some_iff.mp ok
    cases out
    have h := localLend_fold_solvent H p.auth p.matrix p.maskBound (s.epoch p after expiry)
      s.roots (p.check p.auth (s.epoch p after expiry)) b initial
      (fun x hx hp => (verified x hx).meaning (target x hx hp)) settled
    obtain ⟨ls,he,_,sol | collision⟩ := h.2.2
    · exact .inl sol.2.2
    · have len := congrArg List.length he
      rw [List.length_map, List.length_map] at len
      exact .inr ⟨ls.length,_,len.symm,collision⟩
  · cases ok

/-- Transcript digest width is distinct from the persistent vault digest.
This selects the admissible profile, without asserting that a prover has
implemented the required reduction. -/
@[expose] def lendBackend (whir : Bool) : ProofBackendSpec :=
  { family := .hashCodewordBcs (if whir then .whirLiftWhir else .binPcsCwyz26)
    assumption := .hashRomQrom 384
    extractor := .straightLineQrom
    challengeBits := 192
    tierRbrBits := 128 }

theorem lendBackend_admitted (whir : Bool) : (lendBackend whir).Admitted .hid true := by
  refine ⟨by decide +revert, fun _ h => ?_, fun _ _ h => ?_, fun _ _ _ h => ?_, fun _ =>
    ⟨fun h => ?_, fun bits hb => ?_⟩⟩
  · cases h
  · cases h
  · cases h
  · cases h
  · cases hb
    decide +revert

inductive VenueOp (m k n r d : Nat) (κ : Nat := 2) where
  | clear (start now grid : Nat) (good quote : Fin m) (book : Fin k → FlowOrder)
      (c : TwoTickCert) (fills : Fin k → Nat)
  | clearPwl (now : Nat) (window : PwlWindow m) (book : Fin k → PwlOrder)
      (cert : PwlCert k) (delivery : PwlDelivery k)
  | lending (op : ShareRound κ m r d)
  | post (i : Fin k) (a : Fin m) (qty : Nat) (lock : Bool) (signers : List Hash256)
  | launch (op : LaunchAction k)
  | swap (now : Nat) (marks : Fin m → Nat) (p : MandateSpec) (maker taker : Fin k)
      (ms ts : List Hash256) (q : MandateQuote m)
  | lock (now : Nat) (i : Fin k) (sigs : List Hash256) (offer : Reservation m n)
  | reclaim (now : Nat) (i : Fin k)
  | fill (now : Nat) (buyer lp : Fin k) (sigs : List Hash256)
  | vote (now : Nat) (issuer cover : Fin k) (es : List (CoveredEpoch n)) (signature : ByteArray)
  | resolve (now : Nat) (issuer recipient : Fin k) (cert : DecisionCertificate n)

section Shared
variable {κ m k n r d : Nat}

/-- Charge both branches at decision time. The pending reservation cannot
vote again and the off-condition refund draws only on the claim reserve. -/
@[expose] def settleVote (H : Compress) (s : SharedLedger m k n) (now : Nat)
    (i j : Fin k) (es : List (CoveredEpoch n)) (sig : ByteArray) :
    Option (SharedLedger m k n × Option (FutarchyDecisionPermit n)) :=
  match s.live i with
  | some (.proposal p recipient) =>
    let w := s.venue.wallets j
    if i ≠ j ∧ p.policy.coverVault = w.vault.vaultId ∧ accountOk H w = true ∧
        p.funds.matchesOwner H (s.venue.wallets i) = true ∧ w.vault.custody.ownerKey ≠ p.funds.owner then
      (clearDecision (commitBonsaiVault H (s.venue.wallets i).vault) now p es sig).map fun (q, v) =>
        let payee := refresh H {w with cash := addAt w.cash p.funds.asset (decisionToll p.policy es)}
        ((s.replace j payee).setLock i (some (.pending q recipient)), v)
    else none
  | _ => none

/-- A voted proposal remains locked until the certified parent outcome is available.
Ordinary escrow expiry is deliberately unavailable on this branch. -/
@[expose] def reclaimReservation (H : Compress) (now : Nat) (offer : Reservation m n)
    (s : Account m) : Option (Account m) :=
  match offer with
  | .pending .. => none
  | _ => selfRefund H now offer.locked s

theorem pending_never_times_out (H : Compress) (now : Nat) (e : DecisionLock m n)
    (recipient : UInt64) (s : Account m) :
    reclaimReservation H now (.pending e recipient) s = none := rfl

/-- The adapter authenticates the complete operation, including the terms
at lock time, and resolves parent certificates for decision markets. -/
@[expose] def proposeVenue (H : Compress) (policy : SharePolicy κ m n r d)
    (t : LaunchTerms m k) (s : SharedLedger m k n) (op : VenueOp m k n r d κ) :
    Option (SharedLedger m k n × Option (FutarchyDecisionPermit n)) := do
  let w := s.venue.wallets
  match op with
  | .clear start now grid good quote book c fills =>
    let z ← settleFlow s H start now grid good quote book c fills
    return (z, none)
  | .clearPwl now w book c d =>
    let z ← settleLivePwl s H now w book c d
    return (z, none)
  | .lending l =>
    let z ← s.credit.settle policy H l
    return ({s with credit := z}, none)
  | .post i a qty lock signers =>
    let u := w i
    guard (ownerAuthorized H u signers)
    guard (0 < qty ∧ (∀ b, u.debt b = 0))
    let (funds, posted) := if lock then (u.cash, u.collateral) else (u.collateral, u.cash)
    guard (qty ≤ funds a)
    let x := subAt funds a qty
    let y := addAt posted a qty
    let v := if lock then {u with cash := x, collateral := y}
      else {u with cash := y, collateral := x}
    return (s.replace i (refresh H v), none)
  | .launch a =>
    let v ← launchStep H t s.venue a
    return ({s with venue := v}, none)
  | .swap now marks p i j ms ts q =>
    let (maker,taker) ← mandateSwap H now marks p (w i) (w j) ms ts q
    return ((s.replace i maker).replace j taker, none)
  | .lock now i sigs offer =>
    guard (s.live i).isNone
    let e := offer.locked
    let (a,_) ← fundEscrow H now e.expirySlot (w i) sigs e.asset e.principal
    guard (e.matchesOwner H a)
    if let .flow _ good quote o start grid := offer then
      guard (orderFunded e good quote o && decide (now ≤ start ∧ start < e.expirySlot ∧
        o.order.limitPrice < grid))
    if let .pwl _ window o := offer then
      guard (window.admits o e && decide (now ≤ window.start ∧ 0 < o.slope ∧ 0 < o.cap))
    if let .proposal proposal claimId := offer then
      guard ((∃ j, (w j).vault.vaultId = claimId) ∧
        (∃ j, (w j).vault.vaultId = proposal.policy.coverVault) ∧
        proposal.claimsVault = claimId ∧ proposal.funds.vaultId ≠ claimId ∧ 0 < n ∧
        decisionWire proposal = true ∧ requiredActive proposal.claims ≤ e.principal ∧ now < proposal.policy.first ∧
        proposal.policy.close < e.expirySlot ∧ proposal.policy.coverVault ≠ e.vaultId)
    if let .pending .. := offer then none
    return ((s.replace i a).setLock i (some offer), none)
  | .reclaim now i =>
    let offer ← s.live i
    let a ← reclaimReservation H now offer (w i)
    return ((s.replace i a).setLock i none, none)
  | .fill now i j sigs =>
    let some (.cover q) := s.live j | none
    let (buyer, lp, supplier) ← coverFill H now q (w i) (w j) sigs (supplierBook s q.payment)
    let z := ((s.replace i buyer).replace j lp).setLock j none
    match supplier with
    | none => return (z, none)
    | some a =>
      let seller ← (List.finRange k).find? fun l =>
        decide ((w l).vault.vaultId.toNat = a.vault.vaultId.toNat)
      return ((z.replace seller a).setLock seller none, none)
  | .vote now i j es sig =>
    settleVote H s now i j es sig
  | .resolve now i j cert =>
    let some (.pending p recipient) := s.live i | none
    guard (p.claimsVault = recipient ∧ recipient = (w j).vault.vaultId ∧ i ≠ j ∧ accountOk H (w j) = true)
    let (a, due) ← settleDecision H now p (w i) cert
    let payee := refresh H {w j with cash := addAt (w j).cash p.funds.asset due}
    return (((s.replace i a).replace j payee).setLock i none, none)

@[expose] def sharedSafe (t : LaunchTerms m k) (s : SharedLedger m k n) : Bool :=
  decide (s.venue.minted ≤ t.hardCap ∧ launchBacked t s.venue = true ∧
    (∀ a, (s.credit.header a).solvent) ∧
    ((List.finRange k).map fun i =>
      (s.venue.wallets i).vault.vaultId).Nodup)

/-! ## Signed ledger boundary
The state pair, current slot, matrix and configuration are host inputs.
The operation carries requested roles only. Every external role is checked
against the old commitment before the proposed balances can be installed. -/

structure SignedVenue (m k n r d : Nat) (κ : Nat := 2) where
  nonce : UInt64
  op : VenueOp m k n r d κ
  proofs : Fin k → List Endorsement
  oracle : ByteArray

@[expose] def swapDigest (i j : Fin k) (marks : Fin m → Nat) (p : MandateSpec)
    (q : MandateQuote m) : Hash256 :=
  let H := defaultCompress256
  H (mandateDigest H p) (decisionHash H 0x53574150
    ([i.val,j.val,q.give.val,q.take.val,q.qtyOut,q.qtyIn] ++ (List.finRange m).map marks))

@[expose] def offerFields (o : Reservation m n) : List Nat :=
  let e := o.locked
  [e.asset.val,e.principal,e.expirySlot] ++
    match o with
    | .flow _ g q f start grid =>
      let x := f.order
      [1,g.val,q.val,x.limitPrice,x.quantity,x.isBuy.toNat,x.orderId.toNat,x.revenueCap.toNat,
        f.maxRatePerSlot,start,grid]
    | .pwl _ w x => [2,w.good.val,w.quote.val,w.start,w.slots,w.ticks,x.isBuy.toNat,x.lo,x.slope,x.cap]
    | .cover x => [3,x.payment.val,x.price,x.buyerId.toNat]
    | .supplier _ p ask => [4,p.val,ask]
    | .proposal _ id => [5,id.toNat]
    | .pending _ id => [6,id.toNat]

@[expose] def offerDigest (o : Reservation m n) :=
  let H := defaultCompress256
  let base := H o.locked.owner (decisionHash H 0x4c4f434b (offerFields o))
  match o with
  | .proposal p _ | .pending p _ => H base (decisionDigest H p)
  | _ => base

@[expose] def boundedFields (xs : List Nat) := xs.all fun x => decide (x < 2^128)

/-! ## Exclusive lender openings for fixed-window Flow

An order replaces the ordinary lender root by a commitment to the debited
opening and the whole order. The order cannot be redeemed, re-pledged or
stripped while posted. The venue roster used by the checker is temporary.
Only the credit index advances. Public accounts and ordinary live slots
are unchanged. The host supplies the current slot and authenticated cone.
-/

@[expose] def seniorOrderRoot (domain : Hash256) (v : LendVault m) (w : PwlWindow m)
    (o : PwlOrder) (l : Escrow m) : Hash256 :=
  let H := defaultCompress256
  H (H ⟨0x50574c4c4f434b, l.vaultId, 0, 0⟩ domain)
    (H (v.digest H) (offerDigest (n := 0) (.pwl l w o)))

@[expose] def ShareLedger.replaceRoot (s : ShareLedger m) (id : UInt64) (root : Hash256) :=
  {s with roots := fun i => if i = id then some root else s.roots i}

@[expose] def marketFrame {S : Nat} (s : ShareLedger m) (e : LendEpoch m S) : Bool :=
  e.wire && e.marketOpen && decide (e.domain = s.domain ∧ ∀ a, e.after a = s.header a)

theorem marketFrame_current {S : Nat} {s : ShareLedger m} {e : LendEpoch m S}
    (ok : marketFrame s e = true) :
    e.wire = true ∧ e.marketOpen = true ∧ e.domain = s.domain ∧
      ∀ a, e.after a = s.header a := by
  simp only [marketFrame, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨ok.1.1,ok.1.2,ok.2⟩

/-- A lender may use only the risk frame signed for this market and slot.
The nonce belongs to the ledger, not to the solver. -/
@[expose] def seniorAttested {S : Nat} (a : VenueAuthority) (nonce now : UInt64)
    (e : LendEpoch m S) (oracle : ByteArray) : Bool :=
  decide (e.domain = a.ledgerId ∧ e.slot = now.toNat ∧ e.expiry < u64Ceiling) &&
    checkOracle a nonce now (e.clearingCert defaultCompress256) oracle

theorem seniorAttested_current {S : Nat} {a : VenueAuthority} {nonce now : UInt64}
    {e : LendEpoch m S} {oracle : ByteArray} (ok : seniorAttested a nonce now e oracle = true) :
    e.domain = a.ledgerId ∧ e.slot = now.toNat ∧ e.expiry < u64Ceiling ∧
    checkOracle a nonce now (e.clearingCert defaultCompress256) oracle = true := by
  obtain ⟨frame, signature⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨domain, time, bound⟩ := of_decide_eq_true frame
  exact ⟨domain, time, bound, signature⟩

@[expose] def postSeniorOrder {S : Nat} (s : ShareLedger m) (a : VenueAuthority)
    (nonce now : UInt64) (e : LendEpoch m S) (u : LendVault m) (w : PwlWindow m)
    (o : PwlOrder) (expiry : Nat) (amount : ShareAmount)
    (keys : List Hash256) (proofs : List Endorsement) (oracle : ByteArray) :
    Option (ShareLedger m × LendVault m × Escrow m) :=
  let H := defaultCompress256
  match fundSeniorPwl H e u w o expiry amount keys with
  | none => none
  | some (v,l) =>
    let root := seniorOrderRoot s.domain v w o l
    let msg := H (H (e.clearingCert H) (u.digest H)) root
    if marketFrame s e = true ∧ a.ledgerId = s.domain ∧ e.slot = now.toNat ∧
        u.wire = true ∧ v.wire = true ∧ boundedFields (offerFields (n := 0) (.pwl l w o)) = true ∧
        s.roots l.vaultId = some (u.digest H) ∧ root ≠ u.digest H ∧
        checkEndorsements a nonce now u.wallet msg keys proofs = true ∧
        expiry < u64Ceiling ∧ seniorAttested a nonce now e oracle = true then
      some (s.replaceRoot l.vaultId root,v,l)
    else none

theorem posted_senior_debited {S : Nat} {s z : ShareLedger m} {a : VenueAuthority}
    {nonce now : UInt64} {e : LendEpoch m S} {u v : LendVault m} {w : PwlWindow m}
    {o : PwlOrder} {expiry amount : Nat} {keys : List Hash256} {proofs : List Endorsement}
    {l : Escrow m} {oracle : ByteArray}
    (ok : postSeniorOrder s a nonce now e u w o expiry amount keys proofs oracle = some (z,v,l)) :
    s.roots l.vaultId = some (u.digest defaultCompress256) ∧
    z.roots l.vaultId = some (seniorOrderRoot s.domain v w o l) ∧
    z.roots l.vaultId ≠ s.roots l.vaultId ∧
    fundSeniorPwl defaultCompress256 e u w o expiry amount keys = some (v,l) := by
  unfold postSeniorOrder at ok
  dsimp only at ok
  split at ok
  · cases ok
  · next x lock paid =>
    split at ok
    · next gate =>
      cases ok
      obtain ⟨_,_,_,_,_,_,old,ne,_⟩ := gate
      refine ⟨old,ite_eq_left rfl,?_,paid⟩
      rw [old, ShareLedger.replaceRoot]
      dsimp only
      rw [ite_eq_left rfl]
      exact fun h => ne (Option.some.inj h)
    · cases ok

/-- Recovery uses the current clock and the same root as clearing.
A new salt prevents an expiry from reinstating the original authorization. -/
@[expose] def expireSeniorOrder (s : ShareLedger m) (now : Nat) (v : LendVault m)
    (w : PwlWindow m) (o : PwlOrder) (l : Escrow m) :
    Option (ShareLedger m × LendVault m) :=
  let H := defaultCompress256
  let root := seniorOrderRoot s.domain v w o l
  match refundSenior H now v l with
  | none => none
  | some u =>
    let z := {u with wallet := refresh H u.wallet}
    if s.roots l.vaultId = some root ∧ root ≠ z.digest H ∧ v.wire = true ∧ z.wire = true ∧
        boundedFields (offerFields (n := 0) (.pwl l w o)) = true then
      some (s.replaceRoot l.vaultId (z.digest H),z)
    else none

theorem expired_senior_consumed {s z : ShareLedger m} {now : Nat} {u v : LendVault m}
    {w : PwlWindow m} {o : PwlOrder} {l : Escrow m}
    (ok : expireSeniorOrder s now v w o l = some (z,u)) :
    l.expirySlot ≤ now ∧ z.roots l.vaultId ≠ s.roots l.vaultId ∧
    ∀ idx, seniorValueRay idx (u.senior l.asset) =
      seniorValueRay idx (v.senior l.asset) + seniorValueRay idx l.principal := by
  unfold expireSeniorOrder at ok
  dsimp only at ok
  split at ok
  · cases ok
  · next x refund =>
    split at ok
    · next gate =>
      cases ok
      refine ⟨(refundSenior_exact refund 1).1,?_,fun i => (refundSenior_exact refund i).2.2.2.2⟩
      rw [gate.1, ShareLedger.replaceRoot]
      dsimp only
      rw [ite_eq_left rfl]
      exact fun h => gate.2.1 (Option.some.inj h.symm)
    · cases ok

@[expose] def seniorStage (s : SharedLedger m k n) (u : Fin k → LendVault m)
    (w : PwlWindow m) (book : Fin k → PwlOrder) (locks : Fin k → Escrow m) :=
  {s with
    venue := {s.venue with wallets := fun i => (u i).seniorView defaultCompress256}
    live := fun i => some (Reservation.pwl (n := n) (locks i) w (book i))}

@[expose] def clearedRoots (s : ShareLedger m) (locks : Fin k → Escrow m)
    (v : Fin k → LendVault m) : VaultIndex :=
  fun id =>
    match (List.finRange k).find? (fun i => decide ((locks i).vaultId = id)) with
    | none => s.roots id
    | some i => some ((v i).digest defaultCompress256)

@[expose] def proposeSeniorPwl {S : Nat} (s : SharedLedger m k n) (e : LendEpoch m S)
    (u : Fin k → LendVault m) (w : PwlWindow m) (book : Fin k → PwlOrder)
    (locks : Fin k → Escrow m) (c : PwlCert k) (d : PwlDelivery k) :
    Option (SharedLedger m k n × (Fin k → LendVault m)) :=
  match settleSeniorPwl (seniorStage s u w book locks) defaultCompress256 e u w book c d with
  | none => none
  | some (_,paid) =>
    let v := fun i => {paid i with wallet := refresh defaultCompress256 (paid i).wallet}
    let roots := clearedRoots s.credit locks v
    if marketFrame s.credit e = true ∧
        ∀ i, let id := (locks i).vaultId
             (u i).wire = true ∧ (v i).wire = true ∧
             boundedFields (offerFields (n := 0) (.pwl (locks i) w (book i))) = true ∧
             s.credit.roots id = some (seniorOrderRoot s.credit.domain (u i) w (book i) (locks i)) ∧
             roots id = some ((v i).digest defaultCompress256) ∧ roots id ≠ s.credit.roots id then
      some ({s with credit := {s.credit with roots}},v)
    else none

@[expose] def commitSeniorPwl {S : Nat} (a : VenueAuthority) (nonce now : UInt64)
    (oracle : ByteArray) (s : SharedLedger m k n) (e : LendEpoch m S)
    (u : Fin k → LendVault m) (w : PwlWindow m) (book : Fin k → PwlOrder)
    (locks : Fin k → Escrow m) (c : PwlCert k) (d : PwlDelivery k) :
    Option (SharedLedger m k n × (Fin k → LendVault m)) :=
  if seniorAttested a nonce now e oracle then proposeSeniorPwl s e u w book locks c d else none

theorem committed_senior_flow {S : Nat} {s z : SharedLedger m k n} {e : LendEpoch m S}
    {u v : Fin k → LendVault m} {w : PwlWindow m} {book : Fin k → PwlOrder}
    {locks : Fin k → Escrow m} {c : PwlCert k} {d : PwlDelivery k}
    {a : VenueAuthority} {nonce now : UInt64} {oracle : ByteArray}
    (ok : commitSeniorPwl a nonce now oracle s e u w book locks c d = some (z,v)) :
    seniorAttested a nonce now e oracle = true ∧
    z.venue = s.venue ∧ z.live = s.live ∧ z.credit.header = s.credit.header ∧
    (∀ i, z.credit.roots (locks i).vaultId ≠ s.credit.roots (locks i).vaultId ∧
      z.credit.roots (locks i).vaultId = some ((v i).digest defaultCompress256) ∧
      (v i).healthy e = true) ∧
    (∀ den y, PwlFeasible book den y → (c.den : Int) * c.den * flowPwlWelfare book den y ≤
      (den : Int) * den * flowPwlWelfare book c.den c.fill) ∧
    ∀ a idx, ((List.finRange k).map fun i => (seniorValueRay idx ((v i).senior a) : Int)).sum =
      ((List.finRange k).map fun i => (seniorValueRay idx ((u i).senior a +
        if a = (locks i).asset then (locks i).principal else 0) : Int)).sum := by
  unfold commitSeniorPwl at ok
  split at ok
  case isFalse => cases ok
  rename_i auth
  refine ⟨auth, ?_⟩
  unfold proposeSeniorPwl at ok
  split at ok
  · cases ok
  · next stage paid trade =>
    dsimp only at ok
    split at ok
    · next gate =>
      cases ok
      obtain ⟨legs, optimum, balance⟩ := settled_senior_pwl trade
      refine ⟨rfl,rfl,rfl,fun i => ?_,optimum,balance⟩
      obtain ⟨_,_,_,_,new,consumed⟩ := gate.2 i
      exact ⟨consumed,new,(legs i).2.1⟩
    · cases ok

@[expose] def launchFields (t : LaunchTerms m k) : List Nat :=
  [t.batch.toNat,t.good.val,t.payment.val,t.issuer.val,t.bidEnd,t.clearAt,t.expirySlot,
    t.grid,t.hardCap,t.floorReserve]

@[expose] def registeredDecision (a : VenueAuthority) (e : DecisionLock m n) : Bool :=
  decide (e.policy.ledgerId = a.ledgerId ∧ e.policy.oracleRoot = a.oracleRoot ∧
    e.policy.oracleSeed = a.oracleSeed)

@[expose] def ledgerOpen (s : SharedLedger m k n) : Bool :=
  let valid := fun x : Account m => wireAccount x && accountOk defaultCompress256 x
  (List.finRange k).all (fun i => valid (s.venue.wallets i))

theorem ledgerOpen_each {s : SharedLedger m k n} (ok : ledgerOpen s = true) (i : Fin k) :
    wireAccount (s.venue.wallets i) = true ∧
    accountOk defaultCompress256 (s.venue.wallets i) = true :=
  Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok i (List.mem_finRange i))

/-- Check the signed intent, not just the quantity the solver happened to fill.
The maker and taker see the same price vector as the pinned oracle. -/
@[expose] def authorizeVenue (a : VenueAuthority) (now : UInt64) (policy : SharePolicy κ m n r d)
    (t : LaunchTerms m k)
    (s : SharedLedger m k n) (tx : SignedVenue m k n r d κ) : Bool :=
  let H := defaultCompress256
  let hashes := decisionHash H
  let clock := fun u => decide (u = now.toNat)
  let signed := fun i msg roles =>
    checkEndorsements a tx.nonce now (s.venue.wallets i) msg roles (tx.proofs i)
  match tx.op with
  | .swap u marks p i j ms ts q =>
    let msg := swapDigest i j marks p q
    clock u && boundedFields [p.maxNotionalPerSlot,p.expirySlot,p.maxDrawdownBps,p.oracleBandBps,
      q.qtyIn,q.qtyOut] && decide (∀ x, marks x < 2^128) &&
      checkOracle a tx.nonce now msg tx.oracle && signed i msg ms && signed j msg ts
  | .post i asset qty lock roles =>
    boundedFields [qty] && signed i (hashes 0x504f5354 [i.val,asset.val,qty,lock.toNat]) roles
  | .lending op =>
    let c := s.credit
    let frame := match op with
      | .retail after expiry _ | .auction after expiry .. => c.epoch policy after expiry
      | .resetRate _ => c.epoch policy c.header (policy.now+1)
    clock policy.now && decide (c.domain = a.ledgerId ∧ c.backstopKeys.programPda = a.program) && frame.wire &&
      boundedFields (c.oracleWords policy op) &&
      checkOracle a tx.nonce now (c.oracleMessage policy H frame op) tx.oracle
  | .lock u i roles o =>
    clock u && decide (o.locked.expirySlot < u64Ceiling) && boundedFields (offerFields o) &&
      (match o with
       | .proposal p _ => registeredDecision a p
       | .pending .. => false
       | _ => true) && signed i (offerDigest o) roles
  | .fill u i j roles =>
    clock u && (match s.live j with
      | some (.cover q) => signed i (H (hashes 0x46494c4c [i.val,j.val]) (offerDigest (n := n) (.cover q))) roles
      | _ => false)
  | .launch act =>
    let terms := hashes 0x4c41554e (launchFields t)
    decide (t.expirySlot < u64Ceiling) && match act with
    | .lock u seals budgets sigs =>
      let frame := (List.finRange k).foldl (fun h i => H h (H (seals i) (natDigest H (budgets i)))) terms
      clock u && decide ((s.credit.header t.good).idleCash = 0 ∧ (s.credit.header t.good).scaledDebt = 0 ∧ s.credit.backstop t.good = 0 ∧
        ∀ i, s.held t.good i = 0 ∧ budgets i < u64Ceiling) &&
        (List.finRange k).all fun i => signed i frame (sigs i)
    | .clear u orders .. =>
      clock u && decide ((s.credit.header t.good).idleCash = 0 ∧
        (s.credit.header t.good).scaledDebt = 0 ∧ s.credit.backstop t.good = 0 ∧
        ∀ i, (orders i).maxRatePerSlot < 2^128 ∧ s.held t.good i = 0 ∧
        (s.venue.wallets i).cash t.good = 0 ∧ (s.venue.wallets i).collateral t.good = 0)
    | .burn i qty roles =>
      boundedFields [qty,s.venue.reserve,s.venue.supply] && signed i (H terms (hashes 0x4255524e [i.val,qty,s.venue.reserve,
        s.venue.supply])) roles
    | .reclaim u _ => clock u
  | .vote u i .. | .resolve u i .. =>
    clock u && (match s.live i with
      | some (.proposal p _) | some (.pending p _) => registeredDecision a p
      | _ => false)
  | .clear _ u .. | .clearPwl u .. | .reclaim u _ => clock u

section Authorization
variable {a : VenueAuthority} {now : UInt64} {policy : SharePolicy κ m n r d}
  {t : LaunchTerms m k} {s : SharedLedger m k n} {tx : SignedVenue m k n r d κ}

/-- Both wallets and the oracle must authenticate the very same swap,
including marks and quantities, at the execution slot. -/
theorem authorized_swap {slot : Nat} {marks : Fin m → Nat} {p : MandateSpec} {i j : Fin k}
    {ms ts : List Hash256} {q : MandateQuote m}
    (ok : authorizeVenue a now policy t s tx = true)
    (action : tx.op = .swap slot marks p i j ms ts q) :
    let msg := swapDigest i j marks p q
    slot = now.toNat ∧
    boundedFields [p.maxNotionalPerSlot,p.expirySlot,p.maxDrawdownBps,p.oracleBandBps,
      q.qtyIn,q.qtyOut] = true ∧ (∀ x, marks x < 2^128) ∧
    checkOracle a tx.nonce now msg tx.oracle = true ∧
    checkEndorsements a tx.nonce now (s.venue.wallets i) msg ms (tx.proofs i) = true ∧
    checkEndorsements a tx.nonce now (s.venue.wallets j) msg ts (tx.proofs j) = true := by
  simp only [authorizeVenue, action, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨time,bounds⟩,prices⟩,oracle⟩,maker⟩,taker⟩ := ok
  exact ⟨time,bounds,prices,oracle,maker,taker⟩

theorem authorized_post {i : Fin k} {asset : Fin m} {qty : Nat} {lock : Bool}
    {roles : List Hash256} (ok : authorizeVenue a now policy t s tx = true)
    (action : tx.op = .post i asset qty lock roles) :
    boundedFields [qty] = true ∧
    checkEndorsements a tx.nonce now (s.venue.wallets i)
      (decisionHash defaultCompress256 0x504f5354 [i.val,asset.val,qty,lock.toNat])
      roles (tx.proofs i) = true := by
  simp only [authorizeVenue, action, Bool.and_eq_true] at ok
  exact ok

/-- In particular a rate reset authenticates a one-slot expiry and
the current header. An auction or retail batch signs its proposed header. -/
theorem authorized_credit {op : ShareRound κ m r d}
    (ok : authorizeVenue a now policy t s tx = true) (action : tx.op = .lending op) :
    let c := s.credit
    let frame := match op with
      | .retail after expiry _ | .auction after expiry .. => c.epoch policy after expiry
      | .resetRate _ => c.epoch policy c.header (policy.now + 1)
    policy.now = now.toNat ∧ c.domain = a.ledgerId ∧ c.backstopKeys.programPda = a.program ∧
    frame.wire = true ∧ boundedFields (c.oracleWords policy op) = true ∧
    checkOracle a tx.nonce now (c.oracleMessage policy defaultCompress256 frame op)
      tx.oracle = true := by
  simp only [authorizeVenue, action, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨time,domain,program⟩,wire⟩,fields⟩,oracle⟩ := ok
  cases op <;> exact ⟨time,domain,program,wire,fields,oracle⟩

theorem authorized_offer {slot : Nat} {i : Fin k} {roles : List Hash256} {o : Reservation m n}
    (ok : authorizeVenue a now policy t s tx = true) (action : tx.op = .lock slot i roles o) :
    slot = now.toNat ∧ o.locked.expirySlot < u64Ceiling ∧ boundedFields (offerFields o) = true ∧
    checkEndorsements a tx.nonce now (s.venue.wallets i) (offerDigest o) roles (tx.proofs i) = true ∧
    (match o with
     | .proposal p _ => registeredDecision a p
     | .pending .. => false
     | _ => true) = true := by
  simp only [authorizeVenue, action, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨time,expiry⟩,fields⟩,registered⟩,signed⟩ := ok
  cases o <;> exact ⟨time,expiry,fields,signed,registered⟩

end Authorization

/-- Local proof inputs carry seed || root || Standard128 signature. The
packet message already commits to the vault ID, old and new vault roots,
commitment and clearing frame. The outer domain adds replay protection. -/
@[expose] def recoverCreditSigner (a : VenueAuthority) (nonce now : UInt64) : RecoverSigners :=
  fun msg raw =>
    let data := ByteArray.mk raw.toArray
    let key := fun i => Aurora.Exec.KeccakDuplexMerkle.hash256OfBytes (data.extract i (i+32))
    let sig : Endorsement := ⟨key 0, key 32, data.extract 64 data.size⟩
    let frame := defaultCompress256 (defaultCompress256 a.ledgerId ⟨0x435245444954,nonce,now,0⟩) msg
    if data.size = 64 + std128Jorts.wireBytes ∧ sig.verifies frame = true ∧ sig.key ≠ a.program
    then [a.program,sig.key] else []

/-- The policy and clock are trusted ledger inputs. Success consumes the
nonce even for a transition whose monetary projection did not change. -/
@[expose] def settleVenue (a : VenueAuthority) (now : UInt64) (policy : SharePolicy κ m n r d)
    (t : LaunchTerms m k) (state : UInt64 × SharedLedger m k n) (tx : SignedVenue m k n r d κ) :
    Option ((UInt64 × SharedLedger m k n) × Option (FutarchyDecisionPermit n)) :=
  let s := state.2
  if tx.nonce = state.1 ∧ state.1.toNat + 1 < 2^64 ∧
      boundedFields (launchFields t) = true ∧ ledgerOpen s = true ∧ sharedSafe t s = true ∧
      authorizeVenue a now policy t s tx = true then
    let trusted := {policy with auth := recoverCreditSigner a tx.nonce now}
    match proposeVenue defaultCompress256 trusted t s tx.op with
    | some (z, permit) =>
      if sharedSafe t z && ledgerOpen z then some ((state.1 + 1,z), permit) else none
    | none => none
  else none

theorem boundedFields_iff (xs : List Nat) :
    boundedFields xs = true ↔ ∀ x ∈ xs, x < 2^128 := by
  simp only [boundedFields,List.all_eq_true,decide_eq_true_eq]

theorem registeredDecision_iff (a : VenueAuthority) (e : DecisionLock m n) :
    registeredDecision a e = true ↔ e.policy.ledgerId = a.ledgerId ∧
      e.policy.oracleRoot = a.oracleRoot ∧ e.policy.oracleSeed = a.oracleSeed :=
  by rw [registeredDecision,decide_eq_true_eq]

/-- A batch can only overwrite a root named by a live order.
In particular the authenticated digests of every other debtor survive. -/
theorem clearedRoots_frame (s : ShareLedger m) (locks : Fin k → Escrow m)
    (v : Fin k → LendVault m) (id : UInt64) :
    ((∀ i, (locks i).vaultId ≠ id) ∧ clearedRoots s locks v id = s.roots id) ∨
      ∃ i, (locks i).vaultId = id ∧
        clearedRoots s locks v id = some ((v i).digest defaultCompress256) := by
  unfold clearedRoots
  split
  · next missing =>
    exact .inl ⟨fun i eq => (List.find?_eq_none.mp missing i (List.mem_finRange i))
      (decide_eq_true eq), rfl⟩
  · next i hit =>
    have found := List.find?_some hit
    exact .inr ⟨i,of_decide_eq_true found,rfl⟩

/-- Exact success condition for local credit authentication. The two
32-byte public inputs precede the signature and the nonce is in scope. -/
theorem recoverCreditSigner_iff (a : VenueAuthority) (nonce now : UInt64)
    (msg : Hash256) (raw : List UInt8) (signer : Hash256) :
    let data := ByteArray.mk raw.toArray
    let sig : Endorsement := ⟨Aurora.Exec.KeccakDuplexMerkle.hash256OfBytes (data.extract 0 32),
      Aurora.Exec.KeccakDuplexMerkle.hash256OfBytes (data.extract 32 64),
      data.extract 64 data.size⟩
    let signed := defaultCompress256 (defaultCompress256 a.ledgerId ⟨0x435245444954,nonce,now,0⟩) msg
    recoverCreditSigner a nonce now msg raw = [a.program,signer] ↔
      data.size = 64 + std128Jorts.wireBytes ∧ sig.verifies signed = true ∧
        sig.key ≠ a.program ∧ sig.key = signer := by
  intro data sig signed
  change (if data.size = 64 + std128Jorts.wireBytes ∧ sig.verifies signed = true ∧
    sig.key ≠ a.program then [a.program,sig.key] else []) = [a.program,signer] ↔ _
  split
  · next h =>
    refine ⟨fun eq => ⟨h.1,h.2.1,h.2.2,?_⟩,fun k => by rw [k.2.2.2]⟩
    exact (List.cons.inj (List.cons.inj eq).2).1
  · next denied =>
    exact ⟨(fun eq => nomatch eq),fun h => False.elim (denied ⟨h.1,h.2.1,h.2.2.1⟩)⟩

/-- Completeness for a funded, signed proposal. The rejection branch
cannot replace a successful transaction with a silent no-op. -/
theorem settleVenue_installs {a : VenueAuthority} {now : UInt64} {p : SharePolicy κ m n r d}
    {t : LaunchTerms m k} {nonce : UInt64} {s z : SharedLedger m k n}
    {tx : SignedVenue m k n r d κ} {permit : Option (FutarchyDecisionPermit n)}
    (live : tx.nonce = nonce ∧ nonce.toNat + 1 < 2^64 ∧ boundedFields (launchFields t) = true ∧
      ledgerOpen s = true ∧ sharedSafe t s = true ∧ authorizeVenue a now p t s tx = true)
    (paid : proposeVenue defaultCompress256 {p with auth := recoverCreditSigner a tx.nonce now}
      t s tx.op = some (z,permit))
    (safe : sharedSafe t z = true ∧ ledgerOpen z = true) :
    settleVenue a now p t (nonce,s) tx = some ((nonce + 1,z),permit) := by
  unfold settleVenue
  dsimp only
  rw [ite_eq_left live, paid]
  exact ite_eq_left (Bool.and_eq_true_iff.mpr safe)

theorem settleVenue_checked {a : VenueAuthority} {now : UInt64} {p : SharePolicy κ m n r d}
    {t : LaunchTerms m k} {s z : UInt64 × SharedLedger m k n} {tx : SignedVenue m k n r d κ}
    {permit : Option (FutarchyDecisionPermit n)} (ok : settleVenue a now p t s tx = some (z,permit)) :
    authorizeVenue a now p t s.2 tx = true ∧ ledgerOpen s.2 = true ∧
    ledgerOpen z.2 = true ∧ sharedSafe t z.2 = true ∧ tx.nonce = s.1 ∧
    z.1.toNat = s.1.toNat + 1 := by
  unfold settleVenue at ok
  dsimp only at ok
  split at ok
  · next guardOk =>
    split at ok
    · split at ok
      · next accepted =>
        cases ok
        obtain ⟨safe, opened⟩ := Bool.and_eq_true_iff.mp accepted
        refine ⟨guardOk.2.2.2.2.2,guardOk.2.2.2.1,opened,safe,guardOk.1,?_⟩
        rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt guardOk.2.1]
      · cases ok
    · cases ok
  · cases ok

theorem settleVenue_no_replay {a : VenueAuthority} {now : UInt64} {p : SharePolicy κ m n r d}
    {t : LaunchTerms m k} {s z : UInt64 × SharedLedger m k n} {tx : SignedVenue m k n r d κ}
    {permit : Option (FutarchyDecisionPermit n)} (ok : settleVenue a now p t s tx = some (z,permit))
    (later : UInt64) : settleVenue a later p t z tx = none := by
  obtain ⟨_,_,_,_,hn,inc⟩ := settleVenue_checked ok
  unfold settleVenue
  exact ite_eq_right fun h => Nat.ne_of_lt (Nat.lt_succ_self s.1.toNat)
    ((congrArg UInt64.toNat (hn.symm.trans h.1)).trans inc)

@[expose] def runVenues (a : VenueAuthority) (p : SharePolicy κ m n r d)
    (t : LaunchTerms m k) (s : UInt64 × SharedLedger m k n)
    (ops : List (UInt64 × SignedVenue m k n r d κ)) :=
  ops.foldl (fun st op => ((settleVenue a op.1 p t st op.2).map Prod.fst).getD st) s

theorem shared_collateral_forever (a : VenueAuthority) (p : SharePolicy κ m n r d)
    (t : LaunchTerms m k) (s : UInt64 × SharedLedger m k n)
    (ops : List (UInt64 × SignedVenue m k n r d κ)) (initial : sharedSafe t s.2 = true) :
    let z := (runVenues a p t s ops).2
    z.venue.minted ≤ t.hardCap ∧ launchBacked t z.venue = true ∧
      ∀ i, (z.credit.header i).solvent := by
  induction ops generalizing s with
  | nil =>
    have ok := of_decide_eq_true initial
    exact ⟨ok.1,ok.2.1,ok.2.2.1⟩
  | cons op ops ih =>
    unfold runVenues
    rw [List.foldl_cons]
    cases h : settleVenue a op.1 p t s op.2 with
    | none => exact ih s initial
    | some out => exact ih out.1 (settleVenue_checked h).2.2.2.1

/-- The receipt log and global exit window are authenticated ledger inputs.
Commit the window, account and nonce together. Before a successful launch
the reserved asset identifier is not a spendable currency. -/
@[expose] def settleLedgerReceipt (auth : VenueAuthority) (now epoch : UInt64)
    (registry : Fin m → Hash256) (root : Hash256) (w : TachyonWindow)
    (t : LaunchTerms m k) (s : UInt64 × SharedLedger m k n) (i : Fin k)
    (req : ReceiptRequest m) :
    Option ((UInt64 × SharedLedger m k n) × TachyonWindow × Option Pool5Note) := do
  let u := s.2.venue.wallets i
  guard (ledgerOpen s.2 && sharedSafe t s.2)
  if let .credit a .. := req.action then
    guard (a ≠ t.good ∨ s.2.venue.raised = true)
  let (next,_,window,z,paid) ← dispatchReceipt auth now epoch registry root
    (commitBonsaiVault defaultCompress256 u.vault) s.1 w u req
  let out := s.2.replace i z
  guard (ledgerOpen out && sharedSafe t out)
  return ((next,out),window,paid)

/-- A sweep cannot bypass a live lien or a segregated issuer reserve.
Return the authenticated owner and the exact payout to the settlement host. -/
@[expose] def settleRecovery (auth : VenueAuthority) (now : UInt64)
    (t : LaunchTerms m k) (s : UInt64 × SharedLedger m k n) (i : Fin k)
    (proofs : List Endorsement) :
    Option ((UInt64 × SharedLedger m k n) × Hash256 × (Fin m → Nat)) := do
  let u := s.2.venue.wallets i
  guard (ledgerOpen s.2 && sharedSafe t s.2 && (s.2.live i).isNone &&
    (s.2.venue.locks i).isNone && (s.2.credit.roots u.vault.vaultId).isNone)
  let (next,z,owner,payout) ← sweepOwner auth now s.1
    (commitBonsaiVault defaultCompress256 u.vault) u proofs
  let out := s.2.replace i z
  guard (ledgerOpen out && sharedSafe t out)
  return ((next,out),owner,payout)

theorem settleRecovery_blocked (auth : VenueAuthority) (now : UInt64)
    (t : LaunchTerms m k) (s : UInt64 × SharedLedger m k n) (i : Fin k)
    (proofs : List Endorsement)
    (bad : (s.2.venue.wallets i).hasDebt = true ∨ now.toNat < auth.recoveryAfterSlot.toNat) :
    settleRecovery auth now t s i proofs = none := by
  unfold settleRecovery
  dsimp only
  rw [sweepOwner_no_escape _ _ _ _ _ _ bad]
  simp only [bind, Option.bind, guard]
  split <;> rfl

theorem reclaim_consumes_lock {H : Compress} {policy : SharePolicy κ m n r d}
    {t : LaunchTerms m k} {s z : SharedLedger m k n} {i : Fin k} {now : Nat}
    (ok : proposeVenue H policy t s (.reclaim now i) = some (z,none)) :
    z.live i = none ∧ ∀ later, proposeVenue H policy t z (.reclaim later i) = none := by
  have empty : z.live i = none := by
    cases hl : s.live i with
    | none => rw [proposeVenue, hl] at ok; cases ok
    | some offer =>
      rw [proposeVenue, hl] at ok
      change (reclaimReservation H now offer (s.venue.wallets i)).bind
        (fun a => some ((s.replace i a).setLock i none, none)) = some (z,none) at ok
      cases hr : reclaimReservation H now offer (s.venue.wallets i) with
      | none => rw [hr] at ok; cases ok
      | some a =>
        rw [hr] at ok
        cases ok
        exact ite_eq_left rfl
  exact ⟨empty, fun later => by rw [proposeVenue, empty]; rfl⟩

/-! ## Signed rising-floor series

The signed deployment supplies the dedicated bank, paid manager balances
and lease policy. Only the backing owns the reserve after opening. Ordinary
ledger checks see that balance projected into the original launch terms.
The current credit header and wallet roster are never snapshotted. -/

structure SharedFloor (m k n : Nat) where
  nonce : UInt64
  ledger : SharedLedger m k n
  backing : FloorBacking m k
  rentThrough : Nat

@[expose] def SharedFloor.current (s : SharedFloor m k n) (t : LaunchTerms m k) : FloorLaunch m k :=
  s.backing.attach s.ledger.venue (s.ledger.credit.header t.payment)

@[expose] def SharedFloor.project (s : SharedFloor m k n) (t : LaunchTerms m k) : SharedLedger m k n :=
  {s.ledger with venue := {s.ledger.venue with reserve := s.backing.senior.cash t.payment}}

@[expose] def SharedFloor.valid (s : SharedFloor m k n) (t : LaunchTerms m k) : Bool :=
  sharedSafe t (s.project t) && floorLedgerOk t (s.current t) && ledgerOpen s.ledger &&
    accountOk defaultCompress256 s.backing.senior

/-- A signed, nonce-consuming launch clear installs the senior reserve
once. Even the issuer cannot supply the reserve value or the issue price. -/
@[expose] def openSharedFloor (a : VenueAuthority) (now : UInt64) (p : SharePolicy κ m n r d)
    (t : LaunchTerms m k) (state : UInt64 × SharedLedger m k n) (tx : SignedVenue m k n r d κ)
    (bank : Account m) (terms : LeaseTerms) (deposits : Fin k → ShareAmount) :
    Option (SharedFloor m k n) := do
  let .launch (.clear _ _ _ c _) := tx.op | none
  let ((nonce,z),_) ← settleVenue a now p t state tx
  let v ← attachFloorReserve defaultCompress256 t state.2.venue z.venue c bank
    (z.credit.header t.payment) terms deposits
  let next : SharedFloor m k n := ⟨nonce,{z with venue := v.venue},v.attach () (),now.toNat⟩
  guard (next.valid t)
  return next

end Shared

end Aurora.Protocol.DreggFiSpine

end
