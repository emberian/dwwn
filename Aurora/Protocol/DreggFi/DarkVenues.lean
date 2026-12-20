module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.DreggFi.DreggLend

set_option autoImplicit false

public section

namespace Aurora.Protocol.DreggFiSpine

open Aurora.Prelude
open Aurora.Protocol.CustodyAndDreggFi
open Aurora.Proof.LatticeBackends

/-! ## Pre-funded inventory and conditional escrow

Only the buyer's award is invariant under supplier substitution. Supplier
views, LP utilization and timing of future quotes are outside this claim.
The adapter consumes each live escrow once, installing either successor. -/

structure Escrow (m : Nat) where
  vaultId : UInt64
  owner : Hash256
  asset : Fin m
  principal : Nat
  expirySlot : Nat
  deriving DecidableEq

section Escrows
variable {m : Nat}

@[expose] def fundEscrow (H : Compress) (now expiry : Nat) (s : Account m)
    (sigs : List Hash256) (a : Fin m) (qty : Nat) : Option (Account m × Escrow m) :=
  if settleOpen now expiry && ownerAuthorized H s sigs && decide (0 < qty ∧ qty ≤ s.cash a)
  then some (refresh H {s with cash := subAt s.cash a qty},
    ⟨s.vault.vaultId, s.vault.custody.ownerKey, a, qty, expiry⟩)
  else none

/-- A lock contains an identity, never a saved account. Redeeming into the
current opening preserves all intervening debits and changes to other assets. -/
@[expose] def Escrow.matchesOwner (e : Escrow m) (H : Compress) (s : Account m) : Bool :=
  accountOk H s && decide (s.vault.vaultId = e.vaultId ∧ s.vault.custody.ownerKey = e.owner)

@[expose] def Escrow.unlock (e : Escrow m) (H : Compress) (s : Account m) (qty : Nat) : Account m :=
  refresh H {s with cash := addAt s.cash e.asset qty}

@[expose] def selfRefund (H : Compress) (now : Nat) (e : Escrow m) (s : Account m) :
    Option (Account m) :=
  if refundOpen now e.expirySlot && e.matchesOwner H s then some (e.unlock H s e.principal) else none

theorem selfRefund_principal {H : Compress} {now : Nat} {s z : Account m} {e : Escrow m}
    (ok : selfRefund H now e s = some z) :
    e.expirySlot ≤ now ∧ s.vault.vaultId = e.vaultId ∧ z.debt = s.debt ∧
    z.collateral = s.collateral ∧ z.cash = addAt s.cash e.asset e.principal := by
  unfold selfRefund at ok
  split at ok
  · next h =>
    cases ok
    simp only [refundOpen, Escrow.matchesOwner, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, h.2.2.1, rfl, rfl, rfl⟩
  · cases ok

theorem escrow_debited {H : Compress} {now expiry : Nat} {s z : Account m} {a : Fin m}
    {qty : Nat} {sigs : List Hash256} {e : Escrow m}
    (ok : fundEscrow H now expiry s sigs a qty = some (z,e)) :
    z.cash a + e.principal = s.cash a ∧ e.asset = a ∧ e.vaultId = s.vault.vaultId := by
  unfold fundEscrow at ok
  split at ok
  · next h =>
    cases ok
    have enough := (of_decide_eq_true (Bool.and_eq_true_iff.mp h).2).2
    exact ⟨by simp only [refresh, subAt, ↓reduceIte, Nat.sub_add_cancel enough],rfl,rfl⟩
  · cases ok

/-- The ledger stores the payment terms with the previously debited LP lock. -/
structure CoveredQuote (m : Nat) where
  inventory : Escrow m
  payment : Fin m
  price : Nat
  buyerId : UInt64

/-- Suppliers have already escrowed their own goods. Only a live exact
replacement is eligible. The returned optional account identifies the
consumed supplier lock. All other supplier locks stay live. -/
@[expose] def coverFill (H : Compress) (now : Nat) (q : CoveredQuote m) (buyer maker : Account m)
    (sigs : List Hash256) (book : List (Escrow m × Nat × Account m)) :
    Option (Account m × Account m × Option (Account m)) :=
  let e := q.inventory
  let bill := e.principal * q.price
  let pay := fun (s : Account m) => refresh H {s with cash := addAt s.cash q.payment bill}
  if settleOpen now e.expirySlot = true ∧ q.payment ≠ e.asset ∧ 0 < q.price ∧
      ownerAuthorized H buyer sigs = true ∧ buyer.vault.vaultId = q.buyerId ∧
      e.matchesOwner H maker = true ∧ e.vaultId ≠ q.buyerId ∧ bill ≤ buyer.cash q.payment then
    let award := refresh H {buyer with cash := addAt (subAt buyer.cash q.payment bill) e.asset e.principal}
    let replacement := book.find? fun (x,ask,s) =>
      settleOpen now x.expirySlot && x.matchesOwner H s && decide (x.asset = e.asset ∧ x.principal = e.principal ∧
        ask ≤ q.price ∧ x.vaultId ≠ q.buyerId ∧
        x.vaultId ≠ e.vaultId)
    some (award, match replacement with
      | none => (pay maker, none)
      | some (_,_,s) => (e.unlock H maker e.principal, some (pay s)))
  else none

theorem coverFill_invariant_of_counterparty_book (H : Compress) (now : Nat)
    (q : CoveredQuote m) (buyer maker : Account m) (sigs : List Hash256)
    (left right : List (Escrow m × Nat × Account m)) :
    (coverFill H now q buyer maker sigs left).map Prod.fst =
      (coverFill H now q buyer maker sigs right).map Prod.fst := by
  unfold coverFill
  dsimp only
  split <;> rfl

theorem coverFill_funded {H : Compress} {now : Nat} {q : CoveredQuote m}
    {buyer maker awarded lp : Account m} {supplier : Option (Account m)}
    {sigs : List Hash256} {book : List (Escrow m × Nat × Account m)}
    (ok : coverFill H now q buyer maker sigs book = some (awarded,lp,supplier)) :
    awarded.cash q.inventory.asset = buyer.cash q.inventory.asset + q.inventory.principal ∧
    awarded.cash q.payment + q.inventory.principal * q.price = buyer.cash q.payment ∧
    selfRefund H now q.inventory maker = none := by
  unfold coverFill at ok
  dsimp only at ok
  split at ok
  · next h =>
    have no := exclusive_cutoff now q.inventory.expirySlot
    rw [h.1, eq_comm, Bool.not_eq_true'] at no
    have first := congrArg Prod.fst (Option.some.inj ok)
    dsimp only at first
    rw [← first]
    simp only [refresh, addAt, subAt, h.2.1, Ne.symm h.2.1, ↓reduceIte,
      Nat.sub_add_cancel h.2.2.2.2.2.2.2, selfRefund, no, Bool.false_and, Bool.false_eq_true, and_self]
  · cases ok

end Escrows

/-! ## Mandated market making
Asset indices refer to the ledger's fixed asset universe. The host authenticates
the current slot, the mark vector for that slot and signers of this transition.
Both sides spend available cash only. Posted collateral and debt stay put. -/

structure MandateQuote (m : Nat) where
  give : Fin m
  take : Fin m
  qtyOut : Nat
  qtyIn : Nat
  givePath : List MerkleStep256
  takePath : List MerkleStep256

section Mandates
variable {m : Nat}

@[expose] def mandateDigest (H : Compress) (p : MandateSpec) : Hash256 :=
  H (H ⟨0x4d414e44415445, if p.allowWithdraw then 1 else 0, 0, 0⟩ p.allowedAssetsRoot)
    (H (H (natDigest H p.maxNotionalPerSlot) (natDigest H p.expirySlot))
       (H (natDigest H p.maxDrawdownBps) (natDigest H p.oracleBandBps)))

@[expose] def mandateLeaf (H : Compress) (a : Fin m) : Hash256 :=
  H ⟨0x4153534554, 0, 0, 0⟩ (H (natDigest H m) (natDigest H a.val))

@[expose] def mandateMember (H : Compress) (p : MandateSpec) (i : Fin m)
    (path : List MerkleStep256) : Bool :=
  indexedPathOk i.val path && verifyMerklePath256 H (mandateLeaf H i) p.allowedAssetsRoot path

@[expose] def MandateQuote.makerCash (q : MandateQuote m) (s : Account m) (a : Fin m) :=
  if a = q.give then s.cash a - q.qtyOut else if a = q.take then s.cash a + q.qtyIn else s.cash a

@[expose] def MandateQuote.takerCash (q : MandateQuote m) (s : Account m) (a : Fin m) :=
  if a = q.give then s.cash a + q.qtyOut else if a = q.take then s.cash a - q.qtyIn else s.cash a

@[expose] def markedAssets (marks cash collateral : Fin m → Nat) :=
  ((List.finRange m).map fun a => (cash a + collateral a) * marks a).sum

@[expose] def markedDebt (marks debt : Fin m → Nat) :=
  ((List.finRange m).map fun a => debt a * marks a).sum

@[expose] def quotePeak (marks : Fin m → Nat) (s : Account m) :=
  max s.highWater (markedAssets marks s.cash s.collateral - markedDebt marks s.debt)

@[expose] def quoteEquity (marks : Fin m → Nat) (s : Account m) (q : MandateQuote m) :=
  markedAssets marks (q.makerCash s) s.collateral - markedDebt marks s.debt

@[expose] def quoteMeter (now : Nat) (marks : Fin m → Nat) (s : Account m) (q : MandateQuote m) :=
  (if s.lastSlot = now then s.usedNotional else 0) +
    max (q.qtyOut * marks q.give) (q.qtyIn * marks q.take)

/-- Exact basis point checks on marked values. No integer division or rounded price. -/
@[expose] def checkMandate (H : Compress) (now : Nat) (marks : Fin m → Nat)
    (p : MandateSpec) (s : Account m) (q : MandateQuote m) : Bool :=
  let out := q.qtyOut * marks q.give
  let inn := q.qtyIn * marks q.take
  decide (s.vault.mandateDigest = mandateDigest H p) && decide (p.allowWithdraw = false ∧
    settleOpen now p.expirySlot = true ∧ s.lastSlot ≤ now ∧
    mandateMember H p q.give q.givePath = true ∧ mandateMember H p q.take q.takePath = true ∧
    quoteMeter now marks s q ≤ p.maxNotionalPerSlot ∧
    quotePeak marks s * (10000 - p.maxDrawdownBps) ≤ quoteEquity marks s q * 10000 ∧
    (out - inn + (inn - out)) * 10000 ≤ out * p.oracleBandBps ∧
    q.qtyOut ≤ s.cash q.give ∧ q.give ≠ q.take ∧ 0 < q.qtyOut ∧ 0 < q.qtyIn ∧
    p.maxDrawdownBps ≤ 10000 ∧ p.oracleBandBps ≤ 10000 ∧ (∀ i, 0 < marks i) ∧
    markedDebt marks s.debt ≤ markedAssets marks s.cash s.collateral ∧
    markedDebt marks s.debt ≤ markedAssets marks (q.makerCash s) s.collateral)

theorem checkMandate.facts {H : Compress} {now : Nat} {marks : Fin m → Nat} {p : MandateSpec}
    {s : Account m} {q : MandateQuote m} (ok : checkMandate H now marks p s q = true) :
    let out := q.qtyOut * marks q.give
    let inn := q.qtyIn * marks q.take
    s.vault.mandateDigest = mandateDigest H p ∧ p.allowWithdraw = false ∧
    settleOpen now p.expirySlot = true ∧ s.lastSlot ≤ now ∧
    mandateMember H p q.give q.givePath = true ∧ mandateMember H p q.take q.takePath = true ∧
    quoteMeter now marks s q ≤ p.maxNotionalPerSlot ∧
    quotePeak marks s * (10000 - p.maxDrawdownBps) ≤ quoteEquity marks s q * 10000 ∧
    (out - inn + (inn - out)) * 10000 ≤ out * p.oracleBandBps ∧
    q.qtyOut ≤ s.cash q.give ∧ q.give ≠ q.take ∧ 0 < q.qtyOut ∧ 0 < q.qtyIn ∧
    p.maxDrawdownBps ≤ 10000 ∧ p.oracleBandBps ≤ 10000 ∧ (∀ i, 0 < marks i) ∧
    markedDebt marks s.debt ≤ markedAssets marks s.cash s.collateral ∧
    markedDebt marks s.debt ≤ markedAssets marks (q.makerCash s) s.collateral := by
  exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1,
    of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2⟩

/-- Only the maker delegates, to the registered peer together with the program.
Requiring the taker's owner prevents using the taker role to evade the mandate. -/
@[expose] def mandateSwap (H : Compress) (now : Nat) (marks : Fin m → Nat) (p : MandateSpec)
    (s t : Account m) (ms ts : List Hash256) (q : MandateQuote m) : Option (Account m × Account m) :=
  if checkMandate H now marks p s q = true ∧ q.qtyIn ≤ t.cash q.take ∧
      s.vault.vaultId ≠ t.vault.vaultId ∧ accountOk H s = true ∧ accountOk H t = true ∧
      s.vault.custody.authorizes ms = true ∧ s.vault.custody.programPda ∈ ms ∧
      s.vault.custody.peerOrRecoveryKey ∈ ms ∧ t.vault.custody.authorizes ts = true ∧
      t.vault.custody.ownerKey ∈ ts then
    some (refresh H { s with
          cash := q.makerCash s, lastSlot := now,
          usedNotional := quoteMeter now marks s q,
          highWater := max (quotePeak marks s) (quoteEquity marks s q) },
      refresh H { t with cash := q.takerCash t })
  else none

theorem mandate_breach_unconstructable {H : Compress} {now : Nat} {marks : Fin m → Nat}
    {p : MandateSpec} {s t s' t' : Account m} {ms ts : List Hash256} {q : MandateQuote m}
    (ok : mandateSwap H now marks p s t ms ts q = some (s', t')) :
    let out := q.qtyOut * marks q.give
    let inn := q.qtyIn * marks q.take
    s.vault.mandateDigest = mandateDigest H p ∧ p.allowWithdraw = false ∧
    now < p.expirySlot ∧ s.lastSlot ≤ now ∧
    mandateMember H p q.give q.givePath = true ∧ mandateMember H p q.take q.takePath = true ∧
    s'.lastSlot = now ∧ s'.usedNotional = quoteMeter now marks s q ∧
    s'.usedNotional ≤ p.maxNotionalPerSlot ∧
    s'.highWater = max (quotePeak marks s) (quoteEquity marks s q) ∧
    quotePeak marks s * (10000 - p.maxDrawdownBps) ≤
      (markedAssets marks s'.cash s'.collateral - markedDebt marks s'.debt) * 10000 ∧
    (out - inn + (inn - out)) * 10000 ≤ out * p.oracleBandBps ∧
    s'.cash = q.makerCash s ∧ t'.cash = q.takerCash t ∧
    s'.debt = s.debt ∧ s'.collateral = s.collateral ∧
    s.vault.custody.programPda ∈ ms ∧ s.vault.custody.peerOrRecoveryKey ∈ ms ∧
    t.vault.custody.ownerKey ∈ ts ∧
    ∀ a, s'.cash a + t'.cash a = s.cash a + t.cash a := by
  unfold mandateSwap at ok
  split at ok
  · rename_i gate
    cases ok
    obtain ⟨checks, paid, _, _, _, _, pda, peer, _, owner⟩ := gate
    obtain ⟨bound, ban, live, time, give, take, cap, draw, fair, funded, _⟩ :=
      checkMandate.facts checks
    refine ⟨bound, ban, of_decide_eq_true live, time, give, take, rfl, rfl, cap, rfl,
      draw, fair, rfl, rfl, rfl, rfl, pda, peer, owner, ?_⟩
    intro a
    change q.makerCash s a + q.takerCash t a = _
    unfold MandateQuote.makerCash MandateQuote.takerCash
    if h : a = q.give then
      subst a
      rw [ite_eq_left rfl, ite_eq_left rfl, Nat.add_comm (t.cash _), ← Nat.add_assoc, Nat.sub_add_cancel funded]
    else
      rw [ite_eq_right h, ite_eq_right h]
      if g : a = q.take then
        subst a
        rw [ite_eq_left rfl, ite_eq_left rfl, Nat.add_assoc, Nat.add_comm q.qtyIn, Nat.sub_add_cancel paid]
      else rw [ite_eq_right g, ite_eq_right g]
  · cases ok

/-- A balanced exchange using exactly the remaining budget in the current slot. -/
theorem mandate_boundary_witness (H : Compress) :
    let x := mandateLeaf H (0 : Fin 2)
    let y := mandateLeaf H (1 : Fin 2)
    let p : MandateSpec := ⟨H x y, 7, 0, 0, 3, false⟩
    let v : BonsaiVault := ⟨1, ⟨⟨1,0,0,0⟩, ⟨2,0,0,0⟩, ⟨3,0,0,0⟩⟩,
      mandateDigest H p, default, 0, 0, 0, default⟩
    let s : Account 2 := ⟨v, fun _ => 5, fun _ => 0, fun _ => 0, 2, 4, 10⟩
    let q : MandateQuote 2 := ⟨0, 1, 3, 3, [⟨y, true⟩], [⟨x, false⟩]⟩
    checkMandate H 2 (fun _ => 1) p s q = true := by
  intro x y p v s q
  simp only [checkMandate, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨rfl, rfl, rfl, Nat.le_refl _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mandateMember, Bool.and_eq_true, verifyMerklePath256, verifyMerklePath, beq_iff_eq]
    exact ⟨by simp only [q, indexedPathOk] <;> decide, rfl⟩
  · rw [mandateMember, Bool.and_eq_true, verifyMerklePath256, verifyMerklePath, beq_iff_eq]
    exact ⟨by simp only [q, indexedPathOk] <;> decide, rfl⟩
  all_goals
    dsimp +instances only [q, s, p, quoteEquity, quotePeak, quoteMeter, markedAssets,
      MandateQuote.makerCash]
    decide +revert

end Mandates

/-- Splitting an order across any sequence of takers at one attested slot
cannot enlarge the remaining mandate budget. Every prefix is covered by
instantiating the theorem at its last accepted leg. -/
theorem mandate_slot_budget {m : Nat} {H : Compress} {now : Nat} {marks : Fin m → Nat}
    {p : MandateSpec} {s : Nat → Account m} {q : Nat → MandateQuote m} (k : Nat)
    (accepted : ∀ j, j ≤ k → ∃ t ms ts t',
      mandateSwap H now marks p (s j) t ms ts (q j) = some (s (j + 1), t')) :
    let charge := fun j => max ((q j).qtyOut * marks (q j).give) ((q j).qtyIn * marks (q j).take)
    let previous := if (s 0).lastSlot = now then (s 0).usedNotional else 0
    (s (k + 1)).lastSlot = now ∧
    (s (k + 1)).usedNotional = previous + ((List.range (k + 1)).map charge).sum ∧
    (s (k + 1)).usedNotional ≤ p.maxNotionalPerSlot := by
  induction k with
  | zero =>
    obtain ⟨t, ms, ts, t', ok⟩ := accepted 0 (Nat.le_refl _)
    obtain ⟨_, _, _, _, _, _, slot, used, cap, _⟩ := mandate_breach_unconstructable ok
    exact ⟨slot, used.trans (by rw [List.range_one, List.map_singleton, List.sum_singleton]; rfl), cap⟩
  | succ k ih =>
    obtain ⟨t, ms, ts, t', ok⟩ := accepted (k + 1) (Nat.le_refl _)
    obtain ⟨_, _, _, _, _, _, slot, used, cap, _⟩ := mandate_breach_unconstructable ok
    obtain ⟨prev, meter, _⟩ := ih fun j hj => accepted j (Nat.le_succ_of_le hj)
    refine ⟨slot, used.trans ?_, cap⟩
    rw [quoteMeter, ite_eq_left prev, meter, List.range_succ (n := k + 1),
      List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, Nat.add_assoc]

/-! ## Sealed funded launch

Only the commitment and a padded cash budget reach the ledger before
bidEnd. A failed sale returns exactly those budgets, including the issuer
seed. No token exists until the uniform auction clears. All proceeds
join the segregated seed. A burn pays the holder without an issuer key. -/

structure LaunchTerms (m n : Nat) where
  good : Fin m
  payment : Fin m
  issuer : Fin n
  batch : UInt64
  bidEnd : Nat
  clearAt : Nat
  expirySlot : Nat
  grid : Nat
  hardCap : Nat
  floorReserve : Nat

structure LaunchState (m n : Nat) where
  wallets : Fin n → Account m
  locks : Fin n → Option (Hash256 × Nat)
  minted : Nat
  raised : Bool
  burned : Nat
  reserve : Nat

@[expose] def floorQuote (scale value supply : Nat) : Nat := scale * value / supply

section Launch
variable {m n : Nat} (H : Compress) (t : LaunchTerms m n)

@[expose] def beginLaunch (w : Fin n → Account m) : LaunchState m n :=
  ⟨w, fun _ => none, 0, false, 0, 0⟩

@[expose] def LaunchState.supply (s : LaunchState m n) := s.minted - s.burned
@[expose] def poolReserve (_ : LaunchTerms m n) (s : LaunchState m n) := s.reserve
@[expose] def LaunchState.budget (s : LaunchState m n) (i : Fin n) :=
  ((s.locks i).map Prod.snd).getD 0

/-- Before clearing the issuer must keep the seed liquid or escrowed. After
clearing, the seed backs outstanding units pro rata even as holders burn. -/
@[expose] def launchBacked (s : LaunchState m n) : Bool :=
  if s.raised then decide (s.burned ≤ s.minted ∧
    t.floorReserve * s.supply ≤ poolReserve t s * s.minted)
  else decide (t.floorReserve ≤ (s.wallets t.issuer).cash t.payment + s.budget t.issuer)

/-- The reveal binds funding identities, the frozen terms and every order field. -/
@[expose] def launchSeal (s : LaunchState m n) (i : Fin n) (o : FlowOrder)
    (salt : Hash256) : Hash256 :=
  let v := (s.wallets i).vault
  let issuer := (s.wallets t.issuer).vault
  let terms := [t.good.val,t.payment.val,t.issuer.val,t.bidEnd,t.clearAt,t.expirySlot,
    t.grid,t.hardCap,t.floorReserve,i.val,o.maxRatePerSlot].foldl
    (fun z x => H z (natDigest H x)) ⟨0x4C41554E4348,t.batch,v.vaultId,issuer.vaultId⟩
  H (H terms (H v.custody.ownerKey issuer.custody.ownerKey))
    (H salt (H ⟨o.order.orderId, o.order.revenueCap, o.order.isBuy.toNat.toUInt64, t.batch⟩
      (H (natDigest H o.order.limitPrice) (natDigest H o.order.quantity))))

@[expose] def launchFits (o : FlowOrder) : Bool :=
  decide (o.order.limitPrice < u64Ceiling ∧ o.order.quantity < u64Ceiling ∧
    o.maxRatePerSlot < u64Ceiling)

/-- Signers authorize the seals and the budgets. Neither the price nor the
quantity is a commit-stage input. The issuer escrows cash, never inventory. -/
@[expose] def commitLaunch (now : Nat) (s : LaunchState m n) (seals : Fin n → Hash256)
    (budgets : Fin n → Nat) (sigs : Fin n → List Hash256) : Option (LaunchState m n) :=
  if s.raised = false ∧ s.minted = 0 ∧ s.burned = 0 ∧ s.reserve = 0 ∧
      now < t.bidEnd ∧ t.bidEnd < t.clearAt ∧ t.clearAt < t.expirySlot ∧
      m < 2^128 ∧ n < 2^128 ∧ t.expirySlot < 2^128 ∧ 0 < t.grid ∧ t.grid ≤ u64Ceiling ∧
      t.hardCap < u64Ceiling ∧
      t.good ≠ t.payment ∧ budgets t.issuer = t.floorReserve ∧
      ((List.finRange n).map fun i => (s.wallets i).vault.vaultId).Nodup ∧
      ∀ i, ownerAuthorized H (s.wallets i) (sigs i) = true ∧ s.locks i = none ∧
        wireAccount (s.wallets i) = true ∧
        budgets i < u64Ceiling ∧ budgets i ≤ (s.wallets i).cash t.payment ∧
        (s.wallets i).cash t.good = 0 ∧ (s.wallets i).collateral t.good = 0 ∧
        (s.wallets i).debt t.good = 0 then
    some {s with wallets := fun i => refresh H { s.wallets i with
      cash := subAt (s.wallets i).cash t.payment (budgets i) }
                 locks := fun i => some (seals i,budgets i)}
  else none

@[expose] def creditLaunch (a : Account m) (p : Nat × Nat) : Account m :=
  refresh H {a with cash := addAt (addAt a.cash t.good p.1) t.payment p.2}

@[expose] def clearLaunch (now : Nat) (s : LaunchState m n) (orders : Fin n → FlowOrder)
    (salts : Fin n → Hash256) (c : TwoTickCert) (f : Fin n → Nat) : Option (LaunchState m n) :=
  if settleOpen now t.expirySlot = true ∧ t.clearAt ≤ now ∧
      checkTwoTickClearing (t.clearAt - t.bidEnd) t.grid orders c f = true ∧
      t.bidEnd ≤ now ∧ s.raised = false ∧ s.minted = 0 ∧ s.burned = 0 ∧ s.reserve = 0 ∧
      0 < c.volume ∧ 0 < c.priceTick ∧ (orders t.issuer).order.quantity ≤ t.hardCap ∧
      c.volume ≤ t.hardCap ∧ f t.issuer = c.volume ∧ s.budget t.issuer = t.floorReserve ∧
      t.good ≠ t.payment ∧
      ∀ i, launchFits (orders i) ∧ (orders i).order.isBuy = decide (i ≠ t.issuer) ∧
        accountOk H (s.wallets i) = true ∧
        s.locks i = some (launchSeal H t s i (orders i) (salts i), s.budget i) ∧
        (reserveFlow (orders i)).2 ≤ s.budget i ∧
        (i ≠ t.issuer → f i * c.priceTick ≤ s.budget i) then
    some ⟨fun i => if i = t.issuer then s.wallets i else
        creditLaunch H t (s.wallets i) (f i,s.budget i - f i * c.priceTick),
      fun _ => none, c.volume, true, 0, t.floorReserve + c.volume * c.priceTick⟩
  else none

/-- Return cash to its recorded owner even if a bidder never reveals.
The expiry path never mints or credits a launch token. -/
@[expose] def reclaimLaunchEscrow (now : Nat) (s : LaunchState m n) (i : Fin n) :
    Option (LaunchState m n) :=
  if refundOpen now t.expirySlot = true ∧ (s.locks i).isSome ∧
      s.raised = false ∧ t.good ≠ t.payment ∧ accountOk H (s.wallets i) = true then
    some {s with wallets := fun j =>
      if j = i then creditLaunch H t (s.wallets i) (0,s.budget i) else s.wallets j
                 locks := fun j => if j = i then none else s.locks j}
  else none

theorem launch_cutoff {now : Nat} {s z : LaunchState m n} {o : Fin n → FlowOrder}
    {salts : Fin n → Hash256} {c : TwoTickCert} {f : Fin n → Nat}
    (ok : clearLaunch H t now s o salts c f = some z) :
    checkTwoTickClearing (t.clearAt - t.bidEnd) t.grid o c f = true ∧
    t.bidEnd ≤ now ∧ z.minted = c.volume ∧ z.reserve = t.floorReserve + c.volume * c.priceTick ∧
    ∀ i, z.locks i = none ∧ reclaimLaunchEscrow H t now s i = none := by
  unfold clearLaunch at ok
  split at ok
  · next h =>
      cases ok
      have lt : now < t.expirySlot := of_decide_eq_true h.1
      refine ⟨h.2.2.1, h.2.2.2.1,rfl,rfl,fun i => ⟨rfl, ?_⟩⟩
      unfold reclaimLaunchEscrow
      exact ite_eq_right fun a => Nat.not_le_of_lt lt (of_decide_eq_true a.1)
  · cases ok

theorem launch_reclaim_once {now : Nat} {s z : LaunchState m n} {i : Fin n}
    (ok : reclaimLaunchEscrow H t now s i = some z) :
    t.expirySlot ≤ now ∧ z.minted = s.minted ∧ z.locks i = none ∧
    (z.wallets i).cash t.good = (s.wallets i).cash t.good ∧
    (z.wallets i).cash t.payment = (s.wallets i).cash t.payment + s.budget i ∧
    ∀ later, reclaimLaunchEscrow H t later z i = none := by
  unfold reclaimLaunchEscrow at ok
  split at ok
  · next h =>
      cases ok
      refine ⟨of_decide_eq_true h.1,rfl,ite_eq_left rfl,?_,?_,?_⟩
      · simp only [creditLaunch, refresh, addAt, h.2.2.2.1, ↓reduceIte, Nat.add_zero]
      · simp only [creditLaunch, refresh, addAt, Ne.symm h.2.2.2.1, ↓reduceIte]
      · intro later
        simp only [reclaimLaunchEscrow, ↓reduceIte, Option.isSome_none, Bool.false_eq_true,
          false_and, and_false]
  · cases ok

/-- Sole redemption path. Only the holder authorizes the burn. No caller
can choose the payout. The final holder consumes all remaining backing. -/
@[expose] def redeemLaunch (s : LaunchState m n) (i : Fin n) (qty : Nat)
    (sigs : List Hash256) : Option (LaunchState m n) :=
  let u := s.wallets i
  let due := floorQuote qty s.reserve s.supply
  if s.raised ∧ t.good ≠ t.payment ∧ 0 < qty ∧ qty ≤ s.supply ∧ qty ≤ u.cash t.good ∧
      ownerAuthorized H u sigs = true then
    let a := refresh H {u with cash := addAt (subAt u.cash t.good qty) t.payment due}
    some {s with wallets := fun j => if j = i then a else s.wallets j
                 burned := s.burned + qty
                 reserve := s.reserve - due}
  else none

theorem redeemLaunch_exact {s z : LaunchState m n} {i : Fin n} {x : Nat} {sigs : List Hash256}
    (ok : redeemLaunch H t s i x sigs = some z) :
    let due := x * s.reserve / s.supply
    z.minted = s.minted ∧ z.supply + x = s.supply ∧
    (z.wallets i).cash t.good + x = (s.wallets i).cash t.good ∧
    (z.wallets i).cash t.payment = (s.wallets i).cash t.payment + due ∧
    z.reserve + due = s.reserve ∧ (x = s.supply → z.reserve = 0) ∧
    s.reserve * z.supply ≤ z.reserve * s.supply := by
  unfold redeemLaunch at ok
  dsimp only at ok
  split at ok
  · next h =>
    cases ok
    obtain ⟨_,sep,pos,bound,funds,_⟩ := h
    have hc := Nat.lt_of_lt_of_le pos bound
    have enough : x * s.reserve / s.supply ≤ s.reserve :=
      Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ bound)
    refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
    · exact (congrArg (· + x) (Nat.sub_sub s.minted s.burned x).symm).trans
        (Nat.sub_add_cancel bound)
    · simp only [refresh, addAt, subAt, sep, ↓reduceIte, Nat.sub_add_cancel funds]
    · simp only [refresh, addAt, subAt, Ne.symm sep, ↓reduceIte, floorQuote]
    · exact Nat.sub_add_cancel enough
    · intro last
      change s.reserve - floorQuote x s.reserve s.supply = 0
      rw [floorQuote, last, Nat.mul_div_cancel_left _ hc, Nat.sub_self]
    · change s.reserve * (s.minted - (s.burned + x)) ≤
        (s.reserve - floorQuote x s.reserve s.supply) * s.supply
      rw [← Nat.sub_sub, ← show s.supply = s.minted - s.burned from rfl,
        Nat.mul_sub, Nat.sub_mul, Nat.mul_comm s.reserve x]
      exact Nat.sub_le_sub_left (Nat.div_mul_le_self _ _) _
  · cases ok

inductive LaunchAction (n : Nat) where
  | lock (now : Nat) (seals : Fin n → Hash256) (budgets : Fin n → Nat) (sigs : Fin n → List Hash256)
  | clear (now : Nat) (o : Fin n → FlowOrder) (salt : Fin n → Hash256) (c : TwoTickCert) (f : Fin n → Nat)
  | reclaim (now : Nat) (i : Fin n)
  | burn (i : Fin n) (qty : Nat) (sigs : List Hash256)

@[expose] def launchStep (s : LaunchState m n) (a : LaunchAction n) : Option (LaunchState m n) :=
  let proposed := match a with
    | .lock now seals budgets sigs => commitLaunch H t now s seals budgets sigs
    | .clear now o salt c f => clearLaunch H t now s o salt c f
    | .reclaim now i => reclaimLaunchEscrow H t now s i
    | .burn i qty sigs => redeemLaunch H t s i qty sigs
  proposed.filter fun z => decide (z.minted ≤ t.hardCap) && launchBacked t z

theorem launch_step_safe {s z : LaunchState m n} {a : LaunchAction n}
    (ok : launchStep H t s a = some z) :
    z.minted ≤ t.hardCap ∧ launchBacked t z = true ∧
      (0 < s.minted → z.minted = s.minted) := by
  unfold launchStep at ok
  obtain ⟨step, good⟩ := Option.filter_eq_some_iff.mp ok
  rw [Bool.and_eq_true, decide_eq_true_eq] at good
  refine ⟨good.1,good.2,fun pos => ?_⟩
  cases a with
  | lock =>
    simp only [commitLaunch] at step
    split at step <;> cases step
    rfl
  | clear =>
    simp only [clearLaunch] at step
    split at step
    · next h => exact (Nat.ne_of_gt pos h.2.2.2.2.2.1).elim
    · cases step
  | reclaim =>
    simp only [reclaimLaunchEscrow] at step
    split at step <;> cases step
    rfl
  | burn => exact (redeemLaunch_exact H t step).1

@[expose] def launchSchedule (s : LaunchState m n) (ops : List (LaunchAction n)) :=
  ops.foldl (fun st a => (launchStep H t st a).getD st) s

theorem launch_cap_floor_forever (s : LaunchState m n) (ops : List (LaunchAction n))
    (cap : s.minted ≤ t.hardCap) (floor : launchBacked t s = true) :
    let z := launchSchedule H t s ops
    z.minted ≤ t.hardCap ∧ launchBacked t z = true ∧
      (0 < s.minted → z.minted = s.minted) := by
  induction ops generalizing s with
  | nil => exact ⟨cap, floor, fun _ => rfl⟩
  | cons a rest ih =>
    unfold launchSchedule
    rw [List.foldl_cons]
    cases ok : launchStep H t s a with
    | none => exact ih s cap floor
    | some x =>
      obtain ⟨hc, hf, hm⟩ := launch_step_safe H t ok
      obtain ⟨hc', hf', hm'⟩ := ih x hc hf
      exact ⟨hc', hf', fun h => (hm' (Nat.lt_of_lt_of_eq h (hm h).symm)).trans (hm h)⟩

end Launch

/-- For a fixed set of authenticated openings, any two successful settlement
slots yield exactly the same uniform price, priority fills and recipient states. -/
theorem launch_no_time_priority {m n u v : Nat} {H : Compress} {t : LaunchTerms m n}
    {s x y : LaunchState m n} {book : Fin n → FlowOrder} {salt : Fin n → Hash256}
    {p q : TwoTickCert} {f g : Fin n → Nat}
    (early : clearLaunch H t u s book salt p f = some x)
    (late : clearLaunch H t v s book salt q g = some y) :
    p = q ∧ f = g ∧ x = y := by
  obtain ⟨rfl, rfl⟩ := twoTick_unique_fills (launch_cutoff H t early).1 (launch_cutoff H t late).1
  refine ⟨rfl, rfl, ?_⟩
  unfold clearLaunch at early late
  split at early <;> cases early
  split at late <;> cases late
  rfl

/-! ## Conditional claims, partition-of-unity backing and the proposal price gate -/

section Futarchy

open Aurora.Proof.MBP (headFin tailFin consFin emptyFinVec intRingModel vecDot)
variable {n : Nat} {X : Type}

/-- Claim counts and weights always have the same width. -/
@[expose] def payoutScale (w : Fin n → Nat) : Nat := finSumNat w
@[expose] def requiredActive (T : Fin n → Nat) : Nat := finMaxNat T

/-- Round the *aggregate* obligation up once, never each holder independently. -/
@[expose] def requiredResolved (T w : Fin n → Nat) : Nat :=
  (finSumNat (fun i => T i * w i) + (payoutScale w - 1)) / payoutScale w

private theorem liabilityCap (M : Nat) :
    {k : Nat} → (T w : Fin k → Nat) → (∀ i, T i ≤ M) →
    finSumNat (fun i => T i * w i) ≤ M * finSumNat w
  | 0, _, _, _ => by simp only [finSumNat, Nat.mul_zero, Nat.le_refl]
  | k + 1, T, w, h => by
    rw [finSumNat, finSumNat, Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right (headFin w) (h 0))
      (liabilityCap M (tailFin T) (tailFin w) (fun i => h i.succ))

theorem requiredResolved_le_requiredActive (T w : Fin n → Nat) (pos : 0 < payoutScale w) :
    requiredResolved T w ≤ requiredActive T := by
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul pos).mpr
  rw [Nat.succ_mul]
  exact Nat.add_lt_add_of_le_of_lt (liabilityCap _ T w (le_finMaxNat T))
    (Nat.sub_one_lt (Nat.ne_of_gt pos))

private theorem liabilityFlat (q : Nat) :
    {k : Nat} → (w : Fin k → Nat) →
    finSumNat (fun i => q * w i) = q * finSumNat w
  | 0, _ => (Nat.mul_zero q).symm
  | _ + 1, w => by
    rw [finSumNat, finSumNat, Nat.mul_add, ← liabilityFlat q (tailFin w)]
    rfl

theorem complete_set_exact (q : Nat) (w : Fin n → Nat) (pos : 0 < payoutScale w) :
    requiredResolved (fun _ => q) w = q := by
  unfold requiredResolved
  rw [liabilityFlat]
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left (Nat.sub_one_lt (Nat.ne_of_gt pos)) _
  · exact (Nat.le_div_iff_mul_le pos).mpr (Nat.le_add_right _ _)

/-- One clamped cubic B-spline span. The three rounds distribute mass left and
right at the exact grid coordinate. No intermediate rounding or endpoint gap. -/
@[expose] def cubicBSpline (grid : Nat) (t : Fin (grid + 1)) : Fin 4 → Nat :=
  let a := grid - t.val
  let b := t.val
  let x := a * a
  let y := b * a + a * b
  let z := b * b
  consFin (a * x) (consFin (b * x + a * y) (consFin (b * y + a * z) (consFin (b * z) emptyFinVec)))

theorem cubicBSpline_partition (grid : Nat) (t : Fin (grid + 1)) :
    payoutScale (cubicBSpline grid t) = grid * grid * grid := by
  let a := grid - t.val
  let b := t.val
  change a*(a*a) + ((b*(a*a) + a*(b*a+a*b)) +
    ((b*(b*a+a*b) + a*(b*b)) + (b*(b*b) + 0))) = _
  have h : a + b = grid := Nat.sub_add_cancel (Nat.le_of_lt_succ t.isLt)
  calc
    _ = (a+b)*((a+b)*(a+b)) := by
      simp only [Nat.add_zero, Nat.mul_add, Nat.add_mul, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm]
    _ = _ := by rw [h, Nat.mul_assoc]

/-- The off branch never needs B. Missing active evidence leaves both
amounts at zero and keeps the principal locked. The pair is (claim reserve, refund). -/
@[expose] def conditionalSettlement (T w : Fin n → Nat) (actual target deposit : Nat) : Nat × Nat :=
  if actual = target then
    if 0 < payoutScale w then (requiredResolved T w, 0) else (0, 0)
  else (0, deposit)

theorem conditional_off_refund (T w : Fin n → Nat) (actual target deposit : Nat)
    (off : actual ≠ target) : conditionalSettlement T w actual target deposit = (0, deposit) :=
  ite_eq_right off

theorem conditional_zero_scale_hold (T w : Fin n → Nat) (target deposit : Nat)
    (missing : payoutScale w = 0) :
    conditionalSettlement T w target target deposit = (0, 0) := by
  rw [conditionalSettlement, ite_eq_left rfl, missing, ite_eq_right (Nat.lt_irrefl _)]

theorem futarchy_conditional_refund_and_solvency (T w : Fin n → Nat)
    (actual target deposit : Nat) (funded : requiredActive T ≤ deposit) :
    let paid := conditionalSettlement T w actual target deposit
    (actual ≠ target → paid = (0, deposit)) ∧ paid.1 + paid.2 ≤ deposit := by
  dsimp only [conditionalSettlement]
  split
  · next h =>
    split
    · next pos => exact ⟨fun ne => (ne h).elim, Nat.le_trans (requiredResolved_le_requiredActive T w pos) funded⟩
    · exact ⟨fun ne => (ne h).elim, Nat.zero_le _⟩
  · exact ⟨fun _ => rfl, Nat.le_of_eq (Nat.zero_add deposit)⟩

/-- Signed quantities include short positions. -/
@[expose] def outcomeValue (u : Fin n → Int) (w : Fin n → Nat) : Int :=
  vecDot intRingModel u (fun i => (w i : Int))

@[expose] def atomMixture (basis : X → Fin n → Nat) (atoms : List (X × Nat)) (i : Fin n) : Nat :=
  (atoms.map (fun a => a.2 * basis a.1 i)).sum

/-- Carathéodory certificates for the four-claim simplex. The same checker
works at any width as a sufficient gate. Wider markets may need more atoms.
The fixed market basis evaluates results, never caller-supplied payout rows. -/
@[expose] def checkFutarchyPrice (basis : X → Fin n → Nat) (D : Nat)
    (price : Fin n → Nat) (atoms : List (X × Nat)) : Bool :=
  let mass := (atoms.map Prod.snd).sum
  decide (0 < D ∧ atoms.length ≤ 4 ∧ 0 < mass ∧ payoutScale price = D ∧
    (∀ a ∈ atoms, 0 < a.2 ∧ payoutScale (basis a.1) = D) ∧
    ∀ i, mass * price i = atomMixture basis atoms i)

private theorem outcome_reweight :
    {k : Nat} → (u : Fin k → Int) → (x y : Fin k → Nat) → (m : Nat) →
    outcomeValue u (fun i => m * x i + y i) = (m : Int) * outcomeValue u x + outcomeValue u y
  | 0, _, _, _, _ => by
    change 0 = _ * (0 : Int) + 0
    rw [Int.mul_zero, Int.zero_add]
  | _ + 1, u, x, y, m => by
    change headFin u * ((m * headFin x + headFin y : Nat) : Int) +
      outcomeValue (tailFin u) (fun i => m * tailFin x i + tailFin y i) =
      (m : Int) * (headFin u * ((headFin x : Nat) : Int) + outcomeValue (tailFin u) (tailFin x)) +
        (headFin u * ((headFin y : Nat) : Int) + outcomeValue (tailFin u) (tailFin y))
    rw [outcome_reweight, Int.natCast_add, Int.natCast_mul, Int.mul_add,
      Int.mul_left_comm (headFin u), Int.mul_add (m : Int)]
    rw [Int.add_assoc, Int.add_left_comm (headFin u * ((headFin y : Nat) : Int)), ← Int.add_assoc]

private theorem outcome_zero : {k : Nat} → (u : Fin k → Int) → outcomeValue u (fun _ => 0) = 0
  | 0, _ => rfl
  | _ + 1, u => by
    change headFin u * (0 : Int) + outcomeValue (tailFin u) (fun _ => 0) = 0
    rw [Int.mul_zero, Int.zero_add, outcome_zero]

/-- Every lower bound on reachable values of *any* signed portfolio also
bounds its purchase cost. In particular no sure nonnegative terminal position
can be bought at a negative price. -/
theorem futarchy_no_dutch_book (basis : X → Fin n → Nat) (D : Nat)
    (price : Fin n → Nat) (atoms : List (X × Nat)) (ok : checkFutarchyPrice basis D price atoms = true)
    (u : Fin n → Int) (lo : Int) (floorValue : ∀ x, lo ≤ outcomeValue u (basis x)) :
    lo ≤ outcomeValue u price := by
  simp only [checkFutarchyPrice, decide_eq_true_eq] at ok
  obtain ⟨_, _, pos, _, _, mix⟩ := ok
  have bound (as' : List (X × Nat)) :
      ((as'.map Prod.snd).sum : Int) * lo ≤ outcomeValue u (atomMixture basis as') := by
    induction as' with
    | nil =>
      change (0 : Int) * lo ≤ outcomeValue u (fun _ => 0)
      rw [Int.zero_mul, outcome_zero]
      exact Int.le_refl _
    | cons a rest ih =>
      change ((a.2 + (rest.map Prod.snd).sum : Nat) : Int) * lo ≤
        outcomeValue u (fun i => a.2 * basis a.1 i + atomMixture basis rest i)
      rw [Int.natCast_add, Int.add_mul, outcome_reweight]
      exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left (floorValue a.1) (Int.natCast_nonneg _)) ih
  have eq := outcome_reweight u price (fun _ => 0) (atoms.map Prod.snd).sum
  rw [outcome_zero, Int.add_zero] at eq
  apply Int.le_of_mul_le_mul_left _ (Int.natCast_pos.mpr pos)
  rw [← eq]
  simp only [Nat.add_zero, mix]
  exact bound atoms

/-- Evaluate both conditional books using the same scale and signed decision
metric. Releasing a proposal requires a strict improvement over rejection. -/
@[expose] def checkFutarchyProposal (basis : X → Fin n → Nat) (D : Nat)
    (metric : Fin n → Int) (approve reject : Fin n → Nat) (yes no : List (X × Nat)) : Bool :=
  checkFutarchyPrice basis D approve yes && checkFutarchyPrice basis D reject no &&
  decide (outcomeValue metric reject < outcomeValue metric approve)

theorem futarchy_proposal_sound (basis : X → Fin n → Nat) (D : Nat)
    (metric : Fin n → Int) (approve reject : Fin n → Nat) (yes no : List (X × Nat))
    (ok : checkFutarchyProposal basis D metric approve reject yes no = true) :
    outcomeValue metric reject < outcomeValue metric approve ∧
    ∀ u lo, (∀ x, lo ≤ outcomeValue u (basis x)) →
      lo ≤ outcomeValue u approve ∧ lo ≤ outcomeValue u reject := by
  simp only [checkFutarchyProposal, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨ok.2, fun u lo h =>
    ⟨futarchy_no_dutch_book basis D approve yes ok.1.1 u lo h,
     futarchy_no_dutch_book basis D reject no ok.1.2 u lo h⟩⟩

/-- Four distinct reachable coordinates per branch. The final coordinate is
the decision metric. A price concentrated on one interior claim fails the same gate. -/
theorem futarchy_four_atom_witness :
    let approve := fun i : Fin 4 => if i.val = 3 then 9 else 6
    let reject := fun i : Fin 4 => if i.val = 0 then 9 else 6
    let metric := fun i : Fin 4 => if i.val = 3 then (1 : Int) else 0
    let yes : List (Fin 4 × Nat) := [(0,1), (1,3), (2,3), (3,2)]
    let no : List (Fin 4 × Nat) := [(0,2), (1,3), (2,3), (3,1)]
    checkFutarchyProposal (cubicBSpline 3) 27 metric approve reject yes no = true ∧
    checkFutarchyPrice (cubicBSpline 3) 27 (fun i => if i.val = 1 then 27 else 0) yes = false := by
  decide

/-- One complete set short two units of claim 1 pays at least three
on every grid point, yet costs −27 at this simplex corner. No alternative
mixture can certify it. -/
theorem futarchy_interior_corner_excluded (atoms : List (Fin 4 × Nat)) :
    checkFutarchyPrice (cubicBSpline 3) 27 (fun i => if i.val = 1 then 27 else 0) atoms ≠ true := by
  intro ok
  let u := fun i : Fin 4 => if i.val = 1 then (-1 : Int) else 1
  have h := futarchy_no_dutch_book _ _ _ _ ok u 3 (by decide)
  exact Int.not_le_of_gt (show (-27 : Int) < 3 by decide) h

theorem futarchy_conditional_witness :
    let w := cubicBSpline 3 1
    let T := fun i : Fin 4 => if i.val = 1 then 5 else 0
    requiredActive T = 5 ∧ payoutScale w = 27 ∧
    conditionalSettlement T w 1 1 5 = (3, 0) ∧ conditionalSettlement T w 0 1 5 = (0, 5) := by
  decide

end Futarchy


/-- The approved parameter image and both bundle digests are checked at
installation. The host advances the generation on every successful install. -/
structure GovernanceAction where
  baseline : Hash256
  candidate : Hash256
  parameters : Hash256
  generation : Nat
  deriving DecidableEq

/-- One precommitted arm of one epoch. The mark is a signed KPI numerator
in units of grid³. Volume and stake are fixed before any report. -/
structure CoverLot where
  reference : Int
  volume : Nat
  stake : Nat
  deriving DecidableEq

local instance : DecidableEq (Fin 4 → Int) :=
  fun a b => decidable_of_iff (∀ i, a i = b i) ⟨funext, fun h => congrFun h⟩

structure FutarchyPolicy where
  action : GovernanceAction
  first : Nat
  metric : Fin 4 → Int
  tickOffset : Nat
  hurdle : Nat
  minDepth : Nat
  coverVault : UInt64
  proposer : UInt64
  bondAsset : Nat
  schedule : List (CoverLot × CoverLot)
  ledgerId : Hash256
  oracleSeed : Hash256
  oracleRoot : Hash256
  deriving DecidableEq

/-- The funded lock binds the window before trading. Its claim reserve is
settled after the decision, when the post-upgrade KPI is available. -/
local instance : DecidableEq (Fin 4 → Nat) :=
  fun a b => decidable_of_iff (∀ i, a i = b i) ⟨funext, fun h => congrFun h⟩

structure DecisionLock (m grid : Nat) where
  funds : Escrow m
  claims : Fin 4 → Nat
  target : Nat
  claimsVault : UInt64
  policy : FutarchyPolicy
  deriving DecidableEq

/-- A sealed order cannot be replayed across batches without contradicting
binding. This is local to the inputs actually compared. -/
theorem launch_batch_bound {m n : Nat} (H : Compress) (t t' : LaunchTerms m n)
    (s s' : LaunchState m n) (i j : Fin n) (o o' : FlowOrder) (salt salt' : Hash256)
    (same : launchSeal H t s i o salt = launchSeal H t' s' j o' salt') :
    t.batch = t'.batch ∨ Hash256Collision H := by
  have step {a b c d : Hash256} (h : H a b = H c d) :
      (a = c ∧ b = d) ∨ Hash256Collision H := by
    if ac : a = c then
      if bd : b = d then exact .inl ⟨ac,bd⟩
      else exact .inr ⟨a,b,c,d,.inr bd,h⟩
    else exact .inr ⟨a,b,c,d,.inl ac,h⟩
  unfold launchSeal at same
  rcases step same with h | h
  · rcases step h.2 with e | e
    · rcases step e.2 with q | q
      · exact .inl (congrArg Hash256.w3 q.1)
      · exact .inr q
    · exact .inr e
  · exact .inr h

end Aurora.Protocol.DreggFiSpine

end
