module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.DreggFi.DarkVenues
public import Aurora.Protocol.DreggFi.VenueAuthority
public import Aurora.Protocol.DreggFi.FutarchyScore

set_option autoImplicit false
set_option backward.match.sparseCases false

public section
namespace Aurora.Protocol.DreggFiSpine

open Aurora.Prelude
open Aurora.Protocol.CustodyAndDreggFi

/-!
The adapter authenticates the sealed, reserved Flow books for each epoch
and the treasury's fixed cover schedule. The clearing certificate selects
a single KPI price tick. Both its spline replication and the pre-trade mark
must be attainable. The static offset permits signed KPI metrics.
-/

structure SplineQuote (grid : Nat) where
  price : Fin 4 → Nat
  atoms : List (Fin (grid + 1) × Nat)

structure CoveredBranch (grid : Nat) where
  mark : SplineQuote grid
  quote : SplineQuote grid
  traders : Nat
  book : Fin traders → FlowOrder
  clearing : TwoTickCert
  fills : Fin traders → Nat

structure CoveredEpoch (grid : Nat) where
  epoch : Nat
  approve : CoveredBranch grid
  reject : CoveredBranch grid

variable {grid m : Nat}

@[expose] def SplineQuote.valid (q : SplineQuote grid) :=
  checkFutarchyPrice (cubicBSpline grid) (grid * grid * grid) q.price q.atoms

@[expose] def checkCoveredBranch (p : FutarchyPolicy) (lot : CoverLot)
    (b : CoveredBranch grid) : Bool :=
  b.mark.valid && b.quote.valid &&
  checkTwoTickClearing 1 b.clearing.gridSize b.book b.clearing b.fills &&
  decide (0 < lot.stake ∧ 0 < lot.volume ∧ b.clearing.volume = lot.volume ∧
    outcomeValue p.metric b.mark.price = lot.reference ∧
    outcomeValue p.metric b.quote.price + p.tickOffset = (b.clearing.priceTick : Int))

theorem coveredBranch_sound {p : FutarchyPolicy} {lot : CoverLot} {b : CoveredBranch grid}
    (ok : checkCoveredBranch p lot b = true) :
    0 < lot.stake ∧ 0 < lot.volume ∧ b.clearing.volume = lot.volume ∧
    outcomeValue p.metric b.mark.price = lot.reference ∧
    outcomeValue p.metric b.quote.price + p.tickOffset = (b.clearing.priceTick : Int) ∧
    (∀ den x, RationalCompetitor 1 b.book den x →
      reportedSurplus b.book x ≤ (den : Int) * reportedSurplus b.book b.fills) ∧
    ∀ u lo, (∀ t, lo ≤ outcomeValue u (cubicBSpline grid t)) →
      lo ≤ outcomeValue u b.mark.price ∧ lo ≤ outcomeValue u b.quote.price := by
  simp only [checkCoveredBranch, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨mark, quote⟩, clear⟩, stake, vol, same, ref, tick⟩ := ok
  exact ⟨stake, vol, same, ref, tick, twoTick_maximal_surplus clear, fun u lo bound =>
    ⟨futarchy_no_dutch_book _ _ _ _ mark u lo bound, futarchy_no_dutch_book _ _ _ _ quote u lo bound⟩⟩

/-- There is exactly one pair at each consecutive epoch, in order.
Reject both short and extended windows before folding any prices. -/
@[expose] def checkCoverWindow (p : FutarchyPolicy) :
    Nat → List (CoverLot × CoverLot) → List (CoveredEpoch grid) → Bool
  | _, [], [] => true
  | t, (a,b) :: lots, e :: es =>
    decide (e.epoch = t) && checkCoveredBranch p a e.approve &&
      checkCoveredBranch p b e.reject && checkCoverWindow p (t+1) lots es
  | _, _, _ => false

theorem coverWindow_complete (p : FutarchyPolicy) (t : Nat) (lots : List (CoverLot × CoverLot))
    (es : List (CoveredEpoch grid)) (ok : checkCoverWindow p t lots es = true) :
    es.length = lots.length ∧
    es.map CoveredEpoch.epoch = List.range' t lots.length ∧
    ∀ row ∈ lots.zip es, checkCoveredBranch p row.1.1 row.2.approve = true ∧
      checkCoveredBranch p row.1.2 row.2.reject = true := by
  induction lots generalizing t es with
  | nil =>
    cases es with
    | cons => cases ok
    | nil => exact ⟨rfl, rfl, fun _ h => by cases h⟩
  | cons pair lots ih =>
    cases es with
    | nil => cases ok
    | cons head es =>
      rcases pair with ⟨a,b⟩
      simp only [checkCoverWindow, Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨len, order, rest⟩ := ih (t+1) es ok.2
      refine ⟨congrArg Nat.succ len, ?_, ?_⟩
      · rw [List.map_cons, ok.1.1.1, order]
        rfl
      · intro row h
        rcases List.mem_cons.mp h with h | h
        · subst row
          exact ⟨ok.1.1.2, ok.1.2⟩
        · exact rest row h

@[expose] def branchScore (p : FutarchyPolicy) (es : List (CoveredEpoch grid))
    (approve : Bool) : CoveredScore :=
  (p.schedule.zip es).foldl (fun s row =>
    let lot := if approve then row.1.1 else row.1.2
    let b := if approve then row.2.approve else row.2.reject
    let w := b.clearing.volume * lot.stake
    ⟨s.depth + w, s.reference + (w : Int) * lot.reference,
      s.reported + (w : Int) * outcomeValue p.metric b.quote.price⟩) ⟨0,0,0⟩

@[expose] def FutarchyPolicy.close (p : FutarchyPolicy) := p.first + p.schedule.length

@[expose] def checkCoveredFrame (p : FutarchyPolicy) (es : List (CoveredEpoch grid)) : Bool :=
  let a := branchScore p es true
  let b := branchScore p es false
  decide (2 ≤ p.schedule.length ∧ 0 < p.hurdle ∧ 0 < p.minDepth ∧
    p.minDepth ≤ a.depth ∧ p.minDepth ≤ b.depth) &&
    checkCoverWindow p p.first p.schedule es

@[expose] def checkCoveredDecision (p : FutarchyPolicy) (es : List (CoveredEpoch grid)) : Bool :=
  checkCoveredFrame p es && (branchScore p es true).beats (branchScore p es false)
    (p.hurdle * (grid * grid * grid))

@[expose] def decisionToll (p : FutarchyPolicy) (es : List (CoveredEpoch grid)) :=
  (branchScore p es true).toll + (branchScore p es false).toll

/-! The policy fixes the ledger, both code digests, the parameter image,
the generation and the public verification key. The wire uses framed
lists and separates the oracle's two duties. Only signed magnitudes below
2^128 enter the scalar codec. -/

@[expose] def decisionInt (x : Int) : List Nat :=
  [(decide (x < 0)).toNat,x.natAbs]

@[expose] def lotFields (l : CoverLot) := decisionInt l.reference ++ [l.volume,l.stake]

@[expose] def policyFields (p : FutarchyPolicy) :=
  [p.first,p.tickOffset,p.hurdle,p.minDepth,p.bondAsset,p.action.generation,
    p.schedule.length] ++
    (List.finRange 4).flatMap (fun i => decisionInt (p.metric i)) ++
    p.schedule.flatMap (fun (a,b) => lotFields a ++ lotFields b)

@[expose] def decisionFields (e : DecisionLock m grid) :=
  [m,grid,e.funds.asset.val,e.funds.principal,e.funds.expirySlot,e.target] ++
    (List.finRange 4).map e.claims

@[expose] def decisionWire (e : DecisionLock m grid) : Bool :=
  (decisionFields e ++ policyFields e.policy).all (fun x => decide (x < 2^128))

@[expose] def decisionHash (H : Compress) (tag : UInt64) (xs : List Nat) :=
  xs.foldl (fun acc x => H acc (natDigest H x)) (H ⟨tag,0,0,0⟩ (natDigest H xs.length))

@[expose] def policyDigest (H : Compress) (p : FutarchyPolicy) : Hash256 :=
  let keys := H p.ledgerId (H p.oracleSeed p.oracleRoot)
  let action := H p.action.baseline (H p.action.candidate p.action.parameters)
  let actors := H ⟨0x504f4c,p.coverVault,p.proposer,0⟩ keys
  H (H actors action) (decisionHash H 0x504f4c494359 (policyFields p))

@[expose] def decisionDigest (H : Compress) (e : DecisionLock m grid) : Hash256 :=
  H (H (policyDigest H e.policy) e.funds.owner)
    (H ⟨0x4c4f434b,e.funds.vaultId,e.claimsVault,0⟩ (decisionHash H 0x4b5049 (decisionFields e)))

@[expose] def SplineQuote.fields (q : SplineQuote grid) :=
  (List.finRange 4).map q.price ++ [q.atoms.length] ++ q.atoms.flatMap (fun a => [a.1.val,a.2])

@[expose] def CoveredBranch.fields (b : CoveredBranch grid) :=
  let c := b.clearing
  [b.traders,c.gridSize,c.priceTick,c.refTick,c.volume] ++ b.mark.fields ++ b.quote.fields ++
    (List.finRange b.traders).flatMap fun i =>
      let o := (b.book i).order
      [o.orderId.toNat,o.revenueCap.toNat,o.isBuy.toNat,o.limitPrice,o.quantity,
        (b.book i).maxRatePerSlot,b.fills i]

@[expose] def windowFields (es : List (CoveredEpoch grid)) :=
  grid :: es.length :: es.flatMap (fun e => e.epoch :: (e.approve.fields ++ e.reject.fields))

@[expose] def voteMessage (p : FutarchyPolicy) (old lock : Hash256)
    (es : List (CoveredEpoch grid)) :=
  let H := defaultCompress256
  H (H (policyDigest H p) (H old lock))
    (decisionHash H 0x564f5445 (windowFields es))

@[expose] def verifyDecisionWire (p : FutarchyPolicy) (message : Hash256)
    (sig : ByteArray) : Bool :=
  sig.size == std128Jorts.wireBytes &&
    (Endorsement.mk p.oracleSeed p.oracleRoot sig).verifies message

@[expose] def verifyVote (p : FutarchyPolicy) (old lock : Hash256)
    (es : List (CoveredEpoch grid)) (sig : ByteArray) : Bool :=
  (policyFields p ++ windowFields es).all (fun x => decide (x < 2^128)) &&
    verifyDecisionWire p (voteMessage p old lock es) sig

structure DecisionCertificate (grid : Nat) where
  actual : Nat
  result : Option (Fin (grid+1))
  signature : ByteArray

/-- The signature covers the two parent outcomes jointly. The option tag
distinguishes missing B from the valid left endpoint of the spline. -/
@[expose] def resolutionMessage (old : Hash256) (now : Nat)
    (e : DecisionLock m grid) (c : DecisionCertificate grid) :=
  let H := defaultCompress256
  H (H old (decisionDigest H e)) (decisionHash H 0x5245534f4c5645
    [now, c.actual, c.result.isSome.toNat, c.result.elim 0 Fin.val])

@[expose] def parentReady (e : DecisionLock m grid) (c : DecisionCertificate grid) : Bool :=
  if c.actual = e.target then
    match c.result with
    | none => false
    | some x => decide (0 < grid ∧ payoutScale (cubicBSpline grid x) = grid * grid * grid)
  else true

/-- Pending collateral never reverts on timeout. An oracle may settle after
expiry, but cannot substitute a missing or zero-scale KPI on the active arm. -/
@[expose] def settleDecision (H : Compress) (now : Nat) (e : DecisionLock m grid)
    (s : Account m) (c : DecisionCertificate grid) : Option (Account m × Nat) :=
  let f := e.funds
  if parentReady e c = true ∧ decisionWire e = true ∧
      e.policy.close ≤ now ∧ now < 2^128 ∧ c.actual < 2^128 ∧
      f.matchesOwner H s = true ∧ requiredActive e.claims ≤ f.principal ∧
      verifyDecisionWire e.policy (resolutionMessage (commitBonsaiVault H s.vault) now e c)
        c.signature = true then
    let w := c.result.elim (fun _ => 0) (cubicBSpline grid)
    let due := conditionalSettlement e.claims w c.actual e.target f.principal
    some (f.unlock H s (f.principal - due.1), due.1)
  else none

theorem decision_active_needs_outcome (H : Compress) (now : Nat)
    (e : DecisionLock m grid) (s : Account m) (sig : ByteArray) :
    settleDecision H now e s ⟨e.target,none,sig⟩ = none := by
  simp only [settleDecision, parentReady, ↓reduceIte, Bool.false_eq_true, false_and]

/-- Off-condition settlement needs only A. The returned cash and issuer
are pinned to this lock, including after expiry. -/
theorem decision_off_refund (H : Compress) (now : Nat) (e : DecisionLock m grid)
    (s : Account m) (c : DecisionCertificate grid)
    (off : c.actual ≠ e.target) (wire : decisionWire e = true)
    (live : e.policy.close ≤ now) (slot : now < 2^128) (selector : c.actual < 2^128)
    (owner : e.funds.matchesOwner H s = true) (funded : requiredActive e.claims ≤ e.funds.principal)
    (attested : verifyDecisionWire e.policy (resolutionMessage (commitBonsaiVault H s.vault)
      now e c) c.signature = true) :
    settleDecision H now e s c = some (e.funds.unlock H s e.funds.principal, 0) := by
  simp only [settleDecision, parentReady, off, wire, live, slot, selector, owner,
    funded, attested, ↓reduceIte, and_self, conditionalSettlement, Nat.sub_zero]

theorem decision_resolution_sound (H : Compress) (now : Nat)
    (e : DecisionLock m grid) (s z : Account m) (c : DecisionCertificate grid) (paid : Nat)
    (ok : settleDecision H now e s c = some (z,paid)) :
    verifyDecisionWire e.policy (resolutionMessage (commitBonsaiVault H s.vault) now e c)
        c.signature = true ∧
    (c.actual ≠ e.target → paid = 0 ∧ z = e.funds.unlock H s e.funds.principal) ∧
    (c.actual = e.target → ∃ x, c.result = some x ∧ 0 < grid ∧
      payoutScale (cubicBSpline grid x) = grid * grid * grid ∧
      paid = requiredResolved e.claims (cubicBSpline grid x) ∧ paid ≤ e.funds.principal) := by
  unfold settleDecision at ok
  dsimp only at ok
  split at ok
  · next h =>
    obtain ⟨ready,_,_,_,_,_,funded,signed⟩ := h
    cases ok
    refine ⟨signed,fun off => ?_,fun on => ?_⟩
    · simp only [conditionalSettlement, off, ↓reduceIte, Nat.sub_zero, and_self]
    · rw [parentReady, ite_eq_left on] at ready
      cases hx : c.result with
      | none => rw [hx] at ready; cases ready
      | some x =>
        rw [hx] at ready
        have good : 0 < grid ∧ payoutScale (cubicBSpline grid x) = grid * grid * grid :=
          of_decide_eq_true ready
        have pos : 0 < payoutScale (cubicBSpline grid x) := by
          rw [good.2]
          exact Nat.mul_pos (Nat.mul_pos good.1 good.1) good.1
        refine ⟨x,rfl,good.1,good.2,?_⟩
        simp only [Option.elim_some, conditionalSettlement, on, pos, ↓reduceIte]
        exact ⟨True.intro, Nat.le_trans (requiredResolved_le_requiredActive _ _ pos) funded⟩
  · cases ok

/-- A verified decision carries its actual transcript. Authorization also
requires an authenticated ledger event consuming the registered bond. -/
structure FutarchyDecisionPermit (grid : Nat) where
  policy : FutarchyPolicy
  epochs : List (CoveredEpoch grid)
  previous : Hash256
  lockRoot : Hash256
  signature : ByteArray
  approved : checkCoveredDecision policy epochs = true

theorem futarchy_permit_sound (v : FutarchyDecisionPermit grid) :
    let p := v.policy
    let a := branchScore p v.epochs true
    let b := branchScore p v.epochs false
    2 ≤ p.schedule.length ∧ 0 < p.hurdle ∧ 0 < p.minDepth ∧
    p.minDepth ≤ a.depth ∧ p.minDepth ≤ b.depth ∧
    checkCoverWindow p p.first p.schedule v.epochs = true ∧
    (b.reported + ((p.hurdle * (grid * grid * grid) : Nat) : Int) * b.depth) * a.depth ≤
      a.reported * b.depth := by
  have ok := v.approved
  simp only [checkCoveredDecision, checkCoveredFrame, CoveredScore.beats, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨len, hurdle, pos, yes, no⟩, window⟩, _, _, win⟩ := ok
  exact ⟨len, hurdle, pos, yes, no, window, win⟩

/-- Preview the funded post-vote reserve. A successful preview alone has
no authority to emit a permit or change a ledger. -/
@[expose] def reserveDecision (now : Nat) (e : DecisionLock m grid)
    (es : List (CoveredEpoch grid)) : Option (DecisionLock m grid) :=
  let toll := decisionToll e.policy es
  if now = e.policy.close ∧ now < e.funds.expirySlot ∧
      e.policy.proposer = e.funds.vaultId ∧ e.policy.bondAsset = e.funds.asset.val ∧
      requiredActive e.claims + toll ≤ e.funds.principal ∧ checkCoveredDecision e.policy es = true then
    some {e with funds := {e.funds with principal := e.funds.principal - toll}}
  else none

theorem reserveDecision_funded {now : Nat} {e z : DecisionLock m grid}
    {es : List (CoveredEpoch grid)} (ok : reserveDecision now e es = some z) :
    now = e.policy.close ∧ now < e.funds.expirySlot ∧
    checkCoveredDecision e.policy es = true ∧ e.policy.proposer = e.funds.vaultId ∧
    e.policy.bondAsset = e.funds.asset.val ∧ requiredActive z.claims ≤ z.funds.principal ∧
    z.funds.principal + decisionToll e.policy es = e.funds.principal := by
  unfold reserveDecision at ok
  dsimp only at ok
  split at ok
  · next funds =>
    cases ok
    obtain ⟨time,live,proposer,asset,cash,approved⟩ := funds
    exact ⟨time, live, approved, proposer, asset, Nat.le_sub_of_add_le cash,
      Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left _ _) cash)⟩
  · cases ok

@[expose] def voteDecision (old : Hash256) (now : Nat) (e : DecisionLock m grid)
    (es : List (CoveredEpoch grid)) (sig : ByteArray) :
    Option (DecisionLock m grid × FutarchyDecisionPermit grid) :=
  let root := decisionDigest defaultCompress256 e
  if decisionWire e = true ∧ verifyVote e.policy old root es sig = true then
    match h : reserveDecision now e es with
    | none => none
    | some z => some (z, ⟨e.policy,es,old,root,sig,(reserveDecision_funded h).2.2.1⟩)
  else none

theorem voteDecision_funded {old : Hash256} {now : Nat} {e z : DecisionLock m grid}
    {es : List (CoveredEpoch grid)} {v : FutarchyDecisionPermit grid} {sig : ByteArray}
    (ok : voteDecision old now e es sig = some (z,v)) :
    now = e.policy.close ∧ now < e.funds.expirySlot ∧
    v.policy = e.policy ∧ v.epochs = es ∧ v.policy.proposer = e.funds.vaultId ∧
    v.policy.bondAsset = e.funds.asset.val ∧ requiredActive z.claims ≤ z.funds.principal ∧
    z.funds.principal + decisionToll v.policy v.epochs = e.funds.principal ∧
    verifyVote v.policy v.previous v.lockRoot v.epochs v.signature = true ∧
    v.previous = old ∧ v.lockRoot = decisionDigest defaultCompress256 e := by
  unfold voteDecision at ok
  dsimp only at ok
  split at ok
  · next gate =>
    split at ok
    · cases ok
    · next reserve =>
      cases ok
      obtain ⟨time,live,_,proposer,asset,cash,toll⟩ := reserveDecision_funded reserve
      exact ⟨time,live,rfl,rfl,proposer,asset,cash,toll,gate.2,rfl,rfl⟩
  · cases ok

theorem vote_missing_signature (old : Hash256) (now : Nat) (e : DecisionLock m grid)
    (es : List (CoveredEpoch grid)) : voteDecision old now e es ByteArray.empty = none := by
  unfold voteDecision
  apply ite_eq_right
  intro h
  have size := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h.2).2).1
  exact Bool.false_ne_true size

/-- Both valid outcomes move the bond. Only an approval emits a permit.
The losing branch is independently signed, so withholding a winning book
and presenting no data cannot manufacture a rejection. -/
@[expose] def clearDecision (old : Hash256) (now : Nat) (e : DecisionLock m grid)
    (es : List (CoveredEpoch grid)) (sig : ByteArray) :
    Option (DecisionLock m grid × Option (FutarchyDecisionPermit grid)) :=
  if checkCoveredDecision e.policy es then
    (voteDecision old now e es sig).map fun (z,v) => (z, some v)
  else
    let toll := decisionToll e.policy es
    if now = e.policy.close ∧ now < e.funds.expirySlot ∧
        e.policy.proposer = e.funds.vaultId ∧ e.policy.bondAsset = e.funds.asset.val ∧
        requiredActive e.claims + toll ≤ e.funds.principal ∧
        checkCoveredFrame e.policy es = true ∧ decisionWire e = true ∧
        verifyVote e.policy old (decisionDigest defaultCompress256 e) es sig = true then
      some ({e with funds := {e.funds with principal := e.funds.principal - toll}}, none)
    else none

theorem clearDecision_paid {old : Hash256} {now : Nat} {e z : DecisionLock m grid}
    {es : List (CoveredEpoch grid)} {v : Option (FutarchyDecisionPermit grid)} {sig : ByteArray}
    (ok : clearDecision old now e es sig = some (z,v)) :
    z.funds.principal + decisionToll e.policy es = e.funds.principal ∧
    requiredActive z.claims ≤ z.funds.principal ∧
    checkCoveredFrame e.policy es = true ∧
    v.isSome = checkCoveredDecision e.policy es ∧
    ∀ permit, v = some permit → voteDecision old now e es sig = some (z,permit) := by
  unfold clearDecision at ok
  split at ok
  · next win =>
    cases h : voteDecision old now e es sig with
    | none => rw [h] at ok; cases ok
    | some pair =>
      obtain ⟨q,p⟩ := pair
      rw [h] at ok
      cases ok
      obtain ⟨_,_,policy,epochs,_,_,cash,toll,_⟩ := voteDecision_funded h
      rw [policy, epochs] at toll
      refine ⟨toll, cash, (Bool.and_eq_true_iff.mp win).1, win.symm, ?_⟩
      intro other hv
      cases hv
      rfl
  · next lost =>
    dsimp only at ok
    split at ok
    · next good =>
      cases ok
      obtain ⟨_,_,_,_,cash,frame,_⟩ := good
      exact ⟨Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left _ _) cash),
        Nat.le_sub_of_add_le cash, frame, (Bool.eq_false_iff.mpr lost).symm, fun _ h => by cases h⟩
    · cases ok

/-- The charged sets really do redeem at par, for every settlement
coordinate. The lower bound is stated on the observed escrow debit. -/
theorem cleared_manipulation_cost {old : Hash256} {now : Nat} {e z : DecisionLock m grid}
    {es : List (CoveredEpoch grid)} {v : Option (FutarchyDecisionPermit grid)} {sig : ByteArray}
    (ok : clearDecision old now e es sig = some (z,v)) (side : Bool)
    (g : 0 < grid) (t : Fin (grid + 1)) :
    let s := branchScore e.policy es side
    let debit := e.funds.principal - z.funds.principal
    s.move * s.move ≤ debit * s.depth ∧
    requiredResolved (fun _ => debit) (cubicBSpline grid t) = debit ∧
    (s.reported ≠ s.reference → 0 < debit) := by
  obtain ⟨paid, _, frame, _⟩ := clearDecision_paid ok
  have debit : e.funds.principal - z.funds.principal = decisionToll e.policy es := by
    rw [← paid, Nat.add_sub_cancel_left]
  simp only [checkCoveredFrame, Bool.and_eq_true, decide_eq_true_eq] at frame
  obtain ⟨⟨_,_,pos,yes,no⟩,_⟩ := frame
  let s := branchScore e.policy es side
  have bound : s.move * s.move ≤ decisionToll e.policy es * s.depth := by
    cases side
    · exact Nat.le_trans (CoveredScore.toll_bound _ (Nat.lt_of_lt_of_le pos no))
        (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    · exact Nat.le_trans (CoveredScore.toll_bound _ (Nat.lt_of_lt_of_le pos yes))
        (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  rw [debit]
  refine ⟨bound, complete_set_exact _ _ ?_, ?_⟩
  · rw [cubicBSpline_partition]
    exact Nat.mul_pos (Nat.mul_pos g g) g
  · intro moved
    have hp : 0 < s.move := Int.natAbs_pos.mpr (fun h => moved (Int.sub_eq_zero.mp h))
    exact Nat.pos_of_ne_zero fun zero => by
      rw [zero, Nat.zero_mul] at bound
      exact Nat.not_le_of_gt (Nat.mul_pos hp hp) bound

theorem permit_manipulation_paid (v : FutarchyDecisionPermit grid) (side : Bool) :
    let s := branchScore v.policy v.epochs side
    s.move * s.move ≤ decisionToll v.policy v.epochs * s.depth := by
  obtain ⟨_, _, pos, yes, no, _, _⟩ := futarchy_permit_sound v
  cases side
  · exact Nat.le_trans (CoveredScore.toll_bound _ (Nat.lt_of_lt_of_le pos no))
      (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  · exact Nat.le_trans (CoveredScore.toll_bound _ (Nat.lt_of_lt_of_le pos yes))
      (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))


namespace DecisionExample

@[expose] def atPoint (t : Fin 3) : SplineQuote 2 :=
  ⟨cubicBSpline 2 t, [(t,1)]⟩

@[expose] def branch (x y : Fin 3) (tick : Nat) : CoveredBranch 2 :=
  ⟨atPoint x, atPoint y, 2, fun i =>
    ⟨⟨tick, 1, decide (i.val = 1), UInt64.ofNat i.val, 0⟩, 1⟩,
    ⟨tick, tick, 1, tick + 1⟩, fun _ => 1⟩

@[expose] def epoch (t : Nat) : CoveredEpoch 2 :=
  ⟨t, branch 1 2 8, branch 0 0 0⟩

@[expose] def terms (a : GovernanceAction) : FutarchyPolicy :=
  ⟨a, 5, fun i => if i.val = 3 then 1 else 0, 0, 1, 2, 1, 0, 0,
    [(⟨1,1,1⟩,⟨0,1,1⟩), (⟨1,1,2⟩,⟨0,1,1⟩)], default, default, default⟩

theorem approved_branch (a : GovernanceAction) :
    checkCoveredBranch (terms a) ⟨1,1,1⟩ (branch 1 2 8) = true ∧
    checkCoveredBranch (terms a) ⟨1,1,2⟩ (branch 1 2 8) = true ∧
    checkCoveredBranch (terms a) ⟨0,1,1⟩ (branch 0 0 0) = true := by
  simp only [checkCoveredBranch, Bool.and_eq_true]
  refine ⟨⟨⟨⟨by decide, by decide⟩, ?_⟩, rfl⟩, ⟨⟨⟨by decide, by decide⟩, ?_⟩, rfl⟩,
    ⟨⟨⟨by decide, by decide⟩, ?_⟩, rfl⟩⟩
  all_goals
    unfold checkTwoTickClearing
    exact Bool.and_eq_true_iff.mpr ⟨rfl, decide_eq_true ⟨rfl, by decide⟩⟩

theorem accepted (a : GovernanceAction) :
    checkCoveredDecision (terms a) [epoch 5, epoch 6] = true := by
  obtain ⟨h₁,h₂,h₃⟩ := approved_branch a
  simp only [checkCoveredDecision, checkCoveredFrame, Bool.and_eq_true]
  refine ⟨⟨rfl, ?_⟩, rfl⟩
  change (true && checkCoveredBranch (terms a) ⟨1,1,1⟩ (branch 1 2 8) &&
    checkCoveredBranch (terms a) ⟨0,1,1⟩ (branch 0 0 0) &&
    (true && checkCoveredBranch (terms a) ⟨1,1,2⟩ (branch 1 2 8) &&
      checkCoveredBranch (terms a) ⟨0,1,1⟩ (branch 0 0 0) && true)) = true
  rw [h₁,h₂,h₃]
  rfl

@[expose] def offer (a : GovernanceAction) : DecisionLock 1 2 :=
  ⟨⟨0, default, 0, 152, 10⟩, fun _ => 5, 1, 2, terms a⟩

theorem covered_decision_witness :
    let a : GovernanceAction := ⟨default,default,default,0⟩
    let es := [epoch 5, epoch 6]
    checkCoveredDecision (terms a) es = true ∧ decisionToll (terms a) es = 147 ∧
    (reserveDecision 7 (offer a) es).isSome = true ∧
    (reserveDecision 7 {offer a with funds := {(offer a).funds with principal := 151}} es).isSome = false ∧
    checkCoveredDecision (terms a) [epoch 5, epoch 5] = false ∧
    checkCoveredDecision (terms a) [epoch 5] = false ∧
    checkCoveredDecision {terms a with hurdle := 2} es = false := by
  intro a es
  refine ⟨accepted a, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [reserveDecision, offer, es, accepted]
    rw [ite_eq_left (by decide)]
    rfl
  · unfold reserveDecision
    dsimp only
    rw [ite_eq_right (by decide)]
    rfl
  all_goals
    simp only [checkCoveredDecision, checkCoveredFrame, Bool.and_eq_false_iff]
  · left
    right
    change (_ && (false && _ && _ && _)) = false
    simp only [Bool.false_and, Bool.and_false]
  · left
    right
    change (_ && false) = false
    exact Bool.and_false _
  · right
    rfl

end DecisionExample

end Aurora.Protocol.DreggFiSpine

end
