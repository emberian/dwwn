module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/
public import Aurora.Protocol.Custody.FifoExitExample
public import Aurora.Protocol.Custody.FifoClaimReceipt
public import Aurora.Protocol.Custody.FifoClaimExtension
import all Aurora.Protocol.Custody.FifoClaimReceipt
import all Aurora.Protocol.Custody.ChainSealedFifoClearing
import all Aurora.Protocol.Markets.SignedRights
import all Aurora.Prelude.Basic
import all Aurora.OS.Kernel.BeltAndDigest
import all Aurora.Protocol.Custody.DarkCowClearing

/-!
# A second signed FIFO settlement on the indexed table

The synthetic votes, keys, funding receipts and debit grants are test data.
The market runs the existing threshold opening, FIFO pricing, signed market
circuit, Pool5 transaction, reservation and compact receipt checks. The
first height uses the original two orders. The second consumes a fresh cash
reservation and retires one ordinary right with both necessary grants.
-/
set_option autoImplicit false
@[expose] public section
namespace Aurora.Protocol.CustodyAndSettlement.ChainSealed.Collection.Receipt.NextBatch

open Aurora.Prelude (Hash256 defaultCompress256)
open Aurora.Protocol.Markets SealedFifoMarketExample
open TwoPriceSeal (committee)

def keyC : Hash256 := ⟨33,0,0,0⟩

/-- A different threshold draw and seat tags from the first height. -/
def later : TwoPriceSeal.Ledger :=
  { sampleLedger with
    coins := ⟨5,by decide⟩
    receipt := ⟨⟨30,0,0,0⟩,⟨31,0,0,0⟩,⟨32,0,0,0⟩⟩
    collectTo := ⟨pool5Owner defaultCompress256 keyC,⟨34,0,0,0⟩⟩
    tag := fun i _ _ => (8 + i.val).toUInt8 }

def entry : Admission :=
  { later.entry with envelope := { later.entry.envelope with
      label := { later.entry.envelope.label with epoch := 1 } } }

def order : FundedOrder := ⟨⟨2,1,true,2,2⟩,3,by decide⟩

def batch : Nat → Batch
  | 0 => [Example.a,Example.b]
  | 1 => [entry]
  | _ => []

def chain : Chain committee where
  batch := batch
  votes k i :=
    if k = 0 then Example.chain.votes k i
    else if k = 1 ∧ i.val ≠ 2 then some (later.vote i k (later.digest (batch k)))
    else none

def market : Market committee where
  digest := sampleLedger.digest
  verify i h sig :=
    if h.seq = 0 then Example.market.verify i h sig
    else h == voteHeader i h.seq (later.digest (batch h.seq)) &&
      decide (sig = later.vote i h.seq h.stateDigest)
  verifySpend k a :=
    if k = 0 then Example.market.verifySpend k a else decide (k = 1 ∧ a = entry)
  verifyShare i k d packet :=
    if k = 0 then Example.market.verifyShare i k d packet
    else later.market.verifyShare i k d packet
  combine k b vs a :=
    if k = 0 then Example.market.combine k b vs a
    else do
      let bit ← later.market.combine k b vs a
      guard (bit.order.limitPrice = 2)
      return order

def packets : Packets committee := fun i =>
  if i.val = 1 ∨ i.val = 3 then
    some (later.issuer.signShare i 1 (market.digest [entry]) (later.issuer.key i 1))
  else none

def starting : Option Ordered := do
  let ready ← includeBlock market chain Example.initial
  settle market chain ordinaryValuation ready Example.packets 30 issuerOnlyAuth

def debtor : Hash256 := ⟨4,0,0,1⟩

/-- Derive both the new lock and the new claims from the installed book.
The original issuance delta of −10 would be incorrect at this height. -/
def retire (book : SignedBook) : SignedBook :=
  let owing := book.home.owing - 1
  let home := {book.home with owing, lockedCollateral := owing * book.home.right.unitCollateralCap.toNat}
  let claims := book.claims.map fun cell => match cell.source with
    | .account who a n =>
      if who = debtor then {cell with source := .account who a (n - 1)} else cell
    | .shielded .. => cell
  ⟨home,claims⟩

def proposal (book : SignedBook) (pool : Pool) (rs : List Outcome) : MarketProposal 2 2 2 :=
  {ordinaryValuation.proposal book pool rs with after := retire book, issuerDelta := 1}

def valuation : FifoMarketValuation 2 2 2 :=
  {ordinaryValuation with
    proposal := proposal
    witness := fun book pool rs =>
      marketPrivateWires (ordinaryValuation.terms book pool rs) (proposal book pool rs)}

/-- The mock signer grants only this retirement with the original
ordinary-account JoinSplit. Neither account can authorize the other. -/
def auth : DebitAuthority := fun who d tx =>
  (who == ordinaryAfterBook.home.account || who == debtor) &&
    decide (d = ⟨ordinaryAfterBook.home.right,ordinaryAfterBook,retire ordinaryAfterBook,1⟩) &&
    decide (tx = ordinaryValuation.tx ordinaryAfterBook ⟨9,22⟩ [])

def lock : Nat := 27

def extend (t : Indexed) (postLock : Nat) : Option Indexed :=
  Journal.advance market chain valuation t packets postLock auth

def dueC : Payment :=
  ⟨Example.venue.instanceId,1,entry.spend.nullifierHash,entry.collectTo,
    Example.venue.base,1,Example.venue.cash,1⟩

def carol : Evidence := ⟨2,dueC,keyC⟩

/-! ## One opening law for both heights -/

def opening : OpeningLaw market where
  decode k a := if k = 0 then Example.decode a else order
  reserved id := if id = entry.spend.nullifierHash then some (true,3)
    else Example.opening.reserved id
  funded := by
    intro k x ok
    cases k with
    | zero =>
      have hx : 0 = (0 : Nat) ∧ (x = Example.a ∨ x = Example.b) := of_decide_eq_true ok
      rcases hx.2 with rfl | rfl <;> rfl
    | succ k =>
      have hx : k+1 = 1 ∧ x = entry := of_decide_eq_true ok
      rw [hx.2]
      exact ite_eq_left rfl
  reconstruct := by
    intro k b vs unique many valid x hx verified
    cases k with
    | zero =>
      exact Example.opening.reconstruct 0 b vs unique many valid x hx verified
    | succ k =>
      have eq : k+1 = 1 ∧ x = entry := of_decide_eq_true verified
      rw [eq.2]
      have bit : later.market.combine (k+1) b vs entry = some (TwoPriceSeal.order true) :=
        later.opening.reconstruct 0 [later.entry] vs unique many valid later.entry
          List.mem_cons_self (decide_eq_true ⟨rfl,rfl⟩)
      simp only [market,Nat.succ_ne_zero,↓reduceIte,bit]
      rfl

private theorem first_included : includeBlock market chain Example.initial = some Example.ready := by
  have h : certified market chain 0 = true := Example.certified_pair
  rw [includeBlock,inclusion_without_shares market chain _ h]
  rfl

private theorem first_settled :
    settle market chain ordinaryValuation Example.ready Example.packets 30 issuerOnlyAuth =
      some Example.old := by
  have cleared : clearHead market chain Example.ready.market.pipeline Example.packets =
      some (Example.old.market.pipeline,Example.outcomes) := Example.cleared
  have signed := Example.signed_pair
  unfold settleSealedFifoMarketBatch at signed
  rw [Example.cleared] at signed
  apply (settle_iff _ _ _ _ _ _ _ _).mpr
  refine ⟨Example.old.market,Example.outcomes,?_,rfl,rfl⟩
  unfold settleSealedFifoMarketBatch
  rw [cleared]
  exact signed

theorem starting_eq : starting = some Example.old := by
  simp only [starting,first_included,bind,Option.bind_some,first_settled]

theorem old_history : History market chain genesisPool Example.old := by
  have prev : History market chain genesisPool Example.initial :=
    .initial Example.venue exampleTerms.current pool5Empty (fun _ => false) 0 0
  exact .settled (.included prev first_included) ordinaryValuation Example.packets 30
    issuerOnlyAuth first_settled

def nextReady : Ordered :=
  { Example.old with market := { Example.old.market with
      pipeline := Example.old.market.pipeline.finalize } }

def outcomes : List Outcome := [⟨order,2,1,2,1⟩]

def afterBook : SignedBook := retire ordinaryAfterBook

def extended : Ordered :=
  ⟨Example.venue,⟨⟨2,2,⟨8,24⟩⟩,afterBook,Example.old.market.ledger⟩,
    Example.old.rows ++ [dueC]⟩

theorem next_certified : certified market chain 1 = true := by
  have spend : market.verifySpend 1 entry = true := decide_eq_true ⟨rfl,rfl⟩
  have ok : admissible market chain 1 = true := by
    change (decide [entry.spend.nullifierHash].Nodup &&
      [entry].all (fun x => decide (x.envelope.label.epoch = 1) && market.verifySpend 1 x) &&
      (List.range 1).all (fun j => (chain.locks 1).all (fun id => decide (id ∉ chain.locks j)))) = true
    rw [List.all_cons,spend]
    rfl
  rw [certified,ok]
  rfl

theorem included : includeBlock market chain Example.old = some nextReady := by
  rw [includeBlock,inclusion_without_shares market chain _ next_certified]
  rfl

theorem enough : Enough market chain 1 packets :=
  ⟨next_certified,by change 2 ≤ 2; exact Nat.le_refl _⟩

theorem cleared :
    clearHead market chain nextReady.market.pipeline packets =
      some (extended.market.pipeline,outcomes) := by
  rw [clearHead_spec opening _ _ _ (by decide) enough]
  rfl

/-! ## The signed retirement -/

def terms := valuation.terms Example.old.market.book Example.old.market.pipeline.pool outcomes
def offer := valuation.proposal Example.old.market.book Example.old.market.pipeline.pool outcomes
def delta := marketDelta terms offer
def transaction := valuation.tx Example.old.market.book Example.old.market.pipeline.pool outcomes

theorem retirement :
    delta.before = ordinaryAfterBook ∧ delta.after = afterBook ∧
    delta.before.ordinary debtor = 7 ∧ delta.after.ordinary debtor = 6 ∧
    delta.before.home.owing = 10 ∧ delta.after.home.owing = 9 ∧
    afterBook.home.lockedCollateral = lock ∧ afterBook.signedNet = 0 ∧
    checkSignedBatch delta = true := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  decide +kernel

private theorem market_ok : checkSignedMarketBatch terms offer = true := by
  have h : checkSignedBatch delta = true := retirement.2.2.2.2.2.2.2.2
  simp only [checkSignedMarketBatch,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨h,quadraticHull_accepted⟩,polytopeExample_accepted⟩,by change 27 + 4 ≤ 34; decide⟩

/-- This transaction changes no shielded notes. In particular its actual
Pool5 call must preserve every already-spent collection tag. -/
private theorem pool_step (l : NullifierLedger) (room : l.nextLeaf ≤ pool5Arity ^ pool5Depth) :
    applyPool5JoinSplit l transaction = some l := by
  have valid : pool5TransactionOk defaultCompress256 l transaction = true := by
    simp only [pool5TransactionOk,transaction,valuation,ordinaryValuation,
      Pool5JoinSplitTx.inValues,Pool5JoinSplitTx.outValues,Pool5JoinSplitTx.nullifiers,
      listSumNat,List.map_nil,List.all_nil,List.length_nil,Nat.add_zero,room,decide_true]
    decide
  unfold applyPool5JoinSplit applyPool5JoinSplitWith
  rw [valid]
  simp only [↓reduceIte,transaction,valuation,ordinaryValuation,pool5InstallOutputs,
    Option.map_some,Pool5JoinSplitTx.nullifiers,List.map_nil,List.contains_nil,
    Bool.or_false,List.length_nil,Nat.add_zero]

private theorem notes : checkNoteTransition delta transaction = true := by
  rw [checkNoteTransition,show transaction.assetId = delta.asset.poolAsset from rfl,beq_self_eq_true]
  rfl

theorem grants (grant : DebitAuthority) :
    checkDebitAuthority grant delta transaction = true ↔
      grant delta.asset.issuerAccount delta transaction = true ∧
      grant debtor delta transaction = true := by
  have changed : decide (delta.before.home = delta.after.home) = false := by decide +kernel
  rw [checkDebitAuthority,changed,Bool.false_or,Bool.and_eq_true]
  have same : decide (3 ≤ delta.after.ordinary ⟨4,0,0,0⟩) = true := by decide
  have decreased : decide (7 ≤ delta.after.ordinary debtor) = false := by decide
  change (_ ∧ ((decide (3 ≤ delta.after.ordinary ⟨4,0,0,0⟩) ||
    grant ⟨4,0,0,0⟩ delta transaction) &&
    ((decide (7 ≤ delta.after.ordinary debtor) || grant debtor delta transaction) && true)) = true) ↔ _
  rw [same,decreased,Bool.true_or,Bool.false_or,Bool.true_and,Bool.and_true]

private theorem granted : checkDebitAuthority auth delta transaction = true := by
  apply (grants _).mpr
  have d : delta = ⟨ordinaryAfterBook.home.right,ordinaryAfterBook,retire ordinaryAfterBook,1⟩ := rfl
  have tx : transaction = ordinaryValuation.tx ordinaryAfterBook ⟨9,22⟩ [] := rfl
  simp only [auth,decide_eq_true d,decide_eq_true tx,Bool.and_true,beq_self_eq_true,Bool.or_true,and_true]
  rfl

/-- Exact verdict of the signed leg, including the real circuit evaluator
and the fixed proposal's two separate account permissions. -/
theorem signed_leg (l : NullifierLedger) (room : l.nextLeaf ≤ pool5Arity ^ pool5Depth)
    (actual : Nat) (grant : DebitAuthority) :
    settleSignedMarket terms offer (valuation.witness ordinaryAfterBook ⟨9,22⟩ outcomes)
        l actual grant transaction =
      if actual = lock ∧ checkDebitAuthority grant delta transaction = true
      then some (afterBook,l) else none := by
  have sat : (compileSignedMarketStepCircuit terms offer).evalClear Aurora.Exec.FieldsSoA.gf192RingModel
      (marketPublicInputs terms offer) (marketPrivateWires terms offer) = true :=
    (signedMarketCircuit_iff_validStep terms offer).mpr market_ok
  have batchOk : checkSignedBatch delta = true := retirement.2.2.2.2.2.2.2.2
  change settleSignedMarket terms offer (marketPrivateWires terms offer) l actual grant transaction = _
  rw [settleSignedMarket,ite_eq_left sat]
  change applySignedBatch terms.current l actual grant delta transaction = _
  simp only [applySignedBatch,batchOk,notes,decide_eq_true (show delta.before = terms.current from rfl),
    Bool.true_and,Bool.and_true,Bool.and_eq_true,beq_iff_eq,
    show delta.after.home.lockedCollateral = lock from rfl,pool_step l room,Option.map_some]
  rfl

private theorem gate :
    (decide (terms.current = ordinaryAfterBook) && decide (batchDebit outcomes ≤ offer.escrow) &&
      decide (batchEscrow (outcomes.map Outcome.source) ≤ terms.totalLocked)) = true := by
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨rfl,by change 2 ≤ 4; decide⟩,by change 3 ≤ 34; decide⟩

theorem signed (actual : Nat) (grant : DebitAuthority) :
    settleSealedFifoMarketBatch market chain valuation nextReady.market packets actual grant =
      if actual = lock ∧ checkDebitAuthority grant delta transaction = true
      then some (extended.market,outcomes) else none := by
  unfold settleSealedFifoMarketBatch
  rw [cleared]
  dsimp only
  change (if decide (terms.current = ordinaryAfterBook) && decide (batchDebit outcomes ≤ offer.escrow) &&
      decide (batchEscrow (outcomes.map Outcome.source) ≤ terms.totalLocked) then
      match settleSignedMarket terms offer (valuation.witness ordinaryAfterBook ⟨9,22⟩ outcomes)
        Example.old.market.ledger actual grant transaction with
      | none => none
      | some (book,ledger) => some ((⟨extended.market.pipeline,book,ledger⟩ : SealedFifoMarketState),outcomes)
    else none) = _
  rw [gate,ite_eq_left rfl,signed_leg _ (by decide)]
  by_cases ok : actual = lock ∧ checkDebitAuthority grant delta transaction = true <;>
    simp only [ok,↓reduceIte] <;> rfl

theorem settled : settle market chain valuation nextReady packets lock auth = some extended := by
  apply (settle_iff _ _ _ _ _ _ _ _).mpr
  exact ⟨extended.market,outcomes,(signed lock auth).trans (ite_eq_left ⟨rfl,granted⟩),rfl,rfl⟩

theorem extend_index : extend (index Example.old) lock = some (index extended) := by
  apply Journal.advance_iff.mpr
  rw [unpack_index,unpack_index]
  exact ⟨nextReady,included,settled⟩

theorem extended_history : History market chain genesisPool extended := by
  have run : History market chain genesisPool (unpack (index Example.old)) := by
    rw [unpack_index]; exact old_history
  have h := Journal.advance_history run extend_index
  rwa [unpack_index] at h

/-! ## Refusals and replay at the actual interface -/

/-- The second block has a quorum and the right two shares. The remaining
checks include both signatures on the exact retirement and the actual lock. -/
theorem advance_exact (actual : Nat) (grant : DebitAuthority) :
    Journal.advance market chain valuation (index Example.old) packets actual grant =
      if actual = lock ∧ grant delta.asset.issuerAccount delta transaction = true ∧
          grant debtor delta transaction = true then some (index extended) else none := by
  by_cases ok : actual = lock ∧ checkDebitAuthority grant delta transaction = true
  · rw [ite_eq_left (And.intro ok.1 ((grants grant).mp ok.2))]
    apply Journal.advance_iff.mpr
    rw [unpack_index,unpack_index]
    exact ⟨nextReady,included,(settle_iff _ _ _ _ _ _ _ _).mpr
      ⟨extended.market,outcomes,(signed actual grant).trans (ite_eq_left ok),rfl,rfl⟩⟩
  · rw [ite_eq_right (fun h => ok ⟨h.1,(grants grant).mpr h.2⟩)]
    apply Journal.advance_refused.mpr
    rw [unpack_index]
    right
    refine ⟨nextReady,included,?_⟩
    rw [settle,signed,ite_eq_right ok]

theorem wrong_lock (actual : Nat) (bad : actual ≠ lock) :
    extend (index Example.old) actual = none := by
  rw [extend,advance_exact,ite_eq_right (fun h => bad h.1)]

/-- The original issuer grant still authorizes the home port, but cannot
authorize the reduction from seven to six in the holder's account. -/
theorem issuer_only_refused :
    issuerOnlyAuth delta.asset.issuerAccount delta transaction = true ∧
    issuerOnlyAuth debtor delta transaction = false ∧
    Journal.advance market chain valuation (index Example.old) packets lock issuerOnlyAuth =
      none := by
  refine ⟨rfl,rfl,?_⟩
  rw [advance_exact,ite_eq_right (fun h => Bool.false_ne_true h.2.2)]

theorem stale_packets :
    checked market 1 [entry] Example.packets = [] ∧
    Journal.advance market chain valuation (index Example.old) Example.packets lock auth = none := by
  have stale : checked market 1 [entry] Example.packets = [] := rfl
  refine ⟨stale,Journal.advance_refused.mpr (.inr ⟨nextReady,?_,?_⟩)⟩
  · rw [unpack_index,included]
  · have blocked : clearHead market chain nextReady.market.pipeline Example.packets = none := by
      rw [clearHead,ite_eq_left (by decide)]
      change (openBatch market chain 1 Example.packets).map _ = none
      rw [openBatch,show chain.batch 1 = [entry] from rfl,stale,next_certified]
      rfl
    rw [settle,settleSealedFifoMarketBatch,blocked]

/-- The next call cannot issue the same batch a second time. The
height-two candidate has no votes and is never finalized. -/
theorem repeated_refused :
    certified market chain 2 = false ∧ extend (index extended) lock = none := by
  have no : certified market chain 2 = false := rfl
  refine ⟨no,Journal.advance_refused.mpr (.inl ?_)⟩
  rw [unpack_index,includeBlock,includeNext]
  rw [show extended.market.pipeline.finalized = 2 from rfl,no]
  rfl

/-- The exact new payment has signed provenance and a fresh position. -/
theorem appended :
    extended.rows = [Example.dueA,Example.dueB,dueC] ∧
    extended.market.pipeline = ⟨2,2,⟨8,24⟩⟩ ∧
    entry.spend.nullifierHash ∉ chain.locks 0 ∧
    carol.index = 2 ∧ carol.due.height = 1 ∧ 0 < carol.due.proceeds ∧
    Authenticated extended.rows[carol.index]? carol ∧
    extended.market.ledger.spent carol.due.dest.tag = false ∧
    Issued opening chain genesisPool Example.venue carol.index carol.due := by
  have fresh := (certified_spec market chain 1 next_certified).2.2.2 0 (by decide)
    entry.spend.nullifierHash List.mem_cons_self
  have row : extended.rows[carol.index]? = some carol.due := rfl
  exact ⟨rfl,rfl,fresh,rfl,rfl,by decide,⟨row,rfl⟩,rfl,
    (extended_history.facts opening).issued _ _ row⟩

/-- Both existing positions still generate exactly the same bytes when
given the same seeds. This statement includes refusals. -/
theorem old_issue (i : Nat) (seeds : List Aurora.Prelude.Digest384) (old : i < 2) :
    issue (unpack (index extended)) i seeds = issue Example.old i seeds := by
  rw [unpack_index]
  have rows : extended.rows = Example.old.rows ++ [dueC] := rfl
  rw [issue,issue,rows,List.getElem?_append_left (show i < Example.old.rows.length from old)]

theorem advance_paid_alice :
    extend (burn (index Example.old) Example.dueA.dest.tag) lock =
      some (burn (index extended) Example.dueA.dest.tag) ∧
    History market chain genesisPool (burn extended Example.dueA.dest.tag) := by
  have oldRow : (index Example.old).rows[0]? = some Example.dueA := rfl
  have step := Journal.advance_burn extend_index oldRow rfl
  have prior : collectOrdered Example.old Example.alice =
      some (burn Example.old Example.dueA.dest.tag,Example.dueA) := by
    rw [ordered_rule,ite_eq_left ⟨Example.populated.2.2.1,rfl⟩]
    rfl
  have prev : History market chain genesisPool (burn Example.old Example.dueA.dest.tag) :=
    .paid old_history prior
  change extend (index (burn Example.old Example.dueA.dest.tag)) lock =
    some (index (burn extended Example.dueA.dest.tag)) at step
  refine ⟨step,?_⟩
  have lifted := Journal.advance_history (base := index (burn Example.old Example.dueA.dest.tag))
    (by rw [unpack_index]; exact prev) step
  rwa [unpack_index] at lifted

/-! ## The receipt of the appended position -/

open Aurora.Prelude (Digest384)
open Aurora.Proof.ArbitraryVkTreePcd.Shared (proposeTreeFS384)

/-- Issue directly from the extended installation. No second migration
or new pin for an old row is needed. The only challenge premise is the
existing receipt's nonzero condition for its merge proposal. -/
theorem carol_receipt (seeds : List Digest384) (six : seeds.length = 6)
    (nz : ∀ src, source carol.index carol.due seeds = some src →
      (proposeTreeFS384 registry [] src.prove).1.nonzero = true) :
    ∃ pin raw, issue (unpack (index extended)) carol.index seeds = some (pin,raw) ∧
      pin.size = 288 ∧ (check carol.index carol.due pin raw).isSome = true ∧
      Journal.resumeClaim (index extended) [0] carol pin raw = some (true,dueC) ∧
      Journal.resumeClaim (index extended) [0,2] carol pin raw = some (false,dueC) := by
  have row : (unpack (index extended)).rows[carol.index]? = some carol.due := by
    rw [unpack_index]; exact appended.2.2.2.2.2.2.1.1
  obtain ⟨src,z,_,made,_,valid,size,_⟩ := issue_complete row (by decide) six nz
  let pin := sourcePin src
  let raw := sourceProof src
  let live := burn (index extended) Example.dueA.dest.tag
  let paid := burn live dueC.dest.tag
  have checked : (check carol.index carol.due pin raw).isSome = true :=
    Option.isSome_iff_exists.mpr ⟨z,valid⟩
  have first : Journal.restore (index extended) [0] = some live :=
    Journal.restore_cons.mpr ⟨Example.dueA,rfl,rfl,Journal.Committed.start.recover⟩
  have next : Journal.restore (index extended) [0,2] = some paid :=
    Journal.restore_cons.mpr ⟨Example.dueA,rfl,rfl,
      Journal.restore_cons.mpr ⟨dueC,rfl,rfl,Journal.Committed.start.recover⟩⟩
  have owned : Authenticated live.rows[carol.index]? carol := ⟨rfl,rfl⟩
  have received : redeem live carol pin raw = some (paid,dueC) :=
    (redeem_iff _ _ _ _ _ _).mpr ⟨checked,(collect_iff _ _ _ _).mpr ⟨owned,rfl,rfl,rfl⟩⟩
  exact ⟨pin,raw,made,size,checked,(Journal.fresh_iff first).mpr ⟨paid,received⟩,
    (Journal.ack_iff next).mpr ⟨by decide,owned,checked,rfl⟩⟩

/-- The client checks receipt transport separately. Here we exercise
the live state after Alice's claim and all settlement refusal controls. -/
def audit : Bool := Id.run do
  let some first := starting | return false
  let .inr base := install first Example.header | return false
  let some (paid,_) := collect base Example.alice | return false
  let attempt := Journal.advance market chain valuation paid
  if (extend paid 30).isSome || (attempt packets lock issuerOnlyAuth).isSome ||
      (attempt packets lock (fun who _ _ => who == debtor)).isSome ||
      (attempt Example.packets lock auth).isSome then return false
  let some next := extend paid lock | return false
  return next.market.pipeline == ⟨2,2,⟨8,24⟩⟩ &&
    next.market.book == afterBook && next.market.book.signedNet == 0 &&
    next.market.book.home.lockedCollateral == lock &&
    next.market.book.ordinary debtor == 6 && next.market.book.bearerTotal == 9 &&
    next.rows.toList == [Example.dueA,Example.dueB,dueC] &&
    (collect next Example.alice).isNone && (collect next Example.bob).isSome &&
    (collect next carol).isSome && (extend next lock).isNone

end Aurora.Protocol.CustodyAndSettlement.ChainSealed.Collection.Receipt.NextBatch
end
