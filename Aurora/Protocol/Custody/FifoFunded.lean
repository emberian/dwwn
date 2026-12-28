module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/
public import Aurora.Protocol.Custody.FifoNextBatch
public import Aurora.Protocol.Custody.FifoJournalWire
import all Aurora.Protocol.Custody.FifoClaimReceipt
import all Aurora.Protocol.Custody.ChainSealedFifoClearing
import all Aurora.Protocol.Markets.SignedRightsAndHullClearing
import all Aurora.Protocol.Markets.SignedRights

/-!
# A funded note across two FIFO settlements

The first signed settlement installs a two-unit Pool5 note at leaf zero.
The second spends that note into leaf one while retiring an ordinary unit.
The two transactions share the nullifier ledger with payment collection.
Keys, shares, debit grants and receipt seeds here are test data.
-/
set_option autoImplicit false
@[expose] public section
namespace Aurora.Protocol.CustodyAndSettlement.ChainSealed.Collection.Receipt.Funded

open Aurora.Prelude (Hash256 Digest384 defaultCompress256)
open Aurora.Protocol.Markets SealedFifoMarketExample
open SignedPool5Fixture (note cm path funding spend)

def issued : SignedBook :=
  ⟨exampleProposal.after.home, exampleProposal.after.claims.take 2 ++ [⟨.shielded 0 note, 0⟩]⟩

def initial : Ordered :=
  start Example.venue genesisPool exampleTerms.current SignedPool5Fixture.pool

def spent0 : Hash256 := spend.nullifier
def key1 : Hash256 := ⟨7, 0, 0, 0⟩
def note1 : Pool5Note :=
  ⟨note.assetId, 2, pool5Owner defaultCompress256 key1, ⟨8, 0, 0, 0⟩⟩
def cm1 := pool5Commit defaultCompress256 note1
def spent1 := pool5Nullifier defaultCompress256 cm1 key1 1

/-- Leaf zero is the first sibling of the empty slot at index one. -/
def path1 := Pool5QuadStep.mk cm pool5Empty pool5Empty :: path.drop 1

def rotation : Pool5JoinSplitTx :=
  ⟨note.assetId, [spend], [(note1, cm1)], 0, 0, 0, jsRouteTag, jsBindTag, [(1, path1)]⟩

def retired : SignedBook :=
  let book := NextBatch.retire issued
  ⟨book.home, book.claims.take 2 ++ [⟨.shielded 1 note1, 0⟩]⟩

/-- Keep the FIFO pricing, issuer delta, escrow and market terms. Regenerate
the private wires for the proposed book including its actual shielded leaf. -/
def withNote (base : FifoMarketValuation 2 2 2) (book : SignedBook) (tx : Pool5JoinSplitTx) :
    FifoMarketValuation 2 2 2 :=
  let offer := fun s p rs => {base.proposal s p rs with after := book}
  {base with
    proposal := offer
    tx := fun _ _ _ => tx
    witness := fun s p rs => marketPrivateWires (base.terms s p rs) (offer s p rs)}

def issuance := withNote ordinaryValuation issued funding
def valuation := withNote NextBatch.valuation retired rotation
def delta : SignedBatchDelta := ⟨issued.home.right, issued, retired, 1⟩

def grantsFor (expected : Pool5JoinSplitTx) : DebitAuthority := fun who d tx =>
  (who == delta.asset.issuerAccount || who == NextBatch.debtor) &&
    decide (d = delta) && decide (tx = expected)

def auth := grantsFor rotation

/-- Check the known output spend tags against the fixture's collection
addresses. An empty Merkle slot alone says nothing about these tags. -/
def separate : Prop :=
  spent1 ≠ spent0 ∧ spent0 ∉ tags NextBatch.extended.rows ∧ spent1 ∉ tags NextBatch.extended.rows

instance : Decidable separate := by unfold separate; infer_instance

def starting : Option Ordered := do
  guard separate
  let ready ← includeBlock NextBatch.market NextBatch.chain initial
  settle NextBatch.market NextBatch.chain issuance ready Example.packets 30 issuerOnlyAuth

def extend (t : Indexed) (postLock : Nat) : Option Indexed :=
  Journal.advance NextBatch.market NextBatch.chain valuation t NextBatch.packets postLock auth

/-! ## Extract the actual signed leg and authenticated output -/

/-- Evidence from the signed market call, including its exact companion
transaction. The two book checks cannot authorize an unrelated JoinSplit. -/
structure Signed (d : SignedBatchDelta) (tx : Pool5JoinSplitTx)
    (grant : DebitAuthority) (lock : Nat) (l k : NullifierLedger) : Prop where
  batch : checkSignedBatch d = true
  grants : checkDebitAuthority grant d tx = true
  notes : checkNoteTransition d tx = true
  net : d.after.signedNet = 0
  locked : d.after.home.lockedCollateral = lock
  applied : applyPool5JoinSplit l tx = some k

private theorem signed {m r n : Nat} {p : MarketTerms m r n} {v : MarketProposal m r n}
    {w} {l k : NullifierLedger} {lock : Nat} {grant : DebitAuthority}
    {tx : Pool5JoinSplitTx} {book : SignedBook}
    (ok : settleSignedMarket p v w l lock grant tx = some (book,k)) :
    book = v.after ∧ Signed (marketDelta p v) tx grant lock l k := by
  obtain ⟨rfl, net, _, locked, _, _, applied⟩ := settleSignedMarket_backed _ _ _ _ _ _ _ _ _ ok
  unfold settleSignedMarket at ok
  split at ok
  · unfold applySignedBatch at ok
    split at ok
    · rename_i gate
      simp only [Bool.and_eq_true] at gate
      exact ⟨rfl, gate.1.1.2, gate.1.2, gate.2, net, locked, applied⟩
    · contradiction
  · contradiction

private theorem result {s t : Ordered} {val : FifoMarketValuation 2 2 2}
    {xs : Packets TwoPriceSeal.committee} {lock : Nat} {grant : DebitAuthority}
    {pipe : Pipeline} {rs : List Outcome}
    (ok : settle NextBatch.market NextBatch.chain val s xs lock grant = some t)
    (cleared : clearHead NextBatch.market NextBatch.chain s.market.pipeline xs =
      some (pipe, rs)) :
    let book := s.market.book
    let pool := s.market.pipeline.pool
    let h := s.market.pipeline.clearCursor
    let v := val.proposal book pool rs
    t.venue = s.venue ∧ t.rows = s.rows ++
      (NextBatch.chain.batch h).zipWith (payment s.venue h) rs ∧
    t.market.pipeline = pipe ∧ t.market.book = v.after ∧
      Signed (marketDelta (val.terms book pool rs) v) (val.tx book pool rs)
        grant lock s.market.ledger t.market.ledger := by
  obtain ⟨z, out, run, _, rfl⟩ := (settle_iff _ _ _ _ _ _ _ _).mp ok
  unfold settleSealedFifoMarketBatch at run
  rw [cleared] at run
  dsimp only at run
  split at run
  · split at run
    · contradiction
    · rename_i b l checked
      cases run
      exact ⟨rfl, rfl, rfl, signed checked⟩
  · contradiction

/-- Inverting a successful singleton insertion obtains both paths against
their respective roots. No evaluation of the hash is needed in the proof. -/
private theorem installedNote {l k : NullifierLedger} {tx : Pool5JoinSplitTx}
    {n : Pool5Note} {c : Hash256} {i : UInt32} {steps : List Pool5QuadStep}
    (applied : applyPool5JoinSplit l tx = some k)
    (out : tx.outputs = [(n,c)]) (ins : tx.insertions = [(i,steps)]) :
    k.nextLeaf = l.nextLeaf + 1 ∧ c ≠ pool5Empty ∧
    verifyPool5Path i pool5Empty l.root steps = true ∧
    k.root = pool5QuadRoot i c steps ∧ verifyPool5Path i c k.root steps = true := by
  obtain ⟨_, placed, size, _⟩ := applyPool5JoinSplit_effects defaultCompress256 l k tx applied
  rw [out, ins] at placed
  rw [out] at size
  obtain ⟨_, ne, before, after, done⟩ := pool5InstallOutputs_step _ _ _ _ _ _ _ _ _ placed
  have root : k.root = pool5QuadRoot i c steps := (Option.some.inj done).symm
  exact ⟨size, ne, before, root, by rw [root]; exact after⟩

/-- A newly inserted output can actually pass the spend check with its
issued key, given the checked pending table and nullifier status. -/
private theorem usable {l : NullifierLedger} {x : Pool5Spend}
    (owner : pool5Owner defaultCompress256 x.spendKey = x.note.owner)
    (nf : x.nullifier = pool5Nullifier defaultCompress256
      (pool5Commit defaultCompress256 x.note) x.spendKey x.leafIdx)
    (valid : x.leafIdx.toNat < l.nextLeaf)
    (ne : pool5Commit defaultCompress256 x.note ≠ pool5Empty)
    (member : verifyPool5Path x.leafIdx (pool5Commit defaultCompress256 x.note) l.root x.path = true)
    (pending : l.pending = fun _ => none) (free : l.spent x.nullifier = false) :
    pool5SpendOk defaultCompress256 l x.note.assetId x = true := by
  simp only [pool5SpendOk, pool5PendingOk, pending, owner, beq_self_eq_true, decide_eq_true valid,
    bne_iff_ne.mpr ne, member, free, beq_iff_eq.mpr nf, Bool.not_false, Bool.and_true]

def issueDelta : SignedBatchDelta := ⟨issued.home.right, exampleTerms.current, issued, -10⟩
def spend1 : Pool5Spend := ⟨note1, key1, 1, path1, spent1⟩

/-- The grant verifier is supplied independently of the proof of these
requirements. The shielded note itself is authorized by Pool5. -/
theorem grants (grant : DebitAuthority) :
    checkDebitAuthority grant delta rotation = true ↔
      grant delta.asset.issuerAccount delta rotation = true ∧
      grant NextBatch.debtor delta rotation = true := by
  have changed : delta.before.home ≠ delta.after.home := by
    intro eq
    have bad : 10 = 9 := congrArg OwingPort.owing eq
    contradiction
  rw [checkDebitAuthority, decide_eq_false changed, Bool.false_or, Bool.and_eq_true]
  change (_ ∧ ((decide (3 ≤ 3) || grant ⟨4,0,0,0⟩ delta rotation) &&
    ((decide (5 ≤ 4) || grant NextBatch.debtor delta rotation) && (true && true))) = true) ↔ _
  simp

theorem issuanceGrant (grant : DebitAuthority) :
    checkDebitAuthority grant issueDelta funding = true ↔
      grant issueDelta.asset.issuerAccount issueDelta funding = true := by
  have changed : issueDelta.before.home ≠ issueDelta.after.home := by
    intro eq
    have bad : 0 = 10 := congrArg OwingPort.owing eq
    contradiction
  rw [checkDebitAuthority, decide_eq_false changed, Bool.false_or]
  exact (congrArg (· = true) (Bool.and_true _)).to_iff

/-! ## Two successful heights -/

structure First (s : Ordered) : Prop where
  history : History NextBatch.market NextBatch.chain genesisPool s
  venue : s.venue = Example.venue
  rows : s.rows = Example.old.rows
  pipeline : s.market.pipeline = Example.old.market.pipeline
  book : s.market.book = issued
  live : s.market.book.liveNotes = [(0,note)]
  signed : Signed issueDelta funding issuerOnlyAuth 30 initial.market.ledger s.market.ledger
  issuer : issuerOnlyAuth issueDelta.asset.issuerAccount issueDelta funding = true
  empty : verifyPool5Path 0 pool5Empty initial.market.ledger.root path = true
  root : s.market.ledger.root = pool5QuadRoot 0 cm path
  count : s.market.ledger.nextLeaf = 1
  fresh : ∀ tag, s.market.ledger.spent tag = false
  access : pool5SpendOk defaultCompress256 s.market.ledger note.assetId spend = true
  apart : separate
  installable : install s Example.header = .inr (index s)

variable {s : Ordered} {base next : Indexed} {lock : Nat}

private theorem guardedStep {α β : Type} {p : Prop} [Decidable p]
    {x : α} {y : β} {input : Option α} (f : α → Option β) (ready : input = some x)
    (ok : (do guard p; let a ← input; f a) = some y) :
    p ∧ f x = some y := by
  by_cases h : p
  · simpa only [guard, h, ↓reduceIte, ready, bind, pure, Option.bind_some, true_and] using ok
  · simp [guard, h] at ok
    cases ok

theorem starting_sound (ok : starting = some s) : First s := by
  let ready := {initial with market := {initial.market with pipeline := Example.ready.market.pipeline}}
  have inc : includeBlock NextBatch.market NextBatch.chain initial = some ready := by
    have cert : certified NextBatch.market NextBatch.chain initial.market.pipeline.finalized = true :=
      Example.certified_pair
    rw [includeBlock, inclusion_without_shares _ _ _ cert]
    rfl
  obtain ⟨apart, paid⟩ := guardedStep (p := separate) (y := s)
    (fun t => settle NextBatch.market NextBatch.chain issuance t Example.packets 30 issuerOnlyAuth)
    inc ok
  have prev : History NextBatch.market NextBatch.chain genesisPool initial :=
    .initial Example.venue exampleTerms.current SignedPool5Fixture.pool.root (fun _ => false) 0 0
  have history := History.settled (.included prev inc) issuance Example.packets 30 issuerOnlyAuth paid
  have cleared : clearHead NextBatch.market NextBatch.chain ready.market.pipeline Example.packets =
      some (Example.old.market.pipeline, Example.outcomes) := Example.cleared
  obtain ⟨venue, rows, pipe, book, authz⟩ := result paid cleared
  change Signed issueDelta funding issuerOnlyAuth 30 initial.market.ledger s.market.ledger at authz
  change s.rows = Example.old.rows at rows
  change s.venue = Example.venue at venue
  change s.market.book = issued at book
  obtain ⟨count, ne, empty, root, member⟩ :=
    installedNote (n := note) (c := cm) (i := 0) (steps := path) authz.applied rfl rfl
  obtain ⟨_, _, _, pending, _, spent⟩ := applyPool5JoinSplit_effects defaultCompress256 _ _ _ authz.applied
  have fresh (tag) : s.market.ledger.spent tag = false := spent tag
  have fit : install s Example.header = .inr (index s) := by
    apply (installed_iff _ _ _).mpr
    refine ⟨?_, rfl⟩
    rw [admit, venue, rows, pipe]
    exact Example.populated.2.1
  refine ⟨history, venue, rows, pipe, book, by rw [book]; rfl, authz,
    (issuanceGrant _).mp authz.grants, empty, root, count, fresh, ?_, apart, fit⟩
  exact usable (x := spend) rfl rfl (by rw [count]; exact Nat.zero_lt_succ _) ne member
    pending (fresh _)

structure Second (base next : Indexed) (lock : Nat) : Prop where
  history : History NextBatch.market NextBatch.chain genesisPool (unpack next)
  rows : next.rows.toList = [Example.dueA, Example.dueB, NextBatch.dueC]
  pipeline : next.market.pipeline = NextBatch.extended.market.pipeline
  book : next.market.book = retired
  live : next.market.book.liveNotes = [(1,note1)]
  signed : Signed delta rotation auth lock base.market.ledger next.market.ledger
  postLock : lock = NextBatch.lock
  issuer : auth delta.asset.issuerAccount delta rotation = true
  debit : auth NextBatch.debtor delta rotation = true
  input : pool5SpendOk defaultCompress256 base.market.ledger note.assetId spend = true
  empty : verifyPool5Path 1 pool5Empty base.market.ledger.root path1 = true
  root : next.market.ledger.root = pool5QuadRoot 1 cm1 path1
  count : next.market.ledger.nextLeaf = 2
  used : next.market.ledger.spent spent0 = true
  spent : ∀ tag, next.market.ledger.spent tag = (tag == spent0)
  fresh : next.market.ledger.spent spent1 = false
  access : pool5SpendOk defaultCompress256 next.market.ledger note1.assetId spend1 = true
  openClaims : ∀ tag ∈ tags next.rows.toList, next.market.ledger.spent tag = false

/-- Use the same inclusion and opening as the second FIFO height. The
signed valuation is evaluated against the book actually installed. -/
theorem extend_sound (ok : starting = some s) (cut : install s Example.header = .inr base)
    (step : extend base lock = some next) : Second base next lock := by
  have first := starting_sound ok
  obtain ⟨_, rfl⟩ := (installed_iff _ _ _).mp cut
  have history := Journal.advance_history (by rw [unpack_index]; exact first.history) step
  obtain ⟨ready, inc, paid⟩ := Journal.advance_iff.mp step
  rw [unpack_index, includeBlock, first.pipeline, inclusion_without_shares _ _ _
    (show certified NextBatch.market NextBatch.chain Example.old.market.pipeline.finalized = true
      from NextBatch.next_certified)] at inc
  cases inc
  obtain ⟨_, rows, pipe, book, authz⟩ := result paid NextBatch.cleared
  change next.rows.toList = s.rows ++
    (NextBatch.chain.batch 1).zipWith (payment s.venue 1) NextBatch.outcomes at rows
  rw [first.rows, first.venue] at rows
  change next.market.book = retired at book
  change Signed ⟨s.market.book.home.right, s.market.book, retired, 1⟩ rotation auth lock
    s.market.ledger next.market.ledger at authz
  rw [first.book] at authz
  change Signed delta rotation auth lock s.market.ledger next.market.ledger at authz
  obtain ⟨issuer, debit⟩ := (grants _).mp authz.grants
  obtain ⟨count, ne, empty, root, member⟩ :=
    installedNote (n := note1) (c := cm1) (i := 1) (steps := path1) authz.applied rfl rfl
  rw [first.count] at count
  obtain ⟨_, _, _, pending, _, effect⟩ :=
    applyPool5JoinSplit_effects defaultCompress256 _ _ _ authz.applied
  have spent (tag) : next.market.ledger.spent tag = (tag == spent0) := by
    rw [effect, first.fresh, Bool.false_or]
    change [spent0].contains tag = _
    simp only [List.contains_cons, List.contains_nil, Bool.or_false]
  have fresh := (spent spent1).trans (beq_eq_false_iff_ne.mpr first.apart.1)
  refine ⟨history, rows, pipe, book, by rw [book]; rfl, authz, authz.locked.symm,
    issuer, debit, first.access, empty, root, count, (spent spent0).trans (beq_self_eq_true _),
    spent, fresh, ?_, ?_⟩
  · have nonePending : next.market.ledger.pending = fun _ => none :=
      pending.trans (applyPool5JoinSplit_effects defaultCompress256 _ _ _ first.signed.applied).2.2.2.1
    exact usable (x := spend1) rfl rfl (by rw [count]; exact Nat.lt_succ_self 1) ne member
      nonePending fresh
  · rw [rows]
    intro tag mem
    exact (spent tag).trans (beq_eq_false_iff_ne.mpr (by
      intro h
      subst tag
      exact first.apart.2.1 mem))

/-! ## Claims before and after the note move -/

open Journal (Committed restore resumeClaim positions receiveLog)

/-- The proof of each receipt supplies the ordered payment event. Burning
an indexed position leaves the book and authenticated note tree alone. -/
private theorem paidFrame {t u : Indexed} {prior : List Nat}
    (history : History NextBatch.market NextBatch.chain genesisPool (unpack t))
    (run : Committed t prior u) :
    History NextBatch.market NextBatch.chain genesisPool (unpack u) ∧
    u.market.book = t.market.book ∧ u.market.ledger.root = t.market.ledger.root ∧
    u.market.ledger.nextLeaf = t.market.ledger.nextLeaf ∧
    u.market.ledger.pending = t.market.ledger.pending ∧
    u.market.ledger.nowSeconds = t.market.ledger.nowSeconds := by
  induction run with
  | start => exact ⟨history, rfl, rfl, rfl, rfl, rfl⟩
  | @append xs b z w pin raw p prev claim ih =>
    obtain ⟨owned, free, rfl, rfl⟩ :=
      (collect_iff _ _ _ _).mp ((redeem_iff _ _ _ _ _ _).mp claim).2
    have old : Authenticated (unpack b).rows[w.index]? w := by
      apply (index_auth _ _).mp
      rw [index_unpack]
      exact owned
    have pay : collectOrdered (unpack b) w =
        some (burn (unpack b) w.due.dest.tag, w.due) := by
      rw [ordered_rule, ite_eq_left ⟨old, free⟩]
    exact ⟨.paid ih.1 pay, ih.2⟩

/-- This also applies after later payments, including Carol. No sequence
of successful collections can consume the replacement note. -/
theorem after_claims {prior : List Nat} {u : Indexed}
    (ok : starting = some s) (cut : install s Example.header = .inr base)
    (step : extend base lock = some next) (run : Committed next prior u) :
    History NextBatch.market NextBatch.chain genesisPool (unpack u) ∧
    u.rows.toList = [Example.dueA, Example.dueB, NextBatch.dueC] ∧
    u.market.book = retired ∧ u.market.ledger.root = pool5QuadRoot 1 cm1 path1 ∧
    u.market.ledger.nextLeaf = 2 ∧ u.market.ledger.spent spent0 = true ∧
    u.market.ledger.spent spent1 = false ∧
    pool5SpendOk defaultCompress256 u.market.ledger note1.assetId spend1 = true := by
  have second := extend_sound ok cut step
  obtain ⟨history, book, root, count, pending, now⟩ := paidFrame second.history run
  obtain ⟨rows, spent, _⟩ := Journal.restore_spec run.recover
  have free : u.market.ledger.spent spent1 = false := by
    apply Bool.eq_false_iff.mpr
    intro used
    rcases (spent _).mp used with initial | ⟨i, _, q, row, tag⟩
    · rw [second.fresh] at initial
      exact Bool.false_ne_true initial
    · have mem : spent1 ∈ tags next.rows.toList :=
        List.mem_map.mpr ⟨q, List.mem_iff_getElem?.mpr
          ⟨i, by rw [Array.getElem?_toList, row]⟩, tag.symm⟩
      rw [second.rows] at mem
      exact (starting_sound ok).apart.2.2 mem
  refine ⟨history, by rw [rows, second.rows], book.trans second.book, root.trans second.root,
    count.trans second.count, (spent _).mpr (.inl second.used), free, ?_⟩
  have access := second.access
  change u.market.ledger.spent spend1.nullifier = false at free
  have f : next.market.ledger.spent spend1.nullifier = false := second.fresh
  simp only [pool5SpendOk, pool5PendingOk, pending, now, count, root, free, f] at access ⊢
  exact access

/-- The receiver can keep the same stored records, in the same order,
with the same answers for every old submission, including malformed ones. -/
theorem transport {prior : List Nat} {live : Indexed} {log : ByteArray}
    (ok : starting = some s) (cut : install s Example.header = .inr base)
    (step : extend base lock = some next) (run : Committed base prior live)
    (read : positions base log = some prior) :
    positions next log = some prior ∧
    (∃ u, extend live lock = some u ∧ restore next prior = some u ∧
      Committed next prior u ∧ History NextBatch.market NextBatch.chain genesisPool (unpack u) ∧
      u.market.ledger.spent spent0 = true ∧ u.market.ledger.spent spent1 = false) ∧
    ∀ w : Evidence, ∀ pin raw, w.index < 2 →
      receiveLog next log w pin raw = receiveLog base log w pin raw := by
  obtain ⟨u, adv, kept⟩ := Journal.advance_committed step run
  obtain ⟨history, _, _, _, _, used, fresh, _⟩ := after_claims ok cut step kept
  refine ⟨Journal.positions_advance step read,
    ⟨u, adv, kept.recover, kept, history, used, fresh⟩, ?_⟩
  intro w pin raw old
  apply Journal.receiveLog_advance step read run
  rw [((installed_iff _ _ _).mp cut).2, index, (starting_sound ok).rows]
  exact old

/-- Issuing with identical seeds returns the same payment statement, pin
and raw proof as the original settlement, at either height. -/
theorem same_receipts (ok : starting = some s) (cut : install s Example.header = .inr base)
    (step : extend base lock = some next) (i : Nat) (seeds : List Digest384) :
    issue s i seeds = issue Example.old i seeds ∧
    issue (unpack next) i seeds = issue NextBatch.extended i seeds := by
  have rows : (unpack next).rows = NextBatch.extended.rows := (extend_sound ok cut step).rows
  simp only [issue, (starting_sound ok).rows, rows, and_self]

private theorem redeemIssued {w : Evidence} {pin raw : ByteArray} {seeds : List Digest384}
    (first : First s) (cut : install s Example.header = .inr base)
    (owned : Authenticated Example.old.rows[w.index]? w)
    (made : issue s w.index seeds = some (pin, raw)) :
    redeem base w pin raw = some (burn base w.due.dest.tag, w.due) := by
  rw [← first.rows] at owned
  rw [redeem_after_issue owned.1 made cut, ordered_rule,
    ite_eq_left ⟨owned, first.fresh _⟩, ((installed_iff _ _ _).mp cut).2]
  rfl

/-- An actual Alice commit before advancing. The original receipt now
acknowledges, Bob's original receipt still pays his full refund, and the
new position is independent of both. -/
theorem after_alice {ap ax bp bx : ByteArray} {aSeeds bSeeds : List Digest384}
    (ok : starting = some s) (cut : install s Example.header = .inr base)
    (step : extend base lock = some next)
    (alice : issue s 0 aSeeds = some (ap, ax)) (bob : issue s 1 bSeeds = some (bp, bx)) :
    let paid := burn base Example.dueA.dest.tag
    let u := burn next Example.dueA.dest.tag
    redeem base Example.alice ap ax = some (paid, Example.dueA) ∧
    extend paid lock = some u ∧ Committed next [0] u ∧
    resumeClaim next [0] Example.alice ap ax = some (false, Example.dueA) ∧
    resumeClaim next [0] Example.bob bp bx = some (true, Example.dueB) ∧
    collect u NextBatch.carol =
      some (burn u NextBatch.dueC.dest.tag, NextBatch.dueC) := by
  intro paid u
  have first := starting_sound ok
  have second := extend_sound ok cut step
  have a := redeemIssued (w := Example.alice) first cut Example.populated.2.2.1 alice
  have b := redeemIssued (w := Example.bob) first cut Example.populated.2.2.2.1 bob
  have width : base.rows.size = 2 := by
    rw [((installed_iff _ _ _).mp cut).2, index, first.rows]
    rfl
  have pre : Committed base [0] paid := Committed.append .start a
  obtain ⟨adv, again⟩ := Journal.advance_redeem step a
  refine ⟨a, adv, Committed.append .start again, ?_, ?_, ?_⟩
  · rw [Journal.advance_resume step pre Example.alice ap ax (by rw [width]; decide)]
    exact (Journal.decision NextBatch.opening first.history cut pre).mpr ⟨a, by decide⟩
  · rw [Journal.advance_resume step pre Example.bob bp bx (by rw [width]; decide)]
    exact (Journal.decision NextBatch.opening first.history cut pre).mpr ⟨b, by decide⟩
  · have row : next.rows[2]? = some NextBatch.dueC := by
      rw [← Array.getElem?_toList, second.rows]
      rfl
    have free := second.openClaims NextBatch.dueC.dest.tag (by
      rw [second.rows]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    apply (collect_iff _ _ _ _).mpr
    refine ⟨⟨row, rfl⟩, ?_, rfl, rfl⟩
    change (next.market.ledger.spent NextBatch.dueC.dest.tag ||
      (NextBatch.dueC.dest.tag == Example.dueA.dest.tag)) = false
    rw [free]
    rfl

/-- These checks also constrain attempts on an arbitrary supplied state.
They need no trust in its history or in a recoverable first settlement. -/
theorem extend_requires (step : extend base lock = some next) :
    lock = NextBatch.lock ∧
    applyPool5JoinSplit base.market.ledger rotation = some next.market.ledger ∧
    base.market.ledger.spent spent0 = false ∧ next.market.ledger.spent spent0 = true ∧
    spent0 ∉ tags base.rows.toList := by
  obtain ⟨ready, inc, ok⟩ := Journal.advance_iff.mp step
  obtain ⟨pipe, _, rfl⟩ := Option.map_eq_some_iff.mp inc
  cases clear : clearHead NextBatch.market NextBatch.chain pipe NextBatch.packets with
  | none =>
    simp only [settle, settleSealedFifoMarketBatch, clear] at ok
    contradiction
  | some pair =>
    obtain ⟨finished, rs⟩ := pair
    obtain ⟨_, _, _, _, leg⟩ := result ok clear
    have applied : applyPool5JoinSplit base.market.ledger rotation = some next.market.ledger :=
      leg.applied
    obtain ⟨valid, _, _, _, _, effect⟩ :=
      applyPool5JoinSplit_effects defaultCompress256 _ _ _ applied
    have inputs := (pool5JoinSplit_value_conserved _ _ _ valid).2.2.2.2.1
    have fresh : base.market.ledger.spent spent0 = false :=
      (inputs spend List.mem_cons_self).2.2.2.1
    have used : next.market.ledger.spent spent0 = true := by
      have mem : spent0 ∈ rotation.nullifiers := List.mem_cons_self
      rw [effect, List.contains_iff_mem.mpr mem, Bool.or_true]
    refine ⟨leg.locked.symm, applied, fresh, used, ?_⟩
    intro alias
    have same := (Journal.advance_frame step).2.2 spent0 alias
    exact Bool.false_ne_true (fresh.symm.trans (same.symm.trans used))

theorem refuse (bad : lock ≠ NextBatch.lock ∨ base.market.ledger.spent spent0 = true ∨
    spent0 ∈ tags base.rows.toList) : extend base lock = none := by
  cases h : extend base lock with
  | none => rfl
  | some _ =>
    obtain ⟨right, _, fresh, _, apart⟩ := extend_requires h
    rcases bad with wrong | used | collision
    · exact False.elim (wrong right)
    · exact False.elim (Bool.false_ne_true (fresh.symm.trans used))
    · exact False.elim (apart collision)

/-! ## Executable checks on the actual funded tables -/

private def controls (s : Ordered) (t next : Indexed) : Bool := Id.run do
  -- The truncated membership path leaves the note, ordinary debit, asset
  -- and public ports unchanged. Grant that exact transaction as a control.
  let bad := {rotation with inputs := [{spend with path := path.drop 1}]}
  let attempt := Journal.advance NextBatch.market NextBatch.chain
  let first := s.market.ledger
  let last := next.market.ledger
  let a := Example.dueA
  let c := NextBatch.dueC
  let aliasOld := {a with dest := {a.dest with tag := spent0}}
  let aliasNew := {c with dest := {c.dest with tag := spent0}}
  let conflict := {s with rows := [aliasOld, Example.dueB]}
  return checkNoteTransition delta bad && checkDebitAuthority (grantsFor bad) delta bad &&
    (applyPool5JoinSplit first bad).isNone &&
    (attempt (withNote NextBatch.valuation retired bad) t NextBatch.packets NextBatch.lock
      (grantsFor bad)).isNone &&
    (extend t 30).isNone && (extend next NextBatch.lock).isNone &&
    (attempt valuation t NextBatch.packets NextBatch.lock issuerOnlyAuth).isNone &&
    (attempt valuation t NextBatch.packets NextBatch.lock
      (fun who _ _ => who == NextBatch.debtor)).isNone &&
    (extend (burn t spent0) NextBatch.lock).isNone &&
    reserve conflict first [c] && !reserve conflict last [c] &&
    (extend (index conflict) NextBatch.lock).isNone &&
    reserve s first [aliasNew] && !reserve s last [aliasNew]

private def seeds (start : UInt64) : List Digest384 :=
  (List.range 6).map fun i => ⟨start, i.toUInt64, 3, 4, 5, 6⟩

/-- Exercise the receipt wire at both heights. Only the verdict leaves
this test. Alice's original bytes must still name her first payment. -/
private def receipts (s : Ordered) (t next : Indexed) : Bool := Id.run do
  let a := Example.alice
  let b := Example.bob
  let c := NextBatch.carol
  let some (ap,ax) := issue s a.index (seeds 1) | return false
  let some (bp,bx) := issue s b.index (seeds 2) | return false
  let some (cp,cx) := issue (unpack next) c.index (seeds 3) | return false
  let some (true,ra) := Journal.receiveLog t ByteArray.empty a ap ax | return false
  let log := (Aurora.Exec.wordsLE ra).toByteArray
  let some (paid,pa) := redeem t a ap ax | return false
  let some live := extend paid NextBatch.lock | return false
  let some restored := Journal.restore next [0] | return false
  let some (u,pc) := redeem live c cp cx | return false
  let some (v,pb) := redeem u b bp bx | return false
  return pa == a.due && pb == b.due && pc == c.due &&
    Journal.instruction a.index a.due == some ra && Journal.positions next log == some [0] &&
    Journal.receiveLog next log a ap ax == some (false,ra) &&
    (Journal.receiveLog next log a ap cx).isNone && (redeem live a ap ax).isNone &&
    Journal.resumeClaim next [0,2] b bp bx == some (true,b.due) &&
    (collect v a).isNone && (collect v b).isNone && (collect v c).isNone &&
    v.market.ledger.spent spent0 && !v.market.ledger.spent spent1 &&
    [live, restored].all fun state =>
      state.rows == next.rows && state.market.book == retired &&
      state.market.ledger.root == next.market.ledger.root &&
      state.market.ledger.spent a.due.dest.tag && state.market.ledger.spent spent0 &&
      !state.market.ledger.spent spent1 && (collect state b).isSome && (collect state c).isSome

private def checkTables (first : Ordered) (base next : Indexed) : Bool :=
  let l := first.market.ledger
  let k := next.market.ledger
  first.rows == Example.old.rows && next.rows.toList == NextBatch.extended.rows &&
    first.market.book == issued && issued.liveNotes == [(0,note)] &&
    next.market.book == retired && retired.liveNotes == [(1,note1)] &&
    issued.home.lockedCollateral == 30 && retired.home.lockedCollateral == NextBatch.lock &&
    issued.ordinary NextBatch.debtor == 5 && retired.ordinary NextBatch.debtor == 4 &&
    l.nextLeaf == 1 && l.root == pool5QuadRoot 0 cm path && !l.spent spent0 &&
    pool5SpendOk defaultCompress256 l note.assetId spend &&
    k.nextLeaf == 2 && k.root == pool5QuadRoot 1 cm1 path1 && k.root != l.root &&
    k.spent spent0 && !k.spent spent1 &&
    pool5SpendOk defaultCompress256 k note1.assetId ⟨note1,key1,1,path1,spent1⟩ &&
    controls first base next

private def exercise (src : Option Ordered) : Bool :=
  match src with
  | none => false
  | some first =>
    match install first Example.header with
    | .inl _ => false
    | .inr t =>
      match extend t NextBatch.lock with
      | none => false
      | some n => checkTables first t n && receipts first t n

@[no_expose] def audit : Bool := exercise starting

/-- Invert the open computation so the proof never reduces concrete
hashes, settlement wires or receipt bytes. -/
private theorem exercise_sound {src : Option Ordered} (ok : exercise src = true) :
    ∃ s t n, src = some s ∧ install s Example.header = .inr t ∧
      extend t NextBatch.lock = some n ∧ receipts s t n = true := by
  cases src with
  | none => exact False.elim (Bool.false_ne_true ok)
  | some s =>
    rw [exercise] at ok
    cases cut : install s Example.header with
    | inl _ =>
      rw [cut] at ok
      exact False.elim (Bool.false_ne_true ok)
    | inr t =>
      rw [cut] at ok
      dsimp only at ok
      cases step : extend t NextBatch.lock with
      | none =>
        rw [step] at ok
        exact False.elim (Bool.false_ne_true ok)
      | some n =>
        rw [step] at ok
        exact ⟨s, t, n, rfl, cut, step, (Bool.and_eq_true_iff.mp ok).2⟩

private theorem receiptWitness {t : Indexed} (ok : receipts s t next = true) :
    ∃ ap ax bp bx, issue s 0 (seeds 1) = some (ap,ax) ∧
      issue s 1 (seeds 2) = some (bp,bx) := by
  cases a : issue s Example.alice.index (seeds 1) with
  | none => simp [receipts, a] at ok
  | some first =>
    obtain ⟨ap, ax⟩ := first
    cases b : issue s Example.bob.index (seeds 2) with
    | none => simp [receipts, a, b] at ok
    | some second => exact ⟨ap, ax, second.1, second.2, a, b⟩

/-- The executable audit supplies the joint run and actual issued receipts.
The payment conclusions come from the signed and committed transitions. -/
theorem audit_sound (accepted : audit = true) :
    ∃ s t n ap ax bp bx,
      starting = some s ∧ install s Example.header = .inr t ∧
      extend t NextBatch.lock = some n ∧ First s ∧ Second t n NextBatch.lock ∧
      Committed n [0] (burn n Example.dueA.dest.tag) ∧
      resumeClaim n [0] Example.alice ap ax = some (false, Example.dueA) ∧
      resumeClaim n [0] Example.bob bp bx = some (true, Example.dueB) := by
  obtain ⟨first, t, n, ok, cut, step, bytes⟩ := exercise_sound (src := starting) accepted
  obtain ⟨ap, ax, bp, bx, a, b⟩ := receiptWitness bytes
  obtain ⟨_, _, run, ack, fresh, _⟩ := after_alice ok cut step a b
  exact ⟨first, t, n, ap, ax, bp, bx, ok, cut, step, starting_sound ok,
    extend_sound ok cut step, run, ack, fresh⟩

end Aurora.Protocol.CustodyAndSettlement.ChainSealed.Collection.Receipt.Funded
end
