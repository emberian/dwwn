module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.Custody.FifoExitMigration
import all Aurora.Protocol.Custody.ChainSealedFifoClearing
import all Aurora.Prelude.Basic
import all Aurora.OS.Kernel.BeltAndDigest
import all Aurora.Protocol.Custody.DarkCowClearing

/-! Two funded positions on the same side of the same sealed FIFO quote. -/
set_option autoImplicit false
@[expose] public section
namespace Aurora.Protocol.CustodyAndSettlement.ChainSealed.Collection.Example

open Aurora.Prelude (Hash256 defaultCompress256)
open Aurora.Protocol.Markets SealedFifoMarketExample
open TwoPriceSeal (committee)

def venue : Venue := ⟨⟨100,0,0,0⟩, ⟨101,0,0,0⟩, ⟨102,0,0,0⟩, by decide, []⟩
def keyA : Hash256 := ⟨13,0,0,0⟩
def keyB : Hash256 := ⟨23,0,0,0⟩
def a := sampleLedger.entry
def b : Admission :=
  { a with
    envelope := {a.envelope with label := {a.envelope.label with request := ⟨21,0,0,0⟩}}
    spend := {a.spend with nullifierHash := ⟨21,0,0,0⟩}
    collectTo := ⟨pool5Owner defaultCompress256 keyB, ⟨24,0,0,0⟩⟩ }

def first : FundedOrder := ⟨⟨2,1,true,0,2⟩, 3, by decide⟩
def second : FundedOrder := ⟨⟨2,10,true,1,20⟩, 20, by decide⟩
def decode (x : Admission) := if x.spend.nullifierHash = a.spend.nullifierHash then first else second

def chain : Chain committee :=
  { sampleLedger.chain with batch := fun k => if k = 0 then [a,b] else [] }

/-- The fixture fixes the signed transcript, just as in the one-order
ledger. The two registered sizes use the same sealed price bit. Read that
bit with the existing two-share combiner before selecting the funded size.
Votes, tags and membership in the two-entry registry are test data. -/
def market : Market committee :=
  { sampleLedger.market with
    verify := fun i h sig =>
      h == voteHeader i h.seq (sampleLedger.digest (chain.batch h.seq)) &&
        decide (sig = sampleLedger.vote i h.seq h.stateDigest)
    verifySpend := fun k x => decide (k = 0 ∧ (x = a ∨ x = b))
    combine := fun _ _ vs x => do
      let bit ← sampleLedger.market.combine 0 [a] vs a
      guard (bit.order.limitPrice = 2)
      return decode x }

def opening : OpeningLaw market where
  decode _ x := decode x
  reserved id :=
    if id = a.spend.nullifierHash then some (true, 3)
    else if id = b.spend.nullifierHash then some (true, 20) else none
  funded := by
    intro k x ok
    have hx : k = 0 ∧ (x = a ∨ x = b) := of_decide_eq_true ok
    rcases hx.2 with rfl | rfl <;> rfl
  reconstruct := by
    intro k block vs distinct many good x _ _
    have bit : sampleLedger.market.combine 0 [a] vs a = some (TwoPriceSeal.order true) :=
      sampleLedger.opening.reconstruct 0 [a] vs distinct many good a List.mem_cons_self
        (decide_eq_true ⟨rfl,rfl⟩)
    simp only [market, bit]
    rfl

def packets : Packets committee := fun i =>
  if i.val < 2 then some (sampleLedger.issuer.signShare i 0 (market.digest [a,b])
    (sampleLedger.issuer.key i 0)) else none

def initial : Ordered := start venue genesisPool exampleTerms.current (emptyNullifierLedger pool5Empty)
def ready : Ordered :=
  {initial with market := {initial.market with pipeline := ⟨1,0,genesisPool⟩}}

def outcomes : List Outcome := [⟨first,2,1,2,1⟩, ⟨second,2,0,0,20⟩]
def dueA : Payment := ⟨venue.instanceId, 0, a.spend.nullifierHash, a.collectTo,
  venue.base, 1, venue.cash, 1⟩
def dueB : Payment := ⟨venue.instanceId, 0, b.spend.nullifierHash, b.collectTo,
  venue.base, 0, venue.cash, 20⟩
def alice : Evidence := ⟨0, dueA, keyA⟩
def bob : Evidence := ⟨1, dueB, keyB⟩

def old : Ordered :=
  ⟨venue, ⟨⟨1,1,⟨9,22⟩⟩, ordinaryAfterBook, initial.market.ledger⟩, [dueA, dueB]⟩
def header : Header := ⟨venue.instanceId, 1, 2, 2, 2⟩

theorem certified_pair : certified market chain 0 = true := by
  have va : market.verifySpend 0 a = true := decide_eq_true ⟨rfl, .inl rfl⟩
  have vb : market.verifySpend 0 b = true := decide_eq_true ⟨rfl, .inr rfl⟩
  have adm : admissible market chain 0 = true := by
    change (decide [a.spend.nullifierHash, b.spend.nullifierHash].Nodup &&
      [a,b].all (fun x => decide (x.envelope.label.epoch = 0) && market.verifySpend 0 x) &&
      true) = true
    rw [List.all_cons, List.all_cons, va, vb]; rfl
  rw [certified, adm]
  rfl

theorem included : includeBlock market chain initial = some ready := by
  rw [includeBlock, inclusion_without_shares market chain _ certified_pair]
  rfl

theorem cleared :
    clearHead market chain ready.market.pipeline packets = some (old.market.pipeline, outcomes) := by
  have enough : Enough market chain 0 packets := ⟨certified_pair, by change 2 ≤ 2; exact Nat.le_refl _⟩
  rw [clearHead_spec opening chain _ _ (by decide) enough]
  rfl

/-- Recover the precise signed leg, including the supplied authority,
from an actual successful run. -/
private theorem leg {C : Committee} {p : Market C} {c : Chain C} {s t : SealedFifoMarketState}
    {xs : Packets C} {rs : List Outcome}
    (ok : settleSealedFifoMarketBatch p c ordinaryValuation s xs 30 issuerOnlyAuth = some (t, rs)) :
    settleSignedMarket (ordinaryValuation.terms s.book s.pipeline.pool rs)
      (ordinaryValuation.proposal s.book s.pipeline.pool rs)
      (ordinaryValuation.witness s.book s.pipeline.pool rs) s.ledger 30 issuerOnlyAuth
      (ordinaryValuation.tx s.book s.pipeline.pool rs) = some (t.book, t.ledger) := by
  unfold settleSealedFifoMarketBatch at ok
  split at ok
  · cases ok
  · dsimp only at ok
    split at ok
    · split at ok
      · cases ok
      · rename_i _ _ h
        cases ok; exact h
    · cases ok

/-- Both fixtures debit exactly two, so the existing valuation builds
definitionally identical signed inputs and carries. Reuse its kernel-checked
settlement without reducing the packed circuit a second time. -/
theorem signed_pair :
    settleSealedFifoMarketBatch market chain ordinaryValuation ready.market packets 30 issuerOnlyAuth =
      some (old.market, outcomes) := by
  obtain ⟨_, _, _, _, _, t, ok, _, _, book, _⟩ := sealedFifoMarket_end_to_end_witness
  have valid := leg ok
  have joined := (settleSignedMarket_backed _ _ _ _ _ _ _ _ _ valid).2.2.2.2.2.2
  have ledger : t.ledger = initial.market.ledger := by
    change t.ledger = emptyNullifierLedger pool5Empty
    unfold applyPool5JoinSplit applyPool5JoinSplitWith at joined
    split at joined
    · exact (Option.some.inj joined).symm
    · cases joined
  rw [ledger, book] at valid
  unfold settleSealedFifoMarketBatch
  rw [cleared]
  dsimp only
  have gate : (decide ((ordinaryValuation.terms ready.market.book ready.market.pipeline.pool
        outcomes).current = ready.market.book) &&
      decide (batchDebit outcomes ≤ (ordinaryValuation.proposal ready.market.book
        ready.market.pipeline.pool outcomes).escrow) &&
      decide (batchEscrow (outcomes.map Outcome.source) ≤ (ordinaryValuation.terms
        ready.market.book ready.market.pipeline.pool outcomes).totalLocked)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨rfl, by change 2 ≤ 4; decide⟩, by change 23 ≤ 34; decide⟩
  rw [ite_eq_left gate]
  have result : settleSignedMarket
      (ordinaryValuation.terms ready.market.book ready.market.pipeline.pool outcomes)
      (ordinaryValuation.proposal ready.market.book ready.market.pipeline.pool outcomes)
      (ordinaryValuation.witness ready.market.book ready.market.pipeline.pool outcomes)
      ready.market.ledger 30 issuerOnlyAuth
      (ordinaryValuation.tx ready.market.book ready.market.pipeline.pool outcomes) =
      some (ordinaryAfterBook, initial.market.ledger) := valid
  rw [result]
  rfl

theorem accepted :
    settle market chain ordinaryValuation ready packets 30 issuerOnlyAuth = some old := by
  apply (settle_iff _ _ _ _ _ _ _ _).mpr
  exact ⟨old.market, outcomes, signed_pair, rfl, rfl⟩

theorem populated :
    History market chain genesisPool old ∧ admit old header = true ∧
    Authenticated old.rows[alice.index]? alice ∧ Authenticated old.rows[bob.index]? bob ∧
    alice.index ≠ bob.index ∧ old.market.ledger.spent dueA.dest.tag = false ∧
    old.market.ledger.spent dueB.dest.tag = false ∧ old.market.book.home.lockedCollateral = 30 ∧
    old.market.book.home.owing = 10 ∧ old.market.book.bearerTotal = 10 := by
  have h : History market chain genesisPool ready :=
    .included (.initial venue exampleTerms.current pool5Empty (fun _ => false) 0 0) included
  exact ⟨.settled h ordinaryValuation packets 30 issuerOnlyAuth accepted,
    rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, by decide, rfl, rfl, rfl, rfl, rfl⟩

theorem bothOrders :
    let t := index old
    let left := burn t dueA.dest.tag
    let right := burn t dueB.dest.tag
    Preserved opening chain genesisPool old header t alice ∧
    Preserved opening chain genesisPool old header t bob ∧
    collect t alice = some (left, dueA) ∧ collect left alice = none ∧
    collect left bob = some (burn left dueB.dest.tag, dueB) ∧
    collect t bob = some (right, dueB) ∧ collect right bob = none ∧
    collect right alice = some (burn right dueA.dest.tag, dueA) := by
  intro t left right
  obtain ⟨run, ok, ha, hb, distinct, fa, fb, _⟩ := populated
  have installed := (installed_iff old header t).mpr ⟨ok, rfl⟩
  have x := migrated opening run installed ha
  have y := migrated opening run installed hb
  obtain ⟨xa, replayA, nextB⟩ := x.fresh fa
  obtain ⟨yb, replayB, nextA⟩ := y.fresh fb
  exact ⟨x, y, xa, replayA alice rfl, nextB bob hb distinct fb,
    yb, replayB bob rfl, nextA alice ha (Ne.symm distinct) fa⟩

/-- A genuinely nonempty *spent* history crossing the same boundary. -/
theorem spentBeforeCut :
    let s := burn old dueA.dest.tag
    History market chain genesisPool s ∧ install s header = .inr (index s) ∧
    collect (index s) alice = none ∧
    collect (index s) bob = some (burn (index s) dueB.dest.tag, dueB) := by
  intro s
  obtain ⟨run, ok, ha, hb, _, fa, _, _⟩ := populated
  have pay : collectOrdered old alice = some (s, dueA) := by
    rw [ordered_rule, ite_eq_left ⟨ha, fa⟩]
    rfl
  have later := History.paid run pay
  have installed := (installed_iff s header (index s)).mpr ⟨ok, rfl⟩
  exact ⟨later, installed, (migrated opening later installed (w := alice) ha).stale rfl,
    ((migrated opening later installed (w := bob) hb).fresh rfl).1⟩

def independent (t : Indexed) (one two : Evidence) : Bool := Id.run do
  let some (u, x) := collect t one | return false
  if x != one.due || (collect u one).isSome then return false
  let some (z, y) := collect u two | return false
  return y == two.due && (collect z one).isNone && (collect z two).isNone &&
    z.market.book == t.market.book && z.market.pipeline == t.market.pipeline &&
    z.market.ledger.root == t.market.ledger.root

def conflicts (s : Ordered) : Bool :=
  let n : PendingNote := ⟨0, keyA, keyB, dueA.dest.tag⟩
  let withNote := {s with venue := {s.venue with pending := [(keyB, n)]}}
  let pendingTag := deriveNoteNullifier defaultCompress256 keyB n.spendTag (.senderReclaim keyA)
  let replaceTag := fun t => {dueB with dest := {dueB.dest with tag := t}}
  !reserve s s.market.ledger [dueA, replaceTag dueA.dest.tag] &&
    !reserve s s.market.ledger [dueA, replaceTag dueA.funding] &&
    !reserve withNote s.market.ledger [dueA, replaceTag pendingTag] &&
    !reserve s (burn s dueB.dest.tag).market.ledger [dueA, dueB]

/-- Executed by aurora-audit. Only a Boolean crosses the audit boundary. -/
def audit : Bool := Id.run do
  let some s := includeBlock market chain initial | return false
  let apply := settle market chain ordinaryValuation s
  if (apply packets 31 issuerOnlyAuth).isSome ||
      (apply packets 30 (fun _ _ _ => false)).isSome ||
      (apply (fun i => if i.val == 0 then packets i else none) 30 issuerOnlyAuth).isSome ||
      !conflicts s then return false
  let some source := apply packets 30 issuerOnlyAuth | return false
  if source.market.book != ordinaryAfterBook || source.market.pipeline != old.market.pipeline ||
      source.rows != [dueA, dueB] then return false
  let bad := [{header with installed := venue.base}, {header with batches := 2},
    {header with positions := 1}, {header with drop := 0}, {header with drop := 3},
    {header with copyBudget := 1}, {header with copyBudget := UInt64.size}]
  for h in bad do
    let .inl unchanged := install source h | return false
    if (carry source h alice).isSome || (collectOrdered unchanged bob).isNone ||
        (collectOrdered unchanged alice).isNone then return false
  let .inr t := install source header | return false
  let some (u, x) := carry source header alice | return false
  let some (v, y) := carry source header bob | return false
  if u.rows != t.rows || v.rows != t.rows || !independent t x y || !independent t y x then
    return false
  let wrong := [{alice with index := 1}, {alice with index := 2}, {alice with key := keyB},
    {alice with due := {dueA with funding := dueB.funding}},
    {alice with due := {dueA with refund := 0}},
    {alice with due := {dueA with proceeds := 2}},
    {alice with due := {dueA with outputAsset := venue.cash}},
    {alice with due := {dueA with dest := dueB.dest}}]
  if wrong.any (fun w => (collect t w).isSome) then return false
  let some (paid, q) := collectOrdered source alice | return false
  let .inr spent := install paid header | return false
  let some (last, refund) := collect spent bob | return false
  return q == dueA && refund == dueB && (collect spent alice).isNone &&
    (collect last alice).isNone && (collect last bob).isNone &&
    (walk source.rows 2).2 == 3 && t.rows[2]?.isNone

end Aurora.Protocol.CustodyAndSettlement.ChainSealed.Collection.Example
end
