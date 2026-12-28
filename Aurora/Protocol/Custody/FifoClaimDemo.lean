module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/
public import Aurora.Protocol.Custody.FifoNextBatch
public import Aurora.Protocol.Custody.FifoJournalWire
import all Aurora.Protocol.Custody.ChainSealedFifoClearing

/-! Signed settlements and collections, shared by the CLI and executable audit. -/
set_option autoImplicit false
public section
namespace Aurora.Protocol.CustodyAndSettlement.ChainSealed.Collection.Receipt.Demo

open Aurora.Prelude
open SealedFifoMarketExample
open Journal (instruction positions)

def holder : String → Option Evidence
  | "alice" => some Example.alice
  | "bob" => some Example.bob
  | "carol" => some NextBatch.carol
  | _ => none

def signed : Option Ordered := do
  let ready ← includeBlock Example.market Example.chain Example.initial
  settle Example.market Example.chain ordinaryValuation ready Example.packets 30 issuerOnlyAuth

/-- Reconstruct the original installation before applying the later signed batch.
A checkpoint identifies the trusted settlement, independently of the request. -/
private def installed : Option Indexed := do
  let s ← NextBatch.starting
  let .inr t := install s Example.header | none
  return t

private def baseAt (height : Nat) : Option Indexed := do
  let t ← installed
  match height with
  | 1 => some t
  | 2 => NextBatch.extend t NextBatch.lock
  | _ => none

def send (who : String) (seeds : List Digest384) : Option (ByteArray × ByteArray) := do
  let user ← holder who
  let source ← if who == "carol" then (baseAt 2).map unpack else signed
  issue source user.index seeds

/-- Exercise collection on a fresh installed copy of the signed fixture.
This command performs no persistent transfers. -/
def receive (who : String) (pin raw : ByteArray) : Option Payment := do
  let user ← holder who
  let t ← baseAt (if who == "carol" then 2 else 1)
  let (paid,p) ← redeem t user pin raw
  guard ((redeem paid user pin raw).isNone && p == user.due)
  return p

/-- Return a decision to the transaction owner. Acknowledgement uses
the same full payment instruction as the original commit. -/
def resume (who : String) (log pin raw : ByteArray) (height : Nat := 1) :
    Option (Bool × List UInt64) := do
  let user ← holder who
  let t ← baseAt height
  Journal.receiveLog t log user pin raw

/-- Validate the prior journal at its original cut and at the signed successor.
The operator installs a new pin. No claim key or redemption is involved. -/
def authorizeExtension (log pin raw : ByteArray) : Option Nat := do
  let before ← installed
  let prior ← positions before log
  let _ ← Journal.restore before prior
  let after ← NextBatch.extend before NextBatch.lock
  -- positions_advance establishes that the same bytes have these exact
  -- positions on the extended table. Check spending on both snapshots.
  let _ ← Journal.restore after prior
  let w := NextBatch.carol
  guard (before.rows.size ≤ w.index ∧ after.rows[w.index]? = some w.due)
  let _ ← check w.index w.due pin raw
  guard (after.market.pipeline.clearCursor = 2)
  return after.market.pipeline.clearCursor

private def testSeeds (start : UInt64) : List Digest384 :=
  (List.range 6).map fun i => ⟨start,i.toUInt64,3,4,5,6⟩

def audit : Bool := Id.run do
  let some s := signed | return false
  let a := Example.alice
  let b := Example.bob
  let some (ap,ax) := issue s a.index (testSeeds 1) | return false
  let some (bp,bx) := issue s b.index (testSeeds 2) | return false
  let .inr t := install s Example.header | return false
  let some (u,pa) := redeem t a ap ax | return false
  let some (v,pb) := redeem u b bp bx | return false
  let some (prior,_) := collectOrdered s b | return false
  let .inr after := install prior Example.header | return false
  let wrong := {a.due with refund := a.due.refund + 1}
  return pa == a.due && pb == b.due &&
    (redeem v a ap ax).isNone && (redeem v b bp bx).isNone &&
    (redeem after b bp bx).isNone && (redeem after a ap ax).isSome &&
    (redeem t {a with key := b.key} ap ax).isNone &&
    (check b.index b.due ap ax).isNone && (check a.index wrong ap ax).isNone &&
    (check a.index a.due bp ax).isNone && (check a.index a.due ap bx).isNone &&
    (check a.index a.due ap (ax.push 0)).isNone &&
    (check a.index a.due (ap.push 0) ax).isNone &&
    (fields a.index {a.due with refund := UInt64.size}).isNone

def journalAudit : Bool := Id.run do
  let some s := signed | return false
  let a := Example.alice
  let b := Example.bob
  let some (ap,ax) := issue s a.index (testSeeds 1) | return false
  let some (bp,bx) := issue s b.index (testSeeds 2) | return false
  let some (true,ra) := resume "alice" ByteArray.empty ap ax | return false
  let first := (Aurora.Exec.wordsLE ra).toByteArray
  let some (true,rb) := resume "bob" first bp bx | return false
  let both := first ++ (Aurora.Exec.wordsLE rb).toByteArray
  let .inr t := install s Example.header | return false
  let some (prior,_) := collectOrdered s a | return false
  let .inr after := install prior Example.header | return false
  return instruction a.index a.due == some ra && instruction b.index b.due == some rb &&
    resume "alice" both ap ax == some (false,ra) && resume "bob" both bp bx == some (false,rb) &&
    (resume "alice" both ap bx).isNone && (resume "alice" (first ++ first) ap ax).isNone &&
    (resume "bob" (first.push 0) bp bx).isNone &&
    (Journal.resumeClaim t [0] {a with key := b.key} ap ax).isNone &&
    (Journal.resumeClaim t [2] a ap ax).isNone &&
    (Journal.resumeClaim after [] a ap ax).isNone && (Journal.resumeClaim after [0] a ap ax).isNone

/-- An old paid position, an old open position and a new open position
share one signed market and its live spent ledger. -/
def extensionAudit : Bool := Id.run do
  let some t := installed | return false
  let a := Example.alice
  let b := Example.bob
  let c := NextBatch.carol
  let some (ap,ax) := send "alice" (testSeeds 1) | return false
  let some (bp,bx) := send "bob" (testSeeds 2) | return false
  let some (cp,cx) := send "carol" (testSeeds 3) | return false
  let some (paid,_) := redeem t a ap ax | return false
  let some live := NextBatch.extend paid NextBatch.lock | return false
  let some (true,ra) := resume "alice" ByteArray.empty ap ax | return false
  let first := (Aurora.Exec.wordsLE ra).toByteArray
  let some (true,rc) := resume "carol" first cp cx 2 | return false
  let both := first ++ (Aurora.Exec.wordsLE rc).toByteArray
  let some (true,rb) := resume "bob" both bp bx 2 | return false
  let allPaid := both ++ (Aurora.Exec.wordsLE rb).toByteArray
  return authorizeExtension first cp cx == some 2 &&
    (authorizeExtension first cp ax).isNone &&
    (redeem live a ap ax).isNone && (redeem live b bp bx).isSome &&
    (redeem live c cp cx).isSome && (resume "carol" first cp cx).isNone &&
    instruction c.index c.due == some rc && instruction b.index b.due == some rb &&
    resume "alice" allPaid ap ax 2 == some (false,ra) &&
    resume "bob" allPaid bp bx 2 == some (false,rb) &&
    resume "carol" allPaid cp cx 2 == some (false,rc)

end Aurora.Protocol.CustodyAndSettlement.ChainSealed.Collection.Receipt.Demo
end
