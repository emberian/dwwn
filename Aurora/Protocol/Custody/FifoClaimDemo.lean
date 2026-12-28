module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/
public import Aurora.Protocol.Custody.FifoClaimJournal
public import Aurora.Protocol.Custody.FifoExitExample
import all Aurora.Protocol.Custody.ChainSealedFifoClearing

/-! The two-order signed example, shared by the CLI and executable audit. -/
set_option autoImplicit false
public section
namespace Aurora.Protocol.CustodyAndSettlement.ChainSealed.Collection.Receipt.Demo

open Aurora.Prelude
open SealedFifoMarketExample

def holder : String → Option Evidence
  | "alice" => some Example.alice
  | "bob" => some Example.bob
  | _ => none

def signed : Option Ordered := do
  let ready ← includeBlock Example.market Example.chain Example.initial
  settle Example.market Example.chain ordinaryValuation ready Example.packets 30 issuerOnlyAuth

def send (who : String) (seeds : List Digest384) : Option (ByteArray × ByteArray) := do
  let source ← signed
  let user ← holder who
  issue source user.index seeds

/-- Exercise collection on a fresh installed copy of the signed fixture.
This command performs no persistent transfers. -/
def receive (who : String) (pin raw : ByteArray) : Option Payment := do
  let source ← signed
  let user ← holder who
  let .inr t := install source Example.header | none
  let (paid,p) ← redeem t user pin raw
  guard ((redeem paid user pin raw).isNone && p == user.due)
  return p

/-- The private instruction reuses the exact six rows in the proof. -/
private def instruction (i : Nat) (p : Payment) : Option (List UInt64) := do
  return (← fields i p).flatMap Aurora.Exec.CircuitFS.words

/-- Validate each stored payment against its position in the installed
settlement. The caller supplies the complete committed prefix in order. -/
private def positions (t : Indexed) (log : ByteArray) : Option (List Nat) := do
  let words ← Aurora.Exec.WitnessFree.bytesToWordsLEArray log
  guard (words.length % 36 = 0 ∧ words.length / 36 ≤ t.rows.size)
  (List.range (words.length / 36)).mapM fun j => do
    let record := (words.drop (36*j)).take 36
    let i := (← record[6]?).toNat
    let p ← t.rows[i]?
    guard (record == (← instruction i p))
    return i

/-- Return a decision to the transaction owner. Acknowledgement uses
the same full payment instruction as the original commit. -/
def resume (who : String) (log pin raw : ByteArray) :
    Option (Bool × List UInt64) := do
  let source ← signed
  let user ← holder who
  let .inr t := install source Example.header | none
  let prior ← positions t log
  let (fresh,p) ← Journal.resumeClaim t prior user pin raw
  return (fresh, ← instruction user.index p)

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

end Aurora.Protocol.CustodyAndSettlement.ChainSealed.Collection.Receipt.Demo
end
