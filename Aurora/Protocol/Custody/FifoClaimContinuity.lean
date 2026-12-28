module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/
public import Aurora.Protocol.Custody.FifoJournalWire
import all Aurora.Protocol.Custody.FifoJournalWire
import all Aurora.Protocol.Custody.FifoClaimJournal

/-!
# Keeping a payout journal when the companion note ledger changes

An earlier private journal records payout positions and full instructions.
At a given height the operator replays the signed settlement. This check
only relates what a holder can collect. The newly replayed note ledger,
its root and its authorization must come from the settlement itself.
-/
set_option autoImplicit false
public section
namespace Aurora.Protocol.CustodyAndSettlement.ChainSealed.Collection.Receipt.Journal

/-- Refuse a change of venue, a different payment at any position or an
already consumed collection right that the original table marked free.
The check is symmetric on consumed rights. -/
def reconcile (original : Ordered) (t : Indexed) : Option Indexed :=
  if t.venue.instanceId = original.venue.instanceId ∧
      original.rows.toArray = t.rows ∧
      original.rows.all (fun q => original.market.ledger.spent q.dest.tag ==
        t.market.ledger.spent q.dest.tag) = true then some t else none

private structure Same (a b : Indexed) : Prop where
  rows : a.rows = b.rows
  spent : ∀ {i : Nat} {q : Payment}, a.rows[i]? = some q →
    a.market.ledger.spent q.dest.tag = b.market.ledger.spent q.dest.tag

variable {s : Ordered} {a b t u : Indexed} {prior : List Nat}
  {w : Evidence} {pin raw log : ByteArray} {q : Payment}

private theorem agreement (ok : reconcile s t = some b) : Same (index s) b := by
  unfold reconcile at ok
  split at ok
  · rename_i cond
    cases ok
    refine ⟨cond.2.1, ?_⟩
    intro i p row
    change s.rows.toArray[i]? = some p at row
    rw [List.getElem?_toArray] at row
    exact beq_iff_eq.mp (List.all_eq_true.mp cond.2.2 p (List.mem_of_getElem? row))
  · contradiction

private theorem Same.flip (h : Same a b) : Same b a :=
  ⟨h.rows.symm, fun row => (h.spent (by rw [h.rows]; exact row)).symm⟩

private theorem Same.burn (h : Same a b) (tag : Aurora.Prelude.Hash256) :
    Same (Collection.burn a tag) (Collection.burn b tag) := by
  refine ⟨h.rows, ?_⟩
  intro i p row
  change a.rows[i]? = some p at row
  simp only [Collection.burn, h.spent row]

private theorem Same.pay (h : Same a b) (paid : redeem a w pin raw = some (u, q)) :
    ∃ v, redeem b w pin raw = some (v, q) ∧ Same u v := by
  obtain ⟨proof, payment⟩ := (redeem_iff _ _ _ _ _ _).mp paid
  obtain ⟨auth, free, rfl, rfl⟩ := (collect_iff _ _ _ _).mp payment
  have fresh := (h.spent auth.1).symm.trans free
  exact ⟨_, (redeem_iff _ _ _ _ _ _).mpr ⟨proof,
    (collect_iff _ _ _ _).mpr ⟨by rw [← h.rows]; exact auth, fresh, rfl, rfl⟩⟩, h.burn _⟩

private theorem Same.replay (h : Same a b) (run : Journal.restore a prior = some u) :
    ∃ v, Journal.restore b prior = some v ∧ Same u v := by
  induction prior generalizing a b with
  | nil =>
    change some a = some u at run
    cases run
    exact ⟨_, rfl, h⟩
  | cons i tail ih =>
    obtain ⟨p, row, free, more⟩ := restore_cons.mp run
    obtain ⟨v, recovered, agree⟩ := ih (h.burn _) more
    exact ⟨v, restore_cons.mpr ⟨p, by rw [← h.rows]; exact row,
      (h.spent row).symm.trans free, recovered⟩, agree⟩

private theorem Same.reply (h : Same a b) {fresh : Bool}
    (ok : resumeClaim a prior w pin raw = some (fresh, q)) :
    resumeClaim b prior w pin raw = some (fresh, q) := by
  cases run : restore a prior with
  | none => rw [invalid run] at ok; contradiction
  | some x =>
    obtain ⟨y, restored, agree⟩ := h.replay run
    cases fresh with
    | false => rwa [ack_iff run, h.rows, ← ack_iff restored] at ok
    | true =>
      obtain ⟨_, paid⟩ := (fresh_iff run).mp ok
      obtain ⟨_, again, _⟩ := agree.pay paid
      exact (fresh_iff restored).mpr ⟨_, again⟩

private theorem Same.decoded (h : Same a b) (bytes : ByteArray) :
    positions a bytes = positions b bytes := by
  have eq := h.rows
  cases a
  cases b
  dsimp only at eq
  cases eq
  rfl

/-- Even malformed requests or damaged log bytes have the same result
on the two tables. Only a successful signed replay can supply the new base. -/
theorem reconcile_response (ok : reconcile s t = some b)
    (bytes : ByteArray) (user : Evidence) (roots proof : ByteArray) :
    receiveLog b bytes user roots proof = receiveLog (index s) bytes user roots proof := by
  have h := agreement ok
  have eq (is : List Nat) : resumeClaim b is user roots proof =
      resumeClaim (index s) is user roots proof := by
    apply Option.ext
    rintro ⟨fresh, payment⟩
    exact ⟨h.flip.reply, h.reply⟩
  simp only [receiveLog, h.decoded, eq]

/-- Every successful historical redemption can be made on the new
base with its original evidence and bytes. The resulting states need
agree only on payments and their collection bits. -/
theorem reconcile_committed (ok : reconcile s t = some b)
    (run : Committed (index s) prior u) :
    ∃ v, Committed b prior v ∧ v.rows = u.rows ∧
      ∀ (i : Nat) (p : Payment), u.rows[i]? = some p →
        v.market.ledger.spent p.dest.tag = u.market.ledger.spent p.dest.tag := by
  suffices ∃ v, Committed b prior v ∧ Same u v by
    obtain ⟨v, there, agree⟩ := this
    exact ⟨v, there, agree.rows.symm, fun _ _ row => (agree.spent row).symm⟩
  induction run with
  | start => exact ⟨b, .start, agreement ok⟩
  | append prev paid ih =>
    obtain ⟨x, prefixRun, agree⟩ := ih
    obtain ⟨y, made, same⟩ := agree.pay paid
    exact ⟨y, prefixRun.append made, same⟩

/-- The transaction owner receives the exact updated log together with the
state reconstructed from that log. A refusal yields no bytes to commit. -/
def preparePayment (base : Indexed) (bytes : ByteArray) (user : Evidence)
    (roots proof : ByteArray) : Option (Indexed × ByteArray × Bool × List UInt64) := do
  let reply ← receiveLog base bytes user roots proof
  let updated := updateLog bytes reply
  let live ← restore base (← positions base updated)
  return (live, updated, reply)

/-- Starting with the old journal alone, the same user can obtain the same
instruction after reconciliation. The first decision appends exactly one
record when fresh. Retrying from its resulting bytes reproduces the entire
recovered state and the instruction with no further payment. -/
theorem reconcile_payment {fresh : Bool} {ws : List UInt64}
    (ok : reconcile s t = some b)
    (read : positions (index s) log = some prior)
    (run : Committed (index s) prior u)
    (old : receiveLog (index s) log w pin raw = some (fresh, ws)) :
    let updated := updateLog log (fresh, ws)
    let indices := if fresh then prior ++ [w.index] else prior
    ∃ state,
      preparePayment b log w pin raw = some (state, updated, fresh, ws) ∧
      updated.size = log.size + (if fresh then 288 else 0) ∧
      Committed b indices state ∧
      preparePayment b updated w pin raw = some (state, updated, false, ws) ∧
      redeem state w pin raw = none := by
  intro updated indices
  obtain ⟨live, kept, _⟩ := reconcile_committed ok run
  have parsed := ((agreement ok).decoded log).symm.trans read
  have claim := (reconcile_response ok log w pin raw).trans old
  obtain ⟨_, _, _, size, _, after, commits, recovers, _, spent, ack, _⟩ :=
    receiveLog_update parsed kept claim
  refine ⟨_, ?_, size, commits, ?_, spent⟩
  · simp only [preparePayment, claim, bind, Option.bind_some, after, recovers]
    rfl
  · change receiveLog b updated w pin raw = some (false, ws) at ack
    change positions b updated = some indices at after
    change restore b indices = _ at recovers
    simp only [preparePayment, ack, bind, Option.bind_some, updateLog_ack, after, recovers]
    rfl

end Aurora.Protocol.CustodyAndSettlement.ChainSealed.Collection.Receipt.Journal
end
