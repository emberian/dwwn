module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/
public import Aurora.Protocol.Custody.FifoClaimExtension

/-!
# Reading stored FIFO payments across a signed settlement

Read the 36 words of each instruction in order. A row must agree with
the settlement in every field. The caller provides an authentic, complete
log. The checks here establish its interpretation at two successive states.
-/
set_option autoImplicit false
public section
namespace Aurora.Protocol.CustodyAndSettlement.ChainSealed.Collection.Receipt.Journal
open Aurora.Exec Aurora.Protocol.Markets

/-- The private instruction reuses the six rows in the proof. -/
def instruction (i : Nat) (p : Payment) : Option (List UInt64) := do
  return (← fields i p).flatMap CircuitFS.words

private def readRecord (t : Indexed) : Circuit384.Wire.Reader Nat := fun words => do
  let record := words.take 36
  let i := (← record[6]?).toNat
  let p ← t.rows[i]?
  guard (record == (← instruction i p))
  return (i, words.drop 36)

/-- Accept exactly one aligned stream of complete, matching payments. -/
def positions (t : Indexed) (log : ByteArray) : Option (List Nat) := do
  let ws ← WitnessFree.bytesToWordsLEArray log
  if ws.length % 36 = 0 ∧ ws.length / 36 ≤ t.rows.size then
    let (prior, []) ← Circuit384.Wire.many (readRecord t) (ws.length / 36) ws | none
    return prior
  else none

def receiveLog (t : Indexed) (log : ByteArray) (w : Evidence) (pin raw : ByteArray) :
    Option (Bool × List UInt64) := do
  let prior ← positions t log
  let (fresh,p) ← resumeClaim t prior w pin raw
  return (fresh, ← instruction w.index p)

variable {C : Committee} {m r n : Nat} {p : Market C} {c : Chain C}
  {val : FifoMarketValuation m r n} {base next : Indexed} {xs : Packets C}
  {lock : Nat} {auth : DebitAuthority}

private theorem record_kept (step : advance p c val base xs lock auth = some next)
    {ws rest : List UInt64} {i : Nat} (ok : readRecord base ws = some (i, rest)) :
    readRecord next ws = some (i, rest) := by
  unfold readRecord at *
  cases h : (ws.take 36)[6]? with
  | none => simp [h] at ok
  | some j =>
    cases row : base.rows[j.toNat]? with
    | none => simp [h, row] at ok
    | some q =>
      have same := (advance_old step row).1
      simp only [h, bind, Option.bind_some, row, same] at ok ⊢
      exact ok

private theorem stream_kept (step : advance p c val base xs lock auth = some next)
    (count : Nat) (ws : List UInt64) {is : List Nat} {rest : List UInt64}
    (read : Circuit384.Wire.many (readRecord base) count ws = some (is, rest)) :
    Circuit384.Wire.many (readRecord next) count ws = some (is, rest) := by
  induction count generalizing ws is rest with
  | zero => exact read
  | succ k ih =>
    rw [Circuit384.Wire.many] at read ⊢
    obtain ⟨⟨i, tail⟩, one, more⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨⟨js, rem⟩, others, eq⟩ := Option.bind_eq_some_iff.mp more
    simp only [record_kept step one, bind, Option.bind_some, ih tail others]
    exact eq

/-- The new receiver reads the same bytes at the same positions, even
before deciding whether the sequence was a series of valid redemptions. -/
theorem positions_advance (step : advance p c val base xs lock auth = some next)
    {log : ByteArray} {prior : List Nat} (old : positions base log = some prior) :
    positions next log = some prior := by
  obtain ⟨_, ⟨extra, rows, _⟩, _⟩ := advance_frame step
  have width : base.rows.size ≤ next.rows.size := by
    have len := congrArg List.length rows
    simp only [Array.length_toList, List.length_append] at len
    omega
  unfold positions at *
  obtain ⟨ws, bytes, accepted⟩ := Option.bind_eq_some_iff.mp old
  have fit : ws.length % 36 = 0 ∧ ws.length / 36 ≤ base.rows.size := by
    by_cases h : ws.length % 36 = 0 ∧ ws.length / 36 ≤ base.rows.size
    · exact h
    · rw [if_neg h] at accepted
      contradiction
  have larger := And.intro fit.1 (Nat.le_trans fit.2 width)
  rw [if_pos fit] at accepted
  simp only [bytes, bind, Option.bind_some]
  rw [if_pos larger]
  obtain ⟨⟨is, rest⟩, records, eq⟩ := Option.bind_eq_some_iff.mp accepted
  simp only [stream_kept step _ _ records, bind, Option.bind_some]
  exact eq

/-- A later signed batch leaves the wire response for an old row unchanged.
This covers a fresh payment, an acknowledgement and a failed request. -/
theorem receiveLog_advance (step : advance p c val base xs lock auth = some next)
    {prior : List Nat} {live : Indexed} {log : ByteArray}
    (recorded : positions base log = some prior) (run : Committed base prior live)
    (w : Evidence) (pin raw : ByteArray) (old : w.index < base.rows.size) :
    receiveLog next log w pin raw = receiveLog base log w pin raw := by
  simp only [receiveLog, positions_advance step recorded, recorded, bind, Option.bind_some,
    advance_resume step run w pin raw old]

end Aurora.Protocol.CustodyAndSettlement.ChainSealed.Collection.Receipt.Journal
end
