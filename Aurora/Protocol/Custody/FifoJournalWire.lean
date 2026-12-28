module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/
public import Aurora.Protocol.Custody.FifoClaimExtension
import all Aurora.Protocol.Custody.FifoClaimReceipt

/-!
# Reading stored FIFO payments across a signed settlement

Read the 36 words of each instruction in order. A row must agree with
the settlement in every field. The caller provides an authentic, complete
log. A successful response either appends one complete instruction or leaves
the log unchanged. Recovery of these bytes works across signed settlements.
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

/-- Commit only a fresh payment. Acknowledgements preserve every byte. -/
@[expose] def updateLog (log : ByteArray) (decision : Bool × List UInt64) : ByteArray :=
  if decision.1 then log ++ (wordsLE decision.2).toByteArray else log

@[simp] theorem updateLog_fresh (log : ByteArray) (ws : List UInt64) :
    updateLog log (true, ws) = log ++ (wordsLE ws).toByteArray := rfl

@[simp] theorem updateLog_ack (log : ByteArray) (ws : List UInt64) :
    updateLog log (false, ws) = log := rfl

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
    · rw [ite_eq_right h] at accepted
      contradiction
  have larger := And.intro fit.1 (Nat.le_trans fit.2 width)
  rw [ite_eq_left fit] at accepted
  simp only [bytes, bind, Option.bind_some]
  rw [ite_eq_left larger]
  obtain ⟨⟨is, rest⟩, records, eq⟩ := Option.bind_eq_some_iff.mp accepted
  simp only [stream_kept step _ _ records, Option.bind_some]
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

open WitnessFree (readWordLoop bytesToWordsLEArray)

/- The reader runs backwards. It consumes the new suffix into its
accumulator before reading the original bytes at their old offsets. -/
private theorem loop_prefix (a b : ByteArray) (n : Nat) (ha : n * 8 ≤ a.size)
    (hab : n * 8 ≤ (a ++ b).size) (xs ys : List UInt64) :
    readWordLoop (a ++ b) n hab (xs ++ ys) = readWordLoop a n ha xs ++ ys := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    have same (h k) : loadWordLE (a ++ b) (n * 8) h = loadWordLE a (n * 8) k := by
      simp (disch := omega) only [loadWordLE, ByteArray.getElem_append_left]
    rw [readWordLoop, readWordLoop]
    dsimp only
    rw [same _ (by omega)]
    exact ih _ _ (_ :: xs)

private theorem loop_append (a b : ByteArray) (n m : Nat) (size : n * 8 = a.size)
    (hb : m * 8 ≤ b.size) (hab : (n + m) * 8 ≤ (a ++ b).size) (acc : List UInt64) :
    readWordLoop (a ++ b) (n + m) hab acc =
      readWordLoop a n (Nat.le_of_eq size) [] ++ readWordLoop b m hb acc := by
  induction m generalizing acc with
  | zero => exact loop_prefix a b n (Nat.le_of_eq size) hab [] acc
  | succ m ih =>
    have shift (h k) : loadWordLE (a ++ b) ((n + m) * 8) h = loadWordLE b (m * 8) k := by
      simp (disch := omega) only [loadWordLE, Nat.add_mul, size, Nat.add_assoc,
        ByteArray.getElem_append_right, Nat.add_sub_cancel_left]
    simp only [Nat.add_succ]
    rw [readWordLoop, readWordLoop]
    dsimp only
    rw [shift _ (by omega)]
    exact ih _ _ (_ :: acc)

private theorem decode_append {a b : ByteArray} {xs ys : List UInt64}
    (left : bytesToWordsLEArray a = some xs) (right : bytesToWordsLEArray b = some ys) :
    bytesToWordsLEArray (a ++ b) = some (xs ++ ys) := by
  unfold bytesToWordsLEArray at *
  split at left <;> try contradiction
  split at right <;> try contradiction
  cases left
  cases right
  have width := ByteArray.size_append (a := a) (b := b)
  have count : (a ++ b).size / 8 = a.size / 8 + b.size / 8 := by omega
  rw [ite_eq_left (by omega)]
  simp only [count]
  exact congrArg some (loop_append a b _ _ (by omega) _ _ [])

private theorem instruction_shape {i : Nat} {q : Payment} {ws : List UInt64}
    (ok : instruction i q = some ws) :
    ws.length = 36 ∧ ws[6]?.map UInt64.toNat = some i := by
  by_cases fit : i < UInt64.size ∧ q.height < UInt64.size ∧
      q.proceeds < UInt64.size ∧ q.refund < UInt64.size
  · simp [instruction, fields, guard, fit] at ok
    subst ws
    refine ⟨rfl, ?_⟩
    exact congrArg some (UInt64.toNat_ofNat_of_lt' fit.1)
  · simp [instruction, fields, guard, fit, failure] at ok

variable {prior : List Nat} {live : Indexed} {log pin raw : ByteArray}
  {w : Evidence} {flag : Bool} {ws : List UInt64}

/-- Every committed index is distinct and names an installed row. -/
theorem Committed.capacity (run : Committed base prior live) :
    prior.length ≤ base.rows.size := by
  have distinct : prior.Nodup := by
    induction run with
    | start => exact List.nodup_nil
    | append prev paid ih =>
      have fresh := (commit prev ((fresh_iff prev.recover).mpr ⟨_, paid⟩)).1
      refine List.nodup_append.mpr ⟨ih, by simp, ?_⟩
      intro i mem j only eq
      exact fresh ((eq.trans (List.mem_singleton.mp only)) ▸ mem)
  have sub : prior ⊆ List.range base.rows.size := by
    intro i mem
    obtain ⟨_, row, _⟩ := (restore_spec run.recover).2.2 i mem
    exact List.mem_range.mpr (Array.getElem?_eq_some_iff.mp row).choose
  simpa only [List.length_range] using distinct.length_le_of_subset sub

/-- The instruction contains its exact index at offset six. -/
private theorem record_read {i : Nat} {q : Payment} (row : base.rows[i]? = some q)
    (given : instruction i q = some ws) (tail : List UInt64) :
    readRecord base (ws ++ tail) = some (i, tail) := by
  obtain ⟨width, idx⟩ := instruction_shape given
  obtain ⟨j, h, eq⟩ := Option.map_eq_some_iff.mp idx
  subst i
  simp only [readRecord, List.take_left' width, List.drop_left' width, h, bind,
    Option.bind_some, row, given, beq_self_eq_true]
  rfl

private theorem record_split {i : Nat} {tail : List UInt64}
    (ok : readRecord base ws = some (i, tail)) :
    ∃ q, base.rows[i]? = some q ∧ instruction i q = some (ws.take 36) ∧
      ws.take 36 ++ tail = ws := by
  unfold readRecord at ok
  obtain ⟨j, _, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨q, row, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨words, enc, ok⟩ := Option.bind_eq_some_iff.mp ok
  by_cases same : ws.take 36 = words
  · subst words
    simp [guard] at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact ⟨q, row, enc, List.take_append_drop _ _⟩
  · simp [guard, same, failure] at ok

open Circuit384.Wire (many)

/-- Every consumed record can be read again with an arbitrary suffix.
This also gives the exact number of rows in the old stream. -/
private theorem stream_append (n : Nat) {head suffix : List UInt64} {i : Nat}
    (before : many (readRecord base) n head = some (prior, []))
    (last : readRecord base suffix = some (i, [])) :
    prior.length = n ∧
    many (readRecord base) (n+1) (head ++ suffix) = some (prior ++ [i], []) := by
  induction n generalizing head prior with
  | zero =>
    simp only [many, Option.some.injEq, Prod.mk.injEq] at before
    obtain ⟨rfl, rfl⟩ := before
    simp [many, last]
  | succ k ih =>
    rw [many] at before
    obtain ⟨⟨j, tail⟩, first, more⟩ := Option.bind_eq_some_iff.mp before
    obtain ⟨⟨is, rest⟩, others, eq⟩ := Option.bind_eq_some_iff.mp more
    change some (j :: is, rest) = some (prior, []) at eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    obtain ⟨len, read⟩ := ih others
    obtain ⟨q, row, enc, split⟩ := record_split first
    have one : readRecord base (head ++ suffix) = some (j, tail ++ suffix) := by
      rw [← split, List.append_assoc]
      exact record_read row enc _
    rw [List.length_cons, len, many]
    simp only [one, bind, Option.bind_some, read]
    exact ⟨trivial, rfl⟩

private theorem positions_append {i : Nat} {q : Payment}
    (recorded : positions base log = some prior)
    (row : base.rows[i]? = some q) (given : instruction i q = some ws)
    (run : Committed base (prior ++ [i]) live) :
    positions base (log ++ (wordsLE ws).toByteArray) = some (prior ++ [i]) := by
  unfold positions at *
  obtain ⟨head, bytes, accepted⟩ := Option.bind_eq_some_iff.mp recorded
  split at accepted <;> try contradiction
  rename_i fit
  obtain ⟨⟨is, rest⟩, read, eq⟩ := Option.bind_eq_some_iff.mp accepted
  cases rest with
  | cons => contradiction
  | nil =>
    change some is = some prior at eq
    cases eq
    have last := record_read row given []
    rw [List.append_nil] at last
    obtain ⟨len, extended⟩ := stream_append _ read last
    have width := (instruction_shape given).1
    have room := run.capacity
    simp only [List.length_append, List.length_singleton] at room
    have count : (head ++ ws).length / 36 = head.length / 36 + 1 := by
      rw [List.length_append, width]; omega
    have full : (head ++ ws).length % 36 = 0 ∧ (head ++ ws).length / 36 ≤ base.rows.size := by
      rw [count, List.length_append, width]; omega
    simp only [decode_append bytes (WitnessFree.bytesToWordsLEArray_wordsLE ws),
      bind, Option.bind_some, ite_eq_left full]
    simp only [count, extended, Option.bind_some]
    rfl

/-- A successful wire decision returns exactly the private instruction
for the holder's payment, on either branch. -/
theorem receiveLog_iff (recorded : positions base log = some prior) :
    receiveLog base log w pin raw = some (flag, ws) ↔
      resumeClaim base prior w pin raw = some (flag, w.due) ∧
      instruction w.index w.due = some ws := by
  simp only [receiveLog, recorded, bind, Option.bind_some]
  constructor
  · intro ok
    obtain ⟨⟨fresh, q⟩, result, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨words, enc, eq⟩ := Option.bind_eq_some_iff.mp more
    change some (fresh, words) = some (flag, ws) at eq
    cases eq
    have paid := ((redeem_iff _ _ _ _ _ _).mp (original result).1).2
    obtain ⟨_, _, _, rfl⟩ := (collect_iff _ _ _ _).mp paid
    exact ⟨result, enc⟩
  · rintro ⟨result, enc⟩
    simp only [result, Option.bind_some, enc]
    rfl

/-- After arbitrary intervening payments, the same request for a
recorded index acknowledges the same instruction. Its tag is spent and
ordinary redemption fails on the recovered state. -/
theorem receiveLog_retry {later : ByteArray} {indices : List Nat}
    (recorded : positions base log = some prior)
    (ok : receiveLog base log w pin raw = some (flag, ws))
    (parsed : positions base later = some indices)
    (run : Committed base indices live) (mem : w.index ∈ indices) :
    live.market.ledger.spent w.due.dest.tag = true ∧
    redeem live w pin raw = none ∧
    receiveLog base later w pin raw = some (false, ws) ∧
    updateLog later (false, ws) = later := by
  obtain ⟨result, enc⟩ := (receiveLog_iff recorded).mp ok
  obtain ⟨proof, pay⟩ := (redeem_iff _ _ _ _ _ _).mp (original result).1
  have owned := ((collect_iff _ _ _ _).mp pay).1
  have spent := (recorded_tag run.recover mem owned.1).2
  refine ⟨spent, ?_, (receiveLog_iff parsed).mpr
    ⟨(ack_iff run.recover).mpr ⟨mem, owned, proof, rfl⟩, enc⟩, rfl⟩
  cases h : redeem live w pin raw with
  | none => rfl
  | some pair =>
    obtain ⟨u, q⟩ := pair
    have fresh := ((collect_iff _ _ _ _).mp ((redeem_iff _ _ _ _ _ _).mp h).2).2.1
    rw [spent] at fresh
    contradiction

/-- Commit the exact response returned by the receiver. The three
premises concern only the old log and this request. A new instruction
fits because every previously committed index is distinct. Recovery from
the resulting bytes gives the actual successor, even when the response
was already an acknowledgement. Retrying does not write or pay again. -/
theorem receiveLog_update (recorded : positions base log = some prior)
    (run : Committed base prior live)
    (ok : receiveLog base log w pin raw = some (flag, ws)) :
    let updated := updateLog log (flag, ws)
    let indices := if flag then prior ++ [w.index] else prior
    let successor := if flag then burn live w.due.dest.tag else live
    flag = decide (w.index ∉ prior) ∧
    instruction w.index w.due = some ws ∧ ws.length = 36 ∧
    updated.size = log.size + (if flag then 288 else 0) ∧
    redeem live w pin raw = (if flag then some (successor, w.due) else none) ∧
    positions base updated = some indices ∧
    Committed base indices successor ∧ restore base indices = some successor ∧
    successor.market.ledger.spent w.due.dest.tag = true ∧
    redeem successor w pin raw = none ∧
    receiveLog base updated w pin raw = some (false, ws) ∧
    updateLog updated (false, ws) = updated := by
  obtain ⟨result, enc⟩ := (receiveLog_iff recorded).mp ok
  obtain ⟨paid, fresh⟩ := original result
  have width := (instruction_shape enc).1
  refine ⟨fresh, enc, width, ?_⟩
  cases flag with
  | false =>
    have mem := ((ack_iff run.recover).mp result).1
    have ack := receiveLog_retry recorded ok recorded run mem
    exact ⟨rfl, ack.2.1, recorded, run, run.recover, ack⟩
  | true =>
    obtain ⟨t, payment⟩ := (fresh_iff run.recover).mp result
    obtain ⟨_, _, rfl, _⟩ :=
      (collect_iff _ _ _ _).mp ((redeem_iff _ _ _ _ _ _).mp payment).2
    have row := ((collect_iff _ _ _ _).mp ((redeem_iff _ _ _ _ _ _).mp paid).2).1.1
    have after := run.append payment
    have parsed := positions_append recorded row enc after
    refine ⟨?_, payment, parsed, after, after.recover,
      receiveLog_retry recorded ok parsed after (by simp)⟩
    simp only [updateLog_fresh, ByteArray.size_append, List.size_toByteArray, wordsLE_len, width]
    rfl

end Aurora.Protocol.CustodyAndSettlement.ChainSealed.Collection.Receipt.Journal
end
