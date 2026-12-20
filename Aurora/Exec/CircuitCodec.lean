module

public import Aurora.Exec.CircuitTranscript
public import Aurora.Exec.CircuitStageCodec
import all Aurora.Exec.AprofWords

/-!
# Circuit proof wire format

The public statement fixes the number of cubic rounds and every stage
dimension. The header carries the entire statement digest. The proof omits
the challenge tape, witness, opening masks and private intermediate tables.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false

public section
namespace Aurora.Exec.Circuit384

open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Proof.ProvableCircuit
open Aurora.Exec.Scaled (W Weights Payload limbs width remain grow fits_iff)
open Aurora.Exec.Scaled384 (Stage authentic verifySteps)

namespace Wire

@[expose] def magic : UInt64 := 0x325046525541

@[expose] def openingWords (o : Opening W) := tripleWords o.hats ++ limbs o.correction
@[expose] def responseWords (z : Response) :=
  limbs z.k0 ++ limbs z.k1 ++ limbs z.ra ++ limbs z.rb

@[expose] def proofWords (st : Digest384) (p : CircuitProof384) : Stream :=
  magic :: (CircuitFS.words st ++ CircuitFS.words p.root ++
    p.messages.flatMap tripleWords ++ openingWords p.opening ++ responseWords p.response ++
    p.stages.flatMap stageWords)

@[expose] def readTriple (xs : Stream) : Option (Words W × Stream) := do
  let (a,xs) ← readField xs
  let (b,xs) ← readField xs
  let (c,xs) ← readField xs
  return ((a,b,c),xs)

@[expose] def readOpening (xs : Stream) : Option (Opening W × Stream) := do
  let (v,xs) ← readTriple xs
  let (c,xs) ← readField xs
  return (⟨v,c⟩,xs)

@[expose] def readResponse (xs : Stream) : Option (Response × Stream) := do
  let (k0,xs) ← readField xs
  let (k1,xs) ← readField xs
  let (ra,xs) ← readField xs
  let (rb,xs) ← readField xs
  return (⟨k0,k1,ra,rb⟩,xs)

@[expose] def readProof (d m : Nat) (st : Digest384) (xs : Stream) :
    Option CircuitProof384 := do
  let tag :: xs := xs | none
  guard (tag = magic)
  let (digest,xs) ← readHash xs
  guard (digest = st)
  let (root,xs) ← readHash xs
  let (messages,xs) ← many readTriple d xs
  let (opening,xs) ← readOpening xs
  let (response,xs) ← readResponse xs
  let (stages,xs) ← readStages m m 2 xs
  guard xs.isEmpty
  return ⟨root,messages,opening,response,stages⟩

theorem triple_read (t : Words W) (xs : Stream) :
    readTriple (tripleWords t ++ xs) = some (t,xs) := rfl

theorem opening_read (o : Opening W) (xs : Stream) :
    readOpening (openingWords o ++ xs) = some (o,xs) := rfl

theorem response_read (z : Response) (xs : Stream) :
    readResponse (responseWords z ++ xs) = some (z,xs) := rfl

theorem read_proof (d m : Nat) (st : Digest384) (p : CircuitProof384)
    (msgs : p.messages.length = d)
    (stages : readStages m m 2 (p.stages.flatMap stageWords) = some (p.stages,[])) :
    readProof d m st (proofWords st p) = some p := by
  have msg := many_read readTriple tripleWords p.messages (fun t _ => triple_read t)
  rw [msgs] at msg
  simp only [readProof, proofWords, List.append_assoc, guard, ↓reduceIte,
    readHash_words, msg, opening_read, response_read, stages, List.isEmpty_nil,
    Option.bind_eq_bind, Option.bind_some]
  rfl

/-- A public circuit has at most 12 cubic rounds and at most four WHIR stages.
There are 37 more words for the magic, both digests, blinded opening and
response. 37 + 12 × 9 + 4 × 614 = 2601 words. -/
theorem proof_bound (st : Digest384) (p : CircuitProof384)
    (msgs : p.messages.length ≤ 12)
    (stages : (p.stages.flatMap stageWords).length ≤ 614*4) :
    (proofWords st p).length ≤ 2601 := by
  rw [proofWords, List.length_cons, List.length_append, List.length_append,
    List.length_append, List.length_append, List.length_append,
    flat_size tripleWords 9 p.messages (fun _ _ => rfl)]
  exact Nat.succ_le_succ (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.le_refl 12) (Nat.mul_le_mul_left 9 msgs)) (Nat.le_refl 12)) (Nat.le_refl 12)) stages)

theorem wrong_digest (d m : Nat) (st st' : Digest384) (p : CircuitProof384) (h : st ≠ st') :
    readProof d m st' (proofWords st p) = none := by
  simp only [readProof, proofWords, List.append_assoc, guard, readHash_words, h, ↓reduceIte,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  rfl

theorem read_proof_trailing (d m : Nat) (st : Digest384) (p : CircuitProof384)
    (msgs : p.messages.length = d) (w : UInt64) (xs : Stream)
    (stages : readStages m m 2 (p.stages.flatMap stageWords ++ w::xs) = some (p.stages,w::xs)) :
    readProof d m st (proofWords st p ++ w::xs) = none := by
  have msg := many_read readTriple tripleWords p.messages (fun t _ => triple_read t)
  rw [msgs] at msg
  simp only [readProof, proofWords, List.cons_append, List.append_assoc, guard, ↓reduceIte,
    readHash_words, msg, opening_read, response_read, stages, List.isEmpty_cons,
    Bool.false_eq_true, Option.bind_eq_bind, Option.bind_some]
  rfl

/-- Reading the complete words in the suffix cannot disturb earlier words.
The result of reading them is kept in the accumulator as the decoder moves
from high indices to low indices. -/
private theorem prefix_words (raw : ByteArray) (xs : Stream) (suffix : List UInt8)
    (written : raw.data.toList = wordsLE xs ++ suffix) (k : Nat)
    (fit : (xs.length+k) * 8 ≤ raw.size) (acc : Stream) :
    ∃ rest, WitnessFree.readWordLoop raw (xs.length+k) fit acc = xs ++ (rest ++ acc) := by
  induction k generalizing acc with
  | zero => exact ⟨[],WitnessFree.wordLoop_correct raw xs acc suffix fit written⟩
  | succ k ih =>
    change ∃ rest, WitnessFree.readWordLoop raw ((xs.length+k)+1) fit acc = xs ++ (rest ++ acc)
    rw [WitnessFree.readWordLoop]
    have ok : (xs.length + k) * 8 + 8 ≤ raw.size := (Nat.succ_mul _ _) ▸ fit
    obtain ⟨rest,eq⟩ := ih (Nat.le_trans (Nat.le_add_right _ 8) ok)
      (loadWordLE raw ((xs.length+k)*8) ok :: acc)
    refine ⟨rest ++ [loadWordLE raw ((xs.length+k)*8) ok],?_⟩
    rw [List.append_assoc rest,List.singleton_append]
    exact eq

private theorem aligned_suffix (xs : Stream) (suffix : ByteArray) (pos : 0 < suffix.size)
    (aligned : ((wordsLE xs).toByteArray ++ suffix).size % 8 = 0) :
    ∃ w ys, WitnessFree.bytesToWordsLEArray ((wordsLE xs).toByteArray ++ suffix) =
      some (xs ++ w::ys) := by
  let raw := (wordsLE xs).toByteArray ++ suffix
  have written : raw.data.toList = wordsLE xs ++ suffix.data.toList := by
    simp only [raw, ByteArray.data_append, Array.toList_append, List.data_toByteArray]
  have lt : xs.length * 8 < raw.size := by
    rw [show raw = _ from rfl, ByteArray.size_append, List.size_toByteArray, wordsLE_len]
    exact Nat.lt_add_of_pos_right pos
  have h : xs.length < raw.size / 8 := by
    rcases Nat.lt_or_ge xs.length (raw.size / 8) with hit | le
    · exact hit
    · have bad := Nat.mul_le_mul_right 8 le
      rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero aligned)] at bad
      exact False.elim (Nat.not_lt.mpr bad lt)
  have loop (n : Nat) (fit : n * 8 ≤ raw.size) (h : xs.length < n) :
      ∃ w ys, WitnessFree.readWordLoop raw n fit [] = xs ++ w::ys := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [WitnessFree.readWordLoop]
    have ok : (xs.length+k) * 8 + 8 ≤ raw.size := (Nat.succ_mul _ _) ▸ fit
    obtain ⟨rest,eq⟩ := prefix_words raw xs _ written k (Nat.le_trans (Nat.le_add_right _ 8) ok)
      [loadWordLE raw ((xs.length+k)*8) ok]
    rw [eq]
    cases rest with
    | nil => exact ⟨_,_,rfl⟩
    | cons x xs => exact ⟨_,_,rfl⟩
  obtain ⟨w,ys,hw⟩ := loop _ (Nat.div_mul_le_self _ _) h
  rw [WitnessFree.bytesToWordsLEArray,ite_eq_left aligned]
  exact ⟨w,ys,congrArg some hw⟩

end Wire

@[expose] def encodeCircuit384 (s : CircuitDynamicStatement) (p : CircuitProof384) : ByteArray :=
  (wordsLE (Wire.proofWords s.digest p)).toByteArray

/-- Refuse overlong or misaligned input before any variable-size read. -/
@[expose] def decodeCircuit384 (s : CircuitDynamicStatement) (raw : ByteArray) :
    Option CircuitProof384 :=
  if raw.size < aproofMaxBytes ∧ s.circuit.depth ≤ 12 ∧ s.depth ≤ 14 then
    (WitnessFree.bytesToWordsLEArray raw).bind (Wire.readProof s.circuit.depth s.depth s.digest)
  else none

/-- Successful WHIR authentication and the public statement supply every
shape and size premise. In particular no bound on sender-supplied path
lengths, indices or auxiliary siblings needs to be assumed. -/
theorem encodeCircuit384_size (s : CircuitDynamicStatement) (p : CircuitProof384)
    {seed : Digest384} {ws : Weights} {v : W}
    (ok : s.admitted = true) (msgs : p.messages.length = s.circuit.depth)
    (checks : verifySteps s.depth s.depth 2 4 seed ws v [gf192One] p.root p.stages = true) :
    (encodeCircuit384 s p).size ≤ 20808 := by
  obtain ⟨d,pos,m⟩ := s.bounds ok
  have stage := Wire.read_stages _ _ _ 4 _ _ _ _ _ pos
    (Nat.le_trans m (by decide)) (Nat.add_le_add_right m 2) checks
  rw [encodeCircuit384, List.size_toByteArray, wordsLE_len]
  exact Nat.mul_le_mul_right 8
    (Wire.proof_bound _ p (Nat.le_trans (Nat.le_of_eq msgs) d) stage.2)

theorem decodeCircuit384_encodeCircuit384 (s : CircuitDynamicStatement) (p : CircuitProof384)
    {seed : Digest384} {ws : Weights} {v : W}
    (ok : s.admitted = true) (msgs : p.messages.length = s.circuit.depth)
    (checks : verifySteps s.depth s.depth 2 4 seed ws v [gf192One] p.root p.stages = true) :
    decodeCircuit384 s (encodeCircuit384 s p) = some p := by
  obtain ⟨d,pos,m⟩ := s.bounds ok
  have stage := Wire.read_stages _ _ _ 4 _ _ _ _ _ pos
    (Nat.le_trans m (by decide)) (Nat.add_le_add_right m 2) checks
  have cap : (encodeCircuit384 s p).size < aproofMaxBytes :=
    Nat.lt_of_le_of_lt (encodeCircuit384_size s p ok msgs checks) (by decide)
  rw [decodeCircuit384, ite_eq_left (And.intro cap (And.intro d m)),
    encodeCircuit384, WitnessFree.bytesToWordsLEArray_wordsLE, Option.bind_some]
  exact Wire.read_proof _ _ _ p msgs stage.1

/-- An incorrect statement digest is rejected before reading any stage.
No injectivity assumption about the digest is used. -/
theorem decodeCircuit384_wrong_digest (s t : CircuitDynamicStatement) (p : CircuitProof384)
    (different : s.digest ≠ t.digest) :
    decodeCircuit384 t (encodeCircuit384 s p) = none := by
  unfold decodeCircuit384
  split
  · rw [encodeCircuit384, WitnessFree.bytesToWordsLEArray_wordsLE,Option.bind_some]
    exact Wire.wrong_digest _ _ _ _ p different
  · rfl

theorem decodeCircuit384_misaligned (s : CircuitDynamicStatement) (raw : ByteArray)
    (bad : raw.size % 8 ≠ 0) : decodeCircuit384 s raw = none := by
  rw [decodeCircuit384, WitnessFree.bytesToWordsLEArray_none raw |>.mpr bad]
  exact ite_self _

theorem decodeCircuit384_oversize (s : CircuitDynamicStatement) (raw : ByteArray)
    (big : aproofMaxBytes ≤ raw.size) : decodeCircuit384 s raw = none := by
  exact ite_eq_right (fun h => Nat.not_lt.mpr big h.1)

/-- The statement fixes the end of each accepted opening. Any nonempty byte
suffix is rejected, including whole digests and partial trailing words. -/
theorem decodeCircuit384_trailing (s : CircuitDynamicStatement) (p : CircuitProof384)
    {seed : Digest384} {ws : Weights} {v : W}
    (ok : s.admitted = true) (msgs : p.messages.length = s.circuit.depth)
    (checks : verifySteps s.depth s.depth 2 4 seed ws v [gf192One] p.root p.stages = true)
    (suffix : ByteArray) (pos : 0 < suffix.size) :
    decodeCircuit384 s (encodeCircuit384 s p ++ suffix) = none := by
  let raw := encodeCircuit384 s p ++ suffix
  cases Decidable.em (raw.size % 8 = 0) with
  | inr bad => exact decodeCircuit384_misaligned _ _ bad
  | inl aligned =>
    obtain ⟨w,ys,r⟩ := Wire.aligned_suffix (Wire.proofWords s.digest p) suffix pos aligned
    obtain ⟨_,nonzero,m⟩ := s.bounds ok
    have h := Wire.read_stages_append _ _ _ 4 _ _ _ _ _ nonzero
      (Nat.le_trans m (by decide)) (Nat.add_le_add_right m 2) checks (w::ys)
    unfold decodeCircuit384
    split
    · rw [encodeCircuit384,r,Option.bind_some]
      exact Wire.read_proof_trailing _ _ _ _ msgs _ _ h.1
    · rfl

end Aurora.Exec.Circuit384
end
