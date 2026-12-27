module
/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.KeccakGkr384.Binding
public import Aurora.Exec.KeccakGkr384.Codec

/-!
# A single byte frame for the Keccak and circuit proofs

The proof starts with the common root and both public matrices, in output
then input order. All three extents follow from the batch exponent and the
total byte length. The entire suffix goes to the circuit verifier.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
public section
namespace Aurora.Exec.KeccakGkr384

open Aurora.Prelude Aurora.Exec.FieldsSoA
open Aurora.Exec.Scaled (W limbs)
open Aurora.Exec.Circuit384.Wire (Stream readHash readField many many_read flat_size
  readHash_words readField_limbs)

structure Envelope where
  root : Digest384
  output : PlaneBatch
  input : PlaneBatch
  gkr : ByteArray
  circuit : ByteArray

namespace PlaneBatch

/-- Match the total limb accessor on indices outside the encoded rectangle. -/
@[expose] def position (i : Nat) : Nat := if i < 192 then i else 128 + i%64

theorem position_lt (i : Nat) : position i < 192 := by
  unfold position
  split <;> omega

@[expose] def normalize (f : PlaneBatch) : PlaneBatch := fun k i => f k (position i)

theorem normalize_eq (f : PlaneBatch) (k : Fin 17) (i : Nat) (hi : i < 192) :
    normalize f k i = f k i := by rw [normalize, position, ite_eq_left hi]

private theorem cellBit_position (x : W) (i : Nat) : cellBit x (position i) = cellBit x i := by
  rw [position]
  split
  · rfl
  · rw [cellBit, cellBit, show (128+i%64)/64 = 2 by omega,
      show (128+i%64)%64 = i%64 by omega, limb, limb]
    simp only [ite_eq_right (show i/64 ≠ 0 by omega), ite_eq_right (show i/64 ≠ 1 by omega)]
    rfl

private theorem planes_position (xs : List (W × W)) (i : Nat) :
    planes xs (position i) = planes xs i := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    obtain ⟨a,b⟩ := z
    rw [planes, planes, cellBit_position, ih]

theorem normalize_honestPlanes (start : Nat) (weights : List W) (priv : Array W) :
    normalize (honestPlanes start weights priv) = honestPlanes start weights priv := by
  funext k i
  exact planes_position (wireCells (slotPorts start weights k) priv) i

theorem values_normalize (f : PlaneBatch) : bindingValues (normalize f) = bindingValues f := by
  unfold bindingValues
  apply congrArg List.ofFn
  funext j
  exact normalize_eq f _ _ (Nat.mod_lt _ (by decide))

end PlaneBatch

namespace EnvelopeHeader

@[expose] def bytes : Nat := 48 + 2*17*192*24

@[expose] def words (root : Digest384) (output input : PlaneBatch) : Stream :=
  CircuitFS.words root ++ ((bindingValues output).flatMap limbs ++
    (bindingValues input).flatMap limbs)

@[expose] def write (root : Digest384) (output input : PlaneBatch) : ByteArray :=
  (wordsLE (words root output input)).toByteArray

theorem write_size (root : Digest384) (output input : PlaneBatch) :
    (write root output input).size = bytes := by
  rw [write, List.size_toByteArray, wordsLE_len, words, List.length_append, List.length_append,
    flat_size limbs 3 (bindingValues output) (fun _ _ => rfl),
    flat_size limbs 3 (bindingValues input) (fun _ _ => rfl), bindingValues_length,
    bindingValues_length, show (CircuitFS.words root).length = 6 by rfl, bytes]
  <;> decide

@[noinline, expose] def matrix (data : Array W) (k : Fin 17) (i : Nat) : W :=
  data.getD (k.val*192 + PlaneBatch.position i) gf192Zero

theorem matrix_values (f : PlaneBatch) : matrix (bindingValues f).toArray = PlaneBatch.normalize f := by
  funext k i
  let j := PlaneBatch.position i
  have hj : j < 192 := PlaneBatch.position_lt i
  have hk : k.val*192 + j < 17*192 := by omega
  have ok : k.val*192 + PlaneBatch.position i < (bindingValues f).length := by
    rw [bindingValues_length]
    exact hk
  simp only [matrix, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    List.getElem?_eq_getElem ok, Option.getD_some]
  simp only [bindingValues, List.getElem_ofFn, PlaneBatch.normalize]
  have h₁ : (k.val*192 + j)/192 = k.val := by omega
  have h₂ : (k.val*192 + j)%192 = j := by omega
  simp only [j] at h₁ h₂
  simp only [h₁,h₂]

@[expose] def readWords (xs : Stream) : Option (Digest384 × PlaneBatch × PlaneBatch) := do
  let (root,xs) ← readHash xs
  let (output,xs) ← many readField (17*192) xs
  let (input,xs) ← many readField (17*192) xs
  guard xs.isEmpty
  return (root,matrix output.toArray,matrix input.toArray)

private theorem read_matrix (f : PlaneBatch) (xs : Stream) :
    many readField (17*192) ((bindingValues f).flatMap limbs ++ xs) =
      some (bindingValues f,xs) := by
  have h := many_read readField limbs (bindingValues f) (fun x _ => readField_limbs x) xs
  rw [bindingValues_length] at h
  exact h

theorem read_write (root : Digest384) (output input : PlaneBatch) :
    (WitnessFree.bytesToWordsLEArray (write root output input)).bind readWords =
      some (root,PlaneBatch.normalize output,PlaneBatch.normalize input) := by
  have last := read_matrix input []
  rw [List.append_nil] at last
  simp only [write, WitnessFree.bytesToWordsLEArray_wordsLE, readWords, words,
    readHash_words, read_matrix, last, Option.bind_eq_bind, Option.bind_some, guard,
    List.isEmpty_nil, ↓reduceIte, matrix_values]
  rfl

theorem write_normalize (root : Digest384) (output input : PlaneBatch) :
    write root (PlaneBatch.normalize output) (PlaneBatch.normalize input) =
      write root output input := by
  rw [write, words, PlaneBatch.values_normalize, PlaneBatch.values_normalize]
  rfl

end EnvelopeHeader

open EnvelopeHeader (bytes write)

@[expose] def encodeEnvelope (e : Envelope) : ByteArray :=
  write e.root e.output e.input ++ (e.gkr ++ e.circuit)

theorem encodeEnvelope_size (e : Envelope) :
    (encodeEnvelope e).size = 156720 + e.gkr.size + e.circuit.size := by
  rw [encodeEnvelope, ByteArray.size_append, ByteArray.size_append, EnvelopeHeader.write_size,
    ← Nat.add_assoc]
  rfl

/-- Preserve the GKR proof and the circuit suffix as opaque byte strings.
The header is accepted only if its decoded fields re-encode exactly. -/
@[expose] def decodeEnvelope (p : Nat) (raw : ByteArray) : Option Envelope :=
  if bytes + proofBytes p ≤ raw.size then
    let header := raw.extract 0 bytes
    match (WitnessFree.bytesToWordsLEArray header).bind EnvelopeHeader.readWords with
    | some (root,output,input) =>
      if write root output input = header then
        let rest := raw.extract bytes raw.size
        some ⟨root,output,input,rest.extract 0 (proofBytes p),rest.extract (proofBytes p) rest.size⟩
      else none
    | none => none
  else none

theorem decodeEnvelope_encodeEnvelope (p : Nat) (e : Envelope) (h : e.gkr.size = proofBytes p) :
    decodeEnvelope p (encodeEnvelope e) = some {e with
      output := PlaneBatch.normalize e.output, input := PlaneBatch.normalize e.input} := by
  have fit : bytes + proofBytes p ≤ (encodeEnvelope e).size := by
    rw [encodeEnvelope_size, h]
    exact Nat.le_add_right _ _
  have sz := EnvelopeHeader.write_size e.root e.output e.input
  have left : (encodeEnvelope e).extract 0 bytes = write e.root e.output e.input :=
    ByteArray.extract_append_eq_left sz.symm
  have right : (encodeEnvelope e).extract bytes (encodeEnvelope e).size = e.gkr ++ e.circuit :=
    ByteArray.extract_append_eq_right sz.symm ByteArray.size_append
  rw [decodeEnvelope, ite_eq_left fit]
  simp only [left, right, EnvelopeHeader.read_write, EnvelopeHeader.write_normalize, ↓reduceIte,
    ByteArray.extract_append_eq_left h.symm, ByteArray.extract_append_eq_right h.symm
      ByteArray.size_append]

theorem decodeEnvelope_spec {p : Nat} {raw : ByteArray} {e : Envelope}
    (h : decodeEnvelope p raw = some e) :
    e.gkr.size = proofBytes p ∧ encodeEnvelope e = raw := by
  unfold decodeEnvelope at h
  split at h
  · rename_i fit
    dsimp only at h
    split at h
    · rename_i root output input read
      split at h
      · rename_i eq
        cases h
        let rest := raw.extract bytes raw.size
        have enough : proofBytes p ≤ rest.size := by
          rw [show rest = raw.extract bytes raw.size from rfl, ByteArray.size_extract, Nat.min_self]
          omega
        constructor
        · exact (ByteArray.size_extract.trans (by rw [Nat.min_eq_left enough, Nat.sub_zero]))
        · change write root output input ++
            (rest.extract 0 (proofBytes p) ++ rest.extract (proofBytes p) rest.size) = raw
          rw [eq, ← ByteArray.extract_eq_extract_append_extract _ (Nat.zero_le _) enough,
            ByteArray.extract_zero_size]
          unfold rest
          rw [← ByteArray.extract_eq_extract_append_extract _ (Nat.zero_le _)
            (Nat.le_trans (Nat.le_add_right _ _) fit), ByteArray.extract_zero_size]
      · cases h
    · cases h
  · cases h

/-! Even when the public exponents differ, the two GKR readers start
at the same byte and must read the same thirteen header words. -/

open WitnessFree (readWordLoop bytesToWordsLEArray)

private theorem loop_acc (raw : ByteArray) (n : Nat) (fit : n*8 ≤ raw.size) :
    (readWordLoop raw n fit []).length = n ∧
    ∀ acc, readWordLoop raw n fit acc = readWordLoop raw n fit [] ++ acc := by
  induction n with
  | zero => exact ⟨rfl,fun _ => rfl⟩
  | succ n ih =>
    have short : n*8 ≤ raw.size := by omega
    obtain ⟨len,app⟩ := ih short
    constructor
    · rw [readWordLoop, app, List.length_append, len]
      rfl
    · intro acc
      rw [readWordLoop, readWordLoop, app, app [loadWordLE raw (n*8) (by omega)],
        List.append_assoc, List.singleton_append]

private theorem loop_take (raw : ByteArray) (m n : Nat) (fit : n*8 ≤ raw.size) (le : m ≤ n)
    (acc : Stream) :
    (readWordLoop raw n fit acc).take m =
      readWordLoop raw m (Nat.le_trans (Nat.mul_le_mul_right _ le) fit) [] := by
  induction n generalizing acc with
  | zero =>
    obtain rfl : m = 0 := by omega
    rfl
  | succ n ih =>
    by_cases short : m ≤ n
    · rw [readWordLoop]
      exact ih _ short _
    · obtain rfl : m = n+1 := by omega
      rw [(loop_acc raw _ fit).2 acc]
      exact List.take_left' (loop_acc raw _ fit).1

private theorem loop_extract (raw : ByteArray) (stop n : Nat)
    (fit : n*8 ≤ (raw.extract 0 stop).size) (bound : n*8 ≤ raw.size) (acc : Stream) :
    readWordLoop (raw.extract 0 stop) n fit acc = readWordLoop raw n bound acc := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    rw [readWordLoop, readWordLoop]
    simp only [loadWordLE, ByteArray.getElem_extract, Nat.zero_add]
    exact ih _ _ _

private theorem read_prefix (raw : ByteArray) (xs : Stream)
    (eq : bytesToWordsLEArray raw = some xs) (fit : 104 ≤ raw.size) :
    bytesToWordsLEArray (raw.extract 0 104) = some (xs.take 13) := by
  have sz : (raw.extract 0 104).size = 104 := by
    rw [ByteArray.size_extract, Nat.min_eq_left fit, Nat.sub_zero]
  have le : 13 ≤ raw.size / 8 := by omega
  unfold bytesToWordsLEArray at eq
  split at eq
  · cases eq
    rw [bytesToWordsLEArray, ite_eq_left (by rw [sz]), loop_take _ _ _ _ le]
    congr 1
    have reduce (n : Nat) (h : n*8 ≤ (raw.extract 0 104).size) (e : n = 13) :
        readWordLoop (raw.extract 0 104) n h [] = readWordLoop raw 13 fit [] := by
      subst n
      exact loop_extract ..
    exact reduce _ _ (by rw [sz])
  · cases eq

private theorem read_hash_exact (xs ys : Stream) (h : Digest384)
    (ok : readHash xs = some (h,ys)) : xs = CircuitFS.words h ++ ys := by
  unfold readHash at ok
  split at ok
  · cases ok
    rfl
  · cases ok

private theorem header_take {xs ys : Stream} {st root : Digest384}
    (ok : Codec.readHeader xs = some (st,root,ys)) :
    Codec.readHeader (xs.take 13) = some (st,root,[]) := by
  cases xs with
  | nil => cases ok
  | cons tag xs =>
    simp only [Codec.readHeader, guard, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Prod.exists, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at ok
    obtain ⟨_,ht,a,t,ha,b,u,hb,rfl,rfl,rfl⟩ := ok
    split at ht
    · rename_i tagEq
      subst tag
      rw [read_hash_exact _ _ _ ha, read_hash_exact _ _ _ hb]
      rfl
    · cases ht

private theorem proof_header {p : Nat} {st root : Digest384} {raw : ByteArray} {π : Proof}
    (ok : decodeProof p st root raw = some π) :
    (bytesToWordsLEArray (raw.extract 0 104)).bind Codec.readHeader = some (st,root,[]) := by
  obtain ⟨len,_,xs,head,_⟩ := decodeProof_spec ok
  obtain ⟨ws,read,ok⟩ := Option.bind_eq_some_iff.mp head
  rw [read_prefix _ _ read (by rw [len]; unfold proofBytes; omega), Option.bind_some]
  exact header_take ok

private theorem common_header {p : Nat} {raw : ByteArray} {e : Envelope}
    (ok : decodeEnvelope p raw = some e) :
    raw.extract bytes (bytes+104) = e.gkr.extract 0 104 := by
  obtain ⟨len,eq⟩ := decodeEnvelope_spec ok
  have fit : 104 ≤ e.gkr.size := by rw [len]; unfold proofBytes; omega
  rw [← eq, encodeEnvelope]
  have cut := ByteArray.extract_append_size_add' (b := e.gkr ++ e.circuit)
    (i := 0) (j := 104) (EnvelopeHeader.write_size e.root e.output e.input).symm
  rw [Nat.add_zero] at cut
  rw [cut, ByteArray.extract_append, Nat.zero_sub, Nat.sub_eq_zero_of_le fit,
    ByteArray.extract_same, ByteArray.append_empty]

theorem decodeEnvelope_unique {p q : Nat} {raw : ByteArray} {e d : Envelope}
    {st st' : Digest384} {π π' : Proof}
    (a : decodeEnvelope p raw = some e) (b : decodeEnvelope q raw = some d)
    (u : decodeProof p st e.root e.gkr = some π) (v : decodeProof q st' d.root d.gkr = some π') :
    st = st' ∧ e.root = d.root := by
  have x := proof_header u
  have y := proof_header v
  rw [← common_header a, common_header b] at x
  obtain ⟨eq,eq',_⟩ := Prod.mk.inj (Option.some.inj (x.symm.trans y)) |>.imp_right Prod.mk.inj
  exact ⟨eq,eq'⟩

end Aurora.Exec.KeccakGkr384
end
