module

public import Aurora.Exec.CircuitDynamic
public import Aurora.Exec.CircuitCodec

import Aurora.Exec.AprofWords

set_option autoImplicit false
set_option backward.match.sparseCases false
public section

namespace Aurora.Exec.Circuit384
open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.KeccakDuplexMerkle
open Aurora.Exec.Scaled (W Tab limbs)
open Aurora.Proof.ProvableCircuit

/-- Proof bytes never choose a program, a mode or the verifier's challenge tape. -/
@[expose] def verifyCircuitBytes384 (s : CircuitDynamicStatement) (raw : ByteArray) : Bool :=
  match decodeCircuit384 s raw with
  | none => false
  | some p => verifyCircuitDynamic384 s p

/-- The header check and the transcript start use the same statement
digest. Preserve the reader's size checks ahead of all statement hashing. -/
@[expose] def verifyCircuitBytesShared (s : CircuitDynamicStatement) (raw : ByteArray) : Bool :=
  if raw.size < circuitProofMaxBytes ∧ s.circuit.depth ≤ 21 ∧ s.depth ≤ 22 then
    match WitnessFree.bytesToWordsLEArray raw with
    | none => false
    | some xs =>
      let digest := s.digest
      match Wire.readProof s.queries s.circuit.depth s.depth digest xs with
      | none => false
      | some p =>
        s.admitted && decide (p.messages.length = s.circuit.depth) &&
          let init := CircuitFS.step digest 0x524F4F54 (CircuitFS.words p.root)
          let log := replayRounds init p.messages
          checkAt s p.root (separation s.circuit.depth init) log.1 log.2
            p.opening p.response p.maskEval p.stages
  else false

@[csimp] theorem verifyCircuitBytes384_csimp : @verifyCircuitBytes384 = @verifyCircuitBytesShared := by
  funext s raw
  unfold verifyCircuitBytes384 decodeCircuit384 verifyCircuitBytesShared
  by_cases h : raw.size < circuitProofMaxBytes ∧ s.circuit.depth ≤ 21 ∧ s.depth ≤ 22
  · rw [ite_eq_left h, ite_eq_left h]
    cases WitnessFree.bytesToWordsLEArray raw with
    | none => rfl
    | some xs =>
      dsimp only [Option.bind_some]
      cases Wire.readProof s.queries s.circuit.depth s.depth s.digest xs <;> rfl
  · rw [ite_eq_right h, ite_eq_right h] <;> rfl

theorem verifyCircuitBytes384_iff (s : CircuitDynamicStatement) (raw : ByteArray) :
    verifyCircuitBytes384 s raw = true ↔ ∃ p, decodeCircuit384 s raw = some p ∧
      verifyCircuitDynamic384 s p = true := by
  cases hd : decodeCircuit384 s raw <;> simp only [verifyCircuitBytes384, hd,
    reduceCtorEq, false_and, exists_false, Option.some.injEq, exists_eq_left']

/-- The decoder reconstitutes the exact object accepted by the typed
receiver. The encoded size bound is derived from the accepted frontier, at
the statement's own query budget (`≤ 1,920,392` bytes on the shipped 256-query
profile, `≤ 33,416` bytes on the four-query test profile). -/
theorem circuit_wire_complete (s : CircuitDynamicStatement) (w : CircuitDynamicWitness)
    (valid : ValidCircuitWitness s w = true) :
    ∃ p, proveCircuitDynamic384 s w = some p ∧ p.root = commitCircuit384 s w ∧
      (encodeCircuit384 s p).size ≤ Wire.circuitProofBytes s.queries ∧
      decodeCircuit384 s (encodeCircuit384 s p) = some p ∧
      verifyCircuitBytes384 s (encodeCircuit384 s p) = true := by
  obtain ⟨p,h,root,ok⟩ := proveCircuitDynamic384_complete s w valid
  obtain ⟨adm,len,paths,_⟩ := verifyCircuitDynamic384_opening s p ok
  have read := decodeCircuit384_encodeCircuit384 s p adm len paths
  exact ⟨p,h,root,encodeCircuit384_size s p adm len paths,read,
    (verifyCircuitBytes384_iff _ _).mpr ⟨p,read,ok⟩⟩

/-- Public executable byte prover contract. The relation is checked before
materializing the private table and does not depend on the salt or the oracle root. -/
@[expose] def proveCircuitBytes384 (s : CircuitDynamicStatement) (w : CircuitDynamicWitness) :
    Option ByteArray :=
  (proveCircuitDynamic384 s w).map (encodeCircuit384 s)

/-- The sender succeeds exactly for admissible, satisfying wire assignments.
The proof certified here is the byte array consumed by the command-line tool. -/
theorem proveCircuitBytes384_iff (s : CircuitDynamicStatement) (w : CircuitDynamicWitness) :
    ValidCircuitWitness s w = true ↔ ∃ raw, proveCircuitBytes384 s w = some raw ∧
      raw.size ≤ Wire.circuitProofBytes s.queries ∧ verifyCircuitBytes384 s raw = true ∧
      ∃ p, decodeCircuit384 s raw = some p ∧ p.root = commitCircuit384 s w := by
  constructor
  · intro hv
    obtain ⟨p,h,root,cap,decoded,ok⟩ := circuit_wire_complete s w hv
    exact ⟨_,by rw [proveCircuitBytes384,h,Option.map_some],cap,ok,p,decoded,root⟩
  · rintro ⟨_,hp,_⟩
    unfold proveCircuitBytes384 proveCircuitDynamic384 at hp
    split at hp
    · assumption
    · contradiction

/-- Both accepted equations come from the same transcript. Each authenticated
row belongs to a query derived after the stage root and out-of-domain answer. -/
theorem circuit_wire_opening (s : CircuitDynamicStatement) (raw : ByteArray)
    (ok : verifyCircuitBytes384 s raw = true) :
    raw.size < circuitProofMaxBytes ∧ ∃ p, decodeCircuit384 s raw = some p ∧
      let init := beginProof s p.root
      let τ := separation s.circuit.depth init
      let log := replayRounds init p.messages
      let l := terminal s τ log.1 (log.2.map Prod.snd) p.opening p.response
      let ms := maskBatchSeed log.1 p.opening p.response p.maskEval
      let γ := Scaled384.outside ms
      s.admitted = true ∧ p.messages.length = s.circuit.depth ∧
      replay gf192RingModel gf192Zero log.2 =
        readSeal gf192RingModel (eqAt gf192RingModel τ (atPoint gf192RingModel log.2)) p.opening ∧
      Scaled384.StageTrace s.queries s.depth 2 ms
        l.terms (maskedTarget l.offset γ p.maskEval) [gf192One, γ] p.root p.stages := by
  obtain ⟨p,rd,h⟩ := (verifyCircuitBytes384_iff s raw).mp ok
  obtain ⟨adm,len,paths,sealEq⟩ := verifyCircuitDynamic384_opening s p h
  refine ⟨?_,p,rd,adm,len,sealEq,Scaled384.verifyScheduled_trace _ _ _ _ _ _ _ _ _ _ paths⟩
  unfold decodeCircuit384 at rd
  split at rd
  · rename_i hsize
    exact hsize.1
  · contradiction

/-- A proof encoded for one statement is refused under any statement with
another digest, before any stage is read. -/
theorem verifyCircuitBytes384_wrong_digest (s t : CircuitDynamicStatement) (p : CircuitProof384)
    (different : s.digest ≠ t.digest) :
    verifyCircuitBytes384 t (encodeCircuit384 s p) = false := by
  rw [verifyCircuitBytes384, decodeCircuit384_wrong_digest s t p different]

/-- A proof stream starts with the magic word and the digest it was read against. -/
theorem Wire.readProof_header (q d m : Nat) (st : Digest384) (xs : Wire.Stream)
    (p : CircuitProof384) (h : Wire.readProof q d m st xs = some p) :
    ∃ rest, xs = Wire.magic :: (CircuitFS.words st ++ rest) := by
  cases xs with
  | nil => cases h
  | cons tag xs =>
    by_cases hm : tag = Wire.magic
    · simp only [Wire.readProof, guard, hm, ↓reduceIte, Option.bind_eq_bind,
        Option.bind_eq_some_iff, Prod.exists, Option.pure_def, Option.some.injEq] at h
      obtain ⟨_,_,digest,rest,hd,_,same,_⟩ := h
      have named : digest = st := by
        by_cases e : digest = st
        · exact e
        · rw [ite_eq_right e] at same
          cases same
      subst named
      refine ⟨rest,?_⟩
      unfold Wire.readHash at hd
      split at hd
      · cases hd
        rw [hm]
        rfl
      · cases hd
    · simp only [Wire.readProof, guard, hm, ↓reduceIte, Option.bind_eq_bind,
        Option.bind_eq_some_iff, Prod.exists, Option.pure_def, Option.some.injEq] at h
      obtain ⟨_,bad,_⟩ := h
      cases bad

private theorem words_append_inj (a b : Digest384) (r r' : List UInt64)
    (e : CircuitFS.words a ++ r = CircuitFS.words b ++ r') : a = b := by
  obtain ⟨a0,a1,a2,a3,a4,a5⟩ := a
  obtain ⟨b0,b1,b2,b3,b4,b5⟩ := b
  have e' : a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: r = b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: r' := e
  injection e' with h0 e'
  injection e' with h1 e'
  injection e' with h2 e'
  injection e' with h3 e'
  injection e' with h4 e'
  injection e' with h5 _
  rw [h0,h1,h2,h3,h4,h5]

/-- One byte string is accepted under one statement digest. The receiver
compares all six digest words of the header before it reads the root, so a
proof cannot be presented for a statement with a different digest, whoever
encoded it. With `CircuitDynamicStatement.words_injective`, the only way to
move a proof between two admitted statements is a collision of the
statement frame. -/
theorem verifyCircuitBytes384_digest_unique (s t : CircuitDynamicStatement) (raw : ByteArray)
    (hs : verifyCircuitBytes384 s raw = true) (ht : verifyCircuitBytes384 t raw = true) :
    s.digest = t.digest := by
  obtain ⟨p,dp,_⟩ := (verifyCircuitBytes384_iff s raw).mp hs
  obtain ⟨p',dp',_⟩ := (verifyCircuitBytes384_iff t raw).mp ht
  unfold decodeCircuit384 at dp dp'
  split at dp
  · split at dp'
    · cases hw : WitnessFree.bytesToWordsLEArray raw with
      | none =>
        rw [hw] at dp
        cases dp
      | some ws =>
        rw [hw, Option.bind_some] at dp dp'
        obtain ⟨r,e⟩ := Wire.readProof_header _ _ _ _ _ _ dp
        obtain ⟨r',e'⟩ := Wire.readProof_header _ _ _ _ _ _ dp'
        rw [e] at e'
        exact words_append_inj _ _ _ _ (List.cons.inj e').2
    · cases dp'
  · cases dp

end Aurora.Exec.Circuit384

end
