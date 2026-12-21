module

public import Aurora.Exec.CircuitDynamic
public import Aurora.Exec.CircuitCodec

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

theorem verifyCircuitBytes384_iff (s : CircuitDynamicStatement) (raw : ByteArray) :
    verifyCircuitBytes384 s raw = true ↔ ∃ p, decodeCircuit384 s raw = some p ∧
      verifyCircuitDynamic384 s p = true := by
  cases hd : decodeCircuit384 s raw <;> simp only [verifyCircuitBytes384, hd,
    reduceCtorEq, false_and, exists_false, Option.some.injEq, exists_eq_left']

/-- The decoder reconstitutes the exact object accepted by the typed
receiver. The encoded size bound is derived from the accepted frontier, at
the statement's own query budget: 1,190,088 bytes on the shipped 256-query
profile, 20,808 on the four-query test profile. -/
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

/-- Both accepted equations come from the same transcript. Each authenticated
row belongs to a query derived after the stage root and out-of-domain answer. -/
theorem circuit_wire_opening (s : CircuitDynamicStatement) (raw : ByteArray)
    (ok : verifyCircuitBytes384 s raw = true) :
    raw.size < circuitProofMaxBytes ∧ ∃ p, decodeCircuit384 s raw = some p ∧
      let init := beginProof s p.root
      let τ := separation s.circuit.depth init
      let log := replayRounds init p.messages
      let l := terminal s τ log.1 (log.2.map Prod.snd) p.opening p.response
      s.admitted = true ∧ p.messages.length = s.circuit.depth ∧
      replay gf192RingModel gf192Zero log.2 =
        readSeal gf192RingModel (eqAt gf192RingModel τ (atPoint gf192RingModel log.2)) p.opening ∧
      Scaled384.StageTrace s.queries s.depth 2 (batchSeed log.1 p.opening p.response)
        l.terms l.offset [gf192One] p.root p.stages := by
  obtain ⟨p,rd,h⟩ := (verifyCircuitBytes384_iff s raw).mp ok
  obtain ⟨adm,len,paths,sealEq⟩ := verifyCircuitDynamic384_opening s p h
  refine ⟨?_,p,rd,adm,len,sealEq,Scaled384.verifyScheduled_trace _ _ _ _ _ _ _ _ _ _ paths⟩
  unfold decodeCircuit384 at rd
  split at rd
  · rename_i hsize
    exact hsize.1
  · contradiction

end Aurora.Exec.Circuit384

end
