module

public import Aurora.Exec.AprofAcceptance
public import Aurora.Exec.CircuitExample
public import Aurora.Exec.CircuitSecurity

set_option autoImplicit false

public section

namespace Aurora.Exec

open Aurora.Exec.KeccakDuplexMerkle

open Aurora.Prelude Aurora.Core.Syntax Aurora.Target.Receiver
open Aurora.Exec.Circuit384 Aurora.Exec.FieldsSoA
open Aurora.Exec.Scaled (W)

/-- The dynamic contract is stated directly on the byte APIs. For every
salt, an admitted receiver with an accepting kernel produces an accepted
proof. Its own prefix log recovers all private wires or supplies an alias
between two concrete inputs in that log. -/
theorem aprof_circuit_contract (prog : TwoStratumProg W) (pub : Array W) (n : Nat)
    (s : CircuitDynamicStatement) (salt : Digest384)
    (compiled : ofReceiver prog pub n = some s) :
    let w := receiverWitness prog pub salt
    let log := PreChallenge384.ofOracle (Scaled384.commit s.depth 2 [(witnessBank s w).read])
    (s.admitted = true ∧ (evalVProg gf192RingModel pub.toList prog.vops).2 = true) ↔
      ∃ raw p, proveCircuitBytes384 s w = some raw ∧
        raw.size ≤ Wire.circuitProofBytes s.queries ∧
        verifyCircuitBytes384 s raw = true ∧ decodeCircuit384 s raw = some p ∧
        p.root = commitCircuit384 s w ∧
        ((∃ v, extractCircuitWitness384 s p.root log = some v ∧ v.privWires = w.privWires ∧
          ValidCircuitWitness s v = true) ∨ log.Alias) := by
  intro w log
  rw [← valid_receiverWitness prog pub n s salt compiled]
  constructor
  · intro valid
    obtain ⟨raw,issued,cap,ok,p,parsed,root⟩ := (proveCircuitBytes384_iff s w).mp valid
    refine ⟨raw,p,issued,cap,ok,parsed,root,?_⟩
    rw [root]
    exact extractCircuitWitness384_honest s w valid
  · rintro ⟨raw,p,issued,cap,ok,parsed,root,_⟩
    exact (proveCircuitBytes384_iff s w).mpr ⟨raw,issued,cap,ok,p,parsed,root⟩

/-- An arbitrary accepted frame refines the compiled shell and kernel
off the explicit tape event. The set is counted for a fixed strategy.
The separate measured bound accounts for the change to received bytes. -/
theorem aprof_accepted_receiver (prog : TwoStratumProg W) (pub : Array W) (n : Nat)
    (s : CircuitDynamicStatement) (compiled : ofReceiver prog pub n = some s)
    (raw : ByteArray) (log : PreChallenge384) (candidate : StageDecoder384)
    (ok : verifyCircuitBytes384 s raw = true) :
    ∃ p, decodeCircuit384 s raw = some p ∧
      let a := replayStrategy p
      let bad := onTape a (knowledgeFailure384 s p.root log a)
      let draws := grid384 s.circuit.depth fieldCoins
      let loss := proximityError384 s p.root log a fieldCoins fieldCoins_pos candidate
      (empirical draws (grid384_pos _ _ fieldCoins_pos) bad).le (referenceBudget s loss) ∧
      (circuitTape s p ∉ draws.filter bad →
        (evalTwoStratum keccakCompress256 keccakDuplexSponge (plainReceiverAlg gf192RingModel)
          initVerifyShellState pub.toList prog).accepted = true ∧
        ∃ v, extractCircuitWitness384 s p.root log = some v ∧ ValidCircuitWitness s v = true) := by
  obtain ⟨p,hd,mass,alt⟩ := verified_branch384 s raw log candidate ok
  refine ⟨p,hd,mass,?_⟩
  intro off
  obtain ⟨w,he,hv⟩ := alt.resolve_right off
  exact ⟨valid_receiver prog pub n s w compiled hv,w,he,hv⟩

/-- The closed regression contract concerns the original nine fixtures. -/
@[expose] def auroraLockedAprofContract : LockedAprofContract AprofBundle where
  encode := encodeAprof
  decode := decodeAprof
  decode_encode := decodeAprof_encodeAprof
  H256 := keccakCompress256
  H256_is_keccakF1600 := ⟨rfl,keccakCompress256_ne_constZero⟩
  sponge := keccakDuplexSponge
  envelopeOf := fun b => (replay b).envelope
  inputsOf := fun b => (replay b).inputs
  progOf := fun b => (replay b).program
  backendOpeningValid := backendOpeningValid
  verifyBytes := verifyBytes
  verifyBytes_sound := verifyBytes_sound
  proveWorkload := proveWorkload
  honest_accepts := honest_accepts
  tamperSection := tamperSection
  tamper_mutates := fun w m => tamper_mutates (proveWorkload w m)
  tamper_rejected := fun w m => tamper_rejected (proveWorkload w m)

end Aurora.Exec

end
