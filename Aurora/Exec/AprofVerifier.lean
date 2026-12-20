module

public import Aurora.Exec.WitnessFreeReceiver
public import Aurora.Exec.SumcheckAndPcs

set_option autoImplicit false

public section

namespace Aurora.Exec

open Aurora.Core.Syntax Aurora.Target.Receiver Aurora.Exec.KeccakDuplexMerkle

/-- Frame 7 binds the full backend descriptor and both digests. Replay
recomputes it from the checked execution, never from a caller-supplied tag. -/
@[expose] def Run.tailHash (r : Run) := hashTrace (encodeEnvelopeWords r.envelope)

@[expose] def Run.bundle (r : Run) : AprofBundle :=
  ⟨[workloadNumber r.workload,backendNumber r.mode],wireField (hashWords r.statement),
    wireField (hashWords r.opening.root),wireField r.sumcheck.round,wireField r.sumcheck.sealWords,
    wireField r.opening.words,wireField (hashWords r.tailHash),wireBudget _ _ _ _ _ _ _ _⟩

@[expose] def proveWorkload (w : ExecWorkloadId) (m : ExecBackendMode) :=
  (runProver w m).bundle

@[expose] def replay (b : AprofBundle) : Run :=
  let w := match (b.header[0]? : Option UInt8) with
    | some 2 => ExecWorkloadId.w2DreggFiJoinSplit
    | some 3 => .w3Mxfp4MicroBlock
    | _ => .w1StagedIsaBlock
  let m := match (b.header[1]? : Option UInt8) with
    | some 2 => ExecBackendMode.akitaWhiteoutAjtai
    | some 3 => .voleInTheHeadQuicksilver
    | _ => .gentleWhirOpeningShipped
  runProver w m

@[expose] def Run.openingOk (r : Run) : Bool :=
  let n := match r.mode with
    | .gentleWhirOpeningShipped => 136
    | .akitaWhiteoutAjtai => 8 + 4*r.execution.cells.length
    | .voleInTheHeadQuicksilver => 15
  r.execution.ok && r.opening.valid && r.sumcheck.valid &&
    n ≤ 512 && r.opening.words.length == n && r.sumcheck.round.length == 12 && r.sumcheck.sealWords.length == 9

/-- The three statements are closed executable test vectors. Their replay
checks the entire canonical transcript, including auxiliary nodes and final
folds. The verifier consequently also pays the encoding cost. -/
@[expose] def matchesTranscript (b t : AprofBundle) : Bool :=
  b.header == t.header && b.statementDigest == t.statementDigest &&
  b.commitmentRoot == t.commitmentRoot && b.sumcheckRound == t.sumcheckRound &&
  b.sealCMask == t.sealCMask && b.pcsOpening == t.pcsOpening && b.receiverTail == t.receiverTail

@[expose] def backendOpeningValid (b : AprofBundle) : Bool :=
  let r := replay b
  matchesTranscript b r.bundle && r.openingOk

@[expose] def Run.accept (r : Run) : Bool :=
  verifyEnvelopeHeader r.envelope && r.openingOk &&
    (evalTwoStratumExec keccakCompress256 keccakDuplexSponge initVerifyShellState r.inputs r.program).accepted

@[expose] def verifyBytes (raw : ByteArray) : Bool :=
  if raw.size < aproofMaxBytes then
    match decodeAprof raw with
    | none => false
    | some b =>
      let r := replay b
      raw.data == (encodeAprof r.bundle).data && r.accept
  else false

theorem verifiedReplay (raw : ByteArray) (ok : verifyBytes raw = true) :
    raw.size < aproofMaxBytes ∧ ∃ b, decodeAprof raw = some b ∧
      raw = encodeAprof (replay b).bundle ∧ (replay b).accept = true := by
  unfold verifyBytes at ok
  split at ok
  · rename_i lt
    cases hd : decodeAprof raw with
    | none => simp [hd] at ok
    | some b =>
      simp only [hd, Bool.and_eq_true, beq_iff_eq] at ok
      have h := congrArg ByteArray.mk ok.1
      exact ⟨lt,b,rfl,h,ok.2⟩
  · contradiction

theorem accepted_profile (raw : ByteArray) (ok : verifyBytes raw = true) :
    ∃ w m, raw = encodeAprof (proveWorkload w m) := by
  obtain ⟨_,b,_,canonical,_⟩ := verifiedReplay raw ok
  exact ⟨(replay b).workload,(replay b).mode,canonical⟩

theorem verifyBytes_sound (raw : ByteArray) (ok : verifyBytes raw = true) :
    raw.size < aproofMaxBytes ∧ ∃ b, decodeAprof raw = some b ∧
      verifyEnvelopeHeader (replay b).envelope = true ∧ backendOpeningValid b = true ∧
      (evalTwoStratum keccakCompress256 keccakDuplexSponge (plainReceiverAlg GF2_192.ringModel)
        initVerifyShellState (replay b).inputs (replay b).program).accepted = true := by
  obtain ⟨lt,b,hd,canonical,valid⟩ := verifiedReplay raw ok
  have eq : b = (replay b).bundle := by
    have h := congrArg decodeAprof canonical
    rw [hd, decodeAprof_encodeAprof] at h
    exact Option.some.inj h
  have mt : matchesTranscript b (replay b).bundle = true := by
    exact (congrArg (fun t => matchesTranscript t (replay b).bundle) eq).trans
      (by simp only [matchesTranscript, beq_self_eq_true, Bool.true_and])
  simp only [Run.accept, Bool.and_eq_true, evalTwoStratumExec_eq_spec] at valid
  exact ⟨lt,b,hd,valid.1.1,Bool.and_eq_true_iff.mpr ⟨mt,valid.1.2⟩,valid.2⟩

/-- Every accepted fixture carries the receiver's actual serialized header
commitment. The mode and layout are included in the hashed preimage.
This theorem makes no assumption that distinct preimages hash differently. -/
theorem verifyBytes_envelope (raw : ByteArray) (ok : verifyBytes raw = true) :
    ∃ b, decodeAprof raw = some b ∧
      let r := replay b
      let words := encodeEnvelopeWords r.envelope
      envelopeFamily? words = some (backendSpec r.mode).family ∧
      b.statementDigest = wireField (hashWords r.envelope.statementDigest) ∧
      r.envelope.payloadDigest = hashTrace (envelopePayloadWords r.opening.root
        r.opening.words r.sumcheck.round r.sumcheck.sealWords) ∧
      b.receiverTail = wireField (hashWords (hashTrace words)) := by
  obtain ⟨_, b, hd, _, checked, _⟩ := verifyBytes_sound raw ok
  have ht := (Bool.and_eq_true_iff.mp checked).1
  simp only [matchesTranscript, Bool.and_eq_true, beq_iff_eq] at ht
  exact ⟨b, hd, envelopeFamily_encode _, ht.1.1.1.1.1.2, rfl, ht.2⟩

theorem tamper_rejected (b : AprofBundle) (sec : ExecProofSection) :
    verifyBytes (tamperSection (encodeAprof b) sec) = false := by
  simp only [verifyBytes, decode_tamper, ite_self]

theorem verify_encoded (w : ExecWorkloadId) (m : ExecBackendMode) :
    verifyBytes (encodeAprof (proveWorkload w m)) = (runProver w m).accept := by
  have rep : replay (proveWorkload w m) = runProver w m := by cases w <;> cases m <;> rfl
  rw [verifyBytes, ite_eq_left (encodeAprof_size _), decodeAprof_encodeAprof]
  simp only [rep]
  simp only [proveWorkload, beq_self_eq_true, Bool.true_and]

end Aurora.Exec

end
