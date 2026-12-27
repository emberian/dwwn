module

public import Aurora.Exec.KeccakGkr384.Shared
public import Aurora.Exec.KeccakGkr384.Envelope
public import Aurora.Exec.WitnessFreeReceiver

/-!
# One frame, one Stage-0 root

The raw frame is for unmasked evaluations. The ROM theorem below concerns
the two salted tables at a fixed public prefix. It does not assert that
the permutation transcript itself hides the witness.
-/

set_option autoImplicit false
public section
namespace Aurora.Exec.KeccakGkr384
open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.Circuit384
open Aurora.Exec.Scaled (W Tab)
variable {p : Nat}

@[expose] def gkrBytes (p : Nat) (s : CircuitDynamicStatement) (off : Nat)
    (w : CircuitDynamicWitness) (root : Digest384) : ByteArray :=
  let t := bankRecords p off w.privWires
  encodeProof s.digest root (proveKeccakGkr384 s.digest root (readBatch t false) (readBatch t true))

theorem gkrBytes_size (p : Nat) (s : CircuitDynamicStatement) (off : Nat)
    (w : CircuitDynamicWitness) (root : Digest384) :
    (gkrBytes p s off w root).size = proofBytes p :=
  encodeProof_size _ _ _ _ (prove_shape ..)

@[expose] def proveSharedBytes (p : Nat) (s : CircuitDynamicStatement) (off : Nat)
    (w : CircuitDynamicWitness) : Option ByteArray := do
  let root := bindingRoot s w
  let g := gkrBytes p s off w root
  let r ← verifyKeccakGkr384 p s.digest root g
  let ws := permWeights (outputPerm p s.digest root)
  let us := permWeights r.perm
  let a := honestPlanes off ws w.privWires
  let b := honestPlanes off us w.privWires
  let raw ← proveCircuitBytes384 (boundStatement s root r.seed off ws us a b) w
  return encodeEnvelope ⟨root,a,b,g,raw⟩

@[expose] def verifySharedBytes (p : Nat) (s : CircuitDynamicStatement) (off : Nat)
    (bs : ByteArray) : Bool :=
  match decodeEnvelope p bs with
  | none => false
  | some e => verifyShared p s off e.root e.output e.input e.gkr e.circuit

private theorem honest_read (p : Nat) (root : Digest384) (off : Nat) (ws us : List W)
    (priv : Array W) (g raw : ByteArray) (sz : g.size = proofBytes p) :
    let e : Envelope := ⟨root,honestPlanes off ws priv,honestPlanes off us priv,g,raw⟩
    decodeEnvelope p (encodeEnvelope e) = some e := by
  intro e
  rw [decodeEnvelope_encodeEnvelope p e sz]
  simp only [e, PlaneBatch.normalize_honestPlanes]

theorem proveSharedBytes_complete (p : Nat) (s : CircuitDynamicStatement) (off : Nat)
    (w : CircuitDynamicWitness) (valid : ValidCircuitWitness s w = true)
    (fits : off + 17*2^p ≤ s.numWires)
    (room : s.circuit.rows.length + 34 ≤ CircuitDynamicStatement.maxBank)
    (budget : s.words.length + 17*(15+4*2^p) + 17*(15+4*2^p) ≤ CircuitDynamicStatement.maxWords)
    (good : GoodBatch (bankRecords p off w.privWires)) :
    ∃ bs, proveSharedBytes p s off w = some bs ∧ verifySharedBytes p s off bs = true := by
  let root := bindingRoot s w
  let g := gkrBytes p s off w root
  obtain ⟨r,ok,raw,proven,_,accepted⟩ := shared_complete p s off w valid fits room budget good
  let ws := permWeights (outputPerm p s.digest root)
  let us := permWeights r.perm
  let a := honestPlanes off ws w.privWires
  let b := honestPlanes off us w.privWires
  let e : Envelope := ⟨root,a,b,g,raw⟩
  change verifyKeccakGkr384 p s.digest root g = some r at ok
  change proveCircuitBytes384 (boundStatement s root r.seed off ws us a b) w = some raw at proven
  refine ⟨encodeEnvelope e,?_,?_⟩
  · simp only [proveSharedBytes,root,g,ws,us,a,b,Option.bind_eq_bind,ok,Option.bind_some,
      proven,Option.pure_def] at ok proven ⊢
    <;> rfl
  · have read : decodeEnvelope p (encodeEnvelope e) = some e :=
      honest_read p root off ws us w.privWires g raw (gkrBytes_size ..)
    rw [verifySharedBytes,read]
    dsimp only [e,a,b,ws,us,g,root,gkrBytes]
    exact accepted

@[expose] def Covered (p : Nat) (s : CircuitDynamicStatement) (off : Nat)
    (bs : ByteArray) (log : PreChallenge384) (decoder : Scaled384.Decoder) : Prop :=
  ∃ e r, decodeEnvelope p bs = some e ∧ verifyKeccakGkr384 p s.digest e.root e.gkr = some r ∧
    let z := boundStatement s e.root r.seed off (permWeights (outputPerm p s.digest e.root))
      (permWeights r.perm) e.output e.input
    ∃ π, decodeCircuit384 z e.circuit = some π ∧ π.root = e.root ∧
      ((∃ w, extractCircuitWitness384 z e.root log = some w ∧ ValidCircuitWitness z w = true ∧
        w.privWires.size = s.numWires ∧
        s.circuit.evalClear gf192RingModel s.pubInputs w.privWires = true ∧
        (GoodBatch (bankRecords p off w.privWires) ∨
          SharedCharge s off e.root r e.output e.input w.privWires e.gkr)) ∨
        AlgebraicCharge z π log ∨ RecursiveCharge z π log decoder)

theorem verifySharedBytes_sound (p : Nat) (s : CircuitDynamicStatement) (off : Nat)
    (bs : ByteArray) (log : PreChallenge384) (decoder : Scaled384.Decoder)
    (ok : verifySharedBytes p s off bs = true) : Covered p s off bs log decoder := by
  cases rd : decodeEnvelope p bs with
  | none => simp [verifySharedBytes,rd] at ok
  | some e =>
    simp only [verifySharedBytes,rd] at ok
    obtain ⟨r,h,step⟩ := shared_sound _ _ _ _ _ _ _ _ log decoder ok
    exact ⟨e,r,rd,h,step⟩

set_option exponentiation.threshold 512 in
/-- At a fixed public frame the exact circuit byte bound is preserved
through framing, including the collision term for unindexed salted rows. -/
theorem fixed_prefix_tv (e : Envelope) (s : CircuitDynamicStatement) (a b : CircuitDynamicWitness)
    (ha : ValidCircuitWitness s a = true) (hb : ValidCircuitWitness s b = true)
    (rest : Scaled384.SaltSource) (u : Tab × Tab)
    (hw : ∀ i < s.numWires, u.1 i = a.privWires[i]?.getD gf192Zero)
    {d : Nat} (encode : Scaled.Payload → Fin d)
    (A : ByteArray → Stage0Rom.Test (2^384) (Stage0Rom.domain s d) (2^384))
    {qInit qRo : Nat}
    (budget : ∀ raw, Aurora.Prob.OwlAgility.WithinBudget ⟨qInit,qRo⟩ (A raw)) :
    let obs : Stage0Rom.Distinguisher s d :=
      fun _ π => A (encodeEnvelope {e with circuit := encodeCircuit384 s π})
    let N := Stage0Rom.count s
    let n := N - Scaled384.stageCount (Scaled.remain s.depth) 2 s.queries
    Aurora.Prob.FinProb.QProb.le (Aurora.Prob.FinProb.SampleDist.tv
      (Stage0Rom.realRo s a rest u encode obs) (Stage0Rom.idealRo s a b rest u encode obs))
      (Aurora.Prob.OwlAgility.roPrfAdvBound (N * (N - 1) / 2 + n * qRo) (2^384)
        Stage0Rom.positive) :=
  blinded_whole_bytes_tv s a b ha hb rest u hw encode
    (fun raw => A (encodeEnvelope {e with circuit := raw})) (qInit := qInit)
    (fun _ => budget _)


private theorem frame_ok (p : Nat) (s : CircuitDynamicStatement) (off : Nat) (raw : ByteArray)
    (ok : verifySharedBytes p s off raw = true) :
    ∃ e π, decodeEnvelope p raw = some e ∧ decodeProof p s.digest e.root e.gkr = some π := by
  cases hd : decodeEnvelope p raw with
  | none => simp [verifySharedBytes,hd] at ok
  | some e =>
    simp only [verifySharedBytes, hd, verifyShared] at ok
    cases h : verifyKeccakGkr384 p s.digest e.root e.gkr with
    | none => simp [h] at ok
    | some r =>
      obtain ⟨π,dec,_⟩ := Option.bind_eq_some_iff.mp h
      exact ⟨e,π,rfl,dec⟩

theorem verifySharedBytes_digest {p q i j : Nat} {s t : CircuitDynamicStatement} {raw : ByteArray}
    (a : verifySharedBytes p s i raw = true) (b : verifySharedBytes q t j raw = true) :
    s.digest = t.digest := by
  obtain ⟨_,_,h,u⟩ := frame_ok _ _ _ _ a
  obtain ⟨_,_,k,v⟩ := frame_ok _ _ _ _ b
  exact (decodeEnvelope_unique h k u v).1

end Aurora.Exec.KeccakGkr384
end
