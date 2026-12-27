module
/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.KeccakGkr384.Subfield64
public import Aurora.Exec.KeccakGkr384.Wire

/-!
# Binding the two Pool5 lane banks to the Keccak commitment

The fixed prefix holds two vectors of 64 field elements. The first authenticates
the ordinary lanes. The second authenticates the children and both pieces of
the byte alignment. The commitment for these four rows has the same shape
as the final proof. Its root comes from the single shared envelope.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
public section
namespace Aurora.Exec.KeccakGkr384
open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.Circuit384
open Aurora.Exec.Scaled (W limbs)
open Aurora.Proof.ProvableCircuit
open Aurora.Exec.InCircuitJoinSplit (Holds holds_append)
open Aurora.Exec.Circuit384.Wire (Stream readField many many_read flat_size readField_limbs)
open Aurora.Exec.PrivateWorkloads (zeroRow affZero)

namespace LaneHeader

@[expose] def bytes : Nat := 2*64*24

@[expose] def write (a b : Low64) : ByteArray :=
  (wordsLE ((List.ofFn a).flatMap limbs ++ (List.ofFn b).flatMap limbs)).toByteArray

@[expose] def readWords (xs : Stream) : Option (Low64 × Low64) := do
  let (a,xs) ← many readField 64 xs
  let (b,xs) ← many readField 64 xs
  guard xs.isEmpty
  return (readLow64 a.toArray, readLow64 b.toArray)

@[expose] def check (header : ByteArray) : Option (Low64 × Low64) :=
  match (WitnessFree.bytesToWordsLEArray header).bind readWords with
  | some (a,b) => if write a b = header then some (a,b) else none
  | none => none

@[expose] def read (raw : ByteArray) : Option (Low64 × Low64) :=
  check (raw.extract 0 bytes)

@[expose] def body (raw : ByteArray) : ByteArray := raw.extract bytes raw.size

end LaneHeader

/-- Reserve the four lane rows before drawing any points or receiving any planes. -/
@[expose] def laneRoot (s : CircuitDynamicStatement) (w : CircuitDynamicWitness) : Digest384 :=
  bindingRoot {s with circuit := {s.circuit with
    rows := s.circuit.rows ++ List.replicate 4 (zeroRow affZero)}} w

@[expose] def lanePrev (s : CircuitDynamicStatement) (root : Digest384) : Digest384 :=
  CircuitFS.step (beginProof s root) 0x4c414e4550524556 []

@[expose] def laneStatement (s : CircuitDynamicStatement) (off : Nat) (root : Digest384)
    (a b : Low64) : CircuitDynamicStatement :=
  let prev := lanePrev s root
  {s with circuit := {s.circuit with rows := s.circuit.rows ++
    (laneRows prev off 9 false a ++ laneRows prev (off+512) 9 true b)}}

@[expose] def proveLaneBytes (p : Nat) (s : CircuitDynamicStatement) (off : Nat)
    (w : CircuitDynamicWitness) : Option ByteArray := do
  let root := laneRoot s w
  let prev := lanePrev s root
  let a := readLow64 (lowTable prev off 9 w.privWires)
  let b := readLow64 (lowTable prev (off+512) 9 w.privWires)
  let z := laneStatement s off root a b
  -- Reject invalid assignments before the permutation sumchecks.
  if ValidCircuitWitness z w then
    (proveSharedBytes p z 768 w).map fun body => LaneHeader.write a b ++ body
  else none

@[expose] def verifyLaneBytes (p : Nat) (s : CircuitDynamicStatement) (off : Nat)
    (raw : ByteArray) : Bool :=
  match LaneHeader.read raw, decodeEnvelope p (LaneHeader.body raw) with
  | some (a,b), some e =>
    verifyShared p (laneStatement s off e.root a b) 768 e.root e.output e.input e.gkr e.circuit
  | _, _ => false

namespace LaneHeader

theorem write_size (a b : Low64) : (write a b).size = bytes := by
  rw [write, List.size_toByteArray, wordsLE_len, List.length_append,
    flat_size limbs 3 (List.ofFn a) (fun _ _ => rfl),
    flat_size limbs 3 (List.ofFn b) (fun _ _ => rfl), List.length_ofFn, List.length_ofFn]
  <;> rfl

private theorem vector (a : Low64) (xs : Stream) :
    many readField 64 ((List.ofFn a).flatMap limbs ++ xs) = some (List.ofFn a,xs) := by
  have h := many_read readField limbs (List.ofFn a) (fun x _ => readField_limbs x) xs
  rw [List.length_ofFn] at h
  exact h

private theorem read_low (a : Low64) : readLow64 (List.ofFn a).toArray = a := by
  funext i
  simp only [readLow64, List.getElem?_toArray, List.getElem?_eq_getElem
    (show i.val < (List.ofFn a).length by rw [List.length_ofFn]; exact i.isLt),
    Option.getD_some, List.getElem_ofFn]

private theorem words (a b : Low64) :
    (WitnessFree.bytesToWordsLEArray (write a b)).bind readWords = some (a,b) := by
  have last := vector b []
  rw [List.append_nil] at last
  simp only [write, WitnessFree.bytesToWordsLEArray_wordsLE, readWords, vector, last,
    Option.bind_eq_bind, Option.bind_some, guard, List.isEmpty_nil, ↓reduceIte, read_low]
  rfl

private theorem check_ok (header : ByteArray) (a b : Low64)
    (h : (WitnessFree.bytesToWordsLEArray header).bind readWords = some (a,b))
    (eq : write a b = header) : check header = some (a,b) := by
  rw [check,h]
  exact if_pos eq

theorem read_write (a b : Low64) (bs : ByteArray) :
    read (write a b ++ bs) = some (a,b) := by
  have h : (write a b ++ bs).extract 0 bytes = write a b :=
    ByteArray.extract_append_eq_left (write_size a b).symm
  exact (congrArg check h).trans (check_ok _ a b (words a b) rfl)

theorem body_write (a b : Low64) (bs : ByteArray) :
    body (write a b ++ bs) = bs :=
  ByteArray.extract_append_eq_right (write_size a b).symm ByteArray.size_append

end LaneHeader

theorem laneRoot_eq (s : CircuitDynamicStatement) (off : Nat) (root : Digest384)
    (a b : Low64) (w : CircuitDynamicWitness) :
    bindingRoot (laneStatement s off root a b) w = laneRoot s w := by
  simp only [laneRoot, laneStatement, bindingRoot, commitCircuit384, witnessBank, maskBank,
    CircuitDynamicStatement.depth, CircuitDynamicStatement.base,
    ProvableCircuit.depth, List.length_append,
    List.length_replicate, laneRows_length, Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd]
  rfl

private theorem frame_root (p : Nat) (root : Digest384) (x y : PlaneBatch)
    (g raw : ByteArray) (size : g.size = proofBytes p) :
    ∃ e, decodeEnvelope p (encodeEnvelope ⟨root,x,y,g,raw⟩) = some e ∧ e.root = root := by
  exact ⟨_,decodeEnvelope_encodeEnvelope p ⟨root,x,y,g,raw⟩ size,rfl⟩

private theorem shared_root (p : Nat) (s : CircuitDynamicStatement)
    (w : CircuitDynamicWitness) (bs : ByteArray) (h : proveSharedBytes p s 768 w = some bs) :
    ∃ e, decodeEnvelope p bs = some e ∧ e.root = bindingRoot s w := by
  simp only [proveSharedBytes, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨r,_,raw,_,rfl⟩ := h
  exact frame_root p (bindingRoot s w) _ _ _ raw (gkrBytes_size p s 768 w (bindingRoot s w))

theorem verifyLaneBytes_iff (p : Nat) (s : CircuitDynamicStatement) (off : Nat)
    (raw : ByteArray) :
    verifyLaneBytes p s off raw = true ↔
      ∃ a b e, LaneHeader.read raw = some (a,b) ∧ decodeEnvelope p (LaneHeader.body raw) = some e ∧
        verifyShared p (laneStatement s off e.root a b) 768 e.root e.output e.input e.gkr e.circuit =
          true := by
  cases ha : LaneHeader.read raw with
  | none => simp [verifyLaneBytes,ha]
  | some ab =>
    obtain ⟨a,b⟩ := ab
    cases he : decodeEnvelope p (LaneHeader.body raw) <;> simp [verifyLaneBytes,ha,he,and_assoc]

theorem verifyLaneBytes_digest {p q i j : Nat} {s t : CircuitDynamicStatement} {raw : ByteArray}
    (a : verifyLaneBytes p s i raw = true) (b : verifyLaneBytes q t j raw = true) :
    ∃ root x y root' x' y', (laneStatement s i root x y).digest =
      (laneStatement t j root' x' y').digest := by
  obtain ⟨x,y,e,_,he,left⟩ := (verifyLaneBytes_iff ..).mp a
  obtain ⟨u,v,f,_,hf,right⟩ := (verifyLaneBytes_iff ..).mp b
  refine ⟨e.root,x,y,f.root,u,v,verifySharedBytes_digest (p := p) (q := q) (i := 768)
    (j := 768) (raw := LaneHeader.body raw) ?_ ?_⟩
  · rw [verifySharedBytes,he]
    exact left
  · rw [verifySharedBytes,hf]
    exact right

private theorem lane_clear (s : CircuitDynamicStatement) (off : Nat) (root : Digest384)
    (a b : Low64) (priv : Array W) :
    let z := laneStatement s off root a b
    let prev := lanePrev s root
    z.circuit.evalClear gf192RingModel z.pubInputs priv = true ↔
      s.circuit.evalClear gf192RingModel s.pubInputs priv = true ∧
      Holds s.pubInputs priv (laneRows prev off 9 false a) ∧
      Holds s.pubInputs priv (laneRows prev (off+512) 9 true b) := by
  intro z prev
  rw [ProvableCircuit.evalClear_iff_rows,ProvableCircuit.evalClear_iff_rows]
  change Holds s.pubInputs priv (s.circuit.rows ++ (laneRows prev off 9 false a ++
    laneRows prev (off+512) 9 true b)) ↔
    Holds s.pubInputs priv s.circuit.rows ∧ _
  rw [holds_append,holds_append]

theorem proveLaneBytes_complete (p : Nat) (s : CircuitDynamicStatement) (off : Nat)
    (w : CircuitDynamicWitness) (size : w.privWires.size = s.numWires)
    (clear : s.circuit.evalClear gf192RingModel s.pubInputs w.privWires = true)
    (layout : ∀ root a b,
      let z := laneStatement s off root a b
      z.admitted = true ∧ z.circuit.rows.length + 34 ≤ CircuitDynamicStatement.maxBank ∧
      z.words.length + 17*(15+4*2^p) + 17*(15+4*2^p) ≤ CircuitDynamicStatement.maxWords)
    (fits : 768+17*2^p ≤ s.numWires)
    (good : GoodBatch (bankRecords p 768 w.privWires))
    (lo : LaneBank off 9 false w.privWires)
    (hi : LaneBank (off+512) 9 true w.privWires) :
    ∃ raw, proveLaneBytes p s off w = some raw ∧ verifyLaneBytes p s off raw = true := by
  let root := laneRoot s w
  let prev := lanePrev s root
  let a := lowPlanes prev off 9 w.privWires
  let b := lowPlanes prev (off+512) 9 w.privWires
  let z := laneStatement s off root a b
  obtain ⟨adm,room,budget⟩ := layout root a b
  have valid : ValidCircuitWitness z w = true := by
    simp only [ValidCircuitWitness,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨adm,size⟩,(lane_clear s off root a b _).mpr ⟨clear,
      subfield64_complete prev _ _ _ _ _ lo, subfield64_complete prev _ _ _ _ _ hi⟩⟩
  obtain ⟨bs,prove,accept⟩ := proveSharedBytes_complete p z 768 w valid fits room budget good
  obtain ⟨e,read,eq⟩ := shared_root p z w bs prove
  have same : e.root = root := eq.trans (laneRoot_eq ..)
  refine ⟨LaneHeader.write a b ++ bs,?_,?_⟩
  · change (if ValidCircuitWitness z w then
        (proveSharedBytes p z 768 w).map fun body => LaneHeader.write a b ++ body
      else none) = _
    rw [if_pos valid, prove, Option.map_some]
  · rw [verifyLaneBytes_iff,LaneHeader.read_write,LaneHeader.body_write]
    refine ⟨a,b,e,rfl,read,?_⟩
    rw [verifySharedBytes,read] at accept
    have st : laneStatement s off e.root a b = z :=
      congrArg (fun d => laneStatement s off d a b) same
    rw [st]
    exact accept

/-- The decoded lane vectors, envelope, permutation requests and circuit proof
refer to one specific byte string and a single shared commitment. -/
@[expose] def LaneTranscript (p : Nat) (s : CircuitDynamicStatement) (off : Nat)
    (raw : ByteArray)
    (result : Low64 → Low64 → Envelope → Requests p → CircuitDynamicStatement →
      CircuitDynamicStatement → CircuitProof384 → Prop) : Prop :=
  ∃ a b e, LaneHeader.read raw = some (a,b) ∧ decodeEnvelope p (LaneHeader.body raw) = some e ∧
    let t := laneStatement s off e.root a b
    ∃ r, verifyKeccakGkr384 p t.digest e.root e.gkr = some r ∧
      let z := boundStatement t e.root r.seed 768 (permWeights (outputPerm p t.digest e.root))
        (permWeights r.perm) e.output e.input
      ∃ π, decodeCircuit384 z e.circuit = some π ∧ π.root = e.root ∧ result a b e r t z π

@[expose] def LaneCharge (p : Nat) (s : CircuitDynamicStatement) (off : Nat) (raw : ByteArray)
    (log : PreChallenge384) (decoder : Scaled384.Decoder) : Prop :=
  LaneTranscript p s off raw fun a b e r t z π =>
    let prev := lanePrev s e.root
    (∃ w, extractCircuitWitness384 z e.root log = some w ∧ ValidCircuitWitness z w = true ∧
      (SharedCharge t 768 e.root r e.output e.input w.privWires e.gkr ∨
       SubfieldCharge prev off 9 false a w.privWires ∨
       SubfieldCharge prev (off+512) 9 true b w.privWires)) ∨
    AlgebraicCharge z π log ∨ RecursiveCharge z π log decoder

theorem verifyLaneBytes_cover (p : Nat) (s : CircuitDynamicStatement) (off : Nat)
    (raw : ByteArray) (log : PreChallenge384) (decoder : Scaled384.Decoder)
    (ok : verifyLaneBytes p s off raw = true) :
    LaneCharge p s off raw log decoder ∨
    ∃ w : CircuitDynamicWitness,
      LaneTranscript p s off raw (fun _ _ e _ _ z _ =>
        extractCircuitWitness384 z e.root log = some w ∧ ValidCircuitWitness z w = true) ∧
      s.circuit.evalClear gf192RingModel s.pubInputs w.privWires = true ∧
      GoodBatch (bankRecords p 768 w.privWires) ∧
      LaneBank off 9 false w.privWires ∧ LaneBank (off+512) 9 true w.privWires := by
  obtain ⟨a,b,e,header,body,checked⟩ := (verifyLaneBytes_iff ..).mp ok
  obtain ⟨r,gkr,π,dec,eq,step⟩ := shared_sound _ _ _ _ _ _ _ _ log decoder checked
  rcases step with ⟨w,ex,valid,_,clear,shared⟩ | bad
  · obtain ⟨base,left,right⟩ := (lane_clear ..).mp clear
    rcases shared with good | bad
    · rcases subfield64_extract _ _ _ _ _ _ _ left with lo | bad
      · rcases subfield64_extract _ _ _ _ _ _ _ right with hi | bad
        · exact .inr ⟨w,⟨a,b,e,header,body,r,gkr,π,dec,eq,ex,valid⟩,base,good,lo,hi⟩
        · exact .inl ⟨a,b,e,header,body,r,gkr,π,dec,eq,
            .inl ⟨w,ex,valid,.inr (.inr bad)⟩⟩
      · exact .inl ⟨a,b,e,header,body,r,gkr,π,dec,eq,.inl ⟨w,ex,valid,.inr (.inl bad)⟩⟩
    · exact .inl ⟨a,b,e,header,body,r,gkr,π,dec,eq,.inl ⟨w,ex,valid,.inl bad⟩⟩
  · exact .inl ⟨a,b,e,header,body,r,gkr,π,dec,eq,.inr bad⟩

theorem verifyLaneBytes_sound (p : Nat) (s : CircuitDynamicStatement) (off : Nat)
    (raw : ByteArray) (log : PreChallenge384) (decoder : Scaled384.Decoder)
    (ok : verifyLaneBytes p s off raw = true) :
    LaneCharge p s off raw log decoder ∨
    ∃ w : CircuitDynamicWitness, s.circuit.evalClear gf192RingModel s.pubInputs w.privWires = true ∧
      GoodBatch (bankRecords p 768 w.privWires) ∧
      LaneBank off 9 false w.privWires ∧ LaneBank (off+512) 9 true w.privWires :=
  (verifyLaneBytes_cover p s off raw log decoder ok).imp_right fun ⟨w,_,h⟩ => ⟨w,h⟩

end Aurora.Exec.KeccakGkr384

namespace Aurora.Exec.InCircuitJoinSplit.AuthenticatedPacked
open Aurora.Exec.FieldsSoA Aurora.Exec.Circuit384 Aurora.Exec.KeccakGkr384
open Aurora.Exec.Scaled (Tab)

set_option exponentiation.threshold 512 in
/-- The unindexed Stage-0 ROM bound for a fixed public prefix. The GKR
sumcheck and plane frames are unmasked correctness messages. Full transcript
zero knowledge still requires masking the GKR polynomials. -/
theorem fixed_prefix_tv (x y : Low64) (e : Envelope) (s : CircuitDynamicStatement)
    (a b : CircuitDynamicWitness)
    (ha : ValidCircuitWitness s a = true) (hb : ValidCircuitWitness s b = true)
    (rest : Scaled384.SaltSource) (u : Tab × Tab)
    (hw : ∀ i < s.numWires, u.1 i = a.privWires[i]?.getD gf192Zero)
    {d : Nat} (encode : Scaled.Payload → Fin d)
    (A : ByteArray → Stage0Rom.Test (2^384) (Stage0Rom.domain s d) (2^384))
    {qInit qRo : Nat}
    (budget : ∀ raw, Aurora.Prob.OwlAgility.WithinBudget ⟨qInit,qRo⟩ (A raw)) :
    let obs : Stage0Rom.Distinguisher s d :=
      fun _ π => A (LaneHeader.write x y ++ encodeEnvelope {e with circuit := encodeCircuit384 s π})
    let N := Stage0Rom.count s
    let n := N - Scaled384.stageCount (Scaled.remain s.depth) 2 s.queries
    Aurora.Prob.FinProb.QProb.le (Aurora.Prob.FinProb.SampleDist.tv
      (Stage0Rom.realRo s a rest u encode obs) (Stage0Rom.idealRo s a b rest u encode obs))
      (Aurora.Prob.OwlAgility.roPrfAdvBound (N * (N - 1) / 2 + n * qRo) (2^384)
        Stage0Rom.positive) :=
  KeccakGkr384.fixed_prefix_tv e s a b ha hb rest u hw encode
    (fun raw => A (LaneHeader.write x y ++ raw)) (qInit := qInit) (fun _ => budget _)

set_option exponentiation.threshold 512 in
/-- `fixed_prefix_tv` instantiated with the canonical injective
`Stage0Rom.encodeStage0Row (Scaled.width s.depth)`, eliminating any
unconstrained caller-supplied `encode` parameter. -/
theorem fixed_prefix_tv_stage0Row (x y : Low64) (e : Envelope) (s : CircuitDynamicStatement)
    (a b : CircuitDynamicWitness)
    (ha : ValidCircuitWitness s a = true) (hb : ValidCircuitWitness s b = true)
    (rest : Scaled384.SaltSource) (u : Tab × Tab)
    (hw : ∀ i < s.numWires, u.1 i = a.privWires[i]?.getD gf192Zero)
    (A : ByteArray →
      Stage0Rom.Test (2^384) (Stage0Rom.domain s (Stage0Rom.stage0RowCard (Scaled.width s.depth)))
        (2^384))
    {qInit qRo : Nat}
    (budget : ∀ raw, Aurora.Prob.OwlAgility.WithinBudget ⟨qInit, qRo⟩ (A raw)) :
    let d := Stage0Rom.stage0RowCard (Scaled.width s.depth)
    let encode := Stage0Rom.encodeStage0Row (Scaled.width s.depth)
    let obs : Stage0Rom.Distinguisher s d :=
      fun _ π => A (LaneHeader.write x y ++ encodeEnvelope {e with circuit := encodeCircuit384 s π})
    let N := Stage0Rom.count s
    let n := N - Scaled384.stageCount (Scaled.remain s.depth) 2 s.queries
    Aurora.Prob.FinProb.QProb.le (Aurora.Prob.FinProb.SampleDist.tv
      (Stage0Rom.realRo s a rest u encode obs) (Stage0Rom.idealRo s a b rest u encode obs))
      (Aurora.Prob.OwlAgility.roPrfAdvBound (N * (N - 1) / 2 + n * qRo) (2^384)
        Stage0Rom.positive) :=
  fixed_prefix_tv x y e s a b ha hb rest u hw
    (Stage0Rom.encodeStage0Row (Scaled.width s.depth)) A budget

end Aurora.Exec.InCircuitJoinSplit.AuthenticatedPacked
end
