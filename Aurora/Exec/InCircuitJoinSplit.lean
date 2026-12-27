module

public import Aurora.Exec.InCircuitJoinSplit.Header
public import Aurora.Exec.InCircuitJoinSplit.AmountPorts
public import Aurora.Exec.KeccakGkr384.Wire
public import Aurora.Exec.InCircuitJoinSplit.NoteFootprint

/-!
# Authenticated two-input, two-output Pool5 JoinSplit

The verifier builds a statement from the header, tree depth and opening
profile. The witness contains the private amounts, openings and permutation
traces. No path root or host transaction verdict enters the shell.

Ledger freshness, pending claims, output installation and authentication of
the public flows remain responsibilities of the state transition in Pool5.
-/

set_option autoImplicit false
public section
namespace Aurora.Exec.InCircuitJoinSplit

open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.Circuit384
open Aurora.Exec.PrivateWorkloads Aurora.Proof.ProvableCircuit
open Aurora.Protocol.CustodyAndSettlement

structure Opening where
  vIn0 : UInt64
  vIn1 : UInt64
  vOut0 : UInt64
  vOut1 : UInt64
  in0 : InputOpening
  in1 : InputOpening
  out0 : OutputOpening
  out1 : OutputOpening

/-- All four amounts are shared with the openings. The single root and asset
come from the public header. Each nullifier includes the committed input,
the spending key and the same bounded index used in its path. -/
@[expose] def Relation (d : Nat) (h : Header) (o : Opening) : Prop :=
  h.nf0 ≠ h.nf1 ∧
  o.vIn0.toNat + o.vIn1.toNat + h.pubDeposit.toNat < 2^64 ∧
  o.vIn0.toNat + o.vIn1.toNat + h.pubDeposit.toNat =
    o.vOut0.toNat + o.vOut1.toNat + h.pubWithdraw.toNat + h.relayerFee.toNat ∧
  o.in0.Valid d h.root h.asset h.nf0 o.vIn0 ∧
  o.in1.Valid d h.root h.asset h.nf1 o.vIn1 ∧
  o.out0.Valid h.asset h.cm0 o.vOut0 ∧ o.out1.Valid h.asset h.cm1 o.vOut1

/-- At the ledger depth both paths satisfy the protocol's own path predicate. -/
theorem Relation.verifyPool5Paths {h : Header} {o : Opening} (v : Relation pool5Depth h o) :
    verifyPool5Path o.in0.leafIdx (pool5Commit defaultCompress256 (o.in0.note h.asset o.vIn0))
      h.root o.in0.path = true ∧
    verifyPool5Path o.in1.leafIdx (pool5Commit defaultCompress256 (o.in1.note h.asset o.vIn1))
      h.root o.in1.path = true := by
  obtain ⟨_,_,_,x,y,_⟩ := v
  simp only [verifyPool5Path, Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨x.1,x.2.2.1⟩,⟨y.1,y.2.2.1⟩⟩

@[expose] def fullAuthenticatedJoinSplitCircuit (d : Nat) (h : Header) : ProvableCircuit W :=
  let x := w2NumWires
  let y := x + inputSize d
  let z := y + inputSize d
  { numInputs := 27
    rows := w2JoinSplitCircuit.rows ++ (assetRows h ++ (distinctRows h.nf0 h.nf1 ++
      (inputRows d x 4 h.asset (amountLane 0) ++ (inputRows d y 8 h.asset (amountLane 64) ++
        (outputRows z 12 h.asset (amountLane 128) ++
         outputRows (z+outputSize) 16 h.asset (amountLane 192)))))) }

@[expose] def numWires (d : Nat) :=
  w2NumWires + (inputSize d + (inputSize d + (outputSize + outputSize)))

@[expose] def fullJoinSplitStatement (d : Nat) (h : Header)
    (logQueries : Nat := shippedLogQueries) : CircuitDynamicStatement :=
  { circuit := fullAuthenticatedJoinSplitCircuit d h
    pubInputs := h.inputs
    numWires := numWires d
    logQueries := logQueries }

@[expose] def Opening.wires (o : Opening) (h : Header) : Array W :=
  w2BuildPrivWires o.vIn0 o.vIn1 o.vOut0 o.vOut1 h.pubDeposit h.pubWithdraw h.relayerFee ++
    (inputWires o.in0 h.asset o.vIn0 ++ (inputWires o.in1 h.asset o.vIn1 ++
      (outputWires o.out0 h.asset o.vOut0 ++ outputWires o.out1 h.asset o.vOut1)))

theorem Opening.size {d : Nat} {h : Header} {o : Opening} (valid : Relation d h o) :
    (o.wires h).size = numWires d := by
  have l0 := valid.2.2.2.1.1
  have l1 := valid.2.2.2.2.1.1
  simp only [wires, Array.size_append, w2BuildPrivWires_size, input_size,
    output_size,l0,l1,numWires]

theorem fullAuthenticatedJoinSplitCircuit_sound (d : Nat) (h : Header) (w : Array W)
    (ok : (fullAuthenticatedJoinSplitCircuit d h).evalClear gf192RingModel h.inputs w = true) :
    ∃ o, Relation d h o := by
  have rows : Holds h.inputs w (fullAuthenticatedJoinSplitCircuit d h).rows :=
    (ProvableCircuit.evalClear_iff_rows ..).mp ok
  simp only [fullAuthenticatedJoinSplitCircuit, holds_append, distinct_iff _ h.nf0_pub h.nf1_pub] at rows
  obtain ⟨bal,_,ne,i0,i1,o0,o1⟩ := rows
  obtain ⟨a,b,c,e,bound,eq,ha,hb,hc,he⟩ := w2Amounts_sound _ _ _ _ w
    h.deposit_pub h.withdraw_pub h.fee_pub ((ProvableCircuit.evalClear_iff_rows ..).mpr bal)
  obtain ⟨s0,v0,_⟩ := (input_iff d _ _ _ _ _ (amount_rep _ ha) h.nf0_pub h.root_pub).mp i0
  obtain ⟨s1,v1,_⟩ := (input_iff d _ _ _ _ _ (amount_rep _ hb) h.nf1_pub h.root_pub).mp i1
  obtain ⟨t0,u0,_⟩ := (output_iff _ _ _ _ (amount_rep _ hc) h.cm0_pub).mp o0
  obtain ⟨t1,u1,_⟩ := (output_iff _ _ _ _ (amount_rep _ he) h.cm1_pub).mp o1
  exact ⟨⟨a,b,c,e,s0,s1,t0,t1⟩,ne,bound,eq,v0,v1,u0,u1⟩

theorem fullAuthenticatedJoinSplitCircuit_complete (d : Nat) (h : Header) (o : Opening)
    (valid : Relation d h o) :
    (fullAuthenticatedJoinSplitCircuit d h).evalClear gf192RingModel h.inputs (o.wires h) = true := by
  obtain ⟨ne,bound,eq,v0,v1,u0,u1⟩ := valid
  let w := o.wires h
  have seg : Segment w 0 (o.wires h) := Segment.refl w
  simp only [Opening.wires, segment_append, w2BuildPrivWires_size, input_size, output_size,
    Nat.zero_add, v0.1, v1.1] at seg
  obtain ⟨first,s0,s1,t0,t1⟩ := seg
  have start : ∀ j < 768, w[j]?.getD gf192Zero =
      (w2BuildPrivWires o.vIn0 o.vIn1 o.vOut0 o.vOut1 h.pubDeposit h.pubWithdraw h.relayerFee)[j]?.getD
        gf192Zero := by
    intro j hj
    simpa only [Nat.zero_add] using first j (by rw [w2BuildPrivWires_size]; exact hj)
  obtain ⟨bal,ha,hb,hc,he⟩ := w2Amounts_complete _ _ _ _ _ _ _ _ w h.deposit_pub
    h.withdraw_pub h.fee_pub bound eq start
  apply (ProvableCircuit.evalClear_iff_rows ..).mpr
  change Holds h.inputs w (fullAuthenticatedJoinSplitCircuit d h).rows
  simp only [fullAuthenticatedJoinSplitCircuit, holds_append, distinct_iff _ h.nf0_pub h.nf1_pub]
  exact ⟨(ProvableCircuit.evalClear_iff_rows ..).mp bal, asset_iff h w, ne,
    (input_iff d _ _ _ _ _ (amount_rep _ ha) h.nf0_pub h.root_pub).mpr ⟨o.in0,v0,s0⟩,
    (input_iff d _ _ _ _ _ (amount_rep _ hb) h.nf1_pub h.root_pub).mpr ⟨o.in1,v1,s1⟩,
    (output_iff _ _ _ _ (amount_rep _ hc) h.cm0_pub).mpr ⟨o.out0,u0,t0⟩,
    (output_iff _ _ _ _ (amount_rep _ he) h.cm1_pub).mpr ⟨o.out1,u1,t1⟩⟩

/-- The proof-system exception is the counted knowledge-failure set for this
specific transcript strategy and pre-challenge observation. Its bound is for
the reference tape distribution and includes the explicit proximity loss. -/
theorem fullJoinSplitStatement_accepted_bytes_sound (d : Nat) (h : Header) (logQueries : Nat)
    (raw : ByteArray) (log : PreChallenge384) (candidate : StageDecoder384)
    (ok : verifyCircuitBytes384 (fullJoinSplitStatement d h logQueries) raw = true) :
    let s := fullJoinSplitStatement d h logQueries
    ∃ proof, decodeCircuit384 s raw = some proof ∧
      let a := replayStrategy proof
      let bad := onTape a (knowledgeFailure384 s proof.root log a)
      let draws := grid384 s.circuit.depth fieldCoins
      let loss := proximityError384 s proof.root log a fieldCoins fieldCoins_pos candidate
      (empirical draws (grid384_pos _ _ fieldCoins_pos) bad).le (referenceBudget s loss) ∧
      (circuitTape s proof ∉ draws.filter bad →
        (∃ w, extractCircuitWitness384 s proof.root log = some w ∧ ValidCircuitWitness s w = true) ∧
        ∃ o, Relation d h o) := by
  intro s
  obtain ⟨proof,dec,mass,alt⟩ := verified_branch384 s raw log candidate ok
  refine ⟨proof,dec,mass,?_⟩
  intro off
  obtain ⟨w,ex,valid⟩ := alt.resolve_right off
  exact ⟨⟨w,ex,valid⟩, fullAuthenticatedJoinSplitCircuit_sound d h w.privWires
    (Bool.and_eq_true_iff.mp valid).2⟩

theorem fullJoinSplitStatement_proves (d : Nat) (h : Header) (o : Opening)
    (salt : Digest384) (logQueries : Nat) (valid : Relation d h o)
    (adm : (fullJoinSplitStatement d h logQueries).admitted = true) :
    let s := fullJoinSplitStatement d h logQueries
    let w : CircuitDynamicWitness := ⟨o.wires h,salt⟩
    ValidCircuitWitness s w = true ∧
      ∃ raw, proveCircuitBytes384 s w = some raw ∧ raw.size ≤ Wire.circuitProofBytes s.queries ∧
        verifyCircuitBytes384 s raw = true := by
  intro s w
  have hv : ValidCircuitWitness s w = true := by
    simp only [ValidCircuitWitness, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨adm, Opening.size valid⟩, fullAuthenticatedJoinSplitCircuit_complete d h o valid⟩
  obtain ⟨bs,hp,hs,hv',_⟩ := (proveCircuitBytes384_iff s w).mp hv
  exact ⟨hv,bs,hp,hs,hv'⟩

open Footprint

private theorem twoNotes (a b c e f g d : Nat) :
    a+(b+(c+((e+f*d)+((e+f*d)+(g+g))))) = (a+b+c+e+e+g+g)+(f+f)*d := by
  rw [Nat.add_mul]
  omega

/-- Exact row count and a bound on serialized column lengths. The same
induction also checks every wire and public input address. -/
theorem fullJoinSplit_bounds (d : Nat) (h : Header) :
    Bound (numWires d) (771046 + 80898*d) (117076971 + 12400000*d)
      (fullAuthenticatedJoinSplitCircuit d h).rows := by
  let n := numWires d
  let x := w2NumWires
  let y := x + inputSize d
  let z := y + inputSize d
  have size : n = x + (inputSize d + (inputSize d + (outputSize + outputSize))) := rfl
  have start : x = 768 := rfl
  have pre : 768 ≤ n := by omega
  have a := balance_bound pre
  have b := pin_bound (constHash_ok n h.asset) (off := 23) (by decide)
  have c := distinct_bound n h.nf0 h.nf1
  have i := input_bound (off := x) (slot := 4) d h.asset
    (amount_ok (w := n) (off := 0) (by omega)) (by omega) (by decide)
  have j := input_bound (off := y) (slot := 8) d h.asset
    (amount_ok (w := n) (off := 64) (by omega)) (by omega) (by decide)
  have k := output_bound (off := z) (slot := 12) h.asset
    (amount_ok (w := n) (off := 128) (by omega)) (by omega) (by decide)
  have l := output_bound (off := z+outputSize) (slot := 16) h.asset
    (amount_ok (w := n) (off := 192) (by omega)) (by omega) (by decide)
  have all := a.append (b.append (c.append (i.append (j.append (k.append l)))))
  exact ⟨all.fits, all.len.trans (twoNotes 777 4 1 269416 40449 115716 d),
    Nat.le_trans all.words (Nat.le_of_eq (twoNotes 1048576 1100 23 40605560 6200000 17408076 d))⟩

/-- The ordinary depth-16 Pool5 tree and all shorter test trees fit the
typed verifier's bank, serialization and opening budgets. -/
theorem fullJoinSplitStatement_admitted (d : Nat) (h : Header) (q : Nat)
    (hd : d ≤ pool5Depth) (hq : q ≤ shippedLogQueries) :
    (fullJoinSplitStatement d h q).admitted = true := by
  let s := fullJoinSplitStatement d h q
  have b := fullJoinSplit_bounds d h
  have len : s.circuit.rows.length = 771046 + 80898*d := b.len
  have count : rowsWordCount s.circuit.rows ≤ 117076971 + 12400000*d := b.words
  have wires : s.numWires = 770880 + 78850*d := by
    simp only [s, fullJoinSplitStatement, numWires, inputSize, outputSize, pathSize, w2NumWires]
    omega
  have inputs : s.pubInputs.size = 27 := h.inputs_size
  have shell : (s.shell.flatMap publicOpWords).length = 0 := rfl
  have width : s.circuit.numInputs = 27 := rfl
  have budget : s.logQueries ≤ shippedLogQueries := hq
  have bank : CircuitDynamicStatement.maxBank = 2097082 := by decide
  have maxWords : CircuitDynamicStatement.maxWords = 536870912 := by decide
  change d ≤ 16 at hd
  change s.admitted = true
  simp only [CircuitDynamicStatement.admitted, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨inputs.trans width.symm, by omega, by omega, by omega⟩, ?_⟩, rfl⟩,
    ?_⟩, budget⟩
  · rw [inputs]
    exact b.fits
  · rw [CircuitDynamicStatement.words_length]
    omega

theorem fullJoinSplitStatement_complete (d : Nat) (h : Header) (o : Opening)
    (salt : Digest384) (q : Nat) (hd : d ≤ pool5Depth) (hq : q ≤ shippedLogQueries)
    (valid : Relation d h o) :
    let s := fullJoinSplitStatement d h q
    let w : CircuitDynamicWitness := ⟨o.wires h,salt⟩
    ValidCircuitWitness s w = true ∧
      ∃ raw, proveCircuitBytes384 s w = some raw ∧ raw.size ≤ Wire.circuitProofBytes s.queries ∧
        verifyCircuitBytes384 s raw = true :=
  fullJoinSplitStatement_proves d h o salt q valid (fullJoinSplitStatement_admitted d h q hd hq)

/-- The injective preimage used by the transcript distinguishes the entire
header as well as the opening budget and the number of Merkle levels. -/
theorem fullJoinSplitStatement_words_injective {d e q r : Nat} {h k : Header}
    (a : (fullJoinSplitStatement d h q).admitted = true)
    (b : (fullJoinSplitStatement e k r).admitted = true)
    (same : (fullJoinSplitStatement d h q).words = (fullJoinSplitStatement e k r).words) :
    d = e ∧ h = k ∧ q = r := by
  have eq := CircuitDynamicStatement.words_injective a b same
  have lengths := congrArg (fun s => s.circuit.rows.length) eq
  change (fullAuthenticatedJoinSplitCircuit d h).rows.length =
    (fullAuthenticatedJoinSplitCircuit e k).rows.length at lengths
  rw [(fullJoinSplit_bounds d h).len, (fullJoinSplit_bounds e k).len] at lengths
  exact ⟨by omega, Header.inputs_injective (congrArg CircuitDynamicStatement.pubInputs eq),
    congrArg CircuitDynamicStatement.logQueries eq⟩

/-- Reusing accepted bytes with a different public statement exhibits
distinct serialized messages with the same six-word statement digest. -/
theorem fullJoinSplitStatement_accepted_bytes_binding {d e q r : Nat} {h k : Header}
    {raw : ByteArray}
    (a : verifyCircuitBytes384 (fullJoinSplitStatement d h q) raw = true)
    (b : verifyCircuitBytes384 (fullJoinSplitStatement e k r) raw = true) :
    let s := fullJoinSplitStatement d h q
    let t := fullJoinSplitStatement e k r
    (d = e ∧ h = k ∧ q = r) ∨ (s.words ≠ t.words ∧ s.digest = t.digest) := by
  intro s t
  by_cases eq : s.words = t.words
  · obtain ⟨_,_,_,hs,_⟩ := circuit_wire_opening s raw a
    obtain ⟨_,_,_,ht,_⟩ := circuit_wire_opening t raw b
    exact .inl (fullJoinSplitStatement_words_injective hs ht eq)
  · exact .inr ⟨eq, verifyCircuitBytes384_digest_unique s t raw a b⟩

/-- Use the requested prefix of the canonical two-leaf fixture. This constructs
the public checkpoint for a smaller tree without changing either leaf index. -/
@[expose] def sample (d : Nat) : Option (Header × Opening) :=
  let tx := joinSplit
  match tx.inputs, tx.outputs with
  | [a,b], [(c,cm0),(e,cm1)] =>
    let root := pool5QuadRoot a.leafIdx (pool5Commit defaultCompress256 a.note) (a.path.take d)
    some (⟨root,tx.assetId,a.nullifier,b.nullifier,cm0,cm1,
        UInt64.ofNat tx.publicDeposit,UInt64.ofNat tx.publicWithdraw,UInt64.ofNat tx.relayerFee⟩,
      ⟨a.note.amount,b.note.amount,c.amount,e.amount,
       ⟨a.spendKey,a.note.salt,a.leafIdx,a.path.take d⟩,
       ⟨b.spendKey,b.note.salt,b.leafIdx,b.path.take d⟩,⟨c.owner,c.salt⟩,⟨e.owner,e.salt⟩⟩)
  | _, _ => none

/-! ## The packed permutation and balance check

The header and all four amount lanes participate in this check. The
unmasked transcript is intended for public fixtures. This component
does not replace the authenticated note and path checks above.
-/

namespace Packed
open Aurora.Exec.KeccakGkr384
open Aurora.Proof.JaggedLayout (toNatBits_lt_two_pow)

@[expose] def calls (d : Nat) : Nat := 20+2*d
@[expose] def exponent (d : Nat) := circuitDepth (calls d)
@[expose] def width (d : Nat) := 2^(exponent d)

theorem width_bounds (d : Nat) (hd : d ≤ pool5Depth) :
    calls d ≤ width d ∧ width d ≤ 64 := by
  change d ≤ 16 at hd
  have fit : calls d ≤ 2^6 := by unfold calls; omega
  exact ⟨circuitDepth_fits _, Nat.pow_le_pow_right (by decide) (circuitDepth_minimal fit)⟩

@[expose] def batch (d : Nat) (h : Header) (o : Opening) : List KState :=
  inputPorts o.in0 h.asset o.vIn0 ++ (inputPorts o.in1 h.asset o.vIn1 ++
    (outputPorts o.out0 h.asset o.vOut0 ++ (outputPorts o.out1 h.asset o.vOut1 ++
      List.replicate (width d - calls d) zeroKState)))

theorem batch_size {d : Nat} {h : Header} {o : Opening} (valid : Relation d h o) :
    (batch d h o).length = width d := by
  have hfit : 20+2*d ≤ width d := circuitDepth_fits _
  simp only [batch, List.length_append, inputPorts_length, outputPorts_length,
    valid.2.2.2.1.1, valid.2.2.2.2.1.1, List.length_replicate, calls]
  omega

@[expose] def statement (d : Nat) (h : Header) (q : Nat := shippedLogQueries) :
    CircuitDynamicStatement :=
  { circuit := {numInputs := 27
                rows := amountPortRows d ++ (w2JoinSplitCircuit.rows ++
                  (assetRows h ++ distinctRows h.nf0 h.nf1))}
    pubInputs := h.inputs
    numWires := 768 + 17*width d
    logQueries := q }

@[expose] def wires (d : Nat) (h : Header) (o : Opening) : Array W :=
  w2BuildPrivWires o.vIn0 o.vIn1 o.vOut0 o.vOut1 h.pubDeposit h.pubWithdraw h.relayerFee ++
    packedPorts (batch d h o)

theorem layout (d : Nat) (h : Header) (q : Nat) (hd : d ≤ pool5Depth)
    (hq : q ≤ shippedLogQueries) :
    let s := statement d h q
    s.admitted = true ∧ s.circuit.rows.length = 786 ∧ s.words.length ≤ 1051000 := by
  intro s
  obtain ⟨lo,hi⟩ := width_bounds d hd
  have hw : s.numWires = 768 + 17*width d := rfl
  have all := (amountPort_bound (n := s.numWires) d (by unfold calls at lo; omega)).append
    ((balance_bound (w := s.numWires) (by omega)).append
      ((pin_bound (constHash_ok s.numWires h.asset) (off := 23) (by decide)).append
        (distinct_bound s.numWires h.nf0 h.nf1)))
  have len : s.circuit.rows.length = 786 := all.len
  have count : rowsWordCount s.circuit.rows ≤ 1050799 := all.words
  have shell : (s.shell.flatMap publicOpWords).length = 0 := rfl
  have inputs : s.pubInputs.size = 27 := h.inputs_size
  have words : s.words.length ≤ 1051000 := by rw [CircuitDynamicStatement.words_length]; omega
  have mw : CircuitDynamicStatement.maxWords = 536870912 := by decide
  have mb : CircuitDynamicStatement.maxBank = 2097082 := by decide
  refine ⟨?_,len,words⟩
  simp only [CircuitDynamicStatement.admitted, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨inputs,by omega,by omega,by omega⟩,?_⟩,rfl⟩,by omega⟩,hq⟩
  rw [inputs]
  exact all.fits

private theorem segment_good {n : Nat} {priv : Array W} {xs : List KState}
    (len : xs.length = 2^n) (seg : Segment priv 768 (packedPorts xs)) :
    GoodBatch (bankRecords n 768 priv) := by
  intro j
  have hj : cubeIndex j < xs.length := len.symm ▸ toNatBits_lt_two_pow j
  have hit : bankRecords n 768 priv j = pack xs[cubeIndex j] (keccakF1600 xs[cubeIndex j]) := by
    apply Array.ext
    · rw [bankRecords_size,pack_size]
    · intro i hi hi'
      rw [bankRecords_size] at hi
      have get := bankRecords_get 768 priv j i hi
      rw [Nat.add_assoc,seg _ (by rw [packedPorts_size]; omega),packedPorts_get _ _ _ hj hi,
        Array.getElem?_eq_getElem hi', Option.getD_some] at get
      rw [Array.getElem?_eq_getElem (by rwa [bankRecords_size]),Option.getD_some] at get
      exact get
  simp only [readBatch, hit, unpack_pack, Bool.false_eq_true, ↓reduceIte]

theorem witness (d : Nat) (h : Header) (o : Opening) (q : Nat) (salt : Digest384)
    (hd : d ≤ pool5Depth) (hq : q ≤ shippedLogQueries) (valid : Relation d h o) :
    let w : CircuitDynamicWitness := ⟨wires d h o,salt⟩
    ValidCircuitWitness (statement d h q) w = true ∧
      GoodBatch (bankRecords (exponent d) 768 w.privWires) := by
  intro w
  have size : w.privWires.size = (statement d h q).numWires := by
    simp only [w,wires,Array.size_append,w2BuildPrivWires_size,packedPorts_size,batch_size valid]
    rfl
  have seg : Segment w.privWires 0 (wires d h o) := Segment.refl _
  rw [wires,segment_append,Nat.zero_add,w2BuildPrivWires_size] at seg
  refine ⟨?_,segment_good (batch_size valid) seg.2⟩
  obtain ⟨ne,bound,eq,x,y,_⟩ := valid
  obtain ⟨bal,ha,hb,hc,he⟩ := w2Amounts_complete _ _ _ _ _ _ _ _ w.privWires
    h.deposit_pub h.withdraw_pub h.fee_pub bound eq (fun i hi => by
      simpa only [Nat.zero_add] using seg.1 i (by rw [w2BuildPrivWires_size]; exact hi))
  simp only [ValidCircuitWitness, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨(layout d h q hd hq).1,size⟩,(ProvableCircuit.evalClear_iff_rows ..).mpr ?_⟩
  change Holds h.inputs w.privWires (statement d h q).circuit.rows
  simp only [statement, holds_append, distinct_iff _ h.nf0_pub h.nf1_pub]
  exact ⟨amountPort_complete _ _ _ ha hb hc he o.in0 o.in1 o.out0 o.out1 h.asset x.1 y.1
    (List.replicate (width d - calls d) zeroKState) seg.2,
    (ProvableCircuit.evalClear_iff_rows ..).mp bal,asset_iff _ _,ne⟩

@[expose] def prove (d : Nat) (h : Header) (o : Opening) (salt : Digest384)
    (q : Nat := shippedLogQueries) : Option ByteArray :=
  proveSharedBytes (exponent d) (statement d h q) 768 ⟨wires d h o,salt⟩

@[expose] def verify (d : Nat) (h : Header) (raw : ByteArray) (q : Nat := shippedLogQueries) :
    Bool := decide (d ≤ pool5Depth) && (decide (q ≤ shippedLogQueries) && verifySharedBytes (exponent d) (statement d h q) 768 raw)

theorem complete (d : Nat) (h : Header) (o : Opening) (salt : Digest384) (q : Nat)
    (hd : d ≤ pool5Depth) (hq : q ≤ shippedLogQueries) (valid : Relation d h o) :
    ∃ raw, prove d h o salt q = some raw ∧ verify d h raw q = true := by
  have hw := witness d h o q salt hd hq valid
  obtain ⟨_,len,words⟩ := layout d h q hd hq
  have room : CircuitDynamicStatement.maxBank = 2097082 := by decide
  have budget : CircuitDynamicStatement.maxWords = 536870912 := by decide
  have high : 2^(exponent d) ≤ 64 := (width_bounds d hd).2
  obtain ⟨bs,pr,ok⟩ := proveSharedBytes_complete _ _ _ _ hw.1 (Nat.le_refl _)
    (by omega) (by omega) hw.2
  exact ⟨bs,pr,Bool.and_eq_true_iff.mpr ⟨decide_eq_true hd,Bool.and_eq_true_iff.mpr ⟨decide_eq_true hq,ok⟩⟩⟩

theorem accepted (d : Nat) (h : Header) (raw : ByteArray) (q : Nat)
    (log : PreChallenge384) (decoder : Scaled384.Decoder) (ok : verify d h raw q = true) :
    d ≤ pool5Depth ∧ Covered (exponent d) (statement d h q) 768 raw log decoder :=
  ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1,
    verifySharedBytes_sound _ _ _ _ log decoder (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).2⟩

private theorem identify {d e q r : Nat} {h k : Header}
    (eq : statement d h q = statement e k r) : d = e ∧ h = k ∧ q = r := by
  let index := fun s : CircuitDynamicStatement =>
    (s.circuit.rows[1]?.map fun row => row.left.wires.head?.map Prod.fst)
  have i : some (some (768 + 17 * (7+d+1))) = some (some (768 + 17 * (7+e+1))) :=
    congrArg index eq
  simp only [Option.some.injEq] at i
  exact ⟨by omega, Header.inputs_injective (congrArg CircuitDynamicStatement.pubInputs eq),
    congrArg CircuitDynamicStatement.logQueries eq⟩

theorem binding {d e q r : Nat} {h k : Header} {raw : ByteArray}
    (a : verify d h raw q = true) (b : verify e k raw r = true) :
    let s := statement d h q
    let t := statement e k r
    (d = e ∧ h = k ∧ q = r) ∨ (s.words ≠ t.words ∧ s.digest = t.digest) := by
  intro s t
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at a b
  by_cases eq : s.words = t.words
  · exact .inl (identify (CircuitDynamicStatement.words_injective
      (layout _ _ _ a.1 a.2.1).1 (layout _ _ _ b.1 b.2.1).1 eq))
  · exact .inr ⟨eq,verifySharedBytes_digest a.2.2 b.2.2⟩

end Packed

end Aurora.Exec.InCircuitJoinSplit
end
