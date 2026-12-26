module

public import Aurora.Exec.Workloads
public import Aurora.Exec.CircuitWire
public import Aurora.Exec.CircuitExample
public import Aurora.Exec.PrivateWorkloads
import all Aurora.Exec.PrivateWorkloads
import all Aurora.Exec.FieldsSoA.GF64AndGF192
public import Aurora.Exec.CircuitSecurity
public import Aurora.Exec.CircuitStatementCodec

/-!
# Shipped workloads as statements of the dynamic circuit proof

Every shipped workload (`w1`, `w2`, `w3`, `factor`) compiles directly to one
`CircuitDynamicStatement` over `GF192Word`, proved by `aurora-prove` with the
salted two-table dynamic circuit prover and checked by `aurora-verify` from
the public statement and proof bytes alone:

1. **`w1PrivateCase` (`384` private wires, `388` rows)**:
   Secret 64-bit RV64 register `r0` executing `XORI; ANDI; ADDI` against
   public `(immXor, immAnd, immAdd, outReg)` via `w1PrivateIsaCircuit`, with
   `r0` committed strictly inside `witness.privWires` and omitted from
   `pubInputs` (`w1Statement_proves`, `w1PrivateCase_proves`,
   `w1Statement_accepted_bytes_sound`).
2. **`w2PrivateCase` (`768` private wires, `777` rows)**:
   - R1CS rows (`w2JoinSplitCircuit`): four secret 64-bit `Pool5` note amounts
     `(vIn0, vIn1, vOut0, vOut1)` proved in `[0, 2^64)` with exact
     non-overflowing `ℕ` balance `vIn0 + vIn1 + pubDeposit = vOut0 + vOut1 +
     pubWithdraw + relayerFee` against `pubInputs[20..22]`;
   - Outer shell (`w2Shell`): authenticated `Pool5` Merkle root boundary checks
     (`pathRoot0 = root ∧ pathRoot1 = root`);
   - Statement transcript header (`w2Statement.words` / `.digest`): commits all
     23 `pubInputs` words (`root, nf0, nf1, cm0, cm1, pubDeposit, pubWithdraw,
     relayerFee`), both Merkle path roots, and `logQueries` injectively
     (`w2Statement_words_injective`, `w2Statement_proves`,
     `w2PrivateCase_proves`, `w2Statement_accepted_bytes_sound`).
     The circuit relates the four amounts to the three public value words
     only: it does not open `nf0`, `nf1`, `cm0`, `cm1` or a Merkle path, and
     the two shell checks compare public digests.
3. **`w3PrivateCase` (`3,216` private wires, `3,228` rows)**:
   Secret 32-weight OCP MX v1.0 §5.3.3 E2M1 MXFP4 block `wBlock` contracted
   with public activation block `xBlock`, scaled, and proved equal to
   `roundEven (dot32Unscaled xBlock wBlock * scale) 8` via `w3Mxfp4Circuit`
   (`w3PrivateCase_proves`, `w3Statement_accepted_bytes_sound`). The header
   carries `scale` and `q + 65536` in one word each, so a claim outside
   `w3InRange` compiles to a statement no receiver admits
   (`w3Statement_admitted`, `w3Statement_out_of_range_rejected`,
   `w3PubInputs_aliases`).

The words of an admitted statement name it (`CircuitDynamicStatement.words_injective`),
so each workload's header determines its public parameters
(`w1Statement_words_injective`, `w2Statement_words_injective`,
`w3Statement_words_injective`), and one proof byte string is accepted under
one statement digest (`verifyCircuitBytes384_digest_unique`).

`receiverCase` and `receiverCase_proves` remain available for deterministic
public-cell two-stratum receiver compilation (`Aurora.Exec.AprofContract`),
and `factorCase` supplies the 2-wire extension-field factorization statement.
-/

set_option autoImplicit false
public section

namespace Aurora.Exec

open Aurora.Prelude Aurora.Core.Syntax Aurora.Target.Receiver
open Aurora.Protocol.CustodyAndSettlement
open Aurora.Proof.OcpMxfp4AndTopK
open Aurora.Exec.KeccakDuplexMerkle
open Aurora.Exec.Circuit384 Aurora.Exec.FieldsSoA
open Aurora.Proof.ProvableCircuit
open Aurora.Exec.PrivateWorkloads

structure WorkloadCase where
  statement : CircuitDynamicStatement
  witness : CircuitDynamicWitness

/-- `none` when the host run failed its own checks or the program is not
well scoped. `logQueries` selects the opening profile of the statement. -/
@[expose] def receiverCase (e : Execution) (salt : Digest384)
    (logQueries : Nat := shippedLogQueries) : Option WorkloadCase :=
  if e.ok then
    (ofReceiver e.receiver e.inputs (countMulOps e.constraints) logQueries).map fun s =>
      ⟨s, receiverWitness e.receiver e.inputs salt⟩
  else none

/-! ## 1. Canonical Private-Witness Dynamic Statements & Workload Cases -/

/-- Public dynamic circuit statement for the 384-wire private 64-bit RV64
staged ISA block (`XORI; ANDI; ADDI`), exposing only `(immXor, immAnd, immAdd, outReg)`. -/
@[expose] def w1Statement (immXor immAnd immAdd outReg : UInt64)
    (logQueries : Nat := shippedLogQueries) : CircuitDynamicStatement :=
  { circuit := w1PrivateIsaCircuit
    pubInputs := w1PubInputs immXor immAnd immAdd outReg
    numWires := w1NumWires
    shell := []
    logQueries := logQueries }

/-- Canonical private-witness `w1` workload case: secret RV64 register
`r0 = 0x123456789abcdeff` (strictly in `witness.privWires`, never in `pubInputs`),
public immediates `(37, 0xF0F0F0F0F0F0F0F0, 1011)`, and public output `outReg`. -/
@[expose] def w1PrivateCase (salt : Digest384)
    (logQueries : Nat := shippedLogQueries) : WorkloadCase :=
  let r0 : UInt64 := 0x123456789abcdeff
  let immXor : UInt64 := 37
  let immAnd : UInt64 := 0xF0F0F0F0F0F0F0F0
  let immAdd : UInt64 := 1011
  let outReg : UInt64 := (((r0 ^^^ immXor) &&& immAnd) + immAdd)
  { statement := w1Statement immXor immAnd immAdd outReg logQueries
    witness := ⟨w1BuildPrivWires r0 immXor immAnd immAdd, salt⟩ }

/-- 23-word public `Pool5` JoinSplit header (`root`, `nf0`, `nf1`, `cm0`, `cm1`,
`pubDeposit`, `pubWithdraw`, `relayerFee`), containing zero secret note amounts. -/
@[expose] def w2PubInputs (root nf0 nf1 cm0 cm1 : Hash256)
    (pubDeposit pubWithdraw relayerFee : UInt64) : Array GF192Word :=
  ((hashWords root ++ hashWords nf0 ++ hashWords nf1 ++ hashWords cm0 ++ hashWords cm1 ++
    [pubDeposit, pubWithdraw, relayerFee]).map laneWord).toArray

/-- Authenticated `Pool5` Merkle root boundary checks for the two JoinSplit inputs. -/
@[expose] def w2Shell (root pathRoot0 pathRoot1 : Hash256) : List ShellOp :=
  [.checkBoundary .authenticatedInput root pathRoot0,
   .checkBoundary .authenticatedInput root pathRoot1]

/-- Public dynamic circuit statement for the 768-wire private `Pool5` JoinSplit
non-overflowing value conservation relation and authenticated Merkle root shell. -/
@[expose] def w2Statement (root nf0 nf1 cm0 cm1 : Hash256)
    (pubDeposit pubWithdraw relayerFee : UInt64)
    (pathRoot0 pathRoot1 : Hash256)
    (logQueries : Nat := shippedLogQueries) : CircuitDynamicStatement :=
  { circuit := w2JoinSplitCircuit
    pubInputs := w2PubInputs root nf0 nf1 cm0 cm1 pubDeposit pubWithdraw relayerFee
    numWires := w2NumWires
    shell := w2Shell root pathRoot0 pathRoot1
    logQueries := logQueries }

/-- Build a private-witness `Pool5` JoinSplit `WorkloadCase` from a host
`Pool5JoinSplitTx`, checking the host `Pool5` ledger transition, placing the
four 64-bit note amounts strictly in `witness.privWires`, and exposing only the
23-word public header and authenticated `Pool5` Merkle root shell checks. -/
@[expose] def w2PrivateCaseOfTx (tx : Pool5JoinSplitTx) (salt : Digest384)
    (logQueries : Nat := shippedLogQueries) : Option WorkloadCase :=
  match tx.inputs, tx.outputs with
  | [x, y], [(cNote, cm0), (dNote, cm1)] =>
    let a := pool5Commit keccakCompress256 x.note
    let b := pool5Commit keccakCompress256 y.note
    let z := zeroHash256
    let siblings := emptySiblings (pool5Depth - 1) (pool5QuadHash z z z z)
    let root := pool5QuadRoot 0 (pool5QuadHash a b z z) siblings
    let newRoot := pool5QuadRoot 0 (pool5QuadHash a b cm0 cm1) siblings
    let sender := keccakLeafHash256 #[jsRouteTag, 74]
    let n : PendingNote := ⟨0, keccakCompress256 a x.spendKey, keccakCompress256 a sender,
      pool5SpendTag keccakCompress256 x.spendKey 0⟩
    let ledger : NullifierLedger := ⟨root, fun _ => false, 604800,
      fun cm => if cm == a then some n else none, 2⟩
    let total := listSumNat tx.inValues + tx.publicDeposit
    let used := listSumNat tx.outValues + tx.publicWithdraw + tx.relayerFee
    let ok := match applyPool5JoinSplit ledger tx,
        spendNoteWithPath keccakCompress256 ledger a (.senderReclaim sender) with
      | some paid, some reclaimed =>
        paid.root == newRoot && paid.nextLeaf == 4 && paid.spent x.nullifier && paid.spent y.nullifier &&
        reclaimed.spent x.nullifier && (applyPool5JoinSplit reclaimed tx).isNone &&
        (spendNoteWithPath keccakCompress256 paid a (.senderReclaim sender)).isNone
      | _, _ => false
    if ok && total == used then
      let pubDep := UInt64.ofNat tx.publicDeposit
      let pubWit := UInt64.ofNat tx.publicWithdraw
      let fee := UInt64.ofNat tx.relayerFee
      some
        { statement := w2Statement root x.nullifier y.nullifier cm0 cm1
            pubDep pubWit fee
            (pool5QuadRoot x.leafIdx a x.path)
            (pool5QuadRoot y.leafIdx b y.path)
            logQueries
          witness := ⟨w2BuildPrivWires x.note.amount y.note.amount cNote.amount dNote.amount
            pubDep pubWit fee, salt⟩ }
    else none
  | _, _ => none

/-- Canonical private-witness `w2` JoinSplit workload case instantiated on `joinSplit`. -/
@[expose] def w2PrivateCase (salt : Digest384)
    (logQueries : Nat := shippedLogQueries) : Option WorkloadCase :=
  w2PrivateCaseOfTx joinSplit salt logQueries

/-- Pack a 32-lane E2M1 palette nibble vector (`xNib` / `wNib`) into its
canonical 17-byte OCP MX v1.0 §5.3.3 block (`scale = 128`). -/
@[expose] def ocpBlockOfPaletteNibs (nib : Fin 32 → Fin 16) : OcpMxBlock17 :=
  let digit := fun i : Fin 32 => (paletteToOcp (nib i)).val
  ⟨Vector.ofFn fun i : Fin 16 =>
    UInt8.ofNat (digit ⟨2 * i.val, by omega⟩ + 16 * digit ⟨2 * i.val + 1, by omega⟩), 128⟩

/-- The claims a `w3` header can carry: `w3PubInputs` writes `scale` and
`q + 65536` in one word each, and the circuit reads four bits of the first
and eighteen of the second. -/
@[expose] def w3InRange (scale : Nat) (q : Int) : Bool :=
  decide (scale < 16 ∧ -65536 ≤ q ∧ q + 65536 < 2 ^ 18)

/-- A shell no receiver admits: its two boundary digests differ. -/
@[expose] def refusedShell : List ShellOp :=
  [.checkBoundary .committedCell ⟨0,0,0,0⟩ ⟨1,0,0,0⟩]

/-- Empty for a claim the header can carry. Outside `w3InRange` the header
words of `(scale, q)` coincide with those of another claim (`UInt64.ofNat`
wraps, `Int.toNat` clamps), so the statement is made unadmittable. -/
@[expose] def w3Shell (scale : Nat) (q : Int) : List ShellOp :=
  if w3InRange scale q then [] else refusedShell

/-- Public dynamic circuit statement for the 3,216-wire private 32-weight OCP
E2M1 MXFP4 dot-product and round-to-even quantization relation. -/
@[expose] def w3Statement (xBlock : OcpMxBlock17) (scale : Nat) (q : Int)
    (logQueries : Nat := shippedLogQueries) : CircuitDynamicStatement :=
  { circuit := w3Mxfp4Circuit
    pubInputs := w3PubInputs (packBlockHalf xBlock false) (packBlockHalf xBlock true) scale q
    numWires := w3NumWires
    shell := w3Shell scale q
    logQueries := logQueries }

/-- Canonical private-witness `w3` MXFP4 workload case: public activation block
`xBlock` (from `xNib`), secret 32-weight block `wBlock` (from `wNib`, strictly
in `witness.privWires`, never in `pubInputs`), `scale = 3`, and quantized dot
output `q = roundEven (dot32Unscaled xBlock wBlock * 3) 8`. -/
@[expose] def w3PrivateCase (salt : Digest384)
    (logQueries : Nat := shippedLogQueries) : WorkloadCase :=
  let xBlock := ocpBlockOfPaletteNibs xNib
  let wBlock := ocpBlockOfPaletteNibs wNib
  let scale : Nat := 3
  let q : Int := roundEven (dot32Unscaled xBlock wBlock * Int.ofNat scale) 8
  { statement := w3Statement xBlock scale q logQueries
    witness := ⟨w3BuildPrivWires xBlock wBlock scale, salt⟩ }

/-- Route the three shipped workload IDs directly to their bit-decomposed
private-witness dynamic circuit statements (`384`, `768`, and `3,216` private wires). -/
@[expose] def workloadCase (w : ExecWorkloadId) (salt : Digest384)
    (logQueries : Nat := shippedLogQueries) : Option WorkloadCase :=
  match w with
  | .w1StagedIsaBlock => some (w1PrivateCase salt logQueries)
  | .w2JoinSplit => w2PrivateCase salt logQueries
  | .w3Mxfp4MicroBlock => some (w3PrivateCase salt logQueries)

/-- Two secret factors with a public product and sum. -/
@[expose] def factorCase (salt : Digest384) (logQueries : Nat := shippedLogQueries) :
    WorkloadCase :=
  let a : GF192Word := ⟨0x1234,0x77,0x5⟩
  let b : GF192Word := ⟨0xbeef,0x1,0x9⟩
  ⟨{ factorStatement (gf192MulExec a b) (gf192AddExec a b) ⟨1,2,3,4⟩ with
      logQueries := logQueries }, ⟨#[a,b],salt⟩⟩

/-- For every execution, salt and profile: the prover returns bytes exactly
when the statement is admitted and the receiver constraints hold on the
public cells, and those bytes pass the witness-free byte verifier within the
profile's size bound. Nothing about a particular workload is evaluated here. -/
theorem receiverCase_proves (e : Execution) (salt : Digest384) (k : Nat) (c : WorkloadCase)
    (built : receiverCase e salt k = some c) :
    (c.statement.admitted = true ∧
        (evalVProg gf192RingModel e.inputs.toList e.constraints).2 = true) ↔
      ∃ raw, proveCircuitBytes384 c.statement c.witness = some raw ∧
        raw.size ≤ Wire.circuitProofBytes c.statement.queries ∧
        verifyCircuitBytes384 c.statement raw = true := by
  unfold receiverCase at built
  split at built
  · cases h : ofReceiver e.receiver e.inputs (countMulOps e.constraints) k with
    | none => rw [h] at built; cases built
    | some s =>
      rw [h, Option.map_some] at built
      cases built
      refine (valid_receiverWitness e.receiver e.inputs _ s salt h).symm.trans ?_
      constructor
      · intro valid
        obtain ⟨raw,issued,cap,ok,_⟩ := (proveCircuitBytes384_iff s _).mp valid
        exact ⟨raw,issued,cap,ok⟩
      · rintro ⟨raw,issued,_,_⟩
        unfold proveCircuitBytes384 proveCircuitDynamic384 at issued
        split at issued
        · assumption
        · contradiction
  · cases built

/-! ## 2. Mechanized End-to-End Witness & Byte-Verifier Soundness Theorems -/

/-- Universal witness-validity soundness for `w1Statement`: any valid witness
for arbitrary public `(immXor, immAnd, immAdd, outReg)` extracts a 64-bit RV64
register `r0 : UInt64` satisfying `(((r0 ^^^ immXor) &&& immAnd) + immAdd) = outReg`. -/
theorem w1Statement_valid_sound (immXor immAnd immAdd outReg : UInt64)
    (logQueries : Nat) (w : CircuitDynamicWitness)
    (valid : ValidCircuitWitness (w1Statement immXor immAnd immAdd outReg logQueries) w = true) :
    let s := w1Statement immXor immAnd immAdd outReg logQueries
    let r0 : UInt64 := UInt64.ofNat (bitsEvalNat 64 (fun j => affWire j) s.pubInputs w.privWires)
    s.admitted = true ∧
    w.privWires.size = w1NumWires ∧
    (((r0 ^^^ immXor) &&& immAnd) + immAdd) = outReg := by
  intro s r0
  simp only [ValidCircuitWitness, Bool.and_eq_true, decide_eq_true_eq] at valid
  exact ⟨valid.1.1, valid.1.2,
    w1PrivateIsaCircuit_sound immXor immAnd immAdd outReg w.privWires valid.2⟩

/-- Universal byte-verifier soundness for `w1Statement`: any proof byte array
accepted by `verifyCircuitBytes384` either falls in the explicitly bounded
bad-tape set (`≤ referenceBudget s loss`) or extracts a `w1NumWires`-wire
witness decoding a 64-bit RV64 register `r0` whose staged `XORI; ANDI; ADDI`
execution equals `outReg`. -/
theorem w1Statement_accepted_bytes_sound (immXor immAnd immAdd outReg : UInt64)
    (logQueries : Nat) (raw : ByteArray) (log : PreChallenge384) (candidate : StageDecoder384)
    (ok : verifyCircuitBytes384 (w1Statement immXor immAnd immAdd outReg logQueries) raw = true) :
    let s := w1Statement immXor immAnd immAdd outReg logQueries
    ∃ p, decodeCircuit384 s raw = some p ∧
      let a := replayStrategy p
      let bad := onTape a (knowledgeFailure384 s p.root log a)
      let draws := grid384 s.circuit.depth fieldCoins
      let loss := proximityError384 s p.root log a fieldCoins fieldCoins_pos candidate
      (empirical draws (grid384_pos _ _ fieldCoins_pos) bad).le (referenceBudget s loss) ∧
      (circuitTape s p ∉ draws.filter bad →
        ∃ w, extractCircuitWitness384 s p.root log = some w ∧ ValidCircuitWitness s w = true ∧
          let r0 : UInt64 := UInt64.ofNat (bitsEvalNat 64 (fun j => affWire j) s.pubInputs w.privWires)
          w.privWires.size = w1NumWires ∧
          (((r0 ^^^ immXor) &&& immAnd) + immAdd) = outReg) := by
  intro s
  obtain ⟨p, hd, mass, alt⟩ := verified_branch384 s raw log candidate ok
  refine ⟨p, hd, mass, ?_⟩
  intro off
  obtain ⟨w, he, hv⟩ := alt.resolve_right off
  obtain ⟨_, hSz, hIsa⟩ := w1Statement_valid_sound immXor immAnd immAdd outReg logQueries w hv
  exact ⟨w, he, hv, hSz, hIsa⟩

/-- Byte-verifier soundness instantiated on `(w1PrivateCase salt logQueries).statement`. -/
theorem w1PrivateCase_accepted_bytes_sound (salt : Digest384) (logQueries : Nat)
    (raw : ByteArray) (log : PreChallenge384) (candidate : StageDecoder384)
    (ok : verifyCircuitBytes384 (w1PrivateCase salt logQueries).statement raw = true) :
    let s := (w1PrivateCase salt logQueries).statement
    ∃ p, decodeCircuit384 s raw = some p ∧
      let a := replayStrategy p
      let bad := onTape a (knowledgeFailure384 s p.root log a)
      let draws := grid384 s.circuit.depth fieldCoins
      let loss := proximityError384 s p.root log a fieldCoins fieldCoins_pos candidate
      (empirical draws (grid384_pos _ _ fieldCoins_pos) bad).le (referenceBudget s loss) ∧
      (circuitTape s p ∉ draws.filter bad →
        ∃ w, extractCircuitWitness384 s p.root log = some w ∧ ValidCircuitWitness s w = true ∧
          let r0 : UInt64 := UInt64.ofNat (bitsEvalNat 64 (fun j => affWire j) s.pubInputs w.privWires)
          w.privWires.size = w1NumWires ∧
          (((r0 ^^^ (37 : UInt64)) &&& (0xF0F0F0F0F0F0F0F0 : UInt64)) + (1011 : UInt64)) =
            ((((0x123456789abcdeff : UInt64) ^^^ 37) &&& 0xF0F0F0F0F0F0F0F0) + 1011)) :=
  w1Statement_accepted_bytes_sound 37 0xF0F0F0F0F0F0F0F0 1011
    ((((0x123456789abcdeff : UInt64) ^^^ 37) &&& 0xF0F0F0F0F0F0F0F0) + 1011)
    logQueries raw log candidate ok

private theorem admitted_shellOk (s : CircuitDynamicStatement) (h : s.admitted = true) :
    s.shellOk = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp h).1).1).2

private theorem w2PubInputs_slots (root nf0 nf1 cm0 cm1 : Hash256)
    (pubDeposit pubWithdraw relayerFee : UInt64) :
    let pub := w2PubInputs root nf0 nf1 cm0 cm1 pubDeposit pubWithdraw relayerFee
    pub[20]?.getD gf192Zero = laneWord pubDeposit ∧
    pub[21]?.getD gf192Zero = laneWord pubWithdraw ∧
    pub[22]?.getD gf192Zero = laneWord relayerFee := by
  simp [w2PubInputs, hashWords]

/-- Exact characterization of the `w2Shell` authenticated `Pool5` Merkle root checks. -/
theorem w2Shell_ok_iff (root pathRoot0 pathRoot1 : Hash256) :
    (evalShellProg keccakCompress256 keccakDuplexSponge initVerifyShellState
        (w2Shell root pathRoot0 pathRoot1)).ok = true ↔
      pathRoot0 = root ∧ pathRoot1 = root := by
  change ((true && (root == pathRoot0)) && (root == pathRoot1)) = true ↔ _
  simp only [Bool.true_and, Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩

/-- Universal witness-validity soundness for `w2Statement`: any valid witness
for arbitrary public JoinSplit header words and Merkle path roots satisfies
both authenticated `Pool5` Merkle root boundary checks (`pathRoot0 = root` and
`pathRoot1 = root`) and extracts four 64-bit note values
`vIn0, vIn1, vOut0, vOut1 : UInt64` satisfying exact non-overflowing `ℕ`
conservation `vIn0 + vIn1 + pubDeposit = vOut0 + vOut1 + pubWithdraw + relayerFee`. -/
theorem w2Statement_valid_sound (root nf0 nf1 cm0 cm1 : Hash256)
    (pubDeposit pubWithdraw relayerFee : UInt64)
    (pathRoot0 pathRoot1 : Hash256) (logQueries : Nat) (w : CircuitDynamicWitness)
    (valid : ValidCircuitWitness
      (w2Statement root nf0 nf1 cm0 cm1 pubDeposit pubWithdraw relayerFee pathRoot0 pathRoot1 logQueries)
      w = true) :
    let s := w2Statement root nf0 nf1 cm0 cm1 pubDeposit pubWithdraw relayerFee pathRoot0 pathRoot1 logQueries
    let vIn0 : UInt64 := UInt64.ofNat (bitsEvalNat 64 (fun j => affWire j) s.pubInputs w.privWires)
    let vIn1 : UInt64 := UInt64.ofNat (bitsEvalNat 64 (fun j => affWire (64 + j)) s.pubInputs w.privWires)
    let vOut0 : UInt64 := UInt64.ofNat (bitsEvalNat 64 (fun j => affWire (128 + j)) s.pubInputs w.privWires)
    let vOut1 : UInt64 := UInt64.ofNat (bitsEvalNat 64 (fun j => affWire (192 + j)) s.pubInputs w.privWires)
    s.admitted = true ∧
    w.privWires.size = w2NumWires ∧
    (evalShellProg keccakCompress256 keccakDuplexSponge initVerifyShellState s.shell).ok = true ∧
    pathRoot0 = root ∧
    pathRoot1 = root ∧
    vIn0.toNat + vIn1.toNat + pubDeposit.toNat =
      vOut0.toNat + vOut1.toNat + pubWithdraw.toNat + relayerFee.toNat := by
  intro s vIn0 vIn1 vOut0 vOut1
  simp only [ValidCircuitWitness, Bool.and_eq_true, decide_eq_true_eq] at valid
  have hAdm := valid.1.1
  have hShellOk : s.shellOk = true := admitted_shellOk s hAdm
  have hEvalShell : (evalShellProg keccakCompress256 keccakDuplexSponge initVerifyShellState s.shell).ok = true :=
    (Bool.and_eq_true_iff.mp hShellOk).2
  obtain ⟨hR0, hR1⟩ := (w2Shell_ok_iff root pathRoot0 pathRoot1).mp hEvalShell
  obtain ⟨h20, h21, h22⟩ := w2PubInputs_slots root nf0 nf1 cm0 cm1 pubDeposit pubWithdraw relayerFee
  have hCons := w2JoinSplitCircuit_conservation_sound s.pubInputs
    pubDeposit pubWithdraw relayerFee w.privWires h20 h21 h22 valid.2
  exact ⟨hAdm, valid.1.2, hEvalShell, hR0, hR1, hCons⟩

/-- Universal byte-verifier soundness for `w2Statement`: any proof byte array
accepted by `verifyCircuitBytes384` passes the authenticated `Pool5` Merkle
root shell checks and (off the explicitly bounded bad-tape set) extracts four
64-bit note values satisfying exact non-overflowing `ℕ` conservation. -/
theorem w2Statement_accepted_bytes_sound (root nf0 nf1 cm0 cm1 : Hash256)
    (pubDeposit pubWithdraw relayerFee : UInt64)
    (pathRoot0 pathRoot1 : Hash256) (logQueries : Nat)
    (raw : ByteArray) (log : PreChallenge384) (candidate : StageDecoder384)
    (ok : verifyCircuitBytes384
      (w2Statement root nf0 nf1 cm0 cm1 pubDeposit pubWithdraw relayerFee pathRoot0 pathRoot1 logQueries)
      raw = true) :
    let s := w2Statement root nf0 nf1 cm0 cm1 pubDeposit pubWithdraw relayerFee pathRoot0 pathRoot1 logQueries
    (evalShellProg keccakCompress256 keccakDuplexSponge initVerifyShellState s.shell).ok = true ∧
    pathRoot0 = root ∧
    pathRoot1 = root ∧
    ∃ p, decodeCircuit384 s raw = some p ∧
      let a := replayStrategy p
      let bad := onTape a (knowledgeFailure384 s p.root log a)
      let draws := grid384 s.circuit.depth fieldCoins
      let loss := proximityError384 s p.root log a fieldCoins fieldCoins_pos candidate
      (empirical draws (grid384_pos _ _ fieldCoins_pos) bad).le (referenceBudget s loss) ∧
      (circuitTape s p ∉ draws.filter bad →
        ∃ w, extractCircuitWitness384 s p.root log = some w ∧ ValidCircuitWitness s w = true ∧
          let vIn0 : UInt64 := UInt64.ofNat (bitsEvalNat 64 (fun j => affWire j) s.pubInputs w.privWires)
          let vIn1 : UInt64 := UInt64.ofNat (bitsEvalNat 64 (fun j => affWire (64 + j)) s.pubInputs w.privWires)
          let vOut0 : UInt64 := UInt64.ofNat (bitsEvalNat 64 (fun j => affWire (128 + j)) s.pubInputs w.privWires)
          let vOut1 : UInt64 := UInt64.ofNat (bitsEvalNat 64 (fun j => affWire (192 + j)) s.pubInputs w.privWires)
          w.privWires.size = w2NumWires ∧
          vIn0.toNat + vIn1.toNat + pubDeposit.toNat =
            vOut0.toNat + vOut1.toNat + pubWithdraw.toNat + relayerFee.toNat) := by
  intro s
  obtain ⟨_, _, _, hAdm, _⟩ := circuit_wire_opening s raw ok
  have hShellOk : s.shellOk = true := admitted_shellOk s hAdm
  have hEvalShell : (evalShellProg keccakCompress256 keccakDuplexSponge initVerifyShellState s.shell).ok = true :=
    (Bool.and_eq_true_iff.mp hShellOk).2
  obtain ⟨hR0, hR1⟩ := (w2Shell_ok_iff root pathRoot0 pathRoot1).mp hEvalShell
  obtain ⟨p, hd, mass, alt⟩ := verified_branch384 s raw log candidate ok
  refine ⟨hEvalShell, hR0, hR1, p, hd, mass, ?_⟩
  intro off
  obtain ⟨w, he, hv⟩ := alt.resolve_right off
  obtain ⟨_, hSz, _, _, _, hCons⟩ := w2Statement_valid_sound
    root nf0 nf1 cm0 cm1 pubDeposit pubWithdraw relayerFee pathRoot0 pathRoot1 logQueries w hv
  exact ⟨w, he, hv, hSz, hCons⟩

/-- Universal byte-verifier soundness across any `Pool5JoinSplitTx` compiled via `w2PrivateCaseOfTx`. -/
theorem w2PrivateCaseOfTx_accepted_bytes_sound (tx : Pool5JoinSplitTx)
    (salt : Digest384) (logQueries : Nat)
    (c : WorkloadCase) (built : w2PrivateCaseOfTx tx salt logQueries = some c)
    (raw : ByteArray) (log : PreChallenge384) (candidate : StageDecoder384)
    (ok : verifyCircuitBytes384 c.statement raw = true) :
    (evalShellProg keccakCompress256 keccakDuplexSponge initVerifyShellState c.statement.shell).ok = true ∧
    ∃ p, decodeCircuit384 c.statement raw = some p ∧
      let a := replayStrategy p
      let bad := onTape a (knowledgeFailure384 c.statement p.root log a)
      let draws := grid384 c.statement.circuit.depth fieldCoins
      let loss := proximityError384 c.statement p.root log a fieldCoins fieldCoins_pos candidate
      (empirical draws (grid384_pos _ _ fieldCoins_pos) bad).le (referenceBudget c.statement loss) ∧
      (circuitTape c.statement p ∉ draws.filter bad →
        ∃ w, extractCircuitWitness384 c.statement p.root log = some w ∧
          ValidCircuitWitness c.statement w = true ∧
          let vIn0 : UInt64 := UInt64.ofNat (bitsEvalNat 64 (fun j => affWire j) c.statement.pubInputs w.privWires)
          let vIn1 : UInt64 := UInt64.ofNat (bitsEvalNat 64 (fun j => affWire (64 + j)) c.statement.pubInputs w.privWires)
          let vOut0 : UInt64 := UInt64.ofNat (bitsEvalNat 64 (fun j => affWire (128 + j)) c.statement.pubInputs w.privWires)
          let vOut1 : UInt64 := UInt64.ofNat (bitsEvalNat 64 (fun j => affWire (192 + j)) c.statement.pubInputs w.privWires)
          w.privWires.size = w2NumWires ∧
          vIn0.toNat + vIn1.toNat + (UInt64.ofNat tx.publicDeposit).toNat =
            vOut0.toNat + vOut1.toNat + (UInt64.ofNat tx.publicWithdraw).toNat +
              (UInt64.ofNat tx.relayerFee).toNat) := by
  unfold w2PrivateCaseOfTx at built
  split at built
  · dsimp only at built
    split at built
    · split at built
      · have hc := Option.some.inj built
        subst c
        obtain ⟨hShell, _, _, p, hd, mass, hExt⟩ :=
          w2Statement_accepted_bytes_sound _ _ _ _ _ _ _ _ _ _ logQueries raw log candidate ok
        exact ⟨hShell, p, hd, mass, hExt⟩
      · cases built
    · cases built
  · cases built

/-- Byte-verifier soundness instantiated on `w2PrivateCase`. -/
theorem w2PrivateCase_accepted_bytes_sound (salt : Digest384) (logQueries : Nat)
    (c : WorkloadCase) (built : w2PrivateCase salt logQueries = some c)
    (raw : ByteArray) (log : PreChallenge384) (candidate : StageDecoder384)
    (ok : verifyCircuitBytes384 c.statement raw = true) :
    (evalShellProg keccakCompress256 keccakDuplexSponge initVerifyShellState c.statement.shell).ok = true ∧
    ∃ p, decodeCircuit384 c.statement raw = some p ∧
      let a := replayStrategy p
      let bad := onTape a (knowledgeFailure384 c.statement p.root log a)
      let draws := grid384 c.statement.circuit.depth fieldCoins
      let loss := proximityError384 c.statement p.root log a fieldCoins fieldCoins_pos candidate
      (empirical draws (grid384_pos _ _ fieldCoins_pos) bad).le (referenceBudget c.statement loss) ∧
      (circuitTape c.statement p ∉ draws.filter bad →
        ∃ w, extractCircuitWitness384 c.statement p.root log = some w ∧
          ValidCircuitWitness c.statement w = true ∧
          let vIn0 : UInt64 := UInt64.ofNat (bitsEvalNat 64 (fun j => affWire j) c.statement.pubInputs w.privWires)
          let vIn1 : UInt64 := UInt64.ofNat (bitsEvalNat 64 (fun j => affWire (64 + j)) c.statement.pubInputs w.privWires)
          let vOut0 : UInt64 := UInt64.ofNat (bitsEvalNat 64 (fun j => affWire (128 + j)) c.statement.pubInputs w.privWires)
          let vOut1 : UInt64 := UInt64.ofNat (bitsEvalNat 64 (fun j => affWire (192 + j)) c.statement.pubInputs w.privWires)
          w.privWires.size = w2NumWires ∧
          vIn0.toNat + vIn1.toNat + (UInt64.ofNat joinSplit.publicDeposit).toNat =
            vOut0.toNat + vOut1.toNat + (UInt64.ofNat joinSplit.publicWithdraw).toNat +
              (UInt64.ofNat joinSplit.relayerFee).toNat) :=
  w2PrivateCaseOfTx_accepted_bytes_sound joinSplit salt logQueries c built raw log candidate ok

/-! ### `w2Statement` 23-Word Public Header & Merkle Shell Transcript Binding -/

private theorem list_prefix_inj {α : Type} :
    ∀ {a b c d : List α}, a.length = b.length → a ++ c = b ++ d → a = b ∧ c = d
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | _ :: _, [], _, _, hLen, _ => absurd hLen (Nat.succ_ne_zero _)
  | [], _ :: _, _, _, hLen, _ => absurd hLen.symm (Nat.succ_ne_zero _)
  | x :: xs, y :: ys, c, d, hLen, hEq => by
    rw [List.cons_append, List.cons_append, List.cons.injEq] at hEq
    obtain ⟨h1, h2⟩ := list_prefix_inj (Nat.succ.inj hLen) hEq.2
    exact ⟨congr (congrArg List.cons hEq.1) h1, h2⟩

/-- `w2Statement.words` (the exact preimage absorbed into `w2Statement.digest`)
uniquely commits all 23 public JoinSplit header words (`root, nf0, nf1, cm0, cm1,
pubDeposit, pubWithdraw, relayerFee`), both Merkle path boundary roots
(`pathRoot0, pathRoot1`), and the opening query profile `logQueries`. -/
theorem w2Statement_words_injective
    (root nf0 nf1 cm0 cm1 root' nf0' nf1' cm0' cm1' : Hash256)
    (pubDep pubWit fee pubDep' pubWit' fee' : UInt64)
    (pathRoot0 pathRoot1 pathRoot0' pathRoot1' : Hash256)
    {k k' : Nat} (hk : k < 2 ^ 64) (hk' : k' < 2 ^ 64)
    (hWords :
      (w2Statement root nf0 nf1 cm0 cm1 pubDep pubWit fee pathRoot0 pathRoot1 k).words =
      (w2Statement root' nf0' nf1' cm0' cm1' pubDep' pubWit' fee' pathRoot0' pathRoot1' k').words) :
    root = root' ∧ nf0 = nf0' ∧ nf1 = nf1' ∧ cm0 = cm0' ∧ cm1 = cm1' ∧
    pubDep = pubDep' ∧ pubWit = pubWit' ∧ fee = fee' ∧
    pathRoot0 = pathRoot0' ∧ pathRoot1 = pathRoot1' ∧ k = k' := by
  let hdr := fun (r n0 n1 c0 c1 : Hash256) (d w f : UInt64) (p0 p1 : Hash256) (lq : Nat) =>
    [0x33534D54525541, UInt64.ofNat w2NumWires, UInt64.ofNat 23,
       UInt64.ofNat w2JoinSplitCircuit.rows.length, UInt64.ofNat 2, UInt64.ofNat lq] ++
    ((w2PubInputs r n0 n1 c0 c1 d w f).toList.flatMap Scaled.limbs) ++
    ((w2Shell r p0 p1).flatMap publicOpWords)
  have hPubSize (r n0 n1 c0 c1 : Hash256) (d w f : UInt64) :
      (w2PubInputs r n0 n1 c0 c1 d w f).size = 23 := by
    simp [w2PubInputs, hashWords]
  have hSplit (r n0 n1 c0 c1 : Hash256) (d w f : UInt64) (p0 p1 : Hash256) (lq : Nat) :
      (w2Statement r n0 n1 c0 c1 d w f p0 p1 lq).words =
        hdr r n0 n1 c0 c1 d w f p0 p1 lq ++
          (w2JoinSplitCircuit.rows.flatMap fun g =>
            affineWords g.left ++ affineWords g.right ++ affineWords g.out) := by
    unfold CircuitDynamicStatement.words hdr
    simp only [w2Statement, hPubSize, w2Shell, List.length_cons, List.length_nil, List.append_assoc]
  have hHdrLen (r n0 n1 c0 c1 : Hash256) (d w f : UInt64) (p0 p1 : Hash256) (lq : Nat) :
      (hdr r n0 n1 c0 c1 d w f p0 p1 lq).length = 93 := by
    simp [hdr, w2PubInputs, w2Shell, hashWords, publicOpWords, Scaled.digest, Scaled.limbs, laneWord]
  rw [hSplit, hSplit] at hWords
  have hHdrEq : hdr root nf0 nf1 cm0 cm1 pubDep pubWit fee pathRoot0 pathRoot1 k =
      hdr root' nf0' nf1' cm0' cm1' pubDep' pubWit' fee' pathRoot0' pathRoot1' k' :=
    (list_prefix_inj ((hHdrLen ..).trans (hHdrLen ..).symm) hWords).1
  cases root; cases root'; cases nf0; cases nf0'; cases nf1; cases nf1'
  cases cm0; cases cm0'; cases cm1; cases cm1'
  cases pathRoot0; cases pathRoot0'; cases pathRoot1; cases pathRoot1'
  simp [hdr, w2PubInputs, w2Shell, hashWords, publicOpWords, Scaled.digest, Scaled.limbs,
    laneWord] at hHdrEq
  have hKEq : k = k' := by
    have hNat := congrArg UInt64.toNat hHdrEq.1
    rwa [UInt64.toNat_ofNat_of_lt' hk, UInt64.toNat_ofNat_of_lt' hk'] at hNat
  simp_all

/-! ### Workload 3 (`w3Statement`) Public Activation Unpacking & Quantized Dot Soundness -/

private theorem dot32Unscaled_with_scale (x w : OcpMxBlock17) (sc : UInt8) :
    dot32Unscaled { x with scale := sc } w = dot32Unscaled x w := rfl

/-- The shell of a `w3` statement passes exactly for a claim in range. -/
theorem w3Statement_shellOk (xBlock : OcpMxBlock17) (scale : Nat) (q : Int) (logQueries : Nat) :
    (w3Statement xBlock scale q logQueries).shellOk = w3InRange scale q := by
  change ((w3Shell scale q).all publicOpAllowed &&
    (evalShellProg keccakCompress256 keccakDuplexSponge initVerifyShellState
      (w3Shell scale q)).ok) = _
  unfold w3Shell
  cases w3InRange scale q
  · have differ : ((⟨0,0,0,0⟩ : Hash256) == ⟨1,0,0,0⟩) = false :=
      beq_eq_false_iff_ne.mpr fun h => absurd (congrArg Hash256.w0 h) (by decide)
    have bad : (evalShellProg keccakCompress256 keccakDuplexSponge initVerifyShellState
        refusedShell).ok = false := by
      change (true && ((⟨0,0,0,0⟩ : Hash256) == ⟨1,0,0,0⟩)) = false
      rw [differ]
      rfl
    simp only [Bool.false_eq_true, ↓reduceIte, bad, Bool.and_false]
  · rfl

theorem w3Statement_inRange_of_admitted {xBlock : OcpMxBlock17} {scale : Nat} {q : Int}
    {logQueries : Nat} (h : (w3Statement xBlock scale q logQueries).admitted = true) :
    w3InRange scale q = true :=
  (w3Statement_shellOk xBlock scale q logQueries).symm.trans (admitted_shellOk _ h)

/-- A claim outside the header's range is refused whatever the proof bytes:
no proof of the claim it aliases can be presented for it. -/
theorem w3Statement_out_of_range_rejected (xBlock : OcpMxBlock17) (scale : Nat) (q : Int)
    (logQueries : Nat) (raw : ByteArray) (out : w3InRange scale q = false) :
    verifyCircuitBytes384 (w3Statement xBlock scale q logQueries) raw = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_, _, _, adm, _⟩ := circuit_wire_opening _ raw ok
  rw [w3Statement_inRange_of_admitted adm] at out
  cases out

/-- Why `w3Shell` refuses claims outside `w3InRange`: the header alone does
not determine them. A scale differing by `2^64` and every quantized claim at
or below `-65536` write the same four public words. -/
theorem w3PubInputs_aliases (xLo xHi : UInt64) (scale : Nat) (q : Int) (low : q ≤ -65536) :
    w3PubInputs xLo xHi (scale + 2 ^ 64) q = w3PubInputs xLo xHi scale q ∧
    w3PubInputs xLo xHi scale q = w3PubInputs xLo xHi scale (-65536) := by
  have wrap : UInt64.ofNat (scale + 2 ^ 64) = UInt64.ofNat scale := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat']
    omega
  have clamp : (q + 65536).toNat = ((-65536 : Int) + 65536).toNat := by omega
  exact ⟨by simp only [w3PubInputs, wrap], by simp only [w3PubInputs, clamp]⟩

/-- Universal witness-validity soundness for `w3Statement`: any valid witness
for an arbitrary public activation block `xBlock`, scale and quantized claim
`q` unpacks `xBlock`'s exact 16-byte payload on wires `0..127` and extracts a
32-weight `OcpMxBlock17` `wBlock` on secret wires `128..255` satisfying
`roundEven (dot32Unscaled xBlock wBlock * Int.ofNat scale) 8 = q`. The claim
is in range because the statement was admitted. -/
theorem w3Statement_valid_sound (xBlock : OcpMxBlock17) (scale : Nat) (q : Int)
    (logQueries : Nat) (w : CircuitDynamicWitness)
    (valid : ValidCircuitWitness (w3Statement xBlock scale q logQueries) w = true) :
    let s := w3Statement xBlock scale q logQueries
    let wBlock := extractMxfpBlock 128 s.pubInputs w.privWires
    s.admitted = true ∧
    w.privWires.size = w3NumWires ∧
    extractMxfpBlock 0 s.pubInputs w.privWires = { xBlock with scale := 128 } ∧
    roundEven (dot32Unscaled xBlock wBlock * Int.ofNat scale) 8 = q := by
  intro s wBlock
  simp only [ValidCircuitWitness, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨hScale, hQ⟩ := of_decide_eq_true (w3Statement_inRange_of_admitted valid.1.1)
  let qBiasWord : Nat := (q + 65536).toNat
  have hNonneg : 0 ≤ q + 65536 := by omega
  have hQbLt : qBiasWord < 2 ^ 18 := by
    dsimp only [qBiasWord]
    have h218 : (2 ^ 18 : Nat) = 262144 := rfl
    rw [h218]; omega
  have hQbEq : Int.ofNat qBiasWord - 65536 = q := by
    dsimp only [qBiasWord]
    rw [Int.ofNat_eq_natCast, Int.toNat_of_nonneg hNonneg]
    omega
  obtain ⟨hUnpack0, hDot⟩ := w3Mxfp4Circuit_dot_sound
    (packBlockHalf xBlock false) (packBlockHalf xBlock true)
    scale qBiasWord hScale hQbLt w.privWires valid.2
  have hPackRound := unpackHalfBlock_packBlockHalf xBlock
  have hXUnpack : extractMxfpBlock 0 s.pubInputs w.privWires = { xBlock with scale := 128 } :=
    hUnpack0.trans hPackRound
  rw [hPackRound, dot32Unscaled_with_scale, hQbEq] at hDot
  exact ⟨valid.1.1, valid.1.2, hXUnpack, hDot⟩

/-- Universal byte-verifier soundness for `w3Statement`, with no premise on
`scale` or `q`: any proof byte array accepted by `verifyCircuitBytes384`
either falls in the explicitly bounded bad-tape set (`≤ referenceBudget s loss`)
or extracts a `w3NumWires`-wire witness whose secret 32-weight OCP E2M1 block
`wBlock` satisfies `roundEven (dot32Unscaled xBlock wBlock * Int.ofNat scale) 8 = q`
against the public activation block `xBlock`. -/
theorem w3Statement_accepted_bytes_sound (xBlock : OcpMxBlock17) (scale : Nat) (q : Int)
    (logQueries : Nat) (raw : ByteArray) (log : PreChallenge384) (candidate : StageDecoder384)
    (ok : verifyCircuitBytes384 (w3Statement xBlock scale q logQueries) raw = true) :
    let s := w3Statement xBlock scale q logQueries
    ∃ p, decodeCircuit384 s raw = some p ∧
      let a := replayStrategy p
      let bad := onTape a (knowledgeFailure384 s p.root log a)
      let draws := grid384 s.circuit.depth fieldCoins
      let loss := proximityError384 s p.root log a fieldCoins fieldCoins_pos candidate
      (empirical draws (grid384_pos _ _ fieldCoins_pos) bad).le (referenceBudget s loss) ∧
      (circuitTape s p ∉ draws.filter bad →
        ∃ w, extractCircuitWitness384 s p.root log = some w ∧ ValidCircuitWitness s w = true ∧
          let wBlock := extractMxfpBlock 128 s.pubInputs w.privWires
          w.privWires.size = w3NumWires ∧
          extractMxfpBlock 0 s.pubInputs w.privWires = { xBlock with scale := 128 } ∧
          roundEven (dot32Unscaled xBlock wBlock * Int.ofNat scale) 8 = q) := by
  intro s
  obtain ⟨p, hd, mass, alt⟩ := verified_branch384 s raw log candidate ok
  refine ⟨p, hd, mass, ?_⟩
  intro off
  obtain ⟨w, he, hv⟩ := alt.resolve_right off
  obtain ⟨_, hSz, hX, hDot⟩ := w3Statement_valid_sound xBlock scale q logQueries w hv
  exact ⟨w, he, hv, hSz, hX, hDot⟩

/-- Byte-verifier soundness instantiated on `(w3PrivateCase salt logQueries).statement`. -/
theorem w3PrivateCase_accepted_bytes_sound (salt : Digest384) (logQueries : Nat)
    (raw : ByteArray) (log : PreChallenge384) (candidate : StageDecoder384)
    (ok : verifyCircuitBytes384 (w3PrivateCase salt logQueries).statement raw = true) :
    let xBlock := ocpBlockOfPaletteNibs xNib
    let q := roundEven (dot32Unscaled xBlock (ocpBlockOfPaletteNibs wNib) * 3) 8
    let s := (w3PrivateCase salt logQueries).statement
    ∃ p, decodeCircuit384 s raw = some p ∧
      let a := replayStrategy p
      let bad := onTape a (knowledgeFailure384 s p.root log a)
      let draws := grid384 s.circuit.depth fieldCoins
      let loss := proximityError384 s p.root log a fieldCoins fieldCoins_pos candidate
      (empirical draws (grid384_pos _ _ fieldCoins_pos) bad).le (referenceBudget s loss) ∧
      (circuitTape s p ∉ draws.filter bad →
        ∃ w, extractCircuitWitness384 s p.root log = some w ∧ ValidCircuitWitness s w = true ∧
          let wBlock := extractMxfpBlock 128 s.pubInputs w.privWires
          w.privWires.size = w3NumWires ∧
          extractMxfpBlock 0 s.pubInputs w.privWires = { xBlock with scale := 128 } ∧
          roundEven (dot32Unscaled xBlock wBlock * 3) 8 = q) :=
  w3Statement_accepted_bytes_sound (ocpBlockOfPaletteNibs xNib) 3
    (roundEven (dot32Unscaled (ocpBlockOfPaletteNibs xNib) (ocpBlockOfPaletteNibs wNib) *
      Int.ofNat 3) 8) logQueries raw log candidate ok

/-! ## 3. Symbolic Statement Admission & End-to-End Byte-Prover Completeness (`w1`, `w2`, `w3`) -/

private def rowsFitBounds (numInputs numWires : Nat) (rows : List (GateRow GF192Word)) : Bool :=
  let fits := fun (a : SparseAffine GF192Word) =>
    (a.inputs.all fun t => decide (t.1 < numInputs)) &&
    (a.wires.all fun t => decide (t.1 < numWires))
  rows.all fun g => fits g.left && fits g.right && fits g.out

theorem w1Statement_admitted (immXor immAnd immAdd outReg : UInt64) (logQueries : Nat) :
    (w1Statement immXor immAnd immAdd outReg logQueries).admitted = true ↔
      logQueries ≤ shippedLogQueries := by
  have hRows : rowsFitBounds 4 w1NumWires w1PrivateIsaCircuit.rows = true := by decide +kernel
  have hWords : 6 + 3 * 4 + 0 + rowsWordCount w1PrivateIsaCircuit.rows ≤
      CircuitDynamicStatement.maxWords := by decide +kernel
  have hLen : w1PrivateIsaCircuit.rows.length ≤ CircuitDynamicStatement.maxBank := by decide +kernel
  have hWires : w1NumWires ≤ CircuitDynamicStatement.maxBank := by decide
  have hIn : (4 : Nat) ≤ CircuitDynamicStatement.maxBank := by decide
  have hSw : (w1Statement immXor immAnd immAdd outReg logQueries).words.length =
      6 + 3 * 4 + 0 + rowsWordCount w1PrivateIsaCircuit.rows := by
    rw [CircuitDynamicStatement.words_length]; rfl
  unfold CircuitDynamicStatement.admitted
  change (decide (4 = 4 ∧ w1NumWires ≤ CircuitDynamicStatement.maxBank ∧
      4 ≤ CircuitDynamicStatement.maxBank ∧
      w1PrivateIsaCircuit.rows.length ≤ CircuitDynamicStatement.maxBank) &&
    rowsFitBounds 4 w1NumWires w1PrivateIsaCircuit.rows &&
    true &&
    decide ((w1Statement immXor immAnd immAdd outReg logQueries).words.length ≤
      CircuitDynamicStatement.maxWords) &&
    decide (logQueries ≤ shippedLogQueries)) = true ↔ _
  rw [hSw, hRows]
  simp only [Bool.and_eq_true, decide_eq_true_eq, hWires, hIn, hLen, hWords, true_and]

/-- Universal byte-prover & byte-verifier completeness for `w1Statement`:
for EVERY 64-bit private register `r0`, public `(immXor, immAnd, immAdd)`,
salt, and `logQueries ≤ shippedLogQueries`, `w1BuildPrivWires` is a valid
witness and `proveCircuitBytes384` emits proof bytes accepted by `verifyCircuitBytes384`. -/
theorem w1Statement_proves (r0 immXor immAnd immAdd : UInt64) (salt : Digest384)
    {logQueries : Nat} (hk : logQueries ≤ shippedLogQueries) :
    let outReg := (((r0 ^^^ immXor) &&& immAnd) + immAdd)
    let s := w1Statement immXor immAnd immAdd outReg logQueries
    let w : CircuitDynamicWitness := ⟨w1BuildPrivWires r0 immXor immAnd immAdd, salt⟩
    ValidCircuitWitness s w = true ∧
    ∃ raw, proveCircuitBytes384 s w = some raw ∧
      raw.size ≤ Wire.circuitProofBytes s.queries ∧
      verifyCircuitBytes384 s raw = true := by
  intro outReg s w
  have hValid : ValidCircuitWitness s w = true := by
    simp only [ValidCircuitWitness, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨(w1Statement_admitted immXor immAnd immAdd outReg logQueries).mpr hk,
      w1BuildPrivWires_size r0 immXor immAnd immAdd⟩,
      w1PrivateIsaCircuit_complete r0 immXor immAnd immAdd⟩
  obtain ⟨raw, hPrv, hCap, hVer, _⟩ := (proveCircuitBytes384_iff s w).mp hValid
  exact ⟨hValid, raw, hPrv, hCap, hVer⟩

/-- End-to-end byte-prover & byte-verifier completeness for `w1PrivateCase` for every `salt`. -/
theorem w1PrivateCase_proves (salt : Digest384)
    {logQueries : Nat} (hk : logQueries ≤ shippedLogQueries) :
    let c := w1PrivateCase salt logQueries
    ValidCircuitWitness c.statement c.witness = true ∧
    ∃ raw, proveCircuitBytes384 c.statement c.witness = some raw ∧
      raw.size ≤ Wire.circuitProofBytes c.statement.queries ∧
      verifyCircuitBytes384 c.statement raw = true :=
  w1Statement_proves 0x123456789abcdeff 37 0xF0F0F0F0F0F0F0F0 1011 salt hk

theorem w2Statement_admitted (root nf0 nf1 cm0 cm1 : Hash256)
    (pubDep pubWit fee : UInt64) (pathRoot0 pathRoot1 : Hash256) (logQueries : Nat) :
    (w2Statement root nf0 nf1 cm0 cm1 pubDep pubWit fee pathRoot0 pathRoot1 logQueries).admitted = true ↔
      pathRoot0 = root ∧ pathRoot1 = root ∧ logQueries ≤ shippedLogQueries := by
  have hPubSz : (w2PubInputs root nf0 nf1 cm0 cm1 pubDep pubWit fee).size = 23 := by
    simp [w2PubInputs, hashWords]
  have hRows : rowsFitBounds 23 w2NumWires w2JoinSplitCircuit.rows = true := by decide +kernel
  have hWords : 6 + 3 * 23 + 18 + rowsWordCount w2JoinSplitCircuit.rows ≤
      CircuitDynamicStatement.maxWords := by decide +kernel
  have hLen : w2JoinSplitCircuit.rows.length ≤ CircuitDynamicStatement.maxBank := by decide +kernel
  have hWires : w2NumWires ≤ CircuitDynamicStatement.maxBank := by decide
  have hIn : (23 : Nat) ≤ CircuitDynamicStatement.maxBank := by decide
  have hShLen : ((w2Shell root pathRoot0 pathRoot1).flatMap publicOpWords).length = 18 := by
    simp [w2Shell, publicOpWords, Scaled.digest]
  have hSw : (w2Statement root nf0 nf1 cm0 cm1 pubDep pubWit fee pathRoot0 pathRoot1 logQueries).words.length =
      6 + 3 * 23 + 18 + rowsWordCount w2JoinSplitCircuit.rows := by
    rw [CircuitDynamicStatement.words_length]
    simp only [w2Statement, hPubSz, hShLen]
  have hShellIff : (w2Statement root nf0 nf1 cm0 cm1 pubDep pubWit fee pathRoot0 pathRoot1 logQueries).shellOk = true ↔
      pathRoot0 = root ∧ pathRoot1 = root := by
    unfold CircuitDynamicStatement.shellOk
    change (true && (evalShellProg keccakCompress256 keccakDuplexSponge initVerifyShellState
      (w2Shell root pathRoot0 pathRoot1)).ok) = true ↔ _
    rw [Bool.true_and]
    exact w2Shell_ok_iff root pathRoot0 pathRoot1
  unfold CircuitDynamicStatement.admitted
  let pub := w2PubInputs root nf0 nf1 cm0 cm1 pubDep pubWit fee
  let s := w2Statement root nf0 nf1 cm0 cm1 pubDep pubWit fee pathRoot0 pathRoot1 logQueries
  change (decide (pub.size = 23 ∧ w2NumWires ≤ CircuitDynamicStatement.maxBank ∧
      pub.size ≤ CircuitDynamicStatement.maxBank ∧
      w2JoinSplitCircuit.rows.length ≤ CircuitDynamicStatement.maxBank) &&
    rowsFitBounds pub.size w2NumWires w2JoinSplitCircuit.rows && s.shellOk &&
    decide (s.words.length ≤ CircuitDynamicStatement.maxWords) &&
    decide (logQueries ≤ shippedLogQueries)) = true ↔ _
  dsimp only [pub, s]
  rw [hPubSz, hSw, hRows]
  simp only [Bool.and_eq_true, decide_eq_true_eq, hWires, hIn, hLen, hWords, true_and,
    and_true, hShellIff, and_assoc]

/-- Universal byte-prover & byte-verifier completeness for `w2Statement`. -/
theorem w2Statement_proves (root nf0 nf1 cm0 cm1 : Hash256)
    (vIn0 vIn1 vOut0 vOut1 pubDep pubWit fee : UInt64)
    (pathRoot0 pathRoot1 : Hash256) (salt : Digest384) {logQueries : Nat}
    (hR0 : pathRoot0 = root) (hR1 : pathRoot1 = root)
    (hNoOverflow : vIn0.toNat + vIn1.toNat + pubDep.toNat < 2 ^ 64)
    (hBalance : vIn0.toNat + vIn1.toNat + pubDep.toNat =
      vOut0.toNat + vOut1.toNat + pubWit.toNat + fee.toNat)
    (hk : logQueries ≤ shippedLogQueries) :
    let s := w2Statement root nf0 nf1 cm0 cm1 pubDep pubWit fee pathRoot0 pathRoot1 logQueries
    let w : CircuitDynamicWitness := ⟨w2BuildPrivWires vIn0 vIn1 vOut0 vOut1 pubDep pubWit fee, salt⟩
    ValidCircuitWitness s w = true ∧
    ∃ raw, proveCircuitBytes384 s w = some raw ∧
      raw.size ≤ Wire.circuitProofBytes s.queries ∧
      verifyCircuitBytes384 s raw = true := by
  intro s w
  obtain ⟨h20, h21, h22⟩ := w2PubInputs_slots root nf0 nf1 cm0 cm1 pubDep pubWit fee
  have hValid : ValidCircuitWitness s w = true := by
    simp only [ValidCircuitWitness, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨(w2Statement_admitted root nf0 nf1 cm0 cm1 pubDep pubWit fee pathRoot0 pathRoot1 logQueries).mpr
        ⟨hR0, hR1, hk⟩,
      w2BuildPrivWires_size vIn0 vIn1 vOut0 vOut1 pubDep pubWit fee⟩,
      w2JoinSplitCircuit_complete s.pubInputs vIn0 vIn1 vOut0 vOut1 pubDep pubWit fee
        h20 h21 h22 hNoOverflow hBalance⟩
  obtain ⟨raw, hPrv, hCap, hVer, _⟩ := (proveCircuitBytes384_iff s w).mp hValid
  exact ⟨hValid, raw, hPrv, hCap, hVer⟩

/-- Universal byte-prover & byte-verifier completeness across any accepted `Pool5JoinSplitTx`. -/
theorem w2PrivateCaseOfTx_proves (tx : Pool5JoinSplitTx) (salt : Digest384)
    {logQueries : Nat} (hk : logQueries ≤ shippedLogQueries)
    (c : WorkloadCase) (built : w2PrivateCaseOfTx tx salt logQueries = some c) :
    ValidCircuitWitness c.statement c.witness = true ∧
    ∃ raw, proveCircuitBytes384 c.statement c.witness = some raw ∧
      raw.size ≤ Wire.circuitProofBytes c.statement.queries ∧
      verifyCircuitBytes384 c.statement raw = true := by
  unfold w2PrivateCaseOfTx at built
  split at built
  · rename_i _ _ x y cNote cm0 dNote cm1 hInputs hOutputs
    dsimp only at built
    split at built
    · rename_i paid reclaimed hApp _
      split at built
      · have hc := Option.some.inj built
        subst c
        have hOk := (applyPool5JoinSplit_effects defaultCompress256 _ paid tx hApp).1
        obtain ⟨hBalNat, hNoOv, _, _, hInputsOk, _⟩ :=
          pool5JoinSplit_value_conserved defaultCompress256 _ tx hOk
        have hPathX := (hInputsOk x (by rw [hInputs]; exact List.mem_cons_self ..)).2.1
        have hPathY := (hInputsOk y (by rw [hInputs]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))).2.1
        simp only [verifyPool5Path, Bool.and_eq_true, beq_iff_eq] at hPathX hPathY
        simp only [Pool5JoinSplitTx.inValues, Pool5JoinSplitTx.outValues, hInputs, hOutputs,
          List.map_cons, List.map_nil, listSumNat, Nat.add_zero, u64Ceiling] at hNoOv hBalNat
        have hDepLt : tx.publicDeposit < 2 ^ 64 := by omega
        have hWitLt : tx.publicWithdraw < 2 ^ 64 := by omega
        have hFeeLt : tx.relayerFee < 2 ^ 64 := by omega
        exact w2Statement_proves _ x.nullifier y.nullifier cm0 cm1
          x.note.amount y.note.amount cNote.amount dNote.amount
          (UInt64.ofNat tx.publicDeposit) (UInt64.ofNat tx.publicWithdraw) (UInt64.ofNat tx.relayerFee)
          _ _ salt hPathX.2 hPathY.2
          (by rw [UInt64.toNat_ofNat_of_lt' hDepLt]; exact hNoOv)
          (by rw [UInt64.toNat_ofNat_of_lt' hDepLt, UInt64.toNat_ofNat_of_lt' hWitLt,
                  UInt64.toNat_ofNat_of_lt' hFeeLt]; exact hBalNat)
          hk
      · cases built
    · cases built
  · cases built

/-- End-to-end byte-prover & byte-verifier completeness for `w2PrivateCase` for every `salt`. -/
theorem w2PrivateCase_proves (salt : Digest384)
    {logQueries : Nat} (hk : logQueries ≤ shippedLogQueries)
    (c : WorkloadCase) (built : w2PrivateCase salt logQueries = some c) :
    ValidCircuitWitness c.statement c.witness = true ∧
    ∃ raw, proveCircuitBytes384 c.statement c.witness = some raw ∧
      raw.size ≤ Wire.circuitProofBytes c.statement.queries ∧
      verifyCircuitBytes384 c.statement raw = true :=
  w2PrivateCaseOfTx_proves joinSplit salt hk c built

/-- A `w3` statement is admitted exactly for a claim its header can carry,
at an opening profile no larger than the shipped one. -/
theorem w3Statement_admitted (xBlock : OcpMxBlock17) (scale : Nat) (q : Int) (logQueries : Nat) :
    (w3Statement xBlock scale q logQueries).admitted = true ↔
      w3InRange scale q = true ∧ logQueries ≤ shippedLogQueries := by
  have hRows : rowsFitBounds 4 w3NumWires w3Mxfp4Circuit.rows = true := by decide +kernel
  have hWords : 6 + 3 * 4 + 9 + rowsWordCount w3Mxfp4Circuit.rows ≤
      CircuitDynamicStatement.maxWords := by decide +kernel
  have hLen : w3Mxfp4Circuit.rows.length ≤ CircuitDynamicStatement.maxBank := by decide +kernel
  have hWires : w3NumWires ≤ CircuitDynamicStatement.maxBank := by decide
  have hIn : (4 : Nat) ≤ CircuitDynamicStatement.maxBank := by decide
  have hShell : ((w3Shell scale q).flatMap publicOpWords).length ≤ 9 := by
    unfold w3Shell
    split <;> decide
  have hSw : (w3Statement xBlock scale q logQueries).words.length ≤
      CircuitDynamicStatement.maxWords := by
    rw [CircuitDynamicStatement.words_length]
    change 6 + 3 * 4 + ((w3Shell scale q).flatMap publicOpWords).length +
      rowsWordCount w3Mxfp4Circuit.rows ≤ _
    omega
  unfold CircuitDynamicStatement.admitted
  change (decide (4 = 4 ∧ w3NumWires ≤ CircuitDynamicStatement.maxBank ∧
      4 ≤ CircuitDynamicStatement.maxBank ∧
      w3Mxfp4Circuit.rows.length ≤ CircuitDynamicStatement.maxBank) &&
    rowsFitBounds 4 w3NumWires w3Mxfp4Circuit.rows &&
    (w3Statement xBlock scale q logQueries).shellOk &&
    decide ((w3Statement xBlock scale q logQueries).words.length ≤
      CircuitDynamicStatement.maxWords) &&
    decide (logQueries ≤ shippedLogQueries)) = true ↔ _
  rw [w3Statement_shellOk, hRows]
  simp only [Bool.and_eq_true, decide_eq_true_eq, hWires, hIn, hLen, hSw, true_and, and_true]

/-- The quantized dot product at scale 3 of any two blocks is a claim the
header can carry. -/
theorem w3InRange_three (xBlock wBlock : OcpMxBlock17) :
    w3InRange 3 (roundEven (dot32Unscaled xBlock wBlock * Int.ofNat 3) 8) = true := by
  have hDotBounds := dot32Unscaled_bounds xBlock wBlock
  have hThree : Int.ofNat 3 = (3 : Int) := rfl
  have h218 : ((2 : Int) ^ 18) = 262144 := rfl
  apply decide_eq_true
  refine ⟨by decide, ?_⟩
  rw [hThree, h218]
  unfold roundEven
  dsimp only
  split <;> omega

/-! ### Header injectivity of `w1Statement` and `w3Statement` -/

/-- The words of an admitted `w1` statement determine its three immediates,
its output register and its opening profile. -/
theorem w1Statement_words_injective
    (immXor immAnd immAdd outReg immXor' immAnd' immAdd' outReg' : UInt64) {k k' : Nat}
    (hs : (w1Statement immXor immAnd immAdd outReg k).admitted = true)
    (ht : (w1Statement immXor' immAnd' immAdd' outReg' k').admitted = true)
    (hWords : (w1Statement immXor immAnd immAdd outReg k).words =
      (w1Statement immXor' immAnd' immAdd' outReg' k').words) :
    immXor = immXor' ∧ immAnd = immAnd' ∧ immAdd = immAdd' ∧ outReg = outReg' ∧ k = k' := by
  have e := CircuitDynamicStatement.words_injective hs ht hWords
  have hp : w1PubInputs immXor immAnd immAdd outReg =
      w1PubInputs immXor' immAnd' immAdd' outReg' :=
    congrArg CircuitDynamicStatement.pubInputs e
  have hk : k = k' := congrArg CircuitDynamicStatement.logQueries e
  simp [w1PubInputs, laneWord] at hp
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hk⟩

/-- The words of an admitted `w3` statement determine the sixteen payload
bytes of the activation block, the scale, the quantized claim and the
opening profile. The block's own scale byte is not part of the claim: the
relation is over `dot32Unscaled`. -/
theorem w3Statement_words_injective (xBlock xBlock' : OcpMxBlock17) (scale scale' : Nat)
    (q q' : Int) {k k' : Nat}
    (hs : (w3Statement xBlock scale q k).admitted = true)
    (ht : (w3Statement xBlock' scale' q' k').admitted = true)
    (hWords : (w3Statement xBlock scale q k).words = (w3Statement xBlock' scale' q' k').words) :
    xBlock.payload = xBlock'.payload ∧ scale = scale' ∧ q = q' ∧ k = k' := by
  have e := CircuitDynamicStatement.words_injective hs ht hWords
  obtain ⟨hScale, hQ⟩ := of_decide_eq_true (w3Statement_inRange_of_admitted hs)
  obtain ⟨hScale', hQ'⟩ := of_decide_eq_true (w3Statement_inRange_of_admitted ht)
  have h218 : ((2 : Int) ^ 18) = 262144 := rfl
  rw [h218] at hQ hQ'
  have hp : w3PubInputs (packBlockHalf xBlock false) (packBlockHalf xBlock true) scale q =
      w3PubInputs (packBlockHalf xBlock' false) (packBlockHalf xBlock' true) scale' q' :=
    congrArg CircuitDynamicStatement.pubInputs e
  have hk : k = k' := congrArg CircuitDynamicStatement.logQueries e
  simp [w3PubInputs, laneWord] at hp
  obtain ⟨hLo, hHi, hS, hB⟩ := hp
  have hBlock : ({ xBlock with scale := 128 } : OcpMxBlock17) = { xBlock' with scale := 128 } := by
    rw [← unpackHalfBlock_packBlockHalf xBlock, ← unpackHalfBlock_packBlockHalf xBlock', hLo, hHi]
  have hSc : scale = scale' := by
    have h := congrArg UInt64.toNat hS
    rwa [UInt64.toNat_ofNat_of_lt' (show scale < 2 ^ 64 by omega),
      UInt64.toNat_ofNat_of_lt' (show scale' < 2 ^ 64 by omega)] at h
  have hQq : q = q' := by
    have h := congrArg UInt64.toNat hB
    rw [UInt64.toNat_ofNat_of_lt' (show (q + 65536).toNat < 2 ^ 64 by omega),
      UInt64.toNat_ofNat_of_lt' (show (q' + 65536).toNat < 2 ^ 64 by omega)] at h
    omega
  have hPay : ({ xBlock with scale := 128 } : OcpMxBlock17).payload =
      ({ xBlock' with scale := 128 } : OcpMxBlock17).payload :=
    congrArg OcpMxBlock17.payload hBlock
  exact ⟨hPay, hSc, hQq, hk⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
private theorem w3PrivateCase_evalClear :
    let xBlock := ocpBlockOfPaletteNibs xNib
    let wBlock := ocpBlockOfPaletteNibs wNib
    let q := roundEven (dot32Unscaled xBlock wBlock * Int.ofNat 3) 8
    w3Mxfp4Circuit.evalClear gf192RingModel
      (w3PubInputs (packBlockHalf xBlock false) (packBlockHalf xBlock true) 3 q)
      (w3BuildPrivWires xBlock wBlock 3) = true := by
  intro xBlock wBlock q
  -- Check the bit packing once. Each sparse access can then use a shift
  -- instead of traversing the witness array's underlying list.
  let bits : Nat :=
    0x00000000001000102c4a68f1d3b5970e2c4a68f1d3b5970e61b72af39e48d50c61b72af39e48d50c +
    0x000881030000000088083000000008800000000000008000000000030200600006600e4000000000 * 2^320 +
    0x00000060000c000000030070000000100020000000000000001800019801f80000000000c0000000 * 2^640 +
    0x8000000000030200600006600e400000000000000000001000100000000004004080000001000030 * 2^960 +
    0x0000001800019801f80000000000c000000000088103000000008808300000000880000000000000 * 2^1280 +
    0x00000000000000000400408000000100003000000060000c00000003007000000010002000000000 * 2^1600 +
    0x000000000000000e00400000002000100000000000000000000000f00000000e0000000000000000 * 2^1920 +
    0x00000000000000000000001800000000000000000000003000000000000000000000019000030004 * 2^2240 +
    0x0000000400080070000000000000000000000018000c0000000000000000000000000000003c0000 * 2^2560 +
    0x00001000000006402900000000000006000000000013001300000000000001c00000000024e024e3 * 2^2880
  have hbits : w3BuildPrivWires xBlock wBlock 3 =
      Array.ofFn (fun i : Fin w3NumWires => ofBit (bits.testBit i.val)) := by
    -- Convert concatenations before reducing. Array.append pushes each
    -- element of the right operand into the growing left array.
    have lanes (xs : Array (Nat × Nat × Array GF192Word)) :
        (xs.foldl (fun acc t => acc ++ t.2.2) #[]).toList =
          xs.toList.flatMap (fun t => t.2.2.toList) := by
      rw [← Array.foldl_toList, Array.foldl_toList_eq_flatMap
        (G := fun t => t.2.2.toList) (fun _ _ => Array.toList_append)]
      rfl
    rw [← Array.toList_inj]
    simp only [bits, xBlock, wBlock, w3BuildPrivWires, Array.toList_append, lanes,
      Array.toList_ofFn, natBitsArray, mulKx4Witness, rippleCarriesArray]
    decide +kernel
  -- Row factors and wire values are usually bits. Retain full field
  -- multiplication for arbitrary factors.
  let mul := fun a b =>
    if b = gf192Zero then gf192Zero else if b = gf192One then a
    else if a = gf192One then b else gf192MulExec a b
  have hmul : gf192MulExec = mul := by
    funext a b
    dsimp only [mul]
    split
    · subst b; exact gf192RingModel.mul_zero a
    split
    · subst b; exact gf192RingModel.mul_one a
    split
    · subst a; exact gf192RingModel.one_mul b
    · rfl
  have hmodel : gf192RingModel.mul = mul := hmul
  -- Expose the scale products in packed rows to the same ring laws.
  have hpack (k : Nat) (b : Nat → SparseAffine GF192Word) :
      packLaneAff k b = (List.range k).foldl
        (fun acc j => affAdd (affScale (laneWord (UInt64.ofNat (2 ^ j))) (b j)) acc)
        affZero := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [packLaneAff, ih, List.range_succ, List.foldl_append]
      rfl
  rw [hbits]
  simp only [ProvableCircuit.evalClear, w3Mxfp4Circuit, hpack, affScale, GateRow.eval,
    SparseAffine.eval, evalCoeff, Array.getElem?_ofFn, hmodel, hmul, List.all_append,
    Bool.and_eq_true, q, bits, xBlock, wBlock]
  -- Check the existing row groups separately to release the reduction cache.
  repeat' apply And.intro
  all_goals decide +kernel

/-- End-to-end byte-prover & byte-verifier completeness for `w3PrivateCase` for every `salt`. -/
theorem w3PrivateCase_proves (salt : Digest384)
    {logQueries : Nat} (hk : logQueries ≤ shippedLogQueries) :
    let c := w3PrivateCase salt logQueries
    ValidCircuitWitness c.statement c.witness = true ∧
    ∃ raw, proveCircuitBytes384 c.statement c.witness = some raw ∧
      raw.size ≤ Wire.circuitProofBytes c.statement.queries ∧
      verifyCircuitBytes384 c.statement raw = true := by
  intro c
  have hValid : ValidCircuitWitness c.statement c.witness = true := by
    simp only [ValidCircuitWitness, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨(w3Statement_admitted _ _ _ logQueries).mpr ⟨w3InRange_three _ _, hk⟩,
      w3BuildPrivWires_size _ _ 3⟩,
      w3PrivateCase_evalClear⟩
  obtain ⟨raw, hPrv, hCap, hVer, _⟩ := (proveCircuitBytes384_iff c.statement c.witness).mp hValid
  exact ⟨hValid, raw, hPrv, hCap, hVer⟩

end Aurora.Exec

end
