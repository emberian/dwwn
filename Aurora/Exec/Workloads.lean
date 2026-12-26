module

public import Aurora.Proof.MoeFold.SableAccumulator
public import Aurora.Exec.FastReceiver
public import Aurora.Exec.KeccakDuplexMerkle
public import Aurora.Protocol.Pool5
public import Aurora.Exec.StreamingSvoProver

set_option autoImplicit false

public section

namespace Aurora.Exec

open Aurora.Core Aurora.Core.Syntax Aurora.Target.Receiver
open Aurora.Protocol.CustodyAndSettlement Aurora.Proof.MoeFold
open Aurora.Exec.FieldsSoA Aurora.Exec.KeccakDuplexMerkle
open Aurora.Proof.MBP (intRingModel)

/-- One 64-bit lane as an element of the proof field. Lane XOR is field addition. -/
@[inline, expose] def laneWord (x : UInt64) : GF192Word := ⟨x,0,0⟩

@[inline, expose] def hashWords (h : Hash256) : List UInt64 := [h.w0,h.w1,h.w2,h.w3]

/-- One workload run: its public cells, its public boundary checks, the
receiver constraints over the cells, and the host's own verdict on the run.
The verdict is the prover's reason to refuse a bad run. It is not part of any
statement: a verifier sees only cells, checks and constraints. -/
structure Execution where
  cells : List UInt64
  checks : List ShellOp
  constraints : List (VOp GF192Word)
  ok : Bool

/-- The boundary checks and constraints as one receiver program. -/
@[expose] def Execution.receiver (e : Execution) : TwoStratumProg GF192Word :=
  ⟨[], e.checks, e.constraints⟩

/-- The public cells as field inputs of the receiver. -/
@[expose] def Execution.inputs (e : Execution) : Array GF192Word :=
  (e.cells.map laneWord).toArray

/-- Emit a committed RV64 XORI result and forward the same cell to the next instruction. -/
@[expose] def xoriCommit {ctx : List (Ty stdAlgSig × SecrecyLabel)}
    (pc imm : UInt64) (src : Expr stdAlgSig ctx [] (.word 64) .pub) :
    Term stdAlgSig ctx [] 0 0 (.word 64) .pub :=
  .shiftCommit .localProver pc .omega ⟨by decide, by decide⟩ .nil
    (.bvBin .bitXor .nil src (.litWord imm.toBitVec .nil))
    (.ret (Nat.le_refl 0) (.readCommitted (.deltaVar (.here (by decide) rfl .nil))))

@[expose] def stagedIsaBlock : Term stdAlgSig [] [] 0 0 (.word 64) .pub :=
  .letPhi .nil (xoriCommit 0 37 (.litWord 0x123456789abcdeff#64 .nil))
    (.letPhi .nil (xoriCommit 4 704 (.phiVar (.here rfl) .nil))
      (xoriCommit 8 1011 (.phiVar (.here rfl) .nil)))

@[expose] def w1StagedIsaBlock : Execution :=
  let st : MachineState :=
    { pc := 0, regs := fun _ => 0, mem := fun _ _ => 0
      transcript := [], sponge := keccakDuplexSponge, meter := 3, squeezeCursor := 0 }
  match (evalSem .nil .nil st stagedIsaBlock).1 with
  | .trapped _ _ => ⟨[], [], [], false⟩
  | .ok out final =>
    match final.transcript with
    | [0,0,a,4,0,b,8,0,c] =>
      let acc := gf64MulExec a (gf64MulExec b c)
      ⟨[37, 704, 1011, c, acc], [], [
        .loadInput 3, .loadInput 2, .addWires 0 1,
        .loadInput 1, .addWires 2 3,
        .mulWires 2 0, .mulWires 4 5,
        .loadInput 4, .subWires 6 7, .assertZero 8],
        UInt64.ofBitVec out == c⟩
    | _ => ⟨[], [], [], false⟩

/-- At each level, the next three siblings are roots of empty subtrees. -/
@[expose] def emptySiblings : Nat → Hash256 → List Pool5QuadStep
  | 0, _ => []
  | n+1, h => ⟨h,h,h⟩ :: emptySiblings n (pool5QuadHash h h h h)

/-- The leftmost subtree initially has two leaves. A JoinSplit fills slots 2
and 3, in order. The final witness must include the newly installed slot 2. -/
@[expose] def joinSplit : Pool5JoinSplitTx :=
  let asset := keccakLeafHash256 #[jsRouteTag,42]
  let key := keccakLeafHash256 #[jsBindTag,73]
  let note := fun (v nonce : UInt64) =>
    Pool5Note.mk asset v (pool5Owner keccakCompress256 key) (keccakLeafHash256 #[nonce])
  let a := note 83 11
  let b := note 57 12
  let c := note 49 13
  let d := note 84 14
  let cm := pool5Commit keccakCompress256
  let nf := pool5Nullifier keccakCompress256
  let z := zeroHash256
  let siblings := emptySiblings (pool5Depth - 1) (pool5QuadHash z z z z)
  ⟨asset, [⟨a,key,0,⟨cm b,z,z⟩ :: siblings,nf (cm a) key 0⟩,
           ⟨b,key,1,⟨cm a,z,z⟩ :: siblings,nf (cm b) key 1⟩],
    [(c,cm c), (d,cm d)], 0, 5, 2, jsRouteTag, jsBindTag,
    [(2,⟨cm a,cm b,z⟩ :: siblings), (3,⟨cm a,cm b,cm c⟩ :: siblings)]⟩

@[expose] def w2JoinSplit : Execution :=
  let tx := joinSplit
  match tx.inputs, tx.outputs with
  | [x,y], [(_,c),(_,d)] =>
    let a := pool5Commit keccakCompress256 x.note
    let b := pool5Commit keccakCompress256 y.note
    let z := zeroHash256
    let siblings := emptySiblings (pool5Depth - 1) (pool5QuadHash z z z z)
    let root := pool5QuadRoot 0 (pool5QuadHash a b z z) siblings
    let newRoot := pool5QuadRoot 0 (pool5QuadHash a b c d) siblings
    let sender := keccakLeafHash256 #[jsRouteTag,74]
    let n : PendingNote := ⟨0,keccakCompress256 a x.spendKey,keccakCompress256 a sender,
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
    let bindWord := gf64MulExec (root.w0 ^^^ x.nullifier.w0)
      (c.w0 ^^^ d.w0 ^^^ UInt64.ofNat tx.publicWithdraw ^^^ UInt64.ofNat tx.relayerFee)
    ⟨hashWords root ++ hashWords x.nullifier ++ hashWords y.nullifier ++
       hashWords c ++ hashWords d ++
       [UInt64.ofNat tx.publicDeposit, UInt64.ofNat tx.publicWithdraw,
        UInt64.ofNat tx.relayerFee, bindWord],
     [.checkBoundary .authenticatedInput root (pool5QuadRoot x.leafIdx a x.path),
      .checkBoundary .authenticatedInput root (pool5QuadRoot y.leafIdx b y.path)],
     [.loadInput 0, .loadInput 4, .addWires 0 1,
      .loadInput 12, .loadInput 16, .addWires 3 4,
      .loadInput 21, .loadInput 22, .addWires 6 7,
      .addWires 5 8, .mulWires 2 9,
      .loadInput 23, .subWires 10 11, .assertZero 12],
     ok && total == used⟩
  | _, _ => ⟨[], [], [], false⟩

@[expose] def xNib (i : Fin 32) : Fin 16 := ⟨(5*i.val+3)%16, by omega⟩
@[expose] def wNib (i : Fin 32) : Fin 16 := ⟨(7*i.val+1)%16, by omega⟩

@[expose] def roundEven (n d : Int) : Int :=
  let q := n / d
  let t := 2 * (n % d)
  if t > d || (t == d && q % 2 != 0) then q+1 else q

open StreamingSvoProver Aurora.Proof.OcpMxfp4AndTopK in
/-- The conformance vector uses the doubled palette, hence scale byte 128.
At the all-half row point the first polynomial sums to the dot divided by 32.
All later rounds bind to zero, selecting the first lane at the terminal. -/
@[expose] def workloadMxDot : Int :=
  let digit := fun i : Fin 32 => (paletteToOcp (wNib i)).val
  let block : OcpMxBlock17 := ⟨Vector.ofFn fun i =>
    UInt8.ofNat (digit ⟨2*i.val, by omega⟩ + 16*digit ⟨2*i.val+1, by omega⟩), 128⟩
  let x := fun i : Nat => e2m1Val Word.model (xNib ⟨i % 32, by omega⟩)
  let half := Word.ofRaw (UInt64.ofNat ((fp61Mod+1)/2))
  let rounds := List.replicate 5 (half, Word.zero)
  match proveMxChecked #[block] rounds (some x) 5 with
  | some ⟨g :: _, _⟩ =>
    let mean := Word.add (g.eval Word.model Word.zero) (g.eval Word.model Word.one)
    let v := (Word.mul (Word.ofRaw 32) mean).val.toNat
    if v ≤ fp61Mod/2 then Int.ofNat v else (v : Int) - fp61Mod
  | _ => 4609

/-- Deterministic conformance vector. A private execution must supply a fresh pad. -/
@[expose] def mxfpExecution (pad : GF192Word) : Execution :=
  let dot := mxfp4MicroBlockDotInt xNib wNib
  let svo := workloadMxDot
  let scale : Int := 3
  let blinded := otpBlind gf192RingModel .hid ⟨UInt64.ofNat scale.toNat,0,0⟩ pad
  let q := roundEven (dot * scale) 8
  let r := dot * scale - 8*q
  let x := fun (_ : Fin 1) i => e2m1PaletteInt (xNib i)
  let w := fun i (j : Fin 2) => e2m1PaletteInt (if j.val == 0 then wNib i else xNib i)
  let y := fun (_ : Fin 1) (j : Fin 2) =>
    if j.val == 0 then svo else mxfp4MicroBlockDotInt xNib xNib
  let challenge := keccakLeafHash256 #[blinded.w0,blinded.w1,blinded.w2]
  let tap := fun (j : Fin 2) => Int.ofNat (if j.val == 0 then challenge.w0.toNat else challenge.w1.toNat)
  let l := matVec intRingModel x (matVec intRingModel w tap) 0
  let rr := matVec intRingModel y tap 0
  let bias := fun v : Int => UInt64.ofNat (v + 8192).toNat
  let qBias := bias q
  let bindWord := gf64MulExec (qBias ^^^ blinded.w0) (blinded.w1 ^^^ blinded.w2)
  ⟨[qBias, blinded.w0, blinded.w1, blinded.w2, bindWord],
   [], [.loadInput 0, .loadInput 1, .addWires 0 1,
        .loadInput 2, .loadInput 3, .addWires 3 4,
        .mulWires 2 5, .loadInput 4, .subWires 6 7, .assertZero 8],
   decide (-4608 ≤ dot ∧ dot ≤ 4608) && dot == svo && l == rr &&
   (r.natAbs < 4 || (r.natAbs == 4 && q%2 == 0))⟩

@[expose] def w3Mxfp4MicroBlock : Execution :=
  let seed := keccakLeafHash256 #[0x4d58465034, 32]
  mxfpExecution ⟨seed.w0, seed.w1, seed.w2⟩

@[expose] def executeWorkload : ExecWorkloadId → Execution
  | .w1StagedIsaBlock => w1StagedIsaBlock
  | .w2JoinSplit => w2JoinSplit
  | .w3Mxfp4MicroBlock => w3Mxfp4MicroBlock

section
open Aurora.Proof.FoldCore Aurora.Proof.SableMoeBlock

/-- Transparent Sable execution returns the extended local transcript
only after checking the integer receipts and the accumulator boundary. -/
@[expose] def checkedSableTranscript {d h e : Nat} (ch : Fp61) (coins : Nat → Fp61 × Fp61)
    (ls : List (SableLayerReceipt d h e)) (x : SableVec d) (acc : FoldAcc Fp61) :
    Option (List UInt64) :=
  (runSableAccumulator ch coins ls x acc).map fun result => result.2.transcriptDigest

theorem checkedSableTranscript_iff {d h e : Nat} (ch : Fp61) (coins : Nat → Fp61 × Fp61)
    (ls : List (SableLayerReceipt d h e)) (x : SableVec d) (acc : FoldAcc Fp61)
    (sorted : StrictlySortedRamSlots acc.ramBoundary = true) (words : List UInt64) :
    checkedSableTranscript ch coins ls x acc = some words ↔
      verifySableChain ls x = true ∧
      acc.transcriptDigest ++ (projectSableChain ch (ls.map (·.params)) x).flatMap sableLayerWords =
        words := by
  unfold checkedSableTranscript
  by_cases valid : verifySableChain ls x = true
  · obtain ⟨st, out, ok, _, _, _, _, digest⟩ :=
      runSableAccumulator_exact ch coins ls x acc sorted valid
    simp only [ok, Option.map_some, Option.some.injEq, digest, valid, true_and]
  · simp [runSableAccumulator, valid]

end

end Aurora.Exec

end
