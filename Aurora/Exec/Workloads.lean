module

public import Aurora.Exec.FastReceiver
public import Aurora.Exec.KeccakDuplexMerkle
public import Aurora.Protocol.CustodyAndDreggFi
public import Aurora.Proof.MoeFold

set_option autoImplicit false

public section

namespace Aurora.Exec

open Aurora.Core Aurora.Core.Syntax Aurora.Target.Receiver
open Aurora.Protocol.CustodyAndDreggFi Aurora.Proof.MoeFold
open Aurora.Exec.FieldsSoA Aurora.Exec.KeccakDuplexMerkle
open Aurora.Proof.MBP (intRingModel)

@[inline, expose] def laneWord (x : UInt64) : GF2_192 :=
  ⟨⟨x.toBitVec⟩, GF2_64.zero, GF2_64.zero⟩

@[inline, expose] def hashWords (h : Hash256) : List UInt64 := [h.w0,h.w1,h.w2,h.w3]

structure Execution where
  cells : List UInt64
  checks : List ShellOp
  constraints : List (VOp GF2_192)
  ok : Bool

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
  let st : MachineState := { pc := 0, regs := fun _ => 0, mem := fun _ _ => 0,
    transcript := [], sponge := keccakDuplexSponge, meter := 3, squeezeCursor := 0 }
  match (evalSem .nil .nil st stagedIsaBlock).1 with
  | .trapped _ _ => ⟨[], [], [], false⟩
  | .ok out final =>
    match final.transcript with
    | [0,0,a,4,0,b,8,0,c] =>
      ⟨[a,b,c], [], [
        .loadConst (laneWord 0x123456789abcdeff), .loadConst (laneWord 37),
        .addWires 0 1, .loadInput 0, .subWires 2 3, .assertZero 4,
        .loadConst (laneWord 704), .addWires 3 5, .loadInput 1, .subWires 6 7, .assertZero 8,
        .loadConst (laneWord 1011), .addWires 7 9, .loadInput 2, .subWires 10 11, .assertZero 12],
        UInt64.ofBitVec out == c⟩
    | _ => ⟨[], [], [], false⟩

@[expose] def joinSplit : Pool5JoinSplitTx :=
  ⟨[83, 57], [49, 84], 0, 5, 2, jsRouteTag, jsBindTag⟩

/-- Sparse binary authentication above the two adjacent input notes. -/
@[expose] def emptySiblings : Nat → Hash256 → List MerkleStep256
  | 0, _ => []
  | n+1, h => ⟨h, true⟩ :: emptySiblings n (keccakCompress256 h h)

@[expose] def w2DreggFiJoinSplit : Execution :=
  let cm := fun (amount nonce : Nat) =>
    keccakLeafHash256 #[jsBindTag, UInt64.ofNat amount, UInt64.ofNat nonce]
  let a := cm (joinSplit.inValues[0]?.getD 0) 11
  let b := cm (joinSplit.inValues[1]?.getD 0) 12
  let c := cm (joinSplit.outValues[0]?.getD 0) 13
  let d := cm (joinSplit.outValues[1]?.getD 0) 14
  let siblings := emptySiblings 15 (keccakCompress256 zeroHash256 zeroHash256)
  let pa : List MerkleStep256 := ⟨b,true⟩ :: siblings
  let pb : List MerkleStep256 := ⟨a,false⟩ :: siblings
  let root := computeMerkleRoot256 keccakCompress256 a pa
  let nf := fun note => deriveNoteNullifier keccakCompress256 note
    (keccakLeafHash256 #[jsRouteTag,42]) .recipientClaim
  let n0 := nf a
  let n1 := nf b
  let total := listSumNat joinSplit.inValues + joinSplit.publicDeposit
  let used := listSumNat joinSplit.outValues + joinSplit.publicWithdraw + joinSplit.relayerFee
  ⟨[UInt64.ofNat total, UInt64.ofNat used] ++ hashWords root ++ hashWords n0 ++ hashWords n1 ++
     hashWords c ++ hashWords d,
   [.verifyMerkle256 a root pa, .verifyMerkle256 b root pb],
   [.loadInput 0, .loadInput 1, .subWires 0 1, .assertZero 2],
   checkPool5JoinSplit joinSplit && n0 != n1 && pa.length == 16 && pb.length == 16⟩

@[expose] def xNib (i : Fin 32) : Fin 16 := ⟨(5*i.val+3)%16, by omega⟩
@[expose] def wNib (i : Fin 32) : Fin 16 := ⟨(7*i.val+1)%16, by omega⟩

@[expose] def roundEven (n d : Int) : Int :=
  let q := n / d
  let t := 2 * (n % d)
  if t > d || (t == d && q % 2 != 0) then q+1 else q

/-- Deterministic conformance vector. A private execution must supply a fresh pad. -/
@[expose] def mxfpExecution (pad : GF192Word) : Execution :=
  let dot := mxfp4MicroBlockDotInt xNib wNib
  let svo := mxfp4SvoDot intRingModel ⟨wNib,1⟩ (fun i => e2m1PaletteInt (xNib i))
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
  ⟨[bias dot, bias svo, bias q, blinded.w0, blinded.w1, blinded.w2, UInt64.ofNat l.natAbs],
   [], [.loadInput 0, .loadInput 1, .subWires 0 1, .assertZero 2],
   decide (-4608 ≤ dot ∧ dot ≤ 4608) && dot == svo && l == rr &&
   (r.natAbs < 4 || (r.natAbs == 4 && q%2 == 0))⟩

@[expose] def w3Mxfp4MicroBlock : Execution :=
  let seed := keccakLeafHash256 #[0x4d58465034, 32]
  mxfpExecution ⟨seed.w0, seed.w1, seed.w2⟩

@[expose] def executeWorkload : ExecWorkloadId → Execution
  | .w1StagedIsaBlock => w1StagedIsaBlock
  | .w2DreggFiJoinSplit => w2DreggFiJoinSplit
  | .w3Mxfp4MicroBlock => w3Mxfp4MicroBlock

end Aurora.Exec

end
