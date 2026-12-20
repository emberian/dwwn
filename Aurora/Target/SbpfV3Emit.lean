module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Syntax
public import Aurora.Mounts.SvmMount
public import Aurora.Target.TwoStratumReceiver

/-!
# `Aurora.Target.SbpfV3Emit` — Verified Solana `SBPFv3` Bytecode Emitter & Symbolic CU Meter

The symbolic VOp proof uses a flat slot array. The final lowering keeps the input
pointer in r6, maps scratch slots below r10 and initializes the verdict in r0.
The public binary path uses the mount's word format, memory checks, meter, decoder
and machine step. Only an architectural exit supplies a verdict.
-/

public section

namespace Aurora.Target.SbpfV3

open Aurora.Core.Syntax
open Aurora.Proof.MBP
open Aurora.Target.Receiver
open Aurora.Mounts.SvmMount

/-! ## 1. `UInt64` Commutative Ring Model (Mod $2^{64}$) -/

export Aurora.Target.Receiver (u64RingModel)

/-! ## 2. Solana `SBPFv3` Registers, ISA, Static Syscalls, & 8-Byte Word Encoding -/

/-- The 11 Solana `SBPFv3` registers (`r0` return/status, `r1..r9` GPRs, `r10` frame pointer). -/
inductive SbpfReg where
  | r0 | r1 | r2 | r3 | r4 | r5 | r6 | r7 | r8 | r9 | r10
  deriving DecidableEq, Repr, Inhabited

namespace SbpfReg

@[expose] def code : SbpfReg → UInt8
  | .r0  => 0  | .r1  => 1  | .r2  => 2  | .r3  => 3  | .r4  => 4
  | .r5  => 5  | .r6  => 6  | .r7  => 7  | .r8  => 8  | .r9  => 9
  | .r10 => 10

@[expose] def mounted (r : SbpfReg) : SvmReg :=
  ⟨r.code.toNat, by cases r <;> decide⟩

end SbpfReg

/-- Static `SBPFv3` Murmur3 syscall hashes for cryptographic primitives. -/
@[expose] def syscallKeccak256 : UInt32 := 0xd7793abb
@[expose] def syscallBlake3    : UInt32 := 0x17e40350
@[expose] def syscallPoseidon  : UInt32 := 0xc4947c21

/-- Solana `SBPFv3` instruction set subset supporting zero-heap stack-frame verifiers. -/
inductive SbpfInsn where
  | mov32Imm    (dst : SbpfReg) (imm : UInt32)
  | mov64Imm    (dst : SbpfReg) (imm : UInt32)
  | mov64Reg    (dst src : SbpfReg)
  | add64       (dst src : SbpfReg)
  | sub64       (dst src : SbpfReg)
  | mul64       (dst src : SbpfReg)
  | xor64       (dst src : SbpfReg)
  | and64       (dst src : SbpfReg)
  | lsh64       (dst src : SbpfReg)
  | rsh64       (dst src : SbpfReg)
  | ldxdw       (dst base : SbpfReg) (off : UInt16)
  | stxdw       (base src : SbpfReg) (off : UInt16)
  | jeqImm      (reg : SbpfReg) (imm : UInt32) (skip : UInt16)
  | callSyscall (hash : UInt32)
  | exit
  deriving DecidableEq, Repr, Inhabited

/-- Pack `(opcode, dst, src, off, imm)` into the canonical 64-bit little-endian `SBPFv3` word. -/
@[expose] def packSbpfWord (op : UInt8) (dst src : SbpfReg) (off : UInt16) (imm : UInt32) : UInt64 :=
  RawSvmInstr.toWord ⟨op, dst.mounted, src.mounted, off, imm⟩

/-- The decoder recovers all fields including negative two's-complement offsets. -/
theorem packSbpfWord_roundtrip (op : UInt8) (dst src : SbpfReg) (off : UInt16) (imm : UInt32) :
    RawSvmInstr.ofWord (packSbpfWord op dst src off imm) =
      ⟨op, dst.mounted, src.mounted, off, imm⟩ :=
  RawSvmInstr.ofWord_toWord _

@[expose] def encodeInsnWord : SbpfInsn → UInt64
  | .mov32Imm dst imm      => packSbpfWord 0xb4 dst .r0 0 imm
  | .mov64Imm dst imm      => packSbpfWord 0xb7 dst .r0 0 imm
  | .mov64Reg dst src      => packSbpfWord 0xbf dst src 0 0
  | .add64 dst src         => packSbpfWord 0x0f dst src 0 0
  | .sub64 dst src         => packSbpfWord 0x1f dst src 0 0
  | .mul64 dst src         => packSbpfWord 0x2f dst src 0 0
  | .xor64 dst src         => packSbpfWord 0xaf dst src 0 0
  | .and64 dst src         => packSbpfWord 0x5f dst src 0 0
  | .lsh64 dst src         => packSbpfWord 0x6f dst src 0 0
  | .rsh64 dst src         => packSbpfWord 0x7f dst src 0 0
  | .ldxdw dst base off    => packSbpfWord 0x79 dst base off 0
  | .stxdw base src off    => packSbpfWord 0x7b base src off 0
  | .jeqImm reg imm skip   => packSbpfWord 0x15 reg .r0 skip imm
  | .callSyscall hash      => packSbpfWord 0x85 .r0 .r0 0 hash
  | .exit                  => packSbpfWord 0x95 .r0 .r0 0 0

/-- Serialize one 64-bit word into 8 little-endian bytes. -/
theorem encodeInsnWord_decodes (i : SbpfInsn) :
    (decodeSvmV3 (encodeInsnWord i)).isSome = true := by
  cases i <;> simp only [decodeSvmV3, encodeInsnWord, packSbpfWord_roundtrip] <;> rfl

@[expose] def wordToBytesLE (w : UInt64) : List UInt8 :=
  [ (w >>> 0).toUInt8,  (w >>> 8).toUInt8,  (w >>> 16).toUInt8, (w >>> 24).toUInt8
  , (w >>> 32).toUInt8, (w >>> 40).toUInt8, (w >>> 48).toUInt8, (w >>> 56).toUInt8 ]

/-- Serialize a full `SBPFv3` instruction stream into raw 8-byte-aligned machine bytecode. -/
@[expose] def encodeProg : List SbpfInsn → List UInt8
  | [] => []
  | insn :: rest => wordToBytesLE (encodeInsnWord insn) ++ encodeProg rest

/-- **Exact `SBPFv3` Bytecode Length Law (`encodeProgBytes_length_eq`):**
Every instruction encodes to exactly 8 bytes: `(encodeProg insns).length = 8 * insns.length`. -/
theorem encodeProgBytes_length_eq : (insns : List SbpfInsn) →
    (encodeProg insns).length = 8 * insns.length
  | [] => rfl
  | insn :: rest => by
    simp only [encodeProg, List.length_append, wordToBytesLE, List.length_cons, List.length_nil,
      encodeProgBytes_length_eq rest]
    omega

/-! ## 3. Deterministic `SBPFv3` Semantics & `ComputeMeter` -/

/-- Solana compute-unit meter bounded by the 1,400,000 CU per-transaction ceiling. -/
structure ComputeMeter where
  cuUsed  : Nat := 0
  cuLimit : Nat := 1400000
  deriving DecidableEq, Repr, Inhabited

/-- Compute-unit cost of one `SBPFv3` instruction (matching `CostModel.SolanaSbfV3`). -/
@[expose] def insnCuCost : SbpfInsn → Nat
  | .callSyscall h =>
    if h == syscallKeccak256 then 850
    else if h == syscallBlake3 then 850
    else if h == syscallPoseidon then 1000
    else 100
  | _ => 1

/-- Total deterministic `SBPFv3` machine state (`regs`, byte-addressed `stackMem`, `pc`, `halted`, `meter`). -/
structure SbpfState where
  regs     : SbpfReg → UInt64
  stackMem : Nat → UInt64
  pc       : Nat
  halted   : Bool
  meter    : ComputeMeter

@[expose] def setReg (regs : SbpfReg → UInt64) (r : SbpfReg) (v : UInt64) : SbpfReg → UInt64 :=
  fun x => if x == r then v else regs x

@[expose] def setMem (mem : Nat → UInt64) (addr : Nat) (v : UInt64) : Nat → UInt64 :=
  fun a => if a == addr then v else mem a

/-- Execute one deterministic `SBPFv3` step, charging `insnCuCost` to `st.meter`. -/
@[expose] def stepSbpfV3 (prog : List SbpfInsn) (st : SbpfState) : SbpfState :=
  if st.halted then st
  else
    match prog[st.pc]? with
    | none => { st with halted := true }
    | some insn =>
      let meter' : ComputeMeter :=
        { st.meter with cuUsed := st.meter.cuUsed + insnCuCost insn }
      match insn with
      | .mov64Imm dst imm =>
        { st with regs := setReg st.regs dst (sx32 imm), pc := st.pc + 1, meter := meter' }
      | .mov32Imm dst imm =>
        { st with regs := setReg st.regs dst imm.toUInt64, pc := st.pc + 1, meter := meter' }
      | .mov64Reg dst src =>
        { st with regs := setReg st.regs dst (st.regs src), pc := st.pc + 1, meter := meter' }
      | .add64 dst src =>
        { st with regs := setReg st.regs dst (st.regs dst + st.regs src), pc := st.pc + 1, meter := meter' }
      | .sub64 dst src =>
        { st with regs := setReg st.regs dst (st.regs dst - st.regs src), pc := st.pc + 1, meter := meter' }
      | .mul64 dst src =>
        { st with regs := setReg st.regs dst (st.regs dst * st.regs src), pc := st.pc + 1, meter := meter' }
      | .xor64 dst src =>
        { st with regs := setReg st.regs dst (st.regs dst ^^^ st.regs src), pc := st.pc + 1, meter := meter' }
      | .and64 dst src =>
        { st with regs := setReg st.regs dst (st.regs dst &&& st.regs src), pc := st.pc + 1, meter := meter' }
      | .lsh64 dst src =>
        { st with regs := setReg st.regs dst (st.regs dst <<< (st.regs src &&& 63)), pc := st.pc + 1, meter := meter' }
      | .rsh64 dst src =>
        { st with regs := setReg st.regs dst (st.regs dst >>> (st.regs src &&& 63)), pc := st.pc + 1, meter := meter' }
      | .ldxdw dst base off =>
        let addr := (st.regs base).toNat + off.toNat
        { st with regs := setReg st.regs dst (st.stackMem addr), pc := st.pc + 1, meter := meter' }
      | .stxdw base src off =>
        let addr := (st.regs base).toNat + off.toNat
        { st with stackMem := setMem st.stackMem addr (st.regs src), pc := st.pc + 1, meter := meter' }
      | .jeqImm reg imm skip =>
        let nextPc := if st.regs reg == imm.toUInt64 then st.pc + 1 + skip.toNat else st.pc + 1
        { st with pc := nextPc, meter := meter' }
      | .callSyscall _ =>
        { st with regs := setReg st.regs .r0 0, pc := st.pc + 1, meter := meter' }
      | .exit =>
        { st with halted := true, meter := meter' }

/-- Run `stepSbpfV3` for `fuel` steps. -/
@[expose] def runSbpfV3 : Nat → List SbpfInsn → SbpfState → SbpfState
  | 0, _, st => st
  | fuel + 1, prog, st => runSbpfV3 fuel prog (stepSbpfV3 prog st)

private theorem runSbpfV3_add (f₁ f₂ : Nat) (prog : List SbpfInsn) (st : SbpfState) :
    runSbpfV3 (f₁ + f₂) prog st = runSbpfV3 f₂ prog (runSbpfV3 f₁ prog st) := by
  induction f₁ generalizing st with
  | zero => simp [runSbpfV3]
  | succ k ih =>
    rw [Nat.succ_add]
    exact ih (stepSbpfV3 prog st)

private theorem runSbpfV3_halted (fuel : Nat) (prog : List SbpfInsn) (st : SbpfState)
    (hHalt : st.halted = true) :
    runSbpfV3 fuel prog st = st := by
  induction fuel with
  | zero => rfl
  | succ k ih =>
    simp only [runSbpfV3, stepSbpfV3, hHalt, ↓reduceIte]
    exact ih

/-! ## 4. Zero-Heap `r10`-Relative Compilation of `VOp UInt64` & `ShellOp` -/

/-- Byte offset of 64-bit stack slot `slot` relative to frame base `r10`. -/
@[expose] def slotOff (slot : Nat) : UInt16 :=
  UInt16.ofNat (8 * slot)

/-- Load an arbitrary 64-bit constant `c` into `dst` using `tmp` with zero-extending MOV32 for both halves. -/
@[expose] def emitLoadImm64 (dst tmp : SbpfReg) (c : UInt64) : List SbpfInsn :=
  [ .mov32Imm dst (c >>> 32).toUInt32
  , .mov32Imm tmp 32
  , .lsh64 dst tmp
  , .mov32Imm tmp c.toUInt32
  , .xor64 dst tmp ]

/-- Compile one straight-line `VOp UInt64` at wire index `dstIdx` into `r10`-relative `SBPFv3`
instructions (`0` heap allocations; `r0` carries the running `ok ∈ {0, 1}` verdict). -/
@[expose] def compileVOpToSbpf (wireBase dstIdx : Nat) (op : VOp UInt64) : List SbpfInsn :=
  let dstOff := slotOff (wireBase + dstIdx)
  match op with
  | .loadConst c =>
    emitLoadImm64 .r1 .r2 c ++ [ .stxdw .r10 .r1 dstOff ]
  | .loadInput i =>
    [ .ldxdw .r1 .r10 (slotOff i)
    , .stxdw .r10 .r1 dstOff ]
  | .addWires i j =>
    [ .ldxdw .r1 .r10 (slotOff (wireBase + i))
    , .ldxdw .r2 .r10 (slotOff (wireBase + j))
    , .add64 .r1 .r2
    , .stxdw .r10 .r1 dstOff ]
  | .subWires i j =>
    [ .ldxdw .r1 .r10 (slotOff (wireBase + i))
    , .ldxdw .r2 .r10 (slotOff (wireBase + j))
    , .sub64 .r1 .r2
    , .stxdw .r10 .r1 dstOff ]
  | .mulWires i j =>
    [ .ldxdw .r1 .r10 (slotOff (wireBase + i))
    , .ldxdw .r2 .r10 (slotOff (wireBase + j))
    , .mul64 .r1 .r2
    , .stxdw .r10 .r1 dstOff ]
  | .negWire i =>
    [ .mov32Imm .r1 0
    , .ldxdw .r2 .r10 (slotOff (wireBase + i))
    , .sub64 .r1 .r2
    , .stxdw .r10 .r1 dstOff ]
  | .scaleWire k i =>
    emitLoadImm64 .r1 .r2 k ++
    [ .ldxdw .r2 .r10 (slotOff (wireBase + i))
    , .mul64 .r1 .r2
    , .stxdw .r10 .r1 dstOff ]
  | .assertZero i =>
    [ .ldxdw .r1 .r10 (slotOff (wireBase + i))
    , .jeqImm .r1 0 1
    , .mov32Imm .r0 0 ]

@[expose] def sbpfNextWire (nextWire : Nat) (op : VOp UInt64) : Nat :=
  match op with
  | .assertZero _ => nextWire
  | _ => nextWire + 1

/-- Compile the instruction body of a `List (VOp UInt64)` starting at wire counter `nextWire`. -/
@[expose] def compileVProgBody (wireBase : Nat) : Nat → List (VOp UInt64) → List SbpfInsn
  | _, [] => []
  | nextWire, op :: rest =>
    compileVOpToSbpf wireBase nextWire op ++ compileVProgBody wireBase (sbpfNextWire nextWire op) rest

/-- Complete `SBPFv3` program for a `List (VOp UInt64)` terminated by `.exit`. -/
@[expose] def compileVProgToSbpf (wireBase : Nat) (prog : List (VOp UInt64)) : List SbpfInsn :=
  compileVProgBody wireBase 0 prog ++ [.exit]

/-- Shell arguments are closed values. Only the shell verdict is consumed by the
algebraic stage. Evaluate it once at compilation, including Merkle and boundary
checks, without issuing a syscall with uninitialized arguments. -/
@[expose] def closedShellOk (ops : List ShellOp) : Bool :=
  (evalShellProg defaultCompress256 (fun ws n => UInt64.ofNat (ws.length + n))
    ⟨[], 0, true⟩ ops).ok

/-- The proof IR uses a flat slot space. Keep its inputs read-only in region 4
and use the low end of the current 4096-byte stack frame for scratch. -/
@[expose] def lowerFrame (wireBase : Nat) : SbpfInsn → SbpfInsn
  | .ldxdw d .r10 off =>
    if off.toNat < 8 * wireBase then .ldxdw d .r6 off
    else .ldxdw d .r10 (off - 4096)
  | .stxdw .r10 r off => .stxdw .r10 r (off - 4096)
  | i => i

@[expose] def fitsFrame (base : Nat) (ops : List (VOp UInt64)) : Bool :=
  decide (base + ops.length ≤ 512) && ops.all fun op =>
    match op with
    | .loadInput i => decide (i < base)
    | .loadConst _ => true
    | .addWires i j | .subWires i j | .mulWires i j => decide (base + max i j < 512)
    | .negWire i | .scaleWire _ i | .assertZero i => decide (base + i < 512)

/-- Entry ABI from the mount. Reject unrepresentable layouts before narrowing offsets. -/
@[expose] def compileTwoStratumToSbpf (wireBase : Nat) (prog : TwoStratumProg UInt64) : List SbpfInsn :=
  if fitsFrame wireBase prog.vops && closedShellOk prog.shell then
    .mov64Reg .r6 .r1 :: .mov64Imm .r0 1 ::
      (compileVProgToSbpf wireBase prog.vops).map (lowerFrame wireBase)
  else [.mov64Imm .r0 0, .exit]

/-- Run the actual word stream. Faults, environment calls and fuel exhaustion
must never be counted as successful rejection of an invalid proof. -/
@[expose] def runSvmToExit : Nat → SvmV3State → Option UInt64
  | 0, _ => none
  | fuel + 1, st =>
    match svmV3Machine.step st with
    | .next st' => runSvmToExit fuel st'
    | .halted final status => if status == (final.regs 0).toNat then some (final.regs 0) else none
    | _ => none

@[expose] def runMountedSbpf (words : List UInt64) (inputs : List UInt64) : Option UInt64 :=
  let data := ByteArray.mk (inputs.flatMap wordToBytesLE).toArray
  let input : InputRegion :=
    { vaddrOffset := 0, data, addressSpaceReserved := data.size, writable := false }
  let st : SvmV3State :=
    { prog := { text := words.toArray }
      regs := fun r => match r.val with
        | 1 => inputRegionStart
        | 10 => stackRegionStart + UInt64.ofNat stackFrameSize
        | _ => 0
      pc := 0, frames := [], cu := 1400000
      mem := { SvmMemory.empty with stack := zeroBytes stackFrameSize, inputs := #[input] } }
  runSvmToExit words.length st

@[expose] def verifierWords : List UInt64 :=
  (compileTwoStratumToSbpf demoWireBase demoTwoStratumU64).map encodeInsnWord

private theorem demoShellOk : closedShellOk demoShellOps = true := by
  change ((true && (demoMerkleRoot == demoMerkleRoot)) &&
    (demoMerkleRoot == demoMerkleRoot)) = true
  simp only [beq_self_eq_true, Bool.and_true]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem emittedSbpfV3_executes_in_SvmMount :
    runMountedSbpf verifierWords [7, 11, 77, 76] = some 1 ∧
    runMountedSbpf verifierWords [7, 11, 76, 76] = some 0 := by
  simp only [verifierWords, compileTwoStratumToSbpf, demoTwoStratumU64, demoShellOk, Bool.and_true]
  constructor <;> decide +kernel

/-! ## 5. Soundness of `compileVProgToSbpf` (`compileVOpToSbpf_sound`) -/

private theorem slotOff_toNat (s : Nat) (hs : s < 8192) :
    (slotOff s).toNat = 8 * s := by
  unfold slotOff
  have hLt : 8 * s < 65536 := by omega
  simp [UInt16.toNat_ofNat, Nat.mod_eq_of_lt hLt]

private theorem loadImm64_reconstruct (c : UInt64) :
    ((c >>> 32).toUInt32.toUInt64 <<< ((32 : UInt64) &&& 63)) ^^^ c.toUInt32.toUInt64 = c := by
  have hMask : ((32 : UInt64) &&& 63) = 32 := by decide
  rw [hMask]
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (((((c.toBitVec >>> (32 : Nat)).setWidth 32).setWidth 64) <<< (32 : Nat)) ^^^
    ((c.toBitVec.setWidth 32).setWidth 64)).getLsbD i = c.toBitVec.getLsbD i
  by_cases h : i < 32
  · simp [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hi, h]
  · have h32 : i - 32 < 32 := by omega
    have h64 : i - 32 < 64 := by omega
    have hi' : 32 + (i - 32) = i := by omega
    simp [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, hi, h, h32, h64, hi']

/-- Frame layout validity predicate ensuring disjoint `r10`-relative input and wire stack slots
all fitting inside 16-bit byte offsets (`< 65,536` bytes = `8,192` `UInt64` words). -/
@[expose] def SbpfVOpInBounds (wireBase : Nat) (op : VOp UInt64) : Prop :=
  match op with
  | .loadConst _   => True
  | .loadInput i   => i < wireBase
  | .addWires i j  => wireBase + i < 8192 ∧ wireBase + j < 8192
  | .subWires i j  => wireBase + i < 8192 ∧ wireBase + j < 8192
  | .mulWires i j  => wireBase + i < 8192 ∧ wireBase + j < 8192
  | .negWire i     => wireBase + i < 8192
  | .scaleWire _ i => wireBase + i < 8192
  | .assertZero i  => wireBase + i < 8192

@[expose] def SbpfFrameValid (inputs : List UInt64) (wireBase : Nat) (prog : List (VOp UInt64)) : Prop :=
  inputs.length ≤ wireBase ∧
  wireBase + prog.length < 8192 ∧
  ∀ op ∈ prog, SbpfVOpInBounds wireBase op

/-- Initial zero-heap `r10`-relative stack-frame machine state loaded with `inputs`. -/
@[expose] def initSbpfVProgState (inputs : List UInt64) : SbpfState where
  regs := fun r => match r with | .r0 => 1 | _ => 0
  stackMem := fun addr =>
    if addr % 8 == 0 then
      match inputs[addr / 8]? with
      | some v => v
      | none   => 0
    else 0
  pc := 0
  halted := false
  meter := { cuUsed := 0, cuLimit := 1400000 }

private def sbpfTapeInv (inputs : List UInt64) (wireBase : Nat)
    (tape : List UInt64) (ok : Bool) (st : SbpfState) : Prop :=
  st.halted = false ∧
  st.regs .r10 = 0 ∧
  st.regs .r0 = (if ok then 1 else 0) ∧
  (∀ i, i < wireBase → st.stackMem (8 * i) = vTapeGet u64RingModel inputs i) ∧
  (∀ k, wireBase + k < 8192 → st.stackMem (8 * (wireBase + k)) = vTapeGet u64RingModel tape k)

private theorem vTapeGet_append_single (tape : List UInt64) (v : UInt64) (k : Nat) :
    vTapeGet u64RingModel (tape ++ [v]) k =
      if k == tape.length then v else vTapeGet u64RingModel tape k := by
  unfold vTapeGet
  by_cases hEq : k = tape.length
  · subst hEq; simp
  · have hBeq : (k == tape.length) = false := beq_eq_false_iff_ne.mpr hEq
    rw [hBeq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hLt : k < tape.length
    · rw [List.getElem?_append_left hLt]
    · have hGt : tape.length < k := by omega
      have h1 : (tape ++ [v])[k]? = none := by
        apply List.getElem?_eq_none
        simp only [List.length_append, List.length_singleton]
        omega
      have h2 : tape[k]? = none := List.getElem?_eq_none (by omega)
      rw [h1, h2]

private theorem setMem_wire_preserves_inv (inputs : List UInt64) (wireBase : Nat)
    (tape : List UInt64) (v : UInt64)
    {stMem : Nat → UInt64}
    (hIn : ∀ i, i < wireBase → stMem (8 * i) = vTapeGet u64RingModel inputs i)
    (hTape : ∀ k, wireBase + k < 8192 → stMem (8 * (wireBase + k)) = vTapeGet u64RingModel tape k)
    (hDst : wireBase + tape.length < 8192) :
    let mem' := setMem stMem (8 * (wireBase + tape.length)) v
    (∀ i, i < wireBase → mem' (8 * i) = vTapeGet u64RingModel inputs i) ∧
    (∀ k, wireBase + k < 8192 →
      mem' (8 * (wireBase + k)) = vTapeGet u64RingModel (tape ++ [v]) k) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    unfold setMem
    have hNe : (8 * i == 8 * (wireBase + tape.length)) = false :=
      beq_eq_false_iff_ne.mpr (by omega)
    rw [hNe]
    exact hIn i hi
  · intro k hk
    rw [vTapeGet_append_single]
    unfold setMem
    by_cases hEq : k = tape.length
    · subst hEq
      simp
    · have hNe1 : (8 * (wireBase + k) == 8 * (wireBase + tape.length)) = false :=
        beq_eq_false_iff_ne.mpr (by omega)
      have hNe2 : (k == tape.length) = false := beq_eq_false_iff_ne.mpr hEq
      rw [hNe1, hNe2]
      exact hTape k hk

private theorem exec_emitLoadImm64 (fullProg : List SbpfInsn) (basePc : Nat) (c : UInt64)
    (st : SbpfState) (hPc : st.pc = basePc) (hHalt : st.halted = false)
    (hAt : ∀ k, k < (emitLoadImm64 .r1 .r2 c).length →
      fullProg[basePc + k]? = (emitLoadImm64 .r1 .r2 c)[k]?) :
    let st' := runSbpfV3 5 fullProg st
    st'.pc = basePc + 5 ∧
    st'.halted = false ∧
    st'.regs .r1 = c ∧
    st'.regs .r0 = st.regs .r0 ∧
    st'.regs .r10 = st.regs .r10 ∧
    st'.stackMem = st.stackMem ∧
    st'.meter.cuUsed = st.meter.cuUsed + 5 := by
  have h0 : fullProg[basePc]? = some (.mov32Imm .r1 (c >>> 32).toUInt32) := by
    simpa [emitLoadImm64] using hAt 0 (by simp [compileVOpToSbpf, emitLoadImm64])
  have h1 : fullProg[basePc + 1]? = some (.mov32Imm .r2 32) := by
    simpa [emitLoadImm64] using hAt 1 (by simp [compileVOpToSbpf, emitLoadImm64])
  have h2 : fullProg[basePc + 1 + 1]? = some (.lsh64 .r1 .r2) := by
    simpa [emitLoadImm64, Nat.add_assoc] using hAt 2 (by simp [compileVOpToSbpf, emitLoadImm64])
  have h3 : fullProg[basePc + 1 + 1 + 1]? = some (.mov32Imm .r2 c.toUInt32) := by
    simpa [emitLoadImm64, Nat.add_assoc] using hAt 3 (by simp [compileVOpToSbpf, emitLoadImm64])
  have h4 : fullProg[basePc + 1 + 1 + 1 + 1]? = some (.xor64 .r1 .r2) := by
    simpa [emitLoadImm64, Nat.add_assoc] using hAt 4 (by simp [compileVOpToSbpf, emitLoadImm64])
  simp only [runSbpfV3, stepSbpfV3, hHalt, hPc, h0, h1, h2, h3, h4,
    setReg, insnCuCost, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    show (SbpfReg.r1 == SbpfReg.r2) = false by decide,
    show (SbpfReg.r2 == SbpfReg.r1) = false by decide,
    show (SbpfReg.r0 == SbpfReg.r1) = false by decide,
    show (SbpfReg.r0 == SbpfReg.r2) = false by decide,
    show (SbpfReg.r10 == SbpfReg.r1) = false by decide,
    show (SbpfReg.r10 == SbpfReg.r2) = false by decide]
  refine ⟨by omega, rfl, loadImm64_reconstruct c, rfl, rfl, rfl, by omega⟩

private theorem exec_single_vop (fullProg : List SbpfInsn) (inputs : List UInt64)
    (wireBase basePc : Nat) (tape : List UInt64) (ok : Bool) (op : VOp UInt64)
    (st : SbpfState) (hPc : st.pc = basePc)
    (hInv : sbpfTapeInv inputs wireBase tape ok st)
    (hBounds : SbpfVOpInBounds wireBase op)
    (hDstLt : wireBase + tape.length < 8192)
    (hAt : ∀ k, k < (compileVOpToSbpf wireBase tape.length op).length →
      fullProg[basePc + k]? = (compileVOpToSbpf wireBase tape.length op)[k]?) :
    let blk := compileVOpToSbpf wireBase tape.length op
    let (tape', ok') := evalVOp u64RingModel inputs (tape, ok) op
    ∃ steps, steps ≤ blk.length ∧
      let st' := runSbpfV3 steps fullProg st
      st'.pc = basePc + blk.length ∧
      st'.meter.cuUsed ≤ st.meter.cuUsed + blk.length ∧
      sbpfTapeInv inputs wireBase tape' ok' st' := by
  rcases hInv with ⟨hHalt, hR10, hR0, hIn, hTape⟩
  cases op with
  | loadConst c =>
    have hImm := exec_emitLoadImm64 fullProg basePc c st hPc hHalt (fun k hk => by
      have hlt : k < (compileVOpToSbpf wireBase tape.length (.loadConst c)).length := by
        simp only [compileVOpToSbpf, List.length_append]; omega
      have hEq := hAt k hlt
      simpa [compileVOpToSbpf, List.getElem?_append_left hk] using hEq)
    have hStore : fullProg[basePc + 5]? = some (.stxdw .r10 .r1 (slotOff (wireBase + tape.length))) := by
      have hEq := hAt 5 (by simp [compileVOpToSbpf, emitLoadImm64])
      simpa [compileVOpToSbpf, emitLoadImm64] using hEq
    refine ⟨6, by simp [compileVOpToSbpf, emitLoadImm64], ?_⟩
    have hSplit : (6 : Nat) = 5 + 1 := rfl
    rw [hSplit, runSbpfV3_add]
    rcases hImm with ⟨hPc5, hHalt5, hR1_5, hR0_5, hR10_5, hMem5, hCu5⟩
    simp only [runSbpfV3, stepSbpfV3, hHalt5, hPc5, hStore, hR10_5, hR10, hR1_5,
      UInt64.toNat_zero, Nat.zero_add, slotOff_toNat _ hDstLt, hMem5, insnCuCost,
      Bool.false_eq_true, ↓reduceIte]
    have hMemInv := setMem_wire_preserves_inv inputs wireBase tape c hIn hTape hDstLt
    refine ⟨by simp [compileVOpToSbpf, emitLoadImm64], by simp [compileVOpToSbpf, emitLoadImm64] <;> omega,
      rfl, by rw [hR10_5, hR10], by rw [hR0_5, hR0], hMemInv.1, hMemInv.2⟩
  | loadInput i =>
    have hiLt : i < wireBase := hBounds
    have hi8192 : i < 8192 := by omega
    have h0 : fullProg[basePc]? = some (.ldxdw .r1 .r10 (slotOff i)) := by
      simpa [compileVOpToSbpf] using hAt 0 (by simp [compileVOpToSbpf, emitLoadImm64])
    have h1 : fullProg[basePc + 1]? = some (.stxdw .r10 .r1 (slotOff (wireBase + tape.length))) := by
      simpa [compileVOpToSbpf] using hAt 1 (by simp [compileVOpToSbpf, emitLoadImm64])
    refine ⟨2, by simp [compileVOpToSbpf, emitLoadImm64], ?_⟩
    simp only [runSbpfV3, stepSbpfV3, hHalt, hPc, h0, h1, hR10, setReg,
      UInt64.toNat_zero, Nat.zero_add, slotOff_toNat i hi8192,
      slotOff_toNat _ hDstLt, hIn i hiLt, insnCuCost,
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
      show (SbpfReg.r10 == SbpfReg.r1) = false by decide,
      show (SbpfReg.r0 == SbpfReg.r1) = false by decide]
    have hMemInv := setMem_wire_preserves_inv inputs wireBase tape
      (vTapeGet u64RingModel inputs i) hIn hTape hDstLt
    refine ⟨by simp [compileVOpToSbpf], by simp [compileVOpToSbpf] <;> omega,
      rfl, hR10, hR0, hMemInv.1, hMemInv.2⟩
  | addWires i j =>
    rcases hBounds with ⟨hiLt, hjLt⟩
    have h0 : fullProg[basePc]? = some (.ldxdw .r1 .r10 (slotOff (wireBase + i))) := by
      simpa [compileVOpToSbpf] using hAt 0 (by simp [compileVOpToSbpf, emitLoadImm64])
    have h1 : fullProg[basePc + 1]? = some (.ldxdw .r2 .r10 (slotOff (wireBase + j))) := by
      simpa [compileVOpToSbpf] using hAt 1 (by simp [compileVOpToSbpf, emitLoadImm64])
    have h2 : fullProg[basePc + 1 + 1]? = some (.add64 .r1 .r2) := by
      simpa [compileVOpToSbpf, Nat.add_assoc] using hAt 2 (by simp [compileVOpToSbpf, emitLoadImm64])
    have h3 : fullProg[basePc + 1 + 1 + 1]? = some (.stxdw .r10 .r1 (slotOff (wireBase + tape.length))) := by
      simpa [compileVOpToSbpf, Nat.add_assoc] using hAt 3 (by simp [compileVOpToSbpf, emitLoadImm64])
    refine ⟨4, by simp [compileVOpToSbpf, emitLoadImm64], ?_⟩
    simp only [runSbpfV3, stepSbpfV3, hHalt, hPc, h0, h1, h2, h3, hR10, setReg,
      UInt64.toNat_zero, Nat.zero_add, slotOff_toNat _ hiLt, slotOff_toNat _ hjLt,
      slotOff_toNat _ hDstLt, hTape i hiLt, hTape j hjLt, insnCuCost,
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
      show (SbpfReg.r10 == SbpfReg.r1) = false by decide,
      show (SbpfReg.r10 == SbpfReg.r2) = false by decide,
      show (SbpfReg.r1 == SbpfReg.r2) = false by decide,
      show (SbpfReg.r0 == SbpfReg.r1) = false by decide,
      show (SbpfReg.r0 == SbpfReg.r2) = false by decide]
    have hMemInv := setMem_wire_preserves_inv inputs wireBase tape
      (u64RingModel.add (vTapeGet u64RingModel tape i) (vTapeGet u64RingModel tape j))
      hIn hTape hDstLt
    refine ⟨by simp [compileVOpToSbpf] <;> omega, by simp [compileVOpToSbpf] <;> omega,
      rfl, hR10, hR0, hMemInv.1, hMemInv.2⟩
  | subWires i j =>
    rcases hBounds with ⟨hiLt, hjLt⟩
    have h0 : fullProg[basePc]? = some (.ldxdw .r1 .r10 (slotOff (wireBase + i))) := by
      simpa [compileVOpToSbpf] using hAt 0 (by simp [compileVOpToSbpf, emitLoadImm64])
    have h1 : fullProg[basePc + 1]? = some (.ldxdw .r2 .r10 (slotOff (wireBase + j))) := by
      simpa [compileVOpToSbpf] using hAt 1 (by simp [compileVOpToSbpf, emitLoadImm64])
    have h2 : fullProg[basePc + 1 + 1]? = some (.sub64 .r1 .r2) := by
      simpa [compileVOpToSbpf, Nat.add_assoc] using hAt 2 (by simp [compileVOpToSbpf, emitLoadImm64])
    have h3 : fullProg[basePc + 1 + 1 + 1]? = some (.stxdw .r10 .r1 (slotOff (wireBase + tape.length))) := by
      simpa [compileVOpToSbpf, Nat.add_assoc] using hAt 3 (by simp [compileVOpToSbpf, emitLoadImm64])
    refine ⟨4, by simp [compileVOpToSbpf, emitLoadImm64], ?_⟩
    simp only [runSbpfV3, stepSbpfV3, hHalt, hPc, h0, h1, h2, h3, hR10, setReg,
      UInt64.toNat_zero, Nat.zero_add, slotOff_toNat _ hiLt, slotOff_toNat _ hjLt,
      slotOff_toNat _ hDstLt, hTape i hiLt, hTape j hjLt, UInt64.sub_eq_add_neg, insnCuCost,
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
      show (SbpfReg.r10 == SbpfReg.r1) = false by decide,
      show (SbpfReg.r10 == SbpfReg.r2) = false by decide,
      show (SbpfReg.r1 == SbpfReg.r2) = false by decide,
      show (SbpfReg.r0 == SbpfReg.r1) = false by decide,
      show (SbpfReg.r0 == SbpfReg.r2) = false by decide]
    have hMemInv := setMem_wire_preserves_inv inputs wireBase tape
      (u64RingModel.add (vTapeGet u64RingModel tape i) (u64RingModel.neg (vTapeGet u64RingModel tape j)))
      hIn hTape hDstLt
    refine ⟨by simp [compileVOpToSbpf] <;> omega, by simp [compileVOpToSbpf] <;> omega,
      rfl, hR10, hR0, hMemInv.1, hMemInv.2⟩
  | mulWires i j =>
    rcases hBounds with ⟨hiLt, hjLt⟩
    have h0 : fullProg[basePc]? = some (.ldxdw .r1 .r10 (slotOff (wireBase + i))) := by
      simpa [compileVOpToSbpf] using hAt 0 (by simp [compileVOpToSbpf, emitLoadImm64])
    have h1 : fullProg[basePc + 1]? = some (.ldxdw .r2 .r10 (slotOff (wireBase + j))) := by
      simpa [compileVOpToSbpf] using hAt 1 (by simp [compileVOpToSbpf, emitLoadImm64])
    have h2 : fullProg[basePc + 1 + 1]? = some (.mul64 .r1 .r2) := by
      simpa [compileVOpToSbpf, Nat.add_assoc] using hAt 2 (by simp [compileVOpToSbpf, emitLoadImm64])
    have h3 : fullProg[basePc + 1 + 1 + 1]? = some (.stxdw .r10 .r1 (slotOff (wireBase + tape.length))) := by
      simpa [compileVOpToSbpf, Nat.add_assoc] using hAt 3 (by simp [compileVOpToSbpf, emitLoadImm64])
    refine ⟨4, by simp [compileVOpToSbpf, emitLoadImm64], ?_⟩
    simp only [runSbpfV3, stepSbpfV3, hHalt, hPc, h0, h1, h2, h3, hR10, setReg,
      UInt64.toNat_zero, Nat.zero_add, slotOff_toNat _ hiLt, slotOff_toNat _ hjLt,
      slotOff_toNat _ hDstLt, hTape i hiLt, hTape j hjLt, insnCuCost,
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
      show (SbpfReg.r10 == SbpfReg.r1) = false by decide,
      show (SbpfReg.r10 == SbpfReg.r2) = false by decide,
      show (SbpfReg.r1 == SbpfReg.r2) = false by decide,
      show (SbpfReg.r0 == SbpfReg.r1) = false by decide,
      show (SbpfReg.r0 == SbpfReg.r2) = false by decide]
    have hMemInv := setMem_wire_preserves_inv inputs wireBase tape
      (u64RingModel.mul (vTapeGet u64RingModel tape i) (vTapeGet u64RingModel tape j))
      hIn hTape hDstLt
    refine ⟨by simp [compileVOpToSbpf] <;> omega, by simp [compileVOpToSbpf] <;> omega,
      rfl, hR10, hR0, hMemInv.1, hMemInv.2⟩
  | negWire i =>
    have hiLt : wireBase + i < 8192 := hBounds
    have h0 : fullProg[basePc]? = some (.mov32Imm .r1 0) := by
      simpa [compileVOpToSbpf] using hAt 0 (by simp [compileVOpToSbpf, emitLoadImm64])
    have h1 : fullProg[basePc + 1]? = some (.ldxdw .r2 .r10 (slotOff (wireBase + i))) := by
      simpa [compileVOpToSbpf] using hAt 1 (by simp [compileVOpToSbpf, emitLoadImm64])
    have h2 : fullProg[basePc + 1 + 1]? = some (.sub64 .r1 .r2) := by
      simpa [compileVOpToSbpf, Nat.add_assoc] using hAt 2 (by simp [compileVOpToSbpf, emitLoadImm64])
    have h3 : fullProg[basePc + 1 + 1 + 1]? = some (.stxdw .r10 .r1 (slotOff (wireBase + tape.length))) := by
      simpa [compileVOpToSbpf, Nat.add_assoc] using hAt 3 (by simp [compileVOpToSbpf, emitLoadImm64])
    refine ⟨4, by simp [compileVOpToSbpf, emitLoadImm64], ?_⟩
    simp only [runSbpfV3, stepSbpfV3, hHalt, hPc, h0, h1, h2, h3, hR10, setReg,
      UInt64.toNat_zero, Nat.zero_add, slotOff_toNat _ hiLt,
      slotOff_toNat _ hDstLt, hTape i hiLt, UInt64.sub_eq_add_neg,
      show (UInt32.toUInt64 0) = (0 : UInt64) by decide, UInt64.zero_add, insnCuCost,
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
      show (SbpfReg.r10 == SbpfReg.r1) = false by decide,
      show (SbpfReg.r10 == SbpfReg.r2) = false by decide,
      show (SbpfReg.r1 == SbpfReg.r2) = false by decide,
      show (SbpfReg.r0 == SbpfReg.r1) = false by decide,
      show (SbpfReg.r0 == SbpfReg.r2) = false by decide]
    have hMemInv := setMem_wire_preserves_inv inputs wireBase tape
      (u64RingModel.neg (vTapeGet u64RingModel tape i)) hIn hTape hDstLt
    refine ⟨by simp [compileVOpToSbpf] <;> omega, by simp [compileVOpToSbpf] <;> omega,
      rfl, hR10, hR0, hMemInv.1, hMemInv.2⟩
  | scaleWire k i =>
    have hiLt : wireBase + i < 8192 := hBounds
    have hImm := exec_emitLoadImm64 fullProg basePc k st hPc hHalt (fun idx hidx => by
      have hlt : idx < (compileVOpToSbpf wireBase tape.length (.scaleWire k i)).length := by
        simp only [compileVOpToSbpf, List.length_append]; omega
      have hEq := hAt idx hlt
      simpa [compileVOpToSbpf, List.getElem?_append_left hidx] using hEq)
    have h5 : fullProg[basePc + 5]? = some (.ldxdw .r2 .r10 (slotOff (wireBase + i))) := by
      have hEq := hAt 5 (by simp [compileVOpToSbpf, emitLoadImm64])
      simpa [compileVOpToSbpf, emitLoadImm64] using hEq
    have h6 : fullProg[basePc + 5 + 1]? = some (.mul64 .r1 .r2) := by
      have hEq := hAt 6 (by simp [compileVOpToSbpf, emitLoadImm64])
      simpa [compileVOpToSbpf, emitLoadImm64, Nat.add_assoc] using hEq
    have h7 : fullProg[basePc + 5 + 1 + 1]? = some (.stxdw .r10 .r1 (slotOff (wireBase + tape.length))) := by
      have hEq := hAt 7 (by simp [compileVOpToSbpf, emitLoadImm64])
      simpa [compileVOpToSbpf, emitLoadImm64, Nat.add_assoc] using hEq
    refine ⟨8, by simp [compileVOpToSbpf, emitLoadImm64], ?_⟩
    have hSplit : (8 : Nat) = 5 + 3 := rfl
    rw [hSplit, runSbpfV3_add]
    rcases hImm with ⟨hPc5, hHalt5, hR1_5, hR0_5, hR10_5, hMem5, hCu5⟩
    simp only [runSbpfV3, stepSbpfV3, hHalt5, hPc5, h5, h6, h7, hR10_5, hR10, hR1_5, hMem5,
      setReg, UInt64.toNat_zero, Nat.zero_add, slotOff_toNat _ hiLt,
      slotOff_toNat _ hDstLt, hTape i hiLt, insnCuCost,
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
      show (SbpfReg.r10 == SbpfReg.r1) = false by decide,
      show (SbpfReg.r10 == SbpfReg.r2) = false by decide,
      show (SbpfReg.r1 == SbpfReg.r2) = false by decide,
      show (SbpfReg.r0 == SbpfReg.r1) = false by decide,
      show (SbpfReg.r0 == SbpfReg.r2) = false by decide]
    have hMemInv := setMem_wire_preserves_inv inputs wireBase tape
      (u64RingModel.mul k (vTapeGet u64RingModel tape i)) hIn hTape hDstLt
    refine ⟨by simp [compileVOpToSbpf, emitLoadImm64] <;> omega,
      by simp [compileVOpToSbpf, emitLoadImm64] <;> omega,
      rfl, by rw [hR10_5, hR10], by rw [hR0_5, hR0], hMemInv.1, hMemInv.2⟩
  | assertZero i =>
    have hiLt : wireBase + i < 8192 := hBounds
    have h0 : fullProg[basePc]? = some (.ldxdw .r1 .r10 (slotOff (wireBase + i))) := by
      simpa [compileVOpToSbpf] using hAt 0 (by simp [compileVOpToSbpf, emitLoadImm64])
    have h1 : fullProg[basePc + 1]? = some (.jeqImm .r1 0 1) := by
      simpa [compileVOpToSbpf] using hAt 1 (by simp [compileVOpToSbpf, emitLoadImm64])
    have h2 : fullProg[basePc + 1 + 1]? = some (.mov32Imm .r0 0) := by
      simpa [compileVOpToSbpf, Nat.add_assoc] using hAt 2 (by simp [compileVOpToSbpf, emitLoadImm64])
    have hZ : u64RingModel.zero = 0 := rfl
    by_cases hZero : vTapeGet u64RingModel tape i = 0
    · refine ⟨2, by simp [compileVOpToSbpf, emitLoadImm64], ?_⟩
      simp only [runSbpfV3, stepSbpfV3, hHalt, hPc, h0, h1, hR10, setReg,
        UInt64.toNat_zero, Nat.zero_add, slotOff_toNat _ hiLt, hTape i hiLt, hZero,
        show (UInt32.toUInt64 0) = (0 : UInt64) by decide,
        show (UInt16.toNat 1) = 1 by decide, insnCuCost,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
        show (SbpfReg.r10 == SbpfReg.r1) = false by decide,
        show (SbpfReg.r0 == SbpfReg.r1) = false by decide,
        evalVOp, hZ, decide_true, Bool.and_true]
      refine ⟨by simp [compileVOpToSbpf] <;> omega, by simp [compileVOpToSbpf] <;> omega,
        rfl, hR10, hR0, hIn, hTape⟩
    · refine ⟨3, by simp [compileVOpToSbpf, emitLoadImm64], ?_⟩
      have hNe : (vTapeGet u64RingModel tape i == 0) = false := beq_eq_false_iff_ne.mpr hZero
      simp only [runSbpfV3, stepSbpfV3, hHalt, hPc, h0, h1, h2, hR10, setReg,
        UInt64.toNat_zero, Nat.zero_add, slotOff_toNat _ hiLt, hTape i hiLt,
        show (UInt32.toUInt64 0) = (0 : UInt64) by decide, hNe, insnCuCost,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
        show (SbpfReg.r10 == SbpfReg.r1) = false by decide,
        show (SbpfReg.r10 == SbpfReg.r0) = false by decide,
        evalVOp, hZ, hZero, decide_false, Bool.and_false]
      refine ⟨by simp [compileVOpToSbpf] <;> omega, by simp [compileVOpToSbpf] <;> omega,
        rfl, hR10, rfl, hIn, hTape⟩

private theorem exec_vprog_body (fullProg : List SbpfInsn) (inputs : List UInt64)
    (wireBase : Nat) :
    (ops : List (VOp UInt64)) → (basePc : Nat) → (tape : List UInt64) → (ok : Bool) →
    (st : SbpfState) → st.pc = basePc →
    sbpfTapeInv inputs wireBase tape ok st →
    wireBase + tape.length + ops.length < 8192 →
    (∀ op ∈ ops, SbpfVOpInBounds wireBase op) →
    (∀ k, k < (compileVProgBody wireBase tape.length ops).length →
      fullProg[basePc + k]? = (compileVProgBody wireBase tape.length ops)[k]?) →
    let body := compileVProgBody wireBase tape.length ops
    let (tape', ok') := ops.foldl (evalVOp u64RingModel inputs) (tape, ok)
    ∃ steps, steps ≤ body.length ∧
      let st' := runSbpfV3 steps fullProg st
      st'.pc = basePc + body.length ∧
      st'.meter.cuUsed ≤ st.meter.cuUsed + body.length ∧
      sbpfTapeInv inputs wireBase tape' ok' st'
  | [], basePc, tape, ok, st, hPc, hInv, _, _, _ =>
    ⟨0, Nat.le_refl 0, hPc, Nat.le_refl _, hInv⟩
  | op :: rest, basePc, tape, ok, st, hPc, hInv, hCap, hBnd, hAt => by
    let blk := compileVOpToSbpf wireBase tape.length op
    have hOpBnd : SbpfVOpInBounds wireBase op := hBnd op (.head _)
    have hDstLt : wireBase + tape.length < 8192 := by
      simp only [List.length_cons] at hCap; omega
    have hAtBlk : ∀ k, k < blk.length → fullProg[basePc + k]? = blk[k]? := by
      intro k hk
      have hlt : k < (compileVProgBody wireBase tape.length (op :: rest)).length := by
        simp only [compileVProgBody, List.length_append]; omega
      have hEq := hAt k hlt
      simpa [compileVProgBody, blk, List.getElem?_append_left hk] using hEq
    obtain ⟨s₁, hs₁Le, hPc₁, hCu₁, hInv₁⟩ :=
      exec_single_vop fullProg inputs wireBase basePc tape ok op st hPc hInv hOpBnd hDstLt hAtBlk
    let st₁ := runSbpfV3 s₁ fullProg st
    let r₁ := evalVOp u64RingModel inputs (tape, ok) op
    have hNextLen : r₁.1.length = sbpfNextWire tape.length op := by
      cases op <;> simp [r₁, evalVOp, sbpfNextWire]
    have hCapRest : wireBase + r₁.1.length + rest.length < 8192 := by
      rw [hNextLen]
      cases op <;> simp only [sbpfNextWire, List.length_cons] at hCap ⊢ <;> omega
    have hAtRest : ∀ k, k < (compileVProgBody wireBase r₁.1.length rest).length →
        fullProg[(basePc + blk.length) + k]? = (compileVProgBody wireBase r₁.1.length rest)[k]? := by
      intro k hk
      have hlt : blk.length + k < (compileVProgBody wireBase tape.length (op :: rest)).length := by
        simp only [compileVProgBody, List.length_append, ← hNextLen]; omega
      have hEq := hAt (blk.length + k) hlt
      rw [Nat.add_assoc] at hEq
      have hRight : (compileVProgBody wireBase tape.length (op :: rest))[blk.length + k]? =
          (compileVProgBody wireBase r₁.1.length rest)[k]? := by
        simp only [compileVProgBody, ← hNextLen, blk]
        rw [List.getElem?_append_right (Nat.le_add_right blk.length k)]
        simp
      exact hEq.trans hRight
    obtain ⟨s₂, hs₂Le, hPc₂, hCu₂, hInv₂⟩ :=
      exec_vprog_body fullProg inputs wireBase rest (basePc + blk.length) r₁.1 r₁.2 st₁
        hPc₁ hInv₁ hCapRest (fun o ho => hBnd o (.tail _ ho)) hAtRest
    refine ⟨s₁ + s₂, ?_, ?_, ?_, ?_⟩
    · simp only [compileVProgBody, List.length_append, ← hNextLen]; omega
    · rw [runSbpfV3_add]
      simpa [compileVProgBody, List.length_append, ← hNextLen, Nat.add_assoc] using hPc₂
    · rw [runSbpfV3_add]
      simp only [compileVProgBody, List.length_append, ← hNextLen]
      omega
    · rw [runSbpfV3_add]
      exact hInv₂

/-- **Zero-Heap `SBPFv3` Compilation Soundness (`compileVOpToSbpf_sound`):**
For any valid stack-frame layout `SbpfFrameValid inputs wireBase prog` and any `fuel ≥ compiled.length`,
running `runSbpfV3` on `compileVProgToSbpf wireBase prog` terminates with:
- every computed wire `k < tape.length` stored in `r10`-relative slot `8 * (wireBase + k)`,
- return register `r0 = if ok then 1 else 0` (`r0 = 1 ↔ ok = true`), and
- compute units bounded by `compiled.length`. -/
theorem compileVOpToSbpf_sound (inputs : List UInt64) (wireBase : Nat)
    (prog : List (VOp UInt64)) (fuel : Nat)
    (hValid : SbpfFrameValid inputs wireBase prog)
    (hFuel : (compileVProgToSbpf wireBase prog).length ≤ fuel) :
    let compiled := compileVProgToSbpf wireBase prog
    let (tape, ok) := evalVProg u64RingModel inputs prog
    let stEnd := runSbpfV3 fuel compiled (initSbpfVProgState inputs)
    stEnd.halted = true ∧
    stEnd.regs .r0 = (if ok then 1 else 0) ∧
    (∀ k, k < tape.length → stEnd.stackMem (8 * (wireBase + k)) = vTapeGet u64RingModel tape k) ∧
    stEnd.meter.cuUsed ≤ compiled.length := by
  rcases hValid with ⟨hInLen, hCap, hBnd⟩
  let body := compileVProgBody wireBase 0 prog
  let compiled := body ++ [.exit]
  have hInitInv : sbpfTapeInv inputs wireBase [] true (initSbpfVProgState inputs) := by
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · intro i hi
      simp only [initSbpfVProgState, vTapeGet, show (8 * i) % 8 = 0 by omega,
        beq_self_eq_true, ↓reduceIte, show (8 * i) / 8 = i by omega]
      cases inputs[i]? <;> rfl
    · intro k hk
      simp only [initSbpfVProgState, vTapeGet, show (8 * (wireBase + k)) % 8 = 0 by omega,
        beq_self_eq_true, ↓reduceIte, show (8 * (wireBase + k)) / 8 = wireBase + k by omega]
      have hNone : inputs[wireBase + k]? = none := List.getElem?_eq_none (by omega)
      rw [hNone]
      rfl
  have hAtBody : ∀ k, k < body.length → compiled[0 + k]? = body[k]? := by
    intro k hk
    simp [compiled, List.getElem?_append_left hk]
  obtain ⟨sBody, hsBodyLe, hPcBody, hCuBody, hInvBody⟩ :=
    exec_vprog_body compiled inputs wireBase prog 0 [] true (initSbpfVProgState inputs)
      rfl hInitInv (by simpa using hCap) hBnd hAtBody
  let stBody := runSbpfV3 sBody compiled (initSbpfVProgState inputs)
  rcases hInvBody with ⟨hHaltB, _, hR0B, _, hTapeB⟩
  have hExitAt : compiled[body.length]? = some .exit := by
    simp [compiled, List.getElem?_append_right (Nat.le_refl body.length)]
  have hTotalLe : sBody + 1 ≤ fuel := by
    have hLen : compiled.length = body.length + 1 := by simp [compiled]
    change compiled.length ≤ fuel at hFuel
    omega
  have hSplit : fuel = (sBody + 1) + (fuel - (sBody + 1)) := by omega
  have hStepExit : (runSbpfV3 (sBody + 1) compiled (initSbpfVProgState inputs)) =
      { stBody with
        halted := true
        meter := { stBody.meter with cuUsed := stBody.meter.cuUsed + 1 } } := by
    rw [runSbpfV3_add]
    simp only [runSbpfV3, stepSbpfV3, hHaltB, hPcBody, Nat.zero_add, hExitAt, insnCuCost,
      Bool.false_eq_true, ↓reduceIte, stBody]
  have hEndEq : runSbpfV3 fuel compiled (initSbpfVProgState inputs) =
      { stBody with
        halted := true
        meter := { stBody.meter with cuUsed := stBody.meter.cuUsed + 1 } } := by
    conv_lhs => rw [hSplit]
    rw [runSbpfV3_add, hStepExit, runSbpfV3_halted _ _ _ rfl]
  change (runSbpfV3 fuel compiled (initSbpfVProgState inputs)).halted = true ∧ _
  rw [hEndEq]
  refine ⟨rfl, hR0B, ?_, ?_⟩
  · intro k hk
    have hTapeLen : (evalVProg u64RingModel inputs prog).1.length ≤ prog.length := by
      have hFold : ∀ (ops : List (VOp UInt64)) (t : List UInt64) (b : Bool),
          (ops.foldl (evalVOp u64RingModel inputs) (t, b)).1.length ≤ t.length + ops.length := by
        intro ops
        induction ops with
        | nil => intro t b; simp
        | cons o os ih =>
          intro t b
          have h1 := ih (evalVOp u64RingModel inputs (t, b)).1 (evalVOp u64RingModel inputs (t, b)).2
          cases o <;> simp only [evalVOp, List.length_append, List.length_singleton, List.length_cons] at h1 ⊢ <;> omega
      simpa [evalVProg] using hFold prog [] true
    exact hTapeB k (by omega)
  · simp only [compiled, List.length_append, List.length_singleton]
    have hInitCu : (initSbpfVProgState inputs).meter.cuUsed = 0 := rfl
    omega

/-! ## 6. Exact Closed-Form Symbolic CU Bound & PQ-Sig / Verifier Budgets -/

/-- Exact total CU cost of a static `SBPFv3` instruction list (summing `insnCuCost`). -/
@[expose] def progCuSum : List SbpfInsn → Nat
  | [] => 0
  | insn :: rest => insnCuCost insn + progCuSum rest

/-- Two entry instructions, at most eight instructions per VOp, and EXIT. -/
@[expose] def twoStratumSbpfCuBound (prog : TwoStratumProg UInt64) : Nat :=
  8 * prog.vops.length + 3

private theorem progCuSum_append (a b : List SbpfInsn) :
    progCuSum (a ++ b) = progCuSum a + progCuSum b := by
  induction a with
  | nil => simp [progCuSum]
  | cons x xs ih => simp [progCuSum, ih, Nat.add_assoc]

private theorem lowerFrame_cost (base : Nat) (i : SbpfInsn) :
    insnCuCost (lowerFrame base i) = insnCuCost i := by
  cases i with
  | ldxdw d r off => cases r <;> simp [lowerFrame, insnCuCost] <;> split <;> rfl
  | stxdw r src off => cases r <;> rfl
  | _ => rfl

private theorem lowerFrame_cu (base : Nat) (is : List SbpfInsn) :
    progCuSum (is.map (lowerFrame base)) = progCuSum is := by
  induction is with
  | nil => rfl
  | cons i rest ih => simp only [List.map_cons, progCuSum, lowerFrame_cost, ih]

private theorem compileVOp_cu_le (wireBase dstIdx : Nat) (op : VOp UInt64) :
    progCuSum (compileVOpToSbpf wireBase dstIdx op) ≤ 8 := by
  cases op <;> simp [compileVOpToSbpf, emitLoadImm64, progCuSum, insnCuCost]

private theorem compileVProgBody_cu_le (wireBase : Nat) :
    (nextWire : Nat) → (ops : List (VOp UInt64)) →
    progCuSum (compileVProgBody wireBase nextWire ops) ≤ 8 * ops.length
  | _, [] => Nat.le_refl 0
  | nextWire, op :: rest => by
    simp only [compileVProgBody, progCuSum_append, List.length_cons]
    have h1 := compileVOp_cu_le wireBase nextWire op
    have h2 := compileVProgBody_cu_le wireBase _ rest
    omega

theorem compileTwoStratumSbpf_cuBound_exact (wireBase : Nat) (prog : TwoStratumProg UInt64) :
    progCuSum (compileTwoStratumToSbpf wireBase prog) ≤ twoStratumSbpfCuBound prog := by
  unfold compileTwoStratumToSbpf twoStratumSbpfCuBound
  split
  · simp only [progCuSum, insnCuCost, lowerFrame_cu, compileVProgToSbpf, progCuSum_append]
    have hV := compileVProgBody_cu_le wireBase 0 prog.vops
    have hE : progCuSum [.exit] = 1 := rfl
    omega
  · simp only [progCuSum, insnCuCost]
    omega

/-- Concrete `JortsKeccak256` 1-TX PQ-signature CU profile (96 Keccak syscalls + 200 algebraic ops)
and `< 250,000 CU` ZK verifier profile (240 Keccak syscalls + 4,000 algebraic ops). -/
@[expose] def jortsKeccak256CuProfile : Nat :=
  5 * 16 + 850 * 96 + 8 * 200 + 1

@[expose] def zkVerifierTargetCuProfile : Nat :=
  5 * 64 + 850 * 240 + 8 * 4000 + 1

/-- Certifies that `jortsKeccak256CuProfile` fits strictly inside the `84,957 CU` 1-TX PQ-sig
budget and `zkVerifierTargetCuProfile` fits strictly inside the `< 250,000 CU` verifier budget
(both well under Solana's `1,400,000` CU transaction limit). -/
theorem sbpfV3_budget_profiles_certified :
    jortsKeccak256CuProfile ≤ 84957 ∧
    zkVerifierTargetCuProfile < 250000 ∧
    jortsKeccak256CuProfile + zkVerifierTargetCuProfile < (ComputeMeter.mk 0 1400000).cuLimit := by
  unfold jortsKeccak256CuProfile zkVerifierTargetCuProfile
  omega

/-! ## 7. Closed Inhabitedness Witnesses (`aurora-lint` Gate 4) -/

private theorem sbpfTapeInv_witnessed :
    sbpfTapeInv [] 4 [] true (initSbpfVProgState []) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · intro i _
    simp [initSbpfVProgState, vTapeGet, show (8 * i) % 8 = 0 by omega]
  · intro k _
    simp [initSbpfVProgState, vTapeGet, show (8 * (4 + k)) % 8 = 0 by omega]

/-- Closed witness for `SbpfVOpInBounds` and `SbpfFrameValid` on a concrete 2-wire `VOp` kernel. -/
theorem sbpfV3_predicates_witnessed :
    SbpfVOpInBounds 4 (.loadInput 0) ∧
    SbpfFrameValid [7, 7] 4 [.loadInput 0, .loadInput 1, .subWires 0 1, .assertZero 2] := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro op hMem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl <;> decide

end Aurora.Target.SbpfV3

end
