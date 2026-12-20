module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Syntax
public import Aurora.Mounts.SvmMount.Run
public import Aurora.Target.TwoStratumReceiver

/-!
# `Aurora.Target.SbpfV3Core` — Verified Solana `SBPFv3` Bytecode Emitter

The instruction selector reserves r0 for the verdict, r1 and r2 for operands.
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
@[expose] def syscallKeccak256 : UInt32 := syscallKeyKeccak256
@[expose] def syscallBlake3    : UInt32 := syscallKeyBlake3
@[expose] def syscallPoseidon  : UInt32 := 0xc4947c21
@[expose] def syscallInvokeSignedC : UInt32 := 0xa22b9c85
@[expose] def syscallCreateProgramAddress : UInt32 := 0x9377323c

/-- Assembly forms for the mounted v3 encoder. Semantics are provided solely by SvmMount. -/
inductive SbpfInsn where
  | mov32Imm    (dst : SbpfReg) (imm : UInt32)
  | mov64Imm    (dst : SbpfReg) (imm : UInt32)
  | mov64Reg    (dst src : SbpfReg)
  | add64Imm    (dst : SbpfReg) (imm : UInt32)
  | add64       (dst src : SbpfReg)
  | sub64       (dst src : SbpfReg)
  | mul64       (dst src : SbpfReg)
  | xor64       (dst src : SbpfReg)
  | and64       (dst src : SbpfReg)
  | lsh64       (dst src : SbpfReg)
  | rsh64       (dst src : SbpfReg)
  | ldxb        (dst base : SbpfReg) (off : UInt16)
  | ldxw        (dst base : SbpfReg) (off : UInt16)
  | ldxdw       (dst base : SbpfReg) (off : UInt16)
  | stxdw       (base src : SbpfReg) (off : UInt16)
  | jeqImm      (reg : SbpfReg) (imm : UInt32) (skip : UInt16)
  | jneImm      (reg : SbpfReg) (imm : UInt32) (skip : UInt16)
  | jneReg      (dst src : SbpfReg) (skip : UInt16)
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
  | .add64Imm dst imm      => packSbpfWord 0x07 dst .r0 0 imm
  | .add64 dst src         => packSbpfWord 0x0f dst src 0 0
  | .sub64 dst src         => packSbpfWord 0x1f dst src 0 0
  | .mul64 dst src         => packSbpfWord 0x2f dst src 0 0
  | .xor64 dst src         => packSbpfWord 0xaf dst src 0 0
  | .and64 dst src         => packSbpfWord 0x5f dst src 0 0
  | .lsh64 dst src         => packSbpfWord 0x6f dst src 0 0
  | .rsh64 dst src         => packSbpfWord 0x7f dst src 0 0
  | .ldxb dst base off     => packSbpfWord 0x71 dst base off 0
  | .ldxw dst base off     => packSbpfWord 0x61 dst base off 0
  | .ldxdw dst base off    => packSbpfWord 0x79 dst base off 0
  | .stxdw base src off    => packSbpfWord 0x7b base src off 0
  | .jeqImm reg imm skip   => packSbpfWord 0x15 reg .r0 skip imm
  | .jneImm reg imm skip   => packSbpfWord 0x55 reg .r0 skip imm
  | .jneReg dst src skip   => packSbpfWord 0x5d dst src skip 0
  | .callSyscall hash      => packSbpfWord 0x85 .r0 .r0 0 hash
  | .exit                  => packSbpfWord 0x95 .r0 .r0 0 0

/-- The mounted v3 decoder recognizes every instruction the assembler can emit. -/
theorem encodeInsnWord_decodes (i : SbpfInsn) :
    (decodeSvmV3 (encodeInsnWord i)).isSome = true := by
  cases i <;> simp only [decodeSvmV3, encodeInsnWord, packSbpfWord_roundtrip] <;> rfl

/-- Serialize one 64-bit word into eight little-endian bytes. -/
@[expose] def wordToBytesLE (w : UInt64) : List UInt8 :=
  [ (w >>> 0).toUInt8,  (w >>> 8).toUInt8,  (w >>> 16).toUInt8, (w >>> 24).toUInt8
  , (w >>> 32).toUInt8, (w >>> 40).toUInt8, (w >>> 48).toUInt8, (w >>> 56).toUInt8 ]

/-- Serialize via Lean's tail-recursive List traversals. Generated proof
verifiers can contain tens of thousands of instructions. -/
@[expose] def encodeProg (insns : List SbpfInsn) : List UInt8 :=
  (insns.map encodeInsnWord).flatMap wordToBytesLE

theorem encodeProg_eq_words (insns : List SbpfInsn) :
    encodeProg insns = (insns.map encodeInsnWord).flatMap wordToBytesLE := rfl

theorem encodeProg_cons (i : SbpfInsn) (rest : List SbpfInsn) :
    encodeProg (i :: rest) = wordToBytesLE (encodeInsnWord i) ++ encodeProg rest := by
  rw [encodeProg, List.map_cons, List.flatMap_cons]
  rfl

/-- Every instruction encodes to exactly eight bytes. -/
theorem encodeProgBytes_length_eq : (insns : List SbpfInsn) →
    (encodeProg insns).length = 8 * insns.length
  | [] => rfl
  | insn :: rest => by
    rw [encodeProg_cons, List.length_append, encodeProgBytes_length_eq rest,
      List.length_cons, Nat.mul_succ, Nat.add_comm]
    rfl

/-! ## 3. Selecting instructions and running the mounted machine -/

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

/-- Every source is loaded before the destination is written. The live-slot
allocator can therefore overwrite the last-use operand of an instruction. -/
@[expose] def selectVOp (inputReg : SbpfReg) (readOff : Nat → UInt16)
    (dstOff : UInt16) (op : VOp UInt64) : List SbpfInsn :=
  match op with
  | .loadConst c =>
    emitLoadImm64 .r1 .r2 c ++ [ .stxdw .r10 .r1 dstOff ]
  | .loadInput i =>
    [ .ldxdw .r1 inputReg (slotOff i)
    , .stxdw .r10 .r1 dstOff ]
  | .addWires i j =>
    [ .ldxdw .r1 .r10 (readOff i)
    , .ldxdw .r2 .r10 (readOff j)
    , .add64 .r1 .r2
    , .stxdw .r10 .r1 dstOff ]
  | .subWires i j =>
    [ .ldxdw .r1 .r10 (readOff i)
    , .ldxdw .r2 .r10 (readOff j)
    , .sub64 .r1 .r2
    , .stxdw .r10 .r1 dstOff ]
  | .mulWires i j =>
    [ .ldxdw .r1 .r10 (readOff i)
    , .ldxdw .r2 .r10 (readOff j)
    , .mul64 .r1 .r2
    , .stxdw .r10 .r1 dstOff ]
  | .negWire i =>
    [ .mov32Imm .r1 0
    , .ldxdw .r2 .r10 (readOff i)
    , .sub64 .r1 .r2
    , .stxdw .r10 .r1 dstOff ]
  | .scaleWire k i =>
    emitLoadImm64 .r1 .r2 k ++
    [ .ldxdw .r2 .r10 (readOff i)
    , .mul64 .r1 .r2
    , .stxdw .r10 .r1 dstOff ]
  | .assertZero i =>
    [ .ldxdw .r1 .r10 (readOff i)
    , .jeqImm .r1 0 1
    , .mov32Imm .r0 0 ]

/-- Project the architectural result of the canonical metered interpreter.
Faults, environment calls and fuel exhaustion never produce a verdict. -/
@[expose] def runSvmToExit (fuel : Nat) (s : SvmV3State) : Option UInt64 :=
  (runSvmUntilHalt fuel s).map fun t => t.regs 0

theorem runSvmToExit_succ (fuel : Nat) (s : SvmV3State) :
    runSvmToExit (fuel+1) s =
      match svmV3Machine.step s with
      | .next t => runSvmToExit fuel t
      | .halted t status => if status == (t.regs 0).toNat then some (t.regs 0) else none
      | _ => none := by
  rw [runSvmToExit, runSvmUntilHalt]
  cases svmV3Machine.step s with
  | next t => simp only [periodically_eq, runSvmToExit]
  | halted t status =>
    simp only
    split <;> rfl
  | _ => rfl

/-- ABI for a raw predicate, separate from the Agave serialized account ABI.
The loader places the actual number of words in r2. 4097 denotes any vector
longer than the largest contiguous range addressable by signed load offsets.
Saturate before narrowing so even very large lengths cannot alias a valid one. -/
@[expose] def entryRegs (words : Nat) : SvmReg → UInt64 := fun i => match i.val with
  | 1 => inputRegionStart
  | 2 => UInt64.ofNat (min words 4097)
  | 10 => stackRegionStart + UInt64.ofNat stackFrameSize
  | _ => 0

@[expose] def runMountedSbpf (words : List UInt64) (inputs : List UInt64) : Option UInt64 :=
  let data := ByteArray.mk (inputs.flatMap wordToBytesLE).toArray
  let input : InputRegion :=
    { vaddrOffset := 0, data, addressSpaceReserved := data.size, writable := false }
  let st : SvmV3State :=
    { prog := { text := words.toArray }
      regs := entryRegs inputs.length
      pc := 0, frames := [], cu := 1400000
      mem := { SvmMemory.empty with stack := zeroBytes stackFrameSize, inputs := #[input] } }
  runSvmToExit words.length st

private theorem loadImm64_reconstruct_bits (c : UInt64) :
    ((c >>> 32).toUInt32.toUInt64 <<< ((32 : UInt64) &&& 63)) ^^^ c.toUInt32.toUInt64 = c := by
  have hMask : ((32 : UInt64) &&& 63) = 32 := by decide
  rw [hMask]
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (((((c.toBitVec >>> (32 : Nat)).setWidth 32).setWidth 64) <<< (32 : Nat)) ^^^
    ((c.toBitVec.setWidth 32).setWidth 64)).getLsbD i = c.toBitVec.getLsbD i
  by_cases h : i < 32
  · simp [BitVec.getLsbD_setWidth, hi, h]
  · have h32 : i - 32 < 32 := by omega
    have h64 : i - 32 < 64 := by omega
    have hi' : 32 + (i - 32) = i := by omega
    simp [BitVec.getLsbD_setWidth,
      hi, h, h32, h64, hi']

/-- MOV32 uses the mount's zero extension, even for words with bit 31 set. -/
theorem loadImm64_reconstruct (c : UInt64) :
    (zx32 (c >>> 32).toUInt32 <<< ((32 : UInt64) &&& 63)) ^^^ zx32 c.toUInt32 = c :=
  loadImm64_reconstruct_bits c

theorem vTapeGet_append_single (tape : List UInt64) (v : UInt64) (k : Nat) :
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

/-- Raw algebraic body only. Arity guard, early EXIT, two entry instructions, up to eight per VOp, final EXIT. -/
@[expose] def twoStratumSbpfCuBound (prog : TwoStratumProg UInt64) : Nat :=
  8 * prog.vops.length + 5

end Aurora.Target.SbpfV3

end
