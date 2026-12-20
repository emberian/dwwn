module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.SvmMount.Word
public import Aurora.Exec.KeccakBytes
public import Aurora.Exec.Blake3

set_option autoImplicit false

public section

namespace Aurora.Mounts.SvmMount

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Lift

/-! ## 2. `SBPFv3` Versions, 64-Bit Raw Instruction Decoder, & Full Instruction AST -/

/-- sBPF version flags matching Firedancer (`fd_sbpf_loader.h`) and Agave (`SBPFVersion`). -/
inductive SvmVersion where
  | v0 | v1 | v2 | v3 | v4
  deriving DecidableEq, Repr, Inhabited

namespace SvmVersion

@[expose] def geV3 : SvmVersion → Bool
  | .v3 | .v4 => true
  | _ => false

@[expose] def manualStackFrameBump (v : SvmVersion) : Bool := v == .v1 || v == .v2
@[expose] def stackFrameGaps (v : SvmVersion) : Bool := v == .v0
@[expose] def enablePqr (v : SvmVersion) : Bool := v == .v2
@[expose] def explicitSignExtensionOfResults (v : SvmVersion) : Bool := v == .v2
@[expose] def swapSubRegImmOperands (v : SvmVersion) : Bool := v == .v2
@[expose] def disableNeg (v : SvmVersion) : Bool := v == .v2
@[expose] def callxUsesSrcReg (v : SvmVersion) : Bool := v == .v2
@[expose] def disableLddw (v : SvmVersion) : Bool := v == .v2
@[expose] def disableLe (v : SvmVersion) : Bool := v == .v2
@[expose] def moveMemoryIxClasses (v : SvmVersion) : Bool := v == .v2
@[expose] def staticSyscalls (v : SvmVersion) : Bool := v.geV3
@[expose] def lowerRodataVaddr (v : SvmVersion) : Bool := v.geV3
@[expose] def enableJmp32 (v : SvmVersion) : Bool := v.geV3
@[expose] def callxUsesDstReg (v : SvmVersion) : Bool := v.geV3

end SvmVersion

/-- 4-bit sBPF register index (`r0..r15`; `r0..r10` architectural). -/
abbrev SvmReg := Fin 16

/-- Raw 64-bit sBPF instruction word split into `(opc, dst, src, off, imm)`. -/
structure RawSvmInstr where
  opc : UInt8
  dst : SvmReg
  src : SvmReg
  off : UInt16
  imm : UInt32
  deriving DecidableEq, Repr, Inhabited

namespace RawSvmInstr

/-- Decode a little-endian 64-bit sBPF instruction word into `RawSvmInstr`. -/
@[expose] def ofWord (w : UInt64) : RawSvmInstr where
  opc := w.toUInt8
  dst := ⟨((w >>> 8) &&& 15).toNat,
    Nat.lt_of_le_of_lt (m := (15 : UInt64).toNat)
      (by rw [UInt64.toNat_and]; exact Nat.and_le_right) (by decide)⟩
  src := ⟨((w >>> 12) &&& 15).toNat,
    Nat.lt_of_le_of_lt (m := (15 : UInt64).toNat)
      (by rw [UInt64.toNat_and]; exact Nat.and_le_right) (by decide)⟩
  off := (w >>> 16).toUInt16
  imm := (w >>> 32).toUInt32

/-- Encode `RawSvmInstr` back into a little-endian 64-bit instruction word (`fd_vm_instr`). -/
@[expose] def toWord (r : RawSvmInstr) : UInt64 :=
  UInt64.ofNat
    (r.opc.toNat + r.dst.val * 2 ^ 8 + r.src.val * 2 ^ 12 + r.off.toNat * 2 ^ 16
      + r.imm.toNat * 2 ^ 32)

private theorem unpack_word (op d s off imm n : Nat)
    (hop : op < 256) (hd : d < 16) (hs : s < 16)
    (ho : off < 65536) (hi : imm < 4294967296)
    (hn : n = (op + d * 256 + s * 4096 + off * 65536 + imm * 4294967296) % 2^64) :
    n % 256 = op ∧ n / 256 % 16 = d ∧ n / 4096 % 16 = s ∧
    n / 65536 % 65536 = off ∧ n / 4294967296 % 4294967296 = imm := by
  omega

/-- Normalize shifts and truncations with word lemmas before comparing fields.
Keeping the packed value abstract avoids reducing shifts of symbolic products. -/
private theorem ofWord_fields (w : UInt64) (op : UInt8) (d s : SvmReg)
    (off : UInt16) (imm : UInt32)
    (h : w.toNat % 256 = op.toNat ∧ w.toNat / 256 % 16 = d.val ∧
      w.toNat / 4096 % 16 = s.val ∧ w.toNat / 65536 % 65536 = off.toNat ∧
      w.toNat / 4294967296 % 4294967296 = imm.toNat) :
    ofWord w = ⟨op, d, s, off, imm⟩ := by
  have mask (x : Nat) : x &&& 15 = x % 16 := Nat.and_two_pow_sub_one_eq_mod x 4
  unfold ofWord
  rw [RawSvmInstr.mk.injEq]
  refine ⟨UInt8.toNat_inj.mp ?_, Fin.ext ?_, Fin.ext ?_, UInt16.toNat_inj.mp ?_,
    UInt32.toNat_inj.mp ?_⟩
  · rw [UInt64.toNat_toUInt8]
    exact h.1
  · change ((w >>> 8) &&& 15).toNat = d.val
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
      show (15 : UInt64).toNat = 15 by decide, mask]
    exact h.2.1
  · change ((w >>> 12) &&& 15).toNat = s.val
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
      show (15 : UInt64).toNat = 15 by decide, mask]
    exact h.2.2.1
  · rw [UInt64.toNat_toUInt16, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    exact h.2.2.2.1
  · rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    exact h.2.2.2.2

theorem ofWord_toWord (r : RawSvmInstr) : ofWord (toWord r) = r := by
  obtain ⟨op, d, s, off, imm⟩ := r
  apply ofWord_fields
  apply unpack_word _ _ _ _ _ _ op.toNat_lt d.isLt s.isLt off.toNat_lt imm.toNat_lt
  rw [toWord, UInt64.toNat_ofNat']

end RawSvmInstr

inductive SvmWidth where
  | w32 | w64
  deriving DecidableEq, Repr

inductive SvmOperand where
  | reg (r : SvmReg)
  | imm (i : UInt32)
  deriving DecidableEq, Repr

inductive SvmAluOp where
  | add | sub | mul | div | or | and | lsh | rsh | mod | xor | mov | arsh
  deriving DecidableEq, Repr

inductive SvmPqrOp where
  | lmul | uhmul | udiv | urem | shmul | sdiv | srem
  deriving DecidableEq, Repr

inductive SvmCond where
  | eq | gt | ge | set | ne | sgt | sge | lt | le | slt | sle
  deriving DecidableEq, Repr

inductive SvmMemSz where
  | b | h | w | q
  deriving DecidableEq, Repr

@[expose] def SvmMemSz.bytes : SvmMemSz → Nat
  | .b => 1 | .h => 2 | .w => 4 | .q => 8

/-- Full decoded sBPF instruction AST (13 instruction families matching `ar-lean-svm`). -/
inductive SvmInstr where
  | alu    (w : SvmWidth) (op : SvmAluOp) (dst : SvmReg) (src : SvmOperand)
  | neg    (w : SvmWidth) (dst : SvmReg)
  | pqr    (w : SvmWidth) (op : SvmPqrOp) (dst : SvmReg) (src : SvmOperand)
  | hor64  (dst : SvmReg) (imm : UInt32)
  | lddw   (dst : SvmReg) (immLo : UInt32)
  | endian (big : Bool) (dst : SvmReg) (bits : UInt32)
  | load   (sz : SvmMemSz) (dst src : SvmReg) (off : UInt16)
  | store  (sz : SvmMemSz) (dst : SvmReg) (off : UInt16) (src : SvmOperand)
  | ja     (off : UInt16)
  | jmp    (w : SvmWidth) (c : SvmCond) (dst : SvmReg) (src : SvmOperand) (off : UInt16)
  | call   (src : SvmReg) (imm : UInt32)
  | callx  (dst src : SvmReg) (imm : UInt32)
  | exit
  deriving DecidableEq, Repr

/-- Full version-parametric Firedancer/Agave sBPF opcode decoder (ported from `Decode.lean`). -/
@[expose] def decodeSvm (v : SvmVersion) (r : RawSvmInstr) : Option SvmInstr :=
  let d := r.dst
  let s := r.src
  let o := r.off
  let i := r.imm
  let R := SvmOperand.reg s
  let I := SvmOperand.imm i
  let mm := v.moveMemoryIxClasses
  let pqr := v.enablePqr
  let j32 := v.enableJmp32
  let on (c : Bool) (x : SvmInstr) : Option SvmInstr := if c then some x else none
  let shared (c : SvmCond) (src : SvmOperand) (q : SvmInstr) : Option SvmInstr :=
    if j32 then some (.jmp .w32 c d src o) else if pqr then some q else none
  match r.opc.toNat with
  | 0x04 => some (.alu .w32 .add d I)
  | 0x05 => some (.ja o)
  | 0x07 => some (.alu .w64 .add d I)
  | 0x0c => some (.alu .w32 .add d R)
  | 0x0f => some (.alu .w64 .add d R)
  | 0x14 => some (.alu .w32 .sub d I)
  | 0x15 => some (.jmp .w64 .eq d I o)
  | 0x16 => on j32 (.jmp .w32 .eq d I o)
  | 0x17 => some (.alu .w64 .sub d I)
  | 0x18 => on (!v.disableLddw) (.lddw d i)
  | 0x1c => some (.alu .w32 .sub d R)
  | 0x1d => some (.jmp .w64 .eq d R o)
  | 0x1e => on j32 (.jmp .w32 .eq d R o)
  | 0x1f => some (.alu .w64 .sub d R)
  | 0x24 => on (!pqr) (.alu .w32 .mul d I)
  | 0x25 => some (.jmp .w64 .gt d I o)
  | 0x26 => on j32 (.jmp .w32 .gt d I o)
  | 0x27 => some (if mm then .store .b d o I else .alu .w64 .mul d I)
  | 0x2c => some (if mm then .load .b d s o else .alu .w32 .mul d R)
  | 0x2d => some (.jmp .w64 .gt d R o)
  | 0x2e => on j32 (.jmp .w32 .gt d R o)
  | 0x2f => some (if mm then .store .b d o R else .alu .w64 .mul d R)
  | 0x34 => on (!pqr) (.alu .w32 .div d I)
  | 0x35 => some (.jmp .w64 .ge d I o)
  | 0x36 => shared .ge I (.pqr .w64 .uhmul d I)
  | 0x37 => some (if mm then .store .h d o I else .alu .w64 .div d I)
  | 0x3c => some (if mm then .load .h d s o else .alu .w32 .div d R)
  | 0x3d => some (.jmp .w64 .ge d R o)
  | 0x3e => shared .ge R (.pqr .w64 .uhmul d R)
  | 0x3f => some (if mm then .store .h d o R else .alu .w64 .div d R)
  | 0x44 => some (.alu .w32 .or d I)
  | 0x45 => some (.jmp .w64 .set d I o)
  | 0x46 => shared .set I (.pqr .w32 .udiv d I)
  | 0x47 => some (.alu .w64 .or d I)
  | 0x4c => some (.alu .w32 .or d R)
  | 0x4d => some (.jmp .w64 .set d R o)
  | 0x4e => shared .set R (.pqr .w32 .udiv d R)
  | 0x4f => some (.alu .w64 .or d R)
  | 0x54 => some (.alu .w32 .and d I)
  | 0x55 => some (.jmp .w64 .ne d I o)
  | 0x56 => shared .ne I (.pqr .w64 .udiv d I)
  | 0x57 => some (.alu .w64 .and d I)
  | 0x5c => some (.alu .w32 .and d R)
  | 0x5d => some (.jmp .w64 .ne d R o)
  | 0x5e => shared .ne R (.pqr .w64 .udiv d R)
  | 0x5f => some (.alu .w64 .and d R)
  | 0x61 => on (!mm) (.load .w d s o)
  | 0x62 => on (!mm) (.store .w d o I)
  | 0x63 => on (!mm) (.store .w d o R)
  | 0x64 => some (.alu .w32 .lsh d I)
  | 0x65 => some (.jmp .w64 .sgt d I o)
  | 0x66 => shared .sgt I (.pqr .w32 .urem d I)
  | 0x67 => some (.alu .w64 .lsh d I)
  | 0x69 => on (!mm) (.load .h d s o)
  | 0x6a => on (!mm) (.store .h d o I)
  | 0x6b => on (!mm) (.store .h d o R)
  | 0x6c => some (.alu .w32 .lsh d R)
  | 0x6d => some (.jmp .w64 .sgt d R o)
  | 0x6e => shared .sgt R (.pqr .w32 .urem d R)
  | 0x6f => some (.alu .w64 .lsh d R)
  | 0x71 => on (!mm) (.load .b d s o)
  | 0x72 => on (!mm) (.store .b d o I)
  | 0x73 => on (!mm) (.store .b d o R)
  | 0x74 => some (.alu .w32 .rsh d I)
  | 0x75 => some (.jmp .w64 .sge d I o)
  | 0x76 => shared .sge I (.pqr .w64 .urem d I)
  | 0x77 => some (.alu .w64 .rsh d I)
  | 0x79 => on (!mm) (.load .q d s o)
  | 0x7a => on (!mm) (.store .q d o I)
  | 0x7b => on (!mm) (.store .q d o R)
  | 0x7c => some (.alu .w32 .rsh d R)
  | 0x7d => some (.jmp .w64 .sge d R o)
  | 0x7e => shared .sge R (.pqr .w64 .urem d R)
  | 0x7f => some (.alu .w64 .rsh d R)
  | 0x84 => on (!v.disableNeg) (.neg .w32 d)
  | 0x85 => some (.call s i)
  | 0x86 => on pqr (.pqr .w32 .lmul d I)
  | 0x87 => some (if mm then .store .w d o I else .neg .w64 d)
  | 0x8c => on mm (.load .w d s o)
  | 0x8d => some (.callx d s i)
  | 0x8e => on pqr (.pqr .w32 .lmul d R)
  | 0x8f => on mm (.store .w d o R)
  | 0x94 => on (!pqr) (.alu .w32 .mod d I)
  | 0x95 => some .exit
  | 0x96 => on pqr (.pqr .w64 .lmul d I)
  | 0x97 => some (if mm then .store .q d o I else .alu .w64 .mod d I)
  | 0x9c => some (if mm then .load .q d s o else .alu .w32 .mod d R)
  | 0x9e => on pqr (.pqr .w64 .lmul d R)
  | 0x9f => some (if mm then .store .q d o R else .alu .w64 .mod d R)
  | 0xa4 => some (.alu .w32 .xor d I)
  | 0xa5 => some (.jmp .w64 .lt d I o)
  | 0xa6 => on j32 (.jmp .w32 .lt d I o)
  | 0xa7 => some (.alu .w64 .xor d I)
  | 0xac => some (.alu .w32 .xor d R)
  | 0xad => some (.jmp .w64 .lt d R o)
  | 0xae => on j32 (.jmp .w32 .lt d R o)
  | 0xaf => some (.alu .w64 .xor d R)
  | 0xb4 => some (.alu .w32 .mov d I)
  | 0xb5 => some (.jmp .w64 .le d I o)
  | 0xb6 => shared .le I (.pqr .w64 .shmul d I)
  | 0xb7 => some (.alu .w64 .mov d I)
  | 0xbc => some (.alu .w32 .mov d R)
  | 0xbd => some (.jmp .w64 .le d R o)
  | 0xbe => shared .le R (.pqr .w64 .shmul d R)
  | 0xbf => some (.alu .w64 .mov d R)
  | 0xc4 => some (.alu .w32 .arsh d I)
  | 0xc5 => some (.jmp .w64 .slt d I o)
  | 0xc6 => shared .slt I (.pqr .w32 .sdiv d I)
  | 0xc7 => some (.alu .w64 .arsh d I)
  | 0xcc => some (.alu .w32 .arsh d R)
  | 0xcd => some (.jmp .w64 .slt d R o)
  | 0xce => shared .slt R (.pqr .w32 .sdiv d R)
  | 0xcf => some (.alu .w64 .arsh d R)
  | 0xd4 => on (!v.disableLe) (.endian false d i)
  | 0xd5 => some (.jmp .w64 .sle d I o)
  | 0xd6 => shared .sle I (.pqr .w64 .sdiv d I)
  | 0xdc => some (.endian true d i)
  | 0xdd => some (.jmp .w64 .sle d R o)
  | 0xde => shared .sle R (.pqr .w64 .sdiv d R)
  | 0xe6 => on pqr (.pqr .w32 .srem d I)
  | 0xee => on pqr (.pqr .w32 .srem d R)
  | 0xf6 => on pqr (.pqr .w64 .srem d I)
  | 0xf7 => on v.disableLddw (.hor64 d i)
  | 0xfe => on pqr (.pqr .w64 .srem d R)
  | _ => none

/-- Authoritative `SBPFv3` instruction word decoder. -/
@[expose] def decodeSvmV3 (w : UInt64) : Option SvmInstr :=
  decodeSvm .v3 (RawSvmInstr.ofWord w)

/-- Authoritative `SBPFv2` instruction word decoder (enabling PQR & `hor64` slots). -/
@[expose] def decodeSvmV2 (w : UInt64) : Option SvmInstr :=
  decodeSvm .v2 (RawSvmInstr.ofWord w)

/-! ## 4. Bounded 5-Region `SvmMemory` & 64-Frame Call Stack -/

/-- `FD_VM_STACK_FRAME_MAX`: 64 nested call frames. -/
@[expose] def maxCallDepth : Nat := 64

/-- `FD_VM_STACK_FRAME_SZ`: 4096 bytes per stack frame. -/
@[expose] def stackFrameSize : Nat := 4096

/-- `FD_VM_STACK_MAX`: `64 * 4096 = 262,144` bytes total stack. -/
@[expose] def stackMax : Nat := maxCallDepth * stackFrameSize

/-- `FD_RUNTIME_ACC_SZ_MAX`: 10 MiB max account region size. -/
@[expose] def accSzMax : Nat := 10 * 1024 * 1024

/-- `FD_MAX_ACCOUNT_DATA_GROWTH_PER_TRANSACTION`: 20 MiB max txn growth. -/
@[expose] def maxAccountDataGrowthPerTxn : Nat := 2 * accSzMax

@[expose] def stackRegionStart : UInt64 := 0x200000000
@[expose] def inputRegionStart : UInt64 := 0x400000000

/-- One sub-region of region 4 (`inputs`), matching `ar-lean-svm/Svm/Spec/Sbpf/Memory.lean`. -/
structure InputRegion where
  vaddrOffset          : Nat
  data                 : ByteArray
  addressSpaceReserved : Nat
  writable             : Bool
  hostBase             : Nat := 0

/-- Bounded 5-region sBPF memory (`rodata`, `stack`, `heap`, `inputs` array). -/
structure SvmMemory where
  rodata      : ByteArray
  stack       : ByteArray
  heap        : ByteArray
  inputs      : Array InputRegion
  resizeDelta : Int := 0

inductive SvmRegionId where
  | unmapped
  | rodata
  | stack
  | heap
  | input (idx : Nat)
  deriving DecidableEq, Repr

structure SvmLoc where
  region : SvmRegionId
  off    : Nat
  deriving DecidableEq, Repr

structure SvmMemCfg where
  lowerRodata : Bool := true
  stackGaps   : Bool := false
  vasAdjust   : Bool := false
  deriving DecidableEq, Repr

namespace SvmMemory

@[expose] def empty : SvmMemory :=
  { rodata := .empty, stack := .empty, heap := .empty, inputs := #[] }

@[expose] def bytes (m : SvmMemory) : SvmRegionId → ByteArray
  | .unmapped => ByteArray.empty
  | .rodata   => m.rodata
  | .stack    => m.stack
  | .heap     => m.heap
  | .input i  => (m.inputs[i]?.map (·.data)).getD ByteArray.empty

@[expose] def setBytes (m : SvmMemory) (r : SvmRegionId) (b : ByteArray) : SvmMemory :=
  match r with
  | .unmapped | .rodata => m
  | .stack   => { m with stack := b }
  | .heap    => { m with heap := b }
  | .input i => { m with inputs := m.inputs.modify i fun x => { x with data := b } }

@[expose] def inputIdx (m : SvmMemory) (offset : Nat) : Nat :=
  (m.inputs.findIdx? fun r => offset < r.vaddrOffset + r.addressSpaceReserved).getD
    (m.inputs.size - 1)

/-- Bounded 5-region virtual-to-buffer translation:
- Region 0: `rodata` when `cfg.lowerRodata = true` (sBPF v3+), read-only;
- Region 1: `rodata` when `cfg.lowerRodata = false` (v0–v2), else unmapped;
- Region 2: `stack` (`64 * 4096` bytes max, with optional v0 stack gaps);
- Region 3: `heap` (`ByteArray`);
- Region 4: `inputs` (`Array InputRegion`), checking `sz ≤ r.data.size - off` and `writable`! -/
@[expose] def translate (cfg : SvmMemCfg) (m : SvmMemory) (vaddr : UInt64)
    (sz : Nat) (write : Bool) : Option SvmLoc :=
  let region := (vaddr >>> 32).toNat
  let offset := (vaddr &&& 0xffffffff).toNat
  let flat (rid : SvmRegionId) (size off : Nat) : Option SvmLoc :=
    if sz ≤ size - min off size then some ⟨rid, off⟩ else none
  let rodata : Option SvmLoc := flat .rodata (if write then 0 else m.rodata.size) offset
  let unmapped : Option SvmLoc := flat .unmapped 0 offset
  match region with
  | 0 => if cfg.lowerRodata then rodata else unmapped
  | 1 => if cfg.lowerRodata then unmapped else rodata
  | 2 =>
    let stackBound := min m.stack.size stackMax
    if cfg.stackGaps then
      if (offset / 0x1000) % 2 = 1 then none
      else flat .stack stackBound ((offset / 0x1000) * 0x800 + offset % 0x1000)
    else flat .stack stackBound offset
  | 3 => flat .heap m.heap.size offset
  | 4 =>
    let idx := m.inputIdx offset
    match m.inputs[idx]? with
    | none => none
    | some r =>
      if offset < r.vaddrOffset then none
      else
        let relOff := offset - r.vaddrOffset
        let inRegion := r.data.size - relOff
        if sz > inRegion then none
        else if write && !r.writable then none
        else some ⟨.input idx, relOff⟩
  | _ => unmapped

/-- Grow writable input sub-region on OOB write under `vasAdjust`. -/
@[expose] def growForWrite (cfg : SvmMemCfg) (m : SvmMemory) (vaddr : UInt64)
    (sz : Nat) : SvmMemory :=
  if !cfg.vasAdjust || vaddr >>> 32 ≠ 4 then m
  else
    let offset := (vaddr &&& 0xffffffff).toNat
    let idx := m.inputIdx offset
    match m.inputs[idx]? with
    | none => m
    | some r =>
      if offset < r.vaddrOffset then m
      else
        let relOff := offset - r.vaddrOffset
        let requested := relOff + sz
        if sz ≤ r.data.size - relOff then m
        else if !r.writable || requested > r.addressSpaceReserved then m
        else
          let remaining := ((maxAccountDataGrowthPerTxn : Int) - m.resizeDelta).toNat
          let newSz := min (min r.addressSpaceReserved accSzMax) (r.data.size + remaining)
          if newSz ≤ r.data.size then m
          else
            let grown := r.data ++ zeroBytes (newSz - r.data.size)
            { m with
              resizeDelta := m.resizeDelta + ((newSz - r.data.size : Nat) : Int)
              inputs := m.inputs.set! idx { r with data := grown } }

@[expose] def load (m : SvmMemory) (l : SvmLoc) (n : Nat) : UInt64 :=
  loadLE64 (m.bytes l.region) l.off n

@[expose] def store (m : SvmMemory) (l : SvmLoc) (n : Nat) (v : UInt64) : SvmMemory :=
  m.setBytes l.region (storeLE64 (m.bytes l.region) l.off v n)

end SvmMemory

/-- Writing to region 0 (`rodata` under `SBPFv3` `lowerRodata = true`) with `sz > 0` always faults. -/
theorem svmMemory_rodata_write_faults (m : SvmMemory) (off : UInt32) (sz : Nat) (hSz : 0 < sz) :
    m.translate { lowerRodata := true, stackGaps := false, vasAdjust := false }
      (zx32 off) sz true = none := by
  unfold SvmMemory.translate zx32
  have hReg : (off.toUInt64 >>> 32).toNat = 0 := by
    rw [UInt64.toNat_shiftRight]
    have hSh : (32 : UInt64).toNat % 64 = 32 := by decide
    have hLt : off.toUInt64.toNat < 2 ^ 32 := off.toBitVec.isLt
    rw [hSh, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt hLt
  rw [hReg]
  simp only [↓reduceIte, Nat.min_zero, Nat.sub_zero]
  have hNotLe : ¬ (sz ≤ 0) := by omega
  simp [hNotLe]

/-- Callee-saved call frame pushed on `call`/`callx` and restored on `exit`. -/
structure SvmFrame where
  r6    : UInt64
  r7    : UInt64
  r8    : UInt64
  r9    : UInt64
  r10   : UInt64
  retPc : Nat
  deriving DecidableEq, Repr, Inhabited

@[expose] def SvmFrame.zero : SvmFrame := ⟨0, 0, 0, 0, 0, 0⟩

/-! ## 5. Syscalls, `SvmProgram`, `SvmV3State`, & Authoritative Reference Step -/

/-- Recognized Solana runtime syscalls dispatched via SIMD-0178 `call src=0 imm`. -/
inductive SvmSyscallKind where
  | solKeccak256
  | solBlake3
  | custom (key : UInt32)
  deriving DecidableEq, Repr

/-- Murmur3-32 keys for `sol_keccak256` and `sol_blake3`. -/
@[expose] def syscallKeyKeccak256 : UInt32 := 0xd7793abb
@[expose] def syscallKeyBlake3    : UInt32 := 0x174c5122

@[expose] def classifySyscall (key : UInt32) : SvmSyscallKind :=
  if key == syscallKeyKeccak256 then .solKeccak256
  else if key == syscallKeyBlake3 then .solBlake3
  else .custom key

/-- Environment request emitted by `svmV3Machine` when executing a syscall instruction. -/
structure SvmSyscallReq where
  key  : UInt32
  kind : SvmSyscallKind
  deriving DecidableEq, Repr

@[expose] def mkSyscallReq (key : UInt32) : SvmSyscallReq :=
  { key := key, kind := classifySyscall key }

/-- Immutable sBPF program configuration (matches `ar-lean-svm` `Svm.Program`). -/
structure SvmProgram where
  version    : SvmVersion := .v3
  text       : Array UInt64
  entryPc    : Nat := 0
  textOff    : Nat := 0
  isCalldest : Nat → Bool := fun _ => false
  isSyscall  : UInt32 → Bool := fun k => k == syscallKeyKeccak256 || k == syscallKeyBlake3
  vasAdjust  : Bool := false

namespace SvmProgram

@[expose] def stackGaps (p : SvmProgram) : Bool :=
  p.version.stackFrameGaps && !p.vasAdjust

@[expose] def stackBump (p : SvmProgram) : Nat :=
  if p.stackGaps then 2 * stackFrameSize
  else if p.version.manualStackFrameBump then 0
  else stackFrameSize

@[expose] def memCfg (p : SvmProgram) : SvmMemCfg :=
  { lowerRodata := p.version.lowerRodataVaddr
    stackGaps   := p.stackGaps
    vasAdjust   := p.vasAdjust }

@[expose] def instrAt (p : SvmProgram) (pc : Nat) : Option SvmInstr :=
  match p.text[pc]? with
  | none => none
  | some w => decodeSvm p.version (RawSvmInstr.ofWord w)

end SvmProgram

/-- Full architectural `SBPFv3` VM state (`r0..r15`, 64-bit `pc`, 64-frame call stack,
5-region memory, pre-instruction `cu` meter, and program). -/
structure SvmV3State where
  regs   : SvmReg → UInt64
  pc     : UInt64
  frames : List SvmFrame
  mem    : SvmMemory
  cu     : Nat
  prog   : SvmProgram

@[expose] def setRegFn (regs : SvmReg → UInt64) (r : SvmReg) (v : UInt64) : SvmReg → UInt64 :=
  fun q => if decide (q = r) then v else regs q

/-- Byte-oriented public entry point for the list-based BLAKE3 implementation. -/
@[expose] def blake3Hash (msg : ByteArray) : ByteArray :=
  ⟨(Aurora.Exec.Blake3.hash msg.data.toList).toArray⟩

open Aurora.Exec.KeccakDuplexMerkle

/-- The two registered hash ABIs share the same checks and price schedule. -/
inductive SvmHash where
  | keccak256 | blake3
  deriving Repr, DecidableEq

@[expose] def SvmHash.digest : SvmHash → ByteArray → ByteArray
  | .keccak256 => fun msg => hash256ToBytes (keccak256Bytes msg)
  | .blake3 => blake3Hash

/-- Input regions can start at different host and guest residues. -/
@[expose] def SvmMemory.hostAddr (m : SvmMemory) (l : SvmLoc) : Nat :=
  match l.region with
  | .input i => ((m.inputs[i]?.map (·.hostBase)).getD 0) + l.off
  | _ => l.off

/-- A preflight collects bounded references, never materializing the message
before the CU check. Even a failed translation preserves the prefix charge. -/
inductive HashPlan where
  | invalid (fee : Nat) (reads : List (UInt64 × Nat))
  | ready (fee : Nat) (reads : List (UInt64 × Nat)) (mem : SvmMemory)
      (out : SvmLoc) (parts : List (SvmLoc × Nat))

@[expose] def canPayHash (budget : Option Nat) (fee : Nat) : Bool :=
  match budget with
  | none => true
  | some cu => decide (fee + 1 ≤ cu)

/-- One 16-byte SolBytes descriptor per iteration. Empty slices still cost 10
units, but require no mapping. The base fee and all earlier slice fees take
priority over a later bad pointer. -/
@[expose] def scanHashSlices (cfg : SvmMemCfg) (m : SvmMemory) (out : SvmLoc)
    (raw : ByteArray) (budget : Option Nat) : Nat → Nat → Nat → List (UInt64 × Nat) → List (SvmLoc × Nat) → HashPlan
  | 0, _, fee, reads, parts => .ready fee reads.reverse m out parts.reverse
  | n+1, i, fee, reads, parts =>
    let addr := loadLE64 raw i 8
    let len := (loadLE64 raw (i+8) 8).toNat
    if len = 0 then
      if canPayHash budget (fee+10) then scanHashSlices cfg m out raw budget n (i+16) (fee+10) reads parts
      else .invalid (fee+10) reads.reverse
    else if len > 2^63 - 1 then .invalid fee reads.reverse
    else
      match m.translate cfg addr len false with
      | none => .invalid fee reads.reverse
      | some loc =>
        let nextFee := fee + max 10 (len / 2)
        if canPayHash budget nextFee then
          scanHashSlices cfg m out raw budget n (i+16) nextFee ((addr,len) :: reads) ((loc,len) :: parts)
        else .invalid nextFee reads.reverse

/-- Solana hash ABI. The writable output is translated first, including any
enabled account growth. Translate the entire descriptor vector at once, so a
straddle between two separately readable input regions still fails. -/
@[expose] def planHash (cfg : SvmMemCfg) (mem : SvmMemory)
    (ptr count dest : UInt64) (budget : Option Nat) : HashPlan :=
  if count.toNat > 20000 then .invalid 0 []
  else if canPayHash budget 85 then
    let m := mem.growForWrite cfg dest 32
    match m.translate cfg dest 32 true with
    | none => .invalid 85 []
    | some out =>
      if count = 0 then .ready 85 [] m out []
      else
        let size := count.toNat * 16
        match m.translate cfg ptr size false with
        | none => .invalid 85 []
        | some l =>
          if ptr.toNat % 8 ≠ 0 ∨ m.hostAddr l % 8 ≠ 0 then .invalid 85 []
          else scanHashSlices cfg m out (m.bytes l.region) budget count.toNat l.off 85 [(ptr,size)] []
  else .invalid 85 []

/-- Each descriptor contributes at least ten CU, including empty slices.
Only the excess above ten depends on the lengths of the translated parts. -/
@[expose] def hashExtra (parts : List (SvmLoc × Nat)) : Nat :=
  (parts.map fun p => p.2 / 2 - 10).sum

@[expose] def hashCharge (count : UInt64) (parts : List (SvmLoc × Nat)) : Nat :=
  85 + count.toNat * 10 + hashExtra parts

/-- All reads are from the same immutable snapshot, so output can alias
descriptors or message bytes without changing the digest. -/
@[expose] def hashMessage (m : SvmMemory) (parts : List (SvmLoc × Nat)) : ByteArray :=
  parts.foldl (fun msg part =>
    let l := part.1
    msg ++ (m.bytes l.region).extract l.off (l.off + part.2)) ByteArray.empty

@[expose] def writeDigest (m : SvmMemory) (out : SvmLoc) (digest : ByteArray) : SvmMemory :=
  m.setBytes out.region (digest.copySlice 0 (m.bytes out.region) out.off 32)

@[expose] def runHash (alg : SvmHash) (s : SvmV3State) :
    IsaStepOutcome SvmV3State SvmSyscallReq :=
  match planHash s.prog.memCfg s.mem (s.regs 1) (s.regs 2) (s.regs 3) (some s.cu) with
  | .invalid fee _ =>
    if decide (fee + 1 ≤ s.cu) then .fault faultMemAccess else .fault faultOutOfMeter
  | .ready fee _ m out parts =>
    if decide (fee + 1 ≤ s.cu) then
      .next { s with
        pc := s.pc + 1, regs := setRegFn s.regs 0 0, cu := s.cu - (fee + 1),
        mem := writeDigest m out (alg.digest (hashMessage m parts)) }
    else .fault faultOutOfMeter

/-- Hashes execute in-band. Only registered extensions leave the machine. -/
@[expose] def SyscallHandler (s : SvmV3State) (req : SvmSyscallReq) :
    IsaStepOutcome SvmV3State SvmSyscallReq :=
  match req.kind with
  | .solKeccak256 => runHash .keccak256 s
  | .solBlake3 => runHash .blake3 s
  | .custom _ => .envCall req { s with pc := s.pc + 1, cu := s.cu - 1 }

end Aurora.Mounts.SvmMount

end
