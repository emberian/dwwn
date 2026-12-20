module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.SbpfV3Core

/-! The Solana hash ABI consumes an array of SolBytes (address, length)
descriptors in r1, its cardinality in r2, and the output address in r3.
Descriptors are aligned words in the current stack frame. Every depth below
is measured in bytes from r10 to the *first* byte of the object. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage

namespace SbpfHash
open Aurora.Target.SbpfV3 Aurora.Mounts.SvmMount

@[expose] def frame (depth : Nat) : UInt16 := 0 - UInt16.ofNat depth

/-- No pointer adjustment is narrowed to the signed 16-bit load field. -/
@[expose] def stackPtr (r : SbpfReg) (depth : Nat) : List SbpfInsn :=
  [.mov64Reg r .r10, .add64Imm r (0 - UInt32.ofNat depth)]

@[expose] def syscall : SvmHash → UInt32
  | .keccak256 => syscallKeccak256
  | .blake3 => syscallBlake3

/-- Both accepted syscall keys select a concrete mounted digest. The machine
retains its ordinary range checks, descriptor alignment, and CU checks. -/
theorem selected (alg : SvmHash) (s : SvmV3State) :
    decodeSvmV3 (encodeInsnWord (.callSyscall (syscall alg))) = some (.call 0 (syscall alg)) ∧
    SyscallHandler s (mkSyscallReq (syscall alg)) = runHash alg s := by
  constructor
  · rw [encodeInsnWord, decodeSvmV3, packSbpfWord_roundtrip]
    rfl
  · cases alg <;> rfl

/-- Write the descriptor from r4:r5 and call the selected syscall. -/
@[expose] def invoke (alg : SvmHash) (desc out : Nat) : List SbpfInsn :=
  [.stxdw .r10 .r4 (frame desc), .stxdw .r10 .r5 (frame (desc - 8))] ++
  stackPtr .r1 desc ++ [.mov32Imm .r2 1] ++ stackPtr .r3 out ++ [.callSyscall (syscall alg)]

/-- Input slice from a stable base (r6..r9) with an unsigned length. -/
@[expose] def hashRange (alg : SvmHash) (base : SbpfReg) (off len desc out : Nat) :
    List SbpfInsn :=
  [.mov64Reg .r4 base, .add64Imm .r4 (UInt32.ofNat off), .mov32Imm .r5 (UInt32.ofNat len)] ++
    invoke alg desc out

/-- Run-time slice length in a callee-saved register. -/
@[expose] def hashDynamic (alg : SvmHash) (base : SbpfReg) (off : Nat) (lenReg : SbpfReg)
    (desc out : Nat) : List SbpfInsn :=
  [.mov64Reg .r4 base, .add64Imm .r4 (UInt32.ofNat off), .mov64Reg .r5 lenReg] ++
    invoke alg desc out

@[expose] def hashStack (alg : SvmHash) (depth len desc out : Nat) : List SbpfInsn :=
  stackPtr .r4 depth ++ [.mov32Imm .r5 (UInt32.ofNat len)] ++ invoke alg desc out

/-- Each caller either proves these bounds statically or checks them before
emitting a fixed-frame call. Input and output may alias: the VM reads all
slices from the snapshot taken before writing the digest. -/
@[expose] def validStackCall (depth len desc out : Nat) : Bool :=
  decide (len ≤ depth ∧ depth ≤ 4096 ∧ 16 ≤ desc ∧ desc ≤ 4096 ∧ desc % 8 = 0 ∧
    32 ≤ out ∧ out ≤ 4096 ∧ (desc ≤ depth - len ∨ depth ≤ desc - 16))

/-- Copy a 32-byte digest from a register base. r4 is the cursor and r5
is the only temporary. Addresses use a full signed 32-bit adjustment. -/
@[expose] def copyDigest (base : SbpfReg) (off depth : Nat) : List SbpfInsn :=
  [.mov64Reg .r4 base, .add64Imm .r4 (UInt32.ofNat off)] ++
    (List.range 4).flatMap fun i =>
      [.ldxdw .r5 .r4 (UInt16.ofNat (8*i)), .stxdw .r10 .r5 (frame (depth - 8*i))]

/-- Keccak-256 of left || right || 0x01. The domain byte is distinct from
the Keccak padding added by the syscall. Scratch uses exactly 88 bytes:
two digests, the 8-byte word containing the domain byte, and one descriptor. -/
@[expose] def compress256 (left : SbpfReg) (lo : Nat) (right : SbpfReg) (ro scratch out : Nat) :
    List SbpfInsn :=
  copyDigest left lo scratch ++ copyDigest right ro (scratch-32) ++
    [.mov32Imm .r5 1, .stxdw .r10 .r5 (frame (scratch-64))] ++
    hashStack .keccak256 scratch 65 (scratch-72) out

theorem compress256_layout {scratch out : Nat} (lo : 88 ≤ scratch) (hi : scratch ≤ 4096)
    (aligned : scratch % 8 = 0) (outLo : 32 ≤ out) (outHi : out ≤ 4096) :
    validStackCall scratch 65 (scratch-72) out = true := by
  rw [validStackCall, decide_eq_true_eq]
  omega

theorem compress256_edges :
    validStackCall 4096 65 4024 32 = true ∧
    validStackCall 88 65 16 4096 = true ∧
    validStackCall 88 65 24 32 = false ∧
    validStackCall 88 65 17 32 = false :=
  ⟨compress256_layout (by decide) (by decide) (by decide) (by decide) (by decide),
   compress256_layout (by decide) (by decide) (by decide) (by decide) (by decide), rfl, rfl⟩

end SbpfHash

end Aurora.Target.ChainPackage
end
