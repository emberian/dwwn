module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveCursor

/-!
# Token-2022 TransferChecked via the C syscall ABI

The cursor has already rejected duplicate records and saved the actual VM
address of each account header. Follow those addresses even for read-only or
direct-mapped accounts. The only mutable descriptors are in the stack frame.

Account order is state, owner, PDA, source, mint, destination, multisig, token
program. The caller authenticates the token program, multisig and both parties
before entering this block. The CPI signs for one PDA, derived from the state
account key and a one-byte bump. The owner must independently sign the outer
transaction. See Svm.Spec.Syscall.Cpi and passwap's exec_transfer.
-/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Mounts.SvmMount Aurora.Target.SbpfV3

namespace TokenCpi

/-- Byte positions in the stack slab [r10−1024, r10−480). Each descriptor
and data word is aligned. A 10-byte wire packet starts at byte 7 of its
16-byte prefix so its amount can be stored with one aligned STXDW. -/
abbrev metas : Nat := 40
abbrev infos : Nat := metas + 6 * 16
abbrev packet : Nat := infos + 6 * 56
abbrev seeds : Nat := packet + 24
abbrev signers : Nat := seeds + 32

@[expose] def frame (i : Nat) : UInt16 := UInt16.ofNat (65536 - 1024 + i)

@[expose] def address (dst : SbpfReg) (i : Nat) : List SbpfInsn :=
  [.mov64Reg dst .r10, .add64Imm dst (UInt32.ofNat (2^32 - 1024 + i))]

/-- r1 is the record base. The C pointers must name the exact loader fields. -/
@[expose] def point (field : UInt32) (off : Nat) : List SbpfInsn :=
  [.mov64Reg .r2 .r1, .add64Imm .r2 field, .stxdw .r10 .r2 (frame off)]

/-- SolAccountMeta encodes is_writable then is_signer. The multisig itself
is not a signer. CPI signers are the derived PDA and the transaction owner. -/
@[expose] def transferRoles : List (Nat × UInt32) :=
  [(3, 1), (4, 0), (5, 1), (6, 0), (2, 256), (1, 256)]

/-- Build one 16-byte SolAccountMeta and corresponding 56-byte SolAccountInfo.
The latter takes actual flags from the caller, which can differ from the
callee privileges (in particular for the PDA). ABI v1 rent epoch is u64::MAX. -/
@[expose] def writeRole (i k : Nat) (flags : UInt32) : List SbpfInsn :=
  let m := metas + 16 * i
  let a := infos + 56 * i
  [.ldxdw .r1 .r10 (accountSlot k)] ++ point 8 m ++
  [.stxdw .r10 .r2 (frame a), .mov32Imm .r2 flags, .stxdw .r10 .r2 (frame (m+8))] ++
  point 72 (a+8) ++
  [.ldxdw .r2 .r1 80, .stxdw .r10 .r2 (frame (a+16))] ++
  point 88 (a+24) ++ point 40 (a+32) ++
  [.mov64Imm .r2 0xffffffff, .stxdw .r10 .r2 (frame (a+40)),
   .ldxw .r2 .r1 0, .mov32Imm .r3 8, .rsh64 .r2 .r3, .stxdw .r10 .r2 (frame (a+48))]

@[expose] def tables : List SbpfInsn :=
  transferRoles.zipIdx.flatMap fun ((k, flags), i) => writeRole i k flags

/-- Two SolSignerSeed slices: the state's public key and the bump byte. -/
@[expose] def pdaSeeds (bumpBase : SbpfReg) (bumpOffset : UInt16) : List SbpfInsn :=
  [.ldxdw .r1 .r10 (accountSlot 0)] ++ point 8 seeds ++
  [.mov32Imm .r2 32, .stxdw .r10 .r2 (frame (seeds + 8)),
   .mov64Reg .r2 bumpBase, .add64Imm .r2 bumpOffset.toUInt32,
   .stxdw .r10 .r2 (frame (seeds + 16)),
   .mov32Imm .r2 1, .stxdw .r10 .r2 (frame (seeds + 24))]

/-- SolInstruction for the selected token program, six metas, ten data bytes. -/
@[expose] def header : List SbpfInsn :=
  [.ldxdw .r1 .r10 (accountSlot 7)] ++ point 8 0 ++
  address .r2 metas ++
  [.stxdw .r10 .r2 (frame 8), .mov32Imm .r2 6, .stxdw .r10 .r2 (frame 16)] ++
  address .r2 (packet + 7) ++
  [.stxdw .r10 .r2 (frame 24), .mov32Imm .r2 10, .stxdw .r10 .r2 (frame 32)]

/-- Compare the full decimals word to the mint's single byte *before*
narrowing. The amount retains all 64 bits, including the top bit. -/
@[expose] def transferData : List SbpfInsn :=
  AgaveCursor.setError ++
  [.ldxdw .r1 .r10 (accountSlot 4), .ldxb .r1 .r1 (88+44), .ldxdw .r2 .r7 24,
   .xor64 .r2 .r1, .jeqImm .r2 0 1, .exit, .stxdw .r10 .r1 (frame (packet + 16)),
   .ldxdw .r2 .r7 16, .stxdw .r10 .r2 (frame (packet + 8)),
   .mov32Imm .r2 12, .mov32Imm .r3 56, .lsh64 .r2 .r3, .stxdw .r10 .r2 (frame packet)]

/-- Outer SolSignerSeeds points at the two seed descriptors. The C syscall
takes (instruction, account infos, info count, signer arrays, signer count). -/
@[expose] def invoke : List SbpfInsn :=
  address .r1 seeds ++
  [.stxdw .r10 .r1 (frame signers), .mov32Imm .r2 2, .stxdw .r10 .r2 (frame (signers + 8))] ++
  address .r1 0 ++ address .r2 infos ++ [.mov32Imm .r3 6] ++
  address .r4 signers ++ [.mov32Imm .r5 1, .callSyscall syscallInvokeSignedC, .jeqImm .r0 0 1, .exit]

/-- Compare all four limbs of the derived PDA to the supplied account. -/
@[expose] def pdaWord (i : Nat) : List SbpfInsn :=
  [.ldxdw .r2 .r10 (frame (8*i)), .ldxdw .r3 .r1 (UInt16.ofNat (8 + 8*i)),
   .xor64 .r2 .r3, .jeqImm .r2 0 1, .exit]

end TokenCpi

open TokenCpi in
/-- Validate the full bump (u64) before using its low byte. Both offsets are
relative to r7 at the instruction length word. Reject an on-curve result or
a different PDA before any state is initialized. -/
@[expose] def checkVaultPda (ixBumpOffset programIDOffset : UInt16) : List SbpfInsn :=
  AgaveCursor.setError ++
  [.ldxdw .r1 .r7 ixBumpOffset, .mov32Imm .r2 8, .rsh64 .r1 .r2, .jeqImm .r1 0 1, .exit] ++
  pdaSeeds .r7 ixBumpOffset ++ address .r1 seeds ++
  [.mov32Imm .r2 2, .mov64Reg .r3 .r7, .add64Imm .r3 programIDOffset.toUInt32] ++
  address .r4 0 ++
  [.mov32Imm .r5 0, .callSyscall syscallCreateProgramAddress, .mov64Reg .r1 .r0] ++
  AgaveCursor.setError ++
  [.jeqImm .r1 0 1, .exit, .ldxdw .r1 .r10 (accountSlot 2)] ++
  (List.range 4).flatMap pdaWord

open TokenCpi in
/-- Input r7 points at the instruction length, r8 at the vault state data.
No account bytes are written by this block. The token program updates the
source and destination on successful CPI. Only status zero falls through.
The caller may commit its new root and counters after this block. -/
@[expose] def transferCheckedCode : List SbpfInsn :=
  transferData ++ header ++ tables ++ pdaSeeds .r8 8 ++ invoke

end Aurora.Target.ChainPackage
end
