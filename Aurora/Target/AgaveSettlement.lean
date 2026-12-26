module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveVaultAbi
public import Aurora.Target.AgaveBonsai
public import Aurora.Target.AgaveLiveSlots

/-! A single entry point for creating and updating a Bonsai vault. Control
falls through to proof verification only after the account checks, commitment
reconstruction and compiled public input comparisons have succeeded. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Target.SbpfV3
open Aurora.Core.Syntax Aurora.Target.Receiver
namespace VaultAbi

/-- The initialization path requires a signing state account as well as its
owner. Later instructions authenticate all keys against the recorded ones. -/
@[expose] def firstWrite : Code := initVault ++ bonsaiCode false ++ finishInit

/-- The only authority for a token move is the 2-of-3 multisig. Choose the
PDA and the owner as CPI signers. The peer is checked against multisig data
and remains available to sign directly with the owner for recovery. -/
@[expose] def verifyAccountState : Code :=
  eqImm .r8 0 1 ++ keyTable false

/-- Verify that old commitment and claim equal the signed request. The tape
consists of seven computed or pinned words and seven untrusted packet words.
Each assertion uses the ordinary last-use slot allocator. -/
@[expose] def publicChecks : List (VOp UInt64) :=
  (List.range 7).flatMap fun i =>
    [.loadInput i, .loadInput (7+i), .subWires (3*i) (3*i+1), .assertZero (3*i+2)]

@[expose] def publicInputs : Code :=
  -- Use a separate scratch tape to avoid overlap with the header pointers.
  copyWords .r10 (65536-256) .r10 (65536-128) 4 ++
  copyWords .r10 (65536-224) .r8 claim 3 ++
  copyWords .r10 (65536-200) .r7 32 4 ++
  copyWords .r10 (65536-168) .r7 96 3 ++
  [.mov64Reg .r9 .r10, .add64Imm .r9 (UInt32.ofNat (2^32-256))]

@[expose] def counters : List Nat := [24,40]

@[expose] def counterGuard (n : Nat) : Code :=
  [.ldxdw .r1 .r8 (off n), .jneImm .r1 0xffffffff 1, .exit]

@[expose] def advanceCounter (n : Nat) : Code :=
  [.ldxdw .r1 .r8 (off n), .add64Imm .r1 1, .stxdw .r8 .r1 (off n)]

/-- Portion of the verifier preceding the slot-allocated equality checks.
Short dispatch arms avoid long conditional jumps over cryptographic
code. Only a correctly sized settlement can fall through. -/
@[expose] def before : Code :=
  prologue ++ dispatch .initialize firstWrite ++ verifyAccountState ++
  dispatch .upload upload ++ dispatch .pinClaim pinClaim ++
  eqImm .r7 8 VaultEntryOp.settle.tag ++ checkOp .settle ++
  [account .r4 0, .ldxdw .r1 .r4 80, .ldxdw .r2 .r8 (off mask),
   .jeqImm .r1 (UInt32.ofNat extendedSize) 2, .jeqImm .r2 15 3, .exit,
   .jeqImm .r2 127 1, .exit] ++ counters.flatMap counterGuard ++
  [.ldxdw .r1 .r7 16, .jneImm .r1 0 1, .exit,
   account .r4 3] ++ eqByte .r4 2 1 ++ [account .r4 5] ++ eqByte .r4 2 1 ++
  [account .r4 4, .ldxb .r1 .r4 132, .ldxdw .r2 .r7 24,
   .xor64 .r1 .r2, .jeqImm .r1 0 1, .exit] ++
  bonsaiCode false ++ AgaveCursor.setError ++
  sameWords .r8 root .r10 (65536-128) 4 ++ publicInputs

/-- Zero padding is part of the canonical final chunk. Check the high half
of the last partially occupied word separately. -/
@[expose] def stagedProof : Code :=
  [.mov64Reg .r1 .r0] ++ AgaveCursor.setError ++
  [.jeqImm .r1 1 1, .exit, .mov32Imm .r0 1, .ldxw .r1 .r8 (off (payload+1812)),
   .jeqImm .r1 0 1, .exit] ++
  ((List.range 29).flatMap fun i => eqImm .r8 (payload+1816+8*i) 0) ++
  [.add64Imm .r8 (UInt32.ofNat payload), .mov64Reg .r9 .r7, .add64Imm .r9 16]

/-- No account stores on the settlement path until after the successful
transfer. The commitment survives the CPI below the account-pointer table. -/
@[expose] def writeback : Code :=
  copyWords .r8 176 .r7 64 4 ++ counters.flatMap advanceCounter ++
  copyWords .r8 root .r10 (65536-128) 4 ++ setWord .r8 mask 0 ++ success

@[expose] def afterProof : Code :=
  [account .r8 0, .add64Imm .r8 88] ++ bonsaiCode true ++ transferCheckedCode ++ writeback

/-- Link the APRF block by fallthrough. Its only successful successor is
the token transfer. Failed verification exits with a nonzero program code. -/
@[expose] def link (verifier : Code) : Option ByteArray :=
  compileVaultElf .r9 32 14 publicChecks before (stagedProof ++ verifier ++ afterProof)

theorem link_loaded (verifier : Code) (elf : ByteArray) (built : link verifier = some elf) :
    ∃ body, compileVaultLiveBody .r9 32 14 publicChecks = some body ∧
      (before ++ body ++ (stagedProof ++ verifier ++ afterProof)).length ≤ 1400000 ∧
      (loadStrictSbpfV3 elf).map StrictSbpfImage.words =
        some ((before ++ body ++ (stagedProof ++ verifier ++ afterProof)).map encodeInsnWord) :=
  compileVaultElf_image built

theorem slotLayout :
    payload + chunks * chunk = stateSize ∧ payload + 1816 + 8*29 = stateSize ∧
    256 - 14*8 ≥ 128 ∧
    checkVProgWellScoped 14 publicChecks = true := by decide

theorem dispatch_fits :
    firstWrite.length < 32768 ∧ upload.length < 32768 ∧ pinClaim.length < 32768 := by
  rw [firstWrite, List.length_append, List.length_append, bonsaiCode_length]
  decide +kernel

end VaultAbi

end Aurora.Target.ChainPackage
end
