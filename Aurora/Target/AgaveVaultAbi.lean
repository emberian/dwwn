module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveTokenCpi

/-! Aligned Agave account and instruction checks for the Bonsai vault.
Loader records are addressed through the cursor's frame table. r7 points at
the length of the instruction. r8 points at the first vault data byte.
The account program, token mint, custody keys and destination are all pinned. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Target.SbpfV3

inductive VaultEntryOp where
  | initialize | settle | upload | pinClaim
  deriving DecidableEq, Repr

namespace VaultEntryOp

@[expose] def tag : VaultEntryOp → UInt32
  | .initialize => 0
  | .settle => 1
  | .upload => 2
  | .pinClaim => 3

@[expose] def bytes : VaultEntryOp → Nat
  | .initialize => 144
  | .settle => 112
  | .upload => 528
  | .pinClaim => 32

end VaultEntryOp

namespace VaultAbi

abbrev Code := List SbpfInsn
abbrev stateSize : Nat := 2560
abbrev extendedSize : Nat := 4096
abbrev payload : Nat := 512
abbrev chunk : Nat := 512
abbrev chunks : Nat := 4
abbrev mask : Nat := 424
abbrev claim : Nat := 400
abbrev root : Nat := 240

/-- Convert small, record-relative byte displacements. All cross-account
addresses are full pointers recovered from saved slots. -/
abbrev off (n : Nat) := UInt16.ofNat n
abbrev fp (depth : Nat) := off (65536 - depth)

@[expose] def account (dst : SbpfReg) (i : Nat) : SbpfInsn :=
  .ldxdw dst .r10 (accountSlot i)

@[expose] def eqImm (src : SbpfReg) (atByte : Nat) (value : UInt32) : Code :=
  [.ldxdw .r1 src (off atByte), .jeqImm .r1 value 1, .exit]

@[expose] def eqByte (src : SbpfReg) (atByte : Nat) (value : UInt32) : Code :=
  [.ldxb .r1 src (off atByte), .jeqImm .r1 value 1, .exit]

@[expose] def copyWords (dst : SbpfReg) (d : Nat) (src : SbpfReg) (s n : Nat) : Code :=
  (List.range n).flatMap fun i =>
    [.ldxdw .r1 src (off (s + i*8)), .stxdw dst .r1 (off (d + i*8))]

@[expose] def sameWords (a : SbpfReg) (x : Nat) (b : SbpfReg) (y n : Nat) : Code :=
  (List.range n).flatMap fun i =>
    [.ldxdw .r1 a (off (x + i*8)), .ldxdw .r2 b (off (y + i*8)),
     .xor64 .r1 .r2, .jeqImm .r1 0 1, .exit]

/-- Stop at the first different limb. A full match falls into the error exit. -/
@[expose] def distinctKeys (a : SbpfReg) (x : Nat) (b : SbpfReg) (y : Nat) : Code :=
  ((List.range 4).flatMap fun i =>
    [.ldxdw .r1 a (off (x+8*i)), .ldxdw .r2 b (off (y+8*i)),
     .jneReg .r1 .r2 (off (1 + 3*(3-i)))]) ++ [.exit]

@[expose] def setWord (dst : SbpfReg) (n : Nat) (v : UInt32) : Code :=
  [.mov32Imm .r1 v, .stxdw dst .r1 (off n)]

@[expose] def success : Code := [.mov32Imm .r0 0, .exit]

@[expose] def requireSignature (i : Nat) : Code :=
  [.mov32Imm .r0 8, .mov32Imm .r2 32, .lsh64 .r0 .r2, account .r4 i] ++
  eqByte .r4 1 1 ++ AgaveCursor.setError

/-- The token program key from SPL Token-2022, little-endian limbs. -/
@[expose] def token2022 : List UInt64 :=
  [16037166466943343878, 15766377600162546200, 2814109315776649910, 18197816669093084670]

@[expose] def tokenAccount (i len : Nat) : Code :=
  [account .r4 i] ++ eqImm .r4 80 (UInt32.ofNat len) ++ sameWords .r4 40 .r5 8 4

/-- The SPL multisig stores m, n, initialized and then 3 unaligned keys.
Account data starts at header + 88. The signed owner is distinct from the
PDA and from the recovery party. The latter can recover with the owner
using the token program independently of this entry point. -/
@[expose] def tokenPolicy : Code :=
  [account .r5 7] ++ eqByte .r5 3 1 ++
  (token2022.zipIdx.flatMap fun (w,i) =>
    emitLoadImm64 .r1 .r2 w ++ [.ldxdw .r2 .r5 (off (8 + i*8)), .xor64 .r1 .r2,
      .jeqImm .r1 0 1, .exit]) ++
  tokenAccount 3 165 ++ tokenAccount 4 82 ++ tokenAccount 5 165 ++ tokenAccount 6 355 ++
  eqByte .r4 88 2 ++ eqByte .r4 89 3 ++ eqByte .r4 90 1 ++
  distinctKeys .r4 91 .r4 123 ++ distinctKeys .r4 91 .r4 155 ++ distinctKeys .r4 123 .r4 155 ++
  [account .r5 2] ++ sameWords .r4 91 .r5 8 4 ++
  [account .r5 1] ++ sameWords .r4 123 .r5 8 4 ++
  [account .r5 3] ++ sameWords .r4 8 .r5 120 4 ++ eqByte .r5 196 1 ++
  [account .r5 5] ++ sameWords .r4 155 .r5 120 4 ++ eqByte .r5 196 1 ++
  [account .r4 4] ++ sameWords .r4 8 .r5 88 4 ++ eqByte .r4 133 1 ++
  [account .r5 3] ++ sameWords .r4 8 .r5 88 4

@[expose] def pinnedKeys : List (Nat × Nat) :=
  [(1,80), (2,48), (3,272), (4,304), (5,336), (6,368)]

@[expose] def keyTable (writing : Bool) : Code :=
  let keys := pinnedKeys ++ [(6,112)]
  keys.flatMap fun (i,d) =>
    let src := if d = 112 then 155 else 8
    [account .r4 i] ++
    if writing then copyWords .r8 d .r4 src 4 else sameWords .r8 d .r4 src 4

/-- No read through r7 beyond its length word before a minimum size check.
A short IX still has the 32-byte program ID following it in the loader. -/
@[expose] def headerCode : Code :=
  [account .r4 0] ++ eqByte .r4 2 1 ++ eqByte .r4 3 0 ++
  [.ldxdw .r1 .r4 80, .jeqImm .r1 (UInt32.ofNat stateSize) 2,
   .jeqImm .r1 (UInt32.ofNat extendedSize) 1, .exit] ++
  [.mov64Reg .r8 .r4, .add64Imm .r8 88, .ldxdw .r1 .r7 0, .mov32Imm .r2 3,
   .rsh64 .r1 .r2, .jneImm .r1 0 1, .exit]

@[expose] def prologue : Code :=
  agaveCursor 8 ++ headerCode ++ requireSignature 1 ++ tokenPolicy

@[expose] def checkOp (op : VaultEntryOp) : Code :=
  eqImm .r7 0 (UInt32.ofNat op.bytes) ++ [account .r4 0] ++
  sameWords .r4 40 .r7 (8+op.bytes) 4

/-- A dispatch arm contains its own EXIT. The verifier is deliberately in
the final arm so that no branch needs to span a large proof verifier. -/
@[expose] def dispatch (op : VaultEntryOp) (arm : Code) : Code :=
  [.ldxdw .r1 .r7 8, .jneImm .r1 op.tag (off arm.length)] ++ arm

@[expose] def skipExtended (extended : Code) : Code :=
  [account .r4 0, .ldxdw .r1 .r4 80, .jeqImm .r1 (UInt32.ofNat stateSize) (off extended.length)] ++
    extended

@[expose] def clearTail : Code :=
  (List.range ((extendedSize-stateSize)/8)).flatMap fun i => eqImm .r8 (stateSize+8*i) 0

/-- A newly created state must supply both signatures and zeroed bytes.
The data account is a signing keypair. The separate token authority PDA
is validated with the state key, bump and the active program id. -/
@[expose] def initVault : Code :=
  checkOp .initialize ++ requireSignature 0 ++
  ((List.range (stateSize / 8)).flatMap fun i => eqImm .r8 (8*i) 0) ++
  skipExtended clearTail ++ checkVaultPda 16 152 ++ keyTable true ++
  copyWords .r8 8 .r7 16 2 ++ copyWords .r8 144 .r7 32 12 ++
  copyWords .r8 claim .r7 128 3

/-- Set the initialization marker only after computing the committed root. -/
@[expose] def finishInit : Code :=
  copyWords .r8 root .r10 (65536 - 128) 4 ++ setWord .r8 0 1 ++ success

@[expose] def pinClaim : Code :=
  checkOp .pinClaim ++ requireSignature 0 ++ copyWords .r8 claim .r7 16 3 ++
    setWord .r8 mask 0 ++ success

/-- Load one 512-byte fragment. Slots 4, 5 and 6 are reserved for the
extended account. The full-width index is checked before arithmetic. Set the corresponding bit idempotently. -/
@[expose] def upload : Code :=
  checkOp .upload ++
  [.ldxdw .r4 .r7 16, .mov64Reg .r1 .r4, .mov32Imm .r2 2, .rsh64 .r1 .r2,
   .jeqImm .r1 0 7, account .r5 0, .ldxdw .r1 .r5 80,
   .jneImm .r1 (UInt32.ofNat extendedSize) 3, .jeqImm .r4 4 3, .jeqImm .r4 5 2, .jeqImm .r4 6 1, .exit,
   .mov32Imm .r1 1, .lsh64 .r1 .r4,
   .ldxdw .r2 .r8 (off mask), .mov64Reg .r3 .r2, .and64 .r3 .r1,
   .xor64 .r2 .r1, .xor64 .r2 .r3, .stxdw .r8 .r2 (off mask),
   .mov32Imm .r2 9, .lsh64 .r4 .r2, .add64 .r4 .r8] ++
  copyWords .r4 payload .r7 24 (chunk/8) ++ success

end VaultAbi

end Aurora.Target.ChainPackage
end
