module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveRun

/-! Aligned loader ABI v1. Each distinct record has an 88-byte header, account
data, 10 KiB growth reservation, alignment to 8 bytes, and 8 bytes rent epoch.
The effective VM stride is the same for flat, segmented and direct mapping.
A duplicate marker consumes only eight bytes, so reject it before reading the
length. Keep r7 at the current header and save each full pointer in the frame. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Mounts.SvmMount Aurora.Target.SbpfV3

/-- The address of account i's header is saved at r10 − 8(i+1). -/
@[expose] def accountSlot (i : Nat) : UInt16 := UInt16.ofNat (65528 - 8*i)

namespace AgaveCursor

/-- Restrict each length to 24 bits before rounding. Agave accounts have a
10 MiB bound. Even 255 maximal 24-bit lengths cannot wrap the input region. -/
@[expose] def record (i : Nat) : List SbpfInsn :=
  [.ldxb .r1 .r7 0, .jeqImm .r1 255 1, .exit,
   .ldxdw .r1 .r7 80, .mov64Imm .r2 24, .rsh64 .r1 .r2, .jeqImm .r1 0 1, .exit,
   .stxdw .r10 .r7 (accountSlot i), .ldxdw .r1 .r7 80, .add64Imm .r1 7,
   .mov64Imm .r2 3, .rsh64 .r1 .r2, .lsh64 .r1 .r2, .add64 .r7 .r1, .add64Imm .r7 10336]

@[expose] def records (start count : Nat) : List SbpfInsn :=
  (List.range' start count).flatMap record

@[expose] def setError : List SbpfInsn :=
  [.mov64Imm .r0 4, .mov64Imm .r2 32, .lsh64 .r0 .r2]

@[expose] def prologue (n : Nat) : List SbpfInsn :=
  setError ++
  [.mov64Reg .r6 .r1, .ldxdw .r1 .r6 0, .jeqImm .r1 (UInt32.ofNat n) 1, .exit,
   .mov64Reg .r7 .r6, .add64Imm .r7 8]

end AgaveCursor

/-- Entrypoint prefix for n distinct accounts. On fallthrough r6 is the
original input address, r7 points at the u64 instruction length, and the top
n frame slots hold the full address of each account's duplicate marker.
A failed count, duplicate or oversized length returns InvalidAccountData. -/
@[expose] def agaveCursor (n : Nat) : List SbpfInsn :=
  if n ≤ 255 then AgaveCursor.prologue n ++ AgaveCursor.records 0 n
  else AgaveCursor.setError ++ [.exit]

end Aurora.Target.ChainPackage
end
