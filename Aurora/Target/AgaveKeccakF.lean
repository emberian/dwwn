module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.SbpfV3Core
public import Aurora.Target.KeccakSchedule

/-!
# Keccak-f[1600] for the framed transcript

The APRF duplex sets a capacity tag, and the 384-bit tree uses a 13-word
rate. Neither step can be implemented by substituting a plain Keccak-256
digest. This block takes and returns the full 25 lanes in place. It falls
through after exactly 24 rounds and uses only r0..r5 and stack words 0..78.
The caller owns padding, absorption and squeeze extraction.
-/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Prelude Aurora.Target.SbpfV3

/-- Byte displacement of a little-endian lane from the current r10. -/
@[expose] def keccakFStack (i : Nat) : UInt16 := UInt16.ofNat (61440 + 8*i)

namespace KeccakF

open KeccakSchedule

/- Stack slots 0..24 store A, 25..29 the five parity words, 30..54 B
and 55..78 the iota constants. Keeping A and B separate lets every chi
instruction see all three original inputs. -/

@[expose] def loadLane (d : SbpfReg) (i : Nat) : SbpfInsn := .ldxdw d .r10 (keccakFStack i)
@[expose] def storeLane (i : Nat) (s : SbpfReg) : SbpfInsn := .stxdw .r10 s (keccakFStack i)

/-- Each constant occupies the low 32 bits and possibly bit 63. MOV32
zero-extends even the constants with bit 31 set. -/
@[expose] def setup : List SbpfInsn :=
  [.mov32Imm .r3 1, .mov32Imm .r2 63, .lsh64 .r3 .r2] ++
  roundConstants.zipIdx.flatMap fun (c,i) =>
    [.mov32Imm .r0 c.toUInt32] ++
    (if c >>> 63 == 0 then [] else [.xor64 .r0 .r3]) ++
    [storeLane (55+i) .r0]

@[expose] def rotate (n : UInt32) : List SbpfInsn :=
  if n == 0 then [] else
    [.mov64Reg .r1 .r0, .mov32Imm .r2 n, .lsh64 .r0 .r2, .mov32Imm .r2 (64-n),
     .rsh64 .r1 .r2, .xor64 .r0 .r1]

@[expose] def parity (x : Nat) : List SbpfInsn :=
  [loadLane .r0 x, loadLane .r1 (x+5), .xor64 .r0 .r1, loadLane .r1 (x+10), .xor64 .r0 .r1,
   loadLane .r1 (x+15), .xor64 .r0 .r1, loadLane .r1 (x+20), .xor64 .r0 .r1, storeLane (25+x) .r0]

/-- Fuse theta's column correction with rho and pi. Hold the column
correction in r4 for all five source rows. -/
@[expose] def scatter (x : Nat) : List SbpfInsn :=
  [loadLane .r0 (25+(x+1)%5)] ++ rotate 1 ++
  [loadLane .r4 (25+(x+4)%5), .xor64 .r4 .r0] ++
  rhoPiSchedule.zipIdx.flatMap fun ((src,shift),dst) =>
    if src % 5 = x then
      [loadLane .r0 src, .xor64 .r0 .r4] ++ rotate shift.toUInt32 ++ [storeLane (30+dst) .r0]
    else []

@[expose] def chi (i : Nat) : List SbpfInsn :=
  let row := 30 + 5 * (i / 5)
  [loadLane .r1 (row+(i+1)%5), loadLane .r2 (row+(i+2)%5),
   .xor64 .r1 .r4, .and64 .r1 .r2, loadLane .r0 (30+i), .xor64 .r0 .r1, storeLane i .r0]

/-- The cursor in r5 is the byte index in the table. -/
@[expose] def roundBody : List SbpfInsn :=
  (List.range 5).flatMap parity ++ (List.range 5).flatMap scatter ++
  [.mov64Imm .r4 0xffffffff] ++ (List.range 25).flatMap chi ++
  [.mov64Reg .r1 .r10, .add64 .r1 .r5, .ldxdw .r1 .r1 (keccakFStack 55),
   loadLane .r0 0, .xor64 .r0 .r1, storeLane 0 .r0, .add64Imm .r5 8]

end KeccakF

/-- Re-enter on the next absorb block if the caller has preserved the
round constants at indices 55 through 78. -/
@[expose] def keccakFLoop : List SbpfInsn :=
  .mov32Imm .r5 0 :: (KeccakF.roundBody ++
    [.jneImm .r5 192 (UInt16.ofNat (65536 - (KeccakF.roundBody.length + 1)))])

@[expose] def keccakFCode : List SbpfInsn := KeccakF.setup ++ keccakFLoop

/-- The loop has exactly one conditional branch and no data-dependent paths. -/
@[expose] def keccakFCu : Nat :=
  KeccakF.setup.length + 1 + 24 * (KeccakF.roundBody.length + 1)

end Aurora.Target.ChainPackage
end
