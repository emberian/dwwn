module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveAprofHash
public import Aurora.Target.AgaveAprofLayout
public import Aurora.Target.SbpfHash

/-!
# Witness-free APRF v1 transcript on the Solana VM

r8 points at the first of exactly 1812 proof bytes, r9 at the ten public
statement words followed by the three-word expected claim. The caller
checks both slice lengths before entering, so all fixed displacements here
are relative to already translated pointers. This block does not perform
any stores outside the first stack frame. Refusal returns custom error 1.

The APRF v1 transcript staging area consists of the two header words, statement,
root, compressed polynomial, seal, opening length, opening, contractions,
projections and four checksum words. The final four are compared to the
hash of the preceding 222. All multi-byte fields are little-endian.
-/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Target.SbpfV3

namespace Aprof

/-- Staging words 0..225 precede 34 working words 226..259. The multiplier
and Keccak scratch areas are disjoint from this range and from the caller. -/
@[expose] def slot (i : Nat) : UInt16 := UInt16.ofNat (65536 - 2592 + 8*i)

theorem slot_signed (i : Nat) (hi : i < 260) :
    (slot i).toNat = 65536 - 2592 + 8*i ∧ 33280 < (slot i).toNat ∧ (slot i).toNat + 8 ≤ 65536-512 := by
  rw [slot, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  omega

@[expose] def reject : List SbpfInsn := [.mov32Imm .r0 1, .exit]

@[expose] def cmpImm (reg : SbpfReg) (imm : UInt32) : List SbpfInsn :=
  .jeqImm reg imm 2 :: reject

@[expose] def compareWords (a b n : Nat) : List SbpfInsn :=
  (List.range n).flatMap fun j =>
    [.ldxdw .r1 .r10 (slot (a+j)), .ldxdw .r2 .r10 (slot (b+j)), .xor64 .r1 .r2] ++
    cmpImm .r1 0

@[expose] def checkBytes (off : Nat) (bs : List UInt8) : List SbpfInsn :=
  bs.zipIdx.flatMap fun (v,i) =>
    .ldxb .r1 .r8 (UInt16.ofNat (off+i)) :: cmpImm .r1 v.toUInt32

@[expose] def unpack (off dst count : Nat) : List SbpfInsn :=
  (List.range count).flatMap fun i =>
    [.ldxdw .r1 .r8 (UInt16.ofNat (off + 8*i)), .stxdw .r10 .r1 (slot (dst+i))]

@[expose] def setConstant (dst : Nat) (v : UInt32) : List SbpfInsn :=
  [.mov32Imm .r1 v, .stxdw .r10 .r1 (slot dst)]

@[expose] def parse : List SbpfInsn :=
  checkBytes 0 [65,80,82,70,1,1,2,0,0xd1,1] ++
  setConstant 0 0xd1 ++ setConstant 1 1 ++ setConstant 31 136 ++
  directory.flatMap fun (off,tag,dst,count) =>
    checkBytes off [tag, UInt8.ofNat (8*count), UInt8.ofNat (8*count/256)] ++
    unpack (off+3) dst count

/-- The expected claim comes from the separate public statement. Changing
the received polynomial alone cannot change the public endpoint. -/
@[expose] def checkClaim : List SbpfInsn :=
  (List.range 3).flatMap fun i =>
    [.ldxdw .r1 .r9 (UInt16.ofNat (80 + 8*i)), .ldxdw .r2 .r10 (slot (10+i)),
     .xor64 .r1 .r2] ++ cmpImm .r1 0

@[expose] def statement (withClaim : Bool) : List (List SbpfInsn) :=
  [emitLoadImm64 .r1 .r2 0x41555244594e5354, emitLoadImm64 .r1 .r2 0x424f4e534149,
    [.mov32Imm .r1 10]] ++
  (List.range 10).map (fun i => [.ldxdw .r1 .r9 (UInt16.ofNat (8*i))]) ++
  if withClaim then stackWords (slot 10) 3 else List.replicate 3 [.mov32Imm .r1 0]

/-- Reuse one machine block for the thirteen complete rate blocks of the
222-word checksum. The cursor starts at the first staged word. It advances
only by 136, with a stop at the start of the final singleton word. -/
@[expose] def checksum : List SbpfInsn :=
  let cursor := keccakFStack 79
  let step : List SbpfInsn :=
    [.ldxdw .r3 .r10 cursor, .mov64Reg .r4 .r3, .add64Imm .r4 136,
     .stxdw .r10 .r4 cursor, .add64 .r3 .r10] ++
    (List.range 17).flatMap (fun i =>
      absorb i [.ldxdw .r1 .r3 (slot i)]) ++ keccakFLoop ++ [.ldxdw .r3 .r10 cursor]
  let clear := (.mov32Imm .r1 0 : SbpfInsn) :: (List.range 25).map fun i =>
    SbpfInsn.stxdw .r10 .r1 (keccakFStack i)
  clear ++ KeccakF.setup ++ [.mov32Imm .r3 0, .stxdw .r10 .r3 cursor] ++
  step ++ [.jneImm .r3 (13*136) (UInt16.ofNat (65536 - (step.length+1)))] ++
  absorb 0 (stackWord (slot 221)) ++ absorb 1 [.mov32Imm .r1 0x100] ++
  absorb 16 (emitLoadImm64 .r1 .r2 0x8000000000000000) ++
  absorb 17 [.mov32Imm .r1 0x100] ++ keccakFLoop ++ saveWords (slot 238) (keccakFStack 0) 4

theorem checksum_schedule (block lane : Nat) (hb : block < 13) (hi : lane < 17) :
    (slot lane).toNat + block * 136 = (slot (17*block + lane)).toNat ∧
    (slot (17*block + lane)).toNat < (slot 221).toNat := by
  have h := (slot_signed lane (by omega)).1
  have i := (slot_signed (17*block + lane) (by omega)).1
  have j := (slot_signed 221 (by decide)).1
  omega

/-- The rate 17 leaf and the rate 17 squeeze have different final rate
and capacity tags. One public statement digest includes the claim. The
public affine endpoint is derived from the same statement with claim zero. -/
@[expose] def traceHash (words : List (List SbpfInsn)) (dst : Nat) : List SbpfInsn :=
  fragHash 17 0x100 true words (slot dst) 4

@[expose] def squeeze (words : List (List SbpfInsn)) (dst : Nat) : List SbpfInsn :=
  fragHash 17 6 false words (slot dst) 3

@[expose] def transcript : List SbpfInsn :=
  checkClaim ++
  traceHash (statement true) 238 ++ compareWords 238 2 4 ++
  checksum ++ compareWords 238 222 4 ++
  traceHash (statement false) 226 ++
  squeeze (stackWords (slot 2) 8) 229 ++
  squeeze (stackWords (slot 2) 20) 232 ++
  squeeze (stackWords (slot 2) 20 ++ stackWords (slot 25) 3) 235

@[expose] def checkPair : List SbpfInsn :=
  [.ldxdw .r1 .r10 (slot 229), .mov32Imm .r2 7, .and64 .r1 .r2, .add64 .r1 .r1,
   .mov64Reg .r2 .r1, .add64Imm .r2 1, .stxdw .r10 .r2 (slot 256),
   .ldxdw .r2 .r10 (slot 32), .xor64 .r1 .r2] ++ cmpImm .r1 0

/-- The first hash joins the adjacent opened rows. Each subsequent hash
orders the next sibling according to the corresponding bit of the queried
pair number. Keccak-256 covers left, right and the node-domain byte. -/
@[expose] def join (left right : Nat) : List SbpfInsn :=
  SbpfHash.compress256 .r10 (2^32 - 2592 + 8*left)
    .r10 (2^32 - 2592 + 8*right) 4096 (2592 - 8*238)

@[expose] def sibling (i : Nat) : List SbpfInsn :=
  let aux := 129 + 4*i
  let first := join aux 238
  let second := join 238 aux
  [.ldxdw .r1 .r10 (slot 32), .mov32Imm .r2 (UInt32.ofNat (2^(i+1))),
   .and64 .r1 .r2, .jeqImm .r1 0 (UInt16.ofNat (first.length+1))] ++
  first ++ [.jeqImm .r0 0 (UInt16.ofNat second.length)] ++ second

@[expose] def authenticate : List SbpfInsn :=
  let projections := stackWords (slot 174) 48
  checkPair ++
  traceHash (stackWords (slot 33) 48 ++ projections) 238 ++
  traceHash (stackWords (slot 81) 48 ++ projections) 242 ++
  join 238 242 ++ (List.range 3).flatMap sibling ++ compareWords 238 6 4

end Aprof

end Aurora.Target.ChainPackage
end
