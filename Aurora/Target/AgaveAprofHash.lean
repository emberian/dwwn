module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveKeccakF

/-! Fixed-shape framed hashes for the APRF receiver. Each input fragment
leaves one UInt64 in r1. Absorption here follows the executable duplex, where
a final permutation includes a domain tag in the first capacity lane. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Target.SbpfV3

namespace Aprof

@[expose] def stackWord (o : UInt16) : List SbpfInsn := [.ldxdw .r1 .r10 o]

@[expose] def stackWords (o : UInt16) (n : Nat) : List (List SbpfInsn) :=
  (List.range n).map fun i => stackWord (o + UInt16.ofNat (8*i))

@[expose] def saveWords (dst src : UInt16) (n : Nat) : List SbpfInsn :=
  (List.range n).flatMap fun i =>
    let off := UInt16.ofNat (8*i)
    [.ldxdw .r1 .r10 (src+off), .stxdw .r10 .r1 (dst+off)]

@[expose] def absorb (lane : Nat) (word : List SbpfInsn) : List SbpfInsn :=
  word ++ [.ldxdw .r2 .r10 (keccakFStack lane), .xor64 .r1 .r2,
           .stxdw .r10 .r1 (keccakFStack lane)]

/-- Set tailBit for leaf hashes. For challenge derivation the squeeze
tag is the only marker. A whole number of blocks still needs its final
empty padded block. The supported public rate/width pairs are 17/3 for
challenges, 17/4 for 256-bit leaves, and 13/6 for 384-bit leaves. -/
@[expose] def fragHash (rate : Nat) (pad : UInt64) (tailBit : Bool)
    (words : List (List SbpfInsn)) (dst : UInt16) (outWords : Nat) : List SbpfInsn :=
  let clear := (.mov32Imm .r1 0 : SbpfInsn) :: (List.range 25).map fun i =>
    SbpfInsn.stxdw .r10 .r1 (keccakFStack i)
  let full := words.zipIdx.flatMap fun (w,i) =>
    absorb (i % rate) w ++ if (i+1) % rate == 0 then keccakFCode else []
  let tag := emitLoadImm64 .r1 .r2 pad
  let last := if tailBit then absorb (rate-1) (emitLoadImm64 .r1 .r2 0x8000000000000000) else []
  clear ++ full ++ absorb (words.length % rate) tag ++ last ++ absorb rate tag ++
    keccakFCode ++ saveWords dst (keccakFStack 0) outWords

/-- Internal 384-bit nodes use the 96 child bytes, then standard Keccak
padding in lane 12. Their first capacity lane is zero. -/
@[expose] def join384 (dst left right : UInt16) : List SbpfInsn :=
  saveWords (keccakFStack 0) left 6 ++
  saveWords (keccakFStack 6) right 6 ++
  emitLoadImm64 .r1 .r2 0x8000000000000001 ++
  [.stxdw .r10 .r1 (keccakFStack 12), .mov32Imm .r1 0] ++
  ((List.range 12).map fun i => .stxdw .r10 .r1 (keccakFStack (13+i))) ++
  keccakFCode ++ saveWords dst (keccakFStack 0) 6

theorem saveWords_length (dst src : UInt16) (n : Nat) :
    (saveWords dst src n).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [saveWords, List.range_succ, List.flatMap_append, List.length_append]
    rw [saveWords] at ih
    simp only [ih, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons,
      List.length_nil]
    omega

end Aprof

end Aurora.Target.ChainPackage
end
