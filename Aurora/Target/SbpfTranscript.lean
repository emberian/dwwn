module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.ChainSponge
public import Aurora.Target.AgaveKeccakF
public import Aurora.Target.SbpfHash

/-! Scratch shared by the on-chain Solana shell. Stack depths 1..64 are
reserved for the surrounding account cursor. Depths 65..96 hold a digest,
97..184 hold the Merkle preimage and hash descriptor. The framed transcript
and resolved words are in separate intervals below them. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage

open Aurora.Prelude Aurora.Core.Syntax Aurora.Target.SbpfV3 Aurora.Mounts.SvmMount

namespace SbpfShell
open SbpfHash

/-- The chain profile, an alternate BLAKE3 profile, and the original
16-word CPU sponge are different protocols. Each compiles to its own code. -/
inductive Profile where
  | keccak256
  | blake3
  | core
  deriving Repr, DecidableEq

@[expose] def reject : List SbpfInsn := [.mov32Imm .r0 1, .exit]

@[expose] def requireEq (r : SbpfReg) (v : UInt32) : List SbpfInsn :=
  .jeqImm r v 2 :: reject

/-- Zero-extended halves retain bit 63 of a transcript word or root limb. -/
@[expose] def requireWord (v : UInt64) : List SbpfInsn :=
  emitLoadImm64 .r3 .r4 v ++ [.xor64 .r1 .r3] ++ requireEq .r1 0

/-- Payload words are relative to r7 at the instruction-length word. The
offset of an instruction within the entire ABI buffer never appears here. -/
@[expose] def loadPayload (dst : SbpfReg) (i : Nat) : List SbpfInsn :=
  [.mov64Reg dst .r7, .add64Imm dst (UInt32.ofNat (8 + 8*i)), .ldxdw dst dst 0]

@[expose] def writeWord (depth : Nat) (v : UInt64) : List SbpfInsn :=
  emitLoadImm64 .r1 .r2 v ++ [.stxdw .r10 .r1 (frame depth)]

@[expose] def writeWords (depth : Nat) (xs : List UInt64) : List SbpfInsn :=
  xs.zipIdx.flatMap fun (w,i) => writeWord (depth - 8*i) w

@[expose] def readDigest (i : Nat) : List SbpfInsn :=
  (List.range 4).flatMap fun j =>
    loadPayload .r1 (i+j) ++ [.stxdw .r10 .r1 (frame (96 - 8*j))]

@[expose] def callsKeccak : SbpfInsn → Bool
  | .callSyscall h => h == syscallKeccak256
  | _ => false

/-- The core sponge absorbs all complete 16-word blocks, XORs the tail and
the two padding marks, then permutes even when the last block is empty. -/
@[expose] def absorbBlock (depth pos n : Nat) : List SbpfInsn :=
  (List.range n).flatMap fun j =>
    [.ldxdw .r1 .r10 (frame (depth - 8 * (pos+j))), KeccakF.loadLane .r2 j,
     .xor64 .r2 .r1, KeccakF.storeLane j .r2]

@[expose] def coreSqueeze (depth len : Nat) : List SbpfInsn :=
  let full := len / 16
  let rem := len % 16
  [.mov32Imm .r1 0] ++ (List.range 25).map (fun j => KeccakF.storeLane j .r1) ++
  KeccakF.setup ++
  (List.range full).flatMap (fun i => absorbBlock depth (16*i) 16 ++ keccakFLoop) ++
  absorbBlock depth (16*full) rem ++
  [KeccakF.loadLane .r1 rem, .mov32Imm .r2 6, .xor64 .r1 .r2, KeccakF.storeLane rem .r1,
   KeccakF.loadLane .r1 15, .mov32Imm .r2 1, .mov32Imm .r3 63, .lsh64 .r2 .r3,
   .xor64 .r1 .r2, KeccakF.storeLane 15 .r1] ++
  keccakFLoop ++ (List.range 4).flatMap fun j =>
    [KeccakF.loadLane .r1 j, .stxdw .r10 .r1 (frame (96 - 8*j))]

@[expose] def challengeHeader (n cursor : Nat) : List UInt64 :=
  0x3130305346525541 :: (Aurora.Core.ABT.encodeNatLimbs cursor ++ Aurora.Core.ABT.encodeNatLimbs n)

theorem challengeHeader_frame (xs : List UInt64) (cursor : Nat) :
    challengeHeader xs.length cursor ++ xs = spongeFrame xs cursor := by
  rw [challengeHeader, spongeFrame, List.cons_append, List.append_assoc]

/-- Hash the framed transcript in its native order. Only the Keccak-256
profile agrees with DynShellOp's challengeDigest. BLAKE3 requires the
corresponding runtime feature, while core emits an in-program permutation. -/
@[expose] def hashTranscript (profile : Profile) (depth n cursor : Nat) :
    Option (List SbpfInsn) := do
  let head := challengeHeader n cursor
  guard (head.length ≤ 6)
  let base := depth + 8 * head.length
  let count := n + head.length
  let digest := match profile with
    | .keccak256 => hashStack .keccak256 base (8*count) 112 96 ++ requireEq .r0 0
    | .blake3 => hashStack .blake3 base (8*count) 112 96 ++ requireEq .r0 0
    | .core => coreSqueeze base count
  return writeWords base head ++ digest

@[expose] def pushLanes (depth n count : Nat) : List SbpfInsn :=
  (List.range count).flatMap fun j =>
    [.ldxdw .r1 .r10 (frame (96-8*j)), .stxdw .r10 .r1 (frame (depth - 8*(n+j)))]

/-- Full-word DynShellOp absorbs the tag *before* the hash and writes
back all four little-endian digest limbs. Later squeezes see all four. -/
@[expose] def squeeze (profile : Profile) (depth n cursor : Nat) (tag : UInt64) :
    Option (List SbpfInsn) := do
  let block ← hashTranscript profile depth (n+1) cursor
  return writeWord (depth - 8*n) tag ++ block ++ pushLanes depth (n+1) 4

/-- No native hash or software round writes to the top 64-byte cursor
reservation. The staging buffer starts below the entire Merkle scratch area. -/
theorem stream_layout (n cap header sources : Nat)
    (h : n ≤ cap) (hh : header ≤ 6) (fit : 36 + cap + sources ≤ 433) :
    let base := 240 + 8*cap + 8*header
    validStackCall base (8*(n+header)) 112 96 = true ∧
      240 ≤ base - 8*(n+header) ∧ base ≤ 8*(36 + cap) ∧
      8 * (36 + cap + sources) ≤ 4096 - 8*79 := by
  simp only [validStackCall, decide_eq_true_eq]
  refine ⟨⟨?_, ?_, by decide, by decide, trivial, by decide, by decide, .inl ?_⟩, ?_, ?_, ?_⟩ <;> omega

theorem edge_layout :
    validStackCall 3464 (8*403) 112 96 = true ∧
    240 ≤ 3464 - 8*403 ∧ 3464 ≤ 8*(36+397) ∧
    8*(36+397+0) ≤ 4096-8*79 :=
  stream_layout 397 397 6 0 (by decide) (by decide) (by decide)

end SbpfShell

end Aurora.Target.ChainPackage
end
