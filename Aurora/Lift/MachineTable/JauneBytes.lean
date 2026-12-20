module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.KeccakBytes

public section

namespace Aurora.Lift

/-- EVM word memory is big-endian and the stack supplies a byte offset.
A slice can begin and end inside different words. -/
@[expose] def jauneSlice (mem : Nat → BitVec 256) (off len : Nat) : ByteArray :=
  ⟨((List.range len).map fun i =>
    let a := off + i
    UInt8.ofNat ((mem (a / 32)).toNat >>> (8 * (31 - a % 32)))).toArray⟩

/-- Keccak serializes its lanes little-endian. The EVM reads the resulting
32 bytes big-endian, with digest byte zero at the most significant end. -/
@[expose] def jauneDigest (mem : Nat → BitVec 256) (off len : Nat) : BitVec 256 :=
  let h := Aurora.Exec.KeccakDuplexMerkle.keccak256Bytes (jauneSlice mem off len)
  let bytes := Aurora.Exec.KeccakDuplexMerkle.hash256ToBytes h
  BitVec.ofNat 256 (bytes.data.foldl (fun acc b => acc * 256 + b.toNat) 0)

/-- Byte 31 begins the string abc. The 0xff sentinel catches reads past its end. -/
@[expose] def jauneFixtureMem (i : Nat) : BitVec 256 :=
  if i = 0 then 0x61 else 0x6263ff <<< 232

open Aurora.Prelude
open Aurora.Exec.KeccakDuplexMerkle

/- Evaluate one 136-byte sponge block at a time. The first input and all
25 output lanes are checked below, keeping the second permutation shallow. -/
private def firstBlock : KState :=
  ⟨0x00000000ff636261, 0, 0, 0, 0x00000000ff636200,
   0, 0, 0, 0x00000000ff636200, 0,
   0, 0, 0x00000000ff636200, 0, 0,
   0, 0x00000000ff636200, 0, 0, 0,
   0, 0, 0, 0, 0⟩

private def firstOut : KState :=
  ⟨0xa7a10dfb13e60334, 0x798e1e13f22eb7e1, 0x5e68f1fbfe1e1485, 0xea4c19b5bae79ddf, 0xfd040447fba6f0d6,
   0x506a9f0087f2129f, 0x6254e4709c681dd0, 0xb2b028e0a6a73c11, 0xfe5c6fbfd4c779c0, 0x244f007ef4e2d134,
   0x5d48bbf6d29ac46c, 0x34008ee7a7eade13, 0xe279f05f3319e181, 0x95f739506024ad0c, 0xd180d1f7a83c4f7c,
   0x8a33c8d4fb0f42ba, 0x7f5918aab3698056, 0x335a495470ebf89b, 0xe08fde89bec1b434, 0x8e2c19175c817825,
   0xd6809689972cd0ea, 0x41fa3f33bd1302ed, 0x9524e9bdeee9f32b, 0x3ad14a82c7e18b31, 0xe40c6df4baf74200⟩

attribute [local cbv_opaque] keccakF1600

private theorem firstBlock_eq :
    absorbFullBlocksLoop (jauneSlice jauneFixtureMem 31 137) 0 zeroKState =
      (keccakF1600 firstBlock, 136) := by
  cbv

private theorem firstPerm :
    keccakF1600 firstBlock = firstOut := by rfl

/- The sole remaining byte is zero, so pad 0x01 occupies byte one. -/
private def lastBlock : KState :=
  { firstOut with
    a00 := firstOut.a00 ^^^ 0x100
    a16 := firstOut.a16 ^^^ 0x8000000000000000 }

private def squeeze (s : KState) : Hash256 := ⟨s.a00, s.a01, s.a02, s.a03⟩

private theorem finalPerm :
    squeeze (keccakF1600 lastBlock) =
      ⟨0x899bd9feb3d9211d, 0xaad7d686790a49d7, 0x978a68c6b8308e60, 0x1229cf7f5f35546f⟩ := by rfl

private theorem absorbTwoBlocks :
    keccak256Bytes (jauneSlice jauneFixtureMem 31 137) =
      squeeze (keccakF1600 lastBlock) := by
  unfold keccak256Bytes keccakSponge256Bytes
  rw [firstBlock_eq, firstPerm]
  cbv

private theorem emptySponge :
    keccak256Bytes (jauneSlice jauneFixtureMem 31 0) =
      ⟨0x3c23f7860146d2c5, 0xc003c7dcb27d7e92, 0x3b2782ca53b600e5, 0x70a4855d04d8fa7b⟩ := by
  unfold keccak256Bytes keccakSponge256Bytes
  rw [absorbFullBlocksLoop, dite_eq_right (by decide)]
  dsimp only
  rw [absorbTailBytesLoop, dite_eq_right (by decide)]
  rfl

private theorem abcSponge :
    keccak256Bytes (jauneSlice jauneFixtureMem 31 3) =
      ⟨0x4fa945ea7a65034e, 0x67d6c826a87bd4c7, 0x36a0643ae3e6d1c0, 0x456c2da18ff544ec⟩ := by
  unfold keccak256Bytes keccakSponge256Bytes
  rw [absorbFullBlocksLoop, dite_eq_right (by decide)]
  dsimp only
  iterate 3 rw [absorbTailBytesLoop, dite_eq_left (by decide)]
  rw [absorbTailBytesLoop, dite_eq_right (by decide)]
  rfl

theorem jauneDigest_abc :
    jauneDigest jauneFixtureMem 31 3 =
    0x4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45#256 := by
  unfold jauneDigest
  rw [abcSponge]
  rfl

theorem jauneDigest_empty :
    jauneDigest jauneFixtureMem 31 0 =
    0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470#256 := by
  unfold jauneDigest
  rw [emptySponge]
  rfl

theorem jauneDigest_twoBlocks :
    jauneDigest jauneFixtureMem 31 137 =
    0x1d21d9b3fed99b89d7490a7986d6d7aa608e30b8c6688a976f54355f7fcf2912#256 := by
  unfold jauneDigest
  rw [absorbTwoBlocks, finalPerm]
  rfl

end Aurora.Lift
