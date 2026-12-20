module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prelude.Basic

/-! The byte sponge shared by the EVM and the duplex/Merkle implementation.
Keep the public namespace stable and let frame interpreters depend only on the
permutation and byte encoding. -/

set_option autoImplicit false
set_option maxRecDepth 4096

public section

namespace Aurora.Exec.KeccakDuplexMerkle

open Aurora.Prelude

/-! ## 1. Unboxed 25-Lane `KState` & 24-Round FIPS-202 `keccakF1600` -/

export Aurora.Prelude
  (KState zeroKState rotl64 thetaS rhoPiS chiS iotaS roundS keccakF1600 xorRateLaneK)

/-- Read a byte from `ByteArray` safely (default `0`). -/
@[inline, expose] def byteGetD (bs : ByteArray) (i : Nat) : UInt8 :=
  if h : i < bs.size then bs[i] else 0

/-- Read a little-endian `UInt64` from `bs` at byte offset `off`. -/
@[inline, expose] def getU64LE (bs : ByteArray) (off : Nat) : UInt64 :=
  (byteGetD bs off).toUInt64 |||
  ((byteGetD bs (off + 1)).toUInt64 <<< 8) |||
  ((byteGetD bs (off + 2)).toUInt64 <<< 16) |||
  ((byteGetD bs (off + 3)).toUInt64 <<< 24) |||
  ((byteGetD bs (off + 4)).toUInt64 <<< 32) |||
  ((byteGetD bs (off + 5)).toUInt64 <<< 40) |||
  ((byteGetD bs (off + 6)).toUInt64 <<< 48) |||
  ((byteGetD bs (off + 7)).toUInt64 <<< 56)

/-- Absorb one full 136-byte (17-lane) block from `bs` at `off` into `KState` and permute. -/
@[inline, expose] def absorbFullBlock136 (s : KState) (bs : ByteArray) (off : Nat) : KState :=
  keccakF1600
    { s with
      a00 := s.a00 ^^^ getU64LE bs off
      a01 := s.a01 ^^^ getU64LE bs (off + 8)
      a02 := s.a02 ^^^ getU64LE bs (off + 16)
      a03 := s.a03 ^^^ getU64LE bs (off + 24)
      a04 := s.a04 ^^^ getU64LE bs (off + 32)
      a05 := s.a05 ^^^ getU64LE bs (off + 40)
      a06 := s.a06 ^^^ getU64LE bs (off + 48)
      a07 := s.a07 ^^^ getU64LE bs (off + 56)
      a08 := s.a08 ^^^ getU64LE bs (off + 64)
      a09 := s.a09 ^^^ getU64LE bs (off + 72)
      a10 := s.a10 ^^^ getU64LE bs (off + 80)
      a11 := s.a11 ^^^ getU64LE bs (off + 88)
      a12 := s.a12 ^^^ getU64LE bs (off + 96)
      a13 := s.a13 ^^^ getU64LE bs (off + 104)
      a14 := s.a14 ^^^ getU64LE bs (off + 112)
      a15 := s.a15 ^^^ getU64LE bs (off + 120)
      a16 := s.a16 ^^^ getU64LE bs (off + 128) }

@[expose] def absorbFullBlocksLoop (bs : ByteArray) (off : Nat) (s : KState) : KState × Nat :=
  if _ : off + 136 ≤ bs.size then
    absorbFullBlocksLoop bs (off + 136) (absorbFullBlock136 s bs off)
  else
    (s, off)
termination_by bs.size - off

@[expose] def absorbTailBytesLoop (bs : ByteArray) (base i rem : Nat) (s : KState) : KState :=
  if _ : i < rem then
    let b := (byteGetD bs (base + i)).toUInt64
    let shift := UInt64.ofNat ((i % 8) * 8)
    absorbTailBytesLoop bs base (i + 1) rem (xorRateLaneK s (i / 8) (b <<< shift))
  else
    s
termination_by rem - i

/-- Rate-136 (1088-bit) Keccak sponge producing a 256-bit `Hash256` with domain pad byte `padByte`
(`0x01` for Keccak-256, `0x06` for FIPS-202 SHA3-256). -/
@[expose] def keccakSponge256Bytes (padByte : UInt8) (msg : ByteArray) : Hash256 :=
  let (s, off) := absorbFullBlocksLoop msg 0 zeroKState
  let rem := msg.size - off
  let s1 := absorbTailBytesLoop msg off 0 rem s
  let padShift := UInt64.ofNat ((rem % 8) * 8)
  let s2 := xorRateLaneK s1 (rem / 8) (padByte.toUInt64 <<< padShift)
  let s3 := { s2 with a16 := s2.a16 ^^^ 0x8000000000000000 }
  let out := keccakF1600 s3
  ⟨out.a00, out.a01, out.a02, out.a03⟩

/-- Standard Keccak-256 (`0x01` domain separator, 136-byte rate) returning `Aurora.Core.Syntax.Hash256`. -/
@[inline, expose] def keccak256Bytes (msg : ByteArray) : Hash256 :=
  keccakSponge256Bytes 0x01 msg

/-- Standard FIPS-202 SHA3-256 (`0x06` domain separator, 136-byte rate) returning `Hash256`. -/
@[inline, expose] def sha3_256Bytes (msg : ByteArray) : Hash256 :=
  keccakSponge256Bytes 0x06 msg

/-- Serialize a `Hash256` to 32 little-endian bytes matching the Keccak output byte stream. -/
@[expose] def hash256ToBytes (h : Hash256) : ByteArray :=
  let pushU64 (arr : ByteArray) (w : UInt64) : ByteArray :=
    arr
      |>.push (w.toUInt8)
      |>.push ((w >>> 8).toUInt8)
      |>.push ((w >>> 16).toUInt8)
      |>.push ((w >>> 24).toUInt8)
      |>.push ((w >>> 32).toUInt8)
      |>.push ((w >>> 40).toUInt8)
      |>.push ((w >>> 48).toUInt8)
      |>.push ((w >>> 56).toUInt8)
  pushU64 (pushU64 (pushU64 (pushU64 (ByteArray.emptyWithCapacity 32) h.w0) h.w1) h.w2) h.w3

/-- Deserialize 32 little-endian bytes into a `Hash256`. -/
@[inline, expose] def hash256OfBytes (bs : ByteArray) : Hash256 :=
  ⟨getU64LE bs 0, getU64LE bs 8, getU64LE bs 16, getU64LE bs 24⟩

/-- Keccak-384 uses thirteen rate lanes and pad10*1. -/
@[expose] def absorb384 (msg : ByteArray) : Nat → Nat → KState → KState
  | 0, off, s =>
    let n := msg.size - off
    let tail := absorbTailBytesLoop msg off 0 n s
    let padded := xorRateLaneK tail (n / 8) (1 <<< UInt64.ofNat (8 * (n % 8)))
    keccakF1600 (xorRateLaneK padded 12 0x8000000000000000)
  | k+1, off, s =>
    absorb384 msg k (off+104) (keccakF1600 (absorbTailBytesLoop msg off 0 104 s))

@[expose] def keccak384Bytes (msg : ByteArray) : Digest384 :=
  let s := absorb384 msg (msg.size / 104) 0 zeroKState
  ⟨s.a00, s.a01, s.a02, s.a03, s.a04, s.a05⟩

end Aurora.Exec.KeccakDuplexMerkle
