module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.JauneEvmMount.Push32
public import Aurora.Target.ChainSponge

/-! Packed leaf operations. Each calldata entry is 32 bytes. The four field
words inside a leaf and the four lanes of a digest are little endian. The
word on top of the EVM stack is the big-endian reading of those same bytes. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage.CancunShell
open Aurora.Prelude Aurora.Mounts.JauneEvmMount Aurora.Exec.KeccakDuplexMerkle

@[expose] def packHash (h : Hash256) : List UInt8 := (hash256ToBytes h).data.toList

@[expose] def packWord (h : Hash256) : EvmWord := readWordBE (byteGetD (hash256ToBytes h)) 0

@[expose] def cdValue (cd : List UInt8) (i : Nat) : EvmWord :=
  readWordBE (fun j => cd.getD j 0) (32*i)

@[expose] def cLoad (i : Nat) : List UInt8 :=
  if i < 8 then [0x60, UInt8.ofNat (32*i), 0x35]
  else if i < 2048 then [0x61, UInt8.ofNat (i/8), UInt8.ofNat (32*i), 0x35]
  else emitPush32 (BitVec.ofNat 256 (32*i)) ++ [0x35]

/-- Hash two packed words. Stack top holds the right child. Append the
literal domain byte in the Merkle case only. Scratch is bytes [0, 65). -/
@[expose] def hashTop (domain : Bool) : List UInt8 :=
  [0x60,0x20,0x52, 0x60,0x00,0x52] ++
    (if domain then [0x60,0x01,0x60,0x40,0x53] else []) ++
    [0x60,if domain then 65 else 64,0x60,0x00,0x20]

@[expose] def hashTopValue (domain : Bool) (left right : EvmWord) : EvmWord :=
  keccakSlice (wordToBytes32BE left ++ wordToBytes32BE right ++ (if domain then [1] else []))

@[expose] def hashTopSteps (domain : Bool) : Nat := if domain then 10 else 7

/-- A right sibling is hashed second, as in computeMerkleRoot256. The sibling
is read from the transaction, independent of any example in the source. -/
@[expose] def hashPair (right : Bool) (siblingIdx : Nat) : List UInt8 :=
  cLoad siblingIdx ++ (if right then [] else [0x90]) ++ hashTop true

@[expose] def hashPairSteps (right : Bool) (_ : Nat) : Nat := if right then 12 else 13

@[expose] def pairValue (right : Bool) (x sibling : EvmWord) : EvmWord :=
  if right then hashTopValue true x sibling else hashTopValue true sibling x

@[expose] def merkle (leafIdx : Nat) (path : List MerkleStep256) : List UInt8 :=
  cLoad leafIdx ++ (path.zipIdx (leafIdx+1)).flatMap fun (s,i) => hashPair s.isRight i


/-- Assemble an authenticated opening into an existing Boolean accumulator. -/
@[expose] def merkleGuard (i : Nat) (expected : Hash256) (path : List MerkleStep256) :
    List UInt8 :=
  merkle i path ++ emitPush32 (packWord expected) ++ [0x14,0x16]

/-- A proof slice can start at any byte. Reuse the aligned calldata loader
where possible. A compact PUSH2 covers unaligned offsets in short packets. -/
@[expose] def loadBytes (offset : Nat) : List UInt8 :=
  if offset % 32 = 0 then cLoad (offset/32)
  else if offset < 65536 then [0x61, UInt8.ofNat (offset/256), UInt8.ofNat offset, 0x35]
  else emitPush32 (BitVec.ofNat 256 offset) ++ [0x35]

@[expose] def hashPairBytes (right : Bool) (off : Nat) : List UInt8 :=
  loadBytes off ++ (if right then [] else [0x90]) ++ hashTop true

/-- Positions in the dynamic ABI count little-endian 64-bit words. In particular
the public root need not be adjacent to the untrusted leaf or siblings. -/
@[expose] def dynMerkleGuard (leaf root siblings : Nat) (sides : List Bool) : List UInt8 :=
  let fold := sides.zipIdx.flatMap fun (right,i) => hashPairBytes right (8*(siblings+4*i))
  loadBytes (8*leaf) ++ fold ++ loadBytes (8*root) ++ [0x14,0x16]

theorem loadBytes_aligned (i : Nat) : loadBytes (32*i) = cLoad i := by
  rw [loadBytes, Nat.mul_mod_right, ite_eq_left rfl, Nat.mul_div_cancel_left _ (by decide)]

theorem hashPairBytes_aligned (right : Bool) (i : Nat) :
    hashPairBytes right (32*i) = hashPair right i := by rw [hashPairBytes, loadBytes_aligned, hashPair]

/-- Reassemble the numeric value of a lane using BYTE and SHL. -/
@[expose] def laneBytes (j : Fin 4) : Nat → List UInt8
  | 0 => []
  | n+1 => laneBytes j n ++
    [0x81,0x60,UInt8.ofNat (8*j.val+n),0x1a,0x60,UInt8.ofNat (8*n),0x1b,0x17]

@[expose] def laneValue (w : EvmWord) (j : Fin 4) : Nat → EvmWord
  | 0 => 0
  | n+1 => evmShl (BitVec.ofNat 256 (8*n))
      (evmByte (BitVec.ofNat 256 (8*j.val+n)) w) ||| laneValue w j n

@[expose] def extractLane (j : Fin 4) : List UInt8 := [0x5f] ++ laneBytes j 8 ++ [0x90,0x50]

@[expose] def limb (leafIdx : Nat) (j : Fin 4) : List UInt8 := cLoad leafIdx ++ extractLane j

@[expose] def limbSteps (_ : Nat) (_ : Fin 4) : Nat := 53

@[expose] def limbValue (x : EvmWord) (j : Fin 4) : EvmWord := laneValue x j 8

/-- First squeeze with a tagged opening. The frame prefix is the
domain AURFS001, zero cursor limbs, one length limb, length five. -/
@[expose] def squeezePrefix : EvmWord :=
  0x4155524653303031000000000000000001000000000000000500000000000000

@[expose] def hashTagged : List UInt8 :=
  [0x60,0x20,0x52,0x60,0x00,0x52] ++
    [0x67,0x41,0x52,0x4f,0x52,0x55,0x41,0,0,0x60,192,0x1b,0x60,64,0x52,0x60,72,0x60,0,0x20]

@[expose] def hashTaggedValue (x y : EvmWord) :=
  keccakSlice (wordToBytes32BE x ++ wordToBytes32BE y ++ chainWordLE 0x4155524f5241)

@[expose] def squeezeLeaf (i : Nat) : List UInt8 :=
  emitPush32 squeezePrefix ++ cLoad i ++ hashTagged ++ extractLane 0

@[expose] def squeezeSteps (_ : Nat) : Nat := 66

@[expose] def squeezeValue (x : EvmWord) : EvmWord :=
  limbValue (hashTaggedValue squeezePrefix x) 0

end Aurora.Target.ChainPackage.CancunShell
end
