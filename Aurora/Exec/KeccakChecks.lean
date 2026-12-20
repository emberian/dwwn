module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.KeccakDuplexMerkle
public import Aurora.Exec.VectorLaws
import all Aurora.Prelude.Basic
import all Aurora.Exec.KeccakBytes
import all Aurora.Exec.KeccakDuplexMerkle

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

public section

namespace Aurora.Exec.KeccakDuplexMerkle

open Aurora.Core.Syntax

/-- Kernel-verified Keccak-256(`""`) Known-Answer Test (`c5d2460186f7233c...`). -/
theorem keccak256Bytes_empty_kat :
    keccak256Bytes ByteArray.empty =
      { w0 := 0x3c23f7860146d2c5
        w1 := 0xc003c7dcb27d7e92
        w2 := 0x3b2782ca53b600e5
        w3 := 0x70a4855d04d8fa7b } := by
  decide +kernel

/-- Kernel-verified Keccak-256(`"abc"`) Known-Answer Test (`4e03657aea45a94f...`). -/
theorem keccak256Bytes_abc_kat :
    keccak256Bytes (ByteArray.mk #[0x61, 0x62, 0x63]) =
      { w0 := 0x4fa945ea7a65034e
        w1 := 0x67d6c826a87bd4c7
        w2 := 0x36a0643ae3e6d1c0
        w3 := 0x456c2da18ff544ec } := by
  decide +kernel

/-- Kernel-verified FIPS-202 SHA3-256(`""`) Known-Answer Test (`a7ffc6f8bf1ed766...`). -/
theorem sha3_256Bytes_empty_kat :
    sha3_256Bytes ByteArray.empty =
      { w0 := 0x66d71ebff8c6ffa7
        w1 := 0x62d661a05647c151
        w2 := 0xfa493be44dff80f5
        w3 := 0x4a43f8804b0ad882 } := by
  decide +kernel

/-- Kernel-verified FIPS-202 SHA3-256(`"abc"`) Known-Answer Test (`3a985da74fe225b2...`). -/
theorem sha3_256Bytes_abc_kat :
    sha3_256Bytes (ByteArray.mk #[0x61, 0x62, 0x63]) =
      { w0 := 0xb225e24fa75d983a
        w1 := 0xbd90d36b2d175c04
        w2 := 0x5b529d3e6e085f85
        w3 := 0x3215431145e2bf46 } := by
  decide +kernel

/-- Cross-check: 1-block `keccakCompress256` equals `keccak256Bytes` on `left || right || 0x01`
and is domain-separated from `keccakLeafHash256` on the exact same 8 words. -/
theorem keccakCompress256_matches_bytes_and_domain_separated :
    let l : Hash256 := ⟨1, 2, 3, 4⟩
    let r : Hash256 := ⟨5, 6, 7, 8⟩
    keccakCompress256 l r =
      keccak256Bytes ((hash256ToBytes l ++ hash256ToBytes r).push 0x01) ∧
    keccakCompress256 l r ≠ keccakLeafHash256 #[1, 2, 3, 4, 5, 6, 7, 8] := by
  decide +kernel

open Aurora.Exec.FieldsSoA in
/-- A canonical table stays canonical when folded at a four-lane challenge.
Each row agrees with folding in the syntax field at the full 256-bit integer. -/
theorem fp61FoldLayer_squeeze (d : ExecDuplex) (t : Array UInt64) (ht : Fp61Canonical t) :
    let out := fp61FoldLayer t (execDuplexSqueezeFp61Wide d).1
    Fp61Canonical out ∧ ∀ i < t.size / 2,
      toSyntaxFp61 (out.getD i 0) =
        Fp61.add (toSyntaxFp61 (t.getD (2*i) 0))
          (Fp61.mul (Fp61.ofNat (fp61WideInput (execDuplexSqueezeHash256 d).1))
            (toSyntaxFp61 (t.getD (2*i+1) 0))) := by
  have hc := execDuplexSqueezeFp61Wide_lt d
  refine ⟨fp61FoldLayer_lt ht hc, fun i hi => ?_⟩
  rw [fp61FoldLayer_eq_syntax ht hc i hi]
  have e : toSyntaxFp61 (execDuplexSqueezeFp61Wide d).1 =
      Fp61.ofNat (fp61WideInput (execDuplexSqueezeHash256 d).1) := by
    apply ModRing.mk_eq
    change (execDuplexSqueezeFp61Wide d).1.toNat % fp61Mod = _
    rw [Nat.mod_eq_of_lt hc]
    exact execDuplexSqueezeFp61Wide_eq d
  rw [e]

/-- High-limb ordering and the two adjacent inputs at the rejection threshold. -/
theorem fp61Wide_boundary :
    let m : UInt64 := 0xffffffffffffffff
    fp61WideReduce ⟨0,0,0,1⟩ = 794765686860296927 ∧
    fp61WideSample ⟨0xee6e76602821daa9,m,m,m⟩ = some 2287828610704211968 ∧
    fp61WideSample ⟨0xee6e76602821daaa,m,m,m⟩ = none := by decide

/-- Concrete height-4 Steiner multiproof roundtrip, verification, unpacking, and strict sibling
deduplication witness (`auxHashes.size < indices.size * height`). -/
theorem steinerMultiproof256_roundtrip_witness :
    let leaves : Array Hash256 := #[
      keccakLeafHash256 #[0],  keccakLeafHash256 #[1],  keccakLeafHash256 #[2],  keccakLeafHash256 #[3],
      keccakLeafHash256 #[4],  keccakLeafHash256 #[5],  keccakLeafHash256 #[6],  keccakLeafHash256 #[7],
      keccakLeafHash256 #[8],  keccakLeafHash256 #[9],  keccakLeafHash256 #[10], keccakLeafHash256 #[11],
      keccakLeafHash256 #[12], keccakLeafHash256 #[13], keccakLeafHash256 #[14], keccakLeafHash256 #[15]
    ]
    let tree := buildMerkleTree256 leaves
    let qs : Array Nat := #[0, 1, 5, 11, 14]
    let qLeaves : Array Hash256 := qs.map (fun i => leaves.getD i zeroHash256)
    let mp := packMultiproof256 tree qs
    let unpacked := unpackMultiproof256 keccakCompress256 qLeaves mp
    verifySteinerMultiproof256 keccakCompress256 tree.root qLeaves mp = true ∧
    mp.auxHashes.size < qs.size * tree.height ∧
    unpacked.size = qs.size ∧
    verifyMerklePath256 keccakCompress256 (qLeaves.getD 0 zeroHash256) tree.root (unpacked.getD 0 []) = true ∧
    verifyMerklePath256 keccakCompress256 (qLeaves.getD 4 zeroHash256) tree.root (unpacked.getD 4 []) = true := by
  intro leaves tree qs qLeaves mp unpacked
  have size : leaves.size = 2^4 := rfl
  have count : qs.size = 5 := rfl
  have bounds (i : Nat) (hi : i < qs.size) : qs[i]! < leaves.size := by
    have small : ∀ j : Fin 5, (#[0,1,5,11,14] : Array Nat)[j.val]! < 16 := by decide
    exact small ⟨i,hi⟩
  have strict (i j : Nat) (ij : i < j) (hj : j < qs.size) : qs[i]! < qs[j]! := by
    have sorted : ∀ x y : Fin 5, x.val < y.val →
        (#[0,1,5,11,14] : Array Nat)[x.val]! < (#[0,1,5,11,14] : Array Nat)[y.val]! := by decide
    exact sorted ⟨i, Nat.lt_trans ij hj⟩ ⟨j, hj⟩ ij
  have ne : 0 < qs.size := by rw [count]; decide
  have ok := verifySteinerMultiproof256_packMultiproof256 leaves 4 qs size (by decide) ne bounds strict
  have paths : unpacked = qs.map (extractMerklePath256 tree) :=
    unpackMultiproof256_packMultiproof256 leaves 4 qs size ne bounds strict
  have ht : tree.height = 4 := (buildMerkleTree256_spec leaves 4 size).1
  have cost := packMultiproof256_le_max tree qs 2 (by rw [ht]; exact bounds)
    strict (by rw [ht]; decide)
  have short : mp.auxHashes.size < qs.size * tree.height := by
    change (packMultiproof256 tree qs).auxHashes.size < _
    unfold steinerMaxSiblings at cost
    rw [ht, count] at cost ⊢
    omega
  have verified (i : Nat) (hi : i < qs.size) :=
    (verifySteinerMultiproof256_sound keccakCompress256 tree.root qLeaves mp ok i hi).2.2.2
  exact ⟨ok, short, by rw [paths, Array.size_map], verified 0 ne, verified 4 (by rw [count]; decide)⟩

end Aurora.Exec.KeccakDuplexMerkle
