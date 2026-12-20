module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.CancunMerkle
public import Aurora.Target.ChainCompress

/-! Domain-separated Merkle compression on the exact byte stream consumed by
the Cancun KECCAK256 instruction. No equality of the digest's numeric limbs
with the big-endian EVM word is assumed. -/

set_option autoImplicit false
public section

namespace Aurora.Target.ChainPackage.CancunShell

open Aurora.Prelude Aurora.Mounts.JauneEvmMount Aurora.Exec.KeccakDuplexMerkle

theorem wordToBytes_packWord (w : Hash256) :
    wordToBytes32BE (packWord w) = packHash w := by
  have hs := hash256ToBytes_chain_size w
  apply List.ext_getElem
  · rw [wordToBytes32BE_length, packHash, Array.length_toList]
    exact hs.symm
  · intro i hi hj
    rw [wordToBytes32BE_length] at hi
    have hb : i < (hash256ToBytes w).size := by rw [hs]; exact hi
    simp only [wordToBytes32BE, List.getElem_map, List.getElem_range, packWord,
      wordByteBE_readWordBE _ _ _ hi, Nat.zero_add, byteGetD, hb, ↓reduceDIte, packHash,
      Array.getElem_toList]
    rfl

theorem packHash_eq (w : Hash256) : packHash w =
    chainWordLE w.w0 ++ chainWordLE w.w1 ++ chainWordLE w.w2 ++ chainWordLE w.w3 := by
  simp only [packHash, hash256ToBytes_chain, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.append_assoc]

/-- Equality at the EVM word boundary means equality of all four source lanes. -/
theorem packWord_inj {x y : Hash256} : packWord x = packWord y ↔ x = y := by
  refine ⟨fun h => ?_, congrArg packWord⟩
  have e := congrArg wordToBytes32BE h
  simp only [wordToBytes_packWord, packHash_eq, List.append_assoc] at e
  have len (a b : UInt64) : (chainWordLE a).length = (chainWordLE b).length := by
    simp only [chainWordLE, List.length_map]
  obtain ⟨h0, rest⟩ := List.append_inj e (len _ _)
  obtain ⟨h1, rest⟩ := List.append_inj rest (len _ _)
  obtain ⟨h2, h3⟩ := List.append_inj rest (len _ _)
  cases x
  cases y
  exact Hash256.mk.injEq .. |>.mpr ⟨chainWordLE_inj h0, chainWordLE_inj h1,
    chainWordLE_inj h2, chainWordLE_inj h3⟩

/-- The final byte of the 65-byte input is the Merkle domain. The opcode
adds its own Keccak padding after it, so both bytes survive unchanged. -/
theorem hashTopValue_pack (l r : Hash256) :
    hashTopValue true (packWord l) (packWord r) = packWord (defaultCompress256 l r) := by
  have bytes : ByteArray.mk (packHash l ++ packHash r ++ [1]).toArray =
      (hash256ToBytes l ++ hash256ToBytes r).push 1 := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [List.toList_toArray, ByteArray.data_push, Array.toList_push, ByteArray.toList_data_append]
    rfl
  rw [hashTopValue, wordToBytes_packWord, wordToBytes_packWord]
  change packWord (keccak256Bytes ⟨(_ ++ _ ++ [1]).toArray⟩) = _
  exact congrArg packWord ((congrArg keccak256Bytes bytes).trans (keccak_merkle_payload l r))

theorem pairValue_pack (right : Bool) (x sibling : Hash256) :
    pairValue right (packWord x) (packWord sibling) =
      packWord (if right then defaultCompress256 x sibling else defaultCompress256 sibling x) := by
  cases right
  · exact hashTopValue_pack sibling x
  · exact hashTopValue_pack x sibling

/-- A packed digest and every sibling in the opening use the same byte order.
The list can have arbitrary height and either sibling orientation at each step. -/
theorem packed_path (leaf : Hash256) (path : List MerkleStep256) :
    path.foldl (fun acc step => pairValue step.isRight acc (packWord step.sibling)) (packWord leaf) =
      packWord (computeMerkleRoot256 defaultCompress256 leaf path) := by
  induction path generalizing leaf with
  | nil => rfl
  | cons s path ih =>
    rw [List.foldl_cons, pairValue_pack]
    exact ih _

/-- The EVM equality check on the final stack word agrees in both directions
with the shared source verifier, for every opening and independently pinned root. -/
theorem packed_path_iff (leaf root : Hash256) (path : List MerkleStep256) :
    path.foldl (fun acc step => pairValue step.isRight acc (packWord step.sibling))
      (packWord leaf) = packWord root ↔
      verifyMerklePath256 defaultCompress256 leaf root path = true := by
  rw [packed_path, packWord_inj, verifyMerklePath256, verifyMerklePath, beq_iff_eq]

end Aurora.Target.ChainPackage.CancunShell
end
