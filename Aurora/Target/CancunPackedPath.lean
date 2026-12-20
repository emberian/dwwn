module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.CancunPackedHash
public import Aurora.Target.CancunHashPair

/-! From a raw calldata opening to the actual root word pushed by the mounted
machine. The path compiled into the contract fixes the orientation of each
branch. The leaf and all sibling values come from the submitted packet. -/

set_option autoImplicit false
public section

namespace Aurora.Target.ChainPackage.CancunShell

open Aurora.Prelude Aurora.Mounts.JauneEvmMount

theorem rawValue_word (cd tail : List UInt8) (i : Nat) (x : EvmWord)
    (packet : cd.drop i = wordToBytes32BE x ++ tail) :
    readWordBE (fun j => cd.getD j 0) i = x := by
  have h : readBytesBE (fun j => cd.getD j 0) i 32 = x.toNat := by
    apply readBytesBE_nat_eq _ 32 i x.toNat x.isLt
    intro j hj
    change (cd.getD (i+j) 0).toNat = _
    have hi : j < (wordToBytes32BE x).length := by rw [wordToBytes32BE_length]; exact hj
    rw [List.getD_eq_getElem?_getD, ← List.getElem?_drop, packet, List.getElem?_append_left hi,
      wordToBytes32BE, List.getElem?_map, List.getElem?_range hj, Option.map_some,
      Option.getD_some, wordByteBE_toNat, Nat.mul_comm]
  rw [readWordBE, h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem cdValue_word (cd tail : List UInt8) (i : Nat) (x : EvmWord)
    (packet : cd.drop (32*i) = wordToBytes32BE x ++ tail) :
    cdValue cd i = x := rawValue_word cd tail (32*i) x packet

theorem cdValue_packHash (cd tail : List UInt8) (i : Nat) (x : Hash256)
    (packet : cd.drop (32*i) = packHash x ++ tail) :
    cdValue cd i = packWord x :=
  cdValue_word cd tail i _ (by rw [wordToBytes_packWord, packet])

private theorem next_packet (cd tail : List UInt8) (i : Nat) (x : Hash256)
    (packet : cd.drop (32*i) = packHash x ++ tail) :
    cd.drop (32*(i+1)) = tail := by
  have h := congrArg (List.drop (packHash x).length) packet
  rw [List.drop_drop, List.drop_left, ← wordToBytes_packWord, wordToBytes32BE_length] at h
  rw [Nat.mul_succ, h]

private theorem pathValue_bytes (cd tail : List UInt8) (i : Nat)
    (x : EvmWord) (path : List MerkleStep256)
    (packet : cd.drop (32*i) = path.flatMap (packHash ∘ MerkleStep256.sibling) ++ tail) :
    pathValue cd x i path =
      path.foldl (fun a t => pairValue t.isRight a (packWord t.sibling)) x := by
  induction path generalizing x i with
  | nil => rfl
  | cons step path ih =>
    rw [List.flatMap_cons, Function.comp_apply, List.append_assoc] at packet
    change pathValue cd (pairValue step.isRight x (cdValue cd i)) (i+1) path = _
    rw [cdValue_packHash _ _ _ _ packet, List.foldl_cons]
    exact ih (i+1) _ (next_packet _ _ _ _ packet)

theorem merkleValue_bytes (cd tail : List UInt8) (i : Nat)
    (leaf : Hash256) (path : List MerkleStep256)
    (packet : cd.drop (32*i) =
      packHash leaf ++ path.flatMap (packHash ∘ MerkleStep256.sibling) ++ tail) :
    merkleValue cd i path =
      path.foldl (fun a t => pairValue t.isRight a (packWord t.sibling)) (packWord leaf) := by
  rw [List.append_assoc] at packet
  rw [merkleValue, cdValue_packHash _ _ _ _ packet, pathValue_bytes _ _ _ _ _ (next_packet _ _ _ _ packet)]

/-- The compiled path depends only on the branch orientations. For every
submitted opening, the actual execution pushes the source root and retains
the remaining stack and the complete non-memory world. -/
theorem run_merkle_packed (w : CancunWorld) (pc gas i : Nat)
    (template path : List MerkleStep256) (leaf : Hash256) (tail : List UInt8)
    (sides : template.map MerkleStep256.isRight = path.map MerkleStep256.isRight)
    (packet : w.calldata.drop (32*i) =
      packHash leaf ++ path.flatMap (packHash ∘ MerkleStep256.sibling) ++ tail)
    (hidx : i + path.length < 2^251)
    (prog : ∃ suffix, w.code.drop pc = merkle i template ++ suffix)
    (depth : w.stack.length ≤ 16)
    (budget : 6 + 500 * path.length ≤ gas) :
    ∃ m rem, runCancunFuel (merkleSteps path) ⟨w,gas,pc⟩ = .next
      ⟨{w with stack := packWord (computeMerkleRoot256 defaultCompress256 leaf path) :: w.stack, mem := m},
        rem,pc + (merkle i template).length⟩ ∧ gas - (6 + 500 * path.length) ≤ rem := by
  rw [merkle_program_independent i _ _ sides] at prog ⊢
  have result := run_merkle w pc gas i path hidx prog depth budget
  rw [merkleValue_bytes _ _ _ _ _ packet, packed_path] at result
  exact result

/-- The equality subsequently consumed by EQ and AND is exact for every
expected root, including a root supplied independently from storage. -/
theorem merkleValue_bytes_iff (cd tail : List UInt8) (i : Nat)
    (leaf root : Hash256) (path : List MerkleStep256)
    (packet : cd.drop (32*i) =
      packHash leaf ++ path.flatMap (packHash ∘ MerkleStep256.sibling) ++ tail) :
    merkleValue cd i path = packWord root ↔
      verifyMerklePath256 defaultCompress256 leaf root path = true := by
  rw [merkleValue_bytes _ _ _ _ _ packet, packed_path_iff]

/-- Execute an opening at entry with no ambient stack, no auxiliary calldata
and no trusted digest in the instruction stream. -/
theorem merkle_packet_exec (leaf root : Hash256) (path : List MerkleStep256)
    (h : path.length < 2^251) :
    let packet := packHash leaf ++ path.flatMap (packHash ∘ MerkleStep256.sibling)
    let frame := startFrame (merkle 0 path) packet (6+500*path.length) (fun _ => 0) (fun _ => 0)
    ∃ out got, runCancunFuel (merkleSteps path) frame = .next out ∧
      out.world.stack = [got] ∧
      (got = packWord root ↔ verifyMerklePath256 defaultCompress256 leaf root path = true) := by
  intro packet frame
  have pkt : frame.world.calldata.drop (32*0) = packet ++ [] := (List.append_nil packet).symm
  obtain ⟨m, gas, run, _⟩ := run_merkle_packed frame.world 0 (6+500*path.length) 0 path path leaf []
    rfl pkt (by omega) ⟨[], (List.append_nil _).symm⟩ (Nat.zero_le _) (Nat.le_refl _)
  refine ⟨_, _, run, rfl, ?_⟩
  rw [← packed_path, packed_path_iff]

/-- The depth-two orientation used by the stateful portal, with arbitrary
transaction digests. Storage never contributes a sibling or precomputed verdict. -/
theorem merkle_packet_two (leaf lo hi root : Hash256) :
    let path : List MerkleStep256 := [⟨lo,true⟩,⟨hi,false⟩]
    let packet := packHash leaf ++ (packHash lo ++ packHash hi)
    let frame := startFrame (merkle 0 path) packet 1006 (fun _ => 0) (fun _ => 0)
    ∃ out got, runCancunFuel 27 frame = .next out ∧ out.world.stack = [got] ∧
      (got = packWord root ↔ defaultCompress256 hi (defaultCompress256 leaf lo) = root) := by
  intro path packet frame
  have h := merkle_packet_exec leaf root path (by change 2 < (2 : Nat)^251; decide)
  simp only [merkleSteps, pathSteps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    hashPairSteps, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul, path, List.flatMap_cons, Function.comp_apply, List.flatMap_nil, List.append_nil,
    verifyMerklePath256, verifyMerklePath, computeMerkleRoot, ↓reduceIte, Bool.false_eq_true,
    beq_iff_eq] at h
  unfold frame packet path
  exact h

end Aurora.Target.ChainPackage.CancunShell
end
