module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveBytes
public import Aurora.Target.LiveSlotBytes
public import Aurora.Target.ChainCompress

/-! Byte-level correspondence for the 65-byte Keccak node at depth 512 in
the first sBPF stack frame. The domain byte is the low byte of the last
word stored. Its seven padding bytes are outside the syscall's input. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage.Bonsai

open Aurora.Prelude Aurora.Mounts.SvmMount Aurora.Target.SbpfV3
open Aurora.Exec.KeccakDuplexMerkle

@[expose] def read32 (b : ByteArray) (off : Nat) : Hash256 :=
  ⟨loadLE64 b off 8, loadLE64 b (off+8) 8, loadLE64 b (off+16) 8, loadLE64 b (off+24) 8⟩

@[expose] def put32 (s : ByteArray) (off : Nat) (x : Hash256) : ByteArray :=
  let s := storeLE64 s off x.w0 8
  let s := storeLE64 s (off+8) x.w1 8
  let s := storeLE64 s (off+16) x.w2 8
  storeLE64 s (off+24) x.w3 8

@[expose] def prep (s : ByteArray) (x y : Hash256) : ByteArray :=
  storeLE64 (put32 (put32 s 3584 x) 3616 y) 3648 1 8

@[simp] theorem size_put32 (s : ByteArray) (off : Nat) (x : Hash256) :
    (put32 s off x).size = s.size := by
  simp only [put32, size_storeLE64]

@[simp] theorem size_prep (s : ByteArray) (x y : Hash256) :
    (prep s x y).size = s.size := by
  rw [prep, size_storeLE64, size_put32, size_put32]

theorem loadLE64_put32_other (s : ByteArray) (w r : Nat) (x : Hash256)
    (h : w + 32 ≤ r ∨ r + 8 ≤ w) :
    loadLE64 (put32 s w x) r 8 = loadLE64 s r 8 := by
  simp (disch := omega) only [put32, loadLE64_storeLE64_other]

theorem read32_storeLE64_other (s : ByteArray) (w r : Nat) (v : UInt64)
    (h : w + 8 ≤ r ∨ r + 32 ≤ w) :
    read32 (storeLE64 s w v 8) r = read32 s r := by
  simp (disch := omega) only [read32, loadLE64_storeLE64_other]

theorem read32_put32_other (s : ByteArray) (w r : Nat) (x : Hash256)
    (h : w + 32 ≤ r ∨ r + 32 ≤ w) :
    read32 (put32 s w x) r = read32 s r := by
  simp (disch := omega) only [read32, loadLE64_put32_other]

theorem read32_put32 (s : ByteArray) (off : Nat) (x : Hash256) (h : off + 32 ≤ s.size) :
    read32 (put32 s off x) off = x := by
  simp (disch := first | omega | (simp only [size_storeLE64]; omega)) only
    [read32, put32, loadLE64_storeLE64_same, loadLE64_storeLE64_other]

theorem read32_prep_other (s : ByteArray) (x y : Hash256) (off : Nat) (h : 3656 ≤ off) :
    read32 (prep s x y) off = read32 s off := by
  simp (disch := omega) only [prep, read32_storeLE64_other, read32_put32_other]

private theorem digest_encoding (x : Hash256) :
    hash256ToBytes x = ByteArray.mk ([x.w0,x.w1,x.w2,x.w3].flatMap wordToBytesLE).toArray := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [hash256ToBytes_chain]
  rfl

theorem read32_hash256ToBytes (x : Hash256) :
    read32 (hash256ToBytes x) 0 = x := by
  rw [digest_encoding, read32]
  let ws := [x.w0,x.w1,x.w2,x.w3]
  have word := read_word_bytes ws
  cases x with
  | mk a b c d =>
    rw [Hash256.mk.injEq]
    exact ⟨word 0 (by change 0 < 4; decide), word 1 (by change 1 < 4; decide),
      word 2 (by change 2 < 4; decide), word 3 (by change 3 < 4; decide)⟩

theorem read32_extract (b : ByteArray) (off : Nat) (h : off + 32 ≤ b.size) :
    b.extract off (off+32) = hash256ToBytes (read32 b off) := by
  let x := read32 b off
  have size := hash256ToBytes_chain_size x
  have eq : read32 b off = read32 (hash256ToBytes x) 0 := (read32_hash256ToBytes x).symm
  have limbs := Hash256.mk.inj eq
  have hs := (words_iff_bytes b (hash256ToBytes x) off 0 4 h (Nat.le_of_eq size.symm))
  rw [show 0 + 8*4 = (hash256ToBytes x).size from size.symm, ByteArray.extract_zero_size] at hs
  apply hs.mp
  simp only [Nat.forall_lt_succ_left, Nat.not_lt_zero, false_implies, forall_const, and_true]
  exact limbs

private theorem domain_byte (b : ByteArray) (h : 3656 ≤ b.size) :
    (storeLE64 b 3648 1 8).get! 3648 = 1 := by
  rw [storeLE64, storeLE, get_storeLE_other _ _ _ _ _ (.inl (Nat.lt_succ_self _))]
  exact Array.getElem!_set!_self b.data 3648 1 (show 3648 < b.size by omega)

private theorem byte_get {a : ByteArray} {j : Nat} (h : j < a.size) : a[j] = a.get! j := by
  exact (getElem!_pos a.data j h).symm

theorem prep_payload (s : ByteArray) (x y : Hash256) (hs : s.size = 4096) :
    (prep s x y).extract 3584 3649 = ((hash256ToBytes x ++ hash256ToBytes y).push 1) := by
  have size : (prep s x y).size = 4096 := by rw [size_prep, hs]
  have left : read32 (prep s x y) 3584 = x := by
    rw [prep, read32_storeLE64_other _ _ _ _ (.inr (by decide)),
      read32_put32_other _ _ _ _ (.inr (by decide)), read32_put32 _ _ _ (by omega)]
  have right : read32 (prep s x y) 3616 = y := by
    rw [prep, read32_storeLE64_other _ _ _ _ (.inr (by decide)),
      read32_put32 _ _ _ (by rw [size_put32]; omega)]
  have tag : (prep s x y)[3648]'(by omega) = 1 := by
    rw [byte_get (a := prep s x y) (j := 3648) (by omega), prep]
    apply domain_byte
    rw [size_put32, size_put32, hs]
    decide
  rw [ByteArray.extract_eq_extract_append_extract 3648 (by decide) (by decide),
    ByteArray.extract_eq_extract_append_extract 3616 (by decide) (by decide),
    read32_extract _ 3584 (by omega), read32_extract _ 3616 (by omega), left, right,
    ByteArray.extract_add_one (i := 3648) (by omega), tag,
    ByteArray.append_toByteArray_singleton]

end Aurora.Target.ChainPackage.Bonsai
end
