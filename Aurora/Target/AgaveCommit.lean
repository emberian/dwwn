module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveBytes
public import Aurora.Target.AgaveRun

/-! The only write path in the aligned vault entry point. The source starts
32 bytes into the instruction, past the old root. At the destination, the
account-count word and the first 88-byte account header precede the root.
The two keys at offset 144 and beyond must remain unchanged. -/

set_option autoImplicit false

public section
namespace Aurora.Target.ChainPackage

open Aurora.Mounts.SvmMount Aurora.Target.SbpfV3

@[expose] def vaultCopyWord (b out : ByteArray) (i : Nat) : ByteArray :=
  storeLE64 out (96 + 8 * i) (loadLE64 b (31168 + 8 * i) 8) 8

/-- Copy a prefix of the four root limbs, epoch and cursor from the original instruction. -/
@[expose] def vaultCopyWords (b : ByteArray) (n : Nat) : ByteArray :=
  (List.range n).foldl (vaultCopyWord b) b

/-- Load and store each limb in order, using the input pointer saved in r6. -/
@[expose] def vaultCopyCode (n : Nat) : List SbpfInsn :=
  (List.range n).flatMap fun i =>
    [.ldxdw .r1 .r6 (UInt16.ofNat (31168 + 8 * i)), .stxdw .r6 .r1 (UInt16.ofNat (96 + 8 * i))]

private theorem copy_next (b : ByteArray) (n : Nat) :
    vaultCopyWords b (n+1) =
      storeLE64 (vaultCopyWords b n) (96 + 8 * n) (loadLE64 b (31168 + 8 * n) 8) 8 := by
  unfold vaultCopyWords
  rw [List.range_succ, List.foldl_append]
  rfl

private theorem code_next (n : Nat) :
    vaultCopyCode (n+1) = vaultCopyCode n ++
      [.ldxdw .r1 .r6 (UInt16.ofNat (31168 + 8 * n)), .stxdw .r6 .r1 (UInt16.ofNat (96 + 8 * n))] := by
  unfold vaultCopyCode
  rw [List.range_succ, List.flatMap_append]
  rfl

@[expose] def vaultCommit (b : ByteArray) : ByteArray := vaultCopyWords b 6

@[expose] def vaultCommitCode : List SbpfInsn := vaultCopyCode 6 ++ [.mov32Imm .r0 0, .exit]

private theorem size_copy (b : ByteArray) (n : Nat) : (vaultCopyWords b n).size = b.size := by
  unfold vaultCopyWords
  suffices ∀ (xs : List Nat) (acc : ByteArray),
      (xs.foldl (vaultCopyWord b) acc).size = acc.size from this _ _
  intro xs
  induction xs with
  | nil => intro acc; rfl
  | cons x xs ih =>
    intro acc
    rw [List.foldl_cons, ih, vaultCopyWord, size_storeLE64]

@[simp] theorem size_vaultCommit (b : ByteArray) : (vaultCommit b).size = b.size :=
  size_copy b 6

private theorem copy_other (b : ByteArray) (n i : Nat) (hi : i < 96 ∨ 96 + 8 * n ≤ i) :
    (vaultCopyWords b n).get! i = b.get! i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copy_next, storeLE64, get_storeLE_other _ _ _ _ _ (by omega), ih (by omega)]

/-- Includes all metadata, authority/peer keys, other accounts and instruction bytes. -/
theorem vaultCommit_other (b : ByteArray) (i : Nat) (hi : i < 96 ∨ 144 ≤ i) :
    (vaultCommit b).get! i = b.get! i :=
  copy_other b 6 i hi

private theorem copy_word (b : ByteArray) (hb : 31280 ≤ b.size) (n i : Nat)
    (hn : n ≤ 6) (hi : i < n) :
    loadLE64 (vaultCopyWords b n) (96 + 8 * i) 8 = loadLE64 b (31168 + 8 * i) 8 := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih =>
    rw [copy_next]
    by_cases h : i = n
    · subst i
      exact loadLE64_storeLE64_same _ _ _ (by rw [size_copy]; omega)
    · rw [loadLE64_storeLE64_other _ _ _ _ (by omega)]
      exact ih (by omega) (by omega)

/-- Every committed limb equals the proposed limb in the original instruction. -/
theorem vaultCommit_word (b : ByteArray) (hb : 31280 ≤ b.size) (i : Nat) (hi : i < 6) :
    loadLE64 (vaultCommit b) (96 + 8 * i) 8 = loadLE64 b (31168 + 8 * i) 8 :=
  copy_word b hb 6 i (Nat.le_refl _) hi

/-- Earlier stores cannot alias a subsequent instruction-data load. -/
private theorem copy_source (b : ByteArray) (n i : Nat) (hn : n ≤ 6) :
    loadLE64 (vaultCopyWords b n) (31168 + 8 * i) 8 = loadLE64 b (31168 + 8 * i) 8 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copy_next, loadLE64_storeLE64_other _ _ _ _ (by omega), ih (by omega)]

/-- Aligned-record writeback sees exactly the proposed root, epoch and cursor. -/
theorem vaultCommit_bytes (b : ByteArray) (hb : 31280 ≤ b.size) :
    (vaultCommit b).extract 96 144 = b.extract 31168 31216 :=
  (words_iff_bytes (vaultCommit b) b 96 31168 6 (by rw [size_vaultCommit]; omega)
    (by omega)).mp (vaultCommit_word b hb)

/-- Full 112-byte vault data as read by ABI v1 deserialization. Neither key rotates. -/
theorem vaultCommit_account (b : ByteArray) (hb : 31280 ≤ b.size) :
    (vaultCommit b).extract 96 208 = b.extract 31168 31216 ++ b.extract 144 208 := by
  rw [ByteArray.extract_eq_extract_append_extract 144 (by decide) (by decide), vaultCommit_bytes b hb]
  have keys : (vaultCommit b).extract 144 208 = b.extract 144 208 :=
    (words_iff_bytes (vaultCommit b) b 144 144 8 (by rw [size_vaultCommit]; omega) (by omega)).mp
      ((words_iff_get! (vaultCommit b) b 144 144 8).mpr fun i _ => vaultCommit_other b (144 + i) (.inr (Nat.le_add_right _ _)))
  rw [keys]

/-- Separate projections for consumers that check the counters arithmetically. -/
theorem vaultCommit_fields (b : ByteArray) (hb : 31280 ≤ b.size) :
    (vaultCommit b).extract 96 128 = b.extract 31168 31200 ∧
    loadLE64 (vaultCommit b) 128 8 = loadLE64 b 31200 8 ∧
    loadLE64 (vaultCommit b) 136 8 = loadLE64 b 31208 8 :=
  ⟨(words_iff_bytes (vaultCommit b) b 96 31168 4 (by rw [size_vaultCommit]; omega) (by omega)).mp
      (fun i hi => vaultCommit_word b hb i (by omega)),
    vaultCommit_word b hb 4 (by decide), vaultCommit_word b hb 5 (by decide)⟩

private theorem returns_store {tail : List SbpfInsn} {r : Regs} {b stack : ByteArray}
    {out : UInt64 × ByteArray} (off : UInt16)
    (h6 : r 6 = inputRegionStart) (h : off.toNat < 32768) (hb : off.toNat + 8 ≤ b.size)
    (k : Returns tail r (storeLE64 b off.toNat (r 1) 8) stack out) :
    Returns (.stxdw .r6 .r1 off :: tail) r b stack out := by
  refine returns_step ?_ k
  intro t pc cu
  rw [svmV3RefStepAt, VaultPredicate.decoded_eq, VaultPredicate.decoded]
  change svmV3RefExec (vaultState t pc (cu + 1) r b stack) (.store .q 6 off (.reg 1)) = _
  have hg : (vaultMem b stack).growForWrite ({ text := t } : SvmProgram).memCfg
      (r 6 + sx16 off) 8 = vaultMem b stack := rfl
  have ht : (vaultMem b stack).translate ({ text := t } : SvmProgram).memCfg
      (r 6 + sx16 off) 8 true = some ⟨.input 0, off.toNat⟩ := by
    rw [h6]
    exact vault_translate b stack off true h hb
  simp only [svmV3RefExec, vaultState, Nat.succ_sub_one, Nat.succ_le_succ_iff, Nat.zero_le,
    decide_true, ↓reduceIte, SvmMemSz.bytes, hg, ht, SvmOperand.evalSx, vault_store, UInt64.ofNat_add]
  rfl

private theorem boundedOffset (n : Nat) {b : ByteArray} (h : n + 8 ≤ 31280) (hb : 31280 ≤ b.size) :
    (UInt16.ofNat n).toNat = n ∧ (UInt16.ofNat n).toNat < 32768 ∧ (UInt16.ofNat n).toNat + 8 ≤ b.size := by
  rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, by omega, Nat.le_trans h hb⟩

private theorem returns_copy {tail : List SbpfInsn} {r : Regs} {b stack : ByteArray}
    {out : UInt64 × ByteArray} (n : Nat) (hn : n ≤ 6)
    (h6 : r 6 = inputRegionStart) (hb : 31280 ≤ b.size)
    (k : ∀ r' : Regs, r' 6 = inputRegionStart → Returns tail r' (vaultCopyWords b n) stack out) :
    Returns (vaultCopyCode n ++ tail) r b stack out := by
  induction n generalizing tail with
  | zero => exact k r h6
  | succ n ih =>
    rw [code_next, List.append_assoc]
    apply ih (by omega)
    intro rs hs
    have hsiz : 31280 ≤ (vaultCopyWords b n).size := by rw [size_copy]; exact hb
    obtain ⟨fromOff, hsigned, hread⟩ := boundedOffset (31168 + 8 * n) (by omega) hsiz
    obtain ⟨toOff, hd, hwrite⟩ := boundedOffset (96 + 8 * n) (by omega) hsiz
    simp only [List.cons_append, List.nil_append]
    apply returns_load .r1 _ hs hsigned hread
    apply returns_store _ (show setRegFn rs SbpfReg.r1.mounted _ 6 = inputRegionStart from hs) hd hwrite
    rw [fromOff, toOff, copy_source b n n (by omega)]
    rw [copy_next] at k
    exact k _ hs

/-- After validation, the mounted program writes six words, sets r0 to zero and exits. -/
theorem returns_commit {r : Regs} {b stack : ByteArray}
    (h6 : r 6 = inputRegionStart) (hb : 31280 ≤ b.size) :
    Returns vaultCommitCode r b stack (0, vaultCommit b) := by
  unfold vaultCommitCode vaultCommit
  apply returns_copy 6 (Nat.le_refl _) h6 hb
  intro rs _
  refine returns_step (r' := setRegFn rs 0 0) (b' := vaultCopyWords b 6)
    (stack' := stack) ?_ returns_exit
  intro t pc cu
  rw [svmV3RefStepAt, VaultPredicate.decoded_eq, VaultPredicate.decoded]
  simp only [svmV3RefExec, vaultState, Nat.succ_sub_one, Nat.succ_le_succ_iff, Nat.zero_le,
    decide_true, ↓reduceIte, UInt64.ofNat_add]
  rfl

/-- Each 64-bit cursor is attainable by the writeback block, including values
with bit 63 set. This statement covers the block after authorization. -/
theorem vaultCommit_copies_any_cursor (cursor : UInt64) (r : Regs) (stack : ByteArray) :
    ∃ b : ByteArray, Returns vaultCommitCode (setRegFn r 6 inputRegionStart) b stack (0, vaultCommit b) ∧
      (vaultCommit b).extract 96 208 = b.extract 31168 31216 ++ b.extract 144 208 ∧
      loadLE64 (vaultCommit b) 136 8 = cursor := by
  let b := storeLE64 (zeroBytes 31280) 31208 cursor 8
  have hz : (zeroBytes 31280).size = 31280 := by simp only [zeroBytes, ByteArray.size, Array.size_replicate]
  have hb : 31280 ≤ b.size := by simp only [b, size_storeLE64, hz, Nat.le_refl]
  refine ⟨b, returns_commit rfl hb, vaultCommit_account b hb, ?_⟩
  rw [(vaultCommit_fields b hb).2.2]
  exact loadLE64_storeLE64_same _ _ _ (by rw [hz]; decide)

end Aurora.Target.ChainPackage
end
