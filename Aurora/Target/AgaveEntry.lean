module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveCursorSerialization
public import Aurora.Target.BonsaiVaultElf

/-! From the strict ELF selected by the settlement compiler to the first
account-specific guard. Only the prefix is fuelled. Its exit and step
counts are independent of the size or cost of any linked verifier. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Mounts.SvmMount Aurora.Target.SbpfV3
open Aurora.Lift
open AgaveCursor

private theorem entry_layout :
    ∃ tail, VaultAbi.before = (agaveCursor 8 ++ [VaultAbi.account .r4 0]) ++ tail := by
  simp only [VaultAbi.before, VaultAbi.prologue, VaultAbi.headerCode, List.append_assoc]
  exact ⟨_,rfl⟩

private theorem image_prefix {elf : ByteArray} (built : compileBonsaiVault = some elf) :
    ∃ img, loadStrictSbpfV3 elf = some img ∧ img.entryPc = 0 ∧ img.rodataBytes.size = 0 ∧
      EncodedAt img.words.toArray 0 (agaveCursor 8 ++ [VaultAbi.account .r4 0]) := by
  obtain ⟨img,body,loaded,h0,hro,_,_,image⟩ := compiledBonsaiVault_image elf built
  refine ⟨img,loaded,h0,hro,?_⟩
  obtain ⟨tail,h⟩ := entry_layout
  let code := agaveCursor 8 ++ [VaultAbi.account .r4 0]
  change VaultAbi.before = code ++ tail at h
  rw [h,List.append_assoc code,List.append_assoc code] at image
  intro j i hi
  have hj : j < code.length := (List.getElem?_eq_some_iff.mp hi).choose
  rw [Nat.zero_add,List.getElem?_toArray,image,List.getElem?_map,List.getElem?_append_left hj,hi]
  rfl

/-- The loaded entrypoint reads all eight headers and the vault pointer.
PC 138 is the first writable-bit load, reached in exactly 121 steps/CU.
The observed machine states use the original input image, including the
caller-provided instruction bytes. The register table and stack can be
passed to a continuation with any remaining budget. -/
theorem compiledBonsaiVault_entry {elf b stack : ByteArray} {r : Regs}
    (built : compileBonsaiVault = some elf) (ds : List Nat) (arity : ds.length = 8)
    (h1 : r 1 = inputRegionStart) (hf : r 10 = stackRegionStart + 4096)
    (hs : 4096 ≤ stack.size) (hb : 8 ≤ b.size) (count : loadLE64 b 0 8 = 8)
    (ok : Headers b 8 ds) :
    ∃ img u, loadStrictSbpfV3 elf = some img ∧ img.entryPc = 0 ∧ img.rodataBytes.size = 0 ∧
      u 0 = agaveStatusInvalidAccountData ∧ u 4 = addr 8 ∧ u 6 = inputRegionStart ∧
      u 7 = addr (skipRecords 8 ds) ∧ u 10 = stackRegionStart + 4096 ∧
      (∀ i, i < 8 → loadLE64 (saveAll stack 0 8 ds) (frameOff i) 8 =
        addr (skipRecords 8 (ds.take i))) ∧
      ∀ cu, runMachineSteps svmV3Machine 121
        (vaultState img.words.toArray img.entryPc (cu+121) r b stack) =
          some (vaultState img.words.toArray 138 cu u b (saveAll stack 0 8 ds)) := by
  obtain ⟨img,loaded,h0,hro,enc⟩ := image_prefix built
  obtain ⟨u,ex,v0,v6,v7,_,_,v10⟩ := executes_account ds (by omega)
    0 (by omega) .r4 h1 hf hs hb (by rw [arity]; exact count) ok
  rw [arity, List.take_zero] at ex
  refine ⟨img,setRegFn u 4 (addr 8),loaded,h0,hro,v0,rfl,v6,v7,v10.trans hf,?_,?_⟩
  · intro i hi
    simpa only [Nat.zero_add] using saved_pointer stack 0 8 ds i (by omega) (by omega) hs
  · intro cu
    have run := ex img.words.toArray 0 cu
      (by rw [Nat.zero_add, List.length_append, cursor_length 8 (by decide)]; decide) enc
    simp only [Nat.zero_add, List.length_append, List.length_cons, List.length_nil,
      cursor_length 8 (by decide), Nat.reduceMul, Nat.reduceAdd,
      show SbpfReg.r4.mounted = 4 by rfl, show skipRecords 8 [] = 8 by rfl] at run
    rw [h0]
    exact run

private theorem entry_rejection {elf b stack : ByteArray} {r : Regs}
    (built : compileBonsaiVault = some elf)
    (reject : Returns (agaveCursor 8 ++ []) r b stack (agaveStatusInvalidAccountData,b)) :
    ∃ img, loadStrictSbpfV3 elf = some img ∧ img.entryPc = 0 ∧ img.rodataBytes.size = 0 ∧
      ∀ cu, 137 ≤ cu → runVault cu (vaultState img.words.toArray img.entryPc cu r b stack) =
        some (agaveStatusInvalidAccountData,b) := by
  obtain ⟨img,loaded,h0,hro,enc⟩ := image_prefix built
  refine ⟨img,loaded,h0,hro,?_⟩
  intro cu hc
  rw [h0]
  rw [List.append_nil] at reject
  have len : (agaveCursor 8).length = 137 := by rw [cursor_length 8 (by decide)]
  apply reject _ _ _ (by omega) (by omega)
  intro j i h
  have hj := (List.getElem?_eq_some_iff.mp h).choose
  exact enc j i (by rw [List.getElem?_append_left hj,h])

/-- The full executable rejects unexpected account counts before reading
any marker. It needs just the count word, independent of the suffix size. -/
theorem compiledBonsaiVault_rejects_count {elf b stack : ByteArray} {r : Regs}
    (built : compileBonsaiVault = some elf) (h1 : r 1 = inputRegionStart)
    (hb : 8 ≤ b.size) (count : loadLE64 b 0 8 ≠ 8) :
    ∃ img, loadStrictSbpfV3 elf = some img ∧ img.entryPc = 0 ∧ img.rodataBytes.size = 0 ∧
      ∀ cu, 137 ≤ cu → runVault cu (vaultState img.words.toArray img.entryPc cu r b stack) =
        some (agaveStatusInvalidAccountData,b) :=
  entry_rejection built (rejects_count 8 (by decide) h1 hb count)

/-- The first duplicate, in any position, halts the loaded vault with no
input mutation. No later account or instruction bytes need to be present. -/
theorem compiledBonsaiVault_rejects_duplicate {elf b stack : ByteArray} {r : Regs}
    (built : compileBonsaiVault = some elf) (ds : List Nat) (early : ds.length < 8)
    (h1 : r 1 = inputRegionStart) (hf : r 10 = stackRegionStart + 4096)
    (hs : 4096 ≤ stack.size) (hb : 8 ≤ b.size) (count : loadLE64 b 0 8 = 8)
    (ok : Headers b 8 ds) (tag : skipRecords 8 ds + 1 ≤ b.size)
    (dup : loadLE64 b (skipRecords 8 ds) 1 ≠ 255) :
    ∃ img, loadStrictSbpfV3 elf = some img ∧ img.entryPc = 0 ∧ img.rodataBytes.size = 0 ∧
      ∀ cu, 137 ≤ cu → runVault cu (vaultState img.words.toArray img.entryPc cu r b stack) =
        some (agaveStatusInvalidAccountData,b) :=
  entry_rejection built (rejects_record ds 8 (by decide) early h1 hf hs hb count ok tag
    (fun h => (dup h).elim))

/-- A forged high length is refused before rounding or adding it to r7. -/
theorem compiledBonsaiVault_rejects_high_length {elf b stack : ByteArray} {r : Regs}
    (built : compileBonsaiVault = some elf) (ds : List Nat) (early : ds.length < 8)
    (h1 : r 1 = inputRegionStart) (hf : r 10 = stackRegionStart + 4096)
    (hs : 4096 ≤ stack.size) (hb : 8 ≤ b.size) (count : loadLE64 b 0 8 = 8)
    (ok : Headers b 8 ds) (room : skipRecords 8 ds + 88 ≤ b.size)
    (large : 2^24 ≤ (loadLE64 b (skipRecords 8 ds + 80) 8).toNat) :
    ∃ img, loadStrictSbpfV3 elf = some img ∧ img.entryPc = 0 ∧ img.rodataBytes.size = 0 ∧
      ∀ cu, 137 ≤ cu → runVault cu (vaultState img.words.toArray img.entryPc cu r b stack) =
        some (agaveStatusInvalidAccountData,b) :=
  entry_rejection built (rejects_record ds 8 (by decide) early h1 hf hs hb count ok (by omega)
    (fun _ => ⟨room, large⟩))

/-- A complete v1 input, with arbitrary metadata and data. The cursor in
the *installed program* arrives at the serialized instruction length, so
an LDXDW at r7 is independent of how far the packet lies from r1. -/
theorem compiledBonsaiVault_serialized {elf stack : ByteArray} {r : Regs}
    (built : compileBonsaiVault = some elf) (rows : Rows) (arity : rows.length = 8)
    (ok : ValidRows rows) (ix trailer : ByteArray) (hi : ix.size ≤ 10*1024*1024)
    (h1 : r 1 = inputRegionStart) (hf : r 10 = stackRegionStart + 4096)
    (hs : 4096 ≤ stack.size) :
    let ds := lengths rows
    let b := parameters rows ix trailer
    ∃ img u, loadStrictSbpfV3 elf = some img ∧ img.entryPc = 0 ∧ img.rodataBytes.size = 0 ∧
      u 4 = addr 8 ∧ u 7 = addr (skipRecords 8 ds) ∧
      ((vaultMem b (saveAll stack 0 8 ds)).translate {} (u 7) 8 false).map
        (fun l => (vaultMem b (saveAll stack 0 8 ds)).load l 8) = some (UInt64.ofNat ix.size) ∧
      ∀ cu, runMachineSteps svmV3Machine 121
        (vaultState img.words.toArray 0 (cu+121) r b stack) =
          some (vaultState img.words.toArray 138 cu u b (saveAll stack 0 8 ds)) := by
  intro ds b
  have hn : ds.length = 8 := by simp only [ds,lengths,List.length_map,arity]
  have hb : b.size = skipRecords 8 ds + 8 + ix.size + trailer.size :=
    parameters_size rows ix trailer ok
  have cnt := count_field rows ix trailer (by omega)
  rw [arity] at cnt
  have headers := headers_parameters rows ok ix trailer
  obtain ⟨img,u,loaded,h0,hro,_,h4,_,h7,_,_,run⟩ :=
    compiledBonsaiVault_entry (b := b) built ds hn h1 hf hs (by omega) cnt headers
  rw [h0] at run
  refine ⟨img,u,loaded,h0,hro,h4,h7,?_,run⟩
  have room := trailer_fits ds ix.size (by omega) headers hi
  rw [h7, translate _ _ _ _ (by omega) (by omega), Option.map_some]
  exact congrArg some (instruction_field rows ix trailer ok hi)

end Aurora.Target.ChainPackage
end
