module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lift.MachineTable.Spirv
public import Aurora.Lift.MachineTable.DuplexRoundSpv

public section

namespace Aurora.Lift

@[expose] def duplexRoundCompKernel : Option SpirvScan :=
  scanSpirvWorkgroup duplexRoundWord duplexRoundSpv.size

-- Kernel evaluation uses structural list reads instead of constructing
-- dynamic index-bound proofs per lookup. Compiled code always indexes arrays.
private def structuralWord (i : Nat) : Nat :=
  if i < 4005 then
    let page := duplexRoundPages.toList[i / 256]?.getD #[]
    let row := page.toList[i / 16 % 16]?.getD #[]
    (row.toList[i % 16]?.getD 0).toNat
  else 0

private theorem duplexRoundWord_eq : duplexRoundWord = structuralWord := by
  funext i
  simp only [duplexRoundWord, duplexRoundSpv, Array.getElem?_ofFn, structuralWord,
    Array.getElem?_toList, duplexRoundWordCount_eq]
  split <;> rfl

-- Instruction-aligned checkpoints keep each reduction within 64 instructions.
-- The prefix theorem joins them without re-evaluating the preceding words.
private theorem spvChunk0 :
    advanceSpirv structuralWord 4005 64 5 ⟨0, 0, 0, 0, 0, [], false, [], [], 0, 0⟩ =
    some (286, ⟨4, 1, 0, 0, 0, [], false, [], [], 0, 0⟩) := by decide +kernel

private theorem spvChunk1 :
    advanceSpirv structuralWord 4005 64 286 ⟨4, 1, 0, 0, 0, [], false, [], [], 0, 0⟩ =
    some (541, ⟨4, 1, 0, 0, 0, [], false, [], [], 0, 0⟩) := by decide +kernel

private theorem spvChunk2 :
    advanceSpirv structuralWord 4005 64 541 ⟨4, 1, 0, 0, 0, [], false, [], [], 0, 0⟩ =
    some (826, ⟨4, 1, 689, 8, 0, [120], false, [], [], 0, 0⟩) := by decide +kernel

private theorem spvChunk3 :
    advanceSpirv structuralWord 4005 64 826 ⟨4, 1, 689, 8, 0, [120], false, [], [], 0, 0⟩ =
    some (1118, ⟨4, 1, 689, 8, 0, [120], false, [], [], 0, 0⟩) := by decide +kernel

private theorem spvChunk4 :
    advanceSpirv structuralWord 4005 64 1118 ⟨4, 1, 689, 8, 0, [120], false, [], [], 0, 0⟩ =
    some (1353, ⟨4, 1, 689, 8, 688, [120], true, [4], [], 7, 5⟩) := by decide +kernel

private theorem spvChunk5 :
    advanceSpirv structuralWord 4005 64 1353 ⟨4, 1, 689, 8, 688, [120], true, [4], [], 7, 5⟩ =
    some (1594, ⟨4, 1, 689, 8, 688, [120], true, [4], [], 23, 15⟩) := by decide +kernel

private theorem spvChunk6 :
    advanceSpirv structuralWord 4005 64 1594 ⟨4, 1, 689, 8, 688, [120], true, [4], [], 23, 15⟩ =
    some (1855, ⟨4, 1, 689, 8, 688, [120], true, [4], [34], 42, 19⟩) := by decide +kernel

private theorem spvChunk7 :
    advanceSpirv structuralWord 4005 64 1855 ⟨4, 1, 689, 8, 688, [120], true, [4], [34], 42, 19⟩ =
    some (2090, ⟨4, 1, 689, 8, 688, [120], true, [4], [37, 34], 57, 28⟩) := by decide +kernel

private theorem spvChunk8 :
    advanceSpirv structuralWord 4005 64 2090 ⟨4, 1, 689, 8, 688, [120], true, [4], [37, 34], 57, 28⟩ =
    some (2313, ⟨4, 1, 689, 8, 688, [120], true, [4], [37, 34], 72, 35⟩) := by decide +kernel

private theorem spvChunk9 :
    advanceSpirv structuralWord 4005 64 2313 ⟨4, 1, 689, 8, 688, [120], true, [4], [37, 34], 72, 35⟩ =
    some (2536, ⟨4, 1, 689, 8, 688, [120], true, [13, 4], [37, 34], 87, 43⟩) := by decide +kernel

private theorem spvChunk10 :
    advanceSpirv structuralWord 4005 64 2536 ⟨4, 1, 689, 8, 688, [120], true, [13, 4], [37, 34], 87, 43⟩ =
    some (2786, ⟨4, 1, 689, 8, 688, [120], true, [21, 13, 4], [37, 34], 100, 45⟩) := by decide +kernel

private theorem spvChunk11 :
    advanceSpirv structuralWord 4005 64 2786 ⟨4, 1, 689, 8, 688, [120], true, [21, 13, 4], [37, 34], 100, 45⟩ =
    some (3012, ⟨4, 1, 689, 8, 688, [120], true, [21, 13, 4], [13, 37, 34], 113, 54⟩) := by decide +kernel

private theorem spvChunk12 :
    advanceSpirv structuralWord 4005 64 3012 ⟨4, 1, 689, 8, 688, [120], true, [21, 13, 4], [13, 37, 34], 113, 54⟩ =
    some (3233, ⟨4, 1, 689, 8, 688, [120], true, [21, 13, 4], [13, 13, 37, 34], 126, 65⟩) := by decide +kernel

private theorem spvChunk13 :
    advanceSpirv structuralWord 4005 64 3233 ⟨4, 1, 689, 8, 688, [120], true, [21, 13, 4], [13, 13, 37, 34], 126, 65⟩ =
    some (3482, ⟨4, 1, 689, 8, 688, [120], true, [26, 21, 13, 4], [13, 13, 37, 34], 142, 69⟩) := by decide +kernel

private theorem spvChunk14 :
    advanceSpirv structuralWord 4005 64 3482 ⟨4, 1, 689, 8, 688, [120], true, [26, 21, 13, 4], [13, 13, 37, 34], 142, 69⟩ =
    some (3699, ⟨4, 1, 689, 8, 688, [120], true, [30, 26, 21, 13, 4], [21, 13, 13, 37, 34], 156, 77⟩) := by decide +kernel

private theorem spvChunk15 :
    advanceSpirv structuralWord 4005 64 3699 ⟨4, 1, 689, 8, 688, [120], true, [30, 26, 21, 13, 4], [21, 13, 13, 37, 34], 156, 77⟩ =
    some (3923, ⟨4, 1, 689, 8, 688, [120], true, [37, 34, 30, 26, 21, 13, 4], [30, 30, 26, 21, 13, 13, 37, 34], 168, 90⟩) := by decide +kernel

private theorem spvChunk16 :
    advanceSpirv structuralWord 4005 26 3923 ⟨4, 1, 689, 8, 688, [120], true, [37, 34, 30, 26, 21, 13, 4], [30, 30, 26, 21, 13, 13, 37, 34], 168, 90⟩ =
    some (4005, ⟨4, 1, 689, 8, 688, [120], true, [37, 34, 30, 26, 21, 13, 4], [30, 30, 30, 26, 21, 13, 13, 37, 34], 173, 96⟩) := by decide +kernel

/-- The binary has one compute invocation per workgroup. The 173 loads and
96 stores are actual instruction counts. No claim is made about simultaneous
dispatches or races on storage buffers across distinct workgroups. -/
theorem duplex_round_comp_drf_verified :
    ∃ s, duplexRoundCompKernel = some s ∧ s.loads = 173 ∧ s.stores = 96 ∧ s.localSize = 1 ∧
      ∀ x y : SpirvOp, x.lane < s.localSize → y.lane < s.localSize → spirvOpsConflict x y = false := by
  have h : duplexRoundCompKernel = some
      { entry := 4, localSize := 1, sizeId := 689, uintId := 8, uint3Id := 688, ones := [120],
        sizeChecked := true, functions := [37, 34, 30, 26, 21, 13, 4],
        calls := [30, 30, 30, 26, 21, 13, 13, 37, 34], loads := 173, stores := 96 } := by
    unfold duplexRoundCompKernel scanSpirvWorkgroup
    rw [duplexRoundSpv_size, duplexRoundWord_eq, ite_eq_left (by rfl)]
    refine (scanSpirvWords_prefix _ _ 3941 _ _ _ _ _ spvChunk0).trans ?_
    refine (scanSpirvWords_prefix _ _ 3877 _ _ _ _ _ spvChunk1).trans ?_
    refine (scanSpirvWords_prefix _ _ 3813 _ _ _ _ _ spvChunk2).trans ?_
    refine (scanSpirvWords_prefix _ _ 3749 _ _ _ _ _ spvChunk3).trans ?_
    refine (scanSpirvWords_prefix _ _ 3685 _ _ _ _ _ spvChunk4).trans ?_
    refine (scanSpirvWords_prefix _ _ 3621 _ _ _ _ _ spvChunk5).trans ?_
    refine (scanSpirvWords_prefix _ _ 3557 _ _ _ _ _ spvChunk6).trans ?_
    refine (scanSpirvWords_prefix _ _ 3493 _ _ _ _ _ spvChunk7).trans ?_
    refine (scanSpirvWords_prefix _ _ 3429 _ _ _ _ _ spvChunk8).trans ?_
    refine (scanSpirvWords_prefix _ _ 3365 _ _ _ _ _ spvChunk9).trans ?_
    refine (scanSpirvWords_prefix _ _ 3301 _ _ _ _ _ spvChunk10).trans ?_
    refine (scanSpirvWords_prefix _ _ 3237 _ _ _ _ _ spvChunk11).trans ?_
    refine (scanSpirvWords_prefix _ _ 3173 _ _ _ _ _ spvChunk12).trans ?_
    refine (scanSpirvWords_prefix _ _ 3109 _ _ _ _ _ spvChunk13).trans ?_
    refine (scanSpirvWords_prefix _ _ 3045 _ _ _ _ _ spvChunk14).trans ?_
    refine (scanSpirvWords_prefix _ _ 2981 _ _ _ _ _ spvChunk15).trans ?_
    refine (scanSpirvWords_prefix _ _ 2955 _ _ _ _ _ spvChunk16).trans ?_
    rfl
  exact ⟨_, h, rfl, rfl, scanSpirvWorkgroup_drf duplexRoundWord duplexRoundSpv.size _ h⟩

/-- Reject a changed local size, Workgroup storage and a truncated instruction. -/
theorem duplex_round_invalid_workgroups :
    scanSpirvWorkgroup (fun i => if i == 36 then 2 else duplexRoundWord i) 4005 = none ∧
    scanSpirvInstruction (fun _ => 4) 4 59 {} = none ∧
    scanSpirvWorkgroup duplexRoundWord 38 = none ∧
    checkSpirvSimtDrf { name := "racy_test.comp", workgroupSize := 2,
                         ops := [.wgStore 0 4, .wgLoad 1 4] } = false := by
  rw [duplexRoundWord_eq]
  exact ⟨rfl, rfl, rfl, rfl⟩

end Aurora.Lift

end
