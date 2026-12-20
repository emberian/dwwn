module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aul4.Translation.HoistedTlb

public section
namespace Aul4

/-! ### 3.2c RISC-V `Sv39` Architectural Completeness (`isCanonicalSv39Vaddr`, `Sv39PteFlags`, `walkSv39Arch`) -/

/-- Architectural `Sv39` radix walk helper enforcing `V/R/W/X/U/A/D` and superpage alignment. -/
@[expose] def walkSv39ArchLevels (mem : PhysMem) (vpn : Nat)
    (isUserMode sumBit isStore : Bool) :
    List Nat → Nat → Option PageTranslation × List Nat
  | [], _ => (none, [])
  | w :: rest, tableBase =>
    let remBits := sumLevelBits rest
    let idx := (vpn / (2 ^ remBits)) % (2 ^ w)
    let pteAddr := tableBase + idx * 8
    let raw := mem pteAddr
    let flags := Sv39PteFlags.decode raw
    let ppn := (raw.toNat / 1024) % 17592186044416
    if !(sv39ReservedClear raw && flags.isWellFormed) then
      (none, [pteAddr])
    else if flags.isLeaf then
      if decide (ppn % (2 ^ remBits) = 0) && flags.permitsAccess isUserMode sumBit isStore then
        let pagePpn := ppn + (vpn % (2 ^ remBits))
        (some { physPageBase := pagePpn * 4096
                permR        := flags.permitsAccess isUserMode sumBit false
                permW        := flags.permitsAccess isUserMode sumBit true
                permX        := flags.permitsAccess isUserMode sumBit false false true }, [pteAddr])
      else
        (none, [pteAddr])
    else
      let sub := walkSv39ArchLevels mem vpn isUserMode sumBit isStore rest (ppn * 4096)
      (sub.1, pteAddr :: sub.2)

/-- Full RISC-V `Sv39` architectural walker: checks canonical sign-extension and root alignment
before any PTE reads, then walks `[9, 9, 9]` enforcing reserved bits `[63:54] = 0`,
`V`, reserved `R=0 ∧ W=1`, `U`/`SUM` privilege, and hardware fault-on-clear `A`/`D` bits. -/
@[expose] def walkSv39Arch (root : Nat) (mem : PhysMem) (vaddr : UInt64)
    (isUserMode sumBit isStore : Bool) : Option PageTranslation × List Nat :=
  if !(isCanonicalSv39Vaddr vaddr && sv39Spec.rootFits root) then
    (none, [])
  else
    let vpn := (vaddr.toNat / 4096) % 134217728
    walkSv39ArchLevels mem vpn isUserMode sumBit isStore sv39Spec.levelBits root

/-- Locate the physical address of the resolved aligned leaf PTE reached by an `Sv39` walk
(independent of privilege/`A`/`D` rejection). -/
@[expose] def walkSv39LeafAddrLevels (mem : PhysMem) (vpn : Nat) :
    List Nat → Nat → Option Nat
  | [], _ => none
  | w :: rest, tableBase =>
    let remBits := sumLevelBits rest
    let idx := (vpn / (2 ^ remBits)) % (2 ^ w)
    let pteAddr := tableBase + idx * 8
    let raw := mem pteAddr
    let flags := Sv39PteFlags.decode raw
    let ppn := (raw.toNat / 1024) % 17592186044416
    if !(sv39ReservedClear raw && flags.isWellFormed) then
      none
    else if flags.isLeaf then
      if decide (ppn % (2 ^ remBits) = 0) then some pteAddr else none
    else
      walkSv39LeafAddrLevels mem vpn rest (ppn * 4096)

@[expose] def walkSv39LeafAddr (root : Nat) (mem : PhysMem) (vaddr : UInt64) : Option Nat :=
  if !(isCanonicalSv39Vaddr vaddr && sv39Spec.rootFits root) then
    none
  else
    let vpn := (vaddr.toNat / 4096) % 134217728
    walkSv39LeafAddrLevels mem vpn sv39Spec.levelBits root

/-- **Canonical-Address Pre-Walk Fault (`nonCanonical_sv39_vaddr_faults_before_walk`):**
Any virtual address whose bits `[63:39]` fail to sign-extend bit `38` faults immediately with
**zero** page-table reads (`reads = []`). -/
theorem nonCanonical_sv39_vaddr_faults_before_walk
    (root : Nat) (mem : PhysMem) (vaddr : UInt64)
    (isUserMode sumBit isStore : Bool)
    (hNonCan : isCanonicalSv39Vaddr vaddr = false) :
    walkSv39Arch root mem vaddr isUserMode sumBit isStore = (none, []) := by
  simp [walkSv39Arch, hNonCan]

private theorem walkSv39ArchLevels_some_implies_leaf (mem : PhysMem) (vpn : Nat)
    (isUserMode sumBit isStore : Bool) :
    (levels : List Nat) → (tableBase : Nat) →
    (pt : PageTranslation) → (reads : List Nat) →
    walkSv39ArchLevels mem vpn isUserMode sumBit isStore levels tableBase = (some pt, reads) →
    ∃ leafAddr,
      walkSv39LeafAddrLevels mem vpn levels tableBase = some leafAddr ∧
      leafAddr ∈ reads ∧
      let f := Sv39PteFlags.decode (mem leafAddr)
      f.isWellFormed = true ∧ f.isLeaf = true ∧
      f.permitsAccess isUserMode sumBit isStore = true
  | [], _, _, _, h => by cases h
  | w :: rest, tableBase, pt, reads, h => by
    unfold walkSv39ArchLevels at h
    dsimp only at h
    let remBits := sumLevelBits rest
    let idx := (vpn / (2 ^ remBits)) % (2 ^ w)
    let pteAddr := tableBase + idx * 8
    let raw := mem pteAddr
    let flags := Sv39PteFlags.decode raw
    let ppn := (raw.toNat / 1024) % 17592186044416
    cases hWf : (sv39ReservedClear raw && flags.isWellFormed) with
    | false =>
      simp only [flags, raw, pteAddr, idx, remBits] at hWf
      simp only [hWf, Bool.not_false, ↓reduceIte, Prod.mk.injEq] at h
      cases h.1
    | true =>
      simp only [flags, raw, pteAddr, idx, remBits] at hWf
      simp only [hWf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hLeaf : (Sv39PteFlags.decode (mem (tableBase + vpn / 2 ^ sumLevelBits rest % 2 ^ w * 8))).isLeaf with
      | true =>
        simp only [hLeaf, ↓reduceIte] at h
        cases hCond : (decide (((mem (tableBase + vpn / 2 ^ sumLevelBits rest % 2 ^ w * 8)).toNat / 1024 % 17592186044416) % 2 ^ sumLevelBits rest = 0) &&
            (Sv39PteFlags.decode (mem (tableBase + vpn / 2 ^ sumLevelBits rest % 2 ^ w * 8))).permitsAccess isUserMode sumBit isStore) with
        | false =>
          simp only [hCond, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
          cases h.1
        | true =>
          simp only [hCond, ↓reduceIte, Prod.mk.injEq] at h
          rcases Bool.and_eq_true_iff.mp hCond with ⟨hAl, hPerm⟩
          refine ⟨pteAddr, ?_, ?_, (Bool.and_eq_true_iff.mp hWf).2, hLeaf, hPerm⟩
          · unfold walkSv39LeafAddrLevels
            dsimp only
            simp only [hWf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLeaf, hAl]
            rfl
          · rw [← h.2]; exact .head _
      | false =>
        simp only [hLeaf, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
        have hSubEq :
            walkSv39ArchLevels mem vpn isUserMode sumBit isStore rest
              ((mem (tableBase + vpn / 2 ^ sumLevelBits rest % 2 ^ w * 8)).toNat / 1024 % 17592186044416 * 4096) =
            (some pt, (walkSv39ArchLevels mem vpn isUserMode sumBit isStore rest
              ((mem (tableBase + vpn / 2 ^ sumLevelBits rest % 2 ^ w * 8)).toNat / 1024 % 17592186044416 * 4096)).2) := by
          exact Prod.ext h.1 rfl
        obtain ⟨leafAddr, hSubLeaf, hSubMem, hF⟩ :=
          walkSv39ArchLevels_some_implies_leaf mem vpn isUserMode sumBit isStore rest _ pt _ hSubEq
        refine ⟨leafAddr, ?_, ?_, hF⟩
        · unfold walkSv39LeafAddrLevels
          dsimp only
          simp only [hWf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLeaf]
          exact hSubLeaf
        · rw [← h.2]; exact .tail _ hSubMem

theorem walkSv39Arch_some_implies_leaf_flags
    (root : Nat) (mem : PhysMem) (vaddr : UInt64)
    (isUserMode sumBit isStore : Bool) (pt : PageTranslation) (reads : List Nat)
    (hWalk : walkSv39Arch root mem vaddr isUserMode sumBit isStore = (some pt, reads)) :
    isCanonicalSv39Vaddr vaddr = true ∧
    ∃ leafAddr,
      walkSv39LeafAddr root mem vaddr = some leafAddr ∧
      leafAddr ∈ reads ∧
      let f := Sv39PteFlags.decode (mem leafAddr)
      f.isWellFormed = true ∧ f.isLeaf = true ∧
      f.permitsAccess isUserMode sumBit isStore = true := by
  unfold walkSv39Arch at hWalk
  cases hCan : (isCanonicalSv39Vaddr vaddr && sv39Spec.rootFits root) with
  | false =>
    simp only [hCan, Bool.not_false, ↓reduceIte, Prod.mk.injEq] at hWalk
    cases hWalk.1
  | true =>
    simp only [hCan, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hWalk
    obtain ⟨leafAddr, hLeaf, hMem, hFlags⟩ :=
      walkSv39ArchLevels_some_implies_leaf mem ((vaddr.toNat / 4096) % 134217728)
        isUserMode sumBit isStore sv39Spec.levelBits root pt reads hWalk
    refine ⟨(Bool.and_eq_true_iff.mp hCan).1, leafAddr, ?_, hMem, hFlags⟩
    unfold walkSv39LeafAddr
    simp only [hCan, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact hLeaf

/-- **Hardware Fault-on-Clear Dirty Bit (`sv39_store_faults_when_dirty_bit_clear`):**
Whenever `vaddr` resolves to a leaf PTE with `D = 0`, any store (`isStore = true`) unconditionally
faults under `walkSv39Arch` (regardless of privilege mode or `SUM`). -/
theorem sv39_store_faults_when_dirty_bit_clear
    (root : Nat) (mem : PhysMem) (vaddr : UInt64)
    (isUserMode sumBit : Bool) (leafAddr : Nat)
    (hLeaf : walkSv39LeafAddr root mem vaddr = some leafAddr)
    (hDirtyClear : (Sv39PteFlags.decode (mem leafAddr)).d = false) :
    (walkSv39Arch root mem vaddr isUserMode sumBit true).1 = none := by
  cases hW : walkSv39Arch root mem vaddr isUserMode sumBit true with
  | mk opt reads =>
    cases opt with
    | none => rfl
    | some pt =>
      obtain ⟨_, leafAddr', hLeaf', _, _, _, hPerm⟩ :=
        walkSv39Arch_some_implies_leaf_flags root mem vaddr isUserMode sumBit true pt reads hW
      rw [hLeaf] at hLeaf'
      injection hLeaf' with hEq
      subst hEq
      unfold Sv39PteFlags.permitsAccess at hPerm
      simp only [Bool.false_eq_true, ↓reduceIte, hDirtyClear, Bool.and_false] at hPerm

/-- **Hardware `U`-Bit Privilege Isolation (`sv39_user_mode_rejects_supervisor_page`):**
Whenever `vaddr` resolves to a supervisor leaf PTE (`U = 0`), any `U`-mode access
(`isUserMode = true`, load or store) unconditionally faults under `walkSv39Arch`. -/
theorem sv39_user_mode_rejects_supervisor_page
    (root : Nat) (mem : PhysMem) (vaddr : UInt64)
    (sumBit isStore : Bool) (leafAddr : Nat)
    (hLeaf : walkSv39LeafAddr root mem vaddr = some leafAddr)
    (hSupPage : (Sv39PteFlags.decode (mem leafAddr)).u = false) :
    (walkSv39Arch root mem vaddr true sumBit isStore).1 = none := by
  cases hW : walkSv39Arch root mem vaddr true sumBit isStore with
  | mk opt reads =>
    cases opt with
    | none => rfl
    | some pt =>
      obtain ⟨_, leafAddr', hLeaf', _, _, _, hPerm⟩ :=
        walkSv39Arch_some_implies_leaf_flags root mem vaddr true sumBit isStore pt reads hW
      rw [hLeaf] at hLeaf'
      injection hLeaf' with hEq
      subst hEq
      unfold Sv39PteFlags.permitsAccess at hPerm
      simp only [↓reduceIte, hSupPage, Bool.false_and] at hPerm
      cases hPerm

/-- Concrete architectural `Sv39` witness verifying canonical sign-extension, `D=0` store fault
(while load succeeds), and `U=0` U-mode rejection (while S-mode succeeds). -/
theorem sv39_arch_flags_and_canonical_witness :
    let nonCanVaddr : UInt64 := 0x0000004000000000
    let userCleanRoPte : UInt64 :=
      Sv39PteFlags.encodePteWord ⟨true, true, true, false, true, false, true, false⟩ 0x30
    let supPagePte : UInt64 :=
      Sv39PteFlags.encodePteWord ⟨true, true, true, false, false, false, true, true⟩ 0x31
    let ptrPte (ppn : Nat) : UInt64 :=
      Sv39PteFlags.encodePteWord ⟨true, false, false, false, false, false, false, false⟩ ppn
    let mem : PhysMem := fun a =>
      if a = 0x20000 then ptrPte 0x21
      else if a = 0x21000 then ptrPte 0x22
      else if a = 0x22000 then userCleanRoPte
      else if a = 0x22008 then supPagePte
      else 0
    isCanonicalSv39Vaddr nonCanVaddr = false ∧
    walkSv39Arch 0x20000 mem nonCanVaddr true false false = (none, []) ∧
    (walkSv39Arch 0x20000 mem 0x0 true false false).1.isSome = true ∧
    (walkSv39Arch 0x20000 mem 0x0 true false true).1 = none ∧
    (walkSv39Arch 0x20000 mem 0x1000 false false true).1.isSome = true ∧
    (walkSv39Arch 0x20000 mem 0x1000 true false false).1 = none := by
  decide

/-! ### 3.3 Concrete 15-Read `Sv39 × Sv39x4` Fixture & Self-Modifying PTE Sharpness Witness -/

/-- Build a concrete `Sv39 × Sv39x4` 2-stage memory image where:
- `G`-stage (`Sv39x4`, 3 levels: root `0x10000`, L1 `0x14000`, L0 `0x15000`) identity-maps guest
  the VS table and data frames with U, A and D set;
- `VS`-stage (`Sv39`, 3 levels: root `0x20000`, L1 `0x21000`, L0 `0x22000`) maps guest virtual
  page `vpn = 0` (`vaddr = 0x0000 .. 0x0fff`) to guest data page `0x30000` (`ppn = 0x30`), holding `0xfeedbeef`. -/
@[expose] def sampleTwoStageMem : PhysMem := fun paddr =>
  -- G-stage root (0x10000, index 0 -> L1 at PPN 0x14)
  if paddr = 0x10000 then DecodedPte.encode { valid := true, permR := false, permW := false, permX := false, ppn := 0x14 }
  -- G-stage L1 (0x14000, index 0 -> L0 at PPN 0x15)
  else if paddr = 0x14000 then DecodedPte.encode { valid := true, permR := false, permW := false, permX := false, ppn := 0x15 }
  -- G-stage L0 identity leaves for PPNs 0x20, 0x21, 0x22 (VS tables) and 0x30 (guest data frame)
  else if paddr = 0x15000 + 0x20 * 8 then DecodedPte.encode { valid := true, permR := true, permW := true, permX := false, ppn := 0x20 }
  else if paddr = 0x15000 + 0x21 * 8 then DecodedPte.encode { valid := true, permR := true, permW := true, permX := false, ppn := 0x21 }
  else if paddr = 0x15000 + 0x22 * 8 then DecodedPte.encode { valid := true, permR := true, permW := true, permX := false, ppn := 0x22 }
  else if paddr = 0x15000 + 0x30 * 8 then DecodedPte.encode { valid := true, permR := true, permW := true, permX := false, ppn := 0x30 }
  else if paddr = 0x15000 + 0x31 * 8 then DecodedPte.encode { valid := true, permR := true, permW := true, permX := false, ppn := 0x31 }
  -- VS-stage root (0x20000 -> L1 at PPN 0x21), L1 (0x21000 -> L0 at PPN 0x22), L0 (0x22000 -> data PPN 0x30)
  else if paddr = 0x20000 then DecodedPte.encode { valid := true, permR := false, permW := false, permX := false, ppn := 0x21 }
  else if paddr = 0x21000 then DecodedPte.encode { valid := true, permR := false, permW := false, permX := false, ppn := 0x22 }
  else if paddr = 0x22000 then DecodedPte.encode { valid := true, permR := true, permW := true, permX := false, ppn := 0x30 }
  -- VS-stage identity mapping for PTE self-modification witness (`vpn = 0x22 -> PPN 0x22`)
  else if paddr = 0x22000 + 0x22 * 8 then DecodedPte.encode { valid := true, permR := true, permW := true, permX := false, ppn := 0x22 }
  -- Data payloads at physical frames 0x30000 and 0x31000
  else if paddr = 0x30008 then 0xfeedbeef
  else if paddr = 0x31008 then 0xcafebabe
  else 0

/-- Concrete `Sv39 × Sv39x4` hardware walk witness: translating `vpn = 0` performs **all 15 PTE reads**
(`4 + 4 + 7 = 15`) and resolves `vaddr = 8` to host physical address `0x30008` (`0xfeedbeef`). -/
theorem sv39_sv39x4_fifteen_pte_reads_witness :
    let trace := walkTwoStagePageTrace sv39Spec sv39x4Spec 0x20000 0x10000 sampleTwoStageMem 0
    trace.2.length = 15 ∧
    walkTwoStage sv39Spec sv39x4Spec 0x20000 0x10000 sampleTwoStageMem 8 =
      some (0x30008, { physPageBase := 0x30000, permR := true, permW := true, permX := false }) ∧
    sampleTwoStageMem 0x30008 = 0xfeedbeef := by
  decide

theorem twoStage_noncanonical_zero_reads :
    walkTwoStagePageTrace sv39Spec sv39x4Spec 0x20000 0x10000 sampleTwoStageMem
      ((2^39 + 8) / 4096) = (none, []) ∧
    walkTwoStage sv39Spec sv39x4Spec 0x20000 0x10000 sampleTwoStageMem (2^39 + 8) = none := by
  decide

/-- Misalignment and a root that would wrap when selecting index 1 must
fault before any read. The adjacent aligned boundary cases still fit. -/
theorem sv39_root_faults :
    let run := fun vs g vpn => walkTwoStagePageTrace sv39Spec sv39x4Spec vs g sampleTwoStageMem vpn
    run 0x20008 0x10000 0 = (none, []) ∧
    run 0x20000 0x11000 0 = (none, []) ∧
    run 0xfffffffffffffff8 0x10000 (2^18) = (none, []) ∧
    run 0x40000000 0xfffffffffffffff8 0 = (none, []) ∧
    run 0x20000 (2^64) 0 = (none, []) ∧
    walkSv39Arch 0x20008 sampleTwoStageMem 0 true false false = (none, []) ∧
    walkOneStagePageTrace sv39x4Spec 0x11000 sampleTwoStageMem 0 = (none, []) ∧
    sv39Spec.rootFits 0xfffffffffffff000 = true ∧
    sv39x4Spec.rootFits 0xffffffffffffc000 = true := by decide

/-- Perturb a valid encoding at bit 55. An invalid pointer stops before
descending, and neither a VS nor a G leaf can hide the bit in a PPN mask. -/
theorem sv39_reserved_bit_faults :
    let taint := fun addr =>
      writeMem sampleTwoStageMem addr (sampleTwoStageMem addr ||| 0x80000000000000)
    let run := fun addr => walkTwoStagePageTrace sv39Spec sv39x4Spec 0x20000 0x10000 (taint addr) 0
    run 0x10000 = (none, [0x10000]) ∧
    run 0x20000 = (none, [0x10000, 0x14000, 0x15100, 0x20000]) ∧
    (run 0x22000).1 = none ∧ (run 0x15180).1 = none ∧
    walkSv39Arch 0x20000 (taint 0x22000) 0 true false false =
      (none, [0x20000, 0x21000, 0x22000]) ∧
    walkSv39LeafAddr 0x20000 (taint 0x22000) 0 = none := by decide

theorem twoStage_leaf_faults :
    let run := fun (vs : RadixWalkSpec) (addr : Nat) (pte : UInt64) =>
      walkTwoStage vs sv39x4Spec 0x20000 0x10000 (writeMem sampleTwoStageMem addr pte) 8
    run sv39Spec 0x22000 0xc097 = none ∧
    run sv39Spec 0x22000 0xc059 = none ∧
    (run { sv39Spec with mxr := true } 0x22000 0xc059).isSome = true ∧
    run { sv39Spec with access := .store } 0x22000 0xc057 = none ∧
    run sv39Spec 0x15180 0xc0c7 = none ∧
    run sv39Spec 0x15100 0x80c7 = none := by
  decide

theorem clean_page_load_then_store_faults :
    let mem := writeMem sampleTwoStageMem 0x22000 0xc057
    let ops := [RegionOp.load 8, .store 8 0]
    let lut := buildHoistedTlbLut sv39Spec sv39x4Spec 0x20000 0x10000 mem ops
    (execHoistedTlb sv39Spec lut mem [] [.load 8]).map Prod.snd = some [0xfeedbeef] ∧
    (execHoistedTlb sv39Spec lut mem [] ops).isNone = true ∧
    (execFullTwoStageWalk sv39Spec sv39x4Spec 0x20000 0x10000 mem [] ops).isNone = true ∧
    (execFullTwoStageWalk { sv39Spec with access := .store } sv39x4Spec
      0x20000 0x10000 mem [] [.load 8]).map Prod.snd = some [0xfeedbeef] := by
  decide

theorem twoStage_store_overlap_rejected :
    ¬ StoresDisjointFromPtes sv39Spec sv39x4Spec 0x20000 0x10000 sampleTwoStageMem
      [.store 0x22004 0] := by
  intro h
  exact h 0x22004 0 0x22004 ⟨0x22000, true, true, false⟩ (.head _) (by decide) rfl
    ⟨0, 0x22000, by decide, by decide, by decide, by decide⟩

/-- **Sharpness Witness (`self_modifying_pte_store_diverges_without_rewalk`):**
If a region omits the `StoresDisjointFromPtes` check and overwrites its own active `VS` leaf PTE
at `0x22000` (`ppn := 0x30 ↦ 0x31`) without a fence/re-walk, unguarded `execHoistedTlb` loads the
stale page (`0xfeedbeef` from `0x30008`) whereas `execFullTwoStageWalk` loads the newly remapped
page (`0xcafebabe` from `0x31008`) — proving `StoresDisjointFromPtes` is strictly necessary! -/
theorem self_modifying_pte_store_diverges_without_rewalk :
    let newLeafPte := DecodedPte.encode
      { valid := true, permR := true, permW := true, permX := false, ppn := 0x31 }
    let ops : List RegionOp := [.store 0x22000 newLeafPte, .load 8]
    let tlbLut := buildHoistedTlbLut sv39Spec sv39x4Spec 0x20000 0x10000 sampleTwoStageMem ops
    (execHoistedTlb sv39Spec tlbLut sampleTwoStageMem [] ops).map Prod.snd = some [0xfeedbeef] ∧
    (execFullTwoStageWalk sv39Spec sv39x4Spec 0x20000 0x10000 sampleTwoStageMem [] ops).map Prod.snd =
      some [0xcafebabe] := by
  decide

/-- Closed concrete witness establishing `NoFenceIn` for a fence-free load/store region. -/
theorem noFenceIn_sample_witness : NoFenceIn [.load 8, .store 16 0x12345678, .load 16] := by
  intro op hMem
  rcases List.mem_cons.mp hMem with rfl | h1
  · rfl
  · rcases List.mem_cons.mp h1 with rfl | h2
    · rfl
    · rcases List.mem_cons.mp h2 with rfl | h3
      · rfl
      · cases h3

/-- Closed positive witness establishing `pteFootprint` at the `G`-stage root PTE (`0x10000`). -/
theorem pteFootprint_sample_witness :
    pteFootprint sv39Spec sv39x4Spec 0x20000 0x10000 sampleTwoStageMem 0x10000 :=
  ⟨0, 0x10000, by decide, by decide, by decide, by decide⟩

private theorem sampleTwoStageMem_eq_zero_of_ne (paddr : Nat)
    (h1 : paddr ≠ 0x10000) (h2 : paddr ≠ 0x14000)
    (h3 : paddr ≠ 0x15000 + 0x20 * 8) (h4 : paddr ≠ 0x15000 + 0x21 * 8)
    (h5 : paddr ≠ 0x15000 + 0x22 * 8) (h6 : paddr ≠ 0x15000 + 0x30 * 8)
    (h7 : paddr ≠ 0x15000 + 0x31 * 8)
    (h8 : paddr ≠ 0x20000) (h9 : paddr ≠ 0x21000) (h10 : paddr ≠ 0x22000)
    (h11 : paddr ≠ 0x22000 + 0x22 * 8)
    (h12 : paddr ≠ 0x30008) (h13 : paddr ≠ 0x31008) :
    sampleTwoStageMem paddr = 0 := by
  unfold sampleTwoStageMem
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, ↓reduceIte]

private theorem sampleTwoStageMem_zero_of_lt (paddr : Nat)
    (h1 : paddr ≠ 0x10000) (h2 : paddr < 0x14000) :
    sampleTwoStageMem paddr = 0 :=
  sampleTwoStageMem_eq_zero_of_ne paddr h1 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem sampleTwoStageMem_zero_l1 (paddr : Nat)
    (h1 : paddr ≠ 0x14000) (h2 : 0x14000 ≤ paddr) (h3 : paddr < 0x15000) :
    sampleTwoStageMem paddr = 0 :=
  sampleTwoStageMem_eq_zero_of_ne paddr (by omega) h1 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem sampleTwoStageMem_zero_vs0 (paddr : Nat)
    (h1 : paddr ≠ 0x20000) (h2 : 0x20000 ≤ paddr) (h3 : paddr < 0x21000) :
    sampleTwoStageMem paddr = 0 :=
  sampleTwoStageMem_eq_zero_of_ne paddr (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) h1 (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem sampleTwoStageMem_zero_vs1 (paddr : Nat)
    (h1 : paddr ≠ 0x21000) (h2 : 0x21000 ≤ paddr) (h3 : paddr < 0x22000) :
    sampleTwoStageMem paddr = 0 :=
  sampleTwoStageMem_eq_zero_of_ne paddr (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) h1 (by omega) (by omega) (by omega) (by omega)

private theorem mem_walkOneStageLevels_cons (policy : RadixWalkSpec) (pageOff pteShift : Nat) (mem : PhysMem)
    (vpn w : Nat) (rest : List Nat) (tableBase paddr : Nat)
    (hIn : paddr ∈ (walkOneStageLevels policy pageOff pteShift mem vpn (w :: rest) tableBase).2) :
    let remBits := sumLevelBits rest
    let idx := (vpn / 2 ^ remBits) % 2 ^ w
    let pteAddr := tableBase + idx * 2 ^ pteShift
    let pte := DecodedPte.decodeAt policy rest (mem pteAddr)
    paddr = pteAddr ∨
      (pte.isWellFormed = true ∧ pte.isLeaf = false ∧
        paddr ∈ (walkOneStageLevels (policy.descend pte) pageOff pteShift mem vpn rest (pte.ppn * 2 ^ pageOff)).2) := by
  dsimp only [walkOneStageLevels] at hIn
  cases hWf : (DecodedPte.decodeAt policy rest (mem (tableBase + vpn / 2 ^ sumLevelBits rest % 2 ^ w * 2 ^ pteShift))).isWellFormed with
  | false =>
    simp only [hWf, Bool.not_false, ↓reduceIte] at hIn
    exact Or.inl (List.mem_singleton.mp hIn)
  | true =>
    simp only [hWf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hIn
    cases hLeaf : (DecodedPte.decodeAt policy rest (mem (tableBase + vpn / 2 ^ sumLevelBits rest % 2 ^ w * 2 ^ pteShift))).isLeaf with
    | true =>
      simp only [hLeaf, ↓reduceIte] at hIn
      cases hAl : decide ((DecodedPte.decodeAt policy rest (mem (tableBase + vpn / 2 ^ sumLevelBits rest % 2 ^ w * 2 ^ pteShift))).ppn % 2 ^ sumLevelBits rest = 0) with
      | true =>
        simp only [hAl, ↓reduceIte] at hIn
        exact Or.inl (List.mem_singleton.mp hIn)
      | false =>
        simp only [hAl, Bool.false_eq_true, ↓reduceIte] at hIn
        exact Or.inl (List.mem_singleton.mp hIn)
    | false =>
      simp only [hLeaf, Bool.false_eq_true, ↓reduceIte] at hIn
      rcases List.mem_cons.mp hIn with rfl | hSub
      · exact Or.inl rfl
      · exact Or.inr ⟨hWf, hLeaf, hSub⟩

private theorem mem_walkTwoStageLevels_cons (vsSpec gSpec : RadixWalkSpec) (gRoot : Nat)
    (mem : PhysMem) (vpn w : Nat) (rest : List Nat) (vsTableGpa paddr : Nat)
    (hIn : paddr ∈ (walkTwoStageLevels vsSpec gSpec gRoot mem vpn (w :: rest) vsTableGpa).2) :
    let remBits := sumLevelBits rest
    let idx := (vpn / 2 ^ remBits) % 2 ^ w
    let pteGpa := vsTableGpa + idx * 2 ^ vsSpec.pteSizeShift
    let gPteVpn := pteGpa / 2 ^ gSpec.pageOffsetBits
    let gPteOff := pteGpa % 2 ^ gSpec.pageOffsetBits
    let gPteOut := walkOneStagePageTrace (gSpec.guest .load) gRoot mem gPteVpn
    paddr ∈ gPteOut.2 ∨
      ∃ gPteTrans, gPteOut.1 = some gPteTrans ∧ gPteTrans.permR = true ∧
        let pteHpa := gPteTrans.physPageBase + gPteOff
        let vsPte := DecodedPte.decodeAt vsSpec rest (mem pteHpa)
        paddr = pteHpa ∨
        (vsPte.isWellFormed = true ∧ vsPte.isLeaf = true ∧
          ∃ gDataVpn, paddr ∈ (walkOneStagePageTrace (gSpec.guest vsSpec.access vsSpec.mixedFill) gRoot mem gDataVpn).2) ∨
        (vsPte.isWellFormed = true ∧ vsPte.isLeaf = false ∧
          paddr ∈ (walkTwoStageLevels (vsSpec.descend vsPte) gSpec gRoot mem vpn rest
                    (vsPte.ppn * 2 ^ vsSpec.pageOffsetBits)).2) := by
  dsimp only [walkTwoStageLevels] at hIn
  cases hG1 : (walkOneStagePageTrace (gSpec.guest .load) gRoot mem ((vsTableGpa + vpn / 2 ^ sumLevelBits rest % 2 ^ w * 2 ^ vsSpec.pteSizeShift) / 2 ^ gSpec.pageOffsetBits)).1 with
  | none =>
    rw [hG1] at hIn
    exact Or.inl hIn
  | some gPteTrans =>
    rw [hG1] at hIn
    dsimp only at hIn
    cases hPermR : gPteTrans.permR with
    | false =>
      simp only [hPermR, Bool.not_false, ↓reduceIte] at hIn
      exact Or.inl hIn
    | true =>
      simp only [hPermR, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hIn
      let pteHpa := gPteTrans.physPageBase + (vsTableGpa + vpn / 2 ^ sumLevelBits rest % 2 ^ w * 2 ^ vsSpec.pteSizeShift) % 2 ^ gSpec.pageOffsetBits
      cases hWf : (DecodedPte.decodeAt vsSpec rest (mem pteHpa)).isWellFormed with
      | false =>
        simp only [pteHpa, hWf, Bool.not_false, ↓reduceIte] at hIn
        rcases List.mem_append.mp hIn with hG | hSing
        · exact Or.inl hG
        · exact Or.inr ⟨gPteTrans, hG1, hPermR, Or.inl (List.mem_singleton.mp hSing)⟩
      | true =>
        simp only [pteHpa, hWf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hIn
        cases hLeaf : (DecodedPte.decodeAt vsSpec rest (mem pteHpa)).isLeaf with
        | true =>
          simp only [pteHpa, hLeaf, ↓reduceIte] at hIn
          cases hAl : decide ((DecodedPte.decodeAt vsSpec rest (mem pteHpa)).ppn % 2 ^ sumLevelBits rest = 0) with
          | false =>
            simp only [pteHpa, hAl, Bool.false_eq_true, ↓reduceIte] at hIn
            rcases List.mem_append.mp hIn with hG | hSing
            · exact Or.inl hG
            · exact Or.inr ⟨gPteTrans, hG1, hPermR, Or.inl (List.mem_singleton.mp hSing)⟩
          | true =>
            simp only [pteHpa, hAl, ↓reduceIte] at hIn
            cases hData : (walkOneStagePageTrace (gSpec.guest vsSpec.access vsSpec.mixedFill) gRoot mem _).1 <;>
            rw [hData] at hIn <;>
            (rcases List.mem_append.mp hIn with hG | hRest
             · exact Or.inl hG
             · rcases List.mem_cons.mp hRest with rfl | hDataIn
               · exact Or.inr ⟨gPteTrans, hG1, hPermR, Or.inl rfl⟩
               · exact Or.inr ⟨gPteTrans, hG1, hPermR, Or.inr (Or.inl ⟨hWf, hLeaf, _, hDataIn⟩)⟩)
        | false =>
          simp only [pteHpa, hLeaf, Bool.false_eq_true, ↓reduceIte] at hIn
          rcases List.mem_append.mp hIn with hG | hRest
          · exact Or.inl hG
          · rcases List.mem_cons.mp hRest with rfl | hSub
            · exact Or.inr ⟨gPteTrans, hG1, hPermR, Or.inl rfl⟩
            · exact Or.inr ⟨gPteTrans, hG1, hPermR, Or.inr (Or.inr ⟨hWf, hLeaf, hSub⟩)⟩

private theorem walkOneStage_l2_reads_lt (gVpn paddr : Nat)
    (hIn : paddr ∈ (walkOneStageLevels sv39x4Spec 12 3 sampleTwoStageMem gVpn [9] 0x15000).2) :
    paddr < 0x16000 := by
  have hStep := mem_walkOneStageLevels_cons sv39x4Spec 12 3 sampleTwoStageMem gVpn 9 [] 0x15000 paddr hIn
  rcases hStep with rfl | ⟨_, _, hSub⟩
  · have hIdxLt : gVpn / 2 ^ sumLevelBits [] % 2 ^ 9 < 512 := Nat.mod_lt _ (by decide)
    omega
  · cases hSub

private theorem walkOneStage_l1_reads_lt (gVpn paddr : Nat)
    (hIn : paddr ∈ (walkOneStageLevels sv39x4Spec 12 3 sampleTwoStageMem gVpn [9, 9] 0x14000).2) :
    paddr < 0x16000 := by
  have hStep := mem_walkOneStageLevels_cons sv39x4Spec 12 3 sampleTwoStageMem gVpn 9 [9] 0x14000 paddr hIn
  dsimp only at hStep
  have hIdxLt : gVpn / 2 ^ sumLevelBits [9] % 2 ^ 9 < 512 := Nat.mod_lt _ (by decide)
  rcases hStep with rfl | ⟨hWf, _, hSub⟩
  · omega
  · by_cases h1 : gVpn / 2 ^ sumLevelBits [9] % 2 ^ 9 = 0
    · rw [h1] at hSub
      have hPpn : (DecodedPte.decodeAt sv39x4Spec [9] (sampleTwoStageMem (0x14000 + 0 * 2 ^ 3))).ppn * 2 ^ 12 = 0x15000 := by decide
      rw [hPpn] at hSub
      exact walkOneStage_l2_reads_lt gVpn paddr hSub
    · have hMem : sampleTwoStageMem (0x14000 + gVpn / 2 ^ sumLevelBits [9] % 2 ^ 9 * 2 ^ 3) = 0 :=
        sampleTwoStageMem_zero_l1 _ (by omega) (by omega) (by omega)
      rw [hMem] at hWf
      cases hWf

private theorem walkOneStage_sample_reads_lt (gVpn paddr : Nat)
    (hIn : paddr ∈ (walkOneStagePageTrace sv39x4Spec 0x10000 sampleTwoStageMem gVpn).2) :
    paddr < 0x16000 := by
  unfold walkOneStagePageTrace at hIn
  split at hIn
  case isFalse => cases hIn
  have hStep := mem_walkOneStageLevels_cons sv39x4Spec 12 3 sampleTwoStageMem gVpn 11 [9, 9] 0x10000 paddr hIn
  dsimp only at hStep
  have hIdxLt : gVpn / 2 ^ sumLevelBits [9, 9] % 2 ^ 11 < 2048 := Nat.mod_lt _ (by decide)
  rcases hStep with rfl | ⟨hWf, _, hSub⟩
  · omega
  · by_cases h0 : gVpn / 2 ^ sumLevelBits [9, 9] % 2 ^ 11 = 0
    · rw [h0] at hSub
      have hPpn : (DecodedPte.decodeAt sv39x4Spec [9, 9] (sampleTwoStageMem (0x10000 + 0 * 2 ^ 3))).ppn * 2 ^ 12 = 0x14000 := by decide
      rw [hPpn] at hSub
      exact walkOneStage_l1_reads_lt gVpn paddr hSub
    · have hMem : sampleTwoStageMem (0x10000 + gVpn / 2 ^ sumLevelBits [9, 9] % 2 ^ 11 * 2 ^ 3) = 0 :=
        sampleTwoStageMem_zero_of_lt _ (by omega) (by omega)
      rw [hMem] at hWf
      cases hWf

private theorem walkTwoStage_vs2_reads_lt (vpn paddr : Nat)
    (hIn : paddr ∈ (walkTwoStageLevels sv39Spec sv39x4Spec 0x10000 sampleTwoStageMem vpn [9] 0x22000).2) :
    paddr < 0x23000 := by
  have hStep := mem_walkTwoStageLevels_cons sv39Spec sv39x4Spec 0x10000 sampleTwoStageMem vpn 9 [] 0x22000 paddr hIn
  dsimp only at hStep
  have hIdxLt : vpn / 2 ^ sumLevelBits [] % 2 ^ 9 < 512 := Nat.mod_lt _ (by decide)
  have hDiv : (0x22000 + vpn / 2 ^ sumLevelBits [] % 2 ^ 9 * 2 ^ sv39Spec.pteSizeShift) / 2 ^ sv39x4Spec.pageOffsetBits = 0x22 := by
    change (0x22000 + vpn / 2 ^ sumLevelBits [] % 2 ^ 9 * 8) / 4096 = 0x22; omega
  have hMod : (0x22000 + vpn / 2 ^ sumLevelBits [] % 2 ^ 9 * 2 ^ sv39Spec.pteSizeShift) % 2 ^ sv39x4Spec.pageOffsetBits =
      vpn / 2 ^ sumLevelBits [] % 2 ^ 9 * 8 := by
    change (0x22000 + vpn / 2 ^ sumLevelBits [] % 2 ^ 9 * 8) % 4096 = vpn / 2 ^ sumLevelBits [] % 2 ^ 9 * 8; omega
  rcases hStep with hG | ⟨gTrans, hG1, _, hCase⟩
  · have hLt := walkOneStage_sample_reads_lt _ paddr hG; omega
  · rw [hDiv] at hG1
    have hG2 : (walkOneStagePageTrace (sv39x4Spec.guest .load) 0x10000 sampleTwoStageMem 0x22).1 =
        some { physPageBase := 0x22000, permR := true, permW := true, permX := false } := by decide
    rw [hG2] at hG1
    injection hG1 with hTr; subst hTr
    rcases hCase with rfl | ⟨_, _, _, hDataIn⟩ | ⟨_, _, hSub⟩
    · rw [hMod]; dsimp only; omega
    · have hLt := walkOneStage_sample_reads_lt _ paddr hDataIn; omega
    · cases hSub

private theorem walkTwoStage_vs1_reads_lt (vpn paddr : Nat)
    (hIn : paddr ∈ (walkTwoStageLevels sv39Spec sv39x4Spec 0x10000 sampleTwoStageMem vpn [9, 9] 0x21000).2) :
    paddr < 0x23000 := by
  have hStep := mem_walkTwoStageLevels_cons sv39Spec sv39x4Spec 0x10000 sampleTwoStageMem vpn 9 [9] 0x21000 paddr hIn
  dsimp only at hStep
  have hIdxLt : vpn / 2 ^ sumLevelBits [9] % 2 ^ 9 < 512 := Nat.mod_lt _ (by decide)
  have hDiv : (0x21000 + vpn / 2 ^ sumLevelBits [9] % 2 ^ 9 * 2 ^ sv39Spec.pteSizeShift) / 2 ^ sv39x4Spec.pageOffsetBits = 0x21 := by
    change (0x21000 + vpn / 2 ^ sumLevelBits [9] % 2 ^ 9 * 8) / 4096 = 0x21; omega
  have hMod : (0x21000 + vpn / 2 ^ sumLevelBits [9] % 2 ^ 9 * 2 ^ sv39Spec.pteSizeShift) % 2 ^ sv39x4Spec.pageOffsetBits =
      vpn / 2 ^ sumLevelBits [9] % 2 ^ 9 * 8 := by
    change (0x21000 + vpn / 2 ^ sumLevelBits [9] % 2 ^ 9 * 8) % 4096 = vpn / 2 ^ sumLevelBits [9] % 2 ^ 9 * 8; omega
  rcases hStep with hG | ⟨gTrans, hG1, _, hCase⟩
  · have hLt := walkOneStage_sample_reads_lt _ paddr hG; omega
  · rw [hDiv] at hG1
    have hG1Eval : (walkOneStagePageTrace (sv39x4Spec.guest .load) 0x10000 sampleTwoStageMem 0x21).1 =
        some { physPageBase := 0x21000, permR := true, permW := true, permX := false } := by decide
    rw [hG1Eval] at hG1
    injection hG1 with hTr; subst hTr
    rcases hCase with rfl | ⟨_, _, _, hDataIn⟩ | ⟨hWf, _, hSub⟩
    · rw [hMod]; dsimp only; omega
    · have hLt := walkOneStage_sample_reads_lt _ paddr hDataIn; omega
    · rw [hMod] at hWf hSub
      dsimp only at hWf hSub
      by_cases h1 : vpn / 2 ^ sumLevelBits [9] % 2 ^ 9 = 0
      · rw [h1] at hSub
        have hPpn : (DecodedPte.decodeAt sv39Spec [9] (sampleTwoStageMem (0x21000 + 0 * 8))).ppn * 2 ^ sv39Spec.pageOffsetBits = 0x22000 := by decide
        rw [hPpn] at hSub
        exact walkTwoStage_vs2_reads_lt vpn paddr hSub
      · have hMem : sampleTwoStageMem (0x21000 + vpn / 2 ^ sumLevelBits [9] % 2 ^ 9 * 8) = 0 :=
          sampleTwoStageMem_zero_vs1 _ (by omega) (by omega) (by omega)
        rw [hMem] at hWf
        cases hWf

private theorem sampleTwoStageMem_pteFootprint_lt (paddr : Nat)
    (hFoot : pteFootprint sv39Spec sv39x4Spec 0x20000 0x10000 sampleTwoStageMem paddr) :
    paddr < 0x23008 := by
  rcases hFoot with ⟨vpn, pte, hIn, hlo, _⟩
  change paddr < pte + 8 at hlo
  suffices pte < 0x23000 by omega
  unfold walkTwoStagePageTrace at hIn
  dsimp only at hIn
  split at hIn
  case isFalse => cases hIn
  have hStep := mem_walkTwoStageLevels_cons sv39Spec sv39x4Spec 0x10000 sampleTwoStageMem vpn 9 [9, 9] 0x20000 pte hIn
  dsimp only at hStep
  have hIdxLt : vpn / 2 ^ sumLevelBits [9, 9] % 2 ^ 9 < 512 := Nat.mod_lt _ (by decide)
  have hDiv : (0x20000 + vpn / 2 ^ sumLevelBits [9, 9] % 2 ^ 9 * 2 ^ sv39Spec.pteSizeShift) / 2 ^ sv39x4Spec.pageOffsetBits = 0x20 := by
    change (0x20000 + vpn / 2 ^ sumLevelBits [9, 9] % 2 ^ 9 * 8) / 4096 = 0x20; omega
  have hMod : (0x20000 + vpn / 2 ^ sumLevelBits [9, 9] % 2 ^ 9 * 2 ^ sv39Spec.pteSizeShift) % 2 ^ sv39x4Spec.pageOffsetBits =
      vpn / 2 ^ sumLevelBits [9, 9] % 2 ^ 9 * 8 := by
    change (0x20000 + vpn / 2 ^ sumLevelBits [9, 9] % 2 ^ 9 * 8) % 4096 = vpn / 2 ^ sumLevelBits [9, 9] % 2 ^ 9 * 8; omega
  rcases hStep with hG | ⟨gTrans, hG1, _, hCase⟩
  · have hLt := walkOneStage_sample_reads_lt _ pte hG; omega
  · rw [hDiv] at hG1
    have hG0Eval : (walkOneStagePageTrace (sv39x4Spec.guest .load) 0x10000 sampleTwoStageMem 0x20).1 =
        some { physPageBase := 0x20000, permR := true, permW := true, permX := false } := by decide
    rw [hG0Eval] at hG1
    injection hG1 with hTr; subst hTr
    rcases hCase with rfl | ⟨_, _, _, hDataIn⟩ | ⟨hWf, _, hSub⟩
    · rw [hMod]; dsimp only; omega
    · have hLt := walkOneStage_sample_reads_lt _ pte hDataIn; omega
    · rw [hMod] at hWf hSub
      dsimp only at hWf hSub
      by_cases h0 : vpn / 2 ^ sumLevelBits [9, 9] % 2 ^ 9 = 0
      · rw [h0] at hSub
        have hPpn : (DecodedPte.decodeAt sv39Spec [9, 9] (sampleTwoStageMem (0x20000 + 0 * 8))).ppn * 2 ^ sv39Spec.pageOffsetBits = 0x21000 := by decide
        rw [hPpn] at hSub
        exact walkTwoStage_vs1_reads_lt vpn pte hSub
      · have hMem : sampleTwoStageMem (0x20000 + vpn / 2 ^ sumLevelBits [9, 9] % 2 ^ 9 * 8) = 0 :=
          sampleTwoStageMem_zero_vs0 _ (by omega) (by omega) (by omega)
        rw [hMem] at hWf
        cases hWf

/-- Closed non-vacuous concrete witness establishing `StoresDisjointFromPtes` on a **store-bearing**
region `[.load 8, .store 16 0x12345678, .load 16]` over `sampleTwoStageMem` (`vaddr = 16` resolves to
host physical data address `0x30010 ≥ 0x23000`, strictly disjoint from every active PTE read). -/
theorem storesDisjointFromPtes_sample_witness :
    StoresDisjointFromPtes sv39Spec sv39x4Spec 0x20000 0x10000 sampleTwoStageMem
      [.load 8, .store 16 0x12345678, .load 16] := by
  intro vaddr val paddr pt hMem hWalk _ hFoot
  rcases List.mem_cons.mp hMem with hEq | h1
  · cases hEq
  · rcases List.mem_cons.mp h1 with hEq | h2
    · injection hEq with hVa hVal
      subst hVa; subst hVal
      have hEval : walkTwoStage sv39Spec.dataPolicy sv39x4Spec 0x20000 0x10000 sampleTwoStageMem 16 =
          some (0x30010, { physPageBase := 0x30000, permR := true, permW := true, permX := false }) := by
        decide
      rw [hEval] at hWalk
      injection hWalk with hPair
      have hPa : paddr = 0x30010 := (congrArg Prod.fst hPair).symm
      subst hPa
      have hLt := sampleTwoStageMem_pteFootprint_lt 0x30010 hFoot
      omega
    · rcases List.mem_cons.mp h2 with hEq | h3
      · cases hEq
      · cases h3

end Aul4
end
