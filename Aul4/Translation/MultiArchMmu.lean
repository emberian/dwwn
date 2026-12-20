module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aul4.Translation.HoistedTlb

/-!
# Four-level translation profiles

These policies share the radix walker, including the intersection of table
permissions, block alignment and per-PTE guest translation. Arm uses 48-bit
input regions with the appropriate TTBR selected externally. Intel A/D bits
are decoded as observations, with no implicit writes in the memory model.
-/

public section
namespace Aul4

@[expose] def sv48Spec : RadixWalkSpec :=
  { sv39Spec with levelBits := [9,9,9,9] }

@[expose] def sv48x4Spec : RadixWalkSpec :=
  { sv48Spec with levelBits := [11,9,9,9] }

@[expose] def armS1Spec : RadixWalkSpec := { sv48Spec with format := .armS1 }
@[expose] def armS2Spec : RadixWalkSpec := { sv48Spec with format := .armS2 }
@[expose] def pml4Spec : RadixWalkSpec := { sv48Spec with format := .pml4 }
@[expose] def eptSpec : RadixWalkSpec := { sv48Spec with format := .ept }

inductive NestedMmu where
  | riscv | sv48 | arm | x86
  deriving DecidableEq, Repr

@[expose] def NestedMmu.vsSpec : NestedMmu → RadixWalkSpec
  | .riscv => sv39Spec
  | .sv48 => sv48Spec
  | .arm => armS1Spec
  | .x86 => pml4Spec

@[expose] def NestedMmu.gSpec : NestedMmu → RadixWalkSpec
  | .riscv => sv39x4Spec
  | .sv48 => sv48x4Spec
  | .arm => armS2Spec
  | .x86 => eptSpec

/-- The same region theorem applies to either nested four-level profile
(and the existing RISC-V profile), including faults and effective writes. -/
theorem NestedMmu.hoisted_sound (arch : NestedMmu) (vsRoot gRoot : Nat)
    (mem : PhysMem) (ops : List RegionOp) (hf : NoFenceIn ops)
    (hd : StoresDisjointFromPtes arch.vsSpec arch.gSpec vsRoot gRoot mem ops) :
    execHoistedTlb arch.vsSpec
      (buildHoistedTlbLut arch.vsSpec arch.gSpec vsRoot gRoot mem ops) mem [] ops =
      execFullTwoStageWalk arch.vsSpec arch.gSpec vsRoot gRoot mem [] ops :=
  hoisted_twostage_tlb_sound _ _ _ _ _ _ hf hd

/-! A lossless decomposition, including ignored software bits and reserved
encodings. The architecture-specific validation runs *after* extraction. -/
namespace PteFormat

@[expose] def offset : PteFormat → Nat
  | .riscv => 1024
  | _ => 4096

@[expose] def frames : PteFormat → Nat
  | .riscv => 2^44
  | .armS1 | .armS2 => 2^36
  | .pml4 | .ept => 2^40

@[expose] def unpack (fmt : PteFormat) (raw : UInt64) : Nat × Nat × Nat :=
  let n := raw.toNat
  (n % fmt.offset, n / fmt.offset % fmt.frames, n / fmt.offset / fmt.frames)

@[expose] def pack (fmt : PteFormat) (lo ppn hi : Nat) : UInt64 :=
  UInt64.ofNat (lo + fmt.offset * (ppn + fmt.frames * hi))

theorem pack_unpack (fmt : PteFormat) (raw : UInt64) :
    let (lo, ppn, hi) := fmt.unpack raw
    fmt.pack lo ppn hi = raw := by
  apply UInt64.toNat_inj.mp
  have h := raw.toNat_lt
  cases fmt <;> simp only [pack, offset, frames, UInt64.toNat_ofNat'] <;> omega

theorem unpack_pack (fmt : PteFormat) (lo ppn hi : Nat)
    (low : lo < fmt.offset) (frame : ppn < fmt.frames)
    (high : hi < 2^64 / fmt.offset / fmt.frames) :
    fmt.unpack (fmt.pack lo ppn hi) = (lo, ppn, hi) := by
  cases fmt <;>
    simp only [unpack, pack, offset, frames, UInt64.toNat_ofNat', Prod.mk.injEq] at * <;>
    omega

/-- The table decoder consumes exactly the middle field, except for
IA-32e large leaves where bit 12 is PAT and must be removed. -/
theorem decoded_frame (s : RadixWalkSpec) (rest : List Nat) (raw : UInt64) :
    let middle := (s.format.unpack raw).2.1
    (DecodedPte.decodeAt s rest raw).ppn =
      if s.format == .pml4 && rest.length != 0 && raw.toBitVec.getLsbD 7
      then middle / 2 * 2 else middle := by
  rw [← DecodedPte.flag_eq]
  cases s with
  | mk _ _ _ _ _ _ _ fmt _ _ _ _ =>
    cases fmt <;>
      dsimp only [DecodedPte.decodeAt, DecodedPte.fields, DecodedPte.armFields,
        DecodedPte.x86Fields, unpack, offset, frames] <;>
      first | rfl | split <;> rfl

end PteFormat

/-- An unaligned leaf cannot produce even a partial translation. -/
theorem misaligned_leaf_faults (s : RadixWalkSpec) (mem : PhysMem)
    (vpn w : Nat) (rest : List Nat) (root : Nat) :
    let k := sumLevelBits rest
    let adr := root + vpn / 2^k % 2^w * 2^s.pteSizeShift
    let p := DecodedPte.decodeAt s rest (mem adr)
    p.isLeaf = true → p.ppn % 2^k ≠ 0 →
      walkOneStageLevels s s.pageOffsetBits s.pteSizeShift mem vpn (w::rest) root =
        (none, [adr]) := by
  intro k adr p hl ha
  dsimp only [walkOneStageLevels]
  simp only [p, adr, k] at hl ha
  rw [hl, decide_eq_false ha]
  split <;> rfl

/-- Track a single live PTE through break, completed TLBI and make.
Invalidating an already invalid descriptor cannot discharge pending work. -/
structure ArmSlot where
  word : UInt64
  pendingTlbi : Bool
  deriving DecidableEq, Repr

inductive ArmEdit where
  | invalidate
  | tlbiComplete
  | install (word : UInt64)
  deriving DecidableEq, Repr

@[expose] def ArmSlot.step (s : ArmSlot) : ArmEdit → Option ArmSlot
  | .invalidate => some ⟨0, s.pendingTlbi || s.word.toBitVec.getLsbD 0⟩
  | .tlbiComplete => if s.word.toBitVec.getLsbD 0 then none else some ⟨s.word, false⟩
  | .install w =>
    if s.word.toBitVec.getLsbD 0 || s.pendingTlbi || !w.toBitVec.getLsbD 0 then none
    else some ⟨w, false⟩

/-- Only successful descriptor writes reach the walker's physical memory. -/
@[expose] def armEditPte (mem : PhysMem) (addr : Nat) (pending : Bool)
    (op : ArmEdit) : Option (PhysMem × Bool) := do
  let t ← ArmSlot.step ⟨mem addr, pending⟩ op
  return (writeMem mem addr t.word, t.pendingTlbi)

theorem arm_break_before_make (mem : PhysMem) (addr : Nat) (pending : Bool) (w : UInt64)
    (old : (mem addr).toBitVec.getLsbD 0 = true) (new : w.toBitVec.getLsbD 0 = true) :
    let broken := writeMem mem addr 0
    armEditPte mem addr pending (.install w) = none ∧
    armEditPte mem addr pending .tlbiComplete = none ∧
    armEditPte mem addr pending .invalidate = some (broken, true) ∧
    armEditPte broken addr true (.install w) = none ∧
    armEditPte broken addr true .tlbiComplete = some (writeMem broken addr 0, false) ∧
    armEditPte (writeMem broken addr 0) addr false (.install w) =
      some (writeMem (writeMem broken addr 0) addr w, false) := by
  have hit (m : PhysMem) : writeMem m addr 0 addr = 0 := by simp [writeMem]
  have hw : w.toBitVec[0] = true := by simpa using new
  simp [armEditPte, ArmSlot.step, hit, old, hw]


private theorem oneLevelBound (s : RadixWalkSpec) (mem : PhysMem) (vpn : Nat)
    (levels : List Nat) (root : Nat) :
    (walkOneStageLevels s s.pageOffsetBits s.pteSizeShift mem vpn levels root).2.length ≤
      levels.length := by
  induction levels generalizing s root with
  | nil => exact Nat.le_refl _
  | cons w rest ih =>
    dsimp only [walkOneStageLevels]
    split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    split
    · split <;> exact Nat.succ_le_succ (Nat.zero_le _)
    exact Nat.succ_le_succ (ih _ _)

theorem oneStage_read_bound (s : RadixWalkSpec) (root : Nat) (mem : PhysMem) (vpn : Nat) :
    (walkOneStagePageTrace s root mem vpn).2.length ≤ s.levelBits.length := by
  unfold walkOneStagePageTrace
  split
  · exact oneLevelBound _ _ _ _ _
  · exact Nat.zero_le _

private theorem nestedLevelBound (s g : RadixWalkSpec) (gRoot : Nat)
    (mem : PhysMem) (vpn : Nat) (levels : List Nat) (root : Nat) :
    (walkTwoStageLevels s g gRoot mem vpn levels root).2.length ≤
      levels.length * (g.levelBits.length + 1) + g.levelBits.length := by
  induction levels generalizing s root with
  | nil => exact Nat.zero_le _
  | cons w rest ih =>
    let idx := vpn / 2^sumLevelBits rest % 2^w
    let adr := root + idx * 2^s.pteSizeShift
    let q := adr / 2^g.pageOffsetBits
    have first : (walkOneStagePageTrace (g.guest .load) gRoot mem q).2.length ≤ g.levelBits.length :=
      oneStage_read_bound _ _ _ _
    dsimp only [walkTwoStageLevels]
    rw [List.length_cons, Nat.succ_mul]
    unfold q adr idx at first
    split
    · exact Nat.le_trans first (Nat.le_add_left _ _)
    rename_i pt _
    split
    · exact Nat.le_trans first (Nat.le_add_left _ _)
    let p := DecodedPte.decodeAt s rest (mem (pt.physPageBase + adr % 2^g.pageOffsetBits))
    split
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    split
    · split
      · let data := (p.ppn + vpn % 2^sumLevelBits rest) * 2^s.pageOffsetBits / 2^g.pageOffsetBits
        have last : (walkOneStagePageTrace (g.guest s.access s.mixedFill) gRoot mem data).2.length ≤
            g.levelBits.length := oneStage_read_bound _ _ _ _
        unfold data p adr idx at last
        split <;> simp only [List.length_append, List.length_cons] <;> omega
      · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · have tail := ih (s.descend p) (p.ppn * 2^s.pageOffsetBits)
      unfold p adr idx at tail
      simp only [List.length_append, List.length_cons]
      exact Nat.le_trans (Nat.add_le_add first (Nat.succ_le_succ tail)) (by omega)

/-- Bound the *actual* trace, even for faults, superpages and cyclic tables. -/
theorem nested_read_bound (s g : RadixWalkSpec) (vsRoot gRoot : Nat)
    (mem : PhysMem) (vpn : Nat) :
    (walkTwoStagePageTrace s g vsRoot gRoot mem vpn).2.length ≤ maxTwoStagePteReads s g := by
  dsimp only [walkTwoStagePageTrace]
  split
  · apply Nat.le_trans (nestedLevelBound _ _ _ _ _ _ _)
    rw [maxTwoStagePteReads, Nat.succ_mul]
    omega
  · exact Nat.zero_le _

theorem four_level_nested_read_bound (vsRoot gRoot : Nat) (mem : PhysMem) (vpn : Nat) :
    (walkTwoStagePageTrace pml4Spec eptSpec vsRoot gRoot mem vpn).2.length ≤ 24 ∧
    (walkTwoStagePageTrace armS1Spec armS2Spec vsRoot gRoot mem vpn).2.length ≤ 24 :=
  ⟨nested_read_bound pml4Spec eptSpec vsRoot gRoot mem vpn,
    nested_read_bound armS1Spec armS2Spec vsRoot gRoot mem vpn⟩


/-- A four-level guest mapping with each of its four PTEs *also*
translated by a four-level walk. Physical page ten backs guest page nine. -/
def nestedFixture (arm : Bool) (a : Nat) : UInt64 :=
  let ptr := if arm then 3 else 7
  let leaf := if arm then 0x4c3 else 7
  if a == 0x1000 then 0x2000 + ptr
  else if a == 0x2000 then 0x3000 + ptr
  else if a == 0x3000 then 0x4000 + ptr
  else if a == 0x4028 then 0x5000 + leaf
  else if a == 0x4030 then 0x6000 + leaf
  else if a == 0x4038 then 0x7000 + leaf
  else if a == 0x4040 then 0x8000 + leaf
  else if a == 0x4048 then 0xa000 + leaf
  else if a == 0x5000 then 0x6000 + ptr
  else if a == 0x6000 then 0x7000 + ptr
  else if a == 0x7000 then 0x8000 + ptr
  else if a == 0x8000 then (if arm then 0x9443 else 0x9067)
  else 0

theorem four_level_bound_attained :
    let check := fun (arch : NestedMmu) (arm : Bool) =>
      let t := walkTwoStagePageTrace arch.vsSpec arch.gSpec 0x5000 0x1000 (nestedFixture arm) 0
      t.1 = some ⟨0xa000, true, true, true⟩ ∧ t.2.length = 24
    check .arm true ∧ check .x86 false := by decide

theorem four_level_fault_regressions :
    let run := fun (arch : NestedMmu) (mem : PhysMem) (kind : PageAccess) =>
      walkTwoStage { arch.vsSpec with access := kind } arch.gSpec 0x5000 0x1000 mem 8
    let x86 := nestedFixture false
    let arm := nestedFixture true
    run .x86 (writeMem x86 0x5000 0x6005) .store = none ∧
    run .x86 (writeMem x86 0x5000 0x6003) .load = none ∧
    run .x86 (writeMem x86 0x6000 0x8000000000007007) .fetch = none ∧
    run .x86 (writeMem x86 0x1000 0x2005) .store = none ∧
    run .x86 (writeMem x86 0x4048 0xa002) .store = none ∧
    run .arm (writeMem arm 0x8000 0x9043) .load = none ∧
    run .arm (writeMem arm 0x8000 0x40000000009443) .fetch = none ∧
    run .arm (writeMem arm 0x5000 0x4000000000006003) .store = none ∧
    run .arm (writeMem arm 0x4048 0x4000000000a4c3) .fetch = none ∧
    run .arm (writeMem arm 0x4028 0x5483) .load = none := by decide

theorem write_only_data_fill :
    let mem := writeMem (nestedFixture true) 0x4048 0xa483
    let fill := buildHoistedTlbLut armS1Spec armS2Spec 0x5000 0x1000 mem [.store 8 7]
    lookupTlbLut 0 fill = some (some ⟨0xa000, false, true, true⟩) ∧
    walkTwoStage armS1Spec armS2Spec 0x5000 0x1000 mem 8 = none ∧
    walkTwoStage { armS1Spec with access := .store } armS2Spec 0x5000 0x1000 mem 8 =
      some (0xa008, ⟨0xa000, false, true, true⟩) := by decide

theorem pte_flag_regressions :
    let ad := fun (p : DecodedPte) => (p.accessed, p.dirty)
    ad (DecodedPte.decodeAt pml4Spec [] 0x67) = (true, true) ∧
    ad (DecodedPte.decodeAt eptSpec [] 0x307) = (true, true) ∧
    ad (DecodedPte.decodeAt pml4Spec [9] 0x67) = (true, false) ∧
    (DecodedPte.decodeAt armS1Spec [] 0x483).valid = false ∧
    (DecodedPte.decodeAt { armS1Spec with access := .fetch } [] 0x483).valid = true ∧
    (DecodedPte.decodeAt { armS1Spec with isUserMode := false, access := .fetch }
      [] 0x20000000000483).valid = false ∧
    (DecodedPte.decodeAt pml4Spec [9] 0x201087).ppn = 0x200 ∧
    (DecodedPte.decodeAt eptSpec [9] 0x201087).ppn = 0x201 := by decide

theorem sv48_canonical_boundaries :
    isCanonicalSv48Vaddr 0x7fffffffffff = true ∧
    isCanonicalSv48Vaddr 0x800000000000 = false ∧
    isCanonicalSv48Vaddr 0xffff7fffffffffff = false ∧
    isCanonicalSv48Vaddr 0xffff800000000000 = true ∧
    walkOneStagePageTrace sv48Spec 0 (fun _ => 0xd7) (2^35) = (none, []) ∧
    walkOneStagePageTrace sv48Spec 0 (fun _ => 0x4d7) 0 = (none, [0]) ∧
    walkOneStagePageTrace sv48Spec 0 (fun _ => 0xd7) 7 =
      (some ⟨0x7000, true, true, false⟩, [0]) := by decide

end Aul4
end
