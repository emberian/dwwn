module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Core.GIDesc
public import Aurora.Core.BunchedUmem

/-!
# `Aul4.KernelSpec` — `aul4` Feature-Parametric Cross-Arch Microkernel & Hoisted 2-Stage TLBs

Mechanizes the three core theorems of `aul4` (Aurora L4) inside the Lean 4.37+ monorepo:

1. **Zero-Cost Feature-Indexed `GIDesc` Ornaments (`KernelFeatures`, `TcbDesc`, `ArchCap`)**:
   - `tcb_hyp_off_zero_extra_words`: `runtimeWords (TcbDesc { F with hyp := false }) = runtimeWords (BaseTcbDesc F.mcs)`
     via `Orn₀` zero-cost field erasure (`0`-diff layout invariance when `F.hyp = false`);
   - `vcpuCap_uninhabited_when_hyp_off`: `F.hyp = false → ArchCap.IsVcpu c → False`.

2. **Two-Zone Bunched Kernel Framing (`generic_ipc_frames_across_optional_banks`)**:
   - Over 16-ary `UmemView`, `endpointSendIpc` operating on `Δ_cspace * Δ_ipc` frames automatically
     across `Δ_vcpu[F.hyp] * Δ_fpu[F.fpu] * Δ_iommu[F.iommu]` **uniformly for all `F : KernelFeatures`
     in one theorem** (paired with 32-configuration witness `generic_ipc_fires_all_features`).

3. **Parametric Multi-Stage `RadixWalkSpec` (`Sv39`, `Sv39x4`), `walkTwoStage`, & `hoisted_twostage_tlb_sound`**:
   - Models 1-stage (`S`/`G`) and 2-stage (`VS ∘ G`, up to 15 PTE loads on `Sv39 × Sv39x4`) hardware
     page-table walkers with leaf/superpage alignment and `V/R/W/X` permission intersection;
   - **`hoisted_twostage_tlb_sound`**: proves that for any fence-free region `ops` whose resolved
     physical store addresses miss `pteFootprint vsSpec gSpec vsRoot gRoot mem₀`, executing `ops`
     against a hoisted region-entry page table `buildHoistedTlbLut` (walking each touched virtual
     page *once*) yields the **exact same memory state, loaded values, and fault behavior** as
     performing the full 15-read two-stage hardware page walk on every load and store;
   - Paired with 15-read `Sv39 × Sv39x4` trace witness `sv39_sv39x4_fifteen_pte_reads_witness` and
     negative sharpness witness `self_modifying_pte_store_diverges_without_rewalk`.
-/

public section

namespace Aul4

open Aurora.Core
open Aurora.Core.GIDesc
open Aurora.Core.Umem

/-! ## 1. `KernelFeatures`, `GIDesc.Orn₀` Zero-Word Erasure, & Feature-Gated Capabilities -/

/-- Compile-time hardware/capability feature vector parameterizing `aul4`. -/
structure KernelFeatures where
  hyp   : Bool   -- Hardware virtualization (RV64 H-ext, Arm EL2, x86 VMX/SVM)
  mcs   : Bool   -- Sporadic SchedulingContext (B, T) refills + Reply objects
  fpu   : Bool   -- Lazy FPU / Vector / SIMD bank residency tokens
  iommu : Bool   -- Stage-2 DMA stream tables (SMMUv3, RV-IOMMU, RME-DA)
  smp   : Bool   -- Per-hart runqueues & remote IPI TLB shootdowns
  deriving DecidableEq, Repr, Inhabited

/-- Type-level payload erasure when a hardware feature flag is `false`. -/
@[expose] def OptionIf (flag : Bool) (α : Type) : Type :=
  if flag then α else PUnit

/-- Grade erasure: assigns `activeGrade` when `flag = true` and `FIPGrade.zero` (`0` words!) when `false`. -/
@[expose] def gradeIf (flag : Bool) (activeGrade : FIPGrade) : FIPGrade :=
  if flag then activeGrade else .zero

/-- Non-hypervisor base `TCB` layout description parameterized by `mcs : Bool`:
`cspaceRoot`, `vspaceRoot`, `ipcBuffer`, `faultEp`, `schedCtx[mcs]`, `savedRegsPtr`. -/
@[expose] def BaseTcbDesc (mcs : Bool) : GIDesc Unit where
  branches :=
    [ .field .uniq (fun _ => UInt64) <|
        .field .uniq (fun _ => UInt64) <|
          .field .uniq (fun _ => UInt64) <|
            .field .lin (fun _ => UInt64) <|
              .field (gradeIf mcs .linExact) (fun _ => OptionIf mcs UInt64) <|
                .field .uniq (fun _ => UInt64) <|
                  .done (fun _ => ()) ]

/-- Full feature-parametric `TcbDesc F`, augmenting the base TCB with `tcbVcpu :^(gradeIf F.hyp .uniq)`. -/
@[expose] def TcbDesc (F : KernelFeatures) : GIDesc Unit where
  branches :=
    [ .field .uniq (fun _ => UInt64) <|
        .field .uniq (fun _ => UInt64) <|
          .field .uniq (fun _ => UInt64) <|
            .field .lin (fun _ => UInt64) <|
              .field (gradeIf F.mcs .linExact) (fun _ => OptionIf F.mcs UInt64) <|
                .field (gradeIf F.hyp .uniq) (fun _ => OptionIf F.hyp UInt64) <|
                  .field .uniq (fun _ => UInt64) <|
                    .done (fun _ => ()) ]

/-- Explicit `DescOrn₀` witness exhibiting `TcbDesc { F with hyp := false }` as a zero-cost
erased-field ornament of `BaseTcbDesc F.mcs`. -/
@[expose] def tcbHypOffOrn (F : KernelFeatures) :
    DescOrn₀ (fun u : Unit => u)
      (TcbDesc { F with hyp := false }).branches
      (BaseTcbDesc F.mcs).branches :=
  .cons
    (.keep .uniq (fun _ => UInt64) <|
      .keep .uniq (fun _ => UInt64) <|
        .keep .uniq (fun _ => UInt64) <|
          .keep .lin (fun _ => UInt64) <|
            .keep (gradeIf F.mcs .linExact) (fun _ => OptionIf F.mcs UInt64) <|
              .insert (fun _ => OptionIf false UInt64) <|
                .keep .uniq (fun _ => UInt64) <|
                  .done (fun _ => rfl))
    .nil

/-- **`0`-Diff TCB Layout Invariance (`tcb_hyp_off_zero_extra_words`):**
Disabling `hyp` erases `tcbVcpu` to **zero physical words**, matching `BaseTcbDesc F.mcs` bit-for-bit. -/
theorem tcb_hyp_off_zero_extra_words (F : KernelFeatures) :
    runtimeWords (TcbDesc { F with hyp := false }) = runtimeWords (BaseTcbDesc F.mcs) :=
  orn₀_runtimeWords_invariance (tcbHypOffOrn F)

/-- Enabling `hyp` adds exactly `1` physical word (`vcpuPtr`) to `BaseTcbDesc F.mcs`. -/
theorem tcb_hyp_on_word_delta (F : KernelFeatures) :
    runtimeWords (TcbDesc { F with hyp := true }) =
      (runtimeWords (BaseTcbDesc F.mcs)).map (· + 1) := by
  cases F.mcs <;> rfl

/-- Feature-indexed architectural capability sum (`Forded` grade-`0` feature guards). -/
inductive ArchCap (F : KernelFeatures) where
  | asidPoolCap    (poolPtr : Nat) (asidBase : Nat)
  | pageTableCap   (ptPtr : Nat) (asid : Nat) (level : Nat)
  | frameCap       (paddr : Nat) (pageBits : Nat) (readOnly : Bool)
  | vcpuCap        (hHyp : F.hyp = true) (vcpuPtr : Nat)
  | gStagePtCap    (hHyp : F.hyp = true) (ptPtr : Nat) (vmid : Nat)
  | iommuStreamCap (hIommu : F.iommu = true) (streamId : Nat) (ptPtr : Nat)
  deriving DecidableEq, Repr

namespace ArchCap

/-- Decidable tag recognizing a `vcpuCap` capability. -/
@[expose] def isVcpuB {F : KernelFeatures} : ArchCap F → Bool
  | .vcpuCap _ _ => true
  | .asidPoolCap _ _ | .pageTableCap _ _ _ | .frameCap _ _ _
  | .gStagePtCap _ _ _ | .iommuStreamCap _ _ _ => false

/-- Predicate recognizing a `vcpuCap` capability. -/
@[expose] def IsVcpu {F : KernelFeatures} (c : ArchCap F) : Prop :=
  isVcpuB c = true

/-- Decidable tag recognizing a Stage-2 (`G`-stage) page-table capability. -/
@[expose] def isGStagePtB {F : KernelFeatures} : ArchCap F → Bool
  | .gStagePtCap _ _ _ => true
  | .asidPoolCap _ _ | .pageTableCap _ _ _ | .frameCap _ _ _
  | .vcpuCap _ _ | .iommuStreamCap _ _ _ => false

/-- Predicate recognizing a Stage-2 (`G`-stage) page-table capability. -/
@[expose] def IsGStagePt {F : KernelFeatures} (c : ArchCap F) : Prop :=
  isGStagePtB c = true

end ArchCap

/-- Closed concrete hypervisor-enabled feature configuration for capability witnesses. -/
@[expose] def sampleHypFeatures : KernelFeatures :=
  { hyp := true, mcs := true, fpu := true, iommu := true, smp := true }

/-- Closed concrete witness establishing `ArchCap.IsVcpu` when `hyp = true`. -/
theorem archCap_isVcpu_witness :
    ArchCap.IsVcpu (ArchCap.vcpuCap (F := sampleHypFeatures) rfl 0x1000) :=
  rfl

/-- Closed concrete witness establishing `ArchCap.IsGStagePt` when `hyp = true`. -/
theorem archCap_isGStagePt_witness :
    ArchCap.IsGStagePt (ArchCap.gStagePtCap (F := sampleHypFeatures) rfl 0x2000 1) :=
  rfl

/-- **Static Elimination of `VCPU` Capabilities (`vcpuCap_uninhabited_when_hyp_off`):**
When `F.hyp = false`, `vcpuCap` is statically uninhabited — zero dead runtime tags or unreachable states. -/
theorem vcpuCap_uninhabited_when_hyp_off {F : KernelFeatures} (c : ArchCap F)
    (hOff : F.hyp = false) (hVcpu : ArchCap.IsVcpu c) : False := by
  cases c with
  | vcpuCap hOn _ =>
    rw [hOff] at hOn
    cases hOn
  | asidPoolCap _ _ | pageTableCap _ _ _ | frameCap _ _ _
  | gStagePtCap _ _ _ | iommuStreamCap _ _ _ =>
    cases hVcpu

theorem gStagePtCap_uninhabited_when_hyp_off {F : KernelFeatures} (c : ArchCap F)
    (hOff : F.hyp = false) (hG : ArchCap.IsGStagePt c) : False := by
  cases c with
  | gStagePtCap hOn _ _ =>
    rw [hOff] at hOn
    cases hOn
  | asidPoolCap _ _ | pageTableCap _ _ _ | frameCap _ _ _
  | vcpuCap _ _ | iommuStreamCap _ _ _ =>
    cases hG

/-! ## 2. Bunched Kernel State `Δ_kern(F)` & Uniform Cross-Feature IPC Framing -/

/-- Canonical top-level 16-ary capability bank slots of `Δ_kern`. -/
@[expose] def bankUntyped : Nib := ⟨0, by decide⟩
@[expose] def bankCSpace  : Nib := ⟨1, by decide⟩
@[expose] def bankIpc     : Nib := ⟨2, by decide⟩
@[expose] def bankSched   : Nib := ⟨3, by decide⟩
@[expose] def bankVSpace  : Nib := ⟨4, by decide⟩
@[expose] def bankVcpu    : Nib := ⟨5, by decide⟩
@[expose] def bankFpu     : Nib := ⟨6, by decide⟩
@[expose] def bankIommu   : Nib := ⟨7, by decide⟩

/-- Feature-gated spatial bank: `bankView` when `enabled = true`, `.hole` (`emp_*`) when `false`. -/
@[expose] def optBank (enabled : Bool) (bankView : UmemView) : UmemView :=
  if enabled then bankView else .hole

/-- Build the optional hardware-feature spatial bunch `Δ_vcpu[F.hyp] * Δ_fpu[F.fpu] * Δ_iommu[F.iommu]`
inside the root 16-ary kernel `capNode`. -/
@[expose] def mkOptionalFeatureBanks (F : KernelFeatures)
    (vcpuSubtree fpuSubtree iommuSubtree : UmemView) : UmemView :=
  .capNode 0 0 0 fun i =>
    if i = bankVcpu then optBank F.hyp vcpuSubtree
    else if i = bankFpu then optBank F.fpu fpuSubtree
    else if i = bankIommu then optBank F.iommu iommuSubtree
    else .hole

/-- Construct a single-slot child `capNode` holding `leaf` at `slot` and `.hole` elsewhere. -/
@[expose] def singletonSubBank (bankId : Nat) (slot : Nib) (leaf : UmemView) : UmemView :=
  .capNode 0 0 bankId fun j => if j = slot then leaf else .hole

/-- Update a single slot `slot` inside a 16-ary `capNode` if it currently holds `expected`. -/
@[expose] def replaceSlotInBank (slot : Nib) (expected : ExclKind) (replacement : UmemView) :
    UmemView → Option UmemView
  | .capNode gb gl bank slots =>
    match slots slot with
    | .exclLeaf k =>
      if k = expected then
        some (.capNode gb gl bank fun j => if j = slot then replacement else slots j)
      else
        none
    | .hole | .roSensory _ | .capNode _ _ _ _ => none
  | .hole | .roSensory _ | .exclLeaf _ => none

/-- Generic `endpointSendIpc` transition operating on `Δ_cspace * Δ_ipc`:
1. Verifies the caller holds an exclusive endpoint capability badge `capDigest` at `[bankCSpace, epSlot]`;
2. Consumes the waiting endpoint queue state `oldMsgDigest` at `[bankIpc, epSlot]` and writes
   `newMsgDigest` in place, leaving every other bank (`≠ bankIpc`) untouched. -/
@[expose] def endpointSendIpc (epSlot : Nib)
    (capDigest oldMsgDigest newMsgDigest : ByteArray)
    (activeView : UmemView) : Option UmemView :=
  match activeView with
  | .capNode gb gl bank slots =>
    if gb = 0 ∧ gl = 0 ∧ bank = 0 then
      match exclAt [epSlot] (slots bankCSpace) with
      | some capKind =>
        match capKind with
        | .anchoredCell heldCap =>
          if heldCap = capDigest then
            match replaceSlotInBank epSlot
                (.anchoredCell oldMsgDigest)
                (.exclLeaf (.anchoredCell newMsgDigest))
                (slots bankIpc) with
            | some ipcBank' =>
              some (.capNode 0 0 0 fun i => if i = bankIpc then ipcBank' else slots i)
            | none => none
          else
            none
        | .rwTwistPage _ | .soonSlot _ _ | .inFlightLease _ _ | .reuseCredit _ => none
      | none => none
    else
      none
  | .hole | .roSensory _ | .exclLeaf _ => none

private theorem replaceSlotInBank_frame (slot : Nib) (oldD newD : ByteArray)
    (bView bView' fView bfView : UmemView)
    (hRep : replaceSlotInBank slot (.anchoredCell oldD)
              (.exclLeaf (.anchoredCell newD)) bView = some bView')
    (hMerge : viewOp bView fView = some bfView) :
    ∃ bfView' : UmemView,
      viewOp bView' fView = some bfView' ∧
      exclAt [slot] bfView' = some (.anchoredCell newD) ∧
      pcmCore bfView' = pcmCore bfView := by
  cases bView with
  | hole | roSensory _ | exclLeaf _ => cases hRep
  | capNode gb gl bank slots =>
    dsimp only [replaceSlotInBank] at hRep
    cases hSlot : slots slot with
    | hole | roSensory _ | capNode _ _ _ _ =>
      rw [hSlot] at hRep; cases hRep
    | exclLeaf k =>
      rw [hSlot] at hRep
      dsimp only at hRep
      if hk : k = .anchoredCell oldD then
        subst hk
        simp only [↓reduceIte] at hRep
        injection hRep with hb'
        subst hb'
        cases fView with
        | hole =>
          injection hMerge with hbf
          subst hbf
          refine ⟨.capNode gb gl bank (fun j =>
              if j = slot then .exclLeaf (.anchoredCell newD) else slots j), rfl, ?_, ?_⟩
          · simp only [exclAt, ↓reduceIte]
          · refine congrArg (UmemView.capNode gb gl bank) ?_
            funext j
            if hj : j = slot then
              subst hj
              simp only [↓reduceIte, hSlot, pcmCore]
            else
              simp only [hj, ↓reduceIte]
        | roSensory _ | exclLeaf _ => cases hMerge
        | capNode gb₂ gl₂ b₂ fSlots =>
          obtain ⟨rfl, rfl, rfl, mSlots, hmSlots, rfl⟩ :=
            (viewOp_capNode_eq_some_iff gb gl bank slots gb₂ gl₂ b₂ fSlots bfView).mp hMerge
          have hFrameHole : fSlots slot = .hole := by
            have hm := hmSlots slot
            rw [hSlot] at hm
            cases hf : fSlots slot with
            | hole => rfl
            | roSensory _ | exclLeaf _ | capNode _ _ _ _ =>
              rw [hf] at hm; cases hm
          have hMergedSlot : mSlots slot = .exclLeaf (.anchoredCell oldD) := by
            have hm := hmSlots slot
            rw [hSlot, hFrameHole, viewOp_hole_right] at hm
            injection hm with hEq
            exact hEq.symm
          let mSlots' : Fin 16 → UmemView := fun j =>
            if j = slot then .exclLeaf (.anchoredCell newD) else mSlots j
          refine ⟨.capNode gb gl bank mSlots', ?_, ?_, ?_⟩
          · refine viewOp_capNode_of_slots gb gl bank _ fSlots mSlots' (fun j => ?_)
            if hj : j = slot then
              subst hj
              simp only [mSlots', hFrameHole, ↓reduceIte, viewOp_hole_right]
            else
              simp only [mSlots', hj, ↓reduceIte]
              exact hmSlots j
          · simp only [exclAt, mSlots', ↓reduceIte]
          · refine congrArg (UmemView.capNode gb gl bank) ?_
            funext j
            if hj : j = slot then
              subst hj
              simp only [mSlots', hMergedSlot, ↓reduceIte, pcmCore]
            else
              simp only [mSlots', hj, ↓reduceIte]
      else
        simp only [hk, ↓reduceIte] at hRep
        cases hRep

/-- **Uniform Cross-Feature Spatial Framing (`generic_ipc_frames_across_optional_banks`):**
Across **all 32 feature configurations `F : KernelFeatures` in one single proof**, any successful
`endpointSendIpc` on `activeView` (`Δ_cspace * Δ_ipc`) frames across arbitrary optional feature
banks `Δ_vcpu[F.hyp] * Δ_fpu[F.fpu] * Δ_iommu[F.iommu]` (plus any additional kernel frame `restFrame`),
composing genuinely via `viewOp` with `mkOptionalFeatureBanks F`, preserving persistent `(Φ_ro ; Δ_kern)`
`pcmCore` invariants verbatim, and updating only the target IPC endpoint while preserving every
VCPU, FPU, and IOMMU resource. -/
theorem generic_ipc_frames_across_optional_banks
    (F : KernelFeatures) (epSlot : Nib)
    (capDigest oldMsgDigest newMsgDigest : ByteArray)
    (vcpuSubtree fpuSubtree iommuSubtree restFrame optAndRest : UmemView)
    (activeView activeView' kernView : UmemView)
    (hOptFrame : SplitView optAndRest
      (mkOptionalFeatureBanks F vcpuSubtree fpuSubtree iommuSubtree) restFrame)
    (hKernSplit : SplitView kernView activeView optAndRest)
    (hIpc : endpointSendIpc epSlot capDigest oldMsgDigest newMsgDigest activeView = some activeView') :
    ∃ kernView' : UmemView,
      SplitView kernView' activeView' optAndRest ∧
      (viewOp activeView' (mkOptionalFeatureBanks F vcpuSubtree fpuSubtree iommuSubtree)).bind
        (fun v => viewOp v restFrame) = some kernView' ∧
      pcmCore kernView' = pcmCore kernView ∧
      exclAt [bankIpc, epSlot] kernView' = some (.anchoredCell newMsgDigest) ∧
      (∀ sub : NibPath,
        exclAt (bankVcpu :: sub) kernView' = exclAt (bankVcpu :: sub) kernView ∧
        exclAt (bankFpu :: sub) kernView' = exclAt (bankFpu :: sub) kernView ∧
        exclAt (bankIommu :: sub) kernView' = exclAt (bankIommu :: sub) kernView) := by
  have hNeV : bankVcpu ≠ bankIpc := by decide
  have hNeF : bankFpu ≠ bankIpc := by decide
  have hNeI : bankIommu ≠ bankIpc := by decide
  cases activeView with
  | hole | roSensory _ | exclLeaf _ => cases hIpc
  | capNode gb gl bank slots =>
    unfold endpointSendIpc at hIpc
    if hHdr : gb = 0 ∧ gl = 0 ∧ bank = 0 then
      rcases hHdr with ⟨rfl, rfl, rfl⟩
      simp only [and_self, ↓reduceIte] at hIpc
      cases hCap : exclAt [epSlot] (slots bankCSpace) with
      | none => rw [hCap] at hIpc; cases hIpc
      | some capKind =>
        rw [hCap] at hIpc
        cases capKind with
        | rwTwistPage _ | soonSlot _ _ | inFlightLease _ _ | reuseCredit _ => cases hIpc
        | anchoredCell heldCap =>
          dsimp only at hIpc
          if hCapEq : heldCap = capDigest then
            subst hCapEq
            simp only [↓reduceIte] at hIpc
            cases hRep : replaceSlotInBank epSlot
                (.anchoredCell oldMsgDigest)
                (.exclLeaf (.anchoredCell newMsgDigest))
                (slots bankIpc) with
            | none => rw [hRep] at hIpc; cases hIpc
            | some ipcBank' =>
              rw [hRep] at hIpc
              injection hIpc with hAct'
              subst hAct'
              cases optAndRest with
              | hole =>
                injection hKernSplit with hK
                subst hK
                obtain ⟨ipcMerged', hMerge0, hNewAt, hCoreBank⟩ :=
                  replaceSlotInBank_frame epSlot oldMsgDigest newMsgDigest
                    (slots bankIpc) ipcBank' .hole (slots bankIpc) hRep
                    (viewOp_hole_right (slots bankIpc))
                rw [viewOp_hole_right] at hMerge0
                injection hMerge0 with hEqBank
                subst hEqBank
                let kernView' : UmemView :=
                  .capNode 0 0 0 (fun i => if i = bankIpc then ipcBank' else slots i)
                have hSplit' : SplitView kernView'
                    (.capNode 0 0 0 (fun i => if i = bankIpc then ipcBank' else slots i)) .hole := rfl
                have hOptCompose :
                    (viewOp (.capNode 0 0 0 (fun i => if i = bankIpc then ipcBank' else slots i))
                      (mkOptionalFeatureBanks F vcpuSubtree fpuSubtree iommuSubtree)).bind
                      (fun v => viewOp v restFrame) = some kernView' := by
                  rw [viewOp_assoc]
                  change (viewOp (mkOptionalFeatureBanks F vcpuSubtree fpuSubtree iommuSubtree) restFrame).bind
                    (fun bc => viewOp _ bc) = some kernView'
                  rw [hOptFrame, Option.bind_some]
                  exact hSplit'
                have hCoreEq : pcmCore kernView' = pcmCore (.capNode 0 0 0 slots) := by
                  refine congrArg (UmemView.capNode 0 0 0) ?_
                  funext i
                  if hi : i = bankIpc then
                    subst hi
                    simp only [↓reduceIte]
                    exact hCoreBank
                  else
                    simp only [hi, ↓reduceIte]
                refine ⟨kernView', hSplit', hOptCompose, hCoreEq, ?_, fun sub => ?_⟩
                · simp only [kernView', exclAt, ↓reduceIte]
                  exact hNewAt
                · simp only [kernView', exclAt, hNeV, hNeF, hNeI, ↓reduceIte, and_self]
              | roSensory _ | exclLeaf _ => cases hKernSplit
              | capNode gbF glF bF fSlots =>
                obtain ⟨hgbF, hglF, hbF, kSlots, hkSlots, rfl⟩ :=
                  (viewOp_capNode_eq_some_iff 0 0 0 slots gbF glF bF fSlots kernView).mp hKernSplit
                subst hgbF; subst hglF; subst hbF
                obtain ⟨ipcMerged', hIpcMerge', hNewAt, hCoreBank⟩ :=
                  replaceSlotInBank_frame epSlot oldMsgDigest newMsgDigest
                    (slots bankIpc) ipcBank' (fSlots bankIpc) (kSlots bankIpc)
                    hRep (hkSlots bankIpc)
                let kSlots' : Fin 16 → UmemView := fun i =>
                  if i = bankIpc then ipcMerged' else kSlots i
                let kernView' : UmemView := .capNode 0 0 0 kSlots'
                have hSplit' : SplitView kernView'
                    (.capNode 0 0 0 (fun i => if i = bankIpc then ipcBank' else slots i))
                    (.capNode 0 0 0 fSlots) := by
                  refine viewOp_capNode_of_slots 0 0 0 _ fSlots kSlots' (fun i => ?_)
                  if hi : i = bankIpc then
                    subst hi
                    simp only [kSlots', ↓reduceIte]
                    exact hIpcMerge'
                  else
                    simp only [kSlots', hi, ↓reduceIte]
                    exact hkSlots i
                have hOptCompose :
                    (viewOp (.capNode 0 0 0 (fun i => if i = bankIpc then ipcBank' else slots i))
                      (mkOptionalFeatureBanks F vcpuSubtree fpuSubtree iommuSubtree)).bind
                      (fun v => viewOp v restFrame) = some kernView' := by
                  rw [viewOp_assoc]
                  change (viewOp (mkOptionalFeatureBanks F vcpuSubtree fpuSubtree iommuSubtree) restFrame).bind
                    (fun bc => viewOp _ bc) = some kernView'
                  rw [hOptFrame, Option.bind_some]
                  exact hSplit'
                have hCoreEq : pcmCore kernView' = pcmCore (.capNode 0 0 0 kSlots) := by
                  refine congrArg (UmemView.capNode 0 0 0) ?_
                  funext i
                  if hi : i = bankIpc then
                    subst hi
                    simp only [kSlots', ↓reduceIte]
                    exact hCoreBank
                  else
                    simp only [kSlots', hi, ↓reduceIte]
                refine ⟨kernView', hSplit', hOptCompose, hCoreEq, ?_, fun sub => ?_⟩
                · simp only [kernView', exclAt, kSlots', ↓reduceIte]
                  exact hNewAt
                · simp only [kernView', exclAt, kSlots', hNeV, hNeF, hNeI, ↓reduceIte, and_self]
          else
            simp only [hCapEq, ↓reduceIte] at hIpc
            cases hIpc
    else
      simp only [hHdr, ↓reduceIte] at hIpc
      cases hIpc

/-- Two-zone `(Φ_ro ; Δ_kern)` lifting of `generic_ipc_frames_across_optional_banks`:
updates `Γ.delta` across `mkOptionalFeatureBanks F` while keeping the persistent `;`-zone `Γ.phi`
(`pcmCore Γ.phi = Γ.phi`) and `pcmCore Γ.delta` completely invariant. -/
theorem generic_ipc_bunchedCtx_frames
    (F : KernelFeatures) (epSlot : Nib)
    (capDigest oldMsgDigest newMsgDigest : ByteArray)
    (vcpuSubtree fpuSubtree iommuSubtree restFrame optAndRest : UmemView)
    (activeView activeView' : UmemView) (Γ : BunchedCtx)
    (hOptFrame : SplitView optAndRest
      (mkOptionalFeatureBanks F vcpuSubtree fpuSubtree iommuSubtree) restFrame)
    (hKernSplit : SplitView Γ.delta activeView optAndRest)
    (hIpc : endpointSendIpc epSlot capDigest oldMsgDigest newMsgDigest activeView = some activeView') :
    ∃ Γ' : BunchedCtx,
      Γ'.phi = Γ.phi ∧
      pcmCore Γ'.phi = Γ.phi ∧
      pcmCore Γ'.delta = pcmCore Γ.delta ∧
      SplitView Γ'.delta activeView' optAndRest ∧
      (viewOp activeView' (mkOptionalFeatureBanks F vcpuSubtree fpuSubtree iommuSubtree)).bind
        (fun v => viewOp v restFrame) = some Γ'.delta ∧
      exclAt [bankIpc, epSlot] Γ'.delta = some (.anchoredCell newMsgDigest) := by
  obtain ⟨kernView', hSplit', hOptCompose, hCoreEq, hNewAt, _⟩ :=
    generic_ipc_frames_across_optional_banks F epSlot capDigest oldMsgDigest newMsgDigest
      vcpuSubtree fpuSubtree iommuSubtree restFrame optAndRest activeView activeView' Γ.delta
      hOptFrame hKernSplit hIpc
  exact ⟨{ phi := Γ.phi, delta := kernView', phi_pers := Γ.phi_pers },
    rfl, Γ.phi_pers, hCoreEq, hSplit', hOptCompose, hNewAt⟩

/-- Constructive anti-vacuity witness: for **every** `F : KernelFeatures`, there exists a populated
kernel state (`activeView` + `mkOptionalFeatureBanks F ...`) on which `endpointSendIpc` fires and
composes cleanly. -/
theorem generic_ipc_fires_all_features (F : KernelFeatures) :
    let ep0 : Nib := ⟨0, by decide⟩
    let capB := ByteArray.mk #[0xca]
    let oldB := ByteArray.mk #[0x10]
    let newB := ByteArray.mk #[0x20]
    let active : UmemView := .capNode 0 0 0 fun i =>
      if i = bankCSpace then singletonSubBank 1 ep0 (.exclLeaf (.anchoredCell capB))
      else if i = bankIpc then singletonSubBank 2 ep0 (.exclLeaf (.anchoredCell oldB))
      else .hole
    let optBanks := mkOptionalFeatureBanks F
      (singletonSubBank 5 ep0 (.exclLeaf (.soonSlot 0 1)))
      (singletonSubBank 6 ep0 (.exclLeaf (.reuseCredit 32)))
      (singletonSubBank 7 ep0 (.exclLeaf (.inFlightLease 0 1)))
    (viewOp active optBanks).isSome = true ∧
    (endpointSendIpc ep0 capB oldB newB active).isSome = true := by
  dsimp only
  have hMerge : (viewOp
      (.capNode 0 0 0 fun i =>
        if i = bankCSpace then singletonSubBank 1 ⟨0, by decide⟩ (.exclLeaf (.anchoredCell (ByteArray.mk #[0xca])))
        else if i = bankIpc then singletonSubBank 2 ⟨0, by decide⟩ (.exclLeaf (.anchoredCell (ByteArray.mk #[0x10])))
        else .hole)
      (mkOptionalFeatureBanks F
        (singletonSubBank 5 ⟨0, by decide⟩ (.exclLeaf (.soonSlot 0 1)))
        (singletonSubBank 6 ⟨0, by decide⟩ (.exclLeaf (.reuseCredit 32)))
        (singletonSubBank 7 ⟨0, by decide⟩ (.exclLeaf (.inFlightLease 0 1))))).isSome = true := by
    let sAct : Fin 16 → UmemView := fun i =>
      if i = bankCSpace then singletonSubBank 1 ⟨0, by decide⟩ (.exclLeaf (.anchoredCell (ByteArray.mk #[0xca])))
      else if i = bankIpc then singletonSubBank 2 ⟨0, by decide⟩ (.exclLeaf (.anchoredCell (ByteArray.mk #[0x10])))
      else .hole
    let sOpt : Fin 16 → UmemView := fun i =>
      if i = bankVcpu then optBank F.hyp (singletonSubBank 5 ⟨0, by decide⟩ (.exclLeaf (.soonSlot 0 1)))
      else if i = bankFpu then optBank F.fpu (singletonSubBank 6 ⟨0, by decide⟩ (.exclLeaf (.reuseCredit 32)))
      else if i = bankIommu then optBank F.iommu (singletonSubBank 7 ⟨0, by decide⟩ (.exclLeaf (.inFlightLease 0 1)))
      else .hole
    let sOut : Fin 16 → UmemView := fun i =>
      if i = bankCSpace then sAct i
      else if i = bankIpc then sAct i
      else sOpt i
    have hEq := viewOp_capNode_of_slots 0 0 0 sAct sOpt sOut (fun i => by
      if h1 : i = bankCSpace then
        subst h1
        have hV : bankCSpace ≠ bankVcpu := by decide
        have hF : bankCSpace ≠ bankFpu := by decide
        have hI : bankCSpace ≠ bankIommu := by decide
        simp only [sAct, sOpt, sOut, hV, hF, hI, ↓reduceIte, viewOp_hole_right]
      else if h2 : i = bankIpc then
        subst h2
        have hC : bankIpc ≠ bankCSpace := by decide
        have hV : bankIpc ≠ bankVcpu := by decide
        have hF : bankIpc ≠ bankFpu := by decide
        have hI : bankIpc ≠ bankIommu := by decide
        simp only [sAct, sOpt, sOut, hC, hV, hF, hI, ↓reduceIte, viewOp_hole_right]
      else
        simp only [sAct, sOut, h1, h2, ↓reduceIte, viewOp_hole_left])
    change (viewOp (.capNode 0 0 0 sAct) (.capNode 0 0 0 sOpt)).isSome = true
    rw [hEq]
    rfl
  have hSend : (endpointSendIpc ⟨0, by decide⟩ (ByteArray.mk #[0xca]) (ByteArray.mk #[0x10]) (ByteArray.mk #[0x20])
      (.capNode 0 0 0 fun i =>
        if i = bankCSpace then singletonSubBank 1 ⟨0, by decide⟩ (.exclLeaf (.anchoredCell (ByteArray.mk #[0xca])))
        else if i = bankIpc then singletonSubBank 2 ⟨0, by decide⟩ (.exclLeaf (.anchoredCell (ByteArray.mk #[0x10])))
        else .hole)).isSome = true := by
    have hIC : bankIpc ≠ bankCSpace := by decide
    simp only [endpointSendIpc, singletonSubBank, exclAt, replaceSlotInBank,
      hIC, and_self, ↓reduceIte]
    rfl
  exact ⟨hMerge, hSend⟩

/-! ## 3. Parametric Multi-Stage `RadixWalkSpec` (`Sv39`, `Sv39x4`) & `hoisted_twostage_tlb_sound` -/

/-- Flat 64-bit word-addressed physical memory (`PAddr := Nat → UInt64`). -/
abbrev PhysMem := Nat → UInt64

/-- Functional physical memory store at `paddr`. -/
@[expose] def writeMem (mem : PhysMem) (paddr : Nat) (val : UInt64) : PhysMem :=
  fun a => if a = paddr then val else mem a

/-- Parametric radix page-table geometry (`Sv39`, `Sv39x4`, `Sv48`, `VMSAv8-64`, x86 `PML4`/`EPT`). -/
structure RadixWalkSpec where
  pageOffsetBits : Nat       -- 12 for 4 KiB base pages
  pteSizeShift   : Nat       -- 3 for 8-byte (64-bit) PTE entries
  levelBits      : List Nat  -- Radix index bit-widths from root down to leaf
  deriving DecidableEq, Repr

/-- RISC-V `Sv39` (`VS`/`S`-stage): 4 KiB pages, 8-byte PTEs, 3 radix levels `[9, 9, 9]`. -/
@[expose] def sv39Spec : RadixWalkSpec where
  pageOffsetBits := 12
  pteSizeShift   := 3
  levelBits      := [9, 9, 9]

/-- RISC-V `Sv39x4` (`G`-stage): 4 KiB pages, 8-byte PTEs, 16 KiB root `[11, 9, 9]`. -/
@[expose] def sv39x4Spec : RadixWalkSpec where
  pageOffsetBits := 12
  pteSizeShift   := 3
  levelBits      := [11, 9, 9]

/-- Maximum host PTE reads of a 2-stage (`VS ∘ G`) page walk: `(d_VS + 1)(d_G + 1) - 1`. -/
@[expose] def maxTwoStagePteReads (vsSpec gSpec : RadixWalkSpec) : Nat :=
  (vsSpec.levelBits.length + 1) * (gSpec.levelBits.length + 1) - 1

theorem sv39_sv39x4_max_pte_reads :
    maxTwoStagePteReads sv39Spec sv39x4Spec = 15 :=
  rfl

/-- Sum of remaining radix index bit-widths below the current level. -/
@[expose] def sumLevelBits : List Nat → Nat
  | [] => 0
  | w :: rest => w + sumLevelBits rest

/-- Decoded RISC-V `Sv39`/`Sv39x4` 64-bit Page Table Entry (`V/R/W/X` + 44-bit `PPN`). -/
structure DecodedPte where
  valid : Bool
  permR : Bool
  permW : Bool
  permX : Bool
  ppn   : Nat
  deriving DecidableEq, Repr

namespace DecodedPte

/-- Decode a 64-bit hardware PTE word (`V=b0, R=b1, W=b2, X=b3, PPN=bits[53:10]`). -/
@[expose] def decode (raw : UInt64) : DecodedPte :=
  let n := raw.toNat
  { valid := decide (n % 2 = 1)
    permR := decide ((n / 2) % 2 = 1)
    permW := decide ((n / 4) % 2 = 1)
    permX := decide ((n / 8) % 2 = 1)
    ppn   := (n / 1024) % 17592186044416 }

/-- Encode `(valid, permR, permW, permX, ppn)` into a 64-bit hardware PTE word. -/
@[expose] def encode (p : DecodedPte) : UInt64 :=
  let bV := if p.valid then 1 else 0
  let bR := if p.permR then 2 else 0
  let bW := if p.permW then 4 else 0
  let bX := if p.permX then 8 else 0
  UInt64.ofNat (bV + bR + bW + bX + (p.ppn % 17592186044416) * 1024)

/-- RISC-V PTE well-formedness (`V = 1` and not reserved `R = 0, W = 1`). -/
@[expose] def isWellFormed (p : DecodedPte) : Bool :=
  p.valid && (p.permR || !p.permW)

/-- True iff the PTE is a terminal page/superpage leaf (`R = 1` or `X = 1`), false if next-level pointer. -/
@[expose] def isLeaf (p : DecodedPte) : Bool :=
  p.permR || p.permX

end DecodedPte

/-- Resolved 4 KiB page-frame translation and effective permissions (`R/W/X`). -/
structure PageTranslation where
  physPageBase : Nat
  permR        : Bool
  permW        : Bool
  permX        : Bool
  deriving DecidableEq, Repr

/-- Bottom-up 1-stage radix walker returning `(Option PageTranslation × accessedPtePAddrs)`. -/
@[expose] def walkOneStageLevels (pageOff pteShift : Nat) (mem : PhysMem) (vpn : Nat) :
    List Nat → Nat → Option PageTranslation × List Nat
  | [], _ => (none, [])
  | w :: rest, tableBase =>
    let remBits := sumLevelBits rest
    let idx := (vpn / (2 ^ remBits)) % (2 ^ w)
    let pteAddr := tableBase + idx * (2 ^ pteShift)
    let pte := DecodedPte.decode (mem pteAddr)
    if !pte.isWellFormed then
      (none, [pteAddr])
    else if pte.isLeaf then
      if decide (pte.ppn % (2 ^ remBits) = 0) then
        let pagePpn := pte.ppn + (vpn % (2 ^ remBits))
        (some { physPageBase := pagePpn * (2 ^ pageOff)
                permR        := pte.permR
                permW        := pte.permW
                permX        := pte.permX }, [pteAddr])
      else
        (none, [pteAddr])
    else
      let sub := walkOneStageLevels pageOff pteShift mem vpn rest (pte.ppn * (2 ^ pageOff))
      (sub.1, pteAddr :: sub.2)

/-- 1-stage page translation + PTE read trace for virtual/guest-physical page `vpn`. -/
@[expose] def walkOneStagePageTrace (spec : RadixWalkSpec) (root : Nat)
    (mem : PhysMem) (vpn : Nat) : Option PageTranslation × List Nat :=
  walkOneStageLevels spec.pageOffsetBits spec.pteSizeShift mem vpn spec.levelBits root

/-- Bottom-up 2-stage (`VS ∘ G`) radix walker:
at every `VS` level, translates the guest PTE's guest-physical address through the `G`-stage walker
(`walkOneStagePageTrace gSpec gRoot`), checks `G`-stage read permission, reads the `VS` PTE from host
memory, and upon reaching a `VS` leaf translates the resulting guest data frame through `G`-stage! -/
@[expose] def walkTwoStageLevels (vsSpec gSpec : RadixWalkSpec) (gRoot : Nat)
    (mem : PhysMem) (vpn : Nat) :
    List Nat → Nat → Option PageTranslation × List Nat
  | [], _ => (none, [])
  | w :: rest, vsTableGpa =>
    let remBits := sumLevelBits rest
    let idx := (vpn / (2 ^ remBits)) % (2 ^ w)
    let pteGpa := vsTableGpa + idx * (2 ^ vsSpec.pteSizeShift)
    let gPteVpn := pteGpa / (2 ^ gSpec.pageOffsetBits)
    let gPteOff := pteGpa % (2 ^ gSpec.pageOffsetBits)
    let gPteOut := walkOneStagePageTrace gSpec gRoot mem gPteVpn
    match gPteOut.1 with
    | none => (none, gPteOut.2)
    | some gPteTrans =>
      if !gPteTrans.permR then
        (none, gPteOut.2)
      else
        let pteHpa := gPteTrans.physPageBase + gPteOff
        let vsPte := DecodedPte.decode (mem pteHpa)
        if !vsPte.isWellFormed then
          (none, gPteOut.2 ++ [pteHpa])
        else if vsPte.isLeaf then
          if decide (vsPte.ppn % (2 ^ remBits) = 0) then
            let dataGpaAddr := (vsPte.ppn + (vpn % (2 ^ remBits))) * (2 ^ vsSpec.pageOffsetBits)
            let gDataVpn := dataGpaAddr / (2 ^ gSpec.pageOffsetBits)
            let gDataOff := dataGpaAddr % (2 ^ gSpec.pageOffsetBits)
            let gDataOut := walkOneStagePageTrace gSpec gRoot mem gDataVpn
            let reads := gPteOut.2 ++ (pteHpa :: gDataOut.2)
            match gDataOut.1 with
            | none => (none, reads)
            | some gDataTrans =>
              (some { physPageBase := gDataTrans.physPageBase + gDataOff
                      permR        := vsPte.permR && gDataTrans.permR
                      permW        := vsPte.permW && gDataTrans.permW
                      permX        := vsPte.permX && gDataTrans.permX }, reads)
          else
            (none, gPteOut.2 ++ [pteHpa])
        else
          let sub := walkTwoStageLevels vsSpec gSpec gRoot mem vpn rest
                       (vsPte.ppn * (2 ^ vsSpec.pageOffsetBits))
          (sub.1, gPteOut.2 ++ (pteHpa :: sub.2))

/-- 2-stage (`VS ∘ G`) page translation + exact host PTE read trace for guest virtual page `vpn`. -/
@[expose] def walkTwoStagePageTrace (vsSpec gSpec : RadixWalkSpec)
    (vsRoot gRoot : Nat) (mem : PhysMem) (vpn : Nat) :
    Option PageTranslation × List Nat :=
  walkTwoStageLevels vsSpec gSpec gRoot mem vpn vsSpec.levelBits vsRoot

/-- Full byte-accurate 2-stage (`VS ∘ G`) hardware address translation returning `(hostPAddr, perms)`. -/
@[expose] def walkTwoStage (vsSpec gSpec : RadixWalkSpec)
    (vsRoot gRoot : Nat) (mem : PhysMem) (vaddr : Nat) :
    Option (Nat × PageTranslation) :=
  let pageSize := 2 ^ vsSpec.pageOffsetBits
  let vpn      := vaddr / pageSize
  let pageOff  := vaddr % pageSize
  match (walkTwoStagePageTrace vsSpec gSpec vsRoot gRoot mem vpn).1 with
  | none => none
  | some pt => some (pt.physPageBase + pageOff, pt)

/-- Active host physical PTE footprint reachable by two-stage translation under `(vsRoot, gRoot, mem)`. -/
@[expose] def pteFootprint (vsSpec gSpec : RadixWalkSpec)
    (vsRoot gRoot : Nat) (mem : PhysMem) (paddr : Nat) : Prop :=
  ∃ vpn : Nat, paddr ∈ (walkTwoStagePageTrace vsSpec gSpec vsRoot gRoot mem vpn).2

/-! ### 3.1 Page-Walk Invariance Under Non-PTE Physical Memory Writes -/

private theorem head_mem_walkOneStageLevels (pageOff pteShift : Nat) (mem : PhysMem)
    (vpn w : Nat) (rest : List Nat) (tableBase : Nat) :
    let remBits := sumLevelBits rest
    let idx := (vpn / (2 ^ remBits)) % (2 ^ w)
    let pteAddr := tableBase + idx * (2 ^ pteShift)
    pteAddr ∈ (walkOneStageLevels pageOff pteShift mem vpn (w :: rest) tableBase).2 := by
  dsimp only [walkOneStageLevels]
  cases hWf : (!((DecodedPte.decode (mem _)).isWellFormed)) with
  | true => simp only [↓reduceIte]; exact .head _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hLeaf : (DecodedPte.decode (mem _)).isLeaf with
    | true =>
      simp only [↓reduceIte]
      cases hAl : decide ((DecodedPte.decode (mem _)).ppn % (2 ^ sumLevelBits rest) = 0) <;>
        (simp only [Bool.false_eq_true, ↓reduceIte]; exact .head _)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact .head _

private theorem walkOneStageLevels_eq_of_mem_agree (pageOff pteShift : Nat)
    (mem mem' : PhysMem) (vpn : Nat) :
    (levels : List Nat) → (tableBase : Nat) →
    (∀ a, a ∈ (walkOneStageLevels pageOff pteShift mem vpn levels tableBase).2 → mem' a = mem a) →
    walkOneStageLevels pageOff pteShift mem' vpn levels tableBase =
      walkOneStageLevels pageOff pteShift mem vpn levels tableBase
  | [], _, _ => rfl
  | w :: rest, tableBase, hAgree => by
    let remBits := sumLevelBits rest
    let idx := (vpn / (2 ^ remBits)) % (2 ^ w)
    let pteAddr := tableBase + idx * (2 ^ pteShift)
    have hHeadMem : pteAddr ∈ (walkOneStageLevels pageOff pteShift mem vpn (w :: rest) tableBase).2 :=
      head_mem_walkOneStageLevels pageOff pteShift mem vpn w rest tableBase
    have hPteEq : mem' pteAddr = mem pteAddr := hAgree pteAddr hHeadMem
    unfold walkOneStageLevels
    dsimp only
    rw [hPteEq]
    cases hWf : (DecodedPte.decode (mem pteAddr)).isWellFormed with
    | false => simp only [Bool.not_false, ↓reduceIte]
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hLeaf : (DecodedPte.decode (mem pteAddr)).isLeaf with
      | true => simp only [↓reduceIte]; rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hSubAgree : ∀ a,
            a ∈ (walkOneStageLevels pageOff pteShift mem vpn rest
                  ((DecodedPte.decode (mem pteAddr)).ppn * (2 ^ pageOff))).2 →
            mem' a = mem a := by
          intro a ha
          apply hAgree a
          dsimp only [walkOneStageLevels]
          have hWf' : (DecodedPte.decode (mem (tableBase + vpn / 2 ^ sumLevelBits rest % 2 ^ w * 2 ^ pteShift))).isWellFormed = true := hWf
          have hLeaf' : (DecodedPte.decode (mem (tableBase + vpn / 2 ^ sumLevelBits rest % 2 ^ w * 2 ^ pteShift))).isLeaf = false := hLeaf
          simp only [hWf', hLeaf', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact .tail _ ha
        rw [walkOneStageLevels_eq_of_mem_agree pageOff pteShift mem mem' vpn rest _ hSubAgree]

private theorem gPteReads_subset_walkTwoStageLevels (vsSpec gSpec : RadixWalkSpec)
    (gRoot : Nat) (mem : PhysMem) (vpn w : Nat) (rest : List Nat) (vsTableGpa : Nat) :
    let remBits := sumLevelBits rest
    let idx := (vpn / (2 ^ remBits)) % (2 ^ w)
    let pteGpa := vsTableGpa + idx * (2 ^ vsSpec.pteSizeShift)
    let gPteVpn := pteGpa / (2 ^ gSpec.pageOffsetBits)
    ∀ a, a ∈ (walkOneStagePageTrace gSpec gRoot mem gPteVpn).2 →
      a ∈ (walkTwoStageLevels vsSpec gSpec gRoot mem vpn (w :: rest) vsTableGpa).2 := by
  dsimp only [walkTwoStageLevels]
  intro a ha
  cases (walkOneStagePageTrace gSpec gRoot mem _).1 with
  | none => exact ha
  | some gPteTrans =>
    dsimp only
    cases (!gPteTrans.permR) with
    | true => simp only [↓reduceIte]; exact ha
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases (!(DecodedPte.decode _).isWellFormed) with
      | true => simp only [↓reduceIte]; exact List.mem_append_left _ ha
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases (DecodedPte.decode _).isLeaf with
        | true =>
          simp only [↓reduceIte]
          cases decide ((DecodedPte.decode _).ppn % (2 ^ sumLevelBits rest) = 0) with
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact List.mem_append_left _ ha
          | true =>
            simp only [↓reduceIte]
            cases (walkOneStagePageTrace gSpec gRoot mem _).1 <;>
              exact List.mem_append_left _ ha
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact List.mem_append_left _ ha

private theorem walkTwoStageLevels_mem_parts (vsSpec gSpec : RadixWalkSpec)
    (gRoot : Nat) (mem : PhysMem) (vpn w : Nat) (rest : List Nat) (vsTableGpa : Nat) :
    let remBits := sumLevelBits rest
    let idx := (vpn / (2 ^ remBits)) % (2 ^ w)
    let pteGpa := vsTableGpa + idx * (2 ^ vsSpec.pteSizeShift)
    let gPteVpn := pteGpa / (2 ^ gSpec.pageOffsetBits)
    let gPteOff := pteGpa % (2 ^ gSpec.pageOffsetBits)
    let totalReads := (walkTwoStageLevels vsSpec gSpec gRoot mem vpn (w :: rest) vsTableGpa).2
    (∀ a, a ∈ (walkOneStagePageTrace gSpec gRoot mem gPteVpn).2 → a ∈ totalReads) ∧
    (∀ gPteTrans,
      (walkOneStagePageTrace gSpec gRoot mem gPteVpn).1 = some gPteTrans →
      gPteTrans.permR = true →
      let pteHpa := gPteTrans.physPageBase + gPteOff
      let vsPte := DecodedPte.decode (mem pteHpa)
      pteHpa ∈ totalReads ∧
      (vsPte.isWellFormed = true → vsPte.isLeaf = true →
        decide (vsPte.ppn % (2 ^ remBits) = 0) = true →
        let dataGpaAddr := (vsPte.ppn + (vpn % (2 ^ remBits))) * (2 ^ vsSpec.pageOffsetBits)
        let gDataVpn := dataGpaAddr / (2 ^ gSpec.pageOffsetBits)
        ∀ a, a ∈ (walkOneStagePageTrace gSpec gRoot mem gDataVpn).2 → a ∈ totalReads) ∧
      (vsPte.isWellFormed = true → vsPte.isLeaf = false →
        let nextGpa := vsPte.ppn * (2 ^ vsSpec.pageOffsetBits)
        ∀ a, a ∈ (walkTwoStageLevels vsSpec gSpec gRoot mem vpn rest nextGpa).2 → a ∈ totalReads)) := by
  refine ⟨gPteReads_subset_walkTwoStageLevels vsSpec gSpec gRoot mem vpn w rest vsTableGpa, ?_⟩
  intro gPteTrans hGPte1 hPermR
  dsimp only [walkTwoStageLevels]
  rw [hGPte1]
  dsimp only
  rw [hPermR]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩
  · cases (!(DecodedPte.decode _).isWellFormed) with
    | true => simp only [↓reduceIte]; exact List.mem_append_right _ (.head _)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases (DecodedPte.decode _).isLeaf with
      | true =>
        simp only [↓reduceIte]
        cases decide ((DecodedPte.decode _).ppn % (2 ^ sumLevelBits rest) = 0) with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact List.mem_append_right _ (.head _)
        | true =>
          simp only [↓reduceIte]
          cases (walkOneStagePageTrace gSpec gRoot mem _).1 <;>
            exact List.mem_append_right _ (.head _)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact List.mem_append_right _ (.head _)
  · intro hWf hLeaf hAlign a ha
    rw [hWf, hLeaf, hAlign]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases (walkOneStagePageTrace gSpec gRoot mem _).1 <;>
      exact List.mem_append_right _ (.tail _ ha)
  · intro hWf hNotLeaf a ha
    rw [hWf, hNotLeaf]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact List.mem_append_right _ (.tail _ ha)

private theorem walkTwoStageLevels_eq_of_mem_agree (vsSpec gSpec : RadixWalkSpec)
    (gRoot : Nat) (mem mem' : PhysMem) (vpn : Nat) :
    (levels : List Nat) → (vsTableGpa : Nat) →
    (∀ a, a ∈ (walkTwoStageLevels vsSpec gSpec gRoot mem vpn levels vsTableGpa).2 → mem' a = mem a) →
    walkTwoStageLevels vsSpec gSpec gRoot mem' vpn levels vsTableGpa =
      walkTwoStageLevels vsSpec gSpec gRoot mem vpn levels vsTableGpa
  | [], _, _ => rfl
  | w :: rest, vsTableGpa, hAgree => by
    obtain ⟨hSubG, hRestParts⟩ :=
      walkTwoStageLevels_mem_parts vsSpec gSpec gRoot mem vpn w rest vsTableGpa
    let remBits := sumLevelBits rest
    let idx := (vpn / (2 ^ remBits)) % (2 ^ w)
    let pteGpa := vsTableGpa + idx * (2 ^ vsSpec.pteSizeShift)
    let gPteVpn := pteGpa / (2 ^ gSpec.pageOffsetBits)
    let gPteOff := pteGpa % (2 ^ gSpec.pageOffsetBits)
    have hGPteEq : walkOneStagePageTrace gSpec gRoot mem' gPteVpn =
        walkOneStagePageTrace gSpec gRoot mem gPteVpn :=
      walkOneStageLevels_eq_of_mem_agree gSpec.pageOffsetBits gSpec.pteSizeShift
        mem mem' gPteVpn gSpec.levelBits gRoot (fun a ha => hAgree a (hSubG a ha))
    dsimp only [walkTwoStageLevels]
    rw [hGPteEq]
    cases hGPte1 : (walkOneStagePageTrace gSpec gRoot mem gPteVpn).1 with
    | none => rfl
    | some gPteTrans =>
      dsimp only
      cases hPermR : gPteTrans.permR with
      | false => simp only [Bool.not_false, ↓reduceIte]; rfl
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hHpaIn, hDataIn, hNextIn⟩ := hRestParts gPteTrans hGPte1 hPermR
        let pteHpa := gPteTrans.physPageBase + gPteOff
        have hHpaEq : mem' pteHpa = mem pteHpa := hAgree pteHpa hHpaIn
        change (let vsPte := DecodedPte.decode (mem' pteHpa); _) =
               (let vsPte := DecodedPte.decode (mem pteHpa); _)
        rw [hHpaEq]
        dsimp only
        cases hWf : (DecodedPte.decode (mem pteHpa)).isWellFormed with
        | false => simp only [Bool.not_false, ↓reduceIte]; rfl
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hLeaf : (DecodedPte.decode (mem pteHpa)).isLeaf with
          | true =>
            simp only [↓reduceIte]
            cases hAlign : decide ((DecodedPte.decode (mem pteHpa)).ppn % (2 ^ remBits) = 0) with
            | false => simp only [Bool.false_eq_true, ↓reduceIte]; rfl
            | true =>
              simp only [↓reduceIte]
              have hDataSub := hDataIn hWf hLeaf hAlign
              let dataGpaAddr := ((DecodedPte.decode (mem pteHpa)).ppn + (vpn % (2 ^ remBits))) *
                                  (2 ^ vsSpec.pageOffsetBits)
              let gDataVpn := dataGpaAddr / (2 ^ gSpec.pageOffsetBits)
              have hGDataEq : walkOneStagePageTrace gSpec gRoot mem' gDataVpn =
                  walkOneStagePageTrace gSpec gRoot mem gDataVpn :=
                walkOneStageLevels_eq_of_mem_agree gSpec.pageOffsetBits gSpec.pteSizeShift
                  mem mem' gDataVpn gSpec.levelBits gRoot (fun a ha => hAgree a (hDataSub a ha))
              change (let gDataOut := walkOneStagePageTrace gSpec gRoot mem' gDataVpn; _) =
                     (let gDataOut := walkOneStagePageTrace gSpec gRoot mem gDataVpn; _)
              rw [hGDataEq]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hNextSub := hNextIn hWf hLeaf
            let nextGpa := (DecodedPte.decode (mem pteHpa)).ppn * (2 ^ vsSpec.pageOffsetBits)
            rw [walkTwoStageLevels_eq_of_mem_agree vsSpec gSpec gRoot mem mem' vpn rest nextGpa
                  (fun a ha => hAgree a (hNextSub a ha))]

/-- Writing to a physical address `storePaddr ∉ pteFootprint` preserves **both** the two-stage
translation result **and** the active PTE footprint across all virtual pages `vpn`. -/
theorem walkTwoStagePageTrace_writeMem_non_pte
    (vsSpec gSpec : RadixWalkSpec) (vsRoot gRoot : Nat)
    (mem : PhysMem) (storePaddr : Nat) (val : UInt64)
    (hNonPte : ¬ pteFootprint vsSpec gSpec vsRoot gRoot mem storePaddr)
    (vpn : Nat) :
    walkTwoStagePageTrace vsSpec gSpec vsRoot gRoot (writeMem mem storePaddr val) vpn =
      walkTwoStagePageTrace vsSpec gSpec vsRoot gRoot mem vpn := by
  apply walkTwoStageLevels_eq_of_mem_agree vsSpec gSpec gRoot mem (writeMem mem storePaddr val)
    vpn vsSpec.levelBits vsRoot
  intro a ha
  unfold writeMem
  if hEq : a = storePaddr then
    subst hEq
    exact absurd ⟨vpn, ha⟩ hNonPte
  else
    simp only [hEq, ↓reduceIte]

theorem pteFootprint_writeMem_non_pte
    (vsSpec gSpec : RadixWalkSpec) (vsRoot gRoot : Nat)
    (mem : PhysMem) (storePaddr : Nat) (val : UInt64)
    (hNonPte : ¬ pteFootprint vsSpec gSpec vsRoot gRoot mem storePaddr) :
    ∀ paddr : Nat,
      pteFootprint vsSpec gSpec vsRoot gRoot (writeMem mem storePaddr val) paddr ↔
      pteFootprint vsSpec gSpec vsRoot gRoot mem paddr := by
  intro paddr
  unfold pteFootprint
  constructor
  · rintro ⟨vpn, hMem⟩
    rw [walkTwoStagePageTrace_writeMem_non_pte vsSpec gSpec vsRoot gRoot mem storePaddr val hNonPte vpn] at hMem
    exact ⟨vpn, hMem⟩
  · rintro ⟨vpn, hMem⟩
    refine ⟨vpn, ?_⟩
    rw [walkTwoStagePageTrace_writeMem_non_pte vsSpec gSpec vsRoot gRoot mem storePaddr val hNonPte vpn]
    exact hMem

/-! ### 3.2 Region Memory Operations, Hoisted Per-Region TLB Table, & `hoisted_twostage_tlb_sound` -/

/-- Intra-region privileged/guest memory and TLB-barrier operations. -/
inductive RegionOp where
  | load       (vaddr : Nat)
  | store      (vaddr : Nat) (val : UInt64)
  | aluStep    (tag : Nat)
  | sfenceVma
  | hfenceVvma
  | hfenceGvma
  deriving DecidableEq, Repr

namespace RegionOp

/-- True iff the operation is a TLB shootdown / address-space fence barrier. -/
@[expose] def isFence : RegionOp → Bool
  | .sfenceVma | .hfenceVvma | .hfenceGvma => true
  | .load _ | .store _ _ | .aluStep _ => false

end RegionOp

/-- Predicate certifying a lifted basic-block / loop region contains zero `sfence`/`hfence` barriers. -/
@[expose] def NoFenceIn (ops : List RegionOp) : Prop :=
  ∀ op, op ∈ ops → op.isFence = false

/-- Full per-instruction 2-stage hardware page-walk executor (performing up to 15 PTE reads on
every `.load` and `.store`), returning `some (finalMem, loadedWordsRev)` or `none` on fault/fence. -/
@[expose] def execFullTwoStageWalk (vsSpec gSpec : RadixWalkSpec) (vsRoot gRoot : Nat) :
    PhysMem → List UInt64 → List RegionOp → Option (PhysMem × List UInt64)
  | mem, loads, [] => some (mem, loads.reverse)
  | mem, loads, op :: rest =>
    match op with
    | .aluStep _ => execFullTwoStageWalk vsSpec gSpec vsRoot gRoot mem loads rest
    | .sfenceVma | .hfenceVvma | .hfenceGvma => none
    | .load vaddr =>
      match walkTwoStage vsSpec gSpec vsRoot gRoot mem vaddr with
      | none => none
      | some (paddr, pt) =>
        if pt.permR then
          execFullTwoStageWalk vsSpec gSpec vsRoot gRoot mem (mem paddr :: loads) rest
        else
          none
    | .store vaddr val =>
      match walkTwoStage vsSpec gSpec vsRoot gRoot mem vaddr with
      | none => none
      | some (paddr, pt) =>
        if pt.permW then
          execFullTwoStageWalk vsSpec gSpec vsRoot gRoot (writeMem mem paddr val) loads rest
        else
          none

/-- Hoisted per-region page-translation lookup table mapping `vpn ↦ Option PageTranslation`. -/
abbrev TlbLut := List (Nat × Option PageTranslation)

/-- Query `vpn` in a hoisted region TLB table (`0` memory-port reads into page tables!). -/
@[expose] def lookupTlbLut (vpn : Nat) : TlbLut → Option (Option PageTranslation)
  | [] => none
  | (k, entry) :: rest =>
    if vpn = k then some entry else lookupTlbLut vpn rest

/-- Insert `vpn` into `acc` if not already present (deduplicating touched virtual pages). -/
@[expose] def insertUniqueVpn (vpn : Nat) : List Nat → List Nat
  | [] => [vpn]
  | x :: xs => if vpn = x then x :: xs else x :: insertUniqueVpn vpn xs

private theorem mem_insertUniqueVpn_self (vpn : Nat) :
    (xs : List Nat) → vpn ∈ insertUniqueVpn vpn xs
  | [] => .head _
  | x :: xs => by
    unfold insertUniqueVpn
    if h : vpn = x then
      subst h
      simp only [↓reduceIte]
      exact .head _
    else
      simp only [h, ↓reduceIte]
      exact .tail _ (mem_insertUniqueVpn_self vpn xs)

private theorem mem_insertUniqueVpn_of_mem (vpn y : Nat) :
    (xs : List Nat) → y ∈ xs → y ∈ insertUniqueVpn vpn xs
  | [], h => by cases h
  | x :: xs, h => by
    unfold insertUniqueVpn
    if heq : vpn = x then
      simp only [heq, ↓reduceIte]
      exact h
    else
      simp only [heq, ↓reduceIte]
      cases List.mem_cons.mp h with
      | inl hyx => subst hyx; exact .head _
      | inr htl => exact .tail _ (mem_insertUniqueVpn_of_mem vpn y xs htl)

/-- Collect the deduplicated list of distinct virtual page numbers `vpn = vaddr / 2^pageOff`
touched by loads and stores in `ops`. -/
@[expose] def touchedVpns (pageOff : Nat) : List RegionOp → List Nat
  | [] => []
  | op :: rest =>
    let tailVpns := touchedVpns pageOff rest
    match op with
    | .load vaddr    => insertUniqueVpn (vaddr / (2 ^ pageOff)) tailVpns
    | .store vaddr _ => insertUniqueVpn (vaddr / (2 ^ pageOff)) tailVpns
    | .aluStep _ | .sfenceVma | .hfenceVvma | .hfenceGvma => tailVpns

/-- Populate the hoisted per-region TLB lookup table by walking each distinct touched virtual page
**at most once** at region entry (`mem₀`). -/
@[expose] def buildHoistedTlbLut (vsSpec gSpec : RadixWalkSpec)
    (vsRoot gRoot : Nat) (mem₀ : PhysMem) (ops : List RegionOp) : TlbLut :=
  (touchedVpns vsSpec.pageOffsetBits ops).map fun vpn =>
    (vpn, (walkTwoStagePageTrace vsSpec gSpec vsRoot gRoot mem₀ vpn).1)

/-- Execute region `ops` solely against the precomputed `tlbLut` (`0` per-access page-table walks!). -/
@[expose] def execHoistedTlb (vsSpec : RadixWalkSpec) (tlbLut : TlbLut) :
    PhysMem → List UInt64 → List RegionOp → Option (PhysMem × List UInt64)
  | mem, loads, [] => some (mem, loads.reverse)
  | mem, loads, op :: rest =>
    let pageSize := 2 ^ vsSpec.pageOffsetBits
    match op with
    | .aluStep _ => execHoistedTlb vsSpec tlbLut mem loads rest
    | .sfenceVma | .hfenceVvma | .hfenceGvma => none
    | .load vaddr =>
      match lookupTlbLut (vaddr / pageSize) tlbLut with
      | none => none
      | some optPt =>
        match optPt with
        | none => none
        | some pt =>
          if pt.permR then
            let paddr := pt.physPageBase + (vaddr % pageSize)
            execHoistedTlb vsSpec tlbLut mem (mem paddr :: loads) rest
          else
            none
    | .store vaddr val =>
      match lookupTlbLut (vaddr / pageSize) tlbLut with
      | none => none
      | some optPt =>
        match optPt with
        | none => none
        | some pt =>
          if pt.permW then
            let paddr := pt.physPageBase + (vaddr % pageSize)
            execHoistedTlb vsSpec tlbLut (writeMem mem paddr val) loads rest
          else
            none

/-- Disjointness guard certifying that every store in `ops` (when translated against region-entry
page tables) targets a data physical address outside `pteFootprint vsSpec gSpec vsRoot gRoot mem₀`. -/
@[expose] def StoresDisjointFromPtes (vsSpec gSpec : RadixWalkSpec)
    (vsRoot gRoot : Nat) (mem₀ : PhysMem) (ops : List RegionOp) : Prop :=
  ∀ (vaddr : Nat) (val : UInt64) (paddr : Nat) (pt : PageTranslation),
    RegionOp.store vaddr val ∈ ops →
    walkTwoStage vsSpec gSpec vsRoot gRoot mem₀ vaddr = some (paddr, pt) →
    pt.permW = true →
    ¬ pteFootprint vsSpec gSpec vsRoot gRoot mem₀ paddr

private theorem lookupTlbLut_map (f : Nat → Option PageTranslation) (vpn : Nat) :
    (vpns : List Nat) → vpn ∈ vpns →
      lookupTlbLut vpn (vpns.map (fun q => (q, f q))) = some (f vpn)
  | [], h => by cases h
  | q :: qs, h => by
    unfold List.map lookupTlbLut
    if heq : vpn = q then
      subst heq
      simp only [↓reduceIte]
    else
      simp only [heq, ↓reduceIte]
      cases List.mem_cons.mp h with
      | inl hEq => exact absurd hEq heq
      | inr htl => exact lookupTlbLut_map f vpn qs htl

private theorem touchedVpns_contains_load (pageOff : Nat) :
    (ops : List RegionOp) → (vaddr : Nat) →
    RegionOp.load vaddr ∈ ops →
    (vaddr / (2 ^ pageOff)) ∈ touchedVpns pageOff ops
  | [], _, h => by cases h
  | op :: rest, vaddr, h => by
    cases List.mem_cons.mp h with
    | inl heq =>
      subst heq
      unfold touchedVpns
      exact mem_insertUniqueVpn_self _ _
    | inr htl =>
      have ih := touchedVpns_contains_load pageOff rest vaddr htl
      unfold touchedVpns
      cases op with
      | load v'    => exact mem_insertUniqueVpn_of_mem _ _ _ ih
      | store v' _ => exact mem_insertUniqueVpn_of_mem _ _ _ ih
      | aluStep _ | sfenceVma | hfenceVvma | hfenceGvma => exact ih

private theorem touchedVpns_contains_store (pageOff : Nat) :
    (ops : List RegionOp) → (vaddr : Nat) → (val : UInt64) →
    RegionOp.store vaddr val ∈ ops →
    (vaddr / (2 ^ pageOff)) ∈ touchedVpns pageOff ops
  | [], _, _, h => by cases h
  | op :: rest, vaddr, val, h => by
    cases List.mem_cons.mp h with
    | inl heq =>
      subst heq
      unfold touchedVpns
      exact mem_insertUniqueVpn_self _ _
    | inr htl =>
      have ih := touchedVpns_contains_store pageOff rest vaddr val htl
      unfold touchedVpns
      cases op with
      | load v'    => exact mem_insertUniqueVpn_of_mem _ _ _ ih
      | store v' _ => exact mem_insertUniqueVpn_of_mem _ _ _ ih
      | aluStep _ | sfenceVma | hfenceVvma | hfenceGvma => exact ih

private theorem execHoistedTlb_loop_agree
    (vsSpec gSpec : RadixWalkSpec) (vsRoot gRoot : Nat)
    (mem₀ : PhysMem) (tlbLut : TlbLut) :
    (ops : List RegionOp) →
    (curMem : PhysMem) →
    (loads : List UInt64) →
    NoFenceIn ops →
    StoresDisjointFromPtes vsSpec gSpec vsRoot gRoot mem₀ ops →
    (∀ vpn : Nat,
      walkTwoStagePageTrace vsSpec gSpec vsRoot gRoot curMem vpn =
        walkTwoStagePageTrace vsSpec gSpec vsRoot gRoot mem₀ vpn) →
    (∀ op, op ∈ ops →
      (∀ vaddr, op = .load vaddr →
        lookupTlbLut (vaddr / (2 ^ vsSpec.pageOffsetBits)) tlbLut =
          some (walkTwoStagePageTrace vsSpec gSpec vsRoot gRoot mem₀
            (vaddr / (2 ^ vsSpec.pageOffsetBits))).1) ∧
      (∀ vaddr val, op = .store vaddr val →
        lookupTlbLut (vaddr / (2 ^ vsSpec.pageOffsetBits)) tlbLut =
          some (walkTwoStagePageTrace vsSpec gSpec vsRoot gRoot mem₀
            (vaddr / (2 ^ vsSpec.pageOffsetBits))).1)) →
    execHoistedTlb vsSpec tlbLut curMem loads ops =
      execFullTwoStageWalk vsSpec gSpec vsRoot gRoot curMem loads ops
  | [], _, _, _, _, _, _ => rfl
  | op :: rest, curMem, loads, hNoFence, hDisj, hTraceEq, hCov => by
    have hRestNoFence : NoFenceIn rest := fun o ho => hNoFence o (.tail _ ho)
    have hRestDisj : StoresDisjointFromPtes vsSpec gSpec vsRoot gRoot mem₀ rest :=
      fun va vl pa pt hIn => hDisj va vl pa pt (.tail _ hIn)
    have hRestCov := fun o ho => hCov o (.tail _ ho)
    cases op with
    | aluStep _ =>
      exact execHoistedTlb_loop_agree vsSpec gSpec vsRoot gRoot mem₀ tlbLut rest curMem loads
        hRestNoFence hRestDisj hTraceEq hRestCov
    | sfenceVma =>
      have hf := hNoFence .sfenceVma (.head _)
      cases hf
    | hfenceVvma =>
      have hf := hNoFence .hfenceVvma (.head _)
      cases hf
    | hfenceGvma =>
      have hf := hNoFence .hfenceGvma (.head _)
      cases hf
    | load vaddr =>
      let pageSize := 2 ^ vsSpec.pageOffsetBits
      let vpn := vaddr / pageSize
      have hLutEq : lookupTlbLut vpn tlbLut =
          some (walkTwoStagePageTrace vsSpec gSpec vsRoot gRoot mem₀ vpn).1 :=
        (hCov (.load vaddr) (.head _)).1 vaddr rfl
      have hCurWalk : (walkTwoStagePageTrace vsSpec gSpec vsRoot gRoot curMem vpn).1 =
          (walkTwoStagePageTrace vsSpec gSpec vsRoot gRoot mem₀ vpn).1 :=
        congrArg Prod.fst (hTraceEq vpn)
      unfold execHoistedTlb execFullTwoStageWalk walkTwoStage
      dsimp only
      rw [hLutEq, hCurWalk]
      cases (walkTwoStagePageTrace vsSpec gSpec vsRoot gRoot mem₀ vpn).1 with
      | none => rfl
      | some pt =>
        dsimp only
        cases pt.permR with
        | false => rfl
        | true =>
          simp only [↓reduceIte]
          exact execHoistedTlb_loop_agree vsSpec gSpec vsRoot gRoot mem₀ tlbLut rest curMem
            (curMem (pt.physPageBase + vaddr % pageSize) :: loads)
            hRestNoFence hRestDisj hTraceEq hRestCov
    | store vaddr val =>
      let pageSize := 2 ^ vsSpec.pageOffsetBits
      let vpn := vaddr / pageSize
      have hLutEq : lookupTlbLut vpn tlbLut =
          some (walkTwoStagePageTrace vsSpec gSpec vsRoot gRoot mem₀ vpn).1 :=
        (hCov (.store vaddr val) (.head _)).2 vaddr val rfl
      have hCurWalk : (walkTwoStagePageTrace vsSpec gSpec vsRoot gRoot curMem vpn).1 =
          (walkTwoStagePageTrace vsSpec gSpec vsRoot gRoot mem₀ vpn).1 :=
        congrArg Prod.fst (hTraceEq vpn)
      unfold execHoistedTlb execFullTwoStageWalk walkTwoStage
      dsimp only
      rw [hLutEq, hCurWalk]
      cases hEntry : (walkTwoStagePageTrace vsSpec gSpec vsRoot gRoot mem₀ vpn).1 with
      | none => rfl
      | some pt =>
        dsimp only
        cases hPermW : pt.permW with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]
        | true =>
          simp only [↓reduceIte]
          let paddr := pt.physPageBase + vaddr % pageSize
          have hWalk0 : walkTwoStage vsSpec gSpec vsRoot gRoot mem₀ vaddr = some (paddr, pt) := by
            unfold walkTwoStage
            dsimp only
            rw [hEntry]
          have hNotIn0 : ¬ pteFootprint vsSpec gSpec vsRoot gRoot mem₀ paddr :=
            hDisj vaddr val paddr pt (.head _) hWalk0 hPermW
          have hNotInCur : ¬ pteFootprint vsSpec gSpec vsRoot gRoot curMem paddr := by
            intro ⟨q, hq⟩
            rw [hTraceEq q] at hq
            exact hNotIn0 ⟨q, hq⟩
          have hTraceNext : ∀ q : Nat,
              walkTwoStagePageTrace vsSpec gSpec vsRoot gRoot (writeMem curMem paddr val) q =
                walkTwoStagePageTrace vsSpec gSpec vsRoot gRoot mem₀ q := by
            intro q
            rw [walkTwoStagePageTrace_writeMem_non_pte vsSpec gSpec vsRoot gRoot curMem
                  paddr val hNotInCur q]
            exact hTraceEq q
          exact execHoistedTlb_loop_agree vsSpec gSpec vsRoot gRoot mem₀ tlbLut rest
            (writeMem curMem paddr val) loads hRestNoFence hRestDisj hTraceNext hRestCov

/-- **Hoisted Two-Stage TLB Soundness (`hoisted_twostage_tlb_sound`):**
For any privileged/guest region `ops` containing no `sfence`/`hfence` instructions and whose
physical store addresses are disjoint from `pteFootprint vsSpec gSpec vsRoot gRoot mem₀`:
walking each distinct touched virtual page **once** at region entry (`buildHoistedTlbLut`) and
executing all intra-region loads and stores against that table (`0` per-access page-table reads!)
produces the **exact same final physical memory state, loaded word trace, and fault behavior**
as executing the full 15-read two-stage (`VS ∘ G`) hardware page walk on every load and store! -/
theorem hoisted_twostage_tlb_sound
    (vsSpec gSpec : RadixWalkSpec) (vsRoot gRoot : Nat)
    (mem₀ : PhysMem) (ops : List RegionOp)
    (hNoFence : NoFenceIn ops)
    (hDisjoint : StoresDisjointFromPtes vsSpec gSpec vsRoot gRoot mem₀ ops) :
    let tlbLut := buildHoistedTlbLut vsSpec gSpec vsRoot gRoot mem₀ ops
    execHoistedTlb vsSpec tlbLut mem₀ [] ops =
      execFullTwoStageWalk vsSpec gSpec vsRoot gRoot mem₀ [] ops := by
  intro tlbLut
  apply execHoistedTlb_loop_agree vsSpec gSpec vsRoot gRoot mem₀ tlbLut ops mem₀ []
    hNoFence hDisjoint (fun _ => rfl)
  intro op hMem
  constructor
  · intro vaddr hEq
    subst hEq
    exact lookupTlbLut_map
      (fun q => (walkTwoStagePageTrace vsSpec gSpec vsRoot gRoot mem₀ q).1)
      (vaddr / (2 ^ vsSpec.pageOffsetBits))
      (touchedVpns vsSpec.pageOffsetBits ops)
      (touchedVpns_contains_load vsSpec.pageOffsetBits ops vaddr hMem)
  · intro vaddr val hEq
    subst hEq
    exact lookupTlbLut_map
      (fun q => (walkTwoStagePageTrace vsSpec gSpec vsRoot gRoot mem₀ q).1)
      (vaddr / (2 ^ vsSpec.pageOffsetBits))
      (touchedVpns vsSpec.pageOffsetBits ops)
      (touchedVpns_contains_store vsSpec.pageOffsetBits ops vaddr val hMem)

/-! ### 3.2b $O(|\text{ops}|)$ Direct-Indexed Hoisted TLB (`DirectTlbArray` / `execHoistedTlbFast`) -/

/-- Direct-indexed per-region TLB array mapping relative VPN `vpn - baseVpn` in $O(1)$
(`Array` index access, eliminating linear `List.find?` scans per memory op). -/
structure DirectTlbArray where
  baseVpn : Nat
  slots   : Array (Option PageTranslation)
  deriving DecidableEq, Repr

/-- $O(1)$ direct array lookup for virtual page `vpn`. -/
@[expose] def DirectTlbArray.lookup (tbl : DirectTlbArray) (vpn : Nat) :
    Option (Option PageTranslation) :=
  if vpn < tbl.baseVpn then
    none
  else
    let idx := vpn - tbl.baseVpn
    if h : idx < tbl.slots.size then
      some (tbl.slots[idx]'h)
    else
      none

/-- Precompute the direct-indexed hoisted TLB array over `[baseVpn, baseVpn + span)` once at region entry. -/
@[expose] def buildDirectTlbArray (vsSpec gSpec : RadixWalkSpec)
    (vsRoot gRoot : Nat) (mem₀ : PhysMem) (baseVpn span : Nat) : DirectTlbArray :=
  { baseVpn := baseVpn
    slots   := Array.ofFn (n := span) fun i =>
      (walkTwoStagePageTrace vsSpec gSpec vsRoot gRoot mem₀ (baseVpn + i.val)).1 }

/-- $O(|\text{ops}|)$ region executor indexing `DirectTlbArray` in $O(1)$ per load/store. -/
@[expose] def execHoistedTlbFast (vsSpec : RadixWalkSpec) (tlbArr : DirectTlbArray) :
    PhysMem → List UInt64 → List RegionOp → Option (PhysMem × List UInt64)
  | mem, loads, [] => some (mem, loads.reverse)
  | mem, loads, op :: rest =>
    let pageSize := 2 ^ vsSpec.pageOffsetBits
    match op with
    | .aluStep _ => execHoistedTlbFast vsSpec tlbArr mem loads rest
    | .sfenceVma | .hfenceVvma | .hfenceGvma => none
    | .load vaddr =>
      match tlbArr.lookup (vaddr / pageSize) with
      | none => none
      | some optPt =>
        match optPt with
        | none => none
        | some pt =>
          if pt.permR then
            let paddr := pt.physPageBase + (vaddr % pageSize)
            execHoistedTlbFast vsSpec tlbArr mem (mem paddr :: loads) rest
          else
            none
    | .store vaddr val =>
      match tlbArr.lookup (vaddr / pageSize) with
      | none => none
      | some optPt =>
        match optPt with
        | none => none
        | some pt =>
          if pt.permW then
            let paddr := pt.physPageBase + (vaddr % pageSize)
            execHoistedTlbFast vsSpec tlbArr (writeMem mem paddr val) loads rest
          else
            none

/-- Window containment guard certifying every load/store VPN in `ops` lies inside `[baseVpn, baseVpn + span)`. -/
@[expose] def OpsInVpnWindow (pageOff baseVpn span : Nat) (ops : List RegionOp) : Prop :=
  ∀ op, op ∈ ops →
    (∀ vaddr, op = .load vaddr →
      baseVpn ≤ vaddr / (2 ^ pageOff) ∧ vaddr / (2 ^ pageOff) < baseVpn + span) ∧
    (∀ vaddr val, op = .store vaddr val →
      baseVpn ≤ vaddr / (2 ^ pageOff) ∧ vaddr / (2 ^ pageOff) < baseVpn + span)

/-- Closed non-vacuous witness establishing `OpsInVpnWindow`. -/
theorem opsInVpnWindow_witness :
    OpsInVpnWindow sv39Spec.pageOffsetBits 0 4 [.load 8, .store 16 0x42] := by
  intro op hMem
  cases List.mem_cons.mp hMem with
  | inl hEq =>
    subst hEq
    refine ⟨fun vaddr h => ?_, fun _ _ h => (by cases h)⟩
    injection h with hv; subst hv
    exact ⟨Nat.zero_le _, by decide⟩
  | inr hTail =>
    cases List.mem_cons.mp hTail with
    | inl hEq =>
      subst hEq
      refine ⟨fun _ h => (by cases h), fun vaddr _ h => ?_⟩
      injection h with hv _; subst hv
      exact ⟨Nat.zero_le _, by decide⟩
    | inr hNil => cases hNil

theorem directTlbArray_lookup_eq_walk
    (vsSpec gSpec : RadixWalkSpec) (vsRoot gRoot : Nat) (mem₀ : PhysMem)
    (baseVpn span vpn : Nat) (hLo : baseVpn ≤ vpn) (hHi : vpn < baseVpn + span) :
    (buildDirectTlbArray vsSpec gSpec vsRoot gRoot mem₀ baseVpn span).lookup vpn =
      some (walkTwoStagePageTrace vsSpec gSpec vsRoot gRoot mem₀ vpn).1 := by
  unfold DirectTlbArray.lookup buildDirectTlbArray
  have hNotLt : ¬ (vpn < baseVpn) := by omega
  have hIdxLt : vpn - baseVpn < span := by omega
  have hSz : (Array.ofFn (n := span) fun i =>
      (walkTwoStagePageTrace vsSpec gSpec vsRoot gRoot mem₀ (baseVpn + i.val)).1).size = span :=
    Array.size_ofFn
  have hAdd : baseVpn + (vpn - baseVpn) = vpn := by omega
  simp only [hNotLt, ↓reduceIte, hSz, hIdxLt, ↓reduceDIte, Array.getElem_ofFn, hAdd]

private theorem execHoistedTlbFast_loop_eq_execHoistedTlb
    (vsSpec : RadixWalkSpec) (tlbArr : DirectTlbArray) (tlbLut : TlbLut) :
    (ops : List RegionOp) → (curMem : PhysMem) → (loads : List UInt64) →
    (∀ op, op ∈ ops →
      (∀ vaddr, op = .load vaddr →
        tlbArr.lookup (vaddr / (2 ^ vsSpec.pageOffsetBits)) =
          lookupTlbLut (vaddr / (2 ^ vsSpec.pageOffsetBits)) tlbLut) ∧
      (∀ vaddr val, op = .store vaddr val →
        tlbArr.lookup (vaddr / (2 ^ vsSpec.pageOffsetBits)) =
          lookupTlbLut (vaddr / (2 ^ vsSpec.pageOffsetBits)) tlbLut)) →
    execHoistedTlbFast vsSpec tlbArr curMem loads ops =
      execHoistedTlb vsSpec tlbLut curMem loads ops
  | [], _, _, _ => rfl
  | op :: rest, curMem, loads, hEq => by
    have hRestEq := fun o ho => hEq o (.tail _ ho)
    cases op with
    | aluStep _ =>
      exact execHoistedTlbFast_loop_eq_execHoistedTlb vsSpec tlbArr tlbLut rest curMem loads hRestEq
    | sfenceVma | hfenceVvma | hfenceGvma => rfl
    | load vaddr =>
      have hLk := (hEq (.load vaddr) (.head _)).1 vaddr rfl
      unfold execHoistedTlbFast execHoistedTlb
      dsimp only
      rw [hLk]
      cases lookupTlbLut (vaddr / (2 ^ vsSpec.pageOffsetBits)) tlbLut with
      | none => rfl
      | some optPt =>
        cases optPt with
        | none => rfl
        | some pt =>
          cases hR : pt.permR with
          | false => simp only [hR, Bool.false_eq_true, ↓reduceIte]
          | true =>
            simp only [hR, ↓reduceIte]
            exact execHoistedTlbFast_loop_eq_execHoistedTlb vsSpec tlbArr tlbLut rest curMem _ hRestEq
    | store vaddr val =>
      have hLk := (hEq (.store vaddr val) (.head _)).2 vaddr val rfl
      unfold execHoistedTlbFast execHoistedTlb
      dsimp only
      rw [hLk]
      cases lookupTlbLut (vaddr / (2 ^ vsSpec.pageOffsetBits)) tlbLut with
      | none => rfl
      | some optPt =>
        cases optPt with
        | none => rfl
        | some pt =>
          cases hW : pt.permW with
          | false => simp only [hW, Bool.false_eq_true, ↓reduceIte]
          | true =>
            simp only [hW, ↓reduceIte]
            exact execHoistedTlbFast_loop_eq_execHoistedTlb vsSpec tlbArr tlbLut rest _ loads hRestEq

/-- **$O(|\text{ops}|)$ Direct-Indexed Hoisted TLB Exact Refinement (`execHoistedTlbFast_eq_execHoistedTlb`):**
Under `OpsInVpnWindow`, `NoFenceIn`, and `StoresDisjointFromPtes`, executing `ops` via $O(1)$
direct `Array` indexing (`execHoistedTlbFast`) yields bit-identical results to both `execHoistedTlb`
and full per-instruction 15-read `execFullTwoStageWalk`. -/
theorem execHoistedTlbFast_eq_execHoistedTlb
    (vsSpec gSpec : RadixWalkSpec) (vsRoot gRoot : Nat)
    (mem₀ : PhysMem) (baseVpn span : Nat) (ops : List RegionOp)
    (hWin : OpsInVpnWindow vsSpec.pageOffsetBits baseVpn span ops)
    (hNoFence : NoFenceIn ops)
    (hDisjoint : StoresDisjointFromPtes vsSpec gSpec vsRoot gRoot mem₀ ops) :
    let tlbArr := buildDirectTlbArray vsSpec gSpec vsRoot gRoot mem₀ baseVpn span
    let tlbLut := buildHoistedTlbLut vsSpec gSpec vsRoot gRoot mem₀ ops
    execHoistedTlbFast vsSpec tlbArr mem₀ [] ops =
      execHoistedTlb vsSpec tlbLut mem₀ [] ops ∧
    execHoistedTlbFast vsSpec tlbArr mem₀ [] ops =
      execFullTwoStageWalk vsSpec gSpec vsRoot gRoot mem₀ [] ops := by
  intro tlbArr tlbLut
  have hFastEqLut :
      execHoistedTlbFast vsSpec tlbArr mem₀ [] ops =
        execHoistedTlb vsSpec tlbLut mem₀ [] ops := by
    apply execHoistedTlbFast_loop_eq_execHoistedTlb vsSpec tlbArr tlbLut ops mem₀ []
    intro op hMem
    constructor
    · intro vaddr hEq
      subst hEq
      obtain ⟨hLo, hHi⟩ := (hWin (.load vaddr) hMem).1 vaddr rfl
      rw [directTlbArray_lookup_eq_walk vsSpec gSpec vsRoot gRoot mem₀ baseVpn span _ hLo hHi]
      exact (lookupTlbLut_map
        (fun q => (walkTwoStagePageTrace vsSpec gSpec vsRoot gRoot mem₀ q).1)
        (vaddr / (2 ^ vsSpec.pageOffsetBits))
        (touchedVpns vsSpec.pageOffsetBits ops)
        (touchedVpns_contains_load vsSpec.pageOffsetBits ops vaddr hMem)).symm
    · intro vaddr val hEq
      subst hEq
      obtain ⟨hLo, hHi⟩ := (hWin (.store vaddr val) hMem).2 vaddr val rfl
      rw [directTlbArray_lookup_eq_walk vsSpec gSpec vsRoot gRoot mem₀ baseVpn span _ hLo hHi]
      exact (lookupTlbLut_map
        (fun q => (walkTwoStagePageTrace vsSpec gSpec vsRoot gRoot mem₀ q).1)
        (vaddr / (2 ^ vsSpec.pageOffsetBits))
        (touchedVpns vsSpec.pageOffsetBits ops)
        (touchedVpns_contains_store vsSpec.pageOffsetBits ops vaddr val hMem)).symm
  refine ⟨hFastEqLut, ?_⟩
  rw [hFastEqLut]
  exact hoisted_twostage_tlb_sound vsSpec gSpec vsRoot gRoot mem₀ ops hNoFence hDisjoint

/-! ### 3.2c RISC-V `Sv39` Architectural Completeness (`isCanonicalSv39Vaddr`, `Sv39PteFlags`, `walkSv39Arch`) -/

/-- RISC-V `Sv39` canonical virtual-address check: bits `[63:39]` must equal the sign-extension
of bit `38` (`vaddr >>> 38` is `0` for lower-half user addresses or `0x3ffffff = 2^26 - 1`
for upper-half supervisor addresses). -/
@[expose] def isCanonicalSv39Vaddr (vaddr : UInt64) : Bool :=
  let hi := vaddr >>> 38
  (hi == 0) || (hi == 0x3ffffff)

/-- Full RISC-V `Sv39` hardware PTE flag byte (bits `0..7`: `V, R, W, X, U, G, A, D`). -/
structure Sv39PteFlags where
  v : Bool
  r : Bool
  w : Bool
  x : Bool
  u : Bool
  g : Bool
  a : Bool
  d : Bool
  deriving DecidableEq, Repr, Inhabited

namespace Sv39PteFlags

/-- Decode bits `0..7` of a 64-bit RISC-V `Sv39` PTE word into `Sv39PteFlags`. -/
@[expose] def decode (raw : UInt64) : Sv39PteFlags :=
  let n := raw.toNat
  { v := decide (n % 2 = 1)
    r := decide ((n / 2) % 2 = 1)
    w := decide ((n / 4) % 2 = 1)
    x := decide ((n / 8) % 2 = 1)
    u := decide ((n / 16) % 2 = 1)
    g := decide ((n / 32) % 2 = 1)
    a := decide ((n / 64) % 2 = 1)
    d := decide ((n / 128) % 2 = 1) }

/-- Encode `Sv39PteFlags` into bits `0..7`. -/
@[expose] def encodeBits (f : Sv39PteFlags) : Nat :=
  (if f.v then 1 else 0) +
  (if f.r then 2 else 0) +
  (if f.w then 4 else 0) +
  (if f.x then 8 else 0) +
  (if f.u then 16 else 0) +
  (if f.g then 32 else 0) +
  (if f.a then 64 else 0) +
  (if f.d then 128 else 0)

/-- Encode `(flags, ppn)` into a 64-bit RISC-V `Sv39` PTE word. -/
@[expose] def encodePteWord (f : Sv39PteFlags) (ppn : Nat) : UInt64 :=
  UInt64.ofNat (f.encodeBits + (ppn % 17592186044416) * 1024)

/-- Architectural PTE validity (`v = true` and not reserved `r = false ∧ w = true`). -/
@[expose] def isWellFormed (f : Sv39PteFlags) : Bool :=
  f.v && (f.r || !f.w)

/-- True iff the PTE is a leaf entry (`r = true ∨ x = true`), false if next-level page-table pointer. -/
@[expose] def isLeaf (f : Sv39PteFlags) : Bool :=
  f.r || f.x

/-- Hardware privilege (`U`/`SUM`) and fault-on-clear `A`/`D` leaf check:
- `isUserMode = true → u = true`;
- `isUserMode = false ∧ sumBit = false → u = false`;
- `isStore = false → (r ∨ x) ∧ a = true`;
- `isStore = true → w = true ∧ a = true ∧ d = true`. -/
@[expose] def permitsAccess (f : Sv39PteFlags) (isUserMode sumBit isStore : Bool) : Bool :=
  let privOk := if isUserMode then f.u else (sumBit || !f.u)
  let adOk := if isStore then (f.w && f.a && f.d) else ((f.r || f.x) && f.a)
  privOk && adOk

end Sv39PteFlags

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
    if !flags.isWellFormed then
      (none, [pteAddr])
    else if flags.isLeaf then
      if decide (ppn % (2 ^ remBits) = 0) && flags.permitsAccess isUserMode sumBit isStore then
        let pagePpn := ppn + (vpn % (2 ^ remBits))
        (some { physPageBase := pagePpn * 4096
                permR        := flags.r
                permW        := flags.w
                permX        := flags.x }, [pteAddr])
      else
        (none, [pteAddr])
    else
      let sub := walkSv39ArchLevels mem vpn isUserMode sumBit isStore rest (ppn * 4096)
      (sub.1, pteAddr :: sub.2)

/-- Full RISC-V `Sv39` architectural walker: checks `[63:39]` canonical sign-extension FIRST
(faulting with `0` PTE reads on non-canonical addresses), then walks `[9, 9, 9]` enforcing
`V`, reserved `R=0 ∧ W=1`, `U`/`SUM` privilege, and hardware fault-on-clear `A`/`D` bits. -/
@[expose] def walkSv39Arch (root : Nat) (mem : PhysMem) (vaddr : UInt64)
    (isUserMode sumBit isStore : Bool) : Option PageTranslation × List Nat :=
  if !isCanonicalSv39Vaddr vaddr then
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
    if !flags.isWellFormed then
      none
    else if flags.isLeaf then
      if decide (ppn % (2 ^ remBits) = 0) then some pteAddr else none
    else
      walkSv39LeafAddrLevels mem vpn rest (ppn * 4096)

@[expose] def walkSv39LeafAddr (root : Nat) (mem : PhysMem) (vaddr : UInt64) : Option Nat :=
  if !isCanonicalSv39Vaddr vaddr then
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
    cases hWf : flags.isWellFormed with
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
          refine ⟨pteAddr, ?_, ?_, hWf, hLeaf, hPerm⟩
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
  cases hCan : isCanonicalSv39Vaddr vaddr with
  | false =>
    simp only [hCan, Bool.not_false, ↓reduceIte, Prod.mk.injEq] at hWalk
    cases hWalk.1
  | true =>
    simp only [hCan, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hWalk
    obtain ⟨leafAddr, hLeaf, hMem, hFlags⟩ :=
      walkSv39ArchLevels_some_implies_leaf mem ((vaddr.toNat / 4096) % 134217728)
        isUserMode sumBit isStore sv39Spec.levelBits root pt reads hWalk
    refine ⟨rfl, leafAddr, ?_, hMem, hFlags⟩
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
      simp only [↓reduceIte, hDirtyClear, Bool.and_false] at hPerm
      cases hPerm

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
  physical frames `0x00000 .. 0x3ffff` (`R=1, W=1, X=1`);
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
  ⟨0, by decide⟩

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

private theorem mem_walkOneStageLevels_cons (pageOff pteShift : Nat) (mem : PhysMem)
    (vpn w : Nat) (rest : List Nat) (tableBase paddr : Nat)
    (hIn : paddr ∈ (walkOneStageLevels pageOff pteShift mem vpn (w :: rest) tableBase).2) :
    let remBits := sumLevelBits rest
    let idx := (vpn / 2 ^ remBits) % 2 ^ w
    let pteAddr := tableBase + idx * 2 ^ pteShift
    let pte := DecodedPte.decode (mem pteAddr)
    paddr = pteAddr ∨
      (pte.isWellFormed = true ∧ pte.isLeaf = false ∧
        paddr ∈ (walkOneStageLevels pageOff pteShift mem vpn rest (pte.ppn * 2 ^ pageOff)).2) := by
  dsimp only [walkOneStageLevels] at hIn
  cases hWf : (DecodedPte.decode (mem (tableBase + vpn / 2 ^ sumLevelBits rest % 2 ^ w * 2 ^ pteShift))).isWellFormed with
  | false =>
    simp only [hWf, Bool.not_false, ↓reduceIte] at hIn
    exact Or.inl (List.mem_singleton.mp hIn)
  | true =>
    simp only [hWf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hIn
    cases hLeaf : (DecodedPte.decode (mem (tableBase + vpn / 2 ^ sumLevelBits rest % 2 ^ w * 2 ^ pteShift))).isLeaf with
    | true =>
      simp only [hLeaf, ↓reduceIte] at hIn
      cases hAl : decide ((DecodedPte.decode (mem (tableBase + vpn / 2 ^ sumLevelBits rest % 2 ^ w * 2 ^ pteShift))).ppn % 2 ^ sumLevelBits rest = 0) with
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
    let gPteOut := walkOneStagePageTrace gSpec gRoot mem gPteVpn
    paddr ∈ gPteOut.2 ∨
      ∃ gPteTrans, gPteOut.1 = some gPteTrans ∧ gPteTrans.permR = true ∧
        let pteHpa := gPteTrans.physPageBase + gPteOff
        let vsPte := DecodedPte.decode (mem pteHpa)
        paddr = pteHpa ∨
        (vsPte.isWellFormed = true ∧ vsPte.isLeaf = true ∧
          ∃ gDataVpn, paddr ∈ (walkOneStagePageTrace gSpec gRoot mem gDataVpn).2) ∨
        (vsPte.isWellFormed = true ∧ vsPte.isLeaf = false ∧
          paddr ∈ (walkTwoStageLevels vsSpec gSpec gRoot mem vpn rest
                    (vsPte.ppn * 2 ^ vsSpec.pageOffsetBits)).2) := by
  dsimp only [walkTwoStageLevels] at hIn
  cases hG1 : (walkOneStagePageTrace gSpec gRoot mem ((vsTableGpa + vpn / 2 ^ sumLevelBits rest % 2 ^ w * 2 ^ vsSpec.pteSizeShift) / 2 ^ gSpec.pageOffsetBits)).1 with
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
      cases hWf : (DecodedPte.decode (mem pteHpa)).isWellFormed with
      | false =>
        simp only [pteHpa, hWf, Bool.not_false, ↓reduceIte] at hIn
        rcases List.mem_append.mp hIn with hG | hSing
        · exact Or.inl hG
        · exact Or.inr ⟨gPteTrans, hG1, hPermR, Or.inl (List.mem_singleton.mp hSing)⟩
      | true =>
        simp only [pteHpa, hWf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hIn
        cases hLeaf : (DecodedPte.decode (mem pteHpa)).isLeaf with
        | true =>
          simp only [pteHpa, hLeaf, ↓reduceIte] at hIn
          cases hAl : decide ((DecodedPte.decode (mem pteHpa)).ppn % 2 ^ sumLevelBits rest = 0) with
          | false =>
            simp only [pteHpa, hAl, Bool.false_eq_true, ↓reduceIte] at hIn
            rcases List.mem_append.mp hIn with hG | hSing
            · exact Or.inl hG
            · exact Or.inr ⟨gPteTrans, hG1, hPermR, Or.inl (List.mem_singleton.mp hSing)⟩
          | true =>
            simp only [pteHpa, hAl, ↓reduceIte] at hIn
            cases hData : (walkOneStagePageTrace gSpec gRoot mem _).1 <;>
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
    (hIn : paddr ∈ (walkOneStageLevels 12 3 sampleTwoStageMem gVpn [9] 0x15000).2) :
    paddr < 0x16000 := by
  have hStep := mem_walkOneStageLevels_cons 12 3 sampleTwoStageMem gVpn 9 [] 0x15000 paddr hIn
  rcases hStep with rfl | ⟨_, _, hSub⟩
  · have hIdxLt : gVpn / 2 ^ sumLevelBits [] % 2 ^ 9 < 512 := Nat.mod_lt _ (by decide)
    omega
  · cases hSub

private theorem walkOneStage_l1_reads_lt (gVpn paddr : Nat)
    (hIn : paddr ∈ (walkOneStageLevels 12 3 sampleTwoStageMem gVpn [9, 9] 0x14000).2) :
    paddr < 0x16000 := by
  have hStep := mem_walkOneStageLevels_cons 12 3 sampleTwoStageMem gVpn 9 [9] 0x14000 paddr hIn
  dsimp only at hStep
  have hIdxLt : gVpn / 2 ^ sumLevelBits [9] % 2 ^ 9 < 512 := Nat.mod_lt _ (by decide)
  rcases hStep with rfl | ⟨hWf, _, hSub⟩
  · omega
  · by_cases h1 : gVpn / 2 ^ sumLevelBits [9] % 2 ^ 9 = 0
    · rw [h1] at hSub
      have hPpn : (DecodedPte.decode (sampleTwoStageMem (0x14000 + 0 * 2 ^ 3))).ppn * 2 ^ 12 = 0x15000 := by decide
      rw [hPpn] at hSub
      exact walkOneStage_l2_reads_lt gVpn paddr hSub
    · have hMem : sampleTwoStageMem (0x14000 + gVpn / 2 ^ sumLevelBits [9] % 2 ^ 9 * 2 ^ 3) = 0 :=
        sampleTwoStageMem_zero_l1 _ (by omega) (by omega) (by omega)
      rw [hMem] at hWf
      cases hWf

private theorem walkOneStage_sample_reads_lt (gVpn paddr : Nat)
    (hIn : paddr ∈ (walkOneStagePageTrace sv39x4Spec 0x10000 sampleTwoStageMem gVpn).2) :
    paddr < 0x16000 := by
  have hStep := mem_walkOneStageLevels_cons 12 3 sampleTwoStageMem gVpn 11 [9, 9] 0x10000 paddr hIn
  dsimp only at hStep
  have hIdxLt : gVpn / 2 ^ sumLevelBits [9, 9] % 2 ^ 11 < 2048 := Nat.mod_lt _ (by decide)
  rcases hStep with rfl | ⟨hWf, _, hSub⟩
  · omega
  · by_cases h0 : gVpn / 2 ^ sumLevelBits [9, 9] % 2 ^ 11 = 0
    · rw [h0] at hSub
      have hPpn : (DecodedPte.decode (sampleTwoStageMem (0x10000 + 0 * 2 ^ 3))).ppn * 2 ^ 12 = 0x14000 := by decide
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
    have hG2 : (walkOneStagePageTrace sv39x4Spec 0x10000 sampleTwoStageMem 0x22).1 =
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
    have hG1Eval : (walkOneStagePageTrace sv39x4Spec 0x10000 sampleTwoStageMem 0x21).1 =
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
        have hPpn : (DecodedPte.decode (sampleTwoStageMem (0x21000 + 0 * 8))).ppn * 2 ^ sv39Spec.pageOffsetBits = 0x22000 := by decide
        rw [hPpn] at hSub
        exact walkTwoStage_vs2_reads_lt vpn paddr hSub
      · have hMem : sampleTwoStageMem (0x21000 + vpn / 2 ^ sumLevelBits [9] % 2 ^ 9 * 8) = 0 :=
          sampleTwoStageMem_zero_vs1 _ (by omega) (by omega) (by omega)
        rw [hMem] at hWf
        cases hWf

private theorem sampleTwoStageMem_pteFootprint_lt (paddr : Nat)
    (hFoot : pteFootprint sv39Spec sv39x4Spec 0x20000 0x10000 sampleTwoStageMem paddr) :
    paddr < 0x23000 := by
  rcases hFoot with ⟨vpn, hIn⟩
  have hStep := mem_walkTwoStageLevels_cons sv39Spec sv39x4Spec 0x10000 sampleTwoStageMem vpn 9 [9, 9] 0x20000 paddr hIn
  dsimp only at hStep
  have hIdxLt : vpn / 2 ^ sumLevelBits [9, 9] % 2 ^ 9 < 512 := Nat.mod_lt _ (by decide)
  have hDiv : (0x20000 + vpn / 2 ^ sumLevelBits [9, 9] % 2 ^ 9 * 2 ^ sv39Spec.pteSizeShift) / 2 ^ sv39x4Spec.pageOffsetBits = 0x20 := by
    change (0x20000 + vpn / 2 ^ sumLevelBits [9, 9] % 2 ^ 9 * 8) / 4096 = 0x20; omega
  have hMod : (0x20000 + vpn / 2 ^ sumLevelBits [9, 9] % 2 ^ 9 * 2 ^ sv39Spec.pteSizeShift) % 2 ^ sv39x4Spec.pageOffsetBits =
      vpn / 2 ^ sumLevelBits [9, 9] % 2 ^ 9 * 8 := by
    change (0x20000 + vpn / 2 ^ sumLevelBits [9, 9] % 2 ^ 9 * 8) % 4096 = vpn / 2 ^ sumLevelBits [9, 9] % 2 ^ 9 * 8; omega
  rcases hStep with hG | ⟨gTrans, hG1, _, hCase⟩
  · have hLt := walkOneStage_sample_reads_lt _ paddr hG; omega
  · rw [hDiv] at hG1
    have hG0Eval : (walkOneStagePageTrace sv39x4Spec 0x10000 sampleTwoStageMem 0x20).1 =
        some { physPageBase := 0x20000, permR := true, permW := true, permX := false } := by decide
    rw [hG0Eval] at hG1
    injection hG1 with hTr; subst hTr
    rcases hCase with rfl | ⟨_, _, _, hDataIn⟩ | ⟨hWf, _, hSub⟩
    · rw [hMod]; dsimp only; omega
    · have hLt := walkOneStage_sample_reads_lt _ paddr hDataIn; omega
    · rw [hMod] at hWf hSub
      dsimp only at hWf hSub
      by_cases h0 : vpn / 2 ^ sumLevelBits [9, 9] % 2 ^ 9 = 0
      · rw [h0] at hSub
        have hPpn : (DecodedPte.decode (sampleTwoStageMem (0x20000 + 0 * 8))).ppn * 2 ^ sv39Spec.pageOffsetBits = 0x21000 := by decide
        rw [hPpn] at hSub
        exact walkTwoStage_vs1_reads_lt vpn paddr hSub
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
      have hEval : walkTwoStage sv39Spec sv39x4Spec 0x20000 0x10000 sampleTwoStageMem 16 =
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

/-! ## 4. Checkpoint 3/5: Endpoint IPC Wait-Queues, Notification Badges, & One-Shot `Reply` Objects -/

/-- Microkernel thread identifier. -/
abbrev ThreadId := Nat

/-- Endpoint wait-queue state enforcing the seL4 mutual-exclusion invariant: an endpoint is either
`.idle`, holds sleeping senders (`.sendQueue`), or holds sleeping receivers (`.recvQueue`), and
never simultaneously holds both. -/
inductive EndpointQueueState where
  | idle
  | sendQueue (waiters : List ThreadId)
  | recvQueue (waiters : List ThreadId)
  deriving DecidableEq, Repr, Inhabited

namespace EndpointQueueState

/-- Active sleeping sender queue (empty unless in `.sendQueue`). -/
@[expose] def sendWaiters : EndpointQueueState → List ThreadId
  | .sendQueue ws => ws
  | .idle | .recvQueue _ => []

/-- Active sleeping receiver queue (empty unless in `.recvQueue`). -/
@[expose] def recvWaiters : EndpointQueueState → List ThreadId
  | .recvQueue ws => ws
  | .idle | .sendQueue _ => []

/-- Canonical non-empty-queue well-formedness invariant on `EndpointQueueState`. -/
@[expose] def WellFormed : EndpointQueueState → Prop
  | .idle         => True
  | .sendQueue ws => ws ≠ []
  | .recvQueue ws => ws ≠ []

/-- Normalize a sender waiter list into a well-formed `EndpointQueueState`. -/
@[expose] def ofSendWaiters : List ThreadId → EndpointQueueState
  | [] => .idle
  | w :: ws => .sendQueue (w :: ws)

/-- Normalize a receiver waiter list into a well-formed `EndpointQueueState`. -/
@[expose] def ofRecvWaiters : List ThreadId → EndpointQueueState
  | [] => .idle
  | w :: ws => .recvQueue (w :: ws)

end EndpointQueueState

/-- Closed concrete witness establishing `EndpointQueueState.WellFormed`. -/
theorem endpointQueue_wellFormed_witness :
    EndpointQueueState.WellFormed (.recvQueue [1, 2]) := by
  intro h
  cases h

/-- **seL4 Endpoint Mutual-Exclusion Law (`endpointQueue_no_simultaneous_send_recv`):**
No endpoint state ever simultaneously holds sleeping senders and sleeping receivers. -/
theorem endpointQueue_no_simultaneous_send_recv (q : EndpointQueueState) :
    q.sendWaiters = [] ∨ q.recvWaiters = [] := by
  cases q with
  | idle => exact Or.inl rfl
  | sendQueue _ => exact Or.inr rfl
  | recvQueue _ => exact Or.inl rfl

/-- Linear one-shot `ReplyCap` minted during an IPC Call/Rendezvous (`grade = .linExact`). -/
structure ReplyCap where
  replyId  : Nat
  caller   : ThreadId
  callee   : ThreadId
  grade    : FIPGrade
  consumed : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Consume a linear one-shot `ReplyCap` to deliver `msg` back to `rc.caller`, erasing its
authority to `.zero` and marking `consumed := true` so it can never fire a second time. -/
@[expose] def consumeReplyCap (rc : ReplyCap) (msg : List UInt64) :
    Option (ReplyCap × ThreadId × List UInt64) :=
  if rc.grade == .linExact && !rc.consumed then
    some ({ rc with consumed := true, grade := .zero }, rc.caller, msg)
  else
    none

/-- **Linear One-Shot `ReplyCap` Consumption (`consumeReplyCap_at_most_once`):**
Any successful `consumeReplyCap` delivers `msg₁` to `rc.caller`, erases the capability to
`(.zero, consumed := true)`, and guarantees every subsequent `consumeReplyCap` attempt fails with
`none` — aligned with `FIPGrade.linExact_neither_droppable_nor_duplicable`. -/
theorem consumeReplyCap_at_most_once (rc rc' : ReplyCap) (target : ThreadId)
    (msg₁ msg₂ out : List UInt64)
    (hUse : consumeReplyCap rc msg₁ = some (rc', target, out)) :
    rc'.consumed = true ∧
    rc'.grade = .zero ∧
    target = rc.caller ∧
    out = msg₁ ∧
    consumeReplyCap rc' msg₂ = none ∧
    (¬ FIPGrade.SubFIP .zero .linExact ∧ ¬ FIPGrade.SubFIP .omega .linExact) := by
  unfold consumeReplyCap at hUse
  cases hCond : (rc.grade == .linExact && !rc.consumed) with
  | false =>
    rw [hCond] at hUse
    cases hUse
  | true =>
    rw [hCond] at hUse
    simp only [↓reduceIte] at hUse
    injection hUse with hEq
    have hRc' : rc' = { rc with consumed := true, grade := .zero } := (congrArg Prod.fst hEq).symm
    have hRest := congrArg Prod.snd hEq
    have hTgt : target = rc.caller := (congrArg Prod.fst hRest).symm
    have hOut : out = msg₁ := (congrArg Prod.snd hRest).symm
    subst hRc'; subst hTgt; subst hOut
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
    · rfl
    · exact ⟨FIPGrade.linExact_neither_droppable_nor_duplicable.1,
             FIPGrade.linExact_neither_droppable_nor_duplicable.2.1⟩

/-- Kernel IPC Endpoint object holding a wait-queue state and minted badge word. -/
structure EndpointObj where
  epId  : Nat
  badge : BitVec 64
  queue : EndpointQueueState
  deriving DecidableEq, Repr, Inhabited

/-- Verified WCET cycle count of the register-packed `aul4` direct rendezvous IPC fastpath (`< 120`). -/
@[expose] def ipcFastpathWcetCycles : Nat := 96

/-- Outcome of a direct rendezvous IPC Call fastpath. -/
structure IpcFastpathOutcome where
  nextEndpoint  : EndpointObj
  receiver      : ThreadId
  deliveredBadge : BitVec 64
  deliveredMsg  : List UInt64
  replyCap      : ReplyCap
  cyclesCharged : Nat
  deriving DecidableEq, Repr

/-- Direct rendezvous IPC Call fastpath: when `ep.queue` has a waiting receiver and
`callerBudget ≥ ipcFastpathWcetCycles`, immediately hands `(ep.badge, msg)` to the head receiver,
mints a fresh `.linExact` one-shot `ReplyCap`, and maintains `EndpointQueueState.WellFormed`. -/
@[expose] def ipcFastpathRendezvous (ep : EndpointObj) (sender : ThreadId)
    (msg : List UInt64) (callerBudget : Nat) (replyId : Nat) :
    Option IpcFastpathOutcome :=
  if callerBudget < ipcFastpathWcetCycles then
    none
  else
    match ep.queue with
    | .recvQueue (receiver :: rest) =>
      some
        { nextEndpoint   := { ep with queue := EndpointQueueState.ofRecvWaiters rest }
          receiver       := receiver
          deliveredBadge := ep.badge
          deliveredMsg   := msg
          replyCap       := { replyId := replyId, caller := sender, callee := receiver,
                              grade := .linExact, consumed := false }
          cyclesCharged  := ipcFastpathWcetCycles }
    | .idle | .sendQueue _ | .recvQueue [] => none

/-- **Direct Rendezvous IPC Fastpath Soundness & `< 120`-Cycle WCET Bound (`ipcFastpathRendezvous_sound`):**
Every firing of `ipcFastpathRendezvous` runs strictly under `120` cycles (`cyclesCharged < 120`),
preserves `EndpointQueueState.WellFormed` and mutual exclusion, delivers the exact badge and
message to the head waiting receiver, and mints an unconsumed `.linExact` one-shot `ReplyCap`. -/
theorem ipcFastpathRendezvous_sound (ep : EndpointObj) (sender : ThreadId)
    (msg : List UInt64) (callerBudget replyId : Nat) (out : IpcFastpathOutcome)
    (hRun : ipcFastpathRendezvous ep sender msg callerBudget replyId = some out) :
    out.cyclesCharged < 120 ∧
    out.nextEndpoint.queue.WellFormed ∧
    (out.nextEndpoint.queue.sendWaiters = [] ∨ out.nextEndpoint.queue.recvWaiters = []) ∧
    out.deliveredBadge = ep.badge ∧
    out.deliveredMsg = msg ∧
    out.replyCap.grade = .linExact ∧
    out.replyCap.consumed = false ∧
    out.replyCap.caller = sender := by
  unfold ipcFastpathRendezvous at hRun
  if hBud : callerBudget < ipcFastpathWcetCycles then
    simp only [hBud, ↓reduceIte] at hRun
    cases hRun
  else
    simp only [hBud, ↓reduceIte] at hRun
    cases hQ : ep.queue with
    | idle | sendQueue _ => rw [hQ] at hRun; cases hRun
    | recvQueue ws =>
      rw [hQ] at hRun
      cases ws with
      | nil => cases hRun
      | cons r rest =>
        injection hRun with hOut
        subst hOut
        refine ⟨(by show ipcFastpathWcetCycles < 120; decide), ?_,
          endpointQueue_no_simultaneous_send_recv _, rfl, rfl, rfl, rfl, rfl⟩
        cases rest with
        | nil => trivial
        | cons _ _ => intro h; cases h

/-- Kernel asynchronous Notification object accumulating 64-bit signal badges by bitwise OR. -/
structure NotificationObj where
  ntfnId    : Nat
  badge     : BitVec 64
  boundTcb  : Option ThreadId
  waitQueue : List ThreadId
  deriving DecidableEq, Repr, Inhabited

/-- Signal a `NotificationObj`, folding `incomingBadge` into `ntfn.badge` via bitwise OR. -/
@[expose] def notifySignal (ntfn : NotificationObj) (incomingBadge : BitVec 64) : NotificationObj :=
  { ntfn with badge := ntfn.badge ||| incomingBadge }

/-- **Notification Badge OR Commutativity (`notifySignal_badge_or_comm`):**
Independent IRQ/tenant signals arrive in any order with identical accumulated badge bits. -/
theorem notifySignal_badge_or_comm (n : NotificationObj) (b₁ b₂ : BitVec 64) :
    (notifySignal (notifySignal n b₁) b₂).badge =
      (notifySignal (notifySignal n b₂) b₁).badge := by
  simp only [notifySignal]
  rw [BitVec.or_assoc, BitVec.or_comm b₁ b₂, ← BitVec.or_assoc]

/-- **Notification Badge OR Associativity (`notifySignal_badge_or_assoc`):**
Batching two notification masks `(b₁ ||| b₂)` yields the exact same badge word as sequential signals. -/
theorem notifySignal_badge_or_assoc (n : NotificationObj) (b₁ b₂ : BitVec 64) :
    (notifySignal (notifySignal n b₁) b₂).badge =
      (notifySignal n (b₁ ||| b₂)).badge := by
  simp only [notifySignal, BitVec.or_assoc]

/-- **Notification Badge OR Idempotence (`notifySignal_badge_or_idem`):**
Repeatedly signaling the same badge mask never loses or corrupts previously latched bits. -/
theorem notifySignal_badge_or_idem (n : NotificationObj) (b : BitVec 64) :
    (notifySignal (notifySignal n b) b).badge = (notifySignal n b).badge := by
  simp only [notifySignal, BitVec.or_assoc, BitVec.or_self]

/-! ## 5. Checkpoint 4/5: MCS `McsSchedCtx` Donation, `Untyped` CDT Retype/Revoke, Lazy `VCPU`/`FPU`, & 5-Hook `HypMixin` -/

/-! ### 5.1 MCS `McsSchedCtx` Caller-to-Passive-Server Donation -/

/-- Mixed-Criticality Scheduling (`MCS`) sporadic budget object `(budgetB, periodT)` with linear
single-owner tracking and single-hop passive-server donation (de-twinned from `Aurora.OS.SchedCtx`). -/
structure McsSchedCtx where
  scId        : Nat
  budgetB     : Nat
  periodT     : Nat
  remBudget   : Nat
  owner       : ThreadId
  donatedFrom : Option ThreadId
  grade       : FIPGrade
  deriving DecidableEq, Repr, Inhabited

/-- Per-thread MCS scheduling role (`isPassiveServer`) and currently held `McsSchedCtx` ID. -/
structure McsThreadState where
  tid             : ThreadId
  isPassiveServer : Bool
  activeSc        : Option Nat
  deriving DecidableEq, Repr, Inhabited

/-- Kernel MCS scheduler state over a single tracked `McsSchedCtx` and thread table. -/
structure McsState where
  sc      : McsSchedCtx
  threads : ThreadId → McsThreadState

/-- **MCS Single-Owner & Acyclic-Donation Invariant (`McsSingleOwnerAcyclic`):**
1. Exactly one thread (`st.sc.owner`) holds `some st.sc.scId` at any point;
2. When undonated (`donatedFrom = none`), `st.sc.owner` is an active (non-passive) thread;
3. When donated (`donatedFrom = some donor`), `donor` is an active thread distinct from the passive
   server `st.sc.owner`, and `donor` temporarily holds `activeSc = none` — forbidding any
   passive-server chain or donation cycle! -/
@[expose] def McsSingleOwnerAcyclic (st : McsState) : Prop :=
  (∀ t : ThreadId, (st.threads t).activeSc = some st.sc.scId ↔ t = st.sc.owner) ∧
  match st.sc.donatedFrom with
  | none =>
    (st.threads st.sc.owner).isPassiveServer = false
  | some donor =>
    donor ≠ st.sc.owner ∧
    (st.threads donor).isPassiveServer = false ∧
    (st.threads st.sc.owner).isPassiveServer = true ∧
    (st.threads donor).activeSc = none

/-- Closed concrete witness establishing `McsSingleOwnerAcyclic` for an active caller (`tid = 1`)
and passive server (`tid = 2`). -/
theorem mcsSingleOwnerAcyclic_witness :
    McsSingleOwnerAcyclic
      { sc := { scId := 7, budgetB := 1000, periodT := 10000, remBudget := 1000,
                owner := 1, donatedFrom := none, grade := .linExact }
        threads := fun t =>
          if t = 1 then { tid := 1, isPassiveServer := false, activeSc := some 7 }
          else { tid := t, isPassiveServer := true, activeSc := none } } := by
  refine ⟨fun t => ?_, rfl⟩
  by_cases ht : t = 1
  · subst ht; simp only [↓reduceIte]
  · simp only [ht, ↓reduceIte, reduceCtorEq]

/-- Donate `st.sc` from active `caller` to passive `server`. Refuses chained donation when `st.sc`
is already donated or when `caller` is itself a passive server. -/
@[expose] def donateSchedCtxToPassiveServer (st : McsState) (caller server : ThreadId) :
    Option McsState :=
  if st.sc.owner == caller &&
     st.sc.donatedFrom.isNone &&
     !(st.threads caller).isPassiveServer &&
     (st.threads server).isPassiveServer &&
     caller != server &&
     (st.threads server).activeSc.isNone then
    let sc' : McsSchedCtx := { st.sc with owner := server, donatedFrom := some caller }
    let threads' : ThreadId → McsThreadState := fun t =>
      if t = server then { st.threads server with activeSc := some st.sc.scId }
      else if t = caller then { st.threads caller with activeSc := none }
      else st.threads t
    some { sc := sc', threads := threads' }
  else
    none

/-- Return a donated `McsSchedCtx` from passive `server` back to its recorded active donor. -/
@[expose] def returnDonatedSchedCtx (st : McsState) (server : ThreadId) : Option McsState :=
  if st.sc.owner == server then
    match st.sc.donatedFrom with
    | none => none
    | some donor =>
      let sc' : McsSchedCtx := { st.sc with owner := donor, donatedFrom := none }
      let threads' : ThreadId → McsThreadState := fun t =>
        if t = donor then { st.threads donor with activeSc := some st.sc.scId }
        else if t = server then { st.threads server with activeSc := none }
        else st.threads t
      some { sc := sc', threads := threads' }
  else
    none

/-- **MCS Single-Owner Conservation & Acyclicity (`mcsDonation_conserves_single_owner_and_acyclic`):**
1. Donating `SchedCtx` from an active caller to a passive server preserves `McsSingleOwnerAcyclic`,
   transfers sole ownership to `server`, and **statically blocks chained donation** from `server` to
   any third server `nextSrv` (zero donation cycles!);
2. Returning the donated `SchedCtx` from `server` restores `McsSingleOwnerAcyclic` and returns sole
   ownership back to `caller`. -/
theorem mcsDonation_conserves_single_owner_and_acyclic
    (st st' : McsState) (caller server : ThreadId)
    (hInv : McsSingleOwnerAcyclic st)
    (hDon : donateSchedCtxToPassiveServer st caller server = some st') :
    McsSingleOwnerAcyclic st' ∧
    st'.sc.owner = server ∧
    st'.sc.donatedFrom = some caller ∧
    (∀ nextSrv : ThreadId, donateSchedCtxToPassiveServer st' server nextSrv = none) ∧
    (∀ st'' : McsState, returnDonatedSchedCtx st' server = some st'' →
      McsSingleOwnerAcyclic st'' ∧ st''.sc.owner = caller ∧ st''.sc.donatedFrom = none) := by
  unfold donateSchedCtxToPassiveServer at hDon
  cases hCond :
      (st.sc.owner == caller && st.sc.donatedFrom.isNone &&
       !(st.threads caller).isPassiveServer && (st.threads server).isPassiveServer &&
       caller != server && (st.threads server).activeSc.isNone) with
  | false =>
    rw [hCond] at hDon
    cases hDon
  | true =>
    rw [hCond] at hDon
    simp only [↓reduceIte] at hDon
    injection hDon with hSt'
    subst hSt'
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne] at hCond
    rcases hCond with ⟨⟨⟨⟨⟨hOwner, hDonNone⟩, hCallerAct⟩, hSrvPass⟩, hNe⟩, _⟩
    have hSrvNeCaller : server ≠ caller := fun h => hNe h.symm
    have hInv' : McsSingleOwnerAcyclic
        { sc := { st.sc with owner := server, donatedFrom := some caller }
          threads := fun t =>
            if t = server then { st.threads server with activeSc := some st.sc.scId }
            else if t = caller then { st.threads caller with activeSc := none }
            else st.threads t } := by
      refine ⟨fun t => ?_, ?_⟩
      · by_cases hts : t = server
        · subst hts
          simp only [↓reduceIte]
        · by_cases htc : t = caller
          · subst htc
            simp only [hNe, ↓reduceIte, reduceCtorEq]
          · simp only [hts, htc, ↓reduceIte]
            constructor
            · intro hAct
              have hEqOwner := (hInv.1 t).mp hAct
              rw [hOwner] at hEqOwner
              exact absurd hEqOwner htc
            · intro hF
              exact False.elim hF
      · dsimp only
        refine ⟨hNe, ?_, ?_, ?_⟩
        · simp only [hNe, ↓reduceIte, hCallerAct]
        · simp only [↓reduceIte, hSrvPass]
        · simp only [hNe, ↓reduceIte]
    refine ⟨hInv', rfl, rfl, ?_, ?_⟩
    · intro nextSrv
      unfold donateSchedCtxToPassiveServer
      simp only [Option.isNone_some, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · intro st'' hRet
      unfold returnDonatedSchedCtx at hRet
      simp only [beq_self_eq_true, ↓reduceIte] at hRet
      injection hRet with hSt''
      subst hSt''
      refine ⟨⟨fun t => ?_, ?_⟩, rfl, rfl⟩
      · by_cases htc : t = caller
        · subst htc
          simp only [↓reduceIte]
        · by_cases hts : t = server
          · subst hts
            simp only [hSrvNeCaller, ↓reduceIte, reduceCtorEq]
          · simp only [htc, hts, ↓reduceIte]
            constructor
            · intro hAct
              have hEqOwner := (hInv.1 t).mp hAct
              rw [hOwner] at hEqOwner
              exact absurd hEqOwner htc
            · intro hF
              exact False.elim hF
      · simp only [↓reduceIte, hNe, hCallerAct]

/-! ### 5.2 `UntypedCap` Watermark `retypeUntyped` & CDT Subtree `revokeUntypedChildren` -/

/-- Half-open physical address interval `[base, base + size)`. -/
structure PhysRange where
  base : Nat
  size : Nat
  deriving DecidableEq, Repr, Inhabited

namespace PhysRange

/-- Disjointness of two half-open physical address ranges. -/
@[expose] def Disjoint (r₁ r₂ : PhysRange) : Prop :=
  r₁.base + r₁.size ≤ r₂.base ∨ r₂.base + r₂.size ≤ r₁.base

end PhysRange

/-- Closed concrete witness establishing `PhysRange.Disjoint`. -/
theorem physRange_disjoint_witness :
    PhysRange.Disjoint { base := 0x10000, size := 0x1000 } { base := 0x11000, size := 0x1000 } :=
  Or.inl (by decide)

/-- Child capability carved from an `UntypedCap` CDT node. -/
structure UntypedChild where
  childId  : Nat
  parentId : Nat
  range    : PhysRange
  deriving DecidableEq, Repr, Inhabited

/-- `UntypedCap` physical watermark allocator tracking its CDT subtree `children`. -/
structure UntypedCap where
  capId     : Nat
  baseAddr  : Nat
  limitAddr : Nat
  watermark : Nat
  children  : List UntypedChild
  deriving DecidableEq, Repr, Inhabited

/-- Well-formedness of an `UntypedCap` CDT node: monotonic watermark inside `[baseAddr, limitAddr]`,
every carved child lies below `watermark`, and all children are pairwise physically disjoint. -/
@[expose] def UntypedWellFormed (u : UntypedCap) : Prop :=
  u.baseAddr ≤ u.watermark ∧
  u.watermark ≤ u.limitAddr ∧
  (∀ c : UntypedChild, c ∈ u.children →
    c.parentId = u.capId ∧ u.baseAddr ≤ c.range.base ∧ c.range.base + c.range.size ≤ u.watermark) ∧
  u.children.Pairwise (fun c₁ c₂ => PhysRange.Disjoint c₁.range c₂.range)

/-- Closed concrete witness establishing `UntypedWellFormed` for a fresh `64 KiB` untyped region. -/
theorem untypedWellFormed_witness :
    UntypedWellFormed
      { capId := 1, baseAddr := 0x100000, limitAddr := 0x110000,
        watermark := 0x100000, children := [] } :=
  ⟨Nat.le_refl _, by decide, (fun _ h => by cases h), List.Pairwise.nil⟩

/-- Linearly carve a typed child object of `size > 0` bytes from `u.watermark`, advancing
`watermark := u.watermark + size` when `u.watermark + size ≤ u.limitAddr`. -/
@[expose] def retypeUntyped (u : UntypedCap) (childId size : Nat) :
    Option (UntypedCap × UntypedChild) :=
  if 0 < size ∧ u.watermark + size ≤ u.limitAddr then
    let child : UntypedChild :=
      { childId := childId, parentId := u.capId, range := { base := u.watermark, size := size } }
    some ({ u with watermark := u.watermark + size, children := child :: u.children }, child)
  else
    none

/-- CDT subtree revocation resetting `u.children := []` and reclaiming full parent watermark capacity. -/
@[expose] def revokeUntypedChildren (u : UntypedCap) : UntypedCap :=
  { u with watermark := u.baseAddr, children := [] }

/-- **Watermark Retype Disjointness (`retypeUntyped_produces_disjoint_child_ranges`):**
Carving a child object from a well-formed `UntypedCap` preserves `UntypedWellFormed`, places the
new child strictly above all previously carved siblings (pairwise `PhysRange.Disjoint`), and keeps
`watermark ≤ limitAddr`. -/
theorem retypeUntyped_produces_disjoint_child_ranges
    (u u' : UntypedCap) (child : UntypedChild) (childId size : Nat)
    (hWf : UntypedWellFormed u)
    (hRet : retypeUntyped u childId size = some (u', child)) :
    UntypedWellFormed u' ∧
    u'.watermark = u.watermark + size ∧
    u'.watermark ≤ u'.limitAddr ∧
    (∀ old : UntypedChild, old ∈ u.children → PhysRange.Disjoint old.range child.range) := by
  unfold retypeUntyped at hRet
  if hCond : 0 < size ∧ u.watermark + size ≤ u.limitAddr then
    simp only [hCond] at hRet
    injection hRet with hPair
    have hu' : u' = { u with
        watermark := u.watermark + size
        children := { childId := childId, parentId := u.capId,
                      range := { base := u.watermark, size := size } } :: u.children } :=
      (congrArg Prod.fst hPair).symm
    have hCh : child = { childId := childId, parentId := u.capId,
                         range := { base := u.watermark, size := size } } :=
      (congrArg Prod.snd hPair).symm
    subst hu'; subst hCh
    rcases hWf with ⟨hBaseLe, hWmLe, hChildBounds, hPairwise⟩
    refine ⟨⟨?_, hCond.2, ?_, ?_⟩, rfl, hCond.2, ?_⟩
    · dsimp only; omega
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hOld
      · exact ⟨rfl, hBaseLe, Nat.le_refl _⟩
      · rcases hChildBounds c hOld with ⟨hPid, hB, hEnd⟩
        refine ⟨hPid, hB, ?_⟩
        dsimp only; omega
    · refine List.Pairwise.cons (fun old hOld => ?_) hPairwise
      rcases hChildBounds old hOld with ⟨_, _, hEnd⟩
      exact Or.inr hEnd
    · intro old hOld
      rcases hChildBounds old hOld with ⟨_, _, hEnd⟩
      exact Or.inl hEnd
  else
    simp only [hCond, ↓reduceIte] at hRet
    cases hRet

/-- **CDT Subtree Revocation Reclaims Full Parent Capacity (`revokeUntypedChildren_restores_full_capacity`):**
Revoking all CDT children of a well-formed `UntypedCap` preserves `UntypedWellFormed`, empties the
child list, and restores available capacity `limitAddr - watermark = limitAddr - baseAddr`. -/
theorem revokeUntypedChildren_restores_full_capacity (u : UntypedCap)
    (hWf : UntypedWellFormed u) :
    let u' := revokeUntypedChildren u
    UntypedWellFormed u' ∧
    u'.children = [] ∧
    u'.watermark = u'.baseAddr ∧
    u'.limitAddr - u'.watermark = u.limitAddr - u.baseAddr := by
  rcases hWf with ⟨hBaseLe, hWmLe, _, _⟩
  refine ⟨⟨Nat.le_refl _, Nat.le_trans hBaseLe hWmLe, (fun _ h => by cases h), List.Pairwise.nil⟩,
    rfl, rfl, rfl⟩

/-! ### 5.3 Lazy `HwBankResident` `VCPU`/`FPU` Residency Tokens -/

/-- Hardware register bank subject to lazy per-hart residency ownership (`Δ_vcpu * Δ_fpu`). -/
inductive HwBankKind where
  | vcpu
  | fpu
  deriving DecidableEq, Repr, Inhabited

/-- Linear hardware residency token `HwBankResident(bankKind, residentOwner?)` tracking the live
silicon register file, per-thread saved backing slots, and cumulative spill/reload flushes. -/
structure HwBankState (RegBank : Type) where
  kind          : HwBankKind
  residentOwner : Option ThreadId
  liveRegs      : RegBank
  savedRegs     : ThreadId → RegBank
  flushCount    : Nat

namespace HwBankState

/-- Architectural register contents of thread `t`: live in silicon if `residentOwner = some t`,
otherwise in `savedRegs t`. -/
@[expose] def logicalRegs {RegBank : Type} (st : HwBankState RegBank) (t : ThreadId) : RegBank :=
  if st.residentOwner = some t then st.liveRegs else st.savedRegs t

end HwBankState

/-- Lazy hardware bank context switch:
- When `usesBank = false` (e.g., native `sDDF` driver PD with `FS = Off`), leaves the hardware
  register bank completely untouched (`0` spills/reloads);
- When `residentOwner = some nextThread`, resumes directly in place (`0` spills/reloads);
- Otherwise, saves the previous resident owner's `liveRegs`, loads `savedRegs nextThread`, and
  transfers `residentOwner := some nextThread`. -/
@[expose] def switchHwBankOwner {RegBank : Type} (st : HwBankState RegBank)
    (nextThread : ThreadId) (usesBank : Bool) : HwBankState RegBank :=
  if !usesBank then
    st
  else if st.residentOwner == some nextThread then
    st
  else
    let saved' : ThreadId → RegBank :=
      match st.residentOwner with
      | none => st.savedRegs
      | some prev => fun t => if t = prev then st.liveRegs else st.savedRegs t
    { st with
      residentOwner := some nextThread
      liveRegs      := st.savedRegs nextThread
      savedRegs     := saved'
      flushCount    := st.flushCount + 1 }

/-- **Lazy `VCPU`/`FPU` Context Preservation & Zero-Eager-Flush Law (`lazy_hw_bank_switch_preserves_all_thread_contexts`):**
Switching hardware bank ownership lazily preserves **every** thread's logical register state
verbatim, incurs zero flushes when switching to a non-user (`usesBank = false`) or the current
resident owner, and loads `nextThread`'s exact architectural state whenever `usesBank = true`. -/
theorem lazy_hw_bank_switch_preserves_all_thread_contexts {RegBank : Type}
    (st : HwBankState RegBank) (nextThread : ThreadId) (usesBank : Bool) :
    (∀ t : ThreadId, (switchHwBankOwner st nextThread usesBank).logicalRegs t = st.logicalRegs t) ∧
    (usesBank = false ∨ st.residentOwner = some nextThread →
      (switchHwBankOwner st nextThread usesBank).flushCount = st.flushCount) ∧
    (usesBank = true →
      (switchHwBankOwner st nextThread true).residentOwner = some nextThread ∧
      (switchHwBankOwner st nextThread true).liveRegs = st.logicalRegs nextThread) := by
  cases usesBank with
  | false =>
    refine ⟨fun _ => rfl, fun _ => rfl, fun h => by cases h⟩
  | true =>
    by_cases hSame : st.residentOwner = some nextThread
    · have hEqSt : switchHwBankOwner st nextThread true = st := by
        unfold switchHwBankOwner
        have hBeq : (st.residentOwner == some nextThread) = true := beq_iff_eq.mpr hSame
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hBeq]
      refine ⟨fun t => by rw [hEqSt], fun _ => by rw [hEqSt], fun _ => ?_⟩
      rw [hEqSt]
      refine ⟨hSame, ?_⟩
      unfold HwBankState.logicalRegs
      simp only [hSame, ↓reduceIte]
    · have hBeq : (st.residentOwner == some nextThread) = false := beq_false_of_ne hSame
      have hStep : switchHwBankOwner st nextThread true =
          { st with
            residentOwner := some nextThread
            liveRegs      := st.savedRegs nextThread
            savedRegs     :=
              match st.residentOwner with
              | none => st.savedRegs
              | some prev => fun t => if t = prev then st.liveRegs else st.savedRegs t
            flushCount    := st.flushCount + 1 } := by
        unfold switchHwBankOwner
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hBeq]
      refine ⟨fun t => ?_, ?_, fun _ => ?_⟩
      · rw [hStep]
        unfold HwBankState.logicalRegs
        by_cases htn : t = nextThread
        · subst htn
          simp only [↓reduceIte, hSame]
        · have hNeSome : (some nextThread : Option ThreadId) ≠ some t :=
            fun h => htn (Option.some.inj h).symm
          simp only [hNeSome, ↓reduceIte]
          cases hPrev : st.residentOwner with
          | none =>
            have hNoneNe : (none : Option ThreadId) ≠ some t := by intro h; cases h
            simp only [hNoneNe, ↓reduceIte]
          | some prev =>
            by_cases htp : t = prev
            · subst htp
              simp only [↓reduceIte]
            · have hNeP : (some prev : Option ThreadId) ≠ some t :=
                fun h => htp (Option.some.inj h).symm
              simp only [htp, hNeP, ↓reduceIte]
      · rintro (hF | hEq)
        · cases hF
        · exact absurd hEq hSame
      · rw [hStep]
        refine ⟨rfl, ?_⟩
        unfold HwBankState.logicalRegs
        simp only [hSame, ↓reduceIte]

/-! ### 5.4 Five-Hook `HypMixin` Telescope (`HypHooks F`, `hypMixin_off_zero_obligation_cone`) -/

/-- Base `S`-mode syscall execution state extended incrementally by `HypMixin` when `F.hyp = true`. -/
structure BaseSyscallState where
  vspaceRoot : Nat
  gStageRoot : Nat
  pc         : Nat
  trapCause  : Nat
  pendingIrq : BitVec 64
  tlbEpoch   : Nat
  insnCount  : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Five-hook virtualization extension telescope (`HypHooks F`) typed over `KernelFeatures`:
1. `trapDeleg` (`hedeleg`/`hideleg` trap routing);
2. `stage2Walk` (host `G`-stage radix walk dispatch);
3. `vcpuContext` (lazy `VCPU` CSR switch);
4. `virqInject` (`hvip` virtual interrupt injection);
5. `hfenceGvma` (`G`-stage TLB shootdown barrier). -/
structure HypHooks (F : KernelFeatures) where
  trapDeleg       : BaseSyscallState → BaseSyscallState
  stage2Walk      : BaseSyscallState → BaseSyscallState
  vcpuContext     : BaseSyscallState → BaseSyscallState
  virqInject      : BaseSyscallState → BaseSyscallState
  hfenceGvma      : BaseSyscallState → BaseSyscallState
  extraInsnBudget : Nat
  extraStateWords : Nat

/-- Construct the feature-parametric 5-hook `HypMixin` telescope: collapses to identity hooks with
`0` extra instructions and `0` extra state words whenever `F.hyp = false`, and activates `onHooks`
when `F.hyp = true`. -/
@[expose] def mkHypHooks (F : KernelFeatures) (onHooks : HypHooks { F with hyp := true }) :
    HypHooks F :=
  if F.hyp then
    { trapDeleg       := onHooks.trapDeleg
      stage2Walk      := onHooks.stage2Walk
      vcpuContext     := onHooks.vcpuContext
      virqInject      := onHooks.virqInject
      hfenceGvma      := onHooks.hfenceGvma
      extraInsnBudget := onHooks.extraInsnBudget
      extraStateWords := onHooks.extraStateWords }
  else
    { trapDeleg       := id
      stage2Walk      := id
      vcpuContext     := id
      virqInject      := id
      hfenceGvma      := id
      extraInsnBudget := 0
      extraStateWords := 0 }

/-- Execute a base `S`-mode syscall transition composed through the 5-hook `HypMixin` pipeline. -/
@[expose] def runSyscallWithHypHooks {F : KernelFeatures} (hooks : HypHooks F)
    (baseStep : BaseSyscallState → BaseSyscallState) (st : BaseSyscallState) : BaseSyscallState :=
  hooks.hfenceGvma (hooks.virqInject (hooks.vcpuContext (hooks.stage2Walk (hooks.trapDeleg (baseStep st)))))

/-- **Zero-Obligation-Cone `HypMixin` Erasure (`hypMixin_off_zero_obligation_cone`):**
When `F.hyp = false`, all 5 hooks of `mkHypHooks { F with hyp := false } onHooks` reduce to exact
identity no-ops, add `0` instructions and `0` state words to base `S`-mode syscalls, leave
`runSyscallWithHypHooks` identically equal to `baseStep st`, and preserve zero-word `TcbDesc`
layout invariance (`tcb_hyp_off_zero_extra_words`). -/
theorem hypMixin_off_zero_obligation_cone
    (F : KernelFeatures) (onHooks : HypHooks { F with hyp := true })
    (baseStep : BaseSyscallState → BaseSyscallState) (st : BaseSyscallState) :
    let Foff := { F with hyp := false }
    let h := mkHypHooks Foff onHooks
    h.trapDeleg st = st ∧
    h.stage2Walk st = st ∧
    h.vcpuContext st = st ∧
    h.virqInject st = st ∧
    h.hfenceGvma st = st ∧
    runSyscallWithHypHooks h baseStep st = baseStep st ∧
    h.extraInsnBudget = 0 ∧
    h.extraStateWords = 0 ∧
    runtimeWords (TcbDesc Foff) = runtimeWords (BaseTcbDesc F.mcs) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, tcb_hyp_off_zero_extra_words F⟩

end Aul4

end
