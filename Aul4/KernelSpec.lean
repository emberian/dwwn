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
      exclAt [slot] bfView' = some (.anchoredCell newD) := by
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
              if j = slot then .exclLeaf (.anchoredCell newD) else slots j), rfl, ?_⟩
          simp only [exclAt, ↓reduceIte]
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
          let mSlots' : Fin 16 → UmemView := fun j =>
            if j = slot then .exclLeaf (.anchoredCell newD) else mSlots j
          refine ⟨.capNode gb gl bank mSlots', ?_, ?_⟩
          · refine viewOp_capNode_of_slots gb gl bank _ fSlots mSlots' (fun j => ?_)
            if hj : j = slot then
              subst hj
              simp only [mSlots', hFrameHole, ↓reduceIte, viewOp_hole_right]
            else
              simp only [mSlots', hj, ↓reduceIte]
              exact hmSlots j
          · simp only [exclAt, mSlots', ↓reduceIte]
      else
        simp only [hk, ↓reduceIte] at hRep
        cases hRep

/-- **Uniform Cross-Feature Spatial Framing (`generic_ipc_frames_across_optional_banks`):**
Across **all 32 feature configurations `F : KernelFeatures` in one single proof**, any successful
`endpointSendIpc` on `activeView` (`Δ_cspace * Δ_ipc`) frames across arbitrary optional feature
banks `Δ_vcpu[F.hyp] * Δ_fpu[F.fpu] * Δ_iommu[F.iommu]` (plus any additional kernel frame `restFrame`),
updating the target IPC endpoint while preserving every VCPU, FPU, and IOMMU resource verbatim. -/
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
      exclAt [bankIpc, epSlot] kernView' = some (.anchoredCell newMsgDigest) ∧
      (∀ sub : NibPath,
        exclAt (bankVcpu :: sub) kernView' = exclAt (bankVcpu :: sub) kernView ∧
        exclAt (bankFpu :: sub) kernView' = exclAt (bankFpu :: sub) kernView ∧
        exclAt (bankIommu :: sub) kernView' = exclAt (bankIommu :: sub) kernView) := by
  have _ := hOptFrame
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
                obtain ⟨ipcMerged', hMerge0, hNewAt⟩ :=
                  replaceSlotInBank_frame epSlot oldMsgDigest newMsgDigest
                    (slots bankIpc) ipcBank' .hole (slots bankIpc) hRep
                    (viewOp_hole_right (slots bankIpc))
                rw [viewOp_hole_right] at hMerge0
                injection hMerge0 with hEqBank
                subst hEqBank
                refine ⟨.capNode 0 0 0 (fun i => if i = bankIpc then ipcBank' else slots i),
                  rfl, ?_, fun sub => ?_⟩
                · simp only [exclAt, ↓reduceIte]
                  exact hNewAt
                · simp only [exclAt, hNeV, hNeF, hNeI, ↓reduceIte, and_self]
              | roSensory _ | exclLeaf _ => cases hKernSplit
              | capNode gbF glF bF fSlots =>
                obtain ⟨hgbF, hglF, hbF, kSlots, hkSlots, rfl⟩ :=
                  (viewOp_capNode_eq_some_iff 0 0 0 slots gbF glF bF fSlots kernView).mp hKernSplit
                subst hgbF; subst hglF; subst hbF
                obtain ⟨ipcMerged', hIpcMerge', hNewAt⟩ :=
                  replaceSlotInBank_frame epSlot oldMsgDigest newMsgDigest
                    (slots bankIpc) ipcBank' (fSlots bankIpc) (kSlots bankIpc)
                    hRep (hkSlots bankIpc)
                let kSlots' : Fin 16 → UmemView := fun i =>
                  if i = bankIpc then ipcMerged' else kSlots i
                refine ⟨.capNode 0 0 0 kSlots', ?_, ?_, fun sub => ?_⟩
                · refine viewOp_capNode_of_slots 0 0 0 _ fSlots kSlots' (fun i => ?_)
                  if hi : i = bankIpc then
                    subst hi
                    simp only [kSlots', ↓reduceIte]
                    exact hIpcMerge'
                  else
                    simp only [kSlots', hi, ↓reduceIte]
                    exact hkSlots i
                · simp only [exclAt, kSlots', ↓reduceIte]
                  exact hNewAt
                · simp only [exclAt, kSlots', hNeV, hNeF, hNeI, ↓reduceIte, and_self]
          else
            simp only [hCapEq, ↓reduceIte] at hIpc
            cases hIpc
    else
      simp only [hHdr, ↓reduceIte] at hIpc
      cases hIpc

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

/-- Closed concrete witness establishing `StoresDisjointFromPtes` on a load/ALU region over `sampleTwoStageMem`. -/
theorem storesDisjointFromPtes_sample_witness :
    StoresDisjointFromPtes sv39Spec sv39x4Spec 0x20000 0x10000 sampleTwoStageMem [.load 8, .aluStep 1] := by
  intro vaddr val paddr pt hMem
  rcases List.mem_cons.mp hMem with hEq | h1
  · cases hEq
  · rcases List.mem_cons.mp h1 with hEq | h2
    · cases hEq
    · cases h2

end Aul4

end
