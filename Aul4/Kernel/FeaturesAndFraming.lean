module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Core.GIDesc
public import Aurora.Core.BunchedUmem
public import Aul4.Kernel.Notification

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
Disabling `hyp` erases `tcbVcpu` to **zero physical words**, matching the word count of `BaseTcbDesc F.mcs`. -/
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

/-- Framing must preserve real enabled banks. Each lookup observes the
corresponding supplied subtree exactly when its feature is present. -/
theorem optional_banks_lookup (F : KernelFeatures) (v f i : UmemView) (p : NibPath) :
    let banks := mkOptionalFeatureBanks F v f i
    exclAt (bankVcpu :: p) banks = (if F.hyp then exclAt p v else none) ∧
    exclAt (bankFpu :: p) banks = (if F.fpu then exclAt p f else none) ∧
    exclAt (bankIommu :: p) banks = (if F.iommu then exclAt p i else none) := by
  have read (b : Bool) (t : UmemView) :
      exclAt p (optBank b t) = (if b then exclAt p t else none) := by
    cases b
    · cases p <;> rfl
    · rfl
  exact ⟨read F.hyp v, read F.fpu f, read F.iommu i⟩

/-- An all-enabled profile gives access to three independent banks and
allocates both the scheduling and virtualization fields in the TCB. -/
theorem enabled_banks_witness (v f i : ExclKind) :
    let banks := mkOptionalFeatureBanks sampleHypFeatures (.exclLeaf v) (.exclLeaf f) (.exclLeaf i)
    exclAt [bankVcpu] banks = some v ∧ exclAt [bankFpu] banks = some f ∧
      exclAt [bankIommu] banks = some i ∧ runtimeWords (TcbDesc sampleHypFeatures) = [7] := by
  obtain ⟨hv, hf, hi⟩ := optional_banks_lookup sampleHypFeatures (.exclLeaf v) (.exclLeaf f)
    (.exclLeaf i) []
  exact ⟨hv, hf, hi, rfl⟩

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
        | _ => none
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
        | rwTwistPage _ | soonSlot _ _ | inFlightLease _ _ | reuseCredit _
        | parkedSlot _ _ | padTicket _ | retiredPad _ => cases hIpc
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
2. `gStageWalk` (host `G`-stage radix walk dispatch);
3. `vcpuContext` (lazy `VCPU` CSR switch);
4. `virqInject` (`hvip` virtual interrupt injection);
5. `hfenceGvma` (`G`-stage TLB shootdown barrier). -/
structure HypHooks (F : KernelFeatures) where
  trapDeleg       : BaseSyscallState → BaseSyscallState
  gStageWalk      : BaseSyscallState → BaseSyscallState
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
      gStageWalk      := onHooks.gStageWalk
      vcpuContext     := onHooks.vcpuContext
      virqInject      := onHooks.virqInject
      hfenceGvma      := onHooks.hfenceGvma
      extraInsnBudget := onHooks.extraInsnBudget
      extraStateWords := onHooks.extraStateWords }
  else
    { trapDeleg       := id
      gStageWalk      := id
      vcpuContext     := id
      virqInject      := id
      hfenceGvma      := id
      extraInsnBudget := 0
      extraStateWords := 0 }

/-- Enabling virtualization selects the supplied pipeline, including the
instruction budget and the additional state carried by that implementation. -/
theorem hypMixin_on_selects_hooks (F : KernelFeatures) (hooks : HypHooks { F with hyp := true }) :
    mkHypHooks { F with hyp := true } hooks = hooks := rfl

/-- Execute a base `S`-mode syscall transition composed through the 5-hook `HypMixin` pipeline. -/
@[expose] def runSyscallWithHypHooks {F : KernelFeatures} (hooks : HypHooks F)
    (baseStep : BaseSyscallState → BaseSyscallState) (st : BaseSyscallState) : BaseSyscallState :=
  hooks.hfenceGvma (hooks.virqInject (hooks.vcpuContext (hooks.gStageWalk (hooks.trapDeleg (baseStep st)))))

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
    h.gStageWalk st = st ∧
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
