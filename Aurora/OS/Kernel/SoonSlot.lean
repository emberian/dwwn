module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.OS.Kernel.MerkleCert
public import Aurora.OS.Kernel.Weakening
public import Aurora.Core.MeterBound
public import Aurora.Core.ScopedFoldEngine

public section
namespace Aurora.OS

open Aurora.Core
open Aurora.Core.Umem
open Aurora.Core.Syntax

/-! ## 5. Unified `GenLeaseSlot(needsDrainFence : Bool)` & `DragonsNet` 3-State DMA Leases -/

export Aurora.Core.Umem
  (GenSlotState GenLeaseSlot genLeaseSlot_cancel_never_releases genLeaseSlot_reap_advances_gen_strictly)

/-- DMA uses the same state machine as a parked slot. Reaping generation g
moves directly to idle (g + 1), so reacquisition never increments twice. -/
abbrev LeaseLifecycle := GenSlotState

@[expose] def leaseMayReleaseBuffer (st : LeaseLifecycle) : Bool :=
  GenLeaseSlot.isReleased ⟨true, st⟩

@[expose] def leaseBufferOwnedByNic (st : LeaseLifecycle) : Bool :=
  !leaseMayReleaseBuffer st

@[expose] def cancelLease (st : LeaseLifecycle) : Option LeaseLifecycle :=
  let slot : GenLeaseSlot := ⟨true, st⟩
  (slot.cancel slot.curGen).map GenLeaseSlot.state

@[expose] def reapLease (hwFenceGen : Nat) (st : LeaseLifecycle) : Option LeaseLifecycle :=
  (GenLeaseSlot.reap ⟨true, st⟩ hwFenceGen).map GenLeaseSlot.state

@[expose] def recycleReapedLease (st : LeaseLifecycle) : Option LeaseLifecycle :=
  (GenLeaseSlot.acquire ⟨true, st⟩).map fun p => p.1.state

theorem cancel_never_releases (st st' : LeaseLifecycle)
    (hCancel : cancelLease st = some st') :
    leaseMayReleaseBuffer st' = false ∧ leaseBufferOwnedByNic st' = true := by
  cases st with
  | idle _ | canceling _ => cases hCancel
  | inFlight g =>
    simp only [cancelLease, GenLeaseSlot.cancel, GenLeaseSlot.curGen,
      beq_self_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq] at hCancel
    subst st'
    exact ⟨rfl, rfl⟩

theorem reap_requires_matching_gen (hwFenceGen gen : Nat) (st' : LeaseLifecycle)
    (hReap : reapLease hwFenceGen (.canceling gen) = some st') :
    hwFenceGen = gen ∧ st' = .idle (gen + 1) ∧ leaseMayReleaseBuffer st' = true ∧
    recycleReapedLease st' = some (.inFlight (gen + 1)) := by
  unfold reapLease GenLeaseSlot.reap at hReap
  cases hEq : (hwFenceGen == gen) with
  | false => simp [hEq] at hReap
  | true =>
    simp only [hEq, ↓reduceIte, Option.map_some, Option.some.injEq] at hReap
    subst st'
    exact ⟨beq_iff_eq.mp hEq, rfl, rfl, rfl⟩

theorem genLeaseSlot_dma_cancel_never_releases (slot slot' : GenLeaseSlot) (capGen : Nat)
    (hFence : slot.needsDrainFence = true)
    (hCancel : slot.cancel capGen = some slot') :
    slot'.isReleased = false ∧ slot'.state = .canceling slot.curGen ∧
    leaseBufferOwnedByNic slot'.state = true := by
  obtain ⟨hRel, hSt, _⟩ := genLeaseSlot_cancel_never_releases slot slot' capGen hFence hCancel
  refine ⟨hRel, hSt, ?_⟩
  rw [hSt]
  rfl

theorem dma_recycle_generation_regression :
    recycleReapedLease (.canceling 7) = none ∧
    reapLease 6 (.canceling 7) = none ∧
    (reapLease 7 (.canceling 7)).bind recycleReapedLease = some (.inFlight 8) :=
  ⟨rfl, rfl, rfl⟩

theorem genLeaseSlot_reap_requires_matching_gen (slot slot' : GenLeaseSlot) (hwFenceGen : Nat)
    (hReap : slot.reap hwFenceGen = some slot') :
    hwFenceGen = slot.curGen ∧ slot'.isReleased = true ∧
    slot.curGen < slot'.curGen ∧ slot'.curGen = slot.curGen + 1 := by
  obtain ⟨hGen, hRel, hLt, hInc, _, _⟩ :=
    genLeaseSlot_reap_advances_gen_strictly slot slot' hwFenceGen hReap
  exact ⟨hGen, hRel, hLt, hInc⟩

/-! ## 6. Primitive 4: Honest `SoonSlot`, `DelimitedResumption`, Multi-Shot vs 1-Shot, & Coherent Migration -/

/-- Dynamic real-time cost profile pairing WCET steps (`costDynamicWcet`) with worst-case
memory-access count (`termMemAccessBound`). -/
structure DynamicWcetProfile where
  wcetSteps   : Nat
  memAccesses : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Worst-case dynamic memory-access upper bound (`memLoad`/`memStore`) folded over `Term`. -/
@[expose] def termMemAccessBound {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {ty : Ty Sig} {sec : SecrecyLabel} :
    Term Sig Φ Δ pIn pOut ty sec → Nat
  | .ret _ _ => 0
  | .letNeed _ _ _ _ body => termMemAccessBound body
  | .letPhi _ rhs body => termMemAccessBound rhs + termMemAccessBound body
  | .letPair _ _ _ _ _ _ body => termMemAccessBound body
  | .shiftCommit _ _ _ _ _ _ body => termMemAccessBound body
  | .squeezeChallenge _ _ _ body => termMemAccessBound body
  | .readReg _ _ _ body => termMemAccessBound body
  | .readPc _ _ body => termMemAccessBound body
  | .memLoad _ _ _ _ _ _ body => 1 + termMemAccessBound body
  | .memStore _ _ _ _ _ _ body => 1 + termMemAccessBound body
  | .specCapCheck _ _ _ _ onPass => termMemAccessBound onPass
  | .parCommit _ _ _ _ _ body => termMemAccessBound body
  | .gammaMux _ _ thenBr elseBr | .caseSum _ _ _ _ _ _ thenBr elseBr =>
    Nat.max (termMemAccessBound thenBr) (termMemAccessBound elseBr)
  | .thetaLoop fuel _ _ step cont => fuel * termMemAccessBound step + termMemAccessBound cont
  | .bridgeCut _ _ _ _ _ _ _ _ body => termMemAccessBound body
  | .parkCut _ _ _ _ _ _ _ _ => 0
  | .fillCut _ _ _ _ _ _ _ _ body => termMemAccessBound body

/-- Compute the dynamic WCET + memory-access profile directly from `Aurora.Core.Syntax.Term`. -/
@[expose] def dynamicCostProfile {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {ty : Ty Sig} {sec : SecrecyLabel}
    (t : Term Sig Φ Δ pIn pOut ty sec) : DynamicWcetProfile :=
  { wcetSteps   := costDynamicWcet t
    memAccesses := termMemAccessBound t }

/-- Suspended delimited continuation parked in a caller-owned `SoonSlot(slotIdx, gen)`,
represented with **zero host closures** as a first-order syntactic `Aurora.Core.Syntax.Term`
continuation (`resumeTerm`) plus `abortState` and `hasDmaInFlight` drain-fence flag. -/
structure DelimitedResumption (Sig : AlgSig) (Φ : List (Ty Sig × SecrecyLabel))
    (pIn pOut : Nat) (stateTy payloadTy : Ty Sig) where
  slotIdx            : Nat
  gen                : Nat
  ownerBank          : Nat
  ownerGeneration    : Nat
  continuationBudget : Nat
  hasDmaInFlight     : Bool
  pReleased          : UmemView
  pHeld              : UmemView
  resumeTerm         : Term Sig ((payloadTy, .pub) :: Φ) [] pIn pOut stateTy .pub
  abortState         : stateTy.denote

/-- Exact `SkewRig` resource grade of a captured continuation footprint `pHeld`:
- `hasExcl pHeld = false` $\implies$ duplicable `.omega` (`!Resumption`, multi-shot replay);
- `hasExcl pHeld = true` $\implies$ exact-once `.linExact` (non-droppable, 1-shot elimination). -/
@[expose] def resumptionGrade (pHeld : UmemView) : FIPGrade :=
  if hasExcl pHeld then .linExact else .omega

/-- **`pcmCore` Multi-Shot Characterization (`resumptionGrade_pcmCore_omega`):**
Restricting held continuation state to `pcmCore v` guarantees `.omega` multi-shot duplicability,
whereas any exclusive leaf forces `.linExact` exact-once elimination. -/
theorem resumptionGrade_pcmCore_omega (v : UmemView) (k : ExclKind) :
    resumptionGrade (pcmCore v) = .omega ∧
    resumptionGrade (.exclLeaf k) = .linExact := by
  have hNoExcl : hasExcl (pcmCore v) = false :=
    (pcmCore_eq_self_iff_no_excl (pcmCore v)).mp (pcmCore_idem v)
  simp [resumptionGrade, hNoExcl, hasExcl]

/-- The schedule lives in the slot across resumes and re-parks. While the device
owns a completed buffer, keep the entire continuation and its deferred outcome. -/
structure SoonSlotCell (Sig : AlgSig) (Φ : List (Ty Sig × SecrecyLabel))
    (pIn pOut : Nat) (stateTy payloadTy : Ty Sig) where
  lease     : GenLeaseSlot
  pending   : Option (DelimitedResumption Sig Φ pIn pOut stateTy payloadTy)
  schedule  : SchedCtx
  lastRun   : Nat := 0
  deferred  : Option (StepOutcome stateTy.denote × StepObs) := none

/-- Only a finished operation hands back a view. A trapped computation also
returns its footprint, and an abort carries its saved state as the outcome. -/
inductive SlotOpResult (Sig : AlgSig) (Φ : List (Ty Sig × SecrecyLabel))
    (pIn pOut : Nat) (stateTy payloadTy : Ty Sig) where
  | finished       (nextSlot : SoonSlotCell Sig Φ pIn pOut stateTy payloadTy)
                   (released : UmemView) (response : StepOutcome stateTy.denote × StepObs)
  | cancelingDrain (nextSlot : SoonSlotCell Sig Φ pIn pOut stateTy payloadTy)
  | staleGeneration
  | emptySlot
  | bankRevoked
  | missingContinuationBudget
  | clockRollback

instance (sc : SchedCtx) : Decidable (SchedCtxWellFormed sc) := by
  unfold SchedCtxWellFormed
  infer_instance

/-- A split authorizes precisely the released and retained parts of the total
view. The total must also be free of aliases across paths. -/
@[expose] def parkSoonSlot {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {pIn pOut : Nat} {stateTy payloadTy : Ty Sig}
    (banks : SpaceBankTable)
    (slot : SoonSlotCell Sig Φ pIn pOut stateTy payloadTy)
    (slotIdx ownerBank ownerGeneration contBudget : Nat) (hasDmaInFlight : Bool)
    (pRel pHeld pTot : UmemView) (_hSplit : SplitView pTot pRel pHeld)
    (resumeTerm : Term Sig ((payloadTy, .pub) :: Φ) [] pIn pOut stateTy .pub)
    (abortState : stateTy.denote) :
    Option (SoonSlotCell Sig Φ pIn pOut stateTy payloadTy × Nat) :=
  if slot.pending.isSome || slot.deferred.isSome || !uniqueResourceIds pTot ||
     (resourceIds pHeld).any (fun k => match k with
       | .inFlightLease i g => !hasDmaInFlight || i != slotIdx || g != slot.lease.curGen
       | _ => false) ||
     !isBankGenerationLive banks ownerBank ownerGeneration ||
     !decide (SchedCtxWellFormed slot.schedule) || contBudget == 0 ||
     decide (contBudget < (dynamicCostProfile resumeTerm).wcetSteps) then
    none
  else
    match slot.lease.acquire with
    | none => none
    | some (acqLease, gen) =>
      let r : DelimitedResumption Sig Φ pIn pOut stateTy payloadTy :=
        { slotIdx            := slotIdx
          gen                := gen
          ownerBank          := ownerBank
          ownerGeneration    := ownerGeneration
          continuationBudget := contBudget
          hasDmaInFlight     := hasDmaInFlight
          pReleased          := pRel
          pHeld              := pHeld
          resumeTerm         := resumeTerm
          abortState         := abortState }
      some ({ slot with lease := { acqLease with needsDrainFence := hasDmaInFlight },
                        pending := some r }, gen)

/-- Successful parking cannot give both parties a handle for the same
slot or DMA lease, even under different compressed paths. -/
theorem parkSoonSlot_disjoint_resource_ids {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {pIn pOut : Nat} {stateTy payloadTy : Ty Sig}
    (banks : SpaceBankTable)
    (slot next : SoonSlotCell Sig Φ pIn pOut stateTy payloadTy)
    (slotIdx ownerBank ownerGeneration contBudget gen : Nat) (dma : Bool)
    (pRel pHeld pTot : UmemView) (splitView : SplitView pTot pRel pHeld)
    (resumeTerm : Term Sig ((payloadTy, .pub) :: Φ) [] pIn pOut stateTy .pub)
    (abortState : stateTy.denote)
    (ok : parkSoonSlot banks slot slotIdx ownerBank ownerGeneration contBudget dma
      pRel pHeld pTot splitView resumeTerm abortState = some (next, gen)) :
    (resourceIds pRel).Nodup ∧ (resourceIds pHeld).Nodup ∧
    ∀ x ∈ resourceIds pRel, ∀ y ∈ resourceIds pHeld, x ≠ y := by
  apply (splitView_uniqueResourceIds_iff splitView).mp
  cases valid : uniqueResourceIds pTot with
  | true => rfl
  | false => simp [parkSoonSlot, valid] at ok

/-- A single hardware fence certifies one buffer and generation. A held
view may hide the lease at any depth, including below compressed guards. -/
theorem parkSoonSlot_fence_covers_held {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {pIn pOut : Nat} {stateTy payloadTy : Ty Sig}
    (banks : SpaceBankTable)
    (slot next : SoonSlotCell Sig Φ pIn pOut stateTy payloadTy)
    (slotIdx ownerBank ownerGeneration contBudget gen : Nat) (dma : Bool)
    (pRel pHeld pTot : UmemView) (splitView : SplitView pTot pRel pHeld)
    (resumeTerm : Term Sig ((payloadTy, .pub) :: Φ) [] pIn pOut stateTy .pub)
    (abortState : stateTy.denote)
    (i g : Nat) (member : ExclKind.inFlightLease i g ∈ resourceIds pHeld)
    (ok : parkSoonSlot banks slot slotIdx ownerBank ownerGeneration contBudget dma
      pRel pHeld pTot splitView resumeTerm abortState = some (next, gen)) :
    dma = true ∧ i = slotIdx ∧ g = gen := by
  unfold parkSoonSlot at ok
  split at ok
  · contradiction
  · rename_i admitted
    simp only [Bool.or_eq_true, not_or] at admitted
    have covers : (!dma || i != slotIdx || g != slot.lease.curGen) = false :=
      Bool.eq_false_iff.mpr fun bad =>
        admitted.1.1.1.1.2 (List.any_eq_true.mpr ⟨_, member, bad⟩)
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', bne_eq_false_iff_eq] at covers
    cases hs : slot.lease.state <;> simp only [GenLeaseSlot.acquire, hs, Option.some.injEq,
      Prod.mk.injEq, reduceCtorEq] at ok
    all_goals first | contradiction | exact ⟨covers.1.1, covers.1.2,
      covers.2.trans (by rw [GenLeaseSlot.curGen, hs]; exact ok.2)⟩

theorem parkSoonSlot_cannot_duplicate_exclusive (k : ExclKind) :
    ¬ SplitView .hole (.exclLeaf k) (.exclLeaf k) := by
  unfold SplitView
  rw [exclLeaf_self_disjoint]
  intro h
  cases h

theorem parkSoonSlot_exclusive_split_witness (k : ExclKind) :
    SplitView (.exclLeaf k) .hole (.exclLeaf k) := rfl

section Admission

open Aurora.Core.ScopedFoldEngine Aurora.Meta.ContextualDeLaM
open Aurora.Meta.HigherOrderNbe

variable {Φ Ψ : IntCtx stdAlgSig} {Δ : LinCtx stdAlgSig}
  {p q : Nat} {a : Ty stdAlgSig}

/-- Reserve the requested WCET in the sporadic server only after checking
the public command, its static memory spaces and its available meter. -/
@[expose] def SchedCtx.admitPublic (sc : SchedCtx) (now budget : Nat)
    (allows : Nat → Bool) (st : MachineState) (t : Term stdAlgSig Φ Δ p q a .pub) :
    Option SchedCtx :=
  let summary := IfcEffectSummary t
  if decide (SchedCtxWellFormed sc) && t.exactBindings && summary.ifc &&
      summary.spaces.all allows && decide (costDynamicWcet t ≤ budget ∧ budget ≤ st.meter)
  then consumeWcet sc now budget
  else none

/-- The scheduler debit is a WCET reservation. The machine meter pays for
memory accesses only. The separate iteration fuel of a thetaLoop can still
run out. The space policy applies to every observed access, including traps. -/
theorem SchedCtx.admitPublic_safe {sc charged : SchedCtx} {now budget : Nat}
    {allows : Nat → Bool} {st : MachineState} {t : Term stdAlgSig Φ Δ p q a .pub}
    (ok : sc.admitPublic now budget allows st t = some charged)
    (φ : PhiEnv Φ) (δ : DeltaEnv Δ) :
    let z := evalSem φ δ st t
    SchedCtxWellFormed charged ∧ t.evalPublic? φ δ st = some z ∧
    (∀ last, z.1 ≠ .trapped .outOfMeter last) ∧
    4 * z.2.memAccesses.length ≤ budget ∧ z.2.pcTrace.length ≤ budget ∧
    (∀ e ∈ z.2.memAccesses, allows e.space = true) := by
  unfold SchedCtx.admitPublic at ok
  dsimp only at ok
  split at ok
  · rename_i checks
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at checks
    obtain ⟨⟨⟨⟨wf, exactUse⟩, safe⟩, policy⟩, fits, funded⟩ := checks
    have summary := standardFusion.2.2.fundamental t
    have bounds := evalSem_wcet_bounds t φ δ st
    exact ⟨(consumeWcet_total_Replenished_le_budgetB _ _ _ _ wf ok).2.2,
      (evalPublic?_accepts_iff ..).mpr ⟨safe, exactUse, rfl⟩,
      evalSem_budget_safe t φ δ st budget fits funded,
      Nat.le_trans bounds.2.1 fits, Nat.le_trans bounds.2.2 fits,
      fun e he => policy _ (summary.2 φ δ st e he)⟩
  · cases ok

/-- One admission covers the same public task after renaming persistent
inputs and adding a frame of zero-demand linear slots. No charge or access
policy is recomputed from the transformed syntax. -/
theorem SchedCtx.admitPublic_framed {sc charged : SchedCtx} {now budget : Nat}
    {allows : Nat → Bool} {st : MachineState} {t : Term stdAlgSig Φ Δ p q a .pub}
    (ok : sc.admitPublic now budget allows st t = some charged)
    (ρ : PhiRen Φ Ψ) (Γ : LinCtx stdAlgSig)
    (φ : PhiEnv Φ) (ψ : PhiEnv Ψ) (hp : PhiPubEq φ (ρ.pull ψ))
    (δ : DeltaEnv Δ) (ε : DeltaEnv (Δ ++ zeroizeCtx Γ)) (hd : DeltaPubEq δ (frameEnv Γ ε)) :
    let z := evalSem ψ ε st (frameTerm Γ (walk copy ρ t))
    z = evalSem φ δ st t ∧ (∀ last, z.1 ≠ .trapped .outOfMeter last) ∧
    4 * z.2.memAccesses.length ≤ budget ∧ z.2.pcTrace.length ≤ budget ∧
    (∀ e ∈ z.2.memAccesses, allows e.space = true) := by
  obtain ⟨_, run, bounds⟩ := admitPublic_safe ok φ δ
  have safe := ((evalPublic?_accepts_iff ..).mp run).1
  have eq := (ifcEffectSummary_public t safe ρ Γ φ ψ hp δ ε hd st).1
  dsimp only
  rw [eq]
  exact ⟨rfl, bounds⟩

/-- The grant depends on both the server's eligible refill and the
memory-space policy. Run the admitted store under an extra hidden binder. -/
@[expose] def publicAdmissionCheck (st : MachineState) : Bool :=
  let t : Term stdAlgSig [] [] 0 0 (.word 64) .pub :=
    .memStore 7 .b8 .nil .nil (.litAddr 16 .nil) (.litWord 37 .nil)
      (.ret (Nat.le_refl 0) (.litWord 42 .nil))
  let sc : SchedCtx := ⟨5, 10, 1, [⟨5, 2⟩], 0⟩
  let funded := { st with meter := 5 }
  let ρ : PhiRen [] [(.bool, .hid)] (Sig := stdAlgSig) := .wk
  let cmd := frameTerm [] (walk copy ρ t)
  let φ : PhiEnv (Sig := stdAlgSig) [(.bool, .hid)] := .cons (ty := .bool) true .nil
  let result : StepOutcome (BitVec 64) × StepObs := evalSem φ .nil funded cmd
  (sc.admitPublic 1 5 (· == 7) funded t).isNone &&
    (sc.admitPublic 2 5 (· == 8) funded t).isNone &&
    (sc.admitPublic 2 5 (· == 7) { st with meter := 4 } t).isNone &&
    match sc.admitPublic 2 5 (· == 7) funded t, result with
    | some next, (.ok v last, obs) =>
      next.headRefill 2 == 0 && next.headRefill 12 == 5 && last.meter == 4 &&
      last.mem 7 16 == 37 && v == 42#64 && obs.memAccesses.map (·.space) == [7]
    | _, _ => false

end Admission

section SoonSlot
variable {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
  {pIn pOut : Nat} {stateTy payloadTy : Ty Sig}

/-- Single exit path for aborts and one-shot execution. Either indication
of active DMA suffices to require the fence, even for an inconsistent input. -/
@[expose] def SoonSlotCell.finish
    (slot : SoonSlotCell Sig Φ pIn pOut stateTy payloadTy)
    (capGen : Nat) (response : StepOutcome stateTy.denote × StepObs) :
    SlotOpResult Sig Φ pIn pOut stateTy payloadTy :=
  match slot.pending with
  | none => .emptySlot
  | some r =>
    if r.gen != capGen || slot.deferred.isSome then .staleGeneration
    else
      let lease := { slot.lease with needsDrainFence := slot.lease.needsDrainFence || r.hasDmaInFlight }
      match lease.cancel capGen with
      | none => .staleGeneration
      | some next =>
        if next.isReleased then
          .finished { slot with lease := next, pending := none } r.pHeld response
        else
          .cancelingDrain { slot with lease := next, deferred := some response }

@[expose] def slotInFlightAt (lease : GenLeaseSlot) (capGen : Nat) : Bool :=
  match lease.state with
  | .inFlight g => g == capGen
  | .idle _ | .canceling _ => false

/-- Charge the entire meter allowance to the slot before execution. A persistent
continuation may replay only from the returned schedule. DMA always fences. -/
@[expose] def resumeSoonSlot (banks : SpaceBankTable)
    (slot : SoonSlotCell Sig Φ pIn pOut stateTy payloadTy)
    (capGen now : Nat) (payload : payloadTy.denote)
    (φ : PhiEnv Φ) (st : MachineState) :
    SlotOpResult Sig Φ pIn pOut stateTy payloadTy :=
  if !slotInFlightAt slot.lease capGen then .staleGeneration
  else
    match slot.pending with
    | none => .emptySlot
    | some r =>
      if r.gen != capGen || slot.deferred.isSome then .staleGeneration
      else if !isBankGenerationLive banks r.ownerBank r.ownerGeneration then .bankRevoked
      else if now < slot.lastRun then .clockRollback
      else if r.continuationBudget == 0 ||
              decide (r.continuationBudget < (dynamicCostProfile r.resumeTerm).wcetSteps) ||
              !decide (SchedCtxWellFormed slot.schedule) then
        .missingContinuationBudget
      else
        match consumeWcet slot.schedule now r.continuationBudget with
        | none => .missingContinuationBudget
        | some charged =>
          let slot' := { slot with schedule := charged, lastRun := now }
          let response := evalSem (PhiEnv.cons (ty := payloadTy) (sec := .pub) payload φ)
            .nil { st with meter := r.continuationBudget } r.resumeTerm
          if slot.lease.needsDrainFence || r.hasDmaInFlight then slot'.finish capGen response
          else
            match resumptionGrade r.pHeld with
            | .omega => .finished slot' .hole response
            | _ => slot'.finish capGen response

/-- Abort returns both the held resources and the saved state. If a drain is
needed the pair remains in the slot until the matching hardware acknowledgement. -/
@[expose] def abortSoonSlot (slot : SoonSlotCell Sig Φ pIn pOut stateTy payloadTy)
    (capGen : Nat) (st : MachineState) : SlotOpResult Sig Φ pIn pOut stateTy payloadTy :=
  if !slotInFlightAt slot.lease capGen then .staleGeneration
  else
    match slot.pending with
    | none => .emptySlot
    | some r => slot.finish capGen (.ok r.abortState st, StepObs.empty)

/-- A successful reap is the unique transfer point for a draining slot.
A missing or mismatched hardware fence never produces a released view. -/
@[expose] def reapSoonSlotDrain
    (slot : SoonSlotCell Sig Φ pIn pOut stateTy payloadTy) (hwFenceGen : Nat) :
    SlotOpResult Sig Φ pIn pOut stateTy payloadTy :=
  match slot.lease.reap hwFenceGen, slot.pending, slot.deferred with
  | some next, some r, some response =>
    if r.gen == hwFenceGen then
      .finished { slot with lease := next, pending := none, deferred := none } r.pHeld response
    else .staleGeneration
  | _, _, _ => .staleGeneration

/-- Canonical slot immediately following a successful acquisition. -/
@[expose] def DelimitedResumption.liveSlot
    (r : DelimitedResumption Sig Φ pIn pOut stateTy payloadTy)
    (sc : SchedCtx) (lastRun : Nat) : SoonSlotCell Sig Φ pIn pOut stateTy payloadTy :=
  { lease := ⟨r.hasDmaInFlight, .inFlight r.gen⟩, pending := some r,
    schedule := sc, lastRun := lastRun }

theorem soonSlot_abort_dma_enters_cancelingDrain
    (r : DelimitedResumption Sig Φ pIn pOut stateTy payloadTy)
    (sc : SchedCtx) (lastRun : Nat) (hDma : r.hasDmaInFlight = true) (st : MachineState) :
    let slot := r.liveSlot sc lastRun
    let draining := { slot with lease := ⟨true, .canceling r.gen⟩,
                                deferred := some (.ok r.abortState st, StepObs.empty) }
    abortSoonSlot slot r.gen st = .cancelingDrain draining ∧
    draining.pending = some r ∧ draining.lease.isReleased = false ∧
    reapSoonSlotDrain draining r.gen =
      .finished { slot with lease := ⟨true, .idle (r.gen + 1)⟩, pending := none }
        r.pHeld (.ok r.abortState st, StepObs.empty) := by
  simp [abortSoonSlot, slotInFlightAt, DelimitedResumption.liveSlot, SoonSlotCell.finish, hDma,
        GenLeaseSlot.cancel, GenLeaseSlot.isReleased, reapSoonSlotDrain, GenLeaseSlot.reap]

theorem soonSlot_abort_software_returns_held
    (r : DelimitedResumption Sig Φ pIn pOut stateTy payloadTy)
    (sc : SchedCtx) (lastRun : Nat) (hDma : r.hasDmaInFlight = false) (st : MachineState) :
    let slot := r.liveSlot sc lastRun
    abortSoonSlot slot r.gen st =
      .finished { slot with lease := ⟨false, .idle (r.gen + 1)⟩, pending := none }
        r.pHeld (.ok r.abortState st, StepObs.empty) := by
  simp [abortSoonSlot, slotInFlightAt, DelimitedResumption.liveSlot, SoonSlotCell.finish, hDma,
        GenLeaseSlot.cancel, GenLeaseSlot.isReleased]

/-- A live continuation cannot execute by resetting its machine meter when its
server lacks funds. This holds even for a persistent footprint. -/
theorem resumeSoonSlot_rejects_overdraw
    (banks : SpaceBankTable) (r : DelimitedResumption Sig Φ pIn pOut stateTy payloadTy)
    (sc : SchedCtx) (lastRun now : Nat)
    (hLive : isBankGenerationLive banks r.ownerBank r.ownerGeneration = true)
    (mono : lastRun ≤ now) (empty : consumeWcet sc now r.continuationBudget = none)
    (payload : payloadTy.denote) (φ : PhiEnv Φ) (st : MachineState) :
    resumeSoonSlot banks (r.liveSlot sc lastRun) r.gen now payload φ st =
      .missingContinuationBudget := by
  simp [resumeSoonSlot, slotInFlightAt, DelimitedResumption.liveSlot, hLive, Nat.not_lt.mpr mono, empty]

/-- The second invocation draws its own allowance from the first invocation's
post-state. Both exact evaluations are returned, including traps. -/
theorem resumeSoonSlot_omega_multishot
    (banks : SpaceBankTable) (r : DelimitedResumption Sig Φ pIn pOut stateTy payloadTy)
    (sc sc₁ sc₂ : SchedCtx) (t₀ t₁ t₂ : Nat)
    (hLive : isBankGenerationLive banks r.ownerBank r.ownerGeneration = true)
    (hBudgetPos : (r.continuationBudget == 0) = false)
    (hWcetOk : (dynamicCostProfile r.resumeTerm).wcetSteps ≤ r.continuationBudget)
    (hOmega : resumptionGrade r.pHeld = .omega) (hDma : r.hasDmaInFlight = false)
    (wf : SchedCtxWellFormed sc) (h₁ : t₀ ≤ t₁) (h₂ : t₁ ≤ t₂)
    (charge₁ : consumeWcet sc t₁ r.continuationBudget = some sc₁)
    (charge₂ : consumeWcet sc₁ t₂ r.continuationBudget = some sc₂)
    (p₁ p₂ : payloadTy.denote) (φ : PhiEnv Φ) (st₁ st₂ : MachineState) :
    resumeSoonSlot banks (r.liveSlot sc t₀) r.gen t₁ p₁ φ st₁ =
      .finished (r.liveSlot sc₁ t₁) .hole
        (evalSem (PhiEnv.cons p₁ φ) .nil { st₁ with meter := r.continuationBudget } r.resumeTerm) ∧
    resumeSoonSlot banks (r.liveSlot sc₁ t₁) r.gen t₂ p₂ φ st₂ =
      .finished (r.liveSlot sc₂ t₂) .hole
        (evalSem (PhiEnv.cons p₂ φ) .nil { st₂ with meter := r.continuationBudget } r.resumeTerm) := by
  have wf₁ := (consumeWcet_total_Replenished_le_budgetB _ _ _ _ wf charge₁).2.2
  simp [resumeSoonSlot, slotInFlightAt, DelimitedResumption.liveSlot, hLive, hBudgetPos,
        Nat.not_lt.mpr hWcetOk, hOmega, hDma, wf, wf₁, Nat.not_lt.mpr h₁, Nat.not_lt.mpr h₂,
        charge₁, charge₂]

theorem soonSlot_resume_dma_enters_cancelingDrain
    (banks : SpaceBankTable) (r : DelimitedResumption Sig Φ pIn pOut stateTy payloadTy)
    (sc charged : SchedCtx) (lastRun now : Nat)
    (hLive : isBankGenerationLive banks r.ownerBank r.ownerGeneration = true)
    (hBudgetPos : (r.continuationBudget == 0) = false)
    (hWcetOk : (dynamicCostProfile r.resumeTerm).wcetSteps ≤ r.continuationBudget)
    (hDma : r.hasDmaInFlight = true)
    (wf : SchedCtxWellFormed sc) (mono : lastRun ≤ now)
    (charge : consumeWcet sc now r.continuationBudget = some charged)
    (payload : payloadTy.denote) (φ : PhiEnv Φ) (st : MachineState) :
    let response := evalSem (PhiEnv.cons payload φ) .nil { st with meter := r.continuationBudget } r.resumeTerm
    let slot := r.liveSlot charged now
    let draining := { slot with lease := ⟨true, .canceling r.gen⟩, deferred := some response }
    resumeSoonSlot banks (r.liveSlot sc lastRun) r.gen now payload φ st = .cancelingDrain draining ∧
    draining.pending = some r ∧ draining.lease.isReleased = false ∧
    reapSoonSlotDrain draining r.gen =
      .finished { slot with lease := ⟨true, .idle (r.gen + 1)⟩, pending := none } r.pHeld response := by
  simp [resumeSoonSlot, slotInFlightAt, DelimitedResumption.liveSlot, hLive, hBudgetPos,
        Nat.not_lt.mpr hWcetOk, hDma, wf, Nat.not_lt.mpr mono, charge, SoonSlotCell.finish,
        GenLeaseSlot.cancel, GenLeaseSlot.isReleased, reapSoonSlotDrain, GenLeaseSlot.reap]

/-- After a one-shot dispatch neither resume nor abort can claim the
generation again, even while waiting for its hardware fence. -/
theorem soonSlot_stale_gen_rejected
    (banks : SpaceBankTable) (r : DelimitedResumption Sig Φ pIn pOut stateTy payloadTy)
    (sc charged : SchedCtx) (lastRun now : Nat)
    (hLive : isBankGenerationLive banks r.ownerBank r.ownerGeneration = true)
    (hBudgetPos : (r.continuationBudget == 0) = false)
    (hWcetOk : (dynamicCostProfile r.resumeTerm).wcetSteps ≤ r.continuationBudget)
    (hLin : resumptionGrade r.pHeld = .linExact)
    (wf : SchedCtxWellFormed sc) (mono : lastRun ≤ now)
    (charge : consumeWcet sc now r.continuationBudget = some charged)
    (p₁ p₂ : payloadTy.denote) (φ : PhiEnv Φ) (st st' : MachineState) (later : Nat) :
    match resumeSoonSlot banks (r.liveSlot sc lastRun) r.gen now p₁ φ st with
    | .finished post _ _ | .cancelingDrain post =>
      resumeSoonSlot banks post r.gen later p₂ φ st' = .staleGeneration ∧
      abortSoonSlot post r.gen st' = .staleGeneration
    | _ => False := by
  cases hDma : r.hasDmaInFlight <;>
    simp [resumeSoonSlot, slotInFlightAt, DelimitedResumption.liveSlot, hLive, hBudgetPos, hLin,
          Nat.not_lt.mpr hWcetOk, hDma, wf, Nat.not_lt.mpr mono, charge, SoonSlotCell.finish,
          GenLeaseSlot.cancel, GenLeaseSlot.isReleased, abortSoonSlot]

end SoonSlot

/-- A concrete, single-tick server with a reusable bank ID and generation. -/
@[expose] def soonSlotExampleBanks (generation : Nat) : SpaceBankTable :=
  { maxDepth := 1, entries := fun id =>
      if id == 0 then
        some { parentBank := none, alive := true, quotaBytesRem := 32,
               quotaNodesRem := 1, depth := 0, generation := generation }
      else none }

@[expose] def soonSlotExample (dma : Bool) (held : UmemView) :
    Option (SoonSlotCell stdAlgSig [] 0 0 (.word 64) (.word 64) × Nat) :=
  parkSoonSlot (soonSlotExampleBanks 3)
    { lease := ⟨false, .idle 7⟩, pending := none, schedule := ⟨1, 10, 1, [⟨1, 0⟩], 0⟩ }
    5 0 3 1 dma .hole held held rfl
    (.ret (Nat.le_refl 0) (.litWord (42 : BitVec 64) .nil)) (13 : BitVec 64)

@[expose] def soonSlotExampleResumption (dma : Bool) (held : UmemView) :
    DelimitedResumption stdAlgSig [] 0 0 (.word 64) (.word 64) :=
  { slotIdx := 5, gen := 7, ownerBank := 0, ownerGeneration := 3,
    continuationBudget := 1, hasDmaInFlight := dma, pReleased := .hole, pHeld := held,
    resumeTerm := .ret (Nat.le_refl 0) (.litWord (42 : BitVec 64) .nil),
    abortState := (13 : BitVec 64) }

/-- The stale fence cannot release the buffer. The matching fence returns 42 on
success and the saved 13 on abort, and the same release cannot be claimed twice. -/
theorem soonSlot_dma_transfer_regression (st : MachineState) :
    let held := UmemView.exclLeaf (.inFlightLease 5 7)
    let slot := (soonSlotExampleResumption true held).liveSlot ⟨1, 10, 1, [⟨1, 0⟩], 0⟩ 0
    let response : StepOutcome (BitVec 64) × StepObs := (.ok 42 { st with meter := 1 }, StepObs.empty)
    let aborted : StepOutcome (BitVec 64) × StepObs := (.ok 13 st, StepObs.empty)
    let done := { slot with lease := ⟨true, .canceling 7⟩, schedule := ⟨1, 10, 1, [⟨1, 10⟩], 0⟩,
                            deferred := some response }
    let canceled := { slot with lease := ⟨true, .canceling 7⟩, deferred := some aborted }
    let freed := { slot with lease := ⟨true, .idle 8⟩, pending := none }
    soonSlotExample false held = none ∧
    soonSlotExample true held = some (slot, 7) ∧
    resumeSoonSlot (soonSlotExampleBanks 3) slot 7 0 (0 : BitVec 64) .nil st = .cancelingDrain done ∧
    abortSoonSlot slot 7 st = .cancelingDrain canceled ∧
    reapSoonSlotDrain done 6 = .staleGeneration ∧
    reapSoonSlotDrain canceled 6 = .staleGeneration ∧
    abortSoonSlot done 7 st = .staleGeneration ∧
    resumeSoonSlot (soonSlotExampleBanks 3) canceled 7 0 (0 : BitVec 64) .nil st = .staleGeneration ∧
    reapSoonSlotDrain done 7 = .finished { freed with schedule := done.schedule } held response ∧
    reapSoonSlotDrain canceled 7 = .finished freed held aborted ∧
    reapSoonSlotDrain freed 7 = .staleGeneration :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The first replay spends the whole server budget. No replay is admitted
until its own replenishment matures, even if the caller supplies a fresh meter. -/
theorem soonSlot_omega_budget_regression (st : MachineState) :
    let slot := (soonSlotExampleResumption false .hole).liveSlot ⟨1, 10, 1, [⟨1, 0⟩], 0⟩ 0
    let post := { slot with schedule := ⟨1, 10, 1, [⟨1, 11⟩], 0⟩, lastRun := 1 }
    let replayed := { slot with schedule := ⟨1, 10, 1, [⟨1, 21⟩], 0⟩, lastRun := 11 }
    let dispatch := fun gen (s : SoonSlotCell stdAlgSig [] 0 0 (.word 64) (.word 64)) tick =>
      resumeSoonSlot (soonSlotExampleBanks gen) s 7 tick (0 : BitVec 64) .nil st
    let response : StepOutcome (BitVec 64) × StepObs := (.ok 42 { st with meter := 1 }, StepObs.empty)
    soonSlotExample false .hole = some (slot, 7) ∧
    dispatch 3 slot 1 = .finished post .hole response ∧
    dispatch 3 post 0 = .clockRollback ∧
    dispatch 3 post 1 = .missingContinuationBudget ∧
    dispatch 3 post 10 = .missingContinuationBudget ∧
    dispatch 4 post 11 = .bankRevoked ∧
    dispatch 3 post 11 = .finished replayed .hole response :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem parkSoonSlot_rejects_foreign_fences :
    soonSlotExample true (.exclLeaf (.inFlightLease 99 7)) = none ∧
    soonSlotExample true (.exclLeaf (.inFlightLease 5 42)) = none :=
  ⟨rfl, rfl⟩

/-- An otherwise valid split cannot park two paths to the same DMA lease. -/
theorem parkSoonSlot_rejects_aliased_leases :
    let held := UmemView.capNode 0 0 0 fun i =>
      if i.val = 1 ∨ i.val = 2 then .exclLeaf (.inFlightLease 5 7) else .hole
    soonSlotExample true held = none := by
  intro held
  have duplicate : uniqueResourceIds held = false := by
    unfold uniqueResourceIds
    apply decide_eq_false
    change ¬ ([ExclKind.inFlightLease 5 7, .inFlightLease 5 7]).Nodup
    simp
  simp [soonSlotExample, parkSoonSlot, duplicate]

/-- First-order syntactic migration adapter upgrading a parked `DelimitedResumption` across a
live `RatchetGate` code transition via syntactic `Term`s (zero host closures!), carrying:
- `abort_coherent`: proved coherence between `pushAbortExpr` and `pushState`;
- `adapterWcetSlack` & `slack_sufficient`: WCET slack bound guaranteeing migrated resumptions stay
  within `continuationBudget`. -/
structure SyntacticMigrationAdapter (Sig : AlgSig) (Φ : List (Ty Sig × SecrecyLabel))
    (pIn pOut : Nat) (oldStateTy newStateTy oldPayloadTy newPayloadTy : Ty Sig) where
  pullPayload      : Term Sig ((newPayloadTy, .pub) :: Φ) [] pIn pIn oldPayloadTy .pub
  pushState        : Term Sig ((oldStateTy, .pub) :: Φ) [] pOut pOut newStateTy .pub
  pushAbortExpr    : Expr Sig [] [⟨oldStateTy, .lin, .pub⟩] newStateTy .pub
  abort_coherent   : ∀ (v : oldStateTy.denote) (φ : PhiEnv Φ) (st : MachineState),
                       (evalSem (PhiEnv.cons (ty := oldStateTy) (sec := .pub) v φ) .nil st pushState).1 =
                         .ok (evalExpr .nil (.cons (mkEntryVal (ty := oldStateTy) (sec := .pub) .lin v) .nil)
                               pushAbortExpr) st
  adapterWcetSlack : Nat
  slack_sufficient : costDynamicWcet pullPayload + costDynamicWcet pushState ≤ adapterWcetSlack

/-- An upgrade with unchanged types still pays for the two return instructions.
The abort path consumes exactly the linear state it is given. -/
@[expose] def SyntacticMigrationAdapter.identity {Sig : AlgSig}
    {Φ : List (Ty Sig × SecrecyLabel)} {p q : Nat} {state payload : Ty Sig} :
    SyntacticMigrationAdapter Sig Φ p q state state payload payload where
  pullPayload := .ret (Nat.le_refl _) (.phiVar (.here rfl) .nil)
  pushState := .ret (Nat.le_refl _) (.phiVar (.here rfl) .nil)
  pushAbortExpr := .deltaVar (.here (by decide) rfl .nil)
  abort_coherent _ _ _ := rfl
  adapterWcetSlack := 2
  slack_sufficient := Nat.le_refl _

/-- WCET-checked first-order syntactic continuation migration lens ($\mathsf{Resp}_{\text{old}} \multimap_L \mathsf{Resp}_{\text{new}}$):
refuses migration if `costDynamicWcet r.resumeTerm + adapter.adapterWcetSlack > r.continuationBudget`,
and otherwise composes `pullPayload`, `r.resumeTerm`, and `pushState` via `Term.letPhi` and
`weakenPhiTermAt`, preserving slot, generation, budget, DMA flag, and `SkewRig` footprint grade. -/
@[expose] def migrateResumption {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {pIn pOut : Nat} {oldStateTy newStateTy oldPayloadTy newPayloadTy : Ty Sig}
    (adapter : SyntacticMigrationAdapter Sig Φ pIn pOut oldStateTy newStateTy oldPayloadTy newPayloadTy)
    (r : DelimitedResumption Sig Φ pIn pOut oldStateTy oldPayloadTy) :
    Option (DelimitedResumption Sig Φ pIn pOut newStateTy newPayloadTy) :=
  if decide (costDynamicWcet r.resumeTerm + adapter.adapterWcetSlack ≤ r.continuationBudget) then
    let rWeak := weakenPhiTermAt [(oldPayloadTy, .pub)] (newPayloadTy, .pub) r.resumeTerm
    let pushWeak :=
      weakenPhiTermAt [(oldStateTy, .pub)] (oldPayloadTy, .pub)
        (weakenPhiTermAt [(oldStateTy, .pub)] (newPayloadTy, .pub) adapter.pushState)
    some
      { slotIdx            := r.slotIdx
        gen                := r.gen
        ownerBank          := r.ownerBank
        ownerGeneration    := r.ownerGeneration
        continuationBudget := r.continuationBudget
        hasDmaInFlight     := r.hasDmaInFlight
        pReleased          := r.pReleased
        pHeld              := r.pHeld
        resumeTerm         := .letPhi .nil adapter.pullPayload (.letPhi .nil rWeak pushWeak)
        abortState         :=
          evalExpr .nil (.cons (mkEntryVal (ty := oldStateTy) (sec := .pub) .lin r.abortState) .nil)
            adapter.pushAbortExpr }
  else
    none

/-- **Migration Grade, Generation, & WCET Budget Preservation (`migrateResumption_preserves_grade_and_gen`):**
Every admitted `migrateResumption` preserves `resumptionGrade`, `slotIdx`, `gen`, `continuationBudget`,
`hasDmaInFlight`, AND proves `(dynamicCostProfile r'.resumeTerm).wcetSteps ≤ r'.continuationBudget`. -/
theorem migrateResumption_preserves_grade_and_gen
    {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {pIn pOut : Nat} {oldStateTy newStateTy oldPayloadTy newPayloadTy : Ty Sig}
    (adapter : SyntacticMigrationAdapter Sig Φ pIn pOut oldStateTy newStateTy oldPayloadTy newPayloadTy)
    (r : DelimitedResumption Sig Φ pIn pOut oldStateTy oldPayloadTy)
    (r' : DelimitedResumption Sig Φ pIn pOut newStateTy newPayloadTy)
    (hMig : migrateResumption adapter r = some r') :
    resumptionGrade r'.pHeld = resumptionGrade r.pHeld ∧
    r'.slotIdx = r.slotIdx ∧
    r'.gen = r.gen ∧
    r'.ownerBank = r.ownerBank ∧ r'.ownerGeneration = r.ownerGeneration ∧
    r'.hasDmaInFlight = r.hasDmaInFlight ∧
    r'.continuationBudget = r.continuationBudget ∧
    (dynamicCostProfile r'.resumeTerm).wcetSteps ≤ r'.continuationBudget := by
  unfold migrateResumption at hMig
  split at hMig
  · rename_i hSlack
    have hSlackLe : costDynamicWcet r.resumeTerm + adapter.adapterWcetSlack ≤ r.continuationBudget :=
      of_decide_eq_true hSlack
    injection hMig with hEq
    subst hEq
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    simp only [dynamicCostProfile, costDynamicWcet,
      costDynamicWcet_weakenPhiTermAt (newPayloadTy, .pub) [(oldPayloadTy, .pub)] r.resumeTerm,
      costDynamicWcet_weakenPhiTermAt (oldPayloadTy, .pub) [(oldStateTy, .pub)],
      costDynamicWcet_weakenPhiTermAt (newPayloadTy, .pub) [(oldStateTy, .pub)]]
    have hSuf := adapter.slack_sufficient
    omega
  · cases hMig

/-- **Syntactic Migration Semantic & Abort-Coherence Correctness (`migrateResumption_eval_sound`):**
Executing a migrated `DelimitedResumption`'s syntactic `resumeTerm` under `evalSem` composes
`adapter.pullPayload`, `r.resumeTerm`, and `adapter.pushState` sequentially with exact state
threading, AND `r'.abortState` agrees with executing `adapter.pushState` on `r.abortState`. -/
theorem migrateResumption_eval_sound
    {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {pIn pOut : Nat} {oldStateTy newStateTy oldPayloadTy newPayloadTy : Ty Sig}
    (adapter : SyntacticMigrationAdapter Sig Φ pIn pOut oldStateTy newStateTy oldPayloadTy newPayloadTy)
    (r : DelimitedResumption Sig Φ pIn pOut oldStateTy oldPayloadTy)
    (r' : DelimitedResumption Sig Φ pIn pOut newStateTy newPayloadTy)
    (hMig : migrateResumption adapter r = some r')
    (newPay : newPayloadTy.denote) (oldPay : oldPayloadTy.denote)
    (oldStVal : oldStateTy.denote) (newStVal : newStateTy.denote)
    (φ : PhiEnv Φ) (st0 st1 st2 st3 : MachineState) (obs1 obs2 obs3 : StepObs)
    (hPull : evalSem (PhiEnv.cons newPay φ) .nil st0 adapter.pullPayload = (.ok oldPay st1, obs1))
    (hOrig : evalSem (PhiEnv.cons oldPay φ) .nil st1 r.resumeTerm = (.ok oldStVal st2, obs2))
    (hPush : evalSem (PhiEnv.cons oldStVal φ) .nil st2 adapter.pushState = (.ok newStVal st3, obs3)) :
    (evalSem (PhiEnv.cons newPay φ) .nil st0 r'.resumeTerm).1 = .ok newStVal st3 ∧
    (evalSem (PhiEnv.cons r.abortState φ) .nil st0 adapter.pushState).1 = .ok r'.abortState st0 := by
  unfold migrateResumption at hMig
  split at hMig
  · injection hMig with hEq
    subst hEq
    constructor
    · dsimp only [evalSem, splitDeltaEnv]
      rw [hPull]
      dsimp only
      have h1 := evalSem_weakenPhiTermAt (newPayloadTy, .pub) [(oldPayloadTy, .pub)] r.resumeTerm newPay (PhiEnv.cons oldPay φ) .nil st1
      change evalSem (PhiEnv.cons oldPay (PhiEnv.cons newPay φ)) .nil st1 _ = _ at h1
      rw [h1, hOrig]
      dsimp only
      have h2 := evalSem_weakenPhiTermAt (oldPayloadTy, .pub) [(oldStateTy, .pub)]
        (weakenPhiTermAt [(oldStateTy, .pub)] (newPayloadTy, .pub) adapter.pushState)
        oldPay (PhiEnv.cons oldStVal (PhiEnv.cons newPay φ)) .nil st2
      have h3 := evalSem_weakenPhiTermAt (newPayloadTy, .pub) [(oldStateTy, .pub)]
        adapter.pushState newPay (PhiEnv.cons oldStVal φ) .nil st2
      change evalSem (PhiEnv.cons oldStVal (PhiEnv.cons oldPay (PhiEnv.cons newPay φ))) .nil st2 _ = _ at h2
      change evalSem (PhiEnv.cons oldStVal (PhiEnv.cons newPay φ)) .nil st2 _ = _ at h3
      rw [h2, h3, hPush]
    · exact adapter.abort_coherent r.abortState φ st0
  · cases hMig

/-- Two spare steps suffice for an unchanged continuation. The translated code
returns the same value and machine state, including on its separate abort path. -/
theorem migrateResumption_identity {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
    {p q : Nat} {state payload : Ty Sig} (r : DelimitedResumption Sig Φ p q state payload)
    (budget : costDynamicWcet r.resumeTerm + 2 ≤ r.continuationBudget) :
    ∃ next, migrateResumption .identity r = some next ∧
      next.gen = r.gen ∧ next.abortState = r.abortState ∧
      ∀ (v : payload.denote) (φ : PhiEnv Φ) (before after : MachineState)
        (value : state.denote) (obs : StepObs),
        evalSem (PhiEnv.cons v φ) .nil before r.resumeTerm = (.ok value after, obs) →
        (evalSem (PhiEnv.cons v φ) .nil before next.resumeTerm).1 = .ok value after := by
  obtain ⟨next, migrated⟩ : ∃ next, migrateResumption .identity r = some next := by
    unfold migrateResumption
    simp only [SyntacticMigrationAdapter.identity, budget, decide_true, ↓reduceIte]
    exact ⟨_, rfl⟩
  have gen := (migrateResumption_preserves_grade_and_gen _ _ _ migrated).2.2.1
  refine ⟨next, migrated, gen, ?_, ?_⟩
  · unfold migrateResumption at migrated
    split at migrated
    · cases migrated; rfl
    · cases migrated
  · intro v φ before after value obs run
    exact (migrateResumption_eval_sound _ _ _ migrated v v value value φ
      before before after after .empty obs .empty rfl run rfl).1

end Aurora.OS
end
