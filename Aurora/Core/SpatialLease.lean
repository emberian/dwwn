module

public import Aurora.Core.SpatialVCGen
public import Aurora.Core.ScopedFoldEngine
public import Aurora.OS.Kernel.SoonSlot

/-!
The checked operation as a kernel resumption. Finishing hands the actual
outcome and observation to the kernel. Even a successful DMA copy leaves
the buffers in escrow until a hardware acknowledgement for this generation.
-/
public section
namespace Aurora.Core.Spatial
open Syntax Umem Aurora.OS

abbrev Captures : List (Ty stdAlgSig × SecrecyLabel) := [(.word 64,.pub),(.bool,.pub)]
abbrev IpcSlot := SoonSlotCell stdAlgSig Captures 0 0 IpcResult .cap
abbrev IpcResponse := Outcome (BitVec 64) × Obs

/-- Reaping returns the data cells to the allocator. The old generation
token is not a part of the released footprint. -/
@[expose] def ipcBuffers := layout .hole (.exclLeaf (.rwTwistPage 0)) .hole
@[expose] def dmaToken (g : Nat) := layout (.exclLeaf (.inFlightLease 0 g)) .hole .hole

theorem ipc_buffer_split (g : Nat) : viewOp (dmaToken g) ipcBuffers = some (ipcOwn g) := by
  unfold dmaToken ipcBuffers ipcOwn layout node
  apply viewOp_capNode_of_slots
  intro i
  split
  · apply viewOp_capNode_of_slots
    intro j
    split <;> rfl
  · split
    · apply viewOp_capNode_of_slots
      intro j
      split
      · apply viewOp_capNode_of_slots
        intro k
        split
        · rfl
        · split <;> rfl
      · rfl
    · rfl

@[expose] def ipcResumption (g bankGeneration budget : Nat) :
    DelimitedResumption stdAlgSig Captures 0 0 IpcResult .cap :=
  { slotIdx := 0, gen := g, ownerBank := 0, ownerGeneration := bankGeneration
    continuationBudget := budget, hasDmaInFlight := true
    pReleased := .hole, pHeld := ipcBuffers
    resumeTerm := interruptibleIpcTransferTerm g, abortState := 2#64 }

@[expose] def draining (slot : IpcSlot) (response : IpcResponse) : IpcSlot :=
  { slot with lease := leaseAt (resultState response.1) 0 true, deferred := some response }

/-- No allocator can hold even a read-only view of the receiver while
the parked continuation owns it. This includes subword aliases. -/
theorem reuse_before_reap_refuted {f z : UmemView} {a : BitVec 64} {width : ByteWidth}
    (same : a.toNat / 8 = 1) (alias : CanRead f 0 a width)
    (split : viewOp ipcBuffers f = some z) : False := by
  have conflict := (exclusive_focus (p := wordPath 0 8) (k := .rwTwistPage 0) split rfl).1
  have e : wordPath 0 a = wordPath 0 8 := by unfold wordPath; rw [same]; rfl
  unfold CanRead CanWrite at alias
  rw [e,conflict] at alias
  rcases alias.2 with ⟨_,h | ⟨_,h⟩⟩ | ⟨_,_,_,h⟩ <;> cases h

/-- Mutating away the deferred response defeats even the correct fence.
No invocation of the kernel reap can produce a released view. -/
theorem missing_close_receipt_refuted (slot : IpcSlot) (fence : Nat) :
    reapSoonSlotDrain {slot with deferred := none} fence = .staleGeneration := by
  unfold reapSoonSlotDrain
  dsimp only
  cases slot.lease.reap fence <;> cases slot.pending <;> rfl

theorem ipc_no_stale_fence (slot : IpcSlot) (fence : Nat)
    (stale : fence ≠ slot.lease.curGen) :
    reapSoonSlotDrain slot fence = .staleGeneration := by
  unfold reapSoonSlotDrain
  cases h : slot.lease.reap fence with
  | none => rfl
  | some lease =>
    exact absurd (genLeaseSlot_reap_advances_gen_strictly _ _ _ h).1 stale

/-- The physical status produced by the term, the logical cancellation
and the kernel's draining slot all name the same generation. -/
theorem ipc_finish_and_reap (g bankGeneration budget last : Nat) (sc : SchedCtx)
    (response : IpcResponse)
    (status : leaseAt (resultState response.1) 0 true = ⟨true,.canceling g⟩) :
    let r := ipcResumption g bankGeneration budget
    let slot := r.liveSlot sc last
    let d := draining slot response
    let idle : GenLeaseSlot := ⟨true,.idle (g+1)⟩
    slot.finish g response = .cancelingDrain d ∧
    slot.lease.cancel g = some d.lease ∧
    d.lease.state = .canceling g ∧ d.lease.acquire = none ∧ d.lease.isReleased = false ∧
    d.pending = some r ∧ r.pHeld = ipcBuffers ∧
    d.lease.reap g = some idle ∧ d.lease.curGen < idle.curGen ∧
    reapSoonSlotDrain d g =
      .finished { d with lease := idle, pending := none, deferred := none } ipcBuffers response ∧
    idle.acquire = some (⟨true,.inFlight (g+1)⟩,g+1) ∧
    (GenLeaseSlot.mk true (.inFlight (g+1))).complete g = none := by
  intro r slot d idle
  have hd : d = { slot with lease := ⟨true,.canceling g⟩, deferred := some response } := by
    unfold d draining
    rw [status]
  rw [hd]
  have diff : (g == g+1) = false := by simp
  simp only [slot,r,idle,DelimitedResumption.liveSlot,ipcResumption,SoonSlotCell.finish,
    GenLeaseSlot.cancel, GenLeaseSlot.reap, GenLeaseSlot.acquire, GenLeaseSlot.complete,
    GenLeaseSlot.curGen,GenLeaseSlot.isReleased,reapSoonSlotDrain,
    beq_self_eq_true,bne_self_eq_false,Option.isSome_none,Bool.or_false,Bool.true_or,
    Bool.false_eq_true,↓reduceIte,diff,Nat.lt_succ_self,and_self]


/-- Delivery and interruption are runs of the same typed continuation.
The continuation retained by the draining kernel slot excludes an
allocator alias, even one with a different width. -/
theorem ipc_drain_protocol (c : CapVal) (g : BitVec 64) (irq : Bool) (s : MachineState)
    (hg : s.regs 0 = g) (hs : s.regs 1 = 1) (hm : 2 ≤ s.meter)
    (bank : c.bankId = 0) (rights : u8And c.rightsBits 3 = 3)
    (sc : SchedCtx) (bankGeneration last : Nat) :
    let r := ipcResumption g.toNat bankGeneration s.meter
    let slot := r.liveSlot sc last
    let response := evalSem (ipcEnv c g irq) .nil s r.resumeTerm
    let d := draining slot response
    let idle : GenLeaseSlot := ⟨true,.idle (g.toNat+1)⟩
    (∃ z, viewOp (ipcOwn g.toNat) ipcFrame = some z ∧
      concreteUmemHeapModel.realizes (resultState response.1) z) ∧
    slot.finish g.toNat response = .cancelingDrain d ∧
    slot.lease.cancel g.toNat = some d.lease ∧ d.lease.state = .canceling g.toNat ∧
    d.lease.acquire = none ∧ d.lease.isReleased = false ∧ d.pending = some r ∧
    viewOp (dmaToken g.toNat) r.pHeld = some (ipcOwn g.toNat) ∧
    (∀ f z, viewOp r.pHeld f = some z → ∀ (a : BitVec 64) width, a.toNat / 8 = 1 → ¬ CanRead f 0 a width) ∧
    reapSoonSlotDrain {d with deferred := none} g.toNat = .staleGeneration ∧
    d.lease.reap g.toNat = some idle ∧ d.lease.curGen < idle.curGen ∧
    reapSoonSlotDrain d g.toNat =
      .finished { d with lease := idle, pending := none, deferred := none } ipcBuffers response ∧
    idle.acquire = some (⟨true,.inFlight (g.toNat+1)⟩,g.toNat+1) ∧
    (GenLeaseSlot.mk true (.inFlight (g.toNat+1))).complete g.toNat = none := by
  intro r slot response d idle
  have hr := ipc_queued_realized s _ (congrArg BitVec.toNat hg) hs
  constructor
  · cases irq with
    | false => exact (ipc_success c g s hg hs hm bank rights (ipc_queued_split _) hr).2.2.2.2
    | true => exact (ipc_interrupt c g s hg hs hm bank rights (ipc_queued_split _) hr).2.2.2.2
  have status : leaseAt (resultState response.1) 0 true = ⟨true,.canceling g.toNat⟩ := by
    cases irq with
    | false => exact ipc_success_lease c g s hg hs hm bank rights
    | true => exact ipc_interrupt_lease c g s hg hs hm bank rights
  obtain ⟨hf,hc,hd,ha,hr,hp,_,he,hlt,hk,hac,hst⟩ :=
    ipc_finish_and_reap g.toNat bankGeneration s.meter last sc response status
  exact ⟨hf,hc,hd,ha,hr,hp,ipc_buffer_split _,
    fun _ _ split _ _ same alias => reuse_before_reap_refuted same alias split,
    missing_close_receipt_refuted d _,he,hlt,hk,hac,hst⟩

/-- A reachable interruption with distinct payload and receiver values.
A stale fence, an omitted receipt, and an overlapping allocator reservation
all fail before the matching hardware acknowledgement. -/
theorem ipc_interrupted_close :
    let r := ipcResumption 0 0 2
    let slot := r.liveSlot ⟨2,10,1,[⟨2,0⟩],0⟩ 0
    let response := ipcRun ⟨0,0,3,0,0⟩ 0 true ipcInitial
    let d := draining slot response
    slot.finish 0 response = .cancelingDrain d ∧
    reapSoonSlotDrain d 1 = .staleGeneration ∧
    reapSoonSlotDrain {d with deferred := none} 0 = .staleGeneration ∧
    viewOp ipcBuffers ipcBuffers = none ∧
    reapSoonSlotDrain d 0 =
      .finished { d with lease := ⟨true,.idle 1⟩, pending := none, deferred := none }
        ipcBuffers response := by
  intro r slot response d
  obtain ⟨_,finish,_,state,_,_,_,_,deny,missing,_,_,closed,_⟩ :=
    ipc_drain_protocol ⟨0,0,3,0,0⟩ 0 true ipcInitial rfl rfl (by decide) rfl rfl
      ⟨2,10,1,[⟨2,0⟩],0⟩ 0 0
  refine ⟨finish, ipc_no_stale_fence d 1 ?_, missing, ?_, closed⟩
  · change d.lease.state = .canceling 0 at state
    unfold GenLeaseSlot.curGen
    rw [state]
    decide
  · cases e : viewOp ipcBuffers ipcBuffers with
    | none => rfl
    | some z =>
      exact absurd (⟨rfl,.inl ⟨by decide,.inl rfl⟩⟩ : CanRead ipcBuffers 0 8 .b1)
        (deny ipcBuffers z e 8 .b1 rfl)


open Aurora.Meta.HigherOrderNbe Aurora.Meta.ContextualDeLaM ScopedFoldEngine

/-- The spatial contract survives copying the open program into a larger
persistent world, adding a zero-demand resource tail, and adding an
independent physical caller frame. Only space zero can appear in its trace. -/
theorem ipc_contextual {Ψ : IntCtx stdAlgSig} (ρ : PhiRen IpcInputs Ψ)
    (Γ : LinCtx stdAlgSig) (φ : PhiEnv Ψ) (δ : DeltaEnv (zeroizeCtx Γ))
    (c : CapVal) (g : BitVec 64) (irq : Bool) (s : MachineState)
    {w f z : UmemView} (env : ρ.pull φ = ipcEnv c g irq)
    (hp : ipcAllow c = true ∧ s.regs 0 = g ∧ s.regs 1 = 1 →
      w = ipcQueued g.toNat ∧ 2 ≤ s.meter)
    (split : viewOp w f = some z) (hr : concreteUmemHeapModel.realizes s z) :
    let run := evalSem φ δ s (frameTerm Γ (walk copy ρ (interruptibleIpcTransferTerm g.toNat)))
    IpcSpec c g irq s run.1 run.2 ∧
      concreteUmemHeapModel.intact f s (resultState run.1) ∧
      (∃ z', viewOp (ipcResultOwn c g s w) f = some z' ∧
        concreteUmemHeapModel.realizes (resultState run.1) z') ∧
      ∀ ev ∈ run.2.memAccesses, ev.space = 0 := by
  have eq := frameRenameSim Γ ρ φ δ s (interruptibleIpcTransferTerm g.toNat)
  rw [env] at eq
  intro run
  have same : run = ipcRun c g irq s := eq
  rw [same]
  obtain ⟨post,frame,realized⟩ := ipc_frame c g irq s hp split hr
  refine ⟨post,frame,realized,?_⟩
  intro ev h
  have cov := (ifcEffectSummary_sound (interruptibleIpcTransferTerm g.toNat)).2 (ipcEnv c g irq) .nil s ev h
  change ev.space ∈ [0,0] at cov
  simpa only [List.mem_cons,List.not_mem_nil,or_false,or_self] using cov

end Aurora.Core.Spatial
