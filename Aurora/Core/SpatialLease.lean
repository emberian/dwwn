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

/-! ## Split suspension and acknowledgement

The scheduler owns the returned ticket between calls. Its lease and the
register pair must both still be live when the external acknowledgement
arrives. Only the scheduler checks the tag and generation. The intrinsic
fill checks the plug and consumes the exact ticket. -/

@[expose] def ipcTicket (generation : Nat) (latch : Bool) : IpcTicket :=
  ⟨0,generation,latch,0,some (),none,none⟩

@[expose] def ipcCheckedEnv (c : CapVal) (g : BitVec 64) (line : Bool) : PhiEnv CheckedInputs :=
  .cons true (.cons true (ipcEnv c g line))

@[expose] def ipcOpen (slot : IpcSlot) (c : CapVal) (g : BitVec 64) (s : MachineState) : Bool :=
  slotInFlightAt slot.lease g.toNat &&
    (match slot.pending with
    | none => false
    | some r => r.slotIdx == 0 && r.gen == g.toNat) && slot.deferred.isNone &&
    ipcAllow c && decide (s.regs 0 = g ∧ s.regs 1 = 1 ∧ 2 ≤ s.meter)

@[expose] def ipcSuspend (slot : IpcSlot) (c : CapVal) (g : BitVec 64) (latch : Bool)
    (s : MachineState) : Outcome IpcTicket × Obs :=
  if ipcOpen slot c g s then
    evalSem (ipcCheckedEnv c g latch) .nil s (ipcSuspendTerm g.toNat)
  else (.trapped .capFault s,.empty)

@[expose] def ipcResume (slot : IpcSlot) (c : CapVal) (g : BitVec 64) (ticket : IpcTicket)
    (ackGen ackTag : Nat) (irq : Bool) (s : MachineState) : IpcResponse :=
  if ticket.demandTag = 0 ∧ ackTag = ticket.demandTag then
    if ticket.slotIdx = 0 ∧ ticket.gen = g.toNat ∧ ackGen = ticket.gen ∧ ipcOpen slot c g s = true then
      evalSem (ipcCheckedEnv c g irq) (.cons (e := ⟨.coCut .bool .unit,.linExact,.pub⟩) ticket .nil) s (ipcResumeTerm irq)
    else (.ok 0 s,.empty)
  else (.trapped .cutDemandMismatch s,.empty)

theorem ipc_resume_bad_tag (slot : IpcSlot) (c : CapVal) (g : BitVec 64) (ticket : IpcTicket)
    (ack tag : Nat) (irq : Bool) (s : MachineState)
    (bad : ticket.demandTag ≠ 0 ∨ tag ≠ ticket.demandTag) :
    ipcResume slot c g ticket ack tag irq s = (.trapped .cutDemandMismatch s,.empty) := by
  unfold ipcResume
  apply ite_eq_right
  exact fun h => bad.elim (fun n => n h.1) (fun n => n h.2)

theorem ipc_resume_stale (slot : IpcSlot) (c : CapVal) (g : BitVec 64) (latch irq : Bool)
    (n ack : Nat) (s : MachineState)
    (stale : n ≠ g.toNat ∨ ack ≠ n ∨ slot.lease.state = .canceling n ∨ s.regs 1 ≠ 1) :
    ipcResume slot c g (ipcTicket n latch) ack 0 irq s = (.ok 0 s,.empty) := by
  rw [ipcResume,ite_eq_left ⟨rfl,rfl⟩]
  apply ite_eq_right
  rintro ⟨_,gen,accept,active⟩
  simp only [ipcOpen, Bool.and_eq_true, decide_eq_true_eq] at active
  rcases stale with wrong | late | canceled | stopped
  · exact wrong gen
  · exact late accept
  · have h := active.1.1.1.1
    rw [slotInFlightAt,canceled] at h
    cases h
  · exact stopped active.2.2.1

/-- The first invocation ships no data. It moves only the exclusive slot
from queued to parked, without altering the machine or reading either word. -/
theorem ipc_suspend_wp (slot : IpcSlot) (c : CapVal) (g : BitVec 64) (latch : Bool)
    (s : MachineState) (active : ipcOpen slot c g s = true) :
    LocalWP concreteUmemHeapModel (ipcSuspend slot c g latch)
      (fun out os own => out = .ok (ipcTicket g.toNat latch) s ∧ os = .empty ∧
        own = ipcParked g.toNat) s (ipcQueued g.toNat) := by
  intro f z split real
  dsimp only
  simp only [ipcSuspend,active,↓reduceIte]
  refine (compile (ipcSuspendTerm g.toNat)).sound
    ⟨(ipcCheckedEnv c g latch,.nil),s,ipcQueued g.toNat,
      fun out os own => out = .ok (ipcTicket g.toNat latch) s ∧ os = .empty ∧
        own = ipcParked g.toNat⟩ ?_ f z split real
  simp only [ipcSuspendTerm,compile,withSlot,pureResult,holds_append,holds_single]
  refine ⟨rfl,?_⟩
  intro v hv
  cases List.mem_singleton.mp hv
  exact ⟨rfl,rfl,replace_layout (.parkedSlot 0 g.toNat) (.soonSlot 0 g.toNat)
    (.exclLeaf (.rwTwistPage 0)) .hole⟩

/-- The filled Boolean combines two different inputs. Only the latch was
available when the first invocation returned to the scheduler. -/
theorem ipc_resume_term_eval (φ : PhiEnv CheckedInputs) (n : Nat) (latch irq : Bool)
    (s : MachineState) :
    evalSem φ (.cons (e := ⟨.coCut .bool .unit,.linExact,.pub⟩) (ipcTicket n latch) .nil) s (ipcResumeTerm irq) =
      evalSem (.cons (ty := .bool) (sec := .pub) (latch || irq) φ) .nil s ipcLive := by
  let run := evalSem (.cons (ty := .bool) (sec := .pub) (latch || irq) φ)
    (.cons (e := ⟨.coCut .bool .unit,.zero,.pub⟩) () .nil) s (frameTerm IpcDemand ipcLive)
  have eq : evalSem φ (.cons (e := ⟨.coCut .bool .unit,.linExact,.pub⟩) (ipcTicket n latch) .nil) s (ipcResumeTerm irq) =
      (run.1,StepObs.empty.append run.2) := by cases latch <;> rfl
  have unit (os : Obs) : StepObs.empty.append os = os := by
    simp only [StepObs.empty,Prelude.StepObs.append,Prelude.StepObs.empty,
      List.nil_append,Nat.zero_add,Bool.false_or]
  rw [eq,unit]
  exact eval_frameTerm IpcDemand _ (.cons (e := ⟨.coCut .bool .unit,.zero,.pub⟩) () .nil) s ipcLive

/-- The second invocation starts from the parked resource, on any machine
that still realizes it. After fill the compiled live continuation gets the
DMA token. Its state and observations agree with the synchronous fast path. -/
theorem ipc_resume_wp (slot : IpcSlot) (c : CapVal) (g : BitVec 64) (latch irq : Bool)
    (s : MachineState) (active : ipcOpen slot c g s = true) :
    LocalWP concreteUmemHeapModel
      (ipcResume slot c g (ipcTicket g.toNat latch) g.toNat 0 irq)
      (fun out os own => (out,os) = ipcRun c g (latch || irq) s ∧ own = ipcOwn g.toNat)
      s (ipcParked g.toNat) := by
  intro f z split real
  dsimp only
  erw [ipcResume,ite_eq_left ⟨rfl,rfl⟩,ite_eq_left ⟨rfl,rfl,rfl,active⟩,ipc_resume_term_eval]
  simp only [ipcOpen,ipcAllow,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at active
  obtain ⟨⟨_,bank,rights⟩,hg,hs,hm⟩ := active
  obtain ⟨mid,merged,real',_⟩ := slot_evolves (w := ipcParked g.toNat) (i := 0)
    (g := g.toNat) s false rfl f z split real
  unfold ipcParked at merged
  rw [replace_layout] at merged
  let Q : Post (BitVec 64) := fun out os own =>
    (out,os) = ipcRun c g (latch || irq) s ∧ own = ipcOwn g.toNat
  have ok := live_ok s hm c g (latch || irq) irq Q (by
    unfold Q
    rw [hg]
    have hr := ipc_queued_realized s _ (congrArg BitVec.toNat hg) hs
    cases (latch || irq) with
    | true => exact ⟨(ipc_interrupt c g s hg hs hm bank rights (ipc_queued_split _) hr).1.symm,rfl⟩
    | false => exact ⟨(ipc_success c g s hg hs hm bank rights (ipc_queued_split _) hr).1.symm,rfl⟩)
  rw [hg] at ok
  exact (compile ipcLive).sound
    ⟨(.cons (latch || irq) (ipcCheckedEnv c g irq),.nil),s,ipcOwn g.toNat,Q⟩
    ok f mid merged real'

/-- An open DMA lease survives suspension. The second transaction can
receive either IRQ value after the first has returned. Its exact response
enters escrow, and only the matching fence releases the buffer. -/
theorem ipc_split_protocol (c : CapVal) (g : BitVec 64) (latch : Bool) (s : MachineState)
    (hg : s.regs 0 = g) (hs : s.regs 1 = 1) (hm : 2 ≤ s.meter)
    (bank : c.bankId = 0) (rights : u8And c.rightsBits 3 = 3)
    (sc : SchedCtx) (bankGeneration last : Nat) :
    let r := ipcResumption g.toNat bankGeneration s.meter
    let slot := r.liveSlot sc last
    let parked := ipcSuspend slot c g latch s
    let idle : GenLeaseSlot := ⟨true,.idle (g.toNat+1)⟩
    slot.lease.state = .inFlight g.toNat ∧ slot.lease.acquire = none ∧
    parked = (.ok (ipcTicket g.toNat latch) s,.empty) ∧
    (∃ z, viewOp (ipcParked g.toNat) ipcFrame = some z ∧ concreteUmemHeapModel.realizes s z) ∧
    ∀ ticket t, parked.1 = .ok ticket t → ∀ irq,
      let response := ipcResume slot c g ticket g.toNat 0 irq t
      let d := draining slot response
      ipcResume slot c g ticket (g.toNat+1) 0 irq t = (.ok 0 t,.empty) ∧
      ipcResume slot c g ticket g.toNat 1 irq t = (.trapped .cutDemandMismatch t,.empty) ∧
      response = ipcRun c g (latch || irq) s ∧
      slot.finish g.toNat response = .cancelingDrain d ∧ d.lease.state = .canceling g.toNat ∧
      ipcResume d c g ticket g.toNat 0 false (resultState response.1) =
        (.ok 0 (resultState response.1),.empty) ∧
      reapSoonSlotDrain d g.toNat =
        .finished { d with lease := idle, pending := none, deferred := none } ipcBuffers response := by
  intro r slot parked idle
  have active : ipcOpen slot c g s = true := by
    change ((g.toNat == g.toNat) && (true && (g.toNat == g.toNat)) && true &&
      ipcAllow c && decide (s.regs 0 = g ∧ s.regs 1 = 1 ∧ 2 ≤ s.meter)) = true
    have allow : ipcAllow c = true := by
      rw [ipcAllow,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
      exact ⟨bank,rights⟩
    simp only [beq_self_eq_true,allow,decide_eq_true (show s.regs 0 = g ∧ s.regs 1 = 1 ∧ 2 ≤ s.meter
      from ⟨hg,hs,hm⟩),Bool.true_and]
  obtain ⟨u,z,merge,real,_,out,trace,rfl⟩ := ipc_suspend_wp slot c g latch s active
    ipcFrame _ (ipc_queued_split _) (ipc_queued_realized s _ (congrArg BitVec.toNat hg) hs)
  change parked.1 = .ok (ipcTicket g.toNat latch) s at out
  change concreteUmemHeapModel.realizes (resultState parked.1) z at real
  rw [out] at real
  refine ⟨rfl,rfl,Prod.ext out trace,⟨z,merge,real⟩,?_⟩
  intro ticket t returned irq
  rw [out] at returned
  cases returned
  intro response d
  obtain ⟨_,_,_,_,_,same,_⟩ := ipc_resume_wp slot c g latch irq s active ipcFrame z merge real
  change response = ipcRun c g (latch || irq) s at same
  obtain ⟨_,finish,_,state,_,_,_,_,_,_,_,_,reap,_⟩ :=
    ipc_drain_protocol c g (latch || irq) s hg hs hm bank rights sc bankGeneration last
  have drainingState : d.lease.state = .canceling g.toNat := by
    unfold d
    rw [same]
    exact state
  refine ⟨ipc_resume_stale _ _ _ _ _ _ _ _ (.inr (.inl (Nat.succ_ne_self _))),
    ipc_resume_bad_tag _ _ _ _ _ _ _ _ (.inr (by decide : (1 : Nat) ≠ 0)),same,?_,drainingState,
    ipc_resume_stale _ _ _ _ _ _ _ _ (.inr (.inr (.inl drainingState))),?_⟩
  · unfold d
    rw [same]
    exact finish
  · unfold d
    rw [same]
    exact reap

/-- Exercise both arrivals from the same suspended snapshot. Each branch
checks replay against its own draining slot and the hardware fence. -/
@[expose] def splitIpcCheck : Bool :=
  let c : CapVal := ⟨0,0,3,0,0⟩
  let slot := (ipcResumption 0 0 2).liveSlot ⟨2,10,1,[⟨2,0⟩],0⟩ 0
  match ipcSuspend slot c 0 false ipcInitial with
  | (.ok ticket st,obs) =>
    let attempt := ipcResume slot c 0 ticket
    let rejects := match attempt 1 0 false st, attempt 0 1 false st,
        ipcResume slot c 0 { ticket with demandTag := 1 } 0 1 false st with
      | (.ok code t,os),(.trapped .cutDemandMismatch _,bad),(.trapped .cutDemandMismatch _,bad') =>
        code == 0 && t.meter == 2 && decide (os = .empty ∧ bad = .empty ∧ bad' = .empty)
      | _,_,_ => false
    let run := fun irq =>
      let resp := attempt 0 0 irq st
      match resp, slot.finish 0 resp with
      | (.ok code t,trace),.cancelingDrain d =>
        let post := if irq then code == 2 && t.mem 0 8 == 50 && t.meter == 1 && decide (trace = ipcReadObs)
          else code == 1 && t.mem 0 8 == 42 && t.meter == 0 && decide (trace = ipcCopyObs)
        match ipcResume d c 0 ticket 0 0 false t, reapSoonSlotDrain d 1, reapSoonSlotDrain d 0 with
        | (.ok again u,os),.staleGeneration,.finished next _ _ =>
          post && again == 0 && decide (os = .empty) && u.meter == t.meter &&
            decide (d.lease.state = .canceling 0 ∧ next.lease.state = .idle 1)
        | _,_,_ => false
      | _,_ => false
    decide (obs = .empty) && st.meter == 2 && rejects && run false && run true
  | _ => false

end Aurora.Core.Spatial
