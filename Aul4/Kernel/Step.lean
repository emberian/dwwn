module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aul4.Kernel.IpcInvariant
public import Aul4.Kernel.CdtInvariant
public import Aul4.Kernel.SmpAndIommu
public import Aul4.Translation.MultiArchMmu
public import Aul4.Translation.Sv39ArchAndFixtures

public section
namespace Aul4

/-- Trap metadata is supplied by the HS entry stub. The original instruction
can differ from the transformed instruction in htinst. -/
structure VmTrap where
  htval : UInt64
  htinst : UInt64
  vsepc : UInt64
  scause : UInt64
  instruction : UInt32 := 0
  a7 : UInt64 := 0
  a6 : UInt64 := 0

@[expose] def VmTrap.words (t : VmTrap) : List UInt64 :=
  [t.htval, t.htinst, t.vsepc, t.scause]

/-- VS and FPU are lazy resident banks. The active translation CSRs are
distinct from the guest roots retained in the kernel for subsequent walks. -/
structure ExecutionContext where
  inVS : Bool := false
  guestRoots : Option (UInt64 × UInt64) := none
  guest : ThreadId := 0
  vmm : ThreadId := 0
  faultCap : EndpointCap := ⟨0,0,false⟩
  virtioPage : Nat := 0x10000
  vmmSatp : UInt64 := 0
  satp : UInt64 := 0
  hgatp : UInt64 := 0
  vs : HwBankState (Fin 16 → UInt64) := ⟨.vcpu, none, fun _ => 0, fun _ _ => 0, 0⟩
  fp : HwBankState (Fin 32 → UInt64) := ⟨.fpu, none, fun _ => 0, fun _ _ => 0, 0⟩
  messageRegs : ThreadId → List UInt64 := fun _ => []

@[expose] def ExecutionContext.deliver (c : ExecutionContext) (exit : Bool)
    (receiver : ThreadId) (msg : List UInt64) : ExecutionContext :=
  { c with
    messageRegs := fun t => if t = receiver then msg.take maxFastpathRegs else c.messageRegs t
    guestRoots := if exit then some (c.satp, c.hgatp) else c.guestRoots
    inVS := if exit then false else c.inVS
    hgatp := if exit then 0 else c.hgatp
    satp := if exit then c.vmmSatp else c.satp }

@[expose] def ExecutionContext.resume (c : ExecutionContext) (target : ThreadId) : ExecutionContext :=
  match c.guestRoots with
  | none => c
  | some (satp,hgatp) =>
    if target = c.guest then { c with inVS := true, satp, hgatp, guestRoots := none }
    else c

/-- One kernel instance, with one endpoint, one bound notification object,
one donor stack and one untyped root. Translation uses the resident roots and
memory. A syscall cannot supply a replacement capability table or schedule. -/
structure Aul4KernelState where
  ipc : IpcKernel
  endpoint : EndpointObj
  ntfn : NotificationObj
  untyped : UntypedCap
  caps : CapTable
  vsRoot : Nat
  gRoot : Nat
  mem : PhysMem
  now : Nat
  features : KernelFeatures := ⟨true,true,true,false,false⟩
  arch : NestedMmu := .riscv
  context : ExecutionContext := {}
  platform : PlatformState := {}
  reclaimed : Bool := false
  armDescriptor : Option Nat := none
  armNeedsFlush : Bool := false

inductive Aul4SysAction where
  | callFastpath (cap : EndpointCap) (sender : ThreadId) (msg : List UInt64) (now replyId : Nat)
  | replyConsume (server : ThreadId) (cap : ReplyCap) (msg : List UInt64)
  | notifySig (badge : BitVec 64)
  | notifyWait (caller : ThreadId)
  | retypeUntyped (parent child size : Nat) (asUntyped : Bool)
  | revokeUntyped
  | mapWalk (address : Nat) (access : PageAccess) (hart : Nat := 0)
  | platform (action : PlatformAction)
  | vmExit (trap : VmTrap) (now replyId : Nat)
  | armPte (edit : ArmEdit)
  | useFpu

/-- A refused syscall has no successor. A translation fault is an observable
walk result and does not implicitly change the address space. -/
inductive Aul4Event where
  | call (receiver : ThreadId) (badge : BitVec 64) (msg : List UInt64) (cap : ReplyCap) (cost : Nat)
  | reply (caller : ThreadId) (msg : List UInt64)
  | notification (delivered : Option (ThreadId × BitVec 64))
  | retyped (child : Nat)
  | revoked
  | platform (event : PlatformEvent)
  | pteEdited
  | fpuReady (owner : ThreadId)
  | walk (result : Option (Nat × PageTranslation))

@[expose] def NotificationObj.atEndpoint (n : NotificationObj) (ep : EndpointObj) : NotificationObj :=
  { n with boundBlocked := n.boundTcb.any (fun t => ep.queue.recvWaiters.contains t) }

/-- A signal delivered to a bound endpoint receiver also cancels its receive.
A sleeping notification waiter is already absent from the endpoint queue. -/
@[expose] def EndpointObj.cancelReceive (ep : EndpointObj)
    (wake : Option (ThreadId × BitVec 64)) : EndpointObj :=
  match ep.queue, wake with
  | .recvQueue ws, some (t, _) =>
    { ep with queue := .ofRecvWaiters (ws.filter fun w => w != t) }
  | _, _ => ep

@[expose] def EndpointQueueState.waiters (q : EndpointQueueState) :=
  q.sendWaiters ++ q.recvWaiters

/-- A donor waits on a reply. A thread can have at most one blocked reason. -/
@[expose] def Aul4KernelState.sleepers (s : Aul4KernelState) : List ThreadId :=
  s.ipc.mcs.sc.donors ++ s.endpoint.queue.waiters ++ s.ntfn.waitQueue

/-- The donation chain runs on hart zero. Reject a receiver already
running or queued on any hart. -/
@[expose] def Aul4KernelState.transfer (s : Aul4KernelState) (target : ThreadId) : Option SmpState :=
  if s.features.smp then s.platform.smp.handoff s.ipc.mcs.sc.owner target
  else some s.platform.smp

@[expose] def Aul4KernelState.toReceiver (s : Aul4KernelState) : Option SmpState :=
  s.endpoint.queue.recvWaiters.head?.bind s.transfer

@[expose] def Aul4KernelState.acceptsPlatform (s : Aul4KernelState) : PlatformAction → Bool
  | .enqueue _ t => !(s.sleepers.contains t)
  | _ => true

/-- No action grants a new mapping over the reclaimed frames. Retyping
does not restore stale translations. Mask PTE reads as well as data. -/
@[expose] def Aul4KernelState.visible (s : Aul4KernelState) (base size : Nat) : Bool :=
  !s.reclaimed || decide (base + size ≤ s.untyped.baseAddr ∨ s.untyped.limitAddr ≤ base)

@[expose] def Aul4KernelState.translate (s : Aul4KernelState) (va : Nat) (access : PageAccess) :
    Option (Nat × PageTranslation) :=
  let mem := fun a => if s.visible a 8 then s.mem a else 0
  (walkTwoStage { s.arch.vsSpec with access } s.arch.gSpec s.vsRoot s.gRoot mem va).filter
    (fun hit => s.visible hit.2.physPageBase 4096)

/-- One authorized Arm descriptor. Break before publishing, and consume
the shootdown on TLBI completion. The caller cannot reset the pending bit. -/
@[expose] def Aul4KernelState.editDescriptor (s : Aul4KernelState) (op : ArmEdit) :
    Option (PhysMem × Bool × Bool) := do
  let addr ← s.armDescriptor
  guard (s.arch == .arm && addr % 8 == 0 && s.visible addr 8 &&
         (s.platform.iommu.owner (addr / 4096)).isNone)
  let done := match op with
    | .tlbiComplete => true
    | .invalidate | .install _ => false
  guard (!s.features.smp || (if done then s.platform.smp.canRecycle else !s.platform.smp.pending))
  let (mem,pending) ← armEditPte s.mem addr s.armNeedsFlush op
  return (mem,pending,if done then false else s.platform.smp.pending)

/-- A trapped guest sends only to its configured VMM. The scheduler and
capability guards are common to the reference and optimized paths. -/
@[expose] def Aul4KernelState.admits (s : Aul4KernelState) (exit : Bool)
    (caller : ThreadId) (now : Nat) : Bool :=
  (s.toReceiver.isSome && s.features.mcs && (if exit then
    s.features.hyp && s.context.inVS && s.context.vs.residentOwner == some caller &&
    s.endpoint.queue.recvWaiters.head? == some s.context.vmm
  else !s.context.inVS)) && decide (s.now ≤ now ∧ caller ∉ s.sleepers)

@[expose] def finishRendezvous (s : Aul4KernelState) (exit : Bool) (now : Nat)
    (out : IpcFastpathOutcome) : Aul4KernelState × Aul4Event :=
  ({ s with ipc := out.nextKernel, endpoint := out.nextEndpoint,
            ntfn := s.ntfn.atEndpoint out.nextEndpoint, now,
            platform := { s.platform with smp := s.toReceiver.getD s.platform.smp },
            context := s.context.deliver exit out.receiver out.deliveredMsg },
   .call out.receiver out.deliveredBadge out.deliveredMsg out.replyCap out.cyclesCharged)

@[expose] def slowCall (s : Aul4KernelState) (exit : Bool) (cap : EndpointCap)
    (caller : ThreadId) (msg : List UInt64) (now id : Nat) :
    Option (Aul4KernelState × Aul4Event) :=
  if s.admits exit caller now then
    (ipcSlowRendezvous s.ipc s.endpoint cap caller msg now id).map (finishRendezvous s exit now)
  else none

@[expose] def Aul4KernelState.walkEnabled (s : Aul4KernelState) (hart : Nat) : Bool :=
  if s.features.smp then s.platform.smp.canWalk hart else hart == 0

@[expose] def stepAul4Kernel (s : Aul4KernelState) :
    Aul4SysAction → Option (Aul4KernelState × Aul4Event)
  | .callFastpath cap caller msg now id => slowCall s false cap caller msg now id
  | .vmExit t now id => slowCall s true s.context.faultCap s.context.guest t.words now id
  | .armPte op =>
    match s.editDescriptor op with
    | none => none
    | some (mem,armNeedsFlush,pending) =>
      some ({ s with mem, armNeedsFlush, platform :=
        { s.platform with smp := { s.platform.smp with pending } } }, .pteEdited)
  | .useFpu =>
    if s.features.fpu then
      let owner := s.ipc.mcs.sc.owner
      some ({ s with context := { s.context with fp := switchHwBankOwner s.context.fp owner true } },
        .fpuReady owner)
    else none
  | .replyConsume server cap msg =>
    if s.features.mcs ∧ cap.callee = server ∧ server ∉ s.sleepers ∧ (s.transfer cap.caller).isSome then
      match replyIpc s.ipc cap msg with
      | none => none
      | some (ipc, target, words) => some ({ s with ipc, context := s.context.resume target, platform :=
        { s.platform with smp := (s.transfer cap.caller).getD s.platform.smp } }, .reply target words)
    else none
  | .notifySig b =>
    let r := notifySignal (s.ntfn.atEndpoint s.endpoint) b
    let ep := s.endpoint.cancelReceive r.awakened
    some ({ s with endpoint := ep, ntfn := r.next.atEndpoint ep }, .notification r.awakened)
  | .notifyWait t =>
    if t ∉ s.sleepers ∧ (s.features.smp = false ∨ s.platform.smp.occupied t = false) then
      let r := notifyWait s.ntfn t
      some ({ s with ntfn := r.next.atEndpoint s.endpoint }, .notification r.awakened)
    else none
  | .retypeUntyped parent child size sub =>
    match retypeInTable s.caps s.untyped parent child size sub with
    | some (u, table) => some ({ s with untyped := u, caps := table }, .retyped child)
    | none => none
  | .revokeUntyped =>
    match platformRevoke s.features s.platform with
    | none => none
    | some platform =>
      let (u, table) := revokeUntyped s.untyped s.caps
      some ({ s with untyped := u, caps := table, platform, reclaimed := true }, .revoked)
  | .platform action =>
    if s.acceptsPlatform action then
      match stepPlatform s.features s.platform s.mem action with
      | none => none
      | some (platform, mem, e) => some ({ s with platform, mem }, .platform e)
    else none
  | .mapWalk va access hart =>
    if s.walkEnabled hart then
      let result := s.translate va access
      let platform := if s.features.smp then s.platform.rememberHartWalk hart va result else s.platform
      some ({ s with platform }, .walk result)
    else none

/-- Reclamation of the untyped root uses the same global gate as the IPI
and lease protocols. There is no successful bypass via the syscall. -/
theorem reclaim_iff (s : Aul4KernelState) :
    (stepAul4Kernel s .revokeUntyped).isSome = true ↔
      (s.features.smp = true → s.platform.smp.pending = true ∧
        ∀ h, (s.platform.smp.hart h).current = none ∨
          (s.platform.smp.hart h).seen = s.platform.smp.generation) ∧
      (s.features.iommu = true → ∀ i, (s.platform.iommu.port i).lease.isReleased = true) := by
  rw [← platformRevoke_iff, stepAul4Kernel]
  cases platformRevoke s.features s.platform <;> rfl

/-- Even a fresh cache miss cannot repopulate an old mapping to a frame
intersecting the reclaimed extent. -/
theorem no_stale_refill (s : Aul4KernelState) (va : Nat) (access : PageAccess)
    (pa : Nat) (pt : PageTranslation) (retired : s.reclaimed = true)
    (hit : s.translate va access = some (pa,pt)) :
    pt.physPageBase + 4096 ≤ s.untyped.baseAddr ∨ s.untyped.limitAddr ≤ pt.physPageBase := by
  unfold Aul4KernelState.translate at hit
  have ok : s.visible pt.physPageBase 4096 = true := (Option.filter_eq_some_iff.mp hit).2
  simpa [Aul4KernelState.visible, retired] using ok

structure Aul4KernelInvariant (s : Aul4KernelState) : Prop where
  ipc : IpcInvariant s.ipc
  queue : s.endpoint.queue.WellFormed
  unique : s.sleepers.Nodup
  bound : s.ntfn.boundBlocked = (s.ntfn.atEndpoint s.endpoint).boundBlocked
  cdt : CdtInvariant s.untyped s.caps
  vs : s.arch.vsSpec.rootFits s.vsRoot = true
  g : s.arch.gSpec.rootFits s.gRoot = true
  separated : s.platform.smp.separated

private theorem transfer_separated {s : Aul4KernelState} (h : Aul4KernelInvariant s)
    (t : ThreadId) : ((s.transfer t).getD s.platform.smp).separated := by
  unfold Aul4KernelState.transfer
  split
  · cases eq : s.platform.smp.handoff s.ipc.mcs.sc.owner t with
    | none => exact h.separated
    | some q => exact handoff_separated _ q _ _ h.separated eq
  · exact h.separated

private theorem receiver_separated {s : Aul4KernelState} (h : Aul4KernelInvariant s) :
    (s.toReceiver.getD s.platform.smp).separated := by
  unfold Aul4KernelState.toReceiver
  cases s.endpoint.queue.recvWaiters.head? with
  | none => exact h.separated
  | some t => exact transfer_separated h t

private theorem cancelReceive_sound (ep : EndpointObj) (event : Option (ThreadId × BitVec 64))
    (wf : ep.queue.WellFormed) :
    (ep.cancelReceive event).queue.WellFormed ∧
    (ep.cancelReceive event).queue.waiters.Sublist ep.queue.waiters := by
  unfold EndpointObj.cancelReceive
  split
  · rename_i ws t b h
    rw [h]
    have sub : (ws.filter (fun w => w != t)).Sublist ws := List.filter_sublist
    generalize ws.filter (fun w => w != t) = rest at sub ⊢
    cases rest with
    | nil => exact ⟨trivial, sub⟩
    | cons _ _ => exact ⟨(fun h => by cases h), sub⟩
  · exact ⟨wf, .refl _⟩

private theorem signal_fifo (n : NotificationObj) (b : BitVec 64) :
    (notifySignal n b).next.waitQueue.Sublist n.waitQueue := by
  have empty (w : BitVec 64) : ({ n with state := .ofWord w }).waitQueue = [] := by
    unfold NotificationState.ofWord
    split <;> rfl
  unfold notifySignal
  split
  · rename_i t ts h
    unfold NotificationObj.waitQueue
    rw [h]
    have sub := List.tail_sublist (t :: ts)
    cases ts <;> exact sub
  · rename_i h
    split
    · exact .refl _
    · change ({ n with state := .ofWord b }).waitQueue.Sublist _
      rw [empty]
      exact List.nil_sublist _
  · rename_i old _ _
    change ({ n with state := .ofWord (old ||| b) }).waitQueue.Sublist _
    rw [empty]
    exact List.nil_sublist _

private theorem wait_fifo (prev : List ThreadId) (n : NotificationObj) (t : ThreadId)
    (unique : (prev ++ n.waitQueue).Nodup) (fresh : t ∉ prev ++ n.waitQueue) :
    (prev ++ (notifyWait n t).next.waitQueue).Nodup := by
  have append : (prev ++ (n.waitQueue ++ [t])).Nodup := by
    rw [← List.append_assoc]
    exact List.nodup_append.mpr ⟨unique, by simp, fun a ha b hb eq =>
      fresh ((eq.trans (List.mem_singleton.mp hb)) ▸ ha)⟩
  rcases n with ⟨i, state, bound, blocked⟩
  cases state with
  | idle | waiting => exact append
  | active => exact unique

private theorem slowCall_preserves {s next : Aul4KernelState} {exit cap caller msg now id event}
    (h : Aul4KernelInvariant s) (run : slowCall s exit cap caller msg now id = some (next,event)) :
    Aul4KernelInvariant next := by
  unfold slowCall at run
  split at run
  · rename_i enabled
    unfold Aul4KernelState.admits at enabled
    have admit := of_decide_eq_true (Bool.and_eq_true_iff.mp enabled).2
    obtain ⟨out, call, eq⟩ := Option.map_eq_some_iff.mp run
    unfold finishRendezvous at eq
    cases eq
    obtain ⟨ipc, wf, _, tail, send, donors, _⟩ := h.ipc.callSlow call
    refine ⟨ipc, wf, ?_, rfl, h.cdt, h.vs, h.g, receiver_separated h⟩
    have sub : out.nextEndpoint.queue.waiters.Sublist s.endpoint.queue.waiters := by
      unfold EndpointQueueState.waiters
      rw [send, tail]
      exact (List.nil_sublist _).append (List.tail_sublist _)
    have tailSub := ((List.Sublist.refl s.ipc.mcs.sc.donors).append sub).append
      (.refl s.ntfn.waitQueue)
    change (out.nextKernel.mcs.sc.donors ++ out.nextEndpoint.queue.waiters ++ s.ntfn.waitQueue).Nodup
    rw [donors, List.cons_append, List.cons_append]
    exact List.nodup_cons.mpr ⟨fun mem => admit.2 (tailSub.subset mem), tailSub.nodup h.unique⟩
  · cases run

/-- Preservation across every admitted action, including nested calls, reply
unwinding, competing waits and revocation. Admission never evaluates this predicate. -/
theorem stepAul4Kernel_preserves_invariants {s next : Aul4KernelState} {a : Aul4SysAction}
    {event : Aul4Event} (h : Aul4KernelInvariant s) (run : stepAul4Kernel s a = some (next,event)) :
    Aul4KernelInvariant next := by
  cases a <;> rw [stepAul4Kernel] at run
  case callFastpath => exact slowCall_preserves h run
  case vmExit => exact slowCall_preserves h run
  case useFpu =>
    split at run <;> cases run
    exact ⟨h.ipc, h.queue, h.unique, h.bound, h.cdt, h.vs, h.g, h.separated⟩
  case armPte =>
    split at run <;> cases run
    exact ⟨h.ipc, h.queue, h.unique, h.bound, h.cdt, h.vs, h.g, h.separated⟩
  case platform action =>
    split at run
    · split at run
      · cases run
      · rename_i p m e step
        cases run
        exact ⟨h.ipc, h.queue, h.unique, h.bound, h.cdt, h.vs, h.g,
          stepPlatform_preserves_separation _ _ p _ m action e h.separated step⟩
    · cases run
  case mapWalk va access hart =>
    split at run <;> cases run
    refine ⟨h.ipc, h.queue, h.unique, h.bound, h.cdt, h.vs, h.g, ?_⟩
    change (if s.features.smp then s.platform.rememberHartWalk hart va (s.translate va access)
      else s.platform).smp.separated
    split
    · exact rememberHartWalk_separated _ _ _ _ h.separated
    · exact h.separated
  case replyConsume server cap msg =>
    split at run
    · split at run
      · cases run
      · rename_i k _ _ reply
        cases run
        obtain ⟨ok, _, popped, _⟩ := h.ipc.reply reply
        refine ⟨ok, h.queue, ?_, h.bound, h.cdt, h.vs, h.g, transfer_separated h cap.caller⟩
        change (k.mcs.sc.donors ++ s.endpoint.queue.waiters ++ s.ntfn.waitQueue).Nodup
        rw [popped]
        exact (((List.tail_sublist _).append (.refl _)).append (.refl _)).nodup h.unique
    · cases run
  case notifySig b =>
    cases run
    obtain ⟨wf, sub⟩ := cancelReceive_sound s.endpoint
      (notifySignal (s.ntfn.atEndpoint s.endpoint) b).awakened h.queue
    exact ⟨h.ipc, wf, (((List.Sublist.refl s.ipc.mcs.sc.donors).append sub).append (signal_fifo (s.ntfn.atEndpoint s.endpoint) b)).nodup h.unique,
      rfl, h.cdt, h.vs, h.g, h.separated⟩
  case notifyWait t =>
    split at run
    · rename_i ok
      cases run
      exact ⟨h.ipc, h.queue, wait_fifo _ _ t h.unique ok.1, rfl, h.cdt, h.vs, h.g, h.separated⟩
    · cases run
  case retypeUntyped =>
    split at run
    · rename_i _ _ alloc
      cases run
      exact ⟨h.ipc, h.queue, h.unique, h.bound, h.cdt.retype alloc, h.vs, h.g, h.separated⟩
    · cases run
  case revokeUntyped =>
    split at run
    · cases run
    · rename_i q eq
      cases run
      exact ⟨h.ipc, h.queue, h.unique, h.bound, h.cdt.revoke, h.vs, h.g,
        platformRevoke_separated _ _ q h.separated eq⟩


/-- A successful call incurs its register-copy cost at the supplied tick.
No other operation charges or replenishes the schedule. -/
@[expose] def Aul4SysAction.request : Aul4SysAction → Option (Nat × Nat)
  | .callFastpath _ _ msg now _ => some (now, ipcTraceCost msg)
  | .vmExit t now _ => some (now, ipcTraceCost t.words)
  | _ => none

private theorem slowCall_accounting {s next : Aul4KernelState} {exit cap caller msg now id event}
    (h : Aul4KernelInvariant s) (run : slowCall s exit cap caller msg now id = some (next,event))
    (rest : List (Nat × Nat)) :
    Aurora.OS.runWcetTrace s.ipc.mcs.sc.schedule s.now ((now, ipcTraceCost msg) :: rest) =
      Aurora.OS.runWcetTrace next.ipc.mcs.sc.schedule next.now rest := by
  unfold slowCall at run
  split at run
  · rename_i enabled
    unfold Aul4KernelState.admits at enabled
    have admit := of_decide_eq_true (Bool.and_eq_true_iff.mp enabled).2
    obtain ⟨out, call, eq⟩ := Option.map_eq_some_iff.mp run
    unfold finishRendezvous at eq
    cases eq
    obtain ⟨_, _, _, _, _, _, debit⟩ := h.ipc.callSlow call
    rw [Aurora.OS.runWcetTrace, ite_eq_left admit.1, debit]
    rfl
  · cases run

theorem stepAul4Kernel_accounting {s next : Aul4KernelState} {a : Aul4SysAction}
    {event : Aul4Event} (h : Aul4KernelInvariant s) (run : stepAul4Kernel s a = some (next,event))
    (rest : List (Nat × Nat)) :
    Aurora.OS.runWcetTrace s.ipc.mcs.sc.schedule s.now (a.request.toList ++ rest) =
      Aurora.OS.runWcetTrace next.ipc.mcs.sc.schedule next.now rest := by
  cases a <;> rw [stepAul4Kernel] at run
  case callFastpath => exact slowCall_accounting h run rest
  case vmExit => exact slowCall_accounting h run rest
  case useFpu => split at run <;> cases run; rfl
  case armPte => split at run <;> cases run; rfl
  case platform =>
    split at run
    · split at run <;> cases run; rfl
    · cases run
  case mapWalk => split at run <;> cases run; rfl
  case revokeUntyped => split at run <;> cases run; rfl
  case replyConsume =>
    split at run
    · split at run
      · cases run
      · rename_i k _ _ reply
        cases run
        exact congrArg (fun sc => Aurora.OS.runWcetTrace sc s.now rest) (h.ipc.reply reply).2.1.symm
    · cases run
  case notifyWait => split at run <;> cases run; rfl
  case retypeUntyped => split at run <;> cases run; rfl
  all_goals cases run; rfl

@[expose] def sampleKernel : Aul4KernelState :=
  { ipc := { sampleIpc with mcs := { sampleMcs with sc :=
      { sampleMcs.sc with schedule := ⟨1000, 10000, 4, [⟨1000,0⟩], 0⟩ } } }
    endpoint := ⟨9, .recvQueue [2,3,4]⟩
    ntfn := { boundTcb := some 3, boundBlocked := true }
    untyped := sampleRoot, caps := []
    vsRoot := 0x20000, gRoot := 0x10000, mem := sampleTwoStageMem, now := 0 }

theorem sampleKernel_invariant : Aul4KernelInvariant sampleKernel :=
  ⟨⟨rfl, ⟨by decide, by decide, by decide, by decide⟩, by decide, .base rfl⟩,
    (by intro h; cases h), by decide, rfl, sampleRoot_invariant, by decide, by decide,
    by
      intro i j ne t h
      change none = some t ∨ t ∈ ([] : List ThreadId) at h
      simp at h⟩

end Aul4
end
