module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aul4.Kernel.Step
public import Aul4.Kernel.TrapAsm

/-!
The reference syscall can deliver a buffered message or forward any guest
fault. The fast entry handles four inline words and three common exits.
Both paths pay the same logical scheduling charge. The separate latency
model counts the work of marshaling the message and switching roots.
-/

public section
namespace Aul4

/-- HS trap inputs include the untransformed faulting instruction. For a
guest-page fault htval carries the GPA shifted right by two. Only integer
store instructions on the configured page are candidates. -/
@[expose] def VmTrap.inline (t : VmTrap) (virtioPage : Nat) : Bool :=
  (t.scause == 10 && (t.a7 == 0 || (t.a7 == 0x54494d45 && t.a6 == 0))) ||
  (t.scause == 22 && t.instruction == 0x10500073) ||
  (t.scause == 23 && t.instruction.toNat % 128 == 0x23 &&
    t.instruction.toNat / 16384 % 2 == 0 &&
    t.htval.toNat / 1024 == virtioPage)

@[expose] def fastCall (s : Aul4KernelState) (exit : Bool) (cap : EndpointCap)
    (caller : ThreadId) (msg : List UInt64) (now id : Nat) :
    Option (Aul4KernelState × Aul4Event) :=
  if s.admits exit caller now then
    (ipcFastpathRendezvous s.ipc s.endpoint cap caller msg now id).map (finishRendezvous s exit now)
  else none

@[expose] def hypVmExitFastpath (s : Aul4KernelState) (t : VmTrap) (now id : Nat) :
    Option (Aul4KernelState × Aul4Event) :=
  if t.inline s.context.virtioPage then
    fastCall s true s.context.faultCap s.context.guest t.words now id
  else none

@[expose] def tryFastpath (s : Aul4KernelState) :
    Aul4SysAction → Option (Aul4KernelState × Aul4Event)
  | .callFastpath cap caller msg now id => fastCall s false cap caller msg now id
  | .vmExit t now id => hypVmExitFastpath s t now id
  | _ => none

/-- Commit only a successful attempt. Refusal transfers the original state
and the original action to the reference implementation. -/
@[expose] def dispatchAul4Kernel (s : Aul4KernelState) (a : Aul4SysAction) :=
  match tryFastpath s a with
  | some r => some r
  | none => stepAul4Kernel s a

/-- Four CSR reads and two translation-register writes. These are model
parameters, not hardware measurements. The register banks stay resident. -/
@[expose] def vmSwitchCycles : Nat := 4 * 4 + 2 * 32

@[expose] def fastpathCycles : Aul4SysAction → Nat
  | .callFastpath _ _ msg _ _ => ipcTraceCost msg
  | .vmExit t _ _ => ipcTraceCost t.words + vmSwitchCycles
  | _ => 0

/-- The reference path copies through a buffer before delivery. -/
@[expose] def slowpathCycles : Aul4SysAction → Nat
  | .callFastpath _ _ msg _ _ => ipcTraceCost msg + perRegCycles * msg.length
  | .vmExit t _ _ => ipcTraceCost t.words + vmSwitchCycles + perRegCycles * t.words.length
  | _ => 0

private theorem fastCall_sound {s next : Aul4KernelState} {exit cap caller msg now id event}
    (run : fastCall s exit cap caller msg now id = some (next,event)) :
    slowCall s exit cap caller msg now id = some (next,event) ∧
    Aurora.OS.consumeWcet s.ipc.mcs.sc.schedule now (ipcTraceCost msg) =
      some next.ipc.mcs.sc.schedule ∧
    ipcTraceCost msg < 120 ∧
    ∃ receiver, s.endpoint.queue.recvWaiters.head? = some receiver ∧
      next.context = s.context.deliver exit receiver msg := by
  unfold fastCall at run
  unfold slowCall
  split at run
  · rename_i admit
    rw [ite_eq_left admit]
    obtain ⟨out, call, eq⟩ := Option.map_eq_some_iff.mp run
    refine ⟨Option.map_eq_some_iff.mpr ⟨out, ipcFastpath_refines_slowpath call, eq⟩, ?_⟩
    obtain ⟨_, cost, _, _, bound, _, _, headEq, _, _, _, _, delivered, _, _, _, _, paid, _⟩ :=
      ipcFastpathRendezvous_sound _ _ _ _ _ _ _ _ call
    rw [← (ipcTraceCost_exact msg).1] at cost
    rw [cost] at bound paid
    unfold finishRendezvous at eq
    cases eq
    exact ⟨paid, bound, out.receiver, headEq, congrArg (s.context.deliver exit out.receiver) delivered⟩
  · cases run

private theorem exit_admitted {s next : Aul4KernelState} {t now id event}
    (run : hypVmExitFastpath s t now id = some (next,event)) :
    fastCall s true s.context.faultCap s.context.guest t.words now id = some (next,event) := by
  unfold hypVmExitFastpath at run
  split at run
  · exact run
  · cases run

theorem hypVmExitFastpath_resident {s next : Aul4KernelState} {t now id event}
    (run : hypVmExitFastpath s t now id = some (next,event)) :
    next.context.messageRegs s.context.vmm = [t.htval,t.htinst,t.vsepc,t.scause] ∧
    next.context.inVS = false ∧ next.context.hgatp = 0 ∧
    next.context.satp = s.context.vmmSatp ∧
    next.context.vs = s.context.vs ∧ next.context.fp = s.context.fp := by
  have step := exit_admitted run
  obtain ⟨_, _, _, receiver, headEq, ctx⟩ := fastCall_sound step
  unfold fastCall at step
  split at step
  · rename_i enabled
    simp only [Aul4KernelState.admits, ite_true, Bool.and_eq_true, beq_iff_eq, headEq,
      Option.some.injEq] at enabled
    have same : receiver = s.context.vmm := by grind
    rw [ctx, same]
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
    simp [ExecutionContext.deliver, maxFastpathRegs, VmTrap.words]
  · cases step

/-- Success agrees on the complete successor, including the reply stack,
refills, register banks and event. Refusal runs the reference on exactly
the original input, even when that input itself is refused. -/
theorem fastpath_refines_slowpath (s : Aul4KernelState) (a : Aul4SysAction) :
    (∀ next event, tryFastpath s a = some (next,event) →
      stepAul4Kernel s a = some (next,event) ∧
      fastpathCycles a ≤ slowpathCycles a ∧ fastpathCycles a < 250 ∧
      ∃ now debit, a.request = some (now,debit) ∧
        Aurora.OS.consumeWcet s.ipc.mcs.sc.schedule now debit = some next.ipc.mcs.sc.schedule) ∧
    (tryFastpath s a = none → dispatchAul4Kernel s a = stepAul4Kernel s a) := by
  constructor
  · intro next event success
    cases a <;> rw [tryFastpath] at success
    case callFastpath cap caller msg now id =>
      obtain ⟨slow, paid, cost, _⟩ := fastCall_sound success
      exact ⟨slow, Nat.le_add_right _ _, Nat.lt_trans cost (by decide), now, _, rfl, paid⟩
    case vmExit t now id =>
      obtain ⟨slow, paid, _, _⟩ := fastCall_sound (exit_admitted success)
      exact ⟨slow, Nat.le_add_right _ _, by change 192 < 250; decide, now, _, rfl, paid⟩
    all_goals cases success
  · intro miss
    unfold dispatchAul4Kernel
    rw [miss]

theorem dispatchAul4Kernel_eq_step (s : Aul4KernelState) (a : Aul4SysAction) :
    dispatchAul4Kernel s a = stepAul4Kernel s a := by
  cases result : tryFastpath s a with
  | none => exact (fastpath_refines_slowpath s a).2 result
  | some pair =>
    obtain ⟨next,event⟩ := pair
    rw [dispatchAul4Kernel, result, ((fastpath_refines_slowpath s a).1 next event result).1]

/-- Sequential execution stops at the first refused operation. Events are
in syscall order, so a wake is visible even if the next syscall blocks. -/
@[expose] def kernelLoop (s : Aul4KernelState) :
    List Aul4SysAction → List Aul4Event → Option (Aul4KernelState × List Aul4Event)
  | [], acc => some (s, acc.reverse)
  | a :: rest, acc =>
    match dispatchAul4Kernel s a with
    | none => none
    | some (next, e) => kernelLoop next rest (e :: acc)

@[expose] def runAul4Kernel (s : Aul4KernelState) (actions : List Aul4SysAction) :=
  kernelLoop s actions []

private theorem kernelLoop_suffix (s : Aul4KernelState) (actions : List Aul4SysAction)
    (acc : List Aul4Event) (e : Aul4Event) :
    kernelLoop s actions (acc ++ [e]) =
      (kernelLoop s actions acc).map fun p => (p.1, e :: p.2) := by
  induction actions generalizing acc s with
  | nil => simp [kernelLoop]
  | cons a rest ih =>
    simp only [kernelLoop]
    split
    · rfl
    · exact ih _ (_ :: acc)

theorem runAul4Kernel_cons (s : Aul4KernelState) (a : Aul4SysAction)
    (rest : List Aul4SysAction) :
    runAul4Kernel s (a :: rest) = (do
      let (next,e) ← stepAul4Kernel s a
      let (last,events) ← runAul4Kernel next rest
      return (last,e :: events)) := by
  unfold runAul4Kernel
  rw [kernelLoop, dispatchAul4Kernel_eq_step]
  cases stepAul4Kernel s a with
  | none => rfl
  | some p =>
    obtain ⟨next,e⟩ := p
    refine (kernelLoop_suffix next rest [] e).trans ?_
    simp only [bind, Option.bind]
    cases kernelLoop next rest [] with
    | none => rfl
    | some pair => cases pair; rfl

theorem runAul4Kernel_preserves_invariants {s final : Aul4KernelState}
    {actions : List Aul4SysAction} {events : List Aul4Event}
    (h : Aul4KernelInvariant s) (run : runAul4Kernel s actions = some (final, events)) :
    Aul4KernelInvariant final ∧ McsSingleOwnerAcyclic final.ipc.mcs ∧
      events.length = actions.length := by
  induction actions generalizing s events with
  | nil =>
    rw [runAul4Kernel, kernelLoop] at run
    cases run
    exact ⟨h, h.ipc.singleOwner, rfl⟩
  | cons a rest ih =>
    simp only [runAul4Kernel_cons, bind, Option.bind_eq_some_iff] at run
    obtain ⟨⟨next,e⟩, step, ⟨last,es⟩, tail, eq⟩ := run
    cases eq
    obtain ⟨inv, owner, len⟩ := ih (stepAul4Kernel_preserves_invariants h step) tail
    exact ⟨inv, owner, congrArg Nat.succ len⟩

/-- The full syscall trace is admitted by the semantic OS sporadic scheduler
with exactly the same final refill queue. Thus the sliding bound holds even
across nested service and returns, for any starting tick of the window. -/
theorem runAul4Kernel_slidingWindow {s final : Aul4KernelState}
    {actions : List Aul4SysAction} {events : List Aul4Event}
    (h : Aul4KernelInvariant s) (run : runAul4Kernel s actions = some (final, events)) (start : Nat) :
    let sc := s.ipc.mcs.sc.schedule
    let requests := actions.filterMap Aul4SysAction.request
    Aurora.OS.runWcetTrace sc s.now requests = some final.ipc.mcs.sc.schedule ∧
      Aurora.OS.windowWcet start (start + sc.periodT) requests ≤ sc.budgetB := by
  have accounting : Aurora.OS.runWcetTrace s.ipc.mcs.sc.schedule s.now
      (actions.filterMap Aul4SysAction.request) = some final.ipc.mcs.sc.schedule := by
    induction actions generalizing s events with
    | nil =>
      rw [runAul4Kernel, kernelLoop] at run
      cases run
      rfl
    | cons a rest ih =>
      simp only [runAul4Kernel_cons, bind, Option.bind_eq_some_iff] at run
      obtain ⟨⟨next,e⟩, step, ⟨last,es⟩, tail, eq⟩ := run
      cases eq
      have head := stepAul4Kernel_accounting h step (rest.filterMap Aul4SysAction.request)
      have full := head.trans (ih (stepAul4Kernel_preserves_invariants h step) tail)
      rw [List.filterMap_cons]
      cases ha : a.request <;> rw [ha] at full <;> exact full
  exact ⟨accounting, Aurora.OS.consumeWcet_slidingWindow _ _ _ _ _ h.ipc.budget accounting⟩

/-- Waking the middle receiver unlinks it from IPC. The next two calls go
to threads 2 and 4, and both debits survive both replies. -/
theorem bound_signal_nested_ipc_regression :
    let actions : List Aul4SysAction :=
      [.notifySig 5, .callFastpath ⟨9,42,true⟩ 1 [7,8] 0 11,
       .callFastpath ⟨9,43,true⟩ 2 [] 1 12,
       .replyConsume 4 ⟨12,2,4,.linExact,false⟩ [9],
       .replyConsume 2 ⟨11,1,2,.linExact,false⟩ [10]]
    ((runAul4Kernel sampleKernel actions).map fun (s, events) =>
      (s.ipc.mcs.sc.owner, s.ipc.mcs.sc.schedule.headRefill 1, s.sleepers, events.length,
        (stepAul4Kernel s (.replyConsume 2 ⟨11,1,2,.linExact,false⟩ [])).isNone)) =
        some (1,824,[],5,true) := by decide

theorem notify_map_revoke_regression :
    let actions : List Aul4SysAction := [.notifyWait 6, .notifySig 0,
      .retypeUntyped 1 8 4096 true, .retypeUntyped 8 9 4096 false, .revokeUntyped, .mapWalk 8 .load]
    ((runAul4Kernel sampleKernel actions).map fun (s, events) =>
      (s.ntfn.waitQueue, s.caps.length, s.untyped.watermark, events.filterMap fun
        | .walk (some (addr,_)) => some addr
        | _ => none)) = some ([],0,0,[0x30008]) := by decide

@[expose] def bootGuest : Aul4KernelState :=
  { sampleKernel with
    features := ⟨true,true,true,true,true⟩
    platform := { smp := { numHarts := 2, hart := fun i => { current := some (i.val * 4 + 1) } } }
    context := { inVS := true, guest := 1, vmm := 2, faultCap := ⟨9,42,true⟩
                 hgatp := 0x8000000000000010, vmmSatp := 0x8000000000000020
                 vs := ⟨.vcpu, some 1, fun _ => 99, fun _ _ => 0, 0⟩ } }

theorem vmExit_register_regression :
    let t : VmTrap := { htval := 0x4000000, htinst := 0x2023, vsepc := 42, scause := 23,
                         instruction := 0x2023 }
    ((hypVmExitFastpath bootGuest t 0 11).map fun (s,_) =>
      (s.context.messageRegs 2, s.context.hgatp, s.context.satp,
       s.ipc.mcs.sc.schedule.headRefill 0, s.context.vs.flushCount)) =
      some (t.words, 0, 0x8000000000000020, 888, 0) ∧
    (hypVmExitFastpath bootGuest { t with instruction := 0x4023 } 0 11).isNone = true ∧
    (hypVmExitFastpath bootGuest { t with htval := 0x4000400 } 0 11).isNone = true ∧
    (hypVmExitFastpath bootGuest { t with scause := 22, instruction := 0x10500073 } 0 11).isSome = true ∧
    (hypVmExitFastpath bootGuest { t with scause := 10, a7 := 0x54494d45 } 0 11).isSome = true := by
  decide

theorem fastpath_refusal_regression :
    let buffered := Aul4SysAction.callFastpath ⟨9,42,true⟩ 1 [1,2,3,4,5] 0 11
    let other := Aul4SysAction.vmExit { htval := 0, htinst := 0, vsepc := 0, scause := 2 } 0 11
    (tryFastpath sampleKernel buffered).isNone = true ∧
    (dispatchAul4Kernel sampleKernel buffered).isSome = true ∧
    (tryFastpath bootGuest other).isNone = true ∧
    (dispatchAul4Kernel bootGuest other).isSome = true := by decide

section TrapBoundary
open Aurora.Lift Aurora.Mounts.Rv64SailMount Aurora.Mounts.MountSemBridge

/-- Trap record for replay by HS. The transformed instruction and the
original instruction come from the trap front end. The leaf stub captures
htval and scause in memory and preserves vsepc and the SBI argument bank. -/
@[expose] def VmTrap.fromRecord (w : rv64SailSig.Val) (htinst : UInt64)
    (instruction : UInt32) : VmTrap :=
  { htval := w.mem.phys (trapStack + 24), htinst, instruction
    scause := w.mem.phys (trapStack + 16)
    vsepc := UInt64.ofBitVec (w.regs .vsepc)
    a7 := UInt64.ofBitVec (w.regs (.gpr 17))
    a6 := UInt64.ofBitVec (w.regs (.gpr 16)) }

/-- The actual fetched stub supplies the same fastpath input as reading the
entry bank. This is a record correspondence, separate from the SRET result. -/
theorem assembled_exit_record (ret : Rv64Word) (r : TrapBank) (m : Rv64SailMem) (k : Nat)
    (htinst : UInt64) (instruction : UInt32) (ha : aligned4 ret = true) :
    ∃ w, runStepList rv64UnifiedTable rv64UnifiedFetch trapRows (trapStart ret r m k) =
        some (w, trapTrace) ∧
      VmTrap.fromRecord w htinst instruction =
        { htval := UInt64.ofBitVec (r .htval), htinst, instruction
          scause := UInt64.ofBitVec (r .scause), vsepc := UInt64.ofBitVec (r .vsepc)
          a7 := UInt64.ofBitVec (r (.gpr 17)), a6 := UInt64.ofBitVec (r (.gpr 16)) } := by
  obtain ⟨w, run, _, _, frame, _, _, _, _, _, cause, value⟩ := traps_rv64_run ret r m k ha
  refine ⟨w, run, ?_⟩
  have reg := frame.1
  rw [reg .scause (by decide) (by decide)] at cause
  rw [reg .htval (by decide) (by decide)] at value
  unfold VmTrap.fromRecord
  rw [reg .vsepc (by decide) (by decide), reg (.gpr 17) (by decide) (by decide),
    reg (.gpr 16) (by decide) (by decide)]
  have hv := congrArg UInt64.ofBitVec value
  have hc := congrArg UInt64.ofBitVec cause
  change w.mem.phys (trapStack + 24) = UInt64.ofBitVec (r .htval) at hv
  change w.mem.phys (trapStack + 16) = UInt64.ofBitVec (r .scause) at hc
  rw [hv, hc]
  rfl

end TrapBoundary

/-- Interleave all five features on the live syscall dispatcher. The donor
waits off-CPU, the reply restores its roots, and an acknowledged barrier
cannot release a frame until its cancelled stream has drained. -/
theorem five_feature_boot_regression :
    let s := { bootGuest with
      untyped := ⟨1,0x30000,0x31000,0x30000,[]⟩
      platform := { bootGuest.platform with iommu :=
        { numPorts := 1, port := fun _ => { policy := some (0x10000,7) }
          owner := fun i => if i = 0x30 then some 7 else none } } }
    let t : VmTrap := { scause := 10, vsepc := 42, htval := 0, htinst := 0 }
    let cpu := fun k : Aul4KernelState =>
      if h : 0 < k.platform.smp.numHarts then (k.platform.smp.hart ⟨0,h⟩).current else none
    (do
      let (v,_) ← runAul4Kernel s [.useFpu, .vmExit t 0 11]
      let (q,_) ← runAul4Kernel v [.replyConsume 2 ⟨11,1,2,.linExact,false⟩ [],
        .retypeUntyped 1 8 4096 false, .platform (.steward 0 .acquire),
        .platform (.dma 0 0 [⟨0x30008,some 99⟩]), .platform (.steward 0 (.cancel 0)),
        .mapWalk 8 .load, .platform .publish, .platform (.ack 0 1)]
      let (a,_) ← dispatchAul4Kernel q (.platform (.ack 1 1))
      let (b,_) ← runAul4Kernel a [.platform (.steward 0 (.drainFence 0)), .revokeUntyped]
      return (cpu v, v.context.fp.residentOwner, cpu q, q.context.inVS, q.context.hgatp,
        q.mem 0x30008, (stepAul4Kernel q .revokeUntyped).isNone,
        (stepAul4Kernel a .revokeUntyped).isNone, b.translate 8 .load,
        (stepAul4Kernel b .revokeUntyped).isNone)) =
      some (some 2, some 1, some 1, true, 0x8000000000000010, 99, true, true, none, true) := by
  rfl

theorem arm_bbm_dispatch_regression :
    let s := { bootGuest with
      arch := .arm, armDescriptor := some 4096
      mem := writeMem bootGuest.mem 4096 0x400407 }
    let install := Aul4SysAction.armPte (.install 0x800407)
    (do
      let (b,_) ← stepAul4Kernel s (.armPte .invalidate)
      let (q,_) ← runAul4Kernel b [.platform .publish, .platform (.ack 0 1)]
      let (r,_) ← runAul4Kernel q [.platform (.ack 1 1), .armPte .tlbiComplete, install]
      return ((stepAul4Kernel s install).isNone, (stepAul4Kernel b install).isNone,
        (stepAul4Kernel q (.armPte .tlbiComplete)).isNone, r.mem 4096, r.platform.smp.pending)) =
      some (true,true,true,0x800407,false) := by rfl

end Aul4
end
