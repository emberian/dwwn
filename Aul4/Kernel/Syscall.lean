module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aul4.Kernel.Object

/-!
# The kernel step

`kernelStep` is total. A system call that is refused returns an error and the
state it was given. Every call that names an object does so by a capability
pointer, resolved in the calling thread's own capability space by
`KernelState.lookupObj`; the object identifier, the badge and the rights all come
from the capability that lookup returned.

Deviations from seL4 that a caller must know:
* `call` needs a receiver already waiting and passive; it does not queue the caller.
* `reply` answers the innermost call made on the scheduling context the server
  runs on. The kernel holds the reply object; there is no reply capability.
* `replyRecv` commits both phases together. A refused receive leaves the
  caller waiting and the reply available for a retry.
* `revoke` names a slot of the caller's root capability node. On an untyped
  capability it deletes every object carved below that region and wakes the
  threads blocked on them. On any other capability it ends every capability
  minted from it, and every other holder of the same derivation slot.
* Threads and scheduling contexts are not created by `retype`.
-/

public section
namespace Aul4

open Aurora.Core.Umem (Nib)
open Aurora.OS (CapNode16 CapTarget CapResolveResult SpaceBankTable SpaceBankEntry MembranePolicy
  DerivedCapEpoch EpochArena EpochSlot)
open Aurora.Prelude (Hash256)

@[expose] section

inductive SysError where
  | noThread | notRunnable | invalidCap | denied | noSchedCtx | noRendezvous | noCaller
  | slotOccupied | noMemory | derivationDepth | busy
  deriving DecidableEq, Repr

end

inductive SysResult where
  | done
  | blocked
  | delivered (receiver : ThreadId) (badge : BitVec 64) (msg : List UInt64)
  | received (badge : BitVec 64) (msg : List UInt64)
  | replied (caller : ThreadId) (msg : List UInt64)
  | retyped (obj : ObjId)
  | platform (e : PlatformEvent)
  | translated (hit : Option (Nat × PageTranslation))
  | error (e : SysError)
  deriving Repr

inductive Syscall where
  | send (cptr : List Nib) (msg : List UInt64)
  | recv (cptr : List Nib)
  | call (cptr : List Nib) (msg : List UInt64)
  | reply (msg : List UInt64)
  | replyRecv (cptr : List Nib) (msg : List UInt64)
  | signal (cptr : List Nib)
  | wait (cptr : List Nib)
  | retype (untyped : List Nib) (kind : ObjKind) (size : Nat) (dest : Nib)
  | mint (src : List Nib) (dest : Nib) (badge : BitVec 64) (rights : BitVec 16)
  | revoke (slot : Nib)

inductive KernelEvent where
  | syscall (t : ThreadId) (call : Syscall)
  | vmExit (t : ThreadId) (trap : VmTrap)
  | useFpu (t : ThreadId)
  | tick (dt : Nat)
  | platform (a : PlatformAction)
  | walk (t : ThreadId) (va : Nat) (access : PageAccess) (hart : Nat := 0)
  | armPte (edit : ArmEdit)

/-- Deliver to a waiting receiver, or queue the sender with its message. -/
@[expose] def sysSend (s : KernelState) (t : ThreadId) (cptr : List Nib) (msg : List UInt64) :
    KernelState × SysResult :=
  match s.lookupObj t cptr .endpoint rightSend with
  | none => (s, .error .invalidCap)
  | some cap =>
    match s.eps cap.obj with
    | none => (s, .error .invalidCap)
    | some q =>
      match q with
      | .recvQueue (r :: rest) =>
        (KernelState.updTcb { s with eps := upd s.eps cap.obj (.ofRecvWaiters rest) } r
            (fun c => { c with wait := .ready, regs := msg, badge := s.badges cap.epoch.slotIdx }),
          .delivered r (s.badges cap.epoch.slotIdx) msg)
      | _ =>
        (KernelState.updTcb
            { s with eps := upd s.eps cap.obj (.sendQueue (q.sendWaiters ++ [t])) } t
            (fun c => { c with wait := .send cap.obj, outbox := msg,
                               outBadge := s.badges cap.epoch.slotIdx }),
          .blocked)

/-- A pending word on the notification bound to this thread. -/
@[expose] def KernelState.boundPending (s : KernelState) (t : ThreadId) (tcb : Tcb) :
    Option (ObjId × NotificationObj × BitVec 64) :=
  match tcb.boundNtfn with
  | none => none
  | some n =>
    match s.ntfns n with
    | none => none
    | some o =>
      if o.boundTcb = some t then
        match o.state with
        | .active b _ => some (n, o, b)
        | _ => none
      else none

/-- Take a pending bound notification, else the first queued sender, else wait. -/
@[expose] def sysRecv (s : KernelState) (t : ThreadId) (tcb : Tcb) (cptr : List Nib) :
    KernelState × SysResult :=
  match s.lookupObj t cptr .endpoint rightRecv with
  | none => (s, .error .invalidCap)
  | some cap =>
    match s.eps cap.obj with
    | none => (s, .error .invalidCap)
    | some q =>
      match s.boundPending t tcb with
      | some (n, o, b) =>
        (KernelState.updTcb { s with ntfns := upd s.ntfns n { o with state := .idle } } t
            (fun c => { c with regs := [], badge := b }), .received b [])
      | none =>
        match q with
        | .sendQueue (sender :: rest) =>
          let out := ((s.tcbs sender).map (·.outbox)).getD []
          let badge := ((s.tcbs sender).map (·.outBadge)).getD 0
          (KernelState.updTcb
              (KernelState.updTcb { s with eps := upd s.eps cap.obj (.ofSendWaiters rest) } sender
                (fun c => { c with wait := .ready }))
              t (fun c => { c with regs := out, badge := badge }),
            .received badge out)
        | _ =>
          (KernelState.updTcb
              { s with eps := upd s.eps cap.obj (.recvQueue (q.recvWaiters ++ [t])) } t
              (fun c => { c with wait := .recv cap.obj }), .blocked)

/-- Rendezvous with the waiting passive receiver. The caller's scheduling context
is charged at the kernel clock and donated, and a fresh reply object is pushed on
its stack. `exit` marks a forwarded guest trap. -/
@[expose] def sysCall (s : KernelState) (t : ThreadId) (tcb : Tcb) (exit : Bool)
    (cptr : List Nib) (msg : List UInt64) : KernelState × SysResult :=
  match s.lookupObj t cptr .endpoint rightSend with
  | none => (s, .error .invalidCap)
  | some cap =>
    match s.eps cap.obj with
    | none => (s, .error .invalidCap)
    | some q =>
      match tcb.curSc.bind (fun sc => (s.scheds sc).map (fun so => (sc, so))) with
      | none => (s, .error .noSchedCtx)
      | some (sc, so) =>
        if (exit || !s.context.inVS) = true ∧ ipcTraceCost msg ≤ cap.membrane.maxCallWcet then
          match ipcRendezvous (s.ipcView so) ⟨cap.obj, q⟩
              ⟨cap.obj, s.badges cap.epoch.slotIdx, true⟩ t msg s.now s.nextReply with
          | none => (s, .error .noRendezvous)
          | some out =>
            match s.transfer t out.receiver with
            | none => (s, .error .busy)
            | some smp =>
              if s.curScOf out.receiver = some none then
                (KernelState.updTcb
                    (KernelState.updTcb
                      { s with
                        eps := upd s.eps cap.obj out.nextEndpoint.queue
                        replies := out.nextKernel.replies
                        nextReply := s.nextReply + 1
                        scheds := upd s.scheds sc ⟨out.nextKernel.mcs.sc, out.nextKernel.replyStack⟩
                        platform := { s.platform with smp := smp }
                        context := if exit then s.context.exit else s.context }
                      t (fun c => { c with wait := .reply sc, curSc := none }))
                    out.receiver
                    (fun c => { c with wait := .ready, curSc := some sc, regs := out.deliveredMsg,
                                       badge := out.deliveredBadge }),
                  .delivered out.receiver out.deliveredBadge out.deliveredMsg)
              else (s, .error .busy)
        else (s, .error .denied)

/-- Answer the innermost caller of the scheduling context this server runs on,
and hand the context back. -/
@[expose] def sysReply (s : KernelState) (t : ThreadId) (tcb : Tcb) (msg : List UInt64) :
    KernelState × SysResult :=
  match tcb.curSc.bind (fun sc => (s.scheds sc).map (fun so => (sc, so))) with
  | none => (s, .error .noSchedCtx)
  | some (sc, so) =>
    match so.replyStack.head?.bind s.replies with
    | none => (s, .error .noCaller)
    | some rc =>
      if rc.callee = t then
        match replyIpc (s.ipcView so) rc msg with
        | none => (s, .error .noCaller)
        | some (k, target, words) =>
          match s.transfer t target with
          | none => (s, .error .busy)
          | some smp =>
            (KernelState.updTcb
                (KernelState.updTcb
                  { s with
                    replies := k.replies
                    scheds := upd s.scheds sc ⟨k.mcs.sc, k.replyStack⟩
                    platform := { s.platform with smp := smp }
                    context := s.context.resume target }
                  t (fun c => { c with curSc := none }))
                target
                (fun c => { c with wait := .ready, curSc := some sc, regs := words, badge := 0 }),
              .replied target words)
      else (s, .error .denied)

/-- The endpoint store after taking a thread off the queue its `wait` names. -/
@[expose] def KernelState.cancelRecv (s : KernelState) (w : ThreadId) (i : ObjId) :
    Option EndpointQueueState :=
  if s.waitOf w = some (.recv i) then (s.eps i).map (·.dropRecv w) else s.eps i

@[expose] def KernelState.blockedOnRecv (s : KernelState) (b : ThreadId) : Bool :=
  match s.waitOf b with
  | some (.recv _) => true
  | _ => false

theorem KernelState.blockedOnRecv_true {s : KernelState} {b : ThreadId}
    (h : s.blockedOnRecv b = true) : ∃ e, s.waitOf b = some (.recv e) := by
  unfold KernelState.blockedOnRecv at h
  split at h
  · rename_i e hw
    exact ⟨e, hw⟩
  · cases h

/-- OR the capability's badge into the notification, or wake one waiter. A bound
thread blocked on an endpoint is taken off that endpoint's queue. -/
@[expose] def sysSignal (s : KernelState) (t : ThreadId) (cptr : List Nib) :
    KernelState × SysResult :=
  match s.lookupObj t cptr .notification rightSend with
  | none => (s, .error .invalidCap)
  | some cap =>
    match s.ntfns cap.obj with
    | none => (s, .error .invalidCap)
    | some o =>
      let r := notifySignal { o with boundBlocked := o.boundTcb.any s.blockedOnRecv }
        (s.badges cap.epoch.slotIdx)
      match r.awakened with
      | none => ({ s with ntfns := upd s.ntfns cap.obj r.next }, .done)
      | some (w, b) =>
        (KernelState.updTcb
            { s with
              ntfns := upd s.ntfns cap.obj r.next
              eps := s.cancelRecv w }
            w (fun c => { c with wait := .ready, regs := [], badge := b }),
          .delivered w b [])

@[expose] def sysWait (s : KernelState) (t : ThreadId) (cptr : List Nib) :
    KernelState × SysResult :=
  match s.lookupObj t cptr .notification rightRecv with
  | none => (s, .error .invalidCap)
  | some cap =>
    match s.ntfns cap.obj with
    | none => (s, .error .invalidCap)
    | some o =>
      match (notifyWait o t).awakened with
      | some (_, b) =>
        (KernelState.updTcb { s with ntfns := upd s.ntfns cap.obj (notifyWait o t).next } t
            (fun c => { c with regs := [], badge := b }), .received b [])
      | none =>
        (KernelState.updTcb { s with ntfns := upd s.ntfns cap.obj (notifyWait o t).next } t
            (fun c => { c with wait := .ntfn cap.obj }), .blocked)

/-- Bytes charged against an untyped region for one object. -/
@[expose] def ObjKind.bytes : ObjKind → Nat → Nat
  | .untyped, size => size
  | .cnode, _ => 1024
  | .endpoint, _ => 64
  | .notification, _ => 64

/-- Bank record of a nested untyped region: alive, one level below its parent,
and bound to the parent's current generation. -/
@[expose] def childBankEntry (banks : SpaceBankTable) (parent : Nat) : SpaceBankEntry :=
  { parentBank := some parent, alive := true, quotaBytesRem := 0, quotaNodesRem := 0
    depth := ((banks.entries parent).map (·.depth)).getD 0 + 1
    generation := 0
    parentGeneration := ((banks.entries parent).map (·.generation)).getD 0 }

/-- Register a nested untyped region as a storage bank below its parent. -/
@[expose] def addChildBank (banks : SpaceBankTable) (parent child : Nat) : SpaceBankTable :=
  { banks with
    entries := fun i => if i = child then some (childBankEntry banks parent) else banks.entries i }

/-- The original capability to a freshly created object. -/
@[expose] def originalCap (kind : ObjKind) (id : ObjId) (epoch : DerivedCapEpoch) : CapTarget :=
  match kind with
  | .cnode => .subNode id epoch
  | .endpoint => .cellEndpoint (kernelVk .endpoint) id 0 rootMembrane epoch
  | .notification => .cellEndpoint (kernelVk .notification) id 0 rootMembrane epoch
  | .untyped => .cellEndpoint (kernelVk .untyped) id 0 rootMembrane epoch

/-- Carve a new object from an untyped region the caller holds with the manage
right, and place its original capability in an empty slot of the caller's root
node. The object identifier and the derivation slot are fresh counters. -/
@[expose] def sysRetype (s : KernelState) (t : ThreadId) (tcb : Tcb) (untyped : List Nib)
    (kind : ObjKind) (size : Nat) (dest : Nib) : KernelState × SysResult :=
  match s.lookupObj t untyped .untyped rightManage with
  | none => (s, .error .invalidCap)
  | some cap =>
    match s.cnodes tcb.cspaceRoot with
    | none => (s, .error .invalidCap)
    | some node =>
      match node.slots dest with
      | .empty =>
        match retypeInTable s.alloc s.root cap.obj s.nextObj (kind.bytes size)
            (kind == .untyped) with
        | none => (s, .error .noMemory)
        | some (root, alloc) =>
          let epochs := Aurora.OS.mintRootEpoch s.banks.epochs s.nextEpoch
          let cnodes := upd s.cnodes tcb.cspaceRoot
            (setSlot node dest (originalCap kind s.nextObj ⟨s.nextEpoch, 0⟩))
          ({ s with
              root := root
              alloc := alloc
              nextObj := s.nextObj + 1
              nextEpoch := s.nextEpoch + 1
              eps := if kind = .endpoint then upd s.eps s.nextObj .idle else s.eps
              ntfns := if kind = .notification then upd s.ntfns s.nextObj { ntfnId := s.nextObj }
                       else s.ntfns
              cnodes := if kind = .cnode then
                  upd cnodes s.nextObj ⟨[], cap.obj, s.bankGen cap.obj, fun _ => .empty⟩
                else cnodes
              banks :=
                { (if kind = .untyped then addChildBank s.banks cap.obj s.nextObj
                   else s.banks) with epochs := epochs } },
            .retyped s.nextObj)
      | _ => (s, .error .slotOccupied)

/-- Derive a capability to the same object with rights no greater than the
source's, under a fresh child derivation slot. A badge can be set once. -/
@[expose] def sysMint (s : KernelState) (t : ThreadId) (tcb : Tcb) (src : List Nib) (dest : Nib)
    (badge : BitVec 64) (rights : BitVec 16) : KernelState × SysResult :=
  match s.lookupCap t src with
  | none => (s, .error .invalidCap)
  | some cap =>
    match s.cnodes tcb.cspaceRoot with
    | none => (s, .error .invalidCap)
    | some node =>
      if grants cap.membrane rightGrant = true then
        match node.slots dest with
        | .empty =>
          match Aurora.OS.mintDerivedCap s.banks.epochs cap.epoch s.nextEpoch with
          | none => (s, .error .derivationDepth)
          | some (arena, child) =>
            ({ s with
                cnodes := upd s.cnodes tcb.cspaceRoot (setSlot node dest
                  (.cellEndpoint cap.vk cap.obj 0
                    (cap.membrane.compose
                      ⟨BitVec.allOnes 64, rights, cap.membrane.maxCallWcet, false⟩) child))
                banks := { s.banks with epochs := arena }
                badges := fun i =>
                  if i = s.nextEpoch then
                    (if s.badges cap.epoch.slotIdx = 0 then badge else s.badges cap.epoch.slotIdx)
                  else s.badges i
                nextEpoch := s.nextEpoch + 1 }, .done)
        | _ => (s, .error .slotOccupied)
      else (s, .error .denied)

/-- Entries of the allocation table below region `p`. -/
@[expose] def doomed (table : CapTable) (p : Nat) : List Nat :=
  (table.filter fun c => c.path.contains p).map (·.childId)

@[expose] def sysRevoke (s : KernelState) (t : ThreadId) (tcb : Tcb) (slot : Nib) :
    KernelState × SysResult :=
  match s.cnodes tcb.cspaceRoot with
  | none => (s, .error .invalidCap)
  | some node =>
    match s.lookupCap t (node.guardPrefix ++ [slot]) with
    | none => (s, .error .invalidCap)
    | some cap =>
      if cap.vk = kernelVk .untyped then
        if grants cap.membrane rightManage = true then
          match platformRevoke s.features s.platform with
          | none => (s, .error .busy)
          | some platform =>
            let dead := doomed s.alloc cap.obj
            let woken := dead.flatMap fun i =>
              ((s.eps i).map (·.waiters)).getD [] ++ ((s.ntfns i).map (·.waitQueue)).getD []
            ({ s with
                root := (revokeRegion s.root s.alloc cap.obj).1
                alloc := (revokeRegion s.root s.alloc cap.obj).2
                platform := platform
                eps := fun i => if i ∈ dead then none else s.eps i
                ntfns := fun i => if i ∈ dead then none else s.ntfns i
                cnodes := fun i => if i ∈ dead then none else s.cnodes i
                tcbs := fun i =>
                  if i ∈ woken then (s.tcbs i).map (fun c => { c with wait := .ready })
                  else s.tcbs i
                banks := Aurora.OS.reuseBank (Aurora.OS.revokeBank s.banks cap.obj) cap.obj },
              .done)
        else (s, .error .denied)
      else
        match node.slots slot with
        | .cellEndpoint vk id w m e =>
          if Aurora.OS.isEpochCapLive s.banks.epochs e = true then
            ({ s with
                banks := { s.banks with
                  epochs := Aurora.OS.revokeEpochSlot s.banks.epochs e.slotIdx }
                cnodes := upd s.cnodes tcb.cspaceRoot
                  (setSlot node slot (.cellEndpoint vk id w m ⟨e.slotIdx, e.mintedGen + 1⟩)) },
              .done)
          else (s, .error .invalidCap)
        | _ => (s, .error .invalidCap)

@[expose] def sysDispatch (s : KernelState) (t : ThreadId) (tcb : Tcb) :
    Syscall → KernelState × SysResult
  | .send cptr msg => sysSend s t cptr msg
  | .recv cptr => sysRecv s t tcb cptr
  | .call cptr msg => sysCall s t tcb false cptr msg
  | .reply msg => sysReply s t tcb msg
  | .replyRecv cptr msg =>
    match sysReply s t tcb msg with
    | (s1, .replied caller words) =>
      match s1.tcbs t with
      | some tcb1 =>
        if tcb1.wait = .ready then
          match sysRecv s1 t tcb1 cptr with
          | (_, .error err) => (s, .error err)
          | received => received
        else (s1, .replied caller words)
      | none => (s1, .replied caller words)
    | other => other
  | .signal cptr => sysSignal s t cptr
  | .wait cptr => sysWait s t cptr
  | .retype untyped kind size dest => sysRetype s t tcb untyped kind size dest
  | .mint src dest badge rights => sysMint s t tcb src dest badge rights
  | .revoke slot => sysRevoke s t tcb slot

/-- Lift a state invariant through both phases of `replyRecv`. A failed
receive restores the original state, even when the reply had succeeded. -/
theorem replyRecv_preserves {s : KernelState} {t : ThreadId} {tcb : Tcb}
    {cptr : List Nib} {msg : List UInt64} {P : KernelState → Prop}
    (initial : P s) (reply : P (sysReply s t tcb msg).1)
    (recv : ∀ s1 tcb1, P s1 → s1.tcbs t = some tcb1 → tcb1.wait = .ready →
      P (sysRecv s1 t tcb1 cptr).1) :
    P (sysDispatch s t tcb (.replyRecv cptr msg)).1 := by
  rw [sysDispatch]
  generalize sysReply s t tcb msg = res at reply ⊢
  rcases res with ⟨s1, r⟩
  cases r <;> first | exact reply | skip
  dsimp only
  split
  · rename_i tcb1 ht
    split
    · rename_i ready
      have kept := recv s1 tcb1 reply ht ready
      generalize sysRecv s1 t tcb1 cptr = out at kept ⊢
      rcases out with ⟨_, result⟩
      cases result <;> first | exact kept | exact initial
    · exact reply
  · exact reply

/-- One kernel transition. Only a thread that exists and is not blocked acts. -/
@[expose] def kernelStep (s : KernelState) : KernelEvent → KernelState × SysResult
  | .syscall t call =>
    match s.tcbs t with
    | none => (s, .error .noThread)
    | some tcb =>
      if tcb.wait = .ready then sysDispatch s t tcb call
      else (s, .error .notRunnable)
  | .vmExit t trap =>
    match s.tcbs t with
    | none => (s, .error .noThread)
    | some tcb =>
      if tcb.wait = .ready ∧ s.features.hyp = true ∧ s.context.inVS = true ∧
          s.context.vs.residentOwner = some t then
        sysCall s t tcb true tcb.faultHandler trap.words
      else (s, .error .denied)
  | .useFpu t =>
    if s.features.fpu = true ∧ s.waitOf t = some .ready then
      ({ s with context := { s.context with fp := switchHwBankOwner s.context.fp t true } }, .done)
    else (s, .error .denied)
  | .tick dt => ({ s with now := s.now + dt }, .done)
  | .platform a =>
    if s.acceptsPlatform a = true then
      match stepPlatform s.features s.platform s.mem a with
      | none => (s, .error .busy)
      | some (platform, mem, e) => ({ s with platform := platform, mem := mem }, .platform e)
    else (s, .error .denied)
  | .walk t va access hart =>
    match s.tcbs t with
    | none => (s, .error .noThread)
    | some tcb =>
      if s.walkEnabled t hart = true then
        ({ s with platform := if s.features.smp then
              s.platform.rememberHartWalk hart tcb.asid tcb.vmid va (s.translate tcb va access)
            else s.platform },
          .translated (s.translate tcb va access))
      else (s, .error .busy)
  | .armPte op =>
    match s.editDescriptor op with
    | none => (s, .error .denied)
    | some (mem, needsFlush, pending) =>
      ({ s with mem := mem, armNeedsFlush := needsFlush, platform :=
          { s.platform with smp := { s.platform.smp with pending := pending } } }, .done)

/-- Check the state only on refusal. Successful transitions have no obligation here. -/
private def RefusalAtomic (s : KernelState) (out : KernelState × SysResult) : Prop :=
  match out.2 with
  | .error _ => out.1 = s
  | _ => True

private theorem sysCall_refusal (s : KernelState) (t : ThreadId) (tcb : Tcb) (exit : Bool)
    (cptr : List Nib) (msg : List UInt64) : RefusalAtomic s (sysCall s t tcb exit cptr msg) := by
  unfold sysCall
  repeat' (first | exact True.intro | exact Eq.refl s | split)

private theorem sysReply_refusal (s : KernelState) (t : ThreadId) (tcb : Tcb)
    (msg : List UInt64) : RefusalAtomic s (sysReply s t tcb msg) := by
  unfold sysReply
  repeat' (first | exact True.intro | exact Eq.refl s | split)

private theorem sysDispatch_refusal (s : KernelState) (t : ThreadId) (tcb : Tcb)
    (call : Syscall) : RefusalAtomic s (sysDispatch s t tcb call) := by
  cases call <;> rw [sysDispatch]
  case call cptr msg => exact sysCall_refusal s t tcb false cptr msg
  case reply msg => exact sysReply_refusal s t tcb msg
  case replyRecv cptr msg =>
    have hr := sysReply_refusal s t tcb msg
    generalize sysReply s t tcb msg = reply at hr ⊢
    rcases reply with ⟨s1, r⟩
    cases r <;> first | exact hr | skip
    dsimp only
    split
    · rename_i tcb1 _
      split
      · -- A refused receive must discard even a successful reply.
        generalize sysRecv s1 t tcb1 cptr = recv
        rcases recv with ⟨s2, result⟩
        cases result <;> first | exact True.intro | exact Eq.refl s
      · exact hr
    · exact hr
  all_goals
    first
    | unfold sysSend
    | unfold sysRecv
    | unfold sysSignal; dsimp only
    | unfold sysWait
    | unfold sysRetype
    | unfold sysMint
    | unfold sysRevoke
    repeat' (first | exact True.intro | exact Eq.refl s | split)

/-- A refusal preserves the entire kernel state, including all authority, the
reply stack and scheduling context ownership, for every event and input state. -/
theorem kernelStep_error_preserves_state {s next : KernelState} {e : KernelEvent} {err : SysError}
    (run : kernelStep s e = (next, .error err)) : next = s := by
  have h : RefusalAtomic s (kernelStep s e) := by
    cases e <;> rw [kernelStep] <;>
      repeat' (first
        | exact True.intro
        | exact Eq.refl s
        | exact sysDispatch_refusal _ _ _ _
        | exact sysCall_refusal _ _ _ _ _ _
        | split)
  rw [run] at h
  exact h

/-- Run a list of events, collecting the results. -/
@[expose] def kernelRun (s : KernelState) : List KernelEvent → KernelState × List SysResult
  | [] => (s, [])
  | e :: es =>
    let (s1, r) := kernelStep s e
    let (s2, rs) := kernelRun s1 es
    (s2, r :: rs)

/-- Inserting a refused event only inserts its error in the result list.
Even an arbitrary continuation observes exactly the same state. -/
theorem kernelRun_cons_error {s next : KernelState} {e : KernelEvent} {err : SysError}
    (run : kernelStep s e = (next, .error err)) (es : List KernelEvent) :
    kernelRun s (e :: es) = ((kernelRun s es).1, .error err :: (kernelRun s es).2) := by
  rw [kernelRun, run, kernelStep_error_preserves_state run]

end Aul4
end
