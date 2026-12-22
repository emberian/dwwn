module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aul4.Kernel.IpcInvariant
public import Aul4.Kernel.CdtInvariant
public import Aul4.Kernel.SmpAndIommu
public import Aul4.Translation.MultiArchMmu
public import Aurora.OS.Kernel.CapSpace

/-!
# The kernel object store

One state holds every kernel object. Objects live in typed stores that share a
single identity space: an object identifier is allocated once, by `retype`, from
the counter `nextObj`, and is never reused. A capability names an object by that
identifier together with the interface key of the object's kind, so a capability
to a notification cannot be invoked as an endpoint.

A thread reaches an object only through `KernelState.lookupCap`, which resolves
a capability pointer in the capability space rooted at the thread's own
`cspaceRoot` using `Aurora.OS.resolveCap`. No system call takes a capability
value or a badge. The badge a receiver sees is the one recorded for the
derivation slot of the capability the sender's lookup returned.

Three derivation structures are kept, each for a different question.
* `root` and `alloc` are the allocation tree: which object was carved from which
  untyped region (`CdtInvariant`).
* `banks.epochs` is the capability derivation tree: which capability was minted
  from which (`EpochArenaUpwardOnly`).
* `banks.entries` mirrors the untyped regions as storage banks, so that
  `resolveCap` rejects a capability node whose region has been revoked without
  consulting the allocation table.
-/

public section
namespace Aul4

open Aurora.Core.Umem (Nib)
open Aurora.OS (CapNode16 CapTarget CapResolveResult SpaceBankTable SpaceBankEntry MembranePolicy
  DerivedCapEpoch EpochArena EpochSlot)
open Aurora.Prelude (Hash256)

abbrev ObjId := Nat

@[expose] section

/-- Kinds of object that `retype` creates. Threads and scheduling contexts are
provisioned at boot and are never deleted. -/
inductive ObjKind where
  | endpoint | notification | cnode | untyped
  deriving DecidableEq, Repr

end

/-- Interface key of a kernel object kind. A capability carries the key of the
kind it was created for, and every invocation compares it. -/
@[expose] def kernelVk : ObjKind → Hash256
  | .endpoint => ⟨0x61756c34, 1, 0, 0⟩
  | .notification => ⟨0x61756c34, 2, 0, 0⟩
  | .cnode => ⟨0x61756c34, 3, 0, 0⟩
  | .untyped => ⟨0x61756c34, 4, 0, 0⟩

theorem kernelVk_injective {a b : ObjKind} (h : kernelVk a = kernelVk b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd (congrArg Hash256.w1 h) (by decide)

@[expose] def rightSend : BitVec 16 := 1
@[expose] def rightRecv : BitVec 16 := 2
@[expose] def rightGrant : BitVec 16 := 4
@[expose] def rightManage : BitVec 16 := 8

/-- The membrane accumulated along a resolution grants every bit of `need`. -/
@[expose] def grants (m : MembranePolicy) (need : BitVec 16) : Bool :=
  (m.attenuateRights &&& need) == need

/-- Membrane at the root of every capability space. Resolution only attenuates it. -/
@[expose] def rootMembrane : MembranePolicy := .permissive (2 ^ 64)

@[expose] section

/-- Where a thread is blocked. A thread is in at most one place because this is
a function of the thread. -/
inductive ThreadWait where
  | ready
  | recv (ep : ObjId)
  | send (ep : ObjId)
  | ntfn (n : ObjId)
  | reply (sc : ObjId)
  deriving DecidableEq, Repr, Inhabited

end

structure Tcb where
  /-- Capability node at the root of this thread's capability space. -/
  cspaceRoot : ObjId
  /-- A passive thread runs only on a scheduling context donated by a caller. -/
  passive : Bool
  /-- Scheduling context the thread currently runs on. -/
  curSc : Option ObjId := none
  wait : ThreadWait := .ready
  boundNtfn : Option ObjId := none
  /-- Capability pointer, in this thread's own space, of its fault endpoint. -/
  faultHandler : List Nib := []
  asid : Nat := 0
  vmid : Nat := 0
  regs : List UInt64 := []
  badge : BitVec 64 := 0
  /-- Message and badge of a send that has not been received yet. -/
  outbox : List UInt64 := []
  outBadge : BitVec 64 := 0

/-- A scheduling context together with the reply objects of the calls made on it,
innermost first. -/
structure SchedObj where
  sc : McsSchedCtx
  replyStack : List Nat := []

/-- A guest exit as the trap stub records it. The monitor receives these four words. -/
structure VmTrap where
  htval : UInt64
  htinst : UInt64
  vsepc : UInt64
  scause : UInt64

@[expose] def VmTrap.words (t : VmTrap) : List UInt64 :=
  [t.htval, t.htinst, t.vsepc, t.scause]

/-- Guest world switch state and the lazily switched register banks. -/
structure VmContext where
  inVS : Bool := false
  guestRoots : Option (UInt64 × UInt64) := none
  guest : ThreadId := 0
  vmmSatp : UInt64 := 0
  satp : UInt64 := 0
  hgatp : UInt64 := 0
  vs : HwBankState (Fin 16 → UInt64) := ⟨.vcpu, none, fun _ => 0, fun _ _ => 0, 0⟩
  fp : HwBankState (Fin 32 → UInt64) := ⟨.fpu, none, fun _ => 0, fun _ _ => 0, 0⟩

/-- Leave the guest: park its translation roots and enter the monitor's space. -/
@[expose] def VmContext.exit (c : VmContext) : VmContext :=
  { c with guestRoots := some (c.satp, c.hgatp), inVS := false, hgatp := 0, satp := c.vmmSatp }

/-- A reply to the guest thread re-enters the guest on its parked roots. -/
@[expose] def VmContext.resume (c : VmContext) (target : ThreadId) : VmContext :=
  match c.guestRoots with
  | none => c
  | some (satp, hgatp) =>
    if target = c.guest then { c with inVS := true, satp, hgatp, guestRoots := none }
    else c

structure KernelState where
  tcbs : ObjId → Option Tcb
  eps : ObjId → Option EndpointQueueState
  ntfns : ObjId → Option NotificationObj
  scheds : ObjId → Option SchedObj
  cnodes : ObjId → Option CapNode16
  /-- Boot untyped region and the table of everything carved below it. -/
  root : UntypedCap
  alloc : CapTable
  /-- Storage banks (one per untyped region) and the capability derivation arena. -/
  banks : SpaceBankTable
  /-- Badge of each derivation slot, fixed when the slot is minted. -/
  badges : Nat → BitVec 64
  replies : ReplyTable
  nextReply : Nat
  nextObj : Nat
  nextEpoch : Nat
  now : Nat
  mem : PhysMem
  /-- Translation roots of each address space, by (ASID, VMID). -/
  spaces : Nat → Nat → Option (Nat × Nat)
  arch : NestedMmu := .riscv
  features : KernelFeatures := ⟨true, true, true, false, false⟩
  context : VmContext := {}
  platform : PlatformState := {}
  /-- The one Arm descriptor the kernel edits, and whether an edit still owes a
  completed invalidation. -/
  armDescriptor : Option Nat := none
  armNeedsFlush : Bool := false

/-- Replace the entry of a store at one identifier. -/
@[expose] def upd {α : Type} (m : Nat → Option α) (i : Nat) (v : α) : Nat → Option α :=
  fun j => if j = i then some v else m j

@[expose] def EndpointQueueState.waiters (q : EndpointQueueState) : List ThreadId :=
  q.sendWaiters ++ q.recvWaiters

/-- Remove one blocked receiver, as when a signal reaches a bound thread. -/
@[expose] def EndpointQueueState.dropRecv (q : EndpointQueueState) (w : ThreadId) :
    EndpointQueueState :=
  match q with
  | .recvQueue ws => .ofRecvWaiters (ws.filter fun x => x != w)
  | .idle => .idle
  | .sendQueue ws => .sendQueue ws

@[expose] def setSlot (n : CapNode16) (i : Nib) (c : CapTarget) : CapNode16 :=
  { n with slots := fun j => if j = i then c else n.slots j }

namespace KernelState

@[expose] def passive (s : KernelState) (t : ThreadId) : Bool :=
  match s.tcbs t with
  | some c => c.passive
  | none => false

@[expose] def waitOf (s : KernelState) (t : ThreadId) : Option ThreadWait :=
  (s.tcbs t).map (·.wait)

@[expose] def curScOf (s : KernelState) (t : ThreadId) : Option (Option ObjId) :=
  (s.tcbs t).map (·.curSc)

/-- Change fields of an existing thread. Threads are never created or removed. -/
@[expose] def updTcb (s : KernelState) (t : ThreadId) (f : Tcb → Tcb) : KernelState :=
  { s with tcbs := fun i => if i = t then (s.tcbs i).map f else s.tcbs i }

/-- The reply and donation record of one scheduling context, in the form the
per-object lemmas of `IpcInvariant` are stated over. -/
@[expose] def ipcView (s : KernelState) (so : SchedObj) : IpcKernel :=
  ⟨s.replies, fun _ => 0, 0, ⟨so.sc, s.passive⟩, so.replyStack⟩

@[expose] def bankGen (s : KernelState) (b : Nat) : Nat :=
  ((s.banks.entries b).map (·.generation)).getD 0

/-- Direct switch of hart zero from one thread to another on a call or reply. -/
@[expose] def transfer (s : KernelState) (fromThread toThread : ThreadId) : Option SmpState :=
  if s.features.smp then s.platform.smp.handoff fromThread toThread
  else some s.platform.smp

@[expose] def acceptsPlatform (s : KernelState) : PlatformAction → Bool
  | .enqueue _ t => s.waitOf t == some .ready
  | _ => true

/-- The range misses the boot untyped region. Everything carved from that region
is a kernel object, so neither a page table nor a mapped page may touch it. -/
@[expose] def outsideUntyped (s : KernelState) (base size : Nat) : Bool :=
  decide (base + size ≤ s.root.baseAddr ∨ s.root.limitAddr ≤ base)

/-- Page-table memory as a walker sees it: words in the untyped region and in
frames owned by a device read as invalid entries. -/
@[expose] def tableMem (s : KernelState) : PhysMem :=
  fun a => if s.outsideUntyped a 8 then s.platform.iommu.tableMem s.mem a else 0

/-- Translate in the address space of one thread. -/
@[expose] def translate (s : KernelState) (tcb : Tcb) (va : Nat) (access : PageAccess) :
    Option (Nat × PageTranslation) :=
  match s.spaces tcb.asid tcb.vmid with
  | none => none
  | some (vsRoot, gRoot) =>
    (walkTwoStage { s.arch.vsSpec with access } s.arch.gSpec vsRoot gRoot s.tableMem va).filter
      (fun hit => s.outsideUntyped hit.2.physPageBase 4096)

/-- A hart walks only for the thread it is running, and not while an
invalidation is outstanding. -/
@[expose] def walkEnabled (s : KernelState) (t : ThreadId) (hart : Nat) : Bool :=
  if s.features.smp then
    s.platform.smp.canWalk hart &&
      (if ok : hart < s.platform.smp.numHarts then
        (s.platform.smp.hart ⟨hart, ok⟩).current == some t else false)
  else hart == 0

/-- One step of break-before-make on the Arm descriptor. The caller cannot
reset the pending invalidation: completing it needs the shootdown to have
finished on every running hart. -/
@[expose] def editDescriptor (s : KernelState) (op : ArmEdit) : Option (PhysMem × Bool × Bool) := do
  let addr ← s.armDescriptor
  guard (s.arch == .arm && addr % 8 == 0 && s.outsideUntyped addr 8 &&
         (s.platform.iommu.owner (addr / 4096)).isNone)
  let done := match op with
    | .tlbiComplete => true
    | .invalidate | .install _ => false
  guard (!s.features.smp ||
    (if done then s.platform.smp.canRecycle else !s.platform.smp.pending))
  let (mem, pending) ← armEditPte s.mem addr s.armNeedsFlush op
  return (mem, pending, if done then false else s.platform.smp.pending)

end KernelState

/-- What a capability pointer resolved to: the object, its interface key, the
membrane accumulated along the path, and the derivation slot. -/
structure ResolvedCap where
  vk : Hash256
  obj : ObjId
  membrane : MembranePolicy
  epoch : DerivedCapEpoch

/-- Bound on capability nodes traversed by one lookup. -/
@[expose] def cspaceHops : Nat := 16

/-- Resolve `cptr` in the capability space of thread `t`. The pointer must be
consumed exactly. Every node on the path must belong to a live bank generation
and every capability on it to a live derivation epoch. -/
@[expose] def KernelState.lookupCap (s : KernelState) (t : ThreadId) (cptr : List Nib) :
    Option ResolvedCap :=
  match s.tcbs t with
  | none => none
  | some tcb =>
    match Aurora.OS.resolveCap s.banks s.cnodes rootMembrane cspaceHops tcb.cspaceRoot cptr with
    | .endpoint vk id _ [] m e => some ⟨vk, id, m, e⟩
    | _ => none

/-- Lookup for an invocation: the capability must be of the requested kind and
its membrane must grant the rights the operation needs. -/
@[expose] def KernelState.lookupObj (s : KernelState) (t : ThreadId) (cptr : List Nib)
    (kind : ObjKind) (need : BitVec 16) : Option ResolvedCap :=
  match s.lookupCap t cptr with
  | none => none
  | some c => if c.vk = kernelVk kind ∧ grants c.membrane need = true then some c else none

theorem KernelState.lookupObj_some {s : KernelState} {t : ThreadId} {cptr : List Nib}
    {kind : ObjKind} {need : BitVec 16} {c : ResolvedCap}
    (h : s.lookupObj t cptr kind need = some c) :
    s.lookupCap t cptr = some c ∧ c.vk = kernelVk kind ∧ grants c.membrane need = true := by
  unfold KernelState.lookupObj at h
  split at h
  · cases h
  · rename_i found eq
    split at h
    · rename_i ok
      cases h
      exact ⟨eq, ok.1, ok.2⟩
    · cases h

end Aul4
end
