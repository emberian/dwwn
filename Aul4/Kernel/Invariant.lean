module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aul4.Kernel.Syscall

/-!
# The whole-kernel invariant

`KernelInvariant` is one predicate over one `KernelState`. It is not evaluated
by `kernelStep`; refusals come from the step's own guards.

Every conjunct quantifies over all objects of its kind:
* `cdt`: the allocation tree below the boot untyped region (`CdtInvariant`).
* `epochs`, `placed`: the capability derivation arena is upward only, hence
  acyclic, and every capability stored in any capability node names a slot of it.
* `endpoints`, `notifications`: every queue is duplicate free and every thread in
  it is a live thread whose own `wait` field names that queue. Since `wait` is a
  function of the thread, no thread is blocked in two places.
* `scheds`: for every scheduling context, the reply and donation invariant
  (`IpcInvariant`, which includes sporadic well-formedness of its refills), the
  owner runs on it, and every donor is blocked on its reply.
* `replyDisjoint`, `replyFresh`: reply objects belong to one context each and
  identifiers at or above `nextReply` are unused.
* `separated`: no thread is owned by two harts.
-/

public section
namespace Aul4

open Aurora.Core.Umem (Nib)
open Aurora.OS (CapNode16 CapTarget CapResolveResult SpaceBankTable SpaceBankEntry MembranePolicy
  DerivedCapEpoch EpochArena EpochSlot)

/-- Derivation slot named by a stored capability. -/
@[expose] def capEpoch : CapTarget → Option DerivedCapEpoch
  | .empty => none
  | .dataLeaf _ => none
  | .subNode _ e => some e
  | .cellEndpoint _ _ _ _ e => some e
  | .remoteMount _ _ _ _ e => some e
  | .soonMount _ _ _ _ e => some e
  | .mountStub _ _ _ _ e => some e

structure EpOk (s : KernelState) (e : ObjId) (q : EndpointQueueState) : Prop where
  wf : q.WellFormed
  nodup : q.waiters.Nodup
  recv : ∀ x ∈ q.recvWaiters, s.waitOf x = some (.recv e)
  send : ∀ x ∈ q.sendWaiters, s.waitOf x = some (.send e)

structure NtfnOk (s : KernelState) (n : ObjId) (o : NotificationObj) : Prop where
  nodup : o.waitQueue.Nodup
  wait : ∀ x ∈ o.waitQueue, s.waitOf x = some (.ntfn n)

structure SchedOk (s : KernelState) (sc : ObjId) (so : SchedObj) : Prop where
  ipc : IpcInvariant (s.ipcView so)
  owner : s.curScOf so.sc.owner = some (some sc)
  donors : ∀ d ∈ so.sc.donors, s.waitOf d = some (.reply sc) ∧ s.curScOf d = some none
  stack : ∀ id ∈ so.replyStack, id < s.nextReply

structure KernelInvariant (s : KernelState) : Prop where
  cdt : CdtInvariant s.root s.alloc
  epochs : Aurora.OS.EpochArenaUpwardOnly s.banks.epochs
  placed : ∀ n node i e, s.cnodes n = some node → capEpoch (node.slots i) = some e →
    (s.banks.epochs.slots e.slotIdx).isSome = true
  endpoints : ∀ e q, s.eps e = some q → EpOk s e q
  notifications : ∀ n o, s.ntfns n = some o → NtfnOk s n o
  scheds : ∀ sc so, s.scheds sc = some so → SchedOk s sc so
  replyDisjoint : ∀ a b sa sb, a ≠ b → s.scheds a = some sa → s.scheds b = some sb →
    ∀ id ∈ sa.replyStack, id ∉ sb.replyStack
  replyFresh : ∀ id, s.nextReply ≤ id → s.replies id = none
  separated : s.platform.smp.separated

/-! ### Thread updates -/

namespace KernelState

theorem tcbs_updTcb (s : KernelState) (t x : ThreadId) (f : Tcb → Tcb) :
    (s.updTcb t f).tcbs x = if x = t then (s.tcbs x).map f else s.tcbs x := rfl

theorem waitOf_updTcb_ne (s : KernelState) (t x : ThreadId) (f : Tcb → Tcb) (h : x ≠ t) :
    (s.updTcb t f).waitOf x = s.waitOf x := by
  rw [waitOf, waitOf, tcbs_updTcb, ite_eq_right h]

theorem curScOf_updTcb_ne (s : KernelState) (t x : ThreadId) (f : Tcb → Tcb) (h : x ≠ t) :
    (s.updTcb t f).curScOf x = s.curScOf x := by
  rw [curScOf, curScOf, tcbs_updTcb, ite_eq_right h]

theorem waitOf_updTcb_keep (s : KernelState) (t x : ThreadId) (f : Tcb → Tcb)
    (keep : ∀ c, (f c).wait = c.wait) : (s.updTcb t f).waitOf x = s.waitOf x := by
  rw [waitOf, waitOf, tcbs_updTcb]
  split
  · cases s.tcbs x with
    | none => rfl
    | some c => exact congrArg some (keep c)
  · rfl

theorem curScOf_updTcb_keep (s : KernelState) (t x : ThreadId) (f : Tcb → Tcb)
    (keep : ∀ c, (f c).curSc = c.curSc) : (s.updTcb t f).curScOf x = s.curScOf x := by
  rw [curScOf, curScOf, tcbs_updTcb]
  split
  · cases s.tcbs x with
    | none => rfl
    | some c => exact congrArg some (keep c)
  · rfl

theorem passive_updTcb (s : KernelState) (t : ThreadId) (f : Tcb → Tcb)
    (keep : ∀ c, (f c).passive = c.passive) : (s.updTcb t f).passive = s.passive := by
  funext x
  rw [passive, passive, tcbs_updTcb]
  by_cases h : x = t
  · rw [ite_eq_left h]
    cases s.tcbs x with
    | none => rfl
    | some c => exact keep c
  · rw [ite_eq_right h]

/-- After an update that sets `wait`, an existing thread waits where it was told. -/
theorem waitOf_updTcb_set (s : KernelState) (t : ThreadId) (f : Tcb → Tcb) (w w0 : ThreadWait)
    (set : ∀ c, (f c).wait = w) (live : s.waitOf t = some w0) :
    (s.updTcb t f).waitOf t = some w := by
  rw [waitOf, tcbs_updTcb, ite_eq_left rfl]
  rw [waitOf] at live
  cases h : s.tcbs t with
  | none => rw [h] at live; cases live
  | some c => exact congrArg some (set c)

theorem curScOf_updTcb_set (s : KernelState) (t : ThreadId) (f : Tcb → Tcb)
    (v : Option ObjId) (v0 : Option ObjId)
    (set : ∀ c, (f c).curSc = v) (live : s.curScOf t = some v0) :
    (s.updTcb t f).curScOf t = some v := by
  rw [curScOf, tcbs_updTcb, ite_eq_left rfl]
  rw [curScOf] at live
  cases h : s.tcbs t with
  | none => rw [h] at live; cases live
  | some c => exact congrArg some (set c)

end KernelState

/-! ### Frames for the per-object predicates -/

theorem EpOk.frame {s s' : KernelState} {e : ObjId} {q : EndpointQueueState} (h : EpOk s e q)
    (same : ∀ x ∈ q.waiters, s'.waitOf x = s.waitOf x) : EpOk s' e q :=
  ⟨h.wf, h.nodup,
    fun x hx => (same x (List.mem_append_right _ hx)).trans (h.recv x hx),
    fun x hx => (same x (List.mem_append_left _ hx)).trans (h.send x hx)⟩

theorem NtfnOk.frame {s s' : KernelState} {n : ObjId} {o : NotificationObj} (h : NtfnOk s n o)
    (same : ∀ x ∈ o.waitQueue, s'.waitOf x = s.waitOf x) : NtfnOk s' n o :=
  ⟨h.nodup, fun x hx => (same x hx).trans (h.wait x hx)⟩

theorem SchedOk.frame {s s' : KernelState} {sc : ObjId} {so : SchedObj} (h : SchedOk s sc so)
    (replies : ∀ id ∈ so.replyStack, s'.replies id = s.replies id)
    (passive : s'.passive = s.passive)
    (owner : s'.curScOf so.sc.owner = s.curScOf so.sc.owner)
    (donors : ∀ d ∈ so.sc.donors, s'.waitOf d = s.waitOf d ∧ s'.curScOf d = s.curScOf d)
    (next : s.nextReply ≤ s'.nextReply) : SchedOk s' sc so :=
  ⟨h.ipc.frame replies rfl passive rfl, owner.trans h.owner,
    fun d hd => ⟨(donors d hd).1.trans (h.donors d hd).1, (donors d hd).2.trans (h.donors d hd).2⟩,
    fun id hid => Nat.lt_of_lt_of_le (h.stack id hid) next⟩

/-- A state that differs only in fields the invariant does not read. -/
theorem KernelInvariant.of_same {s s' : KernelState} (h : KernelInvariant s)
    (tcbs : s'.tcbs = s.tcbs) (eps : s'.eps = s.eps) (ntfns : s'.ntfns = s.ntfns)
    (scheds : s'.scheds = s.scheds) (cnodes : s'.cnodes = s.cnodes) (root : s'.root = s.root)
    (alloc : s'.alloc = s.alloc) (epochs : s'.banks.epochs = s.banks.epochs)
    (replies : s'.replies = s.replies) (nextReply : s'.nextReply = s.nextReply)
    (smp : s'.platform.smp.separated) : KernelInvariant s' := by
  have wait : ∀ x, s'.waitOf x = s.waitOf x := fun x => by
    rw [KernelState.waitOf, KernelState.waitOf, tcbs]
  have cur : ∀ x, s'.curScOf x = s.curScOf x := fun x => by
    rw [KernelState.curScOf, KernelState.curScOf, tcbs]
  have pas : s'.passive = s.passive := by
    funext x
    rw [KernelState.passive, KernelState.passive, tcbs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, smp⟩
  · rw [root, alloc]; exact h.cdt
  · rw [epochs]; exact h.epochs
  · intro n node i e hn he
    rw [epochs]
    rw [cnodes] at hn
    exact h.placed n node i e hn he
  · intro e q he
    rw [eps] at he
    exact (h.endpoints e q he).frame (fun x _ => wait x)
  · intro n o hn
    rw [ntfns] at hn
    exact (h.notifications n o hn).frame (fun x _ => wait x)
  · intro sc so hs
    rw [scheds] at hs
    exact (h.scheds sc so hs).frame (fun id _ => by rw [replies]) pas (cur _)
      (fun d _ => ⟨wait d, cur d⟩) (Nat.le_of_eq nextReply.symm)
  · intro a b sa sb ne ha hb
    rw [scheds] at ha hb
    exact h.replyDisjoint a b sa sb ne ha hb
  · intro id hid
    rw [replies]
    rw [nextReply] at hid
    exact h.replyFresh id hid

end Aul4
end
