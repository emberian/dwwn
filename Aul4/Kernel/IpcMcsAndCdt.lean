module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.OS.SchedCtx
public import Aul4.Kernel.Notification
public import Aul4.Translation.RadixWalk

public section
namespace Aul4
open Aurora.Core

/-- Endpoint wait-queue state enforcing the seL4 mutual-exclusion invariant: an endpoint is either
`.idle`, holds sleeping senders (`.sendQueue`), or holds sleeping receivers (`.recvQueue`), and
never simultaneously holds both. -/
inductive EndpointQueueState where
  | idle
  | sendQueue (waiters : List ThreadId)
  | recvQueue (waiters : List ThreadId)
  deriving DecidableEq, Repr, Inhabited

namespace EndpointQueueState

/-- Active sleeping sender queue (empty unless in `.sendQueue`). -/
@[expose] def sendWaiters : EndpointQueueState → List ThreadId
  | .sendQueue ws => ws
  | .idle | .recvQueue _ => []

/-- Active sleeping receiver queue (empty unless in `.recvQueue`). -/
@[expose] def recvWaiters : EndpointQueueState → List ThreadId
  | .recvQueue ws => ws
  | .idle | .sendQueue _ => []

/-- Canonical non-empty-queue well-formedness invariant on `EndpointQueueState`. -/
@[expose] def WellFormed : EndpointQueueState → Prop
  | .idle         => True
  | .sendQueue ws => ws ≠ []
  | .recvQueue ws => ws ≠ []

/-- Normalize a sender waiter list into a well-formed `EndpointQueueState`. -/
@[expose] def ofSendWaiters : List ThreadId → EndpointQueueState
  | [] => .idle
  | w :: ws => .sendQueue (w :: ws)

/-- Normalize a receiver waiter list into a well-formed `EndpointQueueState`. -/
@[expose] def ofRecvWaiters : List ThreadId → EndpointQueueState
  | [] => .idle
  | w :: ws => .recvQueue (w :: ws)

end EndpointQueueState

/-- Closed concrete witness establishing `EndpointQueueState.WellFormed`. -/
theorem endpointQueue_wellFormed_witness :
    EndpointQueueState.WellFormed (.recvQueue [1, 2]) := by
  intro h
  cases h

/-- **seL4 Endpoint Mutual-Exclusion Law (`endpointQueue_no_simultaneous_send_recv`):**
No endpoint state ever simultaneously holds sleeping senders and sleeping receivers. -/
theorem endpointQueue_no_simultaneous_send_recv (q : EndpointQueueState) :
    q.sendWaiters = [] ∨ q.recvWaiters = [] := by
  cases q with
  | idle => exact Or.inl rfl
  | sendQueue _ => exact Or.inr rfl
  | recvQueue _ => exact Or.inl rfl

@[expose] section
/-- Linear one-shot `ReplyCap` minted during an IPC Call/Rendezvous (`grade = .linExact`). -/
structure ReplyCap where
  replyId  : Nat
  caller   : ThreadId
  callee   : ThreadId
  grade    : FIPGrade
  consumed : Bool
  deriving DecidableEq, Repr, Inhabited

end

/-- Kernel-owned reply slots. Spent entries are tombstones, so an old ID
cannot become valid again when a value is copied or a call is replayed. -/
abbrev ReplyTable := Nat → Option ReplyCap

@[expose] def putReply (table : ReplyTable) (rc : ReplyCap) : ReplyTable :=
  fun id => if id = rc.replyId then some rc else table id

@[expose] def consumeReplyCap (table : ReplyTable) (rc : ReplyCap) (msg : List UInt64) :
    Option (ReplyTable × ThreadId × List UInt64) :=
  if table rc.replyId = some rc ∧ rc.grade = .linExact ∧ rc.consumed = false then
    some (putReply table { rc with consumed := true, grade := .zero }, rc.caller, msg)
  else none

theorem consumeReplyCap_at_most_once (table next : ReplyTable) (rc : ReplyCap) (target : ThreadId)
    (msg₁ msg₂ out : List UInt64)
    (hUse : consumeReplyCap table rc msg₁ = some (next, target, out)) :
    next rc.replyId = some { rc with consumed := true, grade := .zero } ∧
    target = rc.caller ∧ out = msg₁ ∧ consumeReplyCap next rc msg₂ = none ∧
    (¬ FIPGrade.SubFIP .zero .linExact ∧ ¬ FIPGrade.SubFIP .omega .linExact) := by
  unfold consumeReplyCap at hUse
  split at hUse
  · rename_i h
    cases hUse
    refine ⟨by simp [putReply], rfl, rfl, ?_, FIPGrade.linExact_neither_droppable_nor_duplicable.1,
      FIPGrade.linExact_neither_droppable_nor_duplicable.2.1⟩
    unfold consumeReplyCap
    split
    · rename_i bad
      have he := congrArg (Option.map ReplyCap.consumed) bad.1
      simp [putReply, h.2.2] at he
    · rfl
  · cases hUse

structure EndpointObj where
  epId : Nat
  queue : EndpointQueueState
  deriving DecidableEq, Repr, Inhabited

structure EndpointCap where
  epId : Nat
  badge : BitVec 64
  canWrite : Bool
  deriving DecidableEq, Repr


/-! ### 5.1 MCS `McsSchedCtx` Caller-to-Passive-Server Donation -/

/-- Ownership metadata wraps the OS refill queue. There is a single source of
truth for the active thread and its available budget. -/
structure McsSchedCtx where
  scId : Nat
  schedule : Aurora.OS.SchedCtx
  owner : ThreadId
  donors : List ThreadId
  grade : FIPGrade
  deriving DecidableEq, Repr, Inhabited

structure McsState where
  sc : McsSchedCtx
  passive : ThreadId → Bool

@[expose] def McsState.activeSc (st : McsState) (t : ThreadId) : Option Nat :=
  if t = st.sc.owner then some st.sc.scId else none

@[expose] def McsSingleOwnerAcyclic (st : McsState) : Prop :=
  (∀ t, st.activeSc t = some st.sc.scId ↔ t = st.sc.owner) ∧
  (st.sc.owner :: st.sc.donors).Nodup ∧
  st.passive st.sc.owner = !st.sc.donors.isEmpty ∧
  ∀ t ∈ st.sc.donors, st.activeSc t = none

@[expose] def sampleMcs : McsState :=
  ⟨⟨7, ⟨1000, 10000, 1, [⟨1000,0⟩], 0⟩, 1, [], .linExact⟩, fun t => t != 1⟩

private theorem activeSc_iff (st : McsState) (t : ThreadId) :
    st.activeSc t = some st.sc.scId ↔ t = st.sc.owner := by
  simp [McsState.activeSc]

theorem mcsSingleOwnerAcyclic_witness : McsSingleOwnerAcyclic sampleMcs :=
  ⟨activeSc_iff _, by decide, rfl, fun _ h => by cases h⟩

@[expose] def donateSchedCtxToPassiveServer (st : McsState) (caller server : ThreadId) :
    Option McsState :=
  if st.sc.owner = caller ∧ st.passive server = true ∧ server ∉ caller :: st.sc.donors then
    some { st with sc := { st.sc with owner := server, donors := caller :: st.sc.donors } }
  else none

@[expose] def returnDonatedSchedCtx (st : McsState) (server : ThreadId) : Option McsState :=
  match st.sc.donors with
  | [] => none
  | donor :: rest =>
    if st.sc.owner = server then
      some { st with sc := { st.sc with owner := donor, donors := rest } }
    else none

theorem mcsDonation_conserves_single_owner_and_acyclic
    (st st' : McsState) (caller server : ThreadId)
    (hInv : McsSingleOwnerAcyclic st)
    (hDonate : donateSchedCtxToPassiveServer st caller server = some st') :
    McsSingleOwnerAcyclic st' ∧ st'.sc.owner = server ∧
    st'.sc.donors = caller :: st.sc.donors ∧
    (∀ now, st'.sc.schedule.headRefill now = st.sc.schedule.headRefill now) ∧
    returnDonatedSchedCtx st' server = some st := by
  unfold donateSchedCtxToPassiveServer at hDonate
  split at hDonate
  · rename_i h
    obtain ⟨rfl, hp, hf⟩ := h
    cases hDonate
    refine ⟨⟨activeSc_iff _, List.nodup_cons.mpr ⟨hf, hInv.2.1⟩, hp, ?_⟩,
      rfl, rfl, fun _ => rfl, ?_⟩
    · intro t ht
      have hne : t ≠ server := by
        intro he
        subst t
        exact hf ht
      simp [McsState.activeSc, hne]
    · simp [returnDonatedSchedCtx]
  · cases hDonate

theorem nestedDonation_no_back_edge :
    let nested := (donateSchedCtxToPassiveServer sampleMcs 1 2).bind fun s =>
      donateSchedCtxToPassiveServer s 2 3
    (nested.map fun s => (s.sc.donors, (donateSchedCtxToPassiveServer s 3 2).isNone,
      ((returnDonatedSchedCtx s 3).bind fun t => returnDonatedSchedCtx t 2).map
        (fun t => t.sc.owner))) = some ([2,1], true, some 1) := by decide


/-- Admission reads the head receiver's current priority, never a cached
priority in a stale queue entry. Reply ids mirror the donation stack. -/
structure IpcKernel where
  replies : ReplyTable
  priority : ThreadId → Nat
  readyPriority : Nat
  mcs : McsState
  replyStack : List Nat

/-- No budget is supplied by the caller. The kernel debits the active SC
before transferring ownership. All refusals are pre-commit. -/
@[expose] def chargeAndDonate (m : McsState) (caller server now charge : Nat) :
    Option McsState :=
  if m.sc.grade = .linExact then
    match Aurora.OS.consumeWcet m.sc.schedule now charge with
    | none => none
    | some paid =>
      donateSchedCtxToPassiveServer { m with sc := { m.sc with schedule := paid } } caller server
  else none

theorem chargeAndDonate_sound {m m' : McsState} {caller server now cost : Nat}
    (run : chargeAndDonate m caller server now cost = some m') :
    Aurora.OS.consumeWcet m.sc.schedule now cost = some m'.sc.schedule ∧
    cost ≤ m.sc.schedule.headRefill now ∧
    m.sc.owner = caller ∧ m.passive server = true ∧ server ∉ caller :: m.sc.donors ∧
    m'.sc.owner = server ∧ m'.sc.donors = caller :: m.sc.donors ∧ m'.passive = m.passive ∧
    m'.sc.scId = m.sc.scId ∧ m'.sc.grade = .linExact := by
  unfold chargeAndDonate at run
  split at run
  · rename_i linear
    split at run
    · cases run
    · rename_i paid step
      unfold donateSchedCtxToPassiveServer at run
      split at run
      · rename_i ok
        cases run
        refine ⟨step, ?_, ok.1, ok.2.1, ok.2.2, rfl, rfl, rfl, rfl, linear⟩
        unfold Aurora.OS.consumeWcet at step
        split at step
        · assumption
        · cases step
      · cases run
  · cases run

@[expose] def maxFastpathRegs : Nat := 4
@[expose] def baseOverhead : Nat := 80
@[expose] def perRegCycles : Nat := 8

/-- One copy event per register, in delivery order. Costs are model parameters. -/
@[expose] def ipcCopyTrace (msg : List UInt64) : List (UInt64 × Nat) :=
  msg.map fun word => (word, perRegCycles)

@[expose] def ipcTraceCost (msg : List UInt64) : Nat :=
  baseOverhead + ((ipcCopyTrace msg).map Prod.snd).sum

@[expose] def ipcFastpathWcetCycles : Nat := baseOverhead + perRegCycles * maxFastpathRegs

theorem ipcTraceCost_exact (msg : List UInt64) :
    ipcTraceCost msg = baseOverhead + perRegCycles * msg.length ∧
    (ipcCopyTrace msg).map Prod.fst = msg := by
  unfold ipcTraceCost
  suffices ((ipcCopyTrace msg).map Prod.snd).sum = perRegCycles * msg.length ∧
      (ipcCopyTrace msg).map Prod.fst = msg from ⟨congrArg (baseOverhead + ·) this.1, this.2⟩
  induction msg with
  | nil => simp [ipcCopyTrace]
  | cons x xs ih =>
    change perRegCycles + ((ipcCopyTrace xs).map Prod.snd).sum =
      perRegCycles * (xs.length + 1) ∧ x :: (ipcCopyTrace xs).map Prod.fst = x :: xs
    rw [ih.1, ih.2, Nat.mul_succ, Nat.add_comm]
    exact ⟨rfl, rfl⟩

structure IpcFastpathOutcome where
  nextEndpoint : EndpointObj
  nextKernel : IpcKernel
  receiver : ThreadId
  deliveredBadge : BitVec 64
  deliveredMsg : List UInt64
  replyCap : ReplyCap
  cyclesCharged : Nat

-- The bounded drop guard precedes cost evaluation and register copying.
set_option backward.match.sparseCases false in
@[expose] def ipcFastpathRendezvous (st : IpcKernel) (ep : EndpointObj) (cap : EndpointCap)
    (sender : ThreadId) (msg : List UInt64) (now replyId : Nat) :
    Option IpcFastpathOutcome :=
  match ep.queue with
  | .recvQueue (receiver :: rest) =>
    if msg.drop maxFastpathRegs = [] ∧ cap.epId = ep.epId ∧ cap.canWrite = true ∧
        st.readyPriority ≤ st.priority receiver ∧ st.replies replyId = none then
      match chargeAndDonate st.mcs sender receiver now (ipcTraceCost msg) with
      | none => none
      | some mcs =>
        let rc : ReplyCap := ⟨replyId, sender, receiver, .linExact, false⟩
        some { nextEndpoint := { ep with queue := EndpointQueueState.ofRecvWaiters rest }
               nextKernel := { st with replies := putReply st.replies rc, mcs,
                                       replyStack := replyId :: st.replyStack }
               receiver, deliveredBadge := cap.badge
               deliveredMsg := (ipcCopyTrace msg).map Prod.fst
               replyCap := rc, cyclesCharged := ipcTraceCost msg }
    else none
  | _ => none

theorem ipcFastpathRendezvous_sound (st : IpcKernel) (ep : EndpointObj) (cap : EndpointCap)
    (sender : ThreadId) (msg : List UInt64) (now replyId : Nat) (out : IpcFastpathOutcome)
    (hRun : ipcFastpathRendezvous st ep cap sender msg now replyId = some out) :
    msg.length ≤ maxFastpathRegs ∧ out.cyclesCharged = baseOverhead + perRegCycles * msg.length ∧
    out.cyclesCharged ≤ st.mcs.sc.schedule.headRefill now ∧ out.cyclesCharged ≤ ipcFastpathWcetCycles ∧
    out.cyclesCharged < 120 ∧ cap.canWrite = true ∧ cap.epId = ep.epId ∧
    ep.queue.recvWaiters.head? = some out.receiver ∧ st.readyPriority ≤ st.priority out.receiver ∧
    out.nextEndpoint.queue.WellFormed ∧
    (out.nextEndpoint.queue.sendWaiters = [] ∨ out.nextEndpoint.queue.recvWaiters = []) ∧
    out.deliveredBadge = cap.badge ∧ out.deliveredMsg = msg ∧
    out.replyCap.grade = .linExact ∧ out.replyCap.consumed = false ∧
    out.replyCap.caller = sender ∧ out.nextKernel.replies replyId = some out.replyCap ∧
    Aurora.OS.consumeWcet st.mcs.sc.schedule now out.cyclesCharged =
      some out.nextKernel.mcs.sc.schedule ∧
    out.nextKernel.mcs.sc.owner = out.receiver ∧
    out.nextKernel.mcs.sc.donors = sender :: st.mcs.sc.donors := by
  unfold ipcFastpathRendezvous at hRun
  split at hRun
  · rename_i r rest hq
    split at hRun
    · rename_i ok
      split at hRun
      · cases hRun
      · rename_i mcs donate
        obtain ⟨hdrop, hep, hw, hp, _⟩ := ok
        obtain ⟨paid, hb, _, _, _, ho, donors, _⟩ := chargeAndDonate_sound donate
        have hn : msg.length ≤ maxFastpathRegs := List.drop_eq_nil_iff.mp hdrop
        cases hRun
        obtain ⟨hc, hd⟩ := ipcTraceCost_exact msg
        have bound : ipcTraceCost msg ≤ ipcFastpathWcetCycles := by
          rw [hc]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left perRegCycles hn) _
        refine ⟨hn, hc, hb, bound, Nat.lt_of_le_of_lt bound (by decide), hw, hep, ?_, hp,
          ?_, endpointQueue_no_simultaneous_send_recv _, rfl, hd, rfl, rfl, rfl, ?_, paid, ho, donors⟩
        · rw [hq]; rfl
        · cases rest with
          | nil => trivial
          | cons _ _ => intro h; cases h
        · simp [putReply]
    · cases hRun
  · cases hRun

/-- Pop only the reply at the top of the donation stack. Returning the SC
restores ownership without restoring any of the caller's spent cycles. -/
@[expose] def replyIpc (st : IpcKernel) (rc : ReplyCap) (msg : List UInt64) :
    Option (IpcKernel × ThreadId × List UInt64) :=
  match st.replyStack with
  | [] => none
  | id :: ids =>
    if id = rc.replyId ∧ st.mcs.sc.donors.head? = some rc.caller then
      match consumeReplyCap st.replies rc msg, returnDonatedSchedCtx st.mcs rc.callee with
      | some (table, target, words), some mcs =>
        some ({ st with replies := table, mcs, replyStack := ids }, target, words)
      | _, _ => none
    else none

theorem ipc_million_registers_rejected (st : IpcKernel) (ep : EndpointObj) (cap : EndpointCap)
    (sender now id : Nat) :
    ipcFastpathRendezvous st ep cap sender (List.replicate 1000000 0) now id = none := by
  generalize h : ipcFastpathRendezvous st ep cap sender (List.replicate 1000000 0) now id = result
  cases result with
  | none => rfl
  | some out =>
    have hn := (ipcFastpathRendezvous_sound _ _ _ _ _ _ _ _ h).1
    rw [List.length_replicate] at hn
    exact absurd hn (by decide)

theorem ipc_badge_priority_and_replay :
    let st : IpcKernel := ⟨fun _ => none, fun _ => 3, 3, sampleMcs, []⟩
    let ep : EndpointObj := ⟨1, .recvQueue [2]⟩
    let call := fun s w => ipcFastpathRendezvous s ep ⟨1, 42, w⟩ 1 [7,8] 0 9
    (call st false).isNone = true ∧
    (call { st with readyPriority := 4 } true).isNone = true ∧
    (call st true).bind (fun o =>
      (consumeReplyCap o.nextKernel.replies o.replyCap []).map fun r =>
        (o.deliveredBadge, (consumeReplyCap r.1 o.replyCap []).isNone,
          (call { st with replies := r.1 } true).isNone)) = some (42, true, true) := by
  decide

/-! ### 5.2 `UntypedCap` Watermark `retypeUntyped` & CDT Subtree `revokeUntypedChildren` -/

/-- Child capability carved from an `UntypedCap` CDT node. -/
structure UntypedChild where
  childId  : Nat
  parentId : Nat
  range    : PhysRange
  ancestors : List Nat := []
  isUntyped : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- `UntypedCap` physical watermark allocator tracking its CDT subtree `children`. -/
structure UntypedCap where
  capId     : Nat
  baseAddr  : Nat
  limitAddr : Nat
  watermark : Nat
  children  : List UntypedChild
  deriving DecidableEq, Repr, Inhabited

/-- Well-formedness of an `UntypedCap` CDT node: monotonic watermark inside `[baseAddr, limitAddr]`,
every carved child lies below `watermark`, and all children are pairwise physically disjoint. -/
@[expose] def UntypedWellFormed (u : UntypedCap) : Prop :=
  u.baseAddr ≤ u.watermark ∧
  u.watermark ≤ u.limitAddr ∧
  (∀ c : UntypedChild, c ∈ u.children →
    c.parentId = u.capId ∧ u.baseAddr ≤ c.range.base ∧ c.range.base + c.range.size ≤ u.watermark) ∧
  u.children.Pairwise (fun c₁ c₂ => PhysRange.Disjoint c₁.range c₂.range)

/-- Closed concrete witness establishing `UntypedWellFormed` for a fresh `64 KiB` untyped region. -/
theorem untypedWellFormed_witness :
    UntypedWellFormed
      { capId := 1, baseAddr := 0x100000, limitAddr := 0x110000,
        watermark := 0x100000, children := [] } :=
  ⟨Nat.le_refl _, by decide, (fun _ h => by cases h), List.Pairwise.nil⟩

/-- Linearly carve a typed child object of `size > 0` bytes from `u.watermark`, advancing
`watermark := u.watermark + size` when `u.watermark + size ≤ u.limitAddr`. -/
@[expose] def retypeUntyped (u : UntypedCap) (childId size : Nat) :
    Option (UntypedCap × UntypedChild) :=
  if 0 < size ∧ u.watermark + size ≤ u.limitAddr then
    let child : UntypedChild :=
      { childId := childId, parentId := u.capId, range := { base := u.watermark, size := size } }
    some ({ u with watermark := u.watermark + size, children := child :: u.children }, child)
  else
    none

/-- CDT subtree revocation resetting `u.children := []` and reclaiming full parent watermark capacity. -/
@[expose] def revokeUntypedChildren (u : UntypedCap) : UntypedCap :=
  { u with watermark := u.baseAddr, children := [] }

/-- **Watermark Retype Disjointness (`retypeUntyped_produces_disjoint_child_ranges`):**
Carving a child object from a well-formed `UntypedCap` preserves `UntypedWellFormed`, places the
new child strictly above all previously carved siblings (pairwise `PhysRange.Disjoint`), and keeps
`watermark ≤ limitAddr`. -/
theorem retypeUntyped_produces_disjoint_child_ranges
    (u u' : UntypedCap) (child : UntypedChild) (childId size : Nat)
    (hWf : UntypedWellFormed u)
    (hRet : retypeUntyped u childId size = some (u', child)) :
    UntypedWellFormed u' ∧
    u'.watermark = u.watermark + size ∧
    u'.watermark ≤ u'.limitAddr ∧
    (∀ old : UntypedChild, old ∈ u.children → PhysRange.Disjoint old.range child.range) := by
  unfold retypeUntyped at hRet
  if hCond : 0 < size ∧ u.watermark + size ≤ u.limitAddr then
    simp only [hCond] at hRet
    injection hRet with hPair
    have hu' : u' = { u with
        watermark := u.watermark + size
        children := { childId := childId, parentId := u.capId,
                      range := { base := u.watermark, size := size } } :: u.children } :=
      (congrArg Prod.fst hPair).symm
    have hCh : child = { childId := childId, parentId := u.capId,
                         range := { base := u.watermark, size := size } } :=
      (congrArg Prod.snd hPair).symm
    subst hu'; subst hCh
    rcases hWf with ⟨hBaseLe, hWmLe, hChildBounds, hPairwise⟩
    refine ⟨⟨?_, hCond.2, ?_, ?_⟩, rfl, hCond.2, ?_⟩
    · dsimp only; omega
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hOld
      · exact ⟨rfl, hBaseLe, Nat.le_refl _⟩
      · rcases hChildBounds c hOld with ⟨hPid, hB, hEnd⟩
        refine ⟨hPid, hB, ?_⟩
        dsimp only; omega
    · refine List.Pairwise.cons (fun old hOld => ?_) hPairwise
      rcases hChildBounds old hOld with ⟨_, _, hEnd⟩
      exact Or.inr hEnd
    · intro old hOld
      rcases hChildBounds old hOld with ⟨_, _, hEnd⟩
      exact Or.inl hEnd
  else
    simp only [hCond, ↓reduceIte] at hRet
    cases hRet

/-- **CDT Subtree Revocation Reclaims Full Parent Capacity (`revokeUntypedChildren_restores_full_capacity`):**
Revoking all CDT children of a well-formed `UntypedCap` preserves `UntypedWellFormed`, empties the
child list, and restores available capacity `limitAddr - watermark = limitAddr - baseAddr`. -/
theorem revokeUntypedChildren_restores_full_capacity (u : UntypedCap)
    (hWf : UntypedWellFormed u) :
    let u' := revokeUntypedChildren u
    UntypedWellFormed u' ∧
    u'.children = [] ∧
    u'.watermark = u'.baseAddr ∧
    u'.limitAddr - u'.watermark = u.limitAddr - u.baseAddr := by
  rcases hWf with ⟨hBaseLe, hWmLe, _, _⟩
  refine ⟨⟨Nat.le_refl _, Nat.le_trans hBaseLe hWmLe, (fun _ h => by cases h), List.Pairwise.nil⟩,
    rfl, rfl, rfl⟩

/-- The table stores all derived capabilities, including sub-untypeds. Each
entry caches the path above its immediate parent. Root cursors are retained
as allocation metadata, outside the derived capability table. -/
abbrev CapTable := List UntypedChild

@[expose] def UntypedChild.path (c : UntypedChild) := c.parentId :: c.ancestors

/-- Attach a freshly carved child to its live untyped parent. A derived
allocator cannot be used after its own table entry has been revoked. -/
@[expose] def carveInTable (table : CapTable) (root : UntypedCap)
    (parentId childId size : Nat) (asUntyped : Bool) : Option (UntypedCap × UntypedChild) := do
  guard (childId != root.capId && !(table.any fun c => c.childId == childId))
  let (cursor, ancestors) ←
    if parentId = root.capId then
      let direct := table.filter fun c => c.parentId == parentId
      let mark := direct.foldl (fun a c => max a (c.range.base + c.range.size)) root.watermark
      some ({ root with watermark := mark, children := direct }, [])
    else do
      let p ← table.find? (fun c => c.childId == parentId && c.isUntyped && c.path.contains root.capId)
      let direct := table.filter fun c => c.parentId == parentId
      let mark := direct.foldl (fun a c => max a (c.range.base + c.range.size)) p.range.base
      some (⟨parentId, p.range.base, p.range.base + p.range.size, mark, direct⟩, p.path)
  let (next, child) ← retypeUntyped cursor childId size
  let entry := { child with ancestors, isUntyped := asUntyped }
  return (next, entry)

/-- Klein §4 (2,3). Every derived capability intersecting the root is
reachable below it. Independent roots can share a table. -/
@[expose] def CdtCovers (u : UntypedCap) (table : CapTable) : Prop :=
  ∀ c ∈ table, u.capId ∉ c.path →
    c.range.base + c.range.size ≤ u.baseAddr ∨ u.limitAddr ≤ c.range.base

/-- Only publish a new entry whose path reaches this root. -/
@[expose] def retypeInTable (table : CapTable) (root : UntypedCap)
    (parentId childId size : Nat) (asUntyped : Bool) : Option (UntypedCap × CapTable) :=
  match carveInTable table root parentId childId size asUntyped with
  | none => none
  | some (next, entry) =>
    if root.capId ∈ entry.path then
      let direct := (entry :: table).filter fun c => c.parentId == root.capId
      let mark := if parentId = root.capId then next.watermark else root.watermark
      some ({ root with watermark := mark, children := direct }, entry :: table)
    else none

theorem retypeInTable_preserves_coverage (u v : UntypedCap) (t t' : CapTable)
    (parent child size : Nat) (sub : Bool) (h : CdtCovers u t)
    (hr : retypeInTable t u parent child size sub = some (v,t')) :
    CdtCovers v t' := by
  unfold retypeInTable at hr
  split at hr
  · cases hr
  · split at hr
    · rename_i hp
      cases hr
      intro c hc hn
      rcases List.mem_cons.mp hc with rfl | hold
      · exact False.elim (hn hp)
      · exact h c hold hn
    · cases hr

@[expose] def revokeUntyped (u : UntypedCap) (table : CapTable) : UntypedCap × CapTable :=
  (revokeUntypedChildren u, table.filter fun c => !c.path.contains u.capId)

theorem revokeUntyped_removes_descendants (u : UntypedCap) (table : CapTable)
    (c : UntypedChild) :
    c ∈ (revokeUntyped u table).2 ↔ c ∈ table ∧ u.capId ∉ c.path := by
  simp [revokeUntyped]

theorem revokeUntyped_no_live_overlap (u : UntypedCap) (table : CapTable)
    (h : CdtCovers u table) :
    ∀ c ∈ (revokeUntyped u table).2,
      c.range.base + c.range.size ≤ u.baseAddr ∨ u.limitAddr ≤ c.range.base := by
  intro c hc
  obtain ⟨hin, hn⟩ := (revokeUntyped_removes_descendants u table c).mp hc
  exact h c hin hn

@[expose] def sampleRoot : UntypedCap := ⟨1,0,4096,0,[]⟩

theorem cdtCovers_witness :
    CdtCovers sampleRoot [⟨2,1,⟨0,4096⟩,[],true⟩, ⟨3,2,⟨0,4096⟩,[1],false⟩,
      ⟨7,6,⟨4096,8⟩,[],false⟩] := by
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> decide

theorem staleRoot_cannot_reallocate :
    (retypeInTable [] sampleRoot 1 2 4096 true).bind (fun p =>
      retypeInTable p.2 sampleRoot 1 3 4096 false) = none := by decide

theorem revokeUntyped_child_frame_no_alias :
    let run := do
      let (u,t) ← retypeInTable [] sampleRoot 1 2 4096 true
      let (u,t) ← retypeInTable t u 2 3 4096 false
      let (r,t') := revokeUntyped u t
      let (_,after) ← retypeInTable t' r 1 4 4096 false
      return (t.map (·.childId), (retypeInTable t' r 2 5 8 false).isNone, after.map (·.childId))
    run = some ([3,2], true, [4]) := by decide


end Aul4
end
