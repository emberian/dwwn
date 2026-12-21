module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aul4.Kernel.IpcMcsAndCdt

public section
namespace Aul4

/-- Each donation corresponds to exactly one active linear reply in the
kernel table. The base owner is active, all intermediate servers passive. -/
inductive ReplyChain (table : ReplyTable) (passive : ThreadId → Bool) :
    ThreadId → List ThreadId → List Nat → Prop where
  | base {owner} (active : passive owner = false) :
      ReplyChain table passive owner [] []
  | push {id ids caller server donors}
      (waits : passive server = true) (fresh : id ∉ ids)
      (live : table id = some ⟨id, caller, server, .linExact, false⟩)
      (tail : ReplyChain table passive caller donors ids) :
      ReplyChain table passive server (caller :: donors) (id :: ids)

namespace ReplyChain

theorem frame {a b : ReplyTable} {p : ThreadId → Bool} {o ds ids}
    (chain : ReplyChain a p o ds ids) (agree : ∀ i ∈ ids, b i = a i) :
    ReplyChain b p o ds ids := by
  induction chain with
  | base h => exact .base h
  | push hp fresh live _ ih =>
    exact .push hp fresh ((agree _ List.mem_cons_self).trans live)
      (ih fun i hi => agree i (List.mem_cons_of_mem _ hi))

theorem excludes {a : ReplyTable} {p : ThreadId → Bool} {o ds ids id}
    (chain : ReplyChain a p o ds ids) (empty : a id = none) : id ∉ ids := by
  induction chain with
  | base => exact List.not_mem_nil
  | push _ _ live _ ih =>
    intro mem
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [empty] at live
      cases live
    · exact ih mem

end ReplyChain

structure IpcInvariant (k : IpcKernel) : Prop where
  linear : k.mcs.sc.grade = .linExact
  budget : Aurora.OS.SchedCtxWellFormed k.mcs.sc.schedule
  owners : (k.mcs.sc.owner :: k.mcs.sc.donors).Nodup
  chain : ReplyChain k.replies k.mcs.passive k.mcs.sc.owner k.mcs.sc.donors k.replyStack

theorem IpcInvariant.singleOwner {k : IpcKernel} (ok : IpcInvariant k) :
    McsSingleOwnerAcyclic k.mcs := by
  refine ⟨fun t => by simp [McsState.activeSc], ok.owners, ?_, ?_⟩
  · generalize h : k.mcs.sc.donors = ds
    have chain := ok.chain
    rw [h] at chain
    generalize k.replyStack = ids at chain
    cases chain with
    | base active => exact active
    | push passive _ _ _ => exact passive
  · intro t mem
    have ne : t ≠ k.mcs.sc.owner := by
      intro eq
      exact (List.nodup_cons.mp ok.owners).1 (eq ▸ mem)
    simp [McsState.activeSc, ne]

set_option backward.match.sparseCases false in
/-- Reference delivery admits a buffer beyond the four inline registers.
The scheduler sees the logical copy cost for both implementations. -/
@[expose] def ipcSlowRendezvous (st : IpcKernel) (ep : EndpointObj) (cap : EndpointCap)
    (sender : ThreadId) (msg : List UInt64) (now replyId : Nat) :
    Option IpcFastpathOutcome :=
  match ep.queue with
  | .recvQueue (receiver :: rest) =>
    if cap.epId = ep.epId ∧ cap.canWrite = true ∧ st.readyPriority ≤ st.priority receiver ∧
        st.replies replyId = none then
      match chargeAndDonate st.mcs sender receiver now (ipcTraceCost msg) with
      | none => none
      | some mcs =>
        let rc : ReplyCap := ⟨replyId, sender, receiver, .linExact, false⟩
        some { nextEndpoint := { ep with queue := EndpointQueueState.ofRecvWaiters rest }
               nextKernel := { st with replies := putReply st.replies rc, mcs,
                                       replyStack := replyId :: st.replyStack }
               receiver, deliveredBadge := cap.badge, deliveredMsg := msg
               replyCap := rc, cyclesCharged := ipcTraceCost msg }
    else none
  | _ => none

theorem ipcFastpath_refines_slowpath {k : IpcKernel} {e : EndpointObj} {cap : EndpointCap}
    {caller msg now id} {out : IpcFastpathOutcome}
    (run : ipcFastpathRendezvous k e cap caller msg now id = some out) :
    ipcSlowRendezvous k e cap caller msg now id = some out := by
  have small := (ipcFastpathRendezvous_sound _ _ _ _ _ _ _ _ run).1
  have drop := List.drop_eq_nil_iff.mpr small
  unfold ipcFastpathRendezvous at run
  unfold ipcSlowRendezvous
  simp only [drop, eq_self, true_and, (ipcTraceCost_exact msg).2] at run
  exact run

theorem IpcInvariant.callSlow {k : IpcKernel} {e : EndpointObj} {cap : EndpointCap}
    {caller msg now id} {out : IpcFastpathOutcome} (ok : IpcInvariant k)
    (run : ipcSlowRendezvous k e cap caller msg now id = some out) :
    IpcInvariant out.nextKernel ∧ out.nextEndpoint.queue.WellFormed ∧
    out.nextKernel.mcs.sc.schedule.headRefill now + out.cyclesCharged ≤
      k.mcs.sc.schedule.headRefill now ∧
    out.nextEndpoint.queue.recvWaiters = e.queue.recvWaiters.tail ∧
    out.nextEndpoint.queue.sendWaiters = [] ∧
    out.nextKernel.mcs.sc.donors = caller :: k.mcs.sc.donors ∧
    Aurora.OS.consumeWcet k.mcs.sc.schedule now (ipcTraceCost msg) =
      some out.nextKernel.mcs.sc.schedule := by
  unfold ipcSlowRendezvous at run
  split at run
  · rename_i server rest queue
    split at run
    · rename_i valid
      split at run
      · cases run
      · rename_i next step
        cases run
        obtain ⟨paid, _, own, passive, newOwner, serverEq, donors, same, _, linear⟩ :=
          chargeAndDonate_sound step
        have fresh := ok.chain.excludes valid.2.2.2
        have budget := (Aurora.OS.consumeWcet_total_Replenished_le_budgetB _ _ _ _ ok.budget paid).2.2
        refine ⟨⟨linear, budget, ?_, ?_⟩, ?_, Aurora.OS.consumeWcet_debits_eligible ok.budget paid, ?_, ?_, donors, paid⟩
        · change (next.sc.owner :: next.sc.donors).Nodup
          rw [serverEq, donors, ← own]
          exact List.nodup_cons.mpr ⟨own.symm ▸ newOwner, ok.owners⟩
        · dsimp only
          rw [serverEq, donors, same, ← own]
          refine .push passive fresh (by simp [putReply]) (ok.chain.frame ?_)
          intro i hi
          have ne : i ≠ id := fun h => fresh (h ▸ hi)
          simp [putReply, ne]
        · cases rest with
          | nil => trivial
          | cons _ _ => intro h; cases h
        · rw [queue]
          cases rest <;> rfl
        · cases rest <;> rfl
    · cases run
  · cases run

theorem IpcInvariant.call {k : IpcKernel} {e : EndpointObj} {cap : EndpointCap}
    {caller msg now id} {out : IpcFastpathOutcome} (ok : IpcInvariant k)
    (run : ipcFastpathRendezvous k e cap caller msg now id = some out) :
    IpcInvariant out.nextKernel ∧ out.nextEndpoint.queue.WellFormed ∧
    out.nextKernel.mcs.sc.schedule.headRefill now + out.cyclesCharged ≤
      k.mcs.sc.schedule.headRefill now ∧
    out.nextEndpoint.queue.recvWaiters = e.queue.recvWaiters.tail ∧
    out.nextEndpoint.queue.sendWaiters = [] ∧
    out.nextKernel.mcs.sc.donors = caller :: k.mcs.sc.donors ∧
    Aurora.OS.consumeWcet k.mcs.sc.schedule now (ipcTraceCost msg) =
      some out.nextKernel.mcs.sc.schedule :=
  ok.callSlow (ipcFastpath_refines_slowpath run)

theorem IpcInvariant.reply {k next : IpcKernel} {rc : ReplyCap} {msg target words}
    (ok : IpcInvariant k) (run : replyIpc k rc msg = some (next, target, words)) :
    IpcInvariant next ∧ next.mcs.sc.schedule = k.mcs.sc.schedule ∧
      next.mcs.sc.donors = k.mcs.sc.donors.tail ∧
      next.mcs.sc.owner = target ∧ target = rc.caller ∧ words = msg ∧
      consumeReplyCap next.replies rc msg = none := by
  unfold replyIpc at run
  split at run
  · cases run
  · rename_i id ids stack
    split at run
    · rename_i top
      split at run
      · rename_i saved toThread payload mcs use ret
        obtain ⟨spent, targetEq, wordsEq, once, _⟩ :=
          consumeReplyCap_at_most_once _ _ _ _ _ msg _ use
        unfold returnDonatedSchedCtx at ret
        split at ret
        · cases ret
        · rename_i donor rest ds
          split at ret
          · cases ret
            have chain := ok.chain
            have owners := ok.owners
            rw [ds, stack] at chain
            rw [ds] at owners
            obtain ⟨head, caller⟩ := top
            rw [ds] at caller
            have eq : donor = rc.caller := Option.some.inj caller
            cases run
            refine ⟨⟨ok.linear, ok.budget, (List.nodup_cons.mp owners).2, ?_⟩,
              rfl, (by rw [ds]; rfl), eq.trans targetEq.symm, targetEq, wordsEq, once⟩
            cases chain with
            | push _ fresh _ tail =>
              apply tail.frame
              intro i hi
              have ne : i ≠ rc.replyId := fun h => fresh ((h.trans head.symm) ▸ hi)
              unfold consumeReplyCap at use
              split at use
              · cases use
                simp [putReply, ne]
              · cases use
          · cases ret
      · cases run
    · cases run

/-- The invariant reads only the scheduling context, the reply table, the
passive flags and the reply stack. -/
theorem IpcInvariant.of_parts {k k' : IpcKernel} (ok : IpcInvariant k)
    (replies : k'.replies = k.replies) (sc : k'.mcs.sc = k.mcs.sc)
    (passive : k'.mcs.passive = k.mcs.passive) (stack : k'.replyStack = k.replyStack) :
    IpcInvariant k' := by
  obtain ⟨linear, budget, owners, chain⟩ := ok
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sc]; exact linear
  · rw [sc]; exact budget
  · rw [sc]; exact owners
  · rw [replies, passive, sc, stack]; exact chain

/-- A reply table that agrees on the live reply objects of this chain supports
the same invariant. Other scheduling contexts may use the rest of the table. -/
theorem IpcInvariant.frame {k k' : IpcKernel} (ok : IpcInvariant k)
    (replies : ∀ i ∈ k.replyStack, k'.replies i = k.replies i) (sc : k'.mcs.sc = k.mcs.sc)
    (passive : k'.mcs.passive = k.mcs.passive) (stack : k'.replyStack = k.replyStack) :
    IpcInvariant k' := by
  obtain ⟨linear, budget, owners, chain⟩ := ok
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sc]; exact linear
  · rw [sc]; exact budget
  · rw [sc]; exact owners
  · rw [passive, sc, stack]; exact chain.frame replies

/-- Everything a successful rendezvous determines. -/
theorem ipcSlowRendezvous_shape {k : IpcKernel} {e : EndpointObj} {cap : EndpointCap}
    {caller msg now id} {out : IpcFastpathOutcome}
    (run : ipcSlowRendezvous k e cap caller msg now id = some out) :
    ∃ rest, e.queue = .recvQueue (out.receiver :: rest) ∧
      out.nextEndpoint.queue = EndpointQueueState.ofRecvWaiters rest ∧
      k.replies id = none ∧
      out.nextKernel.replies = putReply k.replies ⟨id, caller, out.receiver, .linExact, false⟩ ∧
      out.nextKernel.replyStack = id :: k.replyStack ∧
      out.nextKernel.mcs.passive = k.mcs.passive ∧
      out.nextKernel.mcs.sc.owner = out.receiver ∧
      out.nextKernel.mcs.sc.donors = caller :: k.mcs.sc.donors ∧
      k.mcs.sc.owner = caller ∧ k.mcs.passive out.receiver = true ∧
      out.deliveredBadge = cap.badge ∧ out.deliveredMsg = msg ∧ cap.epId = e.epId ∧
      Aurora.OS.consumeWcet k.mcs.sc.schedule now (ipcTraceCost msg) =
        some out.nextKernel.mcs.sc.schedule := by
  unfold ipcSlowRendezvous at run
  split at run
  · rename_i server rest queue
    split at run
    · rename_i valid
      split at run
      · cases run
      · rename_i next step
        cases run
        obtain ⟨paid, _, own, passive, _, serverEq, donors, same, _, _⟩ :=
          chargeAndDonate_sound step
        exact ⟨rest, queue, rfl, valid.2.2.2, rfl, rfl, same, serverEq, donors, own, passive,
          rfl, rfl, valid.1, paid⟩
    · cases run
  · cases run

/-- Everything a successful reply determines. -/
theorem replyIpc_shape {k next : IpcKernel} {rc : ReplyCap} {msg target words}
    (run : replyIpc k rc msg = some (next, target, words)) :
    ∃ ids rest, k.replyStack = rc.replyId :: ids ∧ k.mcs.sc.donors = rc.caller :: rest ∧
      next.replyStack = ids ∧ next.mcs.passive = k.mcs.passive ∧
      next.replies = putReply k.replies { rc with consumed := true, grade := .zero } ∧
      k.replies rc.replyId = some rc ∧ k.mcs.sc.owner = rc.callee ∧
      next.mcs.sc.owner = rc.caller ∧ next.mcs.sc.donors = rest ∧
      target = rc.caller ∧ words = msg := by
  unfold replyIpc at run
  split at run
  · cases run
  · rename_i id ids stack
    split at run
    · rename_i top
      split at run
      · rename_i saved toThread payload mcs use ret
        unfold consumeReplyCap at use
        split at use
        · rename_i live
          cases use
          unfold returnDonatedSchedCtx at ret
          split at ret
          · cases ret
          · rename_i donor rest ds
            split at ret
            · rename_i own
              cases ret
              cases run
              obtain ⟨head, caller⟩ := top
              rw [ds] at caller
              have eq : donor = rc.caller := Option.some.inj caller
              subst eq
              exact ⟨ids, rest, by rw [stack, head], ds, rfl, rfl, rfl, live.1, own, rfl, rfl,
                rfl, rfl⟩
            · cases ret
        · cases use
      · cases run
    · cases run

@[expose] def sampleIpc : IpcKernel :=
  ⟨fun _ => none, fun _ => 3, 3, sampleMcs, []⟩

theorem sampleReplyChain_witness :
    ReplyChain (putReply sampleIpc.replies ⟨11,1,2,.linExact,false⟩)
      sampleIpc.mcs.passive 2 [1] [11] :=
  .push rfl List.not_mem_nil rfl (.base rfl)

theorem sampleIpc_invariant : IpcInvariant sampleIpc :=
  ⟨rfl, ⟨by decide, by decide, by decide, by decide⟩, by decide, .base rfl⟩

end Aul4
end
