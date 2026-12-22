module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aul4.Kernel.Preservation

/-!
# Processor time over a whole run

A successful call, or a guest trap forwarded as a call, is the only event that
charges a scheduling context, and it charges the context its caller runs on.
`kernelRun_slidingWindow` bounds what any one context is charged in any window
of its period, over every run, however the context is donated and returned.
-/

public section
namespace Aul4

open Aurora.Core.Umem (Nib)

/-- The context thread `t` runs on, if the result reports a delivered call. -/
@[expose] def callCharge (s : KernelState) (sc : ObjId) (t : ThreadId) (msg : List UInt64)
    (r : SysResult) : Option (Nat × Nat) :=
  match r with
  | .delivered _ _ _ =>
    if s.curScOf t = some (some sc) then some (s.now, ipcTraceCost msg) else none
  | _ => none

/-- The time and amount one event charges to context `sc`. -/
@[expose] def chargeOf (s : KernelState) (sc : ObjId) (e : KernelEvent) : Option (Nat × Nat) :=
  match e with
  | .syscall t (.call _ msg) => callCharge s sc t msg (kernelStep s e).2
  | .vmExit t trap => callCharge s sc t trap.words (kernelStep s e).2
  | _ => none

/-- Everything a run charges to context `sc`, in order. -/
@[expose] def chargesOf (s : KernelState) (sc : ObjId) : List KernelEvent → List (Nat × Nat)
  | [] => []
  | e :: es => (chargeOf s sc e).toList ++ chargesOf (kernelStep s e).1 sc es

/-- What one event does to the schedule of a context that exists. -/
structure ScheduleStep (s next : KernelState) (sc : ObjId) (so : SchedObj)
    (debit : Option (Nat × Nat)) : Prop where
  clock : s.now ≤ next.now
  kept : ∃ so', next.scheds sc = some so' ∧
    match debit with
    | none => so'.sc.schedule = so.sc.schedule
    | some (at_, amount) => at_ = s.now ∧
        Aurora.OS.consumeWcet so.sc.schedule at_ amount = some so'.sc.schedule

theorem ScheduleStep.of_same {s next : KernelState} {sc : ObjId} {so : SchedObj}
    (hs : s.scheds sc = some so) (clock : s.now ≤ next.now) (same : next.scheds = s.scheds) :
    ScheduleStep s next sc so none :=
  ⟨clock, so, (congrFun same sc).trans hs, rfl⟩

private theorem curSc_some {s : KernelState} {t : ThreadId} {tcb : Tcb} {i : ObjId} {o : SchedObj}
    (ht : s.tcbs t = some tcb)
    (h : tcb.curSc.bind (fun sc => (s.scheds sc).map (fun so => (sc, so))) = some (i, o)) :
    s.curScOf t = some (some i) ∧ s.scheds i = some o := by
  obtain ⟨j, hj, hm⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨x, hx, eq⟩ := Option.map_eq_some_iff.mp hm
  cases eq
  exact ⟨by rw [KernelState.curScOf, ht]; exact congrArg some hj, hx⟩

theorem sysCall_schedule {s : KernelState} {t : ThreadId} {tcb : Tcb} (exit : Bool)
    (cptr : List Nib) (msg : List UInt64) (ht : s.tcbs t = some tcb) {sc : ObjId} {so : SchedObj}
    (hs : s.scheds sc = some so) :
    ScheduleStep s (sysCall s t tcb exit cptr msg).1 sc so
      (callCharge s sc t msg (sysCall s t tcb exit cptr msg).2) := by
  have idle : ScheduleStep s s sc so none := .of_same hs (Nat.le_refl _) rfl
  unfold sysCall
  split
  · exact idle
  · split
    · exact idle
    · split
      · exact idle
      · rename_i i o found
        obtain ⟨cur, ho⟩ := curSc_some ht found
        split
        · split
          · exact idle
          · rename_i out run
            split
            · exact idle
            · split
              · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, paid⟩ :=
                  ipcRendezvous_shape run
                refine ⟨Nat.le_refl _, ?_⟩
                show ∃ so', upd s.scheds i ⟨out.nextKernel.mcs.sc, out.nextKernel.replyStack⟩ sc =
                  some so' ∧ _
                unfold callCharge
                dsimp only
                rw [cur]
                by_cases eq : sc = i
                · subst eq
                  rw [ho] at hs
                  cases hs
                  rw [ite_eq_left rfl]
                  exact ⟨_, upd_same _ _ _, rfl, paid⟩
                · rw [ite_eq_right (fun h => eq (Option.some.inj (Option.some.inj h)).symm)]
                  exact ⟨so, (upd_other _ _ _ _ eq).trans hs, rfl⟩
              · exact idle
        · exact idle

private theorem replyIpc_schedule {k next : IpcKernel} {rc : ReplyCap} {msg target words}
    (run : replyIpc k rc msg = some (next, target, words)) :
    next.mcs.sc.schedule = k.mcs.sc.schedule := by
  unfold replyIpc at run
  split at run
  · cases run
  · split at run
    · split at run
      · rename_i ret
        cases run
        unfold returnDonatedSchedCtx at ret
        split at ret
        · cases ret
        · split at ret <;> cases ret
          rfl
      · cases run
    · cases run

theorem sysReply_schedule {s : KernelState} {t : ThreadId} {tcb : Tcb} (msg : List UInt64)
    (ht : s.tcbs t = some tcb) {sc : ObjId} {so : SchedObj} (hs : s.scheds sc = some so) :
    ScheduleStep s (sysReply s t tcb msg).1 sc so none := by
  have idle : ScheduleStep s s sc so none := .of_same hs (Nat.le_refl _) rfl
  unfold sysReply
  split
  · exact idle
  · rename_i i o found
    obtain ⟨_, ho⟩ := curSc_some ht found
    split
    · exact idle
    · split
      · split
        · exact idle
        · rename_i k _ _ run
          split
          · exact idle
          · refine ⟨Nat.le_refl _, ?_⟩
            show ∃ so', upd s.scheds i ⟨k.mcs.sc, k.replyStack⟩ sc = some so' ∧ _
            by_cases eq : sc = i
            · subst eq
              rw [ho] at hs
              cases hs
              exact ⟨_, upd_same _ _ _, replyIpc_schedule run⟩
            · exact ⟨so, (upd_other _ _ _ _ eq).trans hs, rfl⟩
      · exact idle

theorem sysRecv_scheds (s : KernelState) (t : ThreadId) (tcb : Tcb) (cptr : List Nib) :
    (sysRecv s t tcb cptr).1.scheds = s.scheds ∧ (sysRecv s t tcb cptr).1.now = s.now := by
  unfold sysRecv
  repeat' (first | exact ⟨rfl, rfl⟩ | split)

/-- **One event, one context.** The clock never goes back, and the schedule of
an existing context is unchanged or is debited by exactly `chargeOf`. -/
theorem kernelStep_schedule (s : KernelState) (e : KernelEvent) {sc : ObjId} {so : SchedObj}
    (hs : s.scheds sc = some so) :
    ScheduleStep s (kernelStep s e).1 sc so (chargeOf s sc e) := by
  have idle : ScheduleStep s s sc so none := .of_same hs (Nat.le_refl _) rfl
  cases e with
  | vmExit t trap =>
    unfold chargeOf
    dsimp only
    rw [kernelStep]
    split
    · exact idle
    · rename_i tcb ht
      split
      · exact sysCall_schedule true _ _ ht hs
      · exact idle
  | useFpu t => rw [kernelStep]; split <;> exact .of_same hs (Nat.le_refl _) rfl
  | tick dt => exact .of_same hs (Nat.le_add_right _ _) rfl
  | platform a =>
    show ScheduleStep s (kernelStep s (.platform a)).1 sc so none
    rw [kernelStep]
    split
    · split <;> exact .of_same hs (Nat.le_refl _) rfl
    · exact idle
  | walk t va access hart =>
    show ScheduleStep s (kernelStep s (.walk t va access hart)).1 sc so none
    rw [kernelStep]
    split
    · exact idle
    · split <;> exact .of_same hs (Nat.le_refl _) rfl
  | armPte op =>
    show ScheduleStep s (kernelStep s (.armPte op)).1 sc so none
    rw [kernelStep]
    split <;> exact .of_same hs (Nat.le_refl _) rfl
  | syscall t call =>
    cases call with
    | call cptr msg =>
      unfold chargeOf
      dsimp only
      rw [kernelStep]
      split
      · exact idle
      · rename_i tcb ht
        split
        · exact sysCall_schedule false _ _ ht hs
        · exact idle
    | reply msg =>
      show ScheduleStep s (kernelStep s (.syscall t (.reply msg))).1 sc so none
      rw [kernelStep]
      split
      · exact idle
      · rename_i tcb ht
        split
        · exact sysReply_schedule msg ht hs
        · exact idle
    | replyRecv cptr msg =>
      show ScheduleStep s (kernelStep s (.syscall t (.replyRecv cptr msg))).1 sc so none
      rw [kernelStep]
      split
      · exact idle
      · rename_i tcb ht
        split
        · have h1 := sysReply_schedule msg ht hs
          rw [sysDispatch]
          generalize sysReply s t tcb msg = res at h1 ⊢
          rcases res with ⟨s1, r⟩
          cases r <;> try exact h1
          dsimp only
          split
          · rename_i tcb1 _
            split
            · obtain ⟨clock, so', hs', eq⟩ := h1
              obtain ⟨a, b⟩ := sysRecv_scheds s1 t tcb1 cptr
              exact ⟨b ▸ clock, so', (congrFun a sc).trans hs', eq⟩
            · exact h1
          · exact h1
        · exact idle
    | send cptr msg =>
      show ScheduleStep s (kernelStep s (.syscall t (.send cptr msg))).1 sc so none
      rw [kernelStep]
      split
      · exact idle
      · split
        · show ScheduleStep s (sysSend s t cptr msg).1 sc so none
          unfold sysSend
          repeat' (first | exact .of_same hs (Nat.le_refl _) rfl | split)
        · exact idle
    | recv cptr =>
      show ScheduleStep s (kernelStep s (.syscall t (.recv cptr))).1 sc so none
      rw [kernelStep]
      split
      · exact idle
      · rename_i tcb _
        split
        · obtain ⟨a, b⟩ := sysRecv_scheds s t tcb cptr
          exact .of_same hs (Nat.le_of_eq b.symm) a
        · exact idle
    | signal cptr =>
      show ScheduleStep s (kernelStep s (.syscall t (.signal cptr))).1 sc so none
      rw [kernelStep]
      split
      · exact idle
      · split
        · show ScheduleStep s (sysSignal s t cptr).1 sc so none
          unfold sysSignal
          dsimp only
          repeat' (first | exact .of_same hs (Nat.le_refl _) rfl | split)
        · exact idle
    | wait cptr =>
      show ScheduleStep s (kernelStep s (.syscall t (.wait cptr))).1 sc so none
      rw [kernelStep]
      split
      · exact idle
      · split
        · show ScheduleStep s (sysWait s t cptr).1 sc so none
          unfold sysWait
          repeat' (first | exact .of_same hs (Nat.le_refl _) rfl | split)
        · exact idle
    | retype untyped kind size dest =>
      show ScheduleStep s (kernelStep s (.syscall t (.retype untyped kind size dest))).1 sc so none
      rw [kernelStep]
      split
      · exact idle
      · split
        · show ScheduleStep s (sysRetype s t _ untyped kind size dest).1 sc so none
          unfold sysRetype
          repeat' (first | exact .of_same hs (Nat.le_refl _) rfl | split)
        · exact idle
    | mint src dest badge rights =>
      show ScheduleStep s (kernelStep s (.syscall t (.mint src dest badge rights))).1 sc so none
      rw [kernelStep]
      split
      · exact idle
      · split
        · show ScheduleStep s (sysMint s t _ src dest badge rights).1 sc so none
          unfold sysMint
          repeat' (first | exact .of_same hs (Nat.le_refl _) rfl | split)
        · exact idle
    | revoke slot =>
      show ScheduleStep s (kernelStep s (.syscall t (.revoke slot))).1 sc so none
      rw [kernelStep]
      split
      · exact idle
      · split
        · show ScheduleStep s (sysRevoke s t _ slot).1 sc so none
          unfold sysRevoke
          repeat' (first | exact .of_same hs (Nat.le_refl _) rfl | split)
        · exact idle

private theorem runWcetTrace_earlier {sc last : Aurora.OS.SchedCtx} {p q : Nat}
    {trace : List (Nat × Nat)} (le : p ≤ q)
    (run : Aurora.OS.runWcetTrace sc q trace = some last) :
    Aurora.OS.runWcetTrace sc p trace = some last := by
  cases trace with
  | nil => exact run
  | cons r tail =>
    unfold Aurora.OS.runWcetTrace at run ⊢
    split at run
    · rename_i later
      rw [ite_eq_left (Nat.le_trans le later)]
      exact run
    · cases run

/-- **Time isolation.** Over any run from a state that satisfies the kernel
invariant, the charges to one scheduling context are a trace its sporadic
server admits, ending in exactly the schedule the kernel holds, and in every
window of one period they total at most its budget. The adversary picks every
event, so this covers nested calls, replies, traps and any interleaving with
other contexts. -/
theorem kernelRun_slidingWindow {s : KernelState} (inv : KernelInvariant s)
    (events : List KernelEvent) {sc : ObjId} {so : SchedObj} (hs : s.scheds sc = some so)
    (start : Nat) :
    (∃ so', (kernelRun s events).1.scheds sc = some so' ∧
      Aurora.OS.runWcetTrace so.sc.schedule s.now (chargesOf s sc events) =
        some so'.sc.schedule) ∧
    Aurora.OS.windowWcet start (start + so.sc.schedule.periodT) (chargesOf s sc events) ≤
      so.sc.schedule.budgetB := by
  have account : ∀ (events : List KernelEvent) (s : KernelState) (so : SchedObj),
      s.scheds sc = some so →
      ∃ so', (kernelRun s events).1.scheds sc = some so' ∧
        Aurora.OS.runWcetTrace so.sc.schedule s.now (chargesOf s sc events) =
          some so'.sc.schedule := by
    intro events
    induction events with
    | nil => exact fun s so h => ⟨so, h, rfl⟩
    | cons e es ih =>
      intro s so h
      obtain ⟨clock, so1, h1, eq⟩ := kernelStep_schedule s e h
      obtain ⟨so2, h2, run⟩ := ih _ so1 h1
      refine ⟨so2, h2, ?_⟩
      unfold chargesOf
      cases hc : chargeOf s sc e with
      | none =>
        rw [hc] at eq
        have eq' : so1.sc.schedule = so.sc.schedule := eq
        rw [← eq']
        exact runWcetTrace_earlier clock run
      | some c =>
        obtain ⟨at_, amount⟩ := c
        rw [hc] at eq
        obtain ⟨now, paid⟩ : at_ = s.now ∧
          Aurora.OS.consumeWcet so.sc.schedule at_ amount = some so1.sc.schedule := eq
        subst now
        show Aurora.OS.runWcetTrace so.sc.schedule s.now
          ((s.now, amount) :: chargesOf (kernelStep s e).1 sc es) = _
        rw [Aurora.OS.runWcetTrace, ite_eq_left (Nat.le_refl _), paid]
        exact runWcetTrace_earlier clock run
  obtain ⟨so', h', run⟩ := account events s so hs
  exact ⟨⟨so', h', run⟩,
    Aurora.OS.consumeWcet_slidingWindow _ _ _ _ _ (inv.scheds sc so hs).ipc.budget run⟩

end Aul4
end
