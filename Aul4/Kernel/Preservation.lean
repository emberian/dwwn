module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aul4.Kernel.Invariant

/-!
# Every kernel event preserves the whole-kernel invariant

Each system call is a composition of a few primitive changes: replacing one
queue, changing a thread that is in no queue, and the donation and return of a
scheduling context. Each primitive is shown to preserve `KernelInvariant`, and
`kernelStep_preserves` assembles them for every state and every event.
-/

public section
namespace Aul4

open Aurora.Core.Umem (Nib)
open Aurora.OS (CapNode16 CapTarget CapResolveResult SpaceBankTable SpaceBankEntry MembranePolicy
  DerivedCapEpoch EpochArena EpochSlot)

theorem upd_same {α : Type} (m : Nat → Option α) (i : Nat) (v : α) : upd m i v i = some v := by
  simp [upd]

theorem upd_other {α : Type} (m : Nat → Option α) (i j : Nat) (v : α) (h : j ≠ i) :
    upd m i v j = m j := by
  simp [upd, h]

theorem ofRecvWaiters_parts (ws : List ThreadId) :
    (EndpointQueueState.ofRecvWaiters ws).WellFormed ∧
    (EndpointQueueState.ofRecvWaiters ws).recvWaiters = ws ∧
    (EndpointQueueState.ofRecvWaiters ws).sendWaiters = [] := by
  cases ws with
  | nil => exact ⟨trivial, rfl, rfl⟩
  | cons w ws => exact ⟨(fun h => by cases h), rfl, rfl⟩

theorem ofSendWaiters_parts (ws : List ThreadId) :
    (EndpointQueueState.ofSendWaiters ws).WellFormed ∧
    (EndpointQueueState.ofSendWaiters ws).sendWaiters = ws ∧
    (EndpointQueueState.ofSendWaiters ws).recvWaiters = [] := by
  cases ws with
  | nil => exact ⟨trivial, rfl, rfl⟩
  | cons w ws => exact ⟨(fun h => by cases h), rfl, rfl⟩

private theorem nodup_snoc {l : List ThreadId} {t : ThreadId} (h : l.Nodup) (fresh : t ∉ l) :
    (l ++ [t]).Nodup :=
  List.nodup_append.mpr ⟨h, by simp, fun a ha b hb eq =>
    fresh ((eq.trans (List.mem_singleton.mp hb)) ▸ ha)⟩

namespace KernelInvariant

variable {s : KernelState}

/-! ### Where a thread can be, given where it says it waits -/

theorem not_mem_ep (inv : KernelInvariant s) {r : ThreadId} {w : ThreadWait} {e : ObjId}
    {q : EndpointQueueState} (hw : s.waitOf r = some w) (h : s.eps e = some q)
    (ne1 : w ≠ .recv e) (ne2 : w ≠ .send e) : r ∉ q.waiters := by
  intro mem
  rcases List.mem_append.mp mem with snd | rcv
  · have := (inv.endpoints e q h).send r snd
    rw [hw] at this
    exact ne2 (Option.some.inj this)
  · have := (inv.endpoints e q h).recv r rcv
    rw [hw] at this
    exact ne1 (Option.some.inj this)

theorem not_mem_ntfn (inv : KernelInvariant s) {r : ThreadId} {w : ThreadWait} {n : ObjId}
    {o : NotificationObj} (hw : s.waitOf r = some w) (h : s.ntfns n = some o)
    (ne : w ≠ .ntfn n) : r ∉ o.waitQueue := by
  intro mem
  have := (inv.notifications n o h).wait r mem
  rw [hw] at this
  exact ne (Option.some.inj this)

theorem not_mem_donors (inv : KernelInvariant s) {r : ThreadId} {w : ThreadWait} {sc : ObjId}
    {so : SchedObj} (hw : s.waitOf r = some w) (h : s.scheds sc = some so)
    (ne : w ≠ .reply sc) : r ∉ so.sc.donors := by
  intro mem
  have := ((inv.scheds sc so h).donors r mem).1
  rw [hw] at this
  exact ne (Option.some.inj this)

/-! ### Primitive changes -/

/-- Replace one endpoint queue by any queue whose members wait on it. -/
theorem setEp (inv : KernelInvariant s) (e : ObjId) (q : EndpointQueueState) (ok : EpOk s e q) :
    KernelInvariant { s with eps := upd s.eps e q } := by
  refine ⟨inv.cdt, inv.epochs, inv.placed, ?_, ?_, ?_, inv.replyDisjoint, inv.replyFresh,
    inv.separated⟩
  · intro e' q' h
    have h' : upd s.eps e q e' = some q' := h
    by_cases eq : e' = e
    · subst eq
      rw [upd_same] at h'
      cases h'
      exact ok.frame (fun _ _ => rfl)
    · rw [upd_other _ _ _ _ eq] at h'
      exact (inv.endpoints e' q' h').frame (fun _ _ => rfl)
  · intro n o h
    exact (inv.notifications n o h).frame (fun _ _ => rfl)
  · intro sc so h
    exact (inv.scheds sc so h).frame (fun _ _ => rfl) rfl rfl (fun _ _ => ⟨rfl, rfl⟩)
      (Nat.le_refl _)

/-- Replace one notification by any whose queue members wait on it. -/
theorem setNtfn (inv : KernelInvariant s) (n : ObjId) (o : NotificationObj)
    (ok : NtfnOk s n o) : KernelInvariant { s with ntfns := upd s.ntfns n o } := by
  refine ⟨inv.cdt, inv.epochs, inv.placed, ?_, ?_, ?_, inv.replyDisjoint, inv.replyFresh,
    inv.separated⟩
  · intro e q h
    exact (inv.endpoints e q h).frame (fun _ _ => rfl)
  · intro n' o' h
    have h' : upd s.ntfns n o n' = some o' := h
    by_cases eq : n' = n
    · subst eq
      rw [upd_same] at h'
      cases h'
      exact ok.frame (fun _ _ => rfl)
    · rw [upd_other _ _ _ _ eq] at h'
      exact (inv.notifications n' o' h').frame (fun _ _ => rfl)
  · intro sc so h
    exact (inv.scheds sc so h).frame (fun _ _ => rfl) rfl rfl (fun _ _ => ⟨rfl, rfl⟩)
      (Nat.le_refl _)

/-- A thread that is in no queue and on no donor stack may change where it
says it waits, as long as its scheduling context and passivity are kept. -/
theorem updTcb_free (inv : KernelInvariant s) (r : ThreadId) (f : Tcb → Tcb)
    (cur : ∀ c, (f c).curSc = c.curSc) (pas : ∀ c, (f c).passive = c.passive)
    (ep : ∀ e q, s.eps e = some q → r ∉ q.waiters)
    (nt : ∀ n o, s.ntfns n = some o → r ∉ o.waitQueue)
    (dn : ∀ sc so, s.scheds sc = some so → r ∉ so.sc.donors) :
    KernelInvariant (s.updTcb r f) := by
  have other : ∀ x, x ≠ r → (s.updTcb r f).waitOf x = s.waitOf x :=
    fun x h => KernelState.waitOf_updTcb_ne s r x f h
  have curAll : ∀ x, (s.updTcb r f).curScOf x = s.curScOf x :=
    fun x => KernelState.curScOf_updTcb_keep s r x f cur
  refine ⟨inv.cdt, inv.epochs, inv.placed, ?_, ?_, ?_, inv.replyDisjoint, inv.replyFresh,
    inv.separated⟩
  · intro e q h
    exact (inv.endpoints e q h).frame (fun x hx => other x (fun eq => ep e q h (eq ▸ hx)))
  · intro n o h
    exact (inv.notifications n o h).frame (fun x hx => other x (fun eq => nt n o h (eq ▸ hx)))
  · intro sc so h
    exact (inv.scheds sc so h).frame (fun _ _ => rfl) (KernelState.passive_updTcb s r f pas)
      (curAll _) (fun d hd => ⟨other d (fun eq => dn sc so h (eq ▸ hd)), curAll d⟩)
      (Nat.le_refl _)

/-- A ready thread is in no queue, so it may be given any wait. -/
theorem updTcb_ready (inv : KernelInvariant s) (t : ThreadId) (f : Tcb → Tcb)
    (ready : s.waitOf t = some .ready)
    (cur : ∀ c, (f c).curSc = c.curSc) (pas : ∀ c, (f c).passive = c.passive) :
    KernelInvariant (s.updTcb t f) :=
  inv.updTcb_free t f cur pas
    (fun _ _ h => inv.not_mem_ep ready h (by intro x; cases x) (by intro x; cases x))
    (fun _ _ h => inv.not_mem_ntfn ready h (by intro x; cases x))
    (fun _ _ h => inv.not_mem_donors ready h (by intro x; cases x))

/-- Changes to registers alone. -/
theorem updTcb_keep (inv : KernelInvariant s) (t : ThreadId) (f : Tcb → Tcb)
    (wait : ∀ c, (f c).wait = c.wait) (cur : ∀ c, (f c).curSc = c.curSc)
    (pas : ∀ c, (f c).passive = c.passive) : KernelInvariant (s.updTcb t f) := by
  have same : ∀ x, (s.updTcb t f).waitOf x = s.waitOf x :=
    fun x => KernelState.waitOf_updTcb_keep s t x f wait
  have curAll : ∀ x, (s.updTcb t f).curScOf x = s.curScOf x :=
    fun x => KernelState.curScOf_updTcb_keep s t x f cur
  refine ⟨inv.cdt, inv.epochs, inv.placed, ?_, ?_, ?_, inv.replyDisjoint, inv.replyFresh,
    inv.separated⟩
  · intro e q h
    exact (inv.endpoints e q h).frame (fun x _ => same x)
  · intro n o h
    exact (inv.notifications n o h).frame (fun x _ => same x)
  · intro sc so h
    exact (inv.scheds sc so h).frame (fun _ _ => rfl) (KernelState.passive_updTcb s t f pas)
      (curAll _) (fun d _ => ⟨same d, curAll d⟩) (Nat.le_refl _)

end KernelInvariant

/-! ### Send, receive, wait -/

theorem sysSend_preserves {s : KernelState} {t : ThreadId} (cptr : List Nib) (msg : List UInt64)
    (inv : KernelInvariant s) (ready : s.waitOf t = some .ready) :
    KernelInvariant (sysSend s t cptr msg).1 := by
  unfold sysSend
  split
  · exact inv
  · rename_i cap _
    split
    · exact inv
    · rename_i q hq
      have ok := inv.endpoints cap.obj q hq
      split
      · rename_i r rest
        have rwait : s.waitOf r = some (.recv cap.obj) := ok.recv r List.mem_cons_self
        have nd : (r :: rest).Nodup := ok.nodup
        obtain ⟨wf, hrecv, hsend⟩ := ofRecvWaiters_parts rest
        have inv1 := inv.setEp cap.obj (.ofRecvWaiters rest)
          ⟨wf, by
              rw [EndpointQueueState.waiters, hsend, hrecv]
              exact (List.nodup_cons.mp nd).2,
            fun x hx => ok.recv x (by rw [hrecv] at hx; exact List.mem_cons_of_mem _ hx),
            fun x hx => by rw [hsend] at hx; cases hx⟩
        refine inv1.updTcb_free r _ (fun _ => rfl) (fun _ => rfl) ?_ ?_ ?_
        · intro e q' h
          have h' : upd s.eps cap.obj (.ofRecvWaiters rest) e = some q' := h
          by_cases eq : e = cap.obj
          · subst eq
            rw [upd_same] at h'
            cases h'
            rw [EndpointQueueState.waiters, hsend, hrecv]
            exact (List.nodup_cons.mp nd).1
          · rw [upd_other _ _ _ _ eq] at h'
            exact inv.not_mem_ep rwait h' (fun x => eq (by cases x; rfl)) (by intro x; cases x)
        · exact fun n o h => inv.not_mem_ntfn rwait h (by intro x; cases x)
        · exact fun sc so h => inv.not_mem_donors rwait h (by intro x; cases x)
      · have inv1 := inv.updTcb_ready t
          (fun c => { c with wait := .send cap.obj, outbox := msg,
                             outBadge := s.badges cap.epoch.slotIdx })
          ready (fun _ => rfl) (fun _ => rfl)
        have tfree : t ∉ q.waiters :=
          inv.not_mem_ep ready hq (by intro x; cases x) (by intro x; cases x)
        refine inv1.setEp cap.obj (.sendQueue (q.sendWaiters ++ [t])) ⟨?_, ?_, ?_, ?_⟩
        · intro bad
          simp at bad
        · have base : q.sendWaiters.Nodup := (List.nodup_append.mp ok.nodup).1
          have : (q.sendWaiters ++ [t]).Nodup :=
            nodup_snoc base (fun mem => tfree (List.mem_append_left _ mem))
          simpa [EndpointQueueState.waiters, EndpointQueueState.sendWaiters,
            EndpointQueueState.recvWaiters] using this
        · intro x hx
          cases hx
        · intro x hx
          have hx' : x ∈ q.sendWaiters ++ [t] := hx
          rcases List.mem_append.mp hx' with old | new
          · have ne : x ≠ t := fun eq => tfree (List.mem_append_left _ (eq ▸ old))
            exact (KernelState.waitOf_updTcb_ne s t x _ ne).trans (ok.send x old)
          · rw [List.mem_singleton.mp new]
            exact KernelState.waitOf_updTcb_set s t _ _ _ (fun _ => rfl) ready

theorem sysRecv_preserves {s : KernelState} {t : ThreadId} (tcb : Tcb) (cptr : List Nib)
    (inv : KernelInvariant s) (ready : s.waitOf t = some .ready) :
    KernelInvariant (sysRecv s t tcb cptr).1 := by
  unfold sysRecv
  split
  · exact inv
  · rename_i cap _
    split
    · exact inv
    · rename_i q hq
      have ok := inv.endpoints cap.obj q hq
      split
      · rename_i n o b _
        have inv1 := inv.setNtfn n { o with state := .idle }
          ⟨List.nodup_nil, fun x hx => by cases hx⟩
        exact inv1.updTcb_keep t _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      · split
        · rename_i sender rest
          have swait : s.waitOf sender = some (.send cap.obj) := ok.send sender List.mem_cons_self
          have nd : (sender :: rest).Nodup := (List.nodup_append.mp ok.nodup).1
          obtain ⟨wf, hsend, hrecv⟩ := ofSendWaiters_parts rest
          have inv1 := inv.setEp cap.obj (.ofSendWaiters rest)
            ⟨wf, by
                rw [EndpointQueueState.waiters, hsend, hrecv, List.append_nil]
                exact (List.nodup_cons.mp nd).2,
              (fun x hx => by rw [hrecv] at hx; cases hx),
              fun x hx => ok.send x (by rw [hsend] at hx; exact List.mem_cons_of_mem _ hx)⟩
          have inv2 := inv1.updTcb_free sender (fun c => { c with wait := .ready })
            (fun _ => rfl) (fun _ => rfl)
            (by
              intro e q' h
              have h' : upd s.eps cap.obj (.ofSendWaiters rest) e = some q' := h
              by_cases eq : e = cap.obj
              · subst eq
                rw [upd_same] at h'
                cases h'
                rw [EndpointQueueState.waiters, hsend, hrecv, List.append_nil]
                exact (List.nodup_cons.mp nd).1
              · rw [upd_other _ _ _ _ eq] at h'
                exact inv.not_mem_ep swait h' (by intro x; cases x)
                  (fun x => eq (by cases x; rfl)))
            (fun n o h => inv.not_mem_ntfn swait h (by intro x; cases x))
            (fun sc so h => inv.not_mem_donors swait h (by intro x; cases x))
          exact inv2.updTcb_keep t _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        · have inv1 := inv.updTcb_ready t (fun c => { c with wait := .recv cap.obj })
            ready (fun _ => rfl) (fun _ => rfl)
          have tfree : t ∉ q.waiters :=
            inv.not_mem_ep ready hq (by intro x; cases x) (by intro x; cases x)
          refine inv1.setEp cap.obj (.recvQueue (q.recvWaiters ++ [t])) ⟨?_, ?_, ?_, ?_⟩
          · intro bad
            simp at bad
          · have base : q.recvWaiters.Nodup := (List.nodup_append.mp ok.nodup).2.1
            have : (q.recvWaiters ++ [t]).Nodup :=
              nodup_snoc base (fun mem => tfree (List.mem_append_right _ mem))
            simpa [EndpointQueueState.waiters, EndpointQueueState.sendWaiters,
              EndpointQueueState.recvWaiters] using this
          · intro x hx
            have hx' : x ∈ q.recvWaiters ++ [t] := hx
            rcases List.mem_append.mp hx' with old | new
            · have ne : x ≠ t := fun eq => tfree (List.mem_append_right _ (eq ▸ old))
              exact (KernelState.waitOf_updTcb_ne s t x _ ne).trans (ok.recv x old)
            · rw [List.mem_singleton.mp new]
              exact KernelState.waitOf_updTcb_set s t _ _ _ (fun _ => rfl) ready
          · intro x hx
            cases hx

theorem sysWait_preserves {s : KernelState} {t : ThreadId} (cptr : List Nib)
    (inv : KernelInvariant s) (ready : s.waitOf t = some .ready) :
    KernelInvariant (sysWait s t cptr).1 := by
  unfold sysWait
  split
  · exact inv
  · rename_i cap _
    split
    · exact inv
    · rename_i o ho
      have ok := inv.notifications cap.obj o ho
      have tfree : t ∉ o.waitQueue := inv.not_mem_ntfn ready ho (by intro x; cases x)
      rcases notifyWait_queue o t with ⟨none, queue⟩ | ⟨⟨b, woke⟩, queue⟩
      · rw [none]
        have inv1 := inv.updTcb_ready t (fun c => { c with wait := .ntfn cap.obj })
          ready (fun _ => rfl) (fun _ => rfl)
        refine inv1.setNtfn cap.obj (notifyWait o t).next ⟨?_, ?_⟩
        · rw [queue]
          exact nodup_snoc ok.nodup tfree
        · intro x hx
          rw [queue] at hx
          rcases List.mem_append.mp hx with old | new
          · have ne : x ≠ t := fun eq => tfree (eq ▸ old)
            exact (KernelState.waitOf_updTcb_ne s t x _ ne).trans (ok.wait x old)
          · rw [List.mem_singleton.mp new]
            exact KernelState.waitOf_updTcb_set s t _ _ _ (fun _ => rfl) ready
      · rw [woke]
        have inv1 := inv.setNtfn cap.obj (notifyWait o t).next
          ⟨by rw [queue]; exact List.nodup_nil, fun x hx => by rw [queue] at hx; cases hx⟩
        exact inv1.updTcb_keep t _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-! ### Signal -/

theorem EpOk.dropRecv {s : KernelState} {e : ObjId} {q : EndpointQueueState} (h : EpOk s e q)
    (w : ThreadId) :
    EpOk s e (q.dropRecv w) ∧ (∀ x ∈ (q.dropRecv w).waiters, x ∈ q.waiters) ∧
      (s.waitOf w = some (.recv e) → w ∉ (q.dropRecv w).waiters) := by
  cases q with
  | idle => exact ⟨h, fun _ hx => hx, fun _ mem => by cases mem⟩
  | sendQueue ws =>
    refine ⟨h, fun _ hx => hx, fun hw mem => ?_⟩
    have mem' : w ∈ ws := by simpa [EndpointQueueState.waiters, EndpointQueueState.sendWaiters,
      EndpointQueueState.recvWaiters, EndpointQueueState.dropRecv] using mem
    have := h.send w mem'
    rw [hw] at this
    cases this
  | recvQueue ws =>
    obtain ⟨wf, hrecv, hsend⟩ := ofRecvWaiters_parts (ws.filter fun x => x != w)
    have nd : ws.Nodup := h.nodup
    have waiters : (EndpointQueueState.dropRecv (.recvQueue ws) w).waiters =
        ws.filter fun x => x != w := by
      show (EndpointQueueState.ofRecvWaiters (ws.filter fun x => x != w)).waiters = _
      rw [EndpointQueueState.waiters, hsend, hrecv]
      rfl
    refine ⟨⟨wf, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [waiters]
      exact List.filter_sublist.nodup nd
    · intro x hx
      have hx' : x ∈ (EndpointQueueState.ofRecvWaiters (ws.filter fun x => x != w)).recvWaiters :=
        hx
      rw [hrecv] at hx'
      exact h.recv x (List.mem_filter.mp hx').1
    · intro x hx
      have hx' : x ∈ (EndpointQueueState.ofRecvWaiters (ws.filter fun x => x != w)).sendWaiters :=
        hx
      rw [hsend] at hx'
      cases hx'
    · intro x hx
      rw [waiters] at hx
      exact (List.mem_filter.mp hx).1
    · intro _ mem
      rw [waiters] at mem
      have := (List.mem_filter.mp mem).2
      simp at this

/-- What `cancelRecv` leaves at each endpoint. -/
theorem KernelInvariant.cancelRecv_spec {s : KernelState} (inv : KernelInvariant s)
    (w : ThreadId) (e : ObjId) (q : EndpointQueueState) (h : s.cancelRecv w e = some q) :
    ∃ q0, s.eps e = some q0 ∧ EpOk s e q ∧ (∀ x ∈ q.waiters, x ∈ q0.waiters) ∧
      (s.waitOf w = some (.recv e) → w ∉ q.waiters) := by
  unfold KernelState.cancelRecv at h
  by_cases hw : s.waitOf w = some (.recv e)
  · rw [ite_eq_left hw] at h
    cases hq : s.eps e with
    | none => rw [hq] at h; cases h
    | some q0 =>
      rw [hq] at h
      cases h
      obtain ⟨ok, sub, gone⟩ := (inv.endpoints e q0 hq).dropRecv w
      exact ⟨q0, rfl, ok, sub, gone⟩
  · rw [ite_eq_right hw] at h
    exact ⟨q, h, inv.endpoints e q h, fun _ hx => hx, fun hw' => absurd hw' hw⟩

theorem KernelInvariant.cancelRecv {s : KernelState} (inv : KernelInvariant s) (w : ThreadId) :
    KernelInvariant { s with eps := s.cancelRecv w } := by
  refine ⟨inv.cdt, inv.epochs, inv.placed, ?_, ?_, ?_, inv.replyDisjoint, inv.replyFresh,
    inv.separated⟩
  · intro e q h
    obtain ⟨_, _, ok, _, _⟩ := inv.cancelRecv_spec w e q h
    exact ok.frame (fun _ _ => rfl)
  · intro n o h
    exact (inv.notifications n o h).frame (fun _ _ => rfl)
  · intro sc so h
    exact (inv.scheds sc so h).frame (fun _ _ => rfl) rfl rfl (fun _ _ => ⟨rfl, rfl⟩)
      (Nat.le_refl _)

theorem sysSignal_preserves {s : KernelState} {t : ThreadId} (cptr : List Nib)
    (inv : KernelInvariant s) : KernelInvariant (sysSignal s t cptr).1 := by
  unfold sysSignal
  split
  · exact inv
  · rename_i cap _
    split
    · exact inv
    · rename_i o ho
      have ok := inv.notifications cap.obj o ho
      dsimp only
      have sub := notifySignal_queue_sublist
        { o with boundBlocked := o.boundTcb.any s.blockedOnRecv } (s.badges cap.epoch.slotIdx)
      have okNext : NtfnOk s cap.obj
          (notifySignal { o with boundBlocked := o.boundTcb.any s.blockedOnRecv }
            (s.badges cap.epoch.slotIdx)).next :=
        ⟨sub.nodup ok.nodup, fun x hx => ok.wait x (sub.subset hx)⟩
      split
      · exact inv.setNtfn cap.obj _ okNext
      · rename_i w b hwake
        obtain ⟨gone, src⟩ := notifySignal_wake hwake ok.nodup
        have wcases : s.waitOf w = some (.ntfn cap.obj) ∨ ∃ e, s.waitOf w = some (.recv e) := by
          rcases src with mem | ⟨blk, bound⟩
          · exact Or.inl (ok.wait w mem)
          · right
            have bound' : o.boundTcb = some w := bound
            have blk' : o.boundTcb.any s.blockedOnRecv = true := blk
            rw [bound'] at blk'
            exact KernelState.blockedOnRecv_true blk'
        have inv1 := inv.setNtfn cap.obj _ okNext
        have inv2 := inv1.cancelRecv w
        refine inv2.updTcb_free w _ (fun _ => rfl) (fun _ => rfl) ?_ ?_ ?_
        · intro e q h
          obtain ⟨q0, hq0, _, sub, gone'⟩ := inv.cancelRecv_spec w e q h
          intro mem
          rcases wcases with hn | ⟨e0, hr⟩
          · exact inv.not_mem_ep hn hq0 (by intro x; cases x) (by intro x; cases x) (sub w mem)
          · by_cases eq : e = e0
            · subst eq
              exact gone' hr mem
            · exact inv.not_mem_ep hr hq0 (fun x => eq (by cases x; rfl)) (by intro x; cases x)
                (sub w mem)
        · intro n o' h
          have h' : upd s.ntfns cap.obj _ n = some o' := h
          by_cases eq : n = cap.obj
          · subst eq
            rw [upd_same] at h'
            cases h'
            exact gone
          · rw [upd_other _ _ _ _ eq] at h'
            rcases wcases with hn | ⟨e0, hr⟩
            · exact inv.not_mem_ntfn hn h' (fun x => eq (by cases x; rfl))
            · exact inv.not_mem_ntfn hr h' (by intro x; cases x)
        · intro sc so h
          rcases wcases with hn | ⟨e0, hr⟩
          · exact inv.not_mem_donors hn h (by intro x; cases x)
          · exact inv.not_mem_donors hr h (by intro x; cases x)

/-! ### Donation and return of a scheduling context -/

namespace KernelState

theorem waitOf_updTcb2_ne (s0 : KernelState) (a b x : ThreadId) (fa fb : Tcb → Tcb)
    (h1 : x ≠ a) (h2 : x ≠ b) : ((s0.updTcb a fa).updTcb b fb).waitOf x = s0.waitOf x :=
  (waitOf_updTcb_ne _ b x fb h2).trans (waitOf_updTcb_ne s0 a x fa h1)

theorem curScOf_updTcb2_ne (s0 : KernelState) (a b x : ThreadId) (fa fb : Tcb → Tcb)
    (h1 : x ≠ a) (h2 : x ≠ b) : ((s0.updTcb a fa).updTcb b fb).curScOf x = s0.curScOf x :=
  (curScOf_updTcb_ne _ b x fb h2).trans (curScOf_updTcb_ne s0 a x fa h1)

theorem passive_updTcb2 (s0 : KernelState) (a b : ThreadId) (fa fb : Tcb → Tcb)
    (ka : ∀ c, (fa c).passive = c.passive) (kb : ∀ c, (fb c).passive = c.passive) :
    ((s0.updTcb a fa).updTcb b fb).passive = s0.passive :=
  (passive_updTcb _ b fb kb).trans (passive_updTcb s0 a fa ka)

theorem transfer_separated {s : KernelState} {a b : ThreadId} {smp : SmpState}
    (sep : s.platform.smp.separated) (h : s.transfer a b = some smp) : smp.separated := by
  unfold KernelState.transfer at h
  split at h
  · exact handoff_separated _ _ _ _ sep h
  · cases h
    exact sep

end KernelState

/-- A call: the caller's scheduling context goes to the receiver, the caller
joins its donor stack, and a fresh reply object is pushed. -/
theorem KernelInvariant.donate {s : KernelState} (inv : KernelInvariant s) {t : ThreadId}
    {sc : ObjId} {so : SchedObj} {out : IpcOutcome} {e : EndpointObj}
    {cap : EndpointCap} {msg : List UInt64} {e0 : ObjId}
    (hs : s.scheds sc = some so)
    (run : ipcRendezvous (s.ipcView so) e cap t msg s.now s.nextReply = some out)
    (ready : s.waitOf t = some .ready) (tcur : s.curScOf t = some (some sc))
    (rwait : s.waitOf out.receiver = some (.recv e0))
    (rfree : ∀ e q, s.eps e = some q → out.receiver ∉ q.waiters)
    (rcur : s.curScOf out.receiver = some none)
    (smp : SmpState) (sep : smp.separated) (ctx : VmContext) :
    KernelInvariant
      (KernelState.updTcb
        (KernelState.updTcb
          { s with
            replies := out.nextKernel.replies
            nextReply := s.nextReply + 1
            scheds := upd s.scheds sc ⟨out.nextKernel.mcs.sc, out.nextKernel.replyStack⟩
            platform := { s.platform with smp := smp }
            context := ctx }
          t (fun c => { c with wait := .reply sc, curSc := none }))
        out.receiver
        (fun c => { c with wait := .ready, curSc := some sc, regs := out.deliveredMsg,
                           badge := out.deliveredBadge })) := by
  obtain ⟨rest, _, _, _, hrep, hstack, hpas, howner, hdonors, _, _, _, _, _, _⟩ :=
    ipcRendezvous_shape run
  have old := inv.scheds sc so hs
  have hrep' : out.nextKernel.replies =
      putReply s.replies ⟨s.nextReply, t, out.receiver, .linExact, false⟩ := hrep
  have hstack' : out.nextKernel.replyStack = s.nextReply :: so.replyStack := hstack
  have hpas' : out.nextKernel.mcs.passive = s.passive := hpas
  have hdonors' : out.nextKernel.mcs.sc.donors = t :: so.sc.donors := hdonors
  have rt : out.receiver ≠ t := by
    intro eq
    rw [eq, tcur] at rcur
    cases rcur
  have tfreeEp : ∀ e q, s.eps e = some q → t ∉ q.waiters :=
    fun _ _ h => inv.not_mem_ep ready h (by intro x; cases x) (by intro x; cases x)
  have tfreeNt : ∀ n o, s.ntfns n = some o → t ∉ o.waitQueue :=
    fun _ _ h => inv.not_mem_ntfn ready h (by intro x; cases x)
  have tfreeDn : ∀ sc' so', s.scheds sc' = some so' → t ∉ so'.sc.donors :=
    fun _ _ h => inv.not_mem_donors ready h (by intro x; cases x)
  have rfreeNt : ∀ n o, s.ntfns n = some o → out.receiver ∉ o.waitQueue :=
    fun _ _ h => inv.not_mem_ntfn rwait h (by intro x; cases x)
  have rfreeDn : ∀ sc' so', s.scheds sc' = some so' → out.receiver ∉ so'.sc.donors :=
    fun _ _ h => inv.not_mem_donors rwait h (by intro x; cases x)
  have fresh : ∀ id, id ≠ s.nextReply →
      putReply s.replies ⟨s.nextReply, t, out.receiver, .linExact, false⟩ id = s.replies id :=
    fun id ne => by simp [putReply, ne]
  refine ⟨inv.cdt, inv.epochs, inv.placed, ?_, ?_, ?_, ?_, ?_, sep⟩
  · intro e q h
    exact (inv.endpoints e q h).frame (fun x hx =>
      KernelState.waitOf_updTcb2_ne _ _ _ x _ _ (fun eq => tfreeEp e q h (eq ▸ hx))
        (fun eq => rfree e q h (eq ▸ hx)))
  · intro n o h
    exact (inv.notifications n o h).frame (fun x hx =>
      KernelState.waitOf_updTcb2_ne _ _ _ x _ _ (fun eq => tfreeNt n o h (eq ▸ hx))
        (fun eq => rfreeNt n o h (eq ▸ hx)))
  · intro sc' so' h
    have h' : upd s.scheds sc ⟨out.nextKernel.mcs.sc, out.nextKernel.replyStack⟩ sc' = some so' := h
    by_cases eq : sc' = sc
    · rw [eq, upd_same] at h'
      cases h'
      rw [eq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine (old.ipc.call run).1.of_parts rfl rfl ?_ rfl
        rw [hpas']
        exact KernelState.passive_updTcb2 _ _ _ _ _ (fun _ => rfl) (fun _ => rfl)
      · show KernelState.curScOf _ out.nextKernel.mcs.sc.owner = _
        rw [howner]
        exact KernelState.curScOf_updTcb_set _ out.receiver _ (some sc) none (fun _ => rfl)
          ((KernelState.curScOf_updTcb_ne _ t out.receiver _ rt).trans rcur)
      · intro d hd
        have hd' : d ∈ t :: so.sc.donors := by rw [← hdonors']; exact hd
        rcases List.mem_cons.mp hd' with isT | old'
        · rw [isT]
          exact ⟨(KernelState.waitOf_updTcb_ne _ out.receiver t _ rt.symm).trans
              (KernelState.waitOf_updTcb_set _ t _ (.reply sc) .ready (fun _ => rfl) ready),
            (KernelState.curScOf_updTcb_ne _ out.receiver t _ rt.symm).trans
              (KernelState.curScOf_updTcb_set _ t _ none (some sc) (fun _ => rfl) tcur)⟩
        · have ne1 : d ≠ t := fun e1 => tfreeDn sc so hs (e1 ▸ old')
          have ne2 : d ≠ out.receiver := fun e1 => rfreeDn sc so hs (e1 ▸ old')
          exact ⟨(KernelState.waitOf_updTcb2_ne _ _ _ d _ _ ne1 ne2).trans (old.donors d old').1,
            (KernelState.curScOf_updTcb2_ne _ _ _ d _ _ ne1 ne2).trans (old.donors d old').2⟩
      · intro id hid
        have hid' : id ∈ s.nextReply :: so.replyStack := by rw [← hstack']; exact hid
        rcases List.mem_cons.mp hid' with isNew | old'
        · rw [isNew]
          exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (old.stack id old')
    · rw [upd_other _ _ _ _ eq] at h'
      have other := inv.scheds sc' so' h'
      have ownerNeT : so'.sc.owner ≠ t := by
        intro e1
        have := other.owner
        rw [e1, tcur] at this
        cases this
        exact eq rfl
      have ownerNeR : so'.sc.owner ≠ out.receiver := by
        intro e1
        have := other.owner
        rw [e1, rcur] at this
        cases this
      refine other.frame ?_
        (KernelState.passive_updTcb2 _ _ _ _ _ (fun _ => rfl) (fun _ => rfl))
        (KernelState.curScOf_updTcb2_ne _ _ _ _ _ _ ownerNeT ownerNeR) ?_ (Nat.le_succ _)
      · intro id hid
        show out.nextKernel.replies id = s.replies id
        rw [hrep']
        exact fresh id (Nat.ne_of_lt (other.stack id hid))
      · intro d hd
        have ne1 : d ≠ t := fun e1 => tfreeDn sc' so' h' (e1 ▸ hd)
        have ne2 : d ≠ out.receiver := fun e1 => rfreeDn sc' so' h' (e1 ▸ hd)
        exact ⟨KernelState.waitOf_updTcb2_ne _ _ _ d _ _ ne1 ne2,
          KernelState.curScOf_updTcb2_ne _ _ _ d _ _ ne1 ne2⟩
  · intro a b sa sb ne ha hb id hid
    have ha' : upd s.scheds sc ⟨out.nextKernel.mcs.sc, out.nextKernel.replyStack⟩ a = some sa := ha
    have hb' : upd s.scheds sc ⟨out.nextKernel.mcs.sc, out.nextKernel.replyStack⟩ b = some sb := hb
    by_cases ea : a = sc
    · have eb : b ≠ sc := fun h => ne (ea.trans h.symm)
      rw [ea, upd_same] at ha'
      cases ha'
      rw [upd_other _ _ _ _ eb] at hb'
      have hid' : id ∈ s.nextReply :: so.replyStack := by rw [← hstack']; exact hid
      rcases List.mem_cons.mp hid' with isNew | old'
      · intro mem
        have := (inv.scheds b sb hb').stack id mem
        rw [isNew] at this
        exact Nat.lt_irrefl _ this
      · exact inv.replyDisjoint sc b so sb (fun h => eb h.symm) hs hb' id old'
    · rw [upd_other _ _ _ _ ea] at ha'
      by_cases eb : b = sc
      · rw [eb, upd_same] at hb'
        cases hb'
        intro mem
        have mem' : id ∈ s.nextReply :: so.replyStack := by rw [← hstack']; exact mem
        rcases List.mem_cons.mp mem' with isNew | old'
        · have := (inv.scheds a sa ha').stack id hid
          rw [isNew] at this
          exact Nat.lt_irrefl _ this
        · exact inv.replyDisjoint a sc sa so ea ha' hs id hid old'
      · rw [upd_other _ _ _ _ eb] at hb'
        exact inv.replyDisjoint a b sa sb ne ha' hb' id hid
  · intro id hid
    show out.nextKernel.replies id = none
    rw [hrep', fresh id (Nat.ne_of_gt hid)]
    exact inv.replyFresh id (Nat.le_of_succ_le hid)

/-- A reply: the innermost reply object is spent, the scheduling context
returns to the caller on top of the donor stack, and that caller runs again. -/
theorem KernelInvariant.giveBack {s : KernelState} (inv : KernelInvariant s) {t : ThreadId}
    {sc : ObjId} {so : SchedObj} {rc : ReplyCap} {msg words : List UInt64} {k : IpcKernel}
    {target : ThreadId}
    (hs : s.scheds sc = some so)
    (run : replyIpc (s.ipcView so) rc msg = some (k, target, words))
    (ready : s.waitOf t = some .ready) (tcur : s.curScOf t = some (some sc))
    (smp : SmpState) (sep : smp.separated) (ctx : VmContext) :
    KernelInvariant
      (KernelState.updTcb
        (KernelState.updTcb
          { s with
            replies := k.replies
            scheds := upd s.scheds sc ⟨k.mcs.sc, k.replyStack⟩
            platform := { s.platform with smp := smp }
            context := ctx }
          t (fun c => { c with curSc := none }))
        target
        (fun c => { c with wait := .ready, curSc := some sc, regs := words, badge := 0 })) := by
  obtain ⟨ids, rest, hstack, hdon, kstack, kpas, krep, _, _, kowner, kdon, htarget, _⟩ :=
    replyIpc_shape run
  have old := inv.scheds sc so hs
  have hstack' : so.replyStack = rc.replyId :: ids := hstack
  have hdon' : so.sc.donors = rc.caller :: rest := hdon
  have kpas' : k.mcs.passive = s.passive := kpas
  have krep' : k.replies = putReply s.replies { rc with consumed := true, grade := .zero } := krep
  rw [htarget]
  have dmem : rc.caller ∈ so.sc.donors := by rw [hdon']; exact List.mem_cons_self
  obtain ⟨dwait, dcur⟩ := old.donors rc.caller dmem
  have dt : rc.caller ≠ t := by
    intro eq
    rw [eq, ready] at dwait
    cases dwait
  have top : rc.replyId ∈ so.replyStack := by rw [hstack']; exact List.mem_cons_self
  have nd : (rc.caller :: rest).Nodup := by
    rw [← hdon']
    exact (List.nodup_cons.mp old.ipc.owners).2
  have tfreeEp : ∀ e q, s.eps e = some q → t ∉ q.waiters :=
    fun _ _ h => inv.not_mem_ep ready h (by intro x; cases x) (by intro x; cases x)
  have tfreeNt : ∀ n o, s.ntfns n = some o → t ∉ o.waitQueue :=
    fun _ _ h => inv.not_mem_ntfn ready h (by intro x; cases x)
  have tfreeDn : ∀ sc' so', s.scheds sc' = some so' → t ∉ so'.sc.donors :=
    fun _ _ h => inv.not_mem_donors ready h (by intro x; cases x)
  have dfreeEp : ∀ e q, s.eps e = some q → rc.caller ∉ q.waiters :=
    fun _ _ h => inv.not_mem_ep dwait h (by intro x; cases x) (by intro x; cases x)
  have dfreeNt : ∀ n o, s.ntfns n = some o → rc.caller ∉ o.waitQueue :=
    fun _ _ h => inv.not_mem_ntfn dwait h (by intro x; cases x)
  have spent : ∀ id, id ≠ rc.replyId →
      putReply s.replies { rc with consumed := true, grade := .zero } id = s.replies id :=
    fun id ne => by simp [putReply, ne]
  refine ⟨inv.cdt, inv.epochs, inv.placed, ?_, ?_, ?_, ?_, ?_, sep⟩
  · intro e q h
    exact (inv.endpoints e q h).frame (fun x hx =>
      KernelState.waitOf_updTcb2_ne _ _ _ x _ _ (fun eq => tfreeEp e q h (eq ▸ hx))
        (fun eq => dfreeEp e q h (eq ▸ hx)))
  · intro n o h
    exact (inv.notifications n o h).frame (fun x hx =>
      KernelState.waitOf_updTcb2_ne _ _ _ x _ _ (fun eq => tfreeNt n o h (eq ▸ hx))
        (fun eq => dfreeNt n o h (eq ▸ hx)))
  · intro sc' so' h
    have h' : upd s.scheds sc ⟨k.mcs.sc, k.replyStack⟩ sc' = some so' := h
    by_cases eq : sc' = sc
    · rw [eq, upd_same] at h'
      cases h'
      rw [eq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine (old.ipc.reply run).1.of_parts rfl rfl ?_ rfl
        rw [kpas']
        exact KernelState.passive_updTcb2 _ _ _ _ _ (fun _ => rfl) (fun _ => rfl)
      · show KernelState.curScOf _ k.mcs.sc.owner = _
        rw [kowner]
        exact KernelState.curScOf_updTcb_set _ rc.caller _ (some sc) none (fun _ => rfl)
          ((KernelState.curScOf_updTcb_ne _ t rc.caller _ dt).trans dcur)
      · intro d hd
        have hd' : d ∈ rest := by rw [← kdon]; exact hd
        have inOld : d ∈ so.sc.donors := by rw [hdon']; exact List.mem_cons_of_mem _ hd'
        have ne1 : d ≠ t := fun e1 => tfreeDn sc so hs (e1 ▸ inOld)
        have ne2 : d ≠ rc.caller := fun e1 => (List.nodup_cons.mp nd).1 (e1 ▸ hd')
        exact ⟨(KernelState.waitOf_updTcb2_ne _ _ _ d _ _ ne1 ne2).trans (old.donors d inOld).1,
          (KernelState.curScOf_updTcb2_ne _ _ _ d _ _ ne1 ne2).trans (old.donors d inOld).2⟩
      · intro id hid
        have hid' : id ∈ ids := by rw [← kstack]; exact hid
        exact old.stack id (by rw [hstack']; exact List.mem_cons_of_mem _ hid')
    · rw [upd_other _ _ _ _ eq] at h'
      have other := inv.scheds sc' so' h'
      have ownerNeT : so'.sc.owner ≠ t := by
        intro e1
        have := other.owner
        rw [e1, tcur] at this
        cases this
        exact eq rfl
      have ownerNeD : so'.sc.owner ≠ rc.caller := by
        intro e1
        have := other.owner
        rw [e1, dcur] at this
        cases this
      refine other.frame ?_
        (KernelState.passive_updTcb2 _ _ _ _ _ (fun _ => rfl) (fun _ => rfl))
        (KernelState.curScOf_updTcb2_ne _ _ _ _ _ _ ownerNeT ownerNeD) ?_ (Nat.le_refl _)
      · intro id hid
        show k.replies id = s.replies id
        rw [krep']
        exact spent id (fun e1 =>
          inv.replyDisjoint sc sc' so so' (fun h => eq h.symm) hs h' rc.replyId top (e1 ▸ hid))
      · intro d hd
        have ne1 : d ≠ t := fun e1 => tfreeDn sc' so' h' (e1 ▸ hd)
        have ne2 : d ≠ rc.caller := fun e1 =>
          inv.not_mem_donors dwait h' (fun x => eq (by cases x; rfl)) (e1 ▸ hd)
        exact ⟨KernelState.waitOf_updTcb2_ne _ _ _ d _ _ ne1 ne2,
          KernelState.curScOf_updTcb2_ne _ _ _ d _ _ ne1 ne2⟩
  · intro a b sa sb ne ha hb id hid
    have ha' : upd s.scheds sc ⟨k.mcs.sc, k.replyStack⟩ a = some sa := ha
    have hb' : upd s.scheds sc ⟨k.mcs.sc, k.replyStack⟩ b = some sb := hb
    have inOld : ∀ x, x ∈ k.replyStack → x ∈ so.replyStack := by
      intro x hx
      rw [kstack] at hx
      rw [hstack']
      exact List.mem_cons_of_mem _ hx
    by_cases ea : a = sc
    · have eb : b ≠ sc := fun h => ne (ea.trans h.symm)
      rw [ea, upd_same] at ha'
      cases ha'
      rw [upd_other _ _ _ _ eb] at hb'
      exact inv.replyDisjoint sc b so sb (fun h => eb h.symm) hs hb' id (inOld id hid)
    · rw [upd_other _ _ _ _ ea] at ha'
      by_cases eb : b = sc
      · rw [eb, upd_same] at hb'
        cases hb'
        exact fun mem => inv.replyDisjoint a sc sa so ea ha' hs id hid (inOld id mem)
      · rw [upd_other _ _ _ _ eb] at hb'
        exact inv.replyDisjoint a b sa sb ne ha' hb' id hid
  · intro id hid
    show k.replies id = none
    rw [krep', spent id (Nat.ne_of_gt (Nat.lt_of_lt_of_le (old.stack _ top) hid))]
    exact inv.replyFresh id hid

/-- The scheduling context a thread control block names, when it exists. -/
private theorem curSc_lookup {s : KernelState} {tcb : Tcb} {sc : ObjId} {so : SchedObj}
    (h : tcb.curSc.bind (fun sc => (s.scheds sc).map (fun so => (sc, so))) = some (sc, so)) :
    tcb.curSc = some sc ∧ s.scheds sc = some so := by
  cases h1 : tcb.curSc with
  | none => rw [h1] at h; cases h
  | some sc' =>
    rw [h1] at h
    have h2 : (s.scheds sc').map (fun so => (sc', so)) = some (sc, so) := h
    cases h3 : s.scheds sc' with
    | none => rw [h3] at h2; cases h2
    | some so' =>
      rw [h3] at h2
      have h4 : some (sc', so') = some (sc, so) := h2
      cases h4
      exact ⟨rfl, h3⟩

theorem sysCall_preserves {s : KernelState} {t : ThreadId} {tcb : Tcb} (exit : Bool)
    (cptr : List Nib) (msg : List UInt64) (inv : KernelInvariant s)
    (ht : s.tcbs t = some tcb) (hready : tcb.wait = .ready) :
    KernelInvariant (sysCall s t tcb exit cptr msg).1 := by
  have ready : s.waitOf t = some .ready := by
    rw [KernelState.waitOf, ht]
    exact congrArg some hready
  unfold sysCall
  split
  · exact inv
  · rename_i cap _
    split
    · exact inv
    · rename_i q hq
      split
      · exact inv
      · rename_i sc so hsc
        obtain ⟨hcur, hs⟩ := curSc_lookup hsc
        have tcur : s.curScOf t = some (some sc) := by
          rw [KernelState.curScOf, ht]
          exact congrArg some hcur
        split
        · split
          · exact inv
          · rename_i out run
            split
            · exact inv
            · rename_i smp htransfer
              split
              · rename_i rcur
                obtain ⟨rest, hqueue, hnext, _⟩ := ipcRendezvous_shape run
                have hq' : q = .recvQueue (out.receiver :: rest) := hqueue
                subst hq'
                have ok := inv.endpoints cap.obj _ hq
                have rwait : s.waitOf out.receiver = some (.recv cap.obj) :=
                  ok.recv _ List.mem_cons_self
                have nd : (out.receiver :: rest).Nodup := ok.nodup
                obtain ⟨wf, hrecv, hsend⟩ := ofRecvWaiters_parts rest
                have hnext' : out.nextEndpoint.queue = .ofRecvWaiters rest := hnext
                have okNext : EpOk s cap.obj out.nextEndpoint.queue := by
                  rw [hnext']
                  exact ⟨wf, by
                      rw [EndpointQueueState.waiters, hsend, hrecv]
                      exact (List.nodup_cons.mp nd).2,
                    fun x hx => ok.recv x (by rw [hrecv] at hx; exact List.mem_cons_of_mem _ hx),
                    fun x hx => by rw [hsend] at hx; cases hx⟩
                have inv1 := inv.setEp cap.obj out.nextEndpoint.queue okNext
                refine inv1.donate hs run ready tcur rwait ?_ rcur smp
                  (KernelState.transfer_separated inv.separated htransfer) _
                intro e q' h
                have h' : upd s.eps cap.obj out.nextEndpoint.queue e = some q' := h
                by_cases eq : e = cap.obj
                · rw [eq, upd_same] at h'
                  cases h'
                  rw [hnext', EndpointQueueState.waiters, hsend, hrecv]
                  exact (List.nodup_cons.mp nd).1
                · rw [upd_other _ _ _ _ eq] at h'
                  exact inv.not_mem_ep rwait h' (fun x => eq (by cases x; rfl))
                    (by intro x; cases x)
              · exact inv
        · exact inv

theorem sysReply_preserves {s : KernelState} {t : ThreadId} {tcb : Tcb} (msg : List UInt64)
    (inv : KernelInvariant s) (ht : s.tcbs t = some tcb) (hready : tcb.wait = .ready) :
    KernelInvariant (sysReply s t tcb msg).1 := by
  have ready : s.waitOf t = some .ready := by
    rw [KernelState.waitOf, ht]
    exact congrArg some hready
  unfold sysReply
  split
  · exact inv
  · rename_i sc so hsc
    obtain ⟨hcur, hs⟩ := curSc_lookup hsc
    have tcur : s.curScOf t = some (some sc) := by
      rw [KernelState.curScOf, ht]
      exact congrArg some hcur
    split
    · exact inv
    · split
      · split
        · exact inv
        · rename_i k target words run
          split
          · exact inv
          · rename_i smp htransfer
            exact inv.giveBack hs run ready tcur smp
              (KernelState.transfer_separated inv.separated htransfer) _
      · exact inv

/-! ### Retype, mint, revoke -/

theorem upd_cases {α : Type} {m : Nat → Option α} {i j : Nat} {v w : α}
    (h : upd m i v j = some w) : (j = i ∧ w = v) ∨ (j ≠ i ∧ m j = some w) := by
  by_cases eq : j = i
  · rw [eq, upd_same] at h
    cases h
    exact Or.inl ⟨eq, rfl⟩
  · rw [upd_other _ _ _ _ eq] at h
    exact Or.inr ⟨eq, h⟩

theorem capEpoch_originalCap (kind : ObjKind) (id : ObjId) (e : DerivedCapEpoch) :
    capEpoch (originalCap kind id e) = some e := by
  cases kind <;> rfl

theorem sysRetype_preserves {s : KernelState} {t : ThreadId} (tcb : Tcb) (untyped : List Nib)
    (kind : ObjKind) (size : Nat) (dest : Nib) (inv : KernelInvariant s) :
    KernelInvariant (sysRetype s t tcb untyped kind size dest).1 := by
  unfold sysRetype
  split
  · exact inv
  · rename_i cap _
    split
    · exact inv
    · rename_i node hnode
      split
      · split
        · exact inv
        · rename_i root alloc hr
          dsimp only
          refine ⟨inv.cdt.retype hr,
            Aurora.OS.mintRootEpoch_preserves_upwardOnly _ _ inv.epochs, ?_, ?_, ?_, ?_,
            inv.replyDisjoint, inv.replyFresh, inv.separated⟩
          · intro n nd i e hn he
            show ((Aurora.OS.mintRootEpoch s.banks.epochs s.nextEpoch).slots e.slotIdx).isSome = true
            have src : (∀ j, nd.slots j = .empty) ∨
                nd = setSlot node dest (originalCap kind s.nextObj ⟨s.nextEpoch, 0⟩) ∨
                s.cnodes n = some nd := by
              have hn' : (if kind = .cnode then
                  upd (upd s.cnodes tcb.cspaceRoot
                      (setSlot node dest (originalCap kind s.nextObj ⟨s.nextEpoch, 0⟩)))
                    s.nextObj ⟨[], cap.obj, s.bankGen cap.obj, fun _ => .empty⟩
                else upd s.cnodes tcb.cspaceRoot
                  (setSlot node dest (originalCap kind s.nextObj ⟨s.nextEpoch, 0⟩))) n =
                  some nd := hn
              split at hn'
              · rcases upd_cases hn' with ⟨_, isNew⟩ | ⟨_, rest⟩
                · rw [isNew]
                  exact Or.inl (fun _ => rfl)
                · rcases upd_cases rest with ⟨_, isRoot⟩ | ⟨_, old⟩
                  · exact Or.inr (Or.inl isRoot)
                  · exact Or.inr (Or.inr old)
              · rcases upd_cases hn' with ⟨_, isRoot⟩ | ⟨_, old⟩
                · exact Or.inr (Or.inl isRoot)
                · exact Or.inr (Or.inr old)
            rcases src with emp | isRoot | old
            · rw [emp i] at he
              cases he
            · rw [isRoot] at he
              have he' : capEpoch (if i = dest then originalCap kind s.nextObj ⟨s.nextEpoch, 0⟩
                  else node.slots i) = some e := he
              by_cases e1 : i = dest
              · rw [ite_eq_left e1, capEpoch_originalCap] at he'
                cases he'
                exact Aurora.OS.mintRootEpoch_isSome_self _ _
              · rw [ite_eq_right e1] at he'
                exact Aurora.OS.mintRootEpoch_isSome_mono _ _ _ (inv.placed _ node i e hnode he')
            · exact Aurora.OS.mintRootEpoch_isSome_mono _ _ _ (inv.placed n nd i e old he)
          · intro e q h
            have h' : (if kind = .endpoint then upd s.eps s.nextObj .idle else s.eps) e = some q := h
            split at h'
            · rcases upd_cases h' with ⟨_, isNew⟩ | ⟨_, old⟩
              · rw [isNew]
                exact ⟨trivial, List.nodup_nil, (fun x hx => by cases hx), (fun x hx => by cases hx)⟩
              · exact (inv.endpoints e q old).frame (fun _ _ => rfl)
            · exact (inv.endpoints e q h').frame (fun _ _ => rfl)
          · intro n o h
            have h' : (if kind = .notification then upd s.ntfns s.nextObj { ntfnId := s.nextObj }
                else s.ntfns) n = some o := h
            split at h'
            · rcases upd_cases h' with ⟨_, isNew⟩ | ⟨_, old⟩
              · rw [isNew]
                exact ⟨List.nodup_nil, fun x hx => by cases hx⟩
              · exact (inv.notifications n o old).frame (fun _ _ => rfl)
            · exact (inv.notifications n o h').frame (fun _ _ => rfl)
          · intro sc so h
            exact (inv.scheds sc so h).frame (fun _ _ => rfl) rfl rfl (fun _ _ => ⟨rfl, rfl⟩)
              (Nat.le_refl _)
      · exact inv

theorem sysMint_preserves {s : KernelState} {t : ThreadId} (tcb : Tcb) (src : List Nib)
    (dest : Nib) (badge : BitVec 64) (rights : BitVec 16) (inv : KernelInvariant s) :
    KernelInvariant (sysMint s t tcb src dest badge rights).1 := by
  unfold sysMint
  split
  · exact inv
  · rename_i cap _
    split
    · exact inv
    · rename_i node hnode
      split
      · split
        · split
          · exact inv
          · rename_i arena child hm
            obtain ⟨hchild, hnew, mono⟩ := Aurora.OS.mintDerivedCap_isSome hm
            refine ⟨inv.cdt,
              Aurora.OS.mintDerivedCap_preserves_upwardOnly _ _ _ _ _ inv.epochs hm, ?_, ?_, ?_, ?_,
              inv.replyDisjoint, inv.replyFresh, inv.separated⟩
            · intro n nd i e hn he
              show (arena.slots e.slotIdx).isSome = true
              have hn' : upd s.cnodes tcb.cspaceRoot (setSlot node dest
                  (.cellEndpoint cap.vk cap.obj 0
                    (cap.membrane.compose
                      ⟨BitVec.allOnes 64, rights, cap.membrane.maxCallWcet, false⟩) child)) n =
                  some nd := hn
              rcases upd_cases hn' with ⟨_, isRoot⟩ | ⟨_, old⟩
              · rw [isRoot] at he
                have he' : capEpoch (if i = dest then
                    CapTarget.cellEndpoint cap.vk cap.obj 0
                      (cap.membrane.compose
                        ⟨BitVec.allOnes 64, rights, cap.membrane.maxCallWcet, false⟩) child
                    else node.slots i) = some e := he
                by_cases e1 : i = dest
                · rw [ite_eq_left e1] at he'
                  have he'' : some child = some e := he'
                  cases he''
                  rw [hchild]
                  exact hnew
                · rw [ite_eq_right e1] at he'
                  exact mono _ (inv.placed _ node i e hnode he')
              · exact mono _ (inv.placed n nd i e old he)
            · intro e q h
              exact (inv.endpoints e q h).frame (fun _ _ => rfl)
            · intro n o h
              exact (inv.notifications n o h).frame (fun _ _ => rfl)
            · intro sc so h
              exact (inv.scheds sc so h).frame (fun _ _ => rfl) rfl rfl (fun _ _ => ⟨rfl, rfl⟩)
                (Nat.le_refl _)
        · exact inv
      · exact inv

/-- A thread that waits on a deleted endpoint or notification is the only kind
of thread a region revocation wakes. -/
private theorem woken_source {s : KernelState} {dead : List Nat} {x : ThreadId}
    (h : x ∈ dead.flatMap fun i =>
      ((s.eps i).map (·.waiters)).getD [] ++ ((s.ntfns i).map (·.waitQueue)).getD []) :
    ∃ d, d ∈ dead ∧ ((∃ q, s.eps d = some q ∧ x ∈ q.waiters) ∨
      (∃ o, s.ntfns d = some o ∧ x ∈ o.waitQueue)) := by
  obtain ⟨d, hd, mem⟩ := List.mem_flatMap.mp h
  refine ⟨d, hd, ?_⟩
  rcases List.mem_append.mp mem with inEp | inNt
  · cases hq : s.eps d with
    | none => rw [hq] at inEp; cases inEp
    | some q => rw [hq] at inEp; exact Or.inl ⟨q, rfl, inEp⟩
  · cases ho : s.ntfns d with
    | none => rw [ho] at inNt; cases inNt
    | some o => rw [ho] at inNt; exact Or.inr ⟨o, rfl, inNt⟩

theorem sysRevoke_preserves {s : KernelState} {t : ThreadId} (tcb : Tcb) (slot : Nib)
    (inv : KernelInvariant s) : KernelInvariant (sysRevoke s t tcb slot).1 := by
  unfold sysRevoke
  split
  · exact inv
  · rename_i node hnode
    split
    · exact inv
    · rename_i cap _
      split
      · split
        · split
          · exact inv
          · rename_i platform hplat
            dsimp only
            have src := @woken_source s (doomed s.alloc cap.obj)
            have keepWait : ∀ x w, s.waitOf x = some w →
                (∀ d, d ∈ doomed s.alloc cap.obj → w ≠ .recv d ∧ w ≠ .send d ∧ w ≠ .ntfn d) →
                x ∉ (doomed s.alloc cap.obj).flatMap fun i =>
                  ((s.eps i).map (·.waiters)).getD [] ++
                    ((s.ntfns i).map (·.waitQueue)).getD [] := by
              intro x w hw clear mem
              obtain ⟨d, hd, inEp | inNt⟩ := src mem
              · obtain ⟨q, hq, hx⟩ := inEp
                exact inv.not_mem_ep hw hq (clear d hd).1 (clear d hd).2.1 hx
              · obtain ⟨o, ho, hx⟩ := inNt
                exact inv.not_mem_ntfn hw ho (clear d hd).2.2 hx
            refine ⟨inv.cdt.revokeRegion cap.obj, inv.epochs, ?_, ?_, ?_, ?_, inv.replyDisjoint,
              inv.replyFresh, platformRevoke_separated _ _ platform inv.separated hplat⟩
            · intro n nd i e hn he
              have hn' : (if n ∈ doomed s.alloc cap.obj then none else s.cnodes n) = some nd := hn
              split at hn'
              · cases hn'
              · exact inv.placed n nd i e hn' he
            · intro e q h
              have h' : (if e ∈ doomed s.alloc cap.obj then none else s.eps e) = some q := h
              split at h'
              · cases h'
              · rename_i alive
                refine (inv.endpoints e q h').frame (fun x hx => ?_)
                have out : x ∉ (doomed s.alloc cap.obj).flatMap fun i =>
                    ((s.eps i).map (·.waiters)).getD [] ++
                      ((s.ntfns i).map (·.waitQueue)).getD [] := by
                  rcases List.mem_append.mp hx with snd | rcv
                  · exact keepWait x _ ((inv.endpoints e q h').send x snd) (fun d hd =>
                      ⟨(by intro c; cases c),
                        (fun c => alive (by cases c; exact hd)), (by intro c; cases c)⟩)
                  · exact keepWait x _ ((inv.endpoints e q h').recv x rcv) (fun d hd =>
                      ⟨(fun c => alive (by cases c; exact hd)), (by intro c; cases c),
                        (by intro c; cases c)⟩)
                show Option.map _ (if x ∈ _ then _ else s.tcbs x) = _
                rw [ite_eq_right out]
                rfl
            · intro n o h
              have h' : (if n ∈ doomed s.alloc cap.obj then none else s.ntfns n) = some o := h
              split at h'
              · cases h'
              · rename_i alive
                refine (inv.notifications n o h').frame (fun x hx => ?_)
                have out := keepWait x _ ((inv.notifications n o h').wait x hx) (fun d hd =>
                  ⟨(by intro c; cases c), (by intro c; cases c),
                    (fun c => alive (by cases c; exact hd))⟩)
                show Option.map _ (if x ∈ _ then _ else s.tcbs x) = _
                rw [ite_eq_right out]
                rfl
            · intro sc so h
              have cur : ∀ x, KernelState.curScOf
                  { s with tcbs := fun i =>
                      if i ∈ (doomed s.alloc cap.obj).flatMap fun i =>
                          ((s.eps i).map (·.waiters)).getD [] ++
                            ((s.ntfns i).map (·.waitQueue)).getD []
                      then (s.tcbs i).map (fun c => { c with wait := .ready })
                      else s.tcbs i } x = s.curScOf x := by
                intro x
                show Option.map _ (if x ∈ _ then _ else s.tcbs x) = Option.map _ (s.tcbs x)
                split
                · cases s.tcbs x <;> rfl
                · rfl
              have pas : KernelState.passive
                  { s with tcbs := fun i =>
                      if i ∈ (doomed s.alloc cap.obj).flatMap fun i =>
                          ((s.eps i).map (·.waiters)).getD [] ++
                            ((s.ntfns i).map (·.waitQueue)).getD []
                      then (s.tcbs i).map (fun c => { c with wait := .ready })
                      else s.tcbs i } = s.passive := by
                funext x
                rw [KernelState.passive, KernelState.passive]
                by_cases hx : x ∈ (doomed s.alloc cap.obj).flatMap fun i =>
                    ((s.eps i).map (·.waiters)).getD [] ++ ((s.ntfns i).map (·.waitQueue)).getD []
                · show (match (if x ∈ _ then _ else s.tcbs x) with
                    | some c => c.passive
                    | none => false) = _
                  rw [ite_eq_left hx]
                  cases s.tcbs x <;> rfl
                · show (match (if x ∈ _ then _ else s.tcbs x) with
                    | some c => c.passive
                    | none => false) = _
                  rw [ite_eq_right hx]
                  rfl
              refine (inv.scheds sc so h).frame (fun _ _ => rfl) pas (cur _) (fun d hd => ?_)
                (Nat.le_refl _)
              have out := keepWait d _ ((inv.scheds sc so h).donors d hd).1 (fun d hd =>
                ⟨(by intro c; cases c), (by intro c; cases c), (by intro c; cases c)⟩)
              refine ⟨?_, cur d⟩
              show Option.map _ (if d ∈ _ then _ else s.tcbs d) = _
              rw [ite_eq_right out]
              rfl
        · exact inv
      · split
        · rename_i vk id w m e hslot
          split
          · refine ⟨inv.cdt, Aurora.OS.revokeEpochSlot_preserves_upwardOnly _ _ inv.epochs, ?_, ?_,
              ?_, ?_, inv.replyDisjoint, inv.replyFresh, inv.separated⟩
            · intro n nd i e' hn he
              show ((Aurora.OS.revokeEpochSlot s.banks.epochs e.slotIdx).slots e'.slotIdx).isSome =
                true
              rw [Aurora.OS.revokeEpochSlot_isSome]
              have hn' : upd s.cnodes tcb.cspaceRoot (setSlot node slot
                  (.cellEndpoint vk id w m ⟨e.slotIdx, e.mintedGen + 1⟩)) n = some nd := hn
              rcases upd_cases hn' with ⟨_, isRoot⟩ | ⟨_, old⟩
              · rw [isRoot] at he
                have he' : capEpoch (if i = slot then
                    CapTarget.cellEndpoint vk id w m ⟨e.slotIdx, e.mintedGen + 1⟩
                    else node.slots i) = some e' := he
                by_cases e1 : i = slot
                · rw [ite_eq_left e1] at he'
                  have he'' : some (⟨e.slotIdx, e.mintedGen + 1⟩ : DerivedCapEpoch) = some e' := he'
                  cases he''
                  exact inv.placed _ node slot e hnode (by rw [hslot]; rfl)
                · rw [ite_eq_right e1] at he'
                  exact inv.placed _ node i e' hnode he'
              · exact inv.placed n nd i e' old he
            · intro e' q h
              exact (inv.endpoints e' q h).frame (fun _ _ => rfl)
            · intro n o h
              exact (inv.notifications n o h).frame (fun _ _ => rfl)
            · intro sc so h
              exact (inv.scheds sc so h).frame (fun _ _ => rfl) rfl rfl (fun _ _ => ⟨rfl, rfl⟩)
                (Nat.le_refl _)
          · exact inv
        · exact inv

/-! ### Every event -/

theorem sysDispatch_preserves {s : KernelState} {t : ThreadId} {tcb : Tcb} (call : Syscall)
    (inv : KernelInvariant s) (ht : s.tcbs t = some tcb) (hready : tcb.wait = .ready) :
    KernelInvariant (sysDispatch s t tcb call).1 := by
  have ready : s.waitOf t = some .ready := by
    rw [KernelState.waitOf, ht]
    exact congrArg some hready
  cases call with
  | send cptr msg => exact sysSend_preserves cptr msg inv ready
  | recv cptr => exact sysRecv_preserves tcb cptr inv ready
  | call cptr msg => exact sysCall_preserves false cptr msg inv ht hready
  | reply msg => exact sysReply_preserves msg inv ht hready
  | signal cptr => exact sysSignal_preserves cptr inv
  | wait cptr => exact sysWait_preserves cptr inv ready
  | retype untyped kind size dest => exact sysRetype_preserves tcb untyped kind size dest inv
  | mint src dest badge rights => exact sysMint_preserves tcb src dest badge rights inv
  | revoke slot => exact sysRevoke_preserves tcb slot inv
  | replyRecv cptr msg =>
    have h1 := sysReply_preserves msg inv ht hready
    rw [sysDispatch]
    generalize sysReply s t tcb msg = res at h1 ⊢
    rcases res with ⟨s1, r⟩
    cases r with
    | replied caller words =>
      dsimp only
      split
      · rename_i tcb1 ht1
        split
        · rename_i r1
          exact sysRecv_preserves tcb1 cptr h1 (by
            rw [KernelState.waitOf, ht1]
            exact congrArg some r1)
        · exact h1
      · exact h1
    | done => exact h1
    | blocked => exact h1
    | delivered _ _ _ => exact h1
    | received _ _ => exact h1
    | retyped _ => exact h1
    | platform _ => exact h1
    | translated _ => exact h1
    | error _ => exact h1

/-- **Whole-kernel invariant preservation.** For every state satisfying the
invariant and every event (any system call by any thread with any arguments, a
guest trap, a timer tick, a platform action), the successor state satisfies it. -/
theorem kernelStep_preserves (s : KernelState) (e : KernelEvent) (inv : KernelInvariant s) :
    KernelInvariant (kernelStep s e).1 := by
  cases e with
  | syscall t call =>
    rw [kernelStep]
    split
    · exact inv
    · rename_i tcb ht
      split
      · rename_i hready
        exact sysDispatch_preserves call inv ht hready
      · exact inv
  | vmExit t trap =>
    rw [kernelStep]
    split
    · exact inv
    · rename_i tcb ht
      split
      · rename_i guard
        exact sysCall_preserves true _ _ inv ht guard.1
      · exact inv
  | useFpu t =>
    rw [kernelStep]
    split
    · exact inv.of_same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl inv.separated
    · exact inv
  | tick dt => exact inv.of_same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl inv.separated
  | platform a =>
    rw [kernelStep]
    split
    · split
      · exact inv
      · rename_i platform mem ev hstep
        exact inv.of_same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (stepPlatform_preserves_separation _ _ _ _ _ _ _ inv.separated hstep)
    · exact inv
  | walk t va access hart =>
    rw [kernelStep]
    split
    · exact inv
    · rename_i tcb _
      split
      · refine inv.of_same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
        show SmpState.separated (PlatformState.smp (if _ then _ else _))
        split
        · exact rememberHartWalk_separated _ _ _ _ _ _ inv.separated
        · exact inv.separated
      · exact inv
  | armPte op =>
    rw [kernelStep]
    split
    · exact inv
    · exact inv.of_same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl inv.separated

/-- The invariant holds along every run. -/
theorem kernelRun_preserves (s : KernelState) (es : List KernelEvent) (inv : KernelInvariant s) :
    KernelInvariant (kernelRun s es).1 := by
  induction es generalizing s with
  | nil => exact inv
  | cons e es ih =>
    rw [kernelRun]
    exact ih _ (kernelStep_preserves s e inv)

end Aul4
end
