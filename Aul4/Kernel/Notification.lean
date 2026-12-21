module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public section
namespace Aul4

/-- Thread identifiers index both endpoint and notification queues. -/
abbrev ThreadId := Nat

/-- Keep the pending word and the FIFO mutually exclusive. A zero signal can
still wake a sleeping receiver but cannot create a pending notification. -/
inductive NotificationState where
  | idle
  | waiting (head : ThreadId) (tail : List ThreadId)
  | active (word : BitVec 64) (nonzero : word ≠ 0)
  deriving DecidableEq, Repr, Inhabited

@[expose] def NotificationState.ofWord (word : BitVec 64) : NotificationState :=
  if h : word = 0 then .idle else .active word h

@[expose] def NotificationState.ofQueue : List ThreadId → NotificationState
  | [] => .idle
  | t :: ts => .waiting t ts

structure NotificationObj where
  ntfnId : Nat := 0
  state : NotificationState := .idle
  boundTcb : Option ThreadId := none
  /-- Snapshot of the bound thread's receive status at syscall entry.
  The kernel derives this bit from the endpoint queue. -/
  boundBlocked : Bool := false
  deriving DecidableEq, Repr, Inhabited

@[expose] def NotificationObj.badge (n : NotificationObj) : BitVec 64 :=
  match n.state with
  | .active b _ => b
  | _ => 0

@[expose] def NotificationObj.waitQueue (n : NotificationObj) : List ThreadId :=
  match n.state with
  | .waiting t ts => t :: ts
  | _ => []

theorem notification_exclusive (n : NotificationObj) :
    n.waitQueue = [] ∨ n.badge = 0 := by
  cases n with
  | mk _ s _ _ => cases s <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- Delivery is an event of this transition only. No prior delivery is replayed. -/
structure NotificationResult where
  next : NotificationObj
  awakened : Option (ThreadId × BitVec 64)
  deriving DecidableEq, Repr

@[expose] def NotificationObj.blockedReceiver (n : NotificationObj) : Option ThreadId :=
  if n.boundBlocked then n.boundTcb else none

@[expose] def notifySignal (n : NotificationObj) (incoming : BitVec 64) : NotificationResult :=
  match n.state with
  | .waiting t ts =>
    ⟨{ n with state := .ofQueue ts
              boundBlocked := n.boundBlocked && n.boundTcb != some t }, some (t, incoming)⟩
  | .idle =>
    match n.blockedReceiver with
    | some t => ⟨{ n with boundBlocked := false }, some (t, incoming)⟩
    | none => ⟨{ n with state := .ofWord incoming }, none⟩
  | .active old _ => ⟨{ n with state := .ofWord (old ||| incoming) }, none⟩

@[expose] def notifyWait (n : NotificationObj) (caller : ThreadId) : NotificationResult :=
  match n.state with
  | .active b _ => ⟨{ n with state := .idle }, some (caller, b)⟩
  | .idle => ⟨{ n with state := .waiting caller [] }, none⟩
  | .waiting t ts => ⟨{ n with state := .waiting t (ts ++ [caller]) }, none⟩

theorem notifySignal_wakes_and_clears_word (n : NotificationObj) (t : ThreadId)
    (ts : List ThreadId) (b : BitVec 64) (h : n.state = .waiting t ts) :
    let r := notifySignal n b
    r.awakened = some (t, b) ∧ r.next.badge = 0 ∧ r.next.waitQueue = ts ∧
      r.next.state = .ofQueue ts := by
  cases n with
  | mk _ s _ _ =>
    cases h
    cases ts <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem notifySignal_wakes_head :
    let r := notifySignal { state := .waiting 3 [4] } 7
    r.next.waitQueue = [4] ∧ r.awakened = some (3, 7) := by decide

theorem notifySignal_bound_receive (id t : Nat) (b : BitVec 64) :
    notifySignal ⟨id, .idle, some t, true⟩ b =
      ⟨⟨id, .idle, some t, false⟩, some (t,b)⟩ := rfl

theorem notifyWait_joins_fifo (id caller head : ThreadId) (tail : List ThreadId)
    (bound : Option ThreadId) (blocked : Bool) :
    notifyWait ⟨id, .waiting head tail, bound, blocked⟩ caller =
      ⟨⟨id, .waiting head (tail ++ [caller]), bound, blocked⟩, none⟩ ∧
    notifyWait ⟨id, .idle, bound, blocked⟩ caller =
      ⟨⟨id, .waiting caller [], bound, blocked⟩, none⟩ := ⟨rfl, rfl⟩

theorem notifyWait_consumes_active_word_once (n : NotificationObj) (caller other : ThreadId)
    (word : BitVec 64) (nz : word ≠ 0) (h : n.state = .active word nz) :
    let r := notifyWait n caller
    r.awakened = some (caller, word) ∧ r.next.state = .idle ∧ r.next.badge = 0 ∧
      (notifyWait r.next other).awakened = none ∧
      (notifyWait r.next other).next.waitQueue = [other] := by
  cases n with
  | mk _ s _ _ => cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- OR laws apply only while signals accumulate. An idle blocked receiver
consumes the first signal, making signal order observable. -/
@[expose] def NotificationObj.Accumulating (n : NotificationObj) : Prop :=
  match n.state with
  | .idle => n.blockedReceiver = none
  | .active .. => True
  | .waiting .. => False

theorem notification_accumulating_witness :
    NotificationObj.Accumulating {} ∧
    NotificationObj.Accumulating { state := .active 1 (by decide) } := ⟨rfl, trivial⟩

theorem notifySignal_latches (n : NotificationObj) (b : BitVec 64)
    (h : n.Accumulating) :
    (notifySignal n b).next.Accumulating ∧ (notifySignal n b).awakened = none ∧
    (notifySignal n b).next.badge = n.badge ||| b := by
  rcases n with ⟨i, s, t, blocked⟩
  cases s with
  | waiting => exact False.elim h
  | idle =>
    change (if blocked then t else none) = none at h
    have hz : (0 : BitVec 64) ||| b = b := BitVec.zero_or
    by_cases z : b = 0
    · subst b
      simp only [notifySignal, NotificationObj.blockedReceiver, h,
        show NotificationState.ofWord 0 = .idle from rfl, NotificationObj.Accumulating, NotificationObj.badge, hz, and_self]
    · simp only [notifySignal, NotificationObj.blockedReceiver, h, NotificationState.ofWord,
        dite_eq_right z, NotificationObj.Accumulating, NotificationObj.badge, hz, and_self]
  | active old nz =>
    have ne : old ||| b ≠ 0 := fun eq => nz (BitVec.or_eq_zero_iff.mp eq).1
    simp only [notifySignal, NotificationState.ofWord, dite_eq_right ne,
      NotificationObj.Accumulating, NotificationObj.badge, and_self]

theorem notifySignal_badge_or_assoc (n : NotificationObj) (b₁ b₂ : BitVec 64)
    (h : n.Accumulating) :
    (notifySignal (notifySignal n b₁).next b₂).next.badge =
      (notifySignal n (b₁ ||| b₂)).next.badge := by
  rw [(notifySignal_latches _ b₂ (notifySignal_latches n b₁ h).1).2.2, (notifySignal_latches n b₁ h).2.2,
      (notifySignal_latches n (b₁ ||| b₂) h).2.2, BitVec.or_assoc]

theorem notifySignal_badge_or_comm (n : NotificationObj) (b₁ b₂ : BitVec 64)
    (h : n.Accumulating) :
    (notifySignal (notifySignal n b₁).next b₂).next.badge =
      (notifySignal (notifySignal n b₂).next b₁).next.badge := by
  rw [notifySignal_badge_or_assoc n b₁ b₂ h, notifySignal_badge_or_assoc n b₂ b₁ h,
      BitVec.or_comm b₁ b₂]

theorem notifySignal_badge_or_idem (n : NotificationObj) (b : BitVec 64)
    (h : n.Accumulating) :
    (notifySignal (notifySignal n b).next b).next.badge = (notifySignal n b).next.badge := by
  rw [notifySignal_badge_or_assoc n b b h, BitVec.or_self]

/-- A signal never lengthens the wait queue. -/
theorem notifySignal_queue_sublist (n : NotificationObj) (b : BitVec 64) :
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

/-- The thread a signal wakes has left the wait queue. It was either queued on
the notification or is the bound thread recorded as blocked. -/
theorem notifySignal_wake {n : NotificationObj} {b b' : BitVec 64} {w : ThreadId}
    (h : (notifySignal n b).awakened = some (w, b')) (nd : n.waitQueue.Nodup) :
    w ∉ (notifySignal n b).next.waitQueue ∧
      (w ∈ n.waitQueue ∨ (n.boundBlocked = true ∧ n.boundTcb = some w)) := by
  rcases n with ⟨i, state, bound, blocked⟩
  cases state with
  | idle =>
    cases blocked with
    | false => simp [notifySignal, NotificationObj.blockedReceiver] at h
    | true =>
      cases bound with
      | none => simp [notifySignal, NotificationObj.blockedReceiver] at h
      | some t =>
        simp [notifySignal, NotificationObj.blockedReceiver] at h
        exact ⟨by simp [notifySignal, NotificationObj.blockedReceiver, NotificationObj.waitQueue],
          Or.inr ⟨rfl, congrArg some h.1⟩⟩
  | waiting t ts =>
    simp [notifySignal] at h
    have nd' : (t :: ts).Nodup := nd
    have queue : (notifySignal ⟨i, .waiting t ts, bound, blocked⟩ b).next.waitQueue = ts := by
      cases ts <;> rfl
    refine ⟨?_, Or.inl (h.1 ▸ List.mem_cons_self)⟩
    rw [queue, ← h.1]
    exact (List.nodup_cons.mp nd').1
  | active word nz => simp [notifySignal] at h

/-- A wait either consumes the pending word or joins the back of the queue. -/
theorem notifyWait_queue (n : NotificationObj) (t : ThreadId) :
    ((notifyWait n t).awakened = none ∧ (notifyWait n t).next.waitQueue = n.waitQueue ++ [t]) ∨
    ((∃ b, (notifyWait n t).awakened = some (t, b)) ∧ (notifyWait n t).next.waitQueue = []) := by
  rcases n with ⟨i, state, bound, blocked⟩
  cases state with
  | idle => exact Or.inl ⟨rfl, rfl⟩
  | waiting h ts => exact Or.inl ⟨rfl, rfl⟩
  | active w nz => exact Or.inr ⟨⟨w, rfl⟩, rfl⟩

end Aul4
end
