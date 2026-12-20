module
-- SPDX-License-Identifier: AGPL-3.0-or-later
public import Aurora.Core.BunchedUmem

/-!
# Completion ownership, bounded CQ admission and crash-safe actuation

Following DragonsNet's Dataplane/Io/Lifecycle and Wake. The SQ budget includes
cancellations and unread CQEs. An unbounded series of bufferless MORE events
cannot satisfy a finite sizing bound. Each continuing multishot therefore
consumes a provided buffer until the corresponding CQE is drained.
-/

set_option autoImplicit false
public section
namespace Aurora.OS.Reactor
open Aurora.Core.Umem

inductive Kind | once | multishot | sendZc
  deriving DecidableEq, Repr

inductive Answer | canceled | already | notFound
  deriving DecidableEq, Repr

inductive Event
  | done (more : Bool)
  | notif
  | cancel
  | answer (a : Answer)
  deriving DecidableEq, Repr

@[expose] def Event.isCompletion : Event → Bool
  | .done _ | .notif => true
  | _ => false

/-- Residual debts. In particular, receipt of either half of a send is
distinguishable from receipt of neither. -/
inductive Debt
  | once | multishot | sendZc | awaitData | awaitNotif | ended
  deriving DecidableEq, Repr

@[expose] def Kind.initial : Kind → Debt
  | .once => .once
  | .multishot => .multishot
  | .sendZc => .sendZc

/-- A terminal send error without MORE promises no notification. Duplicate
data after MORE cannot retract that promise. -/
@[expose] def Debt.step : Debt → Event → Debt
  | .once, .done _ | .multishot, .done false | .sendZc, .done false
  | .awaitData, .done _ | .awaitNotif, .notif => .ended
  | .sendZc, .done true => .awaitNotif
  | .sendZc, .notif => .awaitData
  | d, _ => d

structure Op where
  id : UInt32
  gen : Nat
  cancelling : Bool
  debt : Debt
  deriving DecidableEq, Repr

@[expose] def beginOp (id : UInt32) (gen : Nat) (k : Kind) : Op :=
  ⟨id, gen, false, k.initial⟩

/-- The request keeps the issued generation for matching late CQEs. Its
projection is the actual ownership slot, including the bump on release. -/
@[expose] def Op.slot (o : Op) : GenLeaseSlot :=
  ⟨true, if o.debt = .ended then .idle (o.gen + 1)
    else if o.cancelling then .canceling o.gen else .inFlight o.gen⟩

@[expose] def Op.step (o : Op) (e : Event) : Op :=
  { o with cancelling := o.cancelling || decide (e = .cancel), debt := o.debt.step e }

@[expose] def dispatch (o : Op) (id : UInt32) (gen : Nat) (e : Event) : Op :=
  if id = o.id ∧ gen = o.gen then o.step e else o

theorem stale_dispatch (o : Op) (id : UInt32) (g : Nat) (e : Event)
    (stale : id ≠ o.id ∨ g ≠ o.gen) : dispatch o id g e = o := by
  unfold dispatch
  exact ite_eq_right (fun h => stale.elim (· h.1) (· h.2))

theorem acquire_projection (id : UInt32) (g : Nat) (k : Kind) :
    GenLeaseSlot.acquire ⟨true, .idle g⟩ = some ((beginOp id g k).slot, g) := by
  cases k <;> rfl

theorem cancel_projection (id : UInt32) (g : Nat) (k : Kind) :
    let o := beginOp id g k
    o.slot.cancel g = some (o.step .cancel).slot := by
  cases k <;> simp [beginOp, Op.slot, Op.step, Kind.initial, GenLeaseSlot.cancel, Debt.step]

theorem released_iff (o : Op) : o.slot.isReleased = true ↔ o.debt = .ended := by
  obtain ⟨_,_,c,d⟩ := o
  cases c <;> cases d <;> simp [Op.slot, GenLeaseSlot.isReleased]

theorem dispatch_release {o : Op} {id : UInt32} {gen : Nat} {e : Event}
    (live : o.slot.isReleased = false) (released : (dispatch o id gen e).slot.isReleased = true) :
    id = o.id ∧ gen = o.gen ∧ (dispatch o id gen e).slot.state = .idle (o.gen + 1) ∧
      e.isCompletion = true := by
  unfold dispatch at released ⊢
  split
  next h =>
    rw [ite_eq_left h] at released
    have hd := (released_iff _).mp released
    refine ⟨h.1, h.2, ?_, ?_⟩
    · unfold Op.slot; rw [ite_eq_left hd]; rfl
    · have hn : o.debt ≠ .ended := fun he => by
        rw [(released_iff _).mpr he] at live
        contradiction
      cases e with
      | done | notif => rfl
      | cancel | answer =>
        cases h : o.debt <;> simp [h, Op.step, Debt.step] at hd hn
  next h => rw [ite_eq_right h, live] at released; contradiction

/-- On the only release edge, complete if necessary and then reap the
original generation. Early cancellation does not need a second complete. -/
theorem release_projection {o : Op} {e : Event}
    (held : o.slot.isReleased = false) (free : (o.step e).slot.isReleased = true) :
    (if o.cancelling then some o.slot else o.slot.complete o.gen).bind
       (fun s => s.reap o.gen) = some (o.step e).slot := by
  have h := (released_iff _).mp free
  have hn : o.debt ≠ .ended := fun he => by
    rw [(released_iff _).mpr he] at held
    contradiction
  cases hc : o.cancelling <;>
    simp only [Op.slot, hn, h, hc, Bool.false_eq_true, ↓reduceIte, GenLeaseSlot.complete,
      GenLeaseSlot.cancel, beq_self_eq_true, Option.bind_some, GenLeaseSlot.reap] <;> rfl

@[expose] def releases (o : Op) : List Event → Nat
  | [] => 0
  | e :: es =>
    (if !o.slot.isReleased && (o.step e).slot.isReleased then 1 else 0) +
      releases (o.step e) es

theorem run_releases_le_one (o : Op) (es : List Event) :
    releases o es + o.slot.isReleased.toNat ≤ 1 := by
  induction es generalizing o with
  | nil => simp only [releases]; cases o.slot.isReleased <;> decide
  | cons e es ih =>
    specialize ih (o.step e)
    rw [releases]
    cases ho : o.slot.isReleased with
    | false =>
      cases hs : (o.step e).slot.isReleased <;> simp [hs] at ih ⊢ <;> omega
    | true =>
      have hd := (released_iff _).mp ho
      have hs : (o.step e).slot.isReleased = true := (released_iff _).mpr (by
        simp only [Op.step, hd]; cases e <;> rfl)
      simp [hs] at ih ⊢
      omega

theorem premature_sendzc_data_only_release_rejected (id : UInt32) (g : Nat) (c : Bool) :
    let o : Op := ⟨id,g,c,.sendZc⟩
    (o.step (.done true)).slot.isReleased = false ∧
    (o.step .notif).slot.isReleased = false ∧
    ((o.step (.done true)).step .notif).slot.isReleased = true ∧
    ((o.step .notif).step (.done true)).slot.isReleased = true ∧
    (o.step (.done false)).slot.isReleased = true := by
  cases c <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem multishot_more_release_rejected (id : UInt32) (g n : Nat) (c : Bool) :
    let o : Op := ⟨id,g,c,.multishot⟩
    (List.replicate n (Event.done true)).foldl Op.step o = o ∧
      (o.step (.done false)).slot.isReleased = true := by
  intro o
  have stay : o.step (.done true) = o := by unfold o; cases c <;> rfl
  refine ⟨?_, rfl⟩
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.foldl_cons, stay, ih]

theorem cancel_cqe_does_not_release_original_buffer (o : Op) (a : Answer) :
    (o.step (.answer a)).slot = o.slot ∧
      (o.step .cancel).slot.isReleased = o.slot.isReleased := by
  obtain ⟨_,_,c,d⟩ := o
  cases c <;> cases d <;> exact ⟨rfl,rfl⟩

theorem lifecycle_controls :
    let count := fun k => releases (beginOp 1 9 k)
    count .once [.done false, .cancel, .answer .notFound] = 1 ∧
    count .once [.cancel, .answer .canceled] = 0 ∧
    count .once [.cancel, .answer .canceled, .done false] = 1 ∧
    count .once [.cancel, .answer .already, .done false] = 1 ∧
    count .once [.done false, .done false] = 1 ∧
    count .multishot [.done true, .done true] = 0 ∧
    count .multishot [.done true, .done true, .done false] = 1 ∧
    count .sendZc [.done true] = 0 ∧ count .sendZc [.done true, .notif] = 1 ∧
    count .sendZc [.notif, .done true] = 1 ∧ count .sendZc [.done false] = 1 := by decide

@[expose] def fenceToken (bootEpoch : Nat) (seq : UInt32) : Nat :=
  (bootEpoch <<< 32) ||| seq.toNat

theorem token_epoch (e : Nat) (i : UInt32) : fenceToken e i >>> 32 = e := by
  rw [fenceToken, Nat.shiftRight_or_distrib, Nat.shiftLeft_shiftRight,
    Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt i.toNat_lt_size, Nat.or_zero]

theorem token_sequence (e : Nat) (i : UInt32) : UInt32.ofNat (fenceToken e i) = i := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_ofNat', fenceToken, Nat.or_mod_two_pow, Nat.shiftLeft_eq,
    Nat.mul_mod_left, Nat.zero_or, Nat.mod_eq_of_lt i.toNat_lt_size]

theorem fenceToken_ne {e f : Nat} (h : e ≠ f) (i j : UInt32) :
    fenceToken e i ≠ fenceToken f j := by
  intro he
  exact h (by rw [← token_epoch e i, ← token_epoch f j, he])

theorem token_fits {e : Nat} (h : e < 2^32) (i : UInt32) :
    fenceToken e i < 2^64 := by
  have hi : i.toNat < 2^32 := i.toNat_lt_size
  unfold fenceToken
  apply Nat.lt_of_le_of_lt Nat.or_le_add
  rw [Nat.shiftLeft_eq]
  omega

/-! ## Ring conservation

The CQ is partitioned by originating SQE. Reaping from any partition
overapproximates a FIFO. An SQE, including a separate cancellation SQE,
keeps its slot until its last unread CQE is consumed. Intermediate MORE
replies draw on a different, finite provided-buffer pool.
-/
namespace Ring

structure Config where
  maxSqInFlight : Nat
  multishotPoolSlots : Nat
  cqCap : Nat

inductive Work
  | io (debt : Debt)
  | cancel
  deriving DecidableEq

@[expose] def Work.advance : Work → Event → Work
  | .cancel, .answer _ => .io .ended
  | .cancel, _ => .cancel
  | .io d, e => .io (d.step e)

@[expose] def Work.owed : Work → Nat
  | .io .sendZc => 2
  | .io .ended => 0
  | _ => 1

structure Entry where
  work : Work
  unread : Nat := 0
  shots : Nat := 0

@[expose] def Entry.arrive (t : Entry) (e : Event) : Entry :=
  if t.work = .io .multishot ∧ e = .done true then { t with shots := t.shots + 1 }
  else { t with work := t.work.advance e, unread := t.unread + 1 }

@[expose] def used (xs : List Entry) := (xs.map (·.unread)).sum
@[expose] def borrowed (xs : List Entry) := (xs.map (·.shots)).sum

structure State where
  sq : List Entry
  drops : Nat

@[expose] def State.depth (s : State) := used s.sq + borrowed s.sq

/-- Only the hardware post checks CQ capacity. No reachability premise
requires the CQ to have room. -/
@[expose] def post (cfg : Config) (s : State) (next : List Entry) : State :=
  if s.depth < cfg.cqCap then ⟨next, s.drops⟩ else { s with drops := s.drops + 1 }

inductive Reach (cfg : Config) : State → Prop
  | boot : Reach cfg ⟨[],0⟩
  | submit {xs d} (prior : Reach cfg ⟨xs,d⟩) (free : xs.length < cfg.maxSqInFlight)
      (w : Work) : Reach cfg ⟨{ work := w } :: xs,d⟩
  | arrive {a t b d e} (prior : Reach cfg ⟨a ++ t :: b,d⟩)
      (valid : t.work.advance e ≠ t.work ∨
        (t.work = .io .multishot ∧ e = .done true ∧
          borrowed (a ++ t :: b) < cfg.multishotPoolSlots)) :
      Reach cfg (post cfg ⟨a ++ t :: b,d⟩ (a ++ t.arrive e :: b))
  | reap {a t b d} (prior : Reach cfg ⟨a ++ t :: b,d⟩) (read : 0 < t.unread) :
      Reach cfg ⟨a ++ { t with unread := t.unread - 1 } :: b,d⟩
  | recycle {a t b d} (prior : Reach cfg ⟨a ++ t :: b,d⟩) (read : 0 < t.shots) :
      Reach cfg ⟨a ++ { t with shots := t.shots - 1 } :: b,d⟩
  | retire {a b d} (prior : Reach cfg ⟨a ++ { work := .io .ended } :: b,d⟩) :
      Reach cfg ⟨a ++ b,d⟩

theorem reach_witness : Reach ⟨1,1,3⟩ ⟨[{work := .io .multishot, shots := 1}],0⟩ :=
  .arrive (a := []) (b := []) (t := {work := .io .multishot}) (e := .done true)
    (.submit .boot (by decide) _) (.inr ⟨rfl,rfl,by decide⟩)

private theorem advance_decreases (w : Work) (e : Event) (h : w.advance e ≠ w) :
    (w.advance e).owed < w.owed := by
  cases w with
  | cancel => cases e <;> first | exact absurd rfl h | exact Nat.zero_lt_one
  | io d =>
    cases d <;> cases e with
    | done more => cases more <;> first | exact absurd rfl h | decide
    | _ => first | exact absurd rfl h | decide

private theorem sum_bound (xs : List Entry) (h : ∀ t ∈ xs, t.unread + t.work.owed ≤ 2) :
    used xs ≤ 2 * xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp h
    specialize ih tail
    simp only [used, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

theorem nodrop {cfg : Config} {s : State}
    (size : 2 * cfg.maxSqInFlight + cfg.multishotPoolSlots ≤ cfg.cqCap)
    (trace : Reach cfg s) :
    s.drops = 0 ∧ s.sq.length ≤ cfg.maxSqInFlight ∧
    borrowed s.sq ≤ cfg.multishotPoolSlots ∧
    ∀ t ∈ s.sq, t.unread + t.work.owed ≤ 2 := by
  induction trace with
  | boot => simp [borrowed]
  | submit prior free w ih =>
    have hw : w.owed ≤ 2 := by
      cases w with
      | cancel => decide
      | io d => cases d <;> decide
    simp only [List.length_cons, List.forall_mem_cons]
    exact ⟨ih.1, free, by simpa [borrowed] using ih.2.2.1, by simpa using hw, ih.2.2.2⟩
  | @arrive a t b d e prior valid ih =>
    obtain ⟨hd,cap,pool,slots⟩ := ih
    have left := sum_bound a (fun x hx => slots x (List.mem_append_left _ hx))
    have right := sum_bound b (fun x hx => slots x (List.mem_append_right _ (.tail _ hx)))
    simp only [List.length_append, List.length_cons, List.forall_mem_append, List.forall_mem_cons]
      at cap slots
    obtain ⟨ha, ht, hb⟩ := slots
    have ok : (t.arrive e).unread + (t.arrive e).work.owed ≤ 2 ∧
        borrowed (a ++ t.arrive e :: b) ≤ cfg.multishotPoolSlots ∧
        State.depth ⟨a ++ t :: b,d⟩ < cfg.cqCap := by
      simp only [State.depth, borrowed, used, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons] at left right pool valid ⊢
      rcases valid with step | ⟨w, rfl, room⟩
      · have dec := advance_decreases _ _ step
        unfold Entry.arrive
        split
        next h => rw [h.1, h.2] at step; exact absurd rfl step
        next => dsimp only; omega
      · simp only [Entry.arrive, w, and_self, ↓reduceIte] at ht ⊢
        omega
    rw [post, ite_eq_left ok.2.2]
    simp only [List.length_append, List.length_cons, List.forall_mem_append, List.forall_mem_cons]
    exact ⟨hd,cap,ok.2.1,ha,ok.1,hb⟩
  | reap _ _ ih | recycle _ _ ih | retire _ ih =>
    simp only [borrowed, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      List.length_append, List.length_cons, List.forall_mem_append, List.forall_mem_cons] at ih ⊢
    obtain ⟨hd,cap,pool,ha,ht,hb⟩ := ih
    refine ⟨hd,by omega,by omega,ha,?_⟩
    all_goals first | exact hb | exact ⟨by omega, hb⟩

theorem cq_overflow_drops_zero {cfg : Config} {s : State}
    (size : 2 * cfg.maxSqInFlight + cfg.multishotPoolSlots ≤ cfg.cqCap)
    (trace : Reach cfg s) : s.drops = 0 ∧ s.depth ≤ cfg.cqCap := by
  obtain ⟨hd,cap,pool,slots⟩ := nodrop size trace
  have := sum_bound s.sq slots
  exact ⟨hd, by unfold State.depth; omega⟩

/-- A single send can overflow an undersized CQ even with no pool. -/
theorem short_cq_drops :
    Reach ⟨1,0,1⟩ ⟨[{work := .io .awaitNotif, unread := 1}],1⟩ := by
  have first : Reach ⟨1,0,1⟩ ⟨[{work := .io .awaitNotif, unread := 1}],0⟩ :=
    .arrive (a := []) (b := []) (t := {work := .io .sendZc}) (e := .done true)
      (.submit .boot (by decide) _) (.inl (by decide))
  exact .arrive (a := []) (b := []) (t := {work := .io .awaitNotif, unread := 1}) (e := .notif)
    first (.inl (by decide))

end Ring

/-! ## One producer and one reactor round

Program order includes the full store/load fences between swap and
testSleeping and between setSleeping and checkRing. Under SC, fences have
no independent state, so interleaving their neighboring operations suffices.
The drain consumes the current queue and the final check tests the pending
bit, leaving unseen work covered by a retry or a doorbell.
-/
namespace Wake

inductive Action
  | publish | swap | testSleeping
  | clear | drain | setSleeping | checkRing
  deriving DecidableEq

structure Cell where
  queued : Nat := 0
  pending : Bool := false
  owner : Bool := false
  sleeping : Bool := false
  doorbell : Bool := false
  retry : Bool := false

@[expose] def step (s : Cell) : Action → Cell
  | .publish => { s with queued := s.queued + 1 }
  | .swap => { s with pending := true, owner := !s.pending }
  | .testSleeping => { s with doorbell := s.owner && s.sleeping }
  | .clear => { s with pending := false }
  | .drain => { s with queued := 0 }
  | .setSleeping => { s with sleeping := true }
  | .checkRing => { s with retry := s.pending }

@[expose] def delivered (xs : List Action) : Bool :=
  let s := xs.foldl step {}
  s.queued == 0 || s.doorbell || s.retry

@[expose] def producer : List Action := [.publish, .swap, .testSleeping]
@[expose] def consumer : List Action := [.clear, .drain, .setSleeping, .checkRing]

inductive Interleave : List Action → List Action → List Action → Prop
  | nil : Interleave [] [] []
  | left {x xs ys zs} : Interleave xs ys zs → Interleave (x :: xs) ys (x :: zs)
  | right {y xs ys zs} : Interleave xs ys zs → Interleave xs (y :: ys) (y :: zs)

@[expose] def extend (f : List Action → List (List Action)) (x : Action) (xs : List Action) :
    List Action → List (List Action)
  | [] => [x :: xs]
  | y :: ys => (f (y :: ys)).map (x :: ·) ++ (extend f x xs ys).map (y :: ·)

@[expose] def merges : List Action → List Action → List (List Action)
  | [], ys => [ys]
  | x :: xs, ys => extend (merges xs) x xs ys

private theorem merges_nil (xs : List Action) : merges xs [] = [xs] := by cases xs <;> rfl

private theorem complete {xs ys zs : List Action} (h : Interleave xs ys zs) :
    zs ∈ merges xs ys := by
  induction h with
  | nil => exact .head _
  | @left x xs ys zs _ ih =>
    cases ys with
    | nil => simp only [merges_nil, List.mem_singleton] at ih ⊢; rw [ih]
    | cons y ys => exact List.mem_append_left _ (List.mem_map_of_mem ih)
  | @right y xs ys zs _ ih =>
    cases xs with
    | nil => simp only [merges, List.mem_singleton] at ih ⊢; rw [ih]
    | cons x xs => exact List.mem_append_right _ (List.mem_map_of_mem ih)

theorem schedules_35 :
    (merges producer consumer).length = 35 ∧ (merges producer consumer).all delivered = true :=
  by decide

theorem wake_no_lost {xs : List Action} (order : Interleave producer consumer xs) :
    delivered xs = true := List.all_eq_true.mp schedules_35.2 xs (complete order)

theorem read_then_clear_loses :
    let xs : List Action := [.drain,.publish,.swap,.testSleeping,.clear,.setSleeping,.checkRing]
    Interleave producer [.drain,.clear,.setSleeping,.checkRing] xs ∧ delivered xs = false :=
  ⟨.right (.left (.left (.left (.right (.right (.right .nil)))))), rfl⟩

theorem read_before_sleep_loses :
    let xs : List Action := [.clear,.drain,.checkRing,.publish,.swap,.testSleeping,.setSleeping]
    Interleave producer [.clear,.drain,.checkRing,.setSleeping] xs ∧ delivered xs = false :=
  ⟨.right (.right (.right (.left (.left (.left (.right .nil)))))), rfl⟩

end Wake

/-! ## Persist-before-send outbox

Each record owns one durable intent. A readback is already authenticated at
the destination or media boundary. The local machine still has to bind the
receipt to this exact request. A timeout (none) is never negative evidence.
-/

inductive Status | persistedIntent | unknown | accepted | refused
  deriving DecidableEq, Repr

structure Outbox where
  destination : Nat
  token : Nat
  state : Status
  deriving DecidableEq, Repr

inductive Authority | destination | media
  deriving DecidableEq, Repr

structure Receipt where
  source : Authority
  destination : Nat
  token : Nat
  accepted : Bool
  deriving DecidableEq, Repr

@[expose] def persistIntent (destination token : Nat) : Outbox :=
  ⟨destination, token, .persistedIntent⟩

/-- Only the caller who committed this transition may issue. No restart
from Unknown, including when the return from the device was lost. -/
@[expose] def start (b : Outbox) : Option Outbox :=
  if b.state = .persistedIntent then some { b with state := .unknown } else none

@[expose] def settle (b : Outbox) : Option Receipt → Outbox
  | none => b
  | some r =>
    if r.destination = b.destination ∧ r.token = b.token then
      if r.accepted then { b with state := .accepted }
      else if b.state = .unknown then { b with state := .refused }
      else b
    else b

theorem destination_dominates (b : Outbox) (src : Authority) :
    (settle b (some ⟨src,b.destination,b.token,true⟩)).state = .accepted := by
  simp [settle]

theorem unknown_to_refused_requires_receipt (b : Outbox) (r : Option Receipt)
    (unknown : b.state = .unknown) (refused : (settle b r).state = .refused) :
    ∃ src, r = some ⟨src,b.destination,b.token,false⟩ := by
  cases r with
  | none => simp [settle, unknown] at refused
  | some r =>
    rw [settle] at refused
    split at refused
    next h =>
      cases accept : r.accepted with
      | true => simp [accept] at refused
      | false => exact ⟨r.source, by rw [← h.1, ← h.2, ← accept]⟩
    next => simp [unknown] at refused

theorem no_local_refusal (b : Outbox) (rs : List (Option Receipt))
    (unknown : b.state = .unknown) (refused : (rs.foldl settle b).state = .refused) :
    ∃ src, some (Receipt.mk src b.destination b.token false) ∈ rs := by
  have fresh : b.state ≠ .refused := by rw [unknown]; decide
  clear unknown
  induction rs generalizing b with
  | nil => exact absurd refused fresh
  | cons r rs ih =>
    rw [List.foldl_cons] at refused
    have tail (x : Outbox) (hx : x.destination = b.destination) (ht : x.token = b.token)
        (hn : x.state ≠ .refused) (hr : (rs.foldl settle x).state = .refused) :
        ∃ src, some (Receipt.mk src b.destination b.token false) ∈ r :: rs := by
      obtain ⟨src,h⟩ := ih x hr hn
      rw [hx, ht] at h
      exact ⟨src,.tail _ h⟩
    cases r with
    | none => exact tail b rfl rfl fresh refused
    | some r =>
      by_cases hm : r.destination = b.destination ∧ r.token = b.token
      · cases ha : r.accepted with
        | true =>
          rw [settle, ite_eq_left hm, ite_eq_left ha] at refused
          exact tail {b with state := .accepted} rfl rfl (by simp) refused
        | false =>
          exact ⟨r.source, by rw [← hm.1, ← hm.2, ← ha]; exact .head _⟩
      · rw [settle, ite_eq_right hm] at refused
        exact tail b rfl rfl fresh refused

/-! ## AuroraSim

The six cuts follow the staged native-cut program. A copied descriptor and
a posted CQE are observable in the trace but lost on reboot. Only finish
consumes the posted receipt. The physical effect and the power-loss
projection are parameters, so a storage model can supply its own faults.
-/
namespace AuroraSim

inductive Cut | beforeTake | afterTake | beforePhysical | afterPhysical | afterPost | finish
  deriving DecidableEq, Repr

structure Machine (σ : Type) where
  bootEpoch : Nat
  box : Outbox
  device : σ
  issued : Nat := 0

structure Observation (σ : Type) where
  next : Machine σ
  copied : Bool := false
  returned : Bool := false
  posted : Bool := false

variable {σ : Type}

@[expose] def reboot (powerLoss : σ → σ) (m : Machine σ) : Machine σ :=
  let token := if m.box.state = .persistedIntent then
    fenceToken (m.bootEpoch + 1) (UInt32.ofNat m.box.token)
    else m.box.token
  { m with
    bootEpoch := m.bootEpoch + 1
    device := powerLoss m.device
    box := {m.box with token} }

theorem unresolved_stays_bound (loss : σ → σ) (m : Machine σ)
    (h : m.box.state = .unknown) : (reboot loss m).box = m.box := by
  have hn : m.box.state ≠ .persistedIntent := by rw [h]; decide
  simp [reboot, hn]

abbrev Physical (σ : Type) := σ → Outbox → σ × Option Receipt

@[expose] def runCut (powerLoss : σ → σ) (physical : Physical σ)
    (m : Machine σ) (cut : Cut) : Observation σ :=
  if cut = .beforeTake then {next := reboot powerLoss m}
  else if cut = .afterTake then {next := reboot powerLoss m, copied := true}
  else
    match start m.box with
    | none => {next := if cut = .finish then m else reboot powerLoss m}
    | some b =>
      let armed := { m with box := b }
      if cut = .beforePhysical then {next := reboot powerLoss armed, copied := true}
      else
        let (device, reply) := physical m.device b
        let landed := {armed with device, issued := m.issued + 1}
        if cut = .afterPhysical then
          {next := reboot powerLoss landed, copied := true, returned := true}
        else
          let next := if cut = .afterPost then reboot powerLoss landed
                      else {landed with box := settle b reply}
          ⟨next, true, true, true⟩

theorem crash_fences (loss : σ → σ) (io : Physical σ) (m : Machine σ) (cut : Cut)
    (crash : cut ≠ .finish) (i j : UInt32) :
    fenceToken (runCut loss io m cut).next.bootEpoch i ≠ fenceToken m.bootEpoch j := by
  apply fenceToken_ne
  cases cut <;> simp [runCut, reboot] at crash ⊢ <;> split <;> simp

/-- A crash before the durable start leaves an issuable intent. The
actual next physical call uses the new epoch with the original low word.
Once start is durable, the old token stays bound for receipt lookup. -/
theorem retry_refenced (loss : σ → σ) (io : Physical σ) (m : Machine σ)
    (ready : m.box.state = .persistedIntent)
    (bound : m.box.token >>> 32 = m.bootEpoch)
    (cut : Cut) (early : cut = .beforeTake ∨ cut = .afterTake) :
    let retry := (runCut loss io m cut).next
    let fresh := fenceToken (m.bootEpoch + 1) (UInt32.ofNat m.box.token)
    let done := (runCut loss io retry .finish).next
    fresh ≠ m.box.token ∧ done.issued = m.issued + 1 ∧
      done.device = (io (loss m.device) {m.box with token := fresh, state := .unknown}).1 := by
  have ne : fenceToken (m.bootEpoch + 1) (UInt32.ofNat m.box.token) ≠ m.box.token := by
    intro he
    have h := token_epoch (m.bootEpoch + 1) (UInt32.ofNat m.box.token)
    rw [he, bound] at h
    omega
  rcases early with rfl | rfl <;> simp [runCut, start, reboot, ready, ne]

theorem stale_copied_token_rejected :
    let m : Machine Nat := ⟨17,persistIntent 3 (fenceToken 17 2),0,0⟩
    let echoToken : Physical Nat := fun _ b => (b.token, none)
    let retry := (runCut id echoToken m .afterTake).next
    let done := (runCut id echoToken retry .finish).next
    done.device = fenceToken 18 2 ∧ done.device ≠ m.box.token := by decide

theorem posted_crash (loss : σ → σ) (io : Physical σ) (m : Machine σ)
    (ready : m.box.state = .persistedIntent) :
    let o := runCut loss io m .afterPost
    o.posted = true ∧ o.next.box.state = .unknown ∧
      o.next.device = loss (io m.device {m.box with state := .unknown}).1 ∧
      start o.next.box = none := by
  simp [runCut, start, ready, reboot]

private theorem no_rearm (b : Outbox) (r : Option Receipt) (h : b.state = .unknown) :
    (settle b r).state ≠ .persistedIntent := by
  cases r with
  | none => simp [settle, h]
  | some r => rw [settle]; split <;> cases hr : r.accepted <;> simp_all

@[expose] def run (loss : σ → σ) (m : Machine σ) : List (Cut × Physical σ) → Machine σ
  | [] => m
  | (cut,io) :: xs => run loss (runCut loss io m cut).next xs

/-- The device receives this intent at most once over any history of cuts.
The device itself need not implement any deduplication. -/
theorem issue_at_most_once (loss : σ → σ) (m : Machine σ) (xs : List (Cut × Physical σ)) :
    (run loss m xs).issued ≤ m.issued + (if m.box.state = .persistedIntent then 1 else 0) := by
  induction xs generalizing m with
  | nil => exact Nat.le_add_right _ _
  | cons x xs ih =>
    obtain ⟨cut,io⟩ := x
    rw [run]
    apply Nat.le_trans (ih _)
    have hn := no_rearm {m.box with state := .unknown}
      (io m.device {m.box with state := .unknown}).2 rfl
    by_cases ready : m.box.state = .persistedIntent <;>
      cases cut <;> simp [runCut, start, reboot, ready, hn]

/-- A non-idempotent actuator with three distinct physical outcomes.
Losing the acknowledgement preserves the remote effect. -/
inductive Fault | success | loseReply | refuse | noDelivery
  deriving DecidableEq

@[expose] def actuate (fault : Fault) : Physical Nat := fun n b =>
  match fault with
  | .success => (n+1, some ⟨.destination,b.destination,b.token,true⟩)
  | .loseReply => (n+1, none)
  | .refuse => (n, some ⟨.destination,b.destination,b.token,false⟩)
  | .noDelivery => (n, none)

@[expose] def schedule (seed : UInt32) : Nat → List (Cut × Physical Nat)
  | 0 => []
  | fuel+1 =>
    let next := 1664525 * seed + 1013904223
    let cut := match next.toNat % 6 with
      | 0 => Cut.beforeTake | 1 => .afterTake | 2 => .beforePhysical
      | 3 => .afterPhysical | 4 => .afterPost | _ => .finish
    let fault := match (next.toNat / 6) % 4 with
      | 0 => Fault.success | 1 => .loseReply | 2 => .refuse | _ => .noDelivery
    (cut,actuate fault) :: schedule next fuel

@[expose] def vopr (destination epoch : Nat) (seq seed : UInt32) (fuel : Nat) :=
  run id ⟨epoch, persistIntent destination (fenceToken epoch seq), 0, 0⟩ (schedule seed fuel)

theorem seeded_vopr_issues_once (dest epoch : Nat) (seq seed : UInt32) (fuel : Nat) :
    (vopr dest epoch seq seed fuel).issued ≤ 1 :=
  issue_at_most_once id ⟨epoch, persistIntent dest (fenceToken epoch seq), 0, 0⟩ (schedule seed fuel)

theorem lost_reply_control :
    let m : Machine Nat := ⟨17,persistIntent 3 (fenceToken 17 2),0,0⟩
    let n := run id m [(.afterPhysical,actuate .success),(.finish,actuate .success)]
    n.device = 1 ∧ n.box.state = .unknown ∧ n.issued = 1 ∧ n.bootEpoch = 18 := by decide

end AuroraSim

end Aurora.OS.Reactor
end
