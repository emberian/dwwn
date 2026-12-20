module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.BunchedUmem.GuardedWrite
public import Aurora.OS.Kernel.SoonSlot

/-!
# Standing reactions

The publisher supplies a trusted append index. The receiver may see duplicates
and reordered deliveries. A jump beyond the 512-entry window retires its old
prefix, including holes. Only a charged kernel invocation commits a receipt.
-/
public section

namespace Aurora.Core.Umem

/-- Observable anchors and sensory snapshots are different even at equal
digest bytes. Other exclusive resources and malformed pairs are opaque. -/
@[expose] def observableCell : Option ExclKind × Option ByteArray → Option (ByteArray ⊕ ByteArray)
  | (some (.anchoredCell d), none) => some (.inl d)
  | (none, some d) => some (.inr d)
  | _ => none

theorem observableCell_opaque (k : ExclKind) (opaqueKind : ∀ d, k ≠ .anchoredCell d) :
    observableCell (some k, none) = none := by
  cases k with
  | anchoredCell d => exact False.elim (opaqueKind d rfl)
  | _ => rfl

/-- The journal indexes touched leaf addresses in the old and new guarded
views. Check the frustum before resolving either view. Both deletion and
changes of cell kind invalidate, without enumerating siblings. -/
@[expose] def diffSince (allowsRead : NibPath → Bool) (old new : UmemView)
    (touched : SupportSet) : SupportSet :=
  touched.filter fun p => allowsRead p &&
    decide (observableCell (guardedReads p old) ≠ observableCell (guardedReads p new))

theorem diffSince_exact (allowsRead : NibPath → Bool) (old new : UmemView)
    (touched : SupportSet) (p : NibPath) :
    p ∈ diffSince allowsRead old new touched ↔
      p ∈ touched ∧ allowsRead p = true ∧
        observableCell (guardedReads p old) ≠ observableCell (guardedReads p new) := by
  rw [diffSince, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]

theorem diffSince_complete (allowsRead : NibPath → Bool) (old new : UmemView)
    (touched : SupportSet)
    (frame : ∀ p, p ∉ touched →
      observableCell (guardedReads p old) = observableCell (guardedReads p new))
    (p : NibPath) :
    p ∈ diffSince allowsRead old new touched ↔
      allowsRead p = true ∧ observableCell (guardedReads p old) ≠ observableCell (guardedReads p new) := by
  rw [diffSince_exact]
  exact ⟨And.right, fun h => ⟨by
    by_cases m : p ∈ touched
    · exact m
    · exact False.elim (h.2 (frame p m)), h⟩⟩

end Aurora.Core.Umem

namespace Aurora.OS.OpenWorld
open Aurora.Core Aurora.Core.Syntax Aurora.Core.Umem

structure SlidingReactionBitmap512 where
  base : Nat
  bits : BitVec 512

namespace SlidingReactionBitmap512

/-- A set bit or a retired sequence. Lookup beyond the right boundary
returns false by the zero-extension semantics of getLsbD. -/
@[expose] def seen (w : SlidingReactionBitmap512) (i : Nat) : Bool :=
  decide (i < w.base) || w.bits.getLsbD (i - w.base)

/-- One bounded-width shift and OR, even for a gap exceeding the window.
Sequence arithmetic assumes machine-sized indices without wraparound. -/
@[expose] def record (w : SlidingReactionBitmap512) (i : Nat) : SlidingReactionBitmap512 :=
  let b := max w.base (i - 511)
  ⟨b, (w.bits >>> (b - w.base)) ||| BitVec.twoPow 512 (i - b)⟩

/-- Complete replay semantics. Older holes in the surviving window
remain holes, so a delayed delivery can still trigger a callback. -/
theorem seen_record (w : SlidingReactionBitmap512) (i j : Nat)
    (fresh : w.seen i = false) :
    (w.record i).seen j = true ↔
      j < i - 511 ∨ j = i ∨ w.seen j = true := by
  have hi : w.base ≤ i := by
    simp only [seen, Bool.or_eq_false_iff, decide_eq_false_iff_not] at fresh
    exact Nat.le_of_not_gt fresh.1
  let b := max w.base (i - 511)
  have width : i - b < 512 := by unfold b; omega
  change (decide (j < b) || ((w.bits >>> (b - w.base)) |||
    BitVec.twoPow 512 (i - b)).getLsbD (j - b)) = true ↔ _
  rw [Bool.or_eq_true, decide_eq_true_eq]
  by_cases lt : j < b
  · refine iff_of_true (.inl lt) ?_
    by_cases low : j < i - 511
    · exact .inl low
    · have hj : j < w.base := by unfold b at lt; omega
      exact .inr (.inr (by simp only [seen, hj, decide_true, Bool.true_or]))
  · have eq : b - w.base + (j - b) = j - w.base := by unfold b at *; omega
    have same : i - b = j - b ↔ j = i := by unfold b at *; omega
    have ge : ¬ j < w.base := by unfold b at lt; omega
    have high : ¬ j < i - 511 := by unfold b at lt; omega
    simp only [lt, false_or, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, eq,
      BitVec.getLsbD_twoPow, width, decide_true, Bool.true_and, Bool.or_eq_true,
      decide_eq_true_eq, same, high, seen, ge]
    exact or_comm

end SlidingReactionBitmap512

/-- An append-only stream segment. Absolute indices do not change on append. -/
structure EventStream (α : Type) where
  streamId : Nat
  cursorSeq : Nat
  events : List α

@[expose] def EventStream.append {α : Type} (s : EventStream α) (tail : List α) :
    EventStream α := { s with events := s.events ++ tail }

theorem EventStream.append_preserves {α : Type} (s : EventStream α) (tail : List α)
    (n : Nat) (inside : n < s.events.length) :
    (s.append tail).events[n]? = s.events[n]? ∧
    (s.append tail).cursorSeq + n = s.cursorSeq + n :=
  ⟨List.getElem?_append_left inside, rfl⟩

/-- One push segment per journal turn. A hidden-only change delivers no events. -/
@[expose] def EventStream.ofDiff (streamId cursorSeq : Nat) (allowsRead : NibPath → Bool)
    (old new : UmemView) (touched : SupportSet) : EventStream NibPath :=
  ⟨streamId, cursorSeq, diffSince allowsRead old new touched⟩

/-- A registered callback must be persistent and free of outstanding DMA.
A filter acts on the very value passed to the continuation. -/
structure ReactiveTrigger (Sig : AlgSig) (Φ : List (Ty Sig × SecrecyLabel))
    (p q : Nat) (state payload : Ty Sig) where
  streamId : Nat
  accepts : payload.denote → Bool
  callback : DelimitedResumption Sig Φ p q state payload
  persistent : hasExcl callback.pHeld = false
  software : callback.hasDmaInFlight = false
  budget : (callback.continuationBudget == 0) = false
  covers : (dynamicCostProfile callback.resumeTerm).wcetSteps ≤ callback.continuationBudget

namespace ReactiveTrigger

/-- One receiver per registered trigger, with its own sporadic server. -/
structure Receiver where
  window : SlidingReactionBitmap512
  schedule : SchedCtx
  lastRun : Nat

variable {Sig : AlgSig} {Φ : List (Ty Sig × SecrecyLabel)}
  {p q : Nat} {state payload : Ty Sig}

abbrev Response (ty : Ty Sig) := StepOutcome ty.denote × StepObs

/-- Receiver-local invocation context (the publisher supplies only the payload). -/
structure Delivery (Sig : AlgSig) (Φ : List (Ty Sig × SecrecyLabel)) (payload : Ty Sig) where
  value : payload.denote
  tick : Nat
  banks : SpaceBankTable
  φ : PhiEnv Φ
  frame : MachineState

variable (t : ReactiveTrigger Sig Φ p q state payload)

@[expose] def invoke (s : Receiver) (e : Delivery Sig Φ payload) :
    SlotOpResult Sig Φ p q state payload :=
  resumeSoonSlot e.banks (t.callback.liveSlot s.schedule s.lastRun) t.callback.gen
    e.tick e.value e.φ e.frame

/-- A trap is a real, metered invocation. A failure of admission leaves
the replay bit clear, allowing a retry after replenishment. -/
@[expose] def deliver (s : Receiver) (streamId seq : Nat) (e : Delivery Sig Φ payload) :
    Receiver × Option (Response state) :=
  if streamId != t.streamId || s.window.seen seq || !t.accepts e.value then (s, none)
  else
    match t.invoke s e with
    | .finished next _ response =>
      (⟨s.window.record seq, next.schedule, next.lastRun⟩, some response)
    | _ => (s, none)

theorem replay_rejected (s : Receiver) (streamId seq : Nat) (e : Delivery Sig Φ payload)
    (seen : s.window.seen seq = true) :
    t.deliver s streamId seq e = (s, none) := by
  simp only [deliver, seen, Bool.or_true, Bool.true_or, ↓reduceIte]

theorem deliver_records (s : Receiver) (streamId seq : Nat) (e : Delivery Sig Φ payload)
    (post : Receiver) (r : Response state)
    (ok : t.deliver s streamId seq e = (post, some r)) :
    post.window.seen seq = true ∧
    ∀ j, s.window.seen j = true → post.window.seen j = true := by
  unfold deliver at ok
  split at ok
  · cases ok
  rename_i allowed
  have fresh : s.window.seen seq = false := by
    cases h : s.window.seen seq
    · rfl
    · simp only [h, Bool.or_true, Bool.true_or, not_true_eq_false] at allowed
  split at ok
  · cases ok
    exact ⟨(s.window.seen_record seq seq fresh).mpr (.inr (.inl rfl)),
      fun j h => (s.window.seen_record seq j fresh).mpr (.inr (.inr h))⟩
  · cases ok

/-- Consume every arrival, keeping earlier receipts even if a later event
is unroutable, filtered out, underfunded, or revoked. -/
@[expose] def runFrom (streamId : Nat) (s : Receiver) (seq : Nat) :
    List (Delivery Sig Φ payload) → Receiver × List (Response state)
  | [] => (s, [])
  | e :: es =>
    let step := t.deliver s streamId seq e
    let rest := runFrom streamId step.1 (seq + 1) es
    (rest.1, step.2.toList ++ rest.2)

@[expose] def run (s : Receiver) (xs : EventStream (Delivery Sig Φ payload)) :
    Receiver × List (Response state) :=
  t.runFrom xs.streamId s xs.cursorSeq xs.events

/-- An earlier receipt survives any batch, including skipped events and jumps. -/
theorem runFrom_preserves_seen (streamId : Nat) (s : Receiver) (start j : Nat)
    (es : List (Delivery Sig Φ payload)) (seen : s.window.seen j = true) :
    (t.runFrom streamId s start es).1.window.seen j = true := by
  induction es generalizing s start with
  | nil => exact seen
  | cons e es ih =>
    rw [runFrom]
    apply ih
    generalize h : t.deliver s streamId start e = step
    obtain ⟨post, _ | r⟩ := step
    · unfold deliver at h
      split at h
      · cases h; exact seen
      · split at h
        · cases h
        · cases h; exact seen
    · exact (t.deliver_records s streamId start e post r h).2 j seen

/-- Even a replay under a different payload after arbitrary interleavings
cannot re-evaluate the term or debit the schedule. -/
theorem replay_after_interleavings (s post : Receiver) (seq : Nat)
    (e altered : Delivery Sig Φ payload) (r : Response state)
    (ok : t.deliver s t.streamId seq e = (post, some r))
    (batches : List (EventStream (Delivery Sig Φ payload))) :
    let last := batches.foldl (fun a xs => (t.run a xs).1) post
    t.deliver last t.streamId seq altered = (last, none) := by
  apply t.replay_rejected
  have seen := (t.deliver_records _ _ _ _ _ _ ok).1
  clear ok
  induction batches generalizing post with
  | nil => exact seen
  | cons xs rest ih =>
    rw [List.foldl_cons]
    exact ih _ (t.runFrom_preserves_seen xs.streamId post xs.cursorSeq seq xs.events seen)

@[expose] def evaluate (e : Delivery Sig Φ payload) : Response state :=
  evalSem (PhiEnv.cons (ty := payload) (sec := .pub) e.value e.φ)
    .nil { e.frame with meter := t.callback.continuationBudget } t.callback.resumeTerm

@[expose] def Eligible (e : Delivery Sig Φ payload) : Prop :=
  t.accepts e.value = true ∧
  isBankGenerationLive e.banks t.callback.ownerBank t.callback.ownerGeneration = true

theorem deliver_charged (s : Receiver) (seq : Nat) (e : Delivery Sig Φ payload)
    (next : SchedCtx) (eligible : t.Eligible e)
    (fresh : s.window.seen seq = false) (wf : SchedCtxWellFormed s.schedule)
    (mono : s.lastRun ≤ e.tick)
    (debit : consumeWcet s.schedule e.tick t.callback.continuationBudget = some next) :
    t.deliver s t.streamId seq e =
      (⟨s.window.record seq, next, e.tick⟩, some (t.evaluate e)) := by
  have grade : resumptionGrade t.callback.pHeld = .omega := by
    rw [resumptionGrade, t.persistent]; rfl
  simp [deliver, invoke, fresh, eligible.1, resumeSoonSlot, DelimitedResumption.liveSlot,
    slotInFlightAt, eligible.2, Nat.not_lt.mpr mono, t.budget, Nat.not_lt.mpr t.covers, wf,
    debit, t.software, grade, evaluate]

/-- No bound on the number of arrivals. Funding is exactly the kernel
schedule trace, independent of the trigger's execution. Every invocation
gets its own payload, clock and live bank check. -/
theorem multi_fire (s : Receiver) (seq : Nat) (es : List (Delivery Sig Φ payload))
    (final : SchedCtx)
    (eligible : ∀ e ∈ es, t.Eligible e)
    (clean : ∀ n, seq ≤ n → s.window.seen n = false)
    (wf : SchedCtxWellFormed s.schedule)
    (funded : runWcetTrace s.schedule s.lastRun
      (es.map (fun e => (e.tick, t.callback.continuationBudget))) = some final) :
    let result := t.run s ⟨t.streamId, seq, es⟩
    result.1.schedule = final ∧ result.2 = es.map t.evaluate ∧
    ∀ n, seq + es.length ≤ n → result.1.window.seen n = false := by
  unfold run
  dsimp only
  induction es generalizing s seq with
  | nil =>
    simp only [List.map_nil, runWcetTrace, Option.some.injEq] at funded
    exact ⟨funded, rfl, clean⟩
  | cons e es ih =>
    rw [List.map_cons, runWcetTrace] at funded
    split at funded
    case isFalse => contradiction
    rename_i mono
    obtain ⟨next, debit, rest⟩ := Option.bind_eq_some_iff.mp funded
    have fresh := clean seq (Nat.le_refl _)
    let post : Receiver := ⟨s.window.record seq, next, e.tick⟩
    have clean' : ∀ n, seq + 1 ≤ n → post.window.seen n = false := by
      intro n later
      apply Bool.eq_false_iff.mpr
      unfold Ne
      rw [show post.window = s.window.record seq by rfl, s.window.seen_record seq n fresh,
        clean n (by omega)]
      simp only [Bool.false_eq_true, or_false]
      omega
    have wf' := (consumeWcet_total_Replenished_le_budgetB _ _ _ _ wf debit).2.2
    have tail := ih post (seq + 1) (fun x hx => eligible x (List.mem_cons_of_mem _ hx))
      clean' wf' rest
    rw [runFrom, t.deliver_charged s seq e next (eligible e List.mem_cons_self) fresh wf mono debit]
    exact ⟨tail.1, congrArg (List.cons (t.evaluate e)) tail.2.1,
      fun n hn => tail.2.2 n (by rw [List.length_cons] at hn; omega)⟩

namespace Regression

/-- Every distinct payload is returned as-is, one tick per charge. -/
@[expose] def echo : ReactiveTrigger stdAlgSig [] 0 0 (.word 64) (.word 64) where
  streamId := 5
  accepts := fun _ => true
  callback :=
    { soonSlotExampleResumption false .hole with
      resumeTerm := .ret (Nat.le_refl 0) (.phiVar (.here rfl) .nil) }
  persistent := rfl
  software := rfl
  budget := rfl
  covers := Nat.le_refl 1

@[expose] def events (st : MachineState) (n : Nat) :
    List (BitVec 64) → List (Delivery stdAlgSig [] (.word 64))
  | [] => []
  | v :: vs => ⟨v, n, soonSlotExampleBanks 3, .nil, st⟩ :: events st (n + 1) vs

@[expose] def ready (n : Nat) : SchedCtx := ⟨1, 1, 1, [⟨1, n⟩], 0⟩

theorem debit (n : Nat) : consumeWcet (ready n) n 1 = some (ready (n + 1)) := by
  simp only [consumeWcet, ready, SchedCtx.headRefill, eligibleBudget, drainEligible,
    Nat.le_refl, ↓reduceIte]
  rfl

@[expose] def firstEvent : Delivery stdAlgSig [] (.word 64) :=
  ⟨(7 : BitVec 64), 0, soonSlotExampleBanks 3, .nil,
    { pc := 0, regs := fun _ => 0, mem := fun _ _ => 0, transcript := [],
      squeezeCursor := 0, meter := 0 }⟩

@[expose] def initial : Receiver := ⟨⟨0, 0⟩, ready 0, 0⟩

theorem first_delivery :
    echo.Eligible firstEvent ∧ SchedCtxWellFormed initial.schedule ∧
    echo.deliver initial 5 0 firstEvent =
      (⟨initial.window.record 0, ready 1, 0⟩, some (echo.evaluate firstEvent)) := by
  have h : echo.Eligible firstEvent := ⟨rfl, rfl⟩
  have wf : SchedCtxWellFormed initial.schedule := ⟨by decide, by decide, by decide, by decide⟩
  exact ⟨h, wf, echo.deliver_charged initial 0 firstEvent (ready 1) h
    (by simp [initial, SlidingReactionBitmap512.seen]) wf
    (Nat.le_refl _) (debit 0)⟩

/-- The schedule admits arbitrarily long streams, even past the first
bitmap rollover. No assumptions on the number of ticks or the payloads. -/
theorem echo_stream (st : MachineState) (vs : List (BitVec 64)) :
    let result := echo.run ⟨⟨0, 0⟩, ready 0, 0⟩ ⟨5, 0, events st 0 vs⟩
    result.1.schedule = ready vs.length ∧
    result.2 = vs.map (fun v => (.ok v { st with meter := 1 }, StepObs.empty)) := by
  have eligible (n : Nat) : ∀ e ∈ events st n vs, echo.Eligible e := by
    induction vs generalizing n with
    | nil => simp only [events, List.not_mem_nil, false_implies, implies_true]
    | cons v vs ih =>
      intro e h
      rw [events, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨rfl, rfl⟩
      · exact ih _ _ h
  have funded (n prev : Nat) (le : prev ≤ n) :
      runWcetTrace (ready n) prev
        ((events st n vs).map (fun e => (e.tick, echo.callback.continuationBudget))) =
      some (ready (n + vs.length)) := by
    clear eligible
    induction vs generalizing n prev with
    | nil => rfl
    | cons v vs ih =>
      rw [events, List.map_cons, runWcetTrace, ite_eq_left le]
      change (consumeWcet (ready n) n 1).bind _ = _
      rw [debit, Option.bind_some, List.length_cons,
        show n + (vs.length + 1) = n + 1 + vs.length by omega]
      exact ih (n + 1) n (Nat.le_succ n)
  have actual := echo.multi_fire ⟨⟨0, 0⟩, ready 0, 0⟩ 0 (events st 0 vs) _
    (eligible 0) (by intro n _; simp [SlidingReactionBitmap512.seen])
    (by exact ⟨by decide, by decide, by decide, by decide⟩) (funded 0 0 (Nat.le_refl _))
  rw [Nat.zero_add] at actual
  refine ⟨actual.1, actual.2.1.trans ?_⟩
  clear actual funded eligible
  suffices ∀ n, (events st n vs).map echo.evaluate =
      vs.map (fun v => (.ok v { st with meter := 1 }, StepObs.empty)) from this 0
  intro n
  induction vs generalizing n with
  | nil => rfl
  | cons v vs ih =>
    rw [events, List.map_cons, List.map_cons, ih]
    rfl

end Regression

end ReactiveTrigger

end Aurora.OS.OpenWorld
end
