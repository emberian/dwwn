module

public import Aurora.Hardware.Silicon.PastAndRack
public import Aurora.Hardware.Silicon.Arithmetic
public import Aurora.Hardware.Silicon.GrayFifo
public import Aurora.Hardware.Silicon.Teal
public import Aurora.Hardware.Silicon.Emit

/-!
# Elastic in-order issue and retirement

The list has one entry per physical stage, oldest first. An empty stage accepts a
payload even when its output is blocked. A hazard inhibits the corresponding
stage's outgoing transfer. The producer holds an unaccepted offer for retry.
The architectural action of each instruction occurs once, at retirement.
-/

public section
namespace Aurora.Hardware

variable {I S : Type}

structure PipeTransfer (I : Type) where
  stages : List (Option I)
  retired : Option I
  inputReady : Bool

/-- Combinational ready propagates towards the source. Data advances by at
most one register. The empty chain is a direct valid/ready connection. -/
@[expose] def pipeCycle (offer : Option I) (hazard : Nat → Bool) :
    List (Option I) → Bool → PipeTransfer I
  | [], ready => ⟨[], if ready then offer else none, ready⟩
  | x :: xs, ready =>
    let fire := ready && !hazard xs.length
    let hold := x.isSome && !fire
    let r := pipeCycle offer hazard xs (!hold)
    ⟨(if hold then x else r.retired) :: r.stages, if fire then x else none, r.inputReady⟩

theorem pipeCycle_depth (offer : Option I) (hazard : Nat → Bool)
    (xs : List (Option I)) (ready : Bool) :
    (pipeCycle offer hazard xs ready).stages.length = xs.length := by
  induction xs generalizing ready with
  | nil => rfl
  | cons x xs ih => simp only [pipeCycle, List.length_cons, ih]

theorem pipeCycle_retains_valid (offer : Option I) (hazard : Nat → Bool)
    (x : I) (xs : List (Option I)) (ready : Bool)
    (h : ready = false ∨ hazard xs.length = true) :
    (pipeCycle offer hazard (some x :: xs) ready).stages =
      some x :: (pipeCycle offer hazard xs false).stages ∧
    (pipeCycle offer hazard (some x :: xs) ready).retired = none := by
  rcases h with h | h <;> simp [pipeCycle, h]

private theorem blocked (offer : Option I) (hazard : Nat → Bool) (xs : List (Option I)) :
    (pipeCycle offer hazard xs false).retired = none := by
  cases xs <;> rfl

private theorem stage_cons (x : Option I) (xs : List (Option I)) :
    (x :: xs).filterMap id = x.toList ++ xs.filterMap id := by cases x <;> rfl

/-- Conservation in order, including bubbles, local stalls and simultaneous
retire/issue. No assumption about how frequently the sink is ready. -/
theorem pipeCycle_order (offer : Option I) (hazard : Nat → Bool)
    (xs : List (Option I)) (ready : Bool) :
    let t := pipeCycle offer hazard xs ready
    t.retired.toList ++ t.stages.filterMap id =
      xs.filterMap id ++ (if t.inputReady then offer else none).toList := by
  induction xs generalizing ready with
  | nil => cases ready <;> simp [pipeCycle] <;> rfl
  | cons x xs ih =>
    have hh := ih false
    dsimp only at hh
    rw [blocked] at hh
    have ht := ih true
    dsimp only at ht
    rw [pipeCycle]
    cases x <;> cases ready <;> cases hazard xs.length <;>
      simp [stage_cons, ht] <;> simpa using hh

/-- Drain every pending instruction, skipping empty registers. -/
@[expose] def flushPipeline (step : S → I → S) (s : S) (xs : List (Option I)) : S :=
  (xs.filterMap id).foldl step s

@[expose] def retireOne (step : S → I → S) (s : S) (x : Option I) : S :=
  x.toList.foldl step s

/-- Flushing after an arbitrary hardware cycle agrees with either zero or one
ISA steps after flushing, according to the *input* handshake. -/
theorem burchDill_step_commutes (step : S → I → S) (s : S)
    (offer : Option I) (hazard : Nat → Bool) (xs : List (Option I)) (ready : Bool) :
    let t := pipeCycle offer hazard xs ready
    flushPipeline step (retireOne step s t.retired) t.stages =
      retireOne step (flushPipeline step s xs) (if t.inputReady then offer else none) := by
  have h := congrArg (fun l : List I => l.foldl step s) (pipeCycle_order offer hazard xs ready)
  simp only [List.foldl_append] at h
  exact h

/-- Concrete clocks used to drain a non-stalled chain. -/
@[expose] def drainCycles (step : S → I → S) : Nat → S → List (Option I) → S
  | 0, s, _ => s
  | k+1, s, xs =>
    let t := pipeCycle none (fun _ => false) xs true
    drainCycles step k (retireOne step s t.retired) t.stages

private theorem shiftOpen (x : Option I) (xs : List (Option I)) :
    pipeCycle none (fun _ => false) (x :: xs) true = ⟨xs ++ [none], x, true⟩ := by
  induction xs generalizing x with
  | nil => cases x <;> rfl
  | cons y ys ih =>
    rw [pipeCycle]
    simp [ih y]

/-- In particular the projection is reachable by k physical bubble cycles. -/
theorem flushPipeline_reachable (step : S → I → S) (k : Nat) (s : S)
    (xs : List (Option I)) (h : (xs.drop k).filterMap id = []) :
    drainCycles step k s xs = flushPipeline step s xs := by
  induction k generalizing s xs with
  | zero => simp only [List.drop_zero] at h; rw [drainCycles, flushPipeline, h]; rfl
  | succ k ih =>
    cases xs with
    | nil => simpa [drainCycles, pipeCycle, retireOne] using ih s [] (by simp)
    | cons x xs =>
      have ht : ((xs ++ [none]).drop k).filterMap id = [] := by
        rw [List.drop_append]
        simp only [List.drop_succ_cons] at h
        cases k - xs.length <;> simp [h]
      rw [drainCycles, shiftOpen]
      rw [ih _ _ ht]
      cases x <;> simp [flushPipeline, retireOne]

theorem full_stall_rejects_issue :
    (pipeCycle (some 3) (fun _ => false) [some 1, some 2] false).inputReady = false ∧
    (pipeCycle (some 3) (· == 1) [some 1, some 2] true).stages = [some 1, some 2] := by
  decide

variable {src dst : ClockDom} {aw w : Nat}

/-- The oldest synchronized word is offered combinationally. A read clock
always samples the pointer, but only an issue handshake advances the head. -/
@[expose] def clockConsumer (cross : src ≠ dst) (s : GrayFifo src dst aw w)
    (hazard : Nat → Bool) (xs : List (Option (BitVec w))) (ready : Bool) :=
  let transfer := pipeCycle s.offer hazard xs ready
  ((asyncFifoGray cross s (.read transfer.inputReady)).next, transfer)

/-- Read-side refinement across *both* buffers. The architectural continuation
of the pipeline followed by the unread FIFO suffix is invariant under a
consumer tick, including a partial stall with no issue. -/
theorem clockConsumer_sound (cross : src ≠ dst) (s : GrayFifo src dst aw w)
    (q : List (BitVec w)) (rep : GrayFifo.Represents s q)
    (hazard : Nat → Bool) (xs : List (Option (BitVec w))) (ready : Bool)
    (step : S → BitVec w → S) (arch : S) :
    let (s', t) := clockConsumer cross s hazard xs ready
    ∃ q', GrayFifo.Represents s' q' ∧
      q'.foldl step (flushPipeline step (retireOne step arch t.retired) t.stages) =
        q.foldl step (flushPipeline step arch xs) := by
  let t := pipeCycle s.offer hazard xs ready
  let read := asyncFifoGray cross s (.read t.inputReady)
  obtain ⟨ha, hd⟩ := GrayFifo.read_handshake cross s t.inputReady
  obtain ⟨q', hs, order⟩ := GrayFifo.step_ordered cross rep (.read t.inputReady)
  change q ++ GrayFifo.arrivals read = GrayFifo.departures read ++ q' at order
  rw [ha, List.append_nil, hd] at order
  refine ⟨q', hs, ?_⟩
  rw [order, List.foldl_append]
  exact congrArg (fun st => q'.foldl step st)
    (burchDill_step_commutes step arch s.offer hazard xs ready)

end Aurora.Hardware
