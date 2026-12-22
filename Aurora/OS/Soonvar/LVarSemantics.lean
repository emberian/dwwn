module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.OS.Soonvar.LVarAndWheel

/-!
# Freeze-after-with on a Soonvar
Kuper et al., Fig. 3. The ordinary lattice may have incompatible joins.
Freezing introduces further incompatibilities, even for a totally ordered
lattice. Each operation below acts on the same cell used by settlement.
-/

public section
namespace Aurora.OS.Soonvar

@[expose] public section

/-- A frozen threshold reads an exact value, an open one a lower bound. -/
structure LVarThreshold (L : Type) where
  bound : L
  frozen : Bool
  deriving DecidableEq, Repr

end

/-- Nonempty by construction. Repetitions denote a single element. -/
structure ThresholdSet (L : Type) where
  first : LVarThreshold L
  rest : List (LVarThreshold L)

@[expose] def ThresholdSet.entries {L : Type} (ts : ThresholdSet L) :=
  ts.first :: ts.rest

section
variable {L : Type} [DecidableEq L] (lat : LVarLattice L)

/-- Definition 1's information order on non-error states. -/
@[expose] def thresholdEnabled (st : SoonvarState L) (p : LVarThreshold L) : Bool :=
  decide (lat.le p.bound st.currentBound ∧
    (p.frozen = true → st.frozen = true ∧ p.bound = st.currentBound))

/-- Distinct candidates are incompatible if their ordinary join is top,
or if either frozen candidate would have to accept a strictly new put. -/
@[expose] def isPairwiseIncompatible (ts : ThresholdSet L) : Bool :=
  ts.entries.all fun p => ts.entries.all fun q =>
    decide (p = q ∨ lat.isTop (lat.join p.bound q.bound) = true ∨
      (p.frozen = true ∧ ¬lat.le q.bound p.bound) ∨
      (q.frozen = true ∧ ¬lat.le p.bound q.bound))

/-- E-GET. An invalid threshold set or a cell below all thresholds cannot step. -/
@[expose] def getThreshold (st : SoonvarState L) (ts : ThresholdSet L) : Option (LVarThreshold L) :=
  if isPairwiseIncompatible lat ts = true ∧ lat.isTop st.currentBound = false then
    ts.entries.find? (thresholdEnabled lat st)
  else none

theorem threshold_unique (st : SoonvarState L) (ts : ThresholdSet L)
    (p q : LVarThreshold L) (ok : isPairwiseIncompatible lat ts = true)
    (valid : lat.isTop st.currentBound = false)
    (mp : p ∈ ts.entries) (mq : q ∈ ts.entries)
    (ep : thresholdEnabled lat st p = true) (eq : thresholdEnabled lat st q = true) : p = q := by
  unfold thresholdEnabled at ep eq
  obtain ⟨hp, fp⟩ := of_decide_eq_true ep
  obtain ⟨hq, fq⟩ := of_decide_eq_true eq
  unfold isPairwiseIncompatible at ok
  have check := List.all_eq_true.mp (List.all_eq_true.mp ok p mp) q mq
  rcases of_decide_eq_true check with same | top | ⟨f, bad⟩ | ⟨f, bad⟩
  · exact same
  · have closed := lat.top_closed _ st.currentBound top
    have incl := lat.join_le_of_le hp hq
    unfold LVarLattice.le at incl
    rw [incl, valid] at closed
    contradiction
  · exact False.elim (bad (by rw [(fp f).2]; exact hq))
  · exact False.elim (bad (by rw [(fq f).2]; exact hp))

/-- Completeness and soundness for *each* candidate, independent of search order. -/
theorem getThreshold_iff (st : SoonvarState L) (ts : ThresholdSet L) (p : LVarThreshold L) :
    getThreshold lat st ts = some p ↔
      (isPairwiseIncompatible lat ts = true ∧ lat.isTop st.currentBound = false) ∧
      p ∈ ts.entries ∧ thresholdEnabled lat st p = true := by
  unfold getThreshold
  split
  · next ok =>
    constructor
    · intro h
      exact ⟨ok, List.mem_of_find?_eq_some h, List.find?_some h⟩
    · rintro ⟨_, hmem, enabled⟩
      cases found : ts.entries.find? (thresholdEnabled lat st) with
      | none => exact False.elim (List.find?_eq_none.mp found p hmem enabled)
      | some q =>
        exact congrArg some (threshold_unique lat st ts q p ok.1 ok.2
          (List.mem_of_find?_eq_some found) hmem (List.find?_some found) enabled)
  · next bad => simp only [bad, false_and, reduceCtorEq]

end

@[expose] public section

/-- Q is fixed at initiation. H remembers every spawned event even after
its handler returns. Event membership, not position, controls spawning. -/
structure LVarHandlerPool (L : Type) where
  seenEvents : List L
  spawnedFor : List L
  runningHandlers : Nat
  deriving DecidableEq, Repr

end

@[expose] def freezeInit {L : Type} (events : List L) : LVarHandlerPool L :=
  ⟨events, [], 0⟩

@[expose] def finishHandler {L : Type} (pool : LVarHandlerPool L) :
    Option (LVarHandlerPool L) :=
  match pool.runningHandlers with
  | 0 => none
  | n + 1 => some { pool with runningHandlers := n }

section
variable {L : Type} [DecidableEq L] (lat : LVarLattice L)

/-- One E-SPAWN-HANDLER step. The chosen event is the callback argument. -/
@[expose] def spawnHandler (st : SoonvarState L) (pool : LVarHandlerPool L) (event : L) :
    Option (LVarHandlerPool L) :=
  if event ∈ pool.seenEvents ∧ lat.le event st.currentBound ∧ event ∉ pool.spawnedFor then
    some { pool with spawnedFor := event :: pool.spawnedFor,
                     runningHandlers := pool.runningHandlers + 1 }
  else none

theorem spawnHandler_iff (st : SoonvarState L) (pool next : LVarHandlerPool L) (event : L) :
    spawnHandler lat st pool event = some next ↔
      (event ∈ pool.seenEvents ∧ lat.le event st.currentBound ∧ event ∉ pool.spawnedFor) ∧
      next = ⟨pool.seenEvents, event :: pool.spawnedFor, pool.runningHandlers + 1⟩ := by
  unfold spawnHandler
  split
  · next h =>
    rw [Option.some.injEq]
    exact ⟨fun eq => ⟨h, eq.symm⟩, fun ok => ok.2.symm⟩
  · next h => exact ⟨fun eq => (nomatch eq), fun ok => False.elim (h ok.1)⟩

/-- Eligibility survives any successful put, including puts made by callbacks. -/
theorem spawnHandler_mono (st st' : SoonvarState L) (pool next : LVarHandlerPool L)
    (event d : L) (spawn : spawnHandler lat st pool event = some next)
    (put : putLVar lat st d = .ok st') :
    spawnHandler lat st' pool event = some next := by
  obtain ⟨⟨mem, le, fresh⟩, h⟩ := (spawnHandler_iff lat st pool next event).mp spawn
  rw [(narrowLVar_success lat st d st' put).1]
  exact (spawnHandler_iff lat _ _ _ _).mpr
    ⟨⟨mem, lat.le_trans le (lat.le_join_left _ _), fresh⟩, h⟩

@[expose] def allEnabledSpawned (st : SoonvarState L) (pool : LVarHandlerPool L) : Bool :=
  pool.seenEvents.all (fun e => decide (lat.le e st.currentBound → e ∈ pool.spawnedFor))

/-- E-FREEZE-FINAL rechecks the *current* bound after the last callback,
since a callback may have enabled additional events. -/
@[expose] def freezeFinal (st : SoonvarState L) (pool : LVarHandlerPool L) :
    Option (SoonvarState L × L) :=
  if pool.runningHandlers = 0 ∧ allEnabledSpawned lat st pool = true then
    some ({ st with frozen := true }, st.currentBound)
  else none

theorem freezeFinal_iff (st : SoonvarState L) (pool : LVarHandlerPool L)
    (next : SoonvarState L) (v : L) :
    freezeFinal lat st pool = some (next, v) ↔
      (pool.runningHandlers = 0 ∧
       ∀ e ∈ pool.seenEvents, lat.le e st.currentBound → e ∈ pool.spawnedFor) ∧
      (next = { st with frozen := true } ∧ v = st.currentBound) := by
  simp only [freezeFinal, allEnabledSpawned, List.all_eq_true, decide_eq_true_eq]
  split
  · next h =>
    rw [Option.some.injEq, Prod.mk.injEq]
    exact ⟨fun eq => ⟨h, eq.1.symm, eq.2.symm⟩, fun ok => ⟨ok.2.1.symm, ok.2.2.symm⟩⟩
  · next h => exact ⟨fun eq => (nomatch eq), fun ok => False.elim (h ok.1)⟩

/-- Run one pass of enabled E-SPAWN-HANDLER steps. Return the event
arguments of the new callbacks. Even a repeated registration spawns just
once, since each subsequent test sees the history of the previous step. -/
@[expose] def spawnEnabledFrom (st : SoonvarState L) (pool : LVarHandlerPool L) :
    List L → LVarHandlerPool L × List L
  | [] => (pool, [])
  | e :: es =>
    match spawnHandler lat st pool e with
    | none => spawnEnabledFrom st pool es
    | some busy =>
      let result := spawnEnabledFrom st busy es
      (result.1, e :: result.2)

/-- Dispatch events on a successful put. No callback can observe a fault
as a partial update or as a successful no-op. -/
@[expose] def putAndSpawn (st : SoonvarState L) (pool : LVarHandlerPool L) (d : L) :
    Except LVarFault (SoonvarState L × LVarHandlerPool L × List L) :=
  (putLVar lat st d).map fun s => (s, spawnEnabledFrom lat s pool pool.seenEvents)

private theorem spawnEnabledFrom_spec (st : SoonvarState L) (pool : LVarHandlerPool L)
    (events : List L) :
    let res := spawnEnabledFrom lat st pool events
    res.1.seenEvents = pool.seenEvents ∧
    res.1.runningHandlers = pool.runningHandlers + res.2.length ∧
    res.2.Nodup ∧
    (∀ e, e ∈ res.1.spawnedFor ↔ e ∈ pool.spawnedFor ∨ e ∈ res.2) ∧
    (∀ e, e ∈ res.2 ↔ e ∈ events ∧ e ∈ pool.seenEvents ∧
      lat.le e st.currentBound ∧ e ∉ pool.spawnedFor) := by
  induction events generalizing pool with
  | nil => simp [spawnEnabledFrom]
  | cons e es ih =>
    simp only [spawnEnabledFrom]
    cases h : spawnHandler lat st pool e with
    | none =>
      obtain ⟨q, count, nodup, hist, fired⟩ := ih pool
      refine ⟨q, count, nodup, hist, ?_⟩
      intro x
      rw [fired x, List.mem_cons]
      have skip : ¬(e ∈ pool.seenEvents ∧ lat.le e st.currentBound ∧ e ∉ pool.spawnedFor) := by
        intro enabled
        rw [spawnHandler, ite_eq_left enabled] at h
        contradiction
      exact ⟨fun a => ⟨.inr a.1, a.2⟩, fun a =>
        ⟨a.1.resolve_left (fun same => skip (same ▸ a.2)), a.2⟩⟩
    | some busy =>
      obtain ⟨ready, shape⟩ := (spawnHandler_iff lat st pool busy e).mp h
      obtain ⟨q, count, nodup, hist, fired⟩ := ih busy
      rw [shape] at q count hist fired nodup ⊢
      dsimp only at q count hist fired ⊢
      refine ⟨q, ?_, ?_, ?_, ?_⟩
      · rw [count, List.length_cons, Nat.add_assoc, Nat.add_comm 1]
      · exact List.nodup_cons.mpr ⟨fun mem => (fired e |>.mp mem).2.2.2 (.head _), nodup⟩
      · intro x
        rw [hist x, List.mem_cons, List.mem_cons]
        exact ⟨fun a => a.elim (fun b => b.elim (fun h => .inr (.inl h)) Or.inl)
          (fun h => .inr (.inr h)), fun a => a.elim (fun h => .inl (.inr h))
          (fun b => b.elim (fun h => .inl (.inl h)) Or.inr)⟩
      · intro x
        rw [List.mem_cons, fired x, List.mem_cons, List.mem_cons]
        by_cases same : x = e
        · subst x
          exact ⟨fun _ => ⟨.inl rfl, ready⟩, fun _ => .inl rfl⟩
        · simp only [same, false_or]

theorem putAndSpawn_spec (st next : SoonvarState L) (pool busy : LVarHandlerPool L)
    (d : L) (args : List L) (ok : putAndSpawn lat st pool d = .ok (next, busy, args)) :
    putLVar lat st d = .ok next ∧ allEnabledSpawned lat next busy = true ∧
    busy.runningHandlers = pool.runningHandlers + args.length ∧ args.Nodup ∧
    (∀ e, e ∈ busy.spawnedFor ↔ e ∈ pool.spawnedFor ∨ e ∈ args) ∧
    (∀ e, e ∈ args ↔ e ∈ pool.seenEvents ∧ lat.le e next.currentBound ∧ e ∉ pool.spawnedFor) := by
  unfold putAndSpawn at ok
  cases hp : putLVar lat st d with
  | error => rw [hp] at ok; contradiction
  | ok s =>
    rw [hp] at ok
    change Except.ok (ε := LVarFault) (s, spawnEnabledFrom lat s pool pool.seenEvents) =
      .ok (next, busy, args) at ok
    obtain ⟨eq, h⟩ := Prod.mk.inj (Except.ok.inj ok)
    subst s
    have scan := spawnEnabledFrom_spec lat next pool pool.seenEvents
    rw [h] at scan
    obtain ⟨q, count, nodup, hist, fired⟩ := scan
    refine ⟨rfl, ?_, count, nodup, hist, ?_⟩
    · unfold allEnabledSpawned
      rw [show busy.seenEvents = pool.seenEvents from q]
      refine List.all_eq_true.mpr fun e mem => decide_eq_true fun enabled => (hist e).mpr ?_
      by_cases old : e ∈ pool.spawnedFor
      · exact .inl old
      · exact .inr ((fired e).mpr ⟨mem, mem, enabled, old⟩)
    · intro e
      exact Iff.trans (fired e) ⟨fun x => x.2, fun x => ⟨x.1, x⟩⟩

end

/-! ## Local scheduling

A task may read, put, freeze, atomically put then freeze, or finish a
freeze-after-with whose callbacks have run. Keep the observations in the
diamond, since equality of the final store alone would miss stale reads.
The transition system schedules two operations at one location. Each pool
belongs to its freeze request. Registration, callback execution and completion
are explicit via the pool operations above. The diamond covers competing reads,
writes and finalizations, including a callback's put, with pool snapshots held
fixed for these one-step alternatives. A blocked action has no step. A fault
steps to the absorbing error result.
-/

inductive LVarOp (L : Type) where
  | put (delta : L)
  | get (ts : ThresholdSet L)
  | freeze
  | freezeAt (delta : L)
  | freezeAfter (pool : LVarHandlerPool L)

@[expose] def LVarOp.write? {L : Type} : LVarOp L → Option L
  | .put d | .freezeAt d => some d
  | _ => none

@[expose] def LVarOp.seals {L : Type} : LVarOp L → Bool
  | .put _ | .get _ => false
  | _ => true

section
variable {L : Type} [DecidableEq L] (lat : LVarLattice L)

/-- Tentative store. Only `stepLVar` can publish a transition. -/
@[expose] def updateLVar (st : SoonvarState L) (op : LVarOp L) :
    Except LVarFault (SoonvarState L) := do
  let s ← match op.write? with
          | none => Except.ok st
          | some d => narrowLVar lat st d
  return { s with frozen := s.frozen || op.seals }

/-- Outer `none` blocks. Inner `none` is the unit response to a put. -/
@[expose] def observeLVar (st : SoonvarState L) :
    LVarOp L → Option (Option (LVarThreshold L))
  | .put _ => some none
  | .get ts => (getThreshold lat st ts).map some
  | .freezeAfter pool => (freezeFinal lat st pool).map fun r => some ⟨r.2, true⟩
  | .freeze | .freezeAt _ => some (some ⟨st.currentBound, true⟩)

/-- E-GET reads an unchanged store, E-FREEZE-FINAL tests the same bound
on which it returns, and every failed write interrupts the computation. -/
@[expose] def stepLVar (st : SoonvarState L) (op : LVarOp L) :
    Option (Except LVarFault (SoonvarState L × Option (LVarThreshold L))) :=
  match updateLVar lat st op with
  | .error e => some (.error e)
  | .ok next => (observeLVar lat next op).map fun v => .ok (next, v)

theorem stepLVar_ok_iff (st next : SoonvarState L) (op : LVarOp L)
    (v : Option (LVarThreshold L)) :
    stepLVar lat st op = some (.ok (next, v)) ↔
    updateLVar lat st op = .ok next ∧ observeLVar lat next op = some v := by
  unfold stepLVar
  cases h : updateLVar lat st op with
  | error => simp only [Option.some.injEq, reduceCtorEq, false_and]
  | ok s =>
    dsimp only
    by_cases eq : s = next
    · subst s
      cases observeLVar lat next op <;>
        simp only [Option.map, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq, true_and,
          reduceCtorEq]
    · cases observeLVar lat s op <;>
        simp only [Option.map, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq, eq, false_and,
          reduceCtorEq]

/-- The shape of every published store: the write is joined in, the seal is
sticky, a frozen cell is unchanged and a valid bound stays valid. -/
theorem updateLVar_spec (st next : SoonvarState L) (op : LVarOp L)
    (ok : updateLVar lat st op = .ok next) :
    next = { st with currentBound := lat.join st.currentBound (op.write?.getD lat.bot),
                     frozen := st.frozen || op.seals } ∧
    (st.frozen = true → next = st) ∧
    (lat.isTop st.currentBound = false → lat.isTop next.currentBound = false) := by
  unfold updateLVar at ok
  cases hw : op.write? with
  | none =>
    rw [hw] at ok
    change Except.ok (ε := LVarFault) { st with frozen := st.frozen || op.seals } = .ok next at ok
    cases ok
    refine ⟨?_, ?_, fun h => h⟩
    · rw [show (none : Option L).getD lat.bot = lat.bot from rfl,
          lat.join_comm st.currentBound lat.bot, lat.bot_join]
    · intro hf
      rw [hf, Bool.true_or, ← hf]
  | some d =>
    rw [hw] at ok
    change ((narrowLVar lat st d).bind fun s =>
      .ok { s with frozen := s.frozen || op.seals }) = .ok next at ok
    cases hp : narrowLVar lat st d with
    | error e => rw [hp] at ok; contradiction
    | ok s =>
      rw [hp] at ok
      change Except.ok (ε := LVarFault) { s with frozen := s.frozen || op.seals } = .ok next at ok
      cases ok
      obtain ⟨shape, stable⟩ := narrowLVar_success lat st d s hp
      refine ⟨by rw [shape]; rfl, ?_, ?_⟩
      · intro hf
        rw [stable hf, hf, Bool.true_or, ← hf]
      · intro valid
        cases hf : st.frozen with
        | true => rw [stable hf]; exact valid
        | false =>
          rw [shape]
          change lat.isTop (lat.join st.currentBound d) = false
          cases ht : lat.isTop (lat.join st.currentBound d) with
          | false => rfl
          | true =>
            simp only [narrowLVar, putLVar, hf, Bool.false_eq_true, ↓reduceIte, ht, reduceCtorEq] at hp

/-- A previously enabled read returns exactly the same element, even after
a put followed by a freeze. -/
theorem getThreshold_stable (st next : SoonvarState L) (op : LVarOp L)
    (ts : ThresholdSet L) (p : LVarThreshold L)
    (got : getThreshold lat st ts = some p) (ok : updateLVar lat st op = .ok next) :
    getThreshold lat next ts = some p := by
  obtain ⟨⟨inc, valid⟩, mem, enabled⟩ := (getThreshold_iff lat st ts p).mp got
  obtain ⟨shape, stable, preserved⟩ := updateLVar_spec lat st next op ok
  refine (getThreshold_iff lat next ts p).mpr ⟨⟨inc, preserved valid⟩, mem, ?_⟩
  unfold thresholdEnabled at enabled ⊢
  obtain ⟨le, exactRead⟩ := of_decide_eq_true enabled
  apply decide_eq_true
  constructor
  · rw [shape]
    exact lat.le_trans le (lat.le_join_left _ _)
  · intro f
    rw [stable (exactRead f).1]
    exact exactRead f

private theorem observeLVar_stable (st s u : SoonvarState L) (a b : LVarOp L)
    (v : Option (LVarThreshold L)) (first : stepLVar lat st a = some (.ok (s, v)))
    (second : updateLVar lat s b = .ok u) : observeLVar lat u a = some v := by
  obtain ⟨upd, obs⟩ := (stepLVar_ok_iff lat st s a v).mp first
  by_cases hseal : a.seals = true
  · have f : s.frozen = true := by
      rw [(updateLVar_spec lat st s a upd).1]
      exact Bool.or_eq_true_iff.mpr (.inr hseal)
    rw [(updateLVar_spec lat s u b second).2.1 f]
    exact obs
  · cases a with
    | put => exact obs
    | get ts =>
      simp only [observeLVar] at obs ⊢
      cases read : getThreshold lat s ts with
      | none => rw [read] at obs; contradiction
      | some p =>
        rw [getThreshold_stable lat s u b ts p read second]
        rw [read] at obs
        exact obs
    | _ => exact False.elim (hseal rfl)

private theorem updateLVar_diamond (st s t u v : SoonvarState L) (a b : LVarOp L)
    (ha : updateLVar lat st a = .ok s) (hb : updateLVar lat st b = .ok t)
    (hab : updateLVar lat s b = .ok u) (hba : updateLVar lat t a = .ok v) :
    u = v := by
  rw [(updateLVar_spec lat s u b hab).1, (updateLVar_spec lat t v a hba).1,
      (updateLVar_spec lat st s a ha).1, (updateLVar_spec lat st t b hb).1]
  rw [lat.join_assoc, lat.join_assoc, lat.join_comm (a.write?.getD lat.bot) (b.write?.getD lat.bot),
      Bool.or_assoc, Bool.or_assoc, Bool.or_comm a.seals b.seals]

/-- Kuper Lemma 2 for a single cell. From two successful alternatives
either the residual actions join in one step each, preserving both replies,
or one residual faults. No joinability or compatibility premise is needed. -/
theorem lvar_strong_local_quasi_confluence (st s t : SoonvarState L) (a b : LVarOp L)
    (va vb : Option (LVarThreshold L))
    (ha : stepLVar lat st a = some (.ok (s, va)))
    (hb : stepLVar lat st b = some (.ok (t, vb))) :
    (∃ u, stepLVar lat s b = some (.ok (u, vb)) ∧ stepLVar lat t a = some (.ok (u, va))) ∨
    (∃ e, stepLVar lat s b = some (.error e)) ∨ (∃ e, stepLVar lat t a = some (.error e)) := by
  cases sab : updateLVar lat s b with
  | error e => exact .inr (.inl ⟨e, by rw [stepLVar, sab]⟩)
  | ok u =>
    cases tba : updateLVar lat t a with
    | error e => exact .inr (.inr ⟨e, by rw [stepLVar, tba]⟩)
    | ok v =>
      have eq := updateLVar_diamond lat st s t u v a b
        ((stepLVar_ok_iff lat _ _ _ _).mp ha).1 ((stepLVar_ok_iff lat _ _ _ _).mp hb).1 sab tba
      subst v
      exact .inl ⟨u, (stepLVar_ok_iff lat _ _ _ _).mpr
        ⟨sab, observeLVar_stable lat st t u b a vb hb tba⟩,
        (stepLVar_ok_iff lat _ _ _ _).mpr ⟨tba, observeLVar_stable lat st s u a b va ha sab⟩⟩

/-- Run two tasks in the indicated order, retaining both replies. -/
@[expose] def runLVarPair (st : SoonvarState L) (a b : LVarOp L) :
    Option (Except LVarFault (SoonvarState L × Option (LVarThreshold L) × Option (LVarThreshold L))) :=
  match stepLVar lat st a with
  | none => none
  | some (.error e) => some (.error e)
  | some (.ok (s, va)) =>
    match stepLVar lat s b with
    | none => none
    | some (.error e) => some (.error e)
    | some (.ok (u, vb)) => some (.ok (u, va, vb))

/-- Kuper Theorem 1 for two tasks. If both schedules complete, they agree
on the store and the reply to *each task*, or at least one schedule faults. -/
theorem lvar_two_op_quasi_deterministic (st : SoonvarState L) (a b : LVarOp L)
    (ab ba : Except LVarFault (SoonvarState L × Option (LVarThreshold L) × Option (LVarThreshold L)))
    (hab : runLVarPair lat st a b = some ab) (hba : runLVarPair lat st b a = some ba) :
    (∃ u va vb, ab = .ok (u, va, vb) ∧ ba = .ok (u, vb, va)) ∨
    (∃ e, ab = .error e) ∨ (∃ e, ba = .error e) := by
  unfold runLVarPair at hab hba
  cases ha : stepLVar lat st a with
  | none => rw [ha] at hab; contradiction
  | some x =>
    rw [ha] at hab
    rcases x with e | ⟨s, va⟩
    · exact .inr (.inl ⟨e, (Option.some.inj hab).symm⟩)
    cases hb : stepLVar lat st b with
    | none => rw [hb] at hba; contradiction
    | some y =>
      rw [hb] at hba
      rcases y with e | ⟨t, vb⟩
      · exact .inr (.inr ⟨e, (Option.some.inj hba).symm⟩)
      dsimp only at hab hba
      rcases lvar_strong_local_quasi_confluence lat st s t a b va vb ha hb with
        ⟨u, first, second⟩ | ⟨e, err⟩ | ⟨e, err⟩
      · rw [first] at hab
        rw [second] at hba
        exact .inl ⟨u, va, vb, (Option.some.inj hab).symm, (Option.some.inj hba).symm⟩
      · rw [err] at hab
        exact .inr (.inl ⟨e, (Option.some.inj hab).symm⟩)
      · rw [err] at hba
        exact .inr (.inr ⟨e, (Option.some.inj hba).symm⟩)

/-- Single-cell form of Kuper Lemma 3. The frame supplies only additional
information, never a status change. Validity of the joint result implies
the framed source is itself reachable, and the write on it produces the
framed successor with identical bookkeeping. -/
theorem lvar_put_independence (st next : SoonvarState L) (d frame : L)
    (openCell : st.frozen = false) (ok : putLVar lat st d = .ok next)
    (compatible : lat.isTop (lat.join next.currentBound frame) = false) :
    let framed := { st with currentBound := lat.join st.currentBound frame }
    putLVar lat st frame = .ok framed ∧
    putLVar lat framed d = .ok { next with currentBound := lat.join next.currentBound frame } := by
  have commute : lat.join (lat.join st.currentBound frame) d =
      lat.join (lat.join st.currentBound d) frame := by
    rw [lat.join_assoc, lat.join_assoc, lat.join_comm frame d]
  rw [(narrowLVar_success lat st d next ok).1] at compatible ⊢
  change lat.isTop (lat.join (lat.join st.currentBound d) frame) = false at compatible
  have prefixOk : lat.isTop (lat.join st.currentBound frame) = false := by
    cases h : lat.isTop (lat.join st.currentBound frame) with
    | false => rfl
    | true =>
      have top := lat.top_closed _ d h
      rw [commute, compatible] at top
      contradiction
  simp only [putLVar, openCell, Bool.false_eq_true, ↓reduceIte, prefixOk, commute, compatible, and_self]

/-- An accepted escrow settlement gives exactly the same put guard as
freezing at the authenticated payload. The bond and solver payout are
untouched on a subsumed put, and a conflicting put returns no store. -/
theorem acceptedFill_put {Token : Type} (H : Compress) (clock : ClockWheel Token)
    (st : SoonvarState L) (val d : L) (vk lockHash salt : Hash256)
    (pending : st.status = .openPending)
    (ok : validFillAction H lat clock st val vk lockHash salt = true) :
    let final := settleOrSlashPendingCut H lat clock st (.fill val vk lockHash salt)
    final.currentBound = val ∧ final.frozen = true ∧
    putLVar lat final d = if lat.le d val then .ok final else .error .postFreezeConflict := by
  have le : lat.le st.currentBound val := by
    by_cases h : lat.le st.currentBound val
    · exact h
    · simp only [validFillAction, h, decide_false, Bool.and_false, Bool.false_and,
        Bool.false_eq_true] at ok
  unfold LVarLattice.le at le
  simp only [settleOrSlashPendingCut, pending, ok, ↓reduceIte, le, putLVar, true_and]

end

namespace Regression

/-- A flat two-alternative LVar. One bit per alternative, both bits set
means incompatible evidence. Neither alternative entails the other. -/
@[expose] def diamondLattice : LVarLattice (Bool × Bool) where
  bot := (false, false)
  join a b := (a.1 || b.1, a.2 || b.2)
  join_comm a b := Prod.ext (Bool.or_comm a.1 b.1) (Bool.or_comm a.2 b.2)
  join_assoc a b c := Prod.ext (Bool.or_assoc a.1 b.1 c.1) (Bool.or_assoc a.2 b.2 c.2)
  join_idem a := Prod.ext (Bool.or_self a.1) (Bool.or_self a.2)
  bot_join a := rfl
  isTop a := a.1 && a.2
  top_closed := by
    intro a b h
    obtain ⟨x, y⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr
      ⟨Bool.or_eq_true_iff.mpr (.inl x), Bool.or_eq_true_iff.mpr (.inl y)⟩

@[expose] def diamondPending : SoonvarState (Bool × Bool) :=
  let c := testContract 1 2
  let contract : SoonvarContract (Bool × Bool) := {
    refineOk := fun _ => true
    payloadDigest := fun p => testPayload (p.1.toNat + 2 * p.2.toNat)
    pinnedVk := c.pinnedVk
    causalMinEra := c.causalMinEra
    openEra := c.openEra
    expiryEra := c.expiryEra
    skewDelta := c.skewDelta
    bounty := c.bounty
    griefBond := c.griefBond
    blindedPort := c.blindedPort
    coupledLockHash := c.coupledLockHash
    guardThreshold := (true, false) }
  ⟨contract, diamondLattice.bot, false, .openPending, 0, c.bounty, c.griefBond, 0, 0, 0⟩

/-- Either ordinary (unfrozen) read can win. If the other put also runs,
both schedules reach the unique error configuration. -/
theorem diamond_get_and_join_conflict :
    let a := (true, false)
    let b := (false, true)
    let ts : ThresholdSet (Bool × Bool) := ⟨⟨a, false⟩, [⟨b, false⟩]⟩
    let sa := { diamondPending with currentBound := a }
    let sb := { diamondPending with currentBound := b }
    getThreshold diamondLattice diamondPending ts = none ∧
    getThreshold diamondLattice sa ts = some ⟨a, false⟩ ∧
    getThreshold diamondLattice sb ts = some ⟨b, false⟩ ∧
    putAndSpawn diamondLattice diamondPending (freezeInit [a, b, a]) a =
      .ok (sa, ⟨[a, b, a], [a], 1⟩, [a]) ∧
    runLVarPair diamondLattice diamondPending (.put a) (.put b) = some (.error .incompatibleJoin) ∧
    runLVarPair diamondLattice diamondPending (.put b) (.put a) = some (.error .incompatibleJoin) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Regression

open Regression

theorem freezeAt_then_incompatible_put_faults :
    runLVarPair natMaxLattice (testPending 12) (.freezeAt 12) (.put 15) =
      some (.error .postFreezeConflict) ∧
    runLVarPair natMaxLattice (testPending 12) (.put 15) (.freezeAt 12) =
      some (.ok ({ testPending 12 with currentBound := 15, frozen := true },
        none, some ⟨15, true⟩)) := ⟨rfl, rfl⟩

theorem threshold_exact_get_blocks_until_freeze :
    let choices : ThresholdSet Nat := ⟨⟨12, true⟩, [⟨15, true⟩]⟩
    let st := { testPending 12 with currentBound := 12 }
    getThreshold natMaxLattice st choices = none ∧
    getThreshold natMaxLattice { st with frozen := true } choices = some ⟨12, true⟩ ∧
    getThreshold natMaxLattice st ⟨⟨10, false⟩, [⟨12, false⟩]⟩ = none := by decide

/-- A handler can trigger another handler. Completion of the first one
alone must not freeze the cell, even when the running count reaches zero. -/
theorem freezeAfter_callback_enables_another :
    let st := testPending 12
    let st' := { st with currentBound := 12 }
    let pool := freezeInit [10, 12]
    let busy : LVarHandlerPool Nat := ⟨[10, 12], [10], 1⟩
    let idle := { busy with runningHandlers := 0 }
    spawnHandler natMaxLattice st pool 10 = some busy ∧
    spawnHandler natMaxLattice st busy 10 = none ∧
    freezeFinal natMaxLattice st busy = none ∧
    narrowLVar natMaxLattice st 12 = .ok st' ∧
    finishHandler busy = some idle ∧
    freezeFinal natMaxLattice st' idle = none ∧
    (spawnHandler natMaxLattice st' idle 12 >>= finishHandler >>= freezeFinal natMaxLattice st') =
      some ({ st' with frozen := true }, 12) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Aurora.OS.Soonvar
end
