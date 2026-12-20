module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.GuardedClock.Reactive
public import Aurora.Core.Syntax

/-! # Clocked invocation of stored System D commands

A capability owns one suspended command. Opening its invariant removes
the capability from the mask for the duration of a primitive reduction.
The callback receives the result only after the updated command has been
installed and the invariant closed. A failed request has no successor.
-/

public section

namespace Aurora.Core.GuardedClock

open Aurora.Core.Syntax

/-- A hereditary predicate in the capability tower determines a step proposition. -/
@[expose] def SemPredCapStore.atStore (p : SemPredCapStore) (s : CapStore) : StepProp where
  holdsAt n := p.evalAt n s
  mono {m n} le := by
    induction le with
    | refl => exact id
    | step _ ih => exact fun h => ih (semPredCapStore_hereditary p s _ h)

/-- The registry determines the predicates stored under a delay. The mask
controls access to the authoritative commands, including during re-entry. -/
structure StepWorld where
  clock : Nat
  registry : FinMap CapId SemPredCapStore
  authority : CapId → CmdD
  mask : CapId → Bool

namespace StepWorld

@[expose] def store (w : StepWorld) : CapStore :=
  packCapStore (w.registry.mapVal nextTower)

/-- Enabled names must own a typed command and a registered guarded obligation. -/
@[expose] def Valid (w : StepWorld) : Prop :=
  ∀ k, w.mask k = true →
    SysDCmdTyped [] [] (w.authority k) ∧
    ∃ p, w.registry.lookup? k = some p ∧ (p.atStore w.store).LaterProp.holdsAt w.clock

@[expose] def openInv (w : StepWorld) (k : CapId) : StepWorld :=
  { w with mask := fun j => if j = k then false else w.mask j }

@[expose] def closeInv (u : StepWorld) (k : CapId) (d : CmdD) (n : Nat) : StepWorld :=
  { u with clock := n
           mask := fun j => if j = k then true else u.mask j
           authority := fun j => if j = k then d else u.authority j }

theorem restore_mask (w : StepWorld) (k : CapId) (d : CmdD) (n : Nat)
    (enabled : w.mask k = true) :
    ((w.openInv k).closeInv k d n).mask = w.mask := by
  funext j
  by_cases h : j = k <;> simp [openInv, closeInv, h, enabled]

end StepWorld

/-- A tick is charged only when the authoritative command actually reduces. -/
@[expose] def stepWorld (w : StepWorld) (k : CapId) : Option StepWorld :=
  if w.mask k && (w.registry.lookup? k).isSome then
    match w.clock with
    | 0 => none
    | n + 1 =>
      let u := w.openInv k
      (stepCmdD (u.authority k)).map (fun d => u.closeInv k d n)
  else none

theorem stepWorld_no_reentry (w : StepWorld) (k : CapId) :
    stepWorld (w.openInv k) k = none := by
  simp [stepWorld, StepWorld.openInv]

theorem stepWorld_no_unregistered {w : StepWorld} {k : CapId}
    (absent : w.registry.lookup? k = none) : stepWorld w k = none := by
  simp [stepWorld, absent]

theorem stepWorld_no_free_later {w : StepWorld} (h : w.clock = 0) (k : CapId) :
    stepWorld w k = none := by
  simp [stepWorld, h]

private theorem stepWorld_inv {w v : StepWorld} {k : CapId}
    (h : stepWorld w k = some v) :
    w.mask k = true ∧ ∃ n d, w.clock = n + 1 ∧ StepCmdDRel (w.authority k) d ∧
      v = (w.openInv k).closeInv k d n := by
  unfold stepWorld at h
  split at h
  · rename_i enabled
    simp only [Bool.and_eq_true] at enabled
    refine ⟨enabled.1, ?_⟩
    cases hc : w.clock with
    | zero => simp [hc] at h
    | succ n =>
      rw [hc] at h
      change (stepCmdD (w.authority k)).map (fun d => (w.openInv k).closeInv k d n) = some v at h
      cases hs : stepCmdD (w.authority k) with
      | none => rw [hs] at h; cases h
      | some d =>
        rw [hs] at h
        exact ⟨n, d, rfl, hs, (Option.some.inj h).symm⟩
  · cases h

/-- Success links the primitive System D transition to both the logical
delay and the actual stored tower observation at the predecessor stage. -/
theorem stepWorld_decrements_clock {w v : StepWorld} {k : CapId}
    (hw : w.Valid) (h : stepWorld w k = some v) :
    w.clock = v.clock + 1 ∧
    StepCmdDRel (w.authority k) (v.authority k) ∧
    (∀ P : StepProp, P.LaterProp.holdsAt w.clock → P.holdsAt v.clock) ∧
    ∃ p : SemPredCapStore,
      ((unfoldCapStore w.store).atStage w.clock).lookup? k =
        some ((nextTower p).atStage w.clock) ∧ p.evalAt v.clock v.store := by
  obtain ⟨enabled, n, d, hc, hs, rfl⟩ := stepWorld_inv h
  obtain ⟨_, p, hp, later⟩ := hw k enabled
  refine ⟨hc, ?_, ?_, p, ?_, ?_⟩
  · simpa only [StepWorld.closeInv, ↓reduceIte] using hs
  · intro P hp'
    rw [hc] at hp'
    exact hp'
  · unfold StepWorld.store
    rw [lookup_packCapStore_eq, FinMap.lookup?_mapVal, hp]
    rfl
  · rw [hc] at later
    exact later

/-- The same transition spends the tick in the clocked metric. Delayed
continuations agreeing before the call agree undelayed at the return horizon. -/
theorem stepWorld_later_equiv {w v : StepWorld} {k : CapId}
    {κ : ClockId} {X : Type} (C : COFE X) {x y : Later κ X}
    (hw : w.Valid) (h : stepWorld w k = some v)
    (agree : (laterCofe κ C).EquivAt w.clock x y) :
    C.EquivAt v.clock x.laterVal y.laterVal := by
  rw [(stepWorld_decrements_clock hw h).1] at agree
  exact agree

/-- Only the opened command changes. Subject reduction re-establishes its
typing obligation, and heredity closes every delayed store predicate. -/
theorem stepWorld_preserves {w v : StepWorld} {k : CapId}
    (hw : w.Valid) (h : stepWorld w k = some v) :
    v.Valid ∧ v.registry = w.registry ∧ v.mask = w.mask ∧
    ∀ j, j ≠ k → v.authority j = w.authority j := by
  obtain ⟨enabled, n, d, hc, hs, rfl⟩ := stepWorld_inv h
  have restore := w.restore_mask k d n enabled
  refine ⟨?_, rfl, restore, ?_⟩
  · intro j hj
    rw [restore] at hj
    obtain ⟨typed, p, hp, later⟩ := hw j hj
    refine ⟨?_, p, hp, ?_⟩
    · by_cases eq : j = k
      · subst j
        simpa only [StepWorld.closeInv, ↓reduceIte] using stepCmdD_preserves_typing typed hs
      · simpa only [StepWorld.closeInv, StepWorld.openInv, ite_eq_right eq] using typed
    · rw [hc] at later
      exact (p.atStore w.store).LaterProp.mono (Nat.le_succ n) later
  · intro j hj
    exact ite_eq_right hj

/-- A request for a capability invokes its command once. Failed requests
return no command and leave the world unchanged. -/
@[expose] def callbackServer (initial : StepWorld) :
    ReactiveBiCTree CapId (Option CmdD) Unit Unit StepWorld where
  init := initial
  step w := .visIn
    (fun k => (stepWorld w k).map (fun v => v.authority k))
    (fun k => (stepWorld w k).getD w)

variable {R C : Type}

/-- Run a prefix of successful callback handshakes. Each continuation can
inspect the returned command before choosing the next capability. -/
@[expose] def runCallbacks (client : ReactiveBiCTree CapId (Option CmdD) Unit R C) :
    Nat → C → StepWorld → Option (C × StepWorld)
  | 0, c, w => some (c, w)
  | count + 1, c, w =>
    match client.step c with
    | .visOut k resume =>
      match stepWorld w k with
      | some v => runCallbacks client count (resume (some (v.authority k))) v
      | none => none
    | _ => none

/-- The executable prefix is a sequence of silent transitions of the
existing linker. The server cannot change a masked command, even when
successive callback targets depend on previous results. -/
theorem runCallbacks_preserves (client : ReactiveBiCTree CapId (Option CmdD) Unit R C)
    {count : Nat} {c c' : C} {w v : StepWorld}
    (hw : w.Valid) (run : runCallbacks client count c w = some (c', v)) :
    v.Valid ∧ v.clock + count = w.clock ∧ v.registry = w.registry ∧ v.mask = w.mask ∧
    (∀ j, w.mask j = false → v.authority j = w.authority j) ∧
    ∀ initial n, approxBiCTree (linkReactiveBiCTree client (callbackServer initial)).step
      (n + count) (c, w) =
      Nat.repeat Aurora.Link.BiCTree.tau count
        (approxBiCTree (linkReactiveBiCTree client (callbackServer initial)).step n (c', v)) := by
  induction count generalizing c w with
  | zero =>
    simp only [runCallbacks, Option.some.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    exact ⟨hw, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ count ih =>
    rw [runCallbacks] at run
    cases step : client.step c with
    | visOut k resume =>
      rw [step] at run
      cases invoke : stepWorld w k with
      | none => simp [invoke] at run
      | some u =>
        simp only [invoke] at run
        obtain ⟨valid, reg, mask, frame⟩ := stepWorld_preserves hw invoke
        obtain ⟨final, ticks, reg', mask', frame', linked⟩ := ih valid run
        refine ⟨final, ?_, reg'.trans reg, mask'.trans mask, ?_, ?_⟩
        · rw [Nat.add_succ, ticks, (stepWorld_decrements_clock hw invoke).1]
        · intro j blocked
          have ne : j ≠ k := by
            intro eq
            subst j
            exact Bool.false_ne_true (blocked.symm.trans (stepWorld_inv invoke).1)
          exact (frame' j (by rw [mask]; exact blocked)).trans (frame j ne)
        · intro initial n
          have sync :
              (linkReactiveBiCTree client (callbackServer initial)).step (c, w) =
                .tau (resume (some (u.authority k)), u) := by
            simp [linkReactiveBiCTree, callbackServer, step, invoke]
          simp only [approxBiCTree, sync, expandBiCTree, Nat.repeat]
          exact congrArg Aurora.Link.BiCTree.tau (linked initial n)
    | _ => rw [step] at run; cases run

/-- Two dependent calls at the self-referential capability. The second
request is chosen only after the first response reports another cut. -/
@[expose] def dependentCallbackClient : ReactiveBiCTree CapId (Option CmdD) Unit Unit Nat where
  init := 0
  step
    | 0 => .visOut 7 fun
      | some (.cut ..) => 1
      | _ => 3
    | 1 => .visOut 7 fun
      | some (.done n) => n
      | _ => 3
    | _ => .ret ()

private def suspended : StepWorld where
  clock := 2
  registry := ⟨[(7, hasCapSemPred 7)]⟩
  authority := fun k => if k = 7 then
    .cut .unitVal .unitPos .pos (.lamUnit (.cut .unitVal .unitPos .pos (.lamUnit (.done 42))))
    else .done k
  mask := fun k => k == 7

private theorem suspended_valid : suspended.Valid := by
  intro j hj
  have eq : j = 7 := beq_iff_eq.mp hj
  subst j
  exact ⟨.cut .unitPos .unitR (.unitL (.cut .unitPos .unitR (.unitL .done))),
    hasCapSemPred 7, rfl, reentrantSelfCapStore_self_valid.1 1⟩

/-- The metric guard for the first call really is available at horizon two.
It gives one undelayed observation of the self-referential store on return. -/
theorem stepWorld_metric_witness :
    ∃ w v : StepWorld, w.Valid ∧ stepWorld w 7 = some v ∧
      (laterCofe 0 (towerCofe capStoreFamily)).EquivAt w.clock
        (Later.next w.store) (Later.next v.store) ∧
      (towerCofe capStoreFamily).EquivAt v.clock w.store v.store := by
  let u := (suspended.openInv 7).closeInv 7
    (.cut .unitVal .unitPos .pos (.lamUnit (.done 42))) 1
  have step : stepWorld suspended 7 = some u := rfl
  have agree : (laterCofe 0 (towerCofe capStoreFamily)).EquivAt suspended.clock
      (Later.next suspended.store) (Later.next u.store) := fun _ _ => rfl
  exact ⟨suspended, u, suspended_valid, step, agree,
    stepWorld_later_equiv _ suspended_valid step agree⟩

theorem stepWorld_witness :
    ∃ w v : StepWorld, w.Valid ∧ v.Valid ∧ w.clock = 2 ∧ v.clock = 0 ∧
      v.authority 7 = .done 42 ∧ v.authority 8 = .done 8 ∧
      runCallbacks dependentCallbackClient 2 0 w = some (42, v) ∧ stepWorld (w.openInv 7) 7 = none ∧
      stepWorld { w with registry := FinMap.empty } 7 = none ∧
      stepWorld { w with clock := 0 } 7 = none := by
  let u := (suspended.openInv 7).closeInv 7
    (.cut .unitVal .unitPos .pos (.lamUnit (.done 42))) 1
  let v := (u.openInv 7).closeInv 7 (.done 42) 0
  have run : runCallbacks dependentCallbackClient 2 0 suspended = some (42, v) := rfl
  exact ⟨suspended, v, suspended_valid, (runCallbacks_preserves dependentCallbackClient suspended_valid run).1,
    rfl, rfl, rfl, rfl, run, stepWorld_no_reentry _ _, rfl, rfl⟩

end Aurora.Core.GuardedClock

end
