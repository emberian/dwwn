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

/-- Transform values using their own keys, preserving every slot in place. -/
@[expose] def FinMap.mapWithKey {X Y : Type} (f : CapId → X → Y) (m : FinMap CapId X) :
    FinMap CapId Y :=
  ⟨m.entries.map fun (k, x) => (k, f k x)⟩

theorem FinMap.lookup?_mapWithKey {X Y : Type} (f : CapId → X → Y) (m : FinMap CapId X)
    (j : CapId) :
    (m.mapWithKey f).lookup? j = (m.lookup? j).map (f j) := by
  cases m with
  | mk es =>
    dsimp only [mapWithKey, lookup?]
    induction es with
    | nil => rfl
    | cons pair rest ih =>
      obtain ⟨k, x⟩ := pair
      by_cases he : k = j
      · subst k
        simp only [List.map, lookup?.go, BEq.rfl, ↓reduceIte, Option.map_some]
      · simp only [List.map, lookup?.go, beq_iff_eq, he, ↓reduceIte]
        exact ih

/-- A continuation may depend on the live key set, but must remain true
when the command stored at any of those keys changes. -/
@[expose] def SemPredCapStore.FrameStable (p : SemPredCapStore) : Prop :=
  ∀ (n : Nat) (s t : CapStore),
    (∀ j, ((s.atStage n).lookup? j).isSome = ((t.atStage n).lookup? j).isSome) →
    p.evalAt n s → p.evalAt n t

theorem hasCapSemPred_frame (k : CapId) : (hasCapSemPred k).FrameStable := by
  intro n s t same
  rw [hasCapSemPred_evalAt, hasCapSemPred_evalAt, same]
  exact id

/-- A closed slot records the complete suspended command and a hereditary
obligation required if the procedure must suspend again. -/
structure CapRegistration where
  expected : CmdD
  resume : SemPredCapStore

/-- At the boundary of an invocation the next cut, if any, requires the
continuation contract. Returning to the caller only requires the slot itself. -/
@[expose] def needsResume (d : CmdD) : Bool :=
  match stepCmdD d with
  | some (.cut ..) => true
  | _ => false

@[expose] def cmdSpec (k : CapId) (d : CmdD) (p : SemPredCapStore) : SemPredCapStore :=
  if needsResume d then p else hasCapSemPred k

private theorem cmdSpec_frame {k : CapId} {d : CmdD} {p : SemPredCapStore}
    (stable : p.FrameStable) : (cmdSpec k d p).FrameStable := by
  unfold cmdSpec
  split
  · exact stable
  · exact hasCapSemPred_frame k

/-- A masked or stale registration offers no contract to callers. -/
@[expose] def unavailableStage : (n : Nat) → (capStage n).SemPred
  | 0 => fun _ => False
  | n + 1 => { holdsNow := fun _ => False, prevPred := unavailableStage n,
               hereditary := fun _ h => False.elim h }

@[expose] def unavailable : SemPredCapStore where
  atStage := unavailableStage
  coherent := fun _ => rfl

structure StepWorld where
  clock : Nat
  registry : FinMap CapId CapRegistration
  authority : CapId → CmdD
  mask : CapId → Bool

namespace StepWorld

@[expose] def entry (w : StepWorld) (k : CapId) (e : CapRegistration) : SemPredCapStore :=
  if w.mask k ∧ e.expected = w.authority k then cmdSpec k (w.authority k) e.resume
  else unavailable

@[expose] def store (w : StepWorld) : CapStore :=
  packCapStore (w.registry.mapWithKey fun k e => nextTower (w.entry k e))

theorem lookup_store (w : StepWorld) (j : CapId) (n : Nat) :
    ((unfoldCapStore w.store).atStage n).lookup? j =
      (w.registry.lookup? j).map (fun e => (nextTower (w.entry j e)).atStage n) := by
  unfold store
  rw [lookup_packCapStore_eq, FinMap.lookup?_mapWithKey, Option.map_map]
  rfl

theorem store_key (w : StepWorld) (j : CapId) (n : Nat) :
    ((w.store.atStage n).lookup? j).isSome = (w.registry.lookup? j).isSome := by
  rw [← FinMap.key_mapVal (laterPredToFamily n) (w.store.atStage n) j]
  change (((unfoldCapStore w.store).atStage n).lookup? j).isSome = _
  rw [lookup_store]
  cases w.registry.lookup? j <;> rfl

/-- The exact registered command, its typing, and the delayed contract selected
by its next primitive transition are checked at every enabled slot. -/
@[expose] def Valid (w : StepWorld) : Prop :=
  ∀ k, w.mask k = true →
    SysDCmdTyped [] [] (w.authority k) ∧
    ∃ e, w.registry.lookup? k = some e ∧ e.expected = w.authority k ∧
      e.resume.FrameStable ∧
      ((cmdSpec k (w.authority k) e.resume).atStore w.store).LaterProp.holdsAt w.clock

@[expose] def openInv (w : StepWorld) (k : CapId) : StepWorld :=
  { w with mask := fun j => if j = k then false else w.mask j }

@[expose] def closeInv (u : StepWorld) (k : CapId) (d : CmdD) (n : Nat) : StepWorld :=
  { u with clock := n
           registry := u.registry.mapWithKey fun j e => if j = k then {e with expected := d} else e
           mask := fun j => if j = k then true else u.mask j
           authority := fun j => if j = k then d else u.authority j }

theorem restore_mask (w : StepWorld) (k : CapId) (d : CmdD) (n : Nat)
    (enabled : w.mask k = true) :
    ((w.openInv k).closeInv k d n).mask = w.mask := by
  funext j
  by_cases h : j = k <;> simp [openInv, closeInv, h, enabled]

theorem close_keys (w : StepWorld) (k : CapId) (d : CmdD) (n m : Nat) (j : CapId) :
    ((w.store.atStage m).lookup? j).isSome =
      ((((w.openInv k).closeInv k d n).store.atStage m).lookup? j).isSome := by
  rw [store_key, store_key]
  dsimp only [openInv, closeInv]
  rw [FinMap.lookup?_mapWithKey]
  cases w.registry.lookup? j <;> rfl

end StepWorld

/-- A tick is charged only after the slot matches its registered command
and that command actually reduces. -/
@[expose] def stepWorld (w : StepWorld) (k : CapId) : Option StepWorld :=
  if w.mask k && decide ((w.registry.lookup? k).map CapRegistration.expected = some (w.authority k)) then
    match w.clock with
    | 0 => none
    | n + 1 =>
      let u := w.openInv k
      (stepCmdD (u.authority k)).map (fun d => u.closeInv k d n)
  else none

theorem stepWorld_of_registered {w : StepWorld} {k n : Nat} {d : CmdD}
    (enabled : w.mask k = true)
    (registered : (w.registry.lookup? k).map CapRegistration.expected = some (w.authority k))
    (clock : w.clock = n + 1) (step : stepCmdD (w.authority k) = some d) :
    stepWorld w k = some ((w.openInv k).closeInv k d n) := by
  unfold stepWorld
  rw [enabled, registered, decide_eq_true (Eq.refl _), clock]
  change (stepCmdD (w.authority k)).map _ = _
  rw [step]
  rfl

theorem stepWorld_no_stale {w : StepWorld} {k : CapId} {e : CapRegistration}
    (registered : w.registry.lookup? k = some e) (stale : e.expected ≠ w.authority k) :
    stepWorld w k = none := by
  simp [stepWorld, registered, stale]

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

/-- The delayed predicate at the invoked key in the old store actually
holds in the new store, whose entries may have changed. -/
theorem stepWorld_decrements_clock {w v : StepWorld} {k : CapId}
    (hw : w.Valid) (h : stepWorld w k = some v) :
    w.clock = v.clock + 1 ∧
    StepCmdDRel (w.authority k) (v.authority k) ∧
    (∀ P : StepProp, P.LaterProp.holdsAt w.clock → P.holdsAt v.clock) ∧
    ∃ p : SemPredCapStore,
      ((unfoldCapStore w.store).atStage w.clock).lookup? k =
        some ((nextTower p).atStage w.clock) ∧ p.evalAt v.clock v.store := by
  obtain ⟨enabled, n, d, hc, hs, rfl⟩ := stepWorld_inv h
  obtain ⟨_, e, hp, matchCmd, stable, later⟩ := hw k enabled
  refine ⟨hc, ?_, ?_, cmdSpec k (w.authority k) e.resume, ?_, ?_⟩
  · simpa only [StepWorld.closeInv, ↓reduceIte] using hs
  · intro P hp'
    rw [hc] at hp'
    exact hp'
  · rw [StepWorld.lookup_store, hp, Option.map_some]
    simp only [StepWorld.entry, enabled, matchCmd, and_self, ↓reduceIte]
  · rw [hc] at later
    exact cmdSpec_frame stable n _ _ (w.close_keys k d n n) later

/-- One step consumes one unit of the shifted metric. -/
theorem stepWorld_later_equiv {w v : StepWorld} {k : CapId}
    {X : Type} (C : COFE X) {x y : Shifted X}
    (hw : w.Valid) (h : stepWorld w k = some v)
    (agree : (shiftedCofe C).EquivAt w.clock x y) :
    C.EquivAt v.clock x.val y.val := by
  rw [(stepWorld_decrements_clock hw h).1] at agree
  exact agree

private theorem resume_before {c d : CmdD} (hs : StepCmdDRel c d)
    (pending : needsResume d = true) : needsResume c = true := by
  unfold StepCmdDRel at hs
  unfold needsResume
  rw [hs]
  cases d with
  | done => cases pending
  | cut => rfl

/-- Subject reduction and heredity re-establish validity. The authoritative
command and its registration advance together. All sibling commands,
registrations, and delayed entries remain unchanged at every horizon. -/
theorem stepWorld_preserves {w v : StepWorld} {k : CapId}
    (hw : w.Valid) (h : stepWorld w k = some v) :
    v.Valid ∧ v.mask = w.mask ∧
    (∃ e, w.registry.lookup? k = some e ∧
      v.registry.lookup? k = some {e with expected := v.authority k} ∧
      StepCmdDRel e.expected (v.authority k)) ∧
    ∀ j, j ≠ k → v.authority j = w.authority j ∧
      v.registry.lookup? j = w.registry.lookup? j ∧
      ∀ m, ((unfoldCapStore v.store).atStage m).lookup? j =
        ((unfoldCapStore w.store).atStage m).lookup? j := by
  obtain ⟨enabled, n, d, hc, hs, rfl⟩ := stepWorld_inv h
  let v := (w.openInv k).closeInv k d n
  have restore : v.mask = w.mask := w.restore_mask k d n enabled
  have eqK : v.authority k = d := ite_eq_left rfl
  have regK : v.registry.lookup? k =
      (w.registry.lookup? k).map (fun e => {e with expected := d}) := by
    dsimp only [v, StepWorld.closeInv, StepWorld.openInv]
    rw [FinMap.lookup?_mapWithKey]
    simp only [↓reduceIte]
  have frame (j : CapId) (ne : j ≠ k) :
      v.authority j = w.authority j ∧ v.registry.lookup? j = w.registry.lookup? j := by
    refine ⟨ite_eq_right ne, ?_⟩
    dsimp only [v, StepWorld.closeInv, StepWorld.openInv]
    rw [FinMap.lookup?_mapWithKey]
    simp only [ne, ↓reduceIte]
    cases w.registry.lookup? j <;> rfl
  refine ⟨?_, restore, ?_, ?_⟩
  · intro j hj
    rw [restore] at hj
    obtain ⟨typed, e, hp, matchCmd, stable, later⟩ := hw j hj
    rw [hc] at later
    have holds : (cmdSpec j (w.authority j) e.resume).evalAt n v.store :=
      cmdSpec_frame stable n _ _ (w.close_keys k d n n) later
    have delayed : ((cmdSpec j (w.authority j) e.resume).atStore v.store).LaterProp.holdsAt n :=
      ((cmdSpec j (w.authority j) e.resume).atStore v.store).LaterProp.mono (Nat.le_succ n) holds
    by_cases eq : j = k
    · subst j
      rw [eqK, regK, hp, Option.map_some]
      refine ⟨stepCmdD_preserves_typing typed hs, {e with expected := d}, rfl, rfl, stable, ?_⟩
      change ((cmdSpec k d e.resume).atStore v.store).LaterProp.holdsAt n
      by_cases pending : needsResume d = true
      · simp only [cmdSpec, pending, resume_before hs pending, ↓reduceIte] at delayed ⊢
        exact delayed
      · rw [cmdSpec, ite_eq_right pending]
        have self : (hasCapSemPred k).evalAt n v.store := by
          rw [hasCapSemPred_evalAt, ← w.close_keys k d n n k, StepWorld.store_key, hp]
          rfl
        exact ((hasCapSemPred k).atStore v.store).LaterProp.mono (Nat.le_succ n) self
    · obtain ⟨auth, reg⟩ := frame j eq
      rw [auth, reg]
      exact ⟨typed, e, hp, matchCmd, stable, delayed⟩
  · obtain ⟨_, e, hp, matchCmd, _, _⟩ := hw k enabled
    refine ⟨e, hp, ?_, ?_⟩
    · rw [regK, hp, eqK]; rfl
    · rw [eqK, matchCmd]; exact hs
  · intro j ne
    obtain ⟨auth, reg⟩ := frame j ne
    refine ⟨auth, reg, fun m => ?_⟩
    rw [StepWorld.lookup_store, StepWorld.lookup_store, reg]
    simp only [StepWorld.entry, StepWorld.openInv, StepWorld.closeInv, ne, ↓reduceIte]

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
    v.Valid ∧ v.clock + count = w.clock ∧ v.mask = w.mask ∧
    (∀ j, w.mask j = false → v.authority j = w.authority j ∧ v.registry.lookup? j = w.registry.lookup? j) ∧
    ∀ initial n, approxBiCTree (linkReactiveBiCTree client (callbackServer initial)).step
      (n + count) (c, w) =
      Nat.repeat Aurora.Link.BiCTree.tau count
        (approxBiCTree (linkReactiveBiCTree client (callbackServer initial)).step n (c', v)) := by
  induction count generalizing c w with
  | zero =>
    simp only [runCallbacks, Option.some.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    exact ⟨hw, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩
  | succ count ih =>
    rw [runCallbacks] at run
    cases step : client.step c with
    | visOut k resume =>
      rw [step] at run
      cases invoke : stepWorld w k with
      | none => simp [invoke] at run
      | some u =>
        simp only [invoke] at run
        obtain ⟨valid, mask, _, frame⟩ := stepWorld_preserves hw invoke
        obtain ⟨final, ticks, mask', frame', linked⟩ := ih valid run
        refine ⟨final, ?_, mask'.trans mask, ?_, ?_⟩
        · rw [Nat.add_succ, ticks, (stepWorld_decrements_clock hw invoke).1]
        · intro j blocked
          have ne : j ≠ k := by
            intro eq
            subst j
            exact Bool.false_ne_true (blocked.symm.trans (stepWorld_inv invoke).1)
          obtain ⟨ea, er⟩ := frame' j (by rw [mask]; exact blocked)
          obtain ⟨ha, hr, _⟩ := frame j ne
          exact ⟨ea.trans ha, er.trans hr⟩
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

@[expose] def callbackCut : CmdD := .cut .unitVal .unitPos .pos (.lamUnit (.done 42))

/-- Slot seven suspends once before returning. That suspension needs slot
eight. The final cut only needs its own slot. Both slots are enabled. -/
@[expose] def suspendedWorld : StepWorld :=
  let c := CmdD.cut .unitVal .unitPos .pos (.lamUnit callbackCut)
  { clock := 2
    registry := ⟨[(7, ⟨c, hasCapSemPred 8⟩), (8, ⟨.done 8, hasCapSemPred 8⟩)]⟩
    authority := fun k => if k = 7 then c else .done k
    mask := fun k => k == 7 || k == 8 }

private theorem suspended_valid : suspendedWorld.Valid := by
  intro j hj
  change (j == 7 || j == 8) = true at hj
  simp only [Bool.or_eq_true, beq_iff_eq] at hj
  have live : (hasCapSemPred 8).evalAt 1 suspendedWorld.store :=
    (hasCapSemPred_evalAt _ _ _).mpr rfl
  rcases hj with rfl | rfl
  · exact ⟨.cut .unitPos .unitR (.unitL (.cut .unitPos .unitR (.unitL .done))),
      ⟨suspendedWorld.authority 7, hasCapSemPred 8⟩, rfl, rfl, hasCapSemPred_frame 8, live⟩
  · exact ⟨.done, ⟨.done 8, hasCapSemPred 8⟩, rfl, rfl, hasCapSemPred_frame 8, live⟩

/-- At horizon two the metric only compares the delayed stage zero. Stage
one distinguishes the freshly installed contract by applying it to a
store with slot seven alone. The earlier contract would need eight. -/
theorem stepWorld_metric_witness :
    ∃ w v : StepWorld, w.Valid ∧ stepWorld w 7 = some v ∧ v.Valid ∧
      w.mask 8 = true ∧ stepWorld (w.openInv 7) 7 = none ∧
      StepCmdDRel (w.authority 7) (v.authority 7) ∧ v.authority 7 ≠ w.authority 7 ∧
      ((unfoldCapStore v.store).atStage 1).lookup? 7 ≠
        ((unfoldCapStore w.store).atStage 1).lookup? 7 ∧
      v.authority 8 = w.authority 8 ∧ v.registry.lookup? 8 = w.registry.lookup? 8 ∧
      (∀ n, ((unfoldCapStore v.store).atStage n).lookup? 8 =
        ((unfoldCapStore w.store).atStage n).lookup? 8) ∧
      (shiftedCofe (towerCofe capStoreFamily)).EquivAt w.clock
        (Shifted.next w.store) (Shifted.next v.store) ∧
      (towerCofe capStoreFamily).EquivAt v.clock w.store v.store := by
  let u := (suspendedWorld.openInv 7).closeInv 7 callbackCut 1
  have step : stepWorld suspendedWorld 7 = some u :=
    stepWorld_of_registered rfl rfl rfl rfl
  obtain ⟨valid, _, _, frame⟩ := stepWorld_preserves suspended_valid step
  obtain ⟨auth, reg, unchanged⟩ := frame 8 (by decide)
  have agree : (shiftedCofe (towerCofe capStoreFamily)).EquivAt suspendedWorld.clock
      (Shifted.next suspendedWorld.store) (Shifted.next u.store) := by
    intro k hk
    change k < 1 at hk
    have hz := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
    subst k
    rfl
  refine ⟨suspendedWorld, u, suspended_valid, step, valid, rfl, stepWorld_no_reentry _ _,
    (stepWorld_decrements_clock suspended_valid step).2.1, ?_, ?_, auth, reg, unchanged, agree,
    stepWorld_later_equiv _ suspended_valid step agree⟩
  · change callbackCut ≠ CmdD.cut .unitVal .unitPos .pos (.lamUnit callbackCut)
    intro h
    have bad : CmdD.done 42 = callbackCut :=
      ConsD.lamUnit.inj (CmdD.cut.inj h).2.2.2
    cases bad
  · have lookup (w : StepWorld) (e : CapRegistration) (h : w.registry.lookup? 7 = some e)
        (enabled : w.mask 7 = true) (same : e.expected = w.authority 7) :
        ((unfoldCapStore w.store).atStage 1).lookup? 7 =
          some ((cmdSpec 7 (w.authority 7) e.resume).atStage 0) := by
      rw [StepWorld.lookup_store, h, Option.map_some]
      simp only [StepWorld.entry, enabled, same, and_self, ↓reduceIte]
      rfl
    rw [lookup u ⟨callbackCut, hasCapSemPred 8⟩ rfl rfl rfl,
        lookup suspendedWorld ⟨suspendedWorld.authority 7, hasCapSemPred 8⟩ rfl rfl rfl]
    change some ((hasCapSemPred 7).atStage 0) ≠ some ((hasCapSemPred 8).atStage 0)
    intro eq
    have same : (hasCapSemPred 7).evalAt 0 reentrantSelfCapStore =
        (hasCapSemPred 8).evalAt 0 reentrantSelfCapStore :=
      congrArg (fun p => (capStage 0).holdsAt p (reentrantSelfCapStore.atStage 0)) (Option.some.inj eq)
    have lacks := (hasCapSemPred_evalAt 8 reentrantSelfCapStore 0).mp
      (same ▸ reentrantSelfCapStore_self_valid.1 0)
    cases lacks

theorem stepWorld_witness :
    ∃ w v : StepWorld, w.Valid ∧ v.Valid ∧ w.clock = 2 ∧ v.clock = 0 ∧
      v.authority 7 = .done 42 ∧ v.authority 8 = .done 8 ∧
      runCallbacks dependentCallbackClient 2 0 w = some (42, v) ∧ stepWorld (w.openInv 7) 7 = none ∧
      stepWorld { w with registry := FinMap.empty } 7 = none ∧
      stepWorld { w with clock := 0 } 7 = none := by
  let u := (suspendedWorld.openInv 7).closeInv 7 callbackCut 1
  let v := (u.openInv 7).closeInv 7 (.done 42) 0
  have one : stepWorld suspendedWorld 7 = some u := stepWorld_of_registered rfl rfl rfl rfl
  have two : stepWorld u 7 = some v := stepWorld_of_registered rfl rfl rfl rfl
  have run : runCallbacks dependentCallbackClient 2 0 suspendedWorld = some (42, v) := by
    simp only [runCallbacks, dependentCallbackClient, one,
      show u.authority 7 = callbackCut from rfl, callbackCut, two,
      show v.authority 7 = .done 42 from rfl]
  exact ⟨suspendedWorld, v, suspended_valid, (runCallbacks_preserves dependentCallbackClient suspended_valid run).1,
    rfl, rfl, rfl, rfl, run, stepWorld_no_reentry _ _, stepWorld_no_unregistered rfl, stepWorld_no_free_later rfl _⟩

/-- Roll the registration back after a successful call. The residual cut
would still reduce, but the old registration no longer authorizes it. -/
@[expose] def stepWorldChecks : Bool :=
  let w := suspendedWorld
  match stepWorld w 7 with
  | none => false
  | some u =>
    let snapshot := fun (s : StepWorld) k => (s.registry.lookup? k).map CapRegistration.expected
    u.clock == 1 && decide (u.authority 7 = callbackCut) &&
    decide (snapshot u 7 = some callbackCut) && decide (snapshot w 7 ≠ snapshot u 7) &&
    u.mask 8 && decide (u.authority 8 = w.authority 8) && decide (snapshot u 8 = snapshot w 8) &&
    (stepWorld (w.openInv 7) 7).isNone && (stepWorld {u with registry := w.registry} 7).isNone &&
    (stepWorld u 7).any (fun v => v.clock == 0 && decide (v.authority 7 = .done 42)) &&
    (runCallbacks dependentCallbackClient 2 0 w).any (fun result => result.1 == 42)

end Aurora.Core.GuardedClock

end
