module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lift.MachineTable.Step

/-! Cut-point validation and trace noninterference for any machine table. -/

public section
namespace Aurora.Lift

/-! ## 6. Readings (c) & (d): `SydTv` Cut-Point Equivalence (`n = 0` & `n > 0`) & `IsaStepObs` CT -/

/-- Iterate `specStep` `n` times from `m₀`. -/
@[expose] def iterSpec {SpecState : Type} (specStep : SpecState → SpecState) :
    Nat → SpecState → SpecState
  | 0, m => m
  | n + 1, m => specStep (iterSpec specStep n m)

private theorem iterSpec_shift {SpecState : Type} (specStep : SpecState → SpecState) :
    (rem : Nat) → (m : SpecState) →
    iterSpec specStep rem (specStep m) = specStep (iterSpec specStep rem m)
  | 0, _ => rfl
  | rem + 1, m => congrArg specStep (iterSpec_shift specStep rem m)

/-- Execute `k` basic-block / loop-body cuts over `Table`-encoded observations. -/
@[expose] def runTableCuts {State Addr : Type}
    (cutStep : State → Option (State × List (IsaStepObs Addr))) :
    Nat → State → Option (State × List (IsaStepObs Addr))
  | 0, s => some (s, [])
  | k + 1, s =>
    match cutStep s with
    | none => none
    | some (s₁, tr₁) =>
      match runTableCuts cutStep k s₁ with
      | none => none
      | some (s₂, tr₂) => some (s₂, tr₁ ++ tr₂)

/-- Concatenate public `IsaStepObs` schedule across `remaining` loop iterations starting at `idx`. -/
@[expose] def loopObsSchedule {Addr : Type} (sched : Nat → List (IsaStepObs Addr)) :
    Nat → Nat → List (IsaStepObs Addr)
  | 0, _ => []
  | k + 1, idx => sched idx ++ loopObsSchedule sched k (idx + 1)

/-- Full public `IsaStepObs` trace schedule covering **both** `n = 0` (wrapper early return) and `n > 0`. -/
@[expose] def fullLoopSchedule {Addr : Type}
    (zeroSched entrySched : List (IsaStepObs Addr))
    (bodySched : Nat → List (IsaStepObs Addr))
    (exitSched : List (IsaStepObs Addr)) : Nat → List (IsaStepObs Addr)
  | 0 => zeroSched
  | k + 1 => entrySched ++ loopObsSchedule bodySched (k + 1) 0 ++ exitSched

/-- Unrestricted `SydTv` cut-point certificate over decoded machine cuts (`n = 0` and `n > 0`). -/
structure TableLoopCert (State SpecState Addr : Type)
    (fullExec : Nat → State → Option (State × List (IsaStepObs Addr)))
    (bodyCut  : State → Option (State × List (IsaStepObs Addr)))
    (specStep : SpecState → SpecState)
    (Post     : Nat → State → SpecState → Prop) where
  zeroSched   : List (IsaStepObs Addr)
  entrySched  : List (IsaStepObs Addr)
  bodySched   : Nat → List (IsaStepObs Addr)
  exitSched   : List (IsaStepObs Addr)
  zeroClean   : AllObsClean zeroSched = true
  entryClean  : AllObsClean entrySched = true
  bodyClean   : ∀ i : Nat, AllObsClean (bodySched i) = true
  exitClean   : AllObsClean exitSched = true
  LoopRel     : Nat → Nat → State → SpecState → Prop
  zero_cut    : ∀ s₀ m₀, LoopRel 0 0 s₀ m₀ →
    ∃ sF, fullExec 0 s₀ = some (sF, zeroSched) ∧ Post 0 sF m₀
  pos_entry   : ∀ k s₀ m₀, LoopRel (k + 1) 0 s₀ m₀ →
    ∃ sHead, LoopRel (k + 1) 0 sHead m₀ ∧
      (∀ sLoopEnd trLoop,
        runTableCuts bodyCut (k + 1) sHead = some (sLoopEnd, trLoop) →
        LoopRel (k + 1) (k + 1) sLoopEnd (iterSpec specStep (k + 1) m₀) →
        ∃ sF,
          fullExec (k + 1) s₀ = some (sF, entrySched ++ trLoop ++ exitSched) ∧
          Post (k + 1) sF (iterSpec specStep (k + 1) m₀))
  pos_body    : ∀ bound i s m, i < bound → LoopRel bound i s m →
    ∃ s', bodyCut s = some (s', bodySched i) ∧ LoopRel bound (i + 1) s' (specStep m)

private theorem runTableCuts_loop_sound {State SpecState Addr : Type}
    {fullExec : Nat → State → Option (State × List (IsaStepObs Addr))}
    {bodyCut  : State → Option (State × List (IsaStepObs Addr))}
    {specStep : SpecState → SpecState}
    {Post     : Nat → State → SpecState → Prop}
    (C : TableLoopCert State SpecState Addr fullExec bodyCut specStep Post)
    (bound : Nat) :
    (rem : Nat) → (idx : Nat) → (s : State) → (m : SpecState) →
    idx + rem = bound →
    C.LoopRel bound idx s m →
    ∃ sEnd,
      runTableCuts bodyCut rem s = some (sEnd, loopObsSchedule C.bodySched rem idx) ∧
      C.LoopRel bound bound sEnd (iterSpec specStep rem m)
  | 0, idx, s, m, hSum, hRel => by
    rw [Nat.add_zero] at hSum
    subst hSum
    exact ⟨s, rfl, hRel⟩
  | rem + 1, idx, s, m, hSum, hRel => by
    have hLt : idx < bound := by
      rw [← hSum]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self idx)
        (by rw [Nat.add_succ]; exact Nat.succ_le_succ (Nat.le_add_right idx rem))
    have hShiftSum : (idx + 1) + rem = bound := by
      rw [Nat.add_assoc, Nat.add_comm 1 rem, ← Nat.add_assoc]
      exact hSum
    obtain ⟨s₁, hBody, hRel₁⟩ := C.pos_body bound idx s m hLt hRel
    obtain ⟨sEnd, hTail, hRelEnd⟩ :=
      runTableCuts_loop_sound C bound rem (idx + 1) s₁ (specStep m) hShiftSum hRel₁
    rw [iterSpec_shift] at hRelEnd
    refine ⟨sEnd, ?_, hRelEnd⟩
    unfold runTableCuts loopObsSchedule
    rw [hBody]
    dsimp only
    rw [hTail]

private theorem allObsClean_append {Addr : Type} (xs ys : List (IsaStepObs Addr)) :
    AllObsClean xs = true → AllObsClean ys = true → AllObsClean (xs ++ ys) = true := by
  unfold AllObsClean
  rw [List.all_append, Bool.and_eq_true]
  exact fun hx hy => ⟨hx, hy⟩

private theorem allObsClean_loopSchedule {Addr : Type}
    (sched : Nat → List (IsaStepObs Addr))
    (hAll : ∀ i : Nat, AllObsClean (sched i) = true) :
    (rem : Nat) → (idx : Nat) → AllObsClean (loopObsSchedule sched rem idx) = true
  | 0, _ => rfl
  | rem + 1, idx =>
    allObsClean_append (sched idx) (loopObsSchedule sched rem (idx + 1))
      (hAll idx) (allObsClean_loopSchedule sched hAll rem (idx + 1))

/-- **Reading (c) — Unrestricted `SydTv` Cut-Point Refinement (`table_sydtv_refines_all_n`).** -/
theorem table_sydtv_refines_all_n {State SpecState Addr : Type}
    {fullExec : Nat → State → Option (State × List (IsaStepObs Addr))}
    {bodyCut  : State → Option (State × List (IsaStepObs Addr))}
    {specStep : SpecState → SpecState}
    {Post     : Nat → State → SpecState → Prop}
    (C : TableLoopCert State SpecState Addr fullExec bodyCut specStep Post)
    (n : Nat) (s₀ : State) (m₀ : SpecState)
    (hInit : C.LoopRel n 0 s₀ m₀) :
    let sched := fullLoopSchedule C.zeroSched C.entrySched C.bodySched C.exitSched n
    ∃ sF,
      fullExec n s₀ = some (sF, sched) ∧
      Post n sF (iterSpec specStep n m₀) ∧
      AllObsClean sched = true := by
  cases n with
  | zero =>
    obtain ⟨sF, hZero, hPost⟩ := C.zero_cut s₀ m₀ hInit
    exact ⟨sF, hZero, hPost, C.zeroClean⟩
  | succ k =>
    obtain ⟨sHead, hHeadRel, hWrap⟩ := C.pos_entry k s₀ m₀ hInit
    obtain ⟨sLoopEnd, hLoopRun, hLoopRel⟩ :=
      runTableCuts_loop_sound C (k + 1) (k + 1) 0 sHead m₀ (Nat.zero_add (k + 1)) hHeadRel
    obtain ⟨sF, hFull, hPost⟩ :=
      hWrap sLoopEnd (loopObsSchedule C.bodySched (k + 1) 0) hLoopRun hLoopRel
    have hClean : AllObsClean
        (C.entrySched ++ loopObsSchedule C.bodySched (k + 1) 0 ++ C.exitSched) = true :=
      allObsClean_append _ C.exitSched
        (allObsClean_append C.entrySched _ C.entryClean
          (allObsClean_loopSchedule C.bodySched C.bodyClean (k + 1) 0))
        C.exitClean
    exact ⟨sF, hFull, hPost, hClean⟩

/-- **Reading (d) — 3-Way `IsaStepObs` Constant-Time & `SpecCapGate` Noninterference
(`table_three_way_ct_noninterference`).** -/
theorem table_three_way_ct_noninterference {State SpecState Addr : Type}
    {fullExec : Nat → State → Option (State × List (IsaStepObs Addr))}
    {bodyCut  : State → Option (State × List (IsaStepObs Addr))}
    {specStep : SpecState → SpecState}
    {Post     : Nat → State → SpecState → Prop}
    (C : TableLoopCert State SpecState Addr fullExec bodyCut specStep Post)
    (n : Nat) (s₁ s₂ : State) (m₁ m₂ : SpecState)
    (hInit₁ : C.LoopRel n 0 s₁ m₁)
    (hInit₂ : C.LoopRel n 0 s₂ m₂) :
    ∃ sF₁ sF₂ tr,
      fullExec n s₁ = some (sF₁, tr) ∧
      fullExec n s₂ = some (sF₂, tr) ∧
      AllObsClean tr = true ∧
      Post n sF₁ (iterSpec specStep n m₁) ∧
      Post n sF₂ (iterSpec specStep n m₂) := by
  obtain ⟨sF₁, hRun₁, hPost₁, hClean⟩ := table_sydtv_refines_all_n C n s₁ m₁ hInit₁
  obtain ⟨sF₂, hRun₂, hPost₂, _⟩ := table_sydtv_refines_all_n C n s₂ m₂ hInit₂
  exact ⟨sF₁, sF₂, fullLoopSchedule C.zeroSched C.entrySched C.bodySched C.exitSched n,
    hRun₁, hRun₂, hClean, hPost₁, hPost₂⟩

end Aurora.Lift
