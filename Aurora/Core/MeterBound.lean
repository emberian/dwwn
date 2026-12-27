module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Core.Syntax

/-! # Meter and observation accounting for `evalSem`

`evalSem` decrements the meter once per `memLoad` or `memStore` and at no
other point. `costDynamicWcet` charges four units for each of those nodes and
at least one unit for every other node, takes the larger branch of a choice
and multiplies a loop step by its fuel. This module relates the two.

For every term, environment and starting state:

* the final meter plus the number of recorded memory accesses equals the
  initial meter, whether the run finishes or traps;
* the final transcript is longer than the initial one by exactly the recorded
  transcript word count;
* four times the number of memory accesses, and the length of the program
  counter trace, are at most `costDynamicWcet`;
* a run that traps with `outOfMeter` stopped with an empty meter in front of an
  access that `costDynamicWcet` had already charged, so a start meter of at
  least a quarter of `costDynamicWcet` rules that trap out.

The transcript word count has no bound in terms of `costDynamicWcet` alone:
a commit absorbs as many words as its payload encodes to, and the blinding
function is a field of the machine state.
-/

public section
namespace Aurora.Core.Syntax
open Aurora.Prelude Aurora.Core

variable {S : AlgSig} {Φ : List (Ty S × SecrecyLabel)}
  {D : List (BindEntry S)} {p q : Nat} {a : Ty S} {s : SecrecyLabel}

/-- The machine state an outcome ends in, for a result or a trap. -/
@[expose] def outcomeState {α : Type} : StepOutcome α → MachineState
  | .ok _ st => st
  | .trapped _ st => st

/-- Accounting facts about one run that started with `meter` units and a
transcript of `tlen` words, against a static cost `cost`. -/
structure RunAccount {α : Type} (cost meter tlen : Nat) (r : StepOutcome α × StepObs) : Prop where
  meter_exact : (outcomeState r.1).meter + r.2.memAccesses.length = meter
  transcript_exact : (outcomeState r.1).transcript.length = tlen + r.2.transcriptCount
  mem_le : 4 * r.2.memAccesses.length ≤ cost
  pc_le : r.2.pcTrace.length ≤ cost
  out_of_meter : ∀ st', r.1 = .trapped .outOfMeter st' →
    st'.meter = 0 ∧ 4 * (r.2.memAccesses.length + 1) ≤ cost

namespace RunAccount

variable {α β : Type} {c c' k m m' tl tl' : Nat}

theorem mono {r : StepOutcome α × StepObs} (h : RunAccount c m tl r) (hc : c ≤ c') :
    RunAccount c' m tl r :=
  ⟨h.meter_exact, h.transcript_exact, Nat.le_trans h.mem_le hc, Nat.le_trans h.pc_le hc,
    fun st' e => ⟨(h.out_of_meter st' e).1, Nat.le_trans (h.out_of_meter st' e).2 hc⟩⟩

/-- A run with no observation of its own. An `outOfMeter` stop must come with
an empty meter and a cost of at least one access. -/
theorem stop (o : StepOutcome α) (hm : (outcomeState o).meter = m)
    (ht : (outcomeState o).transcript.length = tl)
    (hoom : ∀ st', o = .trapped .outOfMeter st' → st'.meter = 0 ∧ 4 ≤ c) :
    RunAccount c m tl (o, StepObs.empty) :=
  ⟨by simpa [Aurora.Prelude.StepObs.empty] using hm, by simpa [Aurora.Prelude.StepObs.empty] using ht,
    by simp [Aurora.Prelude.StepObs.empty], by simp [Aurora.Prelude.StepObs.empty],
    fun st' e => ⟨(hoom st' e).1, by simpa [Aurora.Prelude.StepObs.empty] using (hoom st' e).2⟩⟩

/-- Observations `pre` were emitted, and the meter and transcript moved
accordingly, before the run `r` began. -/
theorem pre {r : StepOutcome α × StepObs} (o : StepObs) (h : RunAccount c m' tl' r)
    (hm : m' + o.memAccesses.length = m) (ht : tl' = tl + o.transcriptCount)
    (hk : 4 * o.memAccesses.length ≤ k) (hp : o.pcTrace.length ≤ k) :
    RunAccount (k + c) m tl (r.1, o.append r.2) := by
  have h1 := h.meter_exact
  have h2 := h.transcript_exact
  have h3 := h.mem_le
  have h4 := h.pc_le
  refine ⟨?_, ?_, ?_, ?_, fun st' e => ?_⟩
  · simp only [Aurora.Prelude.StepObs.append, List.length_append]; omega
  · simp only [Aurora.Prelude.StepObs.append]; omega
  · simp only [Aurora.Prelude.StepObs.append, List.length_append]; omega
  · simp only [Aurora.Prelude.StepObs.append, List.length_append]; omega
  · have h5 := h.out_of_meter st' e
    refine ⟨h5.1, ?_⟩
    simp only [Aurora.Prelude.StepObs.append, List.length_append]
    omega

theorem trapped_left {reason : TrapReason} {stTr : MachineState} {obs : StepObs}
    (h : RunAccount c m tl ((.trapped reason stTr : StepOutcome α), obs)) :
    RunAccount (c + c') m tl ((.trapped reason stTr : StepOutcome β), obs) :=
  ⟨h.meter_exact, h.transcript_exact, Nat.le_trans h.mem_le (Nat.le_add_right _ _),
    Nat.le_trans h.pc_le (Nat.le_add_right _ _), fun st' e => by
      injection e with hr hs
      subst hr
      subst hs
      have := h.out_of_meter stTr rfl
      exact ⟨this.1, Nat.le_trans this.2 (Nat.le_add_right _ _)⟩⟩

theorem ok_left {v : α} {mid : MachineState} {obs : StepObs} {r : StepOutcome β × StepObs}
    (h₁ : RunAccount c m tl ((.ok v mid : StepOutcome α), obs))
    (h₂ : RunAccount c' mid.meter mid.transcript.length r) :
    RunAccount (c + c') m tl (r.1, obs.append r.2) :=
  pre obs h₂ h₁.meter_exact h₁.transcript_exact h₁.mem_le h₁.pc_le

/-- Replacing the state of a trap by one with the same meter and transcript. -/
theorem trap_state {reason : TrapReason} {t t' : MachineState} {obs : StepObs}
    (h : RunAccount c m tl ((.trapped reason t : StepOutcome α), obs))
    (hm : t'.meter = t.meter) (ht : t'.transcript = t.transcript) :
    RunAccount c m tl ((.trapped reason t' : StepOutcome α), obs) :=
  ⟨by simpa [outcomeState, hm] using h.meter_exact,
    by simpa [outcomeState, ht] using h.transcript_exact, h.mem_le, h.pc_le, fun st' e => by
      injection e with hr hs
      subst hr
      subst hs
      have := h.out_of_meter t rfl
      exact ⟨hm.trans this.1, this.2⟩⟩

end RunAccount

/-- The unstrided loop driver: `fuel` steps and one continuation at most. -/
theorem runThetaLoop_account {A B C : Type}
    (stepFn : A → MachineState → StepOutcome (Sum A B) × StepObs)
    (contFn : B → MachineState → StepOutcome C × StepObs) (cs ck : Nat)
    (hs : ∀ x st, RunAccount cs st.meter st.transcript.length (stepFn x st))
    (hk : ∀ y st, RunAccount ck st.meter st.transcript.length (contFn y st)) :
    ∀ (fuel : Nat) (x : A) (st : MachineState),
      RunAccount (fuel * cs + ck) st.meter st.transcript.length
        (runThetaLoop stepFn contFn fuel x st) := by
  intro fuel
  induction fuel with
  | zero =>
    intro x st
    exact RunAccount.stop _ rfl rfl (fun st' e => by cases e)
  | succ n ih =>
    intro x st
    have hstep := hs x st
    have hcost : (n + 1) * cs + ck = cs + (n * cs + ck) := by rw [Nat.succ_mul]; omega
    rw [runThetaLoop, hcost]
    cases hr : stepFn x st with
    | mk o obs =>
      rw [hr] at hstep
      cases o with
      | trapped reason sTr => exact hstep.trapped_left
      | ok v sNext =>
        cases v with
        | inl next => exact hstep.ok_left (ih next sNext)
        | inr done =>
          exact (hstep.ok_left (hk done sNext)).mono (by omega)

/-- The strided loop driver. Rebasing the phase offset leaves the meter and
the transcript alone. -/
theorem runThetaPhases_account {A B C : Type}
    (stepFn : A → MachineState → StepOutcome (Sum A B) × StepObs)
    (contFn : B → MachineState → StepOutcome C × StepObs) (stride base cs ck : Nat)
    (hs : ∀ x st, RunAccount cs st.meter st.transcript.length (stepFn x st))
    (hk : ∀ y st, RunAccount ck st.meter st.transcript.length (contFn y st)) :
    ∀ (fuel i : Nat) (x : A) (st : MachineState),
      RunAccount (fuel * cs + ck) st.meter st.transcript.length
        (runThetaPhases stepFn contFn stride base fuel i x st) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i x st
    exact RunAccount.stop _ rfl rfl (fun st' e => by cases e)
  | succ n ih =>
    intro i x st
    have hstep : RunAccount cs st.meter st.transcript.length
        (stepFn x { st with phaseOffset := base + i * stride }) :=
      hs x { st with phaseOffset := base + i * stride }
    have hcost : (n + 1) * cs + ck = cs + (n * cs + ck) := by rw [Nat.succ_mul]; omega
    rw [runThetaPhases, hcost]
    cases hr : stepFn x { st with phaseOffset := base + i * stride } with
    | mk o obs =>
      rw [hr] at hstep
      cases o with
      | trapped reason sTr =>
        show RunAccount _ _ _
          ((StepOutcome.trapped reason { sTr with phaseOffset := base } : StepOutcome C), obs)
        exact (RunAccount.trap_state (t' := { sTr with phaseOffset := base }) hstep rfl rfl).trapped_left
      | ok v sNext =>
        cases v with
        | inl next =>
          show RunAccount _ _ _
            ((runThetaPhases stepFn contFn stride base n (i + 1) next sNext).1,
              obs.append (runThetaPhases stepFn contFn stride base n (i + 1) next sNext).2)
          exact hstep.ok_left (ih (i + 1) next sNext)
        | inr done =>
          show RunAccount _ _ _
            ((contFn done { sNext with phaseOffset := base }).1,
              obs.append (contFn done { sNext with phaseOffset := base }).2)
          exact (hstep.ok_left (hk done { sNext with phaseOffset := base })).mono (by omega)

theorem runStridedThetaLoop_account {A B C : Type} (stride : Nat)
    (stepFn : A → MachineState → StepOutcome (Sum A B) × StepObs)
    (contFn : B → MachineState → StepOutcome C × StepObs) (cs ck : Nat)
    (hs : ∀ x st, RunAccount cs st.meter st.transcript.length (stepFn x st))
    (hk : ∀ y st, RunAccount ck st.meter st.transcript.length (contFn y st))
    (fuel : Nat) (x : A) (st : MachineState) :
    RunAccount (fuel * cs + ck) st.meter st.transcript.length
      (runStridedThetaLoop stride stepFn contFn fuel x st) := by
  cases stride with
  | zero => exact runThetaLoop_account stepFn contFn cs ck hs hk fuel x st
  | succ n => exact runThetaPhases_account stepFn contFn (n + 1) st.phaseOffset cs ck hs hk fuel 0 x st

-- Keep the generated matcher independent of the sparse bit-mask primitive.
set_option backward.match.sparseCases false in
/-- Accounting for every term, environment and starting state. -/
theorem evalSem_account (t : Term S Φ D p q a s) :
    ∀ (φ : PhiEnv Φ) (δ : DeltaEnv D) (st : MachineState),
      RunAccount (costDynamicWcet t) st.meter st.transcript.length (evalSem φ δ st t) := by
  induction t with
  | ret _ x =>
    intro φ δ st
    simp only [evalSem, costDynamicWcet]
    exact RunAccount.stop _ rfl rfl (fun st' e => by cases e)
  | parkCut _ _ _ _ _ _ _ x =>
    intro φ δ st
    simp only [evalSem, costDynamicWcet]
    exact RunAccount.stop _ rfl rfl (fun st' e => by cases e)
  | letNeed _ _ _ _ _ ih | letPair _ _ _ _ _ _ _ ih | readReg _ _ _ _ ih | readPc _ _ _ ih =>
    intro φ δ st
    simp only [evalSem, costDynamicWcet]
    exact (ih φ _ st).mono (Nat.le_add_left _ _)
  | bridgeCut _ _ _ _ _ _ _ _ _ ih =>
    intro φ δ st
    simp only [evalSem, costDynamicWcet]
    exact (ih φ _ st).mono (Nat.le_add_left _ _)
  | letPhi sp x k ix ik =>
    intro φ δ st
    have h1 := ix φ (splitDeltaEnv sp δ).1 st
    simp only [evalSem, costDynamicWcet]
    cases hr : evalSem φ (splitDeltaEnv sp δ).1 st x with
    | mk o obs =>
      rw [hr] at h1
      cases o with
      | trapped reason sTr => exact h1.trapped_left
      | ok v mid => exact h1.ok_left (ik _ _ mid)
  | @shiftCommit _ _ _ _ _ _ _ _ secA _ holder tag g _ sp x _ ih =>
    intro φ δ st
    simp only [evalSem, costDynamicWcet]
    cases hc : (secA == SecrecyLabel.pub && holder == CommitHolder.localProver) with
    | true =>
      simp only [↓reduceIte]
      exact RunAccount.pre _ (ih φ _ _) rfl (by simp [List.length_append])
        (by simp [Aurora.Prelude.StepObs.empty]) (by simp [Aurora.Prelude.StepObs.empty])
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact RunAccount.pre _ (ih φ _ _) rfl (by simp [List.length_append])
        (by simp [Aurora.Prelude.StepObs.empty]) (by simp [Aurora.Prelude.StepObs.empty])
  | squeezeChallenge _ _ _ _ ih =>
    intro φ δ st
    simp only [evalSem, costDynamicWcet]
    exact RunAccount.pre _ (ih _ δ _) rfl
      (by simp [List.length_append]; omega)
      (by simp [Aurora.Prelude.StepObs.empty]) (by simp [Aurora.Prelude.StepObs.empty])
  | memLoad _ _ _ _ sp x _ ih =>
    intro φ δ st
    simp only [evalSem, costDynamicWcet]
    split
    · rename_i hz
      exact RunAccount.stop _ rfl rfl (fun st' e => by
        injection e with _ hs
        subst hs
        exact ⟨by simpa using hz, by omega⟩)
    · rename_i hz
      have hpos : st.meter ≠ 0 := by simpa using hz
      exact RunAccount.pre _ (ih φ _ _) (by simp; omega) rfl
        (by simp) (by simp [Aurora.Prelude.StepObs.empty])
  | memStore _ _ _ _ _ _ _ ih =>
    intro φ δ st
    simp only [evalSem, costDynamicWcet]
    split
    · rename_i hz
      exact RunAccount.stop _ rfl rfl (fun st' e => by
        injection e with _ hs
        subst hs
        exact ⟨by simpa using hz, by omega⟩)
    · rename_i hz
      have hpos : st.meter ≠ 0 := by simpa using hz
      exact RunAccount.pre _ (ih φ _ _) (by simp; omega) rfl
        (by simp) (by simp [Aurora.Prelude.StepObs.empty])
  | specCapCheck _ _ _ _ _ ih =>
    intro φ δ st
    simp only [evalSem, costDynamicWcet]
    split
    · exact (ih φ _ st).mono (Nat.le_add_left _ _)
    · exact RunAccount.stop _ rfl rfl (fun st' e => by cases e)
  | fillCut _ _ _ _ _ _ _ _ _ ih =>
    intro φ δ st
    simp only [evalSem, costDynamicWcet]
    split
    · exact (ih φ _ st).mono (Nat.le_add_left _ _)
    · exact RunAccount.stop _ rfl rfl (fun st' e => by cases e)
  | parCommit _ _ w pc _ _ ih =>
    intro φ δ st
    cases pc with
    | none =>
      simp only [evalSem, costDynamicWcet]
      split
      · exact RunAccount.stop _ rfl rfl (fun st' e => by cases e)
      · exact RunAccount.pre _ (ih φ _ _) rfl rfl (Nat.zero_le _) (Nat.zero_le _)
    | some e =>
      simp only [evalSem, costDynamicWcet]
      split
      · exact RunAccount.stop _ rfl rfl (fun st' e => by cases e)
      · exact RunAccount.pre _ (ih φ _ _) rfl rfl (Nat.zero_le _) (Nat.le_add_left 1 _)
  | gammaMux sp c _ _ iy ino =>
    intro φ δ st
    simp only [evalSem, costDynamicWcet]
    refine RunAccount.pre _ ?_ rfl rfl (k := 1) (by simp [Aurora.Prelude.StepObs.empty]) (by simp [Aurora.Prelude.StepObs.empty])
    split
    · exact (iy φ _ st).mono (Nat.le_max_left _ _)
    · exact (ino φ _ st).mono (Nat.le_max_right _ _)
  | caseSum _ _ _ _ sp x _ _ il ir =>
    intro φ δ st
    simp only [evalSem, costDynamicWcet]
    refine RunAccount.pre _ ?_ rfl rfl (k := 1) (by simp [Aurora.Prelude.StepObs.empty]) (by simp [Aurora.Prelude.StepObs.empty])
    split
    · exact (il φ _ st).mono (Nat.le_max_left _ _)
    · exact (ir φ _ st).mono (Nat.le_max_right _ _)
  | thetaLoop fuel sp x _ _ ist ik =>
    intro φ δ st
    simp only [evalSem, costDynamicWcet]
    exact runStridedThetaLoop_account _ _ _ _ _ (fun acc cur => ist φ _ cur)
      (fun v cur => ik φ _ cur) fuel _ st

/-- The meter is spent on memory accesses and on nothing else: the final
meter plus the number of recorded accesses is the initial meter. -/
theorem evalSem_meter_accounting (t : Term S Φ D p q a s) (φ : PhiEnv Φ) (δ : DeltaEnv D)
    (st : MachineState) :
    (outcomeState (evalSem φ δ st t).1).meter + (evalSem φ δ st t).2.memAccesses.length =
      st.meter :=
  (evalSem_account t φ δ st).meter_exact

/-- The transcript grows by exactly the recorded word count. -/
theorem evalSem_transcript_accounting (t : Term S Φ D p q a s) (φ : PhiEnv Φ)
    (δ : DeltaEnv D) (st : MachineState) :
    (outcomeState (evalSem φ δ st t).1).transcript.length =
      st.transcript.length + (evalSem φ δ st t).2.transcriptCount :=
  (evalSem_account t φ δ st).transcript_exact

/-- Meter consumed, memory accesses and program counter events against the
static worst-case cost. -/
theorem evalSem_wcet_bounds (t : Term S Φ D p q a s) (φ : PhiEnv Φ) (δ : DeltaEnv D)
    (st : MachineState) :
    4 * (st.meter - (outcomeState (evalSem φ δ st t).1).meter) ≤ costDynamicWcet t ∧
    4 * (evalSem φ δ st t).2.memAccesses.length ≤ costDynamicWcet t ∧
    (evalSem φ δ st t).2.pcTrace.length ≤ costDynamicWcet t := by
  have h := evalSem_account t φ δ st
  have h1 := h.meter_exact
  have h2 := h.mem_le
  exact ⟨by omega, h2, h.pc_le⟩

/-- A start meter of at least a quarter of the static cost is never exhausted. -/
theorem evalSem_no_outOfMeter (t : Term S Φ D p q a s) (φ : PhiEnv Φ) (δ : DeltaEnv D)
    (st : MachineState) (budget : costDynamicWcet t ≤ 4 * st.meter) (st' : MachineState) :
    (evalSem φ δ st t).1 ≠ .trapped .outOfMeter st' := by
  intro e
  have h := evalSem_account t φ δ st
  have h1 := h.meter_exact
  obtain ⟨hz, hb⟩ := h.out_of_meter st' e
  rw [e] at h1
  simp only [outcomeState] at h1
  omega

/-- A WCET reservation backed by the machine meter rules out memory-meter
traps. Only loads and stores debit the meter. The separate iteration fuel
of a thetaLoop may still run out. -/
theorem evalSem_budget_safe (t : Term S Φ D p q a s) (φ : PhiEnv Φ) (δ : DeltaEnv D)
    (st : MachineState) (budget : Nat) (fits : costDynamicWcet t ≤ budget)
    (funded : budget ≤ st.meter) (st' : MachineState) :
    (evalSem φ δ st t).1 ≠ .trapped .outOfMeter st' :=
  evalSem_no_outOfMeter t φ δ st (by omega) st'

end Aurora.Core.Syntax

end
