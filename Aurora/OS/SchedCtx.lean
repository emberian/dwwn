module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

/-! Shared seL4-RT budget queue used by Aul4 and the semantic OS. -/

public section
namespace Aurora.OS

/-- One sporadic replenishment entry `(amount, eligibleAt)` in a `SchedCtx` sliding window. -/
structure Replenishment where
  amount     : Nat
  eligibleAt : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Load-bearing sporadic real-time `seL4-RT` scheduling context `(budgetB, periodT, maxRefills, refills, band)`. -/
structure SchedCtx where
  budgetB    : Nat
  periodT    : Nat
  maxRefills : Nat
  refills    : List Replenishment
  band       : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Total budget currently tracked across all entries in a replenishment queue. -/
@[expose] def totalReplenishment : List Replenishment → Nat
  | [] => 0
  | r :: rs => r.amount + totalReplenishment rs

/-- Total currently eligible budget at wall-clock time `now`. -/
@[expose] def eligibleBudget (now : Nat) : List Replenishment → Nat
  | [] => 0
  | r :: rs =>
    (if r.eligibleAt ≤ now then r.amount else 0) + eligibleBudget now rs

/-- Current eligible head budget of `sc` at time `now`. -/
@[expose] def SchedCtx.headRefill (sc : SchedCtx) (now : Nat) : Nat :=
  eligibleBudget now sc.refills

/-- Structural sporadic-server well-formedness invariant: positive `maxRefills` & `periodT`,
bounded queue length `≤ maxRefills`, and total replenished mass `≤ budgetB`. -/
@[expose] def SchedCtxWellFormed (sc : SchedCtx) : Prop :=
  1 ≤ sc.maxRefills ∧ 1 ≤ sc.periodT ∧
  sc.refills.length ≤ sc.maxRefills ∧
  totalReplenishment sc.refills ≤ sc.budgetB

/-- Closed non-vacuous witness establishing `SchedCtxWellFormed`. -/
theorem schedCtxWellFormed_closed_witness :
    SchedCtxWellFormed ⟨100, 1000, 4, [⟨100, 0⟩], 1⟩ := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Coalesce an incoming replenishment into the tail entry when `maxRefills` is reached. -/
@[expose] def coalesceLastReplenishment (addAmt eligAt : Nat) :
    List Replenishment → List Replenishment
  | [] => [{ amount := addAmt, eligibleAt := eligAt }]
  | [r] => [{ amount := r.amount + addAmt, eligibleAt := Nat.max r.eligibleAt eligAt }]
  | r :: r2 :: rs => r :: coalesceLastReplenishment addAmt eligAt (r2 :: rs)

private theorem totalReplenishment_coalesceLast (addAmt eligAt : Nat) :
    (rs : List Replenishment) →
    totalReplenishment (coalesceLastReplenishment addAmt eligAt rs) =
      totalReplenishment rs + addAmt
  | [] => by simp [coalesceLastReplenishment, totalReplenishment]
  | [r] => by simp [coalesceLastReplenishment, totalReplenishment]
  | r :: r2 :: rs => by
    simp only [coalesceLastReplenishment, totalReplenishment,
      totalReplenishment_coalesceLast addAmt eligAt (r2 :: rs)]
    omega

private theorem length_coalesceLast_nonempty (addAmt eligAt : Nat) :
    (r : Replenishment) → (rs : List Replenishment) →
    (coalesceLastReplenishment addAmt eligAt (r :: rs)).length = (r :: rs).length
  | _, [] => rfl
  | _, r2 :: rs => by
    simp only [coalesceLastReplenishment, List.length_cons,
      length_coalesceLast_nonempty addAmt eligAt r2 rs]

private theorem totalReplenishment_append (xs ys : List Replenishment) :
    totalReplenishment (xs ++ ys) = totalReplenishment xs + totalReplenishment ys := by
  induction xs with
  | nil => simp [totalReplenishment]
  | cons x rest ih => simp [totalReplenishment, ih, Nat.add_assoc]

/-- Schedule a sporadic replenishment of `addAmt` at `eligibleAt`, clamping against `sc.budgetB`
and coalescing into the tail slot when `sc.refills.length ≥ sc.maxRefills`. -/
@[expose] def replenishSporadic (sc : SchedCtx) (addAmt eligibleAt : Nat) : SchedCtx :=
  let curTotal := totalReplenishment sc.refills
  let clamped := Nat.min addAmt (sc.budgetB - curTotal)
  if clamped == 0 || sc.maxRefills == 0 then
    sc
  else if sc.refills.length < sc.maxRefills then
    { sc with refills := sc.refills ++ [{ amount := clamped, eligibleAt := eligibleAt }] }
  else
    { sc with refills := coalesceLastReplenishment clamped eligibleAt sc.refills }

private theorem replenishSporadic_preserves_bounds (sc : SchedCtx) (addAmt eligAt : Nat)
    (hMax : 1 ≤ sc.maxRefills) (hLen : sc.refills.length ≤ sc.maxRefills)
    (hTot : totalReplenishment sc.refills ≤ sc.budgetB) :
    totalReplenishment (replenishSporadic sc addAmt eligAt).refills ≤ sc.budgetB ∧
    (replenishSporadic sc addAmt eligAt).refills.length ≤ sc.maxRefills := by
  unfold replenishSporadic
  dsimp only
  by_cases hSkip : (Nat.min addAmt (sc.budgetB - totalReplenishment sc.refills) == 0 || sc.maxRefills == 0) = true
  · simp only [hSkip, ↓reduceIte]
    exact ⟨hTot, hLen⟩
  · simp only [hSkip, Bool.false_eq_true, ↓reduceIte]
    by_cases hLt : sc.refills.length < sc.maxRefills
    · simp only [hLt, ↓reduceIte, totalReplenishment_append, totalReplenishment, List.length_append,
        List.length_singleton]
      have hMin : Nat.min addAmt (sc.budgetB - totalReplenishment sc.refills) ≤
          sc.budgetB - totalReplenishment sc.refills := Nat.min_le_right _ _
      omega
    · simp only [hLt, ↓reduceIte, totalReplenishment_coalesceLast]
      have hMin : Nat.min addAmt (sc.budgetB - totalReplenishment sc.refills) ≤
          sc.budgetB - totalReplenishment sc.refills := Nat.min_le_right _ _
      refine ⟨by omega, ?_⟩
      cases hRs : sc.refills with
      | nil =>
        simp only [hRs, List.length_nil] at hLt
        omega
      | cons r rest =>
        rw [length_coalesceLast_nonempty]
        rw [hRs] at hLen
        exact hLen

/-- Drain `need` units from currently eligible refills (`r.eligibleAt ≤ now`). -/
@[expose] def drainEligible (now : Nat) : Nat → List Replenishment → List Replenishment
  | 0, rs => rs
  | _, [] => []
  | need + 1, r :: rs =>
    if r.eligibleAt ≤ now then
      if need + 1 < r.amount then
        { r with amount := r.amount - (need + 1) } :: rs
      else
        drainEligible now ((need + 1) - r.amount) rs
    else
      r :: drainEligible now (need + 1) rs

private theorem drainEligible_length_le (now : Nat) :
    (rs : List Replenishment) → (need : Nat) → (drainEligible now need rs).length ≤ rs.length
  | [], 0 => Nat.le_refl 0
  | [], _ + 1 => Nat.le_refl 0
  | r :: rs, 0 => Nat.le_refl _
  | r :: rs, need + 1 => by
    unfold drainEligible
    split
    · split
      · simp
      · exact Nat.le_trans (drainEligible_length_le now rs _) (Nat.le_succ _)
    · simp only [List.length_cons]
      exact Nat.succ_le_succ (drainEligible_length_le now rs _)

private theorem drainEligible_total_le (now : Nat) :
    (rs : List Replenishment) → (need : Nat) →
    totalReplenishment (drainEligible now need rs) ≤ totalReplenishment rs
  | [], 0 => Nat.le_refl 0
  | [], _ + 1 => Nat.le_refl 0
  | r :: rs, 0 => Nat.le_refl _
  | r :: rs, need + 1 => by
    unfold drainEligible
    split
    · split
      · simp only [totalReplenishment]
        omega
      · exact Nat.le_trans (drainEligible_total_le now rs _) (by simp [totalReplenishment])
    · simp only [totalReplenishment]
      exact Nat.add_le_add_left (drainEligible_total_le now rs _) r.amount

/-- Sporadic `seL4-RT` WCET admission: drains `wcet` from refills eligible at `now` and schedules
a sporadic replenishment of `wcet` at `now + sc.periodT` (bounded by `maxRefills` and `budgetB`). -/
@[expose] def consumeWcet (sc : SchedCtx) (now wcet : Nat) : Option SchedCtx :=
  if wcet ≤ sc.headRefill now then
    let drained := drainEligible now wcet sc.refills
    some (replenishSporadic { sc with refills := drained } wcet (now + sc.periodT))
  else
    none

theorem consumeWcet_preserves_parameters {sc next : SchedCtx} {now amount : Nat}
    (step : consumeWcet sc now amount = some next) :
    next.budgetB = sc.budgetB ∧ next.periodT = sc.periodT ∧ next.maxRefills = sc.maxRefills := by
  unfold consumeWcet at step
  split at step
  · injection step with e
    subst next
    unfold replenishSporadic
    dsimp only
    split
    · exact ⟨rfl, rfl, rfl⟩
    · split <;> exact ⟨rfl, rfl, rfl⟩
  · cases step

/-- **Sporadic Server Budget Conservation (`consumeWcet_total_Replenished_le_budgetB`):**
Consuming any admissible `wcet` preserves the sporadic-server invariants: total replenished mass
never exceeds `sc.budgetB`, queue length never exceeds `sc.maxRefills`, and `(budgetB, periodT)`
remain invariant. -/
theorem consumeWcet_total_Replenished_le_budgetB (sc sc' : SchedCtx) (now wcet : Nat)
    (hWf : SchedCtxWellFormed sc)
    (hConsume : consumeWcet sc now wcet = some sc') :
    totalReplenishment sc'.refills ≤ sc.budgetB ∧
    sc'.refills.length ≤ sc.maxRefills ∧
    SchedCtxWellFormed sc' := by
  obtain ⟨hBudEq, hPerEq, hMaxEq⟩ := consumeWcet_preserves_parameters hConsume
  obtain ⟨hMax, hPer, hLen, hTot⟩ := hWf
  unfold consumeWcet at hConsume
  split at hConsume
  · injection hConsume with hEq
    subst hEq
    have hDrLen : (drainEligible now wcet sc.refills).length ≤ sc.maxRefills :=
      Nat.le_trans (drainEligible_length_le now sc.refills wcet) hLen
    have hDrTot : totalReplenishment (drainEligible now wcet sc.refills) ≤ sc.budgetB :=
      Nat.le_trans (drainEligible_total_le now sc.refills wcet) hTot
    have hBounds := replenishSporadic_preserves_bounds
      { sc with refills := drainEligible now wcet sc.refills } wcet (now + sc.periodT)
      hMax hDrLen hDrTot
    refine ⟨hBounds.1, hBounds.2, ?_, ?_, ?_, ?_⟩
    · rw [hMaxEq]; exact hMax
    · rw [hPerEq]; exact hPer
    · rw [hMaxEq]; exact hBounds.2
    · rw [hBudEq]; exact hBounds.1
  · cases hConsume

/-- Run time-stamped (tick, WCET) requests in order. A clock rollback or an
overdrawn request rejects the trace at the first invalid step. -/
@[expose] def runWcetTrace (sc : SchedCtx) (previous : Nat) :
    List (Nat × Nat) → Option SchedCtx
  | [] => some sc
  | (now, amount) :: tail =>
    if previous ≤ now then
      (consumeWcet sc now amount).bind (fun next => runWcetTrace next now tail)
    else none

/-- Total admitted WCET in the half-open interval [start, stop). -/
@[expose] def windowWcet (start stop : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (now, amount) :: tail =>
    (if start ≤ now ∧ now < stop then amount else 0) + windowWcet start stop tail

private theorem eligibleBudget_le_total (now : Nat) (rs : List Replenishment) :
    eligibleBudget now rs ≤ totalReplenishment rs := by
  induction rs with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    simp only [eligibleBudget, totalReplenishment]
    split <;> omega

private theorem eligibleBudget_coalesce_late (amt deadline atTime : Nat) (late : deadline < atTime) :
    (rs : List Replenishment) →
    eligibleBudget deadline (coalesceLastReplenishment amt atTime rs) ≤ eligibleBudget deadline rs
  | [] => by simp only [coalesceLastReplenishment, eligibleBudget, ite_eq_right (Nat.not_le.mpr late), Nat.add_zero, Nat.le_refl]
  | [r] => by
    have h : ¬ Nat.max r.eligibleAt atTime ≤ deadline :=
      fun le => Nat.not_le.mpr late (Nat.le_trans (Nat.le_max_right _ _) le)
    simp only [coalesceLastReplenishment, eligibleBudget, ite_eq_right h, Nat.add_zero, Nat.zero_le]
  | r :: s :: rs => by
    simp only [coalesceLastReplenishment, eligibleBudget]
    exact Nat.add_le_add_left (eligibleBudget_coalesce_late amt deadline atTime late (s :: rs)) _

private theorem eligibleBudget_replenish_late (sc : SchedCtx) (amt deadline atTime : Nat)
    (late : deadline < atTime) :
    eligibleBudget deadline (replenishSporadic sc amt atTime).refills ≤
      eligibleBudget deadline sc.refills := by
  have append (rs : List Replenishment) (n : Nat) :
      eligibleBudget deadline (rs ++ [⟨n, atTime⟩]) = eligibleBudget deadline rs := by
    induction rs with
    | nil => simp [eligibleBudget, Nat.not_le.mpr late]
    | cons r rs ih => simp only [List.cons_append, eligibleBudget, ih]
  unfold replenishSporadic
  dsimp only
  split
  · exact Nat.le_refl _
  · split
    · exact Nat.le_of_eq (append _ _)
    · exact eligibleBudget_coalesce_late _ _ _ late _

/-- Every unit consumed by the deadline disappears from the budget available
by that deadline. Even a later drain can only decrease that budget. -/
private theorem eligibleBudget_drain_charge (now deadline : Nat)
    (rs : List Replenishment) (need : Nat) (enough : need ≤ eligibleBudget now rs) :
    eligibleBudget deadline (drainEligible now need rs) +
      (if now ≤ deadline then need else 0) ≤ eligibleBudget deadline rs := by
  induction rs generalizing need with
  | nil =>
    simp only [eligibleBudget, Nat.le_zero] at enough
    subst need
    simp [drainEligible]
  | cons r rs ih =>
    cases need with
    | zero => simp [drainEligible]
    | succ n =>
      simp only [drainEligible, eligibleBudget]
      by_cases h : r.eligibleAt ≤ now
      · simp only [eligibleBudget, ite_eq_left h] at enough
        rw [ite_eq_left h]
        split
        · simp only [eligibleBudget]
          by_cases h₁ : now ≤ deadline <;> by_cases h₂ : r.eligibleAt ≤ deadline <;>
            simp only [h₁, h₂, ↓reduceIte] <;> omega
        · have smaller := ih (n + 1 - r.amount) (by omega)
          by_cases h₁ : now ≤ deadline <;> by_cases h₂ : r.eligibleAt ≤ deadline <;>
            simp only [h₁, h₂, ↓reduceIte] at smaller ⊢ <;> omega
      · simp only [eligibleBudget, ite_eq_right h, Nat.zero_add] at enough
        rw [ite_eq_right h, eligibleBudget, Nat.add_assoc]
        exact Nat.add_le_add_left (ih _ enough) _

/-- Before the window opens use the full budget. From then on count only
refills eligible strictly before the end, since all new refills mature too late. -/
private def remainingInWindow (start previous : Nat) (sc : SchedCtx) : Nat :=
  if previous < start then sc.budgetB else eligibleBudget (start + sc.periodT - 1) sc.refills

private theorem remainingInWindow_le (start previous : Nat) (sc : SchedCtx)
    (wf : SchedCtxWellFormed sc) : remainingInWindow start previous sc ≤ sc.budgetB := by
  unfold remainingInWindow
  split
  · exact Nat.le_refl _
  · exact Nat.le_trans (eligibleBudget_le_total _ _) wf.2.2.2

private theorem remainingInWindow_step (start previous now amount : Nat) (sc next : SchedCtx)
    (wf : SchedCtxWellFormed sc) (mono : previous ≤ now)
    (step : consumeWcet sc now amount = some next) :
    (if start ≤ now ∧ now < start + sc.periodT then amount else 0) +
      remainingInWindow start now next ≤ remainingInWindow start previous sc := by
  obtain ⟨hB, hT, _⟩ := consumeWcet_preserves_parameters step
  by_cases before : now < start
  · simp only [remainingInWindow, ite_eq_left before, ite_eq_left (Nat.lt_of_le_of_lt mono before),
      ite_eq_right (show ¬ (start ≤ now ∧ now < start + sc.periodT) from fun h => (Nat.not_le.mpr before) h.1),
      hB, Nat.zero_add, Nat.le_refl]
  have hPer := wf.2.1
  have hRem : eligibleBudget (start + sc.periodT - 1) sc.refills ≤
      remainingInWindow start previous sc := by
    unfold remainingInWindow
    split
    · exact Nat.le_trans (eligibleBudget_le_total _ _) wf.2.2.2
    · exact Nat.le_refl _
  unfold remainingInWindow
  rw [ite_eq_right before, hT]
  apply Nat.le_trans _ hRem
  unfold consumeWcet at step
  split at step
  · rename_i enough
    injection step with e
    subst next
    have late := eligibleBudget_replenish_late
      { sc with refills := drainEligible now amount sc.refills } amount
      (start + sc.periodT - 1) (now + sc.periodT) (by omega)
    have charge := eligibleBudget_drain_charge now (start + sc.periodT - 1) sc.refills amount enough
    dsimp only at late
    by_cases h₁ : now ≤ start + sc.periodT - 1 <;>
      simp only [h₁, ↓reduceIte] at charge <;> split <;> omega
  · cases step

/-- In every successful, time-monotone execution, **each** sliding period
[start, start + periodT) costs at most the initial server budget. This includes
arbitrary prefixes before the interval and traces with multiple requests per tick. -/
theorem consumeWcet_slidingWindow (sc finalSc : SchedCtx) (start previous : Nat)
    (requests : List (Nat × Nat)) (wf : SchedCtxWellFormed sc)
    (run : runWcetTrace sc previous requests = some finalSc) :
    windowWcet start (start + sc.periodT) requests ≤ sc.budgetB := by
  apply Nat.le_trans _ (remainingInWindow_le start previous sc wf)
  induction requests generalizing sc previous with
  | nil => exact Nat.zero_le _
  | cons req rest ih =>
    obtain ⟨now, amount⟩ := req
    rw [runWcetTrace] at run
    split at run
    · rename_i mono
      cases step : consumeWcet sc now amount with
      | none => rw [step] at run; cases run
      | some next =>
        rw [step] at run
        have nextWf := (consumeWcet_total_Replenished_le_budgetB sc next now amount wf step).2.2
        have tail := ih next now nextWf run
        rw [(consumeWcet_preserves_parameters step).2.1] at tail
        rw [windowWcet]
        exact Nat.le_trans (Nat.add_le_add_left tail _)
          (remainingInWindow_step start previous now amount sc next wf mono step)
    · cases run

theorem consumeWcet_slidingWindow_regression :
    let sc : SchedCtx := ⟨5, 10, 2, [⟨5, 0⟩], 0⟩
    runWcetTrace sc 0 [(1, 4), (2, 1), (10, 1)] = none ∧
    runWcetTrace sc 0 [(1, 4), (2, 1), (11, 4)] = some ⟨5, 10, 2, [⟨1, 12⟩, ⟨4, 21⟩], 0⟩ ∧
    runWcetTrace sc 0 [(1, 4), (0, 1)] = none :=
  ⟨rfl, rfl, rfl⟩

/-- Upstream priority/band boost propagating caller demand across `SoonSlot` wait edges. -/
@[expose] def boostBand (serverSc callerSc : SchedCtx) : SchedCtx :=
  { serverSc with band := Nat.max serverSc.band callerSc.band }

theorem boostBand_monotone (serverSc callerSc : SchedCtx) :
    serverSc.band ≤ (boostBand serverSc callerSc).band ∧
    callerSc.band ≤ (boostBand serverSc callerSc).band :=
  ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩

/-- A successful charge removes at least the charged cycles from the budget
eligible now. Coalescing into a full queue can postpone additional cycles. -/
theorem consumeWcet_debits_eligible {sc next : SchedCtx} {now amount : Nat}
    (wf : SchedCtxWellFormed sc) (step : consumeWcet sc now amount = some next) :
    next.headRefill now + amount ≤ sc.headRefill now := by
  unfold consumeWcet at step
  split at step
  · rename_i enough
    cases step
    have late := eligibleBudget_replenish_late
      { sc with refills := drainEligible now amount sc.refills } amount now
      (now + sc.periodT) (Nat.lt_add_of_pos_right wf.2.1)
    have charge := eligibleBudget_drain_charge now now sc.refills amount enough
    rw [ite_eq_left (Nat.le_refl now)] at charge
    exact Nat.le_trans (Nat.add_le_add_right late amount) charge
  · cases step

end Aurora.OS
end
