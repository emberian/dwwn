module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Rewrite.CutSearch

/-!
# Pricing the competitor in a cut search

A change of polarity leaves both the gate order and the length alone.
The checked sweep therefore computes the same price as the backend for
the materialized graph. Both cells and peak degree are monotone for every
backend, including arbitrary lattice rank and hiding mode.
-/

public section
namespace Aurora.Rewrite.CutDp

open Aurora.Core.Syntax Aurora.Core.CostModel Aurora.Proof.MBP Aurora.Proof.FoldCore
open Aurora.Rewrite Aurora.Rewrite.CutAssign

theorem sweep_step_ok {R : Type} (cap : Nat) (st : SweepState)
    (ns : List (PolNode R)) (bs : List Bool)
    (h : (sweepDagGo cap st ns bs).ok = true) : st.ok = true := by
  cases e : st.ok with
  | true => rfl
  | false =>
    rw [sweepDagGo_ok_false_sticky cap ns bs st e] at h
    contradiction

private theorem sweep_recolor {R : Type} (cap : Nat) (st : SweepState)
    (ns : List (PolNode R)) (mask : List Bool) :
    sweepDagGo cap st (applyCutMaskNodes ns mask) mask = sweepDagGo cap st ns mask := by
  induction ns generalizing st mask with
  | nil => rfl
  | cons nd ns ih =>
    cases mask with
    | nil => rfl
    | cons b bs =>
      rw [applyCutMaskNodes, sweepDagGo, sweepDagGo]
      exact ih _ _

private theorem recolor_shape {R : Type} (ns : List (PolNode R)) (mask : List Bool)
    (len : mask.length = ns.length) (idx : Nat) :
    nodesWellScopedFrom idx (applyCutMaskNodes ns mask) = nodesWellScopedFrom idx ns ∧
    (applyCutMaskNodes ns mask).length = ns.length ∧
    (applyCutMaskNodes ns mask).map (fun nd => nd.pol == .pos) = mask := by
  induction ns generalizing mask idx with
  | nil =>
    cases mask with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons => contradiction
  | cons nd ns ih =>
    cases mask with
    | nil => contradiction
    | cons b mask =>
      obtain ⟨sc,sz,pol⟩ := ih mask (Nat.succ.inj len) (idx + 1)
      rw [applyCutMaskNodes, nodesWellScopedFrom, nodesWellScopedFrom, sc,
        List.length_cons, sz, List.map_cons, pol]
      cases b <;> exact ⟨rfl,rfl,rfl⟩

/-- The direct sweep on the source suffices to establish the full
independent feasibility check on the recoloured graph. -/
theorem feasible_of_sweep {R : Type} [DecidableEq R] (dag : PolDag R)
    (mask : List Bool) (cap : Nat) (scope : dag.isWellScoped = true)
    (len : mask.length = dag.nodes.length)
    (ok : (sweepDagGo cap initSweepState dag.nodes mask).ok = true) :
    checkCutFeasible dag (applyCutMask dag mask) ⟨mask,cap⟩ = true := by
  obtain ⟨sc,sz,pol⟩ := recolor_shape dag.nodes mask len 0
  have scope' : (applyCutMask dag mask).isWellScoped = true := by
    simp only [PolDag.isWellScoped, applyCutMask, sc, sz]
    exact scope
  rw [checkCutFeasible, scope, scope', erasePol_applyCutMask]
  simp only [beq_self_eq_true, Bool.true_and, matchesDagPols, polMaskOfDag, sweepDagChecked, applyCutMask, pol,
    sweep_recolor, ok]

theorem competitor_metrics {R : Type} [DecidableEq R]
    (dag : PolDag R) (mask : List Bool) (cap : Nat)
    (h : checkCutFeasible dag (applyCutMask dag mask) ⟨mask,cap⟩ = true) :
    let st := sweepDagGo cap initSweepState dag.nodes mask
    st.ok = true ∧
    dagCircuitMetrics (applyCutMask dag mask) = dagMetricsOfSweep st ∧
    dagWcet (applyCutMask dag mask) = dagWcet dag := by
  obtain ⟨pre, ok⟩ := Bool.and_eq_true_iff.mp h
  have same : mask = polMaskOfDag (applyCutMask dag mask) :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp pre).2
  have steps : sweepDagGo cap initSweepState (applyCutMask dag mask).nodes mask =
      sweepDagGo cap initSweepState dag.nodes mask := sweep_recolor _ _ _ _
  obtain ⟨_, _, raw, cells⟩ := sweepDagGo_ok_bounds cap (applyCutMask dag mask).nodes mask
    initSweepState (Nat.zero_le _) ok
  dsimp only
  rw [← steps]
  refine ⟨ok, ?_, ?_⟩
  · unfold dagCircuitMetrics dagMetricsOfSweep
    rw [← same, raw, cells]
  · have ops := congrArg (fun d => d.1.length) (erasePol_applyCutMask dag mask)
    simpa only [dagWcet, erasePol, List.length_map] using ops

private theorem monotone_price (spec : ProofBackendSpec) (n : Nat)
    (s t : SweepState) (cells : s.committedCells ≤ t.committedCells)
    (raw : s.maxRawDeg ≤ t.maxRawDeg) :
    priceMetricsForBackend spec (dagMetricsOfSweep s) n ≤
      priceMetricsForBackend spec (dagMetricsOfSweep t) n := by
  have deg : Nat.max 1 s.maxRawDeg ≤ Nat.max 1 t.maxRawDeg :=
    Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans raw (Nat.le_max_right _ _)⟩
  have weighted (k d : Nat) :
      n + s.committedCells * k + Nat.max 1 s.maxRawDeg * d ≤
      n + t.committedCells * k + Nat.max 1 t.maxRawDeg * d :=
    Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right k cells) n)
      (Nat.mul_le_mul_right d deg)
  cases hf : spec.family with
  | clearWitness => simp only [priceMetricsForBackend, hf, dagMetricsOfSweep, Nat.le_refl]
  | voleInTheHead =>
    simp only [priceMetricsForBackend, hf, dagMetricsOfSweep, Nat.zero_mul, Nat.add_zero]
    exact weighted _ _
  | hashCodewordBcs v =>
    cases v <;> simp only [priceMetricsForBackend, hf, dagMetricsOfSweep, Nat.zero_mul, Nat.add_zero]
      <;> exact weighted _ _
  | latticeAjtaiFold v mode =>
    cases v <;> simp only [priceMetricsForBackend, hf, dagMetricsOfSweep, Nat.zero_mul, Nat.add_zero]
      <;> exact Nat.add_le_add_right (weighted _ _) _

/-- An entry requiring no more cells and no larger raw degree costs at
most the checked competitor, regardless of the input polarities. -/
theorem competitor_cost {R : Type} [DecidableEq R] (dag : PolDag R)
    (mask : List Bool) (cap : Nat) (spec : ProofBackendSpec)
    (h : checkCutFeasible dag (applyCutMask dag mask) ⟨mask,cap⟩ = true) :
    let st := sweepDagGo cap initSweepState dag.nodes mask
    st.ok = true ∧ ∀ e : DpEntry, e.cells ≤ st.committedCells →
      e.maxRaw ≤ st.maxRawDeg → e.price dag spec ≤ dagBackendCost spec (applyCutMask dag mask) := by
  obtain ⟨ok, metrics, wcet⟩ := competitor_metrics dag mask cap h
  refine ⟨ok, ?_⟩
  intro e cells raw
  rw [dagBackendCost, metrics, wcet]
  exact monotone_price spec (dagWcet dag)
    {initSweepState with committedCells := e.cells, maxRawDeg := e.maxRaw} _ cells raw

end Aurora.Rewrite.CutDp
end
