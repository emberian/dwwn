module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Rewrite.CutUses
public import Aurora.Rewrite.CutFront
public import Aurora.Rewrite.CutInsert
public import Aurora.Rewrite.CutPrice

/-!
# Backend price optimality over all feasible masks

Follow an arbitrary competing mask through the actual bounded search. At
each step a surviving state has at most its cell count, raw peak and live
degrees. Optional cuts on degrees zero and one can be skipped. An output
cut, even on a constant, must be taken by both plans.
-/

public section
namespace Aurora.Rewrite.CutDp
open Aurora.Prelude Aurora.Core Aurora.Meta.Stage Aurora.Proof.FoldCore Aurora.Rewrite.CutAssign

variable {R : Type}

private theorem max_le_max' {a b c d : Nat} (h : a ≤ b) (k : c ≤ d) :
    Nat.max a c ≤ Nat.max b d :=
  Nat.max_le.mpr ⟨Nat.le_trans h (Nat.le_max_left _ _), Nat.le_trans k (Nat.le_max_right _ _)⟩

private theorem raw_le (dag : PolDag R) (idx : Nat) (nd : PolNode R)
    (atNode : (dag.nodes.drop idx).head? = some nd) (scope : opWellScopedAt idx nd.op = true)
    (e : DpEntry) (st : SweepState)
    (prior : ∀ i, i < idx → idx ≤ (computeLastUse dag).getD i 0 →
      lookupFrontierDeg dag.nodes.toArray e.frontier i ≤ st.outDegs.getD i 0) :
    rawDegFromFrontier dag.nodes.toArray e.frontier nd.op ≤ rawDegOfOp st.outDegs nd.op := by
  have get (i : Nat) (lt : i < idx) (used : readsWire nd.op i) :=
    prior i lt (lastUse_covers dag idx i nd atNode used lt)
  clear prior
  cases nd with
  | mk op pol =>
    dsimp only at *
    cases op <;> simp only [opWellScopedAt, decide_eq_true_eq, readsWire, rawDegFromFrontier,
      rawDegOfOp, rawDegWith] at scope get ⊢
    · exact Nat.le_refl _
    · exact Nat.le_refl _
    · exact max_le_max' (get _ scope.1 (.inl rfl)) (get _ scope.2 (.inr rfl))
    · exact max_le_max' (get _ scope.1 (.inl rfl)) (get _ scope.2 (.inr rfl))
    · exact get _ scope rfl
    · exact Nat.add_le_add (get _ scope.1 (.inl rfl)) (get _ scope.2 (.inr rfl))
    · exact Nat.add_le_add_left (max_le_max' (get _ scope.1 (.inl rfl))
        (get _ scope.2 (.inr rfl))) 1

private theorem skip_base (dag : PolDag R) (idx : Nat) (nd : PolNode R)
    (atNode : (dag.nodes.drop idx).head? = some nd) (st : SweepState) (b : Bool)
    (h : isCompoundOp nd.op = false) :
    baseWireDeg dag.nodes.toArray idx ≤ (if b then 1 else rawDegOfOp st.outDegs nd.op) := by
  rw [baseWireDeg, lookup_agrees, listGetD_drop, atNode, Option.getD_some]
  cases nd with
  | mk op pol =>
    cases op <;> cases b <;> first | contradiction | exact Nat.le_refl _ | exact Nat.zero_le _

private theorem take_cut (force b : Bool) (d d' cap : Nat) (le : d ≤ d')
    (req : force = true → b = true) (valid : cutGateDegree b d' ≤ cap) :
    ∃ c : Bool,
      (if force then c = true else c = false ∨ 1 < d) ∧
      cutGateDegree force d ≤ cap ∧
      (c = true → b = true) ∧ (if c then 1 else d) ≤ (if b then 1 else d') := by
  cases force with
  | true =>
    obtain rfl := req rfl
    exact ⟨true, rfl, Nat.le_trans (max_le_max' (Nat.le_refl 1) le) valid,
      id, Nat.le_refl 1⟩
  | false =>
    have ok := Nat.le_trans le ((cutGateDegree_bounds _ _ _).mp valid).1
    cases b with
    | false => exact ⟨false, Or.inl rfl, ok, id, le⟩
    | true =>
      rcases Nat.lt_or_ge 1 d with gt|small
      · exact ⟨true, Or.inr gt, ok, id, Nat.le_refl 1⟩
      · exact ⟨false, Or.inl rfl, ok, fun _ => rfl, small⟩

private theorem step_cover (dag : PolDag R) (idx cap : Nat) (nd : PolNode R)
    (atNode : (dag.nodes.drop idx).head? = some nd) (scope : opWellScopedAt idx nd.op = true)
    (force b : Bool) (req : force = true → b = true)
    (st : SweepState) (sz : st.outDegs.size = idx)
    (valid : cutGateDegree b (rawDegOfOp st.outDegs nd.op) ≤ cap)
    (table : List DpEntry) (e : DpEntry) (he : e ∈ table)
    (cells : e.cells ≤ st.committedCells) (peak : e.maxRaw ≤ st.maxRawDeg)
    (bound : ∀ p ∈ e.frontier, p.1 < idx)
    (prior : ∀ i, i < idx → idx ≤ (computeLastUse dag).getD i 0 →
      lookupFrontierDeg dag.nodes.toArray e.frontier i ≤ st.outDegs.getD i 0) :
    let raw := rawDegOfOp st.outDegs nd.op
    let newTable := table.foldl (dpStep dag.nodes.toArray (computeLastUse dag) idx cap nd force) []
    ∃ r ∈ newTable,
      r.cells ≤ (if b then st.committedCells + 1 else st.committedCells) ∧
      r.maxRaw ≤ Nat.max st.maxRawDeg raw ∧
      (∀ p ∈ r.frontier, p.1 < idx+1) ∧
      (∀ i, i < idx+1 → idx+1 ≤ (computeLastUse dag).getD i 0 →
        lookupFrontierDeg dag.nodes.toArray r.frontier i ≤
        (st.outDegs.push (if b then 1 else raw)).getD i 0) := by
  have le := raw_le dag idx nd atNode scope e st prior
  obtain ⟨cut, choice, ok, cost, out⟩ := take_cut force b _ _ cap le req valid
  obtain ⟨r, hr, hf, hp, hc⟩ :=
    dp_step_keeps dag.nodes.toArray (computeLastUse dag) idx cap nd force table e he cut choice ok
  refine ⟨r, hr, Nat.le_trans hc ?_, ?_, ?_⟩
  · simp only [extendEntry]
    cases cut <;> cases b
    · exact cells
    · exact Nat.le_trans cells (Nat.le_succ _)
    · contradiction
    · exact Nat.succ_le_succ cells
  · rw [hp]
    exact max_le_max' peak le
  · rw [hf]
    exact frontier_extend dag.nodes.toArray (computeLastUse dag) idx e.frontier st.outDegs
      nd force _ _ sz bound prior out
      (fun h _ => skip_base dag idx nd atNode st b h)

private theorem covered_at (force : Bool) (dag : PolDag R) (mask : List Bool)
    (outputs : outputsCovered force dag.outputs mask = true)
    (idx : Nat) (nd : PolNode R) (atNode : (dag.nodes.drop idx).head? = some nd)
    (b : Bool) (bit : (mask.drop idx).head? = some b) :
    (force && (outputFlags dag.outputs dag.nodes.toArray.size).getD idx false) = true → b = true := by
  intro flag
  obtain ⟨hf, hi⟩ := Bool.and_eq_true_iff.mp flag
  have inRange : idx < dag.nodes.length := by
    apply Nat.lt_of_not_ge
    intro h
    rw [List.drop_eq_nil_of_le h] at atNode
    contradiction
  have mem : idx ∈ dag.outputs :=
    (outputAt_iff dag.outputs dag.nodes.toArray.size idx
      (by rw [List.size_toArray]; exact inRange)).mp hi
  simp only [outputsCovered, hf, ↓reduceIte, List.all_eq_true] at outputs
  have h := outputs idx mem
  rw [lookup_agrees, listGetD_drop, bit, Option.getD_some] at h
  exact h

private theorem cover_loop (dag : PolDag R) (mask : List Bool)
    (cap width : Nat) (force : Bool)
    (outputs : outputsCovered force dag.outputs mask = true)
    (finalTable : List DpEntry) (peakW : Nat)
    (idx : Nat) (ns : List (PolNode R)) (bs : List Bool)
    (hn : dag.nodes.drop idx = ns) (hb : mask.drop idx = bs)
    (scope : nodesWellScopedFrom idx ns = true)
    (st : SweepState) (sz : st.outDegs.size = idx)
    (ok : (sweepDagGo cap st ns bs).ok = true)
    (table : List DpEntry) (w : Nat)
    (result : dpLoop dag.nodes.toArray (computeLastUse dag) (outputFlags dag.outputs dag.nodes.toArray.size)
      cap width force idx table w ns = some (finalTable, peakW))
    (e : DpEntry) (he : e ∈ table) (cells : e.cells ≤ st.committedCells)
    (peak : e.maxRaw ≤ st.maxRawDeg) (bound : ∀ p ∈ e.frontier, p.1 < idx)
    (prior : ∀ i, i < idx → idx ≤ (computeLastUse dag).getD i 0 →
      lookupFrontierDeg dag.nodes.toArray e.frontier i ≤ st.outDegs.getD i 0) :
    ∃ r ∈ finalTable, r.cells ≤ (sweepDagGo cap st ns bs).committedCells ∧
      r.maxRaw ≤ (sweepDagGo cap st ns bs).maxRawDeg := by
  induction ns generalizing idx bs st table w e with
  | nil =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj result :
      (table, w) = (finalTable, peakW))
    cases bs with
    | nil => exact ⟨e, he, cells, peak⟩
    | cons => contradiction
  | cons nd ns ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      have hnd : (dag.nodes.drop idx).head? = some nd := by rw [hn]; rfl
      have bit : (mask.drop idx).head? = some b := by rw [hb]; rfl
      have req := covered_at force dag mask outputs idx nd hnd b bit
      obtain ⟨headScope, restScope⟩ := Bool.and_eq_true_iff.mp scope
      rw [sweepDagGo] at ok ⊢
      have valid := of_decide_eq_true
        (Bool.and_eq_true_iff.mp (sweep_step_ok cap _ ns bs ok)).2
      obtain ⟨r, hr, cost, maxRaw, bd, degrees⟩ :=
        step_cover dag idx cap nd hnd headScope _ b req st sz valid table e he cells peak bound prior
      rw [dpLoop] at result
      dsimp only at result
      split at result
      · exact ih (idx+1) bs (by rw [List.drop_add_one_eq_tail_drop, hn]; rfl)
          (by rw [List.drop_add_one_eq_tail_drop, hb]; rfl) restScope _
          (by dsimp only; rw [Array.size_push, sz]) ok _ _ result r hr cost maxRaw bd degrees
      · contradiction

/-- Every valid placement has a terminal representative that costs at most
as much. A successful search thus minimizes backend price over *all* masks
obeying the degree cap and output policy, independent of prior polarity. -/
theorem searchMinBackendCostCuts_optimal [DecidableEq R]
    (dag : PolDag R) (cap width : Nat) (force : Bool) (spec : ProofBackendSpec)
    (winner : List Bool) (peak : Nat)
    (found : (searchMinBackendCostCuts dag cap width force spec).summary? =
      some (winner, peak)) (other : List Bool)
    (valid : checkCutFeasible dag (applyCutMask dag other) ⟨other,cap⟩ = true)
    (outputs : outputsCovered force dag.outputs other = true) :
    dagBackendCost spec (applyCutMask dag winner) ≤ dagBackendCost spec (applyCutMask dag other) := by
  have scope : nodesWellScopedFrom 0 dag.nodes = true := by
    simp only [checkCutFeasible, PolDag.isWellScoped, Bool.and_eq_true] at valid
    exact valid.1.1.1.1.1
  obtain ⟨finalTable, result, low⟩ := searchMinBackendCostCuts_price width found
  obtain ⟨ok, cost⟩ := competitor_cost dag other cap spec valid
  let seed : DpEntry := ⟨[], 0, 0, []⟩
  obtain ⟨r, hr, cells, raw⟩ := cover_loop dag other cap width force outputs finalTable peak
    0 dag.nodes other rfl rfl scope initSweepState rfl ok [seed] 0 result seed (.head _)
    (Nat.zero_le _) (Nat.zero_le _) (by intro _ h; contradiction)
    (fun _ lt => absurd lt (Nat.not_lt_zero _))
  exact Nat.le_trans (low r hr) (cost r cells raw)

/-- The TensorZoda price of 73 is a lower bound for every admissible mask
on this graph, including the original one-cell candidate priced at 101. -/
theorem tensorTradeoff_optimal (other : List Bool)
    (valid : checkCutFeasible tensorTradeoff (applyCutMask tensorTradeoff other) ⟨other,8⟩ = true)
    (out : outputsCovered true tensorTradeoff.outputs other = true) :
    73 ≤ dagBackendCost tensorSpec (applyCutMask tensorTradeoff other) := by
  rw [← choose_tensor_price.2.1]
  exact searchMinBackendCostCuts_optimal tensorTradeoff 8 6 true tensorSpec _
    _ choose_tensor_price.2.2 other valid out

theorem tensorTradeoff_feasible :
    checkCutFeasible tensorTradeoff
      (applyCutMask tensorTradeoff [false,false,false,false,true])
      ⟨[false,false,false,false,true],8⟩ = true ∧
    outputsCovered true tensorTradeoff.outputs [false,false,false,false,true] = true ∧
    73 ≤ dagBackendCost tensorSpec
      (applyCutMask tensorTradeoff [false,false,false,false,true]) :=
  ⟨by decide, by decide, tensorTradeoff_optimal _ (by decide) (by decide)⟩

end Aurora.Rewrite.CutDp
end
