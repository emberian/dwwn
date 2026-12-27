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
# Completeness and backend price optimality over all feasible masks

Follow an arbitrary competing mask through the actual bounded search. At
each step a surviving state has at most its cell count, raw peak and live
degrees. Optional cuts on degrees zero and one can be skipped. An output
cut, even on a constant, must be taken by both plans.

For a schedule within the width limit the loop terminates with a table.
Forward coverage makes that table nonempty for every feasible instance.
Reverse provenance then establishes replay for whichever entry wins.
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
    let newTable := dpLayer dag.nodes.toArray (computeLastUse dag) idx cap nd force table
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

/-! ## A schedule bound independent of the search

Only the live indices determine width. Run the same last-use filter once
with zeroes in all degree slots, without making or pricing any choices. -/

@[expose] def frontierWidthFrom (lastUse : Array Nat) (isOutput : Array Bool)
    (commitOutputs : Bool) (idx : Nat) (front : List (Nat × Nat)) :
    List (PolNode R) → Nat
  | [] => 0
  | nd :: ns =>
    let force := commitOutputs && isOutput.getD idx false
    let next := nextFront lastUse idx front nd.op force 0
    Nat.max next.length (frontierWidthFrom lastUse isOutput commitOutputs (idx+1) next ns)

@[expose] def frontierWidth (dag : PolDag R) (force : Bool) : Nat :=
  frontierWidthFrom (computeLastUse dag) (outputFlags dag.outputs dag.nodes.toArray.size)
    force 0 [] dag.nodes

private theorem same_wires (lastUse : Array Nat) (idx : Nat) (op : PolNodeOp R) (force : Bool)
    (f g : List (Nat × Nat)) (same : f.map Prod.fst = g.map Prod.fst) (d : Nat) :
    (nextFront lastUse idx f op force d).map Prod.fst =
      (nextFront lastUse idx g op force 0).map Prod.fst := by
  have filtered (xs : List (Nat × Nat)) :
      (xs.filter (fun p => decide (idx < lastUse.getD p.1 0))).map Prod.fst =
        (xs.map Prod.fst).filter (fun i => decide (idx < lastUse.getD i 0)) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.filter_cons, apply_ite (List.map Prod.fst), ih]
  unfold nextFront
  dsimp only
  split <;> simp only [List.map_append, filtered, same, List.map_cons, List.map_nil]

private theorem fold_width (t : List DpEntry) (width w : Nat) (hw : w ≤ width)
    (fits : ∀ e ∈ t, e.frontier.length ≤ width) :
    t.foldl (fun mx e => Nat.max mx e.frontier.length) w ≤ width := by
  induction t generalizing w with
  | nil => exact hw
  | cons e t ih =>
    exact ih _ (Nat.max_le.mpr ⟨hw, fits e (.head _)⟩) (fun a ha => fits a (.tail _ ha))

private theorem run_bounded (nodes : Array (PolNode R)) (lastUse : Array Nat)
    (flags : Array Bool) (cap width : Nat) (force : Bool) (idx : Nat)
    (table : List DpEntry) (w : Nat) (ns : List (PolNode R))
    (front : List (Nat × Nat)) (hw : w ≤ width)
    (shape : ∀ e ∈ table, e.frontier.map Prod.fst = front.map Prod.fst)
    (fits : frontierWidthFrom lastUse flags force idx front ns ≤ width) :
    ∃ t p, dpLoop nodes lastUse flags cap width force idx table w ns = some (t,p) ∧ p ≤ width := by
  induction ns generalizing idx table w front with
  | nil => exact ⟨table,w,rfl,hw⟩
  | cons nd ns ih =>
    let req := force && flags.getD idx false
    let next := nextFront lastUse idx front nd.op req 0
    let layer := dpLayer nodes lastUse idx cap nd req table
    rw [frontierWidthFrom] at fits
    obtain ⟨here,later⟩ := Nat.max_le.mp fits
    have keys (e : DpEntry) (he : e ∈ layer) :
        e.frontier.map Prod.fst = next.map Prod.fst := by
      obtain ⟨a,ha,b,hb,_⟩ := dp_step_origin nodes lastUse idx cap nd req table e he
      rw [hb]
      exact same_wires lastUse idx nd.op req _ front (shape a ha) _
    have small := fold_width layer width w hw (fun e he => by
      rw [← List.length_map (f := Prod.fst), keys e he, List.length_map]
      exact here)
    rw [dpLoop]
    dsimp only
    rw [ite_eq_left small]
    exact ih _ layer _ next small keys later

/-! ## Exact reconstruction of retained prefixes

Coverage bounds an arbitrary competitor from below. For replay we need
the other direction: every retained history must reproduce its exact
state, including its price and the mandatory outputs already passed. -/

private def Replays (dag : PolDag R) (cap : Nat) (force : Bool)
    (pre : List (PolNode R)) (e : DpEntry) : Prop :=
  let mask := e.maskRev.reverse
  ∃ st, sweepDagGo cap initSweepState pre mask = st ∧
    mask.length = pre.length ∧ st.ok = true ∧ st.outDegs.size = pre.length ∧
    e.cells = st.committedCells ∧ e.maxRaw = st.maxRawDeg ∧
    (force = true → ∀ i ∈ dag.outputs, i < pre.length → mask[i]? = some true) ∧
    (∀ p ∈ e.frontier, p.1 < pre.length) ∧
    (∀ i, i < pre.length → pre.length ≤ (computeLastUse dag).getD i 0 →
      lookupFrontierDeg dag.nodes.toArray e.frontier i = st.outDegs.getD i 0)

private theorem sweep_snoc (cap : Nat) (st : SweepState) (ns : List (PolNode R))
    (bs : List Bool) (len : bs.length = ns.length) (nd : PolNode R) (b : Bool) :
    sweepDagGo cap st (ns ++ [nd]) (bs ++ [b]) =
      sweepDagGo cap (sweepDagGo cap st ns bs) [nd] [b] := by
  induction ns generalizing st bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons => contradiction
  | cons x xs ih =>
    cases bs with
    | nil => contradiction
    | cons y ys =>
      rw [List.cons_append, List.cons_append]
      simp only [sweepDagGo]
      exact ih _ _ (Nat.succ.inj len)

private theorem raw_exact (dag : PolDag R) (idx : Nat) (nd : PolNode R)
    (atNode : (dag.nodes.drop idx).head? = some nd) (scope : opWellScopedAt idx nd.op = true)
    (e : DpEntry) (st : SweepState)
    (prior : ∀ i, i < idx → idx ≤ (computeLastUse dag).getD i 0 →
      lookupFrontierDeg dag.nodes.toArray e.frontier i = st.outDegs.getD i 0) :
    rawDegFromFrontier dag.nodes.toArray e.frontier nd.op = rawDegOfOp st.outDegs nd.op := by
  have get (i : Nat) (lt : i < idx) (used : readsWire nd.op i) :=
    prior i lt (lastUse_covers dag idx i nd atNode used lt)
  obtain ⟨op,pol⟩ := nd
  cases op <;> simp only [opWellScopedAt, decide_eq_true_eq, readsWire, rawDegFromFrontier,
    rawDegOfOp, rawDegWith] at scope get ⊢
  · rw [get _ scope.1 (.inl rfl), get _ scope.2 (.inr rfl)]
  · rw [get _ scope.1 (.inl rfl), get _ scope.2 (.inr rfl)]
  · exact get _ scope rfl
  · rw [get _ scope.1 (.inl rfl), get _ scope.2 (.inr rfl)]
  · rw [get _ scope.1 (.inl rfl), get _ scope.2 (.inr rfl)]

private theorem base_exact (dag : PolDag R) (idx : Nat) (nd : PolNode R)
    (atNode : (dag.nodes.drop idx).head? = some nd) (st : SweepState) (b force : Bool)
    (choice : b = true → force = true ∨ 1 < rawDegOfOp st.outDegs nd.op)
    (base : isCompoundOp nd.op = false) (optional : force = false) :
    baseWireDeg dag.nodes.toArray idx = (if b then 1 else rawDegOfOp st.outDegs nd.op) := by
  subst force
  rw [baseWireDeg, lookup_agrees, listGetD_drop, atNode, Option.getD_some]
  obtain ⟨op,pol⟩ := nd
  cases op <;> cases b <;> first | contradiction | rfl |
    exact False.elim (Nat.not_lt_zero _ ((choice rfl).resolve_left (by decide)))

private theorem next_replays (dag : PolDag R) (cap : Nat) (force : Bool)
    (pre : List (PolNode R)) (nd : PolNode R)
    (atNode : (dag.nodes.drop pre.length).head? = some nd)
    (scope : opWellScopedAt pre.length nd.op = true)
    (table : List DpEntry) (prior : ∀ e ∈ table, Replays dag cap force pre e)
    (r : DpEntry) (hr : r ∈ dpLayer dag.nodes.toArray (computeLastUse dag) pre.length cap nd
      (force && (outputFlags dag.outputs dag.nodes.toArray.size).getD pre.length false) table) :
    Replays dag cap force (pre ++ [nd]) r := by
  let req := force && (outputFlags dag.outputs dag.nodes.toArray.size).getD pre.length false
  obtain ⟨e,he,b,entry,forced,choice,under⟩ :=
    dp_step_origin _ _ _ _ _ req table r hr
  obtain ⟨st,run,len,ok,sz,cells,peak,cuts,bound,live⟩ := prior e he
  have same := raw_exact dag pre.length nd atNode scope e st live
  rw [same] at entry choice under
  subst r
  let new := sweepDagGo cap st [nd] [b]
  refine ⟨new, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [extendEntry, List.reverse_cons, sweep_snoc cap _ _ _ len, run, new]
  · simp only [extendEntry, List.reverse_cons, List.length_append, len, List.length_cons, List.length_nil]
  · change (st.ok && decide (cutGateDegree b (rawDegOfOp st.outDegs nd.op) ≤ cap)) = true
    exact Bool.and_eq_true_iff.mpr ⟨ok, decide_eq_true under⟩
  · simp only [new, sweepDagGo, Array.size_push, sz, List.length_append, List.length_cons,
      List.length_nil]
  · simp only [new, sweepDagGo, extendEntry, cells]
  · simp only [new, sweepDagGo, extendEntry, peak]
  · intro hf i hi lt
    simp only [List.length_append, List.length_cons, List.length_nil] at lt
    simp only [extendEntry, List.reverse_cons]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with before | rfl
    · rw [List.getElem?_append_left (len.symm ▸ before : i < e.maskRev.reverse.length)]
      exact cuts hf i hi before
    · have inside : pre.length < dag.nodes.toArray.size := by
        rw [List.size_toArray]
        apply Nat.lt_of_not_ge
        intro h
        rw [List.drop_eq_nil_of_le h] at atNode
        contradiction
      have bit := forced (Bool.and_eq_true_iff.mpr ⟨hf, (outputAt_iff _ _ _ inside).mpr hi⟩)
      rw [List.getElem?_append_right (Nat.le_of_eq len), len, Nat.sub_self, bit]
      rfl
  · simp only [List.length_append, List.length_cons, List.length_nil]
    exact frontier_extend_rel Eq dag.nodes.toArray (computeLastUse dag) pre.length
      e.frontier st.outDegs nd req _ _ sz bound live rfl
      (base_exact dag pre.length nd atNode st b req choice)

private theorem loop_replays (dag : PolDag R) (cap width : Nat) (force : Bool)
    (ns : List (PolNode R)) (pre : List (PolNode R)) (split : dag.nodes = pre ++ ns)
    (scope : nodesWellScopedFrom pre.length ns = true) (table : List DpEntry)
    (prior : ∀ e ∈ table, Replays dag cap force pre e) (w : Nat)
    (t : List DpEntry) (p : Nat)
    (run : dpLoop dag.nodes.toArray (computeLastUse dag) (outputFlags dag.outputs dag.nodes.toArray.size)
      cap width force pre.length table w ns = some (t,p)) :
    ∀ e ∈ t, Replays dag cap force dag.nodes e := by
  induction ns generalizing pre table w with
  | nil =>
    rw [List.append_nil] at split
    rw [dpLoop] at run
    cases run
    rw [split]
    exact prior
  | cons nd ns ih =>
    have here : (dag.nodes.drop pre.length).head? = some nd := by
      rw [split, List.drop_left]
      rfl
    obtain ⟨sc,tail⟩ := Bool.and_eq_true_iff.mp scope
    rw [dpLoop] at run
    dsimp only at run
    split at run
    · apply ih (pre ++ [nd]) (by rw [split, List.append_assoc]; rfl) _
        _ (next_replays dag cap force pre nd here sc table prior)
      · simpa only [List.length_append, List.length_cons, List.length_nil] using run
      · simpa only [List.length_append, List.length_cons, List.length_nil] using tail
    · contradiction

private theorem best_exists (dag : PolDag R) (spec : ProofBackendSpec) (table : List DpEntry)
    (e : DpEntry) (he : e ∈ table) :
    ∃ best ∈ table, bestDpEntry dag spec table = some best := by
  cases table with
  | nil => contradiction
  | cons a rest =>
    refine ⟨rest.foldl (cheaperEntry dag spec) a, ?_, rfl⟩
    clear he
    induction rest generalizing a with
    | nil => exact .head _
    | cons b rest ih =>
      rw [List.foldl_cons]
      rcases List.mem_cons.mp (ih (cheaperEntry dag spec a b)) with h | tail
      · rw [h]
        unfold cheaperEntry
        dsimp only
        split
        · exact .tail _ (.head _)
        · exact .head _
      · exact .tail _ (.tail _ tail)

private theorem output_lt (n : Nat) (os : List Nat) (scope : outputsInBounds n os = true)
    (i : Nat) (hi : i ∈ os) : i < n := by
  induction os with
  | nil => contradiction
  | cons o os ih =>
    obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp scope
    rcases List.mem_cons.mp hi with rfl | mem
    · exact of_decide_eq_true h
    · exact ih t mem

/-- A terminal member reached from the actual singleton seed has a
checked history. No invariant or partial table is supplied by the caller. -/
private theorem terminal_replays (dag : PolDag R) (cap width : Nat) (force : Bool)
    (scope : nodesWellScopedFrom 0 dag.nodes = true)
    (t : List DpEntry) (p : Nat) (run : terminalFrontier dag cap width force = some (t,p))
    (e : DpEntry) (member : e ∈ t) : Replays dag cap force dag.nodes e := by
  let seed : DpEntry := ⟨[],0,0,[]⟩
  have start : ∀ e ∈ [seed], Replays dag cap force [] e := by
    intro e he
    rw [List.mem_singleton.mp he]
    exact ⟨initSweepState,rfl,rfl,rfl,rfl,rfl,rfl,
      fun _ _ _ lt => absurd lt (Nat.not_lt_zero _), by intro _ h; contradiction,
      fun _ lt => absurd lt (Nat.not_lt_zero _)⟩
  exact loop_replays dag cap width force dag.nodes [] rfl scope [seed] start
    0 t p run e member

private theorem terminal_checks [DecidableEq R] (dag : PolDag R) (cap : Nat)
    (force : Bool) (spec : ProofBackendSpec) (scope : dag.isWellScoped = true)
    (e : DpEntry) (exactRun : Replays dag cap force dag.nodes e) :
    let mask := e.maskRev.reverse
    checkCutFeasible dag (applyCutMask dag mask) ⟨mask,cap⟩ = true ∧
    outputsCovered force dag.outputs mask = true ∧
    dagBackendCost spec (applyCutMask dag mask) = e.price dag spec := by
  obtain ⟨st,run,len,ok,_,cells,peak,cuts,_⟩ := exactRun
  have valid := feasible_of_sweep dag _ cap scope len (run.symm ▸ ok)
  refine ⟨valid,?_,?_⟩
  · unfold outputsCovered
    split
    · rename_i hf
      apply List.all_eq_true.mpr
      intro i hi
      have lt := output_lt _ _ (Bool.and_eq_true_iff.mp scope).2 i hi
      rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, cuts hf i hi lt]
      rfl
    · rfl
  · obtain ⟨_,metrics,wcet⟩ := competitor_metrics dag _ cap valid
    rw [dagBackendCost,metrics,wcet,run,DpEntry.price,cells,peak]
    rfl

/-- A feasible mask with the requested output policy suffices when the
schedule fits the frontier budget. The result carries its own successful
replay and is optimal by `searchMinBackendCostCuts_optimal`. Neither a
proposal nor a successful run is assumed. -/
theorem searchMinBackendCostCuts_complete [DecidableEq R]
    (dag : PolDag R) (cap width : Nat) (force : Bool) (spec : ProofBackendSpec)
    (other : List Bool)
    (valid : checkCutFeasible dag (applyCutMask dag other) ⟨other,cap⟩ = true)
    (outputs : outputsCovered force dag.outputs other = true)
    (fits : frontierWidth dag force ≤ width) :
    ∃ mask cert, searchMinBackendCostCuts dag cap width force spec = .verifiedCandidate mask cert := by
  have scope : dag.isWellScoped = true := by
    simp only [checkCutFeasible, Bool.and_eq_true] at valid
    exact valid.1.1.1.1
  have nodeScope := (Bool.and_eq_true_iff.mp scope).1
  let seed : DpEntry := ⟨[],0,0,[]⟩
  let flags := outputFlags dag.outputs dag.nodes.toArray.size
  obtain ⟨t,p,run,bound⟩ := run_bounded dag.nodes.toArray (computeLastUse dag) flags
    cap width force 0 [seed] 0 dag.nodes [] (Nat.zero_le _)
    (fun e he => by rw [List.mem_singleton.mp he]) fits
  have ok := (competitor_metrics dag other cap valid).1
  obtain ⟨r,hr,_⟩ := cover_loop dag other cap width force outputs t p
    0 dag.nodes other rfl rfl nodeScope initSweepState rfl ok [seed] 0 run seed (.head _)
    (Nat.zero_le _) (Nat.zero_le _) (by intro _ h; contradiction)
    (fun _ lt => absurd lt (Nat.not_lt_zero _))
  obtain ⟨best,member,found⟩ := best_exists dag spec t r hr
  have history := terminal_replays dag cap width force nodeScope t p run best member
  obtain ⟨checked,required,paid⟩ := terminal_checks dag cap force spec scope best history
  have terminal : terminalFrontier dag cap width force = some (t,p) := run
  have prop : frontierProposal dag cap width force spec = .ok (best.maskRev.reverse,p) := by
    rw [frontierProposal, terminal]
    simp only [found, paid, ↓reduceIte]
  have success := searchMinBackendCostCuts_summary prop bound required checked
  cases result : searchMinBackendCostCuts dag cap width force spec with
  | unknown why => rw [result] at success; cases success
  | verifiedCandidate m cert => exact ⟨m,cert,rfl⟩

/-- The product of two inputs followed by a square requires an interior cut.
The schedule fits exactly one live compound wire. -/
theorem uncut_product_complete :
    frontierWidth uncutProduct true = 1 ∧
    checkCutFeasible uncutProduct (applyCutMask uncutProduct [false,false,true,true])
      ⟨[false,false,true,true],2⟩ = true ∧
    outputsCovered true uncutProduct.outputs [false,false,true,true] = true ∧
    ∃ mask cert, searchMinBackendCostCuts uncutProduct 2 1 true defaultBinPcsSpec =
      .verifiedCandidate mask cert := by
  have valid := uncut_product_legalized.2.2.1
  exact ⟨rfl,valid,rfl,searchMinBackendCostCuts_complete _ _ _ _ _ _ valid rfl (by decide)⟩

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
