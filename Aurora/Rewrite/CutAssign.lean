module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prelude.Basic
public import Aurora.Core.ModesAndGrades
public import Aurora.Core.Syntax
public import Aurora.Meta.Stage
public import Aurora.Proof.MBP
public import Aurora.Proof.FoldCore
public import Aurora.Choreo.Core
public import Aurora.Rewrite.Cert

/-!
# Polarized cut checking and lowering

The checker reuses Stage's mask and bound, verifies scope and operation
identity, then checks the degree sweep and backend price. Arithmetic DAGs
project to Stage's validator. Muxes also depend on an external Boolean port.

The topological evaluator and the degree sweep each append one array entry
per node and resolve earlier wire indices directly, independent of distance.
The resulting DAG metrics price the graph. The separate Core lowering
preserves values and the exact commitment count across all regimes.
-/

public section

namespace Aurora.Rewrite.CutAssign

open Aurora.Prelude
open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Meta.Stage
open Aurora.Proof.MBP
open Aurora.Proof.FoldCore
open Aurora.Choreo
open Aurora.Rewrite

/-! ## 1. Structural Total Indexing & Topological Polarized Arithmetic/Mux DAG -/

/-- Structural total list indexing (`0 Classical.choice`, fast kernel reduction). -/
@[expose] def listGetD {α : Type} : List α → Nat → α → α
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: xs, i + 1, d => listGetD xs i d

@[expose] section
/-- Algebraic/mux operation at a single topological DAG node. -/
inductive PolNodeOp (R : Type) where
  | input (k : Nat)
  | const (v : R)
  | add   (u v : Nat)
  | sub   (u v : Nat)
  | scale (c : R) (u : Nat)
  | mul   (u v : Nat)
  | mux   (cond u v : Nat)
  deriving DecidableEq, Repr

/-- Polarized DAG node pairing an operation with its `SysDPolarity` (`.pos` = committed $\downarrow^+$ cell). -/
structure PolNode (R : Type) where
  op  : PolNodeOp R
  pol : SysDPolarity
  deriving DecidableEq, Repr

/-- Topological polarized arithmetic/mux DAG with explicit output wire indices. -/
structure PolDag (R : Type) where
  nodes   : List (PolNode R)
  outputs : List Nat
  deriving DecidableEq, Repr

end

/-- Equality key for a cut replacement. Keep the operations and ordered
output ports of the view without constructing another graph. -/
@[expose] def erasePol {R : Type} (d : PolDag R) : List (PolNodeOp R) × List Nat :=
  (d.nodes.map PolNode.op, d.outputs)

/-- Project a pure-arithmetic `PolNodeOp R` (`input`/`const`/`add`/`sub`/`scale`/`mul`) into
canonical `Aurora.Meta.Stage.DagGateOp` (`none` for `.mux`). -/
@[expose] def PolNodeOp.toDagGateOp? {R : Type} : PolNodeOp R → Option DagGateOp
  | .input _   => some .input
  | .const _   => some .const
  | .add u v   => some (.add u v)
  | .sub u v   => some (.add u v)
  | .scale _ u => some (.add u u)
  | .mul u v   => some (.mul u v)
  | .mux _ _ _ => none

/-- Project a pure-arithmetic `PolDag R` into canonical `Aurora.Meta.Stage.AlgDag`. -/
@[expose] def PolDag.toAlgDag? {R : Type} (d : PolDag R) : Option AlgDag :=
  let rec go : List (PolNode R) → Option (List DagGateOp)
    | [] => some []
    | nd :: rest =>
        match nd.op.toDagGateOp?, go rest with
        | some g, some gs => some (g :: gs)
        | _, _ => none
  (go d.nodes).map fun gs => { nodes := gs }

/-- Apply a Boolean cut mask (`true` = `.pos` committed cell, `false` = `.neg` virtual wire)
to a list of `PolNode R`s structurally. -/
@[expose] def applyCutMaskNodes {R : Type} : List (PolNode R) → List Bool → List (PolNode R)
  | [], _ => []
  | nd :: rest, [] => { nd with pol := .neg } :: applyCutMaskNodes rest []
  | nd :: rest, b :: bs =>
      { nd with pol := if b then .pos else .neg } :: applyCutMaskNodes rest bs

/-- Apply a Boolean cut mask to a `PolDag R`, preserving every node operation and output index identically. -/
@[expose] def applyCutMask {R : Type} (d : PolDag R) (cutMask : List Bool) : PolDag R where
  nodes   := applyCutMaskNodes d.nodes cutMask
  outputs := d.outputs

/-- Extract the Boolean `.pos` commitment mask from a `PolDag R`. -/
@[expose] def polMaskOfDag {R : Type} (d : PolDag R) : List Bool :=
  d.nodes.map (fun nd => nd.pol == .pos)

/-- Check that `cert.cutMask` matches the `.pos` polarities of `d` node-for-node. -/
@[expose] def matchesDagPols {R : Type} (d : PolDag R) (cert : CutAssignCert) : Bool :=
  cert.cutMask == polMaskOfDag d

/-- Topological well-scopedness check for one operation at node index `idx` (`src < idx`). -/
@[expose] def opWellScopedAt {R : Type} (idx : Nat) : PolNodeOp R → Bool
  | .input _   => true
  | .const _   => true
  | .add u v   => decide (u < idx ∧ v < idx)
  | .sub u v   => decide (u < idx ∧ v < idx)
  | .scale _ u => decide (u < idx)
  | .mul u v   => decide (u < idx ∧ v < idx)
  | .mux _ u v => decide (u < idx ∧ v < idx)

/-- Check topological well-scopedness for nodes starting at index `idx`. -/
@[expose] def nodesWellScopedFrom {R : Type} : Nat → List (PolNode R) → Bool
  | _, [] => true
  | idx, nd :: rest => opWellScopedAt idx nd.op && nodesWellScopedFrom (idx + 1) rest

/-- Check that every output index lies within `0 .. bound - 1`. -/
@[expose] def outputsInBounds (bound : Nat) : List Nat → Bool
  | [] => true
  | o :: rest => decide (o < bound) && outputsInBounds bound rest

/-- Decidable topological well-scopedness predicate on `PolDag R`. -/
@[expose] def PolDag.isWellScoped {R : Type} (d : PolDag R) : Bool :=
  nodesWellScopedFrom 0 d.nodes && outputsInBounds d.nodes.length d.outputs

/-! ### 1.1 Single-Pass Semantic Evaluation & Polarity-Erasure Invariance -/

/-- Evaluate one `PolNodeOp R` given input valuation `env`, Boolean selector valuation `condEnv`,
and lookup `valOf` into already-evaluated prefix nodes. -/
@[expose] def evalNodeOp {R : Type} (C : CommRingModel R)
    (env : Nat → R) (condEnv : Nat → Bool) (valOf : Nat → R) : PolNodeOp R → R
  | .input k   => env k
  | .const v   => v
  | .add u v   => C.add (valOf u) (valOf v)
  | .sub u v   => C.add (valOf u) (C.neg (valOf v))
  | .scale c u => C.mul c (valOf u)
  | .mul u v   => C.mul (valOf u) (valOf v)
  | .mux c u v => if condEnv c then valOf u else valOf v

/-- Wire number is the array index. Each source read takes constant time
even when a late node depends on the first wire. -/
@[expose] def evalDagArray {R : Type} (C : CommRingModel R)
    (env : Nat → R) (condEnv : Nat → Bool) :
    Array R → List (PolNode R) → Array R
  | values, [] => values
  | values, nd :: rest =>
      let v := evalNodeOp C env condEnv (fun i => values.getD i C.zero) nd.op
      evalDagArray C env condEnv (values.push v) rest

/-- Evaluate all output wires in the specified order, including repeats. -/
@[expose] def evalPolDag {R : Type} (C : CommRingModel R)
    (env : Nat → R) (condEnv : Nat → Bool) (d : PolDag R) : List R :=
  let vs := evalDagArray C env condEnv #[] d.nodes
  d.outputs.map (fun i => vs.getD i C.zero)

private theorem read_view {R : Type} (a : Array R) (i : Nat) (z : R) :
    a.getD i z =
      (if i < a.size then listGetD a.toList.reverse (a.size - 1 - i) z else z) := by
  have get (l : List R) (j : Nat) : listGetD l j z = l[j]?.getD z := by
    induction l generalizing j with
    | nil => rfl
    | cons x l ih => cases j with
      | zero => rfl
      | succ j => exact ih j
  rw [Array.getD_eq_getD_getElem?]
  split
  · rename_i h
    have he : (a.size - 1 - i) + i + 1 = a.toList.length := by
      rw [Array.length_toList, Nat.sub_add_cancel (Nat.le_sub_one_of_lt h),
        Nat.sub_add_cancel (Nat.zero_lt_of_lt h)]
    rw [get, List.getElem?_reverse' he, Array.getElem?_toList]
  · rename_i h
    rw [Array.getElem?_eq_none (Nat.le_of_not_gt h)]
    rfl

/-- A symbolic reduction rule for proofs on closed DAGs with open
coefficients. The array projects to a spine with newest elements first.
Only the theorem uses this view. Compiled evaluators read arrays directly. -/
theorem evalPolDag_symbolic {R : Type} (C : CommRingModel R)
    (env : Nat → R) (condEnv : Nat → Bool) (d : PolDag R) :
    evalPolDag C env condEnv d =
      let final := d.nodes.foldl (fun ((n, vs) : Nat × List R) nd =>
        (n + 1, evalNodeOp C env condEnv
          (fun i => if i < n then listGetD vs (n - 1 - i) C.zero else C.zero) nd.op :: vs))
        (0, [])
      d.outputs.map (fun i => if i < final.1 then listGetD final.2 (final.1 - 1 - i) C.zero else C.zero) := by
  let view (vs : Array R) := (vs.size, vs.toList.reverse)
  let step := fun ((n, vs) : Nat × List R) (nd : PolNode R) =>
    (n + 1, evalNodeOp C env condEnv
          (fun i => if i < n then listGetD vs (n - 1 - i) C.zero else C.zero) nd.op :: vs)
  have run (ns : List (PolNode R)) (vs : Array R) :
      view (evalDagArray C env condEnv vs ns) = ns.foldl step (view vs) := by
    induction ns generalizing vs with
    | nil => rfl
    | cons nd ns ih =>
      rw [evalDagArray, List.foldl_cons, ih]
      apply congrArg (ns.foldl step)
      simp only [view, step, Array.size_push, Array.toList_push, List.reverse_append, read_view]
      rfl
  unfold evalPolDag
  simp only [read_view]
  exact congrArg (fun (r : Nat × List R) => d.outputs.map (fun i =>
    if i < r.1 then listGetD r.2 (r.1 - 1 - i) C.zero else C.zero)) (run d.nodes #[])

private theorem evalDagArray_of_ops_eq {R : Type} (C : CommRingModel R)
    (env : Nat → R) (condEnv : Nat → Bool) :
    (a b : List (PolNode R)) →
    a.map PolNode.op = b.map PolNode.op →
    (vs : Array R) →
    evalDagArray C env condEnv vs b = evalDagArray C env condEnv vs a
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | ndA :: restA, ndB :: restB, hOps, vs => by
      simp only [List.map, List.cons.injEq] at hOps
      obtain ⟨hOp, hRest⟩ := hOps
      dsimp only [evalDagArray]
      rw [hOp]
      exact evalDagArray_of_ops_eq C env condEnv restA restB hRest _

/-- **Polarity-Erasure Semantic Invariance (`evalPolDag_of_erasePol_eq`):**
Any two polarized DAGs with the same underlying `erasePol` evaluate identically under
every ring valuation `env` and selector valuation `condEnv`. -/
theorem evalPolDag_of_erasePol_eq {R : Type} (C : CommRingModel R)
    {before after : PolDag R} (hErase : erasePol before = erasePol after)
    (env : Nat → R) (condEnv : Nat → Bool) :
    evalPolDag C env condEnv after = evalPolDag C env condEnv before := by
  unfold erasePol at hErase
  injection hErase with hOps hOuts
  unfold evalPolDag
  rw [← hOuts, evalDagArray_of_ops_eq C env condEnv before.nodes after.nodes hOps #[]]

private theorem applyCutMaskNodes_map_op {R : Type} :
    (ns : List (PolNode R)) → (mask : List Bool) →
    (applyCutMaskNodes ns mask).map PolNode.op = ns.map PolNode.op
  | [], _ => rfl
  | _ :: rest, [] => by
      simp only [applyCutMaskNodes, List.map, applyCutMaskNodes_map_op rest []]
  | _ :: rest, _ :: bs => by
      simp only [applyCutMaskNodes, List.map, applyCutMaskNodes_map_op rest bs]

/-- `applyCutMask` always preserves `erasePol` identically. -/
theorem erasePol_applyCutMask {R : Type} (d : PolDag R) (cutMask : List Bool) :
    erasePol (applyCutMask d cutMask) = erasePol d := by
  unfold erasePol applyCutMask
  simp only [applyCutMaskNodes_map_op]

/-! ## 2. Single-Pass Degree & Committed-Cell Sweep on `Aurora.Meta.Stage.CutAssignCert` -/

/-- Structural popcount helper matching `Aurora.Meta.Stage.cutAssignCells`. -/
@[expose] def popcountBoolList : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + popcountBoolList bs

theorem popcountBoolList_eq_countP :
    (bs : List Bool) → popcountBoolList bs = bs.countP id
  | [] => rfl
  | true :: bs => by
      simp only [popcountBoolList, List.countP_cons, id, ↓reduceIte,
        popcountBoolList_eq_countP bs]
      exact Nat.add_comm _ _
  | false :: bs => by
      simp only [popcountBoolList, List.countP_cons, id, Bool.false_eq_true, ↓reduceIte,
        Nat.zero_add, Nat.add_zero, popcountBoolList_eq_countP bs]

/-- Single-pass forward degree/cell-count accumulator over `0 .. n - 1`. -/
structure SweepState where
  outDegs        : Array Nat
  maxRawDeg      : Nat
  committedCells : Nat
  ok             : Bool
  deriving DecidableEq, Repr

/-- Raw algebraic degree of one node operation given earlier outgoing wire degrees. -/
@[expose, inline] def rawDegWith {R : Type} (read : Nat → Nat) : PolNodeOp R → Nat
  | .input _ => 1
  | .const _ => 0
  | .add u v | .sub u v => Nat.max (read u) (read v)
  | .scale _ u => read u
  | .mul u v => read u + read v
  | .mux _ u v => 1 + Nat.max (read u) (read v)

@[expose, inline] def rawDegOfOp {R : Type} (outDegs : Array Nat) : PolNodeOp R → Nat :=
  rawDegWith (fun i => outDegs.getD i 0)

/-- Single-pass tail-recursive forward sweep over `(nodes, cutMask)`. -/
@[expose] def sweepDagGo {R : Type} (maxDeg : Nat) (st : SweepState) :
    List (PolNode R) → List Bool → SweepState
  | [], [] => st
  | [], _ :: _ => { st with ok := false }
  | _ :: _, [] => { st with ok := false }
  | nd :: rest, isCut :: bs =>
      let dRaw := rawDegOfOp st.outDegs nd.op
      let dOut := if isCut then 1 else dRaw
      let cells' := if isCut then st.committedCells + 1 else st.committedCells
      let st' : SweepState :=
        { outDegs := st.outDegs.push dOut
          maxRawDeg      := Nat.max st.maxRawDeg dRaw
          committedCells := cells'
          ok             := st.ok && decide (cutGateDegree isCut dRaw ≤ maxDeg) }
      sweepDagGo maxDeg st' rest bs

@[expose] def initSweepState : SweepState where
  outDegs        := #[]
  maxRawDeg      := 0
  committedCells := 0
  ok             := true

/-- Run the 1-pass checked degree & committed-cell sweep on `(nodes, cert)`. -/
@[expose] def sweepDagChecked {R : Type} (nodes : List (PolNode R))
    (cert : CutAssignCert) : SweepState :=
  sweepDagGo cert.maxDeg initSweepState nodes cert.cutMask

/-- Unbounded 1-pass metric sweep for pricing any `PolDag R` regardless of degree cap. -/
@[expose] def sweepDagMetricsGo {R : Type} (st : SweepState) :
    List (PolNode R) → List Bool → SweepState
  | [], _ => st
  | nd :: rest, bs =>
      let isCut := match bs with | b :: _ => b | [] => false
      let bs' := match bs with | _ :: tl => tl | [] => []
      let dRaw := rawDegOfOp st.outDegs nd.op
      let dOut := if isCut then 1 else dRaw
      let cells' := if isCut then st.committedCells + 1 else st.committedCells
      let st' : SweepState :=
        { outDegs := st.outDegs.push dOut
          maxRawDeg      := Nat.max st.maxRawDeg dRaw
          committedCells := cells'
          ok             := true }
      sweepDagMetricsGo st' rest bs'

@[expose] def dagMetricsOfSweep (st : SweepState) : CircuitMetrics where
  committedCells     := st.committedCells
  maxDegree          := Nat.max 1 st.maxRawDeg
  lookupPorts        := 0
  bridgeCuts         := 0
  transcriptSqueezes := 0

@[expose] def dagWcet {R : Type} (d : PolDag R) : Nat :=
  d.nodes.length

@[expose] def dagCircuitMetrics {R : Type} (d : PolDag R) : CircuitMetrics :=
  dagMetricsOfSweep (sweepDagMetricsGo initSweepState d.nodes (polMaskOfDag d))

@[expose] def dagBackendCost {R : Type} (spec : ProofBackendSpec) (d : PolDag R) : Nat :=
  priceMetricsForBackend spec (dagCircuitMetrics d) (dagWcet d)

theorem sweepDagGo_ok_false_sticky {R : Type} (maxDeg : Nat) :
    (ns : List (PolNode R)) → (bs : List Bool) → (st : SweepState) →
    st.ok = false → (sweepDagGo maxDeg st ns bs).ok = false
  | [], [], st, hF => hF
  | [], _ :: _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | _ :: rest, _ :: bs, st, hF => by
      dsimp only [sweepDagGo]
      apply sweepDagGo_ok_false_sticky maxDeg rest bs
      simp [hF]

theorem sweepDagGo_ok_bounds {R : Type} (maxDeg : Nat) :
    (ns : List (PolNode R)) → (bs : List Bool) → (st : SweepState) →
    st.maxRawDeg ≤ maxDeg →
    (sweepDagGo maxDeg st ns bs).ok = true →
    (sweepDagGo maxDeg st ns bs).maxRawDeg ≤ maxDeg ∧
    (sweepDagGo maxDeg st ns bs).committedCells =
      st.committedCells + popcountBoolList bs ∧
    (sweepDagGo maxDeg st ns bs).maxRawDeg =
      (sweepDagMetricsGo st ns bs).maxRawDeg ∧
    (sweepDagGo maxDeg st ns bs).committedCells =
      (sweepDagMetricsGo st ns bs).committedCells
  | [], [], st, hMax, _ => ⟨hMax, (Nat.add_zero _).symm, rfl, rfl⟩
  | [], _ :: _, _, _, hOk => by cases hOk
  | _ :: _, [], _, _, hOk => by cases hOk
  | nd :: rest, isCut :: bs, st, hMax, hOk => by
      dsimp only [sweepDagGo] at hOk ⊢
      let dRaw := rawDegOfOp st.outDegs nd.op
      have hStepOk : (st.ok && decide (cutGateDegree isCut dRaw ≤ maxDeg)) = true := by
        cases hC : (st.ok && decide (cutGateDegree isCut dRaw ≤ maxDeg)) with
        | true => rfl
        | false =>
            have hSticky := sweepDagGo_ok_false_sticky maxDeg rest bs
              { outDegs := st.outDegs.push (if isCut then 1 else dRaw)
                maxRawDeg := Nat.max st.maxRawDeg dRaw
                committedCells := if isCut then st.committedCells + 1 else st.committedCells
                ok := st.ok && decide (cutGateDegree isCut dRaw ≤ maxDeg) } hC
            rw [hSticky] at hOk
            cases hOk
      have hRawLe := ((cutGateDegree_bounds isCut dRaw maxDeg).mp
        (of_decide_eq_true (Bool.and_eq_true_iff.mp hStepOk).2)).1
      have hMax' : Nat.max st.maxRawDeg dRaw ≤ maxDeg := Nat.max_le.mpr ⟨hMax, hRawLe⟩
      have ih := sweepDagGo_ok_bounds maxDeg rest bs
        { outDegs := st.outDegs.push (if isCut then 1 else dRaw)
          maxRawDeg := Nat.max st.maxRawDeg dRaw
          committedCells := if isCut then st.committedCells + 1 else st.committedCells
          ok := st.ok && decide (cutGateDegree isCut dRaw ≤ maxDeg) } hMax' hOk
      have hMetricsStep :
          sweepDagMetricsGo
            { outDegs := st.outDegs.push (if isCut then 1 else dRaw)
              maxRawDeg := Nat.max st.maxRawDeg dRaw
              committedCells := if isCut then st.committedCells + 1 else st.committedCells
              ok := st.ok && decide (cutGateDegree isCut dRaw ≤ maxDeg) } rest bs =
          sweepDagMetricsGo st (nd :: rest) (isCut :: bs) := by
        dsimp only [sweepDagMetricsGo]
        rw [hStepOk]
      refine ⟨ih.1, ?_, ih.2.2.1.trans (congrArg SweepState.maxRawDeg hMetricsStep),
        ih.2.2.2.trans (congrArg SweepState.committedCells hMetricsStep)⟩
      rw [ih.2.1]
      dsimp only [popcountBoolList]
      cases isCut <;> simp only [↓reduceIte, Bool.false_eq_true, Nat.zero_add, Nat.add_assoc]

/-- A feasible replacement preserves the erased graph, matches its declared
cuts, and passes the degree sweep. The original assignment need not itself
be feasible, so its price cannot be a precondition for this judgment. -/
@[expose] def checkCutFeasible {R : Type} [DecidableEq R]
    (before after : PolDag R) (cert : CutAssignCert) : Bool :=
  before.isWellScoped && after.isWellScoped &&
    (erasePol before == erasePol after) && matchesDagPols after cert &&
    (sweepDagChecked after.nodes cert).ok

/-- A directed backend rewrite additionally promises cost dominance. -/
@[expose] def checkCutAssign {R : Type} [DecidableEq R]
    (before after : PolDag R) (cert : CutAssignCert)
    (spec : ProofBackendSpec) : Bool :=
  checkCutFeasible before after cert &&
    decide (dagBackendCost spec after ≤ dagBackendCost spec before)

/-! ## 3. Bridge to Canonical `Aurora.Meta.Stage.validateCutAssign` -/

private theorem sweep_agrees {R : Type} (maxDeg : Nat) :
    (ns : List (PolNode R)) → (gs : List DagGateOp) → (bs : List Bool) →
    (st : SweepState) → ns.length = bs.length →
    PolDag.toAlgDag?.go ns = some gs →
    nodesWellScopedFrom st.outDegs.size ns = true →
    st.ok = true →
    (sweepDagGo maxDeg st ns bs).ok =
      (validateCutAssignLoop maxDeg (gs.zip bs) st.outDegs).isSome
  | [], gs, [], st, _, hAlg, _, hOk => by
      injection hAlg with hg
      subst gs
      exact hOk
  | [], _, _ :: _, _, hLen, _, _, _ => by cases hLen
  | _ :: _, _, [], _, hLen, _, _, _ => by cases hLen
  | nd :: rest, gs, isCut :: bs, st, hLen, hAlg, hWS, hOk => by
    dsimp only [PolDag.toAlgDag?.go] at hAlg
    cases hOp : nd.op.toDagGateOp? with
    | none => rw [hOp] at hAlg; cases hAlg
    | some g =>
      rw [hOp] at hAlg
      cases hRestAlg : PolDag.toAlgDag?.go rest with
      | none => rw [hRestAlg] at hAlg; cases hAlg
      | some gsRest =>
        rw [hRestAlg] at hAlg
        injection hAlg with hGsEq
        subst hGsEq
        dsimp only [nodesWellScopedFrom] at hWS
        have ⟨hOpWS, hRestWS⟩ := Bool.and_eq_true_iff.mp hWS
        let dRaw := rawDegOfOp st.outDegs nd.op
        have hRawEq : rawGateDegree st.outDegs st.outDegs.size g = some dRaw := by
          dsimp only [dRaw]
          cases hNdOp : nd.op <;> rw [hNdOp] at hOp hOpWS <;>
            simp only [PolNodeOp.toDagGateOp?, Option.some.injEq, opWellScopedAt,
              decide_eq_true_eq, reduceCtorEq] at hOp hOpWS
          all_goals try contradiction
          all_goals subst g
          all_goals first
            | rfl
            | (obtain ⟨hu, hv⟩ := hOpWS
               simp [rawGateDegree, rawDegOfOp, rawDegWith, hu, hv])
            | simp [rawGateDegree, rawDegOfOp, rawDegWith, hOpWS]
        dsimp only [List.zip_cons_cons, validateCutAssignLoop]
        rw [hRawEq]
        let dOut := if isCut then 1 else dRaw
        let st' : SweepState :=
          { outDegs := st.outDegs.push dOut
            maxRawDeg := Nat.max st.maxRawDeg dRaw
            committedCells := if isCut then st.committedCells + 1 else st.committedCells
            ok := st.ok && decide (cutGateDegree isCut dRaw ≤ maxDeg) }
        change (sweepDagGo maxDeg st' rest bs).ok =
          (if decide (cutGateDegree isCut dRaw ≤ maxDeg) then
            validateCutAssignLoop maxDeg (gsRest.zip bs) (st.outDegs.push dOut) else none).isSome
        split
        · rename_i hLe
          exact sweep_agrees maxDeg rest gsRest bs st' (Nat.succ.inj hLen) hRestAlg
            (by simpa only [st', Array.size_push] using hRestWS)
            (by simp only [st', hOk, hLe, Bool.and_self])
        · rename_i hLe
          exact sweepDagGo_ok_false_sticky maxDeg rest bs st'
            (by simp only [st', Bool.eq_false_iff.mpr hLe, Bool.and_false])

private theorem toAlgDag_length {R : Type} :
    (ns : List (PolNode R)) → (gs : List DagGateOp) →
    PolDag.toAlgDag?.go ns = some gs → gs.length = ns.length
  | [], gs, h => by injection h with hg; subst hg; rfl
  | nd :: rest, gs, h => by
      dsimp only [PolDag.toAlgDag?.go] at h
      cases hOp : nd.op.toDagGateOp? with
      | none => rw [hOp] at h; cases h
      | some g =>
          rw [hOp] at h
          cases hR : PolDag.toAlgDag?.go rest with
          | none => rw [hR] at h; cases h
          | some gsRest =>
              rw [hR] at h
              injection h with hg; subst hg
              simp [toAlgDag_length rest gsRest hR]

/-- Feasibility of an arithmetic graph is independent of the chosen backend. -/
theorem checkCutFeasible_agrees_with_stage {R : Type} [DecidableEq R]
    (before after : PolDag R) (cert : CutAssignCert)
    (algDag : AlgDag) (hAlg : after.toAlgDag? = some algDag) :
    checkCutFeasible before after cert =
      (before.isWellScoped && after.isWellScoped && (erasePol before == erasePol after) &&
        matchesDagPols after cert && (validateCutAssign algDag cert).isSome) := by
  unfold checkCutFeasible
  by_cases hPre : (before.isWellScoped && after.isWellScoped &&
      (erasePol before == erasePol after) && matchesDagPols after cert) = true
  · rw [hPre, Bool.true_and, Bool.true_and]
    have ⟨hPre1, hMatch⟩ := Bool.and_eq_true_iff.mp hPre
    have ⟨hWSBoth, _⟩ := Bool.and_eq_true_iff.mp hPre1
    have hAfterWS : after.isWellScoped = true := (Bool.and_eq_true_iff.mp hWSBoth).2
    have hNodesWS : nodesWellScopedFrom 0 after.nodes = true :=
      (Bool.and_eq_true_iff.mp hAfterWS).1
    have hMaskEq : cert.cutMask = polMaskOfDag after := beq_iff_eq.mp hMatch
    have hLenEq : after.nodes.length = cert.cutMask.length := by
      rw [hMaskEq]; unfold polMaskOfDag; simp
    unfold PolDag.toAlgDag? at hAlg
    cases hGo : PolDag.toAlgDag?.go after.nodes with
    | none => rw [hGo] at hAlg; cases hAlg
    | some gs =>
        rw [hGo] at hAlg
        simp only [Option.map_some, Option.some.injEq] at hAlg
        subst hAlg
        have hGsLen : gs.length = cert.cutMask.length :=
          (toAlgDag_length after.nodes gs hGo).trans hLenEq
        have agree : (sweepDagChecked after.nodes cert).ok =
            (validateCutAssign ⟨gs⟩ cert).isSome := by
          simp only [validateCutAssign, hGsLen, beq_self_eq_true, ↓reduceIte]
          exact sweep_agrees cert.maxDeg after.nodes gs cert.cutMask initSweepState hLenEq hGo hNodesWS rfl
        exact agree
  · rw [Bool.eq_false_iff.mpr hPre, Bool.false_and, Bool.false_and]

theorem checkCutFeasible_implies_stage_validateCutAssign {R : Type} [DecidableEq R]
    (before after : PolDag R) (cert : CutAssignCert) (algDag : AlgDag)
    (hCheck : checkCutFeasible before after cert = true)
    (hAlg : after.toAlgDag? = some algDag) :
    ∃ outDegs : Array Nat,
      validateCutAssign algDag cert = some outDegs ∧
      DagWireDegreesValid algDag cert outDegs := by
  rw [checkCutFeasible_agrees_with_stage before after cert algDag hAlg] at hCheck
  obtain ⟨degs, hVal⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp hCheck).2
  exact ⟨degs, hVal, validateCutAssign_sound _ _ _ hVal⟩

/-- Exact agreement on arithmetic projections, including degree rejection.
The global checker also enforces scope, erasure, mask and backend pricing. -/
theorem checkCutAssign_agrees_with_stage_validateCutAssign {R : Type} [DecidableEq R]
    (before after : PolDag R) (cert : CutAssignCert) (spec : ProofBackendSpec)
    (algDag : AlgDag) (hAlg : after.toAlgDag? = some algDag) :
    checkCutAssign before after cert spec =
      (before.isWellScoped && after.isWellScoped && (erasePol before == erasePol after) &&
        matchesDagPols after cert && (validateCutAssign algDag cert).isSome &&
        decide (dagBackendCost spec after ≤ dagBackendCost spec before)) := by
  rw [checkCutAssign, checkCutFeasible_agrees_with_stage before after cert algDag hAlg]

/-- **De-Twinned Bridge to `Aurora.Meta.Stage.validateCutAssign`
(`checkCutAssign_implies_stage_validateCutAssign`):**
Whenever `checkCutAssign before after cert spec = true` and `after.toAlgDag? = some algDag`,
canonical `Aurora.Meta.Stage.validateCutAssign algDag cert` succeeds (`some outDegs`) AND
establishes `Aurora.Meta.Stage.DagWireDegreesValid algDag cert outDegs`! -/
theorem checkCutAssign_implies_stage_validateCutAssign {R : Type} [DecidableEq R]
    (before after : PolDag R) (cert : CutAssignCert) (spec : ProofBackendSpec)
    (algDag : AlgDag)
    (hCheck : checkCutAssign before after cert spec = true)
    (hAlg : after.toAlgDag? = some algDag) :
    ∃ outDegs : Array Nat,
      validateCutAssign algDag cert = some outDegs ∧
      DagWireDegreesValid algDag cert outDegs := by
  rw [checkCutAssign_agrees_with_stage_validateCutAssign before after cert spec algDag hAlg] at hCheck
  obtain ⟨degs, hVal⟩ := Option.isSome_iff_exists.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hCheck).1).2
  exact ⟨degs, hVal, validateCutAssign_sound _ _ _ hVal⟩

/-! ## 4. Computable Witness Transport, `checkCutAssign_sound`, & `BackendRewriteCert` Bridge -/

@[expose] def extractCommittedCellsGo {R : Type} (C : CommRingModel R)
    (vs : Array R) : Nat → List (PolNode R) → List (Nat × R)
  | _, [] => []
  | idx, nd :: rest =>
      let tail := extractCommittedCellsGo C vs (idx + 1) rest
      if nd.pol == .pos then (idx, vs.getD idx C.zero) :: tail else tail

@[expose] def extractCommittedCells {R : Type} (C : CommRingModel R)
    (env : Nat → R) (condEnv : Nat → Bool) (d : PolDag R) : List (Nat × R) :=
  let vs := evalDagArray C env condEnv #[] d.nodes
  extractCommittedCellsGo C vs 0 d.nodes

abbrev CutDagWit (R : Type) : Type := (Nat → R) × (Nat → Bool) × List (Nat × R)

@[expose] def ValidCutDagWit {R : Type} (C : CommRingModel R)
    (d : PolDag R) (w : CutDagWit R) : Prop :=
  w.2.2 = extractCommittedCells C w.1 w.2.1 d

@[expose] def pushCutWit {R : Type} (C : CommRingModel R)
    (after : PolDag R) (w : CutDagWit R) : CutDagWit R :=
  (w.1, w.2.1, extractCommittedCells C w.1 w.2.1 after)

@[expose] def pullCutWit {R : Type} (C : CommRingModel R)
    (before : PolDag R) (w : CutDagWit R) : CutDagWit R :=
  (w.1, w.2.1, extractCommittedCells C w.1 w.2.1 before)

@[expose] def polDagRewriteObj {R : Type} (C : CommRingModel R) : RewriteObj where
  ExprTy := PolDag R
  Env    := (Nat → R) × (Nat → Bool)
  Out    := List R
  Wit    := fun _ => CutDagWit R
  eval   := fun d env => evalPolDag C env.1 env.2 d
  ValidW := ValidCutDagWit C
  costOf := fun d =>
    let cm := dagCircuitMetrics d
    let wcet := dagWcet d
    { clearOps   := wcet
      theoryOps  := cm.committedCells + cm.maxDegree
      implCycles := wcet * 4 + cm.committedCells * 16 + cm.maxDegree * 2 }

/-- A feasible cut both implements the original graph and respects the
requested cap, including when legalizing an uncut input graph. -/
theorem checkCutFeasible_sound {R : Type} [DecidableEq R] (C : CommRingModel R)
    (before after : PolDag R) (cert : CutAssignCert)
    (hCheck : checkCutFeasible before after cert = true) :
    (∀ env condEnv, evalPolDag C env condEnv after = evalPolDag C env condEnv before) ∧
    (sweepDagChecked after.nodes cert).maxRawDeg ≤ cert.maxDeg ∧
    (sweepDagChecked after.nodes cert).committedCells = cutAssignCells cert := by
  obtain ⟨hPre, hOk⟩ := Bool.and_eq_true_iff.mp hCheck
  have hErase : erasePol before = erasePol after :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hPre).1).2
  obtain ⟨hMaxDeg, hPop, _⟩ :=
    sweepDagGo_ok_bounds cert.maxDeg after.nodes cert.cutMask initSweepState (Nat.zero_le _) hOk
  refine ⟨evalPolDag_of_erasePol_eq C hErase, hMaxDeg, ?_⟩
  unfold cutAssignCells sweepDagChecked
  rw [← popcountBoolList_eq_countP cert.cutMask]
  simpa only [initSweepState, Nat.zero_add] using hPop

/-- **Global 1-Pass Cut-Assignment Soundness (`checkCutAssign_sound`):**
When `checkCutAssign before after cert spec = true` on canonical `Aurora.Meta.Stage.CutAssignCert`,
proves simultaneously:
1. Exact semantic equivalence `evalPolDag C env condEnv after = evalPolDag C env condEnv before`;
2. Maximum raw degree across all nodes of `after` is `≤ cert.maxDeg`;
3. Exact committed-cell count equals `Aurora.Meta.Stage.cutAssignCells cert`;
4. Global backend cost dominance `dagBackendCost spec after ≤ dagBackendCost spec before`;
5. Computable `pushCutWit` / `pullCutWit` produce valid committed-cell witnesses. -/
theorem checkCutAssign_sound {R : Type} [DecidableEq R] (C : CommRingModel R)
    (before after : PolDag R) (cert : CutAssignCert) (spec : ProofBackendSpec)
    (hCheck : checkCutAssign before after cert spec = true) :
    (∀ env condEnv, evalPolDag C env condEnv after = evalPolDag C env condEnv before) ∧
    (sweepDagChecked after.nodes cert).maxRawDeg ≤ cert.maxDeg ∧
    (sweepDagChecked after.nodes cert).committedCells = cutAssignCells cert ∧
    dagBackendCost spec after ≤ dagBackendCost spec before ∧
    (∀ w, ValidCutDagWit C before w → ValidCutDagWit C after (pushCutWit C after w)) ∧
    (∀ w, ValidCutDagWit C after w → ValidCutDagWit C before (pullCutWit C before w)) := by
  obtain ⟨valid, le⟩ := Bool.and_eq_true_iff.mp hCheck
  obtain ⟨sem, cap, cells⟩ := checkCutFeasible_sound C before after cert valid
  exact ⟨sem, cap, cells, of_decide_eq_true le, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Positive degree drift at the selected backend's challenge width.
RatBound is nonnegative, so lowering degree cannot cancel later error. -/
@[expose] def cutRbrDelta {R : Type} (spec : ProofBackendSpec) (before after : PolDag R) :
    Aurora.Choreo.RatBound :=
  ⟨(dagCircuitMetrics after).maxDegree - (dagCircuitMetrics before).maxDegree,
   2 ^ spec.challengeBits, Nat.pow_pos (by decide)⟩

/-- An exact degree `coeff * 2^exponent`. Repeated squaring of a wire
increments the exponent even when the starting degree is not a power of two. -/
structure ShiftDegree where
  coeff : Nat
  exponent : Nat

namespace ShiftDegree

@[expose] def value (x : ShiftDegree) : Nat := x.coeff <<< x.exponent

/-- Compare at the larger exponent by shifting right. For a positive left
coefficient, `a ≤ b * 2^k` iff `(a-1) >>> k < b`. Neither side expands. -/
@[expose] def le (x y : ShiftDegree) : Bool :=
  if y.exponent ≤ x.exponent then
    decide (x.coeff ≤ y.coeff >>> (x.exponent - y.exponent))
  else
    decide (x.coeff = 0 ∨ (x.coeff - 1) >>> (y.exponent - x.exponent) < y.coeff)

private theorem align (x : ShiftDegree) (k : Nat) (h : k ≤ x.exponent) :
    (x.coeff <<< (x.exponent - k)) * 2 ^ k = x.value := by
  rw [value, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel h]

private theorem le_iff (x y : ShiftDegree) : le x y = true ↔ x.value ≤ y.value := by
  unfold le
  split
  · rename_i h
    rw [decide_eq_true_eq, Nat.shiftRight_eq_div_pow, Nat.le_div_iff_mul_le (Nat.two_pow_pos _),
      ← align x _ h, value, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
      Nat.mul_le_mul_right_iff (Nat.two_pow_pos _)]
  · rename_i h
    rw [decide_eq_true_eq, Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),
      ← align y _ (Nat.le_of_lt (Nat.not_le.mp h)), value, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
      Nat.mul_le_mul_right_iff (Nat.two_pow_pos _)]
    omega

@[expose] def larger (x y : ShiftDegree) : ShiftDegree := if le x y then y else x

private theorem larger_eq (x y : ShiftDegree) :
    (larger x y).value = Nat.max x.value y.value := by
  unfold larger
  split
  · rename_i h
    exact (Nat.max_eq_right ((le_iff x y).mp h)).symm
  · rename_i h
    have hn : ¬ x.value ≤ y.value := fun hxy => h ((le_iff x y).mpr hxy)
    exact (Nat.max_eq_left (Nat.le_of_not_le hn)).symm

/-- Only a mixed sum needs to align coefficients, and it keeps the
common power of two factored out. -/
@[expose] def plus (x y : ShiftDegree) : ShiftDegree :=
  if x.coeff = 0 then y else if y.coeff = 0 then x else
  if x.exponent = y.exponent ∧ x.coeff = y.coeff then ⟨x.coeff, x.exponent + 1⟩
  else
    let k := min x.exponent y.exponent
    ⟨(x.coeff <<< (x.exponent - k)) + (y.coeff <<< (y.exponent - k)), k⟩

private theorem plus_eq (x y : ShiftDegree) : (plus x y).value = x.value + y.value := by
  unfold plus
  split
  · rename_i h; simp [value, h, Nat.shiftLeft_eq]
  split
  · rename_i h; simp [value, h, Nat.shiftLeft_eq]
  split
  · rename_i h
    simp only [value, Nat.shiftLeft_eq, ← h.1, ← h.2, Nat.two_pow_succ, Nat.mul_add]
  · let k := min x.exponent y.exponent
    change ((x.coeff <<< (x.exponent - k)) + (y.coeff <<< (y.exponent - k))) <<< k = _
    rw [Nat.shiftLeft_eq _ k, Nat.add_mul, align x k (Nat.min_le_left ..),
      align y k (Nat.min_le_right ..)]

@[expose] def raw {R : Type} (out : Array ShiftDegree) (op : PolNodeOp R) : ShiftDegree :=
  let read := fun i => out.getD i ⟨0,0⟩
  match op with
  | .input _ => ⟨1,0⟩
  | .const _ => ⟨0,0⟩
  | .add u v | .sub u v => larger (read u) (read v)
  | .scale _ u => read u
  | .mul u v => plus (read u) (read v)
  | .mux _ u v => plus ⟨1,0⟩ (larger (read u) (read v))

private theorem raw_eq {R : Type} (out : Array ShiftDegree) (op : PolNodeOp R) :
    (raw out op).value = rawDegOfOp (out.map value) op := by
  have get (i : Nat) : (out.getD i ⟨0,0⟩).value = (out.map value).getD i 0 := by
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_map]
    exact (Option.getD_map value ⟨0,0⟩ out[i]?).symm
  cases op <;> simp only [raw, rawDegOfOp, rawDegWith, plus_eq, larger_eq, get] <;> rfl

/-- The original graph may stop once the running peak reaches the new
one. Read polarities directly so an early exit also skips the mask. -/
@[expose] def peak {R : Type} (stop : Option ShiftDegree) :
    Array ShiftDegree → ShiftDegree → List (PolNode R) → ShiftDegree
  | _, p, [] => p
  | out, p, nd :: ns =>
    if stop.any (fun a => le a p) then p else
    let d := raw out nd.op
    peak stop (out.push (if nd.pol == .pos then ⟨1,0⟩ else d)) (larger p d) ns

private theorem grows {R : Type} (st : SweepState) (ns : List (PolNode R)) (bs : List Bool) :
    st.maxRawDeg ≤ (sweepDagMetricsGo st ns bs).maxRawDeg := by
  induction ns generalizing st bs with
  | nil => exact Nat.le_refl _
  | cons nd ns ih =>
    cases bs <;> dsimp only [sweepDagMetricsGo] <;>
      refine Nat.le_trans ?_ (ih _ _) <;> exact Nat.le_max_left _ _

private theorem no_drift {m n : Nat} (h : m ≤ n) : Nat.max 1 m - Nat.max 1 n = 0 :=
  Nat.sub_eq_zero_of_le (Nat.max_le.mpr
    ⟨Nat.le_max_left 1 n, Nat.le_trans h (Nat.le_max_right 1 n)⟩)

private def observe : Option ShiftDegree → Nat → Nat
  | none, n => n
  | some a, n => Nat.max 1 a.value - Nat.max 1 n

private theorem peak_eq {R : Type} (stop : Option ShiftDegree) (ns : List (PolNode R))
    (out : Array ShiftDegree) (p : ShiftDegree) (cells : Nat) :
    observe stop (peak stop out p ns).value =
      observe stop (sweepDagMetricsGo ⟨out.map value, p.value, cells, true⟩ ns
        (ns.map fun nd => nd.pol == .pos)).maxRawDeg := by
  induction ns generalizing out p cells with
  | nil => rfl
  | cons nd ns ih =>
    rw [peak]
    split
    · rename_i hit
      cases stop with
      | none => cases hit
      | some a =>
        have h := (le_iff a p).mp hit
        have g := grows ⟨out.map value, p.value, cells, true⟩ (nd :: ns)
          ((nd :: ns).map fun n => n.pol == .pos)
        change p.value ≤ _ at g
        exact (no_drift h).trans (no_drift (Nat.le_trans h g)).symm
    · rw [List.map_cons, sweepDagMetricsGo]
      have next := ih (out.push (if nd.pol == .pos then ⟨1,0⟩ else raw out nd.op))
        (larger p (raw out nd.op)) (if nd.pol == .pos then cells + 1 else cells)
      simp only [Array.map_push, apply_ite value, larger_eq, raw_eq] at next
      exact next

/-- Expand only for a strictly positive difference between raw peaks.
The metric floors both degrees at one. -/
@[expose] def drift {R : Type} (before after : PolDag R) : Nat :=
  let a := peak none #[] ⟨0,0⟩ after.nodes
  let b := peak (some a) #[] ⟨0,0⟩ before.nodes
  if le a b then 0 else Nat.max 1 a.value - Nat.max 1 b.value

private theorem peak_init {R : Type} (stop : Option ShiftDegree) (d : PolDag R) :
    observe stop (peak stop #[] ⟨0,0⟩ d.nodes).value =
      observe stop (sweepDagMetricsGo initSweepState d.nodes (polMaskOfDag d)).maxRawDeg := by
  have h := peak_eq stop d.nodes #[] ⟨0,0⟩ 0
  rw [Array.map_empty] at h
  exact h

private theorem drift_eq {R : Type} (before after : PolDag R) :
    drift before after = (dagCircuitMetrics after).maxDegree - (dagCircuitMetrics before).maxDegree := by
  let a := peak none #[] ⟨0,0⟩ after.nodes
  let b := peak (some a) #[] ⟨0,0⟩ before.nodes
  have ha : a.value = (sweepDagMetricsGo initSweepState after.nodes (polMaskOfDag after)).maxRawDeg :=
    peak_init none after
  have hb : Nat.max 1 a.value - Nat.max 1 b.value =
      Nat.max 1 a.value - (dagCircuitMetrics before).maxDegree :=
    peak_init (some a) before
  change (if le a b then 0 else Nat.max 1 a.value - Nat.max 1 b.value) = _
  rw [← show Nat.max 1 a.value = (dagCircuitMetrics after).maxDegree from congrArg (Nat.max 1) ha,
    ← hb]
  split
  · rename_i h
    exact (no_drift ((le_iff a b).mp h)).symm
  · rfl

end ShiftDegree

@[expose] def cutRbrDeltaFast {R : Type} (spec : ProofBackendSpec) (before after : PolDag R) :
    Aurora.Choreo.RatBound :=
  ⟨ShiftDegree.drift before after, 2 ^ spec.challengeBits, Nat.pow_pos (by decide)⟩

@[csimp] theorem cutRbrDelta_csimp : @cutRbrDelta = @cutRbrDeltaFast := by
  funext R spec before after
  unfold cutRbrDelta cutRbrDeltaFast
  rw [ShiftDegree.drift_eq]

/-- **Lift Any Checked `CutAssignCert` into a Kernel-Verified `BackendRewriteCert`.** -/
@[expose] def checkCutAssign_to_backendCert {R : Type} [DecidableEq R] (C : CommRingModel R)
    (before after : PolDag R) (cert : CutAssignCert) (spec : ProofBackendSpec)
    (hCheck : checkCutAssign before after cert spec = true) :
    BackendRewriteCert (polDagRewriteObj C) spec dagBackendCost before after where
  sem_eq        := fun env => ((checkCutAssign_sound C before after cert spec hCheck).1 env.1 env.2).symm
  pushWit       := pushCutWit C after
  pullWit       := pullCutWit C before
  pushWit_valid := (checkCutAssign_sound C before after cert spec hCheck).2.2.2.2.1
  pullWit_valid := (checkCutAssign_sound C before after cert spec hCheck).2.2.2.2.2
  rbrDelta      := cutRbrDelta spec before after
  degOut        := (dagCircuitMetrics after).maxDegree
  backendCostLe := (checkCutAssign_sound C before after cert spec hCheck).2.2.2.1

/-- This coefficient multiplies the error from degree growth on repricing,
with the exact denominator of the selected backend. -/
theorem cut_backend_bound {R : Type} [DecidableEq R] (C : CommRingModel R)
    (before after : PolDag R) (cert : CutAssignCert) (spec : ProofBackendSpec)
    (h : checkCutAssign before after cert spec = true) :
    let price := checkCutAssign_to_backendCert C before after cert spec h
    price.rbrDelta.num + (dagCircuitMetrics before).maxDegree =
      max (dagCircuitMetrics after).maxDegree (dagCircuitMetrics before).maxDegree ∧
    price.rbrDelta.den = 2 ^ spec.challengeBits ∧
    price.degOut = (dagCircuitMetrics after).maxDegree := by
  exact ⟨Nat.sub_add_eq_max _ _, rfl, rfl⟩

/-- Removing the first product commitment saves one cell but doubles
the maximum degree from two to four. A zero increment is incorrect. -/
theorem cut_rbr_degree_increase (spec : ProofBackendSpec) :
    let before : PolDag Int :=
      ⟨[⟨.input 0, .neg⟩, ⟨.mul 0 0, .pos⟩, ⟨.mul 1 1, .pos⟩], [2]⟩
    let after := applyCutMask before [false,false,true]
    (cutRbrDelta spec before after).num = 2 ∧
    (cutRbrDelta spec before after).den = 2 ^ spec.challengeBits ∧
    (cutRbrDelta spec after before).num = 0 :=
  ⟨rfl, rfl, rfl⟩

/-! ## 5. Closed 0-Binder Gate-4 Inhabitedness Witnesses (`aurora-lint` Gate 4) -/

/-- Closed 0-binder inhabitedness witness for `ValidCutDagWit`. -/
theorem cutAssign_predicates_witnessed :
    ValidCutDagWit intRingModel { nodes := [], outputs := [] } (fun _ => 0, fun _ => false, []) :=
  rfl

end Aurora.Rewrite.CutAssign

end
