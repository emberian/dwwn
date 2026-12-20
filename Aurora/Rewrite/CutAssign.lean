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
# `Aurora.Rewrite.CutAssign` — 1-Pass $O(|V|+|E|)$ Global Polarized Cut-Assignment Checker (De-Twinned on `Aurora.Meta.Stage.CutAssignCert`)

Mechanizes Aurora's global single-pass polarized cut-assignment verifier over topological
arithmetic/mux DAGs, **reusing `Aurora.Meta.Stage.CutAssignCert` directly** (zero duplicate
`CutAssignCert` struct twins!) and bridging directly to `Aurora.Meta.Stage.validateCutAssign`
(`0` Mathlib, `0 Classical.choice`, `0` partial recursion):

1. **Topological Polarized Arithmetic/Mux DAG (`PolNodeOp`, `PolNode`, `PolDag`, `erasePol`)**:
   - Every node carries an algebraic/mux operation (`input`, `const`, `add`, `sub`, `scale`, `mul`,
     `mux`) plus its `SysDPolarity` (`.pos` committed $\downarrow^+$ cell vs. `.neg`/`.need`
     uncommitted virtual/shared wire);
   - `erasePol` strips polarities to `RawDag R`;
   - `evalDagRev` and `evalPolDag` evaluate any `PolDag R` over any `Aurora.Prelude.CommRingModel R`
     in a single $O(|V| + |E|)$ forward sweep independent of polarity annotations.

2. **1-Pass $O(|V| + |E|)$ Global Checker on Canonical `Aurora.Meta.Stage.CutAssignCert`**:
   - Reuses `Aurora.Meta.Stage.CutAssignCert` (`cutMask : List Bool`, `maxDeg : Nat`) and
     `Aurora.Meta.Stage.cutAssignCells` directly (0 twins!);
   - `checkCutAssign before after cert spec` verifies topological well-scopedness (`src < idx`),
     identical `erasePol`, polarity-mask agreement (`matchesDagPols after cert`), 1-pass degree
     sweep resetting `dOut := 1` at `.pos` cells while enforcing `dRaw ≤ cert.maxDeg`, exact
     committed-cell popcount (`= cutAssignCells cert`), and **single boundary backend cost
     dominance** (`dagBackendCost spec after ≤ dagBackendCost spec before`).

3. **Soundness, `BackendRewriteCert` Bridge, & `Aurora.Meta.Stage.validateCutAssign` Weld**:
   - `checkCutAssign_sound` & `checkCutAssign_to_backendCert`;
   - `PolDag.toAlgDag` & **`checkCutAssign_implies_stage_validateCutAssign`**: proves that on any
     pure-arithmetic `PolDag`, acceptance by `checkCutAssign` establishes
     `Aurora.Meta.Stage.validateCutAssign (after.toAlgDag) cert = some outDegs` and
     `Aurora.Meta.Stage.DagWireDegreesValid` directly via `Aurora.Meta.Stage.validateCutAssign_sound`.

4. **Closed 0-Binder Gate-4 Witnesses (`cutAssign_predicates_witnessed`)**.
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

/-- Look up forward wire index `idx` inside a reversed accumulator `rev` of length `len`. -/
@[expose] def revGetD {α : Type} (len : Nat) (rev : List α) (idx : Nat) (d : α) : α :=
  if idx < len then listGetD rev (len - 1 - idx) d else d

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

/-- Polarity-erased underlying algebraic DAG. -/
structure RawDag (R : Type) where
  ops     : List (PolNodeOp R)
  outputs : List Nat
  deriving DecidableEq, Repr

end

/-- Erase all node polarities, keeping only the algebraic DAG skeleton and outputs. -/
@[expose] def erasePol {R : Type} (d : PolDag R) : RawDag R where
  ops     := d.nodes.map PolNode.op
  outputs := d.outputs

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

/-! ### 1.1 Single-Pass $O(|V| + |E|)$ Semantic Evaluation & Polarity-Erasure Invariance -/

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

/-- Single-pass tail-recursive evaluation of topological nodes accumulating reversed wire values. -/
@[expose] def evalDagRev {R : Type} (C : CommRingModel R)
    (env : Nat → R) (condEnv : Nat → Bool) :
    Nat → List R → List (PolNode R) → List R
  | _, accRev, [] => accRev
  | len, accRev, nd :: rest =>
      let v := evalNodeOp C env condEnv (fun idx => revGetD len accRev idx C.zero) nd.op
      evalDagRev C env condEnv (len + 1) (v :: accRev) rest

/-- Evaluate all output wires of `d : PolDag R` over `CommRingModel R`. -/
@[expose] def evalPolDag {R : Type} (C : CommRingModel R)
    (env : Nat → R) (condEnv : Nat → Bool) (d : PolDag R) : List R :=
  let revVals := evalDagRev C env condEnv 0 [] d.nodes
  let n := d.nodes.length
  d.outputs.map (fun idx => revGetD n revVals idx C.zero)

private theorem evalDagRev_of_ops_eq {R : Type} (C : CommRingModel R)
    (env : Nat → R) (condEnv : Nat → Bool) :
    (a b : List (PolNode R)) →
    a.map PolNode.op = b.map PolNode.op →
    (len : Nat) → (accRev : List R) →
    evalDagRev C env condEnv len accRev b = evalDagRev C env condEnv len accRev a
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h
  | ndA :: restA, ndB :: restB, hOps, len, accRev => by
      simp only [List.map, List.cons.injEq] at hOps
      obtain ⟨hOp, hRest⟩ := hOps
      dsimp only [evalDagRev]
      rw [hOp]
      exact evalDagRev_of_ops_eq C env condEnv restA restB hRest (len + 1) _

/-- **Polarity-Erasure Semantic Invariance (`evalPolDag_of_erasePol_eq`):**
Any two polarized DAGs with the same underlying `erasePol` evaluate identically under
every ring valuation `env` and selector valuation `condEnv`. -/
theorem evalPolDag_of_erasePol_eq {R : Type} (C : CommRingModel R)
    {before after : PolDag R} (hErase : erasePol before = erasePol after)
    (env : Nat → R) (condEnv : Nat → Bool) :
    evalPolDag C env condEnv after = evalPolDag C env condEnv before := by
  unfold erasePol at hErase
  injection hErase with hOps hOuts
  have hLen : before.nodes.length = after.nodes.length := by
    have hL := congrArg List.length hOps
    simpa only [List.length_map] using hL
  unfold evalPolDag
  rw [← hOuts, ← hLen, evalDagRev_of_ops_eq C env condEnv before.nodes after.nodes hOps 0 []]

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

/-! ## 2. 1-Pass $O(|V| + |E|)$ Degree & Committed-Cell Sweep on `Aurora.Meta.Stage.CutAssignCert` -/

/-- Structural popcount helper matching `Aurora.Meta.Stage.cutAssignCells`. -/
@[expose] def popcountBoolList : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + popcountBoolList bs

private theorem popcountBoolList_eq_countP :
    (bs : List Bool) → popcountBoolList bs = bs.countP id
  | [] => rfl
  | true :: bs => by
      simp only [popcountBoolList, List.countP_cons, id, ↓reduceIte,
        popcountBoolList_eq_countP bs]
      omega
  | false :: bs => by
      simp only [popcountBoolList, List.countP_cons, id, Bool.false_eq_true, ↓reduceIte,
        Nat.zero_add, Nat.add_zero, popcountBoolList_eq_countP bs]

/-- Single-pass forward degree/cell-count accumulator over `0 .. n - 1`. -/
structure SweepState where
  len            : Nat
  outDegsRev     : List Nat
  maxRawDeg      : Nat
  committedCells : Nat
  ok             : Bool
  deriving DecidableEq, Repr

/-- Raw algebraic degree of one node operation given reversed outgoing wire degrees `outDegsRev`. -/
@[expose] def rawDegOfOpRev {R : Type} (len : Nat) (outDegsRev : List Nat) : PolNodeOp R → Nat
  | .input _   => 1
  | .const _   => 0
  | .add u v   => Nat.max (revGetD len outDegsRev u 0) (revGetD len outDegsRev v 0)
  | .sub u v   => Nat.max (revGetD len outDegsRev u 0) (revGetD len outDegsRev v 0)
  | .scale _ u => revGetD len outDegsRev u 0
  | .mul u v   => revGetD len outDegsRev u 0 + revGetD len outDegsRev v 0
  | .mux _ u v => 1 + Nat.max (revGetD len outDegsRev u 0) (revGetD len outDegsRev v 0)

/-- Single-pass $O(|V| + |E|)$ tail-recursive forward sweep over `(nodes, cutMask)`. -/
@[expose] def sweepDagGo {R : Type} (maxDeg : Nat) (st : SweepState) :
    List (PolNode R) → List Bool → SweepState
  | [], [] => st
  | [], _ :: _ => { st with ok := false }
  | _ :: _, [] => { st with ok := false }
  | nd :: rest, isCut :: bs =>
      let dRaw := rawDegOfOpRev st.len st.outDegsRev nd.op
      let dOut := if isCut then 1 else dRaw
      let cells' := if isCut then st.committedCells + 1 else st.committedCells
      let st' : SweepState :=
        { len            := st.len + 1
          outDegsRev     := dOut :: st.outDegsRev
          maxRawDeg      := Nat.max st.maxRawDeg dRaw
          committedCells := cells'
          ok             := st.ok && decide (dRaw ≤ maxDeg) }
      sweepDagGo maxDeg st' rest bs

@[expose] def initSweepState : SweepState where
  len            := 0
  outDegsRev     := []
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
      let dRaw := rawDegOfOpRev st.len st.outDegsRev nd.op
      let dOut := if isCut then 1 else dRaw
      let cells' := if isCut then st.committedCells + 1 else st.committedCells
      let st' : SweepState :=
        { len            := st.len + 1
          outDegsRev     := dOut :: st.outDegsRev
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

private theorem sweepDagGo_ok_false_sticky {R : Type} (maxDeg : Nat) :
    (ns : List (PolNode R)) → (bs : List Bool) → (st : SweepState) →
    st.ok = false → (sweepDagGo maxDeg st ns bs).ok = false
  | [], [], st, hF => hF
  | [], _ :: _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | _ :: rest, _ :: bs, st, hF => by
      dsimp only [sweepDagGo]
      apply sweepDagGo_ok_false_sticky maxDeg rest bs
      simp [hF]

private theorem sweepDagGo_ok_bounds {R : Type} (maxDeg : Nat) :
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
      let dRaw := rawDegOfOpRev st.len st.outDegsRev nd.op
      have hStepOk : (st.ok && decide (dRaw ≤ maxDeg)) = true := by
        cases hC : (st.ok && decide (dRaw ≤ maxDeg)) with
        | true => rfl
        | false =>
            have hSticky := sweepDagGo_ok_false_sticky maxDeg rest bs
              { len := st.len + 1
                outDegsRev := (if isCut then 1 else dRaw) :: st.outDegsRev
                maxRawDeg := Nat.max st.maxRawDeg dRaw
                committedCells := if isCut then st.committedCells + 1 else st.committedCells
                ok := st.ok && decide (dRaw ≤ maxDeg) } hC
            rw [hSticky] at hOk
            cases hOk
      have hRawLe : dRaw ≤ maxDeg := of_decide_eq_true (Bool.and_eq_true_iff.mp hStepOk).2
      have hMax' : Nat.max st.maxRawDeg dRaw ≤ maxDeg := Nat.max_le.mpr ⟨hMax, hRawLe⟩
      have ih := sweepDagGo_ok_bounds maxDeg rest bs
        { len := st.len + 1
          outDegsRev := (if isCut then 1 else dRaw) :: st.outDegsRev
          maxRawDeg := Nat.max st.maxRawDeg dRaw
          committedCells := if isCut then st.committedCells + 1 else st.committedCells
          ok := st.ok && decide (dRaw ≤ maxDeg) } hMax' hOk
      have hMetricsStep :
          sweepDagMetricsGo
            { len := st.len + 1
              outDegsRev := (if isCut then 1 else dRaw) :: st.outDegsRev
              maxRawDeg := Nat.max st.maxRawDeg dRaw
              committedCells := if isCut then st.committedCells + 1 else st.committedCells
              ok := st.ok && decide (dRaw ≤ maxDeg) } rest bs =
          sweepDagMetricsGo st (nd :: rest) (isCut :: bs) := by
        dsimp only [sweepDagMetricsGo]
        rw [hStepOk]
      refine ⟨ih.1, ?_, ih.2.2.1.trans (congrArg SweepState.maxRawDeg hMetricsStep),
        ih.2.2.2.trans (congrArg SweepState.committedCells hMetricsStep)⟩
      rw [ih.2.1]
      dsimp only [popcountBoolList]
      cases isCut <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

/-- **1-Pass $O(|V| + |E|)$ Global Cut-Assignment Verifier (`checkCutAssign`)** on canonical
`Aurora.Meta.Stage.CutAssignCert`. -/
@[expose] def checkCutAssign {R : Type} [DecidableEq R]
    (before after : PolDag R) (cert : CutAssignCert)
    (spec : ProofBackendSpec) : Bool :=
  if before.isWellScoped && after.isWellScoped &&
     (erasePol before == erasePol after) &&
     matchesDagPols after cert then
    let stAfter := sweepDagChecked after.nodes cert
    let stBefore := sweepDagMetricsGo initSweepState before.nodes (polMaskOfDag before)
    let costAfter := priceMetricsForBackend spec (dagMetricsOfSweep stAfter) (dagWcet after)
    let costBefore := priceMetricsForBackend spec (dagMetricsOfSweep stBefore) (dagWcet before)
    stAfter.ok && decide (costAfter ≤ costBefore)
  else
    false

/-! ## 3. Bridge to Canonical `Aurora.Meta.Stage.validateCutAssign` -/

private theorem revGetD_cons_eq {α : Type} (len : Nat) (rev : List α) (x d : α)
    (i : Nat) (hi : i < len) :
    revGetD (len + 1) (x :: rev) i d = revGetD len rev i d := by
  unfold revGetD
  have hi1 : i < len + 1 := Nat.lt_succ_of_lt hi
  simp only [hi, hi1, ↓reduceIte]
  have hSub : len + 1 - 1 - i = (len - 1 - i) + 1 := by omega
  rw [hSub]
  rfl

private theorem revGetD_cons_top {α : Type} (len : Nat) (rev : List α) (x d : α) :
    revGetD (len + 1) (x :: rev) len d = x := by
  unfold revGetD
  have hLt : len < len + 1 := Nat.lt_succ_self len
  simp only [hLt, ↓reduceIte, Nat.add_sub_cancel, Nat.sub_self, listGetD]

private theorem sweep_agrees {R : Type} (maxDeg : Nat) :
    (ns : List (PolNode R)) → (gs : List DagGateOp) → (bs : List Bool) →
    (st : SweepState) → (degs : Array Nat) →
    ns.length = bs.length →
    PolDag.toAlgDag?.go ns = some gs →
    nodesWellScopedFrom degs.size ns = true →
    st.len = degs.size →
    (∀ i < degs.size, degs[i]? = some (revGetD degs.size st.outDegsRev i 0)) →
    st.ok = true →
    (sweepDagGo maxDeg st ns bs).ok = (validateCutAssignLoop maxDeg (gs.zip bs) degs).isSome
  | [], gs, [], st, degs, _, hAlg, _, _, _, hOk => by
      injection hAlg with hg
      subst gs
      exact hOk
  | [], _, _ :: _, _, _, hLen, _, _, _, _, _ => by cases hLen
  | _ :: _, _, [], _, _, hLen, _, _, _, _, _ => by cases hLen
  | nd :: rest, gs, isCut :: bs, st, degs, hLen, hAlg, hWS, hStLen, hAgree, hOk => by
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
              dsimp only [sweepDagGo]
              let dRaw := rawDegOfOpRev st.len st.outDegsRev nd.op
              have hRawEq : rawGateDegree degs degs.size g = some dRaw := by
                dsimp only [dRaw]
                rw [hStLen]
                cases hNdOp : nd.op with
                | input _ =>
                    rw [hNdOp] at hOp; injection hOp with hg; subst hg; rfl
                | const _ =>
                    rw [hNdOp] at hOp; injection hOp with hg; subst hg; rfl
                | add u v =>
                    rw [hNdOp] at hOp hOpWS
                    injection hOp with hg; subst hg
                    have ⟨hu, hv⟩ := of_decide_eq_true hOpWS
                    simp only [rawGateDegree, rawDegOfOpRev, hu, hv, ↓reduceIte,
                      hAgree u hu, hAgree v hv]
                | sub u v =>
                    rw [hNdOp] at hOp hOpWS
                    injection hOp with hg; subst hg
                    have ⟨hu, hv⟩ := of_decide_eq_true hOpWS
                    simp only [rawGateDegree, rawDegOfOpRev, hu, hv, ↓reduceIte,
                      hAgree u hu, hAgree v hv]
                | scale _ u =>
                    rw [hNdOp] at hOp hOpWS
                    injection hOp with hg; subst hg
                    have hu : u < degs.size := of_decide_eq_true hOpWS
                    simp only [rawGateDegree, rawDegOfOpRev, hu, ↓reduceIte,
                      hAgree u hu, Nat.max_self]
                | mul u v =>
                    rw [hNdOp] at hOp hOpWS
                    injection hOp with hg; subst hg
                    have ⟨hu, hv⟩ := of_decide_eq_true hOpWS
                    simp only [rawGateDegree, rawDegOfOpRev, hu, hv, ↓reduceIte,
                      hAgree u hu, hAgree v hv]
                | mux _ _ _ =>
                    rw [hNdOp] at hOp; cases hOp
              dsimp only [List.zip_cons_cons, validateCutAssignLoop]
              rw [hRawEq]
              dsimp only
              let dOut := if isCut then 1 else dRaw
              let st' : SweepState :=
                { len := st.len + 1
                  outDegsRev := dOut :: st.outDegsRev
                  maxRawDeg := Nat.max st.maxRawDeg dRaw
                  committedCells := if isCut then st.committedCells + 1 else st.committedCells
                  ok := st.ok && decide (dRaw ≤ maxDeg) }
              change (sweepDagGo maxDeg st' rest bs).ok =
                (if decide (dRaw ≤ maxDeg) then
                  validateCutAssignLoop maxDeg (gsRest.zip bs) (degs.push dOut) else none).isSome
              split
              · rename_i hLe
                refine sweep_agrees maxDeg rest gsRest bs st'
                  (degs.push dOut)
                  (Nat.succ.inj hLen)
                  hRestAlg
                  (by simpa [Array.size_push] using hRestWS)
                  (by simp [st', Array.size_push, hStLen])
                  (by
                    intro i hi
                    simp only [st', Array.size_push] at hi ⊢
                    by_cases hLt : i < degs.size
                    · have hi' : i < (degs.push dOut).size := by simp; omega
                      rw [Array.getElem?_eq_getElem hi', Array.getElem_push_lt hLt,
                          ← Array.getElem?_eq_getElem hLt, hAgree i hLt,
                          revGetD_cons_eq degs.size st.outDegsRev dOut 0 i hLt]
                    · have hEqI : i = degs.size := by omega
                      subst hEqI
                      have hi' : degs.size < (degs.push dOut).size := by simp
                      rw [Array.getElem?_eq_getElem hi', Array.getElem_push_eq,
                          revGetD_cons_top degs.size st.outDegsRev dOut 0])
                  (by simp only [st', hOk, hLe, Bool.and_self])
              · rename_i hLe
                exact sweepDagGo_ok_false_sticky maxDeg rest bs st' (by simp only [st', Bool.eq_false_iff.mpr hLe, Bool.and_false])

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

/-- Exact agreement on arithmetic projections, including degree rejection.
The global checker also enforces scope, erasure, mask and backend pricing. -/
theorem checkCutAssign_agrees_with_stage_validateCutAssign {R : Type} [DecidableEq R]
    (before after : PolDag R) (cert : CutAssignCert) (spec : ProofBackendSpec)
    (algDag : AlgDag) (hAlg : after.toAlgDag? = some algDag) :
    checkCutAssign before after cert spec =
      (before.isWellScoped && after.isWellScoped && (erasePol before == erasePol after) &&
        matchesDagPols after cert && (validateCutAssign algDag cert).isSome &&
        decide (dagBackendCost spec after ≤ dagBackendCost spec before)) := by
  unfold checkCutAssign
  split
  · rename_i hPre
    rw [hPre]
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
          exact sweep_agrees cert.maxDeg after.nodes gs cert.cutMask initSweepState #[]
            hLenEq hGo hNodesWS rfl (fun _ hi => absurd hi (Nat.not_lt_zero _)) rfl
        dsimp only
        rw [← agree]
        cases hOk : (sweepDagChecked after.nodes cert).ok with
        | false => rfl
        | true =>
          obtain ⟨_, _, hd, hc⟩ := sweepDagGo_ok_bounds cert.maxDeg after.nodes
            cert.cutMask initSweepState (Nat.zero_le _) hOk
          unfold dagBackendCost dagCircuitMetrics sweepDagChecked dagMetricsOfSweep
          rw [hd, hc, hMaskEq]
          rfl
  · rename_i hPre
    simp only [Bool.eq_false_iff.mpr hPre, Bool.false_and]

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
    (totalLen : Nat) (revVals : List R) : Nat → List (PolNode R) → List (Nat × R)
  | _, [] => []
  | idx, nd :: rest =>
      let tail := extractCommittedCellsGo C totalLen revVals (idx + 1) rest
      if nd.pol == .pos then (idx, revGetD totalLen revVals idx C.zero) :: tail else tail

@[expose] def extractCommittedCells {R : Type} (C : CommRingModel R)
    (env : Nat → R) (condEnv : Nat → Bool) (d : PolDag R) : List (Nat × R) :=
  let revVals := evalDagRev C env condEnv 0 [] d.nodes
  extractCommittedCellsGo C d.nodes.length revVals 0 d.nodes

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
  unfold checkCutAssign at hCheck
  split at hCheck
  · rename_i hPre
    have ⟨hPre1, hMatch⟩ := Bool.and_eq_true_iff.mp hPre
    have ⟨_, hEraseB⟩ := Bool.and_eq_true_iff.mp hPre1
    have hErase : erasePol before = erasePol after := beq_iff_eq.mp hEraseB
    have hMaskEq : cert.cutMask = polMaskOfDag after := beq_iff_eq.mp hMatch
    have ⟨hOk, hCostB⟩ := Bool.and_eq_true_iff.mp hCheck
    have hCostLe :
        priceMetricsForBackend spec
          (dagMetricsOfSweep (sweepDagChecked after.nodes cert))
          (dagWcet after) ≤
        priceMetricsForBackend spec
          (dagMetricsOfSweep (sweepDagMetricsGo initSweepState before.nodes (polMaskOfDag before)))
          (dagWcet before) := of_decide_eq_true hCostB
    have ⟨hMaxDeg, hPop, hMaxEq, hCellsEq⟩ :=
      sweepDagGo_ok_bounds cert.maxDeg after.nodes cert.cutMask initSweepState (Nat.zero_le _) hOk
    have hMetricsEq :
        dagMetricsOfSweep (sweepDagChecked after.nodes cert) =
        dagCircuitMetrics after := by
      unfold dagCircuitMetrics sweepDagChecked dagMetricsOfSweep
      rw [hMaxEq, hCellsEq, hMaskEq]
    rw [hMetricsEq] at hCostLe
    refine ⟨evalPolDag_of_erasePol_eq C hErase, hMaxDeg, ?_, hCostLe, ?_, ?_⟩
    · unfold cutAssignCells sweepDagChecked
      rw [← popcountBoolList_eq_countP cert.cutMask]
      simpa only [initSweepState, Nat.zero_add] using hPop
    · intro _ _
      rfl
    · intro _ _
      rfl
  · cases hCheck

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
  rbrDelta      := RatBound.zero
  degOut        := Nat.max 1 cert.maxDeg
  backendCostLe := (checkCutAssign_sound C before after cert spec hCheck).2.2.2.1

/-! ## Open compilation to Core

The ambient context contains only external ports. Selector ports carry ring
bits, so muxes are expressions and neither branch duplicates the continuation.
The reverse cut prefix determines the type of every slot in the shared stack.
A cut is read through readCommitted, all other gates through letNeed. -/

namespace Lower
variable (S : AlgSig) (r : S.Regime)

abbrev Port := Bool × Nat

@[expose] def portsOf {R : Type} : PolNodeOp R → List Port
  | .input i => [(false, i)]
  | .mux i _ _ => [(true, i)]
  | _ => []

@[expose] def ports {R : Type} (ns : List (PolNode R)) : List Port :=
  ns.flatMap fun nd => portsOf nd.op

@[expose] def portValue (env : Nat → S.Carrier r) (guard : Nat → Bool) : Port → S.Carrier r
  | (false, i) => env i
  | (true, i) => if guard i then (S.ring r).one else (S.ring r).zero

@[expose] def inputs (ps : List Port) (env : Nat → S.Carrier r) (guard : Nat → Bool) :
    PhiEnv (mkAlgPhiCtx S r ps.length) :=
  buildAlgPhiEnv S r (fun i => portValue S r env guard (listGetD ps i (false, 0))) ps.length 0

@[expose] def stack : List Bool → List (BindEntry S)
  | [] => []
  | b :: bs => ⟨if b then .downPos (.alg r) else .alg r, .omega, .pub⟩ :: stack bs

@[expose] def unused : (bs : List Bool) → UnusedCtx (stack S r bs)
  | [] => .nil
  | _ :: bs => .cons rfl (unused bs)

@[expose] def share : (bs : List Bool) →
    SplitCtx (stack S r bs) (stack S r bs) (stack S r bs)
  | [] => .nil
  | _ :: bs => .cons (by decide) (by decide) (share bs)

private theorem share_eq : (bs : List Bool) → (δ : DeltaEnv (stack S r bs)) →
    splitDeltaEnv (share S r bs) δ = (δ, δ)
  | [], .nil => rfl
  | b :: bs, .cons v δ => by
    change (let (δ₁, δ₂) := splitDeltaEnv (share S r bs) δ
            (DeltaEnv.cons v δ₁, DeltaEnv.cons v δ₂)) = (DeltaEnv.cons v δ, DeltaEnv.cons v δ)
    rw [share_eq bs δ]

abbrev Wire (ps : List Port) (bs : List Bool) :=
  Expr S (mkAlgPhiCtx S r ps.length) (stack S r bs) (.alg r) .pub

@[expose] def port (ps : List Port) (bs : List Bool) (key : Port) : Wire S r ps bs :=
  match nthAlgPhiVar S r ps.length (ps.idxOf key) with
  | some v => .phiVar v (unused S r bs)
  | none => .litAlg r (S.ring r).zero (unused S r bs)

private theorem listGetD_idxOf {ps : List Port} {key : Port} (h : key ∈ ps) :
    listGetD ps (ps.idxOf key) (false, 0) = key := by
  induction ps with
  | nil => contradiction
  | cons x xs ih =>
    by_cases he : x = key
    · subst x
      simp [listGetD]
    · have hn : (x == key) = false := beq_eq_false_iff_ne.mpr he
      simp only [List.idxOf_cons, hn, Bool.false_eq_true, ↓reduceIte, listGetD]
      exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm he))

private theorem port_eval (ps : List Port) (bs : List Bool) (env : Nat → S.Carrier r)
    (guard : Nat → Bool) (δ : DeltaEnv (stack S r bs)) (key : Port) (h : key ∈ ps) :
    evalExpr (inputs S r ps env guard) δ (port S r ps bs key) = portValue S r env guard key := by
  obtain ⟨v, hv, he⟩ := lookupPhi_nthAlgPhiVar S r
    (fun i => portValue S r env guard (listGetD ps i (false, 0)))
    ps.length (ps.idxOf key) 0 (List.idxOf_lt_length_iff.mpr h)
  simp only [inputs, port, hv, evalExpr, he, Nat.zero_add, listGetD_idxOf h]
  rfl

abbrev Ref (bs : List Bool) :=
  DeltaVar (stack S r bs) (.alg r) .pub ⊕ DeltaVar (stack S r bs) (.downPos (.alg r)) .pub

@[expose] def refAt : (bs : List Bool) → Nat → Option (Ref S r bs)
  | [], _ => none
  | false :: bs, 0 => some (.inl (.here rfl rfl (unused S r bs)))
  | true :: bs, 0 => some (.inr (.here rfl rfl (unused S r bs)))
  | _ :: bs, i+1 => (refAt bs i).map (Sum.map (DeltaVar.there rfl) (DeltaVar.there rfl))

@[expose] def readAt (ps : List Port) (bs : List Bool) (i : Nat) : Wire S r ps bs :=
  match refAt S r bs i with
  | some (.inl v) => .deltaVar v
  | some (.inr v) => .readCommitted (.deltaVar v)
  | none => .litAlg r (S.ring r).zero (unused S r bs)

@[expose] def values : (bs : List Bool) → DeltaEnv (stack S r bs) → List (S.Carrier r)
  | [], .nil => []
  | false :: bs, .cons v δ => v :: values bs δ
  | true :: bs, .cons v δ => (show CommittedCell (S.Carrier r) from v).val :: values bs δ

private theorem readAt_eval (ps : List Port) (φ : PhiEnv (mkAlgPhiCtx S r ps.length)) :
    (bs : List Bool) → (δ : DeltaEnv (stack S r bs)) → (i : Nat) →
    evalExpr φ δ (readAt S r ps bs i) = listGetD (values S r bs δ) i (S.ring r).zero
  | [], .nil, _ => rfl
  | false :: _, .cons _ _, 0 => rfl
  | true :: _, .cons _ _, 0 => rfl
  | b :: bs, .cons v δ, i+1 => by
    rw [show listGetD (values S r (b :: bs) (.cons v δ)) (i+1) (S.ring r).zero =
          listGetD (values S r bs δ) i (S.ring r).zero from by cases b <;> rfl,
        ← readAt_eval ps φ bs δ i]
    unfold readAt
    simp only [refAt]
    cases refAt S r bs i with
    | none => rfl
    | some x => cases x <;> rfl

@[expose] def wire (ps : List Port) (bs : List Bool) (i : Nat) : Wire S r ps bs :=
  if i < bs.length then readAt S r ps bs (bs.length - 1 - i)
  else .litAlg r (S.ring r).zero (unused S r bs)

private theorem wire_eval (ps : List Port) (bs : List Bool)
    (φ : PhiEnv (mkAlgPhiCtx S r ps.length)) (δ : DeltaEnv (stack S r bs)) (i : Nat) :
    evalExpr φ δ (wire S r ps bs i) = revGetD bs.length (values S r bs δ) i (S.ring r).zero := by
  unfold wire revGetD
  split
  · exact readAt_eval S r ps φ bs δ _
  · rfl

@[expose] def gate (ps : List Port) (bs : List Bool) (op : PolNodeOp (S.Carrier r)) :
    Wire S r ps bs :=
  let w := wire S r ps bs
  let sp := share S r bs
  match op with
  | .input i => port S r ps bs (false, i)
  | .const c => .litAlg r c (unused S r bs)
  | .add i j => .algBin .add sp (w i) (w j)
  | .sub i j => .algBin .sub sp (w i) (w j)
  | .mul i j => .algBin .mul sp (w i) (w j)
  | .scale c i => .algScale c (w i)
  | .mux k i j => .algBin .add sp (w j)
      (.algBin .mul sp (port S r ps bs (true, k)) (.algBin .sub sp (w i) (w j)))

private theorem gate_eval (ps : List Port) (bs : List Bool) (env : Nat → S.Carrier r)
    (guard : Nat → Bool) (δ : DeltaEnv (stack S r bs)) (op : PolNodeOp (S.Carrier r))
    (h : ∀ k ∈ portsOf op, k ∈ ps) :
    evalExpr (inputs S r ps env guard) δ (gate S r ps bs op) =
      evalNodeOp (S.ring r) env guard
        (fun i => revGetD bs.length (values S r bs δ) i (S.ring r).zero) op := by
  cases op with
  | input i => exact port_eval S r ps bs env guard δ (false, i) (h _ (.head _))
  | mux k i j =>
    simp only [gate, evalExpr, share_eq, evalAlgBin, wire_eval, evalNodeOp,
      port_eval S r ps bs env guard δ (true, k) (h _ (.head _)), portValue]
    cases guard k
    · simp only [Bool.false_eq_true, ↓reduceIte, (S.ring r).zero_mul, (S.ring r).add_zero]
      rfl
    · simp only [↓reduceIte, (S.ring r).one_mul]
      rw [(S.ring r).add_comm, (S.ring r).add_assoc, (S.ring r).add_left_neg, (S.ring r).add_zero]
  | _ => simp only [gate, evalExpr, share_eq, evalAlgBin, wire_eval, evalNodeOp] <;> rfl

/-- Right-nested products preserve the full output list, including repeated indices. -/
@[expose] def resultTy : List Nat → Ty S
  | [] => .unit
  | _ :: os => .prod (.alg r) (resultTy os)

@[expose] def unpack : (os : List Nat) → (resultTy S r os).denote → List (S.Carrier r)
  | [], _ => []
  | _ :: os, x => x.1 :: unpack os x.2

@[expose] def outputs (ps : List Port) (bs : List Bool) :
    (os : List Nat) → Expr S (mkAlgPhiCtx S r ps.length) (stack S r bs) (resultTy S r os) .pub
  | [] => .litUnit (unused S r bs)
  | i :: os => .pair (share S r bs) (wire S r ps bs i) (outputs ps bs os)

private theorem outputs_eval (ps : List Port) (bs : List Bool)
    (φ : PhiEnv (mkAlgPhiCtx S r ps.length)) (δ : DeltaEnv (stack S r bs)) :
    (os : List Nat) → unpack S r os (evalExpr φ δ (outputs S r ps bs os)) =
      os.map (fun i => revGetD bs.length (values S r bs δ) i (S.ring r).zero)
  | [] => rfl
  | _ :: os => by
    simp only [outputs, evalExpr, share_eq, unpack, wire_eval, outputs_eval ps bs φ δ os, List.map]

@[expose] def emit (ps : List Port) (os : List Nat) (phase : Nat) :
    (ns : List (PolNode (S.Carrier r))) → List Bool → (bs : List Bool) →
    Term S (mkAlgPhiCtx S r ps.length) (stack S r bs) phase phase (resultTy S r os) .pub
  | [], _, bs => .ret (Nat.le_refl _) (outputs S r ps bs os)
  | nd :: ns, mask, bs =>
    let rhs := gate S r ps bs nd.op
    if mask.headD false then
      .shiftCommit .localProver (UInt64.ofNat bs.length) .omega ⟨by decide, by decide⟩
        (share S r bs) rhs (emit ps os phase ns mask.tail (true :: bs))
    else
      .letNeed .omega ⟨by decide, by decide⟩
        (share S r bs) rhs (emit ps os phase ns mask.tail (false :: bs))

private theorem emit_cells (ps : List Port) (os : List Nat) (phase : Nat) :
    (ns : List (PolNode (S.Carrier r))) → (mask bs : List Bool) → ns.length = mask.length →
    (pd dd : List Nat) →
    (costStaticCircuitEnv pd dd (emit S r ps os phase ns mask bs)).committedCells =
      popcountBoolList mask
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => by cases h
  | _ :: ns, b :: mask, bs, h, pd, dd => by
    cases b <;> simp only [emit, List.headD, List.tail, Bool.false_eq_true, ↓reduceIte,
      costStaticCircuitEnv, CircuitMetrics.seq, CircuitMetrics.zero, popcountBoolList] <;>
      exact congrArg (Nat.add _) (emit_cells ps os phase ns mask _ (Nat.succ.inj h) pd _)

private theorem emit_eval (ps : List Port) (os : List Nat) (phase : Nat)
    (env : Nat → S.Carrier r) (guard : Nat → Bool) :
    (ns : List (PolNode (S.Carrier r))) → (mask bs : List Bool) →
    (∀ k ∈ ports ns, k ∈ ps) → (δ : DeltaEnv (stack S r bs)) → (st : MachineState) →
    (outcomeVal (evalSem (inputs S r ps env guard) δ st
      (emit S r ps os phase ns mask bs)).1).map (unpack S r os) =
    some (os.map (fun i => revGetD (bs.length + ns.length)
      (evalDagRev (S.ring r) env guard bs.length (values S r bs δ) ns) i (S.ring r).zero))
  | [], _, bs, _, δ, _ => by
    exact congrArg some (outputs_eval S r ps bs (inputs S r ps env guard) δ os)
  | nd :: ns, mask, bs, h, δ, st => by
    have hOp : ∀ k ∈ portsOf nd.op, k ∈ ps := fun k hk => h k (List.mem_append_left _ hk)
    have ht : ∀ k ∈ ports ns, k ∈ ps := fun k hk => h k (List.mem_append_right _ hk)
    have hn : bs.length + (ns.length + 1) = bs.length + 1 + ns.length :=
      by rw [← Nat.add_assoc, Nat.add_right_comm]
    cases hb : mask.headD false <;>
      simp only [emit, hb, Bool.false_eq_true, ↓reduceIte, evalSem, share_eq,
        gate_eval S r ps bs env guard δ nd.op hOp, evalDagRev, List.length_cons, hn] <;>
      first | exact emit_eval ps os phase env guard ns mask.tail (false :: bs) ht _ _
            | exact emit_eval ps os phase env guard ns mask.tail (true :: bs) ht _ _

end Lower

open Lower

/-- Compile once, with open ring inputs and selectors supplied by Lower.inputs. -/
@[expose] def lowerCutAssign (S : AlgSig) (r : S.Regime) (phase : Nat)
    (d : PolDag (S.Carrier r)) (cert : CutAssignCert) :
    Term S (mkAlgPhiCtx S r (ports d.nodes).length) [] phase phase (resultTy S r d.outputs) .pub :=
  emit S r (ports d.nodes) d.outputs phase d.nodes cert.cutMask []

theorem lowerCutAssign_evalSem (S : AlgSig) (r : S.Regime) (phase : Nat)
    (d : PolDag (S.Carrier r)) (cert : CutAssignCert)
    (env : Nat → S.Carrier r) (guard : Nat → Bool) (st : MachineState) :
    (outcomeVal (evalSem (inputs S r (ports d.nodes) env guard) .nil st
      (lowerCutAssign S r phase d cert)).1).map (unpack S r d.outputs) =
        some (evalPolDag (S.ring r) env guard d) := by
  have h := emit_eval S r (ports d.nodes) d.outputs phase env guard d.nodes cert.cutMask []
    (fun _ hk => hk) .nil st
  simp only [List.length_nil, Nat.zero_add, values] at h
  exact h

theorem lowerCutAssign_committedCells (S : AlgSig) (r : S.Regime) (phase : Nat)
    (d : PolDag (S.Carrier r)) (cert : CutAssignCert) (h : d.nodes.length = cert.cutMask.length) :
    (costStaticCircuit (lowerCutAssign S r phase d cert)).committedCells = cert.cutMask.countP id := by
  rw [← popcountBoolList_eq_countP]
  exact emit_cells S r _ _ phase d.nodes cert.cutMask [] h _ _

theorem checkCutAssign_lower_sound (S : AlgSig) (r : S.Regime) [DecidableEq (S.Carrier r)]
    (phase : Nat) (before after : PolDag (S.Carrier r)) (cert : CutAssignCert)
    (spec : ProofBackendSpec) (ok : checkCutAssign before after cert spec = true) :
    (costStaticCircuit (lowerCutAssign S r phase after cert)).committedCells = cert.cutMask.countP id ∧
    ∀ env guard st, (outcomeVal (evalSem (inputs S r (ports after.nodes) env guard) .nil st
      (lowerCutAssign S r phase after cert)).1).map (unpack S r after.outputs) =
        some (evalPolDag (S.ring r) env guard before) := by
  refine ⟨lowerCutAssign_committedCells S r phase after cert ?_, ?_⟩
  · unfold checkCutAssign at ok
    split at ok
    · rename_i pre
      have hm : cert.cutMask = polMaskOfDag after := beq_iff_eq.mp (Bool.and_eq_true_iff.mp pre).2
      rw [hm, polMaskOfDag, List.length_map]
    · cases ok
  · intro env guard st
    rw [lowerCutAssign_evalSem, (checkCutAssign_sound (S.ring r) before after cert spec ok).1]

/-! ## 5. Closed 0-Binder Gate-4 Inhabitedness Witnesses (`aurora-lint` Gate 4) -/

/-- Closed 0-binder inhabitedness witness for `ValidCutDagWit`. -/
theorem cutAssign_predicates_witnessed :
    ValidCutDagWit intRingModel { nodes := [], outputs := [] } (fun _ => 0, fun _ => false, []) :=
  rfl

end Aurora.Rewrite.CutAssign

end
