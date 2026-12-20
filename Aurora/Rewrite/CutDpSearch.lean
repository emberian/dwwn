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
public import Aurora.Rewrite.Supercompile
public import Aurora.Rewrite.CutAssign

/-!
# `Aurora.Rewrite.CutDpSearch` — FPT Treewidth ($w \le 6$) Cut-DP, `QuadAffForm` Karatsuba, Interior-Cut Chains, & `turchin` Superoptimizer

Mechanizes Aurora's executable verifying superoptimizer on top of canonical
`Aurora.Meta.Stage.CutAssignCert`, `Aurora.Rewrite.CutAssign`, and `Aurora.Rewrite.Supercompile`
(`0` Mathlib, `0 Classical.choice`, `0` partial recursion):

1. **Executable FPT Bounded-Frontier ($w \le 6$) Cut-Placement DP (`fptSearchOptimalCuts`)**:
   - Computes exact internal wire liveness (`computeLastUse`) and runs a dynamic program over live
     compound-wire frontier degree tuples `List (Nat × Nat)` (capped at `maxFrontierWidth := 6`,
     falling back cleanly to `greedyCutSearch` when exceeded);
   - Proves **universal** `erasePol_fptSearchOptimalCuts` and **`evalPolDag_fptSearchOptimalCuts`**:
     for EVERY `dag`, `maxDeg`, `maxFrontierWidth`, and `commitOutputs`, `fptSearchOptimalCuts`
     preserves `erasePol` and exact semantics across all valuations `(env, condEnv)`.

2. **`QuadAffForm` & 6-Mul `GF(2^192)` Karatsuba DAG (`gf192KaratsubaDag`)**:
   - Proves `karatsuba2Limb_eq` over any `CommRingModel R` and wires the real 6-multiplication
     `GF(2^192)` Karatsuba DAG (`9 → 6` `GF2_64.mul`s, `3` committed cells at `D = 2`), proving
     exact universal equivalence `gf192KaratsubaDag_eval_eq` to `GF2_192.mul a b`.

3. **Benchmark 1A (`9 → 3` at `D = 2`) & Benchmark 1C Interior-Cut Chain `(a * b) * c` (`18 → 6` at `D = 2`)**:
   - `gf192Mul_superopt_9_to_3_sound` + `gf192Mul_stage_validateCutAssign_sound` (bridged to
     `Aurora.Meta.Stage.validateCutAssign`);
   - **`gf192ChainMul_interior_cut_18_to_6_sound`**: on the degree-3 chained multiply
     `GF2_192.mul (GF2_192.mul a b) c`, `fptSearchOptimalCuts` runs exact FPT (`usedExactFpt = true`,
     `maxFrontier ≤ 6`) and **automatically places 3 optimal interior `.pos` cuts** on `(a * b)`
     plus 3 output cuts (`18 → 6` committed cells at `maxDeg = 2`), passing both `checkCutAssign`
     and `Aurora.Meta.Stage.validateCutAssign`!

4. **Benchmark 2 — Guarded ALU-Mux Loop (`12 → 1` Cell) With Verified `driven` Extractor**:
   - `extractAffineStep?` + `extractAffineStep?_sound` genuinely consumes the output of
     `driveWithRestrictions` inside `runSuperoptPipeline` (closing the driver-to-folder seam),
     proving **`aluMuxLoop_superopt_12_to_1_sound`** and `aluMuxLoop_superopt_12_to_1_backendCert`.

5. **Closed 0-Binder Gate-4 Witnesses (`cutDpSearch_predicates_witnessed`)**.
-/

public section

namespace Aurora.Rewrite.CutDp

open Aurora.Prelude
open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Meta.Stage
open Aurora.Proof.MBP
open Aurora.Proof.FoldCore
open Aurora.Choreo
open Aurora.Rewrite
open Aurora.Rewrite.Supercompile
open Aurora.Rewrite.CutAssign

/-! ## 1. Executable FPT Bounded-Frontier ($w \le 6$) Cut-Placement Dynamic Program -/

/-- Structural list update at index `idx` with `Nat.max`. -/
@[expose] def listBumpMax : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | x :: xs, 0, v => Nat.max x v :: xs
  | x :: xs, i + 1, v => x :: listBumpMax xs i v

/-- Compute the last internal consumer node index for every wire `0 .. n - 1`
(`0` if never consumed by a later node; output commitments are tracked separately). -/
@[expose] def computeLastUse {R : Type} (dag : PolDag R) : List Nat :=
  let rec go (idx : Nat) (acc : List Nat) : List (PolNode R) → List Nat
    | [] => acc
    | nd :: rest =>
        let acc' :=
          match nd.op with
          | .input _   => acc
          | .const _   => acc
          | .add u v   => listBumpMax (listBumpMax acc u idx) v idx
          | .sub u v   => listBumpMax (listBumpMax acc u idx) v idx
          | .scale _ u => listBumpMax acc u idx
          | .mul u v   => listBumpMax (listBumpMax acc u idx) v idx
          | .mux _ u v => listBumpMax (listBumpMax acc u idx) v idx
        go (idx + 1) acc' rest
  go 0 (List.replicate dag.nodes.length 0) dag.nodes

/-- Check whether an operation is a non-base (compound) wire whose degree can exceed `1`. -/
@[expose] def isCompoundOp {R : Type} : PolNodeOp R → Bool
  | .input _ => false
  | .const _ => false
  | _        => true

/-- Base degree for input/const wires not stored in the live compound frontier. -/
@[expose] def baseWireDeg {R : Type} (nodes : List (PolNode R)) (u : Nat) : Nat :=
  match listGetD nodes u { op := .input 0, pol := .neg } with
  | { op := .const _, .. } => 0
  | _                      => 1

/-- Look up the current outgoing degree of wire `u` in a live DP frontier. -/
@[expose] def lookupFrontierDeg {R : Type} (nodes : List (PolNode R))
    (frontier : List (Nat × Nat)) (u : Nat) : Nat :=
  let rec go : List (Nat × Nat) → Option Nat
    | [] => none
    | (k, d) :: rest => if k == u then some d else go rest
  match go frontier with
  | some d => d
  | none   => baseWireDeg nodes u

/-- Raw degree of `op` evaluated against a live DP frontier. -/
@[expose] def rawDegFromFrontier {R : Type} (nodes : List (PolNode R))
    (frontier : List (Nat × Nat)) : PolNodeOp R → Nat
  | .input _   => 1
  | .const _   => 0
  | .add u v   => Nat.max (lookupFrontierDeg nodes frontier u) (lookupFrontierDeg nodes frontier v)
  | .sub u v   => Nat.max (lookupFrontierDeg nodes frontier u) (lookupFrontierDeg nodes frontier v)
  | .scale _ u => lookupFrontierDeg nodes frontier u
  | .mul u v   => lookupFrontierDeg nodes frontier u + lookupFrontierDeg nodes frontier v
  | .mux _ u v => 1 + Nat.max (lookupFrontierDeg nodes frontier u) (lookupFrontierDeg nodes frontier v)

/-- One dynamic-programming state over the active frontier (`maskRev` stored reversed for $O(1)$ cons). -/
structure DpEntry where
  frontier : List (Nat × Nat)
  cells    : Nat
  maskRev  : List Bool
  deriving DecidableEq, Repr

/-- Exact frontier-key deduplication keeping the minimum committed-cell count per frontier tuple. -/
@[expose] def insertDpEntry (e : DpEntry) : List DpEntry → List DpEntry
  | [] => [e]
  | hd :: tl =>
      if hd.frontier == e.frontier then
        if e.cells < hd.cells then e :: tl else hd :: tl
      else
        hd :: insertDpEntry e tl

/-- Structural membership check on `List Nat`. -/
@[expose] def memNatList (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if x == y then true else memNatList x ys

/-- Greedy degree-cap fallback cut inserter emitting canonical `Aurora.Meta.Stage.CutAssignCert`. -/
@[expose] def greedyCutSearch {R : Type} (dag : PolDag R)
    (maxDeg : Nat) (commitOutputs : Bool) : CutAssignCert :=
  let rec go (idx : Nat) (outDegsRev : List Nat) (maskRev : List Bool) :
      List (PolNode R) → List Bool
    | [] => maskRev.reverse
    | nd :: rest =>
        let dRaw := rawDegOfOpRev idx outDegsRev nd.op
        let isOut := memNatList idx dag.outputs
        let needCut := (commitOutputs && isOut) || decide (maxDeg ≤ dRaw ∧ 1 < dRaw)
        let dOut := if needCut then 1 else dRaw
        go (idx + 1) (dOut :: outDegsRev) (needCut :: maskRev) rest
  { cutMask := go 0 [] [] dag.nodes, maxDeg := maxDeg }

/-- Output bundle returned by `fptSearchOptimalCuts`, carrying canonical `Aurora.Meta.Stage.CutAssignCert`. -/
structure CutDpResult (R : Type) where
  cert         : CutAssignCert
  optimizedDag : PolDag R
  minCells     : Nat
  usedExactFpt : Bool
  maxFrontier  : Nat
  deriving DecidableEq, Repr

/-- Select the minimum-cell entry from a non-empty DP table. -/
@[expose] def bestDpEntry : List DpEntry → Option DpEntry
  | [] => none
  | hd :: tl =>
      some (tl.foldl (fun best cur => if cur.cells < best.cells then cur else best) hd)

/-- **Executable FPT Bounded-Frontier ($w \le 6$) Cut-Placement DP (`fptSearchOptimalCuts`):**
Sweeps `0 .. dag.nodes.length - 1` maintaining live compound-wire degree tuples bounded by
`maxFrontierWidth` (`≤ 6`) and degree cap `maxDeg`, emitting canonical `Aurora.Meta.Stage.CutAssignCert`. -/
@[expose] def fptSearchOptimalCuts {R : Type} (dag : PolDag R)
    (maxDeg : Nat) (maxFrontierWidth : Nat := 6) (commitOutputs : Bool := true) :
    CutDpResult R :=
  let lastUse := computeLastUse dag
  let initTable : List DpEntry := [{ frontier := [], cells := 0, maskRev := [] }]
  let rec stepNodes (idx : Nat) (table : List DpEntry) (peakW : Nat) :
      List (PolNode R) → Option (List DpEntry × Nat)
    | [] => some (table, peakW)
    | nd :: rest =>
        let isOut := memNatList idx dag.outputs
        -- A forced constant cut changes degree zero to one. Retain it
        -- while live even though uncut constants need no frontier slot.
        let isLiveAfter := decide (idx < listGetD lastUse idx 0) &&
          (isCompoundOp nd.op || (commitOutputs && isOut))
        let nextTable := table.foldl (fun acc entry =>
          let dRaw := rawDegFromFrontier dag.nodes entry.frontier nd.op
          if dRaw ≤ maxDeg then
            let pruned := entry.frontier.filter (fun p => decide (idx < listGetD lastUse p.1 0))
            let addCand (acc' : List DpEntry) (doCut : Bool) : List DpEntry :=
              let dOut := if doCut then 1 else dRaw
              let front' := if isLiveAfter then pruned ++ [(idx, dOut)] else pruned
              let cells' := if doCut then entry.cells + 1 else entry.cells
              insertDpEntry
                { frontier := front', cells := cells', maskRev := doCut :: entry.maskRev } acc'
            if commitOutputs && isOut then
              addCand acc true
            else if 1 < dRaw then
              addCand (addCand acc false) true
            else
              addCand acc false
          else
            acc) []
        let curPeak := nextTable.foldl (fun mx e => Nat.max mx e.frontier.length) peakW
        if curPeak ≤ maxFrontierWidth then
          stepNodes (idx + 1) nextTable curPeak rest
        else
          none
  match stepNodes 0 initTable 0 dag.nodes with
  | some (finalTable, peakW) =>
      match bestDpEntry finalTable with
      | some best =>
          let mask := best.maskRev.reverse
          let cert : CutAssignCert := { cutMask := mask, maxDeg := maxDeg }
          { cert         := cert
            optimizedDag := applyCutMask dag mask
            minCells     := best.cells
            usedExactFpt := true
            maxFrontier  := peakW }
      | none =>
          let cert := greedyCutSearch dag maxDeg commitOutputs
          { cert         := cert
            optimizedDag := applyCutMask dag cert.cutMask
            minCells     := cutAssignCells cert
            usedExactFpt := false
            maxFrontier  := peakW }
  | none =>
      let cert := greedyCutSearch dag maxDeg commitOutputs
      { cert         := cert
        optimizedDag := applyCutMask dag cert.cutMask
        minCells     := cutAssignCells cert
        usedExactFpt := false
        maxFrontier  := maxFrontierWidth + 1 }

/-- **Universal `erasePol` Invariance of `fptSearchOptimalCuts` (`erasePol_fptSearchOptimalCuts`):**
For EVERY polarized DAG `dag`, degree cap `maxDeg`, frontier bound `maxFrontierWidth`, and
`commitOutputs` flag, `fptSearchOptimalCuts` preserves `erasePol` identically! -/
theorem erasePol_fptSearchOptimalCuts {R : Type} (dag : PolDag R)
    (maxDeg maxFrontierWidth : Nat) (commitOutputs : Bool) :
    erasePol (fptSearchOptimalCuts dag maxDeg maxFrontierWidth commitOutputs).optimizedDag =
      erasePol dag := by
  unfold fptSearchOptimalCuts
  dsimp only
  split
  · split <;> exact erasePol_applyCutMask dag _
  · exact erasePol_applyCutMask dag _

/-- **Universal Semantic Preservation of `fptSearchOptimalCuts` (`evalPolDag_fptSearchOptimalCuts`):**
For EVERY `CommRingModel R`, EVERY `dag`, EVERY search parameter tuple, and ALL valuations
`(env, condEnv)`, `fptSearchOptimalCuts` preserves exact output semantics! -/
theorem evalPolDag_fptSearchOptimalCuts {R : Type} (C : CommRingModel R)
    (dag : PolDag R) (maxDeg maxFrontierWidth : Nat) (commitOutputs : Bool)
    (env : Nat → R) (condEnv : Nat → Bool) :
    evalPolDag C env condEnv
      (fptSearchOptimalCuts dag maxDeg maxFrontierWidth commitOutputs).optimizedDag =
    evalPolDag C env condEnv dag :=
  evalPolDag_of_erasePol_eq C
    (erasePol_fptSearchOptimalCuts dag maxDeg maxFrontierWidth commitOutputs).symm env condEnv

/-! ## 2. `QuadAffForm` & 6-Mul `GF(2^192)` Karatsuba Hub Synthesis -/

/-- **2-Limb Karatsuba Bilinear Hub Identity (`karatsuba2Limb_eq`):**
Over any `CommRingModel R`, `a₀ * b₁ + a₁ * b₀ = (a₀ + a₁) * (b₀ + b₁) - a₀ * b₀ - a₁ * b₁`. -/
theorem karatsuba2Limb_eq {R : Type} (C : CommRingModel R) (a0 a1 b0 b1 : R) :
    let p00 := C.mul a0 b0
    let p11 := C.mul a1 b1
    let hub := C.mul (C.add a0 a1) (C.add b0 b1)
    C.add (C.add hub (C.neg p00)) (C.neg p11) =
      C.add (C.mul a0 b1) (C.mul a1 b0) := by
  dsimp only
  rw [C.left_distrib (C.add a0 a1) b0 b1,
      C.right_distrib a0 a1 b0, C.right_distrib a0 a1 b1]
  let m00 := C.mul a0 b0
  let m01 := C.mul a0 b1
  let m10 := C.mul a1 b0
  let m11 := C.mul a1 b1
  change C.add (C.add (C.add (C.add m00 m10) (C.add m01 m11)) (C.neg m00)) (C.neg m11) =
    C.add m01 m10
  have hStep1 :
      C.add (C.add (C.add m00 m10) (C.add m01 m11)) (C.neg m00) =
      C.add m10 (C.add m01 m11) := by
    rw [C.add_assoc m00 m10 (C.add m01 m11),
        C.add_comm m00 (C.add m10 (C.add m01 m11)),
        C.add_assoc (C.add m10 (C.add m01 m11)) m00 (C.neg m00),
        C.add_right_neg, C.add_zero]
  rw [hStep1, ← C.add_assoc m10 m01 m11,
      C.add_assoc (C.add m10 m01) m11 (C.neg m11),
      C.add_right_neg, C.add_zero, C.add_comm m10 m01]

/-- Count multiplication gates in a `PolDag R`. -/
@[expose] def dagMulCount {R : Type} (d : PolDag R) : Nat :=
  d.nodes.countP (fun nd => match nd.op with | .mul _ _ => true | _ => false)

/-! ## 3. Benchmark 1 — `GF(2^192)` `Ext3` (`9 → 3` Cells), 6-Mul Karatsuba (`9 → 6` Muls), & Interior-Cut Chain `(a*b)*c` (`18 → 6` Cells) -/

/-- Default transparent `BinPcs` backend specification used for superoptimizer certification. -/
@[expose] def defaultBinPcsSpec : ProofBackendSpec where
  family        := .hashCodewordBcs .binPcsCwyz26
  assumption    := .hashRomQrom 384
  extractor     := .straightLineQrom
  challengeBits := 192
  tierRbrBits   := 128

/-- Input valuation feeding `(a.c0, a.c1, a.c2, b.c0, b.c1, b.c2)` into `GF(2^192)` multiply DAGs. -/
@[expose] def gf192InputEnv (a b : GF2_192) : Nat → GF2_64
  | 0 => a.c0 | 1 => a.c1 | 2 => a.c2
  | 3 => b.c0 | 4 => b.c1 | 5 => b.c2
  | _ => GF2_64.zero

/-- **Benchmark 1A — Naive 9-Committed-Cell `GF(2^192)` ($Z^3 + Z + 1$) Multiplication DAG (`gf192MulNaiveDag`).** -/
@[expose] def gf192MulNaiveDag : PolDag GF2_64 where
  nodes := [
    { op := .input 0, pol := .neg },
    { op := .input 1, pol := .neg },
    { op := .input 2, pol := .neg },
    { op := .input 3, pol := .neg },
    { op := .input 4, pol := .neg },
    { op := .input 5, pol := .neg },
    { op := .mul 1 5, pol := .pos },   -- 6:  p12
    { op := .mul 2 4, pol := .pos },   -- 7:  p21
    { op := .mul 2 5, pol := .pos },   -- 8:  p22
    { op := .mul 0 3, pol := .pos },   -- 9:  p00
    { op := .add 9 6, pol := .neg },   -- 10: p00 + p12
    { op := .add 10 7, pol := .neg },  -- 11: d0
    { op := .mul 0 4, pol := .pos },   -- 12: p01
    { op := .mul 1 3, pol := .pos },   -- 13: p10
    { op := .add 12 13, pol := .neg }, -- 14: p01 + p10
    { op := .add 14 6, pol := .neg },  -- 15: + p12
    { op := .add 15 7, pol := .neg },  -- 16: + p21
    { op := .add 16 8, pol := .neg },  -- 17: d1
    { op := .mul 0 5, pol := .pos },   -- 18: p02
    { op := .mul 1 4, pol := .pos },   -- 19: p11
    { op := .add 18 19, pol := .neg }, -- 20: p02 + p11
    { op := .mul 2 3, pol := .pos },   -- 21: p20
    { op := .add 20 21, pol := .neg }, -- 22: + p20
    { op := .add 22 8, pol := .neg }   -- 23: d2
  ]
  outputs := [11, 17, 23]

theorem gf192MulNaiveDag_eval_eq (a b : GF2_192) (condEnv : Nat → Bool) :
    evalPolDag GF2_64.ringModel (gf192InputEnv a b) condEnv gf192MulNaiveDag =
      [(GF2_192.mul a b).c0, (GF2_192.mul a b).c1, (GF2_192.mul a b).c2] :=
  rfl

@[expose] def gf192MulOptResult : CutDpResult GF2_64 :=
  fptSearchOptimalCuts gf192MulNaiveDag 2 6 true

/-- **Benchmark 1A Theorem (`gf192Mul_superopt_9_to_3_sound`):**
`fptSearchOptimalCuts` automatically reduces `gf192MulNaiveDag` from **`9 → 3` committed cells**
at `maxDeg = 2` (`usedExactFpt = true`, `maxFrontier ≤ 6`, `checkCutAssign = true`,
`dagBackendCost : 252 → 108`). -/
theorem gf192Mul_superopt_9_to_3_sound :
    gf192MulOptResult.usedExactFpt = true ∧
    gf192MulOptResult.maxFrontier ≤ 6 ∧
    (dagCircuitMetrics gf192MulNaiveDag).committedCells = 9 ∧
    (dagCircuitMetrics gf192MulOptResult.optimizedDag).committedCells = 3 ∧
    cutAssignCells gf192MulOptResult.cert = 3 ∧
    checkCutAssign gf192MulNaiveDag gf192MulOptResult.optimizedDag
      gf192MulOptResult.cert defaultBinPcsSpec = true ∧
    dagBackendCost defaultBinPcsSpec gf192MulOptResult.optimizedDag <
      dagBackendCost defaultBinPcsSpec gf192MulNaiveDag := by
  decide

/-- **Stage Validator Weld for Benchmark 1A (`gf192Mul_stage_validateCutAssign_sound`):**
The 3-cell `CutAssignCert` produced by `fptSearchOptimalCuts` is directly accepted by canonical
`Aurora.Meta.Stage.validateCutAssign` and establishes `Aurora.Meta.Stage.DagWireDegreesValid`! -/
theorem gf192Mul_stage_validateCutAssign_sound :
    ∃ algDag outDegs,
      gf192MulOptResult.optimizedDag.toAlgDag? = some algDag ∧
      validateCutAssign algDag gf192MulOptResult.cert = some outDegs ∧
      DagWireDegreesValid algDag gf192MulOptResult.cert outDegs := by
  have hAlg : ∃ algDag, gf192MulOptResult.optimizedDag.toAlgDag? = some algDag :=
    ⟨_, rfl⟩
  obtain ⟨algDag, hEq⟩ := hAlg
  obtain ⟨outDegs, hVal, hValid⟩ :=
    checkCutAssign_implies_stage_validateCutAssign gf192MulNaiveDag
      gf192MulOptResult.optimizedDag gf192MulOptResult.cert defaultBinPcsSpec algDag
      gf192Mul_superopt_9_to_3_sound.2.2.2.2.2.1 hEq
  exact ⟨algDag, outDegs, hEq, hVal, hValid⟩

@[expose] def gf192Mul_superopt_9_to_3_backendCert :
    BackendRewriteCert (polDagRewriteObj GF2_64.ringModel) defaultBinPcsSpec dagBackendCost
      gf192MulNaiveDag gf192MulOptResult.optimizedDag :=
  checkCutAssign_to_backendCert GF2_64.ringModel
    gf192MulNaiveDag gf192MulOptResult.optimizedDag
    gf192MulOptResult.cert defaultBinPcsSpec
    gf192Mul_superopt_9_to_3_sound.2.2.2.2.2.1

theorem gf192Mul_superopt_eval_eq (a b : GF2_192) (condEnv : Nat → Bool) :
    evalPolDag GF2_64.ringModel (gf192InputEnv a b) condEnv gf192MulOptResult.optimizedDag =
      [(GF2_192.mul a b).c0, (GF2_192.mul a b).c1, (GF2_192.mul a b).c2] := by
  unfold gf192MulOptResult
  rw [evalPolDag_fptSearchOptimalCuts]
  exact gf192MulNaiveDag_eval_eq a b condEnv

/-! ### 3.1 Benchmark 1B — 6-Mul `QuadAffForm` Karatsuba `GF(2^192)` DAG (`9 → 6` `GF2_64` Muls, `3` Cells at `D = 2`) -/

/-- **6-Mul Karatsuba `GF(2^192)` Multiplication DAG (`gf192KaratsubaDag`):**
Uses 3 diagonal products (`p00, p11, p22`) + 3 bilinear Karatsuba hubs
(`(a0+a1)(b0+b1)`, `(a1+a2)(b1+b2)`, `(a0+a2)(b0+b2)`) = **6 `GF2_64.mul` gates** (down from 9)
with `3` committed output limb cells at `maxDeg = 2`! -/
@[expose] def gf192KaratsubaDag : PolDag GF2_64 where
  nodes := [
    -- 0..5: inputs a0, a1, a2, b0, b1, b2
    { op := .input 0, pol := .neg },
    { op := .input 1, pol := .neg },
    { op := .input 2, pol := .neg },
    { op := .input 3, pol := .neg },
    { op := .input 4, pol := .neg },
    { op := .input 5, pol := .neg },
    -- 6..8: diagonal products p00, p11, p22 (3 muls)
    { op := .mul 0 3, pol := .neg },   -- 6: p00
    { op := .mul 1 4, pol := .neg },   -- 7: p11
    { op := .mul 2 5, pol := .neg },   -- 8: p22
    -- 9..13: Karatsuba hub s12 = (a1+a2)(b1+b2) + p11 + p22 (mul #4)
    { op := .add 1 2, pol := .neg },   -- 9:  a1 + a2
    { op := .add 4 5, pol := .neg },   -- 10: b1 + b2
    { op := .mul 9 10, pol := .neg },  -- 11: h12
    { op := .add 11 7, pol := .neg },  -- 12: h12 + p11
    { op := .add 12 8, pol := .neg },  -- 13: s12 = p12 + p21
    -- 14: d0 = p00 + s12 (output #1)
    { op := .add 6 13, pol := .pos },  -- 14: d0
    -- 15..21: Karatsuba hub s01 = (a0+a1)(b0+b1) + p00 + p11 (mul #5), d1 = s01 + s12 + p22 (output #2)
    { op := .add 0 1, pol := .neg },   -- 15: a0 + a1
    { op := .add 3 4, pol := .neg },   -- 16: b0 + b1
    { op := .mul 15 16, pol := .neg }, -- 17: h01
    { op := .add 17 6, pol := .neg },  -- 18: h01 + p00
    { op := .add 18 7, pol := .neg },  -- 19: s01 = p01 + p10
    { op := .add 19 13, pol := .neg }, -- 20: s01 + s12
    { op := .add 20 8, pol := .pos },  -- 21: d1
    -- 22..28: Karatsuba hub s02 = (a0+a2)(b0+b2) + p00 + p22 (mul #6), d2 = s02 + p11 + p22 (output #3)
    { op := .add 0 2, pol := .neg },   -- 22: a0 + a2
    { op := .add 3 5, pol := .neg },   -- 23: b0 + b2
    { op := .mul 22 23, pol := .neg }, -- 24: h02
    { op := .add 24 6, pol := .neg },  -- 25: h02 + p00
    { op := .add 25 8, pol := .neg },  -- 26: s02 = p02 + p20
    { op := .add 26 7, pol := .neg },  -- 27: s02 + p11
    { op := .add 27 8, pol := .pos }   -- 28: d2
  ]
  outputs := [14, 21, 28]

/-- The six shared products implement the three canonical quadratic
forms. Compare directly with the three spill slots before using Stage's
field multiplication theorem. -/
theorem gf192KaratsubaDag_stage (a b : GF2_192) (condEnv : Nat → Bool) :
    let out := execQuadSpills GF2_64.ringModel (ext3InputEnv a b) karatsubaExt3QuadStage.spills
    evalPolDag GF2_64.ringModel (gf192InputEnv a b) condEnv gf192KaratsubaDag =
      [out 6, out 7, out 8] := by
  simp only [karatsubaExt3QuadStage, execQuadSpills, QuadAffForm.eval_castGrow,
    QuadAffForm.eval_add, QuadAffForm.eval_mulAff, AffForm.eval_add, AffForm.eval_var]
  rfl

/-- **6-Mul Karatsuba Exact Equivalence (`gf192KaratsubaDag_eval_eq`):**
For ALL `a b : GF2_192`, the 6-multiplication Karatsuba DAG evaluates identically to `GF2_192.mul a b`,
saving 3 `GF2_64.mul`s (`9 → 6`) while staying at `3` committed cells and `maxDeg = 2`! -/
theorem gf192KaratsubaDag_eval_eq (a b : GF2_192) (condEnv : Nat → Bool) :
    evalPolDag GF2_64.ringModel (gf192InputEnv a b) condEnv gf192KaratsubaDag =
      [(GF2_192.mul a b).c0, (GF2_192.mul a b).c1, (GF2_192.mul a b).c2] ∧
    dagMulCount gf192KaratsubaDag = 6 ∧
    dagMulCount gf192MulNaiveDag = 9 ∧
    (dagCircuitMetrics gf192KaratsubaDag).committedCells = 3 ∧
    (dagCircuitMetrics gf192KaratsubaDag).maxDegree = 2 := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  rw [gf192KaratsubaDag_stage]
  exact congrArg (fun z : GF2_192 => [z.c0, z.c1, z.c2])
    (karatsubaExt3_three_cells_sound a b).1

/-! ### 3.2 Benchmark 1C — Interior-Cut 2-Multiply Chain `(a * b) * c` (`18 → 6` Cells at `D = 2`) -/

/-- Input valuation feeding `(a, b, c : GF2_192)` (9 `GF2_64` limbs) into `gf192ChainMulNaiveDag`. -/
@[expose] def gf192ChainInputEnv (a b c : GF2_192) : Nat → GF2_64
  | 0 => a.c0 | 1 => a.c1 | 2 => a.c2
  | 3 => b.c0 | 4 => b.c1 | 5 => b.c2
  | 6 => c.c0 | 7 => c.c1 | 8 => c.c2
  | _ => GF2_64.zero

/-- **Degree-3 Chained `GF(2^192)` Multiplication DAG `(a * b) * c` (`gf192ChainMulNaiveDag`):**
Naive per-multiply cut placement commits all **18** intermediate `GF2_64` products (`9 + 9 = 18`).
Because the uncut degree of `(a * b) * c` is **2 + 1 = 3 > 2**, NO output-only cut assignment is feasible
at `maxDeg = 2`: `fptSearchOptimalCuts` MUST discover **3 optimal interior `.pos` cuts** on the
intermediate product limbs `[14, 20, 26]` (`(a * b).c0..c2`) plus 3 output cuts `[31, 38, 44]` =
**6 committed cells (`18 → 6`)** with peak frontier width `6 ≤ 6`! -/
@[expose] def gf192ChainMulNaiveDag : PolDag GF2_64 where
  nodes := [
    -- 0..8: inputs a0,a1,a2, b0,b1,b2, c0,c1,c2
    { op := .input 0, pol := .neg },
    { op := .input 1, pol := .neg },
    { op := .input 2, pol := .neg },
    { op := .input 3, pol := .neg },
    { op := .input 4, pol := .neg },
    { op := .input 5, pol := .neg },
    { op := .input 6, pol := .neg },
    { op := .input 7, pol := .neg },
    { op := .input 8, pol := .neg },
    -- Stage 1: m = a * b (9 committed products in naive; interior limbs at 14, 20, 26)
    { op := .mul 1 5, pol := .pos },   -- 9:  p12
    { op := .mul 2 4, pol := .pos },   -- 10: p21
    { op := .mul 2 5, pol := .pos },   -- 11: p22
    { op := .mul 0 3, pol := .pos },   -- 12: p00
    { op := .add 12 9, pol := .neg },  -- 13: p00 + p12
    { op := .add 13 10, pol := .neg }, -- 14: m0 = (a*b).c0  [OPTIMAL INTERIOR CUT #1]
    { op := .mul 0 4, pol := .pos },   -- 15: p01
    { op := .mul 1 3, pol := .pos },   -- 16: p10
    { op := .add 15 16, pol := .neg }, -- 17: p01 + p10
    { op := .add 17 9, pol := .neg },  -- 18: + p12
    { op := .add 18 10, pol := .neg }, -- 19: + p21
    { op := .add 19 11, pol := .neg }, -- 20: m1 = (a*b).c1  [OPTIMAL INTERIOR CUT #2]
    { op := .mul 0 5, pol := .pos },   -- 21: p02
    { op := .mul 1 4, pol := .pos },   -- 22: p11
    { op := .add 21 22, pol := .neg }, -- 23: p02 + p11
    { op := .mul 2 3, pol := .pos },   -- 24: p20
    { op := .add 23 24, pol := .neg }, -- 25: + p20
    { op := .add 25 11, pol := .neg }, -- 26: m2 = (a*b).c2  [OPTIMAL INTERIOR CUT #3]
    -- Stage 2: r = m * c (9 committed products in naive; outputs at 31, 38, 44; peak frontier w <= 6)
    { op := .mul 14 6, pol := .pos },  -- 27: q00 = m0 * c0
    { op := .mul 20 8, pol := .pos },  -- 28: q12 = m1 * c2
    { op := .add 27 28, pol := .neg }, -- 29: q00 + q12
    { op := .mul 26 7, pol := .pos },  -- 30: q21 = m2 * c1
    { op := .add 29 30, pol := .neg }, -- 31: r0 = (m*c).c0  [OUTPUT CUT #1]
    { op := .mul 14 7, pol := .pos },  -- 32: q01 = m0 * c1
    { op := .add 32 28, pol := .neg }, -- 33: q01 + q12
    { op := .add 33 30, pol := .neg }, -- 34: + q21
    { op := .mul 20 6, pol := .pos },  -- 35: q10 = m1 * c0
    { op := .add 34 35, pol := .neg }, -- 36: + q10
    { op := .mul 26 8, pol := .pos },  -- 37: q22 = m2 * c2
    { op := .add 36 37, pol := .neg }, -- 38: r1 = (m*c).c1  [OUTPUT CUT #2]
    { op := .mul 14 8, pol := .pos },  -- 39: q02 = m0 * c2
    { op := .mul 20 7, pol := .pos },  -- 40: q11 = m1 * c1
    { op := .add 39 40, pol := .neg }, -- 41: q02 + q11
    { op := .mul 26 6, pol := .pos },  -- 42: q20 = m2 * c0
    { op := .add 41 42, pol := .neg }, -- 43: + q20
    { op := .add 43 37, pol := .neg }  -- 44: r2 = (m*c).c2  [OUTPUT CUT #3]
  ]
  outputs := [31, 38, 44]

@[expose] def gf192ChainMulOptResult : CutDpResult GF2_64 :=
  fptSearchOptimalCuts gf192ChainMulNaiveDag 2 6 true

/-- Exact universal equivalence: `gf192ChainMulNaiveDag` computes `(a * b) * c` over `GF2_192`. -/
theorem gf192ChainMulNaiveDag_eval_eq (a b c : GF2_192) (condEnv : Nat → Bool) :
    evalPolDag GF2_64.ringModel (gf192ChainInputEnv a b c) condEnv gf192ChainMulNaiveDag =
      [(GF2_192.mul (GF2_192.mul a b) c).c0,
       (GF2_192.mul (GF2_192.mul a b) c).c1,
       (GF2_192.mul (GF2_192.mul a b) c).c2] := by
  -- The width-six schedule delays q10 until q12 and q21 have been used.
  let m := GF2_192.mul a b
  have reorder (x y z t : GF2_64) :
      GF2_64.add (GF2_64.add (GF2_64.add x z) t) y =
      GF2_64.add (GF2_64.add (GF2_64.add x y) z) t := by
    rw [GF2_64.add_assoc x z t, GF2_64.add_assoc x (GF2_64.add z t) y,
        GF2_64.add_comm (GF2_64.add z t) y, ← GF2_64.add_assoc, ← GF2_64.add_assoc]
  exact congrArg (fun q => [(GF2_192.mul m c).c0, GF2_64.add q (GF2_64.mul m.c2 c.c2),
    (GF2_192.mul m c).c2]) (reorder (GF2_64.mul m.c0 c.c1) (GF2_64.mul m.c1 c.c0)
      (GF2_64.mul m.c1 c.c2) (GF2_64.mul m.c2 c.c1))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- **Benchmark 1C Interior-Cut Theorem (`gf192ChainMul_interior_cut_18_to_6_sound`):**
On the degree-3 chained multiply `(a * b) * c` at `maxDeg = 2`:
1. `fptSearchOptimalCuts` executes exact FPT (`usedExactFpt = true`, `maxFrontier ≤ 6`);
2. Automatically places **3 optimal INTERIOR cuts** at `[14, 20, 26]` (`(a * b).c0..c2`) plus
   **3 OUTPUT cuts** at `[31, 38, 44]`, cutting committed cells **`18 → 6`** (`489 → 201` BinPcs cost);
3. Passes 1-pass `checkCutAssign` AND canonical `Aurora.Meta.Stage.validateCutAssign`! -/
theorem gf192ChainMul_interior_cut_18_to_6_sound :
    gf192ChainMulOptResult.usedExactFpt = true ∧
    gf192ChainMulOptResult.maxFrontier ≤ 6 ∧
    (dagCircuitMetrics gf192ChainMulNaiveDag).committedCells = 18 ∧
    (dagCircuitMetrics gf192ChainMulOptResult.optimizedDag).committedCells = 6 ∧
    cutAssignCells gf192ChainMulOptResult.cert = 6 ∧
    listGetD gf192ChainMulOptResult.cert.cutMask 14 false = true ∧
    listGetD gf192ChainMulOptResult.cert.cutMask 20 false = true ∧
    listGetD gf192ChainMulOptResult.cert.cutMask 26 false = true ∧
    checkCutAssign gf192ChainMulNaiveDag gf192ChainMulOptResult.optimizedDag
      gf192ChainMulOptResult.cert defaultBinPcsSpec = true ∧
    dagBackendCost defaultBinPcsSpec gf192ChainMulOptResult.optimizedDag <
      dagBackendCost defaultBinPcsSpec gf192ChainMulNaiveDag := by
  decide

/-- Universal semantic equivalence of the 6-cell interior-cut `(a * b) * c` DAG for ALL `a, b, c`. -/
theorem gf192ChainMul_superopt_eval_eq (a b c : GF2_192) (condEnv : Nat → Bool) :
    evalPolDag GF2_64.ringModel (gf192ChainInputEnv a b c) condEnv gf192ChainMulOptResult.optimizedDag =
      [(GF2_192.mul (GF2_192.mul a b) c).c0,
       (GF2_192.mul (GF2_192.mul a b) c).c1,
       (GF2_192.mul (GF2_192.mul a b) c).c2] := by
  unfold gf192ChainMulOptResult
  rw [evalPolDag_fptSearchOptimalCuts]
  exact gf192ChainMulNaiveDag_eval_eq a b c condEnv

/-- Arithmetic projection of the original chain. Polarities are erased here. -/
@[expose] def chainAlgDag : AlgDag := gf192ChainMulNaiveDag.toAlgDag?.getD ⟨[]⟩

private def spent (m : List Bool) (i : Nat) := (m.take i).countP id

private theorem spent_mono (m : List Bool) {i j : Nat} (h : i ≤ j) :
    spent m i ≤ spent m j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    refine Nat.le_trans ih ?_
    unfold spent
    rw [List.take_add_one, List.countP_append]
    exact Nat.le_add_right _ _

private theorem spent_cut {m : List Bool} {i : Nat} (h : m[i]? = some true) :
    spent m i < spent m (i+1) := by
  unfold spent
  rw [List.take_add_one, h, List.countP_append]
  exact Nat.lt_succ_self _

section
variable {m : List Bool} {d : Array Nat}
    (valid : DagWireDegreesValid chainAlgDag ⟨m, 2⟩ d)
include valid

private theorem chain_node (i : Nat) (op : DagGateOp) (h : chainAlgDag.nodes[i]? = some op) :
    ∃ b v, m[i]? = some b ∧ rawGateDegree d i op = some v ∧ v ≤ 2 ∧
      d[i]? = some (if b then 1 else v) := by
  obtain ⟨hi', _⟩ := List.getElem?_eq_some_iff.mp h
  have hi : i < m.length := by
    rw [show m.length = chainAlgDag.nodes.length from valid.2.1]
    exact hi'
  have hb := List.getElem?_eq_getElem hi
  obtain ⟨v, hv⟩ := valid.2.2 i op m[i] (List.getElem?_zip_eq_some.mpr ⟨h, hb⟩)
  exact ⟨m[i], v, hb, hv⟩

private theorem chain_input (i : Nat) (h : chainAlgDag.nodes[i]? = some .input) :
    d[i]? = some 1 := by
  obtain ⟨b, v, _, raw, _, out⟩ := chain_node valid i .input h
  have hv : v = 1 := (Option.some.inj raw).symm
  simpa only [hv, ite_self] using out

private theorem path_start (i l r : Nat) (h : chainAlgDag.nodes[i]? = some (.mul l r))
    (hl : chainAlgDag.nodes[l]? = some .input) (hr : chainAlgDag.nodes[r]? = some .input)
    (lt : l < i) (rt : r < i) :
    spent m i < spent m (i+1) ∨ d[i]? = some 2 := by
  obtain ⟨b, v, hb, raw, _, out⟩ := chain_node valid i _ h
  simp only [rawGateDegree, lt, rt, ↓reduceIte, chain_input valid l hl, chain_input valid r hr,
    Option.some.injEq] at raw
  cases b
  · exact .inr (by rw [← raw] at out; exact out)
  · exact .inl (spent_cut hb)

private theorem path_add {lo j : Nat} (i r : Nat)
    (h : chainAlgDag.nodes[i]? = some (.add j r)) (lt : j < i) (rt : r < i) (hle : lo ≤ i)
    (prev : spent m lo < spent m (j+1) ∨ d[j]? = some 2) :
    spent m lo < spent m (i+1) ∨ d[i]? = some 2 := by
  rcases prev with paid | high
  · exact .inl (Nat.lt_of_lt_of_le paid (spent_mono m (Nat.succ_le_succ (Nat.le_of_lt lt))))
  obtain ⟨b, v, hb, raw, cap, out⟩ := chain_node valid i _ h
  cases b
  · simp only [rawGateDegree, lt, rt, ↓reduceIte, high] at raw
    cases hr : d[r]? with
    | none => rw [hr] at raw; cases raw
    | some w =>
      rw [hr] at raw
      have hv : Nat.max 2 w = v := Option.some.inj raw
      have eq : v = 2 := Nat.le_antisymm cap (by rw [← hv]; exact Nat.le_max_left _ _)
      exact .inr (by rw [eq] at out; exact out)
  · exact .inl (Nat.lt_of_le_of_lt (spent_mono m hle) (spent_cut hb))

private theorem path_end {lo j : Nat} (i r : Nat)
    (h : chainAlgDag.nodes[i]? = some (.mul j r)) (hr : chainAlgDag.nodes[r]? = some .input)
    (lt : j < i) (rt : r < i) (prev : spent m lo < spent m (j+1) ∨ d[j]? = some 2) :
    spent m lo < spent m (j+1) := by
  rcases prev with paid | high
  · exact paid
  obtain ⟨_, v, _, raw, cap, _⟩ := chain_node valid i _ h
  simp only [rawGateDegree, lt, rt, ↓reduceIte, high, chain_input valid r hr,
    Option.some.injEq] at raw
  omega

/-- The paths starting at p00, p01 and p02 are vertex-disjoint up to the
three intermediate limbs. Each must lose degree before its next product.
The three mandatory outputs lie strictly beyond those intervals. -/
theorem gf192ChainMul_minimum (o₀ : m[31]? = some true) (o₁ : m[38]? = some true)
    (o₂ : m[44]? = some true) : 6 ≤ cutAssignCells ⟨m, 2⟩ := by
  have p := path_start valid 12 0 3 rfl rfl rfl (by decide) (by decide)
  have p := path_add valid 13 9 rfl (by decide) (by decide) (by decide) p
  have p := path_add valid 14 10 rfl (by decide) (by decide) (by decide) p
  have h₀ := path_end valid 27 6 rfl rfl (by decide) (by decide) p
  have q := path_start valid 15 0 4 rfl rfl rfl (by decide) (by decide)
  have q := path_add valid 17 16 rfl (by decide) (by decide) (by decide) q
  have q := path_add valid 18 9 rfl (by decide) (by decide) (by decide) q
  have q := path_add valid 19 10 rfl (by decide) (by decide) (by decide) q
  have q := path_add valid 20 11 rfl (by decide) (by decide) (by decide) q
  have h₁ := path_end valid 28 8 rfl rfl (by decide) (by decide) q
  have t := path_start valid 21 0 5 rfl rfl rfl (by decide) (by decide)
  have t := path_add valid 23 22 rfl (by decide) (by decide) (by decide) t
  have t := path_add valid 25 24 rfl (by decide) (by decide) (by decide) t
  have t := path_add valid 26 11 rfl (by decide) (by decide) (by decide) t
  have h₂ := path_end valid 30 7 rfl rfl (by decide) (by decide) t
  have he : spent m 45 = cutAssignCells ⟨m, 2⟩ := by
    have hl : m.length = 45 := valid.2.1
    unfold spent
    rw [← hl, List.take_length]
    rfl
  have := spent_mono m (show 27 ≤ 31 by decide)
  have := spent_mono m (show 32 ≤ 38 by decide)
  have := spent_mono m (show 39 ≤ 44 by decide)
  have := spent_cut o₀
  have := spent_cut o₁
  have := spent_cut o₂
  simp only [Nat.reduceAdd] at *
  omega

end

/-! ## 4. Benchmark 2 — RV64 / sBPF Guarded ALU-Mux Loop (`12 → 1` Cell) With Verified `driven` Extractor -/

/-- Total affine-increment extractor bridging `driveWithRestrictions` directly into loop folding:
extracts `some d` iff `e` has reduced to `var 0 + const d` (or `const d + var 0`). -/
@[expose] def extractAffineStep? {R : Type} : DriveExpr R → Option R
  | .add (.var 0) (.const d) => some d
  | .add (.const d) (.var 0) => some d
  | _                        => none

/-- **Soundness of `extractAffineStep?` (`extractAffineStep?_sound`):**
Whenever `extractAffineStep? e = some d`, `evalDriveExpr C rEnv uEnv e = C.add (rEnv 0) d`
identically over every `CommRingModel R`. -/
theorem extractAffineStep?_sound {R : Type} (C : CommRingModel R)
    (rEnv : Nat → R) (uEnv : Nat → UInt64) {e : DriveExpr R} {d : R}
    (hExt : extractAffineStep? e = some d) :
    evalDriveExpr C rEnv uEnv e = C.add (rEnv 0) d := by
  cases e with
  | const _ | var _ | mul _ _ | ite _ _ _ _ => cases hExt
  | add a b =>
      cases a with
      | var i =>
          cases i with
          | zero =>
              cases b with
              | const c =>
                  injection hExt with hc; subst hc; rfl
              | var _ | add _ _ | mul _ _ | ite _ _ _ _ => cases hExt
          | succ _ => cases hExt
      | const c =>
          cases b with
          | var i =>
              cases i with
              | zero =>
                  injection hExt with hc; subst hc
                  exact C.add_comm c (rEnv 0)
              | succ _ => cases hExt
          | const _ | add _ _ | mul _ _ | ite _ _ _ _ => cases hExt
      | add _ _ | mul _ _ | ite _ _ _ _ => cases hExt

/-- The extractor's success also justifies folding the *original* guarded body. -/
theorem extractAffineStep?_driven_sound {R : Type} (C : CommRingModel R)
    (ρ : Nat → R) (u : Nat → UInt64) (facts : Restrictions) (body : DriveExpr R)
    (d : R) (h : facts.Holds u)
    (ok : extractAffineStep? (driveWithRestrictions facts body) = some d) :
    sourceStep C u body ρ = fun x => C.add x d := by
  funext x
  unfold sourceStep
  rw [← driveWithRestrictions_sound C _ u facts body h]
  exact extractAffineStep?_sound C _ u ok

/-- Guarded single-iteration ALU-mux body (`DriveExpr Int`) with redundant positive/negative
mode tests (`var 0 == 1`). -/
@[expose] def aluMuxStepExpr (δ bad : Int) : DriveExpr Int :=
  .ite 0 1
    (.ite 0 1 (.add (.var 0) (.const δ)) (.add (.var 0) (.const bad)))
    (.ite 0 1 (.add (.var 0) (.const bad)) (.add (.var 0) (.const δ)))

/-- Naive 12-committed-cell 4-iteration guarded ALU-mux loop DAG (`3` committed cells × `4` = `12`). -/
@[expose] def aluMuxLoopNaiveDag (δ bad : Int) : PolDag Int where
  nodes := [
    { op := .input 0, pol := .neg },
    { op := .const δ, pol := .neg },
    { op := .const bad, pol := .neg },
    { op := .add 0 1, pol := .pos },    -- 3
    { op := .add 0 2, pol := .pos },    -- 4
    { op := .mux 0 3 4, pol := .pos },  -- 5
    { op := .add 5 1, pol := .pos },    -- 6
    { op := .add 5 2, pol := .pos },    -- 7
    { op := .mux 0 6 7, pol := .pos },  -- 8
    { op := .add 8 1, pol := .pos },    -- 9
    { op := .add 8 2, pol := .pos },    -- 10
    { op := .mux 0 9 10, pol := .pos }, -- 11
    { op := .add 11 1, pol := .pos },   -- 12
    { op := .add 11 2, pol := .pos },   -- 13
    { op := .mux 0 12 13, pol := .pos } -- 14
  ]
  outputs := [14]

structure SuperoptLoopResult (R : Type) where
  drivenStep     : DriveExpr R
  extractedDelta : Option R
  foldedPreDag   : PolDag R
  cutResult      : CutDpResult R
  deriving DecidableEq

/-- **End-to-End `turchin` + `extractAffineStep?` + `LoopRelationCert` + FPT Cut-DP Pipeline
(`runSuperoptPipeline`):**
Genuinely consumes `driven` via `extractAffineStep? driven` (zero hardcoded disconnect!) to
synthesize the folded 4-iteration DAG and run `fptSearchOptimalCuts`. -/
@[expose] def runSuperoptPipeline (δ bad : Int) : SuperoptLoopResult Int :=
  let driven := driveWithRestrictions (Restrictions.empty.addEq 0 1) (aluMuxStepExpr δ bad)
  let deltaOpt := extractAffineStep? driven
  let foldedPre : PolDag Int :=
    match deltaOpt with
    | some d =>
        let deltaFolded := ringNatScale intRingModel 4 d
        { nodes := [
            { op := .input 0, pol := .neg },
            { op := .const deltaFolded, pol := .neg },
            { op := .add 0 1, pol := .pos }
          ]
          outputs := [2] }
    | none => aluMuxLoopNaiveDag δ bad
  let cutRes := fptSearchOptimalCuts foldedPre 2 6 true
  { drivenStep     := driven
    extractedDelta := deltaOpt
    foldedPreDag   := foldedPre
    cutResult      := cutRes }

/-- The extracted increment determines both the residual actual parameter
and the folded DAG constant. Replay on the original body covers every trip count. -/
theorem aluMuxLoop_checkedCycle (δ bad : Int) (ρ : Nat → Int) (u : Nat → UInt64)
    (hu : u 0 = 1) (n : Nat) :
    let res := runSuperoptPipeline δ bad
    let g := affineCycle (aluMuxStepExpr δ bad) (Restrictions.empty.addEq 0 1)
      (res.extractedDelta.getD 0)
    checkResidualGraph g = true ∧
      evalResidualLoop intRingModel u g n g.root ρ =
        some (intRingModel.add (ρ 0) (ringNatScale intRingModel n δ)) ∧
      iterLoop (sourceStep intRingModel u g.source ρ) n (ρ 0) =
        intRingModel.add (ρ 0) (ringNatScale intRingModel n δ) := by
  let facts := Restrictions.empty.addEq 0 1
  let body := aluMuxStepExpr δ bad
  have hh : facts.Holds u := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hm
    · exact hu
    · cases hm
  have ok : checkResidualGraph (affineCycle body facts δ) = true := by
    change (true && ((true && true && decide
      (DriveExpr.add (.var 0) (.const δ) = DriveExpr.add (.var 0) (.const δ))) && true)) = true
    simp
  obtain ⟨cert, run⟩ := checkResidualGraph_to_loopRelationCert intRingModel body facts δ ok u hh ρ
  exact ⟨ok, (run n).2, cert.inv_eq_close n _ _ (run n).1⟩

theorem aluMuxLoopNaiveDag_eval_eq (δ bad : Int) (env : Nat → Int) (condEnv : Nat → Bool)
    (hGuard : condEnv 0 = true) :
    evalPolDag intRingModel env condEnv (aluMuxLoopNaiveDag δ bad) =
      [iterLoop (fun x => intRingModel.add x δ) 4 (env 0)] := by
  have mux (a b : Int) : (if condEnv 0 then a else b) = a := by simp [hGuard]
  let step := fun x => if condEnv 0 then intRingModel.add x δ else intRingModel.add x bad
  change [step (step (step (step (env 0))))] = _
  simp only [step, mux]
  rfl

private theorem pipeline_optimized (δ bad : Int) :
    (runSuperoptPipeline δ bad).cutResult.optimizedDag = (runSuperoptPipeline δ bad).foldedPreDag :=
  rfl

theorem aluMuxLoopOptDag_eval_eq (δ bad : Int) (env : Nat → Int) (condEnv : Nat → Bool) :
    evalPolDag intRingModel env condEnv (runSuperoptPipeline δ bad).cutResult.optimizedDag =
      [intRingModel.add (env 0) (ringNatScale intRingModel 4 δ)] := by
  rw [pipeline_optimized]
  rfl

set_option maxHeartbeats 1000000 in
/-- **Benchmark 2 Theorem (`aluMuxLoop_superopt_12_to_1_sound`):**
Genuinely chains `driveWithRestrictions` → `extractAffineStep?` → `affAccumLoop_folded_eq` →
`fptSearchOptimalCuts`, slashing committed cells **`12 → 1`** (`315 → 33` BinPcs cost)! -/
theorem aluMuxLoop_superopt_12_to_1_sound (δ bad : Int) :
    let res := runSuperoptPipeline δ bad
    res.drivenStep = .add (.var 0) (.const δ) ∧
    res.extractedDelta = some δ ∧
    res.cutResult.usedExactFpt = true ∧
    res.cutResult.maxFrontier ≤ 6 ∧
    (dagCircuitMetrics (aluMuxLoopNaiveDag δ bad)).committedCells = 12 ∧
    (dagCircuitMetrics res.cutResult.optimizedDag).committedCells = 1 ∧
    cutAssignCells res.cutResult.cert = 1 ∧
    checkCutAssign res.foldedPreDag res.cutResult.optimizedDag
      res.cutResult.cert defaultBinPcsSpec = true ∧
    dagBackendCost defaultBinPcsSpec res.cutResult.optimizedDag <
      dagBackendCost defaultBinPcsSpec (aluMuxLoopNaiveDag δ bad) ∧
    ∀ (env : Nat → Int) (condEnv : Nat → Bool), condEnv 0 = true →
      evalPolDag intRingModel env condEnv res.cutResult.optimizedDag =
        evalPolDag intRingModel env condEnv (aluMuxLoopNaiveDag δ bad) := by
  refine ⟨rfl, rfl, rfl, (by change 0 ≤ 6; decide), rfl, ?_, rfl, ?_, ?_, ?_⟩
  · rw [pipeline_optimized]
    rfl
  · rw [pipeline_optimized]
    unfold checkCutAssign
    have hBeq : (erasePol (runSuperoptPipeline δ bad).foldedPreDag ==
        erasePol (runSuperoptPipeline δ bad).foldedPreDag) = true := beq_self_eq_true _
    rw [hBeq]
    rfl
  · rw [pipeline_optimized]
    change 33 < 315
    decide
  · intro env condEnv hGuard
    rw [aluMuxLoopOptDag_eval_eq δ bad env condEnv,
        aluMuxLoopNaiveDag_eval_eq δ bad env condEnv hGuard,
        affAccumLoop_folded_eq intRingModel δ (env 0) 4]

@[expose] def guardedAluDagObj : RewriteObj where
  ExprTy := PolDag Int
  Env    := (Nat → Int) × { f : Nat → Bool // f 0 = true }
  Out    := List Int
  Wit    := fun _ => CutDagWit Int
  eval   := fun d env => evalPolDag intRingModel env.1 env.2.val d
  ValidW := ValidCutDagWit intRingModel
  costOf := (polDagRewriteObj intRingModel).costOf

@[expose] def aluMuxLoop_superopt_12_to_1_backendCert (δ bad : Int) :
    BackendRewriteCert guardedAluDagObj defaultBinPcsSpec dagBackendCost
      (aluMuxLoopNaiveDag δ bad) (runSuperoptPipeline δ bad).cutResult.optimizedDag where
  sem_eq        := fun env =>
    ((aluMuxLoop_superopt_12_to_1_sound δ bad).2.2.2.2.2.2.2.2.2 env.1 env.2.val env.2.property).symm
  pushWit       := pushCutWit intRingModel (runSuperoptPipeline δ bad).cutResult.optimizedDag
  pullWit       := pullCutWit intRingModel (aluMuxLoopNaiveDag δ bad)
  pushWit_valid := fun _ _ => rfl
  pullWit_valid := fun _ _ => rfl
  rbrDelta      := RatBound.zero
  degOut        := 1
  backendCostLe := Nat.le_of_lt (aluMuxLoop_superopt_12_to_1_sound δ bad).2.2.2.2.2.2.2.2.1

/-! ## 5. Closed 0-Binder Gate-4 Witnesses (`aurora-lint` Gate 4) -/

/-- Closed 0-binder witness exercising Benchmark 1A (`9 → 3`), Benchmark 1B (6-mul Karatsuba),
Benchmark 1C (interior-cut `18 → 6`), Benchmark 2 (`12 → 1`), and `ValidCutDagWit`. -/
theorem cutDpSearch_predicates_witnessed :
    ValidCutDagWit GF2_64.ringModel gf192MulOptResult.optimizedDag
      (pushCutWit GF2_64.ringModel gf192MulOptResult.optimizedDag
        (gf192InputEnv GF2_192.one GF2_192.one, fun _ => false, [])) ∧
    cutAssignCells gf192MulOptResult.cert = 3 ∧
    cutAssignCells gf192ChainMulOptResult.cert = 6 ∧
    cutAssignCells (runSuperoptPipeline 7 99).cutResult.cert = 1 :=
  ⟨rfl,
   gf192Mul_superopt_9_to_3_sound.2.2.2.2.1,
   gf192ChainMul_interior_cut_18_to_6_sound.2.2.2.2.1,
   (aluMuxLoop_superopt_12_to_1_sound 7 99).2.2.2.2.2.2.1⟩

end Aurora.Rewrite.CutDp

end
