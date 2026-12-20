module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Rewrite.CutProduct
public import Aurora.Rewrite.CutLowering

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
open Aurora.Rewrite.CutAssign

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
at `maxDeg = 2`: `searchMinBackendCostCuts` MUST discover **3 optimal interior `.pos` cuts** on the
intermediate product limbs `[14, 20, 26]` (`(a * b).c0..c2`) plus 3 output cuts `[31, 38, 44]` =
**6 committed cells (`18 → 6`)** with peak frontier width `6 ≤ 6`! -/
@[expose] def gf192ChainDag (t₀ t₁ t₂ : Nat) : PolDag GF2_64 where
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
    { op := .mul 14 t₀, pol := .pos },  -- 27: q00 = m0 * c0
    { op := .mul 20 t₂, pol := .pos },  -- 28: q12 = m1 * c2
    { op := .add 27 28, pol := .neg }, -- 29: q00 + q12
    { op := .mul 26 t₁, pol := .pos },  -- 30: q21 = m2 * c1
    { op := .add 29 30, pol := .neg }, -- 31: r0 = (m*c).c0  [OUTPUT CUT #1]
    { op := .mul 14 t₁, pol := .pos },  -- 32: q01 = m0 * c1
    { op := .add 32 28, pol := .neg }, -- 33: q01 + q12
    { op := .add 33 30, pol := .neg }, -- 34: + q21
    { op := .mul 20 t₀, pol := .pos },  -- 35: q10 = m1 * c0
    { op := .add 34 35, pol := .neg }, -- 36: + q10
    { op := .mul 26 t₂, pol := .pos },  -- 37: q22 = m2 * c2
    { op := .add 36 37, pol := .neg }, -- 38: r1 = (m*c).c1  [OUTPUT CUT #2]
    { op := .mul 14 t₂, pol := .pos },  -- 39: q02 = m0 * c2
    { op := .mul 20 t₁, pol := .pos },  -- 40: q11 = m1 * c1
    { op := .add 39 40, pol := .neg }, -- 41: q02 + q11
    { op := .mul 26 t₀, pol := .pos },  -- 42: q20 = m2 * c0
    { op := .add 41 42, pol := .neg }, -- 43: + q20
    { op := .add 43 37, pol := .neg }  -- 44: r2 = (m*c).c2  [OUTPUT CUT #3]
  ]
  outputs := [31, 38, 44]

@[expose] def gf192ChainMulNaiveDag := gf192ChainDag 6 7 8

private theorem reorder (x y z t : GF2_64) :
      GF2_64.add (GF2_64.add (GF2_64.add x z) t) y =
      GF2_64.add (GF2_64.add (GF2_64.add x y) z) t := by
    rw [GF2_64.add_assoc x z t, GF2_64.add_assoc x (GF2_64.add z t) y,
        GF2_64.add_comm (GF2_64.add z t) y, ← GF2_64.add_assoc, ← GF2_64.add_assoc]

/-- Exact universal equivalence: `gf192ChainMulNaiveDag` computes `(a * b) * c` over `GF2_192`. -/
theorem gf192ChainMulNaiveDag_eval_eq (a b c : GF2_192) (condEnv : Nat → Bool) :
    evalPolDag GF2_64.ringModel (gf192ChainInputEnv a b c) condEnv gf192ChainMulNaiveDag =
      [(GF2_192.mul (GF2_192.mul a b) c).c0,
       (GF2_192.mul (GF2_192.mul a b) c).c1,
       (GF2_192.mul (GF2_192.mul a b) c).c2] := by
  -- The width-six schedule delays q10 until q12 and q21 have been used.
  let m := GF2_192.mul a b
  rw [evalPolDag_symbolic]
  exact congrArg (fun q => [(GF2_192.mul m c).c0, GF2_64.add q (GF2_64.mul m.c2 c.c2),
    (GF2_192.mul m c).c2]) (reorder (GF2_64.mul m.c0 c.c1) (GF2_64.mul m.c1 c.c0)
      (GF2_64.mul m.c1 c.c2) (GF2_64.mul m.c2 c.c1))

/-- Replay the closed search once. Downstream checks use the resulting equality
to avoid re-running the frontier table under every individual projection. -/
@[expose] def chainCuts : CutAssignCert :=
  ⟨(List.range 45).map fun i => [14, 20, 26, 31, 38, 44].contains i, 2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem chain_search :
    (searchMinBackendCostCuts gf192ChainMulNaiveDag 2 6 true).summary? = some (chainCuts.cutMask, 6) := by
  decide +kernel

@[expose] def gf192ChainMulOptResult : CutDpResult GF2_64 :=
  (searchMinBackendCostCuts gf192ChainMulNaiveDag 2 6 true).get (by rw [chain_search]; rfl)

theorem chain_result : gf192ChainMulOptResult =
    ⟨chainCuts, applyCutMask gf192ChainMulNaiveDag chainCuts.cutMask, 6, true, 6⟩ :=
  CutSearchResult.get_eq _ (by rw [chain_search]; rfl) chain_search

/-- **Benchmark 1C Interior-Cut Theorem (`gf192ChainMul_interior_cut_18_to_6_sound`):**
On the degree-3 chained multiply `(a * b) * c` at `maxDeg = 2`:
1. `searchMinBackendCostCuts` executes exact FPT (`usedExactFpt = true`, `maxFrontier ≤ 6`);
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
  rw [chain_result]
  decide

/-- Universal semantic equivalence of the 6-cell interior-cut `(a * b) * c` DAG for ALL `a, b, c`. -/
theorem gf192ChainMul_superopt_eval_eq (a b c : GF2_192) (condEnv : Nat → Bool) :
    evalPolDag GF2_64.ringModel (gf192ChainInputEnv a b c) condEnv gf192ChainMulOptResult.optimizedDag =
      [(GF2_192.mul (GF2_192.mul a b) c).c0,
       (GF2_192.mul (GF2_192.mul a b) c).c1,
       (GF2_192.mul (GF2_192.mul a b) c).c2] := by
  unfold gf192ChainMulOptResult
  rw [evalPolDag_searchMinBackendCostCuts]
  exact gf192ChainMulNaiveDag_eval_eq a b c condEnv

/-- End-to-end check for the chain, through actual Core binders and machine
semantics. The input valuation is supplied at run time. -/
theorem gf192ChainMul_core (a b c : GF2_192) (guard : Nat → Bool)
    (st : MachineState) (p : Nat) :
    let d := gf192ChainMulOptResult.optimizedDag
    let t := lowerCutAssign stdAlgSig .gf2_64 p d gf192ChainMulOptResult.cert
    let φ := Lower.inputs stdAlgSig .gf2_64 (Lower.ports d.nodes) (gf192ChainInputEnv a b c) guard
    let z := GF2_192.mul (GF2_192.mul a b) c
    (costStaticCircuit t).committedCells = 6 ∧
    (outcomeVal (evalSem φ .nil st t).1).map (Lower.unpack stdAlgSig .gf2_64 d.outputs) =
      some [z.c0, z.c1, z.c2] := by
  dsimp only
  constructor
  · have hl : gf192ChainMulOptResult.optimizedDag.nodes.length =
        gf192ChainMulOptResult.cert.cutMask.length := by rw [chain_result]; rfl
    exact (lowerCutAssign_committedCells stdAlgSig .gf2_64 p gf192ChainMulOptResult.optimizedDag
      gf192ChainMulOptResult.cert hl).trans gf192ChainMul_interior_cut_18_to_6_sound.2.2.2.2.1
  · exact (lowerCutAssign_evalSem stdAlgSig .gf2_64 p gf192ChainMulOptResult.optimizedDag
      gf192ChainMulOptResult.cert (gf192ChainInputEnv a b c) guard st).trans
        (congrArg some (gf192ChainMul_superopt_eval_eq a b c guard))

/-- Arithmetic projection of the original chain. Polarities are erased here. -/
@[expose] def chainAlgDag : AlgDag := gf192ChainMulNaiveDag.toAlgDag?.getD ⟨[]⟩

/-- Acceptance by the canonical validator and all output commitments
for the actual returned mask. -/
theorem gf192ChainMul_stage :
    let res := gf192ChainMulOptResult
    res.optimizedDag.toAlgDag? = some chainAlgDag ∧
    res.cert.cutMask[31]? = some true ∧ res.cert.cutMask[38]? = some true ∧
    res.cert.cutMask[44]? = some true ∧
    ∃ degs, validateCutAssign chainAlgDag res.cert = some degs ∧
      DagWireDegreesValid chainAlgDag res.cert degs := by
  dsimp only
  have ha : gf192ChainMulOptResult.optimizedDag.toAlgDag? = some chainAlgDag := by
    rw [chain_result]
    rfl
  refine ⟨ha, ?_, ?_, ?_, ?_⟩
  · rw [chain_result]; rfl
  · rw [chain_result]; rfl
  · rw [chain_result]; rfl
  · exact checkCutAssign_implies_stage_validateCutAssign gf192ChainMulNaiveDag _ _ defaultBinPcsSpec _
      gf192ChainMul_interior_cut_18_to_6_sound.2.2.2.2.2.2.2.2.1 ha

/-- Compare the independent third input (degree one) with reusing the
intermediate product as both factors (degree two on each side). -/
@[expose] def gf192ChainSquareDag := gf192ChainDag 14 20 26

@[expose] def chainOutputOnly : CutAssignCert :=
  ⟨(List.range 45).map fun i => [31, 38, 44].contains i, 2⟩

theorem gf192Chain_degrees :
    (dagCircuitMetrics (applyCutMask gf192ChainMulNaiveDag [])).maxDegree = 3 ∧
    (dagCircuitMetrics (applyCutMask gf192ChainSquareDag [])).maxDegree = 4 ∧
    validateCutAssign chainAlgDag chainOutputOnly = none ∧
    (sweepDagChecked gf192ChainSquareDag.nodes chainOutputOnly).ok = false := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem square_search :
    (searchMinBackendCostCuts gf192ChainSquareDag 2 6 true).summary? = some (chainCuts.cutMask, 6) := by
  decide +kernel

@[expose] def gf192SquareOptResult : CutDpResult GF2_64 :=
  (searchMinBackendCostCuts gf192ChainSquareDag 2 6 true).get (by rw [square_search]; rfl)

theorem square_result : gf192SquareOptResult =
    ⟨chainCuts, applyCutMask gf192ChainSquareDag chainCuts.cutMask, 6, true, 6⟩ :=
  CutSearchResult.get_eq _ (by rw [square_search]; rfl) square_search

theorem gf192ChainSquare_eval (a b : GF2_192) (guard : Nat → Bool) :
    let m := GF2_192.mul a b
    evalPolDag GF2_64.ringModel (gf192InputEnv a b) guard gf192SquareOptResult.optimizedDag =
      [(GF2_192.mul m m).c0, (GF2_192.mul m m).c1, (GF2_192.mul m m).c2] := by
  let m := GF2_192.mul a b
  unfold gf192SquareOptResult
  rw [evalPolDag_searchMinBackendCostCuts]
  rw [evalPolDag_symbolic]
  exact congrArg (fun q => [(GF2_192.mul m m).c0, GF2_64.add q (GF2_64.mul m.c2 m.c2),
    (GF2_192.mul m m).c2]) (reorder (GF2_64.mul m.c0 m.c1) (GF2_64.mul m.c1 m.c0)
      (GF2_64.mul m.c1 m.c2) (GF2_64.mul m.c2 m.c1))

theorem gf192ChainSquare_cuts :
    checkCutAssign gf192ChainSquareDag gf192SquareOptResult.optimizedDag
      gf192SquareOptResult.cert defaultBinPcsSpec = true := by
  rw [square_result]
  decide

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
  obtain ⟨v, raw, cap, _, slot⟩ := valid.2.2 i op m[i] (List.getElem?_zip_eq_some.mpr ⟨h, hb⟩)
  exact ⟨m[i], v, hb, raw, cap, slot⟩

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
  have gap₀ := spent_mono m (show 27 ≤ 31 by decide)
  have gap₁ := spent_mono m (show 32 ≤ 38 by decide)
  have gap₂ := spent_mono m (show 39 ≤ 44 by decide)
  have out₀ := spent_cut o₀
  have out₁ := spent_cut o₁
  have out₂ := spent_cut o₂
  simp only [Nat.reduceAdd] at h₀ h₁ h₂ out₀ out₁ out₂
  omega

end

/-- No valid output-committing degree-two assignment uses fewer cells
than the computed frontier optimum. -/
theorem gf192ChainMul_optimal (m : List Bool) (d : Array Nat)
    (valid : validateCutAssign chainAlgDag ⟨m, 2⟩ = some d)
    (o₀ : m[31]? = some true) (o₁ : m[38]? = some true) (o₂ : m[44]? = some true) :
    cutAssignCells gf192ChainMulOptResult.cert ≤ cutAssignCells ⟨m, 2⟩ := by
  rw [gf192ChainMul_interior_cut_18_to_6_sound.2.2.2.2.1]
  exact gf192ChainMul_minimum (validateCutAssign_sound _ _ _ valid) o₀ o₁ o₂

end Aurora.Rewrite.CutDp

end
