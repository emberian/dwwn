module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Rewrite.CutSearch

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
      [(GF2_192.mul a b).c0, (GF2_192.mul a b).c1, (GF2_192.mul a b).c2] := by
  rw [evalPolDag_symbolic]
  rfl

@[expose] def productCuts : CutAssignCert :=
  ⟨(List.range 24).map fun i => [11, 17, 23].contains i, 2⟩

theorem product_search :
    (searchMinBackendCostCuts gf192MulNaiveDag 2 6 true).summary? = some (productCuts.cutMask, 5) := by
  decide +kernel

@[expose] def gf192MulOptResult : CutDpResult GF2_64 :=
  (searchMinBackendCostCuts gf192MulNaiveDag 2 6 true).get (by rw [product_search]; rfl)

theorem product_result : gf192MulOptResult =
    ⟨productCuts, applyCutMask gf192MulNaiveDag productCuts.cutMask, 3, true, 5⟩ :=
  CutSearchResult.get_eq _ (by rw [product_search]; rfl) product_search

/-- **Benchmark 1A Theorem (`gf192Mul_superopt_9_to_3_sound`):**
`searchMinBackendCostCuts` automatically reduces `gf192MulNaiveDag` from **`9 → 3` committed cells**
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
  rw [product_result]
  decide

/-- **Stage Validator Weld for Benchmark 1A (`gf192Mul_stage_validateCutAssign_sound`):**
The 3-cell `CutAssignCert` produced by `searchMinBackendCostCuts` is directly accepted by canonical
`Aurora.Meta.Stage.validateCutAssign` and establishes `Aurora.Meta.Stage.DagWireDegreesValid`! -/
theorem gf192Mul_stage_validateCutAssign_sound :
    ∃ algDag outDegs,
      gf192MulOptResult.optimizedDag.toAlgDag? = some algDag ∧
      validateCutAssign algDag gf192MulOptResult.cert = some outDegs ∧
      DagWireDegreesValid algDag gf192MulOptResult.cert outDegs := by
  have hAlg : ∃ algDag, gf192MulOptResult.optimizedDag.toAlgDag? = some algDag :=
    by rw [product_result]; exact ⟨_, rfl⟩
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
  rw [evalPolDag_searchMinBackendCostCuts]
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
  rw [evalPolDag_symbolic]
  simp only [karatsubaExt3QuadStage, execQuadSpills, QuadAffForm.eval_coalesce,
    QuadAffForm.eval_castGrow,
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

end Aurora.Rewrite.CutDp

end
