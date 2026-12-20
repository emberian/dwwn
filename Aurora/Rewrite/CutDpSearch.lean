module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Rewrite.CutOptimal
public import Aurora.Rewrite.CutChain
public import Aurora.Rewrite.CutLoop

/-!
# Bounded-frontier cut search and checked loop folding

Search, replay and the three-node regressions live in `CutSearch`.
These consumers require proof of a successful search before lowering.

The field examples compare nine-product and six-product multiplication,
connect the latter to Stage's quadratic forms, and force three interior
cuts in a chained product. The chain has a separate minimum-cell proof.
The ALU example drives both sides of a guard and preserves the selector
through checked cut search and Core lowering.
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

/-! ## 5. Closed 0-Binder Gate-4 Witnesses (`aurora-lint` Gate 4) -/

private theorem transported {R : Type} (C : CommRingModel R) (dag : PolDag R) (w : CutDagWit R) :
    ValidCutDagWit C dag (pushCutWit C dag w) := rfl

/-- Closed 0-binder witness exercising Benchmark 1A (`9 → 3`), Benchmark 1B (6-mul Karatsuba),
Benchmark 1C (interior-cut `18 → 6`), Benchmark 2 (`12 → 1`), and `ValidCutDagWit`. -/
theorem cutDpSearch_predicates_witnessed :
    ValidCutDagWit GF2_64.ringModel gf192MulOptResult.optimizedDag
      (pushCutWit GF2_64.ringModel gf192MulOptResult.optimizedDag
        (gf192InputEnv GF2_192.one GF2_192.one, fun _ => false, [])) ∧
    cutAssignCells gf192MulOptResult.cert = 3 ∧
    cutAssignCells gf192ChainMulOptResult.cert = 6 ∧
    cutAssignCells (runSuperoptPipeline 7 99).cutResult.cert = 1 ∧
    Restrictions.Holds (fun _ => 1) (Restrictions.empty.addEq 0 1) ∧
    DagWireDegreesValid sampleDegree4Dag sampleValidCutCert #[1, 1, 1, 2] :=
  ⟨transported _ _ _,
   gf192Mul_superopt_9_to_3_sound.2.2.2.2.1,
   gf192ChainMul_interior_cut_18_to_6_sound.2.2.2.2.1,
   (aluMuxLoop_superopt_12_to_1_sound 7 99).2.2.2.2.1,
   (by
     intro c hc
     rcases List.mem_cons.mp hc with rfl | he
     · rfl
     · cases he),
   cutAssignCert_karatsuba_witness.2.2.2.1⟩

end Aurora.Rewrite.CutDp

end
