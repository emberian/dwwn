module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Choreo.ProtocolAndRbrTree
public import Aurora.Choreo.MechBranchingEpp
public import Aurora.Choreo.VerifierAndVeil
public import Aurora.Choreo.EppAndOfflineCut

/-!
# `Aurora.Choreo.Core` — Mode-Indexed Choreographic EPP, `VEIL` Homomorphism, & Constructive `RBRSoundnessTree`

Mechanizes mode-indexed two-party interactive choreographies (`PlainPoly` / `OraclePoly`),
private prover state as type indices `P → Q`, public messages and challenges as lexical binders,
`Choreo.toPublic`, `Choreo.erase` definitional oracle erasure, and constructive `RBRSoundnessTree`
directly atop `Aurora.Core.ModesAndGrades`, `Aurora.Core.Syntax`, `Aurora.Proof.MBP`, and
`Aurora.Proof.PresSquares` (`0` Mathlib, `0 Classical.choice`, `0 ENNReal`, `0` dummy wire-0 statements):

1. **Constructive `RatBound` & Zero-Cast `Mode` (`PlainPoly` / `OraclePoly`) + Right-Growing `OracleScope` (`PrefixOf`)**.
2. **Once-Proved `VEIL` Affine-Pad Homomorphism (`veil_verifierOp_hom_sound`)**, QuickSilver 2-equation
   product soundness (`quicksilver_product_check_sound`), pad-reuse secret-difference recovery
   (`reused_pad_recovers_secret_diff`), and verified lowering `lowerVerifierStepsToVOp` into the
   canonical `Aurora.Core.Syntax.VOp` IR (`evalVOp_lowerVerifierSteps_eq`).
3. **Unconditional Endpoint Projection (`epp_runEndpoints_eq_jointRun`)**, definitional oracle erasure
   (`eval_erase_eq`), countdown `repeatDown` (`repeatDown_succ_eq`), offline DA cut freezing
   (`freezeCutDA`, `freezeCutDA_verdict_eq_public_verify`), and `Aurora.Core.Syntax.CircuitMetrics`
   accounting on `Public.eval`.
4. **Constructive Interactive `RBRSoundnessTree` Pigeonhole Counting Bound (`rbrTree_accept_count_le`)**,
   lexical challenge scoping causality (`coin_order_causality`), and composable `pullWit_choreo_bind`.
5. **Branching endpoint projection** with partial process merge, single-step soundness and
   completeness, and replay through the plain transcript verifier.
-/
