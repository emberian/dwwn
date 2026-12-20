module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Core.GIDesc
public import Aurora.Core.ABTAndCAM
public import Aurora.Core.BunchedUmem
public import Aurora.Proof.MBP
public import Aurora.Proof.PresSquares
public import Aurora.Proof.JaggedLayout

/-!
# `Aurora` — Sovereign Lean 4.37.1 Foundations & Unified Proof-Machine Core

Umbrella library root exporting the zero-`Lean`-import baseline core (audited whole-environment by
the standalone `aurora-lint` executable in `Aurora.LintMain`):
- `Aurora.Core.ModesAndGrades`: 6-point `FIPGrade` `SkewRig`, `(L ⇄ K) < M0 < G`, `CAL` `SysDPolarity`;
- `Aurora.Core.GIDesc`: Graded Indexed Descriptions & `Orn₀` zero-cost runtime-word invariance;
- `Aurora.Core.ABTAndCAM`: Second-order `ABT(KernelOp)` fusion laws, `CamSummary64` fast-filters,
  and Controlled-Unfolding `sealSym` phase invariance;
- `Aurora.Core.BunchedUmem`: 16-ary fixed-guard `UmemView`, `pcmCore`, and $O(|S|)$ support splitting;
- `Aurora.Proof.MBP`: Read-Once Scheduled Matrix Branching Programs, $O(|L| \cdot w^2)$ MLE contraction,
  width-2 `prefixLtMbp`, width-1 `powerOfTwoShiftMbp`, width-1 `xorDisplaceMbp`, and width-1
  `bitSwapTransposeMbp`;
- `Aurora.Proof.PresSquares`: Recorded-read `trace_sound_exact`, arena handle vs. `hash36` fast-filter
  soundness, ordered unary `evalUnaryMleFast_eq_mleUnary`, prefix-causal `Recv`/`RbrGhost` with `pullWit`
  witness extraction, `ℙres` `reindex_sound` squares, `no_vertical_weak_terminal`, and `hvzk_comp_defect_add`;
- `Aurora.Proof.JaggedLayout`: Width-3 jagged placement `jaggedIntervalMbp`, deterministic planner
  `planJaggedSegments_pairwise_disjoint`, $\mathbb{F}_2$ Gauss-Jordan `TensorLayout ↪ MBP` zero-bank-conflict
  checker, OBDD order compatibility, and compiled `UInt64`-scratch MBP evaluation.
-/
