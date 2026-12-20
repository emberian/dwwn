module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prelude.Basic
public import Aurora.Core.ModesAndGrades
public import Aurora.Core.GIDesc
public import Aurora.Core.ABTAndCAM
public import Aurora.Core.BunchedUmem
public import Aurora.Core.Syntax
public import Aurora.Surface.Core
public import Aurora.Lithium.ObligationCone
public import Aurora.Core.Polygraph
public import Aurora.Core.JudgeSpec
public import Aurora.Core.CostModel
public import Aurora.Meta.Stage
public import Aurora.Meta.ContextualDeLaM
public import Aurora.OS.Kernel
public import Aurora.OS.SoonvarAndMembrane
public import Aurora.OS.BlenderGrove
public import Aurora.Protocol.CustodyAndDreggFi
public import Aurora.Proof.MBP
public import Aurora.Proof.PresSquares
public import Aurora.Proof.JaggedLayout
public import Aurora.Proof.FoldCore
public import Aurora.Proof.ExecFieldRefinement
public import Aurora.Proof.LatticeBackends
public import Aurora.Proof.BridgeCut
public import Aurora.Proof.QromDuplex
public import Aurora.Proof.MoeFold
public import Aurora.Proof.Soundcalc
public import Aurora.Choreo.Core
public import Aurora.Prob.FinProb
public import Aurora.Prob.OwlAgility
public import Aurora.Rewrite.Cert
public import Aurora.Lift.MachineTable
public import Aurora.Link.SemanticType
public import Aurora.Hardware.TimelineSilicon

/-!
# `Aurora` — Sovereign Lean 4.37.1 Foundations & Unified Proof-Machine Core

Umbrella library root exporting the zero-`Lean`-import baseline core (audited whole-environment by
the standalone `aurora-lint` executable in `Aurora.LintMain`):
- `Aurora.Core.ModesAndGrades`: 6-point `FIPGrade` `SkewRig`, `(L ⇄ K) < M0 < G`, `CAL` `SysDPolarity`;
- `Aurora.Core.GIDesc`: Graded Indexed Descriptions & `Orn₀` zero-cost runtime-word invariance;
- `Aurora.Core.ABTAndCAM`: Second-order `ABT(KernelOp)` fusion laws, `CamSummary64` fast-filters,
  and Controlled-Unfolding `sealSym` phase invariance;
- `Aurora.Core.BunchedUmem`: 16-ary fixed-guard `UmemView`, `pcmCore`, and $O(|S|)$ support splitting;
- `Aurora.Core.CostModel`: First-principles `TheoryCostVector`, hardware roofline profiles, and
  concrete proof/AI/FHE workload cost floors (`voleith_minibook_beats_merkle_floor`, etc.);
- `Aurora.Proof.MBP`: Read-Once Scheduled Matrix Branching Programs, $O(|L| \cdot w^2)$ MLE contraction,
  width-2 `prefixLtMbp`, width-1 `powerOfTwoShiftMbp`, width-1 `xorDisplaceMbp`, and width-1
  `bitSwapTransposeMbp`;
- `Aurora.Proof.PresSquares`: Recorded-read `trace_sound_exact`, arena handle vs. `hash36` fast-filter
  soundness, ordered unary `evalUnaryMleFast_eq_mleUnary`, prefix-causal `Recv`/`RbrGhost` with `pullWit`
  witness extraction, `ℙres` `reindex_sound` squares, `no_vertical_weak_terminal`, and `hvzk_comp_defect_add`;
- `Aurora.Proof.JaggedLayout`: Width-3 jagged placement `jaggedIntervalMbp`, deterministic planner
  `planJaggedSegments_pairwise_disjoint`, $\mathbb{F}_2$ Gauss-Jordan `TensorLayout ↪ MBP` zero-bank-conflict
  checker, OBDD order compatibility, and compiled `UInt64`-scratch MBP evaluation;
- `Aurora.Proof.FoldCore`: Crypto-agile `FoldAcc`, binary/prime field schedules, `[CWYZ26]` iterated
  K-phase opening, `LiftWHIR`, `HotWire`, `SealC`, `UniformPlan`, and sparse RAM merge cancellation;
- `Aurora.Proof.LatticeBackends`: Multi-variety lattice backends (`Akita` + `SetupDeferral` + `Whiteout`,
  rank-$\kappa \ge 2$ Module-SIS & `[LS18]`, pay-per-support Ajtai, co-lattice threshold MPC,
  `ZeroMPC` Keccak, Galois-ring Teichmüller root bounds, and `C127`/`RNS30` Matrix-FHE LoRA + Tropical noise);
- `Aurora.Proof.BridgeCut`: Binary/prime algebraic bridge cuts (`BitZ`, Goldilocks zero-carry,
  dual-basis bit plucking, coterm pullback, Gruen/Dao-Thaler SVO, and joint cospan extraction);
- `Aurora.Proof.QromDuplex`: QROM duplex sponge, Fiat-Shamir bad-event bounds, causal-log Merkle
  extraction, `[CDHZ25]` post-quantum capacity floor, and `CommonsMind` Stage-0 DA / VRF lease laws;
- `Aurora.Proof.MoeFold`: Verifiable sparse-MoE & MXFP4-E8M0 inference (`forwardL2` single HBM sweep,
  `RRR16` fault detection, `SABLE` QK split, and `HID` round-half-to-even / OTP scale blinding);
- `Aurora.Proof.Soundcalc`: Zero-Mathlib exact-rational QROM/ROM soundness calculator (`ExactRat`,
  Grover `powBits/2` grinding credit, `GF(2^192)`/`GF(2^256)`/`GentleWHIR`/`Akita+Whiteout` floors);
- `Aurora.Choreo.Core`: Choreographic endpoint projection and Tier-1 `QuickSilver` VOLEitH product checks;
- `Aurora.Prob.FinProb` & `Aurora.Prob.OwlAgility`: Finite-support probability monad, disjoint-footprint
  independence, DOM glitch security, bunched-frame UC emulation, and assumption-deprecation invalidation.
-/
