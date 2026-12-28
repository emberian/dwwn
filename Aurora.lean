module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prelude.Basic
public import Aurora.Prelude.ArrayInduction
public import Aurora.Gate.NoScar
public import Aurora.Core.ModesAndGrades
public import Aurora.Core.GIDesc
public import Aurora.Core.GIDesc.CreditZipper
public import Aurora.Core.GIDesc.Derivative
public import Aurora.Core.ABTAndCAM.Annotated
public import Aurora.Core.ABTAndCAM.Binding
public import Aurora.Core.ABTAndCAM.Codec
public import Aurora.Core.ABTAndCAM.CutValue
public import Aurora.Core.ABTAndCAM.Digest
public import Aurora.Core.ABTAndCAM.DigestBinders
public import Aurora.Core.ABTAndCAM.DigestEffects
public import Aurora.Core.ABTAndCAM.DigestPayload
public import Aurora.Core.ABTAndCAM.DigestPrimitives
public import Aurora.Core.ABTAndCAM.DigestVariables
public import Aurora.Core.ABTAndCAM.Header
public import Aurora.Core.ABTAndCAM.Intern
public import Aurora.Core.ABTAndCAM.Kernel
public import Aurora.Core.ABTAndCAM.KernelIntern
public import Aurora.Core.ABTAndCAM.Node
public import Aurora.Core.ABTAndCAM.Operators
public import Aurora.Core.ABTAndCAM.PackedScope
public import Aurora.Core.ABTAndCAM.ReadFields
public import Aurora.Core.ABTAndCAM.Substitution
public import Aurora.Core.ABTAndCAM.Summary
public import Aurora.Core.ABTAndCAM.Unfolding
public import Aurora.Core.ABTAndCAM.Validation
public import Aurora.Core.ABTAndCAM.Radix
public import Aurora.Core.ABTAndCAM
public import Aurora.Core.BunchedUmem
public import Aurora.Core.Syntax
public import Aurora.Core.OpenHypergraph.Adapt
public import Aurora.Core.OpenHypergraph.Adjoint
public import Aurora.Core.OpenHypergraph.ArenaCsr
public import Aurora.Core.OpenHypergraph.Basic
public import Aurora.Core.OpenHypergraph.Dual
public import Aurora.Core.OpenHypergraph.Net
public import Aurora.Core.OpenHypergraph.Optic
public import Aurora.Core.OpenHypergraph.OpticSound
public import Aurora.Core.OpenHypergraph.Rows
public import Aurora.Core.OpenHypergraph.Init
public import Aurora.Core.OpenHypergraph.Seeds
public import Aurora.Core.OpenHypergraph.Perm
public import Aurora.Core.OpenHypergraph
public import Aurora.Core.HypergraphStackEval
public import Aurora.Core.ScopedFoldEngine
public import Aurora.Core.ScopedAlgBlock.Fold
public import Aurora.Core.ScopedAlgBlock
public import Aurora.Core.SpatialVCGen
public import Aurora.Core.SpatialLease
public import Aurora.Tactic.SymWpClients
public import Aurora.Core.SpatialCells
public import Aurora.Core.IncrementalReplay
public import Aurora.Core.ExactBindings
public import Aurora.Core.MeterBound
public import Aurora.Core.PadCoupling
public import Aurora.Core.DependentTyping
public import Aurora.Core.Levitation
public import Aurora.Core.ArenaDecoder.Batch
public import Aurora.Core.ArenaDecoder.Budget
public import Aurora.Core.ArenaDecoder.Context
public import Aurora.Core.ArenaDecoder.Contract
public import Aurora.Core.ArenaDecoder.Dag
public import Aurora.Core.ArenaDecoder.Examples
public import Aurora.Core.ArenaDecoder.Expressions
public import Aurora.Core.ArenaDecoder.Fields
public import Aurora.Core.ArenaDecoder.Graph
public import Aurora.Core.ArenaDecoder.Heads
public import Aurora.Core.ArenaDecoder.Intern
public import Aurora.Core.ArenaDecoder.MachineExamples
public import Aurora.Core.ArenaDecoder.Scalars
public import Aurora.Core.ArenaDecoder.StandardValues
public import Aurora.Core.ArenaDecoder.Terms
public import Aurora.Core.ArenaDecoder.Values
public import Aurora.Core.ArenaDecoder.Wire
public import Aurora.Core.ArenaDecoder.ExprFields
public import Aurora.Core.ArenaDecoder.TermFields
public import Aurora.Core.ArenaDecoder
public import Aurora.Core.ArenaDecoder.Regression
public import Aurora.Surface.CamLower
public import Aurora.Surface.CamFlags
public import Aurora.Surface.CamEval
public import Aurora.Surface.VerifierCompile
public import Aurora.Surface.WitnessVerifier
public import Aurora.Surface.Core
public import Aurora.Surface.CodeHandle
public import Aurora.Surface.OpticVerifier
public import Aurora.Lithium.BasicJudges
public import Aurora.Lithium.Judges
public import Aurora.Lithium.ZkBook.Base
public import Aurora.Lithium.ZkBook.Constraints
public import Aurora.Lithium.ZkBook.Regions
public import Aurora.Lithium.ZkBook.Rooted
public import Aurora.Lithium.ZkBook.Space
public import Aurora.Lithium.ZkBook.Circuit
public import Aurora.Lithium.ZkBook.Execution
public import Aurora.Lithium.ZkBook.R1Constraints
public import Aurora.Lithium.ZkBook.R1Rup
public import Aurora.Lithium.ZkBook.R1Arena
public import Aurora.Lithium.ZkBook.R1ConvTape
public import Aurora.Lithium.ZkBook.R1Deriv
public import Aurora.Lithium.ZkBook.Witness
public import Aurora.Lithium.ZkBook.Sample
public import Aurora.Lithium.ZkBook
public import Aurora.Lithium.Pure
public import Aurora.Lithium.EvalLi
public import Aurora.Lithium.SymLogic
public import Aurora.Lithium.SymExec
public import Aurora.Lithium.Verify
public import Aurora.Lithium.PreView
public import Aurora.Lithium.ProgRefine
public import Aurora.Lithium.ConeBase
public import Aurora.Lithium.ConeSoundness
public import Aurora.Lithium.ProgDigest
public import Aurora.Lithium.ProgOutline
public import Aurora.Lithium.TwoPortAndWpc
public import Aurora.Lithium.ObligationCone
public import Aurora.Lithium.C4Telescope
public import Aurora.Lithium.SchemaLens
public import Aurora.Surface.TacCertCut
public import Aurora.Core.Polygraph
public import Aurora.Core.JudgeSpec.Accounting
public import Aurora.Core.JudgeSpec.ArenaJudge
public import Aurora.Core.JudgeSpec.ArenaTape
public import Aurora.Core.JudgeSpec.ArenaView
public import Aurora.Core.JudgeSpec.Authority
public import Aurora.Core.JudgeSpec.Contract
public import Aurora.Core.JudgeSpec.ConvDag
public import Aurora.Core.JudgeSpec.ConvTape
public import Aurora.Core.JudgeSpec.ConvTapeSound
public import Aurora.Core.JudgeSpec.ConvWitnesses
public import Aurora.Core.JudgeSpec.DerivDag
public import Aurora.Core.JudgeSpec.GroundSchemas
public import Aurora.Core.JudgeSpec.ObjectRules
public import Aurora.Core.JudgeSpec.PrimSound
public import Aurora.Core.JudgeSpec.SweepSound
public import Aurora.Core.JudgeSpec.Upgrade
public import Aurora.Core.JudgeSpec
public import Aurora.Core.EvalConvSound
public import Aurora.Core.GuardedClock
public import Aurora.MicroKernel.AurmArenaView
public import Aurora.MicroKernel.AurmC99Refine
public import Aurora.MicroKernel.AurmC99Replay
public import Aurora.MicroKernel.AurmRoundtrip
public import Aurora.MicroKernel.AurmRulesDigest
public import Aurora.MicroKernel.AurmWire
public import Aurora.MicroKernel.AurmPool
public import Aurora.MicroKernel.AurmReader
public import Aurora.MicroKernel.AurmGrounded
public import Aurora.MicroKernel.AurmWork
public import Aurora.MicroKernel.AurmTypedBeta
public import Aurora.MicroKernel.AuroracMicro
public import Aurora.Core.CostModel
public import Aurora.Core.ScalarWidth
public import Aurora.Meta.HubContext
public import Aurora.Meta.StageAffine
public import Aurora.Meta.Stage
public import Aurora.Meta.ContextualFold
public import Aurora.Meta.Wood
public import Aurora.Meta.ContextualSupport
public import Aurora.Meta.KripkeSyntax
public import Aurora.Meta.PolyD
public import Aurora.Meta.PolyTrace
public import Aurora.Meta.PolyValid
public import Aurora.Meta.KripkeEval
public import Aurora.Meta.KripkeNbe
public import Aurora.Meta.StagingLaws
public import Aurora.Meta.AffineFold
public import Aurora.Meta.Squaring
public import Aurora.Meta.Karatsuba
public import Aurora.Meta.HigherOrderNbe
public import Aurora.Meta.ContextualDeLaM
public import Aurora.Meta.FrameWeakening
public import Aurora.Meta.LinearFrame
public import Aurora.Meta.GradedFrame
public import Aurora.Meta.Traversal
public import Aurora.Meta.InsertFrame
public import Aurora.Meta.HeadSubst
public import Aurora.Meta.PhiSubst
public import Aurora.Meta.DeltaSubst
public import Aurora.Meta.GradedSubst
public import Aurora.Meta.PolarizedCuts
public import Aurora.Meta.PolarizedSubst
public import Aurora.Meta.PolarizedWords
public import Aurora.Meta.PolarizedCompile
public import Aurora.Meta.PolarizedDependency
public import Aurora.Meta.PhaseModality
public import Aurora.Meta.PolarizedReduction
public import Aurora.Meta.CotermPullback
public import Aurora.Meta.PolarizedMetatheory
public import Aurora.Meta.FullTermSize
public import Aurora.Meta.TowerCompiler
public import Aurora.Meta.TowerSemantics
public import Aurora.Meta.TowerRefinement
public import Aurora.Meta.TowerHandlers
public import Aurora.Meta.TowerMigration
public import Aurora.Meta.TowerSize
public import Aurora.Meta.TowerCollapse
public import Aurora.Meta.TowerRv64
public import Aurora.Meta.SkewTower
public import Aurora.OS.Storage.CodewordZnsRecovery
public import Aurora.OS.Reactor.NodropAndVoprSim
public import Aurora.HolMeta.OpenTheoryKernel
public import Aurora.HolMeta.PancakeToSpine
public import Aurora.OS.Evolution.TelescopeAndSchemaLens
public import Aurora.HolMeta.PancakeRatchet
public import Aurora.OS.Evolution.LiveSlot
public import Aurora.OS.Evolution.SkewRatchet
public import Aurora.OS.Evolution.ReflectiveEqSatRatchet
public import Aurora.OS.Kernel
public import Aul4
public import Aurora.OS.SoonvarAndMembrane
public import Aurora.OS.OpenWorld.BranchRightsAndOpticCut
public import Aurora.OS.Blender.AsyncRattAndSupportSheaf
public import Aurora.OS.Blender.FrustumAndHobEnchant
public import Aurora.OS.BlenderGrove
public import Aurora.Protocol.CustodyAndSettlement
public import Aurora.Protocol.Custody.ChainSealedFifoClearing
public import Aurora.Protocol.Custody.FifoExitExample
public import Aurora.Protocol.Custody.FifoClaimDemo
public import Aurora.Protocol.Markets.SignedRightsAndHullClearing
public import Aurora.Protocol.Markets.DealerlessTrioFlowClearing
public import Aurora.Protocol.Markets.DealerlessGeneralRssClearing
public import Aurora.Protocol.Markets.DealerlessTrioActiveSoundness
public import Aurora.Protocol.Markets.VoleCompactOrderProof
public import Aurora.Protocol.Markets.VolePrivateLadderOrderProof
public import Aurora.Protocol.Naming.ObliviousDirectoryAndProfiles
public import Aurora.Protocol.Naming.CyclotomicActiveVpirToprf
public import Aurora.Protocol.Custody.GgmTicketsAndAnonRecovery
public import Aurora.Protocol.Transport.HornetOnionAndPqtlsn
public import Aurora.Protocol.Agency.VeriFssDoramAndCommonsMind
public import Aurora.Protocol.Custody.VaultCommit
public import Aurora.Proof.MBP
public import Aurora.Proof.MbpScratchRefinement
public import Aurora.Proof.PresSquares
public import Aurora.Proof.MosaicHolography
public import Aurora.Exec.FieldsSoA.GF384Tower
public import Aurora.Proof.TensorCarryKeyWeight
public import Aurora.Proof.VirtualReduction
public import Aurora.Proof.MosaicOpening
public import Aurora.Proof.VirtualSpartanMosaic
public import Aurora.Proof.ZodaStateDiffDa
public import Aurora.Proof.VoleInTheHead
public import Aurora.Proof.SkewPresBridge
public import Aurora.Proof.ArbitraryVkTreePcd
public import Aurora.Proof.SpartanSingleOpening
public import Aurora.Proof.SpartanSingleOpeningAudit
public import Aurora.Proof.TreePcdRomBridge
public import Aurora.Proof.CompactTree
public import Aurora.Proof.TreeReceipt
public import Aurora.TreeCli
public import Aurora.Proof.RecursiveJoinBook
public import Aurora.Proof.RecursiveJoinBook.KeccakShellWeld
public import Aurora.Proof.JaggedLayout
public import Aurora.Proof.JaggedPcsReduction
public import Aurora.Proof.TealLinearLayouts
public import Aurora.Proof.FoldCore
public import Aurora.Proof.ExecFieldRefinement
public import Aurora.Exec.AprofCodec
public import Aurora.Exec.AprofContract
public import Aurora.Exec.EmitC99AprofVerifier
public import Aurora.Exec.FastReceiver
public import Aurora.Exec.FieldBridge
public import Aurora.Exec.FieldsSoA
public import Aurora.Exec.LazyDotAndClmul4
public import Aurora.Exec.KeccakBytes
public import Aurora.Exec.KeccakChecks
public import Aurora.Exec.KeccakDuplexMerkle
public import Aurora.Exec.SteinerBatch
public import Aurora.Exec.FlatMerkle384
public import Aurora.Exec.ProverInterface
public import Aurora.Exec.ReedSolomon
public import Aurora.Exec.FastNttAndFft
public import Aurora.Exec.StreamingSvoProver
public import Aurora.Exec.ScalableWhirBench
public import Aurora.Exec.JaggedOpening
public import Aurora.Exec.VectorLaws
public import Aurora.Exec.LoopFusionInterface
public import Aurora.Exec.LoopFusionSimdMimd
public import Aurora.Exec.OpenHypergraphCsrInterface
public import Aurora.Exec.OpenHypergraphCsr
public import Aurora.Exec.CatgradWavefrontSsa
public import Aurora.Exec.CatgradOpticPullback
public import Aurora.Exec.CatgradVerifier
public import Aurora.Exec.CatgradTiledOptic
public import Aurora.Exec.CatgradMosaicMxfp4
public import Aurora.Exec.SimdMimdIsaFastpath
public import Aurora.Exec.WorkloadStatements
public import Aurora.Exec.InCircuitJoinSplit
public import Aurora.Exec.Workloads
public import Aurora.Exec.WitnessFreeReceiver
public import Aurora.Exec.CircuitRom
public import Aurora.Exec.CircuitStage0RomZk
public import Aurora.Proof.LatticeBackends
public import Aurora.Proof.BridgeCut
public import Aurora.Proof.ProvableCircuit
public import Aurora.Proof.QromDuplex
public import Aurora.Proof.MoeFold
public import Aurora.Proof.SableMoeBlock
public import Aurora.Proof.OcpMxfp4AndTopK
public import Aurora.Proof.SplitEqSvoSumcheck
public import Aurora.Proof.Soundcalc
public import Aurora.Choreo.Core
public import Aurora.Choreo.PqThresholdAndAborts
public import Aurora.Choreo.PqThresholdAndAborts.Checks
public import Aurora.Prob.FinProb
public import Aurora.Prob.OwlAgility
public import Aurora.Rewrite.Cert
public import Aurora.Rewrite.AurmCertEmit.Algebra
public import Aurora.Testing.AurmVectors
public import Aurora.Testing.JudgeBook
public import Aurora.Testing.NamingAndCustody
public import Aurora.Rewrite.AurmCertEmit.Core
public import Aurora.Rewrite.AurmCertEmit.GoalDigest
public import Aurora.Rewrite.AurmCertEmit
public import Aurora.Rewrite.Supercompile
public import Aurora.Rewrite.SupercompileStep
public import Aurora.Rewrite.Wqo
public import Aurora.Rewrite.SupercompileDrive
public import Aurora.Rewrite.SupercompileTerm
public import Aurora.Rewrite.SupercompileGuest
public import Aurora.Rewrite.CutLoop
public import Aurora.Rewrite.CutDpSearch
public import Aurora.Rewrite.CircuitCuts
public import Aurora.Rewrite.GuardedVerifier
public import Aurora.Rewrite.HypergraphRule
public import Aurora.Rewrite.HypergraphFootprint
public import Aurora.Rewrite.HypergraphFrame
public import Aurora.Rewrite.HypergraphSplice
public import Aurora.Rewrite.HypergraphMatch
public import Aurora.Rewrite.HypergraphRename
public import Aurora.Rewrite.HypergraphOrder
public import Aurora.Rewrite.HypergraphDpo
public import Aurora.Rewrite.HypergraphElementary
public import Aurora.Rewrite.HypergraphKaratsuba
public import Aurora.Rewrite.OpticCuts
public import Aurora.Rewrite.OpticOptimal
public import Aurora.Rewrite.OpticProjection
public import Aurora.Rewrite.ArenaCuts
public import Aurora.Exec.CircuitVerifier
public import Aurora.Rewrite.SlottedEGraph
public import Aurora.Rewrite.EqSat.Emit
public import Aurora.Rewrite.EqSat.WordFacts
public import Aurora.Rewrite.FutamuraLoop
public import Aurora.Rewrite.PresheafLattices
public import Aurora.Lift.MachineTable
public import Aurora.Lift.SkewMosaicCfg.Circuit
public import Aurora.Lift.SkewMosaicCfg.Ports
public import Aurora.Lift.SkewMosaicCfg.Program
public import Aurora.Lift.SkewMosaicCfg.Promotion
public import Aurora.Lift.SkewMosaicCfg.Stitch
public import Aurora.Lift.SkewMosaicCfg
public import Aurora.Mounts.SvmMount.SkewCfgLower
public import Aurora.Mounts.Rv64SailMount.SkewCfgLower
public import Aurora.Mounts.MountSemBridge
public import Aurora.Mounts.Rv64SailMount
public import Aurora.Mounts.SvmMount
public import Aurora.Mounts.JauneEvmMount
public import Aurora.Mounts.JauneEvmMount.SkewBlockCfg
public import Aurora.Mounts.VerifiedElfMount
public import Aurora.Mounts.ExternalCryptoFfi
public import Aurora.Link.SemanticType
public import Aurora.Hardware.Fabric.ConfidentialFabricsAndSddf
public import Aurora.Hardware.TimelineSilicon
public import Aurora.Hardware.Silicon.SiliconEquivAndCdc
public import Aurora.Hardware.Fabulous.BitstreamReadback
public import Aurora.Hardware.Tui.TrustedDisplayScanout
public import Aurora.Hardware.Physics.SosAndSlotboom
public import Aurora.Core.JudgeSpec.Hardware
public import Aurora.Target.TwoStratumReceiver
public import Aurora.Target.SbpfV3Emit
public import Aurora.Target.ZeroGcC99Wasm
public import Aurora.Target.CirctTimelineEmit
public import Aurora.Target.ChainPackage
public import Aurora.Target.StatementKernels
public import Aurora.Exec.PrivateWorkloads
public import Aurora.Meta.SkewVjeuxPipeline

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
- `Aurora.Proof.QromDuplex`: word duplex sponge, classical Fiat-Shamir bad-event counting, causal-log Merkle
  extraction, `[CDHZ25]` post-quantum capacity floor, and `CommonsMind` Stage-0 DA / VRF lease laws;
- `Aurora.Proof.MoeFold`: Verifiable sparse-MoE & MXFP4-E8M0 inference (`forwardL2` single HBM sweep,
  `RRR16` fault detection, `SABLE` QK split, and `HID` round-half-to-even / OTP scale blinding);
- `Aurora.Proof.OcpMxfp4AndTopK` validates packed OCP MXFP4 dots with exact BF16 replay
  and verifies stable integer top-k masks for MoE and sparse attention in one scan.
- `Aurora.Proof.Soundcalc`: Zero-Mathlib exact-rational QROM/ROM soundness calculator (`ExactRat`,
  Grover `powBits/2` grinding credit, `GF(2^192)`/`GF(2^256)`/`GentleWHIR`/`Akita+Whiteout` floors);
- `Aurora.Choreo.Core`: Choreographic endpoint projection and Tier-1 `QuickSilver` VOLEitH product checks;
- `Aurora.Prob.FinProb` & `Aurora.Prob.OwlAgility`: Finite-support probability monad, disjoint-footprint
  independence, DOM glitch security, bunched-frame UC emulation, and assumption-deprecation invalidation;
- `Aurora.Core.GuardedClock`: Clocked/stratified guarded recursion (`Tower`, `COFE`, `Later`, Banach/Nakano
  `gfix`, `guarded_lob` connected to `lob_cost_necessary`), `GPaco` fuel-free reactive `BiCTree` linking,
  and step-indexed higher-order `CapStore ≃ FinMap CapId (▷ SemPred CapStore)`;
- `Aurora.Rewrite.SlottedEGraph` & `Aurora.Rewrite.FutamuraLoop`: $\alpha$-invariant binder-slot e-graphs
  (`checkSlottedEq_sound`, `capturing_subst_rejected_by_slot_apartness`, `thetaLoop` hoisting) and
  checked two-operand RV64-H loop specialization (`futamura2_specialize_any_guest_sound`),
  with arithmetic cut search and cotangent execution in `Aurora.Rewrite.CutLoop`.
-/
