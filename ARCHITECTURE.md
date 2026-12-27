# Aurora — Normative System Architecture

*Aurora* (named after Ship in Kim Stanley Robinson’s *Aurora*) is a proof, programming and operating system developed in Lean `v4.37.1` under GNU AGPL-3.0. The [hosted frontend](docs/SURFACE.md) elaborates `aurora%` programs into intrinsic `Syntax.Term` values. Three questions govern the architecture. Which typed program does a handle denote? Which transformations preserve its observations? What evidence can a receiver replay under its own policy? Each boundary below has its own admission conditions.

This document is the single normative architectural reference for the repository. Where earlier exploratory notes in [`archaeology/01..17`](archaeology/) diverge from this file or [`archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md`](archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md), **this document and [`archaeology/18`](archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md) govern**.

---

## 1. The Four-Mode Polarized Adjoint & Staged Core: `(L_SkewRig ⇄ K_μ~μ) < M_s < G`

The design connects proof, compilation, hardware, circuits and capabilities through a multi-sorted, bunched, polarized adjoint core. The diagram gives the intended roles of the modes.

```text
                    G   (Static / Ghost Specification & Mathematical Proofs — erased at runtime)
                    ▲
                    │   erasure / ghost witnesses (0 downward runtime flow: ghost_no_downward_flow)
                    │
                   M_s  (Compile-Time Staged Meta-Level — 2LTT / DeLaM LNL NbE + Aff_M(Cell) virtualizer)
                  ╱   ╲
    quote/stage  ╱     ╲  ↑^{M_s}_K value thunks & co-dependent co-telescope schedules
   ⇑^{M_s}_L A  ╱       ╲
               ▼         ▼
       L_SkewRig[Σ_alg]  ⇄  K_μ~μ
  (Positive Direct Values,    (Negative Demand Coterms,
   FIP Memory, Wires &         Verifier Pullbacks α ↦ W^⊤α,
   Committed State Turns)      BiCTrees & Delimited Resumptions)
```

### 1.1 Programs, evaluation and admission

1. **Multi-sorted arithmetic.** `Aurora.Core.Syntax.Ty` includes words of arbitrary width, Booleans, unit, addresses, capabilities and algebraic values in a chosen regime. `bridgeCut_shared_bits_sound` proves that a literal word passed through the public bridge returns both embeddings of that same bit vector. Protocols using the pair must establish their own binding and cost claims.
2. **Staging.** `stageToCoreTerm_sound` covers affine programs with marked products. `stageHoM_evalSem_sound` covers polynomial generators with empty meta context and open Φ. The [loop compiler](Aurora/Rewrite/FutamuraLoop.lean) proves both a fixed counter example under register and meter premises and `futamura2_specialize_any_guest_sound` for successful specialization. The latter gives a traced exit or fuel-exhaustion prefix.
3. **Computational polarity (`L⁺ ⇄ K⁻`).** `letNeed` expresses sharing and `shiftCommit` materializes a cell. On the shared `CsrOpenHypergraph`, a `CompiledOptic` carries a forward computation and a reverse demand map. For a linear map W, pairing the forward tangent with α gives the same scalar as pairing the input tangent with Wᵀα. The Surface theorem requires successful compilation and graph executions with matching dimensions. [Boxed evaluation](Aurora/Core/HypergraphStackEval.lean) rejects linear boundary ports and restores the active caller prefix on success. Storage may grow.
4. **Capability framing.** `SplitView Δ l r` witnesses recombination of two views. The persistent context Φ and the touched footprint Δ let clients reason about a frame. Sharing storage and proof roots via codeword pages is a storage design objective beyond that split law.
5. **Verification policy.** `aurora-lint` inspects the compiled project environment. `--strict-telescopes` (first flag) seeks one closed fixture for recognized joint premises. `--no-choice` audits selected exports transitively. The [gate guide](foundations/06-oplss-hypermechanization-and-lean-monorepo.md) distinguishes the executable roots, hosted tools and separate Mathlib project.

### 1.2 The Six-Point Non-Associative `FIPGrade` `SkewRig` & Judgment Invariants

The six grades are `zero`, `uniq`, `lin`, `linExact`, `omega` and `bot`.
- **Closure capture.** `closure_lock` and `exact_closure_lock` reject scaling a unique or exact capture by `omega`. `mul_not_assoc` distinguishes (`omega` · `uniq`) · `omega` = `bot` from `omega` · (`uniq` · `omega`) = `omega`.
- **Checked execution.** Raw constructors can express a hidden store or a dropped ticket. `Term.evalPublic?` checks information flow and exact use. `evalPublic?_noninterference` compares publicly agreeing environments from the same machine state. Phase order constrains squeezes. Independence of an earlier message from future supplies also requires provenance and equality of the emitted prefix.
- **Three Folds Over One Normal Form**:
  1. `evalSem` returns the outcome and ordered observations of the executed branch.
  2. `costDynamicWcet` uses the larger branch cost in its execution model.
  3. `costStaticCircuit` counts both arms, tracking committed cells, algebraic degree and lookup ports.

---

## 2. Crypto-Agile Multi-Family Proof Spine (`AssumptionCone` × `ExtractorRegime`)

`PcsBackendFamily`, `AssumptionCone`, `ExtractorRegime` and `routeProofBackend` describe backend selection. The following portfolio includes design goals and external estimates. Routing establishes the selected policy fields. Each deployed backend still needs its own implementation, soundness argument and measurements.

1. **`.clearWitness` (`SlbcCheckC`)**:
   Direct exact-witness checking for small `.pub` claims (`0` cryptographic assumptions, `0` soundness error); statically forbidden for `.hid` secrets (`routeProofBackend_hid_never_clear`).
2. **`.voleInTheHead`**:
   Linear-in-wires symmetric GGM VOLE-in-the-head ([`Aurora/Proof/VoleInTheHead.lean`](Aurora/Proof/VoleInTheHead.lean), `routedProve` / `routedVerify` at 128-bit RBR `d = 6, reps = 26` with six `@[csimp]` tree-materialization rewrites) for small `< 10^4`-wire `.hid` capability, policy, descriptor, and zero-leak `numInputs = 0` private-escrow order books ([`VolePrivateLadderOrderProof.lean`](Aurora/Protocol/Markets/VolePrivateLadderOrderProof.lean)).
3. **`.hashCodewordBcs` (Straight-Line QROM, `0 B` Transparent Setup)**:
   - **`BinPcs` (`[CWYZ26]`) over `GF(2^192)`/`256`/`320`**: straight-line QROM extraction, fast recursive & on-chain verification, matching EIP-8288 `MULFIELD` and 1-tree `PrefixBinPcs` via the $\mathbb{F}_{p_{136}}$ split bridge;
   - **`WHIR` + `LiftWHIR` (`[DKT26]` proven Johnson bound)**: fast verification and online openings (`m = 8, f = 2` DEEP pre-lift);
   - **`TensorZoda` Stage-0 Unification**: pre-butterfly row-codeword commitment unifying `Umem`, DA, and PCS Merkle roots.
4. **`.latticeAjtaiFold` (First-Class Multi-Variety Lattice Folding & Commitments, `Module-SIS` `κ ≥ 2`)**:
   Usable across **any** workload (VM traces, one-hot lookups, Datalog/descriptors, collaborative MPC, or large weights — never restricted to static weights), parameterized over wide `256`-bit / `512`-bit power-of-two extension challenge fields to clear `Everyday80`/`Standard128` RBR (`challengeBits ≥ tierRbrBits`) and carrying explicit `AssumptionCone.moduleSis κ β` (`κ ≥ 2`) & `ExtractorRegime.rewindingRomMsis`:
   - **`Akita` + `SetupDeferral` + `Whiteout` Statistical Hiding**: flat `~46–79 KB` proofs from $2^{12}$ up to $2^{34}$, multi-commitment aggregation in one opening, and statistical hiding (`Whiteout`, zero harvest-now-decrypt-later risk);
   - **Pay-per-Support / One-Hot Ajtai Commitments**: addition-only commitments on bits/trits/one-hot pointers pairing natively with `Hotwire`/`Twist`;
   - **Threshold `co-Lattice` Collaborative MPC Proving**: linear homomorphism ($C(a + b) = C(a) + C(b)$) enabling $N$-party secret-shared proving.
   - **Semantic Honesty Invariants**: `.hid` workloads on `.latticeAjtaiFold` forbid `.unblindedRaw` (`routeProofBackend_hid_lattice_masked`, enforcing `.whiteoutStatHiding` or `.mpcSecretShared`), and callers demanding `requireStraightLineQrom = true` select straight-line extractable regimes (`routeProofBackend_strictQrom_excludes_rewinding`).

**Still Quarantined from Normative Admission**: rank-1 smooth-conductor lattice parameters (`κ = 1`, Kim `2026/3208`), disproved Reed–Solomon capacity conjectures (`[DKTZ26]`), narrow un-ground challenge fields, unblinded raw lattice openings on `.hid` secrets, double-mask outer-R1CS `IronSpartan`, and fractional-GKR `LogUp*`.

### 2.1 Shared Algebraic & Choreographic Spine (`MBP`, `JaggedLayout`, `PresSquares`, `FoldCore`, `Choreo`, `Rewrite`)

1. **Ground-Zero Open `FoldAcc`, `ArbitraryVkTreePcd`, & `RecursiveJoinBook` (`2025/611`)**:
   `FoldAcc` represents an open accumulator (`foldAccStep`, `foldCutCoReceipt_common_cut_sound`, `sparseRam_chain_telescope`); [`ArbitraryVkTreePcd.lean`](Aurora/Proof/ArbitraryVkTreePcd.lean) and [`TreePcdRomBridge.lean`](Aurora/Proof/TreePcdRomBridge.lean) fold arbitrary registered keys across binary trees with tethered Stage-0 hiding, classical `q`-query ROM merge counting, and optional `decideRootDistinct` key uniqueness; and [`RecursiveJoinBook.lean`](Aurora/Proof/RecursiveJoinBook.lean) (`KeccakShellWeld`) authenticates child-kind-tagged join compression under the circuit commitment. Generating arbitrary guest recursive books automatically from a declarative receiver specification remains open.
2. **Read-Once Scheduled `MBP` + Width-3 Jagged Placement + `TensorLayout ↪ MBP` (`Aurora.Proof.{MBP, JaggedLayout}`)**:
   Replaces giant wiring matrices with $O(|L|\cdot w^2)$ Read-Once Scheduled Matrix Branching Programs (`prefixLtMbp`, `powerOfTwoShiftMbp`, `xorDisplaceMbp`, `bitSwapTransposeMbp`), width-3 `jaggedIntervalMbp` + deterministic disjoint planner `planJaggedSegments_pairwise_disjoint`, and $\mathbb{F}_2$ Gauss-Jordan zero-bank-conflict `TensorLayout ↪ MBP`.
3. **Straight-Line Reductions & Boundary Hiding (`Aurora.Proof.{PresSquares, FoldCore}`)**:
   - **State-Restoration `RbrGhost` Counting**: constructive additive counting over `RbrGhost` (`rbr_round_state_restoration_bound`, `rbr_state_restoration_union_bound`, `rbr_state_restoration_doomed_init_round0`);
   - [`hotwire_mirror_unit_basis_exact`](Aurora/Proof/FoldCore/SealAndHotwire.lean) establishes the mirror identity for a unit table at an in-range index and a point of matching length. `hotwire_char2_weight3_refuted` gives a binary-field example where the entries sum to one but the mirror identity fails.
   - **Slot-First `BitZ` v4 (`MappedSumcheck`)**: exact bit/sign-flip channel $g^b = (1-b) + b\cdot g$ (`mapped_flip_channel_exact`, `mapped_flip_bound_exact`, `mapped_rbrGhost_scale`) + Gruen $g_1$-omission (`gruen_omit_g1_reconstruct_exact`) + Dao–Thaler SVO (`daoThaler_svo_bucket_accum_eq`);
   - **`SealC` + `OpeningShipped` + Frigo–Shelat Hilbert-90**: 2-equation blinded product (`sealC_blinded_product_iff`), involutive codeword fiber bijection (`maskedOpening_fiber_bijective`, `maskCodeword_char2_involutive`), and $M$-term squared-challenge char-2 1-square batch collapse (`frigo_shelat_batched_hilbert90_one_square`, instantiated on `GF2Ext3`).
4. **Mode-Indexed Choreographic EPP (`Aurora.Choreo.Core`) & 3-Reading Verifying Rewriter (`Aurora.Rewrite.Cert`)**:
   - `epp_runEndpoints_eq_jointRun` equates the projected endpoints and joint execution for the same ring, streams, witness, oracle data and challenges. Straight-line verifier lowering additionally needs success, stream agreement and a select law. Synthesizing a `BoundReceiver` from general choreography remains open.
   - `EquivCert3` carries semantic equality and validity-preserving witness maps in both directions. `RewriteCert` adds directed cost dominance. A stored `rbrDelta` needs a separate justification for its use as a soundness bound.

### 2.2 External reuse plan

These are upstream components and integration targets. Using one in an executable requires evidence for the chosen implementation, representation and calling convention.

- **Lean 4**: `Verified-zkEVM/CompPoly` (`Apache-2.0`, `0` Mathlib runtime `NTTFast.Packed` / `Mont64x4` / `BF128Ghash`), `Verified-zkEVM/ArkLib` (`[CWYZ26]` `AffineCombiner`, `[DKT26]` `johnson_lineMCA_probability`, `ZeroCheckGruen`), `a16z/binary-jolt` (`BinaryJoltQed` Sail RV64IM refinement & `OneHotMirror`), `Blake3.lean` & `hash-specs`.
- **Verified Native ASM/C Behind Semantic `⟦τ⟧` FFI**: `awslabs/s2n-bignum` (`Apache-2.0`/`MIT-0` HOL Light verified x86-64/ARM64 `.o` bytes checked via ELF semantics), `formosa-libjade` (`CC0`/`Apache-2.0` Jasmin/EasyCrypt `Spectre-sct` ML-KEM/ML-DSA/Keccak4x), `fiat-crypto` (`p61`, $2^{176}-233$), and in-house `GF(2^{64/192/320})` tower + SPIR-V `duplex_round.comp` equivalences.

---

## 3. Arena identity, certificate replay and judge policy

**Identity.** The 24-tag `HomoiconicArena` uses `AuroraOp` with a 15-op `KernelOp` sublanguage. `CamSummary64v2` packs a five-bit tag, `hasHid`, `hasGhost`, `sealSym`, +1-shifted `freeDepth16` (zero closed, sticky 65535) and a `hash40` bucket filter. [`findExactAux_iff`](Aurora/Core/ABTAndCAM/Intern.lean) requires full node equality in the valid prefix. A hash hit alone grants no identity.

**Execution.** For the expected scope and result sort, `ArenaDecoder.read_iff` characterizes representation plus admission. `quoteAdmitted_total_and_rep` needs a valid initial arena, admission and room. `runPublic_iff` requires a public label and sufficient expanded-node budget and recovers the complete `evalSem` result, including traps and observations.

**Replay.** `ConvTape` yields raw `ConvRel E U` on endpoint readbacks, using `NatIndex`-backed postorder subterm indexing, an order-independent worklist congruence sweep (`.sweepCong`), and shared bottom-up `evalPrim64` memoization. `ArenaDerivTape` checks ground schemas under a trust ceiling and Löb allowance, with semantic interpretation under `SoundRules`. `ConvDag` and `DerivDag` memoize shared DAG handles in `Array` tables while preserving their list specifications via `@[csimp]`. Dependent typing is checked bidirectionally (`Checker.lean`) with single-inference `elimEq`, single-pass `cut` regrading, and short-circuit grade-zero erasure.

**Authority.** `JudgeSpec` requires soundness on acceptance, `mono_budget`, `mono_trust`, an accepted example, a refused example and an existential claim-separation example (`bindsClaim`). A caller still pins its particular goal, environment, rules and budget. `lob_cost_necessary` distinguishes allowances zero and one for a specific two-step derivation.

---

## 4. The Five-Primitive Semantic OS, `Aul4`, & Decentralized Multiplayer Projections (`Aurora.OS.Kernel`)

### 4.1 Five Orthogonal Capability & Real-Time Primitives

1. **16-ary Fixed-Guard `CapNode` vs. Zero-Authority `DataLeaf` (`resolveCap`)**:
   Suffix-routing capability resolution in bounded hops (`maxHops`), enforcing `interfaceVk`, `wcet ≤ donatedSc.headRefill`, and `membrane` across `CellEndpoint | RemoteMount | SoonMount | MountStub`.
2. **`SpaceBank` CDT (`BankTable`, `revokeBank`)**:
   Cross-bank capabilities install a local `MountStub(childBankId, subroot)`; `revokeBank` flips one `BankTable` entry in $O(1)$ without charging host quota, while content-addressed `roSensory` pages remain immutable.
3. **Sporadic `seL4-RT` `SchedCtx` (`(budgetB, periodT, maxRefills)`) + Upstream Boost**:
    enforces deterministic real-time isolation and propagates caller scheduling bands upstream across `SoonSlot` dependencies.
4. **Caller-owned generational slots.** [SoonSlot](Aurora/OS/Kernel/SoonSlot.lean) checks reservations, disjoint resources and generation fences. Software abort can return the held view. DMA abort enters a drain state. `migrateResumption_eval_sound` needs a migration adapter and successful pull, original execution and push.
5. **`BeltLatch` and upgrade admission**
   - `BeltLatch` tracks `(lairId, seq, head)` with 2-header self-proving equivocation detection (`detectEquivocation_never_slashes_honest`) and signed `DeltaVec` conservation.
   - `UpgradeBundle` uses the same term for execution and measurement. [`ParetoRatchetCert`](Aurora/OS/Kernel/Ratchet.lean) handles same-layout projected simulation (`obsProj stNew = obsProj stOld`), while [`SkewParetoRatchet`](Aurora/OS/Evolution/SkewRatchet.lean) lifts upgrades across distinct concrete state representations (`C_old` $\leadsto$ `C_new`) anchored to a shared abstract floor `A`: `executeLiveExit` departs directly from the holder's migrated concrete state (`migrateAcrossSkew_sound`, `migrateAlongChain`), `parallelStackCommutes` and `selectivePocketBarrier` preserve off-holder frames (`frameIdle`), and [`ReflectiveEqSatRatchet`](Aurora/OS/Evolution/ReflectiveEqSatRatchet.lean) compiles 64-bit `Prim64` `EqSat` $\to$ `AURM` $\to$ witness-private `ZkBook` (`PinnedUpgradePolicy`) upgrades into a `9,122`-wire 384-bit WHIR `.aprf` circuit.

### 4.2 Decentralized Multiplayer Scene & Proof Projections

The multiplayer workspace design projects capability-partitioned state into `Grove` media objects. The following are design goals beyond the implemented operator gate.
- **Multiple Live Projections Over One Typed State**: `λ_Widget` push lenses render 3D spatial viewports, proof goal/cut DAGs, timeline tracks, and node graphs simultaneously over `Sensory` snapshots without copying underlying codeword pages.
- **Unified Operator Discipline**: UI gestures, keyboard actions, and automated/LLM scripts invoke the exact same typed operators (`law` invariant-enforcing transitions, stranger-pays `rule` crank steps, and state-only `want` convergence goals), emitting replayable derivations and `CoReceipt` turns.

---

## 5. Canonical Lean `v4.37.1` Module Map

| Module | Role & Key Mechanized Guarantees |
|---|---|
| [`Aurora/Prelude/Basic.lean`](Aurora/Prelude/Basic.lean) | Canonical zero-Mathlib `CommRingModel`, `ExactRat`, 24-round FIPS-202 `keccakF1600`, `Hash256` / 384-bit QROM `Digest384` Merkle binding, `StepObs`, and `MonotoneRecordedProjection` |
| [`Aurora/Gate/NoScar.lean`](Aurora/Gate/NoScar.lean) | Declarative two-stratum axiom policy (`Aurora.Gate.allowedPropAxiomNames`, `Aurora.Gate.rejectedTrustAxiomNames`) enforced whole-environment by [`Aurora/LintMain.lean`](Aurora/LintMain.lean) (`aurora-lint`) with `grind` intact |
| [`Aurora/Core/ModesAndGrades.lean`](Aurora/Core/ModesAndGrades.lean) | 6-point non-associative `FIPGrade` `SkewRig` (`closure_lock`), strict `UsageGrade ↷ FIPGrade` module, `(L ⇄ K) < M_s < G`, `ghost_no_downward_flow` |
| [GIDesc](Aurora/Core/GIDesc.lean), [Derivative](Aurora/Core/GIDesc/Derivative.lean) and [CreditZipper](Aurora/Core/GIDesc/CreditZipper.lean) | `Orn₀` erasure, word-count equality for closed frames and slab restoration for `StoreTyped` traversals |
| [ABT and CAM](Aurora/Core/ABTAndCAM.lean) | `KernelOp` inside `AuroraOp`, exact interning, packed `CamSummary64v2` and seal-sensitive unfolding under environment consistency |
| [BunchedUmem](Aurora/Core/BunchedUmem.lean) | Three-index `SplitView`, `pcmCore`, support recombination and generational leases |
| [Syntax](Aurora/Core/Syntax.lean) and [ArenaDecoder](Aurora/Core/ArenaDecoder.lean) | Intrinsic evaluation, public admission, checked quotation and bounded execution |
| [DependentTyping/Confluence](Aurora/Core/DependentTyping/Confluence.lean) | `ParRedABT.confluent` joins two parallel-reduction paths under the same environment and unfold set |
| [OpenHypergraph](Aurora/Core/OpenHypergraph.lean) and [HypergraphStackEval](Aurora/Core/HypergraphStackEval.lean) | CSR optic spine, `evalBoxedSubNet_eq_evalRegime` and `evalBoxedSubNet_restores_caller_stack` |
| [ScopedFoldEngine](Aurora/Core/ScopedFoldEngine.lean) and [SpatialVCGen](Aurora/Core/SpatialVCGen.lean) | Typed transfer via local laws, interruptible IPC verification conditions and stale-generation rejection |
| [Surface](Aurora/Surface/ProgramSyntax.lean), [WitnessVerifier](Aurora/Surface/WitnessVerifier.lean) and [OpticVerifier](Aurora/Surface/OpticVerifier.lean) | Hosted `aurora%`, fixed-public witness equivalence on successful compilation with sufficient meter, conditional graph duality |
| [TacCertCut](Aurora/Surface/TacCertCut.lean) | Goal-bound domain replay and separate typed term checking |
| [C4Telescope](Aurora/Lithium/C4Telescope.lean) and [SchemaLens](Aurora/Lithium/SchemaLens.lean) | Checked ancestor order and lazy/eager agreement for admitted migrations with a supplied lens |
| Lithium [EvalLi](Aurora/Lithium/EvalLi.lean), [ProgRefine](Aurora/Lithium/ProgRefine.lean) and [ObligationCone](Aurora/Lithium/ObligationCone.lean) | Separation, program triples about `evalSem` and dependency-sensitive discharge |
| [ZkBook](Aurora/Lithium/ZkBook.lean) | One rank-one circuit whose private wires carry a hidden arena, conversion and derivation tapes and a refutation. [Satisfied rows](Aurora/Lithium/ZkBook/Regions.lean) decode to data the kernel's checkers accept. [Installation](Aurora/Lithium/ZkBook/Execution.lean) from proof bytes holds up to a named collision of the proof system |
| Target [BoundReceiver](Aurora/Target/BoundReceiver.lean) and [ChainPackage](Aurora/Target/ChainPackage.lean) | Bound inputs, forward acceptance transport and [five target formats](proof-machine/04-receivers-recursion-and-chains.md) covering C99, Wasm, sBPF, EVM and CIRCT hardware |
| [`Aurora/Core/Polygraph.lean`](Aurora/Core/Polygraph.lean) | Proof-relevant `Type`-valued `Rewrite3` & `SuperOpt4` (`Orn₀` zero-word erasure), dependent Finster–Mimram `CaTT` telescopic typing, and multi-port bi-contextual Guiraud $\mathcal{O}(X,Y,M)$ functor |
| [Staging](Aurora/Meta/HigherOrderNbe.lean) and [TowerCollapse](Aurora/Meta/TowerCollapse.lean) | Generator-specific value and degree bounds, fixed-image simulation with sufficient credit |
| [TowerRv64](Aurora/Meta/TowerRv64.lean) | An image of 32-bit RV64 words is fetched and decoded by the mount, collapsed to one Core term, and related to the reference machine step for step. Register-only instructions: no loads, stores, right or variable shifts, 32-bit forms or division |
| [PolarizedCompile](Aurora/Meta/PolarizedCompile.lean) | First-order terms become System D commands that compute on encoded inputs supplied at run time. Compilation sees neither environments nor machine state. Nothing that writes state, touches memory or reads the transcript is compiled |
| [JudgeSpec](Aurora/Core/JudgeSpec.lean) | Conversion and derivation tapes, list compatibility and explicit trust contracts |
| [AuroracMicro](Aurora/MicroKernel/AuroracMicro.lean) | `verifyAurmBundle_sound` binds a conversion pair to the pinned derivation. [C99 `aurorac-micro`](c99/aurorac_micro.c) has a [reported static footprint](foundations/03-staging-nbe-and-supercompile.md) < 150 KiB and finite differential checks. Peak usage and universal C refinement remain open |
| [MBP](Aurora/Proof/MBP.lean) | `mbp_evalMleFast_eq_mle2` requires a read-once schedule. Examples include `prefixLtMbp`, `powerOfTwoShiftMbp`, `xorDisplaceMbp` and `bitSwapTransposeMbp` |
| [`Aurora/Proof/PresSquares.lean`](Aurora/Proof/PresSquares.lean) | Recorded-read `trace_sound_exact`, prefix-causal `Recv`/`RbrGhost`, `ℙres` `reindex_sound`, `hvzk_comp_defect_add` |
| [`Aurora/Proof/JaggedLayout.lean`](Aurora/Proof/JaggedLayout.lean) | Width-3 `jaggedIntervalMbp`, `planJaggedSegments_pairwise_disjoint`, $\mathbb{F}_2$ Gauss-Jordan `TensorLayout ↪ MBP` |
| [`Aurora/Proof/FoldCore.lean`](Aurora/Proof/FoldCore.lean) | [State restoration, sumcheck and CWYZ folding](Aurora/Proof/FoldCore/StateRestorationAndSumcheck.lean), [SealC, masked openings and Hotwire](Aurora/Proof/FoldCore/SealAndHotwire.lean), [sparse RAM, `foldAccStep` and cut receipts](Aurora/Proof/FoldCore/RamAndAccumulator.lean), [backend dispatch and binary towers](Aurora/Proof/FoldCore/BackendAndBinaryTowers.lean) |
| [`Aurora/Choreo/Core.lean`](Aurora/Choreo/Core.lean) | [Mode-indexed protocols, joint execution and RBR counting](Aurora/Choreo/ProtocolAndRbrTree.lean), [branch merging and projection](Aurora/Choreo/MechBranchingEpp.lean), [verifier lowering, VEIL and branch replay](Aurora/Choreo/VerifierAndVeil.lean), [endpoint equivalence, erasure, witness extraction and offline cuts](Aurora/Choreo/EppAndOfflineCut.lean) |
| [Rewrite certificates](Aurora/Rewrite/Cert.lean) and [AURM emission](Aurora/Rewrite/AurmCertEmit.lean) | Symmetric exploration, directed extraction and closed equality replay under pinned kernel rules |
| [`Aurora/Lift/MachineTable.lean`](Aurora/Lift/MachineTable.lean) | The shared one-step region language and `Table M Sig` interface (`residualize_sound`, `table_bunched_frame_rule`, `table_sydtv_refines_all_n`) that every machine under `Aurora/Mounts` instantiates; a SPIR-V word scanner. The byte-decoded RV64 table lowers to `Aurora.Core.Syntax.Term` in [`CoreLower`](Aurora/Mounts/Rv64SailMount/CoreLower.lean) (`lowerStep_sound`), for every instruction except division, remainder and the high products (`sem_lowerable_iff`). TLB hoisting is `Aul4.hoisted_twostage_tlb_sound`, instantiated on the mounted RV64 table by `rv64Sail_hoisted_tlb_equiv` |
| [`Aurora/Link/SemanticType.lean`](Aurora/Link/SemanticType.lean) | Two-run relational machine-code contract `InhabitsSemFn` (`sem_link_seq`, `inhabitsSemFn_weaken_budget`, `sydtv_cert_inhabits_semFn`), translation validation of straight-line blocks stated directly against it (`sailAluBlock_inhabits_semFn` on the decoded RV64 ROM, with the Core term `lowerStep` emits), lock-step `BiCTree` refinement (`linkBiCTree_congr`), uniform-policy `KnoxIPR`, and reset-delimited `KnoxDualIPR` with an arbitrary-wire emulator and a retrieve-only PIN circuit |
| [OS kernel](Aurora/OS/Kernel.lean) and [ratchet](Aurora/OS/Kernel/Ratchet.lean) | Capability routing, banks, scheduling, slots, belt and `ParetoRatchetCert` with projected success simulation |
| [`Aurora/Hardware/TimelineSilicon.lean`](Aurora/Hardware/TimelineSilicon.lean) | Event-bounded signal stability, active-hue transitions, color revocation, DMA cancellation and 8×8 brick recombination for integer and carryless products |
| [`Aurora/OS/SoonvarAndMembrane.lean`](Aurora/OS/SoonvarAndMembrane.lean) | Generational leases, refunds, rotation chains and sorted public nullifier merging |
| [`Aurora/OS/BlenderGrove.lean`](Aurora/OS/BlenderGrove.lean) | Shared operator gate for humans and agents, quiescent widget behavior, signed Grove operations authorized by attenuating grant chains from the scene owner, revocation by an issuer above the grant and decided by hash-linked block history (no sender clocks), convergence, and Grove decomposition with its recomposition theorem |
| [`Aurora/Protocol/CustodyAndSettlement.lean`](Aurora/Protocol/CustodyAndSettlement.lean) | Masked MAC residuals, pre-opening view coupling, conditional signature counts for positive survival, unit-difference interpolation and settlement accounting |
| [`Aul4/KernelSpec.lean`](Aul4/KernelSpec.lean) | One kernel state and step (`kernelStep`): objects are reached only by capability pointers resolved in the caller's own capability space, with a whole-kernel invariant, no amplification, lasting revocation, atomic refusal across all syscalls (`kernelStep_error_preserves_state`), and per-context time isolation; `Orn₀` TCB erasure, 15-read `Sv39×Sv39x4` nested walk, `hoisted_twostage_tlb_sound`, dirty-bit and canonical-address faults, direct TLB equivalence and a self-modifying PTE counterexample |
| [`Aurora/Meta/SkewTower/`](Aurora/Meta/SkewTower/Base.lean) & [`Aurora/Core/PadCoupling.lean`](Aurora/Core/PadCoupling.lean) | `Type`-valued `CompCat`, out-of-phase `(B₁ × B₂) ↓ Δ_M` `composeViaCospan`, Niefield `CellEqIso`, `stitchPartialSkewImpl` / `stitchSkewExact`, and triangular uniform-box OTP pad distribution (`evalSem_pad_uniform`) |
| [`Aurora/OS/Evolution/SkewRatchet.lean`](Aurora/OS/Evolution/SkewRatchet.lean) & [`ReflectiveEqSatRatchet.lean`](Aurora/OS/Evolution/ReflectiveEqSatRatchet.lean) | Representation-changing `SkewParetoRatchet`, in-flight `executeLiveExit`, `migrateAlongChain`, 14-conjunct `parallelStackCommutes`, `selectivePocketBarrier`, reified `wcetSteps` header verification, and `9,122`-wire 64-bit `Prim64` reflective `EqSat` $\to$ `AURM` $\to$ `ZkBook` `.aprf` circuit |
| [`Aurora/Exec/CircuitDynamic.lean`](Aurora/Exec/CircuitDynamic.lean), [`CircuitWholeViewZk.lean`](Aurora/Exec/CircuitWholeViewZk.lean), [`CircuitStage0RomZk.lean`](Aurora/Exec/CircuitStage0RomZk.lean), [`KeccakGkr384.lean`](Aurora/Exec/KeccakGkr384.lean) & [`InCircuitJoinSplit/AuthenticatedPacked.lean`](Aurora/Exec/InCircuitJoinSplit/AuthenticatedPacked.lean) | Salted 2-table `[f_wit, f_mask]` 384-bit WHIR dynamic circuit prover/verifier, whole-view pad/coset bijection composed with salted Stage-0 ROM games, canonical statement/12-frame absorb injectivity, in-circuit 24-round `KeccakGkr384` cubic sumcheck + depth-16 quaternary `Pool5` JoinSplits, C99 emitter ([`EmitCircuit384.lean`](Aurora/Exec/EmitCircuit384.lean)), and Solana sBPF receiver ([`AgaveWhir384.lean`](Aurora/Target/AgaveWhir384.lean)) |
| [`Aurora/Proof/MosaicHolography.lean`](Aurora/Proof/MosaicHolography.lean), [`TensorCarryKeyWeight.lean`](Aurora/Proof/TensorCarryKeyWeight.lean), [`SpartanSingleOpening.lean`](Aurora/Proof/SpartanSingleOpening.lean), [`ArbitraryVkTreePcd.lean`](Aurora/Proof/ArbitraryVkTreePcd.lean), [`TreePcdRomBridge.lean`](Aurora/Proof/TreePcdRomBridge.lean), [`RecursiveJoinBook.lean`](Aurora/Proof/RecursiveJoinBook.lean), [`VoleInTheHead.lean`](Aurora/Proof/VoleInTheHead.lean) & [`ZodaStateDiffDa.lean`](Aurora/Proof/ZodaStateDiffDa.lean) | Zero-adapter Boolean subcube lifting, $\Pi_{\text{GBF2}}$ holographic structure folding, $O(\log N)$ bit-carry progression `MBP`s, single-opening Virtual-Spartan leaves (`5,640 B`), arbitrary-VK tree PCD + classical `q`-query ROM merge bridge + `KeccakShellWeld`, `@[csimp]`-memoized GGM `VoleInTheHead` (`4,206×`), and same-root Welch–Berlekamp bounded-distance Stage-0 ZODA state-diff recovery |
| [`Aurora/Lift/SkewMosaicCfg.lean`](Aurora/Lift/SkewMosaicCfg.lean) & [`Aurora/Mounts/JauneEvmMount/SkewBlockCfg.lean`](Aurora/Mounts/JauneEvmMount/SkewBlockCfg.lean) | Multi-region tiered control-flow books with 3-gear dispatch, stack/memory/storage/`TLOAD`-`TSTORE` forwarding, `KeccakSpanPort`s, and `stitchPartialSkewImpl` refinement for [`Rv64SailMount.SkewCfgLower`](Aurora/Mounts/Rv64SailMount/SkewCfgLower.lean) (Unicorn), [`SvmMount.SkewCfgLower`](Aurora/Mounts/SvmMount/SkewCfgLower.lean) (LiteSVM), and Cancun EVM (`Py-EVM`) |
| [`Aurora/Prob/OwlAgility/Emulation.lean`](Aurora/Prob/OwlAgility/Emulation.lean) & [`soundness/AuroraSoundness.lean`](soundness/AuroraSoundness.lean) | Polynomial-functor `OracleComp` budgeted emulation (`roPrf_tv_le_of_withinBudget`, `oracleEmulates_frame_withinBudget`), and Mathlib `v4.37.1` proofs for 2-table `[1, γ]` WHIR MCA ([`ExecWhirSoundness.lean`](soundness/AuroraSoundness/ExecWhirSoundness.lean)), Carlyle–Paz width-3 jagged tightness ([`HankelAndLayoutMathlib.lean`](soundness/AuroraSoundness/HankelAndLayoutMathlib.lean)), [`ZodaEscapeDa.lean`](soundness/AuroraSoundness/ZodaEscapeDa.lean), [`ConvexHullFarkasMarkets.lean`](soundness/AuroraSoundness/ConvexHullFarkasMarkets.lean), [`CompressedOracleQrom.lean`](soundness/AuroraSoundness/CompressedOracleQrom.lean), and [`BunchedLilacEris.lean`](soundness/AuroraSoundness/BunchedLilacEris.lean) |
| [`Aurora/Protocol/Markets/`](Aurora/Protocol/Markets/DealerlessTrioFlowClearing.lean), [`Protocol/Naming/`](Aurora/Protocol/Naming/CyclotomicActiveVpirToprf.lean), [`Protocol/Custody/`](Aurora/Protocol/Custody/GgmTicketsAndAnonRecovery.lean), [`Choreo/PqThresholdAndAborts.lean`](Aurora/Choreo/PqThresholdAndAborts.lean) & [`Exec/CatgradMosaicMxfp4.lean`](Aurora/Exec/CatgradMosaicMxfp4.lean) | Dealerless `(1, 3)` & `(d, N)` RSS Walrasian clearing (`DealerlessTrioFlowClearing`, `DealerlessTrioActiveSoundness`, `DealerlessGeneralRssClearing`, `aurora-flow-clear`) + zero-leak `numInputs = 0` [`VolePrivateLadderOrderProof.lean`](Aurora/Protocol/Markets/VolePrivateLadderOrderProof.lean) + signed `OwingPort` & Farkas/Bernstein clearing; cyclotomic `vPIR` + short-coefficient `(t, N)` LWR `TOPRF`; GGM `PuncturableTickets` + `CommitWithVote` + `ChainSealedFifoClearing`; PQ `(t, N)` EPP; active-only Top-$K$ MXFP4 MoE |
| [`Aurora/HolMeta/OleanPaperVerify.lean`](Aurora/HolMeta/OleanPaperVerify.lean) & [AuditMain](Aurora/AuditMain.lean) | `aurora-paper-verify` checks all 39 `.olean` theorem/definition quotes and Tarjan-SCC axiom masks in [`docs/papers/aurora-skew-mosaic/`](docs/papers/aurora-skew-mosaic/README.md); `aurora-audit` runs 116 executable regression and tamper-rejection checks |
