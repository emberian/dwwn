# Aurora — Sovereign Proof, Programming, and Operating System

*Aurora* (named after "Ship" in Kim Stanley Robinson's *Aurora*) is a sovereign proof, programming, and operating system developed in Lean `v4.37.1` under **`GNU AGPL-3.0`** ([`LICENSE`](LICENSE)). Its normative system architecture is specified in [`ARCHITECTURE.md`](ARCHITECTURE.md), its stage-gated build and verification DAG is governed by [`WORKDAG.toml`](WORKDAG.toml), and its primary-source proof-system audit and external verified reuse plan are established in [`archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md`](archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md).

**[Write a checked program in Lean](docs/SURFACE.md).** `aurora%` elaborates phase-indexed programs to `Syntax.Term`. Start with arithmetic or a load and store. The public export checks exact use and information flow. The word verifier, witness verifier, spatial logic and scalar optic each accept a different subset.

- **Core.** The [24-tag `HomoiconicArena`](Aurora/Core/ABTAndCAM.lean) extends the 15-op `KernelOp` language. `CamSummary64v2` packs sticky shifted depth and a `hash40` bucket filter. Interning compares full nodes. [ArenaDecoder](Aurora/Core/ArenaDecoder.lean) checks a handle against the expected scope and result sort.
- **Staging.** [`stageToCoreTerm_sound`](Aurora/Meta/StageAffine.lean) counts one committed cell per marked product. Affine additions and scales remain as syntax but require no commitments. [`stageHoM_evalSem_sound`](Aurora/Meta/KripkeNbe.lean) gives value agreement and degree at most two for polynomial generators with empty meta context.
- **Polarity.** [OpenHypergraph](Aurora/Core/OpenHypergraph.lean) shares the `CsrOpenHypergraph` representation with the `L⁺ ⇄ K⁻` optic. [HypergraphStackEval](Aurora/Core/HypergraphStackEval.lean) restores the active caller stack on successful boxed evaluation.
- **Replay.** [AURM](Aurora/MicroKernel/AuroracMicro.lean) binds `ConvTape` conversion to `ArenaDerivTape` derivation. `ConvDag` and `DerivDag` are list interfaces. The [C99 `aurorac-micro` checker](c99/aurorac_micro.c) has finite differential coverage. The [rooted book](Aurora/Lithium/ZkBook.lean) runs generated constraints over host-prepared rows.
- **Build and verification.** The [root project](lakefile.lean) uses `aurora-lint` with the [NoScar policy](Aurora/Gate/NoScar.lean). [Soundness](soundness/) imports Mathlib separately. See the [gate guide](foundations/06-oplss-hypermechanization-and-lean-monorepo.md) for strict options.

For runnable artifacts see the [compiler statements](docs/COMPILE_STATEMENTS.md) and [chain deployment examples](docs/CHAIN_PACKAGES.md). The [receiver chapter](proof-machine/04-receivers-recursion-and-chains.md) spells out the proof and cost boundaries for each target.

## Architecture Map

This map spans implementations, design targets and ancestor results. See the [module map](ARCHITECTURE.md) for proof scope and [WorkDAG](WORKDAG.toml) for engineering dependencies.

```
  [protocols-and-roadmap/]
    ├── 01-authmesh-dreggfi-and-onion.md      ObliviousNaming, EpochPIR, 4 PQ encryption profiles, adaptor
    │                                         PTLCs, GR(2^128,d) Dark CoW, 180B SURBs, pqtlsn, IC economics
    ├── 02-verifiable-confidential-ai-poa.md  3-Gear zkML (PIR probes, K^- Optic pullback + @Hid MXFP4/D1b,
    │                                         FoldAcc streaming), vCKKS RNS Matrix-FHE, DORAM, POA
    ├── 03-bootstrap-and-oracle-answers.md    Answers to Dec-2026 Metatheory Q1–Q20 & Lean 4.37.1 monorepo plan
    └── 04-dreggfi-dregglend-and-dark-venues.md  32B BonsaiVault + 0-omniscience BDLOP, DreggLend (RiskCone,
                                              Reverse-Kelly, PT/YT), superfluid Flow/am-AMM/Orbital/Prop-AMM,
                                              RatchetGate B-spline dark futarchy, ZK-Sharpe & provenance
                    ▲
                    │
  [semantic-os/]
    ├── 04-adjoint-gui-and-grove-media.md     λ_Widget multiplayer push lenses, Grove graph-CRDT live books,
    │                                         SemidirectGsp, SupportSheaf O(log n) views, law/rule/want ops
    ├── 03-open-world-soonvars-and-portals.md BranchRights, <P|B|Q> cut-elimination trust dial, CoReceipt (A\B)
    │                                         + DA JointOpening, 7-mode Soonvar<T>, 4 Anchorcalls + 2 Powercalls
    ├── 02-umem-sel4rt-and-resumptions.md     16-ary fixed-guard CapNode vs Codeword-IS-Storage DataLeaf,
    │                                         SpaceBank O(1) revoke, seL4-RT SchedCtx, pcmCore SoonSlot resumptions
    └── 01-panzk-semvm-and-zklean.md          Rooted ZkBook, ParetoRatchetCert,
                                              checked C4 order, schema lenses and scalar Pancake
                    ▲
                    │
  [machines-and-silicon/]                     [proof-machine/]
    ├── 01-isa-lifting-and-binary-tv.md         ├── 01-aff-programs-and-index-mbps.md
    │     Stage-2 NbE lifters (Sail RV64,       │     Affine forms without commitments, Read-Once Scheduled MBPs,
    │     Svm sBPF, Jaune EVM) & AuroraIslaris  │     width-3 jagged placement, F2 TensorLayout ↪ MBP, Twist/Hotwire
    │     binary TV + s2n-bignum/libjade ⟦τ⟧   ├── 02-oracle-algebra-and-hiding.md
    ├── 02-hardware-rtl-and-physics.md          │     Prefix-causal PresSquares, Gruen + Dao-Thaler SVO, [CWYZ26]
    │     MLIR CIRCT + SiliconEquiv RTL,        │     JointOpening, SealC + OpeningShipped + Hilbert-90 1-sq ZK
    │     FABulous bitstream cones, TUI, SOS    ├── 03-multi-algebra-backends.md
    ├── 03-tigerstyle-storage-transports-and-rack.md  Multi-sorted AlgRegime + straight-line bridgeCut (BitZ v4),
    │     Parametric TigerStyle, NVMe ZNS       │     GF(2^192) BinPcs, WHIR/LiftWHIR [DKT26], <1.38M-gas Fp136,
    │     Codeword-IS-Storage, SPDM + PCIe      │     StreamingVole, CompPoly/ArkLib/BinaryJoltQed verified reuse
    │     IDE/TDISP -> 180B SURBs, (t,N) blades └── 04-receivers-recursion-and-chains.md
    ├── 04-aul4-cross-arch-microkernel.md             Shell + VOp, C99, Wasm, sBPF, EVM, CIRCT
    │     aul4 (Aurora L4): Orn₀ feature-parametric   Planned choreography lowering and recursive
    │     cross-arch kernel/HYP, 3-cell fastpaths,    CycleSound emitter
    │     lazy VCPU/FPU tokens, 15x hoisted 2-stage TLBs
    └── 05-capability-tcu-and-systolic-codesign.md
          Region-tagged SkewRig TCUs (0 HBM tag tax),
          tri-modal PAST (RNS30 II=2 per tile, II=1 per pair),
          Layout=MBP & in-situ FoldAcc forward tap
                    ▲                                                 ▲
                    └────────────────────────┬────────────────────────┘
                                             │
  [foundations/]  (backed by primary-source dossiers in [archaeology/01..18] & live [atlas/index.html])
    ├── 06-oplss-hypermechanization-and-lean-monorepo.md  aurora-lint, ScopedFoldEngine,
    │                                                     separate soundness project, planned AuroraSOGAT
    ├── 05-uc-agility-evolution-and-open-world.md  Straight-line QROM UC, ⟦τ⟧ agility, sheaf domains, RatchetGate
    ├── 04-arrows-refinement-and-judges.md    Type-valued 3-/4-cells, ℙres squares, ConvTape/ArenaDerivTape, LobCost
    ├── 03-staging-nbe-and-supercompile.md    2LTT vs □ vs ThunkVal, Aff_M(Cell) LNL NbE, sticky CamSummary64v2
    ├── 02-skewrig-fip-and-memory.md          6-point SkewRig, 3-index SplitCtx/SplitView (Φ ; Δ), System D, leases
    └── 01-polarized-adjoint-core.md          Lean-4.37.1 (L_SkewRig[Σ_alg] ⇄ K_μ~μ) < M_s < G, multi-sorted Syntax,
                                              bridgeCut, 3 folds, 24-tag AuroraOp arena, Controlled Unfolding
```

---

## Document Directory

### 0. Normative Root Anchors
- [Architecture](ARCHITECTURE.md) covers the four modes, proof spine, tape checkers, semantic OS and Lean module map.
- [WorkDAG](WORKDAG.toml) tracks engineering dependencies and verification gates.

### I. Logical Foundations & OPLSS Hypermechanization (`foundations/`)
1. [The polarized adjoint and staged core](foundations/01-polarized-adjoint-core.md) connects intrinsic syntax to typed arena admission and graph execution.
2. [SkewRig and memory](foundations/02-skewrig-fip-and-memory.md) covers grades, three-index splitting, ornament erasure, typed zipper traversal and the gap to native allocation bounds.
3. [Staging and supercompilation](foundations/03-staging-nbe-and-supercompile.md) separates commitments from instructions, machine simulation from resident self-hosting and checker size from memory budgets.
4. [Arrows, refinement and judges](foundations/04-arrows-refinement-and-judges.md) covers symmetric certificates, directed extraction, cut optimization and replay.
5. [05 — Universal Composability, Cryptographic Agility, Open-World Pluralism, and Non-Stop Evolution](foundations/05-uc-agility-evolution-and-open-world.md): Straight-line non-rewinding QROM UC over bunched `K`-modules, `⟦τ⟧` semantic-ABI cryptographic agility & assumption cones, `DataCover` sheaf gluing, and 4-tier evolution anchored by the projected upgrade simulation.
6. [Mechanization and the Lean monorepo](foundations/06-oplss-hypermechanization-and-lean-monorepo.md) covers hosted elaboration, scoped folds, lint and declarative metatheory goals.

### II. The Unified Proof Machine (`proof-machine/`)
1. [01 — Free Affine Programs, Matrix Branching Programs, and Open Links](proof-machine/01-aff-programs-and-index-mbps.md): `Aff_M(Cell)` compile-time linear virtualizer, Read-Once Scheduled `MBP`s ($O(|L|\cdot w^2)$ MLE), width-3 jagged placement + $\mathbb{F}_2$ Gauss-Jordan `TensorLayout ↪ MBP`, cone-propagated `CostVector`, and Vectorized Port `Twist` + `Hotwire` block pointers + Word-Direct `PointerLinkCo`.
2. [02 — Multi-Phase Graded Oracle Algebra, Boundary Hiding, and QROM Fiat–Shamir](proof-machine/02-oracle-algebra-and-hiding.md): Prefix-causal `RbrGhost`/`PresSquares`, Gruen $g_1$-omission + Dao–Thaler Small-Value Sumcheck, `[CWYZ26]` `JointOpening` under proven `[DKT26]` Johnson / unique bounds, `SealC` 2-eq product check + `OpeningShipped` (`UniformPlan`) + Frigo–Shelat char-2 Hilbert-90 1-square mask + transparent intermediate recursion, and `Qsag.Oracle` straight-line QROM extraction.
3. [03 — Multi-Algebra Backends Under One Core](proof-machine/03-multi-algebra-backends.md): Lawful `CommRingModel` regimes + straight-line `bridgeCut` over shared `{0,1}^w` bits (Slot-First `BitZ` v4 `MappedSumcheck`), `GF(2^192)` (`Ext3`) `BinPcs` `[CWYZ26]`, `WHIR`/`LiftWHIR` (`[DKT26]` `4.35×–6.72×` online evals) + `< 1.38M`-gas Cancun `Fp136` split bridge, `StreamingVole`, optional external `Akita` static-weight adapter (`AllowLatticeTransport`), and `CompPoly`/`ArkLib` integration.
4. [Receivers, recursion and chains](proof-machine/04-receivers-recursion-and-chains.md) covers bound inputs, four software families, CIRCT and the proposed recursive emitter.

### III. Machines, Binary Translation Validation, and Silicon (`machines-and-silicon/`)
1. [01 — Generic ISA Lifters and Verified Native Crypto Linking](machines-and-silicon/01-isa-lifting-and-binary-tv.md): Stage-2 NbE lifters (`Sail` RV64GC/V/H, `Svm` sBPF, `Jaune` EVM), `< 3,000`-LoC `#![no_std]` `dwwn-accel` verified via `AuroraIslaris` + `AuroraDimSum`, and semantic `⟦τ⟧` FFI linking `awslabs/s2n-bignum` & `formosa-libjade`.
2. [02 — Hardware RTL, Bitstream Readback, and Behavioral Envelopes](machines-and-silicon/02-hardware-rtl-and-physics.md): `AuroraCore → MLIR CIRCT` + `SiliconEquiv` RTL, `fabulous-readback@1` zero-PnR-trust bitstream cones, Nitpicker/TUI isolated display planes, behavioral $\mathbb{Q}$-interval/SOS/TCAD monitors, and clear separation of open-PDK MPW testbeds from datacenter silicon.
3. [03 — Verified TigerStyle, NVMe ZNS `Codeword-IS-Storage`, Confidential Transports, and `(t, N)` Blades](machines-and-silicon/03-tigerstyle-storage-transports-and-rack.md): Parametric TigerStyle typing laws + VOPR simulation, NVMe ZNS `TensorZoda` codeword storage, `CCA/CoVE-IO` + `SPDM 1.3 + PCIe 6.0 IDE/TDISP + CXL 3.1 TSP` fabrics out to `180 B` SURBs, and PDK-agnostic `Caliptra 2.0/Darjeeling` + `seL4`/`aul4`/`LionsOS`/`sDDF` `(t, N)` multi-domain racks.
4. [04 — `aul4` (Aurora L4): Feature-Parametric Cross-Architecture Microkernel Verification, Binary Fastpaths, and Zero-GC Synthesis](machines-and-silicon/04-aul4-cross-arch-microkernel.md): `GIDesc.Orn₀` `0`-diff feature-indexed ornaments (`HYP`, `MCS`, `FPU`, `IOMMU`, `SMP`), `(Φ ; Δ)` + `AuroraLithium` spatial framing & linear `Untyped` retyping, 5-hook `Telescope` mixins, 1-/2-stage `RadixWalkSpec` ([`Aul4/KernelSpec.lean`](Aul4/KernelSpec.lean)), 3-cell IPC/VM-exit fastpaths, lazy VCPU/FPU residency tokens, and `10×–15×` hoisted 2-stage zkVM TLBs.
5. [05 — Region-Tagged Capability `TCU`s, Tri-Modal `PAST` Systolic Silicon, and Accelerator-to-Proof Hardware Co-Design](machines-and-silicon/05-capability-tcu-and-systolic-codesign.md): `PERM_STORE_CAP` region-scoped `FIPGrade` + `Hue × Color` `EPVT` capabilities (`0` HBM tag tax, $O(1)$ zero-sweep retraction, `SpecCapGate`), hardware `TCU` linear DMA endpoints, shared-compressor `MXFP4`/`GF(2^192)`/`Fp61` `PAST` systolic tiles with in-situ `FoldAcc` tap, and `KnoxIPR` + `DOM`/`PINI` physical security gates.

### IV. The Semantic Operating System (`semantic-os/`)
1. [PanZk, SemVm and ZkAurora](semantic-os/01-panzk-semvm-and-zklean.md) covers rooted execution, `ParetoRatchetCert`, scoped C4 and schema checks, OpenTheory imports and the scalar Pancake compiler.
2. [02 — Guarded Spatial Memory, seL4-RT Budgets, and Delimited Resumptions](semantic-os/02-umem-sel4rt-and-resumptions.md): 16-ary fixed-guard `CapNode` vs. `Codeword-IS-Storage` `DataLeaf` (pre-butterfly Stage-0 `rt_Umem ≡ rt_Zoda_Y ≡ rt_BinPcs_0` + Two-Tier `Veiled` multi-turn overlays), `SpaceBank` $O(1)$ `MountStub` revocation, `seL4-RT` sporadic `SchedCtx` + upstream boost, and generational `SoonSlot` `pcmCore`-graded delimited `Resumption`s.
3. [03 — Open-World Protocols, Soonvars, Anchorcalls, and Crash Durability](semantic-os/03-open-world-soonvars-and-portals.md): `BranchRights`, `SegmentedIConfluent`, the 3-regime `<P | B | Q>` cut-elimination trust dial, 7-constraint `Soonvar<T>`s, 4 `Anchorcalls` + 2 `Powercalls`, and `NODROP`/destination-dominated PoWER durability.
4. [04 — Decentralized Multiplayer Projections and Bidirectionally Typed Live Books](semantic-os/04-adjoint-gui-and-grove-media.md): Capability-partitioned multiplayer workspaces over `GIDesc` graphs and `Grove` commutative/semi-commutative media books, $\lambda_{\text{Widget}}$ zero-copy push lenses (3D spatial viewports, proof cut DAGs, timelines, node graphs), `SupportSheaf` $O(\log n)$ views, and unified `law`/`rule`/`want` operator invocations.

### V. Cryptography, Verifiable AI, and Monorepo Roadmap (`protocols-and-roadmap/`)
1. [01 — Authmesh, Shielded Multi-Chain Value, Onion Routing, and Economics](protocols-and-roadmap/01-authmesh-dreggfi-and-onion.md): `ObliviousNaming` + `EpochPIR`, 4 PQ encryption profiles (`StealthKem`, `MultiRecipientKem(S)`, `ThresholdWitnessKem`, `CuckooRbe`), `< 1.38M`-gas shielded vaults, rank-scaled $\mathcal{A}_{\mathrm{GR}}(2^{128}, d)$ Dark CoW, `180 B` SURBs, `pqtlsn`, and chain-agnostic `ConservationAsset` economics.
2. [02 — Verifiable & Confidential AI and the Public Operatorless Agent](protocols-and-roadmap/02-verifiable-confidential-ai-poa.md): 3-gear verifiable inference (`K^-` coterm pullback + `@Prover[Hid]` `MXFP4` scales + `Sable` Q/K split + `[RRR16]` row-checksums + `< 1.5×` forward-in-L2 `FoldAcc` MoE layer folding), `vCKKS`-verified rank-scaled RNS Matrix-FHE LoRA, `(t, N)` VeriFSS DORAM key-shredding, and hostless DA-coupled `CommonsMind`.
3. [03 — Answers to Dec 2026 Metatheory Q1–Q20 and Lean 4.37.1 Monorepo Roadmap](protocols-and-roadmap/03-bootstrap-and-oracle-answers.md): Point-by-point answers to Q1–Q20 and the 4-phase consolidation roadmap inside our unified Lean `v4.37.1` monorepo.
4. [04 — DreggFi Moonshot Architecture: Superfluid Shielded Balance Sheets, DreggLend, and Primal-Dual Dark Markets](protocols-and-roadmap/04-dreggfi-dregglend-and-dark-venues.md): Zero-omniscience `32 B` `BonsaiVault` + stateless `Keccak` MMR + `Tachyon` exit windows + ephemeral `qBdlop` balance sheets, fractional-utilization `DreggLend` (`RiskCone` scenario-cone cross-margin, Reverse-Kelly / rate-`Flow` discovery, in-vault `PT`/`YT` & senior/junior tranching, `Soonvar` soft-deleverage bands, `pqtlsn` default-nullifier credit), superfluid share-backed `Flow` / `am-AMM` / `Orbital` / public-LP Dark Prop-AMMs, `RatchetGate`-coupled cubic B-spline dark futarchy, `ZK-Sharpe` alpha vaults, rising-floor launchpads, and batch-isolated origin provenance.

### VI. Primary-Source Archaeology & OPLSS Hypermechanization Dossiers (`archaeology/`)
1. [01 — `displayed-self` Core, Mechanized Audits, and Open Normalization](archaeology/01-displayed-self-core-and-audits.md)
2. [02 — `displayed-self` FIP, Functorial Dilemma, Mixin Telescopes, and Bunched `Γ = Umem` Contexts](archaeology/02-displayed-self-fip-functorial-mixins.md)
3. [03 — `displayed-self` Surface Toolchain, Self-Levitation Worktrees, `AuroraCAM`, and Level-0 `aurorac-micro`](archaeology/03-displayed-self-surface-and-self-hosting.md)
4. [04 — `delvetalk` & `delvetalk2` Live Images, `CheckpointV3`, and Mid-Flight `SoonSlot` Turtle Hot-Swapping](archaeology/04-delvetalk-and-live-images.md)
5. [05 — `obend` Multi-Epoch Audit: Clairvoyant Cost, LTUO vs. `astra/equirec`, `Genealogy`, and Workshop Trials](archaeology/05-obend-clairvoyance-ltuo-and-evolution.md)
6. [06 — `breadstuffs`, `minidregg`, `svenvs`, `hol-reflection`, and Prover Architecture Analysis](archaeology/06-breadstuffs-minidregg-svenvs-and-provers.md)
7. [07 — `qsag`, MPW Silicon Forensics, Logic-to-PIOP Compilers, `Codeword-IS-Storage` `Umem`, and the `< 1.38M`-Gas Split EVM Bridge](archaeology/07-qsag-silicon-and-gigabrain-proof-wiring.md)
8. [08 — Untruncated $(\omega, \omega)$-Polygraphs (`CaTT`), Causal Coin Wires, Diagram Duals, and the Cut-Elimination Trust Dial](archaeology/08-polygraphic-3cells-and-cut-elimination.md)
9. [09 — `fn` Verified TigerStyle, `landd`, `leanuweave`, `spice-smt-bench`, and Storage/Transport/Blade Engineering](archaeology/09-fn-verified-tigerstyle-storage-network-rack.md)
10. [10 — Anti-Collage Audit, Cold-Water Primary-Source Bug Catches, and First-Principles Generalization Plan](archaeology/10-anti-collage-and-generalization-audit.md)
11. [11 — Declarative Metatheory in Lean 4.37+: `AuroraSOGAT`, Internal Sconing, Directed Multimodal STC, and Classical Adjoint Logic](archaeology/11-sogats-stc-and-declarative-metatheory.md)
12. [12 — Probabilistic Bunched Separation Logic (`AuroraProb`) and Typechecked Computational Security (`AuroraOwl`)](archaeology/12-probabilistic-bunched-logic-and-owl-crypto.md)
13. [13 — Mode-Indexed Choreographic Programming (`AuroraChoreo`), Endpoint Projection, and the Late-2026 ZK/IOP/leanVM Frontier](archaeology/13-choreographic-epp-and-late2026-zk-frontier.md)
14. [14 — Zero-Script Systems Verification (`AuroraLithium`/`AuroraIslaris`), `AuroraDimSum` `BiCTree`, and `SlottedEgglog × turchin`](archaeology/14-lithium-dimsum-egglog-systems-automation.md)
15. [15 — Spatio-Temporal Hardware Co-Design, Accelerator-to-Proof Layout Algebra, and `< 1.5×` Forward-Folded Sparse MoE `zkML` & Dynamic Solana Block Proofs](archaeology/15-formal-hw-codesign-and-sub15x-moe-zkml.md)
16. [16 — Dec 2026 Independent Specification Review Reconciliation, Quote/Splice Metatheory, and Semantics-First Multi-Projection Architecture](archaeology/16-spec-review-reconciliation-and-semantics-first-architecture.md)
17. [17 — Retiring Legacy Workshop Proof Warts: The Late-2025 / Dec-2026 SOTA Proof-System Synthesis](archaeology/17-dec2026-sota-proof-systems-synthesis.md) *(historical exploratory survey; superseded where divergent by [`ARCHITECTURE.md`](ARCHITECTURE.md) and [`archaeology/18`](archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md))*
18. **[18 — Proof-System Cold Water, Workshop Compositions That Sang, and External Verified Crypto & Polynomial Reuse](archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md)** *(normative cryptographic & reuse anchor)*

### VII. Interactive Architectural Walkthrough & Derived Code Atlas (`docs/map/`, `atlas/`, `tools/`)
- **[Deep Architectural Walkthrough, Equivalence Squares, Deterministic Costs & Decision Ledger (`docs/map/walkthrough.html`)](docs/map/walkthrough.html):** Self-contained offline walkthrough (`1`..`6` tabs, `/` search, dark/light) separating `[TRAILBLAZED]` Lean `v4.37.1` theorems, `[CARTOGRAPHED]` designs, `[NEEDS PERMISSION]` architectural forks (`P-01`..`P-11`), all 14 commuting equivalence squares, deterministic cost/audit formulas, and ML/systems co-design interactions ([`tools/build_walkthrough.py`](tools/build_walkthrough.py)).
- [Interactive Aurora Architecture & Lean 4.37.1 Outliner (`atlas/index.html`)](atlas/index.html): 100% offline multi-projection studio (`5-Stratum Map`, `Dependency & Cut-Elimination Hypergraph`, `Flagship Release-1 Critical-Path Slicer`, and `Live Lean 4.37.1 Outliner & Constructivity Inspector`) derived deterministically from live Markdown chapters and `Aurora/*` + `Aul4/*` `.lean` modules by [`tools/build_atlas.py`](tools/build_atlas.py).

---

## Lineage Ledger: What Consolidates Into Aurora vs. What Is Retired

| Ancestor / External Corpus | What Consolidates Into the Lean `v4.37.1` Aurora Monorepo | What Is Retired & Why |
|---|---|---|
| **`displayed-self`, `turchin`, `lean-audit-kit`, `lean-transport`** | Six grades, `Orn₀`, typed `CreditStore` traversal, hosted checking and checked guest specialization. | Deriving native allocation bounds from derivative credits, resident self-hosting and automatic receiver synthesis remain open. |
| **`dregg-winter-workshop`, `Verified-zkEVM/{CompPoly, ArkLib}`, `BinaryJoltQed`** | Straight-line QROM spine: `FoldAcc` + Small-Space Streaming Sumcheck (`2025/611`), Read-Once `MBP` + width-3 jagged placement + $\mathbb{F}_2$ `TensorLayout ↪ MBP`, `GF(2^192)` `BinPcs` `[CWYZ26]`, `WHIR`/`LiftWHIR` `[DKT26]`, `TensorZoda`, Port `Twist` + `Hotwire` + Word-Direct `PointerLinkCo`, Slot-First `BitZ` v4, `SealC` + `OpeningShipped` + Hilbert-90 1-square mask; `CompPoly` (`NTTFast.Packed`, `Mont64x4`) & `BinaryJoltQed` (`OneHotMirror`, Sail RV64IM). | Non-QROM rewinding & high-overhead schemes (`SuperNeo` $76^D$ CWSS + $\sqrt{\varepsilon}$ Jensen loss, `LaBinius`/`LaBRADOR` `713 ms` verify, `IronSpartan` `2.0×` mask codeword + outer R1CS, `LogUp*` ~300-round fractional GKR & pole traps); 95+ Rust twin crates; `VCVio`/`ENNReal` `Classical.choice` on executable paths; closed-`Prop` `RuleEntry` tables; empty-bundle spoofable upgrade checks. |
| **`qsag`, `qsag-chip`, `s2n-bignum`, `formosa-libjade`, `fiat-crypto`** | Constructive (`0-choice`) `Qsag.{Oracle, Coding}`, `PosixCrashWal`, `MacaroonAttenuation`, `JortsKeccakProfiles` (`84,957 CU` 1-TX), `Cut-the-Hash` (`0.87 ms`) + `BeltLatch`, `IsaCt`/`SydTv`/`SpirvSimt` (`duplex_round.comp`), in-house `GF(2^{64/192/320})` `VPCLMUL`/`GFNI`/`PMULL`, plus `s2n-bignum` (HOL Light `.o`) & `formosa-libjade` (Jasmin `Spectre-sct`) behind `⟦τ⟧` FFI. | 56k+ LoC of manual `finProdJoin` tape bijections (replaced by `AuroraProb` + `AuroraOwl`); hand-maintaining bespoke bignum/curve/PQC C/ASM where verified `s2n-bignum`/`formosa-libjade` exist; promoting 5 V `180 nm GF180MCU` / `130 nm` MPW testbeds as datacenter blade silicon. |
| **`sail-riscv-lean`, `ar-lean-svm`, `lean-svm-jit`, `trjitt`, `jaune`, `dragons-net`, `fn`, `landd`, `leanuweave`** | Official Sail `v4.37.1` RV64GC/V/H + `Aul4` `hoisted_twostage_tlb_sound`, Firedancer-tested `Svm` + sBPF JIT + `trjitt`, `jaune` Cancun & EIP-8288 EVM, `SourceGate` + `nanoda`, `Io.Lifecycle` `NODROP`/`sendZc_release` DMA leases, `Delivery` CAS outboxes + `(epoch<<32)` fencing, `SegmentedIConfluent`, VOPR fault simulation. | 91k-LoC ACL2/SBCL/C split & `defthm-owed` gaps (`AuroraLithium` `evalLi` + `Quiver`); CakeML `cake_bitmaps` / Pancake text re-parsing; bare unencrypted SMMU/SPI buses (upgraded to `CCA/CoVE-IO` + `SPDM/PCIe-IDE/TDISP`). |
| **`obend`, `minidregg`, `breadstuffs`, `svenvs`, `spice-smt-bench`** | Exact CAM interning, rooted upgrade checks, C4 order validation and supplied schema lenses. | Physical CAM layout, automatic lens synthesis and full C4 governance integration remain planned. |

---

## License

*Aurora* is free software released under the **GNU Affero General Public License v3.0 (`GNU AGPL-3.0`)** — see [`LICENSE`](LICENSE) or <https://www.gnu.org/licenses/agpl-3.0.html>.
