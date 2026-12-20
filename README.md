# Dregg Winter Workshop Next (`dwwn`)

This repository specifies the unified logical, cryptographic, compiler, hardware, and operating-system architecture succeeding `dregg-winter-workshop` (1.7M lines of Lean 4 across 20 Lake projects and 112 Rust crates) and consolidating our entire research family (`displayed-self`, `ArkLib-pr`, `turchin`, `lean-audit-kit`, `lean-transport`, `delvetalk2`, `trjitt`, `ar-lean-svm`, `lean-svm-jit`, `jaune`, `sail-riscv-lean`, `minidregg`, `obend`, `breadstuffs`, `svenvs`, `qsag`, `qsag-chip`, `fn`, `landd`, `leanuweave`, `spice-smt-bench`, and `dragons-net`) into **one sovereign Lean 4.37+ monorepo**.

The central engineering diagnosis driving `dwwn` is simple: **our previous systems duplicated every computation across four to six incompatible representations—and paid ~450,000+ lines of manual de Bruijn Kripke, `Fin n` random-tape, per-role state-machine, and weakest-precondition toil—because 15+ repositories sat fragmented across incompatible toolchains (`4.30`–`4.37`) without native substructural staging, polarity/sharing shifts, bunched probabilistic independence, or choreographic endpoint projection.**

> `"I think we'll stick to lean for this development, then."` — Ember (`2026-12-19`)

`dwwn` conducts all specification, hypermechanization, and verification **permanently in Lean 4.37+** (`module` / `public section` / `@[expose]` opacity, one root `lakefile.lean` + warm `.lake/build` cache, backed by surgical `emberian/*` forks), hosting **`AuroraCore`**: a ~2,200-line **4-Mode Homoiconic Polarized Adjoint Type Theory + Untruncated Proof-Relevant $(\omega, \omega)$-Polygraph** (`(L_SkewRig ⇄ K_μ~μ) < M_0 < G` over a 12-operator second-order abstract binding signature `AuroraSOGAT`). Every circuit, zero-GC native binary, ISA lifter, multi-party protocol endpoint, EVM/sBPF settlement contract, reactive GUI, and sovereign rack blade compiles out of this single core—while `AuroraCore`'s 12-operator kernel itself compiles to the compact 12-region `ZkAurora` `.sembook` and `< 150 KB` `aurorac-micro` runtime self-verifier inside live `Lair`s.

---

## Architecture Map

```
  [protocols-and-roadmap/]
    ├── 01-authmesh-dreggfi-and-onion.md      ObliviousNaming, EpochPIR, 4 PQ encryption profiles, lattice
    │                                         PTLCs, GR(2^128,d) Dark CoW, 180B SURBs, pqtlsn, IC economics
    ├── 02-verifiable-confidential-ai-poa.md  3-Gear zkML (PIR probes, negative-coterm Optic + @Hid MXFP4/D1b,
    │                                         WHIR checkpoints), vCKKS-checked RNS Matrix-FHE, DORAM, POA
    └── 03-bootstrap-and-oracle-answers.md    Answers to Dec-2026 Metatheory Q1–Q20 & Lean 4.37+ monorepo plan
                    ▲
                    │
  [semantic-os/]
    ├── 04-adjoint-gui-and-grove-media.md     λ_Widget push-driven linear GUIs, Grove typed graph-CRDT books,
    │                                         SemidirectGsp, SupportSheaf O(log n) views, hob/Enchant AI laws
    ├── 03-open-world-soonvars-and-portals.md BranchRights, <P|B|Q> cut-elimination trust dial, CoReceipt (A\B)
    │                                         + DA JointOpening, 7-mode Soonvar<T>, 4 Anchorcalls + 2 Powercalls
    ├── 02-umem-sel4rt-and-resumptions.md     16-ary fixed-guard CapNode vs Codeword-IS-Storage DataLeaf (rfl
    │                                         48B root!), SpaceBank CDT, seL4 MCS SchedCtx, SoonSlot resumptions
    └── 01-panzk-semvm-and-zklean.md          Next-gen SemVm, Pancake/HolMeta bridge, 12-region ZkAurora +
                                              reflective CertCuts, C4/Telescope law/rule/want, MetaBushel
                    ▲
                    │
  [machines-and-silicon/]                     [proof-machine/]
    ├── 01-isa-lifting-and-binary-tv.md         ├── 01-aff-programs-and-index-mbps.md
    │     2-stage NbE lifters (Sail RV64,       │     Aff_M(Cell) functor, Read-Once Matrix Branching Programs,
    │     Svm sBPF, Jaune EVM) & AuroraIslaris  │     XOR-butterfly w=1 transposes, MDACospan + Guiraud O(1) cuts
    │     binary graph-refine++ (~20 externs)   ├── 02-oracle-algebra-and-hiding.md
    ├── 02-hardware-rtl-and-physics.md          │     Prop-Live SplitRed, causal coin wires, [CWYZ26] JointOpening,
    │     MLIR CIRCT + SiliconEquiv RTL,        │     Frigo-Shelat Hilbert-90 VEIL hiding, Qsag/Oracle QROM FS
    │     FABulous bitstream cones, TUI, SOS    ├── 03-multi-algebra-backends.md
    ├── 03-tigerstyle-storage-transports-and-rack.md  4 parametric regimes (A_Bin, A_Prime, A_Cyclo, A_GR),
    │     Parametric TigerStyle, NVMe ZNS       │     <1.38M-gas Split KECCAK + F_{p136} GKR, StreamingVole
    │     Codeword-IS-Storage, SPDM + PCIe      └── 04-receivers-recursion-and-chains.md
    │     IDE/TDISP -> 180B SURBs, (t,N) blades       AuroraChoreo EPP -> C99, WASM, 2^b-key CycleSound,
    ├── 04-aul4-cross-arch-microkernel.md             Jaune Cancun (<1.38M) & EIP-8288 (~32-63k!), SBPFv3
    │     aul4 (Aurora L4): Orn₀ feature-parametric
    │     cross-arch kernel/HYP, 3-cell fastpaths,
    │     lazy VCPU/FPU tokens, 15x hoisted 2-stage TLBs
    └── 05-capability-tcu-and-systolic-codesign.md
          Region-tagged SkewRig TCUs (0 HBM tag tax),
          tri-modal PAST systolic silicon (II=1),
          Layout=MBP & in-situ FoldAcc forward tap
                    ▲                                                 ▲
                    └────────────────────────┬────────────────────────┘
                                             │
  [foundations/]  (backed by primary-source dossiers in [archaeology/01..17] & live [atlas/index.html])
    ├── 06-oplss-hypermechanization-and-lean-monorepo.md  AuroraSOGAT (19x), AuroraProb/Owl, AuroraChoreo EPP,
    │                                                     AuroraLithium/Islaris/DimSum, SlottedEgglog×turchin
    ├── 05-uc-agility-evolution-and-open-world.md  Bunched K-module UC, assumption cones, sheaf domains, evolution
    ├── 04-arrows-refinement-and-judges.md    Proof-relevant (ω,ω)-polygraphs, ℙres double category, Judges, search
    ├── 03-staging-nbe-and-supercompile.md    Wood LNL NbE, bunched DeLaM, 128b AuroraCAM, <150KB aurorac-micro
    ├── 02-skewrig-fip-and-memory.md          SkewRig, bunched (Φ ; Δ) Γ=Umem, Clairvoyant System D shifts, leases
    └── 01-polarized-adjoint-core.md          Lean-4.37+-hosted (L_SkewRig ⇄ K_μ~μ) < M_0 < G, 12-op ABT(KernelOp),
                                              module/@[expose] + Controlled Unfolding, CertCuts, dual-kernel gates
```

---

## Document Directory

### I. Logical Foundations & OPLSS Hypermechanization (`foundations/`)
1. [01 — The Polarized Adjoint + Layered Core](foundations/01-polarized-adjoint-core.md): Mode lattice `(L ⇄ K) < M_0 < G`, 12-operator second-order binding core (`ABT(KernelOp)` collapsing 37 constructors), Fire-Triangle resolution (`∂CBPV`), co-dependent `⅋` and `\` types, Lean 4.37+ `module` + Controlled Unfolding, and dual-kernel verification.
2. [02 — SkewRig In-Place Memory, Bunched `Γ = Umem` Contexts, Sharing Shifts, and Linear Leases](foundations/02-skewrig-fip-and-memory.md): 5-grade `SkewRig`, two-zone bunched contexts `(Φ ; Δ)` ($O(|e|)$ search-free splitting), `ClairvoyantBook` zero-thunk dynamic `↓_need`, `GIDesc` derivative zippers, and generational DMA leases.
3. [03 — Staging, Collapsing Towers, and Supercompilation](foundations/03-staging-nbe-and-supercompile.md): Wood's LNL NbE + `DeLaM` contextual code, 128-bit `AuroraCAM` arenas, non-quiescent 4-layer `SoonSlot`/`LeaseSteward` turtle hot-swapping, and `< 150 KB` resident `aurorac-micro`.
4. [04 — Untruncated Proof-Relevant $(\omega, \omega)$-Polygraphs, Double Category $\mathbb{P}\mathsf{res}$, Judges, and Autoresearch](foundations/04-arrows-refinement-and-judges.md): `CaTT` proof-relevant higher cells + `SkewRig` grade-`0` erasure, causal coin wires, anti-vacuity `JudgeSpec`s, and two-gear MCTS/LLM superoptimization.
5. [05 — Universal Composability, Cryptographic Agility, Open-World Pluralism, and Non-Stop Evolution](foundations/05-uc-agility-evolution-and-open-world.md): Bunched `K`-module UC packages, assumption-invalidation cones (including smooth-tower rank guards), append-only `SuiteDirectory` migration, `DataCover` sheaf gluing, and 4-tier Löb-classified evolution.
6. [06 — OPLSS Hypermechanization & The Sovereign Lean 4.37+ Monorepo](foundations/06-oplss-hypermechanization-and-lean-monorepo.md): `AuroraSOGAT` (`19×` metatheory compression via `PMP` + Internal Sconing + STC), `AuroraProb` + `AuroraOwl` (5-line HVZK & typechecked ratchets), `AuroraChoreo` (`EPP`), `AuroraLithium`/`AuroraIslaris`/`AuroraDimSum`, `SlottedEgglog × turchin`, and the single-`lakefile` Lean 4.37+ monorepo + `emberian/*` fork architecture.

### II. The Unified Proof Machine (`proof-machine/`)
1. [01 — Free Affine Programs, Matrix Branching Programs, and Open Links](proof-machine/01-aff-programs-and-index-mbps.md): `Aff_M(Cell)` functor, Read-Once MBP MLE + jagged placement, `MDACospan` + cone-propagated `CostVector`, and backend-adaptive `Twist & Shout` (sparse pay-per-bit vs. `LogUp*` pushforwards & `Hotwire` block pointers).
2. [02 — Multi-Phase Graded Oracle Algebra, Outer ZK, and QROM Fiat–Shamir](proof-machine/02-oracle-algebra-and-hiding.md): `Prop`-live `SplitRed`, Gruen $\mathrm{eq}$-skip + Dao–Thaler Small-Value Sumcheck, `[CWYZ26]` `JointOpening` under strict `SoK 2026/1367` proven Johnson/unique bounds, `Binius64` `IronSpartan` outer ZK + Frigo–Shelat Hilbert-90 1-square packing, and `Qsag.Oracle` QROM extraction.
3. [03 — Multi-Algebra Backends Under One Core](proof-machine/03-multi-algebra-backends.md): Four parametric regimes ($\mathcal{A}_{\mathrm{Bin}}(64, 2/3)$ GHASH `GF(2^128)` & `GF(2^192)` + `LaBinius` `< 100 KiB` lattice PCS, $\mathcal{A}_{\mathrm{Prime}}$ `WHIR`/`LiftWHIR` `4–9×` online evals + EVM `VOp` GKR sidecar, $\mathcal{A}_{\mathrm{Cyclo}}(m,H,Q,\kappa \ge 2)$ **`SuperNeo`** pay-per-bit small-field CCS folding & `Akita`, and $\mathcal{A}_{\mathrm{GR}}$ `StreamingVole`).
4. [04 — Receivers as Terms, Small-Space Streaming, `SuperNeo` Folding, and Chain Verifiers](proof-machine/04-receivers-recursion-and-chains.md): `AuroraChoreo` `C.toPublic` compiling one receiver to C99, WASM, Small-Space Streaming Sumcheck (`0` tiny-shard IVC) + `SuperNeo`/`[CWYZ26]` Split-Accumulation, Cancun/Pectra & EIP-8288 `Jaune` EVM, and `trjitt` Solana `SBPFv3`.

### III. Machines, Binary Translation Validation, and Silicon (`machines-and-silicon/`)
1. [01 — Generic ISA Lifters and Post-Compiler Rust Disposal](machines-and-silicon/01-isa-lifting-and-binary-tv.md): Two-stage NbE lifters (`Sail` RV64, `Svm` sBPF, `Jaune` EVM) and collapsing 112 Rust crates to `< 3,000` LoC `#![no_std]` `dwwn-accel` verified post-`rustc` via `AuroraIslaris` + `AuroraDimSum`.
2. [02 — Hardware RTL, Bitstream Readback, and Behavioral Envelopes](machines-and-silicon/02-hardware-rtl-and-physics.md): `AuroraCore → MLIR CIRCT` + `SiliconEquiv` RTL, `fabulous-readback@1` zero-PnR-trust bitstream cones, Nitpicker/TUI isolated display planes, behavioral $\mathbb{Q}$-interval/SOS/TCAD monitors, and clear separation of open-PDK MPW testbeds from datacenter silicon.
3. [03 — Verified TigerStyle, NVMe ZNS `Codeword-IS-Storage`, Confidential Transports, and `(t, N)` Blades](machines-and-silicon/03-tigerstyle-storage-transports-and-rack.md): Parametric TigerStyle typing laws + VOPR simulation, NVMe ZNS `TensorZoda` codeword storage, `CCA/CoVE-IO` + `SPDM 1.3 + PCIe 6.0 IDE/TDISP + CXL 3.1 TSP` fabrics out to `180 B` SURBs, and PDK-agnostic `Caliptra 2.0/Darjeeling` + `seL4`/`aul4`/`LionsOS`/`sDDF` `(t, N)` multi-domain racks.
4. [04 — `aul4` (Aurora L4): Feature-Parametric Cross-Architecture Microkernel Verification, Binary Fastpaths, and Zero-GC Synthesis](machines-and-silicon/04-aul4-cross-arch-microkernel.md): `GIDesc.Orn₀` `0`-diff feature-indexed ornaments (`HYP`, `MCS`, `FPU`, `IOMMU`, `SMP`), `(Φ ; Δ)` + `AuroraLithium` spatial framing & linear `Untyped` retyping, 5-hook `Telescope` mixins, 1-/2-stage `RadixWalkSpec`, 3-cell IPC/VM-exit fastpaths, lazy VCPU/FPU residency tokens, and `10×–15×` hoisted 2-stage zkVM TLBs.
5. [05 — Region-Tagged Capability `TCU`s, Tri-Modal `PAST` Systolic Silicon, and Accelerator-to-Proof Hardware Co-Design](machines-and-silicon/05-capability-tcu-and-systolic-codesign.md): `PERM_STORE_CAP` region-scoped `FIPGrade` + `Hue × Color` `EPVT` capabilities (`0` HBM tag tax, $O(1)$ zero-sweep retraction, `SpecCapGate`), hardware `TCU` linear DMA endpoints, `II = 1` shared-compressor `MXFP4`/`GF(2^192)`/`Fp61` `PAST` systolic tiles with in-situ `FoldAcc` tap, and `KnoxIPR` + `DOM`/`PINI` physical security gates.

### IV. The Semantic Operating System (`semantic-os/`)
1. [01 — PanZk, SemVm, ZkAurora, and Self-Upgrading Contracts](semantic-os/01-panzk-semvm-and-zklean.md): Next-gen `SemVm`, HOL4/CakeML `Pancake` OpenTheory bridge, 12-region `ZkAurora` + reflective `CertCut`s, acyclic `Telescope` + ordered C4 MRO + `law`/`rule`/`want` governance, and `MetaBushel` `ratchetOptimize`.
2. [02 — Guarded Spatial Memory, seL4-RT Budgets, and Delimited Resumptions](semantic-os/02-umem-sel4rt-and-resumptions.md): 16-ary fixed-guard `CapNode` vs. `Codeword-IS-Storage` `DataLeaf` (`rt_Umem ≡ rt_Zoda_Y ≡ rt_BinPcs_0` by `rfl` + Two-Tier `Veiled` multi-turn overlays), `SpaceBank` CDT, `seL4` MCS `(B, T)` `SchedCtx` + Jackson EDF, and generational `SoonSlot` resumptions.
3. [03 — Open-World Protocols, Soonvars, Anchorcalls, and Crash Durability](semantic-os/03-open-world-soonvars-and-portals.md): `BranchRights`, `SegmentedIConfluent`, the 3-regime `<P | B | Q>` cut-elimination trust dial, 7-constraint `Soonvar<T>`s, 4 `Anchorcalls` + 2 `Powercalls`, and `NODROP`/destination-dominated PoWER durability.
4. [04 — Adjoint Reactive GUIs and Bidirectionally Typed Live Books](semantic-os/04-adjoint-gui-and-grove-media.md): $\lambda_{\text{Widget}}$ zero-idle-CPU linear GUIs, `Grove` commutative graph-CRDT hyperbooks, `SemidirectGsp` + `CertifiedPartialView` + view-stamped `SupportSheaf` reasons, and universal `hob`/`Enchant` AI membrane laws.

### V. Cryptography, Verifiable AI, and Monorepo Roadmap (`protocols-and-roadmap/`)
1. [01 — Authmesh, Shielded Multi-Chain Value, Onion Routing, and Economics](protocols-and-roadmap/01-authmesh-dreggfi-and-onion.md): `ObliviousNaming` + `EpochPIR`, 4 PQ encryption profiles (`StealthKem`, `MultiRecipientKem(S)`, `ThresholdWitnessKem`, `CuckooRbe`), `< 1.38M`-gas shielded vaults, rank-scaled $\mathcal{A}_{\mathrm{GR}}(2^{128}, d)$ Dark CoW, `180 B` SURBs, `pqtlsn`, and chain-agnostic `ConservationAsset` economics.
2. [02 — Verifiable & Confidential AI and the Public Operatorless Agent](protocols-and-roadmap/02-verifiable-confidential-ai-poa.md): 3-gear verifiable inference (`@Prover[Hid]` `MXFP4` scales + `Sable` Q/K split + `[RRR16]` bit-checksums), `vCKKS`-verified rank-scaled RNS Matrix-FHE LoRA, `(t, N)` VeriFSS DORAM key-shredding, and hostless DA-coupled `CommonsMind`.
3. [03 — Answers to December 2026 Metatheory Q1–Q20 and Lean 4.37+ Monorepo Roadmap](protocols-and-roadmap/03-bootstrap-and-oracle-answers.md): Point-by-point answers to Q1–Q20 and the 4-phase consolidation roadmap inside our unified Lean 4.37+ monorepo.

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
16. [16 — December 2026 Independent Specification Review Reconciliation, Quote/Splice Metatheory, and Semantics-First Multi-Projection Architecture](archaeology/16-spec-review-reconciliation-and-semantics-first-architecture.md)
17. [17 — Retiring Legacy Workshop Proof Warts: The Late-2025 / December-2026 SOTA Proof-System Synthesis](archaeology/17-dec2026-sota-proof-systems-synthesis.md)

### VII. Interactive Architectural Walkthrough & Derived Code Atlas (`docs/map/`, `atlas/`, `tools/`)
- **[Deep Architectural Walkthrough, Equivalence Squares, Deterministic Costs & Decision Ledger (`docs/map/walkthrough.html`)](docs/map/walkthrough.html):** Self-contained offline walkthrough (`1`..`6` tabs, `/` search, dark/light) separating `[TRAILBLAZED]` Lean 4.37.1 theorems, `[CARTOGRAPHED]` designs, `[NEEDS PERMISSION]` architectural forks (`P-01`..`P-11`), all 14 commuting equivalence squares, deterministic cost/audit formulas, and ML/systems co-design interactions (`python3 tools/build_walkthrough.py --check`).
- [Interactive Aurora Architecture & Lean 4.37+ Outliner (`atlas/index.html`)](atlas/index.html): 100% offline multi-projection studio (`5-Stratum Map`, `Dependency & Cut-Elimination Hypergraph`, `Flagship Release-1 Critical-Path Slicer`, and `Live Lean 4.37.1 Outliner & Constructivity Inspector`) derived deterministically from live Markdown chapters and `Aurora/*` + `Aul4/*` `.lean` modules by [`tools/build_atlas.py`](tools/build_atlas.py) (`python3 tools/build_atlas.py --check`).

---

## Lineage Ledger: What Consolidates Into `dwwn` vs. What Is Retired

| Ancestor / Upstream Corpus | What Consolidates Into the Lean 4.37+ `dwwn` Monorepo | What Is Retired & Why |
|---|---|---|
| **`displayed-self` (+ `wt-fip`, `wt-docs`), `turchin`, `lean-audit-kit`, `lean-transport`** | Polarized `0/1` modes, `SkewRig`, `GIDesc` `Orn₀`, `DerivativeFIP` zippers, `CreditStore`, `LevitationSelf`, `Telescope` cones, `leanquote`/`Verso` papers, `turchin` 2nd-Futamura driver, `lean-audit-kit` LCNF/twin gates, `lean-transport` `.olean` repair. | 37-constructor natural-deduction AST & 25.6k-LoC extrinsic Kripke boilerplate (collapsed to 12-op `AuroraSOGAT` + ~1,350-LoC Internal Sconing/STC). |
| **`ArkLib-pr` (`Choreo`), `Mech` (`Cslib`), `dregg-winter-workshop`** | `ArkLib` `Interactive/Choreo` + `(Codec, Rule)`/`ZeroCheckGruen` + `CWYZ26` `AffineCombiner` + `Mech` `FinFun` `⊔`-merge `EPP`; 4 parametric algebra spines (`BinPcs`/`JointOpening`/`TensorZoda`, `WHIR`/`Fp136` GKR, rank-scaled `LatticeFold`, `StreamingVole`); `SemVm`, `Bushel`/`MetaBushel`/`CoReceipt`, `DreggFi`/`Authmesh`, 3-gear zkML, RNS Matrix-FHE, `CommonsMind`. | `VCVio`/`ENNReal` `Classical.choice` on executable paths; 95+ Rust twin/planner/codec crates; 4 duplicated verifier DSLs; 26+ `wire_magic%` pet-name islands & $M_{61}$-vs-$p_{61}$ mismatch; `TuAndSos` unchecked `denom = p61` bug; rank-1 smooth-conductor RLWE; multi-round bisection courts. |
| **`qsag` (`98878d53`) & `qsag-chip`** | Constructive (`0-choice`) `Qsag.{Oracle, Coding}`, `PosixCrashWal`, `MacaroonAttenuation`, `JortsKeccakProfiles`, `CathedralKit`, `IsaCt`/`SydTv`/`SpirvSimt`, `Cut-the-Hash` + `BeltLatch`, `SiliconEquiv` `natOfBits` RTL; `GF180MCU`/`SG13G2` physical post-mortems retained strictly as MPW testbed benchmarks. | 56k+ LoC of manual `finProdJoin` tape bijections (replaced by `AuroraProb` + `AuroraOwl`); promoting hobbyist 5V `180 nm GF180MCU` / `130 nm` Poseidon2 `QSAG-NI` tiles as normative datacenter blade silicon. |
| **`sail-riscv-lean`, `ar-lean-svm`, `lean-svm-jit`, `trjitt`, `jaune`, `dragons-net`, `fn`, `landd`, `leanuweave`** | Official Sail 4.37 RV64IMAC+H, Firedancer-tested `Svm` + sBPF JIT + `trjitt`, `jaune` Cancun & EIP-8288 EVM, `SourceGate` + `nanoda`, `Io.Lifecycle` `NODROP`/`sendZc_release` DMA leases, `Delivery` CAS outboxes + `(epoch<<32)` fencing, `SegmentedIConfluent`, VOPR fault simulation. | 91k-LoC ACL2/SBCL/C split & `defthm-owed` gaps (`AuroraLithium` `evalLi` + `Quiver`); CakeML `cake_bitmaps` / Pancake text re-parsing; bare unencrypted SMMU/SPI buses (upgraded to `CCA/CoVE-IO` + `SPDM/PCIe-IDE/TDISP`). |
| **`obend`, `minidregg`, `breadstuffs`, `svenvs`, `spice-smt-bench`** | `ATLAS` 17 laws, `Signature` `[N3-converse]`, `[N4]` `FailClosed`, `DataRefinement`, `ExprCAM` $\to$ 128b `AuroraCAM`, `ClairvoyantBook`, `Spec.C4` + `Law.Inherit`, `Genealogy`, `Slot`/`SupportSheaf`, `SemidirectGsp`, `CertifiedPartialView`, `ZkCapFold`, `Fabulous.Readback`, `Grove`, `IntervalCheck` behavioral monitors. | 133-file `astra/equirec` cyclic row-shadowing explosion; `StratifiedCut` caller-attested boolean flags; `Sel4MicrokitKernelCore` IPC-free sketch (anchored instead on upstream verified `seL4` + `LionsOS`/`sDDF`); 2-wire solid-color `EpiphanyCompositor`; textbook `.model` cards sold as foundry PCB signoff. |

---

## License

`dwwn` is licensed under the **GNU Affero General Public License v3.0 (`AGPL-3.0`)** — see [LICENSE](LICENSE) or <https://www.gnu.org/licenses/agpl-3.0.html>.
