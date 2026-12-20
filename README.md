# Aurora — Sovereign Proof, Programming, and Operating System

*Aurora* (named after "Ship" in Kim Stanley Robinson's *Aurora*) is a sovereign proof, programming, and operating system developed in Lean `v4.37.1` under **`GNU AGPL-3.0`** ([`LICENSE`](LICENSE)). Its normative system architecture is specified in [`ARCHITECTURE.md`](ARCHITECTURE.md), its stage-gated build and verification DAG is governed by [`WORKDAG.toml`](WORKDAG.toml), and its primary-source proof-system audit and external verified reuse plan are established in [`archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md`](archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md).

**Authoring & Certificate Discipline:** Humans write specifications, capability decompositions, and proof architectures directly in Aurora; automated tactics, supercompilers, and LLM workers emit replayable certificates (`ConvDag`, `DerivDag`, `FoldAcc`, `BidirectionalRatchetCert`) checked in linear or low-degree polynomial time by a compact constructive kernel (`aurorac-micro` / `ZkAurora`).

This repository succeeds `dregg-winter-workshop` (1.7M lines of Lean 4 across 20 Lake projects and 112 Rust crates) and consolidates our entire research family (`displayed-self`, `ArkLib-pr`, `turchin`, `lean-audit-kit`, `lean-transport`, `delvetalk2`, `trjitt`, `ar-lean-svm`, `lean-svm-jit`, `jaune`, `sail-riscv-lean`, `minidregg`, `obend`, `breadstuffs`, `svenvs`, `qsag`, `qsag-chip`, `fn`, `landd`, `leanuweave`, `spice-smt-bench`, and `dragons-net`) alongside `0 sorry` external verified libraries (`Verified-zkEVM/CompPoly`, `Verified-zkEVM/ArkLib`, `a16z/binary-jolt` `BinaryJoltQed`, `Blake3.lean`, `hash-specs`, `awslabs/s2n-bignum`, `formosa-libjade`, and `fiat-crypto`) into **one sovereign Lean `v4.37.1` monorepo**.

The central engineering diagnosis driving Aurora is simple: **our previous systems duplicated every computation across four to six incompatible representations—and paid ~450,000+ lines of manual de Bruijn Kripke, `Fin n` random-tape, per-role state-machine, and weakest-precondition toil—because 15+ repositories sat fragmented across incompatible toolchains (`4.30`–`4.37`) without native substructural staging, multi-sorted polarity/sharing shifts, bunched probabilistic independence, or choreographic endpoint projection.**

> `"I think we'll stick to lean for this development, then."` — Ember (`2026-12-19`)

Aurora conducts all specification, hypermechanization, and verification **permanently in Lean `v4.37.1`** (`module` / `public section` / `@[expose]` opacity, one root [`lakefile.lean`](lakefile.lean), and two-gate [`Aurora/Gate/NoScar.lean`](Aurora/Gate/NoScar.lean) enforcing `#verify_executable` `{propext, Quot.sound}` with `grind` intact alongside `#verify_soundness` `{propext, Classical.choice, Quot.sound}`), hosting **`AuroraCore`**:
- **4-Mode Polarized Adjoint & Staged Core `(L_SkewRig[Σ_alg] ⇄ K_μ~μ) < M_s < G`**: an intrinsically **multi-sorted** de-Bruijn normal form (`Aurora/Core/Syntax.lean` over `.word w` `BitVec w`, `.bool`, `.unit`, `.addr`, `.cap`, and lawful `CommRingModel` `.alg r`, with System D shifts `↓⁺` `shiftCommit`, `↑⁻` `shiftPullback` coterm pullbacks $\alpha \mapsto W^\top\alpha$, `↓_need` `gs`-monoidal DAG sharing, subtractive half-cuts $A^+ \setminus_\alpha B^-(\hat{\alpha})$, straight-line cross-regime `bridgeCut` over shared `{0,1}^w` bit witnesses, 3-index relational `SplitCtx`/`SplitView`, and three folds `evalSem`, `costDynamicWcet`, and `costStaticCircuit`) paired with a 15-tag second-order `ABT(KernelOp)` binding signature and `65535`-saturated payload-mixed `CamSummary64` ([`Aurora/Core/ABTAndCAM.lean`](Aurora/Core/ABTAndCAM.lean));
- **Mode-`M_s` (`M0`) Adjoint LNL NbE + `Aff_M(Cell)` Virtualizer (`Aurora/Meta/Stage.lean`)**: virtualizing $M_s$-linear combinations ($c_0 + \sum c_i x_i$) at compile time with **`0` emitted `L` gates and `0` committed cells**, spilling ANF cells only at non-$M_s$-linear products or explicit `shiftCommit` cuts, and proving **`stage_sound` once**;
- **Search-Free `ConvDag`, Schematic `DerivDag`, & Straight-Line QROM Proof Spine (`Aurora/Core/JudgeSpec.lean`, `Aurora/Proof/*`)**: `CamHandle`-memoized conversion checking with decremented `budget - 1`, finite first-order `RuleSchema` derivation checking (`0` opaque host `Prop` closures), and a `~6.5k–9.5k`-LoC straight-line ROM/QROM proof portfolio (`FoldAcc` + Small-Space Streaming Sumcheck `2025/611`, Read-Once `MBP` + width-3 jagged placement + $\mathbb{F}_2$ Gauss-Jordan `TensorLayout ↪ MBP`, `GF(2^192)` `BinPcs` `[CWYZ26]`, `WHIR`/`LiftWHIR` `[DKT26]`, `TensorZoda`, Vectorized Port `Twist` + `Hotwire` + Word-Direct `PointerLinkCo`, Slot-First `BitZ` v4, and `SealC` + `OpeningShipped` + char-2 Hilbert-90 1-square hiding);
- **5-Primitive Semantic OS, `Aul4`, & Multiplayer Projections (`Aurora/OS/Kernel.lean`, [`Aul4/KernelSpec.lean`](Aul4/KernelSpec.lean))**: 16-ary `CapNode` suffix routing, $O(1)$ `SpaceBank` `MountStub` revocation, sporadic `seL4-RT` `SchedCtx`, `pcmCore`-graded `SoonSlot` delimited `Resumption`s, `BeltLatch`, unspoofable `evalSem`-bound `RatchetGate`, and capability-partitioned multiplayer `λ_Widget` / `Grove` workspaces.

---

## Architecture Map

Normative anchors: **[`ARCHITECTURE.md`](ARCHITECTURE.md)** · **[`WORKDAG.toml`](WORKDAG.toml)** · **[`archaeology/18`](archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md)**

```
  [protocols-and-roadmap/]
    ├── 01-authmesh-dreggfi-and-onion.md      ObliviousNaming, EpochPIR, 4 PQ encryption profiles, adaptor
    │                                         PTLCs, GR(2^128,d) Dark CoW, 180B SURBs, pqtlsn, IC economics
    ├── 02-verifiable-confidential-ai-poa.md  3-Gear zkML (PIR probes, K^- Optic pullback + @Hid MXFP4/D1b,
    │                                         FoldAcc streaming), vCKKS RNS Matrix-FHE, DORAM, POA
    └── 03-bootstrap-and-oracle-answers.md    Answers to Dec-2026 Metatheory Q1–Q20 & Lean 4.37.1 monorepo plan
                    ▲
                    │
  [semantic-os/]
    ├── 04-adjoint-gui-and-grove-media.md     λ_Widget multiplayer push lenses, Grove graph-CRDT live books,
    │                                         SemidirectGsp, SupportSheaf O(log n) views, law/rule/want ops
    ├── 03-open-world-soonvars-and-portals.md BranchRights, <P|B|Q> cut-elimination trust dial, CoReceipt (A\B)
    │                                         + DA JointOpening, 7-mode Soonvar<T>, 4 Anchorcalls + 2 Powercalls
    ├── 02-umem-sel4rt-and-resumptions.md     16-ary fixed-guard CapNode vs Codeword-IS-Storage DataLeaf,
    │                                         SpaceBank O(1) revoke, seL4-RT SchedCtx, pcmCore SoonSlot resumptions
    └── 01-panzk-semvm-and-zklean.md          Next-gen SemVm, Pancake/HolMeta bridge, ZkAurora ConvDag/DerivDag,
                                              C4/Telescope law/rule/want, evalSem-bound RatchetGate upgrades
                    ▲
                    │
  [machines-and-silicon/]                     [proof-machine/]
    ├── 01-isa-lifting-and-binary-tv.md         ├── 01-aff-programs-and-index-mbps.md
    │     Stage-2 NbE lifters (Sail RV64,       │     Aff_M(Cell) 0-gate virtualizer, Read-Once Scheduled MBPs,
    │     Svm sBPF, Jaune EVM) & AuroraIslaris  │     width-3 jagged placement, F2 TensorLayout ↪ MBP, Twist/Hotwire
    │     binary TV + s2n-bignum/libjade ⟦τ⟧   ├── 02-oracle-algebra-and-hiding.md
    ├── 02-hardware-rtl-and-physics.md          │     Prefix-causal PresSquares, Gruen + Dao-Thaler SVO, [CWYZ26]
    │     MLIR CIRCT + SiliconEquiv RTL,        │     JointOpening, SealC + OpeningShipped + Hilbert-90 1-sq ZK
    │     FABulous bitstream cones, TUI, SOS    ├── 03-multi-algebra-backends.md
    ├── 03-tigerstyle-storage-transports-and-rack.md  Multi-sorted AlgRegime + straight-line bridgeCut (BitZ v4),
    │     Parametric TigerStyle, NVMe ZNS       │     GF(2^192) BinPcs, WHIR/LiftWHIR [DKT26], <1.38M-gas Fp136,
    │     Codeword-IS-Storage, SPDM + PCIe      │     StreamingVole, CompPoly/ArkLib/BinaryJoltQed verified reuse
    │     IDE/TDISP -> 180B SURBs, (t,N) blades └── 04-receivers-recursion-and-chains.md
    ├── 04-aul4-cross-arch-microkernel.md             AuroraChoreo C.toPublic Shell+VOp -> C99, WASM, Small-Space
    │     aul4 (Aurora L4): Orn₀ feature-parametric   Streaming Sumcheck (2025/611) + FoldAcc/UFD joins, Jaune EVM,
    │     cross-arch kernel/HYP, 3-cell fastpaths,    and trjitt Solana SBPFv3
    │     lazy VCPU/FPU tokens, 15x hoisted 2-stage TLBs
    └── 05-capability-tcu-and-systolic-codesign.md
          Region-tagged SkewRig TCUs (0 HBM tag tax),
          tri-modal PAST systolic silicon (II=1),
          Layout=MBP & in-situ FoldAcc forward tap
                    ▲                                                 ▲
                    └────────────────────────┬────────────────────────┘
                                             │
  [foundations/]  (backed by primary-source dossiers in [archaeology/01..18] & live [atlas/index.html])
    ├── 06-oplss-hypermechanization-and-lean-monorepo.md  Two-gate NoScar (grind intact), AuroraSOGAT, AuroraProb/Owl,
    │                                                     AuroraChoreo, AuroraLithium/DimSum, CompPoly/ArkLib reuse
    ├── 05-uc-agility-evolution-and-open-world.md  Straight-line QROM UC, ⟦τ⟧ agility, sheaf domains, RatchetGate
    ├── 04-arrows-refinement-and-judges.md    Type-valued 3-/4-cells, ℙres squares, ConvDag/DerivDag, LobCost
    ├── 03-staging-nbe-and-supercompile.md    2LTT vs □ vs ThunkVal, Aff_M(Cell) LNL NbE, 65535-sat CamSummary64
    ├── 02-skewrig-fip-and-memory.md          6-point SkewRig, 3-index SplitCtx/SplitView (Φ ; Δ), System D, leases
    └── 01-polarized-adjoint-core.md          Lean-4.37.1 (L_SkewRig[Σ_alg] ⇄ K_μ~μ) < M_s < G, multi-sorted Syntax,
                                              bridgeCut, 3 folds, 15-tag ABT(KernelOp), Controlled Unfolding
```

---

## Document Directory

### 0. Normative Root Anchors
- **[`ARCHITECTURE.md`](ARCHITECTURE.md):** Single normative architectural reference for Aurora's four-mode `(L_SkewRig[Σ_alg] ⇄ K_μ~μ) < M_s < G` core, `~6.5k–9.5k`-LoC straight-line QROM proof spine, `ConvDag`/`DerivDag` certificate kernel, 5-primitive Semantic OS, and canonical Lean `v4.37.1` module map.
- **[`WORKDAG.toml`](WORKDAG.toml):** Topological engineering DAG governing stage-gated interface locking, `forbid_parallel_ir_twins = true`, two-gate axiom verification (`#verify_executable` vs. `#verify_soundness`), and `lean-audit` compiled-IR / algorithmic-complexity gates.

### I. Logical Foundations & OPLSS Hypermechanization (`foundations/`)
1. [01 — The Polarized Adjoint + Staged Core (`AuroraCore`)](foundations/01-polarized-adjoint-core.md): Four-mode `(L_SkewRig[Σ_alg] ⇄ K_μ~μ) < M_s < G` lattice, intrinsically multi-sorted `(Φ ; Δ)` `L ⇄ K` normal form (`BitVec w`, lawful `CommRingModel`, System D shifts, straight-line `bridgeCut`, and three folds `evalSem`/`costDynamicWcet`/`costStaticCircuit`), 15-tag `ABT(KernelOp)`, Fire-Triangle resolution (`∂CBPV` `ThunkVal` & co-dependent half-cuts), Controlled Unfolding, and two-gate `NoScar` verification.
2. [02 — SkewRig In-Place Memory, Bunched `Γ = Umem` Contexts, Sharing Shifts, and Linear Leases](foundations/02-skewrig-fip-and-memory.md): 6-point non-associative `FIPGrade` `SkewRig` (`closure_lock`, `exact_closure_lock`), 3-index relational context splitting (`SplitCtx`, `SplitView`) over 16-ary `(Φ ; Δ)` `UmemView`, judgment-enforced `(fip, phase, sec)`, System D `shiftCommit`/`shiftPullback`/`letVal`, `GIDesc` derivative zippers, and generational DMA leases.
3. [03 — Staging, Collapsing Towers, and Supercompilation](foundations/03-staging-nbe-and-supercompile.md): Separating 2LTT `Code A` ($\Uparrow^{M_s}_L A$), `DeLaM` $\square(\Phi \mathbin{;} \Delta \vdash_L A)$, and `∂CBPV` `ThunkVal B` ($\uparrow^{M_s}_K B$); Mode-`M_s` LNL NbE + `Aff_M(Cell)` virtualizer (`0` gates/cells for linear ops, `stage_sound` proved once); `65535`-saturated payload-mixed `CamSummary64` arenas; `SoonSlot` migration; and `< 150 KB` `aurorac-micro`.
4. [04 — Untruncated Proof-Relevant $(\omega, \omega)$-Polygraphs, Double Category $\mathbb{P}\mathsf{res}$, Judges, and Autoresearch](foundations/04-arrows-refinement-and-judges.md): `Type`-valued 3-/4-cells (`Orn₀` grade-`0` runtime erasure without `Prop` witness squashing), prefix-causal `PresSquares`, `CamHandle`-memoized `ConvDag` (`budget - 1`), finite first-order schematic `RuleSchema`/`DerivDag` (`0` host `Prop` closures), `JudgeSpec` + `LobCost` sharpness, and two-gear certificate search.
5. [05 — Universal Composability, Cryptographic Agility, Open-World Pluralism, and Non-Stop Evolution](foundations/05-uc-agility-evolution-and-open-world.md): Straight-line non-rewinding QROM UC over bunched `K`-modules, `⟦τ⟧` semantic-ABI cryptographic agility & assumption cones, `DataCover` sheaf gluing, and 4-tier evolution anchored by the unspoofable `evalSem`-bound `RatchetGate`.
6. [06 — OPLSS Hypermechanization & The Sovereign Lean 4.37.1 Monorepo](foundations/06-oplss-hypermechanization-and-lean-monorepo.md): Two-gate `#verify_executable` (`grind` intact) & `#verify_soundness`, external verified reuse (`CompPoly`, `ArkLib`, `BinaryJoltQed`, `s2n-bignum`, `formosa-libjade`), `AuroraSOGAT`, `AuroraProb`/`AuroraOwl`, `AuroraChoreo`, `AuroraLithium`/`AuroraDimSum`, and `SlottedEgglog × turchin`.

### II. The Unified Proof Machine (`proof-machine/`)
1. [01 — Free Affine Programs, Matrix Branching Programs, and Open Links](proof-machine/01-aff-programs-and-index-mbps.md): `Aff_M(Cell)` compile-time linear virtualizer, Read-Once Scheduled `MBP`s ($O(|L|\cdot w^2)$ MLE), width-3 jagged placement + $\mathbb{F}_2$ Gauss-Jordan `TensorLayout ↪ MBP`, cone-propagated `CostVector`, and Vectorized Port `Twist` + `Hotwire` block pointers + Word-Direct `PointerLinkCo`.
2. [02 — Multi-Phase Graded Oracle Algebra, Boundary Hiding, and QROM Fiat–Shamir](proof-machine/02-oracle-algebra-and-hiding.md): Prefix-causal `RbrGhost`/`PresSquares`, Gruen $g_1$-omission + Dao–Thaler Small-Value Sumcheck, `[CWYZ26]` `JointOpening` under proven `[DKT26]` Johnson / unique bounds, `SealC` 2-eq product check + `OpeningShipped` (`UniformPlan`) + Frigo–Shelat char-2 Hilbert-90 1-square mask + transparent intermediate recursion, and `Qsag.Oracle` straight-line QROM extraction.
3. [03 — Multi-Algebra Backends Under One Core](proof-machine/03-multi-algebra-backends.md): Lawful `CommRingModel` regimes + straight-line `bridgeCut` over shared `{0,1}^w` bits (Slot-First `BitZ` v4 `MappedSumcheck`), `GF(2^192)` (`Ext3`) `BinPcs` `[CWYZ26]`, `WHIR`/`LiftWHIR` (`[DKT26]` `4.35×–6.72×` online evals) + `< 1.38M`-gas Cancun `Fp136` split bridge, `StreamingVole`, optional external `Akita` static-weight adapter (`AllowLatticeTransport`), and `CompPoly`/`ArkLib` integration.
4. [04 — Receivers as Terms, Small-Space Streaming, Open `FoldAcc`, and Chain Verifiers](proof-machine/04-receivers-recursion-and-chains.md): `AuroraChoreo` `C.toPublic` unified two-strata (`Shell + VOp`) receivers compiling to C99, WASM, Small-Space Streaming Sumcheck (`2025/611`, `0` tiny-shard IVC) + open `FoldAcc` / `CycleSound` / `GigacircuitSparseRam` UFD joins + `[CWYZ26]` `JointOpening`, Cancun/Pectra & EIP-8288 `Jaune` EVM, and `trjitt` Solana `SBPFv3`.

### III. Machines, Binary Translation Validation, and Silicon (`machines-and-silicon/`)
1. [01 — Generic ISA Lifters and Verified Native Crypto Linking](machines-and-silicon/01-isa-lifting-and-binary-tv.md): Stage-2 NbE lifters (`Sail` RV64GC/V/H, `Svm` sBPF, `Jaune` EVM), `< 3,000`-LoC `#![no_std]` `dwwn-accel` verified via `AuroraIslaris` + `AuroraDimSum`, and semantic `⟦τ⟧` FFI linking `awslabs/s2n-bignum` & `formosa-libjade`.
2. [02 — Hardware RTL, Bitstream Readback, and Behavioral Envelopes](machines-and-silicon/02-hardware-rtl-and-physics.md): `AuroraCore → MLIR CIRCT` + `SiliconEquiv` RTL, `fabulous-readback@1` zero-PnR-trust bitstream cones, Nitpicker/TUI isolated display planes, behavioral $\mathbb{Q}$-interval/SOS/TCAD monitors, and clear separation of open-PDK MPW testbeds from datacenter silicon.
3. [03 — Verified TigerStyle, NVMe ZNS `Codeword-IS-Storage`, Confidential Transports, and `(t, N)` Blades](machines-and-silicon/03-tigerstyle-storage-transports-and-rack.md): Parametric TigerStyle typing laws + VOPR simulation, NVMe ZNS `TensorZoda` codeword storage, `CCA/CoVE-IO` + `SPDM 1.3 + PCIe 6.0 IDE/TDISP + CXL 3.1 TSP` fabrics out to `180 B` SURBs, and PDK-agnostic `Caliptra 2.0/Darjeeling` + `seL4`/`aul4`/`LionsOS`/`sDDF` `(t, N)` multi-domain racks.
4. [04 — `aul4` (Aurora L4): Feature-Parametric Cross-Architecture Microkernel Verification, Binary Fastpaths, and Zero-GC Synthesis](machines-and-silicon/04-aul4-cross-arch-microkernel.md): `GIDesc.Orn₀` `0`-diff feature-indexed ornaments (`HYP`, `MCS`, `FPU`, `IOMMU`, `SMP`), `(Φ ; Δ)` + `AuroraLithium` spatial framing & linear `Untyped` retyping, 5-hook `Telescope` mixins, 1-/2-stage `RadixWalkSpec` ([`Aul4/KernelSpec.lean`](Aul4/KernelSpec.lean)), 3-cell IPC/VM-exit fastpaths, lazy VCPU/FPU residency tokens, and `10×–15×` hoisted 2-stage zkVM TLBs.
5. [05 — Region-Tagged Capability `TCU`s, Tri-Modal `PAST` Systolic Silicon, and Accelerator-to-Proof Hardware Co-Design](machines-and-silicon/05-capability-tcu-and-systolic-codesign.md): `PERM_STORE_CAP` region-scoped `FIPGrade` + `Hue × Color` `EPVT` capabilities (`0` HBM tag tax, $O(1)$ zero-sweep retraction, `SpecCapGate`), hardware `TCU` linear DMA endpoints, `II = 1` shared-compressor `MXFP4`/`GF(2^192)`/`Fp61` `PAST` systolic tiles with in-situ `FoldAcc` tap, and `KnoxIPR` + `DOM`/`PINI` physical security gates.

### IV. The Semantic Operating System (`semantic-os/`)
1. [01 — PanZk, SemVm, ZkAurora, and Self-Upgrading Contracts](semantic-os/01-panzk-semvm-and-zklean.md): Next-gen `SemVm`, HOL4/CakeML `Pancake` OpenTheory bridge, `ZkAurora` `ConvDag`/`DerivDag` + reflective `CertCut`s, acyclic `Telescope` + ordered C4 MRO + `law`/`rule`/`want` governance, and `evalSem`-bound `RatchetGate` (`UpgradeBundle` + `BidirectionalRatchetCert`).
2. [02 — Guarded Spatial Memory, seL4-RT Budgets, and Delimited Resumptions](semantic-os/02-umem-sel4rt-and-resumptions.md): 16-ary fixed-guard `CapNode` vs. `Codeword-IS-Storage` `DataLeaf` (pre-butterfly Stage-0 `rt_Umem ≡ rt_Zoda_Y ≡ rt_BinPcs_0` + Two-Tier `Veiled` multi-turn overlays), `SpaceBank` $O(1)$ `MountStub` revocation, `seL4-RT` sporadic `SchedCtx` + upstream boost, and generational `SoonSlot` `pcmCore`-graded delimited `Resumption`s.
3. [03 — Open-World Protocols, Soonvars, Anchorcalls, and Crash Durability](semantic-os/03-open-world-soonvars-and-portals.md): `BranchRights`, `SegmentedIConfluent`, the 3-regime `<P | B | Q>` cut-elimination trust dial, 7-constraint `Soonvar<T>`s, 4 `Anchorcalls` + 2 `Powercalls`, and `NODROP`/destination-dominated PoWER durability.
4. [04 — Decentralized Multiplayer Projections and Bidirectionally Typed Live Books](semantic-os/04-adjoint-gui-and-grove-media.md): Capability-partitioned multiplayer workspaces over `GIDesc` graphs and `Grove` commutative/semi-commutative media books, $\lambda_{\text{Widget}}$ zero-copy push lenses (3D spatial viewports, proof cut DAGs, timelines, node graphs), `SupportSheaf` $O(\log n)$ views, and unified `law`/`rule`/`want` operator invocations.

### V. Cryptography, Verifiable AI, and Monorepo Roadmap (`protocols-and-roadmap/`)
1. [01 — Authmesh, Shielded Multi-Chain Value, Onion Routing, and Economics](protocols-and-roadmap/01-authmesh-dreggfi-and-onion.md): `ObliviousNaming` + `EpochPIR`, 4 PQ encryption profiles (`StealthKem`, `MultiRecipientKem(S)`, `ThresholdWitnessKem`, `CuckooRbe`), `< 1.38M`-gas shielded vaults, rank-scaled $\mathcal{A}_{\mathrm{GR}}(2^{128}, d)$ Dark CoW, `180 B` SURBs, `pqtlsn`, and chain-agnostic `ConservationAsset` economics.
2. [02 — Verifiable & Confidential AI and the Public Operatorless Agent](protocols-and-roadmap/02-verifiable-confidential-ai-poa.md): 3-gear verifiable inference (`K^-` coterm pullback + `@Prover[Hid]` `MXFP4` scales + `Sable` Q/K split + `[RRR16]` row-checksums + `< 1.5×` forward-in-L2 `FoldAcc` MoE layer folding), `vCKKS`-verified rank-scaled RNS Matrix-FHE LoRA, `(t, N)` VeriFSS DORAM key-shredding, and hostless DA-coupled `CommonsMind`.
3. [03 — Answers to December 2026 Metatheory Q1–Q20 and Lean 4.37.1 Monorepo Roadmap](protocols-and-roadmap/03-bootstrap-and-oracle-answers.md): Point-by-point answers to Q1–Q20 and the 4-phase consolidation roadmap inside our unified Lean `v4.37.1` monorepo.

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
17. [17 — Retiring Legacy Workshop Proof Warts: The Late-2025 / December-2026 SOTA Proof-System Synthesis](archaeology/17-dec2026-sota-proof-systems-synthesis.md) *(historical exploratory survey; superseded where divergent by [`ARCHITECTURE.md`](ARCHITECTURE.md) and [`archaeology/18`](archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md))*
18. **[18 — Proof-System Cold Water, Workshop Compositions That Sang, and External Verified Crypto & Polynomial Reuse](archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md)** *(normative cryptographic & reuse anchor)*

### VII. Interactive Architectural Walkthrough & Derived Code Atlas (`docs/map/`, `atlas/`, `tools/`)
- **[Deep Architectural Walkthrough, Equivalence Squares, Deterministic Costs & Decision Ledger (`docs/map/walkthrough.html`)](docs/map/walkthrough.html):** Self-contained offline walkthrough (`1`..`6` tabs, `/` search, dark/light) separating `[TRAILBLAZED]` Lean `v4.37.1` theorems, `[CARTOGRAPHED]` designs, `[NEEDS PERMISSION]` architectural forks (`P-01`..`P-11`), all 14 commuting equivalence squares, deterministic cost/audit formulas, and ML/systems co-design interactions ([`tools/build_walkthrough.py`](tools/build_walkthrough.py)).
- [Interactive Aurora Architecture & Lean 4.37.1 Outliner (`atlas/index.html`)](atlas/index.html): 100% offline multi-projection studio (`5-Stratum Map`, `Dependency & Cut-Elimination Hypergraph`, `Flagship Release-1 Critical-Path Slicer`, and `Live Lean 4.37.1 Outliner & Constructivity Inspector`) derived deterministically from live Markdown chapters and `Aurora/*` + `Aul4/*` `.lean` modules by [`tools/build_atlas.py`](tools/build_atlas.py).

---

## Lineage Ledger: What Consolidates Into Aurora vs. What Is Retired

| Ancestor / External Corpus | What Consolidates Into the Lean `v4.37.1` Aurora Monorepo | What Is Retired & Why |
|---|---|---|
| **`displayed-self`, `turchin`, `lean-audit-kit`, `lean-transport`** | Polarized `0/1` modes, 6-point `FIPGrade` `SkewRig`, `GIDesc` `Orn₀`, `DerivativeFIP` zippers, `CreditStore`, `LevitationSelf`, `Telescope` cones, `leanquote`/`Verso`, `turchin` 2nd-Futamura driver, `lean-audit-kit` compiled-IR/algo gates, `lean-transport` `.olean` repair. | 37-constructor natural-deduction AST, single-sorted Region twins (`forbid_parallel_ir_twins = true`), & 25.6k-LoC extrinsic Kripke boilerplate (replaced by multi-sorted `Syntax.lean`, 15-tag `ABT(KernelOp)`, and `Aff_M(Cell)` `Stage.lean`). |
| **`dregg-winter-workshop`, `Verified-zkEVM/{CompPoly, ArkLib}`, `BinaryJoltQed`** | Straight-line QROM spine: `FoldAcc` + Small-Space Streaming Sumcheck (`2025/611`), Read-Once `MBP` + width-3 jagged placement + $\mathbb{F}_2$ `TensorLayout ↪ MBP`, `GF(2^192)` `BinPcs` `[CWYZ26]`, `WHIR`/`LiftWHIR` `[DKT26]`, `TensorZoda`, Port `Twist` + `Hotwire` + Word-Direct `PointerLinkCo`, Slot-First `BitZ` v4, `SealC` + `OpeningShipped` + Hilbert-90 1-square mask; `CompPoly` (`NTTFast.Packed`, `Mont64x4`) & `BinaryJoltQed` (`OneHotMirror`, Sail RV64IM). | Non-QROM rewinding & high-overhead schemes (`SuperNeo` $76^D$ CWSS + $\sqrt{\varepsilon}$ Jensen loss, `LaBinius`/`LaBRADOR` `713 ms` verify, `IronSpartan` `2.0×` mask codeword + outer R1CS, `LogUp*` ~300-round fractional GKR & pole traps); 95+ Rust twin crates; `VCVio`/`ENNReal` `Classical.choice` on executable paths; closed-`Prop` `RuleEntry` tables; empty-bundle spoofable upgrade checks. |
| **`qsag`, `qsag-chip`, `s2n-bignum`, `formosa-libjade`, `fiat-crypto`** | Constructive (`0-choice`) `Qsag.{Oracle, Coding}`, `PosixCrashWal`, `MacaroonAttenuation`, `JortsKeccakProfiles` (`84,957 CU` 1-TX), `Cut-the-Hash` (`0.87 ms`) + `BeltLatch`, `IsaCt`/`SydTv`/`SpirvSimt` (`duplex_round.comp`), in-house `GF(2^{64/192/320})` `VPCLMUL`/`GFNI`/`PMULL`, plus `s2n-bignum` (HOL Light `.o`) & `formosa-libjade` (Jasmin `Spectre-sct`) behind `⟦τ⟧` FFI. | 56k+ LoC of manual `finProdJoin` tape bijections (replaced by `AuroraProb` + `AuroraOwl`); hand-maintaining bespoke bignum/curve/PQC C/ASM where verified `s2n-bignum`/`formosa-libjade` exist; promoting 5 V `180 nm GF180MCU` / `130 nm` MPW testbeds as datacenter blade silicon. |
| **`sail-riscv-lean`, `ar-lean-svm`, `lean-svm-jit`, `trjitt`, `jaune`, `dragons-net`, `fn`, `landd`, `leanuweave`** | Official Sail `v4.37.1` RV64GC/V/H + `Aul4` `hoisted_twostage_tlb_sound`, Firedancer-tested `Svm` + sBPF JIT + `trjitt`, `jaune` Cancun & EIP-8288 EVM, `SourceGate` + `nanoda`, `Io.Lifecycle` `NODROP`/`sendZc_release` DMA leases, `Delivery` CAS outboxes + `(epoch<<32)` fencing, `SegmentedIConfluent`, VOPR fault simulation. | 91k-LoC ACL2/SBCL/C split & `defthm-owed` gaps (`AuroraLithium` `evalLi` + `Quiver`); CakeML `cake_bitmaps` / Pancake text re-parsing; bare unencrypted SMMU/SPI buses (upgraded to `CCA/CoVE-IO` + `SPDM/PCIe-IDE/TDISP`). |
| **`obend`, `minidregg`, `breadstuffs`, `svenvs`, `spice-smt-bench`** | `ATLAS` 17 laws, `Signature` `[N3-converse]`, `[N4]` `FailClosed`, `DataRefinement`, `ExprCAM` $\to$ `65535`-saturated `AuroraCAM`, `ClairvoyantBook`, `Spec.C4` + `Law.Inherit`, `Genealogy` + `LobCost`, `Slot`/`SupportSheaf`, `SemidirectGsp`, `CertifiedPartialView`, `Fabulous.Readback`, `Grove`, `IntervalCheck`. | 133-file `astra/equirec` cyclic row-shadowing explosion; `StratifiedCut` caller-attested boolean flags; `Sel4MicrokitKernelCore` IPC-free sketch (anchored on `aul4` / upstream verified `seL4` + `LionsOS`/`sDDF`); 2-wire `EpiphanyCompositor`; textbook `.model` cards sold as foundry PCB signoff. |

---

## License

*Aurora* is free software released under the **GNU Affero General Public License v3.0 (`GNU AGPL-3.0`)** — see [`LICENSE`](LICENSE) or <https://www.gnu.org/licenses/agpl-3.0.html>.
