# Dregg Winter Workshop Next (`dwwn`)

This repository specifies the unified logical, cryptographic, compiler, hardware, and operating-system architecture succeeding `dregg-winter-workshop` (1.7M lines of Lean 4 across 20 Lake projects and 112 Rust crates) and its sibling research trees (`displayed-self`, `delvetalk2`, `trjitt`, `minidregg`, `obend`, `breadstuffs`, `svenvs`, `hol-reflection`, `qsag`, `qsag-chip`, `fn`, `landd`, `leanuweave`, `spice-smt-bench`, and `dragons-net`).

The central engineering diagnosis driving `dwwn` is simple: **our previous systems duplicated every computation across four to six incompatible representations because Lean 4's monolithic Calculus of Inductive Constructions (CIC) lacks native staging, substructural memory ownership, polarity/sharing shifts, Controlled Unfolding, and ghost-versus-runtime mode isolation.** Whenever Lean boxed data, leaked `Classical.choice` into executable definitions, or burned 32 GB of kernel RAM unfolding terms, engineers escaped into handwritten Rust crates, separate verifier DSLs (`WordRowsC`, `TransparentVm`, `Sheetpan/Gen`, `EvmDsl`), untyped ACL2 stobjs, or unlinked SystemVerilog and SMT twins.

`dwwn` replaces that sprawl with **`AuroraCore`**: a ~2,200-line self-hosting **4-Mode Homoiconic Polarized Adjoint Type Theory + Untruncated Proof-Relevant $(\omega, \omega)$-Polygraph** (`(L_SkewRig ⇄ K_μ~μ) < M_0 < G` over a 12-operator second-order abstract binding signature `ABT(KernelOp)`), verified in Stage 0 inside Lean 4.37 + standalone Rust `aurorachk` and **immediately cut over to standalone self-hosted `aurorac` (`< 150 KB` `aurorac-micro` resident in every live `Lair`)**. Every circuit, zero-GC systems binary, ISA lifter, cryptographic receiver, EVM/sBPF settlement contract, distributed UC capability protocol, reactive GUI, and sovereign rack blade arises as a mode-typed interpretation of this single core.

---

## Architecture Map

```
  [protocols-and-roadmap/]
    ├── 01-authmesh-dreggfi-and-onion.md      ObliviousNaming, EpochPIR, DRG{DISC2,RABE1,WIBE1,BLE1},
    │                                         Ring71 PTLCs, GR(2^128,5) Dark CoW, 180B SURBs, pqtlsn, IC fees
    ├── 02-verifiable-confidential-ai-poa.md  3-Gear zkML (PIR probes, negative-coterm Optic + MXFP4/D1b,
    │                                         WHIR checkpoints), C127 Matrix-FHE LoRA, VeriFSS DORAM, POA
    └── 03-bootstrap-and-oracle-answers.md    Answers to Wing2 Q1–Q20, Lean-hosted bootstrap, DWW migration
                    ▲
                    │
  [semantic-os/]
    ├── 04-adjoint-gui-and-grove-media.md     λ_Widget push-driven linear GUIs, Grove typed graph-CRDT books,
    │                                         SupportSheaf O(log n) views, dregg:// cap-gated transclusion
    ├── 03-open-world-soonvars-and-portals.md BranchRights, CoReceipt (A \ B) + offline DA openings, 7-mode
    │                                         Soonvar<T>, 4 Anchorcalls + 2 Powercalls, DragonsNet durability
    ├── 02-umem-sel4rt-and-resumptions.md     16-ary fixed-guard CapNode vs DataLeaf, Reanchored FPU, SpaceBank
    │                                         CDT, (B,T) SchedCtx + WCET, SoonSlots, pcmCore resumptions
    └── 01-panzk-semvm-and-zklean.md          Next-gen SemVm, Pancake/HolMeta bridge, ZkAurora + reflective
                                              cuts (LRAT/Farkas/Gröbner/CC), MetaBushel ratchetOptimize
                    ▲
                    │
  [machines-and-silicon/]                     [proof-machine/]
    ├── 01-isa-lifting-and-binary-tv.md         ├── 01-aff-programs-and-index-mbps.md
    │     2-stage NbE lifters (Sail RV64,       │     Aff_M(Cell) functor, Read-Once Matrix Branching
    │     Svm sBPF, Jaune EVM) & SydTv          │     Programs (4-line MLE + Hankel canon), 5 link rules
    │     binary graph-refine++ (~20 externs)   ├── 02-oracle-algebra-and-hiding.md
    ├── 02-hardware-rtl-and-physics.md          │     Prop-Live SplitRed, MappedSumcheck, JointOpening,
    │     SiliconEquiv RTL, FABulous bitstream  │     VEIL/Hid coeffects + OpeningShipped, Qsag/Oracle FS
    │     readback, Epiphany scanout, TCAD/SOS  ├── 03-multi-algebra-backends.md
    └── 03-tigerstyle-storage-transports-and-rack.md  BinPcs/Arx/v4-BitZ/PointerLink/Twist/TensorZoda,
          Verified TigerStyle, NVMe ZNS         │     WHIR-Keccak, Ring71 OuterLab/PikkuFold/FastBool, VOLE
          Codeword-IS-Storage, SMMUv3->SURBs,   └── 04-receivers-recursion-and-chains.md
          ASS2 + QSAG-NI + PCB sovereign rack         One verifier term -> C/WASM, CycleSound recursion,
                    ▲                                 Jaune Cancun EVM (<1.4M split bridge), Solana SBPFv3
                    └─────────────┬─────────────┘
                                  │
                                  ▲
                                  │
  [foundations/]  (backed by primary-source dossiers in [archaeology/01..09])
    ├── 05-uc-agility-evolution-and-open-world.md  Bunched K-module UC, assumption cones, sheaf domains, 4-tier live evolution
    ├── 04-arrows-refinement-and-judges.md    Proof-relevant (ω,ω)-polygraphs, ℙres double category, Judges, 2-gear AI search
    ├── 03-staging-nbe-and-supercompile.md    Wood LNL NbE, bunched DeLaM, 128b AuroraCAM, <150KB aurorac-micro, live hot-swap
    ├── 02-skewrig-fip-and-memory.md          SkewRig, bunched (Φ ; Δ) Γ=Umem, Clairvoyant System D shifts, GIDesc FIP, leases
    └── 01-polarized-adjoint-core.md          (L_SkewRig ⇄ K_μ~μ) < M_0 < G, 12-op ABT(KernelOp) collapsing 37 ctors,
                                              Controlled Unfolding, CertCut, standalone self-hosted aurorac & aurorachk
```

---

## Document Directory

### I. Logical & Type-Theoretic Foundations (`foundations/`)
1. [01 — The Polarized Adjoint + Layered Core](foundations/01-polarized-adjoint-core.md): Mode lattice `(L ⇄ K) < M_s < G`, resolution of Herbelin's paradox and Pédrot–Tabareau's Fire Triangle (`∂CBPV`), negative co-dependent co-telescopes, Gratzer/AnTT opaque-by-default controlled unfolding, and dual-kernel self-verification.
2. [02 — SkewRig In-Place Memory, Sharing Shifts, and Linear Leases](foundations/02-skewrig-fip-and-memory.md): Unifying `displayed-self`'s 5-grade `SkewRig` (`zero | uniq | lin | omega | bot`), Downen–Ariola `System D`'s four polarity/sharing shifts (strict cell, virtual wire, shared DAG cell, control join-point), `GIDesc` derivative zippers, stack/arena bounds, and `dragons-net` generation-counted IO leases.
3. [03 — Staging, Collapsing Towers, and Supercompilation](foundations/03-staging-nbe-and-supercompile.md): Kovács closure-free 2LTT + James Wood's LNL NbE via adjoint meta-modalities, Hu–Pientka `DeLaM` contextual code inspection `□(Ψ ⊢ A)`, Slotted E-Graphs with binders, Turchin supercompilation, and Faré Rideau's Houyhnhnm live tower collapse and state decompilation.
4. [04 — Untruncated Proof-Relevant $(\omega, \omega)$-Polygraphs, Double Category $\mathbb{P}\mathsf{res}$, Judges, and Two-Gear Autoresearch](foundations/04-arrows-refinement-and-judges.md): Proof-relevant higher cells (`CaTT` + `SkewRig` grade-`0` erasure), causal coin wires, statement-changing double category, anti-vacuity `JudgeSpec`s, and two-gear MCTS/LLM superoptimization.
5. [05 — Universal Composability, Cryptographic Agility, Open-World Pluralism, and Non-Stop Evolution](foundations/05-uc-agility-evolution-and-open-world.md): Open cryptographic packages as bunched `K`-modules (`0` manual state-disjointness lemmas), content-hashed assumption cones & rolling multi-epoch migration, choice-free `DataCover` sheaf gluing across escapable `OrderingDomain`s, and 4-tier Löb-classified live evolution.

### II. The Unified Proof Machine (`proof-machine/`)
1. [01 — Free Affine Programs, Matrix Branching Programs, and Open Links](proof-machine/01-aff-programs-and-index-mbps.md): `Aff_M(Cell)` unifying `Arx.linOps`, `SemReg.WordLin`, `TransparentSheetpan.Aff`, and `hidden::Recorder`; Read-Once Matrix Branching Programs (MBPs) for all layouts and uniformity idioms; and open relations with five costed bag-equation link discharges.
2. [02 — Multi-Phase Graded Oracle Algebra, Hiding, and QROM Fiat–Shamir](proof-machine/02-oracle-algebra-and-hiding.md): `Prop`-valued `Live` in `SplitRed` (`0 Classical.choice`), cross-ring `MappedSumcheck`, phased `JointOpening` under `[CWYZ26]` mutual correlated agreement, VEIL `Hid<E>` coeffects + `OpeningShipped` linear-fiber bijections, and `Qsag/Oracle` state-restoration & two-way sponge QROM extraction.
3. [03 — Multi-Algebra Backends Under One Core](proof-machine/03-multi-algebra-backends.md): Characteristic-2 spine (`BinPcs`, `ArxCo` + Flock univariate skip, v4 multi-level `BitZ`, Hotwire `PointerLinkCo`, `Twist` & `GigacircuitSparseRam`, `TensorZoda`), prime-field `WHIR` (`Fp61/Ext5`, `Keccak256` EVM), norm-graded cyclotomic lattice folding (`Ring71` `OuterLab`, `PikkuFold`, `FastBool`), and causal `StreamingVole`.
4. [04 — Receivers as Terms, Tree Recursion, and Chain Verifiers](proof-machine/04-receivers-recursion-and-chains.md): Dissolving the 4-way verifier split (`*C`, `TransparentVm`, `Sheetpan/Gen`, `EvmDsl`/Rust SBF) by deriving all native C/WASM verifiers, `CycleSound` 4-key recursive accumulators, Jaune EVM contracts, and `trjitt` Solana SBF programs from one receiver term.

### III. Machines, Binary Translation Validation, and Silicon (`machines-and-silicon/`)
1. [01 — Generic ISA Lifters and Post-Compiler Rust Disposal](machines-and-silicon/01-isa-lifting-and-binary-tv.md): Two-stage verified partial evaluation across Sail RV64IMAC+H, `Svm` sBPF, and `Jaune` EVM; collapsing 112 Rust crates down to ~20 heap-free SIMD/Vulkan slice primitives verified post-`rustc` via `SydTv` / `Rdna2` cut-point `graph-refine++`.
2. [02 — Hardware RTL, Bitstream Readback, and Physical Certificates](machines-and-silicon/02-hardware-rtl-and-physics.md): Constructive arbitrary-width RTL equivalence (`SiliconEquiv`), place-and-route-free FABulous FPGA bitstream readback cones, Epiphany scanline consent-chrome non-occlusion, and Slotboom-scaled $\mathbb{Q}$-interval TCAD & SOS control barrier certificates.
3. [03 — Verified TigerStyle, NVMe ZNS `Codeword-IS-Storage`, Sans-IO Transports, and Sovereign Rack Blades](machines-and-silicon/03-tigerstyle-storage-transports-and-rack.md): Static zero-allocation TigerStyle typing laws + 28-fault single-binary VOPR simulation, raw NVMe ZNS `TensorZoda` codeword storage, 4-level SMMUv3 Stage-2 confined DMA rings out to `180 B` `POLYVAL` SURBs, `spice-smt-bench` stitched-via/PDN PCB signoff, and `ASS2-0P5` + `QSAG-NI v2` `(t, N)` rack blades.

### IV. The Semantic Operating System (`semantic-os/`)
1. [01 — PanZk, SemVm, ZkAurora, and Self-Upgrading Contracts](semantic-os/01-panzk-semvm-and-zklean.md): Next-gen `SemVm` books, HOL4/OpenTheory & CakeML `Pancake` linking, replacing raw CIC replay with `ZkAurora` + reflective tactic cuts (`LRAT`, `Farkas`, `Gröbner`, congruence closure), and `MetaBushel` permissionless `ratchetOptimize` (`Refines ∧ FloorLive ∧ PreservesDefined ∧ costDrop`).
2. [02 — Guarded Spatial Memory, seL4-RT Budgets, and Delimited Resumptions](semantic-os/02-umem-sel4rt-and-resumptions.md): 16-ary fixed-guard `CapNode` vs `DataLeaf` in `PrefixUmem`, `UmemPcm` Merkle-reanchored FPUs, `SpaceBank` capability derivation trees, `(B, T)` sporadic `SchedCtx` refills with `WCET` admission, generational `SoonSlot`s, and `pcmCore`-graded delimited resumptions with bank-confined holds.
3. [03 — Open-World Protocols, Soonvars, Anchorcalls, and Crash Durability](semantic-os/03-open-world-soonvars-and-portals.md): `BranchRights` contextuality protection, `CoReceipt` subtractive coroutines ($A \setminus B$) with DA-backed offline-Alice joint openings, 7-constraint `Soonvar<T>`s (with `LVar` semilattice narrowing), the 4 `Anchorcalls` + 2 `Powercalls` (`Mode A` vs `Mode B` `RotateStmt`), and `dragons-net` PoWER crash-atomic journals.
4. [04 — Adjoint Reactive GUIs and Bidirectionally Typed Live Books](semantic-os/04-adjoint-gui-and-grove-media.md): $\lambda_{\text{Widget}}$ linear push-driven interfaces (`0` idle CPU, `0` VDOM diffing), `Grove` commutative multi-graph CRDT structure editing where every manual/doc is a live bidirectional IDE, `SupportSheaf` $O(\log n)$ incremental views, and `dregg://` capability-attenuated transclusion.

### V. Cryptography, Verifiable AI, and Bootstrap Plan (`protocols-and-roadmap/`)
1. [01 — Authmesh, DreggFi, Onion Routing, and Incentive Compatibility](protocols-and-roadmap/01-authmesh-dreggfi-and-onion.md): 1-step zero-reveal `ObliviousNaming` + `BsgsSubringEngine` EpochPIR, the 4-regime PQ encryption synthesis (`DRGDISC2`, `DRGRABE1`, `DRGWIBE1` + $\Pi_{\text{wf}}$ + 1st-claim graduation, `DRGBLE1` 96B ZK-DA Cuckoo-BLE), `Ring71` PTLCs, `GR(2^128,5)` Dark CoW, 180B `POLYVAL` SURBs, 1-RTT `pqtlsn`, and court-free Token-2022 economics.
2. [02 — Verifiable & Confidential AI and the Public Operatorless Agent](protocols-and-roadmap/02-verifiable-confidential-ai-poa.md): 3-gear verifiable inference (`StreamReinsPire` PIR probes, negative-coterm Optic pullback + `SpeculativePrefill` + `MXFP4`/`FourRussians`/`D1b` LogUp-GKR, `WHIR` weightless checkpoints), $C_{127}^{(7)}$ 30-bit RNS Matrix-FHE private LoRA, `Dragon's Breath` fountain strips + `MaliciousTreeRam` VeriFSS DORAM, and hostless DA-coupled `CommonsMind`.
3. [03 — Direct Answers to Wing2 Q1–Q20 and Self-Hosting Bootstrap Plan](protocols-and-roadmap/03-bootstrap-and-oracle-answers.md): Point-by-point technical answers to all twenty questions in `wing2`'s Oracle brief, the phased bootstrap inside Lean 4.37 (`AuroraCore`) to standalone self-hosted `aurorac` + `ZkAurora`, and the subsystem-by-subsystem retirement map from `dregg-winter-workshop`.

### VI. Primary-Source Archaeology & Deep Technical Dossiers (`archaeology/`)
1. [01 — `displayed-self` Core, Mechanized Audits, and Open Normalization](archaeology/01-displayed-self-core-and-audits.md)
2. [02 — `displayed-self` FIP, Functorial Dilemma, Mixin Telescopes, and Bunched `Γ = Umem` Contexts](archaeology/02-displayed-self-fip-functorial-mixins.md)
3. [03 — `displayed-self` Surface Toolchain, Self-Levitation Worktrees, Standalone `aurorac`, and Level-0 Reflection](archaeology/03-displayed-self-surface-and-self-hosting.md)
4. [04 — `delvetalk` & `delvetalk2` Live Images, `CheckpointV3`, and Mid-Flight `SoonSlot` Turtle Hot-Swapping](archaeology/04-delvetalk-and-live-images.md)
5. [05 — `obend` Multi-Epoch Audit: Clairvoyant Cost, LTUO vs. `astra/equirec`, `Genealogy`, and Workshop 1–3 Trials](archaeology/05-obend-clairvoyance-ltuo-and-evolution.md)
6. [06 — `breadstuffs`, `minidregg`, `svenvs`, `hol-reflection`, and Isabelle vs. HOL4 vs. Lean 4 vs. `AuroraCore`](archaeology/06-breadstuffs-minidregg-svenvs-and-provers.md)
7. [07 — `qsag`, Post-Quantum Silicon, Logic-to-PIOP Compilers, `Codeword-IS-Storage` `Umem`, and the `< 1.4M`-Gas Split EVM Bridge](archaeology/07-qsag-silicon-and-gigabrain-proof-wiring.md)
8. [08 — Untruncated $(\omega, \omega)$-Polygraphs (`CaTT`), Causal Coin Wires, Diagram Duals, and the Cut-Elimination Trust Dial](archaeology/08-polygraphic-3cells-and-cut-elimination.md)
9. [09 — `fn` Verified TigerStyle, `landd`, `leanuweave`, `spice-smt-bench`, and Chip-to-Motherboard-to-Rack Systems](archaeology/09-fn-verified-tigerstyle-storage-network-rack.md)

---

## Lineage Ledger: What Survives vs. What Dies

| Ancestor Repo | What Survives Into `dwwn` | What Is Retired & Why |
|---|---|---|
| **`displayed-self`** | Polarized `0/1` mode split, `SkewRig` (`{0, uniq, lin, ω, bot}`), `GIDesc` zero-cost index erasure, `DerivativeFIP` zipper slot reuse, `CreditStore`, `Telescope` obligation cones. | Extended with 2LTT NbE staging, `DeLaM` intensional code modality `□(Ψ ⊢ A)`, `System D` 4 sharing shifts, classical process mode `K`, and ghost mode `G`. |
| **`dregg-winter-workshop`** | Binary & prime/lattice proof math (`BinPcs`, `OpeningShipped`, `HiddenAlgebra`, `Arx`+skip, `PointerLink`, `Twist`/`GigacircuitSparseRam`, `TensorZoda`, `WHIR-Keccak`, `OuterLab`, `FastBool`, `StreamingVole`), `Sail`/`Svm`/`Jaune` machine semantics, `Bushel`/`MetaBushel`/`CoReceipt`, `DreggFi`/`Authmesh`, 3-gear zkML, `C127` FHE, `CommonsMind` `veil/`. | 90+ Rust twin/planner/codec crates, 4 duplicated verifier languages, `SelfShoutCo`, legacy `ZK-Ligero`/`CosetBaseFold`, multi-round interactive `Dispute58`/`Ed448` courts, uncompressed 1-bit `UmemTree` branches, raw 15.4M-word CIC replay for routine ratchets. |
| **`qsag` & `qsag-chip`** | Constructive (`0 Classical.choice`) `Qsag/Oracle` (RBR state-restoration, prefix Merkle extraction, sponge 2-way indifferentiability, QROM, `ProbPkg`), `CathedralKit`, `SydTv` ELF/SPIR-V translation validation, `Cut-the-Hash` + `BeltLatch`, `SiliconEquiv` RTL proofs, `QSAG-NI` / `ASS2` silicon targets. | Legacy Poseidon2 leaves in `qsag-agg` and 10–23 MB ZKBoo `BlindVC` issuance proofs (superseded by Keccak/TurboSHAKE + `< 280 KB` `ZKU1`/`OuterLab` proofs). |
| **`trjitt` & `dragons-net`** | Kernel-checked definition reflection (`ReflectDef`), verified sBPF/x64 codegen, `SourceGate` + dual-kernel `Audit`, generation-counted linear `io_uring`/`sDDF` lease lifecycles (`cancel_never_releases`), PoWER/LazyFS crash-atomic SipHash journals. | Pretty-printing Pancake text to re-parse in HOL4, CakeML's `main`-only / 5-word `cake_bitmaps` GC header constraint, and writing manual imperative twins beside specs. |
| **`obend` & `minidregg` & `breadstuffs`** | `ATLAS` 17 design laws, `DataRefinement`, `ExprCAM` 64-bit hash-consed DAG arenas, `Judge`/`Format` + `Genealogy`, `Device` $\mathbb{Q}$-interval TCAD, `Fabulous/Readback` bitstream cones, `Gpu/Rdna2` TV, `EpiphanyCompositor`, `Grove` + `SupportSheaf`, `GatedAffordance`, `TokenAutonomy`, coend intents, $2\delta$ frame clocks. | Untyped fuel-stepped `Core4` prototype soup, `Obend/Lower` disconnected `LExpr`, `AutoCert` `[0,1]` domain defaulting, hand-typed `.sv`/`.smt2` masquerading as emitted, and 31-bit BabyBear scalar heap roots. |
