# Aurora — Sovereign Proof, Programming, and Operating System

*Aurora* (named after "Ship" in Kim Stanley Robinson's *Aurora*) is a sovereign proof, programming, and operating system developed in Lean `v4.37.1` under **`GNU AGPL-3.0`** ([`LICENSE`](LICENSE)). Its normative system architecture is specified in [`ARCHITECTURE.md`](ARCHITECTURE.md), its stage-gated engineering and verification graph is tracked in [`WORKDAG.toml`](WORKDAG.toml), and its `.olean`-checked Skew–Mosaic monograph lives in [`docs/papers/aurora-skew-mosaic/`](docs/papers/aurora-skew-mosaic/README.md).

---

## 1. Two Lean `v4.37.1` Strata & Verification Gates

Aurora splits its codebase into two separately built Lean `v4.37.1` projects so that executable compilers, verifiers, and microkernel transitions carry zero Mathlib runtime footprint while continuous/probabilistic/coding-theoretic reductions rest directly on Mathlib:

| Stratum | Lake Root | Scale | Axiom & Constructivity Policy | Primary Gate |
|---|---|---|---|---|
| **Executable & Operational Stratum** | [`Aurora.lean`](Aurora.lean), [`Aul4.lean`](Aul4.lean) ([`lakefile.lean`](lakefile.lean)) | `933` modules · `19,106` theorems · `22,926` `Type` definitions | Zero Mathlib; zero `sorryAx`, custom `axiom`, `Lean.ofReduceBool`, `Lean.ofReduceNat`, or `Lean.trustCompiler`; zero `Classical.choice` in manifest executable verifier roots; every `@[csimp]` equality pinned in [`Checks.lean`](Aurora/LintMain/Checks.lean); multi-premise theorems checked for closed inhabitedness witnesses ([`NoScar.lean`](Aurora/Gate/NoScar.lean)). | `.lake/build/bin/aurora-lint` |
| **Ghost Soundness Stratum (`G`)** | [`soundness/AuroraSoundness.lean`](soundness/AuroraSoundness.lean) ([`soundness/lakefile.lean`](soundness/lakefile.lean)) | `17` modules · `1,731` constants (`42,936` closure) | Built on `mathlib4 @ v4.37.1`; standard logical axioms `{propext, Classical.choice, Quot.sound}` only; grounds Reed–Solomon / 2-table WHIR mutual correlated agreement, ZODA erasure sampling, Farkas / Carathéodory market duality, bunched Lilac/Eris independence, and compressed-oracle QROM extraction. | `cd soundness && .lake/build/bin/soundness-check` |

### Executables & Verification Suite

```sh
# 1. Build default libraries and audit/lint gates (Aurora, Aul4, aurora-audit, aurora-lint)
lake build

# 2. Whole-environment axiom, @[csimp] allowlist, choice-freedom, and premise-coverage gate
.lake/build/bin/aurora-lint

# 3. 54 deterministic executable regression & tamper-rejection audits
.lake/build/bin/aurora-audit

# 4. Constrained inductive-relation property-based testing + planted false-conjecture refutation
lake build aurora-pbt && .lake/build/bin/aurora-pbt --samples 1000

# 5. Lean <-> C99 differential equivalence & mutant-killing harness (aurorac-micro + aul4_os_fastpath)
python3 tools/diffo_harness.py

# 6. Salted 2-table 384-bit WHIR dynamic circuit prover, byte verifier, and reflective EqSat upgrade demo
lake build aurora-prove aurora-verify aurora-reflective-upgrade aurora-carry-bench aurora-bench
.lake/build/bin/aurora-prove --all-workloads --out-dir build/workloads
.lake/build/bin/aurora-reflective-upgrade build/upgrade.aprf

# 7. Verify all 39 compiled .olean theorem/definition quotes in the Skew-Mosaic monograph (0 drift)
lake build aurora-paper-verify && .lake/build/bin/aurora-paper-verify

# 8. Mathlib ghost soundness stratum build & axiom audit
cd soundness && lake build AuroraSoundness soundness-check && .lake/build/bin/soundness-check
```

Additional CLI drivers in [`lakefile.lean`](lakefile.lean): `aurora-compile` ([`docs/COMPILE_STATEMENTS.md`](docs/COMPILE_STATEMENTS.md)), `aurorac-emit-golden` (emits verified C99/sBPF verifier sources; [`docs/CHAIN_PACKAGES.md`](docs/CHAIN_PACKAGES.md)), `auroradoc-extract` (single-pass `.olean` JSON environment extractor), and `aurora-grove` ([`docs/GROVE.md`](docs/GROVE.md)).

---

## 2. What Compiles, Runs, and Is Machine-Checked Today

Every row below names compiled Lean `v4.37.1` modules on `main`, what their theorems establish, and the exact boundary of what remains outside each theorem.

### I. Out-of-Phase Skew Implementations & Representation-Changing Live Evolution

- **`Type`-Valued Skew Towers & Partial Stitching** — [`Aurora/Meta/SkewTower/{Base,Compose,Liveness}.lean`](Aurora/Meta/SkewTower/Base.lean):
  Models transition systems as `Type`-valued computation categories (`CompCat`) where `Hom : State → State → Type` carries constructive execution/effect receipts and hom equality lives in `Prop`. `SkewImpl A C` separates `RealizationPoint` from `ObservationPoint` across spans `A ← B → C`, stacks out-of-phase tiers via the comma-cospan `(B₁ × B₂) ↓ Δ_M` (`composeViaCospan`) using Niefield companion/conjoint cell isomorphisms (`CellEqIso`), and stitches partial fast implementations (`I_fast`, lacking global realizability) onto complete baseline machines (`I_base`) via `stitchPartialSkewImpl` and `stitchSkewExact` with zero rollback and additive meter conservation.
- **Representation-Changing `SkewParetoRatchet` & Pocket Framing** — [`Aurora/OS/Evolution/SkewRatchet.lean`](Aurora/OS/Evolution/SkewRatchet.lean), [`LiveSlot.lean`](Aurora/OS/Evolution/LiveSlot.lean):
  Upgrades concrete implementations across distinct state representations (`C_old` $\leadsto$ `C_new`, e.g., boxed cells $\leadsto$ packed SoA words) anchored to a shared abstract floor `A`. `executeLiveExit` departs directly from a holder's in-flight migrated concrete state (`migrateAcrossSkew_sound`, `migrateAlongChain`); `parallelStackCommutes` (14 object, morphism, leg, and crossing-point bijections) and `selectivePocketBarrier` flush one holder's pocket while keeping off-holder pockets idle (`frameIdle`) and preserving state-projected `SplitView` frames; reified 4-term bytecode headers (`ReifiedSkewCodeHeader`) enforce syntactic `wcetSteps` bounds on migration and witness realization while keeping `A` erased at runtime.
- **Binary-Word Reflective `EqSat` $\to$ `AURM` $\to$ `ZkBook` $\to$ `SkewParetoRatchet` Pipeline** — [`Aurora/OS/Evolution/ReflectiveEqSatRatchet.lean`](Aurora/OS/Evolution/ReflectiveEqSatRatchet.lean), [`ReflectiveUpgradeMain.lean`](Aurora/ReflectiveUpgradeMain.lean):
  Reflects endpoint costs and WCET budgets as 64-bit `Prim64` binary words (zero unary Peano numerals), compiling an e-graph equality-saturation optimization (`334 B` `AURM` certificate) + `PinnedUpgradePolicy` (`.kernelOnly` trust) into a `9,122`-wire / `11,940`-row `ProvableCircuit GF192Word` proved end-to-end with a 256-query 384-bit WHIR `.aprf` proof in `~19 s` at `97.8 MiB` peak RSS (`reflectiveEqSatUpgrade_sound_preserves_pocket_exit`). *Boundary:* `reflectiveEqSatUpgrade_complete` takes runtime-checked optimizer/layout/clear-assignment evidence as explicit hypotheses rather than reducing the full 9,122-wire witness inside Lean's kernel.

### II. Polarized Adjoint Core, Memoized `AURM` Replay, Rewriting, & Hosted `aurora%`

- **Homoiconic Arena, `SkewRig` Grades, & Bidirectional Dependent Typing** — [`ABTAndCAM.lean`](Aurora/Core/ABTAndCAM.lean), [`ModesAndGrades.lean`](Aurora/Core/ModesAndGrades.lean), [`DependentTyping/Checker.lean`](Aurora/Core/DependentTyping/Checker.lean), [`Syntax.lean`](Aurora/Core/Syntax.lean):
  24-tag `AuroraOp` arena extending the 15-op `KernelOp` language with exact node interning (`CamSummary64v2`), 6-point non-associative `FIPGrade` `SkewRig` (`closure_lock`, `ghost_no_downward_flow`), `ParRedABT.confluent`, single-inference `elimEq`, single-pass principal-demand `cut` typing, producer-focused positive-cut progress, short-circuit grade-zero erasure (`ErasureGuard`), and fixed-point `thetaLoop` feedback degree accounting.
- **Order-Independent `ConvTape`, `AURM`, C99 `aurorac-micro`, & `ZkBook`** — [`JudgeSpec/ConvTape.lean`](Aurora/Core/JudgeSpec/ConvTape.lean), [`AuroracMicro.lean`](Aurora/MicroKernel/AuroracMicro.lean), [`c99/aurorac_micro.c`](c99/aurorac_micro.c), [`Lithium/ZkBook.lean`](Aurora/Lithium/ZkBook.lean):
  `NatIndex`-backed postorder subterm indexing + worklist congruence closure (`.sweepCong`), shared bottom-up `evalPrim64` memoization, `O(N \log N)` arena distinctness, bottom-up `AurmGoal` / `AurmCertEmit` DAG evaluation, differential C99 parity (`389/389` corpus + `29/29` blinded mutants killed), and witness-private `ZkBook` upgrade installation (`zkBook_private_install`) under verifier-owned `PinnedUpgradePolicy` (pinning `.kernelOnly` trust, rules, arena prefix, old digest, and finder).
- **CSR Open-Hypergraph Optics, Uniform Pad Coupling, & Indexed Rewriting** — [`OpenHypergraph.lean`](Aurora/Core/OpenHypergraph.lean), [`PadCoupling.lean`](Aurora/Core/PadCoupling.lean), [`SlottedEGraph.lean`](Aurora/Rewrite/SlottedEGraph.lean), [`HypergraphFind.lean`](Aurora/Rewrite/HypergraphFind.lean), [`SupercompileDrive.lean`](Aurora/Rewrite/SupercompileDrive.lean), [`docs/SURFACE.md`](docs/SURFACE.md):
   Hosted `aurora%` elaborates phase-indexed programs to `Syntax.Term`; `OpticVerifier` partitions `.pub` inputs from `.hid` ports and OTP `shiftCommit` pads; `PadCoupling.evalSem_pad_uniform` proves that the triangular per-nonce OTP pad bijection induces identical tape-erased outcome distributions over uniform pad boxes for admitted public-output terms; and `Aurora.Rewrite` provides 38 proved `@[csimp]` fast paths for slotted e-graph hashconsing, convex hypergraph DPO matching, and homeomorphic-embedding supercompilation.

### III. Salted Two-Table 384-Bit WHIR Prover/Verifier, Mosaic Holography, & Mathlib Soundness

- **Dynamic Circuit `.aprf` Prover, Byte/C99/sBPF Verifiers, & Whole-View Bijection** — [`CircuitDynamic.lean`](Aurora/Exec/CircuitDynamic.lean), [`CircuitWholeViewZk.lean`](Aurora/Exec/CircuitWholeViewZk.lean), [`CircuitStatementCodec.lean`](Aurora/Exec/CircuitStatementCodec.lean), [`CircuitRom.lean`](Aurora/Exec/CircuitRom.lean), [`WorkloadStatements.lean`](Aurora/Exec/WorkloadStatements.lean), [`EmitCircuit384.lean`](Aurora/Exec/EmitCircuit384.lean), [`AgaveWhir384.lean`](Aurora/Target/AgaveWhir384.lean):
  Proves and verifies dynamic rank-one circuits over `GF192Word` using salted 2-table `[f_wit, f_mask]` 384-bit Keccak-duplex WHIR commitments, owned-array LCH/Taylor/Steiner passes ([`AdditiveTaylor.lean`](Aurora/Exec/AdditiveTaylor.lean), [`Steiner384.lean`](Aurora/Exec/Steiner384.lean)), Boolean-point `WhirSumcheck` scatter, and 4-array `Cubic` sumcheck half-folding. `CircuitStatementCodec.words_injective` and 12-frame `CircuitRom.absorb_frame_injective` establish canonical statement/transcript parsing; `blinded_whole_circuit_view` proves an involutive pad/coset bijection equating all cubic messages, `[1, γ]` folded evaluations, later WHIR stages, and opened Stage-0 2-table coset rows for fixed initial coins `init`. *Boundaries:* `blinded_whole_circuit_view` idealizes the root-to-coin start `init` and raw Stage-0 root/sibling hashes (random-oracle hiding of unopened 384-bit salted leaves is separate); in `WorkloadStatements`, `w2JoinSplitCircuit` checks non-overflowing 64-bit balance conservation in R1CS while note openings are checked by the host, and `w3` completeness is currently proved on its canonical MXFP4 fixture (`w1` and `w2` completeness are universal).
- **Zero-Adapter `MosaicHolography`, $\Pi_{\text{GBF2}}$ Structure Folding, & $O(\log N)$ Carry `MBP`s** — [`MosaicHolography.lean`](Aurora/Proof/MosaicHolography.lean), [`SkewPresBridge.lean`](Aurora/Proof/SkewPresBridge.lean), [`TensorCarryKeyWeight.lean`](Aurora/Proof/TensorCarryKeyWeight.lean), [`VirtualSpartanMosaic.lean`](Aurora/Proof/VirtualSpartanMosaic.lean), [`GF384Tower.lean`](Aurora/Exec/FieldsSoA/GF384Tower.lean):
  `mosaic_subcube_lift_exact` places heterogeneous polynomials onto suffix-disjoint Boolean subcubes of one table `G` with zero adapter sumcheck rounds; `foldHoloStructureClaims` folds holographic wiring-matrix claims `(vk, α, β, γ)` with nonzero batch-weight enforcement (`holoTwoClaim_fold_soundness_tapes_le` $\le (4\nu + 1)/|S|$, general `rbrGhost_flip_tapes_le`, and `stepHoloAccOp_false_claim_rejected_at_root`); `TensorCarryKeyWeight` contracts strided tensor/monomial $\times$ equality arithmetic progressions in $O(k)$ finite-state bit-carry layers (`45×–787×` measured product/wall-time reduction at $k = 18$ across `GF192Word` and Artin–Schreier `GF384`), coupled to uncommitted linear Virtual-Spartan derived segments in `VirtualSpartanMosaic`.
- **Same-Root Stage-0 ZODA State-Diff Custody & Bounded-Distance Escape** — [`ZodaStateDiffDa.lean`](Aurora/Proof/ZodaStateDiffDa.lean), [`soundness/AuroraSoundness/ZodaEscapeDa.lean`](soundness/AuroraSoundness/ZodaEscapeDa.lean):
  Projects canonical state-diff subcubes directly from the Stage-0 WHIR oracle with zero extra commitments, adds 2-branch split-column Stage-0 leaf authentication, and recovers exact state diffs and post-state `ESCAPE` Merkle paths (`indexedPathOk`) under up to $t_{\text{err}} < (M - K)/2$ erroneous symbols via punctured Berlekamp–Massey with a proved Welch–Berlekamp fallback (`ZodaEscapeDa` grounds polynomial uniqueness and uniform sampling bounds in Mathlib).
- **Budgeted `OracleComp` Game-Hopping & Mathlib `AuroraSoundness`** — [`Prob/OwlAgility/Emulation.lean`](Aurora/Prob/OwlAgility/Emulation.lean), [`soundness/AuroraSoundness/`](soundness/AuroraSoundness.lean):
  Replaces unbounded closure environments with universe-0 polynomial-functor syntax trees `OracleComp I O α` and per-family query budgets `WithinBudget` (`roPrf_tv_le_of_withinBudget`, `oracleEmulates_frame_withinBudget`, lazy/eager RO equivalence, and `oracleEmulates_one_query_not_two`). In `soundness/`, [`ExecWhirSoundness.lean`](soundness/AuroraSoundness/ExecWhirSoundness.lean) proves 2-table `[1, γ]` Stage-0 mutual correlated agreement and `admitted_residualMass_gamma_split` directly over `Aurora.Exec` types (`2^-162` interactive first-stage bound across admitted statements at 256 queries), alongside [`CompressedOracleQrom.lean`](soundness/AuroraSoundness/CompressedOracleQrom.lean) and [`BunchedLilacEris.lean`](soundness/AuroraSoundness/BunchedLilacEris.lean).

### IV. Multi-Region ISA Skew Lifters (`RV64IM`, Mapped-VAS `sBPF`, Cancun `EVM`) & Native Crypto FFI

- **ISA-Agnostic `SkewMosaicCfg` on `RV64IM` & Mapped-VAS `sBPF`** — [`Lift/SkewMosaicCfg.lean`](Aurora/Lift/SkewMosaicCfg.lean), [`Mounts/Rv64SailMount/SkewCfgLower.lean`](Aurora/Mounts/Rv64SailMount/SkewCfgLower.lean), [`Mounts/SvmMount/SkewCfgLower.lean`](Aurora/Mounts/SvmMount/SkewCfgLower.lean):
  Partitions decoded instruction images into basic-block and diamond regions paired with a universal 1-instruction fallback and 3-gear (`cold` $\to$ `warm` $\to$ `hot` `SkewParetoRatchet`) dispatch, symbolic stack/pocket store-forwarding, subword byte-lane ports, and bulk `copy`/`fill`/`compare` span obligations (`skewMosaicTrace_refines_isa`, `rv64SkewMosaic_refines_exec` cross-checked against Unicorn `2.1.4`, and `svmSkewMosaic_refines_exec` cross-checked against LiteSVM strict v3 ELF execution). *Boundary:* `verifyTrace` replays mounted ISA steps while circuit-checking continuation and effect ports; it is not a standalone arithmetic-circuit encoding of the full guest ISA.
- **Cancun EVM Multi-Region `SkewBlockCfg`** — [`Mounts/JauneEvmMount/SkewBlockCfg.lean`](Aurora/Mounts/JauneEvmMount/SkewBlockCfg.lean):
  Hoists per-block EVM stack bounds, forwards stack, memory, persistent (`SLOAD`/`SSTORE`), and EIP-1153 transient (`TLOAD`/`TSTORE`) writes with aligned `KeccakSpanPort` byte-clipping and signed `SSTORE` restoration refunds, proves `evmSkewTrace_refines_exec` via `stitchPartialSkewImpl` (`20/20` Py-EVM `CancunVM` checks), and lowers a 256-bit guarded transfer to `ProvableCircuit GF192Word` (`46` $\to$ `18` rows, `31` $\to$ `3` private cells). *Boundary:* the single-frame mount faults on nested `CALL`/`DELEGATECALL`.
- **Machine Tables & Verified ELF Crypto Linking** — [`Lift/MachineTable.lean`](Aurora/Lift/MachineTable.lean), [`Link/SemanticType.lean`](Aurora/Link/SemanticType.lean), [`Mounts/VerifiedElfMount.lean`](Aurora/Mounts/VerifiedElfMount.lean):
  `Table M Sig` cut-point simulation (`table_sydtv_refines_all_n`), RV64 step-to-Core lowering (`lowerStep_sound`), relational `InhabitsSemFn` / `BiCTree` linking, and x86-64/ARM64 `s2n-bignum` & `formosa-libjade` block models.

### V. `Aul4` Microkernel, Semantic OS Capabilities, & `Grove` Live Books

- **`Aul4` Cross-Architecture Microkernel** — [`Aul4/KernelSpec.lean`](Aul4/KernelSpec.lean), [`Aul4/Kernel/Syscall.lean`](Aul4/Kernel/Syscall.lean), [`c99/aul4_os_fastpath.c`](c99/aul4_os_fastpath.c):
  Whole-kernel capability non-amplification, lasting epoch revocation, sporadic `seL4-RT` `SchedCtx` window isolation, atomic refusal across all syscalls including two-phase `replyRecv` (`kernelStep_error_preserves_state`), `15`-read `Sv39 × Sv39x4` nested radix walk and hoisted 2-stage TLB equivalence (`hoisted_twostage_tlb_sound`), verified against C99 (`757/757` differential vectors + `96/96` C mutants killed).
- **Semantic OS Kernel, 256-Bucket Clock Wheel, ZNS Codeword Storage, & `Grove`** — [`OS/Kernel.lean`](Aurora/OS/Kernel.lean), [`OS/Soonvar/LVarAndWheel.lean`](Aurora/OS/Soonvar/LVarAndWheel.lean), [`OS/Storage/CodewordZnsRecovery.lean`](Aurora/OS/Storage/CodewordZnsRecovery.lean), [`OS/BlenderGrove.lean`](Aurora/OS/BlenderGrove.lean):
  16-ary fixed-guard `CapNode` resolution, $O(1)$ `SpaceBank` revocation, `SoonSlot` generational resumptions, 256-bucket indexed timer wheel, crash-classified NVMe ZNS codeword recovery, and capability-attenuated multiplayer `Grove` books.

### VI. Markets, Oblivious Naming, Custody, PQ Choreography, & Sparse MoE `zkML`

- **Signed Bearer Sub-Assets & Convex-Hull / Farkas Market Clearing** — [`Protocol/Markets/SignedRightsAndHullClearing.lean`](Aurora/Protocol/Markets/SignedRightsAndHullClearing.lean), [`soundness/AuroraSoundness/ConvexHullFarkasMarkets.lean`](soundness/AuroraSoundness/ConvexHullFarkasMarkets.lean):
  Signed home-liability `OwingPort` conservation paired with `Pool5` notes (`signedBatch_conserves_net_zero_and_backing`), unilateral two-account frozen-vault redemption (`twoAccountFrozenUnwind_complete_and_solvent`), 256-bit `DarkLadderBin` ownership, clamped Bernstein convex-hull price certificates (with quadratic Dutch-book counterexample), unimodular basis + Farkas dual polytope escrow bounds (with `det = 2` half-integral rejection), `GF192Word` circuit equivalence, and Mathlib rational/real Farkas & Carathéodory no-Dutch-book duality (`checked_joint_pricing`).
- **Cyclotomic Active `vPIR`, Short-Coefficient `(t, N)` `TOPRF`, & Custody Protocols** — [`Protocol/Naming/CyclotomicActiveVpirToprf.lean`](Aurora/Protocol/Naming/CyclotomicActiveVpirToprf.lean), [`Protocol/Custody/GgmTicketsAndAnonRecovery.lean`](Aurora/Protocol/Custody/GgmTicketsAndAnonRecovery.lean), [`Protocol/Custody/ChainSealedFifoClearing.lean`](Aurora/Protocol/Custody/ChainSealedFifoClearing.lean), [`Protocol/Pool5.lean`](Aurora/Protocol/Pool5.lean):
  Noise-tracked split-cyclotomic BSGS `epochPir_phase_error` with pre-decrypt ring-sketch verification (`vpirPreDecrypt_zero_selective_leak`, `vpirPreDecrypt_sound_or_sis_relation`), short-coefficient negacyclic LWR `TOPRF` rounding agreement + 4-mode `NameLocator` sorted-gap directory & deadline forced-queue drain, single-block Keccak depth-16 `Pool5` quad-tree, `OracleComp`-backed GGM puncturable ticket trees (`roPrf_tv_le_of_withinBudget`), Two-Tier `(f+1, 2f+1, 3f+1)` Commit-with-Vote forced-inclusion escrow, 384-bit salted anonymous guardian recovery + injective 400-bit policy framing, and two-phase `ChainSealedFifoClearing` (`t = f + 1` pre-finality hiding + strict FIFO `clearCursor` pricing invariance). *Boundary:* arithmetic noise bounds, conditional sketch relations, and `OracleComp` random-oracle reductions are mechanized; computational Module-LWE hardness and full NIZK backend privacy are explicit assumptions.
- **Post-Quantum Threshold Choreography & Sparse Top-$K$ MXFP4 `zkML`** — [`Choreo/PqThresholdAndAborts.lean`](Aurora/Choreo/PqThresholdAndAborts.lean), [`Exec/CatgradMosaicMxfp4.lean`](Aurora/Exec/CatgradMosaicMxfp4.lean):
  Exact `SampleDist.tv = 0` fixed-shift lattice rejection sampling, 2-transcript `Module-SIS` extraction, and deadlock-free `(t, N)` branching endpoint projection with deterministic blame; plus active-only Top-$K$ OCP MXFP4 MoE subcube packing (`8×` table reduction at $E = 16, K = 2$), Steiner model multiproofs, and `CatgradTiledOptic` reverse-AD gradient pullback verification.

### VII. `.olean`-Verified Monograph & Derived Code Atlas

- **Compiled `.olean` Paper Verifier & Skew–Mosaic Monograph** — [`HolMeta/OleanPaperVerify.lean`](Aurora/HolMeta/OleanPaperVerify.lean), [`PaperVerifyMain.lean`](Aurora/PaperVerifyMain.lean), [`docs/papers/aurora-skew-mosaic/`](docs/papers/aurora-skew-mosaic/README.md):
  `aurora-paper-verify` loads compiled `.olean` environments directly, checks structural kernel `Expr` types and Tarjan-SCC transitive axiom bitmasks across all 39 cited theorems and definitions in `~1.1 s`, and rejects any drifted signature or disallowed axiom hook with exit `1`.
- **Interactive Code Atlas & Architectural Walkthrough** — [`atlas/index.html`](atlas/index.html) ([`tools/build_atlas.py`](tools/build_atlas.py)) and `docs/map/walkthrough.html` ([`tools/build_walkthrough.py`](tools/build_walkthrough.py)).

---

## 3. Design Chapters, Archaeology Dossiers, & Long-Horizon Roadmap

The chapters below span both implemented subsystems and long-horizon hardware, FHE, multiplayer UI, and monorepo consolidation designs. Where an older chapter or [`archaeology/01..17`](archaeology/) diverges from the live Lean declarations above, **[`ARCHITECTURE.md`](ARCHITECTURE.md), [`archaeology/18`](archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md), and the `.lean` theorem types govern**.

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
    └── 01-panzk-semvm-and-zklean.md          Rooted ZkBook, SkewParetoRatchet & ReflectiveEqSatRatchet,
                                              checked C4 order, schema lenses and scalar Pancake
                    ▲
                    │
  [machines-and-silicon/]                     [proof-machine/]
    ├── 01-isa-lifting-and-binary-tv.md         ├── 01-aff-programs-and-index-mbps.md
    │     SkewMosaicCfg & Stage-2 lifters       │     Affine forms without commitments, Read-Once & Carry MBPs,
    │     (Sail RV64, Svm sBPF, Jaune EVM) &    │     MosaicSubcubeLayout, VirtualSpartan, JaggedLayout
    │     s2n-bignum/libjade ⟦τ⟧                ├── 02-oracle-algebra-and-hiding.md
    ├── 02-hardware-rtl-and-physics.md          │     Prefix-causal PresSquares, Pi_GBF2 MosaicHolography,
    │     MLIR CIRCT + SiliconEquiv RTL,        │     2-table Salted WHIR384 + CircuitWholeViewZk + ZodaStateDiffDa
    │     FABulous bitstream cones, TUI, SOS    ├── 03-multi-algebra-backends.md
    ├── 03-tigerstyle-storage-transports-and-rack.md  Multi-sorted AlgRegime + straight-line bridgeCut (BitZ v4),
    │     Parametric TigerStyle, NVMe ZNS       │     GF(2^192)/GF(2^256)/GF(2^384) towers, Fp61 NTT, Module-SIS
    │     Codeword-IS-Storage, SPDM + PCIe      └── 04-receivers-recursion-and-chains.md
    │     IDE/TDISP -> 180B SURBs, (t,N) blades       Shell + VOp, C99, Wasm, sBPF, EVM, CIRCT
    ├── 04-aul4-cross-arch-microkernel.md
    │     aul4 (Aurora L4): Orn₀ feature-parametric
    │     cross-arch kernel/HYP, atomic syscalls,
    │     15-read hoisted 2-stage Sv39xSv39x4 TLBs
    └── 05-capability-tcu-and-systolic-codesign.md
          Region-tagged SkewRig TCUs (0 HBM tag tax),
          tri-modal PAST, Layout=MBP & FoldAcc tap
                    ▲                                                 ▲
                    └────────────────────────┬────────────────────────┘
                                             │
  [foundations/]  (backed by primary-source dossiers in [archaeology/01..18] & live [atlas/index.html])
    ├── 06-oplss-hypermechanization-and-lean-monorepo.md  aurora-lint, ScopedFoldEngine, aurora-paper-verify,
    │                                                     separate Mathlib soundness project
    ├── 05-uc-agility-evolution-and-open-world.md  Budgeted OracleComp emulation, ⟦τ⟧ agility, SkewParetoRatchet
    ├── 04-arrows-refinement-and-judges.md    SkewTower (B₁×B₂)↓Δ_M, ℙres squares, NatIndex ConvTape, LobCost
    ├── 03-staging-nbe-and-supercompile.md    2LTT vs □ vs ThunkVal, SlottedEGraph, DPO & Supercompile @[csimp]
    ├── 02-skewrig-fip-and-memory.md          6-point SkewRig, 3-index SplitCtx/SplitView (Φ ; Δ), System D, leases
    └── 01-polarized-adjoint-core.md          Lean-4.37.1 (L_SkewRig[Σ_alg] ⇄ K_μ~μ) < M_s < G, multi-sorted Syntax,
                                              PadCoupling, 24-tag AuroraOp arena, Controlled Unfolding
```

### Document Index

- **Normative Root & Guides**: [`ARCHITECTURE.md`](ARCHITECTURE.md) · [`WORKDAG.toml`](WORKDAG.toml) · [`docs/SURFACE.md`](docs/SURFACE.md) · [`docs/CIRCUIT_APRF.md`](docs/CIRCUIT_APRF.md) · [`docs/COMPILE_STATEMENTS.md`](docs/COMPILE_STATEMENTS.md) · [`docs/CHAIN_PACKAGES.md`](docs/CHAIN_PACKAGES.md) · [`docs/BOUND_VERIFIER.md`](docs/BOUND_VERIFIER.md) · [`docs/GROVE.md`](docs/GROVE.md) · [`docs/LEAN_437_SYMM_PLAYBOOK.md`](docs/LEAN_437_SYMM_PLAYBOOK.md) · [`docs/papers/aurora-skew-mosaic/README.md`](docs/papers/aurora-skew-mosaic/README.md)
- **I. Logical Foundations (`foundations/`)**: [`01`](foundations/01-polarized-adjoint-core.md) · [`02`](foundations/02-skewrig-fip-and-memory.md) · [`03`](foundations/03-staging-nbe-and-supercompile.md) · [`04`](foundations/04-arrows-refinement-and-judges.md) · [`05`](foundations/05-uc-agility-evolution-and-open-world.md) · [`06`](foundations/06-oplss-hypermechanization-and-lean-monorepo.md)
- **II. Proof Machine (`proof-machine/`)**: [`01`](proof-machine/01-aff-programs-and-index-mbps.md) · [`02`](proof-machine/02-oracle-algebra-and-hiding.md) · [`03`](proof-machine/03-multi-algebra-backends.md) · [`04`](proof-machine/04-receivers-recursion-and-chains.md)
- **III. Machines & Silicon (`machines-and-silicon/`)**: [`01`](machines-and-silicon/01-isa-lifting-and-binary-tv.md) · [`02`](machines-and-silicon/02-hardware-rtl-and-physics.md) · [`03`](machines-and-silicon/03-tigerstyle-storage-transports-and-rack.md) · [`04`](machines-and-silicon/04-aul4-cross-arch-microkernel.md) · [`05`](machines-and-silicon/05-capability-tcu-and-systolic-codesign.md)
- **IV. Semantic OS (`semantic-os/`)**: [`01`](semantic-os/01-panzk-semvm-and-zklean.md) · [`02`](semantic-os/02-umem-sel4rt-and-resumptions.md) · [`03`](semantic-os/03-open-world-soonvars-and-portals.md) · [`04`](semantic-os/04-adjoint-gui-and-grove-media.md)
- **V. Protocols & Verifiable AI (`protocols-and-roadmap/`)**: [`01`](protocols-and-roadmap/01-authmesh-dreggfi-and-onion.md) · [`02`](protocols-and-roadmap/02-verifiable-confidential-ai-poa.md) · [`03`](protocols-and-roadmap/03-bootstrap-and-oracle-answers.md)
- **VI. Primary-Source Archaeology (`archaeology/`)**: [`01`](archaeology/01-displayed-self-core-and-audits.md) · [`02`](archaeology/02-displayed-self-fip-functorial-mixins.md) · [`03`](archaeology/03-displayed-self-surface-and-self-hosting.md) · [`04`](archaeology/04-delvetalk-and-live-images.md) · [`05`](archaeology/05-obend-clairvoyance-ltuo-and-evolution.md) · [`06`](archaeology/06-breadstuffs-minidregg-svenvs-and-provers.md) · [`07`](archaeology/07-qsag-silicon-and-gigabrain-proof-wiring.md) · [`08`](archaeology/08-polygraphic-3cells-and-cut-elimination.md) · [`09`](archaeology/09-fn-verified-tigerstyle-storage-network-rack.md) · [`10`](archaeology/10-anti-collage-and-generalization-audit.md) · [`11`](archaeology/11-sogats-stc-and-declarative-metatheory.md) · [`12`](archaeology/12-probabilistic-bunched-logic-and-owl-crypto.md) · [`13`](archaeology/13-choreographic-epp-and-late2026-zk-frontier.md) · [`14`](archaeology/14-lithium-dimsum-egglog-systems-automation.md) · [`15`](archaeology/15-formal-hw-codesign-and-sub15x-moe-zkml.md) · [`16`](archaeology/16-spec-review-reconciliation-and-semantics-first-architecture.md) · [`17`](archaeology/17-dec2026-sota-proof-systems-synthesis.md) *(historical survey)* · **[`18`](archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md)** *(normative reuse & proof audit)*

---

## 4. Lineage Ledger: What Consolidates Into Aurora vs. What Is Retired

| Ancestor / External Corpus | Consolidated Into the Lean `v4.37.1` Aurora Monorepo | Retired or Left Outside TCB |
|---|---|---|
| **`ngnghm/towers`, `displayed-self`, `turchin`, `lean-audit-kit`** | `Type`-valued `SkewTower` (`(B₁ × B₂) ↓ Δ_M`, `stitchPartialSkewImpl`), `SkewParetoRatchet` + `ReflectiveEqSatRatchet`, six `FIPGrade`s, `Orn₀`, `CreditZipper`, `SlottedEGraph`, convex hypergraph DPO, Turchin supercompilation, and `.olean`-checked `OleanPaperVerify`. | Cubical `PathP` hom-indexing (replaced by `Type` homs with `Prop` equality); raw-`obsProj`-locked upgrades outlawing layout changes; deriving native heap bounds directly from derivative credits. |
| **`dregg-winter-workshop`, `Verified-zkEVM/{CompPoly, ArkLib}`, `BinaryJoltQed`** | Salted 2-table 384-bit WHIR dynamic circuit engine (`CircuitDynamic`, `CircuitWholeViewZk`, 12-frame `CircuitRom`), zero-adapter `MosaicHolography` + $\Pi_{\text{GBF2}}$, $O(\log N)$ `TensorCarryKeyWeight` + `VirtualSpartanMosaic`, Welch–Berlekamp `ZodaStateDiffDa`, `Read-Once MBP`, `SealC`, `OracleComp` budgeted emulation, and Mathlib `AuroraSoundness`. | Unbounded statistical `UcEnv` over concrete hashes/signatures (replaced by budgeted `OracleComp` + explicit bad-event reductions); unary Peano `Nat.rec` reflection inside upgrade circuits (replaced by 64-bit `Prim64` binary words); `Classical.choice` on executable verifier paths; unpinned wire rule tables. |
| **`qsag`, `s2n-bignum`, `formosa-libjade`, `fiat-crypto`** | Split-cyclotomic BSGS `CyclotomicActiveVpirToprf`, short-coefficient `(t, N)` LWR `TOPRF`, co-path GGM `PuncturableTickets`, Two-Tier `CommitWithVote`, `ChainSealedFifoClearing`, `PqThresholdAndAborts`, signed `OwingPort` + Farkas/Bernstein markets, `GF(2^{64/192/256/384})` & `Fp61` owned-array kernels, and `s2n-bignum` / `formosa-libjade` `⟦τ⟧` ELF block models. | Manual ad-hoc tape bijections without uniform box / `OracleComp` composition; un-gated high-degree spline market curves or non-unimodular integral clearing without dual certificates; 64-bit truncated LP ownership keys. |
| **`sail-riscv-lean`, `ar-lean-svm`, `trjitt`, `jaune`, `fn`** | `SkewMosaicCfg` multi-region lifters (`Rv64SailMount.SkewCfgLower` Unicorn-tested, `SvmMount.SkewCfgLower` LiteSVM-tested), Cancun `JauneEvmMount.SkewBlockCfg` (`Py-EVM`-tested), `Aul4` atomic syscalls + hoisted 2-stage `Sv39×Sv39x4` TLBs, 256-bucket `ClockWheel`, and ZNS codeword crash classification. | Fixed 3–4 program hardcoded CFG registries; unproved continuation-slab glue; non-atomic two-phase `replyRecv` error paths. |

---

## License

*Aurora* is free software released under the **GNU Affero General Public License v3.0 (`GNU AGPL-3.0`)** — see [`LICENSE`](LICENSE) or <https://www.gnu.org/licenses/agpl-3.0.html>.
