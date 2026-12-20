# Aurora — Normative System Architecture

*Aurora* (named after "Ship" in Kim Stanley Robinson's *Aurora*) is a sovereign proof, programming, and operating system developed in Lean `v4.37.1` under `GNU AGPL-3.0`. Humans author specifications, capability decompositions, and proof architectures directly in Aurora; automated tactics, supercompilers, and model workers emit replayable certificates (`ConvDag`, `DerivDag`, `FoldAcc`, `BidirectionalRatchetCert`) checked in linear/polynomial time by a tiny constructive kernel (`aurorac-micro` / `ZkAurora`).

This document is the single normative architectural reference for the repository. Where earlier exploratory notes in [`archaeology/01..17`](archaeology/) diverge from this file or [`archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md`](archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md), **this document and [`archaeology/18`](archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md) govern**.

---

## 1. The Four-Mode Polarized Adjoint & Staged Core: `(L_SkewRig ⇄ K_μ~μ) < M_s < G`

Aurora collapses the traditional chasm between proof assistants, optimizing compilers, hardware/ISA lifters, zkVM circuit DSLs, and capability microkernels into **one multi-sorted, bunched, polarized adjoint core**:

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

### 1.1 Why One Multi-Sorted Core Eliminates the Five Guild Blindspots

1. **Heterogeneous Multi-Algebra Cospans vs. Single-Ring Monoculture (`bridgeCut`)**:
   Instead of forcing bitwise hashes, 64-bit machine words, binary towers, prime-field dot products, and capability pointers into one homogeneous ring (or paying $10^6$–$10^7$ gates of verifier-in-circuit recursion at every boundary), `Aurora.Core.Syntax.Ty` is **intrinsically multi-sorted**:
   - `.word (w : Nat)` backed by native `BitVec w` (`bv_decide` / `omega`, zero bit-unpacking loops);
   - `.bool` (`Bool`), `.unit` (`Unit`), `.addr` (`BitVec 64`), `.cap` (`CapHandle`);
   - `.alg (r : Sig.Regime)` backed by `Sig.Carrier r` with a lawful `CommRingModel` instance (`GF(2^64)`, `GF(2^192)`, KoalaBear/Goldilocks/$\mathbb{F}_{p_{61}}$, $\mathbb{F}_{p_{136}}$);
   - `bridgeCut`: hands a shared `{0, 1}^w` bit/small-limb boundary vector across algebraic regimes (`bridgeCut_shared_bits_sound`) via verified bit-injection / `MappedSumcheck` (`BitZ` $b \mapsto (1 - b)\cdot 1 + b \cdot g$) and Frigo–Shelat dual-basis projections—**zero** inner Merkle trees and **zero** rewinding.
2. **Stage-2 Futamura Lifting vs. Dynamic Fetch-Decode Tax (`Aurora.Meta.Stage`)**:
   Machine lifters (`Sail` RV64GC/V/H, `Svm` sBPF, `Jaune` EVM, `SydTv` binary translation validation) interpret authoritative 1-table instruction semantics inside `M_s` over statically known code pages and hoisted two-stage page walks (`Aul4.hoisted_twostage_tlb_sound`), residualizing straight into closure-free `L ⇄ K` normal forms (`stage_sound` proved once).
3. **Computational Polarity (`L^+ ⇄ K^-` System D Shifts)**:
   Plonkish/AIR witness allocation and GKR/sumcheck demand pullbacks are dual polarities of the **same** typed term:
   - $\downarrow^+ A$ (`shiftCommit`): materializes and commits a wire/cell in phase $p$, resetting algebraic degree to `1`;
   - $\uparrow^- B$ (`shiftPullback` / `pullCoterm`): pulls a verifier evaluation coterm $\alpha \mapsto W^\top \alpha$ or affine linear combination backwards virtually for **`0` committed cells** while tracking exact degree growth and round-by-round (`RBR`) soundness error;
   - $\downarrow_{\text{need}} A$ (`letVal`): `gs`-monoidal call-by-need DAG sharing (`letVal_commute_disjoint`);
   - $A^+ \setminus_\alpha B^-(\hat{\alpha})$ (`coCut` / `parkCut` / `fillCut`): asynchronous multi-party subtractive half-cuts (`PendingCut`).
4. **Bunched `(Φ ; Δ)` Capability Framing + `Codeword-IS-Storage` (`Aurora.Core.BunchedUmem`)**:
   3-index relational context splitting (`SplitView`, `SplitCtx`) separates ambient persistent `Sensory` views $\Phi$ (`pcmCore`, `hasExcl = false`) from touched linear footprints $\Delta$ (`0` global RAM sort over untouched $\Phi$). Read-only `Sensory` pages are stored directly as pre-butterfly LCH/Reed-Solomon row codewords so storage roots, DA roots, and Stage-0 PCS roots coincide by construction.
5. **Two-Stratum Axiom & Anti-Vacuity Hygiene (`Aurora.LintMain` / `aurora-lint`)**:
   - **Executable Stratum (`Type`-valued defs & extractors)**: enforces `!Lean.isNoncomputable`, `0 sorryAx`, `0` custom axioms, and `0` compiler-trust hooks (`Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.trustCompiler`) across all `L`, `K`, and `M_s` executable code, extractors, and decision procedures.
   - **Soundness Stratum (`Prop` theorems & `AuroraSoundness`)**: permits `Aurora.Gate.allowedPropAxiomNames` (`{propext, Classical.choice, Quot.sound}`), rejects `Aurora.Gate.rejectedTrustAxiomNames`, verifies closed inhabitedness witnesses for all assumed `Prop` premises, and rejects tautological/unused-binder theorems across the entire compiled environment.

### 1.2 The Six-Point Non-Associative `FIPGrade` `SkewRig` & Judgment Invariants

`Aurora.Core.ModesAndGrades` equips variable and memory usage with the 6-point non-associative `SkewRig` $\{0, 1, \omega, !, \mathsf{uniq}, \bot\}$:
- **`closure_lock`**: $(\omega \cdot \mathsf{uniq}) \cdot \omega = \bot$ while $\omega \cdot (\mathsf{uniq} \cdot \omega) = \omega$, statically rejecting reusable closures that capture unique in-place buffers while allowing shared closures to consume unique arguments per call.
- **Judgment-Enforced `(fip, phase, sec)`**: Every `L ⇄ K` typing derivation tracks usage `fip : FIPGrade` (forbidding `.zero` in runtime evaluation), Fiat-Shamir `phase : Nat` (preventing Phase-2 squeezes from commuting ahead of Phase-1 commitments), and `sec : SecrecyLabel` (`secrecy_noninterference_pub`).
- **Three Folds Over One Normal Form**:
  1. `evalSem`: total operational transition `StepOutcome × StepObs` (with syntactically computed `isDoitSafe` / `specCapSafe`, active-arm `gammaMux`, duplicate-free snapshot `parCommit`, and byte-width-accurate `memLoad`);
  2. `costDynamicWcet`: worst-case execution budget (`gammaMux = max`);
  3. `costStaticCircuit`: committed witness cells, algebraic degree, and lookup ports (`gammaMux = sum`).

---

## 2. Crypto-Agile Multi-Family Proof Spine (`AssumptionCone` × `ExtractorRegime`)

Aurora offers a **crypto-agile, four-family proof and commitment architecture** (`Aurora.Proof.FoldCore.PcsBackendFamily`, `AssumptionCone`, `ExtractorRegime`, `routeProofBackend`) where transparent hash-based BCS, multiple varieties of rank-scaled lattice folding/commitments, VOLE-in-the-head, and direct clear-witness checking are all **first-class citizens** tagged with explicit cryptographic assumptions and extractor regimes:

1. **`.clearWitness` (`SlbcCheckC`)**:
   Direct exact-witness checking for small `.pub` claims (`0` cryptographic assumptions, `0` soundness error); statically forbidden for `.hid` secrets (`routeProofBackend_hid_never_clear`).
2. **`.voleInTheHead`**:
   Linear-in-wires symmetric VOLE-in-the-head (`~4–14 KB` floor) for small `< 10^4`-wire `.hid` capability, policy, and descriptor mini-books.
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

1. **Ground-Zero Open `FoldAcc` + Small-Space Streaming Sumcheck (`2025/611`)**:
   Every computation natively produces an open linear evaluation/commitment accumulator `FoldAcc` (supporting forward-in-L2 layer folding, `<P | B | Q>` asynchronous `CoReceipt` cut-folding via `foldCutCoReceipt_common_cut_sound`, and `GigacircuitSparseRam` open cospan cancellation via `sparseRam_chain_telescope` / `mergeSparseRamSlots_deltaSum_additive`).
2. **Read-Once Scheduled `MBP` + Width-3 Jagged Placement + `TensorLayout ↪ MBP` (`Aurora.Proof.{MBP, JaggedLayout}`)**:
   Replaces giant wiring matrices with $O(|L|\cdot w^2)$ Read-Once Scheduled Matrix Branching Programs (`prefixLtMbp`, `powerOfTwoShiftMbp`, `xorDisplaceMbp`, `bitSwapTransposeMbp`), width-3 `jaggedIntervalMbp` + deterministic disjoint planner `planJaggedSegments_pairwise_disjoint`, and $\mathbb{F}_2$ Gauss-Jordan zero-bank-conflict `TensorLayout ↪ MBP`.
3. **Straight-Line Reductions & Boundary Hiding (`Aurora.Proof.{PresSquares, FoldCore}`)**:
   - **State-Restoration `RbrGhost` Counting**: constructive additive counting over `RbrGhost` (`rbr_round_state_restoration_bound`, `rbr_state_restoration_union_bound`, `rbr_state_restoration_doomed_init_round0`);
   - **Vectorized Port `Twist` + `Hotwire` (`2026/3226`) + Word-Direct `PointerLinkCo`**: char-agnostic mirror one-hot check (`hotwire_mirror_bit_zero_iff_chunk_sum_one`), `0` GKR, `0` divisions;
   - **Slot-First `BitZ` v4 (`MappedSumcheck`)**: exact bit/sign-flip channel $g^b = (1-b) + b\cdot g$ (`mapped_flip_channel_exact`, `mapped_flip_bound_exact`, `mapped_rbrGhost_scale`) + Gruen $g_1$-omission (`gruen_omit_g1_reconstruct_exact`) + Dao–Thaler SVO (`daoThaler_svo_bucket_accum_eq`);
   - **`SealC` + `OpeningShipped` + Frigo–Shelat Hilbert-90**: 2-equation blinded product (`sealC_blinded_product_iff`), involutive codeword fiber bijection (`maskedOpening_fiber_bijective`, `maskCodeword_char2_involutive`), and $M$-term squared-challenge char-2 1-square batch collapse (`frigo_shelat_batched_hilbert90_one_square`, instantiated on `GF2Ext3`).
4. **Mode-Indexed Choreographic EPP (`Aurora.Choreo.Core`) & 3-Reading Verifying Rewriter (`Aurora.Rewrite.Cert`)**:
   - Zero-cast `PlainPoly` / `OraclePoly` choreographies with unconditional EPP (`epp_runEndpoints_eq_jointRun`), definitional oracle erasure (`eval_erase_eq`), countdown `repeatDown_succ_eq`, `VEIL` affine-pad homomorphism (`veil_verifierOp_hom_sound`), pad-reuse secret-difference recovery (`reused_pad_recovers_secret_diff`), and constructive `RBRSoundnessTree` pigeonhole bound (`rbrTree_accept_count_le`);
   - `Type`-valued `RewriteCert` separating **[R1]** semantics + `pushWit`/`pullWit`, **[R2]** exact `rbrDelta : RatBound` on $\downarrow^+ \leftrightarrow \uparrow^-$ cut slides, and **[R3]** 3-tier $F_{\text{clear}} / C_{\text{theory}} / C_{\text{impl}}$ `CostVector3` with cone-propagated dominance (`coneDominance_sound`), `eq`-factor hoisting, `Aff_M` folding, sponge coalescing, and `turchin`-style `LoopRelationCert` (`symRun_subst`, `turchin_loopRelation_sound`).

### 2.2 External Verified Reuse (`0 sorry`, `AGPL-3.0`-Compatible)

- **Lean 4**: `Verified-zkEVM/CompPoly` (`Apache-2.0`, `0` Mathlib runtime `NTTFast.Packed` / `Mont64x4` / `BF128Ghash`), `Verified-zkEVM/ArkLib` (`[CWYZ26]` `AffineCombiner`, `[DKT26]` `johnson_lineMCA_probability`, `ZeroCheckGruen`), `a16z/binary-jolt` (`BinaryJoltQed` Sail RV64IM refinement & `OneHotMirror`), `Blake3.lean` & `hash-specs`.
- **Verified Native ASM/C Behind Semantic `⟦τ⟧` FFI**: `awslabs/s2n-bignum` (`Apache-2.0`/`MIT-0` HOL Light verified x86-64/ARM64 `.o` bytes checked via ELF semantics), `formosa-libjade` (`CC0`/`Apache-2.0` Jasmin/EasyCrypt `Spectre-sct` ML-KEM/ML-DSA/Keccak4x), `fiat-crypto` (`p61`, $2^{176}-233$), and in-house `GF(2^{64/192/320})` tower + SPIR-V `duplex_round.comp` equivalences.

---

## 3. Search-Free `ConvDag`, Schematic `DerivDag`, & `JudgeSpec` (`Aurora.Core.JudgeSpec`)

- **`CamHandle`-Indexed `ConvDag`**: Arena-memoized conversion certificates (`ABTAndCAM` with `maxLooseBVar` saturated at `65535` and payload-mixed `hash36`) check $\beta\delta\iota\zeta$-conversion in $O(|C|)$ DAG nodes with strictly decremented fuel (`budget - 1`), preventing exponential tree re-traversal.
- **Schematic `RuleSchema` & `DerivDag`**: Inference rules are finite first-order schemas with explicit pattern metavariables (`Pattern`, `matchPattern`, `applySubst`) rather than opaque host closures or infinite ground tables—making `checkDerivDag` a pure finite checker compilable straight into `L` (`ZkAurora`).
- **Complete `JudgeSpec` & `LobCost`**: Every registered judge bundles `mono`, `trust` (`ExecModel` monotonicity), `bindsClaim`, `inhabited_good`, and `planted_bad`, plus `lob_cost_necessary` preventing reflective Löb cycles from laundering unbudgeted trust.

---

## 4. The Five-Primitive Semantic OS, `Aul4`, & Decentralized Multiplayer Projections (`Aurora.OS.Kernel`)

### 4.1 Five Orthogonal Capability & Real-Time Primitives

1. **16-ary Fixed-Guard `CapNode` vs. Zero-Authority `DataLeaf` (`resolveCap`)**:
   Suffix-routing capability resolution in bounded hops (`maxHops`), enforcing `interfaceVk`, `wcet ≤ donatedSc.headRefill`, and `membrane` across `CellEndpoint | RemoteMount | SoonMount | MountStub`.
2. **`SpaceBank` CDT (`BankTable`, `revokeBank`)**:
   Cross-bank capabilities install a local `MountStub(childBankId, subroot)`; `revokeBank` flips one `BankTable` entry in $O(1)$ without charging host quota, while content-addressed `roSensory` pages remain immutable.
3. **Sporadic `seL4-RT` `SchedCtx` (`(budgetB, periodT, maxRefills)`) + Upstream Boost**:
    enforces deterministic real-time isolation and propagates caller scheduling bands upstream across `SoonSlot` dependencies.
4. **Caller-Owned Generational `SoonSlot(slotIdx, gen)` & `pcmCore`-Graded Delimited `Resumption`s**:
   Requires pre-reserved `continuationBudget`. Capturing a delimited continuation splits state into shared `P_released` (restoring actor `Inv` immediately) and **bank-confined `P_held`**:
   - `hasExcl P_held = false` (`pcmCore`) $\implies$ multi-shot `!Resumption` (branching solver search);
   - `hasExcl P_held = true` $\implies$ linear `1`-shot `Resumption`, eliminated **exactly once** via `resumeSlot ⊕ abortClockWheel`, with linear continuation migration (`migrateResumption : Resp_old ⊸ Resp_new`) across live upgrades.
5. **`BeltLatch` + Unspoofable `RatchetGate`**:
   - `BeltLatch` tracks `(lairId, seq, head)` with 2-header self-proving equivocation detection (`detectEquivocation_never_slashes_honest`) and signed `DeltaVec` conservation.
   - **`UpgradeBundle` defines its transition system as `evalSem bundle.term`**: measuring cost and proving simulation over the **exact same typed `L ⇄ K` term** makes empty-bundle cost spoofing structurally impossible (`spoofed_measure_impossible`, `bidirectional_ratchet_sandwiches_traces`, `FloorLiveCert`, `ratchet_trace_preserves_floor_and_exit`).

### 4.2 Decentralized Multiplayer Scene & Proof Projections

Aurora's user-facing environment acts as a **decentralized, capability-partitioned multiplayer workspace** over the same `GIDesc`-typed capability graph and `Grove` commutative/semi-commutative media objects:
- **Multiple Live Projections Over One Typed State**: `λ_Widget` push lenses render 3D spatial viewports, proof goal/cut DAGs, timeline tracks, and node graphs simultaneously over `Sensory` snapshots without copying underlying codeword pages.
- **Unified Operator Discipline**: UI gestures, keyboard actions, and automated/LLM scripts invoke the exact same typed operators (`law` invariant-enforcing transitions, stranger-pays `rule` crank steps, and state-only `want` convergence goals), emitting replayable derivations and `CoReceipt` turns.

---

## 5. Canonical Lean `v4.37.1` Module Map

| Module | Role & Key Mechanized Guarantees |
|---|---|
| [`Aurora/Prelude/Basic.lean`](Aurora/Prelude/Basic.lean) | Canonical zero-Mathlib `CommRingModel`, `ExactRat`, 24-round FIPS-202 `keccakF1600`, `Hash256` / 384-bit QROM `Digest384` Merkle binding, `StepObs`, and `MonotoneRecordedProjection` |
| [`Aurora/Gate/NoScar.lean`](Aurora/Gate/NoScar.lean) | Declarative two-stratum axiom policy (`Aurora.Gate.allowedPropAxiomNames`, `Aurora.Gate.rejectedTrustAxiomNames`) enforced whole-environment by [`Aurora/LintMain.lean`](Aurora/LintMain.lean) (`aurora-lint`) with `grind` intact |
| [`Aurora/Core/ModesAndGrades.lean`](Aurora/Core/ModesAndGrades.lean) | 6-point non-associative `FIPGrade` `SkewRig` (`closure_lock`), strict `UsageGrade ↷ FIPGrade` module, `(L ⇄ K) < M_s < G`, `ghost_no_downward_flow` |
| [`Aurora/Core/GIDesc.lean`](Aurora/Core/GIDesc.lean) | Graded Indexed Descriptions & `Orn₀` zero-cost runtime-word erasure |
| [`Aurora/Core/ABTAndCAM.lean`](Aurora/Core/ABTAndCAM.lean) | Second-order `ABT(KernelOp)`, sticky-`65535` `CamSummary64v2` (`+1`-shifted `freeDepth16`/`hasHid`/`hash40`), 24-tag `HomoiconicArena`, 384-bit Merkle arena digest, `sealSym` phase invariance |
| [`Aurora/Core/BunchedUmem.lean`](Aurora/Core/BunchedUmem.lean) | Guard-prefix LCP-PATRICIA 16-ary `UmemView`, 3-index `SplitView`, `pcmCore`, `GenLeaseSlot`, $O(|S|)$ support splitting |
| [`Aurora/Core/Syntax.lean`](Aurora/Core/Syntax.lean) | Multi-sorted `(Φ ; Δ)` `L ⇄ K` normal form (`BitVec w`, lawful `AlgRegime`, `System D` stoup focusing & 2-sorted substitution, `∂CBPV`, `checkHomoiconicArena_sound`, straight-line `bridgeCut`, `evalSem`/WCET/circuit folds) |
| Planned modal stack machine | Classical S4 polarized sequent calculus `L^2_pol` (`(+, -, □)`), modal restriction, `ABT` lowering, and zero-GC Heap-and-Stack machine (`Eval_□` $O(1)$ stack truncation) |
| [`Aurora/Core/Polygraph.lean`](Aurora/Core/Polygraph.lean) | Proof-relevant `Type`-valued `Rewrite3` & `SuperOpt4` (`Orn₀` zero-word erasure), dependent Finster–Mimram `CaTT` telescopic typing, and multi-port bi-contextual Guiraud $\mathcal{O}(X,Y,M)$ functor |
| [`Aurora/Meta/Stage.lean`](Aurora/Meta/Stage.lean) | Mode-`M_s` LNL NbE + `Aff_M(Cell)` / `QuadAffForm` virtualizer, `DeLaMBox`, & ANF let-insertion monad (`stage_sound` proved once, `0` gates for linear ops) |
| [`Aurora/Core/JudgeSpec.lean`](Aurora/Core/JudgeSpec.lean) | $O(|C|)$ `Array` `ConvTape` (`.sweepCong`, `.normEval`, `.normPolyEq`), `CamHandle`-indexed `ArenaDerivTape`, complete `JudgeSpec` & `LobCost` sharpness |
| [`Aurora/MicroKernel/AuroracMicro.lean`](Aurora/MicroKernel/AuroracMicro.lean) | Canonical `AURM` binary wire verifier (`verifyAurmBundle_sound`, `< 150 KiB` `SpaceBank` ceiling) paired bit-for-bit with zero-GC C99 [`c99/aurorac_micro.c`](c99/aurorac_micro.c) |
| [`Aurora/Proof/MBP.lean`](Aurora/Proof/MBP.lean) | Read-Once Scheduled `MBP` ($O(|L|\cdot w^2)$ `evalMleFast2_eq_mle2`, `prefixLtMbp`, `powerOfTwoShiftMbp`, `xorDisplaceMbp`, `bitSwapTransposeMbp`) |
| [`Aurora/Proof/PresSquares.lean`](Aurora/Proof/PresSquares.lean) | Recorded-read `trace_sound_exact`, prefix-causal `Recv`/`RbrGhost`, `ℙres` `reindex_sound`, `hvzk_comp_defect_add` |
| [`Aurora/Proof/JaggedLayout.lean`](Aurora/Proof/JaggedLayout.lean) | Width-3 `jaggedIntervalMbp`, `planJaggedSegments_pairwise_disjoint`, $\mathbb{F}_2$ Gauss-Jordan `TensorLayout ↪ MBP` |
| [`Aurora/Proof/FoldCore.lean`](Aurora/Proof/FoldCore.lean) | Straight-line `RbrGhost` state-restoration counting, Gruen $g_1$-omission, Dao–Thaler SVO, `BitZ` `MappedSumcheck` + fiber scaling, Frigo–Shelat $M$-term Hilbert-90 1-square collapse (`GF2Ext3`), `[CWYZ26]` multi-phase & mutual-agreement folding, `SealC` 2-eq check, `OpeningShipped` involutive fiber bijection, `Hotwire` mirror check, `<P \| B \| Q>` cut-folding, open RAM cospans, and crypto-agile 4-family `routeProofBackend` dispatch (Clear / VOLE / Hash-BCS / Lattice `Akita`+`Whiteout`+`co-Lattice`) |
| [`Aurora/Choreo/Core.lean`](Aurora/Choreo/Core.lean) | Mode-indexed `PlainPoly`/`OraclePoly` choreographies, `RatBound`, `PrefixOf`, unconditional EPP (`epp_runEndpoints_eq_jointRun`), definitional oracle erasure (`eval_erase_eq`), countdown `repeatDown_succ_eq`, `VEIL` affine-pad homomorphism + `reused_pad_recovers_secret_diff`, constructive `RBRSoundnessTree` pigeonhole bound, and `pullWit_choreo_bind` |
| [`Aurora/Rewrite/Cert.lean`](Aurora/Rewrite/Cert.lean) | `Type`-valued 3-reading `RewriteCert` (`[R1]` semantics + `pushWit`/`pullWit`, `[R2]` exact `rbrDelta : RatBound` cut-slides, `[R3]` 3-tier $F_{\text{clear}}/C_{\text{theory}}/C_{\text{impl}}$ `CostVector3` + cone dominance), vertical/horizontal composition, `eq`-factor hoisting, `Aff_M` folding, sponge coalescing, and `turchin` `LoopRelationCert` / `symRun_subst` |
| [`Aurora/Lift/MachineTable.lean`](Aurora/Lift/MachineTable.lean) | One `Table M Sig`, four shared readings: Stage-2 `residualize_sound` + `aul4_hoisted_tlb_region_weld`, `AuroraIslaris` `wpStep_bunched_frame`, `SydTv` `stepTerm_subst_commutes` & `table_sydtv_refines_all_n`, `StepObs` CT noninterference, and RV64-H 8-write trap-entry pilot welded onto `Aurora.Core.Syntax.Term` |
| [`Aurora/Link/SemanticType.lean`](Aurora/Link/SemanticType.lean) | Relational bunched target-code semantic typing `InhabitsSemFn` (`sem_link_seq`, `fundamental_compiler_bridge`, `sydtv_cert_inhabits_semFn`, `aul4_trap_stub_inhabits_semFn`), constructive Mode-`K` `BiCTree` refinement (`linkBiCTree_congr`, `robust_confine_backtranslate`), polytime TRNG `KnoxIPR`, and reset-delimited `KnoxDualIPR` with an arbitrary-wire emulator and a retrieve-only PIN circuit |
| [`Aurora/OS/Kernel.lean`](Aurora/OS/Kernel.lean) | 5-primitive Semantic OS (`CapNode` suffix walk, `SpaceBank` $O(1)$ `revokeBank`, sporadic `SchedCtx`, `SoonSlot` `pcmCore` delimited `Resumption`s & migration lens, `BeltLatch`, epoch revocation, and a Pareto certificate for an `evalSem`-bound upgrade) |
| [`Aurora/Hardware/TimelineSilicon.lean`](Aurora/Hardware/TimelineSilicon.lean) | Event-bounded signal stability, active-hue transitions, color revocation, DMA cancellation and 8×8 brick recombination for integer and carryless products |
| [`Aurora/OS/SoonvarAndMembrane.lean`](Aurora/OS/SoonvarAndMembrane.lean) | Generational leases, refunds, rotation chains and sorted public nullifier merging |
| [`Aurora/OS/BlenderGrove.lean`](Aurora/OS/BlenderGrove.lean) | Shared operator gate for humans and agents, quiescent widget behavior and convergence after grant revocation |
| [`Aurora/Protocol/CustodyAndDreggFi.lean`](Aurora/Protocol/CustodyAndDreggFi.lean) | Masked MAC residuals, pre-opening view coupling, conditional signature counts for positive survival, unit-difference interpolation and settlement accounting |
| [`Aul4/KernelSpec.lean`](Aul4/KernelSpec.lean) | `Orn₀` TCB erasure, 15-read `Sv39×Sv39x4` nested walk, `hoisted_twostage_tlb_sound`, dirty-bit and canonical-address faults, direct TLB equivalence and a self-modifying PTE counterexample |
| [`Aurora/AuditMain.lean`](Aurora/AuditMain.lean) | Executable verification harness (`aurora-audit`) exercising every core theorem and all 3 vertical system welds |
