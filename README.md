# Aurora — Sovereign Proof, Programming, and Operating System

*Aurora* (named after "Ship" in Kim Stanley Robinson's *Aurora*) is a sovereign proof, programming, and operating system developed in Lean `v4.37.1` under **`GNU AGPL-3.0`** ([`LICENSE`](LICENSE)). Its normative system architecture is specified in [`ARCHITECTURE.md`](ARCHITECTURE.md), its stage-gated engineering and verification graph is tracked in [`WORKDAG.toml`](WORKDAG.toml), and its `.olean`-checked Skew–Mosaic monograph lives in [`docs/papers/aurora-skew-mosaic/`](docs/papers/aurora-skew-mosaic/README.md).

---

## 1. Two Lean `v4.37.1` Strata & Verification Gates

Aurora splits its codebase into two separately built Lean `v4.37.1` projects so that executable compilers, verifiers, market engines, and microkernel transitions carry zero Mathlib runtime footprint while continuous, coding-theoretic, and measure-theoretic reductions rest directly on Mathlib:

| Stratum | Lake Root | Scale | Axiom & Constructivity Policy | Primary Gate |
|---|---|---|---|---|
| **Executable & Operational Stratum** | [`Aurora.lean`](Aurora.lean), [`Aul4.lean`](Aul4.lean) ([`lakefile.lean`](lakefile.lean)) | `1,008` modules · `22,432` theorems · `25,920` `Type` definitions (`171,153` total declarations) | Zero Mathlib; zero `sorryAx`, custom `axiom`, `Lean.ofReduceBool`, `Lean.ofReduceNat`, or `Lean.trustCompiler`; zero `Classical.choice` in manifest executable verifier roots; every `@[csimp]` equality pinned in [`Checks.lean`](Aurora/LintMain/Checks.lean); multi-premise theorems checked for closed inhabitedness witnesses ([`NoScar.lean`](Aurora/Gate/NoScar.lean)). | `.lake/build/bin/aurora-lint` |
| **Ghost Soundness Stratum (`G`)** | [`soundness/AuroraSoundness.lean`](soundness/AuroraSoundness.lean) ([`soundness/lakefile.lean`](soundness/lakefile.lean)) | `19` modules (`AuroraSoundness` + `soundness-check`) | Built on `mathlib4 @ v4.37.1`; standard logical axioms `{propext, Classical.choice, Quot.sound}` only; grounds Reed–Solomon / `[CWYZ26]` / 2-table WHIR mutual correlated agreement, Carlyle–Paz Hankel width-3 jagged sufficiency & two-phase linear layouts, ZODA bounded-distance error recovery, Farkas / Carathéodory market duality, budgeted `OracleHandler` framing & multi-projection OTP HVZK in bunched Lilac/Eris logic, and compressed-oracle QROM extraction. | `cd soundness && .lake/build/bin/soundness-check` |

### Executables & Verification Suite

```sh
# 1. Build default libraries and audit/lint gates (Aurora, Aul4, aurora-audit, aurora-lint)
lake build

# 2. Whole-environment axiom, @[csimp] allowlist, choice-freedom, and premise-coverage gate
.lake/build/bin/aurora-lint

# 3. Deterministic executable regression and refusal checks
.lake/build/bin/aurora-audit

# 4. Constrained inductive-relation property-based testing + planted false-conjecture refutation
lake build aurora-pbt && .lake/build/bin/aurora-pbt --samples 1000

# 5. Lean <-> C99 differential equivalence & mutant-killing harness (aurorac-micro + aul4_os_fastpath)
python3 tools/diffo_harness.py

# 6. Salted 2-table 384-bit WHIR dynamic circuit prover, byte verifier, and reflective EqSat upgrade demo
lake build aurora-prove aurora-verify aurora-reflective-upgrade aurora-carry-bench aurora-bench
.lake/build/bin/aurora-prove --all-workloads --out-dir build/workloads
.lake/build/bin/aurora-reflective-upgrade build/upgrade.aprf

# Issue on the ordered ledger and collect on the indexed ledger
python3 tools/test_fifo_receipt.py

# 7. Dealerless 3-party RSS preprocessing, ZLSTK001 wire round-trip, & 48-order zero-leak Walrasian clearing
lake build aurora-flow-clear && .lake/build/bin/aurora-flow-clear

# 8. Verify all 39 compiled .olean theorem/definition quotes in the Skew-Mosaic monograph (0 drift)
lake build aurora-paper-verify && .lake/build/bin/aurora-paper-verify

# 9. Mathlib ghost soundness stratum build & axiom audit
cd soundness && lake build AuroraSoundness soundness-check && .lake/build/bin/soundness-check
```

Additional CLI drivers in [`lakefile.lean`](lakefile.lean): `aurora-compile` ([`docs/COMPILE_STATEMENTS.md`](docs/COMPILE_STATEMENTS.md)), `aurorac-emit-golden` (emits verified C99/sBPF verifier sources; [`docs/CHAIN_PACKAGES.md`](docs/CHAIN_PACKAGES.md)), `auroradoc-extract` (single-pass `.olean` JSON environment extractor), and `aurora-grove` ([`docs/GROVE.md`](docs/GROVE.md)).

---

## 2. What Compiles, Runs, and Is Machine-Checked Today

Every row below names compiled Lean `v4.37.1` modules on `main`, what their theorems establish, and the exact boundary of what remains outside each theorem.

### I. Out-of-Phase Skew Implementations & Representation-Changing Live Evolution

- **`Type`-Valued Skew Towers & Partial Stitching** — [`Aurora/Meta/SkewTower/{Base,Compose,Liveness}.lean`](Aurora/Meta/SkewTower/Base.lean):
  Models transition systems as `Type`-valued computation categories (`CompCat`) where `Hom : State → State → Type` carries constructive execution/effect receipts and hom equality lives in `Prop`. `SkewImpl A C` separates `RealizationPoint` from `ObservationPoint` across spans `A ← B → C`, stacks out-of-phase tiers via the comma-cospan `(B₁ × B₂) ↓ Δ_M` (`composeViaCospan`) using Niefield companion/conjoint cell isomorphisms (`CellEqIso`), exports executed schedules and batch progress counts, and stitches partial fast implementations (`I_fast`, lacking global realizability) onto complete baseline machines (`I_base`) via `stitchPartialSkewImpl` and `stitchSkewExact` with zero rollback and additive meter conservation.
- **Keeping a payout across an upgrade.** The [FIFO receipt walkthrough](docs/compact-tree.md#redeeming-a-fifo-receipt-after-migration) uses the compact tree receiver to check an entitlement issued before migration. The [claim checker](Aurora/Protocol/Custody/FifoClaimReceipt.lean) then checks the holder and the current spent set. The example exercises a partial refund, a full refund, and a second claim after another holder collects.
- **Representation-Changing `SkewParetoRatchet` & In-Flight Holder Exit** — [`Aurora/OS/Evolution/SkewRatchet.lean`](Aurora/OS/Evolution/SkewRatchet.lean), [`LiveSlot.lean`](Aurora/OS/Evolution/LiveSlot.lean):
  Upgrades concrete implementations across distinct state representations (`C_old` $\leadsto$ `C_new`, e.g., boxed cells $\leadsto$ packed SoA words) anchored to a shared abstract floor `A`. `EveryHolderExit` (`everyHolderExit`) proves that `executeLiveExit` departs directly from each holder's in-flight migrated concrete state with the holder's own concrete witness while leaving every off-holder pocket unchanged (`SelectivePocketFlush.offHolder_eq`); `parallelStackCommutes` (14 object, morphism, leg, and crossing-point bijections) and reified 4-term bytecode headers (`ReifiedSkewCodeHeader`) enforce syntactic `wcetSteps` bounds on migration and witness realization while keeping `A` erased at runtime.
- **Binary-Word Reflective `EqSat` $\to$ `AURM` $\to$ `ZkBook` $\to$ `SkewParetoRatchet` Pipeline** — [`Aurora/OS/Evolution/ReflectiveEqSatRatchet.lean`](Aurora/OS/Evolution/ReflectiveEqSatRatchet.lean), [`ReflectiveUpgradeMain.lean`](Aurora/ReflectiveUpgradeMain.lean):
  Reflects endpoint costs and WCET budgets as 64-bit `Prim64` binary words (zero unary Peano numerals), compiling memoized e-graph equality-saturation extraction (`334 B` `AURM` certificate) + `PinnedUpgradePolicy` (`.kernelOnly` trust) into a `9,122`-wire / `11,940`-row `ProvableCircuit GF192Word` proved end-to-end with a 256-query 384-bit WHIR `.aprf` proof in `~19 s` at `97.8 MiB` peak RSS (`reflectiveEqSatUpgrade_sound_preserves_pocket_exit`). *Boundary:* `reflectiveEqSatUpgrade_complete` takes runtime-checked optimizer/layout/clear-assignment evidence as explicit hypotheses rather than reducing the full 9,122-wire witness inside Lean's kernel.

### II. Polarized Adjoint Core, Canonical `ArenaIntern`, Memoized `AURM` Replay, & Hosted `aurora%`

- **Homoiconic Arena, Canonical `ArenaIntern`, `SkewRig` Grades, & Bidirectional Typing** — [`ABTAndCAM.lean`](Aurora/Core/ABTAndCAM.lean), [`JudgeSpec/ArenaIntern.lean`](Aurora/Core/JudgeSpec/ArenaIntern.lean), [`ModesAndGrades.lean`](Aurora/Core/ModesAndGrades.lean), [`DependentTyping/Checker.lean`](Aurora/Core/DependentTyping/Checker.lean), [`Syntax.lean`](Aurora/Core/Syntax.lean):
  24-tag `AuroraOp` arena extending the 15-op `KernelOp` language with `CamSummary64v2` exact node interning, canonical one-handle-per-raw-program embedding (`internSyntaxExpr?_identity`, `internSyntaxTerm?_identity`) and tagged `Levitation` round-trip decoding, 21/21 `iff` object-rule admissions ([`ObjectRules.lean`](Aurora/Core/JudgeSpec/ObjectRules.lean)), 6-point non-associative `FIPGrade` `SkewRig` (`closure_lock`, `ghost_no_downward_flow`), `ParRedABT.confluent`, single-inference `elimEq`, single-pass principal-demand `cut` typing, short-circuit grade-zero erasure (`ErasureGuard`), and fixed-point `thetaLoop` feedback degree accounting.
- **Order-Independent `ConvTape`, `AurmTypedBeta`, `FlatReadPlan`, C99 `aurorac-micro`, & `ZkBook`** — [`JudgeSpec/ConvTape.lean`](Aurora/Core/JudgeSpec/ConvTape.lean), [`AurmTypedBeta.lean`](Aurora/MicroKernel/AurmTypedBeta.lean), [`AuroracMicro.lean`](Aurora/MicroKernel/AuroracMicro.lean), [`c99/aurorac_micro.c`](c99/aurorac_micro.c), [`Lithium/ZkBook.lean`](Aurora/Lithium/ZkBook.lean):
  `NatIndex`-backed postorder subterm indexing + worklist congruence closure (`.sweepCong`), exact typed cut/arithmetic producer safety (`safeNode_exact`), compiled `FlatReadPlan` incremental replay across IPC edits, bottom-up `AurmGoal` / `AurmCertEmit` DAG evaluation, differential C99 parity (`389/389` corpus + `29/29` blinded mutants killed), and witness-private `ZkBook` upgrade installation (`zkBook_private_install`) under verifier-owned `PinnedUpgradePolicy`.
- **CSR Open-Hypergraph Optics, Uniform Pad Coupling, & `@[csimp]` Rewriting** — [`OpenHypergraph.lean`](Aurora/Core/OpenHypergraph.lean), [`PadCoupling.lean`](Aurora/Core/PadCoupling.lean), [`SlottedEGraph.lean`](Aurora/Rewrite/SlottedEGraph.lean), [`HypergraphFind.lean`](Aurora/Rewrite/HypergraphFind.lean), [`SupercompileDrive.lean`](Aurora/Rewrite/SupercompileDrive.lean), [`docs/SURFACE.md`](docs/SURFACE.md):
  Hosted `aurora%` elaborates phase-indexed programs to `Syntax.Term`; `GuiraudArrow.ofCospan` sums backward demand across shared fan-out wires; `OpticVerifier` partitions `.pub` inputs from `.hid` ports and OTP `shiftCommit` pads; `PadCoupling.evalSem_pad_uniform` proves that the triangular per-nonce OTP pad bijection induces identical tape-erased outcome distributions over uniform pad boxes; and `Aurora.Rewrite` provides proved `@[csimp]` fast paths for linear symbolic execution (`sexec_csimp`), slotted e-graph hashconsing, convex hypergraph DPO matching, and homeomorphic-embedding supercompilation.

### III. Multi-Backend Proof Spine: Salted 2-Table WHIR384, In-Circuit `KeccakGkr384` JoinSplits, Single-Opening Spartan Tree PCD, & Fast GGM VOLE-in-the-Head

- **Dynamic Circuit `.aprf` Prover, Salted Stage-0 ROM Composition, & Byte/C99/sBPF Verifiers** — [`CircuitDynamic.lean`](Aurora/Exec/CircuitDynamic.lean), [`CircuitWholeViewZk.lean`](Aurora/Exec/CircuitWholeViewZk.lean), [`CircuitStage0RomZk.lean`](Aurora/Exec/CircuitStage0RomZk.lean), [`CircuitStatementCodec.lean`](Aurora/Exec/CircuitStatementCodec.lean), [`CircuitRom.lean`](Aurora/Exec/CircuitRom.lean), [`WorkloadStatements.lean`](Aurora/Exec/WorkloadStatements.lean), [`EmitCircuit384.lean`](Aurora/Exec/EmitCircuit384.lean), [`AgaveWhir384.lean`](Aurora/Target/AgaveWhir384.lean):
  Proves and verifies dynamic rank-one circuits over `GF192Word` using salted 2-table `[f_wit, f_mask]` 384-bit Keccak-duplex WHIR commitments, owned-array LCH/Taylor/Steiner passes, Boolean-point `WhirSumcheck` scatter, and 4-array `Cubic` sumcheck half-folding. `CircuitStatementCodec.words_injective` and 12-frame `CircuitRom.absorb_frame_injective` establish canonical statement/transcript parsing; `blinded_whole_circuit_view` proves an involutive pad/coset bijection over opened views and composes with budgeted salted Stage-0 ROM `OracleComp` games in `CircuitStage0RomZk`; completeness in `WorkloadStatements` is proved universally across `w1`, `w2`, and arbitrary packed MXFP4 blocks in `w3`.
- **In-Circuit 24-Round `KeccakGkr384` & Authenticated Packed `Pool5` JoinSplits** — [`Exec/KeccakGkr384.lean`](Aurora/Exec/KeccakGkr384.lean), [`Exec/InCircuitJoinSplit/AuthenticatedPacked.lean`](Aurora/Exec/InCircuitJoinSplit/AuthenticatedPacked.lean):
  Factors all 24 rounds of `keccakF1600` into sparse binary round forms, cached round transposes, hoisted `lanePointTable` subfield evaluations, and a cubic sumcheck with injective binding frames (`lanePointSeed_binding`, `laneAlphaSeed_binding`). `InCircuitJoinSplit.AuthenticatedPacked` constrains every Keccak round, shared 64-bit amount bits, owners, spend tags, nullifiers, depth-16 quaternary `Pool5` paths, and output commitments under one shared 384-bit circuit commitment (eliminating external host note-opening trust on packed JoinSplits).
- **Single-Opening `VirtualSpartanMosaic`, `ArbitraryVkTreePcd`, `RecursiveJoinBook`, & $O(\log N)$ Carry `MBP`s** — [`MosaicHolography.lean`](Aurora/Proof/MosaicHolography.lean), [`TensorCarryKeyWeight.lean`](Aurora/Proof/TensorCarryKeyWeight.lean), [`SpartanSingleOpening.lean`](Aurora/Proof/SpartanSingleOpening.lean), [`ArbitraryVkTreePcd.lean`](Aurora/Proof/ArbitraryVkTreePcd.lean), [`TreePcdRomBridge.lean`](Aurora/Proof/TreePcdRomBridge.lean), [`RecursiveJoinBook.lean`](Aurora/Proof/RecursiveJoinBook.lean), [`WarpCodewordAcc.lean`](Aurora/Proof/WarpCodewordAcc.lean):
  `mosaic_subcube_lift_exact` places heterogeneous polynomials onto suffix-disjoint Boolean subcubes of one table `G` with zero adapter sumcheck rounds; `TensorCarryKeyWeight` contracts strided tensor/monomial $\times$ equality progressions in $O(k)$ carry layers (`45×–787×` at $k = 18$); `SpartanSingleOpening` folds `out.valueG :: portWords p` into **1** WHIR opening (`verifyLeafSingleOpening384_sound`), cutting 8- and 16-port leaf proofs from `43,456 / 81,536 B` to `5,640 B` (`-87.0% / -93.1%`); `ArbitraryVkTreePcd` and `TreePcdRomBridge` fold arbitrary registered keys across binary trees with tethered Stage-0 hiding, classical `q`-query ROM merge counting `(4\nu + 1)q / |\text{pool}|` (`fsTree_rom_merge_soundness`), a duplicate read-only subtree query-reuse counterexample on `decideRoot`, and `decideRootDistinct` enforcing $(2\nu + 1)\cdot|\text{events}|$ distinct pre-squeeze sponge inputs; `RecursiveJoinBook` (`KeccakShellWeld`) authenticates child-kind-tagged join compression under the circuit commitment; and `WarpCodewordAcc` folds cached RS codewords and decodes arbitrary-position WARP erasures.
- **Memoized GGM `VoleInTheHead` (`4,206×` Tree Materialization)** — [`Proof/VoleInTheHead.lean`](Aurora/Proof/VoleInTheHead.lean):
  Symmetric GGM puncturable-tree VOLE-in-the-head prover and verifier over `GF192Word` (`routedProve` / `routedVerify` at the 128-bit RBR tier `d = 6, reps = 26`) with six unconditional `@[csimp]` array-materialization rewrites (`memoShares_csimp`, `prove_csimp`, `verify_csimp`, `Keccak.expand_csimp`, `routedProve_csimp`, `routedVerify_csimp`), cutting depth-6 single-tree native proving from `8,497 ms` to `2.02 ms` (`4,206×`).
- **Same-Root Stage-0 ZODA State-Diff Custody & Mathlib `AuroraSoundness`** — [`ZodaStateDiffDa.lean`](Aurora/Proof/ZodaStateDiffDa.lean), [`Prob/OwlAgility/Emulation.lean`](Aurora/Prob/OwlAgility/Emulation.lean), [`soundness/AuroraSoundness.lean`](soundness/AuroraSoundness.lean):
  Projects canonical state-diff subcubes from the Stage-0 WHIR oracle with zero extra commitments and recovers exact state diffs and post-state `ESCAPE` paths under any $e \le t < (M - K)/2$ symbol errors with no clean subset named (`bounded_distance_reconstruction`). In `soundness/`, [`ExecWhirSoundness.lean`](soundness/AuroraSoundness/ExecWhirSoundness.lean) proves 2-table `[1, γ]` Stage-0 MCA (`2^-162` interactive first-stage bound at 256 queries), [`HankelAndLayoutMathlib.lean`](soundness/AuroraSoundness/HankelAndLayoutMathlib.lean) proves Carlyle–Paz sufficiency and tight width-3 `jaggedIntervalMbp` placement (`jaggedIntervalMbp_width_tight`), [`BunchedLilacEris.lean`](soundness/AuroraSoundness/BunchedLilacEris.lean) proves budgeted randomized `OracleHandler` multi-bank framing and multi-projection OTP HVZK, and [`CompressedOracleQrom.lean`](soundness/AuroraSoundness/CompressedOracleQrom.lean) proves Zhandry standard$\leftrightarrow$compressed QROM extraction bounds.

### IV. Multi-Region ISA Skew Lifters (`RV64IM`, Mapped-VAS `sBPF`, Cancun `EVM`) & Guarded Crypto Linking

- **ISA-Agnostic `SkewMosaicCfg` on `RV64IM` & Mapped-VAS `sBPF`** — [`Lift/SkewMosaicCfg.lean`](Aurora/Lift/SkewMosaicCfg.lean), [`Mounts/Rv64SailMount/SkewCfgLower.lean`](Aurora/Mounts/Rv64SailMount/SkewCfgLower.lean), [`Mounts/SvmMount/SkewCfgLower.lean`](Aurora/Mounts/SvmMount/SkewCfgLower.lean):
  Partitions decoded instruction images into basic-block and diamond regions paired with a universal 1-instruction fallback, 3-gear (`cold` $\to$ `warm` $\to$ `hot` `SkewParetoRatchet`) dispatch, symbolic stack/pocket store-forwarding, banked `@[csimp]` `runRv64SailInstrs` execution over dirty doubleword maps, subword byte-lane ports, and bulk `copy`/`fill`/`compare` span obligations (`skewMosaicTrace_refines_isa`, `rv64SkewMosaic_refines_exec` cross-checked against Unicorn `2.1.4`, and `svmSkewMosaic_refines_exec` cross-checked against LiteSVM strict v3 ELF execution). *Boundary:* `verifyTrace` replays mounted ISA steps while circuit-checking continuation and effect ports; it is not a standalone arithmetic-circuit encoding of the full guest ISA.
- **Cancun EVM Multi-Region `SkewBlockCfg` & Flat Word-Map Runtime** — [`Mounts/JauneEvmMount/SkewBlockCfg.lean`](Aurora/Mounts/JauneEvmMount/SkewBlockCfg.lean), [`Mounts/JauneEvmMount/Runtime/FlatMemory.lean`](Aurora/Mounts/JauneEvmMount/Runtime/FlatMemory.lean):
  Hoists per-block EVM stack bounds, runs frames over word maps and indexed code images, forwards stack, memory, persistent (`SLOAD`/`SSTORE`), and EIP-1153 transient (`TLOAD`/`TSTORE`) writes with aligned `KeccakSpanPort` byte-clipping and signed `SSTORE` restoration refunds, proves `evmSkewTrace_refines_exec` via `stitchPartialSkewImpl` (`20/20` Py-EVM `CancunVM` checks), and lowers a full-range 256-bit guarded transfer into one `ProvableCircuit GF192Word` (`46` $\to$ `18` rows, `31` $\to$ `3` private cells). *Boundary:* the single-frame mount faults on nested `CALL`/`DELEGATECALL`.
- **Machine Tables, Guarded Arenas, & Verified ELF Crypto Linking** — [`Lift/MachineTable.lean`](Aurora/Lift/MachineTable.lean), [`Link/SemanticType.lean`](Aurora/Link/SemanticType.lean), [`Link/Guarded.lean`](Aurora/Link/Guarded.lean), [`Mounts/VerifiedElfMount.lean`](Aurora/Mounts/VerifiedElfMount.lean):
  `Table M Sig` cut-point simulation (`table_sydtv_refines_all_n`), RV64 step-to-Core lowering (`lowerStep_sound`), guarded arena selector-wire isolation, relational `InhabitsSemFn` / `BiCTree` linking, and x86-64/ARM64 `s2n-bignum` & `formosa-libjade` block models.

### V. `Aul4` Microkernel, `GuardedClock`, Semantic OS Capabilities, & `Grove` Live Books

- **`Aul4` Cross-Architecture Microkernel** — [`Aul4/KernelSpec.lean`](Aul4/KernelSpec.lean), [`Aul4/Kernel/Syscall.lean`](Aul4/Kernel/Syscall.lean), [`c99/aul4_os_fastpath.c`](c99/aul4_os_fastpath.c):
  Whole-kernel capability non-amplification, lasting epoch revocation, sporadic `seL4-RT` `SchedCtx` window isolation, atomic refusal across all syscalls including two-phase `replyRecv` (`kernelStep_error_preserves_state`), `15`-read `Sv39 × Sv39x4` nested radix walk and hoisted 2-stage TLB equivalence over ordered page/word maps (`hoisted_twostage_tlb_sound`), verified against C99 (`757/757` differential vectors + `96/96` C mutants killed).
- **Semantic OS Kernel, Constructive `GuardedClock`, Teal Swizzle Solver, ZNS Storage, & `Grove`** — [`OS/Kernel.lean`](Aurora/OS/Kernel.lean), [`Core/GuardedClock/CapStore.lean`](Aurora/Core/GuardedClock/CapStore.lean), [`Hardware/Silicon/Teal.lean`](Aurora/Hardware/Silicon/Teal.lean), [`OS/Soonvar/LVarAndWheel.lean`](Aurora/OS/Soonvar/LVarAndWheel.lean), [`OS/Storage/CodewordZnsRecovery.lean`](Aurora/OS/Storage/CodewordZnsRecovery.lean), [`OS/BlenderGrove.lean`](Aurora/OS/BlenderGrove.lean):
  16-ary fixed-guard `CapNode` resolution, $O(1)$ `SpaceBank` revocation, choice-free 2-sided `GuardedClock` capability-store unpacking (`no_fixed_section_retract`), `SoonSlot` generational resumptions, 256-bucket indexed timer wheel, Teal access-map fusion hazard derivation & complete $\mathbb{F}_2$ swizzle solver, crash-classified NVMe ZNS codeword recovery, and clockless hash-linked grant/revocation `Grove` books.

### VI. Dealerless `(1, 3)` & `(d, N)` RSS Zero-Leak Markets, VOLE Private-Escrow Orders, Oblivious Naming, Custody, & Sparse MoE `zkML`

- **Dealerless 3-Party & General `(d, N)` RSS Zero-Leak Walrasian Clearing (`aurora-flow-clear`)** — [`Protocol/Markets/DealerlessTrioFlowClearing.lean`](Aurora/Protocol/Markets/DealerlessTrioFlowClearing.lean), [`DealerlessTrioActiveSoundness.lean`](Aurora/Protocol/Markets/DealerlessTrioActiveSoundness.lean), [`DealerlessGeneralRssClearing.lean`](Aurora/Protocol/Markets/DealerlessGeneralRssClearing.lean), [`FlowClearMain.lean`](Aurora/FlowClearMain.lean):
  - *Passive & zero-leak 3-party engine (`DealerlessTrioFlowClearing`)*: proves universal `runTrioPreprocessing_sound` for every pairwise seed triple `(s01, s12, s20)` with `< Q1` mask candidate filtering (`Q1 = 2305843009210531841`), 48-order Walrasian clearing soundness, Phase-1 + Phase-2 `trio_masked_transcript_zero_leak_bijection` across distinct Hint-MLWE noise, and canonical `ZLSTK001` stock / `141 B` `ZeroLeakOutcome` wire codecs.
  - *Active 1-malicious soundness & point-to-point privacy (`DealerlessTrioActiveSoundness`)*: proves `GF(2^128)` Compare-View Horner MAC soundness with degree-0 mask separation (`compareView_horner_sound`), engine-level Round-1 substitution characterization (`trio_round1_substitution_triple_ok_iff`), quadratic RSS Beaver sacrifice composed directly with `recipientView_preserves_trio_secrecy_bijection` (`trio_sacrifice_substitution_one_world`), `𝔽_{Q1}` daBit batch verification, and constructive broadcast-leakage refutation. *Boundary:* `trio_sacrifice_substitution_one_world` holds `m_a` reshares honest (covered separately by `compareView_horner_sound`); transport encryption over relay carriers and computational PRG security are separate assumptions.
  - *General `(d, N)` RSS, zero-byte quorum projection, & anti-framing court (`DealerlessGeneralRssClearing`)*: proves `generalRss_d_colluder_bijection`, zero-communication offline-seat projection `projectToQuorum_preserves_d_privacy` (`(2, 5)` $\to$ `[1, 3, 4]`), 1-round parallel degree reduction `mulAndReshare_private` (`2d < N`), and signed dispute attribution (`honest_seat_never_slashed` requiring unforgeability/honesty on the single accused seat alone). *Boundary:* privacy is against `d` seats that follow the protocol, and multiplication needs `2d < N`, so a committee whose privacy threshold is above half its seats cannot use it. The court convicts a seat that signed two payloads for one context, or that signed a seed opening inconsistent with its own signed commitment to one 32-byte block. It does not convict on a wrong correction, a failed online MAC or silence. In `general48_matches_walrasian` the preparation enters as masks, which cancel for any preparation, so the agreement with the reference clearing does not test the shared MACs or triples.
- **Zero-Leak VOLE-in-the-Head Private-Escrow 128-Tick Order Proofs** — [`Protocol/Markets/VolePrivateLadderOrderProof.lean`](Aurora/Protocol/Markets/VolePrivateLadderOrderProof.lean), [`VoleCompactOrderProof.lean`](Aurora/Protocol/Markets/VoleCompactOrderProof.lean):
  Proves 128-tick monotone order-curve consistency and non-overflowing 56-bit `requiredEscrow + slack = escrowAmount` funding in `GF(2^192)` VOLE-in-the-head (`d = 6, reps = 26`). `VolePrivateLadderOrderProof` bakes only the public `LadderBounds` (`base`, `step`, `size`) into the circuit with empty public inputs (`numInputs = 0`, `pub = #[]`), keeping `isSell`, `limitTick`, `lots`, `escrowAmount`, `slack`, and all 128 demand wires private (`1,124` rows / `991` wires / `624,780 B` on `demoLadder`; `< 3,500` rows / `< 2,500` wires uniformly across all valid ladders; `privateLadderOrder_routed_sound`).
- **Signed Bearer Sub-Assets & Convex-Hull / Farkas Market Clearing** — [`Protocol/Markets/SignedRightsAndHullClearing.lean`](Aurora/Protocol/Markets/SignedRightsAndHullClearing.lean), [`soundness/AuroraSoundness/ConvexHullFarkasMarkets.lean`](soundness/AuroraSoundness/ConvexHullFarkasMarkets.lean):
  Signed home-liability `OwingPort` conservation welded to `Pool5` notes and `ChainSealedFifoClearing` finalized batches (`settleSignedMarket`), two-sided frozen-vault redemption characterization (`twoAccountFrozenUnwind_accepts_iff`), 256-bit `DarkLadderBin` ownership, clamped Bernstein convex-hull price certificates, unimodular basis + Farkas dual polytope escrow bounds, and Mathlib rational/real Farkas & Carathéodory no-Dutch-book duality (`checked_joint_pricing`).
- **Cyclotomic Active `vPIR`, Short-Coefficient `(t, N)` `TOPRF`, & Custody Protocols** — [`Protocol/Naming/CyclotomicActiveVpirToprf.lean`](Aurora/Protocol/Naming/CyclotomicActiveVpirToprf.lean), [`Protocol/Custody/GgmTicketsAndAnonRecovery.lean`](Aurora/Protocol/Custody/GgmTicketsAndAnonRecovery.lean), [`Protocol/Custody/ChainSealedFifoClearing.lean`](Aurora/Protocol/Custody/ChainSealedFifoClearing.lean), [`Protocol/Pool5.lean`](Aurora/Protocol/Pool5.lean):
  Noise-tracked split-cyclotomic BSGS `epochPir_phase_error` with kernel-radius `< q/2` pre-decrypt ring-sketch verification (`vpirPreDecrypt_zero_selective_leak`, `vpirPreDecrypt_sound_or_sis_relation`), bounded database-column packed reply openings, short-coefficient negacyclic LWR `TOPRF` rounding agreement + 4-mode `NameLocator` sorted-gap directory & deadline forced-queue drain, depth-16 `Pool5` quad-tree, `OracleComp`-backed GGM puncturable ticket trees, Two-Tier `(f+1, 2f+1, 3f+1)` Commit-with-Vote forced-inclusion escrow, 384-bit salted anonymous guardian recovery, and two-phase `ChainSealedFifoClearing`. *Boundary:* arithmetic noise bounds, conditional sketch relations, and `OracleComp` random-oracle reductions are mechanized; computational Module-LWE hardness and full NIZK backend privacy are explicit assumptions.
- **Post-Quantum Threshold Choreography & Sparse Top-$K$ MXFP4 `zkML`** — [`Choreo/PqThresholdAndAborts.lean`](Aurora/Choreo/PqThresholdAndAborts.lean), [`Exec/CatgradMosaicMxfp4.lean`](Aurora/Exec/CatgradMosaicMxfp4.lean):
  Exact `SampleDist.tv = 0` fixed-shift lattice rejection sampling with grief-free share radius and bounded no-fault overflow retry, 2-transcript `Module-SIS` extraction, and deadlock-free `(t, N)` branching endpoint projection with deterministic blame; plus active-only Top-$K$ OCP MXFP4 MoE subcube packing (`8×` table reduction at $E = 16, K = 2$, unique tile results, and changed-tile charge), Steiner model multiproofs, and `CatgradTiledOptic` reverse-AD gradient pullback verification.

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
    │                                         PTLCs, dealerless (d,N) RSS & VOLE private orders, 180B SURBs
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
    │     (Sail RV64, Svm sBPF, Jaune EVM) &    │     MosaicSubcubeLayout, single-opening VirtualSpartan, Jagged
    │     s2n-bignum/libjade ⟦τ⟧                ├── 02-oracle-algebra-and-hiding.md
    ├── 02-hardware-rtl-and-physics.md          │     Prefix-causal PresSquares, Pi_GBF2, ArbitraryVkTreePcd,
    │     MLIR CIRCT + SiliconEquiv RTL,        │     2-table WHIR384 + KeccakGkr384 + VOLEitH + ZodaStateDiffDa
    │     FABulous bitstream cones, TUI, SOS    ├── 03-multi-algebra-backends.md
    ├── 03-tigerstyle-storage-transports-and-rack.md  Multi-sorted AlgRegime + straight-line bridgeCut (BitZ v4),
    │     Parametric TigerStyle, NVMe ZNS       │     GF(2^192)/GF(2^256)/GF(2^384) towers, Fp61 NTT, Module-SIS
    │     Codeword-IS-Storage, SPDM + PCIe      └── 04-receivers-recursion-and-chains.md
    │     IDE/TDISP -> 180B SURBs, (t,N) blades       RecursiveJoinBook + KeccakShellWeld, C99, Wasm, sBPF, EVM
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
| **`ngnghm/towers`, `displayed-self`, `turchin`, `lean-audit-kit`** | `Type`-valued `SkewTower` (`(B₁ × B₂) ↓ Δ_M`, `stitchPartialSkewImpl`), `SkewParetoRatchet` (`EveryHolderExit`) + `ReflectiveEqSatRatchet`, canonical `ArenaIntern`, six `FIPGrade`s, `Orn₀`, `CreditZipper`, `SlottedEGraph`, convex hypergraph DPO, Turchin supercompilation, and `.olean`-checked `OleanPaperVerify`. | Cubical `PathP` hom-indexing (replaced by `Type` homs with `Prop` equality); raw-`obsProj`-locked upgrades outlawing layout changes; deriving native heap bounds directly from derivative credits. |
| **`dregg-winter-workshop`, `Verified-zkEVM/{CompPoly, ArkLib}`, `BinaryJoltQed`** | Salted 2-table 384-bit WHIR dynamic circuit engine (`CircuitDynamic`, `CircuitWholeViewZk`, `CircuitStage0RomZk`, 12-frame `CircuitRom`), in-circuit 24-round `KeccakGkr384` + `InCircuitJoinSplit.AuthenticatedPacked`, zero-adapter `MosaicHolography` + $\Pi_{\text{GBF2}}$, $O(\log N)$ `TensorCarryKeyWeight`, single-opening `SpartanSingleOpening` (`5,640 B`), `ArbitraryVkTreePcd` + `TreePcdRomBridge` + `RecursiveJoinBook`, `@[csimp]`-memoized GGM `VoleInTheHead`, Welch–Berlekamp `ZodaStateDiffDa`, `OracleComp` budgeted emulation, and Mathlib `AuroraSoundness`. | Unbounded statistical `UcEnv` over concrete hashes/signatures (replaced by budgeted `OracleComp` + explicit bad-event reductions); unary Peano `Nat.rec` reflection inside upgrade circuits (replaced by 64-bit `Prim64` binary words); eta-expanded functional share/point tables in compiled C-IR; `Classical.choice` on executable verifier paths. |
| **`qsag`, `s2n-bignum`, `formosa-libjade`, `fiat-crypto`** | Dealerless `(1, 3)` & `(d, N)` RSS Walrasian flow clearing (`DealerlessTrioFlowClearing`, `DealerlessTrioActiveSoundness`, `DealerlessGeneralRssClearing`, `aurora-flow-clear`), zero-leak `numInputs = 0` `VolePrivateLadderOrderProof`, split-cyclotomic BSGS `CyclotomicActiveVpirToprf`, short-coefficient `(t, N)` LWR `TOPRF`, co-path GGM `PuncturableTickets`, Two-Tier `CommitWithVote`, `ChainSealedFifoClearing`, `PqThresholdAndAborts`, signed `OwingPort` + Farkas/Bernstein markets, `GF(2^{64/192/256/384})` & `Fp61` owned-array kernels, and `s2n-bignum` / `formosa-libjade` `⟦τ⟧` ELF block models. | Trusted-dealer MPC preprocessing; broadcasting Round-1/2 RSS reshares or degree-0 unshifted Compare-View Horner masks; exposing `(collateralPerLot, escrow)` in public inputs on fixed venue ladders; manual ad-hoc tape bijections without uniform box / `OracleComp` composition. |
| **`sail-riscv-lean`, `ar-lean-svm`, `trjitt`, `jaune`, `fn`** | `SkewMosaicCfg` multi-region lifters (`Rv64SailMount.SkewCfgLower` Unicorn-tested + banked `runRv64SailInstrs`, `SvmMount.SkewCfgLower` LiteSVM-tested), Cancun `JauneEvmMount.SkewBlockCfg` (`Py-EVM`-tested + `FlatMemory`), `Aul4` atomic syscalls + hoisted 2-stage `Sv39×Sv39x4` TLBs, choice-free `GuardedClock`, Teal $\mathbb{F}_2$ swizzle solver, 256-bucket `ClockWheel`, and ZNS codeword crash classification. | Fixed 3–4 program hardcoded CFG registries; unproved continuation-slab glue; non-atomic two-phase `replyRecv` error paths. |

---

## License

*Aurora* is free software released under the **GNU Affero General Public License v3.0 (`GNU AGPL-3.0`)** — see [`LICENSE`](LICENSE) or <https://www.gnu.org/licenses/agpl-3.0.html>.
