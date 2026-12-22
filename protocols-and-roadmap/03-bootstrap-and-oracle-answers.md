# 03 — Answers to the Metatheory Questionnaire (Q1–Q20) & Normative `WORKDAG.toml` Roadmap

**Position in stack:** Point-by-point resolution of the Twenty Metatheoretic Questions (`Q1–Q20`) aligned to [`ARCHITECTURE.md`](../ARCHITECTURE.md) and [`archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md`](../archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md), paired with the stage-gated topological execution plan in [`WORKDAG.toml`](../WORKDAG.toml) (`L5c`, Lean `v4.37.1`, `GNU AGPL-3.0`).  
**Connects to:** [Normative Architecture](../ARCHITECTURE.md) · [WORKDAG](../WORKDAG.toml) · [README Master Map](../README.md) · [Foundations 01–06](../foundations/01-polarized-adjoint-core.md) · [Proof Machine 01–04](../proof-machine/01-aff-programs-and-index-mbps.md) · [Machines 01–05](../machines-and-silicon/01-isa-lifting-and-binary-tv.md) · [Semantic OS 01–04](../semantic-os/01-panzk-semvm-and-zklean.md) · [01 — Authmesh & `(t, N)` Economics](01-authmesh-dreggfi-and-onion.md) · [02 — `< 1.5×` MoE `zkML` & POA](02-verifiable-confidential-ai-poa.md) · [Archaeology 16 — Spec Review Reconciliation](../archaeology/16-spec-review-reconciliation-and-semantics-first-architecture.md) · [Archaeology 18 — Proof Cold Water & External Verified Specs](../archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md)

---

## 1. Point-by-Point Answers to the Twenty Metatheoretic Questions (`Q1–Q20`)

1. **Q1 (Known name of the 4-mode core & single-target normal form):**
   The four modes `(L ⇄ K) < M_s < G` distinguish values, demands, generation and ghost reasoning. [`Syntax.Term`](../Aurora/Core/Syntax.lean) carries Φ, Δ, phases, result sort and secrecy. Public execution additionally checks exact use and information flow.
2. **Q2 (Categorical account of verifier cost independent of family count $N$):**
   An indexed tensor factors a repeated template from its port map. A succinct scheduled MBP can evaluate the wiring extension without enumerating the family. The schedule, width and mapping of the actual template determine the cost.
3. **Q3 (Theorem name, right class, & exact variable-order laws of the index algebra):**
   [`mbp_evalMleFast_eq_mle2`](../Aurora/Proof/MBP.lean) assumes a read-once schedule. [`evalUnaryMleFast_eq_mleUnary`](../Aurora/Proof/PresSquares.lean) matches the point length to the layer count. [`jaggedIntervalMbp_evalMleFast2_eq_mle2`](../Aurora/Proof/JaggedLayout.lean) needs `off + live ≤ 2^k`.
4. **Q4 (Decidable layout equivalence & *"Accelerator-Layout-IS-Proof-Layout"*):**
   Viewing a Scheduled `MBP` as an $\mathbb{F}$-multiplicity automaton under compatible OBDD variable schedules (`ordersCompatible`, `hadamardAlignedMbp`), **Schützenberger–Hankel rank minimization** decides layout equivalence in $O(k w^3)$ operations. In `Aurora/Proof/JaggedLayout.lean`, constructive $O(b^3)$ $\mathbb{F}_2$ Gauss-Jordan factorization (`f2Factorize`) proves **`checkZeroBankConflict_iff_injective`** (extracting colliding warp threads when `detF2 = false`) and **`distributedLayout_mle_pullback`**, establishing `TensorLayout ↪ MBP` (`0` unswizzle copies between GPU/`PAST` SRAM and sumcheck).
5. **Q5 (Verified partial evaluation at real ISA scale without trusting SMT):**
   [`towerCollapse_rv64_sound`](../Aurora/Meta/TowerRv64.lean) connects residualization of an image of RV64 instruction words and successful collapsed evaluation to a funded run of the reference machine, for register-only instructions. [The loop specialization](../Aurora/Rewrite/FutamuraLoop.lean) covers a fixed guest with explicit PC, register and meter premises. `futamura2_specialize_any_guest_sound` also covers every successful `specializeGuest` result under its checked entry and meter conditions. The specializer may refuse a guest.
6. **Q6 (Deriving the lifter's abstract domain from the cost model):**
   Track committed cells, degree and arithmetic operations separately. [StageAffine](../Aurora/Meta/StageAffine.lean) emits affine arithmetic without a commitment. [PolyD](../Aurora/Meta/PolyD.lean) spills high-degree operands. Deriving an abstract domain for all instructions from these costs remains a design goal.
7. **Q7 (Certified loop & binary translation validation without polyhedral trust):**
   Solvers may propose cut points. [MachineTable](../Aurora/Lift/MachineTable.lean) supplies step semantics for validation. Each claimed binary refinement still needs decoded-image agreement, entry and exit relations, loop guards and the requested observations.
8. **Q8 (Verified route from monadic/higher-order meta code to closure-free `L ⇄ K` terms):**
   [`stageToCoreTerm_sound`](../Aurora/Meta/StageAffine.lean) gives nontrapping value agreement and one commitment per marked product. [`stageHoM_evalSem_sound`](../Aurora/Meta/KripkeNbe.lean) covers polynomial generators with arbitrary Φ and empty meta context, with degree ≤ 2. [Contextual inspection](../Aurora/Meta/ContextualDeLaM.lean) has a public phase-zero splice theorem with empty Δ. See the [fragment table](../foundations/03-staging-nbe-and-supercompile.md).
9. **Q9 (Single straight-line ROM/QROM oracle-reduction spine & why rewinding schemes were dropped):**
   [Backend dispatch](../Aurora/Proof/FoldCore/BackendAndBinaryTowers.lean) records the assumption and extraction regime. Request straight-line QROM explicitly where required. The policy excludes rewinding choices on that path. The [proof-system review](../archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md) explains the tradeoffs.
10. **Q10 ("Which values to commit" as a typed polarity shift & asynchronous half-cut problem):**
    A `shiftCommit` materializes a cell. Linear demand can instead travel backwards through an optic. [CutOptimal](../Aurora/Rewrite/CutOptimal.lean) proves minimum modeled cost for a successful search among feasible masks of one graph satisfying the output policy. `parkCut` and `fillCut` carry unary tickets.
11. **Q11 (Single division-free lookup, mutable-RAM, & shard-merge abstraction):**
    [Hotwire](../Aurora/Proof/FoldCore/SealAndHotwire.lean) addresses local one-hot conditions. [Sparse RAM](../Aurora/Proof/FoldCore/RamAndAccumulator.lean) addresses cancellation across compatible handoffs. A recursive join must additionally bind the child states.
12. **Q12 (Zero-knowledge hiding without outer R1CS or double-width mask codewords):**
    [SealC and masked openings](../Aurora/Proof/FoldCore/SealAndHotwire.lean) give local algebraic identities. Account for pad freshness and the visible transcript separately. Transparent inner recursion with zero hiding banks remains a [book-emission goal](../proof-machine/04-receivers-recursion-and-chains.md).
13. **Q13 (Minimal honest trust base, two-gate axiom discipline, & external verified reuse):**
    [`aurora-lint`](../Aurora/LintMain.lean) applies whole-environment checks and a pinned executable manifest. Use `--strict-telescopes` first for joint fixtures and `--no-choice` for selected exports. The [Mathlib project](../soundness/lakefile.lean) has its own `soundness-check`.
14. **Q14 (End-to-end theorem & checker shape invariant under schedule/field swaps):**
    [`ConvTape` and `ArenaDerivTape`](../Aurora/Core/JudgeSpec.lean) have separate conversion and ground-rule contracts. [`verifyAurmArena_sound`](../Aurora/Rewrite/AurmCertEmit.lean) certifies closed equality for pinned endpoints. A changed schedule or field needs semantic transport. [`twoStratumBound_receive_hom`](../Aurora/Target/BoundReceiver.lean) preserves acceptance forward under a receiver homomorphism with common source conversions.
15. **Q15 (Hardware memory-bandwidth floor & breaking the 40B-element / 2-pass HBM walls):**
    Packed 192-bit and 320-bit elements occupy 24 and 40 bytes respectively. The 40% saving per element becomes a traffic saving only if layout, pass count and extra buffers preserve it. End-to-end throughput requires a workload measurement.
16. **Q16 (Critical-path build order for maximum vertical leverage):**
    The foundation dependencies are summarized below. Use [WorkDAG](../WORKDAG.toml) for the full graph, including downstream compiler, replay and soundness work.
17. **Q17 (What was cut to escape the 120k-LoC verification swamp):**
    Shared intrinsic syntax, tape replay and a single term for upgrade cost and execution reduce duplicated specifications. The spatial runner, scalar graph and target models still require explicit bridges to the source.
18. **Q18 (Authoring ergonomics vs. single-induction metatheory):**
    [`aurora%`](../docs/SURFACE.md) elaborates supported programs. [ScopedFoldEngine](../Aurora/Core/ScopedFoldEngine.lean) shares induction given local laws. Deriving the judgments and automatic `Choreo → BoundReceiver` lowering remain open.
19. **Q19 (Categorical initiality with DAG sharing, loops, and non-unsharing cell cost):**
    The free gs-monoidal reading distinguishes sharing from duplication. `letNeed`, `gammaMux`, `thetaLoop` and `parCommit` expose structure to cost folds. A categorical initiality proof would need to characterize all admissible interpretations.
20. **Q20 (Single 2-categorical structure unifying statement lowerings & RBR/HVZK reductions):**
    [PresSquares](../Aurora/Proof/PresSquares.lean) relates vertical statement maps and witness pullback to horizontal receiver reductions. `hvzk_comp_bound_exact` accounts for composition with matching public projections and disjoint pads.

---

## 2. Topological `WORKDAG.toml` Roadmap in the Lean `v4.37.1` Monorepo (`GNU AGPL-3.0`)

The first six foundation nodes give entry points into the larger [WorkDAG](../WORKDAG.toml).

| Node | Evidence and scope |
|---|---|
| `gate-and-cam` | `aurora-lint`, grade laws, the 24-tag `HomoiconicArena` and exact lookup after `CamSummary64v2` filtering |
| `adjoint-core-and-stager` | `evalSem`, `stageToCoreTerm_sound` and the separate polynomial result `stageHoM_evalSem_sound` |
| `proof-spine` | `mbp_evalMleFast_eq_mle2` under read-once scheduling, jagged placement and open accumulation |
| `judges-and-deriv` | Conversion and ground derivation replay under supplied policy |
| `semantic-os-and-aul4` | Nested walks and [Pareto upgrade certificates](../semantic-os/01-panzk-semvm-and-zklean.md) |
| `vertical-smoke-welds` | [Finite executable checks](../Aurora/AuditMain.lean) for staging, migration, witnesses and optics |

[Receiver and chain work](../proof-machine/04-receivers-recursion-and-chains.md) implements C99 and Wasm models, mounted sBPF (`compileVProgLiveSlots_total` within input, width and instruction bounds), mounted EVM (`compileEvmStack_sound` after successful compilation with representable calldata and sufficient gas) and a stable-input CIRCT pipeline. `encodeEnvelopeWords_length_eq` counts one concrete format. The `CycleSound` recursive emitter and measured 423k-cycle join remain open.

### Application horizons

These are engineering targets.
1. **Horizon A — `< 1.5×` `Qwen4-35B-A3B` Sparse MoE Verifiable Inference & Settlement:** Wire forward-in-L2 Open `FoldAcc` + Small-Space Streaming Sumcheck (`2025/611`) + `LiftWHIR` (`[DKT26]` `m = 8, f = 2`) + `Hotwire`/Port `Twist` + `duplex_round.comp` GPU sumcheck into `trjitt` `SBPFv3` and `Jaune` EVM receivers ([02 — Verifiable AI](02-verifiable-confidential-ai-poa.md)).
2. **Horizon B — Dynamic Solana `Svm` Execution & `Alpenglow` Finality Light Client:** Stage 1-table `Svm` + `GIDesc` zero-copy word codecs + Stage-0 pre-butterfly `TensorZoda` (`rt_Umem = rt_Zoda_Y = rt_BinPcs_0`) to emit C99, WASM, and `< 1.38M`-gas Cancun `PrefixBinPcs` light-client verifiers from one `Aurora.Core.Syntax.Term` receiver.
3. **Horizon C — `aul4` Cross-Architecture Microkernel Binary & Decentralized `Grove` Workspace:** Complete `Sail >= 0.17` RV64GC/V/H + `SydTv` `⟦(Φ ; Δ) ⊢[B] τ⟧` binary verification across `aul4` C99 + `traps_{rv64,arm64,x64}.S` ([Machines 04](../machines-and-silicon/04-aul4-cross-arch-microkernel.md)) and mount the repository inside Aurora's capability-partitioned multiplayer `λ_Widget` + `Grove` workspace ([Semantic OS 04](../semantic-os/04-adjoint-gui-and-grove-media.md)).
