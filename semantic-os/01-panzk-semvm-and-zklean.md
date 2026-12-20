# 01 — Multi-Region `L ⇄ K` Books, `ZkAurora` (`ConvDag` & Schematic `DerivDag`), and Unspoofable `RatchetGate` Evolution

**Position in stack:** Multi-region execution over `Aurora.Core.Syntax.Term`, search-free `ConvDag` & finite schematic `DerivDag` proof checking (`Aurora/Core/JudgeSpec.lean`), and unspoofable `evalSem`-bound live contract evolution (`Aurora/OS/Kernel.lean`, `L4a`).  
**Connects to:** [Normative Architecture](../ARCHITECTURE.md) · [WORKDAG](../WORKDAG.toml) · [Foundations 01: Core](../foundations/01-polarized-adjoint-core.md) · [Foundations 04: Arrows & Judges](../foundations/04-arrows-refinement-and-judges.md) · [Proof Machine 04: Receivers & Recursion](../proof-machine/04-receivers-recursion-and-chains.md) · [02 — Five-Primitive Kernel, `Umem` & Resumptions](02-umem-sel4rt-and-resumptions.md) · [Archaeology 16 — Semantics-First Architecture](../archaeology/16-spec-review-reconciliation-and-semantics-first-architecture.md) · [Archaeology 18 — Proof Cold Water](../archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md)

---

## 1. Zero-Twin Multi-Region Execution: Staged `Aurora.Core.Syntax.Term` Books Without Fetch-Decode Tax

Unlike RISC-V zkVMs (`SP1`, `Jolt`) that serialize all computation through a von Neumann instruction-fetch/decode/register-file loop—and unlike legacy prototypes that maintained a separate semantic-VM IR twin alongside compiler IRs—Aurora eliminates parallel VM IR twins completely (`forbid_parallel_ir_twins = true` in [`WORKDAG.toml`](../WORKDAG.toml)). A contract, verifier, or reflective logic book is **directly** a finite table of Mode-`M_s`-staged **`Aurora.Core.Syntax.Term`** multi-sorted `L ⇄ K` regions $R_0, \dots, R_{K-1}$ linked over 48-byte `ProtocolTag`-bound ports:

1. **Zero Cost for Untaken Regions (`n_k == 0`) via Width-3 Jagged Placement (`Aurora/Proof/JaggedLayout.lean`):**
   - A region activated `0` times in a turn allocates **zero** table cells and **zero** prover/verifier rounds.
   - Active regions ($n_k > 0$) pack without power-of-two padding waste via `planJaggedSegments` (`planJaggedSegments_pairwise_disjoint`, width-3 `jaggedIntervalMbp`), folding together in $O(\sum_k n_k)$ prover work while verifier cost scales as $O(\sum_{n_k > 0} |R_k| + \log n_k)$ independent of activation count.
2. **One Normal Form, Three Folds, Two Explicit Regimes:**
   - Every region is authored in Mode `M_s` (`Aurora/Meta/Stage.lean`) with `GIDesc` zero-padding bitfield layouts (`Aurora/Core/GIDesc.lean`) and staged once (`stage_sound`) into `Aurora.Core.Syntax.Term`, where `evalSem`, `costDynamicWcet`, and `costStaticCircuit` fold the **exact same term**.
   - Whole-book verification enforces static arena bounds and active row-0 anchoring across two clean execution regimes: `PureDerivation` (certificate/derivation arena only, `0` `pre_root` sponge overhead for pure logic judges) and `RootTransition` (authenticated `pre_root → post_root` `Umem` state turns).
3. **CakeML `Pancake` & `HolMeta` OpenTheory Bridge:**
   - Imperative systems components (`DragonsNet` framers/stores, zero-copy COSE/JWT/X.509/dCBOR parsers) compile through the verified `Pancake → Aurora.Core.Syntax.Term` lowering (`Twist` vectorized ports + `thetaLoop` families) tied directly to upstream HOL4 `panSem` via `HolMeta` (`0` axioms beyond primitive HOL rules, computable `HolToLeanBridge`).

---

## 2. `ZkAurora`: `CamHandle`-Indexed `ConvDag`, Schematic `DerivDag`, and `JudgeSpec` (`Aurora/Core/JudgeSpec.lean`)

In `dregg-winter-workshop`, `PanZk/ZkLean` demonstrated in-circuit dependent proof checking with private helpers hidden under $\zeta$-let bindings, but encountered three bottlenecks: (i) `LeanExport` rejected proofs touching standard Lean axioms until `admitStdAxiom` was enabled; (ii) carrying hiding `SealC` mask banks across intermediate recursive steps consumed `52.2%` (`17.33M` words) of parent recursion traces ([Archaeology 18 §1.1 Trap 4](../archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md)); and (iii) unary bit-induction in raw CIC was orders of magnitude slower than reflective `R_lrat_rup` certificate cuts (`0.54 s`, `0` hashes).

Aurora resolves all three in **`Aurora/Core/JudgeSpec.lean`** and **`Aurora/Gate/NoScar.lean`**:

1. **Two-Gate Constructive Hygiene + Transparent Intermediate Recursion:**
   - `#verify_executable` (alias `#verify_constructive`) enforces `{propext, Quot.sound}` **only** (`0 Classical.choice`, `0 sorryAx`, `0` compiler-trust hooks) across all `L`, `K`, and `M_s` checkers, extractors, and decision procedures, while `#verify_soundness` permits `{propext, Classical.choice, Quot.sound}` in `G`-mode `Prop` proofs (and `ZkLean` remains registered as a first-class `JudgeSpec` with `Genealogy.leanKernel` so zero existing Lean 4 theorems are stranded).
   - Intermediate recursive `FoldAcc` / `CycleSound` steps run **transparently (`Plain`, `0` inner blinding banks)**, applying `SealC` + `OpeningShipped` (`UniformPlan`) hiding **only at external privacy boundaries**—eliminating the `52.2%` recursive hiding-bank tax.
2. **`CamHandle`-Indexed `ConvDag` ($O(|C|)$ Search-Free Conversion):**
   - Built over the 15-tag second-order binding spine `ABT(KernelOp)` (`Aurora/Core/ABTAndCAM.lean`), where `CamSummary64` saturates `maxLooseBVar` at `65535`, mixes operator payloads into `hash36` (`ne_of_summary_hash36_ne` 1-cycle disequality filter), resolves structural identity via 31-bit collision-resolved `CamHandle`s (`arena_handle_eq_iff_abt_eq`), and enforces Controlled-Unfolding `sealSym` phase invariance (`trace_sound_exact`).
   - `ConvDag` checks $\beta\delta\iota\zeta$-conversion certificates over arena-memoized `CamHandle`s in $O(|C|)$ DAG steps with **strictly decremented fuel (`budget - 1`)**, preventing exponential tree re-traversal.
3. **Finite First-Order Schematic `RuleSchema` & `DerivDag` (`0` Infinite Ground Tables, `0` Opaque Host Closures):**
   - Inference rules are represented as **finite first-order schemas (`RuleSchema`)** with explicit syntactic pattern metavariables (`Pattern`, `matchPattern`, `applySubst`) rather than opaque Lean host closures `List Judgment → Bool` or infinite ground rule tables.
   - Consequently, `checkDerivDag` is a pure, finite, total program (`#verify_executable`) that compiles straight into `Aurora.Core.Syntax.Term`—yielding both the `< 150 KB` native `aurorac-micro` checker and the in-circuit **`ZkAurora`** judge book, paired with built-in reflective certificate judges (`R_lrat_rup`, `R_farkas`, `R_grobner`, `R_cc_eqsat`, `R_mbp_equiv`).
4. **Complete `JudgeSpec` Registry & `LobCost` Sharpness:**
   - Every registered judge bundles `mono` (monotonicity in fuel/resources), `trust` (`ExecModel` trust-cone monotonicity), `bindsClaim` (preventing query-domain narrowing), `inhabited_good` (non-vacuity witness), and `planted_bad` (refusal witness), paired with `lob_cost_necessary` proving that reflective Löb self-trust cycles cannot launder unbudgeted execution trust.

---

## 3. `BeltLatch` and the Unspoofable `evalSem`-Bound `RatchetGate` (`Aurora/OS/Kernel.lean`)

Primitive 5 of Aurora's Five-Primitive Semantic OS ([02 — Five-Primitive Kernel](02-umem-sel4rt-and-resumptions.md)) unifies anti-equivocation conservation (`BeltLatch`) with proof-carrying live evolution (`RatchetGate`):

1. **`BeltLatch` Conservation & Honest-Safe Equivocation Detection:**
   - Tracks monotone `(lairId, seq, head)` state commitments alongside signed `DeltaVec` asset conservation ports.
   - Two conflicting signed headers at the same `(lairId, seq)` with `head₁ ≠ head₂` form a 1-message self-proving equivocation fault, while **`detectEquivocation_never_slashes_honest`** proves that honest monotone progressions and network re-deliveries of identical headers can never trigger slashing.
2. **Unspoofable `UpgradeBundle` (`evalSem bundle.term` = Transition System):**
   - Class identity is decoupled from code digest (`AssetId == BushelId ≠ vk`, `meta_is_instance_of_itself`), so upgrading `vk` never forks asset fungibility.
   - Crucially, in `Aurora/OS/Kernel.lean`, **an `UpgradeBundle` does NOT carry a separate cost metadata field or an independent semantic transition relation**: its operational transition system **IS `evalSem bundle.term`**, and its resource vector **IS `(costDynamicWcet bundle.term, costStaticCircuit bundle.term)`** folded over that **exact same typed `Aurora.Core.Syntax.Term`**!
   - **`spoofed_measure_impossible`:** Submitting an empty/trivial cost term paired with a heavy execution relation—or caller-supplied cost numbers—is structurally unrepresentable by typing.
3. **Bidirectional Trace Sandwiching, `FloorLiveCert`, & Continuation Migration:**
   - **`BidirectionalRatchetCert` (`bidirectional_ratchet_sandwiches_traces`):** For permissionless `openRatchet` bounty optimizations (`cost(new.term) + d ≤ cost(old.term)`), `new.term` is sandwiched between `old.term` and the immutable genesis `floorSpec` (**both** `new ⊆ floor` safety *and* `old ⊆ new` defined-behavior preservation), blocking Goodhart feature-amputation.
   - **`FloorLiveCert` (`ratchet_trace_preserves_floor_and_exit`):** Pairs safety simulation with an explicit existential progress certificate and permanent unilateral `floorSpec` exit callability, blocking vacuous `deadCode` upgrades that refuse all inputs.
   - **Linear Continuation Migration (`migrateResumption : Resp_old ⊸ Resp_new`):** Transports in-flight `SoonSlot` delimited resumptions cleanly across live `RatchetGate` upgrades without dropping or double-spending linear holds.

---

## 4. Acyclic `Telescope` Inheritance, Unified `law`/`rule`/`want` Operators, and Polarity Lenses

1. **Acyclic Graded `Telescope`s + Ordered C4 MRO:**
   - Aurora bans equi-recursive row graphs over linear custody, combining acyclic graded dependent `Telescope`s (`fieldObligationCone` skipping untouched proofs across mixin overrides) and polarized `Codata⁻` open suites with ordered-parent C4 diamond MRO and conjunctive parent-law attenuation (`inherited_never_widens`).
2. **Unified Loop-Free Operator Discipline (`law` / Stranger-Pays `rule` / State-Only `want`):**
   - **`law` (`[write]φ` + `amendable` anti-lockout metarule):** Per-turn invariant enforced alongside `FloorLiveCert`; creation and amendment reject any clause locking out future governance/owner amendment.
   - **`rule` (Post-Commit Stranger-Pays Crank Step):** Evaluated on post-commit state; follow-on deliveries triggered by principal $P$ execute strictly under **$P$'s own `SpaceBank` and `(budgetB, periodT)` `SchedCtx`**, never refusing, staling, or taxing the writer's turn.
   - **`want` (History-Free State-Only Convergence & Affordance Beacon):** Kernel-proved state-only (`parsed_want_reads_as_it_stands`), projecting actionable `GatedAffordance`s in $O(\log n)$ via `SupportSheaf`.
3. **Asymmetric Schema Polarity & Lazy Per-Bucket Migration:**
   - `.positiveData` payload schemas transport covariantly (preserving `unknownFieldsDigest`), whereas `.negativeAuthority` capability/caveat schemas enforce contravariant `mustUnderstand = true` preservation and exhaustive sum-tag injection (`0` wildcard caveat drops), migrating large `Umem` buckets lazily via `SymmetricEditLens` (`lazyUpgrade_obs_eq_eagerUpgrade`).
