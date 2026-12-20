# 01 — PanZk, SemVm, ZkAurora, and Self-Upgrading Contracts

**Position in stack:** Semantic microkernel, multi-logic proof linking, and proof-carrying live evolution (`L4a`).  
**Connects to:** [Foundations 01: Core](../foundations/01-polarized-adjoint-core.md) · [Foundations 04: Arrows & Judges](../foundations/04-arrows-refinement-and-judges.md) · [Proof Machine 04: Receivers & Recursion](../proof-machine/04-receivers-recursion-and-chains.md) · [02 — Umem & Resumptions](02-umem-sel4rt-and-resumptions.md)

---

## 1. Next-Generation `SemVm`: Multi-Region Semantic Microkernel Without Fetch/Decode Tax

Unlike RISC-V zkVMs (`SP1`, `Jolt`) that serialize all computation through a von Neumann instruction-fetch/decode/register-file bottleneck, `SemVm` executes a static book of typed `L` regions $R_0, \dots, R_{K-1}$ linked over 48-byte `ProtocolTag`-bound bus ports:

1. **Zero Cost for Untaken Regions (`n_k == 0`):** A region activated `0` times in a trace allocates **zero** table bits and **zero** prover/verifier rounds. Active regions ($n_k > 0$) run together in one ragged `Stage` (`max_k w_k` outer rounds in $O(\sum_k 2^{w_k})$ work, rank-1 collapsed inner rounds so verifier cost is $O(\sum_{n_k > 0} |R_k| + \log n_k)$ independent of loop/recursion depth).
2. **Typed Guarded Authoring & Whole-Book WP (`SemDsl` + `SemBookWP` Native in $M_0 \to L$):**
   - Regions are authored in $M_0$ with `ReaderT Mask` guarded effects (`sem_packed` bitfield layouts with automatic zero-padding traps and `[simp]` roundtrips, `sem_match_tag` exhaustive dispatch) and verified compositionally via `SemBWP` + `checkBookAnchors` (statically enforcing `cnt ≤ 2^depth` on frozen arena tables `[C-01]` and active row-0 anchoring on all chained/peeked regions `[H-02]`).
   - Two explicit execution regimes replace ad-hoc root checks: `PureDerivation` (existential pair/hash arena only, zero `pre_root` sponge overhead for pure logic/certificate books) and `RootTransition` (authenticated `pre_root → post_root` `Umem` transitions).
3. **CakeML `Pancake` & `HolMeta` OpenTheory Bridge:**
   - Imperative systems programs (`DragonsNet` framers/stores, zero-copy COSE/JWT/X.509/dCBOR parsers) compile through our verified `Pancake → L` region compiler (`Twist` vectorized RAM + structured $\theta$-loops) tied directly to upstream HOL4 `panSem` via `PanZk/HolMeta` (`0` axioms beyond primitive HOL rules, computable `HolToLeanBridge`).

---

## 2. "Animating the Ghosts": `ZkAurora` + Reflective Cuts Replacing Raw CIC Replay

In `dregg-winter-workshop`, `PanZk/ZkLean` (`SemVmBook.lean` `R_0..R_23`) proved that an in-circuit dependent kernel can hide private helpers/lemmas via $\zeta$-let bindings (`LeanExport.lean`) and activate all 24 regions uniformly (`smooth_bucket`). However, checking Lean 4's full CIC hit three walls:
1. `LeanExport` refused any theorem whose transitive cone touched `Classical.choice`, `Quot.sound`, or nested inductives—even though `ZkLean/SemVmBook.lean` (`admitStdAxiom`) already supported the three standard Lean axioms! (Enabling `admitStdAxiom` + `Nat` literal extensions in `LeanExport` keeps `PanZk/ZkLean` active as a registered `Judge` so zero existing Lean 4 theorems are ever stranded.)
2. Full-opening parent+child recursion (`fp-pcs.md`: 27.16 s child upgrade proof + 31.51 s parent `q31` opening guest) cost **15.4M parent committed words (58.67 s)**.
3. Meanwhile, replacing unary bit-induction with the in-VM `R_lrat_rup` reflective cut proved universal `∀ x : UInt64, u64_roundtrip x` in **`0.54 s – 0.83 s` (`4,227` activations, `0` hashes)**!

`dwwn` makes **Animating the Ghosts** fast and universal:
1. **Zero Axiom-Refusal Blockers:** Because `AuroraCore` isolates $M_s$ strictly below $G$, **100% of compiler, supercompiler, `SymbolicBisimUpTo`, and `Deriv` theorems are `choice`- and `Quot`-free by typing**—every real circuit/contract proof exports cleanly!
2. **`ZkAurora` (~30× Smaller Kernel Book via 12-Op `ABT(KernelOp)`):** Checks `AuroraCore`'s 12-operator second-order binding judgments (`Data⁺`, `Codata⁻`, `syntacticIsect`, native `Word64`, Controlled Unfolding trace hashes, [Foundations 01 §4.1](../foundations/01-polarized-adjoint-core.md)) with built-in **Reflective Judge Regions** (`R_lrat_rup`, `R_farkas`, `R_grobner`, `R_cc_eqsat`, `R_mbp_equiv`)—while directed 4-cells in `AuroraPoly` ([Archaeology 08 §2.1](../archaeology/08-polygraphic-3cells-and-cut-elimination.md)) compile raw constructive proofs into compact `CertCut` certificates inside the metatheory itself!
3. **Bidirectional Computation $\leftrightarrow$ Proof Feedback:** Because `ZkAurora` and user `Bushel` regions inhabit the same `SemBook` arena, an autonomous `Cell` can synthesize candidate `L` code or an angelic witness at runtime, verify its `ZkAurora` specification against the live arena handle, and execute it inside the same folded `DagPcd` receipt.

---

## 3. Permissionless Self-Upgrading & Self-Optimizing Contracts (`MetaBushel`)

Preserving the exact safety/liveness contract of `PanZk.Bushel.Meta`, `LiveUpgrade`, and `Dsig.Coalgebra.SymbolicBisimUpTo`:

- **Class-as-Object Fixed Point (`AssetId == BushelId ≠ vk`):** `MetaBushel` is an instance of itself (`meta_is_instance_of_itself`). Upgrading `MetaState.vk` never forks asset fungibility or instance identity (`vk_derived_id_forks`).
- **Four Mandatory Gates on `upgradeVk` and Permissionless `ratchetOptimize`:**
  1. **Floor Safety (`Refines newVk floorSpec`):** Every accepted trace of `newVk` satisfies the immutable genesis `floorSpec`.
  2. **Floor Liveness & Permanent Unilateral Exit (`FloorLive`):** Blocks `deadCode` (which refuses all calls, vacuously refining every safety spec while bricking funds!). Because forward simulation (`SymbolicBisimUpTo`) transports *safety* only, `FloorLive` requires an explicit **existential progress certificate** alongside permanent `floorSpec` exit callability (`unilateral_floor_exit_survives_any_upgrade`).
  3. **Two-Way Anti-Goodhart Feature & Continuation Preservation (`PreservesDefined oldVk newVk ∧ LiveParkedContinuations`):** When `AuthPolicy.openRatchet` (`ratchetMinDrop = some d`) allows *anyone without an admin key* to submit an optimization for an atomic bounty, `newVk` is pinned *between* `oldVk` and `floorSpec` (**both** `new ⊆ floor` safety *and* `old ⊆ new` defined-behavior simulation, blocking Goodhart feature-amputation!) while preserving parked `SoonSlot` resumptions (`LiveUpgrade.certified_change`).
  4. **Verified Circuit-Derived Cost Drop (`CostVector.measure(circuitOf newVk) + d ≤ CostVector.measure(circuitOf oldVk)`):** Computed deterministically from the key's `Hvk`-bound circuit descriptor rather than caller-supplied numbers or lookup-table stubs!
- **Two-Speed In-ZK Ratchet Verification:**
  - *99% Supercompiler / Schedule / Cut Ratchets:* Verified in **milliseconds** by replaying `Exact` + `Deriv.check` + `CostVector` fold + `Hvk(emit code') == newVk` directly (zero dependent proof search, zero Gödel/Löb `LobCost` by `svenvs` `recursive_mutual_optimization_is_unconditional`!).
  - *1% Algorithmic / State-Schema Refactors:* Verified via `ZkAurora` (`SymbolicBisimUpTo` + reflective cuts) with private discovery proofs hidden under $\zeta$-let bindings!

---

## 4. Object Inheritance, Unified `law`/`rule`/`want` Governance, and Polarity Schema Lenses

Synthesizing `DisplayedSelf.Mixin`, `Obend.{Spec.C4, Law.Inherit, Metatheory.LiveEvolutionAndLink, Repair.UpgradeEnvelope}`, and `delvetalk2` (`ObjectiveBendLaw.lean`) ([Archaeology 04 §4](../archaeology/04-delvetalk-and-live-images.md), [Archaeology 05 §3, §5](../archaeology/05-obend-clairvoyance-ltuo-and-evolution.md)):

1. **Acyclic Graded `Telescope`s + Ordered C4 MRO (Banning Equi-Recursive Row Graphs):**
   - `AuroraCore` bans Amadio–Cardelli equi-recursive row types (`obend`'s 133-file `astra/equirec` explosion over shadowed linear custody!). Objects combine `DisplayedSelf`'s acyclic graded dependent `Tele` (`fieldObligationCone` skipping clean proofs across mixin overrides) + polarized `OpenSuite.closeSuite` (`Codata⁻`) with `Obend.Spec.C4` ordered-parent diamond MRO and conjunctive parent-law attenuation carrying named `{by, reason}` blame (`inherited_never_widens`).
2. **One Decidable Loop-Free Clause Grammar (`law` / Stranger-Pays `rule` / State-Only `want`):**
   - **`law` (`[write]φ` + `amendable` anti-lockout metarule):** Per-turn safety predicate enforced alongside `FloorLive`; creation and `amend` reject any law that locks out future owner/governance amendment (`Tenure` `Law.ownerAmends`, autonomous object principal `@<id>`).
   - **`rule` (Post-Commit Stranger-Pays `ReactiveTrigger`):** Evaluated on post-commit state; follow-on deliveries placed by principal $P$ execute strictly under **$P$'s own `SpaceBank` and `(B, T)` `SchedCtx`**, never refusing, staling, or spending the writer's turn!
   - **`want` (Standing State-Only Affordance Beacon):** Kernel-proved history-free (`parsed_want_reads_as_it_stands`), projecting actionable `GatedAffordance`s in $O(\log n)$ via `SupportSheaf`.
3. **Asymmetric Schema Polarity & Lazy Per-Bucket Migration (`UpgradeEnvelope`):**
   - `.positiveData` payload schemas transport covariantly (preserving `unknownFieldsDigest` across proxies), whereas `.negativeAuthority` capability/caveat schemas enforce contravariant `mustUnderstand = true` preservation and injective `checkSumExhaustive` tag maps (`0` wildcard caveat drops!), with large `Umem` relations migrating lazily per bucket via Hofmann–Pierce–Wagner `SymmetricEditLens` (`lazyUpgrade_obs_eq_eagerUpgrade`).
