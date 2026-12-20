# 05 — Universal Composability, Cryptographic Agility, Open-World Pluralism, and Non-Stop Evolution

**Position in stack:** Compositional straight-line QROM security semantics, `⟦τ⟧`-linked cryptographic agility and assumption cones, plural ordering-domain sheaf gluing, and unspoofable `evalSem`-bound live evolution (`L1d`).  
**Connects to:** [Normative Architecture](../ARCHITECTURE.md) · [Engineering WorkDAG](../WORKDAG.toml) · [01 — Polarized Adjoint Core](01-polarized-adjoint-core.md) · [02 — SkewRig & Bunched Contexts](02-skewrig-fip-and-memory.md) · [04 — Polygraphs, Double Category & Judges](04-arrows-refinement-and-judges.md) · [Proof Machine 02 — Oracle Algebra](../proof-machine/02-oracle-algebra-and-hiding.md) · [Semantic OS 01 — SemVm & ZkAurora](../semantic-os/01-panzk-semvm-and-zklean.md) · [Semantic OS 03 — Soonvars & Portals](../semantic-os/03-open-world-soonvars-and-portals.md) · [Archaeology 04 — Live Images](../archaeology/04-delvetalk-and-live-images.md) · [Archaeology 06 — Constructive Knowledge & Svenvs](../archaeology/06-breadstuffs-minidregg-svenvs-and-provers.md) · [Archaeology 18 — Proof Cold Water & External Specs](../archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md)

---

## 1. Why Closed-World Standalone & Rewinding Proofs Fail Deployed Systems

Standalone game-based proofs (`EUF-CMA`, isolated `HVZK`) and coordinate-wise rewinding arguments break as soon as a system operates in an **open world** over decades:

1. **Concurrent Interleaving, QROM No-Cloning, & Rewinding Failure:** Real adversaries interleave threshold signing rounds, `CoReceipt` half-turns, `EpochPIR` queries, and cross-chain adaptor PTLC legs adaptively across $t < N$ corrupted seats. Multi-branch rewinding extractors (such as `SuperNeo`'s $76^D$ CWSS tree or `Akita`'s $2^{42.6}$ tree, audited in [Archaeology 18](../archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md)) fail under arbitrary concurrent UC session interleaving *and* fail against quantum random-oracle (`QROM`) superposition queries. **Every normative PCS and PIOP in Aurora is therefore 100% straight-line extractable and straight-line simulatable without rewinding.**
2. **Shared Physical & Algebraic State:** Sub-protocols share random oracles (Keccak/TurboSHAKE sponges), monotonic `BeltLatch` hardware counters, 16-ary `UmemView` capability trees, and `TensorZoda` DA codewords. In flat state-separated frameworks, proving footprint disjointness across composed packages creates a quadratic wall of manual lemmas.
3. **Cryptographic Aging & Hardware Shifts:** Over a 10–30 year horizon, digest floors, QROM budgets, and hardware field instructions evolve (e.g., `GFNI`/`VPCLMUL`, EIP-8288 `MULFIELD`). Hardwiring one ring or KEM directly into upper protocol logic forces flag-day forks.
4. **Zero Global Maintenance Window & Upgrade-Spoofing Risks:** Live `Lair`s, peer `CapTP` channels, Solana slots, and Ethereum vaults cannot halt globally to drain parked continuations—and naive upgrade gates that decouple a bundle's cost measurement from its executable transition semantics invite empty-bundle cost spoofing.

---

## 2. Straight-Line Open-World Universal Composability in `K ⇄ G`

### 2.1 Open Cryptographic Packages as Polarized Bunched `K`-Modules

In `AuroraCore`, an open interactive protocol package or ideal functionality $\Pi$ is a **polarized `K`-module** typed over two-zone bunched contexts $(\Phi \mathbin{;} \Delta)$ using 3-index relational splitting (`SplitView`, `SplitCtx` in [`Aurora/Core/BunchedUmem.lean`](../Aurora/Core/BunchedUmem.lean)):

$$\Pi \;:\; \Phi_{\text{ro}} \mathbin{;} \Delta_{\text{priv}} \;\mid\; \mathcal{I}_{\text{import}}^+ \;\vdash_K\; \mathcal{I}_{\text{export}}^- \;\parallel\; \mathcal{I}_{\text{adv}}^-$$

- **Negative Export & Adversary Ports ($\mathcal{I}_{\text{export}}^- \parallel \mathcal{I}_{\text{adv}}^-$):** Co-dependent demand interfaces answering adaptive environment queries ($\mathcal{Z}$) and rushing adversary/simulator actions (network scheduling, `isDoitSafe` / `IsaCt` leakage observations, and adaptive $(t, N)$ seat corruption with sticky `WalLatchState.poisoned` quarantine).
- **Positive Import Ports ($\mathcal{I}_{\text{import}}^+$):** Hybrid sub-functionalities ($\mathcal{F}_{\text{RO}}^{\text{QROM}}$, $\mathcal{F}_{\text{Clock}}^{2\delta}$, $\mathcal{F}_{\text{Anchor}}[d]$, $\mathcal{F}_{\text{KeyMesh}}^{(t, N)}$) evaluated over lazy rational cylinder spaces (`FinProb_ℚ` `Alloc`, `#verify_executable` extractors paired with `#verify_soundness` $G$-mode bounds).
- **Automatic State Separation via 3-Index Spatial Bunching ($\Delta_1 \ast \Delta_2$):** Composing $\Pi_1$ (owning $\Delta_1$) and $\Pi_2$ (owning $\Delta_2$) in parallel ($\Pi_1 \otimes \Pi_2$) enforces disjoint exclusive cells, disjoint `SealC` / `OpeningShipped` mask pads, and disjoint `BeltLatch` state automatically via `SplitView Δ Δ₁ Δ₂`, while sharing immutable `.roSensory` parameters in $\Phi$ (`roSensory_idempotent`) with **zero manual `Disjoint` lemmas**.
- **Arbitrary Concurrent Interleaving via Polarized `System D` Cut:** Linking $\rho$ to $\pi$ along $\mathcal{I}$ ($\rho \circ_{\mathcal{I}} \pi$) is polarized `System D` cut $\langle \pi \mid \mathcal{I} : - \mid \rho \rangle$, suspending and resuming mid-round coroutines across `SoonSlot` frames under arbitrary $\mathcal{Z}$-scheduling.

### 2.2 UC Emulation as Assumption-Graded 2-Cells & `Type`-Valued 3-Cell Reductions

UC emulation is a graded horizontal morphism:

$$\Pi_{\text{real}} \;\Longrightarrow^{\text{UC}}_{\big(\epsilon(Q),\; \mathcal{A}_{\text{cone}},\; \mathcal{C}_{(t, N)}\big)}\; \mathcal{S} \circ_{\mathcal{I}_{\text{sim}}} \mathcal{F}_{\text{ideal}}$$

indexed by:
1. **Concrete Rational Advantage Functional $\epsilon(Q)$** over query budgets $Q = (Q_{\text{ro}}, Q_{\text{sess}}, Q_{\text{corrupt}}, Q_{\text{dec}})$ (never asymptotic `negl(λ)`);
2. **Content-Hashed Assumption Cone $\mathcal{A}_{\text{cone}}$** (`SpongeIndiff`, `SaltedMerkleQROM_384` `[CDHZ25]`, `MLWE_FIPS203`, `JohnsonLinear` `[DKT26]`, `AffineCombiner` `[CWYZ26]`);
3. **General $(t, N)$ Quorum & Diversity Structure $\mathcal{C}_{(t, N)}$** across operators, hardware vendors, and jurisdictions.

Because 3-cell game-hops live in **`Type`** (`#verify_executable` simulator/extractor components paired with `#verify_soundness` advantage inequalities), distinct reduction proofs $\Theta_1 \neq \Theta_2$ carry distinct computable straight-line simulators $\mathcal{S}_i$ and distinct concrete bounds $\epsilon_i(Q)$, while 4-cells rewrite loose hybrid reductions into tighter multi-instance bounds without altering protocol code.

```
         Real World                                     Ideal World
  ┌────────────────────────┐                     ┌────────────────────────┐
  │  Environment Z (in K)  │                     │  Environment Z (in K)  │
  └───┬────────────────┬───┘                     └───┬────────────────┬───┘
      │ I_export^-     │ I_adv^-                     │ I_export^-     │ I_adv^-
      ▼                ▼                             ▼                ▼
  ┌────────────────────────┐   UC 2-Cell (ε, A)  ┌───────────┐  ┌─────────────┐
  │  Protocol Π_real       │ ══════════════════► │ Ideal F   │◄─┤ Simulator S │
  │  SplitView Δ Δ_1 Δ_2   │   Type 3-Cell Hops  │ (Φ ; Δ_F) │  │ StraightLine│
  └───────────┬────────────┘                     └───────────┘  └─────────────┘
              │ I_import^+ (System D Cut)
              ▼
  ┌────────────────────────┐
  │  Hybrid Sub-Func F_sub │
  └────────────────────────┘
```

### 2.3 Hypermechanized Proofs (`AuroraProb` + `AuroraOwl` + `AuroraChoreo`)

1. **`AuroraProb` (`0 Classical.choice` on `FinProb_ℚ` `Alloc`):** Compares packages with unequal internal coin counts ($|D_1| \neq |D_2|$) and collapses multi-thousand-line HVZK proofs (`OpeningShipped` `UniformPlan` involutive shift + `SealC` 2-eq product check + char-2 Hilbert-90 1-square mask) to concise `pprob_wander` one-time-pad frame derivations (`0` total-variation defect, `0` witness-dependent retry-timing leak).
2. **`AuroraOwl`:** Typechecks recursive KDF ratchets, $(t, N)$ threshold joins, phase-monotonic `phase : Nat` key opening, and `FIPGrade.uniq` in-place key zeroization directly into concrete rational QROM UC 3-cells.
3. **`AuroraChoreo`:** Projects one global choreography (`C.toPublic`) into the Prover, $(t, N)$ `Cut-the-Hash` seats (`OpenPermit` `SD = 0` pre-open barrier), `@PublicDA` `CoReceipt` half-turns, and multi-target `Shell + VOp` receivers.

---

## 3. Cryptographic Agility & Verified External Primitive Reuse

### 3.1 Sealed `WhereStatic` Roles & Semantic `⟦τ⟧` ABI Linking

No upper actor, `Bushel` contract, or OS service hardcodes raw sponge permutations, field limbs, or curve coordinates. Every cryptographic role is an opaque Controlled-Unfolding `WhereStatic` signature backed by `0 sorry` Lean 4 specifications and verified native `⟦τ⟧` FFI kernels ([Archaeology 18 §3](../archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md)):

| Sealed Role Signature | Normative Verified Instances (`AGPL-3.0`-Compatible) | Agile Drop-In & External Reuse Path |
|---|---|---|
| `SpongeOracle<λ>` | `TurboSHAKE256` / `KeccakP1600` (`formosa-libjade` `Spectre-sct` AVX2, `s2n-bignum` ARM64, in-house `Keccak4x` & GPU `duplex_round.comp`) | Conformance-checked against `Verified-zkEVM/hash-specs` & `Blake3.lean`; wide-digest QROM profiles |
| `DigestTree<w>` | `Digest48` / `Digest50` (`384–400b`, clearing `128b` `[CDHZ25]` salted-Merkle QROM at $Q = 2^{64}$); `Digest32` (`JortsKeccak256` / Cancun split) | `Digest64` (`512b`, `170b+` QROM floor) |
| `StraightLinePcs<λ>` | `BinPcs` `[CWYZ26]` over `GF(2^192)` (`Ext3`, `4.0 ns/mul`), `WHIR` + `LiftWHIR` (`[DKT26]` proven Johnson, `1.1 ms` verify), `TensorZoda` Stage-0 unified roots, `SealC` + `OpeningShipped` (`UniformPlan`) | Native EIP-8288 `MULFIELD` `PrefixBinPcs`; `CompPoly` (`NTTFast.Packed`, `Mont64x4`) & `ArkLib` `[CWYZ26]`/`[DKT26]` theorems *(optional non-TCB `Akita` strictly behind `AllowLatticeTransport`)* |
| `PqKemAndSig<λ>` | FIPS 203 `ML-KEM` & FIPS 204 `ML-DSA` (`formosa-libjade` `sct` x86-64, `s2n-bignum` HOL Light `.o` x86-64/ARM64, `libcrux` `[verified]`), `JortsKeccak256` (`84,957 CU` 1-TX Solana) | `StealthKem`, `MultiRecipientKem(S)`, `ThresholdWitnessKem`, `CuckooRbe`, McEliece/HQC hybrids |
| `ThresholdCustody(t, N)` | `Cut-the-Hash` (`0.87 ms` 3-of-4 / `1.0 ms` 2-of-3 with `OpenPermit` `SD = 0` abort barrier), rank-scaled $\kappa \ge 2$ Module-LWE HSS | Next-gen stateless hash & lattice $(t, N)$ threshold suites |

Because `Aurora/Gate/NoScar.lean` and Controlled Unfolding record transitive constant and assumption cones, querying any declaration reports its exact $\mathcal{A}_{\text{cone}}$, two-gate `#verify_executable` / `#verify_soundness` status, module-rank guard ($\kappa \ge 2$ against smooth-conductor tower filtrations, `ePrint 2026/3208`), and concrete QROM bit floor $\lambda_{\text{min}}(Q)$ (including the `FieldWidth` single-coin batch floor and 256-bit `[CDHZ25]` QROM cliff).

### 3.2 Rolling Multi-Epoch Cryptographic Migration (`SuiteDirectory`)

1. **Append-Only `SuiteDirectory` & Forever-Valid `FloorLive` Exit:** Every `Spine` root maps `suite_id : UInt16` $\mapsto$ `(accepted_vk_set, active_mint_window, exit_status)`, closing new mints after `sunset_era` while preserving unilateral withdrawal/migration (preventing single-slot migrator blinding lock-in).
2. **Zero-Leak In-Circuit `ReanchorProof`:** Spends an old `Suite_e` note/cell and mints the identical conserved state into `Suite_{e+1}` under `OpeningShipped` + `SealC` boundary hiding (`0` value, owner, or linkability leakage).

---

## 4. Open-World Pluralism: Sheaf-of-Verifiers Over Escapable Ordering Domains

Aurora models the open world as a **site of plural, mutually distrusting `OrderingDomain`s** glued by constructive proof-carrying portals:

1. **Minimal `BeltLatch` & 4-`Anchorcall` Domains (`Aurora/OS/Kernel.lean`):** An `OrderingDomain` $d \in \mathcal{D}$ may be a solo laptop `Lair` (`BeltLatch` tracking `(lairId, seq, head)` with **2-header self-proving equivocation detection** `detectEquivocation_never_slashes_honest` and signed `DeltaVec` conservation), a peer `CapTP` channel, a coordination-free `@confluent` `Grove` mesh, or a public L1 anchor (Ethereum `Jaune` / Solana `trjitt`).
2. **Choice-Free Sheaf Gluing (`DataCover`, `#verify_executable`):** Each domain $d$ verifies only its local 16-ary `UmemView` section (framing foreign subtrees as `.hole` / 48-byte `blind(h)` digests). Across pairwise overlap portals $U_d \cap U_{d'}$ (adaptor PTLCs, light-client headers, or `CoReceipt` `DeltaVec` conservation ports $\delta_d + \delta_{d'} = 0$), compatible local `DerivDag` / `ZkAurora` receipts amalgamate to multi-domain conservation and capability non-amplification (`AmpClosed`) with **`0` global state tree and `0` global coordinator**.
3. **Blast-Radius Escrow Caps & Unilateral `FloorLive` Walk-Away:** Per-domain `domain_escrow[d', asset] >= 0` caps foreign-domain compromise strictly to bridged escrow (`key_leak_contained`), while public `TensorZoda` DA recovery + $2\delta$-skew-safe `ClockWheel` timeouts guarantee unilateral L1 exit or home-domain migration without relayer custody.

---

## 5. Non-Stop Evolution & The Unspoofable `evalSem`-Bound `RatchetGate` (`Aurora/OS/Kernel.lean`)

Earlier upgrade prototypes allowed an upgrade proposal to supply a transition relation separately from the term whose cost was measured—creating an **empty-bundle cost-spoofing vulnerability** where a trivial `0`-cost term could pass the budget check for an expensive or divergent state machine.

`Aurora/OS/Kernel.lean` closes this class of bugs structurally in **`RatchetGate`**:
- **`UpgradeBundle` Defines Its Semantics as `evalSem bundle.term` (`spoofed_measure_impossible`):** An `UpgradeBundle` carries one typed multi-sorted `Aurora/Core/Syntax.lean` `bundle.term`. Its operational transition relation *is* `evalSem bundle.term`, and its execution/circuit budgets *are* `costDynamicWcet bundle.term` and `costStaticCircuit bundle.term`—making cost/semantics decoupling impossible by construction.
- **Two-Way Simulation Sandwich & `FloorLive` Preservation:** `RatchetGate` admits an upgrade only upon checking a `Type`-valued **`BidirectionalRatchetCert`** (`bidirectional_ratchet_sandwiches_traces`, forward refinement + backward floor simulation) paired with **`FloorLiveCert`** (`ratchet_trace_preserves_floor_and_exit`) and linear `SoonSlot` continuation migration (`migrateResumption : Resp_old ⊸ Resp_new` for `hasExcl P_held = true` `1`-shot resumptions).

| Evolution Tier | What Changes Live | Certificate Checked by `aurorac-micro` / `ZkAurora` | Gödel / Löb Trust Cost (`LobCost`) | Live State & Parked `SoonSlot` Impact |
|---|---|---|---|---|
| **Tier 1 — Supercompiler & Schedule Ratchet (`RatchetGate`)** | `System D` `shiftCommit`/`shiftPullback` cuts, `SlottedCert3` rewrites, `MBP`/PCS schedule, native SIMD turtle | `BidirectionalRatchetCert` + `FloorLiveCert` over `evalSem bundle.term` + strict `CostVector`/`WCET` improvement | **`L = []` (`0` Löb cost)** | **Zero:** State & parked `SoonSlot` frames transport in place; `spoofed_measure_impossible`. |
| **Tier 2 — Mixin Feature & Schema Upgrade (`upgradeVk`)** | Actor methods, `UmemView` schema $S_{\text{old}} \to S_{\text{new}}$, `law`/`rule`/`want` operators | Dirty `fieldObligationCone` `DerivDag` + `BidirectionalRatchetCert` + `FloorLiveCert` + `migrateResumption` | **`L = []` (`0` Löb cost)** Verified inside fixed `ZkAurora`. | **Zero aborts:** `migrateResumption` adapts `1`-shot `SoonSlot` frames; Sans-IO DMA leases finish uninterrupted. |
| **Tier 3 — New Schematic Rule or `JudgeSpec` (`extendGate`)** | Registering a new `RuleSchema` or `JudgeSpec` (`R_mbp_equiv`, `Suite_{e+1}` verifier) | `#verify_executable` checker + `JudgeSpec` (`mono`, `trust_mono`, `sound`, `bindsClaim`, `inhabited_good`, `planted_bad`) | **`L = []` (`0` new trust base when compiled via verified `L`)** | **Zero:** Immediately active in `checkDerivDag` across `aurorac-micro` and `ZkAurora`. |
| **Tier 4 — Foundational / Silicon Root Extension (`Genealogy.succeed`)** | Enrolling a new logical axiom or physical hardware/threshold root of trust | Preserves genesis `bedrock` `CamHandle` floors, proves `revert_admitted`, declares `L = G'.basis \ G.basis` | **Explicit `LobCost(L)`** (`lob_cost_necessary`) committed in `iface_hash`. | Non-coercive opt-in: peers refusing `LobCost(L)` retain unconditional `FloorLive` exit under the prior floor. |

### The Anti-Ossification Law

Combining **Tiers 1–3 (`LobCost = []`, `evalSem`-bound `RatchetGate`)** with **Tier 4 (`LobCost` sharpness + `FloorLive`)** guarantees both **zero ossification** (humans and AI workers can upgrade schedules, proof schemes, cryptographic suites, and resident `< 150 KB` compilers in milliseconds) and **zero rug-pulls** (immutable `CamHandle` floor digests, `AmpClosed` capabilities, `FIPGrade.linExact` obligation conservation, and `ratchet_trace_preserves_floor_and_exit` make custody confiscation or silent trust escalation impossible).
