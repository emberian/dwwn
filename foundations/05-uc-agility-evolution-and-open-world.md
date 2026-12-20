# 05 — Universal Composability, Cryptographic Agility, Open-World Pluralism, and Non-Stop Evolution

**Position in stack:** Compositional open-world security semantics, cryptographic assumption cones and rolling primitive migration, plural ordering-domain sheaf gluing, and live non-quiescent system evolution (`L1d`).  
**Connects to:** [01 — Polarized Adjoint Core](01-polarized-adjoint-core.md) · [02 — SkewRig & Bunched Contexts](02-skewrig-fip-and-memory.md) · [04 — Arrows, Double Category & Judges](04-arrows-refinement-and-judges.md) · [Proof Machine 02 — Oracle Algebra](../proof-machine/02-oracle-algebra-and-hiding.md) · [Semantic OS 01 — MetaBushel & ZkAurora](../semantic-os/01-panzk-semvm-and-zklean.md) · [Semantic OS 03 — Soonvars & Portals](../semantic-os/03-open-world-soonvars-and-portals.md) · [Archaeology 04 — Live Images](../archaeology/04-delvetalk-and-live-images.md) · [Archaeology 06 — Constructive Knowledge & Svenvs](../archaeology/06-breadstuffs-minidregg-svenvs-and-provers.md)

---

## 1. Why Closed-World Standalone Proofs Fail Real Deployed Systems

Standalone game-based proofs (`EUF-CMA`, standalone `HVZK`, or isolated transition invariants) break the moment a system operates in an **open world** over decades:

1. **Arbitrary Concurrent Interleaving & Rushing Adversaries:** An attacker does not wait for session $s_1$ to finish before opening session $s_2$; they interleave threshold signing rounds, `CoReceipt` partial fills, `EpochPIR` queries, and cross-chain `Ring71` PTLC legs adaptively while controlling network delivery order and corrupting up to $t < N$ diverse seats.
2. **Shared Physical & Algebraic State:** Sub-protocols share random oracles (Keccak/TurboSHAKE sponges), hardware monotonic counters (`BeltLatch` / `WalLatchState`), `PrefixUmem` subtrees, and public `TensorZoda` DA strips. In ordinary state-separated proof frameworks (such as SSPROVE), proving state disjointness across dozens of composed packages generates a quadratic wall of manual footprint lemmas.
3. **Cryptographic Aging & Hardware Shifts:** Over a 10–30 year horizon, hash security targets move (e.g., 128-bit $\to$ 160-bit collision resistance, post-quantum QROM bounds), new EVM/ISA opcodes appear (e.g., native 192-bit/binary field instructions), or an algebraic assumption weakens. Hardwiring one field, sponge width, or KEM directly into upper protocol logic forces catastrophic flag-day forks.
4. **No Single Sovereign Ledger or Quiescent Maintenance Window:** Inhabitants span private laptop `Lair`s, peer-to-peer `CapTP` channels, Solana slots, Ethereum L1 vaults, and hardware enclaves—none of which can halt the planet to upgrade schemas or drain parked asynchronous continuations.

`dwwn` solves all four inside **one** typed architecture by lifting Universal Composability (UC), cryptographic agility, plural-domain sheaf gluing, and non-stop evolution directly into `AuroraCore`'s polarized bunched polygraph.

---

## 2. Open-World Universal Composability in `K ⇄ G` (Zero-Boilerplate Bunched State Separation)

### 2.1 Closing the Two Gaps in Existing Constructive Package Engines

`Qsag.Oracle.ProbPkgBridge` and `Qsag.Exec.InteractiveUcEngine` established 100% `Classical.choice`-free rational game-hopping (`advDist_eq_zero_of_coin_perm`, `bad_event_fundamental_lemma`, `ProbPkg.multiSession_hybrid`, `WalLatchState` crash-idempotent quarantine), but hit two structural ceilings:
- `ProbPkg n I E σ` drew one eager fixed-cardinality coin `ω : Fin n` up front, complicating reductions between real and ideal packages with different internal coin-tape lengths;
- `InteractiveUcEngine.uc_transitive_composition` composed transcripts under post-processing after sessions ran to completion, rather than arbitrary mid-round environment interleaving, while state disjointness between composed packages had to be tracked extrinsically.

### 2.2 Open Cryptographic Packages as Polarized Bunched `K`-Modules

In `AuroraCore`, an open interactive protocol package or ideal functionality $\Pi$ is a first-class **polarized `K`-module** typed over our two-zone bunched guarded-radix context $(\Phi \mathbin{;} \Delta)$ ([Archaeology 02 §4](../archaeology/02-displayed-self-fip-functorial-mixins.md)):

$$\Pi \;:\; \Phi_{\text{ro}} \mathbin{;} \Delta_{\text{priv}} \;\mid\; \mathcal{I}_{\text{import}}^+ \;\vdash_K\; \mathcal{I}_{\text{export}}^- \;\parallel\; \mathcal{I}_{\text{adv}}^-$$

- **Negative Export & Adversary Ports ($\mathcal{I}_{\text{export}}^- \parallel \mathcal{I}_{\text{adv}}^-$):** Co-dependent demand interfaces (`CoTele`) answering adaptive queries from the calling environment $\mathcal{Z}$ ($\mathcal{I}_{\text{export}}^-$) and from the rushing adversary / simulator ($\mathcal{I}_{\text{adv}}^-$: network scheduling, leakage traces from `IsaCt`, adaptive seat corruption up to threshold $t$ of $N$ with sticky `WalLatchState.poisoned` quarantine).
- **Positive Import Ports ($\mathcal{I}_{\text{import}}^+$):** Hybrid sub-functionalities invoked by $\Pi$ ($\mathcal{F}_{\text{RO}}^{\text{QROM}}$, $\mathcal{F}_{\text{Clock}}^{2\delta}$, $\mathcal{F}_{\text{Anchor}}[d]$, $\mathcal{F}_{\text{KeyMesh}}^{(t, N)}$), typed with per-step lazy coin trees `CoinTree` evaluated under exact cross-cardinality rational expectation `RatBound` (`0 Classical.choice`).
- **Automatic State Separation via Spatial Bunching ($\Delta_1 \ast \Delta_2$):**
  When two packages $\Pi_1$ (owning $\Delta_1$) and $\Pi_2$ (owning $\Delta_2$) compose horizontally in parallel ($\Pi_1 \otimes \Pi_2$), typing in $(\Phi \mathbin{;} \Delta_1 \ast \Delta_2)$ **automatically enforces disjoint private memory, disjoint `PadSlot` / mask-tape cursors, and disjoint `WalLatchState` latches** while allowing shared read-only `!roShoutPage` parameters in $\Phi$! Zero manual SSPROVE `Disjoint` lemmas are ever written.
- **Arbitrary Concurrent Interleaving via Polarized `System D` Cut:**
  Linking an outer protocol $\rho$ to a sub-protocol $\pi$ along $\mathcal{I}$ ($\rho \circ_{\mathcal{I}} \pi$) is literally **polarized `System D` cut** $\langle \pi \mid \mathcal{I} : - \mid \rho \rangle$, suspending and resuming mid-round coroutines across `SoonSlot` frames under any adaptive $\mathcal{Z}$-interleaving.

### 2.3 UC Emulation as Assumption-Graded 2-Cells and Game-Hops as Proof-Relevant 3-Cells

Inside `AuroraCore`'s untruncated globular $(\omega, \omega)$-polygraph, **UC emulation** is a graded horizontal arrow in mode $G$:

$$\Pi_{\text{real}} \;\Longrightarrow^{\text{UC}}_{\big(\epsilon(Q),\; \mathcal{A}_{\text{cone}},\; \mathcal{C}_{(t, N)}\big)}\; \mathcal{S} \circ_{\mathcal{I}_{\text{sim}}} \mathcal{F}_{\text{ideal}}$$

indexed by three explicit, machine-checked quantities:
1. **Concrete Advantage Functional $\epsilon(Q)$:** Exact rational function of the distinguisher's query budget $Q = (Q_{\text{ro}}, Q_{\text{sess}}, Q_{\text{corrupt}}, Q_{\text{dec}})$—never hidden behind asymptotic `negl(λ)`.
2. **Content-Hashed Cryptographic Assumption Cone $\mathcal{A}_{\text{cone}}$:** Finite set of canonical `AuroraCAM` assumption digests (e.g., `SpongeIndiff(Keccak-f1600, r=1088, c=512)`, `MLWE(m=512, κ=4, q=3329)`, `CycloModLWE(m, H, q, κ ≥ 2)`, `ProximityMCA(GF2_192, rho=1/8)`).
3. **Fault & Diversity Structure $\mathcal{C}_{(t, N)}$:** Parameterized over general $(t, N)$ quorum families with explicit operator, hardware-vendor, and jurisdiction diversity predicates (never hardcoded `"2-of-3"`).

**Why Proof-Relevance Matters Here Too:** Two different UC reduction proofs $\Theta_1, \Theta_2$ between $\Pi_{\text{real}}$ and $\mathcal{S} \circ \mathcal{F}_{\text{ideal}}$ are **distinct 3-cells** carrying distinct concrete extractors/simulators $\mathcal{S}_i$ and distinct tightness bounds $\epsilon_1(Q)$ vs. $\epsilon_2(Q)$ (e.g. a naive hybrid incurring $Q_{\text{sess}} \cdot \epsilon$ vs. a multi-instance random-self-reducibility 3-cell achieving tight $\epsilon + 2^{-\lambda}$!). Rewriting a loose security proof into a tighter security proof is a **directed 4-cell** that shrinks field widths and proof bytes across the compiled stack without changing a line of protocol semantics.

```
         Real World                                     Ideal World
  ┌────────────────────────┐                     ┌────────────────────────┐
  │  Environment Z (in K)  │                     │  Environment Z (in K)  │
  └───┬────────────────┬───┘                     └───┬────────────────┬───┘
      │ I_export^-     │ I_adv^-                     │ I_export^-     │ I_adv^-
      ▼                ▼                             ▼                ▼
  ┌────────────────────────┐   UC 2-Cell (ε, A)  ┌───────────┐  ┌─────────────┐
  │  Protocol Π_real       │ ══════════════════► │ Ideal F   │◄─┤ Simulator S │
  │  (Φ ; Δ_1 * Δ_2)       │   3-Cells = Hops    │ (Φ ; Δ_F) │  │ (in G / L)  │
  └───────────┬────────────┘                     └───────────┘  └─────────────┘
              │ I_import^+ (System D Cut)
              ▼
  ┌────────────────────────┐
  │  Hybrid Sub-Func F_sub │
  └────────────────────────┘
```

### 2.4 Compositional Payoff & Hypermechanization (`AuroraProb` + `AuroraOwl` + `AuroraChoreo`)

By `ProbPkg.link_congr` lifted over polarized `K`-cuts and bunched separation $\Delta_{\rho} \ast \Delta_{\pi}$:
$$\frac{\pi \;\Longrightarrow^{\text{UC}}_{(\epsilon_\pi, \mathcal{A}_\pi)}\; \mathcal{S}_\pi \circ \mathcal{F}_{\text{sub}} \qquad \rho[\mathcal{F}_{\text{sub}}] \;\Longrightarrow^{\text{UC}}_{(\epsilon_\rho, \mathcal{A}_\rho)}\; \mathcal{S}_\rho \circ \mathcal{F}_{\text{top}}}{\rho[\pi] \;\Longrightarrow^{\text{UC}}_{\big(\epsilon_\rho(Q) + \epsilon_\pi(\mathsf{budget}_\rho(Q)),\; \mathcal{A}_\rho \cup \mathcal{A}_\pi\big)}\; (\mathcal{S}_\rho \circ \mathcal{S}_\pi) \circ \mathcal{F}_{\text{top}}}$$

Crucially, `dwwn` eliminates manual `Fin n` `finProdJoin` random-tape bijections and handwritten multi-party state-machine proofs via three Lean 4.37+ hypermechanization engines ([Archaeology 12](../archaeology/12-probabilistic-bunched-logic-and-owl-crypto.md), [Archaeology 13](../archaeology/13-choreographic-epp-and-late2026-zk-frontier.md)):
1. **`AuroraProb` (Constructive Fibered Probabilistic Bunched Separation Logic, `0 Classical.choice`):** Instantiates Simpson LIP finite rational cylinder spaces `FinProb_ℚ` + lazy `Alloc` presheaves (comparing packages with *different* internal coin counts $|D_1| \neq |D_2|$!), `Amaryllis` per-outcome `UmemPcm` resources + PFP updates, `Bluebell` joint conditioning $\mathbf{C}_\mu$, and `Eris` rational error credits `↯(ε)` (`↯(1) ⊢ False`) atop `Iris-Lean`'s 27×-faster framing—collapsing 6,697 lines of HVZK (`UniformZkWholeProofHvzk`/`OpeningMask`/`VEIL`) to a **5-line `pprob_wander` one-time-pad frame proof**!
2. **`AuroraOwl` (Millisecond Typechecked Computational & Ratchet Security):** Embeds `Signal-Owl` (`ePrint 2026/3014`) recursive KDF scopes (`rec kdf⟨i⟩`), `(t, N)` threshold quorum joins, phase-monotonic `ℓ @ phase` key opening (`pqtlsn` Mode 2!), physical `SkewRig` `uniq` in-place key zeroization, and zero-Z3 `Dsig.Horn`/`R_lrat_rup`/`R_farkas` `CertCut`s—elaborating well-typed protocols automatically into concrete rational QROM UC 3-cells and `IsaCt`-verified native code!
3. **`AuroraChoreo` (Mode- & Secrecy-Indexed Multi-Party Endpoint Projection `EPP`):** Fuses `ArkLib/Choreo` zero-cast mode/public-projection indexing with `Mech` (`arXiv:2607.15174`) computable `FinFun` full-merge `⊔`, projecting **one** global choreography into the Prover, $N$ `(t, N)` Seats, offline `@PublicDA` `PendingForm`, 6-target `L_SkewRig` Receiver, and Ghost `toCentral` with automatic deadlock-freedom and `OpenPermit` pre-open zero-leakage!

Upper protocols (shielded swaps, `Authmesh` capability delegation, confidential inference, `Public Operatorless Agent` governance) instantiate `PanZk.Bushel.{IdealVatWorld, RefinementContract}`'s algebraic `IntegrityCarriers` and `HidingCarriers` directly from `AuroraProb` / `ProbPkg` advantage bounds—proving distributed actor protocols secure **once** against ideal functionalities $\mathcal{F}_{\text{Pool}}$, $\mathcal{F}_{\text{CapMesh}}$, $\mathcal{F}_{\text{BlindInfer}}$, and $\mathcal{F}_{\text{NIZK}}$, completely decoupled from whether the underlying PCS uses `GF(2^192)` `BinPcs`, `Fp61` `WHIR-Keccak`, or parametric `LatticeFold(m, H, Q, κ)`!

---

## 3. Cryptographic Agility Without Flag Days

### 3.1 Sealed Cryptographic Signatures & `Slot` Assumption-Invalidation Cones

In `dwwn`, no application, `Bushel` class, or `SemVm` book ever hardcodes raw sponge permutations, curve coordinates, or lattice moduli in its interface. Every cryptographic primitive role is an **opaque-by-default Controlled-Unfolding `WhereStatic` module** ([Archaeology 02 §3.3](../archaeology/02-displayed-self-fip-functorial-mixins.md), [Archaeology 03 §4.4](../archaeology/03-displayed-self-surface-and-self-hosting.md)):

| Sealed Role Signature | Realized Instances Today | Future Drop-In Agile Slots |
|---|---|---|
| `SpongeOracle<λ>` | `KeccakP1600_12` (192b/128b-QROM), `Keccak256` (EVM parity), `TurboSHAKE256` | 160-bit/192-bit-QROM wide-sponge profiles, hardware SHA3/AES-subspace sponges |
| `DigestTree<w>` | `Digest48` (`6 × Word64`, 192b classical / 128b QROM collision floor) | `Digest64` (`8 × Word64`, 256b classical / 170b QROM floor) |
| `PcsAndPiop<λ>` | `BinPcs192` + `JointOpening`, `WhirKeccakFp61`, `LatticeFold(m, H, Q, κ)` | Native EIP-8288 192-bit `MULFIELD` `leanPCS`, post-quantum code-switching rings |
| `PqKemAndRbe<λ>` | `ML-KEM-1024` (`StealthKem`, `MultiRecipientKem(S)`), `ThresholdWitnessKem`, `CuckooRbe` | Classic McEliece / HQC / lattice CP-ABE suites |
| `ThresholdCustody(t, N)` | `Cut-the-Hash` Hypertree + $(t, N)$ Silent-PCG MPC, Module-LWE HSS | Next-gen stateless hash/lattice $(t, N)$ threshold suites |

Because Lean-4.37+-hosted `AuroraCore` records every declaration's content-hashed `axiom_cone_hashes` and `Obend.Slot.read_blocked_exact` dependency trace:
- Querying the assumption-cone inspector on any live `Bushel` class, chain contract, or `Lair` binary outputs its **exact transitive cryptographic assumption cone $\mathcal{A}_{\text{cone}}$, module-rank scaling guard ($\kappa \ge 2$ against smooth-subfield tower filtrations, `Kim ePrint 2026/3208`), and concrete bit-security floor $\lambda_{\text{min}}(Q)$**.
- If a cryptanalytic advance lowers the concrete bit-security of one primitive (say, reducing a lattice parameter set from 160 bits to 118 bits), `Slot` invalidation identifies **the exact minimal subset of leaf modules** whose security grade drops below floor—zero grep guesswork, zero missed hidden transitive dependencies.

### 3.2 Rolling Multi-Epoch Cryptographic Migration (`CryptoSuiteEpoch`)

How do live shielded assets, `Umem` capability trees, and long-lived `MetaBushel` objects upgrade from `Suite_e` (e.g., `Digest48` + `ML-KEM-1024` + `BinPcs192`) to `Suite_{e+1}` **without** a flag-day halt, without trusted migration custodians, and without stranding offline users' funds?

1. **Suite-Tagged Commitments & Forever-Valid Historical Exit (`FloorLive`):**
   - Every `Spine` root tuple carries an append-only **`SuiteDirectory`** mapping `suite_id : UInt16` $\mapsto$ `(accepted_vk_set[suite_id], active_mint_window, exit_status)`—enforcing **append-only accepted commitment sets** rather than single-slot commitment overwrite (closing the `leanPCS` ZK-blinding migrator lock-in trap where a malicious migrator proves 2-point evaluation equality while blinding or corrupting 1 leaf so nobody else can open the migrated commitment!).
   - Deprecating `Suite_e` closes *new minting* under `Suite_e` after `sunset_era`, while keeping `Suite_e` **open for unilateral withdrawal or migration into `Suite_{e+1}`** (with an emergency circuit-breaker `QuarantineSuite(e, break_proof)` that requires a dual-signature / time-delayed or machine-checked collision/break witness if `Suite_e` suffers an active break!).
2. **In-Circuit Cross-Suite `ReanchorProof` (Zero Custody Leak):**
   - An inhabitant (or offline-Alice `CoReceipt` keeper for public `!roShoutPage` trees) proves in `Suite_{e+1}`'s proof system:
     1. Valid opening + nullifier spend of their old note/cell under `Suite_e`'s commitment root `R_tct[e]`;
     2. Fresh commitment of the exact same logical state/balance (`AssetId == BushelId`, invariant `Inv` preserved) under `Suite_{e+1}`'s commitment scheme into `R_tct[e+1]`, burning the old `Suite_e` nullifier in `SYS_BURN_NULLIFIERS`!
   - Zero plaintext values, zero owner identities, and zero linkability leak across the suite transition (`UniformZk` hiding holds on both sides of the bridge).

---

## 4. Open-World Pluralism: Sheaf-of-Verifiers Over Escapable Ordering Domains

`dwwn` rejects single-chain maximalism and closed-world federation alike. The open world is modeled formally as a **site of plural, mutually distrusting `OrderingDomain`s** glued by constructive proof-carrying portals.

### 4.1 Anatomy of an `OrderingDomain`

An `OrderingDomain` $d \in \mathcal{D}$ is *any* causal ordering substrate implementing the minimal 4-`Anchorcall` / `BeltLatch` host specification ([Semantic OS 03 §3](../semantic-os/03-open-world-soonvars-and-portals.md)):
- **Solo Sovereign `Lair`:** Single-owner `BeltLatch` + `Tpm2NvMonotoneAnchor` PoWER journal (`0` external consensus latency, `< 0.5 ms` local turns).
- **Bilateral / $(t, N)$ Peer `CapTP` Channel:** Direct `DragonsNet` QUIC/`dregg-onion` channel between collaborating `Lair`s (`0` chain gas unless disputed).
- **Coordination-Free `@confluent` Mesh:** Join-semilattice `Grove` / `LVar` / `StatelessGapAccumulator` gossip (`free_iff_joinClosed`, [Archaeology 06 §2.2](../archaeology/06-breadstuffs-minidregg-svenvs-and-provers.md)—requires **zero** total order!).
- **Public L1 / Rollup Anchors:** Ethereum/Base (`Jaune` `DreggFiVault`), Solana (`trjitt` `SBPFv3` vault), and dedicated `Spine` rollups.

### 4.2 Choice-Free Sheaf Gluing (`DataCover`) + Unilateral Escape (`FloorLive`)

How do global invariants—like multi-chain value conservation $\sum_{d \in \mathcal{D}} \Delta_d(a) = 0$ and capability non-duplication—hold when **no observer can read the whole world** (most subtrees are 48-byte `blindSibling`s) and **any external domain $d'$ might stall, censor, or equivocate**?

1. **Local Sections & Overlap Portals (`ProofObjectDescent.DataCover`, `0 Classical.choice`):**
   - Each domain $d$ verifies only its local `UmemView` section $s_d$ (`eraseBlinds` framing everything outside $d$ as `.hole` / `blind(h)`).
   - Cross-domain interactions touch an explicit **overlap portal** $U_d \cap U_{d'}$ (`Ring71` adaptor PTLC, verified light-client `Spine` header finality, or `CoReceipt` `portCommit` conservation port $\delta_d + \delta_{d'} = 0$).
   - By `ProofObjectDescent.verifiedEvidence_descends` (`0 Classical.choice`, over complete covers of the touched active interaction graph) paired with pairwise local overlap conservation equations ($\delta_d + \delta_{d'} = 0$ on `CoReceipt` `portCommit`s), compatible local `ZkAurora` / `Deriv` receipts on $\{U_d\}$ amalgamate to multi-domain value conservation and authority non-amplification (`AmpClosed`) across the active union—**without any global state tree or global coordinator**!
2. **Domain Isolation & Pessimistic Escrow Caps (`Blast-Radius Containment`):**
   - Every cross-domain bridge tracks per-domain `domain_escrow[d', asset] >= 0` ([Semantic OS 03 §3.1](../semantic-os/03-open-world-soonvars-and-portals.md)). Even under a catastrophic 100% compromise of foreign domain $d'$, `key_leak_contained` proves $d'$ can never drain more than the exact assets explicitly bridged into $d'$, leaving all other domains untouched.
3. **Sovereign Walk-Away & Domain Mobility (`FloorLive`):**
   - Every `Bushel` cell and shielded note enforces `FloorLive` ([Semantic OS 01 §3](../semantic-os/01-panzk-semvm-and-zklean.md)):
     - All data required to reconstruct a user's notes and `Umem` witness paths is recoverable purely from public `TensorZoda` DA / L1 logs + the user's hardware WebAuthn-PRF secret (**zero relayer or indexer custody**—proven in `DreggFiWalkAwayExit`);
     - If a `CapTP` peer, keeper, or rollup sequencer censors or halts, the inhabitant unilaterally forces settlement or exits to the underlying L1 anchor (or migrates the `MetaBushel` cell's home anchor $d \to d'$ after the $2\delta$-skew-safe `ClockWheel` timeout `commit_wait_needs_full_2delta`).

---

## 5. Non-Stop Systems Evolution: Upgrading Code, Schemas, Compilers, and Kernels Mid-Flight

`dwwn` unifies **four distinct tiers of live evolution**, classifying each rigorously by its Gödel/Löb trust cost (`Obend.Judge.Genealogy`) and its obligation-cone blast radius (`DisplayedSelf.Mixin.fieldObligationCone`):

| Evolution Tier | What Changes Live | Proof / Certificate Required | Gödel / Löb Trust Cost (`LobCost`) | Disruption to Live State & Parked `SoonSlot`s |
|---|---|---|---|---|
| **Tier 1 — Supercompiler & Backend Ratchet (`ratchetOptimize`)** | `System D` sharing cuts, Slotted E-Graph rewrites, `Deriv` PCS/field schedule, SIMD/RTL turtle swap ($I \Rightarrow I'$) | `Exact` + `Deriv.check` + `CostVector` improvement + `WCET` bound (`< 10 ms` check in `aurorac-micro`) | **`L = []` (Zero Löb cost!** `svenvs` `recursive_mutual_optimization_is_unconditional`) | **Zero:** State $c \mapsto \gamma'(\alpha(c))$ & parked `SoonSlot` frames rewrite in place (`m_cont = id`); `AssetId == BushelId` unchanged. |
| **Tier 2 — Mixin Feature & Schema Upgrade (`upgradeVk`)** | Object methods, `Umem` state layout $S_{\text{old}} \to S_{\text{new}}$, `law`/`rule`/`want` clauses | `IncrementalMixinObligations` (re-checks **only** dirty `fieldObligationCone`!) + `SymbolicBisimUpTo` (`FloorSafety ∧ FloorLive`) + linear $(m_{\text{state}}, m_{\text{cont}})$ | **`L = []` (Zero Löb cost!)** Verified inside fixed `ZkAurora` / `Gate`. | **Zero aborts:** Linear $m_{\text{cont}}$ migrates parked `SoonSlot` frames + installs contravariant `Resp_old ⊸ Resp_new` wire adapters; DMA `InFlightLease`s finish cleanly in fixed Lease Steward. |
| **Tier 3 — New Certified `Judge` / Reflective Tactic (`extendGate`)** | Adding a new `CertCut` solver (e.g. a faster lattice-norm checker, Hankel MBP minimizer, or `Suite_{e+1}` PCS rule) | Constructive `AuroraCore` proof of `JudgeSpec` (`sound`, `refuted`, `inhabited_good`, `planted_bad`) checked by current `Gate` & compiled via the verified `L` path | **`L = []` (Zero new trust base when run in-kernel or compiled via verified `L`!)** | **Zero:** Immediately usable by resident `aurorac-micro` and `ZkAurora` across all `Lair`s. |
| **Tier 4 — Foundational Logic / Hardware Root Extension (`Genealogy.succeed`)** | Strengthening the logical foundation itself or enrolling a new physical silicon/TEE/threshold root of trust | `Genealogy.succeed`: keeps 100% of genesis `bedrock` floors (compared as canonical `AuroraCAM` AST digests!), proves `revert_admitted`, and explicitly declares `L = G'.basis \ G.basis` | **Explicit `LobCost(L)`** recorded in every downstream `iface_hash` & receipt (`lob_labelled`, `lob_cost_necessary`). | Non-coercive opt-in across the open world: peers refusing `LobCost(L)` see exact `iface_hash` separation and retain unconditional `FloorLive` exit under the prior floor! |

### The Anti-Ossification Law

Notice the dual guarantee achieved by combining **Tier 1–3 (`LobCost = []`)** with **Tier 4 (`LobCost` + `FloorLive`)**:
- **Zero Ossification:** Nothing in `dwwn`—neither circuits, proof systems, cryptographic suites, UI widgets, ISA lifters, nor the resident `< 150 KB` `aurorac-micro` compiler—is ever frozen into an un-upgradable fossil. Any participant (human or AI) can submit a faster schedule, a migrated cryptographic suite, or a cleaner implementation and have it accepted mathematically in milliseconds.
- **Zero Rug-Pulls:** Because floors are pinned by canonical `AuroraCAM` syntax digests (`Genealogy`), authority is non-amplifying (`AmpClosed`), linear obligations (`lin_!`) cannot be dropped across upgrades, and `FloorLive` + `revert_admitted` guarantee unilateral exit, **no upgrade—even by an object's creator or a majority of peers—can ever confiscate custody, rewrite a genesis floor's meaning, or silently smuggle an unlabelled trust assumption.**
