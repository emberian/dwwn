# 04 — Proof-Relevant $(\omega, \omega)$-Polygraphs, Double Category $\mathbb{P}\mathsf{res}$, `ConvDag` / `DerivDag` Judges, and Two-Gear Autoresearch

**Position in stack:** Higher-dimensional `Type`-valued rewriting, compositional protocol/refinement verification, schematic certificate checking, and automated superoptimization layer (`L1c`). Answers December 2026 Metatheory Questions Q13–Q15, Q19–Q20.  
**Connects to:** [Normative Architecture](../ARCHITECTURE.md) · [Engineering WorkDAG](../WORKDAG.toml) · [01 — Polarized Adjoint Core](01-polarized-adjoint-core.md) · [03 — Staging & Supercompilation](03-staging-nbe-and-supercompile.md) · [05 — UC, Agility & Evolution](05-uc-agility-evolution-and-open-world.md) · [Proof Machine 02 — Oracle Algebra](../proof-machine/02-oracle-algebra-and-hiding.md) · [Archaeology 06 — Vacuity & Svenvs](../archaeology/06-breadstuffs-minidregg-svenvs-and-provers.md) · [Archaeology 08 — Polygraphs & Cut Dial](../archaeology/08-polygraphic-3cells-and-cut-elimination.md) · [Archaeology 16 — Review Reconciliation](../archaeology/16-spec-review-reconciliation-and-semantics-first-architecture.md)

---

## 1. One Graded Double Category Unifying Refinements, Lowerings, and Oracle Reductions

Across our previous repositories, three incompatible "arrow" structures performed overlapping roles without composing:
1. `breadstuffs`'s `CertifiedPresentationChange.Change P Q`: mapped witnesses forward over a **fixed** `Statement` type while tracking `BackendCost`.
2. `obend`'s `Category.Refines.Simulates` / `StutterSimulates`: related two transition systems in `Prop` (preventing computational witness extraction!) with an observation defect $\delta$ and step horizon $1 \le k \le K$.
3. `dsig-v2`'s `Red.Sound`: reduced an input claim `(A, inA)` to an output claim `(B, outB)` across $N$ public-coin rounds with per-round error `err(i)` and zero-knowledge defect $\delta_{\text{zk}}$.

Aurora unifies all three into the **Graded Double Category of Presentations** $\mathbb{P}\mathsf{res}$ ([`Aurora/Proof/PresSquares.lean`](../Aurora/Proof/PresSquares.lean)):

### 1.1 Objects: Typed Presentations (`Pres`)

An object $\mathcal{P} \in \mathbb{P}\mathsf{res}$ consists of:
- `Stmt : Type` (syntactic public statement data in $L$),
- `Meaning : Stmt → Prop` (semantic truth specification in $G$),
- `Wit : Stmt → Type` (computational witness / advice data),
- `Cost : CostVector` (derived via `costDynamicWcet` and `costStaticCircuit` over `Aurora/Core/Syntax.lean`).

### 1.2 Vertical Arrows: Deterministic Statement Translations & Simulations

A vertical morphism $f : \mathcal{P} \to_v \mathcal{Q}$ changes the statement or machine representation (e.g. `Sail` RV64 ELF $\to$ staged `L ⇄ K` normal form $\to$ `FoldAcc` claim):
- `mapStmt : P.Stmt → Q.Stmt` (executable in $L$, `#verify_executable`),
- `pullWit : ∀ s, Q.Wit (mapStmt s) → P.Wit s` (backward witness extraction; paired with executable `pushWit : ∀ s, P.Wit s → Q.Wit (mapStmt s)` in $L$ for witness-generating passes),
- `sound : ∀ s, Q.Meaning (mapStmt s) → P.Meaning s` (and `complete` when exact),
- `stutter / obsDefect`: embeds stutter simulation directly over `evalSem` transition systems.

### 1.3 Horizontal Arrows: Prefix-Causal Straight-Line Oracle Reductions

A horizontal morphism $\mathcal{R} : \mathcal{P} \Rightarrow_{(\vec{\epsilon}, \delta_{\text{zk}})} \mathcal{Q}$ is an interactive or non-interactive public-coin reduction (`FoldCore` sumcheck, `BitZ` `MappedSumcheck`, `[CWYZ26]` `JointOpening`, `WHIR`/`LiftWHIR` `[DKT26]` fold, or `SealC` product check):
- **Executable Receiver (`Recv` in $L$, `#verify_executable`):** `N : Nat` rounds, coin schedule `Coins : Fin N → CoinSpace`, message schema `Msg`, and total `recv : P.Stmt → Transcript(Coins, Msg) → Option Q.Stmt` ([`Aurora/Proof/PresSquares.lean`](../Aurora/Proof/PresSquares.lean)).
- **Prefix-Causal RBR & Straight-Line Extraction (`RbrGhost`, `#verify_executable` / `#verify_soundness`):** `Live : P.Stmt → Prefix → Prop` indexed **solely over the transcript prefix** (causal by lexical scoping, eliminating acausal `Strat` foresight) paired with straight-line backward witness extraction **`pullWit : ∀ s tr s', recv s tr = some s' → Q.Wit s' → P.Wit s`**:
  1. `doomed_init`: $\neg \mathcal{P}.\mathsf{Meaning}(s) \to \neg \mathsf{Live}(s, [])$,
  2. `accept_live`: $\mathsf{recv}(s, \mathsf{tr}) = \mathsf{some}\;s' \wedge \mathcal{Q}.\mathsf{Meaning}(s') \to \mathsf{Live}(s, \mathsf{tr})$,
  3. `flip_bound`: from any doomed prefix $\neg \mathsf{Live}(s, \mathsf{pref})$ at round $i$, any `Nodup` list of round-$i$ coins restoring liveness has length $\le \mathsf{badCard}(i)$ (`Aurora/Proof/FoldCore.lean` straight-line state-restoration bound).
- **Composable Hiding Contract (`HvzkStep`):** Measure-preserving involution/bijection on the mask tape (`OpeningShipped` single-codeword `UniformPlan` shift + char-2 Hilbert-90 $z^2 + z$ 1-square mask) with public boundary projections `(pubIn, pubOut)` and disjoint pad footprints, composing via **`hvzk_comp_defect_add`** ($\delta_1 + \delta_2$, `0` TV defect on `OpeningShipped`).

### 1.4 Commuting 2-Squares & Terminal Straight-Line $\mathsf{FS}_{\text{QROM}}$

A **2-square** (`RbrGhost.reindex_sound` in [`Aurora/Proof/PresSquares.lean`](../Aurora/Proof/PresSquares.lean)) re-indexes any horizontal reduction $\mathcal{R} : \mathcal{P} \Rightarrow \mathcal{Q}$ along vertical translations $(v_{\text{in}} : \mathcal{P}' \to_v \mathcal{P},\; v_{\text{out}} : \mathcal{Q} \to_v \mathcal{Q}')$, preserving round counts and `badCard` bounds identically (`reindex_grade_eq`). Sequential reductions compose via `comp_sound` and `pullWit_comp`, and **one terminal straight-line Fiat–Shamir functor** $\mathsf{FS}_{\text{QROM}}$ maps any composite horizontal chain $\mathcal{P} \Rightarrow_{(\vec{\epsilon}, \delta_{\text{zk}})} \mathcal{I}_\top$ (terminating at the **horizontally trivial post-opening claim** $\mathcal{I}_\top$ with `Meaning := True`—distinct from a vertical terminal object, which is impossible by `no_vertical_weak_terminal`) to a standalone QROM argument:

$$\epsilon_{\text{total}}(Q_{\text{ro}}) \;\le\; (Q_{\text{ro}} + R_{\text{rounds}}) \cdot \max_i \epsilon_i \;+\; \epsilon_{\text{extract}}(Q_{\text{ro}}) \;+\; \epsilon_{\text{sponge}}(Q_{\text{ro}})$$

Swapping `GF(2^320)` $\to$ `GF(2^192)`, sliding a `shiftCommit` $\leftrightarrow$ `shiftPullback` cut, or bridging into the `< 1.38M`-gas Cancun $\mathbb{F}_{p_{136}}$ split verifier replaces **one composable cell** without touching upstream ISA lifters or downstream protocol proofs.

### 1.5 Why 3-Cells & 4-Cells Must Be Proof-Relevant in `Type` (`AuroraPoly` & `gs`-Monoidal DAGs)

Two failure modes cripple rewriting and optimization in conventional proof assistants:
- **Trap 1 (`(∞, 1)` HoTT / Cubical):** Forces all higher cells to be invertible, obstructing irreversible cost-dropping optimizations and one-way cryptographic reductions.
- **Trap 2 (`Prop`-Squashed 3-Cells / 4-Cells):** In Lean 4, if 3-cells $\Theta_1, \Theta_2 : D_1 \Rrightarrow_3 D_2$ inhabit a `Prop`-valued relation (such as `Simulates : ... → Prop`), definitional proof irrelevance forces $\Theta_1 \equiv \Theta_2$ and **forbids eliminating $\Theta$ into `Type`**—making it impossible to extract computational witness translators `pushWit(Θ)`, continuation migrators `migrateResumption(Θ)`, or non-constant verification-cost metrics `verifyCost : Rewrite3 D1 D2 → Nat` (and defining 4-cells solely via `≤` inequalities truncates `SuperOpt4` into a subsingleton `Prop`, `Blueprint.lean`!).

Aurora keeps 2-cells, 3-cells (`Rewrite3`, `SlottedCert3`, `BidirectionalRatchetCert`), and 4-cells (`SuperOpt4`) **untruncated and proof-relevant in `Type`**, using [`Aurora/Core/GIDesc.lean`](../Aurora/Core/GIDesc.lean) `Orn₀` (`FIPGrade.zero`) solely for physical 0-word erasure where witness transport is unneeded:

| Polygraph Dimension | Inhabitants in Aurora | Why `Type`-Valued Proof-Relevance Is Load-Bearing |
|---|---|---|
| **0-cells & 1-cells** | Modes/contexts; multi-sorted types, claim interfaces, & causal `phase`-ordered coin wires | Statically rejects premature-challenge forgeries (`PointerLinkSound.rust_order_attack`) and acausal foresight holes. |
| **2-cells ($f : A \to B$)** | Multi-sorted `L ⇄ K` normal forms (initial free `gs`-monoidal DAGs via `letVal_commute_disjoint`), `RbrGhost` reductions, `K`-module UC packages | Corradini–Gadducci free `gs`-monoidal structure preserves exact DAG sharing across non-unsharing cost folds (`costStaticCircuit`, `costDynamicWcet`). |
| **3-cells ($\Theta : D_1 \Rrightarrow_3 D_2$ in `Type`)** | `SlottedCert3` rewrites, `shiftCommit` $\leftrightarrow$ `shiftPullback` slides, `BidirectionalRatchetCert` upgrades, Galois/stencil automorphisms | Carries explicit semantic preservation proof **plus** computational `pushWit(Θ)` / `migrateResumption(Θ)` data; tracks Guiraud cone propagation and exact sumcheck RBR shift $\Delta\epsilon = \Delta d / |\mathbb{F}|$ when virtualizing product gates ($1 \to d_1 + d_2$). |
| **4-cells ($\Xi : \Theta_{\text{slow}} \Rrightarrow_4 \Theta_{\text{fast}}$ in `Type`)** | Proof & certificate superoptimizations (`ConvDag` / `DerivDag` / `R_lrat_rup` compression) | Carries the executable certificate-transformation witness shrinking verification cost (`40×` smaller `ZkAurora` replay) without `Prop` subsingleton collapse. |

---

## 2. `ConvDag`, Schematic `DerivDag`, `JudgeSpec`, & `LobCost` (`Aurora/Core/JudgeSpec.lean`)

Automated tactics, e-graph engines, SMT/Gröbner solvers, and LLM workers **never** enter Aurora's trusted computing base. Every automated or model-generated claim replays through three small, total `#verify_executable` checkers in `Aurora/Core/JudgeSpec.lean`:

### 2.1 `CamHandle`-Memoized `ConvDag` (`budget - 1`)

Naive tree-based conversion checking re-traverses shared subterms exponentially. `ConvDag` indexes conversion certificates directly by 31-bit `AuroraCAM` handles (`ABTAndCAM` with `65535`-saturated `maxLooseBVar` and payload-mixed `hash36`), memoizing $\beta\delta\iota\zeta$-reduction, congruence, and Controlled-Unfolding `openSealedBody` equations across a DAG table. Every recursive step passes **strictly decremented fuel (`budget - 1`)**, guaranteeing $O(|C|)$ termination and linear-time replay.

### 2.2 Finite First-Order Schematic `RuleSchema` & `DerivDag` (`0` Host `Prop` Closures)

Representing inference rules as opaque host Lean closures (`List Prop → Prop`) or infinite ground `RuleEntry` tables prevents compiling the proof checker into `L` circuits or inspecting rule cones. Instead, `Aurora/Core/JudgeSpec.lean` defines inference rules as **finite first-order `RuleSchema`s** over explicit pattern metavariables (`Pattern`, `matchPattern`, `applySubst`, and decidable syntactic side-conditions):
- `checkDerivDag` validates every node of a derivation DAG against a finite registry of `RuleSchema`s (plus `ConvDag` and `CertCut` leaves) with strictly decremented `budget - 1` and **`0` opaque host `Prop` closures**;
- Because `checkDerivDag` is a pure, finite first-order `L` program (`#verify_executable`), it compiles directly down Aurora's own `L` pipeline into `< 150 KB` `aurorac-micro` and `ZkAurora`.

### 2.3 Complete Anti-Vacuity `JudgeSpec` & `LobCost` Sharpness

Every domain certificate checker (`R_lrat_rup`, `R_farkas`, `R_grobner`, `R_mbp_equiv`, `SlottedCert3`) registers as a complete **`JudgeSpec`**:

```lean
structure JudgeSpec (Obj Cert : Type) where
  Clause         : Type                                -- structured refusal reason
  Meaning        : Obj → Cert → Prop                   -- semantic contract established on .ok
  trust          : ExecModel                           -- explicit execution/trust-base label
  check          : Nat → Obj → Cert → Verdict Clause   -- total checker with fuel budget
  mono           : ∀ {b₁ b₂ o c}, b₁ ≤ b₂ → check b₁ o c = .ok → check b₂ o c = .ok
  trust_mono     : ExecModel.RespectsTrust trust check -- ExecModel monotonicity
  sound          : ∀ b o c, check b o c = .ok → Meaning o c
  bindsClaim     : ∀ b o₁ o₂ c, check b o₁ c = .ok → check b o₂ c = .ok → o₁ = o₂
  refutes        : Clause → Bool                       -- true when refusal proves ¬∃ c', Meaning o c'
  refuted        : ∀ b o c k, check b o c = .refused k → refutes k = true → ∀ c', ¬ Meaning o c'
  inhabited_good : Σ o c b, check b o c = .ok          -- blocks contradictory-premise vacuity
  planted_bad    : Σ o c b k, check b o c = .refused k -- blocks trivial always-ok checkers
```

Alongside `inhabited_good`, `planted_bad`, and `bindsClaim` (binding certificates to exact `CamHandle` goals), `Aurora/Core/JudgeSpec.lean` proves **`lob_cost_necessary`**: a constructive lying-compiled-runner countermodel demonstrating that reflective Löb cycles cannot erase unbudgeted runner trust without recording an explicit `LobCost` delta.

---

## 3. Three-Fold Multi-Axis Cost Ledger & Spectral Routing Floors

Every multi-sorted `Aurora/Core/Syntax.lean` term evaluates deterministically under `evalSem`, `costDynamicWcet` (`gammaMux = max`), and `costStaticCircuit` (`gammaMux = sum`), populating `CostVector`:

| Cost Axis | What It Counts | Hardware / Protocol Floor |
|---|---|---|
| `committedBits[r]` | Witness bits committed via `shiftCommit` (`↓⁺`) in `AlgRegime` `r` $\times$ $\rho^{-1}$ | $\ge \max(H_{\text{advice}}, \text{SpectralMeanWidthFloor})$ |
| `hbmBytesStreamed` | Prover memory bytes streamed (`passes × workingSetBytes`) | Bounded below by Fiedler wire-cut & lookup prices (`GF(2^192)` `Ext3` cuts HBM traffic `40%` vs `GF(2^320)`) |
| `fieldMuls[r]` | Multiplications by lawful `CommRingModel` regime (`GF(2^64)`, `GF(2^192)`, $\mathbb{F}_{p_{61}}$, $\mathbb{F}_{p_{136}}$, $q = 2^{176}-233$, $\mathcal{A}_{\mathrm{GR}}$) | Governs CPU/GPU proving (`4.0 ns/mul` inline `GF(2^192)`) and recursive guest cycles |
| `proofBytes` | Exact transcript + Steiner-framed Merkle/codeword multiproof bytes (`MergedFrame.sharp`) | Governs L1 calldata (`16`/`40` EIP-7623 gas/B; `1,232 B` Solana 1-TX MTU) |
| `wcet` / `evmGas` / `sbpfCu` | `costDynamicWcet` (`seL4-RT` `SchedCtx`), `Jaune` EVM gas (`< 1.38M` Cancun split), `trjitt` CUs (`84,957 CU` `JortsKeccak256`) | Hard real-time & on-chain settlement budgets |

### 3.1 Spectral Mean-Width Routing Floors (Stopping Certificates for Search)

Because 1D advice entropy ($H_{\text{advice}}$) assigns `0` lower bound to deterministic permutations, bit-staged transposes, and read-only `PointerLinkCo` lookups, `CostVector` pairs $H_{\text{advice}}$ with a computable **Spectral Mean-Width Routing Floor** over open hypergraph cospans: embedding vertices at unit variance charges 2-terminal $q$-bit wires $q \cdot d(u, v)$ and 3-legged fan-out/gate interactions half their Euclidean triangle perimeter $\frac{1}{2}(d_{12} + d_{23} + d_{31})$, emitting a certified optimality-gap ratio (`actualCost / spectralFloor`) so search halts as soon as a layout reaches physics.

---

## 4. Human Architecture + Two-Gear Replayable Certificate Search

Humans author specifications, capability boundaries, and proof architectures in Aurora while untrusted search engines compete solely by emitting fast-checked certificates (`ConvDag`, `DerivDag`, `SlottedCert3`, `FoldAcc`, `BidirectionalRatchetCert`):

- **Gear 1 — Supercompiler & MCTS Certificate Loop (`0` TCB Expansion):** Mutates `thetaLoop` + Read-Once `MBP` schedules, `System D` `shiftCommit` vs. `shiftPullback` vs. `letVal` cuts, challenge-field tiers (`GF(2^192)` vs. `GF(2^256)`/`GF(2^320)`), and link/bridge cuts (`bridgeCut`, `Twist` + `Hotwire`, `PointerLinkCo`). Every candidate replays through `checkConvDag` / `checkDerivDag` and `RatchetGate` (bound directly to `evalSem bundle.term`, making spoofed cost claims impossible).
- **Gear 2 — Human + AI Rule-Schema Expansion:** When Gear 1 saturates against a `CostVector` floor, profiling isolates the exact bottleneck, and a human/AI co-design turn proves **one** modular `RuleSchema`, `MBP` family, or `JudgeSpec` in Lean `v4.37.1`—immediately available to Gear 1 across every ISA lifter, zkML pipeline, and OS capability service.
