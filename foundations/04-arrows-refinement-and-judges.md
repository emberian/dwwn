# 04 — Untruncated Proof-Relevant $(\omega, \omega)$-Polygraphs, Double Category $\mathbb{P}\mathsf{res}$, Judges, and Two-Gear Autoresearch

**Position in stack:** Higher-dimensional proof-relevant rewriting, compositional verification, certificate checking, and automated superoptimization layer (`L1c`). Answers December 2026 Metatheory Questions Q13–Q14 & Q20.  
**Connects to:** [01 — Polarized Adjoint Core](01-polarized-adjoint-core.md) · [03 — Staging & Supercompilation](03-staging-nbe-and-supercompile.md) · [05 — UC, Agility & Evolution](05-uc-agility-evolution-and-open-world.md) · [Proof Machine: Oracle Algebra](../proof-machine/02-oracle-algebra-and-hiding.md) · [Archaeology 06 — Vacuity & Svenvs](../archaeology/06-breadstuffs-minidregg-svenvs-and-provers.md) · [Archaeology 08 — Polygraphs & Cut Dial](../archaeology/08-polygraphic-3cells-and-cut-elimination.md)

---

## 1. One Double Category Unifying Refinements, Lowerings, and Oracle Reductions

Across our previous repositories, three incompatible "arrow" structures did nearly the same job without composing:
1. `breadstuffs`'s `CertifiedPresentationChange.Change P Q`: maps witnesses forward over a **fixed** statement type `Statement`, preserving `meaning` and tracking `BackendCost`.
2. `obend`'s `Category.Refines.Simulates` / `StutterSimulates`: relates two transition systems $C, A$ with an observation defect grade $\delta \in \varepsilon$ and step horizon $1 \le k \le K$.
3. `dsig-v2`'s `Red.Sound` / `Firstclass.T7.Sound`: reduces an input claim `(A, inA)` to an output claim `(B, outB)` across $N$ public-coin rounds with per-round bad-coin fractions `err(i)` (and zero-knowledge simulation defect $\delta_{\text{zk}}$).

In `dwwn`, all three are unified into a **Graded Double Category of Presentations** $\mathbb{P}\mathsf{res}$:

### 1.1 Objects: Typed Presentations (`Pres`)

An object $\mathcal{P} \in \mathbb{P}\mathsf{res}$ in mode $M_0 / G$ consists of:
- `Stmt : Type` (syntactic public statement data, living in $L$),
- `Meaning : Stmt → Prop` (semantic truth specification, living in $G$),
- `Wit : Stmt → Type` (witness / advice / prover strategy data),
- `Cost : CostVector` (multi-axis static/parametric cost ledger: committed bits by ring, streaming passes, field muls by width, proof bytes, EVM gas, sBPF CUs, norm/noise ceiling).

### 1.2 Vertical Arrows: Deterministic Statement Translations & Simulations

A vertical morphism $f : \mathcal{P} \to_v \mathcal{Q}$ changes the statement/machine representation (e.g. Sail RV64 ELF $\to$ residual `Aff_M` family $\to$ open `SlabCall` relation):
- `mapStmt : P.Stmt → Q.Stmt` (computable in $L$),
- `pullWit : ∀ s, Q.Wit (mapStmt s) → P.Wit s` (backward witness extraction, living in $G$ for soundness-only passes; paired with `pushWit : ∀ s, P.Wit s → Q.Wit (mapStmt s)` in $L$ for **exact** / witness-generating passes!),
- `sound : ∀ s, Q.Meaning (mapStmt s) → P.Meaning s` (and `complete` when exact),
- `stutter / obsDefect`: embeds `StutterSimulates` directly when `Meaning` is `Reaches init final` of a `StepSystem`.

### 1.3 Horizontal Arrows: Graded Interactive Oracle & Cryptographic Reductions

A horizontal morphism $\mathcal{R} : \mathcal{P} \Rightarrow_{(\vec{\epsilon}, \delta_{\text{zk}})} \mathcal{Q}$ is an interactive or non-interactive protocol step (sum-check stage, link discharge, `JointOpening`, lattice fold, or terminal QROM Fiat–Shamir):
- **Computable Receiver (`Recv` in $L$):** `N : Nat` rounds, coin schedule `Coins : Fin N → CoinSpace`, message schema `Msg`, and deterministic `recv : P.Stmt → Transcript(Coins, Msg) → Option Q.Stmt` (`Aurora.Proof.PresSquares.Recv`).
- **Prefix-Causal Ghost RBR & Extraction Witness (`RbrGhost` in $G$, `0 Classical.choice`):** `Prop`-valued liveness predicate **`Live : P.Stmt → Prefix → Prop` indexed solely over the transcript prefix** (causal by lexical scoping, eliminating `Strat` foresight!) paired with backward witness extraction **`pullWit : ∀ s tr s', recv s tr = some s' → Q.Wit s' → P.Wit s`**:
  1. `doomed_init`: $\neg \mathcal{P}.\mathsf{Meaning}(s) \to \neg \mathsf{Live}(s, [])$,
  2. `accept_live`: $\mathsf{recv}(s, \mathsf{tr}) = \mathsf{some}\;s' \wedge \mathcal{Q}.\mathsf{Meaning}(s') \to \mathsf{Live}(s, \mathsf{tr})$,
  3. `flip_bound`: from any doomed prefix $\neg \mathsf{Live}(s, \mathsf{pref})$ at round $i$, any `Nodup` list of round-$i$ coins restoring $\neg\neg \mathsf{Live}$ has length $\le \mathsf{badCard}(i)$ (`err(i) = badCard(i) / |Coins(i)|`).
- **Composable Hiding Contract (`HvzkStep` in $G$):** Measure-preserving involution/bijection $\varphi_{w_0, w_1}$ on the mask tape with declared public boundary projections `(pubIn, pubOut)` and linear pad footprint `padSlots`, composing sequentially via **`hvzk_comp_defect_add`** ($\mathsf{Hvzk}\;\rho_1\;\mathsf{pub}_A\;\mathsf{pub}_B\;\delta_1 \to \mathsf{Hvzk}\;\rho_2\;\mathsf{pub}_B\;\mathsf{pub}_C\;\delta_2 \to \mathsf{PadsDisjoint}\;\rho_1\;\rho_2 \to \mathsf{Hvzk}\;(\rho_1.\mathsf{comp}\;\rho_2)\;\mathsf{pub}_A\;\mathsf{pub}_C\;(\delta_1 + \delta_2)$).

### 1.4 Commuting Squares & Single End-to-End Composition Theorem

A **2-square** in $\mathbb{P}\mathsf{res}$ (`Aurora.Proof.PresSquares.RbrGhost.reindex_sound`) re-indexes any horizontal reduction $\mathcal{R} : \mathcal{P} \Rightarrow \mathcal{Q}$ along vertical input/output statement & witness translations $(v_{\text{in}} : \mathcal{P}' \to_v \mathcal{P},\; v_{\text{out}} : \mathcal{Q} \to_v \mathcal{Q}')$, preserving round counts and `badCard` grades identically (`reindex_grade_eq`, at observation defect $\delta = 0$; horizontal associativity holds up to canonical `Nat` round re-indexing, forming a pseudo double category / presentation fibration). Horizontal reductions compose sequentially (`comp_sound`, `pullWit_comp`), parallel/batched claims compose via `Stage` / `RedGrid` / `any_sound`, and **one terminal Fiat–Shamir functor** $\mathsf{FS}_{\text{QROM}}$ maps any composite horizontal arrow $\mathcal{P} \Rightarrow_{(\vec{\epsilon}, \delta_{\text{zk}})} \mathcal{I}_\top$ (ending at the **horizontally trivial post-opening claim** $\mathcal{I}_\top$ where `Meaning := True`—distinct from a vertical terminal object, which cannot exist by `no_vertical_weak_terminal`!) to a standalone non-interactive argument:

$$\epsilon_{\text{total}}(Q_{\text{ro}}) \;\le\; (Q_{\text{ro}} + R_{\text{rounds}}) \cdot \max_i \epsilon_i \;+\; \epsilon_{\text{extract}}(Q_{\text{ro}}) \;+\; \epsilon_{\text{sponge}}(Q_{\text{ro}})$$

Changing *any* single layer (swapping `GF(2^320)` $\to$ `GF(2^192)`, replacing `WordAndCo` with `ArxCo+skip`, swapping `Twist` for `Identity` memory on static pixel writes, or adding an outer `WhirKeccak` / `LatticeFold` wrap) swaps **one composable cell** in the derivation data without touching any upstream or downstream theorem!

### 1.5 Why Higher Cells Must Stay Directed AND Proof-Relevant (`AuroraPoly` $(\omega, \omega)$-Polygraphs)

Two standard traps cripple higher-dimensional rewriting in existing proof assistants:
- **Trap 1 (`(∞, 1)` HoTT / Cubical):** Forces all $k$-cells ($k \ge 2$) to be *invertible*, making irreversible cost-dropping optimizations, cut-elimination trust dials, and one-way cryptographic reductions unnatural while imposing heavy Kan `hcom`/`coe` machinery (`AnTT`'s unproved symbol-normalization seam).
- **Trap 2 (UIP / `Prop` Proof-Irrelevance Truncation):** Conflates *runtime erasure* with *proof irrelevance* ($p \equiv q$), erasing the internal computational and quantitative geometry of rewrite paths!

`dwwn` avoids both via **untruncated proof-relevant globular directed $(\omega, \omega)$-polygraphs** (Finster–Mimram `CaTT` uniform $\Gamma \vdash u \Rrightarrow_A v$ at all dimensions $k \in \mathbb{N}$, [Archaeology 08](../archaeology/08-polygraphic-3cells-and-cut-elimination.md)) paired with **`SkewRig` grade-`0` runtime erasure**:

| Polygraph Dimension | What Inhabits It in `dwwn` | Why Intensional Proof-Relevance Is Essential for Superoptimization |
|---|---|---|
| **0-cells & 1-cells** | Modes/contexts; data types, claim interfaces, & **explicit causal transcript coin wires** (`Coin(r_i)`) | Turns Fiat–Shamir commit-after-challenge ordering bugs and `foresight_iff_names_separate` acausal holes into simple DAG cycle / scope type errors! |
| **2-cells ($f : A \to B$)** | `L`/`K` programs, `Aff_M` circuits, horizontal `SplitRed` oracle reductions, open UC packages $\Pi$ | Directed computational/interactive processes; formal string-diagram dual = receiver $R_d$ & reverse-mode cotangent Optic. |
| **3-cells ($\Theta : D_1 \Rrightarrow_3 D_2$)** | Optimizations, `System D` `↓⁺ ↔ ↑⁻` commit-cut slides, stage fusions, `Flock` subspace skips, `AuroraIslaris` simulations, **automorphisms ($\Theta : D \Rrightarrow_3 D \neq \mathsf{id}$)** | Parallel 3-cells $\Theta_1 \neq \Theta_2$ induce **distinct witness generators `pushWit(Θ)`** ($O(N^2)$ sequential vs $O(N)$ SIMD prefix!), **distinct `SoonSlot` state migrators `migrate(Θ)`**, **distinct quantitative slack tightenings** ($\Delta\epsilon, \Delta\|w\|_\infty$), and **non-trivial symmetry groups** (Galois orbits $\mathrm{Gal}(\mathcal{A}_{\mathrm{Cyclo}})$ collapsing BSGS key-switches $50\times$, $S_3$ 3D systolic stencil reuse)! |
| **4-cells ($\Xi : \Theta_{\text{slow}} \Rrightarrow_4 \Theta_{\text{fast}}$)** | **Superoptimizations of proofs, certificates, & witness maps themselves** | Compiles a 178,190-activation direct kernel proof $\Theta_{\text{raw}}$ into a 4,227-activation `R_lrat_rup` reflective proof $\Theta_{\text{cert}}$ (`40×` smaller `ZkAurora` proof!), or contracts a 50,000-step e-graph walk into a 14-step Gröbner/Farkas geodesic for cheap on-chain `ratchetOptimize`. |
| **5-cells & up ($\Omega : \Xi_1 \Rrightarrow_5 \Xi_2$)** | Rewrites between proof-compressors, tactic strategies, & Squier critical-pair homotopy bases | Lets Gear-1/Gear-2 `autoresearch` optimize its own normalizers and certificate compressors while grade-`0` cells erase to **0 physical bits** at runtime (`zero_ghost_noninterference`) and grade-`1`/`ω` projections emit unboxed witness/migration/certificate machine code! |

---

## 2. Registered `Judge` Formats & Fail-Closed Refutations

Search algorithms (slotted e-graphs, SMT bitvector solvers, Gröbner basis engines, register allocators, `devsim` TCAD mesh solvers, polyhedral loop recognizers, LLM supercompilers) **never** enter the trusted computing base. Every search targets a registered **`Judge`** (`Obend.Judge.Class` hardened with `dragons-net` non-vacuity gates):

```
structure JudgeSpec (Obj Cert : Type[L]) where
  Clause   : Type[L]                           -- structured refusal reason
  Meaning  : Obj → Cert → Prop[G]              -- semantic contract established on .ok
  trust    : TrustBase                         -- explicit Genealogy label (.kernel | .auroraVerifiedL | .external)
  check    : Fuel → Obj → Cert → Verdict Clause -- total, deterministic checker in L
  mono     : ∀ {r₁ r₂ o c}, r₁ ≤ r₂ → check r₁ o c = .ok → check r₂ o c = .ok
  sound    : ∀ r o c, check r o c = .ok → Meaning o c
  bindsClaim : ∀ r o₁ o₂ c, check r o₁ c = .ok → check r o₂ c = .ok → o₁ = o₂
  refutes  : Clause → Bool                     -- true when refusal proves ¬∃ c', Meaning o c'
  refuted  : ∀ r o c k, check r o c = .refused k → refutes k → ∀ c', ¬ Meaning o c'
  inhabited_good : Σ o c r, check r o c = .ok  -- blocks contradictory-premise vacuity!
  planted_bad    : Σ o c r k, check r o c = .refused k -- blocks trivial always-true checkers!
```

*(Note: Every `Rewrite3` / `SlottedCert3` 3-cell carries an explicit `sound` preservation proof and separates equational validity `checkSlottedCert3Valid` from `CostVector` improvement so cost-neutral canonicalizations replay cleanly; and 4-cells `SuperOpt4 : ... → Type` carry the explicit certificate-transformation witness so Lean never truncates 4-cells into `Prop`!)*

Notice the mandatory anti-vacuity discipline learned from `dragons-net` (`AssuranceChecks.lean`), `Dregg2/Verify/*`, `minidregg` `Selvage` (`D-0006` `PolishchukSpielman` at $\mathbb{F}_5$, `RawMerklePcs`), and `obend`'s `AutoCert` post-mortem ([Archaeology 06 §2.4–2.5, §3.3](../archaeology/06-breadstuffs-minidregg-svenvs-and-provers.md)):
1. **`inhabited_good` + refutation-covers-consumer unification:** Proves the judge's premises are constructively satisfiable on real deployed widths (blocking Cantor uncountable-hash vacuity, finite-range pigeonhole contradictions, and missing Cramer quotient-degree bounds).
2. **`planted_bad` + exact `AuroraCAM` handle binding:** The object `Obj` checked by `Judge` (`CertCut(judge_id, goal_handle, cert_bytes)`) is the **exact `AuroraCAM` handle of the goal** in $M_0 / L$—never a re-extracted side query that silently defaults unconstrained variables to `[0, 1]` or leaves existential outputs untied (`ExistsImageVacuity`)!

---

## 3. Multi-Axis Cost Ledger & Theoretical Floor Accounting

Every `L` program and horizontal derivation `Deriv` evaluates under a pure **Cost Fold** (`CostVector`), calibrated to real hardware physics (isolated single-thread benchmark cores, RADV/Vulkan HBM bandwidth, Cancun EVM gas, Solana SBPFv3 CUs):

| Cost Axis | What It Counts | Hardware / Protocol Floor |
|---|---|---|
| `committedBits[alg]` | Physical bits committed per phase table $\times$ inverse code rate $\rho^{-1}$ | $\ge$ max of live non-deterministic advice entropy $H_{\text{advice}}$ **and** the 2-cell's **Spectral Mean-Width Routing Floor** (below) |
| `hbmBytesStreamed` | Total bytes read/written across prover passes (`passes × workingSetBytes`) | Memory-bandwidth & spectral wire-cut wall (40B `GF(2^320)` passes stall multi-core scaling near `2×`; narrowing `320 → 192` cuts HBM traffic `40%`, bounded below by CAT(0)/Fiedler transposition & `Tag(h, h)` lookup prices) |
| `fieldMuls[alg]` | Prover & receiver multiplications by parametric algebraic regime ($\mathcal{A}_{\mathrm{Bin}}, \mathcal{A}_{\mathrm{Prime}}, \mathcal{A}_{\mathrm{Cyclo}}, \mathcal{A}_{\mathrm{GR}}$) | Governs CPU/GPU compute & recursive verifier rows |
| `proofBytes` | Exact serialized transcript + Merkle/codeword fiber bytes | Governs L1 calldata (`16` / `40` EIP-7623 gas/byte; `1,232 B` Solana MTU) |
| `evmGas` / `sbpfCu` | Exact static `Jaune` EVM gas model (`OpeningGas`) and `trjitt` `stepBound` CUs | Must fit `< 3.5M` L1 gas (unbatched) and `< 1.4M` Solana CU |

### 3.1 Spectral Tensor-Geometry & Triangle-Mean-Width Floors (Stopping Certificates for `autoresearch`)

1D advice entropy ($H_{\text{advice}}$) gives a trivial **`0` lower bound** on deterministic permutations, matrix transposes, FFT shuffles, and read-only dictionary/memory lookups (`Tag(h, h)` = `PointerLink` / `Shout`: $q_i = p_{a_i}$), leaving an optimizer unable to tell whether a `2.1×` wire/HBM schedule can be shrunk further or has already hit physics.

Following the late-2026 asymptotic spectral tensor-geometry framework (*SpectralFlatLaw* / Zhou `arXiv:2611.38525` / Liu `hexagon:2612.03277` §2–§3), `dwwn` enriches `CostVector` with a computable **Spectral Mean-Width Routing Floor** on any `MDACospan` open hypergraph $H$:
- Embed $H$'s vertices into a unit-variance Euclidean / Fiedler spectral placement ($\mathbb{E}[d(U, V)^2] = 1$). A 2-terminal $q$-bit wire costs $q \cdot d(u, v)$, while **every 3-legged trivalent gate or fan-out spider ($S_3$-symmetric 3-site interaction capturing irreversible 2-to-1 Boolean erasure or 1-to-2 branching) pays the normalized convex-hull mean width = half the triangle perimeter $\frac{1}{2}(d_{12} + d_{23} + d_{31})$**!
- Solving the resulting convex geometric-median / fractional-matching dual LP over `MDACospan` yields a sound, fast **optimality gap certificate** (`actualCost / spectralFloor`), allowing Gear-1 `autoresearch` to halt immediately once a `System D` commit-cut and `PointerLink`/`MBP` layout come within tolerance of the mathematical routing floor.

---

## 4. The Two-Gear AI Autoresearch Engine

Decoupling untrusted search from `< 10 ms` compiled-`L` certificate checking (`Deriv.check`, `Exact.replay`, `SydTv.checkCut`, plus `CostVector` evaluation) turns optimization of circuits, protocols, receivers, and SIMD kernels into a closed-loop game:

- **Gear 1 — High-Throughput Supercompiler & MCTS Loop (Zero Theorem-Proving Per Candidate):**
  - Mutates four coupled choices simultaneously across the whole pipeline:
    1. *Program supercompilation & loop-to-`Family` MBP folding*,
    2. *`System D` commit-vs-virtual cuts (`↓⁺` vs `↑⁻` vs `↓_need`)*,
    3. *Protocol stage fusion (`Stage`), univariate skip depth $k$, field width (`192` vs `320` + grinding), and link discharge rule (`Identity` vs `Copy` vs `PointerLink` vs `Adjacent` vs `Twist`)*,
    4. *1st-Futamura receiver specialization + post-`rustc` SIMD/SPIR-V kernel variants*.
  - Every candidate emits a certificate (`Exact` + `Deriv` + `LoopRelationCert`). Invalid candidates are discarded in milliseconds by the compiled checker; valid candidates are Pareto-ranked on `CostVector` + real `perf stat -e instructions:u,cycles:u` bench-core runs (and eligible to claim on-chain `MetaBushel.ratchetOptimize` bounties autonomously!).
- **Gear 2 — Frontier AI Mathematician-Architect Loop (Expanding the Rule Registry):**
  - Whenever Gear 1's Pareto frontier saturates against the theoretical `CostVector` floor, profiling pinpoints the exact bottleneck stage (e.g. *"78% of prover time is `IntMul` bit-gather"* or *"EVM gas is 91% software `GF(2^192)` carryless mul"*).
  - An AI + human co-design turn invents a new mathematical rule (like `v4` multi-level `BitZ`, `Flock` AES-subspace skip, or wrapping binary-slab proofs in a `2.80M`-gas `WhirKeccak` outer proof), proves **one modular registry value** (`Rule` / `Gadget` / `TabOp`) in `AuroraCore`, registers it, and Gear 1 immediately deploys it across every guest ISA, zkML model, and chain contract.
