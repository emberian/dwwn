# 04 — The Unified Arrow Discipline, Judges, and Two-Gear Autoresearch

**Position in stack:** Compositional verification, presentation change, certificate checking, and automated optimization layer (`L1c`). Answers `wing2` §4.6 and §7 Q13–Q14, Q20.  
**Connects to:** [01 — Polarized Adjoint Core](01-polarized-adjoint-core.md) · [03 — Staging & Supercompilation](03-staging-nbe-and-supercompile.md) · [Proof Machine: Oracle Algebra](../proof-machine/02-oracle-algebra-and-hiding.md) · [Semantic OS: MetaBushel Ratchets](../semantic-os/01-panzk-semvm-and-zklean.md)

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
- **Computable Receiver (`Recv` in $L$):** `N : Nat` rounds, coin schedule `Coins : Fin N → CoinSpace`, message schema `Msg`, and deterministic `recv : P.Stmt → Transcript(Coins, Msg) → Option Q.Stmt`.
- **Ghost RBR Witness (`Ghost` in $G$, `0 Classical.choice`):** `Prop`-valued liveness predicate `Live : P.Stmt → Strat → Prefix → Prop` satisfying `Qsag/Oracle/FiatShamir.lean`'s constructive `RbrStateFunction` laws:
  1. `doomed_init`: $\neg \mathcal{P}.\mathsf{Meaning}(s) \to \neg \mathsf{Live}(s, P, [])$,
  2. `accept_live`: $\mathsf{recv}(s, \mathsf{tr}) = \mathsf{some}\;s' \wedge \mathcal{Q}.\mathsf{Meaning}(s') \to \mathsf{Live}(s, P, \mathsf{tr})$,
  3. `flip_bound`: from any doomed prefix $\neg \mathsf{Live}(s, P, \mathsf{pref})$ at round $i$, any `Nodup` list of round-$i$ coins restoring $\neg\neg \mathsf{Live}$ has length $\le \mathsf{badCard}(i)$ (`err(i) = badCard(i) / |Coins(i)|`).
- **Optional Hiding Fiber Bijection (`Hvzk` in $G$):** Measure-preserving involution/bijection $\varphi_{w_0, w_1}$ on the mask tape giving total-variation defect $\le \delta_{\text{zk}}$ on non-abort views (`0` for `ZKU1` `UniformPlan` and `QuickSilver`, $2^{-\lambda_{\text{smudge}}}$ for lattice drowning).

### 1.4 Single End-to-End Composition Theorem

Vertical translations re-index horizontal reductions (`pullback`), horizontal reductions compose sequentially by adding round lists and concatenating error vectors (`comp_sound`), parallel/batched claims compose via `Stage` / `RedGrid` / `any_sound`, and **one terminal Fiat–Shamir functor** $\mathsf{FS}_{\text{QROM}}$ maps any composite horizontal arrow $\mathcal{P} \Rightarrow_{(\vec{\epsilon}, \delta_{\text{zk}})} \mathbf{1}$ (ending at the trivial empty claim after `Opening`) to a standalone non-interactive argument with explicit state-restoration + sponge-indifferentiability error:

$$\epsilon_{\text{total}}(Q_{\text{ro}}) \;\le\; (Q_{\text{ro}} + R_{\text{rounds}}) \cdot \max_i \epsilon_i \;+\; \epsilon_{\text{extract}}(Q_{\text{ro}}) \;+\; \epsilon_{\text{sponge}}(Q_{\text{ro}})$$

Changing *any* single layer (swapping `GF(2^320)` $\to$ `GF(2^192)`, replacing `WordAndCo` with `ArxCo+skip`, swapping `Twist` for `Identity` memory on static pixel writes, or adding an outer `WhirKeccak` / `OuterLab71` wrap) swaps **one composable cell** in the derivation data without touching any upstream or downstream theorem!

---

## 2. Registered `Judge` Formats & Fail-Closed Refutations

Search algorithms (slotted e-graphs, SMT bitvector solvers, Gröbner basis engines, register allocators, `devsim` TCAD mesh solvers, polyhedral loop recognizers, LLM supercompilers) **never** enter the trusted computing base. Every search targets a registered **`Judge`** (`Obend.Judge.Class` hardened with `dragons-net` non-vacuity gates):

```
structure JudgeSpec (Obj Cert : Type[L]) where
  Clause   : Type[L]                           -- structured refusal reason
  Meaning  : Obj → Cert → Prop[G]              -- semantic contract established on .ok
  check    : Fuel → Obj → Cert → Verdict Clause -- total, deterministic checker in L
  sound    : ∀ r o c, check r o c = .ok → Meaning o c
  refutes  : Clause → Bool                     -- true when refusal proves ¬∃ c', Meaning o c'
  refuted  : ∀ r o c k, check r o c = .refused k → refutes k → ∀ c', ¬ Meaning o c'
  inhabited_good : Σ o c r, check r o c = .ok  -- blocks contradictory-premise vacuity!
  planted_bad    : Σ o c r k, check r o c = .refused k -- blocks trivial always-true checkers!
```

Notice the two mandatory anti-vacuity fields learned from `dragons-net` (`AssuranceChecks.lean`) and `obend`'s `AutoCert` post-mortem:
1. **`inhabited_good`:** Proves the judge's premises are satisfiable on at least one real object (catching `orb`'s contradictory universal-memory premises immediately).
2. **`planted_bad` + exact query binding:** The object `Obj` checked by `Judge` is the *literal AST* of the goal in $M_s / L$, never a re-extracted query that silently defaults unconstrained variables to `[0, 1]`!

---

## 3. Multi-Axis Cost Ledger & Theoretical Floor Accounting

Every `L` program and horizontal derivation `Deriv` evaluates under a pure **Cost Fold** (`CostVector`), calibrated to real hardware physics (isolated single-thread benchmark cores, RADV/Vulkan HBM bandwidth, Cancun EVM gas, Solana SBPFv3 CUs):

| Cost Axis | What It Counts | Hardware / Protocol Floor |
|---|---|---|
| `committedBits[alg]` | Physical bits committed per phase table $\times$ inverse code rate $\rho^{-1}$ | $\ge$ entropy of live non-deterministic advice + public boundary |
| `hbmBytesStreamed` | Total bytes read/written across prover passes (`passes × workingSetBytes`) | Memory-bandwidth wall (40B `GF(2^320)` passes stall multi-core scaling near `2×`; narrowing `320 → 192 → 128` cuts HBM traffic `2.5×`!) |
| `fieldMuls[alg]` | Prover & receiver multiplications by field/ring (`GF2_64`, `BinExt192`, `BinExt320`, `Fp61`, `Ext5`, `Ring71`) | Governs CPU/GPU compute & recursive verifier rows |
| `proofBytes` | Exact serialized transcript + Merkle/codeword fiber bytes | Governs L1 calldata (`16` / `40` EIP-7623 gas/byte; `1,232 B` Solana MTU) |
| `evmGas` / `sbpfCu` | Exact static `Jaune` EVM gas model (`OpeningGas`) and `trjitt` `stepBound` CUs | Must fit `< 3.5M` L1 gas (unbatched) and `< 1.4M` Solana CU |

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
