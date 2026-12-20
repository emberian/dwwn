# 01 — The Polarized Adjoint + Staged Core (`AuroraCore`)

**Position in stack:** Bottommost logical and operational foundation (`L0`). Every program, circuit, protocol derivation, ISA semantics, capability transition, multiplayer projection, and security reduction in *Aurora* is typed and checked inside this compact, Lean-`v4.37.1`-hosted core (`GNU AGPL-3.0`).  
**Connects to:** [Normative Architecture](../ARCHITECTURE.md) · [Engineering WorkDAG](../WORKDAG.toml) · [02 — SkewRig, Bunched Contexts & Sharing Shifts](02-skewrig-fip-and-memory.md) · [03 — Staging, NbE & Supercompilation](03-staging-nbe-and-supercompile.md) · [04 — Polygraphic Cells & Judges](04-arrows-refinement-and-judges.md) · [05 — UC, Agility & Evolution](05-uc-agility-evolution-and-open-world.md) · [06 — OPLSS Hypermechanization](06-oplss-hypermechanization-and-lean-monorepo.md) · [Archaeology 01 — Core Audits](../archaeology/01-displayed-self-core-and-audits.md) · [Archaeology 16 — Review Reconciliation](../archaeology/16-spec-review-reconciliation-and-semantics-first-architecture.md) · [Archaeology 18 — Proof Cold Water & External Specs](../archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md)

---

## 1. Structural Gaps in Vanilla Unstaged CIC & Single-Ring IRs

*Aurora* (named after "Ship" in Kim Stanley Robinson's *Aurora*) follows a strict human-and-machine division of labor: **humans author specifications, capability decompositions, and proof architectures directly in Aurora**, while automated tactics, supercompilers, and LLM workers emit **replayable certificates** (`ConvDag`, `DerivDag`, `FoldAcc`, `BidirectionalRatchetCert`) verified in linear or low-degree polynomial time by `aurorac-micro` and `ZkAurora`.

Using vanilla unstaged CIC or single-sorted circuit DSLs without substructural modes, multi-sorted arithmetic, or module opacity exposed five structural friction points across our prior repositories:

1. **Single-ring monoculture & parallel Rust/IR twins (`forbid_parallel_ir_twins = true`):** Lean's default runtime is boxed and reference-counted, while traditional zkVM DSLs force bitwise hashes, 64-bit machine words, binary towers, prime-field dot products, and capability handles into one homogeneous ring (or maintain separate single-sorted Region twins across 112 Rust crates with 300-line manual `receive_hom` proofs per module).
2. **Contagion of classical choice vs. Mathlib interoperability (`noncomputable`):** In single-mode CIC, mentioning a non-constructive existential—such as `[CWYZ26]` / `[DKT26]`'s proximity list witness `∃ P ∈ L, CloseTo w P` in `ArkLib`—marks enclosing records `noncomputable` and poisons executable extractors, yet banning `Classical.choice` repo-wide would sever interoperability with `Verified-zkEVM/ArkLib`, `CompPoly`, `BinaryJoltQed`, and Lean's `grind` tactic (`Lean.Grind.instIsPreorderNat`).
3. **The Fire Triangle (Herbelin 2005; Pédrot & Tabareau POPL 2020):** Unrestricted substitution, dependent elimination ($\Sigma$-projections / equality transport), and computational classical control ($\bar{\lambda}\mu\tilde{\mu}$ / multi-shot continuations / asynchronous protocol coroutines) are mutually inconsistent: a process $M$ capturing continuation $\alpha$ could yield $a_1$ to typecheck $p : B(a_1)$, backtrack, and yield $a_2$ with the same $p$, collapsing $B(a_1) \to B(a_2)$ and proving $0 = 1$.
4. **Kernel evaluation spikes & intermediate hiding-bank bloat:** Materializing concrete 385 KB byte lists via kernel `decide` burned 694 seconds and 32 GB of RAM (`5c581f27d`, resolved by symbolic length theorems and module opacity), while carrying `SealC` hiding mask banks through intermediate recursive steps (`fp-pcs.md`) spent 52.2% of recursive guest words (`17.33M` of `33.17M` words) re-evaluating blinding weights before switching intermediate recursion to transparent `Plain` mode with hiding strictly at external disclosure boundaries.

---

## 2. Mode Preorder, Structural Geometry, & Two-Gate Axiom Hygiene

`AuroraCore` is a **Four-Mode Polarized Adjoint & Staged Type Theory** `(L_SkewRig[Σ_alg] ⇄ K_μ~μ) < M_s < G` combining:
- **Adjoint mode preorder and shifts** (Reed 2009; Pruiksma & Pfenning; Licata–Shulman–Riley; Kavanagh–Sano–Pientka `Proto-Quipper-A` 2025; Hăvărneanu `CAL` 2026),
- **Polarized dual sequent processes and four `System D` sharing shifts** (Pédrot–Tabareau `∂CBPV` 2020; Downen–Ariola `System D` LMCS 2020),
- **Six-point non-associative fully-in-place `SkewRig` resource grades** ([`Aurora/Core/ModesAndGrades.lean`](../Aurora/Core/ModesAndGrades.lean): Marshall–Vollmer–Orchard 2022; Lorenzen–Gupta–Lindley 2026),
- **2LTT CwF-morphism staging + `Aff_M(Cell)` linear virtualization + `DeLaM` contextual boxes** (`Aurora/Meta/Stage.lean`: Kovács `CFTT` 2024; Wood `LNL NbE` TYPES 2025; Hu–Pientka `DeLaM` POPL 2025), and
- **Opaque-by-default Controlled Unfolding & Two-Gate Axiom Hygiene** ([`Aurora/Gate/NoScar.lean`](../Aurora/Gate/NoScar.lean), [`Aurora/Core/ABTAndCAM.lean`](../Aurora/Core/ABTAndCAM.lean): Gratzer et al.).

### 2.1 The Four-Mode Lattice `(L_SkewRig[Σ_alg] ⇄ K_μ~μ) < M_s < G`

Modes $m \in \mathcal{M}$ carry left structural rules $\sigma_L(m) \subseteq \{\mathsf{W}_L, \mathsf{C}_L\}$ (weakening and contraction on hypotheses), right structural rules $\sigma_R(m) \subseteq \{\mathsf{W}_R, \mathsf{C}_R\}$ (multiple conclusions / backtracking), and dependent-elimination permission $\mathsf{Dep}(m) \in \{\mathsf{true}, \mathsf{false}\}$ (`Aurora.Core.AuroraMode.capabilities`):

```
                   ┌────────────────────────────────────────────────────┐
                   │  G : Classical & Probabilistic Ghost Mode          │
                   │  • Structural: W_L, C_L, W_R, C_R (full LK)        │
                   │  • Host Lean Prop; #verify_soundness gate          │
                   │  • RBR Live sets, [CWYZ26]/[DKT26], UC games       │
                   └─────────────────────────▲──────────────────────────┘
                                             │ ↑^G_{M_s} (0 downward runtime flow:
                                             │  AuroraMode.ghost_no_downward_flow)
                   ┌─────────────────────────┴──────────────────────────┐
                   │  M_s (M0) : Staged Intuitionistic Meta Mode        │
                   │  • Structural: W_L, C_L; single conclusion; MLTT   │
                   │  • 2LTT Code ⇑^{M_s}_L A + Aff_M(Cell) virtualizer │
                   │  • DeLaM □(Φ ; Δ ⊢_L A) + ∂CBPV ThunkVal ↑^{M_s}_K │
                   └────────────▲─────────────────────────▲─────────────┘
        ⇑^{M_s}_L A (2LTT term  │   (NO Ty_{M_s} → Ty_L   │  ↑^{M_s}_K B (ThunkVal B)
        bijection quote/splice) │    downward type shift!)│  ↓^{M_s}_K (Force) & Co-Telescopes
        & □(Φ ; Δ ⊢_L A)        │                         │
       ┌────────────────────────┴─────────┐     ┌─────────┴────────────────────────┐
       │  L_SkewRig[Σ_alg] : Multi-Sorted │ ⇄   │  K_μ~μ : Polarized Demand &      │
       │    Positive Value & Wire Mode    │     │    Process Mode (λ̄μμ̃ / BiCTree)  │
       │  • 6-pt FIPGrade {0,uniq,lin,    │     │  • Verifier pullbacks α ↦ W^⊤α   │
       │    linExact,ω,⊥} + (phase, sec)  │     │    (0 committed cells, exact RBR)│
       │  • Native BitVec w, Cap, AlgRegime     │  • pcmCore delimited Resumptions │
       │  • Guaranteed closure-free       │     │    & A^+ \ B^-(α̂) half-cuts     │
       └──────────────────────────────────┘     └──────────────────────────────────┘
```

Three structural laws govern this geometry:

1. **Three Distinct Cross-Mode Structures at $M_s$ (Never Conflated — [Archaeology 16 §1](../archaeology/16-spec-review-reconciliation-and-semantics-first-architecture.md)):**
   - *Generative 2LTT `Code A` ($\Uparrow^{M_s}_L A$):* CwF-morphism term bijection $\mathsf{Tm}_L(\Theta \mathbin{;} \mathsf{emp}_\ast, A) \cong \mathsf{Tm}_{M_s}(\Theta, \Uparrow^{M_s}_L A)$ (`quote`/`splice`), with **no** downward type functor $\mathsf{Ty}_{M_s} \to \mathsf{Ty}_L$—guaranteeing that meta-level closures, monads, and typeclasses normalize away completely at compile time;
   - *Intensional Contextual Code ($\square(\Phi \mathbin{;} \Delta \vdash_L A)$):* `DeLaM` comonadic AST box supporting open pattern-matching, gate/degree analysis, and `SlottedEgglog` rewriting across the closed staging boundary;
   - *Call-by-Push-Value Process Thunks ($\uparrow^{M_s}_K B$ / `ThunkVal B`):* Aram's `∂CBPV` right adjoint suspending `K` processes and demand co-telescopes into pure inert $M_s$ values.
2. **Ghost Isolation (`ghost_no_downward_flow`) & Two-Gate Axiom Hygiene ([`Aurora/Gate/NoScar.lean`](../Aurora/Gate/NoScar.lean)):**
   There is **no** runtime elimination from $G$ into $M_s$, $L$, or $K$ (`CanFlowRuntime .G m = false` for all $m \neq .G$). Because $G$ assertions denote host Lean `Prop`s directly and never run in conversion, `AuroraCore` bypasses the Abel–Coquand (LMCS 2020) normalization counterexample for impredicative definitionally irrelevant `Prop` and enforces two crisp compile-time verification gates:
   - **`#verify_executable`** (alias **`#verify_constructive`**): enforces kernel axiom cone $\subseteq \{\texttt{propext}, \texttt{Quot.sound}\}$ **only** (`0 Classical.choice`, `0 sorryAx`, `0` compiler-trust hooks `Lean.ofReduceBool` / `Lean.ofReduceNat` / `Lean.trustCompiler`, plus anti-vacuity checks) across all `L`, `K`, and `M_s` executable definitions, extractors, and decision procedures—**keeping `Lean.Grind.instIsPreorderNat` (`grind`) intact**!
   - **`#verify_soundness`**: permits $\{\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}\}$ (`0 sorryAx`, `0` custom user axioms, `0` compiler-trust hooks, non-vacuous theorem types) on `G`-mode `Prop` proofs so external Lean 4 verified mathematics (`Verified-zkEVM/CompPoly`, `Verified-zkEVM/ArkLib` `[CWYZ26]`/`[DKT26]`, `BinaryJoltQed`, Mathlib proximity bounds) composes seamlessly without `noncomputable` contagion.
3. **Homoiconic 4-Mode Collapse (`M_s ≡ M0`) & Proof-Relevant `Type`-Valued Higher Cells:**
   Via `LevitationSelf` (`GIDesc` descriptions self-levitated at `U_0`, erasing `TypedCode` to a 31-bit `CamHandle` at runtime), `M0` hosts arbitrary-depth monitors, tactics, and supercompilers without an infinite stage ladder. Meanwhile, decoupling `FIPGrade.zero` (`0`-word physical erasure via [`Aurora/Core/GIDesc.lean`](../Aurora/Core/GIDesc.lean) `Orn₀`) from `Prop` truncation keeps 3-cells (rewrites/simulations carrying computational `pushWit` and `migrateResumption` maps) and 4-cells (certificate superoptimizations) **proof-relevant in `Type`**.

---

## 3. Dissolving the Fire Triangle & Co-Dependent Half-Cuts

### 3.1 Value Dependency vs. `ThunkVal` Process Dependency (`∂CBPV`)

MLTT coexists soundly in $M_s$ alongside full $\bar{\lambda}\mu\tilde{\mu}$ control, verifier pullbacks, and asynchronous half-turns in $K$:

1. **Index restriction by mode:** Dependent families $x : A \vdash_{M_s} B(x) : \mathcal{U}_\ell$ may **only** be indexed by single-conclusion value modes ($M_s$, or `FIPGrade.zero` contemplative indices).
2. **Aram's Thunk Rule ($\uparrow^{M_s}_K B$ / `ThunkVal B`):** An active process $\Gamma \vdash_K P : B \mid \Delta$ cannot be substituted directly into $B(x)$, but the right-adjoint shift suspends it into an inert value thunk:
   $$\frac{\Gamma_{M_s} \vdash_K P : B \mid \Delta_{M_s}}{\Gamma_{M_s} \vdash_{M_s} \mathsf{thunk}(P) : \uparrow^{M_s}_K (B \mid \Delta_{M_s})}$$
   Because `thunk(P) : ThunkVal B` neither executes nor captures continuations until forced in $K$, $M_s$ and $G$ freely index relational Hoare, `BiCTree` bisimulation, and `RbrGhost` predicates over `thunk(P)` without triggering Herbelin's $\Sigma$-degeneracy.
3. **Synchronized Dependent `let` (`∂CBPV`):** Eliminating a forced positive computation $t : \downarrow^K_{M_s} A$ into $X(x)$ binds `let x := t in X(x)` synchronously, reducing only on thunkable values $t = \mathsf{ret}(v)$.

### 3.2 Negative Co-Dependent Co-Telescopes & Subtractive Half-Cuts ($A^+ \setminus_\alpha B^-(\hat{\alpha})$)

In polarized `L^+ ⇄ K^-`, positive producers $v : A^+$ (witness cells, capability tokens, sender half-turns) pair against negative consumers/coterms $\alpha : A^-$ (continuations, verifier evaluation functionals, method selectors) via explicit polarized cuts $\langle v \mid A : s \mid \alpha \rangle$:

- **Positive Dependent Telescope ($\Sigma_{x : A^+} B^+(x)$):** Producer chooses $v : A^+$; payload has type $B^+(v)$.
- **Negative Co-Dependent Co-Telescope ($\Pi^\perp_{\alpha : A^-} B^-(\hat{\alpha})$) & Subtractive Half-Cut ($A^+ \setminus_\alpha B^-(\hat{\alpha})$):** Consumer/verifier supplies coterm observation channel $\alpha : A^-$ (suspended as demand index $\hat{\alpha} : \uparrow^{M_s}_{K^-} A^-$), and the producer's backward obligation or residual co-state has type $B^-(\hat{\alpha})$.

Three core mechanisms in `Aurora` are direct inhabitants of this co-dependent dual:
1. **`K^-` Reverse-Mode Coterm Pullbacks (`shiftPullback` / `pullCoterm`):** The verifier supplies output linear evaluation functional $\alpha \in (\mathbb{F}^n)^*$ (or random point $r$), and the layer pulls $\alpha \mapsto W^\top \alpha$ backwards virtually for **`0` committed cells** while tracking exact degree growth and round-by-round (`RBR`) soundness error.
2. **Prefix-Causal Public-Coin Reductions (`RbrGhost` in [`Aurora/Proof/PresSquares.lean`](../Aurora/Proof/PresSquares.lean)):** At round $i$, the verifier environment supplies coin $c_i \in \mathsf{Coins}(i)$, indexing the residual claim obligation $\mathsf{Claim}_{i+1}(c_i)$.
3. **Asynchronous Multi-Party Subtractive Half-Cuts (`coCut` / `parkCut` / `fillCut` / `PendingCut`):** Party A publishes a proved half-turn $A^+ \setminus_\alpha B^-(\hat{\alpha})$ (`CoReceipt` / `SoonSlot`) carrying a typed negative hole waiting for a counterparty coterm fill satisfying the residual capability membrane.

---

## 4. Intrinsically Multi-Sorted `L ⇄ K` Normal Form & 15-Tag `ABT(KernelOp)`

### 4.1 Multi-Sorted `(Φ ; Δ)` Syntax, `bridgeCut`, & Three Folds (`Aurora/Core/Syntax.lean`)

To eliminate single-ring monoculture and parallel Region twins (`forbid_parallel_ir_twins = true`), `Aurora.Core.Syntax` defines one **intrinsically multi-sorted** de-Bruijn normal form typed over two-zone bunched contexts $(\Phi \mathbin{;} \Delta)$:

- **Native Multi-Sorted Carrier Types (`Aurora.Core.Syntax.Ty`):**
  - `.word (w : Nat)` backed directly by Lean `BitVec w` (`bv_decide` / `omega`, `0` bit-unpacking loops);
  - `.bool` (`Bool`), `.unit` (`Unit`), `.addr` (`BitVec 64`), and `.cap` (`CapHandle`);
  - `.alg (r : Sig.Regime)` backed by `Sig.Carrier r` with a lawful `CommRingModel` instance across binary towers (`GF(2^64)`, `GF(2^192)`, `GF(2^256)`, `GF(2^320)`), prime fields (KoalaBear, Goldilocks, $\mathbb{F}_{p_{61}}$, $\mathbb{F}_{p_{136}}$, $q = 2^{176}-233$), and Galois rings.
- **Polarized `System D` Shifts, Machine Ops, & Straight-Line Cross-Regime `bridgeCut`:**
  - $\downarrow^+ A$ (`shiftCommit`): materializes and commits a wire/cell in Fiat–Shamir phase $p$, resetting algebraic degree to `1`;
  - $\uparrow^- B$ (`shiftPullback` / `pullCoterm`): pulls a verifier evaluation coterm $\alpha \mapsto W^\top\alpha$ or affine linear form backwards virtually with **`0` committed cells**, tracking exact degree and `RBR` error;
  - $\downarrow_{\text{need}} A$ (`letVal`): `gs`-monoidal call-by-need DAG sharing (`letVal_commute_disjoint`), paired with $\uparrow_{\text{coneed}}$ control join-points;
  - $A^+ \setminus_\alpha B^-(\hat{\alpha})$ (`coCut` / `parkCut` / `fillCut`): asynchronous subtractive half-cuts (`PendingCut`);
  - Structured machine & control primitives: `readReg`, byte-width-accurate `memLoad`, active-arm `gammaMux`, bounded `thetaLoop`, and duplicate-free snapshot `parCommit`;
  - **Straight-Line `bridgeCut` (`bridgeCut_shared_bits_sound`):** hands a shared $\{0, 1\}^w$ bit or small-limb boundary witness across distinct algebraic regimes via verified bit-injection / Slot-First `BitZ` v4 `MappedSumcheck` ($b \mapsto (1-b)\cdot 1 + b \cdot g$) and Frigo–Shelat dual-basis projections—achieving **`0` inner Merkle trees, `0` verifier-in-circuit recursion tax, and `0` `SuperNeo`/`LaBinius` rewinding**.
- **3-Index Relational Context Splitting & Judgment-Enforced `(fip, phase, sec)`:**
  - Context splitting over $(\Phi \mathbin{;} \Delta)$ uses Wood's **3-index relational predicates** (`SplitCtx`, `SplitView` in [`Aurora/Core/BunchedUmem.lean`](../Aurora/Core/BunchedUmem.lean)), eliminating 1-index functional-split `Eq.rec` cast traps;
  - Every typing derivation enforces `(fip : FIPGrade, phase : Nat, sec : SecrecyLabel)`: forbidding `.zero` in runtime evaluation, preventing Phase-2 Fiat–Shamir challenge squeezes from commuting ahead of Phase-1 commitments, and guaranteeing `secrecy_noninterference_pub`.
- **Three Folds Over One Normal Form:**
  1. **`evalSem`**: total operational transition returning `StepOutcome × StepObs` (with syntactically computed hardware leakage/capability predicates `isDoitSafe` and `specCapSafe`, active-arm `gammaMux`, duplicate-free snapshot `parCommit`, and byte-width-accurate `memLoad`);
  2. **`costDynamicWcet`**: worst-case dynamic execution budget (`gammaMux = max`), gating `seL4-RT` `SchedCtx` donations;
  3. **`costStaticCircuit`**: committed witness cells, algebraic degree, and lookup ports (`gammaMux = sum`), gating proof-system schedules and `RatchetGate` upgrades.

### 4.2 Second-Order `ABT(KernelOp)` & `65535`-Saturated `CamSummary64` ([`Aurora/Core/ABTAndCAM.lean`](../Aurora/Core/ABTAndCAM.lean))

At the homoiconic kernel/elaborator stratum, `AuroraCore` collapses `DisplayedSelf`'s 37-constructor natural-deduction AST down to **12 orthogonal logical operators + 3 global/scalar/judge ports (15 `KernelOp` tags `1..15`)** over one valence-indexed Second-Order Abstract Binding Signature (`ABT := bvar(i) | node(op, ScopedKids (op.valence))`, Fiore–Plotkin–Turi 1999; Zeilberger 2009; Abel–Pientka 2013):

| `KernelOp` Group | Operators (Count) | What It Unifies & Eliminates |
|---|---|---|
| **0. Generic `ABT` Spine** | `bvar(i)` + `ScopedKids` *(carrier)* | **Capture-avoiding `rename`, parallel `subst` (all 4 fusion laws), `65535`-saturated `CamSummary64`, and payload-mixed `hash36` are proved ONCE for all `op : KernelOp`!** |
| **1. Universes & Globular Cells** | `Univ(ℓ, isGhost)` · `Hom` · `Coh(n)` **(3)** | Stratified universes (`Prop_G` in $G$) + Finster–Mimram `CaTT` `Type`-valued $(\omega, \omega)$-polygraph cells across all dimensions $k \in \mathbb{N}$. |
| **2. Uniform Positive Data (`Data⁺`)** | `Data(d, n)` · `Con(tag, n)` · `ElimPos(s, brs)` **(3)** | **Replaces 24 constructors!** `Empty`, `Unit`, `Bool`, `A + B`, graded `Σ (x :^q A) B(x)`, Forded `Eq`, `Box`, and `IBox` are all `GIDesc` descriptions with one catamorphism. |
| **3. Uniform Negative Codata (`Codata⁻`)** | `Codata(c, n)` · `Cocase(arms)` · `Obs(sel, n)` **(3)** | **Replaces 10+ constructors!** Dependent `Π (x :^q A) B(x)`, lazy negative records (`OpenSuite`), coalgebras `NuBox`, `Comp`, and co-dependent `CoReceipt` co-telescopes. |
| **4. Zero-Cost Extrinsic Refinement** | `Isect(form)` (`ty`/`ipair`/`iprojL`/`iprojR`) **(1)** | Syntactic erasure identity `erase w = erase p` (`SynIsect.lean`), hosting `Refined`, `Orn₀` zero-word ornaments, `MuLev` self-levitation, and `WhereStatic` modules. |
| **5. Polarized Shifts & Sequent Cut** | `Shift(adj)` · `Cut(pol)` **(2)** | Mode/sharing shifts (`↓⁺`, `↑⁻`, `↓_need`, `↑_coneed`, `⇑^{M_s}_L`, `↑^{M_s}_K`, `↓^{M_s}_K`, `↑^G_{M_s}`, `□_DeLaM`) and deterministic `System D` cuts $s \in \{+, -, \wedge, \vee\}$. |
| **6. Globals, Machine Words & Judges** | `Const(sym)` · `Prim64(p)` · `CertCut(j)` **(3)** | Controlled-Unfolding constants, native machine scalar/bitvector operations, and constant-size reflective `JudgeSpec` certificate cuts. |

Every `AuroraCAM` arena node packs `CamSummary64` (`tag(6b) | grade(3b) | looseB(1b) | hasGhost(1b) | sealSym(1b) | maxLooseBVar(16b) | hash36(36b)`), **saturating `maxLooseBVar` at `65535`** (eliminating modulo-`65536` wraparound on deep binders in `open_cutoff_substAt_bypass`) and **mixing literal and symbol payloads** (`Prim64` literals, `Const` IDs, `Data`/`Codata`/`CertCut` indices) directly into `hash36` so distinct constants never collide into one hash bucket.

---

## 5. Opaque-by-Default Controlled Unfolding (Killing the 32 GB Kernel Wall)

Aurora pairs **Lean `v4.37.1`'s native `module` / `public section` / `@[expose]` opacity** (at the host meta-level) with **Gratzer / `AnTT` Per-Symbol Controlled Unfolding** inside `AuroraCore`, `aurorac-micro`, and `ZkAurora` ([`Aurora/Core/ABTAndCAM.lean`](../Aurora/Core/ABTAndCAM.lean), [`Aurora/Proof/PresSquares.lean`](../Aurora/Proof/PresSquares.lean)):

1. **Sealed by default with upward phase entailment ($\mathcal{U}_{\text{sig}(c)} \subseteq \mathcal{U}_{\text{body}(c)}$):** Every top-level definition `def c : A_c := body_c` checks its public signature `A_c` under minimal unfolding $\mathcal{U}_{\text{sig}(c)}$ and seals `body_c` behind symbol $\Upsilon_c$. Mentioning `c` opaquely ($c \notin \mathcal{U}$) treats `.Const c` as an $O(1)$ atomic neutral; unlocking $c \in \mathcal{U}$ enforces $\mathcal{U}_{\text{body}(c)} \subseteq \mathcal{U}$ while keeping private helpers sealed.
2. **1-Cycle `sealSym == false` Phase Invariance & Recorded-Read Traces (`trace_sound_exact`):** Whenever `(summaryOf t).sealSym = false`, controlled evaluation and conversion are provably invariant across unfolding sets (`phase_invariant_of_no_sealSym`). Modifying a proof or sealed definition body that downstream theorems treated opaquely invalidates **zero** downstream declaration caches (`trace_sound_exact`).

---

## 6. Arena-Memoized `ConvDag`, Schematic `DerivDag`, & Dual-Kernel Self-Verification

### 6.1 Search-Free `ConvDag`, Schematic `RuleSchema` `DerivDag`, & `CertCut` (`Aurora/Core/JudgeSpec.lean`)

1. **`CamHandle`-Indexed `ConvDag` (`budget - 1`):** Conversion certificates replay $\beta\delta\iota\zeta$-reduction, congruence, and `openSealedBody` steps memoized directly over `CamHandle` DAG nodes in $O(|C|)$ steps with strictly decremented fuel (`budget - 1`), preventing exponential tree re-traversal over shared subterms.
2. **Finite First-Order Schematic `RuleSchema` & `DerivDag` (`0` Host `Prop` Closures):** Admitted inference rules are finite first-order schemas over explicit pattern metavariables (`Pattern`, `matchPattern`, `applySubst`) rather than opaque Lean `Prop` closures or infinite ground `RuleEntry` tables—making `checkDerivDag` a pure, total finite checker compilable straight into `L` (`aurorac-micro` and `ZkAurora`).
3. **Reflective `CertCut` & `LobCost` Sharpness:** Domain-specific equivalence and arithmetic obligations discharge via registered `JudgeSpec` checkers (`R_lrat_rup`, `R_farkas`, `R_grobner`, `R_mbp_equiv`, `SlottedCert3`), with `lob_cost_necessary` enforcing explicit trust-cone accounting across reflective extensions.

### 6.2 Independent Verification Kernels & Runtime Footprint

1. **Lean `v4.37.1` Host Kernel + Two-Gate `NoScar` + External Checkers:** All specifications, `Aurora.Core` / `Aurora.Proof` / `Aurora.OS` / `Aul4` theorems, and `aurora-audit` vertical smoke welds check under Lean `v4.37.1` (`#verify_executable` and `#verify_soundness` in [`Aurora/Gate/NoScar.lean`](../Aurora/Gate/NoScar.lean), re-checkable via `leanchecker` and Rust `nanoda`).
2. **Independent Paranoid Checker (`aurorachk`, `#![forbid(unsafe_code)]`, `0` external crates):** Standalone diversity verifier checking emitted `.aur` `AuroraCAM` / `ConvDag` / `DerivDag` bundles from scratch (`0` `G → L` mode leaks, `65535`-saturated handle/binder bounds).
3. **In-ZK & On-Device Self-Verifiers (`ZkAurora` + `< 150 KB` `aurorac-micro`) & OpenTheory Bridge (`HolMeta`):** `checkConvDag`, `checkDerivDag`, and `Aurora.Meta.Stage` compile down Aurora's own `L` spine into a compact 12-region `SemVm` book (`ZkAurora`) and `< 150 KB` zero-GC `aurorac-micro` resident inside live `Lair`s, paired with OpenTheory import landing constructive HOL4/CakeML/HOL-Light (`s2n-bignum`) articles in $M_s$ and `SELECT_AX` articles cleanly in ghost mode $G$.
