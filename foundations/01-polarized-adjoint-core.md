# 01 — The Polarized Adjoint + Staged Core (`AuroraCore`)

**Scope.** The core supplies judgments for typed programs, binding syntax and executable graphs. A translation between them needs its own preservation result.
**Connects to:** [Normative Architecture](../ARCHITECTURE.md) · [Engineering WorkDAG](../WORKDAG.toml) · [02 — SkewRig, Bunched Contexts & Sharing Shifts](02-skewrig-fip-and-memory.md) · [03 — Staging, NbE & Supercompilation](03-staging-nbe-and-supercompile.md) · [04 — Polygraphic Cells & Judges](04-arrows-refinement-and-judges.md) · [05 — UC, Agility & Evolution](05-uc-agility-evolution-and-open-world.md) · [06 — OPLSS Hypermechanization](06-oplss-hypermechanization-and-lean-monorepo.md) · [Archaeology 01 — Core Audits](../archaeology/01-displayed-self-core-and-audits.md) · [Archaeology 16 — Review Reconciliation](../archaeology/16-spec-review-reconciliation-and-semantics-first-architecture.md) · [Archaeology 18 — Proof Cold Water & External Specs](../archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md)

---

## 1. Structural Gaps in Vanilla Unstaged CIC & Single-Ring IRs

The [hosted frontend](../docs/SURFACE.md) lets authors write programs and specifications in Lean. Search may suggest a rewrite or proof. Replay checks the evidence for a particular judgment.

Using vanilla unstaged CIC or single-sorted circuit DSLs without substructural modes, multi-sorted arithmetic, or module opacity exposed four structural friction points across our prior repositories:

1. **Single-ring monoculture & parallel Rust/IR twins (`forbid_parallel_ir_twins = true`):** Lean's default runtime is boxed and reference-counted, while traditional zkVM DSLs force bitwise hashes, 64-bit machine words, binary towers, prime-field dot products, and capability handles into one homogeneous ring (or maintain separate single-sorted Region twins across 112 Rust crates with 300-line manual `receive_hom` proofs per module).
2. **Constructivity.** Classical propositions can occur in erased proofs. Extracting runtime data using classical choice requires special care. The executable manifest checks transitive dependencies separately from the default theorem policy.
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
                   │  • Host Lean Prop and Mathlib soundness project   │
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
       │    linExact,ω,⊥} + (phase, sec)  │     │    (linear case, no residuals)   │
       │  • Native BitVec w, Cap, AlgRegime     │  • pcmCore delimited Resumptions │
       │  • First-order residual target   │     │    & subtractive half-cuts       │
       └──────────────────────────────────┘     └──────────────────────────────────┘
```

The diagram separates three architectural roles. [Staging](03-staging-nbe-and-supercompile.md) gives the scope of their current realizations.

1. **Three Distinct Cross-Mode Structures at $M_s$ (Never Conflated — [Archaeology 16 §1](../archaeology/16-spec-review-reconciliation-and-semantics-first-architecture.md)):**
   - *Generative 2LTT `Code A` ($\Uparrow^{M_s}_L A$):* CwF-morphism term bijection $\mathsf{Tm}_L(\Theta \mathbin{;} \mathsf{emp}_\ast, A) \cong \mathsf{Tm}_{M_s}(\Theta, \Uparrow^{M_s}_L A)$ (`quote`/`splice`), with **no** downward type functor $\mathsf{Ty}_{M_s} \to \mathsf{Ty}_L$—guaranteeing that meta-level closures, monads, and typeclasses normalize away completely at compile time;
   - *Intensional Contextual Code ($\square(\Phi \mathbin{;} \Delta \vdash_L A)$):* `DeLaM` comonadic AST box supporting open pattern-matching, gate/degree analysis, and `SlottedEgglog` rewriting across the closed staging boundary;
   - *Call-by-Push-Value Process Thunks ($\uparrow^{M_s}_K B$ / `ThunkVal B`):* Aram's `∂CBPV` right adjoint suspending `K` processes and demand co-telescopes into pure inert $M_s$ values.
2. **Ghost isolation.** `ghost_no_downward_flow` constrains the mode preorder. The [`aurora-lint` policy](06-oplss-hypermechanization-and-lean-monorepo.md) independently checks compiled declarations and selected constructive exports.
3. **Quotation.** The exact arena decoder below supplies the typed execution boundary. The specialized [levitation results](../Aurora/Core/Levitation.lean) for pure Word64 forms do not establish arbitrary program identity or resident self-hosting.

---

## 3. Dissolving the Fire Triangle & Co-Dependent Half-Cuts

### 3.1 Value Dependency vs. `ThunkVal` Process Dependency (`∂CBPV`)

The design restricts what may index a family when a process can capture its continuation. The [dependent CBPV calculus](../Aurora/Core/DependentCBPV.lean) and the operational core have separate judgments.

1. **Index restriction by mode:** Dependent families $x : A \vdash_{M_s} B(x) : \mathcal{U}_\ell$ may **only** be indexed by single-conclusion value modes ($M_s$, or `FIPGrade.zero` contemplative indices).
2. **Aram's Thunk Rule ($\uparrow^{M_s}_K B$ / `ThunkVal B`):** An active process $\Gamma \vdash_K P : B \mid \Delta$ cannot be substituted directly into $B(x)$, but the right-adjoint shift suspends it into an inert value thunk:
   $$\frac{\Gamma_{M_s} \vdash_K P : B \mid \Delta_{M_s}}{\Gamma_{M_s} \vdash_{M_s} \mathsf{thunk}(P) : \uparrow^{M_s}_K (B \mid \Delta_{M_s})}$$
   Because `thunk(P) : ThunkVal B` neither executes nor captures continuations until forced in $K$, $M_s$ and $G$ freely index relational Hoare, `BiCTree` bisimulation, and `RbrGhost` predicates over `thunk(P)` without triggering Herbelin's $\Sigma$-degeneracy.
3. **Synchronized Dependent `let` (`∂CBPV`):** Eliminating a forced positive computation $t : \downarrow^K_{M_s} A$ into $X(x)$ binds `let x := t in X(x)` synchronously, reducing only on thunkable values $t = \mathsf{ret}(v)$.

### 3.2 Negative Co-Dependent Co-Telescopes & Subtractive Half-Cuts ($A^+ \setminus_\alpha B^-(\hat{\alpha})$)

In polarized `L^+ ⇄ K^-`, positive producers $v : A^+$ (witness cells, capability tokens, sender half-turns) pair against negative consumers/coterms $\alpha : A^-$ (continuations, verifier evaluation functionals, method selectors) via explicit polarized cuts $\langle v \mid A : s \mid \alpha \rangle$:

- **Positive Dependent Telescope ($\Sigma_{x : A^+} B^+(x)$):** Producer chooses $v : A^+$; payload has type $B^+(v)$.
- **Negative Co-Dependent Co-Telescope ($\Pi^\perp_{\alpha : A^-} B^-(\hat{\alpha})$) & Subtractive Half-Cut ($A^+ \setminus_\alpha B^-(\hat{\alpha})$):** Consumer/verifier supplies coterm observation channel $\alpha : A^-$ (suspended as demand index $\hat{\alpha} : \uparrow^{M_s}_{K^-} A^-$), and the producer's backward obligation or residual co-state has type $B^-(\hat{\alpha})$.

[`coPi_facet_dependent_protocol_typed`](../Aurora/Core/DependentTyping/Invariants.lean) gives a Word64 co-server with two thunked coterm applications whose residual types are nonconvertible. The operational `Ty.coCut` instead carries a unary `PendingCutVal`. `parkCut` saves a ticket and `fillCut` checks demand words and any expected plug, trapping on mismatch. Lowering a general dependent co-telescope to these tickets remains open.

For graph execution the `K⁻` demand is a cotangent. [OpenHypergraph](../Aurora/Core/OpenHypergraph.lean) shares `CsrOpenHypergraph` with the executable path. [OpticVerifier](../Aurora/Surface/OpticVerifier.lean) inserts explicit copies and drops and compiles scalar graphs to `CompiledOptic`. `compileSurfOptic_sound` gives monogamy and the JVP/VJP pairing on successful, dimension-matched runs. The linear path can omit residuals. A general equality between source `evalSem` and the graph still needs proof.

---

## 4. Intrinsic terms and the checked arena

### 4.1 Multi-Sorted `(Φ ; Δ)` Syntax, `bridgeCut`, & Three Folds (`Aurora/Core/Syntax.lean`)

To eliminate single-ring monoculture and parallel Region twins (`forbid_parallel_ir_twins = true`), `Aurora.Core.Syntax` defines one **intrinsically multi-sorted** de-Bruijn normal form typed over two-zone bunched contexts $(\Phi \mathbin{;} \Delta)$:

- **Native Multi-Sorted Carrier Types (`Aurora.Core.Syntax.Ty`):**
  - `.word (w : Nat)` backed directly by Lean `BitVec w` (`bv_decide` / `omega`, `0` bit-unpacking loops);
  - `.bool` (`Bool`), `.unit` (`Unit`), `.addr` (`BitVec 64`), and `.cap` (`CapVal`),
  - `.alg r` backed by `Sig.Carrier r` with the signature’s ring operations.
- **Polarized `System D` Shifts, Machine Ops, & Straight-Line Cross-Regime `bridgeCut`:**
  - $\downarrow^+ A$ (`shiftCommit`): materializes and commits a wire/cell in Fiat–Shamir phase $p$, resetting algebraic degree to `1`;
  - `virtPullbackLin_zero_committed_cells` covers a forced virtual linear pullback of a public algebra expression with empty Δ. Its degree is the maximum of one and the expression degree.
  - `letNeed` binds a shared computation.
  - `parkCut` and `fillCut` implement the unary ticket discipline of §3.2.
  - Structured machine & control primitives: `readReg`, byte-width-accurate `memLoad`, active-arm `gammaMux`, bounded `thetaLoop`, and duplicate-free snapshot `parCommit`;
  - `bridgeCut_shared_bits_sound` evaluates a public bridge on any literal bit vector and returns its two embeddings. A protocol using these values must separately verify the claimed cross-regime relation.
- **Admission.** A raw `Term Sig Φ Δ p q a s` records input and output phases, result type and secrecy. Resolution of the context split alone permits programs that fail admission. [`elabSurfTermAt_admitted`](../Aurora/Surface/TermElab.lean) gives the requested entry phase, exact bindings and, for a public result, `isIfcSafe`. `Term.evalPublic?` checks both exactness and information flow. `evalPublic?_noninterference` compares publicly agreeing environments from the same initial machine. A checked program can still trap. Exact use on complete syntactic paths gives no delivery guarantee after a trap.
- **Three folds over a term**
  1. `evalSem` returns `StepOutcome × StepObs` including the executed branch.
  2. `costDynamicWcet` takes the larger branch cost in the model.
  3. **`costStaticCircuit`**: committed witness cells, algebraic degree, and lookup ports (`gammaMux = sum`), gating proof-system schedules and `RatchetGate` upgrades.

### 4.2 The 15-op kernel in the 24-tag arena

[`ABT(KernelOp)`](../Aurora/Core/ABTAndCAM/Kernel.lean) has variables and valence-indexed children. Its fifteen heads comprise `Univ`, `Hom`, `Coh`, `Data`, `Con`, `ElimPos`, `Codata`, `Cocase`, `Obs`, `Isect`, `Shift`, `Cut`, `Const`, `Prim64` and `CertCut`. [`AuroraOp`](../Aurora/Core/ABTAndCAM/Operators.lean) embeds these and adds register read, load, commitment, squeeze, bridge, mux, loop, parallel commitment and subtractive cut.

`HomoiconicArena` validates references to earlier slots, valences, uniqueness and cached information. [`CamSummary64v2`](../Aurora/Core/ABTAndCAM/Header.lean) packs the five-bit tag, `hasHid`, `hasGhost`, `sealSym`, `freeDepth16` and `hash40`. Depth zero means closed, k + 1 denotes maximum loose index k below saturation, and 65535 stays saturated under binders. [`findExactAux_iff`](../Aurora/Core/ABTAndCAM/Intern.lean) identifies a full structural match in the valid prefix after bucket filtering.

### 4.3 From a handle to a run

[`ArenaDecoder`](../Aurora/Core/ArenaDecoder.lean) uses wire instances for regimes and carriers. Supply the expected Φ, Δ, phases, result sort and label. `read_iff` returns the term exactly when `Rep` and `Admit` hold. `Rep.unique` fixes syntax. [Admission](../Aurora/Core/ArenaDecoder/Contract.lean) checks information flow, exact use and unit squeeze steps. A phase inequality alone cannot establish which transcript prefix supplied a value.

`quoteAdmitted_total_and_rep` takes an admitted body, a valid starting arena and `Fits`. `runPublic_iff` adds the public label and an occurrence budget on the expanded tree. Its outcome agrees with `evalSem`, observations included. [`quotePublicTerm_sound`](../Aurora/Surface/ProtocolArena.lean) exercises this with open Φ and empty Δ. Sharing can make the number of slots much smaller than the occurrence budget.

---

## 5. Controlled unfolding

Host `module` opacity and object-language unfolding are separate controls. [`phase_invariant_of_no_sealSym`](../Aurora/Core/ABTAndCAM/Unfolding.lean) needs `EnvSealConsistent` and a clear seal summary. Conversion needs both summaries clear. The [dependent calculus](../Aurora/Core/DependentTyping/Confluence.lean) proves `ParRedABT.confluent` for two paths under a common environment and unfold set, with the safety conditions of its own reduction rules.

---

## 6. Checker boundaries

| Checker | What success establishes |
|---|---|
| [Lean tape replay](../Aurora/Core/JudgeSpec.lean) | `checkConvTape_sound` gives raw `ConvRel E U` for the readbacks. `checkArenaDerivTape_sound` interprets the ground conclusion under `SoundRules`. Dependent typing requires separate evidence. |
| [AURM](../Aurora/MicroKernel/AuroracMicro.lean) | The default checker pins a derivation to the converted pair. The [C99 implementation](../c99/aurorac_micro.c) has differential tests. [Logical size and measured footprint](03-staging-nbe-and-supercompile.md) have different scopes. |
| [Rooted book](../Aurora/Lithium/ZkBook.lean) | A satisfied circuit decodes to a bundle and tapes that the kernel's conversion and derivation checkers accept, and to a refutation of the public formula. The receiver checks the public statement itself. Cut contraction, congruence sweeps and polynomial steps have no rows. |
| Proposed independent `aurorachk` | A separate implementation would need to decode the same expected scope, policy, budget and goal and reproduce rejection as well as acceptance. |
