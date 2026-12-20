# 01 — The Polarized Adjoint + Layered Core (`AuroraCore`)

**Position in stack:** Bottommost logical foundation (`L0`). Every program, circuit, protocol derivation, ISA semantics, capability transition, GUI widget, and security reduction in `dwwn` is typed and checked inside this ~2,500-line kernel.  
**Connects to:** [02 — SkewRig & Sharing Shifts](02-skewrig-fip-and-memory.md) · [03 — Staging, NbE & Towers](03-staging-nbe-and-supercompile.md) · [04 — Arrows & Judges](04-arrows-refinement-and-judges.md) · [Proof Machine: Oracle Algebra](../proof-machine/02-oracle-algebra-and-hiding.md)

---

## 1. The Four Failure Modes of Monolithic CIC

Using Lean 4's Calculus of Inductive Constructions (CIC) as both proof assistant and systems compiler exposed four structural incompatibilities:

1. **No separation between meta-level dependent reasoning and unboxed object execution:** Lean's runtime is boxed and reference-counted, and its LCNF/C compiler (~40k LoC of C++) sits outside the kernel without formal semantics. Achieving unboxed performance forced 112 parallel Rust crates; proving correspondence required ad-hoc `MetaM` reflection or tagless-final classes (`WordRowsC`, `ClaimBatchC`, `WiringC`) costing 300-line manual homomorphism proofs per module.
2. **Contagion of classical choice and ghost propositions (`noncomputable`):** In single-mode CIC, mentioning a non-constructive existential—such as `[CWYZ26]`'s proximity list witness `∃ P ∈ L, CloseTo w P` in `T7Opening.lean` or `Stage.stageOkB`—poisons the enclosing record as `noncomputable` and causes `ZkLean/LeanExport` to reject the transitive dependency cone.
3. **The Fire Triangle (Herbelin 2005; Pédrot & Tabareau POPL 2020):** Unrestricted substitution, dependent elimination ($\Sigma$-projections / equality transport), and computational classical control ($\bar{\lambda}\mu\tilde{\mu}$ / multi-shot continuations / asynchronous protocol effects) are mutually inconsistent. A process $M$ capturing its continuation $\alpha$ can yield witness $a_1$ to typecheck payload $p : B(a_1)$, backtrack, and yield $a_2$ with the same $p$, collapsing $B(a_1) \to B(a_2)$ and proving $0 = 1$.
4. **Accidental kernel unfolding explosions and giant in-ZK proof replay:** Transparent definitional unfolding caused single-declaration checks to burn 694 seconds and 32 GB of RAM (`5c581f27d`), while replaying Lean 4's `imax`, mutual/nested recursor synthesis, and unary Peano `Nat.rec` inside ZK (`fp-pcs.md`) cost 15.4M committed words (58.7 seconds) for a 15-line floor proof.

---

## 2. Mode Preorder and Structural Geometry

`AuroraCore` is an **Adjoint + Layered Modal Type Theory** combining:
- **Adjoint mode preorder and shifts** (Reed 2009; Pruiksma & Pfenning; Licata–Shulman–Riley; Kavanagh–Sano–Pientka `Proto-Quipper-A` 2025; Hăvărneanu 2026),
- **Polarized dual sequent processes and four sharing shifts** (Pédrot–Tabareau `∂CBPV` 2020; Downen–Ariola `System D` 2020),
- **Skew-semiring fully-in-place resource grades** (`displayed-self` `FIPGrade`: Marshall–Vollmer–Orchard 2022; Lorenzen–Gupta–Lindley 2026),
- **Two-Level NbE staging plus layered intensional code inspection** (Kovács `CFTT` 2024; Wood `LNL NbE` 2025; Hu–Pientka `DeLaM` 2024; Amin–Rompf stage polymorphism), and
- **Opaque-by-default controlled unfolding** (Gratzer et al. / `AnTT`).

### 2.1 The Mode Lattice

Modes $m \in \mathcal{M}$ carry left structural rules $\sigma_L(m) \subseteq \{\mathsf{W}_L, \mathsf{C}_L\}$ (weakening and contraction on hypotheses $\Gamma$), right structural rules $\sigma_R(m) \subseteq \{\mathsf{W}_R, \mathsf{C}_R\}$ (multiple conclusions / backtracking on $\Delta$), and dependent-elimination permission $\mathsf{Dep}(m) \in \{\mathsf{true}, \mathsf{false}\}$:

```
                   ┌────────────────────────────────────────────────┐
                   │  G : Classical & Probabilistic Ghost Mode      │
                   │  • Structural: W_L, C_L, W_R, C_R (full LK)    │
                   │  • Dependent elim + Prop + Classical/pRHL      │
                   │  • RBR Live states, Johnson lists, UC games    │
                   └───────────────────────▲────────────────────────┘
                                           │ ↑^G_{M_s} (ghost lift; NO ↓ from G to M_s/L/K!)
                   ┌───────────────────────┴────────────────────────┐
                   │  M_s (s : Stage) : Intuitionistic Meta Hierarchy│
                   │  • Structural: W_L, C_L; single conclusion     │
                   │  • Full dependent MLTT + grade-0 erasure       │
                   │  • Staging (2LTT NbE) + DeLaM □(Ψ ⊢_k A)       │
                   └───────────▲───────────────────────▲────────────┘
             ↑^{M_0}_L / □_L   │   ↓^{M_0}_L           │  ↑^{M_0}_K (Thunk U) / □_K
                               │                       │  ↓^{M_0}_K (Force F)
       ┌───────────────────────┴────────┐     ┌────────┴───────────────────────┐
       │  L[Σ, R] : Linear / FIP /      │ ⇄   │  K : Polarized Process &       │
       │            Circuit Object Mode │     │      Protocol Mode (λ̄μμ̃)       │
       │  • SkewRig grades {0,uniq,     │     │  • Explicit terms v ∥ coterms α│
       │    lin,ω,bot} + coeffect R     │     │  • C_R controlled: 1-shot      │
       │  • Guaranteed closure-free     │     │    linear resumptions vs       │
       │  • Direct C/WASM/sBPF/EVM/     │     │    !Sensory multi-shot         │
       │    RTL/Slab/Widget target      │     │  • CoReceipts, Optics, Actors  │
       └────────────────────────────────┘     └────────────────────────────────┘
```

The preorder $k \le m$ requires $\sigma(k) \subseteq \sigma(m)$ where structural rules must be respected by substitution:
- **$L \leftrightarrows K$** is a polarized linear/classical duality ($\downarrow^K_L \dashv \uparrow^L_K$, enriched with `System D`'s four sharing shifts in [02](02-skewrig-fip-and-memory.md)).
- **$(L, K) < M_0 < M_1 < \dots < M_s < \dots < G$**:
  - **No downward runtime flow from $G$**: There is **no** right-to-left elimination from $G$ into $M_s$, $L$, or $K$. Consequently, `SplitRed` ([Proof Machine 02](../proof-machine/02-oracle-algebra-and-hiding.md)) is enforced by the type system itself: `Recv` lives in $M_0 \to L$, `Ghost` lives in $G$, and `Ghost` can inspect `Recv` via $\uparrow^G_{M_0}$ while `Recv` can never depend on `Ghost`. `noncomputable` contagion becomes impossible.
  - **Stage polymorphism ($\forall s : \mathsf{Stage}, M_s$)**: Following `DeLaM` and Amin–Rompf, $M_{s+1}$ can intensionally pattern-match on quoted code $\square(\Psi \vdash_{M_s} A)$ and $\square(\Psi \vdash_L A)$ using context variables $(g : \mathsf{Ctx}_k) \Rightarrow T$, enabling type-safe tactics, supercompilers, and `ZkAurora` self-verification without Tarski/Löb paradoxes.

---

## 3. Dissolving the Fire Triangle & Defining Co-Dependent Types

### 3.1 Value Dependency vs. Thunked Process Dependency

Why does MLTT emerge cleanly inside $M_s$ while $K$ hosts full $\bar{\lambda}\mu\tilde{\mu}$ control, `CoReceipt` half-turns, and interactive prover/verifier coroutines?

1. **Index restriction by mode:** Dependent type families $x : A \vdash_{M_s} B(x) : \mathcal{U}^v_\ell$ may **only** be indexed by terms $v$ at single-conclusion intuitionistic value modes ($M_s$, or grade-$0$ contemplative indices as in `DisplayedSelf.Core.Typing.HasQTypeM .zero`).
2. **Aram's Thunk Rule (`∂CBPV` Right Adjoint $\uparrow^{M_0}_K$):** An active classical or effectful process $\Gamma \vdash_K P : X \mid \Delta$ **cannot** be substituted directly for $x$ in $B(x)$. However, applying the right-adjoint shift suspends the closed-or-contextual process into an inert value thunk:
   $$\frac{\Gamma_{M_0} \vdash_K P : X \mid \Delta_{M_0}}{\Gamma_{M_0} \vdash_{M_0} \mathsf{thunk}(P) : \uparrow^{M_0}_K (X \mid \Delta_{M_0})}$$
   Because $\mathsf{thunk}(P)$ is a *pure inert value* in $M_0$ (it does not execute or capture continuations until forced back down in $K$!), $M_0$ and $G$ can freely form dependent predicates $B(\mathsf{thunk}(P))$, state relational Hoare / I/O bisimulation theorems over `thunk(P)`, and transport proofs across judgmental equalities of thunks without ever triggering Herbelin's $\Sigma$-degeneracy.
3. **Synchronized Dependent `let` (`∂CBPV`):** When eliminating a forced positive computation $t : \downarrow^K_{M_0} A$ into a dependent computation type $X(x)$, the type itself binds the evaluation synchronously (`let x := t in X(x)`), reducing *only* when $t = \mathsf{ret}(v)$ is a thunkable value (`Munch-Maccagnoni` semantic linearity / thunkability).

### 3.2 Negative Co-Dependent Co-Telescopes (Dual of $\Sigma$)

In polarized $\bar{\lambda}\mu\tilde{\mu}$, positive producers $v : A^+$ (witnesses, data cells, sender half-turns) are dual to negative consumers/coterms $e : A^-$ (continuations, verifier challenges, evaluation demands, capability method selectors), interacting via explicit cuts $\langle v \mid A : s \mid e \rangle$.

- **Positive Dependent Telescope ($\Sigma_{x : A^+} B^+(x)$):** The producer chooses a value $v : A^+$, and the remaining payload obligation has type $B^+(v)$.
- **Negative Co-Dependent Co-Telescope ($\Pi^\perp_{\alpha : A^-} B^-(\alpha)$, or Crolard Subtractive Dependent Hole $A \setminus_{\alpha} B(\alpha)$):**
  Dually, the *consumer / environment / verifier* supplies a coterm observation channel $\alpha : A^-$ (thunked as a demand index $\hat{\alpha} : \uparrow^{M_0}_{K^-} A^-$), and the producer's remaining co-state or backward obligation has type $B^-(\hat{\alpha})$!

Three concrete objects across our workshop are literally inhabitants of this co-dependent dual:
1. **Reverse-Mode Optic / GKR Linear-Adjoint Cotangent Pullback (`ArxCo` transpose & `adjoint-variant.md`):** The consumer chooses the output evaluation functional $g^\top \in (\mathbb{F}^n)^*$ (or random point $r$), and the layer's backward obligation is indexed by $g^\top$: transforming coterm $g^\top \mapsto W^\top g^\top$ with zero forward witness commitment.
2. **Interactive Public-Coin Oracle Steps (`SplitRed`):** At round $i$, the verifier environment chooses challenge coin $c_i \in \mathsf{Coins}(i)$, and the residual protocol claim type $\mathsf{Claim}_{i+1}(c_i)$ is indexed by the environment's observation choice.
3. **Asynchronous `CoReceipt` / `Soonvar<T>` Half-Turns (`PanZk.Bushel.CoReceipt`):** Party A publishes a `PendingForm` of subtractive type $A^+ \setminus (\Sigma_{y : \mathsf{Port}} \mathsf{Guard}(y))$: a proved transition $A^+$ carrying a typed negative hole waiting for a counterparty coterm fill $y$ satisfying the 1st-Futamura residual membrane!

---

## 4. Core Judgments of `AuroraCore`

`AuroraCore` uses **bidirectional typing** (eliminating metavariable guessing on normal forms and giving `System D`'s subformula property where only explicit `Cut`s and mode shifts carry type annotations):

1. **Global & Context Well-Formedness (`DeLaM` + `SkewRig`):**
   - $\vdash \Psi \;\mathsf{global}$: global/meta bindings $u : (\Gamma \vdash_m A)$ and context variables $g : \mathsf{Ctx}_m$.
   - $\Psi \vdash_m \Gamma \;\mathsf{ctx}$: local context at mode $m$, where entries at $L$ carry `FIPGrade` $q \in \{0, \mathsf{uniq}, \mathsf{lin}, \omega, \bot\}$ and coeffect grade $\rho \in \mathcal{R}$ (norm, FHE noise, or pad-slot count).
2. **Intuitionistic Meta & Contemplative Judgments ($M_s$ and $G$):**
   - $\Psi ; \Gamma ; \gamma \vdash^{\sigma}_{M_s} t \Rightarrow A$ (synthesis) and $\Psi ; \Gamma ; \gamma \vdash^{\sigma}_{M_s} t \Leftarrow A$ (checking), with $\sigma \in \{0, 1\}$ (`DisplayedSelf` contemplative $0$-mode vs runtime $1$-mode).
   - $\Psi ; \Gamma \vdash_{M_s} A \equiv B : \mathcal{U}_\ell$ (definitional conversion, checked under **Controlled Unfolding** below).
3. **Linear Object Judgment ($L[\Sigma_{\text{alg}}, \mathcal{R}]$):**
   - $\Psi ; \Gamma ; \gamma \vdash^{\rho}_{L} e \Leftarrow \tau$: guaranteed closure-free, dictionary-free unboxed object expression over sorted algebraic signature $\Sigma_{\text{alg}}$ (`Word64`, `Word32`, `GF2_64`, `BinExt192/320`, `Fp61`, `Ring71`, `Index`), tracking exact `FIPGrade` usage vector $\gamma$ and coeffect $\rho$.
4. **Polarized Sequent Process Judgments ($K$):**
   - Producer term: $\Psi ; \Gamma \vdash_K v : A^s ; \Delta$ (focused stoup) and $\Psi ; \Gamma \vdash_K v : A^s \mid \Delta$.
   - Consumer coterm: $\Psi ; \Gamma ; e : A^s \vdash_K \Delta$ and $\Psi ; \Gamma \mid e : A^s \vdash_K \Delta$.
   - Command (closed interaction cut): $c = \langle v \mid A : s \mid e \rangle : (\Psi ; \Gamma \vdash_K \Delta)$.

### 4.1 Positive Polynomial Data & Negative Codata (No Giant Inductive Recursor Generator)

Instead of Lean 4's 4,200-line mutual/nested inductive recursor synthesizer (`InductiveKernelCheck.lean`), `AuroraCore` adopts `DisplayedSelf.Core`'s **displayed polynomial descriptions** (`PolyDesc` / `GIDesc` least fixpoints $\mu P = \mathsf{Box}\;P$ and greatest fixpoints $\nu P = \mathsf{NuBox}\;P$) paired with `System D`'s dual user-defined data/codata:
- **Zero-cost indexed refinements (`GIDesc` + Stump `isect`):** Indices at grade `0` erase identically on the heap (`Vec A n ≡ List A` word-for-word).
- **Primitive displayed induction & coinduction (`indBox`, `unfoldNu`):** Recursor typing is a 15-line uniform functorial lifting `allPoly` / `liftAllPoly` rather than thousands of lines of syntactic positivity and `imax` codegen—shrinking the self-verified kernel by an order of magnitude.
- **Native fixed-width machine scalars in the kernel:** `Word64` (`BitVec 64`) and `ByteArray` slice primitives are first-class base sorts with checked reduction, eliminating unary Peano `Nat.rec` blowups inside `ZkAurora`.

---

## 5. Opaque-by-Default Controlled Unfolding (Killing the 32 GB Kernel Wall)

Lean 4's `5c581f27d` incident (694 seconds and 32 GB of kernel RAM trying to decide an encoded byte length) happened because CIC treats every `def` as globally transparent during `isDefEq`, accidentally unfolding large circuit tables and arithmetic trees on open terms (compare `QuerySoundness.lean`'s `mcaSumGen` workaround!).

`AuroraCore` enforces **Gratzer / `AnTT` Controlled Unfolding**:
1. **Sealed by default:** Every top-level definition `def f : A := body` is **opaque** to conversion unless its name is explicitly unlocked in the local unfolding set $\mathcal{U}$ (`unfolding f1, f2 in ...`, modeled as extension types / sealed phases $\{J \mid \psi_f \hookrightarrow \text{body}\}$).
2. **Recorded-Read Declaration Hashing:** Elaborating or kernel-checking a declaration records the exact subset of upstream definitions whose bodies were unfolded (`unfold_trace_hash`), plus the statement types of referenced constants.
   - Changing a helper's *proof* or changing a *definition body* that downstream theorems treated opaquely invalidates **zero** downstream declaration caches!
   - Parallel declaration-level verification runs lock-free across all cores and incremental rebuilds become $O(\text{actual semantic delta})$.

---

## 6. Reflective Certificate Cuts & Dual-Kernel Self-Verification

### 6.1 Kernel-Native `CertCut` Port

Rather than replaying million-step algebraic or bitblasted equivalence proofs through dependent $\beta\iota$-reduction, `AuroraCore` includes a typed **Reflective Judge Cut** rule for any registered `Judge` $J : \mathsf{Term}(L)$ whose soundness theorem $\forall o\;c,\; \llbracket J \rrbracket(o, c) = \mathsf{ok} \to \mathsf{Meaning}(o, c)$ has been proved in $M_0$:
- At compile/host time, `L` executes $J$ natively (via zero-GC `SkewRig` C or verified binary);
- Inside `ZkAurora` (`.zolean` successor), $J$ runs directly as a specialized `SemVm` region (`R_lrat_rup` bitblasted UNSAT, `R_farkas` linear integer arithmetic, `R_grobner` polynomial ring ideals, `R_mbp_equiv` Hankel index-automaton equivalence, `R_exact_rewrite` slotted e-graph replay)—preserving our `< 0.83 s` universal `∀ x : Word64` proving speed.

### 6.2 Dual Independent Kernels & Trust Base

Following `dragons-net`'s `leanchecker` + `nanoda` discipline:
1. **Reference Kernel A (~2,200 LoC in Lean 4, then self-hosted in `AuroraCore` $M_0 \to L$):** Pure functional bidirectional checker with `0` `unsafe`, `0` `partial`, `0` `Classical.choice`.
2. **Independent Paranoid Kernel B (~1,800 LoC standalone Rust `#![forbid(unsafe_code)]`, `0` external crates):** Checks exported `.aur` binary declarations from scratch, enforcing the `SourceGate` (no undeclared axioms, no `G → L` mode leaks, no unsealed `unfolding`).
3. **In-ZK Kernel (`ZkAurora`):** Kernel A staged via $M_1 \to L$ into a compact `SemVm` book—replacing 35k+ lines of `PanZk/ZkLean` CIC machinery with a ~10× smaller, native-`Word64`, `choice`-free self-verifier.
