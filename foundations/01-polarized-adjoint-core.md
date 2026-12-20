# 01 — The Polarized Adjoint + Layered Core (`AuroraCore`)

**Position in stack:** Bottommost logical foundation (`L0`). Every program, circuit, protocol derivation, ISA semantics, capability transition, GUI widget, and security reduction in `dwwn` is typed and checked inside this ~2,500-line self-hosting kernel.  
**Connects to:** [02 — SkewRig, Bunched Contexts & Sharing Shifts](02-skewrig-fip-and-memory.md) · [03 — Staging, Level-0 Reflection & Towers](03-staging-nbe-and-supercompile.md) · [04 — Polygraphic Cells & Judges](04-arrows-refinement-and-judges.md) · [05 — UC, Agility & Evolution](05-uc-agility-evolution-and-open-world.md) · [Archaeology 01 — Core Audits](../archaeology/01-displayed-self-core-and-audits.md) · [Archaeology 03 — Standalone `aurorac`](../archaeology/03-displayed-self-surface-and-self-hosting.md)

---

## 1. Structural Gaps in Vanilla Unstaged CIC

Using vanilla unstaged CIC without substructural modes or module opacity as both proof assistant and direct systems runtime exposed four structural friction points:

1. **No separation between meta-level dependent reasoning and unboxed object execution:** Lean's runtime is boxed and reference-counted, and its LCNF/C compiler (~40k LoC of C++) sits outside the kernel without formal semantics. Achieving unboxed performance forced 112 parallel Rust crates; proving correspondence required ad-hoc `MetaM` reflection or tagless-final classes (`WordRowsC`, `ClaimBatchC`, `WiringC`) costing 300-line manual homomorphism proofs per module.
2. **Contagion of classical choice and ghost propositions (`noncomputable`):** In single-mode CIC, mentioning a non-constructive existential—such as `[CWYZ26]`'s proximity list witness `∃ P ∈ L, CloseTo w P` in `T7Opening.lean` or `Stage.stageOkB`—poisons the enclosing record as `noncomputable` and causes `ZkLean/LeanExport` to reject the transitive dependency cone.
3. **The Fire Triangle (Herbelin 2005; Pédrot & Tabareau POPL 2020):** Unrestricted substitution, dependent elimination ($\Sigma$-projections / equality transport), and computational classical control ($\bar{\lambda}\mu\tilde{\mu}$ / multi-shot continuations / asynchronous protocol effects) are mutually inconsistent. A process $M$ capturing its continuation $\alpha$ can yield witness $a_1$ to typecheck payload $p : B(a_1)$, backtrack, and yield $a_2$ with the same $p$, collapsing $B(a_1) \to B(a_2)$ and proving $0 = 1$.
4. **Kernel evaluation spikes and full-CIC recursion overhead:** Evaluating concrete 385 KB byte lists via kernel `decide` burned 694 seconds and 32 GB of RAM (`5c581f27d`, before switching to symbolic length lemmas and module opacity), while full-opening parent+child proof recursion (`fp-pcs.md`, running the `q31` opening guest over an upgrade proof) cost 15.4M parent committed words (`27.16 s + 31.51 s = 58.67 s`).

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
         ⇑^{M_0}_L (quote/     │   (NO ↓^{M_0}_L on    │  ↑^{M_0}_K (Thunk U) / □_K
         splice ≅) / □_L       │    arbitrary M_0 tys!)│  ↓^{M_0}_K (Force F)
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
  - **No downward runtime flow from $G$ (and semantics-first `Prop_G` hosting):** There is **no** right-to-left elimination from $G$ into $M_s$, $L$, or $K$ (`AuroraMode.ghost_no_downward_flow`). Consequently, `SplitRed` ([Proof Machine 02](../proof-machine/02-oracle-algebra-and-hiding.md)) is enforced by the type system itself: `Recv` lives in $M_0 \to L$, `Ghost` lives in $G$, and `Ghost` can inspect `Recv` via $\uparrow^G_{M_0}$ while `Recv` can never depend on `Ghost`. Because $G$ assertions denote host Lean `Prop`s directly (admitting standard `{propext, Classical.choice, Quot.sound}` for proximity/QROM metatheory and never entering kernel conversion), `AuroraCore` completely avoids the Abel–Coquand (LMCS 2020) normalization counterexample for impredicative definitionally irrelevant `Prop` while `#verify_constructive` gates executable `L ⇄ K < M_0` paths (`noncomputable` contagion is impossible).
  - **Homoiconic 4-Mode Collapse (`(L ⇄ K) < M_0 < G`) via Internal Self-Levitation:** While `DeLaM` and Amin–Rompf support a stratified hierarchy $M_0 < M_1 < \dots < M_s$, `DisplayedSelf.Core.LevitationSelf` ([Archaeology 03 §2.3, §5](../archaeology/03-displayed-self-surface-and-self-hosting.md)) proves that `AuroraCore`'s syntax, derivations, and turtle handlers can be represented directly at Level 0 (`U_0`) as strictly positive `GIDesc` descriptions (`CoreTermG`, `CoreDerivG`) refined via `TypedCode(Ψ, m, Γ_c, A_c) := Refined CoreTerm (checkCore ... = .ok)`. At runtime `TypedCode` erases to a single 32-bit `CamHandle`, allowing `M_0` and live `Lair` nodes to host arbitrary-depth monitors-of-monitors, tactics, and supercompilers in **four fixed modes `(L ⇄ K) < M_0 < G`** without an infinite static stage ladder or Tarski/Löb paradoxes.
  - **Untruncated Proof-Relevant Globular $(\omega, \omega)$-Polygraphs (`AuroraPoly`):** Rather than forcing `(∞, 1)` invertibility (HoTT/cubical Kan overhead) or collapsing higher rewrite derivations via UIP (`Prop` proof-irrelevance), `AuroraCore` equips judgments with one uniform Finster–Mimram `CaTT`-style globular directed cell former $\Gamma \vdash u \Rrightarrow_A v$ across **all dimensions $k \in \mathbb{N}$** ([04 §1.5](04-arrows-refinement-and-judges.md), [Archaeology 08](../archaeology/08-polygraphic-3cells-and-cut-elimination.md)). Decoupling `SkewRig` **grade `0` (0-bit runtime erasure)** from **proof-irrelevance** keeps 3-cells (optimizations/simulations with distinct `pushWit`/`migrate` maps and Galois/stencil symmetries), 4-cells (proof & certificate superoptimizations such as 40× `ProofCompiler` LRAT shrinkage), and 5-cells (homotopy-basis/compressor optimizations) 100% intensionally inspectable at compile/superoptimization/`ZkAurora` time while erasing grade-`0` cells to 0 physical bits at runtime!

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
   - $\Psi \mid \Phi \mathbin{;} \Delta \vdash^{\rho}_{L} e \Leftarrow \tau$: guaranteed closure-free, dictionary-free unboxed object expression over our four parametric algebraic families $\Sigma_{\text{alg}}$ ($\mathcal{A}_{\mathrm{Bin}}(w, d)$, $\mathcal{A}_{\mathrm{Prime}}(p, e)$, $\mathcal{A}_{\mathrm{Cyclo}}(m, H, Q, \kappa)$, $\mathcal{A}_{\mathrm{GR}}(2^k, d)$) plus fixed-width `Word64`/`Index`, tracking bunched `SkewRig` ownership and coeffect $\rho$.
4. **Polarized Sequent Process Judgments ($K$):**
   - Producer term: $\Psi ; \Gamma \vdash_K v : A^s ; \Delta$ (focused stoup) and $\Psi ; \Gamma \vdash_K v : A^s \mid \Delta$.
   - Consumer coterm: $\Psi ; \Gamma ; e : A^s \vdash_K \Delta$ and $\Psi ; \Gamma \mid e : A^s \vdash_K \Delta$.
   - Command (closed interaction cut): $c = \langle v \mid A : s \mid e \rangle : (\Psi ; \Gamma \vdash_K \Delta)$.

### 4.1 Killing the 37-Constructor Nightmare: 12 Core Logical Operators (+ 3 Host/Scalar/Judge Ports = 15 `KernelOp` Tags)

Even `DisplayedSelf.Core` (`λ_GDS`), despite avoiding Lean 4's 4,200-line inductive recursor synthesizer, grew into a **37-constructor natural-deduction soup** (`empty`/`absurd`, `unitTy`/`star`/`unitElim`, `sumTy`/`inl`/`inr`/`caseSum`, `sigma`/`pair`/`letPair`, `eqTy`/`refl`/`eqElim`, `box`/`roll`/`indBox`, `ibox`/`iroll`/`indIBox`, `nuBox`/`unfoldNu`/`outNu`, `pi`/`lam`/`app`, `comp`/`ret`/`bindComp`/`fixComp`, `isect`×4). That forced every substitution, weakening, `ParRed` triangle ($37 \times 37$), `OpenNorm`, `Preservation`, and `CheckerComplete` proof to hand-prove 37 ad-hoc binder-arity cases (`unshiftType1`, `unshiftType2`, `rename (· + 2)`).

`AuroraCore` collapses 37 ad-hoc constructors down to **12 orthogonal logical operators + 3 global/scalar/judge ports (15 `KernelOp` tags `1..15` in `Aurora.Core.ABTAndCAM`) over one Second-Order Abstract Binding Signature** (`Term := bvar(i) | node(op : KernelOp, kids : ScopedKids (valence op))`, Fiore–Plotkin–Turi 1999; Zeilberger 2009; Abel–Pientka *Copatterns* 2013):

| `KernelOp` Group | Operators (Count) | What It Unifies & Eliminates |
|---|---|---|
| **0. Generic `ABT` Spine** | `bvar(i)` + `Scope(k, body)` *(in carrier)* | **Capture-avoiding renaming, simultaneous substitution, `CamSummary64` `looseB`/`maxLooseBVar` bitmasks, and `ParRed` congruence are proved ONCE (~120 LoC) for all `op : KernelOp` forever!** |
| **1. Universes & Globular Cells** | `Univ(ℓ)` · `Hom(A, u, v)` · `Coh(Γ_ps, A, σ)` **(3)** | Stratified cumulative universes (`Prop_G` in $G$) + Finster–Mimram `CaTT` untruncated proof-relevant $(\omega, \omega)$-polygraph cells across all dimensions $k \in \mathbb{N}$! |
| **2. Uniform Positive Data (`Data⁺`)** | `Data(d : GIDesc, idx)` · `Con(tag, args)` · `ElimPos(s, M, brs)` **(3)** | **Replaces 24 constructors!** `Empty` (0-branch), `Unit` (1-branch 0-field), `Bool`, `A + B`, graded `Σ (x :^q A) B(x)`, Forded `Eq A x y` (1-branch `refl` with index guard!), `Box P`, and `IBox I D` are all descriptions `d : GIDesc` (self-levitated at `U_0` via `LevitationSelf`!) with **one** constructor node and **one** linear dependent catamorphism `allPoly`! |
| **3. Uniform Negative Computation (`Codata⁻`)** | `Codata(c : CoDesc)` · `Cocase(arms)` · `Obs(e, sel)` **(3)** | **Replaces 10+ constructors!** Dependent `Π (x :^q A) B(x)`, lazy negative records/vtables (`OpenSuite` without `KopylovRecord`'s `ω` leak!), terminal coalgebras `NuBox` (streams/actors), `Comp`, and co-dependent `CoReceipt` demand co-telescopes are all observation-driven `CoDesc`s with **one** copattern table and **one** projection/application! |
| **4. Zero-Cost Extrinsic Refinement** | `Isect(A, B)` (`ipair` / `iproj` via `syntacticIsect`) **(1 family)** | Enforces syntactic erasure identity `erase w = erase p` (killing the closed `D₃` completeness bug!) while hosting `Refined`, `Orn₀` whole-heap ornaments (`Vec A n ≡ List A`), `MuLev` self-levitation, and `WhereStatic` translucent modules at 0 runtime bits. |
| **5. Polarized Adjoint Shifts & Sequent Cut** | `Shift(adj, e)` · `Cut(s, prod, A, cons)` **(2)** | Parameterized over the finite mode/sharing adjunction table (`↓⁺`, `↑⁻`, `↓_need`, `↑_coneed`, `↑^{M_0}_L`, `↑^{M_0}_K`, `↑^G_{M_0}`, `□_DeLaM`) and deterministic `System D` cut discipline $s \in \{+, -, \wedge, \vee\}$ (killing Lafont's critical pair while turning `<P | B | Q>` cut-elimination into the local-vs-stranger trust dial!). |
| **6. Sealed Globals, Machine Scalars & Judges** | `Const(c)` · `Prim64(op, args)` · `CertCut(j, goal, cert)` **(3)** | Controlled-Unfolding constants, total `Word64`/slice primitives (ground-only `ParRed` + binary `isNe` preserving linear subject reduction and `OpenNorm`!), and constant-size reflective `Judge` cuts (`LRAT`, `Farkas`, `Gröbner`, `EqSat`, `MBP`). |

**Payoff:** Commuting conversions collapse from $8 \times 8$ ad-hoc pairs to **one** positive/negative cut-interaction table; adding a surface inductive, coinductive, or protocol record adds **zero** kernel constructors; and `ZkAurora` shrinks by another **$3\times$** (12 uniform `ABT` typing regions instead of 37)!

---

## 5. Opaque-by-Default Controlled Unfolding (Killing the 32 GB Kernel Wall)

Lean 4's `5c581f27d` incident (694 seconds and 32 GB of kernel RAM trying to decide an encoded byte length) happened because CIC treats every `def` as globally transparent during `isDefEq`, accidentally unfolding large circuit tables and arithmetic trees on open terms (compare `QuerySoundness.lean`'s `mcaSumGen` workaround!).

`AuroraCore` pairs **Lean 4.37+'s native `module` / `public section` / `@[expose]` opacity** (at the host meta-level) with **Gratzer / `AnTT` Per-Symbol Controlled Unfolding** (inside `AuroraCore` / `ZkAurora` / `aurorac-micro`, [Archaeology 01 §4.2](../archaeology/01-displayed-self-core-and-audits.md), [Archaeology 10 §0.1](../archaeology/10-anti-collage-and-generalization-audit.md)):
1. **Sealed by default with upward phase entailment ($\mathcal{U}_{\text{sig}(c)} \subseteq \mathcal{U}_{\text{body}(c)}$):** Every top-level definition `def c : A_c := body_c` checks its public signature `A_c` under minimal unfolding $\mathcal{U}_{\text{sig}(c)}$ (`⊥_sym` by default) and seals `body_c` behind proposition symbol $\Upsilon_c$. Mentioning `c` opaquely ($c \notin \mathcal{U}$) treats `.const c` as an $O(1)$ atomic neutral (`WNe_U`) with zero dependency on `body_c`; unlocking $c \in \mathcal{U}$ enforces $\mathcal{U}_{\text{body}(c)} \subseteq \mathcal{U}$ (preventing the neutral-type/canonical-body phase-mismatch falsifier while keeping helpers $d \notin \mathcal{U}_{\text{body}(c)}$ that `body_c` itself treated opaquely completely sealed!). This also closes `PhaseModule.forgetManifest`'s closed-term abstraction gap without 2,400-line step-indexed Kripke boilerplate.
2. **Two-Port Recorded-Read Traces & Content-Hashed Axiom Cones (`trace_sound_exact`):** Kernel workers read globals exclusively through `(readIface, openSealedBody)` over isolated `uniq` scratch arenas (`0` `Arc` refcount contention!), committing transitive `axiom_cone_hashes` inside every `iface_hash`.
   - Changing a helper's *proof* or changing a *definition body* that downstream theorems treated opaquely invalidates **zero** downstream declaration caches (`Aurora.Proof.PresSquares.trace_sound_exact`, complementing `Obend.Slot.read_blocked_exact`'s blocked-support tracking)!
   - Because syntactic `unfolding` headers determine the exact dependency DAG ahead of time, parallel declaration verification runs lock-free to completion across all cores without mid-kernel future blocking.

---

## 6. Reflective Certificate Cuts & Dual-Kernel Self-Verification

### 6.1 Kernel-Native `CertCut` Port

Rather than replaying million-step algebraic or bitblasted equivalence proofs through dependent $\beta\iota$-reduction, `AuroraCore` includes a typed **Reflective Judge Cut** rule for any registered `Judge` $J : \mathsf{Term}(L)$ whose soundness theorem $\forall o\;c,\; \llbracket J \rrbracket(o, c) = \mathsf{ok} \to \mathsf{Meaning}(o, c)$ has been proved in $M_0$:
- At compile/host time, `L` executes $J$ natively (via zero-GC `SkewRig` C or verified binary);
- Inside `ZkAurora` (`.zolean` successor), $J$ runs directly as a specialized `SemVm` region (`R_lrat_rup` bitblasted UNSAT, `R_farkas` linear integer arithmetic, `R_grobner` polynomial ring ideals, `R_mbp_equiv` Hankel index-automaton equivalence, `R_exact_rewrite` slotted e-graph replay)—preserving our `< 0.83 s` universal `∀ x : Word64` proving speed.

### 6.2 Dual Independent Kernels & Trust Base

Following `dragons-net`'s `leanchecker` + `nanoda` discipline and Ember's locked `2026-12-19` host-language decision ([Archaeology 10 §0.1](../archaeology/10-anti-collage-and-generalization-audit.md)):
1. **Lean 4.37+ Host Proof Assistant + Reference `AuroraCore` Kernel (~2,200 LoC in Lean 4.37+):** Specifications, SOGAT metatheory, choreographies, and proofs live permanently in Lean 4.37+ (`module` opacity, `.olean` multi-agent cache sharing, `bv_decide`, `grind`, `Verso`/`leanquote`), re-checked externally by `leanchecker` and Rust `nanoda`, while `AuroraCore` (`0` `unsafe`, `0` `partial`, `0` `Classical.choice`) serves as the verified object/circuit/protocol compilation spine.
2. **Independent Paranoid `AuroraCore` Checker (`aurorachk`, ~1,800 LoC standalone Rust `#![forbid(unsafe_code)]`, `0` external crates):** Permanent diversity checker verifying emitted `.aur` `AuroraCAM` bundles from scratch (`SourceGate`: content-hashed axiom cones, zero `G → L` mode leaks, zero unchecked 32-bit handle wraps).
3. **In-ZK & On-Device Runtime Self-Verifiers (`ZkAurora` + `< 150 KB` `aurorac-micro`) & OpenTheory Bridge (`HolMeta`):** `AuroraCore`'s 12-operator kernel staged via its own `L` backend into a 12-region `SemVm` book (`ZkAurora`, ~30× smaller than `PanZk/ZkLean`) and `< 150 KB` resident `aurorac-micro` inside live `Lair`s, plus zero-universe-bump OpenTheory import (`HolToAuroraBridge`) landing constructive HOL4/CakeML/Isabelle articles in $M_0$ and `SELECT_AX` articles cleanly in ghost mode $G$.
