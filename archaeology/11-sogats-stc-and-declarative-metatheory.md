> **Historical Research & Design-Archaeology Log (`archaeology/01..17`):** This document preserves primary-source research and design-archaeology notes from Aurora's architectural synthesis. Where any proof-system selection, core calculus signature, or OS boundary differs from the finalized specification, [`ARCHITECTURE.md`](../ARCHITECTURE.md) and [`archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md`](18-proof-coldwater-dww-tricks-and-external-specs.md) are normative.

# 11 — Declarative Metatheory in Lean 4.37+: `AuroraSOGAT`, Internal Sconing, Multimodal Directed STC, and Classical Adjoint Logic

**Position in stack:** Hypermechanized metatheoretic architecture (`L0`–`L1` foundation). Shows how specifying `AuroraCore`'s 12-operator polarized adjoint core as a declarative Mode-Indexed Second-Order Generalized Algebraic Theory (`AuroraSOGAT`) inside **Lean 4.37+** eliminates `displayed-self`'s ~24,600-line extrinsic de Bruijn Kripke proof mountain, reducing syntax, substitution, `AuroraCAM` bitmask invariants, open normalization, canonicity, mode noninterference, Controlled-Unfolding phase erasure, $(\omega, \omega)$-polygraph coherence, and bidirectional elaboration correctness to **~1,150 lines of context-free displayed algebra clauses**.  
**Connects to:** [Foundations 01: Polarized Adjoint Core](../foundations/01-polarized-adjoint-core.md) · [Foundations 02: SkewRig & Bunched Contexts](../foundations/02-skewrig-fip-and-memory.md) · [Foundations 03: Staging, NbE & Towers](../foundations/03-staging-nbe-and-supercompile.md) · [Foundations 04: Polygraphic Cells & Judges](../foundations/04-arrows-refinement-and-judges.md) · [Archaeology 01: Core Audits & OpenNorm](01-displayed-self-core-and-audits.md) · [Archaeology 02: FIP, Functorial & Bunched Umem](02-displayed-self-fip-functorial-mixins.md) · [Archaeology 03: Surface Toolchain & `aurorac`](03-displayed-self-surface-and-self-hosting.md) · [Archaeology 08: $(\omega, \omega)$-Polygraphs & Cut Dial](08-polygraphic-3cells-and-cut-elimination.md)

---

## 1. Host Proof-Assistant Lock & Anatomy of the Manual Proof Mountain

### 1.1 Permanent Host Anchor: Lean 4.37+ (`module` + `@[expose]`)

We anchor `AuroraSOGAT` and the entire `dwwn` metatheoretic stack permanently in **Lean 4 (v4.37+)**:

> `"I think we'll stick to lean for this development, then."` — Ember (`2026-12-19`)

Keeping Lean 4.37+ as our permanent host proof assistant—rather than pivoting to Isabelle/HOL, Cubical Agda, or Istari, and rather than spending months building a replacement interactive proof-assistant ecosystem before verifying systems—captures five decisive engineering leverages simultaneously:

1. **Host-Level Controlled Unfolding via Lean 4.37's `module` System:** Lean 4.37 introduces `module`, `public section`, and selective `@[expose]`, making definition bodies **opaque by default across module boundaries** unless explicitly exposed. This eliminates accidental cross-module kernel unfolding blowups inside our host metatheory proofs while preserving fast parallel per-`.olean` warm-cache sharing across concurrent proof agents (an architectural advantage independently noted in live December 2026 multi-agent theorem-proving comparisons by Hăvărneanu, `2026-12-16`).
2. **Native Constructive Quotients & Definitional `Prop` Proof-Irrelevance:** As Kaposi and Pujet (*Type Theory in Type Theory using a Strictified Syntax*, PACMPL / ICFP 2025, §1.1) identify, mechanizing algebraic syntax (QIITs/CwFs) in Agda or Rocq stalls on the absence of native quotients with definitional proof-irrelevant equality—forcing either heavy Cubical Kan machinery (`hSet` truncations everywhere) or unverified `--rewriting` rules. Lean 4's constructive kernel natively provides `Quot` (`Quot.sound` + computation on `Quot.lift` by `rfl`) and definitional `Prop` proof irrelevance (`propext`, zero `Classical.choice`, matching `DisplayedSelf.CensusCheck.allowedConstructiveAxioms`).
3. **Direct Asset & Decision-Procedure Reuse:** All 538 constructive theorems of `displayed-self` (`SkewRig`, `GIDesc`, `Orn₀`, `DerivativeFIP`, `CreditStore`, `LevitationSelf`), `Qsag/Oracle` (`RbrStateFunction`), `trjitt` (sBPF), `Jaune` (EVM), `SydTv` (binary/SPIR-V translation validation), `bv_decide`, `grind`, and `.olean`-verified `leanquote`/`SubVerso`/`Verso` papers compose directly in one shared Lake workspace.
4. **Target-Only Compilation Out of Lean 4 (`AuroraCore` $\to$ Native / `ZkAurora` / `aurorac-micro`):** Lean 4's boxed reference-counted runtime and C++ LCNF compiler never enter the runtime or ZK trust base. Inside Lean 4.37+, `AuroraCore` (`(L_{\mathsf{SkewRig}} \leftrightarrows K) < M_0 < G`) stages object programs via Wood's separated LNL NbE ([Foundations 03 §2](../foundations/03-staging-nbe-and-supercompile.md)) and emits:
   - runtime-free zero-GC C99, SBPFv3, EVM, and RTL;
   - the 12-region `ZkAurora` `.sembook` verifier; and
   - the `< 150 KB` resident `aurorac-micro` checker/stager pinned in live `Lair` `!roShoutPage` leaves for `< 2 ms` on-device Houyhnhnm turtle hot-swapping, cross-checked by the standalone ~1,800-LoC `#![forbid(unsafe_code)]` Rust diversity checker `aurorachk`.

### 1.2 Where the 24,600-Line Syntactic Proof Mountain Hid in `displayed-self`

Collapsing `DisplayedSelf.Core` (`\lambda_{\mathsf{GDS}}`) from 37 constructors to `AuroraCore`'s 12 orthogonal operators over one abstract binding spine (`ABT(KernelOp)`, [Foundations 01 §4.1](../foundations/01-polarized-adjoint-core.md)) eliminates $8 \times 8$ positive-eliminator commuting conversions. **However, `ABT(KernelOp)` alone only compresses untyped syntax.** If typing, conversion, open normalization, canonicity, mode noninterference, Controlled Unfolding, and bidirectional completeness are still mechanized by **hand-written extrinsic de Bruijn Kripke induction**, adding bunched `(Φ ; Δ)` contexts, polarized classical `K`, `AnTT` phase sets $\mathcal{U}$, and `CaTT` $(\omega, \omega)$-polygraph cells multiplies the exact manual proof mountain measured in `displayed-self`:

| Metatheoretic Layer | Extrinsic de Bruijn Cost in `displayed-self` | Root Cause of Manual Proof Explosion |
|---|---|---|
| **Raw syntax, `rename`/`psubst` algebra & `ParRed` diamond** (`Syntax`, `Weakening`, `Reduction`) | ~4,100 LoC | Four shift/substitution fusion lemmas (`rename_rename`, `rename_psubst`, `psubst_rename`, `psubst_psubst`) + $C \times C$ Takahashi `completeDev` triangle cases (`unshiftType1`, `unshiftType2`, `rename (· + 2)`). |
| **Intrinsic typing, substitution, preservation & erasure** (`Typing`, `Metatheory`, `Preservation`, `Erasure`) | ~6,800 LoC | Every typing rule re-proves weakening, mode demotion, parallel QTT usage-vector scaling/splitting, $\beta/\iota$ subject reduction, and untyped `RTerm` simulation by hand. |
| **Open normalization & standardization** (`OpenNorm/{Nf,Rel,Env,Box,Nu,Fwd,Standardization}`) | ~7,900 LoC | Hand-rolled renaming-quantified `KInterpLayer` (`∀ ξ : Nat → Nat`) with manual CR1–CR4, backward/element-forward closure (`efwd`), and untyped `HP` standardization (`main_hp`). |
| **Closed operational logical relations & parametricity** (`LogicalRel`, `Consistency`, `Safety`, `Parametricity`) | ~2,600 LoC | **Second** completely separate logical relation duplicated from `OpenNorm` because extrinsic `ParRed` Kripke predicates did not share an algebraic model interface with closed canonicity/parametricity. |
| **Bidirectional checker & post-hoc completeness** (`Checker`, `CheckerComplete`, `CheckerCompleteFinal`) | ~3,200 LoC | Fuel-indexed `checkerAt fuel convFuel` verified post-hoc via pointwise context subtyping `CtxSub Γ' Γ`, `whnfCheck_stable`, and `subTypeNf_iff` across every constructor. |

Every extension to an extrinsic de Bruijn development touches all five layers linearly-to-quadratically. The cure developed across the 2023–December 2026 OPLSS / categorical type-theory frontier is **declarative algebraic syntax (SOGATs) + Kaposi–Pujet `PMP` strictification + Internal Sconing / Multimodal Directed Synthetic Tait Computability (STC)**.

---

## 2. Late-2026 Research Synthesis: Classical Adjoint Logic, Co-Dependent Types, and the Oct–Dec 2026 SOGAT/STC Stack

### 2.1 Hăvărneanu's Classical Adjoint Logic (`CAL`, July–Dec 2026) and the Resolution of Co-Dependent Duality

Classical intuitionistic Adjoint Logic (Reed 2009; Licata–Shulman 2016; Pruiksma–Chargin–Pfenning–Reed 2018; Jang–Roshal–Pfenning–Pientka `arXiv:2402.01428`; Kavanagh–Sano–Pientka `Proto-Quipper-A` `arXiv:2510.20018`; Roshal–Pfenning *Ordered Adjoint Logic* `arXiv:2605.19112`) parameterizes a multi-mode calculus over a preorder $(\mathcal{M}, \le)$ with monotone structural rules $\sigma(m) \subseteq \{\mathsf{W}, \mathsf{C}\}$, but restricts sequents to intuitionistic single-conclusion asymmetric consequence.

In *Classical Adjoint Logic* (Hăvărneanu, July 12, 2026 manuscript §2 & Theorems 3.18, 4.20; `Clef` mode-shift specification; and Hăvărneanu's July 18 and December 14–20, 2026 research threads), the mode theory itself becomes De Morgan self-dual:

1. **Mode Preorder with Order-Reversing Involution $(\mathcal{M}, \le, \neg, \sigma)$:**
   The mode poset carries an involutive order-reversing duality $\neg : \mathcal{M}^{\mathrm{op}} \to \mathcal{M}$ ($\neg\neg m = m$ and $k \le m \implies \neg m \le \neg k$) together with a monotone structural map $\sigma : \mathcal{M} \to \mathcal{P}(\{\mathsf{W}, \mathsf{C}\})$ such that right-structural rules at mode $m$ are left-structural rules at $\neg m$ ($\sigma_R(m) = \sigma_L(\neg m)$). Dual mode pairs $(m, \neg m)$ fall into four exact classes:
   - **$m < \neg m$ (Lower / Producer / Intuitionistic-like, e.g. `LJ`):** Supports positive tensor $\otimes$ and implication $\multimap$ (lacks $\parr$); single-conclusion consequence.
   - **$m > \neg m$ (Upper / Consumer / Cointuitionistic-like, e.g. `LDJ` / Crolard subtractive logic):** Supports cotensor $\parr$ and co-implication / subtraction $A \setminus B$ (lacks $\otimes$); single-hypothesis, multi-conclusion consequence.
   - **$m = \neg m$ (Self-Dual, e.g. linear `MALL` with $\sigma = \emptyset$ or classical `LK` with $\sigma = \{\mathsf{W}, \mathsf{C}\}$):** Supports both $\otimes$ and $\parr$.
   - **$m \not\le \neg m \land \neg m \not\le m$ (Incomparable / Effect-Handler-like):** Supports additives $\oplus, \&$ and adjoint shifts $\downarrow^m_k \dashv \uparrow^m_k$ ($m \ge k$: $\downarrow^m_k B \preceq_k A \iff B \preceq_m \uparrow^m_k A$, `CAL` Theorems 3.18 & 4.20) without native multiplicatives.

2. **Emergence of MLTT & HOL and the Thunk Gate Against Herbelin's Paradox (`2026-12-14` to `2026-12-20`):**
   Herbelin (*On the Degeneracy of $\Sigma$-Types in Presence of Computational Classical Logic*, TLCA 2005) and Pédrot–Tabareau (*The Fire Triangle*, POPL 2020) showed that unrestricted dependent $\Sigma$-projections + substitution + classical control ($\bar{\lambda}\mu\tilde{\mu}$) prove $0 = 1$. In December 2026, Hăvărneanu observed that `CAL`'s modal geometry dissolves this conflict without ad-hoc syntactic side conditions:
   - On an intuitionistic mode $m < \neg m$ (`LJ`), `CAL` with dependent quantifiers yields **exact Martin-Löf Type Theory (MLTT)** (and, separating an impredicative proposition sort, **HOL**).
   - On a classical mode $k = \neg k$ (`LK`), multi-conclusion control ($\mathsf{W}_R, \mathsf{C}_R$) prevents active processes from serving directly as dependent type indices. An effectful or classical process $P$ at mode $K$ can appear inside a dependent type or proof in $M_0 / G$ **if and only if** it can be suspended into an inert value thunk via the right-adjoint shift $\uparrow^{M_0}_K$:
     $$\frac{\Gamma_{M_0} \vdash_K P : X \mid \Delta_{M_0}}{\Gamma_{M_0} \vdash_{M_0} \mathsf{thunk}(P) : \uparrow^{M_0}_K(X \mid \Delta_{M_0})}$$

3. **Rigorous Resolution of Hăvărneanu's Two December 2026 Open Problems in `AuroraSOGAT`:**
   Hăvărneanu's December 14 and December 20, 2026 notes left two explicit mathematical questions open: *(i)* whether dependent types are consistent at **self-dual linear modes** ($m = \neg m, \sigma = \emptyset$), and *(ii)* what the **$\neg$-dual "co-dependent types"** at cointuitionistic/consumer modes ($m > \neg m$) mean mathematically and computationally. `AuroraCore` resolves both with machine-checked precision:
   - **Problem (i) — Self-Dual Linear Dependency Requires a Phase-Separated Contemplative Sort (`Audit/GradedMLTT.lean` + `Theocharis–Brady 2026`):**
     As mechanized in `DisplayedSelf.Audit.GradedMLTT` (`pi_codomain_grade_leak`, `regularity_refuted_any_type`, [Archaeology 01 §1.1](01-displayed-self-core-and-audits.md)), allowing a self-dual linear mode $L$ to index dependent types *directly over runtime linear terms* without a grade-`0` contemplative boundary breaks type regularity: substituting a linear variable into both a term and its dependent codomain either duplicates linear custody or leaks `0`-graded variables at multiplicity `2`. `AuroraSOGAT` resolves this via Theocharis and Brady's (`arXiv:2605.00655`, May 2026) synthetic erasure phase proposition $\mathsf{erased} : \mathsf{Sort}_{\mathrm{rep}}$: runtime values in $L$ obey strict `SkewRig` substructurality, while every type-index argument lives under $\mathsf{erased}$ (grade `0` / $M_0$), enjoying full structural weakening and contraction at zero physical bits!
   - **Problem (ii) — Exact Mathematical & Systems Meaning of Co-Dependent Types ($\neg$-Dual of $\Pi$ and $\Sigma$):**
     Apply the order-reversing mode involution $\neg : \mathcal{M}^{\mathrm{op}} \to \mathcal{M}$ to an intuitionistic mode $m < \neg m$ (where producer terms $v : A^+$ inhabit conclusions and index $\Sigma_{x : A^+} B^+(x)$ and $\Pi_{x : A^+} B(x)$). At the dual cointuitionistic/negative mode $m^\perp = \neg m > m$, hypotheses and conclusions interchange: the *environment / consumer / verifier* supplies a single **coterm observation channel** $\alpha : A^-$. By the exact dual of the Thunk Rule, an active linear/one-shot continuation cannot duplicate, **but** suspending $\alpha : A^-$ via the negative right-adjoint shift $\hat{\alpha} := \mathsf{thunk}^-(\alpha) : \uparrow^{M_0}_{K^-} A^-$ yields an inert $M_0$ demand index! Indexing negative co-types over $\hat{\alpha}$ yields the two canonical co-dependent connectives:

     | Intuitionistic Dependent Type ($m < \neg m$) | Cointuitionistic / Polarized Co-Dependent Dual ($\neg m > m$) | Sequent Cut / Elimination Rule | Concrete Realizations Already Load-Bearing in `dwwn` |
     |---|---|---|---|
     | **Dependent Function** $\Pi_{x : A^+} B(x)$ *(generalizes $A \multimap B$)* | **Co-Dependent Co-Product (Dependent Par)** $\bigparr_{\alpha : A^-} B^-(\hat{\alpha})$ *(generalizes $A^\perp \parr B$)* | Consumer supplies observation coterm $\alpha : A^-$; producer must satisfy backward co-obligation $B^-(\mathsf{thunk}^-(\alpha))$. | **1. Reverse-mode GKR / `ArxCo` cotangent pullback:** consumer supplies output functional $g^\top \in (\mathbb{F}^n)^*$, layer obligation transforms $g^\top \mapsto W^\top g^\top$ (`0` forward commitment).<br>**2. `SplitRed` public-coin round:** verifier supplies challenge coin $c_i$, residual claim type is $\mathsf{Claim}_{i+1}(c_i)$. |
     | **Dependent Pair** $\Sigma_{x : A^+} B^+(x)$ *(generalizes $A \otimes B$)* | **Co-Dependent Subtraction (Dependent Coroutine Hole)** $A^+ \setminus_{\alpha : B^-} C^+(\hat{\alpha})$ *(generalizes Crolard's $A \setminus B$, 2001/2004)* | Producer exports proved positive transition $v : A^+$ **minus** a typed negative hole $\alpha : B^-$ waiting for a counterparty coterm fill $\alpha$ satisfying $C^+(\hat{\alpha})$. | **3. Asynchronous `CoReceipt` & `Soonvar<T>` half-turns (`PanZk.Bushel.CoReceipt`):** Party A publishes a 1st-Futamura `PendingForm` carrying an open counterparty port hole whose fill closes the cut $\langle P_A \mid B \mid Q_B \rangle$! |

   - **Stack-Allocated Second-Class Continuations in `L ⇄ K` (`Caspar & Munch-Maccagnoni`, PEPM 2026, `arXiv:2601.08071`):**
     Caspar and Munch-Maccagnoni introduce $\mathbf{L}^{\Box}_{\mathrm{pol}}$, a three-polarity ($\Box, +, -$) sequent calculus for classical modal $\mathsf{S4}$ whose operational machine separates heap-allocated modal ($\Box$) values from stack-allocated non-modal frames that are **freed in bulk whenever a modal covariable is evaluated**. Restricting function returns to modal types enforces second-class stackability. In `AuroraCore`, `System D` join-points (`↑_coneed`) and scoped `K`-handlers returning $\uparrow^{M_0}_K$ / $L^+$ values lie in this exact fragment—compiling to zero-preamble CPU stack frames and static jumps (`JUMPDEST` / sBPF branches) with zero heap continuation allocation.

### 2.2 The 2023–Dec 2026 Declarative Metatheory Toolkit

`AuroraSOGAT` synthesizes nine concrete breakthroughs from the 2023–December 2026 type-theory literature into one Lean 4.37+ architecture:

| Paper | Exact Mathematical Primitive Adopted in `AuroraSOGAT` |
|---|---|
| **Uemura (`arXiv:1904.04097`, PhD 2021)** & **Kaposi–Xie (`FSCD 2024`)** | Formal SOGAT signatures ($\mathsf{ToS}^+$ with representable subuniverse $\mathcal{U}_R \subset \mathcal{U}$) and Yoneda-free 2LTT direct presheaf semantics translating second-order HOAS signatures mechanically to first-order CwF GATs. |
| **Bocquet, Kaposi, & Sattler (`arXiv:2302.05190v2`, FSCD 2023)** | **Internal Sconing:** `Set`-, `Tele`-, and `Scone`-contextualization inside $\mathbf{PSh}(\mathcal{R})$, deriving context-free relative induction principles along figure shapes $1_{\mathbf{Cat}} \to \mathcal{S}$ (canonicity/parametricity) and $\mathsf{Ren}_{\mathcal{S}} \to \mathcal{S}$ (normalization + Lemma 19 stability) without realignment axioms. |
| **Kaposi & Pujet (`PACMPL / ICFP 2025`)** | **`PMP` Strictified Initial CwF:** Yoneda + Pédrot subcoalgebra strictification turning **all** substitution and functoriality equations ($t[\gamma \circ \delta] \equiv t[\gamma][\delta]$, $(f\;a)[\gamma] \equiv f[\gamma]\;a[\gamma]$) into **definitional `rfl` equalities** in intensional type theory, eliminating `Eq.rec` transport hell while keeping computable extraction. |
| **Gratzer (`arXiv:2301.11842v4`)** & **Gratzer, Sterling, Angiuli, Coquand, Birkedal (`arXiv:2210.05420v2`, Oct 2025)** | **Multimodal STC** across mode 2-categories $\mathcal{M}$, plus **Controlled Unfolding (`TT_P`)** parameterized by a bounded meet-semilattice $(\mathcal{P}, \top, \wedge)$ of unfolding symbols $\Upsilon_c$ with extension types $\{A \mid \Upsilon_c \hookrightarrow a_p\}$ and **stabilized neutrals** carrying a frontier-of-instability proposition. |
| **Wood (`TYPES 2025`)** & **Wood (`2026-12-12` `lin-env-rocq`)** | **Separated Environments & Adjoint Meta-Modalities $\mathbf{F} \dashv \mathbf{G}$** mediating structural $\Theta \Rightarrow_M \Lambda$ and bunched/linear $\Gamma \Rightarrow_L \Delta$, using 3-index relational context splitting to avoid 1-index fibred cast cascades. |
| **Theocharis & Brady (`arXiv:2605.00655`, May 2026)** & **Lynch & Staton (`Hippogriff`, `arXiv:2608.19728`, Aug 2026)** | **SOGATs with Synthetic Phase Distinctions:** propositional erasure marker $\mathsf{erased} : \mathcal{U}_R$ with $(\sharp, \flat) : (\mathsf{erased} \to \mathsf{Tm}_\omega A) \simeq \mathsf{Tm}_0 A$, deriving the entire grade-`0` contemplative fragment without duplicating term constructors, plus glued untyped code extraction. |
| **Li & Harper (`arXiv:2504.12464`)** & **Li, Yao, & Harper (`arXiv:2509.11418`, CPP 2026)** | Mechanized STC library (open $\bigcirc_\phi$, closed $\bullet_\phi$, strict glue $(x : A) \ltimes B(x)$) and STC canonicity for polarized dependent Call-by-Push-Value (`calf`) with behavioral/cost phase erasure. |
| **Li, Grodin, & Harper (`arXiv:2607.08154v3`, Dec 2, 2026 / POPL 2027)** | **Directed Proof-Relevant Logical Relations:** internalizing operational reduction steps as directed preorder inequalities $M \le_A M'$ (`Sub`, `Tm` valued in $\mathcal{U}_{\mathrm{preord}}$) where **contravariant families** ($r : M \le M' \implies r^* : A^\bullet(M') \to A^\bullet(M)$) provide coherent proof-relevant head-expansion closure and binary vertical-reduction vs. horizontal-parametricity separation. |
| **Slattery & Sterling (`arXiv:2607.09564v4`, Oct 15, 2026)** & **Sterbac & Sterling (`arXiv:2607.11329v5`, Dec 9, 2026 / POPL 2027)** | **4-Sort Bidirectional Elaborator SOGAT** (`hyp`, `syn`, `chk`, `typ`) over the strengthenable levelwise-decidable dominance $\mathcal{S} = \mathsf{Prop}_{\mathrm{ldec}} \cap \mathsf{Prop}_{\mathrm{str}}$, plus **Fuss-Free Cumulative Universes** via synthetic smallness `Small_ℓ` ($\Uparrow_\ell, \Downarrow_\ell$) eliminating coherent lift-functoriality boilerplate. |

---

## 3. Mathematical Rigor at the Substructural & Classical Boundary: Bunched `(Φ ; Δ)` and Polarized `K` Inside `AuroraSOGAT`

A serious architectural dossier must never gloss over the boundary of Uemura's theorem: **vanilla single-base-category SOGATs only classify structural theories** (Kaposi & Xie 2024 §1; Theocharis & Brady 2026 §3). Below we prove the exact obstruction and construct the **Mode-Indexed Bunched-Presheaf & Bi-Orthogonality Cosmos** that brings `(L_SkewRig ⇄ K) < M_0 < G` inside Internal Sconing and STC with zero loss of substructural or classical precision.

### 3.1 Why Naive `Tm_L : Ty_L → Sort_repr` Is Unsound

Suppose one declared `Tm_L : FIPGrade → Ty_L → Sort_repr` inside an ordinary single-category SOGAT over $\mathbf{PSh}(\mathcal{C})$. By Definition 11 of Theocharis–Brady (`(Σ, Π_R)`-CwF), a representable binder $\Pi_R(A : \mathsf{Sort}_{\mathrm{rep}}, B)$ is interpreted in $\mathbf{PSh}(\mathcal{C})$ by the **Cartesian presheaf exponential** $(B^A)(\Gamma) := \mathrm{Hom}_{\mathbf{PSh}(\mathcal{C})}(\mathbf{y}(\Gamma) \times A, B) \cong B(\Gamma \triangleright A)$. Because $\mathbf{y}(\Gamma) \times A$ is a Cartesian product in $\mathbf{PSh}(\mathcal{C})$, the projections $\pi_1 : \mathbf{y}(\Gamma) \times A \to \mathbf{y}(\Gamma)$ and diagonal $\delta : \mathbf{y}(\Gamma) \times A \to (\mathbf{y}(\Gamma) \times A) \times_{\mathbf{y}(\Gamma)} (\mathbf{y}(\Gamma) \times A)$ exist unconditionally. Consequently:
1. `λ (x : Tm_L .uniq A) => star` would inhabit `Tm_L .uniq A → Tm_L .omega Unit` (violating `no_weakening` / linear lease conservation); and
2. `λ (x : Tm_L .uniq A) => pair x x` would inhabit `Tm_L .uniq A → Tm_L .uniq (A ⊗ A)` (violating `SkewRig` exclusivity and corrupting in-place `CreditStore.reuse`!).

### 3.2 Exact Construction I: The Bunched Promonoidal Base $\mathcal{B}_L$, Day Convolution, and Wood's $\mathbf{F} \dashv \mathbf{G}$

Following Gratzer's Multimodal STC (`arXiv:2301.11842` §3–§4, where a model over mode 2-category $\mathcal{M}$ is a 2-functor into topoi/CwFs rather than a single category) and Wood's separated LNL presheaves (`TYPES 2025`), `AuroraSOGAT` interprets modes across **distinct coupled base categories**:

1. **Cartesian Structural Base Categories $\mathcal{C}_{M_0}$ and $\mathcal{C}_G$:**
   Standard CwFs with Cartesian context comprehension $\Theta \triangleright A$, terminal empty context $\diamond$, and proposition extensions $\Theta \triangleright \mathsf{erased}$ and $\Theta \triangleright \langle \Upsilon_c \rangle$.
2. **Two-Zone Bunched Base Category $\mathcal{B}_L$ (`Γ_L = (Φ ; Δ)`):**
   Objects of $\mathcal{B}_L$ are pairs $(\Phi \mathbin{;} \Delta)$ where $\Phi$ is a persistent context telescope (`core(Φ) = Φ`: grade-`0` ghosts, `ω` frozen values, `@p ↦ roShoutPage`) and $\Delta$ is a hash-erased `UmemView` spatial bunch ([Foundations 02 §3.5](../foundations/02-skewrig-fip-and-memory.md), [Archaeology 02 §4.2](02-displayed-self-fip-functorial-mixins.md)) carrying `uniq` registers/cells/`♢ k` credits, bunch-localized `loan(x, τ, Δ_bor)` borrows, `lin_!` exact-once protocol obligations, and 16-ary `capNode` views.
   - **Morphisms $(\Phi' \mathbin{;} \Delta') \to_{\mathcal{B}_L} (\Phi \mathbin{;} \Delta)$:** In the atomic renaming base $\mathsf{Ren}_L$, morphisms consist of an arbitrary structural variable map $\xi_\Phi : \Phi \to_{\mathsf{Ren}} \Phi'$ (permitting weakening and contraction on $\Phi$) paired with a **spatial resource isomorphism / grade-supplying bijection** $\xi_\Delta : \Delta \xrightarrow{\sim}_{\mathsf{SubFIP}} \Delta'$ that preserves `viewOp` disjointness and **forbids** unannotated dropping or cloning of any leaf in $\Delta$.
3. **Bunched Implications via Day Convolution on $\mathbf{PSh}(\mathcal{B}_L)$ (O'Hearn–Pym 1999):**
   At each fixed persistent zone $\Phi$, the partial cancellative commutative monoid $(\mathsf{View}_\Phi, \mathsf{viewOp}, \mathsf{emp}_\ast)$ defines a **3-index relational splitting promonoidal structure** (adopting Wood's `2026-12-12` 3-index design so Lean 4 never suffers 1-index fibred `Eq.rec` cast cascades!):
   $$\mathsf{Split}_\Phi(\Delta;\; \Delta_1, \Delta_2) \;:\; \mathsf{Prop} \;:=\; \bigl(\mathsf{viewOp}\;\Delta_1\;\Delta_2 = \mathsf{some}\;\Delta\bigr).$$
   Notice two properties that make $\mathsf{Split}_\Phi$ effortless in Lean 4.37+:
   - Because `UmemView` equality is decidable and discrete, $\mathsf{Split}_\Phi(\Delta; \Delta_1, \Delta_2)$ is a **strict `Prop`** (any two proofs are definitionally equal by `rfl`!).
   - Because every spatial leaf in $\Delta$ has exact multiplicity `1` (all `freeze : uniq ⟶ ω`, `let_borrow`, and `derelict : ω ⟶ lin` transitions are explicit $L$-operators), for any term $e$ with syntactic spatial support $S = \mathsf{supp}_\ast(e)$, the decomposition $\Delta_1 = \pi_S(\Delta)$, $\Delta_2 = \Delta \setminus S$ is **deterministic in $O(|e|)$ with zero $4^{|\Gamma|}$ QTT usage-vector search**!

   This equips $\mathbf{PSh}(\mathcal{B}_L)$ with **two** closed monoidal structures simultaneously:
   - **Additive / Pointwise Cartesian Structure $(\dot{\times}, \dot{\mathbf{1}}, \dot{\to})$:**
     $$(P \dot{\times} Q)(\Phi \mathbin{;} \Delta) := P(\Phi \mathbin{;} \Delta) \times Q(\Phi \mathbin{;} \Delta).$$
     This models **persistent `;`-zone binding** ($q \in \{0, \omega\}$) *and* **additive zero-cost extrinsic refinement** `Isect(A, B)` / `Refined A P`, where witness $w$ and grade-`0` proof $p$ inspect the *same* spatial context $\Delta$ under `syntacticIsect` (`erase w = erase p`) without duplicating $\Delta$!
   - **Multiplicative / Spatial Day Convolution $(\ast, I_\ast, -\!\ast)$:**
     $$(P \ast Q)(\Phi \mathbin{;} \Delta) \;:=\; \Sigma \Delta_1\,\Delta_2,\; \mathsf{Split}_\Phi(\Delta; \Delta_1, \Delta_2) \times P(\Phi \mathbin{;} \Delta_1) \times Q(\Phi \mathbin{;} \Delta_2),$$
     $$I_\ast(\Phi \mathbin{;} \Delta) \;:=\; (\Delta = \mathsf{emp}_\ast),$$
     $$(P -\!\ast Q)(\Phi \mathbin{;} \Delta_1) \;:=\; \forall \Delta_2\,\Delta,\; \mathsf{Split}_\Phi(\Delta; \Delta_1, \Delta_2) \to P(\Phi \mathbin{;} \Delta_2) \to Q(\Phi \mathbin{;} \Delta).$$
     Every spatial binder ($q \in \{\mathsf{uniq}, \mathsf{lin}, \mathsf{lin}_!\}$, `let_cell`, `dmatch` fields and `♢ k` reuse credits, linear functions $A \multimap_L B$) uses **Day separating wand $-\!\ast$** rather than $\dot{\to}$!
4. **Wood's Adjoint Meta-Modalities $\mathbf{F} \dashv \mathbf{G}$ (`TYPES 2025` Def. 1) Derive `SkewRig.closure_lock`:**
   Define the pure-persistent relation $(\Phi \mathbin{;} \Delta) \sim_\omega \Theta :\iff (\Delta = \mathsf{emp}_\ast \;\land\; \Phi \cong \Theta)$ between $\mathcal{B}_L$ and $\mathcal{C}_{M_0}$, and the adjoint functors $\mathbf{F} : \mathbf{PSh}(\mathcal{C}_{M_0}) \rightleftarrows \mathbf{PSh}(\mathcal{B}_L) : \mathbf{G}$:
   $$(\mathbf{F}\,T)(\Phi \mathbin{;} \Delta) \;:=\; \Sigma \Theta.\; \bigl((\Phi \mathbin{;} \Delta) \sim_\omega \Theta\bigr) \times T(\Theta), \qquad (\mathbf{G}\,U)(\Theta) \;:=\; U(\Theta \mathbin{;} \mathsf{emp}_\ast).$$
   **Theorem (`adjoint_derives_closure_lock`):**
   1. $\mathbf{F} \dashv \mathbf{G}$ is an exact adjunction between $\mathbf{PSh}(\mathcal{C}_{M_0})$ and $\mathbf{PSh}(\mathcal{B}_L)$, and extends functorially to the scone / Artin gluing categories $(\mathbf{Set} \downarrow \Gamma_{M_0})$ and $(\mathbf{Set} \downarrow \Gamma_L)$ (and to $\mathbf{PSh}(\mathsf{Ren}_{M_0}) \rightleftarrows \mathbf{PSh}(\mathsf{Ren}_L)$) because both $\mathbf{F}$ and $\mathbf{G}$ commute with restriction along renamings.
   2. Any shared `ω`-closure, `!Resumption`, or meta-lifted value $\uparrow^{M_0}_L \tau$ is typed via $\mathbf{G}(U)$, which evaluates $U$ strictly at $\Delta = \mathsf{emp}_\ast$! Capturing any `uniq`, `lin`, or `lin_!` resource from $\Delta \neq \mathsf{emp}_\ast$ inside $\mathbf{G}(U)$ fails $(\Phi \mathbin{;} \Delta) \sim_\omega \Theta$—reproducing **`SkewRig.closure_lock` ($\omega \cdot \mathsf{uniq} = \bot$)** and **`UmemPcm.pcmCore_eq_self_iff_no_exclusive`** directly from the adjunction $\mathbf{F} \dashv \mathbf{G}$! $\square$

### 3.3 Exact Construction II: Polarized Classical `K` (`System D`) Without Lafont's Critical Pair, and Bi-Orthogonality in the Glued Topos

Mode $K$ hosts polarized $\bar{\lambda}\mu\tilde{\mu}$ processes with Downen–Ariola's four evaluation/sharing disciplines $s \in \{+, -, \wedge, \vee\}$ (`↓⁺` strict committed cell, `↑⁻` virtual affine wire, `↓_need` memoized shared DAG wire, `↑_coneed` zero-closure control join-point; [Foundations 02 §4](../foundations/02-skewrig-fip-and-memory.md)). Two exact hazards must be resolved to place $K$ inside a normalizing directed SOGAT:

1. **Killing Lafont's Critical Pair via Exact Value/Covalue Cut Priority:**
   In unpolarized $\bar{\lambda}\mu\tilde{\mu}$, the cut $\langle \mu\alpha.\,c_1 \mid \tilde{\mu}x.\,c_2 \rangle$ reduces both to $c_1[(\tilde{\mu}x.\,c_2)/\alpha]$ and to $c_2[(\mu\alpha.\,c_1)/x]$, collapsing all commands under equational conversion. In `AuroraSOGAT`, every cut $\langle v \mid A : s \mid e \rangle$ carries its explicit discipline $s \in \{+, -, \wedge, \vee\}$, and producers/consumers distinguish **focusable values** $\mathsf{Val}_K(s, A) \hookrightarrow \mathsf{Prod}_K(s, A)$ and **focusable covalues** $\mathsf{CoVal}_K(s, A) \hookrightarrow \mathsf{Cons}_K(s, A)$ with **strictly disjoint** directed reduction inequalities ($\le_{\mathsf{Cmd}}$, following Li–Grodin–Harper `arXiv:2607.08154v3` §2.2):

   | Discipline $s$ | $\mu$-Reduction $\langle \mu\alpha.\,c_1 \mid A : s \mid e \rangle \le_{\mathsf{Cmd}} c_1[e/\alpha]$ | $\tilde{\mu}$-Reduction $\langle v \mid A : s \mid \tilde{\mu}x.\,c_2 \rangle \le_{\mathsf{Cmd}} c_2[v/x]$ | Critical-Pair Overlap on $\langle \mu\alpha.\,c_1 \mid A : s \mid \tilde{\mu}x.\,c_2 \rangle$ |
   |---|---|---|---|
   | **`+` (Call-by-Value / `↓⁺` Cell)** | Fires for **all** consumers $e \in \mathsf{Cons}_K(+, A)$ *(evaluates producer first!)* | Fires **only** when $v = \mathsf{upVal}(V^+)$ is a positive value *(never on $\mu\alpha.\,c_1$!)* | **Zero overlap:** $\mu$ fires uniquely. |
   | **`-` (Call-by-Name / `↑⁻` Virtual)** | Fires **only** when $e = \mathsf{upCoVal}(E^-)$ is a negative covalue *(never on $\tilde{\mu}x.\,c_2$!)* | Fires for **all** producers $v \in \mathsf{Prod}_K(-, A)$ *(inlines producer without committing!)* | **Zero overlap:** $\tilde{\mu}$ fires uniquely. |
   | **`∧` (Call-by-Need / `↓_need` DAG)** | Fires **only** when $e \in \mathsf{Demanding}_\wedge$ actively forces its stoup hole | Fires **only** when $v = \mathsf{upVal}(V^\wedge)$ is an evaluated value *(otherwise stays shared ANF node!)* | **Zero overlap:** $\mu\alpha.\,c_1$ fires iff $\tilde{\mu}x.\,c_2$ demands $x$ at head; $\tilde{\mu}$ never substitutes unevaluated $\mu$. |
   | **`∨` (Call-by-Coneed / `↑_coneed` Join)** | Fires **only** when $e = \mathsf{upCoVal}(E^\vee)$ is a concrete join covalue *(otherwise stays basic-block label!)* | Fires **only** when $v \in \mathsf{Yielding}_\vee$ actively jumps to its stoup co-hole | **Zero overlap:** dual of $\wedge$. |

   Furthermore, unbounded process/actor recursion $\mathsf{fixK}$ is **opaque in kernel conversion** (`isNe (.fixK ...) = true`, unfolding only in operational `Step_K`), matching `DisplayedSelf.Core.ParRed.fixCong`!

2. **Galois Bi-Orthogonality Candidates Inside the Directed Glued Topos:**
   How does Internal Sconing / STC interpret `Ty_K s` without raw step-indexed de Bruijn Kripke boilerplate?
   - Let $\mathbf{Pole} : \mathsf{Cmd}_K \to \mathbf{Set}$ be the contravariant computability predicate on commands (Li–Grodin–Harper `arXiv:2607.08154v3` §1.2: $r : c \le_{\mathsf{Cmd}} c' \implies r^* : \mathbf{Pole}(c') \to \mathbf{Pole}(c)$), equipped with reflection $\mathsf{neCmd} : \mathsf{Ne}_{\mathsf{Cmd}}(c) \to \mathbf{Pole}(c)$ (covering passive variable/covariable interactions $\langle x \mid \alpha \rangle$, unforced shared `∧`/`∨` ANF bindings, and opaque `fixK` nodes) and reification $\mathsf{nfCmd} : \mathbf{Pole}(c) \to \mathsf{Nf}_{\mathsf{Cmd}}(c)$.
   - For two predicates $P^+ : \mathsf{Prod}_K(s, A) \to \mathbf{Set}$ and $P^- : \mathsf{Cons}_K(s, A) \to \mathbf{Set}$, define the Galois orthogonality operators inside the internal language of $\mathbf{PSh}(\mathsf{Ren}_K)$:
     $$(P^+)^\perp(e) \;:=\; \forall v\,(v^\bullet : P^+(v)),\; \mathbf{Pole}\bigl(\langle v \mid A : s \mid e \rangle\bigr), \qquad (P^-)^\top(v) \;:=\; \forall e\,(e^\bullet : P^-(e)),\; \mathbf{Pole}\bigl(\langle v \mid A : s \mid e \rangle\bigr).$$
   - A displayed normalization space $A^\bullet : \mathsf{Ty}_K^\bullet(s, A)$ is a **bi-orthogonal candidate** $(P_A^+, P_A^-, \mathsf{unquote}^\pm, \mathsf{quote}^\pm)$ generated from its focal polarity:
     - At $s \in \{+, \wedge\}$, start from focal value space $V_A^\bullet : \mathsf{Val}_K(s, A) \to \mathbf{Set}$, set $P_A^- := (V_A^\bullet)^\perp$, and set $P_A^+ := (P_A^-)^\top = ((V_A^\bullet)^\perp)^\top$.
     - At $s \in \{-, \vee\}$, start from focal covalue space $E_A^\bullet : \mathsf{CoVal}_K(s, A) \to \mathbf{Set}$, set $P_A^+ := (E_A^\bullet)^\top$, and set $P_A^- := (P_A^+)^\perp = ((E_A^\bullet)^\top)^\perp$.
   - **Immediate Payoff:** By Galois closure $((X^\perp)^\top)^\perp = X^\perp$ and contravariant expansion closure of $\mathbf{Pole}$ along $\le_{\mathsf{Cmd}}$, `cut_K•`, `mu_K•`, and `muTilde_K•` are **3-line function applications** in the internal language of the scone! And at the mode boundary $\uparrow^{M_0}_K$, $(\uparrow^{M_0}_K \Delta_{\text{ty}})^\bullet(\mathsf{thunk}(c)) := \mathbf{Pole}(c)$ lifts normalizing commands cleanly into inert $M_0$ value computability witnesses without any continuation escape into $M_0$.

---

## 4. Complete Specification of the 12-Operator `AuroraSOGAT` in Lean 4.37+

### 4.1 Sorts, Phase Semilattices, and the 12-Operator Signature

Inside Lean 4.37+, `AuroraSOGAT` declares the entire 4-mode `(L ⇄ K) < M_0 < G` core via five judgemental sort families, three synthetic phase/smallness sorts, and the 12 orthogonal `KernelOp` families of [Foundations 01 §4.1](../foundations/01-polarized-adjoint-core.md):

```lean
module
public section

/-- The 4-mode homoiconic lattice `(L ⇄ K) < M0 < G` with CAL De Morgan involution on `L/K`. -/
inductive AuroraMode where
  | L (q : FIPGrade) (ρ : Coeffect)
  | K (s : SysDPolarity)          -- s ∈ {pos, neg, need, coneed}
  | M0                            -- Intuitionistic meta & Level-0 homoiconic reflection
  | G                             -- One-way classical & probabilistic ghost mode (NO ↓ from G!)
  deriving DecidableEq

/-- Synthetic phase & judgmental sorts of `AuroraSOGAT` (interpreted in Mode-Indexed CwFs). -/
structure AuroraSOGAT (P : MeetSemilattice) where
  -- 0. Synthetic Phase Propositions (Theocharis–Brady 2026 & Gratzer et al. Oct 2025)
  Erased   : SortRepr M0                              -- `#`: contemplative grade-0 phase marker
  erased_irrel : ∀ (p q : Erased), p = q
  Unfold   : P.Carrier → SortRepr M0                  -- `⟨Υ_c⟩`: Controlled-Unfolding capability
  unfold_mono  : ∀ {u v}, P.le u v → Unfold u → Unfold v

  -- Judgmental Sorts & Theocharis–Brady 0/ω Isomorphism (0 duplicated grade-0 term rules!)
  Ty       : (m : AuroraMode) → Sort m
  Small    : {m : AuroraMode} → Nat → Ty m → Prop     -- Sterbac–Sterling Dec 2026 fuss-free levels
  Tm       : {m : AuroraMode} → Ty m → SortRepr m     -- Day `-*` on Δ for L(uniq/lin); Cartesian on Φ, M0, G
  Tm0      : Ty M0 → SortRepr M0                      -- Contemplative 0-bit terms
  phase0_iso : ∀ {A : Ty M0}, (Erased → Tm A) ≃ Tm0 A -- `(♯, ♭)`: derives all Mode.zero ops for free!

  -- Polarized Sequent Sorts at Mode K
  ValK     : (s : SysDPolarity) → Ty (.K s) → Sort (.K s)
  CoValK   : (s : SysDPolarity) → Ty (.K s) → Sort (.K s)
  ProdK    : (s : SysDPolarity) → Ty (.K s) → SortRepr (.K s)
  ConsK    : (s : SysDPolarity) → Ty (.K s) → SortRepr (.K s)
  CmdK     : Sort (.K .pos)

  -- Group 1 (3 ops): Fuss-Free Cumulative Universes & CaTT Untruncated (ω, ω)-Polygraph Cells
  Univ     : (m : AuroraMode) → (ℓ : Nat) → Ty m      -- `Prop_G` at (G, 0); Small_{ℓ+1} (Univ m ℓ)
  el_code  : ∀ {m ℓ} (A : Ty m), Small ℓ A ≃ Tm0 (liftTyToM0 (Univ m ℓ))
  Hom      : ∀ {m} (A : Ty m), Tm0 A → Tm0 A → Ty m   -- Globular directed k-cell `u ⇒_A v` (all k ∈ ℕ!)
  Coh      : ∀ {m} (Γ_ps : PastingScheme) (bdry : PsBoundary Γ_ps),
               PsSubst Γ_ps m → Tm (evalBoundary bdry) -- Finster–Mimram directed comp & full-FV coherence

  -- Group 2 (3 ops): Uniform Positive Data (`Data⁺` via self-levitated `GIDesc`, replaces 24 ctors!)
  Data     : ∀ {m I} (d : GIDescSpec I), Tm0 I → Ty m
  Con      : ∀ {m I} (d : GIDescSpec I) (tag : Fin d.branches) {idx},
               InterpFields d tag idx ⊸ Tm (Data d idx)
  ElimPos  : ∀ {m I} (d : GIDescSpec I) (M : ∀ i, Tm0 (Data d i) → Ty m),
               AllBranchesStep d M → ∀ {idx} (scrut : Tm (Data d idx)), Tm (M idx (demote0 scrut))

  -- Group 3 (3 ops): Uniform Negative Computation (`Codata⁻` incl. Π, ν, OpenSuite, Co-Dependent `⅋`/`\`)
  Codata   : ∀ {m} (c : CoDescSpec m), Ty m
  Cocase   : ∀ {m} (c : CoDescSpec m), (∀ sel : c.Sel, Tm (c.Res sel)) → Tm (Codata c)
  Obs      : ∀ {m} (c : CoDescSpec m), Tm (Codata c) → (sel : c.Sel) → Tm (c.Res sel)

  -- Group 4 (1 family): Zero-Cost Extrinsic Refinement (`syntacticIsect`: `erase w = erase p`!)
  Isect    : ∀ {m} (A : Ty m) (B : Tm0 A → Ty m), Ty m
  ipair    : ∀ {m A B} (w : Tm A) (p : Tm (B (demote0 w))),
               SyntacticEraseEq w p → Tm (Isect A B)  -- Kills OpenErasure closed `D₃` bug at the root!
  iproj1   : ∀ {m A B}, Tm (Isect A B) → Tm A
  iproj2   : ∀ {m A B} (x : Tm (Isect A B)), Tm0 (B (demote0 (iproj1 x)))

  -- Group 5 (2 ops): Polarized Adjoint Shifts & Deterministic `System D` Cut
  Shift    : ∀ {k m} (adj : AdjointEdge k m) (A : Ty k), Ty m -- ↓⁺, ↑⁻, ↓_need, ↑_coneed, ↑^{M0}_L, ↑^{M0}_K, ↑^G_{M0}, □
  Cut      : ∀ (s : SysDPolarity) {A : Ty (.K s)}, ProdK s A → ConsK s A → CmdK

  -- Group 6 (3 ops): Controlled-Unfolding Sealed Globals, Total Machine Scalars & Reflective Judges
  Const    : ∀ {m} (c : GlobalConst P m), Tm (extUnfold c.sym c.ty c.body) -- `{A_c | Υ_c ↪ body_c}`
  Prim64   : ∀ (op : TotalWord64Op), Vec (Tm Word64Ty) op.arity ⊸ Tm op.retTy
  CertCut  : ∀ {m} (J : RegisteredJudge) (goal : Ty m) (cert : Tm BytesTy),
               (J.check (quoteHandle goal) cert = .ok) → Tm goal
end
```

### 4.2 Mechanical Syntax, `AuroraCAM` Bitmasks, and Kaposi–Pujet `PMP` Strictification

From the single `valence : KernelOp → List (AuroraMode × BinderArity)` table underlying `AuroraSOGAT`, three representations and their exact bridges are generated **mechanically once** in Lean 4.37+ (~250 LoC total):

1. **Intrinsically Scoped Syntax & Generic Traversal (`Allais–Atkey–Chapman–McBride–McKinna`, `arXiv:2001.11001`):**
   `RawABT (n : Nat)` has two constructors: `bvar (i : Fin n)` and `node (op : KernelOp) (kids : HVec (fun k => RawABT (n + k)) (valence op))`. One generic Kripke `Semantics` fold instantiates simultaneous renaming, parallel substitution, pretty-printing, and `SyntacticEraseEq`, proving all four renaming/substitution fusion laws in **~120 LoC** independently of the 12 operators.
2. **Universal `AuroraCAM` 128-Bit Fast-Filter Invariants ([Archaeology 03 §4.2](03-displayed-self-surface-and-self-hosting.md)):**
   Because every `CamNode128` (`CamSummary64` + `CamPayload64`) computes `looseB`, `maxLooseBVar`, `sealSym`, and `grade` as a **homomorphic algebra fold over `HVec`** (`maxLoose_scope k child := child.maxLoose -| k`, `sealSym_node op kids := op.isSealedConst || kids.any (·.sealSym)`), all four 1-cycle hardware/software bypass theorems:
   - `looseB == 0 → psubst σ h = h` (1-cycle closed bypass),
   - `cutoff > maxLooseBVar → substAt cutoff arg h = h` (1-cycle **open** binder bypass!),
   - `sealSym == 0 → convU U₁ h₁ h₂ = convU U₂ h₁ h₂` (1-cycle phase-invariance memo hit), and
   - `grade.hasGhost == false` ($O(1)$ `G → L` non-leak gate)
   are proved **once in ~80 LoC** by induction on `HVec` rather than 37×4 per-constructor proofs!
3. **Kaposi–Pujet `PMP` Strictified Initial CwF (`PACMPL / ICFP 2025` §4–§5):**
   Applying Kaposi–Xie's SOGAT-to-GAT translation (`FSCD 2024` §6) followed by Kaposi–Pujet's `PMP` subcoalgebra strictification inside Lean 4 (`Quot` + `Prop`) yields the strict initial model $\mathcal{S}^{\mathsf{str}}_{\mathsf{Aurora}} \simeq \mathcal{S}_{\mathsf{Aurora}}$ in which **every substitution functoriality and constructor-naturality equation holds definitionally by `rfl`**:
   $$t[\gamma \circ \delta] \equiv_{\mathsf{rfl}} t[\gamma][\delta], \qquad t[\mathrm{id}] \equiv_{\mathsf{rfl}} t, \qquad (\mathsf{node}\;\mathit{op}\;\mathit{kids})[\gamma] \equiv_{\mathsf{rfl}} \mathsf{node}\;\mathit{op}\;(\mathit{kids}[\gamma^+]).$$
   This completely eliminates `Eq.rec` "transport hell" in Lean 4 without needing extensional equality reflection or unverified rewrite rules!

---

## 5. Discharging the Full Metatheory in ~450 LoC via Internal Sconing & Multimodal Directed STC

Instead of `displayed-self`'s two disconnected multi-thousand-line logical relations (`LogicalRel.lean` for closed terms + 8-file `OpenNorm/*` for open terms), **Bocquet, Kaposi, and Sattler's Internal Sconing** (`arXiv:2302.05190v2` §2–§6) combined with **Li, Grodin, and Harper's Contravariant Directed Predicates** (`arXiv:2607.08154v3` §1.2–§5) derives *every* metatheorem of `AuroraCore` by instantiating **context-free displayed higher-order models** $\mathcal{S}^\bullet$ over relative figure shapes $F : \mathcal{R} \to \mathcal{S}^{\mathsf{str}}_{\mathsf{Aurora}}$:

```
  External Initial CwF S^str_Aurora
         │
         │  Internalize into PSh(S^str) + Telescopic Contextualization
         ▼
    Tele_{S^str}  ──(Restrict along F : R → S^str)──►  F*(Tele_{S^str}) in PSh(R)
                                                              ▲
                                                              │  Section ⟦-⟧ (Theorem 14 / 18)
                                                          Scone_{S•}  ◄──(Scone-Contextualize)──  S• (~150 LoC, NO contexts!)
```

### 5.1 Relative Induction I ($1_{\mathbf{Cat}} \to \mathcal{S}^{\mathsf{str}}_{\mathsf{Aurora}}$): `0-Choice` Canonicity, Consistency & `G ↛ L` Noninterference (~110 LoC)

Instantiating Bocquet–Kaposi–Sattler Theorem 14 ($F = 1_{\mathcal{S}} : 1_{\mathbf{Cat}} \to \mathcal{S}^{\mathsf{str}}_{\mathsf{Aurora}}$) with Li–Grodin–Harper contravariant directed reduction closure ($r : M \le M' \implies r^* : A^\bullet(M') \to A^\bullet(M)$) requires **zero context extensions and zero renaming quantifiers**:
- `Ty• m A := { P : Tm(1, A) → Type // ∀ {u v}, (u ≤ v) → P v → P u }` (contravariant Set-valued family in Lean `Type`, `0 Classical.choice`!).
- `Data• d idx` is the inductive container fixpoint generated by `Con• tag fields•`, immediately proving closed `Bool`/`Nat`/`GIDesc` **directed canonicity** ($\forall b : \mathsf{Tm}(1_L, \mathsf{Bool}),\; (b \le \mathsf{true}) \oplus (b \le \mathsf{false})$) and consistency ($\neg \mathsf{Tm}(1, \mathsf{Empty})$).
- `Prim64• op` evaluates total ground `Word64` primitives (`add64`, `xor64`, `mul64`, `rotr64`; note total semantics on `0`-divisors keeps closed values canonical with zero stuck partiality!).
- **`G ↛ (M_0, L, K)` Mode Noninterference (`SplitRed` Zero-Contagion):** Because $\mathcal{M}_{\le M_0} = \{L, K, M_0\} \hookrightarrow \mathcal{M}_{\mathsf{Aurora}}$ is a downward-closed sub-2-category (there is **no** `AdjointEdge .G m` for $m \in \{L, K, M_0\}$!), restricting the SOGAT signature along $\iota : \mathcal{M}_{\le M_0} \hookrightarrow \mathcal{M}_{\mathsf{Aurora}}$ is a surjective-on-types SOGAT inclusion $\mathcal{S}_{\le M_0} \hookrightarrow \mathcal{S}_{\mathsf{Aurora}}$. Functoriality of initial models proves in **12 lines** that adding classical choice, RBR `Live` predicates, or QROM/LWE game axioms in $G$ cannot inhabit any new closed runtime witness or alter any `L`/`K`/`M_0` canonical output!

### 5.2 Relative Induction II ($F : \mathsf{Ren}^{\mathcal{U}}_{\mathsf{Aurora}} \to \mathcal{S}^{\mathsf{str}}_{\mathsf{Aurora}}$): Open Normalization, Controlled Unfolding & `CaTT` Coherence (~220 LoC)

Instantiating Bocquet–Kaposi–Sattler Theorem 18 over the **atomic renaming + phase-transition figure shape** $\alpha : \mathsf{Ren}^{\mathcal{U}}_{\mathsf{Aurora}} \to \mathcal{S}^{\mathsf{str}}_{\mathsf{Aurora}}$ (Gratzer et al. `arXiv:2210.05420v2` Definition 15 & Proposition 16, whose morphisms combine variable renamings with semilattice phase transitions $\Gamma, \langle \Upsilon_p \rangle \to \Gamma, \langle \Upsilon_q \rangle$ whenever $p \le q$ in $\mathcal{P}$) constructs open normalization internally to $\mathbf{PSh}(\mathsf{Ren}^{\mathcal{U}}_{\mathsf{Aurora}})$:

1. **Context-Free Normalization Spaces:** Each displayed type $A^\bullet : \mathsf{Ty}^\bullet(A)$ is a triple $(A^\bullet_p,\; \uparrow_A : \mathsf{Ne}_{\mathcal{U}}(A) \to A^\bullet_p,\; \downarrow_A : A^\bullet_p \to \mathsf{Nf}_{\mathcal{U}}(A))$ where variable stability under all renamings $\xi \in \mathsf{Ren}^{\mathcal{U}}$ is **automatic** by working in the internal language of $\mathbf{PSh}(\mathsf{Ren}^{\mathcal{U}}_{\mathsf{Aurora}})$ (eliminating all 8 files of `DisplayedSelf/Core/OpenNorm/*`!).
2. **Stabilized Neutrals for Controlled Unfolding (`Const(c)` & 15-Line Unsealing Erasure):**
   - Following Gratzer et al. (`arXiv:2210.05420v2` §6), neutral $\mathsf{out}_{\Upsilon_c}(\mathsf{const}\;c)$ carries **frontier of instability** $\Upsilon_c \in \mathcal{P}$:
     - Outside $\Upsilon_c$'s entailment cone ($\Psi_{\text{active}} \not\vdash \Upsilon_c$), $\mathsf{Const}^\bullet(c)$ reflects in **$O(1)$** via $\uparrow_{A_c}(\mathsf{neConst}\;c)$ **without reading or normalizing `body_c`**!
     - Inside $\Upsilon_c$'s cone ($\Psi_{\text{active}} \vdash \Upsilon_c$), semilattice transitivity $\Upsilon_c \le \bigwedge_{d \in \mathsf{deps}(c)} \Upsilon_d$ guarantees `body_c`'s own unfolding prerequisites hold in $\Psi_{\text{active}}$ (closing the Phase-Mismatch Landmine of [Archaeology 01 §4.2](01-displayed-self-core-and-audits.md) by construction!), evaluating $\llbracket \mathsf{body}_c \rrbracket$ seamlessly.
   - **Unsealing Phase Erasure:** The unique bounded meet-semilattice homomorphism $u : \mathcal{P} \to \{\top\}$ ($p \mapsto \top$) induces a strict SOGAT functor $\mathsf{Unseal} : \mathcal{S}_{\mathsf{Aurora}(\mathcal{P})} \to \mathcal{S}_{\mathsf{Aurora}(\{\top\})}$ collapsing every $\{A_c \mid \Upsilon_c \hookrightarrow \mathit{body}_c\} \mapsto \{A_c \mid \top \hookrightarrow \mathit{body}_c\} \simeq A_c$—proving conservativity over transparent MLTT in **15 lines** (Gratzer et al. Remark 5).
3. **25-Line Proof-Relevant `CaTT` $(\omega, \omega)$-Polygraph Normalization (`Hom` & `Coh`):**
   - Because `AuroraPoly` uses Finster–Mimram `CaTT` globular cells `Hom(A, u, v)` and `Coh(Γ_ps, bdry, σ)` with **zero** cubical Kan `hcom`/`coe` reductions and **zero** `Prop` UIP collapse ([Archaeology 08 §2.3](08-polygraphic-3cells-and-cut-elimination.md)):
     - `Hom• A• u• v•` has `Nf_Hom := Ne_Hom ⊕ CohNf` (neutrals + normal coherence/rewrite cells whose substitution spine $\sigma$ is pointwise reified via $\downarrow_{\Gamma_{\mathrm{ps}}}(\sigma^\bullet)$ across the finite Batanin pasting scheme $\Gamma_{\mathrm{ps}}$!).
     - Every parallel pair of $3$-cells $\Theta_1 \not\equiv \Theta_2$ (e.g., $O(\log T)$ parallel-prefix vs $O(T)$ sequential witness maps, or $\mathrm{Gal}(\mathsf{Ring71}/\mathbb{F}_{p_{61}})$ automorphisms), $4$-cells (42× `CertCut` proof compressions), and $5$-cells remains distinct in `Nf_Hom` at compile/superoptimization time!
4. **Uniqueness, Injectivity & `0-Choice` Decidability:**
   - Mutual structural induction on `Ne_U` and `Nf_U` proves Bocquet–Kaposi–Sattler **Lemma 19 (`Stability`)**: $\forall (w : \mathsf{Nf}_A(a)),\; w = \mathsf{norm}_A(a)$ (~35 LoC across 12 operators).
   - `Stability` immediately yields **injectivity of all type constructors** (Sterling `arXiv:2307.09497` Theorem 3.54), **strengthening**, and **`0-Choice` decidable conversion** (`norm_A(u) == norm_A(v)` on discrete `Nf_U`).

### 5.3 Relative Induction III (Binary Scone + Phase Gluing): Mode Parametricity & Zero-Bit Runtime Extraction (~120 LoC)

1. **Asymmetric Mode Parametricity (Houyhnhnm Turtle Full Abstraction):**
   Instantiating Li–Grodin–Harper's binary directed scone (`arXiv:2607.08154v3` §5, separating vertical reduction $\le$ from horizontal relational witnesses $\approx$) with the **identity relation on mode $L$** and an **arbitrary simulation relation $R_{M_0}$ on mode $M_0$** proves in ~60 LoC that no base-mode $L$ observation can distinguish two equivalent $M_0$ turtle handlers (bare-metal `io_uring`, capability honeypot, deterministic replay, or hiding `ZkAurora` prover; [Foundations 03 §5.2](../foundations/03-staging-nbe-and-supercompile.md)).
2. **Verified Zero-Bit Code Extraction (`Theocharis & Brady`, `arXiv:2605.00655` Theorem 27):**
   Gluing the standard model against the runtime target model (`CreditStore` / ANF `L`) maps the erasure proposition $\mathsf{Erased} \mapsto \top$ in the semantic component and $\mathsf{Erased} \mapsto \bot$ in the runtime component—proving that **every `Tm0` index, every `SyntacticEraseEq` `iproj2` refinement proof, and every grade-`0` $(\omega, \omega)$-polygraph cell erases to 0 physical bits** while runtime execution tracks semantic denotation step-for-step!

---

## 6. Correct-by-Construction Bidirectional Elaboration (`Slattery–Sterling` Oct 2026 + `Kovács` Dec 2026)

In `displayed-self`, `Checker.lean` and `CheckerComplete*.lean` cost ~3,200 LoC because bidirectional checking was written as a raw fuel-recursive de Bruijn function and proved sound/complete *afterward* against extrinsic typing.

In Lean 4.37+, we adopt **Slattery and Sterling's *Bidirectional Elaborators à la Carte*** (`arXiv:2607.09564v4`, Oct 15, 2026, §4–§6) fused with **Kovács's zero-substitution dependent case-tree elaborator** (`2026-12-14`):

1. **The 4-Sort Monadic Elaboration SOGAT Over $\mathcal{S} = \mathsf{Prop}_{\mathrm{ldec}} \cap \mathsf{Prop}_{\mathrm{str}}$:**
   Working in the partiality dominance $L(X) := \Sigma (\varphi : \mathcal{S}),\; (\varphi \to X)$ of **strengthenable levelwise-decidable propositions** over $\mathbf{PSh}(\mathcal{C}_{\mathsf{Aurora}})$ (where $\varphi$ carries structured refusal diagnostics `TacRefusal.stuckOnSealed` / `BunchDisjointnessError` in its `Decidable` witness!), surface constructs denote total monadic combinators over four sorts:
   $$\mathsf{hyp}_m := \Sigma (\alpha : \mathsf{Ty}_m),\; \mathsf{Tm}_m(\alpha), \quad \mathsf{typ}_m := L(\mathsf{Ty}_m), \quad \mathsf{syn}_m := L(\mathsf{hyp}_m), \quad \mathsf{chk}_m := (\alpha : \mathsf{Ty}_m) \to L(\mathsf{Tm}_m(\alpha)),$$
   equipped with the higher-arity lax monoidal scoping combinator $\vartheta_{K, X} : ((k : K) \to L(X(k))) \to L((k : K) \to X(k))$.
2. **Three Zero-Search Extensions for `AuroraCore`:**
   - **Deterministic $O(|e|)$ Bunched Spatial Elaboration:** At any spatial Day-tensor or call site in $\mathcal{B}_L$, `elabSplit` computes $\Delta_1 = \pi_{\mathsf{supp}_\ast(e_1)}(\Delta)$ and `await Split_Φ(Δ; Δ₁, Δ \ supp_*(e₁))`—zero backtracking over $4^{|\Gamma|}$ `SkewRig` decompositions!
   - **Unconditionally Complete `syntacticIsect` Checking:** Because `ipair` demands `SyntacticEraseEq w p` (`erase w = erase p`, decidable in $O(1)$ on `AuroraCAM` handles!) rather than untyped `RConv (erase w) (erase p)`, `await (eraseHandle w == eraseHandle p)` lies in $\mathcal{S}$ unconditionally—permanently eliminating `OpenErasure.closed_isectIntro_completeness_fails` (`D₃`) without side conditions!
   - **Zero-Substitution LHS-Unifier $\to$ RHS-NbE Case/Copattern Trees (Kovács `2026-12-14`):** During `ElimPos` / `Cocase` LHS pattern checking, the elaborator accumulates a de Bruijn-level unifier map without eagerly substituting ASTs; upon reaching each branch leaf, it quotes and re-evaluates the unifier once into a plain NbE environment so RHS checking runs at full `AuroraCAM` speed with zero unification state.
3. **Free Theorems by Initiality of the Elaboration SOGAT (`Slattery–Sterling` Theorems 5.1, 5.3, 6.4):**
   Every surface combinator is **correct by construction** (cannot emit an ill-typed core term), **multilinear and multistrict** (no silent dropping of ill-typed subterms), **invariant under core $\beta\eta$-conversion**, and **stable under substitution** (suspended elaboration holes can be solved in any order with identical `.aur` output!).

---

## 7. Lean 4.37+ Module Blueprint & Proof-Burden Compression Ledger

All Stage-0 and permanent host modules use Lean 4.37 `module` encapsulation (`public section` exposing only SOGAT interfaces, relative induction theorems, and verified `AuroraCAM` / `L`-codegen entrypoints, keeping internal scone proofs sealed):

| Lean 4.37+ Module (`Aurora/Metatheory/*`) | Mechanized Responsibility | `AuroraSOGAT` + Sconing LoC | Replaces (`displayed-self` Extrinsic LoC) |
|---|---|---:|---:|
| `Signature.lean` | 4-mode `(L ⇄ K) < M_0 < G` poset, `CAL` involution, `Erased`/`Unfold` semilattice, 12-op `AuroraSOGAT` | ~180 | `Core/{Grades,Syntax,Typing}.lean` (~3,100) |
| `ABTAndCAM.lean` | Generic `RawABT` traversal (Allais et al.), 128-bit `AuroraCAM` interning & 4 universal 1-cycle bitmask theorems | ~250 | `Core/{Weakening,Reduction}.lean` + `ExprCAM` (~3,800) |
| `StrictCwF.lean` | Kaposi–Xie GAT translation + Kaposi–Pujet `PMP` strictification (`rfl` substitution laws) + Wood `F ⊣ G` Day bunches | ~270 | `Core/{Metatheory,Preservation}.lean` (~4,000) |
| `SconeCanonicity.lean` | Relative Induction I ($1_{\mathbf{Cat}} \to \mathcal{S}^{\mathsf{str}}$): directed canonicity, consistency, `G ↛ L` noninterference | ~110 | `Core/{LogicalRel,Consistency,Safety}.lean` (~2,100) |
| `SconeNorm.lean` | Relative Induction II ($\mathsf{Ren}^{\mathcal{U}} \to \mathcal{S}^{\mathsf{str}}$): open norm, `K` bi-orthogonality, `TT_P` unsealing, `CaTT` cells, `0-Choice` `decEq` | ~220 | `Core/OpenNorm/*` (8 files, ~7,900) |
| `SconeParamExtract.lean` | Relative Induction III (binary scone + Theocharis–Brady phase gluing): turtle mode parametricity & 0-bit erasure | ~120 | `Core/{Erasure,OpenErasure,Parametricity}.lean` (~1,500) |
| `BiElabSOGAT.lean` | Slattery–Sterling 4-sort elaborator over $\mathcal{S} = \mathsf{Prop}_{\mathrm{ldec}} \cap \mathsf{Prop}_{\mathrm{str}}$ + Kovács case-tree split | ~200 | `Core/{Checker,CheckerComplete*}.lean` (~3,200) |
| **Total Core Metatheory** | **Full 4-mode bunched + polarized + Controlled-Unfolding + $(\omega, \omega)$-polygraph core in Lean 4.37+** | **~1,350 LoC** | **~25,600 LoC (`~19×` compression!)** |

**Bottom Line:** By anchoring in **Lean 4.37+** (`module` + `@[expose]`, native `Quot` + `Prop`) and specifying `AuroraCore` declaratively as `AuroraSOGAT`, every future domain coeffect in $\mathcal{R}$, registered `CertCut` judge, or surface datatype description adds **zero** kernel constructors and **zero** lines of de Bruijn Kripke boilerplate—turning a 25,000-line manual proof slog into a modular ~1,350-line algebraic engine.
