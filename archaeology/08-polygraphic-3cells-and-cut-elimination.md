> **Historical Research & Design-Archaeology Log (`archaeology/01..17`):** This document preserves primary-source research and design-archaeology notes from Aurora's architectural synthesis. Where any proof-system selection, core calculus signature, or OS boundary differs from the finalized specification, [`ARCHITECTURE.md`](../ARCHITECTURE.md) and [`archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md`](18-proof-coldwater-dww-tricks-and-external-specs.md) are normative.

# 08 — Untruncated $(\omega, \omega)$-Polygraphs, Causal Coin Wires, Diagram Dualization, and the Cut-Elimination Trust Dial

**Position in stack:** Higher-dimensional rewriting, causal protocol typing, adjoint optic/receiver synthesis, and multi-party cut-lowering metatheory (`L1b`–`L2b` bridge).  
**Connects to:** [Foundations 01: Polarized Adjoint Core](../foundations/01-polarized-adjoint-core.md) · [Foundations 02: SkewRig & Sharing Shifts](../foundations/02-skewrig-fip-and-memory.md) · [Foundations 03: Staging & Slotted E-Graphs](../foundations/03-staging-nbe-and-supercompile.md) · [Foundations 04: Double Category & Judges](../foundations/04-arrows-refinement-and-judges.md) · [Proof Machine 01: Aff_M & MBPs](../proof-machine/01-aff-programs-and-index-mbps.md) · [Proof Machine 02: Oracle Algebra](../proof-machine/02-oracle-algebra-and-hiding.md) · [Semantic OS 03: CoReceipts & Soonvars](../semantic-os/03-open-world-soonvars-and-portals.md)

---

## 1. Archaeological Audit of Existing Higher-Diagram & Rewriting Foundations

Across `dregg-winter-workshop`, twelve Lean modules (~16,400 LoC across `Dsig/{Hypergraph, Category, Rewrite, Coalgebra, Compiler, Piop, Spine}` and `PanZk/{Bushel, ZkLean}`) independently mechanized fragments of string-diagram rewriting, reverse-mode optics, cospan composition, and proof shrinking. Surveying their exact theorems and structural seams explains why `dwwn` unifies them into one graded higher polygraph (`AuroraPoly`):

| Existing Module (LoC) | What Was Proved | Structural Seam Exposed |
|---|---|---|
| `Dsig.Hypergraph.{Ir, Net, Adjoint, Optic, OpticSound}` (`3,968`) | Flat CSR hypergraph `Hg` (`WSort ::= field \| index` over `Fp61`); `QTerm` degree $\le 2$ monomials; reverse-mode transposed Jacobian `pair_jvp_eq_pair_rev` ($\langle a, \mathsf{jvp}\;t\rangle = \langle \mathsf{rev}\;a, t\rangle$) under `EdgeShaped` (`Hg.wf ∧ Hg.ordered`); `toOptic_rev_eval`. | Hardcoded to `Fp61`; `Op.terms` emits `[]` on `Lookup` (Rust panics with `HgError::Unsupported`, forcing external Shout surgery); `wf_alone_allows_duplicate_targets` and `duplicate_target_port_breaks_naive_rev` show raw hypergraphs lack structural monogamy; zero representation of commitment cuts or transcript coins. |
| `Dsig.Category.HypergraphOptic` (`1,592`) | `AdjointOptic R A B` over any `LawfulCommRing R`; `composeOptic`, `tensorOptic` preserving `IsExactLinearAdjoint`; `hadamard_selfAdjoint` ($H^\top = H$); `mulLayer_sumcheck_soundness` ($2(m+m)/|S|$). | Purely functional: as noted in `Rvsdg.lean`, the optic records an abstract tape in `Type` without counting or committing witness columns or synthesizing a verifier receiver. |
| `Dsig.Category.{OpenPiop, BlindedPortZk}` & `PanZk.Bushel.CoReceipt` (`2,731`) | Cospan fractional bus balance (`kirchhoff_formal`, `openPiop_kirchhoff_sound` when multiplicities $< p_{61}$); salted 50-byte `TurboShake12` two-prover port composition (`blindedPort_compose_or_collision` without hash-injectivity axioms); `falsifier_postChallenge_anchor_allows_splicing`; 1st-Futamura `CoReceipt` half-turns (`coReceipt_blind_assembly_sound_or_collision`) and 8-slot `BatchCoReceipt`. | Local single-prover IPC fusion and two-prover `BlindedPortZk` / offline `CoReceipt` assembly are authored as disconnected circuits and proof stacks rather than two evaluation regimes (cut-eliminated vs. cut-frozen) of one typed sequent cut $\langle P \mid B \mid Q \rangle$. |
| `Dsig.Rewrite.{DpoAndCanonRelay, InteractionNet}` (`1,100`) | Span rules `Rule := { keep, cut, paste }`, `checkDpoStep`, `dpoStep_sound`, `gluing_pushout`; Lafont `LafontNetWF` ($\le 2$ endpoints/wire), `activePair_isolated_wire`, and 1-step strong diamond `lafontStep_diamond`. | `DpoAndCanonRelay` rewrites untyped undirected bags of edges without interface preservation (`DPOI`) or match convexity—unsound for causal circuits without Frobenius cups/caps because non-convex matches introduce directed cycles. |
| `Dsig.Compiler.{Rvsdg, WRegion, Coeffects, SlottedEgraph, FutamuraWordMembrane}` (`8,669`) | Structured `gamma`/`theta` regions without `PC` columns; `Usage × WidthGrade` coeffects; `SlottedTemplate R` + `AppliedClass (classId, slotMap)` replay (`checkEqSatCert_sound`) blocking `falsifier_dead_gamma_hoist_unsound` and preserving 1st-Futamura specialization. | Rewrites only intra-region pure/LUT value expressions; cannot slide commitment cuts (`↓⁺ ↔ ↑⁻`), fuse interactive sum-check stages (`Dsig.Spine.Stage`), collapse univariate skip rounds (`Dsig.Compiler.ArxSkipSound`), or track RBR error slack $\Delta\vec{\epsilon}$. |
| `Dsig.Coalgebra.SymbolicBisimUpTo` (`1,360`) & `PanZk.ZkLean.ProofCompiler` (`4,628`) | Coalgebraic simulation-up-to-cuts (`SymbolicSimCert`, `splitVault_refines_oldVault_with_cut`) across state-arity changes (`#[bal] → #[hot, cold]`); 4-pass kernel proof compiler (`elimScaffolding`, `quotientPropDag`, `SpineCert`, `ReflectionCutTable` `CertCut`) shrinking multi-branch derivations $\ge 10\times$–$42\times$. | `ProofCompiler` operates as an external post-hoc pass over raw CIC syntax because Lean's `Prop` collapses proof terms definitionally (`proofIrrel`), hiding the higher-cell optimization algebra from the core type theory. |

---

## 2. Dimensional & Invertibility Profile: Why $(\infty, 1)$ and UIP Truncation Fail, and Why Proof-Relevant $(\omega, \omega)$-Polygraphs Are Exact

Higher category theory classifies an $n$-dimensional structure as an **$(n, p)$-category** ($0 \le p \le n \le \omega$) when cells exist up to dimension $n$ and every $k$-cell for $k > p$ is weakly invertible (Ara, Burroni, Guiraud, Malbos, Métayer, & Mimram 2025; Street 1976/1987; Burroni 1993). Choosing the wrong pair $(n, p)$ either forbids irreversible computation and cost-dropping optimization or erases computational structure needed for superoptimization.

| Profile $(n, p)$ | Invertibility Regime | Consequence for Systems, Cryptography, & Superoptimization |
|---|---|---|
| **$1$-Category / Double Category $(1, 1)$** | Truncated at $k = 1$; rewrite equality is meta-level `=` | Cannot represent rewrite derivations, critical-pair diamonds, or proof transformations as first-class objects inspectable by `Judge`s or higher optimizers. |
| **HoTT / Cubical Type Theory $(\infty, 1)$** | $1$-cells directed; **all $k \ge 2$ cells invertible** with Kan `hcom`/`coe` fillers | **Incompatible with directed programs and rewrites:** (a) in monoidal delooping $\mathbf{B}\mathcal{C}$, $2$-cells are programs/protocols (many-to-one hashes `Keccak`, lossy projections, `uniq ⟶ ω` freezes, one-way public-coin reductions), which have no runtime inverse; (b) even after shifting dimensions to $(\infty, 2)$, invertible $3$-cells forbid strictly cost-dropping rewrites ($\Delta\mathsf{Cost} < 0$) and lax soundness reductions ($\Delta\vec{\epsilon} > 0$), while Kan fillers add $>10\text{k}$ LoC of kernel complexity. |
| **Coherent Equational Track $(4, 2)$** *(Ara et al. Ch. 12)* | $1$- and $2$-cells directed; **$3$- and $4$-cells invertible** | Models bidirectional equational presentations (`u = v`), forcing every rewrite $D_1 \Rrightarrow_3 D_2$ to admit a cost-increasing / error-negating formal inverse $D_2 \Rrightarrow_3 D_1$ and destroying termination orientation and non-regressive `MetaBushel` ratchets. |
| **UIP-Truncated Directed $(4, 3)$** | $1, 2, 3$-cells directed; $4$-cells invertible; **$k \ge 4$ collapsed by UIP** | Preserves directed $3$-cells, **but UIP cripplingly equates parallel $3$-cells ($\Theta_1 = \Theta_2 : D_1 \Rrightarrow_3 D_2$)**—destroying distinct witness transports, distinct state-migration lenses, symmetry automorphisms ($\Theta : D \Rrightarrow_3 D \neq \mathrm{id}$), and directed $4$-cell proof/certificate superoptimization! |
| **`AuroraPoly`: Proof-Relevant Directed $(\omega, \omega)$ + `SkewRig` Grade `0`** | **All $k \ge 1$ cells directed by default** (`CaTT` ps-contexts); structural coherences invertible only where boundary-full | **Exact fit:** uniform single-constructor globular syntax across all $k \in \mathbb{N}$ (`0` Kan-filler bloat), full proof-relevance at every dimension for witness/proof/homotopy superoptimization, and `0`-bit runtime erasure via `SkewRig` grade `zero`. |

### 2.1 Three Concrete Losses Under UIP / Truncation

Collapsing parallel $3$-cells $\Theta_1, \Theta_2 : D_{\text{start}} \Rrightarrow_3 D_{\text{end}}$ (or truncating above dimension $4$) discards three operational capabilities present across our codebase:

1. **Distinct Witness Transports, Knowledge Extractors, and State-Migration Lenses:**
   In the double category $\mathbb{P}\mathsf{res}$ ([Foundations 04 §1](../foundations/04-arrows-refinement-and-judges.md)), an exact or simulation $3$-cell $\Theta : D_1 \Rrightarrow_3 D_2$ induces an executable prover witness map $\mathsf{pushWit}(\Theta) : \mathsf{Wit}(D_1) \multimap_L \mathsf{Wit}(D_2)$, a ghost extractor $\mathsf{pullWit}(\Theta)$ in $G$, a live `SoonSlot` cut-point state migration $\mathsf{migrate}(\Theta) : \mathsf{State}(D_1) \multimap_L \mathsf{State}(D_2)$ ([Foundations 03 §5.3](../foundations/03-staging-nbe-and-supercompile.md)), and quantitative coeffect slack $(\Delta\vec{\epsilon}(\Theta), \Delta\|w\|_\infty(\Theta))$.
   - *Concrete distinguisher:* A sequential $T$-step ripple-carry refactoring $\Theta_{\text{seq}}$ and a parallel-prefix Brent–Kung / Kogge–Stone refactoring $\Theta_{\text{pfx}}$ connect the **exact same** boundary $2$-cells $D_{\text{spec}} \Rrightarrow_3 D_{\text{opt}}$, yet $\mathsf{pushWit}(\Theta_{\text{pfx}})$ runs in $O(\log T)$ SIMD depth on GPU witness generation whereas $\mathsf{pushWit}(\Theta_{\text{seq}})$ stalls in $O(T)$ serial depth. Likewise, two lattice-folding derivations $\Theta_{\text{naive}}, \Theta_{\text{bal}} : D_1 \Rrightarrow_3 D_2$ between identical `Ring71` statements can yield accumulated Euclidean norms $B(\Theta_{\text{naive}}) \ge q/2$ (wraparound failure!) versus $B(\Theta_{\text{bal}}) < q/2$. Under UIP, $\Theta_{\text{seq}}$ and $\Theta_{\text{pfx}}$ (or $\Theta_{\text{naive}}$ and $\Theta_{\text{bal}}$) cannot be distinguished or rewritten into one another.

2. **Non-Trivial Self-Cells ($3$-Cell Automorphisms $\Theta : D \Rrightarrow_3 D$ with $\Theta \neq \mathrm{id}_D$):**
   Under UIP at dimension $3$, the loop space $\mathrm{Hom}_3(D, D)$ collapses to $\{\mathrm{id}_D\}$, erasing **computational symmetries**:
   - *Cyclotomic Galois Automorphisms:* $\sigma_g \in \mathrm{Gal}(\mathsf{Ring71}/\mathbb{F}_{p_{61}}) \cong \mathbb{Z}_{70}$ and subring Frobenius/Galois generators $X \mapsto X^{5^j}$ are non-identity $3$-cell automorphisms $\Theta_g : D_{\text{ring}} \Rrightarrow_3 D_{\text{ring}}$ whose non-trivial action on witness polynomials powers the $8 \times 4$ `BsgsSubringEngine` `EpochPIR` (`50–101×` key-switch reduction) and $C_{127}^{(7)}$ Matrix-FHE rectangular BSGS untwist ([Protocols 02 §2](../protocols-and-roadmap/02-verifiable-confidential-ai-poa.md)).
   - *Spatial Stencil & Hardware Cell Symmetries:* Cyclic axis permutation $(x, y, z) \mapsto (y, z, x)$ on a 3D conservation law yields three distinct $3$-cell automorphisms $\{\mathrm{id}, \Theta_{\text{cyc}}, \Theta_{\text{cyc}}^2\} \subset \mathrm{Hom}_3(D_{\text{euler3d}}, D_{\text{euler3d}})$, allowing **one** verified systolic RTL cell to time-multiplex all three spatial axes without triplicating silicon area.
   - *Permutation Groups on SIMD Lanes & MoE Experts:* Lane/expert symmetry $3$-cells break $k!$ search degeneracy during supercompilation while emitting concrete wire-routing permutations in $\mathsf{pushWit}$.

3. **Directed $4$-Cells and $5$-Cells Superoptimizing Proofs, Certificates, and Proof-Compressors:**
   - **Directed $4$-cells ($\Xi : \Theta_{\text{slow}} \Rrightarrow_4 \Theta_{\text{fast}}$):**
     1. *Reflective Proof Compilation:* In `PanZk/ZkLean/ProofCompiler.lean`, rewriting a $178,190$-activation direct kernel typing/conversion derivation $\Theta_{\text{direct}}$ into a $4,227$-activation reflective `R_lrat_rup` / `CertCut` derivation $\Theta_{\text{refl}}$ of the **exact same** boundary judgment ($42\times$ fewer `SemVm` activations in ZK!) is a strictly cost-dropping **directed $4$-cell**.
     2. *E-Graph Geodesic Compression:* Equality saturation routinely extracts a $50,000$-step raw equivalence trace $\Theta_{\text{raw}} : D_1 \Rrightarrow_3 D_2$. Shortcutting intermediate detours and commuting disjoint steps into a $14$-step geodesic certificate $\Theta_{\text{geo}} : D_1 \Rrightarrow_3 D_2$—slashing on-chain `MetaBushel.ratchetOptimize` calldata and `Deriv.check` replay gas—is a **directed $4$-cell** $\Xi_{\text{geo}} : \Theta_{\text{raw}} \Rrightarrow_4 \Theta_{\text{geo}}$.
     3. *Squier Confluence Diamonds as Bidirectional $4$-Cell Pairs:* When two derivations $\Pi_1, \Pi_2 : D_0 \Rrightarrow_3^* D_*$ really *do* induce identical witness maps and identical cost/error deltas (e.g. Peiffer exchange of disjoint redexes, or `InteractionNet.lafontStep_diamond`), their equivalence is witnessed by an explicit **invertible pair of $4$-cells** ($\Xi : \Pi_1 \Rrightarrow_4 \Pi_2$, $\Xi^{-1} : \Pi_2 \Rrightarrow_4 \Pi_1$) used by Gear-1 MCTS to quotient redundant search branches without forcing *all* $4$-cells to be invertible.
   - **Directed $5$-cells ($\Omega : \Xi_{\text{slow}} \Rrightarrow_5 \Xi_{\text{fast}}$):**
     Rewriting a slow quadratic critical-pair completion strategy $\Xi_{\text{cp}}$ into an $O(k w^3)$ Schützenberger/Hankel `R_mbp_equiv` canonicalization shortcut $\Xi_{\text{hankel}}$ (or proving two $4$-cell proof-optimization passes commute to a normal form of `ZkAurora` certificates) is a **directed $5$-cell**!

### 2.2 Decoupling Run-Time Bit Erasure from Proof-Relevance via `SkewRig` Grade `0`

Lean 4's `Prop` conflates *zero-bit runtime representation* with *definitional proof-irrelevance* (`proofIrrel : ∀ (p q : P), DefEq p q`). `AuroraCore` separates them completely using `DisplayedSelf.FIP.SkewRig` ([Foundations 02 §2](../foundations/02-skewrig-fip-and-memory.md)):

- Every $k$-cell binding $c :^q (u \Rightarrow_A v)$ carries a `FIPGrade` $q \in \{\mathsf{zero}, \mathsf{uniq}, \mathsf{lin}, \omega\}$:
  1. **Contemplative / Erased Grade ($q = \mathsf{zero}$):** $c$ occupies **zero physical bits** in compiled $L$ code and provably cannot affect runtime control flow (`zero_ghost_noninterference`), **yet $c_1 \not\equiv c_2$ judgmentally in $M_s$**! Meta-stage superoptimizers ($M_{s+1}$ via `DeLaM` $\square(\Psi \vdash c : u \Rightarrow_A v)$) inspect $c$, apply directed $(k+1)$-cells $c \Rrightarrow_{k+1} c'$, extract quantitative coeffect bounds, and compile minimal `ZkAurora` certificates.
  2. **Computational / Linear / Shared Grades ($q \in \{\mathsf{uniq}, \mathsf{lin}, \omega\}$):** The same $3$-cell $\Theta :^q (D_1 \Rrightarrow_3 D_2)$ reifies directly into executable zero-GC $L$ machine code for $\mathsf{pushWit}(\Theta)$, live `SoonSlot` state migration $\mathsf{migrate}(\Theta)$, or serialized `.aur` ratchet certificates.

### 2.3 Finster–Mimram `CaTT` Uniform Globular Core (Smaller Than Ad-Hoc $(4, 3)$ Truncation)

Hardcoding separate AST types for $0$-, $1$-, $2$-, $3$-, and $4$-cells plus dimension-4 invertibility and dimension-5 UIP axioms bloats the kernel. Adopting Finster & Mimram's **`CaTT`** (*A Type-Theoretical Definition of Weak $\omega$-Categories*, LICS 2017; Benjamin, Finster, & Mimram 2021) gives all dimensions $k \in \mathbb{N}$ from **one** dependent globular arrow type and **four** pasting-scheme context rules (~120 LoC in `AuroraCore`):

1. **Globular Types at Arbitrary Dimension ($\dim(\star) = 0$, $\dim(u \Rightarrow_A v) = \dim(A) + 1$):**
   $$\frac{\Gamma \vdash}{\Gamma \vdash \star} \qquad \frac{\Gamma \vdash u : A \qquad \Gamma \vdash v : A}{\Gamma \vdash (u \Rightarrow_A v)}$$
2. **Canonical Pasting-Scheme Contexts ($\Gamma \vdash_{\mathrm{ps}}$ and $\Gamma \vdash_{\mathrm{ps}} x : A$):**
   $$\overline{x : \star \vdash_{\mathrm{ps}} x : \star} \qquad \frac{\Gamma \vdash_{\mathrm{ps}} x : A \quad (y, f \notin \mathrm{FV}(\Gamma))}{\Gamma,\, y : A,\, f : (x \Rightarrow_A y) \vdash_{\mathrm{ps}} f : (x \Rightarrow_A y)} \qquad \frac{\Gamma \vdash_{\mathrm{ps}} f : (x \Rightarrow_A y)}{\Gamma \vdash_{\mathrm{ps}} y : A} \qquad \frac{\Gamma \vdash_{\mathrm{ps}} x : \star}{\Gamma \vdash_{\mathrm{ps}}}$$
   By Finster–Mimram Theorem 38, $\Gamma \vdash_{\mathrm{ps}}$ has **at most one derivation** and classifies finite Batanin globular pasting schemes up to unique variable naming, with syntactic $i$-source and $i$-target faces $\partial_i^-(\Gamma), \partial_i^+(\Gamma)$ computed by a 6-line structural recursion.
3. **Directed Pasting Composition vs. Boundary-Full Structural Coherence (`0` Synthetic Inverses!):**
   - *Directed Composition ($\dim(A) = \dim(\Gamma) - 1$):*
     $$\frac{\Gamma \vdash_{\mathrm{ps}} \quad \partial^-(\Gamma) \vdash t : A \quad \partial^+(\Gamma) \vdash u : A \quad \Delta \vdash \sigma : \Gamma}{\Delta \vdash \mathsf{coh}_{\Gamma,\, t \Rightarrow_A u}[\sigma] \;:\; (t \Rightarrow_A u)[\sigma/\Gamma]} \quad \Big(\mathrm{FV}(t) = \mathrm{FV}(\partial^-(\Gamma)) \;\wedge\; \mathrm{FV}(u) = \mathrm{FV}(\partial^+(\Gamma))\Big)$$
     Enforcing $\mathrm{FV}(t) = \mathrm{FV}(\partial^-(\Gamma))$ and $\mathrm{FV}(u) = \mathrm{FV}(\partial^+(\Gamma))$ **blocks Brunerie's groupoid inverse derivation** ($x:\star, y:\star, f:x \Rightarrow_\star y \not\vdash \mathsf{coh} : y \Rightarrow_\star x$) at every dimension $k \ge 1$!
   - *Structural Coherence ($\dim(A) = \dim(\Gamma)$):*
     $$\frac{\Gamma \vdash_{\mathrm{ps}} \quad \Gamma \vdash (t \Rightarrow_A u) \quad \Delta \vdash \sigma : \Gamma}{\Delta \vdash \mathsf{coh}_{\Gamma,\, t \Rightarrow_A u}[\sigma] \;:\; (t \Rightarrow_A u)[\sigma/\Gamma]} \quad \Big(\mathrm{FV}(t) = \mathrm{FV}(\Gamma) \;\wedge\; \mathrm{FV}(u) = \mathrm{FV}(\Gamma)\Big)$$
     Generates associators, unitors, and Peiffer whiskering interchanges (which *are* invertible because both $t$ and $u$ cover $\mathrm{FV}(\Gamma)$), while domain generators $\Sigma_k$ added via polygraphic cellular extensions remain strictly directed and proof-relevant across all $k \in \mathbb{N}$.

---

## 3. Explicit Cellular Tower of `AuroraPoly` and Causal Coin-Wire Typing

Instantiating the $(\omega, \omega)$-polygraph $\mathcal{P}_{\mathsf{Aurora}} = (\Sigma_k)_{k \in \mathbb{N}}$ over `AuroraCore` gives every dimension a concrete systems and cryptographic meaning, while using **Monogamous Directed Acyclic Open Hypergraphs (`MDACospan`)** as the compressed strictified normal representation for dimensions $1$ and $2$ (absorbing planar wire-permutation and Peiffer exchange bureaucracy into $O(1)$ graph structure).

### 3.1 Dimension-by-Dimension Specification ($k = 0, 1, 2, 3, 4, 5, \dots$)

#### $0$-Cells ($\Sigma_0$ — Planar Regions: Mode $\times$ Algebraic Regime $\times$ Principal/Phase Domain)
A $0$-cell $W = (m, \mathcal{A}, \tau) \in \Sigma_0$ labels a 2D background region in a string diagram:
- **Mode-polarity** $m \in \{L^+, K^+, K^-, M_s, G\}$ ([Foundations 01 §2.1](../foundations/01-polarized-adjoint-core.md));
- **Algebraic regime** $\mathcal{A} \in \{\mathsf{Bin}_{64/192/320},\; \mathsf{Prime}_{61},\; \mathsf{Lat}_{71/49},\; \mathsf{Vole}_{128},\; \mathsf{Machine}\}$;
- **Epistemic & temporal trust domain** $\tau = (\pi, p) \in \mathsf{Principal} \times \mathsf{Phase}$, naming the witness-holding principal $\pi$ (e.g. local vat $\pi_A$, counterparty $\pi_B$, or public verifier $\pi_{\mathsf{Pub}}$) and commitment phase $p \in \mathbb{N}$.

Following Melliès (*Functorial Boxes in String Diagrams*, CSL 2006) and Licata–Shulman (*Adjoint Logic with a 2-Category of Modes*, LFCS 2016), $0$-cell region walls enforce mode and privacy isolation geometrically: no wire from $G$ exits into $L^+$ (`SplitRed` `0`-contagion), and no `Hid`-graded wire in principal $\pi_A$'s region enters $\pi_B$'s region except across a sealing commitment wall into $\pi_{\mathsf{Pub}}$.

#### $1$-Cells ($\Sigma_1^*$ — Bunched Data, Oracle-Table, Shift, and Causal Transcript/Coin Wires)
Aligning directly with `dwwn`'s bunched `(Φ ; Δ)` context split (persistent `pcmCore` fixed-point zone $\Phi$ vs. spatial non-duplicable `*`-bunch $\Delta$), endo-$1$-cells $X : W \to W$ partition into:
1. **Persistent Zone $\Phi$ (`FIPGrade ∈ {zero, omega}`):**
   - Erased index/proof wires (`zero`), public parameters and read-only `Shout` tables (`!roShoutPage`), and **already-drawn public challenge scalars** $\mathsf{Coin}_{\mathcal{S}}(C) :^\omega W \to W$ carrying their **causal transcript support cone** $\mathcal{S} \subseteq \mathsf{EventId}$ (the static set of commitment/message ports absorbed into the sponge prior to squeezing that coin!).
   - Equipped with explicit comonoid $2$-generators $\Delta_\omega : X \to X \otimes X$ and $\varepsilon_\omega : X \to I$.
2. **Spatial Monogamous Zone $\Delta$ (`FIPGrade ∈ {uniq, lin}`, `viewOp x x = none`):**
   - Unboxed mutable memory & `UmemView` slices (`uniq`), linear `InFlightLease(i, g)` IO tokens, single-use `PadSlot` / `VoleMask` wires (`lin`), committed phase-table handles $\mathsf{Tab}_p(n_p, \tau)$, unresolved `LinClaim` / `StageClaim` obligation wires, and **the linear Fiat–Shamir duplex transcript state wire** $\mathsf{Tr}_{\mathcal{S}} :^{\mathsf{uniq}} W \to W$!
   - **Zero implicit Frobenius or Cartesian structure in $\Delta$:** Every wire in $\Delta$ has **at most one producer port and at most one consumer port** (strict monogamy, giving deterministic $O(|H|)$ context splitting without $4^n$ QTT split search). Coercions between $\Delta$ and $\Phi$ are explicit $2$-generators (`freeze : uniq ⟶ ω`, `borrow : uniq ⟶ uniq_frozen ⊗ lin`, `derelict : ω ⟶ lin`).
3. **Inter-Region Boundary $1$-Cells ($S : W_1 \to W_2$):**
   - `System D` sharing/polarity shifts ($\downarrow^+$, $\uparrow^-$, $\downarrow_{\mathsf{need}}$, $\uparrow_{\mathsf{coneed}}$), meta/ghost lifts ($\uparrow^{M_0}_K$, $\uparrow^G_{M_0}$), cross-ring homomorphisms ($\Phi_\varphi : \mathsf{Bin}_{320} \to \mathsf{Prime}_q$ for `MappedSumcheck`), and inter-principal commitment membranes ($\mathsf{Seal}_{\pi_A \to \pi_{\mathsf{Pub}}}$).

#### $2$-Cells ($\Sigma_2^*$ — Convex Monogamous Directed Acyclic Open Hypergraphs with `MBP` Families)
By Bonchi, Gadducci, Kissinger, Sobociński, & Zanasi (*String Diagram Rewrite Theory II*, MSCS 2022, Theorem 25 & Proposition 27), morphisms of a multi-colored symmetric monoidal theory without Frobenius cups/caps correspond bijectively to isomorphism classes of **discrete cospans of typed hypergraphs**
$$I \xrightarrow{\;\iota\;} H \xleftarrow{\;\omega\;} O$$
satisfying two linear-time decidable invariants (`checkMDACospan`):
1. **Monogamy (`isMonogamous`):** Every vertex (wire) $w \in H_\star$ has in-degree $1$ if $w \in H_\star \setminus \iota(I)$ (and $0$ if $w \in \iota(I)$, with $\iota$ injective), and out-degree $1$ if $w \in H_\star \setminus \omega(O)$ (and $0$ if $w \in \omega(O)$, with $\omega$ injective). Multi-reader DAG sharing uses explicit $\downarrow_{\mathsf{need}}$ (`let_share`) or $\Delta_\omega$ hyperedges (`1` source, $k$ targets)—fixing `Dsig.Hypergraph.Adjoint`'s `wf_alone_allows_duplicate_targets` hazard by construction!
2. **Acyclicity (`isAcyclic`):** The directed bipartite incidence graph of vertices and hyperedges in $H$ contains **zero directed cycles** (topological rank $\mathrm{rk} : H_{\text{edges}} \to \mathbb{N}$ strictly increases along every wire).

Generating $2$-cells $\Sigma_2$ comprise:
- *Algebraic & `Aff_M` gates* ($0$-cost $M_\tau$ ops, nonlinear `mul`/`and`/`carry`, `MBP`-indexed uniform family boxes $\mathsf{Fam}_{i < N, \sigma}(B)$);
- *Advice & Commitment boxes:*
  $$\mathsf{Commit}_{p, \text{id}} \;:\; \mathsf{Val}_\tau^- \otimes \mathsf{Tr}_{\mathcal{S}} \;\longrightarrow\; \mathsf{Tab}_p \otimes \mathsf{Val}_\tau^+ \otimes \mathsf{Tr}_{\mathcal{S} \cup \{\text{id}\}}$$
- *Transcript Absorb & Coin-Draw boxes:*
  $$\mathsf{Absorb}_{\text{id}} \;:\; \mathsf{Msg}_\tau \otimes \mathsf{Tr}_{\mathcal{S}} \;\longrightarrow\; \mathsf{Tr}_{\mathcal{S} \cup \{\text{id}\}}, \qquad \mathsf{Draw}_C \;:\; \mathsf{Tr}_{\mathcal{S}} \;\longrightarrow\; \mathsf{Tr}_{\mathcal{S}} \otimes \mathsf{Coin}_{\mathcal{S}}(C)$$
- *Graded Protocol Reduction boxes* ($\mathsf{SumCheck}_{N, d}$, $\mathsf{FlockSkip}_{7, S}$, $\mathsf{Link}_\Phi^{(r)}$ for $r \in \{1..5\}$, $\mathsf{MappedLift}_\varphi$, $\mathsf{JointOpen}$), where any reduction box combining prover-sent shares $\{\text{id}_1, \dots, \text{id}_m\}$ with separation challenge $c : \mathsf{Coin}_{\mathcal{S}}(C)$ types its coin input port with the static guard $\{\text{id}_1, \dots, \text{id}_m\} \subseteq \mathcal{S}$!

---

### 3.2 How Causal Coin-Wire Typing Rejects Adaptive Transcript Bugs as DAG Cycles

Consider two real transcript-ordering vulnerabilities mechanized as falsifiers in `dregg-winter-workshop`:
1. **`Dsig.Piop.PointerLinkSound.rust_order_attack` (pre-2026-12-09 `PointerLinkCo::bind` bug):**
   `PointerLink` checks $\sum_j \mathsf{access}(j)\,M(j) = \mathsf{rv}$ and row separation $\mathsf{access}_k + \lambda_2\,\mathsf{rv}_k + \lambda\,\mathsf{oh}_k = A_k(r) + \lambda_2\,R_k + \lambda\,\mathsf{oh}_k$. Before 2026-12-09, `bind` squeezed $(\lambda, \lambda_2)$ **before** absorbing the prover's share message $m_{\text{sh}} = (\mathsf{access}', \mathsf{rv}')$. For any false lookup ($R \neq L$) with $S = \sum_j M(j)$ and $1 + \lambda_2 S \neq 0$, a malicious prover computed
   $$\mathsf{rv}' = \frac{L + \lambda_2 R S}{1 + \lambda_2 S}, \qquad \Delta = \lambda_2(R - \mathsf{rv}'), \qquad \mathsf{access}'(j) = \mathsf{access}(j) + \Delta,$$
   passing both the index sum-check and the row check with probability $1$ (and unconditionally when $S = 0$ over $\mathrm{GF}(2)$, `rust_order_attack_sum_zero`).
2. **`Dsig.Category.BlindedPortZk.falsifier_postChallenge_anchor_allows_splicing`:**
   Squeezing round-0 sum-check coins before absorbing `C_port` allowed adaptive port splicing across legs.

In `AuroraPoly`, **both** protocol-author mis-wirings and adaptive prover exploits become ill-typed $2$-cells:

```
  (A) Protocol author draws (λ, λ2) too early:         (B) Adaptive prover feeds λ2 into shares:

   Tr_S0 ──► [ Draw_{λ,λ2} ] ──► Coin_{S0}               ┌────────────────── λ2 ──────────────────┐
                   │                 │                   ▼                                        │
                 Tr_S0               │            [ ProverShares ] ──(m_sh)──► [ Absorb_{id_sh} ] │
                   ▼                 ▼                                                 │          │
   m_sh ──► [ Absorb_{id_sh} ]  [ RowSep_{id_sh} ]                               Tr_{S0 ∪ {id_sh}}│
                                     ▲                                                 ▼          │
                      TYPE ERROR: id_sh ∉ S0!                                    [ Draw_{λ,λ2} ] ─┘
                                                                        TOPOLOGICAL CYCLE: isAcyclic = false!
```

**Theorem (`causal_coin_acyclic_soundness`):** Let $D : I \to O$ be a well-typed $2$-cell (`checkMDACospan D = true`).
1. *Uniqueness of the Transcript Spine:* Because $\mathsf{Tr}_{\mathcal{S}}$ lives in spatial zone $\Delta$ (`FIPGrade = uniq`, no `dup`, no `drop`, no Frobenius cap/cup), the $\mathsf{Tr}$-edges in $H$ form a **single directed chain** $e_1 \prec e_2 \prec \dots \prec e_T$ inducing a monotonic chain of support cones $\mathcal{S}_0 \subseteq \mathcal{S}_1 \subseteq \dots \subseteq \mathcal{S}_T$.
2. *No Premature Coin Draw:* Any reduction box $\mathsf{RowSep}_{\text{id}_{\text{sh}}}$ demanding $\text{id}_{\text{sh}} \in \mathcal{S}$ forces $\mathsf{Absorb}_{\text{id}_{\text{sh}}}$ to precede $\mathsf{Draw}_{\lambda, \lambda_2}$ along the unique $\mathsf{Tr}$-spine.
3. *No Adaptive Lookahead:* Any prover sub-diagram feeding an output wire of $\mathsf{Draw}_{\lambda, \lambda_2}$ back into the input cone of $\mathsf{Absorb}_{\text{id}_{\text{sh}}}$ closes a directed cycle $P_{\text{sh}} \to \mathsf{Absorb}_{\text{id}_{\text{sh}}} \to^+ \mathsf{Draw}_{\lambda, \lambda_2} \to^+ P_{\text{sh}}$, refuted in $O(|H|)$ time by `isAcyclic`. $\square$

---

## 4. Unified $3$-Cells: Convex DPOI Rewriting & Guiraud's Current-and-Heat Potential

A $3$-cell $\Theta : D_1 \Rrightarrow_{(\Delta\mathsf{Cost}, \Delta\vec{\epsilon})} D_2$ rewrites a source $2$-cell $D_1$ into a target $2$-cell $D_2$ sharing identical boundary $1$-cells ($I \to O$).

### 4.1 Why $3$-Cells Must Use Convex DPOI Matches (`checkConvexDpoi`)

Standard Double-Pushout graph rewriting (`Dsig.Rewrite.DpoAndCanonRelay`) is unsound on causal circuits without Frobenius structure (Bonchi et al. Part II §4): if a rule $L \xleftarrow{\ell} J \xrightarrow{r} R$ has two disconnected components in $L$ (say input $i_1 \to o_1$ and input $i_2 \to o_2$) that $R$ cross-connects ($i_2 \to o_1$), and the match $m : L \to G$ embeds $L$ into an acyclic graph $G$ containing an external directed path $m(o_1) \leadsto m(i_2)$, the pushout creates a **directed causal cycle** $m(o_1) \leadsto m(i_2) \to m(o_1)$!

Every $3$-cell application in `AuroraPoly` therefore enforces **Convex DPOI** (`checkConvexDpoi`):
1. **Boundary Complement:** Gluing interface $J$ preserves exact source/target monogamy (`in-degree` and `out-degree` invariant across $L$ and $R$).
2. **Match Convexity:** For every directed path $u \leadsto v$ in host hypergraph $G$ with endpoints $u, v \in m(L)$, every intermediate hyperedge and wire on $u \leadsto v$ also lies in $m(L)$ (equivalently, no directed path exits $m(L)$ at an output of $L$ and re-enters at an input of $L$). By Bonchi et al. Part II Theorem 35, Convex DPOI is **sound and complete** for rewriting modulo symmetric monoidal structure and strictly preserves `MDACospan` acyclicity and monogamy.
3. **Linear Transcript Conservation:** Because $\mathsf{Tr}_{\mathcal{S}}$ is `uniq`-graded, no pure algebraic or sharing-shift $3$-cell can erase, duplicate, or permute `Absorb`/`Draw` boxes (`Δε = 0` rules preserve the Fiat–Shamir transcript bit-for-bit!). Only explicit lax protocol $3$-cells ($\Delta\vec{\epsilon} \ge 0$) transform the $\mathsf{Tr}$-spine while updating `Recv` and accounting for RBR soundness slack.

### 4.2 Guiraud's Bi-Contextual Current-and-Heat Functor $\mathcal{O}(X, Y, M)$

In string diagrams with multi-output boxes, shared DAG nodes ($\downarrow_{\mathsf{need}}$), and commitment cuts ($\downarrow^+$), context-free node counting fails: whether sliding a `Commit` box across a gate saves or burns cost depends simultaneously on **upstream algebraic degree/norm** and **downstream fan-out/sum-check sensitivity**.

`AuroraPoly` directly instantiates **Guiraud's 3-Polygraph Current-and-Heat Category** $\mathcal{O}(X, Y, M)$ (Guiraud, *Termination orders for 3-dimensional rewriting*, JPAA / `math/0612083` Theorem 5.2):
- **Forward Current Poset $X$:** Per-wire forward coeffect vector $x = (\mathrm{deg}, B_{\text{norm}}, \nu_{\text{fhe}}, \mathrm{vis}) \in \mathbb{N}^+ \times \mathbb{N} \times \mathbb{N}_\infty \times \{\mathsf{Pub}, \mathsf{Hid}\}$.
- **Backward Current Poset $Y$:** Per-wire backward demand vector $y = (\mathrm{uses}, w_{\text{sc}}) \in \mathbb{N} \times \mathbb{N}$ (live consumer fan-out multiplicity and downstream sum-check round weight; $y = (0, 0)$ marks a dead wire).
- **Heat Monoid $M$:** Well-founded ordered commutative monoid `(CostVector × TermRank, +, >_M)` tracking `committedBits`, `hbmBytesStreamed`, `fieldMuls`, `proofBytes`, `evmGas`/`sbpfCu`, and tie-breaking multiset rank $[\mathbb{N}^*]$.

Every $2$-generator $\phi : m \to n$ defines three monotone maps—forward current transmission $\phi_* : X^m \to X^n$, backward demand transmission $\phi^* : Y^n \to Y^m$, and internal heat dissipation $[\phi] : X^m \times Y^n \to M$—extending uniquely to any composite $2$-cell via Guiraud's functorial laws:
$$(g \circ_1 f)_* = g_* \circ f_*, \qquad (g \circ_1 f)^* = f^* \circ g^*, \qquad [g \circ_1 f](\vec{x}, \vec{y}) = [f]\big(\vec{x},\; g^*(\vec{y})\big) + [g]\big(f_*(\vec{x}),\; \vec{y}\big),$$
$$[f_1 \otimes f_2]\big((\vec{x}_1, \vec{x}_2), (\vec{y}_1, \vec{y}_2)\big) = [f_1](\vec{x}_1, \vec{y}_1) + [f_2](\vec{x}_2, \vec{y}_2).$$

Look at the immediate operational payoff for local rewriting inside a million-node circuit $h \circ_1 D_1 \circ_1 k$:
$$[h \circ_1 D_1 \circ_1 k](\vec{w}, \vec{z}) \;=\; [k]\big(\vec{w},\; D_1^*(h^*(\vec{z}))\big) \;+\; [D_1]\big(k_*(\vec{w}),\; h^*(\vec{z})\big) \;+\; [h]\big((D_1)_*(k_*(\vec{w})),\; \vec{z}\big).$$
Caching $(f_*, f^*, [f])$ on regional sub-diagrams lets Gear-1 search compute the **exact global `CostVector` delta** of a local $3$-cell rewrite $D_1 \Rrightarrow_3 D_2$ in **$O(1)$ boundary evaluations** at $(\vec{x}_{\text{in}}, \vec{y}_{\text{out}}) = (k_*(\vec{w}), h^*(\vec{z}))$, and guarantees global termination whenever $(D_1)_* \ge (D_2)_*$, $(D_1)^* \ge (D_2)^*$, and $[D_1](\vec{x}, \vec{y}) >_M [D_2](\vec{x}, \vec{y})$!

### 4.3 The Four Unified $3$-Cell Families

1. **Family I — Algebraic Gate, `Aff_M`, `MBP`-Index, & Slotted E-Graph $3$-Cells ($\Delta\vec{\epsilon} = 0$, Exact Witness Iso):**
   - *Separation from Kernel `ParRed` Conversion:* In `AuroraCore`, definitional `ParRed` reduces `Word64` primitives on ground literals only—because open cancelling reductions such as `x & 0 → 0` or `x ⊕ x → 0` silently drop variables (violating `lin`/`uniq` subject reduction in spatial zone $\Delta$ and breaking Takahashi's `ParRed` triangle). Placing open ring/boolean laws in `AuroraPoly` as explicit $3$-cells solves both: `x ⊕ x ⇛ 0` and `x & 0 ⇛ 0` typecheck only on $\Phi$-zone wires (inserting explicit `drop_ω` resource $2$-cells as in Lafont–Guiraud's convergent $\mathbb{Z}/2\mathbb{Z}$-vector-space $3$-polygraph `L(Z2)`), preserving strict monogamy on $\Delta$ alongside `SlabMask` shift-mask fusion and sparse polynomial ring identities (`SlottedEgraph`).
   - *`MBP` Index-Automaton Reduction:* Composes adjacent `MBP` port maps ($\sigma_2 \circ \sigma_1$ of width $w_1 w_2$) and applies **Schützenberger / Hankel rank minimization** (`w ⇛ w_min ≤ w` in $O(k w^3)$ ops, reducing receiver MLE cost from $k w^2$ to $k w_{\min}^2$!).
   - *Guarded `γ`-Mux & Slotted Family Rewrites:* Rewrites parameterized `Fam_{i < N, σ}(B)` bodies across slot renamings `SlotMap` while enforcing `slottedLutSafe` (forbidding hoisting partial `lutQuery` boxes out of untaken `γ` arms).

2. **Family II — `System D` Commit-Cut Sliding $3$-Cells ($\downarrow^+ \leftrightarrow \uparrow^-$, $\Delta\vec{\epsilon} = 0$, Degree-vs-Bits Tradeoff):**
   Let $g : \tau_1 \otimes \dots \otimes \tau_r \to \tau_0$ be a pure total gate on a $\downarrow_{\mathsf{need}}$ shared node with incoming forward degrees $\vec{d} = (d_1, \dots, d_r)$ and outgoing consumer demand $y = (\mathrm{uses}, w_{\text{sc}})$:
   - *Commit-Box Semantics:* $\mathsf{Commit}_p$ has $(\mathsf{Commit}_p)_*(d) = 1$ (**resets degree to $1$!**), $(\mathsf{Commit}_p)^*(y) = (1, c_{\text{row}})$, and internal heat $[\mathsf{Commit}_p](d, y) = \mathsf{bits}(\tau_0)\cdot \rho_{\text{code}}^{-1} \cdot e_{\text{commit}} + c_{\text{gate}}(d)$.
   - *Virtualization $3$-Cell ($\Theta_{\mathsf{virt}} : \mathsf{Commit}_p \circ g \Rrightarrow_3 g_{\text{virt}}$):* Deletes the committed cell (`-bits(τ_0) · ρ⁻¹` committed bits!), changing outgoing degree from $1$ to $g_*(\vec{d})$:
     - When $g \in M_\tau$ is **affine** (`xor`, `not`, `rotr`, `sll`, field `add`/public `scale`), $g_*(\vec{d}) = \max_j d_j$ ($= 1$ on committed inputs!), so downstream sum-check degree **does not grow** while committed bits strictly drop (`ΔCost < 0` in *every* context—recovering `SlabLinElim` and `Aff_M` symbolic lowering automatically!).
     - When $g$ is **multiplicative** (`mul`, `and`), $g_*(\vec{d}) = \sum_j d_j$: $\Theta_{\mathsf{virt}}$ fires when downstream sum-check heat increase $[h](d_1 + d_2) - [h](1)$ is strictly smaller than $[\mathsf{Commit}_p]$ (producing Binius/GKR virtual polynomials).
   - *Materialization $3$-Cell ($\Theta_{\mathsf{mat}} : g_{\text{virt}} \Rrightarrow_3 \mathsf{Commit}_p \circ g$):* Fires in the opposite regime when high fan-out $\mathrm{uses} \gg 1$ or degree ceiling $d_1 + d_2 > d_{\max}$ makes downstream sum-check cost exceed `1` committed cell (e.g. inserting `↓⁺` activation checkpoints every $B$ layers in Gear-2 `zkML`). Because both $\Theta_{\mathsf{virt}}$ and $\Theta_{\mathsf{mat}}$ require strict decrease $[D_{\text{src}}](\vec{x}_{\text{in}}, \vec{y}_{\text{out}}) >_M [D_{\text{tgt}}](\vec{x}_{\text{in}}, \vec{y}_{\text{out}})$ at the site's boundary currents, they can **never** cycle!

3. **Family III — Horizontal `Stage` Fusion & $7$-Round `Flock` Univariate Skip Collapse (Lax $\Delta\vec{\epsilon} \ge 0$, $\Delta\mathsf{Cost} \ll 0$):**
   - *Horizontal Lockstep `Stage` Fusion ($\Theta_{\mathsf{stage}}$, `Dsig.Spine.Stage`):*
     $$\bigotimes_{m=0}^{K-1} \mathsf{SumCheck}_{v_m, D_m}(F_m) \;\Rrightarrow_3\; \mathsf{Draw}_\alpha \;\circ_1\; \mathsf{SumCheck}_{N,\, 1 + \max_m D_m}\!\left(\sum_{m=0}^{K-1} \alpha^m \, \mathrm{sel}_{v_m}(x)\, \mathrm{lift}_{v_m}(F_m)(x)\right)$$
     where $N = \max_m v_m$ and $\mathrm{sel}_{v_m}(x) = \prod_{q=v_m}^{N-1}(1 - x_q)$ is the characteristic-2 width-1 zero-suffix `MBP` selector (`cubeSum_batch`, `evalMle_batch`).
     - *Cost & Slack:* Collapses $\sum_{m=0}^{K-1} v_m$ sequential rounds and $K$ separate HBM passes into **$1 + N$ rounds and $1$ fused pass** landing at one shared evaluation point prefix `rs[..v_m]`, paying $\Delta\mathrm{badCard}_{\text{batch}} = K - 1$ plus $+1$ degree on variables $q \ge v_m$.
   - *$7$-Round `Flock` AES-Subspace Univariate Skip ($\Theta_{\mathsf{flock}}$, `Dsig.Compiler.ArxSkipSound`):*
     $$\mathsf{SumCheck}_{7 + V,\, 3}\big(\mathrm{eq}(\tau, \cdot)(A \cdot B + C)\big) \;\Rrightarrow_3\; \mathsf{Pin}_d \;\circ_1\; \mathsf{Draw}_\alpha \;\circ_1\; \mathsf{Skip}_{\Lambda_{128}} \;\circ_1\; \mathsf{SumCheck}_{V,\, 3}(\text{rowTerms})$$
     embedding the 7-bit intra-pair index $j < 128$ into the $\mathbb{F}_2$-linear subspace $S = \{s_0, \dots, s_{127}\} \subset \mathrm{GF}(2^8)_{\text{AES}} \subset \mathrm{GF}(2^{64}) \subset E$ with coset $\Lambda = \{s_{128}, \dots, s_{255}\}$ and $d \in \{7, 8\}$ pinned $\mathbb{F}_2$-independent $\tau$-coordinates.
     - *Cost & Slack:* Collapses $7$ bit-level extension-field sum-check rounds into L1-cache `GF(2)` byte-XOR accumulation + **one $128$-element univariate message $Q|_\Lambda$** (`skipRed`: $255$ flips vs. $21$ multilinear flips, $\Delta\epsilon = +234/|E| \le 2^{-184}$ on $\mathrm{GF}(2^{192})$).

4. **Family IV — Coalgebraic State-Upgrade & Link-Lowering $3$-Cells (`MetaBushel.ratchetOptimize`):**
   - Lowering an abstract open-relation bag equation $\Phi(P_{\text{out}}, Q_{\text{in}})$ to any of the five link rules (`Identity` $0$ bits / $0$ rounds, `LinearWiring` $0$ bits / `LinearBatch` term, `Adjacent` width-2 carry `MBP`, `PointerLink` mirror one-hot $+2/|E|$, or `Twist` / `GigacircuitSparseRam` rational boundary cancellation) is a single $3$-cell step.
   - Stateful contract upgrades wrap a `SymbolicSimCert` (`Dsig.Coalgebra.SymbolicBisimUpTo`) inside a $3$-cell $\Theta_{\text{upg}} : D_{\text{old}} \Rrightarrow_3 D_{\text{new}}$ admitted on-chain by `MetaBushel.ratchetOptimize` iff `Deriv.check` verifies floor simulation, RBR error ceiling $\sum \Delta\vec{\epsilon} \le \vec{\epsilon}_{\max}$, and strict Pareto cost drop $\Delta\mathsf{Cost} < 0$.

### 4.4 Avoiding Infinite Yang–Baxter Critical Branchings (`MDACospan` + Bonchi Part III)

In purely globular $3$-polygraphs where wire-crossings $\tau_{A,B}$ are explicit $2$-generators rewritten by Yang–Baxter $3$-cells, finite convergent systems can generate **infinitely many critical branchings** across arbitrary-width braids (Ara et al. 2025 §10.4). By representing $2$-cells as `MDACospan` open hypergraphs and $3$-cells as Convex DPOI rules, symmetric monoidal wire permutations are absorbed into graph isomorphism: Peiffer exchange $4$-cells reduce to `rfl`, and by Bonchi et al. (*String Diagram Rewrite Theory III: Confluence with and without Frobenius*, MSCS 2022, §5.5), local confluence of terminating finite Convex DPOI systems is **decidable via finitely many critical pairs and formal path extensions**!

---

## 5. Formal Diagram Dualization: Synthesizing Backward Coterm Optics and Verifier Receivers

Taking the formal dual of a $2$-cell diagram in `AuroraPoly` performs **two** major syntheses that previously required thousands of lines of manual twin code (`ArxCo` + `Dsig.Hypergraph.Optic` on one hand, and `*C` + `TransparentVm` + `Sheetpan` + `EvmDsl` verifiers on the other). Making this rigorous requires stating **precisely which sub-polygraphs admit which duals**.

### 5.1 Criterion 1: Strict Contravariant Dagger on $\Sigma_2^{\text{aff}}$ (`0`-Commitment Coterm Transpose)

Let $\Sigma_2^{\text{aff}} \subset \Sigma_2^*$ be the **linear/affine biproduct sub-polygraph** whose $2$-cells consist of $0$-cost $M_\tau$-linear operators (`xor`, bit-shifts/rotations/masks $\mathbb{F}_2[\mathsf{rsm}]$, matrix-vector products `MatVec_W`, scalar `scale`, Walsh–Hadamard `hadamard k`), `MBP`-indexed wire scatter/gather maps $\sigma$, and explicit `let_share` fan-out / zero nodes ($\Delta, \varepsilon$).

**Theorem (`aff_dagger_exact_coterm`):** $\Sigma_2^{\text{aff}}$ carries a strict involutive contravariant functor $(-)^{\dagger} : (\Sigma_2^{\text{aff}})^{\mathrm{op}} \to \Sigma_2^{\text{aff}}$ flipping positive primal wires $X^+ \in L^+$ into negative evaluation-demand coterm wires $X^- = \mathrm{Hom}(X^+, E) \in K^-$:

| Primal Producer $2$-Cell $D : X^+ \to Y^+$ | Dual Coterm Consumer $D^\dagger : Y^- \to X^-$ | Exact Pairing Identity |
|---|---|---|
| Sequential $g \circ_1 f$ / Parallel $f \otimes g$ | $f^\dagger \circ_1 g^\dagger$ / $f^\dagger \otimes g^\dagger$ | $\langle q, (g \circ f)(x) \rangle = \langle f^\dagger(g^\dagger(q)), x \rangle$ |
| Shared wire fan-out $\Delta_X : X^+ \to X^+ \otimes X^+$ (`↓_need`) | Cotangent addition $+_{X^-} : X^- \otimes X^- \to X^-$ (`addAt`) | $\langle (q_1, q_2), (x, x) \rangle = \langle q_1 + q_2, x \rangle$ |
| Unused wire drop $\varepsilon_X : X^+ \to I$ | Zero cotangent $0_{X^-} : I \to X^-$ | $\langle (), () \rangle = \langle 0, x \rangle$ |
| Linear map `MatVec_W` / Walsh–Hadamard $H_{2^k}$ | `MatVec_{W^T}` / $H_{2^k}$ (`hadamard_selfAdjoint`) | $\langle q, W x \rangle = \langle W^\top q, x \rangle$ |
| In-word bit routing $L \in \mathbb{F}_2^{64 \times 64}$ (`shl k`, `rotr k`, `andc m`) | Bit-matrix transpose $L^\top$ (`shr k`, `rotl k`, `andc m`) | $\langle q, L x \rangle_2 = \langle L^\top q, x \rangle_2$ |
| Width-$w$ `MBP` layout map $\sigma = (u^\top, \{M_t^{(\alpha,\beta)}\}, v)$ | Width-$w$ transposed `MBP` $\sigma^\dagger = (u^\top, \{M_t^{(\beta,\alpha)}\}, v)$ (swapping $(\alpha, \beta)$!) | $\langle q, \widetilde{\sigma}(x) \rangle = \langle \widetilde{\sigma^\dagger}(q), x \rangle$ in $O(k w^2)$ muls! |

**Exact Characterization (When Pure Dagger Succeeds):** A $2$-cell $D$ synthesizes a **zero-commitment, zero-forward-tape backward coterm evaluator** $D^\dagger$ **if and only if** $D \in \Sigma_2^{\text{aff}}$ (zero data-dependent nonlinear products `mul`/`and`, zero non-differentiable `Lookup` edges, and zero transcript mutations). This single rule generates both `ArxCo`'s post-skip backward $\mathbb{F}_2[\mathsf{rsm}]$ weight sweep and Gear-2 `zkML`'s `0`-commitment linear + `Bonsai` Hadamard pullback!

### 5.2 Criterion 2: Tambara / Coend Optic Lift on Nonlinear & Lookup $2$-Cells ($\mathcal{O}\mathsf{ptic}(\Sigma_2)$)

When $D$ contains **nonlinear gates** (`mul(u, v)`, `and(a, b)`, `QTerm.bil`) or **non-polynomial `Lookup` ports**, a standalone reverse map $Y^- \to X^-$ **does not exist** because $\partial(u \cdot v) = v\,du + u\,dv$ depends on primal forward values $(u, v)$ while `Lookup` has zero differential tangent (`Adjoint.lean`: `tanEdge = 0`).

Embedding $\Sigma_2^*$ into Boisseau–Riley's **Tambara / Coend Optic Bicategory** (Riley 2018; Boisseau 2020; `Dsig.Hypergraph.Optic`):
$$\mathcal{O}\mathsf{ptic}(X, Y) \;:=\; \int^{M} \Sigma_2^*\big(X^+,\; M \otimes Y^+\big) \;\times\; \Sigma_2^*\big(M \otimes Y^-,\; X^-\big)$$
factors **every** $2$-cell $D$ functorially into `(fwd_D, bwd_D)` with **minimal residual tape $M$**:
1. *On $\Sigma_2^{\text{aff}}$ sub-diagrams:* Residual $M = I$ (`0` tape words, `0` commitments; `bwd_D = D^\dagger`).
2. *On bilinear/Hadamard product layers $z = u \odot v$:* Residual $M = (u, v)$ (stored or recomputed from the nearest `System D` `↓⁺` activation checkpoint cut!); `bwd_D` pauses the linear coterm sweep for **one degree-3 sum-check** reducing $\langle g^\top, u \odot v \rangle = c$ at challenge $r$ to point evaluation demands $g_u^\top = g^\top(r) \cdot \mathrm{eq}_r$ and $g_v^\top = g^\top(r) \cdot \mathrm{eq}_r$ on $u$ and $v$.
3. *On `Lookup` / non-algebraic ports:* `bwd_D` severs the continuous cotangent wire (`0` tangent propagation) and emits a boundary **`PointerLink` / `D1b` fraction-tree port demand** on the lookup index/value pair—eliminating `Dsig.Hypergraph.Ir`'s `HgError::Unsupported` surgery cleanly!

### 5.3 Criterion 3: Chu / Session-Type Protocol Dualization ($P_d \mapsto$ Verifier Receiver $R_d$)

**When and how does dualizing a prover $2$-cell synthesize the executable verifier receiver $R_d$?**
A raw witness-generating $L$ program contains prover-private advice generators (`compute_div_quotient`, witness hints) that the verifier never runs. Once the $L$ program is interpreted symbolically into a **Protocol Derivation $2$-Cell** $d \in \Sigma_2^{\text{prot}}$ ($d : \mathcal{P} \Rightarrow_{\vec{\epsilon}} \mathbf{1}$), every box in $d$ is a polarized session interaction across the transcript channel $\mathsf{Tr}_{\mathcal{S}}$. Applying **Chu / Polarized Session Dualization** $\mathcal{D}_{\text{recv}} : \Sigma_2^{\text{prot}} \to \Sigma_2^L$ flips prover actions ($K^+$) into deterministic receiver actions ($K^- \to L$):

| Prover Protocol $2$-Cell ($K^+$, $O(2^N)$ work) | Dualized Receiver $2$-Cell $R_d$ ($K^- \to L$, $O(\text{polylog } 2^N)$ work) |
|---|---|
| $\mathsf{Commit}_p(T_p, \mathsf{Tr}_{\mathcal{S}}) \to \mathsf{Tr}_{\mathcal{S} \cup \{p\}}$ | $\mathsf{ReadRoot}_p(\text{stream}, \mathsf{Tr}_{\mathcal{S}}) \to (\text{root}_p, \mathsf{Tr}_{\mathcal{S} \cup \{p\}})$ |
| $\mathsf{SendPoly}_d(P(X), \mathsf{Tr}_{\mathcal{S}})$ (streams $2^N$ table to compute round poly) | $\mathsf{RecvPoly}_d(\text{stream}, \mathsf{Tr}_{\mathcal{S}})$ (reads $d+1$ field elements, checks $P(0)+P(1) = c$, absorbs $P$) |
| $\mathsf{WaitCoin}_C(\mathsf{Tr}_{\mathcal{S}})$ (receives challenge $r_i$) | $\mathsf{DrawCoin}_C(\mathsf{Tr}_{\mathcal{S}})$ (squeezes $r_i$ from duplex sponge) |
| Primal `Stage` / `MBP` table fold $\sum_{x \in \{0,1\}^N} F(T(\sigma(x)))$ | Transposed `MBP` point-claim evaluator $F(\text{finals}) \stackrel{?}{=} c_{\text{last}}$ + $\langle T_p, \sigma^\dagger(\mathrm{eq}_{rs}) \rangle$ in $\le N w^2$ muls! |
| Terminal `JointOpen` prover fiber reveal | Merkle canopy/path check + staggered LCH fold consistency check |

**Hiding Receiver Synthesis by Coeffect Handler Instantiation:** Because $R_d$ is emitted as a polymorphic $L$-term over ring/transcript interface `(add, scale, mul, recv, draw, assertZero)`, instantiating $R_d$ at `Plain` yields the transparent verifier, while instantiating the **identical** dualized term $R_d$ at `Hid<E> = Aff_E(PadSlot)` ([Proof Machine 02 §3.1](../proof-machine/02-oracle-algebra-and-hiding.md)) mechanically synthesizes the `VEIL` zero-knowledge verifier + `SealC.fold` mask-bank `WordClaim`—compiling from one single source to C99, WASM, `Jaune` Cancun EVM, `trjitt` Solana SBPFv3, and `CycleSound` recursive `SemBook` rows!

---

## 6. Polarized Sequent Cut Elimination as the Local-vs-Stranger Trust Dial

In polarized $\bar{\lambda}\mu\tilde{\mu}$ / `System D` ([Foundations 01 §3–4](../foundations/01-polarized-adjoint-core.md), Curien & Herbelin 2000; Cockett & Seely 2007; Downen & Ariola 2020), composition of a producer $P$ in $0$-cell trust domain $\tau_1 = (\pi_1, p_1)$ with a consumer $Q$ in trust domain $\tau_2 = (\pi_2, p_2)$ across a typed boundary interface $B$ (port payload + conservation deltas + capability/guard predicate) is a single **explicit cut command**:
$$\mathcal{C}_{\tau_1 \bowtie \tau_2}^{\varsigma}(P, B, Q) \;:=\; \big\langle P \;\big|\; B^{\varsigma}_{\tau_1 \bowtie \tau_2} \;\big|\; Q \big\rangle$$
where $\varsigma \in \{\uparrow^-, \downarrow_{\mathsf{need}}, \downarrow^+\}$ is the `System D` sharing shift and $\tau_1 \bowtie \tau_2$ classifies the **trust and availability relationship** between $\tau_1$ and $\tau_2$.

Instead of writing separate multi-cell IPC compilers, `zkML` layer provers, two-prover `BlindedPortZk` circuits, and offline `CoReceipt` assemblers, **all four arise from whether $3$-cell cut elimination across $\tau_1 \bowtie \tau_2$ is executed locally or frozen across an epistemic/temporal membrane**:

```
                        ⟨ P : A₁ ⊗ B^+  |  B^ς_{τ₁ ⋈ τ₂}  |  Q : B^- ⊢ A₂ ⟩
                                                │
           ┌────────────────────────────────────┼────────────────────────────────────┐
           │ τ₁ = τ₂ (Same Prover / Local)      │ τ₁ ≠ τ₂ Online Strangers           │ τ₁ ≺_async τ₂ (Alice Offline!)
           ▼                                    ▼                                    ▼
  [ Local Cut-Elimination 3-Cell ]     [ Sealed Cospan Cut 3-Cell ]         [ Subtractive Half-Cut Freeze ]
  • (β_μ̃ / β_μ) substitutes port       • Hid_{π₁} ⊈ Pub_{π₂} blocks subst   • Freeze Q as open coterm hole β : B^-
  • Kirchhoff poles & deltas cancel    • Factors B via C_port =             • Emits PendingForm : A₁ \ (Σ y:B, Guard)
    formally BEFORE committing           TurboShake12("BLIND_PORT_V1"||y||r)• 1st-Futamura vkResidual (0 state leak)
  • 0 intermediate commitments!        • Absorbs C_port pre-round-0 coins   • Posts ZKU1 masked strips to TensorZoda DA
  • Bushel N-cell IPC = 1 Aff_M DAG    • 2 independent ZK proofs (or        • Bob fills Phase-1 T_B & settles in 1
  • zkML linear layers = W^T g^T         (t,N) coAkita71 MPC cut)             JointOpening proof while Alice sleeps!
```

### 6.1 Regime 1 — Local Co-Execution ($\pi_1 = \pi_2$, $p_1 = p_2$): Full Cut Elimination to Zero Intermediate Commitments

When $\tau_1 = \tau_2$, there is no inter-principal region wall ($1_{\tau_1}$), so Gentzen / `System D` **Cut-Elimination $3$-Cells** ($\Theta_{\mathsf{cut\text{-}elim}}$) reduce the cut in place:

1. **Multi-Cell `Bushel` Intra-Vat / Same-Keeper IPC:**
   - Producer cell $P$ emits outgoing port payload $v_{\text{port}} : B^+$ with signed asset delta $\delta_A$; consumer cell $Q = \tilde{\mu} x.\, Q'(x)$ consumes $x : B^+$ with balancing delta $\delta_B = -\delta_A$.
   - $\Theta_{\mathsf{cut\text{-}elim}}$ fires $(\beta_{\tilde{\mu}})$: $\langle v_{\text{port}} \mid B^{\downarrow_{\mathsf{need}}} \mid \tilde{\mu} x.\, Q'(x) \rangle \Rrightarrow_3 \mathsf{let\_share}\; x = v_{\text{port}} \;\mathsf{in}\; Q'(x)$.
   - Formal Kirchhoff fractional-bus numerators cancel identically over the polynomial ring (`OpenPiop.kirchhoff_formal` / `sharedPort_internal_cancels`), and asset deltas cancel in $L$ (`balanced_append_negateDeltas`).
   - **Result:** **Zero** `Anchor50` `TurboShake12` port hashes, **zero** `1st Futamura` residual membrane circuits, **zero** intermediate `Umem` Merkle leaf re-commits, and **zero** extra `BinPcs` openings. An arbitrary $m$-hop local `Bushel` capability turn collapses to one fused `Aff_M` DAG!

2. **Multi-Layer Verifiable AI (`zkML` Gear 2/3 Negative-Coterm Cut Elimination):**
   - Between linear/rotation producer $P(x) = W_\ell x$ (or self-adjoint `Bonsai` $H_{1024} x$) and downstream layer coterm $g^\top : B^-$, orienting $\varsigma = \uparrow^-$ fires the **dual negative $(\beta_\mu)$ cut-elimination $3$-cell**:
     $$\big\langle \mu \alpha.\, \langle x \mid X^- \mid W_\ell^\top \alpha \rangle \;\big|\; B^{\uparrow^-} \;\big|\; g^\top \big\rangle \;\Rrightarrow_3\; \big\langle x \;\big|\; X^- \;\big|\; W_\ell^\top g^\top \big\rangle.$$
   - **Result:** Evaluation demand $g^\top$ flows backward through $W_\ell^\top$ and $H_{1024}^\top = H_{1024}$ with **zero committed activation or butterfly wires**, stopping only at `↓⁺` checkpoint cuts placed every $B$ layers by Family-II commit-cut optimization to bound prover RAM to `32 MiB`.

### 6.2 Regime 2 — Synchronous Mutual Strangers ($\pi_1 \neq \pi_2$, Online): Sealed Cospan Cut (`BlindedPortZk`)

When $\pi_1 \neq \pi_2$, $P$'s interior witness $x_A$ carries secrecy coeffect $\mathsf{Hid}_{\pi_1}$ while $Q$'s interior witness $z_B$ carries $\mathsf{Hid}_{\pi_2}$.
- **Static Epistemic Block:** Applying $\Theta_{\mathsf{cut\text{-}elim}}$ across the $\pi_1 \mid \pi_2$ $0$-cell wall fails typechecking because substituting $v_{\text{port}}(x_A)$ into $\pi_2$'s region requires $\mathsf{Hid}_{\pi_1} \sqsubseteq \mathsf{Pub}_{\pi_2}$ (`false`).
- **Sealed Cut-Lowering $3$-Cell ($\Theta_{\mathsf{blind\text{-}cut}}$):** Factors the cut interface $B$ through $\pi_{\mathsf{Pub}}$ via a shared `256`-bit salt $r_{\text{port}}$ and `Anchor50` commitment $C_{\text{port}} = \mathsf{TurboShake12}(\texttt{"BLIND\_PORT\_V1"} \mathbin{\|} y_{\text{port}} \mathbin{\|} r_{\text{port}})$ absorbed into **both** $\mathsf{Tr}_{\pi_1}$ and $\mathsf{Tr}_{\pi_2}$ at $\mathcal{S}_0$ (enforcing `preChallenge_binding_blocks_adaptive_anchor_splice` by causal coin typing!), discharging directly to `Dsig.Category.BlindedPortZk.blindedPort_compose_or_collision` (or `(t, N)` `coAkita71` collaborative folding when $B$ itself must remain secret from both individual seats).

### 6.3 Regime 3 — Asynchronous Offline Counterparties ($\pi_1 \prec_{\text{async}} \pi_2$): Subtractive Half-Cut $A \setminus B \to$ `CoReceipt` + `TensorZoda` `JointOpening`

When Alice ($\pi_1$) executes at $t_0$ and goes **permanently offline** before counterparty Bob ($\pi_2$) arrives at $t_1 > t_0$, $Q$ does not yet exist at $t_0$. In polarized classical sequent logic (Crolard 2001/2004 *Subtractive Logic*; [Foundations 01 §3.2](../foundations/01-polarized-adjoint-core.md)), **freezing the cut $\langle P \mid B \mid \beta \rangle$ against an open negative coterm hole $\beta : B^-$** types as the **subtractive co-implication**:
$$\Gamma_A \vdash_{K, (\pi_A, 0)} \mathsf{freezeCut}_{\beta}(P) \;:\; A_1^+ \;\setminus\; \big(\Sigma_{y : B^+} \mathsf{Guard}(y)\big).$$

Applying the **Asynchronous Cut-Freezing $3$-Cell** ($\Theta_{\mathsf{coreceipt}}$) mechanically lowers $\mathsf{freezeCut}_{\beta}(P)$ into the exact 1-proof offline settlement protocol of `PanZk.Bushel.CoReceipt` + [Semantic OS 03 §1.3](../semantic-os/03-open-world-soonvars-and-portals.md):
1. **1st-Futamura Membrane Specialization:** Reifies the guard on $B$ and runs `FutamuraWordMembrane.captureBushelMembrane`, folding Alice's public caveats into `vkResidual` while sealing her private state behind `cMembrane` (`residualTopology_independent_of_hiddenState` guarantees `0` topology leakage).
2. **Phase-0 `ZKU1` Masked Codeword on `TensorZoda` DA:** Alice commits her Phase-0 witness table $T_0$ using `OpeningShipped` coset-pad + `J = 16` uniform-row masking, posts the masked 2D Reed–Solomon codeword strips to **`TensorZoda` DA** (`0` bits leaked to any bounded query subset by `UniformZkWholeProofHvzk`), publishes `< 1 KB` `PendingForm = (root_A, portCommit, vkResidual, cMembrane)`, and disconnects forever.
3. **Phase-1 Fill & `JointOpening` Cut Discharge:** At $t_1$, Bob supplies $Q$ (`CounterpartyFill` with `delta_B = -delta_A`), absorbs `PendingForm` into $\mathsf{Tr}_{\mathcal{S}_0}$, squeezes Phase-0 coins, commits his Phase-1 table $T_1$ (filling `vkResidual` and matching `portCommit`), draws batching coin $\gamma$ after `root_B` (enforced by causal coin typing!), and runs **one single `JointOpening`** on $u = w_A + \gamma w_B$ (`Dsig.Spine.JointOpening.joint_claims_sound` under `[CWYZ26]` Mutual Correlated Agreement on `MsgEq k`), pulling Alice's queried fiber symbols directly from public `TensorZoda` DA!
4. **$k$-Party Coend Generalization ($2 \le k \le 8$):** Freezing $k$ offline maker half-cuts against a shared clearing coend $\int^B \bigotimes_{i=1}^k (A_i^+ \setminus B)$ lowers identically to `CoReceipt.assembleBatchCoReceipts` in a constant-8-slot envelope silhouette.

---

## 7. `AuroraCore` Kernel & Bootstrap Signatures (~360 LoC Blueprint)

During Phase 1 of the Lean 4.37 bootstrap ([Roadmap 03 §2](../protocols-and-roadmap/03-bootstrap-and-oracle-answers.md)), `AuroraPoly` lands as a self-contained, `Classical.choice`-free module layered directly on `AuroraCore` and `SkewRig`:

```lean
namespace Aurora.Poly

/-- 1. Uniform CaTT Globular Types & Canonical Pasting-Scheme Contexts ((ω, ω)-core). -/
mutual
  inductive GlobTy : Type where
    | star : GlobTy                                  -- dim = 0
    | hom  : GlobTy → GlobTm → GlobTm → GlobTy       -- u ⇒_A v, dim = dim A + 1

  inductive GlobTm : Type where
    | var  : Nat → GlobTm
    | coh  : PsCtx → GlobTy → List GlobTm → GlobTm   -- Finster–Mimram coh_{Γ, A}[σ]
    | gen  : Nat → GenId → List GlobTm → GlobTm      -- Directed domain k-generator ∈ Σ_k
end

/-- Grade-annotated cellular binding: `q = .zero` erases to 0 runtime bits while staying proof-relevant! -/
structure GradedCellBind where
  grade : FIPGrade
  ty    : GlobTy

/-- 2. Dimension 0 & 1: Mode-Regime-Trust Regions and Causal-Support Wires. -/
structure Region0 where
  mode      : ModePolarity     -- LPos | KPos | KNeg | Meta s | Ghost
  regime    : AlgRegime        -- Bin 192 | Bin 320 | Prime61 | Lat71 | Vole128 | Machine
  principal : PrincipalId
  phase     : Nat

inductive Zone1 where
  | persistentPhi              -- FIPGrade ∈ {zero, omega}: explicit dup_ω / drop_ω
  | spatialDelta               -- FIPGrade ∈ {uniq, lin}: strictly monogamous (0 implicit splits!)

inductive Wire1 (w : Region0) where
  | val      : AlgSort → FIPGrade → Coeffect → SysDShift → Wire1 w
  | tab      : (phase vars : Nat) → AlgSort → Wire1 w           -- ∈ spatialDelta
  | trSponge : (cone : Finset EventId) → Wire1 w                -- uniq ∈ spatialDelta!
  | coin     : (cone : Finset EventId) → CoinSpace → Wire1 w    -- omega ∈ persistentPhi!
  | claim    : ClaimSchema → Wire1 w

/-- 3. Dimension 2: Monogamous Directed Acyclic Open Hypergraphs (`MDACospan`). -/
structure MDACospan (I O : List (Σ w, Wire1 w)) where
  wires      : Array (Σ w, Wire1 w)
  boxes      : Array Box2
  inMap      : Vector WireId I.length
  outMap     : Vector WireId O.length
  topoRank   : Vector Nat boxes.size
  wf_mda     : checkMonogamousAcyclic wires boxes inMap outMap topoRank = true
  wf_causal  : checkCoinSupportCones wires boxes = true         -- blocks rust_order_attack!

/-- 4. Dimension 3: Guiraud Bi-Contextual Current-and-Heat Potential & Convex DPOI Rules. -/
structure GuiraudPotential (X Y M : Type) where
  fwdCurrent : List X → List X                                  -- f_* : X^m → X^n (deg, norm, noise)
  bwdDemand  : List Y → List Y                                  -- f^* : Y^n → Y^m (uses, scWeight)
  heat       : List X → List Y → M                              -- [f](x⃗, y⃗) ∈ CostVector × Rank

structure Rewrite3 {I O} (src tgt : MDACospan I O) where
  dpoiMatch  : ConvexDpoiTrace src tgt                          -- preserves acyclicity & monogamy
  deltaCost  : CostDelta                                        -- exact potential drop [src] - [tgt]
  deltaErr   : RbrSlackVec                                      -- 0 for exact/cut-slide; ≥ 0 for Stage/Skip
  pushWit    : FIPGrade → TermL (WitTy src ⊸ WitTy tgt)         -- executable at lin/ω, erased at .zero!

/-- 5. Dimension 4 & ≥ 5: Proof-Relevant Superoptimization of Proofs, Certificates & Automorphisms. -/
structure SuperOpt4 {I O} {D1 D2 : MDACospan I O} (θ1 θ2 : Rewrite3 D1 D2) where
  certDrop   : verifyCost θ2 ≤ verifyCost θ1                    -- e.g. 178,190 → 4,227 SemVm acts, or 50k → 14 eqsat steps
  witSpeedup : pushWitDepth θ2 ≤ pushWitDepth θ1
  slackTight : pointwiseLe θ2.deltaErr θ1.deltaErr

/-- 6. Mechanical Dualizers & Polarized Cut-Lowering Dial. -/
def dualizeAffCoterm {X Y} (D : MDACospan X Y) (hAff : isAffSubpolygraph D = true) :
    MDACospan (cotermDual Y) (cotermDual X) := ...

def liftToCoendOptic {X Y} (D : MDACospan X Y) :
    Σ (M : List (Σ w, Wire1 w)), MDACospan X (M ++ Y) × MDACospan (M ++ cotermDual Y) (cotermDual X) := ...

def synthesizeReceiver (d : ProtocolDeriv2 P UnitPres) (mode : HidingMode) :
    TermL (P.Stmt → ProofSlice → Option Unit) := ...

def lowerPolarizedCut {A1 B A2} (τ1 τ2 : Region0) (ς : SysDShift)
    (P : ProcK τ1 (A1 ⊗ B)) (Q : CoProcK τ2 B A2) : CutLowering τ1 τ2 ς :=
  if hLocal : τ1.principal == τ2.principal && τ1.phase == τ2.phase then
    .eliminatedZeroCommit (substCutElim ς P Q)                  -- 0 hashes, 0 extra openings!
  else if τ1.phase == τ2.phase then
    .blindedCospan (emitBlindedPortZk P Q)                      -- pre-coin Anchor50 cospan
  else
    .offlineCoReceipt (emitFutamuraPendingFormAndJointOpen P Q) -- A \ B + TensorZoda DA + JointOpening
end Aurora.Poly
```

---

## 8. Summary of Retired Sprawl & Open Verification Targets

1. **What Collapses into `AuroraPoly`:**
   - Retires `Dsig.Hypergraph.{Ir, Adjoint, Optic}`'s `Fp61`-only `Lookup`-panicking netlists, `Dsig.Rewrite.DpoAndCanonRelay`'s non-convex undirected DPO graphs, manual per-stage coin-order audits (`PointerLinkSound` v1–v3), separate `BlindedPortZk` vs. intra-vat `Bushel` wiring compilers, and all four duplicated verifier stacks (`*C`, `TransparentVm`, `Sheetpan/Gen`, handwritten chain verifiers).
2. **Concrete Mechanization Milestones (Phase 1–2):**
   - **M1 (`~220` LoC):** Mechanize `CaTT` `PsCtx` + `MDACospan` (`checkMonogamousAcyclic` + `checkCoinSupportCones`) and prove `causal_coin_acyclic_soundness`, refuting `PointerLinkSound.rust_order_attack` and `BlindedPortZk.falsifier_postChallenge_anchor_allows_splicing` at typecheck time.
   - **M2 (`~260` LoC):** Mechanize `checkConvexDpoi` + Guiraud's $\mathcal{O}(X, Y, M)$ current-and-heat evaluator, proving local $O(1)$ boundary cost-delta exactness and termination of combined `Aff_M` elimination + `System D` `↓⁺ ↔ ↑⁻` commit-cut sliding.
   - **M3 (`~300` LoC):** Mechanize `aff_dagger_exact_coterm` (including width-$w$ `MBP` $(\alpha, \beta)$-transpose), `synthesizeReceiver` (`Plain` and `Hid<E>` handlers), and `lowerPolarizedCut` across all three trust regimes (`eliminatedZeroCommit`, `blindedCospan`, `offlineCoReceipt` + `JointOpening`).
