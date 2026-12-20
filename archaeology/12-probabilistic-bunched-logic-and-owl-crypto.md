> **Historical Research & Design-Archaeology Log (`archaeology/01..17`):** This document preserves primary-source research and design-archaeology notes from Aurora's architectural synthesis. Where any proof-system selection, core calculus signature, or OS boundary differs from the finalized specification, [`ARCHITECTURE.md`](../ARCHITECTURE.md) and [`archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md`](18-proof-coldwater-dww-tricks-and-external-specs.md) are normative.

# 12 — Probabilistic Bunched Separation Logic (`AuroraProb`) and Typechecked Computational Protocol Security (`AuroraOwl`) in Lean 4

**Position in stack:** Hypermechanization of zero-knowledge hiding, multi-session hybrid reductions, random-oracle/QROM programming, key-derivation ratchets, and Universal Composability inside Lean 4.37+ (`L0`–`L2b`–`L5a`).  
**Connects to:** [Foundations 01: Polarized Adjoint Core](../foundations/01-polarized-adjoint-core.md) · [Foundations 02: SkewRig, Bunched Contexts & Coeffects](../foundations/02-skewrig-fip-and-memory.md) · [Foundations 04: Polygraphs & Judges](../foundations/04-arrows-refinement-and-judges.md) · [Foundations 05: UC, Agility & Evolution](../foundations/05-uc-agility-evolution-and-open-world.md) · [Proof Machine 02: Oracle Algebra & Hiding](../proof-machine/02-oracle-algebra-and-hiding.md) · [Protocols 01: Authmesh, DreggFi & Onion](../protocols-and-roadmap/01-authmesh-dreggfi-and-onion.md) · [Archaeology 02: Bunched `Γ = Umem` Contexts](02-displayed-self-fip-functorial-mixins.md) · [Archaeology 07: `Qsag` & Proof Wiring](07-qsag-silicon-and-gigabrain-proof-wiring.md) · [Archaeology 08: Causal Coin Wires](08-polygraphic-3cells-and-cut-elimination.md)

> **Host-Language Anchor (`2026-12-19`):** `"I think we'll stick to lean for this development, then."` — Ember (`2026-12-19`). Both `AuroraProb` and `AuroraOwl` are specified directly as constructive (`0 Classical.choice`) Lean 4.37+ libraries, `MetaM` elaborators, and `Iris-Lean` / `CertCut` tactic engines over `Qsag.Oracle` and `AuroraCore` (`(L_SkewRig ⇄ K_μ~μ) < M_0 < G`), guarded at compile time by `#verify_constructive` and `#assert_no_scar`.

---

## 0. Quantitative Audit of Manual Proof Mountain #2

Across `qsag` (480,000 LoC of Lean 4) and `dregg-winter-workshop` (`dsig-v2/lean` and `panzk/lean`), zero-knowledge hiding and computational protocol security constitute the second largest source of manual proof toil after duplicated circuit/verifier representations.

| Subsystem & Audited Lean 4 Modules | Lines | What Was Proved & Where the Manual Burden Lives |
|---|---:|---|
| **`Dsig/Crypto` & `Dsig/Prelude` HVZK + Finite `pRHL` Stack** (`OpeningMask` 1,925 · `ProbabilisticRelationalHoare` 1,276 · `OpeningShipped` 1,119 · `UniformZkWholeProofHvzk` 1,102 · `BitzZkHvzk` 954 · `CountingGame` 678 · `HiddenAlgebra` 321 · `OuterLabHvzk` 166) | 7,541 | Constructive finite `pRHL` over `Fin n`; whole-proof `ZKU1` `UniformPlan` two-witness affine shift bijection (`H1`–`H4`, `padNullDim ≥ 5`, zero retry-timing leak, and `pad_null < 5` cokernel leak functional); `VEIL` `Hid<E>` QuickSilver pad shifts; `BitZ` and `OuterLab` smudging HVZK. |
| **`Qsag/Oracle` & `Qsag/Exec` Package & UC Engines** (`CeremonyAtomicityAndAbort` 7,222 · `InteractiveUcEngine` 5,031 · `ProbPkgBridge` 1,257 · `ProbPkgGames` 240) | 13,750 | Constructive rational game-hopping (`advDist_eq_zero_of_coin_perm`), `WalLatchState` crash-idempotent quarantine, 3-round rushing-adversary execution, multi-session hybrids, and DKG ceremony abort safety. |
| **`Qsag/Protocol/Threshold` MPC & Custody Proofs** (`LatticePreprocessingFull` 8,308 · `ThresholdMpc` 6,991 · `BaggyAndRss256Security` 5,176 · `Preprocessing` 3,339 · `MaliciousSecurity` 3,211 · `IdealTsig` 3,193 · `RssSlhFullSecurity` 2,750 · `ThresholdMlDsaSecurity` 2,314 · `MultiSessionMacBlindHybrid` 2,008 · `ComputationalMacBlind` 1,584 · 14 others) | 43,043 | Threshold `ML-DSA`, `SLH-DSA`/`WOTS+C`, `Cut-the-Hash`, RSS-256, and Silent-PCG security via explicit coin-space permutations and manual hybrid telescopes. |
| **`PanZk/{Authmesh, ZkTls, Bushel}` Protocol Logic** (`ChaChaPolyEmit` 3,113 · `UniformBlindVcSlabEmit` 1,935 · `ZkTlsProvenance` 1,228 · `Bushel/Authmesh` 1,172 · `DecisionSound` 758 · `OnionStampSlabEmit` 590 · 5 others) | 9,243 | `Authmesh` capability delegation, `UniformBlindVC`, `dregg-onion` accounting, and `zkTLS` record provenance without automated computational key-hierarchy typechecking. |

### Why These Proofs Cost 73,500+ Lines: Four Structural Anti-Patterns

1. **1970s Pre-Separation-Logic Global Random-Tape Arithmetic (`finProdJoin` / `finProdSplit` / `qsum_perm_invariant`):**
   Just as pre-Reynolds pointer verification threaded a monolithic global heap `H : Nat → Val` with quadratic `ℓ₁ ≠ ℓ₂` inequalities, `Dsig.Prelude.ProbabilisticRelationalHoare` (`L97–160`) and `Qsag.Oracle.ProbPkgBridge` (`L80–95`, `L560+`) index all randomness by a single flattened eager integer `ω : Fin n`. Every independent draw encodes product probability spaces via row-major division and modulo:
   ```lean
   def finProdJoin (i : Fin n₁) (j : Fin n₂) : Fin (n₁ * n₂) := ⟨i.val * n₂ + j.val, ...⟩
   def finProdSplit (k : Fin (n₁ * n₂)) : Fin n₁ × Fin n₂ := (⟨k.val / n₂, ...⟩, ⟨k.val % n₂, ...⟩)
   ```
   Every one-time-pad or affine-mask step across `CeremonyAtomicityAndAbort.lean`, `ThresholdMpc.lean`, `BaggyAndRss256Security.lean`, and `ThresholdMlDsaSecurity.lean` must construct a **global bijection** `π, πinv : Fin card → Fin card` (`hL : ∀ i, πinv (π i) = i`, `hR : ∀ j, π (πinv j) = j`) across the entire protocol's flattened coin tape to invoke `Qsag.qsum_perm_invariant`, manually carrying every untouched random variable as an explicit identity factor.
2. **Eager Fixed-Cardinality Coin Tapes & Non-Interleaved UC Post-Processing:**
   `ProbPkg n I E σ` fixes a single coin count `n` up front (`ProbPkgBridge.lean` `L32`: real and ideal packages with different internal coin counts `n₁ ≠ n₂` cannot be compared without manual LCM/product padding). Worse, `InteractiveUcEngine.uc_transitive_composition` (`L23–26`) only composes transcripts after sessions run sequentially to completion—forbidding mid-round adaptive environment interleaving across concurrent sub-protocols.
3. **Duplicated Sum/Support Boilerplate Instead of Substructural Independence & Conditioning:**
   `UniformZkWholeProofHvzk.rsum`, `HiddenAlgebra.psum`, `ZkSumcheckChar2.psum`, and `Qsag.qsum` re-prove identical finite-ring sum lemmas four times, while `UniformZkWholeProofHvzk.lean` manually threads boolean support masks (`Supp pad p`, `Supp (uniform pad row) κ`, `Off unif d`) and builds a monolithic whole-table involution `MaskTape.shift` rather than framing local uniform pads under conditioning.
4. **Imperative Multi-Game Protocol Reductions Without Information-Flow Typechecking:**
   Proving IND-CCA, Dual-PRF, EUF-CMA, forward secrecy (FS), and post-compromise healing (PCS) across `Authmesh`, `DRGDISC2`/`RABE1`/`WIBE1`/`BLE1`, `pqtlsn`, `dregg-onion`, and `CapTP` ratchets by manual game-hopping repeats the exact reduction pattern that **information-flow + refinement type systems (`Owl` / `OwlC` / `Signal-Owl`)** decide automatically in milliseconds.

---

## 1. The 2023–Dec 2026 Hypermechanization Frontier

### 1.1 Comparative Landscape Matrix

| Framework (Year / Venue) | Core Semantic Breakthrough | Mechanized Host & TCB | Remaining Gap Closed by `AuroraProb` / `AuroraOwl` |
|---|---|---|---|
| **`Lilac`** (`Li, Ahmed, Holtzen`, PLDI 2023, `arXiv:2304.01339`) | `P * Q` = independent product $\mathcal{P}_1 \circledast \mathcal{P}_2$ of probability spaces; `own X` = measurability; disintegration conditioning modality $\mathbf{C}_{x \leftarrow X} P(x)$. | Paper metatheory (continuous measure spaces). | Purely functional (no mutable/dynamic `Umem`), unary only, unmechanized, requires classical disintegration. |
| **`Bluebell`** (`Bao, D'Osualdo, Farzan`, POPL 2025, `arXiv:2402.18708`) | **Joint conditioning** $\mathbf{C}_\mu a.\, K(a)$ over $m$-tuples of distributions; derives `pRHL` relational lifting $\lfloor R \rfloor$ and out-of-order coupling (`seq-swap`) inside one BI logic! | Paper metatheory (discrete distributions, fixed variable store). | Fixed finite store only; side-conditions on `c-wp-swap` block outer framing around case splits. |
| **`pcOL`** (`Zilberstein, Silva, Tassarotti`, POPL 2026, `arXiv:2411.11662`) | Direct-sum outcome conjunction $\bigoplus_{x \sim d} \varphi(x)$ + CSL `Par`/`Share`; scheduler cannot correlate `*`-separated threads; unifies correctness and **refutation witnesses**. | Paper metatheory. | Conflates memory footprint disjointness with probabilistic independence across all branches (breaks dynamic pointers). |
| **`Amaryllis`** (`Lohse, Rohde, Xin, Mück, Kuhn, Dreyer, Garg, D'Osualdo`, Jul 2026, `arXiv:2605.13765`) | **Indexed-valuation ORA** $(\mathcal{P}, R : \Omega \to M, a)$ composing $\mathcal{P}$ by $\circledast$ and resources $R(\rho)$ **per outcome**; **Probabilistic Frame-Preserving (PFP)** updates `\|⇛` validating unrestricted `c-wp-swap` + branch-relative authority `•(g\|_{X=v})`. | **Rocq / Iris** (finite-support discrete spaces over `Rid → Bool`). | Unary only; lacks relational `Bluebell` joint conditioning, error credits `↯(ε)`, and `SkewRig` FIP erasure. |
| **`Alerus` / `Eris`** (`Bai, Tassarotti`, Jul 2026, `arXiv:2607.12282`; `Aguirre et al.` 2024) | Affine tracked **error credits** `↯(ε)` (`↯(ε₁+ε₂) ⊣⊢ ↯(ε₁)*↯(ε₂)`, `↯(1) ⊢ False`) in Verus/Iris for union bounds & credit-decreasing termination. | **Verus + Rocq (`VerusBelt`)** + Z3. | Lifting-based only (no distributional independence `P * Q` or conditioning $\mathbf{C}_\mu$); trusts Z3 & `rustc`. |
| **`Iris-Lean` & `Wander`** (`de Medeiros et al.`, Sep 2026, `arXiv:2609.24252`) | Native Lean 4 IPM (`Hyps` meta-manipulation + Lean kernel DAG sharing: **$27\times$ faster framing** than `Iris-Rocq`, `46 ms` at $n=120$), Diaframe-style `wander` + `grind`, `ifix`/`iinductive`. | **Lean 4** (uses Mathlib classical measure theory in `CTE`). | `CTE` uses classical `Real`/Lebesgue measure (`Classical.choice`); needs constructive `FinProb_ℚ` ORA backend. |
| **`Fibered Separation Logic`** (`Li, Doenges, Azevedo de Amorim`, Nov 2026, `arXiv:2611.08685`) | **Bunched fibrations** $p : \mathcal{E} \to \mathcal{B}$; universal right-adjoint `Core` (`bake-in-frame` $W^{\mathsf{f}}$); RNR persistence adjunction $\iota \dashv (-)^-$; **Simpson LIP categories** $\to$ `Alloc` monad + `Res` PCM + strong WP lifting. | Paper categorical metatheory. | Needs instantiation over constructive finite rational LIP spaces $\mathsf{FinProb}_{\mathbb{Q}}$ in Lean 4.37+. |
| **`IPDL`** (`Morrisett, Shi, Sojakova, Fan, Gancher`, `ePrint 2021/147`) | Channel-centric equational calculus $P \stackrel{\delta}{\approx} Q$ for reactive UC protocols ($195$ LoC secure network vs $12,203$ LoC in `EasyUC`) tracking concrete reduction runtime & error $\delta$. | **Rocq**. | Static corruptions, manual equational steps (no automated IFC typechecker or native codegen). |
| **`Owl` & `OwlC`** (`Gancher, Singh, Parno et al.`, IEEE S&P 2023 `2023/473`; USENIX Sec 2025 `2025/1092`) | Decidable IFC + refinement types (`Name(n)`, `corr(n)`/`sec(n)`, RO hash patterns) proving computational security automatically; `OwlC` compiles via `ITreeToken` + `SecretBuf` + `DeclassifyingOpToken` + `Vest` to Verus-verified Rust. | Haskell + Z3 + Verus + `rustc` (asymptotic `negl(λ)` on-paper soundness). | **4 TCB/Security Gaps:** (1) asymptotic only (no concrete/QROM bounds), (2) trusts Haskell + Z3, (3) trusts `ITree` macro & stock `rustc` (assembly timing leaks, `Arc` RC `PublicBuf`), (4) no `(t, N)` threshold lattice. |
| **`Signal-Owl`** (`Singh, Ginesin, Gancher, Parno`, Nov 2026, `ePrint 2026/3014`) | **Recursive KDF scopes** (`rec kdf⟨i⟩`), existential **KEM names** (`∃ i. Name(KEMName⟨K, i⟩)`), one-time KEMs, and **modal compromise queries** ($\Box$ / $\Diamond$ reduced to extremal CHCs) verifying `X3DH`, `PQXDH`, Double Ratchet & `SPQR` (`137` FS/PCS queries in `99 s`). | Haskell + Z3 Spacer + Verus (`libsignal` Rust). | Same 4 TCB/asymptotic gaps; trusts Z3 Spacer CHC solver; non-adaptive committed compromise schedules only. |
| **`VCVio` / `CatCrypt` / `Lean-SymCrypto`** (`2026/899`, `2026/604`, `2025/1700`) | `VCVio` (90 KLOC Lean 4): polynomial-functor free-monad oracle handlers, relational Loom `rvcgen`, type-separated SSP, axiom-free Schnorr EUF-CMA; `CatCrypt`: 172 protocols via verified `hax` $\to$ Lean; `DFMS25`: coinductive Micciancio–Li symbolic-to-computational translation in Lean 4. | **Lean 4** (+ Mathlib `PMF`). | `VCVio`/`CatCrypt` depend on Mathlib `ENNReal`/`Classical.choice`, count oracle queries without bounding local reduction runtime (`@alex_xiong_` Sep 2026 observation), and still require manual SSP game-hops. |

---

## 2. `AuroraProb`: Constructive Fibered Probabilistic Bunched Logic in Lean 4.37+

`AuroraProb` synthesizes **`Fibered Separation Logic`'s LIP allocation monad**, **`Amaryllis`'s per-outcome indexed-valuation ORA**, **`Bluebell`'s joint conditioning $\mathbf{C}_\mu$**, **`pcOL`'s refutation outcomes**, and **`Eris`'s rational error credits** inside Lean 4.37+ (`0 Classical.choice`, `0` Mathlib `ENNReal` axioms), running directly atop `Iris-Lean`'s $27\times$-faster meta-level proof mode.

### 2.1 The Constructive LIP Category `FinProbℚ` and Lazy Coin-Extension Monad `Alloc`

To eliminate `ProbPkg n`'s eager fixed-`Fin n` ceiling and `finProdJoin`/`finProdSplit` index division forever while keeping **100% decidable rational arithmetic (`0 Classical.choice`)**, we instantiate Simpson's Local Independent Product (LIP) structure (`arXiv:2611.08685` §7.1) over finite cylinder spaces:

1. **Cylinder Outcome Spaces (`Ω_D`):** Fix countable coin-allocation identifiers $\iota \in \mathsf{Rid} := \mathbb{N}$ (or structured path tags `CoinId`) with finite per-coin alphabets $\Sigma_\iota := \mathsf{Fin}(k_\iota)$ ($k_\iota \ge 2$). Every concrete world $c \in \mathsf{ob}(\mathsf{FinProb}_{\mathbb{Q}})$ carries a **finite** active coin domain $D_c \subseteq_{\mathrm{fin}} \mathsf{Rid}$ and an exact positive-normalized rational mass table $\mu_c : \Omega_{D_c} \to \mathbb{Q}_{\ge 0}$ ($\Omega_{D_c} := \prod_{\iota \in D_c} \Sigma_\iota$, $\sum_{\rho \in \Omega_{D_c}} \mu_c(\rho) = 1$).
2. **Independent Pullbacks Without Index Arithmetic:** A morphism $f : d \to c$ in $\mathsf{FinProb}_{\mathbb{Q}}$ is a measure-preserving projection (`D_c ⊆ D_d` or quota-preserving coarsening with $f_*(\mu_d) = \mu_c$). A commuting square $p \circ q = p' \circ q'$ over $c$ is an **independence square** iff conditioned on $c$, the $\sigma$-algebras pulled back from the two legs are conditionally independent under $\mu_{d''}$:
   $$\forall \rho_1, \rho_2,\quad \mu_c(\bar{\rho}) \cdot \mu_{d''}(\rho_1 \wedge \rho_2) \;=\; \mu_{d_1}(\rho_1) \cdot \mu_{d_2}(\rho_2)$$
   which is a **purely decidable finite rational matrix identity**! The independent pullback $c_1 \otimes_c c_2$ over $c = \mathbf{1}$ (`D_1 = ∅`) simply takes disjoint coin domains $D_1 \uplus D_2$ (via canonical `FinInj` fresh-ID renaming in `Alloc`) and tensor product $\mu_1 \otimes \mu_2$.
3. **Lazy Coin Allocation (`Alloc` Monad):** By Definition 7.1 of `Fibered Separation Logic`, computations live in the presheaf colimit monad:
   $$\mathsf{Alloc}(P)(c) \;\triangleq\; \mathrm{colim}_{(d,\, f : d \to c) \in (\mathsf{FinProb}_{\mathbb{Q}} / c)^{\mathrm{op}}} P(d)$$
   Sampling a fresh field element `u ← sampleUnif (GF2_64)` expands the current world $c \mapsto c \otimes (\{\iota_{\text{fresh}}\}, \mathsf{Unif}(\mathrm{GF}(2^{64})))$ lazily on demand. Two packages drawing **different numbers of internal coins** ($|D_1| \neq |D_2|$) live in the **exact same presheaf category** $[\mathsf{FinProb}_{\mathbb{Q}}^{\mathrm{op}}, \mathsf{Type}]$ and compare directly under observational equivalence without padding `Fin n₁` to `Fin (n₁ * n₂)`!

### 2.2 Unifying Spatial `UmemPcm` `*`, Probabilistic Independence `*`, and Error Credits `↯(ε)`

In `AuroraCore` ([Foundations 02 §3.5](../foundations/02-skewrig-fip-and-memory.md), [Archaeology 02 §4](02-displayed-self-fip-functorial-mixins.md)), object/process contexts already have two-zone bunched BI form $\Gamma = (\Phi \mathbin{;} \Delta)$ over `UmemPcm`. In Ghost mode $G$, `AuroraProb` lifts **any** constructive ordered PCM $M$ (concretely $M := \mathsf{UmemViewPcm} \times \mathsf{SkewRigCreditPcm}$) into an `Amaryllis` + `Eris` Ordered Resource Algebra (`AuroraProbORA M`):

```lean
/-- Constructive (`0 Classical.choice`) finite-cylinder probability space with sub-algebra `F`. -/
structure FinSubProb where
  dom    : Finset CoinId
  events : SubAlgebra (CylSpace dom)          -- Decidable boolean partition / equivalence relation
  mass   : CylSpace dom → RatNonNeg           -- Sum = 1, measurable w.r.t. `events`

/-- Unified Probabilistic + Per-Outcome Spatial + Error-Credit ORA (`AuroraProbORA`). -/
structure ProbRes (M : Type) [OrderedPCM M] where
  prob   : WithTopBot FinSubProb              -- Independent sub-space fragment `P` (`⊤` = invalid `↯`)
  res    : ∀ {D}, CylSpace D → M              -- Per-outcome spatial `UmemPcm` resource `R(ρ)`!
  err    : RatNonNeg                          -- Affine `Eris` rational error credit `↯(ε)`
  auth   : Option FinSubProb                  -- Branch-relative `Amaryllis` authority `•g`
```

#### Exact Algebraic Laws (`0 Classical.choice`)

1. **Unified Separating Conjunction (`P * Q` = Independence $\circledast$ + Per-Outcome Spatial Disjointness + Credit Sum):**
   $$( \mathcal{P}_1, R_1, \varepsilon_1, a_1 ) \;\cdot\; ( \mathcal{P}_2, R_2, \varepsilon_2, a_2 ) \;\triangleq\; \Big( \mathcal{P}_1 \circledast \mathcal{P}_2,\;\; \lambda \rho.\, R_1(\rho) \bullet_M R_2(\rho),\;\; \varepsilon_1 + \varepsilon_2,\;\; a_1 \odot a_2 \Big)$$
   where:
   - $\mathcal{P}_1 \circledast \mathcal{P}_2 = (\mathsf{join}(\mathcal{F}_1, \mathcal{F}_2), \mu)$ is defined iff $\mu(E_1 \cap E_2) = \mu_1(E_1) \cdot \mu_2(E_2)$ for all atoms $E_1 \in \mathcal{F}_1, E_2 \in \mathcal{F}_2$ (decidable in finite time on partition atoms);
   - $R_1(\rho) \bullet_M R_2(\rho)$ composes `UmemView` trees and `SkewRig` `uniq`/`lin_!` tokens **per random outcome $\rho \in \mathsf{supp}(\mathcal{P}_{\text{auth}})$** (`Amaryllis` §3.2)—so data-dependent or coin-dependent memory/tree branches never falsify spatial framing!
   - Validity $\mathcal{V}(\mathcal{P}, R, \varepsilon, \mathcal{P}_a)$ enforces $\mathcal{P} \preccurlyeq \mathcal{P}_a$, $\varepsilon < 1$ (so **`↯(1) ⊢ False`**, funding Shoup's bad-event rule purely by credit exhaustion!), and $\forall \rho \in \mathsf{supp}(\mathcal{P}_a),\; \mathcal{V}_M(R(\rho))$.
2. **Exact Alignment of Persistent Core `|x|` With `AuroraCore`'s `(Φ ; Δ)` RNR Adjunction:**
   Computing the ORA persistent core yields:
   $$\big|(\mathcal{P}, R, \varepsilon, a)\big| \;=\; \Big( |\mathcal{P}|_{\text{sure}},\;\; \lambda \rho.\, \mathsf{pcmCore}(R(\rho)),\;\; 0,\;\; \perp \Big), \qquad |\mathcal{P}|_{\text{sure}} := \big(\{E \in \mathcal{F} \mid \mu(E) \in \{0, 1\}\},\; \mu\big)$$
   By `Fibered Separation Logic` Theorem 6.25, the idempotent restriction $\iota \dashv (-)^-$ forms a **Resourceful–Non-Resourceful (RNR) Adjunction** whose two zones are **literally** `AuroraCore`'s $(\Phi \mathbin{;} \Delta)$:
   - **Persistent `;`-Zone `Φ` (`x = |x|`):** Almost-sure deterministic equalities $\lceil X = f(Y) \rceil$ ($\mu \in \{0,1\}$, which are automatically independent of *every* event: $\mu(E \cap S) = \mu(E) \cdot 1 = \mu(E)\mu(S)$!), public verifier coins/statements, frozen `ω` values, and `@p ↦ roShoutPage` mounts. Duplicate freely across `*` with **zero ownership tax**!
   - **Resourceful `*`-Bunch `Δ`:** Random-variable ownership $\mathsf{own}(X)$ and distribution assertions $X \sim \mu$, exclusive `uniq` / `rwTwistPage` cells, single-use `lin_!` `PadSlot` / `SoonSlot` / `InFlightLease` tokens, and `↯(ε)` error credits!

### 2.3 Joint Conditioning (`Bluebell` $\mathbf{C}_\mu$), PFP Updates (`|⇛`), and Refutation (`pcOL`)

To unify unary HVZK simulations (`Lilac`/`Amaryllis`), relational two-witness/game-hop `pRHL` couplings (`ProbabilisticRelationalHoare` / `VCVio`), and anti-vacuity counterexample witnesses (`Selvage` / `pcOL`), `AuroraProb` interprets assertions over $m$-tuples of `ProbRes M` ($m = 1$ unary, $m = 2$ binary `pRHL`, general $m$ for $m$-ary hyperproperties):

1. **Joint Conditioning Modality (`C[x ← μ] K(x)`):**
   For $\mu : \mathsf{FinDist}(A)$ ($\sum_{a \in A} \mu(a) = 1$ over finite `DecidableEq` $A$),
   $$\big(\mathbf{C}_{a \leftarrow \mu} K(a)\big)(\vec{x}) \;\iff\; \exists \vec{\kappa} : A \to (\mathsf{ProbRes}\;M)^m,\;\; \big(\forall i < m,\; \mathsf{wsum}(\mu, \pi_i \circ \vec{\kappa}) \preccurlyeq x_i\big) \;\land\; \big(\forall a \in \mathsf{supp}(\mu),\; K(a)(\vec{\kappa}(a))\big)$$
   where `Amaryllis`'s disjoint-support condition `has_rv(μ, κ)` holds per index $i$ whenever $K(a)$ pins an observable branch variable $\lceil X_i = a_i \rceil$, and `Amaryllis`'s **Probabilistic Frame-Preserving (PFP) update `|⇛ P`** (preserving validity under both `frame(cx, ·)` and `cond(μ, κ, a, ·)`) validates **unrestricted WP/conditioning commutation**:
   $$\mathbf{C}_{a \leftarrow \mu} \mathsf{wp}\;\vec{E}\;\{\vec{V}.\, Q(a)(\vec{V})\} \;\vdash\; \mathsf{wp}\;\vec{E}\;\big\{\vec{V}.\, \mathbf{C}_{a \leftarrow \mu} Q(a)(\vec{V})\big\} \quad (\mathsf{c\text{-}wp\text{-}swap}), \qquad \box P \ast \mathbf{C}_{a \leftarrow \mu} Q(a) \;\vdash\; \mathbf{C}_{a \leftarrow \mu} (\box P \ast Q(a)) \quad (\mathsf{c\text{-}frame})$$
2. **Derived `pRHL` Relational Couplings & Approximate Up-to-Bad Couplings (`↯(ε)` + $\mathbf{C}_\mu$):**
   `Dsig.Prelude.ProbabilisticRelationalHoare.PrhlCoupling` ceases to be a 1,276-line standalone library—it is a **3-line derived definition** inside `AuroraProb`:
   $$\lfloor R(X\langle 1\rangle, Y\langle 2\rangle) \rfloor \;\triangleq\; \exists \nu : \mathsf{FinDist}(A \times B),\;\; \mathbf{C}_{(a, b) \leftarrow \nu}\Big(\lceil X\langle 1\rangle = a \rceil \land \lceil Y\langle 2\rangle = b \rceil \land \ulcorner R(a, b) \urcorner\Big)$$
   $$\lfloor R(X\langle 1\rangle, Y\langle 2\rangle) \rfloor_{\varepsilon} \;\triangleq\; \exists \nu : \mathsf{FinDist}(A \times B \times \mathsf{Bool}),\;\; \mathbf{C}_{(a, b, \mathsf{bad}) \leftarrow \nu}\Big(\lceil X\langle 1\rangle = a \rceil \land \lceil Y\langle 2\rangle = b \rceil \land \big((\ulcorner \neg\mathsf{bad} \urcorner \land \ulcorner R(a, b) \urcorner) \lor (\ulcorner \mathsf{bad} \urcorner \ast \text{\Lightning}(0))\big)\Big) \quad \text{with } \nu(\mathsf{bad}) \le \varepsilon$$
   consuming an input error credit $\text{\Lightning}(\varepsilon)$ along the bad branch (`bad_event_fundamental_lemma` reduced to `err_split`!).
3. **Internal Unary $\iff$ Relational HVZK Bridge (`Bluebell` §5.4 Mechanized Constructively):**
   Inside `AuroraProb`, proving unary conditional independence of a prover's view $V$ from witness $W$ given public claim $L(W) = c$ is **logically equivalent** to two-witness `pRHL` zero statistical distance:
   $$\Big(\forall w,\; \ulcorner L(w) = c \urcorner \vdash \mathsf{wp}\;\mathsf{prove}(w)\;\big\{V.\, V \sim \mathcal{D}_{\mathsf{Sim}}(c)\big\}\Big) \;\dashv\vdash\; \Big(\forall w_0\, w_1,\; \ulcorner L(w_0) = L(w_1) \urcorner \vdash \mathsf{wp}\;[1: \mathsf{prove}(w_0),\, 2: \mathsf{prove}(w_1)]\;\big\{\lfloor V\langle 1\rangle = V\langle 2\rangle \rfloor_0\big\}\Big)$$

### 2.4 Collapsing 6,697 Lines of HVZK (`UniformZkWholeProofHvzk`, `OpeningShipped`, `VEIL`) to 5 Lines

Once two 20-line reusable algebraic lemmas are proved over any finite `DecidableEq` additive group $G$ and finite-dimensional $F$-vector space (`0 Classical.choice`):

1. **Bunched One-Time-Pad Frame Rule (`unif_otp_frame`):**
   $$(U \sim \mathsf{Unif}(G)) \ast \mathsf{own}(M) \;\vdash\; (U + M \sim \mathsf{Unif}(G)) \ast \mathsf{own}(M)$$
   *Proof (3 steps in `AuroraProb`):* From $M$'s finite distribution $\mu_M$, introduce $\mathbf{C}_{m \leftarrow \mu_M} \lceil M = m \rceil$; push independent $U \sim \mathsf{Unif}(G)$ inside via `c-frame`; substitute deterministic $m$ (`U + M = U + m`), rewrite `(U + m) ~ Unif(G)` by right-translation invariance of finite uniform mass on $G$, and exit $\mathbf{C}$ via `c-extract`! Notice: **$U + M$ remains `*`-independent of $M$ and of every outer frame $F$**, with **zero** mention of any global coin space!
2. **Surjective Linear Kernel–Image Split (`unif_surj_linear_split`):**
   Given $F$-linear $L : F^n \to F^k$ with constructive right-inverse $R : F^k \to F^n$ ($L \circ R = I_k$, directly from `RowRank.eliminate` / `padKernelReachesCoupling_of_rightInv`):
   $$U \sim \mathsf{Unif}(F^n) \;\dashv\vdash\; \big(L(U) \sim \mathsf{Unif}(F^k)\big) \ast \big((U - R(L(U))) \sim \mathsf{Unif}(\ker L)\big)$$
   *Proof:* Constructive direct-sum isomorphism $F^n \simeq \mathrm{im}(R) \times \ker(L)$, $u \mapsto (L(u),\, u - R(L(u)))$ with inverse $(y, z) \mapsto R(y) + z$.

#### Result A: 5-Line Whole-Proof `UniformPlan` (`ZKU1`) HVZK (`UniformZkWholeProofHvzk` Replacement)

Let $\mathcal{O} = (\mathsf{Fib}, \mathsf{Coup}, \mathsf{LR}, \mathsf{S}) : \mathcal{T} \to V_{\text{obs}}$ be the linear four-component whole-proof observation map, $W : \mathcal{T} \to V_{\text{claim}}$ be the public/bank claim functional vanishing on $\mathcal{U} = \mathsf{pad} \oplus \mathsf{row}$ ($W|_{\mathcal{U}} = 0$), and $R_{\text{H1..H4}} : \mathcal{O}(\ker W) \to \mathcal{U}$ be the constructive right-inverse assembled from coset interpolation (`H1`), `RowRank` $J=16$ (`H2`), `general_position` (`H3`), and `padNullDim ≥ 5` (`H4`). For any canonical representative $D_{\text{pub}}$ with $W(D_{\text{pub}}) = c_{\text{pub}}$ and any witness table $D$ with $\lceil W(D) = c_{\text{pub}} \rceil$:

```lean
theorem uniform_whole_proof_hvzk (hRightInv : RightInvOn (O.restrict U) R_H14 (O.imageKer W))
    (D : Table F) (hClaim : W D = c_pub) :
    ⊢ wp (sampleUnif U >>= fun u => pure (proverOut stmt coins (D + u)))
         (fun out => out ~ simUniformOut stmt coins D_pub ∗ ⌜W D = c_pub⌝) := by
  pprob_wander =>
    step_sample u                                    -- 1. { u ~ Unif(U) * ⌜D - D_pub ∈ ker W⌝ }
    isplit_linear u along (O.restrict U) using hRightInv -- 2. { O(u) ~ Unif(O(ker W)) * u_ker ~ Unif(ker O|_U) }
    iotp_rewrite (O u) + O (D - D_pub)               -- 3. { O(D - D_pub + u) ~ Unif(O(ker W)) * u_ker ... }
    imap_det (fun y => gate stmt coins (y + O D_pub)) -- 4. Push through deterministic `+ O(D_pub)` & `nonAbort` gate!
    iframe_drop u_ker                                -- 5. Affine drop of unobserved `ker(O|_U)`; QED (`0` retry leak)!
```

Applying `unary_iff_relational_hvzk` yields `uniform_whole_proof_prhl_zero_dist` and `uniform_whole_proof_zero_retry_leakage` in **one corollary line**—retiring 4,146 lines of manual whole-table `MaskTape.shift` and `rsum` plumbing across `OpeningMask`, `OpeningShipped`, and `UniformZkWholeProofHvzk`!

#### Result B: 3-Line `VEIL` / `QuickSilver` Hiding Handler (`HiddenAlgebra` Replacement) & Static Pad-Reuse Refutation

In `AuroraCore`'s bunched context $(\Phi \mathbin{;} \Delta)$, a mask bank of size $S$ is the spatial-probabilistic bunch $\bigast_{s < S} (\mathsf{pad}[s] \sim \mathsf{Unif}(E))$ in $\Delta$:
- **`recv(m)`:** Consumes linear `pad[s] ~ Unif(E)` from $\Delta$; `iotp_rewrite` yields `(sent = m + pad[s]) ~ Unif(E)` independent of all remaining slots $\bigast_{s' \neq s} (\mathsf{pad}[s'] \sim \mathsf{Unif}(E))$.
- **`mul(a, b)` (`QuickSilver` product check):** Consumes `pad[w] ~ Unif(E) * pad[α] ~ Unif(E) * pad[t] ~ Unif(E)`:
  1. `iotp_rewrite (e * a + pad[α])` $\implies$ `z ~ Unif(E) * pad[w] ~ Unif(E) * pad[t] ~ Unif(E)`;
  2. Condition on opened `z` (`c-frame`), then `iotp_rewrite` on `a*b + pad[w]` and `α*b + pad[t]` $\implies$ `(z, prod_msg, cross_msg) ~ Unif(E³)`!
- **Static Elimination of Pad-Reuse Bugs & Outcome-Logic Cokernel Refutation:** Attempting to mask two messages with one `pad[s]` fails **at typecheck time** in $\Delta$ because `pad[s] ~ Unif(E)` is non-persistent (`|Unif(E)| = 𝟙 ≠ Unif(E)` for $|E| \ge 2$). Conversely, if `2^pad_bits - queries < 5`, Gaussian elimination on $\mathcal{O}|_{\mathcal{U}}$ constructively returns a nonzero left-cokernel vector $\lambda \in \mathrm{coker}(\mathcal{O}|_{\mathcal{U}})$, and `pcOL`'s under-approximate outcome rule automatically proves the refutation triple `⊢ ⟨⊤⟩ prove(w₀) vs prove(w₁) ⟨TV ≥ 1 - 1/|F|⟩` (`JudgeSpec.planted_bad`)!

---

## 3. `AuroraOwl`: Millisecond Typechecked Computational & UC Protocol Security in Lean 4.37+

While `AuroraProb` collapses primitive-level hiding and game-hop proofs to 5-line bunched frame derivations, **protocol-level** compositions (`Authmesh`, `DRGDISC2`/`RABE1`/`WIBE1`/`BLE1`, `pqtlsn`, `dregg-onion`, `CapTP` ratchets) should not require manual game hops *at all*. `AuroraOwl` embeds the 2023–Nov 2026 **`Owl` / `OwlC` / `Signal-Owl` / `IPDL`** discipline directly as a constructive Lean 4.37+ typechecker and `M_0 → K → L_SkewRig` compiler over `AuroraCore`.

### 3.1 Closing All Four Gaps of Standalone `Owl` / `OwlC` / `Signal-Owl` / `VCVio`

| Architectural Axis | Standalone `Owl` / `OwlC` / `Signal-Owl` (2023–Nov 2026) | `VCVio` / `CatCrypt` (2026) | `AuroraOwl` in Lean 4.37+ over `AuroraCore` (`(L ⇄ K) < M_0 < G`) |
|---|---|---|---|
| **1. Security Bound & Quantum Model** | Asymptotic `negl(λ)` only (`CB = No` in `Owl` Fig. 1); classical ROM & Gap-DH on-paper soundness. | Concrete bounds, but manual per-protocol SSP game-hops; classical Mathlib `PMF` (`Classical.choice`). | **Automatic Concrete Rational + `[CDHZ25]` QROM Advantage Synthesis:** Typing derivation elaborates directly to a machine-checked `AuroraProb` + `Qsag/Oracle` UC 3-cell outputting exact $\epsilon(Q) \in \mathbb{Q}_{\ge 0}$ and content-hashed `AuroraCAM` assumption cone $\mathcal{A}_{\text{cone}}$ (`0 Classical.choice`). |
| **2. SMT / CHC Solver TCB** | Trusts ~7.3 KLOC Haskell + Z3 SMT + Z3 Spacer CHC solver in TCB. | Lean 4 kernel (`0` SMT trust), but manual interactive proofs. | **Zero-SMT TCB via Kernel `CertCut` Judges:** External Z3/Spacer search is 100% untrusted, emitting `R_lrat_rup` (bitvector/pattern disjointness), `R_farkas` (ratchet index inequalities), and `R_horn_ind` (`Dsig/Horn` inductive invariants for FS/PCS queries) checked in `< 10 ms`. |
| **3. Reduction Runtime & Codegen Constant-Time** | `OwlC` trusts `owl_spec!` `ITree` macro, uses `Arc`-counted `PublicBuf`, and compiles via stock `rustc` (no assembly timing guarantee!). | `VCVio` counts oracle calls without bounding local reduction runtime; no native constant-time codegen. | **End-to-End `K → L_SkewRig → SydTv / IsaCt` Closure:** `L_SkewRig` WCET/cost-monoid grades bound reduction runtime explicitly; `SkewRig` `{uniq, omega, lin}` eliminates `Arc` RC; compiled binaries are verified constant-time at **machine-code & RTL level** (`Qsag/Machine/IsaCt` + architectural `DIT = 1` hardware execution). |
| **4. Corruption Lattice & Key Erasure** | Pairwise static party labels; one-time KEM deletion tracked only at abstract type level. | Manual heap state invariants. | **`(t, N)` Quorum Labels + Physical FIP Overwrite + Temporal Declassification:** Native `(t, N)` threshold joins $\bigsqcup_{|T|=t+1} \bigsqcap_{s \in T} [\mathsf{seat}_s]$ (with operator/vendor diversity $\mathcal{C}_{(t,N)}$), physical in-place zeroization via `uniq` `reuse`, and phase-gated `ℓ @ phase` key opening! |

### 3.2 The `AuroraOwl` Type System, Recursive KDF Scopes, and Concrete UC Elaboration

An `AuroraOwl` specification in Lean 4.37+ declares:
1. **Localities, `(t, N)` Quorums, and Recursive Indexed Name Hierarchies ($\Sigma$):**
   Base and derived names carry indexed name kinds parameterized by party/device indices $p$, session IDs $s$, and unary well-founded ratchet step indices $i, j \in \mathbb{N}$ (`Signal-Owl` §3.1):
   $$\mathsf{NameKind} \;::=\; \mathsf{nonce}\;\ell_{\text{len}} \;\mid\; \mathsf{aeadKey}\;\tau \;\mid\; \mathsf{kemKey}_q\;\tau \;(q \in \{\mathsf{many}, \mathsf{lin\_!}\}) \;\mid\; \mathsf{sigKey}\;\tau \;\mid\; \mathsf{kdfKey}\;\mathcal{S} \;\mid\; \mathsf{threshShare}_{(t, N, \mathcal{C})}\;\tau \;\mid\; \mathsf{zkCommit}\;R_{\text{rel}}$$
   Information-flow labels $\ell \in \mathcal{L}(\Sigma)$ form a distributive lattice generated by atomic `[n]` and temporal `[n @ phase]`, ordered by cryptographic disclosure $\sqsubseteq$:
   - `n : aeadKey τ` induces $\lceil \tau \rceil \sqsubseteq [n]$;
   - `K : kemKey_q t` spawns existential encapsulation names `KEMName⟨K, idx⟩` with $\forall \mathit{idx},\; [\mathsf{KEMName}\langle K, \mathit{idx}\rangle] \sqsubseteq [K]$;
   - `(t, N)` threshold secret `S` split into shares `sh_1 .. sh_N` induces the **monotone quorum join** $[S] \equiv \bigsqcup_{T \subseteq \{1..N\},\, |T| = t + 1} \bigsqcap_{u \in T} [\mathsf{sh}_u]$, so corrupting any $\le t$ diverse seats leaves $[S] \not\sqsubseteq \ell_{\mathcal{A}}$!
2. **Scoped Compositional KDF / Sponge Rules (`kdf_scope`):**
   Following `Signal-Owl` (`ePrint 2026/3014` §3.1) adapted to our Keccak/TurboSHAKE duplex sponges (`Qsag/Oracle/SpongeTwoWayIndifferentiability`), each `kdf_scope S` declares disjoint `(salt, ikm, info_tag)` rules—including recursive ratchet chains `rec kdf⟨i⟩`:
   - *Domain Disjointness Gate:* At `kdf_scope` elaboration time, `AuroraOwl` emits an `R_lrat_rup` / `GIDesc` prefix-free tag proof that no two rules in `S` can ever serialize colliding `(salt, ikm, info_tag)` tuples.
   - *Applicability & Dual-PRF / QROM Idealization:* Whenever **either** `sec(salt)` **or** `sec(ikm)` holds under $\ell_{\mathcal{A}}$, `KDF⟨out_name⟩(salt, ikm, info)` checks at singleton type `Name(out_name)` and accrues $\epsilon_{\text{DualPRF/QROM}}(Q_{\text{ro}}, Q_{\text{kdf}})$ along the topological idealization DAG; otherwise it degrades safely to `Data⟨adv⟩`.
3. **Constructive Concrete-Bound Soundness Theorem (`auroraOwl_uc_sound`, `0 Classical.choice`):**
   Well-foundedness of $\Sigma$ (acyclic base dependencies + strictly decreasing unary ratchet indices $i' < \mathsf{succ}(i')$, bounded at runtime by the distinguisher's query budget $Q_{\text{kdf}}$) defines a finite topological idealization sequence $\Sigma_0 \to \Sigma_1 \to \dots \to \Sigma_M$ ($M \le |\Sigma_{\text{base}}| + Q_{\text{sess}} \cdot Q_{\text{kdf}}$). Each typed primitive rule in `AuroraOwl` carries its **verified local `AuroraProb` 3-cell handler replacement** (`ENC-n` $\mapsto$ IND-CPA + INT-CTXT table replacement; `KEM-n` $\mapsto$ `ML-KEM-1024` IND-CCA + SH-CR; `KDF-n` $\mapsto$ `TurboSHAKE256` QROM/Dual-PRF; `ZK-n` $\mapsto$ `SplitRed` + `AuroraProb` HVZK). Folding `ProbPkg.link_congr` across the polarized `K`-module cut ([Foundations 05 §2.4](../foundations/05-uc-agility-evolution-and-open-world.md)) yields:
   $$\Sigma; \mathcal{T}; \ell_{\mathcal{A}} \vdash_{\mathsf{Owl}} \Pi : \{\tau_p\}_{p \in \mathsf{Parties}} \;\;\Longrightarrow\;\; \Pi_{\text{real}} \;\Longrightarrow^{\text{UC}}_{\big(\sum_{m=1}^{M} \epsilon_m(Q),\;\; \bigcup_{m=1}^M \mathcal{A}_m,\;\; \mathcal{C}_{(t, N)}\big)}\; \mathcal{S}_{\Sigma, \ell_{\mathcal{A}}} \circ \mathcal{F}_{\text{ideal}}(\Sigma, \{\tau_p\})$$
   **automatically synthesizing the concrete simulator $\mathcal{S}_{\Sigma, \ell_{\mathcal{A}}}$, exact rational QROM advantage $\epsilon(Q)$, WCET reduction overhead, and `AuroraCAM` assumption cone $\mathcal{A}_{\text{cone}}$ as a kernel-checked Lean 4 theorem!**
4. **Native `K → L_SkewRig` Lowering & Certified Horn Modal Queries (`□` / `♦`):**
   - **Zero `ITree` Macro / Zero `rustc` Gap:** An `AuroraOwl` procedure elaborates directly to a polarized `K`-process over linear channel coterms and lowers to `L_SkewRig` where `Data⟨adv⟩` is `omega`/`uniq` `ByteSlice[Pub]` and secret values have `Secrecy` coeffect `Hid` (`ByteSlice[Hid]`, zero `Arc` reference counts!). Branching or serializing onto the wire requires `Pub`; converting `Hid → Pub` requires an explicit **`DeclassCert (Σ ⊢ τ ⊑ ℓ_A)`** synthesized by the `AuroraOwl` typechecker. Post-codegen, `SydTv` + `Qsag/Machine/IsaCt` verify instruction-trace and memory-address leakage independence on the emitted ELF / sBPF / RTL!
   - **Zero-Spacer Certified FS & PCS Queries:** For any compromise query $\Box(\bigwedge_j \ell_j \Rightarrow \mathsf{sec}(n))$, `AuroraOwl` computes the extremal scenario $S_{\max}$ (`Signal-Owl` §4.3), runs an untrusted Horn solver over the `known(·)` deduction clauses of $\Sigma$, and checks the resulting inductive Horn non-derivability certificate **and** its paired $\Diamond(\bigwedge_j \ell_j)$ non-vacuity witness inside Lean 4 via `Dsig.Horn.checkInductiveCert` + `R_farkas` (`0` Z3 Spacer in TCB!).

### 3.3 Four Flagship `dwwn` Protocol Proofs Collapsed to Millisecond Typechecking

#### 1. `CapTP` / `DragonsNet` Pure-PQ Triple Ratchet (`ML-KEM-1024` + `TurboSHAKE256` `SPQR`)
Adapting `Signal-Owl`'s November 2026 `PQXDH` + `SPQR` model to pure post-quantum `Lair`-to-`Lair` `CapTP` channels:
```lean
aurora_owl_scope CapTpRatchet⟨s⟩ where
  locality InitLair⟨p⟩, RespLair⟨q⟩
  name ikA : kemKey_many (kdfKey CapTpRatchet) @ InitLair⟨p⟩
  name ikB, spkB : kemKey_many (kdfKey CapTpRatchet) @ RespLair⟨q⟩
  name opkB : kemKey_lin! (kdfKey CapTpRatchet) @ RespLair⟨q⟩        -- 1-time KEM enforced by `lin_!`
  name ephKem⟨i⟩ : kemKey_lin! (kdfKey CapTpRatchet) @ (if i % 2 == 0 then RespLair⟨q⟩ else InitLair⟨p⟩)

  kdf Handshake : ε, (kem_ss ikB ++ kem_ss spkB ++ kem_ss opkB), TAG_CAPTP_INIT
    → rkInit : kdfKey ++ pqrSeed : kdfKey
  rec kdf⟨i⟩ RootStep⟨i⟩
    | 0       : rkInit,   kem_ss (ephKem⟨0⟩), TAG_CAPTP_ROOT
    | succ i' : rk⟨i'⟩,   kem_ss (ephKem⟨i⟩), TAG_CAPTP_ROOT
    → rk⟨i⟩ : kdfKey ++ ckInit⟨i⟩ : kdfKey
  rec kdf⟨j⟩ MsgStep⟨i, j⟩
    | 0       : ckInit⟨i⟩, spqrKey⟨i⟩, TAG_CAPTP_MSG
    | succ j' : ck⟨i, j'⟩, spqrKey⟨i⟩, TAG_CAPTP_MSG
    → ck⟨i, j⟩ :^uniq kdfKey ++ mk⟨i, j⟩ :^lin! aeadKey (Name (capPayload⟨i, j⟩))

  -- Checked in < 25 ms via certified `Dsig/Horn` + `R_farkas` + paired `♦` non-vacuity witness:
  query forward_secrecy⟨i, j⟩ :
    □ (¬stolen ikB ∧ ¬stolen spkB ∧ (∀ r ≤ i, ¬stolen rk⟨r⟩) ∧ (∀ m < j, ¬stolen ck⟨i, m⟩) ∧ ¬stolen mk⟨i, j⟩
       ⇒ sec mk⟨i, j⟩)
  query post_compromise_healing⟨h, i, j⟩ :
    □ (h ≤ i ∧ ¬stolen ephKem⟨h⟩ ∧ (∀ r, h ≤ r < i → ¬stolen rk⟨r⟩) ∧ (∀ m < j, ¬stolen ck⟨i, m⟩) ∧ ¬stolen mk⟨i, j⟩
       ⇒ sec mk⟨i, j⟩)
```
Because `ck⟨i, j'⟩ :^uniq kdfKey` is consumed by `MsgStep` via `SkewRig` `reuse`, the compiled `L_SkewRig` library **physically overwrites `ck⟨i, j'⟩` in place** when stepping to `ck⟨i, j⟩`—connecting abstract `Owl` forward secrecy to physical RAM erasure!

#### 2. `pqtlsn` Mode 2: `(t, N)` Commit-Ciphertext-Then-Open-$K_{\text{server}}$ via Phase-Indexed Declassification
Standard `Owl` cannot typecheck `pqtlsn` Mode 2 ([Protocols 01 §3](../protocols-and-roadmap/01-authmesh-dreggfi-and-onion.md)) because the `(t, N)` notary cohort holds $K_{\text{server}}$ secret during streaming TLS reception (`Phase.Active`), signs the frozen transcript digest $H(\mathsf{req\_ct}, C_0 \dots C_m)$ after `Connection: close`, and **then reveals $K_{\text{server}}$** to the client for local $O(1)$-MPC zkTLS proving (`Phase.Closed`). `AuroraOwl` types this cleanly via **phase-monotonic labels** (`[K_server @ Active] ⋢ ℓ_A`, `[K_server @ Closed] ⊑ ℓ_A`) gated by a linear `BeltLatch` phase-transition token:
$$\mathsf{closeAndSignTranscript} \;:\; \mathsf{StreamActive}(s) \otimes \mathsf{CipherLog}(C_0..C_m) \;\multimap\; \mathsf{ThreshSig}_{(t,N)}(H_{\text{tr}}) \otimes \mathsf{PhaseToken}(s, \mathsf{Closed})$$
$$\mathsf{revealServerKey} \;:\; \mathsf{PhaseToken}(s, \mathsf{Closed}) \otimes \mathsf{Name}(K_{\text{server}}) \;\multimap\; \mathsf{Data}\langle\mathsf{adv}\rangle$$
Meanwhile, `RequestSplit::KeyUpdate` derives `K_client_oauth` in a disjoint `kdf_scope` branch with `[K_client_oauth @ Closed] ⋢ ℓ_A`, proving automatically that revealing $K_{\text{server}}$ after transcript freeze leaks **zero bits** of the redacted `Authorization: Bearer` header!

#### 3. `dregg-onion` (`180 B` Triangular-Affine `POLYVAL` SURBs) & 4. `Authmesh` (`DRGWIBE1` + `DRGBLE1`)
- In `dregg-onion`, each hop's ephemeral encapsulation secret `KEMName⟨Hop_r, idx⟩` derives `(k_stream_r, k_polyval_r)` in a hop-isolated `kdf_scope`, while SURB reply descriptors carry `lin_!` + `ReplayWindowTable` refinement; a 4-line `□` query certifies circuit unlinkability whenever **at least one** hop $r$ satisfies `¬stolen(Hop_r)`.
- In `Authmesh` `ThresholdWitnessKem` and `CuckooRbe`, `AuroraOwl`'s `zkCommit` refinement type `ct : WibeCt { ZkVerified Π_wf ct }` and `Secrecy` coeffect `Hid` turn the two nastiest historical protocol bugs—omitting the shortness proof $\Pi_{\text{wf}}$ (chosen-$U$ inner-product key-recovery oracle!) and feeding secret `k_note` into an unblinded `LatticeFold` projection—into **immediate millisecond type errors**!

---

## 4. Lean 4.37+ Implementation Blueprint & `#assert_no_scar` Retirement Gate

| Lean 4.37+ Module Family | Est. LoC | Role & Zero-Axiom Guarantee |
|---|---:|---|
| `AuroraProb.Core.{FinSubProb, LipAlloc, ProbResORA}` | ~650 | Constructive `FinProb_ℚ` LIP category, lazy `Alloc` presheaf monad, `ProbRes M` ORA (`UmemPcm` + `SkewRig` + `↯(ε)`), RNR `(Φ ; Δ)` core equivalence. |
| `AuroraProb.Logic.{JointCond, PfpUpdate, OutcomeRefute, Algebra}` | ~700 | `Bluebell` $\mathbf{C}_\mu$ + derived `pRHL` $\lfloor R \rfloor_\varepsilon$, `Amaryllis` PFP `\|⇛` (`c_wp_swap`), `pcOL` cokernel refutation rules, `unif_otp_frame` & `unif_surj_linear_split`. |
| `AuroraProb.Tactic.ProbWander` | ~450 | `Iris-Lean` `wander` extension (`step_sample`, `isplit_linear`, `iotp_rewrite`, `icond`, `ierr_split`) + `grind` side-condition dispatch (`< 50 ms` per proof). |
| `AuroraOwl.{Syntax, FlowLattice, KdfScope, CertQueries, UcElab}` | ~1,400 | `aurora_owl_scope` DSL, `(t, N)` quorum & `ℓ @ phase` lattice, `R_lrat_rup`/`R_farkas`/`R_horn_ind` `CertCut` bridges, automatic UC 3-cell + $\epsilon(Q)$ + `L_SkewRig` elaborator. |

Every module in `AuroraProb` and `AuroraOwl` is gated at the bottom of its root file by `Qsag.Tactic.CathedralKit` (`0 Classical.choice`, `0` legacy global-tape scars):

```lean
#verify_constructive
  AuroraProb.Algebra.unif_otp_frame
  AuroraProb.Algebra.unif_surj_linear_split
  AuroraProb.Hvzk.uniform_whole_proof_hvzk
  AuroraOwl.Soundness.auroraOwl_uc_sound

#assert_no_scar Dsig.Prelude.ProbabilisticRelationalHoare.finProdJoin in
  AuroraProb.Hvzk.uniform_whole_proof_hvzk
  AuroraOwl.Soundness.auroraOwl_uc_sound
```

**Net Compression Across `dwwn`:** ~3,200 lines of foundational, `0 Classical.choice` Lean 4.37+ infrastructure (`AuroraProb` + `AuroraOwl`) retires **60,000+ lines** of manual `Fin card` `qsum_perm_invariant` tape bijections, bespoke HVZK `MaskTape` shifts, and handwritten multi-game protocol reductions—turning week-long cryptographic proof campaigns into 5-line bunched frame scripts and `< 50 ms` certified typechecks that compile straight down to `IsaCt`-verified machine code.
