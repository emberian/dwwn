# 06 — OPLSS Hypermechanization & The Sovereign Lean 4.37+ Monorepo

**Position in stack:** Meta-proof automation, multi-party protocol synthesis, zero-script systems verification, and unified monorepo/toolchain architecture (`L1e`). Eliminates ~450,000+ lines of manual de Bruijn Kripke relations, `Fin n` random-tape bijections, per-role state machines, and weakest-precondition scripts across our ancestor repositories.  
**Connects to:** [01 — Polarized Adjoint Core](01-polarized-adjoint-core.md) · [02 — SkewRig & Bunched Contexts](02-skewrig-fip-and-memory.md) · [05 — UC, Agility & Evolution](05-uc-agility-evolution-and-open-world.md) · [Archaeology 10 — Anti-Collage Audit](../archaeology/10-anti-collage-and-generalization-audit.md) · [Archaeology 11 — `AuroraSOGAT` & STC](../archaeology/11-sogats-stc-and-declarative-metatheory.md) · [Archaeology 12 — `AuroraProb` & `AuroraOwl`](../archaeology/12-probabilistic-bunched-logic-and-owl-crypto.md) · [Archaeology 13 — `AuroraChoreo` & Late-2026 ZK](../archaeology/13-choreographic-epp-and-late2026-zk-frontier.md) · [Archaeology 14 — `AuroraLithium`, `AuroraDimSum` & `SlottedEgglog`](../archaeology/14-lithium-dimsum-egglog-systems-automation.md)

---

## 1. Locked Host Decision (`2026-12-19`) & Sovereign Lean 4.37+ Monorepo Strategy

> `"I think we'll stick to lean for this development, then."` — Ember (`2026-12-19`)

Rather than pivoting to Isabelle/HOL (losing dependent types and `.olean` multi-agent cache sharing) or yak-shaving a standalone human proof-assistant ecosystem to replace Lean 4, `dwwn` is developed **permanently inside Lean 4.37+** as **one unified monorepo** with **one `lean-toolchain` and one root `lakefile.lean`**:

### 1.1 Why One Sovereign Monorepo + Surgical `emberian/*` Forks Changes Velocity by an Order of Magnitude

Across previous work, 15+ repositories sat isolated on incompatible toolchains (`4.30` through `4.37.0-rc2`) and 20+ separate `lakefile`s—preventing `dregg-winter-workshop` from importing `Obend.Tactic.DataRefinement`, `DisplayedSelf.FIP.SkewRig`, `LeanAuditKit`, or `ArkLib.Interactive.Choreo`.

1. **Lean 4.37+ Native `module` Opacity + Optional Surgical `emberian/lean4` Toolchain:**
   - Lean 4.37+'s `module` / `public section` / `@[expose]` discipline seals definition bodies across modules by default, preventing accidental cross-module `isDefEq` unfolding blowups and body-edit `.olean` invalidation cascades.
   - Maintaining a clean, rebase-friendly **`emberian/lean4` toolchain fork** (tracking upstream `v4.37+`, alongside `emberian/seL4`, `emberian/sail-riscv-lean`, and `emberian/jaune`) gives us full sovereignty to add fast-fail per-declaration unfolding budgets + unfolded-symbol trace logging, `@[runtime_free]` unboxed multi-word struct/slice C emission in `lean -c`, and kernel-level `#assert_no_scar` (`0 Classical.choice` / `0 sorryAx`) gates without waiting on upstream priorities.
2. **Vendored & Choice-Scrubbed Upstream/Internal Crown Jewels Under One Warm `.lake/build` Cache:**
   - **`Aurora.Core` & `Aurora.Metatheory`:** Merged `displayed-self` (`SkewRig`, `GIDesc`, `Orn₀`, `DerivativeFIP`, `CreditStore`, `Telescope`, unmerged `LevitationSelf` & `leanquote`) + 12-operator `AuroraSOGAT` + `AuroraPoly` `CaTT` $(\omega, \omega)$-polygraphs.
   - **`Aurora.Hypermech`:** `Obend.{DataRefinement, ExprCAM, ClairvoyantBook, Genealogy, Slot, SupportSheaf}` + `Qsag.Tactic.CathedralKit` + `AuroraProb` + `AuroraOwl` + `AuroraLithium`/`AuroraIslaris` + `AuroraDimSum` + `SlottedEgglog` + `turchin` (template-free 2nd-Futamura self-applicable supercompiler).
   - **`Aurora.Proof` (`0` Mathlib/`ENNReal` on Executable Paths):** Our `ArkLib` `Interactive/Choreo` + `Sumcheck/{Codec, ZeroCheckGruen}` + `CWYZ26` `AffineCombiner` core merged with `Mech` (`arXiv:2607.15174`) `FinFun` `⊔`-merge over `0-choice` `Qsag.{Oracle, Coding}` + `MBP` + 4 parametric algebraic families ($\mathcal{A}_{\mathrm{Bin}}, \mathcal{A}_{\mathrm{Prime}}, \mathcal{A}_{\mathrm{Cyclo}}, \mathcal{A}_{\mathrm{GR}}$).
   - **`Aurora.Machine`:** Aligned `emberian/sail-riscv-lean`, `ar-lean-svm` + `lean-svm-jit` + `trjitt`, `emberian/jaune`, `Qsag.Machine`, and PDK-agnostic `SiliconEquiv` + MLIR `CIRCT` + `Fabulous.Readback` + `IntervalCheck`.
   - **`Aurora.OS` & `Aurora.Protocol`:** `SemVm` + 12-region `ZkAurora` + `< 150 KB` `aurorac-micro` runtime checker + `HolMeta` OpenTheory bridge, 16-ary `Codeword-IS-Storage` `Umem`, `seL4` MCS/`LionsOS`/`sDDF` blades, `PosixCrashWal` / NVMe ZNS, `Grove` + $\lambda_{\text{Widget}}$ + `Verso`/`SubVerso`, `Authmesh`, shielded vaults, 3-gear zkML, RNS Matrix-FHE, and `CommonsMind`.
   - **CI Assurance Gates:** `SourceGate` + `lean-audit-kit` (static LCNF allocation/retained-ref analyzer, kernel-replay profiler, cross-module twin detector) + `lean-transport` (automated `.olean` link-farm proof repair across representation changes) + standalone Rust `nanoda` & `aurorachk` dual-kernel checkers.

---

## 2. The Five OPLSS Hypermechanization Engines

| Manual Proof Mountain | Legacy Cost | `dwwn` Lean 4.37+ Engine | Compressed Footprint |
|---|---:|---|---:|
| **1. Core Type-Theory Metatheory** (`OpenNorm`, `Preservation`, `CheckerComplete`) | `25,600` LoC (`displayed-self`) | **`AuroraSOGAT`** (`PMP` strictified CwF + Internal Sconing + Directed Multimodal STC + Slattery–Sterling `BiElabSOGAT`) | **`~1,350` LoC (`19×`)** |
| **2. HVZK, Hybrid & UC Crypto Proofs** (`finProdJoin`, `MaskTape`, game-hops) | `73,500+` LoC (`qsag` + `dsig-v2`) | **`AuroraProb`** (`FinProb_ℚ` LIP `Alloc` + `Amaryllis` + `Bluebell` $\mathbf{C}_\mu$ + `Eris` `↯(ε)` on `Iris-Lean`) + **`AuroraOwl`** (`Signal-Owl` + QROM + `CertCut`s) | **`~3,200` LoC engine; `5`-line HVZK proofs** |
| **3. Multi-Party & Multi-Phase State Machines** (`ThresholdMpc`, `CoReceipt`, `CapTP`, `pqtlsn`) | `30,000+` LoC per-role glue | **`AuroraChoreo`** (`ArkLib/Choreo` zero-cast `toPublic` + `Mech` `FinFun` `⊔`-merge `EPP` + `freezeCutDA` + `OpenPermit`) | **1 choreography $\to$ all roles + 6-target receiver + UC/RBR** |
| **4. Imperative Systems, Crash-WAL & Binary TV** (`PosixCrashWal`, `dragons-net`, `fn`, `SydTv`) | `290,000+` LoC WP/stobj/TV scripts | **`AuroraLithium`** (`(Φ ; Δ) ≅ Lithium` + `Quiver` abduction + 6-cut 512B-tear `WPC` + `RefinedProsa` `WCET`) + **`AuroraIslaris`** (`0 Isla` TCB) | **`> 100×` reduction (`0` manual WP scripts)** |
| **5. Multi-Language Linking & Supercompilation** (10 substrates; split lattices vs. EqSat) | $O(N^2)$ bridges + `17,000` LoC passes | **`AuroraDimSum`** (choice-free `BiCTree` in Mode $K$ + `RobustDimSum` back-translation) + **`SlottedEgglog` $\times$ `turchin`** (`SlottedCert3`) | **`O(N)` wrappers (~600 LoC) + `< 2 ms` cert replay** |

### 2.1 `AuroraSOGAT`: Context-Free Metatheory & Classical Adjoint Duality ([Archaeology 11](../archaeology/11-sogats-stc-and-declarative-metatheory.md))
- **Kaposi–Pujet `PMP` Strictification (`ICFP 2025`):** Exploits Lean 4's native constructive `Quot` + `Prop` UIP so substitution functoriality $t[\gamma \circ \delta] \equiv t[\gamma][\delta]$ holds **definitionally by `rfl`** (`0` `Eq.rec` transport hell).
- **Day Convolution on $\mathbf{PSh}(\mathcal{B}_L)$ + Wood's $\mathbf{F} \dashv \mathbf{G}$:** Models `(Φ ; Δ)` via 3-index `Split_Φ(Δ; Δ₁, Δ₂) : Prop` (`0` cast cascades, $O(|e|)$ deterministic support projection) and derives `SkewRig.closure_lock` ($\omega \cdot \mathsf{uniq} = \bot$) directly from the right adjoint $\mathbf{G}$.
- **Hăvărneanu `CAL` Involution & Polarized `K` Bi-Orthogonality:** Resolves self-dual linear indexing via Theocharis–Brady (`arXiv:2605.00655`) `Erased` phase isomorphism, formalizes co-dependent types as **Dependent Par** $\bigparr_{\alpha : A^-} B^-(\hat{\alpha})$ and **Dependent Subtractive Holes** $A^+ \setminus_{\alpha : B^-} C^+(\hat{\alpha})$, eliminates Lafont's critical pair ($\mu$-priority in CBV `+`, $\tilde{\mu}$-priority in CBN `-`), and discharges canonicity, open normalization, `TT_P` unsealing, `CaTT` $(\omega, \omega)$-cell normalization, and turtle parametricity in three short Internal Scone inductions.

### 2.2 `AuroraProb` & `AuroraOwl`: Bunched Probabilistic Independence & Typechecked Crypto ([Archaeology 12](../archaeology/12-probabilistic-bunched-logic-and-owl-crypto.md))
- **`AuroraProb` (`0 Classical.choice`):** Replaces global `Fin n` tape division (`finProdJoin`) with rational cylinder spaces `FinProb_ℚ` + lazy `Alloc` presheaves (`Fibered Separation Logic` Nov 2026 `arXiv:2611.08685`), per-outcome `UmemPcm` resources (`Amaryllis` Jul 2026 `arXiv:2605.13765`), `Bluebell` joint conditioning $\mathbf{C}_\mu$, and `Eris` error credits `↯(ε)` atop `Iris-Lean`'s 27×-faster framing (`arXiv:2609.24252`)—collapsing whole-proof `UniformBinPcs` and `QuickSilver` HVZK to 5-line `pprob_wander` derivations.
- **`AuroraOwl`:** Upgrades `Signal-Owl` (Nov 2026 `ePrint 2026/3014`) with concrete rational `[CDHZ25]` QROM bounds, `(t, N)` quorum joins, phase-monotonic `ℓ @ phase` key opening (`pqtlsn` Mode 2), physical `SkewRig` `uniq` ratchet key zeroization, and zero-Z3 `Dsig.Horn`/`R_lrat_rup`/`R_farkas` `CertCut`s.

### 2.3 `AuroraChoreo`: Multi-Party Endpoint Projection (`EPP`) ([Archaeology 13](../archaeology/13-choreographic-epp-and-late2026-zk-frontier.md))
- Welds `ArkLib/Choreo` (zero-cast mode indexing + witness-erased `toPublic` + `[D21]` `(Codec, Rule)` / `ZeroCheckGruen`) with `Mech` (`arXiv:2607.15174`) computable `FinFun` full-merge `⊔`, `OpenPermit` linear pre-open barriers, and `freezeCutDA` asynchronous `@PublicDA` half-cut projection—synthesizing Prover, `(t, N)` Seats, offline `CoReceipt`s, 6-target `L_SkewRig` Receivers, and Ghost `RbrGhost`/UC reductions from **one** choreography.

### 2.4 `AuroraLithium`, `AuroraDimSum` & `SlottedEgglog` ([Archaeology 14](../archaeology/14-lithium-dimsum-egglog-systems-automation.md))
- **`AuroraLithium` & `AuroraIslaris`:** Exploits `(Φ ; Δ) ≅ Lithium` (16-ary `PrefixUmem` nibble `SpatialKey`s) for zero-backtracking `evalLi` verification, `Quiver` frame abduction, 6-cut 512B-tear `WPC` crash verification, `RefinedProsa` `WCET` accounting, and zero-`Isla`-TCB machine-code verification across x86-64/Arm64/RV64/sBPF/EVM/SPIR-V (`bv_decide` LRAT + `R_farkas` + `R_grobner` + `grind`).
- **`AuroraDimSum` (`BiCTree`):** Choice-free (`0 Axiom K`, `0 Classical.choice`), VOPR-executable angelic/demonic Choice Trees in Mode $K$ linking all 9 substrates in $O(N)$ wrappers with `RobustDimSum` (POPL 2026) hardware-compartment back-translation.
- **`SlottedEgglog` $\times$ `turchin`:** Slot-equivariant Datalog `:merge` lattices (`KnownBits`, `Interval`, `Norm < q/2`, `Secrecy`, `HankelMbp`, `GuiraudFlow`) unified with Wu & Sullivan (`arXiv:2609.03998v2`) flexible-arity `Bag`/`Set`/`BindBlock` slotted e-graphs and `turchin` metasystem driving outside the TCB, emitting `< 4 KB` `SlottedCert3` 3-cells checked in `< 2 ms`.
