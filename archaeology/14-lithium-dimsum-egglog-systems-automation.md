> **Historical Research & Design-Archaeology Log (`archaeology/01..17`):** This document preserves primary-source research and design-archaeology notes from Aurora's architectural synthesis. Where any proof-system selection, core calculus signature, or OS boundary differs from the finalized specification, [`ARCHITECTURE.md`](../ARCHITECTURE.md) and [`archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md`](18-proof-coldwater-dww-tricks-and-external-specs.md) are normative.

# 14 — Zero-Script Systems Verification (`AuroraLithium` / `AuroraIslaris`), Decentralized Multi-Language Semantics (`AuroraDimSum` / `BiCTree`), and Unified Lattice Equality Saturation (`SlottedEgglog`) in Lean 4.37+

**Position in stack:** Hypermechanization, zero-backtracking substructural & crash-Hoare proof synthesis, decentralized multi-substrate FFI/binary/RTL linking, and unified Datalog-plus-slotted-e-graph supercompilation (`L1a` / `L1b` / `L3a` / `L4a` / `L4c`).  
**Host Toolchain Anchor:** Lean 4.37+ (`module` opacity, `bv_decide` LRAT reflection, `grind`, reflected `AuroraCore` kernel & `< 150 KB` `aurorac-micro` / `ZkAurora` `CertCut` replay), honoring the locked architectural decision:
> **Implementation update · 2026-12-20.** [`lithium_sound`](../Aurora/Lithium/Verify.lean) proves a symbolic verifier for surface programs sound against `evalSem`, loops and parked continuations included. [`#aurora_refine`](../docs/SURFACE.md) accepts `auto_li` and named holes. Its [program obligations](../Aurora/Lithium/ProgRefine.lean) are triples about the same evaluator. Zero-script discharge remains open.

**Primary literature synthesized:** `RefinedC` / `Lithium` (Sammler et al., PLDI 2021) · `Islaris` (Sammler, Hammond, Lepigre, Campbell, Pichon-Pharabod, Dreyer, Garg, P. Sewell, PLDI 2022) · `CN` (Pulte, Makwana, T. Sewell, Memarian, P. Sewell, Krishnaswami, POPL 2023) · `DimSum` (Sammler, Spies, Song, D'Osualdo, Krebbers, Garg, Dreyer, POPL 2023) · `Choice Trees` (`CTrees`, Chappe, He, Henrio, Zakowski, Zdancewic, POPL 2023) · `Conditional Contextual Refinement` (`CCR`, Song et al., POPL 2023) · `egglog` (*Better Together*, Zhang, Wang, Flatt, Cao, Zucker, Rosenthal, Tatlock, Willsey, PLDI 2023) · `Melocoton` (Guéneau, Hostert, Spies, Sammler, Birkedal, Dreyer, OOPSLA 2023) · `RefinedRust` (Gäher, Sammler, Jung, Krebbers, Dreyer, PLDI 2024) · `Quiver` / `Argon` (Spies, Gäher, Sammler, Dreyer, PLDI 2024) · `Program Logics à la Carte` (Vistrup, Sammler, Jung, POPL 2025) · `Context-Dependent GITrees` (Stepanenko, Nardino, Frumin, Timany, Birkedal, ESOP 2025) · `Destabilizing Iris` (`Daenerys`, Spies, Mück, Zeng, Sammler, Lattuada, Müller, Dreyer, PLDI 2025) · `Slotted E-Graphs` (Schneider, Kœhler, Steuwer et al., PLDI 2025) · `RefinedProsa` (Bedarkar, Elbeheiry, Sammler, Gäher, Brandenburg, Dreyer, Garg, 2025) · `Perennial` / `GoJournal` (`wpc`, Chajed et al., SOSP 2019 / OSDI 2021) · `lean-egg` (Rossel, Schneider, Kœhler, Steuwer, Goens, POPL 2026) · `RobustDimSum` (*Endangered by the Language But Saved by the Compiler*, Mück, Georges, Dreyer, Garg, Sammler, POPL 2026) · `Folding an E-Graph in Pure egglog` (Ren & Bowers, `arXiv:2607.01249`, July 2026) · `Typed Flexible-Arity Slotted E-Graphs` (Wu & Sullivan, `arXiv:2609.03998v2`, Sept 2026) · Workshop Lean 4.36/4.37 Engines (`lean-audit-kit` `v4.37.0-rc2`, `lean-transport`, `turchin`, `lean-svm`, `lean-svm-jit`).  
**Connects to:** [Foundations 01: Core](../foundations/01-polarized-adjoint-core.md) · [Foundations 02: SkewRig & Bunched Contexts](../foundations/02-skewrig-fip-and-memory.md) · [Foundations 03: Staging & Supercompile](../foundations/03-staging-nbe-and-supercompile.md) · [Foundations 05: UC & Open World](../foundations/05-uc-agility-evolution-and-open-world.md) · [Machines 01: ISA Lifters & Binary TV](../machines-and-silicon/01-isa-lifting-and-binary-tv.md) · [Machines 03: TigerStyle & Rack](../machines-and-silicon/03-tigerstyle-storage-transports-and-rack.md) · [Semantic OS 01: SemVm & ZkAurora](../semantic-os/01-panzk-semvm-and-zklean.md) · [Archaeology 02: Bunched `Γ = Umem`](02-displayed-self-fip-functorial-mixins.md) · [Archaeology 08: Polygraphs & Guiraud Heat](08-polygraphic-3cells-and-cut-elimination.md) · [Archaeology 09: `fn` & Storage/Rack](09-fn-verified-tigerstyle-storage-network-rack.md)

---

## 1. Diagnosis: The Three Manual Proof Mountains & the Late-2026 Verification Frontier

### 1.1 Quantitative Audit of Manual Proof Burden Across Ancestor Workspaces

While `AuroraCore`'s 12-operator binding spine (`ABT(KernelOp)`) and two-zone bunched contexts $(\Phi \mathbin{;} \Delta)$ eliminate type-theoretic duplication, inspecting our ancestor repositories exposes **`300,700+` handwritten lines of verification glue** concentrated in three recurring bottlenecks:

| Bottleneck Family | Measured Ancestor Footprint | Root Cause of Manual Proof Bloat |
|---|---|---|
| **Mountain 4A: Manual WP, Frame Matrices & Crash-Hoare Slogs** | **`qsag/Exec/PosixCrashWal`** (`7` files = `10,891` LoC) + `TwoSlotHwmCrashModel.lean` (`1,187` LoC); **`dragons-net/lean`** (`142,510` LoC incl. `AnalyzerSound` `2,154` LoC, `Preservation` `2,094` LoC, `Lifecycle`/`JournalCrash`); **`fn`** (`201` ACL2 books = `~91,000` LoC across `57` child stobjs + `18,800` handwritten Lean LoC in `fn/meta/`); **`panzk/Bushel`** (`66` files = `48,864` LoC incl. `UmemPcm` `2,694` LoC, `Spec` `1,965` LoC, `RefinementContract` `1,303` LoC); **`Qsag/Machine/SydTv.lean`** (`2,931` LoC for **5** `.rlib` kernels). | **1.** Stepping sequential monadic/syscall paths via manual equation rewrites (`rw [openExisting.public_eq_1]; rw [h1]; dsimp only ...` — 30–50 lines per straight-line branch). **2.** Manual crash-prefix case splits (checking torn 512 B sectors, unsynced parent directories, and sticky post-`EIO` `untrust` flags by hand instead of an automated `WPC` crash modality). **3.** Quadratic stobj frame tables (`fn2-<table>-preserves`), where tracking obligations in an unproved side registry (`defthm-owed`) let a 1-turn durability counterexample (`319620bed`) and a readonly checkpoint bug (`81d1db0b7`) survive until audit. |
| **Mountain 4B / 5A: $N^2$ Monolithic Cross-Language & FFI Seams** | **10 execution substrates:** `AuroraCore` $L \leftrightarrows K$, C99, CakeML `Pancake` / HOL4 `OpenTheory`, post-`rustc` x86-64/AArch64 `.rlib` SIMD (`dwwn-accel`), Sail RV64IMAC+H / Armv8-A, `trjitt` `SBPFv3`, `Jaune` Cancun EVM, `SemVm` books, SystemVerilog / MLIR `CIRCT` RTL (`Caliptra 2.0/Darjeeling`-class RoTs + open-PDK MPW testbeds), Vulkan SPIR-V SIMT (`.spv`), and `SysIo` VOPR fault simulation. | Every cross-substrate boundary used a bespoke closed-world adapter: CakeML's compiler theorem covered only non-returning `main` (leaving `export fun` drivers outside the proof where ARMv8/RISC-V callee-saved bugs struck in `dragons-net` Decision 0002); `fn` exported only `58/263` untyped S-expression roots while trusting raw SBCL `:exec` + C FFI; and `SydTv.lean` modeled Rust `n == 0` early-return wrappers as handwritten Lean `*GuardedRun` branches rather than linking the compiled Rust caller ELF to the inner SIMD symbol. |
| **Mountain 5B: Disconnected Abstract Interpretation vs. Slotted E-Graphs** | **`Dsig/Compiler/SlottedEgraph.lean`** (`3,320` LoC) vs. **`RvLift/Arx/Lift.lean`** (`KnownBitsMask × LazyConstOffset`) vs. **`SkewRig` Coeffect Checkers** (`NormBound`, `Secrecy`, `Tropical` FHE noise) vs. **`MBP` Hankel Canon**. | `SlottedEgraph.lean` validates syntactic ring/mux rewrites (`checkEqSatCert`) and blocks unsound dead-`γ` `lutQuery` hoisting (`slottedLutSafe`), **but carries zero semantic lattice analyses**. Rewrites gated on `KnownBits`, range bounds, `Ring71` norm `< q/2`, or Guiraud's current-and-heat potential cannot fire inside saturation, nor can newly discovered equalities sharpen abstract domains. |

### 1.2 The Late-2026 Formal Verification Landscape (October–Dec 2026 Grounding)

Surveying the live October–Dec 2026 research and industrial verification ecosystem inside and around Lean 4.37+ clarifies exactly which techniques solve these three mountains—and which traps `dwwn` must avoid:

1. **Lean 4 Rust & C Verification Toolchains (`Anneal`, `Keal`, `Aeneas`, `Verus`, `refinedc-lean`, `Verified pKVM`):**
   - **Google `Anneal` (released Dec 9, 2026; `0.2.0-alpha` Stage 0)** and **`QED-it/keal` (Dec 12, 2026)** translate Rust MIR control-flow graphs into Lean 4 semantics to prove UB-freedom and functional contracts. Yet `Anneal`'s Stage-0 threat model candidly highlights the MIR-translation ceiling: it currently covers a pointer-free scalar subset without returning calls on `x86_64-unknown-linux-gnu`, executes `rustc`, `build.rs`, and proc-macros outside the Lean sandbox, **trusts `LLVM` machine-code generation**, and **axiomatizes inline assembly and FFI in the TCB**.
   - **`Aeneas` (`arXiv:2609.15648`, Sept–Dec 2026)** scales pure safe Rust-to-Lean functional translation for cryptographic code, but rejects `unsafe` SIMD intrinsics (`GFNI`, `VPCLMULQDQ`, `PMULL`), breaks across `rustc` nightly MIR changes, has no microarchitectural `StepObs` constant-time leakage model, and likewise trusts `LLVM`.
   - **`Verus` (`0.0.0-2026-11`; Will Crichton's Dec 3, 2026 `verus-lean-bitset` comparison against Lean `v4.37.0-rc1` `Vector.modify`)** and **`CN` + `Islaris` in `Verified pKVM` (Sewell, Krishnaswami, Pulte et al., ARIA Safeguarded AI flagship presented Dec 19, 2026 at NII Tokyo)** demonstrate that **substructural ownership types + predictable goal-directed VC generation + SMT bitvector/integer decision procedures** eliminate manual index and framing scripts—*provided* we do not inherit Verus/CN's unverified Z3 + VCGen TCB!
   - **Foundational Bridging (`Lithium` $\to$ `Quiver` PLDI 2024 $\to$ `Daenerys` PLDI 2025 $\to$ `refinedc-lean` Dec 11, 2026):** Sammler et al.'s **`Lithium`** proved that restricting separation-logic rules to a deterministic bi-abduction grammar eliminates proof-search backtracking completely; **`Quiver` (`Argon`)** added guided abductive specification inference ($\Delta \ast [R] \vdash \mathsf{wp}\;e\;\{\Phi\}$), cutting specification boilerplate by 30–50%; and **`Destabilizing Iris` (`Daenerys`, PLDI 2025 Distinguished Paper)** connected foundational separation logic to first-order SMT theories via read-only expression evaluations ($e \Downarrow v$) gated by a frame modality ($\boxplus P$). Early Lean ports (`OathTech/refinedc-lean` on `iris-lean`) run Lithium inside Lean's tactic/typeclass elaborator, paying heavy `MetaM` `isDefEq` overhead. **In `dwwn`, `AuroraLithium` runs as a total reflected `Bool` checker in Lean 4.37+ (`0 Classical.choice`, `module`-sealed) whose pure side conditions discharge via `bv_decide` (LRAT), `R_farkas`, `R_grobner`, and `grind`—keeping zero SMT solvers in the TCB and compiling every proof directly to `ZkAurora` `CertCut`s!**
2. **Decentralized Multi-Language Semantics (`DimSum` POPL 2023 $\to$ `Program Logics à la Carte` POPL 2025 $\to$ `RobustDimSum` POPL 2026):**
   - `DimSum`, `Melocoton`, and `RobustDimSum` proved that heterogeneous languages with incompatible memory models (block-offset heaps, flat integer RAM, hardware capabilities, RTL wires) compose horizontally and vertically as communicating event modules using **Kripke relations + angelic/demonic non-determinism**, and that hardware compartmentalization back-translates arbitrary untrusted target modules into safe high-level interactions.
   - Meanwhile, Vistrup–Sammler–Jung's *Program Logics à la Carte* (POPL 2025) modularized weakest preconditions into reusable per-effect handlers over `ITrees`, **but required three non-constructive Rocq axioms** (`Axiom K`, functional `Classical.choice`, and `bisim-is-eq`). Combining Chappe et al.'s **`Choice Trees` (`CTrees`)** with `AuroraCore` Mode $K$'s polarized `Codata⁻` and `CathedralKit` `GPaco` simulation eliminates all three axioms in Lean 4.37+!
3. **`egglog`, Slotted E-Graphs, `lean-egg` (POPL 2026), and Lean 4.37+ `grind`:**
   - Production tensor compilers in late 2026 (**Luminal**, Sept–Dec 2026, deriving FlashAttention from naive attention via `egglog`; **Ren & Bowers `arXiv:2607.01249`**, folding catamorphisms in pure `egglog`) confirm that unifying Datalog lattice fixpoints with equality saturation solves the phase-ordering wall.
   - Conversely, **`lean-egg` (POPL 2026)** officially deprecated its standalone `egg` tactic in favor of **Lean 4's `grind` tactic** for interactive equational proving—yet `grind` is a *refutation whiteboard* (`Goal → False`) with no slot binders for `for i < N` families and no cost-guided circuit extraction, while untyped slotted e-graphs fall short on dependent/coeffect-typed IRs (`System FC` / `AuroraCore` $L[\Sigma_{\text{alg}}, \mathcal{R}]$). **`SlottedEgglog`** closes this exact gap by pairing Lean 4.37+'s `grind` (for host propositional/ring goals) with an untrusted external **slot-equivariant `egglog` engine** emitting compact `(Exact + CertCut)` 3-cell certificates verified in `< 2 ms` inside Lean 4.37+ and `aurorac-micro`.

---

## 2. `AuroraLithium` & `AuroraIslaris`: Zero-Backtracking Substructural, Crash-Hoare, and Binary Verification in Lean 4.37+

### 2.1 The Exact 1-to-1 Isomorphism Between Bunched $(\Phi \mathbin{;} \Delta)$ and Lithium's Deterministic Fragment

In Sammler et al. (PLDI 2021 §5), Lithium achieves **predictable, zero-backtracking linear-time proof synthesis** over judgments $\Gamma_{\text{Li}} ; \Delta_{\text{Li}} \Vdash G$ via three structural invariants:
1. **Two-Zone Context Separation:** $\Gamma_{\text{Li}}$ holds duplicable parameters and pure propositions; $\Delta_{\text{Li}}$ holds flat, non-duplicable spatial atoms $A$.
2. **Unique Spatial Keying (`AtMostOneRelatedAtom`):** Every spatial atom $A \in \Delta_{\text{Li}}$ is keyed by a location or value handle ($\ell \triangleright_l \tau$ or $v \triangleright_v \tau$) such that at most one hypothesis in $\Delta_{\text{Li}}$ ever matches a goal atom $A$.
3. **Left-Goal Restriction ($H$ vs. $G$):** In $H \ast G$ and $H -\!\ast G$, the left operand $H ::= \ulcorner \phi \urcorner \mid A \mid H_1 \ast H_2 \mid \exists x.\, H(x)$ forbids $\wedge$, $\forall$, and $-\!\ast$, so $H$ decomposes *in place* down to single keyed atoms without ever guessing a binary partition $\Delta = \Delta_1 \ast \Delta_2$.

`AuroraCore`'s two-zone bunched guarded-radix context $\Gamma = (\Phi \mathbin{;} \Delta)$ ([Foundations 02 §3.5](../foundations/02-skewrig-fip-and-memory.md), [Archaeology 02 §4.2](02-displayed-self-fip-functorial-mixins.md)) maps **1-to-1** onto Lithium—turning `SkewRig` + `UmemPcm` typing directly into a deterministic separation-logic program:

| `AuroraCore` Bunched Construct in $(\Phi \mathbin{;} \Delta)$ | `AuroraLithium` Representation & Rule | Why Backtracking Is Impossible (`0` Search) |
|---|---|---|
| **Persistent `;`-Zone $\Phi$** (`core(Φ) = Φ`: $x :^0 A$, $x :^\omega_\rho \tau$, `@p ↦ roShoutPage(2^k, H)`, `sensoryCap`) | Unrestricted context $\Phi$ (`ACUI` idempotent monoid) | Broadcasts identically to both branches of $G_1 \wedge G_2$; lookup tests the index or path. |
| **Spatial `*`-Bunch $\Delta$** (`viewOp x x = none`) | Radix-indexed spatial map $\Delta : \mathsf{SpatialKey} \rightharpoonup_{\text{fin}} \mathsf{LiAtom}$ | Every entry in $\Delta$ carries a canonical `SpatialKey`: `reg(x)`, `credit(d)`, `lease(slot, gen)`, `isaReg(r)`, or **16-ary `PrefixUmem` nibble prefix `umem(p)`**! |
| **16-Ary Fixed-Guard `CapNode` Homomorphism** (`capNode(p, g, b, C^(1)) * capNode(p, g, b, C^(2))`) | Trie-path zoom `extractKey(Δ, umem(p))` | Looking up `@p ↦ dataLeaf(ℓ)` descends the 16-ary `CapNode` trie along nibbles of $p$ in $O(|p|) = O(1)$ hops, automatically framing all 15 sibling nibbles per hop as `.hole` (`blind(h_{d'})` under `ReanchoredFPU`) with **zero** frame-split guessing! |
| **Explicit Grade Shifts** (`freeze`, `let_borrow`/`unborrow`, `dmatch`, `reuse`) | Syntax-directed `F_stmt` / `F_expr` clauses | Eliminates QTT's $4^{|\Gamma|}$ implicit `ω = ω+0 = 0+ω = ω+ω = lin+lin` splits ([Archaeology 02 §4.4](02-displayed-self-fip-functorial-mixins.md)). |
| **Interior Mutable Focus** (`DerivativeFIP` 1-hole zipper $\partial D$ vs. `RefinedRust` `(v, γ) @ &mut T`) | Native `L`: `focusField : x :^uniq D ⊸ z :^uniq ∂D * f :^uniq τ_f` + `plugZipper`; Foreign Rust/C FFI: `mutLoan(γ, τ, v_cur, v_fin) :^lin_!` | Native `AuroraCore` mutates deep `GIDesc` trees and `TableSchema` SoA columns in place via exact-arity 1-hole derivative zippers (`0` prophecy variables, `0` step-indexed lifetime logic!). Across unsafe Rust FFI, `RefinedRust` borrow names $\gamma$ map directly to exact-once `lin_!` obligations. |
| **Read-Only Expression Assertions** (`Daenerys` PLDI 2025 `e ⇓ v` & frame gate `⊞P`) | Scoped borrow `b :^lin View(τ)` + bunch-localized `NoBor(Δ_mut)` | In `Daenerys`, framing `checksum(buf) ⇓ chk1` required destabilizing Iris's PCM and gating every frame step with $\boxplus$. In `AuroraCore`, `loan(buf, τ, b :^lin View(τ))` freezes `buf` locally while $\mathsf{NoBor}(\Delta_2)$ holds on disjoint mutable state $\Delta_2$—giving `Daenerys`'s exact read-only expression invariance (`evalReadOnly b e = v`) inside a 100% stable PCM! |

### 2.2 The `AuroraLithium` Goal Grammar, `Quiver` Guided Bi-Abduction, and `CN` Ghost Scoping

Inside Lean 4.37+, `AuroraLithium` is implemented **not** as an unpredictable `MetaM` tactic script, but as a **total, kernel-reflected verification-condition & abduction engine** (`Aurora.Lithium.evalLi`, sealed inside a Lean 4.37 `module` so private helper bodies never unfold during user proofs):

```text
SpatialKey k ::= reg(x : VarId) | credit(d : VarId) | lease(i : UInt32, g : UInt64)
               | umem(p : NibblePath) | memRange(base : SymPtr, bytes : SymNat) | isaReg(r : ArchReg)

LiAtom     A ::= k ⊳ τ[v⃗]                       -- unique spatial ownership at key k with refinement indices v⃗
LiLeft     H ::= ⌜φ⌝ | emp_* | A | H₁ * H₂ | ∃ (x : σ), H(x)      -- CN-scoped: every x occurs in an index of some A in H!
LiGoal     G ::= True | F_basic | H * G | H -* G | G₁ ∧ G₂
               | ∀ (x : σ), G(x) | ∃ [sealed ?x : σ], G(?x)
               | WPC(R_budget, Φ_crash, stmt, λ v. G(v))
```

#### The Nine Deterministic `evalLi` Transitions (With `Quiver`/`Argon` Bi-Abduction Mode)

Given an abductive toggle $\alpha \in \{\mathsf{check}, \mathsf{infer}\}$, `evalLi α Φ Δ G` executes in **strict left-to-right order without a single backtracking choice point**, returning `(Δ_abd, VC_list)`:

1. **`G = True`:** Return `(emp_*, [])` (provided all `lin_!` exact-once obligations in $\Delta$ are consumed at function exit; unconsumed `lin_!` atoms—such as an un-reaped `InFlightLease` or dropped `CommitReply.Uncertain`—raise a localized linear-leak error!).
2. **`G = G₁ ∧ G₂` (`Control / Case Join`):** Evaluate `evalLi α Φ Δ G₁` and `evalLi α Φ Δ G₂` over the **identical** input $(\Phi \mathbin{;} \Delta)$ (sound because $\wedge$ is additive `Codata⁻` conjunction across mutually exclusive runtime branches `if` / `match` / `CAS` / `WPC` crash-vs-continue!).
3. **`G = ∀ x : σ, G'(x)`:** Extend $\Phi' := (\Phi \mathbin{;} y :^0 \sigma)$ for fresh variable $y$ and continue on $G'(y)$.
4. **`G = ∃ [?x : σ], G'(?x)` (`CN` Syntactic Ghost Scoping + Sealed Evars):** Allocate sealed metavariable `?x` (forbidden from heuristic unification!) and continue on $G'(?x)$. Adopting `CN` (Pulte et al., POPL 2023 §2.5), user specifications enforce **syntactic index determination**: every existential `?x` must appear either at an injective refinement-index position of a spatial atom $A(?x)$ consumed in step (6d) or on one side of a pure oriented equality `?x = term` in step (6c), guaranteeing deterministic instantiation!
5. **`G = F_basic` (`Syntax- & Type-Directed Step`):** Dispatch in $O(1)$ via a discrimination-tree lookup on the `(ASTHead, TypeTag)` pair (`T-LetCell`, `T-DMatch`, `T-Reuse`, `T-BorrowLocal`, `T-ReadTwist`, `T-WriteTwist`, `T-SysIoSubmit`, `T-IsaMicroStep`). By type-directed overloading, at most one rule ever matches `F_basic`.
6. **`G = H * G'` (`In-Place Left Decomposition — Zero Δ-Splitting`):**
   - `6a.` $(H_1 \ast H_2) \ast G' \longrightarrow H_1 \ast (H_2 \ast G')$.
   - `6b.` $(\exists x.\, H(x)) \ast G' \longrightarrow \exists [?x].\, (H(?x) \ast G')$.
   - `6c.` $\ulcorner \phi \urcorner \ast G'$: First discharge any sealed `?x = e` equalities in $\phi$ by injective constructor simplification; emit the normalized residual $\Phi \vdash \phi$ into `VC_list`; continue on $G'$.
   - `6d.` $(k \triangleright \tau_{\text{want}}[\vec{u}]) \ast G'$:
     - Perform **single-key radix lookup** `lookupSpatial(Δ, k)`:
       - *Found $(k \triangleright \tau_{\text{have}}[\vec{v}])$ with residual $\Delta \setminus k$:* Reduce immediately to the **subsumption basic goal** $\Phi \mathbin{;} (\Delta \setminus k) \Vdash (\tau_{\text{have}}[\vec{v}] <:_{k} \tau_{\text{want}}[\vec{u}])\,\{G'\}$, which unifies injective indices `?x := v_i` (e.g., array slice split `O-Slice-Split` or `Umem` leaf update) and continues on $G'$.
       - *Missing ($k \notin \Delta$) and $\alpha = \mathsf{check}$:* Halt immediately with an exact source-span missing-ownership diagnostic (plus counterexample model if from a `CN`/SMT check).
       - *Missing ($k \notin \Delta$) and $\alpha = \mathsf{infer}$ (`Quiver` / `Argon` PLDI 2024 Guided Abduction!):* Abduce $(k \triangleright \tau_{\text{want}}[\vec{u}])$ into $\Delta_{\text{abd}}$, recording any user `[[al::sketch(? @ TableRow)]]` constraint, and continue on $G'$!
7. **`G = H -* G'` (`Linear Hypothesis Introduction`):** Flatten $H$ to pure facts $\ulcorner \psi \urcorner$ (normalized into $\Phi$, splitting `xs ++ ys = []` $\mapsto$ `xs = [], ys = []`) and keyed atoms $k \triangleright \tau$ (inserted into $\Delta$; a duplicate key collision in $\Delta$ discharges vacuously by `UmemView.viewOp_self_none`!).

**Why `Quiver` Abduction Retires `fn`'s `defthm-owed` Gap Forever:** In `fn`, `57` child stobjs forced authors to write repetitive frame contracts or defer them via `defthm-owed` (`319620bed`, `81d1db0b7`). With `evalLi .infer`, any internal machine arm or helper function only annotates its primary domain invariant sketch; `evalLi .infer` **synthesizes the complete minimal spatial footprint $\Delta_{\text{abd}}$ and arithmetic guards `VC_list` and proves the arm sound against the synthesized contract inside the same Lean 4.37+ declaration**—zero deferred obligations, zero 30–50% boilerplate tax!

### 2.3 Multi-Engine Side-Condition Discharge in Lean 4.37+ (`CertCut` + `bv_decide` + `grind`)

Every pure verification condition $(\Phi \vdash \phi) \in \mathtt{VC\_list}$ emitted by `evalLi` is discharged automatically through a tiered portfolio that **keeps external solvers 100% outside the TCB** while emitting dual-use certificates for both Lean 4.37+ and `ZkAurora`:

| Pure VC Fragment | Untrusted External / Host Solver | Checked Proof / `AuroraCore` `CertCut` Artifact | Replay Cost (`aurorac-micro` / `ZkAurora`) |
|---|---|---|---|
| **Bitvectors, masks, SWAR, `GF(2)` carryless arithmetic, alignment, wrap checks** | CaDiCaL / Kissat via Lean 4.37+ **`bv_decide`** (`Std.Tactic.BVDecide`) | **`R_lrat_rup`** binary LRAT UNSAT trace (checked natively by Lean kernel reflection *and* `SemVm` `R_lrat_rup`!) | `< 1 ms` host; `~4.2k` `SemVm` activations (`0.54 s` in-ZK, `0` sponge hashes!) |
| **Pointer strides, slice bounds, `(B, T)` `WCET` schedulability, ZNS LBA offsets** | Rational simplex / `omega` Farkas prover | **`R_farkas`** non-negative rational dual weights $\vec{\lambda} \ge 0$ witnessing $\sum_i \lambda_i c_i \equiv -1 < 0$ | `< 0.2 ms` dot-product check (`O(#ineqs)`) |
| **Prime-field / cyclotomic ring identities (`Fp61`, `Fp136`, `Ring71` mod $q$)** | External F4 / Buchberger + linear nullspace solver | **`R_grobner`** cofactor polynomial witness $\sum_j h_j g_j = f$ checked by Schwartz–Zippel / sparse polynomial expansion | `< 1 ms` linear pass |
| **Quantified / uninterpreted-function / datatype & `Daenerys` `hProp` lemmas** | Lean 4.37+ **`grind`** whiteboard (congruence closure + E-matching + ring/LIA satellites) or **`SlottedEgglog`** (§4) | Lean kernel proof term (host) / **`R_cc_eqsat`** Congruence + Rewrite trace (`ZkAurora`) | `< 2 ms` linear union-find replay |

### 2.4 Built-In Crash-Hoare Logic (`WPC`) Across 6 Staged Physical Cuts & `RefinedProsa` `WCET`

Standard weakest preconditions only guard normal termination, which is why `PosixCrashWal` (`12,078` LoC) and `dragons-net` (`JournalCrash.lean`) had to manually induct over every prefix of syscalls under power loss. `AuroraLithium` internalizes **Perennial 2.0 / GoJournal Crash Weakest Preconditions (`WPC`)** (Chajed et al., OSDI 2021) refined to **`fn` VOPR's 6 staged physical crash cuts and 512 B tear-radius physics** ([Archaeology 09 §1.1, §3.1](09-fn-verified-tigerstyle-storage-network-rack.md)), alongside **`RefinedProsa` response-time accounting** (Bedarkar, Sammler et al., 2025):

$$\text{\bf Rule \texttt{Li-WPC-Actuate}:}\quad \frac{\begin{array}{c} \mathcal{R}_{\text{step}} \preceq \mathbf{B}_{\text{rem}} \qquad \Phi \mathbin{;} \mathcal{C}_{\text{tear}}^{\text{pre}}(\Delta) \Vdash \Phi_{\text{crash}} \qquad \Phi \mathbin{;} \mathcal{C}_{\text{tear}}^{\text{mid}}(\Delta, \mathit{op}) \Vdash \Phi_{\text{crash}} \\ \forall \mathit{ans} \in \mathsf{Answers}(\mathit{op}),\; \Phi \mathbin{;} \mathsf{Post}(\Delta, \mathit{op}, \mathit{ans}) \Vdash \mathsf{WPC}\big(\mathbf{B}_{\text{rem}} - \mathcal{R}_{\text{step}},\; \Phi_{\text{crash}},\; k(\mathit{ans}),\; G\big) \end{array}}{\Phi \mathbin{;} \Delta \Vdash \mathsf{WPC}\big(\mathbf{B}_{\text{rem}},\; \Phi_{\text{crash}},\; \mathsf{let}\; x = \mathsf{actuate}(\mathit{op})\;\mathsf{in}\; k(x),\; G\big)}$$

1. **Automatic Two-Point Physical Crash Modality ($\mathcal{C}_{\text{tear}}^{\text{pre}}$ and $\mathcal{C}_{\text{tear}}^{\text{mid}}$):**
   - $\mathcal{C}_{\text{tear}}$ is a pure linear map over spatial atoms in $\Delta$ (`0` search!):
     - Drops all volatile registers, stack cells, and in-flight NIC buffers;
     - Keeps fenced `durableLba(lba, bytes, stamp)` and hardware `beltLatch(slot, epoch)` atoms unchanged;
     - Maps unfenced writes `pendingWrite(lba, old512, new512)` at `:after-physical` ($\mathcal{C}_{\text{tear}}^{\text{mid}}$, where media mutated before completion was reaped!) to **`torn512(lba, old512, new512)`** (universally quantified over arbitrary 512 B mixes `{old, new, 0x00, garbage}`, discharged via `Unforged` keyed `TurboSHAKE256` tag rejection!);
     - Maps unsynced POSIX directory mutations `unsyncedDirEntry(dir, name, ino)` to `absentOrPresent(dir, name, ino)` until `posixSyncParentDir(dir)` (plus ancestor sync depth) promotes them to `durableDirEntry`;
     - Trips sticky `fsUntrusted := true` on any `EIO`/`ENOSPC` barrier failure branch (`DN.News.FsModel.Data.untrust`).
   - **Idempotence Gate (`Li-WPC-Recover`):** Every top-level storage machine verifies $\Phi_{\text{crash}} \Vdash \mathsf{WPC}(\mathbf{B}_{\text{rec}}, \Phi_{\text{crash}}, \mathsf{recover}, \Phi_{\text{steady}})$ in one pass—so crashing *again* mid-recovery (`BEGIN_WRITER_EPOCH` fencing!) is verified automatically.
   - **Instant Mutation Bug Localization:** If an engineer deletes `posixSyncParentDir` during `provisionGenesis` (`PosixCrashWal` missing-parent-sync falsifier) or writes a secondary superblock before `nvmeFlush` completes, `evalLi` immediately fails at `C_tear^mid` on that exact line and outputs the concrete post-power-loss state where `openExisting` returns `.enoent` or reads an unfenced payload!
2. **`RefinedProsa` Real-Time & TigerStyle Quantum Discharge:**
   - Following Bedarkar, Sammler et al. (*RefinedProsa*, 2025), `evalLi` subtracts each basic block's and `SysIo` descriptor's exact multi-dimensional coeffect $\mathcal{R}_{\text{step}} = (\text{cycles}, \text{bytes}, \text{descriptors}, \text{rows})$ from $\mathbf{B}_{\text{rem}}$, emitting one `R_farkas` linear inequality coupling the handler directly to `seL4-RT` `(B, T)` sporadic `SchedCtx` admission (`WCET ≤ sc.head_refill`) and `fn`'s 80-slot principal calendar starvation bound.

### 2.5 `AuroraIslaris`: Zero-`Isla`-TCB Machine-Code & GPU Verification Above Authoritative Semantics

In PLDI 2022, `Islaris` verified real Armv8-A (pKVM EL2 exception vectors) and RISC-V machine code above authoritative 113k-LoC Sail ISA models by running the external `Isla` SMT symbolic executor to prune unreachable ISA branches into small trace trees, then verifying those trace trees with Lithium in Iris. Its one TCB concession was trusting `Isla` + Z3 on Armv8-A where Coq unfolding choked.

In Lean 4.37+, `AuroraIslaris` achieves **`Islaris`'s full automation with ZERO `Isla` or SMT trust**:

```
  Compiled .rlib / .so / .spv / Boot Stub Bytes (x86-64, Arm64, RV64 Sail 4.37, SBPFv3, Jaune EVM, SPIR-V)
         │
         ▼  [1. Stage-1 Kernel-Checked NbE Opcode Reflection (0 Isla TCB!)]
  Per-Instruction Flat Micro-Trace `IsaTrace` (ReadReg | WriteReg | LoadMem | StoreMem | Branch | StepObs)
         │
         ▼  [2. AuroraLithium `evalLi` Over Spatial Register/Slice/MMU Atoms + `StepObs` CT Coeffect]
  Pure Bitvector / Ring / Stride VCs  ──►  `bv_decide` (`R_lrat_rup`) + `R_grobner` + `R_farkas`
         │
         ▼  [3. Lean 4.37+ Kernel Theorem (`0 Classical.choice`) + `ZkAurora` Certificate]
```

1. **Kernel-Checked Opcode Pruning Replaces Trusted `Isla`:** Under Lean 4.37+'s `module` opacity + Controlled Unfolding, normalizing `IsaStep(decode(opcode_bytes), sysCfg_consts, state)` at fixed architectural configuration constants (e.g. `PSTATE.EL = EL0/EL2`, `PSTATE.DIT = 1`, little-endian, `MXCSR` default) collapses 1,000-line Sail monadic definitions into a 6-node `IsaTrace` **certified equal to the authoritative upstream Sail / `IsaCt` / `Svm` / `Jaune` / `SpirvSimt` step function by a kernel-checked definitional/equational lemma**.
2. **Closing `SydTv.lean`'s Wrapper Gap & Shrinking `2,931` LoC by `35×`:**
   - Instead of `SydTv.lean`'s handwritten `*GuardedRun` model for `n = 0`, `AuroraIslaris` decodes the **actual compiled Rust entry symbol** (verifying the `test rdx, rdx; jz .Lret` `n == 0` guard!), steps the SIMD loop body (`GFNI` `_mm512_gf2p8affine_epi64_epi8`, `VPCLMULQDQ` Karatsuba, AArch64 `PMULL` + `EOR3`), checks `vzeroall` / GP scratch-register zeroization on exit, and checks `StepObs` constant-time trace secret-independence (`PC` and memory addresses depend exclusively on `Pub`-graded pointer/length registers, never on `Hid` slice contents!).
   - Each of the ~20 `dwwn-accel` kernels and `seL4` Microkit / SMMUv3 assembly stubs requires **12–20 lines of `[al::isa_spec]` attributes** and **zero manual tactic scripts**.

---

## 3. `AuroraDimSum`: Decentralized Multi-Language Event Modules & Bipolar Choice Trees (`BiCTree`)

### 3.1 Why Monolithic Multi-Language Semantics Fail—And Why Rocq `DimSum`/`ITrees` Needed Axioms

`dwwn` links modules across 10 substrates whose notions of memory, control flow, and concurrency are fundamentally incompatible:
- `AuroraCore` $L$ has **no integer pointers at all**—only bunched 16-ary `PrefixUmem` views, `uniq` `GIDesc` values, and `◊ k` reuse credits;
- Post-`rustc` `dwwn-accel` `.rlib` x86-64/Arm64 code mutates **flat 64-bit virtual addresses** and 512-bit `zmm` registers with unstructured jumps;
- `QSAG-NI v2` and `ASS2-0P5` SystemVerilog RTL step **cycle-accurate bit-vector wires** over PCIe BAR MMIO, AXI-Stream, and SPI mailboxes;
- `sDDF` NVMe ZNS drivers exchange **Stage-2 SMMUv3-confined physical DMA descriptors** across shared SPSC rings under 28 physical fault classes!

Forcing all 10 into one closed-world operational machine violates all four of `DimSum`'s Decentralization Principles (Sammler et al., POPL 2023 §1.1: *no fixed source language, no fixed language set, no fixed memory model, no fixed linking operator*). Conversely, mechanizing `DimSum` + *Program Logics à la Carte* (Vistrup, Sammler, Jung, POPL 2025 §1) in Rocq required **power-sets of power-sets** $\mathcal{P}(S \times (E \uplus \{\tau\}) \times \mathcal{P}(S))$ in classical `Prop` (destroying executability for VOPR fault simulation!) plus **`Axiom K`, functional `Classical.choice`, and `bisim-is-eq`** (which poison `ZkAurora` export; [Archaeology 06 §3](06-breadstuffs-minidregg-svenvs-and-provers.md)).

### 3.2 `BiCTree`: Polarized Choice Trees in Mode $K$ (`0 Classical.choice`, `0 Axiom K`, VOPR-Executable)

`AuroraDimSum` unifies **`Choice Trees`** (Chappe et al., POPL 2023: reifying stepped `BrS` vs. delayed `BrD` branching as first-class coinductive data) with **`DimSum`'s demonic/angelic duality** inside `AuroraCore` Mode $K$'s negative coinductive `Codata⁻` (`CoDesc`) over indexed event signatures $\mathcal{E}^+_{\text{out}}$ (positive outgoing requests) and $\mathcal{E}^-_{\text{in}}$ (negative incoming demands):

```text
codata BiCTree (E_out : OutSig) (E_in : InSig) (R : Type) : Mode K where
  | ret      (v : R)                                                      -- local value termination
  | tau      (next : BiCTree E_out E_in R)                                -- silent productive step
  | visOut   {A : GIDesc} (ev : E_out A) (k : Data(A) → BiCTree ...)      -- emit outgoing event, await reply a : Data(A)
  | visIn    (arms : Π (ev : E_in.Tag), E_in.Payload ev → BiCTree ...)    -- negative Cocase awaiting environment call/jump
  | brD_dem  (n : FinArity) (k : Fin n → BiCTree E_out E_in R)            -- delayed (0-step) demonic choice (∀ i < n)
  | brS_dem  (n : FinArity) (k : Fin n → BiCTree E_out E_in R)            -- stepped (τ) demonic choice (scheduler/VOPR faults)
  | brD_ang  (W : GIDesc)   (k : Data(W) → BiCTree E_out E_in R)          -- delayed angelic witness choice (∃ w : Data(W))
  | brS_ang  (W : GIDesc)   (k : Data(W) → BiCTree E_out E_in R)          -- stepped angelic choice / wrapper assumption
```

Look at the three breakthroughs `BiCTree` delivers simultaneously in Lean 4.37+:

1. **Zero Axioms (`0 Classical.choice`, `0 Axiom K`, `0 Quot.sound`):**
   - Because event payloads and angelic witness domains are first-order `GIDesc` descriptions (`Forded Eq` with decidable index equality!), eliminating dependent event replies never invokes `Axiom K`.
   - Refinement $M_{\text{impl}} \preceq_{\text{bict}} M_{\text{spec}}$ is defined via `CathedralKit`'s constructive parameterized coinduction (`GPaco` simulation up-to horizontal linking $\oplus$ and semantic wrappers $\lceil \cdot \rceil$):
     - Demonic choice on the left (`br*_dem n k`) requires $\forall i : \mathsf{Fin}\;n$, while demonic choice on the right requires exhibiting a concrete index $i : \mathsf{Fin}\;n$;
     - Dualizing cleanly, **angelic choice on the right (`br*_ang W k`) requires $\forall w : \mathsf{Data}(W)$, while angelic choice on the left is discharged by exhibiting a constructive witness function `w : Data(W)`**!
   - We never assume `bisim-is-eq`: every horizontal link and wrapper combinator is proved monotone with respect to $\preceq_{\text{bict}}$ directly (`link_refines_congr`, `wrap_refines_congr`).
2. **Polarized `System D` Cut Explains Angelic/Demonic Synchronization Intrinsically:**
   - Why did `DimSum` need angelic non-determinism in its `Asm ⇌ Rec` wrapper? Because when `Asm` jumps back with integer `x0 = 0`, the wrapper must *assume* the caller's environment chooses the right high-level representation (`false` vs `0` vs `null`), which is later discharged when linked against a concrete `Rec` callee!
   - In `AuroraCore` Mode $K$, horizontal linking $M_1 \oplus_{\mathcal{I}} M_2$ is literally a **polarized `System D` cut** $\langle M_1 \mid \mathcal{I} \mid M_2 \rangle$: $M_1$'s positive witness emission (`visOut` / `∃`) annihilates against $M_2$'s negative `Cocase` / angelic `brD_ang` assumption (`∀`), resolving the angel constructively at link time!
3. **Dual-Mode Execution (VOPR Seeded Fault Runner + Modular `AuroraLithium` Program Logic):**
   - *Executable VOPR Mode (`L ⇄ K`):* Because `br*_dem` branches over finite `Fin n` (e.g., `28` VOPR fault classes, 512 B sector tear bitmasks, ring delivery permutations), pairing any `BiCTree` module graph with a seeded VOPR PRNG tape executes millions of deterministic crash/network-fault schedules natively at full compiled speed!
   - *Verification Mode (`Program Logics à la Carte` in $M_0 / G$):* Following Vistrup, Sammler & Jung (POPL 2025), each effect family $E_j$ (`UmemE`, `SysIoE`, `BeltLatchE`, `IsaMemE`, `LeakObsE`, `KirchhoffBusE`) carries a reusable **Logical Effect Handler** $\mathcal{H}_{E_j}$proved sound **once**, translating `BiCTree` computations directly into `AuroraLithium` `evalLi` goals!

### 3.3 The Decentralized 9-Substrate Catalog & Semantic Wrappers

Each substrate in `dwwn` defines its own local `BiCTree` event signature and local state representation in isolation—**zero language knows the global list of substrates**:

| Substrate Module | Native Local State / Memory Model | Event Boundary Signature $\mathcal{E}_{\text{sub}}$ |
|---|---|---|
| **1. `Mod(AuroraL)`** | Two-zone bunched $(\Phi \mathbin{;} \Delta)$ (`UmemView` + `uniq` `GIDesc` + `◊ k` credits; `0` integer addresses) | `CallL!(fn, v_lin, Δ_pass)` / `RetL?(v_out, Δ_ret)` + `SysIoE` |
| **2. `Mod(C99_VIP)`** | Cerberus/Caesium `VIP` provenance blocks (`alloc_id`, `offset`, byte permissions) | `CCall!(sym, cvals, mem_vip)` / `CRet?(cval, mem_vip')` |
| **3. `Mod(Pancake_HOL)`** | HOL4 `panSem` word-addressed finite map + bounded code/data regions (`HolToAuroraBridge`) | `PanCall!(label, words, pan_mem)` / `PanExt!(ffi_id, slice)` |
| **4. `Mod(ElfAsm_Arch)`** (`x86-64`, `Arm64`, `RV64 Sail`) | Flat 64-bit byte RAM + architectural GP/SIMD/system registers (`zmm0..31`, `v0..31`, `ELR_EL2`) + `StepObs` | `Jump!(regs, flat_mem, obs)` / `Syscall!(nr, regs, flat_mem)` |
| **5. `Mod(ChainVM)`** (`SBPFv3` / `Jaune` EVM) | Solana region-mapped accounts (`0x100000000..`) or Cancun EVM word stack + transient/persistent storage | `CpiInvoke!(prog, metas, data)` / `EvmCall!(gas, to, cd, storage)` |
| **6. `Mod(SemVmBook)`** | Ragged multi-region `Aff_M(Cell)` witness tables + `Umem` `Digest48` root anchors | `BusPush!(port48, mult, tuple)` / `BusPull?(port48, tuple)` |
| **7. `Mod(RtlCycle)`** (`QSAG-NI v2`, `ASS2-0P5`) | Cycle-exact SystemVerilog register & wire bitvectors + async-clear `latrnq_1` secret latches | `MmioWrite!(bar_off, w64)` / `MmioRead?(w64)` / `SpiFrame!(bytes)` |
| **8. `Mod(SpirvSimt)`** | Vulkan workgroup/subgroup `StorageBuffer` & `WorkgroupShared` views + control/memory barriers | `DispatchKernel!(push_consts, ssbo_views, grid)` / `FenceDone?()` |
| **9. `Mod(VoprPhys)`** | Physical NVMe ZNS zones (`pending`/`durable` 512 B units), `BeltLatch` FRAM, RoCE SURB wire queues | `RingDoorbell!(sq_head)` / `CqePost?(cqe_batch)` / `PowerCut!()` |

#### Key Wrapper & Custom-Linking Constructions

1. **The Zero-Copy `L ⇌ ElfAsm` Wrapper $\lceil M \rceil_{L \leftrightharpoons \text{Elf64}}$ (Replacing `Anneal`/`Aeneas` Compiler Trust):**
   - Maintains an evolving Kripke pinning map $w : \mathsf{SliceHandle}_\Delta \hookrightarrow (\mathtt{UInt64}_{\text{aligned}}, \mathtt{Len})$ in separation logic (`Melocoton` OOPSLA 2023 style):
   - *Outgoing `CallL!(gf2_192_mul_slice, [out_uniq, a_view, b_view, n])` $\to$ `Jump!(regs, mem)`*: Asserts 64-byte AVX-512 / 16-byte NEON alignment, disjointness of `out_uniq` (`uniq` in $\Delta$) from `a_view, b_view` (`lin View` in $\Delta$, `NoBor` preserved on unborrowed frame!), places pointers/length in `(rdi, rsi, rdx, rcx)` (or `x0..x3`), and records caller-saved return `rip`/`x30` + callee-saved snapshot `r_callee`.
   - *Incoming `Jump?(regs', mem', obs')` $\to$ `RetL?(out_uniq')`*: Uses `brD_ang` angelic lifting + `AuroraIslaris` postcondition to verify `pc == ret_addr`, `regs'(callee_saved, rsp) == r_callee`, **`regs'(zmm0..31) == 0` (`vzeroall` scratch wipe)**, `obs'` independent of `Hid` slice contents, and lifts `mem'[w(out) .. w(out)+24n)` back into the typed `uniq` `Vec BinExt192 n` atom in $\Delta$!
2. **Source-Inexpressible Custom Linking Combinators ($\oplus_{\text{soon}}$ & $\oplus_{\text{sDDF}}$, DimSum Principle #4):**
   - Just as DimSum verifies an assembly `yield` coroutine library *once* to induce high-level coroutine linking $R_1 \oplus_{\text{coro}} R_2$, `dwwn`'s ~400-LoC `seL4` Microkit context-switch, `SoonSlot(idx, gen)` continuation park/resume, and `sDDF` SPSC DMA Lease Steward manipulate stack pointers, SMMUv3 Stage-2 stream tables, and ring heads that **cannot be expressed in pure `AuroraCore` $L$**.
   - Verifying the Steward once at `Mod(ElfAsm) ⊕ Mod(RtlCycle_SMMUv3)` induces a derived high-level linking operator $\oplus_{\text{sDDF}}$ on `Mod(AuroraL)`: upper `Lair` and `fn` storage machines reason purely in terms of linear `InFlightLease(i, g)` and `SoonSlot` tokens without ever mentioning a register or page-table entry!
3. **`RobustDimSum` Hardware-Hardened Back-Translation (`POPL 2026`) Against Untrusted Foreign Code:**
   - A sovereign blade or desktop `Lair` frequently links verified `AuroraCore` components $T$ alongside **unverified** foreign components $U$ (a Linux guest VM on Microkit, an unverified C codec inside a child compartment, or a hostile PCIe/network peer).
   - Directly adapting Mück, Georges, Dreyer, Garg & Sammler (*Endangered by the Language But Saved by the Compiler*, POPL 2026): wrapping $T$ behind **4-level ARM SMMUv3 Stage-2 radix tables** (`Obend.OS.SmmuDmaConfinement`), **`ASS2-0P5` Two-Ring `W^X` MPU**, or **`PrefixUmem` 16-ary `CapNode` membranes** forms a hardening wrapper $\lceil \cdot \rceil_{\text{hard}}$. Any arbitrary machine-level transition sequence of untrusted $U$ inside its hardware-confined compartment **semantically back-translates** (`backtranslate_confined_module`) into an angelic/demonic `BiCTree` interacting *solely* through `copy_into_private_pd_frame_before_verify` `sDDF` ring payloads and `Format.decode` `Judge` checks—proving **robust safety of the entire heterogeneous blade**:
   $$\llbracket \text{Lair} \rrbracket_L \;\oplus_L\; \lceil \llbracket \text{dwwn-accel} \rrbracket_{\text{Elf}} \rceil_{\text{Elf}\leftrightharpoons L} \;\oplus_{\text{mmio}}\; \lceil \llbracket \text{QSAG-NI v2} \rrbracket_{\text{RTL}} \rceil_{\text{RTL}\leftrightharpoons L} \;\oplus_{\text{sDDF}}\; \lceil \llbracket \text{ZNS} \rrbracket_{\text{VOPR}} \rceil_{\text{Phys}\leftrightharpoons L} \;\oplus_{\text{hard}}\; U_{\text{untrusted}}$$

---

## 4. `SlottedEgglog`: Unifying Datalog Lattice Analyses, Typed Flexible-Arity Slotted E-Graphs, and Millisecond `(Exact + CertCut)` Extraction

### 4.1 Breaking the Phase-Ordering Wall Between Abstract Interpretation and Equality Saturation

In `dregg-winter-workshop`, abstract-interpretation passes (`KnownBitsMask`, `LazyConstOffset`, range intervals, `SkewRig` norm/noise coeffects) ran *before* or *after* `Dsig/Compiler/SlottedEgraph.lean`. Separating them loses crucial optimizations in **both** directions across `dwwn`:

1. **Bitmask & Range Analysis $\leftrightarrow$ Guarded Lookup & Branch Folding (`rvlift` / `Jaune` / `SemVm`):**
   - Rewriting `((x & 0xFF) | (y << 8)) >> 8 ⇝ y` requires `KnownBits` to prove bits `0..7` of `y << 8` and bits `8..63` of `x & 0xFF` are `0` (`disjoint_or_to_xor` / shift cancellation). Conversely, once equality saturation merges `(a ^ b) ^ a` with `b`, `KnownBits(b)` and `Interval(b) ⊆ [0, 2^k)` propagate into the merged e-class, proving `slottedLutSafe(tid, b) = true` and unlocking dead-`γ`mux elimination and batched counter-exclusion (`off r c != 0` runs $\to$ 1 `ltu`)!
2. **Cyclotomic Lattice Norm Bounds $\leftrightarrow$ Folding Schedule Rewrites (`Ring71` `OuterLab` / `PikkuFold`):**
   - Associating or fusing linear combinations $c_1 v_1 + c_2 v_2$ over $\mathcal{R}_{71} = \mathbb{Z}[X]/(X^{64}+1, q)$ is sound modulo $q$ **if and only if** the $\ell_\infty / \ell_2$ norm coeffect satisfies $B_{\text{new}} < q / 2$ ([Foundations 02 §5](../foundations/02-skewrig-fip-and-memory.md)). Unconditional eqsat creates wraparound soundness bugs; pre-computed static norm bounds are too conservative to see cancellations like $(u + v) - u \leadsto v$ (`NormBound` drops from $2B + B = 3B$ back to $B$ upon e-class merge!).
3. **Hankel Automaton Rank $\leftrightarrow$ Read-Once `MBP` Link Lowering ([Proof Machine 01](../proof-machine/01-aff-programs-and-index-mbps.md)):**
   - Two distinct affine/bit-permutation loop index schedules $\sigma_1(\$i, \$j)$ and $\sigma_2(\$i, \$j)$ over family slots $(\$i, \$j)$ unify when a Datalog `HankelRank` analysis computes their minimal canonical bit-transducer (`width w ≤ 2`), automatically promoting an expensive `Twist` dynamic RAM port into **Link Rule 1 (`Identity`, `0` bits / `0` rounds) or Link Rule 3 (`Adjacent` carry MBP)**!
4. **Guiraud's Current-and-Heat Potential $\leftrightarrow$ `System D` Commit-Cut Sliding ([Archaeology 08 §4.3](08-polygraphic-3cells-and-cut-elimination.md)):**
   - Sliding a `System D` binder between virtual demand `↑⁻` (`0` committed bits, higher sumcheck degree) and committed cell `↓⁺` (`64` committed bits, degree reset to `1`) depends simultaneously on **bottom-up forward polynomial degree/norm current** $f_*(\vec{x})$ and **top-down consumer fan-out / sumcheck heat demand** $f^*(\vec{y})$—a mutual e-node/e-class catamorphism expressible declaratively in pure `egglog` (Ren & Bowers, `arXiv:2607.01249`, July 2026)!

### 4.2 Why Neither `lean-egg` (POPL 2026) Nor Lean 4.37+ `grind` Alone Suffices

Understanding late-2026 Lean 4 tooling avoids building redundant machinery:

| Capability | Lean 4.37+ `grind` | `lean-egg` (POPL 2026, Deprecated) | `Dsig/SlottedEgraph.lean` (`3.3K` LoC) | `dwwn` `SlottedEgglog` |
|---|---|---|---|---|
| **Primary Goal** | Prove ground proposition $P$ by refutation ($P = \mathsf{False}$) | Reconstruct pen-and-paper Lean `calc` step via `egg` | Validate syntactic ring/`γ`-mux region pass | **Optimize & supercompile open `L` / `MDACospan` families + emit 3-cell cert** |
| **Parameterized Binders / Loop Slots (`for i < N`)** | No (ground E-matching whiteboard) | Encoding via partial erasure (exponential blowup on deep families) | Untyped positional `SlotMap` (`List Nat`) | **Typed flexible-arity slots `$s : τ` + `Seq`/`Bag`/`Set`/`BindBlock` ports** (`arXiv:2609.03998v2`) |
| **Cooperating Datalog Lattice Fixpoints (`:merge`)** | Built-in fixed satellites (LIA, `CommRing`) | No (plain `egg` syntactic rules) | No (`0` abstract domains) | **Arbitrary user & compiler lattices (`KnownBits`, `Interval`, `Norm`, `Hankel`, `GuiraudHeat`)** |
| **Dependent / Coeffect-Typed IR Soundness** | Full Lean typechecking on every added whiteboard fact | Post-hoc Lean `Eq.mp` reconstruction (fragile on dependent indices) | Fixed single-ring `R` | **Sort- & lattice-gated rewrites (`Norm < q/2`, `LutSafe`) solving typed-IR EqSat** |
| **Cost-Guided Extraction & Proof Footprint** | None (refutation only; no term extraction) | Replays full CIC congruence proof terms | Linear `checkEqSatCert` (`ExactStep` only) | **Untrusted DAG/catamorphism extraction $\to$ `< 2 ms` `(Exact + CertCut)` replay in Lean 4 & `ZkAurora`** |

**Division of Labor in Lean 4.37+:** Use built-in **`grind`** and **`bv_decide`** for interactive host-level theorem proving and `AuroraLithium` pure VCs; use **`SlottedEgglog`** whenever transforming, supercompiling, or cost-ratcheting open `AuroraCore` `L` programs, ISA lifted traces, and `MDACospan` proof circuits!

> **Implementation update · 2026-12-20.** [Presheaf analyses](../Aurora/Rewrite/PresheafLattices.lean) include cross-slot equations and fan-out demand. The join across alternatives retains shared facts. Combining simultaneous proofs about one value requires a different operation. [Slotted replay](../Aurora/Rewrite/SlottedEGraph.lean) gives `ConvRel` and [AURM verification](../Aurora/Rewrite/AurmCertEmit.lean) checks closed equality. The integrated guarded `SlottedCert3` and timings below are proposals.

### 4.3 The `SlottedEgglog` Mathematical Core: Slot-Equivariant Semilattice Presheaves

Synthesizing Zhang et al. (`egglog`, PLDI 2023), Schneider et al. (`Slotted E-Graphs`, PLDI 2025), and Wu & Sullivan (*Typed Flexible-Arity Slotted E-Graphs*, `arXiv:2609.03998v2`, Sept 19, 2026) requires one new mathematical law governing how **`egglog` `:merge` lattice functions interact with typed slot renamings, redundant-slot contraction, and binder-block symmetries**:

1. **Typed Slot Interfaces & Flexible-Arity Container Ports (Wu & Sullivan Sept 2026):**
   - Every e-class $c$ exposes a typed finite slot context $\Sigma(c) = (\$s_0 : \tau_0, \dots, \$s_{k-1} : \tau_{k-1})$ over `AuroraCore` algebraic sorts $\tau_j \in \Sigma_{\text{alg}}$.
   - Every operator $f \in \Sigma_{\text{op}}$ declares typed ports from $\{\mathsf{One}, \mathsf{Seq}\;\tau, \mathsf{Bag}\;\tau, \mathsf{Set}\;\tau, \mathsf{Bind}_1\;\sigma, \mathsf{BindBlock}\;\vec{\sigma}\}$. In particular, `Aff_M` XOR/linear sums and Kirchhoff bus equations inhabit certified **`Bag` ports** (eliminating $n!$ AC e-node permutations by canonical multiset sorting!), while `for i < N` families and `let_share` wires inhabit **`BindBlock` ports**.
   - An invocation $m \ast c$ in caller slot context $\Sigma_{\text{caller}}$ supplies a sort-preserving map $m : \Sigma(c) \to \Sigma_{\text{caller}}$ (`ill-typed slot maps rejected at construction`).
2. **The Slot-Equivariant Analysis Presheaf Law (`SlotLattice`):**
   - An analysis domain $\mathcal{A}$ assigns to every typed slot context $\Sigma$ a finite-height join-semilattice $(\mathcal{A}(\Sigma), \sqsubseteq, \sqcup, \bot_{\text{top}})$ (ordered by *increasing static knowledge*: $a_1 \sqsubseteq a_2$ means $\llbracket a_2 \rrbracket \subseteq \llbracket a_1 \rrbracket$) together with contravariant/covariant transport along slot maps:
     - **Pullback $m^* : \mathcal{A}(\Sigma_c) \to \mathcal{A}(\Sigma_{\text{caller}})$** (instantiating class-level slot relational facts—such as `KnownBits($s_0 xor $s_1)` or affine dependence `val = a·$s_0 + b`—into caller slots); and
     - **Effective-Support Kernel Projection $\pi_K : \mathcal{A}(\Sigma_{\text{caller}}) \to \mathcal{A}(\Sigma_K)$** (existentially projecting out dead slots when an equation like `(x + y) - y = x` contracts the effective slot support of an e-class from `{$x, $y}` to `{$x}`!).
   - **`egglog` `:merge` Under Slotted Union (`union (m₁ * c₁) (m₂ * c₂)`):**
     When $m_1 \ast c_1$ and $m_2 \ast c_2$ merge into canonical leader $c_\star$ with effective-support kernel $\Sigma_\star \subseteq \Sigma_{\text{caller}}$ and symmetry group $\mathrm{Aut}(c_\star)$, `SlottedEgglog`'s `:merge` updates:
     $$\mathcal{A}(c_\star) \;\longleftarrow\; \mathsf{symClosure}_{\mathrm{Aut}(c_\star)}\!\Big(\mathcal{A}(c_\star) \;\sqcup\; \pi_{\Sigma_\star}\big(m_1^* \mathcal{A}(c_1) \;\sqcup\; m_2^* \mathcal{A}(c_2)\big)\Big)$$
   - **Concrete `dwwn` Cooperating Lattice Table in `SlottedEgglog`:**
     - `KnownBits(c : Σ) : Known64` (`zerosMask | onesMask`, `:merge` bitwise OR; inconsistent `zeros & ones != 0` marks unreachable dead arm!);
     - `RangeInt(c : Σ) : Interval` (`[lo, hi]`, `:merge` intersection `[max lo₁ lo₂, min hi₁ hi₂]`);
     - `NormCoeffect(c : Σ) : NatInf` ($\ell_\infty$ bound $B$, `:merge` **`min B₁ B₂`**—merging `(u + v) - u` with `v` immediately lowers the e-class norm bound to `B(v)`, licensing downstream `Ring71` mod-$q$ rewrites!);
     - `SecrecyGrade(c : Σ) : {Pub, Hid}` (`:merge` `min`: if an expression equals a purely `Pub`-derived expression, its observable leakage class sharpens to `Pub`!);
     - `HankelMbp(c : Σ) : CanonMbp(w ≤ 4)` (canonical minimal Read-Once Matrix Branching Program descriptor);
     - `GuiraudFlow(c : Σ) : FwdDeg × BwdFanout` (staged via Ren & Bowers `TotalNodes`/`NodesDone` readiness barriers to price `System D` `↓⁺ ↔ ↑⁻` commit cuts!).

### 4.4 Untrusted Saturation $\to$ Millisecond `(Exact + CertCut)` Extraction (`SlottedCert3`)

`SlottedEgglog`'s semi-naive relational join engine, union-find rebuilds, and DAG cost extractor run **100% outside the TCB** as a native Rust/C library called by Lean 4.37+ / `aurorac`. When extraction selects a lower-cost target DAG $D_{\text{tgt}}$ in the e-class of $D_{\text{src}}$, the engine extracts **only the minimal winning derivation spine** as a self-contained `AuroraPoly` 3-cell certificate `SlottedCert3`:

```
  Untrusted SlottedEgglog Engine (Semi-Naive Datalog + Lattice :merge + Flexible-Arity Slots + Guiraud Extraction)
         │
         │  Emits ONLY the winning path's minimal `SlottedCert3` (~0.5–4 KB; 99.9% of explored e-graph discarded!)
         ▼
  ┌────────────────────────────────────────────────────────────────────────────────────────────────────────┐
  │  `SlottedCert3` Checked in < 2 ms by Lean 4.37+ (`checkSlottedCert3_sound`) & `< 150 KB` `aurorac-micro`│
  │   1. `factCerts : Array SideCertCut` — ONLY the lattice facts actually queried by conditional steps,    │
  │      each accompanied by its `R_lrat_rup` (`KnownBits`), `R_farkas` (`Range`/`Norm`), or `R_mbp_equiv`!│
  │   2. `trace : Array SlottedStep9` — Wu & Sullivan 9-label typed slot trace (`RuleApp`, `CongrOne`,     │
  │      `BagPerm`, `SetDedup`, `KernelContract`, `SymAlign`, `GammaPrune`, `CommitSlide`, `Trans`),       │
  │      checking `slottedLutSafe` & `norm < q/2` guards by O(1) index into verified `factCerts`!          │
  │   3. `costOk : guiraudHeat(D_tgt) < guiraudHeat(D_src)` — exact O(1) boundary cost drop!               │
  └────────────────────────────────────────────────────────────────────────────────────────────────────────┘
```

**Why This Solves `@purtslemmih`'s Typed-IR EqSat Barrier:** Every conditional rewrite step `RuleApp(ruleId, subst, guardCertIdx)` in `SlottedCert3` carries an explicit pointer `guardCertIdx` into `factCerts`, proving that at the exact caller slot instantiation, `NormBound < q / 2`, `LutInDomain`, or `DisjointBits` holds! Neither e-graph hash-consing, semi-naive SQL indices, nor lattice fixpoint iteration ever enters the TCB.

---

## 5. Welding Five Existing Lean 4.36/4.37 Workshop Engines Into the Automation Loop

Auditing the broader Lean 4.36/4.37 workshop surfaces five already-built, zero-external-dependency engineering systems whose capabilities—and candidly documented remaining gaps—interlock directly with `AuroraLithium`, `AuroraIslaris`, `AuroraDimSum`, and `SlottedEgglog`:

### 5.1 `lean-svm` & `lean-svm-jit`: Closing the Last `15.5%` `struct_only` Mainnet Gap & Zero-LLVM ELF Emission

- **What Already Exists in Lean 4:**
  1. **`lean-svm` (`Svm/Spec` + `Svm/Exec`):** Consensus-exact executable Solana runtime in Lean 4 replaying real mainnet block captures (`SOLCAP01` / Firedancer test vectors), with `Svm.Exec.executeBlock_eq` proving behavioral identity across arbitrary `ProgramCache` states and feature-flag invalidations.
  2. **`lean-svm-jit` (`726` standard-axiom theorems across `LeanSvmJit` + `equiv-asymmetric-svm`, `0` external deps):**
     - Proves instruction-by-instruction equivalence (`SvmStepEquiv.stepInsn_equiv_svm_step`) to `lean-svm`, multi-threaded `DualMappedLazyArena` safety (`LazyArenaConcurrency.no_use_after_reset`, refuting pre-fix race `old_3539e8f4_protocol_unsafe`), and modular multi-block CFG refinement (`WholeProgramSoundness.cfgComposition_sound`).
     - Self-compiles a standalone **25 KB `-fPIC` x86-64 ELF64 shared library (`libleansvm_jit.so`, `0 DT_NEEDED`, strict `W^X`) directly from Lean 4 without LLVM, `clang`, or `rustc`** (`ElfX64.lean`, `SelfCompile.lean`).
     - Runs a kernel-verified translation validator (`X64Decoder.ProdInsn` 115-variant x86-64 decoder + `TranslationValidator.validateArtifact`) across **10 real mainnet ELFs** (`93,510` reachable blocks, `1,591,164` Rust-emitted x86-64 instructions across Pinocchio, Pump.fun, and Jupiter v6), semantically certifying **`79,038 / 93,510` (`84.5%`)** blocks while candidly reporting **`14,472 / 93,510` (`15.5%`)** blocks (multi-branch Hwu superblocks with internal side-exits, mixed stack-spill + register-pressure blocks, and SIB-indexed Direct Mapping helpers) as `struct_only` and maintaining 46 rounds of bespoke pattern lemmas (`r17_*`..`r46_*`).
- **How `AuroraIslaris` + `AuroraDimSum` + `SlottedEgglog` Upgrade It:**
  1. **`84.5%` $\to$ `100%` `--strict` Mainnet Semantic Coverage Without Round-by-Round Pattern Lemmas:** Instead of hand-authoring syntactic block matchers for every new JIT peephole round, `AuroraIslaris` lifts each decoded `ProdInsn` Hwu superblock (with arbitrary internal side-exits and `[rbp - 48]` / biased `rcx = host_r10 - 128` stack spills) and SIB Direct Mapping helper into `evalLi` goals discharged automatically by `SlottedEgglog` (`KnownBits` + `RangeInt`) + `bv_decide` (`R_lrat_rup`)—turning `validateArtifactStrict` green on all `93,510 / 93,510` mainnet blocks!
  2. **Zero-LLVM Self-Compilation Template for `< 150 KB` `aurorac-micro`:** `LeanSvmJit/ElfX64.lean`'s verified `-fPIC` `0 DT_NEEDED` `W^X` ELF64 emitter provides the exact binary linker substrate for emitting standalone `aurorac-micro` directly from Lean-hosted `AuroraCore`, while `AuroraDimSum` types `libleansvm_jit.so`'s `DualMappedLazyArena` as a first-class wrapper $\lceil \cdot \rceil_{\text{SBPFv3} \leftrightharpoons \text{Elf64}}$.

### 5.2 Turchin driving and the second-projection goal

> **Implementation update · 2026-12-20.** [The loop compiler](../Aurora/Rewrite/FutamuraLoop.lean) proves both the fixed counter guest and `futamura2_specialize_any_guest_sound` for successful checked specializations. [The latter](../foundations/03-staging-nbe-and-supercompile.md) covers an exit or fuel exhaustion. Total compiler generation remains open.

- **What Already Exists in Lean 4 (`0` external deps):**
  1. **Constructive Kruskal WQO & Soundness/Completeness Refutations (`Turchin/{Wqo, Audit, Check, Completeness, TransientAudit}.lean`):** Plain-Lean Nash-Williams proofs of infinite Ramsey, Higman's lemma, and ranked/subword Kruskal's Tree Theorem (`embed_wqo_on_ranked_sig`, `embedSubword_wqo_on_sig`); refutations of naive positive supercompilation (`Audit.not_preserves`), positional antichains (`not_embed_wqo_on_sig`), fuel-bounded whistles (`positive_every_fuel_fails`, `TransientAudit.every_fuel_fails`), and naive graph-checker completeness on hoisted strict guards (`not_checkGraph_complete`, repaired via `hoist_head`); plus a kernel-proved bidirectional residual-graph verifier (`Check.checkGraph_sound`).
  2. **Degree-Indexed Spine Metacode (`Turchin/{Metacode, RouteC}.lean`):** Replaces naive AST quotation (`quoteTm`, asymptotic blowup factor $c = 6$, tower sizes `[9, 51, 305, 1829]`) with `let`-shared degree-indexed spine quotation (`quoteC`: **`size_quoteC : size (quoteC t) = size t`**, factor $c = 1$, tower sizes `[9, 15, 17, 17]`).
  3. **Template-Free 2nd-Futamura Self-Application (`Turchin/{Onion, Separate}.lean`):** Diagnoses the three self-driving blowup layers (`tmSize`, `fvRev`, and `substTm`/`matchApp` scanning elevated syntax) and achieves **terminating online self-application `supercompile(supercompile, interp)`** without pre-compiled template rules (`Separate.lean`: isolating calls controlled by elevated data into fresh configurations + Turchin-1988 embedded-ancestor stack cuts, yielding an 88-rule compiler at 20–40× fewer unfoldings).
- **How `SlottedEgglog` + `Check.checkGraph_sound` Close `turchin`'s Remaining Open Problems (`OPEN.md`):**
  1. **Algebraic Peeling & Disequality Propagation Inside Driven Configurations:** `Separate.lean` could not peel open algebraic subterms (`Add(Lit(2), X)`) and `Negative.lean` (KMP 3-state automaton via disequality restrictions) lacked a general soundness theorem. Running **untrusted `turchin` driving + Kruskal whistle + `Separate` stack cuts** around **`SlottedEgglog` e-class normalization** peels algebraic/bitvector/ring expressions and propagates positive/negative branch facts simultaneously!
  2. **Translation Validation Over Monolithic Totality (`ScTotalPreserves` Dissolved):** Neither `Separate.lean`, `Termination.scTotal`, nor `Negative.sc` needs a fragile 10,000-line intrinsic soundness proof: every residual program emitted by `turchin + SlottedEgglog` emits a **bidirectional `Check.checkGraph_sound` + `SlottedCert3` + `LoopRelationCert` certificate** verified in milliseconds by Lean 4.37+ and `aurorac-micro`, while `RouteC.size_quoteC` directly underwrites `AuroraCAM`'s $c = 1$ `CamHandle` level-0 self-levitation!

### 5.3 `lean-audit-kit` (`v4.37.0-rc2`): Compiled-IR FBIP Verification, Kernel Heartbeat Profiling & Twin Gate

Already running on **Lean `4.37.0-rc2`**, `lean-audit-kit` (`LeanAudit/{IRFbip, Ownership, AlgoPathology, KernelProfile, Twins, ProofHealth, Graph}.lean` + `rust/src/twins.rs`) becomes `dwwn`'s mandatory static CI gate across the Lean 4.37+ monorepo:
1. **Compiled LCNF/IR FBIP Enforcement (`IRFbip`, `Ownership`):** Inspects actual Lean 4.37 compiler `.ir` artifacts (`ir.sharing`, `ir.deforest`, `ir.liveCapture`, `ir.tailModuloCons`) to verify that `SkewRig` `uniq` / `CreditStore` functions compile with **zero unexpected RC `inc`s, zero loop-allocated aggregates, and zero escaping live-reference closures**—catching any mismatch between logical FIP grades and Lean's LCNF lowering!
2. **Asymptotic Cost & Tactic-in-Loop Detection (`AlgoPathology`):** Tracks interprocedural argument-flow recursion degrees (`outer#3 → helper#2 → walk#2`, flagging hidden $O(N^2)/O(N^3)$ nested traversals across specializations and `ir.evalTactic` loops).
3. **Kernel Replay Heartbeat Clustering (`KernelProfile --kernel`):** Ranks theorems and proof heads (`decide`, `refl`, `Eq.rec` clusters) by raw kernel heartbeats, catching accidental unfolding spikes early and steering them to `AuroraCore` Controlled Unfolding + `CertCut` (`R_lrat_rup` / `SlottedCert3`).
4. **Cross-Lake & Lean/Rust Semantic Twin Elimination (`Twins`):** Detects duplicate definitions across Lake workspaces and Rust crates (`--fail-on P0`), mechanically enforcing Single-Source Law #1 as we collapse 112 legacy crates down to `AuroraCore` + `dwwn-accel`.

### 5.4 `lean-transport`: Automated Shadow-`.olean` Proof & Representation Transport Powered by `AuroraLithium`

`lean-transport` (`Transport/{Driver, Worker, Census, Text}.lean`) re-elaborates the exact topological reverse-dependency cone of any representation or specification edit using isolated shadow `.olean`s (never mutating `.lake`, continuing past broken proofs via isolated `sorryAx` recovery so one break never masks downstream breaks), regenerates `-- transport:gen` single-source blocks from live Lean `def`s, audits `#guard` pin changes (`old -> new`), and repairs broken proofs via `--rename`, `--rewrite`, `--lemma`, `omega`, and `grind`.

Welding `lean-transport` directly into `dwwn`'s Lean 4.37+ workflow yields two immediate force multipliers:
1. **Empirical Spec-Sensitivity & Blast-Radius Gate (`--no-repair`):** Running `transport --no-repair` after mutating a circuit or protocol specification verifies **anti-vacuity** across the entire monorepo (*does breaking the spec reliably turn its downstream theorems `broken`?*), while confirming `AuroraCore` Controlled Unfolding's `Obend.Slot.read_blocked_exact` zero-invalidation boundary on sealed helpers!
2. **Automated Substructural & Circuit Proof Repair (`--tactic aurora_lithium`, `--tactic slotted_egglog`):** Adding `AuroraLithium` (`evalLi .check`) and `SlottedEgglog` (`checkSlottedCert3`) to `Transport/Worker.lean`'s reproof ladder lets `lean-transport` carry stateful systems proofs, `Umem` frame invariants, and ISA/circuit equivalence theorems automatically across `DataRefinement` representation changes (such as widening a digest or splitting hot/cold `TableSchema` columns).

---

## 6. Concrete Lean 4.37+ / `AuroraCore` Mechanization Blueprint (~250 LoC)

Using Lean 4.37+'s `module` system (`0` `Classical.choice`, `0` `Axiom K`, `0` `Quot.sound`, `0` `unsafe`), the three engines land cleanly in Stage 0–1:

```lean
module

public import Aurora.Core.Syntax
public import Aurora.Core.BunchedUmem
public import Aurora.Poly.Cells

public section

namespace Aurora.Automation

set_option autoImplicit false

/-! ### 1. `AuroraLithium`: Radix-Keyed Spatial Contexts, `WPC` Crash Cuts & Zero-Backtracking `evalLi` -/

/-- Canonical unique spatial keys guaranteeing `AtMostOneRelatedAtom` in `Δ` (`0` frame-split search). -/
inductive SpatialKey where
  | reg      (v : VarId)
  | credit   (d : VarId)
  | lease    (slot : UInt32) (gen : UInt64)
  | umem     (path : NibblePath)                  -- 16-ary PrefixUmem nibble address
  | isaReg   (arch : ArchId) (regId : UInt16)
  | memSlice (baseSym : VarId) (byteLen : SymNat)
  deriving DecidableEq, Ord, Repr

structure LiAtom where
  key     : SpatialKey
  grade   : FIPGrade                              -- .uniq | .lin | .linExactOnce (`lin_!`)
  tyTag   : TyTag
  indices : Array CoreTerm                        -- CN-scoped refinement indices
  deriving DecidableEq, Repr

/-- Left-goals `H` (forbidding `∧`, `∀`, `-*` so left of `*` and `-*` reduces in place to keyed atoms). -/
inductive LiLeft where
  | emp   : LiLeft
  | pure  : CoreTerm → LiLeft
  | atom  : LiAtom → LiLeft
  | sep   : LiLeft → LiLeft → LiLeft
  | exIdx : AlgSort → LiLeft → LiLeft             -- De Bruijn index; checked by `checkCnGhostScoped`

/-- Goal-directed `AuroraLithium` formulas including 6-cut `WPC` and `RefinedProsa` TigerStyle budgets. -/
inductive LiGoal where
  | top     : LiGoal
  | basic   : BasicStmtOrSub → LiGoal
  | sepL    : LiLeft → LiGoal → LiGoal
  | wandL   : LiLeft → LiGoal → LiGoal
  | conj    : LiGoal → LiGoal → LiGoal
  | allG    : AlgSort → LiGoal → LiGoal
  | exSeal  : AlgSort → LiGoal → LiGoal
  | wpcStep : TigerBudget → ( crashInv : LiGoal ) → IoOrIsaOp → (AnsTag → LiGoal) → LiGoal

inductive AbductMode | check | infer deriving DecidableEq

structure LiOut where
  abducedDelta : RBMap SpatialKey LiAtom compare
  pureVcs      : Array (PersistentZone × CoreTerm × CertCut)

/-- 512-byte tear-radius + unsynced-parent + sticky-`EIO` crash modality (`C_tear^pre` / `C_tear^mid`). -/
def applyTearCrashModality (phase : CrashCutPhase) (op : Option IoOrIsaOp)
    (delta : RBMap SpatialKey LiAtom compare) : RBMap SpatialKey LiAtom compare :=
  delta.foldl (init := {}) fun acc k a =>
    match classifyCrashSurvival phase op a with
    | .volatileDrop       => acc
    | .durableKeep a'     => acc.insert k a'
    | .torn512 aTorn      => acc.insert k aTorn
    | .poisonStickyEio aP => acc.insert k aP

/-- Deterministic, zero-backtracking `AuroraLithium` checker & `Quiver` bi-abductive synthesizer. -/
def evalLi (mode : AbductMode) (rules : DiscrRules) (certs : CertSupply)
    (phi : PersistentZone) (delta : RBMap SpatialKey LiAtom compare) :
    LiGoal → Except LiDiagnostic LiOut
  | .top =>
    if hasUnconsumedExactOnce delta then .error (.leakedLinearObligation delta)
    else .ok ⟨{}, #[]⟩
  | .conj g1 g2 => do
    let o1 ← evalLi mode rules certs phi delta g1
    let o2 ← evalLi mode rules certs phi delta g2
    mergeCompatibleAbductions o1 o2
  | .sepL (.sep h1 h2) g =>
    evalLi mode rules certs phi delta (.sepL h1 (.sepL h2 g))
  | .sepL (.pure prop) g => do
    let (phi', subst, residualOpt, cert) ← solveInjectiveSealsAndFetchCert phi prop certs
    let o ← evalLi mode rules certs phi' (substDelta subst delta) (substGoal subst g)
    pure { o with pureVcs := match residualOpt with
                             | none => o.pureVcs
                             | some vc => o.pureVcs.push (phi', vc, cert) }
  | .sepL (.atom want) g =>
    match extractSpatialKey delta want.key with
    | some (haveAtom, deltaRem) =>
      evalLi mode rules certs phi deltaRem (.basic (.subsume haveAtom want g))
    | none =>
      match mode with
      | .check => .error (.missingSpatialKey want.key want.tyTag)
      | .infer => do
        let o ← evalLi mode rules certs phi delta g
        pure { o with abducedDelta := o.abducedDelta.insert want.key want }
  | .wpcStep budget crashInv op k => do
    let budget' ← subtractTigerBudget budget (opCost op)
    let oPre  ← evalLi mode rules certs phi (applyTearCrashModality .beforePhys (some op) delta) crashInv
    let oMid  ← evalLi mode rules certs phi (applyTearCrashModality .afterPhys  (some op) delta) crashInv
    let oCont ← evalAllAnswers mode rules certs phi delta op budget' crashInv k
    mergeAllAbductions #[oPre, oMid, oCont]
  | g => stepRemainingDeterministicCases mode rules certs phi delta g

/-! ### 2. `AuroraDimSum`: Choice-Free Bipolar Choice Trees (`BiCTree`) & Semantic Wrappers -/

/-- One layer of a Bipolar Choice Tree (`Codata⁻` step functor; `0 Classical.choice`, `0 Axiom K`). -/
inductive BiCTreeF (E_out : OutSig) (E_in : InSig) (R : Type) (X : Type) : Type where
  | ret     (v : R)
  | tau     (next : X)
  | visOut  (tag : E_out.Tag) (payload : Data (E_out.Req tag)) (k : Data (E_out.Resp tag) → X)
  | visIn   (arms : (tag : E_in.Tag) → Data (E_in.Req tag) → X)
  | brDem   (stepped : Bool) (arity : Nat) (k : Fin arity → X)
  | brAng   (stepped : Bool) (witDesc : GIDesc) (k : Data witDesc → X)

/-- Decentralized module over state `S` with constructive step relation into `BiCTreeF`. -/
structure DimSumMod (E_out : OutSig) (E_in : InSig) (R : Type) where
  State : Type
  init  : State
  step  : State → BiCTreeF E_out E_in R State

/-- Horizontal polarized `System D` event link (`M₁ ⊕_I M₂`) synchronizing `visOut` with `visIn`. -/
def linkHorizontal (I : LinkProtocol E1_out E1_in E2_out E2_in E_out E_in)
    (m1 : DimSumMod E1_out E1_in R) (m2 : DimSumMod E2_out E2_in R) :
    DimSumMod E_out E_in R :=
  I.composeStateMachines m1 m2

/-- Kripke + Angelic ABI/Memory-Model Semantic Wrapper `⌈M⌉_{S₁ ⇌ S₂}` (e.g., `L ⇌ Elf64`, `L ⇌ RTL`). -/
def wrapSemantic {World : Type} (W : KripkeAngelicBridge World E_inner_out E_inner_in E_outer_out E_outer_in)
    (m : DimSumMod E_inner_out E_inner_in R) :
    DimSumMod E_outer_out E_outer_in R :=
  W.wrapModule m

/-! ### 3. `SlottedEgglog`: Typed Flexible-Arity Slot Trace + Lattice `CertCut` Verifier -/

/-- Certified lattice fact queried along the extracted winning path (`KnownBits`, `Range`, `Norm < q/2`, `MBP`). -/
structure VerifiedLatticeFact where
  slotTypes : Array AlgSort
  target    : SlottedDag
  predicate : LatticePred                         -- e.g. `.knownZeroMask 0xFF00` | `.linfNormLt halfQ`
  proofCut  : CertCut                             -- `.lrat trace` | `.farkas weights` | `.mbpEquiv canon`

/-- Wu & Sullivan 9-label typed slot-equivariant rewrite & container trace step. -/
inductive SlottedStep9 where
  | ruleApp        (ruleId : RuleId) (slotSubst : Array SlottedDag) (guardFactIdx : Option Nat)
  | congrPort      (op : OpId) (portSteps : Array Nat)
  | bagPermute     (op : OpId) (perm : Array Nat)                 -- certified AC bag multiset equality
  | setDeduplicate (op : OpId) (proj : Array Nat)                 -- certified ACI set collapse
  | kernelContract (srcStep : Nat) (liveSlotMask : BitVec 64)     -- drops unused slots from interface
  | symAlign       (srcStep : Nat) (autPerm : Array Nat)
  | gammaDeadPrune (selZeroFactIdx : Nat) (keptBranch : Bool)     -- preserves `slottedLutSafe`!
  | commitCutSlide (dir : CommitSlideDir) (pureNoEffectProof : Nat)
  | trans          (leftStep rightStep : Nat)

structure SlottedCert3 where
  facts : Array VerifiedLatticeFact
  steps : Array SlottedStep9
  root  : Nat

/-- Millisecond linear-pass verifier (`O(|cert|)`; zero e-graph or Datalog engine in the TCB!). -/
def checkSlottedCert3 (env : GlobalEnv) (src tgt : SlottedDag) (cert : SlottedCert3) : Bool :=
  checkAllLatticeFacts env cert.facts &&
  replaySlottedSteps9 env cert.facts cert.steps cert.root == some (src, tgt) &&
  decide (guiraudHeat tgt < guiraudHeat src)

end Aurora.Automation
end
```

---

## 7. Anti-Vacuity Falsifiers, Quantitative Proof-Burden Collapse, and Milestones

### 7.1 Mandatory Mutation Falsifier Suite (`JudgeSpec` Non-Vacuity)

Every rule family in `AuroraLithium`, `AuroraDimSum`, and `SlottedEgglog` is paired in Lean 4.37+ with executable mutation falsifiers proving its side conditions are load-bearing:

1. **`falsifier_missing_parent_dir_sync_fails_wpc`:** Removing `posixSyncParentDir` (or ancestor sync depth) from `provisionGenesis` causes `evalLi` to reject at `C_tear^mid` with an explicit `.enoent` post-power-loss trace.
2. **`falsifier_early_cancel_lease_leak_rejected`:** Returning `uniq Buf[i]` on `requestCancel` before terminal `CQE` (`!MORE` + `NOTIF`) violates `CancelingLease :^lin_!` subsumption and is rejected in $O(1)$ by `evalLi`.
3. **`falsifier_unguarded_zero_trip_wrap_and_dirty_zmm_rejected`:** Entering a bottom-tested `.rlib` loop symbol at `n = 0` without verifying the compiled wrapper's `test rdx, rdx; jz` guard, or omitting `vzeroall` before `ret`, fails `AuroraIslaris` check at `Jump?` wrapper exit.
4. **`falsifier_unconfined_foreign_module_breaks_unhardened_link`:** Linking an untrusted `Mod(C99_VIP)` peer performing `*(usr + 1) = hash(0)` directly against `Mod(C99_VIP)` fails `RobustDimSum` verification, whereas linking across $\lceil \cdot \rceil_{\text{hard}}$ (`SMMUv3` Stage-2 / `CapNode` guard) succeeds via semantic back-translation.
5. **`falsifier_norm_wrap_and_dead_gamma_lut_hoist_rejected`:** A `SlottedCert3` trace attempting to fold `Ring71` vectors with `NormCoeffect ≥ q / 2` or hoist a partial `lutQuery` out of an unproved `gammaMux` arm without a valid `selZeroFactIdx` `CertCut` returns `checkSlottedCert3 = false`.

### 7.2 Projected proof-burden reduction

| Subsystem | Legacy Handwritten Verification Burden | Under `AuroraLithium` + `AuroraDimSum` + `SlottedEgglog` | Mechanism Driving the Collapse |
|---|---|---|---|
| **Crash-Atomic WAL & ZNS Storage** (`PosixCrashWal` + `JournalCrash` + `fn` durability) | `12,078` LoC (`PosixCrashWal`) + `~38,000` LoC (`fn` `:b`/`:c` + `DN/News`) | **`~450` LoC** of `[al::wpc_spec]` sketches (`> 100×` reduction) | `evalLi` 6-cut `C_tear` crash modality + `Quiver` frame abduction + `bv_decide` / `R_farkas` side conditions |
| **57-Table TigerStyle Columnar State & Ring Leases** (`fn` + `dragons-net`) | `~91,000` LoC ACL2 + `142,510` LoC `dragons-net` | **`~1,800` LoC** in `AuroraCore` $L \leftrightarrows K$ (`> 120×` reduction) | 16-ary `PrefixUmem` nibble lookup (`O(1)` automatic framing), `lin_!` lease tokens, `RefinedProsa` `WCET` coeffects |
| **Post-`rustc` `.rlib` SIMD, `lean-svm-jit` Hwu Superblocks & Sail/EVM/SPIR-V TV** | `2,931` LoC (`SydTv`, 5 fns) + 46 rounds of manual `lean-svm-jit` peephole lemmas (`15.5%` `struct_only`) | **`~450` LoC** for **all ~20** `dwwn-accel` kernels + **`100%` `--strict` mainnet `lean-svm-jit` blocks** | `AuroraIslaris` Stage-1 NbE micro-trace pruning (`0 Isla` TCB) + `evalLi` + `SlottedEgglog` + `R_lrat_rup` |
| **Cross-Language FFI & Hardware Co-Design** (`L` + `.rlib` + `libleansvm_jit.so` + `Pancake` + `RTL` + `VOPR`) | Ad-hoc per-pair bridges; `main`-only CakeML wall; `58/263` `fn` roots | **`~600` LoC** reusable `BiCTree` wrappers (`O(N)` instead of `O(N^2)`) | Choice-free `BiCTree` in Mode $K$ + `System D` cut + `RobustDimSum` SMMUv3/MPU back-translation |
| **Online Supercompilation & Lattice Equality Saturation** (`SlottedEgraph` + `Slab*` + `turchin`) | `3,320` LoC syntactic pass + `~14,000` LoC `Slab*` passes + open `ScTotalPreserves` | **`~380` LoC** trusted `checkSlottedCert3` + `Turchin.Check.checkGraph_sound` | Untrusted `turchin` (`Separate` + Kruskal WQO + $c=1$ `quoteC`) + `SlottedEgglog` `:merge` lattices $\to$ `< 2 ms` cert replay |

### 7.3 Phased Implementation Milestones Inside Lean 4.37+

- **Milestone M1 (`~260` LoC in Lean 4.37+ `Aurora/Automation/Lithium.lean` + `lean-audit-kit` CI wiring):** Implement `SpatialKey` 16-ary `PrefixUmem` radix extraction, `checkCnGhostScoped`, deterministic `evalLi` (`.check` and `Quiver` `.infer` modes), and dual `bv_decide` (`R_lrat_rup`) / `R_farkas` / `grind` VC discharge; prove `evalLi_sound` (`0 Classical.choice`) and enforce `lean-audit-kit --compiled --kernel --fail-on P0` (`IRFbip`, `KernelProfile`, `Twins`) across all Stage-0 modules.
- **Milestone M2 (`~240` LoC in `Aurora/Automation/CrashAndIslaris.lean`):** Add `applyTearCrashModality` (`:before-physical` / `:after-physical` 512 B tear + sticky `EIO` + parent-dir sync), `RefinedProsa` `TigerBudget` accounting, and `AuroraIslaris` micro-trace rules over Stage-1 NbE-reflected x86-64/Arm64/RV64-Sail/sBPF/EVM/SPIR-V instructions; verify all ~20 `dwwn-accel` kernels (including compiled `n == 0` wrappers) and close `lean-svm-jit`'s remaining `14,472` (`15.5%`) `struct_only` mainnet Hwu superblocks & SIB Direct Mapping helpers under `validateArtifactStrict`.
- **Milestone M3 (`~280` LoC in `Aurora/Automation/DimSum.lean`):** Mechanize choice-free `BiCTreeF` / `DimSumMod`, `GPaco` constructive simulation $\preceq_{\text{bict}}$, horizontal `linkHorizontal`, semantic wrappers $\lceil \cdot \rceil_{L \leftrightharpoons \text{Elf64}}$ (including `LeanSvmJit/ElfX64.lean` zero-`DT_NEEDED` `W^X` shared objects), $\lceil \cdot \rceil_{L \leftrightharpoons \text{RTL}}$, $\lceil \cdot \rceil_{L \leftrightharpoons \text{VOPR}}$, and `RobustDimSum` SMMUv3/MPU/`CapNode` back-translation.
- **Milestone M4 (`~240` LoC in `Aurora/Automation/SlottedEgglog.lean` + `turchin` & `lean-transport` integration):** Implement `checkSlottedCert3` (`VerifiedLatticeFact` + `SlottedStep9` + Guiraud heat check), couple untrusted `turchin` online driving (`Separate` + $c=1$ `RouteC.quoteC`) with external `SlottedEgglog` saturation emitting `(Check.checkGraph_sound × SlottedCert3)` certificates, and wire `aurora_lithium` + `slotted_egglog` into `lean-transport`'s shadow-`.olean` proof-repair worker.
