# 03 — Staging, Collapsing Towers, and Supercompilation

**Position in stack:** Metaprogramming, partial evaluation, verified rewriting, and reflective-tower layer (`L1b`). Explains how high-level dependent specifications collapse in one pass to zero-overhead `L` code/circuits, and how intensional supercompilers rewrite `L` programs inside the logic.  
**Connects to:** [01 — Polarized Adjoint Core](01-polarized-adjoint-core.md) · [02 — SkewRig & Sharing Shifts](02-skewrig-fip-and-memory.md) · [04 — Arrows & Judges](04-arrows-refinement-and-judges.md) · [Machines: ISA Lifters](../machines-and-silicon/01-isa-lifting-and-binary-tv.md)

---

## 1. Two Complementary Modalities Between $M_s$ and $L \leftrightarrows K$

Historically, staged languages split into two warring camps:
1. **Generative Staging (2LTT — Kovács 2022/2024 `CFTT`; Allais PEPM 2024; Wood TYPES 2025):**
   - Meta-level programs in $M_0$ construct object code $\Uparrow^{M_0}_L A$ via quote $\langle e \rangle$ and splice $\sim c$.
   - Meta-level functions, monads (`StateT`, `ReaderT`, `ExceptT`), typeclass dictionaries (`CommRingOps`, `RecvOps`), and stream combinators **normalize away completely by $M_0$'s Normalization-by-Evaluation (NbE)**, emitting guaranteed closure-free, dictionary-free first-order $L$ code.
   - *Limitation:* Pure 2LTT treats object code opaquely (Kovács's generativity property), so $M_0$ cannot *pattern-match* on an already-built `L` circuit to count its gates, transpose its linear ops backwards, or run equality saturation!
2. **Intensional Contextual Code (`DeLaM` — Hu & Pientka 2024; Jang & Pientka `Elevator` 2024):**
   - Provides the boxed contextual judgment modality $\square(\Delta \vdash_L A)$ together with context variables $(g : \mathsf{Ctx}_L) \Rightarrow T$, allowing $M_{s+1}$ to **recursively pattern-match and transform open object ASTs under binders** in a decidable, normalizing dependent type theory.

`dwwn` equips $M_s$ with **both**—cleanly factored into two stages of compilation:
1. **Stage A (Extensional NbE Staging, $\Uparrow^{M_0}_L A$):** Eliminates all higher-order abstractions, monads, typeclasses, and interpreter towers in **one pass** via Wood's LNL Adjoint NbE, producing canonical ANF/System-D $L$-code whose semantic equivalence to the $M_0$ generator holds by judgmental $\beta\eta$-conversion (zero fuel, zero per-program `receive_hom` boilerplate!).
2. **Stage B (Reification into Intensional Code, $\mathsf{reify} : \Uparrow^{M_0}_L A \to \square(\Delta \vdash_L A)$):** Freezes the staged ANF DAG into inspectable contextual syntax inside $M_1$, where verified cost folds, backward coterm transposes, Slotted E-Graphs, and supercompilers operate with checkable equivalence certificates!

---

## 2. Wood's Adjoint LNL NbE + `Proto-Quipper-A` Circuit Normal Forms

How do we guarantee that normalizing a higher-order monadic specification in $M_0$ produces a valid substructural `SkewRig` program / box-and-wire circuit DAG without runtime closures?

1. **Separated Environments (Wood, TYPES 2025):**
   - Intuitionistic $M_0$ environments $\Theta \Rightarrow_M \Lambda$ are plain functions $(\forall X,\; \Lambda \ni_M X \to \Theta \triangleright X)$ supporting free duplication and weakening.
   - Substructural $L$ environments $\Gamma \Rightarrow_L \Delta$ are inductively constructed with proof-relevant separating conjunction ($\ast$, graded by `SkewRig` `SubFIP`!), mediated by the meta-level adjoints:
     $$(\mathbf{F}\,T)\,\Gamma \;:=\; \Sigma \Theta.\; (\Gamma \sim_{\omega} \Theta) \times T\,\Theta, \qquad (\mathbf{G}\,T)\,\Theta \;:=\; \Sigma \Gamma.\; (\Gamma \sim_{\omega} \Theta) \times T\,\Gamma$$
2. **ANF Box-and-Wire Normal Forms (`Proto-Quipper-A`, Oct 2025):**
   - Uninterpreted machine/circuit primitives (64-bit `add`/`and`/`mul`, field `mul`/`frob`, `recv`/`draw`/`assertZero`, `Twist` memory ports) act as neutral gate applications $R$, while commuting conversions hoist `let_cell` / `let_share` / tuple-match eliminators outward:
     $$V \;::=\; K \;\mid\; R \;\mid\; \mathsf{let\_cell}\; x = R \;\mathsf{in}\; V \;\mid\; \mathsf{let\_share}\; x = E \;\mathsf{in}\; V \;\mid\; \mathsf{for}\; i < N \;\mathsf{carry}\; s.\; B(i, s)$$
   - Every closed staged term of first-order signature $\Psi \vdash_L \tau_1 \multimap \tau_2$ normalizes to a **flat, closure-free ANF DAG with bounded index families**!
   - Following `Proto-Quipper-A` §6, normalization of the substructural core reduces to normalization of its structural approximation, avoiding brittle Kripke context-splitting logical relations in the kernel proof.

---

## 3. Packed 64-Bit Hash-Consed Arenas & Slotted E-Graphs With Binders

Earlier workshop attempts at verified e-graph optimization (`firstclass/design.md` §3) either blew up memory on unrolled loops or returned their inputs unchanged because classic `egg` lacks bound variables and index slots.

`dwwn` combines two proven techniques for blazing-fast intensional transformation on $\square(\Delta \vdash_L A)$:

1. **64-Bit Packed Hash-Consed DAG Arenas (`Obend/Lower/ExprCAM.lean` + `DataRefinement`):**
   - At runtime (`@[csimp]` refined from the clean inductive `Code` spec), AST/ANF nodes pack into a single unboxed `UInt64` word (`8b tag | 1b hasLooseVar | 23b hash | 16b left | 16b right`), giving $O(1)$ pointer-free structural equality (`handle_a == handle_b`) and $O(1)$ closed-term substitution bypass.
2. **Typed Flexible-Arity Slotted E-Graphs (`PLDI 2025` & `arXiv:2609.03998`, Sept 2026):**
   - Every e-class $c(\$s_1, \dots, \$s_k)$ is parameterized by **explicit slot variables** representing bound family indices (`for i < N`), `let_share` wires, or affine register parameters!
   - Instead of unrolling a 10,000-iteration loop or 64-layer tensor graph into 3,000,000 e-nodes, the slotted e-graph represents the parameterized family in ~300 e-classes, saturating algebraic identities (`GF(2)` shift-mask fusion `SlabMask`, `Aff_M` linear elimination, Matrix Branching Program index composition, `mul + mulhi` pairing, `eq(p, ρ)` subterm factoring).
   - **Untrusted saturation, trusted millisecond replay:** Saturation runs completely outside the TCB (in fast compiled `L` or Rust/GPU search) and emits a compact **Slotted Rewrite Derivation** (`ExactStep` sequence with explicit slot renamings and congruence steps), checked in one linear pass by `AuroraCore`!

---

## 4. Supercompilation (Driving + Positive Information + Loop-to-Family Folding)

Partial evaluation alone unfolds static control; **Turchin supercompilation** discovers uniform loop structure and specializes cross-component pipelines:

1. **Driving with the Derived Zero-Cost Domain:**
   - Rather than ad-hoc per-ISA symbolic domains (`rvlift`'s `Sym`), the abstract domain for any target signature $\Sigma_{\text{alg}}$ is systematically derived as **the quotient of open terms modulo the $0$-cost equational sub-theory** (`Aff_M(Var)` $\times$ known-bits lattice $\times$ deferred constant offset) plus path-condition propagation (`positive information`: inside the true branch of `x == 5` or `off r c != 0`, `x` is replaced by `5` or accumulated into a batched range-exclusion run!).
2. **Homeomorphic Embedding & Whistle $\to$ `Family` / `LoopRelationCert` Folding:**
   - When driving an instruction stream (RISC-V ELF, sBPF, EVM) or recursive protocol receiver hits a repeating configuration $C(i)$ differing from an ancestor $C(0)$ by an affine/automatic index step (`pc` equal, `sp` equal, `ptr' = ptr + stride`, `cnt' = cnt - 1`), the supercompiler folds the trace into a **uniform `for i < N` family** with a Read-Once Matrix Branching Program index map!
   - The untrusted whistle emits a cut-point simulation certificate (`SydTv.LoopRelationCert` + `Exact` body equivalence), verified in one pass without unrolling `N` steps in the verifier.

---

## 5. Collapsing Towers & Full Houyhnhnm Computing

In *Houyhnhnm Computing* (Chapters 2–11), Faré Rideau poses the grand systems challenge: write an activity in clean domain semantics, slide meta-level "turtles" underneath it (orthogonal persistence, capability sandboxing/honeypots, deterministic replay, ZK hiding, hardware vectorization), **collapse the tower to zero runtime overhead**, yet retain the ability to pause a live process, decompile its state, and hot-swap a lower turtle $I : A \to C$ to $I' : A \to C'$.

`dwwn` realizes every requirement structurally without untyped `EM` paradoxes:

1. **Turtles Are Stage-Polymorphic Adjoint Handlers:**
   - A turtle is a functorial interpretation $\mathcal{H} : \forall (m > k),\; \square(\Psi \vdash_m A) \to \Uparrow^m_k (\mathcal{H}_{\text{ty}} A)$ handling an effect signature (`Umem` persistence, `CapGraph` membrane attenuation, `Aff_M` wire buffering, `Hid<E>` VEIL pad masking, `SkewRig` C/sBPF/Slab codegen).
   - Stacking $n$ turtles composes their Wood LNL NbE semantic domains in **one single normalization pass**—zero intermediate AST serialization and zero runtime interpreter dispatch!
2. **Asymmetric Full Abstraction (Mode Parametricity):**
   - Because $m_{\text{base}} < m_{\text{meta}}$ in the mode preorder, base-mode code has **no syntactic or type-level operation** to inspect $m_{\text{meta}}$. By mode parametricity (extending `DisplayedSelf.Mixin.PhaseModule`), a base activity provably cannot distinguish whether its underlying turtle is bare-metal `io_uring`, an omniscient time-travel debugger, a capability honeypot, or a hiding ZK prover!
3. **Live Cut-Point Decompilation & State Migration (Houyhnhnm Ch. 4–5):**
   - Processes execute across typed transactional cut-points (turn boundaries and `SoonSlot` delimited resumptions). Every representation lowering $I : A \to C$ carries a `DataRefinement` abstraction/readback pair $(\alpha : C \to A,\; \gamma : A \to C)$ and linear schema migration $A_{\text{old}} \multimap_L A_{\text{new}}$ (forbidding silent state drops!).
   - At any quiescent cut-point, the meta-monitor lifts live state $c : C$ via $\alpha(c) : A$, applies any linear schema upgrade, and re-collapses through the new turtle $I'$ (e.g. migrating a live `Cell` from laptop native C to a remote `SemVm` ZK keeper or an FPGA accelerator) with zero semantic discontinuity.
4. **Hermetic Reactive Build System = `M_s` Staged Functions (Houyhnhnm Ch. 9):**
   - `scripts/emit-all`, `artifacts.tsv`, Lake, and Cargo build scripts collapse into pure deterministic $M_s$ staged functions keyed by `AuroraCore`'s Controlled-Unfolding recorded-read hashes (`Slot` / `Intention` supports)—content-addressed, demand-driven, and reproducible bit-for-bit across machines.
