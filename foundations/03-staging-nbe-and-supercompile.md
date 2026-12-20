# 03 — Staging, Collapsing Towers, and Supercompilation

**Position in stack:** Metaprogramming, partial evaluation, verified rewriting, Level-0 homoiconic reflection, and reflective-tower layer (`L1b`). Explains how high-level dependent specifications in Lean 4.37+ stage in one pass to zero-overhead `L` code/circuits, how `SlottedEgglog` + `turchin` supercompile `L` programs with millisecond certificate replay, and how every live `Lair` embeds a `< 150 KB` runtime checker/stager (`aurorac-micro`).  
**Connects to:** [01 — Polarized Adjoint Core](01-polarized-adjoint-core.md) · [02 — SkewRig & Bunched Contexts](02-skewrig-fip-and-memory.md) · [04 — Polygraphic Cells & Judges](04-arrows-refinement-and-judges.md) · [06 — OPLSS Hypermechanization](06-oplss-hypermechanization-and-lean-monorepo.md) · [Archaeology 03 — Surface & `aurorac-micro`](../archaeology/03-displayed-self-surface-and-self-hosting.md) · [Archaeology 04 — Live Images](../archaeology/04-delvetalk-and-live-images.md) · [Archaeology 14 — `SlottedEgglog` & `turchin`](../archaeology/14-lithium-dimsum-egglog-systems-automation.md)

---

## 1. Two Complementary Modalities Between $M_s$ and $L \leftrightarrows K$

Historically, staged languages split into two warring camps:
1. **Generative Staging (2LTT — Kovács 2022/2024 `CFTT`; Allais PEPM 2024; Wood TYPES 2025):**
   - Meta-level programs in $M_0$ construct object code $\Uparrow^{M_0}_L A$ via quote $\langle e \rangle$ and splice $\sim c$.
   - Meta-level functions, monads (`StateT`, `ReaderT`, `ExceptT`), typeclass dictionaries (`CommRingOps`, `RecvOps`), and stream combinators **normalize away completely by $M_0$'s Normalization-by-Evaluation (NbE)**, emitting guaranteed closure-free, dictionary-free first-order $L$ code.
   - *Limitation:* Pure 2LTT treats object code opaquely (Kovács's generativity property), so $M_0$ cannot *pattern-match* on an already-built `L` circuit to count its gates, transpose its linear ops backwards, or run equality saturation!
2. **Intensional Contextual Code (`DeLaM` — Hu & Pientka 2024; Jang & Pientka `Elevator` 2024):**
   - Provides the boxed contextual judgment modality $\square(\Delta \vdash_L A)$ together with context variables $(g : \mathsf{Ctx}_L) \Rightarrow T$, allowing $M_{s+1}$ to **recursively pattern-match and transform open object ASTs under binders** in a decidable, normalizing dependent type theory.

`dwwn` equips $M_s$ with **both**—cleanly factored into two stages of compilation, while closing the shallow-HOAS acausal foresight loophole (`Obend.Slot.Proofs.Protocol.foresight_iff_names_separate`, [Archaeology 05 §4.4](../archaeology/05-obend-clairvoyance-ltuo-and-evolution.md)):
1. **Stage A (Extensional NbE Staging, $\Uparrow^{M_0}_L A$):** Eliminates all higher-order abstractions, monads, typeclasses, open-recursive LTUO/Bracha–Cook mixin layers (`0` factor-8 runtime `mix` wrapper overhead!), and interpreter towers in **one pass** via Wood's LNL Adjoint NbE, producing canonical ANF/System-D $L$-code whose semantic equivalence to the $M_0$ generator holds by judgmental $\beta\eta$-conversion (zero fuel, zero per-program `receive_hom` boilerplate!).
2. **Stage B (Reification into Bunched Intensional Code, $\mathsf{reify} : \Uparrow^{M_0}_L A \to \square(\Phi \mathbin{;} \Delta \vdash_L A)$):** Freezes the staged ANF DAG into inspectable first-order contextual syntax. Because every open prover/protocol hole before round-$i$ challenge $r_i$ is typed in a `DeLaM` context $\Phi$ lacking $r_i$, response-indexed acausal hole naming is statically ill-scoped (`no_foresight`), and because $\Delta$ is a two-zone spatial `*`-bunch ([02 §3.5](02-skewrig-fip-and-memory.md)), `DeLaM` pattern inversion decomposes $\Delta$ deterministically in $O(|e|)$ with **zero usage-vector search**!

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

1. **128-Bit Cache-Aligned Hash-Consed DAG Arenas (`AuroraCAM`, Upgrading `Obend.Lower.ExprCAM`):**
   - Overcoming `ExprCAM`'s 16-bit (`65,536`-node) child-index ceiling and preventing `AnTT`'s 32-bit wraparound bugs ([Archaeology 03 §4.2](../archaeology/03-displayed-self-surface-and-self-hosting.md)), `AuroraCAM` stores every AST/ANF node as a 16-byte `CamNode128` (`CamSummary64` + `CamPayload64`, 4 nodes per cache line) with overflow-checked 31-bit `SharedCAM` (`< 2^31`, zero-copy `uniq ⟶ omega` frozen!) vs. worker-local `ScratchCAM` (`≥ 2^31`, 1-instruction bump reset) handles.
   - `CamSummary64` packs `tag(6b) | grade(3b) | looseB(1b) | localF(1b) | sealSym(1b) | maxLooseBVar(16b) | hash36(36b)`, delivering **1-cycle structural equality** (`h1 == h2`), **1-cycle closed AND open (`cutoff > maxLooseBVar`) substitution bypasses**, **1-cycle `sealSym == 0` phase-invariance memo hits**, and zero-relocation `.aur` `mmap` loading.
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
3. **Zero-Abort Non-Quiescent Cut-Point Decompilation, State Migration & Turtle Hot-Swapping (Houyhnhnm Ch. 4–5, Closing `delvetalk2` `Carry.lean`'s Wall):**
   - In `delvetalk2`, syntax-preorder `CheckpointV3` coupling forced world upgrades (`carry`) to drop or refuse parked async continuations ([Archaeology 04 §5–§6](../archaeology/04-delvetalk-and-live-images.md)). `dwwn` solves live mid-flight hot-swapping across four typed layers:
     1. *Spatial Cut-Point Factorization (`P_released * P_held`):* At every yield site $y \in \mathcal{Y}$, shared `P_released` already satisfies `Inv` while `SoonSlot(idx, gen)` stores a closure-free `64–256 B` first-order SSA tuple `(y, Tuple(Γ_y))` split across `(Φ ; Δ)`.
     2. *Per-Cut-Point Turtle Frame Transports:* Lowering a turtle $I : A \to C$ induces `DataRefinement` pairs $(\alpha_S, \gamma'_S)$ on quiescent state **and** $(\alpha_y, \gamma'_y)$ on every finite cut-point context $\Gamma_y$, rewriting parked `SoonSlot` frames in place (`frame_C ↦ γ'_y(α_y(frame_C))`) without touching `(idx, gen)` or 48-byte `SoonPortHeader`s!
     3. *Linear Continuation + Contravariant Response Lenses ($m_{\text{cont}}$):* Live `upgradeVk` schema changes supply $m_{\text{cont}} : (\Gamma_y^{\text{old}} \otimes P_{\text{held}}^{\text{old}}) \multimap_L \Sigma y'.\; (\Gamma_{y'}^{\text{new}} \otimes P_{\text{held}}^{\text{new}}) \otimes \square_L(\mathsf{Resp}_y^{\text{old}} \multimap_L \mathsf{Resp}_{y'}^{\text{new}})$, making silent escrow drops ill-typed while adapting replies from already-notified remote peers.
     4. *Fixed Physical DMA Lease Steward:* `uniq Buf[i]` and `InFlightLease(i, g)` sit in a ~400-LoC Sans-IO Lease Steward *below* the swappable turtle (`cancel_never_releases`), so same-host turtle swaps leave `io_uring`/`sDDF` DMA uninterrupted!
4. **Level-0 Homoiconic Resident Toolchain (`aurorac-micro < 150 KB` Inside Every `Lair`):**
   - Via `LevitationSelf` (`TypedCode` erasing to one 32-bit `CamHandle`, [Archaeology 03 §5](../archaeology/03-displayed-self-surface-and-self-hosting.md)), the entire self-hosted `AuroraCore` kernel, `CertCut` replayers, Wood LNL NbE stager, Turchin supercompiler, and multi-target `L` emitter compile to **~134 KB (`< 150 KB`)** of zero-GC machine code pinned in three `64 KB` `!roShoutPage` leaves—allowing any live `Lair` to spawn arbitrary-depth monitors-of-monitors (`execVerifiedL` in `Comp`, zero universe bump, artifact-retaining `HouyhnhnmMonitor` + zero-`EPERM` `inHoneypot` virtualization!) and re-compile turtles on-device in `< 2 ms`.
5. **Hermetic Reactive Build System in the Unified Lean 4.37+ Monorepo (Houyhnhnm Ch. 9):**
   - Inside our single-`lakefile` Lean 4.37+ monorepo (`module` / `public section` / `@[expose]`), compilation and artifact emission collapse into pure deterministic $M_0$ staged functions keyed by recorded-read dependency traces (`trace_sound_exact`)—sharing one warm `.lake/build` cache across all libraries and parallel agent lanes while reproducing artifacts bit-for-bit across machines.
