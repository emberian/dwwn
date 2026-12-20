# 03 — Staging, `Aff_M(Cell)` Virtualization, Collapsing Towers, and Supercompilation

**Position in stack:** Mode-`M_s` (`M0`) metaprogramming, compile-time linear virtualization, partial evaluation, verified rewriting, and reflective-tower layer (`L1b`). Explains how high-level dependent specifications in Lean `v4.37.1` stage in one pass to closure-free multi-sorted `L ⇄ K` normal forms with **`0` emitted gates for linear algebra** (`Aurora/Meta/Stage.lean`), how `SlottedEgglog` + `turchin` supercompile `L` programs with millisecond certificate replay, and how live `Lair`s embed `< 150 KB` `aurorac-micro` and non-quiescent `SoonSlot` migration.  
**Connects to:** [Normative Architecture](../ARCHITECTURE.md) · [Engineering WorkDAG](../WORKDAG.toml) · [01 — Polarized Adjoint Core](01-polarized-adjoint-core.md) · [02 — SkewRig & Bunched Contexts](02-skewrig-fip-and-memory.md) · [04 — Polygraphic Cells & Judges](04-arrows-refinement-and-judges.md) · [06 — OPLSS Hypermechanization](06-oplss-hypermechanization-and-lean-monorepo.md) · [Proof Machine 01 — Aff_M & MBPs](../proof-machine/01-aff-programs-and-index-mbps.md) · [Archaeology 03 — Surface & `aurorac-micro`](../archaeology/03-displayed-self-surface-and-self-hosting.md) · [Archaeology 04 — Live Images](../archaeology/04-delvetalk-and-live-images.md) · [Archaeology 14 — `SlottedEgglog` & `turchin`](../archaeology/14-lithium-dimsum-egglog-systems-automation.md) · [Archaeology 16 — Quote/Splice Reconciliation](../archaeology/16-spec-review-reconciliation-and-semantics-first-architecture.md)

---

## 1. Three Distinct Cross-Mode Structures Between $M_s$ (`M0`) and $L \leftrightarrows K$

Staged and substructural metaprogramming bring **three mathematically distinct categorical gadgets** into proximity. Conflating them—for example, calling `quote` and `splice` the unit and counit of a type-level adjunction, or equating $\beta\eta$-quotiented generative code with inspectable ASTs—either leaks meta-level closures into runtime types or breaks fusion laws ([Archaeology 16 §1](../archaeology/16-spec-review-reconciliation-and-semantics-first-architecture.md)). `Aurora/Meta/Stage.lean` separates all three cleanly:

1. **Generative 2LTT Staging (`Code A` / $\Uparrow^{M_s}_L A$ — Kovács 2022/2024 `CFTT`; Annenkov–Capriotti–Kraus–Sattler 2023; Wood TYPES 2025):**
   - Meta-level generators in $M_s$ construct object programs via `quote` $\langle e \rangle$ and `splice` $\sim c$: the two mutually inverse sides of the **2LTT CwF-morphism term bijection**
     $$\mathsf{Tm}_L(\Theta \mathbin{;} \mathsf{emp}_\ast, A) \;\cong\; \mathbf{G}(\mathsf{Tm}_L(-, A))(\Theta) \;\cong\; \mathsf{Tm}_{M_s}(\Theta, \Uparrow^{M_s}_L A)$$
     coupled with Wood's environment-presheaf right adjoint $(\mathbf{G}\,U)(\Theta) := U(\Theta \mathbin{;} \mathsf{emp}_\ast)$ (which automatically enforces $\Delta = \mathsf{emp}_\ast$ so shared meta generators cannot smuggle unconsumed linear footprints).
   - Crucially, $\Uparrow^{M_s}_L : \mathsf{Ty}_L \to \mathsf{Ty}_{M_s}$ has **no** left or right type-level adjoint $\mathsf{Ty}_{M_s} \to \mathsf{Ty}_L$: higher-order meta functions `(Code A → Code B) → Code C`, monad stacks (`StateT`, `ReaderT`), and typeclass dictionaries (`CommRingModel`, `RecvOps`) **cannot** reflect into runtime `L` types and normalize away completely at compile time.
2. **Intensional Contextual Code (`DeLaM` $\square(\Phi \mathbin{;} \Delta \vdash_L A)$ — Davies–Pfenning 2001; Hu & Pientka POPL 2025):**
   - Classifies *inspectable concrete ANF/DAG syntax* typed over 3-index bunched contexts $(\Phi \mathbin{;} \Delta)$, admitting open pattern-matching, gate/degree counting (`costStaticCircuit`), WCET extraction (`costDynamicWcet`), backward coterm transposition, and `SlottedEgglog` rewriting.
   - Reification from generative $\Uparrow^{M_s}_L A$ into inspectable `L` normal forms operates strictly across the **closed top-level staging boundary** (`stage`), preserving Stage-A $\beta\eta$ fusion laws inside $M_s$ while preventing acausal foresight (`no_foresight`: holes typed before round-$i$ challenge $r_i$ live in contexts $\Phi$ lacking $r_i$) and decomposing spatial footprints deterministically in $O(|S|)$ (`splitView_support_valid`).
3. **Call-by-Push-Value Process Thunks (`ThunkVal B` / $\uparrow^{M_s}_K B$ — Pédrot–Tabareau `∂CBPV` 2020) & Negative Co-Telescopes:**
   - Suspends active `K` processes, verifier demand pullbacks $\alpha \mapsto W^\top\alpha$, `BiCTree` interaction coroutines, and subtractive half-cuts $A^+ \setminus_\alpha B^-(\hat{\alpha})$ into pure inert $M_s$ values (`ThunkVal B`), enabling $M_s$ schedulers and $G$-mode proofs to index dependent specifications over processes without violating Herbelin's Fire Triangle.

---

## 2. Mode-`M_s` Adjoint LNL NbE + The `Aff_M(Cell)` Virtualizer (`Aurora/Meta/Stage.lean`)

How does Aurora guarantee that staging a high-level algebraic specification, cryptographic receiver, or ISA semantics produces a closure-free multi-sorted `Aurora/Core/Syntax.lean` normal form **without** emitting redundant linear-combination gates or maintaining per-module homomorphism proofs?

1. **Wood's Separated LNL Environments Over 3-Index `SplitCtx`:**
   - Intuitionistic $M_s$ environments $\Theta \Rightarrow_{M_s} \Lambda$ are plain duplicating/weakening functions, whereas substructural $L \leftrightarrows K$ environments are indexed over 3-index relational context splits (`SplitCtx` / `SplitView`), avoiding 1-index `Eq.rec` cast traps.
2. **Compile-Time `Aff_M(Cell)` Linear Virtualization (`0` Gates, `0` Committed Cells):**
   - For every algebraic sort `.alg r` (backed by a lawful `CommRingModel`), the Mode-`M_s` NbE semantic domain represents staged values not as raw AST nodes, but as **formal $M_s$-affine combinations** over live `L` wire cells:
     $$v \in \mathsf{Aff}_{M_s}(\mathsf{Cell}_r) \;:=\; c_0 + \sum_{i=1}^{k} c_i \cdot x_i \qquad (c_0, c_i \in \mathsf{Sig.Carrier}\;r,\; x_i \in \mathsf{Var}_L(\text{.alg } r))$$
   - Ring addition, subtraction, negation, constant folding, XOR/Frobenius linear maps in characteristic 2, and scalar multiplication by statically known $M_s$ constants execute **purely in `Aff_M(Cell)` at compile time**, emitting **`0` `L` arithmetic gates and `0` committed trace cells**!
3. **ANF Let-Insertion Monad & `stage_sound` Proved Once (`#verify_executable`):**
   - An ANF let-insertion monad spills a virtual `Aff_M(Cell)` combination into a bound `L` variable **only** when forced by:
     - a non-$M_s$-linear multiplication $v_1 \cdot v_2$ (where neither operand is a static $M_s$ constant),
     - an explicit degree-resetting `shiftCommit` (`↓⁺`) cut,
     - a straight-line cross-regime `bridgeCut` bit-witness boundary, or
     - a control-flow merge (`gammaMux` / `thetaLoop` / `parCommit`), while binding shared multi-use expressions once via `letVal` (`↓_need`) so NbE never duplicates sub-DAGs.
   - **One Master Soundness Theorem (`stage_sound`):** `Aurora/Meta/Stage.lean` proves **`stage_sound` once** (`#verify_executable`, `0 Classical.choice`, `0` single-sorted Region twins) relating staged `M_s` evaluation directly to `Aurora.Core.Syntax.evalSem`. Stage-2 Futamura ISA lifting (`Sail` RV64GC/V/H + [`Aul4/KernelSpec.lean`](../Aul4/KernelSpec.lean) `hoisted_twostage_tlb_sound`, `Svm` sBPF, `Jaune` EVM) and `AuroraChoreo` protocol receivers inherit verified lowering from this single theorem.

---

## 3. `65535`-Saturated `CamSummary64` Arenas & Slotted E-Graphs ([`Aurora/Core/ABTAndCAM.lean`](../Aurora/Core/ABTAndCAM.lean))

Intensional analysis, `ConvDag` checking, and e-graph replay operate over hash-consed DAG arenas designed for 1-cycle fast paths without bitfield-wraparound or hash-collapse bugs:

1. **128-Bit Cache-Aligned Hash-Consed DAG Arenas (`AuroraCAM` & `CamSummary64`):**
   - Every arena node occupies a 16-byte `CamNode128` (`CamSummary64` + `CamPayload64`, 4 nodes per cache line) addressed by collision-resolved 31-bit `CamHandle`s (`SharedCAM < 2^31` zero-copy frozen `uniq ⟶ omega`; worker-local `ScratchCAM ≥ 2^31` 1-instruction bump reset).
   - `CamSummary64` packs `tag(6b) | grade(3b) | looseB(1b) | hasGhost(1b) | sealSym(1b) | maxLooseBVar(16b) | hash36(36b)` with two critical soundness & performance invariants:
     - **`maxLooseBVar` Saturated at `65535`:** De Bruijn escape bounds saturate at `min idx 65535` rather than wrapping modulo `65536` (`65536 % 65536 = 0` would falsely report an open deep binder as low-index!), keeping `open_cutoff_substAt_bypass` (`cutoff > maxLooseBVar → substAt cutoff arg t = t`, whenever `maxLooseBVar < 65535`) and `closed_subst_bypass` (`looseB = false`) unconditionally sound on packed 64-bit words.
     - **Literal & Symbol Payload Mixing in `hash36`:** `ofNode` mixes immediate operator payloads (`Prim64` 64-bit word literals, `Const` `SymRef` IDs, `Data`/`Codata` descriptor IDs, `Con` tags, `Obs` selectors, and `CertCut` judge IDs) alongside `tag6` and child hashes into `hash36`—preventing distinct scalar constants or global references from collapsing into a single hash bucket.
   - **Handle Identity vs. `hash36` Filter:** Exact structural equality is 31-bit `CamHandle` equality inside one collision-resolved `CamArena` (`arena_handle_eq_iff_abt_eq`), while `hash36` serves as the hash-table bucket key and 1-cycle disequality filter (`ne_of_summary_hash36_ne`), complemented by 1-cycle `sealSym == false` Controlled-Unfolding phase invariance (`phase_invariant_of_no_sealSym`).
2. **Typed Flexible-Arity Slotted E-Graphs (`PLDI 2025` & `arXiv:2609.03998`):**
   - Parameterizing e-classes $c(\$s_1, \dots, \$s_k)$ by explicit slot variables (`thetaLoop` indices, `letVal` wires, affine register arguments) compresses 10,000-iteration loops and 64-layer tensor pipelines into ~300 e-classes.
   - Equality saturation runs completely **outside the TCB** and emits a `Type`-valued **`SlottedCert3`** rewrite certificate replayed in one linear pass by `AuroraCore` (`checkSlottedCert3Valid`, separating equational validity from `CostVector` improvement so cost-neutral canonicalizations replay cleanly).

---

## 4. Supercompilation (Driving + Positive Information + Loop-to-`thetaLoop` Folding)

Partial evaluation unfolds static control; **Turchin supercompilation** discovers uniform loop structure and specializes cross-module pipelines:

1. **Driving Over the Derived Zero-Cost Domain:**
   - For any multi-sorted signature $\Sigma_{\text{alg}}$, the symbolic driving domain quotients open terms by the $0$-cost equational sub-theory (`Aff_M(Cell)` $\times$ `BitVec w` known-bits lattice $\times$ constant address offsets) with positive path-condition propagation across `gammaMux` branches.
2. **Homeomorphic Embedding & Whistle $\to$ `thetaLoop` + `MBP` Folding:**
   - When driving an ISA stream (RISC-V ELF, sBPF, EVM) or recursive receiver hits a repeating configuration $C(i)$ differing from $C(0)$ by an affine/automatic index step, the supercompiler folds the trace into a bounded `thetaLoop` family paired with a Read-Once Scheduled `MBP` index map ([`Aurora/Proof/MBP.lean`](../Aurora/Proof/MBP.lean)), emitting a cut-point simulation certificate verified in one pass without unrolling $N$ iterations.

---

## 5. Collapsing Towers, Non-Quiescent `SoonSlot` Migration, & `< 150 KB` `aurorac-micro`

Realizing Faré Rideau's *Houyhnhnm Computing* architecture without untyped reflection paradoxes or live-upgrade aborts:

1. **Turtles as Composable Mode-`M_s` Adjoint Handlers:**
   - Capabilities, `BunchedUmem` persistence, `Aff_M(Cell)` wire virtualization, boundary `SealC` + `OpeningShipped` hiding, and multi-target `L` codegen compose their semantic domains in **one** Mode-`M_s` normalization pass (`0` intermediate AST serialization, `0` runtime interpreter dispatch).
2. **Non-Quiescent Cut-Point Migration & `pcmCore`-Graded `SoonSlot` Resumptions (`Aurora/OS/Kernel.lean`):**
   - Capturing a delimited continuation at yield site $y$ splits actor state across `(Φ ; Δ)` into shared `P_released` (restoring actor `Inv` immediately) and bank-confined `P_held` in `SoonSlot(slotIdx, gen)`:
     - `hasExcl P_held = false` (`pcmCore`) $\implies$ persistent multi-shot `!Resumption` (branching search);
     - `hasExcl P_held = true` $\implies$ `linExact` `1`-shot `Resumption`, eliminated **exactly once** via `resumeSlot ⊕ abortClockWheel`, with linear continuation migration (`migrateResumption : Resp_old ⊸ Resp_new`) across live `RatchetGate` upgrades while the fixed Sans-IO DMA Lease Steward (`cancel_never_releases`) keeps in-flight hardware I/O uninterrupted.
3. **Resident `< 150 KB` `aurorac-micro` & Recorded-Read Monorepo Builds:**
   - `checkConvDag`, `checkDerivDag`, `Aurora.Meta.Stage`, and the multi-target `L` emitter compile to `< 150 KB` of zero-GC machine code pinned in `.roSensory` codeword pages inside every `Lair`, while monorepo compilation keys incremental caches on recorded-read dependency traces (`trace_sound_exact`).
