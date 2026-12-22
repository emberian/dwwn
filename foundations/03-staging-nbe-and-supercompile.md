# 03 — Staging, `Aff_M(Cell)` Virtualization, Collapsing Towers, and Supercompilation

**Scope.** This chapter tracks what survives staging, what each residual program costs and which parts of the tower can be replaced at a yield.
**Connects to:** [Normative Architecture](../ARCHITECTURE.md) · [Engineering WorkDAG](../WORKDAG.toml) · [01 — Polarized Adjoint Core](01-polarized-adjoint-core.md) · [02 — SkewRig & Bunched Contexts](02-skewrig-fip-and-memory.md) · [04 — Polygraphic Cells & Judges](04-arrows-refinement-and-judges.md) · [06 — OPLSS Hypermechanization](06-oplss-hypermechanization-and-lean-monorepo.md) · [Proof Machine 01 — Aff_M & MBPs](../proof-machine/01-aff-programs-and-index-mbps.md) · [Archaeology 03 — Surface & `aurorac-micro`](../archaeology/03-displayed-self-surface-and-self-hosting.md) · [Archaeology 04 — Live Images](../archaeology/04-delvetalk-and-live-images.md) · [Archaeology 14 — `SlottedEgglog` & `turchin`](../archaeology/14-lithium-dimsum-egglog-systems-automation.md) · [Archaeology 16 — Quote/Splice Reconciliation](../archaeology/16-spec-review-reconciliation-and-semantics-first-architecture.md)

---

## 1. Three Distinct Cross-Mode Structures Between $M_s$ (`M0`) and $L \leftrightarrows K$

The [design](../archaeology/16-spec-review-reconciliation-and-semantics-first-architecture.md) separates generation, inspection and suspension. The fragment table below states which observations the implementation preserves.

1. **Generative 2LTT Staging (`Code A` / $\Uparrow^{M_s}_L A$ — Kovács 2022/2024 `CFTT`; Annenkov–Capriotti–Kraus–Sattler 2023; Wood TYPES 2025):**
   - Meta-level generators in $M_s$ construct object programs via `quote` $\langle e \rangle$ and `splice` $\sim c$: the two mutually inverse sides of the **2LTT CwF-morphism term bijection**
     $$\mathsf{Tm}_L(\Theta \mathbin{;} \mathsf{emp}_\ast, A) \;\cong\; \mathbf{G}(\mathsf{Tm}_L(-, A))(\Theta) \;\cong\; \mathsf{Tm}_{M_s}(\Theta, \Uparrow^{M_s}_L A)$$
     coupled with Wood's environment-presheaf right adjoint $(\mathbf{G}\,U)(\Theta) := U(\Theta \mathbin{;} \mathsf{emp}_\ast)$ (which automatically enforces $\Delta = \mathsf{emp}_\ast$ so shared meta generators cannot smuggle unconsumed linear footprints).
   - Crucially, $\Uparrow^{M_s}_L : \mathsf{Ty}_L \to \mathsf{Ty}_{M_s}$ has **no** left or right type-level adjoint $\mathsf{Ty}_{M_s} \to \mathsf{Ty}_L$: higher-order meta functions `(Code A → Code B) → Code C`, monad stacks (`StateT`, `ReaderT`), and typeclass dictionaries (`CommRingModel`, `RecvOps`) **cannot** reflect into runtime `L` types and normalize away completely at compile time.
2. **Intensional Contextual Code (`DeLaM` $\square(\Phi \mathbin{;} \Delta \vdash_L A)$ — Davies–Pfenning 2001; Hu & Pientka POPL 2025):**
   - A box carries syntax in an explicit context. Supply creation phases for the host bindings and check the splice with [`checkCausalBox`](../Aurora/Meta/ContextualFold.lean). Each input must be available at entry. The ending phase and all internal squeezes must fit the prefix limit. Phases are relative to the initial machine offset. With fixed linear inputs and machine state, `box_eval_prefix_independent_of_future_challenges` gives identical results, state and observations when the host assignments agree through the limit.
3. **Call-by-Push-Value Process Thunks (`ThunkVal B` / $\uparrow^{M_s}_K B$ — Pédrot–Tabareau `∂CBPV` 2020) & Negative Co-Telescopes:**
   - Suspends active `K` processes, verifier demand pullbacks $\alpha \mapsto W^\top\alpha$, `BiCTree` interaction coroutines, and subtractive half-cuts $A^+ \setminus_\alpha B^-(\hat{\alpha})$ into pure inert $M_s$ values (`ThunkVal B`), enabling $M_s$ schedulers and $G$-mode proofs to index dependent specifications over processes without violating Herbelin's Fire Triangle.

---

## 2. Staging open terms

Import [HigherOrderNbe](../Aurora/Meta/HigherOrderNbe.lean) for the compiler and examples.
[Wood](../Aurora/Meta/Wood.lean) relates the persistent and linear environments.
[KripkeEval](../Aurora/Meta/KripkeEval.lean) evaluates an open program in a future object context.
A meta-function receives a typed renaming and a proof that the committed wire prefix can grow.
[StagingLaws](../Aurora/Meta/StagingLaws.lean) proves identity and composition for weakening,
the quote/splice laws on open syntax, and observational naturality for generators in related
environments. Use `stageChecked` when accepting an arbitrary quoted computation that must
satisfy the core exact-use check. Use `stagePublicAdmitted` for public export. It also checks
information flow on the residual term. The [secret-control example](../Aurora/Meta/PolarizedMetatheory.lean)
passes exact use and fails public export.

| Fragment | Premises and observations |
|---|---|
| [StageAffine](../Aurora/Meta/StageAffine.lean) | `stageToCoreTerm_sound` covers every `AffProg`, environment and state. It gives a nontrapping answer and `committedCells = mulCount` for marked products. Affine add and scale syntax remains. |
| [PolyD](../Aurora/Meta/PolyD.lean) | Multiplication spills operands above degree one. Explicit hubs share results. A degree bound alone says nothing about transcript equality. |
| [KripkeNbe](../Aurora/Meta/KripkeNbe.lean) | `evalHoM_rel` relates environments. Code compares execution including state and observations, boxes compare syntax and generators use `PolyValid`. For `.polyGen` with empty meta context and open Φ, `stageHoM_evalSem_sound` gives nontrapping value agreement and degree ≤ 2. The stronger `stageHoM_transcript_and_nonce_exact` gives the value, static degree bound of two, scalar and cell counts, full final state and ordered observations. |
| [PolyTrace](../Aurora/Meta/PolyTrace.lean) | The denotation records ordered tags and payloads for explicit hubs and automatic spills. Replay uses the actual phase offset, holder, secrecy and pad tape. Changing a hub tag changes the logical event list. It also changes the absorbed words for clear commitments or the default blinder. |
| [ContextualDeLaM](../Aurora/Meta/ContextualDeLaM.lean) | `inspectAndSplice_sound` covers public phase 0 → 0 with empty meta context and Δ. With a `FrameMatch`, a distribution operation and the supplied environments, `inspectAndSpliceLinear_sound` covers open meta and object contexts, both labels and arbitrary legal phases. Public inspection erases expressions. Privileged callbacks can inspect expressions and register writes. |
| [ContextualSupport](../Aurora/Meta/ContextualSupport.lean) | `matchFrame?` checks a supplied slot layout against the guarded view. The box reserves each live demand, including possible reads in either arm. Wood’s environment split routes payloads to the box and the remaining frame. The split concerns linear slots. Memory addresses used by stores require their own access checks. |

Choose a binder according to the value the continuation needs.

* `genLet` binds a public computation with a shareable result. Its continuation can call
  functions captured before entering the binder. `bindWith_evalSem` gives the state and
  observation sequence, including failure of the producer.
* `codeLetHub tag rhs body` emits a commitment and binds a `hubAtom` in the meta environment.
  `codeHub (.var .here)` reads that wire. Multiple reads share a single producer and a
  single transcript absorption. A `polyGen` is a computation, so using it twice can run it
  twice. [Squaring](../Aurora/Meta/Squaring.lean) keeps the last square virtual and commits
  exactly `n - 1` intermediate scalars, with natural subtraction at zero.

[AffineFold](../Aurora/Meta/AffineFold.lean) bounds residual syntax independently of the number of doublings of one affine input. The degree bound treats free inputs as degree-one wires. A general `letPhi` propagates its producer’s degree. Use a commitment when the next multiplication needs a degree reset.

[Karatsuba](../Aurora/Meta/Karatsuba.lean) compares two staged cubic products at both secrecy
labels. `gf192_staged_product_counts` counts nine scalar multiplications on **each** side. The committed scalar elements are **3 vs 9**. Packing changes the number of cells independently of payload width. These counts and the `n - 1` from squaring measure neither target instructions nor serialized bytes. [KaratsubaRound](../soundness/AuroraSoundness/KaratsubaRound.lean)
bounds the agreement probability with a distinct degree-at-most-two polynomial fixed before
a uniform challenge by $2/|S|$ on the sampled set $S$.

---

## 3. Interning and slotted equality

The [24-tag arena](../Aurora/Core/ABTAndCAM.lean) stores nodes, summaries, digests and a bucket index. `CamSummary64v2` carries a five-bit tag, `hasHid`, `hasGhost`, `sealSym`, +1-shifted `freeDepth16` and `hash40`. Depth zero certifies closure and 65535 is sticky. [`findExactAux_iff`](../Aurora/Core/ABTAndCAM/Intern.lean) identifies the full node in a valid prefix after bucket selection. The guarded path checks a 31-bit limit. The [slab model](02-skewrig-fip-and-memory.md) separates high-bit scratch handles, preserves words on freeze and resets a cursor. A 16-byte CAM node layout and machine-level copy and timing bounds remain open.

[`checkSlottedEq_sound`](../Aurora/Rewrite/SlottedEGraph.lean) recovers ABT readbacks related by `ConvRel E U` after successful replay. Fact provenance, guard discharge and price for an extracted schedule need additional evidence. See [certificate scope](04-arrows-refinement-and-judges.md).

---

## 4. Supercompilation (Driving + Positive Information + Loop-to-`thetaLoop` Folding)

[`residualize?_sound`](../Aurora/Rewrite/Supercompile.lean) simulates every iteration count for a successful residualization with the root facts satisfied. [`futamura2_interp_loop_collapses_to_theta_sound`](../Aurora/Rewrite/FutamuraLoop.lean) specializes one counter guest with PC zero, prescribed registers, n < 2⁶⁴ and meter ≥ 1 + 4n. The broader `futamura2_specialize_any_guest_sound` quantifies over any guest **accepted by `specializeGuest`**. It checks the fold, entry convention and meter. `TracedResult` relates the residual to a traced exit returning register a1 or an out-of-fuel prefix. It leaves completeness for arbitrary guests and compiler generation open.

---

## 5. Tower collapse, migration and the resident checker

[The machine-table compiler](../Aurora/Meta/TowerCompiler.lean) stages operands, branches,
loads and writes through contextual `HoMTerm` boxes. Each addressed step consumes the
previous step's exit as a single computation. The next step starts at the same frame depth.
The rolling journal includes the load address and returned word, including a discarded load.

[TowerSize](../Aurora/Meta/TowerSize.lean) counts 153 fixed nodes, 189 control nodes per
addressed step and the sum of the individual region sizes. The count includes expression,
variable and context witnesses. A region may itself contain unbounded syntax.
For a fixed decoder and image, `towerCollapse_uniform_image_bounds` gives a linear size
bound and a constant context-width bound for every residualized schedule.

[TowerHandlers](../Aurora/Meta/TowerHandlers.lean) composes layers before translating the
schedule. [TowerMigration](../Aurora/Meta/TowerMigration.lean) carries the lease, journal,
machine state and observations across a yield. Resumption consumes a live slot generation.
The handler upgrade theorem relates execution to running the prefix under the old policy
and the suffix under the new one.

[`towerCollapse_residualize_sound`](../Aurora/Meta/TowerCollapse.lean) takes any machine with a table over the Word64 signature. It needs successful residualization of a static image, immutable code along the run, and successful collapsed execution. [`towerCollapse_rv64_sound`](../Aurora/Meta/TowerRv64.lean) instantiates it at images of 32-bit RV64 words under the mount's own decoder and reference step, for register-only instructions. Both fund the machine run with extra credit bounded by the sum of fixed charges. The same-meter corollary requires zero fixed charges.

`tower_yield_handler_upgrade_sound` needs effect agreement for both handler stacks, a live bank generation, positive reservation, well-formed scheduler, monotone time, a successful debit and both suffixes fitting. It uses a single DMA-free slot. The new policy may deny a request accepted by the old one. Arbitrary parked frames and pending device drains require further simulation.

### 5.1 What fits in 150 KiB

[`verifyAurmBundle_sound`](../Aurora/MicroKernel/AuroracMicro.lean) links the converted endpoints to the pinned derivation. Interpreting a custom table needs `SoundRules`. The [wire model](../Aurora/MicroKernel/AurmWire.lean) bounds a logical charge by 153,600 bytes. The [recorded C99 measurements](../docs/map/specs/domains_and_sheets.toml) for [`aurorac-micro`](../c99/aurorac_micro.c) are 30,848 bytes stripped and 116,950 bytes of text, data and BSS combined (< 150 KiB), with 65/65 differential cases matched. These measurements exclude peak stack and scratch. They provide finite evidence for replay. Resident staging, domain dispatch, multi-target emission and verified successor installation remain separate goals.
