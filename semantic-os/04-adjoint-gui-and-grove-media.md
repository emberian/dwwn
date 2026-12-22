# 04 — Decentralized Capability-Partitioned Multiplayer Workspace, `λ_Widget` Zero-Copy Projections, and `Grove` Live Books

**Position in stack:** Decentralized multiplayer scene & proof workspace, zero-copy `λ_Widget` reactive push projections over `GIDesc`-typed `Sensory` snapshots, `Grove` commutative structure editing, and unified `law`/`rule`/`want` human-and-agent operator layer (`L4d`).  
**Connects to:** [Normative Architecture](../ARCHITECTURE.md) · [WORKDAG](../WORKDAG.toml) · [Foundations 01: Core Modes](../foundations/01-polarized-adjoint-core.md) · [Foundations 02: SkewRig](../foundations/02-skewrig-fip-and-memory.md) · [Machines 02: Trusted Display Scanout](../machines-and-silicon/02-hardware-rtl-and-physics.md) · [01 — `ZkAurora` & `law`/`rule`/`want`](01-panzk-semvm-and-zklean.md) · [02 — Five-Primitive Kernel & `Umem`](02-umem-sel4rt-and-resumptions.md) · [Archaeology 16 — Semantics-First Multi-Projection Architecture](../archaeology/16-spec-review-reconciliation-and-semantics-first-architecture.md)

---

## 1. The Decentralized, Capability-Partitioned Multiplayer Workspace

Aurora's user- and agent-facing environment is **not** a single-node imperative desktop application with bolt-on network sync, nor a text-file IDE disconnected from runtime state. It is a **decentralized, capability-partitioned multiplayer workspace** built directly over Aurora's typed semantic arena (`Aurora/Core/{GIDesc, ABTAndCAM, BunchedUmem}.lean` and `Aurora/OS/Kernel.lean`):

1. **One `GIDesc`-Typed Capability Scene & Proof Graph:**
   - Spatial 3D/2D entities, material/shader DAGs, timeline tracks, `Aurora.Core.Syntax.Term` program/circuit modules, `ConvDag` / `DerivDag` proof graphs (`Aurora/Core/JudgeSpec.lean`), and financial/governance cells all inhabit **one** `GIDesc`-described capability graph inside `UmemTree`.
   - Zero-cost `Orn₀` field erasure (`orn₀_runtimeWords_invariance`) attaches static units, reference-frame indices, and proof invariants to scene and circuit buffers at **`0` extra runtime words**, while 16-ary `CapNode` membranes and `SpaceBank` quotas partition authority per object, sub-scene, or proof branch across mutually distrusting collaborators.
2. **Multiple Live Zero-Copy Projections Over `roSensory` Snapshots (`0` Codeword Page Copies):**
   - Immutable snapshot state resides in `roSensory` (`DataLeaf`) pages in **pre-butterfly `Codeword-IS-Storage` layout** (`pcmCore`, `hasExcl = false`, `rt_Umem = rt_Zoda_Y = rt_BinPcs_0`).
   - Multiple synchronized workspace panes—**3D spatial viewports**, **proof goal and `<P | B | Q>` cut hypergraph inspectors**, **temporal timeline tracks**, **dataflow/shader node graphs**, and **literate `Grove` hyperbooks**—project simultaneously over the **exact same `roSensory` memory pages without copying or unswizzling underlying codeword strips**.
3. **Unified `law` / Stranger-Pays `rule` / State-Only `want` Operator Discipline (Identical for Humans & LLM Scripts):**
   - Interactive viewport gizmos, keyboard shortcuts, structural `Grove` edits, and automated tactic or LLM scripts invoke the **exact same typed operators** ([01 — `ZkAurora` §4](01-panzk-semvm-and-zklean.md)):
     - **`law` (`[write]φ` + `amendable`):** Authoritative invariant-preserving state transitions checked before commit;
     - **`rule` (Stranger-Pays Post-Commit Crank):** Reactive propagation steps (`SupportSheaf` derived rebuilds, layout packing, proof-obligation re-checks) executing strictly under the triggering principal's own `SpaceBank` and `(budgetB, periodT)` `SchedCtx`—never blocking or taxing the author's commit;
     - **`want` (State-Only Convergence Goal):** History-free standing goals (unsolved proof holes, open `PendingCut` $A^+ \setminus_\alpha B^-(\hat{\alpha})$ slots, scene/layout optimization targets) projecting actionable `GatedAffordance`s in $O(\log n)$ and settling via replayable `DerivDag` certificates and `CoReceipt` turns.

---

## 2. Zero-Copy Push Projections via Adjoint Reactive Logic ($\lambda_{\text{Widget}}$ + `SupportSheaf`)

UI architectures historically forced a false choice between imperative aliased widget trees (`0%` idle CPU, broken formal reasoning) and synchronous pull-FRP (declarative, but polling every frame tick or leaking unbounded signal history).

Instantiating Graulund–Szamozvancev–Krishnaswami's **Adjoint Reactive GUI Calculus ($\lambda_{\text{Widget}}$)** (paired with Bahr's **Async RaTT**) inside `(L_SkewRig ⇄ K_μ~μ) < M_s < G` enriches `Aurora.Core.Syntax.Term` with the S4.3 linear temporal arrival modality $\Diamond A \simeq \exists (t : \mathsf{Time}),\; A @ t$:

1. **In-Place Linear Surface Mutation (`FIPGrade.uniq Widget i`):**
   - Live viewport surfaces, GPU command buffers, proof-DAG layout nodes, keyboard-focus handles, and linear `CapSlot`s carry `FIPGrade.uniq` in Mode `L` (`updateSpan : Val ⊗ uniq Widget i ⊸ uniq Widget i`).
   - Because `Widget i` is `uniq`, **direct in-place scene-buffer and framebuffer mutation is 100% referentially transparent**—requiring **zero Virtual-DOM diffing** and **zero garbage collection**.
2. **Push-Driven `0.0%` Idle-CPU Awakening & Spacetime-Leak Freedom:**
   - Unpacking an input or network delta `let (t, ev @ t) = out ch` splits *only* the targeted pane sub-tree at arrival instant $t$ (`split : Widget i ⊸ Prefix i t ⊗ Widget i @ t`), sleeping at **`0.0%` CPU** between hardware/network interrupts while modal clock scoping + `SkewRig` `closure_lock` statically prevent closures from retaining past frame heaps (`0` spacetime leaks).
3. **Mode-`M_s`-Staged `SupportSheaf` Lenses ($O(\log n)$ Incremental Propagation):**
   - Pure spatial, node-graph, and proof-state view projections authored in `M_s` stage via `Aurora/Meta/Stage.lean` into `L_SkewRig` paired with a topologically ranked **`SupportSheaf`**: mutating a `Umem` prefix `p` propagates in $O(\log n)$ along recorded-read dependency edges (`trace_sound_exact` in `Aurora/Proof/PresSquares.lean`) to refresh *only* affected viewport primitives, timeline spans, and proof goals while emitting cryptographic `DerivedCell` view proofs for thin clients.

---

## 3. Capability-Gated Affordances, Multi-Surface Rendering, and Hardware Consent Isolation

1. **Every Interactive Control Is a Proved Proposition (`GatedAffordance`):**
   - A rendered handle, node-port connector, or transaction button is **not** an untyped string route or ambient callback—it is a dependent value bundling `(cap : CapSlot, guardProof : LiveStateGuard(state))` resolved through `resolveCap`.
   - If an affordance renders as active, invoking it (by mouse click or by an agent script) is statically guaranteed to construct a well-typed turn leaving a verifiable receipt; if `revokeBank` retracts the capability or a concurrent turn falsifies the guard, the `SupportSheaf` projection disables or prunes the affordance atomically.
   - Ephemeral local interactions (camera orbit, lasso selection, hover previews) mutate client-local `uniq Widget i` state at **`0` journal turns and `0` network bytes**, emitting a shared turn only when committing an operator.
2. **One Typed Projection Spine Across Native GPU, Browser WASM, and Terminal Surfaces:**
   - The same `L_SkewRig` projection graph renders across native GPU desktops (`RGBA8` / Vulkan / Metal viewports), browser WASM clients (`SharedArrayBuffer` prover workers + hardware `WebAuthn prf` key custody), terminal TUI light clients (verifying `BinPcs [CWYZ26]` / `WHIR` receipts locally), and embedded `aul4` framebuffers.
3. **Confinement From Network Sockets to Display Photons:**
   - `NetcapConnector` blocks all ambient HTTP/QUIC/socket dials unless authorized by an explicit `CapSlot` prior to connection (`0` asset/shader tracking-pixel exfiltration).
   - **Nitpicker / TrustZone TUI Display-Plane Isolation:** High-authority human consent renders the exact `AnchoredQuote` capability target, signed `DeltaVec` asset transfer, and `PetnameBook` identity inside a hardware-isolated display controller overlay plane ([Machines 02 §3](../machines-and-silicon/02-hardware-rtl-and-physics.md)) so untrusted multiplayer scene embeds can never occlude or spoof confirmation prompts.

---

## 4. `Grove` Commutative Multiplayer Editing, Frustum Fork-Membranes, and `hob` / `Enchant` Agents

[Run the documentary workspace](../docs/GROVE.md) to try offline edits, typed conflict repair, revocation, and license settlement through the Grove HTTP API.

Unifying Omar et al.'s **POPL 2025 `Grove` Bidirectionally Typed Collaborative Structure Editor Calculus** with a hash-linked block history (Almeida–Shapiro blocklace) for access control across decentralized peers:

1. **Zero `diff`, Zero 3-Way Merge Heuristics, Commutative Multi-Graph CRDTs:**
   - Scene hierarchies, node graphs, `Aurora` modules, `DerivDag` sketches, and manual chapters are **UID-addressed directed labeled multi-graphs** whose primitive edits (edge insert + permanent edge delete = 2P-Set **CmRDT**) **commute in every network arrival order** without operational transforms.
   - Relocating a sub-scene, node group, or theorem preserves vertex UIDs (`0` lost-or-duplicated concurrent edits). Every operation travels in a signed block naming its causal predecessors by digest. Grants and revocations are such blocks. An operation names the grant it acts under by digest and is admitted when its author holds that grant through a chain of narrowing grants from the scene owner (`admitted_within_every_grant`) and every revocation in force against the chain observes it. A holder whose grants were all revoked gets no new operation admitted, whichever grant it names and whatever it issues to itself (`revoked_holder_cannot_act`, or an explicit digest collision). A revocation is in force only if its author issued the grant or one above it (`powerless_revocation_ignored`). Grants are not yet tied to the kernel's `revokeBank`.
2. **Total Bidirectional Typing Across Holes and Concurrent Conflicts:**
   - Every graph state decomposes into a **grove** with explicit **typed holes**, **local value conflicts**, **relocation conflict edges**, and **unicycle breakers**, checked by a **total bidirectional typechecker**, and the grove recomposes to exactly the live edges (`recompose_decompose`, Adams et al. Theorem 3.18). Even mid-edit or mid-conflict, the multiplayer workspace remains type-checked, live-renderable, and navigable (presenting non-commuting semantic cuts as interactive pushout cards rather than broken syntax).
3. **Frustum-Darkened Multiplayer World-Forks & Live Transclusion:**
   - Sharing a workspace region or document slice transmits a **capability-attenuated `FrustumMembrane` fork** (replacing unauthorized `Umem` subtrees with `48 B` `blindSibling` digests while preserving `ReanchoredFPU` Merkle validity). Collaborators experiment freely in isolated branches and merge back via verified patch pushouts + `CoReceipt` turns, while `AnchoredQuote` transclusions pin live theorem statements, `costStaticCircuit` tables, and cell states against bit-rot.
   - Inspecting any rendered 3D object, UI control, or theorem statement peels its verified projection chain seamlessly from visual surface $\to$ `GatedAffordance` operator $\to$ `DerivDag` / `ConvDag` proof $\to$ `Aurora.Core.Syntax.Term` $\to$ `SydTv` machine bytes.
4. **The `hob` + `Enchant` Membrane for AI Collaborators:**
   - *Inbound (`hob` law):* AI agents hold zero ambient authority—they invoke the same capability-scoped `law`/`rule`/`want` operators, `Grove` graph edits, or candidate `Aurora.Core.Syntax.Term` + `ConvDag`/`DerivDag` certificates (using scoped `since` dry-run previews and view-stamped `Reasons` pinned to the exact `SupportSheaf` digest), pausing on `confirmFor` high-authority gates.
   - *Outbound (`Enchant` law):* Model-synthesized prose or annotations must cite host-verified `AnchoredQuote` fact IDs, keeping workspace state transitions, proof checking, and consensus 100% deterministic and model-free.
