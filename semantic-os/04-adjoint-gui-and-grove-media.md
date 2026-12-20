# 04 — Adjoint Reactive GUIs and Bidirectionally Typed Live Books

**Position in stack:** Human/agent interaction, reactive scene rendering, collaborative structural editing, and verified hypermedia layer (`L4d`). Unifies `breadstuffs`'s `Hyperdreggmedia` (`Deos`, `GatedAffordance`, `servo-render`) and `obend`'s `Grove` / `ReactiveNotebook` / `EpiphanyCompositor` with Krishnaswami's $\lambda_{\text{Widget}}$ and Omar's POPL 2025 `Grove`.  
**Connects to:** [Foundations 01: Core Modes](../foundations/01-polarized-adjoint-core.md) · [Foundations 02: SkewRig](../foundations/02-skewrig-fip-and-memory.md) · [Machines 02: Epiphany Scanout](../machines-and-silicon/02-hardware-rtl-and-physics.md) · [02 — Umem & Resumptions](02-umem-sel4rt-and-resumptions.md)

---

## 1. Why GUIs Are Literally Adjoint Logic ($\lambda_{\text{Widget}}$ + `Async RaTT`)

For thirty years, UI architectures forced a false choice:
- **Imperative DOM / Callbacks:** Sleep at **0% CPU when idle** and mutate scene nodes in place, but aliased mutable widget trees + callbacks destroy formal reasoning.
- **Synchronous Pull-FRP (Elm, Lustre, synchronous RaTT):** Declarative, but wake on every frame tick to poll unchanged signals (draining battery on editors/dashboards) or leak unbounded signal history in closures (`spacetime leaks`).

Graulund, Szamozvancev & Krishnaswami's **Adjoint Reactive GUI Programming ($\lambda_{\text{Widget}}$)** (paired with Bahr's **Async RaTT**) reveals that **asynchronous push-driven GUIs are a direct Curry–Howard instantiation of `AuroraCore`'s `L ⇄ K < M_0` adjoint modes** enriched with S4.3 linear temporal event modality $\Diamond A \simeq \exists (t : \mathsf{Time}),\; A @ t$:

1. **Linear Widget Mode (`L_SkewRig`, `uniq Widget i`):**
   - Live UI surfaces, scene-graph / DOM / GPUI / SWGL nodes, keyboard-focus handles, and linear `CapSlot`s inhabit mode $L$ (`setColor : F Color ⊗ uniq Widget i ⊸ uniq Widget i`, `onClick : uniq Widget i ⊸ uniq Widget i ⊗ ◊ Unit`).
   - Because `Widget i` is `uniq`, **direct in-place DOM / scene-graph / framebuffer mutation is 100% pure and referentially transparent**—requiring **zero Virtual-DOM diffing** and **zero garbage collection**!
2. **Push-Driven Zero-Idle-CPU Awakening (`split` / `join` + S4.3 `select`):**
   - Unpacking an event `let (t, ev @ t) = out c0` splits *only* the targeted widget at future arrival time $t$ (`split : Widget i ⊸ Prefix i t ⊗ Widget i @ t`), sleeping at **0.0% CPU** between hardware/network interrupts while modal clock typing statically forbids closures from retaining past frame heaps (`0` spacetime leaks!).
3. **Staged Fine-Grained Reactive Views (`SupportSheaf`, $O(\log n)$ Flatness):**
   - Pure layout and view projections written in $M_0$ stage via NbE into `L_SkewRig` combined with a topologically ranked **`SupportSheaf`** (`ATLAS` Law 17): mutating `Umem` prefix `p` propagates in $O(\log n)$ along exact dependency edges to update *only* the dependent text/pixel spans and emit exact `Compositor` damage rectangles (`DerivedCell` materialized views carry cryptographic `f(sources)` proofs for light clients!).

---

## 2. Capability-Gated Affordances ("htmx on Crack") & Multi-Glass Rendering

From `Dregg2/Deos/{Surface, GatedAffordance, Membrane, Rehydration}`:

1. **A Button Is a Proved Proposition (`GatedAffordance`):**
   - A rendered interactive control is **not** an untyped string route or callback—it is a dependent value carrying `(cap : CapSlot[write ∈ rights], guardProof : LiveStateGuard(cell_state))`.
   - **Soundness & Liveness on Glass:** If an affordance renders as active, firing it is statically authorized to construct a valid `Lair` turn leaving a cryptographic receipt; if authority is revoked (`SpaceBank.Revoke`) or live `Cell` state falsifies the guard, the `SupportSheaf` projection removes or disables the control atomically.
2. **One `ViewNode` IR, Many Glasses:**
   - Because the inhabited world is defined in `Umem` cells, `Grove` documents, and `L` widget streams rather than tied to one toolkit, one `ViewNode` IR paints identically across:
     - Native GPU desktop (`gpui` / `SWGL` software WebRender hashing real `RGBA8` pixels),
     - Browser WASM (`SharedArrayBuffer` multi-threaded prover + `window.cipherclerk` progressive capability seam: MV3 root-Lair extension on desktop, in-tab Web Worker + hardware FaceID `WebAuthn prf` fallback on mobile Safari),
     - Terminal TUI (`ratatui` light client verifying proofs locally), chat embeds, and `seL4` / FPGA framebuffers.
3. **Confinement All the Way to Network & Photons:**
   - `NetcapConnector` blocks ambient HTTP/socket dials unless authorized by an explicit `CapSlot` *before* TCP/QUIC connection (`0` CSS/image tracking-pixel exfiltration!).
   - `EpiphanyCompositor` ([Machines 02 §3](../machines-and-silicon/02-hardware-rtl-and-physics.md)) guarantees untrusted embedded cards can never occlude or spoof the trusted capability-consent / FaceID-PRF chrome.

---

## 3. `Grove` + Pijul Pushouts: The Manual / `rustdoc` *IS* the Live Verified IDE

Inspired by `rustdoc`, Isabelle's `.olean`-checked manuals (`Verso`/`SubVerso`), `obend`'s `Obend/Doc/Grove.lean`, and Adams–Griffis–Porter–Satish–Zhao–Omar (**POPL 2025, *Grove: A Bidirectionally Typed Collaborative Structure Editor Calculus***):

1. **Zero `diff`, Zero 3-Way Merge Heuristics, Commutative Graph CRDTs:**
   - Documents, manual chapters, `AuroraCore` modules, and UI cards are **UID-addressed directed labeled multi-graphs** whose primitive edits (edge insert + permanent edge delete = 2P-Set **CmRDT**) **strictly commute in any network arrival order** without operational transforms!
   - Code/section relocation preserves vertex UIDs (`0` duplicate-or-lost-edit bugs when one peer moves a theorem while another edits its proof!).
2. **Total Bidirectional Typing Across Holes and Merge Conflicts:**
   - Every graph decomposes deterministically into a **grove**—syntax trees with explicit **empty holes**, **local conflicts**, **relocation conflict references**, and **unicycle breakers**—checked by a **total bidirectional marking & unification typechecker**.
   - Even mid-edit or mid-merge-conflict, *every* document/program state is statically meaningful, type-checked, live-evaluatable, and navigable (categorified Pijul patch pushouts where a missing pushout is a first-class interactive `Stitcher` card rather than unparsable `<<<<<<<` text!).
3. **Provenanced `dregg://` Transclusion & Rehydratable Fork-Membranes:**
   - Pasting a `dregg://` link embeds a **receipt-pinned, capability-attenuated live transclusion** (`AnchoredQuote`): theorem statements, benchmark tables, and live vault states *cannot* rot or lie.
   - Sharing a card/notebook in chat sends a **frustum-darkened rehydratable world-fork** (`FrustumMembrane` replacing unauthorized prefixes with `48 B` `blindSibling`s): the recipient plays, edits, and tests inside the isolated branch (*Houyhnhnm Ch. 3: errors stay imaginary in unmerged branches*), and stitches the verified patch pushout back.
   - Clicking **Halo / Inspect** on any sentence, plot, or swap button peels its bidirectional lens smoothly from prose $\to$ `GatedAffordance` contract $\to$ `AuroraCore` proof $\to$ `Aff_M` circuit $\to$ `SydTv` machine bytes.
