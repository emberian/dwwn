> **Historical Research & Design-Archaeology Log (`archaeology/01..17`):** This document preserves primary-source research and design-archaeology notes from Aurora's architectural synthesis. Where any proof-system selection, core calculus signature, or OS boundary differs from the finalized specification, [`ARCHITECTURE.md`](../ARCHITECTURE.md) and [`archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md`](18-proof-coldwater-dww-tricks-and-external-specs.md) are normative.

# 04 — DelveTalk, Objective Bend, and Orthogonal Live Images

**Position in stack:** Archaeological audit and live-systems synthesis (`A4`). Extracts the language, demand-machine, checkpointing, orthogonal-persistence, capability-law, and moldable-interface mechanisms built across the `delvetalk` family, diagnoses the exact walls they hit in live operation, and specifies how their strongest ideas compose with `AuroraCore` (`(L ⇄ K) < M_s < G`), `PrefixUmem`, `SoonSlot` delimited resumptions, and `Grove` + $\lambda_{\text{Widget}}$.  
**Connects to:** [Foundations 01: Core Modes](../foundations/01-polarized-adjoint-core.md) · [Foundations 02: SkewRig & Leases](../foundations/02-skewrig-fip-and-memory.md) · [Foundations 03: Staging & Houyhnhnm Towers](../foundations/03-staging-nbe-and-supercompile.md) · [Semantic OS 01: PanZk & MetaBushel](../semantic-os/01-panzk-semvm-and-zklean.md) · [Semantic OS 02: Umem & Resumptions](../semantic-os/02-umem-sel4rt-and-resumptions.md) · [Semantic OS 03: Soonvars & Portals](../semantic-os/03-open-world-soonvars-and-portals.md) · [Semantic OS 04: Adjoint GUI & Grove](../semantic-os/04-adjoint-gui-and-grove-media.md)

---

## 1. Corpus Map and Live Operational Lineage

The DelveTalk family comprises an initial semantics workbench (`delvetalk`), a full overhauled production architecture (`delvetalk2`, branch `foundation` over 2,582 commits), sixty-plus feature and audit worktrees, and append-only AT Protocol firehose/Jetstream archives (`delve-mirror` and the October 2026 town crawls).

| Repository / Component | Quantitative Footprint | Role in the Lineage |
|---|---|---|
| **`delvetalk` (v1 workbench)** | `13,898` LoC Lean 4.34.1 (`spec/`), `9,106` LoC protocol suites, `6,469` LoC profiles, `2,311` LoC scene/Rust `spween-bridge`, `38,816` LoC conformance tests, 68-item `BACKLOG.md` (`DT-01..DT-68`) | Proved out the core Objective Bend fork from `minidregg` (`dcab86da`), typed source-specification reflection (`Delvetalk/Reflection.lean`), 11×11 `Automatafl`, and multi-evaluator differential testing (`impl/{c,js,python}`), but never launched publicly (`TRACKING.md`: *"No v1 has launched. Hosted worlds are disposable previews"*). |
| **`delvetalk2` (`foundation`, Replay Edition 20)** | `20,362` LoC Lean kernel (`spec/bend/`), `30,110` LoC Lean host (`spec/Delvetalk/`), `10,276` LoC Objective Bend world (`world/`), `16,733` LoC transport (`transport/`), `1,242` LoC C/JS/Python reference evaluators, `66,753` LoC tests + 1,763-post offline archive rehearsal | Replaced v1's multi-profile host sprawl, Python AST generators (`protocols/*/generate.py`), and external Rust `spween-bridge` with three architectural invariants: *(1) asking the world is the only effect; (2) Python carries bytes and credentials and decides nothing; (3) every journal entry is a canonical DAG-CBOR AT Protocol record.* |
| **Live Towns (`gsb` & `obend`) + `delve-mirror`** | `gsb` closed 2026-11-12 at journal height **`53,918`** (`12` sequential live carries `v8` $\to$ `v20`); `obend` closed at height **`49,465`** (`v1` $\to$ `v5`); `18` published town ATProto lexicons | Battle-tested live orthogonal persistence, in-world metaprogramming by LLM and human residents, cross-edition world migration (`carry`), stroke-checked model rendering (`Enchant`), and append-only ATProto PDS/Jetstream mirroring with tombstone-preserving deletion capture (`deletes.jsonl`). |

### Why `delvetalk` v1 Was Replaced by `delvetalk2`

In `delvetalk` v1 (`docs/design/BEND.md`, `BACKLOG.md` `DT-09..DT-11`, `DT-60`), application semantics leaked across three competing layers: Python scripts (`generate.py`, `scripts/authoring.py`, `game/table/protocol.py`) emitted specialized `.obend` ASTs or orchestrated multi-step recipes; a separate Rust crate (`scene/spween-bridge`) compiled `Spween` scenes; and the Lean host maintained multiple legacy execution profiles (`World`, `Transactions`, `Typed`, plus a tagged JSON expression DSL). Inhabitants could not inspect or evolve behavior purely inside the world because Python harness code still authored control flow.

`delvetalk2` deleted every external behavior generator. Scene parsing (`world/lib/Spween.obend`, `Scenes.obend`), kind inheritance (`world/objects/Kind.obend`), compiler-assisted code drafting (`world/objects/Workshop.obend`), declarative views (`world/lib/View.obend`), and object bodies (`world/bodies/*.obend`) moved completely inside Objective Bend, governed by a single Lean process (`delvetalk-obend serve`) holding an exclusive `flock` over a directory of worlds.

---

## 2. Language, Prototypes, and the Call-by-Need Demand Machine

### 2.1 Faré's Open-Recursion Core vs. Knot-Lowered Layers

Objective Bend's core calculus (`spec/bend/Theory/ObjectiveBendOpenRecursion.lean`) implements Faré Rideau's *Lambda, the Ultimate Object* (LTUO) primitives directly in syntax and small-step reduction (`Step`):

1. **First-Class Specifications and Prototypes:**
   - `mix lower upper` reduces to `λself. λsuper. upper self (lower self super)`: open-recursion wrapper composition sharing the final fixed-point `self`.
   - `fix spec inherited` ties the lazy recursive knot `spec (fix spec inherited) inherited`.
   - `specification metadata extension` pairs inspectable `SpecMeta` with an open-recursion transformer; `metadata(spec)` projects `metadata` **without forcing a divergent extension** (`theorem specification_metadata_unforced`).
   - `prototype spec target` pairs a specification with its target value; `reflect(proto)` projects `spec` **without forcing `target`** (`theorem prototype_metadata_unforced`), while `project(proto)` (`targetOf`) demands `target`.
2. **Verified C4 Linearization and Layer Contracts (`spec/bend/Compiler/{ObjectiveBendC4, ObjectiveBendContract}.lean`):**
   - Multiple-inheritance specification DAGs linearize via C4 (C3 topological precedence plus the LTUO suffix property, distinguishing graph inconsistency from derived `suffixFuel`/`mergeFuel` bounds).
   - Every layer in `fix(compose(L_1, \dots, L_n), \text{seed})` carries a three-part row contract $C_L(S, I)$: `assumes` (members read from final `Self` $S$), `consumes` (members read from `Super` $I$ beneath), and `provides` (members defined, forbidding silent type-changing replacements via `replaced beneath provides = []`). Associativity (`run_append`, `run_assoc`) and soundness (`discharge_ok`, `#assert_axioms`) are kernel-proved.
3. **The Architectural Pivot in `delvetalk2` — Why `world/` Uses Zero Raw `Prototype` Values:**
   - Spelunking `delvetalk2/world/` reveals **zero** occurrences of `prototype(...)`, `reflect(...)`, or `metadata(...)` in live world objects; instead, all 21 bodies (`bell.obend`, `room.obend`, `garden.obend`, `errand.obend`, `front.obend`, `hexboard.obend`, etc.) begin with `layer over ./Record.obend`.
   - Two fundamental limitations of raw LTUO `Prototype<S, T>` values forced this shift:
     1. *Non-serializability:* `Prototype` and `Specification` hold higher-order closures (`Ty.isDataUnder` rejects `.specification` and `.prototype` in `ObjectiveBendTypes.lean`), so they cannot cross the `Data` journal or message boundary (`delvetalk/profiles/REFLECTION.md`: *"Prototypes remain executable values, not serializable package data"*).
     2. *Unauthenticated provenance:* `prototype(Base, 7n)` is an unsealed pair—`reflect(p)` does **not** prove that `target` was produced by `fix(reflect(p), seed)`.
   - `delvetalk2` solved both by moving late binding into the module elaborator (`ObjectiveBendElaborate.lean` *"Layer stacks: late binding through the knot"*) and moving provenance into the Lean host (`Host/Ops.lean`):
     - Every top-level declaration compiles to a field of one package-wide `fix` knot (`self`). When layer `L` overrides `B.f`, slot `B.f` in the knot redirects to `self.L.f` while `B.f`'s prior body moves to hygienic key `B.f#below` (`Super.f` resolves to `#below`, checked for type invariance by `checkOverrides`).
     - An object's `pin` is the **DAG-CBOR CIDv1 of its sealed source closure** (never a compiled binary hash!), and `Object.madeFrom.components` records `[{object, pin, receipt, body, at}]` for up to 4 stacked `KIND` bodies (`Ops.kindStack`), allowing `become` and `carry` to replace a kind's body layer *in place* at index `at` while preserving unrelated layers above it.

### 2.2 Quantity/Shareability Typing and the Single-Effect Demand Machine

The runtime kernel (`ObjectiveBendTypes.lean`, `ObjectiveBendTyping.lean`, `ObjectiveBendDemandMachine.lean`, `ObjectiveBendDemandData.lean`) pairs an annotated row/quantity typechecker with a metered call-by-need abstract machine:

- **Quantities, Row Shadowing, and Shareability:** Arrows carry `Reuse` (`once | reusable`) and parameter `Quantity` (`erased | affine | linear | unrestricted`). A sharp soundness catch lives in `ObjectiveBendTyping.lean`'s `agree`: because `Ty.canonical` normalizes named rows under first-field shadowing (dropping shadowed duplicate field names), a record hiding an unshareable `.custody` or `.once` closure behind a shadowing field is canonically row-equal to a shareable type! `agree` blocks shareability manufacture (`theorem agree_shareable`) by requiring `!expected.shareableUnder vars || actual.shareableUnder vars` on every conversion, accelerated via pointer-equality short-circuiting (`@[csimp] agree_eq_agreeFast`, cutting 5,000-item list typechecking from `2,320 ms` to `26 ms`).
- **One Effect (`Activity<A>`) and the Shared-Thunk Prohibition:**
  - Surface `Activity<A>` lowers to `Ty.computation World.Message Data A`. The only effect constructor is `Term.perform plan` (`world.X(arg)`), plus tail abort `Term.refuse reason`.
  - In call-by-need evaluation, forcing a suspended heap cell pushes `Frame.update address` onto `State.stack` and sets the cell to `.evaluating`. If `perform` were allowed inside a shared thunk, the side effect would either be cached once-for-all or re-executed per demand.
  - The demand machine blocks this dynamically via `forcingShared state.stack` (refusing with `Refusal.sharedEffect` if any `.update` frame is on the stack), while the typechecker blocks it statically (`Ty.computation` is non-shareable, `argumentAllowed` rejects `!type.isComputation`, and the elaborator enforces `noActivity`).
- **Deterministic Multi-Resource Tariff:** `forceHostedFrom` charges `1` tick per machine step (`25M–37M` ticks/s on a single desktop P-core, `27 ns`/tick) and pre-admits exact byte/tick costs *before* allocating strings, multi-word naturals (`naturalStepCost` past $2^{64}$), or host row fetches (`fetchCost d = (1 + 2b, b)`), alongside hard per-segment ceilings on `ticks` (`100k` default / `1M` max), `heap` cells, `stack` frames, materialized `Data` `nodes`, and canonical DAG-CBOR `bytes` (`1 MiB`).

---

## 3. Orthogonal Persistence, `CheckpointV3`, Lazy `Stored` State, and `Carry`

### 3.1 Verified Continuation Compaction and `CheckpointV3`

When an `Activity<A>` yields an in-process synchronous `World.Message` (`view`, `write`, `call`, `judge`, `holds`), `TurnLoop.drive` keeps the live `Turn.Suspension` struct in Lean memory and resumes directly via `Turn.resumeSuspended` (cutting 120 directory turns from `5.1–5.5 s` and `322G` user instructions down to `2.1–2.5 s` and `160G` instructions). Checkpoints are serialized **only** when a turn suspends across process/journal boundaries (`await`, `awaitUntil`, `interpret`, or cross-world `call`).

Because the demand machine is append-only on `heap : Array Cell` and lexical closures retain their entire enclosing `Environment`, naive heap dumps grow without bound across yields (`46,390` bytes median in the archive rehearsal; `20,338` tokens on a `Garden` prose suspension, `17,549` of which were duplicate program AST subterms). `delvetalk2` solved this with a four-stage verified pipeline (`ObjectiveBendDemandCollect.lean`, `ObjectiveBendCheckpointV3.lean`):

$$\mathsf{checkpoint}(s) \;=\; \mathsf{collect}\!\left(\mathsf{trim}\!\left(\mathsf{collect}\!\left(\mathsf{settle}(s)\right)\right)\right)$$

1. **`settle` (Cached-Origin Erasure):** Drops the unevaluated `Closure` origin from every `.cached origin value` cell (the machine reads an origin only from `.evaluating` cells).
2. **`trim` (De Bruijn Liveness Slot Zeroing):** `trimCellFast` (`@[csimp]` proved equal to `trimCell`) computes `Term.freeIn` / `Term.markFree` over each live closure and stack frame, redirecting every unread lexical environment slot to dummy address `0` so unreachable `let`-bound thunks become garbage before the second `collect`.
3. **`collect` with `canonicalOrder` (Walk-Invariant Heap Numbering):** Allocation order makes cell addresses shift whenever a turn forces one list element further. `canonicalOrder` numbers live cells in breadth-layered DFS rounds from `rootAddresses`, deferring `.variant` payloads (`cons` spines) to the next round so the control skeleton keeps stable addresses regardless of list traversal depth (validated by `orderValid`, falling back to `collectByAddress`).
4. **`CheckpointV3` Program-Dictionary & Relative Zigzag Encoding:**
   - Reconstructs `Dictionary.ofProgram entry.source.term` from the pinned package: any closure body matching the program's $i$-th preorder subterm (`termEq`, `withPtrEq`-accelerated) encodes as **1 token** `.nat (i + 1)`; environments and record field-name lists are table-deduplicated; heap addresses encode relative to their holder cell `i` via `toRelative i a` (zigzag delta when shorter than absolute `2 * a`, so relocated subgraphs encode identically!).
   - At the journal layer (`Host/Snapshot.lean`), token streams split into content-defined chunks (`cutBlocks`, 32–256 tokens per leaf, 2–16 children per internal node) stored once per journal in `blocks [{cid, items}]`.
   - **Measured impact:** Median rehearsal suspension shrank `4.6×` (`46,390 B` $\to$ `10,077 B`, `5.1 KB` single-speaker median) and new journal blocks per suspension dropped **`12.3×` (`74` $\to$ `6`)**.
   - **Mechanized soundness (`#assert_axioms`):** `stateV3_roundTrip` proves total decode/encode inversion for arbitrary dictionaries; `checkpoint_resume_segment` (`ObjectiveBendDemandCollectProofs.lean`, `ObjectiveBendDemandSettleProofs.lean`) proves via renaming simulation (`Related`) and erasure agreement (`Agree`) that resuming `checkpoint s` produces the **exact same verdict, remaining tick/byte budgets, and extracted `Data`** as resuming `s`, for every host `fetch` oracle.

### 3.2 Lazy `Cell.stored` Relations, Rolling Chunk CIDs, and OR-Set Commutativity

Passing a 2,048-row relation eagerly into a functional method cost `2,853 µs`, `292,448` ticks, and `45,357` checkpoint bytes even when the turn read a single row (`KERNEL-HANDOFF.md` §14–15). `delvetalk2` introduced **`Cell.stored`** (`DemandMachine.lean`, `Turn.lean`) and cell-level concurrency control (`Host/Ops.lean`):

- **On-Demand Row & Key Fetching (`Cell.stored`):** An object's state enters the machine as one unforced `.stored (.object scalarFields relationSizes) none` cell. `Relation<T>` is canonicalized in sorted DAG-CBOR key-byte order (`canonicalRows`, max `maxCellBytes = 256 KiB` per scalar block or individual row).
  - `Term.relationCount` reads `.size f n` in **1 transition (`0` rows fetched; `51` ticks vs. `49,238` walked)**.
  - `Term.relationLookup` runs native binary search (`Frame.relationSearch`) over `Stored.key f mid columns`, fetching at most $\lfloor \log_2 n \rfloor + 1$ key projections and fetching the full row `Stored.row f mid` **only if demanded** (`270` ticks and `1` row fetched vs. `292,448` ticks and `1,537` rows walked at $n = 2,048$).
- **Content-Defined Chunked State CIDs (`Turn.StateCells`):** A state's canonical DAG-CBOR block encodes its scalar fields plus an array of IPLD links (CBOR tag 42) to relation **chunks**, where a chunk boundary falls after any row whose CID's last byte is `< 4` (~1 in 64 rows). Single-row `insert`/`upsert`/`retract` binary-searches the `Array RowCell`, validates conformance **only on changed cells** (`theorem field_typed_iff`, `relation_typed_iff` in `ObjectiveBendCellConformance.lean`), and re-hashes **only the touched ~64-row chunk**—keeping 1-row write latency flat at **`0.72–0.93 ms`** from `16` to `2,048` rows (vs. `43–48 ms` whole-state hashing).
- **Sub-Object Read Sets and Commutative Optimistic Commits (`Store.readsOf`, `Ops.rootAdmits`):**
  - After each segment, `Store.readsOf` scans the heap once to extract `Reads {rows, spans, found, gaps}`: exact forced row keys, walked prefix `spans`, hit lookup keys (`found`), and **key-interval `gaps` `(after?, before?)`** where missed lookups fell!
  - At commit or resumption, `rootAdmits` permits a turn to commit even when a read object's version moved, provided either: (a) all read cells/gaps remain untouched (`cellsCurrent`) and staged edits do not collide, or (b) every intervening write and the turn's own edits commute (`keep`, `add`, `append`, `insert` re-applied and re-judged on current state, or `upsert`/`retract` on keys disjoint from `keysChangedSince`). Two concurrent agents raining on the same bell never abort each other; non-commuting `staleRoot` resumptions automatically re-run once from their journaled `TurnRequest` (`TurnLoop.resumeOne`).

### 3.3 Orthogonal World Evolution Across Host Releases (`Carry.lean`)

`delvetalk2` enforces a strict **Replay Edition Law** (`Limits.replayEdition = 20` in `Host/Store.lean`, with every derivation change from edition 1 through 20 documented inline): a binary refuses on open to replay a journal of another edition (`"a world replayed under rules it was not judged by would lie"`), and `deploy.genesis` refuses to initialize over any existing town directory without `--wipe-with-the-owners-word`.

Instead, `delvetalk-obend carry` (`Host/Carry.lean`, gated in CI by `deploy/carry-check.sh` against live town backups) migrates an entire inhabited world across compiler, library, and host upgrades:
1. Reads the verified `delvetalk.snapshot.v5` at the old journal's head (`checkAnchors` verifying 6 height anchors per object: version, pin, law, placed table, read policy, maker).
2. Recompiles every object from its journaled source-closure CID under the new compiler/library. Objects whose code changed advance `version + 1`: if existing state conforms to the new `State` type it stays; otherwise the package's pure `migrate(old: State_k) -> State` runs, verified not to alter any `fixed` field (`movedFixed`) or exceed `maxCellBytes`.
3. Preserves owner-amended laws (`kept`) while upgrading unamended package/genesis laws and `KIND` body stacks (`baselineTurn` tracking what genesis/refresh last wrote so user customizations are never clobbered).
4. Emits a `carried` genesis entry at `oldHeight + 1` chained by CID to the old head, retaining all bound `(principal, intent)` idempotency keys (`carriedIds`) and a hash-to-height map so historical `nosap-hodaz` 32-bit proquint slugs (`Host/Slug.lean`) continue to resolve across 12+ carries. Any object whose package was deleted (e.g. `Wake`, `Env`) or whose migration fails is carried `retired` in place with its state preserved and the refusal recorded as its law reading—never silently deleted.

---

## 4. Capability Governance, Unified `law`/`rule`/`want`, and Moldable Surfaces

### 4.1 One Decidable Linear Grammar, Three Modalities (`ObjectiveBendLaw.lean`, `Host/Law.lean`)

`delvetalk2`'s sharpest domain-design synthesis (`docs/OVERHAUL.md` §2, `docs/LAW.md`) collapsed access control, reactive triggers, self-discovering affordances, grown verbs, errands, clocks, and `Spween` scene guards into **one loop-free linear clause grammar** (`lawTicks = 100,000`, `clauseTicks = 12,500`) with three keywords:

| Modality | Syntax & Dynamic-Logic Reading | Semantics & Grief-Repellence Guarantees |
|---|---|---|
| **`law`** | `law NAME "reading": EXPR` (`[write]φ`) | Per-write safety predicate over `old`, `new`, cited `"O".F` roots, `request.*` facts (`subject`, `caller`, `kind`, `method`, `verb`, `clock`, `laws`, `refusedBy`), relational invariants (`insertOnly`, `appendOnly`, `writeOnce`, `monotone`, `unchanged`, `changed(new.F.COL) by TERM`), and filtered counts (`count(new.lines where verb == "rain")`). Refusals quote `"reading"` verbatim. Optionally followed by pure Bend `def law(old, new, request) -> Verdict` with declared `lawReads()`. |
| **`rule`** | `rule NAME "reading": EXPR then SPELL` (`[write]φ ⇒ send σ`) | Evaluated **after** commit on the post-write world (`Ops.reactions`). Holes `{TERM}` fill strictly as typed field data (never raw syntax injection, re-parsed via `Spell.renderChecked`). **Stranger-pays isolation:** a rule placed on your object by principal $P$ executes its follow-on delivery under **$P$'s own principal, tick ledger, and quota**—never refusing, staling, or spending the writer's turn! Chain depth is capped at `4`, firings at `8`/commit (spillover queued to `clock + i/8`, never dropped). |
| **`want`** | `want NAME "reading": EXPR asks SPELL` (standing `φ`) | Kernel-proved to read only current state and clock (`theorem parsed_want_reads_as_it_stands`, `#assert_axioms`—no `old.*` or `changed(...)`). Flips are journaled (`wanted`/`unwanted`) across writes, refusals, cited-object edits, and clock advances. `world.wanting` filters held wants to those whose filled `asks` spell is **currently admitted and offered to the querying reader** (`offeredTo`), rotating oldest-first daily so agents discover actionable open collaborations without central task queues. |

Four governance mechanisms around this grammar merit direct preservation:
1. **The Self-Amendment Anti-Lockout Metarule (`amendable`):** At creation, reprogram, and `amend` (`request.kind == 2`), the host rejects any law that does not admit a kind-2 amendment by its own proposer—statically preventing accidental permanent bricking of an object by a buggy predicate.
2. **Tenure and Autonomous Object Principals (`under "kind/X"`, `@<id>`, `Law.ownerAmends`):** Instances inherit their kind's laws, rules, and wants dynamically by reference (`under "kind/bell"`, bounded at `lawDepth = 4`). Inherited rules execute under the unforgeable object principal `@<id>` (neither lending the kind-owner's authority to instance code nor the instance-owner's authority to kind text), while `Law.ownerAmends` guarantees an instance's `owner` can always amend their object out from under a kind's `under` citation.
3. **Confused-Deputy-Safe Grants (`grantWith`, `callVia`, `sendVia`):** Authority across turns is represented by journaled `Grant {grantor, holder, to, object, method, until, fixed?, uses?}` records (`maxGrants = 4,096`, ring of 256 `GrantTombstone`s). Calling `callVia` never impersonates ambiently; it explicitly names `via: grantId`, merges and checks `fixed` record fields by canonical DAG-CBOR equality (`Ops.attenuate`), decrements `uses`, and re-verifies grant validity at commit (`judge`) and async delivery (`deliverOne`).
4. **Separate `behaviour` Revision Counter:** Placing a rule/want, growing a verb (`grow`), amending a law, or reprogramming advances `Object.behaviour` without bumping `Object.version`—so concurrent state writes are never staled by rule placements, while pending LLM interpretations (`interpretationSlot`, `resumeHeard`) invalidate cleanly if offered affordances change.

### 4.2 Reflective OS Primitives, Safe Moldable Views, and Verified Model Paint

1. **Dynamic Effect-Handler Interposition (`world.run` + `world.judge` + `world-try`):**
   - `world.run({object, method, argument, handler})` pushes `(depth + 1, handler)` onto `TurnState.handlers` (`TurnLoop.lean`). Every synchronous `World.Message` yielded at `depth + 1` or deeper is offered innermost-first to `handler.handle(state, message, context) -> Handled` (`answer {response} | pass`), allowing an in-world sandbox or mock card to virtualize `write` or `view` calls (`tests/test_handlers.py`) without host privileges.
   - `world.judge(edits)` dry-runs the full commit judgment (recording law-read roots) inside a turn without mutating state; `delvetalk try` (`world-try`) executes an entire turn + settle pass, discards writes, returns exact post-state CIDs and `if: bell/1 v4, kind/bell v2` optimistic guards (`refused moved` if anything shifted before cast).
2. **ReadPolicy-Filtered World Forks (`world-fork`, `world-scratch`, `world-cite`) and Historical `viewAt`:**
   - Any principal can fork a served world at height $h$ into a private `16 MiB` scratch world (`world-scratch`, max 2 per principal, auto-expiring after 360 journaled clock minutes). `forkGenesis` copies **only objects the principal's `ReadPolicy` permits** (`omitted` listing the rest), letting agents test live reprograms (`world-repl`) or multi-turn plans safely and import verified transcripts back via `world-cite` or `make` with `madeFrom` lineage.
   - Inside any turn, `world.viewAt::<S>({object, version})` time-travels by reconstructing and CID-checking historical state versions (`Ops.stateAt`).
3. **In-World Compiler Feedback Loop (`Workshop.obend`):**
   - `workshop check` and `world.checkObject({object, layers})` compile candidate Bend layers against a live object's closure with span-located diagnostics and dialect hints (`Hints.lean`), journaling zero state bytes.
   - `workshop make` asks `world.interpret` to draft Bend source and runs up to **3 automated compiler-diagnostic repair rounds** (`redrafted` feeding `checked.diagnostics` and `unreachedReading()` back to the model if `receive` is missing) before staging the verified draft in `held` for one-spell `workshop adopt` (which also holds unauthorized third-party PRs for an object owner to adopt!).
4. **XSS-Proof Capability-Gated Views (`View.obend`, `docs/VIEWS.md`) and ATProto Projection Repos:**
   - `def view(state, context) -> View.View` outputs a closed algebraic sum (`text`, `stack`, `row`, `button`, `ask`, `progress`, `table`, `grid`, `hexes`, `drawing`, `image` restricted to `data:image/png|gif|jpeg|webp;base64` with `0` external URLs, named palette `tones` only). Interactive `Act {action, fields}` controls render live **if and only if `offeredTo` proves the reader's law + `actions()` admit that form**, streaming diffs over SSE `/live/<id>`.
   - Every journal height maps deterministically to a k256-signed ATProto MST commit (`entry/<rev>`, `transport/repo.py`), with `docs/design/SPACES.md` specifying deniable BLAKE3-LtHash private `desk` intent spaces and `ReadPolicy`-derived `seat` fog-of-war view spaces paired with public per-height accountability `digest` records.
5. **Off-Journal Fact-Anchored Model Paint (`Host/Enchant.lean`):**
   - To prevent LLM hallucination (`OVERHAUL.md` §4: *"hob's one `say:` line was false and believed"*), `Enchant.assemble` extracts structured `Strokes` and numbered host-authored `Fact {id, kind, subject, value, clause}` rows. The model may output factual lines **only** as `[[id,...]]` index citations (expanded verbatim by `Enchant.part`), plus simile-prefixed imagery (`Like`, `As if`, `まるで`, `如`, …) and U+2026-credited verbatim resident quotes verified across **14 deterministic token/negation/copula/attribution clauses** (`Enchant.verify`). Verified renders cache off-journal by `(strokes, libraryPin, model)` digest: replay never calls a model, and a town with no model key runs 100% intact.

---

## 5. Where `delvetalk2` Hit Hard Walls

Auditing `Carry.lean`, `TurnLoop.lean`, `CheckpointV3.lean`, `KERNEL-HANDOFF.md` §16, `HOST-HANDOFF.md` §7, and the 6-facet security and performance reviews exposes four structural walls that `delvetalk2`'s substrate could not cross:

### Wall 1: Live Code Migration Cannot Carry Parked Continuations (`Carry.lean`, `Held.kept`)

In `delvetalk2`, live code evolution and asynchronous suspension are **mutually incompatible**:
1. **Syntax-Preorder Coupling in `CheckpointV3`:** Every serialized closure and stack frame in `CheckpointV3` indexes subterms by their preorder integer rank `i + 1` in `Dictionary.ofProgram entry.source.term`, and `Carry.resumable` (`Carry.lean:94–112`) requires `checkpoint.packetSha256 == entry.pin`. Any edit to an object's source, its `KIND` body stack, the standard library `world/lib`, or even generic-specialization ordering changes `entry.pin` and scrambles every preorder index and `Site` prefix!
2. **Entangled Heap Knots & Eager Relation Dumping (`TurnLoop.lean:291–300`):** Because a demand-machine suspension captures an arbitrary lazy heap graph containing partially forced `State` thunks and tied `fix` knots, `Held.kept` must call `Turn.materializeStored` before journaling any `await*`/`interpret` checkpoint—**eagerly materializing every unforced relation row into the 512 KiB checkpoint** and recording `spans := fields.map (·, none)` (locking the **entire key set** of those relations against concurrent writes!).
3. **Forced Abort or Refusal at `Carry` (`Carry.lean:24–33, 220–235, 405–424`):** When an object moves to new code during `carry` (or `reprogram`), its parked checkpoints **cannot resume**. `Carry.carryWorld` either:
   - **Drops** all parked suspensions on that object (`ended {how: broken}`, class `carried`) if the package defines a `carried {}` re-arm callback, or
   - **Refuses the entire world carry** unless the operator explicitly retires the object via `--leave OBJ`!
   - *Real production incident (`Carry.lean:226`):* `tide` ticks itself via a parked `awaitUntil`. Carrying `tide` dropped its suspension and queued a `carried:tide` re-arm delivery; because `carried:tide` originally omitted the carry height from its intent ID, a later carry's `carried:tide` collided with an earlier carry's already-bound `deliveryId` and silently failed to re-arm the town's clock until edition 13!

### Wall 2: Non-Collapsing, Synchronous-Only, Observable Effect Turtles

`world.run` (`TurnLoop.lean:2257–2277, 2345–2352, 2472–2501`) is an embryonic Houyhnhnm turtle, but hits four limits:
- **Zero tower collapse:** Every intercepted `World.Message` executes a full runtime `Data` serialization + pure interpreter invocation of `handler.handle(state, message, context)` per yield; stacking $k$ handlers multiplies per-yield interpreter work by $k$.
- **Stateless and untyped (`Data`):** A pure `handle` function cannot evolve its own handler state across yields of one turn, and constructs responses via untyped `Data.of::<...>` coercions checked dynamically at resume.
- **Blind to async suspension:** In `TurnLoop.drive` (`lines 2257–2260`), `await`, `awaitUntil`, and `interpret` dispatch **before** the `handlers` loop, and `mayWait` (`line 2348`) hard-fails with `"a wait inside a call is not supported"` whenever `depth != 0`! Thus **no `world.run` turtle can virtualize, sandbox, record, or multiplex an activity that suspends asynchronously**.
- **No mode parametricity:** Base code can call `world.inspect` on itself or observe remaining tick/byte budgets to distinguish whether a handler sits underneath it.

### Wall 3: Dynamic `Data` Boundary Tax, Unproved Metatheory Seams, and Multi-Twin Drift

- **Universal `Data` Erasure & Quadratic Admission:** Lacking staging and dependent/polymorphic packets, every `World.Message` erases payloads through `Term.toData` and re-verifies `Data.conformsUnder` at runtime. As the multi-facet audit caught, activity argument admission performed uncharged walks (`KERNEL-HANDOFF.md` §16.1), canonical `Data` field-truncation/normalization collisions threatened `grantWith` fixed-argument attenuation (`Canonical.lean:75`), and long type-alias chains could exhaust fuel in `fixed`-field checks.
- **Unclosed Soundness Obligations (`KERNEL-HANDOFF.md` §16):** Four key theorems remained unproved: (i) that static `noActivity` implies dynamic `Refusal.sharedEffect` is unreachable, (ii) a machine `State`-typing invariant preserved across `collect` and `trim`, (iii) `Canonical.decode (encode d) = normalize d` (checked by `#guard` only), and (iv) `Ops.applyEdits` row-delta completeness.
- **Four Evaluators + JSON-Pipe Transport Sprawl:** Maintaining Lean CBNeed alongside C, JS, and Python CBN reference evaluators (`impl/`) created `68` permanent `KNOWN_DIVERGENCE["shared-effect"]` cases; meanwhile, `transport/` grew past its 5,000-line ceiling to `16,733` LoC of Python communicating over newline-delimited JSON (`Host/DiskCache.lean` alone spent `~22%` of warm `serve` CPU parsing JSON packet caches and `15–20%` in pure-Lean SHA-256).

### Wall 4: Single-Writer Trusted Host and Quadratic Read/Law Scans

- **Trust vs. Cryptographic Soundness:** A town's k256-signed ATProto MST proves **log non-equivocation**, not transition validity; verifying validity requires replaying the entire journal from genesis in a trusted Lean binary, and cross-world `call`s (`Serve.cross`) cannot join roots, pass grants, or verify a foreign world without running in the same Unix `serve` process.
- **Host Scaling Bottlenecks:** Performance audits isolated discarded compilation caches in spell-routing/inspection helpers, wholesale cache wipes at `256` definitions / `1,024` requests, $O(R_{\text{old}} \times R_{\text{new}})$ row-diff scans in `insertOnly` / `changedRows`, and $O(H)$ linear journal walks in `viewAt` and `world-resolve` slug scans.

---

## 6. Synthesis for `dwwn`: Full Houyhnhnm Live Images Over `AuroraCore` and `Umem`

### 6.1 Architectural Transmutation Map

Every load-bearing invention in `delvetalk2` maps onto `dwwn`'s typed substrate with its runtime tax and soundness gaps removed:

| `delvetalk2` Primitive | `dwwn` Realization | What Changes |
|---|---|---|
| **LTUO `layer over` knot + `C_L(S, I)` contracts + `KIND` `madeFrom.components`** | `DisplayedSelf` Mixin `Telescope`s + Stage-A Wood LNL NbE + `MetaBushel` (`AssetId == BushelId ≠ vk`) | Open recursion and layer stacks collapse at compile time in **one NbE pass** to closure-free `L_SkewRig` regions (`0` runtime knot indirection, `0` JSON packet re-checks), while `MetaBushel` preserves object identity across proof-carrying `upgradeVk` and permissionless `ratchetOptimize`. |
| **Source-closure CID `pin`s (never binary hashes)** | `AuroraCore` Controlled-Unfolding `unfold_trace_hash` + `DeLaM` $\square(\Psi \vdash_L A)$ | Pins bind exact semantic declarations and recorded unfolding cones (`foundations/01` §5); compiler/supercompiler schedule ratchets carry `Exact` / `ZkAurora` equivalence proofs rather than incrementing an unverified `recompiledDifferently` counter. |
| **Lazy `Cell.stored` relations + ~64-row rolling chunks + `Reads {rows, spans, found, gaps}`** | 16-ary fixed-guard `PrefixUmem` (`CapNode` vs. `DataLeaf`) + `ReanchoredFPU` + `@confluent` `confluentJoin` & `StatelessGapAccumulator` | Replaces per-turn heap scans and $O(R \log R)$ array re-sorts with pointwise-composable `UmemPcm` spatial separation logic (`0` preimage bytes needed for disjoint frames, $O(1)$ `!roShoutPage` sensory mounts, `4,096`-delta gap fast-forwarding). |
| **Unified `law` / `rule` / `want` + `amendable` + `Tenure` + `grantWith`/`via`** | `FloorLive` & `PreservesDefined` + `ReactiveTrigger(..., !Resumption)` + `CapNode` membranes + `SpaceBank`/`SchedCtx` | `FloorLive` generalizes `amendable` + `Law.ownerAmends` (proving permanent unilateral exit and liveness beyond 1-step syntax amendability!); stranger-pays `rule` isolation becomes a standing `!Resumption` backed by the rule-owner's `SpaceBank` and `(B, T)` sporadic `SchedCtx`; `grantWith` becomes an unforgeable attenuated `CapSlot`. |
| **Single-writer DAG-CBOR journal + ATProto k256 MST + `SPACES.md` desks/seats** | `DragonsNet` PoWER journal + `BeltLatch` + `DagPcd` / Offline-Alice `CoReceipt` + `FrustumMembrane` / `DRGRABE1` | Upgrades trusted-host k256 receipts to succinct `DagPcd` / `RotateStmt` ZK receipts verifiable by any light client or chain `Anchorcall`; `SPACES.md` `desk`s and `seat`s gain true cryptographic confidentiality (`DRGRABE1` + `FrustumMembrane` `48 B` `blindSibling`s) rather than PDS-visible access control. |
| **`View.obend` + `world-scratch` forks + `Enchant.lean` + `hob`** | $\lambda_{\text{Widget}}$ (`uniq Widget i`) + `Grove` CmRDT Live Books + `GatedAffordance` + Fact-Anchored AI Lenses | Eliminates SSE re-render polling (`0%` idle CPU, in-place FIP widget mutation), replaces 16 MiB expiring `scratch` worlds with $O(1)$ rehydratable `Umem` fork-membranes + Pijul/Grove patch pushouts, and elevates `hob` + `Enchant` into a universal untrusted-AI membrane law. |

---

### 6.2 Solving the Hard Problem: Hot-Swapping Lower Houyhnhnm Turtles and Migrating Live State While `SoonSlot` Resumptions and IO Leases Are Parked Mid-Flight

How does `dwwn` pause or upgrade a live `Cell`—or hot-swap a lower Houyhnhnm turtle $I : A \to C$ to $I' : A \to C'$ (e.g., migrating a running actor from laptop native `L_SkewRig` C to an omniscient time-travel debugger, a `Hid<E>` VEIL hiding prover, a remote `SemVm` keeper, or an FPGA)—**without** hitting `Carry.lean`'s wall when asynchronous `SoonSlot` resumptions and kernel/NIC IO leases are parked mid-flight?

`delvetalk2` hit that wall because `CheckpointV3` fused three orthogonal things into one opaque token blob: *(i)* shared object state (`materializeStored`), *(ii)* source AST preorder numbering (`Dictionary.ofProgram`), and *(iii)* the concrete evaluator's lazy thunk graph. `dwwn` separates them across four typed invariants:

#### 1. Spatial Cut-Point Factorization (`P_released * P_held`) and Closure-Free Defunctionalized `Resumption`s

In `AuroraCore` (`L ⇄ K < M_s`), Stage-A Wood LNL NbE eliminates all higher-order closures and lazy thunks before execution, and every async suspension (`perform Call(cap, arg)` or `Soonvar<T>` await) occurs at an explicit polarized cut-point $y \in \mathcal{Y}$ typed as a negative co-dependent half-cut ([Foundations 01 §3.2](../foundations/01-polarized-adjoint-core.md)):

$$\mathsf{CutPoint}(y) \;:\quad \Gamma_y \otimes P_{\text{held}, y} \;\vdash_K\; A^+ \setminus_{\alpha : \mathsf{Resp}_y^-} B^-(\alpha)$$

By the **Bank-Confined `P_held` Law** ([Semantic OS 02 §4](../semantic-os/02-umem-sel4rt-and-resumptions.md)):
- All shared public prefixes `P_released` of the `Cell` **already satisfy the quiescent invariant `Inv` at the moment of yield**. There is **zero** partially evaluated thunk graph over `State`, **zero** `materializeStored` row dumping into the continuation, and **zero** full-relation key-span lock!
- What sits in the caller's generational `SoonSlot(slot_idx, gen)` is a flat, `64–256 B`, first-order **Live-SSA Frame Record** `(y : YieldTag, live_words : Tuple(Γ_y))` split cleanly across the bunched `(Φ ; Δ)` context: persistent `0 / ω / !roShoutPage` captures reside in `Φ` (`pcmCore` $= \oc$, permitting multi-shot `!Resumption` cloning across $O(1)$ `Umem` forks), while exclusive linear captures reside in spatial `Δ` alongside the caller-bank-backed slice `P_held,y`.

#### 2. Zero-Abort Hot-Swap of a Lower Houyhnhnm Turtle ($I : A \to C \Longrightarrow I' : A \to C'$)

In `dwwn` ([Foundations 03 §5](../foundations/03-staging-nbe-and-supercompile.md)), a Houyhnhnm turtle is a stage-polymorphic functorial handler $\mathcal{H} : \forall (m > k),\; \square(\Psi \vdash_m A) \to \Uparrow^m_k (\mathcal{H}_{\text{ty}} A)$ over an effect signature $\Sigma_{\text{eff}}$. Because $\mathcal{H}$ lowers *both* the quiescent state type $S$ and the finite table of cut-point contexts $\{\Gamma_y\}_{y \in \mathcal{Y}}$, every compiled turtle lowering $I : A \to C$ automatically induces a verified `DataRefinement` readback/reification pair **at every cut-point $y$ as well as on $S$**:

$$(\alpha_S : S_C \to S_A,\;\; \gamma'_S : S_A \to S_{C'}), \qquad \forall y \in \mathcal{Y},\quad (\alpha_y : \mathcal{H}_C(\Gamma_y) \to \Gamma_y,\;\; \gamma'_y : \Gamma_y \to \mathcal{H}_{C'}(\Gamma_y))$$

When the meta-monitor hot-swaps lower turtle $I$ for $I'$ between turns—**even with $k$ `SoonSlot`s parked in-flight**:
1. Quiescent `Umem` state $c : S_C$ lifts and re-lowers via $c' := \gamma'_S(\alpha_S(c)) : S_{C'}$.
2. Every parked `SoonSlot(slot_idx, gen)` holding `(y, frame_C)` is rewritten **in place** to `(y, γ'_y(α_y(frame_C)))`—**keeping `(slot_idx, gen)`, its `ClockWheel` `expiryEra`, its `SchedCtx` `continuation_budget`, and its 48-byte `SoonPortHeader` completely unchanged**!
3. When the external counterparty, chain `Powercall`, or `LVar` resolver later fulfills `(slot_idx, gen)` with `reply : Resp_y`, execution resumes directly at cut-point `y` inside the newly NbE-collapsed turtle $I'$ (`0` dropped `awaitUntil`s, `0` `carried:tide` re-arm races!). By mode parametricity ($L, K < M_s$), the resumed base computation provably cannot detect that the turtle beneath it changed mid-wait.

#### 3. Live Code & Schema Upgrades (`upgradeVk` / `ratchetOptimize`) With Linear Continuation & Contravariant Response Adapters

What when the **upper `Cell` program or state schema itself** evolves (`oldVk` $\to$ `newVk` in `MetaBushel`, replacing `Carry.lean` + `reprogram`) while `SoonSlot`s are parked?

In `dwwn`, `MetaBushel`'s `LiveParkedContinuations` gate ([Semantic OS 01 §3](../semantic-os/01-panzk-semvm-and-zklean.md)) requires an upgrade package touching active yield sites to supply—alongside linear state migration $m_{\text{state}} : S_{\text{old}} \multimap_L S_{\text{new}}$—a **Typed Linear Continuation Migration Morphism**:

$$m_{\text{cont}} \;:\; \forall (y \in \mathcal{Y}_{\text{old}}),\;\; \left(\Gamma_y^{\text{old}} \otimes P_{\text{held}, y}^{\text{old}}\right) \;\multimap_L\; \Sigma (y' \in \mathcal{Y}_{\text{new}}).\;\; \left(\Gamma_{y'}^{\text{new}} \otimes P_{\text{held}, y'}^{\text{new}}\right) \otimes \square_L\!\left(\mathsf{Resp}_y^{\text{old}} \multimap_L \mathsf{Resp}_{y'}^{\text{new}}\right)$$

Look at the three bugs this single type signature kills at compile time:
1. **Zero Silent Escrow or Resource Drops:** Because $m_{\text{cont}}$ is a mode-$L$ linear arrow ($\multimap_L$), it is **ill-typed** to discard a linear `DRGPOOL5` note, an escrowed `CapSlot`, or a caller `SpaceBank` obligation held in $\Gamma_y^{\text{old}} \otimes P_{\text{held}, y}^{\text{old}}$! Either $m_{\text{cont}}$ threads every linear asset into the new cut-point $\Gamma_{y'}^{\text{new}} \otimes P_{\text{held}, y'}^{\text{new}}$, or it explicitly invokes the deterministic `abort(BrokenReason::Upgraded)` refund path returning the caller's held slice.
2. **Contravariant Wire Compatibility With Already-Sent `SoonPortHeader`s (Positive-State / Negative-Response Lens Pair):** External peers resolving `SoonSlot(slot_idx, gen)` will still deliver a payload of the *old* wire type $\mathsf{Resp}_y^{\text{old}}$ pinned in the 48-byte `SoonPortHeader`. Pairing covariant frame/state migration (`(Γ_y^old ⊗ P_held^old) ⊸ (Γ_y'^new ⊗ P_held^new)`) with the contravariant negative-authority response adapter $\square_L(\mathsf{Resp}_y^{\text{old}} \multimap_L \mathsf{Resp}_{y'}^{\text{new}})$ (or `0`-cost identity tag when $\mathsf{Resp}_y^{\text{old}} \equiv \mathsf{Resp}_{y'}^{\text{new}}$) in the `SoonSlot` descriptor adapts the incoming reply into $y'$ on arrival without re-contacting any remote peer!
3. **Zero Boilerplate for 99% Supercompiler & Shift-Cut Ratchets:** When `ratchetOptimize` changes `↑⁻ ↔ ↓⁺` `System D` sharing cuts, vectorizes loops via Slotted E-Graphs, or re-schedules `SemVm` regions, the cut-point boundary $\mathcal{Y}$ is preserved identically and the supercompiler emits $m_{\text{cont}} = \mathsf{id}$ automatically from its `Exact` / `SydTv` cut-point simulation certificate!

#### 4. Hot-Swapping Across Parked Kernel/Hardware DMA Leases (`InFlightLease(i, g)`)

Finally, what if a lower systems turtle has already submitted physical DMA or async OS operations (`io_uring` SQEs, `sDDF` NIC ring descriptors, NVMe page reads, or QUIC datagrams) currently holding a generation-counted linear buffer lease `InFlightLease(i, g)` ([Foundations 02 §6](../foundations/02-skewrig-fip-and-memory.md))?

By `dragons-net`'s `cancel_never_releases` theorem, the kernel or NIC DMA engine retains physical write access to `uniq Buf[i]` until the terminal completion event (`reapTerminal(cqe_final)`) is reaped—even after `requestCancel`! Unmapping or reusing `Buf[i]` during a turtle swap would corrupt memory. `dwwn` resolves this cleanly via a **Two-Layer Lease Steward Split**:

```
  ┌─────────────────────────────────────────────────────────────────────┐
  │  Upper Activity / Bushel Cell (Mode M_0 -> L ⇄ K)                   │
  │  • Yields at typed cut-point y; holds logical SoonSlot(slot_idx, g) │
  ├─────────────────────────▲───────────────────────────────────────────┤
  │  Swappable Houyhnhnm Turtle I  ==[ α_y ; γ'_y hot-swap ]==>  I'     │
  │  • Holds only pure Logical Wait Token IoWaitCap(i, g) ⊸ Resp_y      │
  │  • Zero raw pointers into pinned DMA pages!                         │
  ├─────────────────────────▲───────────────────────────────────────────┤
  │  Tiny Fixed Lair Lease Steward (~400 LoC verified Sans-IO L)        │
  │  • Owns physical DMA arena uniq Buf[i] & InFlightLease(i, g)        │
  │  • Enforces cancel_never_releases -> reapTerminal -> NextGen(i,g+1) │
  └─────────────────────────────────────────────────────────────────────┘
```

1. **Same-Host Turtle Swap (e.g., Native `L` C $\leftrightarrow$ Omniscient Debugger $\leftrightarrow$ Local `SemVm` Prover):**
   - **Zero IO cancellation or syscall disruption.** `InFlightLease(i, g)` remains active in the `Lair` Lease Steward's `io_uring` / `sDDF` ring while the turtle above it swaps via $\gamma'_y \circ \alpha_y$. When `cqe_final` arrives, the Lease Steward reaps `uniq Buf[i] ⊗ NextGen(i, g + 1)`, copies/transfers ownership of the completed slice into `Resp_y`, and wakes `SoonSlot(slot_idx, gen)` under the **new** turtle $I'$!
2. **Cross-Host / Cross-Silicon Migration (e.g., Laptop `Lair` $\to$ Remote Keeper or FPGA Accelerator):**
   - **Old host quarantine:** The old host's Lease Steward transitions `requestCancel : InFlightLease(i, g) ⊸ CancelingLease(i, g)`, keeping `Buf[i]` quarantined in local RAM until `reapTerminal(cqe_final)` fires (`0` use-during-DMA!).
   - **New host exact-once resumption:**
     - *Idempotent reads & content-addressed fetches (`!Sensory`, `EpochPIR`, `TensorZoda` DA strips, `pqtlsn` verifier reads):* Re-issued immediately by the new host's Lease Steward for the migrated `SoonSlot(slot_idx, gen)`.
     - *Mutating external messages:* Carry `dwwn`'s `BeltLatch`-anchored `(principal, intent)` idempotency token (directly inheriting `delvetalk2`'s Invariant 6: retrying an already-admitted `(principal, intent)` returns the retained receipt without re-executing effects; mid-record stream sockets either drain to the framing record cut-point before `BeltLatch` handoff or migrate cleanly via QUIC connection migration).

---

### 6.3 Bringing `delvetalk2`'s Social & Moldable Gems Into `Grove` + $\lambda_{\text{Widget}}$

Four user-facing design triumphs from `delvetalk2` should be adopted directly into `dwwn`'s `Semantic OS` (`L4d`):

1. **Standing `Want`s as Self-Discovering `GatedAffordance`s:**
   - Every `Bushel` / `Grove` object can export pure state-only `want` propositions (`parsed_want_reads_as_it_stands`, maintained incrementally in $O(\log n)$ by `SupportSheaf`). When a want holds, it projects a typed `GatedAffordance` (`(cap, guardProof)`—only visible as actionable to principals whose capability membrane and current `Floor`/law admit the answering transition!), giving human and AI inhabitants a decentralized, zero-coordinator discovery surface (*"What wants a hand"*).
2. **Solving `VIEWS.md` §7's Open `look` Problem via $\lambda_{\text{Widget}}$ Mode Split:**
   - `delvetalk2`'s pure `view(state, context) -> View.View` struggled with multi-step UI gestures (selecting a unit tile, then selecting a target hex in *Wesnoth-lite*) because every click had to be either a journaled `World` turn or a clumsy URL query hack (`?look.unit=7`).
   - In $\lambda_{\text{Widget}}$ ([Semantic OS 04 §1](../semantic-os/04-adjoint-gui-and-grove-media.md)), ephemeral local selection/hover/camera state lives purely in linear client mode $L$ (`uniq Widget i`, `0` journal turns, `0` network traffic, `0%` idle CPU), while committing an authoritative game move or contract spell fires a `GatedAffordance` turn into `Lair`!
3. **`FrustumMembrane` Fork-Cards Replacing Expiring `16 MiB` Scratch Worlds:**
   - Instead of `delvetalk2`'s separate `scratch/<principal>/<name>.journal` files (capped at 2 per user and deleted after 6 hours), `Umem`'s persistent `!roShoutPage` sharing + `FrustumMembrane` (`48 B` `blindSibling`s for unauthorized subtrees) makes every shared `Grove` card a zero-copy rehydratable world-fork: any reader can run `try` previews, edit code with live 3-round `Workshop`-style compiler/supercompiler feedback, and merge changes back via commutative `Grove` graph-CRDT patch pushouts or `MetaBushel` `held`/`adopt` proposals.
4. **The Universal `hob` + `Enchant` Membrane Law for Untrusted LLMs:**
   - `delvetalk2` proved in production across 100,000+ combined turns that LLMs make extraordinary collaborators inside a formal OS **when strictly stripped of ambient authority and unverified factual narration**:
     - *Inbound (`hob` law):* Models translate natural language or rough intent into typed `GatedAffordance` spells, `Grove` AST patch proposals, or candidate `L` programs + `Exact`/`ZkAurora` certificates—never bypassing `Judge` admission, and automatically pausing on `confirmFor` high-authority transitions (`upgradeVk`, `amend`, custody transfers).
     - *Outbound (`Enchant` law):* Any model-authored summary, multi-lingual telling, or poetic card header must cite host-extracted `AnchoredQuote` fact IDs `[[id,...]]` checked deterministically against live `Umem` strokes, cached off-journal by content digest so consensus, replay, and ZK verification remain 100% model-free.
