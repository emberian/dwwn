> **Historical Research & Design-Archaeology Log (`archaeology/01..17`):** This document preserves primary-source research and design-archaeology notes from Aurora's architectural synthesis. Where any proof-system selection, core calculus signature, or OS boundary differs from the finalized specification, [`ARCHITECTURE.md`](../ARCHITECTURE.md) and [`archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md`](18-proof-coldwater-dww-tricks-and-external-specs.md) are normative.

# 09 — Verified TigerStyle, Storage & Network Transports, and Chip-to-Rack Architecture

**Position in stack:** Systems execution laws, crash-atomic storage, zero-copy DMA/network dataplanes, and sovereign die-to-rack physical integration (`L1a` / `L3b` / `L4b` / `L4c` / `L5a`).  
**Primary sources audited:** `fn` (including the `fn1` DTN/NNTP quarry archive), `landd`, `leanuweave`, `spice-smt-bench`, `dragons-net`, `obend/lean/Obend/OS` & `Obend/Hardware`, `qsag-chip`, and `dregg-winter-workshop` (`TensorZoda`, `dregg-onion`).  
**Connects to:** [Foundations 02: SkewRig & Leases](../foundations/02-skewrig-fip-and-memory.md) · [Machines 02: Hardware RTL & Physics](../machines-and-silicon/02-hardware-rtl-and-physics.md) · [Semantic OS 02: Umem & seL4-RT](../semantic-os/02-umem-sel4rt-and-resumptions.md) · [Semantic OS 03: Soonvars & Durability](../semantic-os/03-open-world-soonvars-and-portals.md) · [Protocols 01: Authmesh & Onion](../protocols-and-roadmap/01-authmesh-dreggfi-and-onion.md)

---

## 1. Primary-Source Archaeology Across the Systems & Hardware Repositories

### 1.1 `fn`: ACL2 Stobj Machines, Deterministic Fault Simulation, and Two-Kernel Bridge

`fn` evolved across two distinct architectures:
- **The `fn1` Quarry (September–October 2026 archive, frozen at `6521f18c4`):** Combined RFC 3977 / 5536 / 5537 NNTP article peering with RFC 9171 / 9172 / 9174 **Bundle Protocol v7** Delay-Tolerant Networking (`bp-a2-final`, `bp-a3-service`, `bp-channel-composed`, `bp-clock-domain`, `bp-debt-engine`, `bp-fragment-guards-cost`, and RFC 5326 Licklider Transmission Protocol). Attempting to retrofit proof-carrying persistence onto pure Lisp values passing over a mutex exposed three structural bottlenecks: whole-state conversions across the FFI boundary, hand-maintained callback twins drifting from contracts, and proof obligations scaling quadratically across state tables.
- **`fn2` (Promoted November 2026):** Rebuilt bottom-up as a persistent event log, NNTP server, and durable `FNCT` stream engine (`201` ACL2 books, `~91 KLOC`, zero `skip-proofs`, zero `defaxiom`, zero `defttag`, zero `:program`-mode runtime functions), paired with a `~1.9 KLOC` SBCL + C non-blocking I/O adapter (`fn/host/`) and a Lean 4 metatheory and translation-validation workspace (`fn/meta/`, `~18.8 KLOC` handwritten + `~413 KLOC` emitted, zero `sorryAx` and zero custom axioms across `802` `#print axioms` checks).

#### Stobj Partitioning and Generator-Owned Machine Forms (`fn/books/`)
At assembly (`fn/books/core.lisp`, `fn/books/assembly*.lisp`), `make-event` synthesizes a single-threaded nested stobj `fn2-core` holding **57 child stobjs** (`31` domain tables declared via `defcorechild` and `26` per-machine tables) partitioned into five strict acyclic layers (`:a` execution & byte pool, `:b` durability & recovery, `:c` ordered LSM runs & folds, `:d` NNTP & transactions, `:e` `FNCT` streams & `fn2-auth` capability grants). Upward notifications across layers use constrained `encapsulate` hooks with explicit child-footprint (`KIDS`) contracts bound via `defattach`.

Five macro generators own both the executable stobj mutators and their frame theorems:
1. **`defcolumns` (`fn/books/columns.lisp`):** Emits Struct-of-Arrays (SoA) unboxed typed columns (`:bool`, `:u8`, `:u16`, `:u32`, `:u60`, `:link`, `:enum`), row recognizers (`wfp`, `shapep`), and `fn2-<table>-preserves` frame macros.
2. **`defmachine`, `defmachine-arms`, and `defcost` (`fn/books/machines.lisp`, `fn/books/machine-arms.lisp`):** Replaces handwritten Lisp callbacks with a total step language (`:let`, `:set`, `:next`, `:do`, `:issue`, `:repeat`, `:wake-row`, `:park`, `:charge`, `:stop`, `:halt`, `:goto`, `:wake`, `:nowake`). Cost envelopes (`:bytes`, `:steps`, `:descriptors`), written columns, next-phase transitions, and refusal routes are **derived statically from the AST**, making silent error absorption (`assert$?`) unwritable. Moving cross-row scheduler links (`ready-prev`, `ready-next`, `wait-reason`) into the global machine directory (`P1`) and compiling arms over only their touched child stobjs (`P3` child form) reduced per-machine certification to seconds without recompiling unrelated machines.
3. **`fn2-pool` (`fn/books/pool.lisp`):** Pre-carves up to 16 size classes at startup (`fn2-pool-carve-classes`) into a single byte backing array (`u60` base offsets, `u32` slot capacities) addressed by `(slot :u32, gen :u60)` handles across six states (`:free`, `:workspace`, `:leased-in`, `:leased-out`, `:handed`, `:retired`), with protected per-class credit reserves (`fn2-pool-credit-protected`) for drain, close, fence, and recovery paths. External bytes never touch the Lisp reader (`tools/host_check.py --read`).
4. **`deflayout`, `defrunschema`, and `defgrammar`:** Compile zero-allocation binary pool codecs paired with pure octet-list specs, typed LSM merge/fold schemas (`:unique`, `:latest`), and bounded wire command parsers.
5. **Weighted Principal Calendar (`fn/books/sched.lisp`, `fn/books/executor.lisp`):** `fn2-turn` enforces simultaneous turn caps (`H = 128` observations, `K = 64` calendar visits across an 80-slot fixed calendar interleaving 64 principal intrusive FIFOs with 4 protected service classes, `Aturn = 256` emitted descriptors) and per-visit budgets (`4 KiB` / `32` steps / `4` descriptors baseline). Wall-clock time never selects a machine; operations exceeding one quantum yield a continuation cursor.

#### Deterministic Fault Simulation (VOPR) and Staged Crash Cuts (`fn/sim/`, `~19.5 KLOC`)
The exact `fn2-core` transitions execute deterministically under a seeded fault-injecting simulator (`fn/sim/sim.lisp`) enumerating **28 fault classes** (`fn/sim/faults.lisp`):
- *Transport & peer faults:* `:fragment`, `:short-send`, `:delay`, `:reset`, `:half-open`, `:nonreading`, `:duplicate`, `:stale`, `:forged`, `:overcount`, `:malformed`, `:release-order`.
- *Storage media & controller faults:* `:read-io`, `:bitrot`, `:misread`, `:miswrite` (redirecting physical addresses while recording intended vs. physical offsets), `:lying-flush` (returning `:ok` from a barrier without advancing durable media!), `:tear`, `:no-space`, `:dead` (sticky device death surviving process restart), `:fail-slow`, `:crash`, `:flush-io`, `:short-write`, `:write-io`.
- *Clock faults:* `:monotonic-jump`, `:realtime-back`.

Three architectural mechanisms in `fn/sim/` and `fn/host/` stand out:
1. **Submission-Captured Fence Snapshots & 512-Byte Tear Radius (`fn/sim/storage.lisp`):** Every simulated byte carries `(pending :u8, durable :u8, stamp :u60, durable-stamp :u60)`. When a fence is submitted (`fn2-storage-fence-capture`), it snapshots `pending` and `stamp` *at submission time*, so a delayed fence completion cannot accidentally persist a later overlapping write, and fence completion (`fn2-storage-fence-bytes`) only updates `durable` where `durable-stamp < snapshot-stamp`, preventing an older concurrent fence from rolling back a newer `FUA` write. On crash (`fn2-storage-crash-unit`), any 512-byte failure unit with `stamp > durable-stamp` chooses non-deterministically in any order among `{old durable, pending, zeroes, garbage}` across all 512 bytes in that unit (modeling sub-sector collateral write damage while keeping clean 512-byte units intact unless an explicit bit-rot fault fires).
2. **Staged Physical Crash Cuts (`fn/sim/native-cut-program.lisp`, `fn/host/adapter.lisp`):** Physical operations split into `:before-take`, `:after-take`, `:before-physical`, `:after-physical` (syscall completed on media/wire, completion not yet posted to core), `:after-post`, and `:finish` (`fn2-sim-native-finish-is-atomic`). In the live SBCL host, `fn2-n-boundary` counts every `take`, `ack`, `syscall`, `device-syscall-return`, and `post`, abruptly exiting (`exit 86`) when `boundaries == FN2_KILL_AT`.
3. **Independent Non-Self-Reported Monitors (`fn/sim/check-own.lisp`, `fn/sim/check-work.lisp`):** `fn2-own` records FNV-1a digests over `:leased-out` byte ranges at submission and verifies byte-for-byte immutability and generation stability until terminal release (`fn/books/borrow-release.lisp`), while marking `:leased-in` bytes unwritten until physical completion. `fn2-check-work-visible` snapshots the posted FIFO before `fn2-turn` and compares against outbox/harvest deltas afterward so self-consistent undercharging counters still fail.

#### Lean 4 Metatheory and Candid Assurance Diagnosis (`fn/meta/`, `ASSURANCE-AUDIT-20261113.md`)
Lean 4 (`Fn2.Square`, `Fn2.Coherence`, `Fn2.Conservative`, `Fn2.Param`, `Fn2.TypedModel`) proved the universal double-categorical frame theorems ACL2 could only instantiate per machine—including trace coherence (`coherence`), its shared-allocator counterexample (`acceptClose_without_g2`, where `accept` and `close` live on distinct machines yet contend on the free-row count), `BitVec w` column refinement (`pw4_table_refinement` and narrowed-width truncation counterexample `pw4_deadline_u32_breaks_refinement`), and live two-kernel body evaluation (`Fn2.ACL2.Translation.evalExport` + `echo_free_certificate` over all 57 children).

Equally instructive are the **six gaps** exposed by `fn`'s November 13–15 audits (`ASSURANCE-AUDIT-20261113.md`, `FINISH-20261113.md`):
1. `defthm-owed` registered obligations without proving them: top-level durability (`commit-durable-all.lisp`) and turn-invariant preservation had an executed 1-turn counterexample (`319620bed`) because intermediate frame invariants (`J5/F/X/Q`) were omitted, and unrestricted readonly checkpoint inputs refuted `FN2-CHECKPOINT-INSTALLATION-PACK-MEMBER-FIELDS-TYPE` (`81d1db0b7`).
2. Early witness checks accepted zero-argument `T` thunks without checking formula binding (repaired in `4f7f05f8f` via live-formula positive + negated-hypothesis/negated-conclusion predicate evidence).
3. Exporting untyped ACL2 S-expressions (`unnormalized-body`) back into Lean's `Val` universe covered only `58` of `263` roots, left `:logic` vs. SBCL `:exec` (`RETURN-LAST` / `mbe`) unbridged, and forced raw FFI substitutions (`host/b3-native.lisp` BLAKE3, OpenSSL BIO) into the trusted base.

**Lesson for `dwwn`:** Keeping specifications in Lean, machine semantics in untyped ACL2 stobjs, and I/O in SBCL + C created three separate semantic worlds. Compiling `fn`'s `defcolumns` + `defmachine` + `fn2-pool` laws **natively inside `AuroraCore`'s `(L_SkewRig ⇄ K_μ~μ)`** keeps one kernel, zero S-expression re-parsing, zero `:owed` theorem placeholders, and native zero-allocation machine code.

---

### 1.2 `landd`: Destination-Dominated Outboxes, Epoch-Shifted Fencing, and Physical View Confinement

`landd` (`5` Rust crates: `landd-core`, `ast-sweep`, `landd-train`, `landd-sim`, `landd`; `240/240` workspace tests passing) built a speculative `git merge-tree` train and content-addressed tree analyzer. Four mechanisms transfer directly to `dwwn`'s distributed storage and execution runtime:

1. **Destination-Dominated `Delivery` Outbox (`landd-core/src/delivery.rs`):**
   - State machine `Fresh | Unknown | Refused { attempts, not_before } | Declined { evidence } | Completed { evidence }`, keyed by domain-separated BLAKE3 over canonical `{ repo, target_ref, lane_tip, expected_old, merged_head }` (with deterministic merge-commit timestamps `max(parent_dates)` so retries map to the identical binding and cannot reset `sends.checked_add(1)`).
   - `start()` persists `Unknown` via `fsx::create_exclusive` **before** any network packet leaves the host. While `Unknown`, `declined()` is **statically refused** (`DeliveryError::OutcomeUnknown`): the node must read actual ancestry from the *push* destination URL first. Conversely, `complete(AncestryEvidence)` succeeds from **every** state (even `Declined`), because destination state dominates local uncertainty or sibling carry races.
2. **Crash-Durable Prefix-Bucket & Ancestor Directory Sync (`landd-core/src/fsx.rs`):**
   - Two-level hex directory fan-out (`ab/cd/<key>/r<rev>.json`) avoids directory scans (`O(1)` `open` + galloping revision lookup).
   - `create_exclusive` writes to a 64-bit random temporary file (`O_EXCL`), calls `sync_all()`, `hard_link`s to the revision path, unlinks the temp, and `fsync`s not only newly created parent directories, but also **`SYNC_DEPTH = 6` already-existing ancestor directories** (`create_dirs`), closing a subtle concurrent-writer crash race where Writer B creates a file under a directory Writer A created moments ago but has not yet `fsync`ed!
3. **Power-Loss-Monotone Epoch Fencing (`landd-core/src/pod_ledger.rs`):**
   - High-rate task claims run in SQLite WAL at `synchronous = NORMAL` (surviving process `SIGKILL` while risking power-loss rollback of the last few frames), yet **every database open advances `authority.epoch` at `synchronous = FULL` before serving**, and every claim issues `token = max(token, epoch << 32) + 1` bounded below `(epoch << 32) | 0xFFFF_FFFF`. Even if power loss rolls back recent `NORMAL` claims, post-recovery tokens live in `(epoch + 1) << 32` and **can never collide with a pre-crash fencing token** (serialized as decimal strings once `|token| >= 2^53` to prevent IEEE-754 integer truncation in JSON clients).
4. **Physical Namespace Confinement Over Static Cone Heuristics (`landd-train/src/runner.rs`, `HARDENING.md`):**
   - Units execute inside Linux `bwrap` (`--unshare-user --unshare-ipc --unshare-pid --unshare-uts --unshare-cgroup-try --unshare-net --die-with-parent --new-session --clearenv`), mounting read-only system roots, a throwaway `--tmp-overlay /work` over exact object-store blob materializations (banning `git archive` `.gitattributes` mutation), and a single writable `/landd-out`.
   - Before spawning, `canonical_or_missing` resolves symlinks **before** `..` components (up to 40 hops, matching kernel VFS resolution even for non-existent leaf paths) to reject any `sandbox_ro` mount that could expose signing keys or state directories (`RunnerError::Exposed`), while `CustodyEnvelope` (`landd-custody/v2`) refuses to sign receipts at three independent layers if `isolation == None` and zeroizes `Secret` bytes via `write_volatile` on `Drop`.
   - Supervisor safety against hostile children uses `GroupGuard` (`kill(-pid, SIGKILL)` on the process group before `wait()`, preventing orphaned pipe-holders from hanging stdout/stderr), rolling `2 KiB` stderr tail draining, and `O_NOFOLLOW | O_NONBLOCK` regular-file `1 MiB`-capped result-frame reads.
   - **Empirical cone lesson (`HARDENING.md`):** On a real 4,015-file, 1,216-test Python corpus, sound static dependency tracking (`ast-sweep`) widened **1,205 of 1,216** cones to the whole tree because shared test-support modules performed dynamic path reads and subprocess spawns. Static analysis over an ambient-authority language cannot substitute for capability-enforced physical views (`PrefixUmem` `FrustumMembrane` / `CapNode` mounts).

---

### 1.3 `leanuweave`: Segmented `I`-Confluence, Priced Repair Menus, and Fail-Closed Native Archives

`leanuweave` (`185` Lean 4 modules, `25,747` constants audited by `TrustFloor` with zero Mathlib dependency, zero `sorryAx`, and zero `native_decide`, linked into a pure-Rust runtime passing `177/177` tests) mechanizes exactly when distributed state requires coordination and what every coordination boundary costs:

1. **`SegmentedIConfluent` (`leanuweave/Uwueave/Segmented.lean`):**
   - Refines binary Bailis `I`-confluence (`IConfluent I`) via Whittaker–Hellerstein segmentation over a projection $\sigma : S \to \text{Seg}$:
     $$\mathsf{SegmentedIConfluent}\;\sigma\;I \;:=\; \forall x\,y,\; \sigma(x) = \sigma(y) \to I(x) \to I(y) \to I(x \sqcup y) \land \sigma(x \sqcup y) = \sigma(x)$$
   - The fiber-preservation conjunct $\sigma(x \sqcup y) = \sigma(x)$ is load-bearing: without it, a single merge silently teleports replicas across a seam and destroys subsequent coordination-free steps.
   - `budget_not_iconfluent` and `budget_segmented` prove both sides on `QuotaState`: globally, conserved balances violate `IConfluent` (merging two distinct $10+0$ and $0+10$ allocations under pointwise join yields $20 > 10$), whereas fixing $\sigma = \mathrm{Prod.fst}$ (the per-device escrow allocation) makes local spends **100% coordination-free**, restricting consensus/anchor touches exclusively to quota re-allocation seams!
2. **Content-Addressed Acyclicity & Cone Verdict Transport (`Uwueave/Acyclicity.lean`, `ConeVerdictTransport.lean`):**
   - Naming nodes by cryptographic digests of `(contents, parents)` guarantees structural DAG acyclicity without runtime cycle scans.
   - `cone_verdict_transports_across_rebase` and `universal_transport_iff` prove that exact equality on cone inputs `∀ p ∈ K, a p = b p` is both sufficient and necessary for transporting arbitrary pure gate verdicts across speculative merge trains, while `naive_tip_rebase_unsound_on_transitive_edit` constructs a concrete disjoint-diff failure (`edit "d"` and `edit "f"` each pass alone, yet their 3-way merge fails!) and `bisect_isolates_culprit` isolates an adjacent `(pass, fail)` culprit pair in $O(\log k)$ probes **with zero monotonicity assumption**.
3. **Canonical Multi-Axis `FiniteRepairMenu` & `Preoscript` (`Uwueave/FiniteRepairMenu.lean`, `PREOSCRIPTING.md`):**
   - Rather than collapsing distributed tradeoffs into fake scalar weights, `Repair.Price` retains an explicit **eight-axis vector** (coordination crossings, trust, latency, rollback exposure, metadata growth, disclosure, staleness, availability). `FiniteRepairMenu.synthesize` validates `entries.length ≤ maxEntries` and strict `Canonical` ID order before returning either the least-ID applicable `Found` proof-carrying repair or an exhaustive refusal proof `minimum_none_exhaustive`.
   - `Preoscript` (`ObservedCertifiedReport`, `AuthenticatedFrontier`, `AuthenticatedWorldContext`) requires four explicit premises (`ObservationBoundary.Authentic`, `runningReach`, `worldReach`, and world-indexed `CheckedCertificate`) before transactional `preo_export_v3` emits canonical V3 frames (`D5 4A ...`), rolling back the Lean environment cleanly on any phase or resource-cap refusal.
   - **Candid elaboration-memory finding:** `preo_export_v3`'s serialized $N=16$ benchmark measured `6.706 MiB/item` incremental peak RSS (exceeding its `4 MiB/item` target), confirming why `dwwn` compiles `AuroraCore` under Gratzer/AnTT opaque-by-default controlled unfolding rather than Lean 4 CIC elaborator term-expansion.
4. **Five Explicit Journal Domains & Fail-Closed `RuntimeInit` Archive Linking (`docs/RUNTIME.md`, `rust/build.rs`):**
   - Separates `ArtifactJournal`, `DocumentJournal`, `HistoryJournal` (requiring causally closed parent prefixes), `BufferedHistoryJournal` (volatile bounded out-of-order staging), `HistoryArrivalJournal` (durable pre-classification arrival checkpointing), and `AuthenticatedMoveJournal` (`UWAMV401`, hash-chained execution-base-pinned raw kind-3 requests decoded exclusively by Lean).
   - `Uwueave/RuntimeInit.lean` imports the exact six exported kernel roots; `rust/build.rs` queries Lake's exact transitive object closure, byte-snapshots every `.o`, compiles one `shim.c`, verifies exact archive membership post-`ar`, and re-runs `lake --no-build` to reject stale, extra, or mixed-generation object files.

---

### 1.4 `spice-smt-bench`: Multi-PDK Nanoscale TCAD, Continuous-Defect PCB EM, and Real Enclosures

`spice-smt-bench` (`std`-only zero-dependency Rust `spice2smt` compiler + Lean 4 workspace proving **`19/19` physical benchmark propositions over `ℝ`** via `TranscendentalField` / `realTF`) closes the analog, power-electronics, and PCB physical-layer gap below digital RTL:

1. **Six-PDK Device & Interconnect Formulations (`src/pdk.rs`, `src/stamp.rs`, `docs/PCB_AND_TCAD_MODELS.md`):**
   - **`asap7` (7 nm Tri-Gate FinFET):** Stamps tri-gate scaling length $\lambda_{\text{fin}} = \sqrt{T_{\text{eff}} t_{\text{ox}}}$, 1D subband quantum confinement shift $\Delta V_{\text{th,QM}}(T_{\text{eff}}) = \frac{\hbar^2 \pi^2}{2 m^* q}(T_{\text{eff}}^{-2} - T_{\text{fin,0}}^{-2})$ ($+7.8\text{ mV}$ for $-1.0\text{ nm}$ fin etch), exponential DIBL, pure-`exp` EKV all-region inversion (`ekv_softplus_witness_nonneg`: $\exp(y) = 1 + \exp(z)$ eliminating `log`), and 2D $5 \times 3$ cross-section Poisson + Scharfetter–Gummel off-state leakage (`13`, $\le 10\text{ pA/\mu m}$).
   - **`gt2n` (2 nm 3-Sheet Gate-All-Around Nanosheet):** Stamps 4-sided wrap $\lambda_{\text{GAA}} = \sqrt{\frac{3}{4} T_{\text{ns}} t_{\text{ox}}}$, sub-nanometer inner-spacer fringing capacitance $C_{\text{isp}}(L_{\text{isp}} + \Delta L_{\text{isp}})$ (`08`), and coupled electro-thermal fixed points $T_{\text{ch}} = T_{\text{amb}} + R_{\text{th}} V_{DS} I_{\text{stack}}(\psi, \phi_n, T_{\text{ch}})$ (`gaa_self_heating_ge_ambient`), separating safe BEOL heat sinking (`14a`, $\le 410\text{ K}$) from degraded buried-oxide thermal runaway (`14b`, $> 410\text{ K}$).
   - **`ihp_sg13g2` (130 nm SiGe BiCMOS HBT):** Stamps graded-Ge base bandgap narrowing $\exp(\Delta E_{g,\text{Ge}} / V_T)$ and monotone high-injection Kirk collector push-out (`04a`/`04b`).
   - **`gan_sic` (48 V GaN-on-SiC Power HEMT):** Symbolically differentiates slew-driven switching waveforms $\dot{V}_{\text{sw}}(t)$ to inject exact nonlinear depletion Miller displacement current $C_{gd}(v_{dg})(\dot{v}_g - \dot{v}_d)$ with $C_{gd}(v) = C_{\min} + C_{gd0}/\sqrt{1 + (v/V_{\text{bi}})^2}$ into the half-bridge gate SOA ODE (`07`).
   - **`gf180mcu` & `sky130` (180 nm / 130 nm Planar Bulk CMOS):** Stamps Shockley ESD clamps (`01`, `06`, `10`) and coupled parasitic `pnp`/`npn` SCR latchup holding physics with explicit well/substrate tap and emitter-ballast resistances (`05`).
   - **Continuous-Defect PCB Multiphysics (`09a`–`12b`):** Encodes the 5D IPC Class-3 manufacturing defect polytope $\mathcal{D}_{\text{fab}} = (\Delta w_{\text{etch}}, \Delta s_{\text{etch}}, \Delta h_{\text{lam}}, t_{\text{cu}}, \varepsilon_{r,\pm})$ across Hammerstad–Jensen microstrips, FR-4 glass/epoxy fiber-weave differential-to-common-mode skew $\Delta\tau = \frac{\ell}{c_0}(\sqrt{\varepsilon_{\text{eff},+}} - \sqrt{\varepsilon_{\text{eff},-}})$, split reference-plane slot detour inductance $L_{\text{slot}} \in [3.5, 6.0]\text{ nH}$ (`12a` $\ge 70\text{ mV}$ bounce vs. `12b` stitched return-via fence strictly within $\pm 25\text{ mV}$ across all 80 trapezoidal steps), and Class-II MLCC DC-bias capacitance collapse $C(v) = C_{\min} + C_0 / (1 + (v/V_{\text{sat}})^2)$ + BGA solder-void $R_{\text{void}}$ transient PDN droop (`11`).
2. **Kernel-Checked Rational Paving & Brouwer Fixed-Point Witnesses (`IntervalCheck.lean`, `BoxRoot.lean`):**
   - `IntervalCheck.lean` implements arbitrary-precision `QRat` / `QInterval` arithmetic, proves rational scaling-and-squaring exponential lower bounds $(1 + q/2^m)^{2^m} \le \exp(x)$ (`exp_ge_qrat_iterSq`, reciprocating `exp(-x)` for upper bounds), eliminates removable $0/0$ cancellation in Scharfetter–Gummel Bernoulli fluxes (`sg_cancellation_free_identity`, `bern_global_bracket_zero`), and replays $n$-dimensional branch-and-bound `UNSAT` trees (`paving_unsat_sound`, e.g., the 23-box PCB DFM certificate in `PcbCertificate.lean`).
   - Conversely, for fault discovery (`SAT`), `--root-box` pairs opposite hypercube faces with residual signs so Lean verifies continuity and **Brouwer's fixed-point theorem** over `ℝ`—proving that an unguarded `ihp_sg13g2` SiGe bandgap (`04a`) harbors a hidden low-current Trojan equilibrium $v_{\text{ref}} \in [-1\text{ mV}, 10\text{ mV}]$ missed by default Newton–Raphson SPICE seeds, and proving its elimination across the entire PVT + $\Delta E_{g,\text{Ge}}$ box once the startup diode is added (`04b`).

---

### 1.5 Cross-Reference Foundations: `dragons-net`, `Obend/OS`, and `qsag-chip`

| Subsystem & Primary Files | Proved Systems / Silicon Invariants Inherited by `dwwn` |
|---|---|
| **`dragons-net` Entry & Ring Lifecycles** (`docs/decisions/0002-entry-and-memory.md`, `DN/Dataplane/Io/Lifecycle.lean`, `DN/Dataplane/Ring/{RecycleOnce,Counterexample}.lean`) | **1.** CakeML's compiler theorem holds *only* for non-returning `main` (`export fun` drivers fell outside the proof and hit ARMv8/RISC-V callee-saved bugs); batching 64 polled events per boundary crossing reaches `15.6 ns/reply` (`259,600 req/s`). **2.** `cancel_never_releases` & `sendZc_release` (`releaseOnAnswer_early` / `releaseOnData_early` counterexamples): DMA leases return only after terminal completions (`!MORE`, plus `NOTIF` on zero-copy TX in either order). **3.** `conservation_fails_without_nodrop` (`leak_forever`): droppable completion queues permanently leak provided-buffer IDs under multishot bursts; `NODROP` + worst-case CQ sizing is a soundness precondition. |
| **`dragons-net` Crash Filesystem & Keyed Journals** (`DN/News/{FsModel,JournalCrash}.lean`) | Pillai/Bornholt crash semantics (`Data.Leaves`: `kept <+: c ∧ c.length ≤ high`; `Entry.Leaves`: `step_widens` / `fails_widens` until trusted `syncDir`), **sticky post-`EIO` untrust** (`Data.untrust`: once `fsync` fails, dirty-page clean-bit poisoning renders subsequent `fsync`s untrusted until power cycle!), and offset+keyed frame tags (`Unforged`: secret per-journal key prevents attacker-controlled article payloads from mimicking valid journal frames inside a torn tail; `steady_crash`, `found_cut`). |
| **`Obend/OS` Microkit, `sDDF`, SMMUv3, & NVMe** (`Sel4MicrokitKernel*.lean`, `SddfOwnership.lean`, `SmmuDmaConfinement.lean`, `SmmuRadixTables.lean`, `NvmeDurablePersist.lean`, `DragonStyleAppliance.lean`) | **1.** Acyclic CDT single-pass revocation (`revokeCap_severs_all_descendants`), sporadic `(B, T)` temporal isolation (`mcs_temporal_isolation_bound`: $\le \lceil \Delta T / T \rceil B + B$), and TOCTOU-free ingress (`copy_into_private_pd_frame_before_verify`). **2.** Arbitrary-$N$ `sDDF` `Pair N` ring conservation (`ring_ownership`), 64-bit wraparound alignment (`machine_head` for $N \mid 2^{64}$), monotonic lease invalidation (`released_view_stays_stale`), and descriptor-only driver confinement (`driver_descriptor_only`). **3.** 4-level ARM SMMUv3 Stage-2 radix page-table compiler (`compileManifestToRadixArena`, `walkSmmuV3Stage2_agrees_on_region`, `arenaProtectedByKernelPtB`, `RegionsNonCoalescable`, $\le 4$ frames per single-4K stream `single4K_stream_tables_le_four`, `OBEND.SHE.SMMU_MANIFEST/v1`). **4.** Multi-epoch NVMe volatile-cache + `FLUSH` + single-LBA `FUA` `cSHAKE256` superblock durability (`dragonstyle_appliance`, `cold_outbox_refuses`, `unbounded_generations_via_checkpoint`). |
| **`qsag-chip` & `Obend/Hardware` Silicon** (`hardware/{ass2,asic,fpga,aws_f2}`, `Fabulous/Readback.lean`, `DprStutter.lean`, `Polis/EpiphanyCompositor.lean`) | **1.** `ASS2-0P5 / Dregg-64`: 5.0 V `GF180MCU` 64-bit `DIT = 1` crypto-RISC, Two-Ring `W^X` MPU (`4 KiB` `I-ROM` vs. `256 B` Ring-3 `D-SRAM`), `3,136` async-clear `latrnq_1` secret latches (`0` CSPs in SRAM), `33/35` CoSO TRNG + NIST SP 800-90B hardware lockouts, candid `< 6 aF` Pelgrom RO-PUF non-claim, `WOTS+C` + `Cut-the-Hash` (`13 + 25n` cycles), dual-slot FRAM anchor. **2.** `QSAG-NI v2`: `512 KiB` 8-bank SRAM autonomous WHIR verifier (`92.83 MHz` IHP SG13G2, `3.60M` core cycles for 258 KB proof via `0x50 OP_VERIFY_PROOF_AUTO`, `32,768`-cycle FLR scrub). **3.** Zero-PnR-trust `fabulous-readback@1` bitstream cones (`consistent_exists_unique`), 3-phase `ICAP` clamped DPR (`DprStutter`), and cycle-exact `EpiphanyCompositor` consent-chrome non-occlusion (`scanlineConsentMuxRtl_cycle_sound`). |

---

## 2. Verified TigerStyle as Structural Laws of `AuroraCore` (`L_SkewRig ⇄ K_μ~μ`)

TigerStyle (as practiced in TigerBeetle and elevated into macro-checked stobjs in `fn`) rests on four operational commandments: **zero dynamic allocation after initialization, explicit static upper bounds on every loop and queue, paired assertions carrying invariants across boundaries without whole-state rescans, and deterministic fault simulation over virtualized time/storage/network.**

In `fn`, enforcing those laws across untyped ACL2 stobjs, SBCL raw Lisp, and exported Lean S-expressions left seams (`defthm-owed`, `RETURN-LAST` `:exec` drift, manual budget tables). In `dwwn`, Verified TigerStyle becomes **five static typing judgments of `AuroraCore`'s `(L_SkewRig ⇄ K_μ~μ) < M_s < G` core**:

### 2.1 Law TS-1: Zero Post-Boot Allocation via `SkewRig` + `CreditStore` + Columnar `GIDesc`

Every state machine, protocol table, and buffer pool in a `dwwn` `Lair` or appliance compiles without a garbage collector, without Lean `lean_inc`/`lean_dec` RC headers, and without CakeML's 5-word `cake_bitmaps` heap header:

1. **First-Class Columnar `GIDesc` Tables (Replacing `defcolumns`):**
   - A `TableSchema` in Mode $L$ is a `GIDesc` product of fixed-capacity unboxed `BitVec w` / `UInt64` arrays (`rows : Fin (MaxRows + 1)`, `col_j : Vec (BitVec w_j) MaxRows`) held at grade `uniq`.
   - By `GIDesc.Orn₀.runtimeArity_eq`, indexing a column by `zero`-graded row-validity, foreign-key link bounds (`:link`), or phase-subset witnesses (`(:phase-subset (P ...))` from `fn` G3) occupies **zero runtime bits** while compiling reads and writes directly to base-plus-scaled-offset array loads and stores (`Fn2.TypedModel.pw4_table_refinement`, without the `Val` list intermediate!).
2. **Sized Reuse Credits (`◊ k`) & Static Arena High-Water Marks (`CreditStore`):**
   - Tree and DAG structures (`PrefixUmem` 16-ary nodes, `Grove` CRDT patches, `SemVm` ASTs) allocate exclusively against pre-sized startup `SpaceBank` slabs. Destructuring a `uniq` $k$-word node yields `◊ k` reuse credits consumed in place (`fip_store_conservation`), while one-hole traversals use exact-arity derivative zippers (`zipGIDesc_frame_arity`: zero heap allocation, zero call-stack recursion!).
3. **Bunched `(Φ ; Δ)` Spatial Context Splitting:**
   - Read-only shared tables (`omega` / `!roShoutPage` $\in \mathsf{pcmCore}$) live in persistent zone $\Phi$; exclusive mutable columns, `fn2-pool` byte slices, and DMA leases (`uniq` / `lin`) live in spatial `*`-bunch $\Delta$. Because `omega · uniq = bot` (`SkewRig` closure lock), no multi-shot callback or standing `ReactiveTrigger` (`!Resumption`) can capture a mutable pool slice or table handle, and spatial frame preservation across 57+ tables is automatic in $O(|\text{touched fields}|)$ (`ReanchoredFPU`)—retiring `fn`'s quadratic cross-stobj frame matrix!

### 2.2 Law TS-2: Total Step Quanta, `WCET` Coeffects, and Mandatory Resumable Continuations

`fn`'s `defmachine-arms` proved that every handler turn must be bounded simultaneously in **bytes, compute steps, and I/O descriptors**, and must **yield a continuation rather than truncating or looping unboundedly**:

1. **Multi-Dimensional Step Coeffect $\mathcal{R}_{\text{tiger}} = (\text{cycles}, \text{bytes}, \text{descriptors}, \text{proof\_rows})$:**
   - Mode $L \leftrightarrows K$ types every machine arm and `.sembook` region as an indexed computation:
     $$\Gamma_{\Phi} \;;\; \Delta_{\text{in}} \;\vdash_{L \leftrightarrows K}^{\mathcal{R}_{\text{tiger}} \le \mathbf{B}_{\text{quantum}}}\; M \;:\; \mathsf{StepOutcome}(\Delta_{\text{done}}, \Delta_{\text{parked}})$$
   - `for` / `:repeat` constructs require a compile-time `Nat` or profile-pinned `Fin N` bound; unbounded `while` loops cannot be formed in Mode $L$, and general coinductive streams in Mode $K$ must cross an explicit yield shift (`↑_yield`) that deposits a `64–256 B` live-SSA `Resumption` into the caller's pre-allocated `SoonSlot(idx, gen)`.
2. **Eliminating Silent Absorbs & `assert$?` Escapes:**
   - Every effectful primitive (`poolReserve`, `ringSubmit`, `umemLookup`, `verifyAuto`) returns a linear sum of its *entire* answer set (mirroring `fn`'s `:answers` check). Because linear outcomes have no `drop` rule (`zero ⋢ lin`), every refusal code (`:exhausted`, `:stale`, `:io`, `:bounds`) must be routed explicitly to a typed park, retry cursor, or named stop reason—while keeping `P_released` (all shared `Bank_Floor` state) invariant-clean (`Bank-Confined P_held` law).
3. **Coupling to `seL4-RT` `(B, T)` Sporadic `SchedCtx` Admission:**
   - The compiled static cycle/row upper bound `WCET(M)` feeds directly into the kernel's `SchedCtx` gate (`WCET(M) ≤ sc.head_refill`, backed by `mcs_temporal_isolation_bound`) and `fn`'s 80-slot principal-plus-protected-service calendar (`L · m` starvation bound, zero wall-clock scheduling dependence).

### 2.3 Law TS-3: Compile-Time Pair-Assertions, Carried Invariants, and Constructive Falsifiers

TigerStyle mandates *pair assertions*: asserting an invariant both before writing/sending data and upon reading/receiving it across a boundary, while never re-scanning the entire database on the hot path (`fn` Engineering Law 7: *"carry the invariant and prove it preserved"*).

In `AuroraCore`:
- **Split-Boundary Type Contracts + Runtime Hardware Guards:**
  - *Internal transitions ($L \to L$):* Pre- and post-conditions travel as `zero`-graded refinement witnesses `{ s : State // Inv s }` erased to `0` instructions after proof checking.
  - *Physical trust boundaries (NIC ingress, NVMe DMA readback, `QSAG-NI` PCIe BAR, `ASS2` SPI mailbox):* Pair-assertions compile to **both** an outbound `zero`-cost type obligation on the producer **and** a mandatory fail-closed `Judge` decoder (`Format.decode`) on the consumer after `copy_into_private_pd_frame_before_verify`—defeating bit-flips, cosmic-ray SRAM upsets, and DMA hardware faults without trusting memory to match its prior proof!
- **Banning Unproved Obligation Registries (`0` `:owed` Keystones):**
  - `fn`'s November 13 audit proved that registering `defthm-owed` propositions separately from code lets false turn invariants (`319620bed`) and missing readonly preconditions (`81d1db0b7`) survive into certified builds. In `dwwn`, every critical transition square (`defsquare` equivalent in Foundations 04) is a first-class typed morphism in `AuroraCore` accompanied in the *same* module by:
    1. An inhabited positive execution witness satisfying the full antecedent and conclusion; and
    2. Explicit hypothesis-removal falsification witnesses proving each security/framing premise is non-redundant (e.g., `pw4_deadline_u32_breaks_refinement`, `conservation_fails_without_nodrop`, `systemLayout_refuses_dev_private`).

### 2.4 Law TS-4: Three-Valued Outcome Discipline & `SegmentedIConfluent` Placement

Combining `fn`'s outcome law, `landd`'s `Delivery` outbox, and `leanuweave`'s `SegmentedIConfluent`:

1. **`Accepted | Refused | Uncertain` Is Never Collapsed:**
   - Every mutation crossing an asynchronous I/O or network boundary has return type:
     $$\mathsf{CommitReply}(A) \;::=\; \mathsf{Accepted}(A, \mathsf{Receipt}) \;\mid\; \mathsf{Refused}(\mathsf{RefusalReason}) \;\mid\; \mathsf{Uncertain}(\mathsf{OpId}_{64}, \mathsf{EpochFence})$$
   - Persist intent (`Unknown`) *before* external actuation (`landd` `Delivery::start`); forbid transitioning `Unknown → Refused/Declined` without reading authoritative destination/media evidence; allow destination completion evidence to settle `Unknown → Accepted` idempotently; and mint fencing tokens from `epoch << 32` (`epoch` bumped durably at `FULL` barrier on boot/open) so post-crash retries never alias pre-crash in-flight actuation.
2. **Automatic Coordination Placement via `SegmentedIConfluent`:**
   - State projections proved `@confluent` or `@segmented_confluent(σ)` (`Uwueave.Segmented.budget_segmented`, `LVar` interval narrowing on `Soonvar<T>`, per-Lair pre-escrowed `SpaceBank` / `TabAllowance` slices) execute locally with **zero global locks and zero chain touches**, triggering a closed-world `BeltLatch` or `Anchorcall` barrier *only* when a transition mutates the segment fiber $\sigma(x)$!

### 2.5 Law TS-5: First-Class VOPR Deterministic Simulation Over Algebraic `SysIo` Effects

In `AuroraCore`, the `main` reactor (`dragons-net` Decision 0002) performs zero ambient syscalls. It interacts with the physical world exclusively through a typed linear effect signature $\Sigma_{\text{SysIo}}$:

```text
effect SysIo where
  ringSubmit   : (port : Port) → (cmd : IoCmd) → uniq Buf[i] ⊸ InFlightLease(i, g, cmd.kind)
  ringHarvest  : BatchCap → K (BoundedVec CqeEvent BatchCap)
  monotonicNow : Unit → K LogicalTick          -- never selects scheduler order; drives 4×64 ClockWheel only!
  trngRead     : Unit → K (Option Entropy64)   -- explicit health-fault None path (ASS2 RCT/APT)
```

Because `main` is parametric over the handler of $\Sigma_{\text{SysIo}}$, **one identical compiled `L ⇄ K` artifact** links against two handlers:
1. **Production Native Handler:** Bare-metal `seL4` Microkit `sDDF` SPSC shared-memory rings (or Linux `io_uring` + `IORING_OP_URING_CMD`).
2. **Deterministic VOPR Fault Handler (`AuroraSim`):** Driven by a seeded PRNG over `fn`'s 28 fault classes (`sim/faults.lisp`), `sim/storage.lisp`'s submission-snapshot fences & 512-byte tear-radius chooser, `FsModel`'s sticky post-`EIO` `untrust` bit, and `native-cut-program`'s 6 staged crash cuts (`:before-take` through `:after-post`), while running Ghost-mode (`G`) `OWN` (buffer-digest & generation-lease invariance) and `WORK` (pre/post-FIFO turn budget conservation) monitors on every step!

---

## 3. Storage Architecture: Defeating Silent Corruption From Flash Die to Global DA

### 3.1 The Complete Physical Fault Model (Why `fsync` on POSIX Filesystems Fails)

Real SSDs, NVMe controllers, and OS page caches exhibit six distinct failure modes that destroy naive WALs and Merkle stores:

| Physical Storage Fault | Mechanism in Real Hardware / OS | How `dwwn` Defeats It |
|---|---|---|
| **1. Sub-Sector / Multi-Page Torn Writes** | Power loss mid-program leaves a mix of old, new, zero, or metastable NAND charge across 512 B LBAs inside a 4 KiB/64 KiB frame (`fn` `fn2-storage-crash-unit`). | Append-only ZNS / arena `4 KiB` frames (`never` partially re-filled!), keyed offset-bound `TurboSHAKE256` frame tags (`Unforged`), and single-LBA atomic `FUA` superblock switches across `2 × 2` alternating anchor banks. |
| **2. Misdirected Writes** | Controller FTL bug or firmware glitch writes a valid page at physical LBA $p' \neq p$ (`fn2-fault :miswrite`). | **Parent-Held Context-Bound Hashes:** Every `Ref` pins `(domain, lba, allocation_id, page_kind, len, expected_hash)` where the page header embeds `(history_id, incarnation, lba, allocation_id)`. A valid page read from the wrong LBA or stale reuse epoch fails verification immediately. |
| **3. Phantom Writes & Lying Flushes** | Drive volatile DRAM cache reports completion or ignores `fsync`, dropping acknowledged sectors on power cut (`fn2-fault :lying-flush`). | Parent-held hashes in the `FUA`-fenced root/superblock detect missing dependencies on read/scrub; under the default `broad` fault contract, an unexplained bad batch after a valid anchor/seal enters **`Damaged` / `Unknown` quarantine** rather than silently truncating acknowledged history! |
| **4. Sticky OS Page-Cache `EIO` Poisoning** | Linux VFS marks dirty pages clean after a failed `fsync`, making a subsequent `fsync` return `0` (`OK`) on unwritten data (`DN.News.FsModel.Data.untrust`). | Primary path **bypasses the OS page cache completely** (`sDDF` raw NVMe queues / Linux `/dev/ngXnY` `io_uring_cmd` / `O_DIRECT`). On POSIX fallback (`Lair` desktop files), any `EIO`/`ENOSPC` barrier error trips sticky `untrust = true`, halting acceptance and forcing cold recovery from durable media. |
| **5. Silent Media Bit-Rot / Retention Decay** | NAND charge leakage flips bits months after a clean fence (`fn2-fault :bitrot`). | **Local `Codeword-IS-Storage` (`TensorZoda`):** Immutable `roShoutPage` and blob extents are stored natively as systematic `GF(2^64)` RS/Cauchy codeword strips (`d` minimum distance), scrubbed incrementally in background calendar slots and self-healed locally from parity strips (`< d/2` errors). |
| **6. Whole-Image Rollback / VM Snapshot Replay** | Hypervisor or attacker restores an older, completely self-consistent disk image (all local checksums and signatures pass!). | Hardware monotone anti-rollback anchor (`ASS2-0P5` `VAULT_RECORD` + dual-slot SPI FRAM `BeltLatch`, or `Tpm2NvMonotoneAnchor` + `VmGenId` fork detection) **plus** external peer/chain frontier witnesses (`A-INDEPENDENT-FRONTIER`). |

### 3.2 Raw NVMe ZNS & Block SPSC Pipeline (`sDDF` / `io_uring_cmd`)

On sovereign server blades and dedicated `Lair` appliances, `dwwn` eliminates the filesystem VFS, inode tables, and block-layer bounce buffers altogether, generalizing `Obend.OS.NvmeDurablePersist` and `fn`'s `STORAGE-DESIGN-ASTRA`:

```
  [AuroraCore L⇄K Commit & Sealer Machines]
         │
         │  GenToken(slot, gen) + Stage-2 SMMU-confined persistWal frames
         ▼
  ┌─────────────────────────────────────────────────────────────────────────┐
  │  sDDF Storage Ring Pair (seL4 Microkit)  OR  io_uring_cmd (/dev/ngXnY)  │
  │   • Available / Used UInt16 SPSC queues (N | 2^64, ring_ownership)      │
  │   • Zero page-cache, zero VFS locks, submission-captured fence epochs   │
  └──────────────────────┬──────────────────────────────────────────────────┘
                         │  NVMe ZNS / Raw Namespace Commands
         ┌───────────────┼───────────────────────────────┐
         ▼               ▼                               ▼
  [Anchor Bank A/B]  [Recovery Arena Zones]      [Immutable ZNS Payload Zones]
   4 fixed LBAs       Sequential 4 KiB WAL        64 KiB OrderedRun pages &
   (2 banks of 2)     frames; bounded scan        TensorZoda GF(2^64) strips
   Single-LBA FUA     independent of lengths      via NVMe Zone Append (0 FTL GC!)
```

1. **Why NVMe Zoned Namespaces (ZNS) Match `fn` + `PrefixUmem` Exactly:**
   - Conventional SSDs run a proprietary Flash Translation Layer (FTL) with hidden garbage collection ($3\times$–$5\times$ write amplification, unpredictable `fail-slow` tail spikes, and silent LBA remapping).
   - NVMe ZNS exposes erase-block-aligned sequential-append zones (`ZSLBA`, typically `64 MiB`–`256 MiB` per zone) with hardware `Zone Append` and explicit `Zone Reset`.
   - `fn`'s three durable object lifetimes map 1:1 onto physical ZNS zone classes with **zero FTL garbage collection**:
     - *Anchor & Epoch Control Partition (Conventional Namespace or SLC/PLP NVRAM LBAs `0..7`):* Holds the authenticated geometry header and **four fixed anchor slots arranged as two alternating banks of two** (`Bank 0: LBA 2,3`; `Bank 1: LBA 4,5`), updated strictly via `NVMe FLUSH` $\to$ single-LBA `FUA` write (`Obend.OS.NvmeDurablePersist.commandFor .commit`) only *after* the target checkpoint batch's own fence has completed.
     - *Journal Recovery Arena Zones (`ZNS Class J`):* Pre-authorized in the active checkpoint's arena directory (`STORAGE-DESIGN-ASTRA §G`). Every commit writes fresh `4 KiB` (`S = 4096`) frames carrying `(magic, kind, history_id, incarnation, writer_epoch, commit_no, allocation_id, ordinal, len, payload, zero_pad, keyed_turboshake_tag)`—never partially appending into an already-acknowledged `4 KiB` frame.
     - *Immutable Payload & `OrderedRun` Zones (`ZNS Class P / R`):* Grouped by operator retention-placement hints (`fn` Decision 3), receiving streamed `TensorZoda` codeword strips and `64 KiB` (`P = 65536`) `PrefixUmem` / LSM run pages. A zone is `Zone Reset` in $O(1)$ hardware time **only** after every extent inside it passes `fn`'s four-conjunct authoritative release predicate (`retention discharged ∧ durable obligations released ∧ active leases == 0 ∧ recovery protection ended` after anchor bank promotion), moving any surviving records first via a normal committed relocation batch.
2. **Pre-Write `BEGIN_WRITER_EPOCH` Fencing:**
   - Immediately upon boot recovery—before a single ordinary WAL or payload write can be queued—the storage engine commits and fences a `BEGIN_WRITER_EPOCH` maintenance batch advancing `writer_epoch`, pairing every subsequent physical extent with `allocation_id = (writer_epoch, monotone_counter)` (never reused, even on cancellation). Any torn write from a dead predecessor epoch is immediately identifiable on scan.

### 3.3 `Codeword-IS-Storage`: Fusing `PrefixUmem`, `fn` Separated Payloads, and `TensorZoda`

In `dregg-winter-workshop`, storage serialized raw bytes to disk and then **re-encoded** them into Reed–Solomon / Tensor ZODA matrices whenever a `CoReceipt`, zkML weight check, `DRGBLE1` bucket, or DA proof needed an opening. Meanwhile, `fn` separated immutable BLAKE3 range-verifiable payloads from its pageable metadata runs.

`dwwn` fuses both into **one physical representation (`Codeword-IS-Storage`)**:

1. **Inline Small State vs. Out-of-Line `TensorZoda` Extents in 16-Ary `PrefixUmem`:**
   - Small actor state (`anchoredCells`, `48 B` salted leaves) and `CapNode` capability guards (`16`-ary fixed-guard nodes) serialize compactly into `64 KiB` `OrderedRun` / checkpoint pages protected by parent-held physical hashes `TurboSHAKE256("dwwn/phys-page/v1" || header || body)` and `ReanchoredFPU` sibling digests.
   - Any immutable `roShoutPage(2^k)` (`≥ 16 KiB`), `CoReceipt` `ZKU1` coset-masked witness table, zkML model checkpoint, or `fn` stream payload is arranged as a 2D matrix $X \in \mathbb{F}_{2^{64}}^{2^{k_r} \times 2^{k_c}}$ and written directly to NVMe ZNS **as systematic rate-$\rho$ ($\rho \in \{1/4, 1/8\}$) `TensorZoda` codeword strips** $Y = G \tilde{Y}$ (`Dsig.Crypto.TensorZoda`)!
2. **Three Simultaneous Wins From `Dsig.Crypto.TensorZoda`:**
   - **Zero-Encode Proof & DA Serving (*The Accidental Computer*):** By `zoda_tensor_check_equals_mle_eval` and `split_prefix_fold_equals_unified`, the stored codeword rows *already are* the Stage-0 `BinPcs` / `JointOpening` commitment leaves! Answering a verifier's multilinear evaluation query `mle (r ++ r') X` or a peer's `Qrom128` Data Availability Sampling probe (`zoda_das_128_rate4_bound`, `zoda_qrom128_rbr_rate4_bound` $\le 2^{-265}$) is a **direct zero-copy NVMe ZNS `pread` / P2P DMA of the requested fiber strips**, requiring zero NTT/FFT encoding on the read path.
   - **Sub-Blob Verified Range Reads & Local Bit-Rot Self-Healing:** Systematic message columns read back at $1\times$ bandwidth with Merkle/BLAKE3 chunk-counter range proofs (`fn` `STORAGE-DESIGN-ASTRA §D`), while parity strips heal up to `< d/2` corrupted or torn sectors locally (`unique_decodability_ball`, `zoda_matrix_vector_exact`).
   - **Clean Separation of Content Identity vs. Physical Placement:** Relocating a `TensorZoda` extent during ZNS zone cleaning updates its parent's `allocation_id`-bound physical `Ref` without altering a single bit of its algebraic `TensorZoda` / `roShoutPage` content root `H(sub)` (so KeyKOS `Sensory` mounts and cached `JointOpening` commitments never invalidate on storage compaction!).

### 3.4 Two-Slot Successor-Overlay Commit Pipeline & Four-Class Honest Recovery

Inheriting `fn` Execution Rule 8 and `STORAGE-DESIGN-ASTRA §§E–J`:

1. **Chained Two-Batch Preparation (`RA = Apply(R0, A)`, `RB = Apply(RA, B)`):**
   - Two static commit slots allow Batch `B` to stream out-of-line ZNS payload strips and build its read-visible in-memory overlay (`InfiniFilter` + delta map) **against Batch `A`'s proposed successor `RA`** while Batch `A`'s NVMe `FLUSH + FUA` barrier is in flight.
   - Batch `B` is **forbidden** from submitting its journal seal frames until `A`'s barrier succeeds (giving `B`'s valid seal cryptographic evidentiary weight that `A` passed a complete fence!), and `install` is a single $O(1)$ atomic root-handle swap—never executing unbounded index mutations inside the critical commit step.
2. **One Unified Pageable `OrderedRun` Engine for Metadata & Folds:**
   - All keyed indices—permanent exact `Message-ID` / nullifier / operation-ID bindings (retaining exact octets so hash/filter probes never decide equality!), durable stream cursors, `SpaceBank` quotas, and `State = Fold(Summary_k, Events_{k+1..n})` views—share one pageable `64 KiB`-page sorted-run engine with per-run `Ribbon` / Binary Fuse filters and bounded background compaction.
   - History discard is gated strictly on a proved observation-preserving `Summary_k` simulation (`D13`), kept distinct from physical checkpointing and signed transparency statements.
3. **Four-Class Evidence-Driven Recovery (`Intact | TornTail | Damaged | Unknown`):**
   - Recovery scans **every** `4 KiB` frame offset in the active checkpoint's recovery arena (never trusting a damaged frame's length field or next-pointer to skip ahead, and never ignoring a newer singleton anchor slot!).
   - Under the default `broad` fault contract, a bad terminal batch with no contradicting witness is classified `Unknown` (fencing dependent mutations for operator/quorum reconciliation rather than silently rolling back potentially acknowledged writes), whereas `TornTail` truncation (`DN.News.JournalCrash.found_cut`) is authorized only when `BeltLatch` / witness frontier evidence or an explicit `crash-only` hardware PLP contract proves no acknowledged commit lies in the torn suffix.

---

## 4. Network & Transport Architecture: Sans-IO Zero-Copy Rings From PCIe/CXL to Anonymous WAN

### 4.1 The `main`-Owned Sans-IO Reactor & Generational Linear DMA Leases

Synthesizing `dragons-net` (`Decision 0002`, `Io.Lifecycle`, `Ring.RecycleOnce`, `Ring.Counterexample`), `fn` (`fn2-pool`, `borrow-release`), and `Obend.OS.SddfOwnership`:

```
  uniq Buf[i] ──submit(kind)──▶ InFlightLease(i, g, kind)
                                   │               │
                          requestCancel()     reap(cqe / notif)
                          (0 buf release!)         │
                                   ▼               ▼
                              CancelingLease ──reapTerminal──▶ uniq Buf[i] ⊗ NextGen(i, g+1)
```

1. **Why `main` Owns the Reactor Loop:**
   - The compiled `AuroraCore` `L ⇄ K` server enters once at `main`, pre-allocates all `SpaceBank`, `fn2-pool`, `SoonSlot`, and `sDDF` / `io_uring` descriptor arenas, and polls harvest batches (`H ≤ 128` completions per turn) without ever re-entering initialization or exposing internal `L` heap frames to asynchronous kernel/device writes.
2. **Exact Linear DMA Lease State Machine in Mode $L$:**
   - Every DMA-capable `fn2-pool` slice is indexed by `(slot : UInt32, gen : UInt62)` (`gen = 2^62 - 1` retires the slot permanently into `fn2-pool-retired-count`; `released_view_stays_stale`).
   - Three static completion disciplines (`DN.Dataplane.Io.Lifecycle.Kind`) govern return of `uniq Buf[i]`:
     - `Once` (NVMe ZNS read/write, single-shot recv): releases on the single terminal CQE.
     - `Multishot` (provided-buffer `IORING_OP_RECV` / RDMA SRQ): holds lease across every `MORE` CQE until the final `!MORE` CQE (`multishot_released`).
     - `SendZc` (zero-copy NIC/RDMA TX): holds immutable `:leased-out` borrow until **both** `data = true` and `notified = true` (`IORING_CQE_F_NOTIF`) arrive in either order (`sendZc_release`, preventing `releaseOnData_early` payload corruption while NIC DMA is still reading PCIe DRAM!).
   - `requestCancel` transitions `InFlightLease ⊸ CancelingLease` **without** releasing the buffer (`cancel_never_releases`).
   - **Live-Image Hot-Swap Quarantine (`LeaseSteward` Seam):** Physical `fn2-pool` DMA slices, `sDDF` `DevicePools`, and `(slot, gen)` lease tables reside in the fixed `Lair` Sans-IO Lease Steward below swappable Houyhnhnm live-image `SemBook` / turtle code. Because parked `Resumption` frames inside caller `SoonSlot(idx, gen)`s hold only logical slot capabilities rather than raw DMA pointers or subterm AST indices, hot-swapping an actor or protocol implementation mid-flight (`DataRefinement` lens on `SoonSlot` frames) never invalidates or double-recycles an in-flight kernel/SMMU DMA buffer!
3. **Mandatory No-Drop Completion Queue Sizing:**
   - By `DN.Dataplane.Ring.conservation_fails_without_nodrop`, provided-buffer rings leak slots forever if the CQ can drop completions. Every `sDDF` `used` ring, `io_uring` CQ, and RDMA CQ in `dwwn` enforces `NODROP` in hardware/kernel configuration **and** sizes `cqCap ≥ 2 · maxSqInFlight + multishotPoolSlots`, making CQ overflow unreachable by static capacity accounting!
4. **Split Control-Copy vs. Bulk Zero-Copy Payload Discipline:**
   - Small control headers (`72 B` `DragonStyleAppliance.envelope`, `48 B` `SoonPortHeader`, `132 B` / `180 B` `dregg-onion` headers) are **copied into `Exclusive` verifier-private frames before parsing or verification** (`copy_into_private_pd_frame_before_verify`), eliminating shared-ring double-fetch / TOCTOU races completely.
   - Bulk immutable payloads (`TensorZoda` `GF(2^64)` codeword strips, zkML checkpoints, `DRGBLE1` buckets) live in dedicated Stage-2 SMMU-confined `.dev` payload frames verified by cryptographic commitment (`envelope_binds` / parent `Ref` / `TensorZoda` root) and stream zero-copy between NVMe ZNS, `QSAG-NI` SRAM, and NIC TX rings!

### 4.2 Intra-Blade & Rack-Local Fabric: SMMUv3-Confined PCIe P2P, CXL, and Credit-Scheduled RoCEv2 / Ethernet

Inside a blade and across a top-of-rack (`ToR`) `100/400 GbE` or CXL switch, `dwwn` enforces **hardware-verified default-deny DMA confinement** (`Obend.OS.{SmmuDmaConfinement, SmmuRadixTables, SddfOwnership}`):

1. **Compiled ARM SMMUv3 / IOMMU Stage-2 Radix Tables (`SmmuV3RadixArena`):**
   - No PCIe endpoint (NIC, NVMe ZNS SSD, FPGA, GPU, CXL device) ever sees physical RAM directly or runs under `streamId = 0` / `wildcardStreamId`.
   - At boot, `AuroraCore` compiles the signed `OBEND.SHE.SMMU_MANIFEST/v1` (`smmuManifestDigest_binds`) via `compileManifestToRadixArena` into 4-level hardware radix tables (`STE → L0 → L1 → L2 [2 MiB block | Table] → L3 [4 KiB page]`, proved exact by `walkSmmuV3Stage2_agrees_on_region` with static frame budget $\le 4$ frames per 4K-region stream `single4K_stream_tables_le_four`).
   - Three hardware invariants hold across all DMA bursts (`checked_confinement`):
     - `arenaProtectedByKernelPtB`: No device stream's IOVA window overlaps the SMMU Stream Table or radix page-table frames themselves.
     - `commitPrivateFrames` & `kernelAndCodeFrames` have **zero** `.dev` mappings; `egressOutboxFrames` have **read-only** `.dev` mappings (`!m.writable`), so a compromised NIC firmware can read signed outbound frames to transmit them but can never fabricate or mutate an outbox entry!
     - Userland `sDDF` driver Protection Domains (`nicDriver`, `nvmeDriver`) map **only** `descriptorFrames` (`driver_descriptor_only`)—a crashed or subverted driver C/Rust state machine cannot even read packet or disk payload bytes!
2. **Controlled PCIe Peer-to-Peer (P2P) & Rack-Local Credit-Scheduled Transport:**
   - Authorized P2P Stage-2 IOVA windows allow NVMe ZNS controllers to DMA `258 KB` `QSAGZKH2` / WHIR proof pages straight into `QSAG-NI`'s `BAR4` / `PCIS` staging window, or DMA `TensorZoda` DA strips straight into NIC TX payload rings without polluting CPU L3 caches.
   - Instead of IEEE 802.1Qbb Priority Flow Control (PFC)—which causes rack-wide head-of-line pause storms and circular buffer deadlocks—every rack-local RDMA / custom-Ethernet / CXL message channel uses **explicit end-to-end receiver credit grants** (`fn2-pool-credit-available` + `SoonSlot` reservation): a sender cannot emit a frame unless it holds a pre-reserved `(class, credit_nonce)` token on the receiver's `sDDF` ingress pool, guaranteeing zero packet drops from buffer exhaustion and deterministic worst-case queueing delay.

### 4.3 WAN Edge, Post-Quantum `CapTP`, `180 B` `dregg-onion` SURBs, and DTN Custody

Across the open Internet, `dwwn`'s Sans-IO `L` protocol library layers cleanly over the same generational ring primitives:

| Transport Layer | Wire Primitive & Security Contract | Memory & Flow-Control Bound |
|---|---|---|
| **L4W-1: Direct & NAT-Traversed Channels** | QUIC / HTTP/3 + hybrid `X25519MLKEM768` / `ML-KEM-1024` mTLS + Tailscale-style Disco/DERP NAT traversal; `1-RTT` `pqtlsn` (`RequestSplit::KeyUpdate` OAuth header redaction & `O(1)`-MPC commit-ciphertext-then-open-$K_{\text{server}}$). | Static per-connection window from caller's `SpaceBank`; `fn` incremental TLS BIO loan handoff (`fn2-tls-transport-handoff`). |
| **L4W-2: Metadata-Resistant Anonymous Plane (`dregg-onion`)** | **`DRGHOR03`:** 1-RTT hybrid `ML-KEM-768 + Decaf448` 3-hop circuits with `76 B` `ChaCha20-Poly1305(SV_i)` segments (**`0 B` per-flow relay RAM**; relays hold only `64 B` rotating epoch keys!), `132 B` `CompactForwardPacket` headers, and **`180 B` 1-MAC / `276 B` 2-MAC triangular-affine `POLYVAL` `AffineSurbEnvelope` blind reply blocks** (`0` per-packet `ML-KEM` ops, `21.6×` smaller than classic `3,892 B` `SURB-AHDR`). **`DRGCONV01` + `DRGCODE1`:** Fixed-size cells (`4 / 40 / 64 / 512 KiB`), middle-relay Fisher–Yates cohort shuffles (`B ∈ {32,64,128}`), and zero-retry $k$-of-$n$ Cauchy RS (`GF(2^8)`) striping across relay-disjoint circuits. **`DRGSTMP2` + `DRGRPAY1`:** `SlabCircuit` PQ ZK bandwidth stamps + independent per-hop `DTIK0001` PayWord chains settling in `108 B` `DVCH0001` vouchers (`max_unpaid_cells` hard cap). | Zero dynamic relay flow tables; `400`-bit exact nullifier ring per stamp window; strictly bounded `max_unpaid_cells` per circuit. |
| **L4W-3: `CapTP`, `Soonvar<T>`, & DTN Store-and-Forward Custody** | Promise-pipelined capability invocations over 7-constraint `Soonvar<T>`s (48 B `SoonPortHeader` + 4-level $\times$ 64-slot `HierarchicalClockWheel` $2\delta$-safe expiry), offline-Alice `CoReceipt`s ($A \setminus B$) settled via `TensorZoda` `JointOpening`, and `fn1` Bundle-Protocol-derived **Store-and-Forward Custody Bundles** (`Delivery` destination-dominated CAS outboxes + `DRGBLE1` `96 B` ZK-DA dead-drops) for intermittently connected mobile, satellite, or air-gapped nodes. | Caller-owned `SoonSlot(idx, gen)`s eliminate unbounded `settledIds` tombstone growth; `O(1)` XOR-MSB wheel bucket eviction. |

---

## 5. Chip, Motherboard, Blade, and Sovereign Rack Integration

`dwwn` does not stop at an OS kernel ABI assuming magical hardware beneath it. By composing `qsag-chip` (`ASS2-0P5 / Dregg-64` and `QSAG-NI v2`), `Obend/Hardware` (`SiliconEquiv`, `Fabulous.Readback`, `DprStutter`, `EpiphanyCompositor`), `spice-smt-bench` (verified analog/PCB/PDN multiphysics), and `Obend/OS` (`DragonStyleAppliance` on `seL4` Microkit), `dwwn` specifies a **complete verifiable sovereign server blade and `(t, N)` rack**.

### 5.1 Die-Level Silicon Architecture: `ASS2-0P5 / Dregg-64` & `QSAG-NI v2`

Every sovereign `dwwn` blade pairs a commodity high-throughput host SoC (ARMv9 with SMMUv3 or RISC-V64 with IOPMP/IOMMU + optional RDNA/Vulkan compute GPU verified via `Rdna2` / `SydTv` cut-point translation validation) with **three discrete silicon trust & verification dies** across distinct open-PDK foundries:

1. **On-Board `(2, 3)` Local Triad of `ASS2-0P5 / Dregg-64` Custody & Monotone Anchor Dies (`GF180MCU` 5.0 V & `IHP SG13G2` 130 nm SiGe):**
   - **Constant-Time `DIT = 1` Datapath (`Ass2DitNoninterference.lean`):** 64-bit crypto-RISC with hardware `Keccak-f[1600]` (`12`/`24` cycles), `Poseidon2-GL` (`120`/`216` cycles), `Fp5` quintic extension arithmetic (`104`-cycle `FP5.MUL`), `GF(2^128)` carryless multiplication (`4` cycles), `GL.MAC` (`4` cycles), and `LUT4` boolean slices, executing with architectural `DIT = 1` (zero secret-dependent instruction timing, zero data caches, branch/address-public firmware discipline).
   - **Two-Ring Hardware `W^X` MPU & Zero-CSP-in-SRAM Latch Vault:**
     - *Ring 0 (`!applet_exec_q`):* Fetches exclusively from immutable `4 KiB` mask `I-ROM` (`0x0000..0x0FFF`, cold-boot `POST KAT`, `WOTS+C` zero-factory-trust loader, and `CTH_SIGN`); `512 B` `D-SRAM` is `R+W, !X`.
     - *Ring 3 (`applet_exec_q`):* Flips lower `256 B` of `D-SRAM` (`<= 64` verified instructions) to `R+X, !W`, upper `256 B` (`RX_MBOX` / `TX_MBOX`) to `R+W, !X`, and hard-faults (`MemFault`) any `I-ROM` or `0xFFFF_0000` `SYS_MMIO` access.
     - *`3,136` Async-Clear `latrnq_1` Secret Latches:* `2,560` core register/sponge bits + `576` Vault bits (`256-bit` `k_root`, `128-bit` `nonce`, `128-bit` `cap_commit`, `64-bit` `VAULT_RECORD`). **Zero critical security parameters ever touch SRAM**, and `ZEROIZE` / tamper / reset wipes all `3,136` latches asynchronously in `1` cycle (`+ 512`-clock full `D-SRAM` scrub, `25.6 µs` at `20 MHz`, holding `VERIFY_OK = 0, FAULT = 1` combinationally even if clocks stop!).
   - **Entropy & Anti-Rollback Honesty:** Entropy draws from the coprime `33/35`-stage CoSO TRNG gated continuously by hardware NIST SP 800-90B `RCT` (`C = 41`), `APT` (`C = 793, W = 1024`), and lock-detector circuits (never claiming min-entropy from auto-routed standard-cell RO-PUFs given `< 6 aF` Pelgrom mismatch), paired with a dedicated per-die SPI FRAM storing dual-slot torn-write-safe `BeltLatch` monotone epochs for `Cut-the-Hash` (`13 + 25n` cycles) and NVMe anti-rollback verification!
2. **`QSAG-NI v2` Autonomous Proof-Verifier ASIC / FPGA (`IHP SG13G2` `92.83 MHz` / `ECP5` `76.6 MHz` / `UltraScale+` `250 MHz`):**
   - Integrates `512 KiB` private 8-bank parallel SRAM (`64 B` beats) and a synchronous `32 KiB` verifier program ROM, synthesized from `AuroraCore`'s `SiliconEquiv` width-generic Wallace/Han–Carlson/Karatsuba/GF(2^128) RTL library (`emitSv` + Yosys/Bitwuzla equivalence gate).
   - Offloads **100% of ingress cryptographic proof verification** (`OP_VERIFY_PROOF_AUTO = 0x50` / paged `OP_PAGE_CONTINUE = 0x51`, checking both `pass == 1` and exact check-count `107`) in `3.60M` core cycles (`~38.8 ms` on 130 nm open-foundry ASIC; `~14.4 ms` at `250 MHz`), with `32,768`-cycle hardware parallel zeroize across all SRAMs and staging queues on PCIe `FLR` or software `zeroize()`.
3. **Bitstream-Verified Board Security & Scanout FPGA (`FABulous` eFPGA / `ECP5`):**
   - Eliminates PnR compiler trust by checking the physical configuration bitstream directly via `AuroraCore`'s `fabulous-readback@1` `Judge` (`Obend.Hardware.Fabulous.Readback`: rank-ordered acyclic `Cert`, `consistent_exists_unique` defeating disconnected routing loops) and clamping tile outputs during `ICAP` partial reconfiguration (`Obend.Hardware.DprStutter`).
   - Runs `EpiphanyCompositor` (`scanlineConsentMuxRtl_cycle_sound`, `cameraScanlineRoiZeroerRtl_trace_noninterference`) inline on local operator KVM/glass and chassis intrusion sensors, plus hardware SPI/PCIe bus firewalling.

### 5.2 Motherboard Layout & Continuous-Defect Multiphysics Signoff (`spice-smt-bench` + `Obend/Device`)

Every `dwwn` carrier board and server blade motherboard treats its `.kicad_pcb` physical layout and power-tree schematic as **emitted/checked engineering artifacts** that must pass four `AuroraCore` continuous-defect `QRat` paving (`paving_unsat_sound`) and Brouwer equilibrium gates over the PCB fab's declared tolerance polytope $\mathcal{D}_{\text{fab}}$:

```
  ┌────────────────────────────────────────────────────────────────────────────────────────┐
  │                       SOVEREIGN BLADE MOTHERBOARD (48V -> POL)                         │
  │                                                                                        │
  │  [48V Backplane] ──▶ [GaN-on-SiC Half-Bridge + PLP Hold-Up Cap Bank] (Bench 07 & 11)   │
  │                       │  Certified dynamic Miller C_gd SOA & MLCC DC-bias droop        │
  │                       ▼                                                                │
  │  ┌──────────────────────────────┐     PCIe Gen5 x16     ┌───────────────────────────┐  │
  │  │ Host SoC (ARMv9 / RV64)      │◀════(Stitched Via════▶│ 4× NVMe ZNS SSD Bays      │  │
  │  │  • seL4 Microkit + LairCore  │      Fence, Bench 12b)│  • TensorZoda strips      │  │
  │  │  • SMMUv3 Stage-2 Radix Arena│                       │  • 2×2 FUA Anchor Banks   │  │
  │  └──────┬───────────────┬───────┘                       └─────────────▲─────────────┘  │
  │         │ PCIe x8 (BAR0/4)                                            │ P2P IOVA       │
  │         ▼               │ Dedicated Octal-SPI (ESD Clamped, Bench 10) │                │
  │  ┌──────────────┐       ▼                               ┌─────────────┴─────────────┐  │
  │  │ QSAG-NI v2   │  ┌─────────────────────────────────┐  │ Dual 100/400 GbE SmartNIC │  │
  │  │ Verifier ASIC│  │ 3× ASS2-0P5 / Dregg-64 Enclaves │  │  • SMMUv3 StreamId-pinned │  │
  │  │ 512 KiB SRAM │  │  • 5.0V Guard-Ringed Domain (05)│  │  • Credit-scheduled RoCE  │  │
  │  └──────────────┘  │  • Per-Die SPI FRAM BeltLatches │  │  • 180B POLYVAL SURB line │  │
  │                    │  • FABulous Readback Supervisor │  └───────────────────────────┘  │
  │                    └─────────────────────────────────┘                                 │
  └────────────────────────────────────────────────────────────────────────────────────────┘
```

1. **High-Speed SerDes & Enclave SPI Signal-Integrity Gate (`Bench 09a, 10, 12b`):**
   - Over the continuous 5D IPC Class-3 fabrication box $(\Delta w_{\text{etch}}, \Delta s_{\text{etch}}, \Delta h_{\text{lam}}, t_{\text{cu}}, \varepsilon_{r,\pm})$, `spice2smt` + `IntervalCheck` verifies single-ended $Z_0 \in [45, 55]\,\Omega$ and differential $Z_{\text{diff}} \in [90, 110]\,\Omega$ (`09a`).
   - **Hard Layout Rule (Banning Split-Plane Return Slots):** No PCIe, Ethernet SerDes, or `ASS2` clock/SPI trace may cross a reference-plane split (`12a` proves $L_{\text{slot}} \in [3.5, 6.0]\text{ nH}$ + FR-4 fiber-weave skew drives $\ge 70\text{ mV}$ ground bounce). Every layer transition requires a **stitched return-via fence** (`12b`, certified strictly within $\pm 25\text{ mV}$ across the weave-skew and via-pitch polytope), and `ASS2` 5.0 V digital I/O pads carry Shockley ESD clamps certified against coupled crosstalk (`10`, victim clamped to $[-0.75\text{ V}, +0.65\text{ V}]$) and glitch injection (`06`, $\le 35\text{ mA}$ Gaussian fault pulse attenuated below $1.10\text{ V}$).
2. **48 V GaN Power Conversion, MLCC Derating, & PLP Hold-Up Gate (`Bench 07, 11`):**
   - Rack 48 V DC bus steps down via `gan_sic` half-bridges certified free of Miller-$C_{gd}(v_{dg})$ parasitic turn-on shoot-through across temperature and $dv/dt$ corners (`07`).
   - Point-of-load PDN decoupling networks are verified *with* nonlinear Class-II MLCC DC-bias capacitance collapse $C(v)$ and worst-case BGA solder-void resistance $R_{\text{void}}$ (`11`) so simultaneous `QSAG-NI` + SIMD/GPU proving transients never droop core rails below timing signoff.
   - Dedicated board-level Power-Loss Protection (PLP) hold-up capacitors store certified energy $E_{\text{hold}} = \frac{1}{2} C_{\text{plp}}(V_{\text{nom}}^2 - V_{\text{cutoff}}^2) \ge P_{\text{drain}} \cdot (t_{\text{nvme\_fua}} + t_{\text{ass2\_zeroize}})$ with early power-good Brownout IRQ wired directly to `seL4` and `ASS2`!
3. **Analog Startup & 5.0 V Latchup Gate (`Bench 04b, 05, 13, 14a`):**
   - Multi-foundry `ASS2` (`GF180MCU` 5.0 V + `IHP SG13G2` 1.2/3.3 V) analog bias and bandgap references must pass Brouwer root-box uniqueness (`04b`, refuting hidden low-current startup Trojans across full PVT + $\Delta E_{g,\text{Ge}}$) and full-box interval `UNSAT` against parasitic `pnp`/`npn` SCR latchup (`05`, 6–14 $\Omega$ well taps, 5–12 $\Omega$ substrate taps, 20 $\Omega$ emitter ballast).

### 5.3 Blade Software Stack: `seL4` Microkit `DragonStyleAppliance`

Each blade boots a static, capability-sealed `seL4` Microkit partition (`Obend.OS.DragonStyleAppliance`) with **five isolated Protection Domains** and zero dynamic capability creation after boot:

| Protection Domain (PD) | Mapped Physical Frames & `.dev` SMMUv3 Rights | `(B, T)` `SchedCtx` & Operational Responsibility |
|---|---|---|
| **`LairCorePD` (`VerifierPD`)** | `Exclusive` `commitPrivateFrames` (`Umem` index, `fn2-pool` workspaces, `OutboxState`, `GrainPowerbox`), `RO` `ingressRingFrames`, `RW` `egressOutboxFrames`. | Runs the single-source `AuroraCore` `L ⇄ K` `main` reactor: copies `72 B` / `48 B` ingress headers into private frames (`copy_into_private_pd_frame_before_verify`), dispatches `SemVm` / `Bushel` turns, manages `Soonvar` `ClockWheel` and `Two-Slot` commit overlays, and gates `IrreversibleOutbox` actuations on `highWaterNullifier` + `QSAG-NI` hardware `VERIFY_OK`. |
| **`NicSddfDriverPD`** | `RW` `nicDescriptorFrames` **only** (`driver_descriptor_only`; **zero** mapping to packet payload RAM!). | Translates `sDDF` `.rx` / `.tx` `Pair N` `UInt16` descriptor indices to hardware NIC / RoCEv2 SQ/CQ doorbells under `NODROP` flow-control credits. |
| **`NvmeZnsSddfDriverPD`** | `RW` `nvmeDescriptorFrames` **only** (`0` mapping to WAL or `TensorZoda` strips!). | Translates `sDDF` `.storage` `Pair N` requests into NVMe ZNS `Zone Append`, `Read`, `FLUSH`, and single-LBA `FUA` superblock SQEs. |
| **`QsagNiBridgePD`** | Uncached `BAR0` doorbell CSRs + `BAR4`/`PCIS` descriptor staging (`0` access to `ASS2` Vault latches). | Streams `258 KB` ingress proofs from `.dev` ingress/NVMe P2P buffers into `QSAG-NI v2` (`0x50 OP_VERIFY_PROOF_AUTO`), checking retirement counter monotonicity and `check_count`. |
| **`Ass2CustodyPd`** | `SPI/Octal` mailbox MMIO to the blade's 3 `ASS2-0P5` dies + `FABulous` supervisor status. | Executes `Cut-the-Hash` (`0x20 CTH_SIGN`) and `BeltLatch` epoch-advance requests **only** when accompanied by an authenticated `IrreversibleOutbox` capability token. |

### 5.4 Rack-Scale `(t, N)` Fault Domains, Disaggregated `TensorZoda` DA, and Grief-Repellent Failover

A `dwwn` sovereign rack groups $N_{\text{blades}}$ (e.g., `16`–`32` blades across `2` independent 48 V DC busbars and `2` redundant `400 GbE` top-of-rack switches) under **strict `(t, N)` generality** (never hardcoding `"2-of-3"` at the rack or WAN protocol layer, and treating the intra-rack Ethernet fabric as **untrusted / hostile wire**):

1. **Two-Tier `(t, N)` Multi-Foundry Custody & `BeltLatch` Anti-Equivocation:**
   - Every blade carries an on-board `(2, 3)` multi-foundry `ASS2` enclave triad (e.g., `GF180MCU` 5 V CMOS + `IHP SG13G2` SiGe BiCMOS + `FABulous`-readback discrete FPGA vat) so no single-foundry mask Trojan or single-die physical fault compromises a blade's local seat.
   - Across the rack (and geo-distributed across independent operator racks), threshold duties—`Cut-the-Hash` custody signing, `DRGWIBE1` Witness-KEM share extraction, `pqtlsn` `O(1)`-MPC notaries, and `GR(2^128, 5)` Dark CoW batch clearing—parameterize over arbitrary $(t, N)$ across disjoint power rails, ToR switches, and operators.
   - Every seat reply is **grief-repellent and self-proving**: hedged $(t + \Delta)$-fanout tolerates `fail-slow` blades without tail-latency stalls; invalid `DRGWIBE1` shares carry `64 B` self-proving `seed_i` fault slashes (`SLASH_ATTRIBUTED_FAULT`); and double-signing at the same `BeltLatch` height produces a 2-header self-proving equivocation certificate without interactive multi-round courts.
2. **Rack-Scale `TensorZoda` Erasure Striping (`Codeword-IS-Storage` Across Blades):**
   - While each blade mirrors its own compact `4 KiB` WAL arena and `OrderedRun` metadata locally on NVMe ZNS with witness frontier anchors (`A-INDEPENDENT-FRONTIER`), cold multi-terabyte `TensorZoda` codeword matrices (`roShoutPage` archives, `CommonsMind` POA memory, `coAkita71` model weights, `DRGBLE1` Cuckoo-BLE buckets) stripe their $m$ encoded rows across $N_{\text{blades}}$ over credit-scheduled RoCEv2!
   - Losing up to $N_{\text{blades}} - k$ entire blades or NVMe drives loses **zero bytes**, requires **zero consensus reconfiguration** to continue serving `JointOpening` / DAS fiber reads from surviving blades, and reconstructs lost strips deterministically onto spare ZNS zones via `zoda_tensor_unique_column`.

---

## 6. Lineage & Retirement Ledger Into `dwwn`

| Ancestor Repository | Exact Mechanisms Absorbed Into `dwwn` (`AuroraCore`) | What Is Retired & Why |
|---|---|---|
| **`fn` (+ `fn1` quarry)** | Five-layer SoA state architecture (`defcolumns` $\to$ `GIDesc` columnar `BitVec w`), total step DSL with derived byte/step/descriptor bounds & zero-absorb refusal routing (`defmachine-arms` $\to$ Mode $L \leftrightarrows K$ $\mathcal{R}_{\text{tiger}}$), 16-class pre-carved generational byte pool (`fn2-pool`), 80-slot principal + protected-service calendar, two-slot chained commit overlays (`RA`, `RB`) with $O(1)$ root swap, 4-class recovery (`Intact / TornTail / Damaged / Unknown`), 28-fault VOPR simulator (`sim/faults.lisp`, submission-snapshot fence & 512 B tear chooser, 6 staged crash cuts, `OWN` & `WORK` monitors), and `fn1` DTN store-and-forward bundle custody. | Raw ACL2 + SBCL + C three-runtime split, `defthm-owed` unproved obligation registries, re-parsing 12,000+ untyped ACL2 `unnormalized-body` S-expressions into `Fn2.ACL2.Val`, `:logic` vs. `:exec` `mbe` gap, and trusted raw-Lisp FFI replacements (`b3-native.lisp`). |
| **`landd`** | Destination-dominated `Delivery` CAS outbox (`PersistedIntent → Unknown → SettledFromDestination`, refusing local `Declined` while `Unknown`), 6-level ancestor-syncing `create_exclusive` (`fsx.rs`), `FULL`-epoch / `NORMAL`-claim `(epoch << 32)` power-loss-monotone fencing tokens (`PodLedger`), open-claims grant-scoped `CustodyEnvelope` with `write_volatile` secret zeroization, `GroupGuard` negative-PID process-group reaping, `O_NOFOLLOW | O_NONBLOCK` bounded frame reads, and `canonical_or_missing` kernel-order symlink check. | Relying on static Python AST import/read heuristics (`ast-sweep` over ambient-authority filesystems, where 1,205/1,216 real cones widened to the whole tree); replaced in `dwwn` by capability-enforced `PrefixUmem` `CapNode` / `FrustumMembrane` cones + `ConeVerdictTransport`. |
| **`leanuweave`** | `SegmentedIConfluent σ I` (`budget_segmented` fiber-preserving escrow seams), content-addressed DAG acyclicity, `ConeVerdictTransport` (`universal_transport_iff` + monotonicity-free $O(\log k)$ `bisect_isolates_culprit`), 8-axis non-scalarized `FiniteRepairMenu`, 4-premise `ObservedCertifiedReport` + `AuthenticatedFrontier` / `AuthenticatedWorldContext`, causally closed vs. durable-arrival journal separation, and fail-closed `RuntimeInit` native object-archive verification. | Unauthenticated public `MoveLog::record` / `Grant::universal(1)` legacy Format-v3 surface and `6.706 MiB/item` Lean CIC macro-elaboration RSS growth (solved by `AuroraCore` AnTT controlled unfolding). |
| **`spice-smt-bench`** | 6-PDK symbolic MNA + nonlinear ODE compiler (`asap7` 7 nm QM FinFET, `gt2n` 2 nm electro-thermal GAA, `ihp_sg13g2` SiGe HBT Kirk push-out, `gan_sic` 48 V symbolically differentiated depletion Miller $C_{gd}(v_{dg})$, `gf180mcu` SCR latchup, `sky130`), continuous-defect 5D IPC Class-3 PCB EM + fiber-weave skew + stitched return-via fence + MLCC DC-bias derating models, `QRat`/`QInterval` scaling-and-squaring `exp` enclosures, cancellation-free SG Bernoulli brackets, `paving_unsat_sound`, and Brouwer `--root-box` analog Trojan witnesses. | Standalone binary64 input constant-folding before rational stamping (`AuroraCore` authors physical specs directly in exact $\mathbb{Q}$ / `TranscendentalField` terms and emits `.sp` / `.smt2` / `.kicad_pcb` DRC checks single-source). |
| **`dragons-net`, `Obend/OS`, & `qsag-chip`** | `main`-owned batched Sans-IO reactor, `cancel_never_releases` + `sendZc_release` + `NODROP` CQ sizing, `FsModel` sticky post-`EIO` `untrust` + keyed offset-bound `Unforged` PoWER journals, `seL4` Microkit `(B, T)` `SchedCtx` + `copy_into_private_pd_frame_before_verify`, `sDDF` `Pair N` descriptor-only drivers, 4-level ARM SMMUv3 Stage-2 radix compiler (`SmmuV3RadixArena`), NVMe `FLUSH` + single-LBA `FUA` superblocks (`DragonStyleAppliance`), `ASS2-0P5 / Dregg-64` (`DIT=1`, Two-Ring `W^X`, `3,136` `latrnq_1` latches), `QSAG-NI v2` autonomous proof ASIC, `fabulous-readback@1`, `DprStutter`, and `EpiphanyCompositor`. | CakeML 5-word `cake_bitmaps` GC startup rituals, Pancake text pretty-print/re-parse bridges, unverified `nextpnr` bitstream trust, and experimental auto-routed standard-cell RO-PUF entropy claims. |
