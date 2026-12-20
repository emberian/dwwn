# 02 — The Five-Primitive Semantic OS: `CapNode` `Umem`, `SpaceBank` CDT, `seL4-RT` `SchedCtx`, `SoonSlot` Resumptions, and `RatchetGate`

**Position in stack:** Normative Five-Primitive Semantic OS kernel (`Aurora/OS/Kernel.lean`), 16-ary bunched spatial memory (`Aurora/Core/BunchedUmem.lean`), sporadic real-time scheduling, and `pcmCore`-graded delimited continuations (`L4b`).  
**Connects to:** [Normative Architecture](../ARCHITECTURE.md) · [WORKDAG](../WORKDAG.toml) · [Foundations 02: SkewRig & Leases](../foundations/02-skewrig-fip-and-memory.md) · [Machines 03: TigerStyle & ZNS](../machines-and-silicon/03-tigerstyle-storage-transports-and-rack.md) · [Machines 04: `aul4` Microkernel](../machines-and-silicon/04-aul4-cross-arch-microkernel.md) · [01 — `ZkAurora` & `RatchetGate`](01-panzk-semvm-and-zklean.md) · [03 — `Soonvar`s, `PendingCut` & Portals](03-open-world-soonvars-and-portals.md) · [04 — Decentralized Multiplayer Workspace & `Grove`](04-adjoint-gui-and-grove-media.md)

---

## 0. Architectural Consolidation: Five Orthogonal Kernel Primitives (`Aurora/OS/Kernel.lean`)

Earlier `Lair` / `Bushel` prototypes scattered authority, spatial framing, gas metering, async promises, and contract upgrades across overlapping sidecar tables (`cells`, `exports`, `soons`, `settledIds`, ad-hoc tick counters). `Aurora/OS/Kernel.lean` (`#verify_executable`) consolidates the entire Semantic OS state into **one canonical `UmemTree`** `(rootCapNode, bankTable, schedTable, soonTable, beltLatch)` governed by **five orthogonal primitives**:

1. **16-Ary Fixed-Guard `CapNode` vs. Zero-Authority `DataLeaf` Suffix-Routing Walk (`resolveCap`)**;
2. **`SpaceBank` Capability Derivation Tree (`BankTable`, `MountStub`, $O(1)$ `revokeBank`)**;
3. **Sporadic `seL4-RT` `(budgetB, periodT, maxRefills)` `SchedCtx` + Upstream Band Boost**;
4. **Caller-Owned Generational `SoonSlot(slotIdx, gen)` & Bank-Confined `pcmCore`-Graded Delimited `Resumption`s (+ `migrateResumption` & `PendingCut`)**;
5. **`BeltLatch` 2-Header Self-Proving Equivocation Guard & Unspoofable `evalSem`-Bound `RatchetGate`**.

---

## 1. Primitive 1: 16-Ary Fixed-Guard `CapNode` vs. Zero-Authority `DataLeaf` (`resolveCap`)

1. **Suffix-Routing `resolveCap` in Bounded Hops (`maxHops`):**
   - Mirroring KeyKOS/Coyotos 16-slot guarded nodes (fixed per container at `Retype` time so `Aurora/Core/BunchedUmem.lean`'s single-pass `traverseFin` `viewOp` and 3-index `SplitView` compose **100% slot-wise** across `Fin 16` in $O(|S|)$ support steps), `resolveCap` walks 64-/256-bit capability paths in bounded `maxHops` across four terminal/routing targets:
     $$\mathsf{CapTarget} \;::=\; \mathsf{CellEndpoint} \;\mid\; \mathsf{RemoteMount} \;\mid\; \mathsf{SoonMount} \;\mid\; \mathsf{MountStub}(\mathit{childBankId}, \mathit{subroot})$$
   - At every hop and terminal dispatch, `resolveCap` enforces `interfaceVk` schema matching, real-time budget sufficiency **`wcet ≤ donatedSc.headRefill`** (`wcet = costDynamicWcet term`), and `membrane` (`roSensory` / transitive attenuation).
   - **4-Level Binary Intra-Node Merkle Spine:** Each 16-slot `CapNode` commits internally via a 4-level binary Merkle tree over `48 B` (`6 × UInt64`, `Digest48`) digests (`32 B` on EVM parity paths), proving a slot opening in **`4 × 48 B = 192 B` across 4 `TurboSHAKE256` permutations** instead of 15 siblings (`720 B`).
2. **Strict `CapNode` vs. `DataLeaf` Authority Partition & `ReanchoredFPU`:**
   - **`CapNode` (`guard`, `bankId`, `16 × CapSlot`):** Mutable *exclusively* by kernel capability syscalls (and scoped to `PERM_STORE_CAP = 1` descriptor frames on capability silicon; [Machines 05 §2.1](../machines-and-silicon/05-capability-tcu-and-systolic-codesign.md))—unforgeable by raw memory writes.
   - **`DataLeaf` (`0` Authority, Five Backing Modes):**
     - `anchoredCells`: salted `48 B` actor-field leaves (individually frameable, zero page write-amplification);
     - `rwTwistPage(2^k)`: dense mutable scratch/tensor RAM (`0` in-turn hashes via vectorized Port `Twist` + `Hotwire`, explicitly typed non-subpage-frameable);
     - `roSensory` (`roShoutPage(2^k)`, fixed point of `pcmCore`, `hasExcl = false`): **Stage-0 Pre-Butterfly `Codeword-IS-Storage`**—stored in RAM/ZNS as pre-butterfly LCH / Reed-Solomon `GF(2^64)` row-codeword columns so **`rt_Umem = rt_Zoda_Y = rt_BinPcs_0`** holds by Stage-0 leaf equality (receiver applying the $2^{f_0}$ coset butterfly on opened leaves; `0` prove-time FFTs on public `Sensory`, and $\mathbb{F}_2$-linear $16 \times 2^m$ per-turn uniform row overlays with `0` data-row FFTs on private `Veiled` turns);
     - `confluentJoin(L)`: join-semilattice CRDT accumulators (`@confluent`, `0` spine contention);
     - `fheRegion(K, ν)` / `veiledRegion`: noise-graded confidential tensor buffers.
   - **Two-Level Spatial Framing (`BunchedUmem` + `ReanchoredFPU`):** Erasing `blindSibling(h)` to `.hole` yields a clean partial commutative monoid (`SplitView`), while concrete Merkle updates re-anchor untouched sibling digests (`ReanchoredFPU`) using **zero preimage bytes** of framed subtrees.

---

## 2. Primitive 2: `SpaceBank` CDT With `MountStub` & $O(1)$ `revokeBank`

- **Hierarchical Quota Accounting:** Every `CapNode`, `DataLeaf`, `SoonSlot`, and `ReactiveTrigger` is backed by a `BankId` in `BankTable` enforcing hard byte and descriptor watermarks.
- **`MountStub(childBankId, subroot)` Indirection & $O(1)$ Multi-Bank `revokeBank`:**
  - Cross-bank capability grants never splice mutable child nodes directly into a host bank's spine; instead, they install a local `MountStub(childBankId, subroot)` slot.
  - Invoking **`revokeBank(childBankId)`** flips **1** `BankTable` lifecycle entry in **$O(1)$ time with `0` host quota charge**, instantaneously invalidating every `MountStub` transitively targeting `childBankId` (mirrored in silicon by 1 bit flip in `EPVT[alloc_color]`), while content-addressed immutable `roSensory` snapshots remain immune (`roSensory_immune_to_revokeBank`).

---

## 3. Primitive 3: Sporadic `seL4-RT` `SchedCtx` + Upstream Band Boost

- **First-Class `SchedCtx(budgetB, periodT, maxRefills)` Sporadic Servers:**
  - Replaces depleting lump-sum gas counters with sliding-window `(budgetB, periodT)` compute and proving rate envelopes ($\sum B_i / T_i \le 1$, Jackson EDF packet dispatch, and prefix-disjoint turn parallelism).
- **Caller-to-Passive-Server Donation + Upstream Band Boost Across `SoonSlot` Edges:**
  - Synchronous calls to passive shared `CellEndpoint`s donate the caller's `SchedCtx` (`wcet ≤ donatedSc.headRefill`), preventing priority-inversion cycles on passive servers.
  - When a high-band caller awaits an asynchronous `SoonSlot` parked on an upstream worker or pipeline turn, `Aurora/OS/Kernel.lean` propagates a deterministic **upstream scheduling band boost** across the `SoonSlot` dependency edge until resolution or `ClockWheel` expiry—preventing low-band head-of-line starvation without unbounded inheritance chains.

---

## 4. Primitive 4: Generational `SoonSlot(slotIdx, gen)`, `pcmCore`-Graded `Resumption`s, & `migrateResumption`

Discarding stack/register state on `.await` forces manual state-machine fragmentation and Mark Miller's **plan-interference** reentrancy bugs, while unrestricted multi-shot `call/cc` double-spends linear assets across world forks. Aurora resolves both at the type and kernel level:

1. **Caller-Owned Generational `SoonSlot(slotIdx, gen)` With Mandatory `continuationBudget`:**
   - Callers pre-allocate bounded `SoonSlot` arrays from their own `SpaceBank` and pre-reserve `continuationBudget` at suspension time (`parkCut`). Resolution checks `(slotIdx, expectedGen)` and bumps `gen + 1`—bounding in-flight continuations structurally and **eliminating unbounded `settledIds` tombstone sets**.
2. **State Split `P_released * P_held` & `pcmCore` Multiplicity Grading:**
   - Capturing a delimited continuation (`64–256 B` live-SSA frame) splits touched spatial state into **shared `P_released`**—which must immediately restore the passive actor's quiescent invariant `Inv` so shared `Cell`s remain 100% live for concurrent callers—and **bank-confined `P_held`** (permitted *only* on prefixes backed by the caller's own donated `SpaceBank`, blocking async lock griefing!):
     - **`hasExcl P_held = false` (`P_held ∈ pcmCore`) $\implies$ Multi-Shot `!Resumption` (Mode `K`):** Frame holds only persistent `roSensory` views and duplicable data (`0` exclusive cells or linear tokens). Safe to invoke repeatedly for standing `ReactiveTrigger`s and branching solver/tree-of-thought search.
     - **`hasExcl P_held = true` $\implies$ `FIPGrade.linExact` 1-Shot `Resumption` (Mode `L`):** Neither droppable nor duplicable (`linExact_neither_droppable_nor_duplicable`), eliminated **exactly once** via **`resumeSlot ⊕ abortClockWheel`** before `expiryEra` (and stripped to `Broken(Forked)` on cloned preview branches).
3. **Linear Continuation Migration Lens (`migrateResumption : Resp_old ⊸ Resp_new`) & `PendingCut`:**
   - Live `RatchetGate` upgrades apply a verified linear migration lens **`migrateResumption : Resp_old ⊸ Resp_new`** across parked `SoonSlot` frames, preserving exact-once `P_held` conservation across schema/code evolution.
   - Across distributed counterparties, `SoonSlot` backs `Aurora.Core.Syntax.Term`'s asynchronous subtractive half-cut **`PendingCut` ($A^+ \setminus_\alpha B^-(\hat{\alpha})$)** via `coCut`, `parkCut`, and `fillCut` ([03 — `Soonvar`s & `PendingCut`](03-open-world-soonvars-and-portals.md)).

---

## 5. Primitive 5: `BeltLatch` & Unspoofable `evalSem`-Bound `RatchetGate`

Completing the 5-primitive kernel (`Aurora/OS/Kernel.lean`, detailed in [01 — `ZkAurora` & `RatchetGate` §3](01-panzk-semvm-and-zklean.md)):
- **`BeltLatch` (`(lairId, seq, head)` + Signed `DeltaVec`):** Enforces linear asset conservation across turns and provides 2-header self-proving equivocation detection proved never to slash honest nodes (`detectEquivocation_never_slashes_honest`).
- **Unspoofable `RatchetGate`:** Defines `UpgradeBundle` semantics directly as `evalSem bundle.term` and cost directly on `bundle.term` (`spoofed_measure_impossible`), gating every code transition on `BidirectionalRatchetCert` (`bidirectional_ratchet_sandwiches_traces`), `FloorLiveCert` (`ratchet_trace_preserves_floor_and_exit`), and `migrateResumption`.
