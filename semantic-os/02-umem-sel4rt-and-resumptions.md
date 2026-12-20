# 02 — Guarded Spatial Memory (`Umem`), `seL4-RT` Budgets, and Delimited Resumptions

**Position in stack:** Local `Lair` capability kernel, authenticated spatial heap, real-time resource accounting, and async control-flow layer (`L4b`). Incorporates every revision from our Dec 14 `Umem` + `seL4-RT` adversarial critique.  
**Connects to:** [Foundations 02: SkewRig & Leases](../foundations/02-skewrig-fip-and-memory.md) · [01 — PanZk & SemVm](01-panzk-semvm-and-zklean.md) · [03 — Soonvars & Portals](03-open-world-soonvars-and-portals.md) · [04 — Adjoint GUI & Grove](04-adjoint-gui-and-grove-media.md)

---

## 1. Revising `PrefixUmem`: Fixed-Guard 16-Ary `CapNode`s vs. `DataLeaf`s

Auditing `PanZk/Bushel/{PrefixUmem, UmemPcm, IdealVatWorld}.lean` and `catena_umem.rs` exposed five flaws in v1 `Umem`: (i) uncompressed 1-bit binary branches costing 64–256 sponge hashes per sparse key, (ii) `rwTwistPage` sub-page false sharing and $O(|\text{page}|)$ re-commitment on `Veiled` ROM steps, (iii) raw integer `ValLeaf`s unable to hold unforgeable capabilities (forcing sidecar `cells/exports/soons` lists in `Lair`), (iv) `Sensory` mounts breaking whenever a target mutated an unrelated sibling prefix, and (v) dynamic Patricia tries breaking pointwise `pcmOp`.

`dwwn` unifies the entire `Lair` state into **one canonical `UmemTree`** `(root_cap_node, bank_table, sched_table, belt_latch)`:

1. **Guarded Logical 16-Ary `CapNode`s With Intra-Node 4-Level Binary Merkle Spines:**
   - Mirroring KeyKOS/Coyotos 16-slot GPTs (with capability-borne guards, fixed per container at `Retype` time so `Aurora.Core.Umem.viewOp` composes **100% slot-wise** across `Fin 16`!), sparse 64-/256-bit namespaces resolve in 1–3 logical hops. To avoid 16-ary Merkle sibling bloat (720 B / 6 `TurboSHAKE` permutations per hop), each 16-slot `CapNode` commits internally via a **4-level binary Merkle spine** (`2 × 48 B = 96 B` per 136 B-rate `TurboSHAKE256` permutation: **`4 × 48 B = 192 B` opening in 4 permutations** instead of 15 siblings = 720 B!).
   - Digest widths unify on `48 B = 6 × u64` (`Digest48`) across `Umem` and the binary proof spine (`32 B` for EVM parity; legacy `50 B` retired on migrated trees).
2. **Strict `CapNode` vs. `DataLeaf` Partition (KeyKOS Node/Page Law):**
   - **`CapNode` (`guard`, `bank_id`, `16 × CapSlot`):** Mutable *exclusively* by kernel capability syscalls—impossible to forge via word writes! Each `CapSlot` carries `(bank_id, sched_mode, interface_vk, membrane, target)`, including `MountStub(child_bank_id, subroot)` for $O(1)$ unmount.
   - **`DataLeaf` (Zero Authority, Five Backing Modes):**
     - `anchoredCells`: small salted `48 B` leaves for actor headers/fields (individually frameable, zero page write-amplification);
     - `rwTwistPage(2^k)`: dense mutable scratch/tensor RAM (`0` hashes/op in-turn via `Twist`, explicitly typed **non-subpage-frameable**!);
     - `roShoutPage(2^k)` (`!` persistent KeyKOS `Sensory`, **`Codeword-IS-Storage` Stage-0 Pre-Butterfly Protocol Redesign**, [Archaeology 07 §3](../archaeology/07-qsag-silicon-and-gigabrain-proof-wiring.md), [Archaeology 16 §3.1](../archaeology/16-claude-review-reconciliation-and-blender-architecture.md)): stored in RAM / NVMe ZNS as LCH Novel-Basis `GF(2^64)` row-codeword columns over unified `Digest48`, with `PrefixBinPcs` Stage 0 redesigned to commit the **pre-butterfly row-codeword column** (and the receiver applying the $2^{f_0}$ coset fiber butterfly on opened leaves) so **`rt_Umem(X~) = rt_Zoda_Y(X~) = rt_BinPcs_0(X~)` holds as a proved leaf-equality theorem**!
       - *Public `Sensory` (`Pub`):* `0` FFTs and `0` Stage-0 Merkle hashes at prove time; enters `JointOpening` directly via staggered BaseFold.
       - *Private `Veiled` `Sensory` (`Hid`, defeating multi-turn $Q_\Sigma$ rank-nullity & $T > 16$ Stage-1 pencil exhaustion!):* Because Stage-1's $2^m$-coefficient polynomial is revealed before narrow staggered tables enter, owner-scoped private turns mask via **full-width $16 \times 2^m$-word per-turn uniform row overlays** (`128 KiB` at $m = 10$, XORed onto locally cached $Y_{\text{data}} = \mathrm{LCH}(D)$ by $\mathbb{F}_2$-linearity of LCH—**`0` data-row FFTs ever**!) while gating `CapSlot.opened_queries + q ≤ 2^s - 5`, or via Tier-2 in-circuit `KeccakInPlace` Merkle verification (`Q_Σ ≡ 0` externally across $T = \infty$ turns!).
     - `confluentJoin(L)`: join-semilattice CRDT accumulators (`@confluent`, `0` spine touches);
     - `fheRegion(K, ν)` / `veiledRegion`: tropical-noise-graded confidential buffers.

---

## 2. `UmemPcm` Separation Logic & Merkle-Reanchored Frame Rule

`PanZk.Bushel.UmemPcm` proved a fundamental cryptographic-separation-logic subtlety: because `blindSibling(h)` pins the concrete digest $h$, a naive unmodified-frame update forces `root' == root` (refuting every state mutation!).

`dwwn` embeds `UmemPcm`'s exact two-level resolution into `AuroraCore`'s $M_0 / G$ spatial logic:
- **Hash-Erased Spatial View (`UmemView`, `eraseBlinds`):** Erasing `blindSibling(h)` to `.hole` gives a standard Iris Partial Commutative Monoid where `roShoutPage` is duplicable (`op x x = some x`, fixed point of the persistent core comonad `pcmCore` $= \oc$) and exclusive leaves satisfy strict unmodified-frame FPUs.
- **Concrete Merkle-Reanchored FPU (`ReanchoredFPU`):** Witnessing $(S_1 \ast F) \to (S_1' \ast F_{\text{reanchored}})$ across prefix-disjoint subtrees $p_1 \perp p_F$ requires **zero preimage bytes of $F$** (just the 15 sibling `48 B` digests along $p_1$'s guarded path) and preserves all `SpatialOnly` invariants (`spatial_upgrade_preserves_floor_exit_value` when paired with `PreservesFloorReserve` on `S_floor * S_ext`).
- **Algebraic Authority Autonomy (`TokenAutonomy`):** Because idempotent capabilities (`a · a = a`) cannot embed into cancellative token monoids (`no_substitution_of_idempotent`), `SaysAt` grants compose across `*` only under checked disjoint/adjacent slice intervals (`SlicesAdjacent`, preventing overlapping-slice double-spend!).

---

## 3. `seL4-RT` (MCS) Resource Accounting: `SpaceBank` CDT & Sporadic `SchedCtx`

Inspired by seL4 MCS (`SchedulingContext`s + first-class `Reply` objects) and KeyKOS `SpaceBank`s, `dwwn` replaces ad-hoc metered-tick counters and unbounded tombstone lists with three orthogonal primitives:

1. **Hierarchical `SpaceBank` Capability Derivation Tree (CDT):**
   - Every `Cell`, `CapNode`, `DataLeaf`, `SoonSlot`, and `ReactiveTrigger` is backed by a `BankId` with hard byte/slot quotas. `Revoke(bank_id)` flips one entry in `BankTable` to reclaim or freeze an entire subagent/tenant subtree in $O(1)$.
2. **First-Class `SchedCtx(budget B, period T, max_refills)` Sporadic Server Refills:**
   - Replaces depleting lump-sum gas allowances with sliding-window `(B, T)` compute/proving rate budgets (preventing spam bursts while replenishing steady autonomy!).
   - **Static `WCET` + Utilization Admission & Jackson EDF Packet Dispatch (`Activity.Core` & `Dispatch.earliest_exact`):** Preemptive `(B, T)` servers admit under utilization bounds ($\sum B_i / T_i \le 1$), while serial recovery packet queues schedule via `Dispatch.earliest_exact` (Jackson's EDF) and parallelize across prefix-disjoint turns via `Coordination.canSwap`.
   - **Caller-to-Passive-Server `SchedCtx` Donation (Strict seL4 MCS Discipline):** Passive shared server `Cell`s run strictly on the *caller's* donated `SchedCtx` slice (never introducing cyclic priority/budget-inheritance chains!).
3. **Caller-Owned Generational `SoonSlot(slot_idx, gen)` (`seL4` `Reply` Objects):**
   - Callers pre-allocate `k` reusable `SoonSlot`s from their own `SpaceBank`. Resolution checks `(slot_idx, expected_gen)` and increments `gen`—bounding in-flight async calls structurally and **deleting unbounded `settledIds` / `consumedDischarges` tombstone lists**!

---

## 4. `pcmCore`-Graded Delimited Resumptions & Bank-Confined Holds

Throwing away `TurnYield.scratch` on `.await` forced manual heap state machines and Mark Miller's **plan-interference** (async reentrancy) hazard, while unrestricted `call/cc` double-spends linear assets across $O(1)$ `Umem` forks.

In `AuroraCore`'s `L ⇄ K` modes, algebraic effect handlers (`perform Call(cap, arg)` delimited at the turn boundary) capture compact `64–256 B` live-SSA **`Resumption` frames** `(region_id, live_words)` stored in the caller's `SoonSlot`, automatically graded by `UmemPcm.pcmCore`:

1. **Multi-Shot `!Resumption` (Mode $K$ with $\mathsf{C}_R$, when frame $\in \mathsf{pcmCore}$):**
   - Frame touches **only** `!roShoutPage` `Sensory` data and pure values (`0` linear caps/notes). Safe to invoke repeatedly for standing multi-fire `ReactiveTrigger`s and safe to clone across $O(1)$ `Umem` multiverse forks or speculative AI tree-of-thought branches!
2. **One-Shot Linear `Resumption` (Mode $L$ `lin`/`uniq`, when frame holds exclusive state or caps):**
   - **Bank-Confined `P_held` Law (Blocking Async Lock Griefing!):** Across an async yield, `Umem` splits into `P_released * P_held`. `P_released` (including **all** shared `Bank_Floor` prefixes of passive public `Cell`s!) must satisfy the quiescent invariant `Inv` at yield so the `Cell` stays 100% live for other callers. `P_held` may lock **only** prefixes backed by *the caller's own donated `SpaceBank`* (their private session/escrow slice), isolated from concurrent turns!
   - **Guaranteed Exact-Once Elimination:** Tied to a mandatory `ClockWheel` `expiryEra` and pre-reserved `continuation_budget` so every linear `Resumption` is consumed **exactly once** via `resume(reply) ⊕ abort(BrokenReason)`, and automatically stripped to `Broken(Forked)` on cloned timeline branches!
