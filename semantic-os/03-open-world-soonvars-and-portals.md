# 03 — Open-World Protocols, `Soonvar<T>`, Anchorcalls, and Crash Durability

**Position in stack:** Distributed open-world interaction, asynchronous pipeline constraints, host-blockchain syscall boundary, and crash-atomic persistence (`L4c`).  
**Connects to:** [Foundations 01: Core Modes](../foundations/01-polarized-adjoint-core.md) · [Proof Machine 02: JointOpening](../proof-machine/02-oracle-algebra-and-hiding.md) · [02 — Umem & Resumptions](02-umem-sel4rt-and-resumptions.md) · [Protocols 01: Authmesh & DreggFi](../protocols-and-roadmap/01-authmesh-dreggfi-and-onion.md)

---

## 1. `BranchRights`, Open-World CALM, and Subtractive `CoReceipt`s

Distributed systems over mutually distrusting hosts fail when local snapshot branching collides with external counterparty rights:

1. **Blocking Free Option Extraction (`BranchRights.lean` via $M_0$ vs $L$ Structural Rules):**
   - If a host can freely fork its local world snapshot ($\uparrow^{M_0}_K$, admitting contraction $\mathsf{C}_L$) while an external counterparty grant only burns its linear token at final commit rather than before preview, an adaptive caller extracts free contextual option value $1 - 1/\chi_f(G)$ ($2/3 > 1/2$ on the Specker triangle $C_3$!).
   - In `dwwn`, counterparty query/preview capabilities inhabit non-contractible mode $L$: previewing two incompatible branches requires holding an explicit priced menu additive conjunction $A \mathbin{\&} B$ or burning a per-preview ticket!
2. **Open-World CALM Placement (`Modality`):**
   - Operations proved `@confluent` (pairwise join-semilattice commutativity in `AuroraCore`) require **zero global ordering or anchor touches**, lowering to read/inclusion lookups. Operations with exclusive negative preconditions ("nullifier unspent", timeout vs claim under `R1Delivery.ambiguous_loss`) require a closed-world boundary (`BeltLatch` peer channel or Anchor `NullifierClass`).
3. **Offline-Alice `CoReceipt`s as Polarized Half-Cuts ($A \setminus B$) + `TensorZoda` `JointOpening`:**
   - In `PanZk.Bushel.CoReceipt`, Party A publishes a `PendingForm` (`legA`, salted `portCommit`, and 1st-Futamura specialized `vkResidual` independent of hidden state `x_A`), and goes **permanently offline**.
   - How does Party B later settle `s_0 → s_2` in **one single succinct opening** when final Fiat–Shamir query indices depend on B's future witness `w_B`?
     1. Party A posts her `ZKU1` coset-masked (`pcs_uniform`) RS codeword strips to **`TensorZoda` DA** (information-theoretically independent of `w_A` against any bounded query set!) and sends B `< 1 KB` `(root_A, blinded_port_share, vkResidual)`.
     2. Party B runs `legB` (`delta_B = -delta_A`, or multi-party coend $\int^B \mathrm{Offer}(A \multimap B) \otimes \mathrm{Offer}(B \multimap C)$), folds A's phase-0 claim with B's phase-1 table via **`JointOpening`**, draws final FS query indices, and pulls A's masked fiber symbols straight from public DA—settling in 1 proof with Alice offline and `0` witness bits leaked!

---

## 2. `Soonvar<T>` and Standing Multi-Fire Reactivity

Replacing ad-hoc `ZkPromise` and `PendingHole` twins, a **`Soonvar<T>`** is a first-class unresolved dataflow variable backed by a generational `SoonSlot(idx, gen)` whose 48-byte `SoonPortHeader` cryptographically pins up to **seven constraint families** *before* `T` exists:

1. **Value Refinement (`{ x : T // P(x) }`):** Pinning a `SemBook` predicate or `ZkAurora` theorem (e.g. Zoe offer-safety `fill.usdc >= 740e6`).
2. **Provenance & Anonymous Authority:** Pinning `FromBook(vk)` (`pqtlsn` transcript, `coAkita71` inference) or ZK `ByCapHolder(authmesh_policy)`.
3. **Dual Relativistic + Mortal Clocks:** Partial-order causal cone `causal_after(dag_id)` ($0$ chain) **plus** $2\delta$-skew-safe (`Deadline.commit_wait_needs_full_2delta`) wall-clock/era window `[open_era, expiry_era]` in a **4-level $\times$ 64-slot Varghese `HierarchicalClockWheel`** ($O(1)$ XOR-MSB routing, $O(1)$ `0`-byte bucket eviction, deterministic transitive `BrokenReason` refund cascades!).
4. **Stapled Linear Value:** Attaching a `DRGPOOL5` bounty (first valid resolver sweeps it!) or slashable solver griefing bond directly to the wire.
5. **Epistemic Confidentiality & Target/Arg Pipelining:** Payload sealed under `< 4 KB` zero-PKG `DRGRABE1` while pipelining calls *on* `Soonvar<Cap<V>>` and *with* `Soonvar<A>` blindly across Vats.
6. **Relational Cross-`Soonvar` Coupling:** Zero-sum Dark CoW rings ($\sum \Delta_i = 0$), cross-chain `Ring71` PTLC iff-locks (`s_sol ⟺ s_eth`), and 1-of-$K$ hedged races.
7. **Monotonic `LVar` Partial Narrowing (Saraswat CCP / Kuper `LVars` in ZK):** When `T` is a lattice (`[lo, hi]` price interval, streaming token prefix, growing `Umem` subtree), `@confluent` updates narrow bounds mid-flight (`[0,1000] → [742,748]`), waking downstream `ReactiveTrigger`s whose guard needed `>= 740` **early** and short-circuiting `∅` conflicts in 1 ms!

**Standing Multi-Fire Reactivity:** Append-only `EventStream`s pair with standing `ReactiveTrigger(stream_id, cursor_seq, SlidingReactionBitmap512, filter_vk, !Resumption)` and $O(\Delta \cdot \text{depth})$ `PrefixUmem::diff_since(old_root, new_root, FrustumMembrane)`—firing repeatedly as streams grow while blinding unauthorized sibling subtrees.

---

## 3. Host-Chain Membrane: Four `Anchorcalls` & Two `Powercalls` (`Mode A` vs `Mode B`)

Host blockchains (Ethereum/Base via `Jaune`, Solana via `trjitt` `SBPFv3`) never recompile when userland invents new `Bushel` classes, `DRGWIBE1` onboarding, or zkML markets. They expose one policy-free microkernel ABI:

### 3.1 Downcalls (`DreggOS → Chain`: Four `Anchorcalls`)
1. `SYS_READ_ROOTS(scope, window, roots)`: Pins recent `(tct_root, eternal_gap_root, mortal_wheel_root, meta_root)`, fast-forwarding concurrent witnesses across the `192 KiB` `StatelessGapAccumulator` `4,096`-delta ring (`0` gap-split contention!).
2. `SYS_BURN_NULLIFIERS(nfs[])`: Domain-separated `NullifierClass::{Eternal, Mortal(aligned_era)}` preventing eternal $\leftrightarrow$ mortal cross-bucket double-spends.
3. `SYS_EMIT_COMMITS(cms[], da_root)`: Appends 48B leaves to `MmrPeaks` and binds `TensorZoda` / calldata payloads.
4. `SYS_HOST_IO(deltas[], flash_sandwich?, public_signal_digest)`: Moves native SPL/ERC-20/ETH/SOL under per-domain pessimistic escrow caps (`domain_escrow[dom, asset] >= 0`), executes atomic 2-step **DEX Flash Sandwiches** (`FlashBorrow → Uniswap/Jupiter CPI → FlashSettle(out >= floor)`), and pins PTLC adaptor signals.

**Two Clean Verification Modes (Never Conflated!):**
- **Mode A (`VK_LAIR_TURN`, Per-Tx Host-Owned Trees):** Host contract updates `nullifiers[nf] = 1` and `tct_root` on-chain; proof certifies input membership in `SLOAD(tct_root)`, `Bushel` `SemBook` + conservation, and output commitments.
- **Mode B (`VK_SPINE_ROTATE`, $O(1)$ 4-Slot Batched Spine Rotation):** Contract `SLOAD`s `(era, R_tct, R_gap, R_wheel)` and `SSTORE`s `(era', R_tct', R_gap', R_wheel')` iff the single-source compiled receiver (`WhirKeccakVerifier` / `BinPcsC`) verifies the **chained `prev → post` `RotateStmt`** (clock-wheel eviction + gap splits + TCT/outbox append + full in-circuit `CycleSound` turn discharge!).

### 3.2 Upcalls (`Chain → DreggOS`: Two `IDreggPortal` `Powercalls`)
1. **Synchronous `portal.consumePort(book_or_class_vk, public_ctx_hash)` (`~3k gas` / `~2k CU`):** Lets any 20-line Solidity/Solana contract gate execution on a `.zolean`/`ZkAurora` theorem, `pqtlsn` GitHub/fiat fact, `ProofOfInnocence`, or `IssuerHook` in the same tx.
2. **Asynchronous `portal.sendAsync(..., minReturnFloor, expiryEra, callbackSelector) -> SoonSlot`:** Turns any host smart contract into an offer-safe `CapTP` peer—escrowing assets, waking off-chain `Lair`s / confidential AI seats via `EventStream`, delivering the `DagPcd`-verified callback, or **unconditionally refunding** on `ClockWheel` expiry!

---

## 4. `DragonsNet` Transport & PoWER Crash-Atomic Durability

Every `Lair` and edge node inherits `dragons-net`'s battle-tested systems architecture—without CakeML's `cake_bitmaps` / text-reparse tax:
- **Verified Sans-IO Reactor Owns `main`:** The compiled `L` server loop owns all generation-counted connection, job, file-place, and `io_uring`/`sDDF` buffer-lease tokens ([Foundations 02 §6](../foundations/02-skewrig-fip-and-memory.md)), speaking HTTP/1.1–3, QUIC, hybrid X-Wing mTLS, Tailscale-style DERP/Disco NAT traversal, and `CapTP` within a static post-boot memory ceiling.
- **PoWER / LazyFS Crash-Atomic Storage (`FsModel` + `BeltLatch`):** Every `Umem` commit, `BeltLatch` anti-equivocation counter (backed by hardware `Tpm2NvMonotoneAnchor` / disjoint-mount + `VmGenId`), and `SoonSlot` journal writes SipHash/TurboSHAKE-framed records distinguishing torn power-loss tails from mid-log corruption, proved `store_safe` across crashes and `EIO` faults at *every* intermediate syscall.
