# 03 — Open-World Protocols, `Soonvar<T>`, Anchorcalls, and Crash Durability

**Position in stack:** Distributed open-world interaction, asynchronous pipeline constraints, host-blockchain syscall boundary, and crash-atomic persistence (`L4c`).  
**Connects to:** [Foundations 01: Core Modes](../foundations/01-polarized-adjoint-core.md) · [Proof Machine 02: JointOpening](../proof-machine/02-oracle-algebra-and-hiding.md) · [02 — Umem & Resumptions](02-umem-sel4rt-and-resumptions.md) · [Protocols 01: Authmesh & DreggFi](../protocols-and-roadmap/01-authmesh-dreggfi-and-onion.md)

---

## 1. `BranchRights`, Open-World CALM, and Subtractive `CoReceipt`s

Distributed systems over mutually distrusting hosts fail when local snapshot branching collides with external counterparty rights:

1. **Blocking Free Option Extraction (`BranchRights.lean` via $M_0$ vs $L$ Structural Rules):**
   - If a host can freely fork its local world snapshot ($\uparrow^{M_0}_K$, admitting contraction $\mathsf{C}_L$) while an external counterparty grant only burns its linear token at final commit rather than before preview, an adaptive caller extracts free contextual option value $1 - 1/\chi_f(G)$ ($2/3 > 1/2$ on the Specker triangle $C_3$!).
   - In `dwwn`, counterparty query/preview capabilities inhabit non-contractible mode $L$: previewing two incompatible branches requires holding an explicit priced menu additive conjunction $A \mathbin{\&} B$ or burning a per-preview ticket!
2. **Open-World CALM, Biorthogonal Correlation, & `SegmentedIConfluent` Placement (`Modality`):**
   - By `Dregg2`'s Correlation Classification (`rect_mix_in_biorth`, `free_iff_joinClosed`, [Archaeology 06 §2.2](../archaeology/06-breadstuffs-minidregg-svenvs-and-provers.md)) and `leanuweave`'s `SegmentedIConfluent σ I` (`budget_segmented`, [Archaeology 09 §1.3](../archaeology/09-fn-verified-tigerstyle-storage-network-rack.md)), Scott directed-LUB closure is vacuous on bounded `Nat` budgets: true coordination freedom is pairwise divergent-replica `JoinClosed` **preserving the segment fiber $\sigma(x \sqcup y) = \sigma(x)$**! Per-device escrowed quota spends and `LVar` narrowings run with **zero global locks or anchor touches**, while multi-leg hyperedges enforce `FailClosed` (`minidregg` `[N4]` `strictLaw_failClosed`—forbidding half-committed legs) and correlated conservation/write-once/threshold tests.
3. **Polarized Sequent Cut Elimination = The 3-Regime Trust Dial (`<P | B | Q>`, [Archaeology 08 §6](../archaeology/08-polygraphic-3cells-and-cut-elimination.md)):**
   - Programmers author one typed capability/pipeline cut $\langle P \mid B^\varsigma_{\tau_1 \bowtie \tau_2} \mid Q \rangle$:
     1. *Same Prover ($\tau_1 = \tau_2$):* $(\beta_{\tilde{\mu}} / \beta_\mu)$ cut-elimination fuses multi-cell `Bushel` IPC and multi-layer `zkML` linear/Hadamard chains to **`0` intermediate commitments and `0` port hashes**!
     2. *Online Mutual Strangers ($\pi_1 \neq \pi_2$):* $\mathsf{Hid}_{\pi_1} \not\sqsubseteq \mathsf{Pub}_{\pi_2}$ blocks witness substitution, lowering to pre-coin salted `Anchor50` `BlindedPortZk` (or `(t, N)` `coAkita71`).
     3. *Offline-Alice Counterparties ($\pi_1 \prec_{\text{async}} \pi_2$, `CoReceipt` = Subtractive Half-Cut $A \setminus B$ + `TensorZoda` `JointOpening`):*
        - Party A freezes $Q$ as an open negative hole $\beta : B^-$, specializes `vkResidual` via 1st-Futamura (`0` hidden-state topology leak), posts her `UniformBinPcs` coset-masked RS codeword strips to **`TensorZoda` DA**, sends B `< 1 KB` `PendingForm`, and goes **permanently offline**.
        - Party B supplies `legB` (`delta_B = -delta_A`, or $2^b$-slot coend `BatchCoReceipt`), folds A's phase-0 claim with B's phase-1 table via **`JointOpening`**, draws final FS query indices after `root_B`, and pulls A's masked fiber symbols straight from public DA—settling in 1 proof with `0` witness bits leaked!

---

## 2. `Soonvar<T>` and Standing Multi-Fire Reactivity

Replacing ad-hoc `ZkPromise` and `PendingHole` twins, a **`Soonvar<T>`** is a first-class unresolved dataflow variable backed by a generational `SoonSlot(idx, gen)` whose 48-byte `SoonPortHeader` cryptographically pins up to **seven constraint families** *before* `T` exists:

1. **Value Refinement (`{ x : T // P(x) }`):** Pinning a `SemBook` predicate or `ZkAurora` theorem (e.g. Zoe offer-safety `fill.usdc >= 740e6`).
2. **Provenance & Anonymous Authority:** Pinning `FromBook(vk)` (`pqtlsn` transcript, `CollabLatticeFold` inference) or ZK `ByCapHolder(authmesh_policy)`.
3. **Dual Relativistic + Mortal Clocks:** Partial-order causal cone `causal_after(dag_id)` ($0$ chain) **plus** $2\delta$-skew-safe (`Deadline.commit_wait_needs_full_2delta`) wall-clock/era window `[open_era, expiry_era]` in a **4-level $\times$ 64-slot Varghese `HierarchicalClockWheel`** ($O(1)$ XOR-MSB routing, $O(1)$ `0`-byte bucket eviction, deterministic transitive `BrokenReason` refund cascades!).
4. **Stapled Linear Value:** Attaching a shielded note bounty (first valid resolver sweeps it!) or slashable solver griefing bond directly to the wire.
5. **Epistemic Confidentiality & Target/Arg Pipelining:** Payload sealed under `< 4 KB` zero-PKG `MultiRecipientKem(S)` / `CuckooRbe` while pipelining calls *on* `Soonvar<Cap<V>>` and *with* `Soonvar<A>` blindly across Vats.
6. **Relational Cross-`Soonvar` Coupling:** Zero-sum Dark CoW rings ($\sum \Delta_i = 0$), cross-chain lattice PTLC iff-locks (`s_sol ⟺ s_eth`), and 1-of-$K$ hedged races.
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
- **Verified Sans-IO Reactor, `NODROP` Rings, & Destination-Dominated Outboxes:** The `main`-owned compiled `L` server loop ([Machines 03 §3](../machines-and-silicon/03-tigerstyle-storage-transports-and-rack.md)) enforces `NODROP` completion queues (`cqCap ≥ 2·maxSq + multishotPool`), `sendZc_release` (`data ∧ notified`), `landd` destination-dominated `Delivery` CAS outboxes (`PersistedIntent → Unknown → SettledFromDestination` with `(epoch << 32)` `FULL`-barrier power-loss-monotone fencing tokens), HTTP/1.1–3, QUIC, hybrid X-Wing mTLS, DERP/Disco NAT traversal, and `CapTP` within a static post-boot memory ceiling.
- **PoWER / NVMe ZNS Crash-Atomic Storage (`FsModel` + `BeltLatch`):** Every `Umem` commit, `BeltLatch` anti-equivocation counter (backed by hardware `BeltLatch` anchors—`OCP Lock` / `Caliptra` / `OpenTitan Earl Grey` / `Tpm2NvMonotoneAnchor` + `VmGenId`), and `SoonSlot` journal writes keyed offset-bound `TurboSHAKE256`-framed `4 KiB` records (`Unforged`) with sticky post-`EIO` `FsModel.Data.untrust` protection and 6-level ancestor directory sync on POSIX fallback, verified zero-script via `AuroraLithium`'s 6-cut `WPC` crash modality.
