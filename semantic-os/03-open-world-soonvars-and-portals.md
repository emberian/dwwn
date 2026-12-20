# 03 — Open-World Protocols, Asynchronous `PendingCut` (`A⁺ \ B⁻`), `Soonvar<T>`, and Host-Chain Portals

**Position in stack:** Distributed open-world interaction, subtractive `PendingCut` (`CoReceipt`) half-turns, constrained `Soonvar<T>` dataflow over generational `SoonSlot`s, host-blockchain syscall boundary, and crash-atomic persistence (`L4c`).  
**Connects to:** [Normative Architecture](../ARCHITECTURE.md) · [WORKDAG](../WORKDAG.toml) · [Foundations 01: Core Modes](../foundations/01-polarized-adjoint-core.md) · [Proof Machine 02: Oracle Algebra & Hiding](../proof-machine/02-oracle-algebra-and-hiding.md) · [01 — `ZkAurora` & `RatchetGate`](01-panzk-semvm-and-zklean.md) · [02 — Five-Primitive Kernel & `SoonSlot`](02-umem-sel4rt-and-resumptions.md) · [Protocols 01: Authmesh & DreggFi](../protocols-and-roadmap/01-authmesh-dreggfi-and-onion.md)

---

## 1. `BranchRights`, Open-World CALM, and Subtractive `PendingCut` (`A⁺ \ B⁻`)

Distributed systems over mutually distrusting hosts fail when local snapshot branching collides with external counterparty rights:

1. **Blocking Free Option Extraction (`BranchRights` via `M_s`/`K` vs. `L` Structural Rules):**
   - If a host can freely fork its local world snapshot ($\uparrow^{M_s}_K$, admitting contraction) while an external counterparty grant only burns its linear token at final commit rather than before preview, an adaptive caller extracts free contextual option value $1 - 1/\chi_f(G)$ ($2/3 > 1/2$ on the Specker triangle $C_3$).
   - In Aurora, counterparty query and preview capabilities inhabit non-contractible mode `L` (`FIPGrade.linExact` / `.uniq`): previewing two incompatible branches requires holding an explicit priced menu additive conjunction $A \mathbin{\&} B$ or consuming a per-preview ticket.
2. **Open-World CALM, Biorthogonal Correlation, & `SegmentedIConfluent` Placement:**
   - By correlation classification (`rect_mix_in_biorth`, `free_iff_joinClosed`, [Archaeology 06 §2.2](../archaeology/06-breadstuffs-minidregg-svenvs-and-provers.md)) and `SegmentedIConfluent σ I` (`budget_segmented`, [Archaeology 09 §1.3](../archaeology/09-fn-verified-tigerstyle-storage-network-rack.md)), Scott directed-LUB closure is vacuous on bounded `Nat` budgets: true coordination freedom is pairwise divergent-replica `JoinClosed` **preserving the segment fiber $\sigma(x \sqcup y) = \sigma(x)$**. Per-device escrowed quota spends and `LVar` narrowings run with **zero global locks or chain touches**, while multi-leg hyperedges enforce `FailClosed` (`strictLaw_failClosed`—forbidding half-committed legs) and signed `DeltaVec` conservation.
3. **Polarized Sequent Cut Elimination = The 3-Regime Trust Dial (`<P | B | Q>` in `Aurora.Core.Syntax.Term`):**
   - Programmers author one typed capability/pipeline cut $\langle P \mid B^\varsigma_{\tau_1 \bowtie \tau_2} \mid Q \rangle$:
     1. *Same Prover ($\tau_1 = \tau_2$):* $(\beta_{\tilde{\mu}} / \beta_\mu)$ cut-elimination fuses multi-cell IPC and multi-layer `zkML` linear/Hadamard chains to **`0` intermediate commitments and `0` port hashes**.
     2. *Online Mutual Strangers ($\pi_1 \neq \pi_2$):* $\mathsf{Hid}_{\pi_1} \not\sqsubseteq \mathsf{Pub}_{\pi_2}$ blocks witness substitution, lowering to pre-coin salted `Digest48` blinded ports under `SealC` + `OpeningShipped` (`UniformPlan`) or `(t, N)` threshold quorum receipts.
     3. *Offline-Alice Counterparties ($\pi_1 \prec_{\text{async}} \pi_2$, Asynchronous **`PendingCut`** $A^+ \setminus_\alpha B^-(\hat{\alpha})$ via `coCut` / `parkCut` / `fillCut` + `TensorZoda` `[CWYZ26]` `JointOpening`):*
        - Party A invokes `coCut` / `parkCut` to freeze $Q$ as an open negative coterm hole $\alpha : B^-$, stages `vkResidual` in `M_s` (`0` hidden-state topology leak), posts her **`OpeningShipped` (`UniformPlan`) single-codeword masked LCH strips** to **`TensorZoda` DA**, emits `< 1 KB` `CoReceipt` `FoldAcc` header (`signed DeltaVec`), and goes **permanently offline**.
        - Party B invokes `fillCut` with matching `legB` (`delta_B = -delta_A`, or $2^b$-slot coend `BatchCoReceipt`), folds A's phase-0 `FoldAcc` claim with B's phase-1 trace via **`BinPcs [CWYZ26]` multi-phase `JointOpening`** (`Aurora/Proof/FoldCore.lean`), squeezes final query indices *after* `root_B`, and pulls A's masked pre-butterfly fiber symbols straight from public DA—settling in 1 straight-line QROM proof with `0` witness bits leaked.

---

## 2. `Soonvar<T>` Over Generational `SoonSlot`s and Standing Multi-Fire Reactivity

Unifying distributed promises and open `PendingCut` holes without IR twins, a **`Soonvar<T>`** is a first-class unresolved dataflow handle routed via `resolveCap` (`SoonMount` / `RemoteMount`) to a caller-owned generational **`SoonSlot(slotIdx, gen)`** (`Aurora/OS/Kernel.lean`, pre-reserved `continuationBudget`, upstream `SchedCtx` band boost) whose 48-byte `SoonPortHeader` pins up to **seven constraint families** *before* `T` exists:

1. **Value Refinement (`{ x : T // P(x) }`):** Pinning a staged `Aurora.Core.Syntax.Term` predicate or `ZkAurora` `DerivDag` claim (e.g., Zoe offer-safety `fill.usdc >= 740e6`).
2. **Provenance & Anonymous Authority:** Pinning `FromVk(vk)` (`pqtlsn` notarized transcript, Gear 2/3 verifiable inference) or ZK `ByCapHolder(authmesh_policy)`.
3. **Dual Relativistic + Mortal Clocks:** Partial-order causal cone `causal_after(dag_id)` (`0` chain touches) **plus** $2\delta$-skew-safe (`commit_wait_needs_full_2delta`) era window `[openEra, expiryEra]` in a **4-level $\times$ 64-slot Varghese `HierarchicalClockWheel`** ($O(1)$ XOR-MSB routing, $O(1)$ `0`-byte bucket eviction, deterministic `abortClockWheel` transitive refund cascades).
4. **Stapled Linear Value:** Attaching a shielded note bounty (first valid `fillCut` resolver sweeps it) or slashable solver griefing bond directly to the wire (`DeltaVec` conserved).
5. **Epistemic Confidentiality & Target/Arg Pipelining:** Payload sealed under `< 4 KB` zero-PKG `MultiRecipientKem(S)` / `CuckooRbe` while pipelining calls *on* `Soonvar<Cap<V>>` and *with* `Soonvar<A>` blindly across vats.
6. **Relational Cross-`Soonvar` Coupling:** Zero-sum Dark CoW rings ($\sum \Delta_i = 0$), cross-chain lattice PTLC iff-locks (`s_sol ⟺ s_eth`), and 1-of-$K$ hedged races.
7. **Monotonic `LVar` Partial Narrowing (Saraswat CCP / Kuper `LVars` in ZK):** When `T` is a lattice (`[lo, hi]` price interval, streaming token prefix, growing `Umem` subtree), `@confluent` updates narrow bounds mid-flight (`[0,1000] → [742,748]`), waking downstream `ReactiveTrigger`s whose guard needed `>= 740` **early** and short-circuiting `∅` conflicts in `< 1 ms`.

**Standing Multi-Fire Reactivity:** Append-only `EventStream`s pair with standing `ReactiveTrigger(streamId, cursorSeq, SlidingReactionBitmap512, filterVk, !Resumption)` (typed via `hasExcl P_held = false` `pcmCore` grading!) and $O(\Delta \cdot \text{depth})$ `Umem::diff_since(oldRoot, newRoot, FrustumMembrane)`—firing repeatedly as streams grow while blinding unauthorized sibling subtrees.

---

## 3. Host-Chain Membrane: Four `Anchorcalls` & Two `Powercalls` (`Mode A` vs. `Mode B`)

Host blockchains (Ethereum/Base via `Jaune`, Solana via `trjitt` `SBPFv3`) never recompile when userland deploys new `RatchetGate`-upgradable classes, `ThresholdWitnessKem` onboarding, or verifiable AI markets. They expose one policy-free microkernel ABI:

### 3.1 Downcalls (`Aurora OS → Chain`: Four `Anchorcalls`)
1. `SYS_READ_ROOTS(scope, window, roots)`: Pins recent `(tct_root, eternal_gap_root, mortal_wheel_root, meta_root)`, fast-forwarding concurrent witnesses across the `192 KiB` `StatelessGapAccumulator` `4,096`-delta ring (`0` gap-split contention).
2. `SYS_BURN_NULLIFIERS(nfs[])`: Domain-separated `NullifierClass::{Eternal, Mortal(alignedEra)}` preventing eternal $\leftrightarrow$ mortal cross-bucket double-spends.
3. `SYS_EMIT_COMMITS(cms[], da_root)`: Appends `48 B` leaves to `MmrPeaks` and binds `TensorZoda` pre-butterfly codeword DA payloads.
4. `SYS_HOST_IO(deltas[], flash_sandwich?, public_signal_digest)`: Moves native SPL/ERC-20/ETH/SOL under per-domain pessimistic `DeltaVec` escrow caps (`domain_escrow[dom, asset] >= 0`), executes atomic 2-step **DEX Flash Sandwiches** (`FlashBorrow → Uniswap/Jupiter CPI → FlashSettle(out >= floor)`), and pins PTLC adaptor signals.

**Two Clean Verification Modes (Never Conflated):**
- **Mode A (`VK_LAIR_TURN`, Per-Tx Host-Owned Trees):** Host contract updates `nullifiers[nf] = 1` and `tct_root` on-chain; straight-line `BinPcs [CWYZ26]` / `WHIR` proof certifies input membership in `SLOAD(tct_root)`, `Aurora.Core.Syntax.Term` contract transition + `DeltaVec` conservation, and output commitments.
- **Mode B (`VK_SPINE_ROTATE`, $O(1)$ 4-Slot Batched Spine Rotation):** Contract `SLOAD`s `(era, R_tct, R_gap, R_wheel)` and `SSTORE`s `(era', R_tct', R_gap', R_wheel')` iff the single-source compiled `L_SkewRig` receiver verifies the **chained `prev → post` `RotateStmt`** (clock-wheel `abortClockWheel` evictions + gap splits + TCT/outbox append + transparent-intermediate `FoldAcc` / `CycleSound` turn discharge).

### 3.2 Upcalls (`Chain → Aurora OS`: Two `IDreggPortal` `Powercalls`)
1. **Synchronous `portal.consumePort(vk, public_ctx_hash)` (`~3k gas` / `~2k CU`):** Lets any 20-line Solidity/Solana contract gate execution on a `ZkAurora` `DerivDag` theorem, `pqtlsn` Web2 fact, `ProofOfInnocence`, or `IssuerHook` in the same transaction.
2. **Asynchronous `portal.sendAsync(..., minReturnFloor, expiryEra, callbackSelector) -> SoonSlot`:** Turns any host smart contract into an offer-safe `CapTP` peer—escrowing assets, waking off-chain nodes or confidential AI quorums via `EventStream`, delivering the `FoldAcc`-verified callback via `resumeSlot`, or **unconditionally refunding** via `abortClockWheel` on expiry.

---

## 4. `DragonsNet` Transport, `BeltLatch` Anchors, & Crash-Atomic Durability

Every node inherits `dragons-net`'s systems guarantees compiled directly from `Aurora.Core.Syntax.Term` (`0` GC, `0` runtime allocation):
- **Verified Sans-IO Reactor, Kernel DMA Lease Steward, & Destination-Dominated Outboxes:** The `main`-owned compiled `L_SkewRig` loop ([Machines 03 §3](../machines-and-silicon/03-tigerstyle-storage-transports-and-rack.md)) enforces `NODROP` completion queues (`cqCap ≥ 2·maxSq + multishotPool`), `cancel_never_releases` linear DMA leases, destination-dominated `Delivery` CAS outboxes (`PersistedIntent → Unknown → SettledFromDestination` with `(epoch << 32)` `FULL`-barrier fencing tokens), HTTP/1.1–3, QUIC, hybrid PQ mTLS, NAT traversal, and `CapTP` within a static post-boot memory ceiling.
- **NVMe ZNS / PoWER Crash-Atomic Storage (`FsModel` + `BeltLatch`):** Every `Umem` commit, `BeltLatch` `(lairId, seq, head)` progression (`detectEquivocation_never_slashes_honest`, backed by hardware monotone anchors—`OCP Lock` / `Caliptra` / `OpenTitan Earl Grey` / `TPM2 NV`), and `SoonSlot` journal writes keyed offset-bound `TurboSHAKE256`-framed `4 KiB` records (`Unforged`) with sticky post-`EIO` `FsModel.Data.untrust` quarantine, verified via `AuroraLithium`'s 6-cut `WPC` crash modality.
