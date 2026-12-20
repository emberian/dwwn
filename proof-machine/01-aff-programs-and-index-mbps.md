# 01 — Free Affine Programs, Read-Once Matrix Branching Programs, and Open Links

**Position in stack:** Statement, circuit, index-layout, and component-linking layer (`L2a`). Replaces `SlabCircuit`, `SlabCall`, `Arx`, `SlabRun`, `SlabPlan`, `Layout`, `UniformRowBlock`, `CopyFamily`, and `LoadedSlabCircuit::build_plan_in` with one multi-sorted staged core (`Aurora/Core/Syntax.lean`, `Aurora/Meta/Stage.lean`, [`Aurora/Proof/MBP.lean`](../Aurora/Proof/MBP.lean), [`Aurora/Proof/JaggedLayout.lean`](../Aurora/Proof/JaggedLayout.lean)).  
**Normative references:** [`ARCHITECTURE.md`](../ARCHITECTURE.md) · [Archaeology 18: Proof Cold-Water & External Reuse](../archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md)  
**Connects to:** [Foundations 02: SkewRig & Shifts](../foundations/02-skewrig-fip-and-memory.md) · [Foundations 03: Staging & NbE](../foundations/03-staging-nbe-and-supercompile.md) · [02 — Oracle Algebra & Hiding](02-oracle-algebra-and-hiding.md) · [03 — Multi-Algebra Backends](03-multi-algebra-backends.md) · [04 — Receivers & Chains](04-receivers-recursion-and-chains.md)

---

## 1. Four Compilers Are One Functor: Staged Virtualization in $\mathsf{Aff}_M(\mathsf{Cell})$ (`Aurora/Meta/Stage.lean`)

Inspecting `dregg-winter-workshop` at source reveals that four major subsystems—previously maintained as separate IRs, schedulers, and circuit compilers—are instances of **one staged mode-`M_s` LNL NbE + $\mathsf{Aff}_M(\mathsf{Cell})$ virtualizer** (`Aurora.Meta.Stage`, `stage_sound` proved once):

| Legacy Workshop Subsystem | Coefficient / Operator Rig $M_\tau$ | Cell Domain | Free (`0`-Gate, `0`-Cell) Compile-Time Ops | Cell-Spilling Operations (`shiftCommit` $\downarrow^+$) |
|---|---|---|---|---|
| `Dsig.Compiler.Arx.linOps` | $\mathbb{F}_2[\mathsf{rsm}]$ (shifts/rotations/const-mask) | Input & advice `BitVec w` words | `xor`, `not`, `rotr`, `sll`, `srl`, `sar`, `andc` | `add`/`sub`/`ltu` (1 carry word), `andx`, `mul`/`mulhi` |
| `PanZk.Zkvm.SemReg.compile` | Partial shift generator set (`WordLin` 1-shift terms) | Committed lane `Word64`s | `const`, `xor`, `not`, 1 `ShiftOp` | `and`, `borrowRow`, `mul`, composed `rsm` shifts, `Query` replies |
| `TransparentSheetpan.lower` | $\{0, 1\} \subset E$ (`Aff`, `maxTerms = 32` cap) | Scalar recursion `Cell`s | `const`, `add`, `scale` by $0, 1$, sums $\le 32$ terms | Stream `input`s, `Cell × Cell` `mul`, `scale` by $c \notin \{0,1\}$, $>32$-term sums |
| `dsig_slab::hidden::Recorder` | $E \in \{\mathrm{GF}(2^{192}), \mathrm{GF}(2^{256}), \mathrm{GF}(2^{320})\}$ (`Hid<E>`) | Boundary mask-bank `PadSlot`s | Public `const`, `add`, public scalar `mul`, `reduce_round` | `recv` (1 pad slot), `Hid × Hid` `mul` (3 pad slots + `SealC` 2-eq check) |

### 1.1 Polarized System D Shifts & Unified $\mathsf{Aff}_M$-Program Semantics (`Aurora/Core/Syntax.lean`)

Fix a multi-sorted `Aurora.Core.Syntax.Ty` carrier (`.word w` backed by native `BitVec w`, `.bool`, `.unit`, `.addr`, `.cap`, or `.alg r` backed by `Sig.Carrier r` with a lawful `CommRingModel` instance) equipped with its **zero-cost affine operator rig** $M_\tau$ (operations whose multilinear or word weight pushes backwards through linear transposition at **`0` committed cells**).

Inside Aurora's four-mode polarized core `(L_SkewRig ⇄ K_μ~μ) < M_s < G`, compile-time staging in `M_s` (`Aurora.Meta.Stage`) lowers source programs and hoisted ISA lifters (`Sail` RV64, `Svm` sBPF, `Jaune` EVM, `SydTv`) through an ANF let-insertion monad into one closure-free `(Φ ; Δ)` `L ⇄ K` normal form with explicit `System D` polarity shifts ([Foundations 02](../foundations/02-skewrig-fip-and-memory.md)):

- **Positive Materialization $\downarrow^+ A$ (`shiftCommit`):** allocates and commits a wire/cell in Fiat–Shamir phase $p$, resetting forward algebraic degree to `1`;
- **Negative Demand Coterm Pullback $\uparrow^- B$ (`shiftPullback` / `pullCoterm` in `K^-`):** pulls a verifier evaluation coterm $\alpha \mapsto W^\top \alpha$ or affine linear combination backwards virtually for **`0` committed gates** while tracking exact degree growth and round-by-round (`RBR`) soundness error;
- **Call-by-Need DAG Sharing $\downarrow_{\text{need}} A$ (`letVal`):** `gs`-monoidal sharing with `letVal_commute_disjoint`;
- **Subtractive Half-Cuts $A^+ \setminus_\alpha B^-(\hat{\alpha})$ (`coCut` / `parkCut` / `fillCut`):** asynchronous multi-party `PendingCut` / `CoReceipt` boundaries;
- **Cross-Regime Shared-Bit Cospans (`bridgeCut`):** hands a shared `{0, 1}^w` bit/small-limb witness vector across algebraic regimes (`bridgeCut_shared_bits_sound`) with `0` inner Merkle trees and `0` rewinding.

From that single normal form, three mechanized folds eliminate separate compiler/scheduler/witness drift:

1. **Deterministic Witness & Three-Fold Coherence (Deleting `SlabRun`'s 11-Kind Scheduler):**
   - Relational non-determinism is written explicitly via deterministic advice producers in `L` paired with polynomial/bit relation checks (`assertZero`), so native operational evaluation `evalSem` (`StepOutcome × StepObs`) produces the exact committed trace (`trace = witness`), while `costDynamicWcet` (`gammaMux = max`) and `costStaticCircuit` (`gammaMux = sum`) measure worst-case execution budget and exact committed witness cells/degree/ports over the identical term.
   - Keeping IR leaves 100% syntactic (`Countable`, enforcing `minidregg`'s `[N3-converse]` in [Archaeology 06 §3.1](../archaeology/06-breadstuffs-minidregg-svenvs-and-provers.md)) ensures operational meaning, native witness generation, forward `Aff_M(Cell)` virtualization (`Aurora.Meta.Stage`, `stage_sound`), and $O(|\text{DAG}|)$ reverse-topological coterm pullback $\alpha \mapsto W^\top \alpha$ all fold over one syntax tree.
2. **Monogamous Acyclic Open Hypergraphs (`MDACospan`), Convex DPOI, & Guiraud's Current-and-Heat Potential:**
   - At the diagram level ([Archaeology 08 §3–§4](../archaeology/08-polygraphic-3cells-and-cut-elimination.md)), 2-cells normalize to **Monogamous Directed Acyclic Open Hypergraphs (`MDACospan`)** ($\le 1$ producer and $\le 1$ consumer per spatial wire, absorbing wire-braid permutations).
   - Local `System D` $\downarrow^+ \leftrightarrow \uparrow^-$ commit-cut slides enforce **Convex DPOI** (`checkConvexDpoi`) and price global `CostVector` changes (degree $1 \to d_1 + d_2$, RBR delta $\Delta\epsilon = \Delta d / |\mathbb{F}|$) in **$O(1)$ boundary evaluations** via Guiraud's Bi-Contextual Current-and-Heat Functor $\mathcal{O}(X, Y, M)$, preventing `virt ↔ mat` oscillation cycles.

---

## 2. The Index Algebra: Read-Once Scheduled `MBP`s, Width-3 Jagged Placement, & `TensorLayout ↪ MBP`

All layout, striding, ragged-table packing, bit-transposition, and accelerator memory-swizzle evaluators in Aurora unify into one zero-Mathlib, `#verify_constructive`-gated engine across [`Aurora/Proof/MBP.lean`](../Aurora/Proof/MBP.lean), [`Aurora/Proof/PresSquares.lean`](../Aurora/Proof/PresSquares.lean), and [`Aurora/Proof/JaggedLayout.lean`](../Aurora/Proof/JaggedLayout.lean).

### 2.1 Scheduled Read-Once `MBP` & Exact $O(|L| \cdot w^2)$ MLE Contraction (`Aurora.Proof.MBP`)

Rather than restricting to lockstep `(r_t, s_t)` coordinate pairing (which would force even a power-of-two shift `y = x · 2^s` to buffer `s` bits at width $2^s$), a **Read-Once Scheduled Matrix Branching Program** (`MBP R n w`, `IsReadOnce := VecNodup (layersVars M.layers)`) specifies an explicit schedule of unary (`Layer.unary idx`) and paired (`Layer.pair idx₁ idx₂`) matrix transitions over any constructive `CommRingModel R` (including characteristic-2 towers and Galois rings with zero divisors):

- **`mbp_evalMleFast_eq_mle` & `mbp_evalMleFast_eq_mle2` (`evalMleFast2_eq_mle2`):** proves that for every read-once scheduled `M`, $O(|L| \cdot w^2)$ interpolated matrix-chain contraction equals the exact multilinear extension $\widetilde{f}_M$ over any commutative ring `R` (`0` Mathlib, `0 Classical.choice`, paired with `Aurora.Proof.PresSquares.evalUnaryMleFast_eq_mleUnary`).
- **One Generic Compiled `UInt64`-Scratch Evaluator (`Aurora.Proof.JaggedLayout`):** `MbpScratchOps` and `evalCompiledMbp_eq_mle` evaluate any sparse deterministic `0/1` scheduled MBP over an append-only `UInt64` scratch arena in `≤ w` muls/layer (unary, `unary_sparse_layer_muls_le_w`) and `≤ 1 + 3w` muls/layer (pair, `pair_sparse_layer_muls_le_three_w`, via the 1-mul 4-weight bilinear basis `bilinear_four_weights_one_mul`), replacing nine separate hand-written wiring evaluators with one kernel-proved loop.

### 2.2 Canonical Small-Width Scheduled `MBP` Idioms & Exact Width-3 Jagged Placement

| Layout / Wiring Idiom | Scheduled Width $w$ | Mechanized Construction & Theorem (`Aurora.Proof.{MBP, JaggedLayout, PresSquares}`) |
|---|---|---|
| Segment lift / zero-suffix selector ($x < 2^v$) | $w = 1$ | Rank-1 unary product (`1×1` scalar matrices per bit) |
| Prefix bound (`x < N`, `prefixLtMbp`) | $w = 2$ | LSB-first comparison state (`lt` / `eq`), `prefixLtMbp_evalBool_eq_one_iff` |
| **Jagged contiguous placement** (`x < live ∧ y = off + x`, `jaggedIntervalMbp`) | **$w = 3$** | **1 MBP term per ragged segment** instead of $\mathrm{popcount}(\mathit{live})$ binary-digit pieces (`strictGtCut` 2-threshold state sharing: `jaggedIntervalMbp_evalMleFast2_eq_mle2`, `compiledJaggedProg_toMBP_eq`), eliminating up to **`2×` power-of-two table padding**! |
| **Deterministic ragged packer** (`planJaggedSegments`) | Planner ($w = 3$/seg) | Packs aligned ragged segments into $[0, 2^k)$ in pure Lean, proving `planJaggedSegments_inBounds`, `planJaggedSegments_aligned`, **`planJaggedSegments_pairwise_disjoint`** (discharging `FlatCSound`'s `hplan`), and `planJaggedSegments_mbp_mutual_exclusion`. |
| Power-of-two shift (`y = x · 2^s`, `powerOfTwoShiftMbp`) | $w = 1$ | Schedules `y_0..y_{s-1} = 0` first, then pairs `(x_t, y_{t+s})` (`0` carry/buffer state, `powerOfTwoShiftMbp_evalBool_eq_one_iff`) |
| XOR displacement & butterfly/matrix transpose (`xorDisplaceMbp`, `bitSwapTransposeMbp`, `fullMatrixTransposeMbp`) | **$w = 1$** | `0` carry state (`1` mul/bit): `xorDisplaceMbp_evalBool_eq_one_iff`, `butterflyStageSwap_swaps_bit`, `fullBitStagedTranspose_sound` |
| Reversed-order bit-reversal (`y = bitReverse(x)`) | $w = 1..2$ | Interleaves `(x_t, y_{k-1-t})` (`Aurora.Proof.PresSquares.bitPairEqUnary_exact`, vs. $2^k$ synchronously) |
| Adjacency shift (`y = x + s`) & in-word `rsm` shifts | $w = 2..4$ | LSB-first carry bit $c \in \{0, 1\}$ ($w = 2$) and 6-bit word transducers ($w = 2..4$) |

### 2.3 `TensorLayout ↪ MBP` (*Accelerator-Layout-IS-Proof-Layout*) & Failure Boundaries

[`Aurora/Proof/JaggedLayout.lean`](../Aurora/Proof/JaggedLayout.lean) unifies GPU/systolic SRAM and register layouts directly with the proof-machine index algebra:
- **Constructive $\mathbb{F}_2$ Gauss-Jordan Zero-Bank-Conflict Certification (`f2Factorize`, `checkZeroBankConflict_iff_injective`):** factorizes an accelerator bit-layout matrix $B \in \mathbb{F}_2^{b \times b}$ in $O(b^3)$ time into either a certified left-inverse `{Minv // Minv * B = I}` (`detF2 B = true`) or a certified non-zero kernel vector extracting concrete colliding warp threads (`extractBankConflictPair_sound`).
- **Bijective Distributed Layout Coterm Pullback (`distributedLayout_mle_pullback`):** proves $\widetilde{T \circ \mathcal{L}}(r) = \widetilde{T}(P_\pi^\top r^{(c)})$ over any `CommRingModel R` for register/thread/warp permutations and `xorSwizzle2BitMbp` SRAM bank swizzles—meaning proof witnesses stay in hardware tile layout with **`0` unswizzle copies**.
- **OBDD Order Compatibility & True Link Boundaries:** Read-Once MBPs compose under linear combinations ($w_1 + w_2$) and aligned Hadamard products ($w_1 \cdot w_2$, `hadamardAlignedMbp_isReadOnce`), while incompatible variable schedules are statically rejected (`incompatible_orders_rejected`). Relations admitting *no* single reading order, nonlinear index products, or data-dependent runtime addresses cross into **Link Rule 4 (`PointerLinkCo` / `Hotwire`)** or **Rule 5 (`Twist`)**.

---

## 3. Open Relations, Uniform Families, and Five Straight-Line QROM Link Discharges

An $\mathsf{Aff}_M$ program with chosen $\downarrow^+$ cells and boundary ports denotes an **Open Relation** closed under uniform families `for i < N. P(i)` whose port maps are `MBP` index terms. Following [`archaeology/18`](../archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md)'s cold-water pruning (which retired `SuperNeo` CWSS rewinding and `LogUp*` 300-round fractional-sum GKR), links between port bags $P_{\text{out}}$ and $Q_{\text{in}}$ over an index relation $\Phi$ discharge through **five straight-line QROM rules**:

| Link Rule | Precondition on $\Phi$ | Committed Overhead | Straight-Line Sumcheck / Protocol Cost | Measured Win & Provenance |
|---|---|---|---|---|
| **1. `Identity` (Zero-Copy Placement)** | $\Phi$ is an injective static `MBP` bijection and producer/consumer own disjoint placement | **`0` bits** | **`0` rounds** (ports share physical cells; receiver composes $\Phi$ into consumer's `MBP` / `distributedLayout_mle_pullback`) | `KeccakInPlaceCo` ports-as-rows (`1` scalar `Val_h`/host, `0` companion state tables) |
| **2. `LinearWiring` / `Aligned` (Public Copy or Shared Point)** | $\Phi$ is any public static `MBP` relation (or companion evaluation at a shared lane point) | **`0` bits** | **`0` wiring sumcheck bytes**: draws $r$ and pushes $W^\top \alpha$ straight into `LinearBatch` | `-5.4 KB` at $2^{24}$, replaces `CopyFamily` hub bloat ([`archaeology/18` §1.2 #3](../archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md)) |
| **3. `Adjacent` (Grouped Static Shift)** | $\Phi$ relates lane $u$ to lane $u + s$ across consecutive rows | **`0` bits** | Multi-host segment grouping: **1** degree-3 shift sumcheck + **1** lane batch + width-2 carry `MBP` | `AdjacentLinkCo`: **`2.05×` faster** at $2^{30}$ (`593 → 289 ms`), **`-66%` link bytes** |
| **4. `Lookup` (`Hotwire` + Word-Direct `PointerLinkCo`)** | Dynamic or many-to-1 read-only / activation dispatch (`SemVm` calls, LUTs, `CamArena` reads) | **1 packed $\mathbb{F}_{2^{64}}$ word per chunked one-hot pointer** (`Hotwire` `2026/3226` 16-word block striding cuts committed words `-30..35%`, copied operands uncommitted) | **`0` GKR, `0` divisions**, $O(\log N)/|\mathbb{F}|$ error: reads host `u64` words **in place** (`WordBitMap`, `0` `640 MiB` unpacked bit-table page faults!) + degree-3 mirror identity $\tilde{e}(r)\tilde{e}(1-r) = \prod_h r_h(1-r_h)$ (`OneHotMirror`) | **`15.7 ms`** at `16,384` reads (**`103×` faster** than `SelfShoutCo`, retiring `LogUp*` fractional GKR; [`archaeology/18` §1.2 #5, §2.6](../archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md)) |
| **5. `Memory` (Vectorized Port `Twist` + `GigacircuitSparseRam`)** | Read-after-write mutable state (`rv_j = mem_j[a_j]`, `mem_{j+1} = mem_j[a_j := wv_j]`) | Virtual state/read/write (`wv = rv ⊕ inc`); commits only `e_0`-implicit 4-bit one-hot digits + `inc` (`0` timestamps, deleting offline `MemTable`); sharded `(preDict, postDict)` | Vectorized one-address port `Twist` ($2 \times 2$ misaligned digit carry matrices, amortized up to $2^{30}$ cycles via Small-Space Streaming Sumcheck `2025/611`) + $O(|D_L|+|D_R|)$ rational UFD tree cancellation across parallel shards | **`0.84 µs/word`** ($n=8$ port `@GF(2^192)` on 1 Zen 5 core) & **`0` global RAM sort** (`tree_cancelled_sparse_ram_sound`; [`archaeology/18` §1.2 #6, #9](../archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md)) |

### Static, Dynamic, and Hybrid Plans

A **Plan** is a composite open-relation graph over these five rules:
- Where control flow is receiver-known (e.g., Stage-2 hoisted `Sail` RV64, `Svm` sBPF, or `Jaune` EVM basic blocks), links discharge by **Rule 1 (`Identity`)** or **Rule 2 (`LinearWiring`)** with public `MBP` counts.
- Where control flow is prover-chosen (data-dependent `SemVm` calls/branches), public region activation counts $n_k$ pack without padding waste via width-3 **`jaggedIntervalMbp`** + **`planJaggedSegments`** (with $n_k = 0$ costing **`0` table bits**), dynamic call edges discharge by **Rule 4 (`PointerLinkCo` / `Hotwire`)** under strict fuel descent, and static inner loops inside a region retain **Rule 1 / Rule 3**.
