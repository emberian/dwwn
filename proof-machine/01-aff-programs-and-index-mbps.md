# 01 — Free Affine Programs, Matrix Branching Programs, and Open Links

**Position in stack:** Statement, circuit, index-layout, and component-linking layer (`L2a`). Replaces `SlabCircuit`, `SlabCall`, `Arx`, `SlabRun`, `SlabPlan`, `Layout`, `UniformRowBlock`, `CopyFamily`, and `LoadedSlabCircuit::build_plan_in` with one algebraic core.  
**Connects to:** [Foundations 02: SkewRig & Shifts](../foundations/02-skewrig-fip-and-memory.md) · [02 — Oracle Algebra & Hiding](02-oracle-algebra-and-hiding.md) · [03 — Multi-Algebra Backends](03-multi-algebra-backends.md) · [04 — Receivers & Chains](04-receivers-recursion-and-chains.md)

---

## 1. Four Compilers Are One Functor: Symbolic Evaluation in $\mathsf{Aff}_M(\mathsf{Cell})$

Inspecting `dregg-winter-workshop` at source reveals that four major modules—previously maintained as separate IRs and compilers—are instances of **one exact construction**:

| Existing Module | Coefficient / Operator Structure $M$ | Cell Domain | Free ($0$-Cell) Operations | Cell-Spilling Operations |
|---|---|---|---|---|
| `Dsig.Compiler.Arx.linOps` | $\mathbb{F}_2[\mathsf{Sh}]$ (shifts/rotations/const-mask) | Input & advice `Word`s | `xor`, `not`, `rotr`, `sll`, `srl`, `sar`, `andc` | `add`/`sub`/`ltu` (1 carry word), `andx`, `mul`/`mulhi` |
| `PanZk.Zkvm.SemReg.compile` | Partial shift generator set (`WordLin` 1-shift terms) | Committed lane `Word`s | `const`, `xor`, `not`, 1 `ShiftOp` | `and`, `borrowRow`, `mul`, composed `rsm` shifts, `Query` replies |
| `TransparentSheetpan.lower` | $\{0, 1\} \subset E$ (`Aff`, `maxTerms = 32` cap) | Scalar recursion `Cell`s | `const`, `add`, `scale` by $0, 1$, sums $\le 32$ terms | Stream `input`s, `Cell × Cell` `mul`, `scale` by $c \notin \{0,1\}$, $>32$-term sums |
| `dsig_slab::hidden::Recorder` | $E = \mathrm{GF}(2^{192,320})$ (`Hid<E>`, two-sided) | Committed mask-bank `PadSlot`s | Public `const`, `add`, public scalar `mul`, `reduce_round` | `recv` (1 pad slot), `Hid × Hid` `mul` (3 pad slots + line-point check) |

### 1.1 The Unified $\mathsf{Aff}_M$-Program Semantics

Fix an algebraic sort $\tau$ equipped with its **zero-cost affine operator rig** $M_\tau$ (operations whose multilinear / word weight pushes backwards through linear transposition at zero commitment cost: $\mathbb{F}_2[\mathsf{rsm}]$ on `Word64`/`Word32`, ring scalars $R$ on field/ring elements).

A program in $L[\Sigma_{\text{alg}}, \mathcal{R}]$ is an ANF DAG with `System D` shift annotations ([Foundations 02](../foundations/02-skewrig-fip-and-memory.md)), one bounded family loop `for i < N`, and explicit **oracle/advice effects** (`advice(gen, check)`, `port_call`, `mem_op`, `recv`, `draw`, `assertZero`):

1. **Completeness and witness generation are free (deleting `SlabRun`'s 11-kind scheduler):**
   - Because relational non-determinism is written explicitly as `let_cell q = advice(compute_div_quotient(a, b)) in assertZero(...)` (where `compute_div_quotient` lives in $L$ for native witness execution and only the polynomial/bit check enters the relation reading!), **the program is deterministic given its inputs and oracle replies**.
   - Executing the `L` program natively produces the exact committed cell vector (`trace = witness`), while `SlabRun`'s uniqueness obligation (`Circuit.run_eq`) factors into local advice-primitive determinism lemmas (`carry_unique`, `divW_sound`, etc.).
   - *(Note on Guiraud potentials & commit-cut sliding:* Current-preserving local rewrites price in $O(1)$ boundary evaluations; virtualizing a nonlinear gate `↓⁺ → ↑⁻` raises forward degree $1 \to d_1 + d_2$, propagating along its downstream demand cone and changing sum-check RBR error by $\Delta\epsilon = \Delta d / |\mathbb{F}|$, with termination guaranteed by global lexicographic `CostVector` descent under $\epsilon_{\text{total}} \le \epsilon_{\text{floor}}$.)*
2. **Every reading is a functorial interpretation of the same ANF-with-Families term (Enforcing `[N3-converse]`):**
   - By `minidregg`'s Cantor converse (`Signature.N3_opaque_payloads_forbid_second_reading_proved`, [Archaeology 06 §3.1](../archaeology/06-breadstuffs-minidregg-svenvs-and-provers.md)), allowing semantic function closures in IR leaves mathematically forbids faithful compositional lowering into *any* countable syntactic descriptor (`Argus`'s `setCell` wall). Keeping leaves 100% syntactic (`Countable`) guarantees all four readings fold over one term:
   - *Meaning:* standard evaluation over machine words / field elements + effect handler;
   - *Witness:* native run recording every `↓⁺` (`let_cell`) and oracle reply in layout order;
   - *Symbolic `Aff_M` Lowering:* maintains values in the free $M$-affine module $M^{\oplus \mathsf{Cell}} \oplus \tau_{\text{const}}$, spilling a committed cell + gate constraint **only** at `↓⁺` cuts, nonlinear ops, and effect ports;
   - *Backward Coterm Transpose:* given an output demand coterm $g^\top$, walks the ANF DAG in reverse topological order pushing $M^\top$-weights back to committed cells in $O(|\text{DAG}|)$ ops (`ArxCo` transpose, `KeccakInPlace`, `zkML` Optic pullback!).
3. **Monogamous Acyclic Open Hypergraphs (`MDACospan`), Convex DPOI, & Guiraud's Current-and-Heat Cost Potential:**
   - At the diagram level ([Archaeology 08 §3–§4](../archaeology/08-polygraphic-3cells-and-cut-elimination.md)), 2-cells normalize to **Monogamous Directed Acyclic Open Hypergraphs (`MDACospan`)** (every spatial wire has $\le 1$ producer and $\le 1$ consumer, fixing `Dsig.Hypergraph.Adjoint`'s `wf_alone_allows_duplicate_targets` bug, while absorbing wire-braid permutations so infinite Yang–Baxter critical pairs disappear).
   - 3-cell rewrites enforce **Convex DPOI** (`checkConvexDpoi`, preserving acyclicity without Frobenius cycles) scored by **Guiraud's Bi-Contextual Current-and-Heat Functor $\mathcal{O}(X, Y, M)$**: caching forward coeffects $f_*$ (degree, norm, noise), backward demands $f^*$ (fan-out, sum-check weight), and internal heat $[f](\vec{x}, \vec{y})$ computes the **exact global `CostVector` delta** of any local `System D` `↓⁺ ↔ ↑⁻` commit-cut slide in **$O(1)$ boundary evaluations** and structurally prevents `virt ↔ mat` oscillation cycles!

---

## 2. The Index Algebra: Read-Once Matrix Branching Programs (MBPs)

The December 2026 metatheoretic review (`§4.2`, `§7 Q3–Q4`) conjectured that all twelve hand-written layout/weight evaluators in the tree (`Layout::terms`, `prefix_eq`, `UniformRowBlock`, `WiringC.strideSum`, `SlabShiftOp.rsm`, `CopyFamily`, `Succinct.regions`, `Stage.selAt`) belong to one automatic-relation algebra with an $O(m \cdot |Q|^2)$ MLE evaluator.

This is a **4-line theorem** in the literature—**Read-Once Matrix Branching Programs (MBPs / Tensor-Trains / Matrix Product Operators)** (*Flock*, Bünz–Rothblum–Wang `arXiv:2607.27491` §B.4 Eq. 9; *Jagged PCS*, `ePrint 2025/917` §4.1; Holmgren–Rothblum `[HR18]`):

### 2.1 Scheduled Read-Once Definition & Exact MLE Theorem (`Aurora.Proof.MBP`)

Rather than restricting to lockstep `(r_t, s_t)` coordinate pairing (under which even strides $c = 2^s$ would buffer $s$ bits at width $2^s$), a **Read-Once Scheduled Matrix Branching Program** (`Aurora.Proof.MBP`, `IsReadOnce`; *Jagged PCS* Claim 3.2.2; *Flock* §B.4 Eq. 9; `Aurora.Proof.PresSquares.evalUnaryMleFast_eq_mleUnary`) specifies an **explicit variable-reading schedule** of unary/pair layers reading each coordinate of $(x, y) \in \{0,1\}^m \times \{0,1\}^n$ at most once! For deterministic 0/1 transitions, each layer costs `~w` to `3w` field products (at most $L \cdot w^2$ for dense matrices).

### 2.2 Every Layout & Uniformity Idiom in Our Codebase Is a Small-Width Scheduled MBP

| Existing Idiom | Minimal Scheduled Width $w$ | Construction & Reading Schedule |
|---|---|---|
| Segment lift / bit-fixing / `Stage.selAt` ($x < 2^v$) | $w = 1$ | Rank-1 product (`1×1` scalar matrices per bit) |
| Prefix / interval (`i < N`, `a ≤ i < b`, `prefixLtMbp`) | $w = 2$ (`a ≤ i < b`: $w = 2..3$) | LSB-first comparison state (`lt` / `eq`), mechanized in `Aurora.Proof.MBP.prefixLtMbp` |
| **Jagged contiguous placement** (`x < live` at unaligned `y = off + x`) | **$w = 2..3$** | **1 MBP term per segment** instead of $\mathrm{popcount}(\mathit{live})$ binary-digit pieces (`ExactIntervalTilingOracle`)! |
| Power-of-two stride (`off + i · 2^s`, `powerOfTwoShiftMbp`) | $w = 1$ | Schedule `y_0..y_{s-1}` first, then pair `(i_t, y_{t+s})` (`Aurora.Proof.MBP.powerOfTwoShiftMbp`, `0` carry!) |
| **XOR-displacement & bit-staged / full matrix transpose** (`xorDisplaceMbp`, `fullMatrixTransposeMbp`) | **$w = 1$** | **`0` carry state (`1` mul/bit)!** Mechanized in `Aurora.Proof.MBP` (`fullBitStagedTranspose_sound`, `fullMatrixTransposeMbp`) |
| General affine stride (`y = off + i · (c · 2^s)`, $c$ odd) | $w \approx c + 2$ (`odd_part` + offset/count) | Shift $y$'s schedule by $s = \mathrm{tz}(\text{stride})$, then LSB-first carry $q \in \{0..c+1\}$ (`stride = 384 = 3·128` $\implies c = 3$) |
| Binary-digit piece tiling (`Layout::tiled`) | Sum of $w = 1$ relabelled pieces | Sum of per-piece scheduled MBPs (superseded on ragged extents by jagged contiguous placement above) |
| In-word shifts & masks (`SlabShiftOp.rsm` on 6-bit word cube) | $w = 2..4$ (`sll/rotr = 2`, `sar = 3`, `rsm = 3..4`) | 6-bit word transducer (`k = 6` bits; evaluated via shared 64-entry `eq` tables or generic MBP kernel) |
| Adjacency shift (`y = x + s`, `shift_eval`) | $w = 2$ | LSB-first carry bit $c \in \{0, 1\}$ |

### 2.3 Closure, Variable-Order Compatibility, and True Failure Boundaries (`Q3–Q4`)

- **Order-compatible algebraic closure:** Closed under linear combinations ($w_1 + w_2$), Hadamard product ($w_1 \cdot w_2$), and relational composition ($w_1 \cdot w_2$) **whenever the composed factors share a compatible variable-reading order** (the OBDD variable-order condition; compositions touching disjoint bit ranges—such as segment lift $\circ$ stride $\times$ word shift—take $\max(w_1, w_2)$ rather than $w_1 \cdot w_2$).
- **Canonical form & single-source placement:** For a fixed reading schedule and field (note Hankel ranks can differ between $\mathbb{Q}$ and $\mathbb{F}_2$, e.g. `3` vs `2` on repeat-padding), Schützenberger / Hankel minimization computes a canonical minimal MBP in $O(k \cdot w^3)$ ops; drift between prover and verifier is eliminated directly by **deriving placement once in Lean** and calling one compiled generic MBP evaluator!
- **True Failure Boundaries:** *Bit-reversal* `y = rev(x)` is actually **$w = 1$ under reversed variable pairing** `(x_t, y_{k-1-t})` (`bitPairEqUnary_exact`, vs. $2^k$ synchronously); the true limits requiring **Link Rule 4 (`PointerLink`)** or **Rule 5 (`Twist`)** are relations admitting *no* single reading order (one index simultaneously needed LSB-first by a carry and MSB-first elsewhere), nonlinear variable products `y = a · b`, and data-dependent addresses!

---

## 3. Open Relations, Uniform Families, and Five Costed Link Discharges

An `Aff_M` program with chosen `↓⁺` cells and declared boundary ports denotes an **Open Relation** in a traced hypergraph category, closed under uniform families `for i < N. P(i)` whose port maps are MBP index terms.

Instead of `LoadedSlabCircuit::build_plan_in` copying every coprocessor port to and from a central `"words"` hub segment (`CopyFamily` bloat!), **a link between port bags $P_{\text{out}}$ and $Q_{\text{in}}$ over an MBP index relation $\Phi$ is an abstract bag/multiset equation** with **five registered discharge rules** in the proof-machine registry:

| Link Rule | Precondition on $\Phi$ | Committed Overhead | Protocol / Sum-Check Cost | Replaces in `dregg-winter-workshop` |
|---|---|---|---|---|
| **1. `Identity` (Zero-Copy Placement)** | $\Phi$ is an injective static MBP bijection and producer/consumer own disjoint placement | **`0` bits** | **`0` rounds** (ports share the exact same physical table cells; receiver composes $\Phi$ into the consumer's MBP!) | `SlabPlan` renamings, `KeccakInPlaceCo` ports-as-rows |
| **2. `LinearWiring` / `Aligned` (Public Copy or Shared-Lane Point)** | $\Phi$ is any public static MBP relation (or companion evaluation at a shared lane point, `AlignedLinkCo`) | **`0` bits** | Folded directly into `LinearBatch` / shared lane evaluation (`2b84d6cdd`, `0` row sum-checks!) | `Wiring`, `WiringBlocks`, `CopyFamily`, `AlignedLinkCo` |
| **3. `Adjacent` (Static Shift)** | $\Phi$ relates lane $u$ to lane $u + s$ across consecutive rows | **`0` bits** | Grouped degree-3 shift sum-check + lane batch ending in width-2 carry-MBP `shift_eval` (`6292166a9`) | `AdjacentLinkCo`, `SemVm` `callNextW` |
| **4. `Lookup` (`Shout` Sparse vs. `LogUp*` Pushforward / `Hotwire`)** | Target is dynamic or many-to-1 read-only / activation dispatch (`SemVm` calls, `Shout` LUTs, arena `consRead`) | **Backend-Adaptive ([Archaeology 17 §3.5](../archaeology/17-dec2026-sota-proof-systems-synthesis.md)):** Pay-per-bit MSIS (`SuperNeo`/`Akita`) $\to$ sparse one-hot `Shout` (`0` cost on `0`s, `ePrint 2025/105`); Hash/Codeword PCS (`WHIR`/`LiftWHIR`/`Binius64`) $\to$ **`LogUp*` pushforward** ($P = M_{\text{dense}*} \mathrm{eq}_{r_{\text{row}}}$) or `Hotwire` aligned block pointers (`ePrint 2026/3226`) | Sparse degree-2 sumcheck on `SuperNeo`/`Akita`, or GKR pushforward / `Hotwire` mirror check $e(r)e(1+r)=\pi_w(r)$ (`≤ 5b` PoW, `0` dense zero-matrix RS blowup!) | `PointerLinkCo`, `Shout`, `SemVm` dynamic calls & sponges |
| **5. `Memory` (`Twist` Sparse vs. `LogUp*` Pushforward + `GigacircuitSparseRam`)** | Read-after-write mutable state (`rv_j = mem_j[a_j]`, `mem_{j+1} = mem_j[a_j := wv_j]`) | **Backend-Adaptive:** Pay-per-bit MSIS $\to$ sparse one-hot `Twist` + increments (`0` timestamps); Hash/Codeword PCS $\to$ dense index + `LogUp*` pushforward + increments (never dense RS-committed one-hot tables!); Cross-shard: `(preDict, postDict)` | `Twist` increment sumcheck (amortized over $2^{26}$–$2^{30}$ cycles via **Small-Space Streaming Sumcheck** `ePrint 2025/611`!) + $O(|D_L|+|D_R|)$ rational tree cancellation when sharded | Dense hash-committed `dsig-twist`, `MemCheck`, `GigacircuitSparseRam` |

### Static, Dynamic, and Hybrid Plans

A **Plan** is simply a composite open-relation graph:
- Where control flow is receiver-known (e.g. `rvlift` straight-line/loop segments), links discharge by **Rule 1 (`Identity`)** or **Rule 2 (`LinearWiring`)** with public MBP counts.
- Where control flow is prover-chosen (data-dependent branches/calls in `SemVm`), region activation counts $n_k$ are public (with $n_k = 0$ costing **zero** table bits!), dynamic edges discharge by **Rule 4 (`PointerLink`)** with strict fuel descent (`fuel_callee < fuel_caller`), and static inner loops inside a region still use **Rule 1 / Rule 3**—giving seamless static-skeleton / dynamic-leaf hybrid plans!
