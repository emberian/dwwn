# 01 — Free Affine Programs, Matrix Branching Programs, and Open Links

**Position in stack:** Statement, circuit, index-layout, and component-linking layer (`L2a`). Replaces `SlabCircuit`, `SlabCall`, `Arx`, `SlabRun`, `SlabPlan`, `Layout`, `UniformRowBlock`, `CopyFamily`, and `LoadedSlabCircuit::build_plan_in` with one algebraic core.  
**Connects to:** [Foundations 02: SkewRig & Shifts](../foundations/02-skewrig-fip-and-memory.md) · [02 — Oracle Algebra & Hiding](02-oracle-algebra-and-hiding.md) · [03 — Multi-Algebra Backends](03-multi-algebra-backends.md) · [04 — Receivers & Chains](04-receivers-recursion-and-chains.md)

---

## 1. Four Compilers Are One Functor: Symbolic Evaluation in $\mathsf{Aff}_M(\mathsf{Cell})$

Inspecting `dregg-winter-workshop` at source reveals that four major modules—previously maintained as separate IRs and compilers—are instances of **one exact construction**:

| Existing Module | Operator Monoid $M$ | Cell Domain | Free ($0$-Cell) Operations | Cell-Spilling Operations |
|---|---|---|---|---|
| `Dsig.Compiler.Arx.linOps` | $\mathbb{F}_2[\mathsf{Sh}]$ (shifts/rotations/const-mask) | Input & advice `Word`s | `xor`, `not`, `rotr`, `sll`, `srl`, `sar`, `andc` | `add`/`sub`/`ltu` (1 carry word), `andx`, `mul`/`mulhi` |
| `PanZk.Zkvm.SemReg.compile` | $\mathbb{F}_2[\mathsf{SlabShiftOp}]$ (`WordLin`) | Committed lane `Word`s | `const`, `xor`, `not`, 1 shift | `and`, `borrowRow`, `mul`, oracle `Query` replies, port coords |
| `TransparentSheetpan.lower` | $E = \mathrm{GF}(2^{320})$ (`Aff`) | Scalar recursion `Cell`s | `const`, `add`, `scale` by $0, 1$, bounded linear sums | Stream `input`s, `Cell × Cell` `mul`, `scale` by $c \notin \{0,1\}$ |
| `dsig_slab::hidden::Recorder` | $E = \mathrm{GF}(2^{320})$ (`Hid<E>`) | Committed mask-bank `PadSlot`s | Public `const`, `add`, public scalar `mul`, `reduce_round` | `recv` (1 pad slot), `Hid × Hid` `mul` (3 pad slots + line-point check) |

### 1.1 The Unified $\mathsf{Aff}_M$-Program Semantics

Fix an algebraic sort $\tau$ equipped with its **zero-cost affine operator rig** $M_\tau$ (operations whose multilinear / word weight pushes backwards through linear transposition at zero commitment cost: $\mathbb{F}_2[\mathsf{rsm}]$ on `Word64`/`Word32`, ring scalars $R$ on field/ring elements).

A program in $L[\Sigma_{\text{alg}}, \mathcal{R}]$ is an ANF DAG with `System D` shift annotations ([Foundations 02](../foundations/02-skewrig-fip-and-memory.md)), one bounded family loop `for i < N`, and explicit **oracle/advice effects** (`advice(gen, check)`, `port_call`, `mem_op`, `recv`, `draw`, `assertZero`):

1. **Completeness and witness generation are free (deleting `SlabRun`'s 11-kind scheduler):**
   - Because relational non-determinism is written explicitly as `let_cell q = advice(compute_div_quotient(a, b)) in assertZero(...)` (where `compute_div_quotient` lives in $L$ for native witness execution and only the polynomial/bit check enters the relation reading!), **the program is deterministic given its inputs and oracle replies**.
   - Executing the `L` program natively produces the exact committed cell vector (`trace = witness`). `SlabRun` and per-lowering completeness proofs disappear.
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

### 2.1 Definition & Exact 4-Line MLE Theorem

Let $R \subseteq \{0,1\}^m \times \{0,1\}^n$ (padded to $k = \max(m, n)$ bit-layers, LSB-first: bit $0$ first, matching `carry` propagation!) be an index relation or weight function $f : \{0,1\}^k \times \{0,1\}^k \to \mathbb{F}$ given by a width-$w$ **Read-Once Matrix Branching Program**:
- Initial row vector $u^\top \in \mathbb{F}^{1 \times w}$, terminal column vector $v \in \mathbb{F}^{w \times 1}$,
- Per-bit transition matrices $M_t^{(\alpha, \beta)} \in \mathbb{F}^{w \times w}$ for bit position $t \in \{0, \dots, k-1\}$ and bits $(\alpha, \beta) \in \{0,1\}^2$,

such that on every Boolean pair $(x, y) \in \{0,1\}^k \times \{0,1\}^k$:
$$f(x, y) \;=\; u^\top \, M_0^{(x_0, y_0)} \, M_1^{(x_1, y_1)} \cdots M_{k-1}^{(x_{k-1}, y_{k-1})} \, v.$$

**Theorem (`mbp_mle_eq`):** For every field/commutative ring $\mathbb{F}$ and evaluation points $(r, s) \in \mathbb{F}^k \times \mathbb{F}^k$, the multilinear extension $\widetilde{f}(r, s) = \sum_{x, y \in \{0,1\}^k} \mathrm{eq}(r, x)\,\mathrm{eq}(s, y)\,f(x, y)$ equals:
$$\widetilde{f}(r, s) \;=\; u^\top \left( \prod_{t=0}^{k-1} \sum_{\alpha, \beta \in \{0,1\}} \mathrm{eq}_1(r_t, \alpha)\,\mathrm{eq}_1(s_t, \beta)\, M_t^{(\alpha, \beta)} \right) v$$
computable in at most $k \cdot w^2$ multiplications!

*Proof (4 lines in `AuroraCore`):*
1. On Boolean inputs $(r, s) = (x, y) \in \{0,1\}^{2k}$, $\mathrm{eq}_1(x_t, \alpha)\mathrm{eq}_1(y_t, \beta) = \delta_{\alpha, x_t}\delta_{\beta, y_t}$, so the RHS reduces identically to $f(x, y)$.
2. Matrix multiplication is bilinear, and because each coordinate pair $(r_t, s_t)$ appears in **only** factor $t$ (read-once!), the RHS is degree $\le 1$ (multilinear) in every variable $r_0, \dots, r_{k-1}, s_0, \dots, s_{k-1}$.
3. By uniqueness of multilinear extensions agreeing on $\{0,1\}^{2k}$, $\mathrm{RHS}(r, s) = \widetilde{f}(r, s)$ everywhere. $\square$

### 2.2 Every Layout & Uniformity Idiom in Our Codebase Is a Small-Width MBP

| Existing Idiom | MBP State Width $w$ | Construction |
|---|---|---|
| Segment lift / bit-fixing / `Stage.selAt` ($x < 2^v$) | $w = 1$ | Rank-1 product (`1×1` scalar matrices per bit) |
| Prefix / interval (`i < N`, `a ≤ i < b`, `prefix_eq`) | $w = 2$ (`a ≤ i < b`: $w = 3$) | Comparison state (`lt` / `eq`), exact match to `TensorZoda.prefixRobpW2` |
| Power-of-two stride (`off + i · 2^s` with aligned `off`) | $w = 1$ | Pure bit-shift / wire permutation! |
| **XOR-displacement lane bundle & bit-staged transpose** (`(x, r) ↦ (y, r ⊕ μ)`; `(i, c)` bit-swap $f = 2^k((i_k + c_k) \bmod 2)$) | **$w = 1$** | **`0` carry state (`1` mul/bit)!** Translation-equivariant over $\mathbb{F}_2^k$ (commutes directly with `Flock` AES-subspace skips $\Lambda_{128}$ and decomposes tile/batch matrix transposes into $O(\log d)$ width-1 `Identity`/`LinearWiring` stages without `PointerLink`, cf. `2612.03277` §5–§6.1)! |
| General affine stride (`y = off + i · stride`, `stride = c · 2^s`) | $w = c$ (`odd_part(stride)`) | LSB-first carry state $q \in \{0, \dots, c-1\}$ (`2q + c·i_t + off_t = 2q' + y_t`). For `stride = 3` (`384 = 3 · 128` in 12-block Keccak SLIR!), $w = 3$ ($9$ muls/bit)! |
| Binary-digit Jagged/Piece tiling (`Layout::tiled`, `Succinct.regions`) | $\sum_{\text{pieces}} w_p$ (or rank-1 per piece) | Block-diagonal sum of piece MBPs |
| In-word shifts & masks (`SlabShiftOp.rsm rot ash mask`) | $w = 1$ on fixed 6-bit word cube | $64 \times 64$ boolean bit-routing matrix ($k = 6$ bits) |
| Adjacency shift (`y = x + 1`, `AdjacentLinkCo`) | $w = 2$ | Carry bit $c \in \{0, 1\}$ |

### 2.3 Closure, Canonical Normal Form, and Exact Failure Boundaries (`Q3–Q4`)

- **Algebraic closure:** Closed under union/linear combination ($w_1 + w_2$), Hadamard/intersection product ($w_1 \cdot w_2$, Kronecker product of matrices), relational composition $\exists y.\; R_1(x, y) \wedge R_2(y, z)$ ($w_1 \cdot w_2$: $\sum_{\beta \in \{0,1\}} M_{1,t}^{(\alpha, \beta)} \otimes M_{2,t}^{(\beta, \gamma)}$), and bit projection.
- **Decidable Layout Equivalence in $O(k \cdot w^3)$ (Hankel / Schützenberger Minimization):**
  - Viewing a width-$w$ MBP over alphabet $\Sigma = \{0,1\}^2$ (or $\mathbb{F}$-weighted series) as a finite-state multiplicity automaton, forward-backward SVD/row-echelon **Schützenberger minimal realization** computes a unique canonical reduced MBP of minimal rank $w_{\min} \le w$ in $O(k \cdot w^3)$ field ops!
  - Two layouts are equivalent **iff** their canonical minimal MBPs have identical dimension and transition matrices up to the canonical pivot basis (`mbp_equiv_decidable`). Prover and receiver read the **exact same** MBP AST, making placement drift impossible by construction!
- **Explicit Failure Boundaries (Enforced by Type/Width Guard):**
  1. *Reversed bit order* (`bit_reverse(x) == y`): requires remembering $k/2$ bits ($w = 2^{k/2}$). All arithmetic/carry MBPs in `dwwn` standardize on **LSB-first** variable order.
  2. *Data-dependent `var × var` addressing*: not a static index map—typed as an effect port and discharged via **Link Rule 3 (PointerLink)** or **Rule 5 (Twist)** below!

---

## 3. Open Relations, Uniform Families, and Five Costed Link Discharges

An `Aff_M` program with chosen `↓⁺` cells and declared boundary ports denotes an **Open Relation** in a traced hypergraph category, closed under uniform families `for i < N. P(i)` whose port maps are MBP index terms.

Instead of `LoadedSlabCircuit::build_plan_in` copying every coprocessor port to and from a central `"words"` hub segment (`CopyFamily` bloat!), **a link between port bags $P_{\text{out}}$ and $Q_{\text{in}}$ over an MBP index relation $\Phi$ is an abstract bag/multiset equation** with **five registered discharge rules** in the proof-machine registry:

| Link Rule | Precondition on $\Phi$ | Committed Overhead | Protocol / Sum-Check Cost | Replaces in `dregg-winter-workshop` |
|---|---|---|---|---|
| **1. `Identity` (Zero-Copy Placement)** | $\Phi$ is an injective static MBP bijection and producer/consumer own disjoint placement | **`0` bits** | **`0` rounds** (ports share the exact same physical table cells; receiver composes $\Phi$ into the consumer's MBP!) | `SlabPlan` renamings, `KeccakInPlaceCo` ports-as-rows |
| **2. `LinearWiring` (Public Copy)** | $\Phi$ is any public static MBP relation (fan-out or cross-segment copy) | **`0` bits** | Folded directly into the global `LinearBatch` as one MBP weight term (`2b84d6cdd`, `0` extra sum-checks!) | `Wiring`, `WiringBlocks`, `CopyFamily` |
| **3. `Adjacent` (Static Shift)** | $\Phi$ relates lane $u$ to lane $u + s$ on one segment | **`0` bits** | 1 width-2 carry-MBP shift check (`6292166a9` grouped `AdjacentLinkCo`) | `AdjacentLinkCo`, `AlignedLinkCo`, `SemVm` `callNextW` |
| **4. `PointerLink` (Write-Once / Dynamic Lookup)** | Target is dynamic or many-to-1 read-only / activation dispatch (`SemVm` calls, `Shout` LUTs, arena `consRead`) | `1` block-strided chunked one-hot pointer per consecutive frame (`Hotwire` `ePrint 2026/3226`: 1 pointer per 13–25-word Keccak/`Umem` slice!) | Hotwire mirror check $e(r)e(1+r) = \pi_w(r)$ + degree-2 index/row sum-checks ($O(\log N)/|\mathbb{F}|$ error, $\le 5$-bit PoW, $-30\%$ committed elements; `SelfShoutCo` retired!) | `PointerLinkCo`, `Shout`, `SemVm` dynamic calls & sponges |
| **5. `Memory` (`Twist` Online vs `Offline` Multiset)** | Read-after-write mutable state (`rv_j = mem_j[a_j]`, `mem_{j+1} = mem_j[a_j := wv_j]`) | `Twist`: one-hot address digits + increments (`0` timestamps!); Sharded: `(preDict, postDict)` | `Twist` vectorized carry-port sum-checks (`shared.rs`) + `GigacircuitSparseRam` $O(|D_L|+|D_R|)$ rational tree cancellation across shards | `dsig-twist`, `MemCheck`, `GigacircuitSparseRam` |

### Static, Dynamic, and Hybrid Plans

A **Plan** is simply a composite open-relation graph:
- Where control flow is receiver-known (e.g. `rvlift` straight-line/loop segments), links discharge by **Rule 1 (`Identity`)** or **Rule 2 (`LinearWiring`)** with public MBP counts.
- Where control flow is prover-chosen (data-dependent branches/calls in `SemVm`), region activation counts $n_k$ are public (with $n_k = 0$ costing **zero** table bits!), dynamic edges discharge by **Rule 4 (`PointerLink`)** with strict fuel descent (`fuel_callee < fuel_caller`), and static inner loops inside a region still use **Rule 1 / Rule 3**—giving seamless static-skeleton / dynamic-leaf hybrid plans!
