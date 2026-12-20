# 02 — Multi-Phase Graded Oracle Algebra, Hiding, and QROM Fiat–Shamir

**Position in stack:** Core interactive-oracle-reduction, zero-knowledge hiding, and non-interactive extraction metatheory (`L2b`). Closes `FlatCSound`'s uninhabited `RunCounted`/`hplan`/`hopen` gap (`f8152c174`), `T7Opening`'s `noncomputable` contagion, and December 2026 Metatheory Questions Q9 & Q12.  
**Connects to:** [Foundations 01: Core Modes](../foundations/01-polarized-adjoint-core.md) · [Foundations 04: Double Category](../foundations/04-arrows-refinement-and-judges.md) · [01 — Aff_M & MBPs](01-aff-programs-and-index-mbps.md) · [03 — Multi-Algebra Backends](03-multi-algebra-backends.md) · [Archaeology 17 — Dec-2026 SOTA Proof Synthesis](../archaeology/17-dec2026-sota-proof-systems-synthesis.md)

---

## 1. One Claim Normal Form and Multi-Phase Oracle Contexts

In `dregg-winter-workshop`, claims fragmented into four types (`Claim`, `claim_batch::Term`, `LinearFamily`, and `WordClaim`), while `T1Fine.lean` discovered a clean 4-constructor closed grammar (`eval`, `sum`, `sumAt`, `rlc`).

In `dwwn`, **every** claim on committed or virtual phase tables $T_0, \dots, T_{P-1}$ reduces to two closed judgmental forms over the MBP index algebra:

1. **Linear Functional Claim (`LinClaim`):**
   $$\langle T_p,\, W \rangle \;=\; v \qquad \Big(\text{meaning } \sum_{x \in \{0,1\}^{n_p}} T_p(x)\, W(x) = v\Big)$$
   where $W$ is an `MBP` index-weight term over challenge ring $E$:
   - *Point evaluation* $\widetilde{T}_p(z) = v$ is the width-1 MBP $W(x) = \mathrm{eq}(z, x)$.
   - *Tiled piece claim* (`Layout::terms`), *64-lane bit projection* (`claim_batch::Term`), *general strided/copy family* (`LinearFamily` / `LinearWiring`), and *sparse mask-bank word claim* (`WordClaim`) are all just different `MBP` terms $W$!
2. **Stage Sum Claim (`StageClaim`):**
   $$\sum_{x \in \{0,1\}^N} F\big(V_1(\sigma_1, x), \dots, V_d(\sigma_d, x)\big) \;=\; c$$
   where $F$ is a low-degree polynomial expression (`A · B - C`, mirror one-hot, fraction-tree `D1b` step, or Frobenius product), each $\sigma_j$ is an `MBP` index map, and each $V_j$ is either a committed table $T_p$ or a **virtual table** (`↑⁻` `Aff_M` expression over committed tables).
   - **Heterogeneous variable counts in characteristic 2 (`Dsig.Spine.Stage`):** A family on $v_i < N$ variables enters the lockstep $N$-round sum-check via the width-1 zero-suffix MBP selector $\mathrm{sel}_{v_i}(x) = [x < 2^{v_i}] = \prod_{t=v_i}^{N-1}(1 - x_t)$ (avoiding multiplication by $2^{N-v_i} = 0$ in char 2!).

---

## 2. `Prop`-Live `SplitRed`: Why `T7Opening` Went `noncomputable` and How `G` Fixes It

In `dregg-winter-workshop`, two partial reduction frameworks existed independently:
- `Dsig.Spine.IntMulSound.Red` (+ `Firstclass.Split` / `T7Opening.lean`): clean compositional combinators (`comp`, `frame`, `step`, `adapt`, `lift_sound`), **but** `Ghost.live` returned `Bool`, forcing `T7Opening.openGhost` to use `@decide (¬ FalseFor ...) (Classical.propDecidable _)` (`noncomputable`!). Worse, older receivers (`WordRowsCRunSound`, `WiringCRunSound`) proved whole-tuple counts (`tuples S N`) instead of round-by-round `flip` bounds, leaving `FlatCSound.RunCounted` uninstantiated!
- `Qsag.Oracle.FiatShamir` (`PublicCoinIop` + `RbrStateFunction`): **already solved** both heterogeneous per-round `challengeCard r` and `0 Classical.choice` via a **`Prop`-valued** `Live : Stmt → Prefix → Prop` with constructive `Nodup`-list pigeonhole bounds, proving adaptive `SrScheduleTree` state-restoration soundness!

`dwwn` merges them directly along the $L < M_0 < G$ mode boundary:

```
-- Lives in M_0 -> L (100% executable, runtime-free compilable, zero Ghost fields!)
structure Recv (Coins : RoundSched) (Msg StmtIn StmtOut : Type[L]) where
  run : StmtIn → Transcript Coins Msg → Option StmtOut

-- Lives in G (Ghost mode: Prop-valued Live, zero runtime footprint, 0 Classical.choice!)
structure RbrGhost {Coins Msg A B} (r : Recv Coins Msg A B)
    (inA : A → Prop[G]) (outB : B → Prop[G]) where
  Live     : A → Prefix Coins Msg → Prop[G]
  badCard  : (i : Fin r.N) → Nat
  start    : ∀ a, ¬ inA a → ¬ Live a .nil
  finish   : ∀ a tr, (∃ b, r.run a tr = some b ∧ outB b) → Live a tr.toPrefix
  flip     : ∀ a (i : Fin r.N) (pref : PrefixAt i) (m : Msg i),
               ¬ Live a pref →
               ∀ (L : List (Coins.Elem i)), L.Nodup →
                 (∀ c ∈ L, ¬¬ Live a (pref.snoc m c)) → L.length ≤ badCard i
```

### Why Every Protocol Step Composes Without Friction

1. **Sequential, parallel, and list-decoding composition (`comp_sound`, `frame_sound`, `any_sound`):**
   - If the commitment decodes to a finite `[CWYZ26]` Johnson list $\mathcal{L}(w)$ of size $\le \ell$ (living purely in $G$!), `any_sound` lifts per-member soundness to *"some $P \in \mathcal{L}(w)$ satisfies all claims"* by multiplying intermediate round `badCard`s by $\ell$, then composing with `openRecv` (`deriv_then_open`)!
2. **Cross-Ring `MappedSumcheck` (`Dsig.Spine.MappedSumcheck` + `IntMulBitzLift`):**
   - When a front-end sum-check runs over $\mathbb{Z}/q$ (like `IntMulBitzChain` v4) or $\mathcal{A}_{\mathrm{Cyclo}}(m, H, Q, \kappa)$ while the shared transcript draws coins from $C = \mathrm{GF}(2^{320})$ or $\mathrm{GF}(2^{192})$ mapped via $\varphi : C \to \mathbb{F}_q$ with maximum fiber cardinality $F = \max_y |\varphi^{-1}(y)|$, `lift_sound` scales `badCard(i)` by $F$ automatically!
3. **Multi-Phase `JointOpening` (`Dsig.Spine.JointOpening`):**
   - Phase $0$ commits the primary witness table $T_0$; after challenges $r^{(0)}$, Phase $1$ commits adaptive auxiliary tables $T_1$ (e.g., `BitZ` v4 partial-sum carries, lookup multiplicities, or offline `CoReceipt` partner tables!).
   - After the final phase root is absorbed, `[CWYZ26]` **affine-combiner** batching coins $(\alpha, \beta)$ combine the codewords $w_{\alpha,\beta}(x) = f(x) + (\alpha + \beta x) g(x)$ (`ePrint 2026/2863` + `[DKT26]` Thm 4.4 + `DEEP Revisited` `ePrint 2026/3053` 2-round OOD pinning, eliminating the $+3.5\text{ b/level}$ `[BCHKS25]` fold bleed to reach **160-bit provable RBR soundness on `GF(2^192)`** and pinning a unique list element across multi-point openings to block `ListFold` malformed-commitment switching!), with smaller tables $2^v < 2^N$ joining via **staggered BaseFold entry** at fold level $N - v$!
   - Under `[CWYZ26]` Mutual Correlated Agreement on `MsgEq k`—enforced **strictly at proven Johnson list-decoding ($\delta < 1 - \sqrt{\rho}$ on RS / additive-RS LCH codes) or unique-decoding ($\delta < (1-\rho)/2$ on general linear codes) bounds per `SoK: Hash-Based PCS` (`ePrint 2026/1367`, banning the up-to-capacity MCA conjectures disproved over large fields in late 2025!)**—and paired automatically in `Aurora.Choreo` / `Aurora.Rewrite` with **Gruen's $\mathrm{eq}(\tau, x)$-factoring** (degree $d+1 \to d$, cutting sumcheck calldata $25\text{–}33\%$) and **Dao–Thaler Small-Value Sumcheck Optimization (`ePrint 2024/1038`, `2025/719`, `0` extension-field witness muls across rounds $1..k_0$)**, **one single terminal opening** discharges all phases simultaneously via the phased `L_SkewRig` receiver synthesized automatically by `AuroraChoreo` `freezeCutDA`!
4. **Causal Coin-Wire Acyclicity (`Tr_S` in Spatial `Δ` + `Coin_S` Support Cones) & `Selvage` Anti-Vacuity Laws:**
   - Rather than maintaining three separate causality mechanisms, prefix-indexed `Live` (`Aurora.Proof.PresSquares.RbrGhost`), causal coin support cones (`Coin_S`), and hole scoping (`no_foresight`) emerge as **three projections of one `AuroraChoreo` lexical scoping invariant** ([Archaeology 13 §3](../archaeology/13-choreographic-epp-and-late2026-zk-frontier.md)): prover private state is a type index, and every `challenge` binds its coin solely inside its continuation scope! Drawing `PointerLink`'s $(\lambda, \lambda_2)$ before absorbing `(access_k, rv_k)` (`PointerLinkSound.rust_order_attack`) fails `id_sh ∈ S` at compile time, while existing `IntMulSound` strategy-based `Red` proofs port cleanly via one per-primitive `causal` lemma.
   - Incorporating `minidregg` `Selvage` `D-0006` and `Dregg2/Metatheory/FOLArithmetizationCounterexamples` ([Archaeology 06 §2.4, §3.3](../archaeology/06-breadstuffs-minidregg-svenvs-and-provers.md)): proximity premises enforce Cramer's per-line quotient-degree bound $\deg(Q_x) \le b_Z - a_Z$ (blocking the $\mathbb{F}_5$ $A = 1 + XZ$ refutation of unfixed BCIKS rev.1), Merkle commitments use trace-scoped collision extraction `RawMerklePcs` (never empty unconditional `MerklePcs`), and zero-means-true sum/product FOL arithmetizations (`a + b` / `a * b` without `NoWrapEvidence` or RLC separation) are banned!

---

## 3. Zero-Knowledge Without Inner-Wire Bloat: `IronSpartan` Outer ZK + Boundary `Hid<E>` / Hilbert-90 Bit-Packing

Auditing `dregg-winter-workshop`'s `VEIL Hid<E>` recorder against the **November 2026 `Binius64` Blueprint (§§6–7)** and **Frigo–Shelat `Sumcheck Bit Packing` (`ePrint 2026/2770`)** ([Archaeology 17 §3.3](../archaeology/17-dec2026-sota-proof-systems-synthesis.md)) reveals two complementary zero-knowledge regimes—retiring `dww`'s 29,335-slot inner-wire mask bank (`17.33M` recursion words!) as a default:

### 3.0 Primary SOTA Regime: Unmasked Bulk Inner Sumcheck + `IronSpartan` / `ZK-WHIR` Outer Composition
- Naive `Libra` sumcheck masking fails in characteristic 2 (`Binius64` §6.3.1), while masking every inner sumcheck message and product (`VEIL`) inflates committed mask banks across recursion.
- **Default `Aurora` ZK Compilation:** Run the bulk inner `Binius64` / `CCS` / `SuperNeo` / `Small-Space` sum-checks **100% unmasked (`0` inner `PadSlot`s!)**, reducing the statement to its succinct outer evaluation / R1CS verification relation, and wrap **only that succinct outer relation** in **`IronSpartan` (`Binius64` §6, dummy-constraint masking + ZK-MLE check)** or **`ZK-WHIR` / `ZK-BaseFold`**!

### 3.1 Boundary-Cut & Streaming Handler: `Hid<E>` + Frigo–Shelat Hilbert-90 1-Square Packing
Where two mutually distrusting principals exchange a half-turn boundary directly (`CoReceipt` / `StreamingVole`), `Aurora`'s algebraic sublanguage (`VOp`) interprets over `Hid<E> = Aff_E(PadSlot)` with **Frigo–Shelat Hilbert-90 trace bit-packing** (`ePrint 2026/2770`: $\mathrm{Tr}(x)=0 \iff x = t^2 + t$ batched by $\delta_k^2$ into **1 single square check $r^2$** instead of $m^2 = 36,864$ constraints):

Every stage receiver in `dwwn` is an `L` program whose verifier arithmetic uses ring operations `add`, public `scale`, `mul`, `recv`, `draw`, and `assertZero`:
- **Transparent Handler (`Plain`):** `Val = E`, `recv` reads clear proof scalars, `mul` multiplies in `E`, `assertZero(x)` checks `x == 0`.
- **Hiding Handler (`VEIL / Hid<E>`):** `Val = Aff_E(PadSlot)` (`c + Σ_s coef_s · bank[s]`):
  - `recv` absorbs `sent = m + bank[s]` and returns `Hid::padded(sent, s)` (`+1` to `sends` coeffect grade);
  - `mul(a, b)` on two non-public `Hid` values consumes 3 pad slots `(s_w, s_α, s_t)` (`+1` to `products` coeffect grade) and emits `SealC`'s 2 QuickSilver line-point equations (`e·a + α = z` and `z·b = e·W + T`, sound up to `1 / |E|`, opened `z` exact uniform!);
  - `assertZero(x)` appends one sparse linear query `Σ_s coef_s · bank[s] = c`;
  - `SealC.fold` batches all recorded queries by $\lambda^i$ into **one `WordClaim`** on the mask bank!
- **Universal Reduction Theorem (`FlatCHidModel.verify_hid_spec` generalized to any `Deriv`):**
  - By functoriality of `Aff_E(PadSlot)` (`Hid.eval_add`, `Hid.eval_smul`, `Hid.query_iff`), acceptance of the hiding receiver + satisfaction of the folded bank `WordClaim` implies acceptance of the transparent receiver on the clear values `sent + bank[s]` (up to $(n_{\text{queries}} - 1 + n_{\text{products}}) / |E|$), while **Frigo–Shelat dual-basis trace bit-packing + Hilbert's Theorem 90 in char 2** (`ePrint 2026/2770`: $\mathrm{Tr}(x) = 0 \iff x = t^2 + t$ batched by squared challenges $\delta_k^2$ so $\sum_k \delta_k^2(t_k^2 + t_k) = (\sum_k \delta_k t_k)^2 + \sum_k \delta_k^2 t_k = r^2 + \dots$) collapses **all** packed bit-linear blinding masks into **0 inner sumcheck rounds and 1 single `SealC` QuickSilver square check ($r^2$)** instead of $Binius64$'s $m^2 = 36,864$ constraints, and `AuroraProb`'s `pprob_wander` discharges whole-proof HVZK in 5 lines ([Archaeology 12 §2.4](../archaeology/12-probabilistic-bunched-logic-and-owl-crypto.md))!

### 3.2 Commitment Half: The Linear-Fiber Bijection Interface

What remains after the transcript reduction is solely that **the commitment opening of `(table_claim, bank_word_claim)` leaks zero bits beyond those two linear functionals**:

- **Binary Coset BaseFold (`ZKU1` `OpeningShipped.gf64_shipped_maskedKer` + `UniformZkWholeProofHvzk`):**
  - Single table holds data pieces, the `Hid<E>` mask bank, per-row coset pad blocks (`2^{pad_bits}` words interpolating stage-0 opened fibers `H1` unconditionally on the coset!), and `J = 16` uniform rows (`V(w) e_v(w)` vanishing on opened fibers, spanning stage-1 `S` via `RowRank` `H2`, syzygies `LR` via `general_position` `H3`, and all 5 `GF(2^64)` limbs of the `BinExt` claim-batch coupling via `pad_null = 2^{pad_bits} - queries ≥ 5` `H4`!).
  - Yields an involutive characteristic-2 affine shift $\varphi_{w_0, w_1}$ on `(pad ∪ row)` with **exact `0` `pRHL` total-variation distance and `0` general-position retry-timing leak**!
- **Prime WHIR (`WhirZk`) & Parametric `LatticeFoldZk(m, H, Q, κ)`:**
  - Implement the exact same `MaskedOpening` interface over unified $p_{61}$ (eliminating `Phi71LnpLiteZk`'s historical $M_{61}$-vs-$p_{61}$ prime mismatch) via `tree_nonce` + per-leaf salts + blinding variable `(z, 0)` + mask claim $\mu$, or bimodal rejection sampling / `AuroraProb` smudging drowning.

---

## 4. Terminal QROM Fiat–Shamir & Straight-Line Extraction (`Qsag/Oracle` Weld & Three Closing Bridges)

To discharge `OpeningFs.RbrFiatShamir` end-to-end without leaving an unproved monolith, `dwwn` builds directly on `Qsag/Oracle/`'s constructive foundations and defines the exact three closing bridge theorems:

1. **Existing `Qsag/Oracle` Ingredients (`0` unverified axioms):**
   - *RBR $\to$ Interactive State-Restoration Soundness (`Qsag/Oracle/FiatShamir.lean`):* Proved for heterogeneous per-round `challengeCard r` via `ofBoolState` / `RbrStateFunction`.
   - *Pre-Challenge Merkle Extraction & Two-Way Sponge Indifferentiability (`PrefixMerkleExtraction.lean`, `SpongeTwoWayIndifferentiability.lean`, `Qrom.lean`):* Proved for fixed-challenge classical logs, single-path two-way random permutations (`K(K+1)/C`), `ClassicalQueryAddresses` quantum lifting, and exact rational `[CDHZ25]` bound definitions.
2. **Three Explicit Closing Bridges in `Aurora.Proof.FiatShamir`:**
   - *(B1) State Restoration $\to$ Oracle-Squeezed Fiat–Shamir:* BCS/ArkLib ROM & `[CDHZ25]` QROM reduction from `SrScheduleTree` to challenges squeezed directly from the transcript oracle;
   - *(B2) Multi-Round Word-Duplex Two-Way Indifferentiability:* Extending `SpongeTwoWayIndifferentiability` from single absorb-then-squeeze paths to our multi-round `TurboSHAKE256` / `KECCAK256` word duplex under forward + inverse permutation queries;
   - *(B3) Oracle-Derived-Challenge Merkle Extraction:* Coupling `PrefixMerkleExtraction` with `(B1–B2)` so straight-line `extract0` composes with `RbrGhost.pullWit` across recursive `DagPcd` / `CycleSound` trees.
