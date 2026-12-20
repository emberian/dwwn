# 02 — Multi-Phase Graded Oracle Algebra, Straight-Line `RBR` Extraction, and Zero-Overhead Hiding

**Position in stack:** Core interactive-oracle-reduction, straight-line state-restoration extraction, zero-knowledge hiding, and QROM Fiat–Shamir metatheory (`L2b`). Mechanized in [`Aurora/Proof/PresSquares.lean`](../Aurora/Proof/PresSquares.lean) and `Aurora/Proof/FoldCore.lean` (`#verify_executable` / `#verify_soundness`-gated), closing `FlatCSound`'s uninhabited `RunCounted`/`hplan`/`hopen` gap and `T7Opening`'s `noncomputable` contagion.  
**Normative references:** [`ARCHITECTURE.md`](../ARCHITECTURE.md) · [Archaeology 18: Proof Cold-Water & External Reuse](../archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md)  
**Connects to:** [Foundations 01: Core Modes](../foundations/01-polarized-adjoint-core.md) · [Foundations 04: Double Category & Judges](../foundations/04-arrows-refinement-and-judges.md) · [01 — `Aff_M` & `MBP`s](01-aff-programs-and-index-mbps.md) · [03 — Multi-Algebra Backends](03-multi-algebra-backends.md) · [04 — Receivers & Chains](04-receivers-recursion-and-chains.md)

---

## 1. Two Closed Claim Forms, Gruen $g_1$-Omission, and Dao–Thaler SVO (`Aurora/Proof/{MBP, FoldCore}.lean`)

Rather than fragmenting claims across `Claim`, `claim_batch::Term`, `LinearFamily`, and `WordClaim`, **every** claim on committed or virtual phase tables $T_0, \dots, T_{P-1}$ in Aurora reduces to two closed judgmental forms over the Read-Once Scheduled `MBP` algebra ([Proof Machine 01 §2](01-aff-programs-and-index-mbps.md)):

1. **Linear Functional Claim (`LinClaim`):**
   $$\langle T_p,\, W \rangle \;=\; v \qquad \Big(\text{meaning } \sum_{x \in \{0,1\}^{n_p}} T_p(x)\, W(x) = v\Big)$$
   where $W$ is a scheduled `MBP` weight term over challenge ring $E$ (`evalMleFast2_eq_mle2`): point evaluations $\widetilde{T}_p(z) = v$ ($w = 1$ `eqBasis`), width-3 ragged segment projections (`jaggedIntervalMbp`), 64-lane packed-word bit gathers (`WordBitMap`), zero-byte `LinearWiring` pullbacks ($W^\top \alpha$), and sparse boundary mask-bank queries (`WordClaim`) are all instances of `LinClaim`.
2. **Stage Sum Claim (`StageClaim`) With Gruen & Dao–Thaler Accelerators (`Aurora.Proof.FoldCore`):**
   $$\sum_{x \in \{0,1\}^N} F\big(V_1(\sigma_1, x), \dots, V_d(\sigma_d, x)\big) \;=\; c$$
   where $F$ is a low-degree polynomial relation (`A · B - C`, `Hotwire` degree-3 mirror one-hot $\tilde{e}(r)\tilde{e}(1-r) - \pi_w(r)$, or `BitZ` forest step), each $\sigma_j$ is an `MBP` index map, and each $V_j$ is either a committed table $T_p$ or a virtual $\uparrow^-$ `Aff_M` expression (`Aurora.Meta.Stage`).
   - **Characteristic-2 Variable-Count Padding:** Families on $v_i < N$ variables enter the lockstep $N$-round sumcheck via width-1 zero-suffix selectors $\mathrm{sel}_{v_i}(x) = [x < 2^{v_i}] = \prod_{t=v_i}^{N-1}(1 - x_t)$ (avoiding multiplication by $2^{N-v_i} = 0$ in char 2).
   - **Gruen's $\mathrm{eq}(\tau, x)$-Factoring & $g_1$-Omission (`gruen_omit_g1_reconstruct_exact`):** Factors out $\widetilde{\mathrm{eq}}_N(\tau, \cdot)$ so round polynomials drop degree $d + 1 \to d$, reconstructs the linear coefficient $g_1$ algebraically from the previous round sum (`25–33%` smaller sumcheck calldata), and replaces $\sum_{v \in \{0,1\}^{n-i-1}} 1 = 2^{n-i-1} \equiv 0 \pmod 2$ with $\sum \widetilde{\mathrm{eq}} = 1$ (preventing characteristic-2 sumcheck rank collapse!).
   - **Dao–Thaler Small-Value Optimization (`daoThaler_svo_bucket_accum_eq`, `ePrint 2024/1038`, `2025/719`):** Accumulates small/Boolean witness evaluations into integer/base-field buckets across early sumcheck rounds $1..k_0$, performing **`0` extension-field witness multiplications** until table folding amortizes extension width.

---

## 2. Prefix-Causal `Recv` / `RbrGhost` & Straight-Line State-Restoration Extraction

In `dregg-winter-workshop`, `T7Opening` made `Ghost.live` return `Bool`, forcing `@decide (¬ FalseFor ...) (Classical.propDecidable _)` (`noncomputable` contagion across the receiver stack), while legacy receivers proved whole-tuple counts instead of round-by-round `flip_bound`s.

Aurora cleanly separates executable protocol receivers (`L` / `M_s`, `#verify_executable` with `0 Classical.choice`) from `Prop`-valued round-by-round extraction certificates (`G`, `#verify_soundness`) in [`Aurora/Proof/PresSquares.lean`](../Aurora/Proof/PresSquares.lean) and `Aurora/Proof/FoldCore.lean`:

```lean
-- Computable public-coin receiver in L / M_s (0 ghost fields, 0 Classical.choice, zero-GC compilable)
structure Recv (Coin Msg A B : Type) where
  N   : Nat
  run : A → List (Msg × Coin) → Option B

-- Ghost-mode prefix-causal RBR soundness & straight-line witness extractor in G
structure RbrGhost {Coin Msg : Type} [DecidableEq Coin]
    (P Q : PresObj) (r : Recv Coin Msg P.Stmt Q.Stmt) where
  Live        : P.Stmt → List (Msg × Coin) → Prop
  badCard     : Nat → Nat
  doomed_init : ∀ a : P.Stmt, ¬ P.Meaning a → ¬ Live a []
  accept_live : ∀ (a : P.Stmt) (tr : List (Msg × Coin)) (b : Q.Stmt),
                  tr.length = r.N → r.run a tr = some b → Q.Meaning b → Live a tr
  flip_bound  : ∀ (a : P.Stmt) (pref : List (Msg × Coin)) (m : Msg),
                  pref.length < r.N → ¬ Live a pref →
                  ∀ (L : List Coin), ListNodup L →
                    (∀ c ∈ L, ¬¬ Live a (pref ++ [(m, c)])) → L.length ≤ badCard pref.length
  pullWit     : ∀ (a : P.Stmt) (tr : List (Msg × Coin)) (b : Q.Stmt),
                  r.run a tr = some b → Q.Wit b → P.Wit a
```

### 2.1 Straight-Line Composition, State Restoration, & Decoding-Regime Laws

1. **Straight-Line State-Restoration Bound (`Aurora.Proof.FoldCore.rbrTree_accept_count_le`, `0` Rewinding):**
   - Across any adaptive state-restoration search tree of $Q$ oracle/restoration queries and $T$ transcript steps with per-round bad-challenge budget $B$ ($B_{\text{step}}$), `rbrTree_accept_count_le` bounds false-statement acceptances constructively by **`≤ Q * B + T * B_step`**—with **`0` prover rewinding**, making every Aurora reduction unconditionally **QROM-safe and UC-composable** (in sharp contrast to `SuperNeo`'s $76^D$ CWSS rewinding + $\sqrt{\varepsilon}$ Jensen loss and `Akita`'s $2^{42.6}$-tree rewinding, both retired from the core TCB per [`archaeology/18` §§2.1–2.3](../archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md)).
2. **`ℙres` Square Re-Indexing & Horizontal Trivial Target (`Aurora.Proof.PresSquares`):**
   - `pullWit_comp` composes straight-line witness extractors across `Recv.comp`; `RbrGhost.reindex_sound` and `reindex_grade_eq` transport reductions across vertical statement/witness refinements `VerticalArrow P' P` with zero round or `badCard` loss; and `no_vertical_weak_terminal` proves that terminal Fiat–Shamir opening discharges into the **horizontally** trivial presentation `trivialTargetPres` (`ℐ_⊤`).
3. **Cross-Regime `MappedSumcheck` (`Aurora.Proof.FoldCore.mapped_flip_bound_exact`):**
   - When a sumcheck or `bridgeCut` draws transcript challenges from $C$ (e.g., $\mathrm{GF}(2^{192})$) projected via $\varphi : C \to R'$ (e.g., $\mathbb{F}_q$ with $q = 2^{176}-233$ in Slot-First `BitZ` v4) of maximum fiber size $F = \max_y |\varphi^{-1}(y)|$, `mapped_flip_bound_exact` scales `badCard` by $F$ exactly (`2^{17}` fiber bound `@GF(2^192)`).
4. **Multi-Phase `JointOpening`, `[CWYZ26]` Affine Combiner, & the Decoding-Regime Firewall:**
   - Phase $0$ commits primary witness/storage codewords $T_0$; subsequent phases commit adaptive tables $T_1$ (`BitZ` v4 partial-sum carries, `CoReceipt` partner shares). Rather than opening small auxiliary tables as independent WHIR/BaseFold oracles (which added `+164,252 B` / `+72%` proof bloat in [`archaeology/18` Trap 5](../archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md)) or batching $1,024$ claims with powers of a single coin $\eta$ (which triggers `FieldWidth.narrow_fields_fail` in Trap 6.4), Aurora uses independent claim-batching coins, **staggered BaseFold entry** at level $N - v$, and the **`[CWYZ26]` affine combiner** $w_{\alpha,\beta}(x) = f(x) + (\alpha + \beta x) g(x)$ (`Aurora.Proof.FoldCore`, `Verified-zkEVM/ArkLib` `AffineCombiner/Folding.lean`) + 2-round DEEP OOD pinning (`ePrint 2026/3053`), eliminating `[BCHKS25]`'s `+3.5 b/level` scalar WHIR fold bleed and clearing **`168b` provable RBR soundness on `GF(2^192)`**.
   - **Hard Decoding-Regime Firewall (`[BCHKS25]` `2025/2055`, `[DKTZ26]` `2026/2424` verified in Lean 4 on `ArkLib`, `SoK 2026/1367`):** Because beyond-Johnson proximity gaps fail catastrophically on binary additive $\mathbb{F}_2$-subspace domains (`< 30b` on Binius64's $V_{27}$, `≤ 20–27b` on sparse additive domains) and `ChaiFan` (`2026/858`) requires strictly more queries than plain Unique Decoding (`Trap 6.3`), Aurora locks all codeword PCS schedules strictly to **`.uniqueDecoding`** or **`.provenJohnson`** (`[DKT26]` `johnson_lineMCA_probability`).
5. **Compile-Time Fiat–Shamir Ordering & Length Hygiene:**
   -Judgmental `phase : Nat` typing in `Aurora.Core.ModesAndGrades` and lexical challenge scoping ensure challenges $(\lambda, \lambda_2)$ cannot be squeezed ahead of prover shares `rv` (statically ruling out `PointerLinkSound.rust_order_attack`, [`archaeology/18` Trap 1](../archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md)) and enforce exact fixed-length transcript decoding (`ChkT`).

---

## 3. Zero-Overhead Hiding: Why `IronSpartan` Was Retired for `SealC` + `OpeningShipped` + Hilbert-90

### 3.1 Cold-Water Audit of `IronSpartan + Batched ZK BaseFold` (`archaeology/18` §2.5)

Primary inspection of the November 2026 `Binius64` Blueprint (§§6–7, pp. 37–48) in [`archaeology/18` §2.5](../archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md) retired `IronSpartan` from Aurora's design:
- **Not Unmasked Inside:** `IronSpartan` (§7.1, §7.3) still precommits OTP keys $z_{\mathrm{pre}}$ to encrypt every inner prover message and terminal query target—then builds an **outer R1CS ($2^{11}..2^{14}$ rows)**, commits $z_{\mathrm{wit}}$ plus a Libra mask oracle $\pi_g$, runs a Gruen-Libra outer sumcheck, **doubles every masked codeword to `2.0×` width (`Batched ZK BaseFold`, `+45–125 KB` proof bytes)**, and leaves **Lemma 7.2 (Pad independence) unproved**.
- **Where Recursion Bloat Actually Came From (`archaeology/18` Trap 4):** Profiling the `33.17M`-word recursive step in `fp-pcs.md` showed `52.2%` (`17.33M` words) came from re-verifying `29,335` hiding-bank `SealC` mask slots inside *intermediate* recursive steps that never crossed a trust boundary!

### 3.2 Aurora's Normative Boundary-Only Hiding Spine (`Aurora/Proof/{FoldCore, PresSquares}.lean`)

Aurora achieves exact statistical zero-knowledge with **`< 10%` prover overhead**, **`0` outer R1CS**, and **`0` inner recursion mask banks** by combining four mechanized mechanisms:

1. **Transparent Intermediate Recursion (`Plain`, `0` Inner Blinding Banks):**
   - All internal folding, shard aggregation, and intermediate `CycleSound` / `SemVm` recursion steps execute under the transparent handler `Plain` (`Val = E`, **`0` `PadSlot`s**). Zero-knowledge hiding is engaged **strictly at external disclosure or cross-principal `CoReceipt` boundaries**.
2. **`SealC` Two-Equation Blinded Product Check (`Aurora.Proof.FoldCore.sealC_two_eq_product_sound`):**
   - At a privacy boundary, the marked verifier algebraic core (`VOp`) interprets over `Hid<E> = Aff_E(PadSlot)` (`c + Σ_s coef_s · bank[s]`): `recv` absorbs `sent = m + bank[s]`, `assertZero` records one sparse linear mask query, and every product `mul(a, b)` of two non-public `Hid<E>` values consumes 3 pad slots `(s_w, s_α, s_t)` checked by **2 linear QuickSilver equations**:
     $$z \;=\; e \cdot a + \alpha \qquad\land\qquad z \cdot b \;=\; e \cdot w + t$$
     (`sealC_two_eq_product_sound`: soundness error $1/|E|$, opened $z$ exact uniform, **`0` outer R1CS matrices, `0` $z_{\mathrm{wit}}/\pi_g$ trees, and `0` outer sumchecks**), folded by `SealC.fold` into **one `WordClaim`** on the mask bank.
3. **Characteristic-2 Frigo–Shelat Hilbert-90 1-Square Mask Collapse (`Aurora.Proof.FoldCore.hilbert90_char2_one_square_collapse`):**
   - Dual-basis trace bit-packing (`ePrint 2026/2770`) combines with additive Hilbert's Theorem 90 in characteristic 2 ($\mathrm{Tr}(x) = 0 \iff x = z^2 + z$): batching packed bit-linear masks with squared challenges $\delta_k^2$ satisfies
     $$\sum_k \delta_k^2 (z_k^2 + z_k) \;=\; \Big(\sum_k \delta_k z_k\Big)^2 + \sum_k \delta_k^2 z_k,$$
     collapsing **all** packed bit-switch blinding checks into **`0` inner sumcheck rounds and `1` `SealC` square check** (vs. $m^2 = 36,864$ unpacked bit-blinding constraints).
4. **Single-Codeword `OpeningShipped` (`UniformPlan`) (`1.14–1.25×` Involutive Shift, `0` TV Defect, `0` Retry-Timing Leak):**
   - Embeds the `Hid<E>` mask bank, $J = 16$ uniform rows, and $2^{\text{pad\_bits}}$ disjoint coset pads inside **one single codeword** (`1.14–1.25×` width vs. `Batched ZK BaseFold`'s `2.0×` double codeword), enforcing `pad_null = 2^{pad_bits} - queries ≥ 5` (blocking Trap 7's left-kernel witness-coupling leak and replacing `VEIL` Example 2.21's `bias = 1` printed weights with $((1-r)\mathrm{eq}(x,z), r)$ for $r \neq 0$).
   - Because general-position rank checks inspect **public coins alone** (zero witness reads $\implies$ **`0` retry-timing side-channel**, `< 10 \cdot 2^{-256}` retry rate at $J = 16$) and char-2 affine pad translation is a strict involution, the commitment opening achieves **exact `0` total-variation defect**, composing across multi-stage reductions via `Aurora.Proof.PresSquares.hvzk_comp_defect_add` (`PadsDisjoint`). Prime-field `WhirZk` implements the identical `MaskedOpening` linear-fiber interface over unified $p_{61}$.

---

## 4. Terminal QROM Fiat–Shamir, Digest-Width Law, & Three Closing Bridges

Aurora discharges non-interactive ROM and QROM extraction on top of `Qsag/Oracle/`'s constructive foundations (`FiatShamir.lean`, `PrefixMerkleExtraction.lean`, `SpongeTwoWayIndifferentiability.lean`, `Qrom.lean`):

1. **Salted Digest-Width QROM Law ([`archaeology/18` Trap 5](../archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md)):**
   - Under `[CDHZ25]` salted-Merkle QROM state restoration (`merkle_term = digest_bits - 12.640 - 3 log_2 Q - 0.023`), `Qrom128` / `Qrom148` at $Q = 2^{64}$ quantum queries uses **`384–400`-bit (`48–50 B`) salted digests** with `GF(2^320)` challenges (`264.4` RBR bits $\implies$ `128.08` proven QROM bits), whereas `32 B` `Keccak-256` + `GF(2^192)` serves `Everyday80` ($Q = 2^{40}$ QROM / $2^{64}$ classical) and Ethereum L1 native-hash profiles (never overclaiming $Q = 2^{64}$ QROM on 256-bit hashes, which `[CDHZ25]` caps at `51.34` bits).
2. **Three Explicit Closing Bridges (`Qsag/Oracle` $\to$ `RbrFiatShamir`):**
   - *(B1) State Restoration $\to$ Oracle-Squeezed Fiat–Shamir:* links `rbrTree_accept_count_le` (`SrScheduleTree`) to challenges squeezed directly from the random/quantum-random transcript oracle;
   - *(B2) Multi-Round Word-Duplex Two-Way Indifferentiability:* lifts `SpongeTwoWayIndifferentiability` to multi-round `TurboSHAKE256` / `KECCAK256` word duplexing under forward and inverse permutation queries;
   - *(B3) Oracle-Derived-Challenge Merkle Extraction:* couples `PrefixMerkleExtraction` with `(B1–B2)` so straight-line `extract0` composes with `RbrGhost.pullWit` across `CycleSound` and `CoReceipt` trees.
