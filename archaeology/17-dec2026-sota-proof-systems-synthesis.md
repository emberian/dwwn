> **Historical Research & Design-Archaeology Log (`archaeology/01..17`):** This document preserves primary-source research and design-archaeology notes from Aurora's architectural synthesis. Where any proof-system selection, core calculus signature, or OS boundary differs from the finalized specification, [`ARCHITECTURE.md`](../ARCHITECTURE.md) and [`archaeology/18-proof-coldwater-dww-tricks-and-external-specs.md`](18-proof-coldwater-dww-tricks-and-external-specs.md) are normative. In particular, `SuperNeo`, `LaBinius`/`LaBRADOR`, `IronSpartan` double-masking, and `LogUp*` were retired from Aurora's normative TCB by [`archaeology/18`](18-proof-coldwater-dww-tricks-and-external-specs.md)'s primary-source QROM and benchmark audit.

# 17 — Retiring Legacy Workshop Proof Warts: The Late-2025 / December-2026 SOTA Proof-System Synthesis

**Position in stack:** Primary-source cryptographic proof-system audit & architectural upgrade (`L2a`–`L2d`). Audits every legacy `dregg-winter-workshop` proof mechanism against the peer-reviewed and late-2026 ePrint/arXiv SOTA (`SuperNeo`, `LaBinius`, `Binius64` + `IronSpartan`, `WHIR` / `LiftWHIR`, `SoK: Hash-Based PCS`, `Twist & Shout` + `LogUp*` pushforwards, `Small-Space Jolt`, `Gruen` skip, and `Dao–Thaler` Small-Value Sumcheck), ensuring `Aurora`'s proof machine specifies the frontier rather than freezing first-generation workshop prototypes.  
**Connects to:** [Proof Machine 01: `Aff_M` & `MBP`s](../proof-machine/01-aff-programs-and-index-mbps.md) · [Proof Machine 02: Oracle Algebra & Outer ZK](../proof-machine/02-oracle-algebra-and-hiding.md) · [Proof Machine 03: Multi-Algebra Backends & PCS](../proof-machine/03-multi-algebra-backends.md) · [Proof Machine 04: Receivers, Folding & Chains](../proof-machine/04-receivers-recursion-and-chains.md) · [Archaeology 13: `AuroraChoreo` EPP](13-choreographic-epp-and-late2026-zk-frontier.md) · [Archaeology 15: `< 1.5×` Forward-Folded MoE `zkML`](15-formal-hw-codesign-and-sub15x-moe-zkml.md) · [Archaeology 16: Spec Review Reconciliation](16-spec-review-reconciliation-and-semantics-first-architecture.md)

> **Design Principle (`2026-12-20`):**
> *"also i hope we didn't just reuse our somewhat-shitty old proof systems directly from dww, as specs? we should be drawing inspiration from it but also from the SOTA and what everyone else does. heh."* — Ember (`2026-12-20`)

---

## 1. Honest Diagnosis: Seven Places Where `dregg-winter-workshop` Was Behind the Late-2026 SOTA

In `dregg-winter-workshop`, several proof-system layers were built under extreme deadline pressure before or independently of 2025–2026 breakthroughs. Treating those prototypes as `dwwn`'s normative specification would lock in seven concrete sub-optimalities:

| Legacy `dww` Mechanism | Why It Was Sub-Optimal ("Workshop Prototype Baggage") | Late-2025 / Dec-2026 External SOTA Replacement in `dwwn` |
|---|---|---|
| **1. Ring-Sumcheck `LatticeFold` (`OuterLab` / `PikkuFold`) & Brute-Force Hash Recursion (`CycleSound` `33.17M` words)** | `LatticeFold` (`ePrint 2024/257`, `LatticeFold+` `2025/247`) embeds field vectors via NTT (destroying small norms so 1-bit witnesses pay 64-bit commitment cost!), runs sum-check over cyclotomic rings (`10–100×` slower than small-field sumcheck: `213 ns` vs `< 1 ns`), imposes SIMD constraints, and bloats recursive transcripts; hash-based recursion (`fp-pcs.md`) paid `33.17M` words/step (`Arc`'s `1.6M`-R1CS wall). | **`SuperNeo` (`Nguyen & Setty, ePrint 2026/242`)**: Norm-preserving evaluation-homomorphic embedding of small-field vectors (`p61`, `M61`, `Goldilocks`, and arbitrary extensions!) into **pay-per-bit Module-SIS Ajtai commitments** ($b$-bit values cost $b/\log|\mathbb{F}|$), **100% native small-field sumcheck**, general non-SIMD **CCS** (R1CS + Plonkish + AIR), and `~10k`-constraint Nova-class recursion! |
| **2. Hard Wall Between Binary Circuits (`BinPcs` 100–500 KB) & Lattice Commitments** | Binary-field circuits (`Keccak`, `BLAKE3`, `SHA-256`, `SemVm`) were trapped on hash-only `BaseFold` (`BinPcs`), while lattice PCSs (`Greyhound`, `RoKoko`, `Akita`) required prime-field bit-decomposition and explicit mod-2 checks. | **`LaBinius` (`Osadnik & Seiler, ePrint 2026/2103`)**: Decouples binary-tower evaluation arithmetic (`GF(2^128)` / `GF(2^192)`, `0` mod-2 reductions, `0` bitness checks, `67,000` BLAKE3/s on 1 core!) onto composite fully-splitting NTT-friendly Module-SIS commitments + `LaBRADOR` (`< 100 KiB` PQ proofs — **`5×` smaller than `Binius`/`Flock`** at `≤ 1.2×` prover time!). |
| **3. Inner-Wire `VEIL` `Hid<E>` `29,335`-Slot Mask Bank (`52%` of Recursion!) & `GF(2^{320})` Default** | Masking every individual verifier message and product with 3 `SealC` `PadSlot`s created a `29,335`-slot mask bank costing `17.33M` words (`52%` of `fp-pcs.md`!) per recursion step, while 5-word `GF(2^{320})` (40 B) paid `3×–6×` extension multiply overhead over hardware `CLMUL`. | **`Binius64` (Nov 16, 2026 Blueprint) GHASH `GF(2^{128})` + `IronSpartan` Outer ZK + Frigo–Shelat Bit-Packing (`ePrint 2026/2770`)**: Hardware 1-instruction `PCLMULQDQ`/`PMULL` `GF(2^{128})` (16 B challenges; `GF(2^{192})` for 160b EIP-8288); run bulk inner sumchecks **unmasked** and compose with a tiny **`IronSpartan` outer ZK argument** + Hilbert-90 $\delta_k^2$ 1-square trace bit-packing! |
| **4. Fixed-Rate `BaseFold` (`BinPcs`, 43–174 Queries)** | `BinPcs` kept code rate fixed across folding rounds, requiring 43–174 query paths (`90–350 KB`) and heavy online encoding work on large `zkML` evaluation openings. | **`WHIR` (EUROCRYPT '25) & `LiftWHIR` (`ePrint 2026/1561`)**: Constrained Reed–Solomon dynamic rate-shifting (`WHIR`, microsecond verification & `< 35–55 KB` proofs) + interleaved-code DEEP pre-lifting (`LiftWHIR`, **`4.1×–9.3×` faster online evaluation proving** on preprocessed `zkML` models!). |
| **5. Conflation of Decoding Regimes in Community PCS Folklore** | Deployed STARKs frequently mixed unique-decoding, proven Johnson list-decoding, and conjectured up-to-capacity MCA parameters (`2.5×` query gap!). | **`SoK: Hash-Based PCS` (`Skatharoudis, ePrint 2026/1367`) Strict Proven-Regime Law**: Late-2025 results **disproved** the strongest up-to-capacity & MCA conjectures over large fields, while **Johnson-bound soundness stands intact** (and field-agnostic general-code `BaseFold` holds only at unique decoding; RS / additive-RS LCH list-decoding holds via `[CWYZ26]` / Haböck). `dwwn` bans capacity conjectures unconditionally. |
| **6. Dense Hash-Committed One-Hot `dsig-twist` Tables** | Setty–Thaler `Twist & Shout` (`CRYPTO '26`, `ePrint 2025/105`) assumes sparse pay-per-bit commitments where `0` entries cost `0`. Committing one-hot vectors directly in dense hash-based `BinPcs` Reed–Solomon tables paid full encoding cost on `0`s! | **Backend-Adaptive `Lookup` / `Memory` Lowering**: `Aurora.Region` emits abstract `Lookup` & `Memory` ports. On **pay-per-bit backends (`SuperNeo` / `Akita`)**, they lower to native sparse one-hot `Twist & Shout`; on **hash/codeword backends (`WHIR` / `LiftWHIR` / `Binius64`)**, they lower to **`LogUp*` pushforward commitments** ($P = M_{\text{dense}*} \mathrm{eq}_{r_{\text{row}}}$, Wiese / Powdr 2025) or **`Hotwire` block pointers** (`ePrint 2026/3226`)! |
| **7. Reflexive Tiny-Shard Recursion & Hand-Rolled Sumcheck Loops** | Sharding local CPU/VM runs into $2^{16}$–$2^{18}$-cycle chunks paid `Twist/Shout`'s $O(K)$ memory pass repeatedly per shard and degraded ROM security to heuristic recursive FS; sumcheck loops missed small-value & $\mathrm{eq}$-factoring structure. | **`Small-Space Streaming Sumcheck` (`Nair, Thaler, Zhu, ePrint 2025/611`) + `Gruen's eq-Skip` + `Dao–Thaler SVO` (`ePrint 2024/1038`, `2025/719`)**: Prove $2^{26}$–$2^{30}$-cycle runs in $O(K + \sqrt{T})$ streaming RAM with **zero recursion** (`< 1.5×` time, unconditional ROM/QROM security!), zero extension-field witness muls in rounds $1..k_0$ (`5×–15×` prover win), and degree $d+1 \to d$ Gruen factoring (`-25..33%` round calldata). |

---

## 2. The Reimagined Four-Layer `Aurora` Proof Architecture

Following Thaler's and Guan et al.'s (`SoK: PIOP-based SNARKs`, `ePrint 2026/1133`) modular separation—upgraded with first-class **Accumulation** and **Backend-Adaptive Lookup/Memory Lowering**—`Aurora` decouples *what computation is proved* from *which SOTA commitment/folding engine discharges it*:

```
  ┌──────────────────────────────────────────────────────────────────────────────────────────┐
  │ Layer 1: Unified Semantic Front-End (`Aurora.Region` + Scheduled `MBP ≅ TensorLayout`)   │
  │  • Word-native `Binius64` 4-op (`Zero`, `BitAnd`, `IntMul`, `BinMul` on shifted words)   │
  │  • Algebraic **CCS** (unifying R1CS, Plonkish custom gates, AIR, & tensor contractions)  │
  │  • Abstract `Lookup` (ROM) & `Memory` (RAM) semantic ports (no commitment format baked!) │
  └────────────────────────────────────────────┬─────────────────────────────────────────────┘
                                               │
            ┌──────────────────────────────────┴──────────────────────────────────┐
            ▼ (Pay-Per-Bit Homomorphic Target)                                    ▼ (Dense Codeword / Hash Target)
  ┌────────────────────────────────────────────────────┐     ┌────────────────────────────────────────────────────┐
  │ Layer 2A: Sparse One-Hot `Twist & Shout` (`25/105`)│     │ Layer 2B: `LogUp*` Pushforward (`M_dense* eq_r`)   │
  │  • `0` commitment cost for zero entries!           │     │  & `Hotwire` Block-Strided Pointers (`2026/3226`)  │
  └─────────────────────────┬──────────────────────────┘     └─────────────────────────┬──────────────────────────┘
                            └──────────────────┬───────────────────────────────────────┘
                                               ▼
  ┌──────────────────────────────────────────────────────────────────────────────────────────┐
  │ Layer 3: `Aurora.Choreo` Sumcheck & Ground-Zero `Aurora.Fold` / Streaming Engine         │
  │  • Universal Sumcheck Passes: `Dao-Thaler` Small-Value SVO (0 ext muls rounds 1..k₀) +   │
  │    `Gruen` eq-factoring (deg d+1 -> d) + `Rijndael/Flock` 7-var univariate skip          │
  │  • Execution Policy:                                                                     │
  │    - Single-machine large traces (2^26..2^30): **Small-Space Streaming Sumcheck** (0 IVC)│
  │    - Incremental / multi-party / L2-resident MoE: **`SuperNeo` CCS Folding** & `[CWYZ26]`│
  │  • Zero-Knowledge: Unmasked bulk inner sumchecks + **`IronSpartan` Outer ZK** /          │
  │    Frigo-Shelat Hilbert-90 1-square packed bit-masking (retiring 29k-slot inner banks!)  │
  └────────────────────────────────────────────┬─────────────────────────────────────────────┘
                                               ▼
  ┌──────────────────────────────────────────────────────────────────────────────────────────┐
  │ Layer 4: Pluggable `Aurora.PCS` Trait (All Strictly at Proven Decoding Bounds!)          │
  │  1. `SuperNeo` / `Akita` (`2026/242`, `2026/1983`): Pay-per-bit norm-preserving MSIS     │
  │  2. `LaBinius` (`2026/2103`): Binary-tower evals over splitting MSIS + `LaBRADOR` <100KB │
  │  3. `WHIR` / `LiftWHIR` (`2026/1561`): Constrained RS + DEEP pre-lift (4-9x online eval) │
  │  4. `Binius64` Lifted BaseFold (`GHASH GF(2^128)` / `GF(2^192)`) + `TensorZoda` 2D RS DA │
  └──────────────────────────────────────────────────────────────────────────────────────────┘
```

---

## 3. Deep Technical Mechanics of Each SOTA Upgrade in `Aurora`

### 3.1 `SuperNeo` Pay-Per-Bit Small-Field CCS Folding (`Aurora.Fold.SuperNeo`, Replacing Ring-Sumcheck `LatticeFold`)

Why did `LatticeFold` (`ePrint 2024/257`) and `LatticeFold+` (`ePrint 2025/247`) struggle on heterogeneous VM and ML workloads?
- Mapping a vector $w \in \mathbb{F}_q^n$ of 1-bit or 4-bit (`MXFP4`) witnesses into $R_q = \mathbb{Z}_q[X]/(X^d + 1)$ via $\mathrm{NTT}^{-1}$ produces ring elements with **uniformly full $\ell_\infty$ coefficients $\approx q/2$**, destroying pay-per-bit commitment efficiency and forcing ring-valued sum-checks (`10–100×` slower than native `u64` field arithmetic) and data-parallel SIMD circuit restrictions.

`Aurora.Fold` adopts **`SuperNeo` (`ePrint 2026/242` §§5–7)** as its primary post-quantum NP-instance folding engine over small prime fields ($p_{61} = 2^{61}-2^{54}+1$, $M_{61}$, or Goldilocks, and arbitrary degree-$e$ extensions $\mathbb{F}_{q^e}$):
1. **Norm-Preserving Evaluation-Homomorphic Embedding:** Embeds small-norm field vectors $z \in (-2^b, 2^b)^N \subset \mathbb{F}_q^N$ directly as coefficient blocks of ring vectors $\hat{z} \in R_q^{N/d}$ ($\|\hat{z}\|_\infty = \|z\|_\infty < 2^b$!) such that multilinear polynomial evaluation $\widetilde{z}(r) \in \mathbb{F}_{q^e}$ factors homomorphically through a ring-module projection **without an NTT embedding**.
2. **Pay-Per-Bit Module-SIS Ajtai Commitment:** Committing to $b$-bit values (`1b` booleans, `4b` `MXFP4` weights, `8b` `E8M0` scales, sparse `1`-hot `Twist/Shout` accesses) performs only $O(b)$-bit integer additions into the Ajtai matrix columns (`16×–60×` faster than full-field hashing or NTT commitments!).
3. **Three Modular Interactive Reductions ($\Pi_{\mathrm{CCS}} \circ \Pi_{\mathrm{RLC}} \circ \Pi_{\mathrm{DEC}}$) in Native $\mathbb{F}_{q^e}$:**
   - $\Pi_{\mathrm{CCS}}$ reduces non-SIMD **CCS** ($\sum_{j=1}^t c_j \cdot \bigcirc_{i \in S_j} M_i z = \mathbf{0}$, subsuming R1CS, Plonkish custom gates, AIR, and `EinSumcheck`) via **one native small-field sum-check over $\mathbb{F}_{q^e}$** (`0` cyclotomic ring sumchecks!);
   - $\Pi_{\mathrm{RLC}}$ combines accumulated linear evaluation claims;
   - $\Pi_{\mathrm{DEC}}$ decomposes the folded witness back to base norm bound $B$ so multi-step IVC / `DagPcd` norm growth remains strictly bounded, verified by a tiny `~10,000`-constraint recursive step!

### 3.2 `LaBinius` (`ePrint 2026/2103`) — Binary-Tower Front-Ends With `< 100 KiB` Lattice Proofs

For bitwise-heavy statements (`Keccak-256`, `BLAKE3`, `SHA-256`, `AndArxRule`, binary `SemVm` / ISA lifters) where `Binius64` / `Flock` binary arithmetization is unbeatable on the prover (`1` bit/bit, free XOR/shifts) **but** hash-based BaseFold proofs are `250–500 KiB`:
- `Aurora.PCS.LaBinius` decouples the **evaluation domain** ($\mathrm{GF}(2^{128})$ or $\mathrm{GF}(2^{192})$) from the **commitment ring** ($R_Q = \mathbb{Z}_Q[X]/(X^\varphi + 1)$ over a composite modulus $Q = \prod_\ell q_\ell$ of fully-splitting NTT-friendly primes $q_\ell \equiv 1 \pmod{2\varphi}$!).
- Witness bits sit natively as $\{0,1\}$ coefficients in $R_Q$ (so `F · W` runs at peak fully-splitting `AVX-512` / `PAST` Mode-C NTT speed, `< 1.2×` hash-prover wall time!), while multilinear evaluation claims $\widetilde{W}(r) \in \mathrm{GF}(2^{128})$ reduce without modulo-2 circuits or bitness range-proofs and compress recursively via `LaBRADOR` below **`< 100 KiB` (`5×` smaller than hash-only `Binius`/`Flock`)**!

### 3.3 `Binius64` GHASH `GF(2^{128})` + `IronSpartan` Outer ZK (Retiring the `29,335`-Slot Inner `VEIL` Bank)

Aligning our binary word front-end with the **November 16, 2026 `Binius64` Blueprint**:
1. **Four Canonical 64-Bit Word Constraint Arrays:** `Zero` ($\bigoplus_i \mathrm{sh}_i(w_i) = 0$), `BitAnd` ($A \mathbin{\&} B \oplus C = 0$ via Rijndael $\mathrm{GF}(2^8)$ deterministic zerocheck + univariate skip), `IntMul` ($64 \times 64 \to 128$ fixed/variable-base exponent GKR with unequal-depth one-padding, or multi-level `BitZ`), and `BinMul` ($\mathrm{GF}(2^{128})$ GHASH field multiplication), connected to the packed witness via shift-indicator ring-switching.
2. **Hardware GHASH Challenge Field ($\mathrm{GF}(2^{128})$, 16 Bytes):** Standardizes fast binary proving on 2-limb $\mathrm{GF}(2^{128})$ (1-cycle `PCLMULQDQ` / `VPCLMULQDQ` / `PMULL`, `2.5×` smaller challenges than `dww`'s 40-byte `GF(2^{320})`), while keeping 3-limb $\mathrm{GF}(2^{192})$ (`24 B`) as a parametric `A_Bin(64, 3)` profile for 160-bit single-round soundness and Ethereum EIP-8288 `MULFIELD`.
3. **`IronSpartan` Outer Zero-Knowledge Composition (`Binius64` §§6–7) + Frigo–Shelat Hilbert-90 Bit-Packing (`ePrint 2026/2770`):**
   - Naive `Libra` sumcheck masking fails in characteristic 2 (`Binius64` §6.3.1), and `dww`'s inner-wire `VEIL` `PadSlot` recorder bloated recursion with `29,335` mask slots (`17.33M` words!).
   - Instead, `Aurora` runs the entire inner `Binius64` / `CCS` / `FoldAcc` reduction **unmasked** down to its succinct verification / outer R1CS relation and proves that outer relation in zero knowledge via **`IronSpartan` + `Batched ZK BaseFold` / `ZK-WHIR`** (using dummy-constraint masking + Frigo–Shelat $\mathrm{Tr}(x)=0 \iff x = t^2 + t$ $\delta_k^2$-batched 1-square blinding where bit-packed inner claims cross principal boundaries!). Inner prover and recursion mask-bank overhead drops to **zero**.

### 3.4 `WHIR` & `LiftWHIR` (`ePrint 2026/1561`) Under Strict Proven Decoding Bounds (`SoK 2026/1367`)

1. **`WHIR` + `LiftWHIR` Pre-Lifting for Preprocessed Models & Low-Gas Chains:**
   - When a large polynomial is committed once during preprocessing (such as `18.88 GB` `Qwen4-35B-A3B` `RegEnc` weights or a static VM ROM) and opened repeatedly online, **`LiftWHIR` (`ePrint 2026/1561`)** replaces `WHIR`'s expensive initial fold over the full codeword with an interleaved-code + DEEP linear-combination lift $\widehat{U}_r = \sum_i r_i \widehat{U}_i$ into a much smaller virtual RS codeword before invoking `WHIR`—delivering **`4.11×–9.29×` faster online evaluation proving** at rate $1/4$ while keeping verification `< 1 ms` and proofs compact!
2. **Hard Soundness-Regime Firewall (`SoK: Hash-Based PCS`, `ePrint 2026/1367`):**
   - Every `Aurora.PCS` parameter record carries an explicit typed `SoundnessRegime`:
     - `.uniqueDecoding` ($\delta < (1 - \rho)/2$ — mandatory for general non-RS linear codes);
     - `.provenJohnson` ($\delta < 1 - \sqrt{\rho}$ — backed by kernel-checked `[CWYZ26]` / Haböck correlated-agreement theorems for Reed–Solomon and additive-RS LCH codes, plus explicit `DEEP-ALI` vs LDT distinction).
   - **No `.conjecturedCapacity` constructor exists in `Aurora.PCS`**: the late-2025 counterexamples over large fields falsified unrestricted up-to-capacity MCA conjectures, so `Aurora` refuses capacity-discounted query counts by type construction.

### 3.5 Backend-Adaptive `Twist & Shout` (`Sparse Pay-Per-Bit` vs. `LogUp*` Pushforward) & Small-Space Streaming Sumcheck

1. **One Front-End Port, Two Optimal Backend Compilation Paths:**
   - **On `SuperNeo` / `Akita` (Pay-Per-Bit MSIS):** `Lookup` (`Shout`) and `Memory` (`Twist`) lower directly to Setty–Thaler `d`-dimensional sparse one-hot vectors (`CRYPTO '26`, `ePrint 2025/105`), costing only $d$ column additions per access and `0` work on zero entries.
   - **On `WHIR` / `LiftWHIR` / `Binius64` (Hash / Codeword PCS):** `Lookup` and `Memory` lower to **`LogUp*` pushforward commitments** ($P := M_{\text{dense}*} \mathrm{eq}_{r_{\text{row}}} \in \mathbb{F}_{\text{ext}}^m$ verified by GKR so $\widetilde{M}(r_{\text{row}}, r_{\text{col}}) = \widetilde{P}(r_{\text{col}})$ without committing sparse zero matrices!) or **`Hotwire` aligned block pointers** (`ePrint 2026/3226`) for fixed-frame region/account reads.
2. **Small-Space Streaming Sumcheck (`ePrint 2025/611`) + `Dao–Thaler` SVO + `Gruen` $\mathrm{eq}$-Skip:**
   - `Aurora`'s prover schedule defaults to **monolithic Small-Space Streaming Sumcheck** ($O(K + \sqrt{T})$ memory, `0` recursion overhead, amortized $O(K)$ `Twist/Shout` table scans, unconditional ROM/QROM soundness) for single-host executions up to $2^{30}$ cycles, reserving `SuperNeo` / `Aurora.Fold` for genuinely incremental, cross-party (`CoReceipt`), distributed-GPU, or L2-resident forward-streaming (`Qwen4-35B-A3B`) boundaries.
   - Every sumcheck generated by `Aurora.Choreo` / `Aurora.Rewrite` automatically applies **Gruen's $\mathrm{eq}(\tau, x)$ factoring** (degree $d+1 \to d$, `-25..33%` round size) and **Dao–Thaler Small-Value Sumcheck Optimization** (`0` extension-field witness multiplications across rounds $1..k_0$ while witnesses remain bits/bytes/nibbles/words).
