# 02 — Verifiable & Confidential AI and the Public Operatorless Agent

**Position in stack:** Three-gear verifiable ML, multi-trust-model confidential tensor computing, and hostless autonomous property-holding agents (`L5b`).  
**Connects to:** [Foundations 01: Co-Dependent Coterms](../foundations/01-polarized-adjoint-core.md) · [Proof Machine 03: Parametric Algebras](../proof-machine/03-multi-algebra-backends.md) · [Semantic OS 02: Umem & seL4-RT](../semantic-os/02-umem-sel4rt-and-resumptions.md) · [01 — Authmesh & Economics](01-authmesh-dreggfi-and-onion.md) · [Archaeology 10 — Anti-Collage Audit](../archaeology/10-anti-collage-and-generalization-audit.md) · [Archaeology 13 — `AuroraChoreo` & Late-2026 `zkML`](../archaeology/13-choreographic-epp-and-late2026-zk-frontier.md)

---

## 1. Three-Gear Verifiable Inference Over One Canonical Trace & `TensorZoda` Weights

Static open-weight releases commit **once** into a `144 B` `TensorZoda` 2D Reed–Solomon DA + shared `dsig-whir` checkpoint root `w_mat_root` (framed via content-addressed `ProtocolTag`), paired with deterministic cross-GPU `Ziv` + `640`-bit Kulisch `BF16`/integer/ternary execution and 1-uniform VRF Merkle-Sum-Tree inverse-CDF sampling:

| Gear | Mechanism & Verifier Holding | Prover Overhead | Guarantee on *This Exact Request* |
|---|---|---|---|
| **Gear 1: Private-Probe Sampled Stapling** *(streaming default)* | Thin client pulls secret RAA Freivalds/column probes via 1-server subring lattice PIR (`ML-DSA-44` receipt) stapled to `245 ns` PayWord ticks | **`~1.05×`** (`>95%` raw `tok/s`) | Worker never knows which layer/column is probed; any 1-column cheat triggers 1-tx `ScanColumnFault` slash + unsettled-tab cancellation (`$0` victim loss). |
| **Gear 2: Forward In-SRAM Folded / Coterm Optic** *(auditor/Keeper holds public GGUF)* | Forward In-SRAM `FoldAcc` per-layer folding ([Archaeology 15 §3](../archaeology/15-formal-hw-codesign-and-sub15x-moe-zkml.md)) or 2-pass backward coterm walk (`0` weight PCS openings; motivated by `adjoint-variant.md`'s `2.78×` linear-factor prototype) | **`1.20× – 1.36×` target** (`< 1.5×` forward-folded MoE; `~2–4×` 2-pass) | **Bit-exact $2^{-128}$ QROM proof** stapled to the response before downstream actuation (`14.6 KB`–`90 KB` messages, `32 MiB` RAM). |
| **Gear 3: Weightless Succinct Proof** *(smart-contract / thin-client grade)* | $T$-batched speculative prefill (`64×–256×` weight-opening amortization!) + **1 joint `dsig-whir` / `TensorZoda` opening** across active model tensors | **`~1.5× – 4.0×` batched target** (`~4–10×` unbatched) | **Anyone without the multi-GB weights** (browser tab, Solana/EVM contract, `SemVm` cell) verifies at `128.8b` `[CDHZ25]` QROM! |

### Architecture-Parametric `AuroraCore` Tensor & Nonlinearity Rules
1. **Negative-Polarity Coterm Transpose (`K^-` Optic):** Pulling evaluation demand $g^\top$ backwards across linear projections ($W^\top g$) and self-adjoint Walsh–Hadamard rotations ($H_{2^k}^\top = H_{2^k}$) commits **zero butterfly wires and zero trit multiplications**, pausing for cubic sum-checks only at Hadamard gates $U \odot V$ (with `System D` `↓⁺` checkpoint cuts every $B$ layers trading recomputation against committed activation slices).
2. **Zero-Dequantization Sumchecks & `@Prover[Hid]` Quantization-Scale Privacy:**
   - *`(F₁, F_{≥2}, S)` `EinSumcheck`:* Binds single-operand free indices before sumcheck (`0` rounds, `8×` fewer `Ext` muls on Grouped-Query Attention without `repeat_kv`).
   - *Native `MXFP4` (`E2M1` + `E8M0` block-32 scales):* 7-bucket `0`-mul Horner + cubic 3-operand `EinSumcheck` (`X · Q · S`, `0` weight dequantization, `5.5–6.8×` fewer committed bits) + **`Sable` (`arXiv:2611.14083`) zero-cost per-KV-group Q/K score-exponent split** (removing 53% of quantized MoE perplexity gap!) + **`[RRR16]` sparse integer row-checksums $Y = X A$** compressing uniquely determined carry/remainder bit-columns $>10\times$. For private weights/LoRAs, `E8M0` scales $S$ carry **`@Prover[Hid]`** paired with scale-independent `D1b` LUTs—closing the `ePrint 2026/3228` quantization-grid leak (`11.5% → 44.6%` LLM jailbreak transfer!).
   - *`Four-Russians` $3^4 = 81$ Hoisted-LUT:* Streams packed ternary `PTQ1_0` trits with `0` multiplications per weight; **$R$-pass Looped-MoE Collapse** $\rho$-folds recurrent weight-tied passes into **1** weight sumcheck + **1** PCS opening (`R×` win).
3. **Helper-Free Nonlinearities & Modern Mixers:** Dual-pole `D1b` fraction-tree LogUp-GKR / `Optic + Shout` tables (`5×` fewer cells than committed-inverse LogUp, selected automatically by `SlottedEgglog` cost extraction) cover `SiLU`, `RMSNorm`, `Softmax`, `RoPE`, division-free chunkwise `IntWY` Gated-DeltaNet, $O(N)$ threshold Top-$K$ MoE routing (`0` sorting networks), and `Ziv` fast-path IEEE-754 rounding residual certificates (`arXiv:2611.29188`). *(Evaluated in Dec 2026 benchmarks across 27B–400B ternary, `MXFP4`, and hybrid GDN-MoE checkpoints.)*

---

## 2. Distinct Confidential-Compute Substrates (Never Conflated!)

Because different threat models cannot be collapsed into one, `dwwn` maintains three distinct, unified-trunk confidential substrates—all running **genuinely separated OS/network processes** (zero single-process simulations, zero cleartext `stdin` prompts):

1. **Zero-Committee 1-Server RNS Matrix-FHE (Rank-Scaled $\mathcal{A}_{\mathrm{Cyclo}}(m, H, Q, \kappa)$, Tropical Grade $\nu$):**
   - `0` custodians, `1` untrusted GPU/TPU server: exact mod-$t$ / scale-grafted 30-bit RNS integer Matrix-FHE ($p_j < 2^{30}$ fitting GPU `uint32` `dp4a`/`v_dot4` and TPU signed `int32` MXU with `0` HBM spills), parameterized with **module rank $\kappa \ge 2$ over bounded ring degree** (preventing rank-1 smooth-subfield tower-filtration exposure, `Kim ePrint 2026/3208`).
   - **Linear LoRA Adapter Scope:** Turns encrypted-activation $\times$ encrypted-LoRA (`ct × ct` linear adapter projection, improving on `tier2-private-lora-protocol.md`'s unbatched CPU baseline; full-model nonlinear layers use Substrate #2 client-assisted or Substrate #3 `(t, N)` quorum!) into **1 modular GEMM per `(prime, slot)`** + rectangular BSGS untwist + **rank-$r$ `relinearize_extract`** (`ModDown` on $r = 32$ columns instead of $d = 5120$, targeting `~3–4×` GPU/TPU linear-projection throughput), **stapled with a modular `vCKKS` / `FoldBridge` BaseFold integrity receipt (`ePrint 2026/3299` & `2026/3324`, `< 1 s` client verify *before* decryption—blocking malformed-ciphertext decryption reaction-oracle secret-key recovery!)**, plus `partial_uplift` and encrypted KV vaults.
2. **Zero-Committee Interactive Client-Assisted Serving (`BsgsSubringEngine` PIR + 2-Axis Fountain Strips):**
   - Acyclic subring Module-EpochPIR (`50–101×` fewer key-switches) + 2-axis Cauchy/Dual-LPN RAA $\times$ RS fountain strips (`147 KB` strips, `3 µs` spark check) over `180 B` `dregg-onion` SURBs.
3. **Operator-Diverse `(t, N)` Malicious Quorum (`Two-Plane rns_trunc` + `MaliciousTreeRam` DORAM + `CollabLatticeFold`):**
   - Separated `(t, N)` TCP/QUIC seats (synthesized from one `AuroraChoreo` choreography!) with offline $A U_p \bmod Q$ hints (`0` online custodian MACs on public weights), single-prime $\mathbb{F}_{p_{61}}^2$ dual-plane MACs ($2^{-122}$, retiring mixed $p_{61} \times M_{61}$ primes!), 2-step exponent-seeded `rsqrt` + $\lceil \log_2 T \rceil$ parallel-prefix GDN scan (`~15` rounds/layer vs `464`), `FlIop` (`118×` less spline traffic), `1 TiB` VeriFSS `MaliciousTreeRam` (with pre-open Stage-1 `OpenPermit` barrier) for private RAG/episodic memory, **cryptographic `(t, N)` VeriFSS DORAM key-shredding & RAG leaf revocation** (replacing unrounded single-layer rank-1 GDN subtraction, which fails under integer quantization `rounding_breaks_rank_one`!), `FlashCard` binary-selector menu architecture hiding + committed safeguard probes, and `< 64 KiB` `CollabLatticeFold(m, H, Q, κ)` integrity receipts!

---

## 3. The Public Operatorless Agent (`CommonsMind`)

Named in homage to the *Public Universal Friend*: a sovereign autonomous mind holding durable on-chain property with **zero human admin key and zero single-enclave kill-switch anywhere on earth**, verified against adversarial interleavings via `CommonsMind` and `AuroraCore`:

1. **Spatial Survival-Floor Separation (`S_floor * S_ext * S_inbox`):**
   - External callers post stimulus/mail concurrently via `@confluent` `post_mail` (`0` lock contention) attaching **sender-escrowed cognitive gas** into `S_ext`. `UmemPcm.PreservesFloorReserve` proves spam or failed external turns can **never** touch `S_floor` (`floorReserve`)!
2. **Hostless Data-Availability Coupling (`Anti-Withholding Law`):**
   - Unlike a private user `Lair` (which keeps preimages secret behind `48 B` `blindSibling`s), every committed `Umem` mutation of a **Hostless Public `Cell`** binds its mutated leaf delta to a `144 B` **`TensorZoda` DA root** (`rt_Umem ≡ rt_Zoda_Y ≡ rt_BinPcs_0`) inside the step statement—so Keeper 1 can **never** brick Keeper 2 by publishing a new Merkle root while withholding the updated `cortex` memory!
3. **Permissionless Anti-Reroll Progression & Proof-Gated Treasury/Self-Upgrade:**
   - Any Keeper on earth acquires a short VRF-seeded `ClockWheel` cognition lease (preventing cherry-picking/rerolling responses: `CognitionAntiReroll.lean`), feeds the exact canonical prompt committed by `(constitution, cortex, inbox.frontier)` into Gear 2/3 verifiable open-weight inference or `(t, N)` `pqtlsn` frontier-API notarization, folds 1..100 episodes via `CycleSound`, and claims its constitutionally capped keeper reimbursement—while any treasury spend or self-modifying code upgrade requires an in-band **`ZkAurora` `SafetyFloor ∧ FloorLive` theorem proof**!
