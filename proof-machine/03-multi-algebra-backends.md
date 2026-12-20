# 03 — Multi-Algebra Backends Under One Core

**Position in stack:** Concrete arithmetization, commitment, and folding engines (`L2c`). Shows how all four algebraic worlds we built across `dsig-v2`, `panzk`, `hfhss`, and `qsag` instantiate `AuroraCore`'s `L[Σ_alg, R]` + `SplitRed` registry without duplicating infrastructure.  
**Connects to:** [01 — Aff_M & MBPs](01-aff-programs-and-index-mbps.md) · [02 — Oracle Algebra & Hiding](02-oracle-algebra-and-hiding.md) · [04 — Receivers & Chains](04-receivers-recursion-and-chains.md) · [Protocols: Verifiable AI](../protocols-and-roadmap/02-verifiable-confidential-ai-poa.md) · [Archaeology 17 — Dec-2026 SOTA Proof Synthesis](../archaeology/17-dec2026-sota-proof-systems-synthesis.md)

---

## 1. Exactly Four Parametric Algebraic Regimes (Physics, Not Pet-Name Sprawl)

Eliminating ticket-by-ticket parameter islands and 26+ hardcoded `wire_magic%` strings ([Archaeology 10 §2](../archaeology/10-anti-collage-and-generalization-audit.md)), every workload in `dwwn` instantiates one of **four parametric algebraic families** in $\Sigma_{\text{alg}}$, tagged on the wire by content-addressed `ProtocolTag(family, algRegimeDigest, schemaDigest, secFloorBits)`:

| Parametric Family | Mathematical Carrier | Physical / Algebraic Superpower | Workloads |
|---|---|---|---|
| **A. Binary Tower** $\mathcal{A}_{\mathrm{Bin}}(w, d)$ | $\mathbb{F}_2 \subset \mathbb{F}_{2^8} \subset \mathbb{F}_{2^w} \subset \mathbb{F}_{2^{w \cdot d}}$ ($w=64, d \in \{2,3\}$) | **1 committed bit/bit**, free XOR/shifts, **1-insn `PCLMULQDQ`/`PMULL` GHASH `GF(2^128)` (`d=2`, `Binius64` Nov '26)** & `GF(2^192)` (`d=3`, 160b EIP-8288), **`LaBinius` (`ePrint 2026/2103`) `< 100 KiB` lattice PCS**, `TensorZoda` DA | Bitwise hashes (`Keccak`, `BLAKE3`, `SHA-2`), `Binius64` 4-op words, `SemVm`, RV64/sBPF/EVM lifters, shielded pools, `StreamingVole` (`d=2`) |
| **B. Prime Field** $\mathcal{A}_{\mathrm{Prime}}(p, e)$ | $\mathbb{F}_p[X]/(f(X))$ ($\deg f = e \ge 1$) | **1-cycle CPU/GPU `u64` mul** ($p_{61} = 2^{61}-2^{54}+1$, retiring $M_{61}$ mismatch!), **`WHIR` & `LiftWHIR` (`ePrint 2026/1561`, `4.1×–9.3×` faster online evals!)**, & **8-gas EVM `MULMOD`** ($p_{251}$) | `WHIR`/`LiftWHIR` (`Fp61`, `Ext3`/`Ext5`), `SuperNeo` native small-field CCS sumcheck, `zkML` tensor sumchecks, commitment-free EVM `VOp` GKR sidecar |
| **C. Pay-Per-Bit & Splitting Lattice Modules** $\mathcal{A}_{\mathrm{Cyclo}}(m, H, Q, \kappa)$ | $R_Q = \mathcal{O}_{\mathbb{Q}(\zeta_m)^H}/Q R$, **module rank $\kappa \ge 2$** | **`SuperNeo` (`ePrint 2026/242`) norm-preserving pay-per-bit MSIS folding** (`0` ring sumchecks, non-SIMD CCS, `~10k`-gate recursion!), **`LaBinius` (`2026/2103`) composite fully-splitting MSIS + `LaBRADOR`**, **`Akita` (`2026/1983`, `2026/3289`)**; rank $\kappa \ge 2$ defeats Kim Dec '26 smooth-tower filtration (`2026/3208`) | `SuperNeo` IVC/`DagPcd` & sparse `Twist/Shout`, `LaBinius` `< 100 KiB` binary-circuit proofs, `ML-KEM`/`ML-DSA`, `ThresholdWitnessKem`, `EpochPIR`, RNS Matrix-FHE |
| **D. Galois Ring** $\mathcal{A}_{\mathrm{GR}}(2^k, d)$ | $(\mathbb{Z}/2^k\mathbb{Z})[Y]/(h(Y))$ ($\deg h = d$) | **Native $2^k$ integer arithmetic (`u64`/`u128`) with $2^d - 1$ pairwise-unit Teichmüller points** via Hensel lifting | Exact $(t, N) < 2^d$ threshold secret sharing mod $2^k$, rank-scaled Module-RLWE Dark CoW clearing |

In `dwwn`, all four share **one** `AuroraCore` front-end, **one** `MBP` index engine, **one** `SplitRed` soundness/FS spine, and **one** receiver compiler—differing only in their registered `Rule` values!

---

## 2. Regime A: The Binary Spine (`GF(2^64) ⊂ GF(2^{192,320})`)

### 2.1 Parameterized Bitwise Stage (`AndArxRule`: Unifying `WordAndCo` & `ArxCo+Skip`)
Instead of maintaining `WordAndCo`, `SimdWordAndCo`, `RaggedSimdWordAndCo`, and `ArxCo` separately, bitwise `A & B = C` over `Aff_{GF(2)[rsm]}` cells is **one registered rule** parameterized by:
1. **Commit Cut (`System D` `↓⁺` vs `↑⁻`):** Flat row commitment vs `Arx` advice-only commitment (`1` carry word per `add`/`sub`/`ltu`, `1` word per `andx`).
2. **First-Round Univariate Skip (`skipDepth ∈ {0, 7}`):**
   - `skipDepth = 0`: multilinear degree-3 outer zerocheck (`Stage` zero-suffix selectors for ragged multi-region `SemVm` books with $n_k = 0$ free skip!).
   - `skipDepth = 7` (*Flock* / *Binius64* AES subspace $S \subset \mathrm{GF}(2^8) \subset \mathrm{GF}(2^{64})$, 8 pinned $\tau$ coordinates linearly independent over $\mathbb{F}_2$, 128-element coset $\Lambda$ message): collapses 7 bit/pair sumcheck rounds into **one 128-element univariate message**, followed by backward `Aff` program transposition!
3. **Challenge Field Width (`GHASH GF(2^128)` Default + `GF(2^192)` 160b Profile) & `LaBinius` PCS Option:**
   - Following the Nov 2026 **`Binius64` Blueprint**, standard binary word proving (`Zero`, `BitAnd`, `IntMul`, `BinMul` with shift-indicator ring-switching) runs over 2-word **`GHASH GF(2^128)`** (`16 B` challenges, native 1-cycle `PCLMULQDQ`/`VPCLMULQDQ`/`PMULL`, `2.5×` smaller than legacy 40-byte `GF(2^320)`!), while 3-word `GF(2^192)` (`24 B`) serves 160-bit single-round RBR and EIP-8288 `MULFIELD` targets—and commits via either **Lifted/Batched BaseFold (`TensorZoda` DA)** or **`LaBinius` (`ePrint 2026/2103`, composite fully-splitting MSIS + `LaBRADOR` compressing binary proofs `5×` below `< 100 KiB` at `≤ 1.2×` prover time!)**.

### 2.2 Integer Multiplication: Exponent GKR (v3) & Multi-Level `BitZ` (v4)
Two registered rules discharge `SlabSum` / `64×64 → 128` multiplication rows in place (zero operand copies):
- **v3 Exponent Product-Tree (`IntMulCo`):** `g^(Σ w_k a_k b_k) = g^(Σ w_j c_j)` in $E^\times$ ($|E^\times| = 2^{320}-1$ or $2^{192}-1$), masked leaf columns $\hat{s}_c = LV + q_c$, twisted Frobenius squaring on public $\hat{s}_c$ (never squaring hidden masks!), and 6-bit word sumcheck + gathers.
- **v4 Multi-Level `BitZ` (`IntMulBitzChain` + `JointOpening`):** Front reduction over $\mathbb{F}_q$ via `MappedSumcheck`, Phase-2 commitment of carried partial-sum bit expansions (`JointOpening`), parity checks mod 2, and arity-$2^a$ forest GKR—eliminating the large v3 mask segment!

### 2.3 In-Place Keccak, Hotwire `PointerLink`, Sharded `Twist`, & `TensorZoda`
- **`KeccakInPlace` (`Identity` port link + bilinear gather):** Boundary tables *are* the host's words (`1` scalar `Val_h` sent per host regardless of port count $P_h$).
- **Hotwire `PointerLink`:** Chunked one-hot pointers checked in char 2 by mirror polynomial $e_i(r_i)\,e_i(1 + r_i) = \pi_{w_i}(r_i)$ (`lambda` coin strictly ordered *after* `access_k, rv_k` shares—enforced structurally by the `SplitRed` telescope!).
- **Vectorized `Twist` + `GigacircuitSparseRam`:** Within a shard, $2^\nu$-word vectorized ports run time-is-position increment sum-checks (`valid_of_reads`) with width-2 carry MBPs (`0` timestamps!). Across parallel `DagPcd` shards, strictly sorted `(preDict, postDict)` boundary summaries cancel in $O(|D_L| + |D_R|)$ via `BinExt320` UFD rational accumulators (`tree_cancelled_sparse_ram_sound`).
- **`TensorZoda` (*The Accidental Computer*):** When data must be posted to Data Availability anyway (off-chain `DRGBLE1` ciphertexts, public `CommonsMind` `Umem` deltas, open-weight model shards), its 2D Reed–Solomon `144 B`-header DA encoding **is already a valid multilinear evaluation commitment** (`zoda_tensor_check_equals_mle_eval` + `split_prefix_fold_equals_unified`), giving **zero-overhead** prover commitment!

---

## 3. Regime B: Prime-Field `WHIR` & The `< 1.38M`-Gas Split Native-`KECCAK256` + $\mathbb{F}_{p_{136}}$ Zero-Hash GKR EVM Bridge

- **`WHIR` & `LiftWHIR` (`Fp61 = 2^61 - 2^54 + 1`, `[DKT26]` Linear-$n$ Johnson Rate-Halving + `LiftWHIR` `ePrint 2026/1561` Interleaved DEEP Pre-Lifting):**
  - Replaces static-rate `BaseFold` on prime/codeword commitments with Constrained Reed–Solomon rate-shifting (`WHIR`) and **`LiftWHIR` initial interleaved-code + DEEP lifting** (**`4.1×–9.3×` faster online evaluation openings** on preprocessed `zkML` models & ROMs, strictly parameterized at proven `.provenJohnson` / `.uniqueDecoding` bounds per `SoK 2026/1367`!), powering `zkML` tensor sumchecks, $(3, 5)$ Cauchy–Lagrange `RmfePacking`, and `WhirKeccakVerifier.lean` (`2.80M` L1 gas at `Johnson106_zk`).
- **Breaking the EIP-7623 Calldata Wall — Split Native-`KECCAK256` + Witness-Free $\mathbb{F}_{p_{136}}$ GKR Sidecar ([Archaeology 07 §4](../archaeology/07-qsag-silicon-and-gigabrain-proof-wiring.md)):**
  - Clearing `< 1.40M` Cancun/Pectra L1 gas imposes a hard EIP-7623 calldata ceiling of `34,475` nonzero bytes (`40 gas/nz byte`), ruling out full `WhirKeccak` wrapping (`37.2–57.3 KB` due to a second set of Merkle siblings).
  - Instead, `dwwn` splits binary-spine L1 verification along each substrate's physical superpower:
    1. **1-Tree Direct-Fold `Keccak-256` `PrefixBinPcs` (`ZKU1` `Ext3 = GF(2^192)`, `w = 13`):** Client proves 42 `Keccak-f[1600]` + 6 `TurboSHAKE256` permutations natively in `< 0.35 s` (`21,584 B` at `J106`, `24,216 B` at `J128`). `Jaune` EVM verifies the Fiat–Shamir transcript and 1-tree Steiner multiproof natively via 30-gas `KECCAK256` in **`104k–118k` gas**!
    2. **Authenticated-Input Commitment-Free Prime-Field GKR Sidecar (`VOp` $\to$ $\mathbb{F}_p$ `MULMOD`, `0` HVZK overhead):** Whenever the host EVM has already authenticated every input bit of the receiver's algebraic core (`TransparentRun.VOp` / `R_C.algebraic`) in calldata, that algebraic verification needs **zero polynomial commitments** and **zero FFTs**—it runs as a commitment-free sum-check over a prime field where EVM `MULMOD` costs **8 gas for any $p < 2^{256}$** (relayer-attachable with `TV = 0` by Data-Processing Inequality!). Under `dsig-binfield`'s `t·ε + 4t²/2^d` concrete security accounting at $t = 2^{64}$, pairing a ~250-bit prime ($p_{251}$, 32 B scalars, same 8-gas `MULMOD` as $p_{136}$) with explicit `xor_2`/`xor_3` layers below Karatsuba `AND` gates and ~6,400 novel-basis query multiplications is gated by a single-equation `VOp` byte-count measurement against Cancun's `34,475`-byte `< 1.40M`-gas floor (and `< 2.2M` gas even at 41-query 192b RBR—still **`5×` cheaper** than 11.22M-gas software binary-slab verification!).

---

## 4. Regime C: `SuperNeo` Pay-Per-Bit Small-Field CCS Folding, `Akita`, & `LaBinius` (Retiring NTT Ring-Sumcheck `LatticeFold`)

Replacing first-generation NTT-embedded ring-sumcheck `LatticeFold` (`ePrint 2024/257`, `LatticeFold+` `2025/247` — which lost pay-per-bit commitment scaling, imposed SIMD circuit restrictions, and paid `10–100×` ring-sumcheck overhead, [Archaeology 17 §3.1](../archaeology/17-dec2026-sota-proof-systems-synthesis.md)) under `AuroraCore`'s norm coeffect $\mathcal{R}_{\text{norm}}$ and `ProtocolTag.secFloorBits`:
1. **`SuperNeo` (`Nguyen & Setty, ePrint 2026/242`) + `Akita` Setup Deferral (`ePrint 2026/1983`, `2026/3289`) + `ASCENT` (`2026/2853`):**
   - Uses `SuperNeo`'s **norm-preserving evaluation-homomorphic coefficient embedding** of arbitrary small-field (`p_{61}`, `M_{61}`, Goldilocks, and extensions $\mathbb{F}_{q^e}$) witnesses into **module-rank $\kappa \ge 2$** Ajtai commitments—achieving **pay-per-bit commitment cost** ($b$-bit values cost $b/\log|\mathbb{F}|$, making sparse one-hot `Twist & Shout` and 4-bit `MXFP4` weights nearly free!), **100% native small-field sumcheck** (`0` cyclotomic ring sumchecks!), general non-SIMD **CCS** ($\Pi_{\mathrm{CCS}} \circ \Pi_{\mathrm{RLC}} \circ \Pi_{\mathrm{DEC}}$), `~10,000`-constraint recursion verifiers, and `7.23×–9.66×` `Akita` recursive guest inner-product deferral!
2. **`FastBool` (`FastBoolSumcheck.lean`, `ePrint 2026/3264`):**
   - 5-layer ternary matrix-chain projection + Cauchy–Schwarz integer lift ($Q_0 + \sqrt{n Q_0} < q$) + hardware `popcount` Hamming/trit Gram folds—proving $2^{30}$ boolean or ternary `{-1, 0, +1}` entries over `Fp61` in ~80 ms with zero bit-decomposition.

---

## 5. Regime D: Causal Half-Tree `StreamingVole` & `MicroVoleith`

- **`MicroVoleith` + `StreamingVole` (`MicroVoleithAndFoldSound.lean`, `StreamingVoleAndKkt.lean`, live `panzk-voleith` + `PanZk.Zkvm.VoleQs`):**
  - Half-Tree `TurboSHAKE128` GGM puncture + 64-bit word `QuickSilver` quadratic gate identity $B(\Delta) = A_0 + A_1 \Delta + \mathrm{Err}\,\Delta^2$ masked by fresh $(u^*, v^*)$ (`0` `pRHL` TV distance; single-use enforced by linear grade `lin` on `MaskSlot` so `reused_vole_mask` is a type error!).
  - Streams packet-arrival ZK witnesses at **`3.56 kHz` (`< 1 µs` verify)** with a `0.3 ns` `u512` sliding reaction bitmap, freezing cleanly to a non-interactive `MicroVoleith` / `ZKU1` cold receipt on checkpoint or dispute.

---

## 6. Registered Declarative Logic, Automata & Optimization Front-Ends (`25.9k` LoC Revitalized)

Rather than stranding `Dsig/{Horn, Datalog, Automata, Kripke, Logic, Policy}` on legacy v1 tables ([Archaeology 07 §2.3](../archaeology/07-qsag-silicon-and-gigabrain-proof-wiring.md)), `dwwn` wires them directly into `AuroraCore` ($M_0 \to L$ + `PointerLink`/`Twist`):
- **Positive, Linear, Stratified & 3-Valued WFS Datalog:** Universal `hornDescriptor_sound` (`CFG`, e-graph congruence, `CTL`), Jurdziński parity games, `LinearDescriptor` separation-logic heaps, `SccStratification`, and char-2 3-valued `WfsDualRank` (via 1-row `Borrow64Eq`, defeating negative-cycle spoofs).
- **Compositional & `dCBOR` Hedge Tree Automata:** `Brzozowski` polarity-exact `absentSubstring`, sibling-swap-proof `DetVpa` (`openCallId`-chained stacks), `DcborTreeAut` wire-to-AST CBOR validation, and $(3, 5)$ Cauchy–Lagrange `RmfePacking` in `Ext5` & `BinExt320`.
- **Finite-State & Symbolic Model Checking, Bipartite TU, & Shamir Double-Show Tags (Hardened from [Archaeology 10 §3.1](../archaeology/10-anti-collage-and-generalization-audit.md)):**
  - `ModalFixpoint` handles explicit finite workflow graphs ($< 2^{15}$ states, dropping S5 epistemic over-claims), paired with **symbolic `R_farkas` invariant/ranking-certificate ZK model checking** (`arXiv:2605.00487`) for $2^{21}+$ / infinite state spaces;
  - `TuAndSos` enforces `0 < cert.denom ∧ cert.denom % p ≠ 0` (closing the `cert.denom = p61` probability-1 forgery bug!) with multivariate $\mathbb{Q}$-soundness, scoping TU zero-gap strictly to bipartite/network order graphs while general multi-asset auctions use integer branch-and-cut / Fenchel `R_farkas` duality;
  - Field-polymorphic **Shamir degree-1 affine double-show tags** ($\mathsf{tag} = s + k \cdot x$, $x \neq 0$) decouple reusable self-slashing equivocation extraction from userland `Bushel` risk-policy schemas!
