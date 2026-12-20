# 03 — Multi-Algebra Backends Under One Core

**Position in stack:** Concrete arithmetization, commitment, and folding engines (`L2c`). Shows how all four algebraic worlds we built across `dsig-v2`, `panzk`, `hfhss`, and `qsag` instantiate `AuroraCore`'s `L[Σ_alg, R]` + `SplitRed` registry without duplicating infrastructure.  
**Connects to:** [01 — Aff_M & MBPs](01-aff-programs-and-index-mbps.md) · [02 — Oracle Algebra & Hiding](02-oracle-algebra-and-hiding.md) · [04 — Receivers & Chains](04-receivers-recursion-and-chains.md) · [Protocols: Verifiable AI](../protocols-and-roadmap/02-verifiable-confidential-ai-poa.md)

---

## 1. Exactly Four Parametric Algebraic Regimes (Physics, Not Pet-Name Sprawl)

Eliminating ticket-by-ticket parameter islands and 26+ hardcoded `wire_magic%` strings ([Archaeology 10 §2](../archaeology/10-anti-collage-and-generalization-audit.md)), every workload in `dwwn` instantiates one of **four parametric algebraic families** in $\Sigma_{\text{alg}}$, tagged on the wire by content-addressed `ProtocolTag(family, algRegimeDigest, schemaDigest, secFloorBits)`:

| Parametric Family | Mathematical Carrier | Physical / Algebraic Superpower | Workloads |
|---|---|---|---|
| **A. Binary Tower** $\mathcal{A}_{\mathrm{Bin}}(w, d)$ | $\mathbb{F}_2 \subset \mathbb{F}_{2^8} \subset \mathbb{F}_{2^w} \subset \mathbb{F}_{2^{w \cdot d}}$ ($w=64, d \in \{2,3,5\}$) | **1 committed bit/bit**, free XOR/shifts/rotations, hardware `VPCLMULQDQ`/`GFNI`/`PMULL`, 2D RS DA = `TensorZoda` | Bitwise hashes (`Keccak`, `BLAKE3`, `SHA-2`), `SemVm`, RV64/sBPF/EVM lifters, `Twist` RAM, shielded pools, `StreamingVole` (`d=2`) |
| **B. Prime Field** $\mathcal{A}_{\mathrm{Prime}}(p, e)$ | $\mathbb{F}_p[X]/(f(X))$ ($\deg f = e \ge 1$) | **1-cycle CPU/GPU `u64` mul** ($p_{61} = 2^{61}-2^{54}+1$, retiring duplicate $M_{61}$/Goldilocks primes!) & **8-gas 256-bit EVM `MULMOD`** ($p_{136} = 2^{136}-135$, $e=1$) | $\mathbb{F}_{p_{136}}$ zero-hash EVM GKR sidecar, `dsig-whir` (`Fp61`, `Ext5`), `zkML` tensor sumchecks, `FastBool` |
| **C. Cyclotomic / Subfield Module** $\mathcal{A}_{\mathrm{Cyclo}}(m, H, Q, \kappa)$ | $R = \mathcal{O}_{\mathbb{Q}(\zeta_m)^H}/Q R$, **module rank $\kappa \ge 2$** | **Linearly homomorphic short-norm commitments & PQ encryption**; scales security via **module rank $\kappa$** over bounded ring degree (immune to smooth-subfield tower-filtration asymptotics, Kim Dec 2026 `ePrint 2026/3208`!) | `ML-KEM`/`ML-DSA` ($m=512$), `LatticeFold(m,H,Q,κ)` (`ASCENT` `ePrint 2026/2853` exact-norm compilation), `ThresholdWitnessKem`, `CuckooRbe`, `EpochPIR`, RNS Matrix-FHE |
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
3. **Challenge Field Width (`GF(2^192)` vs `GF(2^320)`):**
   - `GF(2^192)` (3 words = 24 bytes vs 5 words = 40 bytes!) cuts HBM memory-bandwidth traffic by **`40%`** across every sum-check and BaseFold pass while easily exceeding 128-bit RBR/QROM security with per-stage grinding (`b99e032f3`).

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

- **`dsig-whir` (`Fp61 = 2^61 - 2^54 + 1`, `Ext5`, `[DKT26]` Theorem 5.12 Linear-$n$ Johnson Rate-Halving):**
  - Powers native prime-field `zkML` tensor sumchecks, $(3, 5)$ Cauchy–Lagrange `RmfePacking` (`3×` SIMD packed automaton/LUT throughput), and standalone `WhirKeccakVerifier.lean` (`2.80M` L1 gas at `Johnson106_zk`).
- **Breaking the EIP-7623 Calldata Wall — Split Native-`KECCAK256` + Witness-Free $\mathbb{F}_{p_{136}}$ GKR Sidecar ([Archaeology 07 §4](../archaeology/07-qsag-silicon-and-gigabrain-proof-wiring.md)):**
  - Clearing `< 1.40M` Cancun/Pectra L1 gas imposes a hard EIP-7623 calldata ceiling of `34,475` nonzero bytes (`40 gas/nz byte`), ruling out full `WhirKeccak` wrapping (`37.2–57.3 KB` due to a second set of Merkle siblings).
  - Instead, `dwwn` splits binary-spine L1 verification along each substrate's physical superpower:
    1. **1-Tree Direct-Fold `Keccak-256` `PrefixBinPcs` (`ZKU1` `Ext3 = GF(2^192)`, `w = 13`):** Client proves 42 `Keccak-f[1600]` + 6 `TurboSHAKE256` permutations natively in `< 0.35 s` (`21,584 B` at `J106`, `24,216 B` at `J128`). `Jaune` EVM verifies the Fiat–Shamir transcript and 1-tree Steiner multiproof natively via 30-gas `KECCAK256` in **`104k–118k` gas**!
    2. **Zero-Hash $\mathbb{F}_{p_{136}}$ ($p_{136} = 2^{136} - 135$) Karatsuba-Parity GKR Sidecar (`9,422 B < 12 KB`, `< 3.5 ms` prove, `0` HVZK overhead):** Because GKR uses **zero FFTs** and EVM's `MULMOD` costs **8 gas for any $p < 2^{256}$**, the sidecar discharges the `~2,516` `GF(2^192)` muls (`112` `Ext3` cut-wires = `2,688 B`) over 136-bit $\mathbb{F}_{p_{136}}$ (`17 B`/scalar, `73×` cheaper than `Ext5`!) using the witness-free Boolean parity polynomial $\mathrm{xor}_3(x_0,x_1,x_2) = \frac{1-(1-2x_0)(1-2x_1)(1-2x_2)}{2}$ across 5 ternary layers + 1 `AND` layer, reading bottom-layer bits directly from `Jaune`'s authenticated memory via a 12-bit `ADDMOD` LUT (`297.9k` gas total sidecar exec; relayer-attachable with `TV = 0` by Data-Processing Inequality!).
  - **Result (Complete Unbatched 2-in-2-out Shielded L1 Tx, `0` Poseidon):** **`1,269,200` L1 gas (`$0.23`, `31,490 B`) at `EvmJohnson106`** and **`1,374,180` L1 gas (`$0.25`, `34,122 B`) at `EvmJohnson128`**—beating SEAL's Poseidon1 (`4.5M–4.96M` gas) by **`3.5×–3.9×`**!

---

## 4. Regime C: Norm-Graded Parametric Lattice Folding (`LatticeFold(m, H, Q, κ)`)

Unifying `OuterLab` and `PikkuFold` under `AuroraCore`'s norm coeffect $\mathcal{R}_{\text{norm}}$ (`2 · B_acc < q`) and `ProtocolTag.secFloorBits` ([Archaeology 10 §2.1–2.2](../archaeology/10-anti-collage-and-generalization-audit.md)):
1. **Parametric `LatticeFold(m, H, Q, κ)` + `ASCENT` (`ePrint 2026/2853`) Exact-Norm Compilation:**
   - Parameterizes conductor $m$, subfield $H$, single canonical prime $p_{61}$ (eliminating the historical $p_{61}$ vs. $M_{61}$ mismatch in `Phi71LnpLiteZk`!), and **module rank $\kappa \ge 2$**, explicitly distinguishing `secFloorBits = 80` (`Everyday80` fast tier) from `secFloorBits = 128 / 160` (`Standard128 / LongTerm160` custody tiers), while `Akita` public-setup deferral (`ePrint 2026/3289`) cuts recursive guest inner products by `7.23×–9.66×`.
   - Linear projection accumulators without hiding masks are typed `Pub`-witness-only unless wrapped in `UniformBinPcs` / `LatticeFoldZk`.
2. **`FastBool` (`FastBoolSumcheck.lean`, `ePrint 2026/3264`):**
   - 5-layer ternary matrix-chain projection + Cauchy–Schwarz integer lift ($Q_0 + \sqrt{n Q_0} < q$) + hardware `popcount` Hamming/trit Gram folds—proving $2^{30}$ boolean or ternary `{-1, 0, +1}` entries over `Fp61` in ~80 ms with zero bit-decomposition.

---

## 5. Regime D: Causal Half-Tree `StreamingVole` & `MicroVoleith`

- **`MicroVoleith` + `StreamingVole` (`MicroVoleithAndFoldSound.lean`, `StreamingVoleAndKkt.lean`):**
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
