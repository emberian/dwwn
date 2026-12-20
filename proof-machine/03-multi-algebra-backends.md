# 03 — Multi-Algebra Backends Under One Core

**Position in stack:** Concrete arithmetization, commitment, and folding engines (`L2c`). Shows how all four algebraic worlds we built across `dsig-v2`, `panzk`, `hfhss`, and `qsag` instantiate `AuroraCore`'s `L[Σ_alg, R]` + `SplitRed` registry without duplicating infrastructure.  
**Connects to:** [01 — Aff_M & MBPs](01-aff-programs-and-index-mbps.md) · [02 — Oracle Algebra & Hiding](02-oracle-algebra-and-hiding.md) · [04 — Receivers & Chains](04-receivers-recursion-and-chains.md) · [Protocols: Verifiable AI](../protocols-and-roadmap/02-verifiable-confidential-ai-poa.md)

---

## 1. Why Four Algebraic Regimes Exist (Physics, Not Sprawl)

No single ring beats hardware physics on every workload:

| Regime | Base & Challenge Rings | Physical Superpower | Primary Workloads |
|---|---|---|---|
| **A. Binary Tower / LCH Spine** | $\mathbb{F}_2 \subset \mathrm{GF}(2^8)_{\text{AES}} \subset \mathrm{GF}(2^{64}) \subset \mathrm{GF}(2^{192}) / \mathrm{GF}(2^{320})$ | **1 committed bit per bit**, zero-cost XOR/shifts/rotations, hardware `VPCLMULQDQ`/`GFNI`/`PMULL`, 2D RS DA = `TensorZoda` | Bitwise hashes (`Keccak`, `BLAKE3`, `SHA-2`), `SemVm`, RV64/sBPF/EVM lifters, `Twist` RAM, `Pool5` |
| **B. 61-Bit Prime / Quintic WHIR** | $p = 2^{61}-2^{54}+1$ (or $M_{61} = 2^{61}-1$, Goldilocks), $\mathrm{Ext}_5 = \mathbb{F}_p[X]/(X^5-X-5)$ | Native 1-cycle CPU/GPU `u64` mul, **8-gas EVM `MULMOD` + 30-gas `KECCAK256`** (`2.80M` gas ZK verify!), fast radix-4 NTT | Cancun EVM outer wrapper (`WhirKeccakVerifier`), `zkML` tensor sumchecks, `Quintic Hem` sig agg |
| **C. Cyclotomic Lattice Folding** | `Ring71` $= \mathbb{Z}_{p_{61}}[X]/\Phi_{71}(X)$ (field mod $p_{61}$ *or* CRT!), $R_{q_{49}} = \mathbb{Z}_{q_{49}}[X]/(X^{256}+1)$ | **Linearly homomorphic** short-norm commitments, `< 64 KiB` `OuterLab` LaBRADOR compression, `< 10 KiB` `PikkuFold`, PQ IBE/RBE/PTLCs | `OuterLab71` SBF/outer compression, `FastBool` bit/trit lifts, `DRGWIBE1`/`DRGBLE1`/PTLCs, `coAkita71` MPC |
| **D. Streaming Silent-VOLE / IT-MAC** | Half-Tree GGM + `QuickSilver` over $\mathrm{GF}(2^{128})$ / $\mathrm{GF}(2^{320})$ | **`< 1 µs` per-packet causal prove/verify** (`3.56 kHz` real-time!), zero FFTs, tiny prover RAM | Real-time KKT physics (`StreamingVole`), ultra-fast browser/mobile client proofs (`MicroVoleith`) |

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

## 4. Regime C: Norm-Graded Cyclotomic Lattice Folding (`Ring71` & `R_{q_{49}}`)

Typed directly via `AuroraCore`'s norm coeffect $\mathcal{R}_{\text{norm}}$ (`2 · B_acc < q`):
1. **`OuterLab71` (`OuterLabSound.lean` over `Ring71 = Fp61[X]/Φ_71(X)`):**
   - Challenge space $C_{28,9}$ ($\|c\|_1 = 46, \|c\|_2^2 = 64$, power-basis operator norm $\|c\|_{\text{op}} \le 113$), trace-zero hyperplane projection $\pi_{H_0}$, 3-copy JL trace binding ($< 2^{-182}$), and 4-mode `build_next_lane` RLC—compressing arbitrary `SLBC`/inner proofs to **`< 64 KiB`** verifiable with native 1-CU `u64` integer multiplies on Solana SBF (zero-copy PDA accumulator)!
2. **`TTRP-PikkuFold` (`PikkuFoldSound.lean` over `R_{q_{49}}`):**
   - `[LS18]` Gaussian-norm invertible challenge subalgebra ($\|c\|_{\text{op}} \le 18$ certified in Q16 integer arithmetic), `< 10 KiB` linear ring-commitment accumulator—strictly typed `Pub`-witness-only unless wrapped in hiding `ZKU1`/`Phi71LnpLiteZk`!
3. **`FastBool` (`FastBoolSumcheck.lean`, `ePrint 2026/3264`):**
   - 5-layer `(43, 43, 43, 43, 40)` ternary matrix-chain projection + Cauchy–Schwarz integer lift ($Q_0 + \sqrt{n Q_0} < q$) + hardware `popcount` Hamming/trit Gram folds—proving $2^{30}$ boolean or ternary `{-1, 0, +1}` entries over `Fp61` in ~80 ms with zero bit-decomposition!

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
- **Epistemic $\mu$-Calculus, Total Unimodularity & Self-Slashing Guardrails:** Multi-agent `ModalFixpoint` ($E_G, C_G$), Ghouila-Houri `TuAndSos` zero-integrality-gap combinatorial dark-auction certificates, and `StatefulGuardrail` Q16 affine rollback tags (`rollback_reveals_committed_secret` extracting slashable deposit secrets on any 2-branch equivocation with `0` courts!).
