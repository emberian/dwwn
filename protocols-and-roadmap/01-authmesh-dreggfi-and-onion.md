# 01 — Authmesh, DreggFi, Onion Routing, and Incentive-Compatible Economics

**Position in stack:** Post-quantum key distribution, shielded multi-chain value, anonymous network transport, attested Web2 channels, and court-free tokenomics (`L5a`).  
**Connects to:** [Foundations 02: Coeffects](../foundations/02-skewrig-fip-and-memory.md) · [Proof Machine 03: Backends](../proof-machine/03-multi-algebra-backends.md) · [Semantic OS 03: Soonvars & Portals](../semantic-os/03-open-world-soonvars-and-portals.md) · [02 — Verifiable AI & POA](02-verifiable-confidential-ai-poa.md)

---

## 1. Unified Naming (`ObliviousDirectory`) & The Four-Regime PQ Encryption Synthesis

Zero elliptic curves, zero Poseidon, zero trusted-setup CRS, and zero Evasive-LWE assumptions across all four sender/recipient onboarding states—routed through one client resolver (`PetnameBook` homograph guard $\to$ `ObliviousDirectory`):

1. **One-Step Zero-Reveal `ObliviousNaming` + `7.6 ms` `BsgsSubringEngine` EpochPIR:**
   - Four unified namespace modes: `ScopedSecret(salt256, label)` (`pRHL` non-enumerable), `ScopedPublic`, `WebAttested` (domain / GitHub / Bluesky PDS proved squat-free via `pqtlsn`), and `GlobalHandle` (anti-squat `ClockWheel` lease).
   - Lookups run 1-server subring-automorphism `EpochPIR` (`pir_query_zero_leak_pRHL`), leaking **0 bits** of the social graph to directory mirrors and returning either a cryptographic `Hit` (`ek_mlkem1024`) or a gap-verified `Miss` (`lo < name_key < hi`).
2. **Regime 1 — Registered & Online (`EpochPIR Hit` $\to$ `DRGDISC2`, `1.6–2.1 KB`, `0` Committee):**
   - Standard FIPS 203 `ML-KEM-1024` stealth note encapsulation + uniform `DRGUMEM1` on-chain memo; keys derived directly from hardware FaceID/TouchID `WebAuthn prf` (`0` BIP-39 seed words in `IndexedDB`!).
3. **Regime 2 — Multi-Role / Subtree Broadcast (`DRGRABE1`, `≤ 3.9 KB`, `0` Committee, `0` PKG):**
   - Shared-$U$ `ML-KEM-1024` policy broadcast up to 12 `Authmesh` roles / `Umem` prefix delegates in 0.08 ms; unbounded-depth `SemBook`/`.zolean` policies use $O(1)$-noise `SemVm`-gated blind share extraction (`0` LWE circuit-noise blowup!).
4. **Regime 3 — Unregistered Pre-Onboarding (`EpochPIR Miss` $\to$ `DRGWIBE1`, `64 B` L1, $Q = \infty$):**
   - Pay `github:handle`, `@alice.bsky.social`, or `ember.software` *before* they have ever heard of Dregg!
   - Uses `Ring71` smudged threshold Witness-KEM hardened by a **`Phi71LnpLiteZk` shortness proof $\Pi_{\text{wf}}$** on `(r_c, e_u)` + per-`(gate_id, u_hash)` one-time seat dedup (closing the chosen-$U$ inner-product key-recovery oracle!), `ML-KEM-1024`-blinded share delivery (`0` passive observer leak), **64-byte self-proving `seed_i` fault slashing** (`Unproven` when opening omitted), and **atomic 1st-claim graduation** into `ObliviousDirectory`!
5. **Regime 4 — Air-Gapped Zero-Lookup Sender (`DRGBLE1`, `96 B` On-Chain ZK-DA Cuckoo-BLE):**
   - Refutes the "transparent PQ RBE cannot deploy on blockchains" barrier: static power-of-two merge sub-registries with **3-choice Cuckoo hashing** (ternary tree depth $\ell = 12..14$ vs sparse depth $162$) over `Ring71` Module-BLE (`~45 KB` ciphertext posted to `TensorZoda` DA), paired with a **`96 B` on-chain `(cm || da_root)` anchor** + **hiding `ZKU1` / `Phi71LnpLiteZk` decryptability proof** (guaranteeing grief-free decryptability under `DirectoryRoot` with `0` `p_JL` secret leak; top-down Module-LWE game-hop reduction isolates corrupted Cuckoo roommates via prime-field unit invertibility of $\Delta_g \neq 0$ in $\mathbb{F}_{p_{61}}$!).

---

## 2. Shielded Value (`DRGPOOL5`), Cross-Chain `Ring71` PTLCs, & Dark CoW

- **Zero-Poseidon `DRGPOOL5` Vaults (Dual-Chain Solana + Ethereum):**
  - 4-ary depth-16 (`4^16 = 2^32` leaves) lazy-frontier Keccak/TurboSHAKE note tree, 1-tree `Keccak-256` `PrefixBinPcs` + `9.4 KB` Zero-Hash $\mathbb{F}_{p_{136}}$ GKR Sidecar (**`1,269,200` L1 gas = `$0.23` at `J106` and `1,374,180` L1 gas = `$0.25` at `J128` unbatched in 1 Cancun/Pectra tx**, [Archaeology 07 §4](../archaeology/07-qsag-silicon-and-gigabrain-proof-wiring.md), or `< 250k CU` on Solana), `6,386 B` fixed uniform memos + shielded `cmOut[2]` relayer fee, optional `P_pend` 7-day sender-reclaim bit (deriving the *identical* nullifier as recipient claim!), CREATE2 gasless deposit sweeps, automated `Vm.Log[]` walk-away exit (`0` local state needed), `< 505 ms` multi-threaded browser WASM `Qrom128` Proof-of-Innocence (`< 60 MiB` RAM), and zero-circuit-change Aave V3 yield shares (`DreggFiYieldAdapter`, `V = 10^6` virtual offset + EIP-1153 `TSTORE` mutex).
- **Rolling Partial-Fill `CoReceipt`s & `GR(2^128, 5)` Threshold-RLWE Dark CoW:**
  - Partial fills roll residual `CoReceipt` commitments without pre-split txs or leaked unfilled nullifiers; Frequent Batch Auctions encrypt limit curves under Hensel-lifted Galois-ring `RLWE mod 2^128` cleared with Fenchel-dual `R_farkas` slackness certificates.
- **Unbounded-Hop (`H = \infty`) Constant-Norm `Ring71` PTLCs (`PqPtlcUnboundedHops`):**
  - Hop secrets telescope via `SampleForKey32(s_k; ρ_k)` with $s_k = s_{k+1} \oplus \delta_k$ + zero-hash `FastBool` hop proofs: norm stays $O(1)$ across arbitrarily many intersecting exchange networks with `0`-loss post-settlement `pRHL` unlinkability and terminal `Locked` state guards.

---

## 3. Transport Privacy (`dregg-onion`), 1-RTT `pqtlsn`, Threshold Custody, & `Keygate`

- **`180 B` Triangular-Affine `POLYVAL` SURBs (`dregg-onion`):** Hybrid `ML-KEM-768` Sphinx/HORNET forward circuits + 180-byte single-use blind reply blocks (`21.6×` smaller than classic SURBs!), multi-tick replay windows, and per-stripe `DTIK0001` PayWord relay metering (`0` IP leak on `DRGWIBE1` claims, `DRGPOOL5` spends, or AI queries).
- **Two Complementary Post-Quantum `zkTLS` Modes (`pqtlsn`):**
  1. *1-RTT 2PC/GRAM `X25519MLKEM768` (`RequestSplit::KeyUpdate` header redaction + `ConciseSats0Gram`)*: live today on `gist.githubusercontent.com`, `raw.githubusercontent.com`, `*.github.io`, `*.bsky.network`, and `ember.software` (redacting `Authorization: Bearer ...` so notaries never see OAuth tokens!).
  2. *`O(1)`-Online-MPC Commit-Ciphertext-Then-Open-$K_{\text{server}}$ (`Connection: close`)*: `(t, N)` cohort runs MPC **only** on the handshake + `~1 KB` outbound `POST` (`~6` SHA-256 calls), signs frozen inbound response records `H(req_ct, C_0..C_m)` under threshold `ML-DSA`, and reveals `K_server` so the client decrypts & proves megabytes of streaming LLM SSE locally in microseconds (`0` MPC gates on the response body!).
- **`Cut-the-Hash` + `BeltLatch` Custody & `Keygate` Non-Possession Brokering:**
  - General `(t, N)` pure-Keccak/TurboSHAKE `Cut-the-Hash` evaluates only 4 PRF/chain steps in Silent-PCG MPC (`< 1 ms` public tree assembly, `0` abort leakage) guarded by `BeltLatch` monotone leaf latches (including **`868 B` `Ev80-1TX` `JortsKeccakProfiles`** `WOTS+C` signatures fitting inside Solana's `1,232 B` single-packet MTU and `MacaroonAttenuation` cSHAKE256 bearer attenuation!); `UniformBlindVC` replaces 10–23 MB ZKBoo issuance proofs with `< 280 KB` `ZKU1` selective-disclosure credentials; **`Obend.Polis.ZkCapFold`** decouples offline epoch-free PQ capability delegation folding (Phase 1) from live-epoch $O(\log |R_e|)$ sorted-gap non-revocation presentation (`not_mem_revoked_iff_in_unique_gap`, `0 Classical.choice`), while **`SwissTableExec`** enforces a single uniform `.denied` refusal with zero membership-oracle side channel and **`StatefulGuardrail`** Q16 affine rollback tags algebraically extract committed deposit secrets on any 2-branch equivocation; `Keygate` confines API keys behind `DcborTreeAut` structured tool-call policies (stating literal-prefix hygiene boundaries honestly).

---

## 4. Court-Free, Non-Coercive Whole-System Incentive Compatibility (`$DREGG` Token-2022)

1. **Zero Multi-Round Interactive Bisection Courts:** `Dispute58` (`dreggference-col-dispute`) and `Ed448VerifyCursor` are retired completely:
   - *Mode 0 (Upfront Proof — `0` bond, `0` court):* `DRGPOOL5`, `CoReceipt`, `ZkAurora` `ratchetOptimize`, `Mode B` Spine rotation, Gear 2/3 zkML checkpoints.
   - *Mode 1 (Optimistic Fast-Lane — 1 Unified 1-Tx `SLASH_ATTRIBUTED_FAULT` Entry Point):* Verifies any single-message self-proving falsehood signed under `Jorts`/`ML-DSA-44` (`ScanColumnFault` direct-`b*` mismatch, `PTJ1` droplet strip, `64 B` `DRGWIBE1` `seed_i` share fault, 2-header `BeltLatch` equivocation), **atomically canceling the worker's unsettled tab claim** (so the victim loses **`$0` principal**!), paying `10%` locked to non-worker `TabPayerProof`/finder, and burning **`90%` via Token-2022 `BurnChecked` (opcode 15)**, with unbonding windows pinned past active ticket horizons (`Atlas 13c` closed).
2. **Zero Barrier to Solo Workers & Layerless Peers:** P2P `Lair`-to-`Lair` turns need `0` `$DREGG`; `$0`-bond newcomers work immediately on Mode-0 jobs + probation shadow slots (`shadowSlot_sybil_zero_critical_stall`) + micro-stripe VaR, auto-compounding organically; every active duty (`WIBE`/`pqtlsn` seats, `ZODA` seeders, onion relays) earns in-band `PayWord` micro-fees on valid delivery; and bonds never back unattributable passive collusion (privacy against untrusted servers rests on mathematics: local `Lair` ZK + 1-server $C_{127}^{(7)}$ Matrix-FHE).
3. **Three Organic `$DREGG` Roles:** (i) Refundable `SpaceBank` backing on public handles/mounts/`S_floor`, (ii) `OperatorBond` (`min(bond, cap) · isqrt(clean_epochs + 1)`) + `(B, T)` `SchedCtx` QoS weight on the managed `(k + r)` SLA router, and (iii) `0%`-surcharge settlement on pooled router/liquidity surfaces (while happy-path `USDC`/`SOL` fees fund `builderTreasury`).
