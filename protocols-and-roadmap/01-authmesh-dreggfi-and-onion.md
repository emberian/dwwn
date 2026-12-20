# 01 — Authmesh, Shielded Multi-Chain Value, Onion Routing, and Incentive-Compatible Economics

**Position in stack:** Post-quantum key distribution, shielded multi-chain value, anonymous network transport, attested Web2 channels, and court-free tokenomics (`L5a`).  
**Connects to:** [Foundations 02: Coeffects](../foundations/02-skewrig-fip-and-memory.md) · [Foundations 05: UC & `AuroraOwl`](../foundations/05-uc-agility-evolution-and-open-world.md) · [Proof Machine 03: Parametric Algebras](../proof-machine/03-multi-algebra-backends.md) · [Semantic OS 03: Soonvars & Portals](../semantic-os/03-open-world-soonvars-and-portals.md) · [02 — Verifiable AI & POA](02-verifiable-confidential-ai-poa.md) · [Archaeology 10 — Anti-Collage Audit](../archaeology/10-anti-collage-and-generalization-audit.md) · [Archaeology 12 — `AuroraProb` & `AuroraOwl`](../archaeology/12-probabilistic-bunched-logic-and-owl-crypto.md)

---

## 1. Unified Naming (`ObliviousDirectory`) & Four-Profile Post-Quantum Encryption

Zero elliptic curves, zero Poseidon, zero trusted-setup CRS, and zero Evasive-LWE assumptions across all four sender/recipient onboarding states—routed through one client resolver (`PetnameBook` homograph guard $\to$ `ObliviousDirectory`) and tagged on the wire by content-addressed `ProtocolTag(family, algRegimeDigest, schemaDigest, secFloorBits)`:

1. **One-Step Zero-Reveal `ObliviousNaming` + `7.6 ms` `BsgsSubringEngine` EpochPIR:**
   - Four unified namespace modes: `ScopedSecret(salt256, label)` (`AuroraProb` non-enumerable), `ScopedPublic`, `WebAttested` (domain / GitHub / Bluesky PDS proved squat-free via `pqtlsn`), and `GlobalHandle` (anti-squat `ClockWheel` lease).
   - Lookups run 1-server subring-automorphism `EpochPIR` over rank-scaled $\mathcal{A}_{\mathrm{Cyclo}}(m, H, Q, \kappa)$, leaking **0 bits** of the social graph to directory mirrors and returning either a cryptographic `Hit` (`ek_mlkem1024`) or a gap-verified `Miss` (`lo < name_key < hi`).
2. **Profile 1 — Registered & Online (`EpochPIR Hit` $\to$ `StealthKem`, `1.6–2.1 KB`, `0` Committee):**
   - Standard FIPS 203 `ML-KEM-1024` stealth note encapsulation + fixed-length uniform on-chain memo; keys derived directly from hardware FaceID/TouchID `WebAuthn prf` (`0` BIP-39 seed words in `IndexedDB`).
3. **Profile 2 — Small-Group Shared-Randomness Broadcast (`MultiRecipientKem(S)`, `0` Committee, `0` PKG):**
   - Reuses one `1,408 B` `ML-KEM-1024` randomness header `U` across $S$ recipient public keys in $< 0.1\text{ ms}$ (honestly scoped as multi-recipient KEM for small $S$-delegate `Authmesh` sets rather than full tree RBE/ABE; unbounded-depth `.sembook` policies use $O(1)$-noise `SemVm`-gated threshold share extraction or `CuckooRbe` below).
4. **Profile 3 — Unregistered Pre-Onboarding (`EpochPIR Miss` $\to$ `ThresholdWitnessKem(m, H, q, κ)`, `64 B` L1, $Q = \infty$):**
   - Pay `github:handle`, `@alice.bsky.social`, or `example.org` *before* they have ever heard of the network!
   - Uses rank-scaled cyclotomic Module-LWE smudged threshold Witness-KEM over unified canonical prime $p_{61} = 2^{61}-2^{54}+1$ hardened by an **`ASCENT` (`ePrint 2026/2853`) / `UniformBinPcs` shortness proof $\Pi_{\text{wf}}$** on `(r_c, e_u)` (eliminating the legacy $M_{61}$-vs-$p_{61}$ prime mismatch and typechecked in `AuroraOwl` so omitting $\Pi_{\text{wf}}$ is a compile-time error!) + per-`(gate_id, u_hash)` one-time seat dedup, `ML-KEM-1024`-blinded share delivery (`0` passive observer leak), **64-byte self-proving `seed_i` fault slashing**, and **atomic 1st-claim graduation** into `ObliviousDirectory`.
5. **Profile 4 — Air-Gapped Zero-Lookup Sender (`CuckooRbe(m, H, q, κ)`, `96 B` On-Chain ZK-DA Cuckoo-RBE):**
   - Static power-of-two merge sub-registries with **3-choice Cuckoo hashing** (ternary tree depth $\ell = 12..14$ vs. sparse depth $162$) over rank-scaled Module-RBE (`~45 KB` ciphertext posted to `TensorZoda` DA), paired with a **`96 B` on-chain `(cm || da_root)` anchor** + **hiding `UniformBinPcs` decryptability proof** (guaranteeing grief-free decryptability under `DirectoryRoot` with `0` linear-projection secret leak, proved via Module-LWE game-hopping isolating corrupted Cuckoo roommates).

---

## 2. Shielded Value, Cross-Chain Lattice PTLCs, & Galois-Ring Dark CoW

- **Zero-Poseidon Shielded Vaults (Dual-Chain Solana + Ethereum):**
  - 4-ary depth-16 (`4^16 = 2^32` leaves) lazy-frontier Keccak/TurboSHAKE note tree, 1-tree `Keccak-256` `PrefixBinPcs` + `9.4 KB` Zero-Hash $\mathbb{F}_{p_{136}}$ GKR Sidecar (**`1,269,200` L1 gas = `$0.23` at `J106` and `1,374,180` L1 gas = `$0.25` at `J128` unbatched in 1 Cancun/Pectra tx**, dropping automatically to **`~32k–63k` gas** under EIP-8288 `leanPCS` + `MULFIELD 0x1f`, or `< 250k CU` on Solana), `6,386 B` fixed uniform memos + shielded `cmOut[2]` relayer fee, optional `P_pend` 7-day sender-reclaim bit (deriving the *identical* nullifier as recipient claim!), CREATE2 gasless deposit sweeps, automated `Vm.Log[]` walk-away exit (`0` local state needed), `< 505 ms` multi-threaded browser WASM `Qrom128` Proof-of-Innocence (`< 60 MiB` RAM), and zero-circuit-change Aave V3 yield shares (`DreggFiYieldAdapter`, `V = 10^6` virtual offset + EIP-1153 `TSTORE` mutex).
- **Rolling Partial-Fill `CoReceipt`s & Rank-Scaled $\mathcal{A}_{\mathrm{GR}}(2^k, d)$ Module-RLWE Dark CoW:**
  - Partial fills roll residual `CoReceipt` commitments without pre-split txs or leaked unfilled nullifiers; Frequent Batch Auctions encrypt limit curves under Hensel-lifted Galois-ring **Module-RLWE** over $\mathcal{A}_{\mathrm{GR}}(2^{128}, d)$ (scaling security via module rank $\kappa \ge 2$ over bounded ring degree $n \in \{256, 512\}$ rather than rank-1 $n = 8192$, per `Kim ePrint 2026/3208`!) cleared with Fenchel-dual `R_farkas` slackness certificates.
- **Unbounded-Hop (`H = \infty`) Constant-Norm Lattice PTLCs (`PqPtlcUnboundedHops`):**
  - Hop secrets telescope via `SampleForKey32(s_k; ρ_k)` with $s_k = s_{k+1} \oplus \delta_k$ + zero-hash `FastBool` hop proofs: norm stays $O(1)$ across arbitrarily many intersecting exchange networks with `0`-loss post-settlement unlinkability and terminal `Locked` state guards.

---

## 3. Transport Privacy (`dregg-onion`), 1-RTT `pqtlsn`, Threshold Custody, & `Keygate`

- **`180 B` Triangular-Affine `POLYVAL` SURBs (`dregg-onion`):** Hybrid `ML-KEM-768` HORNET forward circuits (`0 B` per-flow relay RAM) + 180-byte single-use blind reply blocks (`21.6×` smaller than classic SURBs!), multi-tick replay windows, and per-stripe PayWord relay metering (`0` IP leak on Witness-KEM claims, shielded spends, or AI queries), typechecked in `AuroraOwl` across hop-isolated `kdf_scope`s.
- **Two Complementary Post-Quantum `zkTLS` Modes (`pqtlsn`, Synthesized via `AuroraChoreo`):**
  1. *1-RTT 2PC/GRAM `X25519MLKEM768` (`RequestSplit::KeyUpdate` header redaction + `ConciseSats0Gram`)*: redacts `Authorization: Bearer ...` in a disjoint `kdf_scope` branch so notaries never see OAuth tokens.
  2. *`O(1)`-Online-MPC Commit-Ciphertext-Then-Open-$K_{\text{server}}$ (`Connection: close`)*: `(t, N)` cohort runs MPC **only** on the handshake + `~1 KB` outbound `POST` (`~6` SHA-256 calls), signs frozen inbound response records `H(req_ct, C_0..C_m)` under threshold `ML-DSA`, and mints linear `OpenPermit` (`[K_server @ Closed] ⊑ ℓ_A` in `AuroraOwl`) so the client decrypts & proves megabytes of streaming LLM SSE locally in microseconds (`0` MPC gates on the response body!).
- **`Cut-the-Hash` + `BeltLatch` Custody & `Keygate` Non-Possession Brokering:**
  - General `(t, N)` pure-Keccak/TurboSHAKE `Cut-the-Hash` evaluates only 4 PRF/chain steps in Silent-PCG MPC (`< 1 ms` public tree assembly, `SD = 0` pre-open abort leakage enforced by `AuroraChoreo` `OpenPermit`) guarded by `BeltLatch` monotone leaf latches—supporting both `secFloorBits = 128/160` (`Qrom128/160`) custody profiles and explicitly labelled `secFloorBits = 80` fast single-packet profiles (`868 B` `Ev80-1TX` fitting Solana's `1,232 B` MTU) plus `MacaroonAttenuation` cSHAKE256 bearer capabilities.
  - `UniformBlindVC` / `SmallWood+` (`ePrint 2026/2880`) shrinks selective-disclosure client credentials to `< 64–280 KB`; `Obend.Polis.ZkCapFold` decouples offline epoch-free PQ capability hop folding from live-epoch $O(\log |R_e|)$ sorted-gap revocation (`0 Classical.choice`); `SwissTableExec` enforces a uniform `.denied` refusal with zero membership-oracle side channel; field-polymorphic **Shamir degree-1 affine double-show tags** ($\mathsf{tag} = s + k \cdot x$) extract committed deposit secrets on any 2-branch rollback; and `Keygate` confines API keys behind `DcborTreeAut` structured tool-call policies.

---

## 4. Court-Free, Chain-Agnostic Incentive Compatibility (`ConservationAsset` Ports)

1. **Zero Multi-Round Interactive Bisection Courts:** Legacy multi-tx bisection courts (`Dispute58`, `Ed448VerifyCursor`) are retired completely:
   - *Mode 0 (Upfront Proof — `0` bond, `0` court):* Shielded spends, `CoReceipt`, `ZkAurora` `ratchetOptimize`, `Mode B` Spine rotation, Gear 2/3 zkML checkpoints.
   - *Mode 1 (Optimistic Fast-Lane — 1 Unified 1-Tx `SLASH_ATTRIBUTED_FAULT` Entry Point):* Verifies any single-message self-proving falsehood signed under PQ custody (`ScanColumnFault` direct-`b*` mismatch, droplet strip mismatch, `64 B` Witness-KEM `seed_i` share fault, 2-header `BeltLatch` or Shamir double-show equivocation), **atomically canceling the worker's unsettled tab claim** (so the victim loses **`$0` principal**!), paying `10%` locked to non-worker `TabPayerProof`/finder, and **burning `90%` through the domain's `ConservationAsset` burn port** (lowered via host `Anchorcall` adapters to Solana SPL Token-2022 `BurnChecked` or Ethereum ERC-20 burn), with unbonding windows pinned past active ticket horizons.
2. **Zero Barrier to Solo Workers & Layerless Peers:** P2P `Lair`-to-`Lair` turns need `0` protocol token; `$0`-bond newcomers work immediately on Mode-0 jobs + probation shadow slots (`shadowSlot_sybil_zero_critical_stall`) + micro-stripe VaR, auto-compounding organically; active duties earn in-band `PayWord` micro-fees on valid delivery; and bonds never back unattributable passive collusion (privacy rests on local `Lair` ZK + 1-server RNS Matrix-FHE).
3. **Organic Utility Roles:** (i) Refundable `SpaceBank` backing on public handles/mounts/`S_floor`, (ii) `OperatorBond` (`min(bond, cap) · isqrt(clean_epochs + 1)`) + `(B, T)` `SchedCtx` QoS weight on managed `(k + r)` SLA routers, and (iii) `0%`-surcharge settlement on pooled router/liquidity surfaces.
