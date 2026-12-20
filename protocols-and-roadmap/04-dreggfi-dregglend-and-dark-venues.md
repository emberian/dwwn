# 04 — DreggFi Moonshot Architecture: Superfluid Shielded Balance Sheets, DreggLend, and Primal-Dual Dark Markets

**Position in stack:** Unified post-quantum financial state machine, portfolio-cross-margined private credit (`DreggLend`), superfluid hypothecated AMMs (`Flow`, `am-AMM`, `Orbital`, `pm-AMM`, Dark Prop-AMMs), continuous B-spline dark futarchy, verifiable alpha vaults (`ZK-Sharpe`), and viewing-key-free origin provenance (`L5a`, `GNU AGPL-3.0`).  
**Connects to:** [Normative Architecture](../ARCHITECTURE.md) · [WORKDAG](../WORKDAG.toml) · [01 — Authmesh, Shielded Multi-Chain Value & `(t, N)` Economics](01-authmesh-dreggfi-and-onion.md) · [02 — `< 1.5×` MoE `zkML` & POA](02-verifiable-confidential-ai-poa.md) · [Foundations 02: Coeffects](../foundations/02-skewrig-fip-and-memory.md) · [Foundations 05: UC & `AuroraOwl`](../foundations/05-uc-agility-evolution-and-open-world.md) · [Proof Machine 02: Oracle Algebra & Hiding](../proof-machine/02-oracle-algebra-and-hiding.md) · [Proof Machine 03: Multi-Algebra Backends](../proof-machine/03-multi-algebra-backends.md) · [Proof Machine 04: Receivers & Chains](../proof-machine/04-receivers-recursion-and-chains.md) · [Semantic OS 03: `PendingCut`, `Soonvar`s & Portals](../semantic-os/03-open-world-soonvars-and-portals.md) · [`Aurora/Protocol/DreggFiSpine.lean`](../Aurora/Protocol/DreggFiSpine.lean)

---

## 1. Cold-Water Autopsy: Why Existing DeFi and Dark-Market Designs Break

Modern on-chain finance is trapped between two broken extremes: **transparent custodial contract silos** that bleed users to MEV, stop-hunting, and Loss-Versus-Rebalancing (LVR), and **private UTXO or MPC dark pools** that cannot sustain cross-margined credit, passive LP capital, or post-quantum state scaling.

### 1.1 Cryptographic State & Matching Failure Modes

| Paradigm | Representative Constructions | Fatal Structural Limit |
|---|---|---|
| **Global UTXO Nullifier-Tree Venues** | Zcash, Aztec, Penumbra, Railgun | Permanent $O(N_{\text{tx}})$ validator nullifier-set growth; continuous margin, standing rate orders, and delegated risk mandates force repeated burn/re-mint contention over shared pool notes. |
| **Pairwise MPC / TEE / Single-Solver Dark Pools** | Renegade (`arXiv:2609.27100`), single-solver intent pools (`SoK` `arXiv:2610.12535`), non-homomorphic hash-note solvers | Pairwise 2PC leaks counterparty match existence and Partial-Fill sizes across sequential handshakes; single-solver witnesses holding `users : Fin k → Account m` reintroduce an omniscient plaintext operator. |
| **Lattice UPK & Trapdoor Dynamic Accumulators** | PQ-Quisquis, `KLN` (`ePrint 2025/1099`), keyless GSW (`ePrint 2022/1368`, `2023/1830`), `MVC` (`2024/027`) | LWE re-randomizable UPKs suffer **stranger decoy-noise griefing** (attackers pick an offline slot as decoy until $\|\mathbf{e}\| \ge q/2$ freezes funds); `KLN` keeps accumulator root $A_t$ invariant on `Add(x)`, allowing a `T_A` holder to forge phantom coins; keyless GSW requires $> 100\text{ MB}$ witness-update broadcasts; `MVC` requires a trapdoor `BASIS` CRS. |
| **Pairing/AGM Account Trees** | `Bonsai` (`ePrint 2026/1987`) | Relies on `KZG` + `ZK-PARI` in the Algebraic Group Model (non-PQ, trusted setup), even though its *stateless MMR + recipient cursor/bitmap* state machine requires only a collision-resistant hash and a succinct argument. |
| **Fragmented Public DeFi Silos** | Aave v3/v4, Uniswap/Curve, closed-source Solana Prop-AMMs, binary-TWAP Futarchy, public bonding-curve launches | Public liquidation cliffs invite whale stop-hunting cascades; fixed 5–15% liquidation bonuses gift borrower equity to MEV bots; kinked utilization curves lag volatility; passive AMMs bleed LVR; Prop-AMMs lock out external LPs via custodial MM god-keys; public conditional TWAPs are thin-book manipulable; slot-0 launches reward Jito bundle snipers. |

### 1.2 The Unifying `DreggFi` Thesis

In conventional DeFi, lending, spot AMMs, batch/flow auctions, proprietary market making, options/outcomes, governance futarchy, and token launches live in **separate custodial contracts** with siloed collateral.

The shared interfaces are a custody commitment, a share-denominated settlement ledger and a family of checked clearing rules. Credit settlement uses a public header and a table of 32-byte vault digests. Individual credit openings belong to their respective owners. Public venue books and separately funded compartments have distinct state and authorization rules.

1. **Replay state.** A vault retains a receipt cursor and bitmap. One-epoch exit burns and durable credit revocations have different retention requirements.
2. **Per-vault lending proofs.** The receiver consumes signed commitments, public headers and local proofs. Section 2.2 specifies what remains public. Cross-venue privacy and end-to-end proof compilation are deployment targets.
3. **Disjoint share titles.** Each issued share should belong to one inventory bucket. The target accounting identity is

   $$S_{\text{issued}}=S_{\text{free}}+S_{\text{pledged}}+S_{\text{escrow}}+S_{\text{floor}}+S_{\text{stripBacking}}.$$

   Splitting a lot removes the parent shares from free inventory. Market escrow, floor backing and transfer of a free share each have distinct settlement rules. Global reconciliation across all venues still needs a deployment-level registry. Immediate share transfer does not guarantee immediate redemption into the underlying.
4. **"Verify, Don't Find" Convex Kernel:** Off-chain solvers and market makers run arbitrary continuous optimization; on-chain verifiers check compact $O(n + m)$ **primal-dual KKT / Farkas / Carathéodory duality-gap certificates** (`primal = dual` with exact integer delivery checks and `PendingCut` residual roll for non-integral rational crossings).

---

## 2. The Unified Post-Quantum Balance Sheet & Zero-Omniscience Settlement Spine

### 2.1 `32 B` `BonsaiVault`, Stateless `Keccak` MMR, `Tachyon` Exit Windows, and `P12`/`P13` Custody

Each participant (user, fund, LP pool, or autonomous `POA` agent) holds a persistent **`32`-byte `Keccak-256` `BonsaiVault` digest**:

$$\mathsf{VaultDigest} \;=\; H_{\text{Keccak}}\bigl(\mathsf{vaultId},\; \mathsf{custody}_{2/3},\; \mathsf{portfolioRoot},\; \mathsf{ordersAndTriggersRoot},\; \mathsf{mmrCursor},\; \mathsf{spentBitmap}_{64},\; \mathsf{mandateDigest}\bigr)$$

- **Non-Custodial 2-of-3 `ThreeKeyCustody` (`P12` & `P13`):**
  Every vault binds three distinct post-quantum verification keys (`JortsKeccak256` `868 B` 1-TX or `ML-DSA`): `[programPda, ownerKey, peerOrRecoveryKey]`.
  - **`p12_no_vault_moves_on_program_alone`:** `programPda` alone never satisfies the 2-of-3 threshold; a compromised or upgraded program cannot sweep idle vaults.
  - **`p13_parties_recover_without_program`:** `ownerKey + peerOrRecoveryKey` authorize full off-program asset recovery after `now ≥ expirySlot` without `programPda` participation.
- **Stateless `Keccak` MMR Receipt Consumption (`0` Global Receipt-Nullifier DB & Foreign-Leaf Skip):**
  Cross-vault fills, lending disbursements, and dividends append public routing headers $(\mathsf{recipientTag}, \mathsf{epoch}, \mathsf{noteCommit})$ to an append-only `Keccak` MMR whose on-chain footprint is solely its $O(\log N)$ frontier peaks (`MmrFrontier`). Recipients advance `mmrCursor` across foreign leaves (`recipientTag ≠ vaultId`) without secret openings (preventing 64-leaf foreign-traffic deadlocks), mark own leaves in `spentBitmap` (`receipts_never_reopen`), and explicitly skip dust via `waiveMmrReceipt` (`waiver_no_credit_no_replay`).
- **`Tachyon` 1-Epoch Pruned Walk-Away Nullifiers:**
  For bearer notes and unilateral exits decoupled from a persistent `vaultId`, epoch-scoped nullifiers $\eta_e = \mathsf{PRF}_k(\rho \parallel e)$ live in an active 1-epoch on-chain window (`tachyon_single_epoch`), while historical non-spend across pruned epochs is folded via untrusted Oblivious Syncing Services (`OSS`) into a single `FoldAcc` accumulator.

### 2.2 What the lending receiver sees

[LocalLend](../Aurora/Protocol/DreggFi/LocalLend.lean) gives one prover a `LocalLendTransition`. It opens one prior wallet, its free senior and junior shares, and its paired strip lots. Its instructions run on that opening. The final digest covers custody, salt, balances, debt units, time, and the strip quantity, strike and maturity for each asset. The signed message includes both digests, the commitment and a clearing certificate over domain, slot, expiry, cone and both pool headers. All signed natural fields must fit their wire encoding.

Each owner sends a packet containing a vault ID, old and new digests and an ephemeral commitment. For each asset the four signed columns are

$$v_i=(\Delta(\text{cash}+\text{posted}),\;\Delta\text{scaledDebt},\;\Delta(\text{freeSenior}+\text{lockedSenior}),\;\Delta\text{junior}).$$

[LendBatch](../Aurora/Protocol/DreggFi/LendBatch.lean) checks live old roots, distinct IDs, local proof acceptance, frozen indices and the public commitment equation. With $C_i=A[v_i,r_i]$, it checks $\sum C_i=A[v_{\rm header},r_*]\pmod q$. The header uses **old minus new** idle cash and **new minus old** debt and share counts. A pledge only moves cash between two locations in one wallet. A split only moves a senior title into strip backing. Both moves have zero net flow.

[PublicBalance](../Aurora/Protocol/DreggFi/PublicBalance.lean) bounds the claimed aggregate mask independently of the hidden masks. For an accepted batch, `localLend_fold_solvent` gives exact integer agreement of all columns and masks plus solvency, or the explicit nonzero-mod-$q$ difference of the two short openings. The production checks use rank and mask count at least two, degree at least 256, $q>2^{121}$, at most $2^{11}$ packets, and absolute flow and individual mask bounds at most $2^{48}$. The difference bound is $2k\,2^{48}$. These are arithmetic bounds. Deployment still needs a reviewed parameter set, matrix generation, randomness and secure aggregation.

The public state retains the new header and digest index. The list of leg openings in the proof is existential in `Prop`. No runtime credit receiver takes a plaintext account roster. The public deltas, identifiers, timing and signer policy remain observable. With only one participant, the header itself reveals that participant's net changes. The [spine](../Aurora/Protocol/DreggFiSpine.lean) makes local proof soundness explicit via `Pulls`. A concrete private WHIR or BinPcs reduction and recursive folding are open work. Separate public venue and senior-order adapters can still take plaintext rosters.

### 2.3 Depth-0 Covered Linear-LWE Demand Discovery & The `AuroraOwl` 3-Tier Privacy Dial

How does an epoch discover the market-clearing price/rate vector $\pi^*$ when no solver sees individual limit prices or quantities?

- **Collusion-Resistant & Dropout-Live Excess-Demand Summation (`0` FHE Bootstrapping):**
  Encrypting individual orders $\mathbf{z}_i$ directly under a static committee threshold LWE key would allow $t$ colluding committee members to silently decrypt individual orders offline. Instead, each trader masks their monotone demand vector $\mathbf{z}_i + \mathbf{m}_i$ with a one-time mask whose seed $s_i$ is `(t, N)` secret-shared alongside a micro-bond:
  - *Online fast path:* active traders cancel $\sum_{i \in \text{live}} \mathbf{m}_i$ in 2 rounds (`N-of-N` committee collusion learns **`0` bits** of individual $\mathbf{z}_i$);
  - *Dropout recovery:* the `(t, N)` quorum reconstructs $s_j$ **only** for participants $j$ who commit in Round 1 and abort Round 2 (slashing $j$'s micro-bond), combining `N-of-N` online privacy with `100%` dropout liveness.
- **Pre-Funded LP Cover Capacity (`coverFill_invariant_of_counterparty_book`):**
  Pre-committed LP / `am-AMM` / `Orbital` liquidity curves $\mathbf{Z}_{\text{cover}}$ are added before aggregate opening $\mathbf{Z}_{\text{agg}} = \mathbf{Z}_{\text{cover}} + \sum_i \mathbf{z}_i$. Within the funded cover capacity, buyer fills are observationally independent of counterparty book emptiness; demand exceeding cover capacity either clears at the common batch price or queues/refunds explicitly.
- **Compiler-Enforced 3-Tier Privacy Dial (`AuroraOwl`):**
  Every venue instantiates a static `PrivacyTier ∈ {Open, Shielded, Dark}` checked by `AuroraOwl` noninterference:
  - `Open`: public books & vaults (`0` ZK prover overhead, pure primal-dual KKT verification);
  - `Shielded`: private `BonsaiVault` balances, private margin cliffs, and unlinkable settlements against public aggregate pool curves;
  - `Dark`: private orders, covered depth-0 LWE aggregate demand discovery, and batch-isolated origin sets.

---

## 3. DreggLend credit and liquidity

### 3.1 Fractional utilization and loss priority

[ShareAndConeCredit](../Aurora/Protocol/DreggFi/ShareAndConeCredit.lean) is the credit entry point for `VenueOp.lending`. Its `ShareLedger` contains indexed totals, digest roots, a rate cursor per asset and funded backstop inventory. The covered roster model in `DreggLend.lean` checks $D\le C$ after a draw, so $D+2q\le C$ before drawing $q$. It serves as a reference for older venue tests. The shared credit dispatch instead uses the following balance sheet in [FractionalPool](../Aurora/Protocol/DreggFi/FractionalPool.lean), with $R=10^{27}$.

$$C+\lfloor DI_b/R\rfloor\;\ge\;\lceil S I_s/R\rceil+\lceil J I_j/R\rceil+B.$$

Here $C$ is idle cash, $D$ is scaled debt, $S,J$ are issued senior and junior shares, and $B$ is a first-loss book buffer. A pool with ten deposited units can draw nine, leaving one liquid unit and a nine-unit receivable. [LendExamples](../Aurora/Protocol/DreggFi/LendExamples.lean) checks that draw for an arbitrary matrix at the production dimensions, with fixture hash and authorization functions. Redeeming two units would still require more cash. Each individual draw and redemption must fit the starting idle balance. A simultaneous deposit cannot pre-fund an oversized individual order.

[ShareMath](../Aurora/Protocol/DreggFi/ShareMath.lean) proves that arbitrary partitions of mints and redemptions cannot extract dust at a fixed index. Minted shares and redemption payouts round down. Borrow units and the cash to burn chosen repayment units round up. The bootstrap price is one virtual asset per $10^6$ virtual shares. Unsolicited cash does not reprice the index, and admission rejects zero-share mints. A virtual offset alone can still give zero shares, as [Axient §4.8, eq. 23](https://arxiv.org/abs/2608.00647) illustrates. The opening quote and the flow cap together limit a single initial mint to $\lfloor 2^{48}/10^6\rfloor=281{,}474{,}976$ underlying atoms. A registry must choose units accordingly or support wider encoding.

[BatchBudget](../Aurora/Protocol/DreggFi/BatchBudget.lean) prices each local leg before aggregation. For signed changes $(c,d,s,j)$ it requires

$$c\le\lfloor d I_b/R\rfloor+\lfloor -s I_s/R\rfloor+\lfloor -j I_j/R\rfloor.$$

Separate floors cover independent rounding carries. Summing the inequality and applying the four header equalities proves successor solvency from the initial book. `dreggLend_fractional_balance_sheet_solvent` also covers interest and loss epochs. Only increases in the aggregate receivable can fund interest. Foreclosure removes the **change in aggregate floor value** net of paid proceeds, which can differ by an atom from the borrower's rounded obligation. Loss hits buffer, then junior, then senior. The remaining claims are priced by affordable indices without changing owners' share counts. Unallocatable rounding residual returns to the buffer. `senior_tranche_insulated_up_to_junior_plus_buffer` preserves both senior index and due amount through the exact boundary. A zero-index series cannot be revived by accrual.

### 3.2 Scenario margin and hedges

[RiskCone](../Aurora/Protocol/DreggFi/RiskCone.lean) checks 1–32 attested vertices. At a row, let $L$ be pledged inventory plus funded senior and paired-strip value, and $D$ be upward-rounded obligations. Free wallet cash and first-loss junior claims do not secure this loan. The row computes

$$b\cdot L-a\cdot D-\max(0,\;c_L\cdot L+c_D\cdot D-u_L\cdot L-u_D\cdot D).$$

Separate bid and ask marks matter. Netting equal long and short quantities before haircuts can erase an additive-LTV shortfall. Each threshold test is equivalent to two linear inequalities. Repeating a price row with different concentration coefficients implements a maximum of linear charges. The required cash margin is positively homogeneous and subadditive. This is a worst-loss test in the spirit of the [SPAN example in Artzner et al. §3.1](https://people.math.ethz.ch/`delbaen/ftp/preprints/CoherentMF.pdf). Computing [discrete CVaR](https://sites.math.washington.edu/`rtr/papers/rtr187-CVaR2.pdf) would additionally require scenario probabilities and a tail budget.

`scenarioCone_dominates_additiveLtv_and_frees_hedges` has two conditional conclusions.

* A row at least as adverse as the worst bid/ask corner of the independent haircut box implies the additive test for all portfolios. Two lots of each of two assets at 80% support 3.2 units of debt value. A joint fall to 40% leaves only 1.6 against three owed. `scenarioCone_strict_crash` rejects it.
* If every row bounds adverse basis by $\epsilon$ per matched lot and the residual concentration charge by $h$, margin for $N$ lots is at most $N(\epsilon+h)$. The zero-charge witness needs seven units for seven long versus fourteen short. A broad independent box imposes a floor on that spread. Adding a correlated row cannot remove an already binding box constraint.

[Chitra, Diamandis, Sheng, Sterle and Yusubov §4](https://arxiv.org/abs/2502.06028) optimize fee income against hedging risk and costs. Their equation 13 gives the frictionless hedge. In §4.1 the covariance inequality must retain the actual correlation. The exact non-increase condition is $\operatorname{Var}(H)+2\operatorname{Cov}(P,H)\le0$. Two unit variances and covariance $-1/4$ satisfy the proposed four-times bound yet give combined variance $3/2$. The vertex proof uses no such inference.

### 3.3 Rates, clearing and paired strips

[RateStrips](../Aurora/Protocol/DreggFi/RateStrips.lean) uses the zero-recovery expected-payoff equation of [Madugula, Esteva de la Rosa and Shankar §3.2](https://arxiv.org/abs/2607.04178). Solving $(1-p)(1+r)=1+y$ gives $r=(y+p)/(1-p)$. The following are explicit interval policies, with ratios scaled to ray units in the code.

* The default proxy is variance divided by variance plus squared cushion, rounded up. A zero cushion or survival rounded to zero rejects the quote.
* Utilization divides booked debt by booked debt plus idle cash net of the book buffer, clipped to one tick below one. The scarcity target is $y=0.01 U/(1-U)$. The buffer affects the quote and does not constitute a segregated cash account.
* A nonempty two-tick Flow book adds the uniform spread. An empty book adds zero. At fixed cushion, spread and opening index, increasing variance or utilization weakly increases the accepted borrow index. This comparative static says nothing about demand after a shock. The book prices marginal demand. A fill alone does not advance principal. Junior income is weighted by its marked claim times one plus a premium. The oracle binds the rate interval, asset, inputs, book and fills.

An accepted arithmetic quote near full utilization can exceed the 128-bit unsigned field in the signed message. `resetRate` refuses to wrap. If every stale asset has a scheduled, valid but unrepresentable quote, `canClear` permits recovery only with nondecreasing idle cash, nonincreasing debt and unchanged share totals in every column. These restrictions apply to the batch totals. The existing pricing, margin and signature checks remain active. The rate cursor stays put until a representable reset succeeds. The closed `full_utilization_cure` regression checks a fully drawn pool, a repayment, a rejected withdrawal and an invalid quote.

This choice differs from [Morpho AdaptiveCurveIRM](https://github.com/morpho-org/morpho-blue-irm/blob/main/src/adaptive-curve-irm/AdaptiveCurveIrm.sol), which evolves a target rate using normalized utilization error. [Aave V4](https://aave.com/docs/aave-v4/positions/conditions) applies collateral-dependent user premiums over a base rate. Here the common rate and local cone are distinct. As with [Euler EVC deferred checks](https://docs.euler.finance/concepts/core/evc/), risk-increasing instructions must leave the final position healthy, even when individual intermediate steps need not.

Following [Nadkarni and Viswanath, definitions 3–5](https://arxiv.org/abs/2505.22784), a split removes free shares and locks one lot per asset. Its strike and maturity are committed. At the maturity slot compute a single funded value $V=\lfloor sI_T/R\rfloor$. Principal is $\min(V,\lfloor sI_0/R\rfloor)$ and yield is the residual. A loss can impair principal. `pt_plus_yt_recombines_exact` and `pt_yt_accepted_in_riskCone` prevent double credit. The current vault holds both rights together, permits paired merge, and checks available cash at exercise. Independent transfers and a market for term strips remain future work.

### 3.4 Scheduled deleveraging and uniform-price foreclosure

[ConeLiquidation](../Aurora/Protocol/DreggFi/ConeLiquidation.lean) authenticates the committed band, current slot, custody quorum and stress frame. The three cases distinguish an order being released from an order being filled.

| State | Executable result |
|---|---|
| Healthy at or above warning | No sale order. |
| At or above critical and below warning | An opened Soonvar releases a one-slot sell order with the committed rate cap. Missed slots add no capacity. |
| Below critical | Larger lots continue capped sales. Only the last indivisible lot can close the lien with a loss. The signed ask continues to apply. |

The ask must satisfy the 95% gross mark ratio in every attested row. Order size is capped at half the collateral rounded up, with separate debt-value caps on the order and the fill and an allowance for one indivisible unit. The submitted quantity is clipped by collateral and affordable debt at the signed ask. A higher execution tick can still exceed the debt-value cap. Same-asset offset burns affordable scaled debt directly. For a sale, the public backstop must fund the quote, receive the sold quantity and authorize the same book. The debtor receives the full residual after payment. `hardForeclosure_waterfall_exact` requires exhausted collateral and no competing lien for a shortfall. Neither execution path charges a fixed liquidation bonus.

A discontinuous gap can skip the warning band entirely. `gap_releases` covers both branches for every lot count. Only the final lot can produce an immediate write-off under the close cap. The proofs give no guarantee of bids, execution time, absence of all MEV, or offline delivery of the vault opening. A mandate, servicing agent and timely oracle remain operational dependencies. An offline witness capsule, multi-lien resolution and forced sale of outstanding senior lots are separate targets.

### 3.5 Cash-flow credit and durable default records

[CreditCompartment](../Aurora/Protocol/DreggFi/CreditCompartment.lean) consumes an authenticated `pqtlsn` verifier result pinned to server, extraction template, denomination, credential and observation window. Each draw needs a fresh session, a clean-history threshold, both parties' authorization and dedicated junior cash. With at least two verified net flows $F_i$, the draw is bounded by $\min(J_{\rm idle},\min_i\lfloor F_i\,\text{advanceBps}/10000\rfloor)$. The general pool never funds the line. `seniorGeneralPool_zero_unbacked_exposure` preserves the entire ambient state, total cash and the junior ledger including cumulative write-offs.

A full repayment strictly before expiry advances the counter once. The clean receipt uses a fresh private pad. Its masking theorem concerns the receipt alone. At the first valid step at or after expiry, an outstanding amount overrides even a late repayment and releases a deterministic credential tag. `defaultNullifier_iff_uncured_past_expiry` states both directions. The [epoch burn window](../Aurora/Protocol/DreggFi/Receipts.lean) can rotate. A separate authenticated revocation registry persists across epochs. The ledger must schedule the step and share the registry across compartments. The standalone compartment transition takes authenticated parties and state as inputs. The public retail batch does not perform TLS verification.

A session-uniqueness test cannot establish that two different receipts cover different revenue. Production still needs authenticated extraction, global obligor-group and aged-receivable caps, encumbrance checks, and disjoint junior funding. A default tag has no recovery value on the pool balance sheet.

---

## 4. Share-backed Flow, managed pools and dark liquidity

[SuperfluidAmmAndFlow](../Aurora/Protocol/DreggFi/SuperfluidAmmAndFlow.lean) connects market execution to [the lender opening](../Aurora/Protocol/DreggFi/LendVault.lean). A market spends `LendVault.senior`. Its temporary `seniorView` puts those shares in the venue's spendable columns. Settlement writes only the resulting senior balances back. The original cash, debt, collateral, junior tranche and strip lots stay in place. The view has no independent spending authority. The ledger must authenticate the opening, exclusive live locks, policy, header, slot and signers for this transition and replace them atomically.

For one asset and index $I$, the exact underlying claim on $s$ shares is $sI/10^{27}$. Keep the numerator until redemption. [SeniorShares](../Aurora/Protocol/DreggFi/SeniorShares.lean) proves that redistribution preserves the sum at any fixed index, even after a write-down. During a funded accrual $I' = I + r$, each resting share earns the same increment as each free share. For inventory $a$ and escrow $b$ the gain is exactly $(a+b)r$ in ray units. `superfluid_amm_earns_lending_index` gives the decomposition. `funded_market_earns` derives the balance from an actual senior debit and accepted `PoolAsset.step`, and bounds the combined claim by the booked senior liability. An expired lock returns shares at their current value. This says nothing about the immediate availability of underlying cash.

The lender adapters check a solvent, unexpired, frozen header with positive indices, the participating balances against issuance, and the resulting scenario margin. Locked orders leave the free balance, so a borrower cannot count the same capital twice. An account already underwater may still recover expired shares. The global disjoint allocation of all issued shares across other venues is a ledger invariant.

### 4.1 Rational Flow and multilateral clearing

[Flow Trading](https://cramton.umd.edu/papers2020-2024/budish-cramton-kyle-lee-malec-flow-trading.pdf) uses flow rates and integrates inverse demand to measure as-bid surplus. In [FlowPwl](../Aurora/Protocol/DreggFi/FlowPwl.lean), each tranche has cap $Q>0$, inverse slope $s>0$ and endpoints $h=\ell+sQ$. Choose a common tick scale that clears rational slope denominators. Bids take $\operatorname{clip}((h-p)/s,0,Q)$, asks take $\operatorname{clip}((p-\ell)/s,0,Q)$. Superpose tranches for more knots. `PwlOrder.restrict` preserves intercept and slope when remaining capacity falls.

With common denominator $D>0$, the price is $P/D$ ticks and rate $x_i/D$. Let $w_i$ be the signed portfolio column, $b_i$ the intercept and $\pi$ the vector of price numerators. The verifier checks
$$
 0\le x_i\le DQ_i,\qquad Wx=0,\qquad
 g_i=Db_i-w_i^\top\pi-s_ix_i,\qquad
 x_i>0\Rightarrow g_i\ge0,\qquad x_i<DQ_i\Rightarrow g_i\le0.
$$
For one pair use $(w,b)=(1,h)$ for bids and $(-1,-\ell)$ for asks. `checkFlowPwlCert` takes linear arithmetic work with no division or tick scan. `flowPwl_unique_equilibrium_and_kkt_optimal` proves unique rates and maximum $\sum_i(b_i q_i-s_i q_i^2/2)$ over **all** balanced rational competitors, including those with a different denominator. Price is unique when binding orders block deviations in both directions. One interior tranche suffices. A flat clearing interval can have several prices. `flowPwl_rational_crossing` constructs the root within a common affine cell with strict opposite endpoint signs. With a bid $9-2q$ and ask $2+q$ the result is $p=13/3$, $q=7/3$.

[Multilateral](../Aurora/Protocol/DreggFi/Multilateral.lean) accepts arbitrary signed baskets and allows zero slopes. `multilateral_zeroGap` equates the scaled primal objective and its tangent dual bound. `multilateral_kkt_zeroGap_implies_globalOptimum` uses cancellation of the common asset prices to compare every feasible vector. Dense checking is $O(mn)$, linear in the weight matrix. [BasketSettlement](../Aurora/Protocol/DreggFi/BasketSettlement.lean) separately checks distinct owners, funding and the payment column. Its three-way ring delivers three shares per leg over two slots. `seniorBasket` applies the result to lender positions.

[Funded delivery](../Aurora/Protocol/DreggFi/PwlSettlement.lean) uses a fixed duration $T$ and $F$ ticks per quote share. A seller reserves at least $TQ$ goods and a buyer reserves $B$ with $FB\ge TQh$. The exact atomic transfers satisfy $D u_i=T x_i$ and $DF c_i=P u_i$. Unrepresentable transfers fail the batch without rounding. In the [Flow ledger](../Aurora/Protocol/DreggFi/FlowLedger.lean), every roster member must have a matching live order. Once the interval ends, settlement before expiry consumes the locks and refunds change. Expiry enables local reclaim. A new interval needs new funding. `settled_senior_pwl` conserves the projected wallet plus escrow totals for each asset at every index.

The [spine](../Aurora/Protocol/DreggFiSpine.lean) routes ordinary accounts through `VenueOp.clearPwl`. The lender route has a separate root lifecycle. `postSeniorOrder` checks the signed terms and replaces the normal lender root with a commitment to the domain, debited opening, order and lock. The **whole opening is reserved** during this window, so use a dedicated trading vault if the owner needs concurrent credit operations. `commitSeniorPwl` authenticates the oracle frame for this domain and slot. Its arithmetic step, `proposeSeniorPwl`, checks each live commitment against the current credit index, stages the share transfers, rechecks margin and replaces all participating roots. `expireSeniorOrder` instead restores the original share count to that owner. Neither operation issues a second balance to a public venue wallet. The full roster is an arithmetic witness here. Distributed private proving for this batch remains a separate integration.

### 4.2 Rent rebates and concentrated stable liquidity

[Adams et al.](https://arxiv.org/abs/2403.03367) fix manager and rent $K$ slots ahead. [Harberger](../Aurora/Protocol/DreggFi/Harberger.lean) uses an irrevocable rolling calendar. A funded raise reserves at least $K$ rents. The displaced bidder recovers only the unbooked tail. Each tick moves one matured payment into the fixed-unit LP pool. For $M$ LP units, $A$ initial senior shares and paid rent $R$, the resulting claim per unit is $(A+R)I'/(M\cdot10^{27})$. `amAmm_harberger_rent_monotone_lp_index` also proves total rent-account conservation. If a competitive bid enters within $C<K$ slots and the clock keeps advancing, `amAmm_censorship_bounded_takeover` gives activation within $C+K<2K$ slots despite subsequent bids. Indefinite exclusion is outside this guarantee.

[Managed settlement](../Aurora/Protocol/DreggFi/HarbergerSettlement.lean) authenticates bidder and manager roles using the registered custody policies. Each direction has a bounded fee. The trader gets the largest integral output preserving the constant product after fees. The active manager receives its fee, or the pool retains it when idle. Rent can rebate arbitrage value. The accounting theorem makes no forecast of realized loss versus rebalancing (LVR).

[Orbital](https://www.paradigm.xyz/writing/orbital) places reserves on $\sum_i(R-x_i)^2=R^2$, with $0\le x_i\le R$ and $\sum_i x_i\le S$. Rescale rational witnesses to integers. The [segment verifier](../Aurora/Protocol/DreggFi/Orbital.lean) checks the inventory split and each rim's normalized plane against the interior projection. With scaled squared perpendicular lengths $I,B$ and $W=m\sum x_i^2-(\sum x_i)^2$, it requires $W\ge I+B$ and $(W-I-B)^2=4IB$. The inequality rejects the extraneous branch introduced by squaring. Reclassify ticks when crossing a plane.

**Freezing a coordinate needs additional permission.** At the symmetric single-depeg extremum, pinning $x_j$ while retaining the original plane permits no finite healthy-only swap (`orbital_old_cap_rigid`). DreggFi preserves the sphere and freezes $x_j$ but authorizes plane $S+L$ on that slice. Given two distinct healthy coins and an admissible lot, `orbital_singleAsset_depeg_isolates_healthy_subspace` constructs a positive trade. For $R=15,S=20,L=4$, $(10,5,5)$ can move to $(10,13,1)$ with the first coordinate fixed. `isolatedTrade` keeps the same approved policy and conserves every pool-plus-trader share column. Multiple depegs and common-issuer limits require separate risk controls.

For binary outcomes, [pm-AMM](https://www.paradigm.xyz/writing/pm-amm) uses $(y-x)\Phi(z)+L\phi(z)-y=0$, $z=(y-x)/L$. Under Gaussian score dynamics, the static design equalizes instantaneous LVR relative to value across probabilities at a fixed time. The rate grows toward expiry. The dynamic variant uses $L(t)=L_0\sqrt{T-t}$. These are research models. The integer certificates above do not implement Gaussian pricing.

### 4.3 Public-LP dark market making

[Solana dealer measurements](https://www.cst.cam.ac.uk/~fms27/papers/2026-Klein-proprietary.pdf#page=45) distinguish inventory-adjusted HumidiFi quotes from the depth tiers used by ZeroFi and Tessera V. [ZeroSwap](https://arxiv.org/abs/2310.09413) targets conditional expected break-even prices. Neither secret code nor an expectation limits the transfer authorized by an individual fill. [PropVault](../Aurora/Protocol/DreggFi/PropVault.lean) checks realized amounts even when the manager and taker cooperate.

LPs enter an unlevered cohort one unit per subscription share before trading opens. The manager's private witness specifies anchor, impact, inventory skew and scale. The public statement binds policy, signer digest, frame and both ledger roots. A maker fill requires program and peer, a taker requires owner and quorum, and delegated withdrawals are disabled. Only a registered claim can redeem after expiry with both pool and LP owner quorums. Each asset pays the floor of the claim's fraction of remaining inventory. Residuals remain for later claims.

Write $O,I$ for outgoing and incoming quantities valued at attested per-share marks, $V'$ for post-fill NAV and $H$ for the high-water mark including the current pre-fill valuation. With fairness, drawdown and stress limits $f,d,s$ in basis points, `propAmm_no_toxic_drain` gives
$$
 V'+O=V+I,\quad 10^4|O-I|\le fO,\quad
 10^4 V'\ge(10^4-d)H,\quad 10^4\operatorname{health}_j\ge(10^4-s)V'\quad\text{for every stress row }j.
$$
`propAmm_drawdown_forever` carries the peak across fills in a cohort. The envelope allows bounded losses. The proof wire rejects any account field, including marked high-water equity, that does not fit in 128 bits. Choose price and quantity units accordingly. It depends on the supplied marks and scenarios and cannot insure oracle errors or guarantee liquidity at exit. `seniorProp` checks the same slot and header as the lending epoch. Hiding the curve requires a realizing private proof backend. Public quotes may reveal information.

### 4.4 Covered demand discovery and the buyer's view

[CoveredDiscovery](../Aurora/Protocol/DreggFi/CoveredDiscovery.lean) packs a signed monotone stencil into the coefficients of a negacyclic module ciphertext of rank at least two. Each encryption adds selected noisy public samples to a scaled message. The evaluator adds the fixed LP ciphertext first, then the accepted trader ciphertexts. It uses no ciphertext products or bootstrapping. For capacity $K$ including cover, magnitude $B$, at most $T$ samples, sample error $E$, scale $\Delta$ and modulus $q$, the check requires $2KTE<\Delta$ and $(2KB+1)\Delta\le q$. `covered_sum_correct` proves exact signed recovery without assuming noise cancellation.

[DiscoveryPrice](../Aurora/Protocol/DreggFi/DiscoveryPrice.lean) checks increasing knot prices, monotonicity, authenticated backing and live locks. On each interval the left buy quantity times the right price must fit the quote escrow. This covers a possible interior maximum. The first nonpositive excess sample either gives a zero directly or brackets a root for exact rational interpolation. The result prices that stencil. Settlement still verifies the original orders and exact atomic deliveries. The ledger must reserve each lock exclusively. The arithmetic proof leaves randomness generation, threshold opening, proof realization and cryptographic confidentiality to the deployment.

The [funded-house example](https://doi.org/10.5281/zenodo.25318967) separates award from dispatch. `empty_book_invariance` fixes a funded quote and proves equality of the **buyer's account result** with arbitrary suppliers, no suppliers or no aggregate opening. Supplier receipts, future inventory, timing and the aggregate itself can change. In the closed witness the opened vector goes from $(0,-4)$ to $(1,-7)$ while the buyer still buys four units for twelve. An exact opened total can therefore reveal participation. The [Renegade study](https://arxiv.org/abs/2609.27100) and [matching survey](https://arxiv.org/abs/2610.12535) explain why discovery, release and settlement require separate disclosure guarantees.

---

## 5. Conditional governance, verifiable track records, launch reserves and origin proofs

[The market modules](../Aurora/Protocol/DreggFi/FutarchySharpeProvenance.lean) export executable relations and proofs. [The shared ledger](../Aurora/Protocol/DreggFiSpine.lean) owns current wallets, live locks and the credit header. [Governed settlement](../Aurora/Protocol/DreggFi/GovernedSettlement.lean) consumes the signed ledger result. A private witness belongs at the prover. These relations alone establish neither zero knowledge nor a browser proving time.

### 5.1 Covered cubic B-spline futarchy and the ratchet

[MetaDAO's documented TWAP](https://metadao.com/docs/twaps) limits the size of price updates. Here the proposer locks a schedule before the first report. Each side of every epoch has a fixed volume, stake per lot and reference mark. The registered oracle signs the ledger, lock, previous vault and full window. `coverWindow_complete` proves exact consecutive coverage. `coveredBranch_sound` checks one uniform Flow clearing, matches the offset KPI to its price tick and proves attainable portfolio bounds on both marks. Each mark opens to at most four reachable points of one clamped cubic span. `cubicBSpline_partition` gives the exact denominator $G=g^3$ on grid $g$. The checker uses the convex mixture certificate behind `futarchy_no_dutch_book` instead of a collection of necessary moment inequalities.

Write $w_i=\text{volume}_i\,\text{stake}_i$, $C=\sum_i w_i$, and $P,Q$ for the reference and reported sums of $w_i$ times the signed spline KPI numerator. `futarchy_permit_sound` requires at least two epochs, positive hurdle $h$, both minimum depths, and
$$
Q_A C_R \ge (Q_R+hG C_R) C_A .
$$
A refundable claim alone can cost nothing on the unchosen branch. The separate score bond pays the independent cover vault $\lceil (Q-P)^2/C\rceil$ complete sets on **each** branch. For a finite positive-mass law with calibrated mean, `scoreLoss_is_squared_error` and `futarchy_wash_manipulation_cost_lower_bound` give expected excess quadratic loss $C\Delta^2$ for $\Delta=(Q-P)/C$ in numerator units. A displacement measured in KPI units multiplies this bound by $G^2$. See [Hanson on market scoring](https://mason.gmu.edu/~rhanson/mktscore.pdf) and [Gneiting on mean forecasts](https://arxiv.org/abs/0912.0902).

`clearDecision_paid`, `cleared_manipulation_cost` and `settleVote_paid` connect that rule to the actual escrow debit, the remaining claim reserve and the cover credit on either valid settlement outcome. Only approval emits a `FutarchyDecisionPermit`. The proposer bears the charge. An independent trader shifting the book may impose this cost on the proposer. The economic interpretation requires independent honest cover and a funded, delivered oracle window. These assumptions leave censorship, coordinated ownership, side payments and causal identification outside the result.

`settleRatchet_sound` requires the live proposal, credits cover, consumes the ledger nonce, and advances the installed generation only with the registered action. [`RatchetGate_sound`, `RatchetGate_exit` and `RatchetGate_chain`](../Aurora/Evolution/RatchetGate.lean) check the old and candidate structural digests, parameter image, signature, budget and strict drop, recover the kernel’s bidirectional semantic certificate and carry the original exit through the upgrade. The later signed parent resolution refunds the off-condition claim reserve. `decision_active_needs_outcome` rules out an absent active KPI. `decision_resolution_sound` gives exact bounded liability. Pending claims depend on oracle availability.

### 5.2 Inception-complete Sharpe and copy fills

[OpenAlpha](https://arxiv.org/abs/2506.21809) studies adversarial strategy validation. The [track-record checker](../Aurora/Protocol/DreggFi/ZkSharpe.lean) addresses the separate problem of verifying realized performance. The ledger enrolls the strategy, inception epoch, master ID and ordered distinct roster of Bonsai vault IDs and exchange fingerprints in `InceptionPortfolioAnchor`. At every epoch from inception through the inclusive stop, it authenticates vault openings and committed `pqtlsn` equity bodies. `zkSharpe_no_survivorship_cherrypick` yields the original identities at every epoch or a collision between actual calls in the two root computations. Completeness at enrollment, accurate after-fee valuations, closed cash flows and unique finalized frames are inputs. No root can discover an account omitted before enrollment.

`zkSharpe_trackRecord_sound` derives the signed excess returns from adjacent aggregate equity with one positive common denominator. For $n\ge2$ periods, $T=\sum r_i$ and $V=n\sum r_i^2-T^2$, it requires $T\ge0$ and $0<V\le U$. A hurdle $S$ in basis points passes only if $(10000T)^2\ge S^2U$. This bounds the actual per-period population Sharpe, with no annualization, square root or rounded quotient. `checkWatermark_drawdown` covers every ordered peak and later trough. Every observation meets the minimum AUM and is positive.

`settleSharedCopy_sound` uses the ledger's program and signing directory, Keccak and Jorts. `certifiedCopy_sound` ties the final master vault to the signed pre-trade pool and binds the risk limits and roster to the mandate. `certifiedCopy_enrolled` carries the enrollment guarantee through settlement. `proRata_copyFill_no_frontrun` and `copyFill_pairwise` prove simultaneous master and P12 follower transfers at one price and exact proportional allocations. Nonintegral lots reject the batch. The guarantee covers the participating accounts in that batch.

### 5.3 Uniform launch and the reserve floor

`launch_no_time_priority` fixes the sealed book and shows that any two successful clearing times give the same price, fills and balances. `openFloorLaunch_funded` segregates the seed plus actual sale proceeds. For live supply $S$ and reserve $R$ in senior shares, `burnFloor_exact` pays $\lfloor xR/S\rfloor$ for a holder-authorized burn of $x$ units. The final burn sweeps the residual. The retired series retains the last quote for comparisons and permits no new claims.

A later mint at the original price could dilute holders after yield accrues. `floorMintOk` requires $pS\ge R$ and enforces the cumulative hard cap. `nextSubscription` can raise the uniform subscription price to the current ceiling. `fundFloor_exact` checks a funded lending transfer and `floorRent_paid` moves the actual Harberger lease rebate. [`intrinsicFloor_monotone_nondecreasing`](../Aurora/Protocol/DreggFi/LaunchFloor.lean) proves the scaled reserve quote never falls over any valid schedule including trades and burns. `settleSharedFloor_checked` covers signed ledger steps. `intrinsicFloor_seniorValueRay` uses a nondecreasing senior index while supply stays live. Senior impairments and immediate underlying cash availability require separate loss and liquidity checks.

### 5.4 Viewing-key-free, partitioned origin proofs

[Privacy Pools](https://v1.privacypools.com/whitepaper.pdf) supplies the voluntary association-set model. Following auction-locks Propositions 4–5, [BatchOrigin](../Aurora/Protocol/DreggFi/BatchOrigin.lean) uses the union of **all** positive opposite-side suppliers in a frozen partition. Refunds retain their own sources and zero outputs have none. `originProof_spends_and_delivers` connects escrow consumption to the issued credit. `batchOrigin_funded` proves separate asset conservation in each partition even when the entire epoch shares a price.

`originProof_sound_against_association_root` checks a selected positive credit against a fixed-depth Merkle tree, yielding membership or a pointed path collision. `originProof_all_ancestors` extends this to retained histories. `originVault_all_units_sound` includes both issued legs and the authenticated residual balances. `batchOrigin_peer_taint_isolated` constructs the same valid paths across any two valid batches with the same clean partition. A tainted filled supplier in that partition still affects every positive payout of its asset. The ledger must authenticate the frozen deposits and complete residuals. The witness uses membership paths and requires no viewing key.

### 5.5 Executable checks

Build `Aurora.Protocol.DreggFi.GovernedSettlement` and `Aurora.Protocol.DreggFi.SignedFloor`. Run [the differential driver](../tools/dreggfi_moonshot_checks.py) with `python3 tools/dreggfi_moonshot_checks.py --lean` for exact arithmetic, histories, launch schedules and association paths. Run [the signed settlement fixtures](../tools/check_decision.py) with `lake env uv run tools/check_decision.py` to exercise both vote outcomes, installation and replay, KPI certificates and a certified P12 batch with three distinct signing keys.

---

## 6. Mechanization Matrix & End-to-End Compilation Targets

The following compilation and resource budgets are targets. The Lean credit receiver currently checks the relations described in §§2–3. It leaves backend proof generation and target-specific performance open.
- **Solana BPF Loader v3 (`aurora_dreggfi.so`):** Strict Agave ABI v1 account & duplicate-marker validation, `sol_keccak256` / straight-line verifier execution in **`< 400,000 CU`**, SPL `Token-2022` `TransferChecked` / `BurnChecked` CPI, and `JortsKeccak256` `868 B` 1-TX PQ custody.
- **Ethereum Cancun / Pectra Portal (`aurora_portal.bin`):** `< 24 KB` EIP-170 runtime bytecode, `TSTORE` reentrancy guard, `ERC-4626` virtual-offset share bridge, and `< 1.38M`-gas unbatched $\mathbb{F}_{p_{136}}$ split verifier (`~32k–63k` gas under draft EIP-8288).
- **Client WASM Prover (`< 60 MiB` RAM):** Sub-second local `BonsaiVault` + `BDLOP` leg + `RiskCone` + association-set proof generation in standard WebAuthn-passkey browsers.

| Layer | Rung-1 Mechanized Baseline (`Aurora/Protocol/DreggFi/*`) | Rung-2 Moonshot Mechanization (`Aurora/Protocol/DreggFi/*`) |
|---|---|---|
| **Vault, custody and conservation** | Vault commitments, 2-of-3 custody, receipt windows and epoch burns | `checkBdlopAggregate`, `publicBalance_binding`, `installPackets_exact` and the [full-dimension settlement witness](../Aurora/Protocol/DreggFi/LendExamples.lean). Backend privacy and recursive proof compression remain open. |
| **`DreggLend` credit and risk** | Covered-roster comparisons and price-clearing checks | `localLend_fold_solvent`, `dreggLend_fractional_balance_sheet_solvent`, `scenarioCone_dominates_additiveLtv_and_frees_hedges`, `rate_settlement_monotone`, `pt_plus_yt_recombines_exact`, `hardForeclosure_waterfall_exact` and `defaultNullifier_iff_uncured_past_expiry`. [Exact differential oracle](../tools/share_cone_diffo.py) |
| **Superfluid AMMs & `Flow`** | `twoTick_unique_fills`, `twoTick_maximal_surplus`, `coverFill_invariant_of_counterparty_book`, `mandate_breach_unconstructable` | **Superfluid share-backed `Flow` piecewise-linear rational KKT clearing (`flowPwl_unique_equilibrium_and_kkt_optimal`)**, **multilateral `Cert-F` $m$-asset KKT zero-gap optimality**, **`am-AMM` Harberger LVR-rebate rent monotonicity**, **`Orbital` $N$-asset spherical-cap depeg isolation**, and **`propAmm_no_toxic_drain`** |
| **Futarchy, Alpha, Launch & Provenance** | `launch_cap_floor_forever`, `launch_no_time_priority`, `futarchy_conditional_refund_and_solvency`, `futarchy_no_dutch_book`, `shared_collateral_forever` | `settleRatchet_sound`, `cleared_manipulation_cost`, `settleSharedCopy_sound`, `intrinsicFloor_monotone_nondecreasing`, `settleSharedFloor_checked`, `originVault_all_units_sound` and `batchOrigin_peer_taint_isolated` |
