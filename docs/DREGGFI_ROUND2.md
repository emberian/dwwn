# DreggFi round 2 — settlement audit

The ledger installs a result only through the signed entry points. The book,
margin and payout functions compute candidate outcomes. Running a candidate
function on locally constructed roles is useful for arithmetic tests and
does not establish authority over a real wallet.

## What changed

| Finding | Enforced rule | Evidence |
|---|---|---|
| CRT limbs and aggregate balance | The two moduli are 2287828610704211969 and 2299650559726059521. The committed receiver requires rank and mask width at least two, degree at least 256, a positive mask bound at most 2^48 and between 1 and 2^11 legs. Local proofs constrain each signed amount to magnitude at most 2^48. | `p61First_prime` and `p61Second_prime` in the soundness source, `bdlop_crt_ntt`, `checkBdlopAggregate.bounds`, `checkBdlopBatch.no_wrap` and `balance_wire_limits`. |
| Liquidation and recovery | Reject a sale below 95% of the attested price ratio. Round half the collateral and half the debt up, with a one-lot exception for indivisible debt payments. Net same-asset collateral directly. Apply the floor and close limits across the indexed credit scenarios. Recovery needs both parties, a mature slot, zero debt and no live competing claim. | The 100-unit position with debt 8,000,001 refuses an ask of 1. At 95,000 it accepts 42 units and refuses 43. Netting 100 pledged units against 80 debt leaves 20 pledged units, zero debt and no proceeds for a keeper. `settleRecovery_blocked` and the signed sweep test cover early and indebted accounts. |
| Authority and replay | Pin the ledger, clock, program identity, oracle public key and recovery schedule outside the request. Role IDs commit to both the Jorts seed and root. Verify the Standard128 wire against the ledger ID, nonce, slot, vault ID, old commitment and intent. The PDA contributes only inside the guarded transition. | `signed_role_verified`, `settleVenue_checked`, `settleVenue_no_replay`, `authorized_credit` and `swap_needs_attestation`. The signed swap and sweep exercise five independent synthetic keys and reject 31 changes. |
| Launch proceeds | Lock opaque seals and funded budgets. Reveal in the clearing window. Mint only the sold volume. An expired issuer gets the seed back without any inventory. A holder can burn units for their proportional share without an issuer signature. | `launch_expired_issuer_no_phantom`, `redeemLaunch_exact` and `launch_funded_witness`. A one-unit burn against 1,000 outstanding units and 2,100 reserve pays 2, leaves 999 outstanding and preserves 2,098 reserve. |
| Decision markets | Bind the price books, proposal, cover schedule, claim recipient, code generation and ledger domain. The active branch requires a certified KPI with a positive scale. The off branch refunds the committed principal. A pending vote cannot expire back to the issuer. | `decision_active_needs_outcome`, `decision_resolution_sound`, `settleVote_paid` and `settleRatchet_sound`. Both favorable and rejected decisions pay the cover toll. Ratchet installation also checks the kernel judge. |
| Receipt window | Authenticate the foreign recipient tag, epoch, note commitment and absolute index without requiring plaintext. The exact consumed prefix advances the cursor. Later exits use the ledger-pinned current account opening and monotone spent state. | `skipForeignMmrRange_sound`, `historical_exit_unspent`, `historical_exit_no_replay` and `dispatchReceipt_verified`. The regression skips 64 opaque foreign leaves and spends the next local receipt in a later epoch. |

The CRT bound is exact. Twice the largest allowed aggregate magnitude is
2^60, strictly below either limb. The raw commitment arithmetic is shared by
the private opening relation and the public vector verifier. The production
receiver checks each packet against the current root and the fixed proof
policy. The small test matrices exercise only the arithmetic relation.

## Circuit and execution costs

- `natDigest` encodes two 64-bit words in one compression. `wireAccount`
  rejects out-of-range balances and counters. `digest128_roundTrip` checks
  the actual encoded payload. `digest128_doit` assumes a safe one-call
  compressor trace. This does not certify constant-time execution of host
  arbitrary-precision arithmetic.
- `DecisionLock` uses four claim counts, scalar terms and a fixed cubic
  B-spline. The KPI domain is a finite grid. No caller-defined payout
  function is stored in the lock.
- `checkTwoTickClearing` uses a fixed number of supply and demand evaluations
  plus a fixed-width radix pass and a priority traversal. With constant-time
  book access and fixed-width keys this takes linear work in the number of
  orders. `verifyTickKkt_iff_scan` and `checkTwoTickClearing.iff_scan` prove
  both directions against the scan. The full-width grid regression checks
  acceptance and wrong-price rejection. The exhaustive scan remains a
  specification and small-input oracle.

## Integration boundary

The adapter must atomically consume the current state and nonce, authenticate
time and key enrollment, prevent reuse of one-time signing leaves, and
provide funded receipt roots and a fixed asset registry. The indexed
credit path uses a frozen `SharePolicy` and owner-local packets. Ordinary
venue cash is distinct from the indexed pool. Posting a senior order
replaces the lender root until settlement or expiry. Old snapshots may
not be reinstalled. The reserve floor applies to remaining supply after
burns.

The proofs provide conditional commitment binding and exact arithmetic.
They do not certify matrix generation, a concrete Module-SIS hardness
margin, a zero-knowledge compiler for the entire lending relation, or
the availability of liquidity. The verifier still needs a deployment
that satisfies its local proof soundness and witness-pullback contracts.
The ledger can enforce a minimum price and authorize netting without
guaranteeing that every liquidation will attract a buyer.

## Verification

The remote Lean driver agreed with all 59,765 Python expectations across
13 families, including 36,731 auction rows, 1,470 balance rows, 864
liquidation transitions, 67 same-asset cases and 578 foreclosure cases.
A separate cone test matched all 11,952 rows. Signed decision tests covered
vote, rejection, active, missing KPI and off-condition paths.

The focused Linux build included the signed dispatcher, governance adapter,
round-two regressions, decision ratchet, signed floor and the differential
driver. The final scope passed a 133-module lint check with 2,812 user theorems and zero errors. The shared umbrella
build was interrupted while rebuilding other projects in the same batch.
The differential comparisons used the JSON handler from the remote Lean
module. No native timing or chain-execution claim follows from those tests.

The earlier targeted kernel mutation run rejected all generated variants for
`checkTwoTickClearing` (2), `checkDreggLendStep` (6) and `checkMandate` (1).
A second audit using the newer mutator exercised 3, 8 and 16 sites
respectively. Eleven mandate variants were inconclusive and none was
reported as surviving. The committed aggregate gate rejected both variants
in the audit including its downstream opening proofs. The separate receipt
audit reported 76 killed or refuted, 24 inconclusive and zero surviving.
The concrete signature and Keccak libraries have transitive choice
dependencies. The ordinary lint result is distinct from a proof of
choice-freedom for every transitive dependency.

For the senior order book, `postSeniorOrder` and `commitSeniorPwl` check
a signed clearing frame against a pinned ledger and an independently supplied
slot. The arithmetic fixture exercises `proposeSeniorPwl`. That fixture does
not establish the authenticity of an external price feed.

The original round-one Python program embeds the old arithmetic and
asserts its old outcomes. It has no import or call to a revised Lean
checker. These measurements come from the current executable definitions.
No lattice forgery routine was run. There is no claim that the old program
reported seven rejected cases.

For a fresh remote build, run the following in the project environment.
The Mathlib field certificates use the separate soundness workspace.

```sh
lake build Aurora.Protocol.DreggFiRound2Checks Aurora.Protocol.DreggFi.GovernedSettlement Aurora.Protocol.DreggFi.SignedFloor aurora-lint aurora-pbt
.lake/build/bin/aurora-lint --modules Aurora.Protocol.DreggFiRound2Checks Aurora.Protocol.DreggFi.GovernedSettlement Aurora.Protocol.DreggFi.SignedFloor
.lake/build/bin/aurora-pbt --samples 1000
python3 tools/dreggfi_diffo.py --driver .lake/build/bin/aurora-pbt
uv run tools/check_dreggfi_wire.py
lake env uv run tools/check_decision.py
lake env python3 tools/share_cone_diffo.py --lean --only bands sales sale_limits
(cd soundness && lake build AuroraSoundness.ConcreteFields)
```
