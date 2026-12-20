module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.Soundcalc.ArithmeticAndBaseFold
public import Aurora.Proof.Soundcalc.WhirAndProfiles

/-!
# `Aurora.Proof.Soundcalc` — Zero-Mathlib, Zero-`Classical.choice` Concrete Security Accounting

Self-contained exact nonnegative rational arithmetic (`ExactRat`), certified integer/rational
square-root and base-2 logarithm enclosures, and kernel-proved `secBits` security bit bounds for
Aurora's straight-line QROM proof-system portfolio and cryptographic firewalls:

1. **Binary BaseFold (`[CWYZ26]` + `[DP24]`)**: proves the `GF(2^128)` `N = 2^28` folding ceiling
   (`≤ 100b` interactive / `≤ 70b` ROM at `Q_RO = 2^30` regardless of query count), concrete
   `GF(2^192)` `Everyday80` and `GF(2^320)` `Qrom128` profiles, and the `K = 1024` single-coin
   vs. independent-coin claim-batch width floor.
2. **`[DKT26]` Linear-`n` Johnson WHIR, `LiftWHIR` (`m = 8` DEEP Pre-Lift), & `ChaiFan` Refutation**:
   proves SEAL-parity `Johnson106` (`43` queries, `22b` PoW), `Johnson128`, `LiftWHIR` `m = 8`
   DEEP list-pinning bounds, and universal domination of `ChaiFan` by Unique Decoding across
   rates `ρ = 1/4, 1/2`.
3. **`[CDHZ25]` Salted-Merkle QROM State-Restoration & 256-Bit Digest Cliff**: proves that
   256-bit digests hard-cap proven `[CDHZ25]` security at `≤ 51` bits for `Q = 2^64` quantum
   queries, whereas 384-bit (`Digest48`) and 400-bit digests paired with `≥ 265b` RBR clear
   `≥ 128` bits QROM.
4. **`[DKTZ26]` Binary-Additive Beyond-Johnson Firewall**: locks Aurora's `DecodingRegime` to
   `.uniqueDecoding | .provenJohnsonDkt26` and mechanizes the `< 30b` (`N = 2^27`) and `≤ 20b`
   (`N = 2^22`) beyond-Johnson attack witnesses.

Zero `Lean.*` imports, zero Mathlib, zero floats, zero `Classical.choice`, zero `sorryAx`, and
zero compiler-trust hooks (`0` `native_decide`).
-/
