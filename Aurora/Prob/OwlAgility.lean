module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prob.OwlAgility.Genealogy
public import Aurora.Prob.OwlAgility.Emulation
public import Aurora.Prob.OwlAgility.PublicFlow

/-!
# `Aurora.Prob.OwlAgility` — Bunched Open-World UC Emulation & `Genealogy` Cryptographic Agility

Mechanizes `AuroraOwl` with **zero Mathlib** and **zero `Classical.choice`** on all computational
definitions:

1. **Bunched Open-World UC Emulation (`UcModule`, `UcSim`, `UcEnv`, `ConeActive`, `UcEmulates`)**:
   - Models stateful reactive modules `UcModule In Out` with independent internal coin spaces,
     asynchronous randomized open-world environments `UcEnv In Out`, and reactive simulators
     `UcSim InA OutA InB OutB` with independent simulator coin spaces;
   - Models bunched parallel framing `parFrame M Frame` with disjoint Cartesian state
     `M.State × Frame.State` and independent product coins permitting arbitrary asynchronous
     interleaving across turns;
   - Makes assumption cones `cone : List CryptoPrimitiveTag` load-bearing via `ConeActive
     deprecated cone` inside `UcEmulates`, proving **`ucEmulates_trans`** (sequential composition
     `S₁.comp S₂` adds distinguishing advantages `ε₁ + ε₂` and concatenates assumption cones
     `C₁ ++ C₂`), **`ucEmulates_bunched_frame`** (framing any independent capability service
     `Frame` alongside `M₁` preserves UC emulation with **identical** advantage bound `ε` and zero
     global interference), **`deprecateAssumption_revokes_ucEmulates`** (deprecating any `tag ∈ cone`
     revokes `UcEmulates` while preserving orthogonal cones), and **`ucEmulates_otp_channel_witness`**
     (a concrete 1-bit OTP channel emulated with exact `0` TV distance by a non-identity simulator
     `otpChannelSim ≠ UcSim.id Bool Bool`, immediately revoked upon deprecating `.volePrg`).

2. **`Judge/Genealogy` Cryptographic Agility & Minimal Assumption-Cone Invalidation**:
   - Models cryptographic assumption tags `CryptoPrimitiveTag` (`sha3Qrom`, `moduleSisKappaGe2`,
     `rlweRankGe2`, `volePrg`, `rank1SmoothRingSis`, etc.), agile verification keys `AgileVk`
     carrying explicit `cone`, `assetId`, and `floorDigest : Hash256`, and `AgilityRegistry`;
   - Proves **`deprecateAssumption_minimal_invalidation`**: deprecating `tag` (e.g., retiring
     `rank1SmoothRingSis`) invalidates a previously valid VK **if and only if** `tag ∈ vk.cone`
     (zero collateral invalidation of `sha3Qrom` or `moduleSisKappaGe2` VKs);
   - Proves **`agileEpochUpgrade_preserves_assetId_and_floor`**: rolling multi-epoch migration
     from `vkOld` to `vkNew` preserves `assetId` fungibility and `floorDigest` exit reachability
     while eliminating compromised assumptions.
-/
