module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prob.OwlAgility.Genealogy
public import Aurora.Prob.OwlAgility.Emulation
public import Aurora.Prob.OwlAgility.PublicFlow

/-!
# `Aurora.Prob.OwlAgility` — Budgeted Free-Monad `OracleComp` Emulation & `Genealogy` Cryptographic Agility

Mechanizes `AuroraOwl` with **zero Mathlib** and **zero `Classical.choice`** on all computational
definitions:

1. **Budgeted Free-Monad Oracle Computations & Game-Hopping (`OracleComp`, `OracleHandler`,
   `OracleSim`, `WithinTotalQueries`, `WithinBudget`, `ConeActive`, `OracleEmulates`)**:
   - Models adversaries as explicit polynomial-functor free-monad syntax trees `OracleComp I O α`
     with computable syntactic query counting (`OracleComp.queryCount`) and inductive query budgets
     (`WithinTotalQueries`, `WithinBudget`), eliminating unbounded state-enumeration closures;
   - Interprets computations against randomized stateful handlers `OracleHandler I O` into
     `FinProb.SampleDist α`, proving **`lazyRo_eq_eagerRo_tv_zero`** (lazy on-the-fly random-oracle
     caching produces the exact same `SampleDist α`, `TV = 0`, as pre-sampling a full uniform
     function table `Fin domCard → Fin rngCard`);
   - Proves **`oracleEmulates_trans`** (budgeted reduction composition `S₁.comp S₂` adds advantages
     `ε₁ + ε₂`, scales inner query budgets by `SimWithinAmp`, and concatenates assumption cones
     `C₁ ++ C₂`), **`oracleEmulates_bunched_frame`** (framing any independent disjoint-state handler
     `Frame` preserves `OracleEmulates` with **identical** advantage bound `ε`),
     **`deprecateAssumption_revokes_oracleEmulates`**, **`roPrf_emulates_idealRo_within_budget`**
     (a seeded-RO PRF emulates an independent random function + independent RO within TV
     `qMax / seedCard`), and **`roPrf_overBudget_bruteForce_distinguishes`** (refuting unbounded
     security at `q = 3 > seedCard = 2` with strict `TV > 0`).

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
