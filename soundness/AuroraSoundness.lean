module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import AuroraSoundness.CommRingBridge
public import AuroraSoundness.SchwartzZippelAndProximity
public import AuroraSoundness.LatticeAndProbGhost
public import AuroraSoundness.HankelAndLayoutMathlib

public import AuroraSoundness.BunchedLilacEris
public import AuroraSoundness.CompressedOracleQrom
public import AuroraSoundness.ConcreteFields
public import AuroraSoundness.HotwireAndCrtLhl
public import AuroraSoundness.MutualCorrelatedAgreement

/-!
# `AuroraSoundness` — Two-Stratum `Mathlib v4.37.1` Ghost-`G` Soundness Library

Umbrella module importing Aurora's Ghost-`G` algebraic and probabilistic soundness bridge:

1. `AuroraSoundness.CommRingBridge`: lifts any zero-Mathlib `Aurora.Proof.MBP.CommRingModel R`
   into a full Mathlib `CommRing R`, bridging `rpow`, `finSum`, `vecDot`, `innerVec`, and
   instantiating `GF2_64`, `GF2_192`, `Fp61`, and `CycloModQ`;
2. `AuroraSoundness.SchwartzZippelAndProximity`: proves univariate/sumcheck round root bounds
   (`RbrGhost` `flip_bound`), Reed–Solomon minimum distance (`TensorZodaCode` & unique-decoding
   recovery), `LiftWHIR` (`m₀ = 8`) DEEP OOD Johnson list-pinning uniqueness, and exact Goldilocks
   cyclic subgroup isomorphism in `Rˣ`;
3. `AuroraSoundness.LatticeAndProbGhost`: lifts `ExactRat`, `QProb`, `SampleDist.tv`, and
   `HvzkStep` bounds into Mathlib `ℚ`, and proves the 2-universal inner-product leftover-hash
   orthogonality lemma instantiated at 88 rings for `Whiteout`.

The HankelAndLayoutMathlib module connects scheduled MBP cuts to matrix rank,
Boolean bank conflicts to binary kernel sizes, and weighted graph cuts to
positive semidefinite Laplacian energy. It also proves strict loss under
coordinate projection for non-collinear Euclidean triangles.

ConcreteFields verifies the executable finite fields and specializes
MutualCorrelatedAgreement. HotwireAndCrtLhl proves the polynomial mirror
test, joint row selection bound and statistical hiding on CRT products.
-/
