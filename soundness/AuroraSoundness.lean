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
public import AuroraSoundness.ConvexHullFarkasMarkets
public import AuroraSoundness.CompressedOracleQrom
public import AuroraSoundness.ConcreteFields
public import AuroraSoundness.KaratsubaRound
public import AuroraSoundness.HotwireAndCrtLhl
public import AuroraSoundness.MutualCorrelatedAgreement
public import AuroraSoundness.TreeFoldProfile
public import AuroraSoundness.ExecWhirCode
public import AuroraSoundness.ExecWhirFold
public import AuroraSoundness.ExecWhirSoundness
public import AuroraSoundness.ZodaEscapeDa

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
   orthogonality lemma instantiated at 88 rings for `Whiteout`;
4. `AuroraSoundness.MutualCorrelatedAgreement`: proves the Johnson list-size bound
   (`B ≤ ⌊1 / (2 η √ρ)⌋₊`) by double counting and Cauchy–Schwarz, and mutual correlated
   agreement in the unique-decoding regime for linear and Reed–Solomon fold trees and for the
   `[CWYZ26]` affine combiner (`f + (α + β x) g`) with its unconditional `CwyzExceptional` bad-pair
   cardinality bounds (`cwyz26_affine_combiner_udr_badPairs_bound`,
   `cwyz26_exceptional_sharedClose_card_le`, `cwyz26_exceptional_udr_badPairs_bound`),
   characteristic-2 halving pullback, and `s`-round `CwyzHalvingTower` backward extraction
   (`cwyz26_tower_backward_extract`, `cwyz26_tower_extract_or_bad_event`,
   `#B₀ ≤ 2^s * #B_s + (2^(s + 1) - 2)`).
   Every agreement result is inside the unique-decoding radius, where the candidate list has
   at most one element (`rsInterleaved_udr_candidate_unique`);
5. `AuroraSoundness.BunchedLilacEris`: mechanizes Lilac's finite sub-`σ`-algebra Kripke resource
   monoid (`P ∗ Q` via marginal factorization on fixed `Ω` with zero `packPair` coin re-indexing)
   paired with Eris rational error credits (`errCredit ε`), approximate probabilistic wander
   framing across `BiCTree` and `OracleComp` / `UcModule`, and multi-round / `OpeningShipped` OTP HVZK;
6. `AuroraSoundness.CompressedOracleQrom`: unitary matrices on `EuclideanSpace ℂ`, Zhandry's
   compressed-oracle simulation of a `Q`-query run, Walsh–Hadamard purified standard↔compressed
   QROM expectation equivalence (`stdQrom_eq_compQrom_expectation`), and standard-QROM adversary
   output probability bounds of `10 * |Targets| * (Q + 1)² / 2^n` for preimage finding
   (`qrom_preimage_find_prob_le_ten`) and `5 * (Q + 1)³ / 2^n` for hash collision finding
   (`qrom_collision_find_prob_le`).

The HankelAndLayoutMathlib module connects scheduled MBP cuts to matrix rank,
Boolean bank conflicts to binary kernel sizes, and weighted graph cuts to
positive semidefinite Laplacian energy. It also proves strict loss under
coordinate projection for non-collinear Euclidean triangles.

ConcreteFields verifies the executable finite fields and specializes
MutualCorrelatedAgreement. TreeFoldProfile counts exceptional challenge tapes
for the eight-row scalar tree against the executable UDR budget.
HotwireAndCrtLhl proves the polynomial mirror
test, joint row selection bound and statistical hiding on CRT products.

ConvexHullFarkasMarkets proves rational and real pricing duality and
connects executable spline, basis and collateral checks to those bounds.

ExecWhirCode, ExecWhirFold and ExecWhirSoundness import the executable WHIR
verifier's modules. They prove that its committed words form a Reed–Solomon
code, that its 1-table `[1]`, general `cs`-weighted, and Stage-0 2-table
`[1, γ]` row reductions reduce to the binary fold tree in monomial coordinates,
and that high agreement of a folded word (`observeWith [1]`,
`observeWith [1, γ]`, and `CircuitProximity.first`) implies joint unique-decoding
agreement of the old word, outside a counted set of fold challenges.
-/
