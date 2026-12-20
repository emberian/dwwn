module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.FoldCore.StateRestorationAndSumcheck
public import Aurora.Proof.FoldCore.SealAndHotwire
public import Aurora.Proof.FoldCore.BackendAndBinaryTowers
public import Aurora.Proof.FoldCore.RamAndAccumulator

/-!
# `Aurora.Proof.FoldCore` — Straight-Line QROM Folding, State-Restoration `RbrGhost`, Gruen/SVO Sumcheck, `BitZ`, Hilbert-90, `[CWYZ26]`, `SealC`, `OpeningShipped`, `Hotwire`, `<P | B | Q>` Cut-Folding, & 4-Tier Dispatch

Mechanizes the load-bearing algebraic reductions of Aurora's straight-line ROM/QROM proof spine
over arbitrary constructive `CommRingModel R` carriers (`0` Mathlib, `0 Classical.choice`,
`0` non-QROM rewinding):

1. **Straight-Line `RbrGhost` State-Restoration Counting Bound**:
   - `rbr_round_state_restoration_bound`, `rbr_state_restoration_union_bound`,
     `rbr_state_restoration_doomed_init_round0`: constructive additive counting over
     `Aurora.Proof.PresSquares.RbrGhost` without rewinding exponents.
2. **Gruen `ZeroCheck` $g_1$-Omission (`gruen_omit_g1_reconstruct_exact`, `gruen_reconstructG1_unique`)**:
   Exact division-free reconstruction of $g_1$ from $s = g(0) + g(1)$ and $(g_0, g_2, g_3)$.
3. **Dao–Thaler Small-Value Optimization (`daoThaler_svo_bucket_accum_eq`)**:
   Replaces $N$ full ring multiplications with $N$ bucket additions plus $K$ palette multiplications.
4. **Slot-First `BitZ` v4 `MappedSumcheck` (`mapped_flip_channel_exact`, `mapped_flip_bound_exact`, `mapped_rbrGhost_scale`)**:
   Degree-1 affine realization $1 + b_R \cdot (g - 1) = g^b$ plus bounded-fiber `CoinMapping` RBR scaling.
5. **Frigo–Shelat Char-2 Hilbert-90 1-Square Batch Collapse**:
   - `hilbert90_char2_one_square_collapse`, `frigo_shelat_batched_hilbert90_one_square`,
     `gf2Ext3_frigo_shelat_batched_hilbert90`: proves
     $\sum_k \delta_k^2 (t_k^2 + t_k) = (\sum_k \delta_k t_k)^2 + \sum_k \delta_k^2 t_k$ over any
     characteristic-2 `CommRingModel` and instantiates on `GF2Ext3`.
6. **`[CWYZ26]` Multi-Phase Open `FoldAcc`, Staggered Entry, & Correlated Agreement**:
   `cwyz26_fold_step_sound`, `cwyz26_iterated_k_phase_sound`, `staggered_cwyz_entry_commutes`,
   `cwyz26_mutual_agreement_k_phase`.
7. **`SealC` Blinded Product & QuickSilver 2-Equation Check (`sealC_blinded_product_iff`, `sealC_line_point_bad_challenge_unique`) & `OpeningShipped` (`UniformPlanLayout`, `uniformPlan_padNull_refuses_under5`, `maskUniformPlanSupport_char2_involutive`)**.
8. **`Hotwire` Multilinear Antipodal Mirror Theorem (`hotwire_mirror_unit_basis_exact`, `hotwire_char2_weight3_refuted`), Open RAM Cospan Cancellation (`mergeSparseRamSlots_preserves_strictSort`, `mergeSparseRamSlots_poly_cancel`), Ground-Zero `FoldAcc` & 3-Way `CommitHolder` (`foldAccStep`), & `<P | B | Q>` Cut-Folding (`foldCutCoReceipt_common_cut_sound`)**.
9. **Crypto-Agile 4-Family Proof Dispatch (`PcsBackendFamily`, `AssumptionCone`, `ExtractorRegime`, `ProofBackendSpec`, `routeProofBackend`)**:
   First-class dispatch across `.clearWitness` (`SlbcCheckC`), `.voleInTheHead`, `.hashCodewordBcs`
   (`BinPcs`, `WHIR`/`LiftWHIR`, `TensorZoda`), and `.latticeAjtaiFold` (`Akita`+`Whiteout`,
   pay-per-support/one-hot Ajtai, and threshold `co-Lattice` MPC) with `[LS18]` no-wraparound guard
   `2 * normBound < modulusQ` (`admitted_rejects_moduleSis_wraparound`), proving
   `routeProofBackend_hid_never_clear`, `routeProofBackend_hid_lattice_masked`,
   `routeProofBackend_strictQrom_excludes_rewinding`, `routeProofBackend_lattice_first_class`,
   and `routeProofBackend_admitted`.
-/
