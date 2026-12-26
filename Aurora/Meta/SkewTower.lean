module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Meta.SkewTower.Base
public import Aurora.Meta.SkewTower.Compose
public import Aurora.Meta.SkewTower.Liveness
public import Aurora.Meta.TowerRv64

/-!
# `Aurora.Meta.SkewTower` — Constructive `Type`-Valued Skew Towers of Implementations

Umbrella export for Aurora's constructive `Type`-valued Skew Towers spine and its live machine-table
and RV64 dynamic handover instantiations (`0` Mathlib, `0 Classical.choice`):

- `Aurora.Meta.SkewTower.Base`: `CompCat`, `CompFunctor`, `Bridge`, `Test`, `Trip`, `Returnability`,
  `SkewImpl`, `(B₁ × B₂) ↓ Δ_M` (`composeViaCospan`, `SkewImpl.stack`, `composeSkew`),
  interpretability grades, `Progress`, and `twoFlag_parallel_skew_witness`.
- `Aurora.Meta.SkewTower.Compose`: Niefield roundtrip cell equivalences (`companionCompanion`,
  `companionConjoint`, `conjointCompanion`, `conjointConjoint`), `observabilityCompose`,
  `realizabilityCompose`, constructive interpretability composition, fully faithful
  pullback-to-cospan inclusion (`pullbackHomIso`) + `completeObservation`, and 3-layer stack
  associativity (`regroupBridge`, `undoBridge`, `observationsAgree`, `realizationsAgree`).
- `Aurora.Meta.SkewTower.Liveness`: `BoundedLiveness` and `UniformLiveness` composition
  (`stackBoundedLiveness`, `stackUniformLiveness`), `RunningPreservationWhen` composition
  (`runningPreservationCompose`), `HaltedSoundness` (`haltedSound`,
  `progressRealizability_to_haltedSoundness`), and zero-rollback partial-implementation stitching
  (`stitchSkew`, `stitchSkewExact`, `stitchPartialSkewImpl`).
- `Aurora.Meta.TowerRv64`: `towerRefinementSkew` (`funded st credit` as explicit forward slack),
  aligned 64-bit physical doubleword RV64 `ld`/`sd` lowering (`instrMemT`,
  `towerCollapse_rv64_mem_sound`), graceful PC-miss exit (`handoverAddrProgram`), concrete handover
  recovery (`recoverSailState`), and `rv64_dynamic_handover_stitch_sound`
  (`rv64_store_and_unscheduled_branch_handover_witness`).
-/
