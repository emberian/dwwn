module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Syntax

public section

namespace Aurora.Prob.OwlAgility

open Aurora.Core.Syntax
open Aurora.Proof.MBP

/-- Cryptographic hardness assumption tag tracked in UC emulation cones and agile verification keys. -/
inductive CryptoPrimitiveTag where
  | sha3Qrom
  | moduleSisKappaGe2
  | rlweRankGe2
  | volePrg
  | rank1SmoothRingSis
  | mlKem768
  | mlDsa65
  | blake3Rom
  deriving DecidableEq, Repr, Inhabited

/-- Assumption-cone liveness predicate: every cryptographic primitive in `cone` is absent from
the deprecated policy list `deprecated`. -/
@[expose] def ConeActive (deprecated cone : List CryptoPrimitiveTag) : Prop :=
  ∀ tag ∈ cone, tag ∉ deprecated

/-! ## 2. `Judge/Genealogy` Cryptographic Agility & Minimal Assumption-Cone Invalidation -/

/-- Agile verification key carrying an explicit cryptographic assumption cone, fungible `assetId`,
and immutable exit-reachability `floorDigest : Hash256`. -/
structure AgileVk where
  vkId        : UInt64
  epoch       : Nat
  assetId     : UInt64
  floorDigest : Hash256
  cone        : List CryptoPrimitiveTag
  deriving DecidableEq, Repr, Inhabited

/-- Live cryptographic-agility registry tracking registered VKs and deprecated assumptions. -/
structure AgilityRegistry where
  vks        : List AgileVk
  deprecated : List CryptoPrimitiveTag
  deriving DecidableEq, Repr, Inhabited

/-- Computable admission check: `vk` is valid under `deprecated` iff none of its assumptions are deprecated. -/
@[expose] def vkValid (deprecated : List CryptoPrimitiveTag) (vk : AgileVk) : Bool :=
  vk.cone.all fun t => !memBool t deprecated

/-- Deprecate a single compromised cryptographic assumption `tag` in `reg`. -/
@[expose] def deprecateAssumption (tag : CryptoPrimitiveTag) (reg : AgilityRegistry) :
    AgilityRegistry :=
  { reg with deprecated := tag :: reg.deprecated }

private theorem vkValid_eq_true_iff (deprecated : List CryptoPrimitiveTag) (vk : AgileVk) :
    vkValid deprecated vk = true ↔ ∀ t ∈ vk.cone, t ∉ deprecated := by
  unfold vkValid
  rw [List.all_eq_true]
  constructor
  · intro h t ht
    have hb := h t ht
    rw [Bool.not_eq_true'] at hb
    exact (memBool_eq_false_iff t deprecated).mp hb
  · intro h t ht
    rw [Bool.not_eq_true']
    exact (memBool_eq_false_iff t deprecated).mpr (h t ht)

/-- **Minimal Assumption-Cone Invalidation (`deprecateAssumption_minimal_invalidation`):**
Deprecating assumption `tag` (e.g., retiring `rank1SmoothRingSis` after `ePrint 2026/3208`)
invalidates a previously valid verification key `vk` **if and only if** `tag ∈ vk.cone` —
guaranteeing zero collateral invalidation of orthogonal `sha3Qrom` or `moduleSisKappaGe2` VKs! -/
theorem deprecateAssumption_minimal_invalidation
    (reg : AgilityRegistry) (tag : CryptoPrimitiveTag) (vk : AgileVk)
    (hWasValid : vkValid reg.deprecated vk = true) :
    vkValid (deprecateAssumption tag reg).deprecated vk = false ↔ tag ∈ vk.cone := by
  have hPrev : ∀ t ∈ vk.cone, t ∉ reg.deprecated := (vkValid_eq_true_iff reg.deprecated vk).mp hWasValid
  constructor
  · intro hNowFalse
    by_cases hIn : tag ∈ vk.cone
    · exact hIn
    · exfalso
      have hNowTrue : vkValid (deprecateAssumption tag reg).deprecated vk = true := by
        rw [vkValid_eq_true_iff]
        intro t ht hMem
        cases List.mem_cons.mp hMem with
        | inl hEq => exact hIn (hEq ▸ ht)
        | inr hOld => exact hPrev t ht hOld
      rw [hNowTrue] at hNowFalse
      cases hNowFalse
  · intro hIn
    cases hVal : vkValid (deprecateAssumption tag reg).deprecated vk with
    | false => rfl
    | true =>
      exfalso
      have hNotDep := (vkValid_eq_true_iff _ vk).mp hVal tag hIn
      exact hNotDep (.head _)

/-- Zero-collateral corollary: any previously valid VK with `tag ∉ vk.cone` remains valid after
`deprecateAssumption tag reg`. -/
theorem deprecateAssumption_preserves_orthogonal_vk
    (reg : AgilityRegistry) (tag : CryptoPrimitiveTag) (vk : AgileVk)
    (hWasValid : vkValid reg.deprecated vk = true) (hNotIn : tag ∉ vk.cone) :
    vkValid (deprecateAssumption tag reg).deprecated vk = true := by
  cases hVal : vkValid (deprecateAssumption tag reg).deprecated vk with
  | true => rfl
  | false =>
    exact absurd ((deprecateAssumption_minimal_invalidation reg tag vk hWasValid).mp hVal) hNotIn

/-- Single rolling epoch upgrade step preserving `assetId` fungibility and `floorDigest` exit floor
while advancing epoch and ensuring `vkNew` is valid under `deprecated`. -/
@[expose] def ValidEpochStep (deprecated : List CryptoPrimitiveTag)
    (vkOld vkNew : AgileVk) : Prop :=
  vkOld.epoch < vkNew.epoch ∧
  vkNew.assetId = vkOld.assetId ∧
  vkNew.floorDigest = vkOld.floorDigest ∧
  vkValid deprecated vkNew = true

/-- Multi-epoch rolling migration chain from `vkStart` to `vkEnd` under post-deprecation policy `deprecated`. -/
inductive ValidEpochChain (deprecated : List CryptoPrimitiveTag) :
    AgileVk → AgileVk → Prop where
  | single {vkOld vkNew : AgileVk}
      (hStep : ValidEpochStep deprecated vkOld vkNew) :
      ValidEpochChain deprecated vkOld vkNew
  | step {vkStart vkMid vkEnd : AgileVk}
      (hHead : ValidEpochStep deprecated vkStart vkMid)
      (hTail : ValidEpochChain deprecated vkMid vkEnd) :
      ValidEpochChain deprecated vkStart vkEnd

/-- **Rolling Multi-Epoch Migration Preservation (`agileEpochUpgrade_preserves_assetId_and_floor`):**
Across any multi-epoch migration chain `ValidEpochChain deprecated vkOld vkNew` where
`compromised ∈ deprecated`:
1. `vkNew.assetId = vkOld.assetId` (fungible asset identity preserved),
2. `vkNew.floorDigest = vkOld.floorDigest` (immutable exit-floor digest preserved),
3. `vkOld.epoch < vkNew.epoch` (strict epoch progression),
4. `compromised ∉ vkNew.cone` (compromised primitive fully purged), and
5. `vkValid deprecated vkNew = true` (admitted under the updated agility registry). -/
theorem agileEpochUpgrade_preserves_assetId_and_floor
    {deprecated : List CryptoPrimitiveTag} {vkOld vkNew : AgileVk}
    (compromised : CryptoPrimitiveTag)
    (hComp : compromised ∈ deprecated)
    (hChain : ValidEpochChain deprecated vkOld vkNew) :
    vkNew.assetId = vkOld.assetId ∧
    vkNew.floorDigest = vkOld.floorDigest ∧
    vkOld.epoch < vkNew.epoch ∧
    compromised ∉ vkNew.cone ∧
    vkValid deprecated vkNew = true := by
  induction hChain with
  | @single a b hStep =>
    obtain ⟨hEp, hAsset, hFloor, hValid⟩ := hStep
    have hNotIn : compromised ∉ b.cone := by
      intro hIn
      exact (vkValid_eq_true_iff deprecated b).mp hValid compromised hIn hComp
    exact ⟨hAsset, hFloor, hEp, hNotIn, hValid⟩
  | @step a mid b hHead _ ih =>
    obtain ⟨hEp1, hAsset1, hFloor1, _⟩ := hHead
    obtain ⟨hAsset2, hFloor2, hEp2, hNotIn, hValid⟩ := ih
    exact ⟨hAsset2.trans hAsset1, hFloor2.trans hFloor1, Nat.lt_trans hEp1 hEp2, hNotIn, hValid⟩

/-! ### 2.1 Closed Concrete Agility & 2-Epoch Migration Witnesses -/

@[expose] def sampleFloorDigest : Hash256 :=
  ⟨0x1111222233334444, 0x5555666677778888, 0x9999aaaabbbbcccc, 0xddddeeeeffff0001⟩

@[expose] def legacySmoothSisVk : AgileVk where
  vkId        := 100
  epoch       := 1
  assetId     := 42
  floorDigest := sampleFloorDigest
  cone        := [.sha3Qrom, .rank1SmoothRingSis]

@[expose] def migratedModuleSisVk : AgileVk where
  vkId        := 101
  epoch       := 2
  assetId     := 42
  floorDigest := sampleFloorDigest
  cone        := [.sha3Qrom, .moduleSisKappaGe2]

@[expose] def finalHardenedVk : AgileVk where
  vkId        := 102
  epoch       := 3
  assetId     := 42
  floorDigest := sampleFloorDigest
  cone        := [.sha3Qrom, .moduleSisKappaGe2, .volePrg]

@[expose] def initialAgilityRegistry : AgilityRegistry where
  vks        := [legacySmoothSisVk, migratedModuleSisVk]
  deprecated := []

@[expose] def postRetirementRegistry : AgilityRegistry :=
  deprecateAssumption .rank1SmoothRingSis initialAgilityRegistry

/-- Closed witness establishing `ValidEpochStep`, `ValidEpochChain`, minimal invalidation of
`rank1SmoothRingSis`, zero collateral invalidation of `migratedModuleSisVk`, and 2-epoch
migration preserving `assetId = 42` and `floorDigest`. -/
theorem agility_eprint_retirement_witness :
    ValidEpochStep postRetirementRegistry.deprecated legacySmoothSisVk migratedModuleSisVk ∧
    ValidEpochChain postRetirementRegistry.deprecated legacySmoothSisVk finalHardenedVk ∧
    vkValid postRetirementRegistry.deprecated legacySmoothSisVk = false ∧
    vkValid postRetirementRegistry.deprecated migratedModuleSisVk = true ∧
    finalHardenedVk.assetId = legacySmoothSisVk.assetId ∧
    finalHardenedVk.floorDigest = legacySmoothSisVk.floorDigest := by
  have hStep1 : ValidEpochStep postRetirementRegistry.deprecated legacySmoothSisVk migratedModuleSisVk :=
    ⟨by decide, rfl, rfl, by decide⟩
  have hStep2 : ValidEpochStep postRetirementRegistry.deprecated migratedModuleSisVk finalHardenedVk :=
    ⟨by decide, rfl, rfl, by decide⟩
  exact ⟨hStep1, .step hStep1 (.single hStep2), by decide, by decide, rfl, rfl⟩

/-! ## Labelled successions of verification keys -/

/-- A refinement may discard assumptions. A migration must name the exact
old and new cones, and introduce at least one genuinely new assumption. -/
inductive GenealogyLink (old next : AgileVk) where
  | zeroTrustRefinement (step : ValidEpochStep [] old next)
      (subset : ∀ tag ∈ next.cone, tag ∈ old.cone)
  | assumptionMigration (oldCone newCone : List CryptoPrimitiveTag)
      (step : ValidEpochStep [] old next) (source : oldCone = old.cone)
      (target : newCone = next.cone) (added : ∃ tag ∈ newCone, tag ∉ oldCone)

theorem GenealogyLink.step {a b : AgileVk} (l : GenealogyLink a b) : ValidEpochStep [] a b := by
  cases l with
  | zeroTrustRefinement h _ => exact h
  | assumptionMigration _ _ h _ _ _ => exact h

/-- Endpoints are indices so adjacent links cannot silently change keys.
For historical validation we include genesis as well as all successors. -/
inductive GenealogyChain (start : AgileVk) : AgileVk → Type where
  | genesis : GenealogyChain start start
  | snoc {mid last : AgileVk} (prior : GenealogyChain start mid) (link : GenealogyLink mid last) :
      GenealogyChain start last

@[expose] def GenealogyChain.cones {a : AgileVk} : {b : AgileVk} →
    GenealogyChain a b → List CryptoPrimitiveTag
  | _, .genesis => a.cone
  | b, .snoc prior _ => prior.cones ++ b.cone

@[expose] def GenealogyChain.valid (dep : List CryptoPrimitiveTag) {a : AgileVk} :
    {b : AgileVk} → GenealogyChain a b → Bool
  | _, .genesis => vkValid dep a
  | b, .snoc prior _ => prior.valid dep && vkValid dep b

theorem genealogyChain_valid_iff_all_cones_active {a b : AgileVk}
    (chain : GenealogyChain a b) (dep : List CryptoPrimitiveTag) :
    chain.valid dep = true ↔ ConeActive dep chain.cones := by
  induction chain with
  | genesis => exact vkValid_eq_true_iff _ _
  | @snoc mid last prior link ih =>
    rw [GenealogyChain.valid, Bool.and_eq_true, ih, vkValid_eq_true_iff, GenealogyChain.cones]
    simp only [ConeActive, List.mem_append]
    grind

theorem genealogyChain_preserves_floor {a b : AgileVk} (chain : GenealogyChain a b) :
    b.assetId = a.assetId ∧ b.floorDigest = a.floorDigest ∧ a.epoch ≤ b.epoch := by
  induction chain with
  | genesis => exact ⟨rfl, rfl, Nat.le_refl _⟩
  | snoc prior link ih =>
    obtain ⟨he, ha, hf, _⟩ := link.step
    exact ⟨ha.trans ih.1, hf.trans ih.2.1, Nat.le_trans ih.2.2 (Nat.le_of_lt he)⟩

theorem genealogyChain_minimal_invalidation {a b : AgileVk} (chain : GenealogyChain a b)
    (reg : AgilityRegistry) (tag : CryptoPrimitiveTag) (ok : chain.valid reg.deprecated = true) :
    chain.valid (deprecateAssumption tag reg).deprecated = false ↔ tag ∈ chain.cones := by
  have old := (genealogyChain_valid_iff_all_cones_active chain _).mp ok
  rw [← Bool.not_eq_true, genealogyChain_valid_iff_all_cones_active]
  simp only [deprecateAssumption, ConeActive, List.mem_cons] at *
  grind

@[expose] def sampleGenealogy : GenealogyChain legacySmoothSisVk
    { finalHardenedVk with epoch := 4, vkId := 103, cone := [.sha3Qrom,.moduleSisKappaGe2] } :=
  .snoc (.snoc (.snoc .genesis
    (.assumptionMigration legacySmoothSisVk.cone migratedModuleSisVk.cone
      (show ValidEpochStep [] legacySmoothSisVk migratedModuleSisVk from
        ⟨by decide,rfl,rfl,by decide⟩) rfl rfl ⟨.moduleSisKappaGe2, by decide, by decide⟩))
    (.assumptionMigration migratedModuleSisVk.cone finalHardenedVk.cone
      (show ValidEpochStep [] migratedModuleSisVk finalHardenedVk from
        ⟨by decide,rfl,rfl,by decide⟩) rfl rfl ⟨.volePrg, by decide, by decide⟩))
    (.zeroTrustRefinement ⟨by decide,rfl,rfl,by decide⟩ (by
      intro tag ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> decide))

theorem genealogyChain_witness :
    sampleGenealogy.valid [] = true ∧
    sampleGenealogy.valid postRetirementRegistry.deprecated = false ∧
    sampleGenealogy.valid [.volePrg] = false ∧ sampleGenealogy.valid [.mlKem768] = true :=
  by decide

end Aurora.Prob.OwlAgility

end
