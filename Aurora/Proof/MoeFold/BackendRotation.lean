module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.MoeFold.ForwardLayers
public import Aurora.Proof.FoldCore.BackendAndBinaryTowers
public import Aurora.Prob.OwlAgility

public section
namespace Aurora.Proof.MoeFold

open Aurora.Core.Syntax Aurora.Proof.MBP Aurora.Proof.FoldCore Aurora.Prob.OwlAgility

/-- Assumption coverage for the SHA3-based codeword, VOLE and module-SIS
implementations. A transparent witness needs no cryptographic assumption. -/
@[expose] def moeKeyCovers (vk : AgileVk) : AssumptionCone → Bool
  | .clearExact => true
  | .hashRomQrom _ => decide (.sha3Qrom ∈ vk.cone)
  | .voleSymmetric _ => decide (.volePrg ∈ vk.cone)
  | .moduleSis .. => decide (.moduleSisKappaGe2 ∈ vk.cone)

/-- Use only a registered destination key that covers the routed backend.
Replaying a prior fold under a successor key requires the entire key history
to remain live, even when its last link discarded an old assumption. -/
@[expose] def runRotatedMoeFold {R : Type} {e : Nat} {a b : AgileVk}
    (reg : AgilityRegistry) (keys : GenealogyChain a b) (pol : DispatchPolicy)
    (C : CommRingModel R) (ch : R) (layers : List (MoeLayerSpec R e))
    (st : MoeLayerFoldState R) : Option (UInt64 × ProofBackendSpec × MoeLayerFoldState R) :=
  let backend := routeProofBackend pol
  if keys.valid reg.deprecated && decide (b ∈ reg.vks) && moeKeyCovers b backend.assumption then
    some (b.vkId, backend, runMoeForwardL2 C ch layers st)
  else none

/-- Retirement rejects exactly those previously accepted folds whose
historical key chain used the retired primitive. The surviving run has the
same endpoint key, dispatched backend and Horner accumulator. -/
theorem rotatedMoeFold_minimal_invalidation {R : Type} {e : Nat} {a b : AgileVk}
    (reg : AgilityRegistry) (keys : GenealogyChain a b) (pol : DispatchPolicy)
    (C : CommRingModel R) (ch : R) (layers : List (MoeLayerSpec R e))
    (st : MoeLayerFoldState R) (tag : CryptoPrimitiveTag)
    (out : UInt64 × ProofBackendSpec × MoeLayerFoldState R)
    (ok : runRotatedMoeFold reg keys pol C ch layers st = some out) :
    b.assetId = a.assetId ∧ b.floorDigest = a.floorDigest ∧
    runRotatedMoeFold (deprecateAssumption tag reg) keys pol C ch layers st =
      if tag ∈ keys.cones then none else some out := by
  have floor := genealogyChain_preserves_floor keys
  refine ⟨floor.1, floor.2.1, ?_⟩
  dsimp only [runRotatedMoeFold] at ok ⊢
  split at ok
  · rename_i admitted
    simp only [Bool.and_eq_true] at admitted
    have revoked := genealogyChain_minimal_invalidation keys reg tag admitted.1.1
    have stillRegistered : decide (b ∈ (deprecateAssumption tag reg).vks) = true := admitted.1.2
    rw [stillRegistered, admitted.2, Bool.and_true, Bool.and_true, ok]
    by_cases h : tag ∈ keys.cones
    · rw [revoked.mpr h, ite_eq_left h]
      rfl
    · rw [ite_eq_right h]
      cases hv : keys.valid (deprecateAssumption tag reg).deprecated with
      | false => exact (h (revoked.mp hv)).elim
      | true => rfl
  · contradiction

end Aurora.Proof.MoeFold
end
