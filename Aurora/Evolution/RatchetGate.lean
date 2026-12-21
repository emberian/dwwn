module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.OS.Kernel.Ratchet

set_option autoImplicit false

public section
namespace Aurora.Evolution

open Aurora.Prelude Aurora.OS Aurora.Core Aurora.Core.Umem Aurora.Core.Syntax Aurora.Core.Judge

/-! The gate is the kernel's cost, floor and AST-budget check. On success it
names the exact code and parameter image to install and the next generation.
It carries no governance vote: that conjunct left with the market layer and
is to be designed again. Until then the caller decides who may submit. -/

structure GovernanceInstall where
  code : Hash256
  parameters : Hash256
  generation : Nat
  deriving DecidableEq

variable {Sig : AlgSig} [DigestRegime Sig] {Φ : List (Ty Sig × SecrecyLabel)}
  {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {retTy : Ty Sig} {sec : SecrecyLabel}
  {FloorInv : retTy.denote → ObsState → Prop}
  (old : UpgradeBundle Sig Φ Δ pIn pOut retTy sec)

@[expose] def RatchetGate (model : ExecModel) (budget : Nat) (claim : RatchetCostClaim)
    (sub : RatchetSubmission FloorInv old) (generation : Nat)
    (parameters : Hash256) : Option GovernanceInstall :=
  if old.codeDigest = termStructuralDigest old.term ∧
      checkRatchetBundleCost old model budget claim sub = .ok then
    some ⟨sub.candidate.codeDigest, parameters, generation + 1⟩
  else none

theorem RatchetGate_sound {model : ExecModel} {budget generation : Nat}
    {claim : RatchetCostClaim} {sub : RatchetSubmission FloorInv old}
    {parameters : Hash256} {out : GovernanceInstall}
    (ok : RatchetGate old model budget claim sub generation parameters = some out) :
    out = ⟨termStructuralDigest sub.candidate.term, parameters, generation + 1⟩ ∧
    termNodeCount sub.candidate.term ≤ claim.maxAstNodes ∧
    ∃ cert : ParetoRatchetCert FloorInv old sub.candidate,
      sub.evidence = some cert ∧ 0 < claim.requiredDrop ∧
      bundleMeasure canonicalCostWeights sub.candidate + claim.requiredDrop ≤
        bundleMeasure canonicalCostWeights old := by
  unfold RatchetGate at ok
  split at ok
  · next h =>
    cases ok
    obtain ⟨_, kernel⟩ := h
    obtain ⟨_, nodes, digest, _, c, evidence, _, pos, drop⟩ :=
      checkRatchetBundleCost_sound old model budget claim sub kernel
    refine ⟨?_, nodes, c, evidence, pos, drop⟩
    rw [digest]
  · cases ok

/-- Transport the actual genesis exit across an installation. -/
theorem RatchetGate_exit {model : ExecModel} {budget generation : Nat}
    {claim : RatchetCostClaim} {sub : RatchetSubmission FloorInv old}
    {parameters : Hash256} {out : GovernanceInstall} (live : FloorLiveCert FloorInv old)
    (ok : RatchetGate old model budget claim sub generation parameters = some out) :
    (∀ φ δ st value st' obs, bundleExec sub.candidate φ δ st = (.ok value st', obs) →
      FloorInv value (obsProj st')) ∧
    ∃ st' obs, bundleExec sub.candidate live.exitPhi live.exitDelta live.exitState =
      (.ok live.exitValue st', obs) ∧ obsProj st' = live.exitObs := by
  obtain ⟨_, _, cert, _⟩ := RatchetGate_sound old ok
  let moved := transportFloorLiveCert cert live
  exact ⟨moved.floor_preserved, moved.exit_callable⟩

/-- The installed edge appends the submitted witness to the actual chain,
without resetting its accumulated savings. -/
theorem RatchetGate_chain {model : ExecModel} {budget generation : Nat}
    {claim : RatchetCostClaim} {sub : RatchetSubmission FloorInv old}
    {parameters : Hash256} {out : GovernanceInstall}
    (ok : RatchetGate old model budget claim sub generation parameters = some out)
    {genesis : UpgradeBundle Sig Φ Δ pIn pOut retTy sec}
    (prev : RatchetChain FloorInv genesis old) :
    ∃ chain : RatchetChain FloorInv genesis sub.candidate,
      totalChainDrop prev < totalChainDrop chain := by
  obtain ⟨_, _, cert, _, _, _⟩ := RatchetGate_sound old ok
  exact ⟨.step prev cert, Nat.lt_add_of_pos_right cert.drop_pos⟩

end Aurora.Evolution

end
