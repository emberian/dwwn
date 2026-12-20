module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.OS.Kernel.Ratchet
public import Aurora.Protocol.DreggFi.CoveredDecision

set_option autoImplicit false

public section
namespace Aurora.Evolution

open Aurora.Prelude Aurora.OS Aurora.Core Aurora.Core.Umem Aurora.Core.Syntax Aurora.Core.Judge
open Aurora.Protocol.DreggFiSpine

/-! A verified vote is an additional conjunct of the kernel judge. The
caller supplies the registered policy, current generation, installed code,
and a receipt from the same atomic ledger transaction. No hash alone is
a decision. The successor names the exact parameter image to install. -/

structure GovernanceInstall where
  code : Hash256
  parameters : Hash256
  generation : Nat
  deriving DecidableEq

variable {Sig : AlgSig} [DigestRegime Sig] {Φ : List (Ty Sig × SecrecyLabel)}
  {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {retTy : Ty Sig} {sec : SecrecyLabel}
  {FloorInv : retTy.denote → ObsState → Prop} {grid : Nat}
  (old : UpgradeBundle Sig Φ Δ pIn pOut retTy sec)

/-- A vote cannot override the floor, the cost drop, or the AST budget. -/
@[expose] def RatchetGate (model : ExecModel) (budget : Nat) (claim : RatchetCostClaim)
    (sub : RatchetSubmission FloorInv old) (registered : FutarchyPolicy) (now generation : Nat)
    (parameters : Hash256) (v : FutarchyDecisionPermit grid) : Option GovernanceInstall :=
  if v.policy = registered ∧ now = registered.close ∧
      verifyVote registered v.previous v.lockRoot v.epochs v.signature = true ∧
      registered.action = ⟨old.codeDigest, sub.candidate.codeDigest, parameters, generation⟩ ∧
      old.codeDigest = termStructuralDigest old.term ∧
      checkRatchetBundleCost old model budget claim sub = .ok then
    some ⟨sub.candidate.codeDigest, parameters, generation + 1⟩
  else none

theorem RatchetGate_sound {model : ExecModel} {budget now generation : Nat}
    {claim : RatchetCostClaim} {sub : RatchetSubmission FloorInv old}
    {registered : FutarchyPolicy} {parameters : Hash256} {v : FutarchyDecisionPermit grid}
    {out : GovernanceInstall}
    (ok : RatchetGate old model budget claim sub registered now generation parameters v = some out) :
    v.policy = registered ∧ now = registered.close ∧
    verifyVote registered v.previous v.lockRoot v.epochs v.signature = true ∧
    checkCoveredDecision registered v.epochs = true ∧
    registered.action = ⟨termStructuralDigest old.term, termStructuralDigest sub.candidate.term,
      parameters, generation⟩ ∧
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
    obtain ⟨policy, time, signed, act, base, kernel⟩ := h
    obtain ⟨_, nodes, digest, _, c, evidence, _, pos, drop⟩ :=
      checkRatchetBundleCost_sound old model budget claim sub kernel
    refine ⟨policy, time, signed, policy ▸ v.approved, ?_, ?_, nodes, c, evidence, pos, drop⟩
    · rw [act, base, digest]
    · rw [digest]
  · cases ok

/-- Transport the actual genesis exit across a governed installation. -/
theorem RatchetGate_exit {model : ExecModel} {budget now generation : Nat}
    {claim : RatchetCostClaim} {sub : RatchetSubmission FloorInv old}
    {registered : FutarchyPolicy} {parameters : Hash256} {v : FutarchyDecisionPermit grid}
    {out : GovernanceInstall} (live : FloorLiveCert FloorInv old)
    (ok : RatchetGate old model budget claim sub registered now generation parameters v = some out) :
    (∀ φ δ st value st' obs, bundleExec sub.candidate φ δ st = (.ok value st', obs) →
      FloorInv value (obsProj st')) ∧
    ∃ st' obs, bundleExec sub.candidate live.exitPhi live.exitDelta live.exitState =
      (.ok live.exitValue st', obs) ∧ obsProj st' = live.exitObs := by
  obtain ⟨_, _, _, _, _, _, _, cert, _⟩ := RatchetGate_sound old ok
  let moved := transportFloorLiveCert cert live
  exact ⟨moved.floor_preserved, moved.exit_callable⟩

/-- In particular, a caller who constructs a favorable transcript in
memory cannot install it without the registered oracle's signature. -/
theorem RatchetGate_unsigned (model : ExecModel) (budget : Nat) (claim : RatchetCostClaim)
    (sub : RatchetSubmission FloorInv old) (registered : FutarchyPolicy) (now generation : Nat)
    (parameters : Hash256) (v : FutarchyDecisionPermit grid) (empty : v.signature = ByteArray.empty) :
    RatchetGate old model budget claim sub registered now generation parameters v = none := by
  unfold RatchetGate
  apply ite_eq_right
  intro h
  have size := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h.2.2.1).2).1
  rw [empty] at size
  exact Bool.false_ne_true size

/-- The installed edge appends the submitted witness to the actual chain,
without resetting its accumulated savings. -/
theorem RatchetGate_chain {model : ExecModel} {budget now generation : Nat}
    {claim : RatchetCostClaim} {sub : RatchetSubmission FloorInv old}
    {registered : FutarchyPolicy} {parameters : Hash256} {v : FutarchyDecisionPermit grid}
    {out : GovernanceInstall}
    (ok : RatchetGate old model budget claim sub registered now generation parameters v = some out)
    {genesis : UpgradeBundle Sig Φ Δ pIn pOut retTy sec}
    (prev : RatchetChain FloorInv genesis old) :
    ∃ chain : RatchetChain FloorInv genesis sub.candidate,
      totalChainDrop prev < totalChainDrop chain := by
  obtain ⟨_, _, _, _, _, _, _, cert, _, _, _⟩ := RatchetGate_sound old ok
  exact ⟨.step prev cert, Nat.lt_add_of_pos_right cert.drop_pos⟩

end Aurora.Evolution

end
