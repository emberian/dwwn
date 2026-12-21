module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.OS.Evolution.UpgradeTrace

/-! The constant-folding upgrade as an AURM article. The root contains the
actual cost claim, including every limb of the installed candidate digest.
The join rule requires the checked conversion, the LRAT cut and the kernel
ratchet certificate for this particular optimization. -/

public section
namespace Aurora.OS

open Aurora.Core Aurora.Core.ABT Aurora.Core.Judge Aurora.Core.Judge.ObjectRules
open Aurora.Lithium Aurora.MicroKernel.AuroracMicro Aurora.Proof.PresSquares

@[expose] def witnessCost : RatchetCostClaim :=
  ⟨bundleMeasure canonicalCostWeights witnessOldBundle, 5, 10, witnessNewBundle.codeDigest⟩

@[expose] def witnessSubmission : RatchetSubmission witnessFloorInv witnessOldBundle :=
  ⟨witnessNewBundle, some paretoRatchetCert_nontrivial_witness⟩

/-- The submission used below is exactly what the byte judgment returns for
the witness code and certificate bytes. -/
theorem witnessSubmission_from_bytes :
    admitWordUpgrade witnessOldTerm witnessFloor_holds witnessUpgradeBytes =
      some witnessSubmission :=
  witnessUpgrade_admitted

@[expose] def witnessGoal := sampleRootedGoalFor (upgradeConclusion witnessCost)
@[expose] def witnessWire := sampleRootedWireFor (upgradeConclusion witnessCost)
@[expose] def witnessPacket := sampleRootedBundleFor (upgradeConclusion witnessCost)

theorem witnessChecked :
    checkRatchetBundleCost witnessOldBundle witnessGoal.trust witnessGoal.fuel
      witnessCost witnessSubmission = .ok := by
  let J := ratchetCostJudgeSpec witnessOldBundle witnessNewBundle
    paretoRatchetCert_nontrivial_witness rfl
  have same : J.check = checkRatchetBundleCost witnessOldBundle (FloorInv := witnessFloorInv) := rfl
  have mono := J.mono_budget
  rw [same] at mono
  rw [show witnessGoal.trust = .kernelOnly from rfl, show witnessGoal.fuel = 45 from rfl]
  exact mono .kernelOnly 10 45 witnessCost witnessSubmission (by decide)
    ratchetCostJudge_accepts_certified

inductive WitnessSem : GroundTerm → Prop where
  | conversion (b : AurmBundle) : RootedConversion witnessGoal b → WitnessSem witnessGoal.convFact
  | discharge : CertCutMeaning witnessGoal.payload → WitnessSem witnessGoal.cutFact
  | install : WitnessSem witnessGoal.convFact → WitnessSem witnessGoal.cutFact →
      checkRatchetBundleCost witnessOldBundle witnessGoal.trust witnessGoal.fuel
        witnessCost witnessSubmission = .ok →
      WitnessSem (upgradeConclusion witnessCost)

theorem witnessRules : RootedRulesSound witnessGoal WitnessSem := by
  refine ⟨?_, fun b _ _ _ cv => .conversion b cv, .discharge⟩
  let join := groundRule WitnessSem 2 0
    [witnessGoal.convFact, witnessGoal.cutFact] (upgradeConclusion witnessCost)
    (fun hs => .install (hs _ (.head _)) (hs _ (.tail _ (.head _))) witnessChecked)
  exact checkedRuleSet_sound [join] .kernelOnly

/-- The part of rooted replay left after symbolic decoding, size
rewriting, header matching and validation of the CAM caches. -/
private abbrev ReplayObligations (g : RootedGoal) (p : RootedZkAuroraBundle) (b : AurmBundle) :=
  (b.reflectionContextOk && rootedConv g b && rootedDeriv g b &&
    checkCertCutPayload g.trust g.fuel p.payload &&
    decide (b.usedArenaBytes b.encodedSize +
      8 * (certCutWords p.payload + certScratchWords p.payload + b.derivSteps.size) ≤
        b.maxArenaBytes ∧ b.maxArenaBytes ≤ AURORAC_MICRO_MAX_BYTES) && rootedLob g b) = true

/-- Group the closed checks so kernel reduction shares the candidate digest. -/
private theorem witnessChecks :
    ValidAurmBundle witnessWire ∧ checkUpgradeTrace witnessGoal witnessWire = true ∧
    ReplayObligations witnessGoal witnessPacket witnessWire := by
  decide +kernel

theorem witnessValid : ValidAurmBundle witnessWire := witnessChecks.1

private theorem sampleWireProof (g : GroundTerm)
    (h : ValidAurmBundle (sampleRootedWireFor g)) :
    decodeAurm (sampleRootedBundleFor g).bytes = some (sampleRootedWireFor g) ∧
    (sampleRootedBundleFor g).bytes.size = (sampleRootedWireFor g).encodedSize :=
  ⟨decodeAurm_encodeAurm _ h, encodeAurmWithFlags_size 0 _ h.1.1⟩

theorem witnessDecoded : decodeAurm witnessPacket.bytes = some witnessWire :=
  (sampleWireProof (upgradeConclusion witnessCost) witnessValid).1

private theorem rootedFromWire (g : RootedGoal) (p : RootedZkAuroraBundle) (b : AurmBundle)
    (decoded : decodeAurm p.bytes = some b) (size : p.bytes.size = b.encodedSize)
    (header : rootedHeader g p b = true) (cam : rootedCam g b = true)
    (checks : ReplayObligations g p b) :
    checkRooted g p = true := by
  simp only [checkRooted, decoded, header, cam, Bool.true_and, rootedSpace, rootedBytes, size]
  exact checks

theorem witnessRoot : checkRooted witnessGoal witnessPacket = true := by
  apply rootedFromWire _ _ _ witnessDecoded (sampleWireProof _ witnessValid).2
  · rw [rootedHeader, decide_eq_true_eq]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [rootedCam, Bool.and_eq_true, decide_eq_true_eq, HomoiconicArena.checkHomoiconicArenaValid_iff]
    exact ⟨rfl, (HomoiconicArena.empty.internNode24_spec HomoiconicArena.empty_valid
      (.bvar 0 false) (by trivial) (by decide)).1⟩
  · exact witnessChecks.2.2

theorem witnessTrace : checkUpgradeTrace witnessGoal witnessWire = true := witnessChecks.2.1

end Aurora.OS
end
