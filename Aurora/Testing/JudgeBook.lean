module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.OS.Kernel.Ratchet
public import Aurora.Lithium.ZkBook

/-! Exercise the twelve-region book on a sample rooted proof: a certified cost
drop, its serialized root and independent changes to the evidence, claim, leaf
references and replay budgets.

The fixtures below are test inputs for the book. The rooted packet proves a
sample conclusion, not the equivalence of the two programs; program
equivalence is the byte judgment `Aurora.OS.checkWordUpgrade`, and the
submission used here is the one that judgment returns
(`witnessSubmission_from_bytes`). Installation does not call the book. -/
public section

namespace Aurora.Testing.JudgeBook

open Aurora.Core Aurora.Core.ABT Aurora.Core.Judge Aurora.Core.Judge.ObjectRules
open Aurora.OS Aurora.Lithium Aurora.MicroKernel.AuroracMicro Aurora.Proof.PresSquares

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
    ValidAurmBundle witnessWire ∧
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
  · exact witnessChecks.2


@[expose] def claim : UpgradeClaim := ⟨witnessGoal, witnessCost⟩

/-- Exercise the installed upgrade example, including its actual floor
evidence, against both execution formats. -/
theorem certified_example :
    let book := zkAurora12RegionBook witnessOldBundle witnessSubmission claim witnessPacket
    book.run witnessGenesisFloorLive.exitState = true ∧ book.runGraph = true := by
  let st := witnessGenesisFloorLive.exitState
  have ok := (zkAurora12RegionBook_accepts_iff witnessOldBundle witnessSubmission
    claim witnessPacket st).mpr ⟨witnessRoot, rfl, witnessChecked⟩
  exact ⟨(ZkAuroraCircuitBook.run_iff _ st).mpr ok, (ZkAuroraCircuitBook.runGraph_iff _ st).mpr ok⟩

@[expose] def probe : Bool :=
  let proof := witnessPacket
  let wire := witnessWire
  let cost := witnessCost
  let submission := witnessSubmission
  let wrongJoin : DerivTapeEntry := ⟨2, [], [1, 0], wire.targetConclH⟩
  let swapped := { wire with derivSteps := wire.derivSteps.setIfInBounds 2 wrongJoin }
  let digest := cost.claimedDigest
  let other := { cost with claimedDigest := { digest with w3 := digest.w3 + 1 } }
  let test := fun (expected : Bool) (s : RatchetSubmission witnessFloorInv witnessOldBundle)
      (c : UpgradeClaim) (p : RootedZkAuroraBundle) =>
    let book := zkAurora12RegionBook witnessOldBundle s c p
    book.run witnessGenesisFloorLive.exitState == expected && book.runGraph == expected
  test true submission claim proof &&
  test false { submission with evidence := none } claim proof &&
  test false submission { claim with cost := other } proof &&
  test false submission claim { proof with payload := .farkas sampleFarkasClaim sampleFarkasCert } &&
  test false submission claim { proof with bytes := encodeAurm swapped } &&
  test false submission claim { proof with bytes := encodeAurm { wire with lobBudget := 0 } } &&
  test false submission claim { proof with bytes := encodeAurm { wire with maxArenaBytes := 64 } }

end Aurora.Testing.JudgeBook
end
