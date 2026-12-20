module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.OS.Evolution.UpgradeExample

/-! Exercise a certified cost drop, its serialized root and independent
changes to the evidence, claim, leaf references and replay budgets. -/
public section

namespace Aurora.Testing.JudgeBook

open Aurora.Core Aurora.Core.Judge Aurora.OS Aurora.Lithium
open Aurora.MicroKernel.AuroracMicro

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
