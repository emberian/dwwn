module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lithium.ZkBook.Circuit

public section
namespace Aurora.Lithium

open Aurora.Core Aurora.Core.Syntax Aurora.Core.Judge Aurora.OS

/-- Account for an executor only when its answer is believed. A proposer
who supplies bytes for local replay need not be an execution dependency. -/
@[expose] def ZkAuroraCircuitBook.runUnder (book : ZkAuroraCircuitBook)
    (X : Runner) (executor : ExecModel) (budget : Nat) (st : MachineState) : Bool :=
  X.runs executor budget (book.run st)

variable {Φ : List (Ty stdAlgSig × SecrecyLabel)} {Δ : List (BindEntry stdAlgSig)}
  {pIn pOut : Nat} {retTy : Ty stdAlgSig} {sec : SecrecyLabel}
  {FloorInv : retTy.denote → ObsState → Prop}
  (old : UpgradeBundle stdAlgSig Φ Δ pIn pOut retTy sec)
  (sub : RatchetSubmission FloorInv old) (c : UpgradeClaim) (p : RootedZkAuroraBundle)

/-- One execution assumption per dependency, independently of the natural
number debited for each rule. A successful install carries the original
unilateral exit through the very certificate supplied to the cost gate. -/
theorem zkAurora12RegionBook_install (Sem : GroundTerm → Prop)
    (sound : RootedRulesSound c.goal Sem) (live : FloorLiveCert FloorInv old)
    (X : Runner) (basis : List ExecModel) (executor : ExecModel) (st : MachineState)
    (initial : LobCost X basis) (paid : LobCost X [executor])
    (ok : (zkAurora12RegionBook old sub c p).runUnder X executor c.goal.fuel st = true) :
    LobCost X (basis ++ [executor]) ∧
    (zkAurora12RegionBook old sub c p).RootedExecution st ∧
    RootedMeaning c.goal p Sem ∧ c.goal.conclusion = upgradeConclusion c.cost ∧
    bundleMeasure canonicalCostWeights sub.candidate < bundleMeasure canonicalCostWeights old ∧
    ∃ next : FloorLiveCert FloorInv sub.candidate,
      next.exitPhi = live.exitPhi ∧ next.exitDelta = live.exitDelta ∧
      next.exitState = live.exitState ∧ next.exitValue = live.exitValue ∧
      next.exitObs = live.exitObs := by
  have ran : (zkAurora12RegionBook old sub c p).run st = true :=
    paid executor List.mem_cons_self c.goal.fuel _ ok
  have accepted := (ZkAuroraCircuitBook.run_iff _ st).mp ran
  obtain ⟨tree, bound, ⟨b, replay, _⟩, strict, _⟩ :=
    zkAurora12RegionBook_evalSem_sound old sub c p Sem sound st accepted
  have checked := ((zkAurora12RegionBook_accepts_iff old sub c p st).mp accepted).2.2
  obtain ⟨_, _, _, _, cert, _⟩ :=
    checkRatchetBundleCost_sound old c.goal.trust c.goal.fuel c.cost sub checked
  exact ⟨(lobCost_union X basis [executor]).mpr ⟨initial, paid⟩, tree, ⟨b, replay⟩,
    bound, strict, transportFloorLiveCert cert live, rfl, rfl, rfl, rfl, rfl⟩

end Aurora.Lithium
end
