module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lithium.ZkBook.Circuit

public section
namespace Aurora.Lithium

open Aurora.Core Aurora.Core.Syntax Aurora.Core.Judge Aurora.OS
open Aurora.Exec.Circuit384

variable {Φ : List (Ty stdAlgSig × SecrecyLabel)} {Δ : List (BindEntry stdAlgSig)}
  {pIn pOut : Nat} {retTy : Ty stdAlgSig} {sec : SecrecyLabel}
  {FloorInv : retTy.denote → ObsState → Prop}
  (old : UpgradeBundle stdAlgSig Φ Δ pIn pOut retTy sec)
  (sub : RatchetSubmission FloorInv old) (c : UpgradeClaim)

/-- Run the receiver of an upgrade proof under an executor. The executor is
an assumption only because its answer is believed. The party that produced the
proof bytes is not one. -/
@[expose] def UpgradeClaim.runUnder (X : Runner) (executor : ExecModel) (raw : ByteArray) : Bool :=
  X.runs executor c.book.goal.fuel (c.verify old sub raw)

/-- An accepted upgrade adds one execution assumption, the executor that ran
the receiver. It lowers the measured cost and carries the installed floor
certificate, with its unilateral exit, to the candidate. The claim its book
concludes is true, up to a collision in the proof system. -/
theorem zkBook_install (Sem : GroundTerm → Prop) (sound : RootedRulesSound c.book.goal Sem)
    (live : FloorLiveCert FloorInv old) (X : Runner) (basis : List ExecModel)
    (executor : ExecModel) (raw : ByteArray) (log : PreChallenge384)
    (decoder : Aurora.Exec.Scaled384.Decoder)
    (initial : LobCost X basis) (paid : LobCost X [executor])
    (ok : c.runUnder old sub X executor raw = true) :
    LobCost X (basis ++ [executor]) ∧
    (Sem (upgradeConclusion c.cost) ∨ c.book.Collision raw log decoder) ∧
    bundleMeasure canonicalCostWeights sub.candidate < bundleMeasure canonicalCostWeights old ∧
    ∃ next : FloorLiveCert FloorInv sub.candidate,
      next.exitPhi = live.exitPhi ∧ next.exitDelta = live.exitDelta ∧
      next.exitState = live.exitState ∧ next.exitValue = live.exitValue ∧
      next.exitObs = live.exitObs := by
  have accepted : c.verify old sub raw = true :=
    paid executor List.mem_cons_self c.book.goal.fuel _ ok
  obtain ⟨truth, strict, _⟩ := zkBook_upgrade_sound old sub c raw log decoder Sem sound accepted
  simp only [UpgradeClaim.verify, Bool.and_eq_true] at accepted
  obtain ⟨_, checked⟩ := c.costOk_spec old sub accepted.1
  obtain ⟨_, _, _, _, cert, _⟩ :=
    checkRatchetBundleCost_sound old c.book.goal.trust c.book.goal.fuel c.cost sub checked
  exact ⟨(lobCost_union X basis [executor]).mpr ⟨initial, paid⟩, truth, strict,
    transportFloorLiveCert cert live, rfl, rfl, rfl, rfl, rfl⟩

end Aurora.Lithium
end
