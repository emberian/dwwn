module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.ProvisionedPortalDeploy

/-! Constructor and runtime value isolation. Successful CREATE starts with empty
storage and installs explicit administrator and root values. The same installer
on a nonzero transfer reverts before SSTORE. A short deposit does not publish
the transiently initialized storage. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage

open Aurora.Mounts.JauneEvmMount Aurora.Lift

@[expose] def portalCreateValueFrame (init : List UInt8) (creator : BitVec 160)
    (value : EvmWord) (gas : Nat) : CancunState :=
  let s := portalCreateFrame init creator gas
  {s with world := {s.world with callvalue := value}}

/-- A 7-step rejection path is strictly earlier than either storage write. -/
theorem boundPortal_create_value_reverts
    (root : EvmWord) (admin creator : BitVec 160) (runtime init : List UInt8)
    (value : EvmWord) (gas : Nat) (hn : value ≠ 0) (hg : 22 ≤ gas)
    (emit : emitBoundPortalInit root admin runtime = some init) :
    ∃ u, runCancunFuel 18 (portalCreateValueFrame init creator value gas) = .halted u 1 ∧
      u.gasRem = gas - 22 ∧ u.world.storage = (fun _ => 0) ∧
      settleCancunCreate (.halted u 1) = none := by
  unfold emitBoundPortalInit at emit
  split at emit
  case isFalse => contradiction
  let w := (portalCreateValueFrame init creator value gas).world
  have run := deployWithPrefix_rejects_value (portalStoragePreamble root admin) runtime w gas
    emit rfl hn hg
  exact ⟨_, halted_extend run (by decide : 7 ≤ 18), rfl, rfl, rfl⟩

/-- No successful deployment may return a runtime that accepts a nonzero
transfer. The storage snapshot and the runtime bytes come from the same CREATE. -/
theorem boundPortal_deploy_and_reject_value
    (root : EvmWord) (admin creator caller : BitVec 160) (runtime init data : List UInt8)
    (value : EvmWord) (gas : Nat) (hn : value ≠ 0) (hg : 22 ≤ gas)
    (emit : emitBoundPortalInit root admin runtime = some init) :
    ∃ u v, runCancunFuel 18 (portalCreateFrame init creator (boundPortalGas runtime.length)) =
        .halted u 0 ∧
      settleCancunCreate (.halted u 0) = some (runtime, boundPortalStorage root admin, 0) ∧
      (let s := startFrame u.world.returnData data gas u.world.storage (fun _ => 0)
       runCancunFuel 7 {s with world := {s.world with caller, callvalue := value}} = .halted v 1) ∧
      v.world.reverted = true ∧ v.world.storage = boundPortalStorage root admin := by
  obtain ⟨u, run, bytes, slots, installed⟩ :=
    provisionedPortal_deploys root admin runtime creator _ emit (Nat.le_refl _)
  rw [Nat.sub_self] at installed
  have guard := ((emitBoundPortalInit_iff _ _ _ _).mp emit).2.2.1
  let s := startFrame u.world.returnData data gas u.world.storage (fun _ => 0)
  let w := {s.world with caller, callvalue := value}
  have hc : w.code = nonpayableGuard ++ runtime.drop 9 := by
    change u.world.returnData = _
    rw [bytes, ← guard, List.take_append_drop]
  have hu := run_nonpayable_revert w _ gas hc rfl hn hg
  exact ⟨u,_,run,installed,hu,rfl,slots⟩

theorem boundPortal_deposit_short
    (root : EvmWord) (admin creator : BitVec 160) (runtime init : List UInt8)
    (emit : emitBoundPortalInit root admin runtime = some init) :
    let gas := boundPortalGas runtime.length - 1
    ∃ u, runCancunFuel 18 (portalCreateFrame init creator gas) = .halted u 0 ∧
      u.world.returnData = runtime ∧ u.world.storage = boundPortalStorage root admin ∧
      settleCancunCreate (.halted u 0) = none := by
  intro gas
  have guard := ((emitBoundPortalInit_iff _ _ _ _).mp emit).2.2.1
  have hlen := congrArg List.length guard
  rw [List.length_take, nonpayableGuard_length] at hlen
  have hg : 44212 + deployFrameGas runtime.length ≤ gas := by
    unfold gas boundPortalGas deployInitcodeGas codeDepositGas
    omega
  obtain ⟨u, run, bytes, ok, slots, left⟩ :=
    provisionedPortal_frame root admin runtime creator gas emit hg
  have short : ¬codeDepositGas runtime.length ≤ u.gasRem := by
    rw [left]
    unfold gas boundPortalGas deployInitcodeGas codeDepositGas
    omega
  refine ⟨u,run,bytes,slots,?_⟩
  simp only [settleCancunCreate, bytes, decide_eq_false short, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte]

/-- Deployment succeeds exactly at zero endowment once the full creation
budget is available, independently of any intermediary factory address. -/
theorem boundPortal_create_iff
    (root : EvmWord) (admin creator : BitVec 160) (runtime init : List UInt8)
    (value : EvmWord) (gas : Nat)
    (emit : emitBoundPortalInit root admin runtime = some init)
    (hg : boundPortalGas runtime.length ≤ gas) :
    settleCancunCreate (runCancunFuel 18 (portalCreateValueFrame init creator value gas)) =
      some (runtime, boundPortalStorage root admin, gas - boundPortalGas runtime.length) ↔
      value = 0 := by
  by_cases hz : value = 0
  · subst value
    obtain ⟨u,h,_,_,after⟩ := provisionedPortal_deploys root admin runtime creator gas emit hg
    change settleCancunCreate (runCancunFuel 18 (portalCreateFrame init creator gas)) = _ ↔ _
    rw [h, after]
    exact iff_of_true rfl rfl
  · have hg' : 22 ≤ gas := by unfold boundPortalGas at hg; omega
    obtain ⟨u,h,_,_,after⟩ :=
      boundPortal_create_value_reverts root admin creator runtime init value gas hz hg' emit
    rw [h, after]
    exact iff_of_false (by simp) hz

end Aurora.Target.ChainPackage
end
