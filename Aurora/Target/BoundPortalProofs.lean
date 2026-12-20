module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.BoundPortalCommit
public import Aurora.Target.CancunPortalSound

/-! From PC zero through an actual halt on the runtime returned by CREATE.
The caller supplies only transaction data, gas and the initial world, never a
verdict, a challenge or a post-state witness. -/

set_option autoImplicit false
set_option maxRecDepth 4096
public section
namespace Aurora.Target.ChainPackage
open Aurora.Core.Syntax Aurora.Prelude Aurora.Mounts.JauneEvmMount
open Aurora.Lift CancunShell

namespace BoundPortal

/-- The full authorization and opening relation on raw transaction bytes.
Even noncanonical calldata are covered by the machine theorem. CALLDATASIZE
is an EVM word. For lengths below 2^256 its test is exact. -/
@[expose] def accepts (st : EvmWord → EvmWord) (cd : Bytes) (caller : BitVec 160)
    (value : EvmWord) : Bool :=
  (value == 0) && checksOk (boundPortalFrame st cd caller value 0).world

theorem checks_start (w : CancunWorld) (gas : Nat)
    (hc : w.code = boundPortalRuntime) (hs : w.stack = []) (hv : w.callvalue = 0)
    (hg : 120000 ≤ gas) :
    ∃ m warm rem, runCancunFuel 497 ⟨w,gas,0⟩ =
      .next (issued (atStack w [] m warm) (checksOk w) rem) ∧ 45000 ≤ rem := by
  have headCode : w.code = nonpayableGuard ++ (checks ++ finish) := hc.trans runtime_eq
  have g := run_nonpayable_zero w _ gas headCode hs hv (Nat.le_trans (by decide) hg)
  have tail : w.code.drop 9 = checks ++ finish := by
    rw [headCode, ← nonpayableGuard_length,List.drop_left]
  have spend : 11988 ≤ gas - 19 := Nat.le_trans
    (by decide : 11988 ≤ 120000 - 19) (Nat.sub_le_sub_right hg _)
  obtain ⟨m,u,r,exec,left⟩ := runChecks w 9 (gas-19) finish w.mem w.warmSlots tail spend
  have enough : 45000 ≤ gas - 19 - 11988 :=
    Nat.le_trans (by decide : 45000 ≤ 120000 - 19 - 11988)
      (Nat.sub_le_sub_right (Nat.sub_le_sub_right hg _) _)
  refine ⟨m,u,r,?_,Nat.le_trans enough left⟩
  have hw : atStack w [] w.mem w.warmSlots = w := by
    rw [← hs]; rfl
  rw [hw,checks_length] at exec
  rw [runCancunFuel_add 5 492 _ _ g]
  exact exec

end BoundPortal

open BoundPortal

/-- Total PC-zero settlement for every byte list, storage image, caller
and transfer amount. The equalities concern the entire storage function. -/
theorem boundPortal_runtime_iff (st : EvmWord → EvmWord) (cd : List UInt8)
    (caller : BitVec 160) (value : EvmWord) (gas : Nat) (hg : 120000 ≤ gas) :
    let ok := accepts st cd caller value
    ∃ u, runCancunFuel 513 (boundPortalFrame st cd caller value gas) = .halted u (if ok then 0 else 1) ∧
      u.world.reverted = !ok ∧ u.world.storage = (if ok then rotate st cd else st) := by
  intro ok
  let w := (boundPortalFrame st cd caller value gas).world
  have start : boundPortalFrame st cd caller value gas = (⟨w,gas,0⟩ : CancunState) := rfl
  rw [start]
  by_cases hz : value = 0
  · obtain ⟨m,warm,rem,h,hl⟩ := checks_start w gas rfl rfl hz hg
    rw [runCancunFuel_add 497 16 _ _ h]
    let w' := atStack w [] m warm
    have he : ok = checksOk w := by
      change ((value == 0) && checksOk w) = _
      rw [beq_iff_eq.mpr hz,Bool.true_and]
    rw [he]
    cases ha : checksOk w with
    | false =>
      have hr := rejected w' rem rfl (Nat.le_trans (by decide) hl)
      exact ⟨_,hr,rfl,rfl⟩
    | true =>
      obtain ⟨u,hu,hr,hs⟩ := committed w' rem rfl rfl hl
      exact ⟨u,hu,hr,hs⟩
  · have fail : ok = false := by
      change ((value == 0) && checksOk w) = _
      rw [beq_eq_false_iff_ne.mpr hz, Bool.false_and]
    rw [fail]
    have r := run_nonpayable_revert w _ gas runtime_eq rfl hz (Nat.le_trans (by decide) hg)
    exact ⟨_, halted_extend r (by decide : 7 ≤ 513), rfl, rfl⟩

/-- The deployer can be a factory. At the code-deposit boundary the created
account has the supplied administrator and root. Every subsequent call uses
the actual returned program and the actual installed storage. -/
theorem boundPortal_deploy_and_rotate (root : EvmWord) (admin creator caller : BitVec 160)
    (data : Bytes) (value : EvmWord) (createGas callGas : Nat)
    (hr : root ≠ 0) (ha : admin ≠ 0) (gc : boundPortalGas 765 ≤ createGas)
    (hg : 120000 ≤ callGas) :
    let st := boundPortalStorage root admin
    let ok := accepts st data caller value
    ∃ init u v, emitBoundPortalInit root admin boundPortalRuntime = some init ∧
      runCancunFuel 18 (portalCreateFrame init creator createGas) = .halted u 0 ∧
      settleCancunCreate (.halted u 0) = some (boundPortalRuntime, st, createGas - boundPortalGas 765) ∧
      (let f := startFrame u.world.returnData data callGas u.world.storage (fun _ => 0)
       runCancunFuel 513 {f with world := {f.world with caller,callvalue := value}} =
         .halted v (if ok then 0 else 1)) ∧
      v.world.reverted = !ok ∧ v.world.storage = (if ok then rotate st data else st) := by
  intro st ok
  have guard : boundPortalRuntime.take 9 = nonpayableGuard := by
    rw [runtime_eq, ← nonpayableGuard_length,List.take_left]
  have valid : validCancunRuntimeCode boundPortalRuntime = true := by
    rw [validCancunRuntimeCode_iff, runtime_length]
    exact ⟨by decide, by rw [runtime_eq]; exact (by decide : (some (0x34 : UInt8)) ≠ some 0xef)⟩
  let init := nonpayableGuard ++ portalStoragePreamble root admin ++
    (deployHeader 92 boundPortalRuntime.length ++ boundPortalRuntime)
  have emit : emitBoundPortalInit root admin boundPortalRuntime = some init :=
    (emitBoundPortalInit_iff _ _ _ _).mpr ⟨hr,ha,guard,valid,rfl⟩
  obtain ⟨u,run,bytes,storage,deposited⟩ := provisionedPortal_deploys root admin
    boundPortalRuntime creator createGas emit (by rw [runtime_length]; exact gc)
  rw [runtime_length] at deposited
  obtain ⟨v,exec,reverted,post⟩ := boundPortal_runtime_iff st data caller value callGas hg
  refine ⟨init,u,v,emit,run,deposited,?_,reverted,post⟩
  rw [bytes,storage]
  exact exec

end Aurora.Target.ChainPackage
end
