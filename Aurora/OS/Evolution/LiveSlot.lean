module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.OS.Evolution.ZkAuroraRatchetWeld

/-! # Atomic upgrade of a parked slot

A pending resumption remains present during DMA cancellation. Only a matching
in-flight lease with no deferred response authorizes replacement. The kernel
supplies the current cell, bank table, capability and payload adapter. The
proposer supplies the candidate and its proof packet.
-/

set_option autoImplicit false
public section
namespace Aurora.OS

open Aurora.Core Aurora.Core.Syntax Aurora.Core.Judge Aurora.Core.Umem Aurora.Lithium

variable {Φ : List (Ty stdAlgSig × SecrecyLabel)} {Δ : List (BindEntry stdAlgSig)}
  {i o : Nat} {ty a b : Ty stdAlgSig} {sec : SecrecyLabel}
  {floorSpec : ty.denote → ObsState → Prop}
  (old : UpgradeBundle stdAlgSig Φ Δ i o ty sec)
  (live : FloorLiveCert floorSpec old) (sub : RatchetSubmission floorSpec old)
  (claim : UpgradeClaim) (packet : RootedZkAuroraBundle) (cap : Nat) (st : MachineState)
  (adapter : SyntacticMigrationAdapter stdAlgSig Φ i o ty ty a b)
  (banks : SpaceBankTable) (idx gen : Nat) (slot : SoonSlotCell stdAlgSig Φ i o ty a)

/-- Success returns one replacement cell, with the original replenishment
queue and clock. Neither migration nor refusal releases any held view. -/
@[expose] def installLiveSlot :
    Option (FloorLiveCert floorSpec sub.candidate × SoonSlotCell stdAlgSig Φ i o ty b) :=
  match slot.pending, slot.deferred with
  | some r, none =>
    if slotInFlightAt slot.lease r.gen = true ∧ slot.lease.needsDrainFence = r.hasDmaInFlight ∧
       r.slotIdx = idx ∧ r.gen = gen ∧ isBankGenerationLive banks r.ownerBank r.ownerGeneration = true ∧
       SchedCtxWellFormed slot.schedule ∧ 0 < r.continuationBudget ∧
       r.continuationBudget ≤ slot.schedule.budgetB then
      (verifyPermissionlessZkRatchetUpgrade old live sub claim packet cap st adapter r).map
        fun (fl, next) => (fl, next.liveSlot slot.schedule slot.lastRun)
    else none
  | _, _ => none

/-- A correctly parked cell is installable as soon as its underlying
upgrade passes, provided its owner remains live and the server can pay. -/
theorem installLiveSlot_of_accepted
    (r : DelimitedResumption stdAlgSig Φ i o ty a) (sc : SchedCtx) (tick : Nat)
    (fl : FloorLiveCert floorSpec sub.candidate)
    (next : DelimitedResumption stdAlgSig Φ i o ty b)
    (owner : isBankGenerationLive banks r.ownerBank r.ownerGeneration = true)
    (wf : SchedCtxWellFormed sc) (pos : 0 < r.continuationBudget)
    (budget : r.continuationBudget ≤ sc.budgetB)
    (ok : verifyPermissionlessZkRatchetUpgrade old live sub claim packet cap st adapter r =
      some (fl, next)) :
    installLiveSlot old live sub claim packet cap st adapter banks r.slotIdx r.gen
      (r.liveSlot sc tick) = some (fl, next.liveSlot sc tick) := by
  simp only [installLiveSlot, DelimitedResumption.liveSlot, slotInFlightAt, beq_self_eq_true,
    owner, wf, pos, budget, and_true, ↓reduceIte, ok, Option.map_some]

theorem installLiveSlot_sound
    (Sem : GroundTerm → Prop) (rules : RootedRulesSound claim.goal Sem)
    (fl : FloorLiveCert floorSpec sub.candidate) (out : SoonSlotCell stdAlgSig Φ i o ty b)
    (ok : installLiveSlot old live sub claim packet cap st adapter banks idx gen slot =
      some (fl, out)) :
    slotInventory out = slotInventory slot ∧ slot.deferred = none ∧ out.deferred = none ∧
    (∃ final obs, bundleExec sub.candidate live.exitPhi live.exitDelta live.exitState =
      (.ok live.exitValue final, obs) ∧ obsProj final = live.exitObs) ∧
    ∃ r next, slot.pending = some r ∧ out.pending = some next ∧
      slot.lease = ⟨r.hasDmaInFlight, .inFlight gen⟩ ∧ r.slotIdx = idx ∧ r.gen = gen ∧
      isBankGenerationLive banks r.ownerBank r.ownerGeneration = true ∧
      LiveUpgradePath floorSpec live r fl next ∧ next.pHeld = r.pHeld ∧
      next.pReleased = r.pReleased ∧
      (dynamicCostProfile next.resumeTerm).wcetSteps ≤ next.continuationBudget ∧
      next.continuationBudget ≤ out.schedule.budgetB := by
  unfold installLiveSlot at ok
  split at ok
  · rename_i r pending noResult
    split at ok
    · rename_i ready
      obtain ⟨active, dma, atIdx, atGen, owner, _, _, budget⟩ := ready
      have lease : slot.lease = ⟨r.hasDmaInFlight, .inFlight r.gen⟩ := by
        generalize slot.lease = l at active dma ⊢
        cases l with
        | mk flag state =>
          cases state <;> simp only [slotInFlightAt, Bool.false_eq_true, beq_iff_eq] at active
          simp only [active, ← dma]
      obtain ⟨⟨_, next⟩, accepted, pair⟩ := Option.map_eq_some_iff.mp ok
      cases pair
      have path : LiveUpgradePath floorSpec live r fl next :=
        .step (.refl live r) sub claim packet cap st adapter Sem rules accepted
      obtain ⟨held, rel, inv, exit⟩ := liveUpgradePath_conserves_holds old live r path
      obtain ⟨_, _, _, _, _, _, _, _, _, moved, _⟩ :=
        verifyPermissionlessZkRatchetUpgrade_sound old live sub claim packet cap st adapter r
          Sem rules fl next accepted
      obtain ⟨_, _, _, _, _, _, same, bounded⟩ :=
        migrateResumption_preserves_grade_and_gen adapter r next moved
      refine ⟨?_, noResult, rfl, exit, r, next, pending, rfl, ?_, atIdx, atGen, owner, path,
        held, rel, bounded, same.symm ▸ budget⟩
      · rw [inv]
        simp only [slotInventory, DelimitedResumption.liveSlot, pending, lease]
      · rw [← atGen, lease]
    · cases ok
  · cases ok

/-- A deferred response cannot be overwritten even if its lease still
appears live. A stale capability cannot revive an old generation. -/
theorem installLiveSlot_refuses_unavailable
    (bad : slot.deferred.isSome = true ∨ slotInFlightAt slot.lease gen = false) :
    installLiveSlot old live sub claim packet cap st adapter banks idx gen slot = none := by
  unfold installLiveSlot
  split
  · rename_i r _ noResult
    apply ite_eq_right
    rintro ⟨active, _, _, atGen, _⟩
    rcases bad with late | stale
    · rw [noResult] at late
      cases late
    · rw [← atGen, active] at stale
      cases stale
  · rfl

@[expose] def upgradeServer : SchedCtx := ⟨3, 10, 1, [⟨3, 0⟩], 0⟩

/-- A real park, upgrade, abort and matching fence. The old fence cannot
collect the exclusive lease. A second reap cannot transfer it twice. -/
theorem liveSlot_upgrade_dma :
    let slot := upgradeLease.liveSlot upgradeServer 0
    let banks := soonSlotExampleBanks 3
    let st := witnessGenesisFloorLive.exitState
    let held := UmemView.exclLeaf (.inFlightLease 5 7)
    parkSoonSlot banks
      ({ lease := ⟨false, .idle 7⟩, pending := none, schedule := upgradeServer } :
        SoonSlotCell stdAlgSig [] 0 0 (.word 64) (.word 64))
      5 0 3 3 true .hole held held rfl upgradeLease.resumeTerm upgradeLease.abortState =
        some (slot, 7) ∧
    ∃ fl out draining freed response,
      installLiveSlot witnessOldBundle witnessGenesisFloorLive witnessSubmission upgradeRequest
        witnessPacket 1 st .identity banks 5 7 slot = some (fl, out) ∧
      slotInventory out = slotInventory slot ∧
      abortSoonSlot out 7 st = .cancelingDrain draining ∧
      reapSoonSlotDrain draining 6 = .staleGeneration ∧
      reapSoonSlotDrain draining 7 = .finished freed held response ∧
      reapSoonSlotDrain freed 7 = .staleGeneration := by
  intro slot banks st held
  obtain ⟨fl, next, accepted, hHeld, hGen, _⟩ := permissionless_upgrade_witness
  have installed : installLiveSlot witnessOldBundle witnessGenesisFloorLive witnessSubmission
      upgradeRequest witnessPacket 1 st .identity banks 5 7 slot =
      some (fl, next.liveSlot upgradeServer 0) := by
    exact installLiveSlot_of_accepted _ _ _ _ _ _ _ _ banks upgradeLease upgradeServer 0
      fl next rfl (by decide) (by decide) (by decide) accepted
  have inv := (installLiveSlot_sound _ _ _ _ _ _ _ _ _ _ _ _ WitnessSem witnessRules _ _
    installed).1
  obtain ⟨_, _, _, _, _, _, _, _, _, moved, _⟩ :=
    verifyPermissionlessZkRatchetUpgrade_sound _ _ _ _ _ _ _ _ _ WitnessSem witnessRules _ _ accepted
  have dma : next.hasDmaInFlight = true :=
    (migrateResumption_preserves_grade_and_gen _ _ _ moved).2.2.2.2.2.1
  obtain ⟨abort, _, _, reap⟩ :=
    soonSlot_abort_dma_enters_cancelingDrain next upgradeServer 0 dma st
  rw [hGen] at abort reap
  rw [hHeld] at reap
  exact ⟨rfl, fl, _, _, _, _, installed, inv, abort, rfl, reap, rfl⟩

theorem liveSlot_refusal_controls :
    let slot := upgradeLease.liveSlot upgradeServer 0
    let st := witnessGenesisFloorLive.exitState
    let result : Option (StepOutcome (BitVec 64) × StepObs) := some (.ok upgradeLease.abortState st, StepObs.empty)
    let run := installLiveSlot witnessOldBundle witnessGenesisFloorLive witnessSubmission
      upgradeRequest witnessPacket 1 st .identity
    run (soonSlotExampleBanks 3) 5 6 slot = none ∧
    run (soonSlotExampleBanks 3) 6 7 slot = none ∧
    run (soonSlotExampleBanks 4) 5 7 slot = none ∧
    run (soonSlotExampleBanks 3) 5 7 { slot with deferred := result } = none ∧
    run (soonSlotExampleBanks 3) 5 7 { slot with lease := ⟨true, .canceling 7⟩ } = none ∧
    run (soonSlotExampleBanks 3) 5 7 { slot with pending := none } = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Aurora.OS
end
