module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.OS.Evolution.UpgradeExample

/-! # Permissionless installation with a parked continuation

The host fixes the installed code, floor, judge registry, spending limit and
migration adapter. The proposer supplies the indexed Pareto evidence and
a single rooted wire proof. The result replaces the old live slot in place.
A draining slot must finish its fence protocol before it can be upgraded.
-/

set_option autoImplicit false
public section
namespace Aurora.OS

open Aurora.Core Aurora.Core.Syntax Aurora.Core.Judge Aurora.Core.Umem
open Aurora.Lithium Aurora.MicroKernel.AuroracMicro

/-- The standalone kernel has a fixed conversion-only theory. Project its
input from the decoded wire, preserving the complete environment, arena,
endpoints and conversion tape. The joined proof is separately checked
with the host registry on the original bytes. -/
@[expose] def conversionSection (b : AurmBundle) : AurmBundle :=
  { b with
    maxTrust := .kernelOnly
    lobBudget := 0
    groundArena := convGround b.targetConvLhsH b.targetConvRhsH
    rules := trustedKernelRules b.targetConvLhsH b.targetConvRhsH
    targetConclH := 2
    derivSteps := sampleDerivTape }

@[expose] def replayUpgrade (g : RootedGoal) (p : RootedZkAuroraBundle) : Bool :=
  match decodeAurm p.bytes with
  | none => false
  | some b =>
    let sectionBytes := encodeAurm (conversionSection b)
    decide (ValidAurmBundle (conversionSection b)) &&
    verifyAurmBundle sectionBytes && checkUpgradeTrace g b

/-- Extract both replays at the same wire object. The validity check on the
projection protects the change of theory against narrowing on serialization. -/
theorem replayUpgrade_sound (g : RootedGoal) (p : RootedZkAuroraBundle)
    (b : AurmBundle) (decoded : decodeAurm p.bytes = some b)
    (ok : replayUpgrade g p = true) :
    verifyAurmBundle (encodeAurm (conversionSection b)) = true ∧
    checkAurmConvTape (conversionSection b) =
      some (b.targetConvLhsH, b.targetConvRhsH) ∧
    checkUpgradeTrace g b = true := by
  simp only [replayUpgrade, decoded, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨valid, kernel⟩, trace⟩ := ok
  refine ⟨kernel, ?_, trace⟩
  rw [verifyAurmBundle_encodeAurm _ valid] at kernel
  simp only [verifyDecoded, Bool.and_eq_true, beq_iff_eq] at kernel
  exact kernel.1.2

variable {Φ : List (Ty stdAlgSig × SecrecyLabel)} {Δ : List (BindEntry stdAlgSig)}
  {i o : Nat} {ty a b : Ty stdAlgSig} {sec : SecrecyLabel}
  {floorSpec : ty.denote → ObsState → Prop}
  (old : UpgradeBundle stdAlgSig Φ Δ i o ty sec)
  (live : FloorLiveCert floorSpec old)
  (sub : RatchetSubmission floorSpec old)
  (claim : UpgradeClaim) (packet : RootedZkAuroraBundle)
  (cap : Nat) (st : MachineState)
  (adapter : SyntacticMigrationAdapter stdAlgSig Φ i o ty ty a b)
  (r : DelimitedResumption stdAlgSig Φ i o ty a)

/-- A local execution pays no trust to the proposer. The outer spending cap
belongs to the installed policy, independently of the inner book header. -/
@[expose] def admissionChecks : Bool :=
  decide (claim.goal.lobCap ≤ cap) &&
  (zkAurora12RegionBook old sub claim packet).run st &&
  replayUpgrade claim.goal packet

/-- A successful installation produces the transported floor and the
replacement continuation together. Failure publishes neither. -/
@[expose] def verifyPermissionlessZkRatchetUpgrade :
    Option (FloorLiveCert floorSpec sub.candidate ×
      DelimitedResumption stdAlgSig Φ i o ty b) :=
  if admissionChecks old sub claim packet cap st then
    match sub.evidence, migrateResumption adapter r with
    | some cert, some next => some (transportFloorLiveCert cert live, next)
    | _, _ => none
  else none

/-- Exact inventory of a live slot, including the already-released view.
It retains lease and scheduling state across replacement of the code. -/
@[expose] def slotInventory (s : SoonSlotCell stdAlgSig Φ i o ty a) :=
  (s.lease, s.schedule, s.lastRun, s.pending.map fun k =>
    (k.slotIdx, k.gen, k.ownerBank, k.ownerGeneration, k.continuationBudget,
      k.hasDmaInFlight, k.pReleased, k.pHeld))

theorem migration_preserves_inventory
    (next : DelimitedResumption stdAlgSig Φ i o ty b)
    (ok : migrateResumption adapter r = some next) :
    (∀ sc tick, slotInventory (next.liveSlot sc tick) = slotInventory (r.liveSlot sc tick)) ∧
    next.pHeld = r.pHeld ∧ next.pReleased = r.pReleased ∧
    resumptionGrade next.pHeld = resumptionGrade r.pHeld ∧
    (dynamicCostProfile next.resumeTerm).wcetSteps ≤ next.continuationBudget := by
  have budget := migrateResumption_preserves_grade_and_gen adapter r next ok
  refine ⟨?_, ?_, ?_, budget.1, budget.2.2.2.2.2.2.2⟩ <;>
    unfold migrateResumption at ok <;> split at ok <;> cases ok <;> intros <;> rfl

/-- The semantic theorem requires sound ordinary rules under the installed
interpretation. Neither a Boolean sent by the proposer nor an increase of
the proposer's own budget can discharge this condition. -/
theorem verifyPermissionlessZkRatchetUpgrade_sound
    (Sem : GroundTerm → Prop) (sound : RootedRulesSound claim.goal Sem)
    (floor' : FloorLiveCert floorSpec sub.candidate)
    (next : DelimitedResumption stdAlgSig Φ i o ty b)
    (ok : verifyPermissionlessZkRatchetUpgrade old live sub claim packet cap st adapter r =
      some (floor', next)) :
    (zkAurora12RegionBook old sub claim packet).RootedExecution st ∧
    Sem (upgradeConclusion claim.cost) ∧
    (∃ wire t, RootedReplay claim.goal packet Sem wire ∧
      verifyDecoded wire packet.bytes.size claim.goal.registry = true ∧
      verifyAurmBundle (encodeAurm (conversionSection wire)) = true ∧
      UpgradeTraceReplay claim.goal packet Sem wire t ∧
      sumLobSpent t.links ≤ rootedSpend wire ∧ rootedSpend wire ≤ cap) ∧
    claim.cost.oldCost = bundleMeasure canonicalCostWeights old ∧
    termStructuralDigest sub.candidate.term = claim.cost.claimedDigest ∧
    0 < claim.cost.requiredDrop ∧
    bundleMeasure canonicalCostWeights sub.candidate + claim.cost.requiredDrop ≤
      bundleMeasure canonicalCostWeights old ∧
    (∀ φ δ initial v final obs, evalSem φ δ initial sub.candidate.term = (.ok v final, obs) →
      floorSpec v (obsProj final)) ∧
    (∃ final obs, evalSem live.exitPhi live.exitDelta live.exitState sub.candidate.term =
      (.ok live.exitValue final, obs) ∧ obsProj final = live.exitObs) ∧
    migrateResumption adapter r = some next ∧ next.pHeld = r.pHeld ∧
    next.pReleased = r.pReleased ∧
    (∀ sc tick, slotInventory (next.liveSlot sc tick) = slotInventory (r.liveSlot sc tick)) ∧
    (∃ cert, sub.evidence = some cert ∧ floor' = transportFloorLiveCert cert live) := by
  unfold verifyPermissionlessZkRatchetUpgrade at ok
  split at ok
  · rename_i checks
    simp only [admissionChecks, Bool.and_eq_true, decide_eq_true_eq] at checks
    obtain ⟨⟨limit, ran⟩, replay⟩ := checks
    have accepted := (ZkAuroraCircuitBook.run_iff _ st).mp ran
    obtain ⟨root, _, cost⟩ :=
      (zkAurora12RegionBook_accepts_iff old sub claim packet st).mp accepted
    obtain ⟨tree, bound, ⟨wire, proof, _, spent, funded⟩, _, safe⟩ :=
      zkAurora12RegionBook_evalSem_sound old sub claim packet Sem sound st accepted
    obtain ⟨base, _, dig, matchDig, _, _, _, pos, drop⟩ :=
      checkRatchetBundleCost_sound old claim.goal.trust claim.goal.fuel claim.cost sub cost
    obtain ⟨micro, _, traced⟩ := replayUpgrade_sound _ _ _ proof.decoded replay
    obtain ⟨t, trace⟩ := upgradeTrace_replay proof traced
    split at ok
    · rename_i cert _ evidence moved
      cases ok
      have inventory := migration_preserves_inventory adapter r _ moved
      exact ⟨tree, bound ▸ proof.sem,
        ⟨wire, t, proof, rooted_verifyDecoded _ _ _ proof.decoded root, micro, trace, trace.spend,
          spent.symm ▸ Nat.le_trans funded limit⟩,
        base, dig.symm.trans matchDig, pos, drop, safe,
        (transportFloorLiveCert cert live).exit_callable, moved, inventory.2.1, inventory.2.2.1,
        inventory.1, cert, evidence, rfl⟩
    · cases ok
  · cases ok

/-- Remote acceptance is useful only with execution authority for the
actual runner. Local replay can always take the faithful runner. -/
theorem permissionless_executor_accounted
    (X : Runner) (basis : List ExecModel) (executor : ExecModel)
    (initial : LobCost X basis) (paid : LobCost X [executor])
    (ok : X.runs executor claim.goal.fuel
      (verifyPermissionlessZkRatchetUpgrade old live sub claim packet cap st adapter r).isSome = true) :
    LobCost X (basis ++ [executor]) ∧
    ∃ result, verifyPermissionlessZkRatchetUpgrade old live sub claim packet cap st adapter r =
      some result :=
  ⟨(lobCost_union X basis [executor]).mpr ⟨initial, paid⟩,
    Option.isSome_iff_exists.mp (paid executor List.mem_cons_self _ _ ok)⟩

theorem permissionless_underfunded_rejected (low : cap < claim.goal.lobCap) :
    verifyPermissionlessZkRatchetUpgrade old live sub claim packet cap st adapter r = none := by
  simp only [verifyPermissionlessZkRatchetUpgrade, admissionChecks,
    decide_eq_false (Nat.not_le.mpr low), Bool.false_and, Bool.false_eq_true, ↓reduceIte]

theorem permissionless_forged_claim_rejected
    (bad : claim.goal.conclusion ≠ upgradeConclusion claim.cost) :
    verifyPermissionlessZkRatchetUpgrade old live sub claim packet cap st adapter r = none := by
  unfold verifyPermissionlessZkRatchetUpgrade
  apply ite_eq_right
  intro h
  have ran := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  exact bad ((zkAurora12RegionBook_accepts_iff old sub claim packet st).mp
    ((ZkAuroraCircuitBook.run_iff _ st).mp ran)).2.1

/-- Replace the installed code repeatedly. Each edge must be accepted
with the previous output as its exact floor and continuation. -/
inductive LiveUpgradePath {Φ : List (Ty stdAlgSig × SecrecyLabel)}
    {Δ : List (BindEntry stdAlgSig)} {i o : Nat} {ty : Ty stdAlgSig} {sec : SecrecyLabel}
    (F : ty.denote → ObsState → Prop) :
    {src dst : UpgradeBundle stdAlgSig Φ Δ i o ty sec} → {a b : Ty stdAlgSig} →
    FloorLiveCert F src → DelimitedResumption stdAlgSig Φ i o ty a →
    FloorLiveCert F dst → DelimitedResumption stdAlgSig Φ i o ty b → Prop where
  | refl {src a} (fl : FloorLiveCert F src) (k : DelimitedResumption stdAlgSig Φ i o ty a) :
      LiveUpgradePath F fl k fl k
  | step {src mid a b c} {fl : FloorLiveCert F src} {k : DelimitedResumption stdAlgSig Φ i o ty a}
      {fm : FloorLiveCert F mid} {pending : DelimitedResumption stdAlgSig Φ i o ty b}
      (prev : LiveUpgradePath F fl k fm pending)
      (s : RatchetSubmission F mid) (cl : UpgradeClaim) (p : RootedZkAuroraBundle)
      (limit : Nat) (state : MachineState)
      (ad : SyntacticMigrationAdapter stdAlgSig Φ i o ty ty b c)
      (Sem : GroundTerm → Prop) (rules : RootedRulesSound cl.goal Sem)
      {fn : FloorLiveCert F s.candidate} {next : DelimitedResumption stdAlgSig Φ i o ty c}
      (ok : verifyPermissionlessZkRatchetUpgrade mid fm s cl p limit state ad pending =
        some (fn, next)) : LiveUpgradePath F fl k fn next

theorem liveUpgradePath_conserves_holds
    {dst : UpgradeBundle stdAlgSig Φ Δ i o ty sec}
    {fl : FloorLiveCert floorSpec dst} {next : DelimitedResumption stdAlgSig Φ i o ty b}
    (path : LiveUpgradePath floorSpec live r fl next) :
    next.pHeld = r.pHeld ∧ next.pReleased = r.pReleased ∧
    (∀ sc tick, slotInventory (next.liveSlot sc tick) = slotInventory (r.liveSlot sc tick)) ∧
    (∃ last obs, bundleExec dst live.exitPhi live.exitDelta live.exitState =
      (.ok live.exitValue last, obs) ∧ obsProj last = live.exitObs) := by
  suffices h : next.pHeld = r.pHeld ∧ next.pReleased = r.pReleased ∧
      (∀ sc tick, slotInventory (next.liveSlot sc tick) = slotInventory (r.liveSlot sc tick)) ∧
      fl.exitPhi = live.exitPhi ∧ fl.exitDelta = live.exitDelta ∧ fl.exitState = live.exitState ∧
      fl.exitValue = live.exitValue ∧ fl.exitObs = live.exitObs by
    obtain ⟨held, rel, inv, hp, hd, hs, hv, ho⟩ := h
    refine ⟨held, rel, inv, ?_⟩
    rw [← hp, ← hd, ← hs, ← hv, ← ho]
    exact fl.exit_callable
  induction path with
  | refl => exact ⟨rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
  | step prev s cl p limit state ad Sem rules ok ih =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, held, rel, inv, _, _, rfl⟩ :=
      verifyPermissionlessZkRatchetUpgrade_sound _ _ s cl p limit state ad _ Sem rules _ _ ok
    exact ⟨held.trans ih.1, rel.trans ih.2.1,
      fun sc tick => (inv sc tick).trans (ih.2.2.1 sc tick), ih.2.2.2⟩

/-- A caller cannot lower the declared budget to hide an expensive tape,
even when the claim's nominal cap fits the installed policy. -/
theorem permissionless_underreported_tape_rejected (wire : AurmBundle)
    (decoded : decodeAurm packet.bytes = some wire) (low : cap < rootedSpend wire) :
    verifyPermissionlessZkRatchetUpgrade old live sub claim packet cap st adapter r = none := by
  unfold verifyPermissionlessZkRatchetUpgrade
  apply ite_eq_right
  intro ok
  obtain ⟨policy, ran⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1
  have root := ((zkAurora12RegionBook_accepts_iff _ _ _ _ _).mp
    ((ZkAuroraCircuitBook.run_iff _ _).mp ran)).1
  simp only [checkRooted, decoded, Bool.and_eq_true, rootedLob, decide_eq_true_eq] at root
  exact Nat.not_le.mpr low (root.2.1.symm ▸ Nat.le_trans root.2.2 (of_decide_eq_true policy))

/-- Assemble the three independent checks symbolically. This avoids
normalizing a concrete book or re-decoding the wire in the kernel. -/
theorem admissionChecks_of_replay (wire : AurmBundle)
    (limit : claim.goal.lobCap ≤ cap)
    (root : checkRooted claim.goal packet = true)
    (bound : claim.goal.conclusion = upgradeConclusion claim.cost)
    (cost : checkRatchetBundleCost old claim.goal.trust claim.goal.fuel claim.cost sub = .ok)
    (decoded : decodeAurm packet.bytes = some wire)
    (valid : ValidAurmBundle (conversionSection wire))
    (kernel : verifyAurmBundle (encodeAurm (conversionSection wire)) = true)
    (trace : checkUpgradeTrace claim.goal wire = true) :
    admissionChecks old sub claim packet cap st = true := by
  have accept := (zkAurora12RegionBook_accepts_iff old sub claim packet st).mpr
    ⟨root, bound, cost⟩
  have run := (ZkAuroraCircuitBook.run_iff _ _).mpr accept
  simp only [admissionChecks, decide_eq_true limit, run, replayUpgrade, decoded,
    decide_eq_true valid, kernel, trace, Bool.true_and]

@[expose] def upgradeLease :=
  { soonSlotExampleResumption true (.exclLeaf (.inFlightLease 5 7)) with
    continuationBudget := 3 }

@[expose] def upgradeRequest : UpgradeClaim := ⟨witnessGoal, witnessCost⟩

theorem upgradeAdmission_witness :
    admissionChecks witnessOldBundle witnessSubmission upgradeRequest witnessPacket 1
      witnessGenesisFloorLive.exitState = true := by
  have valid : ValidAurmBundle (conversionSection witnessWire) := by decide +kernel
  refine admissionChecks_of_replay _ _ _ _ _ _ witnessWire (Nat.le_refl 1)
    witnessRoot rfl witnessChecked witnessDecoded valid ?_ witnessTrace
  rw [verifyAurmBundle_encodeAurm _ valid]
  decide +kernel

theorem permissionless_upgrade_witness :
    ∃ fl next, verifyPermissionlessZkRatchetUpgrade witnessOldBundle witnessGenesisFloorLive
      witnessSubmission upgradeRequest witnessPacket 1 witnessGenesisFloorLive.exitState
      .identity upgradeLease = some (fl, next) ∧
      next.pHeld = .exclLeaf (.inFlightLease 5 7) ∧ next.gen = 7 ∧
      resumptionGrade next.pHeld = .linExact := by
  unfold verifyPermissionlessZkRatchetUpgrade
  rw [ite_eq_left upgradeAdmission_witness]
  exact ⟨_, _, rfl, rfl, rfl, rfl⟩

theorem permissionless_rejects_unpaid_cut :
    verifyPermissionlessZkRatchetUpgrade witnessOldBundle witnessGenesisFloorLive
      witnessSubmission upgradeRequest witnessPacket 0 witnessGenesisFloorLive.exitState
      .identity upgradeLease = none :=
  permissionless_underfunded_rejected _ _ _ _ _ _ _ _ _ (by decide)

theorem permissionless_rejects_substituted_drop :
    verifyPermissionlessZkRatchetUpgrade witnessOldBundle witnessGenesisFloorLive
      witnessSubmission ⟨witnessGoal, { witnessCost with requiredDrop := 6 }⟩ witnessPacket 1
      witnessGenesisFloorLive.exitState .identity upgradeLease = none := by
  apply permissionless_forged_claim_rejected
  intro eq
  have wrong := congrArg (fun g => match g with
    | GroundTerm.sym _ xs => xs[1]?) eq
  exact (by decide : (some (GroundTerm.sym 5 [])) ≠ some (.sym 6 [])) wrong

theorem permissionless_live_path_witness :
    ∃ (fl : FloorLiveCert witnessFloorInv witnessNewBundle)
      (next : DelimitedResumption stdAlgSig [] 0 0 (.word 64) (.word 64)),
      LiveUpgradePath witnessFloorInv witnessGenesisFloorLive upgradeLease fl next ∧
      next.pHeld = .exclLeaf (.inFlightLease 5 7) := by
  obtain ⟨fl, next, ok, held, _⟩ := permissionless_upgrade_witness
  exact ⟨fl, next, .step (.refl _ _) witnessSubmission upgradeRequest witnessPacket 1
    witnessGenesisFloorLive.exitState .identity WitnessSem witnessRules ok, held⟩

/-- A conversion-only proof with a forged conclusion cannot replace the
joined proof, even with valid Pareto evidence and the correct cost claim. -/
theorem permissionless_rejects_forged_wire :
    verifyPermissionlessZkRatchetUpgrade witnessOldBundle witnessGenesisFloorLive
      witnessSubmission upgradeRequest ⟨testBundle6_badForgedConcl, witnessGoal.payload⟩ 1
      witnessGenesisFloorLive.exitState .identity upgradeLease = none := by
  let forged := { diamondBundle with targetConclH := 3 }
  have decoded : decodeAurm testBundle6_badForgedConcl = some forged :=
    decodeAurm_encodeAurm forged (by decide +kernel)
  unfold verifyPermissionlessZkRatchetUpgrade
  apply ite_eq_right
  intro h
  have ran := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  have root := ((zkAurora12RegionBook_accepts_iff _ _ _ _ _).mp
    ((ZkAuroraCircuitBook.run_iff _ _).mp ran)).1
  obtain ⟨wire, replay⟩ := checkRooted_sound _ _ _ witnessRules root
  have eq : wire = forged := Option.some.inj (replay.decoded.symm.trans decoded)
  have count := replay.citations.1
  rw [eq] at count
  exact (by decide : ¬ 3 ≤ 1) count

end Aurora.OS
end
