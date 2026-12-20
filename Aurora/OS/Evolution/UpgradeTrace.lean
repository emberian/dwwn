module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lithium.ZkBook

/-! # Replay the rooted AURM proof as a twelve-region activation trace

The caller cannot substitute an independently accepted micro task. Conversion
steps and ground substitutions come from the same decoded tape. The schedule
comes from the compiled book. The tree checker needs the maximum path charge,
whereas the packed tape checker also pays for shared and unused rows.
-/

public section

namespace Aurora.OS

open Aurora.Core Aurora.Core.Judge Aurora.Lithium Aurora.MicroKernel.AuroracMicro

/-- Preserve instruction numbering. The structural conversion DAG has no
implicit sweep or normalization instructions, so these require an expanded
proof before submission to the dual checker. -/
@[expose] def structuralConvStep : ConvTapeStep → Option ConvStep
  | .refl h => some (.refl h)
  | .symm i => some (.symm i)
  | .trans i j => some (.trans i j)
  | .congKids op _ _ is => some (.congKids op is)
  | .betaCut pol _ _ p t c => some (.betaCut pol p t c)
  | .deltaUnfold sym _ _ => some (.deltaUnfold sym)
  | .prim64Bin op x y _ _ => some (.prim64Bin op x y)
  | .sweepCong .. | .normEval .. | .normPolyEq .. => none

/-- Dereference every binding, including those unused by the rule. A
dangling handle fails the entire step and cannot shadow another binding. -/
@[expose] def structuralDerivStep (arena : GroundArena) (e : DerivTapeEntry) :
    Option DerivStep := do
  let pairs ← mapOptionList (fun p : Nat × Nat =>
    (groundArenaDecode arena p.2).map (fun term => (p.1, term))) e.bindings
  return ⟨e.ruleIdx, pairs, e.premIndices⟩

@[expose] def upgradeMicroTask (g : RootedGoal) (b : AurmBundle) : Option AuroracMicroTask := do
  let a ← toCamArena? b.camNodes
  let left ← arenaGet? a g.lhs
  let right ← arenaGet? a g.rhs
  let conv ← mapOptionList (fun step => (lowerStep b.camNodes a step).bind structuralConvStep)
    b.convSteps.toList
  let deriv ← mapOptionList (structuralDerivStep b.groundArena) b.derivSteps.toList
  return ⟨a, conv, g.convRoot, left, right, deriv, b.derivSteps.size - 1, g.conclusion, g.payload⟩

/-- The entry invokes precisely the leaves of the compiled book. All
leaves borrow the same arena sequentially. Only the derivation call
debits reflection, including the cut fact cited by the root. -/
@[expose] def scheduleUpgrade (g : RootedGoal) (b : AurmBundle) (task : AuroracMicroTask)
    (depth : Nat) : ZkAuroraTrace :=
  let calls := regionCalls g.payload
  let charge := fun r : ZkAuroraRegionId => if r = .r5DerivDag then depth else 0
  let words := b.maxArenaBytes / 8
  let fuel := g.fuel + 1
  let root : ZkAuroraActivation := ⟨.r0Entry, fuel, g.lobCap, g.lobCap - depth, words, 0⟩
  { activations := root :: calls.map fun r => ⟨r, g.fuel, charge r, 0, words, 0⟩
    links := calls.map fun r => ⟨.r0Entry, r, fuel, g.fuel, charge r, words, 0⟩
    entryStatus := 0
    entryFuel := fuel
    totalLobCap := g.lobCap
    maxArenaWords := words
    microTask := task }

theorem scheduleUpgrade_spend (g : RootedGoal) (b : AurmBundle) (task : AuroracMicroTask)
    (depth : Nat) : sumLobSpent (scheduleUpgrade g b task depth).links = depth := by
  unfold scheduleUpgrade
  cases g.payload <;> exact Nat.zero_add depth

@[expose] def upgradeTrace (g : RootedGoal) (b : AurmBundle) : Option ZkAuroraTrace := do
  let costs ← ReplayCosts.scan b.rules b.derivSteps.toList .start
  let depth ← costs.maxPlusHorizon
  let task ← upgradeMicroTask g b
  return scheduleUpgrade g b task depth

@[expose] def checkUpgradeTrace (g : RootedGoal) (b : AurmBundle) : Bool :=
  match upgradeTrace g b with
  | none => false
  | some t => verifyZkAuroraTrace b.toGlobalEnv b.toUnfoldSet g.registry g.trust t g.lobCap

theorem checkUpgradeTrace_sound (g : RootedGoal) (b : AurmBundle)
    (ok : checkUpgradeTrace g b = true) :
    ∃ t, upgradeTrace g b = some t ∧
      verifyZkAuroraTrace b.toGlobalEnv b.toUnfoldSet g.registry g.trust t g.lobCap = true ∧
      t.microTask.expectedConcl = g.conclusion ∧ t.microTask.certCut = g.payload ∧
      sumLobSpent t.links ≤ rootedSpend b := by
  unfold checkUpgradeTrace at ok
  split at ok
  · cases ok
  · rename_i t ht
    refine ⟨t, ht, ok, ?_⟩
    simp only [upgradeTrace, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ht
    obtain ⟨costs, scan, depth, root, task, built, rfl⟩ := ht
    rw [scheduleUpgrade_spend, rootedSpend, scan]
    refine ⟨?_, ?_, maxPlusHorizon_le_tapeWork costs root⟩ <;>
      simp only [upgradeMicroTask, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at built <;>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := built <;> rfl

/-- Replay of the selected cut against the packet's exact book schedule.
The activation graph, tree replay and packed tape refer to one proof. -/
structure UpgradeTraceReplay (g : RootedGoal) (p : RootedZkAuroraBundle)
    (Sem : GroundTerm → Prop) (b : AurmBundle) (t : ZkAuroraTrace) : Prop where
  built : upgradeTrace g b = some t
  verified : verifyZkAuroraTrace b.toGlobalEnv b.toUnfoldSet g.registry g.trust t g.lobCap = true
  conclusion : t.microTask.expectedConcl = g.conclusion
  cut : t.microTask.certCut = g.payload
  spend : sumLobSpent t.links ≤ rootedSpend b
  activations : t.activations.map (·.region) = .r0Entry :: regionCalls p.payload
  links : t.links.map (fun l => (l.caller, l.callee)) =
    (regionCalls p.payload).map (fun r => (.r0Entry, r))
  mask : ∀ r, hasRegionActivation t.activations r = regionEnabled p.payload r
  reachable : ∀ a ∈ t.activations, ZkAuroraReachable t a.region
  budget : sumLobSpent t.links ≤ t.totalLobCap ∧ t.totalLobCap ≤ g.lobCap
  space : t.maxArenaWords * 8 ≤ AURORAC_MICRO_MAX_BYTES
  conversion : ConvRel b.toGlobalEnv b.toUnfoldSet t.microTask.convLhs t.microTask.convRhs
  sem : Sem g.conclusion
  meaning : CertCutMeaning p.payload

theorem upgradeTrace_replay {g : RootedGoal} {p : RootedZkAuroraBundle}
    {Sem : GroundTerm → Prop} {b : AurmBundle}
    (replay : RootedReplay g p Sem b) (ok : checkUpgradeTrace g b = true) :
    ∃ t, UpgradeTraceReplay g p Sem b t := by
  obtain ⟨t, built, verified, conclusion, cut, spend⟩ := checkUpgradeTrace_sound g b ok
  have rules := replay.rules
  rw [replay.registry, replay.trust] at rules
  obtain ⟨_, mask, _, reach, cap, charge, space, conv, sem, meaning⟩ :=
    verifyZkAuroraTrace_sound Sem _ _ _ _ t rules g.lobCap verified
  rw [conclusion] at sem
  rw [cut, ← replay.pinned] at mask meaning
  have schedule : t.activations.map (·.region) = .r0Entry :: regionCalls p.payload ∧
      t.links.map (fun l => (l.caller, l.callee)) =
        (regionCalls p.payload).map (fun r => (.r0Entry, r)) := by
    simp only [upgradeTrace, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at built
    obtain ⟨_, _, _, _, _, _, rfl⟩ := built
    rw [replay.pinned]
    unfold scheduleUpgrade
    cases g.payload <;> exact ⟨rfl, rfl⟩
  exact ⟨t, ⟨built, verified, conclusion, cut, spend, schedule.1, schedule.2,
    mask, reach, ⟨charge, cap⟩, space, conv, sem, meaning⟩⟩

open Aurora.Core.ABT

/-- Rooted replay checks the entire decoded verifier with the caller's
registry. The activation book reserves extra space for the selected cut,
and scope validity of the pinned arena forces every strict back-edge. -/
theorem rooted_verifyDecoded (g : RootedGoal) (p : RootedZkAuroraBundle) (b : AurmBundle)
    (decoded : decodeAurm p.bytes = some b) (ok : checkRooted g p = true) :
    verifyDecoded b p.bytes.size g.registry = true := by
  simp only [checkRooted, decoded, Bool.and_eq_true, rootedDeriv, rootedHeader, rootedCam,
    rootedConv, rootedSpace, decide_eq_true_eq, HomoiconicArena.checkHomoiconicArenaValid_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨header, cam⟩, context⟩, conv⟩, ⟨⟨⟨rules, _⟩, replay⟩, _⟩⟩, _⟩, space⟩, _⟩ := ok
  obtain ⟨_, _, trust, lhs, rhs, _⟩ := header
  have children : ∀ i : Fin b.camNodes.size, camNodeChildrenLt i.val (b.camNodes[i]'i.isLt) = true := by
    rw [cam.1]
    intro i
    have hScope := cam.2.scopes i.val i.isLt
    change HomoiconicArena.ScopedBelow i.val (g.arena.nodes[i]'i.isLt) at hScope
    cases h : (g.arena.nodes[i]'i.isLt) with
    | bvar => rfl
    | opNode op kids w hide =>
      rw [h] at hScope
      exact List.all_eq_true.mpr fun e he => decide_eq_true (hScope.2 e he)
  simp only [verifyDecoded, Bool.and_eq_true, decide_eq_true_eq, trust, lhs, rhs]
  exact ⟨⟨⟨⟨⟨⟨context, rules⟩, Nat.le_trans (Nat.le_add_right _ _) space.1⟩,
    space.2⟩, children⟩, conv⟩, replay⟩

end Aurora.OS
end
