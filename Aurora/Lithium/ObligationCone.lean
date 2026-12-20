module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lithium.ConeSoundness
public import Aurora.Lithium.ProgOutline
public import Aurora.Lithium.TwoPortAndWpc

/-!
# Incremental program refinement

This is the common entry point for specification telescopes, recorded proofs
and program updates. The examples below exercise the public API through imports.
-/

public section

namespace Aurora.Lithium.ObligationCone

open Aurora.Core.Umem
open Aurora.Lithium

/-- The concrete framed run satisfies the local postcondition and every
reachable parent at the very same load valuation. This conclusion is available
for a cached semantic witness as well as for a fresh automatic discharge. -/
theorem ProgOutlineValid.reachable {env : SpecEnv} {o : RefineOutline}
    {body : Aurora.Surface.Core.SurfTerm} (valid : ProgOutlineValid env o body)
    (st : Aurora.Core.Syntax.MachineState) (own frame total : UmemView)
    (joined : viewOp own frame = some total) (pre : LiSat own (o.owns.sep o.requires)) :
    ∃ (out : SpatialExit) (st' : Aurora.Core.Syntax.MachineState)
      (own' total' used residual : UmemView),
      execProg (o.owns.sep o.requires) body st own = some (out, st', own') ∧
      execProg (o.owns.sep o.requires) body st total = some (out, st', total') ∧
      viewOp own' frame = some total' ∧
      viewOp used residual = some own' ∧ hasExcl residual = false ∧
      (∃ v f, viewOp v f = some used ∧ LiSat v (o.ensures.atLoads out.trace.loads)) ∧
      (∀ k, SpecReachable env o.targetSpecIds k → ∃ sd v f,
        env k = some sd ∧ viewOp v f = some used ∧ LiSat v (sd.contract.atLoads out.trace.loads)) := by
  obtain ⟨_, budget, goal, resolved, hoare⟩ := valid
  obtain ⟨out, st', own', total', used, _, residual, ownRun, totalRun, op, partition, free, _, _, sat, _⟩ :=
    hoare st own frame total joined pre
  obtain ⟨post, _, contracts⟩ := liSat_resolveTargetGoal_extract_atLoads env (o.coneFuel budget)
    o.targetSpecIds o.ensures goal used out.trace.loads resolved sat
  exact ⟨out, st', own', total', used, residual, ownRun, totalRun, op, partition, free, post, contracts⟩

/-! ## Checked examples -/

/-- Base owns the only spatial resource. The four literal digests are reference values
for the DSL's structural digest computation, checked below. -/
@[expose] def diamondSpecs : List SpecDef :=
  [⟨1, "Base", .ownsSoonSlot [1] 7 3, 0x541e6e5c7d5bc4b3, []⟩,
   ⟨2, "Left", .emp, 0x4fed953aa6f04dfe, [1]⟩,
   ⟨3, "Right", .emp, 0x8507f2fde9b2e937, [1]⟩,
   ⟨4, "Top", .emp, 0x96f3e7d02fb74941, [2, 3]⟩]

theorem diamond_body_digests :
    diamondSpecs.all (fun d => d.bodyDigest == computeSpecBodyDigest d.id d.contract d.parentDeps) =
      true := by decide

/-- Detect a digest edit even if all other fields agree, and a body edit even if the
digest was not refreshed. Reinstalling the same entry leaves its support live. -/
theorem digest_diff_tracks_edits :
    let env := SpecEnv.ofList diamondSpecs
    let changed := SpecEnv.insert (SpecEnv.insert (SpecEnv.insert env
      ⟨1, "Base", .ownsSoonSlot [1] 7 3, 0, []⟩)
      ⟨2, "Left", .emp, 0x4fed953aa6f04dfe, [1]⟩)
      ⟨3, "Right", .emp, 0x8507f2fde9b2e937, [2]⟩
    changedSpecIdsByDigest env changed [1, 2, 3, 4] = [1, 3] := by
  rfl

@[expose] def diamondRaw : RefineOutline :=
  { nodeId := 10, name := "TopStep", owns := .ownsSoonSlot [1] 7 3, requires := .emp,
    ensures := .emp, targetSpecIds := [4], status := .openHole "auto_li" .emp }

/-- Four distinct reads suffice, one slot discharges the diamond, and removing it fails. -/
theorem diamond_dag_cone_discharges_once :
    let env := SpecEnv.ofList diamondSpecs
    let checked := dischargeOutline env 32 diamondRaw
    WfSpecTele [] diamondSpecs ∧
    resolveTargetGoal env 4 [4] .emp =
      some (.sep (.sep (.sep (.sep .emp .emp) .emp) (.ownsSoonSlot [1] 7 3)) .emp) ∧
    (∃ frame, checked.status = .discharged 32 frame [4, 2, 1, 3]) ∧
    OutlineEntailsIn env checked ∧
    (checkOutlineProj 32 { diamondRaw with owns := .emp }).evalWithLog env =
      (false, [4, 2, 1, 3]) := by
  have hd : ∃ frame, (dischargeOutline (SpecEnv.ofList diamondSpecs) 32 diamondRaw).status =
      .discharged 32 frame [4, 2, 1, 3] := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ := hd
  exact ⟨rfl, rfl, ⟨f, hf⟩, (dischargeOutline_certified _ _ _ _ _ hf).2.2, rfl⟩

/-- Sample 3-level stratified acyclic telescope (`PteDisjointInv ← CapNodeInv ← SyscallSpec`)
plus an independent spec (`TelemetrySpec`). -/
@[expose] def sampleStratifiedSpecs : List SpecDef := [
  { id := 1, name := "PteDisjointInv",
    contract := .ownsAnchor [⟨0, by omega⟩, ⟨0, by omega⟩] 0x1111,
    bodyDigest := 0x101, parentDeps := [] },
  { id := 2, name := "CapNodeInv",
    contract := .holdsSensory [⟨0, by omega⟩, ⟨1, by omega⟩] 0x2222,
    bodyDigest := 0x202, parentDeps := [1] },
  { id := 3, name := "SyscallSpec",
    contract := .ownsSoonSlot [⟨0, by omega⟩, ⟨2, by omega⟩] 4 1,
    bodyDigest := 0x303, parentDeps := [2] },
  { id := 4, name := "TelemetrySpec",
    contract := .holdsSensory [⟨1, by omega⟩, ⟨0, by omega⟩] 0x4444,
    bodyDigest := 0x404, parentDeps := [] }
]

/-- Closed zero-hypothesis witness establishing `NoDupSpecIds` and `WfSpecTele`. -/
theorem sampleStratifiedSpecs_wf_witness :
    NoDupSpecIds sampleStratifiedSpecs ∧ WfSpecTele [] sampleStratifiedSpecs :=
  ⟨rfl, rfl⟩

@[expose] def sampleSpecEnv : SpecEnv :=
  SpecEnv.ofList sampleStratifiedSpecs

/-- An outline cannot hide an unconsumed slot in its inferred frame. -/
theorem autoLi_rejects_unused_slot :
    let bad : RefineOutline :=
      { nodeId := 0, name := "unused", owns := .ownsSoonSlot [3] 7 1, requires := .emp,
        ensures := .emp, targetSpecIds := [], status := .openHole "unused" .emp }
    (checkOutlineProj 8 bad).evalWithLog sampleSpecEnv = (false, []) := rfl

/-- Sample outline referencing ONLY `SyscallSpec` (`id = 3`); transitive `ReadTree` expansion
automatically records the full cone `[3, 2, 1]`. -/
@[expose] def sampleSyscallRaw : RefineOutline :=
  { nodeId        := 30
    name          := "SyscallStep"
    owns          := .sep (.ownsAnchor [⟨0, by omega⟩, ⟨0, by omega⟩] 0x1111)
                          (.holdsSensory [⟨0, by omega⟩, ⟨1, by omega⟩] 0x2222)
    requires      := .ownsSoonSlot [⟨0, by omega⟩, ⟨2, by omega⟩] 4 1
    ensures       := .emp
    targetSpecIds := [3]
    status        := .openHole "init" .emp }

@[expose] def sampleSyscallDischarged : RefineOutline :=
  dischargeOutline sampleSpecEnv 32 sampleSyscallRaw

/-- Closed zero-hypothesis witness establishing transitive cone recording `[3, 2, 1]`,
`OutlineEntailsIn`, and `TelescopeDischargedValid`. -/
theorem obligationCone_closed_witness :
    sampleSyscallDischarged.status.recordedCone = [3, 2, 1] ∧
    OutlineEntailsIn sampleSpecEnv sampleSyscallDischarged ∧
    TelescopeDischargedValid sampleSpecEnv [sampleSyscallDischarged] := by
  have hCone : sampleSyscallDischarged.status.recordedCone = [3, 2, 1] := rfl
  have hStat : ∃ f, sampleSyscallDischarged.status = .discharged 32 f [3, 2, 1] :=
    ⟨_, rfl⟩
  obtain ⟨f, hf⟩ := hStat
  have hSound := dischargeOutline_sound sampleSpecEnv 32 sampleSyscallRaw f [3, 2, 1] hf
  exact ⟨hCone, hSound.2.2, dischargeOutline_valid sampleSpecEnv 32 sampleSyscallRaw⟩

/-- The identity entailment on an abstract wand is independent of whether
the automatic checker can synthesize any particular heap for that wand. -/
@[expose] def semanticRaw : RefineOutline :=
  { nodeId := 11, name := "Forward", owns := .wand .emp .emp, requires := .emp
    ensures := .wand .emp .emp, targetSpecIds := [1]
    status := .openHole "forward" (.wand .emp .emp) }

@[expose] def semanticEnv : SpecEnv :=
  SpecEnv.ofList [⟨1, "NoExtraOwnership", .emp, computeSpecBodyDigest 1 .emp [], []⟩,
                  ⟨2, "Side", .emp, computeSpecBodyDigest 2 .emp [], []⟩]

@[expose] def forwardProof : SemanticOutlineProof semanticEnv semanticRaw where
  holeName := "forward"
  witnessDigest := 0x1011
  budget := 32
  goal := .sep (.wand .emp .emp) .emp
  isHole := rfl
  resolves := rfl
  valid := fun v h => ⟨v, .hole, viewOp_hole_right _, h, rfl⟩

@[expose] def semanticFilled : RefineOutline := fillHoleWithProof semanticEnv semanticRaw forwardProof

/-- This inhabited hole cannot be discharged by canonical precondition synthesis.
A direct Lean witness fills it, a disjoint edit preserves it, and a dependency
edit blocks the same candidate with the exact dead support. -/
theorem semantic_hole_witness :
    let side : SpecMixinLayer :=
      { overrides := [⟨2, "Side", .ownsSoonSlot [1] 7 1, 0x2222, []⟩] }
    LiSat .hole (semanticRaw.owns.sep semanticRaw.requires) ∧
    (dischargeOutline semanticEnv 32 semanticRaw).status.isOpenHole = true ∧
    ValidProofTelescope semanticEnv [semanticFilled] ∧
    OutlineCertificate semanticEnv semanticFilled 32 .hole [1] ∧
    OutlineEntailsIn (applySpecMixinLayer semanticEnv side) semanticFilled ∧
    (reopenOutline [1] semanticFilled).status = .blocked 32 .hole [1] [1] := by
  let side : SpecMixinLayer :=
    { overrides := [⟨2, "Side", .ownsSoonSlot [1] 7 1, 0x2222, []⟩] }
  have valid := (fillHoleWithProof_sound semanticEnv semanticRaw forwardProof).2
  have kept := mixin_override_preserves_semantic_hole_proof semanticEnv semanticRaw forwardProof side rfl
  refine ⟨⟨.hole, .hole, rfl, ?_, rfl⟩, rfl, valid,
    (valid semanticFilled (.head _) 32 .hole [1] rfl).1, kept.2.1, rfl⟩
  change LiSat .hole (.wand .emp .emp)
  intro v w hv hop
  rw [viewOp_hole_left] at hop
  cases hop
  exact hv

/-- The final ancestor is beyond the old read limit. Every specification
contributes its own conjunction node to the checked postcondition. -/
@[expose] def chainSpecEnv : SpecEnv
  | 0 => none
  | n + 1 => some ⟨n + 1, "chain", .emp, UInt64.ofNat n, if n = 0 then [] else [n]⟩

set_option maxRecDepth 4096 in
theorem dynamic_cone_crosses_32 :
    let o : RefineOutline :=
      { nodeId := 12, name := "Deep", owns := .emp, requires := .emp, ensures := .emp
        targetSpecIds := [33], specCount := 33, status := .openHole "deep" .emp }
    ((targetProjection 0 o).evalWithLog chainSpecEnv).1.isSome = true ∧
    (checkOutlineProj 80 o).evalWithLog chainSpecEnv = (true, (List.range' 1 33).reverse) :=
  ⟨rfl, rfl⟩

end Aurora.Lithium.ObligationCone

end
