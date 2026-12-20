module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public meta import Lean
public import Aurora.Surface.Core
public import Aurora.Surface.Elab
public import Aurora.Lithium.ObligationCone

/-!
# `Aurora.Surface.Examples` — End-to-End Live Tests for `aurora%`, `#aurora_module`, `#aurora_refine`, & Stratified Obligation Cones

Exercises the complete Brick B Deliverable 3 surface stack end-to-end inside Lean `v4.37.1`:
1. Live closed & open-`Φ` `aurora%` programs (`commit[local]`, `let_phi`, `need`, `cap_store`/`cap_load`,
   `cap_check`, `if_mux`, `park_cut`/`fill_cut`, `gf64` & `fp61` ring arithmetic) elaborating directly
   to kernel-typed `Aurora.Core.Syntax.Term`s with exact `evalSem`, `StepObs.memAccesses`, and
   `costStaticCircuit` verification;
2. Live `aurora_cam%` lowering into `Aurora.Core.ABT` + `CamSummary64`;
3. Live `#aurora_module VaultSpec` & `#aurora_refine` with automatic `by auto_li` discharge and
   typed `?upgrade_hole` hole filling;
4. Live 3-level stratified `#aurora_module KernelTelescope` (`PteDisjointInv ← CapNodeInv ← SyscallSpec`
   + independent `TelemetrySpec`), proving `SpecMixinLayer` disjoint framing
   (`mixin_override_preserves_disjoint_cones`), transitive root-ancestor blocking preserving stored
   certificate metadata (`reopenOutline_blocked_exact` / `Obend.Slot`), and multi-candidate fallback
   resolution (`resolveOutlineCandidates_sound`).
-/

public section

namespace Aurora.Surface.Examples

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Core.Umem
open Aurora.Core.ABT
open Aurora.Lithium
open Aurora.Lithium.ObligationCone
open Aurora.Surface.Core
open Aurora.Surface.Elab

/-! ## 1. Live `aurora% { ... }` & Open-`Φ` Programs + Execution / Cost Proofs -/

/-- Named-variable `let_phi` + `commit[local]` + `read_cell` program elaborated directly to a
real typed `Syntax.Term`. -/
def commitProg : Term stdAlgSig [] [] 0 0 (.word 64) .pub :=
  aurora% {
    let_phi x : word64 := ret 40#64;
    commit[local] c : lin pub word64 := x +64 2#64;
    ret (read_cell c)
  }

/-- Open-`Φ` `aurora% (x : pub word64, k : hid gf64) { ... }` program consuming both a `@Pub`
ambient word and a `@Hid` secret `GF(2^64)` key via blinded commitment. -/
def openPhiSecretProg :
    Term stdAlgSig [(.word 64, .pub), (.alg .gf2_64, .hid)] [] 0 0 (.alg .gf2_64) .hid :=
  aurora% (x : pub word64, k : hid gf64) {
    commit[blinded] c : lin hid gf64 := k +r gf64(3);
    ret (read_cell c)
  }

/-- Hardware-faithful `cap_store` + `cap_load` program targeting `bank := 7, space := 1, byteWidth := 4`:
stores `0x12345678#64` and loads it back, emitting two exact `MemAccess` events in `StepObs`. -/
def capStoreLoadProg : Term stdAlgSig [] [] 0 0 (.word 64) .pub :=
  aurora% {
    cap_store[7, 1](cap(1, 7, 3), addr(4096), 0x12345678#64, 4);
    cap_load[7, 1](cap(1, 7, 1), addr(4096), 4) => loaded : lin;
    ret loaded
  }

/-- `cap_store` with mismatched bank (`expectedBank := 7` vs `cap.bankId := 9`) trapping `.capFault`. -/
def capBankMismatchTrapProg : Term stdAlgSig [] [] 0 0 (.word 64) .pub :=
  aurora% {
    cap_store[7, 1](cap(1, 9, 3), addr(4096), 99#64, 8);
    ret 99#64
  }

/-- `cap_check` shorthand passing write-capability verification followed by linear XOR. -/
def capCheckPassProg : Term stdAlgSig [] [] 0 0 (.word 64) .pub :=
  aurora% {
    cap_check[7, 1](cap(1, 7, 3), addr(4096), 8, write 111#64);
    need v : lin pub word64 := 19#64 ^64 23#64;
    ret v
  }

/-- `cap_check` with read-only capability (`rights = 1`) trapping `.capFault` on `write` check. -/
def capCheckTrapProg : Term stdAlgSig [] [] 0 0 (.word 64) .pub :=
  aurora% {
    cap_check[7, 1](cap(1, 7, 1), addr(4096), 8, write 111#64);
    ret 99#64
  }

/-- Multi-regime prime field $\mathbb{F}_{p_{61}}$ (`fp61`) arithmetic program. -/
def fp61RingProg : Term stdAlgSig [] [] 0 0 (.alg .fp61) .pub :=
  aurora% {
    let_phi a : fp61 := ret fp61(7);
    need b : lin pub fp61 := scale(3, a) +r fp61(5);
    ret (b *r fp61(2))
  }

/-- Branching `if_mux` program with unsigned 64-bit comparison `<64`. -/
def ifMuxProg : Term stdAlgSig [] [] 0 0 (.word 64) .pub :=
  aurora% {
    let_phi flag : bool := ret (5#64 <64 10#64);
    if_mux flag then { ret 100#64 } else { ret 200#64 }
  }

/-- Asynchronous subtractive half-cut (`park_cut`) producing a `co_cut(word64, word64)`. -/
def parkCutProg : Term stdAlgSig [] [] 0 0 (.coCut (.word 64) (.word 64)) .pub :=
  aurora% {
    park_cut[3, 1, 77](word64, 42#64)
  }

/-- Live `aurora_cam%` lowering of `commitProg` to `ABT(KernelOp)` + `CamSummary64`. -/
def commitCam : CamLoweringResult :=
  aurora_cam% {
    let_phi x : word64 := ret 40#64;
    commit[local] c : lin pub word64 := x +64 2#64;
    ret (read_cell c)
  }

/-- `commitProg` evaluates under `evalSem` to `42#64`, absorbs `[0x1001, 0, 42]`, and prices
deterministically under `costStaticCircuit` (`committedCells = 1`, `maxDegree = 1`). -/
theorem commitProg_eval_and_cost :
    (match (evalSem .nil .nil sampleInitMachine commitProg).1 with
     | .ok v st' => v = 42#64 ∧ st'.transcript = [0x1001, 0, 42]
     | .trapped _ _ => False) ∧
    (costStaticCircuit commitProg).committedCells = 1 ∧
    (costStaticCircuit commitProg).maxDegree = 1 := by
  exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- `openPhiSecretProg` evaluates on ambient `(7#64, GF2_64 5)` to `GF2_64 (5 ^^^ 3) = GF2_64 6`
and uses blinded transcript commitment (`blindNonce = 1`). -/
theorem openPhiSecretProg_eval :
    let φ : PhiEnv (Sig := stdAlgSig) [(.word 64, .pub), (.alg .gf2_64, .hid)] :=
      .cons 7#64 (.cons (GF2_64.mk 5#64) .nil)
    match (evalSem φ .nil sampleInitMachine openPhiSecretProg).1 with
    | .ok v st' => v = GF2_64.mk 6#64 ∧ st'.blindNonce = 1
    | .trapped _ _ => False := by
  exact ⟨rfl, rfl⟩

/-- `capStoreLoadProg` executes real 4-byte store+load at `(space=1, addr=4096)` recording both
`MemAccess` events in `StepObs`, while `capBankMismatchTrapProg` and `capCheckTrapProg` trap `.capFault`. -/
theorem capStoreLoad_and_traps_eval :
    let (resSL, obsSL) := evalSem .nil .nil sampleInitMachine capStoreLoadProg
    (match resSL with
     | .ok v _ => v = 0x12345678#64
     | .trapped _ _ => False) ∧
    obsSL.memAccesses =
      [{ space := 1, addr := 4096#64, byteCount := 4, isWrite := true },
       { space := 1, addr := 4096#64, byteCount := 4, isWrite := false }] ∧
    (match (evalSem .nil .nil sampleInitMachine capBankMismatchTrapProg).1 with
     | .trapped reason _ => reason = .capFault
     | .ok _ _ => False) ∧
    (match (evalSem .nil .nil sampleInitMachine capCheckPassProg).1 with
     | .ok v st => v = 4#64 ∧ st.mem 1 4096#64 = 111#64
     | .trapped _ _ => False) ∧
    (match (evalSem .nil .nil sampleInitMachine capCheckTrapProg).1 with
     | .trapped reason _ => reason = .capFault
     | .ok _ _ => False) := by
  exact ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl⟩

/-- `fp61RingProg` evaluates in $\mathbb{F}_{p_{61}}$ to `52` with `0` committed cells,
`ifMuxProg` evaluates to `100#64`, and `parkCutProg` parks `(slotIdx=3, gen=1, payload=42)`. -/
theorem fp61_ifMux_parkCut_eval :
    (match (evalSem .nil .nil sampleInitMachine fp61RingProg).1 with
     | .ok v _ => v = Fp61.ofNat 52
     | .trapped _ _ => False) ∧
    (costStaticCircuit fp61RingProg).committedCells = 0 ∧
    (match (evalSem .nil .nil sampleInitMachine ifMuxProg).1 with
     | .ok v _ => v = 100#64
     | .trapped _ _ => False) ∧
    (match (evalSem .nil .nil sampleInitMachine parkCutProg).1 with
     | .ok pc _ => pc.slotIdx = 3 ∧ pc.gen = 1 ∧ pc.payload = 42#64
     | .trapped _ _ => False) := by
  exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩⟩

/-- `commitCam` is closed (`looseB = false`), so `ABT.subst` bypasses traversal identically. -/
theorem commitCam_closed_bypass (σ : Nat → ABT) :
    commitCam.summary.looseB = false ∧ subst σ commitCam.abt = commitCam.abt := by
  refine ⟨rfl, ?_⟩
  exact closed_subst_bypass σ commitCam.abt rfl

/-! ## 2. Live `#aurora_module` & `#aurora_refine` 3-Layer Compositional Verification -/

#aurora_module VaultSpec {
  spec AnchorInv [id := 1] := owns_anchor [0, 1] 0xABCD;
  spec SlotInv   [id := 2] := holds_sensory [2] 0x1234;
  refine WithdrawStep [id := 10]
    owns (owns_anchor [0, 1] 0xABCD)
    requires (owns_soon [3] 7 1)
    ensures (owns_soon [3] 7 1)
    refines [1]
    by auto_li;
  refine PendingUpgrade [id := 11]
    owns (holds_sensory [2] 0x1234)
    requires emp
    ensures emp
    refines [2]
    by ?upgrade_hole
}

#aurora_refine AuditStep [id := 20] in VaultSpec.specEnv
  owns (owns_anchor [0, 1] 0xABCD)
  requires (holds_sensory [2] 0x1234)
  ensures (holds_sensory [2] 0x1234)
  refines [1, 2]
  by auto_li

/-- Initial state of `VaultSpec`: `WithdrawStep` is automatically discharged (`cone = [1]`),
while `PendingUpgrade` remains open at typed hole `?upgrade_hole`. -/
theorem vaultSpec_initial_status :
    VaultSpec.WithdrawStep.status.isDischarged = true ∧
    VaultSpec.WithdrawStep.status.recordedCone = [1] ∧
    VaultSpec.PendingUpgrade.status.isOpenHole = true ∧
    AuditStep.status.isDischarged = true ∧
    AuditStep.status.recordedCone = [1, 2] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Fill typed hole `?upgrade_hole` in `VaultSpec.outlines` via `fillTypedHoleInTelescope`. -/
def vaultSpecFilled : ProofTelescope :=
  fillTypedHoleInTelescope VaultSpec.specEnv 32 "upgrade_hole" VaultSpec.outlines

/-- Edited Layer-1 spec graph modifying ONLY `SlotInv` (`id := 2`) to a new sensory root `0x9999`. -/
def vaultSpecEnvEdited : SpecEnv :=
  SpecEnv.insert VaultSpec.specEnv
    { id := 2
      name := "SlotInv"
      contract := .holdsSensory [⟨2, by decide⟩] 0x9999
      bodyDigest := computeSpecBodyDigest 2 (.holdsSensory [⟨2, by decide⟩] 0x9999) []
      parentDeps := [] }

/-- Incrementally invalidated telescope after editing `SlotInv` (`id := 2`). -/
def vaultSpecAfterEdit : ProofTelescope :=
  reopenAffectedObligations [2] vaultSpecFilled

private theorem vaultSpecEnv_agree_outside_2 :
    ∀ k, k ∉ ([2] : List Nat) → VaultSpec.specEnv k = vaultSpecEnvEdited k := by
  intro k hk
  unfold vaultSpecEnvEdited SpecEnv.insert
  have hNe : k ≠ 2 := fun h => hk (h ▸ .head _)
  have hBeq : (k == 2) = false := beq_eq_false_iff_ne.mpr hNe
  simp [hBeq]

/-- **End-to-End Hole Filling + Candidate-Preserving Incremental Invalidation (`vaultSpec_edit_slotInv_incremental_preservation`):**
1. Filling `?upgrade_hole` discharges `PendingUpgrade` (`cone = [2]`), making the entire
   `vaultSpecFilled` telescope validly discharged;
2. Editing `SlotInv` (`id := 2`) and running `reopenAffectedObligations [2] vaultSpecFilled`:
   - Transitions `PendingUpgrade` to `.blocked` preserving stored cone `[2]` and exact dead
     support `[2]` (`isBlocked = true`, `deadSupports = [2]`, `isDischarged = false`);
   - Leaves `WithdrawStep` (`recordedCone = [1]`, disjoint from `[2]`) `.discharged` verbatim;
   - Preserves `TelescopeDischargedValid vaultSpecEnvEdited vaultSpecAfterEdit` via
     `reopenAffectedObligations_incremental_sound` WITHOUT re-running `evalLi` on `WithdrawStep`! -/
theorem vaultSpec_edit_slotInv_incremental_preservation :
    TelescopeDischargedValid VaultSpec.specEnv vaultSpecFilled ∧
    TelescopeDischargedValid vaultSpecEnvEdited vaultSpecAfterEdit ∧
    VaultSpec.WithdrawStep ∈ vaultSpecAfterEdit ∧
    (reopenOutline [2] (fillTypedHole VaultSpec.specEnv 32 "upgrade_hole" VaultSpec.PendingUpgrade)).status.isBlocked = true ∧
    (reopenOutline [2] (fillTypedHole VaultSpec.specEnv 32 "upgrade_hole" VaultSpec.PendingUpgrade)).status.deadSupports = [2] ∧
    (reopenOutline [2] (fillTypedHole VaultSpec.specEnv 32 "upgrade_hole" VaultSpec.PendingUpgrade)).status.isDischarged = false := by
  have hValidFilled : TelescopeDischargedValid VaultSpec.specEnv vaultSpecFilled := by
    intro o hMem budget frame cone hStat
    unfold vaultSpecFilled fillTypedHoleInTelescope VaultSpec.outlines at hMem
    simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl
    · exact dischargeOutline_valid VaultSpec.specEnv 32 VaultSpec.WithdrawStep.raw
        _ (.head _) budget frame cone hStat
    · exact dischargeOutline_valid VaultSpec.specEnv 32 VaultSpec.PendingUpgrade
        _ (.head _) budget frame cone hStat
  obtain ⟨hValidEdited, hPreserved⟩ :=
    reopenAffectedObligations_incremental_sound
      VaultSpec.specEnv vaultSpecEnvEdited [2] vaultSpecFilled
      hValidFilled vaultSpecEnv_agree_outside_2
  have hWInFilled : VaultSpec.WithdrawStep ∈ vaultSpecFilled := by
    unfold vaultSpecFilled fillTypedHoleInTelescope VaultSpec.outlines
    simp only [List.map, List.mem_cons]
    left
    rfl
  have hWStat : ∃ f, VaultSpec.WithdrawStep.status = .discharged 32 f [1] := ⟨_, rfl⟩
  obtain ⟨fW, hWDisch⟩ := hWStat
  have hWKept : VaultSpec.WithdrawStep ∈ vaultSpecAfterEdit :=
    hPreserved VaultSpec.WithdrawStep hWInFilled 32 fW [1] hWDisch rfl
  have hPStat : ∃ f, (fillTypedHole VaultSpec.specEnv 32 "upgrade_hole" VaultSpec.PendingUpgrade).status =
      .discharged 32 f [2] := ⟨_, rfl⟩
  obtain ⟨fP, hPDisch⟩ := hPStat
  obtain ⟨hPBlk, _, hPNotDisch⟩ :=
    edited_dependency_always_reopened [2]
      (fillTypedHole VaultSpec.specEnv 32 "upgrade_hole" VaultSpec.PendingUpgrade)
      32 fP [2] 2 hPDisch (.head _) (.head _)
  exact ⟨hValidFilled, hValidEdited, hWKept, hPBlk, rfl, hPNotDisch⟩

/-! ## 3. Stratified 3-Level Transitive Telescope & `SpecMixinLayer` Framing (`DisplayedSelf` + `Obend.Slot`) -/

#aurora_module KernelTelescope {
  spec PteDisjointInv [id := 1] := owns_anchor [0, 0] 0x1111;
  spec CapNodeInv     [id := 2, deps := [1]] := holds_sensory [0, 1] 0x2222;
  spec SyscallSpec    [id := 3, deps := [2]] := owns_soon [0, 2] 4 1;
  spec TelemetrySpec  [id := 4] := holds_sensory [1, 0] 0x4444;
  refine SyscallStep [id := 30]
    owns (owns_anchor [0, 0] 0x1111 * holds_sensory [0, 1] 0x2222)
    requires (owns_soon [0, 2] 4 1)
    ensures emp
    refines [3]
    by auto_li;
  refine TelemetryStep [id := 40]
    owns (holds_sensory [1, 0] 0x4444)
    requires emp
    ensures emp
    refines [4]
    by auto_li
}

/-- Mixin layer overriding ONLY `TelemetrySpec` (`id := 4`, disjoint from `SyscallStep`'s `[3, 2, 1]`). -/
def telemetryMixin : SpecMixinLayer :=
  { overrides :=
      [{ id := 4, name := "TelemetrySpec",
         contract := .holdsSensory [⟨1, by decide⟩, ⟨0, by decide⟩] 0x8888,
         bodyDigest := computeSpecBodyDigest 4 (.holdsSensory [⟨1, by decide⟩, ⟨0, by decide⟩] 0x8888) [],
         parentDeps := [] }] }

/-- Mixin layer overriding root ancestor `PteDisjointInv` (`id := 1`, transitive ancestor of `SyscallStep`). -/
def pteRootMixin : SpecMixinLayer :=
  { overrides :=
      [{ id := 1, name := "PteDisjointInv",
         contract := .ownsAnchor [⟨0, by decide⟩, ⟨0, by decide⟩] 0xDEAD,
         bodyDigest := computeSpecBodyDigest 1 (.ownsAnchor [⟨0, by decide⟩, ⟨0, by decide⟩] 0xDEAD) [],
         parentDeps := [] }] }

/-- Fallback candidate outline for `SyscallStep` matching the updated `0xDEAD` root in `pteRootMixin`. -/
def syscallFallbackCand : RefineOutline :=
  { nodeId        := 30
    name          := "SyscallStepFallback"
    owns          := .sep (.ownsAnchor [⟨0, by decide⟩, ⟨0, by decide⟩] 0xDEAD)
                          (.holdsSensory [⟨0, by decide⟩, ⟨1, by decide⟩] 0x2222)
    requires      := .ownsSoonSlot [⟨0, by decide⟩, ⟨2, by decide⟩] 4 1
    ensures       := .emp
    targetSpecIds := [3]
    status        := .openHole "fallback" .emp }

/-- **Transitive Cone + Dependent Mixin Framing + Candidate Fallback Witness (`kernelTelescope_transitive_mixin_framing`):**
1. `KernelTelescope.specDefs` satisfies `NoDupSpecIds` and `WfSpecTele`;
2. Even though `SyscallStep` only declares `refines [3]`, its recorded `ReadTree` cone is the full
   3-hop transitive cone `[3, 2, 1]`;
3. Applying `telemetryMixin` (`allModifiedIds = [4]`) preserves `SyscallStep` verbatim and 100%
   semantically valid via `mixin_override_preserves_disjoint_cones` without re-running `evalLi`;
4. Applying `pteRootMixin` (`allModifiedIds = [1]`) **transitively blocks** `SyscallStep`
   (`isBlocked = true`, `deadSupports = [1]`, `recordedCone = [3, 2, 1]` preserved), while
   preserving `TelemetryStep` (`recordedCone = [4]`) verbatim and semantically valid;
5. `resolveOutlineCandidates` cleanly falls back from blocked `SyscallStep` to `syscallFallbackCand`
   and proves `OutlineEntailsIn` against `applySpecMixinLayer KernelTelescope.specEnv pteRootMixin`! -/
theorem kernelTelescope_transitive_mixin_framing :
    NoDupSpecIds KernelTelescope.specDefs ∧
    WfSpecTele [] KernelTelescope.specDefs ∧
    KernelTelescope.SyscallStep.status.recordedCone = [3, 2, 1] ∧
    KernelTelescope.SyscallStep ∈ reopenAffectedObligations telemetryMixin.allModifiedIds KernelTelescope.outlines ∧
    TelescopeDischargedValid (applySpecMixinLayer KernelTelescope.specEnv telemetryMixin)
      (reopenAffectedObligations telemetryMixin.allModifiedIds KernelTelescope.outlines) ∧
    (reopenOutline pteRootMixin.allModifiedIds KernelTelescope.SyscallStep).status.isBlocked = true ∧
    (reopenOutline pteRootMixin.allModifiedIds KernelTelescope.SyscallStep).status.deadSupports = [1] ∧
    (reopenOutline pteRootMixin.allModifiedIds KernelTelescope.SyscallStep).status.recordedCone = [3, 2, 1] ∧
    KernelTelescope.TelemetryStep ∈ reopenAffectedObligations pteRootMixin.allModifiedIds KernelTelescope.outlines ∧
    TelescopeDischargedValid (applySpecMixinLayer KernelTelescope.specEnv pteRootMixin)
      (reopenAffectedObligations pteRootMixin.allModifiedIds KernelTelescope.outlines) ∧
    (∃ chosen, resolveOutlineCandidates
        (applySpecMixinLayer KernelTelescope.specEnv pteRootMixin) 32
        [KernelTelescope.SyscallStep, syscallFallbackCand] = some chosen ∧
      OutlineEntailsIn (applySpecMixinLayer KernelTelescope.specEnv pteRootMixin) chosen) := by
  have hValidBase : TelescopeDischargedValid KernelTelescope.specEnv KernelTelescope.outlines := by
    intro o hMem budget frame cone hStat
    unfold KernelTelescope.outlines at hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl
    · exact dischargeOutline_valid KernelTelescope.specEnv 32 KernelTelescope.SyscallStep.raw
        _ (.head _) budget frame cone hStat
    · exact dischargeOutline_valid KernelTelescope.specEnv 32 KernelTelescope.TelemetryStep.raw
        _ (.head _) budget frame cone hStat
  obtain ⟨hTelValid, hTelPreserved⟩ :=
    mixin_override_preserves_disjoint_cones KernelTelescope.specEnv telemetryMixin
      KernelTelescope.outlines hValidBase
  obtain ⟨hPteValid, hPtePreserved⟩ :=
    mixin_override_preserves_disjoint_cones KernelTelescope.specEnv pteRootMixin
      KernelTelescope.outlines hValidBase
  have hSysStat : ∃ f, KernelTelescope.SyscallStep.status = .discharged 32 f [3, 2, 1] := ⟨_, rfl⟩
  obtain ⟨fSys, hSysDisch⟩ := hSysStat
  have hTelStat : ∃ f, KernelTelescope.TelemetryStep.status = .discharged 32 f [4] := ⟨_, rfl⟩
  obtain ⟨fTel, hTelDisch⟩ := hTelStat
  have hSysKept : KernelTelescope.SyscallStep ∈
      reopenAffectedObligations telemetryMixin.allModifiedIds KernelTelescope.outlines :=
    hTelPreserved KernelTelescope.SyscallStep (.head _) 32 fSys [3, 2, 1] hSysDisch rfl
  have hTelKept : KernelTelescope.TelemetryStep ∈
      reopenAffectedObligations pteRootMixin.allModifiedIds KernelTelescope.outlines :=
    hPtePreserved KernelTelescope.TelemetryStep (.tail _ (.head _)) 32 fTel [4] hTelDisch rfl
  obtain ⟨hSysBlk, _, _⟩ :=
    edited_dependency_always_reopened pteRootMixin.allModifiedIds KernelTelescope.SyscallStep
      32 fSys [3, 2, 1] 1 hSysDisch (.tail _ (.tail _ (.head _))) (.head _)
  have hFallback : resolveOutlineCandidates
      (applySpecMixinLayer KernelTelescope.specEnv pteRootMixin) 32
      [KernelTelescope.SyscallStep, syscallFallbackCand] =
      some (dischargeOutline (applySpecMixinLayer KernelTelescope.specEnv pteRootMixin) 32 syscallFallbackCand) :=
    rfl
  have hFallbackSound :=
    (resolveOutlineCandidates_sound
      (applySpecMixinLayer KernelTelescope.specEnv pteRootMixin) 32
      [KernelTelescope.SyscallStep, syscallFallbackCand] _ hFallback).2
  exact ⟨rfl, rfl, rfl, hSysKept, hTelValid, hSysBlk, rfl, rfl, hTelKept, hPteValid,
    ⟨_, hFallback, hFallbackSound⟩⟩

end Aurora.Surface.Examples

end
