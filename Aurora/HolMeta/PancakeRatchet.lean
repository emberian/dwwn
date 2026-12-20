module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.HolMeta.PancakeToSpine
public import Aurora.OS.Kernel.Ratchet

/-! # Removing a redundant packet guard at the upgrade boundary

An inlined framer repeats the caller's nonempty-buffer test. Only a
register read is eliminated. A load could trap, consume meter or append an
observation, so the same transformation would be invalid for general guards.
-/

public section
namespace Aurora.HolMeta.Pancake
open Aurora.Core Aurora.Core.Syntax Aurora.OS

abbrev ProcedureBundle := UpgradeBundle stdAlgSig [] [] 0 0 FlowTy .pub

@[expose] def procedureBundle (fuel : Nat) (p : Prog) : ProcedureBundle :=
  let t := compilePancakeToCoreTerm fuel p
  ⟨termStructuralDigest t, t⟩

theorem procedureBundle_exec (fuel : Nat) (p : Prog) (s : MachineState) :
    bundleExec (procedureBundle fuel p) .nil .nil s = evalPancake fuel p s :=
  compilePancakeToCoreTerm_sound fuel p s

private theorem guard_run (fuel i : Nat) (yes no : Prog) (s : MachineState) :
    evalPancake fuel (.If (.Var i) yes no) s =
      if (0 : Word).ult (s.regs i) then evalPancake fuel yes s else evalPancake fuel no s := by
  simp only [evalPancake, evalExp, done, next]
  split <;> cases evalPancake fuel yes s <;> cases evalPancake fuel no s <;>
    simp only [Aurora.Prelude.StepObs.append,
      Aurora.Prelude.StepObs.empty, List.nil_append, Nat.zero_add, Bool.false_or]

/-- The pass respects arbitrary nested procedures, including failures and
the full trace of the chosen branch. -/
theorem repeatedGuard_elim (fuel i : Nat) (yes no : Prog) (s : MachineState) :
    bundleExec (procedureBundle fuel (.If (.Var i) (.If (.Var i) yes no) no)) .nil .nil s =
    bundleExec (procedureBundle fuel (.If (.Var i) yes no)) .nil .nil s := by
  simp only [procedureBundle_exec, guard_run]
  split <;> rfl

@[expose] def guardedFramer : ProcedureBundle :=
  procedureBundle 0 (.If (.Var 1) packetFramer (.Return (.Const 0)))

@[expose] def singleGuardFramer : ProcedureBundle := procedureBundle 0 packetFramer

theorem packetGuard_elim (s : MachineState) :
    bundleExec guardedFramer .nil .nil s = bundleExec singleGuardFramer .nil .nil s := by
  unfold guardedFramer singleGuardFramer packetFramer
  apply repeatedGuard_elim

/-- A nonzero result must be exactly the first frame's length, including
its header, and fit in the available bytes. A short packet requests a retry. -/
@[expose] def packetFloor (v : FlowTy.denote) (view : ObsState) : Prop :=
  let n := ByteWidth.b1.maskWord64 (view.mem 0 (view.regs 0)) + 1
  v = .inr (if (0 : Word).ult (view.regs 1) then
    if (view.regs 1).ult n then (0 : Word) else n
    else (0 : Word))

theorem packetFloor_preserved (s : MachineState) (v : Flow) (out : MachineState) (o : StepObs)
    (h : bundleExec guardedFramer .nil .nil s = (.ok v out, o)) :
    packetFloor v (obsProj out) := by
  rw [packetGuard_elim] at h
  change evalSem .nil .nil s (compilePancakeToCoreTerm 0 packetFramer) = _ at h
  cases hg : (0 : Word).ult (s.regs 1) with
  | false =>
    rw [compilePancakeToCoreTerm_sound, packetFramer, guard_run, hg, ite_eq_right Bool.false_ne_true] at h
    change ((.ok (.inr (0 : Word)) s, StepObs.empty) : Result Flow) = _ at h
    cases h
    simp only [packetFloor, obsProj, hg, Bool.false_eq_true, ↓reduceIte]
    rfl
  | true =>
    cases hm : s.meter == 0 with
    | true =>
      simp only [compilePancakeToCoreTerm_sound, packetFramer, evalPancake, evalExp, next,
        done, readCell, hg, hm, ↓reduceIte] at h
      cases h
    | false =>
      rw [packetFramer_spec 0 s hg hm] at h
      cases h
      simp only [packetFloor, obsProj, writeLocal, frameLength,
        show (1 == (2 : Nat)) = false from rfl, show (0 == (2 : Nat)) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, hg]
      rfl

@[expose] def packetGuardCert : ParetoRatchetCert packetFloor guardedFramer singleGuardFramer where
  requiredDrop := 6
  drop_pos := by decide
  cost_strict := by decide
  wcet_noninc := by decide
  mem_noninc := by decide
  forward_sim := by
    intro φ δ s v t o h
    cases φ; cases δ
    exact ⟨t, o, (packetGuard_elim s).trans h, rfl⟩
  backward_live := by
    intro φ δ s v t o h
    cases φ; cases δ
    exact ⟨t, o, (packetGuard_elim s).symm.trans h, rfl⟩
  floor_sound := by
    intro φ δ s v t o h
    cases φ; cases δ
    exact packetFloor_preserved s v t o h

/-- An empty input can always exit without a read, even at zero meter. -/
@[expose] def packetExit : FloorLiveCert packetFloor guardedFramer where
  exitPhi := .nil
  exitDelta := .nil
  exitState := {buffer 0 with meter := 0}
  exitValue := .inr (0 : Word)
  exitObs := obsProj {buffer 0 with meter := 0}
  floor_preserved := packetGuardCert.floor_sound
  exit_callable := by
    exact ⟨_, _, (packetGuard_elim _).trans (packetFramer_empty 0 {buffer 0 with meter := 0} rfl), rfl⟩

theorem packetGuard_install :
    checkRatchetBundleCost guardedFramer .kernelOnly (termNodeCount singleGuardFramer.term)
      ⟨bundleMeasure canonicalCostWeights guardedFramer, 6, termNodeCount singleGuardFramer.term,
        singleGuardFramer.codeDigest⟩ ⟨singleGuardFramer, some packetGuardCert⟩ = .ok ∧
    (∃ t o, bundleExec singleGuardFramer .nil .nil packetExit.exitState =
      (.ok packetExit.exitValue t, o) ∧ obsProj t = packetExit.exitObs) := by
  refine ⟨?_, (transportFloorLiveCert packetGuardCert packetExit).exit_callable⟩
  have hd : singleGuardFramer.codeDigest = termStructuralDigest singleGuardFramer.term := rfl
  have drop : bundleMeasure canonicalCostWeights singleGuardFramer + 6 ≤
      bundleMeasure canonicalCostWeights guardedFramer := packetGuardCert.cost_strict
  have n : packetGuardCert.requiredDrop = 6 := rfl
  simp only [checkRatchetBundleCost, Nat.lt_irrefl, ↓reduceIte, ne_eq, not_true_eq_false,
    hd, digest256Eq_eq_true_iff, n, drop, decide_true, Bool.and_self]

end Aurora.HolMeta.Pancake
end
