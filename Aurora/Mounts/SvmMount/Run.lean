module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.SvmMount.Core

/-! Snapshot the 16-entry register function periodically. On long instruction
streams, closures left by setRegFn would otherwise make reads of unmodified
registers, in particular r10, linear in all preceding register writes. -/

set_option autoImplicit false
public section

namespace Aurora.Mounts.SvmMount
open Aurora.Lift

@[expose] def snapshotRegs (s : SvmV3State) : SvmV3State :=
  let bank := Array.ofFn s.regs
  { s with regs := fun r => bank.getD r.val 0 }

theorem snapshotRegs_eq (s : SvmV3State) : snapshotRegs s = s := by
  have h : (fun r : SvmReg => (Array.ofFn s.regs).getD r.val 0) = s.regs := by
    funext r
    have fit : r.val < (Array.ofFn s.regs).size := by rw [Array.size_ofFn]; exact r.isLt
    rw [Array.getD, dite_eq_left fit]
    exact Array.getElem_ofFn _
  unfold snapshotRegs
  dsimp only
  rw [h]

@[expose] def periodically (left : Nat) (s : SvmV3State) : SvmV3State :=
  if left % 32 == 0 then snapshotRegs s else s

theorem periodically_eq (left : Nat) (s : SvmV3State) : periodically left s = s := by
  simp only [periodically, snapshotRegs_eq, ite_self]

/-- Exact count of non-terminal machine steps. An exit is not a step to a
subsequent instruction. -/
@[expose] def runSvmSteps : Nat → SvmV3State → Option SvmV3State
  | 0, s => some s
  | n+1, s =>
    match svmV3Machine.step s with
    | .next t => runSvmSteps n (periodically n t)
    | _ => none

theorem runSvmSteps_eq (n : Nat) (s : SvmV3State) :
    runSvmSteps n s = runMachineSteps svmV3Machine n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [runSvmSteps, runMachineSteps]
    cases svmV3Machine.step s <;> simp only [periodically_eq, ih]

/-- Return the first halted state, including account memory, when its status
agrees with r0. A fault, external call or timeout cannot produce a verdict. -/
@[expose] def runSvmUntilHalt : Nat → SvmV3State → Option SvmV3State
  | 0, _ => none
  | n+1, s =>
    match svmV3Machine.step s with
    | .next t => runSvmUntilHalt n (periodically n t)
    | .halted t status => if status == (t.regs 0).toNat then some t else none
    | _ => none

theorem runSvmUntilHalt_iff (n : Nat) (s final : SvmV3State) :
    runSvmUntilHalt n s = some final ↔
      ∃ k < n, ∃ t, runMachineSteps svmV3Machine k s = some t ∧
        svmV3Machine.step t = .halted final (final.regs 0).toNat := by
  induction n generalizing s with
  | zero => simp [runSvmUntilHalt]
  | succ n ih =>
    rw [runSvmUntilHalt]
    constructor
    · cases h : svmV3Machine.step s with
      | next t =>
        intro he
        simp only [periodically_eq] at he
        obtain ⟨k, hk, u, hu, hv⟩ := (ih t).mp he
        refine ⟨k+1, Nat.succ_lt_succ hk, u, ?_, hv⟩
        rw [runMachineSteps, h]
        exact hu
      | halted t status =>
        change (if status == (t.regs 0).toNat then some t else none) = some final → _
        split
        · rename_i he
          intro hs
          cases hs
          rw [beq_iff_eq.mp he] at h
          exact ⟨0, Nat.zero_lt_succ _, s, rfl, h⟩
        · intro hs; contradiction
      | _ => intro hs; contradiction
    · rintro ⟨k, hk, t, ht, hf⟩
      cases k with
      | zero =>
        cases ht
        rw [hf]
        simp
      | succ k =>
        rw [runMachineSteps] at ht
        cases h : svmV3Machine.step s <;> rw [h] at ht <;> first | contradiction | skip
        change runSvmUntilHalt n _ = some final
        rw [periodically_eq, ih]
        exact ⟨k, Nat.lt_of_succ_lt_succ hk, t, ht, hf⟩

end Aurora.Mounts.SvmMount
end
