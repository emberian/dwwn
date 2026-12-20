module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.JauneEvmMount.Runtime.StepAndFrame

set_option autoImplicit false
set_option maxRecDepth 8192

public section

namespace Aurora.Mounts.JauneEvmMount

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Lift

private theorem op_snapshots (op : CancunOp) (w w' : CancunWorld) (pc gas : Nat)
    (spans : List (Nat × Nat)) (fee target : Nat)
    (h : cancunApplyOp op w pc gas = some (w', spans, fee, target)) :
    w'.initialStorage = w.initialStorage ∧ w'.initialTStorage = w.initialTStorage ∧
    w'.initialWarmSlots = w.initialWarmSlots := by
  cases op <;> simp only [cancunApplyOp] at h
  all_goals
    repeat' first
      | (injection h with he; cases he; exact ⟨rfl, rfl, rfl⟩)
      | split at h
      | contradiction

private theorem next_snapshots (s t : CancunState) (h : jauneCancunStep s = .next t) :
    t.initialStorage = s.initialStorage ∧ t.initialTStorage = s.initialTStorage ∧
    t.world.initialWarmSlots = s.world.initialWarmSlots := by
  unfold jauneCancunStep at h
  dsimp only at h
  split at h <;> first | contradiction | skip
  all_goals
    split at h <;> first | contradiction | skip
  all_goals
    rename_i he
    split at h <;> first | contradiction | (injection h with ht; subst t; exact op_snapshots _ _ _ _ _ _ _ _ he)

private theorem rollback_step (s t : CancunState) (exit : Nat)
    (hn : exit ≠ 0) (h : jauneCancunStep s = .halted t exit) :
    t.world.storage = s.initialStorage ∧ t.world.tstorage = s.initialTStorage ∧
    t.world.warmSlots = s.world.initialWarmSlots := by
  unfold jauneCancunStep at h
  dsimp only at h
  split at h <;> first | contradiction | skip
  all_goals
    split at h <;> first | contradiction | skip
  all_goals
    rename_i he
    split at h <;> first | contradiction | skip
  all_goals
    injection h with ht hc
    subst exit
    first
    | contradiction
    | (simp only [cancunApplyOp] at he
       split at he <;> first | contradiction | (injection he with hw; cases hw; subst t; exact ⟨rfl, rfl, rfl⟩))

private theorem rollback_run (n : Nat) (s t : CancunState) (exit : Nat) (hn : exit ≠ 0)
    (h : runCancunFuel n s = .halted t exit) :
    t.world.storage = s.initialStorage ∧ t.world.tstorage = s.initialTStorage ∧
    t.world.warmSlots = s.world.initialWarmSlots := by
  induction n generalizing s with
  | zero => cases h
  | succ n ih =>
    rw [runCancunFuel] at h
    cases he : jauneCancunStep s with
    | next u =>
      rw [he] at h
      obtain ⟨ha,hb,hc⟩ := ih u h
      obtain ⟨hd,hf,hg⟩ := next_snapshots s u he
      exact ⟨ha.trans hd, hb.trans hf, hc.trans hg⟩
    | envCall _ _ => rw [he] at h; cases h
    | halted u code =>
      rw [he] at h
      cases h
      exact rollback_step _ _ _ hn he
    | fault reason =>
      rw [he] at h
      cases h
      exact ⟨rfl, rfl, rfl⟩

/-- Every failed frame restores both stores and the access set, regardless
of how many successful instructions preceded the exceptional exit or REVERT. -/
theorem evm_failed_frame_restores_storage (code data : List UInt8) (gas fuel : Nat)
    (st ts : EvmWord → EvmWord) (u : CancunState) (exit : Nat)
    (hn : exit ≠ 0) (h : runCancunFuel fuel (startFrame code data gas st ts) = .halted u exit) :
    u.world.storage = st ∧ u.world.tstorage = ts ∧ u.world.warmSlots = (fun _ => false) :=
  rollback_run _ _ _ _ hn h


@[expose] def blankFrame (code : List UInt8) (gas : Nat) : CancunState :=
  startFrame code [] gas (fun _ => 0#256) (fun _ => 0#256)

theorem evm_sstore_then_revert_rolls_back_storage :
    let s := blankFrame [0x60, 0x01, 0x5f, 0x55, 0x5f, 0x5f, 0xfd] 30000
    (match runCancunFuel 3 s with
     | .next w => w.world.storage 0#256 = 1#256
     | _ => False) ∧
    (match runCancunFuel 6 s with
     | .halted w 1 => w.world.reverted = true ∧ w.world.storage 0#256 = 0#256 ∧
         w.world.storage = s.initialStorage ∧ w.gasRem = 7891
     | _ => False) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem evm_transient_revert_returns_buffer :
    let s := startFrame [0x5f, 0x5f, 0x5d, 0x60, 0x2a, 0x5f, 0x53, 0x60, 1, 0x5f, 0xfd]
      [] 1000 (fun _ => 9#256) (fun _ => 7#256)
    match runCancunFuel 9 s with
    | .halted w 1 => w.world.tstorage = s.initialTStorage ∧
        w.world.returnData = [0x2a] ∧ w.gasRem = 880
    | _ => False := by
  exact ⟨rfl, rfl, rfl⟩

theorem evm_fault_restores_frame (s : CancunState) (n reason : Nat)
    (h : jauneCancunStep s = .fault reason) :
    ∃ u, runCancunFuel (n + 1) s = .halted u (reason + 2) ∧
      u.world.storage = s.initialStorage ∧ u.world.tstorage = s.initialTStorage ∧
      u.world.returnData = [] ∧ u.gasRem = 0 := by
  rw [runCancunFuel, h]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

theorem evm_oog_after_writes :
    let s := blankFrame [0x60, 1, 0x5f, 0x55, 0x60, 2, 0x5f, 0x5d, 0x5f] 22210
    match runCancunFuel 7 s with
    | .halted w code => code = faultOutOfMeter + 2 ∧ w.gasRem = 0 ∧
        w.world.storage = s.initialStorage ∧ w.world.tstorage = s.initialTStorage
    | _ => False := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end Aurora.Mounts.JauneEvmMount

end
