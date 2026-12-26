module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.JauneEvmMount.Runtime.FrameRollback

/-! Signed, uncapped frame refund accounting alongside the mounted single-frame
semantics. The transaction-level cap is applied outside the frame. -/

set_option autoImplicit false
set_option maxRecDepth 8192
@[expose] public section
namespace Aurora.Mounts.JauneEvmMount.SkewBlockCfg

open Aurora.Lift

structure Metered where
  state : CancunState
  refund : Int
  entryRefund : Int

/-- Cancun specialization of Jaune's sstoreNewRefundCounter. The original value
is the transaction snapshot, even for a write in a nested frame. -/
def storeRefund (orig cur val : EvmWord) (rc : Int) : Int :=
  if cur = val then rc else
  let r := if orig ≠ 0 ∧ cur ≠ 0 ∧ val = 0 then rc + 4800 else rc
  let r := if orig ≠ 0 ∧ cur = 0 then r - 4800 else r
  if orig = val then
    if orig = 0 then r + Int.ofNat (gasSstoreSet - gasWarmStorageRead)
    else r + Int.ofNat (gasSstoreBerlinReset - gasWarmStorageRead)
  else r

def nextRefund (op : CancunOp) (w : CancunWorld) (rc : Int) : Int :=
  match op, w.stack with
  | .sstore, key :: val :: _ => storeRefund (w.origStorage key) (w.storage key) val rc
  | _, _ => rc

def Metered.advance (s : Metered) (t : CancunState) : Metered :=
  ⟨t, nextRefund (decodeCancunAt s.state.world.code s.state.pc) s.state.world s.refund,
    s.entryRefund⟩

abbrev Result := IsaStepOutcome CancunState Unit × Int

/-- Only successful instructions earn refunds. A handover is not a new frame. -/
def exec : Nat → Metered → Result
  | 0, s => (.next s.state, s.refund)
  | n + 1, s =>
    match jauneCancunStep s.state with
    | .next t => exec n (s.advance t)
    | .fault k => (settleFault s.state k, s.entryRefund)
    | .halted t k => (.halted t k, if k = 0 then s.refund else s.entryRefund)
    | .envCall req t => (.envCall req t, s.refund)

/-- The refund is a fold over the successful instructions, so the metered run
shares the flat frame runner. -/
def execFast (n : Nat) (s : Metered) : Result :=
  match runCancunNoting nextRefund n s.refund s.state with
  | (.halted t k, r) => (.halted t k, if k = 0 then r else s.entryRefund)
  | out => out

@[csimp] theorem exec_csimp : @exec = @execFast := by
  funext n s
  unfold execFast
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [exec, runCancunNoting]
    cases jauneCancunStep s.state with
    | next t => exact ih (s.advance t)
    | _ => rfl

theorem exec_project (n : Nat) (s : Metered) :
    (exec n s).1 = runCancunFuel n s.state := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [exec, runCancunFuel]
    cases jauneCancunStep s.state with
    | next t => exact ih (s.advance t)
    | _ => rfl

theorem exec_add (a b : Nat) (s t : Metered)
    (h : exec a s = (.next t.state, t.refund)) (he : t.entryRefund = s.entryRefund) :
    exec (a + b) s = exec b t := by
  induction a generalizing s with
  | zero =>
    cases s
    cases t
    simp only [exec, Prod.mk.injEq, IsaStepOutcome.next.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    dsimp only at he
    subst_vars
    rw [Nat.zero_add]
  | succ a ih =>
    rw [Nat.succ_add, exec]
    rw [exec] at h
    cases e : jauneCancunStep s.state <;> rw [e] at h
    case next t' => exact ih (s.advance t') h he
    all_goals cases h

theorem exec_failed (n : Nat) (s : Metered) (t : CancunState) (k : Nat)
    (hk : k ≠ 0) (h : (exec n s).1 = .halted t k) :
    (exec n s).2 = s.entryRefund := by
  induction n generalizing s with
  | zero => cases h
  | succ n ih =>
    rw [exec] at h ⊢
    cases e : jauneCancunStep s.state <;> rw [e] at h
    case next u => exact ih (s.advance u) h
    case halted u code =>
      change IsaStepOutcome.halted u code = (IsaStepOutcome.halted t k : IsaStepOutcome CancunState Unit) at h
      cases h
      exact ite_eq_right hk
    case envCall => cases h

end Aurora.Mounts.JauneEvmMount.SkewBlockCfg
end
