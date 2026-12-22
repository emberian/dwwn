module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aul4.Kernel.Authority
public import Aul4.Kernel.TrapAsm

/-!
# From the trap stub to the monitor

The assembled entry stub records four words, `kernelStep` forwards them as a
call to the endpoint the guest's own fault handler resolves to, and the monitor
finds them in its registers. The guest names no monitor and carries no
capability of the monitor's.
-/

public section
namespace Aul4

theorem KernelState.updTcb_self (s : KernelState) (t : ThreadId) (f : Tcb → Tcb) {c : Tcb}
    (h : s.tcbs t = some c) : (s.updTcb t f).tcbs t = some (f c) := by
  rw [tcbs_updTcb, ite_eq_left rfl, h]
  rfl

theorem KernelState.updTcb_some (s : KernelState) (t : ThreadId) (f : Tcb → Tcb) (r : ThreadId)
    (h : ∃ c, s.tcbs r = some c) : ∃ c, (s.updTcb t f).tcbs r = some c := by
  obtain ⟨c, hc⟩ := h
  rw [tcbs_updTcb, hc]
  split <;> exact ⟨_, rfl⟩

/-- **A delivered guest exit.** If the step for a trap of thread `t` reports a
delivery to `r` with badge `b`, then `t`'s fault-handler pointer resolved to a
send capability for an endpoint whose first waiting receiver was `r`, `b` is the
badge recorded for that capability, `r` is runnable with exactly the four trap
words, the hart has left the guest for the monitor's address space, and neither
lazily switched register bank moved. -/
theorem vmExit_delivers {s next : KernelState} {t r : ThreadId} {trap : VmTrap} {b : BitVec 64}
    {msg : List UInt64} (step : kernelStep s (.vmExit t trap) = (next, .delivered r b msg)) :
    (∃ tcb cap rest, s.tcbs t = some tcb ∧
      s.lookupObj t tcb.faultHandler .endpoint rightSend = some cap ∧
      s.eps cap.obj = some (.recvQueue (r :: rest)) ∧ b = s.badges cap.epoch.slotIdx) ∧
    msg = trap.words ∧
    (∃ c, next.tcbs r = some c ∧ c.regs = trap.words ∧ c.badge = b ∧ c.wait = .ready) ∧
    next.context.inVS = false ∧ next.context.hgatp = 0 ∧
    next.context.satp = s.context.vmmSatp ∧
    next.context.vs = s.context.vs ∧ next.context.fp = s.context.fp := by
  rw [kernelStep] at step
  split at step
  · cases step
  · rename_i tcb ht
    split at step
    · unfold sysCall at step
      split at step
      · cases step
      · rename_i cap hcap
        split at step
        · cases step
        · rename_i q hq
          split at step
          · cases step
          · split at step
            · split at step
              · cases step
              · rename_i out run
                split at step
                · cases step
                · split at step
                  · rename_i free
                    obtain ⟨rest, queue, _, _, _, _, _, _, _, _, _, badge, words, _⟩ :=
                      ipcRendezvous_shape run
                    have queue' : q = .recvQueue (out.receiver :: rest) := queue
                    cases hr : s.tcbs out.receiver with
                    | none =>
                      rw [KernelState.curScOf, hr] at free
                      cases free
                    | some c =>
                      cases step
                      refine ⟨⟨tcb, cap, rest, ht, hcap, queue' ▸ hq, badge⟩, words, ?_,
                        rfl, rfl, rfl, rfl, rfl⟩
                      obtain ⟨c1, h1⟩ := KernelState.updTcb_some _ t _ out.receiver ⟨c, hr⟩
                      exact ⟨_, KernelState.updTcb_self _ _ _ h1, words, rfl, rfl⟩
                  · cases step
            · cases step
    · cases step

section TrapBoundary
open Aurora.Lift Aurora.Mounts.Rv64SailMount Aurora.Mounts.MountSemBridge

/-- Trap record for replay by HS. The transformed instruction comes from the
trap front end. The leaf stub captures htval and scause in memory and preserves
vsepc. -/
@[expose] def VmTrap.fromRecord (w : rv64SailSig.Val) (htinst : UInt64) : VmTrap :=
  { htval := w.mem.phys (trapStack + 24), htinst
    scause := w.mem.phys (trapStack + 16)
    vsepc := UInt64.ofBitVec (w.regs .vsepc) }

/-- The fetched stub hands the kernel step the same record as reading the entry
bank. This is a record correspondence, separate from the SRET result. -/
theorem assembled_exit_record (ret : Rv64Word) (r : TrapBank) (m : Rv64SailMem) (k : Nat)
    (htinst : UInt64) (ha : aligned4 ret = true) :
    ∃ w, runStepList rv64UnifiedTable rv64UnifiedFetch trapRows (trapStart ret r m k) =
        some (w, trapTrace) ∧
      VmTrap.fromRecord w htinst =
        { htval := UInt64.ofBitVec (r .htval), htinst
          scause := UInt64.ofBitVec (r .scause), vsepc := UInt64.ofBitVec (r .vsepc) } := by
  obtain ⟨w, run, _, _, frame, _, _, _, _, _, cause, value⟩ := traps_rv64_run ret r m k ha
  refine ⟨w, run, ?_⟩
  have reg := frame.1
  rw [reg .scause (by decide) (by decide)] at cause
  rw [reg .htval (by decide) (by decide)] at value
  unfold VmTrap.fromRecord
  rw [reg .vsepc (by decide) (by decide)]
  have hv := congrArg UInt64.ofBitVec value
  have hc := congrArg UInt64.ofBitVec cause
  change w.mem.phys (trapStack + 24) = UInt64.ofBitVec (r .htval) at hv
  change w.mem.phys (trapStack + 16) = UInt64.ofBitVec (r .scause) at hc
  rw [hv, hc]
  rfl

end TrapBoundary

end Aul4
end
