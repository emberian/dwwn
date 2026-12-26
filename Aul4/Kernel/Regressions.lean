module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aul4.Kernel.Boot
public import Aul4.Kernel.Schedule
public import Aul4.Kernel.VmExit
-- The closed runs below reduce through equality of interface keys.
import all Aurora.Prelude.Basic

/-! Closed runs of `kernelStep` from the boot configuration. -/

public section
namespace Aul4

/-- The result as a comparable value: the subject and badge of a delivery, the
object made, or the refusal. -/
@[expose] def SysResult.brief : SysResult → Option SysError × List Nat
  | .error e => (some e, [])
  | .delivered t b msg => (none, t :: b.toNat :: msg.map UInt64.toNat)
  | .received b msg => (none, b.toNat :: msg.map UInt64.toNat)
  | .replied t msg => (none, t :: msg.map UInt64.toNat)
  | .retyped obj => (none, [obj])
  | .translated (some (pa, _)) => (none, [pa])
  | .done | .blocked | .platform _ | .translated none => (none, [])

@[expose] def briefs (s : KernelState) (events : List KernelEvent) :
    List (Option SysError × List Nat) :=
  (kernelRun s events).2.map SysResult.brief

/-- A signal takes the bound server off the endpoint, so the next call finds no
receiver. After the server waits again the call reaches it with the badge of
the client's capability, and the reply can be given once. -/
theorem bound_signal_call_reply_regression :
    briefs bootKernel [.syscall 1 (.signal [1]), .syscall 1 (.call [0] [7]),
      .syscall 2 (.recv [0]), .syscall 1 (.call [0] [7, 8]), .syscall 1 (.send [0] []),
      .syscall 2 (.reply [9]), .syscall 2 (.reply [9])] =
      [(none, [2, 4]), (some .noRendezvous, []), (none, []), (none, [2, 42, 7, 8]),
       (some .notRunnable, []), (none, [1, 9]), (some .noSchedCtx, [])] := by decide +kernel

/-- An invalid receive after a valid reply must leave the caller blocked.
Retrying with a different word delivers only that word, exactly once. -/
theorem replyRecv_retry_regression :
    briefs bootKernel [.syscall 1 (.call [0] []), .syscall 2 (.replyRecv [1] [7]),
      .syscall 1 (.send [0] []), .syscall 2 (.reply [9]), .syscall 2 (.reply [10])] =
      [(none, [2, 42]), (some .invalidCap, []), (some .notRunnable, []), (none, [1, 9]),
       (some .noSchedCtx, [])] := by decide +kernel

/-- A thread with an empty capability space gets nowhere by guessing. -/
theorem no_capability_refused_regression :
    briefs bootKernel [.syscall 3 (.send [0] [7]), .syscall 3 (.send [] [7]),
      .syscall 3 (.call [0] [1]), .syscall 3 (.signal [1]), .syscall 3 (.revoke 0)] =
      List.replicate 5 (some .invalidCap, []) := by decide +kernel

/-- A minted child dies with its parent's revocation, while the revoked slot
goes on. Minting again from that slot does not bring the child back. -/
theorem revoked_child_stays_dead_regression :
    briefs bootKernel [.syscall 1 (.retype [2] .endpoint 0 10), .syscall 1 (.mint [10] 11 5 5),
      .syscall 1 (.revoke 10), .syscall 1 (.send [11] []), .syscall 1 (.mint [10] 12 6 5),
      .syscall 1 (.send [11] []), .syscall 1 (.send [12] [])] =
      [(none, [100]), (none, []), (none, []), (some .invalidCap, []), (none, []),
       (some .invalidCap, []), (none, [])] := by decide +kernel

/-- Two harts, one device stream, and thread 1 running as a guest whose fault
handler is its capability to the server's endpoint. -/
@[expose] def bootGuest : KernelState :=
  { bootKernel.updTcb 1 (fun c => { c with faultHandler := [0] }) with
    features := ⟨true, true, true, true, true⟩
    platform :=
      { smp := { numHarts := 2, hart := fun i => { current := some (i.val * 4 + 1) } }
        iommu := { numPorts := 1, port := fun _ => { policy := some (0x10000, 7) }
                   owner := fun i => if i = 0x30 then some 7 else none } }
    context := { inVS := true, guest := 1, hgatp := 0x8000000000000010
                 vmmSatp := 0x8000000000000020
                 vs := ⟨.vcpu, some 1, fun _ => 99, fun _ _ => 0, 0⟩ } }

/-- All five features at once. The guest's trap runs the monitor on hart zero
and the reply restores the guest's roots. Reclaiming the untyped region waits for both
the unacknowledged hart and the cancelled stream's drain, and one publication
pays for one reclamation. -/
theorem five_feature_boot_regression :
    let trapped := (kernelRun bootGuest [.useFpu 1, .vmExit 1 ⟨0, 0, 42, 10⟩]).1
    let resumed := (kernelStep trapped (.syscall 2 (.reply []))).1
    let revoke := KernelEvent.syscall 1 (.revoke 2)
    let hart0 := fun k : KernelState =>
      if h : 0 < k.platform.smp.numHarts then (k.platform.smp.hart ⟨0, h⟩).current else none
    (hart0 trapped, trapped.context.fp.residentOwner, trapped.context.inVS,
      hart0 resumed, resumed.context.inVS, resumed.context.hgatp) =
      (some 2, some 1, false, some 1, true, 0x8000000000000010) ∧
    briefs resumed [.syscall 1 (.retype [2] .endpoint 0 10), .platform (.steward 0 .acquire),
      .platform (.dma 0 0 [⟨0x30008, some 99⟩]), .platform (.steward 0 (.cancel 0)),
      .walk 1 8 .load, .platform .publish, .walk 1 8 .load, .platform (.ack 0 1), revoke,
      .platform (.ack 1 1), revoke, .platform (.steward 0 (.drainFence 0)), revoke, revoke] =
      [(none, [100]), (none, []), (none, []), (none, []), (none, [0x30008]), (none, []),
       (some .busy, []), (none, []), (some .busy, []), (none, []), (some .busy, []),
       (none, []), (none, []), (some .busy, [])] := by
  decide +kernel

/-- Break before make on the live step: a new descriptor is refused until the
old one is invalid and every running hart has flushed. -/
theorem arm_bbm_dispatch_regression :
    let s := { bootGuest with
      arch := .arm, armDescriptor := some 4096, mem := writeMem bootGuest.mem 4096 0x400407 }
    let install := KernelEvent.armPte (.install 0x800407)
    briefs s [install, .armPte .invalidate, install, .platform .publish, .platform (.ack 0 1),
      .armPte .tlbiComplete, .platform (.ack 1 1), .armPte .tlbiComplete, install] =
      [(some .denied, []), (none, []), (some .denied, []), (none, []), (none, []),
       (some .denied, []), (none, []), (none, []), (none, [])] := by decide +kernel

end Aul4
end
