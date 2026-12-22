module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aul4.KernelSpec
public import Aul4.Translation

/-!
# `Aul4` — Aurora L4 Feature-Parametric Cross-Architecture Microkernel & Hypervisor Core

The public kernel interface includes
- `kernelStep` and `kernelRun` over one `KernelState`. A system call names an
  object only by a capability pointer, resolved in the calling thread's own
  capability space (`KernelState.lookupCap`). No system call takes a capability,
  a badge to deliver, or a reply identifier.
- `kernelStep_preserves`: every event keeps the whole-kernel invariant.
- `send_without_capability`, `no_capability_amplification`, and
  `revoke_ends_derived_run`: a revoked capability and everything derived from it
  stay unusable along every later run.
- `kernelRun_slidingWindow`: each scheduling context stays within its budget in
  every window of its period.
- `revoke_untyped_iff`: reclamation waits for the hart shootdown and device drain.
- `vmExit_delivers`: a guest trap reaches the monitor its fault handler names.
- `KernelFeatures`, `TcbDesc` / `BaseTcbDesc` (`tcb_hyp_off_zero_extra_words`), `ArchCap`
  (`vcpuCap_uninhabited_when_hyp_off`);
- Uniform cross-feature bunched IPC framing (`generic_ipc_frames_across_optional_banks`);
- Parametric RV, Arm and x86 translation via `NestedMmu`, `walkTwoStage`, and
  `hoisted_twostage_tlb_sound`.

`c99/aul4_os_fastpath.c` is a hand port of `kernelStep` without the hart handoff and
platform events. It is tied to the Lean step by differential vectors, not by a proof.
-/
