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
- `stepAul4Kernel` and `runAul4Kernel`, with preservation of scheduling, reply,
  notification, allocation and translation invariants for every admitted trace,
- Three-state notification delivery and IPC with time-indexed sporadic charging,
- `KernelFeatures`, `TcbDesc` / `BaseTcbDesc` (`tcb_hyp_off_zero_extra_words`), `ArchCap`
  (`vcpuCap_uninhabited_when_hyp_off`);
- Uniform cross-feature bunched IPC framing (`generic_ipc_frames_across_optional_banks`);
- SMP invalidation, per-hart scheduling and stream leases enforced by the transition,
- VM exits and buffered IPC with `fastpath_refines_slowpath`,
- Parametric RV, Arm and x86 translation via `NestedMmu`, `walkTwoStage`, and
  `hoisted_twostage_tlb_sound`.
-/
