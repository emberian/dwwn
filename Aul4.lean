module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aul4.KernelSpec

/-!
# `Aul4` — Aurora L4 Feature-Parametric Cross-Architecture Microkernel & Hypervisor Core

Umbrella library root exporting `Aul4.KernelSpec`:
- `KernelFeatures`, `TcbDesc` / `BaseTcbDesc` (`tcb_hyp_off_zero_extra_words`), `ArchCap`
  (`vcpuCap_uninhabited_when_hyp_off`);
- Uniform cross-feature bunched IPC framing (`generic_ipc_frames_across_optional_banks`);
- Parametric multi-stage `RadixWalkSpec` (`sv39Spec`, `sv39x4Spec`), `walkTwoStage`, and
  `hoisted_twostage_tlb_sound`.
-/
