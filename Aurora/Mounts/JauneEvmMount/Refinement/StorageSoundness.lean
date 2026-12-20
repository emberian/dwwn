module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.JauneEvmMount.Refinement.Rules

set_option autoImplicit false
set_option maxRecDepth 8192

public section

namespace Aurora.Mounts.JauneEvmMount

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Lift

open Regions StepRules

set_option maxHeartbeats 480000


private theorem sload_sound : StepSound .sload := by
  decodeCancunStep s
  rcases hs : s.world.stack with _ | ⟨x, xs⟩
  case' cons =>
    cases hg : decide (sloadGas (s.world.warmSlots x) ≤ s.gasRem)
  normalizeCancunStep

private theorem sstore_sound : StepSound .sstore := by
  decodeCancunStep s
  rcases hs : s.world.stack with _ | ⟨x, _ | ⟨y, xs⟩⟩
  case' cons.cons =>
    cases hs0 : s.world.isStatic <;>
      cases hs1 : decide (s.gasRem ≤ gasCallStipend) <;>
      cases hg : decide (sstoreGas (s.world.warmSlots x) (s.world.origStorage x) (s.world.storage x) y ≤ s.gasRem)
  normalizeCancunStep

private theorem tload_sound : StepSound .tload := by
  decodeCancunStep s
  rcases hs : s.world.stack with _ | ⟨x, xs⟩
  case' cons =>
    cases hg : decide (gasWarmStorageRead ≤ s.gasRem)
  normalizeCancunStep

private theorem tstore_sound : StepSound .tstore := by
  decodeCancunStep s
  rcases hs : s.world.stack with _ | ⟨x, _ | ⟨y, xs⟩⟩
  case' cons.cons =>
    cases hs0 : s.world.isStatic <;>
      cases hg : decide (gasWarmStorageRead ≤ s.gasRem)
  normalizeCancunStep

theorem storageStep_sound (op : CancunOp) (h : stepFamily op = .storage) :
    StepSound op := by
  cases op <;> cases h
  case sload => exact sload_sound
  case sstore => exact sstore_sound
  case tload => exact tload_sound
  case tstore => exact tstore_sound

end Aurora.Mounts.JauneEvmMount
