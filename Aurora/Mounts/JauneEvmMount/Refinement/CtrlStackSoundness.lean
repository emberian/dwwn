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


private theorem stop_sound : StepSound .stop := by
  decodeCancunStep s
  normalizeCancunStep

private theorem invalid_sound : StepSound .invalid := by
  decodeCancunStep s
  normalizeCancunStep

private theorem pop_sound : StepSound .pop := by
  decodeCancunStep s
  rcases hs : s.world.stack with _ | ⟨x, xs⟩
  case' cons =>
    cases hg : decide (gasBase ≤ s.gasRem)
  normalizeCancunStep

private theorem jump_sound : StepSound .jump := by
  decodeCancunStep s
  rcases hs : s.world.stack with _ | ⟨x, xs⟩
  case' cons =>
    cases hv : isValidJumpDest s.world.code x.toNat <;>
      cases hg : decide (gasMid ≤ s.gasRem)
  normalizeCancunStep

private theorem jumpi_sound : StepSound .jumpi := by
  decodeCancunStep s
  rcases hs : s.world.stack with _ | ⟨x, _ | ⟨y, xs⟩⟩
  case' cons.cons =>
    cases hz : (y == 0#256) <;>
      cases hv : isValidJumpDest s.world.code x.toNat <;>
      cases hg : decide (gasHigh ≤ s.gasRem)
  normalizeCancunStep

private theorem jumpdest_sound : StepSound .jumpdest := by
  decodeCancunStep s
  cases hg : decide (gasJumpdest ≤ s.gasRem)
  normalizeCancunStep

private theorem pc_sound : StepSound .pc := by
  decodeCancunStep s
  cases hr : decide (s.world.stack.length < maxStackDepth) <;>
    cases hg : decide (gasBase ≤ s.gasRem)
  normalizeCancunStep

private theorem msize_sound : StepSound .msize := by
  decodeCancunStep s
  cases hr : decide (s.world.stack.length < maxStackDepth) <;>
    cases hg : decide (gasBase ≤ s.gasRem)
  normalizeCancunStep

private theorem gas_sound : StepSound .gas := by
  decodeCancunStep s
  cases hr : decide (s.world.stack.length < maxStackDepth) <;>
    cases hg : decide (gasBase ≤ s.gasRem)
  normalizeCancunStep

private theorem callvalue_sound : StepSound .callvalue := by
  decodeCancunStep s
  cases hr : decide (s.world.stack.length < maxStackDepth) <;>
    cases hg : decide (gasBase ≤ s.gasRem)
  normalizeCancunStep

private theorem caller_sound : StepSound .caller := by
  decodeCancunStep s
  cases hr : decide (s.world.stack.length < maxStackDepth) <;>
    cases hg : decide (gasBase ≤ s.gasRem)
  normalizeCancunStep

private theorem calldatasize_sound : StepSound .calldatasize := by
  decodeCancunStep s
  cases hr : decide (s.world.stack.length < maxStackDepth) <;>
    cases hg : decide (gasBase ≤ s.gasRem)
  normalizeCancunStep

private theorem push_sound (width : Nat) (imm : EvmWord) : StepSound (.push width imm) := by
  decodeCancunStep s
  cases hr : decide (s.world.stack.length < maxStackDepth) <;>
    cases hg : decide ((if width == 0 then gasBase else gasVeryLow) ≤ s.gasRem)
  normalizeCancunStep

private theorem dup_sound (d : Nat) : StepSound (.dup d) := by
  decodeCancunStep s
  cases d
  case' succ i =>
    cases hr : decide (s.world.stack.length < maxStackDepth) <;>
      cases hd : s.world.stack[i]? <;> cases hg : decide (gasVeryLow ≤ s.gasRem)
  normalizeCancunStep

private theorem swap_sound (d : Nat) : StepSound (.swap d) := by
  decodeCancunStep s
  cases d
  case' zero => cases hs : s.world.stack
  case' succ i =>
    cases hs : s.world.stack
    case' cons x rest => cases hd : rest[i]? <;> cases hg : decide (gasVeryLow ≤ s.gasRem)
  normalizeCancunStep

theorem ctrlStackStep_sound (op : CancunOp) (h : stepFamily op = .ctrlStack) :
    StepSound op := by
  cases op <;> cases h
  case stop => exact stop_sound
  case invalid => exact invalid_sound
  case pop => exact pop_sound
  case jump => exact jump_sound
  case jumpi => exact jumpi_sound
  case jumpdest => exact jumpdest_sound
  case pc => exact pc_sound
  case msize => exact msize_sound
  case gas => exact gas_sound
  case callvalue => exact callvalue_sound
  case caller => exact caller_sound
  case calldatasize => exact calldatasize_sound
  case push => exact push_sound _ _
  case dup => exact dup_sound _
  case swap => exact swap_sound _

end Aurora.Mounts.JauneEvmMount
