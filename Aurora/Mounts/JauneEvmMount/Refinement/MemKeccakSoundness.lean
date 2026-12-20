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


private theorem keccak256_sound : StepSound .keccak256 := by
  decodeCancunStep s
  rcases hs : s.world.stack with _ | ⟨x, _ | ⟨y, xs⟩⟩
  case' cons.cons =>
    cases hg : decide (gasKeccak256 + gasKeccak256Word * ceilDiv y.toNat 32 + memoryExpansionCost s.world.mem.activeSize x.toNat y.toNat ≤ s.gasRem)
  normalizeCancunStep

private theorem calldataload_sound : StepSound .calldataload := by
  decodeCancunStep s
  rcases hs : s.world.stack with _ | ⟨x, xs⟩
  case' cons =>
    cases hg : decide (gasVeryLow ≤ s.gasRem)
  normalizeCancunStep

private theorem calldatacopy_sound : StepSound .calldatacopy := by
  decodeCancunStep s
  rcases hs : s.world.stack with _ | ⟨x, _ | ⟨y, _ | ⟨z, xs⟩⟩⟩
  case' cons.cons.cons =>
    cases hg : decide (gasVeryLow + gasCopy * ceilDiv z.toNat 32 + memoryExpansionCost s.world.mem.activeSize x.toNat z.toNat ≤ s.gasRem)
  normalizeCancunStep

private theorem codecopy_sound : StepSound .codecopy := by
  decodeCancunStep s
  rcases hs : s.world.stack with _ | ⟨x, _ | ⟨y, _ | ⟨z, xs⟩⟩⟩
  case' cons.cons.cons =>
    cases hg : decide (gasVeryLow + gasCopy * ceilDiv z.toNat 32 + memoryExpansionCost s.world.mem.activeSize x.toNat z.toNat ≤ s.gasRem)
  normalizeCancunStep

private theorem mload_sound : StepSound .mload := by
  decodeCancunStep s
  rcases hs : s.world.stack with _ | ⟨x, xs⟩
  case' cons =>
    cases hg : decide (gasVeryLow + memoryExpansionCost s.world.mem.activeSize x.toNat 32 ≤ s.gasRem)
  normalizeCancunStep

private theorem mstore_sound : StepSound .mstore := by
  decodeCancunStep s
  rcases hs : s.world.stack with _ | ⟨x, _ | ⟨y, xs⟩⟩
  case' cons.cons =>
    cases hg : decide (gasVeryLow + memoryExpansionCost s.world.mem.activeSize x.toNat 32 ≤ s.gasRem)
  normalizeCancunStep

private theorem mstore8_sound : StepSound .mstore8 := by
  decodeCancunStep s
  rcases hs : s.world.stack with _ | ⟨x, _ | ⟨y, xs⟩⟩
  case' cons.cons =>
    cases hg : decide (gasVeryLow + memoryExpansionCost s.world.mem.activeSize x.toNat 1 ≤ s.gasRem)
  normalizeCancunStep

private theorem mcopy_sound : StepSound .mcopy := by
  decodeCancunStep s
  rcases hs : s.world.stack with _ | ⟨x, _ | ⟨y, _ | ⟨z, xs⟩⟩⟩
  case' cons.cons.cons =>
    cases hd : decide (x.toNat < y.toNat) <;>
      cases hg : decide (moveGas s.world.mem.activeSize x.toNat y.toNat z.toNat ≤ s.gasRem)
  normalizeCancunStep

private theorem ret_sound : StepSound .ret := by
  decodeCancunStep s
  rcases hs : s.world.stack with _ | ⟨x, _ | ⟨y, xs⟩⟩
  case' cons.cons =>
    cases hg : decide (memoryExpansionCost s.world.mem.activeSize x.toNat y.toNat ≤ s.gasRem)
  normalizeCancunStep

private theorem revert_sound : StepSound .revert := by
  decodeCancunStep s
  rcases hs : s.world.stack with _ | ⟨x, _ | ⟨y, xs⟩⟩
  case' cons.cons =>
    cases hg : decide (memoryExpansionCost s.world.mem.activeSize x.toNat y.toNat ≤ s.gasRem)
  normalizeCancunStep

theorem memKeccakStep_sound (op : CancunOp) (h : stepFamily op = .memKeccak) :
    StepSound op := by
  cases op <;> cases h
  case keccak256 => exact keccak256_sound
  case calldataload => exact calldataload_sound
  case calldatacopy => exact calldatacopy_sound
  case codecopy => exact codecopy_sound
  case mload => exact mload_sound
  case mstore => exact mstore_sound
  case mstore8 => exact mstore8_sound
  case mcopy => exact mcopy_sound
  case ret => exact ret_sound
  case revert => exact revert_sound

end Aurora.Mounts.JauneEvmMount
