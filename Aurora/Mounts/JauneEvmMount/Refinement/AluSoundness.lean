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

/-- Stack shape and gas checks are identical for every fixed-fee binary row. -/
private theorem bin_rule (s : CancunState) (op : CancunBinary) (cost : Nat) :
    (evalStepRegion (bin op (k cost)) (jauneCancunEnc s)).1 =
    IsaStepOutcome.mapState jauneCancunEnc (E := Unit)
      (match s.world.stack with
       | x :: y :: rest =>
          if decide (cost ≤ s.gasRem) then
            .next { world := { s.world with stack := bv (binary op (word x) (word y)) :: rest }
                    pc := s.pc+1, gasRem := s.gasRem - cost }
          else .fault faultOutOfMeter
       | _ => .fault faultMemAccess) := by
  rcases hs : s.world.stack with _ | ⟨x, _ | ⟨y, xs⟩⟩
  case' cons.cons => cases hg : decide (cost ≤ s.gasRem)
  normalizeCancunStep

private theorem exp_sound : StepSound .exp := by
  decodeCancunStep s
  rcases hs : s.world.stack with _ | ⟨x, _ | ⟨y, xs⟩⟩
  case' cons.cons =>
    cases hg : decide (expGas y ≤ s.gasRem)
  normalizeCancunStep

private theorem addmod_sound : StepSound .addmod := by
  decodeCancunStep s
  rcases hs : s.world.stack with _ | ⟨x, _ | ⟨y, _ | ⟨z, xs⟩⟩⟩
  case' cons.cons.cons =>
    cases hg : decide (gasMid ≤ s.gasRem)
  normalizeCancunStep

private theorem mulmod_sound : StepSound .mulmod := by
  decodeCancunStep s
  rcases hs : s.world.stack with _ | ⟨x, _ | ⟨y, _ | ⟨z, xs⟩⟩⟩
  case' cons.cons.cons =>
    cases hg : decide (gasMid ≤ s.gasRem)
  normalizeCancunStep

private theorem iszero_sound : StepSound .iszero := by
  decodeCancunStep s
  rcases hs : s.world.stack with _ | ⟨x, xs⟩
  case' cons =>
    cases hg : decide (gasVeryLow ≤ s.gasRem)
  normalizeCancunStep

private theorem notOp_sound : StepSound .notOp := by
  decodeCancunStep s
  rcases hs : s.world.stack with _ | ⟨x, xs⟩
  case' cons =>
    cases hg : decide (gasVeryLow ≤ s.gasRem)
  normalizeCancunStep

theorem arithStep_sound (op : CancunOp) (h : stepFamily op = .arith) :
    StepSound op := by
  cases op <;> cases h
  case exp => exact exp_sound
  case addmod => exact addmod_sound
  case mulmod => exact mulmod_sound
  all_goals
    intro s hf
    rw [jauneCancunTableSem, bin_rule]
    unfold jauneCancunStep
    rw [hf]
    dsimp only [cancunApplyOp]
    rcases hs : s.world.stack with _ | ⟨x, _ | ⟨y, xs⟩⟩
    · rfl
    · rfl
    · simp only [binary, bv, word, num, roundtrip]

theorem bitwiseStep_sound (op : CancunOp) (h : stepFamily op = .bitwise) :
    StepSound op := by
  cases op <;> cases h
  case iszero => exact iszero_sound
  case notOp => exact notOp_sound
  all_goals
    intro s hf
    rw [jauneCancunTableSem, bin_rule]
    unfold jauneCancunStep
    rw [hf]
    dsimp only [cancunApplyOp]
    rcases hs : s.world.stack with _ | ⟨x, _ | ⟨y, xs⟩⟩
    · rfl
    · rfl
    · simp only [binary, bv, word, num, roundtrip]

end Aurora.Mounts.JauneEvmMount
