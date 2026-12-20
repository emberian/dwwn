module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.JauneEvmMount.Refinement.AluSoundness
public import Aurora.Mounts.JauneEvmMount.Refinement.StorageSoundness
public import Aurora.Mounts.JauneEvmMount.Refinement.MemKeccakSoundness
public import Aurora.Mounts.JauneEvmMount.Refinement.CtrlStackSoundness

set_option autoImplicit false
set_option maxRecDepth 8192

public section

namespace Aurora.Mounts.JauneEvmMount

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Lift

theorem jauneCancun_table_sound_step (s : CancunState) (op : CancunOp)
    (hFetch : decodeCancunAt s.world.code s.pc = op) :
    (jauneCancunStep s).mapState jauneCancunEnc =
      (evalStepRegion (jauneCancunTableSem op) (jauneCancunEnc s)).1 := by
  cases h : stepFamily op with
  | arith => exact arithStep_sound op h s hFetch
  | bitwise => exact bitwiseStep_sound op h s hFetch
  | memKeccak => exact memKeccakStep_sound op h s hFetch
  | storage => exact storageStep_sound op h s hFetch
  | ctrlStack => exact ctrlStackStep_sound op h s hFetch

@[expose] def jauneCancunTable : Table jauneCancunMachine jauneCancunSig where
  enc   := jauneCancunEnc
  sem   := jauneCancunTableSem
  sound := fun s op h => jauneCancun_table_sound_step s op (Option.some.inj h)

theorem jauneCancunTable_alu_cost :
    (stepRegionMetrics (jauneCancunTable.sem .mulmod)).loadOps = 5 ∧
    (stepRegionMetrics (jauneCancunTable.sem .mulmod)).storeOps = 3 ∧
    (stepRegionMetrics (jauneCancunTable.sem .mulmod)).committedCells = 1 := by
  decide

/-- Three consecutive fetches, including a PUSH immediate and a real addition. -/
theorem evm_codeImmutableAlong_witness :
    let code : List UInt8 := [0x60, 0x2a, 0x5f, 0x01]
    CodeImmutableAlong jauneCancunTable { lookup := fun a => some (decodeCancunAt code a.1) }
      3 (blankFrame code 8) := by
  intro code
  refine ⟨rfl, ?_⟩
  intro a ha
  change IsaStepOutcome.next (EnvReq := Unit)
    ({ (blankFrame code 8) with
       world := { (blankFrame code 8).world with stack := [42] }
       pc := 2
       gasRem := 5 } : CancunState) = .next a at ha
  cases ha
  refine ⟨rfl, ?_⟩
  intro b hb
  change IsaStepOutcome.next (EnvReq := Unit)
    ({ (blankFrame code 8) with
       world := { (blankFrame code 8).world with stack := [0,42] }
       pc := 3
       gasRem := 3 } : CancunState) = .next b at hb
  cases hb
  exact ⟨rfl, fun _ _ => True.intro⟩

end Aurora.Mounts.JauneEvmMount
