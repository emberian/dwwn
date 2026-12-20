module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.SvmMount.Core
public import Aurora.Mounts.SvmMount.HashTests
public import Aurora.Mounts.SvmMount.Refinement

/-! Complete SBPF mount, including failures outside the successful-fetch domain of Table.sound. -/

public section
namespace Aurora.Mounts.SvmMount
open Aurora.Lift

theorem svmV3_table_fetch_oob_faults_overrun (s : SvmV3State)
    (hPc : s.prog.text.size ≤ s.pc.toNat) (hCu : 1 ≤ s.cu) :
    (evalStepRegion (svmV3FetchRegion s) (svmV3Enc s)).1 = .fault faultExecutionOverrun := by
  exact (svmV3_fetch_region_sound s).symm.trans
    (congrArg (IsaStepOutcome.mapState svmV3Enc) (svmV3_fetch_oob_faults_overrun s hPc hCu))

/-- Charging the instruction takes precedence over both fetch and decoder faults. -/
theorem svmV3_zero_cu_faults_first (s : SvmV3State) (h : s.cu = 0) :
    svmV3RefStep s = .fault faultOutOfMeter := by
  unfold svmV3RefStep
  cases s.prog.instrAt s.pc.toNat <;> simp only [svmV3RefExec, h] <;> rfl

/-- Exercise the top bit of r0, an invalid opcode, an overrun and the empty meter. -/
theorem svmV3_exit_and_fetch_witness :
    let s : SvmV3State := {
      regs := fun r => if r == 0 then 0x8000000000000042 else 0
      pc := 0, frames := [], mem := .empty, cu := 1, prog := { text := #[0x95, 0] } }
    let over := { s with pc := 2 }
    (evalStepRegion (svmV3FetchRegion s) (svmV3Enc s)).1 =
      .halted (svmV3Enc { s with cu := 0 }) 0x8000000000000042 ∧
    svmV3RefStep { s with pc := 1 } = .fault faultUnsupportedInstr ∧
    (evalStepRegion (svmV3FetchRegion over) (svmV3Enc over)).1 = .fault faultExecutionOverrun ∧
    svmV3RefStep { over with cu := 0 } = .fault faultOutOfMeter := by
  intro s over
  exact ⟨svmV3_table_exit_depth0_returns_r0 s rfl (Nat.le_refl 1),
    svmV3_malformed_opcode_faults_unsupported { s with pc := 1 } 0 rfl rfl (Nat.le_refl 1),
    svmV3_table_fetch_oob_faults_overrun over (Nat.le_refl 2) (Nat.le_refl 1),
    svmV3_zero_cu_faults_first _ rfl⟩

/-- A decoded JA +0 block advances the PC once and spends the last compute unit. -/
theorem svmV3_block_witness :
    let p : SvmProgram := { text := #[5] }
    let s : SvmV3State := { regs := fun _ => 0, pc := 0, frames := [], mem := .empty, cu := 1, prog := p }
    ∃ t, runMachineSteps svmV3Machine 1 s = some t ∧ t.pc = 1 ∧ t.cu = 0 := by
  intro p s
  have hx : (runSvmV3Block p [0] s).map (fun r => (r.1.pc, r.1.meter)) =
      some ((1 : UInt64), 0) := by decide +kernel
  cases he : runSvmV3Block p [0] s with
  | none => rw [he] at hx; cases hx
  | some pair =>
    obtain ⟨v, tr⟩ := pair
    rw [he] at hx
    obtain ⟨t, hr, hv, _⟩ := runSvmV3Block_sound p [0] s v tr rfl he
    rw [← hv] at hx
    obtain ⟨hp, hm⟩ := Prod.mk.inj (Option.some.inj hx)
    exact ⟨t, hr, hp, hm⟩

theorem svmW1_refinement_witness :
    let s : SvmV3State := {
      regs := fun _ => 7, pc := 0, frames := [], mem := .empty, cu := 4, prog := svmW1Program }
    let st : Aurora.Core.Syntax.MachineState := {
      pc := 0, regs := fun _ => 7, mem := fun _ _ => 0, transcript := [], squeezeCursor := 0, meter := 4 }
    ∃ v t, runMachineSteps svmV3Machine 4 s = some v ∧
      (Aurora.Core.Syntax.evalSem .nil .nil st (svmW1CoreTerm 0#64)).1 = .ok () t ∧
      t.regs 0 = (v.regs 0).toBitVec ∧ t.regs 1 = (v.regs 1).toBitVec ∧ t.pc = v.pc.toBitVec := by
  intro s st
  exact svmW1CoreTerm_refines_svmV3 s st rfl rfl (Nat.le_refl 4) rfl rfl rfl

end Aurora.Mounts.SvmMount
end
