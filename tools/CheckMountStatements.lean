/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
import Aurora.Mounts.Rv64SailMount
import Aurora.Mounts.SvmMount

/-!
Check legacy clients with `lake env lean tools/CheckMountStatements.lean`.
Keep the pre-split hypotheses here, including the functional ROM lookup and
the original register bounds. A new premise or weaker result must break the
corresponding application even if the declaration name survives.
-/

open Aurora.Lift

section
open Aurora.Mounts.Rv64SailMount

example (s₀ : Rv64SailState) (st : Aurora.Core.Syntax.MachineState)
    (hCode : (s₀.code : Rv64Word → Option UInt32) = rv64W1Code)
    (hPc : s₀.pc = 0#64)
    (hMeter : 4 ≤ s₀.meter)
    (hA0 : st.regs 10 = s₀.regs (.gpr ⟨10, by decide⟩))
    (hA1 : st.regs 11 = s₀.regs (.gpr ⟨11, by decide⟩))
    (hA2 : st.regs 12 = s₀.regs (.gpr ⟨12, by decide⟩)) :
    ∃ sFinal st',
      runMachineSteps rv64SailMachine 4 s₀ = some sFinal ∧
      (Aurora.Core.Syntax.evalSem .nil .nil st (rv64W1CoreTerm 0#64)).1 = .ok () st' ∧
      st'.regs 10 = sFinal.regs (.gpr ⟨10, by decide⟩) ∧
      st'.regs 11 = sFinal.regs (.gpr ⟨11, by decide⟩) ∧
      st'.pc = sFinal.pc :=
  rv64W1CoreTerm_refines_rv64Sail s₀ st ((rv64W1Code_lookup_iff s₀).mp hCode)
    hPc hMeter hA0 hA1 hA2

example :
    let s : Rv64SailState := {
      pc := 0, regs := fun r => if r == .stvec then 4 else 1, mem := { phys := fun _ => 0 }
      code := (fun _ => some 0x73 : Rv64Word → Option UInt32), meter := 2 }
    let img : StaticImage Rv64Word Rv64SailInstr :=
      { lookup := fun pc => if aligned4 pc then some .ecall else none }
    CodeImmutableAlong rv64SailTable img 2 s :=
  rv64Sail_code_immutable_witness

end

section
open Aurora.Mounts.SvmMount

example (s₀ : SvmV3State) (st : Aurora.Core.Syntax.MachineState)
    (hProg : s₀.prog = svmW1Program)
    (hPc : s₀.pc = 0)
    (hCu : 4 ≤ s₀.cu)
    (hR0 : st.regs 0 = (s₀.regs ⟨0, by decide⟩).toBitVec)
    (hR1 : st.regs 1 = (s₀.regs ⟨1, by decide⟩).toBitVec)
    (hR2 : st.regs 2 = (s₀.regs ⟨2, by decide⟩).toBitVec) :
    ∃ sFinal st',
      runMachineSteps svmV3Machine 4 s₀ = some sFinal ∧
      (Aurora.Core.Syntax.evalSem .nil .nil st (svmW1CoreTerm 0#64)).1 = .ok () st' ∧
      st'.regs 0 = (sFinal.regs ⟨0, by decide⟩).toBitVec ∧
      st'.regs 1 = (sFinal.regs ⟨1, by decide⟩).toBitVec ∧
      st'.pc = sFinal.pc.toBitVec :=
  svmW1CoreTerm_refines_svmV3 s₀ st hProg hPc hCu hR0 hR1 hR2

end

-- The new implicit PTE read list defaults to empty in these observations.
example :
    ¬ AccessesDisjointFrom (fun a n => a < 0x22008 ∧ 0x22000 < a+n)
      [{ IsaStepObs.silent 0 with memAccesses := [(0x21ffc, 8)], writeCount := 1 }] ∧
    ¬ AccessesDisjointFrom (fun a n => a < 0x22008 ∧ 0x22000 < a+n)
      [{ IsaStepObs.silent 0 with memAccesses := [(0x22004, 8)], writeCount := 1 }] :=
  overlapping_store_is_not_disjoint
