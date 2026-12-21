module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lift.MachineTable
public import Aurora.Mounts.Rv64SailMount
public import Aurora.Lift.MountTableWeld.Rv64

/-!
# The compact RV64-H table as a fragment of the mounted RV64 table

The adapter translates registers, instruction addresses and metering at the
boundary.
-/

set_option autoImplicit false

@[expose] public section
namespace Aurora.Lift.MountTableWeld.Rv64

open Aurora.Mounts.Rv64SailMount Aul4

open Aurora.Core.Syntax

/-- The PCs are checked by the ordinary residual evaluator. In particular,
branch displacements are translated at the PC where they will execute. -/
abbrev Schedule := List (Nat × Rv64hOp)

def rows (xs : Schedule) := xs.map fun p => (p.1,rv64hTable.sem p.2)
def mount (xs : Schedule) := xs.map fun p => instr p.1 p.2

def CompatiblePath : Schedule → rv64hSig.Val → Prop
  | [], _ => True
  | (_,op) :: rest, v => Compatible v op ∧
    ∀ u o, evalStepRegion (rv64hSem op) v = (.next u,o) → CompatiblePath rest u

/-- A single compact execution suffices. No premise about the target
run or the target post-state is needed. -/
theorem block (xs : Schedule) (v u : rv64hSig.Val) (tr : List (IsaStepObs Nat))
    (ok : CompatiblePath xs v)
    (run : evalResidualSteps (Sig := rv64hSig) (rows xs) v = some (u,tr)) :
    runRv64SailInstrs (mount xs) (embed v) = some (embed u,tr.map observation) := by
  induction xs generalizing v tr with
  | nil => cases run; rfl
  | cons p rest ih =>
    obtain ⟨pc,op⟩ := p
    change evalResidualSteps (Sig := rv64hSig) ((pc,rv64hSem op) :: rows rest) v = _ at run
    rw [evalResidualSteps] at run
    split at run
    · rename_i eq
      have hp : v.pc = pc := rv64hSig.addrEq_iff _ _ |>.mp eq
      subst pc
      have step := step_obs v op ok.1
      change evalStepRegion (rv64SailTable.sem (instr v.pc op)) (embed v) =
        ((evalStepRegion (rv64hSem op) v).1.mapState embed,
          observation (evalStepRegion (rv64hSem op) v).2) at step
      cases hs : evalStepRegion (rv64hSem op) v with
      | mk out obs =>
        rw [hs] at run step
        cases out with
        | envCall | fault | halted => cases run
        | next mid =>
          dsimp only at run
          cases ht : evalResidualSteps (Sig := rv64hSig) (rows rest) mid with
          | none => rw [ht] at run; cases run
          | some pair =>
            obtain ⟨z,tail⟩ := pair
            rw [ht] at run
            cases run
            have execute := ih mid tail (ok.2 mid obs hs) ht
            change runRv64SailInstrs (instr v.pc op :: mount rest) (embed v) = _
            rw [runRv64SailInstrs, step]
            simp only [IsaStepOutcome.mapState, execute, List.map_cons]
    · cases run

/-- The source-level arguments use snapshot IDs, including 5 and 6 for
temporaries. Read their results at the allocated Sail GPRs and CSRs. -/
theorem core_step (v u : rv64hSig.Val) (op : Rv64hOp) (o : IsaStepObs Nat)
    (term : CoreStep) (st : MachineState)
    (ok : Compatible v op)
    (compile : compileStepToCoreTerm (embed v).pc (rv64hSem op) = some term)
    (rel : CoreStateRel v st) (view : CoreGuestView v st)
    (budget : regionCoreMemOps (rv64hSem op) ≤ st.meter)
    (run : evalStepRegion (rv64hSem op) v = (.next u,o)) :
    evalStepRegion (rv64SailTable.sem (instr v.pc op)) (embed v) =
      (.next (embed u),observation o) ∧
    ∃ st', (evalSem .nil .nil st term).1 = .ok () st' ∧ st'.pc = (embed u).pc ∧
      (∀ r, st'.regs (rv64hRegId r) = (embed u).regs (reg r)) ∧
      ∀ a, a < 2^64 → st'.mem 0 (BitVec.ofNat 64 a) = ((embed u).mem.phys a).toBitVec := by
  obtain ⟨st',he,hp,hr,hm⟩ :=
    compileStepToCoreTerm_sound _ _ _ compile v u o st rfl rel view budget run
  refine ⟨?_,st',he,hp,fun r => (hr r).trans (embed_reg u r).symm,hm⟩
  have hs := step_obs v op ok
  change evalStepRegion (rv64SailTable.sem (instr v.pc op)) (embed v) =
    ((evalStepRegion (rv64hSem op) v).1.mapState embed,
      observation (evalStepRegion (rv64hSem op) v).2) at hs
  rw [run] at hs
  exact hs

end Aurora.Lift.MountTableWeld.Rv64
end
