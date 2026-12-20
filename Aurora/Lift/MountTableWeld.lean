module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lift.MachineTable
public import Aurora.Mounts.Rv64SailMount
public import Aurora.Lift.MountTableWeld.Rv64
public import Aurora.Lift.MountTableWeld.Probes
public import Aurora.Lift.MountTableWeld.Sbpf
public import Aurora.Lift.MountTableWeld.Jaune

/-!
# Compact tables as fragments of the production mounts

The adapters translate registers, instruction addresses and metering at the
boundary. See Sbpf.Row.tables for v3 frame and syscall execution, and
Jaune.tables_agree for the Cancun gas and byte-PC relation.
-/

set_option autoImplicit false

@[expose] public section
namespace Aurora.Lift.MountTableWeld.Rv64

open Aurora.Mounts.Rv64SailMount Aul4

open Aurora.Core.Syntax

def measured (o : IsaStepObs Nat) : IsaStepObs Rv64Word :=
  { observation o with pteReads := o.pteReads.map (BitVec.ofNat 64) }

theorem measured_count (o : IsaStepObs Nat) : (measured o).probeCount = o.probeCount := by
  simp only [measured, observation, IsaStepObs.probeCount, List.length_map]

theorem measured_data (o : IsaStepObs Nat) : (measured o).dataObs = observation o := rfl

private theorem guest_reads (v : rv64hSig.Val) (a : Gpr) (n : Nat) (write : Bool)
    (h : GuestAccess v a n write) :
    walkReads (embed v) (gpr a) (BitVec.ofNat 12 n) 8 =
      (rv64hPteReads v.mem (v.regs a + UInt64.ofNat n).toNat).map (BitVec.ofNat 64) := by
  obtain ⟨hn, policy, span, canonical, _⟩ := h
  unfold walkReads
  rw [embed_gpr, hn]
  have addr : ((v.regs a).toBitVec + BitVec.ofNat 64 n).toNat =
      (v.regs a + UInt64.ofNat n).toNat := rfl
  dsimp only
  rw [addr, policy]
  simp only [embed, embedMem, canonical, Bool.true_and, Bool.and_true, rv64hPteReads]
  cases v.mem.tlbOpt with
  | some => rfl
  | none => exact ite_eq_left (decide_eq_true span)

theorem reads_agree (v : rv64hSig.Val) (op : Rv64hOp) (h : Compatible v op) :
    guestReads (embed v) (instr v.pc op) =
      (evalStepRegion (rv64hSem op) v).2.pteReads.map (BitVec.ofNat 64) := by
  cases op with
  | loadGuest64 d a n =>
    rw [(rv64h_guest_walk_observation v d a d n).1]
    exact guest_reads v a n false h
  | storeGuest64 a b n =>
    rw [(rv64h_guest_walk_observation v b a b n).2]
    exact guest_reads v a n true h
  | _ =>
    dsimp only [rv64hSem, evalStepRegion, evalStepRegionAux, evalCommitStores]
    (repeat' split) <;> rfl

/-- The PCs are checked by the ordinary residual evaluator. In particular,
branch displacements are translated at the PC where they will execute. -/
abbrev Schedule := List (Nat × Rv64hOp)

def rows (xs : Schedule) := xs.map fun p => (p.1,rv64hTable.sem p.2)
def mount (xs : Schedule) := xs.map fun p => instr p.1 p.2

def CompatiblePath : Schedule → rv64hSig.Val → Prop
  | [], _ => True
  | (_,op) :: rest, v => Compatible v op ∧
    ∀ u o, evalStepRegion (rv64hSem op) v = (.next u,o) → CompatiblePath rest u

theorem compatible_path_witness :
    CompatiblePath [(0, .aluXor .t1 .a0 .t0)] sampleGuestMemFullVal :=
  ⟨trivial, fun _ _ _ => trivial⟩

/-- A single compact execution suffices. No premise about either target
run or the target post-state is needed. -/
theorem block (xs : Schedule) (v u : rv64hSig.Val) (tr : List (IsaStepObs Nat))
    (ok : CompatiblePath xs v)
    (run : evalResidualSteps (Sig := rv64hSig) (rows xs) v = some (u,tr)) :
    runRv64SailInstrs (mount xs) (embed v) = some (embed u,tr.map observation) ∧
    probeTrace (mount xs) (embed v) = tr.map measured := by
  induction xs generalizing v tr with
  | nil => cases run; exact ⟨rfl,rfl⟩
  | cons p rest ih =>
    obtain ⟨pc,op⟩ := p
    change evalResidualSteps (Sig := rv64hSig) ((pc,rv64hSem op) :: rows rest) v = _ at run
    rw [evalResidualSteps] at run
    split at run
    · rename_i eq
      have hp : v.pc = pc := rv64hSig.addrEq_iff _ _ |>.mp eq
      subst pc
      have step := step_obs v op ok.1
      have reads := reads_agree v op ok.1
      change evalStepRegion (rv64SailTable.sem (instr v.pc op)) (embed v) =
        ((evalStepRegion (rv64hSem op) v).1.mapState embed,
          observation (evalStepRegion (rv64hSem op) v).2) at step
      cases hs : evalStepRegion (rv64hSem op) v with
      | mk out obs =>
        rw [hs] at run step reads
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
            obtain ⟨execute,measure⟩ := ih mid tail (ok.2 mid obs hs) ht
            change runRv64SailInstrs (instr v.pc op :: mount rest) (embed v) = _ ∧
              probeTrace (instr v.pc op :: mount rest) (embed v) = _
            rw [runRv64SailInstrs, probeTrace, step, reads]
            simp only [IsaStepOutcome.mapState, execute, measure, List.map_cons]
            exact ⟨trivial,rfl⟩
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
