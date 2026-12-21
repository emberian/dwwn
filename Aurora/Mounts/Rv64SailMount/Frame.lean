module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.Rv64SailMount.TableAndRefinement
public import Aurora.Lift.MachineTable.WpAndFrame

/-! # Frames over the byte-addressed memory of the RV64 mount -/

set_option autoImplicit false

public section
namespace Aurora.Mounts.Rv64SailMount

open Aurora.Lift Aul4

/-- A byte write changes only the aligned doublewords its bytes fall in. -/
theorem writePhysBytes_other (c n : Nat) (m : PhysMem) (a : Nat) (val : Rv64Word)
    (h : ∀ i, i < n → physBase (a + i) ≠ c) : writePhysBytes m a val n c = m c := by
  induction n generalizing m a val with
  | zero => rfl
  | succ n ih =>
    have h0 : physBase a ≠ c := h 0 (Nat.zero_lt_succ _)
    rw [writePhysBytes, ih _ _ _ (fun i hi => by
      have := h (i+1) (Nat.succ_lt_succ hi)
      rwa [Nat.add_assoc, Nat.add_comm 1 i]), writeMem, ite_eq_right (fun e => h0 e.symm)]

/-- A frame over the mounted memory names registers and aligned doublewords at
address 8 or above. The first doubleword is excluded because a machine-mode
store at the top of the address space wraps into it, so no interval test on
the reported span protects it. -/
@[expose] def rv64SailFrame (regs : Rv64SailReg → Prop) (cells : Rv64Word → Prop) :
    FrameFootprint rv64SailSig where
  reg := regs
  cell := cells
  base := fun a => a.toNat
  width := 8
  read := fun m q => if q.toNat % 8 = 0 ∧ 8 ≤ q.toNat then (m.phys q.toNat).toBitVec else 0
  store_local := by
    intro op mem addr val mem' spans cost h q hd
    obtain ⟨mode, width⟩ := op
    dsimp only at h
    split at h
    · cases h
    · rename_i a pt _
      split at h
      · cases h
        by_cases hq : q.toNat % 8 = 0 ∧ 8 ≤ q.toNat
        · simp only [hq, and_self, ↓reduceIte]
          refine congrArg UInt64.toBitVec (writePhysBytes_other q.toNat width.bytes mem.phys a val ?_)
          intro i hi
          have hdis := hd (BitVec.ofNat 64 a, width.bytes) (List.mem_singleton.mpr rfl)
          have hw : width.bytes ≤ 8 := by cases width <;> decide
          have hq64 : q.toNat < 2^64 := q.isLt
          simp only [PhysRange.Disjoint, BitVec.toNat_ofNat] at hdis
          unfold physBase
          omega
        · simp only [hq, ↓reduceIte]
      · cases h

/-- The frame rule on the byte-decoded table. An assertion that reads only the
named registers and doublewords survives any instruction whose static register
destinations and observed store spans avoid them. -/
theorem rv64Sail_frame_rule (instr : Rv64SailInstr)
    (regs : Rv64SailReg → Prop) (cells : Rv64Word → Prop)
    (R : rv64SailSig.Val → Prop) (Post : rv64SailSig.Val → IsaStepObs Rv64Word → Prop)
    (v : rv64SailSig.Val)
    (hR : LocalAssertion R (rv64SailFrame regs cells)) (hFrame : R v)
    (hDisj : FrameDisjoint (rv64SailFrame regs cells) (rv64SailSem instr)
      (evalStepRegion (rv64SailSem instr) v).2)
    (hWp : wpStep rv64SailTable instr Post v) :
    wpStep rv64SailTable instr (fun w obs => Post w obs ∧ R w) v :=
  table_bunched_frame_rule rv64SailTable instr _ R Post v hR hFrame hDisj hWp

end Aurora.Mounts.Rv64SailMount
end
