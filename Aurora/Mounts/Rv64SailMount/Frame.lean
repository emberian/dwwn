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
address 8 or above. The first doubleword is excluded because a cached guest
translation is an arbitrary table: a page base near the top of the address space
puts the later bytes of a store at address zero, outside the reported span. -/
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
    (hDisj : FrameDisjoint (rv64SailFrame regs cells) (rv64SailSem instr).writtenRegisters
      (evalStepRegion (rv64SailSem instr) v).2)
    (hWp : wpStep rv64SailTable instr Post v) :
    wpStep rv64SailTable instr (fun w obs => Post w obs ∧ R w) v :=
  table_bunched_frame_rule rv64SailTable instr _ R Post v hR hFrame hDisj hWp

/-! ## Stores under a frame -/

private theorem raise_keeps_gprs (cause : Nat) (tv : StepTerm rv64SailSig) (code : Nat) (r : Rv64Gpr) :
    .gpr r ∉ (raiseRegion cause tv code).writtenRegisters := by
  unfold raiseRegion byFlag
  cases (cause == 12 || cause == 13 || cause == 15) <;>
    simp [StepRegion.writtenRegisters, hsTrapRegion]

private theorem access_writes (rs : Rv64Gpr) (imm : BitVec 12) (r : Rv64Gpr)
    (body : Rv64AccessMode → StepRegion rv64SailSig Unit)
    (h : ∀ mode, .gpr r ∉ (body mode).writtenRegisters) :
    .gpr r ∉ (accessRegion rs imm body).writtenRegisters := by
  simp [accessRegion, byFlag, StepRegion.writtenRegisters, h]

/-- A store can enter a trap handler, which writes CSRs, but no arm writes a GPR. -/
theorem store_keeps_gprs (w : Rv64SWidth) (rs rt : Rv64Gpr) (imm : BitVec 12) (r : Rv64Gpr) :
    .gpr r ∉ (rv64SailSem (.store w rs rt imm)).writtenRegisters :=
  access_writes rs imm r
    (fun mode => checkedAccess mode .store w.bytes
      (.commit [] [((mode, w), .bvar 1, gprTerm rt)] 1 (.jump (.un .add4 .pc)))) fun mode => by
    simp only [checkedAccess, StepRegion.writtenRegisters, List.map_nil, List.nil_append, List.mem_append,
      not_or]
    exact ⟨raise_keeps_gprs _ _ _ r, raise_keeps_gprs _ _ _ r⟩

/-- The run of a machine-mode store that fits below `2^64`. -/
private theorem store_run (v : rv64SailSig.Val) (w : Rv64SWidth) (rs rt : Rv64Gpr)
    (imm : BitVec 12) (priv : v.regs .priv = 3) (meter : 2 ≤ v.meter)
    (fits : (readGpr v.regs rs + imm.signExtend 64).toNat + w.bytes ≤ 2^64) :
    ∃ u obs, evalStepRegion (rv64SailSem (.store w rs rt imm)) v = (.next u, obs) ∧
      obs.specCapSafe = true ∧ u.pc = v.pc + 4 ∧
      obs.memAccesses = [(readGpr v.regs rs + imm.signExtend 64, w.bytes)] := by
  have mode : accessMode v.regs = .physical := by unfold accessMode; rw [priv]; rfl
  have run := eval_store v w rs rt imm
  dsimp only at run
  rw [mode, rv64SailTranslate, ite_eq_left fits] at run
  simp only [↓reduceIte, decide_eq_true meter, BitVec.ofNat_toNat, BitVec.setWidth_eq] at run
  exact ⟨_, _, run, rfl, rfl, rfl⟩

/-- A machine-mode store is disjoint from the frame of all GPRs and any aligned
doubleword its bytes do not reach. -/
theorem store_frameDisjoint (v : rv64SailSig.Val) (w : Rv64SWidth) (rs rt : Rv64Gpr)
    (imm : BitVec 12) (priv : v.regs .priv = 3) (meter : 2 ≤ v.meter) (q : Rv64Word)
    (fits : (readGpr v.regs rs + imm.signExtend 64).toNat + w.bytes ≤ 2^64)
    (apart : PhysRange.Disjoint ⟨q.toNat, 8⟩
      ⟨(readGpr v.regs rs + imm.signExtend 64).toNat, w.bytes⟩) :
    FrameDisjoint (rv64SailFrame (fun r => ∃ g, r = .gpr g) (fun a => a = q))
      (rv64SailSem (.store w rs rt imm)).writtenRegisters
      (evalStepRegion (rv64SailSem (.store w rs rt imm)) v).2 := by
  obtain ⟨u, obs, run, _, _, spans⟩ := store_run v w rs rt imm priv meter fits
  refine ⟨fun r ⟨g, hg⟩ => hg ▸ store_keeps_gprs w rs rt imm g, ?_⟩
  rintro a rfl p hp
  rw [run] at hp
  have hp := List.mem_of_mem_drop hp
  rw [spans] at hp
  rw [List.mem_singleton.mp hp]
  exact apart

/-- A store in machine mode, by the frame rule: every GPR and every aligned
doubleword at or above eight that the stored bytes do not reach keeps its value,
at any width and alignment. -/
theorem rv64Sail_store_frame (v : rv64SailSig.Val) (w : Rv64SWidth) (rs rt : Rv64Gpr)
    (imm : BitVec 12) (priv : v.regs .priv = 3) (meter : 2 ≤ v.meter)
    (q : Rv64Word) (cell : q.toNat % 8 = 0 ∧ 8 ≤ q.toNat)
    (fits : (readGpr v.regs rs + imm.signExtend 64).toNat + w.bytes ≤ 2^64)
    (apart : PhysRange.Disjoint ⟨q.toNat, 8⟩
      ⟨(readGpr v.regs rs + imm.signExtend 64).toNat, w.bytes⟩) :
    wpStep rv64SailTable (.store w rs rt imm)
      (fun u obs => (u.pc = v.pc + 4 ∧
          obs.memAccesses = [(readGpr v.regs rs + imm.signExtend 64, w.bytes)]) ∧
        ((∀ r, u.regs (.gpr r) = v.regs (.gpr r)) ∧ u.mem.phys q.toNat = v.mem.phys q.toNat)) v := by
  obtain ⟨u, obs, run, safe, pc, spans⟩ := store_run v w rs rt imm priv meter fits
  let F := rv64SailFrame (fun r => ∃ g, r = .gpr g) (fun a => a = q)
  have read (m : Rv64SailMem) : F.read m q = (m.phys q.toNat).toBitVec := ite_eq_left cell
  have framed := rv64Sail_frame_rule (.store w rs rt imm) (fun r => ∃ g, r = .gpr g) (fun a => a = q)
    (fun u => (∀ r, u.regs (.gpr r) = v.regs (.gpr r)) ∧ F.read u.mem q = F.read v.mem q)
    (fun u obs => u.pc = v.pc + 4 ∧
      obs.memAccesses = [(readGpr v.regs rs + imm.signExtend 64, w.bytes)]) v
    (fun a b regs cells =>
      ⟨fun h => ⟨fun r => (regs _ ⟨r, rfl⟩).trans (h.1 r), (cells q rfl).trans h.2⟩,
       fun h => ⟨fun r => (regs _ ⟨r, rfl⟩).symm.trans (h.1 r), (cells q rfl).symm.trans h.2⟩⟩)
    ⟨fun _ => rfl, rfl⟩
    (store_frameDisjoint v w rs rt imm priv meter q fits apart) ⟨u, obs, run, safe, pc, spans⟩
  obtain ⟨u, obs, h, safe, post, regs, mem⟩ := framed
  rw [read, read] at mem
  exact ⟨u, obs, h, safe, post, regs, UInt64.toBitVec_inj.mp mem⟩

end Aurora.Mounts.Rv64SailMount
end
