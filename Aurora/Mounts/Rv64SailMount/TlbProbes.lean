module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.Rv64SailMount.HoistedTlbAndWorkload

/-!
# Guest translation traffic on the mounted RV64 table

The architectural trace records explicit data traffic. Measure the additional
physical reads for the guest translations subject to hoisting. This excludes
fetch, host walks, trap classification and initial LUT construction. Only a
full-depth Sv39 × Sv39x4 walk reaches fifteen reads.
-/

set_option autoImplicit false

@[expose] public section
namespace Aurora.Mounts.Rv64SailMount

open Aurora.Lift Aul4

/-- Use the same mode, span guards, and ordered walk as rv64SailTranslate.
Duplicate PTE addresses remain distinct physical probes. -/
def walkReads (v : rv64SailSig.Val) (rs : Rv64Gpr) (imm : BitVec 12)
    (n : Nat) : List Rv64Word :=
  let va := (readGpr v.regs rs + imm.signExtend 64).toNat
  let m := v.mem
  let size := 2^m.vsSpec.pageOffsetBits
  match m.tlbOpt with
  | some _ => []
  | none =>
    if usesGuestPolicy m (accessMode v.regs) && decide (va % size + n ≤ size) &&
        isCanonicalSv39Vaddr (UInt64.ofNat va) then
      (walkTwoStagePageTrace m.vsSpec.dataPolicy m.gSpec m.vsRoot m.gRoot
        m.phys (va / size)).2.map (BitVec.ofNat 64)
    else []

def guestReads (v : rv64SailSig.Val) : Rv64SailInstr → List Rv64Word
  | .load op _ rs imm => walkReads v rs imm op.bytes
  | .store w rs _ imm => walkReads v rs imm w.bytes
  | _ => []

theorem cached_reads (v : rv64SailSig.Val) (lut : TlbLut) (i : Rv64SailInstr) :
    guestReads (withLut v lut) i = [] := by
  cases i <;> rfl

/-- Collect the additional addresses at each step's actual pre-state.
Stop at the first instruction that does not advance. -/
def probeTrace : List Rv64SailInstr → rv64SailSig.Val → List (IsaStepObs Rv64Word)
  | [], _ => []
  | i :: rest, v =>
    let (out, o) := evalStepRegion (rv64SailTable.sem i) v
    { o with pteReads := guestReads v i } ::
      match out with
      | .next u => probeTrace rest u
      | _ => []

/-- The same LUT survives every step. The final valuation equality accounts
for the complete register file, CSRs, meter and memory, up to the LUT field. -/
theorem rv64Sail_hoist_erases_guest_probes (vs g : Nat) (m : PhysMem) (ops : List RegionOp)
    (hd : StoresDisjointFromPtes sv39Spec sv39x4Spec vs g m ops)
    (code : List Rv64SailInstr) (v u : rv64SailSig.Val)
    (tr : List (IsaStepObs Rv64Word))
    (ha : SailHoistedAgree vs g m (buildHoistedTlbLut sv39Spec sv39x4Spec vs g m ops)
      v (withLut v (buildHoistedTlbLut sv39Spec sv39x4Spec vs g m ops)))
    (hc : SailBlockCoveredByRegion vs g m ops code v)
    (hr : runRv64SailInstrs code v = some (u,tr)) :
    let lut := buildHoistedTlbLut sv39Spec sv39x4Spec vs g m ops
    runRv64SailInstrs code (withLut v lut) = some (withLut u lut,tr) ∧
    probeTrace code (withLut v lut) = (probeTrace code v).map IsaStepObs.dataObs := by
  intro lut
  induction code generalizing v tr with
  | nil => cases hr; exact ⟨rfl,rfl⟩
  | cons i rest ih =>
    rw [runRv64SailInstrs] at hr
    cases hs : evalStepRegion (rv64SailTable.sem i) v with
    | mk out obs =>
      rw [hs] at hr
      cases out with
      | fault | halted | envCall => cases hr
      | next mid =>
        dsimp only at hr
        cases ht : runRv64SailInstrs rest mid with
        | none => rw [ht] at hr; cases hr
        | some pair =>
          obtain ⟨z, tail⟩ := pair
          rw [ht] at hr
          cases hr
          obtain ⟨mid', hs', hag⟩ := rv64Sail_step_hoisted_agree vs g m ops hd
            i v (withLut v lut) ha hc.1 mid obs hs
          have hm : mid' = withLut mid lut := hag.1
          subst mid'
          obtain ⟨run, probes⟩ := ih mid tail hag (hc.2 mid obs hs) ht
          change evalStepRegion (rv64SailTable.sem i) (withLut v lut) =
            (.next (withLut mid lut), obs) at hs'
          rw [runRv64SailInstrs, hs', probeTrace, probeTrace, hs', hs, cached_reads]
          simp only [run, probes, List.map_cons, IsaStepObs.dataObs, and_self]

/-- A full-depth load with arbitrary contents in the 32 GPR bank, including
arbitrary unused registers. Provide a valid guest mode and the load base. -/
def guestFixture (r : Rv64Gpr → Rv64Word) : rv64SailSig.Val :=
  { pc := 0, meter := 16
    regs := fun
      | .gpr 0 | .gpr 11 => 0
      | .gpr i => r i
      | .vBit => 1
      | _ => 0
    mem := { vsRoot := 0x20000, gRoot := 0x10000, phys := sampleTwoStageMem } }

theorem probe_elimination (r : Rv64Gpr → Rv64Word) :
    let v := guestFixture r
    let code := [Rv64SailInstr.load .ld 10 11 8]
    let lut := buildHoistedTlbLut sv39Spec sv39x4Spec 0x20000 0x10000 sampleTwoStageMem [.load 8]
    ∃ u tr, runRv64SailInstrs code v = some (u,tr) ∧
      runRv64SailInstrs code (withLut v lut) = some (withLut u lut,tr) ∧
      (probeTrace code v).map IsaStepObs.probeCount = [16] ∧
      (probeTrace code (withLut v lut)).map IsaStepObs.probeCount = [1] ∧
      u.regs (.gpr 0) = 0 ∧ u.regs (.gpr 10) = 0xfeedbeef ∧
      ∀ i, i ≠ 10 → u.regs (.gpr i) = v.regs (.gpr i) := by
  intro v code lut
  let u : rv64SailSig.Val :=
    { v with pc := 4, meter := 14, regs := writeGpr v.regs 10 0xfeedbeef }
  let obs : IsaStepObs Rv64Word := { IsaStepObs.silent v.pc with
    memAccesses := [(0x30008,8)], committedCells := 1, stepCycles := 2 }
  have base : readGpr v.regs 11 = 0#64 := rfl
  have mode : accessMode v.regs = .guest true false false false := by
    simp only [accessMode, show v.regs .priv = 0#64 from rfl, show v.regs .vBit = 1#64 from rfl,
      show v.regs .vsstatus = 0#64 from rfl, show v.regs .sstatus = 0#64 from rfl,
      BitVec.getLsbD_zero]
    rfl
  have addr : (0#64 + (8 : BitVec 12).signExtend 64).toNat = 8 := by decide +kernel
  have step : evalStepRegion (rv64SailTable.sem (.load .ld 10 11 8)) v = (.next u,obs) := by
    change evalStepRegion (rv64SailSem (.load .ld 10 11 8)) v = (.next u,obs)
    have ht : rv64SailTranslate v.mem (.guest true false false false) 8 8 =
        some (0x30008, ⟨0x30000,true,true,false⟩) :=
      (show rv64SailTranslate (guestFixture (fun _ => 0)).mem (.guest true false false false) 8 8 =
        some (0x30008, ⟨0x30000,true,true,false⟩) by decide +kernel)
    have word : loadSubwordPhys .ld sampleTwoStageMem 0x30008 = 0xfeedbeef := by decide +kernel
    rw [eval_load]
    dsimp only [Rv64LOp.bytes]
    rw [base, addr, mode, ht]
    have w : loadSubwordPhys .ld v.mem.phys 0x30008 = 0xfeedbeef := word
    simp only [w, ↓reduceIte, show decide (2 ≤ v.meter) = true from rfl]
    rfl
  have run : runRv64SailInstrs code v = some (u,[obs]) := by
    unfold code
    rw [runRv64SailInstrs, step]
    rfl
  have hd : StoresDisjointFromPtes sv39Spec sv39x4Spec 0x20000 0x10000 sampleTwoStageMem
      [.load 8] := by intro _ _ _ _ h; simp at h
  obtain ⟨cached, erase⟩ := rv64Sail_hoist_erases_guest_probes 0x20000 0x10000 sampleTwoStageMem [.load 8] hd code v u [obs]
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩ ⟨fun _ => .head _,fun _ _ _ => trivial⟩ run
  refine ⟨u,[obs],run,cached,?_,?_,rfl,rfl,?_⟩
  · unfold code
    rw [probeTrace,step]
    dsimp only [guestReads, walkReads, probeTrace, List.map, IsaStepObs.probeCount]
    rw [base, addr, mode]
    rw [show v.mem = (guestFixture (fun _ => 0)).mem from rfl,
      show obs.memAccesses.length = 1 from rfl]
    decide +kernel
  · rw [erase]
    unfold code
    rw [probeTrace,step]
    rfl
  · intro i hi
    change (if decide (Rv64SailReg.gpr i = .gpr 10) then 0xfeedbeef else v.regs (.gpr i)) = _
    simp only [decide_eq_true_eq, Rv64SailReg.gpr.injEq, hi, ↓reduceIte]

end Aurora.Mounts.Rv64SailMount
end
