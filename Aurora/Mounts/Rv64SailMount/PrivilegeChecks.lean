module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.Rv64SailMount.PageTablesAndExec

/-! # Privilege checks on the RV64 reference machine -/

set_option autoImplicit false
public section
namespace Aurora.Mounts.Rv64SailMount
open Aurora.Lift Aul4

/-- Includes both forms of denial. The page walker can reject a leaf during
translation, and a resolved mapping must independently grant execute access. -/
theorem rv64Sail_fetch_denies_noExec_page (s : Rv64SailState)
    (hu : s.code = .unified) (ha : aligned4 s.pc = true)
    (hx : ∀ pa pt, translateExecAddr s = some (pa, pt) → pt.permX = false) :
    rv64SailFetch s = none ∧ rv64SailRefStep s = pageTrap s .fetch s.pc.toNat 4 := by
  have hw : fetchPhysWord s = none := by
    unfold fetchPhysWord
    cases he : translateExecAddr s with
    | none => rfl
    | some pair =>
      obtain ⟨pa, pt⟩ := pair
      dsimp only
      rw [hx pa pt he]
      rfl
  have hf : rv64SailFetch s = none := by
    unfold rv64SailFetch
    rw [ha, hu, hw]
    rfl
  refine ⟨hf, ?_⟩
  unfold rv64SailRefStep
  rw [hf, ha, hw, show s.unifiedExecMem = true by unfold Rv64SailState.unifiedExecMem; rw [hu]]
  rfl

/-- Access kind affects whether a walk succeeds. If both walks succeed,
they follow the same pointers and return the same effective permissions. -/
private theorem walkOneStage_access_agrees (spec : RadixWalkSpec)
    (mem : PhysMem) (vpn : Nat) :
    ∀ (levels : List Nat) (root : Nat) (d x : PageTranslation),
      (walkOneStageLevels spec spec.pageOffsetBits spec.pteSizeShift mem vpn levels root).1 =
        some d →
      (walkOneStageLevels { spec with access := .fetch } spec.pageOffsetBits spec.pteSizeShift
        mem vpn levels root).1 = some x → d = x
  | [], _, _, _, h, _ => by cases h
  | _ :: _, _, _, _, hd, hx => by
    dsimp only [walkOneStageLevels] at hd hx
    split at hd
    · cases hd
    split at hx
    · cases hx
    split at hd <;> split at hx
    · exact Option.some.inj (hd.symm.trans hx)
    · rename_i hl hr
      exact False.elim (hr hl)
    · rename_i hl hr
      exact False.elim (hl hr)
    · exact walkOneStage_access_agrees _ mem vpn _ _ _ _ hd hx

private theorem oneStage_access_agrees (spec : RadixWalkSpec) (root : Nat)
    (mem : PhysMem) (vpn : Nat) (d x : PageTranslation)
    (hd : (walkOneStagePageTrace spec root mem vpn).1 = some d)
    (hx : (walkOneStagePageTrace { spec with access := .fetch } root mem vpn).1 = some x) :
    d = x := by
  unfold walkOneStagePageTrace at hd hx
  split at hd
  · split at hx
    · exact walkOneStage_access_agrees _ mem vpn _ _ _ _ hd hx
    · cases hx
  · cases hd

/-- A host page that is readable but not executable cannot supply an instruction.
The premise is about the *data* walk, so it remains satisfiable even when
the fetch walk rejects the leaf before returning a translation. -/
theorem rv64Sail_host_readable_nx_traps (s : Rv64SailState)
    (hu : s.code = .unified) (ha : aligned4 s.pc = true)
    (user sum mxr : Bool) (hm : accessMode s.regs = .host user sum mxr)
    (pa : Nat) (pt : PageTranslation)
    (hd : rv64SailTranslate s.mem (.host user sum mxr) s.pc.toNat 4 = some (pa, pt))
    (hnx : pt.permX = false) :
    rv64SailFetch s = none ∧ rv64SailRefStep s = pageTrap s .fetch s.pc.toNat 4 := by
  apply rv64Sail_fetch_denies_noExec_page s hu ha
  intro a x hx
  let spec := { sv39Spec with isUserMode := user, sumBit := sum, mxr }
  let vpn := s.pc.toNat / 4096 % 2^27
  have hdata : (walkOneStagePageTrace spec s.mem.hostRoot s.mem.phys vpn).1 = some pt := by
    dsimp only [rv64SailTranslate] at hd
    split at hd
    · cases hd
    split at hd
    · rename_i q he
      exact he.trans (congrArg some (Prod.mk.inj (Option.some.inj hd)).2)
    · cases hd
  have hexec : (walkOneStagePageTrace { spec with access := .fetch }
      s.mem.hostRoot s.mem.phys vpn).1 = some x := by
    unfold translateExecAddr at hx
    rw [ha, hm] at hx
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hx
    split at hx
    · cases hx
    split at hx
    · rename_i q he
      exact he.trans (congrArg some (Prod.mk.inj (Option.some.inj hx)).2)
    · cases hx
  rw [← oneStage_access_agrees spec _ _ _ _ _ hdata hexec]
  exact hnx

/-- The G walks of VS page-table words use read access in both walks.
Only the final G translation changes access class along with the VS leaf. -/
private theorem walkTwoStage_access_agrees (vs g : RadixWalkSpec)
    (gRoot : Nat) (mem : PhysMem) (vpn : Nat) :
    ∀ (levels : List Nat) (root : Nat) (d x : PageTranslation),
      (walkTwoStageLevels vs g gRoot mem vpn levels root).1 = some d →
      (walkTwoStageLevels { vs with access := .fetch } g gRoot mem vpn levels root).1 =
        some x → d = x
  | [], _, _, _, h, _ => by cases h
  | _ :: _, _, _, _, hd, hx => by
    dsimp only [walkTwoStageLevels] at hd hx
    split at hd
    · cases hd
    rename_i hp
    rw [hp] at hx
    dsimp only at hx
    split at hd
    · cases hd
    rename_i hr
    rw [ite_eq_right hr] at hx
    split at hd
    · cases hd
    split at hx
    · cases hx
    split at hd <;> split at hx
    · split at hd
      · split at hx
        · split at hd
          · cases hd
          split at hx
          · cases hx
          rename_i gp hn _ gq hn'
          have h := oneStage_access_agrees (g.guest vs.access vs.mixedFill) gRoot mem _ gp gq hn hn'
          subst gq
          exact Option.some.inj (hd.symm.trans hx)
        · cases hx
      · cases hd
    · rename_i hl hn
      exact False.elim (hn hl)
    · rename_i hn hl
      exact False.elim (hn hl)
    · exact walkTwoStage_access_agrees _ g gRoot mem vpn _ _ _ _ hd hx

/-- A readable but non-executable combined VS/G mapping is sufficient
to deny fetch, regardless of any separate cached data translation. -/
theorem rv64Sail_guest_readable_nx_traps (s : Rv64SailState)
    (hu : s.code = .unified) (ha : aligned4 s.pc = true)
    (user sum mxr hostMxr : Bool)
    (hm : accessMode s.regs = .guest user sum mxr hostMxr)
    (pa : Nat) (pt : PageTranslation)
    (hd : walkTwoStage
      { sv39Spec with isUserMode := user, sumBit := sum, mxr := mxr || hostMxr }
      { sv39x4Spec with mxr := hostMxr }
      s.mem.vsRoot s.mem.gRoot s.mem.phys s.pc.toNat = some (pa, pt))
    (hnx : pt.permX = false) :
    rv64SailFetch s = none ∧ rv64SailRefStep s = pageTrap s .fetch s.pc.toNat 4 := by
  apply rv64Sail_fetch_denies_noExec_page s hu ha
  intro a x hx
  dsimp only [translateExecAddr] at hx
  rw [ha, hm] at hx
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hx
  dsimp only [walkTwoStage] at hd hx
  split at hd
  · cases hd
  split at hx
  · cases hx
  rename_i d hd' _ e hx'
  dsimp only [walkTwoStagePageTrace] at hd' hx'
  split at hd'
  · split at hx'
    · have h := walkTwoStage_access_agrees _ _ _ _ _ _ _ d e hd' hx'
      rw [← (Prod.mk.inj (Option.some.inj hx)).2, ← h, (Prod.mk.inj (Option.some.inj hd)).2]
      exact hnx
    · cases hx'
  · cases hd'

/-- Misalignment takes priority over either image source and all page checks. -/
theorem rv64Sail_fetch_misaligned_pc_traps (s : Rv64SailState) (h : s.pc.toNat % 4 ≠ 0) :
    rv64SailFetch s = none ∧ rv64SailRefStep s = enterTrap s 0 s.pc faultFetchMisaligned := by
  have ha : aligned4 s.pc = false := by
    cases e : aligned4 s.pc with
    | false => rfl
    | true =>
      have he := congrArg BitVec.toNat (beq_iff_eq.mp e)
      rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero] at he
      exact False.elim (h he)
  have hf : rv64SailFetch s = none := by unfold rv64SailFetch; rw [ha]; rfl
  exact ⟨hf, by unfold rv64SailRefStep; rw [hf, ha]; rfl⟩

/-- Both U and VU can only fault or take a trap to the installed handler.
In particular the prior supervisor return address is never used for SRET. -/
theorem rv64Sail_umode_sret_traps_no_escalation (s : Rv64SailState) (hu : s.regs .priv = 0) :
    rv64SailRefExec s .sret = enterTrap s 2 0 2 ∧
    ∀ t, rv64SailRefExec s .sret = .next t →
      t.pc = vectorBase (s.regs .stvec) ∧ t.regs .scause = 2 ∧ t.regs .sepc = s.pc ∧
      (t.regs .sstatus).getLsbD 8 = false := by
  have ht : rv64SailRefExec s .sret = enterTrap s 2 0 2 := by
    unfold rv64SailRefExec
    rw [hu]
    rfl
  refine ⟨ht, ?_⟩
  intro t h
  rw [ht] at h
  simp only [enterTrap, show delegatePage s.regs 2 = false from rfl, Bool.false_eq_true,
    ↓reduceIte, enterHsAt] at h
  split at h
  · cases h
  split at h
  · cases h
    refine ⟨rfl, rfl, rfl, ?_⟩
    change (setSstatusSpp (s.regs .sstatus) (s.regs .priv)).getLsbD 8 = false
    rw [hu, setSstatusSpp, getBit64_setBitMask_8]
    rfl
  · cases h

theorem rv64Sail_umode_csr_traps (s : Rv64SailState) (rd rs : Rv64Gpr) (csr : Rv64CsrId)
    (hu : s.regs .priv = 0) :
    rv64SailRefExec s (.csrrw rd rs csr) = enterTrap s 2 0 2 ∧
    rv64SailRefExec s (.csrrs rd rs csr) = enterTrap s 2 0 2 := by
  simp only [rv64SailRefExec, checkedCsr, hu, beq_self_eq_true, ↓reduceIte, and_self]

/-- Includes HSTATUS and HGATP, as well as direct access to the VS bank. -/
theorem rv64Sail_vsmode_hcsr_traps_virtual_insn (s : Rv64SailState)
    (rd rs : Rv64Gpr) (csr : Rv64CsrId)
    (hs : s.regs .priv = 1) (hv : s.regs .vBit = 1) (hh : guestCsr csr = none) :
    rv64SailRefExec s (.csrrw rd rs csr) = enterTrap s 22 0 22 ∧
    rv64SailRefExec s (.csrrs rd rs csr) = enterTrap s 22 0 22 := by
  simp only [rv64SailRefExec, checkedCsr, hs, hv, hh, show ((1 : Rv64Word) == 0) = false from rfl,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, and_self]

/-- CSRRS with source x0 copies the old CSR to rd and updates no CSR.
The expression for the new bank contains only the GPR write. -/
theorem rv64Sail_vs_csrrs_zero_read (s : Rv64SailState)
    (rd : Rv64Gpr) (csr aliasReg : Rv64CsrId)
    (hs : s.regs .priv = 1) (hv : s.regs .vBit = 1)
    (halias : guestCsr csr = some aliasReg) (hm : 1 ≤ s.meter) :
    rv64SailRefExec s (.csrrs rd 0 csr) =
      .next { s with
        pc := s.pc + 4
        meter := s.meter - 1
        regs := writeGpr (normRegs s.regs) rd (normRegs s.regs (csrToReg aliasReg)) } := by
  dsimp only [rv64SailRefExec, checkedCsr]
  rw [hs, hv, halias]
  change csrExec s rd 0 true aliasReg = _
  unfold csrExec
  rw [decide_eq_true hm]
  rfl

/-- The guest return path sources both the address and SPP from the VS bank. -/
theorem rv64Sail_vs_sret_stays_virtual (s : Rv64SailState)
    (hs : s.regs .priv = 1) (hv : s.regs .vBit = 1)
    (hvt : (s.regs .hstatus).getLsbD 22 = false)
    (ha : aligned4 (s.regs .vsepc) = true) (hm : 1 ≤ s.meter) :
    ∃ t, rv64SailRefExec s .sret = .next t ∧ t.pc = s.regs .vsepc ∧
      t.regs .priv = extractSstatusSpp (s.regs .vsstatus) ∧ t.regs .vBit = 1 := by
  have ha' : aligned4 (normRegs s.regs .vsepc) = true := ha
  dsimp only [rv64SailRefExec]
  rw [hs, hv, hvt, ha', decide_eq_true hm]
  exact ⟨_, rfl, rfl, rfl, hv⟩

/-- An unmapped or unreadable host load, or a machine-mode load past the top of
the address space, traps precisely with its effective address in stval. No GPR or memory write occurs before the transfer. -/
theorem rv64Sail_load_page_fault_enters_hs_trap (s : Rv64SailState)
    (op : Rv64LOp) (rd rs : Rv64Gpr) (imm : BitVec 12)
    (hv : s.regs .vBit = 0) (hm : 1 ≤ s.meter) (ht : vectorBase (s.regs .stvec) ≠ 0)
    (hf : ∀ pa pt, rv64SailTranslate s.mem (accessMode (normRegs s.regs))
      (readGpr (normRegs s.regs) rs + imm.signExtend 64).toNat op.bytes = some (pa, pt) →
      pt.permR = false) :
    ∃ t, rv64SailRefExec s (.load op rd rs imm) = .next t ∧
      t.pc = vectorBase (s.regs .stvec) ∧ t.regs .priv = 1 ∧ t.regs .vBit = 0 ∧
      t.regs .scause = (if s.regs .priv = 3 then 5 else 13) ∧ t.regs .sepc = s.pc ∧
      t.regs .stval = readGpr (normRegs s.regs) rs + imm.signExtend 64 ∧
      t.mem = s.mem ∧ ∀ i, t.regs (.gpr i) = normRegs s.regs (.gpr i) := by
  let va := readGpr (normRegs s.regs) rs + imm.signExtend 64
  have hstep : rv64SailRefExec s (.load op rd rs imm) = pageTrap s .load va.toNat op.bytes := by
    dsimp only [rv64SailRefExec]
    cases he : rv64SailTranslate s.mem (accessMode (normRegs s.regs)) va.toNat op.bytes with
    | none => rfl
    | some pair =>
      obtain ⟨pa, pt⟩ := pair
      dsimp only
      rw [hf pa pt he]
      rfl
  have hg : gStageFault s.mem (accessMode (normRegs s.regs)) .load va.toNat op.bytes = false := by
    unfold accessMode
    split
    · rfl
    · rw [show normRegs s.regs .vBit = 0 from hv]
      rfl
  have hd (c : Nat) : delegatePage s.regs c = false := by
    unfold delegatePage; rw [hv]; simp
  have hc : accessCause (accessMode (normRegs s.regs)) .load false =
      if s.regs .priv = 3 then 5 else 13 := by
    have hp : normRegs s.regs .priv = s.regs .priv := rfl
    have hb : normRegs s.regs .vBit = 0 := hv
    unfold accessMode
    rw [hp, hb]
    by_cases h : s.regs .priv = 3
    · rw [h]; rfl
    · rw [show (s.regs .priv == 3#64) = false from beq_eq_false_iff_ne.mpr h, ite_eq_right h]
      rfl
  have hbase : (vectorBase (s.regs .stvec) == 0) = false := by
    exact beq_eq_false_iff_ne.mpr ht
  rw [hstep, pageTrap]
  dsimp only
  rw [hg, hc, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  simp only [enterTrap, hd, hbase, Bool.false_eq_true, ↓reduceIte, enterHsAt, decide_eq_true hm]
  refine ⟨_, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, fun _ => rfl⟩
  by_cases h : s.regs .priv = 3
  · simp only [h, ↓reduceIte]; rfl
  · simp only [h, ↓reduceIte]; rfl

/-- Guest VA 4 maps to the upper half of the word at PA 0x30000. An ECALL
in the low half makes an erroneous aligned 64-bit fetch observable. The
normal data LUT deliberately contains a permissive entry for this VPN. -/
@[expose] def guestExecFixture (vsLeaf gLeaf : UInt64) : Rv64SailState where
  pc := 4
  regs := fun r => match r with
    | .vBit => 1
    | .stvec => 0x81
    | .vstvec => 0x101
    | _ => 0
  mem := {
    vsRoot := 0x20000, gRoot := 0x10000
    phys := writeMem (writeMem (writeMem sampleTwoStageMem 0x22000 vsLeaf)
      0x15180 gLeaf) 0x30000 0x02a0051300000073
    tlbOpt := some [(0, some ⟨0x30000, true, true, true⟩)] }
  meter := 4

/-- Both leaves are execute-only. The three implicit G-stage reads of VS
page-table words still succeed through non-executable data mappings. -/
theorem rv64Sail_guest_execute_only_witness :
    let s := guestExecFixture 0xc059 0xc059
    translateExecAddr s = some (0x30004, ⟨0x30000, false, false, true⟩) ∧
    rv64SailFetch s = some (.itype .addi 10 0 42) ∧
    ∃ t, rv64SailRefStep s = .next t ∧ t.pc = 8 ∧ t.regs (.gpr 10) = 42 ∧ t.meter = 3 := by
  exact ⟨rfl, rfl, _, rfl, rfl, rfl, rfl⟩

/-- Clearing X independently at VS or G selects instruction page fault 12
or guest instruction page fault 20. No data LUT can bypass either check. -/
theorem rv64Sail_guest_fetch_nx_witness :
    let a := guestExecFixture 0xc053 0xc059
    let b := guestExecFixture 0xc059 0xc053
    rv64SailFetch a = none ∧ rv64SailFetch b = none ∧
    ∃ x y, rv64SailRefStep a = .next x ∧ rv64SailRefStep b = .next y ∧
      x.pc = 0x80 ∧ x.regs .scause = 12 ∧ x.regs .stval = 4 ∧ x.regs .sepc = 4 ∧
      y.pc = 0x80 ∧ y.regs .scause = 20 ∧ y.regs .stval = 4 ∧ y.regs .sepc = 4 := by
  exact ⟨rfl, rfl, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Delegate a VS fault back to the guest. Even with the G-stage fault bit
set in hedeleg, failed G translation still routes to HS. -/
theorem rv64Sail_guest_fetch_delegation_witness :
    let delegate := fun (s : Rv64SailState) =>
      { s with regs := writeRegRaw s.regs .hedeleg 0x101000 }
    let a := delegate (guestExecFixture 0xc053 0xc059)
    let b := delegate (guestExecFixture 0xc059 0xc053)
    ∃ x y, rv64SailRefStep a = .next x ∧ rv64SailRefStep b = .next y ∧
      x.pc = 0x100 ∧ x.regs .vBit = 1 ∧ x.regs .vscause = 12 ∧
      x.regs .vstval = 4 ∧ x.regs .vsepc = 4 ∧ x.regs .scause = 0 ∧
      y.pc = 0x80 ∧ y.regs .vBit = 0 ∧ y.regs .scause = 20 ∧ y.regs .stval = 4 := by
  exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The supervisor CSR address space aliases only the virtual bank.
Attempts to access HSTATUS and HGATP take the virtual instruction trap. -/
theorem rv64Sail_vs_csr_witness :
    let s : Rv64SailState := {
      pc := 12, meter := 3, mem := { phys := fun _ => 0 }
      regs := fun r => match r with
        | .vBit | .priv => 1
        | .sscratch => 10
        | .vsscratch => 20
        | .gpr 5 => 30
        | .stvec => 0x80
        | _ => 0 }
    ∃ t a b, rv64SailRefExec s (.csrrw 5 5 .sscratch) = .next t ∧
      t.regs (.gpr 5) = 20 ∧ t.regs .vsscratch = 30 ∧ t.regs .sscratch = 10 ∧
      rv64SailRefExec s (.csrrs 5 0 .hstatus) = .next a ∧ a.regs .scause = 22 ∧
      rv64SailRefExec s (.csrrw 5 5 .hgatp) = .next b ∧ b.regs .scause = 22 ∧
      b.regs .hgatp = 0 ∧ b.regs (.gpr 5) = 30 ∧ b.pc = 0x80 := by
  exact ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A 1 GiB host superpage is readable and contains an ADDI instruction at
the requested address. Fetch still takes the page fault and clears mode bits
on the trap target. A misaligned PC instead yields cause zero. -/
theorem rv64Sail_host_fetch_witness :
    let s : Rv64SailState := {
      pc := 4, meter := 3
      regs := fun r => match r with
        | .priv => 1
        | .stvec => 0x81
        | _ => 0
      mem := { hostRoot := 4096
               phys := fun a => if a = 4096 then 0x43 else 0x02a0051300000073 } }
    let mis := { s with pc := 6 }
    rv64SailFetch s = none ∧ rv64SailFetch mis = none ∧
    ∃ x y, rv64SailRefStep s = .next x ∧ rv64SailRefStep mis = .next y ∧
      x.pc = 0x80 ∧ x.regs .scause = 12 ∧ x.regs .stval = 4 ∧
      y.pc = 0x80 ∧ y.regs .scause = 0 ∧ y.regs .stval = 6 := by
  exact ⟨rfl, rfl, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Fault classification follows the failing stage of an uncached guest walk.
All four cases record the guest VA rather than the translated frame. -/
theorem rv64Sail_guest_data_faults_witness :
    let run := fun (vs g : UInt64) (op : Rv64SailInstr) =>
      let s := guestExecFixture vs g
      match rv64SailRefExec { s with mem := { s.mem with tlbOpt := none } } op with
      | .next t => some (t.regs .scause, t.regs .stval, t.regs .sepc, t.pc)
      | _ => none
    run 0xc059 0xc0d7 (.load .ld 1 0 32) = some (13, 32, 4, 0x80) ∧
    run 0xc0d7 0xc059 (.load .ld 1 0 32) = some (21, 32, 4, 0x80) ∧
    run 0xc053 0xc0d7 (.store .sd 0 1 32) = some (15, 32, 4, 0x80) ∧
    run 0xc0d7 0xc053 (.store .sd 0 1 32) = some (23, 32, 4, 0x80) ∧
    -- Denial at VS precedes any G translation of the final data address.
    run 0xc059 0xc059 (.load .ld 1 0 32) = some (13, 32, 4, 0x80) ∧
    run 0xc053 0xc053 (.store .sd 0 1 32) = some (15, 32, 4, 0x80) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- With a supervisor return PC and SPP both primed, VU SRET still only
enters the handler. In VS mode it instead selects VSEPC and VSSTATUS.SPP. -/
theorem rv64Sail_guest_return_witness :
    let s : Rv64SailState := {
      pc := 12, meter := 2, mem := { phys := fun _ => 0 }
      regs := fun r => match r with
        | .vBit => 1
        | .stvec => 0x80
        | .sepc => 0x40
        | .sstatus => 0x100
        | .vsepc => 0x20
        | _ => 0 }
    let vs := { s with regs := writeRegRaw s.regs .priv 1 }
    ∃ a b, rv64SailRefExec s .sret = .next a ∧ a.pc = 0x80 ∧ a.regs .scause = 2 ∧
      a.regs .sepc = 12 ∧ (a.regs .sstatus).getLsbD 8 = false ∧
      rv64SailRefExec vs .sret = .next b ∧ b.pc = 0x20 ∧ b.regs .priv = 0 ∧ b.regs .vBit = 1 := by
  exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Aurora.Mounts.Rv64SailMount
end
