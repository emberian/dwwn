module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lift.MachineTable.Rv64hTable
public import Aurora.Lift.MountTableWeld.Rv64Bytes
public import Aurora.Mounts.Rv64SailMount.TableAndRefinement

/-! # RV64H compact rows as instructions of the Sail mount

Compact table slots `t0` and `t1` are allocated to a3 and sp for this calling
convention. The Core snapshot still uses its original slot IDs 5 and 6.
The mount has a wider addressable register bank, byte-addressable memory,
privilege-sensitive translation, and a separate instruction codec.
-/

set_option autoImplicit false

@[expose] public section
namespace Aurora.Lift.MountTableWeld.Rv64

open Aurora.Mounts.Rv64SailMount Aul4

def gpr : Gpr → Rv64Gpr
  | .a0 => 10
  | .a1 => 11
  | .a2 => 12
  | .t0 => 13
  | .t1 => 2

def csr : Csr → Rv64CsrId
  | .sstatus => .sstatus | .vsstatus => .vsstatus
  | .stvec => .stvec | .sepc => .sepc | .scause => .scause
  | .stval => .stval | .htval => .htval | .vstvec => .vstvec
  | .vsepc => .vsepc | .hstatus => .hstatus

def reg : Rv64hReg → Rv64SailReg
  | .a0 => .gpr 10 | .a1 => .gpr 11 | .a2 => .gpr 12
  | .t0 => .gpr 13 | .t1 => .gpr 2
  | .priv => .priv | .vBit => .vBit
  | .sstatus => .sstatus | .vsstatus => .vsstatus
  | .stvec => .stvec | .sepc => .sepc | .scause => .scause
  | .stval => .stval | .htval => .htval | .vstvec => .vstvec
  | .vsepc => .vsepc | .hstatus => .hstatus

def slot : Rv64SailReg → Option Rv64hReg
  | .gpr 10 => some .a0 | .gpr 11 => some .a1 | .gpr 12 => some .a2
  | .gpr 13 => some .t0 | .gpr 2 => some .t1
  | .priv => some .priv | .vBit => some .vBit
  | .sstatus => some .sstatus | .vsstatus => some .vsstatus
  | .stvec => some .stvec | .sepc => some .sepc | .scause => some .scause
  | .stval => some .stval | .htval => some .htval | .vstvec => some .vstvec
  | .vsepc => some .vsepc | .hstatus => some .hstatus
  | _ => none

theorem slot_reg (r : Rv64hReg) : slot (reg r) = some r := by cases r <;> rfl

private theorem reg_slot (q : Rv64SailReg) (r : Rv64hReg) (h : slot q = some r) :
    q = reg r := by
  unfold slot at h
  split at h <;> cases h <;> rfl

theorem reg_gpr (r : Gpr) : reg r.reg = .gpr (gpr r) := by cases r <;> rfl

theorem reg_csr (c : Csr) : reg c.reg = csrToReg (csr c) := by cases c <;> rfl

theorem gpr_nonzero (r : Gpr) : (gpr r == ⟨0, by decide⟩) = false := by cases r <;> rfl

def embedRegs (r : Rv64hReg → UInt64) (q : Rv64SailReg) : Rv64Word :=
  match slot q with
  | some k => (r k).toBitVec
  | none => 0

def embedMem (m : Rv64hMem) : Rv64SailMem :=
  { vsSpec := m.vsSpec, gSpec := m.gSpec, vsRoot := m.vsRoot, gRoot := m.gRoot,
    phys := m.phys, tlbOpt := m.tlbOpt }

def embed (v : rv64hSig.Val) : rv64SailSig.Val :=
  ⟨BitVec.ofNat 64 v.pc, embedRegs v.regs, embedMem v.mem, v.meter⟩

theorem embed_reg (v : rv64hSig.Val) (r : Rv64hReg) :
    (embed v).regs (reg r) = (v.regs r).toBitVec := by
  simp only [embed, embedRegs, slot_reg]

theorem embed_gpr (v : rv64hSig.Val) (r : Gpr) :
    readGpr (embed v).regs (gpr r) = (v.regs r).toBitVec := by
  cases r <;> rfl

theorem embed_x0 (v : rv64hSig.Val) : (embed v).regs (.gpr 0) = 0#64 := rfl

/-- Every component survives the embedding. Only an out-of-range compact PC
would be truncated by the architectural address sort. -/
def project (v : rv64SailSig.Val) : rv64hSig.Val :=
  { pc := v.pc.toNat, meter := v.meter
    regs := fun r => UInt64.ofBitVec (v.regs (reg r))
    mem := { vsSpec := v.mem.vsSpec, gSpec := v.mem.gSpec, vsRoot := v.mem.vsRoot,
             gRoot := v.mem.gRoot, phys := v.mem.phys, tlbOpt := v.mem.tlbOpt } }

theorem project_embed (v : rv64hSig.Val) (hp : v.pc < 2^64) : project (embed v) = v := by
  have hr : (project (embed v)).regs = v.regs := by
    funext q
    change UInt64.ofBitVec ((embed v).regs (reg q)) = _
    rw [embed_reg]
  have hpc : (project (embed v)).pc = v.pc := Nat.mod_eq_of_lt hp
  change MachineSig.Val.mk (Sig := rv64hSig) (project (embed v)).pc (project (embed v)).regs
    v.mem v.meter = v
  rw [hpc, hr]

theorem embed_injective {v w : rv64hSig.Val} (hv : v.pc < 2^64) (hw : w.pc < 2^64)
    (he : embed v = embed w) : v = w :=
  (project_embed v hv).symm.trans ((congrArg project he).trans (project_embed w hw))

private theorem write_batch (r : Rv64hReg → UInt64) (ws : List (Rv64hReg × UInt64)) :
    embedRegs (updateRegs rv64hSig r ws) =
      updateRegs rv64SailSig (embedRegs r) (ws.map fun p => (reg p.1, p.2.toBitVec)) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨k,x⟩ := w
    funext q
    simp only [List.map, updateRegs, rv64SailSig, decide_eq_true_eq]
    by_cases h : q = reg k
    · subst q
      simp only [embedRegs, slot_reg, ↓reduceIte]
    rw [ite_eq_right h, ← ih]
    unfold embedRegs
    cases hs : slot q with
    | none => rfl
    | some p =>
      have hn : p ≠ k := fun e => h ((reg_slot q p hs).trans (congrArg reg e))
      simp only [rv64hSig, hn, ↓reduceIte]

private theorem write_gpr (r : Rv64hReg → UInt64) (d : Gpr) (x : UInt64) :
    embedRegs (updateRegs rv64hSig r [(d.reg, x)]) =
      writeGpr (embedRegs r) (gpr d) x.toBitVec := by
  rw [write_batch, List.map_cons, List.map_nil, reg_gpr, writeGpr, gpr_nonzero]
  rfl

/-- The compact table exposes PTEs separately. Sail reports the data spans
only, including access widths and their write suffix. -/
def observation (o : IsaStepObs Nat) : IsaStepObs Rv64Word where
  pc := BitVec.ofNat 64 o.pc
  memAccesses := o.memAccesses.map fun p => (BitVec.ofNat 64 p.1, p.2)
  isDoitSafe := o.isDoitSafe
  specCapSafe := o.specCapSafe
  committedCells := o.committedCells
  stepCycles := o.stepCycles
  writeCount := o.writeCount

def instr (pc : Nat) : Rv64hOp → Rv64SailInstr
  | .aluAdd d a b => .rtype .add (gpr d) (gpr a) (gpr b)
  | .aluXor d a b => .rtype .xor (gpr d) (gpr a) (gpr b)
  | .slli d a n => .shiftiop .slli (gpr d) (gpr a) (BitVec.ofNat 6 n)
  | .beq a b n => .branch .beq (gpr a) (gpr b) (BitVec.ofNat 13 n)
  | .loadGuest64 d a n => .load .ld (gpr d) (gpr a) (BitVec.ofNat 12 n)
  | .storeGuest64 a b n => .store .sd (gpr a) (gpr b) (BitVec.ofNat 12 n)
  | .csrrw d c a => .csrrw (gpr d) (gpr a) (csr c)
  | .guestPageFaultTrap bad guest wr =>
    .vsToHsTrap (guestFaultCause wr).toBitVec bad.toBitVec (u64Shr2 guest).toBitVec
  | .sret => .sret
  | .secretBranch z _ => .branch .beq (gpr .a0) 0 ((z.toBitVec - BitVec.ofNat 64 pc).setWidth 13)

/-- Guest translation uses the same policy on both sides. A denied access with
a configured trap vector can enter a handler on Sail and is outside this row. -/
def GuestAccess (v : rv64hSig.Val) (a : Gpr) (n : Nat) (write : Bool) : Prop :=
  let va := (v.regs a + UInt64.ofNat n).toNat
  let size := 2^v.mem.vsSpec.pageOffsetBits
  (BitVec.ofNat 12 n).signExtend 64 = BitVec.ofNat 64 n ∧
  usesGuestPolicy (embed v).mem (accessMode (embed v).regs) = true ∧
  va % size + 8 ≤ size ∧ isCanonicalSv39Vaddr (UInt64.ofNat va) = true ∧
  ∃ pa pt, rv64hTranslateGuest v.mem va = some (pa,pt) ∧
    (if write then pt.permW else pt.permR) = true ∧ Cell pa

def HostSupervisor (v : rv64hSig.Val) : Prop := v.regs .priv = 1 ∧ v.regs .vBit = 0

/-- The trap row in the compact table additionally pushes interrupt bits and
sets GVA. The Sail row preserves these fields. At SRET the compact table pops
SPIE and clears SPP and SPV. The two rows coincide on the indicated bits. -/
def Compatible (v : rv64hSig.Val) : Rv64hOp → Prop
  | .loadGuest64 _ a n => GuestAccess v a n false
  | .storeGuest64 a _ n => GuestAccess v a n true
  | .beq _ _ n =>
    (BitVec.ofNat 13 n).signExtend 64 = BitVec.ofNat 64 n ∧
    aligned4 ((embed v).pc + BitVec.ofNat 64 n) = true
  | .csrrw .. => HostSupervisor v
  | .guestPageFaultTrap .. =>
    let r := v.regs
    (r .vBit = 0 ∨ r .vBit = 1) ∧ (r .priv = 0 ∨ r .priv = 1) ∧
    (r .stvec).toBitVec &&& 3 = 0 ∧ (r .sstatus).toBitVec &&& 0x22 = 0 ∧
    (r .hstatus).toBitVec.getLsbD 6 = true
  | .sret =>
    HostSupervisor v ∧ aligned4 (v.regs .sepc).toBitVec = true ∧
    (v.regs .sstatus).toBitVec &&& 0x122 = 0x22 ∧
    (v.regs .hstatus).toBitVec.getLsbD 7 = false
  | .secretBranch z nz =>
    let pc := (embed v).pc
    nz.toBitVec = pc + 4 ∧ pc + ((z.toBitVec - pc).setWidth 13).signExtend 64 = z.toBitVec ∧
    aligned4 z.toBitVec = true
  | _ => True

/-- A permitted aligned guest access sees the same translation from
an uncached walk or a populated LUT entry. No assumption about either machine's step is needed. -/
theorem translate (v : rv64hSig.Val) (a : Gpr) (n : Nat) (write : Bool)
    (h : GuestAccess v a n write) :
    let va := (v.regs a + UInt64.ofNat n).toNat
    ∃ pa pt, rv64hTranslateGuest v.mem va = some (pa,pt) ∧
      rv64SailTranslate (embed v).mem (accessMode (embed v).regs)
        (readGpr (embed v).regs (gpr a) + (BitVec.ofNat 12 n).signExtend 64).toNat 8 =
        some (pa,pt) ∧ (if write then pt.permW else pt.permR) = true ∧ Cell pa := by
  intro va
  obtain ⟨hn, hm, hs, hc, pa, pt, ht, hr, ha⟩ := h
  refine ⟨pa, pt, ht, ?_, hr, ha⟩
  rw [embed_gpr, hn]
  change rv64SailTranslate (embed v).mem (accessMode (embed v).regs) va 8 = _
  cases mode : accessMode (embed v).regs <;> rw [mode] at hm
  case physical | host => cases hm
  case guest =>
    have span : decide (va % 2^(embed v).mem.vsSpec.pageOffsetBits + 8 >
        2^(embed v).mem.vsSpec.pageOffsetBits) = false := decide_eq_false (Nat.not_lt.mpr hs)
    change isCanonicalSv39Vaddr (UInt64.ofNat va) = true at hc
    dsimp only [rv64SailTranslate]
    rw [span, hc, hm]
    suffices translateGuest (embed v).mem va = rv64hTranslateGuest v.mem va from this.trans ht
    simp only [translateGuest, embed, embedMem, rv64hTranslateGuest]
    cases v.mem.tlbOpt with
    | none => rfl
    | some lut =>
      dsimp only
      cases lookupTlbLut (va / 2^v.mem.vsSpec.pageOffsetBits) lut with
      | none => rfl
      | some entry => cases entry <;> rfl

private def transfer (out : IsaStepOutcome rv64hSig.Val Unit × IsaStepObs Nat) :=
  (out.1.mapState embed, observation out.2)

private def Agree (v : rv64hSig.Val) (op : Rv64hOp) :=
  evalStepRegion (rv64SailSem (instr v.pc op)) (embed v) =
    transfer (evalStepRegion (rv64hSem op) v)

private theorem word (x : UInt64) : BitVec.ofNat 64 x.toNat = x.toBitVec :=
  BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt x.toBitVec.isLt)

private theorem load (v : rv64hSig.Val) (d a : Gpr) (n : Nat)
    (h : GuestAccess v a n false) : Agree v (.loadGuest64 d a n) := by
  obtain ⟨pa,pt,ht,hs,hr,ha⟩ := translate v a n false h
  change pt.permR = true at hr
  rw [Agree, instr, eval_load]
  dsimp only [Rv64LOp.bytes]
  rw [hs]
  simp only [hr, ↓reduceIte, load_cell _ pa ha]
  dsimp only [rv64hSem, evalStepRegion, evalStepRegionAux, rv64hSig, evalTerm]
  rw [ht]
  simp only [hr, ↓reduceIte, evalCommitStores, Nat.zero_add, Nat.add_zero,
    evalTerm, listGetD, List.map]
  dsimp only [embed]
  change (if decide (2 ≤ v.meter) then _ else _) = transfer (if decide (2 ≤ v.meter) then _ else _)
  cases hm : decide (2 ≤ v.meter) <;>
    simp only [transfer, embed, Bool.false_eq_true, ↓reduceIte, IsaStepOutcome.mapState,
      word]
  · rfl
  · rw [write_gpr]
    rfl

private theorem store (v : rv64hSig.Val) (a b : Gpr) (n : Nat)
    (h : GuestAccess v a n true) : Agree v (.storeGuest64 a b n) := by
  obtain ⟨pa,pt,ht,hs,hw,ha⟩ := translate v a n true h
  change pt.permW = true at hw
  rw [Agree, instr, eval_store]
  dsimp only [Rv64SWidth.bytes]
  rw [hs]
  simp only [hw, ↓reduceIte, embed_gpr, store_cell _ pa ha]
  dsimp only [rv64hSem, evalStepRegion, evalStepRegionAux, rv64hSig, evalCommitStores, evalTerm]
  rw [ht]
  simp only [hw, ↓reduceIte, Nat.zero_add]
  dsimp only [embed]
  change (if decide (2 ≤ v.meter) then _ else _) = transfer (if decide (2 ≤ v.meter) then _ else _)
  cases hm : decide (2 ≤ v.meter) <;>
    simp only [transfer, embed, Bool.false_eq_true, ↓reduceIte, IsaStepOutcome.mapState,
      word] <;> rfl

private theorem regs_gpr (r : Rv64hReg → UInt64) (a : Gpr) :
    embedRegs r (.gpr (gpr a)) = (r a).toBitVec := by cases a <;> rfl

private theorem alu (v : rv64hSig.Val) (d a b : Gpr) (n : Nat) :
    Agree v (.aluAdd d a b) ∧ Agree v (.aluXor d a b) ∧ Agree v (.slli d a n) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Agree, instr, rv64SailSem, gprTerm, gprWriteList, gpr_nonzero, Bool.false_eq_true,
      ↓reduceIte, rv64hSem, evalStepRegion, evalStepRegionAux, evalCommitStores, evalTerm,
      Nat.reduceAdd, List.map, rv64hSig, rv64SailSig, id, embed, regs_gpr] <;>
    cases hm : decide (1 ≤ v.meter) <;>
    simp only [transfer, embed, Bool.false_eq_true, ↓reduceIte, IsaStepOutcome.mapState,
      word] <;> first | rfl | rw [write_batch, List.map_cons, List.map_nil, reg_gpr]; rfl

private theorem word_eq (a b : UInt64) :
    (a.toBitVec == b.toBitVec) = decide (a.toNat = b.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, UInt64.toBitVec_inj, UInt64.toNat_inj]

private theorem branch (v : rv64hSig.Val) (a b : Gpr) (n : Nat)
    (h : Compatible v (.beq a b n)) : Agree v (.beq a b n) := by
  obtain ⟨hn, hal⟩ := h
  change aligned4 (BitVec.ofNat 64 v.pc + BitVec.ofNat 64 n) = true at hal
  simp only [Agree, instr, rv64SailSem, gprTerm, gpr_nonzero, Bool.false_eq_true, ↓reduceIte,
    rv64hSem, evalStepRegion, evalStepRegionAux, evalCommitStores, evalTerm, evalPred,
    rv64hSig, rv64SailSig, Rv64BOp.cond, hn, hal, id, Nat.reduceAdd, embed, regs_gpr, word_eq]
  change (if decide ((v.regs a).toNat = (v.regs b).toNat) then _ else _) =
    transfer (if decide ((v.regs a).toNat = (v.regs b).toNat) then _ else _)
  cases heq : decide ((v.regs a).toNat = (v.regs b).toNat) <;>
    cases hm : decide (1 ≤ v.meter) <;>
    simp only [transfer, embed, Bool.false_eq_true, ↓reduceIte,
      IsaStepOutcome.mapState, word] <;> rfl

private theorem branchZero (v : rv64hSig.Val) (z nz : UInt64)
    (h : Compatible v (.secretBranch z nz)) : Agree v (.secretBranch z nz) := by
  obtain ⟨hf, ht, hal⟩ := h
  have htest : ((embed v).regs (.gpr (gpr .a0)) == (0#64)) =
      decide ((v.regs .a0).toNat = 0) := word_eq (v.regs .a0) 0
  change BitVec.ofNat 64 v.pc + ((z.toBitVec - BitVec.ofNat 64 v.pc).setWidth 13).signExtend 64 =
    z.toBitVec at ht
  change nz.toBitVec = BitVec.ofNat 64 v.pc + 4 at hf
  simp only [Agree, instr, rv64SailSem, gprTerm, gpr_nonzero, show
      ((0 : Rv64Gpr) == ⟨0, by decide⟩) = true by rfl, Bool.false_eq_true, ↓reduceIte,
    rv64hSem, evalStepRegion, evalStepRegionAux, evalCommitStores, evalTerm, evalPred,
    rv64hSig, rv64SailSig, Rv64BOp.cond, htest, id, Nat.reduceAdd]
  simp only [embed, ht, hal, ↓reduceIte]
  change (if decide ((v.regs .a0).toNat = 0) then _ else _) =
    transfer (if decide ((v.regs .a0).toNat = 0) then _ else _)
  cases heq : decide ((v.regs .a0).toNat = 0) <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;>
    change (if decide (1 ≤ v.meter) then _ else _) = transfer (if decide (1 ≤ v.meter) then _ else _) <;>
    cases hm : decide (1 ≤ v.meter) <;>
    simp only [transfer, embed, Bool.false_eq_true, ↓reduceIte,
      IsaStepOutcome.mapState, word, hf] <;> rfl

private theorem swap (v : rv64hSig.Val) (d a : Gpr) (c : Csr)
    (h : HostSupervisor v) : Agree v (.csrrw d c a) := by
  obtain ⟨hp, hv⟩ := h
  have hg : embedRegs v.regs .priv = 1#64 := congrArg UInt64.toBitVec hp
  have hh : embedRegs v.regs .vBit = 0#64 := congrArg UInt64.toBitVec hv
  have hc : embedRegs v.regs (csrToReg (csr c)) = (v.regs c).toBitVec := by
    cases c <;> rfl
  simp only [Agree, instr, rv64SailSem, checkedCsrRegion, byFlag, embed,
    rv64hSem, evalStepRegion, evalStepRegionAux, evalTerm, evalPred,
    rv64hSig, rv64SailSig, Rv64BOp.cond, hp, hv, hg, hh,
    show (1#64 == 0) = false by decide, show (0#64 == 1) = false by decide,
    Bool.false_eq_true, ↓reduceIte, csrRegion, gprWriteList, gprTerm, gpr_nonzero,
    evalCommitStores, Nat.reduceAdd, List.map, id, Bool.false_and,
    show (1 : UInt64).toNat = 1 by rfl, show (0 : UInt64).toNat = 0 by rfl,
    decide_true, Bool.true_and]
  cases hm : decide (1 ≤ v.meter) <;>
    simp only [transfer, embed, Bool.false_eq_true, ↓reduceIte,
      IsaStepOutcome.mapState, word] <;> first | rfl |
      rw [write_batch]
      simp only [List.map, reg_gpr, reg_csr]
      rw [← hc, ← regs_gpr v.regs a]
      rfl

private theorem masked (x m v n : Rv64Word) (h : x &&& m = v) (hn : m &&& n = n) :
    x &&& n = v &&& n := by
  rw [← h, BitVec.and_assoc, hn]

private theorem restore (x m v : Rv64Word) (h : x &&& m = v) : x &&& ~~~m ||| v = x := by
  rw [← h, ← BitVec.and_or_distrib_left, BitVec.not_or_self, BitVec.and_allOnes]

private theorem trap_s (x p : UInt64) (hp : p = 0 ∨ p = 1) (h : x.toBitVec &&& 0x22 = 0) :
    (trapStatus x p).toBitVec = setSstatusSpp x.toBitVec p.toBitVec := by
  have h0 : x.toBitVec &&& 2 = 0 := masked _ _ _ 2 h rfl
  have h1 : x.toBitVec &&& 0xfffffffffffffedd#64 = x.toBitVec &&& ~~~0x100#64 := by
    have hx : x.toBitVec &&& ~~~0x22#64 = x.toBitVec := by
      have e := restore _ _ _ h
      change (x.toBitVec &&& ~~~0x22#64) ||| 0#64 = _ at e
      rw [BitVec.or_zero] at e
      exact e
    change x.toBitVec &&& (~~~0x22#64 &&& ~~~0x100#64) = _
    rw [← BitVec.and_assoc, hx]
  have h2 : (x.toBitVec &&& ~~~0x100#64) ^^^ 0x100 = x.toBitVec ||| 0x100 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_or, hi, decide_true, Bool.true_and]
    cases x.toBitVec.getLsbD i <;> cases (0x100#64).getLsbD i <;> rfl
  change (x.toBitVec &&& 0xfffffffffffffedd#64) ^^^
    (((p.toBitVec &&& 1) <<< 8) ^^^ ((x.toBitVec &&& 2) <<< 4)) = _
  rw [h0, h1]
  rcases hp with rfl | rfl
  · exact BitVec.xor_zero
  · exact h2

private theorem trap_h (x v p : UInt64) (hv : v = 0 ∨ v = 1) (hp : p = 0 ∨ p = 1)
    (hg : x.toBitVec.getLsbD 6 = true) :
    (trapHstatus x v p).toBitVec =
      (if v.toBitVec == 1#64 then
        setHstatusSpvp (setHstatusSpv x.toBitVec v.toBitVec) p.toBitVec
       else setHstatusSpv x.toBitVec v.toBitVec) := by
  change (x.toBitVec &&& ~~~(BitVec.twoPow 64 6 ||| BitVec.twoPow 64 7)) ^^^
    (BitVec.twoPow 64 6 ^^^ (((v.toBitVec &&& 1) <<< 7) ^^^
      (((v.toBitVec &&& 1) <<< 8) &&& (x.toBitVec ^^^ (p.toBitVec <<< 8))))) = _
  rcases hv with rfl | rfl <;> rcases hp with rfl | rfl <;>
    simp only [setHstatusSpvp, setHstatusSpv, setBitMask64, hstatusSpvMask, hstatusSpvpMask,
      show ((0 : UInt64).toBitVec == 1#64) = false by rfl,
      show ((1 : UInt64).toBitVec == 1#64) = true by rfl,
      show ((0 : UInt64).toBitVec != 0#64) = false by rfl,
      show ((1 : UInt64).toBitVec != 0#64) = true by rfl, Bool.false_eq_true, ↓reduceIte,
      show ((0 : UInt64).toBitVec &&& 1) <<< 7 = 0#64 by rfl,
      show ((0 : UInt64).toBitVec &&& 1) <<< 8 = 0#64 by rfl,
      show ((1 : UInt64).toBitVec &&& 1) <<< 7 = BitVec.twoPow 64 7 by rfl,
      show ((1 : UInt64).toBitVec &&& 1) <<< 8 = BitVec.twoPow 64 8 by rfl,
      show (0 : UInt64).toBitVec <<< 8 = 0#64 by rfl,
      show (1 : UInt64).toBitVec <<< 8 = BitVec.twoPow 64 8 by rfl,
      show 0x080#64 = BitVec.twoPow 64 7 by rfl,
      show 0x100#64 = BitVec.twoPow 64 8 by rfl] <;>
    apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or,
      BitVec.getLsbD_twoPow, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and] <;>
    by_cases h6 : 6 = i <;> by_cases h7 : 7 = i <;> by_cases h8 : 8 = i <;>
    first | omega | subst i; simp [hg] | simp [h6, h7, h8]

private theorem trap (v : rv64hSig.Val) (bad guest : UInt64) (wr : Bool)
    (h : Compatible v (.guestPageFaultTrap bad guest wr)) :
    Agree v (.guestPageFaultTrap bad guest wr) := by
  obtain ⟨hv,hp,ha,hs,hg⟩ := h
  have ht : (u64And (v.regs .stvec) 0xfffffffffffffffc).toBitVec = (v.regs .stvec).toBitVec := by
    have e := restore _ _ _ ha
    change (v.regs .stvec).toBitVec &&& ~~~3#64 ||| 0#64 = _ at e
    rw [BitVec.or_zero] at e
    exact e
  have hw : embedRegs (updateRegs rv64hSig v.regs
      [(.sepc, UInt64.ofNat v.pc), (.scause, guestFaultCause wr),
       (.stval, bad), (.htval, u64Shr2 guest),
       (.sstatus, trapStatus (v.regs .sstatus) (v.regs .priv)),
       (.hstatus, trapHstatus (v.regs .hstatus) (v.regs .vBit) (v.regs .priv)),
       (.priv, 1), (.vBit, 0)]) =
      updateRegs rv64SailSig (embedRegs v.regs)
      [(.scause, (guestFaultCause wr).toBitVec), (.sepc, BitVec.ofNat 64 v.pc),
       (.stval, bad.toBitVec), (.htval, (u64Shr2 guest).toBitVec),
       (.hstatus, if (v.regs .vBit).toBitVec == 1#64 then
        setHstatusSpvp (setHstatusSpv (v.regs .hstatus).toBitVec (v.regs .vBit).toBitVec)
          (v.regs .priv).toBitVec
        else setHstatusSpv (v.regs .hstatus).toBitVec (v.regs .vBit).toBitVec),
       (.sstatus, setSstatusSpp (v.regs .sstatus).toBitVec (v.regs .priv).toBitVec),
       (.vBit, 0), (.priv, 1)] := by
    rw [write_batch]
    simp only [List.map, trap_s _ _ hp hs, trap_h _ _ _ hv hp hg]
    funext q
    cases q <;> rfl
  simp only [Agree, instr, rv64SailSem, trapRegion, hsTrapRegion, rv64hSem, evalStepRegion,
    evalStepRegionAux, evalCommitStores, embed, Nat.reduceAdd]
  cases hm : decide (1 ≤ v.meter) <;>
    simp only [transfer, embed, Bool.false_eq_true, ↓reduceIte, IsaStepOutcome.mapState]
  · rfl
  · change (IsaStepOutcome.next _ , _) =
      (IsaStepOutcome.next (EnvReq := Unit) (MachineSig.Val.mk (Sig := rv64SailSig)
        (BitVec.ofNat 64 (u64And (v.regs .stvec) 0xfffffffffffffffc).toNat)
        (embedRegs (updateRegs rv64hSig v.regs
          [(.sepc, UInt64.ofNat v.pc), (.scause, guestFaultCause wr), (.stval, bad),
           (.htval, u64Shr2 guest), (.sstatus, trapStatus (v.regs .sstatus) (v.regs .priv)),
           (.hstatus, trapHstatus (v.regs .hstatus) (v.regs .vBit) (v.regs .priv)),
           (.priv, 1), (.vBit, 0)])) (embedMem v.mem) (v.meter-1)), _)
    rw [word, ht, hw]
    rfl

private theorem pop_status (x : UInt64) (h : x.toBitVec &&& 0x122 = 0x22) :
    ((x &&& (0xfffffffffffffedd : UInt64)) ||| (0x20 : UInt64) ||| ((x &&& (0x20 : UInt64)) >>> 4)) = x := by
  have h5 : x &&& 0x20 = 0x20 := UInt64.toBitVec_inj.mp (masked _ _ _ 0x20 h rfl)
  rw [h5]
  apply UInt64.toBitVec_inj.mp
  change x.toBitVec &&& ~~~0x122#64 ||| 0x20#64 ||| 2#64 = x.toBitVec
  rw [BitVec.or_assoc]
  exact restore _ _ _ h

private theorem sret (v : rv64hSig.Val) (h : Compatible v .sret) : Agree v .sret := by
  obtain ⟨⟨hp,hv⟩,ha,hs,hh⟩ := h
  have h8 : ((v.regs .sstatus).toBitVec &&& BitVec.twoPow 64 8) = 0#64 :=
    masked _ _ _ _ hs rfl
  have h8' : (v.regs .sstatus).toBitVec.getLsbD 8 = false := by
    rw [BitVec.and_twoPow] at h8
    split at h8
    · exact absurd h8 (by decide)
    · exact Bool.eq_false_iff.mpr (by assumption)
  have hh0 : ((v.regs .hstatus >>> 7) &&& 1) = 0 := by
    apply UInt64.toBitVec_inj.mp
    change ((v.regs .hstatus).toBitVec >>> 7) &&& BitVec.twoPow 64 0 = 0#64
    rw [BitVec.and_twoPow, BitVec.getLsbD_ushiftRight, Nat.add_zero, hh]
    rfl
  have hh1 : u64And (v.regs .hstatus) 0xffffffffffffff7f = v.regs .hstatus := by
    have h7 : (v.regs .hstatus).toBitVec &&& BitVec.twoPow 64 7 = 0#64 := by
      rw [BitVec.and_twoPow, hh]
      rfl
    have e := restore _ _ _ h7
    rw [BitVec.or_zero] at e
    exact UInt64.toBitVec_inj.mp e
  have h8w : u64And (v.regs .sstatus) 0x100 = 0 := UInt64.toBitVec_inj.mp h8
  have hrg : embedRegs v.regs .priv = 1#64 := congrArg UInt64.toBitVec hp
  have hrv : embedRegs v.regs .vBit = 0#64 := congrArg UInt64.toBitVec hv
  have hal : aligned4 (embedRegs v.regs .sepc) = true := ha
  have hw : embedRegs (updateRegs rv64hSig v.regs
      [(.priv, 0), (.vBit, 0), (.sstatus, v.regs .sstatus), (.hstatus, v.regs .hstatus)]) =
      updateRegs rv64SailSig (embedRegs v.regs)
      [(.vBit, 0), (.priv, 0)] := by
    rw [write_batch]
    funext q
    cases q <;> rfl
  have hs0 : extractSstatusSpp (embedRegs v.regs .sstatus) = 0#64 := by
    change (if (v.regs .sstatus).toBitVec.getLsbD 8 then 1#64 else 0#64) = _
    rw [h8']; rfl
  have hh2 : extractHstatusSpv (embedRegs v.regs .hstatus) = 0#64 := by
    change (if (v.regs .hstatus).toBitVec.getLsbD 7 then 1#64 else 0#64) = _
    rw [hh]; rfl
  simp only [Agree, instr, rv64SailSem, byFlag, embed, rv64hSem, evalStepRegion,
    evalStepRegionAux, evalTerm, evalPred, rv64hSig, rv64SailSig, Rv64BOp.cond,
    hp, hv, hrg, hrv, hal, hs0, hh2, h8w, hh0, hh1, pop_status _ hs,
    show (1#64 == 0) = false by decide, show (0#64 == 1) = false by decide,
    Bool.false_eq_true, ↓reduceIte, evalCommitStores, Nat.reduceAdd, List.map, id,
    show (1 : UInt64).toNat = 1 by rfl, show (0 : UInt64).toNat = 0 by rfl,
    decide_true, Bool.true_and, beq_self_eq_true]
  cases hm : decide (1 ≤ v.meter) <;>
    simp only [transfer, embed, Bool.false_eq_true, ↓reduceIte, IsaStepOutcome.mapState, word]
  · rfl
  · rw [hw]
    rfl

/-- Architectural state and data observations agree on every compatible
decoded step, including insufficient-meter outcomes. -/
theorem step_obs (v : rv64hSig.Val) (op : Rv64hOp) (h : Compatible v op) :
    evalStepRegion (rv64SailTable.sem (instr v.pc op)) (embed v) =
      ((evalStepRegion (rv64hTable.sem op) v).1.mapState embed,
       observation (evalStepRegion (rv64hTable.sem op) v).2) := by
  change Agree v op
  cases op with
  | aluAdd d a b => exact (alu v d a b 0).1
  | aluXor d a b => exact (alu v d a b 0).2.1
  | slli d a n => exact (alu v d a a n).2.2
  | loadGuest64 d a n => exact load v d a n h
  | storeGuest64 a b n => exact store v a b n h
  | beq a b n => exact branch v a b n h
  | csrrw d c a => exact swap v d a c h
  | guestPageFaultTrap bad guest wr => exact trap v bad guest wr h
  | sret => exact sret v h
  | secretBranch z nz => exact branchZero v z nz h

theorem step (v : rv64hSig.Val) (op : Rv64hOp) (h : Compatible v op) :
    (evalStepRegion (rv64SailTable.sem (instr v.pc op)) (embed v)).1 =
      (evalStepRegion (rv64hTable.sem op) v).1.mapState embed :=
  congrArg Prod.fst (step_obs v op h)

/-- Emit the compact image as an immutable Sail ROM. A synthetic trap has
no hardware encoding, so it belongs only to the decoded-step theorem. -/
def rom (code : Nat → Option Rv64hOp) (pc : Rv64Word) : Option UInt32 :=
  (code pc.toNat).map fun op => encodeRv64Word (instr pc.toNat op)

def machine (s : Rv64hState) : Rv64SailState :=
  { pc := (embed s.val).pc, regs := (embed s.val).regs, mem := (embed s.val).mem,
    meter := s.val.meter, code := .rom (rom s.code) }

theorem machine_enc (s : Rv64hState) : rv64SailTable.enc (machine s) = embed s.val := by
  have norm : normRegs (embed s.val).regs = (embed s.val).regs := by
    funext q
    by_cases h : q = .gpr ⟨0, by decide⟩
    · subst q; rfl
    simp only [normRegs, beq_iff_eq, h, ↓reduceIte]
  change MachineSig.Val.mk (Sig := rv64SailSig) _ (normRegs (embed s.val).regs) _ _ = _
  rw [norm]
  rfl

theorem fetch (s : Rv64hState) (op : Rv64hOp) (hf : s.code s.val.pc = some op)
    (hp : s.val.pc < 2^64) (ha : aligned4 (machine s).pc = true)
    (hi : (instr s.val.pc op).Encodable) :
    rv64SailFetch (machine s) = some (instr s.val.pc op) := by
  have he : (machine s).pc.toNat = s.val.pc := Nat.mod_eq_of_lt hp
  rw [rv64SailFetch, ha]
  change (match rom s.code (machine s).pc with
    | some w => decodeRv64Word w | none => none) = _
  rw [rom, he, hf]
  exact decodeRv64Word_encodeRv64Word _ hi

/-- Both certified tables connect to their respective reference machines.
The fetch premises constrain the compact image only. -/
theorem ref_step (s : Rv64hState) (op : Rv64hOp) (hf : s.code s.val.pc = some op)
    (hp : s.val.pc < 2^64) (ha : aligned4 (machine s).pc = true)
    (hi : (instr s.val.pc op).Encodable) (h : Compatible s.val op) :
    (rv64SailRefStep (machine s)).mapState rv64SailEnc =
      ((rv64hRefStep s).mapState Rv64hState.val).mapState embed := by
  have ht := rv64SailTable.sound (machine s) _ (fetch s op hf hp ha hi)
  have hc := rv64hTable.sound s op hf
  rw [machine_enc, step _ _ h] at ht
  change (rv64hRefStep s).mapState Rv64hState.val =
    (evalStepRegion (rv64hTable.sem op) s.val).1 at hc
  rw [← hc] at ht
  exact ht

/-- Exercise both access directions and the two distinct privileged masks.
The guest row has a real LUT entry for a whole doubleword. -/
def guestExample : rv64hSig.Val where
  pc := 0
  regs := fun r => match r with
    | .vBit => 1 | .hstatus => 0x40 | .stvec => 0x80 | _ => 0
  mem := { phys := fun _ => 0xfeedbeef,
           tlbOpt := some [(0, some ⟨0x30000, true, true, false⟩)] }
  meter := 8

def hostExample : rv64hSig.Val :=
  { guestExample with regs := fun r => match r with
      | .priv => 1 | .sstatus => 0x22 | .sepc => 0x84 | _ => 0 }

theorem compatible_witness :
    Cell 0x30008 ∧
    GuestAccess guestExample .a0 8 false ∧ GuestAccess guestExample .a0 8 true ∧
    HostSupervisor hostExample ∧ Compatible hostExample .sret ∧
    Compatible guestExample (.guestPageFaultTrap 8 16 false) ∧
    Compatible guestExample (.secretBranch 12 4) ∧
    Compatible guestExample (.loadGuest64 .t1 .a0 8) ∧
    (instr guestExample.pc (.loadGuest64 .t1 .a0 8)).Encodable := by
  have cell : Cell 0x30008 := ⟨rfl, by decide⟩
  have data (write : Bool) : GuestAccess guestExample .a0 8 write :=
    ⟨rfl, rfl, by decide, rfl, 0x30008, ⟨0x30000,true,true,false⟩, rfl, by cases write <;> rfl, cell⟩
  exact ⟨cell, data false, data true, ⟨rfl,rfl⟩, ⟨⟨rfl,rfl⟩,rfl,rfl,rfl⟩,
    ⟨.inr rfl, .inl rfl, rfl,rfl,rfl⟩, ⟨rfl,rfl,rfl⟩, data false, trivial⟩

/-- The source uses Nat immediates, including multiple names for one XLEN
word. Restrict to canonical representatives for syntactic injectivity. The
simulation itself works for every compatible representative. -/
def Canonical (pc : Nat) : Rv64hOp → Prop
  | .slli _ _ n => n < 64
  | .loadGuest64 _ _ n | .storeGuest64 _ _ n => ((BitVec.ofNat 12 n).signExtend 64).toNat = n
  | .beq _ _ n => ((BitVec.ofNat 13 n).signExtend 64).toNat = n
  | .guestPageFaultTrap _ g _ => (u64Shr2 g <<< 2) = g
  | .secretBranch z nz =>
    let p := BitVec.ofNat 64 pc
    p + ((z.toBitVec - p).setWidth 13).signExtend 64 = z.toBitVec ∧ nz.toBitVec = p + 4
  | _ => True

private def fromGpr (r : Rv64Gpr) : Gpr :=
  match slot (.gpr r) with
  | some .a1 => .a1 | some .a2 => .a2 | some .t0 => .t0 | some .t1 => .t1
  | _ => .a0

private def fromCsr : Rv64CsrId → Csr
  | .vsstatus => .vsstatus | .stvec => .stvec | .sepc => .sepc | .scause => .scause
  | .stval => .stval | .htval => .htval | .vstvec => .vstvec
  | .vsepc => .vsepc | .hstatus => .hstatus | _ => .sstatus

/-- Left inverse on the image only. This is not an instruction validator. -/
private def recover (pc : Nat) : Rv64SailInstr → Rv64hOp
  | .rtype .add d a b => .aluAdd (fromGpr d) (fromGpr a) (fromGpr b)
  | .rtype .xor d a b => .aluXor (fromGpr d) (fromGpr a) (fromGpr b)
  | .shiftiop .slli d a n => .slli (fromGpr d) (fromGpr a) n.toNat
  | .load .ld d a n => .loadGuest64 (fromGpr d) (fromGpr a) (n.signExtend 64).toNat
  | .store .sd a b n => .storeGuest64 (fromGpr a) (fromGpr b) (n.signExtend 64).toNat
  | .branch .beq a b n =>
    let p := BitVec.ofNat 64 pc
    if b == ⟨0, by decide⟩ then
      .secretBranch (UInt64.ofBitVec (p + n.signExtend 64)) (UInt64.ofBitVec (p + 4))
    else .beq (fromGpr a) (fromGpr b) (n.signExtend 64).toNat
  | .csrrw d a c => .csrrw (fromGpr d) (fromCsr c) (fromGpr a)
  | .vsToHsTrap cause bad t =>
    .guestPageFaultTrap (UInt64.ofBitVec bad) (UInt64.ofBitVec t <<< 2) (cause == 23)
  | _ => .sret

private theorem recover_instr (pc : Nat) (op : Rv64hOp) (h : Canonical pc op) :
    recover pc (instr pc op) = op := by
  have eg (r : Gpr) : fromGpr (gpr r) = r := by cases r <;> rfl
  have ec (c : Csr) : fromCsr (csr c) = c := by cases c <;> rfl
  cases op <;> simp only [Canonical] at h <;>
    simp only [instr, recover, eg, ec, gpr_nonzero, Bool.false_eq_true, ↓reduceIte]
  case slli => rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  case loadGuest64 | storeGuest64 | beq => rw [h]
  case guestPageFaultTrap bad g w =>
    change Rv64hOp.guestPageFaultTrap bad (u64Shr2 g <<< 2) _ = _
    rw [h]
    cases w <;> rfl
  case secretBranch z nz =>
    change Rv64hOp.secretBranch (UInt64.ofBitVec (BitVec.ofNat 64 pc +
      ((z.toBitVec - BitVec.ofNat 64 pc).setWidth 13).signExtend 64))
      (UInt64.ofBitVec (BitVec.ofNat 64 pc + 4)) = _
    rw [h.1, ← h.2]

theorem instr_injective (pc : Nat) {x y : Rv64hOp} (hx : Canonical pc x)
    (hy : Canonical pc y) (he : instr pc x = instr pc y) : x = y :=
  (recover_instr pc x hx).symm.trans ((congrArg (recover pc) he).trans (recover_instr pc y hy))

theorem canonical_witness :
    Canonical 0 (.secretBranch 12 4) ∧ Canonical 0 (.slli .t0 .a0 63) :=
  ⟨⟨rfl,rfl⟩, show 63 < 64 by decide⟩

/-- The ROM discharges all single-step hypotheses together. The load
reaches the selected stack register and leaves x0 hardwired. -/
theorem rom_witness :
    ∃ s : Rv64hState, ∃ op : Rv64hOp,
      s.code s.val.pc = some op ∧ s.val.pc < 2^64 ∧ aligned4 (machine s).pc = true ∧
      (instr s.val.pc op).Encodable ∧ Compatible s.val op ∧
      (match (rv64SailRefStep (machine s)).mapState rv64SailEnc with
       | .next u => u.regs (.gpr 2) = 0xfeedbeef ∧ u.regs (.gpr 0) = 0 ∧ u.meter = 6
       | _ => False) := by
  let op := Rv64hOp.loadGuest64 .t1 .a0 8
  let s : Rv64hState := ⟨guestExample, fun _ => some op⟩
  have hd : Compatible s.val op := compatible_witness.2.1
  have he : (instr s.val.pc op).Encodable := trivial
  have hp : s.val.pc < 2^64 := by change 0 < 2^64; decide
  refine ⟨s, op, rfl, hp, rfl, he, hd, ?_⟩
  rw [ref_step s op rfl hp rfl he hd]
  dsimp only [rv64hRefStep, s, op, guestExample]
  exact And.intro rfl (And.intro rfl rfl)

end Aurora.Lift.MountTableWeld.Rv64
end
