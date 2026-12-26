module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.Rv64SailMount.IsaCodec
public import Aurora.Lift.MachineTable.Step
public import Aul4.Translation
public import Aurora.Prelude.Overlay

/-! # RV64 privilege, virtual memory, architectural traps and reference execution -/

set_option autoImplicit false

@[expose] public section
namespace Aurora.Mounts.Rv64SailMount
open Aurora.Lift Aul4

/-! ## 3. `Sv39 × Sv39x4` Two-Stage Memory Subsystem & Sub-Word Load/Store Helpers -/

/-- RV64IM+H memory subsystem welded directly to `Aul4.walkTwoStage Aul4.sv39Spec Aul4.sv39x4Spec`
(`tlbOpt = none`: full 15-read walk per access; `tlbOpt = some lut`: 1-lookup `Aul4.lookupTlbLut`). -/
structure Rv64SailMem where
  vsSpec : RadixWalkSpec := sv39Spec
  gSpec  : RadixWalkSpec := sv39x4Spec
  hostRoot : Nat := 0
  vsRoot : Nat := 0
  gRoot  : Nat := 0
  phys   : PhysMem
  tlbOpt : Option TlbLut := none

/-- Only the virtualized modes consult the guest LUT. The host has its own Sv39 root. -/
inductive Rv64AccessMode where
  | guest (user sum mxr hostMxr : Bool)
  | host (user sum mxr : Bool)
  | physical
  deriving DecidableEq, Repr

/-- Data translation depends on the entry privilege, SUM and MXR. Host MXR
also enables reads of executable pages in both stages of a guest walk. -/
def accessMode (regs : Rv64SailReg → Rv64Word) : Rv64AccessMode :=
  if regs .priv == 3#64 then .physical
  else if regs .vBit == 1#64 then
    .guest (regs .priv == 0) ((regs .vsstatus).getLsbD 18)
      ((regs .vsstatus).getLsbD 19) ((regs .sstatus).getLsbD 19)
  else .host (regs .priv == 0) ((regs .sstatus).getLsbD 18) ((regs .sstatus).getLsbD 19)

/-- A VPN-only LUT is scoped to the policies with which it was filled. -/
def usesGuestPolicy (m : Rv64SailMem) : Rv64AccessMode → Bool
  | .guest user sum mxr hostMxr =>
    m.vsSpec.isUserMode == user && (user || m.vsSpec.sumBit == sum) &&
      m.vsSpec.mxr == (mxr || hostMxr) && m.gSpec.mxr == hostMxr
  | _ => false

def translateGuest (m : Rv64SailMem) (va : Nat) : Option (Nat × PageTranslation) :=
  match m.tlbOpt with
  | none => walkTwoStage m.vsSpec.dataPolicy m.gSpec m.vsRoot m.gRoot m.phys va
  | some lut =>
    let size := 2 ^ m.vsSpec.pageOffsetBits
    match lookupTlbLut (va / size) lut with
    | some (some pt) => some (pt.physPageBase + va % size, pt)
    | _ => none

/-- Validate the entire translated span before reading or committing any byte.
The physical mode has no page boundary, but an access whose bytes would run past
the top of the 64-bit address space is refused instead of wrapping to zero. -/
def rv64SailTranslate (m : Rv64SailMem) (mode : Rv64AccessMode) (va bytes : Nat) :
    Option (Nat × PageTranslation) :=
  match mode with
  | .physical =>
    if va + bytes ≤ 2^64 then some (va, ⟨va - va % 4096, true, true, true⟩) else none
  | .host user sum mxr =>
    if va % 4096 + bytes > 4096 || !isCanonicalSv39Vaddr (UInt64.ofNat va) then none
    else
      let spec := { sv39Spec with isUserMode := user, sumBit := sum, mxr }
      match (walkOneStagePageTrace spec m.hostRoot m.phys (va / 4096 % 2^27)).1 with
      | some pt => some (pt.physPageBase + va % 4096, pt)
      | none => none
  | .guest user sum mxr hostMxr =>
    let size := 2 ^ m.vsSpec.pageOffsetBits
    if va % size + bytes > size || !isCanonicalSv39Vaddr (UInt64.ofNat va) then none
    else if usesGuestPolicy m mode then translateGuest m va
    else
      walkTwoStage { m.vsSpec.dataPolicy with isUserMode := user, sumBit := sum, mxr := mxr || hostMxr }
        { m.gSpec with mxr := hostMxr } m.vsRoot m.gRoot m.phys va

/-- A readable, non-executable page must remain readable even if the last
request on the input specification was an instruction fetch. Check the
policy-mismatch fallback as well as both cached and uncached paths. -/
theorem guest_data_ignores_previous_fetch :
    let vs := { sv39Spec with access := .fetch }
    let m : Rv64SailMem := { vsSpec := vs, vsRoot := 0x20000, gRoot := 0x10000,
                             phys := sampleTwoStageMem }
    let lut := buildHoistedTlbLut vs sv39x4Spec m.vsRoot m.gRoot m.phys [.load 8]
    let read := fun mem mxr =>
      (rv64SailTranslate mem (.guest true false mxr false) 8 8).map Prod.fst
    read m false = some 0x30008 ∧ read { m with tlbOpt := some lut } false = some 0x30008 ∧
      read { m with tlbOpt := some lut } true = some 0x30008 := by decide

/-- The physical backing store is indexed by aligned byte addresses, including PTEs. -/
def physBase (a : Nat) : Nat := (a % 2^64 / 8) * 8

def readPhysBytes (mem : PhysMem) (a : Nat) : Nat → Rv64Word
  | 0 => 0
  | n + 1 =>
    let byte := (mem (physBase a)).toBitVec.extractLsb' (8 * (a % 8)) 8
    byte.setWidth 64 ||| (readPhysBytes mem (a + 1) n <<< 8)

def writePhysBytes (mem : PhysMem) (a : Nat) (val : Rv64Word) : Nat → PhysMem
  | 0 => mem
  | n + 1 =>
    let shift := 8 * (a % 8)
    let old := (mem (physBase a)).toBitVec
    let word := (old &&& ~~~(0xff#64 <<< shift)) ||| ((val &&& 0xff#64) <<< shift)
    writePhysBytes (writeMem mem (physBase a) (UInt64.ofBitVec word)) (a + 1) (val >>> 8) n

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

def loadSubwordPhys (lop : Rv64LOp) (phys : PhysMem) (paddr : Nat) : Rv64Word :=
  let raw := readPhysBytes phys paddr lop.bytes
  match lop with
  | .lb => (raw.setWidth 8).signExtend 64
  | .lh => (raw.setWidth 16).signExtend 64
  | .lw => (raw.setWidth 32).signExtend 64
  | .ld | .lbu | .lhu | .lwu => raw

def storeSubwordPhys (width : Rv64SWidth) (phys : PhysMem) (paddr : Nat)
    (val : Rv64Word) : PhysMem :=
  writePhysBytes phys paddr val width.bytes

/-- Both backing words, the adjacent bytes and the loaded result are observable. -/
theorem rv64Sail_misaligned_ld_sd_roundtrip :
    let mem := storeSubwordPhys .sd (fun _ => 0x1122334455667788) 0x1004 0xdeadbeef_cafebabe#64
    mem 0x1000 = 0xcafebabe55667788 ∧ mem 0x1008 = 0x11223344deadbeef ∧
    loadSubwordPhys .ld mem 0x1004 = 0xdeadbeef_cafebabe#64 := by
  decide

/-! ## 4. `Rv64SailState`, `rv64SailMachine`, `rv64SailSig`, & Certified `rv64SailTable` -/

/-- Architectural fault codes for RV64IM+H. -/
def faultJumpMisaligned : Nat := 20
def faultIllegalInstr   : Nat := 21
def faultFetchMisaligned : Nat := 22

/-- A legacy image is an explicitly selected, immutable ROM. A unified machine
has no side image, including when translation or instruction decoding fails. -/
inductive Rv64ExecImage where
  | unified
  | rom (lookup : Rv64Word → Option UInt32)

instance : Coe (Rv64Word → Option UInt32) Rv64ExecImage := ⟨.rom⟩

instance : CoeFun Rv64ExecImage (fun _ => Rv64Word → Option UInt32) where
  coe img := match img with
  | .unified => fun _ => none
  | .rom f => f

structure Rv64SailState where
  pc    : Rv64Word
  regs  : Rv64SailReg → Rv64Word
  mem   : Rv64SailMem
  code  : Rv64ExecImage := .unified
  meter : Nat

def Rv64SailState.unifiedExecMem (s : Rv64SailState) : Bool :=
  match s.code with | .unified => true | .rom _ => false

/-- The data LUT may describe a different access policy. Fetch always does
a fresh walk, with X at the leaf of both stages, R for implicit VS PTE
accesses, and no SUM override for fetching from a U page in S mode. -/
def translateExecAddr (s : Rv64SailState) : Option (Nat × PageTranslation) :=
  let va := s.pc.toNat
  if !aligned4 s.pc then none else
  match accessMode s.regs with
  | .physical => some (va, ⟨va - va % 4096, true, true, true⟩)
  | .host user sum mxr =>
    if !isCanonicalSv39Vaddr (UInt64.ofNat va) then none else
    let spec := { sv39Spec with isUserMode := user, sumBit := sum, mxr, access := .fetch }
    match (walkOneStagePageTrace spec s.mem.hostRoot s.mem.phys (va / 4096 % 2^27)).1 with
    | some pt => some (pt.physPageBase + va % 4096, pt)
    | none => none
  | .guest user sum mxr hostMxr =>
    walkTwoStage { sv39Spec with isUserMode := user, sumBit := sum, mxr := mxr || hostMxr, access := .fetch }
      { sv39x4Spec with mxr := hostMxr } s.mem.vsRoot s.mem.gRoot s.mem.phys va

/-- Distinguish a failing G translation (including a VS page-table read)
from invalid VS leaves. This diagnostic is evaluated only on a failed access.
The actual G walk and leaf checks use the same Aul4 policy as translation. -/
def gStageFaultLevels (vs g : RadixWalkSpec) (root : Nat) (mem : PhysMem) (vpn : Nat) :
    List Nat → Nat → Bool
  | [], _ => false
  | w :: rest, table =>
    let bits := sumLevelBits rest
    let pte := table + (vpn / 2^bits % 2^w) * 2^vs.pteSizeShift
    let size := 2^g.pageOffsetBits
    match (walkOneStagePageTrace (g.guest .load) root mem (pte / size)).1 with
    | none => true
    | some gp =>
      let p := DecodedPte.decodeAt vs rest (mem (gp.physPageBase + pte % size))
      if !gp.permR then true else if !p.isWellFormed then false else
      if p.isLeaf then
        let gpa := (p.ppn + vpn % 2^bits) * 2^vs.pageOffsetBits
        p.ppn % 2^bits == 0 &&
          (walkOneStagePageTrace (g.guest vs.access) root mem (gpa / size)).1.isNone
      else gStageFaultLevels (vs.descend p) g root mem vpn rest (p.ppn * 2^vs.pageOffsetBits)

def gStageFault (m : Rv64SailMem) (mode : Rv64AccessMode) (kind : PageAccess)
    (va n : Nat) : Bool :=
  match mode with
  | .guest user sum mxr hmxr =>
    let vs := { (if kind == .fetch then sv39Spec else m.vsSpec) with
      isUserMode := user, sumBit := sum, mxr := mxr || hmxr, access := kind }
    let g := { (if kind == .fetch then sv39x4Spec else m.gSpec) with mxr := hmxr }
    let size := 2^vs.pageOffsetBits
    vs.rootFits m.vsRoot && isCanonicalSv39Vaddr (UInt64.ofNat va) && va % size + n ≤ size &&
      gStageFaultLevels vs g m.gRoot m.phys (va / size) vs.levelBits m.vsRoot
  | _ => false

def pageCause (kind : PageAccess) (guestFault : Bool) : Nat :=
  (match kind with | .fetch => 12 | .load => 13 | .store => 15) + if guestFault then 8 else 0

/-- Cause of a refused data access. Without translation there is no page to
blame, so the refusal is an access fault. -/
def accessCause (mode : Rv64AccessMode) (kind : PageAccess) (guestFault : Bool) : Nat :=
  match mode with
  | .physical => match kind with | .fetch => 1 | .load => 5 | .store => 7
  | _ => pageCause kind guestFault

def fetchPhysWord (s : Rv64SailState) : Option UInt32 :=
  match translateExecAddr s with
  | some (pa, pt) =>
    if pt.permX then some (UInt32.ofBitVec (lo32 (readPhysBytes s.mem.phys pa 4))) else none
  | none => none

def rv64SailFetch (s : Rv64SailState) : Option Rv64SailInstr :=
  if aligned4 s.pc then
    match s.code with
    | .unified => (fetchPhysWord s).bind decodeRv64Word
    | .rom lookup =>
      match lookup s.pc with
      | some w => decodeRv64Word w
      | none => none
  else none

def ecallCause (vBit priv : Rv64Word) : Rv64Word :=
  if priv == 3 then 11 else if priv == 0 then 8 else if vBit == 1 then 10 else 9

/-- Trap into HS. SPVP changes only on a trap from a virtualized mode. -/
def enterHsAt (s : Rv64SailState) (cause tval htval target : Rv64Word) :
    IsaStepOutcome Rv64SailState Unit :=
  let r := normRegs s.regs
  if decide (1 ≤ s.meter) then
    let h := setHstatusSpv (r .hstatus) (r .vBit)
    let h' := if r .vBit == 1#64 then setHstatusSpvp h (r .priv) else h
    let r := writeRegRaw (writeRegRaw r .priv 1#64) .vBit 0#64
    let r := writeRegRaw r .sstatus (setSstatusSpp (r .sstatus) (s.regs .priv))
    let r := writeRegRaw (writeRegRaw r .hstatus h') .htval htval
    let r := writeRegRaw (writeRegRaw (writeRegRaw r .stval tval) .sepc s.pc) .scause cause
    .next { s with pc := target, regs := r, meter := s.meter - 1 }
  else .fault faultOutOfMeter

def enterHs (s : Rv64SailState) (cause tval htval : Rv64Word) :
    IsaStepOutcome Rv64SailState Unit :=
  enterHsAt s cause tval htval (s.regs .stvec)

def vectorBase (v : Rv64Word) : Rv64Word := v &&& (~~~3#64)

def delegatePage (r : Rv64SailReg → Rv64Word) (cause : Nat) : Bool :=
  (cause == 12 || cause == 13 || cause == 15) && r .vBit == 1 && (r .hedeleg).getLsbD cause

/-- Synchronous traps use the address bits of the selected vector. A zero
base denotes an uninstalled handler. Only VS-stage page faults are delegable
here, never G-stage faults or a virtual-instruction exception. -/
def enterTrap (s : Rv64SailState) (cause : Nat) (tval : Rv64Word) (fallback : Nat) :
    IsaStepOutcome Rv64SailState Unit :=
  if delegatePage s.regs cause then
    let target := vectorBase (s.regs .vstvec)
    if target == 0 then .fault fallback else
    if decide (1 ≤ s.meter) then
      let r := writeRegRaw (normRegs s.regs) .priv 1
      let r := writeRegRaw r .vsstatus (setSstatusSpp (s.regs .vsstatus) (s.regs .priv))
      let r := writeRegRaw (writeRegRaw (writeRegRaw r .vstval tval) .vsepc s.pc)
        .vscause (BitVec.ofNat 64 cause)
      .next { s with pc := target, regs := r, meter := s.meter - 1 }
    else .fault faultOutOfMeter
  else
    let target := vectorBase (s.regs .stvec)
    if target == 0 then .fault fallback
    else enterHsAt s (BitVec.ofNat 64 cause) tval 0 target

def pageTrap (s : Rv64SailState) (kind : PageAccess) (va n : Nat) :
    IsaStepOutcome Rv64SailState Unit :=
  let mode := accessMode (normRegs s.regs)
  enterTrap s (accessCause mode kind (gStageFault s.mem mode kind va n))
    (BitVec.ofNat 64 va) faultMemAccess

/-- The encoded supervisor bank is a VS alias while V=1. Direct access to
the VS bank and H CSRs is restricted to host supervisor or machine mode. -/
def guestCsr : Rv64CsrId → Option Rv64CsrId
  | .sstatus => some .vsstatus
  | .stvec => some .vstvec
  | .sscratch => some .vsscratch
  | .sepc => some .vsepc
  | .scause => some .vscause
  | .stval => some .vstval
  | _ => none

def csrExec (s : Rv64SailState) (rd rs : Rv64Gpr) (setBits : Bool) (csr : Rv64CsrId) :
    IsaStepOutcome Rv64SailState Unit :=
  if decide (1 ≤ s.meter) then
    let r := normRegs s.regs
    let target := csrToReg csr
    let old := r target
    let src := readGpr r rs
    let r := if setBits && rs == 0 then r
             else writeRegRaw r target (if setBits then old ||| src else src)
    .next { s with pc := s.pc + 4, regs := writeGpr r rd old, meter := s.meter - 1 }
  else .fault faultOutOfMeter

def checkedCsr (s : Rv64SailState) (rd rs : Rv64Gpr) (setBits : Bool) (csr : Rv64CsrId) :
    IsaStepOutcome Rv64SailState Unit :=
  if s.regs .priv == 0 then enterTrap s 2 0 2
  else if s.regs .vBit == 1 then
    match guestCsr csr with
    | none => enterTrap s 22 0 22
    | some guest => csrExec s rd rs setBits guest
  else csrExec s rd rs setBits csr

/-- Authoritative reference step for `Rv64SailState` matching `RvLift.Isa.Sem` + H-extension CSRs. -/
def rv64SailRefExec (s : Rv64SailState) (instr : Rv64SailInstr) :
    IsaStepOutcome Rv64SailState Unit :=
  let regs0 := normRegs s.regs
  match instr with
  | .rtype op rd rs1 rs2 =>
    if decide (1 ≤ s.meter) then
      let v := op.eval (readGpr regs0 rs1) (readGpr regs0 rs2)
      .next { s with pc := s.pc + 4#64, regs := writeGpr regs0 rd v, meter := s.meter - 1 }
    else .fault faultOutOfMeter
  | .itype op rd rs1 imm =>
    if decide (1 ≤ s.meter) then
      let v := op.eval (readGpr regs0 rs1) imm
      .next { s with pc := s.pc + 4#64, regs := writeGpr regs0 rd v, meter := s.meter - 1 }
    else .fault faultOutOfMeter
  | .shiftiop op rd rs1 sh =>
    if decide (1 ≤ s.meter) then
      let v := op.eval (readGpr regs0 rs1) sh
      .next { s with pc := s.pc + 4#64, regs := writeGpr regs0 rd v, meter := s.meter - 1 }
    else .fault faultOutOfMeter
  | .rtypew op rd rs1 rs2 =>
    if decide (1 ≤ s.meter) then
      let v := op.eval (readGpr regs0 rs1) (readGpr regs0 rs2)
      .next { s with pc := s.pc + 4#64, regs := writeGpr regs0 rd v, meter := s.meter - 1 }
    else .fault faultOutOfMeter
  | .shiftiwop op rd rs1 sh =>
    if decide (1 ≤ s.meter) then
      let v := op.evalW (readGpr regs0 rs1) sh
      .next { s with pc := s.pc + 4#64, regs := writeGpr regs0 rd v, meter := s.meter - 1 }
    else .fault faultOutOfMeter
  | .addiw rd rs1 imm =>
    if decide (1 ≤ s.meter) then
      let v := addiwEval (readGpr regs0 rs1) imm
      .next { s with pc := s.pc + 4#64, regs := writeGpr regs0 rd v, meter := s.meter - 1 }
    else .fault faultOutOfMeter
  | .utype op rd imm =>
    if decide (1 ≤ s.meter) then
      let v := match op with | .lui => uimm imm | .auipc => s.pc + uimm imm
      .next { s with pc := s.pc + 4#64, regs := writeGpr regs0 rd v, meter := s.meter - 1 }
    else .fault faultOutOfMeter
  | .mul op rd rs1 rs2 =>
    if decide (1 ≤ s.meter) then
      let v := op.eval (readGpr regs0 rs1) (readGpr regs0 rs2)
      .next { s with pc := s.pc + 4#64, regs := writeGpr regs0 rd v, meter := s.meter - 1 }
    else .fault faultOutOfMeter
  | .mulw op rd rs1 rs2 =>
    if decide (1 ≤ s.meter) then
      let v := op.eval (readGpr regs0 rs1) (readGpr regs0 rs2)
      .next { s with pc := s.pc + 4#64, regs := writeGpr regs0 rd v, meter := s.meter - 1 }
    else .fault faultOutOfMeter
  | .load lop rd rs1 imm =>
    let vaddr := (readGpr regs0 rs1 + imm.signExtend 64).toNat
    match rv64SailTranslate s.mem (accessMode regs0) vaddr lop.bytes with
    | none => pageTrap s .load vaddr lop.bytes
    | some (paddr, pt) =>
      if pt.permR then
        if decide (2 ≤ s.meter) then
          let loaded := loadSubwordPhys lop s.mem.phys paddr
          .next { s with pc := s.pc + 4#64, regs := writeGpr regs0 rd loaded, meter := s.meter - 2 }
        else .fault faultOutOfMeter
      else pageTrap s .load vaddr lop.bytes
  | .store width rs1 rs2 imm =>
    let vaddr := (readGpr regs0 rs1 + imm.signExtend 64).toNat
    match rv64SailTranslate s.mem (accessMode regs0) vaddr width.bytes with
    | none => pageTrap s .store vaddr width.bytes
    | some (paddr, pt) =>
      if pt.permW then
        if decide (2 ≤ s.meter) then
          let phys' := storeSubwordPhys width s.mem.phys paddr (readGpr regs0 rs2)
          .next { s with pc := s.pc + 4#64, regs := regs0,
                         mem := { s.mem with phys := phys' }, meter := s.meter - 2 }
        else .fault faultOutOfMeter
      else pageTrap s .store vaddr width.bytes
  | .branch op rs1 rs2 imm =>
    let taken := op.cond (readGpr regs0 rs1) (readGpr regs0 rs2)
    let tgt := s.pc + imm.signExtend 64
    if taken then
      if aligned4 tgt then
        if decide (1 ≤ s.meter) then
          .next { s with pc := tgt, regs := regs0, meter := s.meter - 1 }
        else .fault faultOutOfMeter
      else
        if decide (1 ≤ s.meter) then .fault faultJumpMisaligned else .fault faultOutOfMeter
    else
      if decide (1 ≤ s.meter) then
        .next { s with pc := s.pc + 4#64, regs := regs0, meter := s.meter - 1 }
      else .fault faultOutOfMeter
  | .jal rd imm =>
    let tgt := s.pc + imm.signExtend 64
    if aligned4 tgt then
      if decide (1 ≤ s.meter) then
        .next { s with pc := tgt, regs := writeGpr regs0 rd (s.pc + 4#64), meter := s.meter - 1 }
      else .fault faultOutOfMeter
    else
      if decide (1 ≤ s.meter) then .fault faultJumpMisaligned else .fault faultOutOfMeter
  | .jalr rd rs1 imm =>
    let tgt := (readGpr regs0 rs1 + imm.signExtend 64) &&& (~~~1#64)
    if aligned4 tgt then
      if decide (1 ≤ s.meter) then
        .next { s with pc := tgt, regs := writeGpr regs0 rd (s.pc + 4#64), meter := s.meter - 1 }
      else .fault faultOutOfMeter
    else
      if decide (1 ≤ s.meter) then .fault faultJumpMisaligned else .fault faultOutOfMeter
  | .csrrw rd rs1 csr => checkedCsr s rd rs1 false csr
  | .csrrs rd rs1 csr => checkedCsr s rd rs1 true csr
  | .ecall => enterHs s (ecallCause (regs0 .vBit) (regs0 .priv)) 0 0
  | .vsToHsTrap cause tval htval => enterHs s cause tval htval
  | .sret =>
    if s.regs .priv == 0 then enterTrap s 2 0 2 else
    if s.regs .vBit == 1 then
      if (s.regs .hstatus).getLsbD 22 then enterTrap s 22 0 22 else
      if aligned4 (regs0 .vsepc) then
        if decide (1 ≤ s.meter) then
          let r := writeRegRaw regs0 .priv (extractSstatusSpp (regs0 .vsstatus))
          .next { s with pc := regs0 .vsepc, regs := r, meter := s.meter - 1 }
        else .fault faultOutOfMeter
      else if decide (1 ≤ s.meter) then .fault faultJumpMisaligned else .fault faultOutOfMeter
    else
      let tgt := regs0 .sepc
      if aligned4 tgt then
        if decide (1 ≤ s.meter) then
          let vNext := extractHstatusSpv (regs0 .hstatus)
          let pNext := extractSstatusSpp (regs0 .sstatus)
          let regs' := writeRegRaw (writeRegRaw regs0 .priv pNext) .vBit vNext
          .next { s with pc := tgt, regs := regs', meter := s.meter - 1 }
        else .fault faultOutOfMeter
      else
        if decide (1 ≤ s.meter) then .fault faultJumpMisaligned else .fault faultOutOfMeter
  | .fence =>
    if decide (1 ≤ s.meter) then
      .next { s with pc := s.pc + 4#64, regs := regs0, meter := s.meter - 1 }
    else .fault faultOutOfMeter

def rv64SailRefStep (s : Rv64SailState) : IsaStepOutcome Rv64SailState Unit :=
  match rv64SailFetch s with
  | none =>
    if !aligned4 s.pc then enterTrap s 0 s.pc faultFetchMisaligned
    else if s.unifiedExecMem && (fetchPhysWord s).isNone then pageTrap s .fetch s.pc.toNat 4
    else enterTrap s 2 0 faultIllegalInstr
  | some instr => rv64SailRefExec s instr

/-- Authoritative `Aurora.Lift.Machine` instance for `Sail` `RV64IM+H`. -/
abbrev rv64SailMachine : Aurora.Lift.Machine where
  State  := Rv64SailState
  Op     := Rv64SailInstr
  EnvReq := Unit
  fetch  := rv64SailFetch
  step   := rv64SailRefStep

/-! ## Multi-step execution -/

/-- Take up to `fuel` steps of the reference machine and keep the outcome that stopped it. -/
def rv64SailRun : Nat → Rv64SailState → IsaStepOutcome Rv64SailState Unit
  | 0, s => .next s
  | n + 1, s =>
    match rv64SailRefStep s with
    | .next t => rv64SailRun n t
    | out => out

/-- The generic machine loop succeeds exactly when the run is still going. -/
theorem rv64SailRun_next_iff (n : Nat) (s t : Rv64SailState) :
    rv64SailRun n s = .next t ↔ runMachineSteps rv64SailMachine n s = some t := by
  induction n generalizing s with
  | zero => exact ⟨fun h => congrArg some (IsaStepOutcome.next.inj h),
      fun h => congrArg IsaStepOutcome.next (Option.some.inj h)⟩
  | succ n ih =>
    rw [rv64SailRun, runMachineSteps]
    rw [show rv64SailMachine.step s = rv64SailRefStep s from rfl]
    cases rv64SailRefStep s with
    | next u => exact ih u
    | _ => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩

/-! ### The run over a register bank and dirty doublewords

Each step is the reference step on a state whose register file is a view of a
50-entry vector and whose memory is a view of an ordered map over the memory
at entry. The closures a step adds are then read back into both. -/

private def regIndex : Rv64SailReg → Fin 50
  | .gpr r => ⟨r.val, Nat.lt_of_lt_of_le r.isLt (by decide)⟩
  | .priv => 32 | .vBit => 33 | .sstatus => 34 | .hstatus => 35 | .vsstatus => 36
  | .stvec => 37 | .sepc => 38 | .scause => 39 | .stval => 40 | .sscratch => 41
  | .vsscratch => 42 | .vscause => 43 | .vstval => 44 | .hgatp => 45 | .hedeleg => 46
  | .htval => 47 | .vstvec => 48 | .vsepc => 49

private def regAt (i : Fin 50) : Rv64SailReg :=
  if h : i.val < 32 then .gpr ⟨i.val, h⟩ else
  match i.val with
  | 32 => .priv | 33 => .vBit | 34 => .sstatus | 35 => .hstatus | 36 => .vsstatus
  | 37 => .stvec | 38 => .sepc | 39 => .scause | 40 => .stval | 41 => .sscratch
  | 42 => .vsscratch | 43 => .vscause | 44 => .vstval | 45 => .hgatp | 46 => .hedeleg
  | 47 => .htval | 48 => .vstvec | _ => .vsepc

private theorem regAt_index (q : Rv64SailReg) : regAt (regIndex q) = q := by
  cases q with
  | gpr r => exact dite_eq_left r.isLt
  | _ => rfl

private theorem regIndex_inj {p q : Rv64SailReg} (h : (regIndex p).val = (regIndex q).val) :
    p = q := by
  rw [← regAt_index p, ← regAt_index q, Fin.ext h]

private abbrev RegBank := Vector Rv64Word 50

namespace RegBank

private def view (b : RegBank) : Rv64SailReg → Rv64Word := fun q => b[(regIndex q).val]

private def read (regs : Rv64SailReg → Rv64Word) : RegBank := Vector.ofFn fun i => regs (regAt i)

private theorem view_read (regs : Rv64SailReg → Rv64Word) : view (read regs) = regs := by
  funext q
  rw [view, read, Vector.getElem_ofFn, regAt_index]

private def write (b : RegBank) (q : Rv64SailReg) (v : Rv64Word) : RegBank :=
  b.set (regIndex q).val v (regIndex q).isLt

private theorem view_write (b : RegBank) (q : Rv64SailReg) (v : Rv64Word) :
    view (write b q v) = fun p => if p = q then v else view b p := by
  funext p
  rw [view, write, Vector.getElem_set]
  by_cases h : p = q
  · rw [ite_eq_left (congrArg (fun q => (regIndex q).val) h.symm), ite_eq_left h]
  · rw [ite_eq_right (fun e => h (regIndex_inj e).symm), ite_eq_right h, view]

private def normal (b : RegBank) : RegBank := write b (.gpr 0) 0

private theorem view_normal (b : RegBank) : view (normal b) = normRegs (view b) := by
  rw [normal, view_write]
  funext q
  simp only [normRegs, beq_iff_eq]
  rfl

/-- Normalize `x0` and write one general register, ignoring a write to `x0`. -/
private def writeBack (b : RegBank) (rd : Rv64Gpr) (v : Rv64Word) : RegBank :=
  if rd == ⟨0, by decide⟩ then normal b else write (normal b) (.gpr rd) v

private theorem view_writeBack (b : RegBank) (rd : Rv64Gpr) (v : Rv64Word) :
    view (writeBack b rd v) = writeGpr (normRegs (view b)) rd v := by
  unfold writeBack writeGpr
  split
  · exact view_normal b
  · rw [view_write, view_normal]
    funext q
    simp only [decide_eq_true_eq]

end RegBank

/-- Instructions that write one general register and cannot trap. -/
private def soleDest : Rv64SailInstr → Option Rv64Gpr
  | .rtype _ rd _ _ | .itype _ rd _ _ | .shiftiop _ rd _ _ | .rtypew _ rd _ _
  | .shiftiwop _ rd _ _ | .addiw rd _ _ | .utype _ rd _ | .mul _ rd _ _ | .mulw _ rd _ _
  | .jal rd _ | .jalr rd _ _ => some rd
  | _ => none

private def bankAfter (b : RegBank) (i : Rv64SailInstr) (regs : Rv64SailReg → Rv64Word) : RegBank :=
  match soleDest i with
  | some rd => b.writeBack rd (regs (.gpr rd))
  | none => .read regs

private theorem writeGpr_readback (r : Rv64SailReg → Rv64Word) (rd : Rv64Gpr) (v : Rv64Word) :
    writeGpr r rd (writeGpr r rd v (.gpr rd)) = writeGpr r rd v := by
  unfold writeGpr
  split
  · rfl
  · simp only [decide_true, ↓reduceIte]

private theorem bankAfter_view (b : RegBank) (i : Rv64SailInstr) (s t : Rv64SailState)
    (hb : b.view = s.regs) (h : rv64SailRefExec s i = .next t) :
    (bankAfter b i t.regs).view = t.regs := by
  unfold bankAfter
  cases hd : soleDest i with
  | none => exact RegBank.view_read _
  | some rd =>
    have form : ∃ v, t.regs = writeGpr (normRegs s.regs) rd v := by
      cases i <;> cases hd
      all_goals
        simp only [rv64SailRefExec] at h
        repeat' split at h
        all_goals first
          | contradiction
          | (cases h; exact ⟨_, rfl⟩)
    obtain ⟨v, e⟩ := form
    dsimp only
    rw [RegBank.view_writeBack, hb, e, writeGpr_readback]

private theorem enterHsAt_mem {s t : Rv64SailState} {c v h g : Rv64Word}
    (e : enterHsAt s c v h g = .next t) : t.mem = s.mem := by
  unfold enterHsAt at e
  dsimp only at e
  split at e <;> cases e
  rfl

private theorem enterTrap_mem {s t : Rv64SailState} {c : Nat} {v : Rv64Word} {k : Nat}
    (e : enterTrap s c v k = .next t) : t.mem = s.mem := by
  unfold enterTrap at e
  dsimp only at e
  repeat' split at e
  all_goals first
    | contradiction
    | exact enterHsAt_mem e
    | (cases e; rfl)

private theorem checkedCsr_mem {s t : Rv64SailState} {rd rs : Rv64Gpr} {b : Bool} {c : Rv64CsrId}
    (e : checkedCsr s rd rs b c = .next t) : t.mem = s.mem := by
  unfold checkedCsr csrExec at e
  dsimp only at e
  repeat' split at e
  all_goals first
    | contradiction
    | exact enterTrap_mem e
    | (cases e; rfl)

/-- The width, address and value of a store that translates, is permitted and is paid for. -/
private def storeTarget (s : Rv64SailState) : Rv64SailInstr → Option (Rv64SWidth × Nat × Rv64Word)
  | .store w rs1 rs2 imm =>
    let regs := normRegs s.regs
    let vaddr := (readGpr regs rs1 + imm.signExtend 64).toNat
    match rv64SailTranslate s.mem (accessMode regs) vaddr w.bytes with
    | some (paddr, pt) =>
      if pt.permW && decide (2 ≤ s.meter) then some (w, paddr, readGpr regs rs2) else none
    | none => none
  | _ => none

private theorem exec_storeTarget {s : Rv64SailState} {i : Rv64SailInstr} {w : Rv64SWidth}
    {pa : Nat} {v : Rv64Word} (h : storeTarget s i = some (w, pa, v)) :
    rv64SailRefExec s i = .next { s with
      pc := s.pc + 4#64, regs := normRegs s.regs
      mem := { s.mem with phys := storeSubwordPhys w s.mem.phys pa v }, meter := s.meter - 2 } := by
  cases i <;> simp only [storeTarget] at h <;> first | contradiction | skip
  simp only [rv64SailRefExec]
  split at h
  · rename_i tr
    split at h
    · rename_i ok
      rw [Bool.and_eq_true] at ok
      cases h
      rw [tr]
      simp only [ok.1, ok.2, ↓reduceIte]
    · contradiction
  · contradiction

/-- Only a completed store changes memory. -/
private theorem exec_mem {s t : Rv64SailState} {i : Rv64SailInstr}
    (hi : storeTarget s i = none) (h : rv64SailRefExec s i = .next t) : t.mem = s.mem := by
  cases i
  case store w a b c =>
    simp only [rv64SailRefExec] at h
    simp only [storeTarget] at hi
    split at h
    · exact enterTrap_mem h
    · rename_i tr
      rw [tr] at hi
      split at h
      · rename_i perm
        split at h
        · rename_i paid
          simp only [perm, paid, Bool.and_self, ↓reduceIte] at hi
          contradiction
        · contradiction
      · exact enterTrap_mem h
  all_goals
    simp only [rv64SailRefExec] at h
    first
      | exact checkedCsr_mem h
      | exact enterHsAt_mem h
      | (repeat' split at h
         all_goals first
           | contradiction
           | exact enterTrap_mem h
           | (cases h; rfl))

private theorem fetchTrap_mem {s t : Rv64SailState} (hf : rv64SailFetch s = none)
    (h : rv64SailRefStep s = .next t) : t.mem = s.mem := by
  unfold rv64SailRefStep at h
  rw [hf] at h
  dsimp only at h
  repeat' split at h
  all_goals exact enterTrap_mem h

/-- The doublewords holding the first and last of `n` consecutive bytes, `1 ≤ n ≤ 8`. -/
private def touchedCells (a n : Nat) : List Nat :=
  let lo := physBase a
  let hi := physBase (a + n - 1)
  if lo = hi then [lo] else [lo, hi]

private theorem touchedCells_other (a n q : Nat) (hn : n ≤ 8) (h : q ∉ touchedCells a n)
    (i : Nat) (hi : i < n) : physBase (a + i) ≠ q := by
  have ends : q ≠ physBase a ∧ q ≠ physBase (a + n - 1) := by
    unfold touchedCells at h
    dsimp only at h
    split at h
    · rename_i e
      rw [← e]
      exact ⟨fun c => h (c ▸ List.mem_singleton_self _), fun c => h (c ▸ List.mem_singleton_self _)⟩
    · exact ⟨fun c => h (c ▸ List.mem_cons_self),
        fun c => h (c ▸ List.mem_cons_of_mem _ (List.mem_singleton_self _))⟩
  unfold physBase at ends ⊢
  omega

open Aurora.Prelude in
private def storeCells (d : Overlay Nat UInt64) (w : Rv64SWidth) (phys : PhysMem) (pa : Nat)
    (v : Rv64Word) : Overlay Nat UInt64 :=
  d.refresh (storeSubwordPhys w phys pa v) (touchedCells pa w.bytes)

open Aurora.Prelude in
private theorem storeCells_view (d : Overlay Nat UInt64) (base : PhysMem) (w : Rv64SWidth)
    (pa : Nat) (v : Rv64Word) :
    (storeCells d w (d.view base) pa v).view base = storeSubwordPhys w (d.view base) pa v :=
  Overlay.view_refresh _ _ _ _ fun q hq => writePhysBytes_other q w.bytes _ pa v
    (touchedCells_other pa w.bytes q (by cases w <;> decide) hq)

open Aurora.Prelude in
private def runBanked (base : PhysMem) : Nat → Overlay Nat UInt64 → RegBank → Rv64SailState →
    IsaStepOutcome Rv64SailState Unit
  | 0, _, _, s => .next s
  | n + 1, d, b, s =>
    match rv64SailFetch s with
    | none =>
      match rv64SailRefStep s with
      | .next t =>
        let b' := RegBank.read t.regs
        runBanked base n d b' { t with regs := b'.view }
      | out => out
    | some i =>
      match storeTarget s i with
      | some (w, paddr, v) =>
        let b' := b.normal
        let d' := storeCells d w s.mem.phys paddr v
        runBanked base n d' b' { s with
          pc := s.pc + 4#64, regs := b'.view
          mem := { s.mem with phys := d'.view base }, meter := s.meter - 2 }
      | none =>
        match rv64SailRefExec s i with
        | .next t =>
          let b' := bankAfter b i t.regs
          runBanked base n d b' { t with regs := b'.view }
        | out => out

open Aurora.Prelude in
private theorem runBanked_eq (base : PhysMem) (n : Nat) (d : Overlay Nat UInt64) (b : RegBank)
    (s : Rv64SailState) (hb : b.view = s.regs) (hd : d.view base = s.mem.phys) :
    runBanked base n d b s = rv64SailRun n s := by
  induction n generalizing d b s with
  | zero => rfl
  | succ n ih =>
    rw [runBanked, rv64SailRun]
    cases hf : rv64SailFetch s with
    | none =>
      dsimp only
      cases h : rv64SailRefStep s with
      | next t =>
        dsimp only
        rw [RegBank.view_read]
        exact ih d _ t (RegBank.view_read _) (by rw [fetchTrap_mem hf h, hd])
      | _ => rfl
    | some i =>
      have step : rv64SailRefStep s = rv64SailRefExec s i := by rw [rv64SailRefStep, hf]
      rw [step]
      dsimp only
      cases ht : storeTarget s i with
      | some target =>
        obtain ⟨w, pa, v⟩ := target
        dsimp only
        have hr : b.normal.view = normRegs s.regs := by rw [RegBank.view_normal, hb]
        have hm : (storeCells d w s.mem.phys pa v).view base =
            storeSubwordPhys w s.mem.phys pa v := by rw [← hd]; exact storeCells_view d base w pa v
        rw [exec_storeTarget ht, hr, hm]
        exact ih _ _ _ hr hm
      | none =>
        dsimp only
        cases h : rv64SailRefExec s i with
        | next t =>
          dsimp only
          have hr := bankAfter_view b i s t hb h
          rw [hr]
          exact ih d _ t hr (by rw [exec_mem ht h, hd])
        | _ => rfl

/-- The run over a 50-register vector and an ordered map of dirty doublewords. -/
@[no_expose] def rv64SailRunFast (n : Nat) (s : Rv64SailState) : IsaStepOutcome Rv64SailState Unit :=
  let b := RegBank.read s.regs
  runBanked s.mem.phys n ∅ b { s with regs := b.view }

@[csimp] theorem rv64SailRun_csimp : @rv64SailRun = @rv64SailRunFast := by
  funext n s
  unfold rv64SailRunFast
  dsimp only
  rw [RegBank.view_read]
  exact (runBanked_eq _ n ∅ _ s (RegBank.view_read _) (Aurora.Prelude.Overlay.view_empty _)).symm

theorem rv64Sail_ecall_cause_by_mode (s : Rv64SailState) (h : 1 ≤ s.meter) :
    decodeRv64Word 0x73 = some .ecall ∧
    match rv64SailRefExec s .ecall with
    | .next t =>
      (s.regs .priv = 0 → t.regs .scause = 8) ∧
      (s.regs .priv = 1 → s.regs .vBit = 0 → t.regs .scause = 9) ∧
      (s.regs .priv = 1 → s.regs .vBit = 1 → t.regs .scause = 10) ∧
      (s.regs .priv = 3 → t.regs .scause = 11)
    | _ => False := by
  refine ⟨rfl, ?_⟩
  simp only [rv64SailRefExec, enterHs, enterHsAt, decide_eq_true h, ↓reduceIte]
  change (s.regs .priv = 0 → ecallCause (s.regs .vBit) (s.regs .priv) = 8) ∧
    (s.regs .priv = 1 → s.regs .vBit = 0 → ecallCause (s.regs .vBit) (s.regs .priv) = 9) ∧
    (s.regs .priv = 1 → s.regs .vBit = 1 → ecallCause (s.regs .vBit) (s.regs .priv) = 10) ∧
    (s.regs .priv = 3 → ecallCause (s.regs .vBit) (s.regs .priv) = 11)
  exact ⟨fun hp => by rw [hp]; rfl, fun hp hv => by rw [hp, hv]; rfl,
    fun hp hv => by rw [hp, hv]; rfl, fun hp => by rw [hp]; rfl⟩

theorem rv64Sail_vs_to_hs_trap_preserves_vsstatus (s : Rv64SailState)
    (cause tval htval : Rv64Word) (h : 1 ≤ s.meter) (hv : s.regs .vBit = 1#64) :
    match rv64SailRefExec s (.vsToHsTrap cause tval htval) with
    | .next t =>
      t.regs .vsstatus = s.regs .vsstatus ∧ accessMode t.regs = .host false ((t.regs .sstatus).getLsbD 18)
        ((t.regs .sstatus).getLsbD 19) ∧
      (t.regs .hstatus).getLsbD 7 = true ∧
      (t.regs .hstatus).getLsbD 8 = (s.regs .priv != 0#64) ∧
      (t.regs .sstatus).getLsbD 8 = (s.regs .priv != 0#64)
    | _ => False := by
  simp only [rv64SailRefExec, enterHs, enterHsAt, decide_eq_true h, ↓reduceIte]
  refine ⟨rfl, rfl, ?_⟩
  let hs := setHstatusSpv (s.regs .hstatus) (s.regs .vBit)
  let hs' := if s.regs .vBit == 1#64 then setHstatusSpvp hs (s.regs .priv) else hs
  change hs'.getLsbD 7 = true ∧ hs'.getLsbD 8 = _ ∧
    (setSstatusSpp (s.regs .sstatus) (s.regs .priv)).getLsbD 8 = _
  simp only [hs', hs, hv, beq_self_eq_true, ↓reduceIte, setHstatusSpvp, setHstatusSpv,
    getBit64_setBitMask_8_preserves_7, getBit64_setBitMask_7]
  exact ⟨rfl, getBit64_setBitMask_8 _ _, getBit64_setBitMask_8 _ _⟩

/-- **`VS → HS` Trap Entry + `SRET` Round-Trip Theorem (`vsToHsTrap_then_sret_roundtrip`):**
Entering `HS` mode via `vsToHsTrap` from a virtualized guest (`vBit ∈ {0, 1}`, `priv ∈ {0, 1}`,
4-byte-aligned `pc` and `stvec`) saves `vBit`/`priv`/`pc` into `hstatus.SPV`/`sstatus.SPP`/`sepc`,
switches to host supervisor (`vBit = 0`, `priv = 1`, `pc = stvec`), and executing `sret` restores
the exact pre-trap `vBit`, `priv`, and `pc`! -/
theorem vsToHsTrap_then_sret_roundtrip (s : Rv64SailState) (cause tval htval : Rv64Word)
    (hPcAl : aligned4 s.pc = true)
    (hVBit : s.regs .vBit = 0#64 ∨ s.regs .vBit = 1#64)
    (hPriv : s.regs .priv = 0#64 ∨ s.regs .priv = 1#64)
    (hMeter : 2 ≤ s.meter) :
    match rv64SailRefExec s (.vsToHsTrap cause tval htval) with
    | .next sTrap =>
      sTrap.pc = s.regs .stvec ∧
      sTrap.regs .vBit = 0#64 ∧
      sTrap.regs .priv = 1#64 ∧
      sTrap.regs .scause = cause ∧
      sTrap.regs .sepc = s.pc ∧
      sTrap.regs .stval = tval ∧
      sTrap.regs .htval = htval ∧
      sTrap.regs .vsstatus = s.regs .vsstatus ∧
      match rv64SailRefExec sTrap .sret with
      | .next sRet =>
        sRet.pc = s.pc ∧
        sRet.regs .vBit = s.regs .vBit ∧
        sRet.regs .priv = s.regs .priv
      | _ => False
    | _ => False := by
  have hM1 : decide (1 ≤ s.meter) = true := decide_eq_true (by omega)
  have hM2 : decide (1 ≤ s.meter - 1) = true := decide_eq_true (by omega)
  dsimp only [rv64SailRefExec, enterHs, enterHsAt]
  rw [hM1]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  let hs := setHstatusSpv (s.regs .hstatus) (s.regs .vBit)
  let hs' := if s.regs .vBit == 1#64 then setHstatusSpvp hs (s.regs .priv) else hs
  have hv : extractHstatusSpv hs' = s.regs .vBit := by
    rcases hVBit with hv | hv <;>
      simp only [hs', hs, hv, extractHstatusSpv, getBit64, setHstatusSpvp, setHstatusSpv,
        beq_self_eq_true, show (0#64 == 1#64) = false by decide, Bool.false_eq_true, ↓reduceIte,
        getBit64_setBitMask_8_preserves_7, getBit64_setBitMask_7] <;> rfl
  have hp : extractSstatusSpp (setSstatusSpp (s.regs .sstatus) (s.regs .priv)) = s.regs .priv := by
    unfold extractSstatusSpp getBit64 setSstatusSpp
    rw [getBit64_setBitMask_8]
    rcases hPriv with hp | hp <;> rw [hp] <;> rfl
  change (match (if aligned4 s.pc then
              if decide (1 ≤ s.meter - 1) then IsaStepOutcome.next (EnvReq := Unit) _ else _
            else _ : IsaStepOutcome Rv64SailState Unit) with
    | .next t => t.pc = s.pc ∧ t.regs .vBit = s.regs .vBit ∧ t.regs .priv = s.regs .priv
    | _ => False)
  rw [hPcAl, hM2]
  exact ⟨rfl, hv, hp⟩


/-- Connect the encoder theorem to instruction fetch from a mapped physical word. -/
theorem rv64Sail_fetch_encoded (s : Rv64SailState) (i : Rv64SailInstr) (pa : Nat)
    (pt : PageTranslation) (hu : s.code = .unified) (ha : aligned4 s.pc = true)
    (ht : translateExecAddr s = some (pa, pt)) (hx : pt.permX = true)
    (hw : UInt32.ofBitVec (lo32 (readPhysBytes s.mem.phys pa 4)) = encodeRv64Word i)
    (hi : i.Encodable) :
    rv64SailFetch s = some i := by
  simp only [rv64SailFetch, hu, ha, ↓reduceIte, fetchPhysWord, ht, hx, hw, Option.bind_some]
  exact decodeRv64Word_encodeRv64Word i hi

/-- A physical SW updates the high instruction word of the same eight-byte cell.
The next fetch executes the new ADDI, leaving the low instruction intact. -/
theorem rv64Sail_store_changes_fetch :
    let s : Rv64SailState :=
      { pc := 0, meter := 3
        regs := fun r => match r with
          | .priv => 3
          | .gpr 2 => 0x00700513
          | _ => 0
        mem := { phys := fun _ => 0x0000007300202223 } }
    rv64SailFetch s = some (.store .sw 0 2 4) ∧
    match rv64SailRefStep s with
    | .next t =>
      t.mem.phys 0 = 0x0070051300202223 ∧ rv64SailFetch t = some (.itype .addi 10 0 7) ∧
      match rv64SailRefStep t with
      | .next u => u.regs (.gpr 10) = 7 ∧ u.pc = 8 ∧ u.meter = 0
      | _ => False
    | _ => False := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Aurora.Mounts.Rv64SailMount
end
