module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lift.MachineTable.WpAndFrame

public import Aul4.Translation.HoistedTlb

@[expose] public section

namespace Aurora.Lift

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Umem
open Aul4

/-! ## 7. ISA Table 1: `SailRv64h` (`rv64hTable`), `compileStepToCoreTerm`, & Hoisted TLB Weld -/

/-- Architectural GPR + RV64-H hypervisor CSR bank (`17` distinct registers). -/
inductive Rv64hReg where
  | a0 | a1 | a2 | t0 | t1
  | priv      -- 0 = U/VU, 1 = S/HS
  | vBit      -- 1 = guest virtualized (VS/VU), 0 = host (HS/M)
  | sstatus
  | vsstatus
  | stvec
  | sepc
  | scause
  | stval
  | htval
  | vstvec
  | vsepc
  | hstatus
  deriving DecidableEq, Repr

/-- Canonical injective numeric register ID mapping `Rv64hReg` into `Aurora.Core.Syntax.MachineState.regs`. -/
def rv64hRegId : Rv64hReg → Nat
  | .a0       => 10
  | .a1       => 11
  | .a2       => 12
  | .t0       => 5
  | .t1       => 6
  | .priv     => 100
  | .vBit     => 101
  | .sstatus  => 102
  | .vsstatus => 103
  | .stvec    => 104
  | .sepc     => 105
  | .scause   => 106
  | .stval    => 107
  | .htval    => 108
  | .vstvec   => 109
  | .vsepc    => 110
  | .hstatus  => 111

/-- Bijective slot index `0..16` for pre-step snapshot lowering into `Aurora.Core.Syntax.Term`. -/
def rv64hRegSlot : Rv64hReg → Fin 17
  | .a0       => ⟨0, by decide⟩
  | .a1       => ⟨1, by decide⟩
  | .a2       => ⟨2, by decide⟩
  | .t0       => ⟨3, by decide⟩
  | .t1       => ⟨4, by decide⟩
  | .priv     => ⟨5, by decide⟩
  | .vBit     => ⟨6, by decide⟩
  | .sstatus  => ⟨7, by decide⟩
  | .vsstatus => ⟨8, by decide⟩
  | .stvec    => ⟨9, by decide⟩
  | .sepc     => ⟨10, by decide⟩
  | .scause   => ⟨11, by decide⟩
  | .stval    => ⟨12, by decide⟩
  | .htval    => ⟨13, by decide⟩
  | .vstvec   => ⟨14, by decide⟩
  | .vsepc    => ⟨15, by decide⟩
  | .hstatus  => ⟨16, by decide⟩

/-- Inverse of the architectural IDs used to initialize a Core register file. -/
def rv64hRegOfId : Nat → Option Rv64hReg
  | 5 => some .t0
  | 6 => some .t1
  | 10 => some .a0
  | 11 => some .a1
  | 12 => some .a2
  | 100 => some .priv
  | 101 => some .vBit
  | 102 => some .sstatus
  | 103 => some .vsstatus
  | 104 => some .stvec
  | 105 => some .sepc
  | 106 => some .scause
  | 107 => some .stval
  | 108 => some .htval
  | 109 => some .vstvec
  | 110 => some .vsepc
  | 111 => some .hstatus
  | _ => none

theorem rv64hRegOfId_id (r : Rv64hReg) : rv64hRegOfId (rv64hRegId r) = some r := by
  cases r <;> rfl

theorem rv64hRegId_injective {r₁ r₂ : Rv64hReg} (h : rv64hRegId r₁ = rv64hRegId r₂) :
    r₁ = r₂ := by
  have he := congrArg rv64hRegOfId h
  rw [rv64hRegOfId_id, rv64hRegOfId_id] at he
  exact Option.some.inj he

/-- Unary operators on 64-bit RV64-H words. -/
inductive Rv64hOp1 where
  | shr2
  | add4
  | addImm (imm : Nat)
  | shl (shamt : Nat)
  | setSppBit
  | extractSppBit
  | extractSpv
  | popStatus
  deriving DecidableEq, Repr

/-- Binary operators on 64-bit RV64-H words (including non-DOIT `udivVarTime`). -/
inductive Rv64hOp2 where
  | add
  | bitXor
  | bitAnd
  | udivVarTime
  deriving DecidableEq, Repr

/-- Comparison predicates on 64-bit RV64-H words. -/
inductive Rv64hPred where
  | eqWord
  | neWord
  deriving DecidableEq, Repr

/-- Load addressing mode: direct physical RAM or two-stage `Sv39 × Sv39x4` guest translation. -/
inductive Rv64hLoadOp where
  | phys64
  | guestTwoStage64
  deriving DecidableEq, Repr

/-- Store addressing mode: direct physical RAM or two-stage `Sv39 × Sv39x4` guest translation. -/
inductive Rv64hStoreOp where
  | phys64
  | guestTwoStage64
  deriving DecidableEq, Repr

/-- RV64-H memory subsystem bundling physical RAM, two-stage page-table roots, and optional
hoisted per-region TLB lookup table (`tlbOpt = none` performs the full 15-read `Aul4.walkTwoStage`,
while `tlbOpt = some lut` performs 1-lookup `Aul4.lookupTlbLut`). -/
structure Rv64hMem where
  vsSpec : RadixWalkSpec := sv39Spec
  gSpec  : RadixWalkSpec := sv39x4Spec
  vsRoot : Nat := 0
  gRoot  : Nat := 0
  phys   : PhysMem
  tlbOpt : Option TlbLut := none

/-- Translate a guest virtual address under `m : Rv64hMem`, returning `(hostPAddr, perms)`. -/
def rv64hTranslateGuest (m : Rv64hMem) (vaddr : Nat) : Option (Nat × PageTranslation) :=
  match m.tlbOpt with
  | none =>
    walkTwoStage m.vsSpec.dataPolicy m.gSpec m.vsRoot m.gRoot m.phys vaddr
  | some lut =>
    let pageSize := 2 ^ m.vsSpec.pageOffsetBits
    match lookupTlbLut (vaddr / pageSize) lut with
    | none => none
    | some optPt =>
      match optPt with
      | none => none
      | some pt => some (pt.physPageBase + vaddr % pageSize, pt)

/-- The read addresses come from the same walk as the translation. Faulting
walks can expose a proper prefix. A cached fault incurs no physical PTE reads. -/
def rv64hPteReads (m : Rv64hMem) (va : Nat) : List Nat :=
  match m.tlbOpt with
  | some _ => []
  | none => (walkTwoStagePageTrace m.vsSpec.dataPolicy m.gSpec m.vsRoot m.gRoot m.phys
      (va / 2 ^ m.vsSpec.pageOffsetBits)).2

/-- Concrete `MachineSig` for RV64IM+H coupled directly to `Aul4.walkTwoStage`. -/
abbrev rv64hSig : MachineSig where
  Reg        := Rv64hReg
  Word       := UInt64
  Addr       := Nat
  Mem        := Rv64hMem
  Op1        := Rv64hOp1
  Op2        := Rv64hOp2
  PredOp     := Rv64hPred
  LoadOp     := Rv64hLoadOp
  StoreOp    := Rv64hStoreOp
  regEq      := fun a b => decide (a = b)
  regEq_iff  := fun _ _ => decide_eq_true_iff
  addrEq     := fun a b => decide (a = b)
  addrEq_iff := fun _ _ => decide_eq_true_iff
  zeroWord   := 0
  addrOfWord := UInt64.toNat
  wordOfAddr := UInt64.ofNat
  evalOp1    := fun op w =>
    match op with
    | .extractSpv => (w >>> 7) &&& 1
    | .popStatus => (w &&& (0xfffffffffffffedd : UInt64)) ||| (0x20 : UInt64) ||| ((w &&& (0x20 : UInt64)) >>> 4)
    | .shr2          => u64Shr2 w
    | .add4          => w + 4
    | .addImm imm    => w + UInt64.ofNat imm
    | .shl shamt     => u64Shl w shamt
    | .setSppBit     => u64Or w 0x100
    | .extractSppBit => if u64And w 0x100 == 0 then 0 else 1
  evalOp2    := fun op a b =>
    match op with
    | .add         => a + b
    | .bitXor      => u64Xor a b
    | .bitAnd      => u64And a b
    | .udivVarTime => u64Div a b
  doitOp1    := fun _ => true
  doitOp2    := fun op =>
    match op with
    | .add | .bitXor | .bitAnd => true
    | .udivVarTime             => false
  evalPred   := fun op a b =>
    match op with
    | .eqWord => decide (a.toNat = b.toNat)
    | .neWord => decide (a.toNat ≠ b.toNat)
  doitPred   := fun _ => true
  loadPtes   := fun op m a => match op with
    | .phys64 => []
    | .guestTwoStage64 => rv64hPteReads m a
  storePtes  := some fun op m a => match op with
    | .phys64 => []
    | .guestTwoStage64 => rv64hPteReads m a
  evalLoad   := fun lop mem addr =>
    match lop with
    | .phys64 => some (mem.phys addr, [(addr, 8)], 1)
    | .guestTwoStage64 =>
      match rv64hTranslateGuest mem addr with
      | none => none
      | some (paddr, pt) =>
        if pt.permR then some (mem.phys paddr, [(paddr, 8)], 1) else none
  evalStore  := fun sop mem addr val =>
    match sop with
    | .phys64 =>
      some ({ mem with phys := writeMem mem.phys addr val }, [(addr, 8)], 1)
    | .guestTwoStage64 =>
      match rv64hTranslateGuest mem addr with
      | none => none
      | some (paddr, pt) =>
        if pt.permW then
          some ({ mem with phys := writeMem mem.phys paddr val }, [(paddr, 8)], 1)
        else
          none

/-- RISC-V H-extension guest-page-fault `scause` code (`23` = store/AMO, `21` = load). -/
def guestFaultCause (isWrite : Bool) : UInt64 :=
  if isWrite then 23 else 21

inductive Gpr where
  | a0 | a1 | a2 | t0 | t1
  deriving DecidableEq, Repr

def Gpr.reg : Gpr → Rv64hReg
  | .a0 => .a0
  | .a1 => .a1
  | .a2 => .a2
  | .t0 => .t0
  | .t1 => .t1

instance : Coe Gpr Rv64hReg := ⟨Gpr.reg⟩

inductive Csr where
  | sstatus | vsstatus | stvec | sepc | scause | stval | htval | vstvec | vsepc | hstatus
  deriving DecidableEq, Repr

def Csr.reg : Csr → Rv64hReg
  | .sstatus => .sstatus
  | .vsstatus => .vsstatus
  | .stvec => .stvec
  | .sepc => .sepc
  | .scause => .scause
  | .stval => .stval
  | .htval => .htval
  | .vstvec => .vstvec
  | .vsepc => .vsepc
  | .hstatus => .hstatus

instance : Coe Csr Rv64hReg := ⟨Csr.reg⟩

/-- SPP receives the prior privilege, SPIE receives SIE and SIE is cleared. -/
def trapStatus (status priv : UInt64) : UInt64 :=
  u64Xor (u64And status 0xfffffffffffffedd)
    (u64Xor (u64Shl (u64And priv 1) 8) (u64Shl (u64And status 2) 4))

/-- Guest page fault with a guest virtual address in stval. Set GVA, save V
in SPV, and replace SPVP with the old privilege only when V was set.
XOR with the masked difference changes just the selected privilege bit. -/
def trapHstatus (h v : UInt64) (priv : UInt64 := 0) : UInt64 :=
  u64Xor (u64And h 0xffffffffffffff3f)
    (u64Xor 0x40 (u64Xor (u64Shl (u64And v 1) 7)
      (u64And (u64Shl (u64And v 1) 8) (u64Xor h (u64Shl priv 8)))))

theorem trapHstatus_modes :
    trapHstatus 0 1 1 = 0x1c0 ∧ trapHstatus 0x100 1 0 = 0xc0 ∧
    trapHstatus 0x180 0 0 = 0x140 ∧ trapHstatus 0x8000 0 1 = 0x8040 := by
  decide

/-- Multi-instruction RV64IM+H decoded operation set (`10` real instructions). -/
inductive Rv64hOp where
  | aluAdd             (rd rs1 rs2 : Gpr)
  | aluXor             (rd rs1 rs2 : Gpr)
  | slli               (rd rs1 : Gpr) (shamt : Nat)
  | loadGuest64        (rd rs1 : Gpr) (imm : Nat)
  | storeGuest64       (rs1 rs2 : Gpr) (imm : Nat)
  | beq                (rs1 rs2 : Gpr) (off : Nat)
  | csrrw              (rd : Gpr) (csr : Csr) (rs1 : Gpr)
  | guestPageFaultTrap (badVaddr guestPaddr : UInt64) (isWrite : Bool)
  | sret
  | secretBranch       (targetZero targetNonZero : UInt64)
  deriving DecidableEq, Repr

/-- Reference RV64-H concrete machine state. -/
structure Rv64hState where
  val  : rv64hSig.Val
  code : Nat → Option Rv64hOp

/-- Reflected RVSDG `StepRegion` for every `Rv64hOp` (1-Table single source of truth). -/
def rv64hSem : Rv64hOp → StepRegion rv64hSig Unit
  | .aluAdd rd rs1 rs2 =>
    .commit [(rd, .bin .add (.reg rs1) (.reg rs2))] [] 1 (.jump (.un .add4 .pc))
  | .aluXor rd rs1 rs2 =>
    .commit [(rd, .bin .bitXor (.reg rs1) (.reg rs2))] [] 1 (.jump (.un .add4 .pc))
  | .slli rd rs1 shamt =>
    .commit [(rd, .un (.shl shamt) (.reg rs1))] [] 1 (.jump (.un .add4 .pc))
  | .loadGuest64 rd rs1 imm =>
    .letLoad .pos .guestTwoStage64 (.un (.addImm imm) (.reg rs1))
      (.commit [(rd, .bvar 0)] [] 1 (.jump (.un .add4 .pc)))
  | .storeGuest64 rs1 rs2 imm =>
    .commit [] [(.guestTwoStage64, .un (.addImm imm) (.reg rs1), .reg rs2)] 1
      (.jump (.un .add4 .pc))
  | .beq rs1 rs2 off =>
    .gammaMux (.cmp .eqWord (.reg rs1) (.reg rs2))
      (.commit [] [] 1 (.jump (.un (.addImm off) .pc)))
      (.commit [] [] 1 (.jump (.un .add4 .pc)))
  | .csrrw rd csr rs1 =>
    .specCapCheck (.pand (.cmp .eqWord (.reg .priv) (.const 1))
        (.cmp .eqWord (.reg .vBit) (.const 0)))
      (.commit [(rd, .reg csr), (csr, .reg rs1)] [] 1 (.jump (.un .add4 .pc)))
  | .guestPageFaultTrap badVaddr guestPaddr isWrite =>
    .commit
      [ (.sepc, .pc), (.scause, .const (guestFaultCause isWrite)),
        (.stval, .const badVaddr), (.htval, .un .shr2 (.const guestPaddr)),
        (.sstatus, .bin .bitXor (.bin .bitAnd (.reg .sstatus) (.const 0xfffffffffffffedd))
          (.bin .bitXor (.un (.shl 8) (.bin .bitAnd (.reg .priv) (.const 1)))
            (.un (.shl 4) (.bin .bitAnd (.reg .sstatus) (.const 2))))),
        (.hstatus, .bin .bitXor (.bin .bitAnd (.reg .hstatus) (.const 0xffffffffffffff3f))
          (.bin .bitXor (.const 0x40) (.bin .bitXor
            (.un (.shl 7) (.bin .bitAnd (.reg .vBit) (.const 1)))
            (.bin .bitAnd (.un (.shl 8) (.bin .bitAnd (.reg .vBit) (.const 1)))
              (.bin .bitXor (.reg .hstatus) (.un (.shl 8) (.reg .priv))))))),
        (.priv, .const 1), (.vBit, .const 0) ] [] 1
      (.jump (.bin .bitAnd (.reg .stvec) (.const 0xfffffffffffffffc)))
  | .sret =>
    .specCapCheck (.pand (.cmp .eqWord (.reg .priv) (.const 1))
        (.cmp .eqWord (.reg .vBit) (.const 0)))
      (.commit [(.priv, .un .extractSppBit (.reg .sstatus)),
        (.vBit, .un .extractSpv (.reg .hstatus)), (.sstatus, .un .popStatus (.reg .sstatus)),
        (.hstatus, .bin .bitAnd (.reg .hstatus) (.const 0xffffffffffffff7f))]
        [] 1 (.jump (.reg .sepc)))
  | .secretBranch tgtZero tgtNonZero =>
    .gammaMux (.cmp .eqWord (.reg .a0) (.const 0))
      (.commit [] [] 1 (.jump (.const tgtZero)))
      (.commit [] [] 1 (.jump (.const tgtNonZero)))

/-- Authoritative reference operational `step` for the full 10-instruction RV64IM+H machine. -/
def rv64hRefStep (s : Rv64hState) : IsaStepOutcome Rv64hState Unit :=
  match s.code s.val.pc with
  | none => .fault 99
  | some (.aluAdd rd rs1 rs2) =>
    if decide (1 ≤ s.val.meter) then
      let v' : rv64hSig.Val :=
        { pc    := (UInt64.ofNat s.val.pc + 4).toNat
          regs  := updateRegs rv64hSig s.val.regs [(rd, s.val.regs rs1 + s.val.regs rs2)]
          mem   := s.val.mem
          meter := s.val.meter - 1 }
      .next { s with val := v' }
    else .fault faultOutOfMeter
  | some (.aluXor rd rs1 rs2) =>
    if decide (1 ≤ s.val.meter) then
      let v' : rv64hSig.Val :=
        { pc    := (UInt64.ofNat s.val.pc + 4).toNat
          regs  := updateRegs rv64hSig s.val.regs [(rd, u64Xor (s.val.regs rs1) (s.val.regs rs2))]
          mem   := s.val.mem
          meter := s.val.meter - 1 }
      .next { s with val := v' }
    else .fault faultOutOfMeter
  | some (.slli rd rs1 shamt) =>
    if decide (1 ≤ s.val.meter) then
      let v' : rv64hSig.Val :=
        { pc    := (UInt64.ofNat s.val.pc + 4).toNat
          regs  := updateRegs rv64hSig s.val.regs [(rd, u64Shl (s.val.regs rs1) shamt)]
          mem   := s.val.mem
          meter := s.val.meter - 1 }
      .next { s with val := v' }
    else .fault faultOutOfMeter
  | some (.loadGuest64 rd rs1 imm) =>
    let vaddr := (s.val.regs rs1 + UInt64.ofNat imm).toNat
    match rv64hTranslateGuest s.val.mem vaddr with
    | none => .fault faultMemAccess
    | some (paddr, pt) =>
      if pt.permR then
        if decide (2 ≤ s.val.meter) then
          let loaded := s.val.mem.phys paddr
          let v' : rv64hSig.Val :=
            { pc    := (UInt64.ofNat s.val.pc + 4).toNat
              regs  := updateRegs rv64hSig s.val.regs [(rd, loaded)]
              mem   := s.val.mem
              meter := s.val.meter - 2 }
          .next { s with val := v' }
        else .fault faultOutOfMeter
      else .fault faultMemAccess
  | some (.storeGuest64 rs1 rs2 imm) =>
    let vaddr := (s.val.regs rs1 + UInt64.ofNat imm).toNat
    let val   := s.val.regs rs2
    match rv64hTranslateGuest s.val.mem vaddr with
    | none => .fault faultMemAccess
    | some (paddr, pt) =>
      if pt.permW then
        if decide (2 ≤ s.val.meter) then
          let mem' := { s.val.mem with phys := writeMem s.val.mem.phys paddr val }
          let v' : rv64hSig.Val :=
            { pc    := (UInt64.ofNat s.val.pc + 4).toNat
              regs  := s.val.regs
              mem   := mem'
              meter := s.val.meter - 2 }
          .next { s with val := v' }
        else .fault faultOutOfMeter
      else .fault faultMemAccess
  | some (.beq rs1 rs2 off) =>
    if decide (1 ≤ s.val.meter) then
      let nextPc :=
        if decide ((s.val.regs rs1).toNat = (s.val.regs rs2).toNat) then
          (UInt64.ofNat s.val.pc + UInt64.ofNat off).toNat
        else
          (UInt64.ofNat s.val.pc + 4).toNat
      .next { s with val := { s.val with pc := nextPc, meter := s.val.meter - 1 } }
    else .fault faultOutOfMeter
  | some (.csrrw rd csr rs1) =>
    if decide ((s.val.regs .priv).toNat = 1) && decide ((s.val.regs .vBit).toNat = 0) then
      if decide (1 ≤ s.val.meter) then
        .next { s with val := { s.val with
          pc := (UInt64.ofNat s.val.pc + 4).toNat
          regs := updateRegs rv64hSig s.val.regs [(rd, s.val.regs csr), (csr, s.val.regs rs1)]
          meter := s.val.meter - 1 } }
      else .fault faultOutOfMeter
    else .fault faultSpecCap
  | some (.guestPageFaultTrap badVaddr guestPaddr isWrite) =>
    if decide (1 ≤ s.val.meter) then
      let r := s.val.regs
      .next { s with val := { s.val with
        pc := (u64And (r .stvec) 0xfffffffffffffffc).toNat
        regs := updateRegs rv64hSig r
          [(.sepc, UInt64.ofNat s.val.pc), (.scause, guestFaultCause isWrite),
           (.stval, badVaddr), (.htval, u64Shr2 guestPaddr),
           (.sstatus, trapStatus (r .sstatus) (r .priv)), (.hstatus, trapHstatus (r .hstatus) (r .vBit) (r .priv)),
           (.priv, 1), (.vBit, 0)]
        meter := s.val.meter - 1 } }
    else .fault faultOutOfMeter
  | some .sret =>
    if decide ((s.val.regs .priv).toNat = 1) && decide ((s.val.regs .vBit).toNat = 0) then
      if decide (1 ≤ s.val.meter) then
        let r := s.val.regs
        .next { s with val := { s.val with
          pc := (r .sepc).toNat
          regs := updateRegs rv64hSig r
            [(.priv, if u64And (r .sstatus) 0x100 == 0 then 0 else 1),
             (.vBit, (r .hstatus >>> 7) &&& 1),
             (.sstatus, (r .sstatus &&& (0xfffffffffffffedd : UInt64)) ||| (0x20 : UInt64) ||| ((r .sstatus &&& (0x20 : UInt64)) >>> 4)),
             (.hstatus, u64And (r .hstatus) 0xffffffffffffff7f)]
          meter := s.val.meter - 1 } }
      else .fault faultOutOfMeter
    else .fault faultSpecCap
  | some (.secretBranch tgtZero tgtNonZero) =>
    if decide (1 ≤ s.val.meter) then
      let nextPc := if decide ((s.val.regs .a0).toNat = 0) then tgtZero.toNat else tgtNonZero.toNat
      .next { s with val := { s.val with pc := nextPc, meter := s.val.meter - 1 } }
    else .fault faultOutOfMeter

/-- Reference `Machine` instance for the full 10-instruction RV64IM+H ISA. -/
abbrev rv64hMachine : Machine where
  State  := Rv64hState
  Op     := Rv64hOp
  EnvReq := Unit
  fetch  := fun s => s.code s.val.pc
  step   := rv64hRefStep

/-- Certified Stage-1 `Table` for `rv64hMachine` (`sound` proved for all 10 instructions). -/
def rv64hTable : Table rv64hMachine rv64hSig where
  enc := fun s => s.val
  sem := rv64hSem
  sound := by
    intro s op hFetch
    change s.code s.val.pc = some op at hFetch
    change (rv64hRefStep s).mapState (fun st => st.val) = (evalStepRegion (rv64hSem op) s.val).1
    unfold rv64hRefStep
    rw [hFetch]
    cases op with
    | aluAdd | aluXor | slli =>
      unfold rv64hSem evalStepRegion evalStepRegionAux
      cases hM : decide (1 ≤ s.val.meter) <;>
        simp only [hM, Bool.false_eq_true, ↓reduceIte, IsaStepOutcome.mapState,
          evalCommitStores, Nat.zero_add, evalTerm, rv64hSig, List.map]
    | loadGuest64 rd rs1 imm =>
      unfold rv64hSem evalStepRegion evalStepRegionAux
      dsimp only [evalTerm, rv64hSig]
      cases hTr : rv64hTranslateGuest s.val.mem (s.val.regs rs1 + UInt64.ofNat imm).toNat with
      | none => rfl
      | some p =>
        rcases p with ⟨paddr, pt⟩
        dsimp only
        cases hR : pt.permR with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, IsaStepOutcome.mapState]
        | true =>
          simp only [↓reduceIte, evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero,
            evalTerm, listGetD, List.map]
          cases hM : decide (2 ≤ s.val.meter) <;>
            simp only [Bool.false_eq_true, ↓reduceIte, IsaStepOutcome.mapState]
    | storeGuest64 rs1 rs2 imm =>
      unfold rv64hSem evalStepRegion evalStepRegionAux
      dsimp only [evalCommitStores, evalTerm, rv64hSig]
      cases hTr : rv64hTranslateGuest s.val.mem (s.val.regs rs1 + UInt64.ofNat imm).toNat with
      | none => rfl
      | some p =>
        rcases p with ⟨paddr, pt⟩
        dsimp only
        cases hW : pt.permW with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, IsaStepOutcome.mapState]
        | true =>
          simp only [↓reduceIte, Nat.zero_add, List.map, updateRegs]
          cases hM : decide (2 ≤ s.val.meter) <;>
            simp only [Bool.false_eq_true, ↓reduceIte, IsaStepOutcome.mapState]
    | beq rs1 rs2 off =>
      unfold rv64hSem evalStepRegion evalStepRegionAux
      change _ =
        (if decide ((s.val.regs rs1).toNat = (s.val.regs rs2).toNat) = true then
          evalStepRegionAux s.val [] [] 0 0 _ _
        else
          evalStepRegionAux s.val [] [] 0 0 _ _).1
      cases hEq : decide ((s.val.regs rs1).toNat = (s.val.regs rs2).toNat) <;>
        cases hM : decide (1 ≤ s.val.meter) <;>
        simp only [hEq, hM, Bool.false_eq_true, ↓reduceIte, IsaStepOutcome.mapState,
          evalStepRegionAux, evalCommitStores, Nat.zero_add, evalTerm, rv64hSig,
          List.map, updateRegs]
    | csrrw _ _ _ | sret =>
      cases hg : (decide ((s.val.regs .priv).toNat = 1) &&
          decide ((s.val.regs .vBit).toNat = 0)) <;>
        cases hm : decide (1 ≤ s.val.meter) <;>
        simp only [rv64hSem, evalStepRegion, evalStepRegionAux, evalPred, evalTerm,
          evalCommitStores, rv64hSig, List.map, Nat.zero_add, Nat.add_zero,
          show (1 : UInt64).toNat = 1 by rfl, show (0 : UInt64).toNat = 0 by rfl,
          hg, hm, ↓reduceIte, Bool.false_eq_true, IsaStepOutcome.mapState] <;> rfl
    | guestPageFaultTrap _ _ _ =>
      cases hm : decide (1 ≤ s.val.meter) <;>
        simp only [rv64hSem, evalStepRegion, evalStepRegionAux, evalTerm,
          evalCommitStores, rv64hSig, List.map, Nat.zero_add, Nat.add_zero,
          hm, ↓reduceIte, Bool.false_eq_true, IsaStepOutcome.mapState, trapStatus, trapHstatus]
    | secretBranch tgtZero tgtNonZero =>
      unfold rv64hSem evalStepRegion evalStepRegionAux
      change _ =
        (if decide ((s.val.regs .a0).toNat = 0) = true then
          evalStepRegionAux s.val [] [] 0 0 _ _
        else
          evalStepRegionAux s.val [] [] 0 0 _ _).1
      cases hZ : decide ((s.val.regs .a0).toNat = 0) <;>
        cases hM : decide (1 ≤ s.val.meter) <;>
        simp only [hM, Bool.false_eq_true, ↓reduceIte, IsaStepOutcome.mapState,
          evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero, evalTerm, rv64hSig,
          List.map, updateRegs]

theorem rv64h_user_control_traps (v : rv64hSig.Val) (h : v.regs .priv = 0)
    (rd rs : Gpr) (csr : Csr) :
    rv64hRefStep ⟨v, fun _ => some (.csrrw rd csr rs)⟩ = .fault faultSpecCap ∧
    rv64hRefStep ⟨v, fun _ => some .sret⟩ = .fault faultSpecCap := by
  dsimp only [rv64hRefStep]
  rw [h]
  exact ⟨rfl, rfl⟩

/-- Code-image-pinned RV64-H machine whose `State` is `rv64hSig.Val` directly (used by semantic
linking contracts so `Table.enc = id` preserves the code image without hidden state). -/
abbrev rv64hCodeMachine (codeImg : Nat → Option Rv64hOp) : Machine where
  State  := rv64hSig.Val
  Op     := Rv64hOp
  EnvReq := Unit
  fetch  := fun v => codeImg v.pc
  step   := fun v => (rv64hRefStep { val := v, code := codeImg }).mapState Rv64hState.val

/-- Stage-1 `Table` for a code-pinned RV64-H image (`sound` inherited directly from `rv64hTable`). -/
def rv64hCodeTable (codeImg : Nat → Option Rv64hOp) :
    Table (rv64hCodeMachine codeImg) rv64hSig where
  enc   := id
  sem   := rv64hSem
  sound := by
    intro v op hFetch
    have hS := rv64hTable.sound { val := v, code := codeImg } op hFetch
    cases hStep : rv64hRefStep { val := v, code := codeImg } <;>
      simp only [hStep, IsaStepOutcome.mapState, id, rv64hTable] at hS ⊢ <;>
      exact hS

end Aurora.Lift

end
