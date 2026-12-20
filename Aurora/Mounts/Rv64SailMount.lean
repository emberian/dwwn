module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Syntax
public import Aurora.Lift.MachineTable
public import Aul4.KernelSpec

/-!
# `Aurora.Mounts.Rv64SailMount` — Authoritative `Sail` `RV64IM+H` & `Sv39×Sv39x4` Hoisted TLB Mount

Mounts the full RV64IM (`rvlift/lean/RvLift/Isa/{Machine,Instr,Decode,Sem,Exec}.lean`) +
RISC-V Hypervisor (`H`-Extension) ISA welded onto `Aul4.KernelSpec` (`walkTwoStage sv39Spec sv39x4Spec`
& `lookupTlbLut`), `Aurora.Lift.Machine`, `Aurora.Lift.MachineSig`, `Aurora.Lift.Table`, and
`Aurora.Core.Syntax.Term`:

1. **True 32-Register GPR Bank (`Fin 32`) + 12 H-Extension CSRs**:
   `x0` hardwired to `0#64` on read and ignored on write (`readGpr_x0_eq_zero`, `writeGpr_x0_noop`),
   plus `priv`, `vBit`, `sstatus`, `hstatus` (`SPV`/`SPVP`), `vsstatus`, `stvec`, `sepc`, `scause`,
   `stval`, `htval`, `vstvec`, `vsepc`.
2. **Real 32-Bit Little-Endian RV64IM+H Binary Decoder (`decodeRv64Word`, `encodeRv64Word`)**:
   - Base R/W/I/Shift/U: `ADD..AND`, `ADDW..SRAW`, `ADDI..ANDI`, `SLLI/SRLI/SRAI`, `ADDIW`,
     `SLLIW/SRLIW/SRAIW`, `LUI`, `AUIPC`;
   - M-Extension: `MUL, MULH, MULHSU, MULHU, DIV, DIVU, REM, REMU` + `MULW, DIVW, DIVUW, REMW, REMUW`
     with exact RISC-V division/remainder edge cases (`div` by 0 → `-1`, `rem` by 0 → dividend,
     `INT_MIN / -1` → `INT_MIN` with `rem = 0`);
   - Memory: `LB, LH, LW, LD, LBU, LHU, LWU` & `SB, SH, SW, SD` translated through
     `Aul4.walkTwoStage Aul4.sv39Spec Aul4.sv39x4Spec` (full 15-read walk) and `Aul4.lookupTlbLut`;
   - Control: `BEQ..BGEU`, `JAL`, `JALR` (clearing bit 0 and checking 4-byte alignment before `rd` write);
   - Privileged/Hypervisor: `CSRRW`, `CSRRS`, `VS → HS` trap entry (`vsToHsTrap`), `SRET`, `ECALL`, `FENCE`.
3. **Certified `rv64SailMachine`, `rv64SailSig`, `rv64SailTable` (`Table.sound` across all opcodes)**,
   **Multi-Instruction Hoisted `Sv39×Sv39x4` TLB Equivalence (`rv64Sail_hoisted_tlb_equiv`)** under
   `Aul4.StoresDisjointFromPtes`, and concrete Workload `w1` lowering to `Aurora.Core.Syntax.Term`.
-/

set_option autoImplicit false

public section

namespace Aurora.Mounts.Rv64SailMount

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Lift
open Aul4

/-! ## 1. True 32-Register GPR Bank (`Fin 32`), `x0` Hardwiring, & H-Extension CSRs -/

/-- 32 architectural integer GPR indices (`x0 .. x31`). -/
abbrev Rv64Gpr := Fin 32

/-- XLEN = 64 architectural word. -/
abbrev Rv64Word := BitVec 64

/-- Sign-extend a 32-bit result to XLEN (RV64 W-ops, `LW`, `LUI`). -/
@[expose] def sext32 (v : BitVec 32) : Rv64Word := v.signExtend 64

/-- Low 32 bits of an XLEN word. -/
@[expose] def lo32 (v : Rv64Word) : BitVec 32 := v.setWidth 32

/-- 4-byte instruction-alignment predicate (`IALIGN = 32`). -/
@[expose] def aligned4 (a : Rv64Word) : Bool := a.extractLsb' 0 2 == 0#2

/-- Privileged & Hypervisor CSR identifiers addressable by `CSRRW`/`CSRRS`. -/
inductive Rv64CsrId where
  | sstatus   -- 0x100
  | stvec     -- 0x105
  | sepc      -- 0x141
  | scause    -- 0x142
  | stval     -- 0x143
  | vsstatus  -- 0x200
  | vstvec    -- 0x205
  | vsepc     -- 0x241
  | hstatus   -- 0x600
  | htval     -- 0x643
  deriving DecidableEq, Repr

@[expose] def decodeCsrAddr (addr : BitVec 12) : Option Rv64CsrId :=
  match addr.toNat with
  | 0x100 => some .sstatus
  | 0x105 => some .stvec
  | 0x141 => some .sepc
  | 0x142 => some .scause
  | 0x143 => some .stval
  | 0x200 => some .vsstatus
  | 0x205 => some .vstvec
  | 0x241 => some .vsepc
  | 0x600 => some .hstatus
  | 0x643 => some .htval
  | _     => none

@[expose] def encodeCsrAddr : Rv64CsrId → BitVec 12
  | .sstatus  => 0x100#12
  | .stvec    => 0x105#12
  | .sepc     => 0x141#12
  | .scause   => 0x142#12
  | .stval    => 0x143#12
  | .vsstatus => 0x200#12
  | .vstvec   => 0x205#12
  | .vsepc    => 0x241#12
  | .hstatus  => 0x600#12
  | .htval    => 0x643#12

/-- Complete RV64IM+H register file: 32 GPRs (`x0..x31`) + 12 privilege/hypervisor CSRs. -/
inductive Rv64SailReg where
  | gpr      (r : Rv64Gpr)
  | priv     -- 0 = U/VU, 1 = S/HS
  | vBit     -- 0 = host (HS/M), 1 = guest virtualized (VS/VU)
  | sstatus
  | hstatus
  | vsstatus
  | stvec
  | sepc
  | scause
  | stval
  | htval
  | vstvec
  | vsepc
  deriving DecidableEq, Repr

@[expose] def csrToReg : Rv64CsrId → Rv64SailReg
  | .sstatus  => .sstatus
  | .stvec    => .stvec
  | .sepc     => .sepc
  | .scause   => .scause
  | .stval    => .stval
  | .vsstatus => .vsstatus
  | .vstvec   => .vstvec
  | .vsepc    => .vsepc
  | .hstatus  => .hstatus
  | .htval    => .htval

/-- Read GPR `r`: `x0` is hardwired to `0#64` unconditionally. -/
@[expose] def readGpr (regs : Rv64SailReg → Rv64Word) (r : Rv64Gpr) : Rv64Word :=
  if r == ⟨0, by decide⟩ then 0#64 else regs (.gpr r)

/-- Write GPR `r`: writes to `x0` are silently discarded (`writeGpr_x0_noop`). -/
@[expose] def writeGpr (regs : Rv64SailReg → Rv64Word) (r : Rv64Gpr) (v : Rv64Word) :
    Rv64SailReg → Rv64Word :=
  if r == ⟨0, by decide⟩ then regs
  else fun q => if decide (q = .gpr r) then v else regs q

/-- Update any CSR register directly. -/
@[expose] def writeRegRaw (regs : Rv64SailReg → Rv64Word) (r : Rv64SailReg) (v : Rv64Word) :
    Rv64SailReg → Rv64Word :=
  fun q => if decide (q = r) then v else regs q

/-- Normalize a register bank so `x0 = 0#64`. -/
@[expose] def normRegs (regs : Rv64SailReg → Rv64Word) : Rv64SailReg → Rv64Word :=
  fun q => if q == .gpr ⟨0, by decide⟩ then 0#64 else regs q

/-- **`x0` Hardwired Zero Read Law (`readGpr_x0_eq_zero`):**
Reading `x0` returns `0#64` regardless of underlying register bank contents. -/
theorem readGpr_x0_eq_zero (regs : Rv64SailReg → Rv64Word) :
    readGpr regs ⟨0, by decide⟩ = 0#64 :=
  rfl

/-- **`x0` Ignored Write Law (`writeGpr_x0_noop`):**
Writing any value `v` to `x0` leaves the entire register file unchanged. -/
theorem writeGpr_x0_noop (regs : Rv64SailReg → Rv64Word) (v : Rv64Word) :
    writeGpr regs ⟨0, by decide⟩ v = regs :=
  rfl

/-- `hstatus` / `sstatus` architectural bit positions (`SPV = bit 7`, `SPVP = bit 8`, `SPP = bit 8`). -/
@[expose] def hstatusSpvMask  : Rv64Word := 0x080#64
@[expose] def hstatusSpvpMask : Rv64Word := 0x100#64
@[expose] def sstatusSppMask  : Rv64Word := 0x100#64

@[expose] def setBitMask64 (w mask : Rv64Word) (flag : Bool) : Rv64Word :=
  if flag then w ||| mask else w &&& (~~~mask)

@[expose] def getBit64 (w : Rv64Word) (bit : Nat) : Rv64Word :=
  if w.getLsbD bit then 1#64 else 0#64

@[expose] def setHstatusSpv (hstatus vBit : Rv64Word) : Rv64Word :=
  setBitMask64 hstatus hstatusSpvMask (vBit != 0#64)

@[expose] def setHstatusSpvp (hstatus priv : Rv64Word) : Rv64Word :=
  setBitMask64 hstatus hstatusSpvpMask (priv != 0#64)

@[expose] def setSstatusSpp (sstatus priv : Rv64Word) : Rv64Word :=
  setBitMask64 sstatus sstatusSppMask (priv != 0#64)

@[expose] def extractHstatusSpv (hstatus : Rv64Word) : Rv64Word :=
  getBit64 hstatus 7

@[expose] def extractSstatusSpp (sstatus : Rv64Word) : Rv64Word :=
  getBit64 sstatus 8

private theorem getBit64_setBitMask_7 (w : Rv64Word) (b : Bool) :
    (setBitMask64 w hstatusSpvMask b).getLsbD 7 = b := by
  cases b <;> simp [setBitMask64, hstatusSpvMask]

private theorem getBit64_setBitMask_8_preserves_7 (w : Rv64Word) (b : Bool) :
    (setBitMask64 w hstatusSpvpMask b).getLsbD 7 = w.getLsbD 7 := by
  cases b <;> simp [setBitMask64, hstatusSpvpMask]

private theorem getBit64_setBitMask_8 (w : Rv64Word) (b : Bool) :
    (setBitMask64 w sstatusSppMask b).getLsbD 8 = b := by
  cases b <;> simp [setBitMask64, sstatusSppMask]

/-! ## 2. Full RV64IM+H Instruction AST, Exact M-Ext Semantics, & 32-Bit Binary Decoder -/

inductive Rv64ROp where
  | add | sub | sll | slt | sltu | xor | srl | sra | or | and
  deriving DecidableEq, Repr

inductive Rv64IOp where
  | addi | slti | sltiu | xori | ori | andi
  deriving DecidableEq, Repr

inductive Rv64SOp where
  | slli | srli | srai
  deriving DecidableEq, Repr

inductive Rv64RWOp where
  | addw | subw | sllw | srlw | sraw
  deriving DecidableEq, Repr

inductive Rv64UOp where
  | lui | auipc
  deriving DecidableEq, Repr

inductive Rv64BOp where
  | beq | bne | blt | bge | bltu | bgeu
  deriving DecidableEq, Repr

inductive Rv64LOp where
  | lb | lh | lw | ld | lbu | lhu | lwu
  deriving DecidableEq, Repr

inductive Rv64SWidth where
  | sb | sh | sw | sd
  deriving DecidableEq, Repr

inductive Rv64MOp where
  | mul | mulh | mulhsu | mulhu | div | divu | rem | remu
  deriving DecidableEq, Repr

inductive Rv64MWOp where
  | mulw | divw | divuw | remw | remuw
  deriving DecidableEq, Repr

/-- Complete RV64IM + H-extension instruction AST. -/
inductive Rv64SailInstr where
  | rtype      (op : Rv64ROp) (rd rs1 rs2 : Rv64Gpr)
  | itype      (op : Rv64IOp) (rd rs1 : Rv64Gpr) (imm : BitVec 12)
  | shiftiop   (op : Rv64SOp) (rd rs1 : Rv64Gpr) (shamt : BitVec 6)
  | rtypew     (op : Rv64RWOp) (rd rs1 rs2 : Rv64Gpr)
  | shiftiwop  (op : Rv64SOp) (rd rs1 : Rv64Gpr) (shamt : BitVec 5)
  | addiw      (rd rs1 : Rv64Gpr) (imm : BitVec 12)
  | utype      (op : Rv64UOp) (rd : Rv64Gpr) (imm : BitVec 20)
  | jal        (rd : Rv64Gpr) (imm : BitVec 21)
  | jalr       (rd rs1 : Rv64Gpr) (imm : BitVec 12)
  | branch     (op : Rv64BOp) (rs1 rs2 : Rv64Gpr) (imm : BitVec 13)
  | load       (op : Rv64LOp) (rd rs1 : Rv64Gpr) (imm : BitVec 12)
  | store      (w : Rv64SWidth) (rs1 rs2 : Rv64Gpr) (imm : BitVec 12)
  | mul        (op : Rv64MOp) (rd rs1 rs2 : Rv64Gpr)
  | mulw       (op : Rv64MWOp) (rd rs1 rs2 : Rv64Gpr)
  | csrrw      (rd rs1 : Rv64Gpr) (csr : Rv64CsrId)
  | csrrs      (rd rs1 : Rv64Gpr) (csr : Rv64CsrId)
  | sret
  | ecall
  | vsToHsTrap (cause tval htval : Rv64Word)
  | fence
  deriving DecidableEq, Repr

/-! ### 2.1 Exact RV64IM Arithmetic & M-Extension Semantics (Ported from `RvLift.Isa.Instr`) -/

/-- RISC-V signed division: `b = 0 → -1`, `INT_MIN / -1 → INT_MIN`. -/
@[expose] def divS {n : Nat} (a b : BitVec n) : BitVec n :=
  if b == 0 then BitVec.allOnes n
  else if a == BitVec.intMin n && b == BitVec.allOnes n then a
  else a.sdiv b

/-- RISC-V unsigned division: `b = 0 → 2^n - 1`. -/
@[expose] def divU {n : Nat} (a b : BitVec n) : BitVec n :=
  if b == 0 then BitVec.allOnes n else a / b

/-- RISC-V signed remainder: `b = 0 → a`, `INT_MIN % -1 → 0`. -/
@[expose] def remS {n : Nat} (a b : BitVec n) : BitVec n :=
  if b == 0 then a
  else if a == BitVec.intMin n && b == BitVec.allOnes n then 0
  else a.srem b

/-- RISC-V unsigned remainder: `b = 0 → a`. -/
@[expose] def remU {n : Nat} (a b : BitVec n) : BitVec n :=
  if b == 0 then a else a % b

/-- Exact RISC-V M-extension division/remainder edge-case theorem (`64`-bit & `32`-bit W forms). -/
theorem rv64_mext_div_edge_cases (a : BitVec 64) (a32 : BitVec 32) :
    divS a 0#64 = BitVec.allOnes 64 ∧
    divU a 0#64 = BitVec.allOnes 64 ∧
    remS a 0#64 = a ∧
    remU a 0#64 = a ∧
    divS (BitVec.intMin 64) (BitVec.allOnes 64) = BitVec.intMin 64 ∧
    remS (BitVec.intMin 64) (BitVec.allOnes 64) = 0#64 ∧
    divS a32 0#32 = BitVec.allOnes 32 ∧
    remS (BitVec.intMin 32) (BitVec.allOnes 32) = 0#32 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [divS, divU, remS, remU] <;> decide

@[expose] def rvBit (c : Bool) : Rv64Word := if c then 1#64 else 0#64

@[expose] def Rv64ROp.eval : Rv64ROp → Rv64Word → Rv64Word → Rv64Word
  | .add,  a, b => a + b
  | .sub,  a, b => a - b
  | .sll,  a, b => a <<< b.extractLsb' 0 6
  | .slt,  a, b => rvBit (a.slt b)
  | .sltu, a, b => rvBit (a.ult b)
  | .xor,  a, b => a ^^^ b
  | .srl,  a, b => a >>> b.extractLsb' 0 6
  | .sra,  a, b => a.sshiftRight' (b.extractLsb' 0 6)
  | .or,   a, b => a ||| b
  | .and,  a, b => a &&& b

@[expose] def Rv64IOp.eval : Rv64IOp → Rv64Word → BitVec 12 → Rv64Word
  | .addi,  a, i => a + i.signExtend 64
  | .slti,  a, i => rvBit (a.slt (i.signExtend 64))
  | .sltiu, a, i => rvBit (a.ult (i.signExtend 64))
  | .xori,  a, i => a ^^^ i.signExtend 64
  | .ori,   a, i => a ||| i.signExtend 64
  | .andi,  a, i => a &&& i.signExtend 64

@[expose] def Rv64SOp.eval : Rv64SOp → Rv64Word → BitVec 6 → Rv64Word
  | .slli, a, s => a <<< s
  | .srli, a, s => a >>> s
  | .srai, a, s => a.sshiftRight' s

@[expose] def Rv64SOp.evalW : Rv64SOp → Rv64Word → BitVec 5 → Rv64Word
  | .slli, a, s => sext32 (lo32 a <<< s)
  | .srli, a, s => sext32 (lo32 a >>> s)
  | .srai, a, s => sext32 ((lo32 a).sshiftRight' s)

@[expose] def Rv64RWOp.eval : Rv64RWOp → Rv64Word → Rv64Word → Rv64Word
  | .addw, a, b => sext32 (lo32 a + lo32 b)
  | .subw, a, b => sext32 (lo32 a - lo32 b)
  | .sllw, a, b => sext32 (lo32 a <<< b.extractLsb' 0 5)
  | .srlw, a, b => sext32 (lo32 a >>> b.extractLsb' 0 5)
  | .sraw, a, b => sext32 ((lo32 a).sshiftRight' (b.extractLsb' 0 5))

@[expose] def addiwEval (a : Rv64Word) (i : BitVec 12) : Rv64Word :=
  sext32 (lo32 a + i.signExtend 32)

@[expose] def uimm (i : BitVec 20) : Rv64Word :=
  sext32 (i ++ (0 : BitVec 12))

@[expose] def Rv64BOp.cond : Rv64BOp → Rv64Word → Rv64Word → Bool
  | .beq,  a, b => a == b
  | .bne,  a, b => a != b
  | .blt,  a, b => a.slt b
  | .bge,  a, b => !a.slt b
  | .bltu, a, b => a.ult b
  | .bgeu, a, b => !a.ult b

@[expose] def Rv64MOp.eval : Rv64MOp → Rv64Word → Rv64Word → Rv64Word
  | .mul,    a, b => a * b
  | .mulh,   a, b => (a.signExtend 128 * b.signExtend 128).extractLsb' 64 64
  | .mulhsu, a, b => (a.signExtend 128 * b.setWidth 128).extractLsb' 64 64
  | .mulhu,  a, b => (a.setWidth 128 * b.setWidth 128).extractLsb' 64 64
  | .div,    a, b => divS a b
  | .divu,   a, b => divU a b
  | .rem,    a, b => remS a b
  | .remu,   a, b => remU a b

@[expose] def Rv64MWOp.eval : Rv64MWOp → Rv64Word → Rv64Word → Rv64Word
  | .mulw,  a, b => sext32 (lo32 a * lo32 b)
  | .divw,  a, b => sext32 (divS (lo32 a) (lo32 b))
  | .divuw, a, b => sext32 (divU (lo32 a) (lo32 b))
  | .remw,  a, b => sext32 (remS (lo32 a) (lo32 b))
  | .remuw, a, b => sext32 (remU (lo32 a) (lo32 b))

@[expose] def Rv64LOp.bytes : Rv64LOp → Nat
  | .lb | .lbu => 1 | .lh | .lhu => 2 | .lw | .lwu => 4 | .ld => 8

@[expose] def Rv64SWidth.bytes : Rv64SWidth → Nat
  | .sb => 1 | .sh => 2 | .sw => 4 | .sd => 8

/-! ### 2.2 Real 32-Bit Little-Endian RV64IM+H Binary Decoder & Encoder -/

@[expose] def rvOpcode (w : BitVec 32) : BitVec 7 := w.extractLsb' 0 7
@[expose] def rvRdF    (w : BitVec 32) : BitVec 5 := w.extractLsb' 7 5
@[expose] def rvFunct3 (w : BitVec 32) : BitVec 3 := w.extractLsb' 12 3
@[expose] def rvRs1F   (w : BitVec 32) : BitVec 5 := w.extractLsb' 15 5
@[expose] def rvRs2F   (w : BitVec 32) : BitVec 5 := w.extractLsb' 20 5
@[expose] def rvFunct7 (w : BitVec 32) : BitVec 7 := w.extractLsb' 25 7

@[expose] def rvImmI (w : BitVec 32) : BitVec 12 := w.extractLsb' 20 12
@[expose] def rvImmS (w : BitVec 32) : BitVec 12 := w.extractLsb' 25 7 ++ w.extractLsb' 7 5
@[expose] def rvImmB (w : BitVec 32) : BitVec 13 :=
  w.extractLsb' 31 1 ++ w.extractLsb' 7 1 ++ w.extractLsb' 25 6 ++ w.extractLsb' 8 4 ++ (0 : BitVec 1)
@[expose] def rvImmU (w : BitVec 32) : BitVec 20 := w.extractLsb' 12 20
@[expose] def rvImmJ (w : BitVec 32) : BitVec 21 :=
  w.extractLsb' 31 1 ++ w.extractLsb' 12 8 ++ w.extractLsb' 20 1 ++ w.extractLsb' 21 10 ++ (0 : BitVec 1)

@[expose] def decodeRv64Op (f7 : BitVec 7) (f3 : BitVec 3) (rd rs1 rs2 : Rv64Gpr) :
    Option Rv64SailInstr :=
  match f7.toNat, f3.toNat with
  | 0,  0 => some (.rtype .add rd rs1 rs2)
  | 32, 0 => some (.rtype .sub rd rs1 rs2)
  | 0,  1 => some (.rtype .sll rd rs1 rs2)
  | 0,  2 => some (.rtype .slt rd rs1 rs2)
  | 0,  3 => some (.rtype .sltu rd rs1 rs2)
  | 0,  4 => some (.rtype .xor rd rs1 rs2)
  | 0,  5 => some (.rtype .srl rd rs1 rs2)
  | 32, 5 => some (.rtype .sra rd rs1 rs2)
  | 0,  6 => some (.rtype .or rd rs1 rs2)
  | 0,  7 => some (.rtype .and rd rs1 rs2)
  | 1,  0 => some (.mul .mul rd rs1 rs2)
  | 1,  1 => some (.mul .mulh rd rs1 rs2)
  | 1,  2 => some (.mul .mulhsu rd rs1 rs2)
  | 1,  3 => some (.mul .mulhu rd rs1 rs2)
  | 1,  4 => some (.mul .div rd rs1 rs2)
  | 1,  5 => some (.mul .divu rd rs1 rs2)
  | 1,  6 => some (.mul .rem rd rs1 rs2)
  | 1,  7 => some (.mul .remu rd rs1 rs2)
  | _,  _ => none

@[expose] def decodeRv64Op32 (f7 : BitVec 7) (f3 : BitVec 3) (rd rs1 rs2 : Rv64Gpr) :
    Option Rv64SailInstr :=
  match f7.toNat, f3.toNat with
  | 0,  0 => some (.rtypew .addw rd rs1 rs2)
  | 32, 0 => some (.rtypew .subw rd rs1 rs2)
  | 0,  1 => some (.rtypew .sllw rd rs1 rs2)
  | 0,  5 => some (.rtypew .srlw rd rs1 rs2)
  | 32, 5 => some (.rtypew .sraw rd rs1 rs2)
  | 1,  0 => some (.mulw .mulw rd rs1 rs2)
  | 1,  4 => some (.mulw .divw rd rs1 rs2)
  | 1,  5 => some (.mulw .divuw rd rs1 rs2)
  | 1,  6 => some (.mulw .remw rd rs1 rs2)
  | 1,  7 => some (.mulw .remuw rd rs1 rs2)
  | _,  _ => none

@[expose] def decodeRv64OpImm (imm : BitVec 12) (f3 : BitVec 3) (rd rs1 : Rv64Gpr) :
    Option Rv64SailInstr :=
  let f6 := imm.extractLsb' 6 6
  let sh := imm.extractLsb' 0 6
  match f3.toNat with
  | 0 => some (.itype .addi rd rs1 imm)
  | 2 => some (.itype .slti rd rs1 imm)
  | 3 => some (.itype .sltiu rd rs1 imm)
  | 4 => some (.itype .xori rd rs1 imm)
  | 6 => some (.itype .ori rd rs1 imm)
  | 7 => some (.itype .andi rd rs1 imm)
  | 1 => if f6 == 0#6 then some (.shiftiop .slli rd rs1 sh) else none
  | 5 => if f6 == 0#6 then some (.shiftiop .srli rd rs1 sh)
         else if f6 == 16#6 then some (.shiftiop .srai rd rs1 sh) else none
  | _ => none

@[expose] def decodeRv64OpImm32 (imm : BitVec 12) (f3 : BitVec 3) (rd rs1 : Rv64Gpr) :
    Option Rv64SailInstr :=
  let f7 := imm.extractLsb' 5 7
  let sh := imm.extractLsb' 0 5
  match f3.toNat with
  | 0 => some (.addiw rd rs1 imm)
  | 1 => if f7 == 0#7 then some (.shiftiwop .slli rd rs1 sh) else none
  | 5 => if f7 == 0#7 then some (.shiftiwop .srli rd rs1 sh)
         else if f7 == 32#7 then some (.shiftiwop .srai rd rs1 sh) else none
  | _ => none

@[expose] def decodeRv64Load (f3 : BitVec 3) : Option Rv64LOp :=
  match f3.toNat with
  | 0 => some .lb  | 1 => some .lh  | 2 => some .lw  | 3 => some .ld
  | 4 => some .lbu | 5 => some .lhu | 6 => some .lwu
  | _ => none

@[expose] def decodeRv64Store (f3 : BitVec 3) : Option Rv64SWidth :=
  match f3.toNat with
  | 0 => some .sb | 1 => some .sh | 2 => some .sw | 3 => some .sd
  | _ => none

@[expose] def decodeRv64Branch (f3 : BitVec 3) : Option Rv64BOp :=
  match f3.toNat with
  | 0 => some .beq  | 1 => some .bne  | 4 => some .blt  | 5 => some .bge
  | 6 => some .bltu | 7 => some .bgeu
  | _ => none

/-- Authoritative 32-bit little-endian RV64IM + H-extension instruction word decoder. -/
@[expose] def decodeRv64Word (word : UInt32) : Option Rv64SailInstr :=
  let w := word.toBitVec
  let rd  := (rvRdF w).toFin
  let rs1 := (rvRs1F w).toFin
  let rs2 := (rvRs2F w).toFin
  match (rvOpcode w).toNat with
  | 0x37 => some (.utype .lui rd (rvImmU w))
  | 0x17 => some (.utype .auipc rd (rvImmU w))
  | 0x6f => some (.jal rd (rvImmJ w))
  | 0x67 => if rvFunct3 w == 0#3 then some (.jalr rd rs1 (rvImmI w)) else none
  | 0x63 => (decodeRv64Branch (rvFunct3 w)).map fun op => .branch op rs1 rs2 (rvImmB w)
  | 0x03 => (decodeRv64Load (rvFunct3 w)).map fun op => .load op rd rs1 (rvImmI w)
  | 0x23 => (decodeRv64Store (rvFunct3 w)).map fun width => .store width rs1 rs2 (rvImmS w)
  | 0x13 => decodeRv64OpImm (rvImmI w) (rvFunct3 w) rd rs1
  | 0x1b => decodeRv64OpImm32 (rvImmI w) (rvFunct3 w) rd rs1
  | 0x33 => decodeRv64Op (rvFunct7 w) (rvFunct3 w) rd rs1 rs2
  | 0x3b => decodeRv64Op32 (rvFunct7 w) (rvFunct3 w) rd rs1 rs2
  | 0x0f => if rvFunct3 w == 0#3 then some .fence else none
  | 0x73 =>
    if w == 0x10200073#32 then some .sret
    else if w == 0x00000073#32 then some .ecall
    else
      match (rvFunct3 w).toNat with
      | 1 => (decodeCsrAddr (rvImmI w)).map fun csr => .csrrw rd rs1 csr
      | 2 => (decodeCsrAddr (rvImmI w)).map fun csr => .csrrs rd rs1 csr
      | _ => none
  | _ => none

@[expose] def rvRegBits (r : Rv64Gpr) : BitVec 5 := BitVec.ofFin r

/-- 32-bit RV64IM+H encoder matching `decodeRv64Word`. -/
@[expose] def encR (f7 : BitVec 7) (rs2 rs1 : Rv64Gpr) (f3 : BitVec 3) (rd : Rv64Gpr)
    (opc : BitVec 7) : UInt32 :=
  UInt32.ofBitVec (f7 ++ rvRegBits rs2 ++ rvRegBits rs1 ++ f3 ++ rvRegBits rd ++ opc)

@[expose] def encI (imm : BitVec 12) (rs1 : Rv64Gpr) (f3 : BitVec 3) (rd : Rv64Gpr)
    (opc : BitVec 7) : UInt32 :=
  UInt32.ofBitVec (imm ++ rvRegBits rs1 ++ f3 ++ rvRegBits rd ++ opc)

@[expose] def encS (imm : BitVec 12) (rs2 rs1 : Rv64Gpr) (f3 : BitVec 3) (opc : BitVec 7) : UInt32 :=
  UInt32.ofBitVec (imm.extractLsb' 5 7 ++ rvRegBits rs2 ++ rvRegBits rs1 ++
    f3 ++ imm.extractLsb' 0 5 ++ opc)

@[expose] def encB (imm : BitVec 13) (rs2 rs1 : Rv64Gpr) (f3 : BitVec 3) (opc : BitVec 7) : UInt32 :=
  UInt32.ofBitVec (imm.extractLsb' 12 1 ++ imm.extractLsb' 5 6 ++ rvRegBits rs2 ++
    rvRegBits rs1 ++ f3 ++ imm.extractLsb' 1 4 ++ imm.extractLsb' 11 1 ++ opc)

@[expose] def encU (imm : BitVec 20) (rd : Rv64Gpr) (opc : BitVec 7) : UInt32 :=
  UInt32.ofBitVec (imm ++ rvRegBits rd ++ opc)

@[expose] def encJ (imm : BitVec 21) (rd : Rv64Gpr) (opc : BitVec 7) : UInt32 :=
  UInt32.ofBitVec (imm.extractLsb' 20 1 ++ imm.extractLsb' 1 10 ++ imm.extractLsb' 11 1 ++
    imm.extractLsb' 12 8 ++ rvRegBits rd ++ opc)

@[expose] def encodeRv64Word : Rv64SailInstr → UInt32
  | .rtype op rd rs1 rs2 =>
    let f7 : BitVec 7 := match op with | .sub | .sra => 32#7 | _ => 0#7
    let f3 : BitVec 3 := match op with
      | .add | .sub => 0#3 | .sll => 1#3 | .slt => 2#3 | .sltu => 3#3 | .xor => 4#3
      | .srl | .sra => 5#3 | .or => 6#3 | .and => 7#3
    encR f7 rs2 rs1 f3 rd 0x33#7
  | .itype op rd rs1 imm =>
    let f3 : BitVec 3 := match op with
      | .addi => 0#3 | .slti => 2#3 | .sltiu => 3#3 | .xori => 4#3 | .ori => 6#3 | .andi => 7#3
    encI imm rs1 f3 rd 0x13#7
  | .shiftiop op rd rs1 sh =>
    let f3 : BitVec 3 := match op with | .slli => 1#3 | _ => 5#3
    let f6 : BitVec 6 := match op with | .srai => 16#6 | _ => 0#6
    encI (f6 ++ sh) rs1 f3 rd 0x13#7
  | .rtypew op rd rs1 rs2 =>
    let f7 : BitVec 7 := match op with | .subw | .sraw => 32#7 | _ => 0#7
    let f3 : BitVec 3 := match op with
      | .addw | .subw => 0#3 | .sllw => 1#3 | .srlw | .sraw => 5#3
    encR f7 rs2 rs1 f3 rd 0x3b#7
  | .shiftiwop op rd rs1 sh =>
    let f3 : BitVec 3 := match op with | .slli => 1#3 | _ => 5#3
    let f6 : BitVec 6 := match op with | .srai => 16#6 | _ => 0#6
    encI (f6 ++ (0 : BitVec 1) ++ sh) rs1 f3 rd 0x1b#7
  | .addiw rd rs1 imm => encI imm rs1 0#3 rd 0x1b#7
  | .utype .lui rd imm => encU imm rd 0x37#7
  | .utype .auipc rd imm => encU imm rd 0x17#7
  | .jal rd imm => encJ imm rd 0x6f#7
  | .jalr rd rs1 imm => encI imm rs1 0#3 rd 0x67#7
  | .branch op rs1 rs2 imm =>
    let f3 : BitVec 3 := match op with
      | .beq => 0#3 | .bne => 1#3 | .blt => 4#3 | .bge => 5#3 | .bltu => 6#3 | .bgeu => 7#3
    encB imm rs2 rs1 f3 0x63#7
  | .load op rd rs1 imm =>
    let f3 : BitVec 3 := match op with
      | .lb => 0#3 | .lh => 1#3 | .lw => 2#3 | .ld => 3#3
      | .lbu => 4#3 | .lhu => 5#3 | .lwu => 6#3
    encI imm rs1 f3 rd 0x03#7
  | .store width rs1 rs2 imm =>
    let f3 : BitVec 3 := match width with | .sb => 0#3 | .sh => 1#3 | .sw => 2#3 | .sd => 3#3
    encS imm rs2 rs1 f3 0x23#7
  | .mul op rd rs1 rs2 =>
    let f3 : BitVec 3 := match op with
      | .mul => 0#3 | .mulh => 1#3 | .mulhsu => 2#3 | .mulhu => 3#3
      | .div => 4#3 | .divu => 5#3 | .rem => 6#3 | .remu => 7#3
    encR 1#7 rs2 rs1 f3 rd 0x33#7
  | .mulw op rd rs1 rs2 =>
    let f3 : BitVec 3 := match op with
      | .mulw => 0#3 | .divw => 4#3 | .divuw => 5#3 | .remw => 6#3 | .remuw => 7#3
    encR 1#7 rs2 rs1 f3 rd 0x3b#7
  | .csrrw rd rs1 csr => encI (encodeCsrAddr csr) rs1 1#3 rd 0x73#7
  | .csrrs rd rs1 csr => encI (encodeCsrAddr csr) rs1 2#3 rd 0x73#7
  | .sret => 0x10200073
  | .ecall => 0x00000073
  | .vsToHsTrap _ _ _ => 0  -- injected exception, no instruction encoding
  | .fence => 0x0ff0000f

/-- Decoder round-trip verification across R, I, W, M, Load, Store, Branch, JAL/JALR, CSR, & SRET. -/
theorem decodeRv64Word_encode_formats_witness :
    decodeRv64Word (encodeRv64Word (.rtype .add ⟨10, by decide⟩ ⟨11, by decide⟩ ⟨12, by decide⟩)) =
      some (.rtype .add ⟨10, by decide⟩ ⟨11, by decide⟩ ⟨12, by decide⟩) ∧
    decodeRv64Word (encodeRv64Word (.mul .div ⟨5, by decide⟩ ⟨6, by decide⟩ ⟨7, by decide⟩)) =
      some (.mul .div ⟨5, by decide⟩ ⟨6, by decide⟩ ⟨7, by decide⟩) ∧
    decodeRv64Word (encodeRv64Word (.mulw .remw ⟨5, by decide⟩ ⟨6, by decide⟩ ⟨7, by decide⟩)) =
      some (.mulw .remw ⟨5, by decide⟩ ⟨6, by decide⟩ ⟨7, by decide⟩) ∧
    decodeRv64Word (encodeRv64Word (.load .lw ⟨10, by decide⟩ ⟨11, by decide⟩ 16#12)) =
      some (.load .lw ⟨10, by decide⟩ ⟨11, by decide⟩ 16#12) ∧
    decodeRv64Word (encodeRv64Word (.store .sd ⟨11, by decide⟩ ⟨10, by decide⟩ 24#12)) =
      some (.store .sd ⟨11, by decide⟩ ⟨10, by decide⟩ 24#12) ∧
    decodeRv64Word (encodeRv64Word (.branch .bne ⟨10, by decide⟩ ⟨11, by decide⟩ 16#13)) =
      some (.branch .bne ⟨10, by decide⟩ ⟨11, by decide⟩ 16#13) ∧
    decodeRv64Word (encodeRv64Word (.csrrw ⟨10, by decide⟩ ⟨11, by decide⟩ .hstatus)) =
      some (.csrrw ⟨10, by decide⟩ ⟨11, by decide⟩ .hstatus) ∧
    decodeRv64Word (encodeRv64Word .ecall) = some .ecall ∧
    decodeRv64Word (encodeRv64Word .sret) = some .sret := by
  decide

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
  | guest | host | physical
  deriving DecidableEq, Repr

@[expose] def accessMode (regs : Rv64SailReg → Rv64Word) : Rv64AccessMode :=
  if regs .priv == 3#64 then .physical
  else if regs .vBit == 1#64 then .guest else .host

@[expose] def translateGuest (m : Rv64SailMem) (va : Nat) : Option (Nat × PageTranslation) :=
  match m.tlbOpt with
  | none => walkTwoStage m.vsSpec m.gSpec m.vsRoot m.gRoot m.phys va
  | some lut =>
    let size := 2 ^ m.vsSpec.pageOffsetBits
    match lookupTlbLut (va / size) lut with
    | some (some pt) => some (pt.physPageBase + va % size, pt)
    | _ => none

/-- Validate the entire translated span before reading or committing any byte.
The physical mode uses XLEN address arithmetic and has no page boundary. -/
@[expose] def rv64SailTranslate (m : Rv64SailMem) (mode : Rv64AccessMode) (va bytes : Nat) :
    Option (Nat × PageTranslation) :=
  match mode with
  | .physical => some (va, ⟨va - va % 4096, true, true, true⟩)
  | .host =>
    if va % 4096 + bytes > 4096 || !isCanonicalSv39Vaddr (UInt64.ofNat va) then none
    else
      match (walkOneStagePageTrace sv39Spec m.hostRoot m.phys (va / 4096)).1 with
      | some pt => some (pt.physPageBase + va % 4096, pt)
      | none => none
  | .guest =>
    let size := 2 ^ m.vsSpec.pageOffsetBits
    if va % size + bytes > size || !isCanonicalSv39Vaddr (UInt64.ofNat va) then none
    else translateGuest m va

/-- The physical backing store is indexed by aligned byte addresses, including PTEs. -/
@[expose] def physBase (a : Nat) : Nat := (a % 2^64 / 8) * 8

@[expose] def readPhysBytes (mem : PhysMem) (a : Nat) : Nat → Rv64Word
  | 0 => 0
  | n + 1 =>
    let byte := (mem (physBase a)).toBitVec.extractLsb' (8 * (a % 8)) 8
    byte.setWidth 64 ||| (readPhysBytes mem (a + 1) n <<< 8)

@[expose] def writePhysBytes (mem : PhysMem) (a : Nat) (val : Rv64Word) : Nat → PhysMem
  | 0 => mem
  | n + 1 =>
    let shift := 8 * (a % 8)
    let old := (mem (physBase a)).toBitVec
    let word := (old &&& ~~~(0xff#64 <<< shift)) ||| ((val &&& 0xff#64) <<< shift)
    writePhysBytes (writeMem mem (physBase a) word.toUInt64) (a + 1) (val >>> 8) n

@[expose] def loadSubwordPhys (lop : Rv64LOp) (phys : PhysMem) (paddr : Nat) : Rv64Word :=
  let raw := readPhysBytes phys paddr lop.bytes
  match lop with
  | .lb => (raw.setWidth 8).signExtend 64
  | .lh => (raw.setWidth 16).signExtend 64
  | .lw => (raw.setWidth 32).signExtend 64
  | .ld | .lbu | .lhu | .lwu => raw

@[expose] def storeSubwordPhys (width : Rv64SWidth) (phys : PhysMem) (paddr : Nat)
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
@[expose] def faultJumpMisaligned : Nat := 20
@[expose] def faultIllegalInstr   : Nat := 21
@[expose] def faultFetchMisaligned : Nat := 22

/-- Concrete RV64IM+H machine state (`pc`, 32 GPRs + 12 CSRs, `Rv64SailMem`, instruction image, meter). -/
structure Rv64SailState where
  pc    : Rv64Word
  regs  : Rv64SailReg → Rv64Word
  mem   : Rv64SailMem
  code  : Rv64Word → Option UInt32
  meter : Nat

/-- Decode the 32-bit little-endian instruction word at `s.pc` (requires 4-byte aligned `pc`). -/
@[expose] def rv64SailFetch (s : Rv64SailState) : Option Rv64SailInstr :=
  if aligned4 s.pc then
    match s.code s.pc with
    | none => none
    | some w => decodeRv64Word w
  else
    none

@[expose] def ecallCause (vBit priv : Rv64Word) : Rv64Word :=
  if priv == 3 then 11 else if priv == 0 then 8 else if vBit == 1 then 10 else 9

/-- Trap into HS. SPVP changes only on a trap from a virtualized mode. -/
@[expose] def enterHs (s : Rv64SailState) (cause tval htval : Rv64Word) :
    IsaStepOutcome Rv64SailState Unit :=
  let r := normRegs s.regs
  if decide (1 ≤ s.meter) then
    let h := setHstatusSpv (r .hstatus) (r .vBit)
    let h' := if r .vBit == 1#64 then setHstatusSpvp h (r .priv) else h
    let r := writeRegRaw (writeRegRaw r .priv 1#64) .vBit 0#64
    let r := writeRegRaw r .sstatus (setSstatusSpp (r .sstatus) (s.regs .priv))
    let r := writeRegRaw (writeRegRaw r .hstatus h') .htval htval
    let r := writeRegRaw (writeRegRaw (writeRegRaw r .stval tval) .sepc s.pc) .scause cause
    .next { s with pc := s.regs .stvec, regs := r, meter := s.meter - 1 }
  else .fault faultOutOfMeter

/-- Authoritative reference step for `Rv64SailState` matching `RvLift.Isa.Sem` + H-extension CSRs. -/
@[expose] def rv64SailRefExec (s : Rv64SailState) (instr : Rv64SailInstr) :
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
    | none => .fault faultMemAccess
    | some (paddr, pt) =>
      if pt.permR then
        if decide (2 ≤ s.meter) then
          let loaded := loadSubwordPhys lop s.mem.phys paddr
          .next { s with pc := s.pc + 4#64, regs := writeGpr regs0 rd loaded, meter := s.meter - 2 }
        else .fault faultOutOfMeter
      else .fault faultMemAccess
  | .store width rs1 rs2 imm =>
    let vaddr := (readGpr regs0 rs1 + imm.signExtend 64).toNat
    match rv64SailTranslate s.mem (accessMode regs0) vaddr width.bytes with
    | none => .fault faultMemAccess
    | some (paddr, pt) =>
      if pt.permW then
        if decide (2 ≤ s.meter) then
          let phys' := storeSubwordPhys width s.mem.phys paddr (readGpr regs0 rs2)
          .next { s with pc := s.pc + 4#64, regs := regs0,
                         mem := { s.mem with phys := phys' }, meter := s.meter - 2 }
        else .fault faultOutOfMeter
      else .fault faultMemAccess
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
  | .csrrw rd rs1 csr =>
    if decide (1 ≤ s.meter) then
      let oldCsr := regs0 (csrToReg csr)
      let newCsr := readGpr regs0 rs1
      let regs1 := writeRegRaw regs0 (csrToReg csr) newCsr
      let regs2 := writeGpr regs1 rd oldCsr
      .next { s with pc := s.pc + 4#64, regs := regs2, meter := s.meter - 1 }
    else .fault faultOutOfMeter
  | .csrrs rd rs1 csr =>
    if decide (1 ≤ s.meter) then
      let oldCsr := regs0 (csrToReg csr)
      let mask := readGpr regs0 rs1
      let regs1 := writeRegRaw regs0 (csrToReg csr) (oldCsr ||| mask)
      let regs2 := writeGpr regs1 rd oldCsr
      .next { s with pc := s.pc + 4#64, regs := regs2, meter := s.meter - 1 }
    else .fault faultOutOfMeter
  | .ecall => enterHs s (ecallCause (regs0 .vBit) (regs0 .priv)) 0 0
  | .vsToHsTrap cause tval htval => enterHs s cause tval htval
  | .sret =>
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

@[expose] def rv64SailRefStep (s : Rv64SailState) : IsaStepOutcome Rv64SailState Unit :=
  match rv64SailFetch s with
  | none =>
    if aligned4 s.pc then .fault faultIllegalInstr else .fault faultFetchMisaligned
  | some instr => rv64SailRefExec s instr

/-- Authoritative `Aurora.Lift.Machine` instance for `Sail` `RV64IM+H`. -/
abbrev rv64SailMachine : Aurora.Lift.Machine where
  State  := Rv64SailState
  Op     := Rv64SailInstr
  EnvReq := Unit
  fetch  := rv64SailFetch
  step   := rv64SailRefStep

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
  simp only [rv64SailRefExec, enterHs, decide_eq_true h, ↓reduceIte]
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
      t.regs .vsstatus = s.regs .vsstatus ∧ accessMode t.regs = .host ∧
      (t.regs .hstatus).getLsbD 7 = true ∧
      (t.regs .hstatus).getLsbD 8 = (s.regs .priv != 0#64) ∧
      (t.regs .sstatus).getLsbD 8 = (s.regs .priv != 0#64)
    | _ => False := by
  simp only [rv64SailRefExec, enterHs, decide_eq_true h, ↓reduceIte]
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
  simp only [rv64SailRefExec, enterHs, hM1, ↓reduceIte]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  let hs := setHstatusSpv (s.regs .hstatus) (s.regs .vBit)
  let hs' := if s.regs .vBit == 1#64 then setHstatusSpvp hs (s.regs .priv) else hs
  have hv : extractHstatusSpv hs' = s.regs .vBit := by
    rcases hVBit with hv | hv <;>
      simp only [hs', hs, hv, extractHstatusSpv, getBit64, setHstatusSpvp, setHstatusSpv,
        beq_self_eq_true, ↓reduceIte, getBit64_setBitMask_8_preserves_7, getBit64_setBitMask_7] <;> rfl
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

/-! ### 4.1 `rv64SailSig : MachineSig` & Certified `rv64SailTable` -/

inductive Rv64SailOp1 where
  | add4
  | addImm12      (imm : BitVec 12)
  | addImm13      (imm : BitVec 13)
  | addImm21      (imm : BitVec 21)
  | addUimm       (imm : BitVec 20)
  | jalrTarget    (imm : BitVec 12)
  | iop           (op : Rv64IOp) (imm : BitVec 12)
  | sop           (op : Rv64SOp) (sh : BitVec 6)
  | sopW          (op : Rv64SOp) (sh : BitVec 5)
  | addiw         (imm : BitVec 12)
  | extractSpv
  | extractSpp
  deriving DecidableEq, Repr

inductive Rv64SailOp2 where
  | rop           (op : Rv64ROp)
  | rwop          (op : Rv64RWOp)
  | mop           (op : Rv64MOp)
  | mwop          (op : Rv64MWOp)
  | bitOr
  | ecallCause
  | setHstatSpv
  | setHstatSpvp
  | setSstatSpp
  deriving DecidableEq, Repr

inductive Rv64SailPredOp where
  | bop           (op : Rv64BOp)
  | aligned4Pred
  deriving DecidableEq, Repr

/-- Concrete `Aurora.Lift.MachineSig` for full `Sail` `RV64IM+H` over `Aul4.walkTwoStage`. -/
abbrev rv64SailSig : Aurora.Lift.MachineSig where
  Reg        := Rv64SailReg
  Word       := Rv64Word
  Addr       := Rv64Word
  Mem        := Rv64SailMem
  Op1        := Rv64SailOp1
  Op2        := Rv64SailOp2
  PredOp     := Rv64SailPredOp
  LoadOp     := Rv64AccessMode × Rv64LOp
  StoreOp    := Rv64AccessMode × Rv64SWidth
  regEq      := fun a b => decide (a = b)
  regEq_iff  := fun _ _ => decide_eq_true_iff
  addrEq     := fun a b => decide (a = b)
  addrEq_iff := fun _ _ => decide_eq_true_iff
  zeroWord   := 0#64
  addrOfWord := id
  wordOfAddr := id
  evalOp1    := fun op w =>
    match op with
    | .add4           => w + 4#64
    | .addImm12 imm   => w + imm.signExtend 64
    | .addImm13 imm   => w + imm.signExtend 64
    | .addImm21 imm   => w + imm.signExtend 64
    | .addUimm imm    => w + uimm imm
    | .jalrTarget imm => (w + imm.signExtend 64) &&& (~~~1#64)
    | .iop o imm      => o.eval w imm
    | .sop o sh       => o.eval w sh
    | .sopW o sh      => o.evalW w sh
    | .addiw imm      => addiwEval w imm
    | .extractSpv     => extractHstatusSpv w
    | .extractSpp     => extractSstatusSpp w
  evalOp2    := fun op a b =>
    match op with
    | .rop o        => o.eval a b
    | .rwop o       => o.eval a b
    | .mop o        => o.eval a b
    | .mwop o       => o.eval a b
    | .bitOr        => a ||| b
    | .ecallCause   => ecallCause a b
    | .setHstatSpv  => setHstatusSpv a b
    | .setHstatSpvp => setHstatusSpvp a b
    | .setSstatSpp  => setSstatusSpp a b
  doitOp1    := fun _ => true
  doitOp2    := fun op =>
    match op with
    | .mop .div | .mop .divu | .mop .rem | .mop .remu
    | .mwop .divw | .mwop .divuw | .mwop .remw | .mwop .remuw => false
    | _ => true
  evalPred   := fun p a b =>
    match p with
    | .bop o        => o.cond a b
    | .aligned4Pred => aligned4 a
  doitPred   := fun _ => true
  evalLoad   := fun (mode, lop) m addr =>
    match rv64SailTranslate m mode addr.toNat lop.bytes with
    | none => none
    | some (a, pt) =>
      if pt.permR then some (loadSubwordPhys lop m.phys a, [(BitVec.ofNat 64 a, lop.bytes)], 1)
      else none
  evalStore  := fun (mode, width) m addr val =>
    match rv64SailTranslate m mode addr.toNat width.bytes with
    | none => none
    | some (a, pt) =>
      if pt.permW then
        some ({ m with phys := storeSubwordPhys width m.phys a val },
          [(BitVec.ofNat 64 a, width.bytes)], 1)
      else none

/-- Read GPR `r` as a `StepTerm rv64SailSig` (`x0` hardwired to `.const 0#64`). -/
@[expose] def gprTerm (r : Rv64Gpr) : StepTerm rv64SailSig :=
  if r == ⟨0, by decide⟩ then .const 0#64 else .reg (.gpr r)

/-- Conditional register write list skipping `x0`. -/
@[expose] def gprWriteList (rd : Rv64Gpr) (val : StepTerm rv64SailSig) :
    List (Rv64SailReg × StepTerm rv64SailSig) :=
  if rd == ⟨0, by decide⟩ then [] else [(.gpr rd, val)]

/-- Bind the effective address once. Only the selected arm can initiate a walk. -/
@[expose] def accessRegion (rs1 : Rv64Gpr) (imm : BitVec 12)
    (body : Rv64AccessMode → StepRegion rv64SailSig Unit) : StepRegion rv64SailSig Unit :=
  .letVal .neg (.un (.addImm12 imm) (gprTerm rs1))
    (.gammaMux (.cmp (.bop .beq) (.reg .priv) (.const 3#64)) (body .physical)
      (.gammaMux (.cmp (.bop .beq) (.reg .vBit) (.const 1#64)) (body .guest) (body .host)))

@[expose] def trapRegion (cause : StepTerm rv64SailSig) (tval htval : Rv64Word) :
    StepRegion rv64SailSig Unit :=
  let h : StepTerm rv64SailSig := .bin .setHstatSpv (.reg .hstatus) (.reg .vBit)
  let h' : StepTerm rv64SailSig := .select (.bop .beq) (.reg .vBit) (.const 1#64)
    (.bin .setHstatSpvp h (.reg .priv)) h
  .commit [(.scause, cause), (.sepc, .pc), (.stval, .const tval), (.htval, .const htval),
    (.hstatus, h'), (.sstatus, .bin .setSstatSpp (.reg .sstatus) (.reg .priv)),
    (.vBit, .const 0#64), (.priv, .const 1#64)] [] 1 (.jump (.reg .stvec))

/-- Full reflected `StepRegion` semantics for EVERY `Rv64SailInstr` constructor. -/
@[expose] def rv64SailSem : Rv64SailInstr → StepRegion rv64SailSig Unit
  | .rtype op rd rs1 rs2 =>
    .commit (gprWriteList rd (.bin (.rop op) (gprTerm rs1) (gprTerm rs2))) [] 1 (.jump (.un .add4 .pc))
  | .itype op rd rs1 imm =>
    .commit (gprWriteList rd (.un (.iop op imm) (gprTerm rs1))) [] 1 (.jump (.un .add4 .pc))
  | .shiftiop op rd rs1 sh =>
    .commit (gprWriteList rd (.un (.sop op sh) (gprTerm rs1))) [] 1 (.jump (.un .add4 .pc))
  | .rtypew op rd rs1 rs2 =>
    .commit (gprWriteList rd (.bin (.rwop op) (gprTerm rs1) (gprTerm rs2))) [] 1 (.jump (.un .add4 .pc))
  | .shiftiwop op rd rs1 sh =>
    .commit (gprWriteList rd (.un (.sopW op sh) (gprTerm rs1))) [] 1 (.jump (.un .add4 .pc))
  | .addiw rd rs1 imm =>
    .commit (gprWriteList rd (.un (.addiw imm) (gprTerm rs1))) [] 1 (.jump (.un .add4 .pc))
  | .utype .lui rd imm =>
    .commit (gprWriteList rd (.const (uimm imm))) [] 1 (.jump (.un .add4 .pc))
  | .utype .auipc rd imm =>
    .commit (gprWriteList rd (.un (.addUimm imm) .pc)) [] 1 (.jump (.un .add4 .pc))
  | .mul op rd rs1 rs2 =>
    .commit (gprWriteList rd (.bin (.mop op) (gprTerm rs1) (gprTerm rs2))) [] 1 (.jump (.un .add4 .pc))
  | .mulw op rd rs1 rs2 =>
    .commit (gprWriteList rd (.bin (.mwop op) (gprTerm rs1) (gprTerm rs2))) [] 1 (.jump (.un .add4 .pc))
  | .load lop rd rs1 imm =>
    accessRegion rs1 imm fun mode =>
      .letLoad .pos (mode, lop) (.bvar 0)
        (.commit (gprWriteList rd (.bvar 0)) [] 1 (.jump (.un .add4 .pc)))
  | .store width rs1 rs2 imm =>
    accessRegion rs1 imm fun mode =>
      .commit [] [((mode, width), .bvar 0, gprTerm rs2)] 1 (.jump (.un .add4 .pc))
  | .branch op rs1 rs2 imm =>
    let tgt : StepTerm rv64SailSig := .un (.addImm13 imm) .pc
    .gammaMux (.cmp (.bop op) (gprTerm rs1) (gprTerm rs2))
      (.gammaMux (.cmp .aligned4Pred tgt (.const 0#64))
        (.commit [] [] 1 (.jump tgt))
        (.commit [] [] 1 (.fault faultJumpMisaligned)))
      (.commit [] [] 1 (.jump (.un .add4 .pc)))
  | .jal rd imm =>
    let tgt : StepTerm rv64SailSig := .un (.addImm21 imm) .pc
    .gammaMux (.cmp .aligned4Pred tgt (.const 0#64))
      (.commit (gprWriteList rd (.un .add4 .pc)) [] 1 (.jump tgt))
      (.commit [] [] 1 (.fault faultJumpMisaligned))
  | .jalr rd rs1 imm =>
    let tgt : StepTerm rv64SailSig := .un (.jalrTarget imm) (gprTerm rs1)
    .gammaMux (.cmp .aligned4Pred tgt (.const 0#64))
      (.commit (gprWriteList rd (.un .add4 .pc)) [] 1 (.jump tgt))
      (.commit [] [] 1 (.fault faultJumpMisaligned))
  | .csrrw rd rs1 csr =>
    let csrReg := csrToReg csr
    let writes := gprWriteList rd (.reg csrReg) ++ [(csrReg, gprTerm rs1)]
    .commit writes [] 1 (.jump (.un .add4 .pc))
  | .csrrs rd rs1 csr =>
    let csrReg := csrToReg csr
    let writes := gprWriteList rd (.reg csrReg) ++ [(csrReg, .bin .bitOr (.reg csrReg) (gprTerm rs1))]
    .commit writes [] 1 (.jump (.un .add4 .pc))
  | .ecall => trapRegion (.bin .ecallCause (.reg .vBit) (.reg .priv)) 0 0
  | .vsToHsTrap cause tval htval => trapRegion (.const cause) tval htval
  | .sret =>
    .gammaMux (.cmp .aligned4Pred (.reg .sepc) (.const 0#64))
      (.commit
        [ (.vBit, .un .extractSpv (.reg .hstatus)),
          (.priv, .un .extractSpp (.reg .sstatus)) ]
        [] 1 (.jump (.reg .sepc)))
      (.commit [] [] 1 (.fault faultJumpMisaligned))
  | .fence =>
    .commit [] [] 1 (.jump (.un .add4 .pc))

/-- Encode `Rv64SailState` into `rv64SailSig.Val` (normalizing `x0 = 0#64`). -/
@[expose] def rv64SailEnc (s : Rv64SailState) : rv64SailSig.Val where
  pc    := s.pc
  regs  := normRegs s.regs
  mem   := s.mem
  meter := s.meter

private theorem normRegs_fixed (r : Rv64SailReg → Rv64Word) (hz : r (.gpr 0) = 0) :
    normRegs r = r := by
  funext q
  unfold normRegs
  split
  · rename_i h
    rw [beq_iff_eq.mp h]
    exact hz.symm
  · rfl

private theorem normRegs_idemp (regs : Rv64SailReg → Rv64Word) :
    normRegs (normRegs regs) = normRegs regs := normRegs_fixed _ rfl

private theorem writeGpr_zero (regs : Rv64SailReg → Rv64Word) (r : Rv64Gpr) (v : Rv64Word) :
    writeGpr regs r v (.gpr 0) = regs (.gpr 0) := by
  unfold writeGpr
  split
  · rfl
  · rename_i h
    have hn : Rv64SailReg.gpr 0 ≠ .gpr r := by
      intro he
      exact h (beq_iff_eq.mpr (Rv64SailReg.gpr.inj he).symm)
    simp only [decide_eq_true_eq, hn, ↓reduceIte]

private theorem normRegs_writeGpr (regs : Rv64SailReg → Rv64Word) (r : Rv64Gpr) (v : Rv64Word) :
    normRegs (writeGpr (normRegs regs) r v) = writeGpr (normRegs regs) r v :=
  normRegs_fixed _ (writeGpr_zero _ _ _)

private theorem normRegs_writeGpr_after_csr (regs : Rv64SailReg → Rv64Word)
    (csr : Rv64CsrId) (rd : Rv64Gpr) (vCsr vRd : Rv64Word) :
    normRegs (writeGpr (writeRegRaw (normRegs regs) (csrToReg csr) vCsr) rd vRd) =
      writeGpr (writeRegRaw (normRegs regs) (csrToReg csr) vCsr) rd vRd := by
  apply normRegs_fixed
  rw [writeGpr_zero]
  cases csr <;> rfl

private theorem evalTerm_gprTerm (v : rv64SailSig.Val) (env : List Rv64Word) (r : Rv64Gpr) :
    evalTerm v env (gprTerm r) = readGpr v.regs r := by
  unfold gprTerm readGpr
  cases h : (r == ⟨0, by decide⟩) <;> rfl

private theorem updateRegs_gprWriteList (regs : Rv64SailReg → Rv64Word)
    (v : rv64SailSig.Val) (env : List Rv64Word) (rd : Rv64Gpr) (t : StepTerm rv64SailSig) :
    updateRegs rv64SailSig regs ((gprWriteList rd t).map (fun p => (p.1, evalTerm v env p.2))) =
      writeGpr regs rd (evalTerm v env t) := by
  unfold gprWriteList writeGpr
  cases h : (rd == ⟨0, by decide⟩) <;> rfl

private theorem updateRegs_csrWriteList (regs : Rv64SailReg → Rv64Word)
    (v : rv64SailSig.Val) (env : List Rv64Word) (rd : Rv64Gpr) (csr : Rv64CsrId)
    (tRd tCsr : StepTerm rv64SailSig) :
    updateRegs rv64SailSig regs
      ((gprWriteList rd tRd ++ [(csrToReg csr, tCsr)]).map (fun p => (p.1, evalTerm v env p.2))) =
      writeGpr (writeRegRaw regs (csrToReg csr) (evalTerm v env tCsr)) rd (evalTerm v env tRd) := by
  unfold gprWriteList writeGpr writeRegRaw
  cases h : (rd == ⟨0, by decide⟩) <;> funext q <;> rfl

private theorem eval_accessRegion (v : rv64SailSig.Val) (rs : Rv64Gpr) (imm : BitVec 12)
    (body : Rv64AccessMode → StepRegion rv64SailSig Unit) :
    evalStepRegion (accessRegion rs imm body) v =
      evalStepRegionAux v [readGpr v.regs rs + imm.signExtend 64] [] 0 0 true (body (accessMode v.regs)) := by
  have hd : termDoitSafe (gprTerm rs) = true := by unfold gprTerm; split <;> rfl
  have ht : evalTerm v [] (.un (.addImm12 imm) (gprTerm rs)) =
      readGpr v.regs rs + imm.signExtend 64 := by
    rw [evalTerm, evalTerm_gprTerm]
    rfl
  unfold accessRegion evalStepRegion
  rw [evalStepRegionAux, ht]
  have hd' : termDoitSafe (StepTerm.un (Sig := rv64SailSig) (.addImm12 imm) (gprTerm rs)) =
      true := by rw [termDoitSafe, hd]; rfl
  rw [hd']
  dsimp only [evalStepRegionAux, evalPred, evalTerm, rv64SailSig, Rv64BOp.cond, accessMode]
  cases (v.regs .priv == 3#64) <;> cases (v.regs .vBit == 1#64) <;> rfl

private theorem eval_load (v : rv64SailSig.Val) (op : Rv64LOp) (rd rs : Rv64Gpr) (imm : BitVec 12) :
    evalStepRegion (rv64SailSem (.load op rd rs imm)) v =
      let va := (readGpr v.regs rs + imm.signExtend 64).toNat
      let obs : IsaStepObs Rv64Word := ⟨v.pc, [], true, true, 1⟩
      match rv64SailTranslate v.mem (accessMode v.regs) va op.bytes with
      | none => (.fault faultMemAccess, obs)
      | some (a, pt) =>
        if pt.permR then
          let obs := { obs with memAccesses := [(BitVec.ofNat 64 a, op.bytes)] }
          if decide (2 ≤ v.meter) then
            (.next { v with pc := v.pc + 4,
              regs := writeGpr v.regs rd (loadSubwordPhys op v.mem.phys a), meter := v.meter - 2 }, obs)
          else (.fault faultOutOfMeter, obs)
        else (.fault faultMemAccess, obs) := by
  rw [rv64SailSem, eval_accessRegion]
  unfold gprWriteList writeGpr
  cases (rd == ⟨0, by decide⟩) <;>
    dsimp only [evalStepRegionAux, evalCommitStores, evalTerm, listGetD, rv64SailSig, id] <;>
    cases rv64SailTranslate v.mem (accessMode v.regs)
      (readGpr v.regs rs + imm.signExtend 64).toNat op.bytes with
    | none => rfl
    | some pair =>
      obtain ⟨a, pt⟩ := pair
      cases pt.permR <;> cases hm : decide (2 ≤ v.meter) <;>
        simp only [Nat.zero_add, Nat.add_zero, hm, ↓reduceIte, Bool.false_eq_true] <;> rfl

private theorem eval_store (v : rv64SailSig.Val) (w : Rv64SWidth) (rs rt : Rv64Gpr) (imm : BitVec 12) :
    evalStepRegion (rv64SailSem (.store w rs rt imm)) v =
      let va := (readGpr v.regs rs + imm.signExtend 64).toNat
      let obs : IsaStepObs Rv64Word := ⟨v.pc, [], true, true, 0⟩
      match rv64SailTranslate v.mem (accessMode v.regs) va w.bytes with
      | none => (.fault faultMemAccess, obs)
      | some (a, pt) =>
        if pt.permW then
          let obs := { obs with memAccesses := [(BitVec.ofNat 64 a, w.bytes)] }
          if decide (2 ≤ v.meter) then
            let phys := storeSubwordPhys w v.mem.phys a (readGpr v.regs rt)
            (.next { v with pc := v.pc + 4, mem := { v.mem with phys }, meter := v.meter - 2 }, obs)
          else (.fault faultOutOfMeter, obs)
        else (.fault faultMemAccess, obs) := by
  rw [rv64SailSem, eval_accessRegion]
  have hd : termDoitSafe (gprTerm rt) = true := by unfold gprTerm; split <;> rfl
  simp only [evalStepRegionAux, evalCommitStores, evalTerm_gprTerm, evalTerm, listGetD, hd]
  dsimp only [rv64SailSig, id]
  cases rv64SailTranslate v.mem (accessMode v.regs)
    (readGpr v.regs rs + imm.signExtend 64).toNat w.bytes with
  | none => rfl
  | some pair =>
    obtain ⟨a, pt⟩ := pair
    cases pt.permW <;> cases hm : decide (2 ≤ v.meter) <;>
      simp only [Nat.zero_add, Nat.add_zero, hm, ↓reduceIte, Bool.false_eq_true] <;> rfl

private theorem trap_sound (s : Rv64SailState) (cause : StepTerm rv64SailSig) (tv ht : Rv64Word) :
    (enterHs s (evalTerm (rv64SailEnc s) [] cause) tv ht).mapState rv64SailEnc =
      (evalStepRegion (trapRegion cause tv ht) (rv64SailEnc s)).1 := by
  dsimp only [enterHs, trapRegion, evalStepRegion, evalStepRegionAux, evalCommitStores, rv64SailEnc]
  cases decide (1 ≤ s.meter) with
  | false => rfl
  | true =>
    congr 1
    apply congrArg (fun r => MachineSig.Val.mk (Sig := rv64SailSig) (s.regs .stvec) r s.mem (s.meter - 1))
    exact normRegs_fixed _ rfl

set_option maxHeartbeats 800000 in
private theorem rv64SailExec_sound (s : Rv64SailState) (op : Rv64SailInstr) :
    (rv64SailRefExec s op).mapState rv64SailEnc =
      (evalStepRegion (rv64SailSem op) (rv64SailEnc s)).1 := by
  cases op with
  | load lop rd rs imm =>
    rw [eval_load]
    dsimp only [rv64SailRefExec, rv64SailEnc]
    cases rv64SailTranslate s.mem (accessMode (normRegs s.regs))
      (readGpr (normRegs s.regs) rs + imm.signExtend 64).toNat lop.bytes with
    | none => rfl
    | some pair =>
      obtain ⟨a, pt⟩ := pair
      cases pt.permR <;> cases decide (2 ≤ s.meter) <;> first | rfl | exact
        congrArg (fun r => IsaStepOutcome.next (EnvReq := Unit)
          (MachineSig.Val.mk (Sig := rv64SailSig) _ r _ _)) (normRegs_writeGpr _ _ _)
  | store w rs rt imm =>
    rw [eval_store]
    dsimp only [rv64SailRefExec, rv64SailEnc]
    cases rv64SailTranslate s.mem (accessMode (normRegs s.regs))
      (readGpr (normRegs s.regs) rs + imm.signExtend 64).toNat w.bytes with
    | none => rfl
    | some pair =>
      obtain ⟨a, pt⟩ := pair
      cases pt.permW <;> cases decide (2 ≤ s.meter) <;> first | rfl | exact
        congrArg (fun r => IsaStepOutcome.next (EnvReq := Unit)
          (MachineSig.Val.mk (Sig := rv64SailSig) _ r _ _)) (normRegs_idemp _)
  | ecall => exact trap_sound s (.bin .ecallCause (.reg .vBit) (.reg .priv)) 0 0
  | vsToHsTrap cause tv ht => exact trap_sound s (.const cause) tv ht
  | csrrw .. | csrrs .. =>
    simp only [rv64SailRefExec, rv64SailSem, evalStepRegion, evalStepRegionAux,
      evalCommitStores, updateRegs_csrWriteList, evalTerm, evalTerm_gprTerm, rv64SailEnc]
    cases hm : decide (1 ≤ s.meter) <;>
      simp only [hm, Bool.false_eq_true, ↓reduceIte, IsaStepOutcome.mapState, rv64SailEnc,
        normRegs_writeGpr_after_csr] <;> rfl
  | sret =>
    dsimp only [rv64SailRefExec, rv64SailSem, evalStepRegion, evalStepRegionAux,
      evalPred, evalTerm, evalCommitStores, rv64SailEnc, rv64SailSig]
    cases aligned4 (normRegs s.regs .sepc) <;> cases decide (1 ≤ s.meter) <;> first
      | rfl
      | exact congrArg (fun r => IsaStepOutcome.next (EnvReq := Unit)
          (MachineSig.Val.mk (Sig := rv64SailSig) _ r _ _)) (normRegs_fixed _ rfl)
  | branch .. | jal .. | jalr .. | rtype .. | itype .. | shiftiop .. | rtypew ..
  | shiftiwop .. | addiw .. | utype .. | mul .. | mulw .. | fence =>
    first | cases ‹Rv64UOp› | skip
    all_goals
      simp only [rv64SailRefExec, rv64SailSem, evalStepRegion, evalStepRegionAux,
        evalCommitStores, updateRegs_gprWriteList, evalTerm, evalPred, evalTerm_gprTerm,
        rv64SailEnc, List.map_nil, updateRegs, Nat.zero_add, Nat.add_zero]
      dsimp only [rv64SailSig, id]
      (repeat' split) <;>
        simp only [IsaStepOutcome.mapState, rv64SailEnc, normRegs_idemp, normRegs_writeGpr] <;> rfl

@[expose] def rv64SailTable : Aurora.Lift.Table rv64SailMachine rv64SailSig where
  enc := rv64SailEnc
  sem := rv64SailSem
  sound := by
    intro s op h
    change rv64SailFetch s = some op at h
    change (rv64SailRefStep s).mapState rv64SailEnc = _
    unfold rv64SailRefStep
    rw [h]
    exact rv64SailExec_sound s op

/-! ## 5. Multi-Instruction Hoisted `Sv39 × Sv39x4` TLB Equivalence (`rv64Sail_hoisted_tlb_equiv`) -/

/-- Agreement invariant between full 15-read `Sv39×Sv39x4` execution (`vFull`) and 1-lookup hoisted
TLB LUT execution (`vHoist`) across multi-instruction RV64IM+H traces. -/
@[expose] def SailHoistedAgree (vsRoot gRoot : Nat) (mem₀ : PhysMem) (lut : TlbLut)
    (vFull vHoist : rv64SailSig.Val) : Prop :=
  vFull.pc = vHoist.pc ∧
  vFull.regs = vHoist.regs ∧
  vFull.meter = vHoist.meter ∧
  vFull.mem.vsSpec = sv39Spec ∧
  vFull.mem.gSpec = sv39x4Spec ∧
  vFull.mem.vsRoot = vsRoot ∧
  vFull.mem.gRoot = gRoot ∧
  vFull.mem.tlbOpt = none ∧
  vHoist.mem.vsSpec = sv39Spec ∧
  vHoist.mem.gSpec = sv39x4Spec ∧
  vHoist.mem.vsRoot = vsRoot ∧
  vHoist.mem.gRoot = gRoot ∧
  vHoist.mem.tlbOpt = some lut ∧
  vFull.mem.phys = vHoist.mem.phys ∧
  (∀ vpn : Nat,
    walkTwoStagePageTrace sv39Spec sv39x4Spec vsRoot gRoot vFull.mem.phys vpn =
      walkTwoStagePageTrace sv39Spec sv39x4Spec vsRoot gRoot mem₀ vpn)

/-- Coverage & `StoresDisjointFromPtes` compatibility condition tying a straight-line/guarded
RV64IM+H instruction sequence to `regionOps : List RegionOp`. -/
@[expose] def SailBlockCoveredByRegion (vsRoot gRoot : Nat) (mem₀ : PhysMem)
    (regionOps : List RegionOp) : List Rv64SailInstr → rv64SailSig.Val → Prop
  | [], _ => True
  | instr :: rest, v =>
    (match instr with
     | .load _ _ rs1 imm =>
       let va := (readGpr v.regs rs1 + imm.signExtend 64).toNat
       RegionOp.load va ∈ regionOps
     | .store _ rs1 rs2 imm =>
       let va := (readGpr v.regs rs1 + imm.signExtend 64).toNat
       (∃ sv, RegionOp.store va sv ∈ regionOps) ∧
       (∀ paddr pt, walkTwoStage sv39Spec sv39x4Spec vsRoot gRoot mem₀ va = some (paddr, pt) →
         paddr % 8 = 0)
     | _ => True) ∧
    (∀ v' obs, evalStepRegion (rv64SailSem instr) v = (.next v', obs) →
      SailBlockCoveredByRegion vsRoot gRoot mem₀ regionOps rest v')

private theorem lookupTlbLut_build_mem (vsRoot gRoot : Nat) (mem₀ : PhysMem)
    (ops : List RegionOp) (vpn : Nat) (hIn : vpn ∈ touchedVpns sv39Spec.pageOffsetBits ops) :
    lookupTlbLut vpn (buildHoistedTlbLut sv39Spec sv39x4Spec vsRoot gRoot mem₀ ops) =
      some (walkTwoStagePageTrace sv39Spec sv39x4Spec vsRoot gRoot mem₀ vpn).1 := by
  unfold buildHoistedTlbLut
  induction (touchedVpns sv39Spec.pageOffsetBits ops) with
  | nil => cases hIn
  | cons q qs ih =>
    unfold List.map lookupTlbLut
    by_cases hEq : vpn = q
    · subst hEq; simp
    · simp only [hEq, ↓reduceIte]
      cases List.mem_cons.mp hIn with
      | inl h => exact absurd h hEq
      | inr hTail => exact ih hTail

private theorem mem_insertUnique_self (vpn : Nat) :
    (xs : List Nat) → vpn ∈ insertUniqueVpn vpn xs
  | [] => .head _
  | x :: xs => by
    unfold insertUniqueVpn
    by_cases h : vpn = x
    · subst h; simp only [↓reduceIte]; exact .head _
    · simp only [h, ↓reduceIte]; exact .tail _ (mem_insertUnique_self vpn xs)

private theorem mem_insertUnique_of_mem (vpn y : Nat) :
    (xs : List Nat) → y ∈ xs → y ∈ insertUniqueVpn vpn xs
  | [], h => by cases h
  | x :: xs, h => by
    unfold insertUniqueVpn
    by_cases hEq : vpn = x
    · simp only [hEq, ↓reduceIte]; exact h
    · simp only [hEq, ↓reduceIte]
      cases List.mem_cons.mp h with
      | inl hx => subst hx; exact .head _
      | inr ht => exact .tail _ (mem_insertUnique_of_mem vpn y xs ht)

private theorem touchedVpns_of_load (pageOff : Nat) :
    (ops : List RegionOp) → (va : Nat) → RegionOp.load va ∈ ops →
    (va / (2 ^ pageOff)) ∈ touchedVpns pageOff ops
  | [], _, h => by cases h
  | op :: rest, va, h => by
    cases List.mem_cons.mp h with
    | inl hEq => subst hEq; unfold touchedVpns; exact mem_insertUnique_self _ _
    | inr hTl =>
      have ih := touchedVpns_of_load pageOff rest va hTl
      unfold touchedVpns
      cases op with
      | load _ | store _ _ => exact mem_insertUnique_of_mem _ _ _ ih
      | aluStep _ | sfenceVma | hfenceVvma | hfenceGvma => exact ih

private theorem touchedVpns_of_store (pageOff : Nat) :
    (ops : List RegionOp) → (va : Nat) → (sv : UInt64) → RegionOp.store va sv ∈ ops →
    (va / (2 ^ pageOff)) ∈ touchedVpns pageOff ops
  | [], _, _, h => by cases h
  | op :: rest, va, sv, h => by
    cases List.mem_cons.mp h with
    | inl hEq => subst hEq; unfold touchedVpns; exact mem_insertUnique_self _ _
    | inr hTl =>
      have ih := touchedVpns_of_store pageOff rest va sv hTl
      unfold touchedVpns
      cases op with
      | load _ | store _ _ => exact mem_insertUnique_of_mem _ _ _ ih
      | aluStep _ | sfenceVma | hfenceVvma | hfenceGvma => exact ih

private theorem rv64SailTranslate_hoisted_eq
    (vsRoot gRoot : Nat) (mem₀ : PhysMem) (regionOps : List RegionOp)
    (vFull vHoist : rv64SailSig.Val) (va : Nat)
    (hAg : SailHoistedAgree vsRoot gRoot mem₀
      (buildHoistedTlbLut sv39Spec sv39x4Spec vsRoot gRoot mem₀ regionOps) vFull vHoist)
    (hVpn : (va / (2 ^ sv39Spec.pageOffsetBits)) ∈ touchedVpns sv39Spec.pageOffsetBits regionOps) :
    rv64SailTranslate vHoist.mem va = rv64SailTranslate vFull.mem va := by
  rcases hAg with ⟨_, _, _, hFvs, hFg, hFvsR, hFgR, hFtlb, hHvs, hHg, hHvsR, hHgR, hHtlb, _, hTr⟩
  unfold rv64SailTranslate walkTwoStage
  rw [hHtlb, hFtlb, hHvs, hFvs, hFg, hFvsR, hFgR]
  dsimp only
  rw [lookupTlbLut_build_mem vsRoot gRoot mem₀ regionOps _ hVpn, hTr]

/-- Execute a list of decoded RV64IM+H instructions sequentially over `rv64SailTable`, collecting
exact `IsaStepObs Rv64Word` traces. -/
@[expose] def runRv64SailInstrs :
    List Rv64SailInstr → rv64SailSig.Val → Option (rv64SailSig.Val × List (IsaStepObs Rv64Word))
  | [], v => some (v, [])
  | instr :: rest, v =>
    let outObs := evalStepRegion (rv64SailTable.sem instr) v
    match outObs.1 with
    | .next v' =>
      match runRv64SailInstrs rest v' with
      | none => none
      | some (vFinal, trTail) => some (vFinal, outObs.2 :: trTail)
    | .envCall _ _ | .halted _ _ | .fault _ => none

/-- True iff a `StepRegion` contains zero `letLoad` nodes and zero `.commit` store operations. -/
@[expose] def isMemFreeRegion {Sig : MachineSig} {E : Type} : StepRegion Sig E → Bool
  | .letVal _ _ body       => isMemFreeRegion body
  | .letLoad _ _ _ _       => false
  | .specCapCheck _ body   => isMemFreeRegion body
  | .gammaMux _ a b        => isMemFreeRegion a && isMemFreeRegion b
  | .commit _ stores _ _   => stores.isEmpty

private theorem evalTerm_eq_of_pc_regs {Sig : MachineSig} (v₁ v₂ : Sig.Val)
    (hPc : v₁.pc = v₂.pc) (hRegs : v₁.regs = v₂.regs) (env : List Sig.Word) :
    (t : StepTerm Sig) → evalTerm v₁ env t = evalTerm v₂ env t
  | .reg _ => by simp [evalTerm, hRegs]
  | .pc => by simp [evalTerm, hPc]
  | .const _ => rfl
  | .bvar _ => rfl
  | .un op a => congrArg (Sig.evalOp1 op) (evalTerm_eq_of_pc_regs v₁ v₂ hPc hRegs env a)
  | .bin op a b => by
    simp only [evalTerm, evalTerm_eq_of_pc_regs v₁ v₂ hPc hRegs env a,
      evalTerm_eq_of_pc_regs v₁ v₂ hPc hRegs env b]
  | .select op c₁ c₂ t₁ t₂ => by
    simp only [evalTerm, evalTerm_eq_of_pc_regs v₁ v₂ hPc hRegs env c₁,
      evalTerm_eq_of_pc_regs v₁ v₂ hPc hRegs env c₂,
      evalTerm_eq_of_pc_regs v₁ v₂ hPc hRegs env t₁,
      evalTerm_eq_of_pc_regs v₁ v₂ hPc hRegs env t₂]

private theorem evalPred_eq_of_pc_regs {Sig : MachineSig} (v₁ v₂ : Sig.Val)
    (hPc : v₁.pc = v₂.pc) (hRegs : v₁.regs = v₂.regs) (env : List Sig.Word) :
    (p : StepPred Sig) → evalPred v₁ env p = evalPred v₂ env p
  | .litBool _ => rfl
  | .cmp op a b => by
    simp only [evalPred, evalTerm_eq_of_pc_regs v₁ v₂ hPc hRegs env a,
      evalTerm_eq_of_pc_regs v₁ v₂ hPc hRegs env b]
  | .pnot p => congrArg (!·) (evalPred_eq_of_pc_regs v₁ v₂ hPc hRegs env p)
  | .pand p q => by
    simp only [evalPred, evalPred_eq_of_pc_regs v₁ v₂ hPc hRegs env p,
      evalPred_eq_of_pc_regs v₁ v₂ hPc hRegs env q]
  | .por p q => by
    simp only [evalPred, evalPred_eq_of_pc_regs v₁ v₂ hPc hRegs env p,
      evalPred_eq_of_pc_regs v₁ v₂ hPc hRegs env q]

private theorem evalStepRegionAux_memFree_agree {Sig : MachineSig} {E : Type}
    (v₁ v₂ : Sig.Val) (hPc : v₁.pc = v₂.pc) (hRegs : v₁.regs = v₂.regs) (hMet : v₁.meter = v₂.meter) :
    (reg : StepRegion Sig E) → isMemFreeRegion reg = true →
    (env : List Sig.Word) → (revSpans : List (Sig.Addr × Nat)) →
    (accCost accCommits : Nat) → (accDoit : Bool) →
    (v₁' : Sig.Val) → (obs : IsaStepObs Sig.Addr) →
    evalStepRegionAux v₁ env revSpans accCost accCommits accDoit reg = (.next v₁', obs) →
    evalStepRegionAux v₂ env revSpans accCost accCommits accDoit reg =
      (.next { v₁' with mem := v₂.mem }, obs) ∧ v₁'.mem = v₁.mem
  | .letVal pol rhs body, hFree, env, revSpans, accCost, accCommits, accDoit, v₁', obs, hStep => by
    unfold evalStepRegionAux at hStep ⊢
    rw [evalTerm_eq_of_pc_regs v₁ v₂ hPc hRegs env rhs] at hStep
    exact evalStepRegionAux_memFree_agree v₁ v₂ hPc hRegs hMet body hFree _ _ _ _ _ v₁' obs hStep
  | .letLoad _ _ _ _, hFree, _, _, _, _, _, _, _, _ => by cases hFree
  | .specCapCheck guard body, hFree, env, revSpans, accCost, accCommits, accDoit, v₁', obs, hStep => by
    unfold evalStepRegionAux at hStep ⊢
    rw [evalPred_eq_of_pc_regs v₁ v₂ hPc hRegs env guard] at hStep
    cases hG : evalPred v₂ env guard with
    | false => rw [hG] at hStep; simp only [Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
    | true =>
      rw [hG] at hStep
      simp only [↓reduceIte] at hStep ⊢
      exact evalStepRegionAux_memFree_agree v₁ v₂ hPc hRegs hMet body hFree _ _ _ _ _ v₁' obs hStep
  | .gammaMux guard a b, hFree, env, revSpans, accCost, accCommits, accDoit, v₁', obs, hStep => by
    simp only [isMemFreeRegion, Bool.and_eq_true] at hFree
    unfold evalStepRegionAux at hStep ⊢
    rw [evalPred_eq_of_pc_regs v₁ v₂ hPc hRegs env guard] at hStep
    cases hG : evalPred v₂ env guard with
    | true =>
      rw [hG] at hStep
      simp only [↓reduceIte] at hStep ⊢
      exact evalStepRegionAux_memFree_agree v₁ v₂ hPc hRegs hMet a hFree.1 _ _ _ _ _ v₁' obs hStep
    | false =>
      rw [hG] at hStep
      simp only [Bool.false_eq_true, ↓reduceIte] at hStep ⊢
      exact evalStepRegionAux_memFree_agree v₁ v₂ hPc hRegs hMet b hFree.2 _ _ _ _ _ v₁' obs hStep
  | .commit writes stores baseCost next, hFree, env, revSpans, accCost, accCommits, accDoit, v₁', obs, hStep => by
    cases stores with
    | cons _ _ => cases hFree
    | nil =>
      unfold evalStepRegionAux at hStep ⊢
      dsimp only [evalCommitStores] at hStep ⊢
      have hMapEq : writes.map (fun p => (p.1, evalTerm v₁ env p.2)) =
          writes.map (fun p => (p.1, evalTerm v₂ env p.2)) := by
        apply List.map_congr_left
        intro p _
        exact congrArg (Prod.mk p.1) (evalTerm_eq_of_pc_regs v₁ v₂ hPc hRegs env p.2)
      rw [hMapEq, hRegs, hMet, hPc] at hStep
      cases hM : decide (accCost + baseCost + 0 ≤ v₂.meter) with
      | false => rw [hM] at hStep; simp only [Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
      | true =>
        rw [hM] at hStep
        simp only [↓reduceIte] at hStep ⊢
        cases next with
        | envCall _ _ | halt _ | haltWord _ _ | fault _ => cases hStep
        | jump target =>
          rw [evalTerm_eq_of_pc_regs v₁ v₂ hPc hRegs env target] at hStep
          simp only [Prod.mk.injEq, IsaStepOutcome.next.injEq] at hStep
          rcases hStep with ⟨rfl, rfl⟩
          exact ⟨rfl, rfl⟩

private theorem rv64Sail_step_hoisted_agree
    (vsRoot gRoot : Nat) (mem₀ : PhysMem) (regionOps : List RegionOp)
    (hDisjoint : StoresDisjointFromPtes sv39Spec sv39x4Spec vsRoot gRoot mem₀ regionOps)
    (instr : Rv64SailInstr) (vFull vHoist : rv64SailSig.Val)
    (hAg : SailHoistedAgree vsRoot gRoot mem₀
      (buildHoistedTlbLut sv39Spec sv39x4Spec vsRoot gRoot mem₀ regionOps) vFull vHoist)
    (hCov : match instr with
      | .load _ _ rs1 imm =>
        RegionOp.load (readGpr vFull.regs rs1 + imm.signExtend 64).toNat ∈ regionOps
      | .store _ rs1 _ imm =>
        let va := (readGpr vFull.regs rs1 + imm.signExtend 64).toNat
        (∃ sv, RegionOp.store va sv ∈ regionOps) ∧
        (∀ paddr pt, walkTwoStage sv39Spec sv39x4Spec vsRoot gRoot mem₀ va = some (paddr, pt) →
          paddr % 8 = 0)
      | _ => True)
    (vFull' : rv64SailSig.Val) (obs : IsaStepObs Rv64Word)
    (hStep : evalStepRegion (rv64SailSem instr) vFull = (.next vFull', obs)) :
    ∃ vHoist',
      evalStepRegion (rv64SailSem instr) vHoist = (.next vHoist', obs) ∧
      SailHoistedAgree vsRoot gRoot mem₀
        (buildHoistedTlbLut sv39Spec sv39x4Spec vsRoot gRoot mem₀ regionOps) vFull' vHoist' := by
  have hAgCopy := hAg
  rcases hAg with ⟨hPc, hRegs, hMet, hFvs, hFg, hFvsR, hFgR, hFtlb,
    hHvs, hHg, hHvsR, hHgR, hHtlb, hPhys, hTr⟩
  cases instr with
  | load lop rd rs1 imm =>
    have hVpn := touchedVpns_of_load sv39Spec.pageOffsetBits regionOps _ hCov
    have hTransEq := rv64SailTranslate_hoisted_eq vsRoot gRoot mem₀ regionOps vFull vHoist _ hAgCopy hVpn
    unfold rv64SailSem evalStepRegion evalStepRegionAux at hStep ⊢
    dsimp only [evalTerm, rv64SailSig] at hStep ⊢
    rw [evalTerm_gprTerm] at hStep ⊢
    rw [← hRegs, hTransEq]
    cases hTrV : rv64SailTranslate vFull.mem (readGpr vFull.regs rs1 + imm.signExtend 64).toNat with
    | none => rw [hTrV] at hStep; cases hStep
    | some pair =>
      rcases pair with ⟨paddr, pt⟩
      rw [hTrV] at hStep
      cases hR : pt.permR with
      | false => rw [hR] at hStep; simp only [Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
      | true =>
        rw [hR] at hStep
        simp only [↓reduceIte, evalStepRegionAux, evalCommitStores, evalTerm,
          updateRegs_gprWriteList, rv64SailSig, listGetD, Nat.zero_add, Nat.add_zero] at hStep ⊢
        cases hM : decide (2 ≤ vFull.meter) with
        | false => rw [hM] at hStep; simp only [Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
        | true =>
          rw [hM] at hStep
          simp only [↓reduceIte, Prod.mk.injEq, IsaStepOutcome.next.injEq] at hStep
          rcases hStep with ⟨rfl, rfl⟩
          rw [← hPc, ← hMet, ← hPhys, hM]
          simp only [↓reduceIte]
          refine ⟨_, rfl, rfl, rfl, rfl, hFvs, hFg, hFvsR, hFgR, hFtlb,
            hHvs, hHg, hHvsR, hHgR, hHtlb, hPhys, hTr⟩
  | store width rs1 rs2 imm =>
    rcases hCov with ⟨⟨sv, hInStore⟩, hAl8⟩
    have hVpn := touchedVpns_of_store sv39Spec.pageOffsetBits regionOps _ sv hInStore
    have hTransEq := rv64SailTranslate_hoisted_eq vsRoot gRoot mem₀ regionOps vFull vHoist _ hAgCopy hVpn
    unfold rv64SailSem evalStepRegion evalStepRegionAux at hStep ⊢
    dsimp only [evalCommitStores, evalTerm, rv64SailSig] at hStep ⊢
    rw [evalTerm_gprTerm, evalTerm_gprTerm] at hStep ⊢
    rw [← hRegs, hTransEq]
    cases hTrV : rv64SailTranslate vFull.mem (readGpr vFull.regs rs1 + imm.signExtend 64).toNat with
    | none => rw [hTrV] at hStep; cases hStep
    | some pair =>
      rcases pair with ⟨paddr, pt⟩
      rw [hTrV] at hStep
      cases hW : pt.permW with
      | false => rw [hW] at hStep; simp only [Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
      | true =>
        rw [hW] at hStep
        simp only [↓reduceIte, List.map, updateRegs, Nat.zero_add, Nat.add_zero] at hStep ⊢
        cases hM : decide (2 ≤ vFull.meter) with
        | false => rw [hM] at hStep; simp only [Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
        | true =>
          rw [hM] at hStep
          simp only [↓reduceIte, Prod.mk.injEq, IsaStepOutcome.next.injEq] at hStep
          rcases hStep with ⟨rfl, rfl⟩
          rw [← hPc, ← hMet, ← hPhys, hM]
          simp only [↓reduceIte]
          have hWalk0 : walkTwoStage sv39Spec sv39x4Spec vsRoot gRoot mem₀
              (readGpr vFull.regs rs1 + imm.signExtend 64).toNat = some (paddr, pt) := by
            unfold rv64SailTranslate at hTrV
            rw [hFtlb, hFvs, hFg, hFvsR, hFgR] at hTrV
            unfold walkTwoStage at hTrV ⊢
            dsimp only at hTrV ⊢
            rw [hTr] at hTrV
            exact hTrV
          have hPAl : paddr % 8 = 0 := hAl8 paddr pt hWalk0
          have hBaseEq : (paddr / 8) * 8 = paddr := by omega
          have hNotPte0 : ¬ pteFootprint sv39Spec sv39x4Spec vsRoot gRoot mem₀ paddr :=
            hDisjoint _ sv paddr pt hInStore hWalk0 hW
          have hNotPteCur : ¬ pteFootprint sv39Spec sv39x4Spec vsRoot gRoot vFull.mem.phys paddr := by
            intro ⟨q, hq⟩
            rw [hTr q] at hq
            exact hNotPte0 ⟨q, hq⟩
          refine ⟨_, rfl, rfl, rfl, rfl, hFvs, hFg, hFvsR, hFgR, hFtlb,
            hHvs, hHg, hHvsR, hHgR, hHtlb, rfl, fun vpn => ?_⟩
          unfold storeSubwordPhys
          dsimp only
          rw [hBaseEq]
          rw [walkTwoStagePageTrace_writeMem_non_pte sv39Spec sv39x4Spec vsRoot gRoot
                vFull.mem.phys paddr _ hNotPteCur vpn]
          exact hTr vpn
  | rtype _ _ _ _ | itype _ _ _ _ | shiftiop _ _ _ _ | rtypew _ _ _ _ | shiftiwop _ _ _ _
  | addiw _ _ _ | utype _ _ _ | mul _ _ _ _ | mulw _ _ _ _ | branch _ _ _ _
  | jal _ _ | jalr _ _ _ | csrrw _ _ _ | csrrs _ _ _ | vsToHsTrap _ _ _ | sret | fence =>
    have hFree : isMemFreeRegion (rv64SailSem _) = true := by
      first
      | rfl
      | (cases ‹Rv64UOp› <;> rfl)
    obtain ⟨hEvalH, hMemEq⟩ := evalStepRegionAux_memFree_agree vFull vHoist hPc hRegs hMet
      (rv64SailSem _) hFree [] [] 0 0 true vFull' obs hStep
    refine ⟨{ vFull' with mem := vHoist.mem }, hEvalH, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_,
      hHvs, hHg, hHvsR, hHgR, hHtlb, ?_, ?_⟩
    · rw [hMemEq]; exact hFvs
    · rw [hMemEq]; exact hFg
    · rw [hMemEq]; exact hFvsR
    · rw [hMemEq]; exact hFgR
    · rw [hMemEq]; exact hFtlb
    · rw [hMemEq]; exact hPhys
    · intro vpn; rw [hMemEq]; exact hTr vpn

private theorem runRv64SailInstrs_hoisted_agree
    (vsRoot gRoot : Nat) (mem₀ : PhysMem) (regionOps : List RegionOp)
    (hDisjoint : StoresDisjointFromPtes sv39Spec sv39x4Spec vsRoot gRoot mem₀ regionOps) :
    (instrs : List Rv64SailInstr) → (vFull vHoist : rv64SailSig.Val) →
    SailHoistedAgree vsRoot gRoot mem₀
      (buildHoistedTlbLut sv39Spec sv39x4Spec vsRoot gRoot mem₀ regionOps) vFull vHoist →
    SailBlockCoveredByRegion vsRoot gRoot mem₀ regionOps instrs vFull →
    ∀ vFull' tr,
      runRv64SailInstrs instrs vFull = some (vFull', tr) →
      ∃ vHoist',
        runRv64SailInstrs instrs vHoist = some (vHoist', tr) ∧
        SailHoistedAgree vsRoot gRoot mem₀
          (buildHoistedTlbLut sv39Spec sv39x4Spec vsRoot gRoot mem₀ regionOps) vFull' vHoist'
  | [], vFull, vHoist, hAg, _, vFull', tr, hRun => by
    injection hRun with hPair
    rcases Prod.mk.inj hPair with ⟨rfl, rfl⟩
    exact ⟨vHoist, rfl, hAg⟩
  | instr :: rest, vFull, vHoist, hAg, ⟨hCovHead, hCovTail⟩, vFull', tr, hRun => by
    unfold runRv64SailInstrs at hRun ⊢
    change (let outObs := evalStepRegion (rv64SailSem instr) vFull; _) = some (vFull', tr) at hRun
    cases hStep : evalStepRegion (rv64SailSem instr) vFull with
    | mk out1 obs1 =>
      rw [hStep] at hRun
      cases out1 with
      | envCall _ _ | halted _ _ | fault _ => cases hRun
      | next vMidFull =>
        dsimp only at hRun
        cases hRest : runRv64SailInstrs rest vMidFull with
        | none => rw [hRest] at hRun; cases hRun
        | some tailPair =>
          rcases tailPair with ⟨vTailFull, trTail⟩
          rw [hRest] at hRun
          injection hRun with hPair
          rcases Prod.mk.inj hPair with ⟨rfl, rfl⟩
          obtain ⟨vMidHoist, hStepH, hAgMid⟩ :=
            rv64Sail_step_hoisted_agree vsRoot gRoot mem₀ regionOps hDisjoint
              instr vFull vHoist hAg hCovHead vMidFull obs1 hStep
          obtain ⟨vFinalHoist, hRestH, hAgFinal⟩ :=
            runRv64SailInstrs_hoisted_agree vsRoot gRoot mem₀ regionOps hDisjoint
              rest vMidFull vMidHoist hAgMid (hCovTail vMidFull obs1 hStep) vTailFull trTail hRest
          refine ⟨vFinalHoist, ?_, hAgFinal⟩
          change (let outObs := evalStepRegion (rv64SailSem instr) vHoist; _) = _
          rw [hStepH]
          dsimp only
          rw [hRestH]

/-- **Multi-Instruction Hoisted `Sv39 × Sv39x4` TLB Equivalence (`rv64Sail_hoisted_tlb_equiv`):**
For any multi-instruction RV64IM+H block `instrs` covered by `regionOps` whose guest stores satisfy
`Aul4.StoresDisjointFromPtes sv39Spec sv39x4Spec vsRoot gRoot mem₀ regionOps`, executing `instrs`
over `rv64SailTable` with the 1-lookup hoisted TLB `buildHoistedTlbLut` produces the **exact same
`IsaStepObs` trace `tr`, final PC, all 32 GPRs + 12 CSRs, meter, and physical memory** as running
the full 15-read `Aul4.walkTwoStage sv39Spec sv39x4Spec` walk on every load and store! -/
theorem rv64Sail_hoisted_tlb_equiv
    (vsRoot gRoot : Nat) (mem₀ : PhysMem) (regionOps : List RegionOp)
    (instrs : List Rv64SailInstr)
    (vFull vFull' : rv64SailSig.Val) (tr : List (IsaStepObs Rv64Word))
    (hMemInit : vFull.mem = { vsSpec := sv39Spec, gSpec := sv39x4Spec,
                              vsRoot := vsRoot, gRoot := gRoot,
                              phys := mem₀, tlbOpt := none })
    (hDisjoint : StoresDisjointFromPtes sv39Spec sv39x4Spec vsRoot gRoot mem₀ regionOps)
    (hCov : SailBlockCoveredByRegion vsRoot gRoot mem₀ regionOps instrs vFull)
    (hFullRun : runRv64SailInstrs instrs vFull = some (vFull', tr)) :
    let lut := buildHoistedTlbLut sv39Spec sv39x4Spec vsRoot gRoot mem₀ regionOps
    let vHoist : rv64SailSig.Val := { vFull with mem := { vFull.mem with tlbOpt := some lut } }
    ∃ vHoist' : rv64SailSig.Val,
      runRv64SailInstrs instrs vHoist = some (vHoist', tr) ∧
      vHoist'.pc = vFull'.pc ∧
      vHoist'.regs = vFull'.regs ∧
      vHoist'.meter = vFull'.meter ∧
      vHoist'.mem.phys = vFull'.mem.phys := by
  intro lut vHoist
  have hAg0 : SailHoistedAgree vsRoot gRoot mem₀ lut vFull vHoist := by
    refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩
    · rw [hMemInit]
    · rw [hMemInit]
    · rw [hMemInit]
    · rw [hMemInit]
    · rw [hMemInit]
    · rw [hMemInit]
    · rw [hMemInit]
    · rw [hMemInit]
    · rw [hMemInit]
    · intro vpn; rw [hMemInit]
  obtain ⟨vHoist', hRunH, hAgF⟩ :=
    runRv64SailInstrs_hoisted_agree vsRoot gRoot mem₀ regionOps hDisjoint
      instrs vFull vHoist hAg0 hCov vFull' tr hFullRun
  exact ⟨vHoist', hRunH, hAgF.1.symm, hAgF.2.1.symm, hAgF.2.2.1.symm,
    hAgF.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm⟩

/-- Closed witness establishing `SailHoistedAgree` and `SailBlockCoveredByRegion` are inhabited
(non-vacuity for `aurora-lint`). -/
theorem rv64Sail_hoisted_predicates_witness :
    let v : rv64SailSig.Val :=
      { pc := 0#64, regs := fun _ => 0#64,
        mem := { vsSpec := sv39Spec, gSpec := sv39x4Spec, vsRoot := 0x20000, gRoot := 0x10000,
                 phys := sampleTwoStageMem, tlbOpt := none },
        meter := 16 }
    let ops : List RegionOp := [.load 8]
    let lut := buildHoistedTlbLut sv39Spec sv39x4Spec 0x20000 0x10000 sampleTwoStageMem ops
    let vH : rv64SailSig.Val := { v with mem := { v.mem with tlbOpt := some lut } }
    SailHoistedAgree 0x20000 0x10000 sampleTwoStageMem lut v vH ∧
    SailBlockCoveredByRegion 0x20000 0x10000 sampleTwoStageMem ops
      [.load .ld ⟨10, by decide⟩ ⟨0, by decide⟩ 8#12] v := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩,
    ⟨.head _, fun _ _ _ => trivial⟩⟩

/-! ## 6. Concrete Staged RV64IM+H Workload `w1` Lowering to `Aurora.Core.Syntax.Term` -/

/-- Workload `w1` 4-instruction RV64IM+H staged block:
1. `pc = 0`:  `ADD  a0, a0, a1`
2. `pc = 4`:  `XOR  a0, a0, a2`
3. `pc = 8`:  `ADDI a1, a1, 8`
4. `pc = 12`: `XOR  a0, a0, a1` -/
@[expose] def rv64W1Code : Rv64Word → Option UInt32
  | 0#64  => some (encodeRv64Word (.rtype .add ⟨10, by decide⟩ ⟨10, by decide⟩ ⟨11, by decide⟩))
  | 4#64  => some (encodeRv64Word (.rtype .xor ⟨10, by decide⟩ ⟨10, by decide⟩ ⟨12, by decide⟩))
  | 8#64  => some (encodeRv64Word (.itype .addi ⟨11, by decide⟩ ⟨11, by decide⟩ 8#12))
  | 12#64 => some (encodeRv64Word (.rtype .xor ⟨10, by decide⟩ ⟨10, by decide⟩ ⟨11, by decide⟩))
  | _     => none

/-- Closed staged `Aurora.Core.Syntax.Term` lowering of Workload `w1` (`rv64W1Code`):
snapshots `a0` (id 10), `a1` (id 11), `a2` (id 12) and commits `(a0', a1', pc := entryPc + 16)`
in one simultaneous `.parCommit`. -/
@[expose] def rv64W1CoreTerm (entryPc : BitVec 64) :
    Aurora.Core.Syntax.Term stdAlgSig [] [] 0 0 .unit .pub :=
  .readReg 12 .omega ⟨by decide, by decide⟩ <|
  .readReg 11 .omega ⟨by decide, by decide⟩ <|
  .readReg 10 .omega ⟨by decide, by decide⟩ <|
  let a0e : Expr stdAlgSig [] (omegaCtx 3) (.word 64) .pub :=
    .deltaVar (deltaVarOmega 3 0 (by decide))
  let a1e : Expr stdAlgSig [] (omegaCtx 3) (.word 64) .pub :=
    .deltaVar (deltaVarOmega 3 1 (by decide))
  let a2e : Expr stdAlgSig [] (omegaCtx 3) (.word 64) .pub :=
    .deltaVar (deltaVarOmega 3 2 (by decide))
  let a1Next : Expr stdAlgSig [] (omegaCtx 3) (.word 64) .pub :=
    .bvBin .add (splitOmegaCtx 3) a1e (.litWord 8#64 (unusedOmegaCtx 3))
  let t0 : Expr stdAlgSig [] (omegaCtx 3) (.word 64) .pub :=
    .bvBin .add (splitOmegaCtx 3) a0e a1e
  let t1 : Expr stdAlgSig [] (omegaCtx 3) (.word 64) .pub :=
    .bvBin .bitXor (splitOmegaCtx 3) t0 a2e
  let a0Next : Expr stdAlgSig [] (omegaCtx 3) (.word 64) .pub :=
    .bvBin .bitXor (splitOmegaCtx 3) t1 a1Next
  let writes : RegWriteBatch stdAlgSig [] (omegaCtx 3) :=
    .cons (sec := .pub) 10 (splitOmegaCtx 3) a0Next
      (.cons (sec := .pub) 11 (splitOmegaCtx 3) a1Next
        (.nil (unusedOmegaCtx 3)))
  .parCommit (splitOmegaCtx 3) (splitOmegaCtx 3) writes
    (some (.litAddr (BitVec.add entryPc 16#64) (unusedOmegaCtx 3)))
    (fun _ => unusedOmegaCtx 3)
    (.ret (Nat.le_refl 0) (.litUnit (unusedOmegaCtx 3)))

/-- **Workload `w1` `Sail RV64IM+H` → `Aurora.Core.Syntax.Term` Exact Refinement
(`rv64W1CoreTerm_refines_rv64Sail`):**
For any initial `Rv64SailState` `s₀` at `pc = 0#64` with `meter ≥ 4` and any matching
`Aurora.Core.Syntax.MachineState` `st`, executing `rv64W1CoreTerm 0#64` produces the **exact same
`a0` (x10), `a1` (x11), and `pc`** as running 4 decoded RV64IM+H binary steps in `rv64SailMachine`! -/
theorem rv64W1CoreTerm_refines_rv64Sail (s₀ : Rv64SailState) (st : Aurora.Core.Syntax.MachineState)
    (hCode : s₀.code = rv64W1Code)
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
      st'.pc = sFinal.pc := by
  have hDec0 : decodeRv64Word (encodeRv64Word (.rtype .add ⟨10, by decide⟩ ⟨10, by decide⟩ ⟨11, by decide⟩)) =
      some (.rtype .add ⟨10, by decide⟩ ⟨10, by decide⟩ ⟨11, by decide⟩) := by decide
  have hDec1 : decodeRv64Word (encodeRv64Word (.rtype .xor ⟨10, by decide⟩ ⟨10, by decide⟩ ⟨12, by decide⟩)) =
      some (.rtype .xor ⟨10, by decide⟩ ⟨10, by decide⟩ ⟨12, by decide⟩) := by decide
  have hDec2 : decodeRv64Word (encodeRv64Word (.itype .addi ⟨11, by decide⟩ ⟨11, by decide⟩ 8#12)) =
      some (.itype .addi ⟨11, by decide⟩ ⟨11, by decide⟩ 8#12) := by decide
  have hDec3 : decodeRv64Word (encodeRv64Word (.rtype .xor ⟨10, by decide⟩ ⟨10, by decide⟩ ⟨11, by decide⟩)) =
      some (.rtype .xor ⟨10, by decide⟩ ⟨10, by decide⟩ ⟨11, by decide⟩) := by decide
  have hM1 : decide (1 ≤ s₀.meter) = true := decide_eq_true (by omega)
  have hM2 : decide (1 ≤ s₀.meter - 1) = true := decide_eq_true (by omega)
  have hM3 : decide (1 ≤ s₀.meter - 1 - 1) = true := decide_eq_true (by omega)
  have hM4 : decide (1 ≤ s₀.meter - 1 - 1 - 1) = true := decide_eq_true (by omega)
  let a0 := s₀.regs (.gpr ⟨10, by decide⟩)
  let a1 := s₀.regs (.gpr ⟨11, by decide⟩)
  let a2 := s₀.regs (.gpr ⟨12, by decide⟩)
  have hSign8 : (8#12 : BitVec 12).signExtend 64 = 8#64 := by decide
  have hRun : ∃ sFinal, runMachineSteps rv64SailMachine 4 s₀ = some sFinal ∧
      sFinal.regs (.gpr ⟨10, by decide⟩) = (((a0 + a1) ^^^ a2) ^^^ (a1 + 8#64)) ∧
      sFinal.regs (.gpr ⟨11, by decide⟩) = (a1 + 8#64) ∧
      sFinal.pc = 16#64 := by
    refine ⟨_, ?_, ?_, ?_, ?_⟩
    · unfold runMachineSteps rv64SailMachine rv64SailRefStep rv64SailFetch
      simp only [hCode, hPc, aligned4, rv64W1Code, hDec0, hDec1, hDec2, hDec3,
        rv64SailRefExec, hM1, hM2, hM3, hM4, ↓reduceIte,
        Rv64ROp.eval, Rv64IOp.eval, hSign8, readGpr, writeGpr, normRegs]
      rfl
    · simp only [writeGpr, readGpr, normRegs, a0, a1, a2]; rfl
    · simp only [writeGpr, readGpr, normRegs, a1]; rfl
    · rfl
  obtain ⟨sFinal, hSteps, hFA0, hFA1, hFPc⟩ := hRun
  refine ⟨sFinal, _, hSteps, rfl, ?_, ?_, ?_⟩
  · simp only [evalSem, evalExpr, evalRegWriteBatch, applyRegUpdates, splitDeltaEnv,
      splitOmegaCtx, splitEntryVal, lookupDelta, deltaVarOmega, mkEntryVal, evalBvBin,
      bvXor, hA0, hA1, hA2, hFA0, a0, a1, a2]
    rfl
  · simp only [evalSem, evalExpr, evalRegWriteBatch, applyRegUpdates, splitDeltaEnv,
      splitOmegaCtx, splitEntryVal, lookupDelta, deltaVarOmega, mkEntryVal, evalBvBin,
      hA1, hFA1, a1]
    rfl
  · simp only [evalSem, evalExpr, hFPc]
    rfl

end Aurora.Mounts.Rv64SailMount
