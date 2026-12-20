module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

/-! # RV64 integer and privileged registers, instructions, and arithmetic -/

set_option autoImplicit false

@[expose] public section
namespace Aurora.Mounts.Rv64SailMount

/-! ## 1. True 32-Register GPR Bank (`Fin 32`), `x0` Hardwiring, & H-Extension CSRs -/

/-- 32 architectural integer GPR indices (`x0 .. x31`). -/
abbrev Rv64Gpr := Fin 32

/-- XLEN = 64 architectural word. -/
abbrev Rv64Word := BitVec 64

/-- Sign-extend a 32-bit result to XLEN (RV64 W-ops, `LW`, `LUI`). -/
def sext32 (v : BitVec 32) : Rv64Word := v.signExtend 64

/-- Low 32 bits of an XLEN word. -/
def lo32 (v : Rv64Word) : BitVec 32 := v.setWidth 32

/-- 4-byte instruction-alignment predicate (`IALIGN = 32`). -/
def aligned4 (a : Rv64Word) : Bool := a.extractLsb' 0 2 == 0#2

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
  | sscratch  -- 0x140
  | vsscratch -- 0x240
  | vscause   -- 0x242
  | vstval    -- 0x243
  | hgatp     -- 0x680
  | hedeleg   -- 0x602
  | htval     -- 0x643
  deriving DecidableEq, Repr

def decodeCsrAddr (addr : BitVec 12) : Option Rv64CsrId :=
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
  | 0x140 => some .sscratch
  | 0x240 => some .vsscratch
  | 0x242 => some .vscause
  | 0x243 => some .vstval
  | 0x680 => some .hgatp
  | 0x602 => some .hedeleg
  | 0x643 => some .htval
  | _     => none

def encodeCsrAddr : Rv64CsrId → BitVec 12
  | .sstatus  => 0x100#12
  | .stvec    => 0x105#12
  | .sepc     => 0x141#12
  | .scause   => 0x142#12
  | .stval    => 0x143#12
  | .vsstatus => 0x200#12
  | .vstvec   => 0x205#12
  | .vsepc    => 0x241#12
  | .hstatus  => 0x600#12
  | .sscratch  => 0x140#12
  | .vsscratch => 0x240#12
  | .vscause   => 0x242#12
  | .vstval    => 0x243#12
  | .hgatp     => 0x680#12
  | .hedeleg   => 0x602#12
  | .htval    => 0x643#12

/-- Complete RV64IM+H register file: 32 GPRs (`x0..x31`) + supervisor/hypervisor CSRs. -/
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
  | sscratch
  | vsscratch
  | vscause
  | vstval
  | hgatp
  | hedeleg
  | htval
  | vstvec
  | vsepc
  deriving DecidableEq, Repr

def csrToReg : Rv64CsrId → Rv64SailReg
  | .sstatus  => .sstatus
  | .stvec    => .stvec
  | .sepc     => .sepc
  | .scause   => .scause
  | .stval    => .stval
  | .vsstatus => .vsstatus
  | .vstvec   => .vstvec
  | .vsepc    => .vsepc
  | .hstatus  => .hstatus
  | .sscratch  => .sscratch
  | .vsscratch => .vsscratch
  | .vscause   => .vscause
  | .vstval    => .vstval
  | .hgatp     => .hgatp
  | .hedeleg   => .hedeleg
  | .htval    => .htval

/-- Read GPR `r`: `x0` is hardwired to `0#64` unconditionally. -/
def readGpr (regs : Rv64SailReg → Rv64Word) (r : Rv64Gpr) : Rv64Word :=
  if r == ⟨0, by decide⟩ then 0#64 else regs (.gpr r)

/-- Write GPR `r`: writes to `x0` are silently discarded (`writeGpr_x0_noop`). -/
def writeGpr (regs : Rv64SailReg → Rv64Word) (r : Rv64Gpr) (v : Rv64Word) :
    Rv64SailReg → Rv64Word :=
  if r == ⟨0, by decide⟩ then regs
  else fun q => if decide (q = .gpr r) then v else regs q

/-- Update any CSR register directly. -/
def writeRegRaw (regs : Rv64SailReg → Rv64Word) (r : Rv64SailReg) (v : Rv64Word) :
    Rv64SailReg → Rv64Word :=
  fun q => if decide (q = r) then v else regs q

/-- Normalize a register bank so `x0 = 0#64`. -/
def normRegs (regs : Rv64SailReg → Rv64Word) : Rv64SailReg → Rv64Word :=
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
def hstatusSpvMask  : Rv64Word := 0x080#64
def hstatusSpvpMask : Rv64Word := 0x100#64
def sstatusSppMask  : Rv64Word := 0x100#64

def setBitMask64 (w mask : Rv64Word) (flag : Bool) : Rv64Word :=
  if flag then w ||| mask else w &&& (~~~mask)

def getBit64 (w : Rv64Word) (bit : Nat) : Rv64Word :=
  if w.getLsbD bit then 1#64 else 0#64

def setHstatusSpv (hstatus vBit : Rv64Word) : Rv64Word :=
  setBitMask64 hstatus hstatusSpvMask (vBit != 0#64)

def setHstatusSpvp (hstatus priv : Rv64Word) : Rv64Word :=
  setBitMask64 hstatus hstatusSpvpMask (priv != 0#64)

def setSstatusSpp (sstatus priv : Rv64Word) : Rv64Word :=
  setBitMask64 sstatus sstatusSppMask (priv != 0#64)

def extractHstatusSpv (hstatus : Rv64Word) : Rv64Word :=
  getBit64 hstatus 7

def extractSstatusSpp (sstatus : Rv64Word) : Rv64Word :=
  getBit64 sstatus 8

theorem getBit64_setBitMask_7 (w : Rv64Word) (b : Bool) :
    (setBitMask64 w hstatusSpvMask b).getLsbD 7 = b := by
  cases b <;> simp [setBitMask64, hstatusSpvMask]

theorem getBit64_setBitMask_8_preserves_7 (w : Rv64Word) (b : Bool) :
    (setBitMask64 w hstatusSpvpMask b).getLsbD 7 = w.getLsbD 7 := by
  cases b <;> simp [setBitMask64, hstatusSpvpMask]

theorem getBit64_setBitMask_8 (w : Rv64Word) (b : Bool) :
    (setBitMask64 w sstatusSppMask b).getLsbD 8 = b := by
  cases b <;> simp [setBitMask64, sstatusSppMask]

/-! ## 2. RV64IM+H instructions and M-extension semantics -/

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
def divS {n : Nat} (a b : BitVec n) : BitVec n :=
  if b == 0 then BitVec.allOnes n
  else if a == BitVec.intMin n && b == BitVec.allOnes n then a
  else a.sdiv b

/-- RISC-V unsigned division: `b = 0 → 2^n - 1`. -/
def divU {n : Nat} (a b : BitVec n) : BitVec n :=
  if b == 0 then BitVec.allOnes n else a / b

/-- RISC-V signed remainder: `b = 0 → a`, `INT_MIN % -1 → 0`. -/
def remS {n : Nat} (a b : BitVec n) : BitVec n :=
  if b == 0 then a
  else if a == BitVec.intMin n && b == BitVec.allOnes n then 0
  else a.srem b

/-- RISC-V unsigned remainder: `b = 0 → a`. -/
def remU {n : Nat} (a b : BitVec n) : BitVec n :=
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

def rvBit (c : Bool) : Rv64Word := if c then 1#64 else 0#64

def Rv64ROp.eval : Rv64ROp → Rv64Word → Rv64Word → Rv64Word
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

def Rv64IOp.eval : Rv64IOp → Rv64Word → BitVec 12 → Rv64Word
  | .addi,  a, i => a + i.signExtend 64
  | .slti,  a, i => rvBit (a.slt (i.signExtend 64))
  | .sltiu, a, i => rvBit (a.ult (i.signExtend 64))
  | .xori,  a, i => a ^^^ i.signExtend 64
  | .ori,   a, i => a ||| i.signExtend 64
  | .andi,  a, i => a &&& i.signExtend 64

def Rv64SOp.eval : Rv64SOp → Rv64Word → BitVec 6 → Rv64Word
  | .slli, a, s => a <<< s
  | .srli, a, s => a >>> s
  | .srai, a, s => a.sshiftRight' s

def Rv64SOp.evalW : Rv64SOp → Rv64Word → BitVec 5 → Rv64Word
  | .slli, a, s => sext32 (lo32 a <<< s)
  | .srli, a, s => sext32 (lo32 a >>> s)
  | .srai, a, s => sext32 ((lo32 a).sshiftRight' s)

def Rv64RWOp.eval : Rv64RWOp → Rv64Word → Rv64Word → Rv64Word
  | .addw, a, b => sext32 (lo32 a + lo32 b)
  | .subw, a, b => sext32 (lo32 a - lo32 b)
  | .sllw, a, b => sext32 (lo32 a <<< b.extractLsb' 0 5)
  | .srlw, a, b => sext32 (lo32 a >>> b.extractLsb' 0 5)
  | .sraw, a, b => sext32 ((lo32 a).sshiftRight' (b.extractLsb' 0 5))

def addiwEval (a : Rv64Word) (i : BitVec 12) : Rv64Word :=
  sext32 (lo32 a + i.signExtend 32)

def uimm (i : BitVec 20) : Rv64Word :=
  sext32 (i ++ (0 : BitVec 12))

def Rv64BOp.cond : Rv64BOp → Rv64Word → Rv64Word → Bool
  | .beq,  a, b => a == b
  | .bne,  a, b => a != b
  | .blt,  a, b => a.slt b
  | .bge,  a, b => !a.slt b
  | .bltu, a, b => a.ult b
  | .bgeu, a, b => !a.ult b

def Rv64MOp.eval : Rv64MOp → Rv64Word → Rv64Word → Rv64Word
  | .mul,    a, b => a * b
  | .mulh,   a, b => (a.signExtend 128 * b.signExtend 128).extractLsb' 64 64
  | .mulhsu, a, b => (a.signExtend 128 * b.setWidth 128).extractLsb' 64 64
  | .mulhu,  a, b => (a.setWidth 128 * b.setWidth 128).extractLsb' 64 64
  | .div,    a, b => divS a b
  | .divu,   a, b => divU a b
  | .rem,    a, b => remS a b
  | .remu,   a, b => remU a b

def Rv64MWOp.eval : Rv64MWOp → Rv64Word → Rv64Word → Rv64Word
  | .mulw,  a, b => sext32 (lo32 a * lo32 b)
  | .divw,  a, b => sext32 (divS (lo32 a) (lo32 b))
  | .divuw, a, b => sext32 (divU (lo32 a) (lo32 b))
  | .remw,  a, b => sext32 (remS (lo32 a) (lo32 b))
  | .remuw, a, b => sext32 (remU (lo32 a) (lo32 b))

def Rv64LOp.bytes : Rv64LOp → Nat
  | .lb | .lbu => 1 | .lh | .lhu => 2 | .lw | .lwu => 4 | .ld => 8

def Rv64SWidth.bytes : Rv64SWidth → Nat
  | .sb => 1 | .sh => 2 | .sw => 4 | .sd => 8

abbrev Rv64Reg := Rv64SailReg
abbrev Rv64SailInsn := Rv64SailInstr

end Aurora.Mounts.Rv64SailMount
end
