module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.Rv64SailMount.Base

set_option autoImplicit false

@[expose] public section
namespace Aurora.Mounts.Rv64SailMount

/-! # Real 32-Bit Little-Endian RV64IM+H Binary Decoder & Encoder -/

def rvOpcode (w : BitVec 32) : BitVec 7 := w.extractLsb' 0 7
def rvRdF    (w : BitVec 32) : BitVec 5 := w.extractLsb' 7 5
def rvFunct3 (w : BitVec 32) : BitVec 3 := w.extractLsb' 12 3
def rvRs1F   (w : BitVec 32) : BitVec 5 := w.extractLsb' 15 5
def rvRs2F   (w : BitVec 32) : BitVec 5 := w.extractLsb' 20 5
def rvFunct7 (w : BitVec 32) : BitVec 7 := w.extractLsb' 25 7

def rvImmI (w : BitVec 32) : BitVec 12 := w.extractLsb' 20 12
def rvImmS (w : BitVec 32) : BitVec 12 := w.extractLsb' 25 7 ++ w.extractLsb' 7 5
def rvImmB (w : BitVec 32) : BitVec 13 :=
  w.extractLsb' 31 1 ++ w.extractLsb' 7 1 ++ w.extractLsb' 25 6 ++ w.extractLsb' 8 4 ++ (0 : BitVec 1)
def rvImmU (w : BitVec 32) : BitVec 20 := w.extractLsb' 12 20
def rvImmJ (w : BitVec 32) : BitVec 21 :=
  w.extractLsb' 31 1 ++ w.extractLsb' 12 8 ++ w.extractLsb' 20 1 ++ w.extractLsb' 21 10 ++ (0 : BitVec 1)

def decodeRv64Op (f7 : BitVec 7) (f3 : BitVec 3) (rd rs1 rs2 : Rv64Gpr) :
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

def decodeRv64Op32 (f7 : BitVec 7) (f3 : BitVec 3) (rd rs1 rs2 : Rv64Gpr) :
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

def decodeRv64OpImm (imm : BitVec 12) (f3 : BitVec 3) (rd rs1 : Rv64Gpr) :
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

def decodeRv64OpImm32 (imm : BitVec 12) (f3 : BitVec 3) (rd rs1 : Rv64Gpr) :
    Option Rv64SailInstr :=
  let f7 := imm.extractLsb' 5 7
  let sh := imm.extractLsb' 0 5
  match f3.toNat with
  | 0 => some (.addiw rd rs1 imm)
  | 1 => if f7 == 0#7 then some (.shiftiwop .slli rd rs1 sh) else none
  | 5 => if f7 == 0#7 then some (.shiftiwop .srli rd rs1 sh)
         else if f7 == 32#7 then some (.shiftiwop .srai rd rs1 sh) else none
  | _ => none

def decodeRv64Load (f3 : BitVec 3) : Option Rv64LOp :=
  match f3.toNat with
  | 0 => some .lb  | 1 => some .lh  | 2 => some .lw  | 3 => some .ld
  | 4 => some .lbu | 5 => some .lhu | 6 => some .lwu
  | _ => none

def decodeRv64Store (f3 : BitVec 3) : Option Rv64SWidth :=
  match f3.toNat with
  | 0 => some .sb | 1 => some .sh | 2 => some .sw | 3 => some .sd
  | _ => none

def decodeRv64Branch (f3 : BitVec 3) : Option Rv64BOp :=
  match f3.toNat with
  | 0 => some .beq  | 1 => some .bne  | 4 => some .blt  | 5 => some .bge
  | 6 => some .bltu | 7 => some .bgeu
  | _ => none

/-- Authoritative 32-bit little-endian RV64IM + H-extension instruction word decoder. -/
def decodeRv64Word (word : UInt32) : Option Rv64SailInstr :=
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

def rvRegBits (r : Rv64Gpr) : BitVec 5 := BitVec.ofFin r

/-- 32-bit RV64IM+H encoder matching `decodeRv64Word`. -/
def encR (f7 : BitVec 7) (rs2 rs1 : Rv64Gpr) (f3 : BitVec 3) (rd : Rv64Gpr)
    (opc : BitVec 7) : UInt32 :=
  UInt32.ofBitVec (f7 ++ rvRegBits rs2 ++ rvRegBits rs1 ++ f3 ++ rvRegBits rd ++ opc)

def encI (imm : BitVec 12) (rs1 : Rv64Gpr) (f3 : BitVec 3) (rd : Rv64Gpr)
    (opc : BitVec 7) : UInt32 :=
  UInt32.ofBitVec (imm ++ rvRegBits rs1 ++ f3 ++ rvRegBits rd ++ opc)

def encS (imm : BitVec 12) (rs2 rs1 : Rv64Gpr) (f3 : BitVec 3) (opc : BitVec 7) : UInt32 :=
  UInt32.ofBitVec (imm.extractLsb' 5 7 ++ rvRegBits rs2 ++ rvRegBits rs1 ++
    f3 ++ imm.extractLsb' 0 5 ++ opc)

def encB (imm : BitVec 13) (rs2 rs1 : Rv64Gpr) (f3 : BitVec 3) (opc : BitVec 7) : UInt32 :=
  UInt32.ofBitVec (imm.extractLsb' 12 1 ++ imm.extractLsb' 5 6 ++ rvRegBits rs2 ++
    rvRegBits rs1 ++ f3 ++ imm.extractLsb' 1 4 ++ imm.extractLsb' 11 1 ++ opc)

def encU (imm : BitVec 20) (rd : Rv64Gpr) (opc : BitVec 7) : UInt32 :=
  UInt32.ofBitVec (imm ++ rvRegBits rd ++ opc)

def encJ (imm : BitVec 21) (rd : Rv64Gpr) (opc : BitVec 7) : UInt32 :=
  UInt32.ofBitVec (imm.extractLsb' 20 1 ++ imm.extractLsb' 1 10 ++ imm.extractLsb' 11 1 ++
    imm.extractLsb' 12 8 ++ rvRegBits rd ++ opc)

def encodeRv64Word : Rv64SailInstr → UInt32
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

/-! ## Decoder left inverse on the instruction encodings

The low bit of B and J offsets is implicit. An injected exception has no
encoding. All other operands, including the full XLEN shift range, are free.
-/

def Rv64SailInstr.Encodable : Rv64SailInstr → Prop
  | .branch _ _ _ i => i.extractLsb' 0 1 = 0#1
  | .jal _ i => i.extractLsb' 0 1 = 0#1
  | .vsToHsTrap _ _ _ => False
  | _ => True

theorem decodeCsrAddr_encodeCsrAddr (csr : Rv64CsrId) :
    decodeCsrAddr (encodeCsrAddr csr) = some csr := by
  cases csr <;> rfl

-- Preserve the append shape in the simp index even for numerically known widths.
private theorem takeHigh {a b i j : Nat} {x : BitVec a} {y : BitVec b} (h : b ≤ i) :
    @BitVec.extractLsb' (no_index _) i j (x ++ y) = x.extractLsb' (i - b) j :=
  BitVec.extractLsb'_append_eq_of_le h

private theorem takeLow {a b i j : Nat} {x : BitVec a} {y : BitVec b} (h : i + j ≤ b) :
    @BitVec.extractLsb' (no_index _) i j (x ++ y) = y.extractLsb' i j :=
  BitVec.extractLsb'_append_eq_of_add_le h

private theorem partsR (f7 : BitVec 7) (rs2 rs1 : Rv64Gpr)
    (f3 : BitVec 3) (rd : Rv64Gpr) (opc : BitVec 7) :
    let w := (encR f7 rs2 rs1 f3 rd opc).toBitVec
    rvOpcode w = opc ∧ rvRdF w = rvRegBits rd ∧ rvFunct3 w = f3 ∧
    rvRs1F w = rvRegBits rs1 ∧ rvRs2F w = rvRegBits rs2 ∧ rvFunct7 w = f7 := by
  simp (disch := decide) only [encR, UInt32.toBitVec_ofBitVec, rvOpcode, rvRdF, rvFunct3,
    rvRs1F, rvRs2F, rvFunct7, takeHigh, takeLow, Nat.reduceSub, BitVec.extractLsb'_eq_self,
    and_self]

private theorem partsI (imm : BitVec 12) (rs1 : Rv64Gpr) (f3 : BitVec 3)
    (rd : Rv64Gpr) (opc : BitVec 7) :
    let w := (encI imm rs1 f3 rd opc).toBitVec
    rvOpcode w = opc ∧ rvRdF w = rvRegBits rd ∧ rvFunct3 w = f3 ∧
    rvRs1F w = rvRegBits rs1 ∧ rvImmI w = imm := by
  simp (disch := decide) only [encI, UInt32.toBitVec_ofBitVec, rvOpcode, rvRdF, rvFunct3,
    rvRs1F, rvImmI, takeHigh, takeLow, Nat.reduceSub, BitVec.extractLsb'_eq_self, and_self]

private theorem partsS (imm : BitVec 12) (rs2 rs1 : Rv64Gpr) (f3 : BitVec 3)
    (opc : BitVec 7) :
    let w := (encS imm rs2 rs1 f3 opc).toBitVec
    rvOpcode w = opc ∧ rvFunct3 w = f3 ∧ rvRs1F w = rvRegBits rs1 ∧
    rvRs2F w = rvRegBits rs2 ∧ rvImmS w = imm := by
  simp (disch := decide) only [encS, UInt32.toBitVec_ofBitVec, rvOpcode, rvFunct3,
    rvRs1F, rvRs2F, rvImmS, takeHigh, takeLow, Nat.reduceSub, BitVec.extractLsb'_eq_self,
    true_and]
  exact BitVec.extractLsb'_append_extractLsb'

private theorem partsB (imm : BitVec 13) (rs2 rs1 : Rv64Gpr) (f3 : BitVec 3)
    (opc : BitVec 7) (h : imm.extractLsb' 0 1 = (0 : BitVec 1)) :
    let w := (encB imm rs2 rs1 f3 opc).toBitVec
    rvOpcode w = opc ∧ rvFunct3 w = f3 ∧ rvRs1F w = rvRegBits rs1 ∧
    rvRs2F w = rvRegBits rs2 ∧ rvImmB w = imm := by
  simp (disch := decide) only [encB, UInt32.toBitVec_ofBitVec, rvOpcode, rvFunct3,
    rvRs1F, rvRs2F, rvImmB, takeHigh, takeLow, Nat.reduceSub, BitVec.extractLsb'_eq_self,
    true_and]
  rw [← h, BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  exact BitVec.extractLsb'_append_extractLsb'

private theorem partsJ (imm : BitVec 21) (rd : Rv64Gpr) (opc : BitVec 7)
    (h : imm.extractLsb' 0 1 = (0 : BitVec 1)) :
    let w := (encJ imm rd opc).toBitVec
    rvOpcode w = opc ∧ rvRdF w = rvRegBits rd ∧ rvImmJ w = imm := by
  simp (disch := decide) only [encJ, UInt32.toBitVec_ofBitVec, rvOpcode, rvRdF,
    rvImmJ, takeHigh, takeLow, Nat.reduceSub, BitVec.extractLsb'_eq_self, true_and]
  rw [← h, BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  exact BitVec.extractLsb'_append_extractLsb'

private theorem partsU (imm : BitVec 20) (rd : Rv64Gpr) (opc : BitVec 7) :
    let w := (encU imm rd opc).toBitVec
    rvOpcode w = opc ∧ rvRdF w = rvRegBits rd ∧ rvImmU w = imm := by
  simp (disch := decide) only [encU, UInt32.toBitVec_ofBitVec, rvOpcode, rvRdF,
    rvImmU, takeHigh, takeLow, Nat.reduceSub, BitVec.extractLsb'_eq_self, and_self]

private theorem decodeR (f7 : BitVec 7) (rs2 rs1 : Rv64Gpr)
    (f3 : BitVec 3) (rd : Rv64Gpr) :
    decodeRv64Word (encR f7 rs2 rs1 f3 rd 0x33#7) = decodeRv64Op f7 f3 rd rs1 rs2 ∧
    decodeRv64Word (encR f7 rs2 rs1 f3 rd 0x3b#7) = decodeRv64Op32 f7 f3 rd rs1 rs2 := by
  constructor
  · obtain ⟨a,b,c,d,e,f⟩ := partsR f7 rs2 rs1 f3 rd 0x33#7
    simp only [decodeRv64Word, a, b, c, d, e, f]
    rfl
  · obtain ⟨a,b,c,d,e,f⟩ := partsR f7 rs2 rs1 f3 rd 0x3b#7
    simp only [decodeRv64Word, a, b, c, d, e, f]
    rfl

private theorem decodeI (imm : BitVec 12) (rs1 : Rv64Gpr) (f3 : BitVec 3) (rd : Rv64Gpr) :
    decodeRv64Word (encI imm rs1 f3 rd 0x13#7) = decodeRv64OpImm imm f3 rd rs1 ∧
    decodeRv64Word (encI imm rs1 f3 rd 0x1b#7) = decodeRv64OpImm32 imm f3 rd rs1 := by
  constructor
  · obtain ⟨a,b,c,d,e⟩ := partsI imm rs1 f3 rd 0x13#7
    simp only [decodeRv64Word, a, b, c, d, e]
    rfl
  · obtain ⟨a,b,c,d,e⟩ := partsI imm rs1 f3 rd 0x1b#7
    simp only [decodeRv64Word, a, b, c, d, e]
    rfl

private theorem decodeShift {n m : Nat} (f : BitVec n) (sh : BitVec m) :
    (f ++ sh).extractLsb' m n = f ∧ (f ++ sh).extractLsb' 0 m = sh :=
  ⟨BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_right⟩

private theorem csrNotControl {w : BitVec 32} {tag : BitVec 3}
    (h : rvFunct3 w = tag) (nz : tag ≠ 0#3) :
    (w == 0x10200073#32) = false ∧ (w == 0x00000073#32) = false := by
  constructor <;> apply beq_eq_false_iff_ne.mpr <;> intro he <;> apply nz <;> rw [← h, he] <;> rfl

/-- Decode the encoding of every representable RV64 instruction. -/
theorem decodeRv64Word_encodeRv64Word (i : Rv64SailInstr) (h : i.Encodable) :
    decodeRv64Word (encodeRv64Word i) = some i := by
  cases i with
  | sret | ecall | fence => rfl
  | vsToHsTrap _ _ _ => cases h
  | rtype op _ _ _ | mul op _ _ _ =>
    simp only [encodeRv64Word, fun x y z u v => (decodeR x y z u v).1]
    cases op <;> rfl
  | rtypew op _ _ _ | mulw op _ _ _ =>
    simp only [encodeRv64Word, fun x y z u v => (decodeR x y z u v).2]
    cases op <;> rfl
  | itype op _ _ _ =>
    simp only [encodeRv64Word, fun x y z u => (decodeI x y z u).1]
    cases op <;> rfl
  | shiftiop op _ _ sh =>
    simp only [encodeRv64Word, fun x y z u => (decodeI x y z u).1, decodeRv64OpImm]
    rw [(decodeShift _ sh).1, (decodeShift _ sh).2]
    cases op <;> rfl
  | shiftiwop op _ _ sh =>
    simp only [encodeRv64Word, fun x y z u => (decodeI x y z u).2, decodeRv64OpImm32]
    rw [(decodeShift _ sh).1, (decodeShift _ sh).2]
    cases op <;> rfl
  | addiw _ _ _ =>
    rw [encodeRv64Word, (decodeI _ _ _ _).2]
    rfl
  | utype op rd i =>
    cases op
    · obtain ⟨a,b,c⟩ := partsU i rd 0x37#7
      simp only [encodeRv64Word, decodeRv64Word, a, b, c]
      rfl
    · obtain ⟨a,b,c⟩ := partsU i rd 0x17#7
      simp only [encodeRv64Word, decodeRv64Word, a, b, c]
      rfl
  | jal rd i =>
    obtain ⟨a,b,c⟩ := partsJ i rd 0x6f#7 h
    simp only [encodeRv64Word, decodeRv64Word, a, b, c]
    rfl
  | jalr rd rs i =>
    obtain ⟨a,b,c,d,e⟩ := partsI i rs 0#3 rd 0x67#7
    simp only [encodeRv64Word, decodeRv64Word, a, b, c, d, e]
    rfl
  | branch op rs1 rs2 i =>
    have dec (f : BitVec 3) :
        decodeRv64Word (encB i rs2 rs1 f 0x63#7) =
          (decodeRv64Branch f).map (fun o => .branch o rs1 rs2 i) := by
      obtain ⟨a,b,c,d,e⟩ := partsB i rs2 rs1 f 0x63#7 h
      simp only [decodeRv64Word, a, b, c, d, e]
      rfl
    simp only [encodeRv64Word, dec]
    cases op <;> rfl
  | store op rs1 rs2 i =>
    have dec (f : BitVec 3) :
        decodeRv64Word (encS i rs2 rs1 f 0x23#7) =
          (decodeRv64Store f).map (fun o => .store o rs1 rs2 i) := by
      obtain ⟨a,b,c,d,e⟩ := partsS i rs2 rs1 f 0x23#7
      simp only [decodeRv64Word, a, b, c, d, e]
      rfl
    simp only [encodeRv64Word, dec]
    cases op <;> rfl
  | load op rd rs i =>
    have dec (f : BitVec 3) :
        decodeRv64Word (encI i rs f rd 0x03#7) =
          (decodeRv64Load f).map (fun o => .load o rd rs i) := by
      obtain ⟨a,b,c,d,e⟩ := partsI i rs f rd 0x03#7
      simp only [decodeRv64Word, a, b, c, d, e]
      rfl
    simp only [encodeRv64Word, dec]
    cases op <;> rfl
  | csrrw rd rs csr =>
    obtain ⟨a,b,c,d,e⟩ := partsI (encodeCsrAddr csr) rs 1#3 rd 0x73#7
    obtain ⟨hs, he⟩ := csrNotControl c (by decide)
    simp only [encodeRv64Word, decodeRv64Word, a, b, c, d, e, hs, he, decodeCsrAddr_encodeCsrAddr]
    rfl
  | csrrs rd rs csr =>
    obtain ⟨a,b,c,d,e⟩ := partsI (encodeCsrAddr csr) rs 2#3 rd 0x73#7
    obtain ⟨hs, he⟩ := csrNotControl c (by decide)
    simp only [encodeRv64Word, decodeRv64Word, a, b, c, d, e, hs, he, decodeCsrAddr_encodeCsrAddr]
    rfl

/-- The most negative B displacement and a read of the guest-physical root CSR. -/
theorem rv64Sail_encodable_witness :
    (Rv64SailInstr.branch .bgeu 31 30 0x1000#13).Encodable ∧
    decodeRv64Word (encodeRv64Word (.branch .bgeu 31 30 0x1000#13)) =
      some (.branch .bgeu 31 30 0x1000#13) ∧
    decodeRv64Word 0x68002573 = some (.csrrs 10 0 .hgatp) :=
  ⟨rfl, decodeRv64Word_encodeRv64Word _ rfl, rfl⟩

end Aurora.Mounts.Rv64SailMount
end
