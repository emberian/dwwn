module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.VerifiedElfMount.Elf64Slicer

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

public section

namespace Aurora.Mounts.VerifiedElfMount

/-! Variable-length x86-64 codec for the integer, vector and memory operations in the mount. -/

abbrev X86Reg := Fin 16

@[expose] section
/-- Decoded x86-64 instruction covering AVX/CLMUL SIMD, BMI2/ADX dual-carry limb arithmetic,
constant-time scalar/select operations, control flow, and non-DOIT variable-time `DIV`. -/
inductive X86Instr where
  -- AVX / Carryless SIMD (`VEX` `0xC5`/`0xC4` & legacy `66 0F 3A`)
  | vmovqGprToXmm (dstXmm srcGpr : Fin 16)
  | vmovqXmmToGpr (dstGpr srcXmm : Fin 16)
  | pclmulqdq     (dst src : Fin 16) (imm8 : UInt8)
  | vpclmulqdq    (is256 : Bool) (dst src1 src2 : Fin 16) (imm8 : UInt8)
  | vpxor         (is256 : Bool) (dst src1 src2 : Fin 16)
  | vpsrlq        (is256 : Bool) (dst src : Fin 16) (imm8 : UInt8)
  | vpsllq        (is256 : Bool) (dst src : Fin 16) (imm8 : UInt8)
  | vpsrldq       (is256 : Bool) (dst src : Fin 16) (imm8 : UInt8)
  | vpslldq       (is256 : Bool) (dst src : Fin 16) (imm8 : UInt8)
  | vzeroupper
  | vzeroall
  | lfence
  | vpmullw (is256 : Bool) (dst src1 src2 : Fin 16)
  | vpmulhw (is256 : Bool) (dst src1 src2 : Fin 16)
  | vpaddw (is256 : Bool) (dst src1 src2 : Fin 16)
  | vpsubw (is256 : Bool) (dst src1 src2 : Fin 16)
  | vpandn (is256 : Bool) (dst src1 src2 : Fin 16)
  -- BMI2 / ADX (Aurora parallel dual-carry limb arithmetic)
  | mulx          (hiDst loDst src : Fin 16)
  | adcx          (dst src : Fin 16)
  | adox          (dst src : Fin 16)
  -- GPR ALU, constant-time `CMOV`, loop control, & `RET`
  | load          (dst base : X86Reg) (disp : Int32)
  | store         (src base : X86Reg) (disp : Int32)
  | lea           (dst base : X86Reg) (disp : Int32)
  | push          (src : X86Reg)
  | pop           (dst : X86Reg)
  | movRR         (dst src : Fin 16)
  | movImm64      (dst : Fin 16) (imm : UInt64)
  | xorRR         (dst src : Fin 16)
  | addImm8       (dst : Fin 16) (imm : UInt64)
  | addRR         (dst src : Fin 16)
  | adcRR         (dst src : Fin 16)
  | adcImm8       (dst : Fin 16) (imm : UInt64)
  | subRR         (dst src : Fin 16)
  | sbbRR         (dst src : Fin 16)
  | sbbImm8       (dst : Fin 16) (imm : UInt64)
  | andRR         (dst src : Fin 16)
  | shrImm8       (dst : Fin 16) (imm8 : UInt8)
  | shlImm8       (dst : Fin 16) (imm8 : UInt8)
  | testRR        (r1 r2 : Fin 16)
  | cmovb         (dst src : Fin 16)
  | cmovae        (dst src : Fin 16)
  | decR          (dst : Fin 16)
  | jnzRel8       (rel8 : UInt8)
  | jzRel8        (rel8 : UInt8)
  | ret
  -- Non-DOIT variable-time negative control (`DIV r64`: `48 F7 /6`)
  | divR          (src : Fin 16)
  deriving DecidableEq, Repr

end

abbrev X86Insn := X86Instr

/-- Convert `n % 16` into `Fin 16`. -/
@[expose] def fin16OfNat (n : Nat) : Fin 16 :=
  ⟨n % 16, Nat.mod_lt n (by decide)⟩

/-- Sign-extend an 8-bit immediate/displacement to 64-bit two's-complement `UInt64`. -/
@[expose] def signExt8ToU64 (b : UInt8) : UInt64 :=
  if b.toNat < 128 then UInt64.ofNat b.toNat
  else UInt64.ofNat (0xFFFFFFFFFFFFFF00 + b.toNat)

/-- Bounds-checked 8-byte little-endian `UInt64` read from `ByteArray`. -/
@[expose] def baReadU64LE? (bs : ByteArray) (off : Nat) : Option UInt64 :=
  if off + 8 ≤ bs.size then some (UInt64.ofNat (baReadU64LE bs off)) else none

/-- Decode a register-direct (`mod = 3`) `ModR/M` byte with `R`/`B` extension bits. -/
@[expose] def decodeModRMRegReg (bs : ByteArray) (off : Nat) (extR extB : Nat) :
    Option (Fin 16 × Fin 16) := do
  let m ← baGet? bs off
  let modBits := (m.toNat / 64) % 4
  if modBits != 3 then none
  else
    let regF := ((m.toNat / 8) % 8) + extR * 8
    let rmF := (m.toNat % 8) + extB * 8
    pure (fin16OfNat regF, fin16OfNat rmF)

/-- Strip optional legacy operand/mandatory prefixes (`0x66`, `0xF3`) up to `fuel` bytes. -/
@[expose] def stripLegacyPrefixes (bs : ByteArray) :
    Nat → Nat → Bool → Bool → (Nat × Bool × Bool)
  | 0, off, p66, pf3 => (off, p66, pf3)
  | fuel + 1, off, p66, pf3 =>
    let b := (baGetD bs off).toNat
    if b == 0x66 then stripLegacyPrefixes bs fuel (off + 1) true pf3
    else if b == 0xf3 then stripLegacyPrefixes bs fuel (off + 1) p66 true
    else (off, p66, pf3)

/-- Decode a MOV/LEA ModR/M with REX.W. Mode 3
selects a register source and excludes LEA. Reject RIP-relative addressing and
all indexed SIBs, including 0x24 with REX.X (index r12). -/
@[expose] def movFields (rex m : UInt8) : Option (X86Reg × X86Reg × Nat × Bool) :=
  let mode := m.toNat / 64
  let low := m.toNat % 8
  let sib := mode != 3 && low == 4
  if rex.toNat < 0x48 || rex.toNat > 0x4f || (mode == 0 && low == 5) ||
      (sib && (rex.toNat / 2) % 2 == 1) then none
  else some (fin16OfNat ((m.toNat / 8) % 8 + 8 * ((rex.toNat / 4) % 2)),
    fin16OfNat (low + 8 * (rex.toNat % 2)), mode, sib)

@[expose] def movOperand (code : ByteArray) (rip : Nat) (op : UInt8)
    (r b : X86Reg) (mode : Nat) (sib : Bool) : Option (X86Instr × Nat) := do
  if mode == 3 then
    if op.toNat == 0x89 then pure (.movRR b r, 3)
    else if op.toNat == 0x8b then pure (.movRR r b, 3)
    else none
  else do
    if sib && (baGetD code (rip+3)).toNat != 0x24 then return ← none
    let n := if sib then 4 else 3
    let (d, size) ← if mode == 0 then pure ((0 : Int32), n)
      else if mode == 1 then do
        let d ← baGet? code (rip + n)
        pure ((UInt32.ofNat (if d.toNat < 128 then d.toNat else 0xffffff00 + d.toNat)).toInt32, n + 1)
      else if rip + n + 4 ≤ code.size then
        pure ((UInt32.ofNat (baReadU32LE code (rip + n))).toInt32, n + 4)
      else none
    if op.toNat == 0x8b then pure (.load r b d, size)
    else if op.toNat == 0x89 then pure (.store r b d, size)
    else if op.toNat == 0x8d then pure (.lea r b d, size)
    else none

/-- Uncapped variable-length x86-64 instruction decoder at byte offset `rip`. -/
@[expose] def decodeOther (code : ByteArray) (rip : Nat) : Option (X86Instr × Nat) := do
  let (off0, p66, pf3) := stripLegacyPrefixes code 4 rip false false
  let b0 ← baGet? code off0
  let (off1, hasRex, rexW, rexR, rexB) :=
    if 0x40 ≤ b0.toNat && b0.toNat ≤ 0x4F then
      let r := b0.toNat
      (off0 + 1, true, ((r / 8) % 2) == 1, (r / 4) % 2, r % 2)
    else
      (off0, false, false, 0, 0)
  let op := (← baGet? code off1).toNat
  -- VEX 2-byte (`0xC5`) and 3-byte (`0xC4`) encodings
  if op == 0xC5 || op == 0xC4 then
    if p66 || pf3 || hasRex then none
    else
      let (vexR, vexB, mmmmm, vexW, vvvv, vexL, pp, opOff) ←
        if op == 0xC5 then do
          let v1 ← baGet? code (off1 + 1)
          let r := 1 - ((v1.toNat / 128) % 2)
          let vvv := 15 - ((v1.toNat / 8) % 16)
          let l := ((v1.toNat / 4) % 2) == 1
          let p := v1.toNat % 4
          pure (r, 0, 1, false, fin16OfNat vvv, l, p, off1 + 2)
        else do
          let v1 ← baGet? code (off1 + 1)
          let v2 ← baGet? code (off1 + 2)
          let r := 1 - ((v1.toNat / 128) % 2)
          let b := 1 - ((v1.toNat / 32) % 2)
          let m := v1.toNat % 32
          let w := ((v2.toNat / 128) % 2) == 1
          let vvv := 15 - ((v2.toNat / 8) % 16)
          let l := ((v2.toNat / 4) % 2) == 1
          let p := v2.toNat % 4
          pure (r, b, m, w, fin16OfNat vvv, l, p, off1 + 3)
      let vop := (← baGet? code opOff).toNat
      -- `VZEROUPPER` (`C5 F8 77`) / `VZEROALL` (`C5 FC 77`)
      if mmmmm == 1 && pp == 0 && vvvv.val == 0 && vop == 0x77 then
        pure (if vexL then .vzeroall else .vzeroupper, (opOff + 1) - rip)
      else do
        let (regF, rmF) ← decodeModRMRegReg code (opOff + 1) vexR vexB
        let nextOff := opOff + 2
        -- `VMOVQ xmm, r64` (`C4 ... 6E /r` with `mmmmm=1, pp=1, W=1`)
        if mmmmm == 1 && pp == 1 && vexW && !vexL && vvvv.val == 0 && vop == 0x6E then
          pure (.vmovqGprToXmm regF rmF, nextOff - rip)
        -- `VMOVQ r64, xmm` (`C4 ... 7E /r` with `mmmmm=1, pp=1, W=1`)
        else if mmmmm == 1 && pp == 1 && vexW && !vexL && vvvv.val == 0 && vop == 0x7E then
          pure (.vmovqXmmToGpr rmF regF, nextOff - rip)
        -- `VPCLMULQDQ xmm1, xmm2, xmm3, imm8` (`C4 E3 ... 44 /r ib`)
        else if mmmmm == 3 && pp == 1 && vop == 0x44 then do
          let imm8 ← baGet? code nextOff
          pure (.vpclmulqdq vexL regF vvvv rmF imm8, (nextOff + 1) - rip)
        -- `VPXOR xmm1, xmm2, xmm3` (`C5/C4 ... EF /r`)
        else if mmmmm == 1 && pp == 1 && vop == 0xEF then
          pure (.vpxor vexL regF vvvv rmF, nextOff - rip)
        else if mmmmm == 1 && pp == 1 && vop == 0xFD then
          pure (.vpaddw vexL regF vvvv rmF, nextOff - rip)
        else if mmmmm == 1 && pp == 1 && vop == 0xF9 then
          pure (.vpsubw vexL regF vvvv rmF, nextOff - rip)
        else if mmmmm == 1 && pp == 1 && vop == 0xDF then
          pure (.vpandn vexL regF vvvv rmF, nextOff - rip)
        else if mmmmm == 1 && pp == 1 && vop == 0xD5 then
          pure (.vpmullw vexL regF vvvv rmF, nextOff - rip)
        else if mmmmm == 1 && pp == 1 && vop == 0xE5 then
          pure (.vpmulhw vexL regF vvvv rmF, nextOff - rip)
        -- `VPSRLQ` (`/2`), `VPSRLDQ` (`/3`), `VPSLLQ` (`/6`), `VPSLLDQ` (`/7`) (`C5/C4 ... 73 /r ib`)
        else if mmmmm == 1 && pp == 1 && vop == 0x73 then do
          let imm8 ← baGet? code nextOff
          let digit := regF.val % 8
          if digit == 2 then pure (.vpsrlq vexL vvvv rmF imm8, (nextOff + 1) - rip)
          else if digit == 3 then pure (.vpsrldq vexL vvvv rmF imm8, (nextOff + 1) - rip)
          else if digit == 6 then pure (.vpsllq vexL vvvv rmF imm8, (nextOff + 1) - rip)
          else if digit == 7 then pure (.vpslldq vexL vvvv rmF imm8, (nextOff + 1) - rip)
          else none
        -- `MULX r64_hi, r64_lo, r64_src` (`C4 E2 ... F6 /r`: `mmmmm=2, pp=3, W=1, L=0`)
        else if mmmmm == 2 && pp == 3 && vexW && !vexL && vop == 0xF6 then
          pure (.mulx regF vvvv rmF, nextOff - rip)
        else none
  -- `RET` (`0xC3`)
  else if op == 0xC3 && !p66 && !pf3 then
    pure (.ret, (off1 + 1) - rip)
  -- `MOV r64, imm64` (`REX.W B8+rd iq`)
  else if 0xB8 ≤ op && op ≤ 0xBF && rexW && !p66 && !pf3 then do
    let imm64 ← baReadU64LE? code (off1 + 1)
    let dst := fin16OfNat ((op - 0xB8) + rexB * 8)
    pure (.movImm64 dst imm64, (off1 + 9) - rip)
  -- PUSH and POP default to 64 bits in long mode. REX.B selects r8...r15.
  else if 0x50 ≤ op && op ≤ 0x5f && !p66 && !pf3 then
    let r := fin16OfNat (op % 8 + 8 * rexB)
    pure (if op < 0x58 then .push r else .pop r, (off1 + 1) - rip)
  -- `ADD/ADC/SBB/AND/SUB/XOR r64, r64` (`01/11/19/21/29/31 /r`: `rm := op rm reg`)
  else if (op == 0x01 || op == 0x11 || op == 0x19 || op == 0x21 || op == 0x29 || op == 0x31) &&
          rexW && !p66 && !pf3 then do
    let (regF, rmF) ← decodeModRMRegReg code (off1 + 1) rexR rexB
    let ins : X86Instr :=
      if op == 0x01 then .addRR rmF regF
      else if op == 0x11 then .adcRR rmF regF
      else if op == 0x19 then .sbbRR rmF regF
      else if op == 0x21 then .andRR rmF regF
      else if op == 0x29 then .subRR rmF regF
      else .xorRR rmF regF
    pure (ins, (off1 + 2) - rip)
  -- `TEST r64, r64` (`85 /r`)
  else if op == 0x85 && rexW && !p66 && !pf3 then do
    let (regF, rmF) ← decodeModRMRegReg code (off1 + 1) rexR rexB
    pure (.testRR rmF regF, (off1 + 2) - rip)
  -- `ADC/SBB r64, imm8` (`83 /2 ib`, `83 /3 ib`)
  else if op == 0x83 && rexW && !p66 && !pf3 then do
    let (regF, rmF) ← decodeModRMRegReg code (off1 + 1) rexR rexB
    let imm8 ← baGet? code (off1 + 2)
    let digit := regF.val % 8
    let imm := signExt8ToU64 imm8
    if digit == 0 then pure (.addImm8 rmF imm, (off1 + 3) - rip)
    else if digit == 2 then pure (.adcImm8 rmF imm, (off1 + 3) - rip)
    else if digit == 3 then pure (.sbbImm8 rmF imm, (off1 + 3) - rip)
    else none
  -- The single-bit shorthand used by assemblers.
  else if op == 0xD1 && rexW && !p66 && !pf3 then do
    let (regF, rmF) ← decodeModRMRegReg code (off1 + 1) rexR rexB
    let digit := regF.val % 8
    if digit == 4 then pure (.shlImm8 rmF 1, (off1 + 2) - rip)
    else if digit == 5 then pure (.shrImm8 rmF 1, (off1 + 2) - rip)
    else none
  -- `SHL/SHR r64, imm8` (`C1 /4 ib`, `C1 /5 ib`)
  else if op == 0xC1 && rexW && !p66 && !pf3 then do
    let (regF, rmF) ← decodeModRMRegReg code (off1 + 1) rexR rexB
    let imm8 ← baGet? code (off1 + 2)
    let digit := regF.val % 8
    if digit == 4 then pure (.shlImm8 rmF imm8, (off1 + 3) - rip)
    else if digit == 5 then pure (.shrImm8 rmF imm8, (off1 + 3) - rip)
    else none
  -- `DEC r64` (`FF /1`)
  else if op == 0xFF && rexW && !p66 && !pf3 then do
    let (regF, rmF) ← decodeModRMRegReg code (off1 + 1) rexR rexB
    if (regF.val % 8) == 1 then pure (.decR rmF, (off1 + 2) - rip)
    else none
  -- `DIV r64` (`48 F7 /6`: non-DOIT variable-time unsigned division!)
  else if op == 0xF7 && rexW && !p66 && !pf3 then do
    let (regF, rmF) ← decodeModRMRegReg code (off1 + 1) rexR rexB
    if (regF.val % 8) == 6 then pure (.divR rmF, (off1 + 2) - rip)
    else none
  -- `JZ rel8` (`74 ib`) / `JNZ rel8` (`75 ib`)
  else if (op == 0x74 || op == 0x75) && !p66 && !pf3 then do
    let rel8 ← baGet? code (off1 + 1)
    if op == 0x74 then pure (.jzRel8 rel8, (off1 + 2) - rip)
    else pure (.jnzRel8 rel8, (off1 + 2) - rip)
  -- Two-byte / three-byte `0F` escape (`CMOVB`, `CMOVAE`, `ADCX`, `ADOX`, `66 0F 3A 44`)
  else if op == 0x0F then do
    let op2 := (← baGet? code (off1 + 1)).toNat
    -- `CMOVB` (`0F 42 /r`) / `CMOVAE` (`0F 43 /r`)
    if op2 == 0xae && !hasRex && !p66 && !pf3 && (baGetD code (off1 + 2)).toNat == 0xe8 then
      pure (.lfence, 3)
    else if (op2 == 0x42 || op2 == 0x43) && rexW && !p66 && !pf3 then do
      let (regF, rmF) ← decodeModRMRegReg code (off1 + 2) rexR rexB
      if op2 == 0x42 then pure (.cmovb regF rmF, (off1 + 3) - rip)
      else pure (.cmovae regF rmF, (off1 + 3) - rip)
    -- `ADCX` (`66 REX.W 0F 38 F6 /r`) & `ADOX` (`F3 REX.W 0F 38 F6 /r`)
    else if op2 == 0x38 then do
      let op3 := (← baGet? code (off1 + 2)).toNat
      if op3 == 0xF6 && rexW then do
        let (regF, rmF) ← decodeModRMRegReg code (off1 + 3) rexR rexB
        if p66 && !pf3 then pure (.adcx regF rmF, (off1 + 4) - rip)
        else if pf3 && !p66 then pure (.adox regF rmF, (off1 + 4) - rip)
        else none
      else none
    -- Legacy SSE `PCLMULQDQ` (`66 [REX] 0F 3A 44 /r ib`)
    else if op2 == 0x3A && p66 && !pf3 then do
      let op3 := (← baGet? code (off1 + 2)).toNat
      if op3 == 0x44 then do
        let (regF, rmF) ← decodeModRMRegReg code (off1 + 3) rexR rexB
        let imm8 ← baGet? code (off1 + 4)
        pure (.pclmulqdq regF rmF imm8, (off1 + 5) - rip)
      else none
    else none
  else none

/-- REX.W MOV and LEA have no mandatory legacy prefix. Check all three
header bytes before reading any ModR/M fields or displacement bytes. -/
@[expose] def decodeX86AtRaw (code : ByteArray) (rip : Nat) : Option (X86Instr × Nat) :=
  let op := baGetD code (rip + 1)
  if (op.toNat == 0x89 || op.toNat == 0x8b || op.toNat == 0x8d) && decide (rip + 3 ≤ code.size) then
    match movFields (baGetD code rip) (baGetD code (rip + 2)) with
    | some (r, b, mode, sib) => movOperand code rip op r b mode sib
    | none => decodeOther code rip
  else decodeOther code rip

/-- Architectural variable-length x86-64 decoder enforcing exact byte length `1 ≤ len ≤ 15`. -/
@[expose] def decodeX86At (code : ByteArray) (rip : Nat) : Option (X86Instr × Nat) :=
  match decodeX86AtRaw code rip with
  | none => none
  | some (ins, len) =>
    if decide (1 ≤ len ∧ len ≤ 15 ∧ rip + len ≤ code.size) then some (ins, len) else none

/-- Every successful decode consumes a complete instruction inside the input. -/
theorem decodeX86At_bounds (code : ByteArray) (rip : Nat) (ins : X86Instr) (len : Nat)
    (h : decodeX86At code rip = some (ins, len)) :
    1 ≤ len ∧ len ≤ 15 ∧ rip + len ≤ code.size := by
  unfold decodeX86At at h
  cases hRaw : decodeX86AtRaw code rip with
  | none => rw [hRaw] at h; cases h
  | some p =>
    rcases p with ⟨i, l⟩
    simp only [hRaw] at h
    split at h
    · rename_i hBnd
      injection h with hPair
      rcases Prod.mk.inj hPair with ⟨_, rfl⟩
      exact of_decide_eq_true hBnd
    · cases h

theorem decodeX86At_len_bounds (code : ByteArray) (rip : Nat) (ins : X86Instr) (len : Nat)
    (h : decodeX86At code rip = some (ins, len)) :
    1 ≤ len ∧ len ≤ 15 := by
  obtain ⟨lo, hi, _⟩ := decodeX86At_bounds code rip ins len h
  exact ⟨lo, hi⟩

/-! Encoding uses the long VEX form where register extension bits are
needed, and a fixed disp32 for every base. This permits relocation without
changing instruction length and covers rbp and r13 even at zero offset. -/

@[expose] def rex64 (r b : X86Reg) : UInt8 :=
  UInt8.ofNat (0x48 + 4 * (r.val / 8) + b.val / 8)

@[expose] def modRM (mode : Nat) (r b : X86Reg) : UInt8 :=
  UInt8.ofNat (64 * mode + 8 * (r.val % 8) + b.val % 8)

@[expose] def leByte (x i : Nat) : UInt8 := UInt8.ofNat (x / 256^i)

@[expose] def encodeMemory (op : UInt8) (r b : X86Reg) (d : Int32) : ByteArray :=
  let u := leByte d.toUInt32.toNat
  if b.val % 8 == 4 then
    ByteArray.mk #[rex64 r b, op, modRM 2 r b, 0x24, u 0, u 1, u 2, u 3]
  else
    ByteArray.mk #[rex64 r b, op, modRM 2 r b, u 0, u 1, u 2, u 3]

@[expose] def encodeStack (op : UInt8) (r : X86Reg) : ByteArray :=
  let opcode := op + UInt8.ofNat (r.val % 8)
  if r.val < 8 then ByteArray.mk #[opcode] else ByteArray.mk #[0x41, opcode]

@[expose] def vex1 (map : Nat) (reg rm : X86Reg) : UInt8 :=
  UInt8.ofNat ((1 - reg.val / 8) * 128 + 64 + (1 - rm.val / 8) * 32 + map)

@[expose] def vex2 (w l : Bool) (vvvv : X86Reg) (pp : Nat) : UInt8 :=
  UInt8.ofNat (128 * w.toNat + (15 - vvvv.val) * 8 + l.toNat * 4 + pp)

@[expose] def encodeVex (map pp : Nat) (w l : Bool) (op : UInt8)
    (r v b : X86Reg) : ByteArray :=
  ByteArray.mk #[0xc4, vex1 map r b, vex2 w l v pp, op, modRM 3 r b]

@[expose] def encodeRR (op : UInt8) (r b : X86Reg) : ByteArray :=
  ByteArray.mk #[rex64 r b, op, modRM 3 r b]

/-- Generate bytes for every represented instruction. The decoded imm8
arithmetic fields are sign-extended UInt64s. Assembly of a value outside
the signed-byte range is rejected by the checked encoder below. -/
@[expose] def x86Bytes : X86Instr → ByteArray
  | .load r b d => encodeMemory 0x8b r b d
  | .store r b d => encodeMemory 0x89 r b d
  | .lea r b d => encodeMemory 0x8d r b d
  | .push r => encodeStack 0x50 r
  | .pop r => encodeStack 0x58 r
  | .movRR d s => encodeRR 0x89 s d
  | .movImm64 d w =>
    let u := leByte w.toNat
    ByteArray.mk #[rex64 0 d, UInt8.ofNat (0xb8 + d.val % 8),
      u 0, u 1, u 2, u 3, u 4, u 5, u 6, u 7]
  | .addRR d s => encodeRR 0x01 s d
  | .adcRR d s => encodeRR 0x11 s d
  | .sbbRR d s => encodeRR 0x19 s d
  | .andRR d s => encodeRR 0x21 s d
  | .subRR d s => encodeRR 0x29 s d
  | .xorRR d s => encodeRR 0x31 s d
  | .testRR d s => encodeRR 0x85 s d
  | .addImm8 d i => (encodeRR 0x83 0 d).push i.toUInt8
  | .adcImm8 d i => (encodeRR 0x83 2 d).push i.toUInt8
  | .sbbImm8 d i => (encodeRR 0x83 3 d).push i.toUInt8
  | .shlImm8 d i => (encodeRR 0xc1 4 d).push i
  | .shrImm8 d i => (encodeRR 0xc1 5 d).push i
  | .cmovb d s => ByteArray.mk #[rex64 d s, 0x0f, 0x42, modRM 3 d s]
  | .cmovae d s => ByteArray.mk #[rex64 d s, 0x0f, 0x43, modRM 3 d s]
  | .divR s => encodeRR 0xf7 6 s
  | .decR d => encodeRR 0xff 1 d
  | .jzRel8 i => ByteArray.mk #[0x74, i]
  | .jnzRel8 i => ByteArray.mk #[0x75, i]
  | .ret => ByteArray.mk #[0xc3]
  | .adcx d s => ByteArray.mk #[0x66, rex64 d s, 0x0f, 0x38, 0xf6, modRM 3 d s]
  | .adox d s => ByteArray.mk #[0xf3, rex64 d s, 0x0f, 0x38, 0xf6, modRM 3 d s]
  | .mulx h l s => encodeVex 2 3 true false 0xf6 h l s
  | .vmovqGprToXmm d s => encodeVex 1 1 true false 0x6e d 0 s
  | .vmovqXmmToGpr d s => encodeVex 1 1 true false 0x7e s 0 d
  | .pclmulqdq d s i => ByteArray.mk #[0x66, rex64 d s, 0x0f, 0x3a, 0x44, modRM 3 d s, i]
  | .vpclmulqdq l d a b i => (encodeVex 3 1 false l 0x44 d a b).push i
  | .vpaddw l d a b => encodeVex 1 1 false l 0xfd d a b
  | .vpsubw l d a b => encodeVex 1 1 false l 0xf9 d a b
  | .vpandn l d a b => encodeVex 1 1 false l 0xdf d a b
  | .vpmullw l d a b => encodeVex 1 1 false l 0xd5 d a b
  | .vpmulhw l d a b => encodeVex 1 1 false l 0xe5 d a b
  | .vpxor l d a b => encodeVex 1 1 false l 0xef d a b
  | .vpsrlq l d s i => (encodeVex 1 1 false l 0x73 2 d s).push i
  | .vpsrldq l d s i => (encodeVex 1 1 false l 0x73 3 d s).push i
  | .vpsllq l d s i => (encodeVex 1 1 false l 0x73 6 d s).push i
  | .vpslldq l d s i => (encodeVex 1 1 false l 0x73 7 d s).push i
  | .vzeroupper => ByteArray.mk #[0xc5, 0xf8, 0x77]
  | .lfence => ByteArray.mk #[0x0f, 0xae, 0xe8]
  | .vzeroall => ByteArray.mk #[0xc5, 0xfc, 0x77]

/-- Fail closed on a non-representable operand or a wrong encoded length. -/
@[expose] def encodeX86 (i : X86Instr) : Option ByteArray :=
  let bs := x86Bytes i
  if decodeX86At bs 0 = some (i, bs.size) then some bs else none

theorem decode_encode (i : X86Instr) (bs : ByteArray) (h : encodeX86 i = some bs) :
    decodeX86At bs 0 = some (i, bs.size) := by
  unfold encodeX86 at h
  dsimp only at h
  split at h
  · rename_i ok
    cases h
    exact ok
  · contradiction

/-- No encoder hypothesis is needed for the entire memory/stack sublanguage. -/
theorem decode_encode_stack : ∀ r : X86Reg,
    decodeX86At (x86Bytes (.push r)) 0 = some (.push r, (x86Bytes (.push r)).size) ∧
    decodeX86At (x86Bytes (.pop r)) 0 = some (.pop r, (x86Bytes (.pop r)).size) := by
  decide +kernel

private theorem fields_roundtrip : ∀ (r b : X86Reg),
    movFields (rex64 r b) (modRM 2 r b) = some (r, b, 2, b.val % 8 == 4) := by
  decide +kernel

private def unpackDisp (d : Int32) : Int32 :=
  let u := leByte d.toUInt32.toNat
  (UInt32.ofNat ((u 0).toNat + 256 * (u 1).toNat +
    65536 * ((u 2).toNat + 256 * (u 3).toNat))).toInt32

private theorem unpackDisp_eq (d : Int32) : unpackDisp d = d := by
  have h := d.toUInt32.toNat_lt
  have bytes (n : Nat) (hn : n < 4294967296) :
      (leByte n 0).toNat + 256 * (leByte n 1).toNat +
      65536 * ((leByte n 2).toNat + 256 * (leByte n 3).toNat) = n := by
    simp only [leByte, UInt8.toNat_ofNat']
    omega
  unfold unpackDisp
  dsimp only
  rw [bytes _ h, UInt32.ofNat_toNat, Int32.toInt32_toUInt32]

theorem decode_encode_memory (r b : X86Reg) (d : Int32) :
    decodeX86At (x86Bytes (.load r b d)) 0 = some (.load r b d, (x86Bytes (.load r b d)).size) ∧
    decodeX86At (x86Bytes (.store r b d)) 0 = some (.store r b d, (x86Bytes (.store r b d)).size) ∧
    decodeX86At (x86Bytes (.lea r b d)) 0 = some (.lea r b d, (x86Bytes (.lea r b d)).size) := by
  have hf (op : UInt8) : movFields (baGetD (encodeMemory op r b d) 0)
      (baGetD (encodeMemory op r b d) (0+2)) = some (r, b, 2, b.val % 8 == 4) := by
    have h := fields_roundtrip r b
    unfold encodeMemory
    dsimp only
    split <;> exact h
  have hd (n : Nat) :
      some (X86Instr.load r b (unpackDisp d), n) = some (.load r b d, n) ∧
      some (X86Instr.store r b (unpackDisp d), n) = some (.store r b d, n) ∧
      some (X86Instr.lea r b (unpackDisp d), n) = some (.lea r b d, n) := by
    rw [unpackDisp_eq]
    exact ⟨rfl, rfl, rfl⟩
  simp only [x86Bytes, decodeX86At, decodeX86AtRaw, hf]
  unfold encodeMemory
  rcases Bool.eq_false_or_eq_true (b.val % 8 == 4) with h | h <;> simp only [h]
  · exact hd 8
  · exact hd 7

theorem decode_encode_movRR (d s : X86Reg) :
    decodeX86At (x86Bytes (.movRR d s)) 0 = some (.movRR d s, 3) := by
  have regs : ∀ (r b : X86Reg),
      movFields (rex64 r b) (modRM 3 r b) = some (r, b, 3, false) := by decide +kernel
  have hf : movFields (baGetD (encodeRR 0x89 s d) 0) (baGetD (encodeRR 0x89 s d) (0+2)) =
      some (s, d, 3, false) := regs s d
  simp only [x86Bytes, decodeX86At, decodeX86AtRaw, hf]
  rfl

/-- Checked assembly covers the full memory and stack operand domains. -/
theorem encodeX86_memory_stack (r b : X86Reg) (d : Int32) :
    encodeX86 (.load r b d) = some (x86Bytes (.load r b d)) ∧
    encodeX86 (.store r b d) = some (x86Bytes (.store r b d)) ∧
    encodeX86 (.lea r b d) = some (x86Bytes (.lea r b d)) ∧
    encodeX86 (.push r) = some (x86Bytes (.push r)) ∧
    encodeX86 (.pop r) = some (x86Bytes (.pop r)) := by
  obtain ⟨hl, hs, ha⟩ := decode_encode_memory r b d
  obtain ⟨hp, hq⟩ := decode_encode_stack r
  exact ⟨ite_eq_left hl, ite_eq_left hs, ite_eq_left ha, ite_eq_left hp, ite_eq_left hq⟩

/-- Previously supported arithmetic, vector and control-flow encodings,
including extended registers, signed immediates and both vector widths. -/
theorem x86_other_encodings :
    ∀ i ∈ ([.vmovqGprToXmm 9 8, .vmovqXmmToGpr 8 14, .pclmulqdq 0 1 0x11,
      .vpclmulqdq true 1 4 9 0, .vpxor false 9 1 8, .vpsrlq false 9 1 60,
      .vpsllq true 11 8 1, .vpsrldq true 1 2 8, .vpslldq false 1 2 4, .vzeroupper,
      .vzeroall, .mulx 7 6 10, .adcx 0 6, .adox 1 7, .movImm64 15 0xfedcba9876543210,
      .xorRR 11 11, .addImm8 0 0xffffffffffffff80, .adcImm8 15 127, .sbbImm8 8 0,
      .addRR 0 1, .adcRR 1 2, .sbbRR 2 3, .subRR 6 7, .andRR 6 9, .shrImm8 6 1,
      .shlImm8 6 9, .testRR 0 1, .cmovb 0 1, .cmovae 1 9, .decR 10, .jnzRel8 0xfe,
      .jzRel8 0x7f, .ret, .divR 8] : List X86Instr),
      decodeX86At (x86Bytes i) 0 = some (i, (x86Bytes i).size) := by decide +kernel

theorem x86_short_memory_examples :
    decodeX86At (ByteArray.mk #[0x48, 0x8b, 0x04, 0x24]) 0 = some (.load 0 4 0, 4) ∧
    decodeX86At (ByteArray.mk #[0x4d, 0x89, 0x4c, 0x24, 0x80]) 0 = some (.store 9 12 (-128), 5) ∧
    decodeX86At (ByteArray.mk #[0x4d, 0x8d, 0x65, 0x7f]) 0 = some (.lea 12 13 127, 4) :=
  ⟨rfl, rfl, rfl⟩

theorem x86_bad_memory_rejected :
    decodeX86At (ByteArray.mk #[0x48, 0x8b, 0x84, 0x24, 1, 2, 3]) 0 = none ∧
    decodeX86At (ByteArray.mk #[0x48, 0x8b, 0x04]) 0 = none ∧
    decodeX86At (ByteArray.mk #[0x4a, 0x8b, 0x04, 0x24]) 0 = none ∧
    decodeX86At (ByteArray.mk #[0x48, 0x8d, 0xc0]) 0 = none ∧
    decodeX86At (ByteArray.mk #[0x48, 0x8b, 0x05, 0, 0, 0, 0]) 0 = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem x86_reserved_vex_rejected :
    decodeX86At (ByteArray.mk #[0xc5, 0xf0, 0x77]) 0 = none ∧
    decodeX86At (ByteArray.mk #[0xc4, 0xe1, 0xfd, 0x6e, 0xc7]) 0 = none ∧
    decodeX86At (ByteArray.mk #[0xc4, 0xe1, 0xf1, 0x7e, 0xc7]) 0 = none :=
  ⟨rfl, rfl, rfl⟩

/-- 256-bit AVX2 vector register (`ymm0..ymm15`) as four 64-bit lanes. -/
structure Ymm256 where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  deriving DecidableEq, Repr, Inhabited

namespace Ymm256
@[expose] def zero : Ymm256 := ⟨0, 0, 0, 0⟩
end Ymm256

/-- Full architectural x86-64 machine state: 16 GPRs (`rax..r15`), 16 `Ymm256` vector banks,
independent `cf`, `ofFlag`, `zf` flags, byte-addressable memory, `rip`, `halted`, and step meter. -/
structure X86MachineState where
  gpr    : Fin 16 → UInt64
  ymm    : Fin 16 → Ymm256
  cf     : Bool
  ofFlag : Bool
  zf     : Bool
  mem    : UInt64 → UInt8
  rip    : Nat
  halted : Bool
  meter  : Nat

/-- Update one register slot in a `Fin 16` bank using `BEq` for fast kernel reduction. -/
@[expose] def setFin16 {α : Type} (bank : Fin 16 → α) (idx : Fin 16) (val : α) : Fin 16 → α :=
  fun i => if i == idx then val else bank i

/-- Prepend a low byte to the higher-order bytes of a word. -/
@[expose] def prependByte (b : UInt8) (w : UInt64) : UInt64 := b.toUInt64 + 256 * w

/-- Read eight consecutive bytes as one little-endian word. -/
@[expose] def readMem64 (m : UInt64 → UInt8) (addr : UInt64) : UInt64 :=
  prependByte (m addr) (prependByte (m (addr + 1))
    (prependByte (m (addr + 2)) (prependByte (m (addr + 3))
    (prependByte (m (addr + 4)) (prependByte (m (addr + 5))
    (prependByte (m (addr + 6)) (prependByte (m (addr + 7)) 0)))))))

/-- Write a 64-bit little-endian word to byte-addressable x86-64 memory. -/
@[expose] def writeMem64 (m : UInt64 → UInt8) (addr val : UInt64) : UInt64 → UInt8 :=
  fun a =>
    if a == addr then val.toUInt8
    else if a == addr + 1 then (val >>> 8).toUInt8
    else if a == addr + 2 then (val >>> 16).toUInt8
    else if a == addr + 3 then (val >>> 24).toUInt8
    else if a == addr + 4 then (val >>> 32).toUInt8
    else if a == addr + 5 then (val >>> 40).toUInt8
    else if a == addr + 6 then (val >>> 48).toUInt8
    else if a == addr + 7 then (val >>> 56).toUInt8
    else m a

/-- Exact 64×64 → 128-bit hardware carryless polynomial product (`VPCLMULQDQ`). -/
@[expose] def clmul128Aux : Nat → BitVec 64 → BitVec 128 → BitVec 128
  | 0, _, _ => 0#128
  | k + 1, a, b =>
    let rest := clmul128Aux k (a >>> 1) (b <<< 1)
    if a.getLsbD 0 then b ^^^ rest else rest

@[expose] def clmul128 (a b : BitVec 64) : BitVec 128 :=
  clmul128Aux 64 a (b.setWidth 128)

@[expose] def clmulLo64 (a b : UInt64) : UInt64 :=
  UInt64.ofBitVec ((clmul128 a.toBitVec b.toBitVec).setWidth 64)

@[expose] def clmulHi64 (a b : UInt64) : UInt64 :=
  UInt64.ofBitVec (((clmul128 a.toBitVec b.toBitVec) >>> 64).setWidth 64)

/-- 128-bit logical right byte shift (`VPSRLDQ`) low 64-bit lane. -/
@[expose] def shrdqLo64 (imm : Nat) (w0 w1 : UInt64) : UInt64 :=
  if imm ≥ 16 then 0
  else if imm == 0 then w0
  else if imm == 8 then w1
  else if imm < 8 then
    let bits := imm * 8
    (w0 >>> UInt64.ofNat bits) ||| (w1 <<< UInt64.ofNat (64 - bits))
  else
    let bits := (imm - 8) * 8
    w1 >>> UInt64.ofNat bits

/-- 128-bit logical right byte shift (`VPSRLDQ`) high 64-bit lane. -/
@[expose] def shrdqHi64 (imm : Nat) (w1 : UInt64) : UInt64 :=
  if imm ≥ 8 then 0
  else w1 >>> UInt64.ofNat (imm * 8)

/-- 128-bit logical left byte shift (`VPSLLDQ`) low 64-bit lane. -/
@[expose] def shldqLo64 (imm : Nat) (w0 : UInt64) : UInt64 :=
  if imm ≥ 8 then 0
  else w0 <<< UInt64.ofNat (imm * 8)

/-- 128-bit logical left byte shift (`VPSLLDQ`) high 64-bit lane. -/
@[expose] def shldqHi64 (imm : Nat) (w0 w1 : UInt64) : UInt64 :=
  if imm ≥ 16 then 0
  else if imm == 0 then w1
  else if imm == 8 then w0
  else if imm < 8 then
    let bits := imm * 8
    (w1 <<< UInt64.ofNat bits) ||| (w0 >>> UInt64.ofNat (64 - bits))
  else
    let bits := (imm - 8) * 8
    w0 <<< UInt64.ofNat bits

/-- 64-bit logical right shift (`VPSRLQ` / `SHR`): returns `0` for `cnt ≥ 64` (AVX semantics). -/
@[expose] def vshr64 (cnt : Nat) (w : UInt64) : UInt64 :=
  if cnt ≥ 64 then 0 else w >>> UInt64.ofNat cnt

/-- 64-bit logical left shift (`VPSLLQ` / `SHL`): returns `0` for `cnt ≥ 64` (AVX semantics). -/
@[expose] def vshl64 (cnt : Nat) (w : UInt64) : UInt64 :=
  if cnt ≥ 64 then 0 else w <<< UInt64.ofNat cnt

/-- Unsigned 64×64 → 128 high limb (`MULX`). -/
@[expose] def mulHi64 (a b : UInt64) : UInt64 :=
  UInt64.ofNat ((a.toNat * b.toNat) / 0x10000000000000000)

/-- Unsigned 64×64 → 128 low limb (`MULX`). -/
@[expose] def mulLo64 (a b : UInt64) : UInt64 :=
  UInt64.ofNat ((a.toNat * b.toNat) % 0x10000000000000000)

/-- Carry flag (`0` or `1`) of `a + b + carryIn`. -/
@[expose] def addCarryBit (a b : UInt64) (cIn : Nat) : UInt64 :=
  if decide (a.toNat + b.toNat + cIn ≥ 0x10000000000000000) then 1 else 0

/-- Borrow flag (`0` or `1`) of `a - b - borrowIn`. -/
@[expose] def subBorrowBit (a b : UInt64) (bIn : Nat) : UInt64 :=
  if decide (a.toNat < b.toNat + bIn) then 1 else 0

/-- Unsigned 64-bit remainder (returns `0` on divisor `0`). -/
@[expose] def u64Rem (a b : UInt64) : UInt64 :=
  if b == 0 then 0 else a % b

@[expose] def addOverflow (a b res : UInt64) : Bool :=
  ((a ^^^ res) &&& (b ^^^ res)).toBitVec.msb

@[expose] def subOverflow (a b res : UInt64) : Bool :=
  ((a ^^^ b) &&& (a ^^^ res)).toBitVec.msb

@[expose] def shiftCarry (left : Bool) (k : Nat) (a : UInt64) : Bool :=
  ((a >>> UInt64.ofNat (if left then 64 - k else k - 1)) &&& 1) != 0

/-- Only count one defines OF. For larger counts use the deterministic
    extension in the reference shift evaluator. Zero bypasses the write. -/
@[expose] def shiftOverflow (left : Bool) (k : Nat) (a : UInt64) : Bool :=
  if left then (a <<< UInt64.ofNat k).toBitVec.msb != shiftCarry true k a
  else a.toBitVec.msb

/-- Exception vector zero. The metering fault has priority. -/
@[expose] def faultDivideError : Nat := 0

/-- Split the dividend for the binary operators of the lifting table.
    The sum of the two remainders needs at most one correction. Testing
    against the gap avoids wrapping when the divisor itself has bit 63 set. -/
@[expose] def divParts (hi lo d : UInt64) : UInt64 × UInt64 :=
  let upper := hi.toNat * 2^64
  let q := UInt64.ofNat (upper / d.toNat) + UInt64.ofNat (lo.toNat / d.toNat)
  let rh := UInt64.ofNat (upper % d.toNat)
  let rl := UInt64.ofNat (lo.toNat % d.toNat)
  let gap := d - rh
  if gap.toNat ≤ rl.toNat then (q + 1, rl - gap) else (q, rh + rl)

private theorem div_decomp (x d q r : Nat) (he : x = d*q+r) (hr : r < d) :
    x / d = q ∧ x % d = r := by
  rw [he, Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hr),
    Nat.div_eq_of_lt hr, Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  exact ⟨rfl, rfl⟩

private theorem gap_mod (r k R : Nat) (hr : r < k) (hk : k < R) :
    (R - r + k) % R = k - r := by
  rw [show R - r + k = k - r + R by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem div_boundary (hi lo d R : Nat) (h : hi < d) (l : lo < R) :
    (hi * R + lo) / d < R := by
  apply Nat.div_lt_of_lt_mul
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left l _)
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h)

private theorem rem_sum_sub (a b d R : Nat) (ha : a < d) (hb : b < d)
    (hd : d < R) (ge : d - a ≤ b) :
    (R - (d - a) + b) % R = a + b - d := by
  rw [show R - (d - a) + b = a + b - d + R by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem div_split_hi (x y k : Nat) (hk : 0 < k)
    (ge : k - x%k ≤ y%k) :
    (x+y)/k = x/k + y/k + 1 ∧ (x+y)%k = x%k + y%k - k := by
  have hx := Nat.mod_lt x hk
  have hy := Nat.mod_lt y hk
  have ha := Nat.div_add_mod x k
  have hb := Nat.div_add_mod y k
  exact div_decomp _ _ _ _ (by rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega) (by omega)

private theorem div_split_lo (x y k : Nat) (hk : 0 < k)
    (lt : ¬ k - x%k ≤ y%k) :
    (x+y)/k = x/k + y/k ∧ (x+y)%k = x%k + y%k := by
  have hx := Nat.mod_lt x hk
  have ha := Nat.div_add_mod x k
  have hb := Nat.div_add_mod y k
  exact div_decomp _ _ _ _ (by rw [Nat.mul_add]; omega) (by omega)

private theorem div_sum_words (x y k r : Nat) (hk : 0 < k) (hd : k < r)
    (fit : (x + y) / k < r) :
    let q := (x / k % r + y / k % r) % r
    let rh := x % k % r
    let rl := y % k % r
    let gap := (r - rh + k) % r
    (if gap ≤ rl then (q+1)%r else q) = (x+y)/k ∧
    (if gap ≤ rl then (r-gap+rl)%r else (rh+rl)%r) = (x+y)%k := by
  have hx := Nat.mod_lt x hk
  have hy := Nat.mod_lt y hk
  dsimp only
  rw [Nat.mod_eq_of_lt (Nat.lt_trans hx hd), Nat.mod_eq_of_lt (Nat.lt_trans hy hd),
    gap_mod _ _ _ hx hd, ← Nat.add_mod]
  by_cases c : k - x%k ≤ y%k
  · obtain ⟨hq, hr⟩ := div_split_hi x y k hk c
    simp only [c, ↓reduceIte]
    rw [Nat.mod_add_mod, ← hq, Nat.mod_eq_of_lt fit, hr]
    exact ⟨rfl, rem_sum_sub _ _ _ _ hx hy hd c⟩
  · obtain ⟨hq, hr⟩ := div_split_lo x y k hk c
    simp only [c, ↓reduceIte]
    rw [← hq, Nat.mod_eq_of_lt fit, ← hr,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ hk) hd)]
    exact ⟨rfl, rfl⟩

theorem divParts_spec (hi lo d : UInt64) (h : hi.toNat < d.toNat) :
    (divParts hi lo d).1.toNat = (hi.toNat * 2^64 + lo.toNat) / d.toNat ∧
    (divParts hi lo d).2.toNat = (hi.toNat * 2^64 + lo.toNat) % d.toNat := by
  simp only [divParts, apply_ite Prod.fst, apply_ite Prod.snd, apply_ite UInt64.toNat,
    UInt64.toNat_add, UInt64.toNat_sub, UInt64.toNat_one, UInt64.toNat_ofNat']
  exact div_sum_words _ _ _ _ (Nat.zero_lt_of_lt h) d.toNat_lt
    (div_boundary hi.toNat lo.toNat d.toNat _ h lo.toNat_lt)

theorem x86_div_uses_high_word :
    divParts 1 7 3 = (6148914691236517207, 2) := rfl

@[expose] section
/-- Flat architectural register space for `x86ElfSig` (`16` GPRs + `64` `Ymm` 64-bit lanes + flags). -/
inductive X86ElfReg where
  | gpr        (r : Fin 16)
  | ymmLane    (v : Fin 16) (lane : Fin 4)
  | flagCf
  | flagOf
  | flagZf
  | flagHalted
  deriving DecidableEq, Repr

/-- Unary architectural operators for `x86ElfSig`. -/
inductive X86Op1 where
  | addr (disp : Int32)
  | stack | push | address (d : Int32)
  | vshr     (cnt : Nat)
  | vshl     (cnt : Nat)
  | gprShr   (cnt : Nat)
  | gprShl   (cnt : Nat)
  | shrdqHi  (imm : Nat)
  | shldqLo  (imm : Nat)
  | dec64
  | decOverflow
  | shiftedOut (left : Bool) (k : Nat)
  | shiftOf (left : Bool) (k : Nat)
  | isZero64
  deriving DecidableEq, Repr

/-- Binary architectural operators for `x86ElfSig` (note `divU64` / `remU64` are non-DOIT!). -/
inductive X86Op2 where
  | clmulLo
  | clmulHi
  | shrdqLo (imm : Nat)
  | shldqHi (imm : Nat)
  | mulLo
  | mulHi
  | add0
  | add1
  | add0Carry
  | add1Carry
  | sub0
  | sub1
  | sub0Borrow
  | sub1Borrow
  | xor64
  | mul16 (hi : Bool)
  | packed16 (sub : Bool)
  | andnot64
  | and64
  | overflow (sub carry : Bool)
  | divHigh
  | remHigh
  | divU64
  | remU64
  deriving DecidableEq, Repr

/-- Predicate operators for `x86ElfSig`. -/
inductive X86PredOp where
  | isNonZero
  | divFault
  | geU
  deriving DecidableEq, Repr

end

abbrev X86State := X86MachineState

@[expose] def clmul64 := clmul128

end Aurora.Mounts.VerifiedElfMount
