module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Core.BunchedUmem
public import Aurora.Core.Syntax
public import Aurora.Lift.MachineTable
public import Aurora.Link.SemanticType

/-!
# `Aurora.Mounts.VerifiedElfMount` — Real ELF64 `.text`/`.symtab` Slicer, Variable-Length x86-64 `REX`/`VEX` Decoder, & `InhabitsSemFn` Machine-Code Proofs

Mounts an authentic total ELF64 binary parser, variable-length x86-64 `REX`/`VEX` machine-code
decoder, and `SydTv` cut-point translation validation directly onto `Aurora.Lift.Machine`,
`Aurora.Lift.Table`, `Aurora.Lift.TableLoopCert`, and `Aurora.Link.InhabitsSemFn` with zero
compiler trust.

1. **Total ELF64 `.text` & `.symtab` Function Slicer (`parseElf64Ehdr`, `parseElf64Shdrs`,
   `findElf64TextSection`, `extractElf64FuncBytes`)**:
   - Validates `\x7fELF`, `EI_CLASS = 2` (64-bit), `EI_DATA = 1` (little-endian), `e_machine = 0x3E`
     (`EM_X86_64`), `e_ehsize = 64`, `e_shentsize = 64`, `e_shstrndx < e_shnum`, and section-header
     table bounds `e_shoff + e_shnum * 64 ≤ elf.size`;
   - Walks `.shstrtab` to locate `".text"` (`SHT_PROGBITS = 1`, `SHF_ALLOC | SHF_EXECINSTR = 0x6`)
     and `.symtab` (`SHT_SYMTAB = 2`, `sh_entsize = 24`) + linked `.strtab` to slice `STT_FUNC`
     symbols with **`extractElf64FuncBytes_in_text_bounds`**.

2. **Variable-Length x86-64 `REX`/`VEX` Decoder (`decodeX86At`) & `x86ElfTable`**:
   - Decodes 1–15 byte x86-64 encodings covering AVX/CLMUL (`VMOVQ`, `VPCLMULQDQ`, `VPXOR`,
     `VPSRLQ`, `VPSLLQ`, `VPSRLDQ`, `VPSLLDQ`, `VZEROUPPER`, `VZEROALL`), BMI2/ADX (`MULX`,
     `ADCX`, `ADOX`), scalar ALU & constant-time selects (`MOV`, `XOR`, `ADD`, `ADC`, `SUB`, `SBB`,
     `AND`, `SHR`, `SHL`, `TEST`, `CMOVB`, `CMOVAE`, `DEC`, `JZ`, `JNZ`, `RET`), and non-DOIT
     variable-time division (`DIV r64`: `48 F7 /6`);
   - Proves `Table.sound` for `x86ElfTable (text : ByteArray)` across all decoded instructions and
     proves **`x86_div_violates_doitSafe`** (negative constant-time refusal).

3. The embedded relocatable is assembled from `tools/verified_elf.S`. Its primary
   exports are a VEX carryless product with polynomial reduction and a two-round
   CIOS Montgomery product. A separate one-word power loop exercises arbitrary
   trip counts in the translation validator. CMOV assumes data-operand-independent
   timing mode, as in the instruction contract. The cost model counts ISA steps
   and observations, without making a cycle-level claim.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

public section

namespace Aurora.Mounts.VerifiedElfMount

open Aurora.Core
open Aurora.Core.Umem
open Aurora.Core.Syntax
open Aurora.Lift
open Aurora.Link

/-! ## 1. Total ELF64 `.text` & `.symtab` Function Byte Slicer Over `ByteArray` -/

/-- Bounds-checked `ByteArray` byte lookup returning `none` when out of bounds. -/
@[expose] def baGet? (bs : ByteArray) (off : Nat) : Option UInt8 :=
  if h : off < bs.size then some bs[off] else none

/-- Bounds-checked `ByteArray` byte lookup defaulting to `0` out of bounds. -/
@[expose] def baGetD (bs : ByteArray) (off : Nat) : UInt8 :=
  if h : off < bs.size then bs[off] else 0

/-- Read an unsigned 16-bit little-endian integer at byte offset `off`. -/
@[expose] def baReadU16LE (bs : ByteArray) (off : Nat) : Nat :=
  (baGetD bs off).toNat + 256 * (baGetD bs (off + 1)).toNat

/-- Read an unsigned 32-bit little-endian integer at byte offset `off`. -/
@[expose] def baReadU32LE (bs : ByteArray) (off : Nat) : Nat :=
  baReadU16LE bs off + 65536 * baReadU16LE bs (off + 2)

/-- Read an unsigned 64-bit little-endian integer at byte offset `off`. -/
@[expose] def baReadU64LE (bs : ByteArray) (off : Nat) : Nat :=
  baReadU32LE bs off + 4294967296 * baReadU32LE bs (off + 4)

/-- Structural slice of `len` bytes starting at `off` into a `List UInt8`. -/
@[expose] def baSliceList (bs : ByteArray) : Nat → Nat → List UInt8
  | _, 0 => []
  | off, n + 1 => baGetD bs off :: baSliceList bs (off + 1) n

/-- Total, kernel-reducible `ByteArray` subslice of length `len` starting at `off`. -/
@[expose] def baSliceBytes (bs : ByteArray) (off len : Nat) : ByteArray :=
  ByteArray.mk (baSliceList bs off len).toArray

private theorem baSliceList_length (bs : ByteArray) :
    (off len : Nat) → (baSliceList bs off len).length = len
  | _, 0 => rfl
  | off, n + 1 => congrArg Nat.succ (baSliceList_length bs (off + 1) n)

private theorem baSliceBytes_size (bs : ByteArray) (off len : Nat) :
    (baSliceBytes bs off len).size = len := by
  unfold baSliceBytes
  change (baSliceList bs off len).toArray.size = len
  rw [Array.size_toArray]
  exact baSliceList_length bs off len

/-- Structural NUL-terminated C-string byte reader bounded by `fuel`. -/
@[expose] def baReadCStrBytesAux (bs : ByteArray) (off : Nat) : Nat → List UInt8
  | 0 => []
  | fuel + 1 =>
    let b := baGetD bs off
    if b == 0 then [] else b :: baReadCStrBytesAux bs (off + 1) fuel

/-- Read NUL-terminated bytes at offset `nameOff` inside string table `[tabOff, tabOff + tabSize)`. -/
@[expose] def baReadCStrBytes (bs : ByteArray) (tabOff tabSize nameOff : Nat) : List UInt8 :=
  if nameOff < tabSize then
    baReadCStrBytesAux bs (tabOff + nameOff) (tabSize - nameOff)
  else
    []

/-- ASCII byte encoding of a symbol or section name. -/
@[expose] def asciiBytesOfString (s : String) : List UInt8 :=
  s.toList.map (fun c => UInt8.ofNat c.toNat)

/-- Parsed 64-byte `Elf64_Ehdr` header validated for 64-bit little-endian x86-64. -/
structure Elf64Ehdr where
  eiClass    : UInt8
  eiData     : UInt8
  eType      : Nat
  eMachine   : Nat
  eEhsize    : Nat
  eShoff     : Nat
  eShentsize : Nat
  eShnum     : Nat
  eShstrndx  : Nat
  deriving DecidableEq, Repr

/-- Parsed 64-byte `Elf64_Shdr` section header record. -/
structure Elf64Shdr where
  shName    : Nat
  shType    : Nat
  shFlags   : Nat
  shOffset  : Nat
  shSize    : Nat
  shLink    : Nat
  shEntsize : Nat
  deriving DecidableEq, Repr

/-- Parsed 24-byte `Elf64_Sym` symbol table entry. -/
structure Elf64Sym where
  stName  : Nat
  stInfo  : UInt8
  stShndx : Nat
  stValue : Nat
  stSize  : Nat
  deriving DecidableEq, Repr

/-- Exact machine-code byte slice extracted for a named `STT_FUNC` symbol in `.text`. -/
structure ElfSlicedFunc where
  symName     : String
  machine     : Nat
  textShIndex : Nat
  textOffset  : Nat
  textSize    : Nat
  symValue    : Nat
  symSize     : Nat
  fileOffset  : Nat
  bytes       : ByteArray

/-- Parse and validate a 64-byte ELF64 header:
checks `\x7fELF`, `EI_CLASS == 2` (64-bit), `EI_DATA == 1` (LSB), `e_machine == 0x3E` (`EM_X86_64`),
`e_ehsize == 64`, `e_shentsize == 64`, `e_shstrndx < e_shnum`, and
`e_shoff + e_shnum * 64 ≤ elf.size`. -/
@[expose] def parseElf64Ehdr (elf : ByteArray) : Option Elf64Ehdr :=
  if decide (64 ≤ elf.size) then
    let b0 := baGetD elf 0
    let b1 := baGetD elf 1
    let b2 := baGetD elf 2
    let b3 := baGetD elf 3
    let cls := baGetD elf 4
    let dat := baGetD elf 5
    if b0 == 0x7f && b1 == 0x45 && b2 == 0x4c && b3 == 0x46 && cls == 2 && dat == 1 then
      let eType := baReadU16LE elf 16
      let eMachine := baReadU16LE elf 18
      let eShoff := baReadU64LE elf 40
      let eEhsize := baReadU16LE elf 52
      let eShentsize := baReadU16LE elf 58
      let eShnum := baReadU16LE elf 60
      let eShstrndx := baReadU16LE elf 62
      if eMachine == 0x3E && eEhsize == 64 && eShentsize == 64 &&
         decide (eShstrndx < eShnum) && decide (eShoff + eShnum * 64 ≤ elf.size) then
        some {
          eiClass    := cls
          eiData     := dat
          eType      := eType
          eMachine   := eMachine
          eEhsize    := eEhsize
          eShoff     := eShoff
          eShentsize := eShentsize
          eShnum     := eShnum
          eShstrndx  := eShstrndx
        }
      else none
    else none
  else none

/-- Parse `count` consecutive 64-byte `Elf64_Shdr` entries starting at `off`. -/
@[expose] def parseElf64ShdrsLoop (elf : ByteArray) : Nat → Nat → List Elf64Shdr
  | 0, _ => []
  | n + 1, off =>
    let sh : Elf64Shdr := {
      shName    := baReadU32LE elf off
      shType    := baReadU32LE elf (off + 4)
      shFlags   := baReadU64LE elf (off + 8)
      shOffset  := baReadU64LE elf (off + 24)
      shSize    := baReadU64LE elf (off + 32)
      shLink    := baReadU32LE elf (off + 40)
      shEntsize := baReadU64LE elf (off + 56)
    }
    sh :: parseElf64ShdrsLoop elf n (off + 64)

/-- Parse the full `Elf64_Shdr` section header table of `elf`. -/
@[expose] def parseElf64Shdrs (elf : ByteArray) (eh : Elf64Ehdr) : List Elf64Shdr :=
  parseElf64ShdrsLoop elf eh.eShnum eh.eShoff

/-- Structural list index lookup. -/
@[expose] def listNth? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listNth? xs n

/-- Walk `shdrs` resolving section names in `.shstrtab` to find `".text"` with
`SHT_PROGBITS` (`1`), `SHF_ALLOC | SHF_EXECINSTR` (`0x6`), and in-bounds `shOffset + shSize ≤ elf.size`. -/
@[expose] def findElf64TextSectionAux (elf : ByteArray) (shstrSh : Elf64Shdr) :
    Nat → List Elf64Shdr → Option (Nat × Elf64Shdr)
  | _, [] => none
  | idx, sh :: rest =>
    if sh.shType == 1 && (sh.shFlags &&& 0x6) == 0x6 &&
       baReadCStrBytes elf shstrSh.shOffset shstrSh.shSize sh.shName == asciiBytesOfString ".text" &&
       decide (sh.shOffset + sh.shSize ≤ elf.size) then
      some (idx, sh)
    else
      findElf64TextSectionAux elf shstrSh (idx + 1) rest

/-- Locate the executable `".text"` section and its section index via `.shstrtab`. -/
@[expose] def findElf64TextSection (elf : ByteArray) (eh : Elf64Ehdr) (shdrs : List Elf64Shdr) :
    Option (Nat × Elf64Shdr) :=
  match listNth? shdrs eh.eShstrndx with
  | none => none
  | some shstrSh =>
    if decide (shstrSh.shOffset + shstrSh.shSize ≤ elf.size) then
      findElf64TextSectionAux elf shstrSh 0 shdrs
    else none

/-- Locate `.symtab` (`SHT_SYMTAB = 2`, `sh_entsize = 24`, in-bounds). -/
@[expose] def findElf64SymtabSection (elf : ByteArray) : List Elf64Shdr → Option Elf64Shdr
  | [] => none
  | sh :: rest =>
    if sh.shType == 2 && sh.shEntsize == 24 && decide (sh.shOffset + sh.shSize ≤ elf.size) then
      some sh
    else
      findElf64SymtabSection elf rest

/-- Parse `count` consecutive 24-byte `Elf64_Sym` entries starting at `off`. -/
@[expose] def parseElf64SymsLoop (elf : ByteArray) : Nat → Nat → List Elf64Sym
  | 0, _ => []
  | n + 1, off =>
    let sym : Elf64Sym := {
      stName  := baReadU32LE elf off
      stInfo  := baGetD elf (off + 4)
      stShndx := baReadU16LE elf (off + 6)
      stValue := baReadU64LE elf (off + 8)
      stSize  := baReadU64LE elf (off + 16)
    }
    sym :: parseElf64SymsLoop elf n (off + 24)

/-- Match a named `STT_FUNC` symbol inside `.text` and slice its exact machine-code `ByteArray`. -/
@[expose] def matchElf64FuncSym (elf : ByteArray) (strSh : Elf64Shdr)
    (eh : Elf64Ehdr) (textIdx : Nat) (textSh : Elf64Shdr) (symName : String) :
    List Elf64Sym → Option ElfSlicedFunc
  | [] => none
  | sym :: rest =>
    if (sym.stInfo &&& 0x0f) == 2 &&
       sym.stShndx == textIdx &&
       decide (0 < sym.stSize) &&
       decide (sym.stValue + sym.stSize ≤ textSh.shSize) &&
       decide (textSh.shOffset + textSh.shSize ≤ elf.size) &&
       baReadCStrBytes elf strSh.shOffset strSh.shSize sym.stName == asciiBytesOfString symName then
      let fOff := textSh.shOffset + sym.stValue
      some {
        symName     := symName
        machine     := eh.eMachine
        textShIndex := textIdx
        textOffset  := textSh.shOffset
        textSize    := textSh.shSize
        symValue    := sym.stValue
        symSize     := sym.stSize
        fileOffset  := fOff
        bytes       := baSliceBytes elf fOff sym.stSize
      }
    else
      matchElf64FuncSym elf strSh eh textIdx textSh symName rest

/-- Total ELF64 `.text` + `.symtab` function byte slicer. -/
@[expose] def extractElf64FuncBytes (elf : ByteArray) (symName : String) : Option ElfSlicedFunc :=
  match parseElf64Ehdr elf with
  | none => none
  | some eh =>
    let shdrs := parseElf64Shdrs elf eh
    match findElf64TextSection elf eh shdrs, findElf64SymtabSection elf shdrs with
    | some (textIdx, textSh), some symSh =>
      match listNth? shdrs symSh.shLink with
      | none => none
      | some strSh =>
        if decide (strSh.shOffset + strSh.shSize ≤ elf.size) then
          let syms := parseElf64SymsLoop elf (symSh.shSize / 24) symSh.shOffset
          matchElf64FuncSym elf strSh eh textIdx textSh symName syms
        else none
    | _, _ => none

private theorem parseElf64Ehdr_machine (elf : ByteArray) (eh : Elf64Ehdr)
    (h : parseElf64Ehdr elf = some eh) :
    eh.eMachine = 0x3E ∧ eh.eiClass = 2 ∧ eh.eiData = 1 ∧
    eh.eEhsize = 64 ∧ eh.eShentsize = 64 ∧
    eh.eShstrndx < eh.eShnum ∧ eh.eShoff + eh.eShnum * 64 ≤ elf.size := by
  unfold parseElf64Ehdr at h
  split at h
  · split at h
    · rename_i hMagic
      split at h
      · rename_i hHdr
        injection h with hEq
        subst hEq
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hMagic hHdr
        rcases hMagic with ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hCls⟩, hDat⟩
        rcases hHdr with ⟨⟨⟨⟨hMach, hEh⟩, hShEnt⟩, hIdx⟩, hBnd⟩
        exact ⟨hMach, hCls, hDat, hEh, hShEnt, hIdx, hBnd⟩
      · cases h
    · cases h
  · cases h

private theorem findElf64TextSectionAux_props (elf : ByteArray) (shstrSh : Elf64Shdr) :
    (idx : Nat) → (shdrs : List Elf64Shdr) → (resIdx : Nat) → (textSh : Elf64Shdr) →
    findElf64TextSectionAux elf shstrSh idx shdrs = some (resIdx, textSh) →
    textSh.shType = 1 ∧ (textSh.shFlags &&& 0x6) = 0x6 ∧ textSh.shOffset + textSh.shSize ≤ elf.size
  | _, [], _, _, h => by cases h
  | idx, sh :: rest, resIdx, textSh, h => by
    unfold findElf64TextSectionAux at h
    split at h
    · rename_i hCond
      injection h with hPair
      rcases Prod.mk.inj hPair with ⟨_, hSh⟩
      subst hSh
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
      exact ⟨hCond.1.1.1, hCond.1.1.2, hCond.2⟩
    · exact findElf64TextSectionAux_props elf shstrSh (idx + 1) rest resIdx textSh h

private theorem findElf64TextSection_props (elf : ByteArray) (eh : Elf64Ehdr)
    (shdrs : List Elf64Shdr) (textIdx : Nat) (textSh : Elf64Shdr)
    (h : findElf64TextSection elf eh shdrs = some (textIdx, textSh)) :
    textSh.shType = 1 ∧ (textSh.shFlags &&& 0x6) = 0x6 ∧ textSh.shOffset + textSh.shSize ≤ elf.size := by
  unfold findElf64TextSection at h
  cases hNth : listNth? shdrs eh.eShstrndx with
  | none => rw [hNth] at h; cases h
  | some shstrSh =>
    rw [hNth] at h
    split at h
    · exact findElf64TextSectionAux_props elf shstrSh 0 shdrs textIdx textSh h
    · cases h

private theorem matchElf64FuncSym_bounds (elf : ByteArray) (strSh : Elf64Shdr)
    (eh : Elf64Ehdr) (textIdx : Nat) (textSh : Elf64Shdr) (symName : String) :
    (syms : List Elf64Sym) → (fn : ElfSlicedFunc) →
    matchElf64FuncSym elf strSh eh textIdx textSh symName syms = some fn →
    fn.textShIndex = textIdx ∧
    fn.textOffset = textSh.shOffset ∧
    fn.textSize = textSh.shSize ∧
    fn.fileOffset = textSh.shOffset + fn.symValue ∧
    0 < fn.symSize ∧
    fn.symValue + fn.symSize ≤ textSh.shSize ∧
    fn.bytes.size = fn.symSize ∧
    fn.fileOffset + fn.bytes.size ≤ elf.size
  | [], _, h => by cases h
  | sym :: rest, fn, h => by
    unfold matchElf64FuncSym at h
    split at h
    · rename_i hCond
      injection h with hFn
      subst hFn
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
      rcases hCond with ⟨⟨⟨⟨⟨_, _⟩, hPos⟩, hInText⟩, hTextInFile⟩, _⟩
      have hSz : (baSliceBytes elf (textSh.shOffset + sym.stValue) sym.stSize).size = sym.stSize :=
        baSliceBytes_size elf (textSh.shOffset + sym.stValue) sym.stSize
      refine ⟨rfl, rfl, rfl, rfl, hPos, hInText, hSz, ?_⟩
      rw [hSz]
      omega
    · exact matchElf64FuncSym_bounds elf strSh eh textIdx textSh symName rest fn h

/-- **ELF64 `.text` Bounds & Header Soundness (`extractElf64FuncBytes_in_text_bounds`):**
Any `some fn` returned by `extractElf64FuncBytes` lies strictly inside a validated `EM_X86_64`
`SHT_PROGBITS` `SHF_ALLOC | SHF_EXECINSTR` `.text` section of `elf`, with exact sliced byte length
`fn.bytes.size = fn.symSize` and `fn.fileOffset + fn.bytes.size ≤ elf.size`. -/
theorem extractElf64FuncBytes_in_text_bounds (elf : ByteArray) (symName : String)
    (fn : ElfSlicedFunc) (hOk : extractElf64FuncBytes elf symName = some fn) :
    ∃ eh textSh,
      parseElf64Ehdr elf = some eh ∧
      eh.eMachine = 0x3E ∧
      findElf64TextSection elf eh (parseElf64Shdrs elf eh) = some (fn.textShIndex, textSh) ∧
      textSh.shType = 1 ∧
      (textSh.shFlags &&& 0x6) = 0x6 ∧
      fn.textOffset = textSh.shOffset ∧
      fn.textSize = textSh.shSize ∧
      fn.fileOffset = textSh.shOffset + fn.symValue ∧
      0 < fn.symSize ∧
      fn.symValue + fn.symSize ≤ textSh.shSize ∧
      fn.bytes.size = fn.symSize ∧
      fn.fileOffset + fn.bytes.size ≤ elf.size := by
  unfold extractElf64FuncBytes at hOk
  cases hEh : parseElf64Ehdr elf with
  | none => rw [hEh] at hOk; cases hOk
  | some eh =>
    rw [hEh] at hOk
    dsimp only at hOk
    cases hTxt : findElf64TextSection elf eh (parseElf64Shdrs elf eh) with
    | none => rw [hTxt] at hOk; cases hOk
    | some txtPair =>
      rcases txtPair with ⟨textIdx, textSh⟩
      rw [hTxt] at hOk
      cases hSym : findElf64SymtabSection elf (parseElf64Shdrs elf eh) with
      | none => rw [hSym] at hOk; cases hOk
      | some symSh =>
        rw [hSym] at hOk
        cases hStr : listNth? (parseElf64Shdrs elf eh) symSh.shLink with
        | none => rw [hStr] at hOk; cases hOk
        | some strSh =>
          rw [hStr] at hOk
          split at hOk
          · have hEhProps := parseElf64Ehdr_machine elf eh hEh
            have hTxtProps := findElf64TextSection_props elf eh (parseElf64Shdrs elf eh) textIdx textSh hTxt
            have hSymBnd := matchElf64FuncSym_bounds elf strSh eh textIdx textSh symName
              (parseElf64SymsLoop elf (symSh.shSize / 24) symSh.shOffset) fn hOk
            rcases hSymBnd with ⟨hIdxEq, hOffEq, hSzEq, hFOff, hPos, hInTxt, hBSz, hFileBnd⟩
            refine ⟨eh, textSh, hEh, hEhProps.1, ?_, hTxtProps.1, hTxtProps.2.1,
              hOffEq, hSzEq, hFOff, hPos, hInTxt, hBSz, hFileBnd⟩
            rw [hIdxEq]
            exact hTxt
          · cases hOk

/-! ## 2. Real Variable-Length x86-64 `REX`/`VEX` Machine-Code Byte Decoder -/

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
  -- BMI2 / ADX (`s2n-bignum` parallel dual-carry limb arithmetic)
  | mulx          (hiDst loDst src : Fin 16)
  | adcx          (dst src : Fin 16)
  | adox          (dst src : Fin 16)
  -- GPR ALU, constant-time `CMOV`, loop control, & `RET`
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

/-- Convert `n % 16` into `Fin 16`. -/
@[expose] def fin16OfNat (n : Nat) : Fin 16 :=
  ⟨n % 16, Nat.mod_lt n (by decide)⟩

/-- Sign-extend an 8-bit immediate/displacement to 64-bit two's-complement `UInt64`. -/
@[expose] def signExt8ToU64 (b : UInt8) : UInt64 :=
  if b.toNat < 128 then UInt64.ofNat b.toNat
  else UInt64.ofNat (0xFFFFFFFFFFFFFF00 + b.toNat)

/-- Bounds-checked 8-byte little-endian `UInt64` read from `ByteArray`. -/
@[expose] def baReadU64LE? (bs : ByteArray) (off : Nat) : Option UInt64 := do
  let b0 ← baGet? bs off
  let b1 ← baGet? bs (off + 1)
  let b2 ← baGet? bs (off + 2)
  let b3 ← baGet? bs (off + 3)
  let b4 ← baGet? bs (off + 4)
  let b5 ← baGet? bs (off + 5)
  let b6 ← baGet? bs (off + 6)
  let b7 ← baGet? bs (off + 7)
  pure (b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
        (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56))

/-- Decode a register-direct (`mod = 3`) `ModR/M` byte with `R`/`B` extension bits. -/
@[expose] def decodeModRMRegReg (bs : ByteArray) (off : Nat) (extR extB : Nat) :
    Option (Fin 16 × Fin 16) := do
  let m ← baGet? bs off
  let modBits := (m.toNat >>> 6) &&& 3
  if modBits != 3 then none
  else
    let regF := ((m.toNat >>> 3) &&& 7) + extR * 8
    let rmF := (m.toNat &&& 7) + extB * 8
    pure (fin16OfNat regF, fin16OfNat rmF)

/-- Strip optional legacy operand/mandatory prefixes (`0x66`, `0xF3`) up to `fuel` bytes. -/
@[expose] def stripLegacyPrefixes (bs : ByteArray) :
    Nat → Nat → Bool → Bool → (Nat × Bool × Bool)
  | 0, off, p66, pf3 => (off, p66, pf3)
  | fuel + 1, off, p66, pf3 =>
    match baGet? bs off with
    | some 0x66 => stripLegacyPrefixes bs fuel (off + 1) true pf3
    | some 0xF3 => stripLegacyPrefixes bs fuel (off + 1) p66 true
    | _ => (off, p66, pf3)

/-- Uncapped variable-length x86-64 instruction decoder at byte offset `rip`. -/
@[expose] def decodeX86AtRaw (code : ByteArray) (rip : Nat) : Option (X86Instr × Nat) := do
  let (off0, p66, pf3) := stripLegacyPrefixes code 4 rip false false
  let b0 ← baGet? code off0
  let (off1, hasRex, rexW, rexR, rexB) :=
    if 0x40 ≤ b0 && b0 ≤ 0x4F then
      let r := b0.toNat
      (off0 + 1, true, ((r >>> 3) &&& 1) == 1, (r >>> 2) &&& 1, r &&& 1)
    else
      (off0, false, false, 0, 0)
  let op ← baGet? code off1
  -- VEX 2-byte (`0xC5`) and 3-byte (`0xC4`) encodings
  if op == 0xC5 || op == 0xC4 then
    if p66 || pf3 || hasRex then none
    else
      let (vexR, vexB, mmmmm, vexW, vvvv, vexL, pp, opOff) ←
        if op == 0xC5 then do
          let v1 ← baGet? code (off1 + 1)
          let r := 1 - ((v1.toNat >>> 7) &&& 1)
          let vvv := 15 - ((v1.toNat >>> 3) &&& 0xF)
          let l := ((v1.toNat >>> 2) &&& 1) == 1
          let p := v1.toNat &&& 3
          pure (r, 0, 1, false, fin16OfNat vvv, l, p, off1 + 2)
        else do
          let v1 ← baGet? code (off1 + 1)
          let v2 ← baGet? code (off1 + 2)
          let r := 1 - ((v1.toNat >>> 7) &&& 1)
          let b := 1 - ((v1.toNat >>> 5) &&& 1)
          let m := v1.toNat &&& 0x1F
          let w := ((v2.toNat >>> 7) &&& 1) == 1
          let vvv := 15 - ((v2.toNat >>> 3) &&& 0xF)
          let l := ((v2.toNat >>> 2) &&& 1) == 1
          let p := v2.toNat &&& 3
          pure (r, b, m, w, fin16OfNat vvv, l, p, off1 + 3)
      let vop ← baGet? code opOff
      -- `VZEROUPPER` (`C5 F8 77`) / `VZEROALL` (`C5 FC 77`)
      if mmmmm == 1 && pp == 0 && vop == 0x77 then
        pure (if vexL then .vzeroall else .vzeroupper, (opOff + 1) - rip)
      else do
        let (regF, rmF) ← decodeModRMRegReg code (opOff + 1) vexR vexB
        let nextOff := opOff + 2
        -- `VMOVQ xmm, r64` (`C4 ... 6E /r` with `mmmmm=1, pp=1, W=1`)
        if mmmmm == 1 && pp == 1 && vexW && vop == 0x6E then
          pure (.vmovqGprToXmm regF rmF, nextOff - rip)
        -- `VMOVQ r64, xmm` (`C4 ... 7E /r` with `mmmmm=1, pp=1, W=1`)
        else if mmmmm == 1 && pp == 1 && vexW && vop == 0x7E then
          pure (.vmovqXmmToGpr rmF regF, nextOff - rip)
        -- `VPCLMULQDQ xmm1, xmm2, xmm3, imm8` (`C4 E3 ... 44 /r ib`)
        else if mmmmm == 3 && pp == 1 && vop == 0x44 then do
          let imm8 ← baGet? code nextOff
          pure (.vpclmulqdq vexL regF vvvv rmF imm8, (nextOff + 1) - rip)
        -- `VPXOR xmm1, xmm2, xmm3` (`C5/C4 ... EF /r`)
        else if mmmmm == 1 && pp == 1 && vop == 0xEF then
          pure (.vpxor vexL regF vvvv rmF, nextOff - rip)
        -- `VPSRLQ` (`/2`), `VPSRLDQ` (`/3`), `VPSLLQ` (`/6`), `VPSLLDQ` (`/7`) (`C5/C4 ... 73 /r ib`)
        else if mmmmm == 1 && pp == 1 && vop == 0x73 then do
          let imm8 ← baGet? code nextOff
          let digit := regF.val &&& 7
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
    let dst := fin16OfNat ((op.toNat - 0xB8) + rexB * 8)
    pure (.movImm64 dst imm64, (off1 + 9) - rip)
  -- `MOV r64, r64` (`89 /r`: `rm := reg`, `8B /r`: `reg := rm`)
  else if (op == 0x89 || op == 0x8B) && rexW && !p66 && !pf3 then do
    let (regF, rmF) ← decodeModRMRegReg code (off1 + 1) rexR rexB
    if op == 0x89 then pure (.movRR rmF regF, (off1 + 2) - rip)
    else pure (.movRR regF rmF, (off1 + 2) - rip)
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
    let digit := regF.val &&& 7
    let imm := signExt8ToU64 imm8
    if digit == 0 then pure (.addImm8 rmF imm, (off1 + 3) - rip)
    else if digit == 2 then pure (.adcImm8 rmF imm, (off1 + 3) - rip)
    else if digit == 3 then pure (.sbbImm8 rmF imm, (off1 + 3) - rip)
    else none
  -- The single-bit shorthand used by assemblers.
  else if op == 0xD1 && rexW && !p66 && !pf3 then do
    let (regF, rmF) ← decodeModRMRegReg code (off1 + 1) rexR rexB
    let digit := regF.val &&& 7
    if digit == 4 then pure (.shlImm8 rmF 1, (off1 + 2) - rip)
    else if digit == 5 then pure (.shrImm8 rmF 1, (off1 + 2) - rip)
    else none
  -- `SHL/SHR r64, imm8` (`C1 /4 ib`, `C1 /5 ib`)
  else if op == 0xC1 && rexW && !p66 && !pf3 then do
    let (regF, rmF) ← decodeModRMRegReg code (off1 + 1) rexR rexB
    let imm8 ← baGet? code (off1 + 2)
    let digit := regF.val &&& 7
    if digit == 4 then pure (.shlImm8 rmF imm8, (off1 + 3) - rip)
    else if digit == 5 then pure (.shrImm8 rmF imm8, (off1 + 3) - rip)
    else none
  -- `DEC r64` (`FF /1`)
  else if op == 0xFF && rexW && !p66 && !pf3 then do
    let (regF, rmF) ← decodeModRMRegReg code (off1 + 1) rexR rexB
    if (regF.val &&& 7) == 1 then pure (.decR rmF, (off1 + 2) - rip)
    else none
  -- `DIV r64` (`48 F7 /6`: non-DOIT variable-time unsigned division!)
  else if op == 0xF7 && rexW && !p66 && !pf3 then do
    let (regF, rmF) ← decodeModRMRegReg code (off1 + 1) rexR rexB
    if (regF.val &&& 7) == 6 then pure (.divR rmF, (off1 + 2) - rip)
    else none
  -- `JZ rel8` (`74 ib`) / `JNZ rel8` (`75 ib`)
  else if (op == 0x74 || op == 0x75) && !p66 && !pf3 then do
    let rel8 ← baGet? code (off1 + 1)
    if op == 0x74 then pure (.jzRel8 rel8, (off1 + 2) - rip)
    else pure (.jnzRel8 rel8, (off1 + 2) - rip)
  -- Two-byte / three-byte `0F` escape (`CMOVB`, `CMOVAE`, `ADCX`, `ADOX`, `66 0F 3A 44`)
  else if op == 0x0F then do
    let op2 ← baGet? code (off1 + 1)
    -- `CMOVB` (`0F 42 /r`) / `CMOVAE` (`0F 43 /r`)
    if (op2 == 0x42 || op2 == 0x43) && rexW && !p66 && !pf3 then do
      let (regF, rmF) ← decodeModRMRegReg code (off1 + 2) rexR rexB
      if op2 == 0x42 then pure (.cmovb regF rmF, (off1 + 3) - rip)
      else pure (.cmovae regF rmF, (off1 + 3) - rip)
    -- `ADCX` (`66 REX.W 0F 38 F6 /r`) & `ADOX` (`F3 REX.W 0F 38 F6 /r`)
    else if op2 == 0x38 then do
      let op3 ← baGet? code (off1 + 2)
      if op3 == 0xF6 && rexW then do
        let (regF, rmF) ← decodeModRMRegReg code (off1 + 3) rexR rexB
        if p66 && !pf3 then pure (.adcx regF rmF, (off1 + 4) - rip)
        else if pf3 && !p66 then pure (.adox regF rmF, (off1 + 4) - rip)
        else none
      else none
    -- Legacy SSE `PCLMULQDQ` (`66 [REX] 0F 3A 44 /r ib`)
    else if op2 == 0x3A && p66 && !pf3 then do
      let op3 ← baGet? code (off1 + 2)
      if op3 == 0x44 then do
        let (regF, rmF) ← decodeModRMRegReg code (off1 + 3) rexR rexB
        let imm8 ← baGet? code (off1 + 4)
        pure (.pclmulqdq regF rmF imm8, (off1 + 5) - rip)
      else none
    else none
  else none

/-- Architectural variable-length x86-64 decoder enforcing exact byte length `1 ≤ len ≤ 15`. -/
@[expose] def decodeX86At (code : ByteArray) (rip : Nat) : Option (X86Instr × Nat) :=
  match decodeX86AtRaw code rip with
  | none => none
  | some (ins, len) =>
    if decide (1 ≤ len ∧ len ≤ 15) then some (ins, len) else none

/-- Every instruction returned by `decodeX86At` has architectural x86-64 length `1 ≤ len ≤ 15`. -/
theorem decodeX86At_len_bounds (code : ByteArray) (rip : Nat) (ins : X86Instr) (len : Nat)
    (h : decodeX86At code rip = some (ins, len)) :
    1 ≤ len ∧ len ≤ 15 := by
  unfold decodeX86At at h
  cases hRaw : decodeX86AtRaw code rip with
  | none => rw [hRaw] at h; cases h
  | some p =>
    rcases p with ⟨i, l⟩
    rw [hRaw] at h
    split at h
    · rename_i hBnd
      injection h with hPair
      rcases Prod.mk.inj hPair with ⟨_, rfl⟩
      exact of_decide_eq_true hBnd
    · cases h

/-! ## 3. `X86MachineState`, `x86ElfSig`, `x86CodeMachine`, `x86ElfTable`, & `Table.sound` -/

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

/-- Read a 64-bit little-endian word from byte-addressable x86-64 memory. -/
@[expose] def readMem64 (m : UInt64 → UInt8) (addr : UInt64) : UInt64 :=
  (m addr).toUInt64 |||
  ((m (addr + 1)).toUInt64 <<< 8) |||
  ((m (addr + 2)).toUInt64 <<< 16) |||
  ((m (addr + 3)).toUInt64 <<< 24) |||
  ((m (addr + 4)).toUInt64 <<< 32) |||
  ((m (addr + 5)).toUInt64 <<< 40) |||
  ((m (addr + 6)).toUInt64 <<< 48) |||
  ((m (addr + 7)).toUInt64 <<< 56)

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

/-- Concrete `Aurora.Lift.MachineSig` for real byte-decoded x86-64 ELF64 `.text` execution. -/
abbrev x86ElfSig : MachineSig where
  Reg        := X86ElfReg
  Word       := UInt64
  Addr       := Nat
  Mem        := UInt64 → UInt8
  Op1        := X86Op1
  Op2        := X86Op2
  PredOp     := X86PredOp
  LoadOp     := Unit
  StoreOp    := Unit
  regEq      := fun a b => decide (a = b)
  regEq_iff  := fun _ _ => decide_eq_true_iff
  addrEq     := fun a b => decide (a = b)
  addrEq_iff := fun _ _ => decide_eq_true_iff
  zeroWord   := 0
  addrOfWord := UInt64.toNat
  wordOfAddr := UInt64.ofNat
  evalOp1    := fun op w =>
    match op with
    | .vshr cnt    => vshr64 cnt w
    | .vshl cnt    => vshl64 cnt w
    | .gprShr cnt  => w >>> UInt64.ofNat (cnt % 64)
    | .gprShl cnt  => w <<< UInt64.ofNat (cnt % 64)
    | .shrdqHi imm => shrdqHi64 imm w
    | .shldqLo imm => shldqLo64 imm w
    | .dec64       => w - 1
    | .decOverflow => if w == 0x8000000000000000 then 1 else 0
    | .shiftedOut left k => if shiftCarry left k w then 1 else 0
    | .shiftOf left k => if shiftOverflow left k w then 1 else 0
    | .isZero64    => if w == 0 then 1 else 0
  evalOp2    := fun op a b =>
    match op with
    | .clmulLo     => clmulLo64 a b
    | .clmulHi     => clmulHi64 a b
    | .shrdqLo imm => shrdqLo64 imm a b
    | .shldqHi imm => shldqHi64 imm a b
    | .mulLo       => mulLo64 a b
    | .mulHi       => mulHi64 a b
    | .add0        => a + b
    | .add1        => a + b + 1
    | .add0Carry   => addCarryBit a b 0
    | .add1Carry   => addCarryBit a b 1
    | .sub0        => a - b
    | .sub1        => a - b - 1
    | .sub0Borrow  => subBorrowBit a b 0
    | .sub1Borrow  => subBorrowBit a b 1
    | .xor64       => a ^^^ b
    | .and64       => a &&& b
    | .overflow sub c =>
      let ov := if sub then subOverflow a b (if c then a - b - 1 else a - b)
                else addOverflow a b (if c then a + b + 1 else a + b)
      if ov then 1 else 0
    | .divHigh => UInt64.ofNat (a.toNat * 2^64 / b.toNat)
    | .remHigh => UInt64.ofNat (a.toNat * 2^64 % b.toNat)
    | .divU64 => UInt64.ofNat (a.toNat / b.toNat)
    | .remU64 => UInt64.ofNat (a.toNat % b.toNat)
  doitOp1    := fun _ => true
  doitOp2    := fun op =>
    match op with
    | .divU64 | .remU64 | .divHigh | .remHigh => false
    | _ => true
  evalPred   := fun op a b => match op with
    | .isNonZero => a != 0
    | .divFault | .geU => decide (b.toNat ≤ a.toNat)
  doitPred   := fun op => match op with
    | .divFault => false
    | _ => true
  evalLoad   := fun _ mem addr => some (readMem64 mem (UInt64.ofNat addr), [(addr, 8)], 0)
  evalStore  := fun _ mem addr val => some (writeMem64 mem (UInt64.ofNat addr) val, [(addr, 8)], 0)

/-- Project `X86MachineState` into `x86ElfSig.Val`. -/
@[expose] def encodeX86State (s : X86MachineState) : x86ElfSig.Val where
  pc    := s.rip
  regs  := fun r =>
    match r with
    | .gpr i        => s.gpr i
    | .ymmLane i 0  => (s.ymm i).w0
    | .ymmLane i 1  => (s.ymm i).w1
    | .ymmLane i 2  => (s.ymm i).w2
    | .ymmLane i 3  => (s.ymm i).w3
    | .flagCf       => if s.cf then 1 else 0
    | .flagOf       => if s.ofFlag then 1 else 0
    | .flagZf       => if s.zf then 1 else 0
    | .flagHalted   => if s.halted then 1 else 0
  mem   := s.mem
  meter := s.meter

/-- All 64 `ymm0..ymm15` 64-bit lane registers (for `VZEROALL` and `CallingConv.scratchZero`). -/
@[expose] def allYmmLaneRegs : List X86ElfReg :=
  (List.finRange 16).flatMap (fun i => (List.finRange 4).map (fun l => .ymmLane i l))

/-- Zero-write list clearing upper lanes `[255:128]` of `ymm0..ymm15` (`VZEROUPPER`). -/
@[expose] def vzeroupperWrites : List (X86ElfReg × StepTerm x86ElfSig) :=
  (List.finRange 16).flatMap (fun i => [(.ymmLane i 2, .const 0), (.ymmLane i 3, .const 0)])

/-- Zero-write list clearing all 64 lanes of `ymm0..ymm15` (`VZEROALL`). -/
@[expose] def vzeroallWrites : List (X86ElfReg × StepTerm x86ElfSig) :=
  allYmmLaneRegs.map (fun r => (r, .const 0))

/-- Next-PC term `pc + len` (exact 64-bit wrapping RIP arithmetic). -/
@[expose] def nextRipTerm (len : Nat) : StepTerm x86ElfSig :=
  .bin .add0 .pc (.const (UInt64.ofNat len))

/-- RVSDG `StepRegion` semantics for every decoded `(X86Instr, byteLen)` pair. -/
@[expose] def x86InstrSem : (X86Instr × Nat) → StepRegion x86ElfSig Unit
  | (.vmovqGprToXmm d s, len) =>
    .commit
      [(.ymmLane d 0, .reg (.gpr s)), (.ymmLane d 1, .const 0),
       (.ymmLane d 2, .const 0), (.ymmLane d 3, .const 0)]
      [] 1 (.jump (nextRipTerm len))
  | (.vmovqXmmToGpr d s, len) =>
    .commit [(.gpr d, .reg (.ymmLane s 0))] [] 1 (.jump (nextRipTerm len))
  | (.pclmulqdq d src imm, len) =>
    let x : StepTerm x86ElfSig :=
      if (imm &&& 1) == 0 then .reg (.ymmLane d 0) else .reg (.ymmLane d 1)
    let y : StepTerm x86ElfSig :=
      if (imm &&& 16) == 0 then .reg (.ymmLane src 0) else .reg (.ymmLane src 1)
    .commit [(.ymmLane d 0, .bin .clmulLo x y), (.ymmLane d 1, .bin .clmulHi x y),
      (.ymmLane d 2, .reg (.ymmLane d 2)), (.ymmLane d 3, .reg (.ymmLane d 3))]
      [] 1 (.jump (nextRipTerm len))
  | (.vpclmulqdq is256 d s1 s2 imm8, len) =>
    let lo1 : StepTerm x86ElfSig :=
      if (imm8 &&& 0x01) == 0 then .reg (.ymmLane s1 0) else .reg (.ymmLane s1 1)
    let lo2 : StepTerm x86ElfSig :=
      if (imm8 &&& 0x10) == 0 then .reg (.ymmLane s2 0) else .reg (.ymmLane s2 1)
    let hi1 : StepTerm x86ElfSig :=
      if (imm8 &&& 0x01) == 0 then .reg (.ymmLane s1 2) else .reg (.ymmLane s1 3)
    let hi2 : StepTerm x86ElfSig :=
      if (imm8 &&& 0x10) == 0 then .reg (.ymmLane s2 2) else .reg (.ymmLane s2 3)
    .commit
      [(.ymmLane d 0, .bin .clmulLo lo1 lo2),
       (.ymmLane d 1, .bin .clmulHi lo1 lo2),
       (.ymmLane d 2, if is256 then .bin .clmulLo hi1 hi2 else .const 0),
       (.ymmLane d 3, if is256 then .bin .clmulHi hi1 hi2 else .const 0)]
      [] 1 (.jump (nextRipTerm len))
  | (.vpxor is256 d s1 s2, len) =>
    .commit
      [(.ymmLane d 0, .bin .xor64 (.reg (.ymmLane s1 0)) (.reg (.ymmLane s2 0))),
       (.ymmLane d 1, .bin .xor64 (.reg (.ymmLane s1 1)) (.reg (.ymmLane s2 1))),
       (.ymmLane d 2, if is256 then .bin .xor64 (.reg (.ymmLane s1 2)) (.reg (.ymmLane s2 2)) else .const 0),
       (.ymmLane d 3, if is256 then .bin .xor64 (.reg (.ymmLane s1 3)) (.reg (.ymmLane s2 3)) else .const 0)]
      [] 1 (.jump (nextRipTerm len))
  | (.vpsrlq is256 d s imm8, len) =>
    let c := imm8.toNat
    .commit
      [(.ymmLane d 0, .un (.vshr c) (.reg (.ymmLane s 0))),
       (.ymmLane d 1, .un (.vshr c) (.reg (.ymmLane s 1))),
       (.ymmLane d 2, if is256 then .un (.vshr c) (.reg (.ymmLane s 2)) else .const 0),
       (.ymmLane d 3, if is256 then .un (.vshr c) (.reg (.ymmLane s 3)) else .const 0)]
      [] 1 (.jump (nextRipTerm len))
  | (.vpsllq is256 d s imm8, len) =>
    let c := imm8.toNat
    .commit
      [(.ymmLane d 0, .un (.vshl c) (.reg (.ymmLane s 0))),
       (.ymmLane d 1, .un (.vshl c) (.reg (.ymmLane s 1))),
       (.ymmLane d 2, if is256 then .un (.vshl c) (.reg (.ymmLane s 2)) else .const 0),
       (.ymmLane d 3, if is256 then .un (.vshl c) (.reg (.ymmLane s 3)) else .const 0)]
      [] 1 (.jump (nextRipTerm len))
  | (.vpsrldq is256 d s imm8, len) =>
    let c := imm8.toNat
    .commit
      [(.ymmLane d 0, .bin (.shrdqLo c) (.reg (.ymmLane s 0)) (.reg (.ymmLane s 1))),
       (.ymmLane d 1, .un (.shrdqHi c) (.reg (.ymmLane s 1))),
       (.ymmLane d 2, if is256 then .bin (.shrdqLo c) (.reg (.ymmLane s 2)) (.reg (.ymmLane s 3)) else .const 0),
       (.ymmLane d 3, if is256 then .un (.shrdqHi c) (.reg (.ymmLane s 3)) else .const 0)]
      [] 1 (.jump (nextRipTerm len))
  | (.vpslldq is256 d s imm8, len) =>
    let c := imm8.toNat
    .commit
      [(.ymmLane d 0, .un (.shldqLo c) (.reg (.ymmLane s 0))),
       (.ymmLane d 1, .bin (.shldqHi c) (.reg (.ymmLane s 0)) (.reg (.ymmLane s 1))),
       (.ymmLane d 2, if is256 then .un (.shldqLo c) (.reg (.ymmLane s 2)) else .const 0),
       (.ymmLane d 3, if is256 then .bin (.shldqHi c) (.reg (.ymmLane s 2)) (.reg (.ymmLane s 3)) else .const 0)]
      [] 1 (.jump (nextRipTerm len))
  | (.vzeroupper, len) =>
    .commit vzeroupperWrites [] 1 (.jump (nextRipTerm len))
  | (.vzeroall, len) =>
    .commit vzeroallWrites [] 1 (.jump (nextRipTerm len))
  | (.mulx hiDst loDst src, len) =>
    .commit
      [(.gpr hiDst, .bin .mulHi (.reg (.gpr 2)) (.reg (.gpr src))),
       (.gpr loDst, .bin .mulLo (.reg (.gpr 2)) (.reg (.gpr src)))]
      [] 1 (.jump (nextRipTerm len))
  | (.adcx dst src, len) =>
    let res : StepTerm x86ElfSig :=
      .select .isNonZero (.reg .flagCf) (.const 0)
        (.bin .add1 (.reg (.gpr dst)) (.reg (.gpr src)))
        (.bin .add0 (.reg (.gpr dst)) (.reg (.gpr src)))
    let cf' : StepTerm x86ElfSig :=
      .select .isNonZero (.reg .flagCf) (.const 0)
        (.bin .add1Carry (.reg (.gpr dst)) (.reg (.gpr src)))
        (.bin .add0Carry (.reg (.gpr dst)) (.reg (.gpr src)))
    .commit [(.gpr dst, res), (.flagCf, cf')] [] 1 (.jump (nextRipTerm len))
  | (.adox dst src, len) =>
    let res : StepTerm x86ElfSig :=
      .select .isNonZero (.reg .flagOf) (.const 0)
        (.bin .add1 (.reg (.gpr dst)) (.reg (.gpr src)))
        (.bin .add0 (.reg (.gpr dst)) (.reg (.gpr src)))
    let of' : StepTerm x86ElfSig :=
      .select .isNonZero (.reg .flagOf) (.const 0)
        (.bin .add1Carry (.reg (.gpr dst)) (.reg (.gpr src)))
        (.bin .add0Carry (.reg (.gpr dst)) (.reg (.gpr src)))
    .commit [(.gpr dst, res), (.flagOf, of')] [] 1 (.jump (nextRipTerm len))
  | (.movRR d s, len) =>
    .commit [(.gpr d, .reg (.gpr s))] [] 1 (.jump (nextRipTerm len))
  | (.movImm64 d imm, len) =>
    .commit [(.gpr d, .const imm)] [] 1 (.jump (nextRipTerm len))
  | (.xorRR d s, len) =>
    let res : StepTerm x86ElfSig := .bin .xor64 (.reg (.gpr d)) (.reg (.gpr s))
    .commit
      [(.gpr d, res), (.flagCf, .const 0), (.flagOf, .const 0), (.flagZf, .un .isZero64 res)]
      [] 1 (.jump (nextRipTerm len))
  | (.addImm8 d imm, len) =>
    let res : StepTerm x86ElfSig := .bin .add0 (.reg (.gpr d)) (.const imm)
    let cf' : StepTerm x86ElfSig := .bin .add0Carry (.reg (.gpr d)) (.const imm)
    let ov : StepTerm x86ElfSig := (.bin (.overflow false false) (.reg (.gpr d)) (.const imm))
    .commit
      [(.gpr d, res), (.flagCf, cf'), (.flagOf, ov), (.flagZf, .un .isZero64 res)]
      [] 1 (.jump (nextRipTerm len))
  | (.addRR d s, len) =>
    let res : StepTerm x86ElfSig := .bin .add0 (.reg (.gpr d)) (.reg (.gpr s))
    let cf' : StepTerm x86ElfSig := .bin .add0Carry (.reg (.gpr d)) (.reg (.gpr s))
    let ov : StepTerm x86ElfSig := (.bin (.overflow false false) (.reg (.gpr d)) (.reg (.gpr s)))
    .commit
      [(.gpr d, res), (.flagCf, cf'), (.flagOf, ov), (.flagZf, .un .isZero64 res)]
      [] 1 (.jump (nextRipTerm len))
  | (.adcRR d s, len) =>
    let res : StepTerm x86ElfSig :=
      .select .isNonZero (.reg .flagCf) (.const 0)
        (.bin .add1 (.reg (.gpr d)) (.reg (.gpr s)))
        (.bin .add0 (.reg (.gpr d)) (.reg (.gpr s)))
    let cf' : StepTerm x86ElfSig :=
      .select .isNonZero (.reg .flagCf) (.const 0)
        (.bin .add1Carry (.reg (.gpr d)) (.reg (.gpr s)))
        (.bin .add0Carry (.reg (.gpr d)) (.reg (.gpr s)))
    let ov : StepTerm x86ElfSig := (.select .isNonZero (.reg .flagCf) (.const 0)
         (.bin (.overflow false true) (.reg (.gpr d)) (.reg (.gpr s)))
         (.bin (.overflow false false) (.reg (.gpr d)) (.reg (.gpr s))))
    .commit
      [(.gpr d, res), (.flagCf, cf'), (.flagOf, ov), (.flagZf, .un .isZero64 res)]
      [] 1 (.jump (nextRipTerm len))
  | (.adcImm8 d imm, len) =>
    let res : StepTerm x86ElfSig :=
      .select .isNonZero (.reg .flagCf) (.const 0)
        (.bin .add1 (.reg (.gpr d)) (.const imm))
        (.bin .add0 (.reg (.gpr d)) (.const imm))
    let cf' : StepTerm x86ElfSig :=
      .select .isNonZero (.reg .flagCf) (.const 0)
        (.bin .add1Carry (.reg (.gpr d)) (.const imm))
        (.bin .add0Carry (.reg (.gpr d)) (.const imm))
    let ov : StepTerm x86ElfSig := (.select .isNonZero (.reg .flagCf) (.const 0)
         (.bin (.overflow false true) (.reg (.gpr d)) (.const imm))
         (.bin (.overflow false false) (.reg (.gpr d)) (.const imm)))
    .commit
      [(.gpr d, res), (.flagCf, cf'), (.flagOf, ov), (.flagZf, .un .isZero64 res)]
      [] 1 (.jump (nextRipTerm len))
  | (.subRR d s, len) =>
    let res : StepTerm x86ElfSig := .bin .sub0 (.reg (.gpr d)) (.reg (.gpr s))
    let cf' : StepTerm x86ElfSig := .bin .sub0Borrow (.reg (.gpr d)) (.reg (.gpr s))
    let ov : StepTerm x86ElfSig := (.bin (.overflow true false) (.reg (.gpr d)) (.reg (.gpr s)))
    .commit
      [(.gpr d, res), (.flagCf, cf'), (.flagOf, ov), (.flagZf, .un .isZero64 res)]
      [] 1 (.jump (nextRipTerm len))
  | (.sbbRR d s, len) =>
    let res : StepTerm x86ElfSig :=
      .select .isNonZero (.reg .flagCf) (.const 0)
        (.bin .sub1 (.reg (.gpr d)) (.reg (.gpr s)))
        (.bin .sub0 (.reg (.gpr d)) (.reg (.gpr s)))
    let cf' : StepTerm x86ElfSig :=
      .select .isNonZero (.reg .flagCf) (.const 0)
        (.bin .sub1Borrow (.reg (.gpr d)) (.reg (.gpr s)))
        (.bin .sub0Borrow (.reg (.gpr d)) (.reg (.gpr s)))
    let ov : StepTerm x86ElfSig := (.select .isNonZero (.reg .flagCf) (.const 0)
         (.bin (.overflow true true) (.reg (.gpr d)) (.reg (.gpr s)))
         (.bin (.overflow true false) (.reg (.gpr d)) (.reg (.gpr s))))
    .commit
      [(.gpr d, res), (.flagCf, cf'), (.flagOf, ov), (.flagZf, .un .isZero64 res)]
      [] 1 (.jump (nextRipTerm len))
  | (.sbbImm8 d imm, len) =>
    let res : StepTerm x86ElfSig :=
      .select .isNonZero (.reg .flagCf) (.const 0)
        (.bin .sub1 (.reg (.gpr d)) (.const imm))
        (.bin .sub0 (.reg (.gpr d)) (.const imm))
    let cf' : StepTerm x86ElfSig :=
      .select .isNonZero (.reg .flagCf) (.const 0)
        (.bin .sub1Borrow (.reg (.gpr d)) (.const imm))
        (.bin .sub0Borrow (.reg (.gpr d)) (.const imm))
    let ov : StepTerm x86ElfSig := (.select .isNonZero (.reg .flagCf) (.const 0)
         (.bin (.overflow true true) (.reg (.gpr d)) (.const imm))
         (.bin (.overflow true false) (.reg (.gpr d)) (.const imm)))
    .commit
      [(.gpr d, res), (.flagCf, cf'), (.flagOf, ov), (.flagZf, .un .isZero64 res)]
      [] 1 (.jump (nextRipTerm len))
  | (.andRR d s, len) =>
    let res : StepTerm x86ElfSig := .bin .and64 (.reg (.gpr d)) (.reg (.gpr s))
    .commit
      [(.gpr d, res), (.flagCf, .const 0), (.flagOf, .const 0), (.flagZf, .un .isZero64 res)]
      [] 1 (.jump (nextRipTerm len))
  | (.shrImm8 d imm8, len) =>
    let k := imm8.toNat % 64
    let a : StepTerm x86ElfSig := .reg (.gpr d)
    let res : StepTerm x86ElfSig := .un (.gprShr imm8.toNat) a
    let writes : List (X86ElfReg × StepTerm x86ElfSig) :=
      if k = 0 then [] else
        [(.gpr d, res), (.flagCf, .un (.shiftedOut false k) a),
         (.flagOf, .un (.shiftOf false k) a), (.flagZf, .un .isZero64 res)]
    .commit writes [] 1 (.jump (nextRipTerm len))
  | (.shlImm8 d imm8, len) =>
    let k := imm8.toNat % 64
    let a : StepTerm x86ElfSig := .reg (.gpr d)
    let res : StepTerm x86ElfSig := .un (.gprShl imm8.toNat) a
    let writes : List (X86ElfReg × StepTerm x86ElfSig) :=
      if k = 0 then [] else
        [(.gpr d, res), (.flagCf, .un (.shiftedOut true k) a),
         (.flagOf, .un (.shiftOf true k) a), (.flagZf, .un .isZero64 res)]
    .commit writes [] 1 (.jump (nextRipTerm len))
  | (.testRR r1 r2, len) =>
    let res : StepTerm x86ElfSig := .bin .and64 (.reg (.gpr r1)) (.reg (.gpr r2))
    .commit
      [(.flagCf, .const 0), (.flagOf, .const 0), (.flagZf, .un .isZero64 res)]
      [] 1 (.jump (nextRipTerm len))
  | (.cmovb d s, len) =>
    let chosen : StepTerm x86ElfSig :=
      .select .isNonZero (.reg .flagCf) (.const 0) (.reg (.gpr s)) (.reg (.gpr d))
    .commit [(.gpr d, chosen)] [] 1 (.jump (nextRipTerm len))
  | (.cmovae d s, len) =>
    let chosen : StepTerm x86ElfSig :=
      .select .isNonZero (.reg .flagCf) (.const 0) (.reg (.gpr d)) (.reg (.gpr s))
    .commit [(.gpr d, chosen)] [] 1 (.jump (nextRipTerm len))
  | (.decR d, len) =>
    let res : StepTerm x86ElfSig := .un .dec64 (.reg (.gpr d))
    .commit [(.gpr d, res), (.flagOf, .un .decOverflow (.reg (.gpr d))),
      (.flagZf, .un .isZero64 res)] [] 1 (.jump (nextRipTerm len))
  | (.jnzRel8 rel8, len) =>
    let fall : StepTerm x86ElfSig := nextRipTerm len
    let tgt : StepTerm x86ElfSig := .bin .add0 fall (.const (signExt8ToU64 rel8))
    .commit [] [] 1 (.jump (.select .isNonZero (.reg .flagZf) (.const 0) fall tgt))
  | (.jzRel8 rel8, len) =>
    let fall : StepTerm x86ElfSig := nextRipTerm len
    let tgt : StepTerm x86ElfSig := .bin .add0 fall (.const (signExt8ToU64 rel8))
    .commit [] [] 1 (.jump (.select .isNonZero (.reg .flagZf) (.const 0) tgt fall))
  | (.ret, _) =>
    .letLoad .neg () (.reg (.gpr 4))
      (.commit
        [(.gpr 4, .bin .add0 (.reg (.gpr 4)) (.const 8)), (.flagHalted, .const 1)]
        [] 1 (.jump (.bvar 0)))
  | (.divR src, len) =>
    let hi : StepTerm x86ElfSig := .reg (.gpr 2)
    let lo : StepTerm x86ElfSig := .reg (.gpr 0)
    let d : StepTerm x86ElfSig := .reg (.gpr src)
    let q : StepTerm x86ElfSig := .bin .add0 (.bin .divHigh hi d) (.bin .divU64 lo d)
    let rh : StepTerm x86ElfSig := .bin .remHigh hi d
    let rl : StepTerm x86ElfSig := .bin .remU64 lo d
    let gap : StepTerm x86ElfSig := .bin .sub0 d rh
    .gammaMux (.cmp .divFault hi d) (.commit [] [] 1 (.fault faultDivideError))
      (.commit [(.gpr 0, .select .geU rl gap (.bin .add0 q (.const 1)) q),
                (.gpr 2, .select .geU rl gap (.bin .sub0 rl gap) (.bin .add0 rh rl))]
        [] 1 (.jump (nextRipTerm len)))

/-- Architectural 1-step operational semantics of `X86MachineState` for one decoded `(ins, len)`. -/
@[expose] def stepX86State (s : X86MachineState) (ins : X86Instr) (len : Nat) :
    IsaStepOutcome X86MachineState Unit :=
  if decide (1 ≤ s.meter) then
    let nextRip : Nat := (UInt64.ofNat s.rip + UInt64.ofNat len).toNat
    let meter' : Nat := s.meter - 1
    match ins with
    | .vmovqGprToXmm d src =>
      .next { s with rip := nextRip, meter := meter',
                     ymm := setFin16 s.ymm d ⟨s.gpr src, 0, 0, 0⟩ }
    | .vmovqXmmToGpr d src =>
      .next { s with rip := nextRip, meter := meter',
                     gpr := setFin16 s.gpr d (s.ymm src).w0 }
    | .pclmulqdq d src imm =>
      let old := s.ymm d
      let x := if (imm &&& 1) == 0 then old.w0 else old.w1
      let y := if (imm &&& 16) == 0 then (s.ymm src).w0 else (s.ymm src).w1
      let out := { old with w0 := clmulLo64 x y, w1 := clmulHi64 x y }
      .next { s with rip := nextRip, meter := meter', ymm := setFin16 s.ymm d out }
    | .vpclmulqdq is256 d s1 s2 imm8 =>
      let v1 := s.ymm s1
      let v2 := s.ymm s2
      let lo1 := if (imm8 &&& 0x01) == 0 then v1.w0 else v1.w1
      let lo2 := if (imm8 &&& 0x10) == 0 then v2.w0 else v2.w1
      let hi1 := if (imm8 &&& 0x01) == 0 then v1.w2 else v1.w3
      let hi2 := if (imm8 &&& 0x10) == 0 then v2.w2 else v2.w3
      let res : Ymm256 :=
        ⟨clmulLo64 lo1 lo2, clmulHi64 lo1 lo2,
         if is256 then clmulLo64 hi1 hi2 else 0,
         if is256 then clmulHi64 hi1 hi2 else 0⟩
      .next { s with rip := nextRip, meter := meter', ymm := setFin16 s.ymm d res }
    | .vpxor is256 d s1 s2 =>
      let v1 := s.ymm s1
      let v2 := s.ymm s2
      let res : Ymm256 :=
        ⟨v1.w0 ^^^ v2.w0, v1.w1 ^^^ v2.w1,
         if is256 then v1.w2 ^^^ v2.w2 else 0,
         if is256 then v1.w3 ^^^ v2.w3 else 0⟩
      .next { s with rip := nextRip, meter := meter', ymm := setFin16 s.ymm d res }
    | .vpsrlq is256 d src imm8 =>
      let v := s.ymm src
      let c := imm8.toNat
      let res : Ymm256 :=
        ⟨vshr64 c v.w0, vshr64 c v.w1,
         if is256 then vshr64 c v.w2 else 0,
         if is256 then vshr64 c v.w3 else 0⟩
      .next { s with rip := nextRip, meter := meter', ymm := setFin16 s.ymm d res }
    | .vpsllq is256 d src imm8 =>
      let v := s.ymm src
      let c := imm8.toNat
      let res : Ymm256 :=
        ⟨vshl64 c v.w0, vshl64 c v.w1,
         if is256 then vshl64 c v.w2 else 0,
         if is256 then vshl64 c v.w3 else 0⟩
      .next { s with rip := nextRip, meter := meter', ymm := setFin16 s.ymm d res }
    | .vpsrldq is256 d src imm8 =>
      let v := s.ymm src
      let c := imm8.toNat
      let res : Ymm256 :=
        ⟨shrdqLo64 c v.w0 v.w1, shrdqHi64 c v.w1,
         if is256 then shrdqLo64 c v.w2 v.w3 else 0,
         if is256 then shrdqHi64 c v.w3 else 0⟩
      .next { s with rip := nextRip, meter := meter', ymm := setFin16 s.ymm d res }
    | .vpslldq is256 d src imm8 =>
      let v := s.ymm src
      let c := imm8.toNat
      let res : Ymm256 :=
        ⟨shldqLo64 c v.w0, shldqHi64 c v.w0 v.w1,
         if is256 then shldqLo64 c v.w2 else 0,
         if is256 then shldqHi64 c v.w2 v.w3 else 0⟩
      .next { s with rip := nextRip, meter := meter', ymm := setFin16 s.ymm d res }
    | .vzeroupper =>
      .next { s with rip := nextRip, meter := meter',
                     ymm := fun i => ⟨(s.ymm i).w0, (s.ymm i).w1, 0, 0⟩ }
    | .vzeroall =>
      .next { s with rip := nextRip, meter := meter',
                     ymm := fun _ => Ymm256.zero }
    | .mulx hiDst loDst src =>
      let lo := mulLo64 (s.gpr 2) (s.gpr src)
      let hi := mulHi64 (s.gpr 2) (s.gpr src)
      let gpr' := setFin16 (setFin16 s.gpr loDst lo) hiDst hi
      .next { s with rip := nextRip, meter := meter', gpr := gpr' }
    | .adcx dst src =>
      let a := s.gpr dst
      let b := s.gpr src
      let res := if s.cf then a + b + 1 else a + b
      let cf' := if s.cf then decide (a.toNat + b.toNat + 1 ≥ 0x10000000000000000)
                 else decide (a.toNat + b.toNat ≥ 0x10000000000000000)
      .next { s with rip := nextRip, meter := meter', gpr := setFin16 s.gpr dst res, cf := cf' }
    | .adox dst src =>
      let a := s.gpr dst
      let b := s.gpr src
      let res := if s.ofFlag then a + b + 1 else a + b
      let of' := if s.ofFlag then decide (a.toNat + b.toNat + 1 ≥ 0x10000000000000000)
                 else decide (a.toNat + b.toNat ≥ 0x10000000000000000)
      .next { s with rip := nextRip, meter := meter', gpr := setFin16 s.gpr dst res, ofFlag := of' }
    | .movRR d src =>
      .next { s with rip := nextRip, meter := meter', gpr := setFin16 s.gpr d (s.gpr src) }
    | .movImm64 d imm =>
      .next { s with rip := nextRip, meter := meter', gpr := setFin16 s.gpr d imm }
    | .xorRR d src =>
      let res := s.gpr d ^^^ s.gpr src
      .next { s with rip := nextRip, meter := meter', gpr := setFin16 s.gpr d res,
                     cf := false, ofFlag := false, zf := res == 0 }
    | .addImm8 d imm =>
      let a := s.gpr d
      let b := imm
      let res := a + b
      let cf' := decide (a.toNat + b.toNat ≥ 0x10000000000000000)
      .next { s with rip := nextRip, meter := meter', gpr := setFin16 s.gpr d res,
                     cf := cf', ofFlag := addOverflow a b res, zf := res == 0 }
    | .addRR d src =>
      let a := s.gpr d
      let b := s.gpr src
      let res := a + b
      let cf' := decide (a.toNat + b.toNat ≥ 0x10000000000000000)
      .next { s with rip := nextRip, meter := meter', gpr := setFin16 s.gpr d res,
                     cf := cf', ofFlag := addOverflow a b res, zf := res == 0 }
    | .adcRR d src =>
      let a := s.gpr d
      let b := s.gpr src
      let res := if s.cf then a + b + 1 else a + b
      let cf' := if s.cf then decide (a.toNat + b.toNat + 1 ≥ 0x10000000000000000)
                 else decide (a.toNat + b.toNat ≥ 0x10000000000000000)
      .next { s with rip := nextRip, meter := meter', gpr := setFin16 s.gpr d res,
                     cf := cf', ofFlag := addOverflow a b res, zf := res == 0 }
    | .adcImm8 d imm =>
      let a := s.gpr d
      let res := if s.cf then a + imm + 1 else a + imm
      let cf' := if s.cf then decide (a.toNat + imm.toNat + 1 ≥ 0x10000000000000000)
                 else decide (a.toNat + imm.toNat ≥ 0x10000000000000000)
      .next { s with rip := nextRip, meter := meter', gpr := setFin16 s.gpr d res,
                     cf := cf', ofFlag := addOverflow a imm res, zf := res == 0 }
    | .subRR d src =>
      let a := s.gpr d
      let b := s.gpr src
      let res := a - b
      let cf' := decide (a.toNat < b.toNat)
      .next { s with rip := nextRip, meter := meter', gpr := setFin16 s.gpr d res,
                     cf := cf', ofFlag := subOverflow a b res, zf := res == 0 }
    | .sbbRR d src =>
      let a := s.gpr d
      let b := s.gpr src
      let res := if s.cf then a - b - 1 else a - b
      let cf' := if s.cf then decide (a.toNat < b.toNat + 1)
                 else decide (a.toNat < b.toNat)
      .next { s with rip := nextRip, meter := meter', gpr := setFin16 s.gpr d res,
                     cf := cf', ofFlag := subOverflow a b res, zf := res == 0 }
    | .sbbImm8 d imm =>
      let a := s.gpr d
      let res := if s.cf then a - imm - 1 else a - imm
      let cf' := if s.cf then decide (a.toNat < imm.toNat + 1)
                 else decide (a.toNat < imm.toNat)
      .next { s with rip := nextRip, meter := meter', gpr := setFin16 s.gpr d res,
                     cf := cf', ofFlag := subOverflow a imm res, zf := res == 0 }
    | .andRR d src =>
      let res := s.gpr d &&& s.gpr src
      .next { s with rip := nextRip, meter := meter', gpr := setFin16 s.gpr d res,
                     cf := false, ofFlag := false, zf := res == 0 }
    | .shrImm8 d imm8 =>
      let k := imm8.toNat % 64
      let a := s.gpr d
      let res := a >>> UInt64.ofNat k
      if k = 0 then .next { s with rip := nextRip, meter := meter' }
      else .next { s with rip := nextRip, meter := meter', gpr := setFin16 s.gpr d res,
                          cf := shiftCarry false k a, ofFlag := shiftOverflow false k a, zf := res == 0 }
    | .shlImm8 d imm8 =>
      let k := imm8.toNat % 64
      let a := s.gpr d
      let res := a <<< UInt64.ofNat k
      if k = 0 then .next { s with rip := nextRip, meter := meter' }
      else .next { s with rip := nextRip, meter := meter', gpr := setFin16 s.gpr d res,
                          cf := shiftCarry true k a, ofFlag := shiftOverflow true k a, zf := res == 0 }
    | .testRR r1 r2 =>
      let res := s.gpr r1 &&& s.gpr r2
      .next { s with rip := nextRip, meter := meter',
                     cf := false, ofFlag := false, zf := res == 0 }
    | .cmovb d src =>
      let chosen := if s.cf then s.gpr src else s.gpr d
      .next { s with rip := nextRip, meter := meter', gpr := setFin16 s.gpr d chosen }
    | .cmovae d src =>
      let chosen := if s.cf then s.gpr d else s.gpr src
      .next { s with rip := nextRip, meter := meter', gpr := setFin16 s.gpr d chosen }
    | .decR d =>
      let res := s.gpr d - 1
      .next { s with rip := nextRip, meter := meter', gpr := setFin16 s.gpr d res,
                     ofFlag := s.gpr d == 0x8000000000000000, zf := res == 0 }
    | .jnzRel8 rel8 =>
      let fallW := UInt64.ofNat s.rip + UInt64.ofNat len
      let tgtW := fallW + signExt8ToU64 rel8
      let rip' := if s.zf then fallW.toNat else tgtW.toNat
      .next { s with rip := rip', meter := meter' }
    | .jzRel8 rel8 =>
      let fallW := UInt64.ofNat s.rip + UInt64.ofNat len
      let tgtW := fallW + signExt8ToU64 rel8
      let rip' := if s.zf then tgtW.toNat else fallW.toNat
      .next { s with rip := rip', meter := meter' }
    | .ret =>
      let sp := s.gpr 4
      let retAddr := readMem64 s.mem (UInt64.ofNat sp.toNat)
      .next { s with rip := retAddr.toNat, meter := meter',
                     gpr := setFin16 s.gpr 4 (sp + 8), halted := true }
    | .divR src =>
      let hi := s.gpr 2
      let d := s.gpr src
      if d.toNat ≤ hi.toNat then .fault faultDivideError else
        let qr := divParts hi (s.gpr 0) d
        let gpr' := setFin16 (setFin16 s.gpr 2 qr.2) 0 qr.1
        .next { s with rip := nextRip, meter := meter', gpr := gpr' }
  else
    .fault faultOutOfMeter

/-- Reference `Aurora.Lift.Machine` backed by raw `.text` machine-code bytes `text : ByteArray`. -/
abbrev x86CodeMachine (text : ByteArray) : Machine where
  State  := X86MachineState
  Op     := X86Instr × Nat
  EnvReq := Unit
  fetch  := fun s => decodeX86At text s.rip
  step   := fun s =>
    match decodeX86At text s.rip with
    | none => .fault 99
    | some (ins, len) => stepX86State s ins len

private theorem lane_cases (l : Fin 4) : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega

private theorem reg_cases (i : Fin 16) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega

private theorem updateRegs_vzeroupper_eq (base : X86ElfReg → UInt64) (s : X86MachineState)
    (hBase : base = (encodeX86State s).regs) (r : X86ElfReg) :
    updateRegs x86ElfSig base
      (vzeroupperWrites.map (fun p => (p.1, evalTerm (encodeX86State s) [] p.2))) r =
    (encodeX86State { s with ymm := fun i => ⟨(s.ymm i).w0, (s.ymm i).w1, 0, 0⟩ }).regs r := by
  subst hBase
  cases r with
  | gpr i =>
    apply updateRegs_preserves_unwritten
    intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    rcases List.mem_flatMap.mp hq with ⟨j, _, hj⟩
    rcases List.mem_cons.mp hj with rfl | hj2
    · intro h; cases h
    · rcases List.mem_cons.mp hj2 with rfl | hNil
      · intro h; cases h
      · cases hNil
  | flagCf | flagOf | flagZf | flagHalted =>
    apply updateRegs_preserves_unwritten
    intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    rcases List.mem_flatMap.mp hq with ⟨j, _, hj⟩
    rcases List.mem_cons.mp hj with rfl | hj2
    · intro h; cases h
    · rcases List.mem_cons.mp hj2 with rfl | hNil
      · intro h; cases h
      · cases hNil
  | ymmLane i l =>
    rcases lane_cases l with rfl | rfl | rfl | rfl
    · apply updateRegs_preserves_unwritten
      intro p hp
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      rcases List.mem_flatMap.mp hq with ⟨j, _, hj⟩
      rcases List.mem_cons.mp hj with rfl | hj2
      · intro h; cases h
      · rcases List.mem_cons.mp hj2 with rfl | hNil
        · intro h; cases h
        · cases hNil
    · apply updateRegs_preserves_unwritten
      intro p hp
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      rcases List.mem_flatMap.mp hq with ⟨j, _, hj⟩
      rcases List.mem_cons.mp hj with rfl | hj2
      · intro h; cases h
      · rcases List.mem_cons.mp hj2 with rfl | hNil
        · intro h; cases h
        · cases hNil
    · rcases reg_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rcases reg_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem updateRegs_vzeroall_eq (base : X86ElfReg → UInt64) (s : X86MachineState)
    (hBase : base = (encodeX86State s).regs) (r : X86ElfReg) :
    updateRegs x86ElfSig base
      (vzeroallWrites.map (fun p => (p.1, evalTerm (encodeX86State s) [] p.2))) r =
    (encodeX86State { s with ymm := fun _ => Ymm256.zero }).regs r := by
  subst hBase
  cases r with
  | gpr i =>
    apply updateRegs_preserves_unwritten
    intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    rcases List.mem_map.mp hq with ⟨r0, hr0, rfl⟩
    rcases List.mem_flatMap.mp hr0 with ⟨j, _, hj⟩
    rcases List.mem_map.mp hj with ⟨l, _, rfl⟩
    intro h; cases h
  | flagCf | flagOf | flagZf | flagHalted =>
    apply updateRegs_preserves_unwritten
    intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    rcases List.mem_map.mp hq with ⟨r0, hr0, rfl⟩
    rcases List.mem_flatMap.mp hr0 with ⟨j, _, hj⟩
    rcases List.mem_map.mp hj with ⟨l, _, rfl⟩
    intro h; cases h
  | ymmLane i l =>
    rcases reg_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases lane_cases l with rfl | rfl | rfl | rfl <;> rfl

private theorem bool_to_u64_bne_zero (b : Bool) :
    ((if b then (1 : UInt64) else 0) != 0) = b := by
  cases b <;> rfl

private theorem decide_u64_bool_flag (p : Prop) [Decidable p] :
    (if decide p then (1 : UInt64) else 0) = (if p then 1 else 0) := by
  by_cases hp : p <;> simp [hp]

private theorem encode_setGpr_eq (s : X86MachineState) (d : Fin 16) (v : UInt64) :
    (encodeX86State { s with gpr := setFin16 s.gpr d v }).regs =
      updateRegs x86ElfSig (encodeX86State s).regs [(.gpr d, v)] := by
  funext r
  cases r with
  | gpr i =>
    simp only [encodeX86State, setFin16, updateRegs, x86ElfSig, X86ElfReg.gpr.injEq,
      decide_eq_true_eq]
    by_cases h : i = d
    · subst h; simp
    · simp [h]
  | ymmLane i l => rcases lane_cases l with rfl | rfl | rfl | rfl <;> rfl
  | flagCf | flagOf | flagZf | flagHalted => rfl

private theorem encode_setYmm_eq (s : X86MachineState) (d : Fin 16) (y : Ymm256) :
    (encodeX86State { s with ymm := setFin16 s.ymm d y }).regs =
      updateRegs x86ElfSig (encodeX86State s).regs
        [(.ymmLane d 0, y.w0), (.ymmLane d 1, y.w1),
         (.ymmLane d 2, y.w2), (.ymmLane d 3, y.w3)] := by
  funext r
  cases r with
  | gpr i => rfl
  | flagCf | flagOf | flagZf | flagHalted => rfl
  | ymmLane i l =>
    rcases lane_cases l with rfl | rfl | rfl | rfl <;>
    · simp only [encodeX86State, setFin16, updateRegs, x86ElfSig, X86ElfReg.ymmLane.injEq,
        decide_eq_true_eq]
      by_cases h : i = d
      · subst h; simp
      · simp [h]

private theorem encode_stepX86_sound (s : X86MachineState) (ins : X86Instr) (len : Nat) :
    (stepX86State s ins len).mapState encodeX86State =
      (evalStepRegion (x86InstrSem (ins, len)) (encodeX86State s)).1 := by
  unfold stepX86State
  cases hM : decide (1 ≤ s.meter) with
  | false =>
    cases ins <;>
      simp only [hM, Bool.false_eq_true, ↓reduceIte, IsaStepOutcome.mapState,
        x86InstrSem, evalStepRegion, evalStepRegionAux, evalCommitStores,
        Nat.zero_add, Nat.add_zero, x86ElfSig, evalPred, evalTerm, encodeX86State]
    all_goals split <;> rfl
  | true =>
    cases ins with
    | vmovqGprToXmm d src =>
      simp only [hM, ↓reduceIte, IsaStepOutcome.mapState, x86InstrSem, evalStepRegion,
        evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero, List.map,
        evalTerm, nextRipTerm, x86ElfSig]
      congr 1; apply congrArg (fun regs => ({ pc := _, regs := regs, mem := s.mem, meter := s.meter - 1 } : x86ElfSig.Val))
      exact encode_setYmm_eq s d ⟨s.gpr src, 0, 0, 0⟩
    | vmovqXmmToGpr d src =>
      simp only [hM, ↓reduceIte, IsaStepOutcome.mapState, x86InstrSem, evalStepRegion,
        evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero, List.map,
        evalTerm, nextRipTerm, x86ElfSig]
      congr 1; apply congrArg (fun regs => ({ pc := _, regs := regs, mem := s.mem, meter := s.meter - 1 } : x86ElfSig.Val))
      exact encode_setGpr_eq s d (s.ymm src).w0
    | pclmulqdq d src imm =>
      simp only [hM, ↓reduceIte, IsaStepOutcome.mapState, x86InstrSem, evalStepRegion,
        evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero, List.map,
        evalTerm, nextRipTerm, x86ElfSig]
      congr 1
      apply congrArg (fun regs => ({ pc := _, regs := regs, mem := s.mem, meter := s.meter - 1 } : x86ElfSig.Val))
      cases hI1 : ((imm &&& 1) == 0) <;> cases hI2 : ((imm &&& 16) == 0) <;>
        exact encode_setYmm_eq s d _
    | vpclmulqdq is256 d s1 s2 imm8 =>
      simp only [hM, ↓reduceIte, IsaStepOutcome.mapState, x86InstrSem, evalStepRegion,
        evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero, List.map,
        evalTerm, nextRipTerm, x86ElfSig]
      congr 1; apply congrArg (fun regs => ({ pc := _, regs := regs, mem := s.mem, meter := s.meter - 1 } : x86ElfSig.Val))
      cases hI1 : ((imm8 &&& 0x01) == 0) <;> cases hI2 : ((imm8 &&& 0x10) == 0) <;> cases is256 <;>
        exact encode_setYmm_eq s d _
    | vpxor is256 d s1 s2 =>
      simp only [hM, ↓reduceIte, IsaStepOutcome.mapState, x86InstrSem, evalStepRegion,
        evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero, List.map,
        evalTerm, nextRipTerm, x86ElfSig]
      congr 1; apply congrArg (fun regs => ({ pc := _, regs := regs, mem := s.mem, meter := s.meter - 1 } : x86ElfSig.Val))
      cases is256 <;> exact encode_setYmm_eq s d _
    | vpsrlq is256 d src imm8 =>
      simp only [hM, ↓reduceIte, IsaStepOutcome.mapState, x86InstrSem, evalStepRegion,
        evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero, List.map,
        evalTerm, nextRipTerm, x86ElfSig]
      congr 1; apply congrArg (fun regs => ({ pc := _, regs := regs, mem := s.mem, meter := s.meter - 1 } : x86ElfSig.Val))
      cases is256 <;> exact encode_setYmm_eq s d _
    | vpsllq is256 d src imm8 =>
      simp only [hM, ↓reduceIte, IsaStepOutcome.mapState, x86InstrSem, evalStepRegion,
        evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero, List.map,
        evalTerm, nextRipTerm, x86ElfSig]
      congr 1; apply congrArg (fun regs => ({ pc := _, regs := regs, mem := s.mem, meter := s.meter - 1 } : x86ElfSig.Val))
      cases is256 <;> exact encode_setYmm_eq s d _
    | vpsrldq is256 d src imm8 =>
      simp only [hM, ↓reduceIte, IsaStepOutcome.mapState, x86InstrSem, evalStepRegion,
        evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero, List.map,
        evalTerm, nextRipTerm, x86ElfSig]
      congr 1; apply congrArg (fun regs => ({ pc := _, regs := regs, mem := s.mem, meter := s.meter - 1 } : x86ElfSig.Val))
      cases is256 <;> exact encode_setYmm_eq s d _
    | vpslldq is256 d src imm8 =>
      simp only [hM, ↓reduceIte, IsaStepOutcome.mapState, x86InstrSem, evalStepRegion,
        evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero, List.map,
        evalTerm, nextRipTerm, x86ElfSig]
      congr 1; apply congrArg (fun regs => ({ pc := _, regs := regs, mem := s.mem, meter := s.meter - 1 } : x86ElfSig.Val))
      cases is256 <;> exact encode_setYmm_eq s d _
    | vzeroupper =>
      simp only [hM, ↓reduceIte, IsaStepOutcome.mapState, x86InstrSem, evalStepRegion,
        evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero, evalTerm, nextRipTerm, x86ElfSig]
      congr 1
      apply congrArg (fun regs => ({ pc := _, regs := regs, mem := s.mem, meter := s.meter - 1 } : x86ElfSig.Val))
      funext r
      exact (updateRegs_vzeroupper_eq (encodeX86State s).regs s rfl r).symm
    | vzeroall =>
      simp only [hM, ↓reduceIte, IsaStepOutcome.mapState, x86InstrSem, evalStepRegion,
        evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero, evalTerm, nextRipTerm, x86ElfSig]
      congr 1
      apply congrArg (fun regs => ({ pc := _, regs := regs, mem := s.mem, meter := s.meter - 1 } : x86ElfSig.Val))
      funext r
      exact (updateRegs_vzeroall_eq (encodeX86State s).regs s rfl r).symm
    | mulx hiDst loDst src =>
      simp only [hM, ↓reduceIte, IsaStepOutcome.mapState, x86InstrSem, evalStepRegion,
        evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero, List.map,
        evalTerm, nextRipTerm, x86ElfSig]
      congr 1
      apply congrArg (fun regs => ({ pc := _, regs := regs, mem := s.mem, meter := s.meter - 1 } : x86ElfSig.Val))
      funext r
      cases r with
      | gpr i =>
        simp only [encodeX86State, setFin16, updateRegs, x86ElfSig, X86ElfReg.gpr.injEq,
          decide_eq_true_eq]
        by_cases h1 : i = hiDst
        · subst h1; simp
        · by_cases h2 : i = loDst
          · subst h2; simp [h1]
          · simp [h1, h2]
      | ymmLane i l => rcases lane_cases l with rfl | rfl | rfl | rfl <;> rfl
      | flagCf | flagOf | flagZf | flagHalted => rfl
    | adcx dst src =>
      simp only [hM, ↓reduceIte, IsaStepOutcome.mapState, x86InstrSem, evalStepRegion,
        evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero, List.map,
        evalTerm, nextRipTerm, x86ElfSig, encodeX86State, bool_to_u64_bne_zero, addCarryBit]
      congr 1
      apply congrArg (fun regs => ({ pc := _, regs := regs, mem := s.mem, meter := s.meter - 1 } : x86ElfSig.Val))
      funext r
      cases r with
      | gpr i =>
        simp only [setFin16, updateRegs, x86ElfSig, X86ElfReg.gpr.injEq, decide_eq_true_eq]
        cases s.cf <;> (by_cases h : i = dst <;> simp [h])
      | ymmLane i l => rcases lane_cases l with rfl | rfl | rfl | rfl <;> rfl
      | flagCf =>
        simp only [updateRegs, x86ElfSig, decide_eq_true_eq, reduceCtorEq, ↓reduceIte]
        cases s.cf <;> simp [Nat.add_zero]
      | flagOf | flagZf | flagHalted => rfl
    | adox dst src =>
      simp only [hM, ↓reduceIte, IsaStepOutcome.mapState, x86InstrSem, evalStepRegion,
        evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero, List.map,
        evalTerm, nextRipTerm, x86ElfSig, encodeX86State, bool_to_u64_bne_zero, addCarryBit]
      congr 1
      apply congrArg (fun regs => ({ pc := _, regs := regs, mem := s.mem, meter := s.meter - 1 } : x86ElfSig.Val))
      funext r
      cases r with
      | gpr i =>
        simp only [setFin16, updateRegs, x86ElfSig, X86ElfReg.gpr.injEq, decide_eq_true_eq]
        cases s.ofFlag <;> (by_cases h : i = dst <;> simp [h])
      | ymmLane i l => rcases lane_cases l with rfl | rfl | rfl | rfl <;> rfl
      | flagOf =>
        simp only [updateRegs, x86ElfSig, decide_eq_true_eq, reduceCtorEq, ↓reduceIte]
        cases s.ofFlag <;> simp [Nat.add_zero]
      | flagCf | flagZf | flagHalted => rfl
    | movRR d src =>
      simp only [hM, ↓reduceIte, IsaStepOutcome.mapState, x86InstrSem, evalStepRegion,
        evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero, List.map,
        evalTerm, nextRipTerm, x86ElfSig]
      congr 1; apply congrArg (fun regs => ({ pc := _, regs := regs, mem := s.mem, meter := s.meter - 1 } : x86ElfSig.Val))
      exact encode_setGpr_eq s d (s.gpr src)
    | movImm64 d imm =>
      simp only [hM, ↓reduceIte, IsaStepOutcome.mapState, x86InstrSem, evalStepRegion,
        evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero, List.map,
        evalTerm, nextRipTerm, x86ElfSig]
      congr 1; apply congrArg (fun regs => ({ pc := _, regs := regs, mem := s.mem, meter := s.meter - 1 } : x86ElfSig.Val))
      exact encode_setGpr_eq s d imm
    | xorRR d src =>
      simp only [hM, ↓reduceIte, IsaStepOutcome.mapState, x86InstrSem, evalStepRegion,
        evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero, List.map,
        evalTerm, nextRipTerm, x86ElfSig, encodeX86State]
      congr 1; apply congrArg (fun regs => ({ pc := _, regs := regs, mem := s.mem, meter := s.meter - 1 } : x86ElfSig.Val))
      funext r
      cases r with
      | gpr i =>
        simp only [setFin16, updateRegs, x86ElfSig, X86ElfReg.gpr.injEq, decide_eq_true_eq]
        by_cases h : i = d <;> simp [h]
      | ymmLane i l => rcases lane_cases l with rfl | rfl | rfl | rfl <;> rfl
      | flagCf | flagOf | flagZf | flagHalted => rfl
    | addImm8 d imm =>
      simp only [hM, ↓reduceIte, IsaStepOutcome.mapState, x86InstrSem, evalStepRegion,
        evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero, List.map,
        evalTerm, nextRipTerm, x86ElfSig, encodeX86State, addCarryBit]
      congr 1; apply congrArg (fun regs => ({ pc := _, regs := regs, mem := s.mem, meter := s.meter - 1 } : x86ElfSig.Val))
      funext r
      cases r with
      | gpr i =>
        simp only [setFin16, updateRegs, x86ElfSig, X86ElfReg.gpr.injEq, decide_eq_true_eq]
        by_cases h : i = d <;> simp [h]
      | ymmLane i l => rcases lane_cases l with rfl | rfl | rfl | rfl <;> rfl
      | flagCf => simp [updateRegs, x86ElfSig, Nat.add_zero]
      | flagOf | flagZf | flagHalted => rfl
    | addRR d src =>
      simp only [hM, ↓reduceIte, IsaStepOutcome.mapState, x86InstrSem, evalStepRegion,
        evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero, List.map,
        evalTerm, nextRipTerm, x86ElfSig, encodeX86State, addCarryBit]
      congr 1; apply congrArg (fun regs => ({ pc := _, regs := regs, mem := s.mem, meter := s.meter - 1 } : x86ElfSig.Val))
      funext r
      cases r with
      | gpr i =>
        simp only [setFin16, updateRegs, x86ElfSig, X86ElfReg.gpr.injEq, decide_eq_true_eq]
        by_cases h : i = d <;> simp [h]
      | ymmLane i l => rcases lane_cases l with rfl | rfl | rfl | rfl <;> rfl
      | flagCf => simp [updateRegs, x86ElfSig, Nat.add_zero]
      | flagOf | flagZf | flagHalted => rfl
    | adcRR d src =>
      simp only [hM, ↓reduceIte, IsaStepOutcome.mapState, x86InstrSem, evalStepRegion,
        evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero, List.map,
        evalTerm, nextRipTerm, x86ElfSig, encodeX86State, bool_to_u64_bne_zero, addCarryBit]
      congr 1; apply congrArg (fun regs => ({ pc := _, regs := regs, mem := s.mem, meter := s.meter - 1 } : x86ElfSig.Val))
      funext r
      cases r with
      | gpr i =>
        simp only [setFin16, updateRegs, x86ElfSig, X86ElfReg.gpr.injEq, decide_eq_true_eq]
        cases s.cf <;> (by_cases h : i = d <;> simp [h])
      | ymmLane i l => rcases lane_cases l with rfl | rfl | rfl | rfl <;> rfl
      | flagCf =>
        simp only [updateRegs, x86ElfSig, decide_eq_true_eq, reduceCtorEq, ↓reduceIte]
        cases s.cf <;> simp [Nat.add_zero]
      | flagZf =>
        simp only [updateRegs, x86ElfSig, decide_eq_true_eq, reduceCtorEq, ↓reduceIte]
        cases s.cf <;> rfl
      | flagOf => cases s.cf <;> rfl
      | flagHalted => rfl
    | adcImm8 d imm =>
      simp only [hM, ↓reduceIte, IsaStepOutcome.mapState, x86InstrSem, evalStepRegion,
        evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero, List.map,
        evalTerm, nextRipTerm, x86ElfSig, encodeX86State, bool_to_u64_bne_zero, addCarryBit]
      congr 1; apply congrArg (fun regs => ({ pc := _, regs := regs, mem := s.mem, meter := s.meter - 1 } : x86ElfSig.Val))
      funext r
      cases r with
      | gpr i =>
        simp only [setFin16, updateRegs, x86ElfSig, X86ElfReg.gpr.injEq, decide_eq_true_eq]
        cases s.cf <;> (by_cases h : i = d <;> simp [h])
      | ymmLane i l => rcases lane_cases l with rfl | rfl | rfl | rfl <;> rfl
      | flagCf =>
        simp only [updateRegs, x86ElfSig, decide_eq_true_eq, reduceCtorEq, ↓reduceIte]
        cases s.cf <;> simp [Nat.add_zero]
      | flagZf =>
        simp only [updateRegs, x86ElfSig, decide_eq_true_eq, reduceCtorEq, ↓reduceIte]
        cases s.cf <;> rfl
      | flagOf => cases s.cf <;> rfl
      | flagHalted => rfl
    | subRR d src =>
      simp only [hM, ↓reduceIte, IsaStepOutcome.mapState, x86InstrSem, evalStepRegion,
        evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero, List.map,
        evalTerm, nextRipTerm, x86ElfSig, encodeX86State, subBorrowBit]
      congr 1; apply congrArg (fun regs => ({ pc := _, regs := regs, mem := s.mem, meter := s.meter - 1 } : x86ElfSig.Val))
      funext r
      cases r with
      | gpr i =>
        simp only [setFin16, updateRegs, x86ElfSig, X86ElfReg.gpr.injEq, decide_eq_true_eq]
        by_cases h : i = d <;> simp [h]
      | ymmLane i l => rcases lane_cases l with rfl | rfl | rfl | rfl <;> rfl
      | flagCf => simp [updateRegs, x86ElfSig, Nat.add_zero]
      | flagOf | flagZf | flagHalted => rfl
    | sbbRR d src =>
      simp only [hM, ↓reduceIte, IsaStepOutcome.mapState, x86InstrSem, evalStepRegion,
        evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero, List.map,
        evalTerm, nextRipTerm, x86ElfSig, encodeX86State, bool_to_u64_bne_zero, subBorrowBit]
      congr 1; apply congrArg (fun regs => ({ pc := _, regs := regs, mem := s.mem, meter := s.meter - 1 } : x86ElfSig.Val))
      funext r
      cases r with
      | gpr i =>
        simp only [setFin16, updateRegs, x86ElfSig, X86ElfReg.gpr.injEq, decide_eq_true_eq]
        cases s.cf <;> (by_cases h : i = d <;> simp [h])
      | ymmLane i l => rcases lane_cases l with rfl | rfl | rfl | rfl <;> rfl
      | flagCf =>
        simp only [updateRegs, x86ElfSig, decide_eq_true_eq, reduceCtorEq, ↓reduceIte]
        cases s.cf <;> simp [Nat.add_zero]
      | flagZf =>
        simp only [updateRegs, x86ElfSig, decide_eq_true_eq, reduceCtorEq, ↓reduceIte]
        cases s.cf <;> rfl
      | flagOf => cases s.cf <;> rfl
      | flagHalted => rfl
    | sbbImm8 d imm =>
      simp only [hM, ↓reduceIte, IsaStepOutcome.mapState, x86InstrSem, evalStepRegion,
        evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero, List.map,
        evalTerm, nextRipTerm, x86ElfSig, encodeX86State, bool_to_u64_bne_zero, subBorrowBit]
      congr 1; apply congrArg (fun regs => ({ pc := _, regs := regs, mem := s.mem, meter := s.meter - 1 } : x86ElfSig.Val))
      funext r
      cases r with
      | gpr i =>
        simp only [setFin16, updateRegs, x86ElfSig, X86ElfReg.gpr.injEq, decide_eq_true_eq]
        cases s.cf <;> (by_cases h : i = d <;> simp [h])
      | ymmLane i l => rcases lane_cases l with rfl | rfl | rfl | rfl <;> rfl
      | flagCf =>
        simp only [updateRegs, x86ElfSig, decide_eq_true_eq, reduceCtorEq, ↓reduceIte]
        cases s.cf <;> simp [Nat.add_zero]
      | flagZf =>
        simp only [updateRegs, x86ElfSig, decide_eq_true_eq, reduceCtorEq, ↓reduceIte]
        cases s.cf <;> rfl
      | flagOf => cases s.cf <;> rfl
      | flagHalted => rfl
    | andRR d src =>
      simp only [hM, ↓reduceIte, IsaStepOutcome.mapState, x86InstrSem, evalStepRegion,
        evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero, List.map,
        evalTerm, nextRipTerm, x86ElfSig, encodeX86State]
      congr 1; apply congrArg (fun regs => ({ pc := _, regs := regs, mem := s.mem, meter := s.meter - 1 } : x86ElfSig.Val))
      funext r
      cases r with
      | gpr i =>
        simp only [setFin16, updateRegs, x86ElfSig, X86ElfReg.gpr.injEq, decide_eq_true_eq]
        by_cases h : i = d <;> simp [h]
      | ymmLane i l => rcases lane_cases l with rfl | rfl | rfl | rfl <;> rfl
      | flagCf | flagOf | flagZf | flagHalted => rfl
    | shrImm8 d imm8 =>
      by_cases hk : imm8.toNat % 64 = 0
      · simp only [hM, hk, ↓reduceIte, IsaStepOutcome.mapState, x86InstrSem, evalStepRegion,
          evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero, List.map,
          evalTerm, nextRipTerm, x86ElfSig, encodeX86State, updateRegs]
      simp only [hk, hM, ↓reduceIte, IsaStepOutcome.mapState, x86InstrSem, evalStepRegion,
        evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero, List.map,
        evalTerm, nextRipTerm, x86ElfSig, encodeX86State]
      congr 1; apply congrArg (fun regs => ({ pc := _, regs := regs, mem := s.mem, meter := s.meter - 1 } : x86ElfSig.Val))
      funext r
      cases r with
      | gpr i =>
        simp only [setFin16, updateRegs, x86ElfSig, X86ElfReg.gpr.injEq, decide_eq_true_eq]
        by_cases h : i = d <;> simp [h]
      | ymmLane i l => rcases lane_cases l with rfl | rfl | rfl | rfl <;> rfl
      | flagCf | flagOf | flagZf | flagHalted => rfl
    | shlImm8 d imm8 =>
      by_cases hk : imm8.toNat % 64 = 0
      · simp only [hM, hk, ↓reduceIte, IsaStepOutcome.mapState, x86InstrSem, evalStepRegion,
          evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero, List.map,
          evalTerm, nextRipTerm, x86ElfSig, encodeX86State, updateRegs]
      simp only [hk, hM, ↓reduceIte, IsaStepOutcome.mapState, x86InstrSem, evalStepRegion,
        evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero, List.map,
        evalTerm, nextRipTerm, x86ElfSig, encodeX86State]
      congr 1; apply congrArg (fun regs => ({ pc := _, regs := regs, mem := s.mem, meter := s.meter - 1 } : x86ElfSig.Val))
      funext r
      cases r with
      | gpr i =>
        simp only [setFin16, updateRegs, x86ElfSig, X86ElfReg.gpr.injEq, decide_eq_true_eq]
        by_cases h : i = d <;> simp [h]
      | ymmLane i l => rcases lane_cases l with rfl | rfl | rfl | rfl <;> rfl
      | flagCf | flagOf | flagZf | flagHalted => rfl
    | testRR r1 r2 =>
      simp only [hM, ↓reduceIte, IsaStepOutcome.mapState, x86InstrSem, evalStepRegion,
        evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero, List.map,
        evalTerm, nextRipTerm, x86ElfSig, encodeX86State]
      congr 1; apply congrArg (fun regs => ({ pc := _, regs := regs, mem := s.mem, meter := s.meter - 1 } : x86ElfSig.Val))
      funext r
      cases r with
      | gpr i => rfl
      | ymmLane i l => rcases lane_cases l with rfl | rfl | rfl | rfl <;> rfl
      | flagCf | flagOf | flagZf | flagHalted => rfl
    | cmovb d src =>
      simp only [hM, ↓reduceIte, IsaStepOutcome.mapState, x86InstrSem, evalStepRegion,
        evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero, List.map,
        evalTerm, nextRipTerm, x86ElfSig, encodeX86State, bool_to_u64_bne_zero]
      congr 1; apply congrArg (fun regs => ({ pc := _, regs := regs, mem := s.mem, meter := s.meter - 1 } : x86ElfSig.Val))
      cases s.cf <;> exact encode_setGpr_eq s d _
    | cmovae d src =>
      simp only [hM, ↓reduceIte, IsaStepOutcome.mapState, x86InstrSem, evalStepRegion,
        evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero, List.map,
        evalTerm, nextRipTerm, x86ElfSig, encodeX86State, bool_to_u64_bne_zero]
      congr 1; apply congrArg (fun regs => ({ pc := _, regs := regs, mem := s.mem, meter := s.meter - 1 } : x86ElfSig.Val))
      cases s.cf <;> exact encode_setGpr_eq s d _
    | decR d =>
      simp only [hM, ↓reduceIte, IsaStepOutcome.mapState, x86InstrSem, evalStepRegion,
        evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero, List.map,
        evalTerm, nextRipTerm, x86ElfSig, encodeX86State]
      congr 1; apply congrArg (fun regs => ({ pc := _, regs := regs, mem := s.mem, meter := s.meter - 1 } : x86ElfSig.Val))
      funext r
      cases r with
      | gpr i =>
        simp only [setFin16, updateRegs, x86ElfSig, X86ElfReg.gpr.injEq, decide_eq_true_eq]
        by_cases h : i = d <;> simp [h]
      | ymmLane i l => rcases lane_cases l with rfl | rfl | rfl | rfl <;> rfl
      | flagCf | flagOf | flagZf | flagHalted => rfl
    | jnzRel8 rel8 =>
      simp only [hM, ↓reduceIte, IsaStepOutcome.mapState, x86InstrSem, evalStepRegion,
        evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero, List.map,
        evalTerm, nextRipTerm, x86ElfSig, encodeX86State, bool_to_u64_bne_zero, updateRegs]
      cases s.zf <;> rfl
    | jzRel8 rel8 =>
      simp only [hM, ↓reduceIte, IsaStepOutcome.mapState, x86InstrSem, evalStepRegion,
        evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero, List.map,
        evalTerm, nextRipTerm, x86ElfSig, encodeX86State, bool_to_u64_bne_zero, updateRegs]
      cases s.zf <;> rfl
    | ret =>
      simp only [hM, ↓reduceIte, IsaStepOutcome.mapState, x86InstrSem, evalStepRegion,
        evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero, List.map,
        evalTerm, listGetD, x86ElfSig, encodeX86State]
      congr 1
      apply congrArg (fun regs => ({ pc := _, regs := regs, mem := s.mem, meter := s.meter - 1 } : x86ElfSig.Val))
      funext r
      cases r with
      | gpr i =>
        simp only [setFin16, updateRegs, x86ElfSig, X86ElfReg.gpr.injEq, decide_eq_true_eq]
        by_cases h : i = 4 <;> simp [h]
      | ymmLane i l => rcases lane_cases l with rfl | rfl | rfl | rfl <;> rfl
      | flagCf | flagOf | flagZf | flagHalted => rfl
    | divR src =>
      by_cases h : (s.gpr src).toNat ≤ (s.gpr 2).toNat
      · simp [hM, h, IsaStepOutcome.mapState, x86InstrSem, evalStepRegion,
          evalStepRegionAux, evalCommitStores, evalPred, evalTerm, encodeX86State, x86ElfSig]
      simp only [hM, h, decide_eq_true_eq, ↓reduceIte, IsaStepOutcome.mapState, x86InstrSem,
        evalStepRegion, evalStepRegionAux, evalCommitStores, Nat.zero_add, Nat.add_zero, List.map,
        evalPred, evalTerm, nextRipTerm, encodeX86State, x86ElfSig, divParts, apply_ite Prod.fst,
        apply_ite Prod.snd]
      congr 1
      apply congrArg (fun regs => ({ pc := _, regs := regs, mem := s.mem, meter := s.meter - 1 } : x86ElfSig.Val))
      funext r
      cases r with
      | gpr i =>
        by_cases h0 : i = 0 <;> by_cases h2 : i = 2 <;>
          simp [h0, h2, setFin16, updateRegs, x86ElfSig]
      | ymmLane i l => rcases lane_cases l with rfl | rfl | rfl | rfl <;> rfl
      | flagCf | flagOf | flagZf | flagHalted => rfl

/-- **Certified Stage-1 `Aurora.Lift.Table` over raw x86-64 `.text` bytes (`x86ElfTable`):**
`Table.sound` holds unconditionally for every decoded x86-64 instruction in `text`. -/
@[expose] def x86ElfTable (text : ByteArray) : Table (x86CodeMachine text) x86ElfSig where
  enc   := encodeX86State
  sem   := x86InstrSem
  sound := by
    intro s op hFetch
    rcases op with ⟨ins, len⟩
    change decodeX86At text s.rip = some (ins, len) at hFetch
    change (match decodeX86At text s.rip with
      | none => .fault 99
      | some (i, l) => stepX86State s i l).mapState encodeX86State =
      (evalStepRegion (x86InstrSem (ins, len)) (encodeX86State s)).1
    rw [hFetch]
    exact encode_stepX86_sound s ins len

/-- **Negative Constant-Time Refusal (`x86_div_violates_doitSafe`):**
Decoding `48 F7 F6` (`div rsi`) yields `(.divR 6, 3)`, whose `Table` step observation has
`isDoitSafe = false`, `isClean = false`, and `AllObsClean [obs] = false`, rejecting variable-time
division from any `@Hid` `InhabitsSemFn` proof. -/
theorem x86_div_violates_doitSafe (s : X86MachineState) :
    let divBytes : ByteArray := ByteArray.mk #[0x48, 0xF7, 0xF6]
    let obs := (evalStepRegion ((x86ElfTable divBytes).sem (.divR 6, 3)) (encodeX86State s)).2
    decodeX86At divBytes 0 = some (.divR 6, 3) ∧
    obs.isDoitSafe = false ∧
    obs.isClean = false ∧
    AllObsClean [obs] = false := by
  intro divBytes obs
  have h : obs.isDoitSafe = false := by
    by_cases fault : (s.gpr 6).toNat ≤ (s.gpr 2).toNat <;>
      by_cases meter : 1 ≤ s.meter <;>
      simp [obs, x86ElfTable, x86InstrSem, evalStepRegion, evalStepRegionAux, evalCommitStores,
        evalPred, predDoitSafe, termDoitSafe, evalTerm, encodeX86State, x86ElfSig, fault, meter]
  exact ⟨rfl, h, by simp [IsaStepObs.isClean, h], by simp [AllObsClean, IsaStepObs.isClean, h]⟩

theorem x86_legacy_pclmul_preserves_upper_ymm (s : X86MachineState)
    (d src : Fin 16) (imm : UInt8) (len : Nat) (hm : 1 ≤ s.meter) :
    ∃ t, stepX86State s (.pclmulqdq d src imm) len = .next t ∧
      (t.ymm d).w2 = (s.ymm d).w2 ∧ (t.ymm d).w3 = (s.ymm d).w3 := by
  simp [stepX86State, hm, setFin16]

theorem x86_vex128_pclmul_zeroes_upper_ymm (s : X86MachineState)
    (d a b : Fin 16) (imm : UInt8) (len : Nat) (hm : 1 ≤ s.meter) :
    ∃ t, stepX86State s (.vpclmulqdq false d a b imm) len = .next t ∧
      (t.ymm d).w2 = 0 ∧ (t.ymm d).w3 = 0 := by
  simp [stepX86State, hm, setFin16]

theorem x86_pclmul_encoding_distinction :
    decodeX86At ⟨#[0x66,0x0f,0x3a,0x44,0xca,0]⟩ 0 = some (.pclmulqdq 1 2 0, 6) ∧
    decodeX86At ⟨#[0xc4,0xe3,0x71,0x44,0xca,0]⟩ 0 =
      some (.vpclmulqdq false 1 1 2 0, 6) := ⟨rfl, rfl⟩

theorem x86_add_signed_overflow_feeds_adox (s : X86MachineState)
    (ha : s.gpr 0 = 0x7fffffffffffffff) (ho : s.ofFlag = false) (hm : 2 ≤ s.meter) :
    let code : ByteArray := ⟨#[0x48,0x83,0xc0,1,0xf3,0x48,0x0f,0x38,0xf6,0xca]⟩
    decodeX86At code 0 = some (.addImm8 0 1, 4) ∧ decodeX86At code 4 = some (.adox 1 2, 6) ∧
    ∃ t u, stepX86State s (.addImm8 0 1) 4 = .next t ∧
      t.gpr 0 = 0x8000000000000000 ∧ t.ofFlag = !s.ofFlag ∧ t.ofFlag = true ∧ t.cf = false ∧
      stepX86State t (.adox 1 2) 6 = .next u ∧ u.gpr 1 = s.gpr 1 + s.gpr 2 + 1 ∧ u.cf = false := by
  refine ⟨rfl, rfl, ?_⟩
  have m : 1 ≤ s.meter := by omega
  have n : 1 ≤ s.meter - 1 := by omega
  simp only [stepX86State, m, n, decide_true, ↓reduceIte, ha, ho]
  exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem x86_div_fault (s : X86MachineState) (src : Fin 16) (len : Nat)
    (hm : 1 ≤ s.meter) (h : s.gpr src = 0 ∨ (s.gpr src).toNat ≤ (s.gpr 2).toNat) :
    stepX86State s (.divR src) len = .fault faultDivideError ∧
    (evalStepRegion (x86InstrSem (.divR src, len)) (encodeX86State s)).2.isDoitSafe = false := by
  have bad : (s.gpr src).toNat ≤ (s.gpr 2).toNat := by
    rcases h with h | h
    · rw [h]; exact Nat.zero_le _
    · exact h
  simp [stepX86State, hm, bad, x86InstrSem, evalStepRegion, evalStepRegionAux,
    evalCommitStores, evalPred, predDoitSafe, evalTerm, encodeX86State, x86ElfSig]

theorem x86_div_uses_high_word :
    divParts 1 7 3 = (6148914691236517207, 2) := rfl

/-- **System-V AMD64 ABI `Aurora.Link.CallingConv` (`sysvAmd64Cc`):**
- `calleeSaved`: `rbx (3), rbp (5), r12 (12), r13 (13), r14 (14), r15 (15)`;
- `scratchZero`: all volatile secret GPRs (`rcx, rdx, rsi, rdi, r8, r9, r10, r11`) plus all 64
  `ymm0..ymm15` 64-bit vector lanes wiped by `VZEROALL`;
- `frameRel`: exact preservation of caller memory `vPost.mem = vPre.mem`. -/
@[expose] def sysvAmd64Cc : CallingConv x86ElfSig where
  calleeSaved    := [.gpr 3, .gpr 5, .gpr 12, .gpr 13, .gpr 14, .gpr 15]
  scratchZero    := [.gpr 1, .gpr 2, .gpr 6, .gpr 7, .gpr 8, .gpr 9, .gpr 10, .gpr 11] ++ allYmmLaneRegs
  frameRel       := fun _ vPre vPost => vPost.mem = vPre.mem
  frameRel_refl  := fun _ _ => rfl
  frameRel_trans := fun _ _ _ _ h1 h2 => h2.trans h1

/-! ## 4. ELF64 relocatable assembled with GNU as 2.43.1 -/

/-- Complete object bytes from `as --64 -o crypto.o tools/verified_elf.S`.
    The symbol table and section table are part of this literal input. -/
@[expose] def verifiedCryptoElf64Image : ByteArray := ByteArray.mk #[
    0x7f, 0x45, 0x4c, 0x46, 0x02, 0x01, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x01, 0x00, 0x3e, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xb8, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x40, 0x00, 0x08, 0x00, 0x07, 0x00,
    0xc4, 0xe1, 0xf9, 0x6e, 0xc7, 0xc4, 0xe1, 0xf9, 0x6e, 0xce, 0xc4, 0xe3, 0x79, 0x44, 0xc1, 0x00,
    0xc5, 0xf1, 0x73, 0xd8, 0x08, 0xc5, 0xe9, 0x73, 0xd1, 0x3c, 0xc5, 0xe1, 0x73, 0xd1, 0x3d, 0xc5,
    0xf1, 0xef, 0xca, 0xc5, 0xf1, 0xef, 0xcb, 0xc5, 0xe9, 0x73, 0xf1, 0x01, 0xc5, 0xe1, 0x73, 0xf1,
    0x03, 0xc5, 0xd9, 0x73, 0xf1, 0x04, 0xc5, 0xf9, 0xef, 0xc1, 0xc5, 0xf9, 0xef, 0xc2, 0xc5, 0xf9,
    0xef, 0xc3, 0xc5, 0xf9, 0xef, 0xc4, 0xc4, 0xe1, 0xf9, 0x7e, 0xc0, 0x48, 0x31, 0xff, 0x48, 0x31,
    0xf6, 0x48, 0x31, 0xd2, 0x48, 0x31, 0xc9, 0x4d, 0x31, 0xc0, 0x4d, 0x31, 0xc9, 0x4d, 0x31, 0xd2,
    0x4d, 0x31, 0xdb, 0xc5, 0xfc, 0x77, 0xc3, 0xc4, 0xe1, 0xf9, 0x6e, 0xc7, 0xc4, 0xe1, 0xf9, 0x6e,
    0xce, 0xc4, 0xe1, 0xf9, 0x6e, 0xd2, 0xc4, 0xe1, 0xf9, 0x6e, 0xd9, 0xc4, 0xc1, 0xf9, 0x6e, 0xe0,
    0xc4, 0xc1, 0xf9, 0x6e, 0xe9, 0xc4, 0xc1, 0xf9, 0x6e, 0xf2, 0x48, 0x31, 0xc0, 0x48, 0x31, 0xc9,
    0x4d, 0x31, 0xc0, 0x4d, 0x31, 0xc9, 0xc4, 0xe1, 0xf9, 0x7e, 0xd2, 0x4d, 0x31, 0xdb, 0xc4, 0xc1,
    0xf9, 0x7e, 0xc2, 0xc4, 0xc2, 0xcb, 0xf6, 0xfa, 0x66, 0x48, 0x0f, 0x38, 0xf6, 0xc6, 0xf3, 0x48,
    0x0f, 0x38, 0xf6, 0xcf, 0xc4, 0xc1, 0xf9, 0x7e, 0xca, 0xc4, 0xc2, 0xcb, 0xf6, 0xfa, 0x66, 0x48,
    0x0f, 0x38, 0xf6, 0xce, 0xf3, 0x4c, 0x0f, 0x38, 0xf6, 0xc7, 0x66, 0x4d, 0x0f, 0x38, 0xf6, 0xc3,
    0xf3, 0x4d, 0x0f, 0x38, 0xf6, 0xcb, 0x66, 0x4d, 0x0f, 0x38, 0xf6, 0xcb, 0x48, 0x89, 0xc2, 0xc4,
    0xc1, 0xf9, 0x7e, 0xf2, 0xc4, 0xc2, 0xeb, 0xf6, 0xfa, 0x4d, 0x31, 0xdb, 0xc4, 0xc1, 0xf9, 0x7e,
    0xe2, 0xc4, 0xc2, 0xcb, 0xf6, 0xfa, 0x66, 0x48, 0x0f, 0x38, 0xf6, 0xc6, 0xf3, 0x48, 0x0f, 0x38,
    0xf6, 0xcf, 0xc4, 0xc1, 0xf9, 0x7e, 0xea, 0xc4, 0xc2, 0xcb, 0xf6, 0xfa, 0x66, 0x48, 0x0f, 0x38,
    0xf6, 0xce, 0xf3, 0x4c, 0x0f, 0x38, 0xf6, 0xc7, 0x66, 0x4d, 0x0f, 0x38, 0xf6, 0xc3, 0xf3, 0x4d,
    0x0f, 0x38, 0xf6, 0xcb, 0x66, 0x4d, 0x0f, 0x38, 0xf6, 0xcb, 0x48, 0x89, 0xc8, 0x4c, 0x89, 0xc1,
    0x4d, 0x89, 0xc8, 0x4d, 0x89, 0xd9, 0xc4, 0xe1, 0xf9, 0x7e, 0xda, 0x4d, 0x31, 0xdb, 0xc4, 0xc1,
    0xf9, 0x7e, 0xc2, 0xc4, 0xc2, 0xcb, 0xf6, 0xfa, 0x66, 0x48, 0x0f, 0x38, 0xf6, 0xc6, 0xf3, 0x48,
    0x0f, 0x38, 0xf6, 0xcf, 0xc4, 0xc1, 0xf9, 0x7e, 0xca, 0xc4, 0xc2, 0xcb, 0xf6, 0xfa, 0x66, 0x48,
    0x0f, 0x38, 0xf6, 0xce, 0xf3, 0x4c, 0x0f, 0x38, 0xf6, 0xc7, 0x66, 0x4d, 0x0f, 0x38, 0xf6, 0xc3,
    0xf3, 0x4d, 0x0f, 0x38, 0xf6, 0xcb, 0x66, 0x4d, 0x0f, 0x38, 0xf6, 0xcb, 0x48, 0x89, 0xc2, 0xc4,
    0xc1, 0xf9, 0x7e, 0xf2, 0xc4, 0xc2, 0xeb, 0xf6, 0xfa, 0x4d, 0x31, 0xdb, 0xc4, 0xc1, 0xf9, 0x7e,
    0xe2, 0xc4, 0xc2, 0xcb, 0xf6, 0xfa, 0x66, 0x48, 0x0f, 0x38, 0xf6, 0xc6, 0xf3, 0x48, 0x0f, 0x38,
    0xf6, 0xcf, 0xc4, 0xc1, 0xf9, 0x7e, 0xea, 0xc4, 0xc2, 0xcb, 0xf6, 0xfa, 0x66, 0x48, 0x0f, 0x38,
    0xf6, 0xce, 0xf3, 0x4c, 0x0f, 0x38, 0xf6, 0xc7, 0x66, 0x4d, 0x0f, 0x38, 0xf6, 0xc3, 0xf3, 0x4d,
    0x0f, 0x38, 0xf6, 0xcb, 0x66, 0x4d, 0x0f, 0x38, 0xf6, 0xcb, 0x48, 0x89, 0xc8, 0x4c, 0x89, 0xc1,
    0x4d, 0x89, 0xc8, 0x4d, 0x89, 0xd9, 0xc4, 0xc1, 0xf9, 0x7e, 0xe2, 0xc4, 0xc1, 0xf9, 0x7e, 0xeb,
    0x48, 0x89, 0xc6, 0x48, 0x89, 0xcf, 0x4c, 0x29, 0xd0, 0x4c, 0x19, 0xd9, 0x49, 0x83, 0xd8, 0x00,
    0x48, 0x0f, 0x42, 0xc6, 0x48, 0x0f, 0x42, 0xcf, 0x48, 0x89, 0xca, 0x48, 0x31, 0xff, 0x48, 0x31,
    0xf6, 0x48, 0x31, 0xc9, 0x4d, 0x31, 0xc0, 0x4d, 0x31, 0xc9, 0x4d, 0x31, 0xd2, 0x4d, 0x31, 0xdb,
    0xc5, 0xfc, 0x77, 0xc3, 0x49, 0x89, 0xd1, 0x48, 0x89, 0xf8, 0x48, 0x85, 0xc9, 0x74, 0x4a, 0x48,
    0x89, 0xc2, 0xc4, 0x62, 0xc3, 0xf6, 0xd6, 0x48, 0x89, 0xfa, 0xc4, 0x42, 0xfb, 0xf6, 0xd8, 0x48,
    0x89, 0xc2, 0xc4, 0x42, 0xfb, 0xf6, 0xd9, 0x48, 0x31, 0xd2, 0x66, 0x48, 0x0f, 0x38, 0xf6, 0xf8,
    0xf3, 0x4d, 0x0f, 0x38, 0xf6, 0xd3, 0x66, 0x4c, 0x0f, 0x38, 0xf6, 0xd2, 0xf3, 0x48, 0x0f, 0x38,
    0xf6, 0xd2, 0x4c, 0x89, 0xd0, 0x48, 0x83, 0xd2, 0x00, 0x4c, 0x29, 0xc8, 0x48, 0x83, 0xda, 0x00,
    0x49, 0x0f, 0x42, 0xc2, 0x48, 0xff, 0xc9, 0x75, 0xb6, 0x48, 0x31, 0xff, 0x48, 0x31, 0xf6, 0x48,
    0x31, 0xd2, 0x48, 0x31, 0xc9, 0x4d, 0x31, 0xc0, 0x4d, 0x31, 0xc9, 0x4d, 0x31, 0xd2, 0x4d, 0x31,
    0xdb, 0xc5, 0xfc, 0x77, 0xc3, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x01, 0x00, 0x00, 0x00, 0x12, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x67, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x1c, 0x00, 0x00, 0x00, 0x12, 0x00, 0x01, 0x00,
    0x67, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xad, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x37, 0x00, 0x00, 0x00, 0x12, 0x00, 0x01, 0x00, 0x14, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x71, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x61, 0x75, 0x72, 0x6f, 0x72, 0x61, 0x5f,
    0x67, 0x66, 0x36, 0x34, 0x5f, 0x76, 0x70, 0x63, 0x6c, 0x6d, 0x75, 0x6c, 0x5f, 0x78, 0x38, 0x36,
    0x5f, 0x36, 0x34, 0x00, 0x61, 0x75, 0x72, 0x6f, 0x72, 0x61, 0x5f, 0x73, 0x32, 0x6e, 0x5f, 0x6d,
    0x6f, 0x6e, 0x74, 0x6d, 0x75, 0x6c, 0x32, 0x5f, 0x78, 0x38, 0x36, 0x5f, 0x36, 0x34, 0x00, 0x61,
    0x75, 0x72, 0x6f, 0x72, 0x61, 0x5f, 0x73, 0x32, 0x6e, 0x5f, 0x6d, 0x6f, 0x6e, 0x74, 0x6d, 0x75,
    0x6c, 0x5f, 0x78, 0x38, 0x36, 0x5f, 0x36, 0x34, 0x00, 0x00, 0x2e, 0x73, 0x79, 0x6d, 0x74, 0x61,
    0x62, 0x00, 0x2e, 0x73, 0x74, 0x72, 0x74, 0x61, 0x62, 0x00, 0x2e, 0x73, 0x68, 0x73, 0x74, 0x72,
    0x74, 0x61, 0x62, 0x00, 0x2e, 0x74, 0x65, 0x78, 0x74, 0x00, 0x2e, 0x64, 0x61, 0x74, 0x61, 0x00,
    0x2e, 0x62, 0x73, 0x73, 0x00, 0x2e, 0x6e, 0x6f, 0x74, 0x65, 0x2e, 0x47, 0x4e, 0x55, 0x2d, 0x73,
    0x74, 0x61, 0x63, 0x6b, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x1b, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00,
    0x06, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x85, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x21, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00,
    0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0xc5, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x27, 0x00, 0x00, 0x00, 0x08, 0x00, 0x00, 0x00,
    0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0xc5, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x2c, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0xc5, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0xc8, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x60, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x06, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x18, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x09, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x28, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x51, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x11, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x79, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x3c, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]

/-- `aurora_gf64_vpclmul_x86_64` at file offset 64 (.text + 0), 103 bytes. -/
@[expose] def gf64VpclmulCode : ByteArray :=
  baSliceBytes verifiedCryptoElf64Image 64 103

@[expose] def gf64VpclmulSliced : ElfSlicedFunc where
  symName     := "aurora_gf64_vpclmul_x86_64"
  machine     := 62
  textShIndex := 1
  textOffset  := 64
  textSize    := 645
  symValue    := 0
  symSize     := 103
  fileOffset  := 64
  bytes       := gf64VpclmulCode

/-- `aurora_s2n_montmul2_x86_64` at file offset 167 (.text + 103), 429 bytes. -/
@[expose] def s2nMontmul2Code : ByteArray :=
  baSliceBytes verifiedCryptoElf64Image 167 429

@[expose] def s2nMontmul2Sliced : ElfSlicedFunc where
  symName     := "aurora_s2n_montmul2_x86_64"
  machine     := 62
  textShIndex := 1
  textOffset  := 64
  textSize    := 645
  symValue    := 103
  symSize     := 429
  fileOffset  := 167
  bytes       := s2nMontmul2Code

/-- `aurora_s2n_montmul_x86_64` at file offset 596 (.text + 532), 113 bytes. -/
@[expose] def s2nMontmulCode : ByteArray :=
  baSliceBytes verifiedCryptoElf64Image 596 113

@[expose] def s2nMontmulSliced : ElfSlicedFunc where
  symName     := "aurora_s2n_montmul_x86_64"
  machine     := 62
  textShIndex := 1
  textOffset  := 64
  textSize    := 645
  symValue    := 532
  symSize     := 113
  fileOffset  := 596
  bytes       := s2nMontmulCode

theorem verifiedCryptoElf64_extract_both :
    verifiedCryptoElf64Image.size = 1464 ∧
    extractElf64FuncBytes verifiedCryptoElf64Image "aurora_gf64_vpclmul_x86_64" = some gf64VpclmulSliced ∧
    extractElf64FuncBytes verifiedCryptoElf64Image "aurora_s2n_montmul2_x86_64" = some s2nMontmul2Sliced ∧
    gf64VpclmulSliced.bytes.size = 103 ∧ s2nMontmul2Sliced.bytes.size = 429 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem verifiedCryptoElf64_extract_loop :
    extractElf64FuncBytes verifiedCryptoElf64Image "aurora_s2n_montmul_x86_64" = some s2nMontmulSliced ∧
    s2nMontmulSliced.bytes.size = 113 := ⟨rfl, rfl⟩

/-! ## 5. Functional Equivalence & `InhabitsSemFn` for `"aurora_gf64_vpclmul_x86_64"` -/

/-- Exact 5-shift `0x1b` polynomial reduction of a 128-bit product `(lo, hi)` modulo
$X^{64} + X^4 + X^3 + X + 1$. -/
@[expose] def gf64Reduce (lo hi : BitVec 64) : BitVec 64 :=
  let x := hi ^^^ (hi >>> 60) ^^^ (hi >>> 61)
  lo ^^^ x ^^^ (x <<< 1) ^^^ (x <<< 3) ^^^ (x <<< 4)

/-- 128-bit polynomial reduction view of `gf64Reduce`. -/
@[expose] def gf64Reduce128 (p : BitVec 128) : BitVec 64 :=
  gf64Reduce (p.setWidth 64) ((p >>> 64).setWidth 64)

private theorem bv64_ushiftRight_xor (a b : BitVec 64) (k : Nat) :
    (a ^^^ b) >>> k = (a >>> k) ^^^ (b >>> k) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]

private theorem bv64_shiftLeft_xor (a b : BitVec 64) (k : Nat) :
    (a ^^^ b) <<< k = (a <<< k) ^^^ (b <<< k) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
  by_cases hlt : i < k <;> simp [hlt]

private theorem bv64_xor_interchange (a b c d : BitVec 64) :
    (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> cases d.getLsbD i <;> rfl

private theorem gf64Reduce_xor (lo₁ hi₁ lo₂ hi₂ : BitVec 64) :
    gf64Reduce (lo₁ ^^^ lo₂) (hi₁ ^^^ hi₂) = gf64Reduce lo₁ hi₁ ^^^ gf64Reduce lo₂ hi₂ := by
  unfold gf64Reduce
  let x₁ := hi₁ ^^^ (hi₁ >>> 60) ^^^ (hi₁ >>> 61)
  let x₂ := hi₂ ^^^ (hi₂ >>> 60) ^^^ (hi₂ >>> 61)
  have hx : (hi₁ ^^^ hi₂) ^^^ ((hi₁ ^^^ hi₂) >>> 60) ^^^ ((hi₁ ^^^ hi₂) >>> 61) = x₁ ^^^ x₂ := by
    rw [bv64_ushiftRight_xor, bv64_ushiftRight_xor,
        bv64_xor_interchange hi₁ hi₂ (hi₁ >>> 60) (hi₂ >>> 60),
        bv64_xor_interchange (hi₁ ^^^ (hi₁ >>> 60)) (hi₂ ^^^ (hi₂ >>> 60)) (hi₁ >>> 61) (hi₂ >>> 61)]
  dsimp only
  rw [hx, bv64_shiftLeft_xor x₁ x₂ 1, bv64_shiftLeft_xor x₁ x₂ 3, bv64_shiftLeft_xor x₁ x₂ 4]
  rw [bv64_xor_interchange lo₁ lo₂ x₁ x₂,
      bv64_xor_interchange (lo₁ ^^^ x₁) (lo₂ ^^^ x₂) (x₁ <<< 1) (x₂ <<< 1),
      bv64_xor_interchange (lo₁ ^^^ x₁ ^^^ (x₁ <<< 1)) (lo₂ ^^^ x₂ ^^^ (x₂ <<< 1)) (x₁ <<< 3) (x₂ <<< 3),
      bv64_xor_interchange (lo₁ ^^^ x₁ ^^^ (x₁ <<< 1) ^^^ (x₁ <<< 3))
        (lo₂ ^^^ x₂ ^^^ (x₂ <<< 1) ^^^ (x₂ <<< 3)) (x₁ <<< 4) (x₂ <<< 4)]

private theorem gf64Reduce128_xor (p q : BitVec 128) :
    gf64Reduce128 (p ^^^ q) = gf64Reduce128 p ^^^ gf64Reduce128 q := by
  unfold gf64Reduce128
  have hLo : (p ^^^ q).setWidth 64 = p.setWidth 64 ^^^ q.setWidth 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_setWidth, hi]
  have hHi : ((p ^^^ q) >>> 64).setWidth 64 = (p >>> 64).setWidth 64 ^^^ (q >>> 64).setWidth 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_setWidth, hi]
  rw [hLo, hHi]
  exact gf64Reduce_xor _ _ _ _

private theorem gf64Reduce128_zero : gf64Reduce128 0#128 = 0#64 := by decide

private theorem gf64Reduce128_setWidth (b : BitVec 64) :
    gf64Reduce128 (b.setWidth 128) = b := by
  unfold gf64Reduce128 gf64Reduce
  have hLo : (b.setWidth 128).setWidth 64 = b := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_setWidth, hi, show i < 128 by omega]
  have hHi : ((b.setWidth 128) >>> 64).setWidth 64 = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hGe : ¬ (64 + i < 64) := by omega
    simp [BitVec.getLsbD_setWidth, hi, hGe]
  rw [hLo, hHi]
  simp

private theorem gf64Reduce128_shiftLeft1 (p : BitVec 128)
    (h126 : p.getLsbD 126 = false) (h127 : p.getLsbD 127 = false) :
    gf64Reduce128 (p <<< 1) = GF2_64.mulX (gf64Reduce128 p) := by
  let lo  := p.setWidth 64
  let hi  := (p >>> 64).setWidth 64
  let lo' := (p <<< 1).setWidth 64
  let hi' := ((p <<< 1) >>> 64).setWidth 64
  let x   := hi ^^^ (hi >>> 60) ^^^ (hi >>> 61)
  let x'  := hi' ^^^ (hi' >>> 60) ^^^ (hi' >>> 61)
  have hLo' : lo' = lo <<< 1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hiLt
    simp only [lo', lo, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, hiLt,
      show i < 128 by omega, decide_true, Bool.true_and]
    by_cases h0 : i < 1
    · simp [h0]
    · simp [h0, show i - 1 < 64 by omega]
  have hMsb : (gf64Reduce lo hi).msb = (p.getLsbD 63 ^^ p.getLsbD 124 ^^ p.getLsbD 123) := by
    unfold gf64Reduce
    rw [BitVec.msb_eq_getLsbD_last]
    simp only [lo, hi, show (64 - 1 : Nat) = 63 by rfl, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      show 63 < 64 by decide, show 62 < 64 by decide, show 60 < 64 by decide, show 59 < 64 by decide,
      show ¬ (63 < 1) by decide, show ¬ (63 < 3) by decide, show ¬ (63 < 4) by decide,
      show ¬ (123 < 64) by decide, show ¬ (124 < 64) by decide, show ¬ (122 < 64) by decide,
      show ¬ (121 < 64) by decide, show ¬ (120 < 64) by decide, show ¬ (119 < 64) by decide,
      show 64 + 63 = 127 by rfl, show 64 + 62 = 126 by rfl, show 64 + 60 = 124 by rfl,
      show 64 + 59 = 123 by rfl, h126, h127, decide_true, decide_false, Bool.true_and,
      Bool.false_and, Bool.xor_false, Bool.false_xor, ↓reduceIte]
    cases p.getLsbD 63 <;> cases p.getLsbD 124 <;> cases p.getLsbD 123 <;> rfl
  have hX' : x' = (x <<< 1) ^^^ (if (gf64Reduce lo hi).msb then 1#64 else 0#64) := by
    rw [hMsb]
    apply BitVec.eq_of_getLsbD_eq; intro i hiLt
    by_cases h0 : i = 0
    · subst h0
      simp only [x', x, hi', hi, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
        show (0 : Nat) < 64 by decide, show 60 < 64 by decide, show 61 < 64 by decide,
        show (0 : Nat) < 1 by decide, show 64 + 0 = 64 by rfl, show 64 + 60 = 124 by rfl,
        show 64 + 61 = 125 by rfl, show ¬ (64 < 1) by decide, show ¬ (124 < 1) by decide,
        show ¬ (125 < 1) by decide, show 64 - 1 = 63 by rfl, show 124 - 1 = 123 by rfl,
        show 125 - 1 = 124 by rfl, decide_true, Bool.true_and, ↓reduceIte, Bool.false_xor]
      cases p.getLsbD 63 <;> cases p.getLsbD 124 <;> cases p.getLsbD 123 <;> decide
    · have hGe1 : ¬ (i < 1) := by omega
      have hOne0 : ∀ b : Bool, (if b = true then 1#64 else 0#64).getLsbD i = false := by
        intro b; cases b <;> simp [BitVec.getLsbD_one, h0]
      rw [BitVec.getLsbD_xor, hOne0, Bool.xor_false]
      by_cases h1 : i = 1
      · subst h1
        simp only [x', x, hi', hi, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
          BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
          show (1 : Nat) < 64 by decide, show (0 : Nat) < 64 by decide,
          show 61 < 64 by decide, show 62 < 64 by decide, show 60 < 64 by decide,
          show ¬ ((1 : Nat) < 1) by decide,
          show 64 + 1 = 65 by rfl, show 64 + 0 = 64 by rfl, show 64 + 61 = 125 by rfl,
          show 64 + 62 = 126 by rfl, show 64 + 60 = 124 by rfl,
          show ¬ (65 < 1) by decide, show ¬ (125 < 1) by decide, show ¬ (126 < 1) by decide,
          show 65 - 1 = 64 by rfl, show 125 - 1 = 124 by rfl, show 126 - 1 = 125 by rfl,
          decide_true, Bool.true_and, ↓reduceIte]
      · by_cases h2 : i = 2
        · subst h2
          simp only [x', x, hi', hi, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
            BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
            show (2 : Nat) < 64 by decide, show (1 : Nat) < 64 by decide,
            show 62 < 64 by decide, show 63 < 64 by decide, show 61 < 64 by decide,
            show ¬ ((2 : Nat) < 1) by decide,
            show 64 + 2 = 66 by rfl, show 64 + 1 = 65 by rfl, show 64 + 62 = 126 by rfl,
            show 64 + 63 = 127 by rfl, show 64 + 61 = 125 by rfl,
            show ¬ (66 < 1) by decide, show ¬ (126 < 1) by decide, show ¬ (127 < 1) by decide,
            show 66 - 1 = 65 by rfl, show 126 - 1 = 125 by rfl, show 127 - 1 = 126 by rfl,
            h126, h127, decide_true, Bool.true_and, ↓reduceIte, Bool.xor_false]
        · by_cases h3 : i = 3
          · subst h3
            simp only [x', x, hi', hi, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
              BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
              show (3 : Nat) < 64 by decide, show (2 : Nat) < 64 by decide,
              show 63 < 64 by decide, show 62 < 64 by decide, show ¬ (64 < 64) by decide,
              show ¬ ((3 : Nat) < 1) by decide,
              show 64 + 3 = 67 by rfl, show 64 + 2 = 66 by rfl, show 64 + 63 = 127 by rfl,
              show 64 + 62 = 126 by rfl, show ¬ (67 < 1) by decide, show ¬ (127 < 1) by decide,
              show 67 - 1 = 66 by rfl, show 127 - 1 = 126 by rfl,
              h126, h127, decide_true, decide_false, Bool.true_and, Bool.false_and, ↓reduceIte,
              Bool.xor_false]
          · have hGe4 : 4 ≤ i := by omega
            have hA : ¬ (60 + i < 64) := by omega
            have hB : ¬ (61 + i < 64) := by omega
            have hC : ¬ (60 + (i - 1) < 64) := by omega
            have hD : ¬ (61 + (i - 1) < 64) := by omega
            have hE : i - 1 < 64 := by omega
            have hF : ¬ (64 + i < 1) := by omega
            have hG : 64 + i - 1 = 64 + (i - 1) := by omega
            simp only [x', x, hi', hi, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
              BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
              hiLt, hGe1, hA, hB, hC, hD, hE, hF, hG,
              decide_true, decide_false, Bool.true_and, Bool.false_and, ↓reduceIte, Bool.xor_false]
  change gf64Reduce lo' hi' = GF2_64.mulX (gf64Reduce lo hi)
  unfold gf64Reduce GF2_64.mulX
  dsimp only
  change lo' ^^^ x' ^^^ (x' <<< 1) ^^^ (x' <<< 3) ^^^ (x' <<< 4) =
    if (gf64Reduce lo hi).msb = true then (lo ^^^ x ^^^ (x <<< 1) ^^^ (x <<< 3) ^^^ (x <<< 4)) <<< 1 ^^^ GF2_64.polyRed
    else (lo ^^^ x ^^^ (x <<< 1) ^^^ (x <<< 3) ^^^ (x <<< 4)) <<< 1
  have hSh : ∀ (v : BitVec 64) (k : Nat), (v <<< 1) <<< k = (v <<< k) <<< 1 := by
    intro v k; apply BitVec.eq_of_getLsbD_eq; intro i hiLt
    simp only [BitVec.getLsbD_shiftLeft, hiLt, decide_true, Bool.true_and]
    by_cases hk : i < k <;> by_cases h1 : i < 1 <;> simp [hk, h1]
    · by_cases h2 : i - k < 1
      · have : i - 1 < k := by omega
        simp [h2, this]
      · have : ¬ (i - 1 < k) := by omega
        have hEq : i - k - 1 = i - 1 - k := by omega
        simp [h2, this, show i - k < 64 by omega, show i - 1 < 64 by omega, hEq]
  have hRedPoly : (1#64 : BitVec 64) ^^^ (1#64 <<< 1) ^^^ (1#64 <<< 3) ^^^ (1#64 <<< 4) = GF2_64.polyRed := by
    decide
  rw [hLo', hX']
  cases (gf64Reduce lo hi).msb
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.xor_zero,
      bv64_shiftLeft_xor, hSh x 1, hSh x 3, hSh x 4]
  · simp only [↓reduceIte, bv64_shiftLeft_xor, hSh x 1, hSh x 3, hSh x 4]
    rw [bv64_xor_interchange (lo <<< 1) (x <<< 1) 1#64 ((x <<< 1) <<< 1)]
    -- Simplify using bitwise `eq_of_getLsbD_eq` via `hRedPoly`:
    have hDist :
        lo <<< 1 ^^^ (x <<< 1 ^^^ 1#64) ^^^ ((x <<< 1) <<< 1 ^^^ 1#64 <<< 1) ^^^
          ((x <<< 3) <<< 1 ^^^ 1#64 <<< 3) ^^^ ((x <<< 4) <<< 1 ^^^ 1#64 <<< 4) =
        (lo <<< 1 ^^^ x <<< 1 ^^^ (x <<< 1) <<< 1 ^^^ (x <<< 3) <<< 1 ^^^ (x <<< 4) <<< 1) ^^^
          (1#64 ^^^ (1#64 <<< 1) ^^^ (1#64 <<< 3) ^^^ (1#64 <<< 4)) := by
      rw [← BitVec.xor_assoc (lo <<< 1) (x <<< 1) 1#64,
          bv64_xor_interchange (lo <<< 1 ^^^ x <<< 1) 1#64 ((x <<< 1) <<< 1) (1#64 <<< 1),
          bv64_xor_interchange (lo <<< 1 ^^^ x <<< 1 ^^^ (x <<< 1) <<< 1) (1#64 ^^^ 1#64 <<< 1)
            ((x <<< 3) <<< 1) (1#64 <<< 3),
          bv64_xor_interchange (lo <<< 1 ^^^ x <<< 1 ^^^ (x <<< 1) <<< 1 ^^^ (x <<< 3) <<< 1)
            (1#64 ^^^ 1#64 <<< 1 ^^^ 1#64 <<< 3) ((x <<< 4) <<< 1) (1#64 <<< 4)]
    rw [← bv64_xor_interchange (lo <<< 1) (x <<< 1) 1#64 ((x <<< 1) <<< 1)]
    rw [hDist, hRedPoly]

private theorem gf64Reduce128_clmul128Aux :
    (k : Nat) → (a : BitVec 64) → (b : BitVec 128) →
    (∀ j, 128 - k ≤ j → b.getLsbD j = false) →
    gf64Reduce128 (clmul128Aux k a b) = GF2_64.mulAux k a (gf64Reduce128 b)
  | 0, _, _, _ => gf64Reduce128_zero
  | 1, a, b, _ => by
    simp only [clmul128Aux, GF2_64.mulAux, BitVec.xor_zero]
    cases a.getLsbD 0
    · exact gf64Reduce128_zero
    · simp only [↓reduceIte, BitVec.xor_zero]
  | k + 2, a, b, hHi => by
    have h126 : b.getLsbD 126 = false := hHi 126 (by omega)
    have h127 : b.getLsbD 127 = false := hHi 127 (by omega)
    have hShift : ∀ j, 128 - (k + 1) ≤ j → (b <<< 1).getLsbD j = false := by
      intro j hj
      simp only [BitVec.getLsbD_shiftLeft]
      by_cases hlt128 : j < 128
      · have hNe0 : ¬ (j < 1) := by omega
        simp only [hlt128, decide_true, Bool.true_and, hNe0, ↓reduceIte]
        exact hHi (j - 1) (by omega)
      · simp [hlt128]
    have ih := gf64Reduce128_clmul128Aux (k + 1) (a >>> 1) (b <<< 1) hShift
    rw [gf64Reduce128_shiftLeft1 b h126 h127] at ih
    simp only [clmul128Aux, GF2_64.mulAux]
    cases a.getLsbD 0
    · simpa only [Bool.false_eq_true, ↓reduceIte] using ih
    · simp only [↓reduceIte, gf64Reduce128_xor, ih]

/-- **Carryless Multiply + 5-Shift `0x1b` Reduction Equivalence (`gf64Reduce_clmul_eq_GF2_64_mul`):**
For ALL `a b : UInt64`, hardware `VPCLMULQDQ` (`clmulLo64`, `clmulHi64`) followed by the exact
5-shift `0x1b` reduction equals `Aurora.Core.Syntax.GF2_64.mul ⟨a.toBitVec⟩ ⟨b.toBitVec⟩`. -/
theorem gf64Reduce_clmul_eq_GF2_64_mul (a b : UInt64) :
    UInt64.ofBitVec (gf64Reduce (clmulLo64 a b).toBitVec (clmulHi64 a b).toBitVec) =
      UInt64.ofBitVec (Aurora.Core.Syntax.GF2_64.mul ⟨a.toBitVec⟩ ⟨b.toBitVec⟩).val := by
  congr 1
  change gf64Reduce128 (clmul128 a.toBitVec b.toBitVec) =
    GF2_64.mulAux 64 a.toBitVec b.toBitVec
  unfold clmul128
  have hHi : ∀ j, 128 - 64 ≤ j → (b.toBitVec.setWidth 128).getLsbD j = false := by
    intro j hj
    simp [BitVec.getLsbD_setWidth, show ¬ (j < 64) by omega]
  rw [gf64Reduce128_clmul128Aux 64 a.toBitVec (b.toBitVec.setWidth 128) hHi]
  rw [gf64Reduce128_setWidth]

/-! ### 5.1 Single-Step Traced Execution Combinator & Concrete 26-Step Proof for `gf64VpclmulCode` -/

private theorem runTracedSteps_one (code : ByteArray) (s s' : X86MachineState)
    (ins : X86Instr) (len : Nat) (obs : IsaStepObs Nat)
    (hDec : decodeX86At code s.rip = some (ins, len))
    (hStep : stepX86State s ins len = .next s')
    (hObs : (evalStepRegion (x86InstrSem (ins, len)) (encodeX86State s)).2 = obs)
    {k : Nat} {sF : X86MachineState} {tr : List (IsaStepObs Nat)}
    (hRest : runTracedSteps (x86ElfTable code) k s' = some (sF, tr)) :
    runTracedSteps (x86ElfTable code) (k + 1) s = some (sF, obs :: tr) := by
  unfold runTracedSteps
  have hF : (x86CodeMachine code).fetch s = some (ins, len) := hDec
  have hS : (x86CodeMachine code).step s = .next s' := by
    change (match decodeX86At code s.rip with
      | none => .fault 99
      | some (i, l) => stepX86State s i l) = .next s'
    rw [hDec]
    exact hStep
  rw [hF, hS]
  dsimp only [x86ElfTable]
  rw [hObs, hRest]

/-- Public deterministic `IsaStepObs` schedule for `"aurora_gf64_vpclmul_x86_64"` (depends ONLY on
public stack pointer `rsp0`, completely independent of secret `(a, b)`!). -/
@[expose] def gf64VpclmulSchedule (rsp0 : UInt64) : List (IsaStepObs Nat) :=
  [0, 5, 10, 16, 21, 26, 31, 35, 39, 44, 49, 54, 58, 62, 66, 70,
   75, 78, 81, 84, 87, 90, 93, 96, 99].map IsaStepObs.silent ++
  [{ pc := 102, memAccesses := [(rsp0.toNat, 8)], isDoitSafe := true, specCapSafe := true, committedCells := 0 }]

private theorem gf64VpclmulSchedule_clean (rsp0 : UInt64) :
    AllObsClean (gf64VpclmulSchedule rsp0) = true := rfl

private theorem gf64VpclmulSchedule_accesses (rsp0 : UInt64) :
    totalObsAccesses (gf64VpclmulSchedule rsp0) = 1 := rfl

private theorem gf64VpclmulSchedule_commits (rsp0 : UInt64) :
    totalObsCommits (gf64VpclmulSchedule rsp0) = 0 := rfl

-- Kernel-checked per-offset decode facts for all 26 instructions of `gf64VpclmulCode` (103 B).
private theorem gf64_d0  : decodeX86At gf64VpclmulCode 0   = some (.vmovqGprToXmm 0 7, 5) := rfl
private theorem gf64_d1  : decodeX86At gf64VpclmulCode 5   = some (.vmovqGprToXmm 1 6, 5) := rfl
private theorem gf64_d2  : decodeX86At gf64VpclmulCode 10  = some (.vpclmulqdq false 0 0 1 0, 6) := rfl
private theorem gf64_d3  : decodeX86At gf64VpclmulCode 16  = some (.vpsrldq false 1 0 8, 5) := rfl
private theorem gf64_d4  : decodeX86At gf64VpclmulCode 21  = some (.vpsrlq false 2 1 60, 5) := rfl
private theorem gf64_d5  : decodeX86At gf64VpclmulCode 26  = some (.vpsrlq false 3 1 61, 5) := rfl
private theorem gf64_d6  : decodeX86At gf64VpclmulCode 31  = some (.vpxor false 1 1 2, 4) := rfl
private theorem gf64_d7  : decodeX86At gf64VpclmulCode 35  = some (.vpxor false 1 1 3, 4) := rfl
private theorem gf64_d8  : decodeX86At gf64VpclmulCode 39  = some (.vpsllq false 2 1 1, 5) := rfl
private theorem gf64_d9  : decodeX86At gf64VpclmulCode 44  = some (.vpsllq false 3 1 3, 5) := rfl
private theorem gf64_d10 : decodeX86At gf64VpclmulCode 49  = some (.vpsllq false 4 1 4, 5) := rfl
private theorem gf64_d11 : decodeX86At gf64VpclmulCode 54  = some (.vpxor false 0 0 1, 4) := rfl
private theorem gf64_d12 : decodeX86At gf64VpclmulCode 58  = some (.vpxor false 0 0 2, 4) := rfl
private theorem gf64_d13 : decodeX86At gf64VpclmulCode 62  = some (.vpxor false 0 0 3, 4) := rfl
private theorem gf64_d14 : decodeX86At gf64VpclmulCode 66  = some (.vpxor false 0 0 4, 4) := rfl
private theorem gf64_d15 : decodeX86At gf64VpclmulCode 70  = some (.vmovqXmmToGpr 0 0, 5) := rfl
private theorem gf64_d16 : decodeX86At gf64VpclmulCode 75  = some (.xorRR 7 7, 3) := rfl
private theorem gf64_d17 : decodeX86At gf64VpclmulCode 78  = some (.xorRR 6 6, 3) := rfl
private theorem gf64_d18 : decodeX86At gf64VpclmulCode 81  = some (.xorRR 2 2, 3) := rfl
private theorem gf64_d19 : decodeX86At gf64VpclmulCode 84  = some (.xorRR 1 1, 3) := rfl
private theorem gf64_d20 : decodeX86At gf64VpclmulCode 87  = some (.xorRR 8 8, 3) := rfl
private theorem gf64_d21 : decodeX86At gf64VpclmulCode 90  = some (.xorRR 9 9, 3) := rfl
private theorem gf64_d22 : decodeX86At gf64VpclmulCode 93  = some (.xorRR 10 10, 3) := rfl
private theorem gf64_d23 : decodeX86At gf64VpclmulCode 96  = some (.xorRR 11 11, 3) := rfl
private theorem gf64_d24 : decodeX86At gf64VpclmulCode 99  = some (.vzeroall, 3) := rfl
private theorem gf64_d25 : decodeX86At gf64VpclmulCode 102 = some (.ret, 1) := rfl

private theorem obs_vmovqGprToXmm (s : X86MachineState) (d src : Fin 16) (len : Nat) (hM : 1 ≤ s.meter) :
    (evalStepRegion (x86InstrSem (.vmovqGprToXmm d src, len)) (encodeX86State s)).2 = IsaStepObs.silent s.rip := by
  have hB : decide (1 ≤ s.meter) = true := decide_eq_true hM
  simp [x86InstrSem, evalStepRegion, evalStepRegionAux, evalCommitStores, hB, termDoitSafe,
    x86ElfSig, nextRipTerm, encodeX86State, IsaStepObs.silent, prependRev]

private theorem obs_vmovqXmmToGpr (s : X86MachineState) (d src : Fin 16) (len : Nat) (hM : 1 ≤ s.meter) :
    (evalStepRegion (x86InstrSem (.vmovqXmmToGpr d src, len)) (encodeX86State s)).2 = IsaStepObs.silent s.rip := by
  have hB : decide (1 ≤ s.meter) = true := decide_eq_true hM
  simp [x86InstrSem, evalStepRegion, evalStepRegionAux, evalCommitStores, hB, termDoitSafe,
    x86ElfSig, nextRipTerm, encodeX86State, IsaStepObs.silent, prependRev]

private theorem obs_vpclmulqdq (s : X86MachineState) (is256 : Bool) (d s1 s2 : Fin 16)
    (imm8 : UInt8) (len : Nat) (hM : 1 ≤ s.meter) :
    (evalStepRegion (x86InstrSem (.vpclmulqdq is256 d s1 s2 imm8, len)) (encodeX86State s)).2 =
      IsaStepObs.silent s.rip := by
  have hB : decide (1 ≤ s.meter) = true := decide_eq_true hM
  cases is256 <;> cases ((imm8 &&& 0x01) == 0) <;> cases ((imm8 &&& 0x10) == 0) <;>
    simp [x86InstrSem, evalStepRegion, evalStepRegionAux, evalCommitStores, hB, termDoitSafe,
      x86ElfSig, nextRipTerm, encodeX86State, IsaStepObs.silent, prependRev]

private theorem obs_vpsrldq (s : X86MachineState) (is256 : Bool) (d src : Fin 16)
    (imm8 : UInt8) (len : Nat) (hM : 1 ≤ s.meter) :
    (evalStepRegion (x86InstrSem (.vpsrldq is256 d src imm8, len)) (encodeX86State s)).2 =
      IsaStepObs.silent s.rip := by
  have hB : decide (1 ≤ s.meter) = true := decide_eq_true hM
  cases is256 <;>
    simp [x86InstrSem, evalStepRegion, evalStepRegionAux, evalCommitStores, hB, termDoitSafe,
      x86ElfSig, nextRipTerm, encodeX86State, IsaStepObs.silent, prependRev]

private theorem obs_vpsrlq (s : X86MachineState) (is256 : Bool) (d src : Fin 16)
    (imm8 : UInt8) (len : Nat) (hM : 1 ≤ s.meter) :
    (evalStepRegion (x86InstrSem (.vpsrlq is256 d src imm8, len)) (encodeX86State s)).2 =
      IsaStepObs.silent s.rip := by
  have hB : decide (1 ≤ s.meter) = true := decide_eq_true hM
  cases is256 <;>
    simp [x86InstrSem, evalStepRegion, evalStepRegionAux, evalCommitStores, hB, termDoitSafe,
      x86ElfSig, nextRipTerm, encodeX86State, IsaStepObs.silent, prependRev]

private theorem obs_vpsllq (s : X86MachineState) (is256 : Bool) (d src : Fin 16)
    (imm8 : UInt8) (len : Nat) (hM : 1 ≤ s.meter) :
    (evalStepRegion (x86InstrSem (.vpsllq is256 d src imm8, len)) (encodeX86State s)).2 =
      IsaStepObs.silent s.rip := by
  have hB : decide (1 ≤ s.meter) = true := decide_eq_true hM
  cases is256 <;>
    simp [x86InstrSem, evalStepRegion, evalStepRegionAux, evalCommitStores, hB, termDoitSafe,
      x86ElfSig, nextRipTerm, encodeX86State, IsaStepObs.silent, prependRev]

private theorem obs_vpxor (s : X86MachineState) (is256 : Bool) (d s1 s2 : Fin 16)
    (len : Nat) (hM : 1 ≤ s.meter) :
    (evalStepRegion (x86InstrSem (.vpxor is256 d s1 s2, len)) (encodeX86State s)).2 =
      IsaStepObs.silent s.rip := by
  have hB : decide (1 ≤ s.meter) = true := decide_eq_true hM
  cases is256 <;>
    simp [x86InstrSem, evalStepRegion, evalStepRegionAux, evalCommitStores, hB, termDoitSafe,
      x86ElfSig, nextRipTerm, encodeX86State, IsaStepObs.silent, prependRev]

private theorem obs_xorRR (s : X86MachineState) (d src : Fin 16) (len : Nat) (hM : 1 ≤ s.meter) :
    (evalStepRegion (x86InstrSem (.xorRR d src, len)) (encodeX86State s)).2 = IsaStepObs.silent s.rip := by
  have hB : decide (1 ≤ s.meter) = true := decide_eq_true hM
  simp [x86InstrSem, evalStepRegion, evalStepRegionAux, evalCommitStores, hB, termDoitSafe,
    x86ElfSig, nextRipTerm, encodeX86State, IsaStepObs.silent, prependRev]

private theorem obs_vzeroall (s : X86MachineState) (len : Nat) (hM : 1 ≤ s.meter) :
    (evalStepRegion (x86InstrSem (.vzeroall, len)) (encodeX86State s)).2 = IsaStepObs.silent s.rip := by
  have hB : decide (1 ≤ s.meter) = true := decide_eq_true hM
  have hAll : vzeroallWrites.all (fun p => termDoitSafe p.2) = true := rfl
  simp [x86InstrSem, evalStepRegion, evalStepRegionAux, evalCommitStores, hB, hAll, termDoitSafe,
    x86ElfSig, nextRipTerm, encodeX86State, IsaStepObs.silent, prependRev]

private theorem obs_ret (s : X86MachineState) (len : Nat) (hM : 1 ≤ s.meter) :
    (evalStepRegion (x86InstrSem (.ret, len)) (encodeX86State s)).2 =
      { pc := s.rip, memAccesses := [((s.gpr 4).toNat, 8)],
        isDoitSafe := true, specCapSafe := true, committedCells := 0 } := by
  have hB : decide (1 ≤ s.meter) = true := decide_eq_true hM
  simp [x86InstrSem, evalStepRegion, evalStepRegionAux, evalCommitStores, hB, termDoitSafe,
    x86ElfSig, encodeX86State, polarityCommitCost, prependRev]

private theorem u64_xor_self_zero (x : UInt64) : x ^^^ x = 0 := by
  apply UInt64.eq_of_toBitVec_eq
  exact BitVec.xor_self x.toBitVec

private theorem u64_gf64Reduce_eq (lo hi : UInt64) :
    let x := (hi ^^^ vshr64 60 hi) ^^^ vshr64 61 hi
    (((lo ^^^ x) ^^^ vshl64 1 x) ^^^ vshl64 3 x) ^^^ vshl64 4 x =
      UInt64.ofBitVec (gf64Reduce lo.toBitVec hi.toBitVec) := by
  dsimp only [vshr64, vshl64, gf64Reduce]
  apply UInt64.eq_of_toBitVec_eq
  rfl

/-- Epilogue helper: executing the 10-instruction scratch-wipe + `vzeroall` + `ret` epilogue
starting at offset `baseOff` leaves `rax`, callee-saved GPRs, and `mem` untouched, zeroes all
volatile GPRs `rdi..r11` and all `ymm0..ymm15`, pops `rsp += 8`, and jumps to `readMem64 mem rsp`. -/
private theorem run_wipe_epilogue (code : ByteArray) (baseOff : Nat) (s : X86MachineState)
    (hRip : s.rip = baseOff) (hM : 10 ≤ s.meter)
    (h0 : decodeX86At code baseOff = some (.xorRR 7 7, 3))
    (h1 : decodeX86At code (baseOff + 3) = some (.xorRR 6 6, 3))
    (h2 : decodeX86At code (baseOff + 6) = some (.xorRR 2 2, 3))
    (h3 : decodeX86At code (baseOff + 9) = some (.xorRR 1 1, 3))
    (h4 : decodeX86At code (baseOff + 12) = some (.xorRR 8 8, 3))
    (h5 : decodeX86At code (baseOff + 15) = some (.xorRR 9 9, 3))
    (h6 : decodeX86At code (baseOff + 18) = some (.xorRR 10 10, 3))
    (h7 : decodeX86At code (baseOff + 21) = some (.xorRR 11 11, 3))
    (h8 : decodeX86At code (baseOff + 24) = some (.vzeroall, 3))
    (h9 : decodeX86At code (baseOff + 27) = some (.ret, 1))
    (hBaseBnd : baseOff + 28 < 2 ^ 64) :
    let gprWiped :=
      setFin16 (setFin16 (setFin16 (setFin16 (setFin16 (setFin16 (setFin16 (setFin16 (setFin16 s.gpr
        7 0) 6 0) 2 0) 1 0) 8 0) 9 0) 10 0) 11 0) 4 (s.gpr 4 + 8)
    let sEnd : X86MachineState := {
      gpr    := gprWiped
      ymm    := fun _ => Ymm256.zero
      cf     := false
      ofFlag := false
      zf     := true
      mem    := s.mem
      rip    := (readMem64 s.mem (UInt64.ofNat (s.gpr 4).toNat)).toNat
      halted := true
      meter  := s.meter - 10
    }
    let tr : List (IsaStepObs Nat) :=
      [baseOff, baseOff + 3, baseOff + 6, baseOff + 9, baseOff + 12,
       baseOff + 15, baseOff + 18, baseOff + 21, baseOff + 24].map IsaStepObs.silent ++
      [{ pc := baseOff + 27, memAccesses := [((s.gpr 4).toNat, 8)],
         isDoitSafe := true, specCapSafe := true, committedCells := 0 }]
    runTracedSteps (x86ElfTable code) 10 s = some (sEnd, tr) := by
  have hAdd (k : Nat) (hk : k ≤ 28) :
      (UInt64.ofNat (baseOff + k) + UInt64.ofNat 3).toNat = baseOff + k + 3 := by
    have hLt : baseOff + k + 3 < 2 ^ 64 := by omega
    have hEq : UInt64.ofNat (baseOff + k) + UInt64.ofNat 3 = UInt64.ofNat (baseOff + k + 3) := by
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change ((baseOff + k) % 2 ^ 64 + 3 % 2 ^ 64) % 2 ^ 64 = (baseOff + k + 3) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by decide), Nat.mod_eq_of_lt hLt]
    rw [hEq]
    change (baseOff + k + 3) % 2 ^ 64 = baseOff + k + 3
    exact Nat.mod_eq_of_lt hLt
  rcases s with ⟨gpr, ymm, cf, ofF, zf, mem, rip, halted, meter⟩
  dsimp only at hRip hM ⊢
  subst hRip
  have hm0 : decide (1 ≤ meter) = true := decide_eq_true (by omega)
  have hm1 : decide (1 ≤ meter - 1) = true := decide_eq_true (by omega)
  have hm2 : decide (1 ≤ meter - 2) = true := decide_eq_true (by omega)
  have hm3 : decide (1 ≤ meter - 3) = true := decide_eq_true (by omega)
  have hm4 : decide (1 ≤ meter - 4) = true := decide_eq_true (by omega)
  have hm5 : decide (1 ≤ meter - 5) = true := decide_eq_true (by omega)
  have hm6 : decide (1 ≤ meter - 6) = true := decide_eq_true (by omega)
  have hm7 : decide (1 ≤ meter - 7) = true := decide_eq_true (by omega)
  have hm8 : decide (1 ≤ meter - 8) = true := decide_eq_true (by omega)
  have hm9 : decide (1 ≤ meter - 9) = true := decide_eq_true (by omega)
  apply runTracedSteps_one code _ _ (.xorRR 7 7) 3 _ h0
  · simp [stepX86State, hm0, u64_xor_self_zero, hAdd 0 (by decide)]
  · exact obs_xorRR _ 7 7 3 (by omega)
  apply runTracedSteps_one code _ _ (.xorRR 6 6) 3 _ h1
  · simp [stepX86State, hm1, u64_xor_self_zero, hAdd 3 (by decide), Nat.sub_sub]
  · exact obs_xorRR _ 6 6 3 (by omega)
  apply runTracedSteps_one code _ _ (.xorRR 2 2) 3 _ h2
  · simp [stepX86State, hm2, u64_xor_self_zero, hAdd 6 (by decide), Nat.sub_sub]
  · exact obs_xorRR _ 2 2 3 (by omega)
  apply runTracedSteps_one code _ _ (.xorRR 1 1) 3 _ h3
  · simp [stepX86State, hm3, u64_xor_self_zero, hAdd 9 (by decide), Nat.sub_sub]
  · exact obs_xorRR _ 1 1 3 (by omega)
  apply runTracedSteps_one code _ _ (.xorRR 8 8) 3 _ h4
  · simp [stepX86State, hm4, u64_xor_self_zero, hAdd 12 (by decide), Nat.sub_sub]
  · exact obs_xorRR _ 8 8 3 (by omega)
  apply runTracedSteps_one code _ _ (.xorRR 9 9) 3 _ h5
  · simp [stepX86State, hm5, u64_xor_self_zero, hAdd 15 (by decide), Nat.sub_sub]
  · exact obs_xorRR _ 9 9 3 (by omega)
  apply runTracedSteps_one code _ _ (.xorRR 10 10) 3 _ h6
  · simp [stepX86State, hm6, u64_xor_self_zero, hAdd 18 (by decide), Nat.sub_sub]
  · exact obs_xorRR _ 10 10 3 (by omega)
  apply runTracedSteps_one code _ _ (.xorRR 11 11) 3 _ h7
  · simp [stepX86State, hm7, u64_xor_self_zero, hAdd 21 (by decide), Nat.sub_sub]
  · exact obs_xorRR _ 11 11 3 (by omega)
  apply runTracedSteps_one code _ _ .vzeroall 3 _ h8
  · simp [stepX86State, hm8, hAdd 24 (by decide), Nat.sub_sub]
  · exact obs_vzeroall _ 3 (by omega)
  apply runTracedSteps_one code _ _ .ret 1 _ h9
  · simp only [stepX86State, hm9, ↓reduceIte, Nat.sub_sub]; rfl
  · exact obs_ret _ 1 (by omega)
  rfl

/-- **Full 26-Step Functional Equivalence of Sliced `"aurora_gf64_vpclmul_x86_64"` Bytes:**
Executing the 103-byte `.text` slice from `rip = 0` for 26 steps halts via `RET` at the caller's
return address `[rsp]` with `rax = (GF2_64.mul ⟨rdi⟩ ⟨rsi⟩).val.toUInt64`, identical public
`IsaStepObs` trace `gf64VpclmulSchedule rsp`, preserved callee-saved GPRs & memory, and wiped
volatile GPRs + `ymm0..ymm15`. -/
theorem gf64Vpclmul_runTracedSteps (s : X86MachineState)
    (hRip : s.rip = 0) (hMeter : 26 ≤ s.meter) :
    ∃ sEnd : X86MachineState,
      runTracedSteps (x86ElfTable gf64VpclmulSliced.bytes) 26 s =
        some (sEnd, gf64VpclmulSchedule (s.gpr 4)) ∧
      sEnd.halted = true ∧
      sEnd.rip = (readMem64 s.mem (UInt64.ofNat (s.gpr 4).toNat)).toNat ∧
      sEnd.gpr 0 = UInt64.ofBitVec (Aurora.Core.Syntax.GF2_64.mul ⟨(s.gpr 7).toBitVec⟩ ⟨(s.gpr 6).toBitVec⟩).val ∧
      sEnd.gpr 4 = s.gpr 4 + 8 ∧
      sEnd.mem = s.mem ∧
      (∀ r, r ∈ sysvAmd64Cc.calleeSaved → (encodeX86State sEnd).regs r = (encodeX86State s).regs r) ∧
      (∀ r, r ∈ sysvAmd64Cc.scratchZero → (encodeX86State sEnd).regs r = 0) := by
  change ∃ sEnd, runTracedSteps (x86ElfTable gf64VpclmulCode) 26 s = _ ∧ _
  rcases s with ⟨gpr, ymm, cf, ofF, zf, mem, rip, halted, meter⟩
  dsimp only at hRip hMeter ⊢
  subst hRip
  have hm : ∀ j, j < 26 → decide (1 ≤ meter - j) = true := fun j hj => decide_eq_true (by omega)
  let a := gpr 7
  let b := gpr 6
  let res := UInt64.ofBitVec (Aurora.Core.Syntax.GF2_64.mul ⟨a.toBitVec⟩ ⟨b.toBitVec⟩).val
  let gprWiped :=
    setFin16 (setFin16 (setFin16 (setFin16 (setFin16 (setFin16 (setFin16 (setFin16 (setFin16
      (setFin16 gpr 0 res)
      7 0) 6 0) 2 0) 1 0) 8 0) 9 0) 10 0) 11 0) 4 (gpr 4 + 8)
  let sEnd : X86MachineState := {
    gpr    := gprWiped
    ymm    := fun _ => Ymm256.zero
    cf     := false
    ofFlag := false
    zf     := true
    mem    := mem
    rip    := (readMem64 mem (UInt64.ofNat (gpr 4).toNat)).toNat
    halted := true
    meter  := meter - 26
  }
  refine ⟨sEnd, ?_, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · -- Execute all 16 SIMD/ALU steps followed directly by the 10-step wipe+`vzeroall`+`ret` epilogue.
    have hResEq :
        let lo := clmulLo64 a b
        let hi := clmulHi64 a b
        let x := (hi ^^^ vshr64 60 hi) ^^^ vshr64 61 hi
        (((lo ^^^ x) ^^^ vshl64 1 x) ^^^ vshl64 3 x) ^^^ vshl64 4 x = res := by
      rw [u64_gf64Reduce_eq]
      exact gf64Reduce_clmul_eq_GF2_64_mul a b
    apply runTracedSteps_one gf64VpclmulCode _ _ (.vmovqGprToXmm 0 7) 5 _ gf64_d0
    · simp only [stepX86State, hm 0 (by decide), ↓reduceIte]; rfl
    · exact obs_vmovqGprToXmm _ 0 7 5 (by omega)
    apply runTracedSteps_one gf64VpclmulCode _ _ (.vmovqGprToXmm 1 6) 5 _ gf64_d1
    · simp only [stepX86State, hm 1 (by decide), ↓reduceIte, Nat.sub_sub]; rfl
    · exact obs_vmovqGprToXmm _ 1 6 5 (by omega)
    apply runTracedSteps_one gf64VpclmulCode _ _ (.vpclmulqdq false 0 0 1 0) 6 _ gf64_d2
    · simp only [stepX86State, hm 2 (by decide), ↓reduceIte, Nat.sub_sub]; rfl
    · exact obs_vpclmulqdq _ false 0 0 1 0 6 (by omega)
    apply runTracedSteps_one gf64VpclmulCode _ _ (.vpsrldq false 1 0 8) 5 _ gf64_d3
    · simp only [stepX86State, hm 3 (by decide), ↓reduceIte, Nat.sub_sub]; rfl
    · exact obs_vpsrldq _ false 1 0 8 5 (by omega)
    apply runTracedSteps_one gf64VpclmulCode _ _ (.vpsrlq false 2 1 60) 5 _ gf64_d4
    · simp only [stepX86State, hm 4 (by decide), ↓reduceIte, Nat.sub_sub]; rfl
    · exact obs_vpsrlq _ false 2 1 60 5 (by omega)
    apply runTracedSteps_one gf64VpclmulCode _ _ (.vpsrlq false 3 1 61) 5 _ gf64_d5
    · simp only [stepX86State, hm 5 (by decide), ↓reduceIte, Nat.sub_sub]; rfl
    · exact obs_vpsrlq _ false 3 1 61 5 (by omega)
    apply runTracedSteps_one gf64VpclmulCode _ _ (.vpxor false 1 1 2) 4 _ gf64_d6
    · simp only [stepX86State, hm 6 (by decide), ↓reduceIte, Nat.sub_sub]; rfl
    · exact obs_vpxor _ false 1 1 2 4 (by omega)
    apply runTracedSteps_one gf64VpclmulCode _ _ (.vpxor false 1 1 3) 4 _ gf64_d7
    · simp only [stepX86State, hm 7 (by decide), ↓reduceIte, Nat.sub_sub]; rfl
    · exact obs_vpxor _ false 1 1 3 4 (by omega)
    apply runTracedSteps_one gf64VpclmulCode _ _ (.vpsllq false 2 1 1) 5 _ gf64_d8
    · simp only [stepX86State, hm 8 (by decide), ↓reduceIte, Nat.sub_sub]; rfl
    · exact obs_vpsllq _ false 2 1 1 5 (by omega)
    apply runTracedSteps_one gf64VpclmulCode _ _ (.vpsllq false 3 1 3) 5 _ gf64_d9
    · simp only [stepX86State, hm 9 (by decide), ↓reduceIte, Nat.sub_sub]; rfl
    · exact obs_vpsllq _ false 3 1 3 5 (by omega)
    apply runTracedSteps_one gf64VpclmulCode _ _ (.vpsllq false 4 1 4) 5 _ gf64_d10
    · simp only [stepX86State, hm 10 (by decide), ↓reduceIte, Nat.sub_sub]; rfl
    · exact obs_vpsllq _ false 4 1 4 5 (by omega)
    apply runTracedSteps_one gf64VpclmulCode _ _ (.vpxor false 0 0 1) 4 _ gf64_d11
    · simp only [stepX86State, hm 11 (by decide), ↓reduceIte, Nat.sub_sub]; rfl
    · exact obs_vpxor _ false 0 0 1 4 (by omega)
    apply runTracedSteps_one gf64VpclmulCode _ _ (.vpxor false 0 0 2) 4 _ gf64_d12
    · simp only [stepX86State, hm 12 (by decide), ↓reduceIte, Nat.sub_sub]; rfl
    · exact obs_vpxor _ false 0 0 2 4 (by omega)
    apply runTracedSteps_one gf64VpclmulCode _ _ (.vpxor false 0 0 3) 4 _ gf64_d13
    · simp only [stepX86State, hm 13 (by decide), ↓reduceIte, Nat.sub_sub]; rfl
    · exact obs_vpxor _ false 0 0 3 4 (by omega)
    apply runTracedSteps_one gf64VpclmulCode _ _ (.vpxor false 0 0 4) 4 _ gf64_d14
    · simp only [stepX86State, hm 14 (by decide), ↓reduceIte, Nat.sub_sub]; rfl
    · exact obs_vpxor _ false 0 0 4 4 (by omega)
    apply runTracedSteps_one gf64VpclmulCode _ _ (.vmovqXmmToGpr 0 0) 5 _ gf64_d15
    · simp only [stepX86State, hm 15 (by decide), ↓reduceIte, Nat.sub_sub]; rfl
    · exact obs_vmovqXmmToGpr _ 0 0 5 (by omega)
    -- Apply the generic 10-step wipe + `vzeroall` + `ret` epilogue (which discards intermediate `ymm`!).
    have hEpi := run_wipe_epilogue gf64VpclmulCode 75 _ rfl (by omega)
      gf64_d16 gf64_d17 gf64_d18 gf64_d19 gf64_d20 gf64_d21 gf64_d22 gf64_d23 gf64_d24 gf64_d25
      (by decide)
    dsimp only [setFin16, shrdqLo64, Nat.sub_sub] at hEpi ⊢
    rw [show (16 + 10 : Nat) = 26 by rfl] at hEpi
    have hRaxVal :
        (((clmulLo64 a b ^^^ ((clmulHi64 a b ^^^ vshr64 60 (clmulHi64 a b)) ^^^ vshr64 61 (clmulHi64 a b))) ^^^
          vshl64 1 ((clmulHi64 a b ^^^ vshr64 60 (clmulHi64 a b)) ^^^ vshr64 61 (clmulHi64 a b))) ^^^
          vshl64 3 ((clmulHi64 a b ^^^ vshr64 60 (clmulHi64 a b)) ^^^ vshr64 61 (clmulHi64 a b))) ^^^
          vshl64 4 ((clmulHi64 a b ^^^ vshr64 60 (clmulHi64 a b)) ^^^ vshr64 61 (clmulHi64 a b)) = res :=
      hResEq
    simpa only [hRaxVal, sEnd, gprWiped, setFin16, a, b, res] using hEpi
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr; · rfl
    rcases List.mem_cons.mp hr with rfl | hr; · rfl
    rcases List.mem_cons.mp hr with rfl | hr; · rfl
    rcases List.mem_cons.mp hr with rfl | hr; · rfl
    rcases List.mem_cons.mp hr with rfl | hr; · rfl
    rcases List.mem_cons.mp hr with rfl | hr; · rfl
    cases hr
  · intro r hr
    rcases List.mem_append.mp hr with hGpr | hYmm
    · rcases List.mem_cons.mp hGpr with rfl | hGpr; · rfl
      rcases List.mem_cons.mp hGpr with rfl | hGpr; · rfl
      rcases List.mem_cons.mp hGpr with rfl | hGpr; · rfl
      rcases List.mem_cons.mp hGpr with rfl | hGpr; · rfl
      rcases List.mem_cons.mp hGpr with rfl | hGpr; · rfl
      rcases List.mem_cons.mp hGpr with rfl | hGpr; · rfl
      rcases List.mem_cons.mp hGpr with rfl | hGpr; · rfl
      rcases List.mem_cons.mp hGpr with rfl | hGpr; · rfl
      cases hGpr
    · rcases List.mem_flatMap.mp hYmm with ⟨i, _, hLane⟩
      rcases List.mem_map.mp hLane with ⟨l, _, rfl⟩
      rcases lane_cases l with rfl | rfl | rfl | rfl <;> rfl

/-- `@Hid` input semantic type for `"aurora_gf64_vpclmul_x86_64"`:
relates arbitrary distinct secret operands `(a₁, b₁)` and `(a₂, b₂)` in `(rdi, rsi)` sharing public
stack pointer `rsp0`, return address `exitPc` at `[rsp0]`, and sufficient meter `26 ≤ meter`. -/
@[expose] def gf64VpclmulInSpec (a₁ b₁ a₂ b₂ rsp0 : UInt64) (exitPc : Nat)
    (cellTag : ByteArray) : SemTypeSpec x86ElfSig.Val where
  fipGrade := .uniq
  secrecy  := .hid
  ViewRel  := fun Δ v₁ v₂ =>
    Δ = .exclLeaf (.anchoredCell cellTag) ∧
    26 ≤ v₁.meter ∧ 26 ≤ v₂.meter ∧
    v₁.regs (.gpr 7) = a₁ ∧ v₁.regs (.gpr 6) = b₁ ∧
    v₂.regs (.gpr 7) = a₂ ∧ v₂.regs (.gpr 6) = b₂ ∧
    v₁.regs (.gpr 4) = rsp0 ∧ v₂.regs (.gpr 4) = rsp0 ∧
    (readMem64 v₁.mem (UInt64.ofNat rsp0.toNat)).toNat = exitPc ∧
    (readMem64 v₂.mem (UInt64.ofNat rsp0.toNat)).toNat = exitPc
  closure_lock_sound := by
    rintro (h | h) <;> cases h

/-- `@Hid` output semantic type for `"aurora_gf64_vpclmul_x86_64"`:
certifies both executions halt with `rax = (GF2_64.mul ⟨aᵢ⟩ ⟨bᵢ⟩).val.toUInt64`, popped `rsp = rsp0 + 8`,
and `flagHalted = 1`. -/
@[expose] def gf64VpclmulOutSpec (a₁ b₁ a₂ b₂ rsp0 : UInt64) (cellTag : ByteArray) :
    SemTypeSpec x86ElfSig.Val where
  fipGrade := .uniq
  secrecy  := .hid
  ViewRel  := fun Δ v₁ v₂ =>
    Δ = .exclLeaf (.anchoredCell cellTag) ∧
    v₁.regs (.gpr 0) = UInt64.ofBitVec (Aurora.Core.Syntax.GF2_64.mul ⟨a₁.toBitVec⟩ ⟨b₁.toBitVec⟩).val ∧
    v₂.regs (.gpr 0) = UInt64.ofBitVec (Aurora.Core.Syntax.GF2_64.mul ⟨a₂.toBitVec⟩ ⟨b₂.toBitVec⟩).val ∧
    v₁.regs (.gpr 4) = rsp0 + 8 ∧ v₂.regs (.gpr 4) = rsp0 + 8 ∧
    v₁.regs .flagHalted = 1 ∧ v₂.regs .flagHalted = 1
  closure_lock_sound := by
    rintro (h | h) <;> cases h

/-- **ELF64 `VPCLMULQDQ` `GF(2^64)` Semantic Membership (`elf_x86_vpclmul_gf64_inhabits_semFn`):**
The real 103-byte `.text` slice of `"aurora_gf64_vpclmul_x86_64"` extracted from the 1464-byte
`verifiedCryptoElf64Image` inhabits **`Aurora.Link.InhabitsSemFn`** at `@Hid` secrecy under System-V
AMD64 ABI (`sysvAmd64Cc`), with `AllObsClean`, secret-independent `IsaStepObs` wire trace,
callee-saved + memory frame preservation, full volatile GPR + `VZEROALL` zeroization, and
`WcetBudget { maxSteps := 26, maxMemAccesses := 1, maxCoins := 0 }`. -/
theorem elf_x86_vpclmul_gf64_inhabits_semFn
    (a₁ b₁ a₂ b₂ rsp0 : UInt64) (exitPc : Nat) (cellTag : ByteArray) :
    InhabitsSemFn (x86ElfTable gf64VpclmulSliced.bytes) sysvAmd64Cc 0 exitPc
      True
      (gf64VpclmulInSpec a₁ b₁ a₂ b₂ rsp0 exitPc cellTag)
      (gf64VpclmulOutSpec a₁ b₁ a₂ b₂ rsp0 cellTag)
      { maxSteps := 26, maxMemAccesses := 1, maxCoins := 0 } := by
  refine ⟨rfl, ?_⟩
  intro s₁ s₂ Δ_in Δ_frame Δ_tot _ hSplit hPc₁ hPc₂ hIn _
  rcases hIn with ⟨hΔ, hM₁, hM₂, hA₁, hB₁, hA₂, hB₂, hRsp₁, hRsp₂, hRet₁, hRet₂⟩
  change s₁.rip = 0 at hPc₁
  change s₂.rip = 0 at hPc₂
  change s₁.gpr 7 = a₁ at hA₁; change s₁.gpr 6 = b₁ at hB₁
  change s₂.gpr 7 = a₂ at hA₂; change s₂.gpr 6 = b₂ at hB₂
  change s₁.gpr 4 = rsp0 at hRsp₁; change s₂.gpr 4 = rsp0 at hRsp₂
  obtain ⟨s₁', hRun₁, hHalt₁, hRip₁, hRax₁, hRsp1', hMem₁, hCallee₁, hScratch₁⟩ :=
    gf64Vpclmul_runTracedSteps s₁ hPc₁ hM₁
  obtain ⟨s₂', hRun₂, hHalt₂, hRip₂, hRax₂, hRsp2', hMem₂, hCallee₂, hScratch₂⟩ :=
    gf64Vpclmul_runTracedSteps s₂ hPc₂ hM₂
  rw [hRsp₁] at hRun₁ hRip₁ hRsp1'
  rw [hRsp₂] at hRun₂ hRip₂ hRsp2'
  rw [hRet₁] at hRip₁
  rw [hRet₂] at hRip₂
  rw [hA₁, hB₁] at hRax₁
  rw [hA₂, hB₂] at hRax₂
  refine ⟨26, s₁', s₂', gf64VpclmulSchedule rsp0, Δ_in, Δ_tot,
    hRun₁, hRun₂, Nat.le_refl 26, ?_, ?_, gf64VpclmulSchedule_clean rsp0,
    hRip₁, hRip₂, hSplit, hMem₁, hMem₂, ?_, ?_, ?_⟩
  · rw [gf64VpclmulSchedule_accesses]; exact Nat.le_refl 1
  · rw [gf64VpclmulSchedule_commits]; exact Nat.le_refl 0
  · refine ⟨hΔ, hRax₁, hRax₂, hRsp1', hRsp2', ?_, ?_⟩
    · change (if s₁'.halted then (1 : UInt64) else 0) = 1; rw [hHalt₁]; rfl
    · change (if s₂'.halted then (1 : UInt64) else 0) = 1; rw [hHalt₂]; rfl
  · intro r hr; exact ⟨hCallee₁ r hr, hCallee₂ r hr⟩
  · intro r hr; exact ⟨hScratch₁ r hr, hScratch₂ r hr⟩

/-! ## 6. `s2n-bignum` BMI2/ADX Montgomery Dual-Carry Kernel, `TableLoopCert`, & `InhabitsSemFn` -/

/-- Exact 1-limb `s2n-bignum` Montgomery reduction step `(a * b + q * m) / 2^64` with conditional
subtraction of `m`, matching the hardware `MULX`/`ADCX`/`ADOX`/`SUB`/`SBB`/`CMOVB` sequence. -/
@[expose] def montStepSpec (acc b m mNegInv : UInt64) : UInt64 :=
  let prod := acc.toNat * b.toNat
  let tLo := UInt64.ofNat (prod % 0x10000000000000000)
  let q := UInt64.ofNat ((tLo.toNat * mNegInv.toNat) % 0x10000000000000000)
  let u := (prod + q.toNat * m.toNat) / 0x10000000000000000
  if decide (u < m.toNat) then UInt64.ofNat u else UInt64.ofNat (u - m.toNat)

/-- Valid Montgomery modulus invariant: `0 < m` and `m * mNegInv ≡ -1 (mod 2^64)`. -/
@[expose] def MontgomeryModSpec (m mNegInv : UInt64) : Prop :=
  0 < m.toNat ∧ (m.toNat * mNegInv.toNat + 1) % 0x10000000000000000 = 0

/-- Closed Gate-4 witness for `MontgomeryModSpec` on the Goldilocks prime $p = 2^{64} - 2^{32} + 1$. -/
theorem montgomeryModSpec_goldilocks_witness :
    MontgomeryModSpec 0xffffffff00000001 0xfffffffeffffffff := by
  unfold MontgomeryModSpec
  decide

/-- **1-Limb Montgomery Modular Correctness (`montStepSpec_modular_correct`):**
Whenever `MontgomeryModSpec m mNegInv`, `acc < m`, and `b < m`:
1. `(montStepSpec acc b m mNegInv).toNat < m.toNat`, and
2. `((montStepSpec acc b m mNegInv).toNat * 2^64) % m.toNat = (acc.toNat * b.toNat) % m.toNat`. -/
theorem montStepSpec_modular_correct (acc b m mNegInv : UInt64)
    (hMod : MontgomeryModSpec m mNegInv)
    (hAcc : acc.toNat < m.toNat) (hB : b.toNat < m.toNat) :
    (montStepSpec acc b m mNegInv).toNat < m.toNat ∧
    ((montStepSpec acc b m mNegInv).toNat * 0x10000000000000000) % m.toNat =
      (acc.toNat * b.toNat) % m.toNat := by
  rcases hMod with ⟨hMPos, hInv⟩
  have hMLtR : m.toNat < 0x10000000000000000 := m.toNat_lt
  let R : Nat := 0x10000000000000000
  let prod : Nat := acc.toNat * b.toNat
  have hTLo : (UInt64.ofNat (prod % R)).toNat = prod % R := by
    change (prod % R) % R = prod % R
    exact Nat.mod_mod prod R
  let qNat : Nat := ((prod % R) * mNegInv.toNat) % R
  have hQ : (UInt64.ofNat (((UInt64.ofNat (prod % R)).toNat * mNegInv.toNat) % R)).toNat = qNat := by
    rw [hTLo]
    change (((prod % R) * mNegInv.toNat) % R) % R = qNat
    exact Nat.mod_mod _ R
  have hDivZero : (prod + qNat * m.toNat) % R = 0 := by
    calc
      (prod + qNat * m.toNat) % R
          = (prod % R + ((((prod % R) * mNegInv.toNat) % R) * m.toNat) % R) % R := by
            rw [Nat.add_mod]
      _ = (prod % R + ((prod % R) * mNegInv.toNat * m.toNat) % R) % R := by
            rw [Nat.mul_mod ((prod % R) * mNegInv.toNat % R) m.toNat R, Nat.mod_mod, ← Nat.mul_mod]
      _ = (prod % R + (prod % R) * mNegInv.toNat * m.toNat) % R := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = ((prod % R) * (m.toNat * mNegInv.toNat + 1)) % R := by
            congr 1
            have h1 : (prod % R) * mNegInv.toNat * m.toNat = (prod % R) * (m.toNat * mNegInv.toNat) := by
              rw [Nat.mul_assoc, Nat.mul_comm mNegInv.toNat m.toNat]
            rw [h1, Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ = ((prod % R) % R * ((m.toNat * mNegInv.toNat + 1) % R)) % R := Nat.mul_mod _ _ R
      _ = 0 := by rw [hInv, Nat.mul_zero, Nat.zero_mod]
  let u : Nat := (prod + qNat * m.toNat) / R
  have hUR : u * R = prod + qNat * m.toNat := by
    have hD := Nat.div_add_mod (prod + qNat * m.toNat) R
    rw [hDivZero, Nat.add_zero, Nat.mul_comm] at hD
    exact hD
  have hProdLt : prod < m.toNat * R := by
    have h1 : acc.toNat * b.toNat < m.toNat * m.toNat :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hAcc (by omega))
        (Nat.mul_le_mul_left m.toNat (Nat.le_of_lt hB))
    have h2 : m.toNat * m.toNat < m.toNat * R := Nat.mul_lt_mul_of_pos_left hMLtR hMPos
    by_cases hb0 : b.toNat = 0
    · have : prod = 0 := by simp [prod, hb0]
      rw [this]; exact Nat.mul_pos hMPos (by decide)
    · exact Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hAcc (by omega))
        (Nat.mul_le_mul_left m.toNat (Nat.le_of_lt hB))) h2
  have hQLt : qNat * m.toNat < m.toNat * R := by
    rw [Nat.mul_comm]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (by decide)) hMPos
  have hULt : u < 2 * m.toNat := by
    have hSum : u * R < (2 * m.toNat) * R := by
      rw [hUR, Nat.two_mul, Nat.add_mul]
      exact Nat.add_lt_add hProdLt hQLt
    exact Nat.lt_of_mul_lt_mul_right hSum
  unfold montStepSpec
  dsimp only
  rw [hQ]
  change (if decide (u < m.toNat) = true then UInt64.ofNat u else UInt64.ofNat (u - m.toNat)).toNat < m.toNat ∧
         ((if decide (u < m.toNat) = true then UInt64.ofNat u else UInt64.ofNat (u - m.toNat)).toNat * R) % m.toNat =
           prod % m.toNat
  by_cases hu : u < m.toNat
  · simp only [hu, decide_true, ↓reduceIte]
    have hULtR : u < R := Nat.lt_trans hu hMLtR
    have hModEq : (UInt64.ofNat u).toNat = u := Nat.mod_eq_of_lt hULtR
    rw [hModEq, hUR, Nat.add_mul_mod_self_right]
    exact ⟨hu, rfl⟩
  · simp only [hu, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hSubLtM : u - m.toNat < m.toNat := by omega
    have hSubLtR : u - m.toNat < R := Nat.lt_trans hSubLtM hMLtR
    have hModEq : (UInt64.ofNat (u - m.toNat)).toNat = u - m.toNat := Nat.mod_eq_of_lt hSubLtR
    rw [hModEq]
    refine ⟨hSubLtM, ?_⟩
    have hExpand : u * R = (u - m.toNat) * R + m.toNat * R := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_not_lt hu)]
    have hModStep : ((u - m.toNat) * R) % m.toNat = (u * R) % m.toNat := by
      rw [hExpand, Nat.mul_comm m.toNat R, Nat.add_mul_mod_self_right]
    rw [hModStep, hUR, Nat.add_mul_mod_self_right]

/-- **Iterated `n`-Round Montgomery Powering Invariant (`iterMontSpec_modular_correct`):**
After `n` rounds of `montStepSpec _ b m mNegInv` starting from `a < m`:
`(acc_n * (2^64)^n) % m = (a * b^n) % m` and `acc_n < m`. -/
theorem iterMontSpec_modular_correct (a b m mNegInv : UInt64)
    (hMod : MontgomeryModSpec m mNegInv)
    (hA : a.toNat < m.toNat) (hB : b.toNat < m.toNat) :
    (n : Nat) →
    let res := iterSpec (fun x => montStepSpec x b m mNegInv) n a
    res.toNat < m.toNat ∧
    (res.toNat * (0x10000000000000000 ^ n)) % m.toNat = (a.toNat * b.toNat ^ n) % m.toNat
  | 0 => by
    simp only [iterSpec, Nat.pow_zero, Nat.mul_one]
    exact ⟨hA, rfl⟩
  | n + 1 => by
    obtain ⟨hLtPrev, hModPrev⟩ := iterMontSpec_modular_correct a b m mNegInv hMod hA hB n
    let prev := iterSpec (fun x => montStepSpec x b m mNegInv) n a
    obtain ⟨hLtNext, hModNext⟩ := montStepSpec_modular_correct prev b m mNegInv hMod hLtPrev hB
    refine ⟨hLtNext, ?_⟩
    change ((montStepSpec prev b m mNegInv).toNat * (0x10000000000000000 ^ (n + 1))) % m.toNat =
      (a.toNat * b.toNat ^ (n + 1)) % m.toNat
    rw [Nat.pow_succ, Nat.pow_succ]
    calc
      ((montStepSpec prev b m mNegInv).toNat * (0x10000000000000000 ^ n * 0x10000000000000000)) % m.toNat
          = (((montStepSpec prev b m mNegInv).toNat * 0x10000000000000000) * 0x10000000000000000 ^ n) % m.toNat := by
            congr 1; rw [Nat.mul_comm (0x10000000000000000 ^ n), Nat.mul_assoc]
      _ = (((montStepSpec prev b m mNegInv).toNat * 0x10000000000000000) % m.toNat *
            (0x10000000000000000 ^ n % m.toNat)) % m.toNat := Nat.mul_mod _ _ _
      _ = (((prev.toNat * b.toNat) % m.toNat) * (0x10000000000000000 ^ n % m.toNat)) % m.toNat := by
            rw [hModNext]
      _ = ((prev.toNat * b.toNat) * 0x10000000000000000 ^ n) % m.toNat := (Nat.mul_mod _ _ _).symm
      _ = ((prev.toNat * 0x10000000000000000 ^ n) * b.toNat) % m.toNat := by
            congr 1; rw [Nat.mul_assoc, Nat.mul_comm b.toNat, ← Nat.mul_assoc]
      _ = ((prev.toNat * 0x10000000000000000 ^ n) % m.toNat * (b.toNat % m.toNat)) % m.toNat := Nat.mul_mod _ _ _
      _ = ((a.toNat * b.toNat ^ n) % m.toNat * (b.toNat % m.toNat)) % m.toNat := by rw [hModPrev]
      _ = ((a.toNat * b.toNat ^ n) * b.toNat) % m.toNat := (Nat.mul_mod _ _ _).symm
      _ = (a.toNat * (b.toNat ^ n * b.toNat)) % m.toNat := by rw [Nat.mul_assoc]

/-! ### 6.1 Hardware `MULX`/`ADCX`/`ADOX`/`SUB`/`SBB`/`CMOVB` Exact Equivalence Lemma -/

private theorem adx_dual_carry_eq_montStepSpec (acc b m mNegInv : UInt64) :
    let tLo := mulLo64 acc b
    let tHi := mulHi64 acc b
    let q   := mulLo64 tLo mNegInv
    let qLo := mulLo64 q m
    let qHi := mulHi64 q m
    let cf1 : Bool := decide (tLo.toNat + qLo.toNat ≥ 0x10000000000000000)
    let r10_1 : UInt64 := tHi + qHi
    let of1 : Bool := decide (tHi.toNat + qHi.toNat ≥ 0x10000000000000000)
    let r10_2 : UInt64 := if cf1 then r10_1 + 0 + 1 else r10_1 + 0
    let cf2 : Bool := if cf1 then decide (r10_1.toNat + (0 : UInt64).toNat + 1 ≥ 0x10000000000000000)
                      else decide (r10_1.toNat + (0 : UInt64).toNat ≥ 0x10000000000000000)
    let rdx_1 : UInt64 := if of1 then (0 : UInt64) + 0 + 1 else 0 + 0
    let rdx_2 : UInt64 := if cf2 then rdx_1 + 0 + 1 else rdx_1 + 0
    let subRes : UInt64 := r10_2 - m
    let cf_sub : Bool := decide (r10_2.toNat < m.toNat)
    let cf_fin : Bool := if cf_sub then decide (rdx_2.toNat < (0 : UInt64).toNat + 1)
                         else decide (rdx_2.toNat < (0 : UInt64).toNat)
    (if cf_fin then r10_2 else subRes) = montStepSpec acc b m mNegInv := by
  let R : Nat := 0x10000000000000000
  let prod : Nat := acc.toNat * b.toNat
  let tLo := mulLo64 acc b
  let tHi := mulHi64 acc b
  let q := mulLo64 tLo mNegInv
  let qLo := mulLo64 q m
  let qHi := mulHi64 q m
  have htLoNat : tLo.toNat = prod % R := by
    change (prod % R) % R = prod % R; exact Nat.mod_mod _ _
  have htHiLt : prod / R < R := by
    have ha := acc.toNat_lt; have hb := b.toNat_lt
    have hp : prod < R * R := Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right ha (Nat.zero_lt_of_lt hb))
      (Nat.mul_le_mul_left R (Nat.le_of_lt hb))
    by_cases hb0 : b.toNat = 0
    · simp [prod, hb0, R]
    · exact Nat.div_lt_of_lt_mul (Nat.lt_trans (Nat.mul_lt_mul_of_pos_right ha (by omega))
        (Nat.mul_lt_mul_of_pos_left hb (by decide)))
  have htHiNat : tHi.toNat = prod / R := Nat.mod_eq_of_lt htHiLt
  have hqLoNat : qLo.toNat = (q.toNat * m.toNat) % R := by
    change ((q.toNat * m.toNat) % R) % R = _; exact Nat.mod_mod _ _
  have hqHiLt : (q.toNat * m.toNat) / R < R := by
    have hqL := q.toNat_lt; have hmL := m.toNat_lt
    by_cases hm0 : m.toNat = 0
    · simp [hm0, R]
    · exact Nat.div_lt_of_lt_mul (Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hqL (by omega))
        (Nat.mul_lt_mul_of_pos_left hmL (by decide)))
  have hqHiNat : qHi.toNat = (q.toNat * m.toNat) / R := Nat.mod_eq_of_lt hqHiLt
  let u : Nat := (prod + q.toNat * m.toNat) / R
  have hProdSplit : prod = tHi.toNat * R + tLo.toNat := by
    rw [htHiNat, htLoNat, Nat.mul_comm]; exact (Nat.div_add_mod prod R).symm
  have hQSplit : q.toNat * m.toNat = qHi.toNat * R + qLo.toNat := by
    rw [hqHiNat, hqLoNat, Nat.mul_comm]; exact (Nat.div_add_mod (q.toNat * m.toNat) R).symm
  have hUFormula : u = tHi.toNat + qHi.toNat + (if decide (tLo.toNat + qLo.toNat ≥ R) then 1 else 0) := by
    have hLoLt : tLo.toNat + qLo.toNat < 2 * R := by
      have h1 := tLo.toNat_lt; have h2 := qLo.toNat_lt; omega
    have hLoDiv : (tLo.toNat + qLo.toNat) / R = if decide (tLo.toNat + qLo.toNat ≥ R) then 1 else 0 := by
      by_cases hc : tLo.toNat + qLo.toNat ≥ R
      · simp only [hc, decide_true, ↓reduceIte]
        have hSub : tLo.toNat + qLo.toNat = 1 * R + (tLo.toNat + qLo.toNat - R) := by omega
        rw [hSub, Nat.mul_add_div (by decide : 0 < R), Nat.div_eq_of_lt (by omega), Nat.add_zero]
      · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact Nat.div_eq_of_lt (by omega)
    have hSum : prod + q.toNat * m.toNat = (tHi.toNat + qHi.toNat) * R + (tLo.toNat + qLo.toNat) := by
      rw [hProdSplit, hQSplit, Nat.add_mul]; omega
    change (prod + q.toNat * m.toNat) / R = _
    rw [hSum, Nat.mul_add_div (by decide : 0 < R), hLoDiv]
  have htHiBound : tHi.toNat < R := tHi.toNat_lt
  have hqHiBound : qHi.toNat < R := qHi.toNat_lt
  have hmBound : m.toNat < R := m.toNat_lt
  let cf1 : Bool := decide (tLo.toNat + qLo.toNat ≥ R)
  let r10_1 : UInt64 := tHi + qHi
  let of1 : Bool := decide (tHi.toNat + qHi.toNat ≥ R)
  let r10_2 : UInt64 := if cf1 then r10_1 + 0 + 1 else r10_1 + 0
  let cf2 : Bool := if cf1 then decide (r10_1.toNat + (0 : UInt64).toNat + 1 ≥ R)
                    else decide (r10_1.toNat + (0 : UInt64).toNat ≥ R)
  let rdx_1 : UInt64 := if of1 then (0 : UInt64) + 0 + 1 else 0 + 0
  let rdx_2 : UInt64 := if cf2 then rdx_1 + 0 + 1 else rdx_1 + 0
  have hr10_1Nat : r10_1.toNat = (tHi.toNat + qHi.toNat) % R := rfl
  have hZeroNat : (0 : UInt64).toNat = 0 := rfl
  have hOneNat : (1 : UInt64).toNat = 1 := rfl
  have hr10_2Nat : r10_2.toNat = u % R := by
    rw [hUFormula]
    cases hC1 : cf1
    · simp only [r10_2, hC1, Bool.false_eq_true, ↓reduceIte, UInt64.add_zero, Nat.add_zero]
      exact hr10_1Nat
    · simp only [r10_2, hC1, ↓reduceIte, UInt64.add_zero]
      change ((tHi.toNat + qHi.toNat) % R + 1) % R = (tHi.toNat + qHi.toNat + 1) % R
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hrdx_2Nat : rdx_2.toNat = u / R := by
    rw [hUFormula]
    have hOf1Val : rdx_1.toNat = if of1 then 1 else 0 := by
      cases hO : of1 <;> simp [rdx_1, hO]
    cases hC1 : cf1
    · have hCf2F : cf2 = false := by
        simp only [cf2, hC1, Bool.false_eq_true, ↓reduceIte, hZeroNat, Nat.add_zero]
        exact decide_eq_false (Nat.not_le.mpr r10_1.toNat_lt)
      simp only [rdx_2, hCf2F, Bool.false_eq_true, ↓reduceIte, UInt64.add_zero, Nat.add_zero]
      rw [hOf1Val]
      by_cases hGe : tHi.toNat + qHi.toNat ≥ R
      · have hO : of1 = true := decide_eq_true hGe
        simp only [hO, ↓reduceIte]
        have hEq : tHi.toNat + qHi.toNat = 1 * R + (tHi.toNat + qHi.toNat - R) := by omega
        rw [hEq, Nat.mul_add_div (by decide : 0 < R), Nat.div_eq_of_lt (by omega), Nat.add_zero]
      · have hO : of1 = false := decide_eq_false hGe
        simp only [hO, Bool.false_eq_true, ↓reduceIte]
        exact (Nat.div_eq_of_lt (by omega)).symm
    · simp only [rdx_2]
      by_cases hGe : tHi.toNat + qHi.toNat ≥ R
      · have hO : of1 = true := decide_eq_true hGe
        have hR10_1 : r10_1.toNat = tHi.toNat + qHi.toNat - R := by
          rw [hr10_1Nat]
          have hEq : tHi.toNat + qHi.toNat = 1 * R + (tHi.toNat + qHi.toNat - R) := by omega
          rw [hEq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hCf2F : cf2 = false := by
          simp only [cf2, hC1, ↓reduceIte, hZeroNat, Nat.add_zero, hR10_1]
          exact decide_eq_false (by omega)
        simp only [hCf2F, Bool.false_eq_true, ↓reduceIte, UInt64.add_zero, hOf1Val, hO]
        have hEq : tHi.toNat + qHi.toNat + 1 = 1 * R + (tHi.toNat + qHi.toNat + 1 - R) := by omega
        rw [hEq, Nat.mul_add_div (by decide : 0 < R), Nat.div_eq_of_lt (by omega), Nat.add_zero]
      · have hO : of1 = false := decide_eq_false hGe
        have hR10_1 : r10_1.toNat = tHi.toNat + qHi.toNat := by
          rw [hr10_1Nat]; exact Nat.mod_eq_of_lt (by omega)
        by_cases hGe1 : tHi.toNat + qHi.toNat + 1 ≥ R
        · have hCf2T : cf2 = true := by
            simp only [cf2, hC1, ↓reduceIte, hZeroNat, Nat.add_zero, hR10_1]
            exact decide_eq_true hGe1
          simp only [hCf2T, ↓reduceIte, UInt64.add_zero, rdx_1, hO, Bool.false_eq_true]
          have hEq : tHi.toNat + qHi.toNat + 1 = 1 * R + 0 := by omega
          rw [hEq, Nat.mul_add_div (by decide : 0 < R)]
          decide
        · have hCf2F : cf2 = false := by
            simp only [cf2, hC1, ↓reduceIte, hZeroNat, Nat.add_zero, hR10_1]
            exact decide_eq_false hGe1
          simp only [hCf2F, Bool.false_eq_true, ↓reduceIte, UInt64.add_zero, hOf1Val, hO]
          exact (Nat.div_eq_of_lt (by omega)).symm
  have hUBound : u < 2 * R := by rw [hUFormula]; cases cf1 <;> simp <;> omega
  have hCfFinIff :
      (if decide (r10_2.toNat < m.toNat) = true
       then decide (rdx_2.toNat < (0 : UInt64).toNat + 1)
       else decide (rdx_2.toNat < (0 : UInt64).toNat)) = decide (u < m.toNat) := by
    rw [hr10_2Nat, hrdx_2Nat, hZeroNat]
    by_cases hHi0 : u / R = 0
    · have hULtR : u < R := by
        have hD := Nat.div_add_mod u R; rw [hHi0, Nat.mul_zero, Nat.zero_add] at hD
        rw [← hD]; exact Nat.mod_lt u (by decide)
      rw [hHi0, Nat.mod_eq_of_lt hULtR]
      by_cases hum : u < m.toNat <;> simp [hum]
    · have hUGeR : R ≤ u := by
        have hD := Nat.div_add_mod u R
        have hPos : 1 ≤ u / R := by omega
        have := Nat.mul_le_mul_left R hPos
        omega
      have hNotLt : ¬ (u < m.toNat) := by omega
      have hNotLt1 : ¬ (u / R < 1) := by omega
      simp only [hNotLt, decide_false, hNotLt1]
      split <;> simp
  unfold montStepSpec
  dsimp only
  change (if (if decide (r10_2.toNat < m.toNat) = true
              then decide (rdx_2.toNat < (0 : UInt64).toNat + 1)
              else decide (rdx_2.toNat < (0 : UInt64).toNat)) = true
          then r10_2 else r10_2 - m) =
         if decide (u < m.toNat) = true then UInt64.ofNat u else UInt64.ofNat (u - m.toNat)
  rw [hCfFinIff]
  by_cases hum : u < m.toNat
  · simp only [hum, decide_true, ↓reduceIte]
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change r10_2.toNat = u % R
    exact hr10_2Nat
  · simp only [hum, decide_false, Bool.false_eq_true, ↓reduceIte]
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (r10_2 - m).toNat = (u - m.toNat) % R
    rw [UInt64.toNat_sub, hr10_2Nat]
    by_cases hModGe : m.toNat ≤ u % R
    · have hSub1 : (u % R + R - m.toNat) % R = u % R - m.toNat := by
        have hEq : u % R + R - m.toNat = (u % R - m.toNat) + 1 * R := by omega
        rw [hEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hSub2 : (u - m.toNat) % R = u % R - m.toNat := by
        have hD := Nat.div_add_mod u R
        have hEq : u - m.toNat = (u % R - m.toNat) + (u / R) * R := by
          rw [Nat.mul_comm]; omega
        rw [hEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hSub1, hSub2]
    · have hDivPos : 1 ≤ u / R := by
        have hD := Nat.div_add_mod u R
        apply Classical.byContradiction; intro h0; simp only [Nat.not_le] at h0
        have hZ : u / R = 0 := by omega
        rw [hZ, Nat.mul_zero, Nat.zero_add] at hD; omega
      have hSub1 : (u % R + R - m.toNat) % R = u % R + R - m.toNat :=
        Nat.mod_eq_of_lt (by omega)
      have hSub2 : (u - m.toNat) % R = u % R + R - m.toNat := by
        have hD := Nat.div_add_mod u R
        have hEq : u - m.toNat = (u % R + R - m.toNat) + (u / R - 1) * R := by
          have : (u / R - 1) * R + R = (u / R) * R := by
            rw [← Nat.succ_mul, Nat.sub_add_cancel hDivPos]
          rw [Nat.mul_comm] at hD; omega
        rw [hEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hSub1, hSub2]

/-! ### 6.2 Decoded Instruction Facts & `TableLoopCert` for `"aurora_s2n_montmul_x86_64"` (113 B) -/

-- Kernel-checked per-offset decode facts for all 32 instructions of `s2nMontmulCode` (113 B).
private theorem mont_p0 : decodeX86At s2nMontmulCode 0   = some (.movRR 9 2, 3) := rfl
private theorem mont_p1 : decodeX86At s2nMontmulCode 3   = some (.movRR 0 7, 3) := rfl
private theorem mont_p2 : decodeX86At s2nMontmulCode 6   = some (.testRR 1 1, 3) := rfl
private theorem mont_p3 : decodeX86At s2nMontmulCode 9   = some (.jzRel8 0x4A, 2) := rfl
private theorem mont_b0  : decodeX86At s2nMontmulCode 11 = some (.movRR 2 0, 3) := rfl
private theorem mont_b1  : decodeX86At s2nMontmulCode 14 = some (.mulx 10 7 6, 5) := rfl
private theorem mont_b2  : decodeX86At s2nMontmulCode 19 = some (.movRR 2 7, 3) := rfl
private theorem mont_b3  : decodeX86At s2nMontmulCode 22 = some (.mulx 11 0 8, 5) := rfl
private theorem mont_b4  : decodeX86At s2nMontmulCode 27 = some (.movRR 2 0, 3) := rfl
private theorem mont_b5  : decodeX86At s2nMontmulCode 30 = some (.mulx 11 0 9, 5) := rfl
private theorem mont_b6  : decodeX86At s2nMontmulCode 35 = some (.xorRR 2 2, 3) := rfl
private theorem mont_b7  : decodeX86At s2nMontmulCode 38 = some (.adcx 7 0, 6) := rfl
private theorem mont_b8  : decodeX86At s2nMontmulCode 44 = some (.adox 10 11, 6) := rfl
private theorem mont_b9  : decodeX86At s2nMontmulCode 50 = some (.adcx 10 2, 6) := rfl
private theorem mont_b10 : decodeX86At s2nMontmulCode 56 = some (.adox 2 2, 6) := rfl
private theorem mont_b11 : decodeX86At s2nMontmulCode 62 = some (.movRR 0 10, 3) := rfl
private theorem mont_b12 : decodeX86At s2nMontmulCode 65 = some (.adcImm8 2 0, 4) := rfl
private theorem mont_b13 : decodeX86At s2nMontmulCode 69 = some (.subRR 0 9, 3) := rfl
private theorem mont_b14 : decodeX86At s2nMontmulCode 72 = some (.sbbImm8 2 0, 4) := rfl
private theorem mont_b15 : decodeX86At s2nMontmulCode 76 = some (.cmovb 0 10, 4) := rfl
private theorem mont_b16 : decodeX86At s2nMontmulCode 80 = some (.decR 1, 3) := rfl
private theorem mont_b17 : decodeX86At s2nMontmulCode 83 = some (.jnzRel8 0xB6, 2) := rfl
private theorem mont_e0 : decodeX86At s2nMontmulCode 85  = some (.xorRR 7 7, 3) := rfl
private theorem mont_e1 : decodeX86At s2nMontmulCode 88  = some (.xorRR 6 6, 3) := rfl
private theorem mont_e2 : decodeX86At s2nMontmulCode 91  = some (.xorRR 2 2, 3) := rfl
private theorem mont_e3 : decodeX86At s2nMontmulCode 94  = some (.xorRR 1 1, 3) := rfl
private theorem mont_e4 : decodeX86At s2nMontmulCode 97  = some (.xorRR 8 8, 3) := rfl
private theorem mont_e5 : decodeX86At s2nMontmulCode 100 = some (.xorRR 9 9, 3) := rfl
private theorem mont_e6 : decodeX86At s2nMontmulCode 103 = some (.xorRR 10 10, 3) := rfl
private theorem mont_e7 : decodeX86At s2nMontmulCode 106 = some (.xorRR 11 11, 3) := rfl
private theorem mont_e8 : decodeX86At s2nMontmulCode 109 = some (.vzeroall, 3) := rfl
private theorem mont_e9 : decodeX86At s2nMontmulCode 112 = some (.ret, 1) := rfl

-- Silent observation lemmas for BMI2 / ADX / scalar instructions.
private theorem obs_movRR (s : X86MachineState) (d src : Fin 16) (len : Nat) (hM : 1 ≤ s.meter) :
    (evalStepRegion (x86InstrSem (.movRR d src, len)) (encodeX86State s)).2 = IsaStepObs.silent s.rip := by
  have hB : decide (1 ≤ s.meter) = true := decide_eq_true hM
  simp [x86InstrSem, evalStepRegion, evalStepRegionAux, evalCommitStores, hB, termDoitSafe,
    x86ElfSig, nextRipTerm, encodeX86State, IsaStepObs.silent, prependRev]

private theorem obs_testRR (s : X86MachineState) (r1 r2 : Fin 16) (len : Nat) (hM : 1 ≤ s.meter) :
    (evalStepRegion (x86InstrSem (.testRR r1 r2, len)) (encodeX86State s)).2 = IsaStepObs.silent s.rip := by
  have hB : decide (1 ≤ s.meter) = true := decide_eq_true hM
  simp [x86InstrSem, evalStepRegion, evalStepRegionAux, evalCommitStores, hB, termDoitSafe,
    x86ElfSig, nextRipTerm, encodeX86State, IsaStepObs.silent, prependRev]

private theorem obs_jzRel8 (s : X86MachineState) (rel8 : UInt8) (len : Nat) (hM : 1 ≤ s.meter) :
    (evalStepRegion (x86InstrSem (.jzRel8 rel8, len)) (encodeX86State s)).2 = IsaStepObs.silent s.rip := by
  have hB : decide (1 ≤ s.meter) = true := decide_eq_true hM
  simp [x86InstrSem, evalStepRegion, evalStepRegionAux, evalCommitStores, hB, termDoitSafe,
    x86ElfSig, nextRipTerm, encodeX86State, IsaStepObs.silent, prependRev]

private theorem obs_jnzRel8 (s : X86MachineState) (rel8 : UInt8) (len : Nat) (hM : 1 ≤ s.meter) :
    (evalStepRegion (x86InstrSem (.jnzRel8 rel8, len)) (encodeX86State s)).2 = IsaStepObs.silent s.rip := by
  have hB : decide (1 ≤ s.meter) = true := decide_eq_true hM
  simp [x86InstrSem, evalStepRegion, evalStepRegionAux, evalCommitStores, hB, termDoitSafe,
    x86ElfSig, nextRipTerm, encodeX86State, IsaStepObs.silent, prependRev]

private theorem obs_mulx (s : X86MachineState) (hi lo src : Fin 16) (len : Nat) (hM : 1 ≤ s.meter) :
    (evalStepRegion (x86InstrSem (.mulx hi lo src, len)) (encodeX86State s)).2 = IsaStepObs.silent s.rip := by
  have hB : decide (1 ≤ s.meter) = true := decide_eq_true hM
  simp [x86InstrSem, evalStepRegion, evalStepRegionAux, evalCommitStores, hB, termDoitSafe,
    x86ElfSig, nextRipTerm, encodeX86State, IsaStepObs.silent, prependRev]

private theorem obs_adcx (s : X86MachineState) (d src : Fin 16) (len : Nat) (hM : 1 ≤ s.meter) :
    (evalStepRegion (x86InstrSem (.adcx d src, len)) (encodeX86State s)).2 = IsaStepObs.silent s.rip := by
  have hB : decide (1 ≤ s.meter) = true := decide_eq_true hM
  simp [x86InstrSem, evalStepRegion, evalStepRegionAux, evalCommitStores, hB, termDoitSafe,
    x86ElfSig, nextRipTerm, encodeX86State, IsaStepObs.silent, prependRev]

private theorem obs_adox (s : X86MachineState) (d src : Fin 16) (len : Nat) (hM : 1 ≤ s.meter) :
    (evalStepRegion (x86InstrSem (.adox d src, len)) (encodeX86State s)).2 = IsaStepObs.silent s.rip := by
  have hB : decide (1 ≤ s.meter) = true := decide_eq_true hM
  simp [x86InstrSem, evalStepRegion, evalStepRegionAux, evalCommitStores, hB, termDoitSafe,
    x86ElfSig, nextRipTerm, encodeX86State, IsaStepObs.silent, prependRev]

private theorem obs_adcImm8 (s : X86MachineState) (d : Fin 16) (imm : UInt64) (len : Nat) (hM : 1 ≤ s.meter) :
    (evalStepRegion (x86InstrSem (.adcImm8 d imm, len)) (encodeX86State s)).2 = IsaStepObs.silent s.rip := by
  have hB : decide (1 ≤ s.meter) = true := decide_eq_true hM
  simp [x86InstrSem, evalStepRegion, evalStepRegionAux, evalCommitStores, hB, termDoitSafe,
    x86ElfSig, nextRipTerm, encodeX86State, IsaStepObs.silent, prependRev]

private theorem obs_subRR (s : X86MachineState) (d src : Fin 16) (len : Nat) (hM : 1 ≤ s.meter) :
    (evalStepRegion (x86InstrSem (.subRR d src, len)) (encodeX86State s)).2 = IsaStepObs.silent s.rip := by
  have hB : decide (1 ≤ s.meter) = true := decide_eq_true hM
  simp [x86InstrSem, evalStepRegion, evalStepRegionAux, evalCommitStores, hB, termDoitSafe,
    x86ElfSig, nextRipTerm, encodeX86State, IsaStepObs.silent, prependRev]

private theorem obs_sbbImm8 (s : X86MachineState) (d : Fin 16) (imm : UInt64) (len : Nat) (hM : 1 ≤ s.meter) :
    (evalStepRegion (x86InstrSem (.sbbImm8 d imm, len)) (encodeX86State s)).2 = IsaStepObs.silent s.rip := by
  have hB : decide (1 ≤ s.meter) = true := decide_eq_true hM
  simp [x86InstrSem, evalStepRegion, evalStepRegionAux, evalCommitStores, hB, termDoitSafe,
    x86ElfSig, nextRipTerm, encodeX86State, IsaStepObs.silent, prependRev]

private theorem obs_cmovb (s : X86MachineState) (d src : Fin 16) (len : Nat) (hM : 1 ≤ s.meter) :
    (evalStepRegion (x86InstrSem (.cmovb d src, len)) (encodeX86State s)).2 = IsaStepObs.silent s.rip := by
  have hB : decide (1 ≤ s.meter) = true := decide_eq_true hM
  simp [x86InstrSem, evalStepRegion, evalStepRegionAux, evalCommitStores, hB, termDoitSafe,
    x86ElfSig, nextRipTerm, encodeX86State, IsaStepObs.silent, prependRev]

private theorem obs_decR (s : X86MachineState) (d : Fin 16) (len : Nat) (hM : 1 ≤ s.meter) :
    (evalStepRegion (x86InstrSem (.decR d, len)) (encodeX86State s)).2 = IsaStepObs.silent s.rip := by
  have hB : decide (1 ≤ s.meter) = true := decide_eq_true hM
  simp [x86InstrSem, evalStepRegion, evalStepRegionAux, evalCommitStores, hB, termDoitSafe,
    x86ElfSig, nextRipTerm, encodeX86State, IsaStepObs.silent, prependRev]

/-- Deterministic public `IsaStepObs` schedules for `"aurora_s2n_montmul_x86_64"`. -/
@[expose] def montPrologueObs : List (IsaStepObs Nat) :=
  [0, 3, 6, 9].map IsaStepObs.silent

@[expose] def montBodyObs : List (IsaStepObs Nat) :=
  [11, 14, 19, 22, 27, 30, 35, 38, 44, 50, 56, 62, 65, 69, 72, 76, 80, 83].map IsaStepObs.silent

@[expose] def montEpilogueObs (rsp0 : UInt64) : List (IsaStepObs Nat) :=
  [85, 88, 91, 94, 97, 100, 103, 106, 109].map IsaStepObs.silent ++
  [{ pc := 112, memAccesses := [(rsp0.toNat, 8)], isDoitSafe := true, specCapSafe := true, committedCells := 0 }]

/-- Exact step count of `"aurora_s2n_montmul_x86_64"` for `n` loop iterations (`14 + 18 * n`). -/
@[expose] def montStepCount (n : Nat) : Nat :=
  14 + 18 * n

/-- Cut-point body runner for `s2nMontmulLoopCert`: runs 22 steps (`4` prologue + `18` body) from
`rip = 0`, and `18` body steps from `rip = 11`. -/
@[expose] def montBodyCut (s : X86MachineState) : Option (X86MachineState × List (IsaStepObs Nat)) :=
  if s.rip == 0 then
    runTracedSteps (x86ElfTable s2nMontmulSliced.bytes) 22 s
  else
    runTracedSteps (x86ElfTable s2nMontmulSliced.bytes) 18 s

private theorem u64_and_self (x : UInt64) : x &&& x = x := by
  apply UInt64.eq_of_toBitVec_eq
  exact BitVec.and_self x.toBitVec

private theorem u64_ofNat_pos_ne_zero (k : Nat) (hPos : 0 < k) (hLt : k < 2 ^ 64) :
    (UInt64.ofNat k == 0) = false := by
  cases h : (UInt64.ofNat k == 0)
  · rfl
  · have hEq := beq_iff_eq.mp h
    have hN := congrArg UInt64.toNat hEq
    change k % 2 ^ 64 = 0 at hN
    rw [Nat.mod_eq_of_lt hLt] at hN
    omega

private theorem u64_ofNat_sub_one (k : Nat) (hPos : 0 < k) (hLt : k < 2 ^ 64) :
    UInt64.ofNat k - 1 = UInt64.ofNat (k - 1) := by
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change (k % 2 ^ 64 + (2 ^ 64 - 1)) % 2 ^ 64 = (k - 1) % 2 ^ 64
  rw [Nat.mod_eq_of_lt hLt, Nat.mod_eq_of_lt (by omega)]
  have hEq : k + (2 ^ 64 - 1) = (k - 1) + 1 * 2 ^ 64 := by omega
  rw [hEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-- 4-step prologue execution from `rip = 0`:
- when `rcx = 0`, takes `JZ +74` directly to `rip = 85` (exit epilogue);
- when `rcx = UInt64.ofNat k` with `0 < k < 2^64`, falls through to `rip = 11` (loop head). -/
private theorem s2nMontmul_prologue_steps (s : X86MachineState)
    (hRip : s.rip = 0) (hM : 4 ≤ s.meter) :
    let nextRip := if (s.gpr 1 == 0) then 85 else 11
    let sP : X86MachineState := {
      gpr    := setFin16 (setFin16 s.gpr 9 (s.gpr 2)) 0 (s.gpr 7)
      ymm    := s.ymm
      cf     := false
      ofFlag := false
      zf     := s.gpr 1 == 0
      mem    := s.mem
      rip    := nextRip
      halted := s.halted
      meter  := s.meter - 4
    }
    runTracedSteps (x86ElfTable s2nMontmulCode) 4 s = some (sP, montPrologueObs) := by
  rcases s with ⟨gpr, ymm, cf, ofF, zf, mem, rip, halted, meter⟩
  dsimp only at hRip hM ⊢
  subst hRip
  have hm0 : decide (1 ≤ meter) = true := decide_eq_true (by omega)
  have hm1 : decide (1 ≤ meter - 1) = true := decide_eq_true (by omega)
  have hm2 : decide (1 ≤ meter - 2) = true := decide_eq_true (by omega)
  have hm3 : decide (1 ≤ meter - 3) = true := decide_eq_true (by omega)
  apply runTracedSteps_one s2nMontmulCode _ _ (.movRR 9 2) 3 _ mont_p0
  · simp only [stepX86State, hm0, ↓reduceIte]; rfl
  · exact obs_movRR _ 9 2 3 (by omega)
  apply runTracedSteps_one s2nMontmulCode _ _ (.movRR 0 7) 3 _ mont_p1
  · simp only [stepX86State, hm1, ↓reduceIte, Nat.sub_sub]; rfl
  · exact obs_movRR _ 0 7 3 (by omega)
  apply runTracedSteps_one s2nMontmulCode _ _ (.testRR 1 1) 3 _ mont_p2
  · simp only [stepX86State, hm2, ↓reduceIte, Nat.sub_sub]; rfl
  · exact obs_testRR _ 1 1 3 (by omega)
  apply runTracedSteps_one s2nMontmulCode _ _ (.jzRel8 0x4A) 2 _ mont_p3
  · simp only [stepX86State, hm3, ↓reduceIte, Nat.sub_sub, setFin16, u64_and_self]
    cases (gpr 1 == 0) <;> rfl
  · exact obs_jzRel8 _ 0x4A 2 (by omega)
  rfl

/-- 18-step Montgomery BMI2/ADX loop-body execution from `rip = 11`:
updates `rax := montStepSpec (s.gpr 0) (s.gpr 6) (s.gpr 9) (s.gpr 8)`, decrements `rcx`,
jumps back to `rip = 11` if `rcx - 1 ≠ 0` or falls through to `rip = 85` if `rcx - 1 = 0`,
preserving `rsi (6)`, `r8 (8)`, `r9 (9)`, `rsp (4)`, all callee-saved GPRs, `ymm`, and `mem`. -/
private theorem s2nMontmul_body_steps (s : X86MachineState)
    (hRip : s.rip = 11) (hM : 18 ≤ s.meter) :
    ∃ (gpr' : Fin 16 → UInt64) (cf' of' : Bool),
      runTracedSteps (x86ElfTable s2nMontmulCode) 18 s =
        some ({ gpr    := gpr'
                ymm    := s.ymm
                cf     := cf'
                ofFlag := of'
                zf     := (s.gpr 1 - 1) == 0
                mem    := s.mem
                rip    := if (s.gpr 1 - 1) == 0 then 85 else 11
                halted := s.halted
                meter  := s.meter - 18 }, montBodyObs) ∧
      gpr' 0 = montStepSpec (s.gpr 0) (s.gpr 6) (s.gpr 9) (s.gpr 8) ∧
      gpr' 1 = s.gpr 1 - 1 ∧
      gpr' 4 = s.gpr 4 ∧
      gpr' 6 = s.gpr 6 ∧
      gpr' 8 = s.gpr 8 ∧
      gpr' 9 = s.gpr 9 ∧
      (∀ r : Fin 16, r = 3 ∨ r = 5 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 → gpr' r = s.gpr r) := by
  rcases s with ⟨gpr, ymm, cf, ofF, zf, mem, rip, halted, meter⟩
  dsimp only at hRip hM ⊢
  subst hRip
  have hm : ∀ j, j < 18 → decide (1 ≤ meter - j) = true := fun j hj => decide_eq_true (by omega)
  let acc := gpr 0
  let b   := gpr 6
  let mInv := gpr 8
  let m   := gpr 9
  let tLo := mulLo64 acc b
  let tHi := mulHi64 acc b
  let q   := mulLo64 tLo mInv
  let qLo := mulLo64 q m
  let qHi := mulHi64 q m
  let cf1 : Bool := decide (tLo.toNat + qLo.toNat ≥ 0x10000000000000000)
  let r10_1 : UInt64 := tHi + qHi
  let of1 : Bool := decide (tHi.toNat + qHi.toNat ≥ 0x10000000000000000)
  let r10_2 : UInt64 := if cf1 then r10_1 + 0 + 1 else r10_1 + 0
  let cf2 : Bool := if cf1 then decide (r10_1.toNat + (0 : UInt64).toNat + 1 ≥ 0x10000000000000000)
                    else decide (r10_1.toNat + (0 : UInt64).toNat ≥ 0x10000000000000000)
  let rdx_1 : UInt64 := if of1 then (0 : UInt64) + 0 + 1 else 0 + 0
  let rdx_2 : UInt64 := if cf2 then rdx_1 + 0 + 1 else rdx_1 + 0
  let subRes : UInt64 := r10_2 - m
  let cf_sub : Bool := decide (r10_2.toNat < m.toNat)
  let cf_fin : Bool := if cf_sub then decide (rdx_2.toNat < (0 : UInt64).toNat + 1)
                       else decide (rdx_2.toNat < (0 : UInt64).toNat)
  let raxFinal : UInt64 := if cf_fin then r10_2 else subRes
  let rdxFinal : UInt64 := if cf_sub then rdx_2 - 0 - 1 else rdx_2 - 0
  let gprFinal : Fin 16 → UInt64 :=
    setFin16 (setFin16 (setFin16 (setFin16 (setFin16 (setFin16 (setFin16 gpr
      2 rdxFinal) 7 (tLo + qLo)) 10 r10_2) 11 qHi) 0 raxFinal) 1 (gpr 1 - 1)) 1 (gpr 1 - 1)
  -- Construct exact updated register bank directly by stepping through the 18 instructions.
  refine ⟨_, cf_fin, false, ?_, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · apply runTracedSteps_one s2nMontmulCode _ _ (.movRR 2 0) 3 _ mont_b0
    · simp only [stepX86State, hm 0 (by decide), ↓reduceIte]; rfl
    · exact obs_movRR _ 2 0 3 (by omega)
    apply runTracedSteps_one s2nMontmulCode _ _ (.mulx 10 7 6) 5 _ mont_b1
    · simp only [stepX86State, hm 1 (by decide), ↓reduceIte, Nat.sub_sub]; rfl
    · exact obs_mulx _ 10 7 6 5 (by omega)
    apply runTracedSteps_one s2nMontmulCode _ _ (.movRR 2 7) 3 _ mont_b2
    · simp only [stepX86State, hm 2 (by decide), ↓reduceIte, Nat.sub_sub]; rfl
    · exact obs_movRR _ 2 7 3 (by omega)
    apply runTracedSteps_one s2nMontmulCode _ _ (.mulx 11 0 8) 5 _ mont_b3
    · simp only [stepX86State, hm 3 (by decide), ↓reduceIte, Nat.sub_sub]; rfl
    · exact obs_mulx _ 11 0 8 5 (by omega)
    apply runTracedSteps_one s2nMontmulCode _ _ (.movRR 2 0) 3 _ mont_b4
    · simp only [stepX86State, hm 4 (by decide), ↓reduceIte, Nat.sub_sub]; rfl
    · exact obs_movRR _ 2 0 3 (by omega)
    apply runTracedSteps_one s2nMontmulCode _ _ (.mulx 11 0 9) 5 _ mont_b5
    · simp only [stepX86State, hm 5 (by decide), ↓reduceIte, Nat.sub_sub]; rfl
    · exact obs_mulx _ 11 0 9 5 (by omega)
    apply runTracedSteps_one s2nMontmulCode _ _ (.xorRR 2 2) 3 _ mont_b6
    · simp only [stepX86State, hm 6 (by decide), ↓reduceIte, Nat.sub_sub]; rfl
    · exact obs_xorRR _ 2 2 3 (by omega)
    apply runTracedSteps_one s2nMontmulCode _ _ (.adcx 7 0) 6 _ mont_b7
    · simp only [stepX86State, hm 7 (by decide), ↓reduceIte, Nat.sub_sub]; rfl
    · exact obs_adcx _ 7 0 6 (by omega)
    apply runTracedSteps_one s2nMontmulCode _ _ (.adox 10 11) 6 _ mont_b8
    · simp only [stepX86State, hm 8 (by decide), ↓reduceIte, Nat.sub_sub]; rfl
    · exact obs_adox _ 10 11 6 (by omega)
    apply runTracedSteps_one s2nMontmulCode _ _ (.adcx 10 2) 6 _ mont_b9
    · simp only [stepX86State, hm 9 (by decide), ↓reduceIte, Nat.sub_sub]; rfl
    · exact obs_adcx _ 10 2 6 (by omega)
    apply runTracedSteps_one s2nMontmulCode _ _ (.adox 2 2) 6 _ mont_b10
    · simp only [stepX86State, hm 10 (by decide), ↓reduceIte, Nat.sub_sub]; rfl
    · exact obs_adox _ 2 2 6 (by omega)
    apply runTracedSteps_one s2nMontmulCode _ _ (.movRR 0 10) 3 _ mont_b11
    · simp only [stepX86State, hm 11 (by decide), ↓reduceIte, Nat.sub_sub]; rfl
    · exact obs_movRR _ 0 10 3 (by omega)
    apply runTracedSteps_one s2nMontmulCode _ _ (.adcImm8 2 0) 4 _ mont_b12
    · simp only [stepX86State, hm 12 (by decide), ↓reduceIte, Nat.sub_sub]; rfl
    · exact obs_adcImm8 _ 2 0 4 (by omega)
    apply runTracedSteps_one s2nMontmulCode _ _ (.subRR 0 9) 3 _ mont_b13
    · simp only [stepX86State, hm 13 (by decide), ↓reduceIte, Nat.sub_sub]; rfl
    · exact obs_subRR _ 0 9 3 (by omega)
    apply runTracedSteps_one s2nMontmulCode _ _ (.sbbImm8 2 0) 4 _ mont_b14
    · simp only [stepX86State, hm 14 (by decide), ↓reduceIte, Nat.sub_sub]; rfl
    · exact obs_sbbImm8 _ 2 0 4 (by omega)
    apply runTracedSteps_one s2nMontmulCode _ _ (.cmovb 0 10) 4 _ mont_b15
    · simp only [stepX86State, hm 15 (by decide), ↓reduceIte, Nat.sub_sub]; rfl
    · exact obs_cmovb _ 0 10 4 (by omega)
    apply runTracedSteps_one s2nMontmulCode _ _ (.decR 1) 3 _ mont_b16
    · simp only [stepX86State, hm 16 (by decide), ↓reduceIte, Nat.sub_sub]; rfl
    · exact obs_decR _ 1 3 (by omega)
    apply runTracedSteps_one s2nMontmulCode _ _ (.jnzRel8 0xB6) 2 _ mont_b17
    · simp only [stepX86State, hm 17 (by decide), ↓reduceIte, Nat.sub_sub]
      dsimp only [setFin16, u64_xor_self_zero]
      cases ((gpr 1 - 1) == 0) <;> rfl
    · exact obs_jnzRel8 _ 0xB6 2 (by omega)
    dsimp only [runTracedSteps]
    congr 2
    simp only [setFin16, u64_xor_self_zero, Bool.false_eq_true, ↓reduceIte]
    cases of1 <;> rfl
  · dsimp only [setFin16, u64_xor_self_zero]
    exact adx_dual_carry_eq_montStepSpec (gpr 0) (gpr 6) (gpr 9) (gpr 8)
  · intro r hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Specification state carried through `s2nMontmulLoopCert` (`TableLoopCert`). -/
structure MontLoopSpecState where
  acc      : UInt64
  b        : UInt64
  m        : UInt64
  mNegInv  : UInt64
  initMem  : UInt64 → UInt8
  initRsp  : UInt64
  initCallee : Fin 16 → UInt64

/-- Spec step of `s2nMontmulLoopCert`: advances `acc := montStepSpec acc b m mNegInv` while
remembering the loop invariants `(b, m, mNegInv, initMem, initRsp, initCallee)`. -/
@[expose] def montLoopSpecStep (ms : MontLoopSpecState) : MontLoopSpecState :=
  { ms with acc := montStepSpec ms.acc ms.b ms.m ms.mNegInv }

private theorem iterSpec_montLoopSpecStep (ms : MontLoopSpecState) :
    (n : Nat) →
    iterSpec montLoopSpecStep n ms =
      { ms with acc := iterSpec (fun x => montStepSpec x ms.b ms.m ms.mNegInv) n ms.acc }
  | 0 => rfl
  | n + 1 => by
    simp only [iterSpec, iterSpec_montLoopSpecStep ms n, montLoopSpecStep]

/-- Cut-point invariant relation for `s2nMontmulLoopCert`. -/
@[expose] def montLoopRel (rsp0 : UInt64) (exitPc : Nat)
    (bound i : Nat) (s : X86MachineState) (ms : MontLoopSpecState) : Prop :=
  bound < 2 ^ 64 ∧ i ≤ bound ∧
  ms.initRsp = rsp0 ∧
  s.mem = ms.initMem ∧
  s.gpr 4 = rsp0 ∧
  (readMem64 s.mem (UInt64.ofNat rsp0.toNat)).toNat = exitPc ∧
  s.gpr 6 = ms.b ∧
  s.gpr 8 = ms.mNegInv ∧
  s.gpr 1 = UInt64.ofNat (bound - i) ∧
  (∀ r : Fin 16, r = 3 ∨ r = 5 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 → s.gpr r = ms.initCallee r) ∧
  (if i == 0 then
    s.rip = 0 ∧ s.gpr 7 = ms.acc ∧ s.gpr 2 = ms.m ∧ 14 + 18 * bound ≤ s.meter
  else if i < bound then
    s.rip = 11 ∧ s.gpr 0 = ms.acc ∧ s.gpr 9 = ms.m ∧ 10 + 18 * (bound - i) ≤ s.meter
  else
    s.rip = 85 ∧ s.gpr 0 = ms.acc ∧ s.gpr 9 = ms.m ∧ 10 ≤ s.meter)

private theorem montLoopRel_body_step (rsp0 : UInt64) (exitPc bound i : Nat)
    (s : X86MachineState) (ms : MontLoopSpecState)
    (hLt : i < bound) (hRel : montLoopRel rsp0 exitPc bound i s ms) :
    ∃ s',
      montBodyCut s = some (s', if i == 0 then montPrologueObs ++ montBodyObs else montBodyObs) ∧
      montLoopRel rsp0 exitPc bound (i + 1) s' (montLoopSpecStep ms) := by
  rcases hRel with ⟨hBound, hILe, hRspEq, hMemEq, hG4, hRetPc, hB, hMInv, hRcx, hCallee, hStage⟩
  cases i with
  | zero =>
    simp only [beq_self_eq_true, ↓reduceIte, Nat.sub_zero] at hStage hRcx ⊢
    rcases hStage with ⟨hRip0, hG7, hG2, hMeter⟩
    have hPro := s2nMontmul_prologue_steps s hRip0 (by omega)
    have hNe0 : (s.gpr 1 == 0) = false := by
      rw [hRcx]; exact u64_ofNat_pos_ne_zero bound (by omega) hBound
    rw [hNe0] at hPro
    dsimp only [Bool.false_eq_true, ↓reduceIte] at hPro
    obtain ⟨gpr', cf', of', hBody, hRax', hRcx', hG4', hG6', hG8', hG9', hCallee'⟩ :=
      s2nMontmul_body_steps _ rfl (by omega)
    have hComb := runTracedSteps_append (x86ElfTable s2nMontmulCode) 4 18 s _ _ _ _ hPro hBody
    have hDec : s.gpr 1 - 1 = UInt64.ofNat (bound - 1) := by
      rw [hRcx]; exact u64_ofNat_sub_one bound (by omega) hBound
    refine ⟨_, ?_, hBound, by omega, hRspEq, hMemEq, ?_, hRetPc, ?_, ?_, ?_, ?_, ?_⟩
    · unfold montBodyCut
      rw [hRip0]
      exact hComb
    · exact hG4'.trans hG4
    · exact hG6'.trans hB
    · exact hG8'.trans hMInv
    · exact hRcx'.trans hDec
    · intro r hr; exact (hCallee' r hr).trans (hCallee r hr)
    · dsimp only [beq_iff_eq, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, montLoopSpecStep]
      by_cases h1Lt : 1 < bound
      · have hNotZ : ((s.gpr 1 - 1) == 0) = false := by
          rw [hDec]; exact u64_ofNat_pos_ne_zero (bound - 1) (by omega) (by omega)
        simp only [h1Lt, ↓reduceIte, hNotZ, Bool.false_eq_true]
        refine ⟨rfl, ?_, ?_, by omega⟩
        · dsimp only [setFin16] at hRax'
          rw [hG7, hB, hG2, hMInv] at hRax'; exact hRax'
        · exact hG9'.trans hG2
      · have hB1 : bound = 1 := by omega
        have hIsZ : ((s.gpr 1 - 1) == 0) = true := by rw [hDec, hB1]; rfl
        simp only [h1Lt, ↓reduceIte, hIsZ]
        refine ⟨rfl, ?_, ?_, by omega⟩
        · dsimp only [setFin16] at hRax'
          rw [hG7, hB, hG2, hMInv] at hRax'; exact hRax'
        · exact hG9'.trans hG2
  | succ i' =>
    have hNe0 : (i' + 1 == 0) = false := rfl
    simp only [hNe0, Bool.false_eq_true, ↓reduceIte, hLt] at hStage ⊢
    rcases hStage with ⟨hRip11, hG0, hG9, hMeter⟩
    obtain ⟨gpr', cf', of', hBody, hRax', hRcx', hG4', hG6', hG8', hG9', hCallee'⟩ :=
      s2nMontmul_body_steps s hRip11 (by omega)
    have hDec : s.gpr 1 - 1 = UInt64.ofNat (bound - (i' + 2)) := by
      rw [hRcx, u64_ofNat_sub_one (bound - (i' + 1)) (by omega) (by omega)]
      congr 1; omega
    refine ⟨_, ?_, hBound, by omega, hRspEq, hMemEq, ?_, hRetPc, ?_, ?_, ?_, ?_, ?_⟩
    · unfold montBodyCut
      rw [hRip11]
      exact hBody
    · exact hG4'.trans hG4
    · exact hG6'.trans hB
    · exact hG8'.trans hMInv
    · exact hRcx'.trans hDec
    · intro r hr; exact (hCallee' r hr).trans (hCallee r hr)
    · have hNe0' : (i' + 2 == 0) = false := rfl
      dsimp only [montLoopSpecStep]
      simp only [hNe0', Bool.false_eq_true, ↓reduceIte]
      by_cases hNextLt : i' + 2 < bound
      · have hNotZ : ((s.gpr 1 - 1) == 0) = false := by
          rw [hDec]; exact u64_ofNat_pos_ne_zero (bound - (i' + 2)) (by omega) (by omega)
        simp only [hNextLt, ↓reduceIte, hNotZ, Bool.false_eq_true]
        refine ⟨rfl, ?_, ?_, by omega⟩
        · rw [hG0, hB, hG9, hMInv] at hRax'; exact hRax'
        · exact hG9'.trans hG9
      · have hEndEq : bound - (i' + 2) = 0 := by omega
        have hIsZ : ((s.gpr 1 - 1) == 0) = true := by rw [hDec, hEndEq]; rfl
        simp only [hNextLt, ↓reduceIte, hIsZ]
        refine ⟨rfl, ?_, ?_, by omega⟩
        · rw [hG0, hB, hG9, hMInv] at hRax'; exact hRax'
        · exact hG9'.trans hG9

private theorem runTableCuts_mont_tail_eq_traced (rsp0 : UInt64) (exitPc bound : Nat) :
    (rem idx : Nat) → (s sEnd : X86MachineState) → (ms : MontLoopSpecState) →
    (tr : List (IsaStepObs Nat)) →
    0 < idx → idx + rem = bound →
    montLoopRel rsp0 exitPc bound idx s ms →
    runTableCuts montBodyCut rem s = some (sEnd, tr) →
    runTracedSteps (x86ElfTable s2nMontmulSliced.bytes) (18 * rem) s = some (sEnd, tr)
  | 0, _, s, sEnd, _, tr, _, _, _, hRun => hRun
  | rem + 1, idx, s, sEnd, ms, tr, hPos, hSum, hRel, hRun => by
    have hLt : idx < bound := by omega
    have hRip11 : s.rip = 11 := by
      rcases hRel with ⟨_, _, _, _, _, _, _, _, _, _, hStage⟩
      have hNe0 : (idx == 0) = false := by cases idx with | zero => omega | succ _ => rfl
      simp only [hNe0, Bool.false_eq_true, ↓reduceIte, hLt] at hStage
      exact hStage.1
    obtain ⟨s1, hCut1, hRel1⟩ := montLoopRel_body_step rsp0 exitPc bound idx s ms hLt hRel
    unfold runTableCuts at hRun
    rw [hCut1] at hRun
    dsimp only at hRun
    cases hTail : runTableCuts montBodyCut rem s1 with
    | none => rw [hTail] at hRun; cases hRun
    | some pTail =>
      rcases pTail with ⟨s2, tr2⟩
      rw [hTail] at hRun
      injection hRun with hEq
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      have hStep1 : runTracedSteps (x86ElfTable s2nMontmulSliced.bytes) 18 s =
          some (s1, if idx == 0 then montPrologueObs ++ montBodyObs else montBodyObs) := by
        unfold montBodyCut at hCut1
        rw [hRip11] at hCut1
        exact hCut1
      have hStepRest := runTableCuts_mont_tail_eq_traced rsp0 exitPc bound rem (idx + 1)
        s1 s2 (montLoopSpecStep ms) tr2 (by omega) (by omega) hRel1 hTail
      have hComb := runTracedSteps_append (x86ElfTable s2nMontmulSliced.bytes) 18 (18 * rem)
        s s1 s2 _ tr2 hStep1 hStepRest
      rw [show 18 * (rem + 1) = 18 + 18 * rem by omega]
      exact hComb

private theorem runTableCuts_mont_full_eq_traced (rsp0 : UInt64) (exitPc k : Nat)
    (s₀ sLoopEnd : X86MachineState) (m₀ : MontLoopSpecState) (trLoop : List (IsaStepObs Nat))
    (hRel : montLoopRel rsp0 exitPc (k + 1) 0 s₀ m₀)
    (hRun : runTableCuts montBodyCut (k + 1) s₀ = some (sLoopEnd, trLoop)) :
    runTracedSteps (x86ElfTable s2nMontmulSliced.bytes) (4 + 18 * (k + 1)) s₀ = some (sLoopEnd, trLoop) := by
  have hRip0 : s₀.rip = 0 := by
    rcases hRel with ⟨_, _, _, _, _, _, _, _, _, _, hStage⟩
    simp only [beq_self_eq_true, ↓reduceIte] at hStage
    exact hStage.1
  obtain ⟨s1, hCut1, hRel1⟩ := montLoopRel_body_step rsp0 exitPc (k + 1) 0 s₀ m₀ (by omega) hRel
  unfold runTableCuts at hRun
  rw [hCut1] at hRun
  dsimp only at hRun
  cases hTail : runTableCuts montBodyCut k s1 with
  | none => rw [hTail] at hRun; cases hRun
  | some pTail =>
    rcases pTail with ⟨s2, tr2⟩
    rw [hTail] at hRun
    injection hRun with hEq
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    have hStep0 : runTracedSteps (x86ElfTable s2nMontmulSliced.bytes) 22 s₀ =
        some (s1, montPrologueObs ++ montBodyObs) := by
      unfold montBodyCut at hCut1
      rw [hRip0] at hCut1
      exact hCut1
    have hStepRest := runTableCuts_mont_tail_eq_traced rsp0 exitPc (k + 1) k 1
      s1 s2 (montLoopSpecStep m₀) tr2 (by decide) (by omega) hRel1 hTail
    have hComb := runTracedSteps_append (x86ElfTable s2nMontmulSliced.bytes) 22 (18 * k)
      s₀ s1 s2 _ tr2 hStep0 hStepRest
    rw [show 4 + 18 * (k + 1) = 22 + 18 * k by omega]
    exact hComb

/-- **Unrestricted `Aurora.Lift.TableLoopCert` for `"aurora_s2n_montmul_x86_64"` (`s2nMontmulLoopCert`):**
Covers **both** `n = 0` (`JZ +74` early exit, 14 steps) and ALL `n = k + 1 < 2^64` (prologue +
`n` iterations of `MULX`/`ADCX`/`ADOX`/`SUB`/`SBB`/`CMOVB`/`DEC`/`JNZ` + epilogue, `14 + 18 * n`
steps), directly over the sliced ELF64 `.text` bytes `s2nMontmulSliced.bytes`! -/
@[expose] def s2nMontmulLoopCert (rsp0 : UInt64) (exitPc : Nat) :
    TableLoopCert X86MachineState MontLoopSpecState Nat
      (fun trips s => runTracedSteps (x86ElfTable s2nMontmulSliced.bytes) (montStepCount trips) s)
      montBodyCut
      montLoopSpecStep
      (fun _ sF ms =>
        sF.halted = true ∧
        sF.rip = exitPc ∧
        sF.gpr 0 = ms.acc ∧
        sF.gpr 4 = rsp0 + 8 ∧
        sF.mem = ms.initMem ∧
        (∀ r, r ∈ sysvAmd64Cc.calleeSaved → (encodeX86State sF).regs r = ms.initCallee (match r with | .gpr i => i | _ => 0)) ∧
        (∀ r, r ∈ sysvAmd64Cc.scratchZero → (encodeX86State sF).regs r = 0)) where
  zeroSched   := montPrologueObs ++ montEpilogueObs rsp0
  entrySched  := []
  bodySched   := fun i => if i == 0 then montPrologueObs ++ montBodyObs else montBodyObs
  exitSched   := montEpilogueObs rsp0
  zeroClean   := rfl
  entryClean  := rfl
  bodyClean   := fun i => by cases i <;> rfl
  exitClean   := rfl
  LoopRel     := montLoopRel rsp0 exitPc
  zero_cut := by
    intro s₀ m₀ hRel
    rcases hRel with ⟨_, _, hRspEq, hMemEq, hG4, hRetPc, _, _, hRcx, hCallee, hStage⟩
    simp only [beq_self_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero] at hStage
    rcases hStage with ⟨hRip0, hG7, _, hMeter⟩
    have hRcx0 : (s₀.gpr 1 == 0) = true := by rw [hRcx]; rfl
    have hPro := s2nMontmul_prologue_steps s₀ hRip0 (by omega)
    rw [hRcx0] at hPro
    dsimp only [↓reduceIte] at hPro
    have hEpi := run_wipe_epilogue s2nMontmulCode 85 _ rfl (by omega)
      mont_e0 mont_e1 mont_e2 mont_e3 mont_e4 mont_e5 mont_e6 mont_e7 mont_e8 mont_e9 (by decide)
    have hFull := runTracedSteps_append (x86ElfTable s2nMontmulCode) 4 10 s₀ _ _ _ _ hPro hEpi
    refine ⟨_, ?_, rfl, ?_, ?_, ?_, hMemEq, ?_, ?_⟩
    · simpa only [montStepCount, Nat.mul_zero, Nat.add_zero, hG4] using hFull
    · dsimp only [setFin16]; rw [hG4]; exact hRetPc
    · dsimp only [setFin16]; exact hG7
    · dsimp only [setFin16]; rw [hG4]
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr; · exact hCallee 3 (Or.inl rfl)
      rcases List.mem_cons.mp hr with rfl | hr; · exact hCallee 5 (Or.inr (Or.inl rfl))
      rcases List.mem_cons.mp hr with rfl | hr; · exact hCallee 12 (Or.inr (Or.inr (Or.inl rfl)))
      rcases List.mem_cons.mp hr with rfl | hr; · exact hCallee 13 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      rcases List.mem_cons.mp hr with rfl | hr; · exact hCallee 14 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      rcases List.mem_cons.mp hr with rfl | hr; · exact hCallee 15 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      cases hr
    · intro r hr
      rcases List.mem_append.mp hr with hGpr | hYmm
      · rcases List.mem_cons.mp hGpr with rfl | hGpr; · rfl
        rcases List.mem_cons.mp hGpr with rfl | hGpr; · rfl
        rcases List.mem_cons.mp hGpr with rfl | hGpr; · rfl
        rcases List.mem_cons.mp hGpr with rfl | hGpr; · rfl
        rcases List.mem_cons.mp hGpr with rfl | hGpr; · rfl
        rcases List.mem_cons.mp hGpr with rfl | hGpr; · rfl
        rcases List.mem_cons.mp hGpr with rfl | hGpr; · rfl
        rcases List.mem_cons.mp hGpr with rfl | hGpr; · rfl
        cases hGpr
      · rcases List.mem_flatMap.mp hYmm with ⟨i, _, hLane⟩
        rcases List.mem_map.mp hLane with ⟨l, _, rfl⟩
        rcases lane_cases l with rfl | rfl | rfl | rfl <;> rfl
  pos_entry := by
    intro k s₀ m₀ hRel
    refine ⟨s₀, hRel, ?_⟩
    intro sLoopEnd trLoop hLoopRun hRelEnd
    have hLoopTraced := runTableCuts_mont_full_eq_traced rsp0 exitPc k s₀ sLoopEnd m₀ trLoop hRel hLoopRun
    rcases hRelEnd with ⟨_, _, _, hMemE, hG4_E, hRetE, _, _, _, hCalleeE, hStageE⟩
    have hNe0 : (k + 1 == 0) = false := rfl
    have hNotLt : ¬ (k + 1 < k + 1) := Nat.lt_irrefl _
    simp only [hNe0, Bool.false_eq_true, ↓reduceIte, hNotLt] at hStageE
    rcases hStageE with ⟨hRip85, hAccE, _, hMeterE⟩
    have hEpi := run_wipe_epilogue s2nMontmulCode 85 sLoopEnd hRip85 hMeterE
      mont_e0 mont_e1 mont_e2 mont_e3 mont_e4 mont_e5 mont_e6 mont_e7 mont_e8 mont_e9 (by decide)
    have hComb := runTracedSteps_append (x86ElfTable s2nMontmulCode) (4 + 18 * (k + 1)) 10
      s₀ sLoopEnd _ trLoop _ hLoopTraced hEpi
    have hStepsEq : montStepCount (k + 1) = (4 + 18 * (k + 1)) + 10 := by
      unfold montStepCount; omega
    refine ⟨_, ?_, rfl, ?_, ?_, ?_, hMemE, ?_, ?_⟩
    · rw [hStepsEq, List.nil_append]
      simpa only [montEpilogueObs, hG4_E] using hComb
    · dsimp only [setFin16]; rw [hG4_E]; exact hRetE
    · dsimp only [setFin16]; exact hAccE
    · dsimp only [setFin16]; rw [hG4_E]
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr; · exact hCalleeE 3 (Or.inl rfl)
      rcases List.mem_cons.mp hr with rfl | hr; · exact hCalleeE 5 (Or.inr (Or.inl rfl))
      rcases List.mem_cons.mp hr with rfl | hr; · exact hCalleeE 12 (Or.inr (Or.inr (Or.inl rfl)))
      rcases List.mem_cons.mp hr with rfl | hr; · exact hCalleeE 13 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      rcases List.mem_cons.mp hr with rfl | hr; · exact hCalleeE 14 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      rcases List.mem_cons.mp hr with rfl | hr; · exact hCalleeE 15 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      cases hr
    · intro r hr
      rcases List.mem_append.mp hr with hGpr | hYmm
      · rcases List.mem_cons.mp hGpr with rfl | hGpr; · rfl
        rcases List.mem_cons.mp hGpr with rfl | hGpr; · rfl
        rcases List.mem_cons.mp hGpr with rfl | hGpr; · rfl
        rcases List.mem_cons.mp hGpr with rfl | hGpr; · rfl
        rcases List.mem_cons.mp hGpr with rfl | hGpr; · rfl
        rcases List.mem_cons.mp hGpr with rfl | hGpr; · rfl
        rcases List.mem_cons.mp hGpr with rfl | hGpr; · rfl
        rcases List.mem_cons.mp hGpr with rfl | hGpr; · rfl
        cases hGpr
      · rcases List.mem_flatMap.mp hYmm with ⟨i, _, hLane⟩
        rcases List.mem_map.mp hLane with ⟨l, _, rfl⟩
        rcases lane_cases l with rfl | rfl | rfl | rfl <;> rfl
  pos_body := fun bound i s ms hLt hRel =>
    montLoopRel_body_step rsp0 exitPc bound i s ms hLt hRel

private theorem totalObsAccesses_loopSchedule_zero :
    (rem idx : Nat) →
    totalObsAccesses
      (loopObsSchedule (fun i => if i == 0 then montPrologueObs ++ montBodyObs else montBodyObs) rem idx) = 0
  | 0, _ => rfl
  | rem + 1, idx => by
    unfold loopObsSchedule
    rw [totalObsAccesses_append, totalObsAccesses_loopSchedule_zero rem (idx + 1), Nat.add_zero]
    cases idx <;> rfl

private theorem totalObsCommits_loopSchedule_zero :
    (rem idx : Nat) →
    totalObsCommits
      (loopObsSchedule (fun i => if i == 0 then montPrologueObs ++ montBodyObs else montBodyObs) rem idx) = 0
  | 0, _ => rfl
  | rem + 1, idx => by
    unfold loopObsSchedule
    rw [totalObsCommits_append, totalObsCommits_loopSchedule_zero rem (idx + 1), Nat.add_zero]
    cases idx <;> rfl

private theorem mont_fullLoopSchedule_accesses (rsp0 : UInt64) (exitPc n : Nat) :
    totalObsAccesses
      (fullLoopSchedule
        (s2nMontmulLoopCert rsp0 exitPc).zeroSched
        (s2nMontmulLoopCert rsp0 exitPc).entrySched
        (s2nMontmulLoopCert rsp0 exitPc).bodySched
        (s2nMontmulLoopCert rsp0 exitPc).exitSched n) = 1 := by
  cases n with
  | zero => rfl
  | succ k =>
    unfold fullLoopSchedule
    dsimp only [s2nMontmulLoopCert]
    rw [List.nil_append, totalObsAccesses_append, totalObsAccesses_loopSchedule_zero (k + 1) 0, Nat.zero_add]
    rfl

private theorem mont_fullLoopSchedule_commits (rsp0 : UInt64) (exitPc n : Nat) :
    totalObsCommits
      (fullLoopSchedule
        (s2nMontmulLoopCert rsp0 exitPc).zeroSched
        (s2nMontmulLoopCert rsp0 exitPc).entrySched
        (s2nMontmulLoopCert rsp0 exitPc).bodySched
        (s2nMontmulLoopCert rsp0 exitPc).exitSched n) = 0 := by
  cases n with
  | zero => rfl
  | succ k =>
    unfold fullLoopSchedule
    dsimp only [s2nMontmulLoopCert]
    rw [List.nil_append, totalObsCommits_append, totalObsCommits_loopSchedule_zero (k + 1) 0, Nat.zero_add]
    rfl

/-- `@Hid` input semantic type for `"aurora_s2n_montmul_x86_64"`:
relates arbitrary distinct secret tuples `(a₁, b₁, m₁, mNegInv₁)` and `(a₂, b₂, m₂, mNegInv₂)`
with public loop count `n < 2^64` in `rcx`, public `rsp0`, return address `exitPc`, and meter
`14 + 18 * n ≤ meter`. -/
@[expose] def s2nMontmulInSpec (a₁ b₁ m₁ mInv₁ a₂ b₂ m₂ mInv₂ rsp0 : UInt64)
    (n exitPc : Nat) (cellTag : ByteArray) : SemTypeSpec x86ElfSig.Val where
  fipGrade := .uniq
  secrecy  := .hid
  ViewRel  := fun Δ v₁ v₂ =>
    Δ = .exclLeaf (.anchoredCell cellTag) ∧
    n < 2 ^ 64 ∧
    montStepCount n ≤ v₁.meter ∧ montStepCount n ≤ v₂.meter ∧
    v₁.regs (.gpr 7) = a₁ ∧ v₁.regs (.gpr 6) = b₁ ∧ v₁.regs (.gpr 2) = m₁ ∧ v₁.regs (.gpr 8) = mInv₁ ∧
    v₂.regs (.gpr 7) = a₂ ∧ v₂.regs (.gpr 6) = b₂ ∧ v₂.regs (.gpr 2) = m₂ ∧ v₂.regs (.gpr 8) = mInv₂ ∧
    v₁.regs (.gpr 1) = UInt64.ofNat n ∧ v₂.regs (.gpr 1) = UInt64.ofNat n ∧
    v₁.regs (.gpr 4) = rsp0 ∧ v₂.regs (.gpr 4) = rsp0 ∧
    (readMem64 v₁.mem (UInt64.ofNat rsp0.toNat)).toNat = exitPc ∧
    (readMem64 v₂.mem (UInt64.ofNat rsp0.toNat)).toNat = exitPc
  closure_lock_sound := by
    rintro (h | h) <;> cases h

/-- `@Hid` output semantic type for `"aurora_s2n_montmul_x86_64"`:
certifies both executions halt with `rax = iterSpec (montStepSpec _ bᵢ mᵢ mInvᵢ) n aᵢ`,
popped `rsp = rsp0 + 8`, and `flagHalted = 1`. -/
@[expose] def s2nMontmulOutSpec (a₁ b₁ m₁ mInv₁ a₂ b₂ m₂ mInv₂ rsp0 : UInt64)
    (n : Nat) (cellTag : ByteArray) : SemTypeSpec x86ElfSig.Val where
  fipGrade := .uniq
  secrecy  := .hid
  ViewRel  := fun Δ v₁ v₂ =>
    Δ = .exclLeaf (.anchoredCell cellTag) ∧
    v₁.regs (.gpr 0) = iterSpec (fun x => montStepSpec x b₁ m₁ mInv₁) n a₁ ∧
    v₂.regs (.gpr 0) = iterSpec (fun x => montStepSpec x b₂ m₂ mInv₂) n a₂ ∧
    v₁.regs (.gpr 4) = rsp0 + 8 ∧ v₂.regs (.gpr 4) = rsp0 + 8 ∧
    v₁.regs .flagHalted = 1 ∧ v₂.regs .flagHalted = 1
  closure_lock_sound := by
    rintro (h | h) <;> cases h

/-- **ELF64 `s2n-bignum` BMI2/ADX Montgomery Semantic Membership (`elf_x86_s2n_montmul_inhabits_semFn`):**
Lifts `s2nMontmulLoopCert` directly via **`Aurora.Link.sydtv_cert_inhabits_semFn`** to prove the
real 113-byte `.text` slice `"aurora_s2n_montmul_x86_64"` from `verifiedCryptoElf64Image` inhabits
**`Aurora.Link.InhabitsSemFn`** at `@Hid` secrecy for **all** `n < 2^64` (both `n = 0` and `n > 0`),
with `AllObsClean`, secret-independent `IsaStepObs` trace, System-V AMD64 callee-saved & memory
frame preservation, full volatile GPR + `VZEROALL` zeroization, and exact `WcetBudget`. -/
theorem elf_x86_s2n_montmul_inhabits_semFn
    (a₁ b₁ m₁ mInv₁ a₂ b₂ m₂ mInv₂ rsp0 : UInt64)
    (n exitPc : Nat) (cellTag : ByteArray) :
    InhabitsSemFn (x86ElfTable s2nMontmulSliced.bytes) sysvAmd64Cc 0 exitPc
      True
      (s2nMontmulInSpec a₁ b₁ m₁ mInv₁ a₂ b₂ m₂ mInv₂ rsp0 n exitPc cellTag)
      (s2nMontmulOutSpec a₁ b₁ m₁ mInv₁ a₂ b₂ m₂ mInv₂ rsp0 n cellTag)
      { maxSteps := montStepCount n, maxMemAccesses := 1, maxCoins := 0 } := by
  refine sydtv_cert_inhabits_semFn
    (x86ElfTable s2nMontmulSliced.bytes) sysvAmd64Cc 0 exitPc n montStepCount
    montBodyCut montLoopSpecStep _
    (s2nMontmulLoopCert rsp0 exitPc)
    True
    (s2nMontmulInSpec a₁ b₁ m₁ mInv₁ a₂ b₂ m₂ mInv₂ rsp0 n exitPc cellTag)
    (s2nMontmulOutSpec a₁ b₁ m₁ mInv₁ a₂ b₂ m₂ mInv₂ rsp0 n cellTag)
    { maxSteps := montStepCount n, maxMemAccesses := 1, maxCoins := 0 }
    rfl
    (Nat.le_refl _)
    (by rw [mont_fullLoopSchedule_accesses]; exact Nat.le_refl 1)
    (by rw [mont_fullLoopSchedule_commits]; exact Nat.le_refl 0)
    ?_
  intro s₁ s₂ Δ_in _ hPc₁ hPc₂ hIn
  rcases hIn with ⟨hΔ, hNLt, hM₁, hM₂, hA₁, hB₁, hMod₁, hInv₁, hA₂, hB₂, hMod₂, hInv₂,
    hRcx₁, hRcx₂, hRsp₁, hRsp₂, hRet₁, hRet₂⟩
  change s₁.rip = 0 at hPc₁; change s₂.rip = 0 at hPc₂
  let ms₁ : MontLoopSpecState :=
    { acc := a₁, b := b₁, m := m₁, mNegInv := mInv₁,
      initMem := s₁.mem, initRsp := rsp0, initCallee := s₁.gpr }
  let ms₂ : MontLoopSpecState :=
    { acc := a₂, b := b₂, m := m₂, mNegInv := mInv₂,
      initMem := s₂.mem, initRsp := rsp0, initCallee := s₂.gpr }
  have hL₁ : (s2nMontmulLoopCert rsp0 exitPc).LoopRel n 0 s₁ ms₁ := by
    refine ⟨hNLt, Nat.zero_le n, rfl, rfl, hRsp₁, hRet₁, hB₁, hInv₁, ?_, fun _ _ => rfl, ?_⟩
    · rw [Nat.sub_zero]; exact hRcx₁
    · simp only [beq_self_eq_true, ↓reduceIte]; exact ⟨hPc₁, hA₁, hMod₁, hM₁⟩
  have hL₂ : (s2nMontmulLoopCert rsp0 exitPc).LoopRel n 0 s₂ ms₂ := by
    refine ⟨hNLt, Nat.zero_le n, rfl, rfl, hRsp₂, hRet₂, hB₂, hInv₂, ?_, fun _ _ => rfl, ?_⟩
    · rw [Nat.sub_zero]; exact hRcx₂
    · simp only [beq_self_eq_true, ↓reduceIte]; exact ⟨hPc₂, hA₂, hMod₂, hM₂⟩
  refine ⟨ms₁, ms₂, hL₁, hL₂, ?_⟩
  intro s₁' s₂' Δ_frame Δ_tot hSplit _ hPost₁ hPost₂
  rcases hPost₁ with ⟨hHalt₁, hRip₁, hRax₁, hRsp1', hMem₁, hCallee₁, hScratch₁⟩
  rcases hPost₂ with ⟨hHalt₂, hRip₂, hRax₂, hRsp2', hMem₂, hCallee₂, hScratch₂⟩
  rw [iterSpec_montLoopSpecStep] at hRax₁ hRax₂ hCallee₁ hCallee₂ hMem₁ hMem₂
  dsimp only [ms₁, ms₂] at hRax₁ hRax₂ hCallee₁ hCallee₂ hMem₁ hMem₂
  refine ⟨hRip₁, hRip₂, hMem₁, hMem₂, ⟨Δ_in, Δ_tot, hSplit, ?_⟩, ?_, ?_⟩
  · refine ⟨hΔ, hRax₁, hRax₂, hRsp1', hRsp2', ?_, ?_⟩
    · change (if s₁'.halted then (1 : UInt64) else 0) = 1; rw [hHalt₁]; rfl
    · change (if s₂'.halted then (1 : UInt64) else 0) = 1; rw [hHalt₂]; rfl
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨hCallee₁ (.gpr 3) (.head _), hCallee₂ (.gpr 3) (.head _)⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨hCallee₁ (.gpr 5) (.tail _ (.head _)), hCallee₂ (.gpr 5) (.tail _ (.head _))⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨hCallee₁ (.gpr 12) (.tail _ (.tail _ (.head _))), hCallee₂ (.gpr 12) (.tail _ (.tail _ (.head _)))⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨hCallee₁ (.gpr 13) (.tail _ (.tail _ (.tail _ (.head _)))), hCallee₂ (.gpr 13) (.tail _ (.tail _ (.tail _ (.head _))))⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨hCallee₁ (.gpr 14) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), hCallee₂ (.gpr 14) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨hCallee₁ (.gpr 15) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), hCallee₂ (.gpr 15) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))⟩
    cases hr
  · intro r hr
    exact ⟨hScratch₁ r hr, hScratch₂ r hr⟩

/-! ## 7. Closed Gate-4 Non-Vacuous Witnesses for All Mount Predicates -/

/-- Concrete initial x86-64 state at `rip = 0` with Goldilocks prime modulus, `rsp = 0x1000`,
return address `0x4000`, and `n = 2` iterations. -/
@[expose] def witnessMontInitState : X86MachineState where
  gpr    := fun i =>
    match i.val with
    | 1 => 2                  -- rcx = n = 2
    | 2 => 0xffffffff00000001 -- rdx = Goldilocks prime p
    | 4 => 0x1000             -- rsp = 0x1000
    | 6 => 7                  -- rsi = b = 7
    | 7 => 5                  -- rdi = a = 5
    | 8 => 0xfffffffeffffffff -- r8  = -p^{-1} mod 2^64
    | _ => 0
  ymm    := fun _ => Ymm256.zero
  cf     := false
  ofFlag := false
  zf     := false
  mem    := writeMem64 (fun _ => 0) 0x1000 0x4000
  rip    := 0
  halted := false
  meter  := 64

/-- Closed zero-premise Gate-4 witness establishing `montLoopRel` (and `s2nMontmulLoopCert.LoopRel`)
and `MontgomeryModSpec` on concrete Goldilocks inputs (`n = 2`). -/
theorem verifiedElfMount_predicates_witnessed :
    MontgomeryModSpec 0xffffffff00000001 0xfffffffeffffffff ∧
    montLoopRel 0x1000 0x4000 2 0 witnessMontInitState
      { acc := 5, b := 7, m := 0xffffffff00000001, mNegInv := 0xfffffffeffffffff,
        initMem := witnessMontInitState.mem, initRsp := 0x1000,
        initCallee := witnessMontInitState.gpr } := by
  refine ⟨montgomeryModSpec_goldilocks_witness, ?_⟩
  refine ⟨by decide, by decide, rfl, rfl, rfl, by decide, rfl, rfl, rfl, fun _ _ => rfl, ?_⟩
  simp only [beq_self_eq_true, ↓reduceIte]
  exact ⟨rfl, rfl, rfl, by decide⟩

end Aurora.Mounts.VerifiedElfMount
