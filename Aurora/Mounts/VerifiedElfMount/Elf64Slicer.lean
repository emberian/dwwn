module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

/-!
# ELF64 function extraction

Validate x86-64 relocatables, linked images and embedded GNU archive members.
For linked images the section and executable load segment must translate the
symbol to the same file bytes. The exposed symbol offset is section-relative.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

public section

namespace Aurora.Mounts.VerifiedElfMount

/-- During kernel reduction, successive offsets share the preceding list tail. -/
@[expose] def baDrop (bs : ByteArray) : Nat → List UInt8
  | 0 => bs.data.toList
  | n+1 => (baDrop bs n).tail

@[expose] def baGet? (bs : ByteArray) (off : Nat) : Option UInt8 :=
  if off < bs.size then (baDrop bs off).head? else none

@[expose] def baIndex (bs : ByteArray) (off : Nat) : Option UInt8 :=
  if h : off < bs.size then some bs[off] else none

/-- Compiled code uses a direct bounds-checked array read. -/
@[csimp] theorem baGet_csimp : baGet? = baIndex := by
  funext bs off
  have eq : baDrop bs off = bs.data.toList.drop off := by
    induction off with
    | zero => rfl
    | succ i ih => rw [baDrop, ih, List.tail_drop]
  simp only [baGet?, baIndex, eq, List.head?_eq_getElem?, List.getElem?_drop, Nat.add_zero, Array.getElem?_toList]
  split
  · rename_i h; exact getElem?_pos bs.data off h
  · rfl

@[expose] def baGetD (bs : ByteArray) (off : Nat) : UInt8 := (baGet? bs off).getD 0

@[expose] def baReadU16LE (bs : ByteArray) (off : Nat) : Nat :=
  (baGetD bs off).toNat + 256 * (baGetD bs (off + 1)).toNat

@[expose] def baReadU32LE (bs : ByteArray) (off : Nat) : Nat :=
  baReadU16LE bs off + 65536 * baReadU16LE bs (off + 2)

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

theorem baSliceBytes_size (bs : ByteArray) (off len : Nat) :
    (baSliceBytes bs off len).size = len := by
  unfold baSliceBytes
  change (baSliceList bs off len).toArray.size = len
  rw [List.size_toArray]
  exact baSliceList_length bs off len

/-- Structural NUL-terminated C-string byte reader bounded by `fuel`. -/
@[expose] def baReadCStrBytesAux (bs : ByteArray) : Nat → Nat → List UInt8
  | _, 0 => []
  | off, fuel + 1 =>
    let b := baGetD bs off
    if b.toNat == 0 then [] else b :: baReadCStrBytesAux bs (off + 1) fuel

/-- Read NUL-terminated bytes at offset `nameOff` inside string table `[tabOff, tabOff + tabSize)`. -/
@[expose] def baReadCStrBytes (bs : ByteArray) (tabOff tabSize nameOff : Nat) : List UInt8 :=
  if nameOff < tabSize then
    baReadCStrBytesAux bs (tabOff + nameOff) (tabSize - nameOff)
  else
    []

/-- UTF-8 byte encoding of a symbol or section name. -/
@[expose] def asciiBytesOfString (s : String) : List UInt8 :=
  s.toUTF8.data.toList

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

structure Elf64Shdr where
  shName    : Nat
  shType    : Nat
  shFlags   : Nat
  shOffset  : Nat
  shSize    : Nat
  shLink    : Nat
  shInfo    : Nat
  shEntsize : Nat
  deriving DecidableEq, Repr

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

/-- A nonempty program table is an aligned array of 56-byte entries.
    Linked images require one even if their section headers look valid. -/
@[expose] def elf64ProgramTableOk (elf : ByteArray) (kind : Nat) : Bool :=
  let count := baReadU16LE elf 56
  let off := baReadU64LE elf 32
  if count == 0 then kind == 1 && off == 0
  else decide (64 ≤ off ∧ off % 8 = 0 ∧ baReadU16LE elf 54 = 56 ∧ off + count * 56 ≤ elf.size)

/-- Validate the header and both table layouts before reading their entries. -/
@[expose] def parseElf64Ehdr (elf : ByteArray) : Option Elf64Ehdr :=
  if decide (64 ≤ elf.size) then
    let b0 := baGetD elf 0
    let b1 := baGetD elf 1
    let b2 := baGetD elf 2
    let b3 := baGetD elf 3
    let cls := baGetD elf 4
    let dat := baGetD elf 5
    if decide (b0 = 0x7f ∧ b1 = 0x45 ∧ b2 = 0x4c ∧ b3 = 0x46 ∧ cls = 2 ∧ dat = 1) then
      let eType := baReadU16LE elf 16
      let eMachine := baReadU16LE elf 18
      let eShoff := baReadU64LE elf 40
      let eEhsize := baReadU16LE elf 52
      let eShentsize := baReadU16LE elf 58
      let eShnum := baReadU16LE elf 60
      let eShstrndx := baReadU16LE elf 62
      if ((eType == 1 || eType == 2 || eType == 3) && (baGetD elf 6).toNat == 1 &&
          baReadU32LE elf 20 == 1 && decide (64 ≤ eShoff) && eShoff % 8 == 0 &&
          elf64ProgramTableOk elf eType) && eMachine == 0x3E && eEhsize == 64 && eShentsize == 64 &&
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

theorem parseElf64Ehdr_layout (elf : ByteArray) (eh : Elf64Ehdr)
    (ok : parseElf64Ehdr elf = some eh) :
    (eh.eType = 1 ∨ eh.eType = 2 ∨ eh.eType = 3) ∧ eh.eType = baReadU16LE elf 16 ∧
    64 ≤ eh.eShoff ∧ eh.eShoff % 8 = 0 ∧ eh.eShoff + eh.eShnum * 64 ≤ elf.size ∧
    elf64ProgramTableOk elf eh.eType = true := by
  unfold parseElf64Ehdr at ok
  dsimp only at ok
  split at ok
  · split at ok
    · split at ok
      · rename_i hdr
        injection ok with eq
        subst eh
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, or_assoc] at hdr
        obtain ⟨⟨⟨⟨⟨layout, _⟩, _⟩, _⟩, _⟩, bound⟩ := hdr
        obtain ⟨⟨⟨⟨⟨kind, _⟩, _⟩, start⟩, aligned⟩, ph⟩ := layout
        exact ⟨kind, rfl, start, aligned, bound, ph⟩
      · cases ok
    · cases ok
  · cases ok

/-- Each program header used for address translation is an aligned, complete file range. -/
theorem elf64PhdrAt_bounds (elf : ByteArray) (eh : Elf64Ehdr) (i : Nat)
    (ok : parseElf64Ehdr elf = some eh) (idx : i < baReadU16LE elf 56) :
    let pos := baReadU64LE elf 32 + i * 56
    baReadU16LE elf 54 = 56 ∧ 64 ≤ pos ∧ pos % 8 = 0 ∧ pos + 56 ≤ elf.size := by
  obtain ⟨_, _, _, _, _, checked⟩ := parseElf64Ehdr_layout elf eh ok
  unfold elf64ProgramTableOk at checked
  dsimp only at checked ⊢
  split at checked
  · rename_i zero
    rw [beq_iff_eq] at zero
    omega
  · obtain ⟨start, aligned, stride, bound⟩ := of_decide_eq_true checked
    exact ⟨stride, by omega, by omega, by omega⟩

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
      shInfo    := baReadU32LE elf (off + 44)
      shEntsize := baReadU64LE elf (off + 56)
    }
    sh :: parseElf64ShdrsLoop elf n (off + 64)

/-- Parse the full `Elf64_Shdr` section header table of `elf`. -/
@[expose] def parseElf64Shdrs (elf : ByteArray) (eh : Elf64Ehdr) : List Elf64Shdr :=
  parseElf64ShdrsLoop elf eh.eShnum eh.eShoff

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
    if sh.shType == 1 && (sh.shFlags / 2 % 4 == 3) &&
       decide (baReadCStrBytes elf shstrSh.shOffset shstrSh.shSize sh.shName = asciiBytesOfString ".text") &&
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
    if shstrSh.shType == 3 && decide (shstrSh.shOffset + shstrSh.shSize ≤ elf.size) &&
       shstrSh.shSize != 0 && (baGetD elf (shstrSh.shOffset + shstrSh.shSize - 1)).toNat == 0 then
      findElf64TextSectionAux elf shstrSh 0 shdrs
    else none

/-- Prefer a full symbol table, falling back to dynamic symbols on stripped images. -/
@[expose] def findElf64SymtabSection (elf : ByteArray) (shdrs : List Elf64Shdr) : Option Elf64Shdr :=
  let findTab := fun kind => shdrs.find? fun sh =>
    sh.shType == kind && sh.shEntsize == 24 && sh.shSize % 24 == 0 &&
    sh.shOffset % 8 == 0 && decide (sh.shOffset + sh.shSize ≤ elf.size)
  findTab 2 <|> findTab 11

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

structure Elf64Phdr where
  kind : Nat
  flags : Nat
  offset : Nat
  vaddr : Nat
  filesz : Nat
  memsz : Nat
  align : Nat
  deriving DecidableEq, Repr

@[expose] def elf64PhdrAt (elf : ByteArray) (i : Nat) : Elf64Phdr :=
  let p := baReadU64LE elf 32 + i * 56
  ⟨baReadU32LE elf p, baReadU32LE elf (p+4), baReadU64LE elf (p+8),
   baReadU64LE elf (p+16), baReadU64LE elf (p+32), baReadU64LE elf (p+40), baReadU64LE elf (p+48)⟩

/-- PF_X and PT_LOAD, no virtual overflow or BSS bytes, valid ELF alignment.
    Natural-number arithmetic prevents wrapping at the top of the image. -/
@[expose] def elf64LoadMaps (elf : ByteArray) (va len off : Nat) (p : Elf64Phdr) : Prop :=
  p.kind = 1 ∧ p.flags % 2 = 1 ∧ p.filesz ≤ p.memsz ∧ p.offset + p.filesz ≤ elf.size ∧
  p.vaddr + p.memsz ≤ 2^64 ∧ p.vaddr ≤ va ∧ va - p.vaddr + len ≤ p.filesz ∧
  p.offset + (va - p.vaddr) = off ∧
  (p.align ≤ 1 ∨ (p.align = 2 ^ p.align.log2 ∧ p.vaddr % p.align = p.offset % p.align))

instance (elf : ByteArray) (va len off : Nat) (p : Elf64Phdr) :
    Decidable (elf64LoadMaps elf va len off p) := by unfold elf64LoadMaps; infer_instance

@[expose] def elf64SectionBase (elf : ByteArray) (eh : Elf64Ehdr) (idx : Nat) : Nat :=
  if eh.eType == 1 then 0 else baReadU64LE elf (eh.eShoff + idx * 64 + 16)

/-- For ET_REL the symbol is already section-relative. For linked images,
    require an independent program-header witness to its file offset. -/
@[expose] def elf64ImageMaps (elf : ByteArray) (eh : Elf64Ehdr) (va len off : Nat) : Bool :=
  eh.eType == 1 || (List.range (baReadU16LE elf 56)).any fun i =>
    decide (elf64LoadMaps elf va len off (elf64PhdrAt elf i))

/-- Match a named `STT_FUNC` symbol inside `.text` and slice its exact machine-code `ByteArray`. -/
@[expose] def matchElf64FuncSym (elf : ByteArray) (strSh : Elf64Shdr)
    (eh : Elf64Ehdr) (textIdx : Nat) (textSh : Elf64Shdr) (symName : String) :
    List Elf64Sym → Option ElfSlicedFunc
  | [] => none
  | sym :: rest =>
    let addr := elf64SectionBase elf eh textIdx
    let rel := sym.stValue - addr
    if (sym.stInfo.toNat % 16 == 2 && (sym.stInfo.toNat / 16 == 1 || sym.stInfo.toNat / 16 == 2) &&
        sym.stShndx != 0 && decide (sym.stShndx < 0xff00) && !symName.isEmpty &&
        decide (addr ≤ sym.stValue) && sym.stName != 0 && decide (sym.stName < strSh.shSize)) &&
       sym.stShndx == textIdx &&
       decide (0 < sym.stSize) &&
       decide (rel + sym.stSize ≤ textSh.shSize) &&
       decide (textSh.shOffset + textSh.shSize ≤ elf.size) &&
       decide (baReadCStrBytes elf strSh.shOffset strSh.shSize sym.stName = asciiBytesOfString symName) &&
       elf64ImageMaps elf eh (addr + rel) sym.stSize (textSh.shOffset + rel) then
      let fOff := textSh.shOffset + rel
      some {
        symName     := symName
        machine     := eh.eMachine
        textShIndex := textIdx
        textOffset  := textSh.shOffset
        textSize    := textSh.shSize
        symValue    := rel
        symSize     := sym.stSize
        fileOffset  := fOff
        bytes       := baSliceBytes elf fOff sym.stSize
      }
    else
      matchElf64FuncSym elf strSh eh textIdx textSh symName rest

/-- Total ELF64 `.text` + `.symtab` function byte slicer. -/
@[expose] def extractElf64FuncBytes (elf : ByteArray) (symName : String) : Option ElfSlicedFunc :=
  (parseElf64Ehdr elf).bind fun eh =>
  let shdrs := parseElf64Shdrs elf eh
  (findElf64TextSection elf eh shdrs).bind fun txt =>
  (findElf64SymtabSection elf shdrs).bind fun symSh =>
  (listNth? shdrs symSh.shLink).bind fun strSh =>
  -- Reject pending REL/RELA relocations targeting this raw text.
  if strSh.shType == 3 && strSh.shSize != 0 && decide (strSh.shOffset + strSh.shSize ≤ elf.size) &&
      (baGetD elf (strSh.shOffset + strSh.shSize - 1)).toNat == 0 &&
      !(shdrs.any fun sh => (sh.shType == 4 || sh.shType == 9) &&
        sh.shInfo == txt.1 && sh.shSize != 0) then
    let syms := parseElf64SymsLoop elf (symSh.shSize / 24) symSh.shOffset
    matchElf64FuncSym elf strSh eh txt.1 txt.2 symName syms
  else none

private theorem parseElf64Ehdr_machine (elf : ByteArray) (eh : Elf64Ehdr)
    (h : parseElf64Ehdr elf = some eh) :
    eh.eMachine = 0x3E ∧ eh.eiClass = 2 ∧ eh.eiData = 1 ∧
    eh.eEhsize = 64 ∧ eh.eShentsize = 64 ∧
    eh.eShstrndx < eh.eShnum ∧ eh.eShoff + eh.eShnum * 64 ≤ elf.size := by
  unfold parseElf64Ehdr at h
  dsimp only at h
  split at h
  · split at h
    · rename_i hMagic
      split at h
      · rename_i hHdr
        injection h with hEq
        subst hEq
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hMagic hHdr
        rcases hMagic with ⟨_, _, _, _, hCls, hDat⟩
        rcases hHdr with ⟨⟨⟨⟨⟨_, hMach⟩, hEh⟩, hShEnt⟩, hIdx⟩, hBnd⟩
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
      refine ⟨hCond.1.1.1, ?_, hCond.2⟩
      have high : (sh.shFlags &&& 6) / 2 = 3 := by
        rw [Nat.and_div_two]
        exact (Nat.and_two_pow_sub_one_eq_mod (sh.shFlags / 2) 2).trans hCond.1.1.2
      have low : (sh.shFlags &&& 6) % 2 ≠ 1 := fun h =>
        (by decide : 6 % 2 ≠ 1) (Nat.and_mod_two_eq_one.mp h).2
      omega
    · exact findElf64TextSectionAux_props elf shstrSh (idx + 1) rest resIdx textSh h

private theorem findElf64TextSection_props (elf : ByteArray) (eh : Elf64Ehdr)
    (shdrs : List Elf64Shdr) (textIdx : Nat) (textSh : Elf64Shdr)
    (h : findElf64TextSection elf eh shdrs = some (textIdx, textSh)) :
    textSh.shType = 1 ∧ (textSh.shFlags &&& 0x6) = 0x6 ∧ textSh.shOffset + textSh.shSize ≤ elf.size := by
  unfold findElf64TextSection at h
  cases hNth : listNth? shdrs eh.eShstrndx with
  | none => rw [hNth] at h; cases h
  | some shstrSh =>
    simp only [hNth] at h
    split at h
    · exact findElf64TextSectionAux_props elf shstrSh 0 shdrs textIdx textSh h
    · cases h

/-- Split extraction once, retaining the table data used by the matcher. -/
private theorem extractionSource (elf : ByteArray) (symName : String) (fn : ElfSlicedFunc)
    (hOk : extractElf64FuncBytes elf symName = some fn) :
    ∃ eh idx textSh strSh syms, parseElf64Ehdr elf = some eh ∧
      findElf64TextSection elf eh (parseElf64Shdrs elf eh) = some (idx, textSh) ∧
      matchElf64FuncSym elf strSh eh idx textSh symName syms = some fn := by
  unfold extractElf64FuncBytes at hOk
  obtain ⟨eh, he, h⟩ := Option.bind_eq_some_iff.mp hOk
  obtain ⟨txt, ht, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨symSh, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨strSh, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · exact ⟨eh, txt.1, txt.2, strSh, _, he, ht, h⟩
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
    dsimp only at h
    split at h
    · rename_i hCond
      injection h with hFn
      subst hFn
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
      rcases hCond with ⟨⟨⟨⟨⟨⟨_, _⟩, hPos⟩, hInText⟩, hTextInFile⟩, _⟩, _⟩
      let off := textSh.shOffset + (sym.stValue - elf64SectionBase elf eh textIdx)
      have hSz := baSliceBytes_size elf off sym.stSize
      refine ⟨rfl, rfl, rfl, rfl, hPos, hInText, hSz, ?_⟩
      change off + (baSliceBytes elf off sym.stSize).size ≤ elf.size
      unfold off at hSz ⊢
      rw [hSz, Nat.add_assoc]
      exact Nat.le_trans (Nat.add_le_add_left hInText _) hTextInFile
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
  obtain ⟨eh, idx, sh, str, syms, he, ht, hs⟩ := extractionSource elf symName fn hOk
  have props := findElf64TextSection_props elf eh _ idx sh ht
  obtain ⟨hi, ho, hz, hf, hp, hin, hsz, hb⟩ := matchElf64FuncSym_bounds elf str eh idx sh symName syms fn hs
  subst idx
  exact ⟨eh, sh, he, (parseElf64Ehdr_machine elf eh he).1, ht, props.1, props.2.1, ho, hz, hf, hp, hin, hsz, hb⟩

/-- Every successful extraction has exact byte provenance. On ET_EXEC or ET_DYN
    the same bytes are file-backed in an aligned executable segment. -/
theorem extractElf64FuncBytes_mapped (elf : ByteArray) (name : String) (fn : ElfSlicedFunc)
    (ok : extractElf64FuncBytes elf name = some fn) :
    fn.bytes = baSliceBytes elf fn.fileOffset fn.symSize ∧ fn.symName = name ∧
    ∃ eh, parseElf64Ehdr elf = some eh ∧ (eh.eType = 1 ∨
      ∃ i, i < baReadU16LE elf 56 ∧ elf64LoadMaps elf
        (elf64SectionBase elf eh fn.textShIndex + fn.symValue) fn.symSize fn.fileOffset (elf64PhdrAt elf i)) := by
  obtain ⟨eh, idx, sh, str, syms, he, _, hs⟩ := extractionSource elf name fn ok
  induction syms with
  | nil => cases hs
  | cons sym syms ih =>
    unfold matchElf64FuncSym at hs
    dsimp only at hs
    split at hs
    · rename_i cond
      injection hs with eq
      subst fn
      refine ⟨rfl, rfl, eh, he, ?_⟩
      have mapOk := (Bool.and_eq_true_iff.mp cond).2
      simp only [elf64ImageMaps, Bool.or_eq_true, beq_iff_eq, List.any_eq_true,
        List.mem_range, decide_eq_true_eq] at mapOk
      exact mapOk
    · exact ih hs

theorem elf64_truncated_header (elf : ByteArray) (h : elf.size < 64) :
    parseElf64Ehdr elf = none := by
  unfold parseElf64Ehdr
  rw [ite_eq_right (fun p => Nat.not_le_of_lt h (of_decide_eq_true p))]

theorem elf64_corrupt_magic : parseElf64Ehdr (ByteArray.mk (Array.replicate 64 0)) = none := rfl

/-! ## GNU archives with embedded objects -/

@[expose] def arDecimal (field : List UInt8) : Option Nat :=
  let xs := field.dropWhile (fun b => b.toNat == 32)
  let ds := xs.takeWhile (fun b => b.toNat != 32)
  if !ds.isEmpty && ds.all (fun b => 48 ≤ b && b ≤ 57) &&
      (xs.drop ds.length).all (fun b => b.toNat == 32) then
    some (ds.foldl (fun n b => 10 * n + (b.toNat - 48)) 0)
  else none

/-- GNU short names end in a slash. Long names refer to a whole slash-newline
    terminated entry at the start of a line in the preceding double-slash table. -/
@[expose] def arMemberName (field names : List UInt8) : Option (List UInt8) :=
  if field.head?.map UInt8.toNat == some 47 then
    (arDecimal field.tail).bind fun off =>
      let line := (names.drop off).takeWhile fun b => b.toNat != 10
      if (off == 0 || (names.drop (off-1)).head?.map UInt8.toNat == some 10) &&
          line.getLast?.map UInt8.toNat == some 47 &&
          (names.drop (off+line.length)).head?.map UInt8.toNat == some 10 then some line.dropLast
      else none
  else if field.getLast?.map UInt8.toNat == some 47 then some field.dropLast
  else none

/-- Only an exact end of archive releases the result. A valid member followed
    by a truncated header, payload or odd-byte pad fails the entire search. -/
@[expose] def arScan (ar : ByteArray) (name : List UInt8) :
    Nat → Nat → List UInt8 → Option (Nat × Nat) → Option (Nat × Nat)
  | 0, pos, _, found => if pos == ar.size then found else none
  | fuel + 1, pos, names, found =>
    if pos == ar.size then found
    else if pos + 60 ≤ ar.size && baReadU16LE ar (pos + 58) == 0x0a60 then
      (arDecimal (baSliceList ar (pos + 48) 10)).bind fun size =>
        let off := pos + 60
        let next := off + size + size % 2
        if next ≤ ar.size && (size % 2 == 0 || (baGetD ar (off + size)).toNat == 10) then
          let raw := ((baSliceList ar pos 16).reverse.dropWhile (fun b => b.toNat == 32)).reverse
          if decide (raw = [47, 47]) then
            arScan ar name fuel next (ar.extract off (off + size)).data.toList found
          else if decide (raw = [47] ∨ raw = asciiBytesOfString "/SYM64/") then
            arScan ar name fuel next names found
          else
            (arMemberName raw names).bind fun member =>
              arScan ar name fuel next names
                (if found.isNone && decide (member = name) then some (off, size) else found)
        else none
    else none

/-- Member offsets are relative to the enclosing archive. External-file
    archives have a different magic and cannot be resolved from bytes alone. -/
@[expose] def arFindMember (ar : ByteArray) (name : String) : Option (Nat × Nat) :=
  if 8 ≤ ar.size && baReadU64LE ar 0 == 0x0a3e686372613c21 && !name.isEmpty then
    arScan ar (asciiBytesOfString name) (ar.size / 60) 8 [] none
  else none

@[expose] def extractArMemberElf64 (ar : ByteArray) (name : String) : Option ByteArray :=
  (arFindMember ar name).bind fun w =>
    if 68 ≤ w.1 ∧ w.1 % 2 = 0 ∧ w.1 + w.2 + w.2 % 2 ≤ ar.size ∧
        (w.2 % 2 = 0 ∨ (baGetD ar (w.1 + w.2)).toNat = 10) then
      let elf := ar.extract w.1 (w.1 + w.2)
      (parseElf64Ehdr elf).bind fun _ => some elf
    else none

theorem extractArMemberElf64_bounds (ar : ByteArray) (name : String) (elf : ByteArray)
    (ok : extractArMemberElf64 ar name = some elf) :
    ∃ off eh, arFindMember ar name = some (off, elf.size) ∧ parseElf64Ehdr elf = some eh ∧
      68 ≤ off ∧ off % 2 = 0 ∧ off + elf.size + elf.size % 2 ≤ ar.size ∧
      (elf.size % 2 = 0 ∨ (baGetD ar (off + elf.size)).toNat = 10) ∧
      elf = ar.extract off (off + elf.size) := by
  unfold extractArMemberElf64 at ok
  obtain ⟨⟨off, len⟩, found, h⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at h
  split at h
  · rename_i bounds
    obtain ⟨eh, parse, h⟩ := Option.bind_eq_some_iff.mp h
    injection h with eq
    subst elf
    have sz : (ar.extract off (off + len)).size = len := by
      rw [ByteArray.size_extract]; omega
    rw [sz]
    exact ⟨off, eh, found, parse, bounds.1, bounds.2.1, bounds.2.2.1, bounds.2.2.2, rfl⟩
  · cases h

/-- Extract an actual member's symbol. File offsets in the result are
    member-relative, so archive clients add the member offset once. -/
@[expose] def extractArFuncBytes (ar : ByteArray) (name sym : String) : Option ElfSlicedFunc :=
  (extractArMemberElf64 ar name).bind fun elf => extractElf64FuncBytes elf sym

theorem extractArFuncBytes_bounds (ar : ByteArray) (name sym : String) (fn : ElfSlicedFunc)
    (ok : extractArFuncBytes ar name sym = some fn) :
    ∃ off elf, arFindMember ar name = some (off, elf.size) ∧ off % 2 = 0 ∧
      elf = ar.extract off (off + elf.size) ∧ fn.bytes = baSliceBytes elf fn.fileOffset fn.symSize ∧
      0 < fn.symSize ∧ fn.bytes.size = fn.symSize ∧ off + fn.fileOffset + fn.bytes.size ≤ ar.size := by
  obtain ⟨elf, member, parsed⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨off, _, found, _, _, even, fits, _, slice⟩ := extractArMemberElf64_bounds ar name elf member
  obtain ⟨_, _, _, _, _, _, _, _, _, _, pos, _, len, bound⟩ :=
    extractElf64FuncBytes_in_text_bounds elf sym fn parsed
  exact ⟨off, elf, found, even, slice, (extractElf64FuncBytes_mapped elf sym fn parsed).1, pos, len, by omega⟩

@[expose] def oddArchive (tail : List UInt8) : ByteArray :=
  ByteArray.mk ((asciiBytesOfString "!<arch>\nx/" ++ List.replicate 46 32 ++ [49] ++
    List.replicate 9 32 ++ [96, 10, 65] ++ tail).toArray)

theorem ar_requires_exact_padding :
    arFindMember (oddArchive [10]) "x" = some (68, 1) ∧
    arFindMember (oddArchive []) "x" = none ∧ arFindMember (oddArchive [0]) "x" = none ∧
    arFindMember (oddArchive [10, 0]) "x" = none := ⟨rfl, rfl, rfl, rfl⟩

/-- A GNU extended-name offset identifies the beginning of a whole line. -/
theorem ar_resolves_long_names :
    let names := asciiBytesOfString "a.o/\na_long_object_name.o/\n"
    arMemberName [47, 53] names = some (asciiBytesOfString "a_long_object_name.o") ∧
    arMemberName [47, 54] names = none := ⟨rfl, rfl⟩

theorem ar_rejects_corrupt_header :
    arFindMember (ByteArray.mk ((asciiBytesOfString "!<arch>\nx/" ++ List.replicate 46 32 ++
      [49] ++ List.replicate 9 32 ++ [0, 10, 65, 10]).toArray)) "x" = none := rfl

end Aurora.Mounts.VerifiedElfMount
