module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.LiveSlotBytes
public import Aurora.Target.ChainPackageDefs

/-!
# Strict SIMD-0189 sBPFv3 ELF images

The same little-endian loads used for instruction fetch read the ELF fields here.
The structural parser follows `Svm.Elf.peekStrict` and the extracted image follows
`Svm.Elf.loadStrict`. The version check belongs to `Svm.Elf.readVersion`, before
dispatch to the strict parser. Neither loader proves ISA or syscall admissibility.
-/

set_option autoImplicit false

public section

namespace Aurora.Target.ChainPackage
open Aurora.Mounts.SvmMount
open Aurora.Target.SbpfV3

namespace StrictElf

/-- Encode the low `n` bytes. Used only for fields of up to eight bytes. -/
@[expose] def le : Nat → Nat → ByteArray
  | 0, _ => .empty
  | n+1, x => ByteArray.mk #[x.toUInt8] ++ le n (x / 256)

theorem size_le (n x : Nat) : (le n x).size = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [le, ByteArray.size_append, ih]
    exact Nat.one_add n

private theorem get_skip (a b : ByteArray) (i : Nat) (h : a.size ≤ i) :
    (a ++ b).get! i = b.get! (i - a.size) := by
  change (a ++ b).data[i]! = b.data[i - a.size]!
  by_cases hs : i < (a ++ b).size
  · have hb : i - a.size < b.size := by rw [ByteArray.size_append] at hs; omega
    rw [getElem!_pos (a ++ b).data i hs, getElem!_pos b.data (i - a.size) hb]
    exact ByteArray.getElem_append_right (a := a) (b := b) (h := hs) h
  · have hb : ¬ i - a.size < b.size := by rw [ByteArray.size_append] at hs; omega
    rw [getElem!_neg (a ++ b).data i hs, getElem!_neg b.data (i - a.size) hb]

theorem load_skip (a b : ByteArray) (i n : Nat) (h : a.size ≤ i) :
    loadLE (a ++ b) i n = loadLE b (i - a.size) n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [loadLE, loadLE, get_skip _ _ _ h, ih (i + 1) (by omega)]
    rw [show i + 1 - a.size = i - a.size + 1 from by omega]

/-- A complete field round-trips independently of everything following it. -/
theorem load_le (n x : Nat) (bs : ByteArray) (h : x < 256 ^ n) :
    loadLE (le n x ++ bs) 0 n = x := by
  induction n generalizing x with
  | zero => rw [Nat.pow_zero] at h; rw [loadLE]; omega
  | succ n ih =>
    rw [Nat.pow_succ'] at h
    rw [le, ByteArray.append_assoc, loadLE, load_skip _ _ _ _ (Nat.le_refl 1)]
    have head (b : ByteArray) : (ByteArray.mk #[x.toUInt8] ++ b).get! 0 = x.toUInt8 := by
      change (ByteArray.mk #[x.toUInt8] ++ b).data[0]! = _
      let a := ByteArray.mk #[x.toUInt8]
      have hs : 0 < (a ++ b).size := by rw [ByteArray.size_append]; exact Nat.add_pos_left (Nat.lt_succ_self 0) _
      rw [getElem!_pos (a ++ b).data 0 hs]
      exact ByteArray.getElem_append_left (a := a) (b := b) (h := hs) (Nat.lt_succ_self 0)
    rw [head]
    change x % 256 + 256 * loadLE (le n (x / 256) ++ bs) 0 n = x
    rw [ih _ (Nat.div_lt_of_lt_mul h), Nat.mod_add_div]

/-- No section table or relocations. The entry point is the first instruction. -/
@[expose] def ehdr (count : Nat) : ByteArray :=
  le 4 elfMagicU32.toNat ++ le 1 elfClass64.toNat ++ le 1 elfDataLsb.toNat ++
  le 1 evCurrent.toNat ++ le 1 osabiNone.toNat ++ le 8 0 ++
  le 2 etDyn.toNat ++ le 2 emBpf.toNat ++ le 4 evCurrent.toNat ++
  le 8 mmBytecodeVaddr.toNat ++ le 8 ehdrBytes ++ le 8 0 ++
  le 4 sbpfV3Flags.toNat ++ le 2 ehdrBytes ++ le 2 phdrBytes ++ le 2 count ++
  le 2 0 ++ le 2 0 ++ le 2 0

/-- Physical and virtual addresses match. File and memory sizes match. -/
@[expose] def phdr (flags addr off len : Nat) : ByteArray :=
  le 4 ptLoad.toNat ++ le 4 flags ++ le 8 off ++ le 8 addr ++
  le 8 addr ++ le 8 len ++ le 8 len ++ le 8 8

theorem size_ehdr (count : Nat) : (ehdr count).size = ehdrBytes := by
  simp only [ehdr, ByteArray.size_append, size_le]; rfl

theorem size_phdr (flags addr off len : Nat) : (phdr flags addr off len).size = phdrBytes := by
  simp only [phdr, ByteArray.size_append, size_le]; rfl

/-- Fields consulted by the strict parser. It ignores e_type, e_shoff, the
section counts and sizes, and handles e_flags separately at dispatch. -/
@[expose] def validHeader (b : ByteArray) : Bool :=
  loadLE b 0 4 == elfMagicU32.toNat && loadLE b 4 1 == elfClass64.toNat &&
  loadLE b 5 1 == elfDataLsb.toNat && loadLE b 6 1 == evCurrent.toNat &&
  loadLE b 7 1 == osabiNone.toNat && loadLE b 8 8 == 0 &&
  loadLE b 18 2 == emBpf.toNat && loadLE b 20 4 == evCurrent.toNat &&
  loadLE b 32 8 == ehdrBytes && loadLE b 52 2 == ehdrBytes && loadLE b 54 2 == phdrBytes

structure Phdr where
  kind : Nat
  flags : Nat
  offset : Nat
  vaddr : Nat
  paddr : Nat
  filesz : Nat
  memsz : Nat

@[expose] def readPhdr (b : ByteArray) (i : Nat) : Phdr :=
  ⟨loadLE b i 4, loadLE b (i+4) 4, loadLE b (i+8) 8, loadLE b (i+16) 8,
   loadLE b (i+24) 8, loadLE b (i+32) 8, loadLE b (i+40) 8⟩

/-- All checks in the strict parser's per-segment loop, including the strict
offset comparison even when `filesz = 0`. -/
@[expose] def Phdr.valid (p : Phdr) (sz flags addr off : Nat) : Bool :=
  decide (p.kind = ptLoad.toNat ∧ p.flags = flags ∧ p.offset = off ∧ p.offset < sz ∧
    p.offset % 8 = 0 ∧ p.vaddr = addr ∧ p.paddr = addr ∧ p.filesz = p.memsz ∧
    p.filesz ≤ sz - p.offset ∧ p.filesz % 8 = 0 ∧ p.memsz < 2^32)

/-- The entry point must name a whole aligned instruction. -/
@[expose] def finish (b : ByteArray) (start roSize entry : Nat) (p : Phdr) :
    Option StrictSbpfImage :=
  let last := (entry + 7) % 2^64
  if p.valid b.size pfExec.toNat mmBytecodeVaddr.toNat (start + roSize) ∧
      p.vaddr ≤ last ∧ last < p.vaddr + p.memsz ∧ entry % 8 = 0 then
    some ⟨b.extract start (start + roSize), b.extract p.offset (p.offset + p.filesz),
      (entry - p.vaddr) / 8⟩
  else none

/-- The first header selects one or two segments. Extra headers, if present,
occupy table space without being checked. The u16 count and validated u32
sizes keep the table and segment offset additions below saturation. -/
@[expose] def segments (b : ByteArray) (count entry : Nat) : Option StrictSbpfImage :=
  let start := ehdrBytes + count * phdrBytes
  if count = 0 ∨ start > b.size then none else
  let first := readPhdr b ehdrBytes
  if first.flags = pfRead.toNat then
    if count < 2 ∨ first.valid b.size pfRead.toNat 0 start = false then none else
    finish b start first.memsz entry (readPhdr b (ehdrBytes + phdrBytes))
  else
    finish b start 0 entry first

@[expose] def emit (ro code : ByteArray) : ByteArray :=
  let table :=
    if ro.size = 0 then
      ehdr 1 ++ phdr pfExec.toNat mmBytecodeVaddr.toNat (ehdrBytes + phdrBytes) code.size
    else
      let start := ehdrBytes + 2 * phdrBytes
      ehdr 2 ++ phdr pfRead.toNat 0 start ro.size ++
        phdr pfExec.toNat mmBytecodeVaddr.toNat (start + ro.size) code.size
  table ++ (ro ++ code)

end StrictElf

open StrictElf

/-- Fail closed before serializing any segment whose length would be truncated
or refused by the loader. An empty result is never a loadable file. -/
@[expose] def emitStrictSbpfV3Elf (rodata : List UInt8) (insns : List SbpfInsn) : ByteArray :=
  if rodata.length % 8 = 0 ∧ rodata.length < 2^32 ∧ insns ≠ [] ∧ 8 * insns.length < 2^32 then
    emit ⟨rodata.toArray⟩ ⟨(encodeProg insns).toArray⟩
  else .empty

/-- Strict structural checks and image extraction, independent of version dispatch. -/
@[expose] def peekStrictSbpfV3 (b : ByteArray) : Option StrictSbpfImage :=
  if b.size < ehdrBytes then none else
  if validHeader b then segments b (loadLE b 56 2) (loadLE b 24 8) else none

/-- Dispatch only for sBPF version 3. -/
@[expose] def loadStrictSbpfV3 (b : ByteArray) : Option StrictSbpfImage :=
  if b.size < 52 then none else
  if loadLE b 48 4 = sbpfV3Flags.toNat then peekStrictSbpfV3 b else none

namespace StrictElf

private theorem skip_field (n x : Nat) (b : ByteArray) (i k : Nat) (h : n ≤ i) :
    loadLE (le n x ++ b) i k = loadLE b (i - n) k := by
  rw [load_skip _ _ _ _ (by rw [size_le]; exact h), size_le]

private theorem read_field (n x : Nat) (bs : ByteArray) (i : Nat)
    (h : i = 0) (hx : x < 256 ^ n) : loadLE (le n x ++ bs) i n = x :=
  h ▸ load_le n x bs hx

private theorem read_header (count : Nat) (tail : ByteArray) (h : count < 256^2) :
    let b := ehdr count ++ tail
    validHeader b = true ∧ loadLE b 24 8 = mmBytecodeVaddr.toNat ∧
    loadLE b 48 4 = sbpfV3Flags.toNat ∧ loadLE b 56 2 = count := by
  intro b
  simp (disch := first | assumption | decide) only
    [b, validHeader, ehdr, ByteArray.append_assoc, skip_field, read_field]
  exact ⟨rfl, trivial, trivial, trivial⟩

/-- Fields outside the strict check set are still conventional ELF64 metadata.
In order, these are e_type, e_shoff, e_shentsize, e_shnum and e_shstrndx. -/
theorem ehdr_metadata (count : Nat) (tail : ByteArray) :
    let b := ehdr count ++ tail
    loadLE b 16 2 = etDyn.toNat ∧ loadLE b 40 8 = 0 ∧
    loadLE b 58 2 = 0 ∧ loadLE b 60 2 = 0 ∧ loadLE b 62 2 = 0 := by
  simp (disch := decide) only [ehdr, ByteArray.append_assoc, skip_field, read_field, and_true]

/-- The final field of each program header is an eight-byte alignment. -/
theorem phdr_align (flags addr off len : Nat) (tail : ByteArray) :
    loadLE (phdr flags addr off len ++ tail) 48 8 = 8 := by
  simp (disch := decide) only [phdr, ByteArray.append_assoc, skip_field, read_field]

private theorem read_phdr (flags addr off len : Nat) (tail : ByteArray)
    (hf : flags < 256^4) (ha : addr < 256^8) (ho : off < 256^8) (hl : len < 256^8) :
    readPhdr (phdr flags addr off len ++ tail) 0 =
      ⟨ptLoad.toNat, flags, off, addr, addr, len, len⟩ := by
  simp (disch := first | assumption | decide) only
    [readPhdr, Nat.zero_add, phdr, ByteArray.append_assoc, skip_field, read_field]

private theorem read_skip (a b : ByteArray) (i : Nat) (h : a.size ≤ i) :
    readPhdr (a ++ b) i = readPhdr b (i - a.size) := by
  simp (disch := omega) only [readPhdr, load_skip]
  congr 2 <;> omega

private theorem finish_eq (table ro code : ByteArray) (off : Nat)
    (hs : table.size = off) (ha : (off + ro.size) % 8 = 0)
    (hp : 0 < code.size) (hc : code.size % 8 = 0) (hu : code.size < 2^32) :
    finish (table ++ (ro ++ code)) off ro.size mmBytecodeVaddr.toNat
      ⟨ptLoad.toNat, pfExec.toNat, off + ro.size, mmBytecodeVaddr.toNat,
        mmBytecodeVaddr.toNat, code.size, code.size⟩ = some ⟨ro, code, 0⟩ := by
  have hv : mmBytecodeVaddr.toNat = 2^32 := rfl
  unfold finish
  dsimp only
  rw [ite_eq_left]
  · subst off
    rw [show table.size = table.size + 0 from rfl]
    simp only [Nat.add_assoc, Nat.zero_add, ByteArray.extract_append_size_add]
    rw [ByteArray.extract_append_eq_left rfl, ByteArray.extract_append_eq_right rfl rfl]
    rfl
  · simp only [Phdr.valid, decide_eq_true_eq, ByteArray.size_append, hv, ha, hc, hu, true_and, and_true]
    omega

private theorem first_phdr (count flags addr off len : Nat) (tail : ByteArray)
    (hf : flags < 256^4) (ha : addr < 256^8) (ho : off < 256^8) (hl : len < 256^8) :
    readPhdr (ehdr count ++ (phdr flags addr off len ++ tail)) ehdrBytes =
      ⟨ptLoad.toNat, flags, off, addr, addr, len, len⟩ := by
  rw [read_skip _ _ _ (Nat.le_of_eq (size_ehdr count)), size_ehdr, Nat.sub_self]
  exact read_phdr _ _ _ _ _ hf ha ho hl

private theorem second_phdr (roLen len : Nat) (tail : ByteArray)
    (hr : roLen < 2^32) (hl : len < 2^32) :
    readPhdr (ehdr 2 ++ (phdr pfRead.toNat 0 176 roLen ++
      (phdr pfExec.toNat mmBytecodeVaddr.toNat (176 + roLen) len ++ tail)))
        (ehdrBytes + phdrBytes) =
      ⟨ptLoad.toNat, pfExec.toNat, 176 + roLen, mmBytecodeVaddr.toNat,
        mmBytecodeVaddr.toNat, len, len⟩ := by
  rw [read_skip _ _ _ (by rw [size_ehdr]; omega), size_ehdr, Nat.add_sub_cancel_left,
      read_skip _ _ _ (Nat.le_of_eq (size_phdr ..)), size_phdr, Nat.sub_self]
  exact read_phdr _ _ _ _ _ (by decide) (by decide) (by omega) (by omega)

private theorem dispatch (count : Nat) (tail : ByteArray) (h : count < 256^2) :
    let b := ehdr count ++ tail
    peekStrictSbpfV3 b = segments b count mmBytecodeVaddr.toNat ∧
    loadStrictSbpfV3 b = peekStrictSbpfV3 b := by
  intro b
  obtain ⟨hh, he, hf, hc⟩ := read_header count tail h
  have hb : ehdrBytes ≤ b.size := by rw [ByteArray.size_append, size_ehdr]; omega
  constructor
  · rw [peekStrictSbpfV3, ite_eq_right (Nat.not_lt.mpr hb), ite_eq_left hh, he, hc]
  · rw [loadStrictSbpfV3, ite_eq_right (Nat.not_lt.mpr (Nat.le_trans (by decide) hb)), ite_eq_left hf]

private theorem no_ro (code : ByteArray) (hp : 0 < code.size) (hc : code.size % 8 = 0)
    (hu : code.size < 2^32) :
    let b := emit .empty code
    peekStrictSbpfV3 b = some ⟨.empty, code, 0⟩ ∧ loadStrictSbpfV3 b = peekStrictSbpfV3 b := by
  simp only [emit, ByteArray.size_empty, ↓reduceIte, ByteArray.append_assoc]
  refine ⟨?_, (dispatch 1 _ (by decide)).2⟩
  rw [(dispatch 1 _ (by decide)).1, segments]
  dsimp only
  rw [ite_eq_right, first_phdr _ _ _ _ _ _ (by decide) (by decide) (by decide) (by omega),
      ite_eq_right (show pfExec.toNat ≠ pfRead.toNat by decide)]
  · rw [← ByteArray.append_assoc]
    refine finish_eq _ .empty code 120 ?_
      (by decide) hp hc hu
    rw [ByteArray.size_append, size_ehdr, size_phdr]; rfl
  · simp only [ByteArray.size_append, size_ehdr, size_phdr, ehdrBytes, phdrBytes]
    omega

private theorem with_ro (ro code : ByteArray) (hr : ro.size ≠ 0)
    (ha : ro.size % 8 = 0) (hy : ro.size < 2^32)
    (hp : 0 < code.size) (hc : code.size % 8 = 0) (hu : code.size < 2^32) :
    let b := emit ro code
    peekStrictSbpfV3 b = some ⟨ro, code, 0⟩ ∧ loadStrictSbpfV3 b = peekStrictSbpfV3 b := by
  simp only [emit, hr, ↓reduceIte, ByteArray.append_assoc]
  refine ⟨?_, (dispatch 2 _ (by decide)).2⟩
  rw [(dispatch 2 _ (by decide)).1, segments]
  dsimp only
  rw [ite_eq_right, first_phdr _ _ _ _ _ _ (by decide) (by decide) (by decide) (by omega),
      ite_eq_left rfl]
  · rw [ite_eq_right, show ehdrBytes + 2 * phdrBytes = 176 from rfl, second_phdr _ _ _ hy hu]
    · rw [← ByteArray.append_assoc, ← ByteArray.append_assoc]
      refine finish_eq _ ro code 176 ?_ (by omega) hp hc hu
      rw [ByteArray.size_append, ByteArray.size_append, size_ehdr, size_phdr, size_phdr]
      rfl
    · simp only [Phdr.valid, ByteArray.size_append, size_ehdr, size_phdr, ehdrBytes, phdrBytes,
        decide_eq_false_iff_not, true_and, and_true, ha, hy]
      omega
  · simp only [ByteArray.size_append, size_ehdr, size_phdr, ehdrBytes, phdrBytes]
    omega

end StrictElf

private theorem emit_roundtrip (rodata : List UInt8) (insns : List SbpfInsn)
    (ha : rodata.length % 8 = 0) (hr : rodata.length < 2^32)
    (hn : insns ≠ []) (ht : 8 * insns.length < 2^32) :
    let b := emitStrictSbpfV3Elf rodata insns
    peekStrictSbpfV3 b = some ⟨⟨rodata.toArray⟩, ⟨(encodeProg insns).toArray⟩, 0⟩ ∧
      loadStrictSbpfV3 b = peekStrictSbpfV3 b := by
  rw [emitStrictSbpfV3Elf, ite_eq_left ⟨ha, hr, hn, ht⟩]
  let code := ByteArray.mk (encodeProg insns).toArray
  have hs : code.size = 8 * insns.length :=
    (List.size_toArray ..).trans (encodeProgBytes_length_eq insns)
  have hp : 0 < code.size := by rw [hs]; exact Nat.mul_pos (by decide) (List.length_pos_iff.mpr hn)
  have hc : code.size % 8 = 0 := by rw [hs, Nat.mul_mod_right]
  have hu : code.size < 2^32 := hs ▸ ht
  cases rodata with
  | nil => exact no_ro code hp hc hu
  | cons r rs =>
    have hs' : (ByteArray.mk (r :: rs).toArray).size = (r :: rs).length := List.size_toArray ..
    exact with_ro _ code (by rw [hs', List.length_cons]; omega) (by rw [hs']; exact ha)
      (by rw [hs']; exact hr) hp hc hu

/-- The strict loader checks the 4 GiB bound independently for *both* segments.
Both payloads are recovered byte-for-byte and the initial PC is zero. -/
theorem emitStrictSbpfV3Elf_loads_strict (rodata : List UInt8) (insns : List SbpfInsn)
    (ha : rodata.length % 8 = 0) (hr : rodata.length < 2^32)
    (hn : insns ≠ []) (ht : 8 * insns.length < 2^32) :
    peekStrictSbpfV3 (emitStrictSbpfV3Elf rodata insns) =
      some ⟨⟨rodata.toArray⟩, ⟨(encodeProg insns).toArray⟩, 0⟩ :=
  (emit_roundtrip rodata insns ha hr hn ht).1

/-- The version-gated loader additionally verifies the v3 dispatch field. -/
theorem loadStrictSbpfV3_emit (rodata : List UInt8) (insns : List SbpfInsn)
    (ha : rodata.length % 8 = 0) (hr : rodata.length < 2^32)
    (hn : insns ≠ []) (ht : 8 * insns.length < 2^32) :
    loadStrictSbpfV3 (emitStrictSbpfV3Elf rodata insns) =
      some ⟨⟨rodata.toArray⟩, ⟨(encodeProg insns).toArray⟩, 0⟩ :=
  let h := emit_roundtrip rodata insns ha hr hn ht
  h.2.trans h.1

private theorem StrictElf.finish_sizes (b : ByteArray) (start roSize entry : Nat) (p : Phdr)
    (img : StrictSbpfImage) (hr : roSize < 2^32 ∧ roSize % 8 = 0)
    (h : finish b start roSize entry p = some img) :
    img.rodataBytes.size < 2^32 ∧ img.rodataBytes.size % 8 = 0 ∧
    img.bytecodeBytes.size < 2^32 ∧ img.bytecodeBytes.size % 8 = 0 ∧
    0 < img.bytecodeBytes.size := by
  dsimp only [finish] at h
  split at h
  · next hv =>
    cases h
    rw [Phdr.valid, decide_eq_true_eq] at hv
    obtain ⟨⟨_, _, off, inside, _, _, _, same, fits, aligned, small⟩, lo, hi, _⟩ := hv
    have roEnd : start + roSize ≤ b.size := off ▸ Nat.le_of_lt inside
    have textEnd := Nat.add_le_of_le_sub' (Nat.le_of_lt inside) fits
    have nonempty := Nat.pos_of_lt_add_right (Nat.lt_of_le_of_lt lo hi)
    simp only [ByteArray.size_extract, Nat.min_eq_left roEnd, Nat.min_eq_left textEnd,
      Nat.add_sub_cancel_left]
    exact ⟨hr.1, hr.2, same.symm ▸ small, aligned, same.symm ▸ nonempty⟩
  · contradiction

/-- Every accepted file has representable segments and at least one whole
instruction, including files produced by other toolchains. -/
theorem peekStrictSbpfV3_sizes (b : ByteArray) (img : StrictSbpfImage)
    (h : peekStrictSbpfV3 b = some img) :
    img.rodataBytes.size < 2^32 ∧ img.rodataBytes.size % 8 = 0 ∧
    img.bytecodeBytes.size < 2^32 ∧ img.bytecodeBytes.size % 8 = 0 ∧
    0 < img.bytecodeBytes.size := by
  unfold peekStrictSbpfV3 at h
  split at h
  · contradiction
  split at h
  · unfold segments at h
    dsimp only at h
    split at h
    · contradiction
    split at h
    · split at h
      · contradiction
      · next hv =>
        apply StrictElf.finish_sizes _ _ _ _ _ _ _ h
        simp only [Phdr.valid, decide_eq_false_iff_not, not_or] at hv
        obtain ⟨_, _, _, _, _, _, _, same, _, aligned, small⟩ := Decidable.of_not_not hv.2
        exact ⟨small, same ▸ aligned⟩
    · exact StrictElf.finish_sizes _ _ _ _ _ _ (by decide) h
  · contradiction

/-- Exact artifact length, including one or two program headers and no implicit padding. -/
theorem emitStrictSbpfV3Elf_size (rodata : List UInt8) (insns : List SbpfInsn)
    (ha : rodata.length % 8 = 0) (hr : rodata.length < 2^32)
    (hn : insns ≠ []) (ht : 8 * insns.length < 2^32) :
    (emitStrictSbpfV3Elf rodata insns).size =
      (if rodata = [] then 120 else 176) + rodata.length + 8 * insns.length := by
  rw [emitStrictSbpfV3Elf, ite_eq_left ⟨ha, hr, hn, ht⟩]
  have size (xs : List UInt8) : (ByteArray.mk xs.toArray).size = xs.length := List.size_toArray ..
  simp only [emit, ByteArray.size_append, size rodata, size (encodeProg insns),
    List.length_eq_zero_iff, encodeProgBytes_length_eq]
  split <;> simp only [ByteArray.size_append, size_ehdr, size_phdr, ehdrBytes, phdrBytes] <;> omega

/-- Exactly the encodable input domain. In particular, empty text,
unaligned rodata and *either* oversized segment fail closed. -/
theorem loadStrictSbpfV3_emit_iff (rodata : List UInt8) (insns : List SbpfInsn) :
    (loadStrictSbpfV3 (emitStrictSbpfV3Elf rodata insns)).isSome = true ↔
      rodata.length % 8 = 0 ∧ rodata.length < 2^32 ∧ insns ≠ [] ∧ 8 * insns.length < 2^32 := by
  constructor
  · intro h
    unfold emitStrictSbpfV3Elf at h
    split at h
    · assumption
    · contradiction
  · rintro ⟨ha, hr, hn, ht⟩
    rw [loadStrictSbpfV3_emit _ _ ha hr hn ht]
    rfl

/-- Decode the actual text segment into the instruction words used by SvmMount. -/
@[expose] def StrictSbpfImage.words (img : StrictSbpfImage) : List UInt64 :=
  let raw := img.bytecodeBytes
  (List.range (raw.size / 8)).map fun i => loadLE64 raw (8*i) 8

/-- The loaded image supplies the original instruction words to the VM. -/
theorem loadStrictSbpfV3_words (rodata : List UInt8) (insns : List SbpfInsn)
    (ha : rodata.length % 8 = 0) (hr : rodata.length < 2^32)
    (hn : insns ≠ []) (ht : 8 * insns.length < 2^32) :
    (loadStrictSbpfV3 (emitStrictSbpfV3Elf rodata insns)).map StrictSbpfImage.words =
      some (insns.map encodeInsnWord) := by
  rw [loadStrictSbpfV3_emit _ _ ha hr hn ht, encodeProg_eq_words]
  exact congrArg some (reload_sbpf_words _)

end Aurora.Target.ChainPackage
end
