module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

/-!
# Radix page walks, read traces and memory footprints
-/

public section
namespace Aul4

/-- Half-open physical address interval `[base, base + size)`. -/
structure PhysRange where
  base : Nat
  size : Nat
  deriving DecidableEq, Repr, Inhabited

namespace PhysRange

/-- Disjointness of two half-open physical address ranges. -/
@[expose] def Disjoint (r₁ r₂ : PhysRange) : Prop :=
  r₁.base + r₁.size ≤ r₂.base ∨ r₂.base + r₂.size ≤ r₁.base

end PhysRange

/-- Closed concrete witness establishing `PhysRange.Disjoint`. -/
theorem physRange_disjoint_witness :
    PhysRange.Disjoint { base := 0x10000, size := 0x1000 } { base := 0x11000, size := 0x1000 } :=
  Or.inl (by decide)


/-! ## 3. Parametric Multi-Stage `RadixWalkSpec` (`Sv39`, `Sv39x4`) & `hoisted_twostage_tlb_sound` -/

/-- Flat 64-bit word-addressed physical memory (`PAddr := Nat → UInt64`). -/
abbrev PhysMem := Nat → UInt64

/-- Functional physical memory store at `paddr`. -/
@[expose] def writeMem (mem : PhysMem) (paddr : Nat) (val : UInt64) : PhysMem :=
  fun a => if a = paddr then val else mem a

/-- RISC-V `Sv39` canonical virtual-address check: bits `[63:39]` must equal the sign-extension
of bit `38` (`vaddr >>> 38` is `0` for lower-half user addresses or `0x3ffffff = 2^26 - 1`
for upper-half supervisor addresses). -/
@[expose] def isCanonicalSv39Vaddr (vaddr : UInt64) : Bool :=
  let hi := vaddr.toNat / 2^38
  decide (hi = 0 ∨ hi = 0x3ffffff)

/-- Full RISC-V `Sv39` hardware PTE flag byte (bits `0..7`: `V, R, W, X, U, G, A, D`). -/
structure Sv39PteFlags where
  v : Bool
  r : Bool
  w : Bool
  x : Bool
  u : Bool
  g : Bool
  a : Bool
  d : Bool
  deriving DecidableEq, Repr, Inhabited

namespace Sv39PteFlags

/-- Decode bits `0..7` of a 64-bit RISC-V `Sv39` PTE word into `Sv39PteFlags`. -/
@[expose] def decode (raw : UInt64) : Sv39PteFlags :=
  let n := raw.toNat
  { v := decide (n % 2 = 1)
    r := decide ((n / 2) % 2 = 1)
    w := decide ((n / 4) % 2 = 1)
    x := decide ((n / 8) % 2 = 1)
    u := decide ((n / 16) % 2 = 1)
    g := decide ((n / 32) % 2 = 1)
    a := decide ((n / 64) % 2 = 1)
    d := decide ((n / 128) % 2 = 1) }

/-- Encode `Sv39PteFlags` into bits `0..7`. -/
@[expose] def encodeBits (f : Sv39PteFlags) : Nat :=
  (if f.v then 1 else 0) +
  (if f.r then 2 else 0) +
  (if f.w then 4 else 0) +
  (if f.x then 8 else 0) +
  (if f.u then 16 else 0) +
  (if f.g then 32 else 0) +
  (if f.a then 64 else 0) +
  (if f.d then 128 else 0)

/-- Encode `(flags, ppn)` into a 64-bit RISC-V `Sv39` PTE word. -/
@[expose] def encodePteWord (f : Sv39PteFlags) (ppn : Nat) : UInt64 :=
  UInt64.ofNat (f.encodeBits + (ppn % 17592186044416) * 1024)

/-- Architectural PTE validity (`v = true` and not reserved `r = false ∧ w = true`). -/
@[expose] def isWellFormed (f : Sv39PteFlags) : Bool :=
  f.v && (f.r || !f.w) && (f.r || f.x || !(f.u || f.a || f.d))

/-- True iff the PTE is a leaf entry (`r = true ∨ x = true`), false if next-level page-table pointer. -/
@[expose] def isLeaf (f : Sv39PteFlags) : Bool :=
  f.r || f.x

/-- Svade leaf permissions. SUM never grants instruction fetch. -/
@[expose] def permitsAccess (f : Sv39PteFlags) (isUserMode sumBit isStore : Bool)
    (mxr : Bool := false) (fetch : Bool := false) : Bool :=
  let privOk := if isUserMode then f.u else (!f.u || (sumBit && !fetch))
  privOk && f.a && (if fetch then f.x else if isStore then f.w && f.d else f.r || (mxr && f.x))

end Sv39PteFlags

inductive PageAccess where
  | load | store | fetch
  deriving DecidableEq, Repr

inductive PteFormat where
  | riscv | armS1 | armS2 | pml4 | ept
  deriving DecidableEq, Repr

/-- Parametric radix page-table geometry (`Sv39`, `Sv39x4`, `Sv48`, `VMSAv8-64`, x86 `PML4`/`EPT`). -/
structure RadixWalkSpec where
  pageOffsetBits : Nat       -- 12 for 4 KiB base pages
  pteSizeShift   : Nat       -- 3 for 8-byte (64-bit) PTE entries
  levelBits      : List Nat  -- Radix index bit-widths from root down to leaf
  isUserMode : Bool := true
  sumBit : Bool := false
  mxr : Bool := false
  access : PageAccess := .load
  format : PteFormat := .riscv
  mixedFill : Bool := false
  capR : Bool := true
  capW : Bool := true
  capX : Bool := true
  deriving DecidableEq, Repr

/-- RISC-V `Sv39` (`VS`/`S`-stage): 4 KiB pages, 8-byte PTEs, 3 radix levels `[9, 9, 9]`. -/
@[expose] def sv39Spec : RadixWalkSpec where
  pageOffsetBits := 12
  pteSizeShift   := 3
  levelBits      := [9, 9, 9]

/-- RISC-V `Sv39x4` (`G`-stage): 4 KiB pages, 8-byte PTEs, 16 KiB root `[11, 9, 9]`. -/
@[expose] def sv39x4Spec : RadixWalkSpec where
  pageOffsetBits := 12
  pteSizeShift   := 3
  levelBits      := [11, 9, 9]

/-- Root table extent in bytes. The extra two bits of the Sv39x4 root index
raise its alignment from one page to four, without affecting lower levels. -/
@[expose] def RadixWalkSpec.rootBytes (spec : RadixWalkSpec) : Nat :=
  2 ^ (spec.levelBits.headD 0 + spec.pteSizeShift)

/-- Require natural table alignment and check the full half-open byte range
in unbounded arithmetic before a machine-word PTE address can be formed. -/
@[expose] def RadixWalkSpec.rootFits (spec : RadixWalkSpec) (root : Nat) : Bool :=
  let width := match spec.format with
    | .armS1 | .armS2 => 48
    | .pml4 | .ept => 52
    | .riscv => if spec.levelBits.length == 4 then 56 else 64
  decide (root % spec.rootBytes = 0 ∧ root + spec.rootBytes ≤ 2^64 ∧
    root + spec.rootBytes ≤ 2^width)

theorem sv39_root_geometry :
    sv39Spec.rootBytes = 4096 ∧ sv39x4Spec.rootBytes = 16384 := by decide

/-- Any byte of an accepted root table has a representable address, even
at the last possible aligned root ending exactly at the address-space limit. -/
theorem rootFits_address_lt (spec : RadixWalkSpec) (root offset : Nat)
    (h : spec.rootFits root = true) (hOff : offset < spec.rootBytes) :
    root + offset < 2^64 := by
  unfold RadixWalkSpec.rootFits at h
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hOff root) (of_decide_eq_true h).2.1

/-- The last byte of the final aligned Sv39x4 root exercises the boundary. -/
theorem rootFits_address_lt_witness :
    sv39x4Spec.rootFits 0xffffffffffffc000 = true ∧
    16383 < sv39x4Spec.rootBytes ∧ 0xffffffffffffc000 + 16383 < (2^64 : Nat) :=
  ⟨by decide, by decide,
    rootFits_address_lt sv39x4Spec 0xffffffffffffc000 16383 (by decide) (by decide)⟩

/-- No Svnapot, Svpbmt or other high-bit extension is enabled for this
profile. Reject a reserved encoding before truncating the PPN. -/
@[expose] def sv39ReservedClear (raw : UInt64) : Bool :=
  decide (raw.toNat / 2 ^ 54 = 0)

/-- The arithmetic check tests precisely the ten reserved bits of the PTE. -/
theorem sv39ReservedClear_iff (raw : UInt64) :
    sv39ReservedClear raw = true ↔ raw >>> 54 = 0 := by
  rw [sv39ReservedClear, decide_eq_true_eq, ← UInt64.toNat_inj, UInt64.toNat_shiftRight,
    Nat.shiftRight_eq_div_pow]
  rfl

/-- Maximum host PTE reads of a 2-stage (`VS ∘ G`) page walk: `(d_VS + 1)(d_G + 1) - 1`. -/
@[expose] def maxTwoStagePteReads (vsSpec gSpec : RadixWalkSpec) : Nat :=
  (vsSpec.levelBits.length + 1) * (gSpec.levelBits.length + 1) - 1

theorem sv39_sv39x4_max_pte_reads :
    maxTwoStagePteReads sv39Spec sv39x4Spec = 15 :=
  rfl

/-- Sum of remaining radix index bit-widths below the current level. -/
@[expose] def sumLevelBits : List Nat → Nat
  | [] => 0
  | w :: rest => w + sumLevelBits rest

/-- Address and permission fields used by the shared walker. -/
structure DecodedPte where
  valid : Bool
  permR : Bool
  permW : Bool
  permX : Bool
  ppn   : Nat
  leaf  : Bool := permR || permX
  accessed : Bool := false
  dirty : Bool := false
  deriving DecidableEq, Repr

namespace DecodedPte

/-- Arithmetic projection keeps the shared walk executable constructive
even when a different architecture is selected at runtime. -/
@[expose] def flag (raw : UInt64) (i : Nat) := decide (raw.toNat / 2^i % 2 = 1)

theorem flag_eq (raw : UInt64) (i : Nat) : flag raw i = raw.toBitVec.getLsbD i :=
  Nat.testBit_eq_decide_div_mod_eq.symm

/-- VMSAv8-64 with a 4 KiB granule, 48-bit PA, no LPA2, HA, HD, HPD or
XNX. APTable and hierarchical execute-never restrictions apply at S1. -/
@[expose] def armFields (s2 user : Bool) (below : Nat) (raw : UInt64) : DecodedPte :=
  let b := flag raw
  let table := b 1 && below != 0
  let page := b 1 && below == 0
  let block := !b 1 && (below == 1 || below == 2)
  let valid := b 0 && !b 48 && !b 49 && (table || ((page || block) && b 10))
  let ppn := raw.toNat / 4096 % 2^36
  if table then
    let access := s2 || !user || !b 61
    { valid, ppn, leaf := false, permR := access, permW := access && (s2 || !b 62)
      permX := s2 || !(if user then b 60 else b 59) }
  else if s2 then
    { valid, ppn, leaf := true, accessed := b 10, permR := b 6, permW := b 7, permX := !b 54 }
  else
    let access := !user || b 6
    { valid, ppn, leaf := true, accessed := b 10, permR := access, permW := access && !b 7
      permX := if user then !b 54 else !b 53 && !(b 6 && !b 7) }

/-- Four levels, MAXPHYADDR=52, WP and NXE set, no SMEP/SMAP/PKU,
1 GiB pages and execute-only EPT supported. A/D updates are abstracted
away in this read-only translation model. PAT at bit 12 of a large IA-32e
leaf is not part of its PPN. EPT has no such exception. -/
@[expose] def x86Fields (ept user : Bool) (below : Nat) (raw : UInt64) : DecodedPte :=
  let b := flag raw
  let large := below != 0 && b 7
  let leaf := below == 0 || large
  let ppn := raw.toNat / 4096 % 2^40
  let levelOk := !large || below == 1 || below == 2
  if ept then
    let mt := raw.toNat / 8 % 8
    let attrs := if leaf then mt != 2 && mt != 3 && mt != 7 else raw.toNat / 8 % 16 == 0
    { valid := levelOk && attrs && (b 0 || b 2) && (!b 1 || b 0)
      accessed := b 8, dirty := leaf && b 9
      ppn, leaf, permR := b 0, permW := b 1, permX := b 2 }
  else
    let access := !user || b 2
    { valid := levelOk && b 0, ppn := if large then ppn / 2 * 2 else ppn
      accessed := b 5, dirty := leaf && b 6
      leaf, permR := access, permW := access && b 1, permX := access && !b 63 }

/-- Decode independently of access class. A pointer in a RISC-V table
does not constrain its descendants' permissions. -/
@[expose] def fields (fmt : PteFormat) (user sum mxr : Bool) (below : Nat) (raw : UInt64) :
    DecodedPte :=
  match fmt with
  | .riscv =>
    let f := Sv39PteFlags.decode raw
    { valid := sv39ReservedClear raw && f.isWellFormed
      leaf := f.isLeaf, accessed := f.a, dirty := f.d
      permR := f.permitsAccess user sum false mxr
      permW := f.permitsAccess user sum true
      permX := f.permitsAccess user sum false false true
      ppn := (raw.toNat / 1024) % 17592186044416 }
  | .armS1 => armFields false user below raw
  | .armS2 => armFields true user below raw
  | .pml4 => x86Fields false user below raw
  | .ept => x86Fields true user below raw

/-- Intersect every ancestor's permissions before checking the requested
access. Cache the complete effective mask, even on a load. -/
@[expose] def decodeAt (spec : RadixWalkSpec) (rest : List Nat) (raw : UInt64) : DecodedPte :=
  let p := fields spec.format spec.isUserMode spec.sumBit spec.mxr rest.length raw
  let r := spec.capR && p.permR
  let w := spec.capW && p.permW
  let x := spec.capX && p.permX
  let allowed := match spec.access with
    | .load => r || (spec.mixedFill && w)
    | .store => w
    | .fetch => x
  { p with valid := p.valid && (allowed || (spec.format == .riscv && !p.leaf)), permR := r, permW := w, permX := x }

/-- Fixed RISC-V codec. Its layout is level independent. -/
@[expose] def decodeFor (spec : RadixWalkSpec) (raw : UInt64) : DecodedPte :=
  decodeAt { spec with format := .riscv } [] raw

theorem reserved_invalid (spec : RadixWalkSpec) (raw : UInt64) (h : raw >>> 54 ≠ 0) :
    (decodeFor spec raw).valid = false := by
  have bad := Bool.eq_false_iff.mpr (fun ok => h ((sv39ReservedClear_iff raw).mp ok))
  simp only [decodeFor, decodeAt, fields, bad, Bool.false_and]

@[expose] def decode := decodeFor sv39Spec

/-- Encode fixture pointers with clear flags and user leaves with A/D set. -/
@[expose] def encode (p : DecodedPte) : UInt64 :=
  let bV := if p.valid then 1 else 0
  let bR := if p.permR then 2 else 0
  let bW := if p.permW then 4 else 0
  let bX := if p.permX then 8 else 0
  UInt64.ofNat (bV + bR + bW + bX + (if p.permR || p.permX then 0xd0 else 0) + (p.ppn % 17592186044416) * 1024)

/-- Reserved encodings and access faults have already been checked by the codec. -/
@[expose] def isWellFormed (p : DecodedPte) : Bool := p.valid

@[expose] def isLeaf (p : DecodedPte) : Bool := p.leaf

end DecodedPte

@[expose] def RadixWalkSpec.descend (s : RadixWalkSpec) (p : DecodedPte) : RadixWalkSpec :=
  { s with
    capR := if s.format == .riscv then s.capR else p.permR
    capW := if s.format == .riscv then s.capW else p.permW
    capX := if s.format == .riscv then s.capX else p.permX }

/-- Sv48 and LA48 both require bit 47 to extend through bit 63. -/
@[expose] def isCanonicalSv48Vaddr (va : UInt64) : Bool :=
  let hi := va.toNat / 2^47
  decide (hi = 0 ∨ hi = 0x1ffff)

/-- Arm chooses a separate TTBR for each half. The passed root must be
the selected one. Guest physical addresses are always unsigned. -/
@[expose] def RadixWalkSpec.acceptsVpn (s : RadixWalkSpec) (vpn : Nat) : Bool :=
  let va := vpn * 2^s.pageOffsetBits
  if s.levelBits == [9,9,9,9] then
    decide (va < 2^64) &&
      match s.format with
      | .riscv | .pml4 => isCanonicalSv48Vaddr (UInt64.ofNat va)
      | .armS1 => va / 2^48 == 0 || va / 2^48 == 0xffff
      | .armS2 | .ept => va < 2^48
  else decide (vpn < 2 ^ sumLevelBits s.levelBits)

-- Keep derived equality reducible in downstream page-walk fixtures.
@[expose] section
/-- Resolved 4 KiB page-frame translation and effective permissions (`R/W/X`). -/
structure PageTranslation where
  physPageBase : Nat
  permR        : Bool
  permW        : Bool
  permX        : Bool
  deriving DecidableEq, Repr

end

/-- Bottom-up 1-stage radix walker returning `(Option PageTranslation × accessedPtePAddrs)`. -/
@[expose] def walkOneStageLevels (policy : RadixWalkSpec) (pageOff pteShift : Nat) (mem : PhysMem) (vpn : Nat) :
    List Nat → Nat → Option PageTranslation × List Nat
  | [], _ => (none, [])
  | w :: rest, tableBase =>
    let remBits := sumLevelBits rest
    let idx := (vpn / (2 ^ remBits)) % (2 ^ w)
    let pteAddr := tableBase + idx * (2 ^ pteShift)
    let pte := DecodedPte.decodeAt policy rest (mem pteAddr)
    if !pte.isWellFormed then
      (none, [pteAddr])
    else if pte.isLeaf then
      if decide (pte.ppn % (2 ^ remBits) = 0) then
        let pagePpn := pte.ppn + (vpn % (2 ^ remBits))
        (some { physPageBase := pagePpn * (2 ^ pageOff)
                permR        := pte.permR
                permW        := pte.permW
                permX        := pte.permX }, [pteAddr])
      else
        (none, [pteAddr])
    else
      let sub := walkOneStageLevels (policy.descend pte) pageOff pteShift mem vpn rest (pte.ppn * (2 ^ pageOff))
      (sub.1, pteAddr :: sub.2)

/-- 1-stage page translation + PTE read trace for virtual/guest-physical page `vpn`. -/
@[expose] def walkOneStagePageTrace (spec : RadixWalkSpec) (root : Nat)
    (mem : PhysMem) (vpn : Nat) : Option PageTranslation × List Nat :=
  if spec.rootFits root ∧ spec.acceptsVpn vpn then
    walkOneStageLevels spec spec.pageOffsetBits spec.pteSizeShift mem vpn spec.levelBits root
  else (none, [])

@[expose] def RadixWalkSpec.guest (g : RadixWalkSpec) (access : PageAccess)
    (mixedFill : Bool := false) : RadixWalkSpec :=
  { g with isUserMode := true, sumBit := false, access, mixedFill }

/-- Bottom-up 2-stage (`VS ∘ G`) radix walker:
at every `VS` level, translates the guest PTE's guest-physical address through the `G`-stage walker
(`walkOneStagePageTrace gSpec gRoot`), checks `G`-stage read permission, reads the `VS` PTE from host
memory, and upon reaching a `VS` leaf translates the resulting guest data frame through `G`-stage! -/
@[expose] def walkTwoStageLevels (vsSpec gSpec : RadixWalkSpec) (gRoot : Nat)
    (mem : PhysMem) (vpn : Nat) :
    List Nat → Nat → Option PageTranslation × List Nat
  | [], _ => (none, [])
  | w :: rest, vsTableGpa =>
    let remBits := sumLevelBits rest
    let idx := (vpn / (2 ^ remBits)) % (2 ^ w)
    let pteGpa := vsTableGpa + idx * (2 ^ vsSpec.pteSizeShift)
    let gPteVpn := pteGpa / (2 ^ gSpec.pageOffsetBits)
    let gPteOff := pteGpa % (2 ^ gSpec.pageOffsetBits)
    let gPteOut := walkOneStagePageTrace (gSpec.guest .load) gRoot mem gPteVpn
    match gPteOut.1 with
    | none => (none, gPteOut.2)
    | some gPteTrans =>
      if !gPteTrans.permR then
        (none, gPteOut.2)
      else
        let pteHpa := gPteTrans.physPageBase + gPteOff
        let vsPte := DecodedPte.decodeAt vsSpec rest (mem pteHpa)
        if !vsPte.isWellFormed then
          (none, gPteOut.2 ++ [pteHpa])
        else if vsPte.isLeaf then
          if decide (vsPte.ppn % (2 ^ remBits) = 0) then
            let dataGpaAddr := (vsPte.ppn + (vpn % (2 ^ remBits))) * (2 ^ vsSpec.pageOffsetBits)
            let gDataVpn := dataGpaAddr / (2 ^ gSpec.pageOffsetBits)
            let gDataOff := dataGpaAddr % (2 ^ gSpec.pageOffsetBits)
            let gDataOut := walkOneStagePageTrace (gSpec.guest vsSpec.access vsSpec.mixedFill) gRoot mem gDataVpn
            let reads := gPteOut.2 ++ (pteHpa :: gDataOut.2)
            match gDataOut.1 with
            | none => (none, reads)
            | some gDataTrans =>
              (some { physPageBase := gDataTrans.physPageBase + gDataOff
                      permR        := vsPte.permR && gDataTrans.permR
                      permW        := vsPte.permW && gDataTrans.permW
                      permX        := vsPte.permX && gDataTrans.permX }, reads)
          else
            (none, gPteOut.2 ++ [pteHpa])
        else
          let sub := walkTwoStageLevels (vsSpec.descend vsPte) gSpec gRoot mem vpn rest
                       (vsPte.ppn * (2 ^ vsSpec.pageOffsetBits))
          (sub.1, gPteOut.2 ++ (pteHpa :: sub.2))

/-- 2-stage (`VS ∘ G`) page translation + exact host PTE read trace for guest virtual page `vpn`. -/
@[expose] def walkTwoStagePageTrace (vsSpec gSpec : RadixWalkSpec)
    (vsRoot gRoot : Nat) (mem : PhysMem) (vpn : Nat) :
    Option PageTranslation × List Nat :=
  let va := vpn * 2 ^ vsSpec.pageOffsetBits
  if vsSpec.rootFits vsRoot ∧ gSpec.rootFits gRoot ∧
      va < 2^64 ∧ (vsSpec.levelBits = [9,9,9,9] → vsSpec.acceptsVpn vpn = true) ∧
      (vsSpec.levelBits = [9,9,9] → isCanonicalSv39Vaddr (UInt64.ofNat va) = true) then
    walkTwoStageLevels vsSpec gSpec gRoot mem vpn vsSpec.levelBits vsRoot
  else (none, [])

/-- A malformed root causes a fault without even a speculative G-stage read. -/
theorem walkTwoStage_bad_root_no_reads (vsSpec gSpec : RadixWalkSpec)
    (vsRoot gRoot : Nat) (mem : PhysMem) (vpn : Nat)
    (bad : vsSpec.rootFits vsRoot = false ∨ gSpec.rootFits gRoot = false) :
    walkTwoStagePageTrace vsSpec gSpec vsRoot gRoot mem vpn = (none, []) := by
  unfold walkTwoStagePageTrace
  dsimp only
  split
  · rename_i h
    rcases bad with hv | hg
    · exact absurd h.1 (by rw [hv]; decide)
    · exact absurd h.2.1 (by rw [hg]; decide)
  · rfl

/-- Full byte-accurate 2-stage (`VS ∘ G`) hardware address translation returning `(hostPAddr, perms)`. -/
@[expose] def walkTwoStage (vsSpec gSpec : RadixWalkSpec)
    (vsRoot gRoot : Nat) (mem : PhysMem) (vaddr : Nat) :
    Option (Nat × PageTranslation) :=
  let pageSize := 2 ^ vsSpec.pageOffsetBits
  let vpn      := vaddr / pageSize
  let pageOff  := vaddr % pageSize
  match (walkTwoStagePageTrace vsSpec gSpec vsRoot gRoot mem vpn).1 with
  | none => none
  | some pt => some (pt.physPageBase + pageOff, pt)

/-- Byte spans overlapping an active PTE. Both intervals are half open. -/
@[expose] def pteSpanFootprint (vsSpec gSpec : RadixWalkSpec)
    (vsRoot gRoot : Nat) (mem : PhysMem) (paddr width : Nat) : Prop :=
  ∃ vpn pte : Nat, pte ∈ (walkTwoStagePageTrace vsSpec gSpec vsRoot gRoot mem vpn).2 ∧
    paddr < pte + 2 ^ vsSpec.pteSizeShift ∧ pte < paddr + width ∧ 0 < width

/-- RegionOp and writeMem operate on eight-byte words. -/
@[expose] def pteFootprint (vsSpec gSpec : RadixWalkSpec)
    (vsRoot gRoot : Nat) (mem : PhysMem) (paddr : Nat) : Prop :=
  pteSpanFootprint vsSpec gSpec vsRoot gRoot mem paddr 8

/-! ### 3.1 Page-Walk Invariance Under Non-PTE Physical Memory Writes -/

private theorem head_mem_walkOneStageLevels (policy : RadixWalkSpec) (pageOff pteShift : Nat) (mem : PhysMem)
    (vpn w : Nat) (rest : List Nat) (tableBase : Nat) :
    let remBits := sumLevelBits rest
    let idx := (vpn / (2 ^ remBits)) % (2 ^ w)
    let pteAddr := tableBase + idx * (2 ^ pteShift)
    pteAddr ∈ (walkOneStageLevels policy pageOff pteShift mem vpn (w :: rest) tableBase).2 := by
  dsimp only [walkOneStageLevels]
  cases hWf : (!((DecodedPte.decodeAt policy rest (mem _)).isWellFormed)) with
  | true => simp only [↓reduceIte]; exact .head _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hLeaf : (DecodedPte.decodeAt policy rest (mem _)).isLeaf with
    | true =>
      simp only [↓reduceIte]
      cases hAl : decide ((DecodedPte.decodeAt policy rest (mem _)).ppn % (2 ^ sumLevelBits rest) = 0) <;>
        (simp only [Bool.false_eq_true, ↓reduceIte]; exact .head _)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact .head _

private theorem walkOneStageLevels_eq_of_mem_agree (policy : RadixWalkSpec) (pageOff pteShift : Nat)
    (mem mem' : PhysMem) (vpn : Nat) :
    (levels : List Nat) → (tableBase : Nat) →
    (∀ a, a ∈ (walkOneStageLevels policy pageOff pteShift mem vpn levels tableBase).2 → mem' a = mem a) →
    walkOneStageLevels policy pageOff pteShift mem' vpn levels tableBase =
      walkOneStageLevels policy pageOff pteShift mem vpn levels tableBase
  | [], _, _ => rfl
  | w :: rest, tableBase, hAgree => by
    let remBits := sumLevelBits rest
    let idx := (vpn / (2 ^ remBits)) % (2 ^ w)
    let pteAddr := tableBase + idx * (2 ^ pteShift)
    have hHeadMem : pteAddr ∈ (walkOneStageLevels policy pageOff pteShift mem vpn (w :: rest) tableBase).2 :=
      head_mem_walkOneStageLevels policy pageOff pteShift mem vpn w rest tableBase
    have hPteEq : mem' pteAddr = mem pteAddr := hAgree pteAddr hHeadMem
    unfold walkOneStageLevels
    dsimp only
    rw [hPteEq]
    cases hWf : (DecodedPte.decodeAt policy rest (mem pteAddr)).isWellFormed with
    | false => simp only [Bool.not_false, ↓reduceIte]
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hLeaf : (DecodedPte.decodeAt policy rest (mem pteAddr)).isLeaf with
      | true => simp only [↓reduceIte]; rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hSubAgree : ∀ a,
            a ∈ (walkOneStageLevels (policy.descend (DecodedPte.decodeAt policy rest (mem pteAddr))) pageOff pteShift mem vpn rest
                  ((DecodedPte.decodeAt policy rest (mem pteAddr)).ppn * (2 ^ pageOff))).2 →
            mem' a = mem a := by
          intro a ha
          apply hAgree a
          dsimp only [walkOneStageLevels]
          have hWf' : (DecodedPte.decodeAt policy rest (mem (tableBase + vpn / 2 ^ sumLevelBits rest % 2 ^ w * 2 ^ pteShift))).isWellFormed = true := hWf
          have hLeaf' : (DecodedPte.decodeAt policy rest (mem (tableBase + vpn / 2 ^ sumLevelBits rest % 2 ^ w * 2 ^ pteShift))).isLeaf = false := hLeaf
          simp only [hWf', hLeaf', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact .tail _ ha
        rw [walkOneStageLevels_eq_of_mem_agree (policy.descend (DecodedPte.decodeAt policy rest (mem pteAddr))) pageOff pteShift mem mem' vpn rest _ hSubAgree]

private theorem oneStage_agree (spec : RadixWalkSpec) (root : Nat) (mem mem' : PhysMem)
    (vpn : Nat) (h : ∀ a, a ∈ (walkOneStagePageTrace spec root mem vpn).2 → mem' a = mem a) :
    walkOneStagePageTrace spec root mem' vpn = walkOneStagePageTrace spec root mem vpn := by
  unfold walkOneStagePageTrace at h ⊢
  by_cases hv : spec.rootFits root ∧ spec.acceptsVpn vpn
  · rw [ite_eq_left hv] at h
    rw [ite_eq_left hv, ite_eq_left hv]
    exact walkOneStageLevels_eq_of_mem_agree _ _ _ _ _ _ _ _ h
  · simp only [ite_eq_right hv]

private theorem gPteReads_subset_walkTwoStageLevels (vsSpec gSpec : RadixWalkSpec)
    (gRoot : Nat) (mem : PhysMem) (vpn w : Nat) (rest : List Nat) (vsTableGpa : Nat) :
    let remBits := sumLevelBits rest
    let idx := (vpn / (2 ^ remBits)) % (2 ^ w)
    let pteGpa := vsTableGpa + idx * (2 ^ vsSpec.pteSizeShift)
    let gPteVpn := pteGpa / (2 ^ gSpec.pageOffsetBits)
    ∀ a, a ∈ (walkOneStagePageTrace (gSpec.guest .load) gRoot mem gPteVpn).2 →
      a ∈ (walkTwoStageLevels vsSpec gSpec gRoot mem vpn (w :: rest) vsTableGpa).2 := by
  dsimp only [walkTwoStageLevels]
  intro a ha
  cases (walkOneStagePageTrace (gSpec.guest .load) gRoot mem _).1 with
  | none => exact ha
  | some gPteTrans =>
    dsimp only
    cases (!gPteTrans.permR) with
    | true => simp only [↓reduceIte]; exact ha
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases (!(DecodedPte.decodeAt vsSpec rest _).isWellFormed) with
      | true => simp only [↓reduceIte]; exact List.mem_append_left _ ha
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases (DecodedPte.decodeAt vsSpec rest _).isLeaf with
        | true =>
          simp only [↓reduceIte]
          cases decide ((DecodedPte.decodeAt vsSpec rest _).ppn % (2 ^ sumLevelBits rest) = 0) with
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact List.mem_append_left _ ha
          | true =>
            simp only [↓reduceIte]
            cases (walkOneStagePageTrace (gSpec.guest vsSpec.access vsSpec.mixedFill) gRoot mem _).1 <;>
              exact List.mem_append_left _ ha
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact List.mem_append_left _ ha

private theorem walkTwoStageLevels_mem_parts (vsSpec gSpec : RadixWalkSpec)
    (gRoot : Nat) (mem : PhysMem) (vpn w : Nat) (rest : List Nat) (vsTableGpa : Nat) :
    let remBits := sumLevelBits rest
    let idx := (vpn / (2 ^ remBits)) % (2 ^ w)
    let pteGpa := vsTableGpa + idx * (2 ^ vsSpec.pteSizeShift)
    let gPteVpn := pteGpa / (2 ^ gSpec.pageOffsetBits)
    let gPteOff := pteGpa % (2 ^ gSpec.pageOffsetBits)
    let totalReads := (walkTwoStageLevels vsSpec gSpec gRoot mem vpn (w :: rest) vsTableGpa).2
    (∀ a, a ∈ (walkOneStagePageTrace (gSpec.guest .load) gRoot mem gPteVpn).2 → a ∈ totalReads) ∧
    (∀ gPteTrans,
      (walkOneStagePageTrace (gSpec.guest .load) gRoot mem gPteVpn).1 = some gPteTrans →
      gPteTrans.permR = true →
      let pteHpa := gPteTrans.physPageBase + gPteOff
      let vsPte := DecodedPte.decodeAt vsSpec rest (mem pteHpa)
      pteHpa ∈ totalReads ∧
      (vsPte.isWellFormed = true → vsPte.isLeaf = true →
        decide (vsPte.ppn % (2 ^ remBits) = 0) = true →
        let dataGpaAddr := (vsPte.ppn + (vpn % (2 ^ remBits))) * (2 ^ vsSpec.pageOffsetBits)
        let gDataVpn := dataGpaAddr / (2 ^ gSpec.pageOffsetBits)
        ∀ a, a ∈ (walkOneStagePageTrace (gSpec.guest vsSpec.access vsSpec.mixedFill) gRoot mem gDataVpn).2 → a ∈ totalReads) ∧
      (vsPte.isWellFormed = true → vsPte.isLeaf = false →
        let nextGpa := vsPte.ppn * (2 ^ vsSpec.pageOffsetBits)
        ∀ a, a ∈ (walkTwoStageLevels (vsSpec.descend vsPte) gSpec gRoot mem vpn rest nextGpa).2 → a ∈ totalReads)) := by
  refine ⟨gPteReads_subset_walkTwoStageLevels vsSpec gSpec gRoot mem vpn w rest vsTableGpa, ?_⟩
  intro gPteTrans hGPte1 hPermR
  dsimp only [walkTwoStageLevels]
  rw [hGPte1]
  dsimp only
  rw [hPermR]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩
  · cases (!(DecodedPte.decodeAt vsSpec rest _).isWellFormed) with
    | true => simp only [↓reduceIte]; exact List.mem_append_right _ (.head _)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases (DecodedPte.decodeAt vsSpec rest _).isLeaf with
      | true =>
        simp only [↓reduceIte]
        cases decide ((DecodedPte.decodeAt vsSpec rest _).ppn % (2 ^ sumLevelBits rest) = 0) with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact List.mem_append_right _ (.head _)
        | true =>
          simp only [↓reduceIte]
          cases (walkOneStagePageTrace (gSpec.guest vsSpec.access vsSpec.mixedFill) gRoot mem _).1 <;>
            exact List.mem_append_right _ (.head _)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact List.mem_append_right _ (.head _)
  · intro hWf hLeaf hAlign a ha
    rw [hWf, hLeaf, hAlign]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases (walkOneStagePageTrace (gSpec.guest vsSpec.access vsSpec.mixedFill) gRoot mem _).1 <;>
      exact List.mem_append_right _ (.tail _ ha)
  · intro hWf hNotLeaf a ha
    rw [hWf, hNotLeaf]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact List.mem_append_right _ (.tail _ ha)

private theorem walkTwoStageLevels_eq_of_mem_agree (vsSpec gSpec : RadixWalkSpec)
    (gRoot : Nat) (mem mem' : PhysMem) (vpn : Nat) :
    (levels : List Nat) → (vsTableGpa : Nat) →
    (∀ a, a ∈ (walkTwoStageLevels vsSpec gSpec gRoot mem vpn levels vsTableGpa).2 → mem' a = mem a) →
    walkTwoStageLevels vsSpec gSpec gRoot mem' vpn levels vsTableGpa =
      walkTwoStageLevels vsSpec gSpec gRoot mem vpn levels vsTableGpa
  | [], _, _ => rfl
  | w :: rest, vsTableGpa, hAgree => by
    obtain ⟨hSubG, hRestParts⟩ :=
      walkTwoStageLevels_mem_parts vsSpec gSpec gRoot mem vpn w rest vsTableGpa
    let remBits := sumLevelBits rest
    let idx := (vpn / (2 ^ remBits)) % (2 ^ w)
    let pteGpa := vsTableGpa + idx * (2 ^ vsSpec.pteSizeShift)
    let gPteVpn := pteGpa / (2 ^ gSpec.pageOffsetBits)
    let gPteOff := pteGpa % (2 ^ gSpec.pageOffsetBits)
    have hGPteEq : walkOneStagePageTrace (gSpec.guest .load) gRoot mem' gPteVpn =
        walkOneStagePageTrace (gSpec.guest .load) gRoot mem gPteVpn :=
      oneStage_agree (gSpec.guest .load) gRoot mem mem' gPteVpn (fun a ha => hAgree a (hSubG a ha))
    dsimp only [walkTwoStageLevels]
    rw [hGPteEq]
    cases hGPte1 : (walkOneStagePageTrace (gSpec.guest .load) gRoot mem gPteVpn).1 with
    | none => rfl
    | some gPteTrans =>
      dsimp only
      cases hPermR : gPteTrans.permR with
      | false => simp only [Bool.not_false, ↓reduceIte]; rfl
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hHpaIn, hDataIn, hNextIn⟩ := hRestParts gPteTrans hGPte1 hPermR
        let pteHpa := gPteTrans.physPageBase + gPteOff
        have hHpaEq : mem' pteHpa = mem pteHpa := hAgree pteHpa hHpaIn
        change (let vsPte := DecodedPte.decodeAt vsSpec rest (mem' pteHpa); _) =
               (let vsPte := DecodedPte.decodeAt vsSpec rest (mem pteHpa); _)
        rw [hHpaEq]
        dsimp only
        cases hWf : (DecodedPte.decodeAt vsSpec rest (mem pteHpa)).isWellFormed with
        | false => simp only [Bool.not_false, ↓reduceIte]; rfl
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hLeaf : (DecodedPte.decodeAt vsSpec rest (mem pteHpa)).isLeaf with
          | true =>
            simp only [↓reduceIte]
            cases hAlign : decide ((DecodedPte.decodeAt vsSpec rest (mem pteHpa)).ppn % (2 ^ remBits) = 0) with
            | false => simp only [Bool.false_eq_true, ↓reduceIte]; rfl
            | true =>
              simp only [↓reduceIte]
              have hDataSub := hDataIn hWf hLeaf hAlign
              let dataGpaAddr := ((DecodedPte.decodeAt vsSpec rest (mem pteHpa)).ppn + (vpn % (2 ^ remBits))) *
                                  (2 ^ vsSpec.pageOffsetBits)
              let gDataVpn := dataGpaAddr / (2 ^ gSpec.pageOffsetBits)
              have hGDataEq : walkOneStagePageTrace (gSpec.guest vsSpec.access vsSpec.mixedFill) gRoot mem' gDataVpn =
                  walkOneStagePageTrace (gSpec.guest vsSpec.access vsSpec.mixedFill) gRoot mem gDataVpn :=
                oneStage_agree (gSpec.guest vsSpec.access vsSpec.mixedFill) gRoot mem mem' gDataVpn (fun a ha => hAgree a (hDataSub a ha))
              change (let gDataOut := walkOneStagePageTrace (gSpec.guest vsSpec.access vsSpec.mixedFill) gRoot mem' gDataVpn; _) =
                     (let gDataOut := walkOneStagePageTrace (gSpec.guest vsSpec.access vsSpec.mixedFill) gRoot mem gDataVpn; _)
              rw [hGDataEq]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hNextSub := hNextIn hWf hLeaf
            let nextGpa := (DecodedPte.decodeAt vsSpec rest (mem pteHpa)).ppn * (2 ^ vsSpec.pageOffsetBits)
            rw [walkTwoStageLevels_eq_of_mem_agree (vsSpec.descend (DecodedPte.decodeAt vsSpec rest (mem pteHpa))) gSpec gRoot mem mem' vpn rest nextGpa
                  (fun a ha => hAgree a (hNextSub a ha))]

/-- Writing to a physical address `storePaddr ∉ pteFootprint` preserves **both** the two-stage
translation result **and** the active PTE footprint across all virtual pages `vpn`. -/
theorem walkTwoStagePageTrace_writeMem_non_pte
    (vsSpec gSpec : RadixWalkSpec) (vsRoot gRoot : Nat)
    (mem : PhysMem) (storePaddr : Nat) (val : UInt64)
    (hNonPte : ¬ pteFootprint vsSpec gSpec vsRoot gRoot mem storePaddr)
    (vpn : Nat) :
    walkTwoStagePageTrace vsSpec gSpec vsRoot gRoot (writeMem mem storePaddr val) vpn =
      walkTwoStagePageTrace vsSpec gSpec vsRoot gRoot mem vpn := by
  unfold walkTwoStagePageTrace
  dsimp only
  split
  case isFalse => rfl
  case isTrue hCan =>
    apply walkTwoStageLevels_eq_of_mem_agree vsSpec gSpec gRoot mem (writeMem mem storePaddr val)
      vpn vsSpec.levelBits vsRoot
    intro a ha
    unfold writeMem
    split
    · subst a
      apply False.elim
      apply hNonPte
      refine ⟨vpn, storePaddr, ?_, Nat.lt_add_of_pos_right (Nat.two_pow_pos _), Nat.lt_add_of_pos_right (by decide), by decide⟩
      unfold walkTwoStagePageTrace
      dsimp only
      rw [ite_eq_left hCan]
      exact ha
    · rfl

theorem pteFootprint_writeMem_non_pte
    (vsSpec gSpec : RadixWalkSpec) (vsRoot gRoot : Nat)
    (mem : PhysMem) (storePaddr : Nat) (val : UInt64)
    (hNonPte : ¬ pteFootprint vsSpec gSpec vsRoot gRoot mem storePaddr) :
    ∀ paddr : Nat,
      pteFootprint vsSpec gSpec vsRoot gRoot (writeMem mem storePaddr val) paddr ↔
      pteFootprint vsSpec gSpec vsRoot gRoot mem paddr := by
  intro paddr
  unfold pteFootprint pteSpanFootprint
  constructor
  · rintro ⟨vpn, hMem⟩
    rw [walkTwoStagePageTrace_writeMem_non_pte vsSpec gSpec vsRoot gRoot mem storePaddr val hNonPte vpn] at hMem
    exact ⟨vpn, hMem⟩
  · rintro ⟨vpn, hMem⟩
    refine ⟨vpn, ?_⟩
    rw [walkTwoStagePageTrace_writeMem_non_pte vsSpec gSpec vsRoot gRoot mem storePaddr val hNonPte vpn]
    exact hMem


end Aul4
end
