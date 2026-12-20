module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Hardware.Silicon.TcuLeases

public section
namespace Aurora.Hardware

open Aurora.Core
open Aurora.Core.Umem

/-! ## 2. Register- & `CapNode`-Scoped 3-Bit `SkewRig` `TCU` + Zero-Tag HBM (`HAM` + `EPVT` + `SpecCapGate`) -/

/-- Architectural capability permission bitmask `{R, W, X, LoadCap, StoreCap, Invoke}`. -/
structure CapPerms where
  permR        : Bool
  permW        : Bool
  permX        : Bool
  permLoadCap  : Bool
  permStoreCap : Bool
  permInvoke   : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Fixed layout for the tile. A full 64-bit base, a 17-bit byte length and
a 16-bit unsigned offset leave 31 bits for PRISM otype (6+15), permissions,
the seal and the grade. This is a bounded tile format, not CHERI Concentrate. -/
structure HwCap128 where
  hwFipGrade : FIPGrade
  bankHue : Fin 64
  allocColor : Fin 32768
  baseAddr : UInt64
  lenBytes : BitVec 17
  perms : CapPerms
  offset : BitVec 16
  isSealed : Bool
  deriving DecidableEq, Repr

@[expose] def HwCap128.cursor (c : HwCap128) : UInt64 :=
  UInt64.ofNat (c.baseAddr.toNat + c.offset.toNat)

@[expose] def gradeBits : FIPGrade → BitVec 3
  | .zero => 0 | .uniq => 1 | .lin => 2 | .linExact => 3 | .omega => 4 | .bot => 5

@[expose] def readGrade (w : BitVec 3) : FIPGrade :=
  match w.toNat with
  | 0 => .zero | 1 => .uniq | 2 => .lin | 3 => .linExact | 4 => .omega | _ => .bot

@[expose] def CapPerms.pack (p : CapPerms) : BitVec 6 :=
  BitVec.ofBool p.permR ++ BitVec.ofBool p.permW ++ BitVec.ofBool p.permX ++
    BitVec.ofBool p.permLoadCap ++ BitVec.ofBool p.permStoreCap ++ BitVec.ofBool p.permInvoke

@[expose] def CapPerms.unpack (p : BitVec 6) : CapPerms :=
  ⟨p[5], p[4], p[3], p[2], p[1], p[0]⟩

private theorem perms_roundtrip (p : CapPerms) : CapPerms.unpack p.pack = p := by
  rcases p with ⟨a,b,c,d,e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

@[expose] def HwCap128.otype (c : HwCap128) : BitVec 21 :=
  BitVec.ofFin (w := 6) c.bankHue ++ BitVec.ofFin (w := 15) c.allocColor

@[expose] def HwCap128.pack (c : HwCap128) : BitVec 128 :=
  (c.baseAddr.toBitVec ++ c.lenBytes ++ c.offset) ++
    (c.otype ++ c.perms.pack ++ BitVec.ofBool c.isSealed ++ gradeBits c.hwFipGrade)

@[expose] def splitBits (hi lo : Nat) (w : BitVec (hi + lo)) : BitVec hi × BitVec lo :=
  (w.extractLsb' lo hi, w.extractLsb' 0 lo)

private theorem split_append {m n : Nat} (a : BitVec m) (b : BitVec n) :
    splitBits m n (a ++ b) = (a,b) :=
  Prod.ext BitVec.extractLsb'_append_eq_left BitVec.extractLsb'_append_eq_right

@[expose] def HwCap128.unpack (w : BitVec 128) : HwCap128 :=
  let (bounds, metadata) := splitBits 97 31 w
  let (bl, off) := splitBits 81 16 bounds
  let (base, len) := splitBits 64 17 bl
  let (ops, gr) := splitBits 28 3 metadata
  let (op, sealBit) := splitBits 27 1 ops
  let (ot, perm) := splitBits 21 6 op
  let (hue, color) := splitBits 6 15 ot
  ⟨readGrade gr, hue.toFin, color.toFin, UInt64.ofBitVec base, len,
    CapPerms.unpack perm, off, sealBit.msb⟩

theorem hwCap128_roundtrip (c : HwCap128) : HwCap128.unpack c.pack = c := by
  have gr : readGrade (gradeBits c.hwFipGrade) = c.hwFipGrade := by cases c.hwFipGrade <;> rfl
  simp only [HwCap128.unpack, HwCap128.pack, HwCap128.otype, split_append, gr,
    perms_roundtrip, BitVec.msb_ofBool, BitVec.toFin_ofFin]
  <;> rfl

/-- Per-page capability-tag policy encoded in PTE / `TCU` memory-region descriptors. -/
structure PageTagPolicy where
  isDataLeaf   : Bool
  permLoadCap  : Bool
  permStoreCap : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Predicate identifying commodity tag-free HBM/DRAM `DataLeaf` pages (`PERM_LOAD_CAP = PERM_STORE_CAP = 0`). -/
@[expose] def DataLeafPolicy (p : PageTagPolicy) : Prop :=
  p.isDataLeaf = true ∧ p.permLoadCap = false ∧ p.permStoreCap = false

/-- Closed concrete witness establishing `DataLeafPolicy` for commodity HBM3e weight/activation RAM. -/
theorem dataLeafPolicy_witness :
    DataLeafPolicy { isDataLeaf := true, permLoadCap := false, permStoreCap := false } :=
  ⟨rfl, rfl, rfl⟩

/-- Hardware `clc` (capability load): strips authority to `.zero` whenever `page.permLoadCap = false`. -/
@[expose] def clcLoadCap (page : PageTagPolicy) (rawCap : HwCap128) : HwCap128 :=
  if page.permLoadCap then rawCap else { rawCap with hwFipGrade := .zero }

/-- Hardware `csc` (capability store): stores `.zero` inert words freely, permits live capabilities
only when `page.permStoreCap = true`, and traps synchronously (`none`) on live stores to `DataLeaf`. -/
@[expose] def cscStoreCap (page : PageTagPolicy) (cap : HwCap128) : Option HwCap128 :=
  if cap.hwFipGrade == .zero then
    some cap
  else if page.permStoreCap then
    some cap
  else
    none

/-- **Zero-Tag HBM Load Law (`clc_from_dataLeaf_forces_zero_grade`):**
Loading a capability word from any `DataLeaf` page (`permLoadCap = false`) unconditionally forces
`hwFipGrade = .zero` (inert data, non-dereferenceable as authority). -/
theorem clc_from_dataLeaf_forces_zero_grade (page : PageTagPolicy) (rawCap : HwCap128)
    (hLeaf : DataLeafPolicy page) :
    (clcLoadCap page rawCap).hwFipGrade = .zero := by
  unfold clcLoadCap
  rw [hLeaf.2.1]
  rfl

/-- **Zero-Tag HBM Store Law (`csc_to_dataLeaf_traps`):**
Attempting to store any live capability (`hwFipGrade ≠ .zero`) to a `DataLeaf` page
(`permStoreCap = false`) traps synchronously (`none`) — zero DRAM tag bits required on HBM3e. -/
theorem csc_to_dataLeaf_traps (page : PageTagPolicy) (cap : HwCap128)
    (hLeaf : DataLeafPolicy page) (hLive : cap.hwFipGrade ≠ .zero) :
    cscStoreCap page cap = none := by
  unfold cscStoreCap
  have hBeq : (cap.hwFipGrade == .zero) = false := beq_false_of_ne hLive
  rw [hBeq, hLeaf.2.2]
  rfl

/-- A tagged load preserves every field and a store is lossless when
authorized. An inert payload needs no store-capability permission. -/
theorem clc_authorized_preserves_cap (p : PageTagPolicy) (cap : HwCap128)
    (allowed : p.permLoadCap = true) : clcLoadCap p cap = cap := by
  simp [clcLoadCap, allowed]

theorem csc_lossless_iff (p : PageTagPolicy) (cap : HwCap128) :
    cscStoreCap p cap = some cap ↔ cap.hwFipGrade = .zero ∨ p.permStoreCap = true := by
  by_cases hz : cap.hwFipGrade = .zero <;> simp [cscStoreCap, hz]

theorem tagged_store_load_roundtrip (p : PageTagPolicy) (cap : HwCap128)
    (load : p.permLoadCap = true) (store : p.permStoreCap = true) :
    (cscStoreCap p cap).map (clcLoadCap p) = some cap := by
  rw [(csc_lossless_iff p cap).mpr (.inr store), Option.map_some, clc_authorized_preserves_cap p cap load]

abbrev HamTable := UInt64 → Option (Fin 64)
abbrev EpvtKey := Fin 64 × Fin 32768
abbrev EpvtTable := EpvtKey → Bool

@[expose] def HwCap128.key (c : HwCap128) : EpvtKey := (c.bankHue, c.allocColor)

@[expose] def epvtRetractColor (epvt : EpvtTable) (key : EpvtKey) : EpvtTable :=
  fun k => if k = key then false else epvt k

/-- Registers have 128-bit words. Inert data is scrubbed as well as authority. -/
@[expose] def nullHwCap : HwCap128 :=
  ⟨.zero, 0, 0, 0, 0, ⟨false,false,false,false,false,false⟩, 0, false⟩

abbrev PrismCapRegs := Fin 32 → HwCap128

/-- The occupied slot is the resume marker. The monitor owns these frames. -/
structure PrismSsa where
  owner : Fin 64
  savedPcc : HwCap128
  savedRet : HwCap128
  scalar : UInt64
  regs : PrismCapRegs

structure PrismCoreState where
  ham : HamTable
  epvt : EpvtTable
  activeHue : Option (Fin 64)
  pc : UInt64
  enclaveRegFile : UInt64
  trappedToHmm : Bool
  pcc : Option HwCap128 := none
  returnSentry : Option HwCap128 := none
  capRegs : PrismCapRegs := fun _ => nullHwCap
  hostShared : Fin 64 → UInt64 → Bool := fun _ _ => false
  ssaPa : Fin 64 → UInt64 := fun _ => 0
  ssa : UInt64 → Option PrismSsa := fun _ => none
  supervisorTimer : Bool := false

/-- Both an absent HAM entry and a zero hue designate host memory. -/
@[expose] def hamCheck (ham : HamTable) (pa : UInt64) (cap : HwCap128) : Bool :=
  (ham pa).getD 0 == cap.bankHue

/-- The only host bytes usable in enclave mode are explicit OCALL buffers. -/
@[expose] def prismActiveHamCheck (st : PrismCoreState) (pa : UInt64) (cap : HwCap128) : Bool :=
  hamCheck st.ham pa cap &&
    if cap.bankHue = 0 then st.activeHue.elim true (fun h => st.hostShared h pa)
    else st.activeHue == some cap.bankHue

@[expose] def HwCap128.live (cap : HwCap128) (epvt : EpvtTable) : Bool :=
  cap.hwFipGrade != .zero && cap.hwFipGrade != .bot && epvt cap.key

/-- Perform bounds arithmetic before truncation. -/
@[expose] def HwCap128.inBounds (c : HwCap128) (width : Nat) : Bool :=
  decide (0 < width ∧ c.baseAddr.toNat ≤ c.cursor.toNat ∧
    c.cursor.toNat + width ≤ c.baseAddr.toNat + c.lenBytes.toNat ∧
    c.baseAddr.toNat + c.lenBytes.toNat ≤ 2^64)

@[expose] def specCapCheck (st : PrismCoreState) (cap : HwCap128)
    (pa : UInt64) (isWrite : Bool) (width : Nat) : Bool :=
  cap.live st.epvt && !cap.isSealed && cap.inBounds width &&
  (if isWrite then cap.perms.permW else cap.perms.permR) &&
  prismActiveHamCheck st pa cap && decide (pa.toNat + width ≤ 2^64) &&
  (List.range width).all (fun i => prismActiveHamCheck st (pa + UInt64.ofNat i) cap)

structure SpecMemResponse where
  l1dTagFill : Bool
  mshrAlloc : Bool
  memObs : List (UInt64 × Nat)
  squashed : Bool
  deriving DecidableEq, Repr, Inhabited

/-- An accepted burst is a single physical span. Each virtual byte must
actually translate to the corresponding byte, even across page boundaries. -/
@[expose] def prismContiguous (os : UInt64 → UInt64) (va : UInt64) (width : Nat) : Bool :=
  (List.range width).all fun i => os (va + UInt64.ofNat i) == os va + UInt64.ofNat i

/-- A translated contiguous physical burst is authorized before any cache action. -/
@[expose] def specCapGateExec (st : PrismCoreState) (osPageTable : UInt64 → UInt64)
    (cap : HwCap128) (isWrite : Bool) (width : Nat) : SpecMemResponse :=
  let pa := osPageTable cap.cursor
  if specCapCheck st cap pa isWrite width && prismContiguous osPageTable cap.cursor width then ⟨true,true,[(pa,width)],false⟩
  else ⟨false,false,[],true⟩

theorem specCapGate_checks_each_translated_byte (st : PrismCoreState) (os : UInt64 → UInt64)
    (cap : HwCap128) (wr : Bool) (width : Nat)
    (ok : (specCapGateExec st os cap wr width).squashed = false) :
    (specCapGateExec st os cap wr width).memObs = [(os cap.cursor,width)] ∧
    ∀ i < width, os (cap.cursor + UInt64.ofNat i) = os cap.cursor + UInt64.ofNat i ∧
      prismActiveHamCheck st (os (cap.cursor + UInt64.ofNat i)) cap = true := by
  unfold specCapGateExec at ok ⊢
  dsimp only at ok ⊢
  split at ok
  · rename_i pass
    rw [ite_eq_left pass]
    simp only [prismContiguous, specCapCheck, Bool.and_eq_true, List.all_eq_true,
      List.mem_range, beq_iff_eq] at pass
    refine ⟨rfl, fun i hi => ⟨pass.2 i hi, ?_⟩⟩
    rw [pass.2 i hi]
    exact pass.1.2 i hi
  · cases ok

theorem specCapGate_squashes_upstream_zero_cache_fill (st : PrismCoreState)
    (os : UInt64 → UInt64) (cap : HwCap128) (wr : Bool) (width : Nat)
    (hFail : specCapCheck st cap (os cap.cursor) wr width = false) :
    let r := specCapGateExec st os cap wr width
    r.squashed = true ∧ r.l1dTagFill = false ∧ r.mshrAlloc = false ∧ r.memObs = [] := by
  simp [specCapGateExec, hFail]

theorem ham_confines_malicious_os_pagetable (st : PrismCoreState) (os : UInt64 → UInt64)
    (cap : HwCap128) (hue : Fin 64) (wr : Bool) (width : Nat)
    (h : st.ham (os cap.cursor) = some hue) (hne : hue ≠ cap.bankHue) :
    let r := specCapGateExec st os cap wr width
    r.squashed = true ∧ r.l1dTagFill = false ∧ r.mshrAlloc = false ∧ r.memObs = [] := by
  apply specCapGate_squashes_upstream_zero_cache_fill
  simp [specCapCheck, prismActiveHamCheck, hamCheck, h, hne]

theorem epvt_single_bit_flip_retracts_all_colored_caps (st : PrismCoreState)
    (os : UInt64 → UInt64) (key : EpvtKey) (cap : HwCap128) (wr : Bool) (width : Nat)
    (h : cap.key = key) :
    let s := { st with epvt := epvtRetractColor st.epvt key }
    let r := specCapGateExec s os cap wr width
    specCapCheck s cap (os cap.cursor) wr width = false ∧
    r.squashed = true ∧ r.l1dTagFill = false ∧ r.mshrAlloc = false ∧ r.memObs = [] := by
  intro s r
  have hf : specCapCheck s cap (os cap.cursor) wr width = false := by
    simp [s, specCapCheck, HwCap128.live, epvtRetractColor, h]
  exact ⟨hf, specCapGate_squashes_upstream_zero_cache_fill s os cap wr width hf⟩

/-! ### PRISM §§4–5. At instruction boundaries entry and exit are atomic.
The host PC at the call boundary denotes its virtual continuation. -/

@[expose] def mintReturnSentry (pc : UInt64) : HwCap128 :=
  ⟨.linExact, 0, 0, pc, 1, ⟨false,false,true,false,false,false⟩, 0, true⟩

@[expose] def validReturnSentry (s : HwCap128) : Bool :=
  s.isSealed && s.perms.permX && s.bankHue == 0 && s.hwFipGrade == .linExact

/-- Both virtual cursors are translated before either physical access is authorized. -/
@[expose] def prismEntryCheck (st : PrismCoreState) (code data : HwCap128)
    (osPageTable : UInt64 → UInt64) : Bool :=
  let cp := osPageTable code.cursor
  let dp := osPageTable data.cursor
  st.activeHue.isNone && st.returnSentry.isNone && code.isSealed && data.isSealed &&
    code.perms.permX && code.perms.permInvoke && data.perms.permR &&
    code.live st.epvt && data.live st.epvt && code.inBounds 1 && data.inBounds 1 &&
    code.bankHue != 0 && code.bankHue == data.bankHue &&
    hamCheck st.ham cp code && hamCheck st.ham dp data

/-- Fresh entry cannot bypass a pending interrupt resume. -/
@[expose] def prismEInvoke (st : PrismCoreState) (code data : HwCap128)
    (osPageTable : UInt64 → UInt64 := id) : Option PrismCoreState :=
  if prismEntryCheck st code data osPageTable && (st.ssa (st.ssaPa code.bankHue)).isNone then
    some { st with
      activeHue := some code.bankHue, pc := code.cursor, trappedToHmm := false,
      pcc := some { code with isSealed := false }, returnSentry := some (mintReturnSentry st.pc),
      capRegs := fun i => if i = 1 then { data with isSealed := false } else nullHwCap,
      enclaveRegFile := 0, supervisorTimer := false }
  else none

/-- Consume the protected return register exactly once. A missing or invalid
sentry traps after scrubbing and cannot redirect to the old enclave PC. -/
@[expose] def prismEExit (st : PrismCoreState) : PrismCoreState :=
  let ret := st.returnSentry.getD nullHwCap
  let ok := st.activeHue.isSome && validReturnSentry ret
  { st with
    pc := if ok then ret.cursor else 0, trappedToHmm := !ok,
    activeHue := none, enclaveRegFile := 0, pcc := none, returnSentry := none,
    capRegs := fun _ => nullHwCap }

theorem prism_enclave_cap_squashed_after_exit (st : PrismCoreState) (os : UInt64 → UInt64)
    (cap : HwCap128) (wr : Bool) (width : Nat) (h : 0 < cap.bankHue) :
    specCapGateExec (prismEExit st) os cap wr width = ⟨false,false,[],true⟩ := by
  have hn : cap.bankHue ≠ 0 := Ne.symm (Fin.ne_of_lt h)
  simp [specCapGateExec, specCapCheck, prismActiveHamCheck, hn, prismEExit]

/-- Compatibility name. Untagged host access is intentionally excluded. -/
theorem prism_after_exit_squashed (st : PrismCoreState) (os : UInt64 → UInt64)
    (cap : HwCap128) (wr : Bool) (width : Nat) (h : 0 < cap.bankHue) :
    specCapGateExec (prismEExit st) os cap wr width = ⟨false,false,[],true⟩ :=
  prism_enclave_cap_squashed_after_exit st os cap wr width h

theorem prism_host_access_works_after_exit (st : PrismCoreState) (os : UInt64 → UInt64)
    (cap : HwCap128) (wr : Bool) (width : Nat) (h : cap.bankHue = 0)
    (live : cap.live st.epvt = true) (openCap : cap.isSealed = false)
    (bounds : cap.inBounds width = true)
    (perm : (if wr then cap.perms.permW else cap.perms.permR) = true)
    (phys : (os cap.cursor).toNat + width ≤ 2^64)
    (span : ∀ i < width, os (cap.cursor + UInt64.ofNat i) = os cap.cursor + UInt64.ofNat i)
    (ram : ∀ i < width, (st.ham (os cap.cursor + UInt64.ofNat i)).getD 0 = 0) :
    specCapGateExec (prismEExit st) os cap wr width = ⟨true,true,[(os cap.cursor,width)],false⟩ := by
  have start : (st.ham (os cap.cursor)).getD 0 = 0 := by
    have hw := (of_decide_eq_true bounds).1
    simpa using ram 0 hw
  have bytes : (List.range width).all (fun i =>
      prismActiveHamCheck (prismEExit st) (os cap.cursor + UInt64.ofNat i) cap) = true := by
    apply List.all_eq_true.mpr
    intro i hi
    simp [prismActiveHamCheck, hamCheck, prismEExit, h, ram i (List.mem_range.mp hi)]
  have contiguous : prismContiguous os cap.cursor width = true := by
    simp only [prismContiguous, List.all_eq_true, List.mem_range, beq_iff_eq]
    exact span
  simp only [specCapGateExec, specCapCheck, bytes, contiguous]
  simp [prismActiveHamCheck, hamCheck, prismEExit, h, start, live, openCap, bounds, perm, phys]

theorem prism_einvoke_eexit_zero_trap_atomic_hue_isolation (st st' : PrismCoreState)
    (code data other : HwCap128) (pa : UInt64) (os : UInt64 → UInt64)
    (hEnter : prismEInvoke st code data os = some st') (hne : other.bankHue ≠ code.bankHue)
    (enclave : other.bankHue ≠ 0) :
    st'.trappedToHmm = false ∧ st'.pc = code.cursor ∧ st'.activeHue = some code.bankHue ∧
    prismActiveHamCheck st' pa other = false ∧ (prismEExit st').activeHue = none ∧
    (prismEExit st').enclaveRegFile = 0 ∧ prismActiveHamCheck (prismEExit st') pa code = false ∧
    st'.returnSentry = some (mintReturnSentry st.pc) ∧ (prismEExit st').returnSentry = none ∧
    (prismEExit st').pc = st.pc ∧ (prismEExit st').trappedToHmm = false := by
  unfold prismEInvoke at hEnter
  split at hEnter
  · rename_i ok
    cases hEnter
    simp only [prismEntryCheck, Bool.and_eq_true, bne_iff_ne] at ok
    have hc : code.bankHue ≠ 0 := ok.1.1.1.1.2
    simp [prismActiveHamCheck, prismEExit, Ne.symm hne, enclave, hc, validReturnSentry,
      mintReturnSentry, HwCap128.cursor]
  · cases hEnter

theorem prism_entry_confines_both_translated_cursors (st entry : PrismCoreState)
    (c d : HwCap128) (os : UInt64 → UInt64) (ok : prismEInvoke st c d os = some entry) :
    st.ham (os c.cursor) = some c.bankHue ∧ st.ham (os d.cursor) = some c.bankHue ∧
      entry.pcc = some { c with isSealed := false } ∧ entry.capRegs 1 = { d with isSealed := false } := by
  unfold prismEInvoke at ok
  split at ok
  · rename_i guard
    cases ok
    simp only [prismEntryCheck, Bool.and_eq_true, bne_iff_ne, hamCheck, beq_iff_eq] at guard
    obtain ⟨⟨⟨⟨⟨_, nz⟩, same⟩, code⟩, data⟩, _⟩ := guard
    rw [← same] at data
    have owner : ∀ pa, (st.ham pa).getD 0 = c.bankHue → st.ham pa = some c.bankHue := by
      intro pa
      cases st.ham pa with
      | none => exact fun h => False.elim (nz h.symm)
      | some h => exact fun he => congrArg some he
    exact ⟨owner _ code, owner _ data, rfl, rfl⟩
  · cases ok

theorem prism_einvoke_rejects_mismatched_hue (st : PrismCoreState) (a b : HwCap128)
    (hne : a.bankHue ≠ b.bankHue) (os : UInt64 → UInt64 := id) : prismEInvoke st a b os = none := by
  simp [prismEInvoke, prismEntryCheck, hne]

/-- 16-byte marker/scalar, saved PCC, return capability, 32 registers.
The monitor checks the entire physical frame, including a possible page crossing. -/
@[expose] def prismSsaLocked (st : PrismCoreState) (h : Fin 64) : Bool :=
  h != 0 && decide ((st.ssaPa h).toNat + 560 ≤ 2^64) &&
    (List.range 560).all fun i => st.ham (st.ssaPa h + UInt64.ofNat i) == some h

/-- Failure leaves the machine in M-mode with no delivery to the supervisor.
The entry/exit trampolines are atomic, so no timer can see a partial write. -/
@[expose] def prismTimerIrqSaveToSsa (st : PrismCoreState) : Option PrismCoreState :=
  let pcc := st.pcc.getD nullHwCap
  let ret := st.returnSentry.getD nullHwCap
  let h := pcc.bankHue
  let addr := st.ssaPa h
  if st.activeHue == some h && pcc.cursor == st.pc && validReturnSentry ret &&
      (st.ssa addr).isNone && prismSsaLocked st h then
    let frame : PrismSsa := ⟨h,pcc,ret,st.enclaveRegFile,st.capRegs⟩
    some { prismEExit st with
      supervisorTimer := true,
      ssa := fun a => if a = addr then some frame else st.ssa a }
  else none

/-- The supervisor sees only scrubbed registers. The original contents are in
the protected frame whose physical bytes have all passed the ownership check. -/
theorem prism_timer_irq_leaks_zero_enclave_caps (st irq : PrismCoreState)
    (saved : prismTimerIrqSaveToSsa st = some irq) :
    let pcc := st.pcc.getD nullHwCap
    let h := pcc.bankHue
    irq.supervisorTimer = true ∧ irq.activeHue = none ∧ irq.pcc = none ∧
    irq.returnSentry = none ∧ irq.enclaveRegFile = 0 ∧ (∀ i, (irq.capRegs i).pack = 0) ∧
    prismSsaLocked irq h = true ∧
    irq.ssa (irq.ssaPa h) =
      some ⟨h,pcc,st.returnSentry.getD nullHwCap,st.enclaveRegFile,st.capRegs⟩ := by
  intro pcc h
  unfold prismTimerIrqSaveToSsa at saved
  dsimp only at saved
  split at saved
  · rename_i ok
    cases saved
    refine ⟨rfl,rfl,rfl,rfl,rfl,fun _ => (show nullHwCap.pack = 0 by decide +kernel),(Bool.and_eq_true_iff.mp ok).2,?_⟩
    simp only [prismEExit, pcc, h, ↓reduceIte]
  · cases saved

/-- Resume is the pending-marker branch of re-entry. Recheck the entry pair
and the saved fetch under the current OS translation, then clear the marker. -/
@[expose] def prismResumeFromSsa (st : PrismCoreState) (code data : HwCap128)
    (osPageTable : UInt64 → UInt64 := id) : Option PrismCoreState :=
  let h := code.bankHue
  let addr := st.ssaPa h
  if prismEntryCheck st code data osPageTable && prismSsaLocked st h then
    match st.ssa addr with
    | none => none
    | some f =>
      let p := f.savedPcc
      if f.owner == h && p.bankHue == h && !p.isSealed && p.perms.permX &&
          p.live st.epvt && p.inBounds 1 && validReturnSentry f.savedRet &&
          hamCheck st.ham (osPageTable p.cursor) p then
        some { st with
          activeHue := some h, pc := p.cursor, pcc := some p,
          returnSentry := some f.savedRet, capRegs := f.regs, enclaveRegFile := f.scalar,
          trappedToHmm := false, supervisorTimer := false,
          ssa := fun a => if a = addr then none else st.ssa a }
      else none
  else none

theorem prism_resume_restores_once (st after : PrismCoreState) (code data : HwCap128)
    (os : UInt64 → UInt64) (ok : prismResumeFromSsa st code data os = some after) :
    let h := code.bankHue
    ∃ f, st.ssa (st.ssaPa h) = some f ∧ f.owner = h ∧ after.activeHue = some h ∧
      after.pcc = some f.savedPcc ∧ after.pc = f.savedPcc.cursor ∧ after.capRegs = f.regs ∧
      after.returnSentry = some f.savedRet ∧ after.ssa (after.ssaPa h) = none ∧
      prismResumeFromSsa (prismEExit after) code data os = none := by
  intro h
  unfold prismResumeFromSsa at ok
  dsimp only at ok
  split at ok
  · split at ok
    · cases ok
    · rename_i f frame
      split at ok
      · rename_i restored
        cases ok
        simp only [Bool.and_eq_true, beq_iff_eq] at restored
        refine ⟨f, frame, restored.1.1.1.1.1.1.1, rfl,rfl,rfl,rfl,rfl, ?_, ?_⟩
        · simp only [h, ↓reduceIte]
        · simp [prismResumeFromSsa, prismEExit]
      · cases ok
  · cases ok

structure PicassoAllocator where
  epvt : EpvtTable
  retiredColors : EpvtTable
  freePhysSlots : List (Fin 64 × UInt64)

@[expose] def picassoFree (a : PicassoAllocator) (cap : HwCap128) : Option PicassoAllocator :=
  if cap.live a.epvt then
    some ⟨epvtRetractColor a.epvt cap.key,
      fun k => if k = cap.key then true else a.retiredColors k,
      (cap.bankHue,cap.baseAddr) :: a.freePhysSlots⟩
  else none

/-- Slots can be reused immediately. Retired provenance stays unavailable until sweep. -/
@[expose] def picassoImmediateReuse (a : PicassoAllocator) (fresh : Fin 32768) :
    Option (PicassoAllocator × UInt64) :=
  match a.freePhysSlots with
  | [] => none
  | (hue, pa) :: tail =>
    let key := (hue, fresh)
    if a.retiredColors key || a.epvt key then none
    else some ({ a with epvt := fun k => if k = key then true else a.epvt k,
                        freePhysSlots := tail }, pa)

theorem picasso_free_blocks_double_free_and_uaf_without_quarantine
    (a b : PicassoAllocator) (st : PrismCoreState) (os : UInt64 → UInt64)
    (cap : HwCap128) (fresh : Fin 32768) (wr : Bool) (width : Nat)
    (hFree : picassoFree a cap = some b)
    (hRet : a.retiredColors (cap.bankHue, fresh) = false)
    (hUnused : a.epvt (cap.bankHue, fresh) = false) :
    picassoFree b cap = none ∧
    ∃ c : PicassoAllocator,
      picassoImmediateReuse b fresh = some (c, cap.baseAddr) ∧
      c.freePhysSlots = a.freePhysSlots ∧ c.epvt (cap.bankHue, fresh) = true ∧
      c.epvt cap.key = false ∧
      (specCapGateExec { st with epvt := c.epvt } os cap wr width).squashed = true ∧
      (specCapGateExec { st with epvt := c.epvt } os cap wr width).l1dTagFill = false := by
  unfold picassoFree at hFree
  split at hFree
  · rename_i hl
    cases hFree
    have hne : (cap.bankHue, fresh) ≠ cap.key := by
      intro he
      rw [he] at hUnused
      simp [HwCap128.live, hUnused] at hl
    constructor
    · simp [picassoFree, HwCap128.live, epvtRetractColor]
    · simp [picassoImmediateReuse, epvtRetractColor, hne, Ne.symm hne, hRet, hUnused,
        specCapGateExec, specCapCheck, HwCap128.live]
  · cases hFree

@[expose] def sampleHwCap : HwCap128 :=
  ⟨.uniq, 1, 2, 0, 16, ⟨true,true,true,false,false,true⟩, 8, false⟩

/-- Fixed 128-bit encoding of the sample after crossing a tagged page.
Stripping the tag permits a subsequent store to commodity memory. -/
theorem hwCap128_tagged_roundtrip_vector :
    let tagged : PageTagPolicy := ⟨false,true,true⟩
    let raw : PageTagPolicy := ⟨true,false,false⟩
    (cscStoreCap tagged sampleHwCap).map (fun c => (clcLoadCap tagged c).pack) =
      some 0x00000000000000000008000402000b91 ∧
    cscStoreCap raw (clcLoadCap raw sampleHwCap) = some { sampleHwCap with hwFipGrade := .zero } := by
  decide +kernel

theorem specCapGate_overrun_and_bad_entry :
    let st : PrismCoreState := {
      ham := fun _ => some 1, epvt := fun _ => true,
      activeHue := some 1, pc := 0, enclaveRegFile := 4, trappedToHmm := false }
    let c := sampleHwCap
    let host := prismEExit st
    let gate := { c with isSealed := true }
    let data := { gate with allocColor := 3, perms := { c.perms with permX := false } }
    (specCapGateExec st id c false 8).squashed = false ∧
    (specCapGateExec st id { c with offset := 15 } false 8).squashed = true ∧
    (prismEInvoke host c data).isNone = true ∧
    (prismEInvoke host gate c).isNone = true ∧
    (prismEInvoke host data data).isNone = true ∧
    (prismEInvoke { host with epvt := epvtRetractColor st.epvt gate.key } gate data).isNone = true ∧
    (prismEInvoke (prismEExit st) gate data).map (·.pc) = some 8 := by decide

/-- Neither half of a sealed pair can bypass translation. During the call
only the shared prefix of the host buffer is writable. -/
theorem prism_translated_entry_and_ocall :
    let st : PrismCoreState := {
      ham := fun p => if p < 64 then none else some 1,
      epvt := fun _ => true, activeHue := none, pc := 39, enclaveRegFile := 0,
      trappedToHmm := false, hostShared := fun h p => h == 1 && p < 10 }
    let c := { sampleHwCap with isSealed := true }
    let d := { c with baseAddr := 16, perms := { c.perms with permX := false } }
    let host := { sampleHwCap with bankHue := 0 }
    let run := do
      let e ← prismEInvoke st c d (fun va => va + 64)
      return ((prismEExit e).pc, (specCapGateExec e id host true 2).squashed,
        (specCapGateExec e id host true 3).squashed,
        (specCapGateExec (prismEExit e) id host true 3).squashed)
    (prismEInvoke st c d (fun va => if va == 8 then va else va + 64)).isNone = true ∧
    (prismEInvoke st c d (fun va => if va == 24 then va else va + 64)).isNone = true ∧
    specCapGateExec st (fun va => if va == 9 then 72 else va) host true 2 = ⟨false,false,[],true⟩ ∧
    run = some (39,false,true,false) := by decide

/-- Even a host mapping the saved bytes directly cannot load the frame. -/
theorem prism_irq_frame_confined (st irq : PrismCoreState) (os : UInt64 → UInt64)
    (cap : HwCap128) (i width : Nat) (wr : Bool) (hi : i < 560)
    (saved : prismTimerIrqSaveToSsa st = some irq)
    (mapped : os cap.cursor = irq.ssaPa (st.pcc.getD nullHwCap).bankHue + UInt64.ofNat i) :
    specCapGateExec irq os cap wr width = ⟨false,false,[],true⟩ := by
  obtain ⟨_,off,_,_,_,_,lock,_⟩ := prism_timer_irq_leaks_zero_enclave_caps st irq saved
  simp only [prismSsaLocked, Bool.and_eq_true, bne_iff_ne, List.all_eq_true, beq_iff_eq] at lock
  have byte := lock.2 i (List.mem_range.mpr hi)
  by_cases h : cap.bankHue = 0
  · simp [specCapGateExec, specCapCheck, prismActiveHamCheck, hamCheck, h, mapped, byte, lock.1.1]
  · simp [specCapGateExec, specCapCheck, prismActiveHamCheck, off, h]

/-- Exercise the whole path with arbitrary register contents, including
capabilities distinct from both entry capabilities. -/
theorem prism_irq_save_resume_roundtrip (rs : PrismCapRegs) (scalar : UInt64) :
    let st : PrismCoreState := {
      ham := fun _ => some 1, epvt := fun _ => true, activeHue := none, pc := 39,
      enclaveRegFile := 0, trappedToHmm := false, ssaPa := fun _ => 4096 }
    let c := { sampleHwCap with isSealed := true }
    let d := { c with baseAddr := 16, perms := { c.perms with permX := false } }
    ∃ entry irq resumed, prismEInvoke st c d = some entry ∧
      prismTimerIrqSaveToSsa { entry with capRegs := rs, enclaveRegFile := scalar } = some irq ∧
      prismResumeFromSsa irq c d = some resumed ∧ resumed.capRegs = rs ∧
      resumed.enclaveRegFile = scalar ∧ (prismEExit resumed).pc = 39 := by
  intro st c d
  have locked : prismSsaLocked st 1 = true := by
    simp only [prismSsaLocked, Bool.and_eq_true, List.all_eq_true]
    exact ⟨by decide, fun _ _ => rfl⟩
  let entry := (prismEInvoke st c d).getD st
  let frame : PrismSsa := ⟨1,sampleHwCap,mintReturnSentry 39,scalar,rs⟩
  let irq := { prismEExit entry with
    supervisorTimer := true, ssa := fun a => if a = 4096 then some frame else none }
  refine ⟨entry, irq, { entry with
    capRegs := rs, enclaveRegFile := scalar,
    ssa := fun a => if a = 4096 then none else irq.ssa a }, rfl, ?_, ?_, rfl, rfl, rfl⟩
  · unfold prismTimerIrqSaveToSsa
    dsimp only
    split
    · rfl
    · rename_i no
      exact False.elim (no (Bool.and_eq_true_iff.mpr ⟨rfl, locked⟩))
  · unfold prismResumeFromSsa
    dsimp only
    split
    · rfl
    · rename_i no
      exact False.elim (no (Bool.and_eq_true_iff.mpr ⟨rfl, locked⟩))

theorem picasso_two_frees_reject_live_color :
    let a : PicassoAllocator := ⟨fun k => k.2.val < 5, fun _ => false, []⟩
    let run := do
      let b ← picassoFree a sampleHwCap
      let c ← picassoFree b { sampleHwCap with allocColor := 3, baseAddr := 16 }
      let (d,x) ← picassoImmediateReuse c 5
      let (e,y) ← picassoImmediateReuse d 6
      return ((picassoImmediateReuse c 4).isNone, (picassoImmediateReuse c 2).isNone,
        x, y, e.freePhysSlots)
    run = some (true,true,16,0,[]) := by rfl

/-! ### 2.2 M³x §§4.3–4.4 and 5.3–5.6 (ATC 2019) -/

abbrev TcuMessage := Fin 64 × UInt64

/-- The receive FIFO holds accepted messages for the running activity.
Only the kernel can install the endpoint bank of a suspended activity. -/
structure TileTcuState where
  tileId : Nat
  curVpe : UInt32
  endpoints : Fin 64 → TcuEndpoint
  saved : UInt32 → Fin 64 → TcuEndpoint
  mailbox : UInt32 → List TcuMessage
  pending : List TcuMessage := []
  enabled : Bool := true

@[expose] def tcuStartDma (t : TileTcuState) (i : Fin 64) : Option TileTcuState :=
  if t.enabled then (tcuDmaSubmit (t.endpoints i)).map fun ep =>
    { t with endpoints := fun j => if j = i then ep else t.endpoints j }
  else none

@[expose] def tcuDrain (t : TileTcuState) : TileTcuState :=
  { t with pending := [], mailbox := fun v =>
      if v = t.curVpe then t.mailbox v ++ t.pending else t.mailbox v }

/-- A terminal fence names the local issuing VPE, endpoint and generation.
While the issuer is suspended, route the completion to its saved bank. -/
@[expose] def tcuTileCompleteFlit (t : TileTcuState) (issuer : UInt32) (i : Fin 64)
    (g : Nat) : Option TileTcuState :=
  if t.curVpe = issuer then
    (tcuCompleteFlit (t.endpoints i) g).map fun done =>
      { t with endpoints := fun j => if j = i then done else t.endpoints j }
  else
    (tcuCompleteFlit (t.saved issuer i) g).map fun done =>
      { t with saved := fun v j => if v = issuer ∧ j = i then done else t.saved v j }

/-- Retry only the interrupted descriptor in the restored bank. A retry
consumes the pending bit and debits the new physical request. -/
@[expose] def tcuRetryDma (t : TileTcuState) (i : Fin 64) (abortedGen : Nat) : Option TileTcuState :=
  let ep := t.endpoints i
  if t.enabled && ep.retryDue && ep.expectedGen == abortedGen + 1 then
    (tcuDmaSubmit { ep with retryDue := false }).map fun next =>
      { t with endpoints := fun j => if j = i then next else t.endpoints j }
  else none

@[expose] def tcuAbortDma (ep : TcuEndpoint) : TcuEndpoint :=
  match tcuRequestCancel ep with
  | some canceled => { canceled with retryDue := true }
  | none => ep

/-- Reject new work and finish accepted messages once. Data requests return
a cancellation indication and retain their locks pending a hardware fence. -/
@[expose] def rctMuxContextSwitchAbort (t : TileTcuState) : TileTcuState :=
  tcuDrain { t with enabled := false, endpoints := fun i => tcuAbortDma (t.endpoints i) }

theorem rctMux_abort_drains_and_fences (t : TileTcuState) (i : Fin 64) :
    let s := rctMuxContextSwitchAbort t
    s.enabled = false ∧ s.pending = [] ∧
    s.mailbox t.curVpe = t.mailbox t.curVpe ++ t.pending ∧ tcuStartDma s i = none ∧
    ∀ g, (t.endpoints i).dmaState = .inFlight g →
      (s.endpoints i).dmaState = .canceling g ∧ (s.endpoints i).dmaWindowLock = true ∧
      (s.endpoints i).retryDue = true := by
  intro s
  refine ⟨rfl, rfl, by simp [s, rctMuxContextSwitchAbort, tcuDrain], rfl, ?_⟩
  intro g hg
  have he : s.endpoints i = { t.endpoints i with dmaState := .canceling g, retryDue := true } := by
    simp [s, rctMuxContextSwitchAbort, tcuDrain, tcuAbortDma, tcuRequestCancel, TcuEndpoint.expectedGen,
      TcuEndpoint.lease, GenLeaseSlot.curGen, GenLeaseSlot.cancel, hg]
  rw [he]
  exact ⟨rfl,rfl,rfl⟩

@[expose] def tcuSchedule (t : TileTcuState) (v : UInt32) : TileTcuState :=
  if t.curVpe = v then { tcuDrain t with enabled := true } else
  let stopped := rctMuxContextSwitchAbort t
  { stopped with
    curVpe := v, enabled := true, endpoints := t.saved v,
    saved := fun u => if u = t.curVpe then stopped.endpoints else t.saved u }

/-- A suspended DMA can be retried once after the matching fence. The
running VPE's endpoints remain untouched by another VPE's completion. -/
theorem tcu_suspended_dma_fence_and_retry (t : TileTcuState) (v : UInt32) (i : Fin 64)
    (g : Nat) (away : t.curVpe ≠ v) (pending : (t.saved v i).dmaState = .canceling g)
    (retry : (t.saved v i).retryDue = true) (budget : 0 < (t.saved v i).remBudget) :
    (∀ stale, stale ≠ g → tcuTileCompleteFlit t v i stale = none) ∧
    tcuRetryDma (tcuSchedule t v) i g = none ∧
    ∃ done again, tcuTileCompleteFlit t v i g = some done ∧ done.endpoints = t.endpoints ∧
      tcuRetryDma (tcuSchedule done v) i g = some again ∧
      (again.endpoints i).dmaState = .inFlight (g+1) ∧
      (again.endpoints i).remBudget = (t.saved v i).remBudget - 1 ∧
      tcuRetryDma again i g = none := by
  refine ⟨?_, ?_, ?_⟩
  · intro stale ne
    simp [tcuTileCompleteFlit, away, tcuCompleteFlit, TcuEndpoint.lease, GenLeaseSlot.complete,
      GenLeaseSlot.cancel, GenLeaseSlot.reap, pending, ne]
  · simp [tcuRetryDma, tcuSchedule, away, TcuEndpoint.expectedGen, TcuEndpoint.lease,
      GenLeaseSlot.curGen, pending]
  · let ep := t.saved v i
    let done := { t with saved := fun u j =>
      if u = v ∧ j = i then { ep with dmaState := .idle (g+1) } else t.saved u j }
    let next := { ep with
      dmaState := .inFlight (g+1), retryDue := false, remBudget := ep.remBudget - 1 }
    let resumed := tcuSchedule done v
    let again := { resumed with endpoints := fun j => if j = i then next else resumed.endpoints j }
    refine ⟨done, again, ?_, rfl, ?_, ?_, ?_, ?_⟩
    · simp [tcuTileCompleteFlit, away, tcuCompleteFlit, TcuEndpoint.lease, GenLeaseSlot.complete,
        GenLeaseSlot.cancel, GenLeaseSlot.reap, pending, done, ep]
    · have h : resumed.endpoints i = { ep with dmaState := .idle (g+1) } ∧
          resumed.enabled = true := by simp [resumed, tcuSchedule, done, away]
      change tcuRetryDma resumed i g = some again
      simp [tcuRetryDma, h.1, h.2, ep, retry, budget, TcuEndpoint.expectedGen, TcuEndpoint.lease,
        GenLeaseSlot.curGen, tcuDmaSubmit, GenLeaseSlot.acquire, again, next]
    · simp [again, next]
    · simp [again, next, ep]
    · simp [tcuRetryDma, again, next]

/-- A real switch produces the saved cancellation state used above. -/
theorem tcu_switch_dma_roundtrip (t : TileTcuState) (v : UInt32) (i : Fin 64) (g : Nat)
    (different : t.curVpe ≠ v) (busy : (t.endpoints i).dmaState = .inFlight g)
    (credit : 0 < (t.endpoints i).remBudget) :
    let switched := tcuSchedule t v
    tcuRetryDma (tcuSchedule switched t.curVpe) i g = none ∧
    ∃ done again, tcuTileCompleteFlit switched t.curVpe i g = some done ∧
      tcuRetryDma (tcuSchedule done t.curVpe) i g = some again ∧
      (again.endpoints i).dmaState = .inFlight (g+1) ∧ tcuRetryDma again i g = none := by
  intro switched
  have away : switched.curVpe ≠ t.curVpe := by simp [switched, tcuSchedule, different, Ne.symm different]
  have saved : switched.saved t.curVpe i = (rctMuxContextSwitchAbort t).endpoints i := by
    simp [switched, tcuSchedule, different]
  obtain ⟨pending, _, retry⟩ := (rctMux_abort_drains_and_fences t i).2.2.2.2 g busy
  have budget : 0 < (switched.saved t.curVpe i).remBudget := by
    rw [saved]
    simpa [rctMuxContextSwitchAbort, tcuDrain, tcuAbortDma, tcuRequestCancel, TcuEndpoint.expectedGen,
      TcuEndpoint.lease, GenLeaseSlot.curGen, GenLeaseSlot.cancel, busy] using credit
  rw [← saved] at pending retry
  obtain ⟨_, blocked, done, again, complete, _, restore, live, _, once⟩ :=
    tcu_suspended_dma_fence_and_retry switched t.curVpe i g away pending retry budget
  exact ⟨blocked, done, again, complete, restore, live, once⟩

inductive TcuSendResult where
  | sent (recipient : TileTcuState)
  | vpeSuspended | fenced | wrongTile

/-- The receiver checks the latched endpoint header, including the VPE.
The synchronous send acknowledges only after draining to the correct mailbox. -/
@[expose] def tcuReceive (r : TileTcuState) (ep : TcuEndpoint) (x : UInt64) : TcuSendResult :=
  if !r.enabled then .fenced
  else if r.tileId != ep.remoteTile then .wrongTile
  else if r.curVpe == ep.dstVpe then
    .sent (tcuDrain { r with pending := r.pending ++ [(ep.remoteEp, x)] })
  else .vpeSuspended

@[expose] def tcuFastpathSend (sender recipient : TileTcuState)
    (i : Fin 64) (x : UInt64) : TcuSendResult :=
  if sender.enabled then tcuReceive recipient (sender.endpoints i) x else .fenced

/-- A kernel forward request carries the endpoint captured at send time.
No preemption point separates scheduling and the hardware receive. -/
@[expose] def tcuKernelForwardAndSchedule (r : TileTcuState) (ep : TcuEndpoint)
    (x : UInt64) : TcuSendResult :=
  tcuReceive (tcuSchedule r ep.dstVpe) ep x

theorem tcu_fastpath_activity_match (s r : TileTcuState) (i : Fin 64) (x : UInt64)
    (hs : s.enabled = true) (hr : r.enabled = true) (ht : r.tileId = (s.endpoints i).remoteTile) :
    let ep := s.endpoints i
    (r.curVpe ≠ ep.dstVpe → tcuFastpathSend s r i x = .vpeSuspended) ∧
    (r.curVpe = ep.dstVpe → ∃ out, tcuFastpathSend s r i x = .sent out ∧
      out.mailbox ep.dstVpe = r.mailbox ep.dstVpe ++ r.pending ++ [(ep.remoteEp,x)]) := by
  intro ep
  constructor
  · intro h
    simp [tcuFastpathSend, tcuReceive, hs, hr, ht, show r.curVpe ≠ (s.endpoints i).dstVpe from h]
  · intro h
    refine ⟨tcuDrain { r with pending := r.pending ++ [(ep.remoteEp,x)] }, ?_, ?_⟩
    · simp [tcuFastpathSend, tcuReceive, hs, hr, ht, h, ep]
    · simp [tcuDrain, h]

/-- Even if the tile changed activities arbitrarily before forwarding,
one kernel operation delivers once, and immediate preemption preserves it. -/
theorem tcu_forward_prevents_preemption_livelock (r : TileTcuState) (ep : TcuEndpoint) (x : UInt64)
    (ht : r.tileId = ep.remoteTile) :
    ∃ out, tcuKernelForwardAndSchedule r ep x = .sent out ∧ out.curVpe = ep.dstVpe ∧
      out.mailbox ep.dstVpe = (tcuDrain r).mailbox ep.dstVpe ++ [(ep.remoteEp,x)] ∧
      ∀ v, (tcuSchedule out v).mailbox ep.dstVpe = out.mailbox ep.dstVpe := by
  let ready := tcuSchedule r ep.dstVpe
  have h : ready.enabled = true ∧ ready.tileId = ep.remoteTile ∧ ready.curVpe = ep.dstVpe ∧
      ready.pending = [] ∧ ready.mailbox = (tcuDrain r).mailbox := by
    unfold ready tcuSchedule
    split
    · rename_i he
      exact ⟨rfl, ht, he, rfl, rfl⟩
    · exact ⟨rfl, ht, rfl, rfl, rfl⟩
  obtain ⟨hen, htile, hv, hp, hm⟩ := h
  let out := tcuDrain { ready with pending := ready.pending ++ [(ep.remoteEp,x)] }
  refine ⟨out, ?_, hv, ?_, ?_⟩
  · change tcuReceive ready ep x = .sent out
    simp [tcuReceive, hen, htile, hv, out]
  · simp [out, tcuDrain, hv, hp, hm]
  · intro v
    have empty : out.pending = [] := rfl
    unfold tcuSchedule
    split <;> change (tcuDrain out).mailbox ep.dstVpe = out.mailbox ep.dstVpe
    all_goals simp [tcuDrain, empty]

/-- Only an activity mismatch is forwarded. A fence or routing error remains an error. -/
@[expose] def tcuSend (s r : TileTcuState) (i : Fin 64) (x : UInt64) : TcuSendResult :=
  match tcuFastpathSend s r i x with
  | .vpeSuspended => tcuKernelForwardAndSchedule r (s.endpoints i) x
  | result => result

theorem tcu_send_progress (s r : TileTcuState) (i : Fin 64) (x : UInt64)
    (hs : s.enabled = true) (hr : r.enabled = true) (ht : r.tileId = (s.endpoints i).remoteTile) :
    let ep := s.endpoints i
    ∃ out, tcuSend s r i x = .sent out ∧
      out.mailbox ep.dstVpe = (tcuDrain r).mailbox ep.dstVpe ++ [(ep.remoteEp,x)] := by
  intro ep
  obtain ⟨miss, hit⟩ := tcu_fastpath_activity_match s r i x hs hr ht
  by_cases h : r.curVpe = ep.dstVpe
  · obtain ⟨out, success, delivered⟩ := hit h
    exact ⟨out, by simp [tcuSend, success], by simpa [tcuDrain, h] using delivered⟩
  · obtain ⟨out, success, _, delivered, _⟩ := tcu_forward_prevents_preemption_livelock r ep x ht
    exact ⟨out, by simp [tcuSend, miss h, success, ep], delivered⟩

theorem tcu_forward_and_abort_witness :
    let ep : TcuEndpoint := ⟨0,1,2,4,0,4096,1,.inFlight 7,16,64,3,7,false⟩
    let r : TileTcuState := {
      tileId := 1, curVpe := 3, endpoints := fun _ => ep,
      saved := fun _ _ => { ep with dmaState := .idle 0 }, mailbox := fun _ => [],
      pending := [(1,41)] }
    tcuFastpathSend r r 0 42 = .vpeSuspended ∧
    ∃ t, tcuSend r r 0 42 = .sent t ∧ t.mailbox 3 = [(1,41)] ∧
      t.mailbox 4 = [(2,42)] ∧ (t.saved 3 0).dmaState = .canceling 7 ∧
      (tcuSchedule t 3).mailbox 4 = [(2,42)] ∧
      ((tcuTileCompleteFlit t 3 0 7).bind (fun done => tcuRetryDma (tcuSchedule done 3) 0 7)).map
        (fun out => (out.endpoints 0).dmaState) = some (.inFlight 8) := by
  intro ep r
  exact ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Aurora.Hardware
end
