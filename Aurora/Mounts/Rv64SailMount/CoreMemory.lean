module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.Rv64SailMount.CoreWords

/-!
# Byte-addressed memory of the RV64 mount as Core memory

Core memory is a word per address in each of many spaces, with no overlap
between addresses. Space 0 holds one byte of physical memory at every address,
so an access of `n` bytes is `n` one-byte Core accesses and misaligned or
overlapping accesses need no special case.

Page tables are not walked by the emitted term. For every translated access mode
a pair of spaces plays the part of the MMU: one gives the outcome of the
permission check, the other the physical address (`mmuPort`). Machine mode uses
neither. `coreMem` builds the whole view from any mounted memory.
-/

set_option autoImplicit false

@[expose] public section
namespace Aurora.Mounts.Rv64SailMount.Core

open Aurora.Core Aurora.Lift Aul4
open Aurora.Core.Syntax (stdAlgSig BindEntry UnusedCtx SplitCtx DeltaVar DeltaEnv PhiEnv PhiVar
  Expr Term evalExpr evalSem lookupPhi MachineState)

/-! ## Bytes -/

/-- The byte of physical memory at an address, taken modulo `2^64`. -/
def physByte (m : PhysMem) (a : Nat) : BitVec 64 :=
  ((m (physBase a)).toBitVec.extractLsb' (8 * (a % 8)) 8).setWidth 64

theorem physByte_mod (m : PhysMem) (a : Nat) : physByte m (a % 2^64) = physByte m a := by
  have base : physBase (a % 2^64) = physBase a := by unfold physBase; rw [Nat.mod_mod]
  have off : a % 2^64 % 8 = a % 8 := Nat.mod_mod_of_dvd _ (by decide)
  rw [physByte, base, off]
  rfl

theorem readPhysBytes_succ (m : PhysMem) (a n : Nat) :
    readPhysBytes m a (n+1) = physByte m a ||| readPhysBytes m (a+1) n <<< 8 := rfl

/-- The word written by one step of `writePhysBytes`. -/
def putByte (old val : BitVec 64) (k : Nat) : BitVec 64 :=
  (old &&& ~~~(0xff#64 <<< (8*k))) ||| ((val &&& 0xff#64) <<< (8*k))

private theorem ff_bit (i : Nat) : (0xff#64).getLsbD i = decide (i < 8) := by
  have e : (0xff#64) = BitVec.ofNat 64 (2^8 - 1) := rfl
  rw [e, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  by_cases h : i < 8
  · simp only [h, decide_true, Bool.and_true, decide_eq_true_eq]; omega
  · simp only [h, decide_false, Bool.and_false]

private theorem putByte_get (old val : BitVec 64) (k j : Nat) (hk : k < 8) (hj : j < 8) :
    ((putByte old val k).extractLsb' (8*j) 8).setWidth 64 =
      if j = k then val &&& 0xff#64 else (old.extractLsb' (8*j) 8).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have pick : (((putByte old val k).extractLsb' (8*j) 8).setWidth 64).getLsbD i =
      (decide (i < 8) && if j = k then val.getLsbD i else old.getLsbD (8*j+i)) := by
    by_cases h8 : i < 8
    · have r : 8*j+i < 64 := by omega
      simp only [putByte, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
        BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, ff_bit, hi, h8, r,
        decide_true, Bool.true_and]
      by_cases e : j = k
      · subst e
        have a : ¬ 8*j+i < 8*j := by omega
        have b : 8*j+i-8*j = i := by omega
        simp [a, b, h8]
      · simp only [e, ↓reduceIte]
        rcases Nat.lt_or_gt_of_ne e with l | g
        · have a : 8*j+i < 8*k := by omega
          simp [a]
        · have a : ¬ 8*j+i < 8*k := by omega
          have b : ¬ 8*j+i-8*k < 8 := by omega
          simp [a, b]
    · simp [BitVec.getLsbD_extractLsb', h8]
  rw [pick]
  by_cases e : j = k
  · simp [e, ff_bit, Bool.and_comm]
  · simp only [e, ↓reduceIte, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi, decide_true,
      Bool.true_and]

/-- Writing one byte changes the byte at that address and no other. -/
theorem physByte_write (m : PhysMem) (a c : Nat) (val : BitVec 64) :
    physByte (writeMem m (physBase a)
      (UInt64.ofBitVec (putByte (m (physBase a)).toBitVec val (a % 8)))) c =
      if c % 2^64 = a % 2^64 then val &&& 0xff#64 else physByte m c := by
  unfold physByte writeMem
  by_cases hb : physBase c = physBase a
  · rw [ite_eq_left hb, hb]
    refine (putByte_get _ val (a % 8) (c % 8) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))).trans ?_
    have same : (c % 8 = a % 8) ↔ (c % 2^64 = a % 2^64) := by
      unfold physBase at hb
      omega
    by_cases e : c % 8 = a % 8
    · rw [ite_eq_left e, ite_eq_left (same.mp e)]
    · rw [ite_eq_right e, ite_eq_right (fun h => e (same.mpr h))]
  · rw [ite_eq_right hb, ite_eq_right (fun h => hb (by unfold physBase; rw [h]))]

theorem writePhysBytes_succ (m : PhysMem) (a : Nat) (val : BitVec 64) (n : Nat) :
    writePhysBytes m a val (n+1) =
      writePhysBytes (writeMem m (physBase a)
        (UInt64.ofBitVec (putByte (m (physBase a)).toBitVec val (a % 8)))) (a+1) (val >>> 8) n := rfl

/-! ## The Core view of a mounted memory -/

def modeCode : Rv64AccessMode → Nat
  | .guest u s x h => 8 * u.toNat + 4 * s.toNat + 2 * x.toNat + h.toNat
  | .host u s x => 16 + 4 * u.toNat + 2 * s.toNat + x.toNat
  | .physical => 24

def modeOf (c : Nat) : Rv64AccessMode :=
  if c < 16 then .guest (c.testBit 3) (c.testBit 2) (c.testBit 1) (c.testBit 0)
  else if c < 24 then .host (c.testBit 2) (c.testBit 1) (c.testBit 0)
  else .physical

def kindCode : PageAccess → Nat | .load => 0 | .store => 1 | .fetch => 2
def kindOf : Nat → PageAccess | 0 => .load | 1 => .store | _ => .fetch

/-- Core space of the permission check (`half = 0`) or the translation
(`half = 1`) of `n`-byte accesses. Space 0 is physical memory. -/
def portSpace (mode : Rv64AccessMode) (kind : PageAccess) (n half : Nat) : Nat :=
  1 + (modeCode mode + 25 * (kindCode kind + 3 * (half + 2 * n)))

/-- What the MMU answers for a virtual address. -/
def mmuPort (m : Rv64SailMem) (mode : Rv64AccessMode) (kind : PageAccess) (n half : Nat)
    (va : Rv64Word) : Rv64Word :=
  if half = 0 then probeStatus m mode kind va.toNat n
  else match rv64SailTranslate m mode va.toNat n with
    | some (pa, _) => BitVec.ofNat 64 pa
    | none => 0

/-- The Core memory that shows a mounted memory: its bytes, and its MMU. -/
def coreMem (m : Rv64SailMem) : Nat → Rv64Word → Rv64Word
  | 0, a => physByte m.phys a.toNat
  | c + 1, va =>
    let r := c / 25 / 3
    mmuPort m (modeOf (c % 25)) (kindOf (c / 25 % 3)) (r / 2) (r % 2) va

private theorem modeCode_lt (mode : Rv64AccessMode) : modeCode mode < 25 := by
  cases mode with
  | guest u s x h => cases u <;> cases s <;> cases x <;> cases h <;> decide
  | host u s x => cases u <;> cases s <;> cases x <;> decide
  | physical => decide

private theorem modeOf_code (mode : Rv64AccessMode) : modeOf (modeCode mode) = mode := by
  cases mode with
  | guest u s x h => cases u <;> cases s <;> cases x <;> cases h <;> rfl
  | host u s x => cases u <;> cases s <;> cases x <;> rfl
  | physical => rfl

theorem coreMem_port (m : Rv64SailMem) (mode : Rv64AccessMode) (kind : PageAccess) (n half : Nat)
    (hh : half < 2) (va : Rv64Word) :
    coreMem m (portSpace mode kind n half) va = mmuPort m mode kind n half va := by
  have hm := modeCode_lt mode
  have hk : kindCode kind < 3 := by cases kind <;> decide
  rw [portSpace, Nat.add_comm]
  unfold coreMem
  dsimp only
  have a : (modeCode mode + 25 * (kindCode kind + 3 * (half + 2 * n))) % 25 = modeCode mode := by omega
  have b : (modeCode mode + 25 * (kindCode kind + 3 * (half + 2 * n))) / 25 =
      kindCode kind + 3 * (half + 2 * n) := by omega
  have c : (kindCode kind + 3 * (half + 2 * n)) % 3 = kindCode kind := by omega
  have d : (kindCode kind + 3 * (half + 2 * n)) / 3 = half + 2 * n := by omega
  have e : (half + 2 * n) / 2 = n := by omega
  have f : (half + 2 * n) % 2 = half := by omega
  rw [a, b, c, d, e, f, modeOf_code, show kindOf (kindCode kind) = kind by cases kind <;> rfl]

/-- Space 0 of the Core memory holds the physical bytes. -/
def BytesRel (m : PhysMem) (st : MachineState) : Prop :=
  ∀ a : Rv64Word, st.mem 0 a = physByte m a.toNat

/-- The MMU spaces answer for this memory at one access. Machine mode asks nothing. -/
def PortAt (m : Rv64SailMem) (mem : Nat → Rv64Word → Rv64Word) (mode : Rv64AccessMode) (kind : PageAccess)
    (n : Nat) (va : Rv64Word) : Prop :=
  mode = .physical ∨ ∀ half, half < 2 →
    mem (portSpace mode kind n half) va = mmuPort m mode kind n half va

theorem coreMem_portAt (m : Rv64SailMem) (mode : Rv64AccessMode) (kind : PageAccess) (n : Nat) (va : Rv64Word) :
    PortAt m (coreMem m) mode kind n va :=
  .inr fun half hh => coreMem_port m mode kind n half hh va

/-! ## Programs that read memory -/

/-- `t` differs from `st` only in its meter. -/
structure Read (ops : Nat) (st t : MachineState) : Prop where
  low : st.meter ≤ t.meter + ops
  high : t.meter ≤ st.meter
  rest : t = { st with meter := t.meter }

theorem Read.refl (st : MachineState) : Read 0 st st := ⟨Nat.le_refl _, Nat.le_refl _, rfl⟩

theorem Read.trans {a b : Nat} {st t u : MachineState} (h : Read a st t) (k : Read b t u) :
    Read (a+b) st u := by
  refine ⟨by have := h.low; have := k.low; omega, Nat.le_trans k.high h.high, ?_⟩
  have e := k.rest
  rw [h.rest] at e
  exact e

theorem Read.weaken {a b : Nat} {st t : MachineState} (h : Read a st t) (le : a ≤ b) : Read b st t :=
  ⟨by have := h.low; omega, h.high, h.rest⟩

theorem Read.mem {a : Nat} {st t : MachineState} (h : Read a st t) : t.mem = st.mem := by
  rw [h.rest]

theorem Read.regs {a : Nat} {st t : MachineState} (h : Read a st t) : t.regs = st.regs := by
  rw [h.rest]

theorem Read.bytes {a : Nat} {m : PhysMem} {st t : MachineState} (h : Read a st t)
    (b : BytesRel m st) : BytesRel m t := fun x => by rw [h.mem]; exact b x

theorem Read.port {a : Nat} {m : Rv64SailMem} {st t : MachineState} (h : Read a st t)
    {mode : Rv64AccessMode} {kind : PageAccess} {n : Nat} {va : Rv64Word}
    (p : PortAt m st.mem mode kind n va) : PortAt m t.mem mode kind n va := by
  rw [h.mem]
  exact p

section Reads

variable {Φ : Ports} {Δ : Slots} (s : Shared Δ)

/-- One Core load of a 64-bit cell. -/
def cellT (space : Nat) (w : Syntax.ByteWidth) (off : Nat) (a : PVar Φ) : WProg Φ Δ :=
  .memLoad space w .omega ⟨by decide, by decide⟩ s.split
    (.addrOffset (BitVec.ofNat 64 off) (.wordToAddr (eVar s a)))
    (.ret (Nat.le_refl 0) (.deltaVar (.here rfl rfl s.unused)))

theorem cellT_eval (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState) (space : Nat)
    (w : Syntax.ByteWidth) (off : Nat) {a : PVar Φ} {A : BitVec 64} (ha : lookupPhi φ a = A)
    (hm : 1 ≤ st.meter) :
    outcome φ δ st (cellT s space w off a) =
      .ok (w.maskWord64 (st.mem space (A + BitVec.ofNat 64 off))) { st with meter := st.meter - 1 } := by
  subst ha
  have z : (st.meter == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  unfold outcome cellT
  simp only [evalSem, z, Bool.false_eq_true, ↓reduceIte, s.env]
  rfl

/-- A whole-cell load at the address itself. -/
theorem cellT_whole (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState) (space : Nat)
    {a : PVar Φ} {A w : BitVec 64} (ha : lookupPhi φ a = A) (hm : 1 ≤ st.meter)
    (hw : st.mem space A = w) :
    outcome φ δ st (cellT s space .b8 0 a) = .ok w { st with meter := st.meter - 1 } := by
  subst hw
  refine (cellT_eval s φ δ st space .b8 0 ha hm).trans ?_
  exact congrArg (fun x => Aurora.Prelude.StepOutcome.ok (st.mem space x) { st with meter := st.meter - 1 })
    (BitVec.add_zero A)

theorem spend_one (st : MachineState) (hm : 1 ≤ st.meter) :
    Read 1 st { st with meter := st.meter - 1 } :=
  ⟨by dsimp only; omega, Nat.sub_le _ _, rfl⟩

private theorem mask_byte (m : PhysMem) (a : Nat) :
    Syntax.ByteWidth.maskWord64 .b1 (physByte m a) = physByte m a := by
  have h : (physByte m a).toNat < 2^8 := by
    rw [physByte, BitVec.toNat_setWidth]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (BitVec.isLt _)
  apply BitVec.eq_of_toNat_eq
  rw [Syntax.ByteWidth.maskWord64, Nat.mod_eq_of_lt h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]

/-- `n` bytes from address `a + off`, least significant first. -/
def loadT {Φ : Ports} : (n off : Nat) → PVar Φ → WProg Φ Δ
  | 0, _, _ => ret (eLit s 0#64)
  | n + 1, off, a =>
    bind s (cellT s 0 .b1 off a) <| bind s (loadT n (off+1) (.there a)) <|
      ret (eOr s (eVar s (.there top)) (eBin s .mul (eVar s top) (eLit s 256#64)))

theorem loadT_eval (δ : DeltaEnv Δ) (m : PhysMem) (P : Nat) :
    {Φ : Ports} → (φ : PhiEnv Φ) → (n off : Nat) → (a : PVar Φ) → (st : MachineState) →
    lookupPhi φ a = BitVec.ofNat 64 P → BytesRel m st → n ≤ st.meter →
    ∃ t, outcome φ δ st (loadT s n off a) = .ok (readPhysBytes m (P+off) n) t ∧ Read n st t
  | _, _, 0, _, _, st, _, _, _ => ⟨st, rfl, .refl st⟩
  | _, φ, n+1, off, a, st, ha, hb, hm => by
    have one := spend_one st (by omega)
    have cell : outcome φ δ st (cellT s 0 .b1 off a) =
        .ok (physByte m (P+off)) { st with meter := st.meter - 1 } := by
      rw [cellT_eval s φ δ st 0 .b1 off ha (by omega), hb, ← BitVec.ofNat_add, BitVec.toNat_ofNat,
        physByte_mod, mask_byte]
    obtain ⟨t, ht, rt⟩ := loadT_eval δ m P (push φ (physByte m (P+off))) n (off+1) (.there a)
      { st with meter := st.meter - 1 } (there_val ha) (one.bytes hb) (by dsimp only; omega)
    refine ⟨t, ?_, (one.trans rt).weaken (by omega)⟩
    rw [loadT, bind_ok s φ δ st _ _ _ _ cell, bind_ok s _ δ _ _ _ _ _ ht]
    have shl : readPhysBytes m (P+off+1) n * 256#64 = readPhysBytes m (P+off+1) n <<< 8 := by
      have := (BitVec.shiftLeft_eq_mul_twoPow (readPhysBytes m (P+off+1) n) 8).symm
      exact this
    refine runs_ret ?_
    rw [readPhysBytes_succ, ← shl]
    exact or_val s (var_val s (there_val top_val)) (mul_val s (var_val s top_val) (lit_val s _))

/-- The width-specific extension of a raw little-endian read. -/
def extendT (op : Rv64LOp) (t : WProg Φ Δ) : WProg Φ Δ :=
  match op with
  | .lb => bind s t (ret (sextE s 8 (eVar s top)))
  | .lh => bind s t (ret (sextE s 16 (eVar s top)))
  | .lw => bind s t (ret (sextE s 32 (eVar s top)))
  | .ld | .lbu | .lhu | .lwu => t

theorem extendT_eval (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st t : MachineState) (op : Rv64LOp)
    (m : PhysMem) (P : Nat) (prog : WProg Φ Δ)
    (h : outcome φ δ st prog = .ok (readPhysBytes m P op.bytes) t) :
    outcome φ δ st (extendT s op prog) = .ok (loadSubwordPhys op m P) t := by
  cases op with
  | lb =>
    refine (bind_ok s φ δ st _ _ _ _ h).trans ?_
    exact runs_ret (sextE_eval s 8 (.inl rfl) (var_val s top_val))
  | lh =>
    refine (bind_ok s φ δ st _ _ _ _ h).trans ?_
    exact runs_ret (sextE_eval s 16 (.inr (.inl rfl)) (var_val s top_val))
  | lw =>
    refine (bind_ok s φ δ st _ _ _ _ h).trans ?_
    exact runs_ret (sextE_eval s 32 (.inr (.inr rfl)) (var_val s top_val))
  | ld | lbu | lhu | lwu => exact h

/-! ### The permission check and the translation -/

/-- `0` when the access may go ahead. In machine mode the only refusal is an
access that would run past `2^64`. -/
def statusT (mode : Rv64AccessMode) (kind : PageAccess) (n : Nat) (va : PVar Φ) : WProg Φ Δ :=
  match mode with
  | .physical => sel s (.bop .bltu) (eLit s (BitVec.ofNat 64 (2^64 - n))) (eVar s va)
      (eLit s 1#64) (eLit s 0#64)
  | _ => cellT s (portSpace mode kind n 0) .b8 0 va

def transT (mode : Rv64AccessMode) (kind : PageAccess) (n : Nat) (va : PVar Φ) : WProg Φ Δ :=
  match mode with
  | .physical => ret (eVar s va)
  | _ => cellT s (portSpace mode kind n 1) .b8 0 va

theorem physical_status (m : Rv64SailMem) (kind : PageAccess) (va : Rv64Word) (n : Nat)
    (hn : 0 < n ∧ n < 2^64) :
    probeStatus m .physical kind va.toNat n =
      if (BitVec.ofNat 64 (2^64 - n)).ult va then 1#64 else 0#64 := by
  have e : (BitVec.ofNat 64 (2^64 - n)).toNat = 2^64 - n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have cond : (BitVec.ofNat 64 (2^64 - n)).ult va = decide (¬ va.toNat + n ≤ 2^64) := by
    rw [BitVec.ult, e]
    exact decide_eq_decide.mpr (by omega)
  rw [cond]
  unfold probeStatus accessAllowed rv64SailTranslate
  by_cases h : va.toNat + n ≤ 2^64
  · cases kind <;> simp [h]
  · cases kind <;> simp [h, gStageFault]

theorem statusT_eval (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState) (m : Rv64SailMem)
    (mode : Rv64AccessMode) (kind : PageAccess) (n : Nat) (hn : 0 < n ∧ n < 2^64)
    {va : PVar Φ} {A : Rv64Word} (ha : lookupPhi φ va = A) (hp : PortAt m st.mem mode kind n A)
    (hm : 1 ≤ st.meter) :
    ∃ t, outcome φ δ st (statusT s mode kind n va) = .ok (probeStatus m mode kind A.toNat n) t ∧
      Read 1 st t := by
  have port (ne : mode ≠ .physical)
      (e : statusT s mode kind n va = cellT s (portSpace mode kind n 0) .b8 0 va) :
      ∃ t, outcome φ δ st (statusT s mode kind n va) = .ok (probeStatus m mode kind A.toNat n) t ∧
        Read 1 st t := by
    refine ⟨_, ?_, spend_one st hm⟩
    rw [e]
    exact cellT_whole s φ δ st _ ha hm ((hp.resolve_left ne) 0 (by decide))
  cases mode with
  | guest | host => exact port (by intro h; cases h) rfl
  | physical =>
    refine ⟨st, ?_, (Read.refl st).weaken (by decide)⟩
    rw [physical_status m kind A n hn]
    exact runs_sel s (op := .bop .bltu) rfl (lit_val s _) (var_val s ha) (lit_val s _) (lit_val s _)

theorem transT_eval (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState) (m : Rv64SailMem)
    (mode : Rv64AccessMode) (kind : PageAccess) (n : Nat) {va : PVar Φ} {A : Rv64Word}
    (ha : lookupPhi φ va = A) (hp : PortAt m st.mem mode kind n A) (hm : 1 ≤ st.meter)
    {pa : Nat} {pt : PageTranslation} (ht : rv64SailTranslate m mode A.toNat n = some (pa, pt)) :
    ∃ t, outcome φ δ st (transT s mode kind n va) = .ok (BitVec.ofNat 64 pa) t ∧ Read 1 st t := by
  have port (ne : mode ≠ .physical)
      (e : transT s mode kind n va = cellT s (portSpace mode kind n 1) .b8 0 va) :
      ∃ t, outcome φ δ st (transT s mode kind n va) = .ok (BitVec.ofNat 64 pa) t ∧ Read 1 st t := by
    refine ⟨_, ?_, spend_one st hm⟩
    rw [e]
    refine cellT_whole s φ δ st _ ha hm (((hp.resolve_left ne) 1 (by decide)).trans ?_)
    rw [mmuPort, ite_eq_right (by decide), ht]
  cases mode with
  | guest | host => exact port (by intro h; cases h) rfl
  | physical =>
    refine ⟨st, ?_, (Read.refl st).weaken (by decide)⟩
    unfold rv64SailTranslate at ht
    dsimp only at ht
    split at ht
    · cases ht
      exact runs_ret ((var_val s ha).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]))
    · cases ht

/-- Check, translate, then run `body` with the physical address on top. -/
def accessT {ty : Syntax.Ty stdAlgSig} (mode : Rv64AccessMode) (kind : PageAccess) (n : Nat)
    (va : PVar Φ) (body : Prog ((.word 64, .pub) :: (.word 64, .pub) :: Φ) Δ ty)
    (dummy : Expr stdAlgSig ((.word 64, .pub) :: Φ) Δ ty .pub) : Prog Φ Δ ty :=
  bind s (statusT s mode kind n va) <|
    predMux s (.bop .beq) (eVar s top) (eLit s 0#64)
      (bind s (transT s mode kind n (.there va)) body) (capFail s dummy)

theorem allowed_of_status {m : Rv64SailMem} {mode : Rv64AccessMode} {kind : PageAccess} {va n : Nat} :
    probeStatus m mode kind va n = 0#64 ↔ accessAllowed m mode kind va n = true := by
  unfold probeStatus
  cases accessAllowed m mode kind va n
  · cases gStageFault m mode kind va n <;> simp
  · simp

/-- A refused access traps after at most one Core read. -/
theorem accessT_refused {ty : Syntax.Ty stdAlgSig} (φ : PhiEnv Φ) (δ : DeltaEnv Δ)
    (st : MachineState) (m : Rv64SailMem) (mode : Rv64AccessMode) (kind : PageAccess) (n : Nat)
    (hn : 0 < n ∧ n < 2^64) {va : PVar Φ} {A : Rv64Word} (ha : lookupPhi φ va = A)
    (hp : PortAt m st.mem mode kind n A) (hm : 1 ≤ st.meter)
    (body : Prog ((.word 64, .pub) :: (.word 64, .pub) :: Φ) Δ ty)
    (dummy : Expr stdAlgSig ((.word 64, .pub) :: Φ) Δ ty .pub)
    (no : accessAllowed m mode kind A.toNat n = false) :
    ∃ t, outcome φ δ st (accessT s mode kind n va body dummy) = .trapped .capFault t ∧
      Read 1 st t := by
  obtain ⟨t, ht, rt⟩ := statusT_eval s φ δ st m mode kind n hn ha hp hm
  refine ⟨t, ?_, rt⟩
  rw [accessT, bind_ok s φ δ st _ _ _ _ ht,
    eqMux_eval s _ δ t _ _ _ _ (var_val s top_val) (lit_val s _), ite_eq_right, capFail_eval]
  intro z
  rw [allowed_of_status.mp z] at no
  cases no

/-- An allowed access runs `body` at the physical address after at most two Core reads. -/
theorem accessT_allowed {ty : Syntax.Ty stdAlgSig} (φ : PhiEnv Φ) (δ : DeltaEnv Δ)
    (st : MachineState) (m : Rv64SailMem) (mode : Rv64AccessMode) (kind : PageAccess) (n : Nat)
    (hn : 0 < n ∧ n < 2^64) {va : PVar Φ} {A : Rv64Word} (ha : lookupPhi φ va = A)
    (hp : PortAt m st.mem mode kind n A) (hm : 2 ≤ st.meter)
    (body : Prog ((.word 64, .pub) :: (.word 64, .pub) :: Φ) Δ ty)
    (dummy : Expr stdAlgSig ((.word 64, .pub) :: Φ) Δ ty .pub)
    (yes : accessAllowed m mode kind A.toNat n = true) {pa : Nat} {pt : PageTranslation}
    (tr : rv64SailTranslate m mode A.toNat n = some (pa, pt)) :
    ∃ t, outcome φ δ st (accessT s mode kind n va body dummy) =
        outcome (push (push φ 0#64) (BitVec.ofNat 64 pa)) δ t body ∧ Read 2 st t := by
  obtain ⟨t, ht, rt⟩ := statusT_eval s φ δ st m mode kind n hn ha hp (by omega)
  rw [allowed_of_status.mpr yes] at ht
  obtain ⟨u, hu, ru⟩ := transT_eval s (push φ 0#64) δ t m mode kind n (there_val ha) (rt.port hp)
    (by have := rt.low; omega) tr
  refine ⟨u, ?_, rt.trans ru⟩
  rw [accessT, bind_ok s φ δ st _ _ _ _ ht,
    eqMux_eval s _ δ t _ _ _ _ (var_val s top_val) (lit_val s _), ite_eq_left rfl,
    bind_ok s _ δ t _ _ _ _ hu]

/-! ### Table loads -/

def widthOk (n : Nat) : Bool := decide (0 < n ∧ n < 2^64)

def lowerableLoad : Rv64LoadOp → Bool
  | .check _ _ n => widthOk n
  | .data _ _ => true

/-- A table load as a Core program. -/
def loadOpT (op : Rv64LoadOp) (va : PVar Φ) : WProg Φ Δ :=
  match op with
  | .check mode kind n => statusT s mode kind n va
  | .data mode lop =>
    accessT s mode .load lop.bytes va (extendT s lop (loadT s lop.bytes 0 top)) (eLit s 0#64)

/-- Core memory operations of a table load, at most. -/
def loadOps : Rv64LoadOp → Nat
  | .check _ _ _ => 1
  | .data _ lop => 2 + lop.bytes

/-- The MMU answers a table load needs. -/
def LoadPort (m : Rv64SailMem) (mem : Nat → Rv64Word → Rv64Word) (op : Rv64LoadOp) (va : Rv64Word) : Prop :=
  match op with
  | .check mode kind n => PortAt m mem mode kind n va
  | .data mode lop => PortAt m mem mode .load lop.bytes va

theorem coreMem_loadPort (m : Rv64SailMem) (op : Rv64LoadOp) (va : Rv64Word) :
    LoadPort m (coreMem m) op va := by
  cases op <;> exact coreMem_portAt _ _ _ _ _

private theorem bytes_ok (lop : Rv64LOp) : 0 < lop.bytes ∧ lop.bytes < 2^64 := by
  cases lop <;> decide

theorem loadOpT_eval (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState) (m : Rv64SailMem)
    (op : Rv64LoadOp) (hl : lowerableLoad op = true) {va : PVar Φ} {A : Rv64Word}
    (ha : lookupPhi φ va = A) (hb : BytesRel m.phys st) (hp : LoadPort m st.mem op A)
    (hm : loadOps op ≤ st.meter) :
    match rv64SailSig.evalLoad op m A with
    | none => ∃ t, outcome φ δ st (loadOpT s op va) = .trapped .capFault t ∧ Read (loadOps op) st t
    | some (w, _, _) => ∃ t, outcome φ δ st (loadOpT s op va) = .ok w t ∧ Read (loadOps op) st t := by
  cases op with
  | check mode kind n => exact statusT_eval s φ δ st m mode kind n (of_decide_eq_true hl) ha hp hm
  | data mode lop =>
    have meter : 2 + lop.bytes ≤ st.meter := hm
    have refuse (no : accessAllowed m mode .load A.toNat lop.bytes = false) :
        ∃ t, outcome φ δ st (loadOpT s (.data mode lop) va) = .trapped .capFault t ∧
          Read (loadOps (.data mode lop)) st t := by
      obtain ⟨t, ht, rt⟩ := accessT_refused s φ δ st m mode .load lop.bytes (bytes_ok lop) ha hp
        (by omega) (extendT s lop (loadT s lop.bytes 0 top)) (eLit s 0#64) no
      exact ⟨t, ht, rt.weaken (by show 1 ≤ 2 + lop.bytes; omega)⟩
    change match (match rv64SailTranslate m mode A.toNat lop.bytes with
      | none => none
      | some (a, pt) =>
        if pt.permR then some (loadSubwordPhys lop m.phys a, [(BitVec.ofNat 64 a, lop.bytes)], 1)
        else none : Option (Rv64Word × List (Rv64Word × Nat) × Nat)) with
      | none => _
      | some (w, _, _) => _
    cases tr : rv64SailTranslate m mode A.toNat lop.bytes with
    | none => exact refuse (by rw [accessAllowed, tr])
    | some pair =>
      obtain ⟨pa, pt⟩ := pair
      cases hr : pt.permR with
      | false =>
        have no := refuse (by rw [accessAllowed, tr]; exact hr)
        simp only [hr, Bool.false_eq_true, ↓reduceIte]
        exact no
      | true =>
        simp only [hr, ↓reduceIte]
        obtain ⟨t, ht, rt⟩ := accessT_allowed s φ δ st m mode .load lop.bytes (bytes_ok lop) ha hp
          (by omega) (extendT s lop (loadT s lop.bytes 0 top)) (eLit s 0#64)
          (by rw [accessAllowed, tr]; exact hr) tr
        obtain ⟨u, hu, ru⟩ := loadT_eval s δ m.phys pa (push (push φ 0#64) (BitVec.ofNat 64 pa))
          lop.bytes 0 top t top_val (rt.bytes hb) (by have := rt.low; omega)
        refine ⟨u, ?_, rt.trans ru⟩
        exact ht.trans (extendT_eval s _ δ t u lop m.phys pa _ hu)

end Reads

/-! ## Stores -/

section Writes

variable {Φ : Ports} {Δ : Slots} (s : Shared Δ)

/-- Byte `i` of a word, in the low bits. The low byte needs no shift because a
one-byte Core store keeps only the low byte of its operand. -/
def byteT (i : Nat) (v : PVar Φ) : WProg Φ Δ :=
  if i = 0 then ret (eVar s v) else
  withLit s (BitVec.ofNat 64 (2^(8*i))) <| withLit s (BitVec.ofNat 64 (2^(8*i+8))) <|
    extractT s (.there (.there v)) (.there top) top

private theorem byteT_runs (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState) (i : Nat) (hi : i < 8)
    {v : PVar Φ} {V : BitVec 64} (hv : lookupPhi φ v = V) :
    ∃ w, Runs φ δ st (byteT s i v) w ∧
      Syntax.ByteWidth.maskWord64 .b1 w = V >>> (8*i) &&& 0xff#64 := by
  have low (w : BitVec 64) : (w &&& 0xff#64).toNat = w.toNat % 2^8 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod w.toNat 8
  unfold byteT
  by_cases z : i = 0
  · subst z
    refine ⟨V, by rw [ite_eq_left rfl]; exact runs_ret (var_val s hv), ?_⟩
    rw [Syntax.ByteWidth.maskWord64_native]
    simp
  · refine ⟨BitVec.ofNat 64 (V.toNat / 2^(8*i) % 2^8), ?_, ?_⟩
    · rw [ite_eq_right z]
      exact runs_withLit s (runs_withLit s (extractT_eval s _ δ st _ _ _ V
        (there_val (there_val hv)) (8*i) 8 (by omega) (there_val top_val) top_val))
    · apply BitVec.eq_of_toNat_eq
      rw [low, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Syntax.ByteWidth.maskWord64,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have := Nat.mod_lt (V.toNat / 2^(8*i)) (show 0 < 2^8 by decide)
      omega

/-- Store bytes `i, i+1, ...` of `v`, `n` of them, at `a + i, a + i + 1, ...`. -/
def storeT {Φ : Ports} : (n i : Nat) → (a v : PVar Φ) → Prog Φ Δ .unit
  | 0, _, _, _ => .ret (Nat.le_refl 0) (.litUnit s.unused)
  | n + 1, i, a, v =>
    bind s (byteT s i v) <|
      .memStore 0 .b1 s.split s.split
        (.addrOffset (BitVec.ofNat 64 i) (.wordToAddr (eVar s (.there a)))) (eVar s top)
        (storeT n (i+1) (.there a) (.there v))

/-- `t` is `st` after byte stores: only space 0 and the meter differ. -/
structure Wrote (ops : Nat) (st t : MachineState) : Prop where
  low : st.meter ≤ t.meter + ops
  high : t.meter ≤ st.meter
  other : ∀ c, c ≠ 0 → t.mem c = st.mem c
  rest : t = { st with mem := t.mem, meter := t.meter }

theorem storeT_eval (δ : DeltaEnv Δ) (P : Nat) (V : BitVec 64) :
    {Φ : Ports} → (φ : PhiEnv Φ) → (n i : Nat) → (a v : PVar Φ) → (st : MachineState) →
    (m : PhysMem) → lookupPhi φ a = BitVec.ofNat 64 P → lookupPhi φ v = V → i + n ≤ 8 →
    BytesRel m st → n ≤ st.meter →
    ∃ t, outcome φ δ st (storeT s n i a v) = .ok () t ∧
      BytesRel (writePhysBytes m (P+i) (V >>> (8*i)) n) t ∧ Wrote n st t
  | _, _, 0, _, _, _, st, _, _, _, _, hb, _ =>
    ⟨st, rfl, hb, ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl, rfl⟩⟩
  | _, φ, n+1, i, a, v, st, m, ha, hv, hi, hb, hm => by
    obtain ⟨w, hw, mask⟩ := byteT_runs s φ δ st i (by omega) hv
    let mid : MachineState := { st with
      meter := st.meter - 1
      mem := fun spc adr =>
        if spc == 0 && decide (adr.toNat = (BitVec.ofNat 64 P + BitVec.ofNat 64 i).toNat)
        then Syntax.ByteWidth.maskWord64 .b1 w else st.mem spc adr }
    have hmid : BytesRel (writeMem m (physBase (P+i)) (UInt64.ofBitVec
        (putByte (m (physBase (P+i))).toBitVec (V >>> (8*i)) ((P+i) % 8)))) mid := by
      intro adr
      rw [physByte_write, Nat.mod_eq_of_lt adr.isLt]
      show (if ((0:Nat) == 0 && decide (adr.toNat = (BitVec.ofNat 64 P + BitVec.ofNat 64 i).toNat)) = true
        then Syntax.ByteWidth.maskWord64 .b1 w else st.mem 0 adr) = _
      rw [mask, hb adr, ← BitVec.ofNat_add, BitVec.toNat_ofNat]
      by_cases e : adr.toNat = (P+i) % 2^64 <;> simp [e]
    obtain ⟨t, ht, bt, wt⟩ := storeT_eval δ P V (push φ w) n (i+1) (.there a) (.there v) mid _
      (there_val ha) (there_val hv) (by omega) hmid (by show n ≤ st.meter - 1; omega)
    refine ⟨t, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [storeT, bind_ok s φ δ st _ _ _ _ hw]
      refine Eq.trans ?_ ht
      have z : (st.meter == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
      have addr : evalExpr (push φ w) δ (.addrOffset (BitVec.ofNat 64 i)
          (.wordToAddr (eVar s (.there a)))) = BitVec.ofNat 64 P + BitVec.ofNat 64 i :=
        congrArg (fun x : BitVec 64 => x + BitVec.ofNat 64 i) ha
      unfold outcome
      simp only [evalSem, z, Bool.false_eq_true, ↓reduceIte, s.env, addr]
      rfl
    · rw [writePhysBytes_succ, ← BitVec.shiftRight_add]
      have e : 8 * i + 8 = 8 * (i+1) := by omega
      rw [e]
      exact bt
    · have := wt.low; show st.meter ≤ t.meter + (n+1)
      have : mid.meter = st.meter - 1 := rfl
      omega
    · exact Nat.le_trans wt.high (Nat.sub_le _ _)
    · intro c hc
      rw [wt.other c hc]
      funext adr
      show (if (c == 0 && _) = true then _ else st.mem c adr) = st.mem c adr
      rw [beq_eq_false_iff_ne.mpr hc]
      rfl
    · exact wt.rest

/-- A table store as a Core program: check, translate, then write the bytes. -/
def storeOpT (mode : Rv64AccessMode) (w : Rv64SWidth) (va v : PVar Φ) : Prog Φ Δ .unit :=
  accessT s mode .store w.bytes va (storeT s w.bytes 0 top (.there (.there v))) (.litUnit s.unused)

theorem storeOpT_eval (φ : PhiEnv Φ) (δ : DeltaEnv Δ) (st : MachineState) (m : Rv64SailMem)
    (mode : Rv64AccessMode) (w : Rv64SWidth) {va v : PVar Φ} {A V : Rv64Word}
    (ha : lookupPhi φ va = A) (hv : lookupPhi φ v = V) (hb : BytesRel m.phys st)
    (hp : PortAt m st.mem mode .store w.bytes A) (hm : 2 + w.bytes ≤ st.meter) :
    match rv64SailSig.evalStore (mode, w) m A V with
    | none => ∃ t, outcome φ δ st (storeOpT s mode w va v) = .trapped .capFault t ∧
        Read (2 + w.bytes) st t
    | some (m', _, _) => ∃ t, outcome φ δ st (storeOpT s mode w va v) = .ok () t ∧
        BytesRel m'.phys t ∧ Wrote (2 + w.bytes) st t := by
  have wide : 0 < w.bytes ∧ w.bytes < 2^64 := by cases w <;> decide
  have eight : w.bytes ≤ 8 := by cases w <;> decide
  have refuse (no : accessAllowed m mode .store A.toNat w.bytes = false) :
      ∃ t, outcome φ δ st (storeOpT s mode w va v) = .trapped .capFault t ∧
        Read (2 + w.bytes) st t := by
    obtain ⟨t, ht, rt⟩ := accessT_refused s φ δ st m mode .store w.bytes wide ha hp (by omega)
      (storeT s w.bytes 0 top (.there (.there v))) (.litUnit s.unused) no
    exact ⟨t, ht, rt.weaken (by omega)⟩
  change match (match rv64SailTranslate m mode A.toNat w.bytes with
    | none => none
    | some (a, pt) =>
      if pt.permW then
        some ({ m with phys := storeSubwordPhys w m.phys a V }, [(BitVec.ofNat 64 a, w.bytes)], 1)
      else none : Option (Rv64SailMem × List (Rv64Word × Nat) × Nat)) with
    | none => _
    | some (m', _, _) => _
  cases tr : rv64SailTranslate m mode A.toNat w.bytes with
  | none => exact refuse (by rw [accessAllowed, tr])
  | some pair =>
    obtain ⟨pa, pt⟩ := pair
    cases hr : pt.permW with
    | false =>
      have no := refuse (by rw [accessAllowed, tr]; exact hr)
      simp only [hr, Bool.false_eq_true, ↓reduceIte]
      exact no
    | true =>
      simp only [hr, ↓reduceIte]
      obtain ⟨t, ht, rt⟩ := accessT_allowed s φ δ st m mode .store w.bytes wide ha hp (by omega)
        (storeT s w.bytes 0 top (.there (.there v))) (.litUnit s.unused)
        (by rw [accessAllowed, tr]; exact hr) tr
      obtain ⟨u, hu, bu, wu⟩ := storeT_eval s δ pa V (push (push φ 0#64) (BitVec.ofNat 64 pa))
        w.bytes 0 top (.there (.there v)) t m.phys top_val (there_val (there_val hv)) (by omega)
        (rt.bytes hb) (by have := rt.low; omega)
      refine ⟨u, ht.trans hu, ?_, ?_, Nat.le_trans wu.high rt.high, ?_, ?_⟩
      · rw [Nat.mul_zero, BitVec.ushiftRight_zero, Nat.add_zero] at bu
        exact bu
      · have := rt.low; have := wu.low; omega
      · intro c hc
        rw [wu.other c hc, rt.mem]
      · have e := wu.rest
        rw [rt.rest] at e
        exact e

end Writes

end Aurora.Mounts.Rv64SailMount.Core
end
