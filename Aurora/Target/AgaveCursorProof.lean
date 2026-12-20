module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveCursor
public import Aurora.Target.AgaveCursorMemory
public import Aurora.Target.AgaveBlock

/-! Metered execution of the aligned account walk on SvmMount. Proofs use
offsets in the real input bytes and real little-endian stack slots. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Mounts.SvmMount Aurora.Target.SbpfV3

open Aurora.Lift

theorem runVault_after_steps (n cu : Nat) (s t : SvmV3State)
    (h : runMachineSteps svmV3Machine n s = some t) :
    runVault (cu+n) s = runVault cu t := by
  induction n generalizing s with
  | zero =>
    rw [runMachineSteps] at h
    rw [Option.some.inj h]
    rfl
  | succ n ih =>
    rw [runMachineSteps] at h
    rw [Nat.add_succ, runVault]
    cases e : svmV3Machine.step s <;> rw [e] at h <;> first | contradiction | exact ih _ h

private theorem extraFuel (fuel extra : Nat) (st : SvmV3State) (out : UInt64 × ByteArray)
    (ok : runVault fuel st = some out) : runVault (fuel + extra) st = some out := by
  induction fuel generalizing st with
  | zero => contradiction
  | succ n ih =>
    rw [runVault] at ok
    rw [Nat.succ_add,runVault]
    cases step : svmV3Machine.step st <;> rw [step] at ok <;> first | exact ok | exact ih _ ok

/-- A paid prefix can be discharged before a length-budgeted continuation.
The syscall surcharge affects the CU counter independently from the number
of instructions that have been fetched. -/
theorem Executes.thenPaid {before tail : List SbpfInsn} {steps fee : Nat}
    {b s t : ByteArray} {r u : Regs} {out : UInt64 × ByteArray}
    (exec : Executes before steps fee b r s u t) (enough : steps ≤ fee)
    (cont : Returns tail u b t out)
    (text : Array UInt64) (pc cu : Nat)
    (fit : pc + (before ++ tail).length ≤ 2^64) (paid : fee + tail.length ≤ cu)
    (image : EncodedAt text pc (before ++ tail)) :
    runVault cu (vaultState text pc cu r b s) = some out := by
  rw [List.length_append] at fit
  have prefixRun := exec text pc (cu-fee) (by omega) (by
    intro j i hj
    have lt := (List.getElem?_eq_some_iff.mp hj).choose
    exact image j i (by rw [List.getElem?_append_left lt,hj]))
  rw [Nat.sub_add_cancel (by omega : fee ≤ cu)] at prefixRun
  have next := cont text (pc+before.length) (cu-fee) (by omega) (by omega) (by
    intro j i hj
    rw [Nat.add_assoc]
    exact image _ i (by rw [List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left,hj]))
  have enter := runVault_after_steps _ (cu-steps) _ _ prefixRun
  rw [Nat.sub_add_cancel (by omega : steps ≤ cu)] at enter
  rw [enter,show cu-steps = cu-fee + (fee-steps) by omega]
  exact extraFuel _ _ _ _ next

/-- A block with no surcharge can transfer to any length-budgeted continuation.
Use Executes.append instead to compose with extra syscall charges. -/
theorem Executes.thenReturns {code tail : List SbpfInsn} {n : Nat}
    {r u : Regs} {b s t : ByteArray} {out : UInt64 × ByteArray}
    (h : Executes code n n b r s u t) (cost : n ≤ code.length)
    (k : Returns tail u b t out) : Returns (code ++ tail) r b s out := by
  intro text pc cu hp hc he
  exact h.thenPaid (Nat.le_refl _) k text pc cu hp (by rw [List.length_append] at hc; omega) he

namespace AgaveCursor

/-- The virtual stride from Serialize.writeAccount, including rent_epoch. -/
@[expose] def stride (dlen : Nat) : Nat := 88 + (dlen + 7) / 8 * 8 + 10240 + 8

@[expose] def frameOff (i : Nat) : Nat := 4088 - 8*i

/-- Load or store a pointer, never a 16-bit displacement of the input region. -/
@[expose] def save (b : ByteArray) (i off : Nat) : ByteArray :=
  storeLE64 b (frameOff i) (addr off) 8

theorem slot_bounds (i : Nat) (h : i < 255) :
    61440 ≤ (accountSlot i).toNat ∧ (accountSlot i).toNat ≤ 65528 ∧
    (accountSlot i).toNat - 61440 = frameOff i := by
  rw [accountSlot, UInt16.toNat_ofNat', frameOff, Nat.mod_eq_of_lt (by omega)]
  omega

theorem advance_bound (off i dlen : Nat) (h : off ≤ 8 + i * 16787552)
    (hd : dlen < 2^24) : off + stride dlen ≤ 8 + (i+1) * 16787552 := by
  unfold stride
  omega

theorem small_length (d : UInt64) : svmAluVal .v3 .w64 .rsh false d 24 = 0 ↔ d.toNat < 2^24 := by
  change d >>> 24 = 0 ↔ d.toNat < 2^24
  rw [← UInt64.toNat_inj, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  change d.toNat / 2^24 = 0 ↔ _
  omega

theorem advance_addr (off : Nat) (d : UInt64) (h : d.toNat < 2^24) :
    addr off + ((d + 7) >>> 3 <<< 3) + 10336 = addr (off + stride d.toNat) := by
  have ha : ((d + 7) >>> 3 <<< 3) = UInt64.ofNat ((d.toNat + 7) / 8 * 8) := by
    rw [← UInt64.toNat_inj, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, UInt64.toNat_add,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, UInt64.toNat_ofNat']
    change (((d.toNat + 7) % 2^64 / 8 * 8) % 2^64) = _
    rw [Nat.mod_eq_of_lt (by omega : d.toNat + 7 < 2^64)]
  rw [ha, addr_add]
  change addr _ + UInt64.ofNat 10336 = _
  rw [addr_add]
  apply congrArg addr
  unfold stride
  omega

variable {r : Regs} {b stack : ByteArray} {tail : List SbpfInsn} {out : UInt64 × ByteArray}

private theorem movI (b s : ByteArray) (r : Regs) (d : SbpfReg) (v : UInt32) :
    Executes [.mov64Imm d v] 1 1 b r s (setRegFn r d.mounted (sx32 v)) s :=
  Executes.alu _ _ _ _ .w64 .mov d.mounted (.imm v) _ rfl rfl

private theorem shr1 (b s : ByteArray) (r : Regs) :
    Executes [.rsh64 .r1 .r2] 1 1 b r s (setRegFn r 1 (r 1 >>> (r 2 % 64))) s :=
  Executes.alu _ _ _ _ .w64 .rsh 1 (.reg 2) _ rfl rfl

private theorem shl2 (b s : ByteArray) (r : Regs) (d : SbpfReg) :
    Executes [.lsh64 d .r2] 1 1 b r s (setRegFn r d.mounted (r d.mounted <<< (r 2 % 64))) s :=
  Executes.alu _ _ _ _ .w64 .lsh d.mounted (.reg 2) _ rfl rfl

private theorem add7 (b s : ByteArray) (r : Regs) :
    Executes [.add64 .r7 .r1] 1 1 b r s (setRegFn r 7 (r 7 + r 1)) s :=
  Executes.alu _ _ _ _ .w64 .add 7 (.reg 1) _ rfl rfl
private theorem load (insn : SbpfInsn) (width : SvmMemSz) (off : UInt16)
    (hd : VaultPredicate.decoded insn = .load width 1 7 off) (p : Nat)
    (hr : r 7 + sx16 off = addr p) (hp : p < 2^32)
    (hb : p + width.bytes ≤ b.size)
    : Executes [insn] 1 1 b r stack (setRegFn r 1 (loadLE64 b p width.bytes)) stack := by
  apply Executes.one
  intro t pc cu
  rw [svmV3RefStepAt, VaultPredicate.decoded_eq, hd]
  have m : ({ text := t } : SvmProgram).memCfg = {} := rfl
  simp only [svmV3RefExec, vaultState, Nat.succ_sub_one, Nat.succ_le_succ_iff,
    Nat.zero_le, decide_true, ↓reduceIte, hr, m, translate b stack p _ hp hb, UInt64.ofNat_add]
  rfl

private theorem marker (p : Nat) (hr : r 7 = addr p) (hp : p < 2^32)
    (hb : p + 1 ≤ b.size)
    : Executes [.ldxb .r1 .r7 0] 1 1 b r stack (setRegFn r 1 (loadLE64 b p 1)) stack := by
  refine load _ .b 0 rfl p ?_ hp hb
  rw [hr, show sx16 0 = 0 by decide, UInt64.add_zero]

private theorem lengthWord (p : Nat) (hr : r 7 = addr p) (hp : p + 80 < 2^32)
    (hb : p + 88 ≤ b.size)
    : Executes [.ldxdw .r1 .r7 80] 1 1 b r stack (setRegFn r 1 (loadLE64 b (p+80) 8)) stack := by
  refine load _ .q 80 rfl (p+80) ?_ hp hb
  rw [hr, show sx16 80 = UInt64.ofNat 80 by decide, addr_add]

private theorem push (i p : Nat) (hi : i < 255) (hs : 4096 ≤ stack.size)
    (hp : r 7 = addr p) (hf : r 10 = stackRegionStart + 4096)
    : Executes [.stxdw .r10 .r7 (accountSlot i)] 1 1 b r stack r (save stack i p) := by
  apply Executes.one
  intro t pc cu
  rw [svmV3RefStepAt, VaultPredicate.decoded_eq, VaultPredicate.decoded]
  change svmV3RefExec _ (.store .q 10 (accountSlot i) (.reg 7)) = _
  obtain ⟨lo,hi',eq⟩ := slot_bounds i hi
  have m : ({ text := t } : SvmProgram).memCfg = {} := rfl
  have ng (a : UInt64) : (vaultMem b stack).growForWrite {} a 8 = vaultMem b stack := rfl
  have tr := vault_stack_translate b stack _ true lo hi' hs
  simp only [svmV3RefExec, vaultState, Nat.succ_sub_one, Nat.succ_le_succ_iff,
    Nat.zero_le, decide_true, ↓reduceIte, m, hf, hp, SvmMemSz.bytes, ng,
    tr, eq, SvmOperand.evalSx, vault_stack_store, UInt64.ofNat_add, save]
  rfl

private theorem skip_exit (v : UInt32) (h : r 1 = sx32 v)
    (k : Returns tail r b stack out) :
    Returns (.jeqImm .r1 v 1 :: .exit :: tail) r b stack out := by
  apply returns_jeq_one
  have h1 : r SbpfReg.r1.mounted = sx32 v := h
  rw [ite_eq_left (beq_iff_eq.mpr h1)]
  exact k

private theorem take_exit (v : UInt32) (h : r 1 ≠ sx32 v) (he : r 0 = agaveStatusInvalidAccountData) :
    Returns (.jeqImm .r1 v 1 :: .exit :: tail) r b stack (agaveStatusInvalidAccountData, b) := by
  apply returns_jeq_one
  have h1 : r SbpfReg.r1.mounted ≠ sx32 v := h
  rw [ite_eq_right (fun e => h1 (beq_iff_eq.mp e)), ← he]
  exact returns_exit

private theorem step_record (i p : Nat) (hi : i < 255) (hs : 4096 ≤ stack.size)
    (hp : r 7 = addr p) (hf : r 10 = stackRegionStart + 4096)
    (room : p+80 < 2^32) (hb : p+88 ≤ b.size)
    (tag : loadLE64 b p 1 = 255) (small : (loadLE64 b (p+80) 8).toNat < 2^24) :
    ∃ r' : Regs, Executes (record i) 14 14 b r stack r' (save stack i p) ∧
      r' 0 = r 0 ∧ r' 6 = r 6 ∧ r' 7 = addr (p + stride (loadLE64 b (p+80) 8).toNat) ∧
      r' 8 = r 8 ∧ r' 9 = r 9 ∧ r' 10 = r 10 := by
  have block := marker (stack := stack) p hp (by omega) (by omega : p+1 ≤ b.size)
  have block := block.append (Executes.jeq _ _ _ .r1 255 .exit (by exact tag))
  have block := block.append (lengthWord p (by exact hp) room hb)
  have block := block.append (movI _ _ _ .r2 24)
  have block := block.append (shr1 _ _ _)
  have block := block.append (Executes.jeq _ _ _ .r1 0 .exit (by exact (small_length _).mpr small))
  have block := block.append (push i p hi hs (by exact hp) (by exact hf))
  have block := block.append (lengthWord p (by exact hp) room hb)
  have block := block.append (Executes.addImm _ _ _ .r1 7)
  have block := block.append (movI _ _ _ .r2 3)
  have block := block.append (shr1 _ _ _)
  have block := block.append (shl2 _ _ _ .r1)
  have block := block.append (add7 _ _ _)
  have block := block.append (Executes.addImm _ _ _ .r7 10336)
  refine ⟨_,block,rfl,rfl,?_,rfl,rfl,rfl⟩
  change r 7 + (((loadLE64 b (p+80) 8) + 7) >>> 3 <<< 3) + 10336 = _
  rw [hp, advance_addr p _ small]

private theorem prepend {i : SbpfInsn} {s : ByteArray} {u : Regs}
    (ex : Executes [i] 1 1 b r stack u s)
    (k : Returns tail u b s out) : Returns (i :: tail) r b stack out :=
  ex.thenReturns (Nat.le_refl 1) k

/-- Both kinds of rejection terminate before consulting any bytes of the
following record, irrespective of the verifier or other remaining code. -/
private theorem bad_record (i p : Nat) (hp : r 7 = addr p)
    (he : r 0 = agaveStatusInvalidAccountData) (room : p+80 < 2^32) (hb : p+1 ≤ b.size)
    (bad : loadLE64 b p 1 = 255 → p+88 ≤ b.size ∧ 2^24 ≤ (loadLE64 b (p+80) 8).toNat) :
    Returns (record i ++ tail) r b stack (agaveStatusInvalidAccountData, b) := by
  refine prepend (marker p hp (by omega) hb) ?_
  by_cases tag : loadLE64 b p 1 = 255
  · refine skip_exit 255 ?_ ?_
    · exact tag
    obtain ⟨room',large⟩ := bad tag
    refine prepend (lengthWord p (by exact hp) room room') ?_
    refine prepend (movI _ _ _ .r2 24) ?_
    refine prepend (shr1 _ _ _) ?_
    refine take_exit 0 ?_ ?_
    · exact fun h => (Nat.not_lt_of_le large) ((small_length _).mp h)
    · exact he
  · refine take_exit 255 ?_ ?_
    · exact tag
    · exact he

/-- A readable prefix describes only bytes actually examined by this walk.
The suffix may end immediately at a rejecting duplicate marker. -/
@[expose] def Headers (b : ByteArray) : Nat → List Nat → Prop
  | _, [] => True
  | p, d :: ds => p+88 ≤ b.size ∧ loadLE64 b p 1 = 255 ∧
      (loadLE64 b (p+80) 8).toNat = d ∧ d < 2^24 ∧ Headers b (p + stride d) ds

/-- Absolute byte offset of the next header or instruction-length word. -/
@[expose] def skipRecords (p : Nat) (ds : List Nat) : Nat :=
  ds.foldl (fun a d => a + stride d) p

theorem skipRecords_cons (p d : Nat) (ds : List Nat) :
    skipRecords p (d :: ds) = skipRecords (p + stride d) ds := rfl

@[expose] def saveAll : ByteArray → Nat → Nat → List Nat → ByteArray
  | stack, _, _, [] => stack
  | stack, i, p, d :: ds => saveAll (save stack i p) (i+1) (p+stride d) ds

theorem end_bound (ds : List Nat) (p i : Nat)
    (hs : Headers b p ds) (hp : p ≤ 8 + i*16787552) :
    skipRecords p ds ≤ 8 + (i+ds.length)*16787552 := by
  induction ds generalizing i p with
  | nil => exact hp
  | cons d ds ih =>
    obtain ⟨_, _, _, dl, ht⟩ := hs
    rw [skipRecords_cons, List.length_cons, show i + (ds.length+1) = i+1+ds.length by omega]
    exact ih _ _ ht (advance_bound _ _ _ hp dl)

/-- Even a maximal 255-account prefix retains a full 32-byte program id after
an 1812-byte payload. r7 and the trailing range stay inside region four. -/
theorem trailer_fits (ds : List Nat) (payload : Nat) (hn : ds.length ≤ 255)
    (hs : Headers b 8 ds) (hp : payload ≤ 10*1024*1024) :
    skipRecords 8 ds + 8 + payload + 32 < 2^32 := by
  have := end_bound ds 8 0 hs (by decide)
  omega

theorem save_size (stack : ByteArray) (i p : Nat) : (save stack i p).size = stack.size :=
  size_storeLE64 _ _ _ _

theorem save_value (stack : ByteArray) (i p : Nat) (hs : 4096 ≤ stack.size) :
    loadLE64 (save stack i p) (frameOff i) 8 = addr p :=
  loadLE64_storeLE64_same stack (frameOff i) (addr p) (by unfold frameOff; omega)

theorem saveAll_size (stack : ByteArray) (i p : Nat) (ds : List Nat) :
    (saveAll stack i p ds).size = stack.size := by
  induction ds generalizing stack i p with
  | nil => rfl
  | cons d ds ih => rw [saveAll, ih, save_size]

theorem saveAll_prior (stack : ByteArray) (i p : Nat) (ds : List Nat)
    (j : Nat) (hj : j < i) (hi : i + ds.length ≤ 255) :
    loadLE64 (saveAll stack i p ds) (frameOff j) 8 = loadLE64 stack (frameOff j) 8 := by
  induction ds generalizing i p stack with
  | nil => rfl
  | cons d ds ih =>
    rw [List.length_cons] at hi
    rw [saveAll, ih _ _ _ (by omega) (by omega), save, loadLE64_storeLE64_other]
    unfold frameOff
    omega

/-- Every later instruction can recover its account's header pointer by
LDXDW from r10 with an ordinary small negative stack displacement. -/
theorem saved_pointer (stack : ByteArray) (i p : Nat) (ds : List Nat)
    (j : Nat) (hj : j < ds.length) (hi : i + ds.length ≤ 255) (hs : 4096 ≤ stack.size) :
    loadLE64 (saveAll stack i p ds) (frameOff (i+j)) 8 = addr (skipRecords p (ds.take j)) := by
  induction ds generalizing i p stack j with
  | nil => exact (Nat.not_lt_zero _ hj).elim
  | cons d ds ih =>
    rw [List.length_cons] at hi hj
    cases j with
    | zero =>
      rw [Nat.add_zero i, saveAll, saveAll_prior _ _ _ _ _ (by omega) (by omega),
        save_value _ _ _ hs]
      rfl
    | succ j =>
      rw [saveAll, List.take_succ_cons, skipRecords_cons,
        show i + j.succ = i + 1 + j by omega]
      exact ih _ _ _ _ (by omega) (by omega) (by rw [save_size]; exact hs)

theorem records_cons (i n : Nat) :
    records i (n+1) = record i ++ records (i+1) n := by
  rw [records, List.range'_succ, List.flatMap_cons]
  rfl

theorem records_append (i n k : Nat) :
    records i (n+k) = records i n ++ records (i+n) k := by
  simp only [records, ← List.flatMap_append, List.range'_append_1]

theorem records_length (i n : Nat) :
    (records i n).length = 16*n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [records_cons, List.length_append, ih, show (record i).length = 16 by rfl]
    omega

private theorem walk (i p : Nat) (ds : List Nat)
    (hn : i+ds.length ≤ 255) (hf : r 10 = stackRegionStart + 4096)
    (hs : 4096 ≤ stack.size) (h7 : r 7 = addr p)
    (room : p ≤ 8 + i*16787552) (ok : Headers b p ds) :
    ∃ u : Regs, Executes (records i ds.length) (14*ds.length) (14*ds.length)
      b r stack u (saveAll stack i p ds) ∧
      u 0 = r 0 ∧ u 6 = r 6 ∧ u 7 = addr (skipRecords p ds) ∧
      u 8 = r 8 ∧ u 9 = r 9 ∧ u 10 = r 10 := by
  induction ds generalizing i p stack r with
  | nil => exact ⟨r, Executes.nil, rfl, rfl, h7, rfl, rfl, rfl⟩
  | cons d ds ih =>
    obtain ⟨hb,tag,len,small,ok⟩ := ok
    rw [List.length_cons] at hn
    obtain ⟨u, first, hu0, hu6, hu7, hu8, hu9, hu10⟩ :=
      step_record i p (by omega) hs h7 hf (by omega) hb tag (by rw [len]; exact small)
    rw [len] at hu7
    obtain ⟨v, next, hv0, hv6, hv7, hv8, hv9, hv10⟩ :=
      ih (stack := save stack i p) (i+1) _ (by omega) (hu10.trans hf) (by rw [save_size]; exact hs) hu7
        (advance_bound _ _ _ room small) ok
    rw [List.length_cons, records_cons, saveAll, skipRecords_cons, Nat.mul_succ,
      Nat.add_comm (14 * ds.length)]
    exact ⟨v, first.append next, hv0.trans hu0, hv6.trans hu6, hv7, hv8.trans hu8, hv9.trans hu9,
      hv10.trans hu10⟩

private theorem count_value (n : Nat) (hn : n ≤ 255) : sx32 (UInt32.ofNat n) = UInt64.ofNat n := by
  have ht : (UInt32.ofNat n).toNat = n := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have msb : (UInt32.ofNat n).toBitVec.msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, UInt32.toNat_toBitVec, ht]
    omega
  apply UInt64.toNat_inj.mp
  change ((UInt32.ofNat n).toBitVec.signExtend 64).toNat = _
  rw [BitVec.toNat_signExtend, msb, BitVec.toNat_setWidth, UInt32.toNat_toBitVec, ht,
    UInt64.toNat_ofNat']
  rfl

private theorem error_code (b s : ByteArray) (r : Regs) :
    ∃ u : Regs, Executes setError 3 3 b r s u s ∧ u 0 = agaveStatusInvalidAccountData ∧
      u 1 = r 1 ∧ u 8 = r 8 ∧ u 9 = r 9 ∧ u 10 = r 10 := by
  have code := ((movI b s r .r0 4).append (movI _ _ _ .r2 32)).append (shl2 _ _ _ .r0)
  exact ⟨_,code,rfl,rfl,rfl,rfl,rfl⟩

private theorem count_read (r : Regs) (b s : ByteArray)
    (h1 : r 1 = inputRegionStart) (hb : 8 ≤ b.size) :
    ∃ u : Regs, Executes (setError ++ [.mov64Reg .r6 .r1, .ldxdw .r1 .r6 0]) 5 5 b r s u s ∧
      u 0 = agaveStatusInvalidAccountData ∧ u 1 = loadLE64 b 0 8 ∧
      u 6 = inputRegionStart ∧ u 8 = r 8 ∧ u 9 = r 9 ∧ u 10 = r 10 := by
  obtain ⟨u, h, h0, hu1, h8, h9, h10⟩ := error_code b s r
  have h6 := hu1.trans h1
  have m := h.append (Executes.mov _ _ _ .r6 .r1)
  have t := m.append (Executes.load _ _ _ .r1 .r6 0 ⟨.input 0,0⟩ (by
    change (vaultMem b s).translate {} (u 1 + sx16 0) 8 false = _
    rw [h6]
    exact vault_translate b s 0 false (by decide) hb))
  exact ⟨_,t,h0,rfl,h6,h8,h9,h10⟩

private theorem start (n : Nat) (hn : n ≤ 255) (h1 : r 1 = inputRegionStart)
    (hb : 8 ≤ b.size) (count : loadLE64 b 0 8 = UInt64.ofNat n) (stack : ByteArray) :
    ∃ u : Regs, Executes (prologue n) 8 8 b r stack u stack ∧
      u 0 = agaveStatusInvalidAccountData ∧ u 6 = inputRegionStart ∧
      u 7 = addr 8 ∧ u 8 = r 8 ∧ u 9 = r 9 ∧ u 10 = r 10 := by
  obtain ⟨u, h, h0, hu1, h6, h8, h9, h10⟩ := count_read r b stack h1 hb
  have test := h.append (Executes.jeq _ _ _ .r1 (UInt32.ofNat n) .exit (by
    rw [count_value n hn]; exact hu1.trans count))
  have block := (test.append (Executes.mov _ _ _ .r7 .r6)).append (Executes.addImm _ _ _ .r7 8)
  refine ⟨_, block, h0, h6, ?_, h8, h9, h10⟩
  change u 6 + 8 = _
  rw [h6]
  rfl

/-- A successful prefix spends exactly 8 + 14n compute units. The retained
suffix budget can be chosen independently of its instruction count. -/
theorem executes_cursor (ds : List Nat) (hn : ds.length ≤ 255)
    (h1 : r 1 = inputRegionStart) (hf : r 10 = stackRegionStart + 4096)
    (hs : 4096 ≤ stack.size) (hb : 8 ≤ b.size) (count : loadLE64 b 0 8 = UInt64.ofNat ds.length)
    (ok : Headers b 8 ds) :
    ∃ u : Regs, Executes (agaveCursor ds.length) (8 + 14*ds.length) (8 + 14*ds.length)
      b r stack u (saveAll stack 0 8 ds) ∧
      u 0 = agaveStatusInvalidAccountData ∧ u 6 = inputRegionStart ∧
      u 7 = addr (skipRecords 8 ds) ∧ u 8 = r 8 ∧ u 9 = r 9 ∧ u 10 = r 10 := by
  obtain ⟨u,e,hu0,hu6,hu7,hu8,hu9,hu10⟩ := start _ hn h1 hb count stack
  obtain ⟨v,t,hv0,hv6,hv7,hv8,hv9,hv10⟩ :=
    walk 0 8 ds (by omega) (hu10.trans hf) hs hu7 (by decide) ok
  rw [agaveCursor, ite_eq_left hn]
  exact ⟨v, e.append t, hv0.trans hu0, hv6.trans hu6, hv7, hv8.trans hu8, hv9.trans hu9,
    hv10.trans hu10⟩

theorem cursor_length (n : Nat) (hn : n ≤ 255) :
    (agaveCursor n).length = 9 + 16*n := by
  rw [agaveCursor, ite_eq_left hn, List.length_append, records_length]
  rfl

/-- The cursor enters an arbitrary continuation with r7 at the instruction
length, every frame slot pointing at its proper account, and every input byte
unchanged. No assumption about the arity, data lengths or trailing program is
made beyond the v1 loader's bounds and readability of the visited headers. -/
theorem returns_cursor (ds : List Nat) (hn : ds.length ≤ 255)
    (h1 : r 1 = inputRegionStart) (hf : r 10 = stackRegionStart + 4096)
    (hs : 4096 ≤ stack.size) (hb : 8 ≤ b.size) (count : loadLE64 b 0 8 = UInt64.ofNat ds.length)
    (ok : Headers b 8 ds)
    (k : ∀ (r' : Regs) (s : ByteArray), r' 0 = agaveStatusInvalidAccountData →
      r' 6 = inputRegionStart → r' 7 = addr (skipRecords 8 ds) →
      r' 8 = r 8 → r' 9 = r 9 → r' 10 = r 10 → s.size = stack.size →
      (∀ j, j < ds.length → loadLE64 s (frameOff j) 8 = addr (skipRecords 8 (ds.take j))) →
      Returns tail r' b s out) :
    Returns (agaveCursor ds.length ++ tail) r b stack out := by
  obtain ⟨u, h, h0, h6, h7, h8, h9, h10⟩ := executes_cursor ds hn h1 hf hs hb count ok
  apply h.thenReturns (by rw [cursor_length _ hn]; omega)
  refine k u _ h0 h6 h7 h8 h9 h10 (saveAll_size _ _ _ _) ?_
  intro j hj
  simpa only [Nat.zero_add] using saved_pointer stack 0 8 ds j hj (by omega) hs

/-- A mismatch at the first word requires no valid account record. -/
theorem rejects_count (n : Nat) (hn : n ≤ 255) (h1 : r 1 = inputRegionStart)
    (hb : 8 ≤ b.size) (count : loadLE64 b 0 8 ≠ UInt64.ofNat n) :
    Returns (agaveCursor n ++ tail) r b stack (agaveStatusInvalidAccountData,b) := by
  obtain ⟨u,h,h0,hu1,_⟩ := count_read r b stack h1 hb
  rw [agaveCursor, ite_eq_left hn]
  apply h.thenReturns (Nat.le_refl 5)
  refine take_exit _ ?_ h0
  rw [count_value n hn, hu1]
  exact count

/-- A marker other than 0xff, or a length exceeding 24 bits, terminates at
that record. Earlier writes were confined to the frame. -/
theorem rejects_record (ds : List Nat) (n : Nat) (hn : n ≤ 255) (before : ds.length < n)
    (h1 : r 1 = inputRegionStart) (hf : r 10 = stackRegionStart + 4096)
    (hs : 4096 ≤ stack.size) (hb : 8 ≤ b.size) (count : loadLE64 b 0 8 = UInt64.ofNat n)
    (ok : Headers b 8 ds) (last : skipRecords 8 ds + 1 ≤ b.size)
    (bad : loadLE64 b (skipRecords 8 ds) 1 = 255 →
      skipRecords 8 ds + 88 ≤ b.size ∧ 2^24 ≤ (loadLE64 b (skipRecords 8 ds + 80) 8).toNat) :
    Returns (agaveCursor n ++ tail) r b stack (agaveStatusInvalidAccountData,b) := by
  rw [agaveCursor, ite_eq_left hn, List.append_assoc]
  obtain ⟨u, head, hu0, _, hu7, _, _, hu10⟩ := start _ hn h1 hb count stack
  apply head.thenReturns (by exact Nat.le_succ 8)
  have len : records 0 n = records 0 ds.length ++ records ds.length (n - ds.length - 1 + 1) := by
    have he := records_append 0 ds.length (n - ds.length - 1 + 1)
    rw [Nat.zero_add, show ds.length + (n - ds.length - 1 + 1) = n by omega] at he
    exact he
  rw [len, List.append_assoc]
  obtain ⟨v, steps, hv0, _, hv7, _⟩ :=
    walk 0 8 ds (by omega) (hu10.trans hf) hs hu7 (by decide) ok
  apply steps.thenReturns (by rw [records_length]; omega)
  rw [records_cons, List.append_assoc]
  apply bad_record ds.length _ hv7 (hv0.trans hu0) _ last bad
  have := end_bound ds 8 0 ok (by decide)
  omega

/-- Bounds are checked before narrowing either the arity or slot offsets. -/
theorem rejects_arity (n : Nat) (hn : 255 < n) :
    Returns (agaveCursor n ++ tail) r b stack (agaveStatusInvalidAccountData,b) := by
  rw [agaveCursor, ite_eq_right (Nat.not_le_of_lt hn)]
  obtain ⟨u, code, h0, _⟩ := error_code b stack r
  rw [List.append_assoc]
  apply code.thenReturns (Nat.le_refl 3)
  rw [← h0]
  exact returns_exit

/-- A complete stack load recovers the header address created by the walk. -/
theorem fetch_saved (b stack : ByteArray) (ds : List Nat) (j : Nat) (hj : j < ds.length)
    (hn : ds.length ≤ 255) (hs : 4096 ≤ stack.size) :
    let mem := vaultMem b (saveAll stack 0 8 ds)
    let ptr := stackRegionStart + 4096 + sx16 (accountSlot j)
    (mem.translate {} ptr 8 false).map (fun l => mem.load l 8) =
      some (addr (skipRecords 8 (ds.take j))) := by
  obtain ⟨lo,hi,eq⟩ := slot_bounds j (by omega)
  have len : 4096 ≤ (saveAll stack 0 8 ds).size := by rw [saveAll_size]; exact hs
  dsimp only
  rw [vault_stack_translate b _ _ false lo hi len, eq, Option.map_some]
  exact congrArg some (by
    rw [vault_stack_load]
    simpa only [Nat.zero_add] using saved_pointer stack 0 8 ds j hj (by omega) hs)

/-- Entry to account-specific guards. The first operation in the vault body
uses this exact LDXDW to recover the base for account zero. -/
theorem executes_account (ds : List Nat) (hn : ds.length ≤ 255) (j : Nat) (hj : j < ds.length)
    (dst : SbpfReg) (h1 : r 1 = inputRegionStart) (hf : r 10 = stackRegionStart + 4096)
    (hs : 4096 ≤ stack.size) (hb : 8 ≤ b.size) (count : loadLE64 b 0 8 = UInt64.ofNat ds.length)
    (ok : Headers b 8 ds) :
    ∃ u : Regs,
      Executes (agaveCursor ds.length ++ [.ldxdw dst .r10 (accountSlot j)]) (8+14*ds.length+1)
        (8+14*ds.length+1) b r stack (setRegFn u dst.mounted (addr (skipRecords 8 (ds.take j))))
          (saveAll stack 0 8 ds) ∧
      u 0 = agaveStatusInvalidAccountData ∧ u 6 = inputRegionStart ∧
      u 7 = addr (skipRecords 8 ds) ∧ u 8 = r 8 ∧ u 9 = r 9 ∧ u 10 = r 10 := by
  obtain ⟨u, ex, post⟩ := executes_cursor ds hn h1 hf hs hb count ok
  refine ⟨u,?_,post⟩
  have fetch := fetch_saved b stack ds j hj hn hs
  dsimp only at fetch
  obtain ⟨loc, hl, value⟩ := Option.map_eq_some_iff.mp fetch
  have frame : u SbpfReg.r10.mounted = stackRegionStart + 4096 := post.2.2.2.2.2.trans hf
  rw [← value]
  exact ex.append (Executes.load b _ u dst .r10 _ loc (by rw [frame]; exact hl))

end AgaveCursor

end Aurora.Target.ChainPackage
end
