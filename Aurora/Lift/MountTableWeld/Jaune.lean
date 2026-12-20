module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lift.MachineTable
public import Aurora.Mounts.JauneEvmMount.Runtime
public import Aurora.Mounts.JauneEvmMount.Push32
public import Aurora.Mounts.JauneEvmMount.Refinement.SoundnessAndLink

/-!
# Compact Jaune instructions in a Cancun frame

A compact PC counts instructions. The byte PC additionally counts PUSH payloads.
The compact meter charges warm storage and a historical 5 gas for MULFIELD.
We carry the exact Cancun surcharge separately so both schedules remain observable.
The complement of the compact state comes from a real frame, including its
transaction-start snapshots, static flag, warm slots and immutable code.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

public section

namespace Aurora.Lift.MountTableWeld.Jaune

open Aurora.Mounts.JauneEvmMount
open Aurora.Exec.KeccakDuplexMerkle

/-- View compact word memory as a byte-addressed Cancun memory. -/
@[expose] def bytes (mem : Nat → EvmWord) (i : Nat) : UInt8 :=
  wordByteBE (mem (i / 32)) (i % 32)

theorem read_bytes (mem : Nat → EvmWord) (i : Nat) :
    readWordBE (bytes mem) (32 * i) = mem i := by
  unfold readWordBE
  have h : readBytesBE (bytes mem) (32 * i) 32 = (mem i).toNat := by
    apply readBytesBE_nat_eq _ _ _ _ (mem i).isLt
    intro j hj
    rw [bytes, show (32 * i + j) / 32 = i by omega, show (32 * i + j) % 32 = j by omega,
      wordByteBE_toNat, Nat.mul_comm (31 - j)]
  rw [h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem ceil_words (n : Nat) : ceilDiv n 32 = (n + 31) / 32 := by
  unfold ceilDiv
  simp only [beq_iff_eq]
  split <;> omega

theorem activeSize_eq (words off len : Nat) :
    memorySizeAfterAccess (32 * words) off len = 32 * jauneExpandedWords words off len := by
  rw [memorySizeAfterAccess, jauneExpandedWords, ceilDiv_32_mul, ceil_words]
  split <;> rfl

theorem hashGas_eq (words off len : Nat) :
    gasKeccak256 + gasKeccak256Word * ceilDiv len 32 +
        memoryExpansionCost (32 * words) off len = jauneHashGas words off len := by
  simp only [memoryExpansionCost, activeSize_eq, calcMemoryGasCost, ceilDiv_32_mul,
    ceil_words len, jauneHashGas, gasKeccak256, gasKeccak256Word, gasMemory]

private theorem slice_range (r : Nat → UInt8) (off len : Nat) :
    sliceBytes r off len = (List.range len).map (fun j => r (off + j)) := by
  induction len generalizing off with
  | zero => rfl
  | succ n ih =>
    rw [sliceBytes, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero, ih]
    congr 1
    apply congrArg (fun f => (List.range n).map f)
    funext i
    exact congrArg r (show off + 1 + i = off + i.succ by omega)

theorem slice_eq (mem : Nat → EvmWord) (off len : Nat) :
    (⟨(sliceBytes (bytes mem) off len).toArray⟩ : ByteArray) = jauneSlice mem off len := by
  rw [slice_range, jauneSlice]
  have h (j : Nat) : bytes mem (off + j) =
      UInt8.ofNat ((mem ((off + j) / 32)).toNat >>> (8 * (31 - (off + j) % 32))) := by
    rw [bytes, wordByteBE, Nat.shiftRight_eq_div_pow, Nat.mul_comm 8]
    exact UInt8.ofNat_mod_size
  simp only [h]

/-- The compact fold and the mounted big-endian reader consume the same digits. -/
private theorem fold_read (xs : List UInt8) (r : Nat → UInt8) (off init : Nat)
    (h : ∀ i (hi : i < xs.length), r (off + i) = xs[i]) :
    xs.foldl (fun acc b => acc * 256 + b.toNat) init =
      init * 2 ^ (8 * xs.length) + readBytesBE r off xs.length := by
  induction xs generalizing off init with
  | nil => simp only [List.foldl_nil, List.length_nil, Nat.mul_zero, Nat.pow_zero,
      Nat.mul_one, readBytesBE, Nat.add_zero]
  | cons x xs ih =>
    have hx : r off = x := h 0 (by simp)
    have ht (i : Nat) (hi : i < xs.length) : r (off + 1 + i) = xs[i] := by
      rw [show off + 1 + i = off + (i + 1) by omega, h _ (Nat.succ_lt_succ hi)]
      rfl
    rw [List.foldl_cons, ih _ _ ht, List.length_cons, readBytesBE, hx, Nat.add_mul,
      Nat.add_assoc, Nat.mul_succ 8, Nat.pow_add, Nat.mul_comm (2 ^ (8 * xs.length)),
      Nat.mul_assoc init]

private theorem digest_fold (bs : ByteArray) (size : bs.size = 32) :
    readBytesBE (byteGetD bs) 0 32 = bs.data.foldl (fun acc b => acc * 256 + b.toNat) 0 := by
  have count : bs.data.toList.length = 32 := size
  have digits (i : Nat) (hi : i < bs.data.toList.length) :
      byteGetD bs (0 + i) = bs.data.toList[i] := by
    rw [Nat.zero_add, byteGetD, dite_eq_left (show i < bs.size from hi)]
    rfl
  rw [← Array.foldl_toList, fold_read _ _ _ _ digits, count, Nat.zero_mul, Nat.zero_add]

private theorem digest_size (h : Aurora.Prelude.Hash256) : (hash256ToBytes h).size = 32 := by
  let pushU64 (arr : ByteArray) (w : UInt64) : ByteArray :=
    arr
      |>.push (w.toUInt8)
      |>.push ((w >>> 8).toUInt8)
      |>.push ((w >>> 16).toUInt8)
      |>.push ((w >>> 24).toUInt8)
      |>.push ((w >>> 32).toUInt8)
      |>.push ((w >>> 40).toUInt8)
      |>.push ((w >>> 48).toUInt8)
      |>.push ((w >>> 56).toUInt8)
  have size (arr : ByteArray) (w : UInt64) : (pushU64 arr w).size = arr.size + 8 := by
    simp only [pushU64, ByteArray.size_push]
  change (pushU64 (pushU64 (pushU64 (pushU64 (ByteArray.emptyWithCapacity 32)
    h.w0) h.w1) h.w2) h.w3).size = 32
  simp only [size]
  rfl

/-- No alignment or rate-block hypothesis. Both representations hash all bytes. -/
theorem keccak_eq (mem : Nat → EvmWord) (off len : Nat) :
    keccakSlice (sliceBytes (bytes mem) off len) = jauneDigest mem off len :=
  (congrArg evmKeccakBytes (slice_eq mem off len)).trans
    (congrArg (BitVec.ofNat 256)
      (digest_fold _ (digest_size (keccak256Bytes (jauneSlice mem off len)))))

/-- Repacking the touched words preserves every byte of the mounted copy,
including untouched prefixes, suffixes and the zero-padded end of the image. -/
theorem copy_bytes (image : Array UInt8) (mem : Nat → EvmWord) (dst src len : Nat) :
    bytes (jauneCopyCode image mem dst src len) =
      copyBytes (bytes mem) dst (fun i => image.toList.getD i 0) src len := by
  have source (i : Nat) : image.toList.getD i 0 = image.getD i 0 := by
    rw [List.getD_eq_getElem?_getD, Array.getElem?_toList, Array.getD_eq_getD_getElem?]
  simp only [source]
  funext i
  unfold bytes jauneCopyCode
  split
  · rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rw [copyBytes, ite_eq_right (by omega)]
  · rw [wordByteBE_readWordBE _ _ _ (Nat.mod_lt _ (by decide)), Nat.div_add_mod]

theorem copy_eq (image : Array UInt8) (mem : Nat → EvmWord) (words dst src len : Nat) :
    (EvmMem.mk (bytes mem) (32 * words)).copyFrom dst (fun i => image.toList.getD i 0) src len =
      ⟨bytes (jauneCopyCode image mem dst src len), 32 * jauneExpandedWords words dst len⟩ := by
  rw [copy_bytes, ← activeSize_eq, EvmMem.copyFrom]
  split
  · rename_i h
    rw [beq_iff_eq] at h
    subst len
    simp only [memorySizeAfterAccess, beq_self_eq_true, ↓reduceIte]
    congr 1
    funext i
    rw [copyBytes, ite_eq_right (by omega)]
  · rfl

@[expose] def opcode : JauneOp → CancunOp
  | .push x => .push 32 x
  | .addMod256 => .add
  | .mulMod => .mulmod
  | .mulFieldGf192 => .mulfield
  | .keccak256Aligned => .keccak256
  | .codecopy _ => .codecopy
  | .sload => .sload
  | .sstore => .sstore
  | .tload => .tload
  | .tstore => .tstore
  | .stop => .stop

@[expose] def emit : JauneOp → List UInt8
  | .push x => emitPush32 x
  | .addMod256 => [0x01]
  | .mulMod => [0x09]
  | .mulFieldGf192 => [0x1f]
  | .keccak256Aligned => [0x20]
  | .codecopy _ => [0x39]
  | .sload => [0x54]
  | .sstore => [0x55]
  | .tload => [0x5c]
  | .tstore => [0x5d]
  | .stop => [0]

theorem decode_emit (pre post : List UInt8) (op : JauneOp) :
    decodeCancunAt (pre ++ emit op ++ post) pre.length = opcode op := by
  cases op with
  | push w => exact decodeCancunAt_push32 pre post w
  | _ =>
    rw [List.append_assoc, ← Nat.add_zero pre.length, decodeCancunAt_append]
    rfl

/-- Number of immediate bytes elided by the compact PC. -/
@[expose] def payload : JauneOp → Nat
  | .push _ => 32
  | _ => 0

theorem emit_length (op : JauneOp) : (emit op).length = 1 + payload op := by
  cases op with
  | push w => exact emitPush32_length w
  | _ => rfl

/-- Only the compact state components are overwritten. In particular the
original storage and frame-entry snapshots are preserved under a write. -/
@[expose] def world (w : CancunWorld) (m : JauneMem) : CancunWorld :=
  { w with
    stack := m.stack, mem := ⟨bytes m.mem, 32 * m.activeWords⟩,
    storage := m.storage, tstorage := m.tstorage }

@[expose] def embed (w : CancunWorld) (skip credit : Nat) (v : jauneEvmSig.Val) : CancunState :=
  ⟨world w v.mem.1, v.meter + credit, v.pc.1 + skip⟩

/-- Effects on the frame complement, absent from JauneMem. -/
@[expose] def advance (w : CancunWorld) (op : JauneOp) (stack : List EvmWord) : CancunWorld :=
  match op with
  | .sload | .sstore =>
    match stack with
    | k :: _ => { w with warmSlots := warmSlotAdd w.warmSlots k }
    | [] => w
  | .stop => { w with returnData := [], reverted := false }
  | _ => w

/-- Additional gas needed for this instruction, separate from a reserve for
later instructions. Underflowing operations never reach the debit. -/
@[expose] def surcharge (w : CancunWorld) (s : JauneState) (op : JauneOp) : Nat :=
  match op with
  | .mulFieldGf192 => gasEip8288Mulfield - 5
  | .sload =>
    match s.stack with
    | k :: _ => sloadGas (w.warmSlots k) - 100
    | _ => 0
  | .sstore =>
    match s.stack with
    | k :: v :: _ => sstoreGas (w.warmSlots k) (w.origStorage k) (s.storage k) v - 100
    | _ => 0
  | _ => 0

/-- Compact CODECOPY carries the original image. The two instructions
that can write storage additionally need the Cancun write permissions. -/
@[expose] def allowed (w : CancunWorld) (gas : Nat) : JauneOp → Prop
  | .codecopy image => w.code = image.toList
  | .sstore => w.isStatic = false ∧ gasCallStipend < gas
  | .tstore => w.isStatic = false
  | _ => True

theorem allowed_store :
    allowed (startFrame [0x55] [] 2301 (fun _ => 0) (fun _ => 0)).world 2301 .sstore := by
  exact ⟨rfl, by decide⟩

private theorem storage_eq (st : EvmWord → EvmWord) (k v : EvmWord) :
    storageSet st k v = (fun q => if q = k then v else st q) := by
  funext q
  simp only [storageSet, beq_iff_eq]

private theorem zero_eq (m : EvmWord) : (m == 0#256) = (m.toNat == 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_zero]

private theorem load_cost (warm : Bool) : 100 + (sloadGas warm - 100) = sloadGas warm :=
  Nat.add_sub_of_le (by cases warm <;> decide)

private theorem store_cost (warm : Bool) (orig cur val : EvmWord) :
    100 + (sstoreGas warm orig cur val - 100) = sstoreGas warm orig cur val := by
  apply Nat.add_sub_of_le
  unfold sstoreGas
  cases warm <;> simp only [↓reduceIte, Bool.false_eq_true] <;> split
  all_goals first | split <;> decide | decide

private abbrev Agrees (s : JauneState) (w : CancunWorld) (pc gas : Nat) (op : JauneOp) : Prop :=
    cancunApplyOp (opcode op) (world w (jauneEnc s).mem.1) pc gas =
      (jauneApplyMemOp op (jauneEnc s).mem.1).map fun p =>
        (world (advance w op s.stack) p.1, p.2, jauneStepGas s op + surcharge w s op,
          if op = .stop then pc else pc + 1 + payload op)

private theorem apply_keccak (s : JauneState) (w : CancunWorld) (pc gas : Nat) :
    Agrees s w pc gas .keccak256Aligned := by
  rcases hs : s.stack with _ | ⟨a, _ | ⟨b, rest⟩⟩
  all_goals
    simp only [Agrees, hs, opcode, world, jauneEnc, cancunApplyOp, jauneApplyMemOp,
      Option.map_some, Option.map_none, advance, jauneStepGas, surcharge, payload,
      reduceCtorEq, ↓reduceIte, EvmMem.readSlice, activeSize_eq, hashGas_eq, keccak_eq] <;> rfl

private theorem apply_copy (s : JauneState) (w : CancunWorld) (pc gas : Nat) (image : Array UInt8)
    (ok : w.code = image.toList) : Agrees s w pc gas (.codecopy image) := by
  rcases hs : s.stack with _ | ⟨a, _ | ⟨b, _ | ⟨n, rest⟩⟩⟩
  all_goals
    simp only [Agrees, hs, ok, opcode, world, jauneEnc, cancunApplyOp, jauneApplyMemOp,
      Option.map_some, Option.map_none, advance, jauneStepGas, surcharge, payload,
      reduceCtorEq, ↓reduceIte, copy_eq] <;> rfl

private theorem apply_sstore (s : JauneState) (w : CancunWorld) (pc gas : Nat)
    (ok : allowed w gas .sstore) : Agrees s w pc gas .sstore := by
  obtain ⟨static, sentry⟩ := ok
  have noStipend := Nat.not_le.mpr sentry
  rcases hs : s.stack with _ | ⟨a, _ | ⟨b, rest⟩⟩
  all_goals
    simp only [Agrees, hs, static, noStipend, opcode, world, jauneEnc, cancunApplyOp,
      jauneApplyMemOp, Option.map_some, Option.map_none, advance, jauneStepGas, jauneOpGas,
      surcharge, payload, reduceCtorEq, ↓reduceIte, decide_false, Bool.false_eq_true,
      storage_eq, store_cost] <;> rfl

/-- All decoded outcomes before metering, including stack errors. The memory
access list and the charged gas agree with the compact result and surcharge. -/
theorem apply_eq (s : JauneState) (w : CancunWorld) (pc gas : Nat) (op : JauneOp)
    (ok : allowed w gas op) :
    cancunApplyOp (opcode op) (world w (jauneEnc s).mem.1) pc gas =
      (jauneApplyMemOp op (jauneEnc s).mem.1).map fun p =>
        (world (advance w op s.stack) p.1, p.2, jauneStepGas s op + surcharge w s op,
          if op = .stop then pc else pc + 1 + payload op) := by
  cases op
  case push =>
    by_cases h : s.stack.length < maxStackDepth
    · simp only [opcode, cancunApplyOp, world, jauneEnc, h, decide_true, ↓reduceIte,
        jauneApplyMemOp, show ¬ jauneMaxStack ≤ s.stack.length from Nat.not_le.mpr h,
        decide_false, Bool.false_eq_true, reduceCtorEq]
      rfl
    · simp only [opcode, cancunApplyOp, world, jauneEnc, h, decide_false, Bool.false_eq_true,
        ↓reduceIte, jauneApplyMemOp, show jauneMaxStack ≤ s.stack.length from Nat.le_of_not_gt h,
        decide_true]
      rfl
  case stop =>
    simp only [↓reduceIte]
    rfl
  case keccak256Aligned => exact apply_keccak s w pc gas
  case codecopy image => exact apply_copy s w pc gas image ok
  case sstore => exact apply_sstore s w pc gas ok
  case' sload => cases hs : s.stack
  case' tload => cases hs : s.stack
  case' tstore =>
    change w.isStatic = false at ok
    rcases hs : s.stack with _ | ⟨a, _ | ⟨b, rest⟩⟩
  case' addMod256 | mulFieldGf192 =>
    rcases hs : s.stack with _ | ⟨a, _ | ⟨b, rest⟩⟩
  case' mulMod =>
    rcases hs : s.stack with _ | ⟨a, _ | ⟨b, _ | ⟨n, rest⟩⟩⟩
  all_goals
    simp only [*, opcode, world, jauneEnc, cancunApplyOp, jauneApplyMemOp,
      Option.map_some, Option.map_none, advance, jauneStepGas, jauneOpGas, surcharge,
      payload, reduceCtorEq, ↓reduceIte, Bool.false_eq_true, storage_eq, load_cost,
      evmMulmod, zero_eq] <;> rfl

private theorem mounted_next (s : CancunState) (op : JauneOp)
    (h : decodeCancunAt s.world.code s.pc = opcode op) (go : op ≠ .stop) :
    jauneCancunStep s =
      match cancunApplyOp (opcode op) s.world s.pc s.gasRem with
      | none => .fault faultMemAccess
      | some (w, _, cost, pc) =>
        if decide (cost ≤ s.gasRem) then .next ⟨w, s.gasRem - cost, pc⟩
        else .fault faultOutOfMeter := by
  unfold jauneCancunStep
  rw [h]
  cases op <;> first | rfl | contradiction

/-- The compact preflight is redundant on a missing operand because the
two slice operations charge zero in that case. -/
private theorem compact_next (s : JauneState) (op : JauneOp)
    (h : s.code s.pc = some op) (go : op ≠ .stop) :
    jauneEvmRefStep s =
      match jauneApplyMemOp op (jauneEnc s).mem.1 with
      | none => .fault faultMemAccess
      | some (m, _) =>
        if decide (jauneStepGas s op ≤ s.gasRem) then
          .next { s with
            stack := m.stack, mem := m.mem, storage := m.storage, tstorage := m.tstorage
            activeWords := m.activeWords, pc := s.pc + 1, gasRem := s.gasRem - jauneStepGas s op }
        else .fault faultOutOfMeter := by
  unfold jauneEvmRefStep
  rw [h]
  cases op
  case stop => contradiction
  case' keccak256Aligned =>
    rcases hs : s.stack with _ | ⟨a, _ | ⟨b, rest⟩⟩
    case' cons.cons => cases hg : decide (jauneHashGas s.activeWords a.toNat b.toNat ≤ s.gasRem)
  case' codecopy =>
    rcases hs : s.stack with _ | ⟨a, _ | ⟨b, _ | ⟨n, rest⟩⟩⟩
    case' cons.cons.cons => cases hg : decide (jauneCopyGas s.activeWords a.toNat n.toNat ≤ s.gasRem)
  all_goals
    simp_all only [jauneEnc, jauneStepGas, jauneApplyMemOp, Nat.zero_le,
      decide_true, ↓reduceIte, Bool.false_eq_true] <;> rfl

/-- A zero reserve also transfers out-of-gas faults. A positive reserve
prepays future surcharges when this compact step is affordable. -/
theorem table_step (s : JauneState) (w : CancunWorld) (op : JauneOp) (skip reserve : Nat)
    (fetch : s.code s.pc = some op)
    (decode : decodeCancunAt w.code (s.pc + skip) = opcode op)
    (ok : allowed w (s.gasRem + (reserve + surcharge w s op)) op)
    (funds : reserve = 0 ∨ jauneStepGas s op ≤ s.gasRem) :
    jauneCancunStep (embed w skip (reserve + surcharge w s op) (jauneEnc s)) =
      (evalStepRegion (jauneEvmSem op) (jauneEnc s)).1.mapState
        (embed (advance w op s.stack) (skip + payload op) reserve) := by
  rw [← jauneEvm_sound_step s op fetch]
  by_cases stop : op = .stop
  · subst op
    simp only [jauneCancunStep, embed, world, jauneEnc, decode, opcode, cancunApplyOp,
      jauneEvmRefStep, fetch, advance, payload, surcharge, Nat.zero_le, decide_true,
      ↓reduceIte, IsaStepOutcome.mapState, Nat.sub_zero, Nat.add_zero]
  · rw [mounted_next _ op decode stop, compact_next s op fetch stop]
    simp only [embed]
    erw [apply_eq s w _ _ op ok]
    cases h : jauneApplyMemOp op (jauneEnc s).mem.1 with
    | none => rfl
    | some p =>
      rcases p with ⟨m, spans⟩
      have debit : (jauneStepGas s op + surcharge w s op ≤
          s.gasRem + (reserve + surcharge w s op)) ↔ jauneStepGas s op ≤ s.gasRem := by omega
      have paid : s.gasRem + (reserve + surcharge w s op) - (jauneStepGas s op + surcharge w s op) =
          s.gasRem - jauneStepGas s op + reserve := by omega
      have next : s.pc + skip + 1 + payload op = s.pc + 1 + (skip + payload op) := by omega
      simp only [Option.map_some, stop, ↓reduceIte, jauneEnc, debit, paid, next]
      split <;> rfl

/-- Splice a verified compact step into an arbitrary mounted continuation.
At a CODECOPY the captured image must be the whole frame's code. -/
theorem run_next (s : JauneState) (w : CancunWorld) (op : JauneOp) (skip reserve n : Nat)
    (fetch : s.code s.pc = some op)
    (decode : decodeCancunAt w.code (s.pc + skip) = opcode op)
    (ok : allowed w (s.gasRem + (reserve + surcharge w s op)) op)
    (v : jauneEvmSig.Val)
    (next : (evalStepRegion (jauneEvmSem op) (jauneEnc s)).1 = .next v) :
    runCancunFuel (n + 1) (embed w skip (reserve + surcharge w s op) (jauneEnc s)) =
      runCancunFuel n (embed (advance w op s.stack) (skip + payload op) reserve v) := by
  have funds : jauneStepGas s op ≤ s.gasRem := by
    rw [← jauneEvm_sound_step s op fetch] at next
    cases step : jauneEvmRefStep s with
    | next t =>
      exact Nat.le_trans (Nat.le_add_left _ _)
        (Nat.le_of_eq (jauneEvm_gas_accounting s t op fetch step))
    | _ => rw [step] at next; cases next
  rw [runCancunFuel, table_step s w op skip reserve fetch decode ok (.inr funds), next]
  rfl

/-- Transfer the full outcome, including traps, between the two reflected
tables via their independently verified reference interpreters. -/
theorem tables_agree (s : JauneState) (w : CancunWorld) (op : JauneOp) (skip reserve : Nat)
    (fetch : s.code s.pc = some op)
    (decode : decodeCancunAt w.code (s.pc + skip) = opcode op)
    (ok : allowed w (s.gasRem + (reserve + surcharge w s op)) op)
    (funds : reserve = 0 ∨ jauneStepGas s op ≤ s.gasRem) :
    let initial := embed w skip (reserve + surcharge w s op) (jauneEvmTable.enc s)
    (evalStepRegion (jauneCancunTable.sem (opcode op)) (jauneCancunTable.enc initial)).1 =
      ((evalStepRegion (jauneEvmTable.sem op) (jauneEvmTable.enc s)).1.mapState
        (embed (advance w op s.stack) (skip + payload op) reserve)).mapState jauneCancunTable.enc := by
  intro initial
  exact (jauneCancun_table_sound_step initial (opcode op) decode).symm.trans
    (congrArg (IsaStepOutcome.mapState jauneCancunEnc)
      (table_step s w op skip reserve fetch decode ok funds))

end Aurora.Lift.MountTableWeld.Jaune

end
