module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Std.Data.TreeMap.Lemmas
public import Aurora.Lift.MachineTable.Step

/-! Memory and call effects of a mosaic region. The observer uses the executable
machine table's ordered probes. The checker needs only the initial and final
word views plus the port values. It implements a write buffer and proves that
erasing all flushes yields ordinary sequential memory replay. -/

set_option autoImplicit false
@[expose] public section

namespace Aurora.Lift.SkewMosaicCfg

open Aurora.Prelude (MemAccess StepObs)

/-- Indexed by word number. Byte zero is the low lane of a word. -/
abbrev WordMemory := Nat → UInt64

/-- The base is a live register value. A negative displacement is represented
modulo 2^64, exactly as in the effective-address addition. -/
structure SymPocketStoreForward where
  base : UInt64
  constOff : UInt64
  deriving DecidableEq, Repr

structure AlignedAndSubwordMemPorts where
  addr : UInt64
  logBytes : Nat
  isWrite : Bool
  oldWord : UInt64
  value : UInt64
  newWord : UInt64
  pocket : Option SymPocketStoreForward := none
  deriving DecidableEq, Repr

namespace AlignedAndSubwordMemPorts

def index (p : AlignedAndSubwordMemPorts) : Nat := p.addr.toNat >>> 3

def off (p : AlignedAndSubwordMemPorts) : Nat := p.addr.toNat % 8

def mask (logBytes : Nat) : UInt64 := UInt64.ofNat (2 ^ (8 * 2 ^ logBytes) - 1)

def selectLane (logBytes off : Nat) (word : UInt64) : UInt64 :=
  (word >>> UInt64.ofNat (8 * off)) &&& mask logBytes

def spliceLane (logBytes off : Nat) (oldWord value : UInt64) : UInt64 :=
  let shift := UInt64.ofNat (8 * off)
  let m := mask logBytes
  (oldWord &&& ~~~(m <<< shift)) ||| ((value &&& m) <<< shift)

/-- Full words must be aligned. A subword can start on any fitting byte lane. -/
def check (p : AlignedAndSubwordMemPorts) : Bool :=
  decide (p.logBytes ≤ 3) && decide (p.off + 2 ^ p.logBytes ≤ 8) &&
    (match p.pocket with
     | none => true
     | some k => k.base + k.constOff == p.addr) &&
    p.value == selectLane p.logBytes p.off (if p.isWrite then p.newWord else p.oldWord) &&
    p.newWord == (if p.isWrite then spliceLane p.logBytes p.off p.oldWord p.value else p.oldWord)

/-- The eager memory update used to specify successful replay. -/
def applyTo (p : AlignedAndSubwordMemPorts) (m : WordMemory) : WordMemory :=
  if p.isWrite then fun i => if i = p.index then p.newWord else m i else m

theorem check_width (p : AlignedAndSubwordMemPorts) (h : p.check = true) :
    (p.logBytes = 3 ∧ p.off = 0) ∨ (p.logBytes < 3 ∧ p.off + 2 ^ p.logBytes ≤ 8) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  have hw := h.1.1.1
  by_cases e : p.logBytes = 3
  · rw [e] at hw
    exact .inl ⟨e, by omega⟩
  · exact .inr ⟨by omega, hw.2⟩

/-- A lane which leaves its word is rejected for every claimed value: a
misaligned full word, a halfword at byte seven, or any wider access. -/
theorem check_rejects_crossing (p : AlignedAndSubwordMemPorts)
    (h : 8 < p.off + 2 ^ p.logBytes) : p.check = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  rcases check_width p ok with ⟨e, z⟩ | ⟨_, fit⟩
  · rw [e, z] at h
    exact absurd h (by decide)
  · exact absurd h (Nat.not_lt_of_le fit)

end AlignedAndSubwordMemPorts

/-- One call's ordered ABI input and return values. -/
structure CallRecord where
  tag : Nat
  args : List UInt64
  results : List UInt64
  deriving DecidableEq, Repr

abbrev CallPorts := List CallRecord

/-- Counts are in words and all addresses are in bytes. Comparison reports
the order of the first differing unsigned byte, in address order. -/
inductive BulkSpanPorts where
  | copy (src dst : UInt64) (count : Nat)
  | fill (dst : UInt64) (byte : UInt8) (count : Nat)
  | compare (lhs rhs : UInt64) (count : Nat) (result : Ordering)
  deriving DecidableEq, Repr

structure EffectPorts where
  memory : List AlignedAndSubwordMemPorts := []
  calls : CallPorts := []
  bulk : Option BulkSpanPorts := none
  deriving DecidableEq, Repr, Inhabited

namespace BulkSpanPorts

/-- Require the exact number and order of aligned, nonwrapping words. -/
def run (start : UInt64) (n : Nat) (write : Bool) (xs : List AlignedAndSubwordMemPorts) : Bool :=
  start.toNat % 8 == 0 && decide (start.toNat + 8*n ≤ 2^64) && xs.length == n &&
    xs.zipIdx.all fun (p,i) =>
      p.addr.toNat == start.toNat + 8*i && p.logBytes == 3 && p.isWrite == write

def bytes (xs : List AlignedAndSubwordMemPorts) : List UInt8 :=
  xs.flatMap fun p => (List.range 8).map fun i => (p.value >>> UInt64.ofNat (8*i)).toUInt8

def check (xs : List AlignedAndSubwordMemPorts) : BulkSpanPorts → Bool
  | .copy src dst n =>
    let reads := xs.take n
    let writes := xs.drop n
    decide (src.toNat + 8*n ≤ dst.toNat ∨ dst.toNat + 8*n ≤ src.toNat) &&
      run src n false reads && run dst n true writes &&
      reads.map (·.value) == writes.map (·.value)
  | .fill dst byte n =>
    run dst n true xs && xs.all (fun p => p.value == byte.toUInt64 * 0x0101010101010101)
  | .compare lhs rhs n expected =>
    let left := xs.take n
    let right := xs.drop n
    run lhs n false left && run rhs n false right &&
      Ord.compare (bytes left) (bytes right) == expected

/-- Position `i` in a successful run is exactly the full word at byte
address `start + 8*i`. The endpoint bound is on natural addresses, so even
the final addition cannot silently wrap. -/
def WordRun (start : UInt64) (n : Nat) (write : Bool)
    (xs : List AlignedAndSubwordMemPorts) : Prop :=
  start.toNat % 8 = 0 ∧ start.toNat + 8*n ≤ 2^64 ∧ xs.length = n ∧
  ∀ (i : Nat) (p : AlignedAndSubwordMemPorts), xs[i]? = some p →
    p.addr.toNat = start.toNat + 8*i ∧ p.logBytes = 3 ∧ p.isWrite = write

theorem run_iff (start : UInt64) (n : Nat) (write : Bool)
    (xs : List AlignedAndSubwordMemPorts) :
    run start n write xs = true ↔ WordRun start n write xs := by
  simp only [run, WordRun, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]
  constructor
  · rintro ⟨align, bound, size, rows⟩
    refine ⟨align, bound, size, ?_⟩
    intro i p hp
    have row := List.all_eq_true.mp rows (p,i) (List.mk_mem_zipIdx_iff_getElem?.mpr hp)
    simpa only [Bool.and_eq_true, beq_iff_eq, and_assoc] using row
  · rintro ⟨align, bound, size, rows⟩
    refine ⟨align, bound, size, List.all_eq_true.mpr ?_⟩
    rintro ⟨p,i⟩ hp
    simpa only [Bool.and_eq_true, beq_iff_eq, and_assoc] using
      rows i p (List.mk_mem_zipIdx_iff_getElem?.mp hp)

/-- A byte at offset `i` is digit `i` of the base-256 expansion,
least significant digit first. -/
def littleEndian (xs : List AlignedAndSubwordMemPorts) : List UInt8 :=
  xs.flatMap fun p => (List.range 8).map fun i => UInt8.ofNat (p.value.toNat / 2^(8*i))

theorem bytes_eq (xs : List AlignedAndSubwordMemPorts) : bytes xs = littleEndian xs := by
  unfold bytes littleEndian
  apply congrArg (fun f : AlignedAndSubwordMemPorts → List UInt8 => xs.flatMap f)
  funext p
  apply List.map_congr_left
  intro i hi
  have bound := List.mem_range.mp hi
  apply UInt8.toNat.inj
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega : 8*i < 2^64), Nat.mod_eq_of_lt (by omega : 8*i < 64),
    Nat.shiftRight_eq_div_pow, UInt8.toNat_ofNat']

private theorem fill_eq (w : UInt64) (b : UInt8) :
    w = b.toUInt64 * 0x0101010101010101 ↔ w.toNat = b.toNat * 0x0101010101010101 := by
  have bound : b.toNat < 256 := b.toNat_lt_size
  rw [← UInt64.toNat_inj, UInt64.toNat_mul, UInt8.toNat_toUInt64]
  change w.toNat = (b.toNat * 0x0101010101010101) % 2^64 ↔ _
  rw [Nat.mod_eq_of_lt (by omega : b.toNat * 0x0101010101010101 < 2^64)]

/-- Copies match the ordered source values and occupy disjoint intervals.
Fills put the requested byte into each lane, with no overflow. Comparisons
order the two streams of unsigned bytes in increasing address order. -/
def Valid (xs : List AlignedAndSubwordMemPorts) (claim : BulkSpanPorts) : Prop :=
  match claim with
  | .copy src dst n =>
    (src.toNat + 8*n ≤ dst.toNat ∨ dst.toNat + 8*n ≤ src.toNat) ∧
    WordRun src n false (xs.take n) ∧ WordRun dst n true (xs.drop n) ∧
    (xs.take n).map (·.value) = (xs.drop n).map (·.value)
  | .fill dst byte n =>
    WordRun dst n true xs ∧ ∀ p ∈ xs, p.value.toNat = byte.toNat * 0x0101010101010101
  | .compare lhs rhs n expected =>
    WordRun lhs n false (xs.take n) ∧ WordRun rhs n false (xs.drop n) ∧
    Ord.compare (littleEndian (xs.take n)) (littleEndian (xs.drop n)) = expected

theorem check_iff (xs : List AlignedAndSubwordMemPorts) (claim : BulkSpanPorts) :
    check xs claim = true ↔ Valid xs claim := by
  cases claim <;> simp only [check, Valid, Bool.and_eq_true, decide_eq_true_eq, run_iff,
    List.all_eq_true, beq_iff_eq, bytes_eq, fill_eq, and_assoc]

end BulkSpanPorts

def EffectPorts.checkBulk (p : EffectPorts) : Bool :=
  match p.bulk with
  | none => true
  | some claim => BulkSpanPorts.check p.memory claim

theorem EffectPorts.checkBulk_iff (p : EffectPorts) :
    p.checkBulk = true ↔ ∀ claim, p.bulk = some claim → BulkSpanPorts.Valid p.memory claim := by
  unfold EffectPorts.checkBulk
  cases p.bulk <;> simp [BulkSpanPorts.check_iff]

/-- Split a probe greedily into 8, 4, 2 or 1 byte lanes. Where a split
requires several splices of one word, pass the intermediate word directly
to the next lane. Every iteration consumes at least one byte. -/
def splitProbe (before after : WordMemory) (write : Bool) (base : Option UInt64) :
    Nat → UInt64 → Nat → UInt64 → List AlignedAndSubwordMemPorts → List AlignedAndSubwordMemPorts
  | 0, _, _, _, acc => acc.reverse
  | _ + 1, _, 0, _, acc => acc.reverse
  | fuel + 1, addr, rem + 1, oldWord, acc =>
    let off := addr.toNat % 8
    let width := min (rem + 1) (8 - off)
    let logBytes := if 8 ≤ width then 3 else if 4 ≤ width then 2 else if 2 ≤ width then 1 else 0
    let n := 2 ^ logBytes
    let i := addr.toNat >>> 3
    let value := AlignedAndSubwordMemPorts.selectLane logBytes off
      (if write then after i else oldWord)
    let newWord := if write then AlignedAndSubwordMemPorts.spliceLane logBytes off oldWord value
                   else oldWord
    let key := base.map fun b => SymPocketStoreForward.mk b (addr - b)
    let row : AlignedAndSubwordMemPorts := ⟨addr, logBytes, write, oldWord, value, newWord, key⟩
    let next := addr + UInt64.ofNat n
    let j := next.toNat >>> 3
    splitProbe before after write base fuel next (rem + 1 - n)
      (if j == i then newWord else before j) (row :: acc)

def observeProbe (before after : WordMemory) (base : Option UInt64) (p : MemAccess) :
    List AlignedAndSubwordMemPorts :=
  splitProbe before after p.isWrite base p.byteCount (UInt64.ofBitVec p.addr)
    p.byteCount (before (p.addr.toNat >>> 3)) []

/-- Several disjoint stores in one commit can still share a backing word.
Carry intermediate lane updates between probes, and avoid a map on the
common case of one explicit span. Overlapping writes within a step
expose the final lane values. A step has no intermediate snapshots. -/
def observeAccesses (before after : WordMemory) (base : Option UInt64) :
    List MemAccess → List AlignedAndSubwordMemPorts
  | [] => []
  | [p] => observeProbe before after base p
  | ps =>
    let step := fun (acc : Std.TreeMap Nat UInt64 × List AlignedAndSubwordMemPorts) (p : MemAccess) =>
      let current : WordMemory := fun i => match acc.1[i]? with
        | none => before i
        | some w => w
      let rows := observeProbe current after base p
      let updated :=
        if p.isWrite then rows.foldl (fun (m : Std.TreeMap Nat UInt64) r => m.insert r.index r.newWord) acc.1
        else acc.1
      (updated, prependRev rows acc.2)
    (ps.foldl step (∅, [])).2.reverse

/-- IsaStepObs.toCoreStepObs uses a single address space, physical for
RV64 data accesses and mapped virtual for sBPF. Reads precede all writes. -/
def observePorts (before after : WordMemory) (obs : StepObs) (calls : List CallRecord)
    (base : Option UInt64 := none) : EffectPorts :=
  { memory := observeAccesses before after base obs.memAccesses, calls }

/-! Unambiguous wire framing. Natural lengths are retained in full. -/
namespace EffectPorts

def frames {α : Type} (f : α → List Nat) (xs : List α) : List Nat :=
  xs.length :: xs.flatMap fun x => let v := f x; v.length :: v

theorem frames_inj {α : Type} (f : α → List Nat)
    (hf : ∀ a b, f a = f b → a = b)
    {as bs : List α} {xs ys : List Nat}
    (h : frames f as ++ xs = frames f bs ++ ys) :
    as = bs ∧ xs = ys := by
  simp only [frames, List.cons_append, List.cons.injEq] at h
  obtain ⟨hl, ht⟩ := h
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => exact ⟨rfl, ht⟩
    | cons => cases hl
  | cons a as ih =>
    cases bs with
    | nil => cases hl
    | cons b bs =>
      simp only [List.flatMap_cons, List.cons_append, List.cons.injEq, List.append_assoc] at ht
      obtain ⟨hv, hr⟩ := List.append_inj ht.2 ht.1
      obtain ⟨rfl, eq⟩ := ih (Nat.succ.inj hl) hr
      rw [hf a b hv]
      exact ⟨rfl, eq⟩

def keyFields : Option SymPocketStoreForward → List Nat
  | none => [0]
  | some k => [1, k.base.toNat, k.constOff.toNat]

private theorem keyFields_inj {a b : Option SymPocketStoreForward} :
    keyFields a = keyFields b ↔ a = b := by
  rcases a with _ | ⟨x,y⟩ <;> rcases b with _ | ⟨u,v⟩ <;>
    simp [keyFields, UInt64.toNat_inj]

def memFields (p : AlignedAndSubwordMemPorts) : List Nat :=
  p.addr.toNat :: p.logBytes :: p.isWrite.toNat :: p.oldWord.toNat :: p.value.toNat ::
    p.newWord.toNat :: keyFields p.pocket

private theorem memFields_inj (a b : AlignedAndSubwordMemPorts) (h : memFields a = memFields b) :
    a = b := by
  have bEq (x y : Bool) : x.toNat = y.toNat ↔ x = y := by cases x <;> cases y <;> decide
  cases a; cases b
  simpa only [memFields, List.cons.injEq, bEq, UInt64.toNat_inj, keyFields_inj,
    AlignedAndSubwordMemPorts.mk.injEq] using h

def callFields (c : CallRecord) : List Nat :=
  c.tag :: c.args.length :: (c.args.map UInt64.toNat ++ c.results.length :: c.results.map UInt64.toNat)

private theorem callFields_inj (a b : CallRecord) (h : callFields a = callFields b) : a = b := by
  have inj {xs ys : List UInt64} (e : xs.map UInt64.toNat = ys.map UInt64.toNat) : xs = ys := by
    simpa only [List.map_map, Function.comp_def, UInt64.ofNat_toNat, List.map_id_fun', id] using
      congrArg (List.map UInt64.ofNat) e
  cases a; cases b
  simp only [callFields, List.cons.injEq] at h
  obtain ⟨e, t⟩ := List.append_inj h.2.2 (by rw [List.length_map, List.length_map, h.2.1])
  rw [CallRecord.mk.injEq]
  exact ⟨h.1, inj e, inj (List.cons.inj t).2⟩

def bulkFields : Option BulkSpanPorts → List Nat
  | none => [0]
  | some (.copy s d n) => [1, s.toNat, d.toNat, n]
  | some (.fill d b n) => [2, d.toNat, b.toNat, n]
  | some (.compare l r n o) => [3, l.toNat, r.toNat, n, o.ctorIdx]

private theorem bulkFields_inj {a b : Option BulkSpanPorts} (h : bulkFields a = bulkFields b) :
    a = b := by
  have ord (x y : Ordering) : x.ctorIdx = y.ctorIdx ↔ x = y := by cases x <;> cases y <;> decide
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some y => cases y <;> cases h
  | some x =>
    cases b with
    | none => cases x <;> cases h
    | some y =>
      cases x <;> cases y <;>
        simp [bulkFields, UInt64.toNat_inj, UInt8.toNat_inj, ord] at h ⊢ <;> exact h

def encode (p : EffectPorts) : List Nat :=
  frames memFields p.memory ++ (frames callFields p.calls ++ bulkFields p.bulk)

theorem encode_injective {a b : EffectPorts} (h : a.encode = b.encode) : a = b := by
  cases a; cases b
  dsimp only [encode] at h
  obtain ⟨rfl, t⟩ := frames_inj memFields memFields_inj h
  obtain ⟨rfl, tail⟩ := frames_inj callFields callFields_inj t
  rw [bulkFields_inj tail]

end EffectPorts

/-! Buffered replay and its refinement to eager writes. -/

/-- Both maps are indexed by the resolved word address. A write through
an alias shadows the entire earlier word, including its forwarding key. -/
structure PocketBuffer where
  initial : WordMemory
  committed : Std.TreeMap Nat AlignedAndSubwordMemPorts := ∅
  pending : Std.TreeMap Nat AlignedAndSubwordMemPorts := ∅
  forwards : Nat := 0

namespace PocketBuffer

def read (s : PocketBuffer) (i : Nat) : UInt64 :=
  match s.pending[i]? with
  | some p => p.newWord
  | none =>
    match s.committed[i]? with
    | some p => p.newWord
    | none => s.initial i

/-- Pending values shadow prior committed values. The next region starts
with an empty forwarding buffer even on a back edge. -/
def flush (s : PocketBuffer) : PocketBuffer :=
  { s with committed := s.committed ∪ s.pending, pending := ∅ }

theorem read_flush (s : PocketBuffer) : s.flush.read = s.read := by
  funext i
  simp only [flush, read, Std.TreeMap.getElem?_emptyc, Std.TreeMap.getElem?_union]
  cases s.pending[i]? <;> rfl

/-- An exact symbolic hit may use the saved value directly. Other aliases
must see the latest word, including its unaffected byte lanes. -/
def forwardsTo (s : PocketBuffer) (p : AlignedAndSubwordMemPorts) : Bool :=
  match p.pocket, s.pending[p.index]? with
  | some key, some w => !p.isWrite && decide (w.pocket = some key) && w.logBytes == p.logBytes
  | _, _ => false

def advance (s : PocketBuffer) (p : AlignedAndSubwordMemPorts) : PocketBuffer :=
  if p.isWrite then { s with pending := s.pending.insert p.index p }
  else if s.forwardsTo p then { s with forwards := s.forwards + 1 }
  else s

theorem read_advance (s : PocketBuffer) (p : AlignedAndSubwordMemPorts) :
    (s.advance p).read = p.applyTo s.read := by
  unfold advance AlignedAndSubwordMemPorts.applyTo
  split
  · funext i
    simp only [read, Std.TreeMap.getElem?_insert, Std.LawfulEqOrd.compare_eq_iff_eq,
      eq_comm (a := i)]
    by_cases h : p.index = i
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h]
  · split <;> rfl

/-- A missing row denotes a flush, inserted by the checker at boundaries. -/
def run (s : PocketBuffer) :
    List (Option AlignedAndSubwordMemPorts) → Option PocketBuffer
  | [] => some s
  | none :: rest => run s.flush rest
  | some p :: rest =>
    if p.check && s.read p.index == p.oldWord then run (s.advance p) rest else none

/-- On a symbolic hit, the value of the read comes from the pending word.
No committed-memory lookup or earlier alias can change the selected lane. -/
theorem forwarded_lane (s t : PocketBuffer) (p : AlignedAndSubwordMemPorts)
    (rest : List (Option AlignedAndSubwordMemPorts))
    (h : s.run (some p :: rest) = some t) (hit : s.forwardsTo p = true) :
    ∃ w, s.pending[p.index]? = some w ∧ w.pocket = p.pocket ∧ w.logBytes = p.logBytes ∧
      p.value = AlignedAndSubwordMemPorts.selectLane p.logBytes p.off w.newWord := by
  rw [run] at h
  split at h
  · rename_i accepted
    obtain ⟨valid, current⟩ := Bool.and_eq_true_iff.mp accepted
    simp only [AlignedAndSubwordMemPorts.check, Bool.and_eq_true, beq_iff_eq] at valid
    have value := valid.1.2
    unfold forwardsTo at hit
    cases key : p.pocket with
    | none => rw [key] at hit; cases hit
    | some k =>
      cases pending : s.pending[p.index]? with
      | none => rw [key, pending] at hit; cases hit
      | some w =>
        simp only [key, pending, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
          beq_iff_eq] at hit
        refine ⟨w, rfl, hit.1.2, hit.2, ?_⟩
        have word : w.newWord = p.oldWord := by
          simpa only [read, pending, beq_iff_eq] using current
        simpa only [hit.1.1, Bool.false_eq_true, ↓reduceIte, word] using value
  · cases h

end PocketBuffer

/-- Each explicit row reads the current sequential memory. No flush,
tier, or pending-store map appears in this semantics. -/
inductive SequentialReplay : WordMemory → List AlignedAndSubwordMemPorts → WordMemory → Prop
  | nil (m : WordMemory) : SequentialReplay m [] m
  | cons {m out : WordMemory} {p : AlignedAndSubwordMemPorts}
      {ps : List AlignedAndSubwordMemPorts}
      (valid : p.check = true) (current : m p.index = p.oldWord)
      (tail : SequentialReplay (p.applyTo m) ps out) :
      SequentialReplay m (p :: ps) out

theorem PocketBuffer.run_sound (s : PocketBuffer) (xs : List (Option AlignedAndSubwordMemPorts))
    (t : PocketBuffer) (h : s.run xs = some t) :
    SequentialReplay s.read (xs.filterMap id) t.read := by
  induction xs generalizing s with
  | nil =>
    rw [PocketBuffer.run] at h
    cases h
    exact .nil _
  | cons x xs ih =>
    cases x with
    | none =>
      rw [PocketBuffer.run] at h
      have hr := ih _ h
      rw [PocketBuffer.read_flush] at hr
      exact hr
    | some p =>
      rw [PocketBuffer.run] at h
      split at h
      · rename_i ok
        have hr := ih _ h
        rw [PocketBuffer.read_advance] at hr
        exact .cons (Bool.and_eq_true_iff.mp ok).1 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).2) hr
      · cases h

/-- The buffered checker accepts every row list which has a sequential
replay, wherever the flushes fall. Its final view is the replayed memory. -/
theorem PocketBuffer.run_complete (s : PocketBuffer)
    (xs : List (Option AlignedAndSubwordMemPorts)) (m : WordMemory)
    (h : SequentialReplay s.read (xs.filterMap id) m) :
    ∃ t, s.run xs = some t ∧ t.read = m := by
  induction xs generalizing s with
  | nil =>
    change SequentialReplay s.read [] m at h
    cases h
    exact ⟨s, rfl, rfl⟩
  | cons x xs ih =>
    cases x with
    | none =>
      change SequentialReplay s.read (xs.filterMap id) m at h
      rw [PocketBuffer.run]
      refine ih s.flush ?_
      rw [PocketBuffer.read_flush]
      exact h
    | some p =>
      change SequentialReplay s.read (p :: xs.filterMap id) m at h
      cases h with
      | cons valid current tail =>
        have ok : (p.check && s.read p.index == p.oldWord) = true :=
          Bool.and_eq_true_iff.mpr ⟨valid, beq_iff_eq.mpr current⟩
        rw [PocketBuffer.run, if_pos ok]
        refine ih (s.advance p) ?_
        rw [PocketBuffer.read_advance]
        exact tail

/-- The rows fix the final memory. -/
theorem SequentialReplay.deterministic {m a b : WordMemory}
    {ps : List AlignedAndSubwordMemPorts}
    (h : SequentialReplay m ps a) (g : SequentialReplay m ps b) : a = b := by
  induction h with
  | nil => cases g; rfl
  | cons _ _ _ ih =>
    cases g with
    | cons _ _ tail => exact ih tail

/-- A replay changes only the words named by its write rows. -/
theorem SequentialReplay.frame {m out : WordMemory} {ps : List AlignedAndSubwordMemPorts}
    (h : SequentialReplay m ps out) (i : Nat)
    (untouched : ∀ p ∈ ps, p.isWrite = true → p.index ≠ i) : out i = m i := by
  induction h with
  | nil => rfl
  | @cons m out p ps _ _ _ ih =>
    rw [ih (fun q hq => untouched q (.tail _ hq))]
    unfold AlignedAndSubwordMemPorts.applyTo
    split
    · rename_i write
      exact if_neg (fun e => untouched p (.head _) write e.symm)
    · rfl

/-- Flush before entering a call and after the call's memory effects.
A region boundary always flushes, regardless of dispatch tier. -/
def EffectPorts.events (p : EffectPorts) : List (Option AlignedAndSubwordMemPorts) :=
  if p.calls.isEmpty then p.memory.map some else none :: (p.memory.map some ++ [none])

def replayEvents (regions : List (List EffectPorts)) : List (Option AlignedAndSubwordMemPorts) :=
  regions.flatMap fun r => r.flatMap EffectPorts.events ++ [none]

theorem replayEvents_erase (regions : List (List EffectPorts)) :
    (replayEvents regions).filterMap id =
      regions.flatMap (fun r => r.flatMap EffectPorts.memory) := by
  have step (p : EffectPorts) : p.events.filterMap id = p.memory := by
    unfold EffectPorts.events
    split <;> simp only [List.filterMap_append, List.filterMap_map, Function.comp_def,
      id, List.filterMap_some, List.filterMap_cons, List.filterMap_nil, List.append_nil]
  simp only [replayEvents, List.filterMap_flatMap, List.filterMap_append,
    List.filterMap_cons, id, List.filterMap_nil, List.append_nil, step]

def replayFrom (initial : WordMemory) (regions : List (List EffectPorts)) : Option PocketBuffer :=
  if regions.flatten.all EffectPorts.checkBulk then
    PocketBuffer.run { initial } (replayEvents regions)
  else none

def forwardCount (initial : WordMemory) (regions : List (List EffectPorts)) : Nat :=
  match replayFrom initial regions with
  | none => 0
  | some s => s.forwards

def verifyGlobalMemAndSpans (initial final : WordMemory) (regions : List (List EffectPorts)) : Bool :=
  match replayFrom initial regions with
  | none => false
  | some s =>
    (regions.flatMap fun r => r.flatMap EffectPorts.memory).all fun p =>
      s.read p.index == final p.index

/-- The complete ordered row list admits a sequential replay, every claimed
bulk operation agrees with its actual words, and every touched word agrees
with the machine's final memory view. -/
def GlobalMemAndSpans (initial final : WordMemory) (regions : List (List EffectPorts)) : Prop :=
  (∀ p ∈ regions.flatten, p.checkBulk = true) ∧
  ∃ m, SequentialReplay initial (regions.flatMap fun r => r.flatMap EffectPorts.memory) m ∧
    ∀ p ∈ regions.flatMap (fun r => r.flatMap EffectPorts.memory), m p.index = final p.index

/-- Project the indexed word and byte laws for every claim in the
trace, including claims after a flush or a return to a colder tier. -/
theorem GlobalMemAndSpans.bulk {initial final : WordMemory}
    {regions : List (List EffectPorts)} (h : GlobalMemAndSpans initial final regions)
    (p : EffectPorts) (hp : p ∈ regions.flatten) (claim : BulkSpanPorts)
    (hc : p.bulk = some claim) : BulkSpanPorts.Valid p.memory claim :=
  p.checkBulk_iff.mp (h.1 p hp) claim hc

theorem verifyGlobalMemAndSpans_sound (initial final : WordMemory) (regions : List (List EffectPorts))
    (h : verifyGlobalMemAndSpans initial final regions = true) :
    GlobalMemAndSpans initial final regions := by
  unfold verifyGlobalMemAndSpans at h
  cases hr : replayFrom initial regions with
  | none => rw [hr] at h; cases h
  | some t =>
    rw [hr] at h
    unfold replayFrom at hr
    split at hr
    · rename_i bulk
      have replay := PocketBuffer.run_sound _ _ _ hr
      rw [replayEvents_erase] at replay
      exact ⟨List.all_eq_true.mp bulk, t.read, replay,
        fun p hp => beq_iff_eq.mp (List.all_eq_true.mp h p hp)⟩
    · cases hr

private theorem PocketBuffer.read_initial (initial : WordMemory) :
    ({ initial } : PocketBuffer).read = initial := by
  funext i
  simp only [PocketBuffer.read, Std.TreeMap.getElem?_emptyc]

/-- Every trace with a sequential replay, valid bulk claims and matching
touched words passes the buffered checker. -/
theorem verifyGlobalMemAndSpans_complete (initial final : WordMemory)
    (regions : List (List EffectPorts)) (h : GlobalMemAndSpans initial final regions) :
    verifyGlobalMemAndSpans initial final regions = true := by
  obtain ⟨bulk, m, replay, fin⟩ := h
  have start : SequentialReplay ({ initial } : PocketBuffer).read
      ((replayEvents regions).filterMap id) m := by
    rw [replayEvents_erase, PocketBuffer.read_initial]
    exact replay
  obtain ⟨t, run, view⟩ := PocketBuffer.run_complete _ _ _ start
  have buffered : replayFrom initial regions = some t := by
    unfold replayFrom
    rw [if_pos (List.all_eq_true.mpr bulk)]
    exact run
  unfold verifyGlobalMemAndSpans
  rw [buffered]
  dsimp only
  apply List.all_eq_true.mpr
  intro p hp
  rw [view]
  exact beq_iff_eq.mpr (fin p hp)

/-- The write buffer, its flush points and the forwarding counter do not
change which traces are accepted. A stale old word, a lane crossing its
word, a false bulk claim or a touched word differing from the final view
is rejected, and nothing else is. -/
theorem verifyGlobalMemAndSpans_iff (initial final : WordMemory)
    (regions : List (List EffectPorts)) :
    verifyGlobalMemAndSpans initial final regions = true ↔
      GlobalMemAndSpans initial final regions :=
  ⟨verifyGlobalMemAndSpans_sound _ _ _, verifyGlobalMemAndSpans_complete _ _ _⟩

/-- One store split across two physical words, a symbolic hit, then a
read from a different region. An old snapshot cannot satisfy that read. -/
theorem crossing_and_flush_witness :
    let init : WordMemory := fun _ => 0
    let out : WordMemory := fun i => if i = 0 then 0x5566778800000000 else 0x11223344
    let probe := fun w => { StepObs.empty with memAccesses := [⟨0, 4, 8, w⟩] }
    let store := observePorts init out (probe true) [] (some 12)
    let load := observePorts out out (probe false) [] (some 12)
    let stale := observePorts init init (probe false) [] (some 12)
    verifyGlobalMemAndSpans init out [[store, load], [load]] = true ∧
    forwardCount init [[store, load], [load]] = 2 ∧
    verifyGlobalMemAndSpans init out [[store], [stale]] = false := by
  decide +kernel

/-- Two single-byte writes in one commit share the same word, and the
second write must see the first. The call separates two identical probes. -/
theorem neighboring_stores_witness :
    let init : WordMemory := fun _ => 0
    let out : WordMemory := fun _ => 0xbb00aa
    let probe := fun w => { StepObs.empty with memAccesses := [⟨0, 0, 1, w⟩, ⟨0, 2, 1, w⟩] }
    let store := observePorts init out (probe true) [] (some 8)
    let load := observePorts out out (probe false) [] (some 8)
    let call : EffectPorts := { calls := [⟨0, [1,2], [3]⟩] }
    verifyGlobalMemAndSpans init out [[store, load, call, load]] = true ∧
    forwardCount init [[store, load, call, load]] = 1 := by
  decide +kernel

/-- The comparison of 0x0100 against 0x0001 inspects byte zero first. -/
theorem bulk_witness :
    let init : WordMemory := fun i => if i = 0 then 256 else 1
    let copied : WordMemory := fun i => if i = 1 then 1 else 256
    let out : WordMemory := fun i => if i = 2 then 0xaaaaaaaaaaaaaaaa else copied i
    let cmp := { observePorts init init
      { StepObs.empty with memAccesses := [⟨0, 0, 8, false⟩, ⟨0, 8, 8, false⟩] } [] with
      bulk := some (.compare 0 8 1 .lt) }
    let copy := { observePorts init copied
      { StepObs.empty with memAccesses := [⟨0, 0, 8, false⟩, ⟨0, 16, 8, true⟩] } [] with
      bulk := some (.copy 0 16 1) }
    let fill := { observePorts copied out
      { StepObs.empty with memAccesses := [⟨0, 16, 8, true⟩] } [] with
      bulk := some (.fill 16 0xaa 1) }
    verifyGlobalMemAndSpans init out [[cmp, copy], [fill]] = true ∧
    verifyGlobalMemAndSpans init out [[cmp, copy], [{ fill with bulk := some (.fill 16 0xab 1) }]] =
      false := by
  decide +kernel

/-- Adjacent two-word runs can be copied in either direction. Reversing
the values, omitting a row, or overlapping the runs invalidates the claim.
A byte difference in the last lane of the last word affects comparison. -/
theorem bulk_boundaries :
    let row : UInt64 → Bool → UInt64 → AlignedAndSubwordMemPorts :=
      fun a wr v => ⟨a, 3, wr, v, v, v, none⟩
    let last := (0x8000000000000000 : UInt64)
    let src := [row 0 false 0, row 8 false last]
    let dst := [row 16 true 0, row 24 true last]
    BulkSpanPorts.check (src ++ dst) (.copy 0 16 2) = true ∧
    BulkSpanPorts.check [row 16 false 0, row 24 false last, row 0 true 0, row 8 true last]
      (.copy 16 0 2) = true ∧
    BulkSpanPorts.check (src ++ [row 16 true last, row 24 true 0]) (.copy 0 16 2) = false ∧
    BulkSpanPorts.check (src ++ [row 16 true 0]) (.copy 0 16 2) = false ∧
    BulkSpanPorts.check (src ++ [row 8 true 0, row 16 true last]) (.copy 0 8 2) = false ∧
    BulkSpanPorts.check (src ++ [row 16 false 0, row 24 false 0]) (.compare 0 16 2 .gt) = true := by
  decide +kernel

end Aurora.Lift.SkewMosaicCfg
end
