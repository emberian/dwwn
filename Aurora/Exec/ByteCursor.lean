module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.AprofWords
import all Aurora.Prelude.ArrayInduction

/-! Fixed-width reads on the original byte buffer. A single size check covers
each field, even at an unaligned offset. Writers append directly to their
buffer. The list-based APRF encoding appears only in the compatibility proofs. -/

set_option autoImplicit false

public section
namespace Aurora.Exec

open Aurora.Prelude Aurora.Exec.FieldsSoA

/-- Position within a byte buffer. Even offsets past the end are safe to read. -/
structure ByteCursor where
  raw : ByteArray
  byteOff : Nat := 0
  deriving Inhabited

/-- Pass a reserved buffer to avoid growth allocations during serialization. -/
structure ByteWriter where
  raw : ByteArray := .empty
  deriving Inhabited

@[inline, expose] def writeU64LE (w : ByteWriter) (x : UInt64) : ByteWriter :=
  ⟨w.raw.push x.toUInt8
    |>.push (x >>> 8).toUInt8
    |>.push (x >>> 16).toUInt8
    |>.push (x >>> 24).toUInt8
    |>.push (x >>> 32).toUInt8
    |>.push (x >>> 40).toUInt8
    |>.push (x >>> 48).toUInt8
    |>.push (x >>> 56).toUInt8⟩

@[inline, expose] def writeGF192LE (w : ByteWriter) (x : GF192Word) : ByteWriter :=
  writeU64LE (writeU64LE (writeU64LE w x.w0) x.w1) x.w2

@[inline, expose] def writeDigest384LE (w : ByteWriter) (x : Digest384) : ByteWriter :=
  let w := writeU64LE (writeU64LE (writeU64LE w x.w0) x.w1) x.w2
  writeU64LE (writeU64LE (writeU64LE w x.w3) x.w4) x.w5

@[inline, expose] def readU64LE (c : ByteCursor) : Option (UInt64 × ByteCursor) :=
  if h : c.byteOff + 8 ≤ c.raw.size then
    some (loadWordLE c.raw c.byteOff h, ⟨c.raw, c.byteOff + 8⟩)
  else none

@[inline, expose] def readGF192LE (c : ByteCursor) : Option (GF192Word × ByteCursor) :=
  if h : c.byteOff + 24 ≤ c.raw.size then
    have room (m : Nat) (hm : m ≤ 24) := Nat.le_trans (Nat.add_le_add_left hm c.byteOff) h
    some (⟨loadWordLE c.raw c.byteOff (room 8 (by decide)),
           loadWordLE c.raw (c.byteOff + 8) (room 16 (by decide)),
           loadWordLE c.raw (c.byteOff + 16) h⟩, ⟨c.raw, c.byteOff + 24⟩)
  else none

@[inline, expose] def loadDigest384LE (raw : ByteArray) (off : Nat)
    (h : off + 48 ≤ raw.size) : Digest384 :=
  have room (m : Nat) (hm : m ≤ 48) := Nat.le_trans (Nat.add_le_add_left hm off) h
  ⟨loadWordLE raw off (room 8 (by decide)),
   loadWordLE raw (off + 8) (room 16 (by decide)),
   loadWordLE raw (off + 16) (room 24 (by decide)),
   loadWordLE raw (off + 24) (room 32 (by decide)),
   loadWordLE raw (off + 32) (room 40 (by decide)),
   loadWordLE raw (off + 40) h⟩

@[inline, expose] def readDigest384LE (c : ByteCursor) : Option (Digest384 × ByteCursor) :=
  if h : c.byteOff + 48 ≤ c.raw.size then
    some (loadDigest384LE c.raw c.byteOff h, ⟨c.raw, c.byteOff + 48⟩)
  else none

theorem writeU64LE_size (w : ByteWriter) (x : UInt64) :
    (writeU64LE w x).raw.size = w.raw.size + 8 := by
  simp only [writeU64LE, ByteArray.size_push]

theorem writeGF192LE_size (w : ByteWriter) (x : GF192Word) :
    (writeGF192LE w x).raw.size = w.raw.size + 24 := by
  simp only [writeGF192LE, writeU64LE_size]

theorem writeDigest384LE_size (w : ByteWriter) (x : Digest384) :
    (writeDigest384LE w x).raw.size = w.raw.size + 48 := by
  simp only [writeDigest384LE, writeU64LE_size]

theorem writeU64LE_bytes (w : ByteWriter) (x : UInt64) :
    (writeU64LE w x).raw = w.raw ++ (wordsLE [x]).toByteArray := by
  simp only [writeU64LE, ← ByteArray.append_toByteArray_singleton,
    ByteArray.append_assoc, ← List.toByteArray_append]
  rfl

theorem writeGF192LE_bytes (w : ByteWriter) (x : GF192Word) :
    (writeGF192LE w x).raw = w.raw ++ (wordsLE [x.w0, x.w1, x.w2]).toByteArray := by
  simp only [writeGF192LE, writeU64LE_bytes, ByteArray.append_assoc, ← List.toByteArray_append]
  rfl

theorem writeDigest384LE_bytes (w : ByteWriter) (x : Digest384) :
    (writeDigest384LE w x).raw =
      w.raw ++ (wordsLE [x.w0, x.w1, x.w2, x.w3, x.w4, x.w5]).toByteArray := by
  simp only [writeDigest384LE, writeU64LE_bytes, ByteArray.append_assoc, ← List.toByteArray_append]
  rfl

private theorem loadWordLE_append (a b : ByteArray) (x : UInt64)
    (fit : a.size + 8 ≤ (a ++ (wordsLE [x]).toByteArray ++ b).size) :
    loadWordLE (a ++ (wordsLE [x]).toByteArray ++ b) a.size fit = x := by
  apply loadWordLE_at _ a.data.toList b.data.toList x _ _ Array.length_toList
  simp only [ByteArray.data_append, List.data_toByteArray, Array.toList_append]

/-- Work back from the finished message, maintaining the same backing buffer. -/
private def Written (w : ByteWriter) (raw : ByteArray) : Prop := ∃ tail, raw = w.raw ++ tail

private theorem written_unaligned :
    let w := writeDigest384LE ⟨ByteArray.empty.push 1⟩ ⟨1, 2, 3, 4, 5, 6⟩
    Written w (w.raw.push 0) :=
  ⟨[0].toByteArray, ByteArray.append_toByteArray_singleton.symm⟩

private theorem peelWord {w : ByteWriter} {raw : ByteArray} {x : UInt64}
    (h : Written (writeU64LE w x) raw) :
    Written w raw ∧ ∀ fit, loadWordLE raw w.raw.size fit = x := by
  obtain ⟨tail, rfl⟩ := h
  rw [writeU64LE_bytes]
  exact ⟨⟨_, ByteArray.append_assoc⟩, loadWordLE_append w.raw tail x⟩

theorem readU64LE_writeU64LE (w : ByteWriter) (x : UInt64) (tail : ByteArray) :
    let raw := (writeU64LE w x).raw ++ tail
    readU64LE ⟨raw, w.raw.size⟩ = some (x, ⟨raw, w.raw.size + 8⟩) := by
  intro raw
  have fit : w.raw.size + 8 ≤ raw.size := by
    unfold raw
    rw [ByteArray.size_append, writeU64LE_size]
    exact Nat.le_add_right _ _
  have h : Written (writeU64LE w x) raw := ⟨tail, rfl⟩
  simp only [readU64LE, dite_eq_left fit, (peelWord h).2]

theorem readGF192LE_writeGF192LE (w : ByteWriter) (x : GF192Word) (tail : ByteArray) :
    let raw := (writeGF192LE w x).raw ++ tail
    readGF192LE ⟨raw, w.raw.size⟩ = some (x, ⟨raw, w.raw.size + 24⟩) := by
  intro raw
  have fit : w.raw.size + 24 ≤ raw.size := by
    unfold raw
    rw [ByteArray.size_append, writeGF192LE_size]
    exact Nat.le_add_right _ _
  have h : Written (writeGF192LE w x) raw := ⟨tail, rfl⟩
  unfold writeGF192LE at h
  obtain ⟨h, e2⟩ := peelWord h
  obtain ⟨h, e1⟩ := peelWord h
  obtain ⟨_, e0⟩ := peelWord h
  simp only [writeU64LE_size, Nat.add_assoc, Nat.reduceAdd] at e1 e2
  simp only [readGF192LE, dite_eq_left fit, e0]
  rw [e1 (Nat.le_trans (Nat.add_le_add_left (by decide : 16 ≤ 24) _) fit), e2 fit]

private theorem peelDigest {w : ByteWriter} {raw : ByteArray} {x : Digest384}
    (h : Written (writeDigest384LE w x) raw) :
    Written w raw ∧ ∀ fit, loadDigest384LE raw w.raw.size fit = x := by
  unfold writeDigest384LE at h
  obtain ⟨h, e5⟩ := peelWord h
  obtain ⟨h, e4⟩ := peelWord h
  obtain ⟨h, e3⟩ := peelWord h
  obtain ⟨h, e2⟩ := peelWord h
  obtain ⟨h, e1⟩ := peelWord h
  obtain ⟨prev, e0⟩ := peelWord h
  simp only [writeU64LE_size, Nat.add_assoc, Nat.reduceAdd] at e1 e2 e3 e4 e5
  refine ⟨prev, fun fit => ?_⟩
  simp only [loadDigest384LE, e0]
  have room (m : Nat) (hm : m ≤ 48) := Nat.le_trans (Nat.add_le_add_left hm w.raw.size) fit
  rw [e1 (room 16 (by decide)), e2 (room 24 (by decide)), e3 (room 32 (by decide)),
    e4 (room 40 (by decide)), e5 fit]

theorem readDigest384LE_writeDigest384LE (w : ByteWriter) (x : Digest384) (tail : ByteArray) :
    let raw := (writeDigest384LE w x).raw ++ tail
    readDigest384LE ⟨raw, w.raw.size⟩ = some (x, ⟨raw, w.raw.size + 48⟩) := by
  intro raw
  have fit : w.raw.size + 48 ≤ raw.size := by
    unfold raw
    rw [ByteArray.size_append, writeDigest384LE_size]
    exact Nat.le_add_right _ _
  have h : Written (writeDigest384LE w x) raw := ⟨tail, rfl⟩
  simp only [readDigest384LE, dite_eq_left fit, (peelDigest h).2]

private theorem readWidth_none_iff {α : Type} {m n : Nat} (get : m ≤ n → α) :
    (if h : m ≤ n then some (get h) else none) = none ↔ n < m := by
  split
  · rename_i fit
    exact ⟨fun h => (nomatch h), fun h => (Nat.not_lt_of_ge fit h).elim⟩
  · rename_i short
    exact ⟨fun _ => Nat.lt_of_not_ge short, fun _ => rfl⟩

theorem readU64LE_none_iff (c : ByteCursor) :
    readU64LE c = none ↔ c.raw.size < c.byteOff + 8 := by
  unfold readU64LE
  apply readWidth_none_iff

theorem readGF192LE_none_iff (c : ByteCursor) :
    readGF192LE c = none ↔ c.raw.size < c.byteOff + 24 := by
  unfold readGF192LE
  apply readWidth_none_iff

theorem readDigest384LE_none_iff (c : ByteCursor) :
    readDigest384LE c = none ↔ c.raw.size < c.byteOff + 48 := by
  unfold readDigest384LE
  apply readWidth_none_iff

/-! ## Counted digest sections -/

@[expose] def writeDigest384ArrayLE (w : ByteWriter) (xs : Array Digest384) : ByteWriter :=
  xs.foldl writeDigest384LE w

/-- Validate the full span before reserving storage, even when the count is
untrusted. The reader reserves count entries and reads one digest per entry. -/
@[expose] def readDigest384ArrayLE (c : ByteCursor) (count : Nat) :
    Option (Array Digest384 × ByteCursor) :=
  if h : c.byteOff + 48 * count ≤ c.raw.size then
    some (Array.ofFn fun i : Fin count =>
      loadDigest384LE c.raw (c.byteOff + 48 * i.val) (by
        rw [Nat.add_assoc, ← Nat.mul_succ]
        exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 48 i.isLt) _) h),
      ⟨c.raw, c.byteOff + 48 * count⟩)
  else none

theorem readDigest384ArrayLE_none_iff (c : ByteCursor) (count : Nat) :
    readDigest384ArrayLE c count = none ↔ c.raw.size < c.byteOff + 48 * count := by
  unfold readDigest384ArrayLE
  apply readWidth_none_iff

theorem readDigest384ArrayLE_some_size (c : ByteCursor) (count : Nat) (xs : Array Digest384)
    (rest : ByteCursor) (h : readDigest384ArrayLE c count = some (xs, rest)) :
    xs.size = count ∧ rest = ⟨c.raw, c.byteOff + 48 * count⟩ := by
  unfold readDigest384ArrayLE at h
  split at h
  · cases h
    exact ⟨Array.size_ofFn, rfl⟩
  · cases h

/-- A written prefix accounts for exactly 48 bytes per digest. Every earlier
digest remains readable at its original byte offset in every extension. -/
private theorem writtenArray (w : ByteWriter) (xs : Array Digest384) :
    (writeDigest384ArrayLE w xs).raw.size = w.raw.size + 48 * xs.size ∧
      ∀ raw, Written (writeDigest384ArrayLE w xs) raw →
        ∀ j : Fin xs.size, j.val < xs.size → ∀ fit,
          loadDigest384LE raw (w.raw.size + 48 * j.val) fit = xs[j.val]'j.isLt := by
  unfold writeDigest384ArrayLE
  apply arrayFoldlInduction (as := xs) (f := writeDigest384LE) (init := w)
    (fun i out => out.raw.size = w.raw.size + 48 * i ∧
      ∀ raw, Written out raw → ∀ j : Fin xs.size, j.val < i → ∀ fit,
        loadDigest384LE raw (w.raw.size + 48 * j.val) fit = xs[j.val]'j.isLt)
  · exact ⟨rfl, fun _ _ _ hj => (Nat.not_lt_zero _ hj).elim⟩
  · rintro i out ⟨sz, prev⟩
    refine ⟨?_, ?_⟩
    · rw [writeDigest384LE_size, sz, Nat.mul_succ, Nat.add_assoc]
    · intro raw written j hj
      obtain ⟨earlier, last⟩ := peelDigest written
      cases Nat.lt_or_ge j.val i.val with
      | inl lt => exact prev raw earlier j lt
      | inr ge =>
        have eq : j = i := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hj) ge)
        subst j
        rw [sz] at last
        exact last

theorem writeDigest384ArrayLE_size (w : ByteWriter) (xs : Array Digest384) :
    (writeDigest384ArrayLE w xs).raw.size = w.raw.size + 48 * xs.size :=
  (writtenArray w xs).1

theorem readDigest384ArrayLE_writeDigest384ArrayLE (w : ByteWriter) (xs : Array Digest384)
    (tail : ByteArray) :
    let raw := (writeDigest384ArrayLE w xs).raw ++ tail
    readDigest384ArrayLE ⟨raw, w.raw.size⟩ xs.size =
      some (xs, ⟨raw, w.raw.size + 48 * xs.size⟩) := by
  intro raw
  have fit : w.raw.size + 48 * xs.size ≤ raw.size := by
    unfold raw
    rw [ByteArray.size_append, writeDigest384ArrayLE_size]
    exact Nat.le_add_right _ _
  have atIndex := (writtenArray w xs).2 raw ⟨tail, rfl⟩
  simp only [readDigest384ArrayLE, dite_eq_left fit, Option.some.injEq, Prod.mk.injEq, and_true]
  apply Array.ext Array.size_ofFn
  intro i hi hi'
  rw [arrayGetOfFn]
  exact atIndex ⟨i, hi'⟩ hi' _

end Aurora.Exec
end
