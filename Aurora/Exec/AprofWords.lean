module

public import Aurora.Exec.AprofCodec
public import Aurora.Exec.FieldsSoA

set_option autoImplicit false
-- Keep wildcard matches on truncated words free of classical sparse cases.
set_option backward.match.sparseCases false

public section

namespace Aurora.Exec

open Aurora.Prelude Aurora.Exec.FieldsSoA

@[expose] def wordsLE (xs : List UInt64) : List UInt8 :=
  xs.flatMap fun x => (List.range 8).map fun j => (x >>> UInt64.ofNat (8*j)).toUInt8

theorem wordsLE_len (xs : List UInt64) : (wordsLE xs).length = xs.length*8 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold wordsLE at *
    rw [List.flatMap_cons, List.length_append, List.length_map, List.length_range, ih,
        List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- The v1 profiles reserve 512 words per field. Oversize or incomplete
openings fail the exact shape check before acceptance. -/
@[expose] def wireField (xs : List UInt64) := wordsLE (xs.take 512)

private theorem wireField_bound (xs : List UInt64) : (wireField xs).length ≤ 4096 := by
  rw [wireField, wordsLE_len]
  exact Nat.mul_le_mul_right 8 (List.length_take_le 512 xs)

theorem wireBudget (a b c d e f : List UInt64) (i j : UInt8) :
    26 + [i,j].length + (wireField a).length + (wireField b).length + (wireField c).length +
      (wireField d).length + (wireField e).length + (wireField f).length < aproofMaxBytes := by
  have h0 : 26 + [i,j].length ≤ 28 := Nat.le_refl 28
  have h1 := Nat.add_le_add h0 (wireField_bound a)
  have h2 := Nat.add_le_add h1 (wireField_bound b)
  have h3 := Nat.add_le_add h2 (wireField_bound c)
  have h4 := Nat.add_le_add h3 (wireField_bound d)
  have h5 := Nat.add_le_add h4 (wireField_bound e)
  exact Nat.lt_of_le_of_lt (Nat.add_le_add h5 (wireField_bound f))
    (show 24604 < aproofMaxBytes by decide)

namespace WitnessFree

@[inline, expose] def putLow (b : UInt8) (w : UInt64) : UInt64 := b.toUInt64 + 256 * w

@[inline, expose] def joinLE (a b c d e f g h : UInt8) : UInt64 :=
  putLow a (putLow b (putLow c (putLow d (putLow e (putLow f (putLow g (putLow h 0)))))))

private theorem putLow_eq {x w : UInt64} (hw : w = x >>> 8) : putLow x.toUInt8 w = x := by
  apply UInt64.toNat.inj
  rw [putLow, hw, UInt64.toUInt64_toUInt8, UInt64.toNat_add, UInt64.toNat_mod,
      UInt64.toNat_mul, Nat.add_mod_mod]
  change (x.toNat % 256 + 256 * (x.toNat >>> 8)) % 2^64 = x.toNat
  rw [Nat.shiftRight_eq_div_pow, show 2^8 = (256 : Nat) from rfl,
    Nat.mod_add_div, Nat.mod_eq_of_lt x.toNat_lt]

private theorem joinLE_bytes (x : UInt64) :
    joinLE x.toUInt8 (x >>> 8).toUInt8 (x >>> 16).toUInt8 (x >>> 24).toUInt8
      (x >>> 32).toUInt8 (x >>> 40).toUInt8 (x >>> 48).toUInt8 (x >>> 56).toUInt8 = x := by
  unfold joinLE
  iterate 8 apply putLow_eq
  apply UInt64.toNat.inj
  exact (Nat.shiftRight_eq_zero x.toNat 64 x.toNat_lt).symm

end WitnessFree

/-- The bound erases, leaving eight indexed byte loads and a word assembly. -/
@[inline, expose] def loadWordLE (raw : ByteArray) (off : Nat) (fit : off + 8 ≤ raw.size) :
    UInt64 :=
  let get (i : Nat) (hi : i < 8) :=
    raw[off + i]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi off) fit)
  WitnessFree.joinLE (get 0 (by decide)) (get 1 (by decide))
    (get 2 (by decide)) (get 3 (by decide)) (get 4 (by decide))
    (get 5 (by decide)) (get 6 (by decide)) (get 7 (by decide))

/-- Read one word from any position, including after an unaligned prefix. -/
theorem loadWordLE_at (raw : ByteArray) (front rest : List UInt8) (x : UInt64)
    (off : Nat) (fit : off + 8 ≤ raw.size) (pos : front.length = off)
    (written : raw.data.toList = front ++ wordsLE [x] ++ rest) :
    loadWordLE raw off fit = x := by
  subst off
  obtain ⟨⟨bs⟩⟩ := raw
  change bs = _ at written
  subst bs
  have byte (i : Nat) (hi : i < 8)
      (hr : front.length + i < (ByteArray.mk (front ++ wordsLE [x] ++ rest).toArray).size) :
      (ByteArray.mk (front ++ wordsLE [x] ++ rest).toArray)[front.length + i]'hr =
      (wordsLE [x])[i]'hi := by
    rw [ByteArray.getElem_eq_getElem_data]
    dsimp only
    rw [List.getElem_toArray, List.getElem_append_left (by
      rw [List.length_append]; exact Nat.add_lt_add_left hi _),
      List.getElem_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
    rfl
  dsimp only [loadWordLE]
  rw [byte 0 (by decide), byte 1 (by decide), byte 2 (by decide), byte 3 (by decide),
    byte 4 (by decide), byte 5 (by decide), byte 6 (by decide), byte 7 (by decide)]
  exact WitnessFree.joinLE_bytes x

namespace WitnessFree

/-- Read high offsets first. Prepending the decoded word both preserves
wire order and keeps the loop tail-recursive. The bound erases. -/
@[expose] def readWordLoop (raw : ByteArray) :
    (n : Nat) → n * 8 ≤ raw.size → List UInt64 → List UInt64
  | 0, _, acc => acc
  | n+1, h, acc =>
    have fit : n * 8 + 8 ≤ raw.size := (Nat.succ_mul n 8) ▸ h
    readWordLoop raw n (Nat.le_trans (Nat.le_add_right _ _) fit)
      (loadWordLE raw (n * 8) fit :: acc)

/-- One alignment check, no conversion of the input bytes to a list. -/
@[expose] def bytesToWordsLEArray (raw : ByteArray) : Option (List UInt64) :=
  if raw.size % 8 = 0 then
    some (readWordLoop raw (raw.size / 8) (Nat.div_mul_le_self _ _) [])
  else none

/-- The v1 APRF frame decoder still returns list sections. -/
@[inline, expose] def bytesToWordsLE (bs : List UInt8) : Option (List UInt64) :=
  bytesToWordsLEArray ⟨bs.toArray⟩

theorem bytesToWordsLEArray_none (raw : ByteArray) :
    bytesToWordsLEArray raw = none ↔ raw.size % 8 ≠ 0 := by
  unfold bytesToWordsLEArray
  split
  · rename_i aligned
    exact ⟨fun h => (nomatch h), fun h => (h aligned).elim⟩
  · rename_i short
    exact ⟨fun _ => short, fun _ => rfl⟩

private theorem wordLoop_correct (raw : ByteArray) (xs acc : List UInt64) (rest : List UInt8)
    (fit : xs.length * 8 ≤ raw.size) (written : raw.data.toList = wordsLE xs ++ rest) :
    readWordLoop raw xs.length fit acc = xs ++ acc := by
  have step : ∀ (ys acc : List UInt64) (tail : List UInt8) (h : ys.reverse.length * 8 ≤ raw.size),
      raw.data.toList = wordsLE ys.reverse ++ tail →
      readWordLoop raw ys.reverse.length h acc = ys.reverse ++ acc := by
    intro ys
    induction ys with
    | nil => exact fun _ _ _ _ => rfl
    | cons x ys ih =>
      rw [List.reverse_cons, List.length_append, List.length_singleton]
      intro acc tail h e
      have cat : wordsLE (ys.reverse ++ [x]) = wordsLE ys.reverse ++ wordsLE [x] :=
        List.flatMap_append
      rw [cat] at e
      rw [readWordLoop]
      dsimp only
      rw [loadWordLE_at raw _ tail x _ _ (wordsLE_len _) e,
        List.append_assoc, List.singleton_append]
      exact ih _ (wordsLE [x] ++ tail) _ (e.trans (List.append_assoc _ _ _))
  have h := step xs.reverse acc rest
  rw [List.reverse_reverse] at h
  exact h fit written

/-- Decoding a whole word stream preserves all 64 bits of each word. -/
theorem bytesToWordsLE_wordsLE (xs : List UInt64) : bytesToWordsLE (wordsLE xs) = some xs := by
  have fit : xs.length * 8 ≤ (ByteArray.mk (wordsLE xs).toArray).size := by
    rw [ByteArray.size, List.size_toArray, wordsLE_len]
    exact Nat.le_refl _
  have loop := wordLoop_correct ⟨(wordsLE xs).toArray⟩ xs [] [] fit
    (List.toList_toArray.trans (List.append_nil _).symm)
  rw [List.append_nil] at loop
  have size : (ByteArray.mk (wordsLE xs).toArray).size = xs.length * 8 := by
    rw [ByteArray.size, List.size_toArray, wordsLE_len]
  unfold bytesToWordsLE bytesToWordsLEArray
  rw [ite_eq_left (by rw [size, Nat.mul_mod_left])]
  have count : (ByteArray.mk (wordsLE xs).toArray).size / 8 = xs.length := by
    rw [size, Nat.mul_div_cancel _ (by decide)]
  simp only [count, loop]

theorem bytesToWordsLEArray_wordsLE (xs : List UInt64) :
    bytesToWordsLEArray (wordsLE xs).toByteArray = some xs := by
  have eq : (wordsLE xs).toByteArray = ⟨(wordsLE xs).toArray⟩ := ByteArray.ext List.data_toByteArray
  rw [eq]
  exact bytesToWordsLE_wordsLE xs

theorem bytesToWordsLE_wireField (xs : List UInt64) (h : xs.length ≤ 512) :
    bytesToWordsLE (wireField xs) = some xs := by
  rw [wireField, List.take_of_length_le h, bytesToWordsLE_wordsLE]

/-- Parse a `GF192Word` at 64-bit word offset `off` from `ws`. -/
@[expose] def readGF192At (ws : List UInt64) (off : Nat) : Option GF192Word :=
  match ws.drop off with
  | w0 :: w1 :: w2 :: _ => some ⟨w0, w1, w2⟩
  | _ => none

/-- Parse a `Hash256` at 64-bit word offset `off` from `ws`. -/
@[expose] def readHash256At (ws : List UInt64) (off : Nat) : Option Hash256 :=
  match ws.drop off with
  | w0 :: w1 :: w2 :: w3 :: _ => some ⟨w0, w1, w2, w3⟩
  | _ => none

end WitnessFree

end Aurora.Exec

end
