module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.SbpfV3Core
public import Aurora.Target.AgaveMemory

/-! The mounted verifier uses raw little-endian words for both its input
region and its instruction stream. Scratch is an aligned byte array, so a
store updates exactly one live location. -/

set_option autoImplicit false
public section

namespace Aurora.Target.SbpfV3

open Aurora.Core.Syntax
open Aurora.Mounts.SvmMount

/-- An aligned overwrite preserves every other in-frame slot. -/
theorem read_storeLE64 (b : ByteArray) (i j : Nat) (v : UInt64)
    (hi : 8 * i + 8 ≤ b.size) (_hj : 8 * j + 8 ≤ b.size) :
    loadLE64 (storeLE64 b (8 * i) v 8) (8 * j) 8 =
      (if j = i then v else loadLE64 b (8 * j) 8) := by
  split
  · next h =>
    subst j
    exact ChainPackage.loadLE64_storeLE64_same b _ v hi
  · next h =>
    apply ChainPackage.loadLE64_storeLE64_other
    rw [← Nat.mul_succ, ← Nat.mul_succ]
    exact (Nat.lt_or_gt_of_ne h).elim
      (fun lt => .inr (Nat.mul_le_mul_left 8 lt))
      (fun gt => .inl (Nat.mul_le_mul_left 8 gt))

/-- Byte length of the exact payload supplied to the mounted VM. -/
theorem size_inputBytes (xs : List UInt64) :
    (ByteArray.mk (xs.flatMap wordToBytesLE).toArray).size = 8 * xs.length := by
  change (xs.flatMap wordToBytesLE).length = _
  induction xs with
  | nil => rfl
  | cons w xs ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.mul_succ,
      Nat.add_comm]
    rfl

private theorem get_tail (x : UInt8) (xs : List UInt8) (p : Nat) :
    (ByteArray.mk (x :: xs).toArray).get! (p+1) = (ByteArray.mk xs.toArray).get! p := by
  change (x :: xs).toArray[p+1]! = xs.toArray[p]!
  cases Nat.decLt p xs.length with
  | isTrue h =>
    rw [getElem!_pos (x :: xs).toArray (p+1) (Nat.succ_lt_succ h), getElem!_pos xs.toArray p h]
    rfl
  | isFalse h =>
    rw [getElem!_neg (x :: xs).toArray (p+1) (fun h' => h (Nat.lt_of_succ_lt_succ h')),
      getElem!_neg xs.toArray p h]

private theorem load_tail (x : UInt8) (xs : List UInt8) (p n : Nat) :
    loadLE (ByteArray.mk (x :: xs).toArray) (p+1) n =
      loadLE (ByteArray.mk xs.toArray) p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [loadLE, get_tail, ih]

private theorem load_skip (xs ys : List UInt8) (p n : Nat) :
    loadLE (ByteArray.mk (xs ++ ys).toArray) (p + xs.length) n =
      loadLE (ByteArray.mk ys.toArray) p n := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append, List.length_cons, Nat.add_succ, load_tail, ih]

private def digits (v : Nat) : Nat → List UInt8
  | 0 => []
  | n+1 => UInt8.ofNat v :: digits (v / 256) n

private theorem load_digits (ys : List UInt8) (v n : Nat) (h : v < 256 ^ n) :
    loadLE (ByteArray.mk (digits v n ++ ys).toArray) 0 n = v := by
  induction n generalizing v with
  | zero => exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)).symm
  | succ n ih =>
    have hd : v / 256 < 256 ^ n := by
      rw [Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_succ]
      exact h
    have head (x : UInt8) (xs : List UInt8) : (ByteArray.mk (x :: xs).toArray).get! 0 = x := by
      change (x :: xs).toArray[0]! = _
      rw [getElem!_pos (x :: xs).toArray 0 (Nat.zero_lt_succ xs.length)]
      rfl
    rw [digits, List.cons_append, loadLE, head, load_tail, ih _ hd, UInt8.toNat_ofNat']
    exact Nat.mod_add_div v 256

private theorem word_digits (w : UInt64) : wordToBytesLE w = digits w.toNat 8 := by
  simp only [wordToBytesLE, digits, List.cons.injEq, ← UInt8.toNat_inj,
    UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
    UInt8.toNat_ofNat', Nat.div_div_eq_div_mul, UInt64.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod, Nat.reduceMul, Nat.div_one, and_true]

/-- The same layout law serves input words and raw instructions. -/
theorem read_word_bytes (xs : List UInt64) (i : Nat) (h : i < xs.length) :
    loadLE64 (ByteArray.mk (xs.flatMap wordToBytesLE).toArray) (8 * i) 8 = xs[i] := by
  unfold loadLE64
  induction xs generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | cons w xs ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      rw [word_digits, Nat.mul_zero, load_digits _ _ _ w.toNat_lt, UInt64.ofNat_toNat]
      rfl
    | succ i =>
      rw [Nat.mul_succ, show 8 * i + 8 = 8 * i + (wordToBytesLE w).length from rfl,
        load_skip]
      exact ih i (Nat.lt_of_succ_lt_succ h)

/-- Re-reading the serialized words exactly as the compiler driver does
recovers all instruction operands, including negative displacements. -/
theorem reload_sbpf_words (xs : List UInt64) :
    let raw := ByteArray.mk (xs.flatMap wordToBytesLE).toArray
    (List.range (raw.size / 8)).map (fun i => loadLE64 raw (8*i) 8) = xs := by
  dsimp only
  rw [size_inputBytes, Nat.mul_div_cancel_left _ (by decide)]
  induction xs with
  | nil => rfl
  | cons w xs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      read_word_bytes _ _ (Nat.zero_lt_succ xs.length)]
    refine congrArg (List.cons w) (Eq.trans (List.map_congr_left ?_) ih)
    intro i hi
    have h : i < xs.length := List.mem_range.mp hi
    exact (read_word_bytes (w :: xs) (i+1) (Nat.succ_lt_succ h)).trans
      (read_word_bytes xs i h).symm

/-- The value actually read from the input region agrees with the VOp tape. -/
theorem read_inputBytes (xs : List UInt64) (i : Nat) (h : i < xs.length) :
    loadLE64 (ByteArray.mk (xs.flatMap wordToBytesLE).toArray) (8 * i) 8 =
      vTapeGet u64RingModel xs i := by
  rw [read_word_bytes _ _ h, vTapeGet, getElem?_pos xs i h]

end Aurora.Target.SbpfV3
end
