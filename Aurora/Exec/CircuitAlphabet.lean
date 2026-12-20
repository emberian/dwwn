module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/

public import Aurora.Exec.FieldsSoA.GF64AndGF192

set_option autoImplicit false
public section
namespace Aurora.Exec.Circuit384
open Aurora.Exec.FieldsSoA

/-- All three little-endian limbs survive conversion to the counting alphabet. -/
@[expose] def challengeNat (x : GF192Word) :=
  x.w0.toNat + 2^64 * (x.w1.toNat + 2^64 * x.w2.toNat)

@[expose] def challengeWord (n : Nat) : GF192Word :=
  ⟨UInt64.ofNat (n % 2^64), UInt64.ofNat ((n / 2^64) % 2^64), UInt64.ofNat (n / 2^64 / 2^64)⟩

theorem challengeWord_challengeNat (x : GF192Word) :
    challengeWord (challengeNat x) = x := by
  have positive : 0 < 2^64 := by decide
  simp only [challengeWord, challengeNat, Nat.add_mul_div_left _ _ positive,
    Nat.add_mul_mod_self_left, Nat.div_eq_of_lt x.w0.toNat_lt, Nat.div_eq_of_lt x.w1.toNat_lt,
    Nat.zero_add, Nat.mod_eq_of_lt x.w0.toNat_lt, Nat.mod_eq_of_lt x.w1.toNat_lt,
    UInt64.ofNat_toNat]

theorem challengeNat_lt (x : GF192Word) : challengeNat x < 2^192 := by
  have pack (w : UInt64) {a b : Nat} (h : a < b) : w.toNat + 2^64 * a < 2^64 * b := by
    rw [Nat.add_comm]
    have lt := Nat.add_lt_add_left w.toNat_lt (2^64 * a)
    rw [← Nat.mul_succ] at lt
    exact Nat.lt_of_lt_of_le lt (Nat.mul_le_mul_left _ h)
  exact pack x.w0 (pack x.w1 x.w2.toNat_lt)

theorem challengeNat_challengeWord (n : Nat) (h : n < 2^192) :
    challengeNat (challengeWord n) = n := by
  have pos : 0 < 2^64 := by decide
  have hi : n / 2^64 / 2^64 < 2^64 := (Nat.div_lt_iff_lt_mul pos).mpr
    ((Nat.div_lt_iff_lt_mul pos).mpr h)
  simp only [challengeNat, challengeWord, UInt64.toNat_ofNat', Nat.mod_mod,
    Nat.mod_eq_of_lt hi, Nat.mod_add_div]

/-- A caller can use a prefix of the field enumeration for smaller test
alphabets. Only proofs refer to the entire enumeration. No giant array is
allocated by module initialization. -/
@[expose] def fieldRange (n : Nat) : List GF192Word :=
  (List.range n).map challengeWord

scoped notation "fieldCoins" => fieldRange (2^192)

theorem fieldCoins_length : (fieldCoins).length = 2^192 := by
  rw [fieldRange, List.length_map, List.length_range]

theorem fieldCoins_pos : 0 < (fieldCoins).length := by
  rw [fieldCoins_length]
  exact Nat.pow_pos (by decide)

theorem mem_fieldCoins (x : GF192Word) : x ∈ fieldCoins :=
  List.mem_map.mpr ⟨challengeNat x,List.mem_range.mpr (challengeNat_lt x),challengeWord_challengeNat x⟩

theorem fieldRange_nodup (n : Nat) (h : n ≤ 2^192) : (fieldRange n).Nodup := by
  have unique : (List.range n).Nodup := by
    clear h
    induction n with
    | zero => exact List.nodup_nil
    | succ n ih =>
      rw [List.range_succ]
      refine List.nodup_append.mpr ⟨ih, List.nodup_cons.mpr ⟨List.not_mem_nil,List.nodup_nil⟩,?_⟩
      intro a ha b hb eq
      obtain rfl := List.mem_singleton.mp hb
      exact Nat.ne_of_lt (List.mem_range.mp ha) eq
  unfold fieldRange
  refine List.Pairwise.map challengeWord (R := fun i j => challengeWord i ≠ challengeWord j)
    (fun _ _ p => p) (List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp unique))
  intro i j hi hj ne e
  have code := congrArg challengeNat e
  rw [challengeNat_challengeWord _ (Nat.lt_of_lt_of_le (List.mem_range.mp hi) h),
      challengeNat_challengeWord _ (Nat.lt_of_lt_of_le (List.mem_range.mp hj) h)] at code
  exact ne code

theorem fieldCoins_nodup : (fieldCoins).Nodup := fieldRange_nodup _ (Nat.le_refl _)

end Aurora.Exec.Circuit384
end
