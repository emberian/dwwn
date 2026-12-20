module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveMemory

/-! The vault compares keys and roots one word at a time. A comparison of
all limbs is equivalent to equality of the exact byte slices. The two
slices may come from different buffers, as on account writeback. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Mounts.SvmMount

private theorem byte_tail (u v : UInt8) (s t : Nat) :
    u.toNat + 256 * s = v.toNat + 256 * t ↔ u = v ∧ s = t := by
  rw [← UInt8.toNat_inj]
  have hu := u.toNat_lt
  have hv := v.toNat_lt
  omega

private theorem read_eq (a b : ByteArray) (x y n : Nat) :
    loadLE a x n = loadLE b y n ↔ ∀ i, i < n → a.get! (x+i) = b.get! (y+i) := by
  induction n generalizing x y with
  | zero => simp [loadLE]
  | succ n ih =>
    rw [Nat.forall_lt_succ_left]
    simp only [loadLE, byte_tail, ih, Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]

private theorem read_bound (b : ByteArray) (x n : Nat) : loadLE b x n < 256^n := by
  induction n generalizing x with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [loadLE, Nat.pow_succ]
    have := (b.get! x).toNat_lt
    have := ih (x+1)
    omega

private theorem word_eq (a b : ByteArray) (x y : Nat) :
    loadLE64 a x 8 = loadLE64 b y 8 ↔ ∀ i, i < 8 → a.get! (x+i) = b.get! (y+i) := by
  rw [← read_eq, ← UInt64.toNat_inj, loadLE64, loadLE64, UInt64.toNat_ofNat',
    UInt64.toNat_ofNat', Nat.mod_eq_of_lt (read_bound a x 8), Nat.mod_eq_of_lt (read_bound b y 8)]

theorem words_iff_get! (a b : ByteArray) (x y n : Nat) :
    (∀ i, i < n → loadLE64 a (x + 8*i) 8 = loadLE64 b (y + 8*i) 8) ↔
      ∀ k, k < 8*n → a.get! (x+k) = b.get! (y+k) := by
  simp only [word_eq, Nat.add_assoc]
  constructor
  · intro h k hk
    simpa only [Nat.div_add_mod] using h (k/8) (by omega) (k%8) (Nat.mod_lt _ (by decide))
  · intro h i hi j hj
    exact h (8*i+j) (by omega)

private theorem get_eq (b : ByteArray) (x : Nat) (hx : x < b.size) : b.get! x = b[x] := by
  exact getElem!_pos b.data x hx

theorem words_iff_bytes (a b : ByteArray) (x y n : Nat) (hx : x + 8*n ≤ a.size)
    (hy : y + 8*n ≤ b.size) :
    (∀ i, i < n → loadLE64 a (x + 8*i) 8 = loadLE64 b (y + 8*i) 8) ↔
      a.extract x (x + 8*n) = b.extract y (y + 8*n) := by
  rw [words_iff_get!, ByteArray.extract_eq_extract_iff_getElem hx hy]
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  rw [get_eq a _ (by omega), get_eq b _ (by omega)]

/-- Four aligned register comparisons cover all 256 bits of a public key or root. -/
theorem words4_iff_bytes32 (b : ByteArray) (x y : Nat) (hx : x + 32 ≤ b.size)
    (hy : y + 32 ≤ b.size) :
    (loadLE64 b (x+0) 8 = loadLE64 b (y+0) 8 ∧
     loadLE64 b (x+8) 8 = loadLE64 b (y+8) 8 ∧
     loadLE64 b (x+16) 8 = loadLE64 b (y+16) 8 ∧
     loadLE64 b (x+24) 8 = loadLE64 b (y+24) 8) ↔
      b.extract x (x+32) = b.extract y (y+32) := by
  rw [← words_iff_bytes b b x y 4 hx hy]
  simp only [Nat.forall_lt_succ_left, Nat.not_lt_zero, false_implies, forall_const, and_true]

/-- The rotation copies four root limbs, the epoch, and the cursor. -/
theorem words6_iff_bytes48 (a b : ByteArray) (x y : Nat) (hx : x + 48 ≤ a.size)
    (hy : y + 48 ≤ b.size) :
    (loadLE64 a (x+0) 8 = loadLE64 b (y+0) 8 ∧
     loadLE64 a (x+8) 8 = loadLE64 b (y+8) 8 ∧
     loadLE64 a (x+16) 8 = loadLE64 b (y+16) 8 ∧
     loadLE64 a (x+24) 8 = loadLE64 b (y+24) 8 ∧
     loadLE64 a (x+32) 8 = loadLE64 b (y+32) 8 ∧
     loadLE64 a (x+40) 8 = loadLE64 b (y+40) 8) ↔
      a.extract x (x+48) = b.extract y (y+48) := by
  rw [← words_iff_bytes a b x y 6 hx hy]
  simp only [Nat.forall_lt_succ_left, Nat.not_lt_zero, false_implies, forall_const, and_true]

/-- Both ends of the first scratch frame translate, and a word ending
at the very end of the ABI input is still within the writable region. -/
theorem vault_translation_endpoints :
    let mem := vaultMem (zeroBytes 31280) (zeroBytes 4096)
    (sx16 31272).toNat = 31272 ∧
    mem.translate {} (inputRegionStart + sx16 31272) 8 true = some ⟨.input 0, 31272⟩ ∧
    mem.translate {} (stackRegionStart + 4096 + sx16 61440) 8 false = some ⟨.stack, 0⟩ ∧
    mem.translate {} (stackRegionStart + 4096 + sx16 65528) 8 true = some ⟨.stack, 4088⟩ := by
  exact ⟨sx16_nonnegative _ (by decide),
    vault_translate _ _ _ _ (by decide) (by simp [zeroBytes, ByteArray.size]),
    vault_stack_translate _ _ _ _ (by decide) (by decide) (by simp [zeroBytes, ByteArray.size]),
    vault_stack_translate _ _ _ _ (by decide) (by decide) (by simp [zeroBytes, ByteArray.size])⟩

section

local notation "beforeWrite" => (storeLE64 (zeroBytes 64) 24 0 8)
local notation "afterWrite" => (storeLE64 beforeWrite 56 0x8000000000000000 8)

private theorem before_size : (beforeWrite).size = 64 := by
  rw [size_storeLE64]
  simp [zeroBytes, ByteArray.size]

private theorem after_size : (afterWrite).size = 64 := by
  rw [size_storeLE64, before_size]

/-- The high byte of the last limb distinguishes two 32-byte fields,
while both the 48-byte prefix and the byte immediately before the store survive. -/
theorem vault_byte_witness :
    (afterWrite).extract 0 32 ≠ (afterWrite).extract 32 64 ∧
    (afterWrite).extract 0 48 = (beforeWrite).extract 0 48 ∧
    (afterWrite).extract 16 56 = (beforeWrite).extract 16 56 ∧
    (afterWrite).get! 55 = (beforeWrite).get! 55 := by
  refine ⟨?_, ?_, ?_, get_storeLE_other beforeWrite 56 _ 8 55 (.inl (by decide))⟩
  · intro e
    have last := ((words4_iff_bytes32 afterWrite 0 32
      (by rw [after_size]; decide) (by rw [after_size]; decide)).mpr e).2.2.2
    change loadLE64 afterWrite 24 8 = loadLE64 afterWrite 56 8 at last
    have hi : loadLE64 (afterWrite) 56 8 = 0x8000000000000000 :=
      loadLE64_storeLE64_same beforeWrite 56 _ (by rw [before_size]; decide)
    rw [hi, loadLE64_storeLE64_other beforeWrite 56 24 _ (.inr (by decide)),
      loadLE64_storeLE64_same _ 24 _ (by simp [zeroBytes, ByteArray.size])] at last
    contradiction
  · apply (words6_iff_bytes48 afterWrite beforeWrite 0 0
      (by rw [after_size]; decide) (by rw [before_size]; decide)).mp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact loadLE64_storeLE64_other _ _ _ _ (by decide)
  · apply (words_iff_bytes afterWrite beforeWrite 16 16 5
      (by rw [after_size]; decide) (by rw [before_size]; decide)).mp
    intro i hi
    exact loadLE64_storeLE64_other beforeWrite 56 _ _ (by omega)

end

end Aurora.Target.ChainPackage
end
