module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.Rv64SailMount.PageTablesAndExec

/-! # The aligned doubleword interface of Sail's byte-addressed memory -/

set_option autoImplicit false

@[expose] public section
namespace Aurora.Mounts.Rv64SailMount

open Aul4

/-- An aligned doubleword address whose eight bytes do not wrap. -/
def Cell (a : Nat) : Prop := a % 8 = 0 ∧ a + 7 < 2^64

theorem cell_of_aligned (a : Rv64Word) (h : a.toNat % 8 = 0) : Cell a.toNat :=
  ⟨h, by have := a.isLt; omega⟩

private theorem bytes_of_cell (a i : Nat) (ha : Cell a) (hi : i < 8) :
    physBase (a+i) = a ∧ (a+i) % 8 = i := by
  obtain ⟨hal, hsize⟩ := ha
  unfold physBase
  rw [Nat.mod_eq_of_lt (show a + i < 2^64 by omega)]
  omega

private theorem read_bits (m : PhysMem) (a : Nat) (ha : Cell a)
    (n i j : Nat) (hn : i + n = 8) (hj : j < 8*n) :
    (readPhysBytes m (a+i) n).getLsbD j = (m a).toBitVec.getLsbD (8*i+j) := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    obtain ⟨hb, ho⟩ := bytes_of_cell a i ha (by omega)
    rw [readPhysBytes, hb, ho, Nat.add_assoc]
    have hj' : j < 64 := by omega
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', hj', decide_true, Bool.true_and]
    by_cases h : j < 8
    · simp only [h, decide_true, Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false]
    · simp only [h, decide_false, Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or]
      rw [ih (i+1) (j-8) (by omega) (by omega), show 8*(i+1)+(j-8) = 8*i+j by omega]

theorem load_cell (m : PhysMem) (a : Nat) (ha : Cell a) :
    loadSubwordPhys .ld m a = (m a).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h := read_bits m a ha 8 0 j rfl hj
  rw [Nat.mul_zero, Nat.zero_add, Nat.add_zero] at h
  rw [loadSubwordPhys, Rv64LOp.bytes]
  exact h

private theorem mask_bit (j : Nat) (hj : j < 64) :
    (0xff#64).getLsbD j = decide (j < 8) := by
  change ((BitVec.allOnes 8).setWidth 64).getLsbD j = _
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, decide_eq_true hj, Bool.true_and]

private theorem store_bits (a : Nat) (ha : Cell a) (n i : Nat) (hn : i + n = 8)
    (m : PhysMem) (x : Rv64Word) (j : Nat) (hj : j < 64) :
    (writePhysBytes m (a+i) x n a).toBitVec.getLsbD j =
      if j < 8*i then (m a).toBitVec.getLsbD j else x.getLsbD (j-8*i) := by
  induction n generalizing i m x with
  | zero =>
    rw [writePhysBytes, ite_eq_left (by omega)]
  | succ n ih =>
    obtain ⟨hb, ho⟩ := bytes_of_cell a i ha (by omega)
    rw [writePhysBytes, hb, ho, Nat.add_assoc, ih (i+1) (by omega)]
    by_cases h : j < 8*(i+1)
    · rw [ite_eq_left h]
      have hm : j - 8*i < 8 := by omega
      simp only [writeMem, ↓reduceIte, UInt64.toBitVec_ofBitVec, BitVec.getLsbD_or,
        BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, hj, decide_true,
        Bool.true_and, mask_bit _ (by omega : j - 8*i < 64), hm]
      by_cases hl : j < 8*i <;> simp [hl]
    · rw [ite_eq_right h, ite_eq_right (by omega), BitVec.getLsbD_ushiftRight,
        show 8+(j-8*(i+1)) = j-8*i by omega]

private theorem store_other (a : Nat) (ha : Cell a) (n i : Nat) (hn : i + n = 8)
    (m : PhysMem) (x : Rv64Word) (b : Nat) (hb : b ≠ a) :
    writePhysBytes m (a+i) x n b = m b := by
  induction n generalizing i m x with
  | zero => rfl
  | succ n ih =>
    rw [writePhysBytes, (bytes_of_cell a i ha (by omega)).1, Nat.add_assoc,
      ih (i+1) (by omega), writeMem, ite_eq_right hb]

theorem store_cell (m : PhysMem) (a : Nat) (ha : Cell a) (x : UInt64) :
    storeSubwordPhys .sd m a x.toBitVec = writeMem m a x := by
  funext b
  by_cases hb : b = a
  · subst b
    rw [writeMem, ite_eq_left rfl]
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    exact store_bits a ha 8 0 rfl m x.toBitVec j hj
  · rw [writeMem, ite_eq_right hb]
    exact store_other a ha 8 0 rfl m x.toBitVec b hb

end Aurora.Mounts.Rv64SailMount
end
