module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveWhir384
public import Aurora.Target.AgaveGf192Sound
import all Aurora.Target.AgaveGf192Sound
public import Aurora.Target.AgaveBytes
public import Aurora.Exec.WhirAlgebra

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage.Whir384
open Aurora.Target.SbpfV3 Aurora.Mounts.SvmMount Aurora.Exec.FieldsSoA
open GfKernel

private theorem same_field (s t : ByteArray) (o : UInt16)
    (ho : fieldBase o)
    (same : ∀ k, k < 24 → t.get! (o.toNat - 61440 + k) = s.get! (o.toNat - 61440 + k)) :
    readField t o = readField s o := by
  have eq := (words_iff_get! t s _ _ 3).mpr same
  obtain ⟨lo,hi,_⟩ := ho
  have p (k : UInt16) (hk : k.toNat ≤ 16) : (o+k).toNat-61440 = o.toNat-61440+k.toNat := by
    rw [UInt16.toNat_add]; omega
  have word (k : UInt16) (i : Nat) (hi : i < 3) (hk : k.toNat = 8*i) :
      GfKernel.read t (o+k) = GfKernel.read s (o+k) := by
    rw [GfKernel.read, GfKernel.read, p k (by omega), hk]
    exact eq i hi
  have a := word 0 0 (by decide) rfl
  rw [UInt16.add_zero] at a
  rw [readField, readField, a, word 8 1 (by decide) rfl, word 16 2 (by decide) rfl]

private theorem keepTmp (s : ByteArray) (o : UInt16) (v : GF192Word)
    (ho : fieldBase o)
    (sep : o.toNat + 24 ≤ (w tmp).toNat ∨ (w tmp).toNat + 24 ≤ o.toNat) :
    readField (writeField s (w tmp) v) o = readField s o := by
  refine same_field _ _ _ ho ?_
  intro k hk
  apply GfKernel.outside_field _ _ _ _ (by unfold fieldBase; decide)
  have lo := ho.1
  rw [show (w tmp).toNat = 64560 by decide] at sep ⊢
  omega

private theorem keepSpill (s : ByteArray) (r : Regs) (x y : GF192Word) (o : UInt16)
    (ho : fieldBase o) (lo : 62600 ≤ o.toNat) :
    readField (partials s r x y) o = readField s o := by
  refine same_field _ _ _ ho ?_
  intro k hk
  exact GfKernel.outside_partials _ _ _ _ _ (by omega)

private theorem highRegs (i : SvmReg) (hi : 6 ≤ i.val) : i ≠ 1 ∧ i ≠ 2 := by
  constructor <;> intro h <;> subst i <;> exact absurd hi (by decide)

/-- The three emitted blocks for a row interpolation run in the real
metered machine. Operands and the challenge can be any valid disjoint
field slots outside the interpolation temporary. The destination can
also alias the first operand, as in the final fold of each row. -/
theorem mix_mounted (d a b c : Nat) (r : Regs) (s : ByteArray)
    (base : r 10 = stackRegionStart+4096) (hs : 4096 ≤ s.size)
    (hd : fieldBase (w d)) (ha : fieldBase (w a)) (hb : fieldBase (w b)) (hc : fieldBase (w c))
    (lo : 62600 ≤ (w a).toNat)
    (ad : forwardSafe (w d) (w a)) (td : forwardSafe (w d) (w tmp))
    (ta : forwardSafe (w tmp) (w a)) (tb : forwardSafe (w tmp) (w b))
    (sepA : (w a).toNat+24 ≤ (w tmp).toNat ∨ (w tmp).toNat+24 ≤ (w a).toNat)
    (sepC : (w c).toNat+24 ≤ (w tmp).toNat ∨ (w tmp).toNat+24 ≤ (w c).toNat) :
    ∃ t, Block (mix d a b c) 4701 r s t
      (fun u => ∀ i : SvmReg, 6 ≤ i.val → u i = r i) ∧
      readField t (w d) = Aurora.Exec.Scaled.mix (readField s (w c))
        (readField s (w a)) (readField s (w b)) ∧ t.size = s.size := by
  let A := readField s (w a)
  let B := readField s (w b)
  let C := readField s (w c)
  let sum := gf192AddExec A B
  let s₁ := writeField s (w tmp) sum
  let s₂ := writeField (partials s₁ r sum C) (w tmp) (gf192MulExec sum C)
  let t := writeField s₂ (w d) (gf192AddExec A (gf192MulExec sum C))
  have ht : fieldBase (w tmp) := by unfold fieldBase; decide
  have len : s₁.size = s.size := writeField_size _ _ _
  have len' : s₂.size = s.size := by rw [show s₂ = _ from rfl, writeField_size, partials_size, len]
  have h₁ : 4096 ≤ s₁.size := by rw [len]; exact hs
  have h₂ : 4096 ≤ s₂.size := by rw [len']; exact hs
  have ca : readField s₂ (w a) = A := by
    rw [show s₂ = _ from rfl, keepTmp _ _ _ ha sepA, keepSpill _ _ _ _ _ ha lo]
    exact keepTmp _ _ _ ha sepA
  have prod : readField s₂ (w tmp) = gf192MulExec sum C :=
    readField_writeField _ _ _ (by rw [partials_size]; exact h₁) ht
  refine ⟨t, ?_, ?_, (writeField_size _ _ _).trans len'⟩
  · have add := gfAddCode_mounted (w tmp) _ _ r s base hs ht ha hb ta tb
    refine Block.append (m := 12) (Block.append (m := 4677) (z := s₂) add
      (Q := fun u => ∀ i : SvmReg, 6 ≤ i.val → u i = r i) ?_) ?_
    · intro u hu
      have saved (i : SvmReg) (hi : 6 ≤ i.val) : u i = r i := by
        exact hu i (highRegs i hi).1 (highRegs i hi).2
      have mul := multiply_runs _ _ _ u s₁ ((saved _ (by decide)).trans base) h₁ ht ht hc
      have same (a b : GF192Word) : partials s₁ u a b = partials s₁ r a b := by
        simp only [partials,save,saved 6 (by decide),saved 7 (by decide)]
      have e : readField s₁ (w tmp) = sum := readField_writeField _ _ _ hs ht
      have f : readField s₁ (w c) = C := keepTmp _ _ _ hc sepC
      dsimp only at mul
      rw [e,f,same] at mul
      intro buf text pc cu size atPc
      obtain ⟨z,hz,hkeep⟩ := mul buf text pc cu size atPc
      exact ⟨z,hz,fun i hi => (hkeep _ hi).trans (saved _ hi)⟩
    · intro u hu
      have add' := gfAddCode_mounted _ _ _ u s₂ ((hu 10 (by decide)).trans base) h₂ hd ha ht ad td
      rw [ca,prod] at add'
      intro buf text pc cu size atPc
      obtain ⟨z,hz,hkeep⟩ := add' buf text pc cu size atPc
      exact ⟨z,hz,fun i hi => (hkeep i (highRegs i hi).1 (highRegs i hi).2).trans (hu i hi)⟩
  · have comm : gf192MulExec sum C = gf192MulExec C sum := gf192RingModel.mul_comm _ _
    unfold t
    rw [readField_writeField _ _ _ h₂ hd, comm]
    rfl

/-- Every interpolation used in a single row of the verifier has an
admissible layout, including the final in-place update of u. -/
theorem row_mix_mounted (i d a b c : Nat) (hi : i < 4)
    (whereUsed :
      (d = u ∧ a = rows+12*i ∧ b = rows+12*i+3 ∧ c = r0Seed) ∨
      (d = v ∧ a = rows+12*i+6 ∧ b = rows+12*i+9 ∧ c = r0Seed) ∨
      (d = u ∧ a = u ∧ b = v ∧ c = r1Seed))
    (r : Regs) (s : ByteArray) (base : r 10 = stackRegionStart+4096) (hs : 4096 ≤ s.size) :
    ∃ t, Block (mix d a b c) 4701 r s t
      (fun u => ∀ i : SvmReg, 6 ≤ i.val → u i = r i) ∧
      readField t (w d) = Aurora.Exec.Scaled.mix (readField s (w c))
        (readField s (w a)) (readField s (w b)) ∧ t.size = s.size := by
  change (d = 204 ∧ a = 37+12*i ∧ b = 37+12*i+3 ∧ c = 144) ∨
      (d = 207 ∧ a = 37+12*i+6 ∧ b = 37+12*i+9 ∧ c = 144) ∨
      (d = 204 ∧ a = 204 ∧ b = 207 ∧ c = 150) at whereUsed
  have valid (j : Nat) (hj : j ≤ 207) : fieldBase (w j) := by
    unfold fieldBase
    rw [(w_signed j (by change j < 213; omega)).1]
    omega
  have off (j : Nat) (hj : j ≤ 207) : (w j).toNat = 62976 + 8*j :=
    (w_signed j (by change j < 213; omega)).1
  apply mix_mounted _ _ _ _ _ _ base hs
    (valid d (by omega)) (valid a (by omega)) (valid b (by omega)) (valid c (by omega))
  all_goals
    simp only [forwardSafe, off a (by omega), off b (by omega), off c (by omega),
      off d (by omega), show (w tmp).toNat = 64560 by decide]
    omega

end Aurora.Target.ChainPackage.Whir384
end
