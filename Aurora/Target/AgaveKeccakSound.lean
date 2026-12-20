module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveKeccakF
public import Aurora.Target.AgaveBlock

/-! Instruction-level facts about the permutation used by both APRF profiles.
The rotation proof explicitly accounts for the VM masking its shift amounts.
The loop closes with a two's-complement instruction displacement. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Prelude Aurora.Mounts.SvmMount Aurora.Target.SbpfV3

namespace KeccakF

theorem layout : setup.length = 64 ∧ roundBody.length = 497 ∧ keccakFCode.length = 563 ∧
    keccakFCu = 12017 := by
  have setupLen : setup.length = 64 := by decide +kernel
  have bodyLen : roundBody.length = 497 := by decide +kernel
  simp only [keccakFCode, keccakFLoop, keccakFCu, List.length_append, List.length_cons,
    List.length_nil, bodyLen, setupLen]
  decide

/-- The two shifted parts are disjoint, so XOR is exactly the target OR. -/
private theorem rotated (a : UInt64) (n : UInt32) (lo : 0 < n.toNat) (hi : n.toNat < 64) :
    (a <<< (n.toUInt64 % 64)) ^^^ (a >>> ((64-n).toUInt64 % 64)) =
      rotl64 a n.toUInt64 (64-n).toUInt64 := by
  have h1 : n.toUInt64.toNat % 64 = n.toNat := Nat.mod_eq_of_lt hi
  have h2 : (64-n).toUInt64.toNat % 64 = 64 - n.toNat := by
    rw [UInt32.toNat_toUInt64, UInt32.toNat_sub]
    change ((2^32 - n.toNat + 64) % 2^32) % 64 = _
    omega
  have mod (n : UInt64) : (n % 64).toNat % 64 = n.toNat % 64 := by
    rw [UInt64.toNat_mod]
    exact Nat.mod_mod _ _
  apply UInt64.eq_of_toBitVec_eq
  change (a.toBitVec <<< ((n.toUInt64 % 64).toNat % 64)) ^^^
    (a.toBitVec >>> (((64-n).toUInt64 % 64).toNat % 64)) =
      (a.toBitVec <<< (n.toUInt64.toNat % 64)) |||
      (a.toBitVec >>> ((64-n).toUInt64.toNat % 64))
  rw [mod, mod, h1, h2]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, hi', decide_true, Bool.true_and]
  by_cases h : i < n.toNat
  · simp [h]
  · have he := BitVec.getLsbD_of_ge a.toBitVec (64 - n.toNat + i) (by omega)
    simp [he]

variable (b s : ByteArray) (r : Regs)

theorem rotate_executes (n : UInt32) (hi : n.toNat < 64) :
    ∃ t, Executes (rotate n) (rotate n).length (rotate n).length b r s t s ∧
      t 0 = (if n = 0 then r 0 else rotl64 (r 0) n.toUInt64 (64-n).toUInt64) ∧
      ∀ j : SvmReg, 2 < j.val → t j = r j := by
  by_cases h : n = 0
  · subst n
    exact ⟨r, Executes.nil, rfl, fun _ _ => rfl⟩
  rw [rotate, ite_eq_right (show ¬ (n == 0) = true from fun he => h (eq_of_beq he)), ite_eq_right h]
  have left (q : Regs) : Executes [.lsh64 .r0 .r2] 1 1 b q s
      (setRegFn q 0 (q 0 <<< (q 2 % 64))) s := Executes.alu _ _ _ _ .w64 .lsh 0 (.reg 2) _ rfl rfl
  have right (q : Regs) : Executes [.rsh64 .r1 .r2] 1 1 b q s
      (setRegFn q 1 (q 1 >>> (q 2 % 64))) s := Executes.alu _ _ _ _ .w64 .rsh 1 (.reg 2) _ rfl rfl
  have xor (q : Regs) : Executes [.xor64 .r0 .r1] 1 1 b q s
      (setRegFn q 0 (q 0 ^^^ q 1)) s := Executes.alu _ _ _ _ .w64 .xor 0 (.reg 1) _ rfl rfl
  have p := (Executes.mov b s r .r1 .r0).append (Executes.mov32 _ _ _ .r2 n)
  have q := (p.append (left _)).append (Executes.mov32 _ _ _ .r2 (64-n))
  have u := (q.append (right _)).append (xor _)
  have pos : 0 < n.toNat := Nat.pos_of_ne_zero (fun eq => h (UInt32.toNat.inj eq))
  refine ⟨_,u,rotated (r 0) n pos hi, ?_⟩
  intro j hj
  have ne0 : j ≠ 0 := by intro eq; rw [eq] at hj; exact absurd hj (by decide)
  have ne1 : j ≠ 1 := by intro eq; rw [eq] at hj; exact absurd hj (by decide)
  have ne2 : j ≠ 2 := by intro eq; rw [eq] at hj; exact absurd hj (by decide)
  simp only [setRegFn, show SbpfReg.r1.mounted = 1 by rfl, show SbpfReg.r2.mounted = 2 by rfl,
    decide_eq_true_eq, ne0, ne1, ne2, ↓reduceIte]

@[expose] def rd (s : ByteArray) (i : Nat) := loadLE64 s (8*i) 8
@[expose] def wr (s : ByteArray) (i : Nat) (v : UInt64) := storeLE64 s (8*i) v 8
@[expose] def holds (s : ByteArray) (a : KState) : Prop :=
  ∀ i, i < 25 → rd s i = (KeccakSchedule.lanes a).getD i 0
@[expose] def holdsAt (start : Nat) (s : ByteArray) (a : KState) : Prop :=
  ∀ i, i < 25 → rd s (start+i) = (KeccakSchedule.lanes a).getD i 0
@[expose] def table (s : ByteArray) : Prop :=
  ∀ i, i < 24 → rd s (55+i) = KeccakSchedule.roundConstants.getD i 0
@[expose] def Saves (k : Nat) (r u : Regs) : Prop :=
  ∀ j : SvmReg, k ≤ j.val → u j = r j
@[expose] def Keeps (lo : Nat) (s t : ByteArray) : Prop :=
  ∀ i, lo ≤ i → rd t i = rd s i
@[expose] def parityOf (a : KState) (i : Nat) :=
  let w := (KeccakSchedule.lanes a).getD
  w i 0 ^^^ w (i+5) 0 ^^^ w (i+10) 0 ^^^ w (i+15) 0 ^^^ w (i+20) 0

@[expose] def iotaCode : List SbpfInsn :=
  [.mov64Reg .r1 .r10, .add64 .r1 .r5, .ldxdw .r1 .r1 (keccakFStack 55),
   loadLane .r0 0, .xor64 .r0 .r1, storeLane 0 .r0, .add64Imm .r5 8]

@[simp] theorem size_wr (s : ByteArray) (i : Nat) (v : UInt64) : (wr s i v).size = s.size :=
  size_storeLE64 ..

theorem read_wr (s : ByteArray) (i : Nat) (v : UInt64) (hs : s.size = 4096) (hi : i < 512) :
    rd (wr s i v) i = v :=
  loadLE64_storeLE64_same _ _ _ (by omega)

theorem read_other (s : ByteArray) (i j : Nat) (v : UInt64) (h : i ≠ j) :
    rd (wr s i v) j = rd s j :=
  loadLE64_storeLE64_other _ _ _ _ (by omega)

theorem load_exec (b s : ByteArray) (r : Regs) (d : SbpfReg) (i : Nat)
    (hs : s.size = 4096) (hf : r 10 = stackRegionStart+4096) (hi : i < 512) :
    Executes [loadLane d i] 1 1 b r s (setRegFn r d.mounted (rd s i)) s := by
  have ho : (keccakFStack i).toNat = 61440 + 8*i := by
    rw [keccakFStack, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have tr := vault_stack_translate b s (keccakFStack i) false (by omega) (by omega) (by omega)
  rw [show (keccakFStack i).toNat - 61440 = 8*i by omega] at tr
  refine Executes.load _ _ _ d .r10 _ ⟨.stack,8*i⟩ ?_
  change (vaultMem b s).translate {} (r 10 + sx16 (keccakFStack i)) 8 false = _
  rw [hf, tr]

theorem store_exec (b s : ByteArray) (r : Regs) (i : Nat) (src : SbpfReg)
    (hs : s.size = 4096) (hf : r 10 = stackRegionStart+4096) (hi : i < 512) :
    Executes [storeLane i src] 1 1 b r s r (wr s i (r src.mounted)) := by
  have h := Executes.stackStore b s r src (4096 - 8*i) hs hf (by omega) (by omega)
  have he : SbpfHash.frame (4096 - 8*i) = keccakFStack i := by
    rw [← UInt16.toNat_inj, SbpfHash.frame, UInt16.toNat_sub, keccakFStack,
      UInt16.toNat_ofNat', UInt16.toNat_ofNat']
    change (65536 - (4096 - 8*i) % 65536 + 0) % 65536 = _
    omega
  rw [he, show 4096 - (4096 - 8*i) = 8*i by omega] at h
  exact h

end KeccakF
end Aurora.Target.ChainPackage
end
