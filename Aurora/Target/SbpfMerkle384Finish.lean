module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.SbpfMerkle384
public import Aurora.Target.AgaveCursorProof
public import Aurora.Target.AgaveKeccakSound

/-! Exit on the first unequal limb of the recovered Merkle root. The
successful comparison skips both rejection instructions and enters the
remaining limb comparisons. Every exit preserves the input region. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Target.SbpfV3 Aurora.Mounts.SvmMount Aurora.Prelude

namespace SbpfSteiner
open KeccakF
variable {b s : ByteArray} {r : Regs} {tail : List SbpfInsn} {out : UInt64 × ByteArray}

/-- JEQ +2 skips both MOV32 and EXIT, charging only the comparison. -/
theorem requireEq_exec (d : SbpfReg) (v : UInt32) (h : r d.mounted = sx32 v) :
    Executes (SbpfShell.requireEq d v) 1 1 b r s r s := by
  apply Executes.single
  intro t pc cu
  rw [svmV3RefStepAt, VaultPredicate.decoded_eq, VaultPredicate.decoded]
  have target : UInt64.ofNat (svmJumpTarget (UInt64.ofNat pc).toNat 2) = UInt64.ofNat (pc+3) := by
    rw [svmJumpTarget, UInt64.ofNat_toNat, UInt64.ofNat_toNat, show sx16 2 = 2 by rfl,
      UInt64.add_assoc, UInt64.ofNat_add]
    rfl
  change svmV3RefExec _ (.jmp .w64 .eq d.mounted (.imm v) 2) = .next (vaultState t (pc+3) cu r b s)
  simp only [svmV3RefExec, vaultState, Nat.succ_sub_one, Nat.succ_le_succ_iff, Nat.zero_le,
    decide_true, ↓reduceIte, h, SvmOperand.evalSx, svmCondEval, svmCondEval64,
    beq_self_eq_true, target]

private theorem fails (h : r 1 ≠ 0) :
    Returns (SbpfShell.requireEq .r1 0 ++ tail) r b s (1,b) := by
  refine returns_step (r' := r) (b' := b) (stack' := s) ?_ ?_
  · intro t pc cu
    rw [svmV3RefStepAt, VaultPredicate.decoded_eq, VaultPredicate.decoded]
    change svmV3RefExec _ (.jmp .w64 .eq 1 (.imm 0) 2) = _
    simp only [svmV3RefExec, vaultState, Nat.succ_sub_one, Nat.succ_le_succ_iff,
      Nat.zero_le, decide_true, ↓reduceIte, SvmOperand.evalSx, svmCondEval, svmCondEval64,
      show sx32 0 = 0 by rfl, beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, UInt64.ofNat_add]
    rfl
  · exact (Executes.mov32 _ _ _ .r0 1).thenReturns (Nat.le_refl _) returns_exit

/-- One comparison works for every expected UInt64 and arbitrary code after
the guard. A failed comparison never enters that code. -/
private theorem compare (n : Nat) (v : UInt64)
    (hs : s.size = 4096) (hf : r 10 = stackRegionStart+4096) (hn : n < 6)
    (pass : ∀ u : Regs, u 10 = stackRegionStart+4096 → rd s (79+n) = v → Returns tail u b s out)
    (fail : rd s (79+n) ≠ v → out = (1,b)) :
    Returns (.ldxdw .r1 .r10 (slot 0 + UInt16.ofNat (8*n)) :: (SbpfShell.requireWord v ++ tail))
      r b s out := by
  have off : slot 0 + UInt16.ofNat (8*n) = keccakFStack (79+n) := by
    rw [slot, keccakFStack, keccakFStack, ← UInt16.ofNat_add]
    congr 1
    omega
  rw [off]
  have ld := load_exec b s r .r1 (79+n) hs hf (by omega)
  obtain ⟨u,c,hv,keep⟩ := Executes.imm64 b s (setRegFn r 1 (rd s (79+n))) .r3 .r4 v (by decide)
  have xe : Executes [.xor64 .r1 .r3] 1 1 b u s
      (setRegFn u 1 (u 1 ^^^ u 3)) s := Executes.alu _ _ _ _ .w64 .xor 1 (.reg 3) _ rfl rfl
  let w := setRegFn u 1 (u 1 ^^^ u 3)
  have hw : w 1 = 0 ↔ rd s (79+n) = v := by
    change u 1 ^^^ u 3 = 0 ↔ _
    rw [UInt64.xor_eq_zero_iff, keep 1 (by decide) (by decide), show u 3 = v from hv]
    rfl
  have hf' : w 10 = stackRegionStart+4096 :=
    (keep 10 (by decide) (by decide)).trans hf
  refine ld.thenReturns (tail := SbpfShell.requireWord v ++ tail) (Nat.le_refl _) ?_
  rw [SbpfShell.requireWord, List.append_assoc, List.append_assoc]
  refine c.thenReturns (Nat.le_refl 5) (xe.thenReturns (Nat.le_refl _) ?_)
  by_cases eq : rd s (79+n) = v
  · exact (requireEq_exec .r1 0 (r := w) (hw.mpr eq)).thenReturns (by decide) (pass w hf' eq)
  · rw [fail eq]
    exact fails (fun e => eq (hw.mp e))

private theorem compareList (b s : ByteArray) (r : Regs) (n : Nat) (xs ys : List UInt64)
    (hs : s.size = 4096) (hf : r 10 = stackRegionStart+4096)
    (len : xs.length = ys.length) (bound : n + xs.length ≤ 6)
    (ha : ∀ i, i < ys.length → rd s (79+(n+i)) = ys.getD i 0) :
    Returns ((xs.zipIdx n).flatMap (fun (w,i) =>
      .ldxdw .r1 .r10 (slot 0 + UInt16.ofNat (8*i)) :: SbpfShell.requireWord w) ++
        [.mov32Imm .r0 0, .exit]) r b s (if ys = xs then 0 else 1, b) := by
  induction xs generalizing ys r n with
  | nil =>
    cases ys with
    | nil => exact (Executes.mov32 _ _ _ .r0 0).thenReturns (Nat.le_refl _) returns_exit
    | cons => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [List.length_cons] at len bound ha
      rw [List.zipIdx_cons, List.flatMap_cons, List.cons_append, List.cons_append, List.append_assoc]
      have readY : rd s (79+n) = y := ha 0 (Nat.succ_pos _)
      refine compare n x hs hf (by omega) ?_ ?_
      · intro u h10 hx
        have eq := readY.symm.trans hx
        simp only [List.cons.injEq, eq, true_and]
        apply ih u (n+1) ys h10 (by omega) (by omega)
        intro i hi
        rw [Nat.add_assoc n, Nat.add_comm 1]
        exact ha (i+1) (Nat.succ_lt_succ hi)
      · intro hx
        have ne : y :: ys ≠ x :: xs := fun e => hx (readY.trans (List.cons.inj e).1)
        rw [ite_eq_right ne]

/-- Full-width terminal decision for a recovered six-limb digest. The
metered machine reports success exactly for the pinned root. -/
theorem checkRoot_returns (b s : ByteArray) (r : Regs) (root actual : Digest384)
    (hs : s.size = 4096) (hf : r 10 = stackRegionStart + 4096)
    (ha : ∀ i, i < 6 → rd s (79+i) = (SteinerSchedule.six actual).getD i 0) :
    Returns (checkRoot root ++ [.mov32Imm .r0 0, .exit]) r b s
      (if actual = root then 0 else 1, b) := by
  have he : SteinerSchedule.six actual = SteinerSchedule.six root ↔ actual = root := by
    cases actual; cases root
    simp only [SteinerSchedule.six, List.cons.injEq, Digest384.mk.injEq, and_true]
  simp only [← he]
  exact compareList b s r 0 (SteinerSchedule.six root) (SteinerSchedule.six actual)
    hs hf rfl (Nat.le_refl 6) (by intro i hi; rw [Nat.zero_add]; exact ha i hi)

/-- Regression for truncating an expected limb to its low half. With
bit 383 set the last comparison must pass the first check and reject the
second, even though the low 32 bits of both expected limbs coincide. -/
theorem checkRoot_high_bit :
    let r : Regs := fun j => if j = 10 then stackRegionStart + 4096 else 0
    let s := wr (zeroBytes 4096) 84 0x8000000000000000
    let good : Digest384 := ⟨rd s 79, rd s 80, rd s 81, rd s 82, rd s 83, 0x8000000000000000⟩
    let post : List SbpfInsn := [.mov32Imm .r0 0, .exit]
    Returns (checkRoot good ++ post) r .empty s (0,.empty) ∧
    Returns (checkRoot {good with w5 := 0} ++ post) r .empty s (1,.empty) := by
  intro r s good post
  have hs : s.size = 4096 := (size_wr ..).trans Array.size_replicate
  have top : rd s 84 = 0x8000000000000000 :=
    read_wr _ _ _ Array.size_replicate (by decide)
  have words : ∀ i, i < 6 → rd s (79+i) = (SteinerSchedule.six good).getD i 0 := by
    intro i hi
    match i with
    | 0 | 1 | 2 | 3 | 4 => rfl
    | 5 => exact top
    | _ + 6 => omega
  have ok := checkRoot_returns .empty s r good good hs rfl words
  rw [ite_eq_left (Eq.refl good)] at ok
  have bad := checkRoot_returns .empty s r {good with w5 := 0} good hs rfl words
  have ne : good ≠ {good with w5 := 0} :=
    fun e => (show (0x8000000000000000 : UInt64) ≠ 0 by decide) (congrArg Digest384.w5 e)
  rw [ite_eq_right ne] at bad
  exact ⟨ok,bad⟩

end SbpfSteiner
end Aurora.Target.ChainPackage
end
