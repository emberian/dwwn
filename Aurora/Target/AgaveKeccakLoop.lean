module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveKeccakRound

/-! Metered execution of all 24 Keccak-f rounds. Every taken branch
refetches the same encoded body from its original position. The final branch
falls through to the following instruction with the caller's CU reserve. -/

set_option autoImplicit false
public section

namespace Aurora.Target.ChainPackage.KeccakF
open Aurora.Prelude Aurora.Mounts.SvmMount Aurora.Target.SbpfV3 Aurora.Lift KeccakSchedule

private def jump : SbpfInsn :=
  .jneImm .r5 192 (UInt16.ofNat (65536 - (roundBody.length + 1)))

private theorem target (pc : Nat) :
    UInt64.ofNat (svmJumpTarget (UInt64.ofNat (pc + roundBody.length)).toNat
      (UInt16.ofNat (65536 - (roundBody.length + 1)))) = UInt64.ofNat pc := by
  rw [layout.2.1, svmJumpTarget, UInt64.ofNat_toNat, UInt64.ofNat_toNat,
    UInt64.ofNat_add, UInt64.add_assoc, UInt64.add_assoc,
    show UInt64.ofNat 497 + (sx16 (UInt16.ofNat (65536 - (497 + 1))) + 1) = 0 by decide,
    UInt64.add_zero]

private theorem jump_back (words : Array UInt64) (pc cu : Nat) (b s : ByteArray) (r : Regs)
    (hr : r 5 ≠ 192)
    (hp : pc + roundBody.length < 2^64)
    (he : words[pc + roundBody.length]? = some (encodeInsnWord jump)) :
    svmV3Machine.step (vaultState words (pc + roundBody.length) (cu+1) r b s) =
      .next (vaultState words pc cu r b s) := by
  change svmV3RefStep _ = _
  rw [VaultPredicate.step_encoded _ jump rfl]
  · have neq : (r 5 != (192 : UInt64)) = true := bne_iff_ne.mpr hr
    simp only [jump, VaultPredicate.decoded, svmV3RefExec, vaultState, Nat.succ_sub_one,
      Nat.succ_le_succ_iff, Nat.zero_le, decide_true, ↓reduceIte, SvmOperand.evalSx,
      svmCondEval, svmCondEval64, show SbpfReg.r5.mounted = 5 by rfl,
      show sx32 192 = 192 by decide, neq, target]
  · change words[(UInt64.ofNat (pc + roundBody.length)).toNat]? = _
    rw [UInt64.toNat_ofNat_of_lt' hp, he]

private theorem jump_exit (b s : ByteArray) (r : Regs) (hr : r 5 = 192) :
    Executes [jump] 1 1 b r s r s := by
  apply Executes.one
  intro words pc cu
  rw [svmV3RefStepAt, VaultPredicate.decoded_eq, jump, VaultPredicate.decoded]
  simp only [svmV3RefExec, vaultState, Nat.succ_sub_one, Nat.succ_le_succ_iff,
    Nat.zero_le, decide_true, ↓reduceIte, SvmOperand.evalSx, svmCondEval, svmCondEval64,
    show SbpfReg.r5.mounted = 5 by rfl, hr, show sx32 192 = 192 by decide,
    show ((192 : UInt64) != 192) = false by decide, Bool.false_eq_true, UInt64.ofNat_add]
  rfl

/-- The two blocks share their program counter on a taken back edge.
Their spans overlap exactly, and their instruction counts add. -/
private theorem reenter (b s t y : ByteArray) (r u v : Regs) (n : Nat)
    (body : Executes roundBody 497 497 b r s u t)
    (hr : u 5 ≠ 192)
    (rest : Executes (roundBody ++ [jump]) n n b u t v y) :
    Executes (roundBody ++ [jump]) (498 + n) (498 + n) b r s v y := by
  intro words pc cu hp he
  have room : pc + roundBody.length < 2^64 := by
    rw [List.length_append, List.length_cons, List.length_nil] at hp
    omega
  have bodyAt : EncodedAt words pc roundBody := by
    intro j i hj
    have lt : j < roundBody.length := (List.getElem?_eq_some_iff.mp hj).choose
    exact he j i (by rw [List.getElem?_append_left lt, hj])
  have jumpAt : words[pc + roundBody.length]? = some (encodeInsnWord jump) := by
    apply he
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  have go := body words pc (cu+n+1) (Nat.le_of_lt room) bodyAt
  have re := jump_back words pc (cu+n) b t u hr room jumpAt
  have after := rest words pc cu hp he
  rw [show 498+n = 497+(n+1) by omega, show cu + (497+(n+1)) = cu+n+1+497 by omega]
  refine Executes.concat go ?_
  rw [runMachineSteps, re]
  exact after

private theorem remaining {i : Nat} {c : UInt64} {cs : List UInt64}
    (e : roundConstants.drop i = c :: cs) :
    i < 24 ∧ roundConstants.getD i 0 = c ∧ i + 1 + cs.length = 24 ∧
    roundConstants.drop (i+1) = cs := by
  have len := congrArg List.length e
  rw [List.length_drop, List.length_cons, show roundConstants.length = 24 by rfl] at len
  refine ⟨by omega, ?_, by omega, ?_⟩
  · rw [List.getD_eq_getElem?_getD, ← List.head?_drop, e]
    rfl
  · rw [← List.drop_drop, e]
    rfl

private theorem run_rounds (b s : ByteArray) (r : Regs) (a : KState) (i : Nat)
    (cs : List UInt64) (hs : s.size = 4096) (hf : r 10 = stackRegionStart + 4096)
    (ha : holds s a) (ht : table s) (hr : r 5 = UInt64.ofNat (8*i))
    (schedule : roundConstants.drop i = cs) (nonempty : cs ≠ []) :
    ∃ u t, Executes (roundBody ++ [jump]) (cs.length * 498) (cs.length * 498) b r s u t ∧
      Saves 6 r u ∧ t.size = 4096 ∧ Keeps 55 s t ∧ u 5 = 192 ∧
      holds t (cs.foldl roundS a) := by
  induction cs generalizing s r a i with
  | nil => contradiction
  | cons c cs ih =>
    obtain ⟨hi, hc, len, more⟩ := remaining schedule
    obtain ⟨u, t, exec, saved, size, keep, count, result⟩ :=
      round_exec b s r a i hs hf ha ht hi hr
    rw [hc] at result
    rw [List.foldl_cons, List.length_cons, Nat.succ_mul, Nat.add_comm _ 498]
    by_cases empty : cs = []
    · rw [empty] at len ⊢
      have last : i + 1 = 24 := len
      rw [last] at count
      exact ⟨u, t, exec.append (jump_exit b t u count), saved, size, keep, count, result⟩
    · have earlier : i + 1 < 24 := by
        have pos := List.length_pos_iff.mpr empty
        omega
      have branch : u 5 ≠ 192 := by
        rw [count]
        intro eq
        have he := congrArg UInt64.toNat eq
        rw [UInt64.toNat_ofNat_of_lt' (by change 8*(i+1) < 2^64; omega)] at he
        change 8*(i+1) = 192 at he
        omega
      have hf' : u 10 = stackRegionStart + 4096 := (saved 10 (by decide)).trans hf
      have ht' : table t := fun j hj => (keep (55+j) (Nat.le_add_right _ _)).trans (ht j hj)
      obtain ⟨v, y, exec', saved', size', keep', count', result'⟩ :=
        ih t u (roundS a c) (i+1) size hf' result ht' count more empty
      exact ⟨v, y, reenter _ _ _ _ _ _ _ _ exec branch exec',
        fun j hj => (saved' j hj).trans (saved j hj), size',
        fun j hj => (keep' j hj).trans (keep j hj), count', result'⟩

/-- Execute the counted body with an installed table. The table itself
survives and can serve the next absorb block. -/
theorem loop_exec (b s : ByteArray) (r : Regs) (a : KState)
    (hs : s.size = 4096) (hf : r 10 = stackRegionStart + 4096)
    (ha : holds s a) (ht : table s) :
    ∃ u t, Executes keccakFLoop 11953 11953 b r s u t ∧ Saves 6 r u ∧ t.size = 4096 ∧
      Keeps 55 s t ∧ u 5 = 192 ∧ holds t (keccakF1600 a) ∧ table t := by
  let start := setRegFn r 5 0
  have init : Executes [.mov32Imm .r5 0] 1 1 b r s start s := Executes.mov32 b s r .r5 0
  obtain ⟨u, t, exec, saved, size, keep, count, result⟩ :=
    run_rounds b s start a 0 roundConstants hs hf ha ht rfl rfl (by decide)
  rw [roundConstants_eq] at result
  rw [show roundConstants.length = 24 by rfl] at exec
  have total : 1 + 24 * 498 = 11953 := by decide
  have go := init.append exec
  rw [total] at go
  refine ⟨u, t, go, ?_, size, keep, count, result, ?_⟩
  · intro j hj
    have hj' : j ≠ 5 := by intro eq; rw [eq] at hj; exact absurd hj (by decide)
    rw [saved j hj]
    simp only [start, setRegFn, decide_eq_true_eq, hj', ↓reduceIte]
  · exact fun j hj => (keep (55+j) (Nat.le_add_right _ _)).trans (ht j hj)

/-- The exact executable permutation in any enclosing image. The input
region is unchanged, scratch is confined to words 0..78, and the machine
falls through with every lane equal to the scalar permutation. -/
theorem keccakFCode_exec (b s : ByteArray) (r : Regs) (a : KState)
    (hs : s.size = 4096) (hf : r 10 = stackRegionStart + 4096) (ha : holds s a) :
    ∃ u t, Executes keccakFCode keccakFCu keccakFCu b r s u t ∧ Saves 6 r u ∧
      t.size = 4096 ∧ Keeps 79 s t ∧ holds t (keccakF1600 a) ∧ table t := by
  obtain ⟨u, t, init, saved, size, keep, input, consts⟩ := setup_exec b s r a hs hf ha
  obtain ⟨v, y, exec, saved', size', keep', _, result, consts'⟩ :=
    loop_exec b t u a size ((saved 10 (by decide)).trans hf) input consts
  rw [layout.2.2.2]
  exact ⟨v, y, init.append exec, fun j hj => (saved' j hj).trans (saved j hj), size',
    fun j hj => (keep' j (Nat.le_trans (by decide : 55 ≤ 79) hj)).trans (keep j hj),
    result, consts'⟩

private theorem load_zero (i n : Nat) (fit : i+n ≤ 4096) : loadLE (zeroBytes 4096) i n = 0 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have h : i < (Array.replicate 4096 (0 : UInt8)).size := by rw [Array.size_replicate]; omega
    have z : (zeroBytes 4096).get! i = 0 := by
      change (Array.replicate 4096 (0 : UInt8))[i]! = 0
      rw [getElem!_pos (Array.replicate 4096 (0 : UInt8)) i h]
      exact Array.getElem_replicate ..
    rw [loadLE, z, ih _ (by omega)]
    rfl

theorem zero_frame : holds (zeroBytes 4096) zeroKState := by
  intro i hi
  rw [rd, loadLE64, load_zero _ _ (by omega)]
  have h : lanes zeroKState = List.replicate 25 0 := rfl
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  simp [hi]

/-- The first invocation on a zeroed frame also installs all constants
for subsequent absorb and squeeze calls. -/
theorem first_permutation :
    let r : Regs := fun j => if j = 10 then stackRegionStart + 4096 else 0
    let s := zeroBytes 4096
    ∃ u t, Executes keccakFCode 12017 12017 ByteArray.empty r s u t ∧
      Saves 6 r u ∧ t.size = 4096 ∧ Keeps 79 s t ∧
      holds t (keccakF1600 zeroKState) ∧ table t ∧ holdsAt 0 t (keccakF1600 zeroKState) := by
  intro r s
  obtain ⟨u, t, exec, saved, size, keep, result, consts⟩ :=
    keccakFCode_exec .empty s r zeroKState Array.size_replicate rfl zero_frame
  rw [layout.2.2.2] at exec
  refine ⟨u, t, exec, saved, size, keep, result, consts, ?_⟩
  intro i hi
  rw [Nat.zero_add]
  exact result i hi

end Aurora.Target.ChainPackage.KeccakF
end
