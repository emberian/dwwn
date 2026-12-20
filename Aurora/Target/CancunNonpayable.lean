module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.JauneEvmMount.Push32

/-! Shared Cancun constructor and runtime prologue. A nonzero transfer reverts
before execution of the caller-supplied suffix. On zero value the suffix sees
the incoming world unchanged, at byte 9 and with exactly 19 gas spent. -/

set_option autoImplicit false
set_option maxRecDepth 4096
public section
namespace Aurora.Mounts.JauneEvmMount

/-- CALLVALUE, ISZERO, PUSH1 8, JUMPI, PUSH0, PUSH0, REVERT, JUMPDEST. -/
@[expose] def nonpayableGuard : List UInt8 :=
  [0x34,0x15,0x60,0x08,0x57,0x5f,0x5f,0xfd,0x5b]

theorem nonpayableGuard_length : nonpayableGuard.length = 9 := rfl

/-- Evaluate the mounted jump-destination scan in one pass over the unconsumed
suffix. The reference implementation looks up every opcode from the front. -/
@[expose] def scanSuffix (target : Nat) : List UInt8 → Nat → Nat → Bool
  | _, _, 0 => false
  | [], _, _ + 1 => false
  | b :: xs, pos, fuel + 1 =>
    if target < pos then false
    else if pos == target then b == 0x5b
    else
      let width := if 0x60 ≤ b.toNat ∧ b.toNat ≤ 0x7f then b.toNat - 0x5f else 0
      scanSuffix target (xs.drop width) (pos + (1 + width)) fuel

theorem scanSuffix_eq (code : List UInt8) (target pos fuel : Nat) :
    scanJumpDestsAux code target pos fuel = scanSuffix target (code.drop pos) pos fuel := by
  induction fuel generalizing pos with
  | zero => rfl
  | succ n ih =>
    rw [scanJumpDestsAux]
    cases h : code.drop pos with
    | nil => rw [ite_eq_left (List.drop_eq_nil_iff.mp h)]; rfl
    | cons b xs =>
      have hp : ¬ code.length ≤ pos := by
        intro hle
        rw [List.drop_eq_nil_of_le hle] at h
        contradiction
      have hb : code.getD pos 0 = b := by
        rw [List.getD_eq_getElem?_getD, ← List.head?_drop, h]
        rfl
      rw [ite_eq_right hp, scanSuffix, hb]
      split <;> first | rfl | skip
      split <;> first | rfl | skip
      dsimp only
      rw [ih, ← List.drop_drop, h]
      split
      · rw [← List.drop_drop]
        rfl
      · rfl

private theorem guardDecode (tail : List UInt8) :
    let code := nonpayableGuard ++ tail
    decodeCancunAt code 0 = .callvalue ∧ decodeCancunAt code 1 = .iszero ∧
    decodeCancunAt code 2 = .push 1 8 ∧ decodeCancunAt code 4 = .jumpi ∧
    decodeCancunAt code 5 = .push 0 0 ∧ decodeCancunAt code 6 = .push 0 0 ∧
    decodeCancunAt code 7 = .revert ∧ decodeCancunAt code 8 = .jumpdest ∧
    isValidJumpDest code 8 = true := by
  intro code
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact decodeCancunAt_append (nonpayableGuard.take 0) (nonpayableGuard.drop 0 ++ tail) 0
  · exact decodeCancunAt_append (nonpayableGuard.take 1) (nonpayableGuard.drop 1 ++ tail) 0
  · exact decodeCancunAt_append (nonpayableGuard.take 2) (nonpayableGuard.drop 2 ++ tail) 0
  · exact decodeCancunAt_append (nonpayableGuard.take 4) (nonpayableGuard.drop 4 ++ tail) 0
  · exact decodeCancunAt_append (nonpayableGuard.take 5) (nonpayableGuard.drop 5 ++ tail) 0
  · exact decodeCancunAt_append (nonpayableGuard.take 6) (nonpayableGuard.drop 6 ++ tail) 0
  · exact decodeCancunAt_append (nonpayableGuard.take 7) (nonpayableGuard.drop 7 ++ tail) 0
  · exact decodeCancunAt_append (nonpayableGuard.take 8) (nonpayableGuard.drop 8 ++ tail) 0
  rw [isValidJumpDest, scanSuffix_eq, List.drop_zero]
  have len : code.length = tail.length + 9 := by
    simp only [code, List.length_append, nonpayableGuard_length, Nat.add_comm 9]
  rw [len]
  rfl

private theorem callvalue_push (w : CancunWorld) (gas : Nat)
    (d0 : decodeCancunAt w.code 0 = .callvalue) (hs : w.stack = []) (hg : 2 ≤ gas) :
    jauneCancunStep ⟨w,gas,0⟩ =
      .next ⟨{w with stack := [w.callvalue]},gas-2,1⟩ := by
  simp only [jauneCancunStep, d0, cancunApplyOp, hs, List.length_nil, maxStackDepth,
    Nat.reduceLT, decide_true, ↓reduceIte, gasBase, decide_eq_true hg]

private theorem guardBranch (w : CancunWorld) (suffix : List UInt8) (gas : Nat)
    (hc : w.code = nonpayableGuard ++ suffix) (hs : w.stack = []) (hg : 8 ≤ gas) :
    runCancunFuel 3 ⟨w,gas,0⟩ =
      .next ⟨{w with stack := [8, evmIsZero w.callvalue]}, gas-8, 4⟩ := by
  obtain ⟨d0,d1,d2,_⟩ := guardDecode suffix
  rw [← hc] at d0 d1 d2
  have at0 := callvalue_push w gas d0 hs (by omega)
  have at1 : jauneCancunStep ⟨{w with stack := [w.callvalue]},gas-2,1⟩ =
      .next ⟨{w with stack := [evmIsZero w.callvalue]},gas-5,2⟩ := by
    simp only [jauneCancunStep, d1, cancunApplyOp, gasVeryLow,
      decide_eq_true (show 3 ≤ gas-2 by omega), ↓reduceIte, Nat.sub_sub]
  have at2 : jauneCancunStep ⟨{w with stack := [evmIsZero w.callvalue]},gas-5,2⟩ =
      .next ⟨{w with stack := [8, evmIsZero w.callvalue]},gas-8,4⟩ := by
    have step := jauneCancunStep_push ⟨{w with stack := [evmIsZero w.callvalue]},gas-5,2⟩
      1 8 d2 (show 1 < maxStackDepth by decide) (show 3 ≤ gas-5 by omega)
    rw [← show gas-5-3 = gas-8 by omega]
    exact step
  simp only [runCancunFuel, at0, at1, at2]

theorem run_nonpayable_zero (w : CancunWorld) (suffix : List UInt8) (gas : Nat)
    (hc : w.code = nonpayableGuard ++ suffix) (hs : w.stack = []) (hz : w.callvalue = 0)
    (hg : 19 ≤ gas) :
    runCancunFuel 5 ⟨w,gas,0⟩ = .next ⟨w,gas-19,9⟩ := by
  obtain ⟨_,_,_,hj,_,_,_,hd,hv⟩ := guardDecode suffix
  rw [← hc] at hj hd hv
  rw [runCancunFuel_add 3 2 _ _ (guardBranch w suffix gas hc hs (by omega))]
  simp only [runCancunFuel, jauneCancunStep, hj, hd, cancunApplyOp,
    show evmIsZero w.callvalue = 1#256 by rw [hz]; rfl, show (1#256 == 0#256) = false by decide, Bool.false_eq_true, ↓reduceIte,
    show (8 : EvmWord).toNat = 8 by rfl, hv, gasHigh, gasJumpdest,
    decide_eq_true (show 10 ≤ gas - 8 by omega), Nat.sub_sub, Nat.reduceAdd,
    decide_eq_true (show 1 ≤ gas - 18 by omega)]
  rw [← hs]

theorem run_nonpayable_revert (w : CancunWorld) (suffix : List UInt8) (gas : Nat)
    (hc : w.code = nonpayableGuard ++ suffix) (hs : w.stack = []) (hz : w.callvalue ≠ 0)
    (hg : 22 ≤ gas) :
    runCancunFuel 7 ⟨w,gas,0⟩ =
      .halted ⟨{w.rollback with stack := [], returnData := []},gas-22,7⟩ 1 := by
  obtain ⟨_,_,_,hj,d5,d6,d7,_⟩ := guardDecode suffix
  rw [← hc] at hj d5 d6 d7
  rw [runCancunFuel_add 3 4 _ _ (guardBranch w suffix gas hc hs (by omega))]
  have hm : memoryExpansionCost w.mem.activeSize 0 0 = 0 := by
    simp [memoryExpansionCost, memorySizeAfterAccess]
  have hn : (w.callvalue == 0#256) = false := beq_eq_false_iff_ne.mpr hz
  have branch : jauneCancunStep ⟨{w with stack := [8, evmIsZero w.callvalue]},gas-8,4⟩ =
      .next ⟨{w with stack := []},gas-18,5⟩ := by
    simp only [jauneCancunStep, hj, cancunApplyOp, hn, evmIsZero, boolToWord,
      BEq.rfl, Bool.false_eq_true, ↓reduceIte, gasHigh,
      decide_eq_true (show 10 ≤ gas - 8 by omega), Nat.sub_sub]
  have at5 : jauneCancunStep ⟨{w with stack := []},gas-18,5⟩ =
      .next ⟨{w with stack := [0]},gas-20,6⟩ := by
    have step := jauneCancunStep_push ⟨{w with stack := []},gas-18,5⟩
      0 0 d5 (show 0 < maxStackDepth by decide) (show 2 ≤ gas-18 by omega)
    rw [← show gas-18-2 = gas-20 by rw [Nat.sub_sub]]
    exact step
  have at6 : jauneCancunStep ⟨{w with stack := [0]},gas-20,6⟩ =
      .next ⟨{w with stack := [0,0]},gas-22,7⟩ := by
    have step := jauneCancunStep_push ⟨{w with stack := [0]},gas-20,6⟩
      0 0 d6 (show 1 < maxStackDepth by decide) (show 2 ≤ gas-20 by omega)
    rw [← show gas-20-2 = gas-22 by rw [Nat.sub_sub]]
    exact step
  simp only [runCancunFuel, branch, at5, at6]
  simp only [jauneCancunStep, d7, cancunApplyOp, show (0 : EvmWord).toNat = 0 by rfl,
    hm, Nat.zero_le, Nat.sub_zero, decide_true, ↓reduceIte]
  rfl

/-- Additional fuel cannot change a halted frame into an execution of bytes
after the halt. In particular a rejected value never reaches the verifier. -/
theorem halted_extend {n fuel : Nat} {s t : CancunState} {exit : Nat}
    (h : runCancunFuel n s = .halted t exit) (le : n ≤ fuel) :
    runCancunFuel fuel s = .halted t exit := by
  induction n generalizing s fuel with
  | zero => cases h
  | succ n ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [runCancunFuel] at h ⊢
      cases he : jauneCancunStep s <;> rw [he] at h
      · exact ih h (Nat.le_of_succ_le_succ le)
      all_goals exact h

end Aurora.Mounts.JauneEvmMount
end
