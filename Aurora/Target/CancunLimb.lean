module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.CancunHashPair

/-! Exact byte-level execution for the little-endian limbs extracted from a
calldata word or from the Keccak-256 digest of an on-chain transcript. -/

set_option autoImplicit false
set_option maxRecDepth 4096
public section
namespace Aurora.Target.ChainPackage.CancunShell
open Aurora.Prelude Aurora.Mounts.JauneEvmMount Aurora.Exec.KeccakDuplexMerkle

private theorem decodeAt {code bytes : List UInt8} {pc : Nat}
    (eq : code.drop pc = bytes) (ne : bytes ≠ []) (i : Nat) :
    decodeCancunAt code (pc+i) = decodeCancunAt bytes i := by
  have h : pc ≤ code.length := by
    apply Nat.le_of_not_gt
    intro h
    exact ne (eq.symm.trans (List.drop_eq_nil_of_le (by omega)))
  have pre := decodeCancunAt_append (code.take pc) (code.drop pc) i
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left h, eq] at pre
  exact pre

private theorem pushByte (n : Nat) (h : n < 256) (tail : List UInt8) :
    decodeCancunAt (0x60 :: UInt8.ofNat n :: tail) 0 = .push 1 (BitVec.ofNat 256 n) := by
  change CancunOp.push 1 (BitVec.ofNat 256 ((UInt8.ofNat n).toNat * 1 + 0)) = _
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt h, Nat.mul_one, Nat.add_zero]

private theorem decodeLaneStep {code : List UInt8} (pc u v : Nat) (tail : List UInt8)
    (hu : u < 256) (hv : v < 256)
    (eq : code.drop pc =
      [0x81,0x60,UInt8.ofNat u,0x1a,0x60,UInt8.ofNat v,0x1b,0x17] ++ tail) :
    decodeCancunAt code pc = .dup 2 ∧
    decodeCancunAt code (pc+1) = .push 1 (BitVec.ofNat 256 u) ∧
    decodeCancunAt code (pc+3) = .byteOp ∧
    decodeCancunAt code (pc+4) = .push 1 (BitVec.ofNat 256 v) ∧
    decodeCancunAt code (pc+6) = .shl ∧
    decodeCancunAt code (pc+7) = .orOp := by
  have atByte := decodeAt eq (by simp)
  refine ⟨(atByte 0).trans rfl, ?_, (atByte 3).trans rfl, ?_, (atByte 6).trans rfl,
    (atByte 7).trans rfl⟩
  · exact (atByte 1).trans (pushByte u hu (0x1a::0x60::UInt8.ofNat v::0x1b::0x17::tail))
  · exact (atByte 4).trans (pushByte v hv (0x1b::0x17::tail))

private theorem dupSecond (w : CancunWorld) (pc gas : Nat) (a x : EvmWord)
    (xs : List EvmWord) (depth : xs.length ≤ 16)
    (d0 : decodeCancunAt w.code pc = .dup 2) :
    runCancunFuel 3 ⟨{w with stack := a::x::xs},gas+9,pc⟩ =
      runCancunFuel 2 ⟨{w with stack := x::a::x::xs},gas+6,pc+1⟩ := by
  have s2 : xs.length + 1 + 1 < maxStackDepth := by unfold maxStackDepth; omega
  rw [runCancunFuel]
  simp only [jauneCancunStep, d0, cancunApplyOp, List.length_cons, s2, decide_true,
    ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true, gasVeryLow, Nat.reduceSub,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Nat.reduceLeDiff, Nat.add_sub_assoc]

private theorem pick (w : CancunWorld) (pc gas : Nat) (u a x : EvmWord)
    (xs : List EvmWord) (depth : xs.length ≤ 16)
    (d0 : decodeCancunAt w.code pc = .dup 2)
    (d1 : decodeCancunAt w.code (pc+1) = .push 1 u)
    (d3 : decodeCancunAt w.code (pc+3) = .byteOp) :
    runCancunFuel 3 ⟨{w with stack := a::x::xs}, gas+9, pc⟩ =
      .next ⟨{w with stack := evmByte u x :: a :: x :: xs},gas,pc+4⟩ := by
  have s3 : xs.length + 1 + 1 + 1 < maxStackDepth := by unfold maxStackDepth; omega
  rw [dupSecond w pc gas a x xs depth d0,
    after_push 1 {w with stack := x::a::x::xs} (pc+1) (gas+6) 1 u d1 (by decide) s3 (by omega)]
  simp only [runCancunFuel, jauneCancunStep, d3, cancunApplyOp, gasVeryLow,
    Nat.add_assoc, Nat.reduceAdd, Nat.reduceLeDiff, Nat.add_sub_assoc, Nat.reduceSub,
    decide_true, ↓reduceIte]
  rfl

private theorem place (w : CancunWorld) (pc gas : Nat) (v b a x : EvmWord)
    (xs : List EvmWord) (depth : xs.length ≤ 16)
    (d4 : decodeCancunAt w.code pc = .push 1 v)
    (d6 : decodeCancunAt w.code (pc+2) = .shl)
    (d7 : decodeCancunAt w.code (pc+3) = .orOp) :
    runCancunFuel 3 ⟨{w with stack := b::a::x::xs}, gas+9, pc⟩ =
      .next ⟨{w with stack := (evmShl v b ||| a) :: x :: xs},gas,pc+4⟩ := by
  have s3 : xs.length + 1 + 1 + 1 < maxStackDepth := by unfold maxStackDepth; omega
  rw [after_push 2 {w with stack := b::a::x::xs} pc (gas+9) 1 v d4 (by decide) s3 (by omega)]
  simp only [runCancunFuel, jauneCancunStep, d6, d7, cancunApplyOp, gasVeryLow,
    Nat.add_assoc, Nat.reduceAdd, Nat.reduceLeDiff, Nat.add_sub_assoc, Nat.reduceSub,
    decide_true, ↓reduceIte]
  rfl

private theorem laneStep (w : CancunWorld) (pc gas u v : Nat)
    (a x : EvmWord) (xs : List EvmWord) (depth : xs.length ≤ 16)
    (hu : u < 256) (hv : v < 256)
    (tail : List UInt8)
    (eq : w.code.drop pc =
      [0x81,0x60,UInt8.ofNat u,0x1a,0x60,UInt8.ofNat v,0x1b,0x17] ++ tail) :
    runCancunFuel 6 ⟨{w with stack := a::x::xs}, gas+18, pc⟩ =
    .next ⟨{w with stack := (evmShl (BitVec.ofNat 256 v)
      (evmByte (BitVec.ofNat 256 u) x) ||| a)::x::xs}, gas, pc+8⟩ := by
  obtain ⟨d0,d1,d3,d4,d6,d7⟩ := decodeLaneStep pc u v tail hu hv eq
  have h := pick w pc (gas+9) _ a x xs depth d0 d1 d3
  rw [runCancunFuel_add 3 3 _ _ h]
  exact place w (pc+4) gas _ _ a x xs depth d4 d6 d7

private theorem laneLoop (w : CancunWorld) (pc gas : Nat) (x : EvmWord) (xs : List EvmWord)
    (j : Fin 4) (n : Nat) (hn : n ≤ 8) (depth : xs.length ≤ 16)
    (tail : List UInt8) (eq : w.code.drop pc = laneBytes j n ++ tail) :
    runCancunFuel (6*n) ⟨{w with stack := 0::x::xs}, gas + 18*n, pc⟩ =
      .next ⟨{w with stack := laneValue x j n :: x :: xs}, gas,
        pc + (laneBytes j n).length⟩ := by
  induction n generalizing gas tail with
  | zero => rfl
  | succ n ih =>
    rw [laneBytes, List.append_assoc] at eq
    have h := ih (gas+18) (by omega) _ eq
    have here := congrArg (List.drop (laneBytes j n).length) eq
    rw [List.drop_drop, List.drop_left] at here
    rw [Nat.mul_succ, show gas + 18 * (n+1) = gas + 18 + 18*n by omega,
      runCancunFuel_add _ _ _ _ h]
    rw [laneValue, laneBytes, List.length_append, ← Nat.add_assoc]
    exact laneStep w _ gas _ _ (laneValue x j n) x xs depth (by omega) (by omega) _ here

private theorem runInit (w : CancunWorld) (pc gas : Nat) (x : EvmWord) (xs : List EvmWord)
    (depth : xs.length ≤ 16) (tail : List UInt8)
    (eq : w.code.drop pc = 0x5f::tail) (stk : w.stack = x::xs) :
    runCancunFuel 1 ⟨w,gas+2,pc⟩ =
      .next ⟨{w with stack := 0::x::xs}, gas, pc+1⟩ := by
  have op : decodeCancunAt w.code pc = .push 0 0 := (decodeAt eq (by simp) 0).trans rfl
  have h : xs.length + 1 < maxStackDepth := by unfold maxStackDepth; omega
  simp only [runCancunFuel, jauneCancunStep, op, cancunApplyOp, stk, List.length_cons, h,
    decide_true, ↓reduceIte, Nat.reduceBEq, gasBase, Nat.reduceLeDiff, Nat.add_sub_cancel]

private theorem runFinish (w : CancunWorld) (pc gas : Nat) (x a : EvmWord) (xs : List EvmWord)
    (tail : List UInt8) (eq : w.code.drop pc = 0x90::0x50::tail) :
    runCancunFuel 2 ⟨{w with stack := a::x::xs},gas+5,pc⟩ =
      .next ⟨{w with stack := a::xs}, gas, pc+2⟩ := by
  have d := decodeAt eq (by simp)
  have hs : decodeCancunAt w.code pc = .swap 1 := (d 0).trans rfl
  have hp : decodeCancunAt w.code (pc+1) = .pop := (d 1).trans rfl
  simp only [runCancunFuel, jauneCancunStep, hs, hp, cancunApplyOp, stackSwapAt, Nat.reduceBEq,
    Bool.false_eq_true, ↓reduceIte, Nat.reduceSub, List.getElem?_cons_zero, List.set_cons_zero,
    gasVeryLow, gasBase, Nat.reduceLeDiff, Nat.add_sub_assoc, decide_true]
  rfl

theorem run_extractLane (w : CancunWorld) (pc gas : Nat) (j : Fin 4)
    (x : EvmWord) (xs : List EvmWord)
    (prog : ∃ tail, w.code.drop pc = extractLane j ++ tail)
    (stk : w.stack = x::xs) (depth : xs.length ≤ 16) (budget : 151 ≤ gas) :
    runCancunFuel 51 ⟨w,gas,pc⟩ =
      .next ⟨{w with stack := limbValue x j :: xs},gas - 151,pc + (extractLane j).length⟩ := by
  obtain ⟨tail, he⟩ := prog
  rw [extractLane, List.append_assoc, List.append_assoc] at he
  have h1 := runInit w pc (gas - 2) x xs depth _ he stk
  rw [Nat.sub_add_cancel (by omega)] at h1
  have here := congrArg (List.drop 1) he
  rw [List.drop_drop] at here
  change w.code.drop (pc+1) = laneBytes j 8 ++ ([0x90,0x50] ++ tail) at here
  have h2 := laneLoop w (pc+1) (gas-146) x xs j 8 (by decide) depth _ here
  rw [show gas - 146 + 18 * 8 = gas - 2 by omega] at h2
  have done := congrArg (List.drop (laneBytes j 8).length) here
  rw [List.drop_drop, List.drop_left] at done
  have h3 := runFinish w _ (gas-151) x (laneValue x j 8) xs tail done
  rw [show gas - 151 + 5 = gas - 146 by omega] at h3
  rw [runCancunFuel_add 1 50 _ _ h1, runCancunFuel_add (6*8) 2 _ _ h2]
  simp only [extractLane, List.length_append, ← Nat.add_assoc]
  exact h3

end Aurora.Target.ChainPackage.CancunShell
end
