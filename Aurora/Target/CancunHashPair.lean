module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.CancunMerkle

set_option autoImplicit false
set_option maxRecDepth 8192
public section
namespace Aurora.Target.ChainPackage.CancunShell
open Aurora.Mounts.JauneEvmMount

/-- A scratch access within the first three EVM words costs at most nine extra gas.
The starting memory size may be arbitrary, even if it is not word aligned. -/
theorem scratchExpansion96 (size off n : Nat) (h : off + n ≤ 96) :
    memoryExpansionCost size off n ≤ 9 := by
  unfold memoryExpansionCost memorySizeAfterAccess
  split
  · rw [Nat.sub_self]; exact Nat.zero_le _
  change calcMemoryGasCost (32 * max (ceilDiv size 32) (ceilDiv (off+n) 32)) -
    calcMemoryGasCost size ≤ 9
  by_cases hle : ceilDiv size 32 ≤ ceilDiv (off + n) 32
  · rw [Nat.max_eq_right hle]
    have k := calcMemoryGasCost_mono (Nat.mul_le_mul_left 32 (ceilDiv_le_of_le (d := 32) h))
    exact Nat.le_trans (Nat.sub_le ..) k
  · rw [Nat.max_eq_left (Nat.le_of_not_ge hle), calcMemoryGasCost, ceilDiv_32_mul,
      calcMemoryGasCost]
    rw [Nat.sub_self]; exact Nat.zero_le _

theorem scratchExpansion (size off n : Nat) (h : off + n ≤ 65) :
    memoryExpansionCost size off n ≤ 9 :=
  scratchExpansion96 size off n (by omega)

theorem slice_split (bytes : Nat → UInt8) (base n k : Nat) :
    sliceBytes bytes base (n+k) =
      sliceBytes bytes base n ++ sliceBytes bytes (base+n) k := by
  induction n generalizing base with
  | zero => rw [Nat.zero_add, Nat.add_zero, sliceBytes, List.nil_append]
  | succ n ih =>
    rw [Nat.succ_add, sliceBytes, sliceBytes, ih, List.cons_append,
      show base+1+n = base+(n+1) by omega]

private theorem slice_word_of (bytes : Nat → UInt8) (base : Nat) (x : EvmWord)
    (h : ∀ i, i < 32 → bytes (base+i) = wordByteBE x i) :
    sliceBytes bytes base 32 = wordToBytes32BE x := by
  have aux : ∀ n i, i+n ≤ 32 →
      sliceBytes bytes (base+i) n = sliceBytes (wordByteBE x) i n := by
    intro n
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih =>
      intro i hi
      rw [sliceBytes, sliceBytes, Nat.add_assoc, ih _ (by omega), h _ (by omega)]
  exact (aux 32 0 (by decide)).trans (by rfl)

theorem slice_pair_of (bytes : Nat → UInt8) (x y : EvmWord)
    (h : ∀ i, i < 64 → bytes i =
      if i < 32 then wordByteBE x i else wordByteBE y (i-32)) :
    sliceBytes bytes 0 64 = wordToBytes32BE x ++ wordToBytes32BE y := by
  rw [slice_split bytes 0 32 32]
  congr 1
  · apply slice_word_of
    intro i hi
    rw [Nat.zero_add, h i (by omega), ite_eq_left hi]
  · apply slice_word_of
    intro i hi
    rw [Nat.zero_add, h _ (by omega), ite_eq_right (by omega : ¬ 32+i < 32),
      Nat.add_sub_cancel_left]

theorem pair_read (m : EvmMem) (x y : EvmWord) (i : Nat) (h : i < 64) :
    ((m.storeWord 32 y).storeWord 0 x).bytes i =
      if i < 32 then wordByteBE x i else wordByteBE y (i-32) := by
  simp only [EvmMem.storeWord, writeWordBE, Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero]
  split
  · rfl
  · rw [ite_eq_left (by omega : 32 ≤ i ∧ i < 32 + 32)]

theorem slice_pair (m : EvmMem) (x y : EvmWord) :
    sliceBytes ((m.storeWord 32 y).storeWord 0 x).bytes 0 64 =
      wordToBytes32BE x ++ wordToBytes32BE y :=
  slice_pair_of _ x y (pair_read m x y)

theorem slice_tagged_pair (m : EvmMem) (x y : EvmWord) :
    sliceBytes (((m.storeWord 32 y).storeWord 0 x).storeByte 64 1).bytes 0 65 =
      wordToBytes32BE x ++ wordToBytes32BE y ++ [1] := by
  rw [slice_split _ 0 64 1, slice_pair_of _ x y]
  · rfl
  · intro i hi
    have hn : (i == 64) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp only [EvmMem.storeByte, writeByte, hn, Bool.false_eq_true, ↓reduceIte, pair_read m x y i hi]

theorem decode_here (code : List UInt8) (pc j : Nat) (tail : List UInt8)
    (h : code.drop pc = tail) (hle : pc ≤ code.length) :
    decodeCancunAt code (pc+j) = decodeCancunAt tail j := by
  have d := decodeCancunAt_append (code.take pc) (code.drop pc) j
  rw [List.take_append_drop, List.length_take_of_le hle, h] at d
  exact d


theorem after_push (n : Nat) (w : CancunWorld) (pc gas width : Nat) (imm : EvmWord)
    (hd : decodeCancunAt w.code pc = .push width imm)
    (pos : width ≠ 0) (room : w.stack.length < maxStackDepth) (budget : 3 ≤ gas) :
    runCancunFuel (n+1) ⟨w, gas, pc⟩ = runCancunFuel n
      ⟨{w with stack := imm :: w.stack}, gas-3, pc+1+width⟩ := by
  have hw : (width == 0) = false := beq_eq_false_iff_ne.mpr pos
  rw [runCancunFuel, jauneCancunStep_push _ width imm hd room (by
    simp only [hw, Bool.false_eq_true, ↓reduceIte, gasVeryLow]
    exact budget)]
  simp only [hw, Bool.false_eq_true, ↓reduceIte, gasVeryLow]

private theorem read_cLoad (code : List UInt8) (pc i : Nat) (tail : List UInt8)
    (ht : code.drop pc = cLoad i ++ tail) :
    ∃ width, width ≠ 0 ∧ pc + (cLoad i).length = pc + 1 + width + 1 ∧
      decodeCancunAt code pc = .push width (BitVec.ofNat 256 (32*i)) ∧
      decodeCancunAt code (pc+1+width) = .calldataload := by
  have hle : pc ≤ code.length := by
    by_cases h : pc ≤ code.length
    · exact h
    rw [List.drop_eq_nil_of_le (by omega)] at ht
    unfold cLoad at ht
    split at ht
    · contradiction
    · split at ht <;> contradiction
  have dec (j : Nat) := decode_here code pc j _ ht hle
  simp only [cLoad] at dec ⊢
  by_cases h1 : i < 8
  · simp only [h1, ↓reduceIte] at dec ⊢
    refine ⟨1, by decide, rfl, (dec 0).trans ?_, (dec 2).trans rfl⟩
    change CancunOp.push 1 (BitVec.ofNat 256 ((UInt8.ofNat (32*i)).toNat * 1 + 0)) = _
    rw [UInt8.toNat_ofNat', Nat.mul_one, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  by_cases h2 : i < 2048
  · simp only [h1, h2, ↓reduceIte] at dec ⊢
    refine ⟨2, by decide, rfl, (dec 0).trans ?_, (dec 3).trans rfl⟩
    change CancunOp.push 2 (BitVec.ofNat 256 ((UInt8.ofNat (i/8)).toNat * 256 +
      ((UInt8.ofNat (32*i)).toNat * 1 + 0))) = _
    rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat', show i/8%2^8 * 256 + (32*i%2^8 * 1 + 0) = 32*i
      by omega]
  simp only [h1, h2, ↓reduceIte, List.append_assoc, List.length_append, emitPush32_length] at dec ⊢
  refine ⟨32, by decide, rfl, (dec 0).trans ?_, (dec 33).trans ?_⟩
  · exact decodeCancunAt_push32 [] _ _
  · exact decodeCancunAt_append (emitPush32 _) (0x35 :: tail) 0

/-- Calldata word load, including PUSH2 and PUSH32 offsets. Narrowing only
takes place in the appropriate branch of the code generator. -/
theorem run_cLoad_at (w : CancunWorld) (pc gas i : Nat) (hidx : i < 2^251)
    (prog : ∃ tail, w.code.drop pc = cLoad i ++ tail)
    (depth : w.stack.length ≤ 24) (budget : 6 ≤ gas) :
    runCancunFuel 2 ⟨w,gas,pc⟩ = .next
      ⟨{w with stack := cdValue w.calldata i :: w.stack},gas-6,pc + (cLoad i).length⟩ := by
  obtain ⟨tail, ht⟩ := prog
  obtain ⟨width,pos,len,d0,d1⟩ := read_cLoad _ _ _ _ ht
  have hv : (BitVec.ofNat 256 (32*i)).toNat = 32*i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [after_push 1 w pc gas _ _ d0 pos (by unfold maxStackDepth; omega) (by omega), len]
  simp only [runCancunFuel, jauneCancunStep, d1, cancunApplyOp, gasVeryLow,
    ↓reduceIte, decide_eq_true (show 3 ≤ gas-3 by omega), Nat.sub_sub, hv]
  rfl

/-- Short calldata access for the stateful portal's first eight words. -/
theorem run_cLoad (w : CancunWorld) (pc gas i : Nat) (hidx : i < 8)
    (prog : ∃ tail, w.code.drop pc = cLoad i ++ tail)
    (depth : w.stack.length ≤ 24) (budget : 6 ≤ gas) :
    runCancunFuel 2 ⟨w,gas,pc⟩ = .next
      ⟨{w with stack := cdValue w.calldata i :: w.stack},gas-6,pc + (cLoad i).length⟩ :=
  run_cLoad_at w pc gas i (by omega) prog depth budget

private theorem present {code : List UInt8} {pc : Nat} {tail : List UInt8} {b : UInt8}
    (h : code.drop pc = b :: tail) : pc ≤ code.length := by
  by_cases hs : pc ≤ code.length
  · exact hs
  rw [List.drop_eq_nil_of_le (by omega)] at h
  contradiction


private theorem after_two_pushes (n : Nat) (w : CancunWorld) (pc gas : Nat) (x y : EvmWord)
    (d0 : decodeCancunAt w.code pc = .push 1 x)
    (d2 : decodeCancunAt w.code (pc+2) = .push 1 y)
    (depth : w.stack.length ≤ 16) (budget : 6 ≤ gas) :
    runCancunFuel (n+2) ⟨w,gas,pc⟩ = runCancunFuel n
      ⟨{w with stack := y :: x :: w.stack},gas-6,pc+4⟩ := by
  rw [after_push (n+1) w pc gas _ _ d0 (by decide) (by unfold maxStackDepth; omega) (by omega)]
  rw [after_push n {w with stack := x :: w.stack} (pc+2) (gas-3) _ _ d2 (by decide)
    (by change w.stack.length + 1 < 1024; omega) (by omega), Nat.sub_sub]

theorem run_store (n : Nat) (w : CancunWorld) (pc gas off : Nat) (x : EvmWord)
    (xs : List EvmWord)
    (d0 : decodeCancunAt w.code pc = .push 1 (BitVec.ofNat 256 off))
    (d2 : decodeCancunAt w.code (pc+2) = .mstore)
    (stk : w.stack = x :: xs) (depth : xs.length ≤ 17) (offset : off ≤ 64)
    (budget : 20 ≤ gas) :
    ∃ rem, runCancunFuel (n+2) ⟨w,gas,pc⟩ = runCancunFuel n
      ⟨{w with stack := xs, mem := w.mem.storeWord off x}, rem, pc+3⟩ ∧
      gas-20 ≤ rem := by
  have he := scratchExpansion96 w.mem.activeSize off 32 (by omega)
  have hv : (BitVec.ofNat 256 off).toNat = off := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨gas-3-(3+memoryExpansionCost w.mem.activeSize off 32), ?_, by omega⟩
  rw [after_push (n+1) w pc gas _ _ d0 (by decide)
    (by rw [stk,List.length_cons]; unfold maxStackDepth; omega) (by omega)]
  rw [runCancunFuel]
  simp only [jauneCancunStep, Nat.add_assoc, Nat.reduceAdd, d2, cancunApplyOp, stk, gasVeryLow,
    hv, decide_eq_true (show 3 + memoryExpansionCost w.mem.activeSize off 32 ≤ gas-3 by omega),
    ↓reduceIte]

theorem run_storePair (w : CancunWorld) (pc gas : Nat)
    (x y : EvmWord) (xs : List EvmWord) (tail : List UInt8)
    (prog : w.code.drop pc = [0x60,0x20,0x52,0x60,0,0x52] ++ tail)
    (stk : w.stack = y :: x :: xs) (depth : xs.length ≤ 16) (budget : 40 ≤ gas) :
    ∃ rem, runCancunFuel 4 ⟨w,gas,pc⟩ =
      .next ⟨{w with stack := xs, mem := (w.mem.storeWord 32 y).storeWord 0 x}, rem, pc+6⟩ ∧
      gas-40 ≤ rem := by
  have dec (j : Nat) := decode_here w.code pc j _ prog (present prog)
  obtain ⟨r, h1, hr⟩ := run_store 2 w pc gas 32 y (x :: xs) ((dec 0).trans rfl)
    ((dec 2).trans rfl) stk (by rw [List.length_cons]; omega) (by decide) (by omega)
  obtain ⟨s, h2, hs⟩ := run_store 0 {w with stack := x :: xs, mem := w.mem.storeWord 32 y}
    (pc+3) r 0 x xs ((dec 3).trans rfl) ((dec 5).trans rfl) rfl (by omega) (by decide) (by omega)
  exact ⟨s, h1.trans h2, by omega⟩

private theorem run_tag (w : CancunWorld) (pc gas : Nat) (tail : List UInt8)
    (prog : w.code.drop pc = [0x60,1,0x60,64,0x53] ++ tail)
    (depth : w.stack.length ≤ 16) (budget : 20 ≤ gas) :
    ∃ rem, runCancunFuel 3 ⟨w,gas,pc⟩ =
      .next ⟨{w with mem := w.mem.storeByte 64 1}, rem, pc+5⟩ ∧ gas-20 ≤ rem := by
  have dec (j : Nat) := decode_here w.code pc j _ prog (present prog)
  have d4 : decodeCancunAt w.code (pc+4) = .mstore8 := (dec 4).trans rfl
  have ha := scratchExpansion w.mem.activeSize 64 1 (by decide)
  refine ⟨gas - 6 - (3 + memoryExpansionCost w.mem.activeSize 64 1), ?_, by omega⟩
  rw [after_two_pushes 1 w pc gas 1 64 ((dec 0).trans rfl) ((dec 2).trans rfl) depth (by omega)]
  simp only [runCancunFuel, jauneCancunStep, d4, cancunApplyOp, gasVeryLow, ↓reduceIte,
    show (64 : EvmWord).toNat = 64 by rfl,
    decide_eq_true (show 3 + memoryExpansionCost w.mem.activeSize 64 1 ≤ gas-6 by omega)]
  rfl

theorem run_hash (w : CancunWorld) (pc gas n : Nat) (tail : List UInt8)
    (h : n ≤ 96)
    (prog : w.code.drop pc = [0x60,UInt8.ofNat n,0x60,0,0x20] ++ tail)
    (depth : w.stack.length ≤ 16) (budget : 70 ≤ gas) :
    ∃ m rem, runCancunFuel 3 ⟨w,gas,pc⟩ = .next
      ⟨{w with stack := keccakSlice (sliceBytes w.mem.bytes 0 n) :: w.stack, mem := m},
        rem, pc+5⟩ ∧ gas-70 ≤ rem := by
  have dec (j : Nat) := decode_here w.code pc j _ prog (present prog)
  have d0 : decodeCancunAt w.code pc = .push 1 (BitVec.ofNat 256 n) := by
    refine (dec 0).trans ?_
    change CancunOp.push 1 (BitVec.ofNat 256 ((UInt8.ofNat n).toNat * 1 + 0)) = _
    rw [UInt8.toNat_ofNat', Nat.mul_one, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  have d2 : decodeCancunAt w.code (pc+2) = .push 1 0 := (dec 2).trans rfl
  have d4 : decodeCancunAt w.code (pc+4) = .keccak256 := (dec 4).trans rfl
  have hv : (BitVec.ofNat 256 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have he := scratchExpansion96 w.mem.activeSize 0 n (by omega)
  have hn : ceilDiv n 32 ≤ 3 := ceilDiv_le_of_le h
  let m := { w.mem with activeSize := memorySizeAfterAccess w.mem.activeSize 0 n }
  refine ⟨m, gas - 6 - (30+6*ceilDiv n 32+memoryExpansionCost w.mem.activeSize 0 n),
    ?_, by omega⟩
  rw [after_two_pushes 1 w pc gas _ _ d0 d2 depth (by omega)]
  simp only [runCancunFuel, jauneCancunStep, d4, cancunApplyOp, ↓reduceIte,
    show (0 : EvmWord).toNat = 0 by rfl, hv, gasKeccak256, gasKeccak256Word,
    decide_eq_true (show 30+6*ceilDiv n 32+memoryExpansionCost w.mem.activeSize 0 n ≤
      gas-6 by omega)]
  rfl

/-- The first two stores canonicalize both child words in disjoint scratch
ranges. A domain-separated compression consumes one extra byte. With no
domain byte this same sequence squeezes the framed four-word transcript. -/
theorem run_hashTop (w : CancunWorld) (pc gas : Nat) (domain : Bool)
    (x y : EvmWord) (xs : List EvmWord)
    (prog : ∃ tail, w.code.drop pc = hashTop domain ++ tail)
    (stk : w.stack = y :: x :: xs) (depth : xs.length ≤ 16) (budget : 200 ≤ gas) :
    ∃ m rem, runCancunFuel (hashTopSteps domain) ⟨w,gas,pc⟩ =
      .next ⟨{w with stack := hashTopValue domain x y :: xs, mem := m},
        rem,pc + (hashTop domain).length⟩ ∧ gas - 200 ≤ rem := by
  obtain ⟨tail, ht⟩ := prog
  simp only [hashTop, List.append_assoc] at ht
  obtain ⟨rem, stores, hr⟩ := run_storePair w pc gas x y xs _ ht stk depth (by omega)
  let w' := {w with stack := xs, mem := (w.mem.storeWord 32 y).storeWord 0 x}
  cases domain with
  | false =>
    have h : w'.code.drop (pc+6) = [0x60,64,0x60,0,0x20] ++ tail := by
      rw [← List.drop_drop]
      exact (congrArg (List.drop 6) ht).trans rfl
    obtain ⟨m, r, hrun, hgas⟩ := run_hash w' (pc+6) rem 64 tail (by decide) h depth (by omega)
    refine ⟨m, r, ?_, by omega⟩
    rw [show hashTopSteps false = 4 + 3 by rfl, runCancunFuel_add 4 3 _ _ stores]
    have hm : sliceBytes w'.mem.bytes 0 64 = _ := slice_pair w.mem x y
    rw [hm] at hrun
    rw [hashTopValue, ite_eq_right (by decide : ¬ false = true), List.append_nil]
    exact hrun
  | true =>
    have h : w'.code.drop (pc+6) =
        [0x60,1,0x60,64,0x53] ++ ([0x60,65,0x60,0,0x20] ++ tail) := by
      rw [← List.drop_drop]
      exact (congrArg (List.drop 6) ht).trans rfl
    obtain ⟨mid, tag, hm⟩ := run_tag w' (pc+6) rem _ h depth (by omega)
    let w'' := {w' with mem := w'.mem.storeByte 64 1}
    have h' : w''.code.drop (pc+6+5) = [0x60,65,0x60,0,0x20] ++ tail := by
      rw [← List.drop_drop]
      exact (congrArg (List.drop 5) h).trans rfl
    obtain ⟨m, r, hrun, hgas⟩ := run_hash w'' (pc+6+5) mid 65 tail (by decide) h' depth (by omega)
    refine ⟨m, r, ?_, by omega⟩
    rw [show hashTopSteps true = 4 + (3 + 3) by rfl, runCancunFuel_add 4 6 _ _ stores,
      runCancunFuel_add 3 3 _ _ tag]
    have hv : sliceBytes w''.mem.bytes 0 65 = _ := slice_tagged_pair w.mem x y
    rw [hv] at hrun
    exact hrun

/-- The pair ordering and compression are identical for aligned and unaligned
input reads. Only the calldata offset encoding differs. -/
theorem run_hashPair_loaded (w : CancunWorld) (pc gas : Nat) (right : Bool)
    (x y : EvmWord) (xs : List EvmWord) (read tail : List UInt8)
    (ht : w.code.drop pc = read ++ ((if right then [] else [0x90]) ++ (hashTop true ++ tail)))
    (load : runCancunFuel 2 ⟨w,gas,pc⟩ =
      .next ⟨{w with stack := y :: x :: xs},gas-6,pc + read.length⟩)
    (depth : xs.length ≤ 16) (budget : 500 ≤ gas) :
    ∃ m rem, runCancunFuel (hashPairSteps right 0) ⟨w,gas,pc⟩ =
      .next ⟨{w with stack := pairValue right x y :: xs, mem := m},
        rem,pc + (read ++ (if right then [] else [0x90]) ++ hashTop true).length⟩ ∧
          gas - 500 ≤ rem := by
  let p := pc + (read).length
  let w' := {w with stack := y :: x :: xs}
  have post : w'.code.drop p = (if right then [] else [0x90]) ++ (hashTop true ++ tail) := by
    change w.code.drop (pc + (read).length) = _
    rw [← List.drop_drop, ht, List.drop_left]
  cases right with
  | true =>
    obtain ⟨m, rem, run, hr⟩ := run_hashTop w' p (gas-6) true x y xs
      ⟨tail, post⟩ rfl depth (by omega)
    refine ⟨m, rem, ?_, by omega⟩
    rw [show hashPairSteps true 0 = 2 + 10 by rfl, runCancunFuel_add 2 10 _ _ load]
    simp only [List.length_append, ↓reduceIte, List.length_nil, Nat.add_zero,
      ← Nat.add_assoc]
    exact run
  | false =>
    have swap : runCancunFuel 1 ⟨w', gas-6,p⟩ =
        .next ⟨{w with stack := x :: y :: xs},gas-6-3,p+1⟩ := by
      have d : decodeCancunAt w'.code p = .swap 1 :=
        (decode_here w'.code p 0 _ post (present post)).trans rfl
      have sw : stackSwapAt w'.stack 1 = some (x :: y :: xs) := rfl
      simp only [runCancunFuel, jauneCancunStep, d, cancunApplyOp, sw,
        gasVeryLow, decide_eq_true (show 3 ≤ gas-6 by omega), ↓reduceIte]
      rfl
    have rest : w.code.drop (p+1) = hashTop true ++ tail := by
      rw [← List.drop_drop]
      exact (congrArg (List.drop 1) post).trans rfl
    obtain ⟨m, rem, run, hr⟩ := run_hashTop {w with stack := x :: y :: xs} (p+1)
      (gas-6-3) true y x xs ⟨tail, rest⟩ rfl depth (by omega)
    refine ⟨m, rem, ?_, by omega⟩
    rw [show hashPairSteps false 0 = 2 + (1 + 10) by rfl, runCancunFuel_add 2 11 _ _ load,
      runCancunFuel_add 1 10 _ _ swap]
    simp only [List.length_append, Bool.false_eq_true, ↓reduceIte, List.length_nil,
      List.length_cons, ← Nat.add_assoc]
    exact run

/-- Read the proposed sibling directly from calldata and hash the pair
in the orientation specified by the source path. The stack beneath the
current node and all persistent storage are preserved. -/
theorem run_hashPair_at (w : CancunWorld) (pc gas : Nat) (right : Bool) (i : Nat)
    (x : EvmWord) (xs : List EvmWord) (hidx : i < 2^251)
    (prog : ∃ tail, w.code.drop pc = hashPair right i ++ tail)
    (stk : w.stack = x :: xs) (depth : xs.length ≤ 16) (budget : 500 ≤ gas) :
    ∃ m rem, runCancunFuel (hashPairSteps right i) ⟨w,gas,pc⟩ =
      .next ⟨{w with stack := pairValue right x (cdValue w.calldata i) :: xs, mem := m},
        rem,pc + (hashPair right i).length⟩ ∧ gas - 500 ≤ rem := by
  obtain ⟨tail, ht⟩ := prog
  simp only [hashPair, List.append_assoc] at ht
  have load := run_cLoad_at w pc gas i hidx ⟨_,ht⟩ (by rw [stk, List.length_cons]; omega) (by omega)
  rw [stk] at load
  exact run_hashPair_loaded w pc gas right x (cdValue w.calldata i) xs (cLoad i) tail ht load depth budget

/-- The short PUSH1 case used by the stateful portal. -/
theorem run_hashPair (w : CancunWorld) (pc gas : Nat) (right : Bool) (i : Nat)
    (x : EvmWord) (xs : List EvmWord) (hidx : i < 8)
    (prog : ∃ tail, w.code.drop pc = hashPair right i ++ tail)
    (stk : w.stack = x :: xs) (depth : xs.length ≤ 16) (budget : 500 ≤ gas) :
    ∃ m rem, runCancunFuel (hashPairSteps right i) ⟨w,gas,pc⟩ =
      .next ⟨{w with stack := pairValue right x (cdValue w.calldata i) :: xs, mem := m},
        rem,pc + (hashPair right i).length⟩ ∧ gas - 500 ≤ rem :=
  run_hashPair_at w pc gas right i x xs (by omega) prog stk depth budget

open Aurora.Prelude

/-- Shell bytecode follows the supplied path shape. Digests come exclusively
from transaction calldata and side information comes from the program. -/
@[expose] def pathValue (cd : List UInt8) (cur : EvmWord) (i : Nat)
    (path : List MerkleStep256) : EvmWord :=
  computeMerkleRoot (fun e : MerkleStep256 × Nat => e.1.isRight)
    (fun e => cdValue cd e.2) (hashTopValue true) cur (path.zipIdx i)

@[expose] def merkleValue (cd : List UInt8) (i : Nat) (path : List MerkleStep256) : EvmWord :=
  pathValue cd (cdValue cd i) (i+1) path

@[expose] def pathSteps (path : List MerkleStep256) : Nat :=
  (path.map fun s => hashPairSteps s.isRight 0).sum

@[expose] def merkleSteps (path : List MerkleStep256) : Nat := 2 + pathSteps path

private abbrev pathCode (path : List MerkleStep256) (i : Nat) : List UInt8 :=
  (path.zipIdx i).flatMap fun (s,j) => hashPair s.isRight j

private theorem run_path (path : List MerkleStep256)
    (w : CancunWorld) (pc gas i : Nat) (x : EvmWord) (xs : List EvmWord)
    (hidx : i + path.length ≤ 2^251)
    (prog : ∃ tail, w.code.drop pc = pathCode path i ++ tail)
    (stk : w.stack = x :: xs) (depth : xs.length ≤ 16)
    (budget : 500 * path.length ≤ gas) :
    ∃ m rem, runCancunFuel (pathSteps path) ⟨w,gas,pc⟩ = .next
      ⟨{w with stack := pathValue w.calldata x i path :: xs, mem := m},
        rem,pc + (pathCode path i).length⟩ ∧ gas - 500 * path.length ≤ rem := by
  induction path generalizing w pc gas i x with
  | nil =>
    refine ⟨w.mem, gas, ?_, Nat.sub_le ..⟩
    change Aurora.Lift.IsaStepOutcome.next (CancunState.mk w gas pc) =
      .next ⟨{w with stack := x :: xs},gas,pc⟩
    rw [← stk]
  | cons s path ih =>
    obtain ⟨tail, ht⟩ := prog
    have hcat : pathCode (s :: path) i =
        hashPair s.isRight i ++ pathCode path (i+1) := rfl
    rw [hcat, List.append_assoc] at ht
    rw [List.length_cons] at hidx budget
    obtain ⟨m, rem, run, hr⟩ := run_hashPair_at w pc gas s.isRight i x xs
      (by omega) ⟨_, ht⟩ stk depth (by omega)
    let y := pairValue s.isRight x (cdValue w.calldata i)
    let w' := {w with stack := y :: xs, mem := m}
    have rest : w'.code.drop (pc + (hashPair s.isRight i).length) =
        pathCode path (i+1) ++ tail := by
      change w.code.drop _ = _
      rw [← List.drop_drop, ht, List.drop_left]
    obtain ⟨m', r, run', hr'⟩ := ih w' _ rem (i+1) y (by omega) ⟨_, rest⟩ rfl (by omega)
    have len : pathSteps (s :: path) = hashPairSteps s.isRight i + pathSteps path := by
      rw [pathSteps, List.map_cons, List.sum_cons]
      rfl
    refine ⟨m', r, ?_, by rw [List.length_cons]; omega⟩
    rw [len, runCancunFuel_add _ _ _ _ run, hcat, List.length_append, ← Nat.add_assoc]
    exact run'

/-- Exact metered execution from the initial leaf through every sibling.
The word-index bound prevents wrapping a byte offset at the EVM word modulus. -/
theorem run_merkle (w : CancunWorld) (pc gas i : Nat) (path : List MerkleStep256)
    (hidx : i + path.length < 2^251)
    (prog : ∃ tail, w.code.drop pc = merkle i path ++ tail)
    (depth : w.stack.length ≤ 16)
    (budget : 6 + 500 * path.length ≤ gas) :
    ∃ m rem, runCancunFuel (merkleSteps path) ⟨w,gas,pc⟩ = .next
      ⟨{w with stack := merkleValue w.calldata i path :: w.stack, mem := m},
        rem,pc + (merkle i path).length⟩ ∧ gas - (6 + 500 * path.length) ≤ rem := by
  obtain ⟨tail, ht⟩ := prog
  change w.code.drop pc = (cLoad i ++ pathCode path (i+1)) ++ tail at ht
  rw [List.append_assoc] at ht
  have load := run_cLoad_at w pc gas i (by omega) ⟨_,ht⟩ (by omega) (by omega)
  let w' := {w with stack := cdValue w.calldata i :: w.stack}
  have rest : w'.code.drop (pc + (cLoad i).length) = pathCode path (i+1) ++ tail := by
    change w.code.drop _ = _
    rw [← List.drop_drop, ht, List.drop_left]
  obtain ⟨m, rem, run, hr⟩ := run_path path w' _ (gas-6) (i+1)
    (cdValue w.calldata i) w.stack (by omega) ⟨_,rest⟩ rfl depth (by omega)
  refine ⟨m, rem, ?_, by omega⟩
  rw [merkleSteps, runCancunFuel_add _ _ _ _ load, merkle, List.length_append, ← Nat.add_assoc]
  exact run

/-- Replacing any or all transaction siblings cannot specialize the executable.
The verifier contains only the positions and the branch orientations. -/
theorem merkle_program_independent (i : Nat) (p q : List MerkleStep256)
    (sides : p.map MerkleStep256.isRight = q.map MerkleStep256.isRight) :
    merkle i p = merkle i q := by
  have same (a b : List MerkleStep256) (j : Nat)
      (h : a.map MerkleStep256.isRight = b.map MerkleStep256.isRight) :
      pathCode a j = pathCode b j := by
    induction a generalizing b j with
    | nil => cases b <;> first | rfl | contradiction
    | cons s a ih =>
      cases b with
      | nil => contradiction
      | cons t b =>
        obtain ⟨fst, rest⟩ := List.cons.inj h
        change hashPair s.isRight j ++ pathCode a (j+1) =
          hashPair t.isRight j ++ pathCode b (j+1)
        rw [fst, ih b (j+1) rest]
  exact congrArg (cLoad i ++ ·) (same p q (i+1) sides)

/-- The last PUSH2 leaf and first PUSH32 sibling can be adjacent in calldata.
The executable still fits in 64 bytes despite using a 65,536-byte offset. -/
theorem merkle_wide_offset (cd : List UInt8) :
    let path := [MerkleStep256.mk default true]
    let frame := startFrame (merkle 2047 path) cd 506 (fun _ => 0) (fun _ => 0)
    frame.world.code.length ≤ 64 ∧
    ∃ m rem, runCancunFuel (merkleSteps path) frame =
      .next ⟨{frame.world with stack := [merkleValue cd 2047 path], mem := m},rem,
              (merkle 2047 path).length⟩ := by
  intro path frame
  have code : frame.world.code.drop 0 = merkle 2047 path ++ [] := (List.append_nil _).symm
  obtain ⟨m,r,h,_⟩ := run_merkle frame.world 0 506 2047 path (by decide)
    ⟨[],code⟩ (Nat.zero_le _) (by decide)
  rw [Nat.zero_add] at h
  exact ⟨by change (merkle 2047 path).length ≤ 64; decide, m,r,h⟩

end Aurora.Target.ChainPackage.CancunShell
end
