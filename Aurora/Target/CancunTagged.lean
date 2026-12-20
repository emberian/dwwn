module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.CancunHashPair

set_option autoImplicit false
set_option maxRecDepth 8192
public section
namespace Aurora.Target.ChainPackage.CancunShell
open Aurora.Mounts.JauneEvmMount


/-- PUSH8 puts the eight tag bytes in the low-order end of the word.
Shift them to the front of the final MSTORE so that KECCAK256 reads
exactly the little-endian tag, with no trailing zero padding. -/
private abbrev tag : EvmWord := 0x41524f5255410000

private theorem slice_tag (m : EvmMem) (x y : EvmWord) :
    sliceBytes (((m.storeWord 32 y).storeWord 0 x).storeWord 64 (evmShl 192 tag)).bytes 0 72 =
      wordToBytes32BE x ++ wordToBytes32BE y ++ chainWordLE 0x4155524f5241 := by
  rw [slice_split _ 0 64 8, slice_pair_of _ x y]
  · rfl
  · intro i hi
    simp only [EvmMem.storeWord, writeWordBE, Nat.not_le_of_lt hi, false_and, ↓reduceIte]
    exact pair_read m x y i hi

private theorem push_tag (w : CancunWorld) (pc gas : Nat) (tail : List UInt8)
    (prog : w.code.drop pc = [0x67,0x41,0x52,0x4f,0x52,0x55,0x41,0,0,0x60,192,0x1b] ++ tail)
    (depth : w.stack.length ≤ 16) (budget : 9 ≤ gas) :
    runCancunFuel 3 ⟨w,gas,pc⟩ =
      .next ⟨{w with stack := evmShl 192 tag :: w.stack},gas-9,pc+12⟩ := by
  have hle : pc ≤ w.code.length := by
    by_cases h : pc ≤ w.code.length
    · exact h
    rw [List.drop_eq_nil_of_le (by omega)] at prog
    contradiction
  have dec (j : Nat) := decode_here w.code pc j _ prog hle
  have d11 : decodeCancunAt w.code (pc+11) = .shl := (dec 11).trans rfl
  have d0 : decodeCancunAt w.code pc = .push 8 tag := by
    refine (dec 0).trans ?_
    let code : List UInt8 := [0x67,0x41,0x52,0x4f,0x52,0x55,0x41,0,0,0x60,192,0x1b] ++ tail
    change CancunOp.push 8 (BitVec.ofNat 256 (readBytesBE (fun i => code.getD i 0) 1 8)) = _
    simp only [code, readBytesBE, Nat.reduceAdd, List.cons_append, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    decide +kernel
  have d9 : decodeCancunAt w.code (pc+9) = .push 1 192 := (dec 9).trans rfl
  rw [after_push 2 w pc gas 8 tag d0 (by decide)
        (by unfold maxStackDepth; omega) (by omega),
      after_push 1 {w with stack := tag :: w.stack} (pc+9) (gas-3) 1 192
        d9 (by decide) (by change w.stack.length+1 < 1024; omega) (by omega)]
  simp only [runCancunFuel, jauneCancunStep, Nat.add_assoc, Nat.reduceAdd, d11,
    cancunApplyOp, gasVeryLow, Nat.sub_sub, decide_eq_true (show 3 ≤ gas-6 by omega), ↓reduceIte]

/-- Execute the exact 72-byte tagged transcript hash. The output is
independent of all incoming scratch bytes. The caller's remaining stack,
storage, caller identity and other frame fields remain intact. -/
theorem run_hashTagged (w : CancunWorld) (pc gas : Nat)
    (x y : EvmWord) (xs : List EvmWord)
    (prog : ∃ tail, w.code.drop pc = hashTagged ++ tail)
    (stk : w.stack = y :: x :: xs) (depth : xs.length ≤ 16) (budget : 200 ≤ gas) :
    ∃ m rem, runCancunFuel 12 ⟨w,gas,pc⟩ =
      .next ⟨{w with stack := hashTaggedValue x y :: xs, mem := m},
        rem,pc + hashTagged.length⟩ ∧ gas - 200 ≤ rem := by
  obtain ⟨tail, ht⟩ := prog
  rw [hashTagged, List.append_assoc] at ht
  obtain ⟨r₁, stores, hr₁⟩ := run_storePair w pc gas x y xs _ ht stk depth (by omega)
  let w₁ := {w with stack := xs, mem := (w.mem.storeWord 32 y).storeWord 0 x}
  have h₁ : w₁.code.drop (pc+6) =
      [0x67,0x41,0x52,0x4f,0x52,0x55,0x41,0,0,0x60,192,0x1b] ++
      ([0x60,64,0x52,0x60,72,0x60,0,0x20] ++ tail) := by
    rw [← List.drop_drop]
    exact (congrArg (List.drop 6) ht).trans rfl
  have push := push_tag w₁ _ r₁ _ h₁ depth (by omega)
  let w₂ := {w₁ with stack := evmShl 192 tag :: xs}
  have h₂ : w₂.code.drop (pc+18) = [0x60,64,0x52,0x60,72,0x60,0,0x20] ++ tail := by
    have e := congrArg (List.drop 12) h₁
    rw [List.drop_drop] at e
    exact e.trans rfl
  have hle : pc+18 ≤ w₂.code.length := by
    by_cases h : pc+18 ≤ w₂.code.length
    · exact h
    rw [List.drop_eq_nil_of_le (by omega)] at h₂
    contradiction
  have dec (j : Nat) := decode_here w₂.code (pc+18) j _ h₂ hle
  obtain ⟨r₂, store, hr₂⟩ := run_store 3 w₂ (pc+18) (r₁-9) 64 (evmShl 192 tag) xs
    ((dec 0).trans rfl) ((dec 2).trans rfl) rfl (by omega) (by decide) (by omega)
  let w₃ := {w₂ with stack := xs, mem := w₂.mem.storeWord 64 (evmShl 192 tag)}
  have h₃ : w₃.code.drop (pc+21) = [0x60,72,0x60,0,0x20] ++ tail := by
    have e := congrArg (List.drop 3) h₂
    rw [List.drop_drop] at e
    exact e.trans rfl
  obtain ⟨m,r,run,hg⟩ := run_hash w₃ _ r₂ 72 tail (by decide) h₃ depth (by omega)
  refine ⟨m,r,?_,by omega⟩
  have slice : sliceBytes w₃.mem.bytes 0 72 = _ := slice_tag w.mem x y
  rw [slice] at run
  rw [show 12 = 4 + (3 + 5) by rfl, runCancunFuel_add 4 8 _ _ stores,
    runCancunFuel_add 3 5 _ _ push, store]
  exact run

end Aurora.Target.ChainPackage.CancunShell
end
