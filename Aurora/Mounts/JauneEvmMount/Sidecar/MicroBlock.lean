module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.JauneEvmMount.Sidecar.CompilerAndLayout

set_option autoImplicit false
set_option maxRecDepth 8192

public section

namespace Aurora.Mounts.JauneEvmMount

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Lift

namespace execSidecarMicroBlock

variable {inputs : List Fp251} {limit : Nat} {m : Nat → UInt8} {s : List EvmWord}

theorem empty :
    execSidecarMicroBlock inputs limit [] 0 0 m s m s := by
  intro pre post size gas reserve hs hg
  exact ⟨size, gas, hs, hg, by simp only [List.append_nil, runCancunFuel]⟩

private theorem fixed {code : List UInt8} {fee : Nat} {s' : List EvmWord}
    (step : ∀ pre post size gas, fee ≤ gas →
      jauneCancunStep (sidecarAt inputs (pre ++ code ++ post) pre.length gas m size s) =
        .next (sidecarAt inputs (pre ++ code ++ post) (pre ++ code).length (gas - fee) m size s')) :
    execSidecarMicroBlock inputs limit code 1 fee m s m s' := by
  intro pre post size gas reserve hs hg
  refine ⟨size, gas - fee, hs, by omega, ?_⟩
  rw [runCancunFuel, step pre post size gas (by omega)]
  rfl

theorem push (w : EvmWord) (h : s.length < maxStackDepth) :
    execSidecarMicroBlock inputs limit (emitPush32 w) 1 3 m s m (w :: s) := by
  apply fixed
  intro pre post size gas hg
  rw [List.length_append, emitPush32_length]
  exact jauneCancunStep_push _ 32 w (decodeCancunAt_push32 pre post w) h hg

private theorem decodeCancunAt_byte (pre post : List UInt8) (b : UInt8) :
    decodeCancunAt (pre ++ b :: post) pre.length =
      decodeCancunAt (b :: post) 0 := by
  exact decodeCancunAt_append pre (b :: post) 0

private theorem decode_51 (xs : List UInt8) :
    decodeCancunAt (0x51 :: xs) 0 = .mload := by
  unfold decodeCancunAt
  rw [ite_eq_right (by simp)]
  rfl

private theorem decode_52 (xs : List UInt8) :
    decodeCancunAt (0x52 :: xs) 0 = .mstore := by
  unfold decodeCancunAt
  rw [ite_eq_right (by simp)]
  rfl

private theorem decode_35 (xs : List UInt8) :
    decodeCancunAt (0x35 :: xs) 0 = .calldataload := by
  unfold decodeCancunAt
  rw [ite_eq_right (by simp)]
  rfl

private theorem decode_08 (xs : List UInt8) :
    decodeCancunAt (0x08 :: xs) 0 = .addmod := by
  unfold decodeCancunAt
  rw [ite_eq_right (by simp)]
  rfl

private theorem decode_09 (xs : List UInt8) :
    decodeCancunAt (0x09 :: xs) 0 = .mulmod := by
  unfold decodeCancunAt
  rw [ite_eq_right (by simp)]
  rfl

private theorem decode_03 (xs : List UInt8) :
    decodeCancunAt (0x03 :: xs) 0 = .sub := by
  unfold decodeCancunAt
  rw [ite_eq_right (by simp)]
  rfl

private theorem decode_17 (xs : List UInt8) :
    decodeCancunAt (0x17 :: xs) 0 = .orOp := by
  unfold decodeCancunAt
  rw [ite_eq_right (by simp)]
  rfl

private theorem decode_5f (xs : List UInt8) :
    decodeCancunAt (0x5f :: xs) 0 = .push 0 0#256 := by
  unfold decodeCancunAt
  rw [ite_eq_right (by simp)]
  rfl

theorem pushZero (h : s.length < maxStackDepth) :
    execSidecarMicroBlock inputs limit [0x5f] 1 2 m s m (0#256 :: s) := by
  apply fixed
  intro pre post size gas hg
  rw [List.length_append, List.append_assoc, List.singleton_append]
  exact jauneCancunStep_push _ 0 0#256
    ((decodeCancunAt_byte pre post 0x5f).trans (decode_5f post)) h hg

theorem sub (x y : EvmWord) :
    execSidecarMicroBlock inputs limit [0x03] 1 3 m (x :: y :: s) m ((x - y) :: s) := by
  apply fixed
  intro pre post size gas hg
  simp only [List.length_append, List.append_assoc, List.singleton_append, jauneCancunStep,
    sidecarAt, startFrame, decodeCancunAt_byte, decode_03, cancunApplyOp, gasVeryLow,
    decide_eq_true hg, ↓reduceIte]
  rfl

theorem bitOr (x y : EvmWord) :
    execSidecarMicroBlock inputs limit [0x17] 1 3 m (x :: y :: s) m ((x ||| y) :: s) := by
  apply fixed
  intro pre post size gas hg
  simp only [List.length_append, List.append_assoc, List.singleton_append, jauneCancunStep,
    sidecarAt, startFrame, decodeCancunAt_byte, decode_17, cancunApplyOp, gasVeryLow,
    decide_eq_true hg, ↓reduceIte]
  rfl

theorem addmod (x y p : EvmWord) :
    execSidecarMicroBlock inputs limit [0x08] 1 8 m (x :: y :: p :: s) m (evmAddmod x y p :: s) := by
  apply fixed
  intro pre post size gas hg
  simp only [List.length_append, List.append_assoc, List.singleton_append, jauneCancunStep,
    sidecarAt, startFrame, decodeCancunAt_byte, decode_08, cancunApplyOp, gasMid,
    decide_eq_true hg, ↓reduceIte]
  rfl

theorem mulmod (x y p : EvmWord) :
    execSidecarMicroBlock inputs limit [0x09] 1 8 m (x :: y :: p :: s) m (evmMulmod x y p :: s) := by
  apply fixed
  intro pre post size gas hg
  simp only [List.length_append, List.append_assoc, List.singleton_append, jauneCancunStep,
    sidecarAt, startFrame, decodeCancunAt_byte, decode_09, cancunApplyOp, gasMid,
    decide_eq_true hg, ↓reduceIte]
  rfl

private theorem readWordBE_encodeFp251Calldata :
    (xs : List Fp251) → (i : Nat) →
    readWordBE (fun k => (encodeFp251Calldata xs).getD k 0) (32 * i) =
      BitVec.ofNat 256 (vTapeGet fp251Ring xs i).val
  | [], i => by
    unfold readWordBE vTapeGet fp251Ring ModRing.ringModel ModRing.zero
    have hZ : readBytesBE (fun k => ([] : List UInt8).getD k 0) (32 * i) 32 = 0 := by
      apply readBytesBE_nat_eq _ 32 (32 * i) 0 (by decide)
      intro j _; simp
    rw [encodeFp251Calldata, hZ]; rfl
  | x :: xs, 0 => by
    unfold readWordBE vTapeGet
    simp only [Nat.mul_zero, List.getElem?_cons_zero, encodeFp251Calldata]
    have hLt : x.val < 2 ^ 256 := Nat.lt_trans x.lt p251_lt_word
    have hBytes : readBytesBE (fun k => (wordToBytes32BE (BitVec.ofNat 256 x.val) ++ encodeFp251Calldata xs).getD k 0) 0 32 =
        x.val := by
      apply readBytesBE_nat_eq _ 32 0 x.val hLt
      intro j hj
      simp only [Nat.zero_add, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by rw [wordToBytes32BE_length]; exact hj)]
      simp only [wordToBytes32BE, List.getElem?_map, List.getElem?_range hj, Option.map_some,
        Option.getD_some, wordByteBE_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]
      have hExp : (31 - j) * 8 = 8 * (32 - 1 - j) := by omega
      rw [hExp]
    rw [hBytes]
  | x :: xs, i + 1 => by
    unfold readWordBE vTapeGet
    simp only [List.getElem?_cons_succ, encodeFp251Calldata]
    have hShift : readBytesBE
        (fun k => (wordToBytes32BE (BitVec.ofNat 256 x.val) ++ encodeFp251Calldata xs).getD k 0)
        (32 * (i + 1)) 32 =
      readBytesBE (fun k => (encodeFp251Calldata xs).getD k 0) (32 * i) 32 := by
      apply readBytesBE_shift
      intro j _
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by rw [wordToBytes32BE_length]; omega)]
      rw [wordToBytes32BE_length, show 32 * (i + 1) + j - 32 = 32 * i + j by omega]
    rw [hShift]
    exact readWordBE_encodeFp251Calldata xs i

theorem calldata (i : Nat) (h : 32 * i < 2 ^ 256) :
    execSidecarMicroBlock inputs limit [0x35] 1 3 m (BitVec.ofNat 256 (32 * i) :: s)
      m (BitVec.ofNat 256 (vTapeGet fp251Ring inputs i).val :: s) := by
  apply fixed
  intro pre post size gas hg
  simp only [List.length_append, List.append_assoc, List.singleton_append, jauneCancunStep,
    sidecarAt, startFrame, decodeCancunAt_byte, decode_35, cancunApplyOp, gasVeryLow,
    decide_eq_true hg, ↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, readWordBE_encodeFp251Calldata]
  rfl

private theorem memSizeAfter_le_bound (cur off maxSlot : Nat)
    (hCur : cur ≤ 32 * maxSlot) (hOff : off + 32 ≤ 32 * maxSlot) :
    memorySizeAfterAccess cur off 32 ≤ 32 * maxSlot := by
  unfold memorySizeAfterAccess
  simp only [show (32 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
  have h1 : ceilDiv cur 32 ≤ maxSlot := by
    have := ceilDiv_le_of_le (d := 32) hCur
    rwa [ceilDiv_32_mul] at this
  have h2 : ceilDiv (off + 32) 32 ≤ maxSlot := by
    have := ceilDiv_le_of_le (d := 32) hOff
    rwa [ceilDiv_32_mul] at this
  have hMax : Nat.max (ceilDiv cur 32) (ceilDiv (off + 32) 32) ≤ maxSlot := Nat.max_le.mpr ⟨h1, h2⟩
  omega

private theorem memExp_telescope (cur next bound : Nat)
    (hLe1 : cur ≤ next) (hLe2 : next ≤ bound) :
    calcMemoryGasCost next - calcMemoryGasCost cur + (calcMemoryGasCost bound - calcMemoryGasCost next) =
      calcMemoryGasCost bound - calcMemoryGasCost cur := by
  have h1 := calcMemoryGasCost_mono hLe1
  have h2 := calcMemoryGasCost_mono hLe2
  omega

private theorem memory {b : UInt8} {off : Nat} {m' : Nat → UInt8} {s' : List EvmWord}
    (h : off + 32 ≤ 32 * limit)
    (step : ∀ pre post size gas, 3 + memoryExpansionCost size off 32 ≤ gas →
      jauneCancunStep (sidecarAt inputs (pre ++ b :: post) pre.length gas m size s) =
        .next (sidecarAt inputs (pre ++ b :: post) (pre.length + 1)
          (gas - (3 + memoryExpansionCost size off 32)) m' (memorySizeAfterAccess size off 32) s')) :
    execSidecarMicroBlock inputs limit [b] 1 3 m s m' s' := by
  intro pre post size gas reserve hs hg
  have h₁ := memorySizeAfterAccess_ge size off 32
  have h₂ := memSizeAfter_le_bound size off limit hs h
  have htel := memExp_telescope _ _ _ h₁ h₂
  have hgas : 3 + memoryExpansionCost size off 32 ≤ gas := by
    unfold memoryExpansionCost
    omega
  refine ⟨_, gas - (3 + memoryExpansionCost size off 32), h₂, ?_, ?_⟩
  · unfold memoryExpansionCost
    omega
  · rw [List.length_append, List.append_assoc, List.singleton_append, runCancunFuel,
        step pre post size gas hgas]
    rfl

theorem load (off : Nat) (h : off + 32 ≤ 32 * limit) (hLt : off < 2 ^ 256) :
    execSidecarMicroBlock inputs limit [0x51] 1 3 m (BitVec.ofNat 256 off :: s)
      m (readWordBE m off :: s) := by
  apply memory h
  intro pre post size gas hg
  simp only [jauneCancunStep, sidecarAt, startFrame, decodeCancunAt_byte, decode_51,
    cancunApplyOp, EvmMem.loadWord, gasVeryLow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]
  exact ite_eq_left (decide_eq_true hg)

theorem store (off : Nat) (w : EvmWord) (h : off + 32 ≤ 32 * limit) (hLt : off < 2 ^ 256) :
    execSidecarMicroBlock inputs limit [0x52] 1 3 m (BitVec.ofNat 256 off :: w :: s)
      (writeWordBE m off w) s := by
  apply memory h
  intro pre post size gas hg
  simp only [jauneCancunStep, sidecarAt, startFrame, decodeCancunAt_byte, decode_52,
    cancunApplyOp, EvmMem.storeWord, gasVeryLow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]
  exact ite_eq_left (decide_eq_true hg)

/-- The flag read on a fresh frame pays for expansion from zero active bytes. -/
theorem zeroSlotRead :
    execSidecarMicroBlock [] 1 [0x5f, 0x51] 2 5 (fun _ => 0) [] (fun _ => 0) [0#256] :=
  (pushZero (s := []) (by decide)).seq (load 0 (by decide) (by decide))

end execSidecarMicroBlock

end Aurora.Mounts.JauneEvmMount
