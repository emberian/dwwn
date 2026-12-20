module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.ChainSponge

/-! Byte layout of a Merkle node at a Keccak-256 syscall boundary. -/

set_option autoImplicit false
public section

namespace Aurora.Target.ChainPackage

open Aurora.Prelude Aurora.Exec.KeccakDuplexMerkle

private def sliced (x : UInt64) (k : Nat) : UInt64 :=
  (x >>> UInt64.ofNat k).toUInt8.toUInt64 <<< UInt64.ofNat k

private theorem slice_bit (x : UInt64) (k i : Nat) (hk : k < 64) (hi : i < 64) :
    (sliced x k).toBitVec.getLsbD i =
      (decide (k ≤ i ∧ i < k + 8) && x.toBitVec.getLsbD i) := by
  have ht : (UInt64.ofNat k).toNat % 64 = k := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : k < 2^64), Nat.mod_eq_of_lt hk]
  change (((((x.toBitVec >>> ((UInt64.ofNat k).toNat % 64))).setWidth 8).setWidth 64) <<<
    ((UInt64.ofNat k).toNat % 64)).getLsbD i = _
  rw [ht]
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    hi, decide_true, Bool.true_and]
  by_cases hlo : i < k
  · simp [hlo, Nat.not_le.mpr hlo]
  · have hsub : i-k < 64 := by omega
    have hrest : i-k < 8 ↔ i < k+8 := by omega
    simp [hlo, hsub, hrest, Nat.le_of_not_lt hlo, Nat.add_sub_of_le (Nat.le_of_not_lt hlo)]

private theorem merge_slices (x : UInt64) :
    (sliced x 0 ^^^ sliced x 8 ^^^ sliced x 16 ^^^ sliced x 24 ^^^
      sliced x 32 ^^^ sliced x 40 ^^^ sliced x 48 ^^^ sliced x 56) = x := by
  have cover : ∀ (i : Fin 64) (b : Bool),
      let atBit (k : Nat) := decide (k ≤ i.val ∧ i.val < k + 8) && b
      (atBit 0 ^^ atBit 8 ^^ atBit 16 ^^ atBit 24 ^^
        atBit 32 ^^ atBit 40 ^^ atBit 48 ^^ atBit 56) = b := by decide +kernel
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp (disch := first | assumption | decide) only [UInt64.toBitVec_xor, BitVec.getLsbD_xor, slice_bit]
  exact cover ⟨i, hi⟩ (x.toBitVec.getLsbD i)

private theorem xor_twice (s : KState) (x y : UInt64) :
    ∀ i, i < 8 → xorRateLaneK (xorRateLaneK s i x) i y = xorRateLaneK s i (x ^^^ y) := by
  simp only [Nat.forall_lt_succ_left, Nat.not_lt_zero, false_implies, forall_const, and_true]
  simp only [xorRateLaneK, UInt64.xor_assoc, and_self]

private def laneXor (b : ByteArray) (j : Nat) : UInt64 :=
  ((byteGetD b j).toUInt64 <<< 0) ^^^ ((byteGetD b (j+1)).toUInt64 <<< 8) ^^^
    ((byteGetD b (j+2)).toUInt64 <<< 16) ^^^ ((byteGetD b (j+3)).toUInt64 <<< 24) ^^^
    ((byteGetD b (j+4)).toUInt64 <<< 32) ^^^ ((byteGetD b (j+5)).toUInt64 <<< 40) ^^^
    ((byteGetD b (j+6)).toUInt64 <<< 48) ^^^ ((byteGetD b (j+7)).toUInt64 <<< 56)

private theorem absorb_lane (b : ByteArray) (j : Nat) (s : KState) (hj : j < 8) :
    absorbTailBytesLoop b 0 (8*j) 65 s =
    absorbTailBytesLoop b 0 (8*(j+1)) 65 (xorRateLaneK s j (laneXor b (8*j))) := by
  have quo (k : Nat) (h : k < 8) : (8*j+k)/8 = j := by omega
  have rem (k : Nat) (h : k < 8) : (8*j+k)%8 = k := by omega
  iterate 8 rw [absorbTailBytesLoop, dite_eq_left (by omega)]
  simp (disch := decide) only [Nat.zero_add, Nat.add_assoc, Nat.reduceAdd,
    Nat.mul_div_cancel_left, Nat.mul_mod_right, quo, rem,
    Nat.mul_succ, xor_twice _ _ _ j hj]
  rfl

private def limbs (x : Hash256) : List UInt8 :=
  [x.w0,x.w1,x.w2,x.w3].flatMap chainWordLE

private theorem push_limb (b : ByteArray) (w : UInt64) :
    (b
      |>.push w.toUInt8 |>.push (w >>> 8).toUInt8
      |>.push (w >>> 16).toUInt8 |>.push (w >>> 24).toUInt8
      |>.push (w >>> 32).toUInt8 |>.push (w >>> 40).toUInt8
      |>.push (w >>> 48).toUInt8 |>.push (w >>> 56).toUInt8).data.toList =
      b.data.toList ++ chainWordLE w := by
  simp only [ByteArray.data_push, Array.toList_push, List.append_assoc]
  rfl

private theorem limbs_eq (x : Hash256) : (hash256ToBytes x).data.toList = limbs x := by
  delta hash256ToBytes
  dsimp only
  simp only [push_limb, limbs, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.append_assoc]
  rfl

private theorem flatten (x y : Hash256) :
    (hash256ToBytes x ++ hash256ToBytes y).push 1 =
      ByteArray.mk (limbs x ++ limbs y ++ [1]).toArray := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp only [ByteArray.data_push, Array.toList_push, ByteArray.toList_data_append, limbs_eq]

private theorem read_shift (w : UInt64) (xs : List UInt8) (i : Nat) :
    byteGetD ⟨(chainWordLE w ++ xs).toArray⟩ (8+i) = byteGetD ⟨xs.toArray⟩ i := by
  have hsize : (ByteArray.mk (chainWordLE w ++ xs).toArray).size = 8 + xs.length := by
    change (chainWordLE w ++ xs).length = _
    rw [List.length_append, chainWordLE, List.length_map, List.length_range]
  have hs : (ByteArray.mk xs.toArray).size = xs.length := rfl
  by_cases hi : i < xs.length
  · rw [byteGetD, dite_eq_left (by rw [hsize]; omega),
      byteGetD, dite_eq_left (by rw [hs]; omega)]
    change (chainWordLE w ++ xs).toArray[8+i]'_ = xs.toArray[i]'_
    rw [List.getElem_toArray, List.getElem_toArray, List.getElem_append_right (by
      rw [chainWordLE, List.length_map, List.length_range]
      omega)]
    simp only [chainWordLE, List.length_map, List.length_range, Nat.add_sub_cancel_left]
  · rw [byteGetD, dite_eq_right (by rw [hsize]; omega),
      byteGetD, dite_eq_right (by rw [hs]; omega)]

private def msg (ws : List UInt64) : ByteArray := ⟨(ws.flatMap chainWordLE ++ [1]).toArray⟩

private theorem lane_nth (ws : List UInt64) (j : Nat) (w : UInt64) (h : ws[j]? = some w) :
    laneXor (msg ws) (8*j) = w := by
  induction ws generalizing j with
  | nil => contradiction
  | cons x xs ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst x
      simp only [msg, List.flatMap_cons, List.append_assoc]
      exact merge_slices w
    | succ j =>
      rw [List.getElem?_cons_succ] at h
      rw [← ih j h]
      simp only [msg, List.flatMap_cons, List.append_assoc, Nat.mul_succ, Nat.add_comm _ 8,
        laneXor, Nat.add_assoc, read_shift]

private theorem last_byte (ws : List UInt64) : byteGetD (msg ws) (8*ws.length) = 1 := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    rw [msg, List.length_cons, Nat.mul_succ, Nat.add_comm _ 8, List.flatMap_cons,
      List.append_assoc, read_shift]
    exact ih

private theorem absorb_payload (x y : Hash256) :
    let b := msg [x.w0,x.w1,x.w2,x.w3,y.w0,y.w1,y.w2,y.w3]
    absorbTailBytesLoop b 0 0 65 zeroKState =
      { zeroKState with
        a00 := x.w0, a01 := x.w1, a02 := x.w2, a03 := x.w3,
        a04 := y.w0, a05 := y.w1, a06 := y.w2, a07 := y.w3,
        a08 := 1 } := by
  intro b
  have endByte : byteGetD b 64 = 1 := last_byte [x.w0,x.w1,x.w2,x.w3,y.w0,y.w1,y.w2,y.w3]
  have lane := lane_nth [x.w0,x.w1,x.w2,x.w3,y.w0,y.w1,y.w2,y.w3]
  change absorbTailBytesLoop b 0 (8*0) 65 zeroKState = _
  rw [absorb_lane b 0 _ (by decide), absorb_lane b 1 _ (by decide),
    absorb_lane b 2 _ (by decide), absorb_lane b 3 _ (by decide),
    absorb_lane b 4 _ (by decide), absorb_lane b 5 _ (by decide),
    absorb_lane b 6 _ (by decide), absorb_lane b 7 _ (by decide),
    absorbTailBytesLoop, dite_eq_left (by decide),
    absorbTailBytesLoop, dite_eq_right (by decide)]
  rw [lane 0 x.w0 rfl, lane 1 x.w1 rfl, lane 2 x.w2 rfl, lane 3 x.w3 rfl,
    lane 4 y.w0 rfl, lane 5 y.w1 rfl, lane 6 y.w2 rfl, lane 7 y.w3 rfl]
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.zero_add, endByte,
    xorRateLaneK, zeroKState, UInt64.zero_xor]
  rfl

private def tailState (b : ByteArray) (p : KState × Nat) :=
  let s := absorbTailBytesLoop b p.2 0 (b.size-p.2) p.1
  let t := xorRateLaneK s ((b.size-p.2)/8) (1 <<< UInt64.ofNat (((b.size-p.2)%8)*8))
  { t with a16 := t.a16 ^^^ 0x8000000000000000 }

private def hashOutput (s : KState) : Hash256 :=
  let v := keccakF1600 s
  ⟨v.a00,v.a01,v.a02,v.a03⟩

private theorem one_block (b : ByteArray) (h : b.size = 65) :
    keccak256Bytes b = hashOutput (xorRateLaneK (xorRateLaneK
      (absorbTailBytesLoop b 0 0 65 zeroKState) 8 0x100) 16 0x8000000000000000) := by
  have first : absorbFullBlocksLoop b 0 zeroKState = (zeroKState,0) := by
    rw [absorbFullBlocksLoop, dite_eq_right (by rw [h]; decide)]
  refine congrArg hashOutput (show tailState b (absorbFullBlocksLoop b 0 zeroKState) = _ from ?_)
  rw [first]
  simp only [tailState, h, Nat.sub_zero]
  rfl

/-- The last message byte is 0x01. The syscall supplies a second 0x01
as the beginning of Keccak padding. These occupy adjacent bytes of lane 8. -/
theorem keccak_chainWords_payload (x y : Hash256) :
    keccak256Bytes ⟨(([x.w0,x.w1,x.w2,x.w3,y.w0,y.w1,y.w2,y.w3].flatMap chainWordLE) ++ [1]).toArray⟩ =
      defaultCompress256 x y := by
  refine Eq.trans (one_block (msg [x.w0,x.w1,x.w2,x.w3,y.w0,y.w1,y.w2,y.w3]) rfl) ?_
  rw [absorb_payload]
  let s := { zeroKState with
    a00 := x.w0, a01 := x.w1, a02 := x.w2, a03 := x.w3,
    a04 := y.w0, a05 := y.w1, a06 := y.w2, a07 := y.w3,
    a08 := 1 }
  have pad : xorRateLaneK (xorRateLaneK s 8 0x100) 16 0x8000000000000000 =
      { s with a08 := 0x101, a16 := 0x8000000000000000 } := by
    simp only [s, zeroKState, xorRateLaneK, UInt64.zero_xor,
      show ((1 : UInt64) ^^^ 0x100) = 0x101 by decide +kernel]
  exact congrArg hashOutput pad

theorem keccak_merkle_payload (x y : Hash256) :
    keccak256Bytes ((hash256ToBytes x ++ hash256ToBytes y).push 1) =
      defaultCompress256 x y := by
  refine Eq.trans (congrArg keccak256Bytes (flatten x y)) ?_
  rw [limbs, limbs, ← List.flatMap_append]
  exact keccak_chainWords_payload x y

theorem chainWordLE_inj {x y : UInt64} (h : chainWordLE x = chainWordLE y) : x = y := by
  have recover (z : UInt64) : laneXor (msg [z]) 0 = z := lane_nth [z] 0 z rfl
  rw [← recover x, ← recover y]
  simp only [msg, List.flatMap_cons, List.flatMap_nil, h]

theorem hash256ToBytes_chain (x : Hash256) :
    (hash256ToBytes x).data.toList = [x.w0,x.w1,x.w2,x.w3].flatMap chainWordLE :=
  limbs_eq x

theorem hash256ToBytes_chain_size (x : Hash256) : (hash256ToBytes x).size = 32 := by
  rw [← ByteArray.size_data, ← Array.length_toList, hash256ToBytes_chain]
  rfl

end Aurora.Target.ChainPackage
end
