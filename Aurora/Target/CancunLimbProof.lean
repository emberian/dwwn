module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.CancunPackedHash
public import Aurora.Target.CancunLimb

/-! Decode a packed word exactly and relate the single-leaf squeeze to
the common chain transcript. All shifts and byte indices are bounded. -/
set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage.CancunShell
open Aurora.Prelude Aurora.Mounts.JauneEvmMount Aurora.Exec.KeccakDuplexMerkle

@[expose] def laneAt (h : Hash256) (j : Fin 4) : UInt64 :=
  [h.w0,h.w1,h.w2,h.w3][j.val]'j.isLt

private theorem readPacked (h : Hash256) (j : Fin 4) (n : Nat) (hn : n < 8) :
    wordByteBE (packWord h) (8*j.val+n) =
      (laneAt h j >>> UInt64.ofNat (8*n)).toUInt8 := by
  have hi : 8*j.val + n < 32 := by omega
  have hs : ∀ w, (chainWordLE w).length = 8 := by intro w; simp [chainWordLE]
  have byte (w : UInt64) : (chainWordLE w)[n]? =
      some ((w >>> UInt64.ofNat (8*n)).toUInt8) := by
    rw [chainWordLE, List.getElem?_map, List.getElem?_range hn]; rfl
  apply Option.some.inj
  have atIdx := congrArg (fun bs => bs[8*j.val+n]?) (wordToBytes_packWord h)
  simp only [wordToBytes32BE, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, packHash_eq, List.append_assoc] at atIdx
  rw [atIdx]
  match j with
  | 0 =>
    rw [show 8*(0 : Fin 4).val+n = n by simp]
    rw [List.getElem?_append_left (by rw [hs]; exact hn)]
    exact byte _
  | 1 =>
    change (chainWordLE h.w0 ++ _)[8+n]? = _
    rw [List.getElem?_append_right (by rw [hs]; omega), hs, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [hs]; exact hn)]
    exact byte _
  | 2 =>
    change (chainWordLE h.w0 ++ _)[16+n]? = _
    rw [List.getElem?_append_right (by rw [hs]; omega), hs,
      List.getElem?_append_right (by rw [hs]; omega), hs, show 16+n-8-8 = n by omega,
      List.getElem?_append_left (by rw [hs]; exact hn)]
    exact byte _
  | 3 =>
    change (chainWordLE h.w0 ++ _)[24+n]? = _
    rw [List.getElem?_append_right (by rw [hs]; omega), hs,
      List.getElem?_append_right (by rw [hs]; omega), hs,
      List.getElem?_append_right (by rw [hs]; omega), hs, show 24+n-8-8-8 = n by omega]
    exact byte _

private theorem readByte (h : Hash256) (j : Fin 4) (n : Nat) (hn : n < 8) :
    evmByte (BitVec.ofNat 256 (8*j.val+n)) (packWord h) =
    (((laneAt h j).toBitVec >>> (8*n)).setWidth 8).setWidth 256 := by
  have hi : 8*j.val+n < 32 := by omega
  rw [evmByte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ite_eq_left hi,
    ← wordByteBE_toNat, readPacked h j n hn]
  have ht : (UInt64.ofNat (8*n)).toNat % 64 = 8*n := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  conv => rhs; rw [← ht]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  rfl

private theorem laneValue_bit (h : Hash256) (j : Fin 4) (n i : Nat)
    (hn : n ≤ 8) (hi : i < 256) :
    (laneValue (packWord h) j n).getLsbD i =
      (decide (i < 8*n) && (laneAt h j).toBitVec.getLsbD i) := by
  induction n with
  | zero => simp [laneValue]
  | succ n ih =>
    rw [laneValue, BitVec.getLsbD_or, ih (by omega), evmShl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega), readByte h j n (by omega)]
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      hi, decide_true, Bool.true_and]
    by_cases hs : i < 8*n
    · simp [hs, show i < 8*(n+1) by omega]
    · simp [hs, Nat.add_sub_of_le (Nat.le_of_not_lt hs), show i-8*n < 256 by omega,
        show i-8*n < 8 ↔ i < 8*(n+1) by omega]

theorem limbValue_pack (h : Hash256) (j : Fin 4) :
    limbValue (packWord h) j = BitVec.ofNat 256 (laneAt h j).toNat := by
  have ext : BitVec.ofNat 256 (laneAt h j).toNat = (laneAt h j).toBitVec.setWidth 256 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, UInt64.toNat_toBitVec]
  rw [ext, limbValue]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [laneValue_bit _ _ _ _ (by decide) hi, BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and]
  by_cases hb : i < 64
  · rw [decide_eq_true hb, Bool.true_and]
  · rw [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt hb), Bool.and_false]

/-- The 72-byte tagged challenge matches the shared dynamic-shell transcript
for the four words of the old leaf. -/
theorem taggedFrame (h : Hash256) :
    wordToBytes32BE squeezePrefix ++ wordToBytes32BE (packWord h) ++ chainWordLE 0x4155524f5241 =
      (chainFrame [h.w0,h.w1,h.w2,h.w3,0x4155524f5241] 0).data.toList := by
  have hdr : wordToBytes32BE squeezePrefix =
      [0x3130305346525541,0,1,5].flatMap chainWordLE := by decide +kernel
  have frame : Aurora.Core.Syntax.spongeFrame [h.w0,h.w1,h.w2,h.w3,0x4155524f5241] 0 =
      [0x3130305346525541,0,1,5,h.w0,h.w1,h.w2,h.w3,0x4155524f5241] := by
    rw [Aurora.Core.Syntax.spongeFrame]
    have zero : Aurora.Core.ABT.encodeNatLimbs 0 = [0] := by decide +kernel
    have five : Aurora.Core.ABT.encodeNatLimbs 5 = [1,5] := by decide +kernel
    rw [zero, show [h.w0,h.w1,h.w2,h.w3,0x4155524f5241].length = 5 by rfl, five]
    rfl
  rw [hdr, wordToBytes_packWord, packHash_eq, chainFrame, frame]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

theorem squeezeValue_pack (h : Hash256) :
    squeezeValue (packWord h) = BitVec.ofNat 256
      (onChainSponge [h.w0,h.w1,h.w2,h.w3,0x4155524f5241] 0).toNat := by
  rw [squeezeValue, hashTaggedValue, taggedFrame]
  have hash (b : ByteArray) : keccakSlice b.data.toList = packWord (keccak256Bytes b) := by
    rw [keccakSlice, Array.toArray_toList]
    rfl
  rw [hash, limbValue_pack]
  rfl
end Aurora.Target.ChainPackage.CancunShell
end
