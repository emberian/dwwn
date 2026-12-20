module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.JauneEvmMount.Runtime

set_option autoImplicit false
set_option maxRecDepth 8192

public section

namespace Aurora.Mounts.JauneEvmMount

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Lift

/-- Emit a 33-byte `PUSH32` instruction (`0x7f` followed by 32 big-endian bytes). -/
@[expose] def emitPush32 (w : EvmWord) : List UInt8 :=
  0x7f :: wordToBytes32BE w

theorem wordToBytes32BE_length (w : EvmWord) : (wordToBytes32BE w).length = 32 := by
  simp [wordToBytes32BE]

theorem emitPush32_length (w : EvmWord) : (emitPush32 w).length = 33 := by
  simp [emitPush32, wordToBytes32BE_length]

private theorem list_getD_append_mid (pre mid post : List UInt8) (i : Nat) (hi : i < mid.length) :
    (pre ++ mid ++ post).getD (pre.length + i) 0 = mid.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_right (Nat.le_add_right _ _)]
  rw [show pre.length + i - pre.length = i by omega]
  rw [List.getElem?_append_left hi]

theorem decodeCancunAt_push32 (pre post : List UInt8) (w : EvmWord) :
    decodeCancunAt (pre ++ emitPush32 w ++ post) pre.length = .push 32 w := by
  have hLen : ¬ (pre ++ emitPush32 w ++ post).length ≤ pre.length := by
    simp only [List.length_append, emitPush32_length] <;> omega
  unfold decodeCancunAt
  rw [ite_eq_right hLen]
  have hOp : (pre ++ emitPush32 w ++ post).getD pre.length 0 = 0x7f := by
    simp [emitPush32]
  rw [hOp]
  have hBytes : readBytesBE (fun i => (pre ++ emitPush32 w ++ post).getD i 0) (pre.length + 1) 32 = w.toNat := by
    apply readBytesBE_nat_eq _ 32 (pre.length + 1) w.toNat w.isLt
    intro j hj
    have hAt : (pre ++ emitPush32 w ++ post).getD (pre.length + 1 + j) 0 = wordByteBE w j := by
      have hMid := list_getD_append_mid pre (emitPush32 w) post (1 + j)
        (by rw [emitPush32_length] <;> omega)
      rw [show pre.length + 1 + j = pre.length + (1 + j) by omega, hMid]
      rw [Nat.add_comm 1 j]
      simp only [emitPush32, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
        wordToBytes32BE, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]
    rw [hAt, wordByteBE_toNat]
    have hExp : (31 - j) * 8 = 8 * (32 - 1 - j) := by omega
    rw [hExp]
  change CancunOp.push 32 (BitVec.ofNat 256
    (readBytesBE (fun i => (pre ++ emitPush32 w ++ post).getD i 0) (pre.length + 1) 32)) = _
  rw [hBytes, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem jauneCancunStep_push (s : CancunState) (width : Nat) (imm : EvmWord)
    (hd : decodeCancunAt s.world.code s.pc = .push width imm)
    (room : s.world.stack.length < maxStackDepth)
    (cost : (if width == 0 then gasBase else gasVeryLow) ≤ s.gasRem) :
    jauneCancunStep s =
      .next ⟨{s.world with stack := imm :: s.world.stack},
        s.gasRem - (if width == 0 then gasBase else gasVeryLow), s.pc + 1 + width⟩ := by
  simp only [jauneCancunStep, hd, cancunApplyOp, decide_eq_true room,
    decide_eq_true cost, ↓reduceIte]

end Aurora.Mounts.JauneEvmMount

end
