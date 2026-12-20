module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveCpiSteps

/-! Successive ranges of the C request. Each proof follows the instructions
in the mounted program and composes with an arbitrary continuation. -/

set_option autoImplicit false
set_option maxRecDepth 2048
public section
namespace Aurora.Target.ChainPackage.TokenCpi
open Aurora.Lift Aurora.Mounts.SvmMount Aurora.Target.SbpfV3 AgaveCursor

variable {b st : ByteArray} {r : Bank} {ix : Nat} {a : Nat → Nat}
    {tail : List SbpfInsn} {Q : UInt32 → Bank → ByteArray → Prop}

/-- The actual packed SolInstruction in VM memory, including metadata and
the address of the ten-byte instruction starting seven bytes into its word. -/
@[expose] def writeHeader (a : Nat → Nat) (st : ByteArray) : ByteArray :=
  let s := put st 0 (addr (a 7) + 8)
  let s := put s 8 (ptr 40)
  let s := put s 16 6
  let s := put s 24 (ptr 479)
  put s 32 10

theorem header_requests (h : Layout r b st a ix)
    (k : ∀ r', Layout r' b (writeHeader a st) a ix → Requests tail r' b (writeHeader a st) Q) :
    Requests (header ++ tail) r b st Q := by
  have hs := h.stackSize
  refine TokenCpi.record .r1 7 (a 7) (by decide) h.stackTop hs (h.saved 7 (by decide)) ?_
  refine write_ptr 8 0 (by decide) ?_ hs ?_
  · exact h.stackTop
  refine stack .r2 metas (by decide) ?_ ?_
  · exact h.stackTop
  refine store .r2 8 (by decide) ?_ ?_ ?_
  · exact h.stackTop
  · simp only [put, size_storeLE64]; exact hs
  apply immediate
  refine store .r2 16 (by decide) ?_ ?_ ?_
  · exact h.stackTop
  · simp only [put, size_storeLE64]; exact hs
  refine stack .r2 (packet + 7) (by decide) ?_ ?_
  · exact h.stackTop
  refine store .r2 24 (by decide) ?_ ?_ ?_
  · exact h.stackTop
  · simp only [put, size_storeLE64]; exact hs
  apply immediate
  refine store .r2 32 (by decide) ?_ ?_ ?_
  · exact h.stackTop
  · simp only [put, size_storeLE64]; exact hs
  apply k
  unfold writeHeader
  exact (((((h.write 0 _ (by decide)).write 8 _ (by decide)).write 16 _ (by decide)).write
    24 _ (by decide)).write 32 _ (by decide)).regs rfl rfl rfl

/-- The only signed seed vector is [state.key, bump]. -/
@[expose] def writeSeeds (a : Nat → Nat) (st : ByteArray) : ByteArray :=
  let s := put st 496 (addr (a 0) + 8)
  let s := put s 504 32
  let s := put s 512 (addr (a 0) + 88 + 8)
  put s 520 1

theorem seed_requests (h : Layout r b st a ix)
    (k : ∀ r', Layout r' b (writeSeeds a st) a ix → Requests tail r' b (writeSeeds a st) Q) :
    Requests (pdaSeeds .r8 8 ++ tail) r b st Q := by
  have hs := h.stackSize
  refine TokenCpi.record .r1 0 (a 0) (by decide) h.stackTop hs (h.saved 0 (by decide)) ?_
  refine write_ptr 8 seeds (by decide) ?_ hs ?_
  · exact h.stackTop
  apply immediate
  refine store .r2 (seeds+8) (by decide) ?_ ?_ ?_
  · exact h.stackTop
  · simp only [put, size_storeLE64]; exact hs
  apply mov
  apply bump
  refine store .r2 (seeds+16) (by decide) ?_ ?_ ?_
  · exact h.stackTop
  · simp only [put, size_storeLE64]; exact hs
  apply immediate
  refine store .r2 (seeds+24) (by decide) ?_ ?_ ?_
  · exact h.stackTop
  · simp only [put, size_storeLE64]; exact hs
  have he : writeSeeds a st =
      put (put (put (put st 496 (addr (a 0) + 8)) 504 32) 512 (r 8 + 8)) 520 1 := by
    rw [h.state]
    rfl
  rw [he] at k
  apply k
  exact ((((h.write 496 _ (by decide)).write 504 _ (by decide)).write
    512 _ (by decide)).write 520 _ (by decide)).regs rfl rfl rfl

/-- The outer signer vector points at two seeds. r1..r5 are exactly the
instruction, infos, info count, signer vector, signer count. -/
@[expose] def writeSigner (st : ByteArray) : ByteArray :=
  put (put st 528 (ptr 496)) 536 2

@[expose] def Args (r : Bank) : Prop :=
  r 1 = ptr 0 ∧ r 2 = ptr 136 ∧ r 3 = 6 ∧ r 4 = ptr 528 ∧ r 5 = 1

theorem invoke_requests (h : Layout r b st a ix)
    (k : ∀ r', Args r' → Layout r' b (writeSigner st) a ix →
      Q syscallInvokeSignedC r' (writeSigner st)) :
    Requests (invoke ++ tail) r b st Q := by
  refine stack .r1 seeds (by decide) h.stackTop ?_
  refine store .r1 signers (by decide) ?_ h.stackSize ?_
  · exact h.stackTop
  apply immediate
  refine store .r2 (signers+8) (by decide) ?_ ?_ ?_
  · exact h.stackTop
  · simp only [put, size_storeLE64]; exact h.stackSize
  refine stack .r1 0 (by decide) ?_ ?_
  · exact h.stackTop
  refine stack .r2 infos (by decide) ?_ ?_
  · exact h.stackTop
  apply immediate
  refine stack .r4 signers (by decide) ?_ ?_
  · exact h.stackTop
  apply immediate
  apply call
  apply k
  · exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact ((h.write 528 _ (by decide)).write 536 _ (by decide)).regs rfl rfl rfl

/-- The aligned frame stores bytes 12, amount (LE64), decimals at 479..488.
Bytes 472..478 and 489..495 are padding outside the CPI data slice. -/
@[expose] def writePacket (amount decimals : UInt64) (st : ByteArray) : ByteArray :=
  put (put (put st 488 decimals) 480 amount) 472 0x0c00000000000000

private theorem errorStep
    (k : Requests tail (setRegFn (setRegFn (setRegFn r 0 4) 2 32) 0 0x400000000) b st Q) :
    Requests (AgaveCursor.setError ++ tail) r b st Q := by
  refine alu .w64 .mov 0 (.imm 4) 4 rfl rfl ?_
  refine alu .w64 .mov 2 (.imm 32) 32 rfl rfl ?_
  refine alu .w64 .lsh 0 (.reg 2) 0x400000000 rfl ?_ k
  change Except.ok ((4 : UInt64) <<< ((32 : UInt64) % 64)) = _
  rw [show ((4 : UInt64) <<< ((32 : UInt64) % 64)) = 0x400000000 by decide]

theorem packet_requests (h : Layout r b st a ix)
    (hdec : loadLE64 b (ix+24) 8 = loadLE64 b (a 4+132) 1)
    (k : ∀ r', let s := writePacket (loadLE64 b (ix+16) 8) (loadLE64 b (ix+24) 8) st
               Layout r' b s a ix → Requests tail r' b s Q) :
    Requests (transferData ++ tail) r b st Q := by
  have hi := h.enough
  have hm := h.mint
  have hx := h.space
  refine errorStep ?_
  refine TokenCpi.record .r1 4 (a 4) (by decide) ?_ h.stackSize (h.saved 4 (by decide)) ?_
  · exact h.stackTop
  refine load .b 1 1 132 (a 4) rfl (by decide) rfl (by omega) hm ?_
  refine load .q 2 7 24 ix rfl (by decide) ?_ (by omega) hi ?_
  · exact h.input
  let x := loadLE64 b (ix+24) 8
  let y := loadLE64 b (a 4+132) 1
  refine alu .w64 .xor 2 (.reg 1) (x ^^^ y) rfl rfl ?_
  refine zero_skip .r2 ?_ ?_
  · change x ^^^ y = 0
    rw [show x = y from hdec, UInt64.xor_self]
  refine store .r1 (packet+16) (by decide) ?_ h.stackSize ?_
  · exact h.stackTop
  refine load .q 2 7 16 ix rfl (by decide) ?_ (by omega) ?_ ?_
  · exact h.input
  · change ix + 16 + 8 ≤ _; omega
  refine store .r2 (packet+8) (by decide) ?_ ?_ ?_
  · exact h.stackTop
  · simp only [put, size_storeLE64]; exact h.stackSize
  apply immediate .r2 12
  apply immediate .r3 56
  refine alu .w64 .lsh 2 (.reg 3) 0x0c00000000000000 rfl ?_ ?_
  · change Except.ok ((12 : UInt64) <<< ((56 : UInt64) % 64)) = _
    rw [show ((12 : UInt64) <<< ((56 : UInt64) % 64)) = 0x0c00000000000000 by decide]
  refine store .r2 packet (by decide) ?_ ?_ ?_
  · exact h.stackTop
  · simp only [put, size_storeLE64]; exact h.stackSize
  rw [hdec] at k
  apply k
  exact (((h.write 488 _ (by decide)).write 480 _ (by decide)).write
    472 _ (by decide)).regs rfl rfl rfl

/-- One meta plus one info. The account pointers point into the original
loader buffer. Only the user-space copy of the data length lives on stack. -/
@[expose] def writeFields (b st : ByteArray) (i pos : Nat) (flags : UInt32) : ByteArray :=
  let m := metas + 16 * i
  let a := infos + 56 * i
  let s := put st m (addr pos + 8)
  let s := put s a (addr pos + 8)
  let s := put s (m+8) flags.toUInt64
  let s := put s (a+8) (addr pos + 72)
  let s := put s (a+16) (loadLE64 b (pos+80) 8)
  let s := put s (a+24) (addr pos + 88)
  let s := put s (a+32) (addr pos + 40)
  let s := put s (a+40) 0xffffffffffffffff
  put s (a+48) (loadLE64 b pos 4 >>> 8)

private theorem fields_layout (h : Layout r b st a ix) (j pos : Nat)
    (flags : UInt32) (hj : j < 6) :
    Layout r b (writeFields b st j pos flags) a ix := by
  refine ⟨h.valid, ?_, h.space, h.mint, h.enough, ?_, h.input, h.state, h.stackTop⟩
  · intro k hk
    simp (disch := omega) only [writeFields, metas, infos, slot_preserved]
    exact h.saved k hk
  · simp only [writeFields, put, size_storeLE64]; exact h.stackSize

theorem role_requests (h : Layout r b st a ix) (i j : Nat) (flags : UInt32)
    (hi : i < 6) (hj : j < 8)
    (k : ∀ r', let s := writeFields b st i (a j) flags
               Layout r' b s a ix → Requests tail r' b s Q) :
    Requests (writeRole i j flags ++ tail) r b st Q := by
  have hs := h.stackSize
  have hj' := h.valid j hj
  have hx := h.space
  let m := metas + 16*i
  let n := infos + 56*i
  have hm : m + 16 ≤ 136 := by unfold m metas; omega
  have hn : n + 56 ≤ 472 := by unfold n infos metas; omega
  refine TokenCpi.record .r1 j (a j) hj h.stackTop hs (h.saved j hj) ?_
  refine write_ptr 8 m (by omega) ?_ hs ?_
  · exact h.stackTop
  refine store .r2 n (by omega) ?_ ?_ ?_
  · exact h.stackTop
  · simp only [put, size_storeLE64]; exact hs
  apply immediate
  refine store .r2 (m+8) (by omega) ?_ ?_ ?_
  · exact h.stackTop
  · simp only [put, size_storeLE64]; exact hs
  refine write_ptr 72 (n+8) (by omega) ?_ ?_ ?_
  · exact h.stackTop
  · simp only [put, size_storeLE64]; exact hs
  refine load .q 2 1 80 (a j) rfl (by decide) rfl (by omega) hj' ?_
  refine store .r2 (n+16) (by omega) ?_ ?_ ?_
  · exact h.stackTop
  · simp only [put, size_storeLE64]; exact hs
  refine write_ptr 88 (n+24) (by omega) ?_ ?_ ?_
  · exact h.stackTop
  · simp only [put, size_storeLE64]; exact hs
  refine write_ptr 40 (n+32) (by omega) ?_ ?_ ?_
  · exact h.stackTop
  · simp only [put, size_storeLE64]; exact hs
  refine alu .w64 .mov 2 (.imm 0xffffffff) 0xffffffffffffffff rfl rfl ?_
  refine store .r2 (n+40) (by omega) ?_ ?_ ?_
  · exact h.stackTop
  · simp only [put, size_storeLE64]; exact hs
  refine load .w 2 1 0 (a j) rfl (by decide) rfl (by omega) ?_ ?_
  · change a j + 0 + 4 ≤ b.size; omega
  apply immediate
  refine alu .w64 .rsh 2 (.reg 3) (loadLE64 b (a j) 4 >>> 8) rfl rfl ?_
  refine store .r2 (n+48) (by omega) ?_ ?_ ?_
  · exact h.stackTop
  · simp only [put, size_storeLE64]; exact hs
  apply k
  exact (fields_layout h i (a j) flags hi).regs rfl rfl rfl

end Aurora.Target.ChainPackage.TokenCpi
end
