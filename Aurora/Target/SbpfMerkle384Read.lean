module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.SbpfMerkle384
public import Aurora.Target.AgaveCursorMemory
public import Aurora.Target.AgaveKeccakLayers

/-! Read each six-word digest at its actual position in the serialized packet.
The full address in r2 accounts for the header and digest index. The six
fixed displacements are local to one digest, and stores leave the rest of
the stack unchanged. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage.SbpfSteiner
open Aurora.Prelude Aurora.Target.SbpfV3 Aurora.Mounts.SvmMount
open KeccakF AgaveCursor

private theorem digest_limb (vs : List Digest384) (j i : Nat)
    (hj : j < vs.length) (hi : i < 6) :
    (vs.flatMap SteinerSchedule.six)[6*j+i]? =
      (SteinerSchedule.six (vs[j]?.getD default))[i]? := by
  induction vs generalizing j with
  | nil => exact False.elim (Nat.not_lt_zero _ hj)
  | cons d vs ih =>
    rw [List.flatMap_cons]
    cases j with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, List.getElem?_append_left (show i < (SteinerSchedule.six d).length from hi)]
      rfl
    | succ j =>
      have h : (SteinerSchedule.six d).length = 6 := rfl
      rw [List.getElem?_append_right (by omega), h, show 6*(j+1)+i-6 = 6*j+i by omega]
      exact ih j (Nat.lt_of_succ_lt_succ hj)

/-- The first two words are the account count and instruction length. The
program id follows the entire digest vector and is never used as a limb. -/
theorem sbpfInstruction_digest (vs : List Digest384) (j : Nat) (hj : j < vs.length) :
    let b := sbpfInstruction (vs.flatMap SteinerSchedule.six)
    16 + 48*(j+1) ≤ b.size ∧ ∀ i, i < 6 →
      loadLE64 b (16+48*j+8*i) 8 = (SteinerSchedule.six (vs[j]?.getD default)).getD i 0 := by
  let ws := vs.flatMap SteinerSchedule.six
  have len := digest_length vs
  intro b
  constructor
  · rw [show b.size = _ from (sbpfInstruction_length ws).1]
    unfold ws
    omega
  intro i hi
  let encoded := 0 :: UInt64.ofNat (8*ws.length) :: (ws ++ [11,12,13,14])
  have room : 6*j+i < ws.length := by unfold ws; omega
  have fit : 6*j+i+2 < encoded.length := by
    simp only [encoded, List.length_cons, List.length_append, List.length_nil]
    omega
  rw [show 16+48*j+8*i = 8*(6*j+i+2) by omega]
  change loadLE64 (ByteArray.mk (encoded.flatMap wordToBytesLE).toArray) _ 8 = _
  rw [read_word_bytes _ _ fit, List.getD_eq_getElem?_getD]
  have h : encoded[6*j+i+2]? = (SteinerSchedule.six (vs[j]?.getD default))[i]? := by
    simp only [encoded, List.getElem?_cons_succ, List.getElem?_append_left room]
    exact digest_limb vs j i hj hi
  rw [← h, List.getElem?_eq_getElem fit]
  rfl

/-- Six two-instruction copies, the exact loop unrolled by `read`. -/
private def copyLimb (base i : Nat) : List SbpfInsn :=
  let off := UInt16.ofNat (8*i)
  [.ldxdw .r1 .r2 off, .stxdw .r10 .r1 (slot base + off)]

private theorem copy_exec (b s : ByteArray) (r : Regs) (base j i : Nat)
    (hs : s.size = 4096) (hf : r 10 = stackRegionStart + 4096)
    (hp : r 2 = addr (16+48*j)) (hd : base < 7) (hj : j < 116) (hi : i < 6)
    (room : 16+48*(j+1) ≤ b.size) :
    ∃ u, Executes (copyLimb base i) 2 2 b r s u
      (wr s (79+6*base+i) (loadLE64 b (16+48*j+8*i) 8)) ∧ Saves 2 r u := by
  have off : slot base + UInt16.ofNat (8*i) = keccakFStack (79+6*base+i) := by
    rw [slot, keccakFStack, keccakFStack, ← UInt16.ofNat_add, Nat.mul_add 8 _ i, Nat.add_assoc]
  have rd := Executes.load b s r .r1 .r2 (UInt16.ofNat (8*i)) ⟨.input 0, 16+48*j+8*i⟩ (by
    change (vaultMem b s).translate {} (r 2 + sx16 (UInt16.ofNat (8*i))) 8 false = _
    rw [field_addr _ _ _ hp (by omega)]
    exact translate b s _ 8 (by omega) (by omega))
  rw [vault_load] at rd
  have st := rd.append (store_exec b s _ (79+6*base+i) .r1 hs (by exact hf) (by omega))
  unfold copyLimb
  dsimp only
  rw [off]
  refine ⟨_, st, ?_⟩
  intro k hk
  have ne : k ≠ SbpfReg.r1.mounted := by
    intro e
    rw [e] at hk
    exact absurd hk (by decide)
  simp only [setRegFn, decide_eq_true_eq, ne, ↓reduceIte]

private theorem read_displacement (j : Nat) (hj : j < 116) :
    addr 8 + sx32 (UInt32.ofNat (8+48*j)) = addr (16+48*j) := by
  let n := 8 + 48*j
  have small : n < 2^31 := by unfold n; omega
  have msb : (BitVec.ofNat 32 n).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have he : sx32 (UInt32.ofNat n) = UInt64.ofNat n := by
    apply UInt64.eq_of_toBitVec_eq
    change (BitVec.ofNat 32 n).signExtend 64 = BitVec.ofNat 64 n
    rw [BitVec.signExtend_eq_setWidth_of_msb_false msb, BitVec.setWidth_ofNat_of_le_of_lt
      (by decide) (show n < 2^32 by omega)]
  rw [he, addr_add]
  rw [show 8+n = 16+48*j by unfold n; omega]

/-- Execute all fourteen instructions in the actual VM. The incoming stack
may contain arbitrary live child digests and already-installed constants. -/
theorem read_exec (b s : ByteArray) (r : Regs) (base j : Nat) (d : Digest384)
    (hs : s.size = 4096) (hf : r 10 = stackRegionStart + 4096)
    (hp : r 7 = addr 8) (hd : base < 7) (hj : j < 116)
    (room : 16 + 48*(j+1) ≤ b.size)
    (hb : ∀ i, i < 6 → loadLE64 b (16+48*j+8*i) 8 = (SteinerSchedule.six d).getD i 0) :
    ∃ u t, Executes ((read j).emit base []) 14 14 b r s u t ∧
      Saves 6 r u ∧ t.size = 4096 ∧
      (∀ i, i < 79+6*base → rd t i = rd s i) ∧
      (∀ i, i < 6 → rd t (79+6*base+i) = (SteinerSchedule.six d).getD i 0) := by
  let p := setRegFn (setRegFn r 2 (r 7)) 2 (r 7 + sx32 (UInt32.ofNat (8+48*j)))
  have h : Executes [.mov64Reg .r2 .r7, .add64Imm .r2 (UInt32.ofNat (8+48*j))] 2 2 b r s p s :=
    (Executes.mov _ _ _ .r2 .r7).append (Executes.addImm _ _ _ .r2 _)
  have h2 : p 2 = addr (16+48*j) := by
    change r 7 + sx32 (UInt32.ofNat (8+48*j)) = _
    rw [hp, read_displacement j hj]
  have step := write_range_saves 2 b s p (copyLimb base) (fun i => loadLE64 b (16+48*j+8*i) 8)
    (79+6*base) 6 2 (by omega) hs
  obtain ⟨u,t,exec,save,size,other,written⟩ := step fun i hi x hx _ q hq =>
    copy_exec b x q base j i hx ((hq 10 (by decide)).trans hf)
      ((hq 2 (by decide)).trans h2) hd hj hi room
  refine ⟨u,t,?_,?_,size,fun i hi => other i (.inl hi),fun i hi => (written i hi).trans (hb i hi)⟩
  · simp only [read, List.append_nil]
    exact h.append exec
  · intro k hk
    rw [save k (by omega)]
    have ne : k ≠ 2 := by intro e; rw [e] at hk; exact absurd hk (by decide)
    simp only [p, setRegFn, decide_eq_true_eq, ne, ↓reduceIte]

/-- Read the high limb of the last admissible digest into the last live
slot. All 116 digests are supplied through the actual byte serializer. -/
theorem last_digest_high_limb :
    let d : Digest384 := ⟨1, 2, 3, 4, 5, 0x8000000000000001⟩
    let packet := (List.replicate 116 d).flatMap SteinerSchedule.six
    let r : Regs := fun j => if j = 7 then addr 8 else stackRegionStart + 4096
    ∃ u t, Executes ((read 115).emit 6 []) 14 14 (sbpfInstruction packet) r (zeroBytes 4096) u t ∧
      Saves 6 r u ∧ rd t 120 = 0x8000000000000001 := by
  intro d packet r
  have fields := sbpfInstruction_digest (List.replicate 116 d) 115 (by rw [List.length_replicate]; decide)
  have idx : (List.replicate 116 d)[115]? = some d := List.getElem?_replicate_of_lt (by decide)
  obtain ⟨room, hb⟩ := fields
  rw [idx, Option.getD_some] at hb
  obtain ⟨u,t,run,save,_,_,words⟩ := read_exec _ _ r 6 115 d Array.size_replicate rfl rfl
    (by decide) (by decide) room hb
  exact ⟨u,t,run,save,words 5 (by decide)⟩

end Aurora.Target.ChainPackage.SbpfSteiner
end
