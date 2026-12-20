module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveBlock
public import Aurora.Target.AgaveHashBytes
public import Aurora.Target.AgaveLiveInput

/-! Copy two complete digests, then stage the Keccak domain byte.
The same relocation invariant that protects live slots protects the second
source against any writes made while copying the first source. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage.Bonsai
open Aurora.Prelude Aurora.Core.Syntax Aurora.Target.SbpfV3 Aurora.Mounts.SvmMount
open SbpfHash VaultLive

@[expose] def Preserves (r u : Regs) : Prop :=
  ∀ j : SvmReg, 6 ≤ j.val → u j = r j

@[expose] def Reads (p : SbpfReg × Nat) (x : Hash256) (b : ByteArray) (r : Regs)
    (s : ByteArray) : Prop :=
  6 ≤ p.1.mounted.val ∧ Inputs 55 (r p.1.mounted + sx32 (UInt32.ofNat p.2)) b s
    [x.w0,x.w1,x.w2,x.w3]

variable {b s t : ByteArray} {r u v : Regs} {x y : Hash256} {p q : SbpfReg × Nat}

theorem Preserves.trans (h : Preserves r u) (k : Preserves u v) : Preserves r v :=
  fun j hj => (k j hj).trans (h j hj)

theorem Preserves.set (r : Regs) (d : SvmReg) (v : UInt64) (h : d.val < 6) :
    Preserves r (setRegFn r d v) := by
  intro j hj
  have ne : j ≠ d := by intro e; rw [e] at hj; omega
  simp only [setRegFn, decide_eq_true_eq, ne, ↓reduceIte]

private theorem saved_write {off : Nat} (w : UInt64) (hs : Saved 55 s t)
    (h : off+8 ≤ 3656) : Saved 55 s (storeLE64 t off w 8) := by
  intro i hi
  exact (get_storeLE_other _ _ _ _ _ (.inr (by omega))).trans (hs i hi)

private theorem copy_word (d i : Nat) (w : UInt64)
    (hi : i < 4) (lo : 480 ≤ d) (up : d ≤ 512)
    (h : Reads p x b r s) (hw : vTapeGet u64RingModel [x.w0,x.w1,x.w2,x.w3] i = w)
    (hs : t.size = 4096) (saved : Saved 55 s t)
    (hp : u 4 = r p.1.mounted + sx32 (UInt32.ofNat p.2)) (ht : u 10 = stackRegionStart + 4096) :
    Executes [.ldxdw .r5 .r4 (UInt16.ofNat (8*i)), .stxdw .r10 .r5 (frame (d - 8*i))]
      2 2 b u t (setRegFn u 5 w) (storeLE64 t (4096-d + 8*i) w 8) := by
  obtain ⟨loc,tr,hv⟩ := h.2 t hs saved i hi (by omega)
  rw [← hp] at tr
  have l := Executes.load b t u .r5 .r4 (slotOff i) loc tr
  rw [hv, hw] at l
  have a := l.append (Executes.stackStore _ _ _ .r5 (d-8*i) hs ht (by omega) (by omega))
  rw [show 4096 - (d-8*i) = 4096-d+8*i by omega] at a
  exact a

theorem copy_block (d : Nat) (lo : 480 ≤ d) (up : d ≤ 512)
    (h : Reads p x b r s) (h10 : r 10 = stackRegionStart + 4096)
    (hs : t.size = 4096) (saved : Saved 55 s t) (same : Preserves r u) :
    ∃ v, Executes (copyDigest p.1 p.2 d) 10 10 b u t v (put32 t (4096-d) x) ∧
      Preserves r v ∧ Saved 55 s (put32 t (4096-d) x) := by
  have ptr := (Executes.mov b t u .r4 p.1).append (Executes.addImm _ _ _ .r4 (UInt32.ofNat p.2))
  have live := same.trans ((Preserves.set u 4 (u p.1.mounted) (by decide)).trans
    (Preserves.set _ 4 (u p.1.mounted + sx32 (UInt32.ofNat p.2)) (by decide)))
  let a := setRegFn (setRegFn u 4 (u p.1.mounted)) 4 (u p.1.mounted + sx32 (UInt32.ofNat p.2))
  have ha : a 4 = r p.1.mounted + sx32 (UInt32.ofNat p.2) :=
    congrArg (· + sx32 (UInt32.ofNat p.2)) (same _ h.1)
  have ht : a 10 = stackRegionStart + 4096 := (live _ (by decide)).trans h10
  have w0 := copy_word d 0 x.w0 (by decide) lo up h rfl hs saved ha ht
  have s0 := saved_write (off := 4096-d) x.w0 saved (by omega)
  have w1 := copy_word (u := setRegFn a 5 x.w0) d 1 x.w1 (by decide) lo up h rfl
    (by rw [size_storeLE64]; exact hs) s0 ha ht
  have s1 := saved_write (off := 4096-d+8) x.w1 s0 (by omega)
  have w2 := copy_word (u := setRegFn (setRegFn a 5 x.w0) 5 x.w1) d 2 x.w2 (by decide) lo up h rfl
    (by simp only [size_storeLE64, hs]) s1 ha ht
  have s2 := saved_write (off := 4096-d+16) x.w2 s1 (by omega)
  have w3 := copy_word (u := setRegFn (setRegFn (setRegFn a 5 x.w0) 5 x.w1) 5 x.w2) d 3 x.w3
    (by decide) lo up h rfl (by simp only [size_storeLE64, hs]) s2 ha ht
  have s3 := saved_write (off := 4096-d+24) x.w3 s2 (by omega)
  refine ⟨_, (((ptr.append w0).append w1).append w2).append w3, ?_, s3⟩
  exact (((live.trans (Preserves.set a 5 x.w0 (by decide))).trans
    (Preserves.set _ 5 x.w1 (by decide))).trans (Preserves.set _ 5 x.w2 (by decide))).trans
    (Preserves.set _ 5 x.w3 (by decide))

theorem prep_block (left : Reads p x b r s) (right : Reads q y b r s)
    (h10 : r 10 = stackRegionStart + 4096) (hs : s.size = 4096) :
    ∃ v, Executes (copyDigest p.1 p.2 512 ++ copyDigest q.1 q.2 480 ++
      [.mov32Imm .r5 1, .stxdw .r10 .r5 (frame 448)]) 22 22 b r s v (prep s x y) ∧
      Preserves r v := by
  obtain ⟨u,h₁,e₁,k₁⟩ := copy_block 512 (by decide) (by decide) left h10 hs
    (fun _ _ => rfl) (u := r) (fun _ _ => rfl)
  have hs₁ : (put32 s 3584 x).size = 4096 := by rw [size_put32, hs]
  obtain ⟨v,h₂,e₂,_⟩ := copy_block 480 (by decide) (by decide) right h10 hs₁ k₁ e₁
  have hs₂ : (put32 (put32 s 3584 x) 3616 y).size = 4096 := by rw [size_put32, hs₁]
  have h₃ := (Executes.mov32 b _ v .r5 1).append
    (Executes.stackStore _ _ _ .r5 448 hs₂ ((e₂ 10 (by decide)).trans h10) (by decide) (by decide))
  exact ⟨_, (h₁.append h₂).append h₃, e₂.trans (Preserves.set v 5 1 (by decide))⟩

theorem signed_stack (d : Nat) (lo : 1 ≤ d) (hi : d ≤ 4096) :
    stackRegionStart + 4096 + sx32 (0 - UInt32.ofNat d) =
      stackRegionStart + UInt64.ofNat (4096-d) := by
  let off := 0 - UInt32.ofNat d
  have hd : off.toNat = 2^32 - d := by
    unfold off
    rw [UInt32.toNat_sub, UInt32.toNat_ofNat']
    change (2^32 - d % 2^32 + 0) % 2^32 = _
    omega
  have sign : off.toBitVec.msb = true := by
    rw [BitVec.msb_eq_true_iff_two_mul_ge, UInt32.toNat_toBitVec, hd]
    omega
  have ext : (sx32 off).toNat = 2^32 - d + (2^64 - 2^32) := by
    change (off.toBitVec.signExtend 64).toNat = _
    rw [BitVec.toNat_signExtend, sign, BitVec.toNat_setWidth_of_le (by decide),
      UInt32.toNat_toBitVec, hd]
    rfl
  rw [UInt64.add_assoc]
  apply congrArg (stackRegionStart + ·)
  change 4096 + sx32 off = _
  rw [← UInt64.toNat_inj, UInt64.toNat_add, UInt64.toNat_ofNat', ext]
  change (4096 + _) % 2^64 = _
  omega

private theorem words (a : ByteArray) (i : Nat) : readWordsFrom a i 4 =
    [(read32 a i).w0,(read32 a i).w1,(read32 a i).w2,(read32 a i).w3] := rfl

theorem Reads.stack (r : Regs) (b s : ByteArray) (d : Nat)
    (lo : 32 ≤ d) (hi : d ≤ 352) (h10 : r 10 = stackRegionStart + 4096)
    (h : read32 s (4096-d) = x) : Reads (.r10, 2^32-d) x b r s := by
  have haddr : UInt32.ofNat (2^32-d) = 0 - UInt32.ofNat d := by
    rw [← UInt32.toNat_inj, UInt32.toNat_sub, UInt32.toNat_ofNat', UInt32.toNat_ofNat']
    change (2^32-d) % 2^32 = (2^32 - d % 2^32 + 0) % 2^32
    omega
  refine ⟨by change 6 ≤ 10; decide, ?_⟩
  change Inputs 55 (r 10 + sx32 (UInt32.ofNat (2^32-d))) _ _ _
  rw [h10, haddr, signed_stack d (by omega) (by omega), ← h, ← words]
  exact inputs_stack _ _ _ _ _ (by omega) (by omega)

theorem Reads.input (r : Regs) (b s : ByteArray) (reg : SbpfReg) (start off : Nat)
    (rd : 6 ≤ reg.mounted.val) (hreg : r reg.mounted = inputRegionStart + UInt64.ofNat start)
    (hOff : off < 2^31) (room : start + off + 32 ≤ b.size) (bound : b.size < 2^32) :
    Reads (reg,off) (read32 b (start+off)) b r s := by
  have ext : sx32 (UInt32.ofNat off) = UInt64.ofNat off := by
    have low : (UInt32.ofNat off).toNat = off := UInt32.toNat_ofNat_of_lt' (by change off < 2^32; omega)
    have msb : (UInt32.ofNat off).toBitVec.msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt, UInt32.toNat_toBitVec, low]; omega
    apply UInt64.toNat_inj.mp
    change ((UInt32.ofNat off).toBitVec.signExtend 64).toNat = _
    rw [BitVec.toNat_signExtend, msb, BitVec.toNat_setWidth, UInt32.toNat_toBitVec, low,
      UInt64.toNat_ofNat']
    rfl
  refine ⟨rd, ?_⟩
  change Inputs 55 (r reg.mounted + sx32 (UInt32.ofNat off)) b s _
  rw [hreg, ext, UInt64.add_assoc, ← UInt64.ofNat_add, ← words]
  exact inputs_buffer _ _ _ _ _ room (by omega)

end Aurora.Target.ChainPackage.Bonsai
end
