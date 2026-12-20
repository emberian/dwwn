module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.SvmMount.Core

/-! Memory laws for Agave's contiguous aligned input ABI. The instruction mount
uses signed offsets and byte-addressed stores. The laws below justify word
operations on that actual buffer, following Svm.Proof.Memory and Svm.Proof.FlatInput. -/

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Mounts.SvmMount

/-- One flat input region at r1. Changing the stack cannot change its contents. -/
@[expose] def vaultMem (b stack : ByteArray) : SvmMemory :=
  { SvmMemory.empty with stack, inputs := #[
      { vaddrOffset := 0, data := b, addressSpaceReserved := b.size, writable := true }] }

private theorem size_storeLE (b : ByteArray) (off v n : Nat) :
    (storeLE b off v n).size = b.size := by
  induction n generalizing b off v with
  | zero => rfl
  | succ n ih => rw [storeLE, ih, ByteArray.size_set!]

@[simp] theorem size_storeLE64 (b : ByteArray) (off : Nat) (v : UInt64) (n : Nat) :
    (storeLE64 b off v n).size = b.size :=
  size_storeLE b off v.toNat n

/-- Every byte outside the written range survives the store. -/
theorem get_storeLE_other (b : ByteArray) (off v n i : Nat) (h : i < off ∨ off + n ≤ i) :
    (storeLE b off v n).get! i = b.get! i := by
  induction n generalizing b off v with
  | zero => rfl
  | succ n ih =>
    rw [storeLE, ih _ _ _ (by omega)]
    exact Array.getElem!_set!_ne b.data off i _ (by omega)

private theorem read_disjoint (b : ByteArray) (w nw r nr v : Nat)
    (h : w + nw ≤ r ∨ r + nr ≤ w) :
    loadLE (storeLE b w v nw) r nr = loadLE b r nr := by
  induction nr generalizing r with
  | zero => rfl
  | succ n ih =>
    simp only [loadLE]
    rw [get_storeLE_other _ _ _ _ _ (by omega), ih _ (by omega)]

theorem loadLE64_storeLE64_other (b : ByteArray) (w r : Nat) (v : UInt64)
    (h : w + 8 ≤ r ∨ r + 8 ≤ w) :
    loadLE64 (storeLE64 b w v 8) r 8 = loadLE64 b r 8 :=
  congrArg UInt64.ofNat (read_disjoint b w 8 r 8 v.toNat h)

private theorem read_stored (b : ByteArray) (w n v : Nat)
    (h : w + n ≤ b.size) (hv : v < 256 ^ n) :
    loadLE (storeLE b w v n) w n = v := by
  induction n generalizing b w v with
  | zero => rw [Nat.pow_zero] at hv; exact (Nat.eq_zero_of_le_zero (by omega : v ≤ 0)).symm
  | succ n ih =>
    have hdiv : v / 256 < 256 ^ n := by
      rw [Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_succ]
      exact hv
    have hget (byte : UInt8) : (b.set! w byte).get! w = byte :=
      Array.getElem!_set!_self b.data w byte (show w < b.size by omega)
    rw [storeLE, loadLE, get_storeLE_other _ _ _ _ _ (.inl (Nat.lt_succ_self _)), hget,
      ih _ _ _ (by rw [ByteArray.size_set!]; omega) hdiv, UInt8.toNat_ofNat']
    change v % 256 % 256 + 256 * (v / 256) = v
    rw [Nat.mod_mod, Nat.mod_add_div]

theorem loadLE64_storeLE64_same (b : ByteArray) (w : Nat) (v : UInt64)
    (h : w + 8 ≤ b.size) : loadLE64 (storeLE64 b w v 8) w 8 = v := by
  rw [loadLE64, storeLE64, read_stored b w 8 v.toNat h v.toNat_lt, UInt64.ofNat_toNat]

theorem sx16_nonnegative (off : UInt16) (h : off.toNat < 32768) :
    (sx16 off).toNat = off.toNat := by
  have msb : off.toBitVec.msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, UInt16.toNat_toBitVec]; omega
  change (off.toBitVec.signExtend 64).toNat = _
  rw [BitVec.toNat_signExtend, msb, BitVec.toNat_setWidth, UInt16.toNat_toBitVec,
    Nat.mod_eq_of_lt (by omega)]
  rfl

/-- Every in-bounds nonnegative instruction displacement from r1 selects
the same offset of the input bytes, for both load and store. -/
theorem vault_translate (b stack : ByteArray) (off : UInt16) (w : Bool)
    (h : off.toNat < 32768) (hb : off.toNat + 8 ≤ b.size) :
    (vaultMem b stack).translate {} (inputRegionStart + sx16 off) 8 w =
      some ⟨.input 0, off.toNat⟩ := by
  have addr : (inputRegionStart + sx16 off).toNat = 0x400000000 + off.toNat := by
    rw [UInt64.toNat_add, sx16_nonnegative off h]
    change (0x400000000 + off.toNat) % 2^64 = _
    omega
  have high : ((inputRegionStart + sx16 off) >>> 32).toNat = 4 := by
    rw [UInt64.toNat_shiftRight, addr, Nat.shiftRight_eq_div_pow]
    change (0x400000000 + off.toNat) / 2^32 = 4
    omega
  have low : ((inputRegionStart + sx16 off) &&& 0xffffffff).toNat = off.toNat := by
    rw [UInt64.toNat_and, addr]
    change (0x400000000 + off.toNat) &&& (2^32 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  have idx : (vaultMem b stack).inputIdx off.toNat = 0 := by
    simp only [SvmMemory.inputIdx, vaultMem, Array.findIdx?_singleton]
    split <;> rfl
  have bound : ¬ 8 > b.size - off.toNat := by omega
  simp only [SvmMemory.translate, high, low, idx]
  simp [vaultMem, bound]

theorem vault_load (b stack : ByteArray) (n : Nat) :
    (vaultMem b stack).load ⟨.input 0, n⟩ 8 = loadLE64 b n 8 := rfl

theorem vault_store (b stack : ByteArray) (n : Nat) (v : UInt64) :
    (vaultMem b stack).store ⟨.input 0, n⟩ 8 v = vaultMem (storeLE64 b n v 8) stack := by
  simp [SvmMemory.store, SvmMemory.setBytes, SvmMemory.bytes, vaultMem]

private theorem sx16_stack (off : UInt16) (h : 61440 ≤ off.toNat) :
    (sx16 off).toNat = off.toNat + (2^64 - 2^16) := by
  have msb : off.toBitVec.msb = true := by
    rw [BitVec.msb_eq_true_iff_two_mul_ge, UInt16.toNat_toBitVec]; omega
  change (off.toBitVec.signExtend 64).toNat = _
  rw [BitVec.toNat_signExtend, msb, BitVec.toNat_setWidth_of_le (by decide)]
  rfl

/-- The full signed range of 8-byte accesses within the 4096-byte first
frame. This also works when the VM maps additional frames above r10. -/
theorem vault_stack_translate (b stack : ByteArray) (off : UInt16) (w : Bool)
    (hlo : 61440 ≤ off.toNat) (hhi : off.toNat ≤ 65528) (hstack : 4096 ≤ stack.size) :
    (vaultMem b stack).translate {} ((stackRegionStart + 4096) + sx16 off) 8 w =
      some ⟨.stack, off.toNat - 61440⟩ := by
  let addr := (stackRegionStart + 4096) + sx16 off
  have addr_eq : addr.toNat = 0x200000000 + (off.toNat - 61440) := by
    unfold addr
    rw [UInt64.toNat_add, sx16_stack off hlo]
    change (0x200001000 + (off.toNat + (2^64 - 2^16))) % 2^64 = _
    omega
  have high : (addr >>> 32).toNat = 2 := by
    rw [UInt64.toNat_shiftRight, addr_eq, Nat.shiftRight_eq_div_pow]
    change (0x200000000 + (off.toNat - 61440)) / 2^32 = 2
    omega
  have low : (addr &&& 0xffffffff).toNat = off.toNat - 61440 := by
    rw [UInt64.toNat_and, addr_eq]
    change (0x200000000 + (off.toNat - 61440)) &&& (2^32 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  have room : 8 ≤ min stack.size stackMax -
      min (off.toNat - 61440) (min stack.size stackMax) := by
    unfold stackMax maxCallDepth stackFrameSize; omega
  change (vaultMem b stack).translate {} addr 8 w = _
  simp only [SvmMemory.translate, high, low, vaultMem, room, Bool.false_eq_true, ↓reduceIte]

theorem vault_stack_load (b stack : ByteArray) (n : Nat) :
    (vaultMem b stack).load ⟨.stack, n⟩ 8 = loadLE64 stack n 8 := rfl

theorem vault_stack_store (b stack : ByteArray) (n : Nat) (v : UInt64) :
    (vaultMem b stack).store ⟨.stack, n⟩ 8 v = vaultMem b (storeLE64 stack n v 8) := rfl

end Aurora.Target.ChainPackage
end
