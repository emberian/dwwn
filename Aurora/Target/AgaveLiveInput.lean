module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.AgaveRun
public import Aurora.Target.AgaveBytes
public import Aurora.Target.AgaveCursorMemory
public import Aurora.Target.AgaveLiveSlots

set_option autoImplicit false
public section
namespace Aurora.Target.ChainPackage
open Aurora.Core.Syntax Aurora.Target.Receiver Aurora.Mounts.SvmMount Aurora.Target.SbpfV3

namespace VaultLive

/-- The caller owns all bytes in the high end of this frame, including
its saved dynamic pointers and any computed input vector. -/
@[expose] def Saved (keep : Nat) (s t : ByteArray) : Prop :=
  ∀ i, 4096 ≤ i + 8*keep → t.get! i = s.get! i

/-- The pointer denotes the same input words after any scratch writes. -/
@[expose] def Inputs (keep : Nat) (ptr : UInt64) (b s : ByteArray)
    (xs : List UInt64) : Prop :=
  ∀ t : ByteArray, t.size = 4096 → Saved keep s t →
    ∀ i : Nat, i < xs.length → i < 4096 →
      ∃ loc, (vaultMem b t).translate {} (ptr + sx16 (slotOff i)) 8 false = some loc ∧
        (vaultMem b t).load loc 8 = vTapeGet u64RingModel xs i

@[expose] def readWordsFrom (bytes : ByteArray) (start n : Nat) : List UInt64 :=
  (List.range n).map fun i => loadLE64 bytes (start + 8*i) 8


@[simp] theorem length_readWordsFrom (bytes : ByteArray) (start n : Nat) :
    (readWordsFrom bytes start n).length = n := by
  simp only [readWordsFrom, List.length_map, List.length_range]

theorem get_readWordsFrom (bytes : ByteArray) (start n i : Nat) (hi : i < n) :
    vTapeGet u64RingModel (readWordsFrom bytes start n) i = loadLE64 bytes (start + 8*i) 8 := by
  simp [vTapeGet, readWordsFrom, hi]

/-- The signed displacement encodes a local word index only. There is no
16-bit restriction on the caller's dynamic base. -/
private theorem word_offset (i : Nat) (hi : i < 4096) :
    sx16 (slotOff i) = UInt64.ofNat (8*i) := by
  have ho : (slotOff i).toNat = 8*i := by
    rw [slotOff, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [← UInt64.toNat_inj, sx16_nonnegative _ (by omega), ho, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega)]

private theorem word_fits (start : Nat) {i n : Nat} (hi : i < n) :
    start + 8*i + 8 ≤ start + 8*n := by
  rw [Nat.add_assoc, ← Nat.mul_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _

/-- A contiguous input may start anywhere in region 4. Only the window
itself has to fit the mapped bytes and the virtual address space. -/
theorem inputs_buffer (keep : Nat) (b s : ByteArray) (start n : Nat)
    (hb : start + 8*n ≤ b.size) (hregion : start + 8*n ≤ 2^32) :
    Inputs keep (inputRegionStart + UInt64.ofNat start) b s (readWordsFrom b start n) := by
  intro t _ _ i hi hdisp
  rw [length_readWordsFrom] at hi
  refine ⟨⟨.input 0, start + 8*i⟩, ?_, ?_⟩
  · rw [word_offset _ hdisp, UInt64.add_assoc, ← UInt64.ofNat_add]
    have room := word_fits start hi
    exact AgaveCursor.translate b t (start + 8*i) 8
      (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 8))
        (Nat.le_trans room hregion)) (Nat.le_trans room hb)
  · rw [vault_load, get_readWordsFrom _ _ _ _ hi]

/-- Reinterpret a byte index within the current frame as the corresponding
negative r10 displacement. The address may itself be computed at runtime. -/
private theorem stack_address (off : Nat) (h : off + 8 ≤ 4096) :
    stackRegionStart + UInt64.ofNat off =
      stackRegionStart + 4096 + sx16 (UInt16.ofNat (61440 + off)) := by
  let d := UInt16.ofNat (61440 + off)
  have hd : d.toNat = 61440 + off := by
    rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have sign : d.toBitVec.msb = true := by
    rw [BitVec.msb_eq_true_iff_two_mul_ge, UInt16.toNat_toBitVec, hd]
    omega
  have ext : (sx16 d).toNat = 61440 + off + (2^64 - 2^16) := by
    change (d.toBitVec.signExtend 64).toNat = _
    rw [BitVec.toNat_signExtend, sign, BitVec.toNat_setWidth_of_le (by decide),
      UInt16.toNat_toBitVec, hd]
    rfl
  rw [UInt64.add_assoc]
  apply congrArg (stackRegionStart + ·)
  rw [← UInt64.toNat_inj, UInt64.toNat_add, UInt64.toNat_ofNat', ext]
  change off % 2^64 = (4096 + (61440 + off + (2^64 - 2^16))) % 2^64
  rw [← Nat.add_assoc, ← Nat.add_assoc, Nat.add_comm _ off, Nat.add_assoc,
    show 4096 + 61440 + (2^64 - 2^16) = 2^64 by decide, Nat.add_mod_right]

theorem Saved.load {keep : Nat} {s t : ByteArray} (saved : Saved keep s t)
    (off : Nat) (h : 4096 ≤ off + 8*keep) :
    loadLE64 t off 8 = loadLE64 s off 8 :=
  (words_iff_get! t s off off 1).mpr (fun k _ => saved _ (by omega)) 0 (by decide)

/-- A stack vector in the reserved suffix survives every allocator write,
including writes to the word immediately below the vector. -/
theorem inputs_stack (keep : Nat) (b s : ByteArray) (start n : Nat)
    (hs : 4096 ≤ start + 8*keep) (hbound : start + 8*n ≤ 4096) :
    Inputs keep (stackRegionStart + UInt64.ofNat start) b s (readWordsFrom s start n) := by
  intro t ht saved i hi hdisp
  rw [length_readWordsFrom] at hi
  refine ⟨⟨.stack, start + 8*i⟩, ?_, ?_⟩
  · have room := Nat.le_trans (word_fits start hi) hbound
    rw [word_offset _ hdisp, UInt64.add_assoc, ← UInt64.ofNat_add,
      stack_address (start + 8*i) room]
    have bound : 61440 + (start + 8*i) ≤ 65528 := by omega
    have hd : (UInt16.ofNat (61440 + (start + 8*i))).toNat = 61440 + (start + 8*i) := by
      rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt bound (by decide))]
    have tr := vault_stack_translate b t (UInt16.ofNat (61440 + (start + 8*i))) false
      (by rw [hd]; exact Nat.le_add_right _ _) (by rw [hd]; exact bound) (Nat.le_of_eq ht.symm)
    rwa [hd, Nat.add_sub_cancel_left] at tr
  · rw [vault_stack_load, get_readWordsFrom _ _ _ _ hi]
    exact saved.load _ (by omega)

/-- The example places the first input after eight empty aligned records
and the instruction length. The last reachable word retains its high bit
at displacement 32760 even though the base offset is already over 80 KiB. -/
theorem input_window_witness :
    let b := storeLE64 (zeroBytes 115472) 115464 0x8000000000000001 8
    let xs := readWordsFrom b 82704 4096
    Inputs 8 (inputRegionStart + 82704) b (zeroBytes 4096) xs ∧
    vTapeGet u64RingModel xs 4095 = 0x8000000000000001 := by
  intro b xs
  have size : (zeroBytes 115472).size = 115472 := Array.size_replicate
  refine ⟨inputs_buffer 8 b _ 82704 4096 (by unfold b; rw [size_storeLE64, size]; decide)
    (by decide), ?_⟩
  rw [get_readWordsFrom b 82704 4096 4095 (by decide)]
  exact loadLE64_storeLE64_same _ _ _ (by rw [size]; decide)

/-- A scratch write immediately below the first reserved word preserves
the caller's entire input vector. -/
theorem stack_window_witness :
    let s := storeLE64 (zeroBytes 4096) 3584 0x8000000000000002 8
    let t := storeLE64 s 3576 42 8
    Saved 64 s t ∧
    Inputs 64 (stackRegionStart + 3584) .empty s (readWordsFrom s 3584 64) ∧
    loadLE64 t 3584 8 = 0x8000000000000002 := by
  intro s t
  have saved : Saved 64 s t := by
    intro i h
    exact get_storeLE_other s 3576 _ 8 i (.inr (by omega))
  refine ⟨saved, inputs_stack 64 _ s 3584 64 (by decide) (by decide), ?_⟩
  rw [saved.load _ (by decide)]
  exact loadLE64_storeLE64_same (zeroBytes 4096) 3584 _ (by
    rw [show (zeroBytes 4096).size = 4096 from Array.size_replicate]
    decide)

end VaultLive

end Aurora.Target.ChainPackage
end
