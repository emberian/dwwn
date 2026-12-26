module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prelude.Overlay
public import Aurora.Mounts.JauneEvmMount.Runtime.WordAndState

/-! # Byte memory held as 32-byte words

The mounted memory is a total function on byte addresses. While a frame runs,
the written part is an ordered map from word index to word, over the memory at
entry. An aligned MSTORE is one insertion and an aligned MLOAD of a written
word is one lookup. Every other write is the reference function, read back at
the words that its span touches. -/

set_option autoImplicit false
public section
namespace Aurora.Mounts.JauneEvmMount

open Aurora.Prelude Std

/-- Written words, by index `address / 32`. -/
abbrev WordMemory := Overlay Nat EvmWord

namespace WordMemory

def view (m : WordMemory) (base : Nat → UInt8) : Nat → UInt8 := fun i =>
  match m[i / 32]? with
  | some w => wordByteBE w (i % 32)
  | none => base i

theorem view_empty (base : Nat → UInt8) : view ∅ base = base := by
  funext i
  rw [view, TreeMap.getElem?_emptyc]

theorem view_insert (m : WordMemory) (base : Nat → UInt8) (q : Nat) (w : EvmWord) (i : Nat) :
    view (m.insert q w) base i = if i / 32 = q then wordByteBE w (i % 32) else view m base i := by
  rw [view, TreeMap.getElem?_insert]
  by_cases h : i / 32 = q
  · rw [ite_eq_left (LawfulEqOrd.compare_eq_iff_eq.mpr h.symm), ite_eq_left h]
  · rw [ite_eq_right (fun e => h (LawfulEqOrd.compare_eq_iff_eq.mp e).symm), ite_eq_right h, view]

/-- Read `n` words of `f` into the map, starting at word `q`. -/
def readBack (f : Nat → UInt8) : Nat → Nat → WordMemory → WordMemory
  | _, 0, m => m
  | q, n + 1, m => readBack f (q + 1) n (m.insert q (readWordBE f (32 * q)))

theorem view_readBack (base f : Nat → UInt8) (n q : Nat) (m : WordMemory)
    (h : ∀ i, ¬ (q ≤ i / 32 ∧ i / 32 < q + n) → f i = view m base i) :
    view (readBack f q n m) base = f := by
  induction n generalizing q m with
  | zero => exact funext fun i => (h i (by omega)).symm
  | succ n ih =>
    refine ih (q + 1) _ fun i hi => ?_
    rw [view_insert]
    by_cases e : i / 32 = q
    · rw [ite_eq_left e, wordByteBE_readWordBE f _ _ (Nat.mod_lt _ (by decide)),
        show 32 * q + i % 32 = i by omega]
    · rw [ite_eq_right e]
      exact h i (by omega)

/-- Install a function that differs from the current view only on `[off, off + size)`. -/
def writeSpan (m : WordMemory) (f : Nat → UInt8) (off size : Nat) : WordMemory :=
  if size = 0 then m else readBack f (off / 32) ((off + size - 1) / 32 - off / 32 + 1) m

theorem view_writeSpan (m : WordMemory) (base f : Nat → UInt8) (off size : Nat)
    (h : ∀ i, ¬ (off ≤ i ∧ i < off + size) → f i = view m base i) :
    view (writeSpan m f off size) base = f := by
  unfold writeSpan
  split
  · exact funext fun i => (h i (by omega)).symm
  · exact view_readBack base f _ _ m fun i hi => h i (by omega)

def storeWord (m : WordMemory) (base : Nat → UInt8) (off : Nat) (w : EvmWord) : WordMemory :=
  if off % 32 = 0 then m.insert (off / 32) w
  else writeSpan m (writeWordBE (view m base) off w) off 32

theorem view_storeWord (m : WordMemory) (base : Nat → UInt8) (off : Nat) (w : EvmWord) :
    view (storeWord m base off w) base = writeWordBE (view m base) off w := by
  unfold storeWord
  split
  · funext i
    rw [view_insert, writeWordBE]
    by_cases h : i / 32 = off / 32
    · rw [ite_eq_left h, ite_eq_left (by omega), show i % 32 = i - off by omega]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  · exact view_writeSpan m base _ off 32 fun i hi => ite_eq_right hi

def loadWord (m : WordMemory) (base : Nat → UInt8) (off : Nat) : EvmWord :=
  if off % 32 = 0 then
    match m[off / 32]? with
    | some w => w
    | none => readWordBE (view m base) off
  else readWordBE (view m base) off

theorem loadWord_eq (m : WordMemory) (base : Nat → UInt8) (off : Nat) :
    loadWord m base off = readWordBE (view m base) off := by
  unfold loadWord
  split
  · split
    · rename_i ha w hw
      have same : writeWordBE (view m base) off w = view m base := by
        funext i
        rw [writeWordBE]
        by_cases h : off ≤ i ∧ i < off + 32
        · rw [ite_eq_left h, view, show i / 32 = off / 32 by omega, hw,
            show i % 32 = i - off by omega]
        · rw [ite_eq_right h]
      have back := readWordBE_writeWordBE_eq (view m base) off w
      rw [same] at back
      exact back.symm
    · rfl
  · rfl

end WordMemory
end Aurora.Mounts.JauneEvmMount
end
