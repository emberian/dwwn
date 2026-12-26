module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Mounts.JauneEvmMount.Runtime.WordAndState
import Aurora.Mounts.JauneEvmMount.Runtime.KeccakKats

/-!
# Word forwarding and Keccak memory ports

The active size is eager because it affects the very next gas charge. Word
writes stay in newest-first order. A partial overlap forces byte resolution
at that point in the log. Keccak ports capture the intersected words at the
read, since a later store may overwrite even a single byte of the preimage.
-/

set_option autoImplicit false
public section
namespace Aurora.Mounts.JauneEvmMount.SkewBlockCfg

structure DeferredMem where
  base : Nat → UInt8
  writes : List (Nat × EvmWord)
  activeSize : Nat

namespace DeferredMem

@[expose] def ofMem (m : EvmMem) : DeferredMem := ⟨m.bytes, [], m.activeSize⟩

@[expose] def materialize (base : Nat → UInt8) : List (Nat × EvmWord) → Nat → UInt8
  | [] => base
  | (a, w) :: ws => writeWordBE (materialize base ws) a w

@[expose] def flush (m : DeferredMem) : EvmMem :=
  ⟨materialize m.base m.writes, m.activeSize⟩

@[expose] def touch (m : DeferredMem) (off size : Nat) : DeferredMem :=
  { m with activeSize := memorySizeAfterAccess m.activeSize off size }

@[expose] def storeWord (m : DeferredMem) (off : Nat) (w : EvmWord) : DeferredMem :=
  { m.touch off 32 with writes := (off, w) :: m.writes }

/-- A byte write closes the current word log so a subsequent hit cannot
forward a word that contained the overwritten byte. -/
@[expose] def storeByte (m : DeferredMem) (off : Nat) (b : UInt8) : DeferredMem :=
  ofMem (m.flush.storeByte off b)

@[expose] def lookupWord (base : Nat → UInt8) (off : Nat) : List (Nat × EvmWord) → EvmWord
  | [] => readWordBE base off
  | (a, w) :: ws =>
    if a = off then w
    else if off + 32 ≤ a ∨ a + 32 ≤ off then lookupWord base off ws
    else readWordBE (writeWordBE (materialize base ws) a w) off

@[expose] def readWord (m : DeferredMem) (off : Nat) : EvmWord :=
  lookupWord m.base off m.writes

@[simp] theorem flush_ofMem (m : EvmMem) : (ofMem m).flush = m := rfl

@[simp] theorem flush_touch (m : DeferredMem) (off size : Nat) :
    (m.touch off size).flush =
      { m.flush with activeSize := memorySizeAfterAccess m.activeSize off size } := rfl

@[simp] theorem flush_storeWord (m : DeferredMem) (off : Nat) (w : EvmWord) :
    (m.storeWord off w).flush = m.flush.storeWord off w := rfl

@[simp] theorem flush_storeByte (m : DeferredMem) (off : Nat) (b : UInt8) :
    (m.storeByte off b).flush = m.flush.storeByte off b := rfl

@[simp] theorem readWord_eq (m : DeferredMem) (off : Nat) :
    m.readWord off = readWordBE m.flush.bytes off := by
  change lookupWord m.base off m.writes = readWordBE (materialize m.base m.writes) off
  induction m.writes with
  | nil => rfl
  | cons x ws ih =>
    obtain ⟨a,w⟩ := x
    rw [lookupWord, materialize]
    split
    · subst a
      exact (readWordBE_writeWordBE_eq _ _ _).symm
    split
    · rename_i disjoint
      exact ih.trans (readWordBE_writeWordBE_disjoint _ _ _ _ disjoint).symm
    · rfl

theorem forward_word (m : DeferredMem) (off : Nat) (w : EvmWord) :
    (m.storeWord off w).readWord off = w := by
  rw [readWord_eq, flush_storeWord]
  exact readWordBE_writeWordBE_eq _ _ _

end DeferredMem

/-- Smallest word cover of the half-open byte range. A zero-sized read at
an arbitrary address has no memory obligations and incurs no expansion. -/
@[expose] def coverCount (off size : Nat) : Nat :=
  if size = 0 then 0 else ceilDiv (off % 32 + size) 32

private theorem cover_bounds (off size : Nat) (h : size ≠ 0) :
    off % 32 + size ≤ 32 * coverCount off size ∧
    32 * coverCount off size < off % 32 + size + 32 := by
  rw [coverCount, ite_eq_right h, ceilDiv]
  split <;> simp only [beq_iff_eq] at * <;> omega

@[expose] def readWords (read : Nat → EvmWord) (base : Nat) : Nat → List EvmWord
  | 0 => []
  | n + 1 => read base :: readWords read (base + 32) n

theorem readWords_length (read : Nat → EvmWord) (base n : Nat) :
    (readWords read base n).length = n := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih => rw [readWords, List.length_cons, ih]

@[expose] def clipWords (off size : Nat) (words : List EvmWord) : List UInt8 :=
  ((words.flatMap wordToBytes32BE).drop (off % 32)).take size

/-- The hash input is clipped on both ends after loading aligned words.
The digest proof is erased when the executable hands the word to the stack. -/
structure KeccakSpanPort where
  off : Nat
  size : Nat
  words : List EvmWord
  digest : EvmWord
  count : words.length = coverCount off size
  hash : digest = keccakSlice (clipWords off size words)

namespace KeccakSpanPort

@[expose] def base (p : KeccakSpanPort) : Nat := 32 * (p.off / 32)

@[expose] def bytes (p : KeccakSpanPort) : List UInt8 := clipWords p.off p.size p.words

theorem aligned (p : KeccakSpanPort) :
    p.base % 32 = 0 ∧ p.base + p.off % 32 = p.off ∧
    (if p.size = 0 then p.words.length = 0 else
      p.off + p.size ≤ p.base + 32 * p.words.length ∧
      p.base + 32 * p.words.length < p.off + p.size + 32) := by
  rw [p.count]
  unfold base
  split
  · rename_i hz
    rw [coverCount, ite_eq_left hz]
    omega
  · rename_i hn
    have := cover_bounds p.off p.size hn
    omega

/-- The opcode's addresses and memory snapshot are external to the port.
Binding the entire cover also binds bytes ignored by the clipping step. -/
@[expose] def Valid (p : KeccakSpanPort) (m : EvmMem) (off size : Nat) : Prop :=
  p.off = off ∧ p.size = size ∧
  p.words = readWords (readWordBE m.bytes) (32 * (off / 32)) (coverCount off size)

private theorem take_slice (r : Nat → UInt8) (a n k : Nat) (h : k ≤ n) :
    (sliceBytes r a n).take k = sliceBytes r a k := by
  induction k generalizing a n with
  | zero => rfl
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n => rw [sliceBytes, List.take_succ_cons, sliceBytes, ih _ _ (by omega)]

private theorem drop_slice (r : Nat → UInt8) (a n k : Nat) (h : k ≤ n) :
    (sliceBytes r a n).drop k = sliceBytes r (a + k) (n - k) := by
  induction k generalizing a n with
  | zero => rfl
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [sliceBytes, List.drop_succ_cons, ih _ _ (by omega), Nat.succ_sub_succ_eq_sub,
        show a + 1 + k = a + (k + 1) by omega]

private theorem whole_word (r : Nat → UInt8) (a : Nat) :
    wordToBytes32BE (readWordBE r a) = sliceBytes r a 32 := by
  have aux : ∀ n i, i + n ≤ 32 →
      sliceBytes (wordByteBE (readWordBE r a)) i n = sliceBytes r (a + i) n := by
    intro n
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih =>
      intro i hi
      rw [sliceBytes, sliceBytes, wordByteBE_readWordBE _ _ _ (by omega),
        Nat.add_assoc, ih (i+1) (by omega)]
  exact aux 32 0 (by decide)

private theorem words_slice (r : Nat → UInt8) (a n : Nat) :
    (readWords (readWordBE r) a n).flatMap wordToBytes32BE = sliceBytes r a (32 * n) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [readWords, List.flatMap_cons, whole_word, ih]
    have h : 32 ≤ 32 * (n + 1) := by omega
    have splitBytes := List.take_append_drop 32 (sliceBytes r a (32 * (n + 1)))
    rw [take_slice _ _ _ _ h, drop_slice _ _ _ _ h,
      show 32 * (n + 1) - 32 = 32 * n by omega] at splitBytes
    exact splitBytes

theorem Valid.bytes_eq {p : KeccakSpanPort} {m : EvmMem} {off size : Nat}
    (h : p.Valid m off size) : p.bytes = sliceBytes m.bytes off size := by
  rw [bytes, h.1, h.2.1, h.2.2, clipWords, words_slice]
  by_cases hz : size = 0
  · subst size
    rfl
  · have bound := (cover_bounds off size hz).1
    rw [drop_slice _ _ _ _ (by omega), take_slice _ _ _ _ (by omega), Nat.div_add_mod]

theorem Valid.digest_eq {p : KeccakSpanPort} {m : EvmMem} {off size : Nat}
    (h : p.Valid m off size) : p.digest = keccakSlice (sliceBytes m.bytes off size) :=
  p.hash.trans (congrArg keccakSlice h.bytes_eq)

end KeccakSpanPort

namespace DeferredMem

@[expose] def span (m : DeferredMem) (off size : Nat) : KeccakSpanPort :=
  let words := readWords m.readWord (32 * (off / 32)) (coverCount off size)
  ⟨off, size, words, keccakSlice (clipWords off size words), readWords_length _ _ _, rfl⟩

theorem span_valid (m : DeferredMem) (off size : Nat) :
    (m.span off size).Valid m.flush off size := by
  refine ⟨rfl, rfl, ?_⟩
  have h : m.readWord = readWordBE m.flush.bytes := funext (readWord_eq m)
  exact congrArg (fun f => readWords f (32 * (off / 32)) (coverCount off size)) h

@[simp] theorem span_digest (m : DeferredMem) (off size : Nat) :
    (m.span off size).digest = keccakSlice (sliceBytes m.flush.bytes off size) :=
  (span_valid m off size).digest_eq

/-- Even the maximum stack address requires no backing words for a zero
length. The empty-input sponge result still goes on the stack. -/
theorem empty_span (m : DeferredMem) (off : Nat) :
    (m.span off 0).words = [] ∧ m.touch off 0 = m ∧
    (m.span off 0).digest =
      0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470#256 := by
  refine ⟨rfl, rfl, ?_⟩
  rw [span_digest]
  exact evmKeccakBytes_empty_kat

/-- An unaligned overwrite changes the last byte of word zero and the
first byte of word one. Only three bytes are hashed, costing one gas word
despite the two-word cover. -/
theorem overlapping_span :
    let m := (((ofMem EvmMem.empty).storeWord 0 0x42).storeWord 32
      (0x9963#256 <<< 240)).storeWord 1 0x6162
    let p := m.span 31 3
    p.words.length = 2 ∧ p.bytes = [0x61, 0x62, 0x63] ∧
      gasKeccak256 + gasKeccak256Word * ceilDiv p.size 32 +
        memoryExpansionCost m.activeSize p.off p.size = 36 ∧
      p.digest = 0x4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45#256 := by
  intro m p
  have bytes : p.bytes = [0x61, 0x62, 0x63] :=
    (m.span_valid 31 3).bytes_eq.trans rfl
  refine ⟨p.count.trans (show coverCount 31 3 = 2 by decide), bytes, ?_, ?_⟩
  · dsimp only [p, m]
    decide +kernel
  have digest : p.digest = keccakSlice p.bytes := p.hash
  rw [digest, bytes]
  exact evmKeccakBytes_abc_kat

end DeferredMem
end Aurora.Mounts.JauneEvmMount.SkewBlockCfg
end
