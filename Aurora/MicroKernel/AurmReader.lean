module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Init

/-! # Little-endian AURM reader
The cursor denotes a byte offset. Decode fixed-width registers before widening
to the kernel's handle type. For all inputs, including a truncated final field,
each read agrees with reading individual bytes in the specified order.
-/

public section
namespace Aurora.MicroKernel.AuroracMicro

@[expose] def MAX_INPUT_BYTES : Nat := 16384

@[expose] def rdU8 (bs : ByteArray) (pos : Nat) : Option (UInt8 × Nat) :=
  match bs[pos]? with
  | some b => some (b, pos + 1)
  | none => none

@[expose] def rdU16 (bs : ByteArray) (pos : Nat) : Option (Nat × Nat) :=
  if h : pos + 2 ≤ bs.size then
    let lo := bs[pos]'(Nat.lt_of_succ_le (Nat.le_of_succ_le h))
    let hi := bs[pos + 1]'(Nat.lt_of_succ_le h)
    let reg : UInt16 := lo.toUInt16 + hi.toUInt16 * 256
    some (reg.toNat, pos + 2)
  else none

private theorem join16 (x y : UInt8) :
    (x.toUInt16 + y.toUInt16 * 256).toNat = x.toNat + y.toNat * 256 := by
  simp only [UInt16.toNat_add, UInt16.toNat_mul, UInt8.toNat_toUInt16]
  have hx : x.toNat < 256 := x.toNat_lt
  have hy : y.toNat < 256 := y.toNat_lt
  change (x.toNat + y.toNat * 256 % 65536) % 65536 = _
  omega

theorem rdU16_eq (bs : ByteArray) (pos : Nat) :
    rdU16 bs pos = match bs[pos]?, bs[pos + 1]? with
      | some b0, some b1 => some (b0.toNat + b1.toNat * 256, pos + 2)
      | _, _ => none := by
  unfold rdU16
  split
  · rename_i h
    have a : pos < bs.size := by omega
    have b : pos + 1 < bs.size := by omega
    have ha : bs[pos]? = some bs[pos] := getElem?_eq_some_iff.mpr ⟨a, rfl⟩
    have hb : bs[pos+1]? = some bs[pos+1] := getElem?_eq_some_iff.mpr ⟨b, rfl⟩
    simp only [ha, hb, join16]
  · rename_i h
    have hb : bs[pos+1]? = none := by
      change bs.data[pos+1]? = none
      exact Array.getElem?_eq_none (show bs.size ≤ pos + 1 by omega)
    rw [hb]
    cases bs[pos]? <;> rfl

theorem rdU16_bound {bs : ByteArray} {pos v next : Nat}
    (h : rdU16 bs pos = some (v, next)) : v < UInt16.size := by
  unfold rdU16 at h
  split at h
  · cases h; exact UInt16.toNat_lt_size _
  · cases h

private theorem join32 (lo hi : Nat) (hl : lo < 65536) (hh : hi < 65536) :
    (UInt32.ofNat lo + UInt32.ofNat hi * UInt32.ofNat 65536).toNat = lo + hi * 65536 := by
  rw [← UInt32.ofNat_mul, ← UInt32.ofNat_add]
  apply UInt32.toNat_ofNat_of_lt'
  change _ < 4294967296
  omega

@[expose] def rdU32 (bs : ByteArray) (pos : Nat) : Option (Nat × Nat) := do
  let (lo, q) ← rdU16 bs pos
  let (hi, r) ← rdU16 bs q
  let reg : UInt32 := UInt32.ofNat lo + UInt32.ofNat hi * UInt32.ofNat 65536
  return (reg.toNat, r)

theorem rdU32_eq (bs : ByteArray) (pos : Nat) :
    rdU32 bs pos = (do
      let (lo, q) ← rdU16 bs pos
      let (hi, r) ← rdU16 bs q
      return (lo + hi * 65536, r)) := by
  unfold rdU32
  apply Option.bind_congr
  rintro ⟨lo,q⟩ hl
  apply Option.bind_congr
  rintro ⟨hi,r⟩ hh
  dsimp only
  rw [join32 lo hi (rdU16_bound hl) (rdU16_bound hh)]

theorem rdU32_bound {bs : ByteArray} {pos v next : Nat}
    (h : rdU32 bs pos = some (v, next)) : v < UInt32.size := by
  unfold rdU32 at h
  obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact UInt32.toNat_lt_size _

@[expose] def rdU64 (bs : ByteArray) (pos : Nat) : Option (UInt64 × Nat) :=
  match rdU32 bs pos with
  | none => none
  | some (lo, p1) =>
    match rdU32 bs p1 with
    | none => none
    | some (hi, p2) =>
      some (UInt64.ofNat lo + UInt64.ofNat hi * UInt64.ofNat 4294967296, p2)

theorem rdU64_eq (bs : ByteArray) (pos : Nat) :
    rdU64 bs pos = match rdU32 bs pos with
      | none => none
      | some (lo, p1) =>
        match rdU32 bs p1 with
        | none => none
        | some (hi, p2) => some (UInt64.ofNat (lo + hi * 4294967296), p2) := by
  simp only [rdU64, UInt64.ofNat_add, UInt64.ofNat_mul]

/-- A lookahead up to a complete u64 fits even on a 32-bit host. -/
private theorem cursor_no_wrap (bs : ByteArray) (pos width : Nat)
    (input : bs.size ≤ MAX_INPUT_BYTES) (cursor : pos ≤ bs.size) (read : width ≤ 8) :
    (UInt32.ofNat pos + UInt32.ofNat width).toNat = pos + width := by
  rw [← UInt32.ofNat_add]
  unfold MAX_INPUT_BYTES at input
  exact UInt32.toNat_ofNat_of_lt' (by change _ < 4294967296; omega)

theorem rdU16_cursor {bs : ByteArray} {pos value next : Nat}
    (input : bs.size ≤ MAX_INPUT_BYTES) (ok : rdU16 bs pos = some (value, next)) :
    (UInt32.ofNat pos + UInt32.ofNat 2).toNat = next ∧ next ≤ bs.size := by
  unfold rdU16 at ok
  split at ok
  · rename_i h
    cases ok
    exact ⟨cursor_no_wrap bs pos 2 input (Nat.le_trans (Nat.le_add_right _ _) h) (by decide), h⟩
  · cases ok

end Aurora.MicroKernel.AuroracMicro
end
