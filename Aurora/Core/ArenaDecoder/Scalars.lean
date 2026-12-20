module
public import Aurora.Core.ArenaDecoder.Intern

/-! # Lossless arena fields

A field is interpreted at its declared sort. Metadata has no variable
references and introduces no binders. Finite tags reject unknown numbers,
and reconstructing a bounded scalar checks the full natural before use.
Every layer propagates failure from every child.
-/

public section
namespace Aurora.Core.ArenaDecoder
open Aurora.Core.ABT

class Wire (α : Type) where
  pack : α → Tree
  unpack : UnfoldedNode24 → Option α
  unpack_pack : ∀ x, unpack (pack x).val = some x

attribute [simp] Wire.unpack_pack
export Wire (pack unpack unpack_pack)

namespace Wire

variable {α β : Type}

/-- Lift a checked retraction into an existing field codec. -/
@[expose, instance_reducible] def via? [Wire β] (enc : α → β) (dec : β → Option α)
    (left : ∀ x, dec (enc x) = some x) : Wire α where
  pack x := pack (enc x)
  unpack t := (unpack t).bind dec
  unpack_pack x := by rw [unpack_pack, Option.bind_some, left]

@[expose, instance_reducible] def via [Wire β] (enc : α → β) (dec : β → α)
    (left : ∀ x, dec (enc x) = x) : Wire α :=
  via? enc (fun y => some (dec y)) (fun x => congrArg some (left x))

theorem pack_injective [Wire α] {x y : α} (e : (pack x).val = (pack y).val) : x = y := by
  have eq := congrArg (unpack (α := α)) e
  rw [unpack_pack, unpack_pack] at eq
  exact Option.some.inj eq

instance : Wire Nat where
  pack n := Tree.node (.kernel (.Data n 0)) []
  unpack
    | .opNode (.kernel (.Data n 0)) [] 1 false => some n
    | _ => none
  unpack_pack _ := rfl

instance : Wire UInt64 where
  pack w := Tree.node (.kernel (.Prim64 (.lit w))) []
  unpack
    | .opNode (.kernel (.Prim64 (.lit w))) [] 1 false => some w
    | _ => none
  unpack_pack _ := rfl

/-- A wrapping constructor by itself would accept noncanonical words. -/
@[expose, instance_reducible] def bounded (toNat : α → Nat) (ofNat : Nat → α) (left : ∀ x, ofNat (toNat x) = x) :
    Wire α :=
  via? toNat (fun n => if toNat (ofNat n) = n then some (ofNat n) else none)
    (fun x => by simp only [left, ↓reduceIte])

instance : Wire UInt8 := bounded UInt8.toNat UInt8.ofNat (fun _ => UInt8.ofNat_toNat)
instance : Wire UInt32 := bounded UInt32.toNat UInt32.ofNat (fun _ => UInt32.ofNat_toNat)

/-- The width may itself be an untrusted natural. Check the number of bits
actually present, without ever allocating the modulus 2^w at runtime. -/
@[expose] def unpackBits (w n : Nat) : Option (BitVec w) :=
  if z : n = 0 then some (BitVec.ofNatLT n (by rw [z]; exact Nat.two_pow_pos _))
  else if h : n.log2 < w then some (BitVec.ofNatLT n ((Nat.log2_lt z).mp h))
  else none

theorem unpackBits_toNat {w : Nat} (x : BitVec w) : unpackBits w x.toNat = some x := by
  unfold unpackBits
  split
  · rfl
  · rename_i z
    exact dite_eq_left ((Nat.log2_lt z).mpr x.isLt)

theorem unpackBits_exact {w n : Nat} (x : BitVec w) :
    unpackBits w n = some x ↔ x.toNat = n := by
  constructor
  · unfold unpackBits
    intro h
    split at h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · cases h
  · rintro rfl
    exact unpackBits_toNat x

instance {w : Nat} : Wire (BitVec w) :=
  via? BitVec.toNat (unpackBits w) unpackBits_toNat

instance : Wire Unit where
  pack _ := Tree.node (.kernel (.Con 0 0)) []
  unpack
    | .opNode (.kernel (.Con 0 0)) [] 1 false => some ()
    | _ => none
  unpack_pack _ := rfl

end Wire
end Aurora.Core.ArenaDecoder
end
