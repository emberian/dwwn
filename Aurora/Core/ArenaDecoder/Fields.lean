module
public import Aurora.Core.ArenaDecoder.Scalars

public section
namespace Aurora.Core.ArenaDecoder
open Aurora.Core.ABT

namespace Wire
variable {α β : Type}

instance [Wire α] [Wire β] : Wire (α × β) where
  pack p := Tree.node (.kernel (.Con 1 2)) [(0, pack p.1), (0, pack p.2)]
  unpack
    | .opNode (.kernel (.Con 1 2)) [(0,x),(0,y)] 1 false =>
      (unpack x).bind fun a => (unpack y).map fun b => (a,b)
    | _ => none
  unpack_pack p := by
    change ((unpack (pack p.1).val).bind fun a =>
      (unpack (pack p.2).val).map fun b => (a,b)) = some p
    rw [unpack_pack, Option.bind_some, unpack_pack, Option.map_some]

instance [Wire α] [Wire β] : Wire (Sum α β) where
  pack
    | .inl x => Tree.node (.kernel (.Con 2 1)) [(0, pack x)]
    | .inr y => Tree.node (.kernel (.Con 3 1)) [(0, pack y)]
  unpack
    | .opNode (.kernel (.Con 2 1)) [(0,x)] 1 false => (unpack x).map Sum.inl
    | .opNode (.kernel (.Con 3 1)) [(0,y)] 1 false => (unpack y).map Sum.inr
    | _ => none
  unpack_pack s := by
    cases s with
    | inl x =>
      change (unpack (pack x).val).map Sum.inl = some (Sum.inl x : Sum α β)
      rw [unpack_pack, Option.map_some]
    | inr y =>
      change (unpack (pack y).val).map Sum.inr = some (Sum.inr y : Sum α β)
      rw [unpack_pack, Option.map_some]

instance [Wire α] : Wire (Option α) :=
  via (β := Sum Unit α) (fun | none => .inl () | some x => .inr x)
    (fun | .inl _ => none | .inr x => some x) (by intro x; cases x <;> rfl)

instance : Wire Int :=
  via (β := Sum Nat Nat) (fun | .ofNat n => .inl n | .negSucc n => .inr n)
    (fun | .inl n => .ofNat n | .inr n => .negSucc n) (by intro x; cases x <;> rfl)

/-- Store the sequence as a single variadic constructor with zero-binder
edges. A large context does not add an equally deep chain of cons cells. -/
@[expose] def packList [Wire α] (xs : List α) : Tree :=
  Tree.node (.kernel (.Con 4 xs.length)) (xs.map fun x => (0, pack x)) (by
    rw [List.map_map]
    exact List.map_const')

@[expose] def unpackListField [Wire α] : Nat × UnfoldedNode24 → Option α
  | (0, t) => unpack t
  | _ => none

@[expose] def unpackList [Wire α] : UnfoldedNode24 → Option (List α)
  | .opNode (.kernel (.Con 4 n)) ts 1 false =>
    if n = ts.length then ts.mapM unpackListField else none
  | _ => none

theorem unpackList_packList [Wire α] (xs : List α) :
    unpackList (packList xs).val = some xs := by
  simp only [packList, Tree.node_val, unpackList, List.length_map, ↓reduceIte]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.mapM_cons, unpackListField, unpack_pack, ih]
    rfl

instance [Wire α] : Wire (List α) := ⟨packList, unpackList, unpackList_packList⟩

/-- Enumerations share the same checked index lookup. -/
@[expose, instance_reducible] def enum (xs : List α) (index : α → Nat) (left : ∀ x, xs[index x]? = some x) : Wire α :=
  via? index (fun n => xs[n]?) left

instance : Wire Bool := enum [false,true] Bool.toNat (by intro b; cases b <;> rfl)

end Wire
end Aurora.Core.ArenaDecoder
end
