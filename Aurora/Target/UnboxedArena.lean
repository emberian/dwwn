module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Core.GIDesc.CreditZipper

public section

set_option backward.match.sparseCases false

namespace Aurora.Target.NativeWasm

open Aurora.Core

/-! ## 1. Unboxed `DataRefinement` Word Arena (`UnboxedArena`, `ArenaLayout`) -/

/-- One field in a `GIDesc`/`Orn₀`-aligned flat record layout with `FIPGrade` and word width. -/
structure FieldLayout where
  grade     : FIPGrade
  wordWidth : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Physical `UInt64` word count occupied by a field: `.zero`-graded fields erase to `0` words. -/
@[expose] def fieldPhysicalWords (f : FieldLayout) : Nat :=
  if f.grade == .zero then 0 else f.wordWidth

/-- **Static `.zero`-Grade Physical Erasure (`zero_grade_zero_words`):**
Any `.zero`-graded field occupies strictly `0` words in the unboxed arena layout. -/
theorem zero_grade_zero_words (f : FieldLayout) (hZero : f.grade = .zero) :
    fieldPhysicalWords f = 0 := by
  unfold fieldPhysicalWords
  rw [hZero]
  rfl

section
-- Keep debug printing constructive too. The default list printer expands
-- a sparse two-argument match through the classical bitwise library.
local instance {α : Type} [Repr α] : Repr (List α) where
  reprPrec xs _ := Std.Format.text ("[" ++ String.intercalate ", " (xs.map reprStr) ++ "]")

local instance : Repr (Nat × FIPGrade) where
  reprPrec entry _ := "(" ++ repr entry.1 ++ ", " ++ repr entry.2 ++ ")"

local instance : Repr (Array UInt64) where
  reprPrec xs _ := "#" ++ repr xs.toList

/-- Flat unboxed record layout over an `Array UInt64` slab (`0` pointer headers, `0` refcounts). -/
structure ArenaLayout where
  fields : List FieldLayout
  deriving DecidableEq, Repr, Inhabited

/-- Total physical `UInt64` words required by `layout`. -/
@[expose] def ArenaLayout.totalWords (layout : ArenaLayout) : Nat :=
  layout.fields.foldl (fun acc f => acc + fieldPhysicalWords f) 0

/-- Flat unboxed `Array UInt64` word arena bounded by `SpaceBank` capacity (`0` GC, `0` refcount headers). -/
structure UnboxedArena where
  capacity : Nat
  used : Nat
  live : List (Nat × FIPGrade)
  reuseCredit : List Nat
  slab : Array UInt64
  slabSize : slab.size = capacity
  watermarkOk : used ≤ capacity
  partition : ((live.map Prod.fst) ++ reuseCredit).Perm (List.range used)
  deriving Repr

end

abbrev UnboxedArena.liveSet (a : UnboxedArena) := a.live.map Prod.fst

structure UnboxedArena.Valid (a : UnboxedArena) : Prop where
  bounded : a.used ≤ a.capacity
  size : a.slab.size = a.capacity
  liveUnique : a.liveSet.Nodup
  freeUnique : a.reuseCredit.Nodup
  free : ∀ i ∈ a.reuseCredit, i < a.used ∧ i ∉ a.liveSet
  owned : ∀ i ∈ a.liveSet, i < a.used ∧ i ∉ a.reuseCredit
  count : a.liveSet.length + a.reuseCredit.length = a.used

private theorem prefix_unique (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [List.range_succ]
    exact (List.perm_append_singleton _ _).symm.nodup
      (List.nodup_cons.mpr ⟨fun h => Nat.lt_irrefl _ (List.mem_range.mp h),ih⟩)

theorem UnboxedArena.valid (a : UnboxedArena) : a.Valid := by
  obtain ⟨l, r, sep⟩ := List.nodup_append.mp (a.partition.symm.nodup (prefix_unique _))
  have lt : ∀ i ∈ a.liveSet ++ a.reuseCredit, i < a.used := fun _ h => List.mem_range.mp (a.partition.mem_iff.mp h)
  exact ⟨a.watermarkOk, a.slabSize, l, r,
    fun i hi => ⟨lt i (List.mem_append_right _ hi), fun h => sep i h i hi rfl⟩,
    fun i hi => ⟨lt i (List.mem_append_left _ hi), fun h => sep i hi i h rfl⟩,
    by simpa only [List.length_append, List.length_range] using a.partition.length_eq⟩

@[expose] def initUnboxedArena (cap : Nat) : UnboxedArena :=
  ⟨cap, 0, [], [], Array.replicate cap 0, Array.size_replicate, Nat.zero_le _, .nil⟩

/-- Only the current unique owner may transfer an allocated slot to the free list. -/
@[expose] def freeUniqSlot (a : UnboxedArena) (off : Nat) : Option UnboxedArena :=
  if h : (off, FIPGrade.uniq) ∈ a.live then
    some { a with
      live := (GIDesc.releaseOwned h).val
      reuseCredit := off :: a.reuseCredit
      partition := List.perm_middle.trans
        ((((GIDesc.releaseOwned h).property.map Prod.fst).append_right a.reuseCredit).symm.trans a.partition) }
  else none

theorem free_rejected_of_not_live (a : UnboxedArena) (i : Nat) (h : i ∉ a.liveSet) :
    freeUniqSlot a i = none :=
  dite_eq_right (fun he => h (List.mem_map_of_mem (f := Prod.fst) he))

theorem double_free_and_unallocated_free_rejected :
    freeUniqSlot (initUnboxedArena 1) 0 = none ∧
    ((freeUniqSlot (initUnboxedArena 1) 0).bind (fun b => freeUniqSlot b 0)) = none ∧
    (∀ (a : UnboxedArena) i, a.used ≤ i → freeUniqSlot a i = none) ∧
    (∀ (a b : UnboxedArena) i, freeUniqSlot a i = some b → freeUniqSlot b i = none) := by
  refine ⟨rfl, rfl, fun a i hi => free_rejected_of_not_live a i
    (fun h => Nat.not_lt.mpr hi (a.valid.owned i h).1), ?_⟩
  intro a b i h
  apply free_rejected_of_not_live
  apply (b.valid.free i ?_).2
  unfold freeUniqSlot at h
  split at h
  · cases h
    exact List.mem_cons_self
  · cases h

/-- Proof fields erase. Both paths use the same single-word write. -/
@[expose] def UnboxedArena.install (a : UnboxedArena) (g : FIPGrade) (v : UInt64)
    (i n : Nat) (rest : List Nat) (lt : i < a.slab.size) (le : n ≤ a.capacity)
    (part : (i :: (a.liveSet ++ rest)).Perm (List.range n)) : Nat × UnboxedArena :=
  (i, ⟨a.capacity, n, (i,g) :: a.live, rest, a.slab.set i v lt,
    by rw [Array.size_set, a.slabSize], le, part⟩)

@[expose] def UnboxedArena.bump (a : UnboxedArena) (g : FIPGrade) (v : UInt64) :
    Option (Nat × UnboxedArena) :=
  if h : a.used < a.capacity then
    some (a.install g v a.used (a.used+1) a.reuseCredit (by rw [a.slabSize]; exact h) h
      (by rw [List.range_succ]; exact (a.partition.cons _).trans (List.perm_append_singleton _ _).symm))
  else none

@[expose] def allocFromArena (a : UnboxedArena) (grade : FIPGrade) (val : UInt64) :
    Option (Nat × UnboxedArena) :=
  if grade = .zero then some (0,a)
  else if grade = .uniq then
    match h : a.reuseCredit with
    | [] => a.bump grade val
    | i :: rest =>
      have lt := (a.valid.free i (by rw [h]; exact List.mem_cons_self)).1
      some (a.install grade val i a.used rest
        (by rw [a.slabSize]; exact Nat.lt_of_lt_of_le lt a.watermarkOk) a.watermarkOk
        (List.perm_middle.symm.trans (by rw [← h]; exact a.partition)))
  else a.bump grade val

theorem allocUniqSlot_fresh_disjoint_and_frame (a : UnboxedArena) (v : UInt64)
    {i : Nat} {b : UnboxedArena} (h : allocFromArena a .uniq v = some (i,b)) :
    i ∉ a.liveSet ∧ b.live = (i, .uniq) :: a.live ∧ b.slab[i]? = some v ∧
    (∀ j ∈ a.liveSet, b.slab[j]? = a.slab[j]?) ∧
    b.liveSet.length + b.reuseCredit.length = b.used ∧ b.capacity = a.capacity := by
  have effect : ∃ lt : i < a.slab.size,
      b.live = (i, .uniq) :: a.live ∧ b.slab = a.slab.set i v lt ∧ b.capacity = a.capacity := by
    simp only [allocFromArena, reduceCtorEq, ↓reduceIte] at h
    split at h
    · unfold UnboxedArena.bump at h
      split at h
      · cases h; exact ⟨by rw [a.slabSize]; assumption, rfl, rfl, rfl⟩
      · cases h
    · rename_i i xs hc
      have lt := (a.valid.free i (by rw [hc]; exact List.mem_cons_self)).1
      cases h
      exact ⟨by rw [a.slabSize]; exact Nat.lt_of_lt_of_le lt a.watermarkOk, rfl, rfl, rfl⟩
  obtain ⟨lt, live, slab, cap⟩ := effect
  have nd := b.valid.liveUnique
  rw [UnboxedArena.liveSet, live, List.map_cons, List.nodup_cons] at nd
  refine ⟨nd.1, live, by rw [slab, Array.getElem?_set_self], ?_, b.valid.count, cap⟩
  intro j hj
  rw [slab, Array.getElem?_set_ne lt (fun eq => nd.1 (eq.symm ▸ hj))]

theorem read_after_alloc_frame (a : UnboxedArena) (v : UInt64)
    {i : Nat} {b : UnboxedArena} (h : allocFromArena a .uniq v = some (i,b)) :
    ∀ j ∈ a.liveSet, b.slab[j]? = a.slab[j]? :=
  (allocUniqSlot_fresh_disjoint_and_frame a v h).2.2.2.1

theorem arena_zero_gc_invariant (a : UnboxedArena) (val : UInt64) :
    (allocFromArena a .zero val = some (0, a)) ∧
    (∀ off rest, a.reuseCredit = off :: rest →
      ∃ b, allocFromArena a .uniq val = some (off, b) ∧
            b.used = a.used ∧ b.reuseCredit = rest ∧ b.slab[off]? = some val) ∧
    (∀ grade off b, allocFromArena a grade val = some (off, b) → b.Valid) ∧
    (∀ off b, freeUniqSlot a off = some b → b.Valid) := by
  refine ⟨rfl, ?_, fun _ _ b _ => b.valid, fun _ b _ => b.valid⟩
  intro off rest hc
  simp only [allocFromArena, reduceCtorEq, ↓reduceIte]
  split
  · rename_i h
    rw [hc] at h
    cases h
  · rename_i i xs h
    rw [hc] at h
    cases h
    have lt := (a.valid.free off (by rw [hc]; exact List.mem_cons_self)).1
    exact ⟨_, rfl, rfl, rfl, Array.getElem?_set_self
      (by rw [a.slabSize]; exact Nat.lt_of_lt_of_le lt a.watermarkOk)⟩

universe u
open GIDesc.Zipper in
/-- A traversal on the arena may temporarily reverse only the pointers
in its unique footprint. All free words and other owners remain framed. -/
theorem arena_traverse_frame {I : Type u} {D : GIDesc.GIDesc I} {i : I} {L : D.Layout}
    {t : GIDesc.MuGIDesc D i} {p : Nat} {R : List Nat} (a : UnboxedArena)
    (ok : StoreTyped L a.slab t p R) (owned : ∀ j ∈ R, (j,FIPGrade.uniq) ∈ a.live)
    (f : Visit) (acc : UInt64) :
    traverse f a.slab p acc = leave a.slab p 0 (spec L f t acc) ∧
    ∀ m j, (j,FIPGrade.uniq) ∉ a.live ∨ j ∈ a.reuseCredit →
      (run f m (enter a.slab p 0 0 acc)).store[j]? = a.slab[j]? := by
  have total := GIDesc.zipper_traverse_fip_total_and_zero_alloc f acc ok
  refine ⟨total.1, fun m j h => (total.2.2.2 m).2 j ?_⟩
  intro hj
  exact h.elim (fun hn => hn (owned j hj)) (fun hf => (a.valid.free j hf).2
    (List.mem_map_of_mem (f := Prod.fst) (owned j hj)))

section Traversal
open GIDesc.Zipper

/-- Install a fully occupied slab. Allocation details stay outside the slab. -/
def UnboxedArena.ofSlab (s : Array UInt64) (grade : Nat → FIPGrade) : UnboxedArena :=
  ⟨s.size,s.size,(List.range s.size).map (fun i => (i,grade i)),[],s,rfl,Nat.le_refl _,
    by simp [List.map_map,Function.comp_def]⟩

/-- Check the arena's current authority for every word of a typed tree
before replacing any child by a return link. Shape and typing proofs erase. -/
def UnboxedArena.tryTraverse {I : Type u} {D : GIDesc.GIDesc I} {i : I} {L : D.Layout}
    {t : GIDesc.MuGIDesc D i} {p : Nat} {R : List Nat} (a : UnboxedArena)
    (_typed : StoreTyped L a.slab t p R) (f : Visit) (acc : UInt64) : Option State :=
  if R.all (fun j => decide ((j,FIPGrade.uniq) ∈ a.live)) then
    some (traverse f a.slab p acc)
  else none

theorem UnboxedArena.tryTraverse_spec {I : Type u} {D : GIDesc.GIDesc I} {i : I} {L : D.Layout}
    {t : GIDesc.MuGIDesc D i} {p : Nat} {R : List Nat} (a : UnboxedArena)
    (ok : StoreTyped L a.slab t p R) (f : Visit) (acc : UInt64) :
    a.tryTraverse ok f acc =
      if R.all (fun j => decide ((j,FIPGrade.uniq) ∈ a.live)) then
        some (leave a.slab p 0 (spec L f t acc))
      else none := by
  unfold tryTraverse
  split
  · rename_i h
    have owned := fun j hj => of_decide_eq_true (List.all_eq_true.mp h j hj)
    rw [(arena_traverse_frame a ok owned f acc).1]
  · rfl

theorem UnboxedArena.tryTraverse_rejected {I : Type u} {D : GIDesc.GIDesc I} {i : I}
    {L : D.Layout} {t : GIDesc.MuGIDesc D i} {p : Nat} {R : List Nat} (a : UnboxedArena)
    (ok : StoreTyped L a.slab t p R) (f : Visit) (acc : UInt64)
    (j : Nat) (hj : j ∈ R) (denied : (j,FIPGrade.uniq) ∉ a.live) :
    a.tryTraverse ok f acc = none := by
  unfold tryTraverse
  exact ite_eq_right (fun h => denied (of_decide_eq_true (List.all_eq_true.mp h j hj)))

open BinaryCheck in
def checkArenaZipper : Bool :=
  let owned := UnboxedArena.ofSlab slab (fun j => if j < 8 then .uniq else .omega)
  let shared := UnboxedArena.ofSlab slab (fun j => if j = 1 then .omega else .uniq)
  let accepted := owned.tryTraverse binary_store digest 0
  let refused := shared.tryTraverse binary_store digest 0
  check && refused.isNone && accepted.any (fun x => x.acc.toNat == 12 && (read x.store 8).toNat == 999)

end Traversal

/-- Run the audited failure trace and then a legal free/reuse cycle
with a neighboring immutable word. -/
def checkArenaReuse : Bool := Id.run do
  let a := initUnboxedArena 2
  if (freeUniqSlot a 0).isSome then return false
  let some (i,b) := allocFromArena a .uniq 11 | return false
  let some (j,c) := allocFromArena b .omega 22 | return false
  if (freeUniqSlot c j).isSome then return false
  let some d := freeUniqSlot c i | return false
  if (freeUniqSlot d i).isSome then return false
  let some (k,e) := allocFromArena d .uniq 33 | return false
  return i == k && k != j && e.used == 2 && (allocFromArena e .uniq 44).isNone &&
    (e.slab[k]?.getD 0).toNat == 33 && (e.slab[j]?.getD 0).toNat == 22

end Aurora.Target.NativeWasm
end
