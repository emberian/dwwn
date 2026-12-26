module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Target.LiveSlotAlloc

/-! The greedy allocator uses at most one word beyond the largest live cut.
This bound concerns the proposal itself, even before checking the frame or
any placement. The extra word is for storing an otherwise dead result. -/

set_option autoImplicit false
public section

namespace Aurora.Target.SbpfV3

open Aurora.Core.Syntax
open Aurora.Target.Receiver

private theorem markSlot_size (a : Array Bool) (p : Nat × Nat) :
    (markSlot a p).size = a.size := by
  unfold markSlot
  split
  · exact Array.size_set _
  · rfl

private theorem markSlot_read (a : Array Bool) (p : Nat × Nat) (i : Nat) (hi : i < a.size) :
    occupied (markSlot a p) i = ((p.2 == i) || occupied a i) := by
  have h : i < (markSlot a p).size := (markSlot_size a p).symm ▸ hi
  rw [occupied, dite_eq_left h, occupied, dite_eq_left hi]
  unfold markSlot
  split
  · next hp =>
    rw [Array.getElem_set]
    cases eq : p.2 == i with
    | false => rw [ite_eq_right (Nat.ne_of_beq_eq_false eq), Bool.false_or]
    | true => rw [ite_eq_left (Nat.eq_of_beq_eq_true eq), Bool.true_or]
  · next hp =>
    rw [beq_eq_false_iff_ne.mpr (show p.2 ≠ i from fun e => hp (e.symm ▸ hi)), Bool.false_or]

private theorem busy_fold (m : LiveMap) (a : Array Bool) (i : Nat) (hi : i < a.size) :
    occupied (m.foldl markSlot a) i = (m.any (fun p => p.2 == i) || occupied a i) := by
  induction m generalizing a with
  | nil => rfl
  | cons p m ih =>
    rw [List.foldl_cons, ih _ (by rw [markSlot_size]; exact hi), markSlot_read a p i hi,
      List.any_cons, Bool.or_assoc, Bool.or_left_comm]

private theorem firstFreeFrom_eq (busy : Array Bool) (i n : Nat) :
    firstFreeFrom busy i n =
      ((List.range' i n).find? fun j => !occupied busy j).getD (i + n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [firstFreeFrom, List.range'_succ, List.find?_cons]
    cases occupied busy i with
    | false => rfl
    | true =>
      change firstFreeFrom busy (i + 1) n =
        ((List.range' (i + 1) n).find? fun j => !occupied busy j).getD (i + (n + 1))
      rw [ih, Nat.succ_add]
      rfl

/-- Pointwise occupancy, hence exactly the least reusable slot, even if
the proposed locations were sparse or duplicated. -/
theorem firstFree_eq (m : LiveMap) :
    firstFree m =
      ((List.range m.length).find? fun i => !m.any fun p => p.2 == i).getD m.length := by
  dsimp only [firstFree]
  rw [firstFreeFrom_eq, Nat.zero_add, ← List.range_eq_range']
  apply congrArg (fun x : Option Nat => x.getD m.length)
  suffices ∀ xs : List Nat, (∀ i ∈ xs, i < m.length) →
      (xs.find? fun i => !occupied (m.foldl markSlot (Array.replicate m.length false)) i) =
      (xs.find? fun i => !m.any fun p => p.2 == i) from
    this _ fun _ h => List.mem_range.mp h
  intro xs
  induction xs with
  | nil => intro; rfl
  | cons i xs ih =>
    intro h
    have lt : i < (Array.replicate m.length false).size := by
      rw [Array.size_replicate]
      exact h i (.head _)
    rw [List.find?_cons, List.find?_cons, ih (fun _ hi => h _ (.tail _ hi)),
      busy_fold m _ i lt, occupied, dite_eq_left lt, Array.getElem_replicate, Bool.or_false]

private theorem firstFree_le (m : LiveMap) : firstFree m ≤ m.length := by
  rw [firstFree_eq]
  cases h : (List.range m.length).find? _ with
  | none => exact Nat.le_refl _
  | some i => exact Nat.le_of_lt (List.mem_range.mp (List.mem_of_find?_eq_some h))

private theorem lookup_mem {m : LiveMap} {i s : Nat} (h : m.lookup i = some s) :
    (i,s) ∈ m := by
  obtain ⟨l, r, eq, _⟩ := List.lookup_eq_some_iff.mp h
  rw [eq]
  exact List.mem_append_right _ (.head _)

private theorem lookup_missing {m : LiveMap} {i : Nat} (h : m.lookup i = none) :
    i ∉ m.map Prod.fst := by
  intro hi
  obtain ⟨pair, hp, eq⟩ := List.mem_map.mp hi
  exact (bne_iff_ne.mp (List.lookup_eq_none_iff.mp h pair hp)) eq.symm

private theorem loc_mem {m : LiveMap} {i : Nat} (h : i ∈ m.map Prod.fst) :
    (i, liveLoc m i) ∈ m := by
  unfold liveLoc
  cases he : m.lookup i with
  | none => exact (lookup_missing he h).elim
  | some s => exact lookup_mem he

private theorem demand_preserves (m : LiveMap) (i : Nat) : List.IsSuffix m (demand m i) := by
  unfold demand
  split
  · exact List.suffix_refl _
  · exact List.suffix_cons _ _

private theorem folded_preserves (m : LiveMap) (reads : List Nat) :
    List.IsSuffix m (reads.foldl demand m) := by
  induction reads generalizing m with
  | nil => exact List.suffix_refl _
  | cons i reads ih => exact (demand_preserves m i).trans (ih _)

private theorem demand_key (m : LiveMap) (i k : Nat) :
    k ∈ (demand m i).map Prod.fst ↔ k = i ∨ k ∈ m.map Prod.fst := by
  unfold demand
  cases h : m.lookup i with
  | none => exact List.mem_cons
  | some s =>
    have hi : i ∈ m.map Prod.fst := List.mem_map.mpr ⟨_, lookup_mem h, rfl⟩
    exact ⟨Or.inr, fun p => p.elim (fun e => e.symm ▸ hi) id⟩

private theorem folded_keys (m : LiveMap) (reads : List Nat) (k : Nat) :
    k ∈ (reads.foldl demand m).map Prod.fst ↔ k ∈ reads ∨ k ∈ m.map Prod.fst := by
  induction reads generalizing m with
  | nil => simp only [List.foldl_nil, List.not_mem_nil, false_or]
  | cons i reads ih =>
    rw [List.foldl_cons, ih, demand_key, List.mem_cons, or_assoc, or_left_comm]

private def through (n : Nat) (op : VOp UInt64) (m : LiveMap) : LiveMap :=
  match op with
  | .assertZero _ => m
  | .loadConst _ | .loadInput _ | .addWires .. | .subWires .. | .mulWires ..
  | .negWire _ | .scaleWire .. => m.filter fun p => p.1 != n

private theorem before_eq (n : Nat) (op : VOp UInt64) (m : LiveMap) :
    (proposeSlots n op m).before = (liveReads op).foldl demand (through n op m) := by
  cases op <;> rfl

/-- At a cut, keep the sources and erase just the definition from the
following cut. Assertions introduce no definition. -/
theorem live_cut_step (n : Nat) (op : VOp UInt64) (m : LiveMap) (i : Nat) :
    i ∈ (proposeSlots n op m).before.map Prod.fst ↔
      i ∈ liveReads op ∨ (i ∈ m.map Prod.fst ∧ (nextVDef n op = n ∨ i ≠ n)) := by
  rw [before_eq, folded_keys]
  apply or_congr_right
  have kill : i ∈ (m.filter fun p => p.1 != n).map Prod.fst ↔
      i ∈ m.map Prod.fst ∧ i ≠ n := by
    constructor
    · intro h
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      obtain ⟨hm, hne⟩ := List.mem_filter.mp hp
      exact ⟨List.mem_map.mpr ⟨p, hm, rfl⟩, bne_iff_ne.mp hne⟩
    · rintro ⟨hm, hne⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, bne_iff_ne.mpr hne⟩, rfl⟩
  cases op <;> simp only [through, nextVDef, Nat.succ_ne_self, false_or, true_or, and_true, kill]

private theorem fold_length (m : LiveMap) (reads : List Nat) :
    m.length ≤ (reads.foldl demand m).length := by
  induction reads generalizing m with
  | nil => exact Nat.le_refl _
  | cons i reads ih =>
    apply Nat.le_trans _ (ih (demand m i))
    unfold demand
    split
    · exact Nat.le_refl _
    · exact Nat.le_succ _

private def InWidth (m : LiveMap) (w : Nat) : Prop := ∀ p ∈ m, p.2 < w

private theorem folded_width (m : LiveMap) (reads : List Nat) (w : Nat)
    (old : InWidth m w) (room : (reads.foldl demand m).length ≤ w) :
    InWidth (reads.foldl demand m) w := by
  induction reads generalizing m with
  | nil => exact old
  | cons i reads ih =>
    refine ih (demand m i) ?_ room
    have le := Nat.le_trans (fold_length (demand m i) reads) room
    unfold demand at le ⊢
    split
    · exact old
    · next h =>
      rw [ite_eq_right h] at le
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact Nat.lt_of_le_of_lt (firstFree_le m) le
      · exact old p hp

private theorem max_reads (m : LiveMap) (reads : List Nat) (w start : Nat)
    (a : start ≤ w) (b : ∀ i ∈ reads, liveLoc m i + 1 ≤ w) :
    (reads.foldl (fun t i => max t (liveLoc m i + 1)) start) ≤ w := by
  induction reads generalizing start with
  | nil => exact a
  | cons i reads ih =>
    exact ih _ (Nat.max_le.mpr ⟨a, b i (.head _)⟩) fun j hj => b j (.tail _ hj)

private structure WidthBound (a : LivePlan) : Prop where
  count : a.before.length ≤ a.width
  locations : InWidth a.before a.width
  words : a.words ≤ a.width + 1

private theorem width_bound (n : Nat) (ops : List (VOp UInt64)) :
    WidthBound (allocateSlots n ops) := by
  induction ops generalizing n with
  | nil => exact ⟨Nat.le_refl _, fun _ hp => (List.not_mem_nil hp).elim, Nat.zero_le _⟩
  | cons op ops ih =>
    rw [allocateSlots_cons]
    let tail := allocateSlots (nextVDef n op) ops
    let m := tail.before
    let p := proposeSlots n op m
    let w := max p.before.length tail.width
    have t : WidthBound tail := ih _
    have old : tail.width ≤ w := Nat.le_max_right _ _
    have room : p.before.length ≤ w := Nat.le_max_left _ _
    have loc : InWidth p.before w := by
      unfold p at room ⊢
      rw [before_eq] at room ⊢
      apply folded_width _ _ _ _ room
      intro pair hp
      apply Nat.lt_of_lt_of_le _ old
      apply t.locations
      unfold through at hp
      cases op with
      | assertZero => exact hp
      | _ => exact (List.mem_filter.mp hp).1
    have dst : p.dst ≤ w := by
      have b : (m.lookup n).getD (firstFree m) ≤ tail.width := by
        cases h : m.lookup n with
        | none => exact Nat.le_trans (firstFree_le m) t.count
        | some s => exact Nat.le_of_lt (t.locations _ (lookup_mem h))
      apply Nat.le_trans _ old
      cases op with
      | assertZero => exact Nat.zero_le _
      | _ => exact b
    refine ⟨room, loc, Nat.max_le.mpr ⟨?_, Nat.le_trans t.words (Nat.succ_le_succ old)⟩⟩
    change placementWords p op ≤ w + 1
    unfold placementWords
    apply max_reads
    · cases op with
      | assertZero => exact Nat.zero_le _
      | _ => exact Nat.succ_le_succ dst
    · intro i hi
      exact Nat.le_succ_of_le (loc _ (loc_mem ((live_cut_step n op m i).mpr (.inl hi))))

/-- A universal bound for the unvalidated greedy proposal. Whole-program
length, typing and the external frame limit play no role in this inequality. -/
theorem allocateSlots_words_le (n : Nat) (ops : List (VOp UInt64)) :
    (allocateSlots n ops).words ≤ (allocateSlots n ops).width + 1 :=
  (width_bound n ops).words

/-! ## Allocation succeeds for every representable source -/

-- Count the first n distinct names in an arbitrary multiset without assuming
-- the allocator has already produced a valid arrangement.
private theorem range_fits (xs : List Nat) (n : Nat)
    (all : ∀ i, i < n → i ∈ xs) : n ≤ xs.length := by
  induction n generalizing xs with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨left, right, rfl⟩ := List.append_of_mem (all n (Nat.lt_succ_self n))
    have sub : n ≤ (left ++ right).length := by
      apply ih
      intro i hi
      rcases List.mem_append.mp (all i (Nat.lt_succ_of_lt hi)) with h | h
      · exact List.mem_append.mpr (.inl h)
      · rcases List.mem_cons.mp h with eq | h
        · exact (Nat.ne_of_lt hi eq).elim
        · exact List.mem_append.mpr (.inr h)
    rw [List.length_append, List.length_cons, Nat.add_succ left.length right.length, ← List.length_append]
    exact Nat.succ_le_succ sub

/-- The default of the first-free search is safe even for a fragmented
assignment. If the scan found no hole, all m locations below m are occupied. -/
theorem firstFree_fresh (m : LiveMap) : firstFree m ∉ m.map Prod.snd := by
  rw [firstFree_eq]
  cases h : (List.range m.length).find? _ with
  | some i =>
    intro hi
    obtain ⟨p, hp, he⟩ := List.mem_map.mp hi
    have found := List.find?_some h
    rw [Bool.not_eq_true'] at found
    exact (List.any_eq_false.mp found p hp) (Nat.beq_eq.mpr he)
  | none =>
    intro hi
    have tooMany : m.length + 1 ≤ (m.map Prod.snd).length := by
      apply range_fits
      intro i lt
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with lt | eq
      · have busy := List.find?_eq_none.mp h i (List.mem_range.mpr lt)
        rw [Bool.not_eq_true', Bool.not_eq_false] at busy
        obtain ⟨p, hp, hs⟩ := List.any_eq_true.mp busy
        exact List.mem_map.mpr ⟨p, hp, Nat.eq_of_beq_eq_true hs⟩
      · exact eq.symm ▸ hi
    rw [List.length_map] at tooMany
    exact Nat.not_succ_le_self _ tooMany

private structure Separate (m : LiveMap) : Prop where
  wires : (m.map Prod.fst).Nodup
  slots : (m.map Prod.snd).Nodup

private theorem folded_separate (m : LiveMap) (reads : List Nat) (h : Separate m) :
    Separate (reads.foldl demand m) := by
  induction reads generalizing m with
  | nil => exact h
  | cons i reads ih =>
    apply ih
    unfold demand
    cases he : m.lookup i with
    | some s => exact h
    | none =>
      exact ⟨List.nodup_cons.mpr ⟨lookup_missing he, h.wires⟩,
        List.nodup_cons.mpr ⟨firstFree_fresh m, h.slots⟩⟩

private theorem separate (n : Nat) (ops : List (VOp UInt64)) :
    Separate (allocateSlots n ops).before := by
  induction ops generalizing n with
  | nil => exact ⟨List.nodup_nil, List.nodup_nil⟩
  | cons op ops ih =>
    have t := ih (nextVDef n op)
    rw [allocateSlots_cons, placeBefore]
    dsimp only
    rw [before_eq]
    apply folded_separate
    cases op with
    | assertZero => exact t
    | _ =>
      exact ⟨t.wires.sublist (List.filter_sublist.map Prod.fst),
        t.slots.sublist (List.filter_sublist.map Prod.snd)⟩

/-- Live cut sizes count distinct wires. No two are assigned the same word. -/
theorem allocateSlots_separate (n : Nat) (ops : List (VOp UInt64)) :
    ((allocateSlots n ops).before.map Prod.fst).Nodup ∧
      ((allocateSlots n ops).before.map Prod.snd).Nodup :=
  ⟨(separate n ops).wires, (separate n ops).slots⟩

private theorem unique {m : LiveMap} (f : Nat × Nat → Nat) {a b : Nat × Nat}
    (h : (m.map f).Nodup) (ha : a ∈ m) (hb : b ∈ m) (he : f a = f b) : a = b := by
  induction m with
  | nil => exact (List.not_mem_nil ha).elim
  | cons c m ih =>
    obtain ⟨miss, tail⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact (miss (List.mem_map.mpr ⟨_, hb', he.symm⟩)).elim
    · exact (miss (List.mem_map.mpr ⟨_, ha', he⟩)).elim
    · exact ih tail ha' hb'

private theorem used_iff {m : LiveMap} (n : Nat) (s : Separate m)
    {i k : Nat} (mem : (i,k) ∈ m) :
    i = n ↔ k = (m.lookup n).getD (firstFree m) := by
  cases h : m.lookup n with
  | some j =>
    have h' := lookup_mem h
    exact ⟨fun e => congrArg Prod.snd (unique _ s.wires mem h' e),
      fun e => congrArg Prod.fst (unique _ s.slots mem h' e)⟩
  | none =>
    exact ⟨fun e => (lookup_missing h (List.mem_map.mpr ⟨_, mem, e⟩)).elim,
      fun e => (firstFree_fresh m (List.mem_map.mpr ⟨_, mem, e⟩)).elim⟩

private theorem store_ok (n : Nat) (m : LiveMap) (p : Placement)
    (s : Separate m) (dst : p.dst = (m.lookup n).getD (firstFree m))
    (pass : List.IsSuffix (m.filter fun x => x.1 != n) p.before) (hd : p.dst < 512) :
    checkStore n p m = true := by
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true hd, List.isSuffixOf_iff_suffix.mpr pass⟩, List.all_eq_true.mpr ?_⟩
  rintro ⟨i,k⟩ mem
  have eq : i = n ↔ k = p.dst := by rw [dst]; exact used_iff n s mem
  dsimp only
  split
  · next h => exact decide_eq_true (eq.mp h)
  · next h =>
    exact decide_eq_true (fun bad => h (eq.mpr bad))

private theorem read_scope {n arity : Nat} {op : VOp UInt64}
    (h : vopReadsInScope arity n op = true) :
    ∀ i ∈ liveReads op, i < n := by
  cases op <;> simp only [liveReads, vopReadsInScope, Bool.and_eq_true, decide_eq_true_eq,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq, or_imp, forall_and, false_implies,
    implies_true] at h ⊢ <;> first | exact h | trivial

private theorem checked_plan {arity n : Nat} (ops : List (VOp UInt64))
    (scope : checkVProgWellScopedFrom arity n ops = true)
    (arityOk : arity ≤ 4096)
    (room : (allocateSlots n ops).width < 512) :
    (allocateSlots n ops).checked = true ∧
      ∀ i ∈ (allocateSlots n ops).before.map Prod.fst, i < n := by
  induction ops generalizing n with
  | nil => exact ⟨rfl, fun _ hm => (List.not_mem_nil hm).elim⟩
  | cons op ops ih =>
    rw [allocateSlots_cons] at room ⊢
    rw [checkVProgWellScopedFrom, Bool.and_eq_true] at scope
    obtain ⟨r, restScope⟩ := scope
    let m := (allocateSlots (nextVDef n op) ops).before
    let p := proposeSlots n op m
    have w := width_bound (nextVDef n op) ops
    have tailRoom : (allocateSlots (nextVDef n op) ops).width < 512 :=
      Nat.lt_of_le_of_lt (Nat.le_max_right p.before.length _) room
    obtain ⟨checked, defined⟩ := ih restScope tailRoom
    refine ⟨Bool.and_eq_true_iff.mpr ⟨?_, checked⟩, ?_⟩
    · refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_, ?_⟩
      · intro i hi
        have mem := loc_mem ((live_cut_step n op m i).mpr (.inl hi))
        have bound : liveLoc p.before i < 512 :=
          Nat.lt_trans ((show WidthBound (placeBefore n op (allocateSlots (nextVDef n op) ops)) by
            rw [← allocateSlots_cons]; exact width_bound _ _).locations _ mem) room
        exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true bound, decide_eq_true mem⟩
      · have d : (m.lookup n).getD (firstFree m) < 512 := by
          cases he : m.lookup n with
          | none => exact Nat.lt_of_le_of_lt (Nat.le_trans (firstFree_le m) w.count) tailRoom
          | some k => exact Nat.lt_trans (w.locations _ (lookup_mem he)) tailRoom
        have store := store_ok n m p (separate _ _)
        have preserved : List.IsSuffix (through n op m) p.before := by
          unfold p
          rw [before_eq]
          exact folded_preserves _ _
        cases op with
        | assertZero =>
          exact List.isSuffixOf_iff_suffix.mpr preserved
        | loadInput i =>
          exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true r) arityOk),
            store rfl preserved d⟩
        | _ => exact store rfl preserved d
    · intro i hi
      rcases (live_cut_step n op m i).mp hi with read | ⟨mem, eq | ne⟩
      · exact read_scope r i read
      · exact eq ▸ defined i mem
      · have le : nextVDef n op ≤ n+1 := by
          cases op with
          | assertZero => exact Nat.le_succ _
          | _ => exact Nat.le_refl _
        exact (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (defined i mem) le))).resolve_right ne

/-- The validator cannot reject a well-scoped, representable kernel with
one spare word at the largest live cut and enough compute units. -/
theorem compileVProgLiveSlots_complete (arity : Nat) (ops : List (VOp UInt64))
    (scope : checkVProgWellScoped arity ops = true)
    (arityOk : arity ≤ 4096) (width : (allocateSlots 0 ops).width < 512)
    (budget : (allocateSlots 0 ops).body.length + 5 ≤ 1400000) :
    compileVProgLiveSlots arity ops = some (predicateCode arity (allocateSlots 0 ops).body) := by
  obtain ⟨checked, defined⟩ := checked_plan (n := 0) ops scope arityOk width
  have empty : (allocateSlots 0 ops).before = [] := by
    cases he : (allocateSlots 0 ops).before with
    | nil => rfl
    | cons p t =>
      rw [he] at defined
      exact (Nat.not_lt_zero _ (defined p.1 (.head _))).elim
  have bound := allocateSlots_words_le 0 ops
  have fits : (allocateSlots 0 ops).fits = true :=
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨checked, List.isEmpty_iff.mpr empty⟩, decide_eq_true bound⟩,
      decide_eq_true (Nat.le_trans bound width)⟩, decide_eq_true budget⟩
  simp only [compileVProgLiveSlots, checkedLiveBody_eq, arityOk, scope, fits, decide_true,
    Bool.and_true, ↓reduceIte, Option.map_some]

/-- Two wires enter the block. The first is retired by the ADD, so its
physical word can hold the sum while the second input remains live. -/
private theorem placement_witness :
    let a := allocateSlots 2 [.addWires 0 1, .subWires 2 1, .assertZero 3]
    WidthBound a ∧ Separate a.before ∧ InWidth a.before 2 ∧ a.width = 2 ∧ a.words = 2 := by
  let ops : List (VOp UInt64) := [.addWires 0 1, .subWires 2 1, .assertZero 3]
  have h := width_bound 2 ops
  have hw : (allocateSlots 2 ops).width = 2 := by decide +kernel
  exact ⟨h, separate 2 ops, hw ▸ h.locations, hw, by decide +kernel⟩

end Aurora.Target.SbpfV3
end
