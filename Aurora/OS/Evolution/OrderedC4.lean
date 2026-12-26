module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Std.Data.TreeMap.Lemmas
public import Std.Data.TreeSet.Lemmas

/-!
# Ordered C4 inheritance

Following Obend's C4, reserve the longest marked suffix, merge the remaining
orders by first eligible head, and check the complete result against each
original order and suffix. A layer table shares a diamond's common ancestors
at each depth. Fuel bounds ancestry depth, not the number of distinct parents.
-/

@[expose] public section
namespace Aurora.OS.Evolution

structure C4Graph where
  parents : Nat → List Nat
  isSuffix : Nat → Bool := fun _ => false

namespace C4

abbrev Order := List Nat

def suffixPart (g : C4Graph) (row : Order) : Order :=
  row.dropWhile (fun p => !g.isSuffix p)

def firstEligible (rows : List Order) : Option Nat :=
  rows.findSome? fun row =>
    match row with
    | [] => none
    | p :: _ => if rows.any (fun r => r.tail.contains p) then none else some p

def popHead (p : Nat) : Order → Order
  | [] => []
  | x :: xs => if x == p then xs else x :: xs

/-- Each choice removes a head from at least one row, so the sum of
row lengths suffices regardless of sharing. -/
def merge : Nat → List Order → Option Order
  | 0, rows => if rows.all List.isEmpty then some [] else none
  | n + 1, rows =>
    if rows.all List.isEmpty then some [] else do
      let p ← firstEligible rows
      return p :: (← merge n (rows.map (popHead p)))

/- Index every tail occurrence, including repetitions in a single row.
Only the element promoted to head leaves the tail when a row advances. -/
abbrev TailCounts := Std.TreeMap Nat Nat

def addOccurrence (counts : TailCounts) (x : Nat) : TailCounts :=
  counts.insert x (counts.getD x 0 + 1)

def addTail (counts : TailCounts) (row : Order) : TailCounts :=
  row.tail.foldl addOccurrence counts

def promote (p : Nat) (counts : TailCounts) : Order → TailCounts
  | y :: x :: _ => if y == p then counts.insert x (counts.getD x 0 - 1) else counts
  | _ => counts

def firstIndexed (rows : List Order) (counts : TailCounts) : Option Nat :=
  rows.findSome? fun row =>
    match row with
    | [] => none
    | p :: _ => if 0 < counts.getD p 0 then none else some p

def mergeIndexed : Nat → List Order → TailCounts → Option Order
  | 0, rows, _ => if rows.all List.isEmpty then some [] else none
  | n + 1, rows, counts =>
    if rows.all List.isEmpty then some [] else do
      let p ← firstIndexed rows counts
      return p :: (← mergeIndexed n (rows.map (popHead p)) (rows.foldl (promote p) counts))

/-- Build the index once. Selection still considers heads in input order. -/
def mergeFast (fuel : Nat) (rows : List Order) : Option Order :=
  mergeIndexed fuel rows (rows.foldl addTail ∅)

private theorem countRow (xs : Order) (m : TailCounts) (x : Nat) :
    (xs.foldl addOccurrence m).getD x 0 = xs.count x + m.getD x 0 := by
  induction xs generalizing m with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons, ih, addOccurrence]
    by_cases same : y = x
    · subst y
      rw [Std.TreeMap.getD_insert_self, List.count_cons_self]
      omega
    · simp only [Std.TreeMap.getD_insert, Std.LawfulEqOrd.compare_eq_iff_eq, ite_eq_right same,
        List.count_cons_of_ne same]

private theorem countTails (rows : List Order) (m : TailCounts) (x : Nat) :
    (rows.foldl addTail m).getD x 0 = (rows.flatMap List.tail).count x + m.getD x 0 := by
  induction rows generalizing m with
  | nil => simp
  | cons row rows ih =>
    rw [List.foldl_cons, ih, addTail, countRow, List.flatMap_cons, List.count_append]
    omega

private theorem promoteRow (p : Nat) (row : Order) (m : TailCounts) (x extra : Nat)
    (h : m.getD x 0 = row.tail.count x + extra) :
    (promote p m row).getD x 0 = (popHead p row).tail.count x + extra := by
  match row with
  | [] => exact h
  | [y] => by_cases e : y = p <;> simpa [promote, popHead, e] using h
  | y :: z :: zs =>
    by_cases e : y = p
    · subst y
      by_cases same : z = x
      · subst z
        simp only [promote, popHead, beq_self_eq_true, ↓reduceIte, Std.TreeMap.getD_insert_self,
          List.tail_cons, List.count_cons_self] at h ⊢
        omega
      · simpa [promote, popHead, Std.TreeMap.getD_insert, Std.LawfulEqOrd.compare_eq_iff_eq,
          same, List.count_cons_of_ne same] using h
    · simpa [promote, popHead, e] using h

/-- The untouched portion of the index contributes `extra` occurrences.
This lets us process each row independently even when many heads agree. -/
private theorem promoteAll (p : Nat) (rows : List Order) (m : TailCounts) (x extra : Nat)
    (h : m.getD x 0 = (rows.flatMap List.tail).count x + extra) :
    (rows.foldl (promote p) m).getD x 0 =
      ((rows.map (popHead p)).flatMap List.tail).count x + extra := by
  induction rows generalizing m extra with
  | nil => exact h
  | cons row rows ih =>
    rw [List.flatMap_cons, List.count_append, Nat.add_assoc] at h
    have one := promoteRow p row m x _ h
    have rest := ih (promote p m row) ((popHead p row).tail.count x + extra) (by omega)
    rw [List.foldl_cons, rest, List.map_cons, List.flatMap_cons, List.count_append]
    omega

private theorem firstIndexed_eq (rows : List Order) (m : TailCounts)
    (h : ∀ x, m.getD x 0 = (rows.flatMap List.tail).count x) :
    firstIndexed rows m = firstEligible rows := by
  unfold firstIndexed firstEligible
  apply congrArg (fun f : Order → Option Nat => rows.findSome? f)
  funext row
  cases row with
  | nil => rfl
  | cons p ps =>
    simp only [h, List.count_pos_iff, List.mem_flatMap, List.any_eq_true, List.contains_iff_mem]

private theorem mergeIndexed_eq (fuel : Nat) (rows : List Order) (m : TailCounts)
    (h : ∀ x, m.getD x 0 = (rows.flatMap List.tail).count x) :
    mergeIndexed fuel rows m = merge fuel rows := by
  induction fuel generalizing rows m with
  | zero => rfl
  | succ n ih =>
    have step (p : Nat) :
        mergeIndexed n (rows.map (popHead p)) (rows.foldl (promote p) m) =
          merge n (rows.map (popHead p)) := by
      apply ih
      intro x
      simpa only [Nat.add_zero] using promoteAll p rows m x 0 (by rw [h, Nat.add_zero])
    simp only [mergeIndexed, merge, firstIndexed_eq rows m h, step]

@[csimp] theorem merge_csimp : merge = mergeFast := by
  funext fuel rows
  unfold mergeFast
  symm
  apply mergeIndexed_eq
  intro x
  rw [countTails, Std.TreeMap.getD_emptyc, Nat.add_zero]

/-- Both the OS validator and the telescope check complete returned rows. -/
def uniqueOrder (xs : Order) : Bool := decide xs.Nodup

def uniqueFrom (seen : Std.TreeSet Nat) : Order → Bool
  | [] => true
  | x :: xs =>
    let entry := seen.containsThenInsert x
    !entry.1 && uniqueFrom entry.2 xs

def uniqueOrderFast (xs : Order) : Bool := uniqueFrom ∅ xs

private theorem uniqueFrom_iff (seen : Std.TreeSet Nat) (xs : Order) :
    uniqueFrom seen xs = true ↔ xs.Nodup ∧ ∀ x ∈ xs, x ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [uniqueFrom]
  | cons x xs ih =>
    simp only [uniqueFrom, Std.TreeSet.containsThenInsert_fst, Std.TreeSet.containsThenInsert_snd,
      Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ih,
      List.nodup_cons, List.forall_mem_cons, Std.TreeSet.mem_insert, Std.LawfulEqOrd.compare_eq_iff_eq,
      not_or]
    constructor
    · rintro ⟨fresh, nd, rest⟩
      exact ⟨⟨fun hx => (rest x hx).1 rfl, nd⟩, fresh, fun y hy => (rest y hy).2⟩
    · rintro ⟨⟨new, nd⟩, fresh, rest⟩
      exact ⟨fresh, nd, fun y hy => ⟨fun e => new (e.symm ▸ hy), rest y hy⟩⟩

@[csimp] theorem uniqueOrder_csimp : uniqueOrder = uniqueOrderFast := by
  funext xs
  apply Bool.eq_iff_iff.mpr
  simp [uniqueOrder, uniqueOrderFast, uniqueFrom_iff]

def propose (g : C4Graph) (root : Nat) (parents : List Order) : Option Order := do
  let reserved := (parents.map (suffixPart g)).foldl
    (fun acc row => if acc.length < row.length then row else acc) []
  let rows := (parents ++ [g.parents root]).map fun row =>
    row.takeWhile (fun p => !reserved.contains p)
  let front ← merge (rows.map List.length).sum rows
  return front ++ reserved

/-- Check orders *before* trimming. A suffix conflict, a repeated name,
or an edge back to the subclass invalidates the entire result. -/
def valid (g : C4Graph) (root : Nat) (inputs : List (Option Order)) (rest : Order) : Bool :=
  uniqueOrder (root :: rest) &&
  (g.parents root).isSublist rest &&
  inputs.all fun input =>
    match input with
    | none => false
    | some row => row.isSublist rest && (suffixPart g row).isSuffixOf rest

def assemble (g : C4Graph) (root : Nat) (inputs : List (Option Order)) : Option Order :=
  if inputs.any Option.isNone then none
  else match propose g root (inputs.filterMap id) with
    | none => none
    | some rest => if valid g root inputs rest then some (root :: rest) else none

abbrev Table := Nat → Option Order

def tabulate (xs : List Nat) (f : Table) : Table :=
  let rows := xs.map (fun x => (x, f x))
  fun x => (rows.lookup x).join

def layer (g : C4Graph) : Nat → List Nat → Table
  | 0, _ => fun _ => none
  | n + 1, keys =>
    if keys.isEmpty then fun _ => none else
    let prev := layer g n (keys.flatMap g.parents).eraseDups
    tabulate keys (fun x => assemble g x ((g.parents x).map prev))

theorem tabulate_at {xs : List Nat} {x : Nat} (hx : x ∈ xs) (f : Table) :
    tabulate xs f x = f x := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    by_cases h : x = y
    · subst y
      simp only [tabulate, List.map_cons, List.lookup_cons_self, Option.join_some]
    · have hne : (x == y) = false := by simp [h]
      simp only [tabulate, List.map_cons, List.lookup_cons, hne]
      exact ih ((List.mem_cons.mp hx).resolve_left h)

theorem layer_at {g : C4Graph} {n x : Nat} {keys : List Nat} (hx : x ∈ keys) :
    layer g (n + 1) keys x =
      assemble g x ((g.parents x).map (layer g n (keys.flatMap g.parents).eraseDups)) := by
  have hne : keys.isEmpty = false := by cases keys <;> first | rfl | cases hx
  rw [layer, hne, ite_eq_right (by decide)]
  exact tabulate_at hx _

/-- Unrelated requests in a batch cannot alter the answer for a node. -/
theorem layer_agree (g : C4Graph) (n : Nat) {x : Nat} {xs ys : List Nat}
    (hx : x ∈ xs) (hy : x ∈ ys) : layer g n xs x = layer g n ys x := by
  induction n generalizing x xs ys with
  | zero => rfl
  | succ n ih =>
    rw [layer_at hx, layer_at hy]
    apply congrArg (assemble g x)
    apply List.map_congr_left
    intro p hp
    exact ih (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨x, hx, hp⟩))
      (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨x, hy, hp⟩))

end C4

open C4

def c4Linearize (g : C4Graph) (fuel root : Nat) : Option (List Nat) :=
  layer g fuel [root] root

theorem c4_step (g : C4Graph) (fuel root : Nat) :
    c4Linearize g (fuel + 1) root =
      assemble g root ((g.parents root).map (c4Linearize g fuel)) := by
  unfold c4Linearize
  rw [layer_at (List.mem_singleton_self root)]
  apply congrArg (assemble g root)
  apply List.map_congr_left
  intro p hp
  exact layer_agree g fuel
    (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨root, .head _, hp⟩)) (.head _)

variable {g : C4Graph} {fuel root p : Nat} {mro : List Nat}

/-- Parent rows are subsequences of the strict ancestors. A marked suffix
remains a contiguous suffix, even when other parents add more ancestors. -/
theorem c4_decompose (h : c4Linearize g (fuel + 1) root = some mro) :
    ∃ rest, mro = root :: rest ∧ mro.Nodup ∧ (g.parents root).Sublist rest ∧
      ∀ p ∈ g.parents root, ∃ row, c4Linearize g fuel p = some row ∧
        row.Sublist rest ∧ (suffixPart g row).IsSuffix rest := by
  rw [c4_step] at h
  unfold assemble at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i rest _
  split at h
  · rename_i ok
    cases h
    simp only [valid, uniqueOrder, Bool.and_eq_true, decide_eq_true_eq,
      List.isSublist_iff_sublist, List.all_eq_true] at ok
    refine ⟨rest, rfl, ok.1.1, ok.1.2, ?_⟩
    intro x hx
    have hv := ok.2 _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
    cases he : c4Linearize g fuel x with
    | none => rw [he] at hv; cases hv
    | some row =>
      rw [he] at hv
      simp only [Bool.and_eq_true, List.isSublist_iff_sublist, List.isSuffixOf_iff_suffix] at hv
      exact ⟨row, rfl, hv⟩
  · cases h

theorem c4_local_precedence (h : c4Linearize g fuel root = some mro) :
    (g.parents root).Sublist mro := by
  cases fuel with
  | zero => cases h
  | succ n =>
    obtain ⟨rest, rfl, _, localOrder, _⟩ := c4_decompose h
    exact localOrder.cons root

theorem c4_monotone (h : c4Linearize g (fuel + 1) root = some mro) (hp : p ∈ g.parents root) :
    ∃ parent, c4Linearize g fuel p = some parent ∧ parent.Sublist mro := by
  obtain ⟨rest, rfl, _, _, rows⟩ := c4_decompose h
  obtain ⟨row, hr, hs, _⟩ := rows p hp
  exact ⟨row, hr, hs.cons root⟩

theorem c4_nodup (h : c4Linearize g fuel root = some mro) : mro.Nodup := by
  cases fuel with
  | zero => cases h
  | succ n =>
    obtain ⟨_, _, nd, _⟩ := c4_decompose h
    exact nd

/-- Nonempty paths also describe cycles without assuming an external rank. -/
inductive Ancestor (g : C4Graph) : Nat → Nat → Prop where
  | direct {x y} (edge : y ∈ g.parents x) : Ancestor g x y
  | step {x y z} (edge : y ∈ g.parents x) (path : Ancestor g y z) : Ancestor g x z

theorem c4_subclass_first (h : c4Linearize g fuel root = some mro) (path : Ancestor g root p) :
    [root, p].Sublist mro := by
  induction path generalizing fuel mro with
  | direct edge =>
    cases fuel with
    | zero => cases h
    | succ n =>
      obtain ⟨_, rfl, _, localOrder, _⟩ := c4_decompose h
      exact (List.singleton_sublist.mpr (localOrder.subset edge)).cons_cons _
  | step edge _ ih =>
    cases fuel with
    | zero => cases h
    | succ n =>
      obtain ⟨_, rfl, _, _, rows⟩ := c4_decompose h
      obtain ⟨_, hrow, sub, _⟩ := rows _ edge
      exact ((List.sublist_of_cons_sublist (ih hrow)).trans sub).cons_cons _

theorem c4_rejects_cycle (cycle : Ancestor g root root) (n : Nat) :
    c4Linearize g n root = none := by
  cases h : c4Linearize g n root with
  | none => rfl
  | some order =>
    have bad := (c4_subclass_first h cycle).nodup (c4_nodup h)
    simp only [List.nodup_cons, List.mem_singleton, not_true_eq_false, false_and] at bad

private theorem opposite_orders {a b : Nat} {xs : Order} (nd : xs.Nodup)
    (ab : [a, b].Sublist xs) (ba : [b, a].Sublist xs) : False := by
  induction xs with
  | nil => cases ab
  | cons c cs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    rcases List.sublist_cons_iff.mp ab with abTail | ⟨r, eq, _⟩
    · rcases List.sublist_cons_iff.mp ba with baTail | ⟨r, eq, _⟩
      · exact ih tail abTail baTail
      · cases eq
        exact fresh (abTail.subset (.tail _ (.head _)))
    · cases eq
      rcases List.sublist_cons_iff.mp ba with baTail | ⟨r, eq, sub⟩
      · exact fresh (baTail.subset (.tail _ (.head _)))
      · cases eq
        exact fresh (List.mem_of_cons_sublist sub)

/-- Extra traversal budget can never change an accepted order. -/
theorem c4_more_fuel (h : c4Linearize g fuel root = some mro) {n : Nat} (le : fuel ≤ n) :
    c4Linearize g n root = some mro := by
  induction fuel generalizing root n mro with
  | zero => cases h
  | succ fuel ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ le)
    | succ n =>
      rw [← h, c4_step, c4_step g fuel]
      apply congrArg (assemble g root)
      apply List.map_congr_left
      intro x hx
      obtain ⟨_, row, _⟩ := c4_monotone h hx
      exact (ih row (Nat.le_of_succ_le_succ le)).trans row.symm

theorem c4_unique {n : Nat} {other : Order}
    (h : c4Linearize g fuel root = some mro) (h' : c4Linearize g n root = some other) :
    mro = other := by
  rcases Nat.le_total fuel n with le | le
  · exact Option.some.inj ((c4_more_fuel h le).symm.trans h')
  · exact Option.some.inj (h.symm.trans (c4_more_fuel h' le))

/-- Opposite constraints inherited through two branches make the subclass
impossible at every budget, even when the parent orders were cached at
different depths. -/
theorem c4_rejects_inconsistent_precedence {a b q extra : Nat} {left right : Order}
    (hp : p ∈ g.parents root) (hq : q ∈ g.parents root)
    (hl : c4Linearize g fuel p = some left) (hr : c4Linearize g extra q = some right)
    (ab : [a, b].Sublist left) (ba : [b, a].Sublist right) (n : Nat) :
    c4Linearize g n root = none := by
  cases n with
  | zero => rfl
  | succ n =>
    cases h : c4Linearize g (n + 1) root with
    | none => rfl
    | some order =>
      obtain ⟨_, h₁, sub₁⟩ := c4_monotone h hp
      obtain ⟨_, h₂, sub₂⟩ := c4_monotone h hq
      rw [c4_unique h₁ hl] at sub₁
      rw [c4_unique h₂ hr] at sub₂
      exact False.elim (opposite_orders (c4_nodup h) (ab.trans sub₁) (ba.trans sub₂))

def diamond : C4Graph where
  parents
    | 0 => [1, 2]
    | 1 | 2 => [3]
    | _ => []

theorem c4_diamond : c4Linearize diamond 3 0 = some [0, 1, 2, 3] := by decide

theorem c4_suffix_conflict :
    c4Linearize { diamond with isSuffix := fun n => n == 1 || n == 2 } 3 0 = none := by decide

theorem c4_cross_order :
    c4Linearize { parents := fun
      | 0 => [1, 2]
      | 1 => [3, 4]
      | 2 => [4, 3]
      | _ => [] } 4 0 = none := by decide

def twoCycle : C4Graph where
  parents n := if n == 0 then [1] else [0]

theorem c4_cycle_path : Ancestor twoCycle 0 0 :=
  .step (y := 1) (.head _) (.direct (.head _))

theorem c4_two_cycle (fuel : Nat) : c4Linearize twoCycle fuel 0 = none :=
  c4_rejects_cycle c4_cycle_path fuel

end Aurora.OS.Evolution
