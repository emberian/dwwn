module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Std.Data.HashSet.Lemmas
public import Std.Data.HashMap.Lemmas
public import Aurora.Prelude.Basic
public import Aurora.Core.ModesAndGrades
public import Aurora.Core.ABTAndCAM
import all Aurora.Core.ABTAndCAM
import all Aurora.Core.ABTAndCAM.Kernel
public import Aurora.Core.Syntax
public import Aurora.Core.JudgeSpec
public import Aurora.Rewrite.Cert

/-!
# `Aurora.Rewrite.SlottedEGraph`: slotted hash-consing and a named-binder proof replay

Two separate developments, both over `Aurora.Core.ABT.ABT` (`KernelOp`, `ConvRel`):

* the class table, slot maps, shape canonicalization modulo symmetry orbits and
  redundant-slot shrinking of slotted e-graphs (Schneider, Koehler, Steuwer). It is a
  hash-cons: `unionApplied` records a symmetry without evidence and no semantic
  invariant is stated over sequences of operations. There is no rebuild, matching,
  rule application or extraction here.
* `SlottedTerm`, its lowering to `ABT`, and `checkSlottedEq`, a replay checker for
  nine proof-step forms that is sound into `ConvRel`.

Equality saturation with evidence-carrying merges, congruence closure, e-matching,
extraction and kernel certificates lives in `Aurora.Rewrite.EqSat`, on de Bruijn
terms. Nothing there depends on this file.

1. **Finite Slot Sets & `SlotMap` Partial Injections / Bijections (`renameSlots`)**:
   - Canonical sorted duplicate-free slot sets (`slotInsert`, `slotErase`, `slotUnion`, `slotInter`);
   - `SlotMap.applyD_comp` proves total composition with identity fallback. Restrict the
     result to a class interface before testing partial injectivity or taking an inverse.
     `lookup?_inv_of_partialInj` and `swap_applyD_self_inv` justify these inverse actions.

2. **Slotted E-Graph Data Structure (`AppliedId`, `ENodeChild.bind`, `SlottedENode`, `SlottedEGraph`)**:
   - E-classes parameterized by finite slot lists `slots : List SlotId` and symmetry generators;
   - E-node children supporting `appId (m * a)`, `slot s`, and **`bind s child`** (`Bind slot eclass`);
   - Whole-node orbit minimization in `computeShape` after numbering free and bound names by
     encounter order, identifying terms up to
     $\alpha$-equivalence **inside the e-class hashcons lookup itself**
     (`bind_alpha_rename_lookup_eq` proves `bind s₁ (swap s₁ s₂ · c) ≡ bind s₂ c` when
     `s₁` is fresh for the remaining caller slots, including after leaderization).
   - Redundant unused slot shrinking (`shrinkClassSlots`, `shrinkRedundantSlot`, `unionApplied`
     intersecting active slot supports `slots(c) \ {s}`, proving `shrunk_slot_find_invariant`).

3. **Verified `ABT` & `Syntax.Term` Extraction, Slotted Rewrite Soundness (`checkSlottedEq_sound`),
   & Capturing-Substitution Sharpness (`capturing_subst_rejected_by_slot_apartness`)**:
   - Valence-faithful `SlottedTerm` over `Aurora.Core.ABT.KernelOp` with round-trip lowering
     `slottedToAbt` / `abtToSlotted` (`slottedToAbt_abtToSlotted`, `slottedToAbt_alpha_invariant`);
   - `checkSlottedEq` certifying slotted congruence under binders, $\alpha$-renaming, redundant-slot
     elimination (`letUnusedDrop`), capture-avoiding $\beta$-reduction (`betaCut`), let-floating
     (`letFloatAddRight`), and loop-factor hoisting (`loopFactorHoist`), proving
     **`checkSlottedEq_sound`** directly into `Aurora.Core.Judge.ConvRel E U` over `ABT`;
   - **`capturing_subst_rejected_by_slot_apartness`**: proves that a variable-capturing $\beta$-step
     (`let $x = $y in (let $y = 10 in $x + $y)`) is rejected by `checkSlotApartForSubst` and
     `checkSlottedEq`, evaluates to the wrong value (`20 ≠ 13`) under naive substitution, and
     succeeds (`= 13`) after slotted $\alpha$-renaming `bind $y ↦ bind $z`;
   - **`slotted_thetaLoop_hoist_coreTerm_sound`** & **`slotted_thetaLoop_hoist_rewriteCert`**: proves
     exact `evalSem` (`StepOutcome × StepObs`) preservation and `CostVector3` reduction when hoisting
     a slot-apart loop-invariant expression out of `Aurora.Core.Syntax.Term.thetaLoop`!
-/

public section

namespace Aurora.Rewrite.Presheaf

/-- Flexible-arity container kind licensed by algebraic laws `LawΣ ⊆ {A, C, I, U}` (Wu & Sullivan Def. 3):
- `seq`: ordered, multiplicity-preserving (`Law = ∅`);
- `bag`: unordered, multiplicity-preserving (`Law = {C}`);
- `set`: unordered, idempotent deduplication (`Law = {C, I}`). -/
inductive PortKind where
  | seq
  | bag
  | set
  deriving DecidableEq, Repr, Inhabited

/-- Algebraic law license required by each `PortKind`. -/
@[expose] def PortKind.requiresComm : PortKind → Bool
  | .seq => false
  | .bag => true
  | .set => true

@[expose] def PortKind.requiresIdem : PortKind → Bool
  | .seq => false
  | .bag => false
  | .set => true

end Aurora.Rewrite.Presheaf

namespace Aurora.Rewrite.Slotted

open Aurora.Prelude
open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Syntax
open Aurora.Core.Judge
open Aurora.Rewrite

/-! ## 1. Finite Canonical Slot Sets & `SlotMap` Partial Injections / Bijections -/

/-- Named slot identifier (`$0, $1, $2, ...`) ordered naturally for shape canonicalization. -/
abbrev SlotId := Nat

/-- Decidable membership in a slot list (`0 Classical.choice`). -/
@[expose] def slotMem (s : SlotId) : List SlotId → Bool
  | []      => false
  | x :: xs => if s == x then true else slotMem s xs

theorem slotMem_iff (s : SlotId) : (xs : List SlotId) → (slotMem s xs = true ↔ s ∈ xs)
  | [] => by simp [slotMem]
  | x :: xs => by
    dsimp only [slotMem]
    by_cases hEq : s = x
    · subst hEq
      simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons, true_or]
    · have hBeq : (s == x) = false := beq_eq_false_iff_ne.mpr hEq
      rw [hBeq]
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, hEq, false_or]
      exact slotMem_iff s xs

/-- Insert a slot into a sorted duplicate-free slot set. -/
@[expose] def slotInsert (s : SlotId) : List SlotId → List SlotId
  | [] => [s]
  | x :: xs =>
    if s == x then x :: xs
    else if s < x then s :: x :: xs
    else x :: slotInsert s xs

/-- Remove a slot (`S \ {s}`) from a slot set (used by binder scoping and redundant-slot shrinking). -/
@[expose] def slotErase (s : SlotId) : List SlotId → List SlotId
  | [] => []
  | x :: xs => if x == s then slotErase s xs else x :: slotErase s xs

theorem slotMem_slotErase (s q : SlotId) :
    (xs : List SlotId) → slotMem q (slotErase s xs) = (decide (q ≠ s) && slotMem q xs)
  | [] => by simp [slotErase, slotMem]
  | x :: xs => by
    dsimp only [slotErase]
    by_cases hxs : x = s
    · subst hxs
      simp only [beq_self_eq_true, ↓reduceIte, slotMem_slotErase x q xs]
      by_cases hqx : q = x
      · subst hqx; simp [slotMem]
      · have hBeq : (q == x) = false := beq_eq_false_iff_ne.mpr hqx
        simp [slotMem, hqx, hBeq]
    · have hBeqXS : (x == s) = false := beq_eq_false_iff_ne.mpr hxs
      rw [hBeqXS]
      simp only [Bool.false_eq_true, ↓reduceIte, slotMem]
      by_cases hqx : q = x
      · subst hqx
        simp [hxs]
      · have hBeqQX : (q == x) = false := beq_eq_false_iff_ne.mpr hqx
        rw [hBeqQX]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact slotMem_slotErase s q xs

/-- Canonical union of two slot sets. -/
@[expose] def slotUnion (a b : List SlotId) : List SlotId :=
  a.foldl (fun acc s => slotInsert s acc) b

/-- Canonical intersection of two slot sets (`S₁ ∩ S₂`, used when merging e-classes). -/
@[expose] def slotInter (a b : List SlotId) : List SlotId :=
  a.filter (fun s => slotMem s b)

/-- Subset test `a ⊆ b` on slot lists. -/
@[expose] def slotSubset (a b : List SlotId) : Bool :=
  a.all (fun s => slotMem s b)

/-- Check that a `List SlotId` has no duplicates. -/
@[expose] def slotNodup : List SlotId → Bool
  | []      => true
  | x :: xs => !(slotMem x xs) && slotNodup xs

/-- Index a finite support once, retaining the reference membership test on arbitrary lists. -/
@[macro_inline, expose] def slotTest (S : List SlotId) : SlotId → Bool :=
  let seen := Std.HashSet.ofList S
  fun s => seen.contains s

theorem slotTest_eq (S : List SlotId) : slotTest S = fun s => slotMem s S := by
  funext s
  rw [Bool.eq_iff_iff]
  simp [slotTest, slotMem_iff]

@[expose] def slotInterFast (a b : List SlotId) : List SlotId :=
  a.filter (slotTest b)

@[csimp] theorem slotInter_csimp : slotInter = slotInterFast := by
  funext a b
  rw [slotInterFast, slotTest_eq]
  rfl

@[expose] def slotSubsetFast (a b : List SlotId) : Bool :=
  a.all (slotTest b)

@[csimp] theorem slotSubset_csimp : slotSubset = slotSubsetFast := by
  funext a b
  rw [slotSubsetFast, slotTest_eq]
  rfl

@[expose] def slotNodupFast (xs : List SlotId) : Bool :=
  go ∅ xs
where
  go (seen : Std.HashSet SlotId) : List SlotId → Bool
    | [] => true
    | s :: ss => !seen.contains s && go (seen.insert s) ss

private theorem nodup_go_eq (xs : List SlotId) (seen : Std.HashSet SlotId) :
    slotNodupFast.go seen xs = true ↔
    slotNodup xs = true ∧ ∀ s ∈ xs, s ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [slotNodupFast.go, slotNodup]
  | cons x xs ih =>
    simp only [slotNodupFast.go, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, ih, slotNodup,
      slotMem_iff, Std.HashSet.contains_iff_mem, Std.HashSet.mem_insert, List.forall_mem_cons]
    grind

@[csimp] theorem slotNodup_csimp : slotNodup = slotNodupFast := by
  funext xs
  rw [Bool.eq_iff_iff, slotNodupFast, nodup_go_eq]
  simp

/-- Explicit finite partial slot mapping `[$x₁ ↦ $y₁, ..., $xₙ ↦ $yₙ]`
(Schneider–Koehler–Steuwer PLDI '25 Definition 2). -/
structure SlotMap where
  entries : List (SlotId × SlotId)
  deriving DecidableEq, Inhabited, Hashable

namespace SlotMap

@[expose] def empty : SlotMap := ⟨[]⟩

/-- Look up a slot in `m : SlotMap`. -/
@[expose] def lookup? (m : SlotMap) (s : SlotId) : Option SlotId :=
  let rec go : List (SlotId × SlotId) → Option SlotId
    | []           => none
    | (k, v) :: tl => if k == s then some v else go tl
  go m.entries

/-- Total slot action `m(s)` defaulting to identity outside `dom(m)`. -/
@[expose] def applyD (m : SlotMap) (s : SlotId) : SlotId :=
  (m.lookup? s).getD s

/-- Domain `dom(m)`. -/
@[expose] def dom (m : SlotMap) : List SlotId :=
  m.entries.map Prod.fst

/-- Image `im(m)`. -/
@[expose] def im (m : SlotMap) : List SlotId :=
  m.entries.map Prod.snd

/-- Partial injection check: duplicate-free domain AND duplicate-free image
(so `m` is a bijection from `dom(m)` onto `im(m)`!). -/
@[expose] def isPartialInjection (m : SlotMap) : Bool :=
  slotNodup m.dom && slotNodup m.im

/-- Bijection check between explicit finite slot sets `domSet` and `imSet`. -/
@[expose] def isBijectionBetween (m : SlotMap) (domSet imSet : List SlotId) : Bool :=
  m.isPartialInjection &&
  slotSubset m.dom domSet && slotSubset domSet m.dom &&
  slotSubset m.im imSet && slotSubset imSet m.im

/-- Identity `SlotMap` on a finite slot set `S`. -/
@[expose] def idOn (S : List SlotId) : SlotMap :=
  ⟨S.map (fun s => (s, s))⟩

/-- Inverse partial map `m⁻¹` swapping `(k, v) ↦ (v, k)`. -/
@[expose] def inv (m : SlotMap) : SlotMap :=
  ⟨m.entries.map (fun p => (p.2, p.1))⟩

/-- Compose the total actions. Outside the inner domain the outer map still
acts, even when the inner map is empty. The tail never shadows an inner key. -/
@[expose] def comp (m₂ m₁ : SlotMap) : SlotMap :=
  ⟨m₁.entries.map (fun p => (p.1, m₂.applyD p.2)) ++
    m₂.entries.filter (fun p => !(slotMem p.1 m₁.dom))⟩

private theorem lookup_filter_keys (s : SlotId) (keep : SlotId → Bool)
    (hs : keep s = true) (es : List (SlotId × SlotId)) :
    lookup?.go s (es.filter (fun p => keep p.1)) = lookup?.go s es := by
  induction es with
  | nil => rfl
  | cons p es ih =>
    rcases p with ⟨k, v⟩
    by_cases hk : k = s
    · subst k
      simp [hs, lookup?.go]
    · cases h : keep k <;> simp [h, lookup?.go, hk, ih]

private theorem lookup_comp_entries (m₂ : SlotMap) (s : SlotId)
    (es tail : List (SlotId × SlotId)) :
    lookup?.go s (es.map (fun p => (p.1, m₂.applyD p.2)) ++ tail) =
      match lookup?.go s es with
      | some t => some (m₂.applyD t)
      | none => lookup?.go s tail := by
  induction es with
  | nil => rfl
  | cons p es ih =>
    rcases p with ⟨k, v⟩
    by_cases hk : k = s <;> simp [lookup?.go, hk, ih]

private theorem lookup_none_dom (s : SlotId) (es : List (SlotId × SlotId))
    (h : lookup?.go s es = none) : slotMem s (es.map Prod.fst) = false := by
  induction es with
  | nil => rfl
  | cons p es ih =>
    rcases p with ⟨k, v⟩
    by_cases hk : k = s
    · simp [hk, lookup?.go] at h
    · simp [hk, lookup?.go] at h
      simp [slotMem, Ne.symm hk, ih h]

/-- Pointwise composition needs no domain, injectivity or ordering premise. -/
theorem applyD_comp (m₂ m₁ : SlotMap) (s : SlotId) :
    (m₂.comp m₁).applyD s = m₂.applyD (m₁.applyD s) := by
  change (lookup?.go s (m₂.comp m₁).entries).getD s =
    m₂.applyD ((lookup?.go s m₁.entries).getD s)
  unfold comp
  rw [lookup_comp_entries]
  cases h : lookup?.go s m₁.entries with
  | some t => rfl
  | none =>
    have hk : (!(slotMem s m₁.dom)) = true := by
      simp only [dom, lookup_none_dom s m₁.entries h, Bool.not_false]
    rw [lookup_filter_keys s (fun k => !slotMem k m₁.dom) hk]
    rfl

/-- Restrict `m` to keys in `S` (used when shrinking redundant unused slots from an e-class). -/
@[expose] def restrict (S : List SlotId) (m : SlotMap) : SlotMap :=
  ⟨m.entries.filter (fun p => slotMem p.1 S)⟩

theorem applyD_restrict (m : SlotMap) (S : List SlotId) {s : SlotId} (hs : s ∈ S) :
    (m.restrict S).applyD s = m.applyD s := by
  exact congrArg (fun r : Option SlotId => r.getD s)
    (lookup_filter_keys s (fun k => slotMem k S) ((slotMem_iff s S).mpr hs) m.entries)

/-- Cycle transposition `(s₁ s₂)` swapping `s₁ ↔ s₂` and fixing all other slots
(Schneider et al. Definition 2 & Figure 6b $\alpha$-conversion). -/
@[expose] def swap (s₁ s₂ : SlotId) : SlotMap :=
  if s₁ == s₂ then ⟨[]⟩ else ⟨[(s₁, s₂), (s₂, s₁)]⟩

theorem swap_isPartialInjection (s₁ s₂ : SlotId) :
    (swap s₁ s₂).isPartialInjection = true := by
  by_cases h : s₁ = s₂
  · subst s₂; simp [swap, isPartialInjection, dom, im, slotNodup]
  · simp [swap, h, Ne.symm h, isPartialInjection, dom, im, slotNodup, slotMem]

theorem swap_applyD_left (s₁ s₂ : SlotId) : (swap s₁ s₂).applyD s₁ = s₂ := by
  unfold swap applyD lookup?
  by_cases h : s₁ = s₂
  · subst h; simp [lookup?.go]
  · have h12 : (s₁ == s₂) = false := beq_eq_false_iff_ne.mpr h
    simp [h12, lookup?.go]

theorem swap_applyD_right (s₁ s₂ : SlotId) : (swap s₁ s₂).applyD s₂ = s₁ := by
  unfold swap applyD lookup?
  by_cases h : s₁ = s₂
  · subst h; simp [lookup?.go]
  · have h12 : (s₁ == s₂) = false := beq_eq_false_iff_ne.mpr h
    simp [h12, lookup?.go]

theorem swap_applyD_other (s₁ s₂ u : SlotId) (h₁ : u ≠ s₁) (h₂ : u ≠ s₂) :
    (swap s₁ s₂).applyD u = u := by
  unfold swap applyD lookup?
  by_cases h : s₁ = s₂
  · subst h; simp [lookup?.go]
  · have h12 : (s₁ == s₂) = false := beq_eq_false_iff_ne.mpr h
    have hu1 : (s₁ == u) = false := beq_eq_false_iff_ne.mpr (Ne.symm h₁)
    have hu2 : (s₂ == u) = false := beq_eq_false_iff_ne.mpr (Ne.symm h₂)
    simp [h12, lookup?.go, hu1, hu2]

theorem swap_applyD_self_inv (s₁ s₂ u : SlotId) :
    (swap s₁ s₂).applyD ((swap s₁ s₂).applyD u) = u := by
  by_cases h1 : u = s₁
  · subst h1; rw [swap_applyD_left, swap_applyD_right]
  · by_cases h2 : u = s₂
    · subst h2; rw [swap_applyD_right, swap_applyD_left]
    · rw [swap_applyD_other s₁ s₂ u h1 h2, swap_applyD_other s₁ s₂ u h1 h2]

private theorem lookup_go_not_in_im {v : SlotId} :
    (es : List (SlotId × SlotId)) →
    slotMem v (es.map Prod.snd) = false →
    lookup?.go v (es.map (fun p => (p.2, p.1))) = none
  | [], _ => rfl
  | (k', v') :: tl, hNotMem => by
    dsimp only [List.map, slotMem] at hNotMem
    have hEqF : (v == v') = false := by
      cases hB : (v == v') with
      | false => rfl
      | true => rw [hB] at hNotMem; cases hNotMem
    have hNe : (v' == v) = false := by
      cases hB2 : (v' == v) with
      | false => rfl
      | true =>
        have hv := beq_iff_eq.mp hB2
        subst hv
        simp at hEqF
    rw [hEqF] at hNotMem
    simp only [Bool.false_eq_true, ↓reduceIte] at hNotMem
    dsimp only [List.map, lookup?.go]
    rw [hNe]
    exact lookup_go_not_in_im tl hNotMem

/-- **Partial Injection Inversion Law (`lookup?_inv_of_partialInj`):**
For any partial injection `m`, `m.lookup? x = some y` implies `m.inv.lookup? y = some x`. -/
theorem lookup?_inv_of_partialInj (m : SlotMap) (x y : SlotId)
    (hInj : m.isPartialInjection = true)
    (hLk : m.lookup? x = some y) :
    m.inv.lookup? y = some x := by
  rcases m with ⟨es⟩
  unfold isPartialInjection dom im at hInj
  simp only [Bool.and_eq_true] at hInj
  rcases hInj with ⟨hNodupDom, hNodupIm⟩
  dsimp only [lookup?, inv] at hLk ⊢
  induction es with
  | nil => cases hLk
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    dsimp only [List.map, slotNodup] at hNodupDom hNodupIm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hNodupDom hNodupIm
    dsimp only [lookup?.go, List.map] at hLk ⊢
    by_cases hkx : k = x
    · subst hkx
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hLk
      subst hLk
      simp only [beq_self_eq_true, ↓reduceIte]
    · have hBeqKX : (k == x) = false := beq_eq_false_iff_ne.mpr hkx
      rw [hBeqKX] at hLk
      simp only [Bool.false_eq_true, ↓reduceIte] at hLk
      have hSub := ih hLk hNodupDom.2 hNodupIm.2
      by_cases hvy : v = y
      · subst hvy
        have hNone := lookup_go_not_in_im tl hNodupIm.1
        rw [hNone] at hSub
        cases hSub
      · have hBeqVY : (v == y) = false := beq_eq_false_iff_ne.mpr hvy
        rw [hBeqVY]
        exact hSub

/-- Reverse insertion keeps *the first* association, including for malformed maps. -/
@[expose] def index (m : SlotMap) : Std.HashMap SlotId SlotId :=
  m.entries.foldr (fun p t => t.insert p.1 p.2) ∅

theorem index_lookup (m : SlotMap) (s : SlotId) : m.index[s]? = m.lookup? s := by
  unfold index lookup?
  induction m.entries with
  | nil => simp [lookup?.go]
  | cons p es ih =>
    rcases p with ⟨k,v⟩
    rw [List.foldr_cons, Std.HashMap.getElem?_insert, lookup?.go, ih]

@[macro_inline, expose] def action (m : SlotMap) : SlotId → SlotId :=
  let table := m.index
  fun s => table[s]?.getD s

theorem action_eq (m : SlotMap) : m.action = m.applyD := by
  funext s
  simp only [action, index_lookup, applyD]

@[expose] def compFast (m₂ m₁ : SlotMap) : SlotMap :=
  let act := m₂.action
  let inner := slotTest m₁.dom
  ⟨m₁.entries.map (fun p => (p.1, act p.2)) ++
    m₂.entries.filter (fun p => !inner p.1)⟩

@[csimp] theorem comp_csimp : comp = compFast := by
  funext m₂ m₁
  simp only [comp, compFast, action_eq, slotTest_eq]

@[expose] def restrictFast (S : List SlotId) (m : SlotMap) : SlotMap :=
  let keep := slotTest S
  ⟨m.entries.filter (fun p => keep p.1)⟩

@[csimp] theorem restrict_csimp : restrict = restrictFast := by
  funext S m
  simp only [restrict, restrictFast, slotTest_eq]

/-- Batch a finite action while keeping the kernel's list lookup transparent. -/
@[expose] def withAction {α : Type} (m : SlotMap) (k : (SlotId → SlotId) → α) : α :=
  k m.applyD

@[expose] def withActionFast {α : Type} (m : SlotMap) (k : (SlotId → SlotId) → α) : α :=
  k m.action

@[csimp] theorem withAction_csimp : @withAction = @withActionFast := by
  funext α m k
  simp only [withAction, withActionFast, action_eq]

end SlotMap

/-! ## 2. Slotted E-Nodes (`Bind slot eclass`), Canonical Shape Lookup, & Redundant-Slot Shrinking -/

/-- Applied e-class invocation `m * a` mapping `slots(a)` into the caller's slot context
(Schneider et al. §3.2). -/
structure AppliedId where
  id  : Nat
  map : SlotMap
  deriving DecidableEq, Inhabited

/-- Slotted e-node child `nc ::= m * a | $s | bind $s nc` (Schneider et al. Figure 7).
Note: `.bind s (.appId inv)` directly represents **`Bind slot eclass`**! -/
inductive ENodeChild where
  | appId (inv : AppliedId)
  | slot  (s : SlotId)
  | bind  (s : SlotId) (body : ENodeChild)
  deriving DecidableEq

/-- Slotted e-node over `Aurora.Core.ABT.KernelOp` (`0` toy side-ASTs!). -/
structure SlottedENode where
  op   : KernelOp
  kids : List ENodeChild
  deriving DecidableEq

/-- Raw total action on an `AppliedId` by `m : SlotMap` (`m * (m' * a) = (m ∘ m') * a`). -/
@[expose] def renameApplied (m : SlotMap) (inv : AppliedId) : AppliedId :=
  { id := inv.id, map := m.comp inv.map }

/-- Compute a fresh slot strictly greater than all slots in `xs`. -/
@[expose] def freshSlotAbove (xs : List SlotId) : SlotId :=
  xs.foldl Nat.max 0 + 1

/-- Collect all raw slot identifiers mentioned anywhere in an `ENodeChild`. -/
@[expose] def rawSlotsChild : ENodeChild → List SlotId
  | .appId inv   => inv.map.dom ++ inv.map.im
  | .slot s      => [s]
  | .bind s body => s :: rawSlotsChild body

/-- Capture-avoiding `renameSlots` on `ENodeChild` (Schneider et al. Definition 2):
renames free occurrences via `m` while keeping bound slots internal/fresh. -/
@[expose] def renameENodeChild (m : SlotMap) : ENodeChild → ENodeChild
  | .appId inv =>
    -- The outer action can mention arbitrary caller names. They are not
    -- additional formal parameters of the invoked class.
    .appId ⟨inv.id, (m.comp inv.map).restrict inv.map.dom⟩
  | .slot s    => .slot (m.applyD s)
  | .bind s body =>
    if slotMem s m.dom || slotMem s m.im then
      let f := freshSlotAbove (m.dom ++ m.im ++ rawSlotsChild body)
      let mInner : SlotMap := ⟨(s, f) :: (m.restrict (slotErase s m.dom)).entries⟩
      .bind f (renameENodeChild mInner body)
    else
      .bind s (renameENodeChild m body)

/-- Capture-avoiding `renameSlots` on `SlottedENode`. -/
@[expose] def renameSlots (m : SlotMap) (n : SlottedENode) : SlottedENode :=
  { op := n.op, kids := n.kids.map (renameENodeChild m) }

/-- Direct binder-body slot renaming `applyRawMapChild` (applying a transposition `(s₁ s₂)` or
bijection directly across a child body, used inside `bind s₁ ((s₁ s₂) * body)`). -/
@[expose] def applyRawMapChild (m : SlotMap) : ENodeChild → ENodeChild
  | .appId inv   => .appId (renameApplied m inv)
  | .slot s      => .slot (m.applyD s)
  | .bind s body => .bind (m.applyD s) (applyRawMapChild m body)

/-- Slotted e-class `(S, B, G)` (Schneider et al. Definition 4):
- `slots` (`S`): sorted active non-redundant free slots of the e-class;
- `nodes` (`B`): `(shape, slotMap)` pairs contained in this e-class;
- `symmetries` (`G`): recorded slot permutation generators on `slots`. -/
structure SlottedEClass where
  slots      : List SlotId
  nodes      : List (SlottedENode × SlotMap)
  symmetries : List SlotMap
  deriving DecidableEq, Inhabited

/-- A table records insertion order and indexes two projections. Both projections
are hints. The structural and support checks below still decide every match.
The first key survives *all* changes of leaders and slot coordinates. -/
@[expose] def SlottedENode.opKey (n : SlottedENode) : UInt64 :=
  mixHash n.op.tag6.toUInt64 n.op.payloadMix

@[expose] def ENodeChild.class? : ENodeChild → Option Nat
  | .appId a => some a.id
  | .slot _ => none
  | .bind _ c => c.class?

@[expose] def SlottedENode.ids (n : SlottedENode) : List (Option Nat) :=
  n.kids.map ENodeChild.class?

@[expose] def SlottedENode.nodeKey (n : SlottedENode) : UInt64 :=
  mixHash n.opKey (hash n.ids)

abbrev ShapeEntry := SlottedENode × Nat

/-- Exact order matters. A recent re-keyed match precedes an older direct hit. -/
structure ShapeBuckets (key : SlottedENode → UInt64) (entries : List ShapeEntry) where
  table : Std.HashMap UInt64 (List ShapeEntry)
  ordered : ∀ k, (table[k]?).getD [] = entries.filter (fun e => key e.1 == k)

namespace ShapeBuckets
variable {key : SlottedENode → UInt64} {es : List ShapeEntry}

@[expose] def empty : ShapeBuckets key [] := ⟨∅, by simp⟩

@[expose] def cons (b : ShapeBuckets key es) (e : ShapeEntry) : ShapeBuckets key (e :: es) :=
  ⟨b.table.alter (key e.1) (fun xs => some (e :: xs.getD [])), by
    intro k
    rw [Std.HashMap.getElem?_alter, List.filter_cons]
    split
    · rename_i h
      rw [beq_iff_eq] at h
      subst k
      simp only [Option.getD_some, b.ordered]
    · exact b.ordered k⟩

@[expose] def ofList : (xs : List ShapeEntry) → ShapeBuckets key xs
  | [] => empty
  | x :: xs => (ofList xs).cons x

end ShapeBuckets

/-- A fresh representative can only be reached from itself unless some
non-reflexive parent edge points to it. Track those targets conservatively
to know when a lookup may use the finer child-ID index. -/
structure ShapeIndex (uf : Array AppliedId) (entries : List ShapeEntry) where
  byOp : ShapeBuckets SlottedENode.opKey entries
  byNode : ShapeBuckets SlottedENode.nodeKey entries
  targets : Std.HashSet Nat
  covered : ∀ (i : Nat) (a : AppliedId), uf[i]? = some a → a.id ≠ i → a.id ∈ targets

namespace ShapeIndex
variable {uf : Array AppliedId} {es : List ShapeEntry}

/-- Import even a non-canonical table without imposing any new preconditions. -/
@[expose] def ofList (uf : Array AppliedId) (es : List ShapeEntry) : ShapeIndex uf es :=
  ⟨.ofList es, .ofList es,
   Std.HashSet.ofList (uf.toList.zipIdx.filterMap fun p =>
     if p.1.id == p.2 then none else some p.1.id), by
    intro i a h ne
    rw [Std.HashSet.mem_ofList, List.contains_iff_mem]
    exact List.mem_filterMap.mpr ⟨(a, i), List.mk_mem_zipIdx_iff_getElem?.mpr
      (by simpa using h), by simp [ne]⟩⟩

-- Preserve three-field literals. Explicit updates carry the incremental
-- index, while a hand-built graph gets a correct index by construction.
attribute [class] ShapeIndex
instance (priority := low) : ShapeIndex uf es := ofList uf es

@[expose] def note (targets : Std.HashSet Nat) (i j : Nat) : Std.HashSet Nat :=
  if j == i then targets else targets.insert j

private theorem note_old {t : Std.HashSet Nat} {k : Nat} (i j : Nat)
    (h : k ∈ t) : k ∈ note t i j := by
  unfold note
  split
  · exact h
  · exact Std.HashSet.mem_insert.mpr (.inr h)

private theorem note_new (t : Std.HashSet Nat) {i j : Nat} (h : j ≠ i) : j ∈ note t i j := by
  simp [note, h]

@[expose, instance_reducible] def push (idx : ShapeIndex uf es) (a : AppliedId) (n : SlottedENode) :
    ShapeIndex (uf.push a) ((n, a.id) :: es) :=
  ⟨idx.byOp.cons _, idx.byNode.cons _,
    note idx.targets uf.size a.id, by
      intro i p hp ne
      rw [Array.getElem?_push] at hp
      split at hp
      · rename_i hi
        subst i
        cases hp
        exact note_new _ ne
      · exact note_old _ _ (idx.covered i p hp ne)⟩

@[expose, instance_reducible] def setParent (idx : ShapeIndex uf es) (i : Nat) (a : AppliedId) :
    ShapeIndex (uf.setIfInBounds i a) es :=
  ⟨idx.byOp, idx.byNode, note idx.targets i a.id, by
    intro j p hp ne
    rw [Array.getElem?_setIfInBounds] at hp
    split at hp
    · rename_i he
      subst j
      split at hp
      · cases hp
        exact note_new _ ne
      · cases hp
    · exact note_old _ _ (idx.covered j p hp ne)⟩

end ShapeIndex

/-- Constructive Slotted E-Graph `(U, M, H)` (Schneider et al. Definition 3). -/
structure SlottedEGraph where
  uf       : Array AppliedId
  classes  : Array SlottedEClass
  hashcons : List (SlottedENode × Nat)
  [index : ShapeIndex uf hashcons]

namespace SlottedEGraph

@[expose] def empty : SlottedEGraph :=
  { uf := #[], classes := #[], hashcons := [] }

/-- Active slot list `M[a].S` of e-class `a`. -/
@[expose] def classSlots (eg : SlottedEGraph) (cid : Nat) : List SlotId :=
  match eg.classes[cid]? with
  | some cls => cls.slots
  | none     => []

/-- Structurally bounded slotted union-find `find(m * a)` (Schneider et al. Definition 5),
automatically restricting the returned map to `M[leader].S` so shrunk redundant slots drop out! -/
@[expose] def findAux (eg : SlottedEGraph) : Nat → AppliedId → AppliedId
  | 0, inv =>
    { id := inv.id, map := inv.map.restrict (eg.classSlots inv.id) }
  | fuel + 1, inv =>
    match eg.uf[inv.id]? with
    | none => { id := inv.id, map := inv.map.restrict (eg.classSlots inv.id) }
    | some parent =>
      if parent.id == inv.id then
        { id := inv.id, map := inv.map.restrict (eg.classSlots inv.id) }
      else
        findAux eg fuel { id := parent.id, map := inv.map.comp parent.map }

@[expose] def find (eg : SlottedEGraph) (inv : AppliedId) : AppliedId :=
  findAux eg eg.uf.size inv

private theorem findAux_rename (eg : SlottedEGraph) (ρ : SlotMap) (fuel cid : Nat)
    (m n : SlotMap) (h : ∀ s, n.applyD s = ρ.applyD (m.applyD s)) :
    (eg.findAux fuel ⟨cid, n⟩).id = (eg.findAux fuel ⟨cid, m⟩).id ∧
    ∀ s ∈ eg.classSlots (eg.findAux fuel ⟨cid, m⟩).id,
      (eg.findAux fuel ⟨cid, n⟩).map.applyD s =
        ρ.applyD ((eg.findAux fuel ⟨cid, m⟩).map.applyD s) := by
  have base : ∀ (i : Nat) (m n : SlotMap), (∀ s, n.applyD s = ρ.applyD (m.applyD s)) →
      ∀ s ∈ eg.classSlots i, (n.restrict (eg.classSlots i)).applyD s =
        ρ.applyD ((m.restrict (eg.classSlots i)).applyD s) := by
    intro i m n he s hs
    rw [SlotMap.applyD_restrict _ _ hs, SlotMap.applyD_restrict _ _ hs, he]
  induction fuel generalizing cid m n with
  | zero => exact ⟨rfl, base cid m n h⟩
  | succ fuel ih =>
    simp only [findAux]
    cases eg.uf[cid]? with
    | none => exact ⟨rfl, base cid m n h⟩
    | some parent =>
      by_cases hp : (parent.id == cid) = true
      · simp only [hp, ↓reduceIte]
        exact ⟨True.intro, base cid m n h⟩
      · simp only [hp]
        exact ih parent.id (m.comp parent.map) (n.comp parent.map)
          (fun s => by rw [SlotMap.applyD_comp, SlotMap.applyD_comp, h])

/-- Transport along any finite parent path commutes with caller renaming,
including after restriction to the leader's surviving interface. -/
theorem find_rename (eg : SlottedEGraph) (a : AppliedId) (ρ : SlotMap) :
    (eg.find (renameApplied ρ a)).id = (eg.find a).id ∧
    ∀ s ∈ eg.classSlots (eg.find a).id,
      (eg.find (renameApplied ρ a)).map.applyD s = ρ.applyD ((eg.find a).map.applyD s) :=
  findAux_rename eg ρ eg.uf.size a.id a.map (ρ.comp a.map) (SlotMap.applyD_comp ρ a.map)

/-- In leader interface order, retaining the caller names. This is the
coordinate system for valuations of a found invocation, including after a merge. -/
@[expose] def callerSlots (eg : SlottedEGraph) (a : AppliedId) : List SlotId :=
  let leader := eg.find a
  (eg.classSlots leader.id).map leader.map.applyD

/-- Check coverage as well as injectivity. Missing entries must not be
interpreted as implicit identities when computing quotient keys. -/
@[expose] def validInvocation (eg : SlottedEGraph) (a : AppliedId) : Bool :=
  eg.classes[a.id]?.isSome && a.map.isPartialInjection &&
    (eg.classSlots a.id).all (fun s => (a.map.lookup? s).isSome)

@[expose] def validInvocationFast (eg : SlottedEGraph) (a : AppliedId) : Bool :=
  let idx := a.map.index
  eg.classes[a.id]?.isSome && a.map.isPartialInjection &&
    (eg.classSlots a.id).all (fun s => idx[s]?.isSome)

@[csimp] theorem validInvocation_csimp : validInvocation = validInvocationFast := by
  funext eg a
  simp only [validInvocationFast, validInvocation, SlotMap.index_lookup]

@[expose] def callerSlotsFast (eg : SlottedEGraph) (a : AppliedId) : List SlotId :=
  let leader := eg.find a
  (eg.classSlots leader.id).map leader.map.action

@[csimp] theorem callerSlots_csimp : callerSlots = callerSlotsFast := by
  funext eg a
  simp only [callerSlots, callerSlotsFast, SlotMap.action_eq]

/-- Free caller slots actually exposed by an `ENodeChild` in `eg` (after `find` & binder subtraction
`slots(bind $s nc) = slots(nc) \ {$s}`). -/
@[expose] def freeSlotsENodeChild (eg : SlottedEGraph) : ENodeChild → List SlotId
  | .slot s => [s]
  | .appId inv =>
    let ldr := eg.find inv
    (eg.classSlots ldr.id).foldl (fun acc cs => slotInsert (ldr.map.applyD cs) acc) []
  | .bind s body => slotErase s (freeSlotsENodeChild eg body)

/-! ### Symmetry words (Schneider et al. §3.3, Wu–Sullivan Definition 8)

A sparse transposition is legal on a larger support. Check both directions on
that support, including the implicit fixed points. The enumeration computes
only reachable permutations. Its finite universe is used solely in the proof.
-/
@[expose] def validGenerator (S : List SlotId) (m : SlotMap) : Bool :=
  S.all fun s => slotMem (m.applyD s) S && slotMem (m.inv.applyD s) S &&
    m.inv.applyD (m.applyD s) == s && m.applyD (m.inv.applyD s) == s

@[expose] def validGeneratorFast (S : List SlotId) (m : SlotMap) : Bool :=
  let inside := slotTest S
  let f := m.action
  let g := m.inv.action
  S.all fun s => inside (f s) && inside (g s) && g (f s) == s && f (g s) == s

@[csimp] theorem validGenerator_csimp : validGenerator = validGeneratorFast := by
  funext S m
  simp only [validGeneratorFast, slotTest_eq, SlotMap.action_eq, validGenerator]

@[expose] def generators (cls : SlottedEClass) : List SlotMap :=
  (cls.symmetries.filter (validGenerator cls.slots)).flatMap fun m => [m, m.inv]

inductive GeneratedSymmetry (cls : SlottedEClass) : (SlotId → SlotId) → Prop
  | identity : GeneratedSymmetry cls id
  | step {f : SlotId → SlotId} {g : SlotMap} :
      GeneratedSymmetry cls f → g ∈ generators cls → GeneratedSymmetry cls (g.applyD ∘ f)

private theorem generator_action {cls : SlottedEClass} {g : SlotMap}
    (hg : g ∈ generators cls) :
    ∃ r ∈ generators cls, ∀ s ∈ cls.slots,
      g.applyD s ∈ cls.slots ∧ r.applyD (g.applyD s) = s := by
  obtain ⟨m, hm, h⟩ := List.mem_flatMap.mp hg
  have hv := (List.mem_filter.mp hm).2
  simp only [validGenerator, List.all_eq_true, Bool.and_eq_true, slotMem_iff, beq_iff_eq] at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact ⟨g.inv, List.mem_flatMap.mpr ⟨g, hm, by simp⟩,
      fun s hs => ⟨(hv s hs).1.1.1, (hv s hs).1.2⟩⟩
  · exact ⟨m, List.mem_flatMap.mpr ⟨m, hm, by simp⟩,
      fun s hs => ⟨(hv s hs).1.1.2, (hv s hs).2⟩⟩

theorem GeneratedSymmetry.mapsTo {cls : SlottedEClass} {f} (h : GeneratedSymmetry cls f)
    {s} (hs : s ∈ cls.slots) : f s ∈ cls.slots := by
  induction h with
  | identity => exact hs
  | step _ hg ih =>
    obtain ⟨_, _, hr⟩ := generator_action hg
    exact (hr _ ih).1

theorem GeneratedSymmetry.comp {cls : SlottedEClass} {f g}
    (hf : GeneratedSymmetry cls f) (hg : GeneratedSymmetry cls g) :
    GeneratedSymmetry cls (f ∘ g) := by
  induction hf with
  | identity => exact hg
  | step _ hm ih => exact .step ih hm

theorem GeneratedSymmetry.inverse {cls : SlottedEClass} {f} (hf : GeneratedSymmetry cls f) :
    ∃ g, GeneratedSymmetry cls g ∧ ∀ s ∈ cls.slots, g (f s) = s := by
  induction hf with
  | identity => exact ⟨id, .identity, fun _ _ => rfl⟩
  | @step f m hf hm ih =>
    obtain ⟨g, hg, hi⟩ := ih
    obtain ⟨r, hr, hri⟩ := generator_action hm
    refine ⟨g ∘ r.applyD, hg.comp (.step .identity hr), fun s hs => ?_⟩
    simp only [Function.comp_apply, (hri _ (hf.mapsTo hs)).2, hi s hs]

/-- On the active interface each word has a represented two-sided inverse. -/
theorem GeneratedSymmetry.permutation {cls : SlottedEClass} {f} (hf : GeneratedSymmetry cls f) :
    ∃ g, GeneratedSymmetry cls g ∧ ∀ s ∈ cls.slots, g (f s) = s ∧ f (g s) = s := by
  obtain ⟨g, hg, hinv⟩ := hf.inverse
  obtain ⟨k, _, hinv'⟩ := hg.inverse
  have hfk : ∀ s ∈ cls.slots, f s = k s := fun s hs =>
    (hinv' _ (hf.mapsTo hs)).symm.trans (congrArg k (hinv s hs))
  exact ⟨g, hg, fun s hs => ⟨hinv s hs, (hfk _ (hg.mapsTo hs)).trans (hinv' s hs)⟩⟩

/-- Wu–Sullivan (SC). Evidence for the recorded generators suffices for
every word, even though inverses need not themselves be recorded. -/
theorem GeneratedSymmetry.invariant {cls : SlottedEClass} {f} (hf : GeneratedSymmetry cls f)
    {X Y : Type} (denote : (SlotId → X) → Y)
    (support : ∀ σ τ, (∀ s ∈ cls.slots, σ s = τ s) → denote σ = denote τ)
    (sc : ∀ m ∈ cls.symmetries, validGenerator cls.slots m = true →
      ∀ σ, denote (σ ∘ m.applyD) = denote σ)
    (σ : SlotId → X) : denote (σ ∘ f) = denote σ := by
  induction hf generalizing σ with
  | identity => rfl
  | @step f g _ hg ih =>
    refine (ih (σ ∘ g.applyD)).trans ?_
    obtain ⟨m, hm, h⟩ := List.mem_flatMap.mp hg
    obtain ⟨hm, hv⟩ := List.mem_filter.mp hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact sc g hm hv σ
    · refine (sc m hm hv (σ ∘ m.inv.applyD)).symm.trans (support _ _ ?_)
      intro s hs
      simp only [validGenerator, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hv
      exact congrArg σ (hv s hs).1.2

@[expose] def tabulate (S : List SlotId) (f : SlotId → SlotId) : SlotMap :=
  ⟨S.map fun s => (s, f s)⟩

theorem applyD_tabulate (S : List SlotId) (f : SlotId → SlotId) {s} (hs : s ∈ S) :
    (tabulate S f).applyD s = f s := by
  unfold tabulate SlotMap.applyD SlotMap.lookup?
  induction S with
  | nil => cases hs
  | cons t ts ih =>
    by_cases h : t = s
    · simp [SlotMap.lookup?.go, h]
    · simp only [List.map_cons, SlotMap.lookup?.go, beq_iff_eq, h, ↓reduceIte]
      exact ih ((List.mem_cons.mp hs).resolve_left (Ne.symm h))

@[expose] def expandGroup (cls : SlottedEClass) (seen : List SlotMap) : List SlotMap :=
  seen.flatMap fun m => (generators cls).map fun g =>
    tabulate cls.slots (g.applyD ∘ m.applyD)

@[expose] def closeGroup (cls : SlottedEClass) : Nat → List SlotMap → List SlotMap
  | 0, seen => seen
  | n + 1, seen =>
    let next := expandGroup cls seen
    if next.all (fun m => seen.contains m) then seen
    else closeGroup cls n (seen ++ next).eraseDups

@[expose] def expandGroupFast (cls : SlottedEClass) (seen : List SlotMap) : List SlotMap :=
  let actions := (generators cls).map SlotMap.action
  seen.flatMap fun m =>
    let act := m.action
    actions.map fun g => tabulate cls.slots (g ∘ act)

@[csimp] theorem expandGroup_csimp : expandGroup = expandGroupFast := by
  funext cls seen
  simp only [expandGroupFast, expandGroup, List.map_map, Function.comp_def, SlotMap.action_eq]

/-- Keep the first copy of each table, in discovery order. This matters
for ties between equal shape traces with different outer renamings. -/
@[expose] def distinctTables (xs : List SlotMap) : List SlotMap :=
  go xs [] ∅
where
  go : List SlotMap → List SlotMap → Std.HashSet SlotMap → List SlotMap
    | [], acc, _ => acc.reverse
    | x :: tail, acc, seen =>
      if seen.contains x then go tail acc seen
      else go tail (x :: acc) (seen.insert x)

private theorem distinctTables_go (xs acc : List SlotMap) (seen : Std.HashSet SlotMap)
    (h : ∀ x, x ∈ seen ↔ x ∈ acc) :
    distinctTables.go xs acc seen = List.eraseDupsBy.loop (· == ·) xs acc := by
  induction xs generalizing acc seen with
  | nil => rfl
  | cons x xs ih =>
    have check : acc.any (x == ·) = seen.contains x := by
      rw [Bool.eq_iff_iff, Std.HashSet.contains_iff_mem, h]
      simp [List.any_eq_true]
    rw [distinctTables.go, List.eraseDupsBy.loop, check]
    cases seen.contains x with
    | true => exact ih acc seen h
    | false =>
      apply ih
      intro m
      simp only [Std.HashSet.mem_insert, List.mem_cons, beq_iff_eq, h]
      rw [eq_comm (a := x) (b := m)]

@[expose] def closeGroupFast (cls : SlottedEClass) : Nat → List SlotMap → List SlotMap
  | 0, seen => seen
  | n + 1, seen =>
    let next := expandGroup cls seen
    let seenSet := Std.HashSet.ofList seen
    if next.all (fun m => seenSet.contains m) then seen
    else closeGroupFast cls n (distinctTables (seen ++ next))

@[csimp] theorem closeGroup_csimp : closeGroup = closeGroupFast := by
  funext cls n seen
  have dedup : ∀ xs, distinctTables xs = xs.eraseDups := fun xs =>
    distinctTables_go xs [] ∅ (by simp)
  induction n generalizing seen with
  | zero => rfl
  | succ n ih =>
    simp only [closeGroup, closeGroupFast, Std.HashSet.contains_ofList, ih, dedup]

@[expose] def symmetryGroup (cls : SlottedEClass) : List SlotMap :=
  closeGroup cls (cls.slots.length ^ cls.slots.length + 1) [tabulate cls.slots id]

private def allTables (S : List SlotId) : List SlotId → List SlotMap
  | [] => [⟨[]⟩]
  | s :: tail => S.flatMap fun t =>
    (allTables S tail).map fun m => ⟨(s,t) :: m.entries⟩

private theorem allTables_length (S xs : List SlotId) :
    (allTables S xs).length = S.length ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    rw [allTables, List.length_flatMap, List.length_cons, Nat.pow_succ]
    simp only [List.length_map, List.map_const', List.sum_replicate_nat, ih]
    exact Nat.mul_comm _ _

private theorem tabulate_mem {cls : SlottedEClass} {f} (hf : GeneratedSymmetry cls f)
    (xs : List SlotId) (h : xs ⊆ cls.slots) : tabulate xs f ∈ allTables cls.slots xs := by
  induction xs with
  | nil => exact .head _
  | cons s xs ih =>
    rw [allTables]
    exact List.mem_flatMap.mpr ⟨f s, hf.mapsTo (h (.head _)),
      List.mem_map.mpr ⟨tabulate xs f, ih (fun _ hi => h (.tail _ hi)), rfl⟩⟩

private theorem tabulate_step (cls : SlottedEClass) (g : SlotMap) (f : SlotId → SlotId) :
    tabulate cls.slots (g.applyD ∘ (tabulate cls.slots f).applyD) =
    tabulate cls.slots (g.applyD ∘ f) := by
  unfold tabulate
  apply congrArg SlotMap.mk
  exact List.map_inj_left.mpr fun s hs =>
    congrArg (fun t => (s, g.applyD t)) (applyD_tabulate cls.slots f hs)

private def IsWord (cls : SlottedEClass) (m : SlotMap) : Prop :=
  ∃ f, GeneratedSymmetry cls f ∧ m = tabulate cls.slots f

private theorem expandGroup_sound {cls : SlottedEClass} {seen : List SlotMap}
    (h : ∀ m ∈ seen, IsWord cls m) (m : SlotMap) (hm : m ∈ expandGroup cls seen) :
    IsWord cls m := by
  obtain ⟨x, hx, hmx⟩ := List.mem_flatMap.mp hm
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hmx
  obtain ⟨f, hf, rfl⟩ := h x hx
  exact ⟨_, .step hf hg, tabulate_step cls g f⟩

private theorem fixedGroup_complete {cls : SlottedEClass} {seen : List SlotMap}
    (hi : tabulate cls.slots id ∈ seen)
    (fixed : (expandGroup cls seen).all (fun m => seen.contains m) = true)
    {f} (hf : GeneratedSymmetry cls f) : tabulate cls.slots f ∈ seen := by
  induction hf with
  | identity => exact hi
  | @step f g _ hg ih =>
    apply List.contains_iff_mem.mp
    exact List.all_eq_true.mp fixed _ (List.mem_flatMap.mpr
      ⟨_, ih, List.mem_map.mpr ⟨g, hg, tabulate_step cls g f⟩⟩)

-- Every nonstationary step removes at least one reachable table from
-- the proof-only list of possible missing tables.
private theorem closeGroup_spec (cls : SlottedEClass) (fuel : Nat)
    (seen missing : List SlotMap) (hi : tabulate cls.slots id ∈ seen)
    (hs : ∀ m ∈ seen, IsWord cls m)
    (hc : ∀ m, IsWord cls m → m ∈ seen ∨ m ∈ missing)
    (bound : missing.length < fuel) (m : SlotMap) :
    m ∈ closeGroup cls fuel seen ↔ IsWord cls m := by
  induction fuel generalizing seen missing with
  | zero => exact absurd bound (Nat.not_lt_zero _)
  | succ n ih =>
    rw [closeGroup]
    dsimp only
    split
    next he =>
      refine ⟨hs m, ?_⟩
      rintro ⟨f, hf, rfl⟩
      exact fixedGroup_complete hi he hf
    next he =>
      let next := expandGroup cls seen
      obtain ⟨a, ha, fresh⟩ := List.all_eq_false.mp (Bool.eq_false_iff.mpr he)
      have hnew : a ∉ seen := fun h => fresh (List.contains_iff_mem.mpr h)
      have hmiss := (hc a (expandGroup_sound hs a ha)).resolve_left hnew
      have hlt : (missing.filter fun x => !next.contains x).length < missing.length := by
        apply List.length_filter_lt_length_iff_exists.mpr
        exact ⟨a, hmiss, by simp [show a ∈ next from ha]⟩
      apply ih _ (missing.filter fun x => !next.contains x) _ _ _ (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ bound))
      · exact List.mem_eraseDups.mpr (List.mem_append.mpr (.inl hi))
      · intro x hx
        exact (List.mem_append.mp (List.mem_eraseDups.mp hx)).elim (hs x) (expandGroup_sound hs x)
      · intro x hx
        by_cases hn : x ∈ next
        · exact .inl (List.mem_eraseDups.mpr (List.mem_append.mpr (.inr hn)))
        · exact (hc x hx).imp
            (fun h => List.mem_eraseDups.mpr (List.mem_append.mpr (.inl h)))
            (fun h => List.mem_filter.mpr ⟨h, by simp [hn]⟩)

/-- Enumeration is both sound and complete for arbitrary words, including
inverses. No precondition on the number or order of recorded generators. -/
theorem mem_symmetryGroup_iff (cls : SlottedEClass) (m : SlotMap) :
    m ∈ symmetryGroup cls ↔ ∃ f, GeneratedSymmetry cls f ∧ m = tabulate cls.slots f := by
  unfold symmetryGroup
  apply closeGroup_spec cls _ _ (allTables cls.slots cls.slots) (.head _)
  · intro x hx
    exact ⟨id, .identity, List.mem_singleton.mp hx⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact .inr (tabulate_mem hf _ (fun _ h => h))
  · rw [allTables_length]
    exact Nat.lt_succ_self _

private theorem cycle_word_witness :
    let cls : SlottedEClass := ⟨[0, 1, 2], [], [SlotMap.swap 0 1, SlotMap.swap 1 2]⟩
    let f := (SlotMap.swap 0 1).applyD
    let g := (SlotMap.swap 1 2).applyD
    GeneratedSymmetry cls f ∧ GeneratedSymmetry cls g ∧
    IsWord cls (tabulate cls.slots (f ∘ g)) := by
  intro cls f g
  have hf : GeneratedSymmetry cls f := .step .identity
    (show SlotMap.swap 0 1 ∈ generators cls by unfold cls; decide)
  have hg : GeneratedSymmetry cls g := .step .identity
    (show SlotMap.swap 1 2 ∈ generators cls by unfold cls; decide)
  exact ⟨hf, hg, _, hf.comp hg, rfl⟩

/-- State threaded left-to-right during canonical shape decomposition (`computeShape`). -/
structure ShapeState where
  nextCanon : Nat
  freePairs : List (SlotId × SlotId) -- (callerSlot, canonicalSlot)
  deriving DecidableEq

@[expose] def lookupPair? (s : SlotId) : List (SlotId × SlotId) → Option SlotId
  | []           => none
  | (k, v) :: tl => if k == s then some v else lookupPair? s tl

/-- Translate one slot reference `src` during shape canonicalization:
bound slots in `boundEnv` map to their lexically scoped canonical binder ID (never leaking into
`st.freePairs`!), while free caller slots allocate sequential canonical IDs `$0, $1, ...` on first sight. -/
@[expose] def canonSlotRef (boundEnv : List (SlotId × SlotId)) (st : ShapeState) (src : SlotId) :
    SlotId × ShapeState :=
  match lookupPair? src boundEnv with
  | some bCanon => (bCanon, st)
  | none =>
    match lookupPair? src st.freePairs with
    | some fCanon => (fCanon, st)
    | none =>
      let c := st.nextCanon
      (c, { nextCanon := c + 1, freePairs := st.freePairs ++ [(src, c)] })

@[expose] def shapeApplied (eg : SlottedEGraph) (boundEnv : List (SlotId × SlotId))
    (st : ShapeState) (inv : AppliedId) : AppliedId × ShapeState :=
  let ldr := eg.find inv
  let cSlots := eg.classSlots ldr.id
  let (canonEntries, st') := cSlots.foldl
    (fun (acc, curSt) cs =>
      let callerSlot := ldr.map.applyD cs
      let (cRef, nextSt) := canonSlotRef boundEnv curSt callerSlot
      (acc ++ [(cs, cRef)], nextSt))
    ([], st)
  ({ id := ldr.id, map := ⟨canonEntries⟩ }, st')

@[expose] def shapeChild (eg : SlottedEGraph) (boundEnv : List (SlotId × SlotId))
    (st : ShapeState) : ENodeChild → ENodeChild × ShapeState
  | .slot s =>
    let (cRef, st') := canonSlotRef boundEnv st s
    (.slot cRef, st')
  | .appId inv =>
    let (cInv, st') := shapeApplied eg boundEnv st inv
    (.appId cInv, st')
  | .bind s body =>
    let bCanon := st.nextCanon
    let stEnter : ShapeState := { st with nextCanon := bCanon + 1 }
    let (cBody, stAfter) := shapeChild eg ((s, bCanon) :: boundEnv) stEnter body
    (.bind bCanon cBody, stAfter)

@[expose] def shapeKids (eg : SlottedEGraph) (boundEnv : List (SlotId × SlotId))
    (st : ShapeState) : List ENodeChild → List ENodeChild × ShapeState
  | [] => ([], st)
  | k :: ks =>
    let (ck, st₁) := shapeChild eg boundEnv st k
    let (cks, st₂) := shapeKids eg boundEnv st₁ ks
    (ck :: cks, st₂)

/-- The first left-to-right numbering also resolves each invocation to its leader.
Numbering alone is ambiguous when the leader has a nontrivial stabilizer. -/
@[expose] def numberShape (eg : SlottedEGraph) (n : SlottedENode) : SlottedENode × SlotMap :=
  let (cKids, stFinal) := shapeKids eg [] { nextCanon := 0, freePairs := [] } n.kids
  let outerMap : SlotMap := ⟨stFinal.freePairs.map (fun p => (p.2, p.1))⟩
  ({ op := n.op, kids := cKids }, outerMap)

/-- The array preserves first-encounter order. The map is used only in the
other direction, from caller names to their canonical numbers. -/
structure Numbering where
  next : Nat
  pairs : Array (SlotId × SlotId)
  index : Std.HashMap SlotId SlotId
  exactLookup : ∀ s, index[s]? = lookupPair? s pairs.toList

namespace Numbering

@[expose] def view (st : Numbering) : ShapeState := ⟨st.next, st.pairs.toList⟩

private theorem lookup_snoc (x s v : SlotId) (ps : List (SlotId × SlotId)) :
    lookupPair? x (ps ++ [(s,v)]) =
      if s == x ∧ lookupPair? x ps = none then some v else lookupPair? x ps := by
  induction ps with
  | nil => simp [lookupPair?]
  | cons p ps ih =>
    rcases p with ⟨k,w⟩
    by_cases h : k = x <;> simp [lookupPair?, h, ih]

@[expose] def alloc (st : Numbering) (s : SlotId) : Numbering :=
  ⟨st.next + 1, st.pairs.push (s, st.next), st.index.insertIfNew s st.next, by
    intro x
    rw [Std.HashMap.getElem?_insertIfNew, Array.toList_push, lookup_snoc]
    by_cases h : s = x
    · subst s
      simp only [beq_self_eq_true, true_and, ← st.exactLookup, Std.HashMap.mem_iff_isSome_getElem?]
      cases st.index[x]? <;> simp
    · simp [h, st.exactLookup]⟩

abbrev Env := Std.HashMap SlotId SlotId

@[expose] def slot (env : Env) (st : Numbering) (s : SlotId) : SlotId × Numbering :=
  match env[s]? with
  | some i => (i, st)
  | none =>
    match st.index[s]? with
    | some i => (i, st)
    | none => (st.next, st.alloc s)

private theorem slot_view (env : Env) (ps : List (SlotId × SlotId))
    (he : ∀ s, env[s]? = lookupPair? s ps) (st : Numbering) (s : SlotId) :
    ((slot env st s).1, (slot env st s).2.view) = canonSlotRef ps st.view s := by
  simp only [slot, view, he, st.exactLookup, canonSlotRef]
  cases lookupPair? s ps <;> cases lookupPair? s st.pairs.toList <;>
    simp only [alloc, Array.toList_push]

/-- Reuse one lookup table for the entire leader interface. -/
@[expose] def arguments (env : Env) (act : SlotId → SlotId)
    (st : Numbering) (cs : List SlotId) : Array (SlotId × SlotId) × Numbering :=
  cs.foldl (fun (acc, cur) s =>
    let (c, next) := slot env cur (act s)
    (acc.push (s,c), next)) (#[], st)

private theorem arguments_view (env : Env) (ps : List (SlotId × SlotId))
    (he : ∀ s, env[s]? = lookupPair? s ps) (act : SlotId → SlotId)
    (st : Numbering) (cs : List SlotId) :
    ((arguments env act st cs).1.toList, (arguments env act st cs).2.view) =
      cs.foldl (fun (acc, cur) s =>
        let (c, next) := canonSlotRef ps cur (act s)
        (acc ++ [(s,c)], next)) ([], st.view) := by
  unfold arguments
  symm
  apply List.foldl_hom (init := (#[], st)) (fun p : Array (SlotId × SlotId) × Numbering => (p.1.toList, p.2.view))
  rintro ⟨xs,cur⟩ s
  dsimp only
  rw [← slot_view env ps he cur (act s), Array.toList_push]

@[expose] def child (eg : SlottedEGraph) (env : Env) (st : Numbering) :
    ENodeChild → ENodeChild × Numbering
  | .slot s =>
    let (i, next) := slot env st s
    (.slot i, next)
  | .appId a =>
    let leader := eg.find a
    let (xs, next) := arguments env leader.map.action st (eg.classSlots leader.id)
    (.appId ⟨leader.id, ⟨xs.toList⟩⟩, next)
  | .bind s c =>
    let (body, next) := child eg (env.insert s st.next) { st with next := st.next + 1 } c
    (.bind st.next body, next)

private theorem child_view (eg : SlottedEGraph) (env : Env) (ps : List (SlotId × SlotId))
    (he : ∀ s, env[s]? = lookupPair? s ps) (st : Numbering) (c : ENodeChild) :
    ((child eg env st c).1, (child eg env st c).2.view) = eg.shapeChild ps st.view c := by
  induction c generalizing env ps st with
  | slot s =>
    simp only [child, shapeChild, ← slot_view env ps he]
  | appId a =>
    simp only [child, shapeChild, shapeApplied, SlotMap.action_eq, ← arguments_view env ps he]
  | bind s c ih =>
    have ext : ∀ t, (env.insert s st.next)[t]? = lookupPair? t ((s, st.next) :: ps) := by
      intro t
      rw [Std.HashMap.getElem?_insert, lookupPair?, he]
    have step := ih _ _ ext { st with next := st.next + 1 }
    simp only [child, shapeChild, view] at step ⊢
    rw [← step]

@[expose] def children (eg : SlottedEGraph) (st : Numbering) :
    List ENodeChild → List ENodeChild × Numbering
  | [] => ([], st)
  | c :: cs =>
    let (x, mid) := child eg ∅ st c
    let (xs, last) := children eg mid cs
    (x :: xs, last)

private theorem children_view (eg : SlottedEGraph) (st : Numbering) (cs : List ENodeChild) :
    ((children eg st cs).1, (children eg st cs).2.view) = eg.shapeKids [] st.view cs := by
  induction cs generalizing st with
  | nil => rfl
  | cons c cs ih =>
    have he : ∀ s, (∅ : Env)[s]? = lookupPair? s [] := by simp [lookupPair?]
    simp only [children, shapeKids, ← child_view eg _ _ he, ← ih]

@[expose] def empty : Numbering := ⟨0, #[], ∅, by simp [lookupPair?]⟩

end Numbering

@[expose] def numberShapeFast (eg : SlottedEGraph) (n : SlottedENode) : SlottedENode × SlotMap :=
  let (kids, last) := Numbering.children eg .empty n.kids
  (⟨n.op, kids⟩, ⟨last.pairs.toList.map fun p => (p.2, p.1)⟩)

@[csimp] theorem numberShape_csimp : numberShape = numberShapeFast := by
  funext eg n
  have eq := Numbering.children_view eg .empty n.kids
  unfold numberShape numberShapeFast
  rw [← show Numbering.empty.view = ⟨0, []⟩ from rfl, ← eq]
  rfl

/-- Act on the invocation's domain. An enclosing binder remains fixed, so
permuting two formal parameters can exchange a free and a bound reference. -/
@[expose] def childOrbit (eg : SlottedEGraph) : ENodeChild → List ENodeChild
  | .slot s => [.slot s]
  | .bind s body => (eg.childOrbit body).map (.bind s)
  | .appId a =>
    match eg.classes[a.id]? with
    | none => [.appId a]
    | some cls => (symmetryGroup cls).map fun π =>
      .appId ⟨a.id, tabulate cls.slots (a.map.applyD ∘ π.applyD)⟩

@[expose] def childOrbitFast (eg : SlottedEGraph) : ENodeChild → List ENodeChild
  | .slot s => [.slot s]
  | .bind s body => (eg.childOrbitFast body).map (.bind s)
  | .appId a =>
    match eg.classes[a.id]? with
    | none => [.appId a]
    | some cls =>
      let act := a.map.action
      (symmetryGroup cls).map fun π =>
        .appId ⟨a.id, tabulate cls.slots (act ∘ π.action)⟩

@[csimp] theorem childOrbit_csimp : childOrbit = childOrbitFast := by
  funext eg c
  induction c with
  | slot => rfl
  | bind s body ih => rw [childOrbit, childOrbitFast, ih]
  | appId a =>
    rw [childOrbit, childOrbitFast]
    cases eg.classes[a.id]? <;> simp only [SlotMap.action_eq]

/-- Distinct occurrences of the same leader may use different symmetries. -/
@[expose] def kidsOrbit (eg : SlottedEGraph) : List ENodeChild → List (List ENodeChild)
  | [] => [[]]
  | k :: ks =>
    let tails := eg.kidsOrbit ks
    (eg.childOrbit k).flatMap fun x => tails.map (x :: ·)

/-- The skeleton and formal slot domains are fixed throughout an orbit.
Only slot occurrences, including binder declarations, vary lexicographically. -/
@[expose] def slotTrace : ENodeChild → List SlotId
  | .slot s => [s]
  | .bind s body => s :: slotTrace body
  | .appId a => a.map.im

@[expose] def shapeKey (p : SlottedENode × SlotMap) : List SlotId :=
  p.1.kids.flatMap slotTrace

/-- Schneider et al. §3.4. For every simultaneous choice of child actions,
renumber the *whole* node. Compose back to caller names on precisely the
new free interface. The unmodified choice is the seed of the minimum. -/
@[expose] def shapeAlternatives (eg : SlottedEGraph) (base : SlottedENode × SlotMap) :
    List (SlottedENode × SlotMap) :=
  (eg.kidsOrbit base.1.kids).filterMap fun ks =>
    if ks == base.1.kids then none else
      let (sh, back) := eg.numberShape ⟨base.1.op, ks⟩
      some (sh, tabulate back.dom (base.2.applyD ∘ back.applyD))

@[macro_inline, expose] def alternative (eg : SlottedEGraph) (base : SlottedENode × SlotMap) :
    List ENodeChild → Option (SlottedENode × SlotMap) :=
  let act := base.2.action
  fun ks =>
    if ks == base.1.kids then none else
      let (sh, back) := eg.numberShape ⟨base.1.op, ks⟩
      some (sh, tabulate back.dom (act ∘ back.action))

@[expose] def shapeAlternativesFast (eg : SlottedEGraph) (base : SlottedENode × SlotMap) :
    List (SlottedENode × SlotMap) :=
  (eg.kidsOrbit base.1.kids).filterMap (eg.alternative base)

@[csimp] theorem shapeAlternatives_csimp : shapeAlternatives = shapeAlternativesFast := by
  funext eg base
  simp only [shapeAlternatives, shapeAlternativesFast, alternative, SlotMap.action_eq]

@[expose] def leastShape (base : SlottedENode × SlotMap)
    (xs : List (SlottedENode × SlotMap)) : SlottedENode × SlotMap :=
  xs.foldl (fun a b => if shapeKey a ≤ shapeKey b then a else b) base

theorem leastShape_spec (base : SlottedENode × SlotMap)
    (xs : List (SlottedENode × SlotMap)) :
    leastShape base xs ∈ base :: xs ∧
    ∀ p ∈ base :: xs, shapeKey (leastShape base xs) ≤ shapeKey p := by
  induction xs generalizing base with
  | nil => simp only [leastShape, List.foldl_nil, List.mem_singleton]
           exact ⟨trivial, fun p hp => by subst p; exact List.le_refl _⟩
  | cons b xs ih =>
    simp only [leastShape, List.foldl_cons]
    split
    · rename_i hab
      obtain ⟨mem, le⟩ := ih base
      refine ⟨?_, ?_⟩
      · exact List.mem_cons.mpr ((List.mem_cons.mp mem).imp_right (fun h => .tail _ h))
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | h
        · exact le _ (.head _)
        rcases List.mem_cons.mp h with rfl | h
        · exact List.le_trans (le _ (.head _)) hab
        · exact le _ (.tail _ h)
    · rename_i hab
      obtain ⟨mem, le⟩ := ih b
      refine ⟨.tail _ mem, ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | h
      · exact List.le_trans (le _ (.head _)) ((List.le_total _ _).resolve_left hab)
      · exact le _ h

@[expose] def minimizeShape (eg : SlottedEGraph) (base : SlottedENode × SlotMap) :
    SlottedENode × SlotMap :=
  leastShape base (eg.shapeAlternatives base)

/-- Run a left fold in exactly the order of the Cartesian product, retaining
the individual orbits and the current path instead of every combination. -/
@[expose] def visitOrbits {α : Type} : List (List ENodeChild) →
    (α → List ENodeChild → α) → α → α
  | [], step, init => step init []
  | choices :: rest, step, init =>
    choices.foldl (fun acc c => visitOrbits rest (fun a ks => step a (c :: ks)) acc) init

private theorem visitOrbits_eq {α : Type} (eg : SlottedEGraph) (ks : List ENodeChild)
    (step : α → List ENodeChild → α) (init : α) :
    visitOrbits (ks.map eg.childOrbit) step init = (eg.kidsOrbit ks).foldl step init := by
  induction ks generalizing step init with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons, visitOrbits, kidsOrbit, List.foldl_flatMap, List.foldl_map, ih]

@[expose] def visitAlternatives {α : Type} (eg : SlottedEGraph) (base : SlottedENode × SlotMap)
    (orbits : List (List ENodeChild)) (step : α → SlottedENode × SlotMap → α) (init : α) : α :=
  let renumber := eg.alternative base
  visitOrbits orbits (fun acc ks =>
    match renumber ks with
    | some p => step acc p
    | none => acc) init

private theorem visitAlternatives_eq {α : Type} (eg : SlottedEGraph) (base : SlottedENode × SlotMap)
    (step : α → SlottedENode × SlotMap → α) (init : α) :
    eg.visitAlternatives base (base.1.kids.map eg.childOrbit) step init =
      (eg.shapeAlternatives base).foldl step init := by
  rw [shapeAlternatives_csimp]
  simp only [visitAlternatives, visitOrbits_eq, shapeAlternativesFast, List.foldl_filterMap]
  congr 1
  funext x ks
  cases eg.alternative base ks <;> rfl

@[expose] def minimizeShapeFast (eg : SlottedEGraph) (base : SlottedENode × SlotMap) :
    SlottedENode × SlotMap :=
  eg.visitAlternatives base (base.1.kids.map eg.childOrbit)
    (fun a b => if shapeKey a ≤ shapeKey b then a else b) base

@[csimp] theorem minimizeShape_csimp : minimizeShape = minimizeShapeFast := by
  funext eg base
  rw [minimizeShapeFast, visitAlternatives_eq]
  rfl

/-- Definition 7. Compare all double-coset representatives after numbering
the free and bound names in their own left-to-right encounter order. -/
@[expose] def computeShape (eg : SlottedEGraph) (n : SlottedENode) : SlottedENode × SlotMap :=
  eg.minimizeShape (eg.numberShape n)

theorem computeShape_minimal (eg : SlottedEGraph) (n : SlottedENode) :
    let base := eg.numberShape n
    let choices := base :: eg.shapeAlternatives base
    eg.computeShape n ∈ choices ∧
      ∀ p ∈ choices, shapeKey (eg.computeShape n) ≤ shapeKey p :=
  leastShape_spec _ _

/-- Exactly words in recorded generators can be used on an invocation.
The statement concerns the complete map, including its domain ordering. -/
theorem mem_childOrbit_app_iff (eg : SlottedEGraph) (a : AppliedId) (cls : SlottedEClass)
    (ha : eg.classes[a.id]? = some cls) (k : ENodeChild) :
    k ∈ eg.childOrbit (.appId a) ↔ ∃ f, GeneratedSymmetry cls f ∧
      k = .appId ⟨a.id, tabulate cls.slots (a.map.applyD ∘ f)⟩ := by
  rw [childOrbit, ha]
  simp only [List.mem_map, mem_symmetryGroup_iff]
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    exact ⟨f, hf, by rw [tabulate_step]⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨_, ⟨f, hf, rfl⟩, by rw [tabulate_step]⟩

theorem mem_kidsOrbit_cons_iff (eg : SlottedEGraph) (x y : ENodeChild)
    (xs ys : List ENodeChild) :
    y :: ys ∈ eg.kidsOrbit (x :: xs) ↔ y ∈ eg.childOrbit x ∧ ys ∈ eg.kidsOrbit xs := by
  simp [kidsOrbit, List.mem_flatMap]

/-- The selected slot trace beats every simultaneous reordering, even
when its first occurrence agrees and the deciding occurrence lies later. -/
theorem computeShape_le_reordered (eg : SlottedEGraph) (n : SlottedENode)
    (ks : List ENodeChild) (h : ks ∈ eg.kidsOrbit (eg.numberShape n).1.kids) :
    shapeKey (eg.computeShape n) ≤
      if ks = (eg.numberShape n).1.kids then shapeKey (eg.numberShape n)
      else shapeKey (eg.numberShape ⟨n.op, ks⟩) := by
  have least := (eg.computeShape_minimal n).2
  split
  · exact least _ (.head _)
  · rename_i ne
    let base := eg.numberShape n
    let p := eg.numberShape ⟨base.1.op, ks⟩
    apply least (p.1, tabulate p.2.dom (base.2.applyD ∘ p.2.applyD))
    apply List.Mem.tail
    exact List.mem_filterMap.mpr ⟨ks, h, by simp only [beq_iff_eq, ne, ↓reduceIte]; rfl⟩

/-- If a lookup result is not targeted by any nontrivial parent pointer,
even fuel exhaustion on a malformed forest cannot have changed its ID. -/
private theorem findAux_untargeted (eg : SlottedEGraph) (k : Nat) (a : AppliedId)
    (h : (eg.findAux k a).id ∉ eg.index.targets) : (eg.findAux k a).id = a.id := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [findAux] at h ⊢
    cases hp : eg.uf[a.id]? with
    | none => rfl
    | some parent =>
      rw [hp] at h
      by_cases same : parent.id = a.id
      · simp only [same, beq_self_eq_true, ↓reduceIte]
      · simp only [beq_iff_eq, same, ↓reduceIte] at h ⊢
        have step := ih _ h
        exact False.elim (h (step.symm ▸ eg.index.covered _ parent hp same))

@[expose] def cleanId (eg : SlottedEGraph) : Option Nat → Bool
  | none => true
  | some i => !eg.index.targets.contains i

private theorem shapeChild_id (eg : SlottedEGraph) (env : List (SlotId × SlotId))
    (st : ShapeState) (c : ENodeChild)
    (h : eg.cleanId (eg.shapeChild env st c).1.class? = true) :
    (eg.shapeChild env st c).1.class? = c.class? := by
  induction c generalizing env st with
  | slot => rfl
  | appId a =>
    change eg.cleanId (some (eg.find a).id) = true at h
    simp only [cleanId, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Std.HashSet.contains_iff_mem] at h
    exact congrArg some (findAux_untargeted eg _ a h)
  | bind s c ih => exact ih ((s, st.nextCanon) :: env) { st with nextCanon := st.nextCanon + 1 } h

private theorem shapeKids_ids (eg : SlottedEGraph) (st : ShapeState) (cs : List ENodeChild)
    (h : ((eg.shapeKids [] st cs).1.map ENodeChild.class?).all eg.cleanId = true) :
    (eg.shapeKids [] st cs).1.map ENodeChild.class? = cs.map ENodeChild.class? := by
  induction cs generalizing st with
  | nil => rfl
  | cons c cs ih =>
    simp only [shapeKids, List.map_cons, List.all_cons, Bool.and_eq_true] at h ⊢
    rw [eg.shapeChild_id _ _ _ h.1, ih _ h.2]

private theorem childOrbit_id (eg : SlottedEGraph) (c d : ENodeChild)
    (h : d ∈ eg.childOrbit c) : d.class? = c.class? := by
  induction c generalizing d with
  | slot => simp only [childOrbit, List.mem_singleton] at h; rw [h]
  | appId a =>
    rw [childOrbit] at h
    split at h
    · rw [List.mem_singleton.mp h]
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
      rfl
  | bind s c ih =>
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
    exact ih d hd

private theorem kidsOrbit_ids (eg : SlottedEGraph) (cs ds : List ENodeChild)
    (h : ds ∈ eg.kidsOrbit cs) :
    ds.map ENodeChild.class? = cs.map ENodeChild.class? := by
  induction cs generalizing ds with
  | nil => rw [List.mem_singleton.mp h]
  | cons c cs ih =>
    obtain ⟨d, hd, ht⟩ := List.mem_flatMap.mp h
    obtain ⟨ds, hds, rfl⟩ := List.mem_map.mp ht
    rw [List.map_cons, List.map_cons, eg.childOrbit_id _ _ hd, ih _ hds]

private theorem computeShape_ids (eg : SlottedEGraph) (n : SlottedENode)
    (h : (eg.computeShape n).1.ids.all eg.cleanId = true) :
    (eg.computeShape n).1.ids = n.ids := by
  have base : (eg.computeShape n).1.ids = (eg.numberShape n).1.ids := by
    rcases List.mem_cons.mp (eg.computeShape_minimal n).1 with he | he
    · rw [he]
    · obtain ⟨ks, hk, eq⟩ := List.mem_filterMap.mp he
      split at eq
      · cases eq
      · have p := congrArg (fun x : SlottedENode × SlotMap => x.1.ids) (Option.some.inj eq)
        dsimp only at p
        rw [← p] at h ⊢
        exact (eg.shapeKids_ids _ ks h).trans (eg.kidsOrbit_ids _ _ hk)
  rw [base] at h ⊢
  exact eg.shapeKids_ids _ n.kids h

/-- Re-key a stored shape when a child has acquired a new leader or new
symmetries. The old interface is in the old shape's coordinates. Never
manufacture caller names for slots absent from the re-keying map. -/
@[expose] def probeShape (eg : SlottedEGraph) (goal : SlottedENode × SlotMap)
    (entry : ShapeEntry) : Option AppliedId :=
  let (old, cid) := entry
  if old.op == goal.1.op then do
    let caller ← if old == goal.1 then some goal.2 else do
      let (sh, back) := eg.computeShape old
      if sh == goal.1 then do
        let S := eg.classSlots cid
        guard (slotSubset S back.im)
        pure (goal.2.withAction fun f => back.inv.withAction fun g => tabulate S (f ∘ g))
      else none
    let a : AppliedId := ⟨cid, caller⟩
    guard (eg.validInvocation a)
    return eg.find a
  else none

@[expose] def lookupShape? (eg : SlottedEGraph) (goal : SlottedENode × SlotMap) :
    Option AppliedId :=
  eg.hashcons.findSome? (eg.probeShape goal)

private theorem probe_keys (eg : SlottedEGraph) (goal : SlottedENode × SlotMap)
    (e : ShapeEntry) (h : eg.probeShape goal e ≠ none) :
    e.1.opKey = goal.1.opKey ∧
    (goal.1.ids.all eg.cleanId = true → e.1.nodeKey = goal.1.nodeKey) := by
  rcases e with ⟨old, cid⟩
  by_cases hop : old.op = goal.1.op
  · have op : old.opKey = goal.1.opKey := by rw [SlottedENode.opKey, SlottedENode.opKey, hop]
    refine ⟨op, fun clean => ?_⟩
    by_cases same : old = goal.1
    · rw [same]
    · have eq : (eg.computeShape old).1 = goal.1 := by
        by_cases ne : (eg.computeShape old).1 = goal.1
        · exact ne
        exfalso
        apply h
        simp only [probeShape, beq_iff_eq, hop, same, ne, ↓reduceIte]
        rfl
      have ids := eg.computeShape_ids old (by rw [eq]; exact clean)
      rw [eq] at ids
      simp only [SlottedENode.nodeKey, op, ids]
  · exact False.elim (h (by simp [probeShape, hop]))

private theorem find_bucket {key : SlottedENode → UInt64} {es : List ShapeEntry}
    (b : ShapeBuckets key es) (k : UInt64) (f : ShapeEntry → Option AppliedId)
    (keep : ∀ e, f e ≠ none → key e.1 = k) :
    es.findSome? f = ((b.table[k]?).getD []).findSome? f := by
  rw [b.ordered]
  clear b
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.filter_cons]
    split
    · simp only [List.findSome?_cons, ih]
    · rename_i h
      have skip : f e = none := by
        cases he : f e with
        | none => rfl
        | some a => exact False.elim (h (beq_iff_eq.mpr (keep e (by rw [he]; simp))))
      simp only [List.findSome?_cons, skip, ih]

/-- Use the finer index unless some child can have a different historical
ID. All candidates, including collisions, still undergo the original probe. -/
@[expose] def lookupShapeFast (eg : SlottedEGraph) (goal : SlottedENode × SlotMap) :
    Option AppliedId :=
  let bucket := if goal.1.ids.all eg.cleanId then eg.index.byNode.table[goal.1.nodeKey]?
    else eg.index.byOp.table[goal.1.opKey]?
  (bucket.getD []).findSome? (eg.probeShape goal)

@[csimp] theorem lookupShape_csimp : lookupShape? = lookupShapeFast := by
  funext eg goal
  unfold lookupShape? lookupShapeFast
  split
  · rename_i h
    exact find_bucket eg.index.byNode _ _ fun e he => (eg.probe_keys goal e he).2 h
  · exact find_bucket eg.index.byOp _ _ fun e he => (eg.probe_keys goal e he).1

@[expose] def lookupENode? (eg : SlottedEGraph) (n : SlottedENode) : Option AppliedId :=
  eg.lookupShape? (eg.computeShape n)

/-- Equal minimum shapes induce parent symmetries (Schneider et al. §3.4).
Transport the change of caller names through the current leader embedding,
which may differ from the original shape map after union or re-keying.
Every leg uses explicit lookups so a missing slot cannot act as identity. -/
@[expose] def shapeSymmetries (goal : SlottedENode × SlotMap)
    (choices : List (SlottedENode × SlotMap)) (leader : SlotMap := goal.2)
    (initial : List SlotMap := [SlotMap.idOn leader.dom]) : List SlotMap :=
  let S := leader.dom
  let back := goal.2.inv
  let inv := leader.inv
  choices.foldl (fun seen (sh, m) =>
    if sh == goal.1 && m != goal.2 then
      let entries := leader.entries.mapM fun (s, caller) => do
        let t ← back.lookup? caller
        let u ← m.lookup? t
        return (s, ← inv.lookup? u)
      match entries with
      | none => seen
      | some es =>
        let π : SlotMap := ⟨es⟩
        if π.isBijectionBetween S S && π != SlotMap.idOn S && !seen.contains π
        then π :: seen else seen
    else seen) initial

/-- First occurrence wins, just as in the group closure. Retain the original
generator order and multiplicity even if the supplied initial list has repeats. -/
structure Generators where
  entries : List SlotMap
  index : Std.HashSet SlotMap
  exactContains : ∀ m, index.contains m = entries.contains m

@[expose] def Generators.add (g : Generators) (m : SlotMap) : Generators :=
  ⟨m :: g.entries, g.index.insert m, by
    intro n
    rw [Std.HashSet.contains_insert, g.exactContains, List.contains_cons]
    simp only [BEq.comm (a := m) (b := n)]⟩

@[expose] def Generators.ofList (initial : List SlotMap) : Generators :=
  ⟨initial, Std.HashSet.ofList initial, fun _ => Std.HashSet.contains_ofList⟩

@[macro_inline, expose] def Generators.advance (goal : SlottedENode × SlotMap) (leader : SlotMap) :
    Generators → SlottedENode × SlotMap → Generators :=
  let S := leader.dom
  let back := goal.2.inv.index
  let inv := leader.inv.index
  fun seen (sh, m) =>
    if sh == goal.1 && m != goal.2 then
      let idx := m.index
      let entries := leader.entries.mapM fun (s, caller) => do
        let t ← back[caller]?
        let u ← idx[t]?
        return (s, ← inv[u]?)
      match entries with
      | none => seen
      | some es =>
        let π : SlotMap := ⟨es⟩
        if π.isBijectionBetween S S && π != SlotMap.idOn S && !seen.index.contains π
        then seen.add π else seen
    else seen

@[expose] def shapeSymmetriesFast (goal : SlottedENode × SlotMap)
    (choices : List (SlottedENode × SlotMap)) (leader : SlotMap)
    (initial : List SlotMap) : List SlotMap :=
  (choices.foldl (Generators.advance goal leader) (.ofList initial)).entries

@[csimp] theorem shapeSymmetries_csimp : @shapeSymmetries = @shapeSymmetriesFast := by
  funext goal choices leader initial
  unfold shapeSymmetries shapeSymmetriesFast Generators.advance
  apply List.foldl_hom Generators.entries
    (init := ⟨initial, Std.HashSet.ofList initial, fun _ => Std.HashSet.contains_ofList⟩)
  rintro seen ⟨sh,m⟩
  simp only [SlotMap.index_lookup, seen.exactContains]
  split
  · split
    · rfl
    · split <;> rfl
  · rfl

/-- Install the minimum, asking for symmetry witnesses only when needed. -/
@[expose] def addShape (eg : SlottedEGraph) (goal : SlottedENode × SlotMap) (noOthers : Bool)
    (symmetries : SlotMap → List SlotMap → List SlotMap) : AppliedId × SlottedEGraph :=
  match eg.lookupShape? goal with
  | some existing =>
    if noOthers || !eg.validInvocation existing then (existing, eg) else
    match eg.classes[existing.id]? with
    | none => (existing, eg)
    | some cls =>
      let syms := symmetries existing.map cls.symmetries
      let classes := eg.classes.setIfInBounds existing.id { cls with symmetries := syms }
      (existing, { eg with classes })
  | none =>
    let newId := eg.classes.size
    let canonSlots := goal.2.dom
    let idMap := SlotMap.idOn canonSlots
    let cls : SlottedEClass :=
      { slots := canonSlots, nodes := [(goal.1, idMap)]
        symmetries := symmetries goal.2 [idMap] }
    -- Consume the old forest's size before pushing into the array.
    let index := eg.index.push ⟨newId, idMap⟩ goal.1
    let eg' : SlottedEGraph :=
      { uf       := eg.uf.push { id := newId, map := idMap }
        classes  := eg.classes.push cls
        hashcons := (goal.1, newId) :: eg.hashcons
        index := index }
    ({ id := newId, map := goal.2 }, eg')

/-- List specification. Both searches choose the same earliest minimum and
use all equal-shape witnesses to discover parent symmetries. -/
@[expose] def addENode (eg : SlottedEGraph) (n : SlottedENode) : AppliedId × SlottedEGraph :=
  let base := eg.numberShape n
  let choices := eg.shapeAlternatives base
  let goal := leastShape base choices
  eg.addShape goal choices.isEmpty (@shapeSymmetries goal (base :: choices))

@[expose] def selectShape (a : (SlottedENode × SlotMap) × Bool) (b : SlottedENode × SlotMap) :
    (SlottedENode × SlotMap) × Bool :=
  (if shapeKey a.1 ≤ shapeKey b then a.1 else b, false)

private theorem selectShape_eq (xs : List (SlottedENode × SlotMap)) (base : SlottedENode × SlotMap)
    (empty : Bool) : xs.foldl selectShape (base, empty) = (leastShape base xs, xs.isEmpty && empty) := by
  induction xs generalizing base empty with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.foldl_cons, selectShape, ih, List.isEmpty_cons, Bool.and_false,
      Bool.false_and, leastShape]

/-- Only the first traversal selects a minimum. The second replays the same
per-child orbits to collect the generators determined by that minimum. -/
@[expose] def addENodeFast (eg : SlottedEGraph) (n : SlottedENode) : AppliedId × SlottedEGraph :=
  let base := eg.numberShape n
  let orbits := base.1.kids.map eg.childOrbit
  let (goal, empty) := eg.visitAlternatives base orbits selectShape (base, true)
  eg.addShape goal empty fun leader initial =>
    let step := Generators.advance goal leader
    (eg.visitAlternatives base orbits step (step (.ofList initial) base)).entries

@[csimp] theorem addENode_csimp : addENode = addENodeFast := by
  funext eg n
  simp only [addENode, addENodeFast, visitAlternatives_eq, selectShape_eq, Bool.and_true,
    shapeSymmetries_csimp]
  rfl

/-- Both parameter orders initially print as [0,1]. Only the *following*
slot distinguishes them, forcing the choice [0,1,0] instead of [0,1,1].
The prior hashcons entry used the latter order, so lookup must invert
the re-keying to recover the original caller map. -/
theorem nonGreedyShape_lookup :
    let a : AppliedId := ⟨0, ⟨[(0, 10), (1, 20)]⟩⟩
    let child : SlottedEClass := ⟨[0,1], [], []⟩
    let eg : SlottedEGraph := ⟨#[⟨0, SlotMap.idOn [0,1]⟩], #[child], []⟩
    let n : SlottedENode := ⟨.Prim64 (.bin .mul), [.appId a, .slot 20]⟩
    let (parent, eg') := eg.addENode n
    let sym := { child with symmetries := [SlotMap.swap 0 1] }
    let changed := { eg' with classes := eg'.classes.setIfInBounds 0 sym }
    shapeKey (eg.computeShape n) = [0,1,1] ∧
    shapeKey (changed.computeShape n) = [0,1,0] ∧
    (changed.computeShape n).2.im = [20,10] ∧
    changed.lookupENode? n = some parent := by decide +kernel

theorem shape_tie_derives_parent_swap :
    let a : AppliedId := ⟨0, ⟨[(0, 10), (1, 20)]⟩⟩
    let child : SlottedEClass := ⟨[0,1], [], [SlotMap.swap 0 1]⟩
    let eg : SlottedEGraph := ⟨#[⟨0, SlotMap.idOn [0,1]⟩], #[child], []⟩
    let (p, eg') := eg.addENode ⟨.Shift .upNeg, [.appId a]⟩
    (eg'.classes[p.id]?.map (fun c => c.symmetries.contains (SlotMap.swap 0 1))) =
      some true := by decide +kernel

/-- A fresh invocation mentions precisely the current interface. Ordinary
`find` also accepts historical maps, so it cannot serve as this boundary. -/
@[expose] def currentInvocation (eg : SlottedEGraph) (a : AppliedId) : Bool :=
  eg.validInvocation a && slotSubset a.map.dom (eg.classSlots a.id)

/-- Conservative effective support. A raw child invocation may inspect every
argument of its own interface. In particular, a smaller leader image is never
by itself evidence that a parent argument is irrelevant (Wu–Sullivan §3.2). -/
@[expose] def supportsChild (eg : SlottedEGraph) (allow : SlotId → Bool) :
    ENodeChild → Bool
  | .slot s => allow s
  | .appId a => eg.validInvocation a &&
      (eg.classSlots a.id).all (fun s => allow (a.map.applyD s))
  | .bind s body => eg.supportsChild (fun t => t == s || allow t) body

/-- Interpret stored cases parametrically in the class bodies and the
semantics of binding. A binder passes the whole function of its argument. -/
@[expose] def evalStoredChild {V : Type} (eg : SlottedEGraph)
    (call : Nat → List V → V) (bind : (V → V) → V) (σ : SlotId → V) :
    ENodeChild → V
  | .slot s => σ s
  | .appId a => call a.id ((eg.classSlots a.id).map (fun s => σ (a.map.applyD s)))
  | .bind s body => bind fun x =>
      eg.evalStoredChild call bind (fun t => if t = s then x else σ t) body

private theorem supportsChild_sound {V : Type} (eg : SlottedEGraph)
    (call : Nat → List V → V) (bind : (V → V) → V) (c : ENodeChild)
    (allow : SlotId → Bool) (σ τ : SlotId → V)
    (ok : eg.supportsChild allow c = true)
    (eq : ∀ s, allow s = true → σ s = τ s) :
    eg.evalStoredChild call bind σ c = eg.evalStoredChild call bind τ c := by
  induction c generalizing allow σ τ with
  | slot s => exact eq s ok
  | appId a =>
    simp only [supportsChild, Bool.and_eq_true, List.all_eq_true] at ok
    exact congrArg (call a.id) (List.map_congr_left (fun s hs => eq _ (ok.2 s hs)))
  | bind s body ih =>
    simp only [evalStoredChild]
    apply congrArg bind
    funext x
    apply ih _ _ _ ok
    intro t ht
    simp only [Bool.or_eq_true, beq_iff_eq] at ht
    by_cases h : t = s
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte, eq t (ht.resolve_left h)]

@[expose] def evalStoredCase {V : Type} (eg : SlottedEGraph)
    (node : KernelOp → List V → V) (call : Nat → List V → V)
    (bind : (V → V) → V) (σ : SlotId → V) (r : SlottedENode × SlotMap) : V :=
  node r.1.op (r.1.kids.map (eg.evalStoredChild call bind (fun s => σ (r.2.applyD s))))

/-- Check *all* stored cases through their own ambient maps. Refuse a
vacuous witness from an empty bucket or a malformed parent. -/
@[expose] def checkSlotIndependence (eg : SlottedEGraph) (cid : Nat)
    (cls : SlottedEClass) (keep : List SlotId) : Bool :=
  (eg.uf[cid]?.map (·.id) == some cid) && decide (cls.nodes ≠ []) &&
    cls.nodes.all fun r =>
      r.2.isPartialInjection &&
        r.1.kids.all (eg.supportsChild (fun s => slotMem s r.2.dom && slotMem (r.2.applyD s) keep))

/-- Largest union of complete orbits contained in the requested support
(Schneider et al. §3.5, step 1). -/
@[expose] def orbitInterior (cls : SlottedEClass) (keep : List SlotId) : List SlotId :=
  let group := symmetryGroup cls
  cls.slots.filter fun s => group.all fun g => slotMem (g.applyD s) keep

@[expose] def orbitInteriorFast (cls : SlottedEClass) (keep : List SlotId) : List SlotId :=
  let inside := slotTest keep
  let actions := (symmetryGroup cls).map SlotMap.action
  cls.slots.filter fun s => actions.all fun act => inside (act s)

@[csimp] theorem orbitInterior_csimp : orbitInterior = orbitInteriorFast := by
  funext cls keep
  simp only [orbitInterior, orbitInteriorFast, List.all_map, Function.comp_def,
    slotTest_eq, SlotMap.action_eq]

theorem mem_orbitInterior (cls : SlottedEClass) (keep : List SlotId) (s : SlotId) :
    s ∈ orbitInterior cls keep ↔ s ∈ cls.slots ∧ ∀ f, GeneratedSymmetry cls f → f s ∈ keep := by
  simp only [orbitInterior, List.mem_filter, List.all_eq_true, slotMem_iff]
  constructor
  · rintro ⟨hs, h⟩
    refine ⟨hs, fun f hf => ?_⟩
    have h' := h _ ((mem_symmetryGroup_iff cls _).mpr ⟨f, hf, rfl⟩)
    rwa [applyD_tabulate _ _ hs] at h'
  · rintro ⟨hs, h⟩
    refine ⟨hs, fun g hg => ?_⟩
    obtain ⟨f, hf, rfl⟩ := (mem_symmetryGroup_iff cls g).mp hg
    rw [applyD_tabulate _ _ hs]
    exact h f hf

@[expose] def certifiedSlots (eg : SlottedEGraph) (cid : Nat)
    (cls : SlottedEClass) (keep : List SlotId) : List SlotId :=
  if slotSubset cls.slots keep then cls.slots else
  let candidate := orbitInterior cls keep
  if eg.checkSlotIndependence cid cls candidate then candidate else cls.slots

/-- Restrict the generators by their action, completing any implicit fixed
points. The final check guards even externally supplied malformed tables. -/
@[expose] def shrinkClassSlots (eg : SlottedEGraph) (cid : Nat) (keptSlots : List SlotId) :
    SlottedEGraph :=
  match eg.classes[cid]? with
  | none => eg
  | some cls =>
    let shrunk := eg.certifiedSlots cid cls keptSlots
    let cls' : SlottedEClass :=
      { cls with
        slots := shrunk
        symmetries := (cls.symmetries.filter (validGenerator cls.slots) |>.map
          (fun m => m.withAction (tabulate shrunk))).filter
          (fun m => m.isBijectionBetween shrunk shrunk) }
    let classes' := eg.classes.setIfInBounds cid cls'
    let result : (uf : Array AppliedId) × ShapeIndex uf eg.hashcons :=
      match eg.uf[cid]? with
      | some p =>
        if p.id == cid then
          let a : AppliedId := ⟨cid, SlotMap.idOn shrunk⟩
          ⟨eg.uf.setIfInBounds cid a, eg.index.setParent cid a⟩
        else ⟨eg.uf, eg.index⟩
      | none => ⟨eg.uf, eg.index⟩
    { uf := result.1, classes := classes', hashcons := eg.hashcons, index := result.2 }

/-- Shrink a single redundant slot and its entire symmetry orbit, or keep
the original support when a stored case depends on any member. -/
@[expose] def shrinkRedundantSlot (eg : SlottedEGraph) (cid : Nat) (s : SlotId) : SlottedEGraph :=
  eg.shrinkClassSlots cid (slotErase s (eg.classSlots cid))

theorem shrink_symmetries (eg : SlottedEGraph) (cid : Nat) (keep : List SlotId)
    (cls : SlottedEClass) (h : (eg.shrinkClassSlots cid keep).classes[cid]? = some cls)
    (m : SlotMap) (hm : m ∈ cls.symmetries) (old : SlottedEClass)
    (ho : eg.classes[cid]? = some old) :
    m.isBijectionBetween cls.slots cls.slots = true := by
  obtain ⟨hi, _⟩ := Array.getElem?_eq_some_iff.mp ho
  simp only [shrinkClassSlots, ho, Array.getElem?_setIfInBounds_self_of_lt hi, Option.some.injEq] at h
  subst cls
  exact (List.mem_filter.mp hm).2

theorem classSlots_shrink (eg : SlottedEGraph) (cid : Nat) (keep : List SlotId)
    (cls : SlottedEClass) (ho : eg.classes[cid]? = some cls) :
    (eg.shrinkClassSlots cid keep).classSlots cid = eg.certifiedSlots cid cls keep := by
  obtain ⟨hi, _⟩ := Array.getElem?_eq_some_iff.mp ho
  simp only [classSlots, shrinkClassSlots, ho, Array.getElem?_setIfInBounds_self_of_lt hi]

theorem shrink_orbit_closed (eg : SlottedEGraph) (cid : Nat) (keep : List SlotId)
    (cls : SlottedEClass) (ho : eg.classes[cid]? = some cls)
    {f : SlotId → SlotId} (hf : GeneratedSymmetry cls f) {s} (hs : s ∈ cls.slots) :
    s ∈ (eg.shrinkClassSlots cid keep).classSlots cid ↔
      f s ∈ (eg.shrinkClassSlots cid keep).classSlots cid := by
  rw [classSlots_shrink eg cid keep cls ho]
  have hfs := hf.mapsTo hs
  unfold certifiedSlots
  split
  · exact iff_of_true hs hfs
  dsimp only
  split
  · rw [mem_orbitInterior, mem_orbitInterior]
    constructor
    · exact fun h => ⟨hfs, fun g hg => h.2 _ (hg.comp hf)⟩
    · obtain ⟨i, hi, inv⟩ := hf.inverse
      intro h
      refine ⟨hs, fun g hg => ?_⟩
      have t := h.2 _ (hg.comp hi)
      simpa only [Function.comp_apply, inv s hs] using t
  · exact iff_of_true hs hfs

/-- The endpoint bridge for a proper contraction. Every stored case
factors through the surviving coordinates under *any* interpretation. -/
theorem shrinkClassSlots_sound {V : Type} (eg : SlottedEGraph) (cid : Nat)
    (keep : List SlotId) (cls : SlottedEClass) (ho : eg.classes[cid]? = some cls)
    (proper : (eg.shrinkClassSlots cid keep).classSlots cid ≠ cls.slots)
    (node : KernelOp → List V → V) (call : Nat → List V → V) (bind : (V → V) → V)
    (σ τ : SlotId → V)
    (agree : ∀ s ∈ (eg.shrinkClassSlots cid keep).classSlots cid, σ s = τ s) :
    cls.nodes ≠ [] ∧ ∀ r ∈ cls.nodes,
      eg.evalStoredCase node call bind σ r = eg.evalStoredCase node call bind τ r := by
  rw [classSlots_shrink eg cid keep cls ho] at proper agree
  unfold certifiedSlots at proper agree
  split at proper
  · exact (proper rfl).elim
  next h =>
    simp only [h] at agree
    dsimp only at proper
    split at proper
    next hok =>
      simp only [hok, ↓reduceIte] at agree
      simp only [checkSlotIndependence, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
      refine ⟨hok.1.2, fun r hr => ?_⟩
      apply congrArg (node r.1.op)
      apply List.map_congr_left
      intro c hc
      exact supportsChild_sound eg call bind c _ _ _ ((hok.2 r hr).2 c hc)
        (fun s hs => by
          simp only [Bool.and_eq_true, slotMem_iff] at hs
          exact agree _ hs.2)
    · exact (proper rfl).elim

/-- Check equivalence of two applied ids at the same live leader modulo
the entire generated group (Schneider et al. Definition 6). -/
@[expose] def equivAppliedId (eg : SlottedEGraph) (a b : AppliedId) : Bool :=
  let la := eg.find a
  let lb := eg.find b
  la.id == lb.id &&
    match eg.classes[la.id]? with
    | none => false
    | some cls =>
      cls.slots.all (fun s => la.map.applyD s == lb.map.applyD s) ||
      (symmetryGroup cls).any (fun sym =>
        cls.slots.all (fun s => la.map.applyD (sym.applyD s) == lb.map.applyD s))

/-- The Boolean check accepts exactly the pairs separated by a finite
word of checked symmetries on the common leader's support. -/
theorem equivAppliedId_iff (eg : SlottedEGraph) (a b : AppliedId) :
    eg.equivAppliedId a b = true ↔
    (eg.find a).id = (eg.find b).id ∧
    ∃ cls, eg.classes[(eg.find a).id]? = some cls ∧
    ∃ f, GeneratedSymmetry cls f ∧
      ∀ s ∈ cls.slots, (eg.find a).map.applyD (f s) = (eg.find b).map.applyD s := by
  simp only [equivAppliedId, Bool.and_eq_true, beq_iff_eq]
  apply and_congr_right
  intro _
  cases eg.classes[(eg.find a).id]? with
  | none => simp
  | some cls =>
    simp only [Option.some.injEq, exists_eq_left', Bool.or_eq_true, List.all_eq_true,
      beq_iff_eq, List.any_eq_true, mem_symmetryGroup_iff]
    constructor
    · rintro (he | ⟨_, ⟨f, hf, rfl⟩, he⟩)
      · exact ⟨id, .identity, he⟩
      · exact ⟨f, hf, fun s hs => by simpa only [applyD_tabulate _ _ hs] using he s hs⟩
    · rintro ⟨f, hf, he⟩
      exact .inr ⟨_, ⟨f, hf, rfl⟩, fun s hs => by rw [applyD_tabulate _ _ hs, he s hs]⟩

@[expose] def equivAppliedIdFast (eg : SlottedEGraph) (a b : AppliedId) : Bool :=
  let la := eg.find a
  let lb := eg.find b
  la.id == lb.id &&
    match eg.classes[la.id]? with
    | none => false
    | some cls =>
      let f := la.map.action
      let g := lb.map.action
      cls.slots.all (fun s => f s == g s) ||
      (symmetryGroup cls).any (fun sym =>
        let permute := sym.action
        cls.slots.all (fun s => f (permute s) == g s))

@[csimp] theorem equivAppliedId_csimp : equivAppliedId = equivAppliedIdFast := by
  funext eg a b
  simp only [equivAppliedIdFast, equivAppliedId, SlotMap.action_eq]

/-- The check preserves every interpretation of the found class that
depends only on its active slots and respects the recorded symmetries. -/
theorem equivAppliedId_sound (eg : SlottedEGraph) (a b : AppliedId)
    (hab : eg.equivAppliedId a b = true)
    (cls : SlottedEClass) (hc : eg.classes[(eg.find a).id]? = some cls)
    {X Y : Type} (denote : (SlotId → X) → Y)
    (support : ∀ σ τ, (∀ s ∈ cls.slots, σ s = τ s) → denote σ = denote τ)
    (sc : ∀ m ∈ cls.symmetries, validGenerator cls.slots m = true →
      ∀ σ, denote (σ ∘ m.applyD) = denote σ)
    (σ : SlotId → X) :
    denote (σ ∘ (eg.find a).map.applyD) = denote (σ ∘ (eg.find b).map.applyD) := by
  obtain ⟨_, cls', hc', f, hf, h⟩ := (equivAppliedId_iff eg a b).mp hab
  cases Option.some.inj (hc.symm.trans hc')
  exact (hf.invariant denote support sc _).symm.trans
    (support _ _ fun s hs => congrArg σ (h s hs))

theorem equivAppliedId_symm (eg : SlottedEGraph) (a b : AppliedId)
    (hab : eg.equivAppliedId a b = true) : eg.equivAppliedId b a = true := by
  obtain ⟨hid, cls, hc, f, hf, h⟩ := (equivAppliedId_iff eg a b).mp hab
  obtain ⟨g, hg, hinv⟩ := hf.permutation
  refine (equivAppliedId_iff eg b a).mpr ⟨hid.symm, cls, hid ▸ hc, g, hg, fun s hs => ?_⟩
  rw [← h _ (hg.mapsTo hs), (hinv _ hs).2]

theorem equivAppliedId_trans (eg : SlottedEGraph) (a b c : AppliedId)
    (hab : eg.equivAppliedId a b = true) (hbc : eg.equivAppliedId b c = true) :
    eg.equivAppliedId a c = true := by
  obtain ⟨hid, cls, hc, f, hf, h⟩ := (equivAppliedId_iff eg a b).mp hab
  obtain ⟨hid', cls', hc', g, hg, h'⟩ := (equivAppliedId_iff eg b c).mp hbc
  rw [← hid, hc] at hc'
  cases hc'
  refine (equivAppliedId_iff eg a c).mpr ⟨hid.trans hid', cls, hc, _, hf.comp hg, fun s hs => ?_⟩
  exact (h _ (hg.mapsTo hs)).trans (h' _ hs)

theorem equivAppliedId_refl (eg : SlottedEGraph) (a : AppliedId)
    (live : eg.classes[(eg.find a).id]?.isSome = true) : eg.equivAppliedId a a = true := by
  obtain ⟨cls, hc⟩ := Option.isSome_iff_exists.mp live
  exact (equivAppliedId_iff eg a a).mpr ⟨rfl, cls, hc, id, .identity, fun _ _ => rfl⟩

/-- Neither transposition alone realizes the directed 3-cycle. -/
theorem two_swaps_generate_cycle :
    let a : AppliedId := ⟨0, SlotMap.idOn [0, 1, 2]⟩
    let b : AppliedId := ⟨0, ⟨[(0, 1), (1, 2), (2, 0)]⟩⟩
    let eg : SlottedEGraph := ⟨#[a], #[⟨[0, 1, 2], [], [SlotMap.swap 0 1, SlotMap.swap 1 2]⟩], []⟩
    eg.equivAppliedId a b = true ∧ eg.equivAppliedId b a = true := by
  decide +kernel

/-- Pull an allowed caller support back to the active formal slots.
Retain duplicates and input order even when the map is not injective. -/
@[expose] def keepSlots (slots : List SlotId) (m : SlotMap) (allowed : List SlotId) :
    List SlotId :=
  slots.filter fun s => slotMem (m.applyD s) allowed

@[expose] def keepSlotsFast (slots : List SlotId) (m : SlotMap) (allowed : List SlotId) :
    List SlotId :=
  let keep := slotTest allowed
  let act := m.action
  slots.filter fun s => keep (act s)

@[csimp] theorem keepSlots_csimp : keepSlots = keepSlotsFast := by
  funext slots m allowed
  simp only [keepSlots, keepSlotsFast, slotTest_eq, SlotMap.action_eq]

-- Use the ordinary eliminator for the two class lookups. The sparse
-- matcher brings the bitset implementation into this executable operation.
set_option backward.match.sparseCases false in
/-- **Slotted Union (`unionApplied`, Schneider et al. §3.5 Steps 1–3):**
1. Shrinks redundant slots not in `im(find a) ∩ im(find b)`;
2. Records a slot symmetry generator if `leader(a) = leader(b)`;
3. Otherwise merges `leader(b)` into `leader(a)` via `U[b] := (m_b⁻¹ ∘ m_a) * a`! -/
@[expose] def unionApplied (eg : SlottedEGraph) (a b : AppliedId) : SlottedEGraph :=
  let la0 := eg.find a
  let lb0 := eg.find b
  let callerA := eg.callerSlots a
  let callerB := eg.callerSlots b
  let commonCaller := slotInter callerA callerB
  let keepA := keepSlots (eg.classSlots la0.id) la0.map commonCaller
  let keepB := keepSlots (eg.classSlots lb0.id) lb0.map commonCaller
  let eg1 := (eg.shrinkClassSlots la0.id keepA).shrinkClassSlots lb0.id keepB
  let la := eg1.find a
  let lb := eg1.find b
  -- A failed independence check can leave unequal supports. Do not let
  -- identity fallback manufacture a bridge, even on coincident slot names.
  if !(eg.validInvocation a && eg.validInvocation b &&
       eg1.validInvocation la && eg1.validInvocation lb &&
       slotSubset la.map.im lb.map.im && slotSubset lb.map.im la.map.im) then eg
  else if la.id == lb.id then
    match eg1.classes[la.id]? with
    | none => eg
    | some cls =>
      let sym := (la.map.inv.comp lb.map).restrict cls.slots
      if sym.isBijectionBetween cls.slots cls.slots then
        { eg1 with classes := eg1.classes.setIfInBounds la.id { cls with symmetries := sym :: cls.symmetries } }
      else eg
  else
    match eg1.classes[la.id]?, eg1.classes[lb.id]? with
    | some left, some right =>
      let bridge := (lb.map.inv.comp la.map).restrict left.slots
      if bridge.isBijectionBetween left.slots right.slots then
        let moved := right.symmetries.filterMap fun m =>
          let transported := (bridge.inv.comp (m.comp bridge)).restrict left.slots
          if transported.isBijectionBetween left.slots left.slots &&
             !left.symmetries.contains transported then some transported else none
        -- Later contractions must check both classes' stored cases.
        let cases := right.nodes.map fun r => (r.1, (bridge.inv.comp r.2).restrict r.2.dom)
        let classes := eg1.classes.setIfInBounds la.id
          { left with nodes := left.nodes ++ cases, symmetries := left.symmetries ++ moved }
        let parent : AppliedId := ⟨la.id, bridge⟩
        { uf := eg1.uf.setIfInBounds lb.id parent, classes,
          hashcons := eg1.hashcons, index := eg1.index.setParent lb.id parent }
      else eg
    | none, _ | some _, none => eg

/-- A symmetry acquired by a child after insertion is inherited on a
hashcons hit. Replaying either ordering must preserve the same parent. -/
theorem shape_hit_inherits_late_swap :
    let a : AppliedId := ⟨0, ⟨[(0, 10), (1, 20)]⟩⟩
    let b : AppliedId := ⟨0, ⟨[(0, 20), (1, 10)]⟩⟩
    let leader : AppliedId := ⟨1, ⟨[(7, 20), (9, 10)]⟩⟩
    let eg : SlottedEGraph := ⟨#[⟨0, SlotMap.idOn [0,1]⟩, ⟨1, SlotMap.idOn [7,9]⟩],
      #[⟨[0,1], [], []⟩, ⟨[7,9], [], []⟩], []⟩
    let wrap := fun c => SlottedENode.mk (.Shift .upNeg) [.appId c]
    let (p, eg₁) := eg.addENode (wrap a)
    let eg₂ := (eg₁.unionApplied leader p).unionApplied a b
    let (q, eg₃) := eg₂.addENode (wrap b)
    let (r, eg₄) := eg₃.addENode (wrap a)
    eg₂.equivAppliedId p q = false ∧ eg₃.equivAppliedId p q = true ∧
    eg₄.equivAppliedId q r = true ∧ q.id = 1 ∧ eg₄.classes.size = 3 := by decide +kernel

end SlottedEGraph

/-! ### Typed raw occurrence vectors (Wu–Sullivan, Definitions 2–5)

A port has one homogeneous element schema. The list of binder types gives
the nesting of unary binders above each atom in the named representation.
The caller and each class use separate type environments. -/

open Aurora.Rewrite.Presheaf (PortKind)

structure PortTyping where
  caller : SlotId → Nat
  formal : Nat → SlotId → Nat
  output : Nat → Nat

@[expose] def PortTyping.uniform (ty : Nat) : PortTyping :=
  ⟨fun _ => ty, fun _ _ => ty, fun _ => ty⟩

@[expose] def PortTyping.push (τ : PortTyping) (s : SlotId) (ty : Nat) : PortTyping :=
  { τ with caller := fun x => if x = s then ty else τ.caller x }

/-- No associative flattening is licensed here. Set contraction must keep
every positive cardinality below a permitted cardinality legal. -/
structure FlexPort where
  op : KernelOp
  kind : PortKind
  element : Nat
  binders : List Nat
  admit : Nat → Bool
  contracts : kind = .set → ∀ n, admit n = true → ∀ j, 0 < j → j ≤ n → admit j = true

@[expose] def FlexPort.seq (op : KernelOp) (ty : Nat) (arity : Nat → Bool)
    (binders : List Nat := []) : FlexPort :=
  ⟨op, .seq, ty, binders, arity, by intro h; cases h⟩

@[expose] def FlexPort.bag (op : KernelOp) (ty : Nat) (arity : Nat → Bool) : FlexPort :=
  ⟨op, .bag, ty, [], arity, by intro h; cases h⟩

@[expose] def FlexPort.set (op : KernelOp) (ty : Nat) (allowEmpty : Bool := false) : FlexPort :=
  ⟨op, .set, ty, [], fun n => allowEmpty || decide (0 < n), by
    intro _ _ _ j hj _
    simp [hj]⟩

/-- The kernel profile admits commutation on all binary primitives except
subtraction, and idempotence only on bitwise AND. -/
@[expose] def portLaw (op : KernelOp) : PortKind → Bool
  | .seq => true
  | .bag => op == .Prim64 (.bin .add) || op == .Prim64 (.bin .mul) ||
      op == .Prim64 (.bin .bitXor) || op == .Prim64 (.bin .bitAnd)
  | .set => op == .Prim64 (.bin .bitAnd)

namespace SlottedEGraph

/-- Named form of a typed slot embedding. In addition to covering the
interface, the raw map must not retain any stale formal coordinates. -/
@[expose] def TypedInvocation (eg : SlottedEGraph) (ctx : List SlotId)
    (τ : PortTyping) (ty : Nat) (a : AppliedId) : Prop :=
  (∃ c, eg.classes[a.id]? = some c) ∧ τ.output a.id = ty ∧
  (∀ s ∈ a.map.dom, s ∈ eg.classSlots a.id) ∧
  (∀ s ∈ eg.classSlots a.id, a.map.lookup? s = some (a.map.applyD s) ∧
    a.map.applyD s ∈ ctx ∧ τ.caller (a.map.applyD s) = τ.formal a.id s) ∧
  ∀ s ∈ eg.classSlots a.id, ∀ t ∈ eg.classSlots a.id, a.map.applyD s = a.map.applyD t → s = t

@[expose] def checkPortInvocation (eg : SlottedEGraph) (ctx : List SlotId)
    (τ : PortTyping) (ty : Nat) (a : AppliedId) : Bool :=
  eg.currentInvocation a && τ.output a.id == ty &&
    (eg.classSlots a.id).all fun s =>
      slotMem (a.map.applyD s) ctx && τ.caller (a.map.applyD s) == τ.formal a.id s

theorem checkPortInvocation_sound (eg : SlottedEGraph) (ctx : List SlotId)
    (τ : PortTyping) (ty : Nat) (a : AppliedId)
    (h : eg.checkPortInvocation ctx τ ty a = true) : eg.TypedInvocation ctx τ ty a := by
  simp only [checkPortInvocation, currentInvocation, validInvocation, slotSubset, Bool.and_eq_true,
    beq_iff_eq, Option.isSome_iff_exists, List.all_eq_true, slotMem_iff] at h
  obtain ⟨⟨⟨⟨⟨existsClass, inj⟩, covers⟩, dom⟩, out⟩, good⟩ := h
  have lookup (s) (hs : s ∈ eg.classSlots a.id) :
      a.map.lookup? s = some (a.map.applyD s) := by
    obtain ⟨v, hv⟩ := covers s hs
    rw [SlotMap.applyD, hv]
    rfl
  refine ⟨existsClass, out, dom, fun s hs => ⟨lookup s hs, good s hs⟩, ?_⟩
  intro s hs t ht eq
  have left := a.map.lookup?_inv_of_partialInj s _ inj (lookup s hs)
  have right := a.map.lookup?_inv_of_partialInj t _ inj (lookup t ht)
  rw [eq] at left
  exact Option.some.inj (left.symm.trans right)

end SlottedEGraph

/-- The atom must be well typed at both the recorded interface and the
current leader. Leaderization may contract, but cannot add, caller support. -/
@[expose] def PortChildTyped (eg : SlottedEGraph) (ty : Nat) :
    List SlotId → PortTyping → List Nat → ENodeChild → Prop
  | ctx, τ, [], .slot s => s ∈ ctx ∧ τ.caller s = ty
  | ctx, τ, [], .appId a =>
    eg.TypedInvocation ctx τ ty a ∧ eg.TypedInvocation ctx τ ty (eg.find a) ∧
    (∀ s ∈ eg.callerSlots a, s ∈ a.map.im)
  | ctx, τ, b :: bs, .bind s body =>
    s ∉ ctx ∧ PortChildTyped eg ty (s :: ctx) (τ.push s b) bs body
  | _, _, [], .bind .. => False
  | _, _, _ :: _, .appId _ => False
  | _, _, _ :: _, .slot _ => False

@[expose] def checkPortChild (eg : SlottedEGraph) (ty : Nat) :
    List SlotId → PortTyping → List Nat → ENodeChild → Bool
  | ctx, τ, [], .slot s => slotMem s ctx && τ.caller s == ty
  | ctx, τ, [], .appId a =>
    eg.checkPortInvocation ctx τ ty a && eg.checkPortInvocation ctx τ ty (eg.find a) &&
    slotSubset (eg.callerSlots a) a.map.im
  | ctx, τ, b :: bs, .bind s body =>
    !slotMem s ctx && checkPortChild eg ty (s :: ctx) (τ.push s b) bs body
  | _, _, [], .bind .. => false
  | _, _, _ :: _, .appId _ => false
  | _, _, _ :: _, .slot _ => false

theorem checkPortChild_sound (eg : SlottedEGraph) (ty : Nat) (ctx : List SlotId)
    (τ : PortTyping) (bs : List Nat) (c : ENodeChild)
    (h : checkPortChild eg ty ctx τ bs c = true) : PortChildTyped eg ty ctx τ bs c := by
  induction c generalizing ctx τ bs with
  | slot s =>
    cases bs <;> simp [checkPortChild, slotMem_iff, PortChildTyped] at h ⊢
    exact h
  | appId a =>
    cases bs <;> simp only [checkPortChild, PortChildTyped, Bool.false_eq_true,
      Bool.and_eq_true, slotSubset, List.all_eq_true, slotMem_iff] at h ⊢
    exact ⟨eg.checkPortInvocation_sound _ _ _ _ h.1.1,
      eg.checkPortInvocation_sound _ _ _ _ h.1.2, h.2⟩
  | bind s body ih =>
    cases bs with
    | nil => cases h
    | cons b bs =>
      simp only [checkPortChild, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact ⟨fun mem => Bool.false_ne_true (h.1.symm.trans ((slotMem_iff _ _).mpr mem)),
        ih _ _ _ h.2⟩

/-- Validate raw occurrences before the sibling quotient. In particular,
the arity predicate sees duplicate set members. No sort or dedup takes
place in this pass (Wu–Sullivan §3.2). -/
@[expose] def checkFlexiblePort (eg : SlottedEGraph) (ctx : List SlotId)
    (τ : PortTyping) (p : FlexPort) (kids : List ENodeChild) : Bool :=
  slotNodup ctx && portLaw p.op p.kind && p.admit kids.length &&
    kids.all (checkPortChild eg p.element ctx τ p.binders)

theorem checkFlexiblePort_sound (eg : SlottedEGraph) (ctx : List SlotId)
    (τ : PortTyping) (p : FlexPort) (kids : List ENodeChild)
    (h : checkFlexiblePort eg ctx τ p kids = true) :
    slotNodup ctx = true ∧ portLaw p.op p.kind = true ∧ p.admit kids.length = true ∧
    (p.kind = .set → ∀ j, 0 < j → j ≤ kids.length → p.admit j = true) ∧
    ∀ c ∈ kids, PortChildTyped eg p.element ctx τ p.binders c := by
  simp only [checkFlexiblePort, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨nd, law⟩, arity⟩, all⟩ := h
  exact ⟨nd, law, arity, fun hk => p.contracts hk _ arity,
    fun c hc => checkPortChild_sound _ _ _ _ _ c (all c hc)⟩

theorem flexible_port_regressions :
    let eg : SlottedEGraph := ⟨#[⟨0, SlotMap.idOn [2]⟩], #[⟨[2], [], []⟩], []⟩
    let τ : PortTyping := ⟨fun _ => 64, fun _ _ => 8, fun _ => 64⟩
    let a : ENodeChild := .appId ⟨0, ⟨[(2, 7)]⟩⟩
    let stale : ENodeChild := .appId ⟨0, ⟨[(2, 7), (3, 8)]⟩⟩
    let cut := FlexPort.seq (.Cut .pos) 64 (· == 1) [8]
    let bag := FlexPort.bag (.Prim64 (.bin .add)) 64 (· == 2)
    let set := FlexPort.set (.Prim64 (.bin .bitAnd)) 64
    checkFlexiblePort eg [] τ cut [.bind 7 a] = true ∧
    checkFlexiblePort eg [7] τ cut [.bind 7 a] = false ∧
    checkFlexiblePort eg [7] τ bag [a, a] = false ∧
    checkFlexiblePort eg [7] (.uniform 64) bag [a, a] = true ∧
    checkFlexiblePort eg [7] (.uniform 64) bag [a] = false ∧
    checkFlexiblePort eg [7,8] (.uniform 64) set [a, stale] = false ∧
    checkFlexiblePort eg [7] (.uniform 64) set [a, a, .slot 7] = true := by
  decide +kernel

/-! ### 2.1 In-Lookup Binder $\alpha$-Invariance (`bind s₁ (swap s₁ s₂ · c) ≡ bind s₂ c`) & Slot-Shrinking Theorems -/

/-- Helper building a unary binder `SlottedENode` `op(bind s child)`. -/
@[expose] def mkUnaryBindENode (op : KernelOp) (s : SlotId) (child : ENodeChild) : SlottedENode :=
  { op := op, kids := [.bind s child] }

private theorem canonSlotRef_swap_bound (s₁ s₂ u : SlotId) (st : SlottedEGraph.ShapeState)
    (fresh : u ≠ s₂ → u ≠ s₁) :
    SlottedEGraph.canonSlotRef [(s₁, 0)] st ((SlotMap.swap s₁ s₂).applyD u) =
      SlottedEGraph.canonSlotRef [(s₂, 0)] st u := by
  by_cases hu : u = s₂
  · subst u
    rw [SlotMap.swap_applyD_right]
    simp [SlottedEGraph.canonSlotRef, SlottedEGraph.lookupPair?]
  · rw [SlotMap.swap_applyD_other s₁ s₂ u (fresh hu) hu]
    simp [SlottedEGraph.canonSlotRef, SlottedEGraph.lookupPair?, Ne.symm hu, Ne.symm (fresh hu)]

/-- **In-Lookup Binder $\alpha$-Quotient Theorem on `Bind slot eclass` (`bind_alpha_rename_lookup_eq`):**
For any e-class `cid` in `eg`, any caller map `m`, any operator `op`, and any fresh bound slot `s₁`
not colliding with `c`'s other free caller slots after following all parent edges,
`bind s₁ ((s₁ ↔ s₂) * (m * cid))` and `bind s₂ (m * cid)` decompose to the **EXACT SAME canonical
shape and outer `SlotMap`**, and return the **EXACT SAME `AppliedId` in `lookupENode?`**! -/
theorem bind_alpha_rename_lookup_eq (eg : SlottedEGraph) (op : KernelOp)
    (cid : Nat) (m : SlotMap) (s₁ s₂ : SlotId)
    (hFresh : ∀ s ∈ eg.callerSlots ⟨cid, m⟩, s ≠ s₂ → s ≠ s₁) :
    let c : ENodeChild := .appId { id := cid, map := m }
    let cRenamed : ENodeChild := applyRawMapChild (SlotMap.swap s₁ s₂) c
    eg.computeShape (mkUnaryBindENode op s₁ cRenamed) =
      eg.computeShape (mkUnaryBindENode op s₂ c) ∧
    eg.lookupENode? (mkUnaryBindENode op s₁ cRenamed) =
      eg.lookupENode? (mkUnaryBindENode op s₂ c) := by
  intro c cRenamed
  suffices hShape :
      eg.computeShape (mkUnaryBindENode op s₁ cRenamed) =
        eg.computeShape (mkUnaryBindENode op s₂ c) by
    refine ⟨hShape, ?_⟩
    unfold SlottedEGraph.lookupENode?
    rw [hShape]
  unfold SlottedEGraph.computeShape
  apply congrArg eg.minimizeShape
  dsimp only [SlottedEGraph.numberShape, mkUnaryBindENode, SlottedEGraph.shapeKids,
    SlottedEGraph.shapeChild, SlottedEGraph.shapeApplied, c, cRenamed, applyRawMapChild]
  obtain ⟨hId, hMap⟩ := eg.find_rename ⟨cid, m⟩ (SlotMap.swap s₁ s₂)
  rw [hId]
  have hFold :
      ∀ (slots : List SlotId)
        (hSub : ∀ cs ∈ slots, cs ∈ eg.classSlots (eg.find ⟨cid, m⟩).id)
        (acc : List (SlotId × SlotId)) (st : SlottedEGraph.ShapeState),
        slots.foldl
          (fun (a, curSt) cs =>
            let callerSlot := (eg.find (renameApplied (SlotMap.swap s₁ s₂) { id := cid, map := m })).map.applyD cs
            let (cRef, nextSt) := SlottedEGraph.canonSlotRef [(s₁, 0)] curSt callerSlot
            (a ++ [(cs, cRef)], nextSt))
          (acc, st) =
        slots.foldl
          (fun (a, curSt) cs =>
            let callerSlot := (eg.find { id := cid, map := m }).map.applyD cs
            let (cRef, nextSt) := SlottedEGraph.canonSlotRef [(s₂, 0)] curSt callerSlot
            (a ++ [(cs, cRef)], nextSt))
          (acc, st) := by
    intro slots
    induction slots with
    | nil => intros; rfl
    | cons cs tl ih =>
      intro hSub acc st
      have hMem : cs ∈ eg.classSlots (eg.find ⟨cid, m⟩).id := hSub cs (.head _)
      dsimp only [List.foldl]
      rw [hMap cs hMem]
      have fresh := hFresh _ (List.mem_map_of_mem (f := (eg.find ⟨cid, m⟩).map.applyD) hMem)
      rw [canonSlotRef_swap_bound s₁ s₂ _ st fresh]
      exact ih (fun x hx => hSub x (.tail _ hx)) _ _
  rw [hFold (eg.classSlots (eg.find ⟨cid, m⟩).id) (fun _ h => h) [] { nextCanon := 1, freePairs := [] }]

/-- **Concrete E-Graph Sharing, Union Symmetry/Merge, & Redundant-Slot Shrinking Theorem
(`shrunk_slot_find_invariant`):**
1. Adding `bind $10 ([$0 ↦ $10, $1 ↦ $99] * c)` and `bind $20 ([$0 ↦ $20, $1 ↦ $99] * c)` into a
   `SlottedEGraph` hits the **same e-class ID** in `1` class allocation (`0` duplicate binder nodes!),
   whereas capturing `bind $99 ([$0 ↦ $99, $1 ↦ $99] * c)` gets a **distinct** shape & e-class ID!
2. Shrinking the active operand of the sum is refused, so changing it still changes the leader;
3. Merging two distinct e-classes via `unionApplied` establishes `equivAppliedId = true`! -/
theorem shrunk_slot_find_invariant :
    let addOp : KernelOp := .Prim64 (.bin .add)
    let mulOp : KernelOp := .Prim64 (.bin .mul)
    let lamOp : KernelOp := .Shift .upNeg
    let (cAdd, eg1) := SlottedEGraph.empty.addENode
      { op := addOp, kids := [.slot 10, .slot 99] }
    let (b1, eg2) := eg1.addENode
      (mkUnaryBindENode lamOp 10 (.appId { id := cAdd.id, map := ⟨[(0, 10), (1, 99)]⟩ }))
    let (b2, eg3) := eg2.addENode
      (mkUnaryBindENode lamOp 20 (.appId { id := cAdd.id, map := ⟨[(0, 20), (1, 99)]⟩ }))
    let (bCap, eg4) := eg3.addENode
      (mkUnaryBindENode lamOp 99 (.appId { id := cAdd.id, map := ⟨[(0, 99), (1, 99)]⟩ }))
    let (cMul, eg5) := eg4.addENode
      { op := mulOp, kids := [.slot 10, .slot 99] }
    let egMerged := eg5.unionApplied cAdd cMul
    let egShrunk := eg3.shrinkRedundantSlot cAdd.id 1
    b1.id = b2.id ∧
    b1.map = b2.map ∧
    b1.id ≠ bCap.id ∧
    egMerged.equivAppliedId cAdd cMul = true ∧
    egShrunk.classSlots cAdd.id = [0, 1] ∧
    egShrunk.find { id := cAdd.id, map := ⟨[(0, 5), (1, 7)]⟩ } ≠
      egShrunk.find { id := cAdd.id, map := ⟨[(0, 5), (1, 42)]⟩ } :=
  by decide +kernel

/-! ## 3. `SlottedTerm` $\leftrightarrow$ `Aurora.Core.ABT.ABT` Bridge, `checkSlottedEq_sound`, & Sharpness -/

mutual
  /-- Valence-preserving slotted term language directly over `Aurora.Core.ABT.KernelOp`. -/
  inductive SlottedTerm : Type where
    | var  (s : SlotId)
    | node (op : KernelOp) (kids : List SlottedChild)

  /-- Slotted child spine with explicit named unary `bind` constructors (Schneider et al. Fig. 5). -/
  inductive SlottedChild : Type where
    | plain (body : SlottedTerm)
    | bind  (s : SlotId) (inner : SlottedChild)
end

-- The derivation handler does not support nested mutual spines.
mutual
  @[expose] def decSlottedTerm : (a b : SlottedTerm) → Decidable (a = b)
    | .var s, .var t => decidable_of_iff (s = t) (by simp)
    | .var _, .node .. | .node .., .var _ => isFalse (by intro h; cases h)
    | .node op xs, .node op' ys =>
      letI := decSlottedKids xs ys
      decidable_of_iff (op = op' ∧ xs = ys) (by simp)
  @[expose] def decSlottedChild : (a b : SlottedChild) → Decidable (a = b)
    | .plain x, .plain y =>
      letI := decSlottedTerm x y
      decidable_of_iff (x = y) (by simp)
    | .bind .., .plain _ | .plain _, .bind .. => isFalse (by intro h; cases h)
    | .bind s x, .bind t y =>
      letI := decSlottedChild x y
      decidable_of_iff (s = t ∧ x = y) (by simp)
  @[expose] def decSlottedKids : (a b : List SlottedChild) → Decidable (a = b)
    | [], [] => isTrue rfl
    | _ :: _, [] | [], _ :: _ => isFalse (by intro h; cases h)
    | x :: xs, y :: ys =>
      letI := decSlottedChild x y
      letI := decSlottedKids xs ys
      decidable_of_iff (x = y ∧ xs = ys) (by simp)
end

instance : DecidableEq SlottedTerm := decSlottedTerm
instance : DecidableEq SlottedChild := decSlottedChild

mutual
  /-- Free slots of a `SlottedTerm` (`slots($x) = {$x}`, `slots(bind $x tc) = slots(tc) \ {$x}`). -/
  @[expose] def freeSlotsTerm : SlottedTerm → List SlotId
    | .var s       => [s]
    | .node _ kids => freeSlotsKids kids

  @[expose] def freeSlotsChild : SlottedChild → List SlotId
    | .plain body   => freeSlotsTerm body
    | .bind s inner => slotErase s (freeSlotsChild inner)

  @[expose] def freeSlotsKids : List SlottedChild → List SlotId
    | []      => []
    | k :: ks => slotUnion (freeSlotsChild k) (freeSlotsKids ks)
end

mutual
  /-- All raw slot names (both free and bound) occurring in a `SlottedTerm`. -/
  @[expose] def rawSlotsTerm : SlottedTerm → List SlotId
    | .var s       => [s]
    | .node _ kids => rawSlotsKids kids

  @[expose] def rawSlotsChildTerm : SlottedChild → List SlotId
    | .plain body   => rawSlotsTerm body
    | .bind s inner => slotInsert s (rawSlotsChildTerm inner)

  @[expose] def rawSlotsKids : List SlottedChild → List SlotId
    | []      => []
    | k :: ks => slotUnion (rawSlotsChildTerm k) (rawSlotsKids ks)
end

mutual
  /-- Apply a `SlotMap` directly across a `SlottedTerm` (used for `(s₁ s₂) * tc` $\alpha$-renaming). -/
  @[expose] def mapSlotsTerm (m : SlotMap) : SlottedTerm → SlottedTerm
    | .var s        => .var (m.applyD s)
    | .node op kids => .node op (mapSlotsKids m kids)

  @[expose] def mapSlotsChild (m : SlotMap) : SlottedChild → SlottedChild
    | .plain body   => .plain (mapSlotsTerm m body)
    | .bind s inner => .bind (m.applyD s) (mapSlotsChild m inner)

  @[expose] def mapSlotsKids (m : SlotMap) : List SlottedChild → List SlottedChild
    | []      => []
    | k :: ks => mapSlotsChild m k :: mapSlotsKids m ks
end

/-- Find the de Bruijn index of `s` in binder stack `ctx` (`0` = innermost binder). -/
@[expose] def indexOfSlot? (s : SlotId) : List SlotId → Option Nat
  | []      => none
  | x :: xs => if s == x then some 0 else (indexOfSlot? s xs).map (· + 1)

mutual
  /-- Extract a `SlottedTerm` directly into a valence-typed `Aurora.Core.ABT.ABT` under `ctx`. -/
  @[expose] def slottedToAbt (ctx : List SlotId) : SlottedTerm → Option ABT
    | .var s => (indexOfSlot? s ctx).map ABT.bvar
    | .node op kids => (slottedKidsToAbt ctx op.valence kids).map (ABT.node op)

  /-- Peel `k` named `.bind` layers onto `ctx` and extract the underlying `ABT`. -/
  @[expose] def slottedChildToAbt (ctx : List SlotId) : Nat → SlottedChild → Option ABT
    | 0, .plain body       => slottedToAbt ctx body
    | k + 1, .bind s inner => slottedChildToAbt (s :: ctx) k inner
    | 0, .bind .. => none
    | _ + 1, .plain _ => none

  @[expose] def slottedKidsToAbt (ctx : List SlotId) :
      (ks : List Nat) → List SlottedChild → Option (ScopedKids ks)
    | [], [] => some .nil
    | k :: ks, c :: cs =>
      match slottedChildToAbt ctx k c, slottedKidsToAbt ctx ks cs with
      | some bAbt, some rAbt => some (.cons k bAbt rAbt)
      | none, _ => none
      | some _, none => none
    | [], _ :: _ => none
    | _ :: _, [] => none
end

mutual
  /-- Structural de Bruijn scope check `abtScopedAt depth t` (`∀ bvar idx, idx < depth`). -/
  @[expose] def abtScopedAt (depth : Nat) : ABT → Bool
    | .bvar idx     => decide (idx < depth)
    | .node _ kids  => kidsScopedAt depth kids

  @[expose] def kidsScopedAt (depth : Nat) : {ks : List Nat} → ScopedKids ks → Bool
    | _, .nil              => true
    | _, .cons k body rest => abtScopedAt (depth + k) body && kidsScopedAt depth rest
end

/-- Wrap `k` fresh `.bind` layers (`fresh`, `fresh + 1`, ...) around a `SlottedChild`. -/
@[expose] def wrapFreshBinders :
    Nat → List SlotId → Nat → (List SlotId → Nat → SlottedTerm × Nat) → SlottedChild × Nat
  | 0, ctx, fresh, mkBody =>
    let (b, fresh') := mkBody ctx fresh
    (.plain b, fresh')
  | k + 1, ctx, fresh, mkBody =>
    let s := fresh
    let (inner, fresh') := wrapFreshBinders k (s :: ctx) (fresh + 1) mkBody
    (.bind s inner, fresh')

mutual
  /-- Lift any `Aurora.Core.ABT.ABT` under open-slot context `ctx` into a `SlottedTerm`
  with fresh globally distinct binder slots `≥ fresh`. -/
  @[expose] def abtToSlotted (ctx : List SlotId) (fresh : Nat) : ABT → SlottedTerm × Nat
    | .bvar idx =>
      let s := if h : idx < ctx.length then ctx[idx] else idx
      (.var s, fresh)
    | .node op kids =>
      let (sKids, fresh') := abtKidsToSlotted ctx fresh kids
      (.node op sKids, fresh')

  @[expose] def abtKidsToSlotted (ctx : List SlotId) (fresh : Nat) :
      {ks : List Nat} → ScopedKids ks → List SlottedChild × Nat
    | _, .nil => ([], fresh)
    | _, .cons k body rest =>
      let (cHead, fresh₁) := wrapFreshBinders k ctx fresh (fun ctx' fr => abtToSlotted ctx' fr body)
      let (cTail, fresh₂) := abtKidsToSlotted ctx fresh₁ rest
      (cHead :: cTail, fresh₂)
end

private theorem indexOfSlot_nodup_getElem :
    (ctx : List SlotId) → slotNodup ctx = true →
    ∀ (idx : Nat) (h : idx < ctx.length), indexOfSlot? ctx[idx] ctx = some idx
  | [], _, _, h => False.elim (Nat.not_lt_zero _ h)
  | _ :: _, _, 0, _ => by simp [indexOfSlot?]
  | x :: xs, hNd, idx + 1, h => by
    dsimp only [slotNodup] at hNd
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hNd
    have hLt : idx < xs.length := Nat.lt_of_succ_lt_succ h
    have hMem : xs[idx] ∈ xs := List.getElem_mem hLt
    have hNe : xs[idx] ≠ x := by
      intro hEq
      rw [← hEq] at hNd
      have hTrue := (slotMem_iff xs[idx] xs).mpr hMem
      rw [hTrue] at hNd
      cases hNd.1
    have hBeq : (xs[idx] == x) = false := beq_eq_false_iff_ne.mpr hNe
    dsimp only [List.getElem_cons_succ, indexOfSlot?]
    rw [hBeq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [indexOfSlot_nodup_getElem xs hNd.2 idx hLt]
    rfl

private theorem slotMem_false_of_gt_all (s : SlotId) :
    (ctx : List SlotId) → (∀ x ∈ ctx, x < s) → slotMem s ctx = false
  | [], _ => rfl
  | x :: xs, hLt => by
    have hx : x < s := hLt x (.head _)
    have hNe : (s == x) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hx)
    dsimp only [slotMem]
    rw [hNe]
    exact slotMem_false_of_gt_all s xs (fun y hy => hLt y (.tail _ hy))

private theorem wrapFreshBinders_roundtrip :
    (k : Nat) → (ctx : List SlotId) → (fresh : Nat) →
    slotNodup ctx = true →
    (∀ x ∈ ctx, x < fresh) →
    (mkBody : List SlotId → Nat → SlottedTerm × Nat) →
    (target : ABT) →
    (∀ ctx' fr', ctx'.length = ctx.length + k →
      slotNodup ctx' = true → (∀ x ∈ ctx', x < fr') →
      slottedToAbt ctx' (mkBody ctx' fr').1 = some target ∧ fr' ≤ (mkBody ctx' fr').2) →
    let res := wrapFreshBinders k ctx fresh mkBody
    slottedChildToAbt ctx k res.1 = some target ∧ fresh ≤ res.2
  | 0, ctx, fresh, hNd, hAllLt, mkBody, target, hBody =>
    hBody ctx fresh (Nat.add_zero ctx.length).symm hNd hAllLt
  | k + 1, ctx, fresh, hNd, hAllLt, mkBody, target, hBody => by
    have hNotMem : slotMem fresh ctx = false := slotMem_false_of_gt_all fresh ctx hAllLt
    have hNd' : slotNodup (fresh :: ctx) = true := by
      simp [slotNodup, hNotMem, hNd]
    have hLt' : ∀ x ∈ fresh :: ctx, x < fresh + 1 := by
      intro x hx
      cases List.mem_cons.mp hx with
      | inl hEq => subst x; exact Nat.lt_succ_self fresh
      | inr hTl => exact Nat.lt_trans (hAllLt x hTl) (Nat.lt_succ_self fresh)
    have ih := wrapFreshBinders_roundtrip k (fresh :: ctx) (fresh + 1) hNd' hLt' mkBody target
      (fun ctx' fr' hLen' => hBody ctx' fr' (by simp only [List.length_cons] at hLen'; omega))
    exact ⟨ih.1, Nat.le_trans (Nat.le_succ fresh) ih.2⟩

mutual
  private theorem abtToSlotted_roundtrip_aux (t : ABT) :
      (ctx : List SlotId) → (fresh : Nat) →
      slotNodup ctx = true →
      (∀ x ∈ ctx, x < fresh) →
      abtScopedAt ctx.length t = true →
      let res := abtToSlotted ctx fresh t
      slottedToAbt ctx res.1 = some t ∧ fresh ≤ res.2 := by
    cases t with
    | bvar idx =>
      intro ctx fresh hNd _ hSc
      dsimp only [abtScopedAt] at hSc
      have hIdxLt : idx < ctx.length := of_decide_eq_true hSc
      dsimp only [abtToSlotted, slottedToAbt]
      rw [dite_eq_left hIdxLt, indexOfSlot_nodup_getElem ctx hNd idx hIdxLt]
      exact ⟨rfl, Nat.le_refl fresh⟩
    | node op kids =>
      intro ctx fresh hNd hLt hSc
      dsimp only [abtScopedAt] at hSc
      obtain ⟨hKidsEq, hFreshLe⟩ := abtKidsToSlotted_roundtrip_aux kids ctx fresh hNd hLt hSc
      dsimp only [abtToSlotted, slottedToAbt]
      rw [hKidsEq]
      exact ⟨rfl, hFreshLe⟩

  private theorem abtKidsToSlotted_roundtrip_aux {ks : List Nat} (kids : ScopedKids ks) :
      (ctx : List SlotId) → (fresh : Nat) →
      slotNodup ctx = true →
      (∀ x ∈ ctx, x < fresh) →
      kidsScopedAt ctx.length kids = true →
      let res := abtKidsToSlotted ctx fresh kids
      slottedKidsToAbt ctx ks res.1 = some kids ∧ fresh ≤ res.2 := by
    cases kids with
    | nil =>
      intros; exact ⟨rfl, Nat.le_refl _⟩
    | cons k body rest =>
      intro ctx fresh hNd hLt hSc
      dsimp only [kidsScopedAt] at hSc
      simp only [Bool.and_eq_true] at hSc
      obtain ⟨hHeadEq, hFr1⟩ := wrapFreshBinders_roundtrip k ctx fresh hNd hLt
        (fun ctx' fr' => abtToSlotted ctx' fr' body) body
        (fun ctx' fr' hLen' hNd' hLt' => by
          have hSc' : abtScopedAt ctx'.length body = true := hLen' ▸ hSc.1
          exact abtToSlotted_roundtrip_aux body ctx' fr' hNd' hLt' hSc')
      have hLt1 : ∀ x ∈ ctx, x < (wrapFreshBinders k ctx fresh (fun ctx' fr' => abtToSlotted ctx' fr' body)).2 :=
        fun x hx => Nat.lt_of_lt_of_le (hLt x hx) hFr1
      obtain ⟨hTailEq, hFr2⟩ :=
        abtKidsToSlotted_roundtrip_aux rest ctx
          (wrapFreshBinders k ctx fresh (fun ctx' fr' => abtToSlotted ctx' fr' body)).2
          hNd hLt1 hSc.2
      dsimp only [abtKidsToSlotted, slottedKidsToAbt]
      rw [hHeadEq, hTailEq]
      exact ⟨rfl, Nat.le_trans hFr1 hFr2⟩
end

/-- **Exact `ABT` $\leftrightarrow$ `SlottedTerm` Round-Trip Theorem (`slottedToAbt_abtToSlotted`):**
Lifting any well-scoped `Aurora.Core.ABT.ABT` to a `SlottedTerm` and extracting back via
`slottedToAbt` recovers the exact `ABT` (`0` de Bruijn corruption across arbitrary multi-binders). -/
theorem slottedToAbt_abtToSlotted (ctx : List SlotId) (fresh : Nat) (t : ABT)
    (hNd : slotNodup ctx = true)
    (hFresh : ∀ x ∈ ctx, x < fresh)
    (hScoped : abtScopedAt ctx.length t = true) :
    slottedToAbt ctx (abtToSlotted ctx fresh t).1 = some t :=
  (abtToSlotted_roundtrip_aux t ctx fresh hNd hFresh hScoped).1

/-! ### 3.1 $\alpha$-Invariance of `slottedToAbt` & Capture-Avoiding Substitution Commutation -/

mutual
  /-- Check that neither `s₁` nor `s₂` is used as an inner `.bind` variable inside `t`. -/
  @[expose] def noBoundCollision (s₁ s₂ : SlotId) : SlottedTerm → Bool
    | .var _       => true
    | .node _ kids => noBoundCollisionKids s₁ s₂ kids

  @[expose] def noBoundCollisionChild (s₁ s₂ : SlotId) : SlottedChild → Bool
    | .plain body   => noBoundCollision s₁ s₂ body
    | .bind b inner => (b != s₁) && (b != s₂) && noBoundCollisionChild s₁ s₂ inner

  @[expose] def noBoundCollisionKids (s₁ s₂ : SlotId) : List SlottedChild → Bool
    | []      => true
    | k :: ks => noBoundCollisionChild s₁ s₂ k && noBoundCollisionKids s₁ s₂ ks
end

private theorem slotInsert_mem_or (a q : SlotId) :
    (xs : List SlotId) → slotMem q (slotInsert a xs) = ((q == a) || slotMem q xs)
  | [] => by simp [slotInsert, slotMem, Bool.beq_eq_decide_eq]
  | x :: xs => by
    dsimp only [slotInsert]
    by_cases hax : a == x
    · simp only [hax, ↓reduceIte, slotMem]
      have hEq : a = x := beq_iff_eq.mp hax
      subst hEq
      cases q == a <;> rfl
    · simp only [hax, Bool.false_eq_true, ↓reduceIte]
      by_cases hLt : a < x
      · simp only [hLt, ↓reduceIte, slotMem]
        cases q == a <;> rfl
      · simp only [hLt, ↓reduceIte, slotMem]
        by_cases hqx : q == x
        · simp only [hqx, ↓reduceIte, Bool.or_true]
        · simp only [hqx, Bool.false_eq_true, ↓reduceIte]
          exact slotInsert_mem_or a q xs

private theorem slotUnion_mem_or (q : SlotId) :
    (a b : List SlotId) → slotMem q (slotUnion a b) = (slotMem q a || slotMem q b)
  | [], b => by simp [slotUnion, slotMem]
  | x :: xs, b => by
    change slotMem q (slotUnion xs (slotInsert x b)) = (slotMem q (x :: xs) || slotMem q b)
    dsimp only [slotMem]
    rw [slotUnion_mem_or q xs (slotInsert x b), slotInsert_mem_or x q b]
    cases q == x <;> cases slotMem q xs <;> cases slotMem q b <;> rfl

mutual
  private theorem slottedToAbt_swap_ctx (s₁ s₂ : SlotId) (t : SlottedTerm) :
      (ctx₁ ctx₂ : List SlotId) →
      noBoundCollision s₁ s₂ t = true →
      (∀ u, slotMem u (rawSlotsTerm t) = true →
        indexOfSlot? ((SlotMap.swap s₁ s₂).applyD u) ctx₁ = indexOfSlot? u ctx₂) →
      slottedToAbt ctx₁ (mapSlotsTerm (SlotMap.swap s₁ s₂) t) = slottedToAbt ctx₂ t := by
    cases t with
    | var u =>
      intro ctx₁ ctx₂ _ hCtx
      have hMem : slotMem u (rawSlotsTerm (.var u)) = true := by simp [rawSlotsTerm, slotMem]
      dsimp only [mapSlotsTerm, slottedToAbt]
      rw [hCtx u hMem]
    | node op kids =>
      intro ctx₁ ctx₂ hNoCol hCtx
      dsimp only [mapSlotsTerm, slottedToAbt]
      rw [slottedKidsToAbt_swap_ctx s₁ s₂ kids op.valence ctx₁ ctx₂ hNoCol hCtx]

  private theorem slottedChildToAbt_swap_ctx (s₁ s₂ : SlotId) (c : SlottedChild) :
      (k : Nat) → (ctx₁ ctx₂ : List SlotId) →
      noBoundCollisionChild s₁ s₂ c = true →
      (∀ u, slotMem u (rawSlotsChildTerm c) = true →
        indexOfSlot? ((SlotMap.swap s₁ s₂).applyD u) ctx₁ = indexOfSlot? u ctx₂) →
      slottedChildToAbt ctx₁ k (mapSlotsChild (SlotMap.swap s₁ s₂) c) =
        slottedChildToAbt ctx₂ k c := by
    cases c with
    | plain body =>
      intro k ctx₁ ctx₂ hNoCol hCtx
      cases k with
      | zero => exact slottedToAbt_swap_ctx s₁ s₂ body ctx₁ ctx₂ hNoCol hCtx
      | succ _ => rfl
    | bind b inner =>
      intro k ctx₁ ctx₂ hNoCol hCtx
      cases k with
      | zero => rfl
      | succ k' =>
        dsimp only [noBoundCollisionChild] at hNoCol
        simp only [Bool.and_eq_true, bne_iff_ne] at hNoCol
        rcases hNoCol with ⟨⟨hb1, hb2⟩, hInnerNoCol⟩
        have hbSwap : (SlotMap.swap s₁ s₂).applyD b = b :=
          SlotMap.swap_applyD_other s₁ s₂ b hb1 hb2
        dsimp only [mapSlotsChild, slottedChildToAbt]
        rw [hbSwap]
        apply slottedChildToAbt_swap_ctx s₁ s₂ inner k' (b :: ctx₁) (b :: ctx₂) hInnerNoCol
        intro u huMem
        have huParent : slotMem u (rawSlotsChildTerm (.bind b inner)) = true := by
          dsimp only [rawSlotsChildTerm]
          rw [slotInsert_mem_or, huMem, Bool.or_true]
        dsimp only [indexOfSlot?]
        by_cases hub : u = b
        · subst hub
          rw [hbSwap]
          simp
        · have hSwapNeB : (SlotMap.swap s₁ s₂).applyD u ≠ b := by
            intro hEq
            have hInv := congrArg (SlotMap.swap s₁ s₂).applyD hEq
            rw [SlotMap.swap_applyD_self_inv, hbSwap] at hInv
            exact hub hInv
          have hBeq1 : ((SlotMap.swap s₁ s₂).applyD u == b) = false :=
            beq_eq_false_iff_ne.mpr hSwapNeB
          have hBeq2 : (u == b) = false := beq_eq_false_iff_ne.mpr hub
          rw [hBeq1, hBeq2]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hCtx u huParent]

  private theorem slottedKidsToAbt_swap_ctx (s₁ s₂ : SlotId) (kids : List SlottedChild) :
      (ks : List Nat) → (ctx₁ ctx₂ : List SlotId) →
      noBoundCollisionKids s₁ s₂ kids = true →
      (∀ u, slotMem u (rawSlotsKids kids) = true →
        indexOfSlot? ((SlotMap.swap s₁ s₂).applyD u) ctx₁ = indexOfSlot? u ctx₂) →
      slottedKidsToAbt ctx₁ ks (mapSlotsKids (SlotMap.swap s₁ s₂) kids) =
        slottedKidsToAbt ctx₂ ks kids := by
    cases kids with
    | nil =>
      intro ks _ _ _ _
      cases ks <;> rfl
    | cons c cs =>
      intro ks ctx₁ ctx₂ hNoCol hCtx
      cases ks with
      | nil => rfl
      | cons k ks' =>
        dsimp only [noBoundCollisionKids] at hNoCol
        simp only [Bool.and_eq_true] at hNoCol
        have hHead := slottedChildToAbt_swap_ctx s₁ s₂ c k ctx₁ ctx₂ hNoCol.1
          (fun u hu => hCtx u (by dsimp only [rawSlotsKids]; rw [slotUnion_mem_or, hu, Bool.true_or]))
        have hTail := slottedKidsToAbt_swap_ctx s₁ s₂ cs ks' ctx₁ ctx₂ hNoCol.2
          (fun u hu => hCtx u (by dsimp only [rawSlotsKids]; rw [slotUnion_mem_or, hu, Bool.or_true]))
        dsimp only [mapSlotsKids, slottedKidsToAbt]
        rw [hHead, hTail]
end

/-- **$\alpha$-Invariance of `ABT` Extraction (`slottedToAbt_alpha_invariant`):**
Extracting `bind s₁ ((s₁ ↔ s₂) * body)` and `bind s₂ body` produces the **exact same `ABT`**
whenever `s₁` does not capture free occurrences in `body` (`slotMem s₁ (rawSlotsTerm body) = false`)
and inner binders avoid `(s₁, s₂)`. -/
theorem slottedToAbt_alpha_invariant (ctx : List SlotId) (s₁ s₂ : SlotId) (body : SlottedTerm)
    (hFresh : slotMem s₁ (rawSlotsTerm body) = false)
    (hNoCol : noBoundCollision s₁ s₂ body = true) :
    slottedChildToAbt ctx 1 (.bind s₁ (.plain (mapSlotsTerm (SlotMap.swap s₁ s₂) body))) =
      slottedChildToAbt ctx 1 (.bind s₂ (.plain body)) := by
  dsimp only [slottedChildToAbt]
  apply slottedToAbt_swap_ctx s₁ s₂ body (s₁ :: ctx) (s₂ :: ctx) hNoCol
  intro u huMem
  have huNe1 : u ≠ s₁ := by
    intro hEq; subst hEq; rw [huMem] at hFresh; cases hFresh
  by_cases hu2 : u = s₂
  · subst hu2
    rw [SlotMap.swap_applyD_right]
    simp [indexOfSlot?]
  · rw [SlotMap.swap_applyD_other s₁ s₂ u huNe1 hu2]
    have hB1 : (u == s₁) = false := beq_eq_false_iff_ne.mpr huNe1
    have hB2 : (u == s₂) = false := beq_eq_false_iff_ne.mpr hu2
    simp [indexOfSlot?, hB1, hB2]

mutual
  /-- **Slot Apartness Check for Capture-Avoiding $\beta$-Substitution (`checkSlotApartForSubst`):**
  Verifies that every binder `bind b` traversed during substitution of `arg` for `target` satisfies
  `b ≠ target` and `b ∉ argSlots` (`0` variable capture!). -/
  @[expose] def checkSlotApartForSubst (target : SlotId) (argSlots : List SlotId) :
      SlottedTerm → Bool
    | .var _       => true
    | .node _ kids => checkKidsApartForSubst target argSlots kids

  @[expose] def checkChildApartForSubst (target : SlotId) (argSlots : List SlotId) :
      SlottedChild → Bool
    | .plain body   => checkSlotApartForSubst target argSlots body
    | .bind b inner =>
      (b != target) && !(slotMem b argSlots) && checkChildApartForSubst target argSlots inner

  @[expose] def checkKidsApartForSubst (target : SlotId) (argSlots : List SlotId) :
      List SlottedChild → Bool
    | []      => true
    | k :: ks => checkChildApartForSubst target argSlots k && checkKidsApartForSubst target argSlots ks
end

mutual
  /-- Slotted capture-checked substitution `[target := arg]`. -/
  @[expose] def substSlotted (target : SlotId) (arg : SlottedTerm) : SlottedTerm → SlottedTerm
    | .var s        => if s == target then arg else .var s
    | .node op kids => .node op (substSlottedKids target arg kids)

  @[expose] def substSlottedChild (target : SlotId) (arg : SlottedTerm) :
      SlottedChild → SlottedChild
    | .plain body   => .plain (substSlotted target arg body)
    | .bind b inner =>
      if b == target then .bind b inner else .bind b (substSlottedChild target arg inner)

  @[expose] def substSlottedKids (target : SlotId) (arg : SlottedTerm) :
      List SlottedChild → List SlottedChild
    | []      => []
    | k :: ks => substSlottedChild target arg k :: substSlottedKids target arg ks
end

private theorem indexOfSlot_weaken_middle (u : SlotId) :
    (ctxInner ctxPre ctxPost : List SlotId) →
    (∀ b ∈ ctxPre, u ≠ b) →
    indexOfSlot? u (ctxInner ++ ctxPre ++ ctxPost) =
      (indexOfSlot? u (ctxInner ++ ctxPost)).map (liftRen ctxInner.length (· + ctxPre.length))
  | [], [], _, _ => by
    simp only [List.nil_append, List.length_nil, Nat.add_zero]
    have hId : liftRen 0 (fun x => x) = (fun x => x) := liftRen_id 0
    rw [hId]
    cases indexOfSlot? u _ <;> rfl
  | [], p :: ps, ctxPost, hDisj => by
    have hup : u ≠ p := hDisj p (.head _)
    have hBeq : (u == p) = false := beq_eq_false_iff_ne.mpr hup
    dsimp only [List.nil_append, List.cons_append, indexOfSlot?]
    rw [hBeq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have ih := indexOfSlot_weaken_middle u [] ps ctxPost (fun b hb => hDisj b (.tail _ hb))
    dsimp only [List.nil_append, List.length_nil] at ih
    rw [ih]
    cases indexOfSlot? u ctxPost with
    | none => rfl
    | some j =>
      simp only [Option.map, liftRen, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, Nat.add_zero,
        List.length_cons, List.length_nil, Nat.add_assoc]
  | x :: xs, ctxPre, ctxPost, hDisj => by
    dsimp only [List.cons_append, indexOfSlot?]
    by_cases hux : u = x
    · subst hux
      simp [liftRen]
    · have hBeq : (u == x) = false := beq_eq_false_iff_ne.mpr hux
      rw [hBeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [indexOfSlot_weaken_middle u xs ctxPre ctxPost hDisj]
      cases indexOfSlot? u (xs ++ ctxPost) with
      | none => rfl
      | some j =>
        simp only [Option.map, liftRen, List.length_cons]
        by_cases hj : j < xs.length
        · have hj1 : j + 1 < xs.length + 1 := Nat.succ_lt_succ hj
          simp [hj, hj1]
        · have hj1 : ¬ (j + 1 < xs.length + 1) := fun h => hj (Nat.lt_of_succ_lt_succ h)
          have hSub : (j + 1) - (xs.length + 1) = j - xs.length := Nat.succ_sub_succ j xs.length
          simp [hj, hj1, hSub, Nat.add_assoc]

mutual
  private theorem slottedToAbt_weaken_middle (t : SlottedTerm) :
      (ctxInner ctxPre ctxPost : List SlotId) → {abt : ABT} →
      (∀ b ∈ ctxPre, slotMem b (rawSlotsTerm t) = false) →
      slottedToAbt (ctxInner ++ ctxPost) t = some abt →
      slottedToAbt (ctxInner ++ ctxPre ++ ctxPost) t =
        some (ABT.rename (liftRen ctxInner.length (· + ctxPre.length)) abt) := by
    cases t with
    | var u =>
      intro ctxInner ctxPre ctxPost abt hDisj hAbt
      dsimp only [slottedToAbt] at hAbt ⊢
      have huDisj : ∀ b ∈ ctxPre, u ≠ b := by
        intro b hb hEq
        subst hEq
        have hF := hDisj u hb
        simp [rawSlotsTerm, slotMem] at hF
      rw [indexOfSlot_weaken_middle u ctxInner ctxPre ctxPost huDisj]
      cases hIdx : indexOfSlot? u (ctxInner ++ ctxPost) with
      | none => rw [hIdx] at hAbt; cases hAbt
      | some i =>
        rw [hIdx] at hAbt
        injection hAbt with hE; subst hE
        rfl
    | node op kids =>
      intro ctxInner ctxPre ctxPost abt hDisj hAbt
      dsimp only [slottedToAbt] at hAbt ⊢
      cases hK : slottedKidsToAbt (ctxInner ++ ctxPost) op.valence kids with
      | none => rw [hK] at hAbt; cases hAbt
      | some abtKids =>
        rw [hK] at hAbt
        injection hAbt with hE; subst hE
        have hSub := slottedKidsToAbt_weaken_middle kids op.valence ctxInner ctxPre ctxPost hDisj hK
        rw [hSub]
        rfl

  private theorem slottedChildToAbt_weaken_middle (c : SlottedChild) :
      (k : Nat) → (ctxInner ctxPre ctxPost : List SlotId) → {abt : ABT} →
      (∀ b ∈ ctxPre, slotMem b (rawSlotsChildTerm c) = false) →
      slottedChildToAbt (ctxInner ++ ctxPost) k c = some abt →
      slottedChildToAbt (ctxInner ++ ctxPre ++ ctxPost) k c =
        some (ABT.rename (liftRen (ctxInner.length + k) (· + ctxPre.length)) abt) := by
    cases c with
    | plain body =>
      intro k ctxInner ctxPre ctxPost abt hDisj hAbt
      cases k with
      | zero =>
        simpa only [Nat.add_zero, slottedChildToAbt] using
          slottedToAbt_weaken_middle body ctxInner ctxPre ctxPost hDisj hAbt
      | succ _ => cases hAbt
    | bind s inner =>
      intro k ctxInner ctxPre ctxPost abt hDisj hAbt
      cases k with
      | zero => cases hAbt
      | succ k' =>
        dsimp only [slottedChildToAbt] at hAbt ⊢
        have hDisjInner : ∀ b ∈ ctxPre, slotMem b (rawSlotsChildTerm inner) = false := by
          intro b hb
          have hP := hDisj b hb
          dsimp only [rawSlotsChildTerm] at hP
          rw [slotInsert_mem_or] at hP
          simp at hP
          exact hP.2
        have ih := slottedChildToAbt_weaken_middle inner k' (s :: ctxInner) ctxPre ctxPost hDisjInner hAbt
        have hLen : (s :: ctxInner).length + k' = ctxInner.length + (k' + 1) := by
          simp only [List.length_cons]; omega
        rwa [hLen] at ih

  private theorem slottedKidsToAbt_weaken_middle (kids : List SlottedChild) :
      (ks : List Nat) → (ctxInner ctxPre ctxPost : List SlotId) → {abtKids : ScopedKids ks} →
      (∀ b ∈ ctxPre, slotMem b (rawSlotsKids kids) = false) →
      slottedKidsToAbt (ctxInner ++ ctxPost) ks kids = some abtKids →
      slottedKidsToAbt (ctxInner ++ ctxPre ++ ctxPost) ks kids =
        some (ABT.renameKids (liftRen ctxInner.length (· + ctxPre.length)) abtKids) := by
    cases kids with
    | nil =>
      intro ks _ _ _ abtKids _ hAbt
      cases ks with
      | nil => injection hAbt with hE; subst hE; rfl
      | cons _ _ => cases hAbt
    | cons c cs =>
      intro ks ctxInner ctxPre ctxPost abtKids hDisj hAbt
      cases ks with
      | nil => cases hAbt
      | cons k ks' =>
        dsimp only [slottedKidsToAbt] at hAbt ⊢
        cases hH : slottedChildToAbt (ctxInner ++ ctxPost) k c with
        | none => rw [hH] at hAbt; cases hAbt
        | some bAbt =>
          rw [hH] at hAbt
          cases hT : slottedKidsToAbt (ctxInner ++ ctxPost) ks' cs with
          | none => rw [hT] at hAbt; cases hAbt
          | some rAbt =>
            rw [hT] at hAbt
            injection hAbt with hE; subst hE
            have hDisjH : ∀ b ∈ ctxPre, slotMem b (rawSlotsChildTerm c) = false := by
              intro b hb
              have hP := hDisj b hb
              dsimp only [rawSlotsKids] at hP
              rw [slotUnion_mem_or] at hP
              simp at hP
              exact hP.1
            have hDisjT : ∀ b ∈ ctxPre, slotMem b (rawSlotsKids cs) = false := by
              intro b hb
              have hP := hDisj b hb
              dsimp only [rawSlotsKids] at hP
              rw [slotUnion_mem_or] at hP
              simp at hP
              exact hP.2
            have ihH := slottedChildToAbt_weaken_middle c k ctxInner ctxPre ctxPost hDisjH hH
            have ihT := slottedKidsToAbt_weaken_middle cs ks' ctxInner ctxPre ctxPost hDisjT hT
            have hLift : liftRen (ctxInner.length + k) (· + ctxPre.length) =
                liftRen k (liftRen ctxInner.length (· + ctxPre.length)) := by
              funext i
              unfold liftRen
              by_cases hik : i < k
              · have hi2 : i < ctxInner.length + k := Nat.lt_of_lt_of_le hik (Nat.le_add_left k _)
                simp [hik, hi2]
              · simp only [hik, ↓reduceIte]
                by_cases hi2 : i < ctxInner.length + k
                · have hSub : i - k < ctxInner.length := by omega
                  have hArith : (i - k) + k = i := Nat.sub_add_cancel (Nat.le_of_not_lt hik)
                  simp [hi2, hSub, hArith]
                · have hSub : ¬ (i - k < ctxInner.length) := by omega
                  have hArith : i - k - ctxInner.length + ctxPre.length + ctxInner.length + k =
                      i - (ctxInner.length + k) + ctxPre.length + (ctxInner.length + k) := by omega
                  simp [hi2, hSub, hArith]
            rw [hLift] at ihH
            rw [ihH, ihT]
            rfl
end

private theorem indexOfSlot_ne_middle (u s : SlotId) (hne : u ≠ s) :
    (pre post : List SlotId) → indexOfSlot? u (pre ++ s :: post) ≠ some pre.length
  | [], post => by simp [indexOfSlot?, hne, Option.map_eq_some_iff]
  | a :: pre, post => by
    simp only [List.cons_append, indexOfSlot?, List.length_cons]
    split
    · simp
    · cases h : indexOfSlot? u (pre ++ s :: post) with
      | none => simp
      | some i =>
        simp only [Option.map, ne_eq, Option.some.injEq, Nat.succ.injEq]
        intro he
        subst i
        exact indexOfSlot_ne_middle u s hne pre post h

private theorem indexOfSlot_subst_var (u s : SlotId) (hNe : u ≠ s) :
    (ctxPre ctxPost : List SlotId) →
    (∀ b ∈ ctxPre, b ≠ s) →
    ∀ idx : Nat,
      indexOfSlot? u (ctxPre ++ s :: ctxPost) = some idx →
      (if idx < ctxPre.length then
         some (.bvar idx)
       else if idx = ctxPre.length then
         none
       else
         some (ABT.bvar (idx - 1))) =
      (indexOfSlot? u (ctxPre ++ ctxPost)).map ABT.bvar
  | [], ctxPost, _, idx, hIdx => by
    dsimp only [List.nil_append, indexOfSlot?] at hIdx ⊢
    have hBeq : (u == s) = false := beq_eq_false_iff_ne.mpr hNe
    rw [hBeq] at hIdx
    simp only [Bool.false_eq_true, ↓reduceIte] at hIdx
    cases hPost : indexOfSlot? u ctxPost with
    | none => rw [hPost] at hIdx; cases hIdx
    | some j =>
      rw [hPost] at hIdx
      injection hIdx with hE; subst hE
      simp [List.length_nil]
  | p :: ps, ctxPost, hNoS, idx, hIdx => by
    dsimp only [List.cons_append, indexOfSlot?] at hIdx ⊢
    by_cases hup : u = p
    · subst hup
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hIdx
      subst hIdx
      simp [List.length_cons]
    · have hBeq : (u == p) = false := beq_eq_false_iff_ne.mpr hup
      rw [hBeq] at hIdx ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hIdx ⊢
      cases hSub : indexOfSlot? u (ps ++ s :: ctxPost) with
      | none => rw [hSub] at hIdx; cases hIdx
      | some j =>
        rw [hSub] at hIdx
        injection hIdx with hE; subst hE
        have ih := indexOfSlot_subst_var u s hNe ps ctxPost
          (fun b hb => hNoS b (.tail _ hb)) j hSub
        dsimp only [List.length_cons]
        by_cases hj : j < ps.length
        · have hj1 : j + 1 < ps.length + 1 := Nat.succ_lt_succ hj
          simp only [hj, ↓reduceIte] at ih
          simp only [hj1, ↓reduceIte]
          cases hR : indexOfSlot? u (ps ++ ctxPost) with
          | none => rw [hR] at ih; cases ih
          | some r =>
            rw [hR] at ih
            injection ih with hB
            injection hB with hrEq
            subst hrEq
            rfl
        · by_cases hEq : j = ps.length
          · subst hEq
            exact False.elim (indexOfSlot_ne_middle u s hNe ps ctxPost hSub)
          · have hj1 : ¬ (j + 1 < ps.length + 1) := fun h => hj (Nat.lt_of_succ_lt_succ h)
            have hNe1 : j + 1 ≠ ps.length + 1 := fun h => hEq (Nat.succ.inj h)
            simp only [hj, hEq, ↓reduceIte] at ih
            simp only [hj1, hNe1, ↓reduceIte, Nat.add_sub_cancel]
            cases hR : indexOfSlot? u (ps ++ ctxPost) with
            | none => rw [hR] at ih; cases ih
            | some r =>
              rw [hR] at ih
              injection ih with hB
              injection hB with hrEq
              have hPos : 1 ≤ j := by omega
              have hSubAdd : j - 1 + 1 = j := Nat.sub_add_cancel hPos
              simp only [Option.map, ← hrEq, hSubAdd]

private theorem indexOfSlot_hit_middle (s : SlotId) :
    (ctxPre ctxPost : List SlotId) →
    (∀ b ∈ ctxPre, b ≠ s) →
    indexOfSlot? s (ctxPre ++ s :: ctxPost) = some ctxPre.length
  | [], _, _ => by simp [indexOfSlot?]
  | p :: ps, ctxPost, hNoS => by
    have hps : s ≠ p := (hNoS p (.head _)).symm
    have hBeq : (s == p) = false := beq_eq_false_iff_ne.mpr hps
    dsimp only [List.cons_append, indexOfSlot?, List.length_cons]
    rw [hBeq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [indexOfSlot_hit_middle s ps ctxPost (fun b hb => hNoS b (.tail _ hb))]
    rfl

mutual
  private theorem slottedToAbt_subst_aux (s : SlotId) (arg : SlottedTerm) (argAbt : ABT)
      (t : SlottedTerm) :
      (ctxPre ctxPost : List SlotId) → {bodyAbt : ABT} →
      slottedToAbt ctxPost arg = some argAbt →
      checkSlotApartForSubst s (rawSlotsTerm arg) t = true →
      (∀ b ∈ ctxPre, b ≠ s ∧ slotMem b (rawSlotsTerm arg) = false) →
      slottedToAbt (ctxPre ++ s :: ctxPost) t = some bodyAbt →
      slottedToAbt (ctxPre ++ ctxPost) (substSlotted s arg t) =
        some (ABT.substAt ctxPre.length argAbt bodyAbt) := by
    cases t with
    | var u =>
      intro ctxPre ctxPost bodyAbt hArg hApart hPre hBody
      dsimp only [slottedToAbt] at hBody
      dsimp only [substSlotted]
      by_cases hus : u = s
      · subst hus
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [indexOfSlot_hit_middle u ctxPre ctxPost (fun b hb => (hPre b hb).1)] at hBody
        injection hBody with hE; subst hE
        dsimp only [ABT.substAt, ABT.subst, ABT.substAtEnv]
        simp only [Nat.lt_irrefl, ↓reduceIte]
        have hWeak := slottedToAbt_weaken_middle arg [] ctxPre ctxPost
          (fun b hb => (hPre b hb).2) hArg
        dsimp only [List.nil_append, List.length_nil] at hWeak
        have hLift0 : liftRen 0 (· + ctxPre.length) = (· + ctxPre.length) := by
          funext x; simp [liftRen]
        rwa [hLift0] at hWeak
      · have hBeq : (u == s) = false := beq_eq_false_iff_ne.mpr hus
        rw [hBeq]
        simp only [Bool.false_eq_true, ↓reduceIte, slottedToAbt]
        cases hIdx : indexOfSlot? u (ctxPre ++ s :: ctxPost) with
        | none => rw [hIdx] at hBody; cases hBody
        | some idx =>
          rw [hIdx] at hBody
          injection hBody with hE; subst hE
          have hVar := indexOfSlot_subst_var u s hus ctxPre ctxPost
            (fun b hb => (hPre b hb).1) idx hIdx
          dsimp only [ABT.substAt, ABT.subst, ABT.substAtEnv]
          by_cases hLt : idx < ctxPre.length
          · simp only [hLt, ↓reduceIte] at hVar ⊢
            exact hVar.symm
          · by_cases hEq : idx = ctxPre.length
            · exact False.elim (indexOfSlot_ne_middle u s hus ctxPre ctxPost (hEq ▸ hIdx))
            · simp only [hLt, hEq, ↓reduceIte] at hVar ⊢
              exact hVar.symm
    | node op kids =>
      intro ctxPre ctxPost bodyAbt hArg hApart hPre hBody
      dsimp only [slottedToAbt] at hBody
      cases hK : slottedKidsToAbt (ctxPre ++ s :: ctxPost) op.valence kids with
      | none => rw [hK] at hBody; cases hBody
      | some abtKids =>
        rw [hK] at hBody
        injection hBody with hE; subst hE
        dsimp only [checkSlotApartForSubst] at hApart
        have hSub := slottedKidsToAbt_subst_aux s arg argAbt kids op.valence ctxPre ctxPost
          hArg hApart hPre hK
        dsimp only [substSlotted, slottedToAbt, ABT.substAt, ABT.subst]
        rw [hSub]
        rfl

  private theorem slottedChildToAbt_subst_aux (s : SlotId) (arg : SlottedTerm) (argAbt : ABT)
      (c : SlottedChild) :
      (k : Nat) → (ctxPre ctxPost : List SlotId) → {cAbt : ABT} →
      slottedToAbt ctxPost arg = some argAbt →
      checkChildApartForSubst s (rawSlotsTerm arg) c = true →
      (∀ b ∈ ctxPre, b ≠ s ∧ slotMem b (rawSlotsTerm arg) = false) →
      slottedChildToAbt (ctxPre ++ s :: ctxPost) k c = some cAbt →
      slottedChildToAbt (ctxPre ++ ctxPost) k (substSlottedChild s arg c) =
        some (ABT.subst (liftSubst k (substAtEnv ctxPre.length argAbt)) cAbt) := by
    cases c with
    | plain body =>
      intro k ctxPre ctxPost cAbt hArg hApart hPre hBody
      cases k with
      | zero =>
        have hL0 : liftSubst 0 (substAtEnv ctxPre.length argAbt) = substAtEnv ctxPre.length argAbt := by
          rw [liftSubst_substAtEnv, Nat.add_zero]
        rw [hL0]
        exact slottedToAbt_subst_aux s arg argAbt body ctxPre ctxPost hArg hApart hPre hBody
      | succ _ => cases hBody
    | bind b inner =>
      intro k ctxPre ctxPost cAbt hArg hApart hPre hBody
      cases k with
      | zero => cases hBody
      | succ k' =>
        dsimp only [checkChildApartForSubst] at hApart
        simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hApart
        rcases hApart with ⟨⟨hbs, hbNotArg⟩, hInnerApart⟩
        have hBeq : (b == s) = false := beq_eq_false_iff_ne.mpr hbs
        dsimp only [substSlottedChild, slottedChildToAbt] at hBody ⊢
        rw [hBeq]
        simp only [Bool.false_eq_true, ↓reduceIte, slottedChildToAbt]
        have hPre' : ∀ x ∈ b :: ctxPre, x ≠ s ∧ slotMem x (rawSlotsTerm arg) = false := by
          intro x hx
          cases List.mem_cons.mp hx with
          | inl hEq => subst hEq; exact ⟨hbs, hbNotArg⟩
          | inr hTl => exact hPre x hTl
        have ih := slottedChildToAbt_subst_aux s arg argAbt inner k' (b :: ctxPre) ctxPost
          hArg hInnerApart hPre' hBody
        rw [List.cons_append] at ih
        rw [ih, liftSubst_substAtEnv, liftSubst_substAtEnv]
        have hLen : (b :: ctxPre).length + k' = ctxPre.length + (k' + 1) := by
          simp only [List.length_cons]; omega
        rw [hLen]

  private theorem slottedKidsToAbt_subst_aux (s : SlotId) (arg : SlottedTerm) (argAbt : ABT)
      (kids : List SlottedChild) :
      (ks : List Nat) → (ctxPre ctxPost : List SlotId) → {abtKids : ScopedKids ks} →
      slottedToAbt ctxPost arg = some argAbt →
      checkKidsApartForSubst s (rawSlotsTerm arg) kids = true →
      (∀ b ∈ ctxPre, b ≠ s ∧ slotMem b (rawSlotsTerm arg) = false) →
      slottedKidsToAbt (ctxPre ++ s :: ctxPost) ks kids = some abtKids →
      slottedKidsToAbt (ctxPre ++ ctxPost) ks (substSlottedKids s arg kids) =
        some (ABT.substKids (substAtEnv ctxPre.length argAbt) abtKids) := by
    cases kids with
    | nil =>
      intro ks _ _ abtKids _ _ _ hK
      cases ks with
      | nil => injection hK with hE; subst hE; rfl
      | cons _ _ => cases hK
    | cons c cs =>
      intro ks ctxPre ctxPost abtKids hArg hApart hPre hK
      cases ks with
      | nil => cases hK
      | cons k ks' =>
        dsimp only [checkKidsApartForSubst] at hApart
        simp only [Bool.and_eq_true] at hApart
        dsimp only [slottedKidsToAbt] at hK
        cases hH : slottedChildToAbt (ctxPre ++ s :: ctxPost) k c with
        | none => rw [hH] at hK; cases hK
        | some bAbt =>
          rw [hH] at hK
          cases hT : slottedKidsToAbt (ctxPre ++ s :: ctxPost) ks' cs with
          | none => rw [hT] at hK; cases hK
          | some rAbt =>
            rw [hT] at hK
            injection hK with hE; subst hE
            have ihH := slottedChildToAbt_subst_aux s arg argAbt c k ctxPre ctxPost
              hArg hApart.1 hPre hH
            have ihT := slottedKidsToAbt_subst_aux s arg argAbt cs ks' ctxPre ctxPost
              hArg hApart.2 hPre hT
            dsimp only [substSlottedKids, slottedKidsToAbt, ABT.substKids]
            rw [ihH, ihT]
end

/-- **Capture-Avoiding Slotted Substitution Commutes With `ABT.substAt 0`
(`slottedToAbt_substSlotted_eq_substAt`):**
When `checkSlotApartForSubst s (rawSlotsTerm arg) body = true`, slotted substitution lowers
to `Aurora.Core.ABT.substAt 0 argAbt bodyAbt` on the nose! -/
theorem slottedToAbt_substSlotted_eq_substAt (ctx : List SlotId) (s : SlotId)
    (arg body : SlottedTerm) (argAbt bodyAbt : ABT)
    (hApart : checkSlotApartForSubst s (rawSlotsTerm arg) body = true)
    (hArg : slottedToAbt ctx arg = some argAbt)
    (hBody : slottedToAbt (s :: ctx) body = some bodyAbt) :
    slottedToAbt ctx (substSlotted s arg body) = some (ABT.substAt 0 argAbt bodyAbt) :=
  slottedToAbt_subst_aux s arg argAbt body [] ctx hArg hApart (fun _ h => by cases h) hBody

/-! ### 3.2 Certified Slotted Rewrite & Congruence Certificates (`checkSlottedEq`, `checkSlottedEq_sound`) -/

/-- Helper constructors for `SlottedTerm` `Cut` and `Prim64` nodes. -/
@[expose] def mkSlottedLit (w : UInt64) : SlottedTerm :=
  .node (.Prim64 (.lit w)) []

@[expose] def mkSlottedBin (op : BinPrim64) (a b : SlottedTerm) : SlottedTerm :=
  .node (.Prim64 (.bin op)) [.plain a, .plain b]

@[expose] def mkSlottedCut (pol : SysDPolarity) (prod ty : SlottedTerm)
    (s : SlotId) (body : SlottedTerm) : SlottedTerm :=
  .node (.Cut pol) [.plain prod, .plain ty, .bind s (.plain body)]

mutual
  /-- Binder-aware slotted equational & rewrite certificate DAG over `SlottedTerm`. -/
  inductive SlottedEqStep where
    | refl             (t : SlottedTerm)
    | symm             (sub : SlottedEqStep)
    | trans            (s₁ s₂ : SlottedEqStep)
    | congNode         (op : KernelOp) (kids : List SlottedChildEqStep)
    | betaCut          (pol : SysDPolarity) (prod ty : SlottedTerm) (s : SlotId) (body : SlottedTerm)
    | letUnusedDrop    (pol : SysDPolarity) (prod ty : SlottedTerm) (s : SlotId) (body : SlottedTerm)
    | letFloatAddRight (pol : SysDPolarity) (a prod ty : SlottedTerm) (s : SlotId) (body : SlottedTerm)
    | loopFactorHoist  (c a b : SlottedTerm)
    | prim64Eval       (op : BinPrim64) (w₁ w₂ : UInt64)

  inductive SlottedChildEqStep where
    | plainCong   (step : SlottedEqStep)
    | bindCong    (s : SlotId) (inner : SlottedChildEqStep)
    | alphaRename (s₁ s₂ : SlotId) (body : SlottedTerm)
end

mutual
  /-- Decidable validator checking a `SlottedEqStep` under open-slot context `ctx`, enforcing
  binder freshness and slot apartness on every $\alpha$/$\beta$/let-float/hoist rule! -/
  @[expose] def checkSlottedEq (ctx : List SlotId) :
      SlottedEqStep → Option (SlottedTerm × SlottedTerm)
    | .refl t =>
      match slottedToAbt ctx t with
      | some _ => some (t, t)
      | none   => none
    | .symm sub =>
      match checkSlottedEq ctx sub with
      | some (a, b) => some (b, a)
      | none        => none
    | .trans s₁ s₂ =>
      match checkSlottedEq ctx s₁, checkSlottedEq ctx s₂ with
      | some (a, b₁), some (b₂, c) => if b₁ == b₂ then some (a, c) else none
      | none, _ => none
      | some _, none => none
    | .congNode op kidSteps =>
      match checkSlottedKidsEq ctx op.valence kidSteps with
      | some (ks₁, ks₂) => some (.node op ks₁, .node op ks₂)
      | none            => none
    | .betaCut pol prod ty s body =>
      if checkSlotApartForSubst s (rawSlotsTerm prod) body then
        match slottedToAbt ctx prod, slottedToAbt ctx ty, slottedToAbt (s :: ctx) body with
        | some p, some _, some _ =>
          if betaCutAllowed pol p then
            some (mkSlottedCut pol prod ty s body, substSlotted s prod body)
          else none
        | none, _, _ => none
        | some _, none, _ => none
        | some _, some _, none => none
      else
        none
    | .letUnusedDrop pol prod ty s body =>
      if !(slotMem s (rawSlotsTerm body)) then
        match slottedToAbt ctx prod, slottedToAbt ctx ty, slottedToAbt ctx body with
        | some p, some _, some _ =>
          if betaCutAllowed pol p then some (mkSlottedCut pol prod ty s body, body) else none
        | none, _, _ => none
        | some _, none, _ => none
        | some _, some _, none => none
      else
        none
    | .letFloatAddRight pol a prod ty s body =>
      if !(slotMem s (rawSlotsTerm a)) && checkSlotApartForSubst s (rawSlotsTerm prod) body then
        match slottedToAbt ctx a, slottedToAbt ctx prod, slottedToAbt ctx ty,
              slottedToAbt (s :: ctx) body with
        | some _, some p, some _, some _ =>
          if betaCutAllowed pol p then
            some (mkSlottedBin .add a (mkSlottedCut pol prod ty s body),
                  mkSlottedCut pol prod ty s (mkSlottedBin .add a body))
          else none
        | none, _, _, _ => none
        | some _, none, _, _ => none
        | some _, some _, none, _ => none
        | some _, some _, some _, none => none
      else
        none
    | .loopFactorHoist c a b =>
      match slottedToAbt ctx c, slottedToAbt ctx a, slottedToAbt ctx b with
      | some x, some y, some z =>
        if isPurePrim64Term x && isPurePrim64Term y && isPurePrim64Term z then
          some (mkSlottedBin .add (mkSlottedBin .mul c a) (mkSlottedBin .mul c b),
                mkSlottedBin .mul c (mkSlottedBin .add a b))
        else none
      | none, _, _ => none
      | some _, none, _ => none
      | some _, some _, none => none
    | .prim64Eval op w₁ w₂ =>
      some (mkSlottedBin op (mkSlottedLit w₁) (mkSlottedLit w₂),
            mkSlottedLit (op.eval w₁ w₂))

  @[expose] def checkSlottedChildEq (ctx : List SlotId) :
      Nat → SlottedChildEqStep → Option (SlottedChild × SlottedChild)
    | 0, .plainCong step =>
      match checkSlottedEq ctx step with
      | some (a, b) => some (.plain a, .plain b)
      | none        => none
    | k + 1, .bindCong s inner =>
      match checkSlottedChildEq (s :: ctx) k inner with
      | some (c₁, c₂) => some (.bind s c₁, .bind s c₂)
      | none          => none
    | 1, .alphaRename s₁ s₂ body =>
      if !(slotMem s₁ (rawSlotsTerm body)) && noBoundCollision s₁ s₂ body then
        match slottedToAbt (s₂ :: ctx) body with
        | some _ =>
          some (.bind s₁ (.plain (mapSlotsTerm (SlotMap.swap s₁ s₂) body)),
                .bind s₂ (.plain body))
        | none => none
      else
        none
    | 0, .bindCong .. | 0, .alphaRename .. => none
    | _ + 1, .plainCong .. | _ + 2, .alphaRename .. => none

  @[expose] def checkSlottedKidsEq (ctx : List SlotId) :
      List Nat → List SlottedChildEqStep → Option (List SlottedChild × List SlottedChild)
    | [], [] => some ([], [])
    | k :: ks, st :: sts =>
      match checkSlottedChildEq ctx k st, checkSlottedKidsEq ctx ks sts with
      | some (c₁, c₂), some (cs₁, cs₂) => some (c₁ :: cs₁, c₂ :: cs₂)
      | none, _ => none
      | some _, none => none
    | [], _ :: _ | _ :: _, [] => none
end

private theorem substAt_zero_rename_succ (prod t : ABT) :
    ABT.substAt 0 prod (ABT.rename (· + 1) t) = t := by
  unfold ABT.substAt
  rw [ABT.subst_rename]
  have hEnv : (fun i => substAtEnv 0 prod (i + 1)) = ABT.bvar := by
    funext i
    unfold substAtEnv
    have h1 : ¬ (i + 1 < 0) := Nat.not_lt_zero _
    simp [h1]
  rw [hEnv]
  exact ABT.subst_id t

private theorem guardedPair_some {ok : Bool} {a b lhs rhs : SlottedTerm}
    (h : (if ok then some (a, b) else none) = some (lhs, rhs)) :
    ok = true ∧ a = lhs ∧ b = rhs := by
  cases ok with
  | false => cases h
  | true => exact ⟨rfl, Prod.mk.inj (Option.some.inj h)⟩

mutual
  /-- **Soundness of Slotted Congruence & Binder Rewrite Certificates (`checkSlottedEq_sound`):**
  Every equation accepted by `checkSlottedEq` extracts cleanly via `slottedToAbt` into a pair of
  valence-typed `Aurora.Core.ABT.ABT` terms provably convertible in `Aurora.Core.Judge.ConvRel E U`! -/
  theorem checkSlottedEq_sound (E : Judge.GlobalEnv) (U : UnfoldSet)
      (ctx : List SlotId) (step : SlottedEqStep) {lhs rhs : SlottedTerm}
      (hOk : checkSlottedEq ctx step = some (lhs, rhs)) :
      ∃ lhsAbt rhsAbt : ABT,
        slottedToAbt ctx lhs = some lhsAbt ∧
        slottedToAbt ctx rhs = some rhsAbt ∧
        ConvRel E U lhsAbt rhsAbt := by
    cases step with
    | refl t =>
      dsimp only [checkSlottedEq] at hOk
      cases hAbt : slottedToAbt ctx t with
      | none => rw [hAbt] at hOk; cases hOk
      | some tAbt =>
        rw [hAbt] at hOk
        injection hOk with hP
        rcases Prod.mk.inj hP with ⟨rfl, rfl⟩
        exact ⟨tAbt, tAbt, hAbt, hAbt, .refl tAbt⟩
    | symm sub =>
      dsimp only [checkSlottedEq] at hOk
      cases hSub : checkSlottedEq ctx sub with
      | none => rw [hSub] at hOk; cases hOk
      | some p =>
        rcases p with ⟨a, b⟩
        rw [hSub] at hOk
        injection hOk with hP
        rcases Prod.mk.inj hP with ⟨rfl, rfl⟩
        obtain ⟨aAbt, bAbt, ha, hb, hConv⟩ := checkSlottedEq_sound E U ctx sub hSub
        exact ⟨bAbt, aAbt, hb, ha, .symm hConv⟩
    | trans s₁ s₂ =>
      dsimp only [checkSlottedEq] at hOk
      cases h1 : checkSlottedEq ctx s₁ with
      | none => rw [h1] at hOk; cases hOk
      | some p1 =>
        rcases p1 with ⟨a, b₁⟩
        rw [h1] at hOk
        cases h2 : checkSlottedEq ctx s₂ with
        | none => rw [h2] at hOk; cases hOk
        | some p2 =>
          rcases p2 with ⟨b₂, c⟩
          rw [h2] at hOk
          dsimp only at hOk
          cases hEqB : (b₁ == b₂) with
          | false => rw [hEqB] at hOk; cases hOk
          | true =>
            rw [hEqB] at hOk
            simp only [↓reduceIte, Option.some.injEq] at hOk
            rcases Prod.mk.inj hOk with ⟨rfl, rfl⟩
            have hbEq : b₁ = b₂ := eq_of_beq hEqB
            subst hbEq
            obtain ⟨aAbt, mAbt₁, ha, hm₁, hC1⟩ := checkSlottedEq_sound E U ctx s₁ h1
            obtain ⟨mAbt₂, cAbt, hm₂, hc, hC2⟩ := checkSlottedEq_sound E U ctx s₂ h2
            rw [hm₁] at hm₂
            injection hm₂ with hmEq; subst hmEq
            exact ⟨aAbt, cAbt, ha, hc, .trans hC1 hC2⟩
    | congNode op kidSteps =>
      dsimp only [checkSlottedEq] at hOk
      cases hK : checkSlottedKidsEq ctx op.valence kidSteps with
      | none => rw [hK] at hOk; cases hOk
      | some pk =>
        rcases pk with ⟨ks₁, ks₂⟩
        rw [hK] at hOk
        injection hOk with hP
        rcases Prod.mk.inj hP with ⟨rfl, rfl⟩
        obtain ⟨ak₁, ak₂, hL1, hL2, hCK⟩ :=
          checkSlottedKidsEq_sound E U ctx op.valence kidSteps hK
        dsimp only [slottedToAbt]
        rw [hL1, hL2]
        exact ⟨.node op ak₁, .node op ak₂, rfl, rfl, .congNode op hCK⟩
    | betaCut pol prod ty s body =>
      dsimp only [checkSlottedEq] at hOk
      cases hAp : checkSlotApartForSubst s (rawSlotsTerm prod) body with
      | false => rw [hAp] at hOk; cases hOk
      | true =>
        rw [hAp] at hOk
        simp only [↓reduceIte] at hOk
        cases hP : slottedToAbt ctx prod with
        | none => rw [hP] at hOk; cases hOk
        | some prodAbt =>
          rw [hP] at hOk
          cases hT : slottedToAbt ctx ty with
          | none => rw [hT] at hOk; cases hOk
          | some tyAbt =>
            rw [hT] at hOk
            cases hB : slottedToAbt (s :: ctx) body with
            | none => rw [hB] at hOk; cases hOk
            | some bodyAbt =>
              rw [hB] at hOk
              obtain ⟨hAllowed, rfl, rfl⟩ := guardedPair_some hOk
              have hRhs := slottedToAbt_substSlotted_eq_substAt ctx s prod body prodAbt bodyAbt hAp hP hB
              have hLhs : slottedToAbt ctx (mkSlottedCut pol prod ty s body) =
                  some (.node (.Cut pol) (.cons 0 prodAbt (.cons 0 tyAbt (.cons 1 bodyAbt .nil)))) := by
                simp [mkSlottedCut, slottedToAbt, KernelOp.valence, slottedKidsToAbt,
                  slottedChildToAbt, Option.map, hP, hT, hB]
              exact ⟨_, _, hLhs, hRhs, .betaCut pol prodAbt tyAbt bodyAbt hAllowed⟩
    | letUnusedDrop pol prod ty s body =>
      dsimp only [checkSlottedEq] at hOk
      cases hMem : slotMem s (rawSlotsTerm body) with
      | true => simp [hMem] at hOk
      | false =>
        simp only [hMem, Bool.not_false, ↓reduceIte] at hOk
        cases hP : slottedToAbt ctx prod with
        | none => rw [hP] at hOk; cases hOk
        | some prodAbt =>
          rw [hP] at hOk
          cases hT : slottedToAbt ctx ty with
          | none => rw [hT] at hOk; cases hOk
          | some tyAbt =>
            rw [hT] at hOk
            cases hB : slottedToAbt ctx body with
            | none => rw [hB] at hOk; cases hOk
            | some bodyAbt =>
              rw [hB] at hOk
              obtain ⟨hAllowed, rfl, rfl⟩ := guardedPair_some hOk
              have hWeak := slottedToAbt_weaken_middle body [] [s] ctx
                (fun b hb => by cases List.mem_singleton.mp hb; exact hMem) hB
              dsimp only [List.nil_append, List.cons_append, List.length_nil, List.length_singleton] at hWeak
              have hLift0 : liftRen 0 (· + 1) = (· + 1) := by funext i; simp [liftRen]
              rw [hLift0] at hWeak
              have hLhs : slottedToAbt ctx (mkSlottedCut pol prod ty s body) =
                  some (.node (.Cut pol)
                    (.cons 0 prodAbt (.cons 0 tyAbt (.cons 1 (ABT.rename (· + 1) bodyAbt) .nil)))) := by
                simp [mkSlottedCut, slottedToAbt, KernelOp.valence, slottedKidsToAbt,
                  slottedChildToAbt, Option.map, hP, hT, hWeak]
              have hBeta : ConvRel E U
                  (.node (.Cut pol)
                    (.cons 0 prodAbt (.cons 0 tyAbt (.cons 1 (ABT.rename (· + 1) bodyAbt) .nil))))
                  bodyAbt := by
                have hSubEq := substAt_zero_rename_succ prodAbt bodyAbt
                conv => rhs; rw [← hSubEq]
                exact .betaCut pol prodAbt tyAbt (ABT.rename (· + 1) bodyAbt) hAllowed
              exact ⟨_, bodyAbt, hLhs, hB, hBeta⟩
    | letFloatAddRight pol a prod ty s body =>
      dsimp only [checkSlottedEq] at hOk
      cases hCond : (!(slotMem s (rawSlotsTerm a)) && checkSlotApartForSubst s (rawSlotsTerm prod) body) with
      | false => rw [hCond] at hOk; cases hOk
      | true =>
        rw [hCond] at hOk
        simp only [↓reduceIte] at hOk
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCond
        rcases hCond with ⟨hNotInA, hApart⟩
        cases hA : slottedToAbt ctx a with
        | none => rw [hA] at hOk; cases hOk
        | some aAbt =>
          rw [hA] at hOk
          cases hP : slottedToAbt ctx prod with
          | none => rw [hP] at hOk; cases hOk
          | some prodAbt =>
            rw [hP] at hOk
            cases hT : slottedToAbt ctx ty with
            | none => rw [hT] at hOk; cases hOk
            | some tyAbt =>
              rw [hT] at hOk
              cases hB : slottedToAbt (s :: ctx) body with
              | none => rw [hB] at hOk; cases hOk
              | some bodyAbt =>
                rw [hB] at hOk
                obtain ⟨hAllowed, rfl, rfl⟩ := guardedPair_some hOk
                have hWeakA := slottedToAbt_weaken_middle a [] [s] ctx
                  (fun b hb => by cases List.mem_singleton.mp hb; exact hNotInA) hA
                dsimp only [List.nil_append, List.cons_append, List.length_nil, List.length_singleton] at hWeakA
                have hLift0 : liftRen 0 (· + 1) = (· + 1) := by funext i; simp [liftRen]
                rw [hLift0] at hWeakA
                let cutAbt : ABT :=
                  .node (.Cut pol) (.cons 0 prodAbt (.cons 0 tyAbt (.cons 1 bodyAbt .nil)))
                let addUnderAbt : ABT :=
                  mkPrimBin .add (ABT.rename (· + 1) aAbt) bodyAbt
                let rhsCutAbt : ABT :=
                  .node (.Cut pol) (.cons 0 prodAbt (.cons 0 tyAbt (.cons 1 addUnderAbt .nil)))
                have hLhs : slottedToAbt ctx (mkSlottedBin .add a (mkSlottedCut pol prod ty s body)) =
                    some (mkPrimBin .add aAbt cutAbt) := by
                  simp [mkSlottedBin, mkSlottedCut, mkPrimBin, slottedToAbt, KernelOp.valence,
                    PrimOp64.arity, slottedKidsToAbt, slottedChildToAbt, Option.map, hA, hP, hT, hB, cutAbt]
                have hRhs : slottedToAbt ctx (mkSlottedCut pol prod ty s (mkSlottedBin .add a body)) =
                    some rhsCutAbt := by
                  simp [mkSlottedCut, mkSlottedBin, mkPrimBin, slottedToAbt, KernelOp.valence,
                    PrimOp64.arity, slottedKidsToAbt, slottedChildToAbt, Option.map, hWeakA, hP, hT, hB,
                    rhsCutAbt, addUnderAbt]
                have hStepL : ConvRel E U (mkPrimBin .add aAbt cutAbt)
                    (mkPrimBin .add aAbt (ABT.substAt 0 prodAbt bodyAbt)) :=
                  .congNode (.Prim64 (.bin .add))
                    (.cons 0 (.refl aAbt) (.cons 0 (.betaCut pol prodAbt tyAbt bodyAbt hAllowed) .nil))
                have hStepR : ConvRel E U rhsCutAbt
                    (mkPrimBin .add aAbt (ABT.substAt 0 prodAbt bodyAbt)) := by
                  have hBetaR := ConvRelIn.betaCut (G := .kernel) (E := E) (U := U) pol prodAbt tyAbt addUnderAbt hAllowed
                  have hDist : ABT.substAt 0 prodAbt addUnderAbt =
                      mkPrimBin .add aAbt (ABT.substAt 0 prodAbt bodyAbt) := by
                    have hCancel := substAt_zero_rename_succ prodAbt aAbt
                    dsimp only [addUnderAbt, mkPrimBin, ABT.substAt, ABT.subst, ABT.substKids]
                    have hL0 : liftSubst 0 (substAtEnv 0 prodAbt) = substAtEnv 0 prodAbt := by
                      rw [liftSubst_substAtEnv, Nat.add_zero]
                    rw [hL0]
                    unfold ABT.substAt at hCancel
                    rw [hCancel]
                  rwa [hDist] at hBetaR
                exact ⟨_, _, hLhs, hRhs, .trans hStepL (.symm hStepR)⟩
    | loopFactorHoist c a b =>
      dsimp only [checkSlottedEq] at hOk
      cases hC : slottedToAbt ctx c with
      | none => rw [hC] at hOk; cases hOk
      | some cAbt =>
        rw [hC] at hOk
        cases hA : slottedToAbt ctx a with
        | none => rw [hA] at hOk; cases hOk
        | some aAbt =>
          rw [hA] at hOk
          cases hB : slottedToAbt ctx b with
          | none => rw [hB] at hOk; cases hOk
          | some bAbt =>
            rw [hB] at hOk
            obtain ⟨hAllowed, rfl, rfl⟩ := guardedPair_some hOk
            have hLhs : slottedToAbt ctx
                (mkSlottedBin .add (mkSlottedBin .mul c a) (mkSlottedBin .mul c b)) =
                some (mkPrimBin .add (mkPrimBin .mul cAbt aAbt) (mkPrimBin .mul cAbt bAbt)) := by
              simp [mkSlottedBin, mkPrimBin, slottedToAbt, KernelOp.valence, PrimOp64.arity,
                slottedKidsToAbt, slottedChildToAbt, Option.map, hC, hA, hB]
            have hRhs : slottedToAbt ctx (mkSlottedBin .mul c (mkSlottedBin .add a b)) =
                some (mkPrimBin .mul cAbt (mkPrimBin .add aAbt bAbt)) := by
              simp [mkSlottedBin, mkPrimBin, slottedToAbt, KernelOp.valence, PrimOp64.arity,
                slottedKidsToAbt, slottedChildToAbt, Option.map, hC, hA, hB]
            simp only [Bool.and_eq_true] at hAllowed
            exact ⟨_, _, hLhs, hRhs, .symm (.prim64LeftDistrib cAbt aAbt bAbt
              hAllowed.1.1 hAllowed.1.2 hAllowed.2)⟩
    | prim64Eval op w₁ w₂ =>
      dsimp only [checkSlottedEq] at hOk
      injection hOk with hEq
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact ⟨_, _, rfl, rfl, .prim64Bin op w₁ w₂⟩

  theorem checkSlottedChildEq_sound (E : Judge.GlobalEnv) (U : UnfoldSet)
      (ctx : List SlotId) (k : Nat) (st : SlottedChildEqStep) {c₁ c₂ : SlottedChild}
      (hOk : checkSlottedChildEq ctx k st = some (c₁, c₂)) :
      ∃ a₁ a₂ : ABT,
        slottedChildToAbt ctx k c₁ = some a₁ ∧
        slottedChildToAbt ctx k c₂ = some a₂ ∧
        ConvRel E U a₁ a₂ := by
    cases st with
    | plainCong step =>
      cases k with
      | succ _ => cases hOk
      | zero =>
        dsimp only [checkSlottedChildEq] at hOk
        cases hS : checkSlottedEq ctx step with
        | none => rw [hS] at hOk; cases hOk
        | some p =>
          rcases p with ⟨a, b⟩
          rw [hS] at hOk
          injection hOk with hEq
          rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          exact checkSlottedEq_sound E U ctx step hS
    | bindCong s inner =>
      cases k with
      | zero => cases hOk
      | succ k' =>
        dsimp only [checkSlottedChildEq] at hOk
        cases hI : checkSlottedChildEq (s :: ctx) k' inner with
        | none => rw [hI] at hOk; cases hOk
        | some p =>
          rcases p with ⟨ic₁, ic₂⟩
          rw [hI] at hOk
          injection hOk with hEq
          rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          exact checkSlottedChildEq_sound E U (s :: ctx) k' inner hI
    | alphaRename s₁ s₂ body =>
      cases k with
      | zero => cases hOk
      | succ k' =>
        cases k' with
        | succ _ => cases hOk
        | zero =>
          change checkSlottedChildEq ctx 1 (.alphaRename s₁ s₂ body) = _ at hOk
          rw [checkSlottedChildEq] at hOk
          cases hCond : (!(slotMem s₁ (rawSlotsTerm body)) && noBoundCollision s₁ s₂ body) with
          | false => rw [hCond] at hOk; cases hOk
          | true =>
            rw [hCond] at hOk
            simp only [↓reduceIte] at hOk
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCond
            cases hB : slottedToAbt (s₂ :: ctx) body with
            | none => rw [hB] at hOk; cases hOk
            | some bAbt =>
              rw [hB] at hOk
              injection hOk with hEq
              rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
              have hAlpha := slottedToAbt_alpha_invariant ctx s₁ s₂ body hCond.1 hCond.2
              have hRhs : slottedChildToAbt ctx 1 (.bind s₂ (.plain body)) = some bAbt := hB
              rw [hRhs] at hAlpha
              exact ⟨bAbt, bAbt, hAlpha, hRhs, .refl bAbt⟩

  theorem checkSlottedKidsEq_sound (E : Judge.GlobalEnv) (U : UnfoldSet)
      (ctx : List SlotId) (ks : List Nat) (sts : List SlottedChildEqStep)
      {cs₁ cs₂ : List SlottedChild}
      (hOk : checkSlottedKidsEq ctx ks sts = some (cs₁, cs₂)) :
      ∃ ak₁ ak₂ : ScopedKids ks,
        slottedKidsToAbt ctx ks cs₁ = some ak₁ ∧
        slottedKidsToAbt ctx ks cs₂ = some ak₂ ∧
        ConvRelKids E U ak₁ ak₂ := by
    cases ks with
    | nil =>
      cases sts with
      | cons _ _ => cases hOk
      | nil =>
        injection hOk with hEq
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact ⟨.nil, .nil, rfl, rfl, .nil⟩
    | cons k ks' =>
      cases sts with
      | nil => cases hOk
      | cons st sts' =>
        dsimp only [checkSlottedKidsEq] at hOk
        cases hH : checkSlottedChildEq ctx k st with
        | none => rw [hH] at hOk; cases hOk
        | some pH =>
          rcases pH with ⟨c₁, c₂⟩
          rw [hH] at hOk
          cases hT : checkSlottedKidsEq ctx ks' sts' with
          | none => rw [hT] at hOk; cases hOk
          | some pT =>
            rcases pT with ⟨rest₁, rest₂⟩
            rw [hT] at hOk
            injection hOk with hEq
            rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
            obtain ⟨a₁, a₂, hLa1, hLa2, hCH⟩ := checkSlottedChildEq_sound E U ctx k st hH
            obtain ⟨r₁, r₂, hLr1, hLr2, hCT⟩ := checkSlottedKidsEq_sound E U ctx ks' sts' hT
            dsimp only [slottedKidsToAbt]
            rw [hLa1, hLr1, hLa2, hLr2]
            exact ⟨.cons k a₁ r₁, .cons k a₂ r₂, rfl, rfl, .cons k hCH hCT⟩
end

/-- Hoisting checks the extracted scalar operands, including both summands. -/
theorem slottedFactor_scalar_gate :
    let bad := SlottedTerm.node (.Univ 0 false) []
    let x := SlottedTerm.var 0
    let y := mkSlottedLit 1
    checkSlottedEq [0] (.loopFactorHoist bad x y) = none ∧
    checkSlottedEq [0] (.loopFactorHoist x bad y) = none ∧
    checkSlottedEq [0] (.loopFactorHoist x y bad) = none ∧
    (checkSlottedEq [0] (.loopFactorHoist x x y)).isSome = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Let rewrites cannot bypass the same value restriction as a focused cut. -/
theorem slottedCut_value_gate :
    let t := mkSlottedLit 1
    let redex := mkSlottedBin .add t t
    checkSlottedEq [] (.betaCut .pos redex t 0 (.var 0)) = none ∧
    checkSlottedEq [] (.letUnusedDrop .need redex t 0 t) = none ∧
    checkSlottedEq [] (.letFloatAddRight .pos t redex t 0 t) = none ∧
    (checkSlottedEq [] (.betaCut .neg redex t 0 (.var 0))).isSome = true ∧
    (checkSlottedEq [] (.letUnusedDrop .need t t 0 t)).isSome = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ### 3.3 Sharpness Falsifier: Variable-Capturing Substitution Rejected (`capturing_subst_rejected_by_slot_apartness`) -/

/-- Direct operational evaluator on `Prim64` + `Cut` `SlottedTerm`s under environment `env : SlotId → UInt64`
(demonstrating concrete value corruption when slot apartness is omitted). -/
@[expose] def evalSlottedPrim (env : SlotId → UInt64) : Nat → SlottedTerm → Option UInt64
  | 0, _ => none
  | _ + 1, .var s => some (env s)
  | fuel + 1, .node op kids =>
    match op with
    | .Prim64 (.lit w) => if kids.isEmpty then some w else none
    | .Prim64 (.bin bop) =>
      match kids with
      | [.plain a, .plain b] => do
        return bop.eval (← evalSlottedPrim env fuel a) (← evalSlottedPrim env fuel b)
      | [] | [_] | _ :: _ :: _ :: _ | [.bind .., _] | [.plain _, .bind ..] => none
    | .Cut _ =>
      match kids with
      | [.plain prod, _, .bind s (.plain body)] => do
        let v ← evalSlottedPrim env fuel prod
        evalSlottedPrim (fun q => if q == s then v else env q) fuel body
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ | [.bind .., _, _]
      | [.plain _, _, .plain _] | [.plain _, _, .bind _ (.bind ..)] => none
    | .Univ .. | .Hom | .Coh .. | .Data .. | .Con .. | .ElimPos .. | .Codata ..
    | .Cocase .. | .Obs .. | .Isect .. | .Shift .. | .Const .. | .CertCut .. => none

/-- **Sharpness Theorem (`capturing_subst_rejected_by_slot_apartness`):**
Consider `let $0 = $1 in (let $1 = 10 in $0 + $1)` under ambient `$1 ↦ 3`:
1. True evaluation gives `3 + 10 = 13`;
2. Naive variable-capturing $\beta$-substitution (`[$0 := $1]` directly under `bind $1`) produces
   `let $1 = 10 in $1 + $1`, evaluating to **`20 ≠ 13`** (unsound capture!), and is **rejected** by
   both `checkSlotApartForSubst` (`= false`) and `checkSlottedEq` (`= none`);
3. After slotted $\alpha$-renaming of the inner binder `bind $1 ↦ bind $2`, `checkSlottedEq`
   **accepts** the capture-avoiding $\beta$-chain to `let $2 = 10 in $1 + $2`, which evaluates to
   **`13 = 13`** and extracts to a `ConvRel`-verified `ABT`! -/
theorem capturing_subst_rejected_by_slot_apartness :
    let dummyTy := mkSlottedLit 0
    let innerCapturing := mkSlottedCut .pos (mkSlottedLit 10) dummyTy 1
      (mkSlottedBin .add (.var 0) (.var 1))
    let origTerm := mkSlottedCut .pos (.var 1) dummyTy 0 innerCapturing
    let naiveCaptured := substSlotted 0 (.var 1) innerCapturing
    let alphaThenBeta : SlottedEqStep :=
      .trans
        (.symm (.congNode (.Cut .pos)
          [ .plainCong (.refl (.var 1)),
            .plainCong (.refl dummyTy),
            .bindCong 0
              (.plainCong
                (.congNode (.Cut .pos)
                  [ .plainCong (.refl (mkSlottedLit 10)),
                    .plainCong (.refl dummyTy),
                    .alphaRename 2 1 (mkSlottedBin .add (.var 0) (.var 1)) ])) ]))
        (.betaCut .pos (.var 1) dummyTy 0
          (mkSlottedCut .pos (mkSlottedLit 10) dummyTy 2
            (mkSlottedBin .add (.var 0) (.var 2))))
    let env : SlotId → UInt64 := fun s => if s == 1 then 3 else 0
    checkSlotApartForSubst 0 (rawSlotsTerm (.var 1)) innerCapturing = false ∧
    checkSlottedEq [1] (.betaCut .pos (.var 1) dummyTy 0 innerCapturing) = none ∧
    evalSlottedPrim env 5 origTerm = some 13 ∧
    evalSlottedPrim env 5 naiveCaptured = some 20 ∧
    (13 : UInt64) ≠ 20 ∧
    checkSlottedEq [1] alphaThenBeta =
      some (origTerm,
            mkSlottedCut .pos (mkSlottedLit 10) dummyTy 2
              (mkSlottedBin .add (.var 1) (.var 2))) ∧
    evalSlottedPrim env 5
      (mkSlottedCut .pos (mkSlottedLit 10) dummyTy 2
        (mkSlottedBin .add (.var 1) (.var 2))) = some 13 :=
  by decide +kernel

/-! ## 4. Open loop invariants from the slotted e-graph

The accumulator shadows one caller slot. Elaborate both scopes, keeping the
shadowing read in the original code. Only the apartness check justifies moving
the expression into the outer environment. -/

section
variable {Sig : AlgSig}
abbrev ThetaScope (Φ : List (Ty Sig × SecrecyLabel)) : List (Ty Sig × SecrecyLabel) := (.word 64, .pub) :: Φ
abbrev thetaErased (Sig : AlgSig) : List (BindEntry Sig) := [⟨.word 64, .zero, .pub⟩]
abbrev ThetaInner (Φ : List (Ty Sig × SecrecyLabel)) := Expr Sig Φ (thetaErased Sig) (.word 64) .pub
@[expose] def thetaSplit : SplitCtx (thetaErased Sig) (thetaErased Sig) (thetaErased Sig) :=
  .cons (by decide) (by decide) .nil
abbrev ThetaExpr (Φ : List (Ty Sig × SecrecyLabel)) := Expr Sig Φ [] (.word 64) .pub

/-- An extracted e-node and its two typed elaborations. The value and degree
laws are conditional, so extraction can also represent a captured read. -/
structure ThetaWord (Φ : List (Ty Sig × SecrecyLabel)) (acc : SlotId) (t : SlottedTerm) where
  child : ENodeChild
  inner : ThetaInner (ThetaScope Φ)
  outer : ThetaExpr Φ
  value : slotMem acc (rawSlotsTerm t) = false → ∀ (φ : PhiEnv Φ) (x : BitVec 64),
    evalExpr (.cons (ty := .word 64) (sec := .pub) x φ) (.cons (e := ⟨.word 64, .zero, .pub⟩) () .nil) inner = evalExpr φ .nil outer
  degreeAt : slotMem acc (rawSlotsTerm t) = false → ∀ (ds : List Nat) (d e : Nat),
    exprDegreeEnv (d :: ds) [e] inner = exprDegreeEnv ds [] outer

namespace ThetaWord

theorem degree {Φ : List (Ty Sig × SecrecyLabel)} {acc : SlotId} {t : SlottedTerm}
    (w : ThetaWord Φ acc t) (h : slotMem acc (rawSlotsTerm t) = false) (ds : List Nat) :
    exprDegreeEnv (1 :: ds) [1] w.inner = exprDegreeEnv ds [] w.outer :=
  w.degreeAt h ds 1 1

@[expose] def read {Φ : List (Ty Sig × SecrecyLabel)} (acc s : SlotId) (v : PhiVar Φ (.word 64) .pub) :
    ThetaWord Φ acc (.var s) where
  child := .slot s
  inner := .phiVar (if acc == s then .here rfl else .there v) (.cons rfl .nil)
  outer := .phiVar v .nil
  value := by
    intro h φ x
    cases e : acc == s
    · rfl
    · simp only [rawSlotsTerm, slotMem, e, ↓reduceIte, Bool.true_eq_false] at h
  degreeAt := by
    intro h ds d e₀
    cases e : acc == s
    · rfl
    · simp only [rawSlotsTerm, slotMem, e, ↓reduceIte, Bool.true_eq_false] at h

private theorem children_apart {acc : SlotId} {op : BinPrim64} {a b : SlottedTerm}
    (h : slotMem acc (rawSlotsTerm (mkSlottedBin op a b)) = false) :
    slotMem acc (rawSlotsTerm a) = false ∧ slotMem acc (rawSlotsTerm b) = false := by
  simpa only [mkSlottedBin, rawSlotsTerm, rawSlotsKids, rawSlotsChildTerm,
    slotUnion_mem_or, Bool.or_eq_false_iff, slotMem, and_true] using h

@[expose] def binary {Φ : List (Ty Sig × SecrecyLabel)} {acc : SlotId} {a b : SlottedTerm}
    (op : BinPrim64) (u : ThetaWord Φ acc a) (v : ThetaWord Φ acc b) (id : AppliedId) :
    ThetaWord Φ acc (mkSlottedBin op a b) where
  child := .appId id
  inner := .bvBin (binPrim64ToBvBinOp op) thetaSplit u.inner v.inner
  outer := .bvBin (binPrim64ToBvBinOp op) .nil u.outer v.outer
  value := by
    intro h φ x
    obtain ⟨ha, hb⟩ := children_apart h
    exact congr (congrArg (evalBvBin (binPrim64ToBvBinOp op)) (u.value ha φ x)) (v.value hb φ x)
  degreeAt := by
    intro h ds d e
    obtain ⟨ha, hb⟩ := children_apart h
    simp only [exprDegreeEnv, u.degreeAt ha ds d e, v.degreeAt hb ds d e]

end ThetaWord

/-- Reconstruct a finite Prim64 unfolding bottom up (Schneider et al.,
§3.3–3.4). Every primitive must be in the hashcons. Reject a stale
support at any level, even if the outer context still supplies its names. -/
@[expose] def SlottedEGraph.thetaNode? (eg : SlottedEGraph) (n : SlottedENode)
    (slots : List SlotId) : Option AppliedId := do
  let id ← eg.lookupENode? n
  let exposed := eg.callerSlots id
  guard (eg.validInvocation id && slotSubset slots exposed && slotSubset exposed slots)
  return id

set_option backward.match.sparseCases false in
@[expose] def SlottedEGraph.thetaWord? {Φ : List (Ty Sig × SecrecyLabel)} (eg : SlottedEGraph)
    (ρ : SlotId → Option (PhiVar Φ (.word 64) .pub)) (acc : SlotId) :
    (t : SlottedTerm) → Option (ThetaWord Φ acc t)
  | .var s => (ρ s).map (ThetaWord.read acc s)
  | .node (.Prim64 (.lit w)) [] => do
    let id ← eg.thetaNode? ⟨.Prim64 (.lit w), []⟩ []
    return ⟨.appId id, .litWord w.toBitVec (.cons rfl .nil), .litWord w.toBitVec .nil,
      fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  | .node (.Prim64 (.bin op)) [.plain a, .plain b] => do
    let u ← eg.thetaWord? ρ acc a
    let v ← eg.thetaWord? ρ acc b
    let id ← eg.thetaNode? ⟨.Prim64 (.bin op), [u.child, v.child]⟩
      (rawSlotsTerm (mkSlottedBin op a b))
    return ThetaWord.binary op u v id
  | _ => none
termination_by structural t => t

/-- The source places the invariant in the hole of λacc. acc + hole.
Substitution traverses the accumulator binder, so it must be fresh for t.
Pin the requested root to the current invocation including caller names. -/
@[expose] def SlottedEGraph.checkThetaHoist? {Φ : List (Ty Sig × SecrecyLabel)} (eg : SlottedEGraph)
    (ρ : SlotId → Option (PhiVar Φ (.word 64) .pub)) (acc hole : SlotId) (root : AppliedId)
    (t : SlottedTerm) : Option (ThetaWord Φ acc t) :=
  let body := SlottedTerm.node (.Cocase [1])
    [.bind acc (.plain (mkSlottedBin .add (.var acc) (.var hole)))]
  if checkSlotApartForSubst hole (rawSlotsTerm t) body then do
    let word ← eg.thetaWord? ρ acc t
    guard (eg.currentInvocation root && decide (word.child = .appId (eg.find root)))
    return word
  else none

theorem SlottedEGraph.checkThetaHoist_apart {Φ : List (Ty Sig × SecrecyLabel)} {eg : SlottedEGraph}
    {ρ : SlotId → Option (PhiVar Φ (.word 64) .pub)} {acc hole : SlotId} {root : AppliedId}
    {t : SlottedTerm} {w : ThetaWord Φ acc t}
    (h : eg.checkThetaHoist? ρ acc hole root t = some w) :
    slotMem acc (rawSlotsTerm t) = false := by
  dsimp only [checkThetaHoist?] at h
  split at h
  · rename_i ok
    simp only [checkSlotApartForSubst, checkKidsApartForSubst, checkChildApartForSubst,
      Bool.and_eq_true, Bool.not_eq_true'] at ok
    exact ok.1.1.2
  · cases h

/-- Branch on the current word. The back edge carries acc + invariant.
The only change to the body after hoisting is the order of its two binders. -/
@[expose] def thetaAdvance {Φ : List (Ty Sig × SecrecyLabel)} (acc inv : PhiVar Φ (.word 64) .pub) (limit : BitVec 64) :
    Term Sig Φ (thetaErased Sig) 0 0 (.sum (.word 64) (.word 64)) .pub :=
  let x : ThetaInner Φ := .phiVar acc (.cons rfl .nil)
  .gammaMux thetaSplit (.bvUlt thetaSplit x (.litWord limit (.cons rfl .nil)))
    (.ret (Nat.le_refl _) (.inl (.bvBin .add thetaSplit x (.phiVar inv (.cons rfl .nil)))))
    (.ret (Nat.le_refl _) (.inr x))

@[expose] def unhoistedThetaLoopTerm {Φ : List (Ty Sig × SecrecyLabel)} (fuel : Nat) (initW limit : BitVec 64)
    (inv : ThetaInner (ThetaScope Φ)) : Term Sig Φ [] 0 0 (.word 64) .pub :=
  .thetaLoop (phaseStride := 0) (a := .word 64) (b := .word 64) fuel .nil
    (.litWord initW .nil)
    (.letPhi (pMid := 0) (.cons (g₁ := .lin) (g₂ := .zero) (by decide) (by decide) .nil)
      (.ret (Nat.le_refl _) (.deltaVar (.here (by decide) rfl .nil)))
      (.letPhi (pMid := 0) (.cons (g₁ := .zero) (g₂ := .zero) (by decide) (by decide) .nil)
        (.ret (Nat.le_refl _) inv)
        (thetaAdvance (.there (.here rfl)) (.here rfl) limit)))
    (.ret (Nat.le_refl _) (.deltaVar (.here (by decide) rfl .nil)))

@[expose] def hoistedThetaLoopTerm {Φ : List (Ty Sig × SecrecyLabel)} (fuel : Nat) (initW limit : BitVec 64)
    (inv : ThetaExpr Φ) : Term Sig Φ [] 0 0 (.word 64) .pub :=
  .letPhi (pMid := 0) .nil (.ret (Nat.le_refl _) inv)
    (.thetaLoop (phaseStride := 0) (a := .word 64) (b := .word 64) fuel .nil
      (.litWord initW .nil)
      (.letPhi (pMid := 0) (.cons (g₁ := .lin) (g₂ := .zero) (by decide) (by decide) .nil)
        (.ret (Nat.le_refl _) (.deltaVar (.here (by decide) rfl .nil)))
        (thetaAdvance (.here rfl) (.there (.here rfl)) limit))
      (.ret (Nat.le_refl _) (.deltaVar (.here (by decide) rfl .nil))))

private def thetaPrefix {A : Type} (r : A × Prelude.StepObs) : A × Prelude.StepObs :=
  (r.1, Prelude.StepObs.append Prelude.StepObs.empty r.2)

private theorem thetaPrefix_id {A : Type} (r : A × Prelude.StepObs) : thetaPrefix r = r := by
  rcases r with ⟨x, ⟨m, p, n, b⟩⟩
  simp [thetaPrefix, Prelude.StepObs.append, Prelude.StepObs.empty]

/-- Exact machine outcomes and observations, including early exits and
fuel exhaustion. Each additional iteration saves one evaluation in WCET. -/
theorem slotted_thetaLoop_hoist_coreTerm_sound {Φ : List (Ty Sig × SecrecyLabel)} {eg : SlottedEGraph}
    {ρ : SlotId → Option (PhiVar Φ (.word 64) .pub)} {acc hole : SlotId} {root : AppliedId}
    {t : SlottedTerm} {w : ThetaWord Φ acc t}
    (checked : eg.checkThetaHoist? ρ acc hole root t = some w)
    (fuel : Nat) (initW limit : BitVec 64) (φ : PhiEnv Φ) (st : MachineState) :
    evalSem φ .nil st (hoistedThetaLoopTerm fuel initW limit w.outer) =
      evalSem φ .nil st (unhoistedThetaLoopTerm fuel initW limit w.inner) ∧
    (2 ≤ fuel →
      costDynamicWcet (hoistedThetaLoopTerm fuel initW limit w.outer) <
        costDynamicWcet (unhoistedThetaLoopTerm fuel initW limit w.inner)) := by
  constructor
  · have hv := w.value (SlottedEGraph.checkThetaHoist_apart checked) φ
    let done := fun (x : BitVec 64) (s : MachineState) =>
      ((.ok x s : Syntax.StepOutcome (BitVec 64)), Prelude.StepObs.empty)
    let advance := fun (x y : BitVec 64) (s : MachineState) =>
      thetaPrefix (if x.ult limit then
        ((.ok (Sum.inl (evalBvBin .add x y)) s : Syntax.StepOutcome (Sum (BitVec 64) (BitVec 64))), Prelude.StepObs.empty)
      else ((.ok (Sum.inr x) s : Syntax.StepOutcome (Sum (BitVec 64) (BitVec 64))), Prelude.StepObs.empty))
    let inside := fun (x : BitVec 64) =>
      evalExpr (.cons (ty := .word 64) (sec := .pub) x φ)
        (.cons (e := ⟨.word 64, .zero, .pub⟩) () .nil) w.inner
    let outside := evalExpr φ .nil w.outer
    change thetaPrefix (runThetaLoop (fun x s => thetaPrefix (advance x outside s))
      done fuel initW st) =
      runThetaLoop (fun x s => thetaPrefix (thetaPrefix (advance x (inside x) s)))
        done fuel initW st
    rw [thetaPrefix_id]
    refine congrArg (fun step => runThetaLoop step done fuel initW st) ?_
    funext x s
    have eq : inside x = outside := hv x
    rw [eq, thetaPrefix_id, thetaPrefix_id]
  · intro hGe2
    change 1 + (fuel * 3 + 1) < fuel * 4 + 1
    rw [Nat.add_comm 1, Nat.add_right_comm, Nat.mul_succ fuel 3]
    exact Nat.add_lt_add_right (Nat.add_lt_add_left hGe2 _) _

@[expose] def slotted_thetaLoop_hoist_rewriteCert {Φ : List (Ty Sig × SecrecyLabel)} {eg : SlottedEGraph}
    {ρ : SlotId → Option (PhiVar Φ (.word 64) .pub)} {acc hole : SlotId} {root : AppliedId}
    {t : SlottedTerm} {w : ThetaWord Φ acc t}
    (checked : eg.checkThetaHoist? ρ acc hole root t = some w)
    (fuel : Nat) (hPos : 1 ≤ fuel) (initW limit : BitVec 64) :
    RewriteCert (coreTermValObj Sig Φ [] 0 0 (.word 64) .pub)
      (unhoistedThetaLoopTerm fuel initW limit w.inner)
      (hoistedThetaLoopTerm fuel initW limit w.outer) where
  sem_eq := fun env => by
    rcases env with ⟨φ, δ, st⟩
    cases δ
    exact congrArg (fun r => outcomeVal r.1)
      (slotted_thetaLoop_hoist_coreTerm_sound checked fuel initW limit φ st).1.symm
  pushWit       := id
  pullWit       := id
  pushWit_valid := fun _ h => h
  pullWit_valid := fun _ h => h
  rbrDelta      := Aurora.Choreo.RatBound.zero
  degOut        := (costStaticCircuit (hoistedThetaLoopTerm fuel initW limit w.outer)).maxDegree
  costDom       := by
    have hd := w.degreeAt (SlottedEGraph.checkThetaHoist_apart checked)
    -- The first reserved iteration already visits the invariant, even
    -- when the loop exits immediately. Later feedback cannot lower the peak.
    have covered (x : Nat) (f : Nat → Nat) (hx : x ≤ f 0) :
        max 1 (max x (thetaDegree f fuel 0)) ≤ max 1 (thetaDegree f fuel 0) := by
      have h := thetaDegree_prefix f hPos 0
      rw [thetaDegree_one] at h
      omega
    change CostLe (termCostVector3 _) (termCostVector3 _)
    simp only [CostLe, termCostVector3, costStaticCircuit, hoistedThetaLoopTerm,
      unhoistedThetaLoopTerm, thetaAdvance, costDynamicWcet, costStaticCircuitEnv,
      CircuitMetrics.seq, CircuitMetrics.zero, exprDegreeEnv, deltaVarDeg, phiVarDeg,
      Nat.max_self, hd, List.length_nil, List.replicate_zero, Nat.max_comm, Nat.max_left_comm,
      thetaMetrics_degree]
    have hw : 1 + (fuel * 3 + 1) ≤ fuel * 4 + 1 := by
      rw [Nat.add_comm 1, Nat.add_right_comm, Nat.mul_succ fuel 3]
      exact Nat.add_le_add_right (Nat.add_le_add_left hPos _) _
    refine ⟨hw, Nat.le_refl _, Nat.add_le_add
      (Nat.add_le_add_right (Nat.mul_le_mul_right 4 hw) _) (Nat.mul_le_mul_right 2 ?_)⟩
    apply covered
    exact Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_right _ _)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))

end

/-- Even a closed expression cannot be requested under a stale extra map. -/
theorem thetaHoist_stale_literal :
    let (root, eg) := SlottedEGraph.empty.addENode ⟨.Prim64 (.lit 42), []⟩
    let ρ : SlotId → Option (ArenaVar []) := fun _ => none
    let stale : AppliedId := ⟨root.id, ⟨[(0,50)]⟩⟩
    (eg.checkThetaHoist? ρ 7 9 root (mkSlottedLit 42)).isSome = true ∧
    (eg.checkThetaHoist? ρ 7 9 stale (mkSlottedLit 42)).isSome = false :=
  ⟨rfl, rfl⟩

/-- $5 * $5 with $5 = 2 takes two back edges (0 → 4 → 8) before
exiting. Reusing $5 for the accumulator would capture the invariant. -/
theorem slotted_thetaLoop_back_edges (st : MachineState) :
    let (root, eg) := SlottedEGraph.empty.addENode
      ⟨.Prim64 (.bin .mul), [.slot 5, .slot 5]⟩
    let ρ : SlotId → Option (ArenaVar (ThetaScope (Sig := stdAlgSig) [])) := fun _ => some (.here rfl)
    let t := mkSlottedBin .mul (.var 5) (.var 5)
    let φ : PhiEnv (ThetaScope (Sig := stdAlgSig) []) := .cons 2#64 .nil
    (eg.checkThetaHoist? ρ 5 9 root t).isSome = false ∧
    match eg.checkThetaHoist? ρ 7 9 root t with
    | none => False
    | some w =>
      (evalSem φ .nil st (unhoistedThetaLoopTerm 3 0 6 w.inner)).1 = .ok 8#64 st ∧
      (evalSem φ .nil st (hoistedThetaLoopTerm 3 0 6 w.outer)).1 = .ok 8#64 st :=
  ⟨rfl, rfl, rfl⟩

/-! ## 5. Closed 0-Binder Gate-4 Witnesses (`aurora-lint` Gate 4) -/

/-- Padding is allowed when a stored case ignores a complete orbit. A
historical map can still be resolved but fails the fresh-interface check. -/
theorem slotted_predicates_witnessed :
    let a : AppliedId := ⟨0, ⟨[(2, 12), (4, 10)]⟩⟩
    let n : SlottedENode := ⟨.Prim64 (.bin .add), [.slot 4, .slot 4]⟩
    let eg : SlottedEGraph :=
      ⟨#[a], #[⟨[2, 4], [(n, SlotMap.idOn [4])], [SlotMap.idOn [2, 4]]⟩], []⟩
    let reduced := eg.shrinkRedundantSlot 0 2
    eg.callerSlots a = [12, 10] ∧ reduced.callerSlots a = [10] ∧
    (reduced.classes[0]?.map (·.symmetries)) = some [SlotMap.idOn [4]] ∧
    reduced.currentInvocation a = false ∧
    reduced.find a = reduced.find ⟨0, ⟨[(2, 42), (4, 10)]⟩⟩ ∧
    slottedToAbt [10] (.var 10) = some (.bvar 0) := by decide +kernel

/-- A failed contraction cannot be bypassed by linking the larger class
under the smaller one, including when the surviving names coincide. -/
theorem unionApplied_rejects_unsupported_parent :
    let op : KernelOp := .Prim64 (.bin .add)
    let (small, eg) := SlottedEGraph.empty.addENode ⟨op, [.slot 10, .slot 10]⟩
    let (large, eg') := eg.addENode ⟨op, [.slot 10, .slot 99]⟩
    let merged := eg'.unionApplied small large
    merged.callerSlots large = [10,99] ∧
    merged.equivAppliedId small large = false ∧
    (eg'.unionApplied large small).equivAppliedId small large = false := by decide +kernel

/-- Dropping just one endpoint used to leave a map out of the surviving
domain, identifying $50 with $1 in only one direction. The whole swap
orbit goes away and the unrelated coordinate remains observable. -/
theorem shrink_swap_asymmetry_regression :
    let n : SlottedENode := ⟨.Prim64 (.bin .add), [.slot 2, .slot 2]⟩
    let cls : SlottedEClass := ⟨[0,1,2], [(n, SlotMap.idOn [2])], [SlotMap.swap 0 1]⟩
    let eg : SlottedEGraph := ⟨#[⟨0, SlotMap.idOn [0,1,2]⟩], #[cls], []⟩
    let reduced := eg.shrinkRedundantSlot 0 1
    let a : AppliedId := ⟨0, ⟨[(0,50), (2,7)]⟩⟩
    let b : AppliedId := ⟨0, ⟨[(0,1), (2,7)]⟩⟩
    let c : AppliedId := ⟨0, ⟨[(2,8)]⟩⟩
    eg.classes[0]? = some cls ∧
    SlottedEGraph.GeneratedSymmetry cls (SlotMap.swap 0 1).applyD ∧
    0 ∈ cls.slots ∧ reduced.classSlots 0 = [2] ∧
    (reduced.classes[0]?.map (·.symmetries)) = some [SlotMap.idOn [2]] ∧
    reduced.equivAppliedId a b = true ∧ reduced.equivAppliedId b a = true ∧
    reduced.equivAppliedId a c = false ∧ reduced.equivAppliedId c a = false := by
  intro n cls eg reduced a b c
  refine ⟨rfl, .step .identity (g := SlotMap.swap 0 1) ?_, ?_⟩ <;> decide +kernel

theorem slottedEGraph_predicates_witnessed :
    (SlotMap.swap 0 1).isPartialInjection = true ∧
    slotNodup [0, 1] = true ∧
    abtScopedAt 0 (mkPrimLit 42) = true ∧
    noBoundCollision 1 2 (mkSlottedLit 42) = true ∧
    checkSlotApartForSubst 0 [1] (mkSlottedLit 42) = true ∧
    ConvRel (fun _ => none) (fun _ => false)
      (mkPrimBin .add (mkPrimLit 2) (mkPrimLit 3)) (mkPrimLit 5) :=
  ⟨SlotMap.swap_isPartialInjection 0 1,
   rfl,
   rfl,
   rfl,
   rfl,
   .prim64Bin .add 2 3⟩

end Aurora.Rewrite.Slotted

end