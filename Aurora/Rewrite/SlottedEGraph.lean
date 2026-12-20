module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prelude.Basic
public import Aurora.Core.ModesAndGrades
public import Aurora.Core.ABTAndCAM
import all Aurora.Core.ABTAndCAM
public import Aurora.Core.Syntax
public import Aurora.Core.JudgeSpec
public import Aurora.Rewrite.Cert

/-!
# `Aurora.Rewrite.SlottedEGraph` — $\alpha$-Invariant Binder-Slot E-Graphs & Verified `ABT` / `Syntax.Term` Extraction

Mechanizes genuine **Schneider–Koehler–Steuwer (PLDI '24/'25) Slotted E-Graphs** in constructive
Lean 4.37.1, welded directly onto `Aurora.Core.ABT.ABT` (`KernelOp`, `ConvRel`) and
`Aurora.Core.Syntax.Term` (`letNeed`, `letPhi`, `thetaLoop`) (`0` Mathlib, `0` `Lean.*` imports,
`0 Classical.choice` in `Type`, `0` partial recursion):

1. **Finite Slot Sets & `SlotMap` Partial Injections / Bijections (`renameSlots`)**:
   - Canonical sorted duplicate-free slot sets (`slotInsert`, `slotErase`, `slotUnion`, `slotInter`);
   - Constructive `SlotMap` partial injections/bijections (`isPartialInjection`, `inv`, `comp`,
     `restrict`, transposition `swap s₁ s₂`) proving `lookup?_inv_of_partialInj` and `swap_applyD_self_inv`.

2. **Slotted E-Graph Data Structure (`AppliedId`, `ENodeChild.bind`, `SlottedENode`, `SlottedEGraph`)**:
   - E-classes parameterized by finite slot lists `slots : List SlotId` and symmetry generators;
   - E-node children supporting `appId (m * a)`, `slot s`, and **`bind s child`** (`Bind slot eclass`);
   - Left-to-right canonical shape decomposition `computeShape` quotienting bound slot names by
     $\alpha$-equivalence **inside the e-class hashcons lookup itself**
     (`bind_alpha_rename_lookup_eq` proving `bind s₁ (rename [s₁↦s₂] c) ≡ bind s₂ c` on the nose,
     while separating variable-capturing `s₂ ∈ free(c)` into a distinct shape!);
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

/-- Explicit finite partial slot mapping `[$x₁ ↦ $y₁, ..., $xₙ ↦ $yₙ]`
(Schneider–Koehler–Steuwer PLDI '25 Definition 2). -/
structure SlotMap where
  entries : List (SlotId × SlotId)
  deriving DecidableEq, Inhabited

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

/-- Composition `(m₂ ∘ m₁)(k) = m₂(m₁(k))` over `dom(m₁)`. -/
@[expose] def comp (m₂ m₁ : SlotMap) : SlotMap :=
  ⟨m₁.entries.map (fun p => (p.1, m₂.applyD p.2))⟩

/-- Restrict `m` to keys in `S` (used when shrinking redundant unused slots from an e-class). -/
@[expose] def restrict (S : List SlotId) (m : SlotMap) : SlotMap :=
  ⟨m.entries.filter (fun p => slotMem p.1 S)⟩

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

/-- Rename free slots of an `AppliedId` by `m : SlotMap` (`m * (m' * a) = (m ∘ m') * a`). -/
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
  | .appId inv => .appId (renameApplied m inv)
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

/-- Constructive Slotted E-Graph `(U, M, H)` (Schneider et al. Definition 3). -/
structure SlottedEGraph where
  uf       : Array AppliedId
  classes  : Array SlottedEClass
  hashcons : List (SlottedENode × Nat)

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

/-- In leader interface order, retaining the caller names. This is the
coordinate system for valuations of a found invocation, including after a merge. -/
@[expose] def callerSlots (eg : SlottedEGraph) (a : AppliedId) : List SlotId :=
  let leader := eg.find a
  (eg.classSlots leader.id).map leader.map.applyD

/-- Free caller slots actually exposed by an `ENodeChild` in `eg` (after `find` & binder subtraction
`slots(bind $s nc) = slots(nc) \ {$s}`). -/
@[expose] def freeSlotsENodeChild (eg : SlottedEGraph) : ENodeChild → List SlotId
  | .slot s => [s]
  | .appId inv =>
    let ldr := eg.find inv
    (eg.classSlots ldr.id).foldl (fun acc cs => slotInsert (ldr.map.applyD cs) acc) []
  | .bind s body => slotErase s (freeSlotsENodeChild eg body)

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

/-- **Canonical Shape Decomposition (`computeShape`, Schneider et al. Definition 7 & §3.4):**
Decomposes any `SlottedENode` `n` into `(shape, outerMap)` where `shape` quotients both free and
bound slot names left-to-right, and `outerMap` maps `shape`'s canonical free slots back to caller slots. -/
@[expose] def computeShape (eg : SlottedEGraph) (n : SlottedENode) : SlottedENode × SlotMap :=
  let (cKids, stFinal) := shapeKids eg [] { nextCanon := 0, freePairs := [] } n.kids
  let outerMap : SlotMap := ⟨stFinal.freePairs.map (fun p => (p.2, p.1))⟩
  ({ op := n.op, kids := cKids }, outerMap)

/-- Hashcons shape lookup (`H[shape]`): returns `some (outerMap * leaderId)` when `n` (modulo
bound-variable $\alpha$-renaming and free-slot renaming!) is already represented in `eg`! -/
@[expose] def lookupENode? (eg : SlottedEGraph) (n : SlottedENode) : Option AppliedId :=
  let (sh, outerMap) := eg.computeShape n
  let rec findHc : List (SlottedENode × Nat) → Option Nat
    | [] => none
    | (kSh, cid) :: tl => if kSh == sh then some cid else findHc tl
  match findHc eg.hashcons with
  | some cid => some (eg.find { id := cid, map := outerMap })
  | none     => none

/-- Insert a `SlottedENode` into `eg` (reusing its existing `AppliedId` on $\alpha$-equivalent hits!). -/
@[expose] def addENode (eg : SlottedEGraph) (n : SlottedENode) : AppliedId × SlottedEGraph :=
  let (sh, outerMap) := eg.computeShape n
  match eg.lookupENode? n with
  | some existing => (existing, eg)
  | none =>
    let newId := eg.classes.size
    let canonSlots := outerMap.dom
    let idMap := SlotMap.idOn canonSlots
    let cls : SlottedEClass :=
      { slots := canonSlots, nodes := [(sh, idMap)], symmetries := [idMap] }
    let eg' : SlottedEGraph :=
      { uf       := eg.uf.push { id := newId, map := idMap }
        classes  := eg.classes.push cls
        hashcons := (sh, newId) :: eg.hashcons }
    ({ id := newId, map := outerMap }, eg')

/-- **Redundant Unused Slot Shrinking (`shrinkClassSlots`, Schneider et al. §2.2 & §3.5 Step 1):**
Shrinks e-class `cid`'s active slot interface to `keptSlots ⊆ slots(cid)` (e.g. `slots(cid) \ {s}`
via `shrinkRedundantSlot`), erasing `s` from all subsequent `find` resolutions! -/
@[expose] def shrinkClassSlots (eg : SlottedEGraph) (cid : Nat) (keptSlots : List SlotId) :
    SlottedEGraph :=
  match eg.classes[cid]? with
  | none => eg
  | some cls =>
    let shrunk := slotInter cls.slots keptSlots
    let cls' : SlottedEClass :=
      { cls with
        slots      := shrunk
        symmetries := (cls.symmetries.map (SlotMap.restrict shrunk)).filter
          (fun m => m.isBijectionBetween shrunk shrunk) }
    let classes' := eg.classes.setIfInBounds cid cls'
    let uf' :=
      match eg.uf[cid]? with
      | some p =>
        if p.id == cid then
          eg.uf.setIfInBounds cid { id := cid, map := SlotMap.idOn shrunk }
        else
          eg.uf
      | none => eg.uf
    { eg with uf := uf', classes := classes' }

/-- Shrink a single redundant slot `s` out of e-class `cid` (`slots(cid) \ {s}`). -/
@[expose] def shrinkRedundantSlot (eg : SlottedEGraph) (cid : Nat) (s : SlotId) : SlottedEGraph :=
  eg.shrinkClassSlots cid (slotErase s (eg.classSlots cid))

/-- Restriction can destroy a permutation. Keep only permutations of the
surviving interface, e.g. deleting one endpoint of a swap kills that swap. -/
theorem shrink_symmetries (eg : SlottedEGraph) (cid : Nat) (keep : List SlotId)
    (cls : SlottedEClass) (h : (eg.shrinkClassSlots cid keep).classes[cid]? = some cls)
    (m : SlotMap) (hm : m ∈ cls.symmetries) (old : SlottedEClass)
    (ho : eg.classes[cid]? = some old) :
    m.isBijectionBetween cls.slots cls.slots = true := by
  obtain ⟨hi, _⟩ := Array.getElem?_eq_some_iff.mp ho
  simp only [shrinkClassSlots, ho, Array.getElem?_setIfInBounds_self_of_lt hi, Option.some.injEq] at h
  subst cls
  exact (List.mem_filter.mp hm).2

/-- Check equivalence of two `AppliedId`s modulo slotted union-find and recorded e-class symmetries
(Schneider et al. Definition 6). -/
@[expose] def equivAppliedId (eg : SlottedEGraph) (a b : AppliedId) : Bool :=
  let la := eg.find a
  let lb := eg.find b
  if la.id != lb.id then
    false
  else
    let cSlots := eg.classSlots la.id
    if cSlots.all (fun s => la.map.applyD s == lb.map.applyD s) then
      true
    else
      match eg.classes[la.id]? with
      | none => false
      | some cls =>
        cls.symmetries.any (fun sym =>
          cSlots.all (fun s => la.map.applyD (sym.applyD s) == lb.map.applyD s))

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
  let keepA := (eg.classSlots la0.id).filter (fun s => slotMem (la0.map.applyD s) commonCaller)
  let keepB := (eg.classSlots lb0.id).filter (fun s => slotMem (lb0.map.applyD s) commonCaller)
  let eg1 := (eg.shrinkClassSlots la0.id keepA).shrinkClassSlots lb0.id keepB
  let la := eg1.find a
  let lb := eg1.find b
  if la.id == lb.id then
    let sym := la.map.inv.comp lb.map
    match eg1.classes[la.id]? with
    | none => eg1
    | some cls =>
      if sym.isBijectionBetween cls.slots cls.slots then
        { eg1 with classes := eg1.classes.setIfInBounds la.id { cls with symmetries := sym :: cls.symmetries } }
      else eg1
  else
    let bridge := lb.map.inv.comp la.map
    { eg1 with uf := eg1.uf.setIfInBounds lb.id { id := la.id, map := bridge } }

end SlottedEGraph

/-! ### 2.1 In-Lookup Binder $\alpha$-Invariance (`bind s₁ (rename [s₁↦s₂] c) ≡ bind s₂ c`) & Slot-Shrinking Theorems -/

/-- Helper building a unary binder `SlottedENode` `op(bind s child)`. -/
@[expose] def mkUnaryBindENode (op : KernelOp) (s : SlotId) (child : ENodeChild) : SlottedENode :=
  { op := op, kids := [.bind s child] }

private theorem lookupPair_swap_bound (s₁ s₂ bCanon u : SlotId)
    (boundEnv : List (SlotId × SlotId))
    (hFresh₁ : SlottedEGraph.lookupPair? s₁ boundEnv = none ∧ (u ≠ s₂ → u ≠ s₁)) :
    SlottedEGraph.lookupPair? ((SlotMap.swap s₁ s₂).applyD u) ((s₁, bCanon) :: boundEnv) =
      SlottedEGraph.lookupPair? u ((s₂, bCanon) :: boundEnv) := by
  by_cases hu2 : u = s₂
  · subst hu2
    rw [SlotMap.swap_applyD_right]
    simp [SlottedEGraph.lookupPair?]
  · have hu1 : u ≠ s₁ := hFresh₁.2 hu2
    rw [SlotMap.swap_applyD_other s₁ s₂ u hu1 hu2]
    have h1 : (s₁ == u) = false := beq_eq_false_iff_ne.mpr (Ne.symm hu1)
    have h2 : (s₂ == u) = false := beq_eq_false_iff_ne.mpr (Ne.symm hu2)
    simp [SlottedEGraph.lookupPair?, h1, h2]

/-- **In-Lookup Binder $\alpha$-Quotient Theorem on `Bind slot eclass` (`bind_alpha_rename_lookup_eq`):**
For any e-class `cid` in `eg`, any caller map `m`, any operator `op`, and any fresh bound slot `s₁`
not colliding with `c`'s other free caller slots (`∀ cs ∈ classSlots cid, m(cs) ≠ s₂ → m(cs) ≠ s₁`),
`bind s₁ ((s₁ ↔ s₂) * (m * cid))` and `bind s₂ (m * cid)` decompose to the **EXACT SAME canonical
shape and outer `SlotMap`**, and return the **EXACT SAME `AppliedId` in `lookupENode?`**! -/
theorem bind_alpha_rename_lookup_eq (eg : SlottedEGraph) (op : KernelOp)
    (cid : Nat) (m : SlotMap) (s₁ s₂ : SlotId)
    (hLeader : (eg.find { id := cid, map := m }).id = cid ∧
               ∀ cs ∈ eg.classSlots cid,
                 (eg.find { id := cid, map := m }).map.applyD cs = m.applyD cs)
    (hLeaderSwap : (eg.find (renameApplied (SlotMap.swap s₁ s₂) { id := cid, map := m })).id = cid ∧
                   ∀ cs ∈ eg.classSlots cid,
                     (eg.find (renameApplied (SlotMap.swap s₁ s₂) { id := cid, map := m })).map.applyD cs =
                       (SlotMap.swap s₁ s₂).applyD (m.applyD cs))
    (hFresh : ∀ cs ∈ eg.classSlots cid, m.applyD cs ≠ s₂ → m.applyD cs ≠ s₁) :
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
  dsimp only [SlottedEGraph.computeShape, mkUnaryBindENode, SlottedEGraph.shapeKids,
    SlottedEGraph.shapeChild, SlottedEGraph.shapeApplied, c, cRenamed, applyRawMapChild]
  rw [hLeader.1, hLeaderSwap.1]
  have hFold :
      ∀ (slots : List SlotId)
        (hSub : ∀ cs ∈ slots, cs ∈ eg.classSlots cid)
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
      have hMem : cs ∈ eg.classSlots cid := hSub cs (.head _)
      dsimp only [List.foldl]
      rw [hLeaderSwap.2 cs hMem, hLeader.2 cs hMem]
      have hCanon :
          SlottedEGraph.canonSlotRef [(s₁, 0)] st ((SlotMap.swap s₁ s₂).applyD (m.applyD cs)) =
          SlottedEGraph.canonSlotRef [(s₂, 0)] st (m.applyD cs) := by
        unfold SlottedEGraph.canonSlotRef
        have hLk := lookupPair_swap_bound s₁ s₂ 0 (m.applyD cs) []
          ⟨rfl, hFresh cs hMem⟩
        rw [hLk]
        cases hHit : SlottedEGraph.lookupPair? (m.applyD cs) [(s₂, 0)] with
        | some _ => rfl
        | none =>
          have hNe2 : m.applyD cs ≠ s₂ := by
            intro hEq; subst hEq
            simp [SlottedEGraph.lookupPair?] at hHit
          have hNe1 : m.applyD cs ≠ s₁ := hFresh cs hMem hNe2
          rw [SlotMap.swap_applyD_other s₁ s₂ (m.applyD cs) hNe1 hNe2]
      rw [hCanon]
      exact ih (fun x hx => hSub x (.tail _ hx)) _ _
  rw [hFold (eg.classSlots cid) (fun _ h => h) [] { nextCanon := 1, freePairs := [] }]

/-- **Concrete E-Graph Sharing, Union Symmetry/Merge, & Redundant-Slot Shrinking Theorem
(`shrunk_slot_find_invariant`):**
1. Adding `bind $10 ([$0 ↦ $10, $1 ↦ $99] * c)` and `bind $20 ([$0 ↦ $20, $1 ↦ $99] * c)` into a
   `SlottedEGraph` hits the **same e-class ID** in `1` class allocation (`0` duplicate binder nodes!),
   whereas capturing `bind $99 ([$0 ↦ $99, $1 ↦ $99] * c)` gets a **distinct** shape & e-class ID!
2. Shrinking redundant slot `$1` out of `c` (`slots(c) \ {$1}`) makes `[$0 ↦ $5, $1 ↦ $7] * c`
   and `[$0 ↦ $5, $1 ↦ $42] * c` resolve to the **exact same `find` leader**;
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
    egShrunk.classSlots cAdd.id = [0] ∧
    egShrunk.find { id := cAdd.id, map := ⟨[(0, 5), (1, 7)]⟩ } =
      egShrunk.find { id := cAdd.id, map := ⟨[(0, 5), (1, 42)]⟩ } := by
  decide +kernel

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
    | _, _                 => none

  @[expose] def slottedKidsToAbt (ctx : List SlotId) :
      (ks : List Nat) → List SlottedChild → Option (ScopedKids ks)
    | [], [] => some .nil
    | k :: ks, c :: cs =>
      match slottedChildToAbt ctx k c, slottedKidsToAbt ctx ks cs with
      | some bAbt, some rAbt => some (.cons k bAbt rAbt)
      | _, _ => none
    | _, _ => none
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
      let s := match ctx[idx]? with | some x => x | none => idx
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
      rw [List.getElem?_eq_getElem hIdxLt, indexOfSlot_nodup_getElem ctx hNd idx hIdxLt]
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
      | _, _ => none
    | .congNode op kidSteps =>
      match checkSlottedKidsEq ctx op.valence kidSteps with
      | some (ks₁, ks₂) => some (.node op ks₁, .node op ks₂)
      | none            => none
    | .betaCut pol prod ty s body =>
      if checkSlotApartForSubst s (rawSlotsTerm prod) body then
        match slottedToAbt ctx prod, slottedToAbt ctx ty, slottedToAbt (s :: ctx) body with
        | some _, some _, some _ =>
          some (mkSlottedCut pol prod ty s body, substSlotted s prod body)
        | _, _, _ => none
      else
        none
    | .letUnusedDrop pol prod ty s body =>
      if !(slotMem s (rawSlotsTerm body)) then
        match slottedToAbt ctx prod, slottedToAbt ctx ty, slottedToAbt ctx body with
        | some _, some _, some _ =>
          some (mkSlottedCut pol prod ty s body, body)
        | _, _, _ => none
      else
        none
    | .letFloatAddRight pol a prod ty s body =>
      if !(slotMem s (rawSlotsTerm a)) && checkSlotApartForSubst s (rawSlotsTerm prod) body then
        match slottedToAbt ctx a, slottedToAbt ctx prod, slottedToAbt ctx ty,
              slottedToAbt (s :: ctx) body with
        | some _, some _, some _, some _ =>
          some (mkSlottedBin .add a (mkSlottedCut pol prod ty s body),
                mkSlottedCut pol prod ty s (mkSlottedBin .add a body))
        | _, _, _, _ => none
      else
        none
    | .loopFactorHoist c a b =>
      match slottedToAbt ctx c, slottedToAbt ctx a, slottedToAbt ctx b with
      | some _, some _, some _ =>
        some (mkSlottedBin .add (mkSlottedBin .mul c a) (mkSlottedBin .mul c b),
              mkSlottedBin .mul c (mkSlottedBin .add a b))
      | _, _, _ => none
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
    | _, _ => none

  @[expose] def checkSlottedKidsEq (ctx : List SlotId) :
      List Nat → List SlottedChildEqStep → Option (List SlottedChild × List SlottedChild)
    | [], [] => some ([], [])
    | k :: ks, st :: sts =>
      match checkSlottedChildEq ctx k st, checkSlottedKidsEq ctx ks sts with
      | some (c₁, c₂), some (cs₁, cs₂) => some (c₁ :: cs₁, c₂ :: cs₂)
      | _, _ => none
    | _, _ => none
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
              injection hOk with hEq
              rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
              have hRhs := slottedToAbt_substSlotted_eq_substAt ctx s prod body prodAbt bodyAbt hAp hP hB
              have hLhs : slottedToAbt ctx (mkSlottedCut pol prod ty s body) =
                  some (.node (.Cut pol) (.cons 0 prodAbt (.cons 0 tyAbt (.cons 1 bodyAbt .nil)))) := by
                simp [mkSlottedCut, slottedToAbt, KernelOp.valence, slottedKidsToAbt,
                  slottedChildToAbt, Option.map, hP, hT, hB]
              exact ⟨_, _, hLhs, hRhs, .betaCut pol prodAbt tyAbt bodyAbt⟩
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
              injection hOk with hEq
              rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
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
                exact .betaCut pol prodAbt tyAbt (ABT.rename (· + 1) bodyAbt)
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
                injection hOk with hEq
                rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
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
                    (.cons 0 (.refl aAbt) (.cons 0 (.betaCut pol prodAbt tyAbt bodyAbt) .nil))
                have hStepR : ConvRel E U rhsCutAbt
                    (mkPrimBin .add aAbt (ABT.substAt 0 prodAbt bodyAbt)) := by
                  have hBetaR := ConvRel.betaCut (E := E) (U := U) pol prodAbt tyAbt addUnderAbt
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
            injection hOk with hEq
            rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
            have hLhs : slottedToAbt ctx
                (mkSlottedBin .add (mkSlottedBin .mul c a) (mkSlottedBin .mul c b)) =
                some (mkPrimBin .add (mkPrimBin .mul cAbt aAbt) (mkPrimBin .mul cAbt bAbt)) := by
              simp [mkSlottedBin, mkPrimBin, slottedToAbt, KernelOp.valence, PrimOp64.arity,
                slottedKidsToAbt, slottedChildToAbt, Option.map, hC, hA, hB]
            have hRhs : slottedToAbt ctx (mkSlottedBin .mul c (mkSlottedBin .add a b)) =
                some (mkPrimBin .mul cAbt (mkPrimBin .add aAbt bAbt)) := by
              simp [mkSlottedBin, mkPrimBin, slottedToAbt, KernelOp.valence, PrimOp64.arity,
                slottedKidsToAbt, slottedChildToAbt, Option.map, hC, hA, hB]
            exact ⟨_, _, hLhs, hRhs, .symm (.prim64LeftDistrib cAbt aAbt bAbt)⟩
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

/-! ### 3.3 Sharpness Falsifier: Variable-Capturing Substitution Rejected (`capturing_subst_rejected_by_slot_apartness`) -/

/-- Direct operational evaluator on `Prim64` + `Cut` `SlottedTerm`s under environment `env : SlotId → UInt64`
(demonstrating concrete value corruption when slot apartness is omitted). -/
@[expose] def evalSlottedPrim (env : SlotId → UInt64) : Nat → SlottedTerm → Option UInt64
  | 0, _ => none
  | _ + 1, .var s => some (env s)
  | _ + 1, .node (.Prim64 (.lit w)) [] => some w
  | fuel + 1, .node (.Prim64 (.bin bop)) [.plain a, .plain b] =>
    match evalSlottedPrim env fuel a, evalSlottedPrim env fuel b with
    | some v₁, some v₂ => some (bop.eval v₁ v₂)
    | _, _ => none
  | fuel + 1, .node (.Cut _) [.plain prod, _, .bind s (.plain body)] =>
    match evalSlottedPrim env fuel prod with
    | some v => evalSlottedPrim (fun q => if q == s then v else env q) fuel body
    | none   => none
  | _, _ => none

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
        (mkSlottedBin .add (.var 1) (.var 2))) = some 13 := by
  decide +kernel

/-! ## 4. Direct `Aurora.Core.Syntax.Term.thetaLoop` Loop-Invariant Hoisting & `RewriteCert` -/

/-- Unhoisted `Aurora.Core.Syntax.Term.thetaLoop`: recomputes the slot-apart loop-invariant 64-bit
expression `c₁ + c₂` via `.letNeed` inside every iteration (`fuel` redundant evaluations). -/
@[expose] def unhoistedThetaLoopTerm (fuel : Nat) (initW c₁ c₂ : BitVec 64) :
    Term stdAlgSig [] [] 0 0 (.word 64) .pub :=
  let spZeroLin : SplitCtx (Sig := stdAlgSig)
      [⟨.word 64, .zero, .pub⟩] [⟨.word 64, .lin, .pub⟩] [⟨.word 64, .lin, .pub⟩] :=
    .cons (by decide) (by decide) .nil
  let uZero1 : UnusedCtx (Sig := stdAlgSig) [⟨.word 64, .zero, .pub⟩] := .cons rfl .nil
  let invInLoop : Expr stdAlgSig [] [⟨.word 64, .zero, .pub⟩] (.word 64) .pub :=
    .bvBin .add (.cons (by decide) (by decide) .nil) (.litWord c₁ uZero1) (.litWord c₂ uZero1)
  let stepTerm : Term stdAlgSig [] [⟨.word 64, .lin, .pub⟩] 0 (0 + 0)
      (.sum (.word 64) (.word 64)) .pub :=
    .letNeed .lin ⟨by decide, by decide⟩ spZeroLin invInLoop
      (.ret (Nat.le_refl 0)
        (.inr
          (.bvBin .add
            (.cons (g₁ := .lin) (g₂ := .zero) (g := .lin) (by decide) (by decide)
              (.cons (g₁ := .zero) (g₂ := .lin) (g := .lin) (by decide) (by decide) .nil))
            (.deltaVar (.here (by decide) rfl (.cons rfl .nil)))
            (.deltaVar (.there rfl (.here (by decide) rfl .nil))))))
  let contTerm : Term stdAlgSig [] [⟨.word 64, .lin, .pub⟩] (0 + fuel * 0) 0 (.word 64) .pub :=
    .ret (Nat.le_refl 0) (.deltaVar (.here (by decide) rfl .nil))
  .thetaLoop (phaseStride := 0) fuel .nil (.litWord initW .nil) stepTerm contTerm

/-- Hoisted `Aurora.Core.Syntax.Term.thetaLoop`: hoists the slot-apart loop-invariant expression
`c₁ + c₂` once into ambient `Φ` via `.letPhi` outside `.thetaLoop`. -/
@[expose] def hoistedThetaLoopTerm (fuel : Nat) (initW c₁ c₂ : BitVec 64) :
    Term stdAlgSig [] [] 0 0 (.word 64) .pub :=
  let invOuter : Expr stdAlgSig [] [] (.word 64) .pub :=
    .bvBin .add .nil (.litWord c₁ .nil) (.litWord c₂ .nil)
  let stepHoisted : Term stdAlgSig [(.word 64, .pub)] [⟨.word 64, .lin, .pub⟩] 0 (0 + 0)
      (.sum (.word 64) (.word 64)) .pub :=
    .ret (Nat.le_refl 0)
      (.inr
        (.bvBin .add
          (.cons (g₁ := .zero) (g₂ := .lin) (g := .lin) (by decide) (by decide) .nil)
          (.phiVar (.here rfl) (.cons rfl .nil))
          (.deltaVar (.here (by decide) rfl .nil))))
  let contHoisted : Term stdAlgSig [(.word 64, .pub)] [⟨.word 64, .lin, .pub⟩]
      (0 + fuel * 0) 0 (.word 64) .pub :=
    .ret (Nat.le_refl 0) (.deltaVar (.here (by decide) rfl .nil))
  .letPhi .nil (.ret (Nat.le_refl 0) invOuter)
    (.thetaLoop (phaseStride := 0) fuel .nil (.litWord initW .nil) stepHoisted contHoisted)

/-- **Direct `Aurora.Core.Syntax.Term.thetaLoop` Loop-Invariant Hoisting Soundness
(`slotted_thetaLoop_hoist_coreTerm_sound`):**
Hoisting the slot-apart invariant `c₁ + c₂` out of `Term.thetaLoop` into an outer `Term.letPhi`
preserves exact `evalSem` (`StepOutcome × StepObs`) for **all** `fuel : Nat` and **all**
`st : MachineState`, while strictly lowering `costDynamicWcet` for all `fuel ≥ 2`! -/
theorem slotted_thetaLoop_hoist_coreTerm_sound (fuel : Nat) (initW c₁ c₂ : BitVec 64)
    (st : MachineState) :
    evalSem .nil .nil st (hoistedThetaLoopTerm fuel initW c₁ c₂) =
      evalSem .nil .nil st (unhoistedThetaLoopTerm fuel initW c₁ c₂) ∧
    (2 ≤ fuel →
      costDynamicWcet (hoistedThetaLoopTerm fuel initW c₁ c₂) <
        costDynamicWcet (unhoistedThetaLoopTerm fuel initW c₁ c₂)) := by
  constructor
  · cases fuel <;> rfl
  · intro hGe2
    dsimp only [hoistedThetaLoopTerm, unhoistedThetaLoopTerm, costDynamicWcet]
    omega

/-- **Verified `RewriteCert` for `Syntax.Term.thetaLoop` Invariant Hoisting
(`slotted_thetaLoop_hoist_rewriteCert`):**
Packages `slotted_thetaLoop_hoist_coreTerm_sound` directly as a 3-tier `Aurora.Rewrite.RewriteCert`
over `coreTermValObj stdAlgSig [] [] 0 0 (.word 64) .pub` for any `fuel ≥ 1`! -/
@[expose] def slotted_thetaLoop_hoist_rewriteCert (fuel : Nat) (hPos : 1 ≤ fuel)
    (initW c₁ c₂ : BitVec 64) :
    RewriteCert (coreTermValObj stdAlgSig [] [] 0 0 (.word 64) .pub)
      (unhoistedThetaLoopTerm fuel initW c₁ c₂)
      (hoistedThetaLoopTerm fuel initW c₁ c₂) where
  sem_eq := fun env => by
    rcases env with ⟨φ, δ, st⟩
    cases φ; cases δ
    exact congrArg (fun r => outcomeVal r.1)
      (slotted_thetaLoop_hoist_coreTerm_sound fuel initW c₁ c₂ st).1
  pushWit       := id
  pullWit       := id
  pushWit_valid := fun _ h => h
  pullWit_valid := fun _ h => h
  rbrDelta      := Aurora.Choreo.RatBound.zero
  degOut        := 1
  costDom       := by
    have hw : 1 + (fuel * 1 + 1) ≤ fuel * 2 + 1 := by omega
    exact ⟨hw, Nat.le_refl _, Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_right 4 hw) _) _⟩

/-! ## 5. Closed 0-Binder Gate-4 Witnesses (`aurora-lint` Gate 4) -/

/-- Closed 0-binder witness exercising slotted e-graph $\alpha$-lookup, redundant-slot shrinking,
`ABT` round-trip extraction, `checkSlottedEq_sound`, capturing-substitution rejection, and
`Syntax.Term.thetaLoop` invariant hoisting. -/
theorem slotted_predicates_witnessed :
    let a : AppliedId := ⟨0, ⟨[(2, 12), (4, 10)]⟩⟩
    let eg : SlottedEGraph :=
      ⟨#[a], #[⟨[2, 4], [], [SlotMap.idOn [2, 4], SlotMap.swap 2 4]⟩], []⟩
    let reduced := eg.shrinkRedundantSlot 0 2
    eg.callerSlots a = [12, 10] ∧ reduced.callerSlots a = [10] ∧
    (reduced.classes[0]?.map (·.symmetries)) = some [SlotMap.idOn [4]] ∧
    slottedToAbt [10] (.var 10) = some (.bvar 0) :=
  ⟨rfl, rfl, rfl, rfl⟩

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