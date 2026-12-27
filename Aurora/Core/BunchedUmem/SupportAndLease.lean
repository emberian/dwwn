module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.BunchedUmem.PatriciaSplit

public section

namespace Aurora.Core.Umem

/-! ## 5. Nibble-Path Support `SupportSet` & Deterministic $O(|S|)$ Context Splitting -/

/-- Finite set of nibble paths specifying the spatial support `supp_*(e)` of an open `L` term. -/
abbrev SupportSet := List NibPath

/-- True iff `[] ∈ S` (the root of the current subtree is directly selected). -/
@[expose] def hasRootPath (S : SupportSet) : Bool :=
  S.any List.isEmpty

/-- Brzozowski path derivative `i⁻¹ S = { rest | (i :: rest) ∈ S }` for nibble child `i : Fin 16`. -/
@[expose] def stepSupport (i : Nib) (S : SupportSet) : SupportSet :=
  S.filterMap fun p =>
    match p with
    | [] => none
    | j :: rest => if j = i then some rest else none

/-- Whether path `p` lies inside the selected cone of `S` (`S` selects a prefix of `p` or `p` itself). -/
@[expose] def pathSelected (S : SupportSet) : NibPath → Bool
  | [] => hasRootPath S
  | i :: rest => hasRootPath S || pathSelected (stepSupport i S) rest

private theorem pathSelected_nil_support : (p : NibPath) → pathSelected [] p = false
  | [] => rfl
  | _ :: rest => pathSelected_nil_support rest

/-- Query the exclusive leaf (`ExclKind`) located at nibble path `p` in `v`, if any. -/
@[expose] def exclAt (p : NibPath) (v : UmemView) : Option ExclKind :=
  match p with
  | [] =>
    match v with
    | .exclLeaf k => some k
    | .hole | .roSensory _ | .capNode _ _ _ _ => none
  | i :: rest =>
    match v with
    | .capNode _ _ _ slots => exclAt rest (slots i)
    | .hole | .roSensory _ | .exclLeaf _ => none

@[simp] theorem exclAt_hole (p : NibPath) : exclAt p .hole = none := by
  cases p <;> rfl

@[simp] theorem exclAt_roSensory (p : NibPath) (d : ByteArray) :
    exclAt p (.roSensory d) = none := by
  cases p <;> rfl

@[simp] theorem exclAt_pcmCore (p : NibPath) (v : UmemView) : exclAt p (pcmCore v) = none := by
  induction v generalizing p with
  | hole | roSensory _ | exclLeaf _ =>
    cases p <;> rfl
  | capNode _ _ _ _ ih =>
    cases p with
    | nil => rfl
    | cons i rest => exact ih i rest

/-- Strip compressed guard prefix `g` from every path in `SupportSet` `S`:
- paths extending `g` (`p = g ++ rest`) yield `rest`;
- paths that are prefixes of `g` (`g = p ++ tail`) select the entire guarded node (`[]`);
- divergent paths are pruned in $O(|S|)$. -/
@[expose] def stripSupportPrefix (g : NibPath) (S : SupportSet) : SupportSet :=
  S.filterMap fun p =>
    match stripGuardNibs g p with
    | some rest => some rest
    | none =>
      match stripGuardNibs p g with
      | some _ => some []
      | none => none

/-- Guard-stripping $O(|S|)$ left support projection (`guardedRestrictView`):
strips `(guardBits, guardLen)` compressed guard prefixes at every `.capNode` before recursing,
short-circuiting immediately to `.hole` on disjoint guard cones. -/
@[expose] def guardedRestrictView (S : SupportSet) (Δ : UmemView) : UmemView :=
  match S with
  | [] => .hole
  | _ :: _ =>
    match Δ with
    | .hole => .hole
    | .roSensory d => .roSensory d
    | .exclLeaf k => if hasRootPath S then .exclLeaf k else .hole
    | .capNode gb gl bank slots =>
      let S' := stripSupportPrefix (guardBitsToNibs gb gl) S
      if S'.isEmpty then
        .hole
      else if hasRootPath S' then
        .capNode gb gl bank slots
      else
        .capNode gb gl bank (fun i => guardedRestrictView (stepSupport i S') (slots i))

/-- Guard-stripping $O(|S|)$ right complement projection (`guardedComplementView`):
strips `(guardBits, guardLen)` compressed guard prefixes at every `.capNode`, preserving disjoint
guarded subtrees untouched in $O(|S|)$ and retaining persistent `.roSensory` via `pcmCore`. -/
@[expose] def guardedComplementView (S : SupportSet) (Δ : UmemView) : UmemView :=
  match S with
  | [] => Δ
  | _ :: _ =>
    match Δ with
    | .hole => .hole
    | .roSensory d => .roSensory d
    | .exclLeaf k => if hasRootPath S then .hole else .exclLeaf k
    | .capNode gb gl bank slots =>
      let S' := stripSupportPrefix (guardBitsToNibs gb gl) S
      if S'.isEmpty then
        .capNode gb gl bank slots
      else if hasRootPath S' then
        pcmCore (.capNode gb gl bank slots)
      else
        .capNode gb gl bank (fun i => guardedComplementView (stepSupport i S') (slots i))

-- Match the exclusive lookup's constructive case split.
set_option backward.match.sparseCases false in
/-- Persistent leaf lookup uses the kernel's compressed radix addresses. -/
@[expose] def guardedSensoryAt (p : NibPath) (v : UmemView) : Option ByteArray :=
  match resolveGuardedView p v with
  | some (.roSensory d) => some d
  | _ => none

/-- When `p` resolves, through any guards, to a persistent `.roSensory` mount of `v`, removing the
support `[p]` from `v` leaves `v` unchanged: a persistent read consumes nothing. -/
theorem resolveGuardedView_roSensory_complement_self (p : NibPath) (v : UmemView) (d : ByteArray)
    (h : resolveGuardedView p v = some (.roSensory d)) :
    guardedComplementView [p] v = v := by
  induction v generalizing p with
  | hole => cases h
  | roSensory _ => rfl
  | exclLeaf _ =>
    unfold resolveGuardedView at h
    split at h <;> cases h
  | capNode gb gl bank slots ih =>
    unfold resolveGuardedView at h
    cases hp : stripGuardNibs (guardBitsToNibs gb gl) p with
    | none => rw [hp] at h; cases h
    | some rem =>
      rw [hp] at h
      cases rem with
      | nil => cases h
      | cons idx rest =>
        have hs : stripSupportPrefix (guardBitsToNibs gb gl) [p] = [idx :: rest] := by
          simp [stripSupportPrefix, hp]
        simp only [guardedComplementView, hs, List.isEmpty, hasRootPath, List.any,
          Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        apply congrArg (UmemView.capNode gb gl bank)
        funext i
        have h' : resolveGuardedView rest (slots idx) = some (.roSensory d) := h
        if hi : i = idx then
          rw [hi]
          have hStep : stepSupport idx [idx :: rest] = [rest] := by
            simp [stepSupport]
          rw [hStep]
          exact ih idx rest h'
        else
          have hStep : stepSupport i [idx :: rest] = [] := by
            simp [stepSupport, Ne.symm hi]
          rw [hStep]
          simp [guardedComplementView]

/-- A persistent sensory read at `p` leaves `guardedComplementView [p] v = v`, so `evalLeaf` can
return `v` itself instead of rebuilding the slot closures along `p`. -/
theorem guardedSensoryAt_complement_self (p : NibPath) (v : UmemView) (d : ByteArray)
    (h : guardedSensoryAt p v = some d) :
    guardedComplementView [p] v = v := by
  unfold guardedSensoryAt at h
  cases hv : resolveGuardedView p v with
  | none => rw [hv] at h; cases h
  | some node =>
    rw [hv] at h
    cases node with
    | roSensory d' =>
      exact resolveGuardedView_roSensory_complement_self p v d' hv
    | hole | exclLeaf _ | capNode _ _ _ _ => cases h

/-- **Exact Spatial Split Validity for Guard-Stripping Support Projections (`guardedSplitView_support_valid`).** -/
theorem guardedSplitView_support_valid (S : SupportSet) (Δ : UmemView) :
    SplitView Δ (guardedRestrictView S Δ) (guardedComplementView S Δ) := by
  induction Δ generalizing S with
  | hole =>
    cases S <;> rfl
  | roSensory d =>
    cases S with
    | nil => rfl
    | cons _ _ => exact roSensory_idempotent d
  | exclLeaf k =>
    cases S with
    | nil => rfl
    | cons q qs =>
      dsimp only [SplitView, guardedRestrictView, guardedComplementView]
      cases hasRootPath (q :: qs) <;> rfl
  | capNode gb gl bank slots ih =>
    cases S with
    | nil => rfl
    | cons q qs =>
      dsimp only [SplitView, guardedRestrictView, guardedComplementView]
      cases (stripSupportPrefix (guardBitsToNibs gb gl) (q :: qs)).isEmpty with
      | true => simp only [↓reduceIte]; rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hasRootPath (stripSupportPrefix (guardBitsToNibs gb gl) (q :: qs)) with
        | true => exact viewOp_self_pcmCore (.capNode gb gl bank slots)
        | false =>
          exact viewOp_capNode_of_slots gb gl bank _ _ slots
            (fun i => ih i (stepSupport i (stripSupportPrefix (guardBitsToNibs gb gl) (q :: qs))))

private theorem mem_stripSupportPrefix_of_strip {g p rest : NibPath} {S : SupportSet}
    (hMem : p ∈ S) (hStrip : stripGuardNibs g p = some rest) :
    rest ∈ stripSupportPrefix g S := by
  unfold stripSupportPrefix
  rw [List.mem_filterMap]
  exact ⟨p, hMem, by simp [hStrip]⟩

private theorem mem_stepSupport_of_cons {i : Nib} {rest : NibPath} {S : SupportSet}
    (hMem : (i :: rest) ∈ S) : rest ∈ stepSupport i S := by
  unfold stepSupport
  rw [List.mem_filterMap]
  exact ⟨i :: rest, hMem, by simp⟩

private theorem hasRootPath_of_nil_mem {S : SupportSet} (hMem : [] ∈ S) :
    hasRootPath S = true := by
  unfold hasRootPath
  exact List.any_eq_true.mpr ⟨[], hMem, rfl⟩

/-- Selected exclusive paths under compressed guards are preserved in `guardedRestrictView`
and removed from `guardedComplementView`. -/
theorem guardedExclAt_guardedRestrictView_selected (S : SupportSet) (Δ : UmemView)
    (p : NibPath) (k : ExclKind)
    (hIn : p ∈ S) (hAt : guardedExclAt p Δ = some k) :
    guardedExclAt p (guardedRestrictView S Δ) = some k ∧
    guardedExclAt p (guardedComplementView S Δ) = none := by
  induction Δ generalizing S p with
  | hole => cases hAt
  | roSensory d =>
    unfold guardedExclAt resolveGuardedView at hAt
    cases p <;> cases hAt
  | exclLeaf k' =>
    cases S with
    | nil => cases hIn
    | cons q qs =>
      unfold guardedExclAt resolveGuardedView at hAt
      cases p with
      | nil =>
        have hRoot : hasRootPath (q :: qs) = true := hasRootPath_of_nil_mem hIn
        simp only [guardedRestrictView, guardedComplementView, hRoot, ↓reduceIte]
        exact ⟨hAt, rfl⟩
      | cons _ _ => cases hAt
  | capNode gb gl bank slots ih =>
    cases S with
    | nil => cases hIn
    | cons q qs =>
      unfold guardedExclAt resolveGuardedView at hAt
      cases hStrip : stripGuardNibs (guardBitsToNibs gb gl) p with
      | none => rw [hStrip] at hAt; cases hAt
      | some rem =>
        rw [hStrip] at hAt
        cases rem with
        | nil => cases hAt
        | cons idx rest =>
          let S' := stripSupportPrefix (guardBitsToNibs gb gl) (q :: qs)
          have hRemIn : (idx :: rest) ∈ S' := mem_stripSupportPrefix_of_strip hIn hStrip
          have hNotEmpty : S'.isEmpty = false := by
            cases hS' : S' with
            | nil => rw [hS'] at hRemIn; cases hRemIn
            | cons _ _ => rfl
          unfold guardedRestrictView guardedComplementView
          dsimp only
          change guardedExclAt p (if S'.isEmpty then .hole
              else if hasRootPath S' then .capNode gb gl bank slots
              else .capNode gb gl bank (fun i => guardedRestrictView (stepSupport i S') (slots i))) = some k ∧
            guardedExclAt p (if S'.isEmpty then .capNode gb gl bank slots
              else if hasRootPath S' then pcmCore (.capNode gb gl bank slots)
              else .capNode gb gl bank (fun i => guardedComplementView (stepSupport i S') (slots i))) = none
          rw [hNotEmpty]
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hRoot : hasRootPath S' with
          | true =>
            simp only [↓reduceIte]
            refine ⟨?_, guardedExclAt_pcmCore p (.capNode gb gl bank slots)⟩
            unfold guardedExclAt resolveGuardedView
            rw [hStrip]
            exact hAt
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hSub := ih idx (stepSupport idx S') rest (mem_stepSupport_of_cons hRemIn) hAt
            constructor
            · unfold guardedExclAt resolveGuardedView
              rw [hStrip]
              exact hSub.1
            · unfold guardedExclAt resolveGuardedView
              rw [hStrip]
              exact hSub.2

/-- Public projections share the same guard semantics as resolution. -/
abbrev restrictView := guardedRestrictView
abbrev complementView := guardedComplementView

private theorem support_any_or (S : SupportSet) (f g : NibPath → Bool) :
    (S.any f || S.any g) = S.any (fun p => f p || g p) := by
  induction S with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.any_cons, ← ih]
    ac_rfl

private theorem selected_iff_strip (S : SupportSet) (p : NibPath) :
    pathSelected S p = S.any (fun q => (stripGuardNibs q p).isSome) := by
  induction p generalizing S with
  | nil =>
    rw [pathSelected, hasRootPath]
    apply congrArg (List.any S)
    funext q
    cases q <;> rfl
  | cons i rest ih =>
    rw [pathSelected, ih, hasRootPath, stepSupport, List.any_filterMap, support_any_or]
    apply congrArg (List.any S)
    funext q
    cases q with
    | nil => rfl
    | cons j qs =>
      by_cases h : j = i <;> simp [stripGuardNibs, Fin.val_inj, h]

private theorem selected_strip_guard (g p : NibPath) (S : SupportSet) :
    pathSelected S (g ++ p) = pathSelected (stripSupportPrefix g S) p := by
  rw [selected_iff_strip, selected_iff_strip, stripSupportPrefix, List.any_filterMap]
  apply congrArg (List.any S)
  funext q
  induction g generalizing q with
  | nil => rfl
  | cons i gs ih =>
    cases q with
    | nil => rfl
    | cons j qs =>
      by_cases h : j = i
      · subst j
        simpa only [List.cons_append, stripGuardNibs, ↓reduceIte] using ih qs
      · simp [stripGuardNibs, Fin.val_inj, h, Ne.symm h]

theorem guardedExclAt_capNode (p : NibPath) (gb gl bank : Nat) (s : Fin 16 → UmemView) :
    guardedExclAt p (.capNode gb gl bank s) =
      match stripGuardNibs (guardBitsToNibs gb gl) p with
      | some (i :: r) => guardedExclAt r (s i)
      | _ => none := by
  rw [guardedExclAt, resolveGuardedView]
  cases stripGuardNibs (guardBitsToNibs gb gl) p with
  | none => rfl
  | some r => cases r <;> rfl

/-- Exact ownership partition for physical paths including every compressed guard. -/
theorem guardedExclAt_support (S : SupportSet) (v : UmemView) (p : NibPath) :
    guardedExclAt p (guardedRestrictView S v) =
      (if pathSelected S p then guardedExclAt p v else none) ∧
    guardedExclAt p (guardedComplementView S v) =
      (if pathSelected S p then none else guardedExclAt p v) := by
  induction v generalizing S p with
  | hole => cases S <;> cases pathSelected _ p <;> exact ⟨rfl, rfl⟩
  | roSensory d =>
    cases S <;> cases p <;>
      simp [guardedExclAt, guardedRestrictView, guardedComplementView, resolveGuardedView]
  | exclLeaf k =>
    cases S with
    | nil => rw [pathSelected_nil_support]; exact ⟨rfl, rfl⟩
    | cons q qs =>
      cases p <;> cases h : hasRootPath (q :: qs) <;>
        simp [guardedExclAt, guardedRestrictView, guardedComplementView, pathSelected, h,
          resolveGuardedView]
  | capNode gb gl bank s ih =>
    cases S with
    | nil => rw [pathSelected_nil_support]; exact ⟨rfl, rfl⟩
    | cons q qs =>
      dsimp only [guardedRestrictView, guardedComplementView]
      generalize hS : stripSupportPrefix (guardBitsToNibs gb gl) (q :: qs) = T
      cases hp : stripGuardNibs (guardBitsToNibs gb gl) p with
      | none =>
        split <;> (repeat' split) <;>
          simp only [guardedExclAt_pcmCore, guardedExclAt_capNode, hp, and_true, and_self] <;> rfl
      | some r =>
        have hSel : pathSelected (q :: qs) p = pathSelected T r := by
          rw [stripGuardNibs_eq_some_imp _ _ _ hp, selected_strip_guard, hS]
        rw [hSel]
        cases T with
        | nil => rw [pathSelected_nil_support]; exact ⟨rfl, rfl⟩
        | cons a as =>
          simp only [List.isEmpty, Bool.false_eq_true, ↓reduceIte]
          cases hR : hasRootPath (a :: as) with
          | true =>
            have sel : pathSelected (a :: as) r = true := by cases r <;> simp [pathSelected, hR]
            simp only [sel, ↓reduceIte, guardedExclAt_pcmCore, and_self]
          | false =>
            cases r with
            | nil => simp [guardedExclAt_capNode, hp, pathSelected, hR]
            | cons i rest =>
              simp only [Bool.false_eq_true, ↓reduceIte, guardedExclAt_capNode, hp,
                pathSelected, hR, Bool.false_or]
              exact ih i (stepSupport i (a :: as)) rest

theorem exclAt_restrictView (S : SupportSet) (v : UmemView) (p : NibPath) :
    guardedExclAt p (restrictView S v) = (if pathSelected S p then guardedExclAt p v else none) :=
  (guardedExclAt_support S v p).1

theorem exclAt_complementView (S : SupportSet) (v : UmemView) (p : NibPath) :
    guardedExclAt p (complementView S v) = (if pathSelected S p then none else guardedExclAt p v) :=
  (guardedExclAt_support S v p).2

theorem splitView_support_valid (S : SupportSet) (v : UmemView) :
    SplitView v (restrictView S v) (complementView S v) :=
  guardedSplitView_support_valid S v

theorem guardedExclAt_hole (p : NibPath) : guardedExclAt p .hole = none := rfl
theorem guardedExclAt_roSensory (p : NibPath) (d : ByteArray) :
    guardedExclAt p (.roSensory d) = none := by cases p <;> rfl

/-- Slot-indexed clients can still use structural induction on the radix
tree. Guard nibbles in a resolved address do not occupy physical slots. -/
theorem guardedExclAt_slot_witness (v : UmemView) (p : NibPath) (k : ExclKind)
    (h : guardedExclAt p v = some k) : ∃ q, exclAt q v = some k := by
  induction v generalizing p with
  | hole => cases h
  | roSensory d => rw [guardedExclAt_roSensory] at h; cases h
  | exclLeaf a =>
    cases p with
    | nil => exact ⟨[], h⟩
    | cons => cases h
  | capNode gb gl bank slots ih =>
    rw [guardedExclAt_capNode] at h
    cases hStrip : stripGuardNibs (guardBitsToNibs gb gl) p with
    | none => rw [hStrip] at h; cases h
    | some r =>
      rw [hStrip] at h
      cases r with
      | nil => cases h
      | cons i rest =>
        obtain ⟨q, hq⟩ := ih i rest h
        exact ⟨i :: q, hq⟩

/-- Fundamental non-duplication partition law: across ANY valid `SplitView Δ Δ₁ Δ₂`, every path
`p` either holds no exclusive leaf in `Δ, Δ₁, Δ₂`, or routes `Δ`'s exclusive leaf to *exactly one*
of `Δ₁` or `Δ₂`. -/
theorem splitView_exclAt_partition (p : NibPath) {Δ Δ₁ Δ₂ : UmemView}
    (hSplit : SplitView Δ Δ₁ Δ₂) :
    match guardedExclAt p Δ with
    | none => guardedExclAt p Δ₁ = none ∧ guardedExclAt p Δ₂ = none
    | some k =>
      (guardedExclAt p Δ₁ = some k ∧ guardedExclAt p Δ₂ = none) ∨
      (guardedExclAt p Δ₁ = none ∧ guardedExclAt p Δ₂ = some k) := by
  induction Δ₁ generalizing p Δ Δ₂ with
  | hole =>
    injection hSplit with hEq
    subst hEq
    rw [guardedExclAt_hole p]
    cases guardedExclAt p Δ₂ with
    | none => exact ⟨rfl, rfl⟩
    | some _ => exact Or.inr ⟨rfl, rfl⟩
  | roSensory d₁ =>
    cases Δ₂ with
    | hole =>
      injection hSplit with hEq
      subst hEq
      rw [guardedExclAt_roSensory p d₁, guardedExclAt_hole p]
      exact ⟨rfl, rfl⟩
    | roSensory d₂ =>
      if hd : d₁ = d₂ then
        subst hd
        have hIdem := roSensory_idempotent d₁
        unfold SplitView at hSplit
        rw [hIdem] at hSplit
        injection hSplit with hEq
        subst hEq
        rw [guardedExclAt_roSensory p d₁]
        exact ⟨rfl, rfl⟩
      else
        simp only [SplitView, viewOp, hd, ↓reduceIte] at hSplit
        cases hSplit
    | exclLeaf _ | capNode _ _ _ _ => cases hSplit
  | exclLeaf k =>
    cases Δ₂ with
    | hole =>
      injection hSplit with hEq
      subst hEq
      cases p with
      | nil => exact Or.inl ⟨rfl, rfl⟩
      | cons _ _ => exact ⟨rfl, rfl⟩
    | roSensory _ | exclLeaf _ | capNode _ _ _ _ => cases hSplit
  | capNode gb₁ gl₁ b₁ s₁ ih =>
    cases Δ₂ with
    | hole =>
      injection hSplit with hEq
      subst hEq
      cases guardedExclAt p (.capNode gb₁ gl₁ b₁ s₁) with
      | none => exact ⟨rfl, rfl⟩
      | some _ => exact Or.inl ⟨rfl, rfl⟩
    | roSensory _ | exclLeaf _ => cases hSplit
    | capNode gb₂ gl₂ b₂ s₂ =>
      obtain ⟨rfl, rfl, rfl, s, hSlots, rfl⟩ :=
        (viewOp_capNode_eq_some_iff gb₁ gl₁ b₁ s₁ gb₂ gl₂ b₂ s₂ Δ).mp hSplit
      simp only [guardedExclAt_capNode]
      cases stripGuardNibs (guardBitsToNibs gb₁ gl₁) p with
      | none => exact ⟨rfl, rfl⟩
      | some r =>
        cases r with
        | nil => exact ⟨rfl, rfl⟩
        | cons i rest => exact ih i rest (hSlots i)

/-- **Deterministic $O(|S|)$ Context Splitting Without QTT Search (`splitView_of_support`):**
For any support set `S` and bunched view `Δ`:
1. `(restrictView S Δ, complementView S Δ)` forms a valid `SplitView Δ` in $O(|S|)$ steps;
2. `restrictView S Δ` and `complementView S Δ` partition every exclusive leaf of `Δ` according to
   `pathSelected S`; and
3. **Uniqueness:** any `SplitView Δ Δ₁ Δ₂` whose left exclusive support agrees with `S` has the
   **exact same** exclusive ownership map `(guardedExclAt p Δ₁, guardedExclAt p Δ₂)` at every path `p : NibPath`
   as `(restrictView S Δ, complementView S Δ)`. -/
theorem splitView_of_support (S : SupportSet) (Δ : UmemView) :
    SplitView Δ (restrictView S Δ) (complementView S Δ) ∧
    (∀ p : NibPath,
      guardedExclAt p (restrictView S Δ) = (if pathSelected S p then guardedExclAt p Δ else none) ∧
      guardedExclAt p (complementView S Δ) = (if pathSelected S p then none else guardedExclAt p Δ)) ∧
    (∀ (Δ₁ Δ₂ : UmemView),
      SplitView Δ Δ₁ Δ₂ →
      (∀ p : NibPath, (guardedExclAt p Δ₁).isSome = (pathSelected S p && (guardedExclAt p Δ).isSome)) →
      ∀ p : NibPath,
        guardedExclAt p Δ₁ = guardedExclAt p (restrictView S Δ) ∧
        guardedExclAt p Δ₂ = guardedExclAt p (complementView S Δ)) := by
  refine ⟨splitView_support_valid S Δ,
    fun p => ⟨exclAt_restrictView S Δ p, exclAt_complementView S Δ p⟩, ?_⟩
  intro Δ₁ Δ₂ hSplit hSel p
  rw [exclAt_restrictView S Δ p, exclAt_complementView S Δ p]
  have hPart := splitView_exclAt_partition p hSplit
  have hSelP := hSel p
  cases hΔ : guardedExclAt p Δ with
  | none =>
    rw [hΔ] at hPart
    cases pathSelected S p <;> exact hPart
  | some k =>
    rw [hΔ] at hPart hSelP
    cases hS : pathSelected S p with
    | true =>
      rw [hS] at hSelP
      cases hPart with
      | inl hL => exact hL
      | inr hR =>
        rw [hR.1] at hSelP
        cases hSelP
    | false =>
      rw [hS] at hSelP
      cases hPart with
      | inl hL =>
        rw [hL.1] at hSelP
        cases hSelP
      | inr hR => exact hR

/-- Two-Zone Bunched Guarded-Radix Context `Γ = (Φ ; Δ)`:
- `phi`: persistent `;`-zone (`pcmCore phi = phi`), broadcast identically across subterms;
- `delta`: spatial `*`-bunch split deterministically in $O(|S|)$ via `restrictView`/`complementView`. -/
structure BunchedCtx where
  phi       : UmemView
  delta     : UmemView
  phi_pers  : pcmCore phi = phi

namespace BunchedCtx

/-- Deterministic $O(|S|)$ two-zone context split `(Φ ; Δ) ↦ ((Φ ; π_S(Δ)), (Φ ; π_{¬S}(Δ)))`. -/
@[expose] def splitBySupport (S : SupportSet) (Γ : BunchedCtx) : BunchedCtx × BunchedCtx :=
  ( { phi := Γ.phi, delta := restrictView S Γ.delta, phi_pers := Γ.phi_pers }
  , { phi := Γ.phi, delta := complementView S Γ.delta, phi_pers := Γ.phi_pers } )

theorem splitBySupport_valid (S : SupportSet) (Γ : BunchedCtx) :
    let (Γ₁, Γ₂) := splitBySupport S Γ
    Γ₁.phi = Γ.phi ∧ Γ₂.phi = Γ.phi ∧ SplitView Γ.delta Γ₁.delta Γ₂.delta :=
  ⟨rfl, rfl, splitView_support_valid S Γ.delta⟩

end BunchedCtx

theorem BunchedCtx.splitBySupport_compressed_guard :
    let v := UmemView.capNode 1 1 0 (fun i => if i = 2 then .exclLeaf (.soonSlot 5 0) else .hole)
    let parts := BunchedCtx.splitBySupport [[1, 2]] ⟨.hole, v, rfl⟩
    guardedExclAt [1, 2] parts.1.delta = some (.soonSlot 5 0) ∧
    guardedExclAt [1, 2] parts.2.delta = none :=
  ⟨rfl, rfl⟩

/-- 48-byte (`384`-bit, `6 × UInt64`) `[CDHZ25]` QROM collision-resistant digest tuple. -/
abbrev Digest48B := UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64

/-- **Rate-Exact `104 B` Crit-Bit Boundary Node (`CritBitNode104B`):**
- `leftChild` (`48 B`, 6 `UInt64` words)
- `rightChild` (`48 B`, 6 `UInt64` words)
- `critBitAndGuard64` (`8 B`, 1 `UInt64` word packing crit-bit index & guard prefix)
The domain word brings the framed hash input to 112 bytes. -/
structure CritBitNode104B where
  leftChild         : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64
  rightChild        : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64
  critBitAndGuard64 : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- Exact byte size of `CritBitNode104B` (`48 + 48 + 8 = 104`). -/
@[expose] def critBitNode104BBytes : Nat := 48 + 48 + 8

/-- `TurboSHAKE256` sponge rate in bytes (`136 B`, 256-bit security capacity `c = 512 b`). -/
@[expose] def turboShake256RateBytes : Nat := 136

/-- Pack a 12-bit crit-bit index, a four-bit nibble count and up to
12 MSB-first guard nibbles into one metadata word. Leading zeros survive. -/
@[expose] def packCritBitGuard (bit : Fin 4096) (guard : NibPath)
    (_fits : guard.length ≤ 12) : UInt64 :=
  UInt64.ofNat (bit.val + 4096 * (guard.length + 16 * nibsToGuardBits guard))

theorem packCritBitGuard_injective {i j : Fin 4096} {a b : NibPath}
    (ha : a.length ≤ 12) (hb : b.length ≤ 12)
    (h : packCritBitGuard i a ha = packCritBitGuard j b hb) : i = j ∧ a = b := by
  have bound (g : NibPath) (hg : g.length ≤ 12) (n : Fin 4096) :
      n.val + 4096 * (g.length + 16 * nibsToGuardBits g) < 2^64 := by
    have h₁ := Nat.lt_of_lt_of_le (nibsToGuardBits_lt g)
      (Nat.pow_le_pow_right (by decide : 0 < 16) hg)
    omega
  have ht := congrArg UInt64.toNat h
  change (i.val + 4096 * (a.length + 16 * nibsToGuardBits a)) % 2^64 =
    (j.val + 4096 * (b.length + 16 * nibsToGuardBits b)) % 2^64 at ht
  rw [Nat.mod_eq_of_lt (bound a ha i), Nat.mod_eq_of_lt (bound b hb j)] at ht
  have hLen : a.length = b.length := by omega
  have hBits : nibsToGuardBits a = nibsToGuardBits b := by omega
  refine ⟨Fin.ext (by omega), ?_⟩
  have hRestore := guardBitsToNibs_nibsToGuardBits a
  rw [hLen, hBits, guardBitsToNibs_nibsToGuardBits] at hRestore
  exact hRestore.symm

theorem packCritBitGuard_preserves_zero_prefix (bit : Fin 4096) (guard : NibPath)
    (h₀ : (0 :: guard).length ≤ 12) (h₁ : guard.length ≤ 12) :
    packCritBitGuard bit (0 :: guard) h₀ ≠ packCritBitGuard bit guard h₁ := by
  intro hEq
  have hSame : 0 :: guard = guard := (packCritBitGuard_injective h₀ h₁ hEq).2
  have hLen := congrArg List.length hSame
  simp only [List.length_cons] at hLen
  omega

/-- Exact 13-word (`104 B`) length-framed preimage encoding of `CritBitNode104B` for 1-block compression. -/
@[expose] def CritBitNode104B.encodeWords13 (n : CritBitNode104B) : List UInt64 :=
  let (l0, l1, l2, l3, l4, l5) := n.leftChild
  let (r0, r1, r2, r3, r4, r5) := n.rightChild
  [l0, l1, l2, l3, l4, l5, r0, r1, r2, r3, r4, r5, n.critBitAndGuard64]

theorem CritBitNode104B.encodeWords13_length (n : CritBitNode104B) :
    n.encodeWords13.length = 13 := by
  cases n with
  | mk l r g =>
    rcases l with ⟨l0, l1, l2, l3, l4, l5⟩
    rcases r with ⟨r0, r1, r2, r3, r4, r5⟩
    rfl

theorem CritBitNode104B.encodeWords13_injective (n₁ n₂ : CritBitNode104B)
    (h : n₁.encodeWords13 = n₂.encodeWords13) : n₁ = n₂ := by
  cases n₁ with
  | mk l₁ r₁ g₁ =>
    cases n₂ with
    | mk l₂ r₂ g₂ =>
      rcases l₁ with ⟨l0, l1, l2, l3, l4, l5⟩
      rcases r₁ with ⟨r0, r1, r2, r3, r4, r5⟩
      rcases l₂ with ⟨l0', l1', l2', l3', l4', l5'⟩
      rcases r₂ with ⟨r0', r1', r2', r3', r4', r5'⟩
      simp only [CritBitNode104B.encodeWords13, List.cons.injEq, and_true] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl

/-- Construct the boundary record from a compressed branch. -/
@[expose] def CritBitNode104B.ofBranch (left right : Digest48B) (bit : Fin 4096)
    (guard : NibPath) (fits : guard.length ≤ 12) : CritBitNode104B :=
  ⟨left, right, packCritBitGuard bit guard fits⟩

/-- The wire payload is 104 bytes. Its hash input includes the separate
eight-byte domain word "CRITBIT1". -/
@[expose] def CritBitNode104B.preimage (n : CritBitNode104B) : List UInt64 :=
  0x4352495442495431 :: n.encodeWords13

theorem critBitNode104B_fits_single_sponge_rate (n : CritBitNode104B) :
    n.encodeWords13.length * 8 = critBitNode104BBytes ∧
    n.preimage.length * 8 = 112 ∧ n.preimage.length * 8 < turboShake256RateBytes := by
  simp only [CritBitNode104B.preimage, List.length_cons, CritBitNode104B.encodeWords13_length]
  decide

theorem critBitNode104B_rejects_unframed (n : CritBitNode104B) :
    n.preimage ≠ n.encodeWords13 := by
  intro h
  have := congrArg List.length h
  simp [CritBitNode104B.preimage] at this

/-- The only admissible evidence is a difference between these exact two
framed inputs that the supplied compression map fails to distinguish. -/
@[expose] def CritBit1BlockCollision (H : List UInt64 → Digest48B)
    (a b : CritBitNode104B) : Prop :=
  a.preimage ≠ b.preimage ∧ H a.preimage = H b.preimage

theorem critBit1BlockCollision_closed_witness :
    CritBit1BlockCollision (fun _ => default) ⟨default, default, 0⟩ ⟨default, default, 1⟩ :=
  ⟨by decide, rfl⟩

theorem critBit1BlockCollision_rejects_unrelated (H : List UInt64 → Digest48B)
    (n : CritBitNode104B) : ¬ CritBit1BlockCollision H n n :=
  fun h => h.1 rfl

theorem critBitNode104B_binding_injective (H : List UInt64 → Digest48B)
    (a b : CritBitNode104B) (hEq : H a.preimage = H b.preimage) :
    a = b ∨ CritBit1BlockCollision H a b := by
  by_cases h : a.preimage = b.preimage
  · exact .inl (CritBitNode104B.encodeWords13_injective a b (List.cons.inj h).2)
  · exact .inr ⟨h, hEq⟩

/-! ## 7. Unifying Kernel Theorem 1: `MonotoneRecordedProjection` & Frame Invariance -/

/-- Constructive interaction tree of recorded state queries over `Key → Val` returning `Obs`.
Every query dynamically depends only on keys previously read (causal by construction). -/
inductive ReadTree (Key Val Obs : Type) : Type where
  | ret  (out : Obs) : ReadTree Key Val Obs
  | read (k : Key) (cont : Val → ReadTree Key Val Obs) : ReadTree Key Val Obs

namespace ReadTree

/-- Execute a `ReadTree` against state `s : Key → Val`, returning `(observation, recordedReadLog)`. -/
@[expose] def evalWithLog {Key Val Obs : Type} :
    ReadTree Key Val Obs → (Key → Val) → Obs × List Key
  | .ret out, _ => (out, [])
  | .read k cont, s =>
    let (obs, log) := evalWithLog (cont (s k)) s
    (obs, k :: log)

/-- Sequential monadic composition of two recorded-read trees, concatenating their read logs. -/
@[expose] def bind {Key Val A B : Type} :
    ReadTree Key Val A → (A → ReadTree Key Val B) → ReadTree Key Val B
  | .ret a, f => f a
  | .read k cont, f => .read k (fun v => bind (cont v) f)

theorem evalWithLog_bind {Key Val A B : Type} (t : ReadTree Key Val A)
    (f : A → ReadTree Key Val B) (s : Key → Val) :
    evalWithLog (bind t f) s =
      let (a, log₁) := evalWithLog t s
      let (b, log₂) := evalWithLog (f a) s
      (b, log₁ ++ log₂) := by
  induction t with
  | ret a => rfl
  | read k cont ih =>
    simp only [bind, evalWithLog, ih (s k), List.cons_append]

end ReadTree

/-- **Unifying Recorded-Read Projection (`MonotoneRecordedProjection`):**
Unifies `PresSquares.trace_sound_exact`, `Aul4.hoisted_twostage_tlb_sound`, copy-on-write graph
memoization, and `ClairvoyantBook`: any projection defined by a causal `ReadTree Key Val Obs`
automatically obeys exact frame invariance (`recordedProjection_frame_invariance`) with zero
assumed invariance axioms. -/
structure MonotoneRecordedProjection (Key Val Obs : Type) where
  tree : ReadTree Key Val Obs

/-- Emphasize the causal log. The older spelling remains the constructor
namespace for clients using the original projection API. -/
abbrev CausalReadProjection := MonotoneRecordedProjection

namespace MonotoneRecordedProjection

@[expose] def evalWithLog {Key Val Obs : Type}
    (P : MonotoneRecordedProjection Key Val Obs) (s : Key → Val) : Obs × List Key :=
  ReadTree.evalWithLog P.tree s

@[expose] def comp {Key Val A B : Type}
    (P : MonotoneRecordedProjection Key Val A)
    (f : A → MonotoneRecordedProjection Key Val B) : MonotoneRecordedProjection Key Val B :=
  ⟨ReadTree.bind P.tree (fun a => (f a).tree)⟩

end MonotoneRecordedProjection

theorem readTree_frame_invariance {Key Val Obs : Type} :
    (t : ReadTree Key Val Obs) → (s₁ s₂ : Key → Val) →
    (∀ k, k ∈ (ReadTree.evalWithLog t s₁).2 → s₁ k = s₂ k) →
    ReadTree.evalWithLog t s₁ = ReadTree.evalWithLog t s₂
  | .ret _, _, _, _ => rfl
  | .read k cont, s₁, s₂, hAgree => by
    unfold ReadTree.evalWithLog at hAgree ⊢
    have hk : s₁ k = s₂ k := hAgree k (.head _)
    rw [← hk]
    have hRest : ReadTree.evalWithLog (cont (s₁ k)) s₁ = ReadTree.evalWithLog (cont (s₁ k)) s₂ :=
      readTree_frame_invariance (cont (s₁ k)) s₁ s₂ (fun k' hk' => hAgree k' (.tail _ hk'))
    rw [hRest]

/-- Expose a causal read tree as a projection. Its observed value includes the
log, so a cache hit certifies the dependencies for the next write as well.
The observation and the footprint share a single execution. -/
@[expose] def ReadTree.toRecordedProjection {Key Val Obs : Type} (t : ReadTree Key Val Obs) :
    Aurora.Prelude.MonotoneRecordedProjection Key Val (Obs × List Key) where
  eval s := let result := t.evalWithLog s; (result, result.2)
  sound s₁ s₂ h := readTree_frame_invariance t s₁ s₂ h

/-- An unobserved write preserves the result and the entire ordered log,
including dynamically chosen and repeated reads. -/
theorem ReadTree.evalWithLog_updateKey {Key Val Obs : Type} [DecidableEq Key]
    (t : ReadTree Key Val Obs) (s : Key → Val) (k : Key) (v : Val)
    (h : k ∉ (t.evalWithLog s).2) :
    t.evalWithLog (Aurora.Prelude.updateKey s k v) = t.evalWithLog s :=
  Aurora.Prelude.monotoneRecordedProjection_frame_invariant t.toRecordedProjection s k v h

/-- **Grand Unifying Recorded-Read Frame Invariance (`recordedProjection_frame_invariance`):**
If two states `s₁, s₂ : Key → Val` agree on every key `k` recorded in `(P.evalWithLog s₁).2`,
then `P.evalWithLog s₁ = P.evalWithLog s₂` (identical output AND identical dependency log!). -/
theorem recordedProjection_frame_invariance {Key Val Obs : Type}
    (P : MonotoneRecordedProjection Key Val Obs) (s₁ s₂ : Key → Val)
    (hAgree : ∀ k, k ∈ (P.evalWithLog s₁).2 → s₁ k = s₂ k) :
    P.evalWithLog s₁ = P.evalWithLog s₂ :=
  P.tree.toRecordedProjection.sound s₁ s₂ hAgree

/-- Concrete 2-stage recorded-read witness (e.g., 2-stage TLB page-table walk `k₀ → k₁`):
mutating an unqueried address `99` outside `[0, 3]` leaves output and read log bit-identical. -/
theorem recordedProjection_twoStage_witness :
    let P : MonotoneRecordedProjection Nat Nat Nat :=
      ⟨.read 0 (fun base => .read (base + 1) (fun val => .ret (val * 2)))⟩
    let s₁ : Nat → Nat := fun k => if k == 0 then 2 else if k == 3 then 21 else 0
    let s₂ : Nat → Nat := fun k => if k == 99 then 777 else s₁ k
    P.evalWithLog s₁ = (42, [0, 3]) ∧ P.evalWithLog s₁ = P.evalWithLog s₂ := by
  exact ⟨rfl, rfl⟩

/-! ## 8. Unifying Kernel Theorem 2: Generational Linear Slot Automaton (`GenLeaseSlot`) -/

/-- Three-state generational linear lifecycle unifying pure software `SoonSlot`s
(`needsDrainFence = false`) and hardware-owned `DragonsNet` DMA leases (`needsDrainFence = true`). -/
inductive GenSlotState where
  | idle      (gen : Nat)
  | inFlight  (gen : Nat)
  | canceling (gen : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Unified generational lease/continuation slot automaton parameterized by `needsDrainFence : Bool`. -/
structure GenLeaseSlot where
  needsDrainFence : Bool
  state           : GenSlotState
  deriving DecidableEq, Repr, Inhabited

namespace GenLeaseSlot

/-- Current monotonic generation counter of the slot. -/
@[expose] def curGen (slot : GenLeaseSlot) : Nat :=
  match slot.state with
  | .idle g      => g
  | .inFlight g  => g
  | .canceling g => g

/-- Whether the underlying buffer / continuation slot is safely released (`true` iff `.idle`). -/
@[expose] def isReleased (slot : GenLeaseSlot) : Bool :=
  match slot.state with
  | .idle _      => true
  | .inFlight _  => false
  | .canceling _ => false

/-- Neither a pending operation nor an outstanding fence permits reuse. -/
theorem isReleased_iff_idle (slot : GenLeaseSlot) :
    slot.isReleased = true ↔ slot.state = .idle slot.curGen := by
  cases slot with
  | mk fence state => cases state <;> simp only [isReleased, curGen, reduceCtorEq, Bool.false_eq_true]

/-- Acquire an `.idle gen` slot into `.inFlight gen`, minting capability generation `gen`. -/
@[expose] def acquire (slot : GenLeaseSlot) : Option (GenLeaseSlot × Nat) :=
  match slot.state with
  | .idle g => some ({ slot with state := .inFlight g }, g)
  | .inFlight _ | .canceling _ => none

/-- Cancel/abort an `.inFlight gen` slot matching `capGen == gen`:
- when `needsDrainFence = true` (`DragonsNet` DMA), transitions to `.canceling gen` WITHOUT releasing;
- when `needsDrainFence = false` (software `SoonSlot`), releases immediately to `.idle (gen + 1)`. -/
@[expose] def cancel (slot : GenLeaseSlot) (capGen : Nat) : Option GenLeaseSlot :=
  match slot.state with
  | .inFlight g =>
    if capGen == g then
      if slot.needsDrainFence then
        some { slot with state := .canceling g }
      else
        some { slot with state := .idle (g + 1) }
    else
      none
  | .idle _ | .canceling _ => none

/-- Software completion and cancellation have the same ownership transition. A DMA
completion request still needs a matching hardware fence before the buffer is reusable. -/
@[expose] def complete (slot : GenLeaseSlot) (capGen : Nat) : Option GenLeaseSlot :=
  slot.cancel capGen

/-- Hardware drain-fence reap of a `.canceling gen` slot matching `hwFenceGen == gen`,
releasing the buffer and strictly advancing generation to `.idle (gen + 1)`. -/
@[expose] def reap (slot : GenLeaseSlot) (hwFenceGen : Nat) : Option GenLeaseSlot :=
  match slot.state with
  | .canceling g =>
    if hwFenceGen == g then some { slot with state := .idle (g + 1) } else none
  | .idle _ | .inFlight _ => none

end GenLeaseSlot

/-- **Grand Unifying DMA Drain-Fence Safety (`genLeaseSlot_cancel_never_releases`):**
Whenever `slot.needsDrainFence = true`, canceling `slot` NEVER releases the buffer
(`slot'.isReleased = false`) and strictly enters `.canceling slot.curGen` awaiting hardware reap. -/
theorem genLeaseSlot_cancel_never_releases (slot slot' : GenLeaseSlot) (capGen : Nat)
    (hFence : slot.needsDrainFence = true)
    (hCancel : slot.cancel capGen = some slot') :
    slot'.isReleased = false ∧
    slot'.state = .canceling slot.curGen ∧
    slot'.needsDrainFence = true := by
  unfold GenLeaseSlot.cancel at hCancel
  cases hSt : slot.state with
  | idle _ => rw [hSt] at hCancel; cases hCancel
  | canceling _ => rw [hSt] at hCancel; cases hCancel
  | inFlight g =>
    rw [hSt] at hCancel
    cases hEq : (capGen == g) with
    | false => simp [hEq] at hCancel
    | true =>
      simp only [hEq, hFence, ↓reduceIte, Option.some.injEq] at hCancel
      subst hCancel
      simp [GenLeaseSlot.isReleased, GenLeaseSlot.curGen, hSt]

theorem genLeaseSlot_complete_dma_never_releases (slot slot' : GenLeaseSlot) (capGen : Nat)
    (hFence : slot.needsDrainFence = true)
    (hComplete : slot.complete capGen = some slot') :
    slot'.isReleased = false ∧ slot'.state = .canceling slot.curGen ∧
    slot'.needsDrainFence = true :=
  genLeaseSlot_cancel_never_releases slot slot' capGen hFence hComplete

theorem genLeaseSlot_complete_dma_rejects_early_release :
    let slot : GenLeaseSlot := ⟨true, .inFlight 7⟩
    slot.complete 7 = some ⟨true, .canceling 7⟩ ∧
    (slot.complete 7).bind (fun s => s.reap 6) = none ∧
    (slot.complete 7).bind (fun s => s.reap 7) = some ⟨true, .idle 8⟩ :=
  ⟨rfl, rfl, rfl⟩

/-- Reaping a `.canceling` slot requires the hardware fence to name the slot's generation,
releases the slot and advances its generation by one. Re-acquiring the released slot mints
generation `slot.curGen + 1`; the live slot accepts completion at that generation and rejects
completion and cancellation at every older one. -/
theorem genLeaseSlot_reap_advances_gen_strictly (slot slot' : GenLeaseSlot) (hwFenceGen : Nat)
    (hReap : slot.reap hwFenceGen = some slot') :
    hwFenceGen = slot.curGen ∧
    slot'.isReleased = true ∧
    slot.curGen < slot'.curGen ∧
    slot'.curGen = slot.curGen + 1 ∧
    slot'.complete slot.curGen = none ∧
    slot'.cancel slot.curGen = none ∧
    slot'.acquire = some ({ slot with state := .inFlight (slot.curGen + 1) }, slot.curGen + 1) ∧
    (∀ (live : GenLeaseSlot) (newGen : Nat),
      slot'.acquire = some (live, newGen) →
      newGen = slot.curGen + 1 ∧
      (∀ g < newGen, live.complete g = none ∧ live.cancel g = none) ∧
      (live.complete newGen).isSome = true) := by
  unfold GenLeaseSlot.reap at hReap
  cases hSt : slot.state with
  | idle _ => rw [hSt] at hReap; cases hReap
  | inFlight _ => rw [hSt] at hReap; cases hReap
  | canceling g =>
    rw [hSt] at hReap
    cases hEq : (hwFenceGen == g) with
    | false => simp [hEq] at hReap
    | true =>
      simp only [hEq, ↓reduceIte, Option.some.injEq] at hReap
      subst hReap
      dsimp only [GenLeaseSlot.curGen, GenLeaseSlot.isReleased, GenLeaseSlot.complete,
        GenLeaseSlot.cancel, GenLeaseSlot.acquire]
      rw [hSt]
      refine ⟨beq_iff_eq.mp hEq, rfl, Nat.lt_succ_self g, rfl, rfl, rfl, rfl, ?_⟩
      intro live newGen hAcq
      injection hAcq with hPair
      rcases Prod.mk.inj hPair with ⟨rfl, rfl⟩
      refine ⟨rfl, fun g' hg' => ?_, ?_⟩
      · have hStale : (g' == g + 1) = false := beq_eq_false_iff_ne.mpr (by omega)
        exact ⟨by simp [GenLeaseSlot.complete, GenLeaseSlot.cancel, hStale],
          by simp [GenLeaseSlot.cancel, hStale]⟩
      · cases slot.needsDrainFence <;> simp

/-- A software slot (`needsDrainFence = false`) is released by cancelling (or completing) it at
its own generation, with no hardware fence. Re-acquiring it mints generation `slot.curGen + 1`;
the live slot completes at that generation and rejects completion and cancellation at every
older one. -/
theorem genLeaseSlot_soon_cancel_reacquire_rejects_stale
    (slot slot' : GenLeaseSlot) (capGen : Nat)
    (hSoon : slot.needsDrainFence = false)
    (hCancel : slot.cancel capGen = some slot') :
    capGen = slot.curGen ∧
    slot'.isReleased = true ∧
    slot'.needsDrainFence = false ∧
    slot.curGen < slot'.curGen ∧
    slot'.curGen = slot.curGen + 1 ∧
    slot'.acquire = some ({ slot with state := .inFlight (slot.curGen + 1) }, slot.curGen + 1) ∧
    (∀ (live : GenLeaseSlot) (newGen : Nat),
      slot'.acquire = some (live, newGen) →
      newGen = slot.curGen + 1 ∧
      (∀ g < newGen, live.complete g = none ∧ live.cancel g = none) ∧
      live.complete newGen = some { slot with state := .idle (newGen + 1) }) := by
  obtain ⟨fence, st⟩ := slot
  dsimp only at hSoon
  subst hSoon
  cases st with
  | idle _ => simp [GenLeaseSlot.cancel] at hCancel
  | canceling _ => simp [GenLeaseSlot.cancel] at hCancel
  | inFlight g =>
    cases hEq : (capGen == g) with
    | false => simp [GenLeaseSlot.cancel, hEq] at hCancel
    | true =>
      have hCap : capGen = g := beq_iff_eq.mp hEq
      subst hCap
      simp [GenLeaseSlot.cancel] at hCancel
      subst hCancel
      refine ⟨rfl, rfl, rfl, Nat.lt_succ_self _, rfl, rfl, ?_⟩
      intro live newGen hAcq
      simp only [GenLeaseSlot.acquire, Option.some.injEq, Prod.mk.injEq] at hAcq
      obtain ⟨rfl, rfl⟩ := hAcq
      refine ⟨rfl, fun g' hg' => ?_, ?_⟩
      · have hStale : (g' == capGen + 1) = false := beq_eq_false_iff_ne.mpr (by omega)
        exact ⟨by simp [GenLeaseSlot.complete, GenLeaseSlot.cancel, hStale],
          by simp [GenLeaseSlot.cancel, hStale]⟩
      · simp [GenLeaseSlot.complete, GenLeaseSlot.cancel]

/-- Concrete unification witness contrasting `DragonsNet` DMA (`needsDrainFence = true`, held in
`.canceling 7` until hardware fence `7` reaps to `.idle 8`, then re-acquired at `8` rejecting `7`)
vs software `SoonSlot` (`needsDrainFence = false`, released immediately to `.idle 8` on cancel,
then re-acquired at `8` rejecting `7`). -/
theorem genLeaseSlot_unification_witness :
    let dmaSlot : GenLeaseSlot := { needsDrainFence := true, state := .inFlight 7 }
    let soonSlot : GenLeaseSlot := { needsDrainFence := false, state := .inFlight 7 }
    let dmaReacquired : GenLeaseSlot := { needsDrainFence := true, state := .inFlight 8 }
    let soonReacquired : GenLeaseSlot := { needsDrainFence := false, state := .inFlight 8 }
    dmaSlot.cancel 7 = some { needsDrainFence := true, state := .canceling 7 } ∧
    (GenLeaseSlot.reap { needsDrainFence := true, state := .canceling 7 } 7) =
      some { needsDrainFence := true, state := .idle 8 } ∧
    (GenLeaseSlot.acquire { needsDrainFence := true, state := .idle 8 }) =
      some (dmaReacquired, 8) ∧
    dmaReacquired.complete 7 = none ∧
    (dmaReacquired.complete 8).isSome = true ∧
    soonSlot.cancel 7 = some { needsDrainFence := false, state := .idle 8 } ∧
    (GenLeaseSlot.acquire { needsDrainFence := false, state := .idle 8 }) =
      some (soonReacquired, 8) ∧
    soonReacquired.complete 7 = none ∧
    soonReacquired.complete 8 = some { needsDrainFence := false, state := .idle 9 } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Aurora.Core.Umem

end
