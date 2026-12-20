module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.BunchedUmem.SupportAndLease

/-!
Guard-aware leaf access shared by the physical heap and the assertion checker.
A write needs an existing exclusive leaf. A hole in the owned view might belong
to a caller's frame, so a write can never allocate there.
-/

public section
namespace Aurora.Core.Umem

-- Match the exclusive lookup's constructive case split.
set_option backward.match.sparseCases false in
/-- Persistent leaf lookup uses the kernel's compressed radix addresses. -/
@[expose] def guardedSensoryAt (p : NibPath) (v : UmemView) : Option ByteArray :=
  match resolveGuardedView p v with
  | some (.roSensory d) => some d
  | _ => none

/-- The two observable leaf kinds at a logical address, independent of guard layout. -/
@[expose] def guardedReads (p : NibPath) (v : UmemView) : Option ExclKind × Option ByteArray :=
  (guardedExclAt p v, guardedSensoryAt p v)

theorem guardedReads_node (p : NibPath) (gb gl bank : Nat) (slots : Nib → UmemView) :
    guardedReads p (.capNode gb gl bank slots) =
      match stripGuardNibs (guardBitsToNibs gb gl) p with
      | some (i :: rest) => guardedReads rest (slots i)
      | _ => (none, none) := by
  simp only [guardedReads, guardedExclAt, guardedSensoryAt, resolveGuardedView]
  cases stripGuardNibs (guardBitsToNibs gb gl) p with
  | none => rfl
  | some rem => cases rem <;> rfl

theorem guardedReads_excl {p : NibPath} {v : UmemView} {k : ExclKind}
    (h : guardedExclAt p v = some k) : guardedReads p v = (some k, none) := by
  unfold guardedReads guardedExclAt guardedSensoryAt
  cases hv : resolveGuardedView p v with
  | none => simp [guardedExclAt, hv] at h
  | some t => cases t <;> simp_all [guardedExclAt]

theorem guardedReads_sensory {p : NibPath} {v : UmemView} {d : ByteArray}
    (h : guardedSensoryAt p v = some d) : guardedReads p v = (none, some d) := by
  unfold guardedReads guardedExclAt guardedSensoryAt
  cases hv : resolveGuardedView p v with
  | none => simp [guardedSensoryAt, hv] at h
  | some t => cases t <;> simp_all [guardedSensoryAt]

/-- Replace or delete an existing exclusive leaf, preserving compressed guards,
banks and siblings. An unresolved path or a persistent mount is unchanged. -/
@[expose] def writeExcl (p : NibPath) (k : Option ExclKind) : UmemView → UmemView
  | .hole => .hole
  | .roSensory d => .roSensory d
  | .exclLeaf old =>
    if p.isEmpty then
      match k with
      | some new => .exclLeaf new
      | none => .hole
    else .exclLeaf old
  | .capNode gb gl bank slots =>
    match stripGuardNibs (guardBitsToNibs gb gl) p with
    | some (i :: rest) =>
      .capNode gb gl bank fun j =>
        if j = i then writeExcl rest k (slots i) else slots j
    | _ => .capNode gb gl bank slots

private theorem descendExcl (p : NibPath) (gb gl bank : Nat)
    (slots : Nib → UmemView) (old : ExclKind)
    (h : guardedExclAt p (.capNode gb gl bank slots) = some old) :
    ∃ i rest, stripGuardNibs (guardBitsToNibs gb gl) p = some (i :: rest) ∧
      guardedExclAt rest (slots i) = some old := by
  rw [guardedExclAt_capNode] at h
  cases hp : stripGuardNibs (guardBitsToNibs gb gl) p with
  | none => rw [hp] at h; cases h
  | some r =>
    rw [hp] at h
    cases r with
    | nil => cases h
    | cons i rest => exact ⟨i, rest, rfl, h⟩

/-- Read-after-write at the selected address and noninterference everywhere
else, including sensory reads and paths ending inside a compressed guard. -/
theorem guardedReads_writeExcl (p : NibPath) (k : Option ExclKind) (v : UmemView)
    (old : ExclKind) (h : guardedExclAt p v = some old) (q : NibPath) :
    guardedReads q (writeExcl p k v) =
      if q = p then (k, none) else guardedReads q v := by
  induction v generalizing p q with
  | hole => cases h
  | roSensory d => rw [guardedExclAt_roSensory] at h; cases h
  | exclLeaf =>
    cases p with
    | cons => cases h
    | nil => cases q <;> cases k <;> rfl
  | capNode gb gl bank slots ih =>
    obtain ⟨i, rest, hp, hit⟩ := descendExcl p gb gl bank slots old h
    simp only [writeExcl, hp, guardedReads_node]
    cases hq : stripGuardNibs (guardBitsToNibs gb gl) q with
    | none =>
      have hne : q ≠ p := fun e => by subst q; rw [hp] at hq; cases hq
      rw [ite_eq_right hne]
    | some r =>
      have heq : q = p ↔ r = i :: rest := by
        rw [stripGuardNibs_eq_some_imp _ _ _ hq, stripGuardNibs_eq_some_imp _ _ _ hp,
          List.append_cancel_left_eq]
      cases r with
      | nil => simp [heq]
      | cons j tail =>
        if same : j = i then
          subst j
          simp only [heq, List.cons.injEq, true_and, ↓reduceIte]
          exact ih i rest hit tail
        else
          simp only [heq, List.cons.injEq, same, false_and, ↓reduceIte]

/-- A local write, even a deletion, commutes with adding an arbitrary
compatible frame. The frame on the left is literally the original frame. -/
theorem viewOp_writeExcl (p : NibPath) (k : Option ExclKind)
    (v frame total : UmemView) (old : ExclKind)
    (h : guardedExclAt p v = some old) (hop : viewOp v frame = some total) :
    viewOp (writeExcl p k v) frame = some (writeExcl p k total) := by
  induction v generalizing p frame total with
  | hole => cases h
  | roSensory d => rw [guardedExclAt_roSensory] at h; cases h
  | exclLeaf =>
    cases frame with
    | hole => cases hop; exact viewOp_hole_right _
    | roSensory | exclLeaf | capNode => cases hop
  | capNode gb gl bank slots ih =>
    cases frame with
    | hole => cases hop; exact viewOp_hole_right _
    | roSensory | exclLeaf => cases hop
    | capNode gb' gl' bank' fs =>
      obtain ⟨rfl, rfl, rfl, ts, hslots, rfl⟩ :=
        (viewOp_capNode_eq_some_iff gb gl bank slots gb' gl' bank' fs total).mp hop
      obtain ⟨i, rest, hp, hit⟩ := descendExcl p gb gl bank slots old h
      simp only [writeExcl, hp]
      apply viewOp_capNode_of_slots
      intro j
      if same : j = i then
        subst j
        simp only [↓reduceIte]
        exact ih i rest (fs i) (ts i) hit (hslots i)
      else
        simp only [same, ↓reduceIte]
        exact hslots j

/-- Deletion is the same spatial operation as consuming a guarded cut. -/
theorem writeExcl_none (p : NibPath) (v : UmemView) (old : ExclKind)
    (h : guardedExclAt p v = some old) :
    writeExcl p none v = guardedComplementView [p] v := by
  induction v generalizing p with
  | hole => cases h
  | roSensory d => rw [guardedExclAt_roSensory] at h; cases h
  | exclLeaf => cases p with
    | nil => rfl
    | cons => cases h
  | capNode gb gl bank slots ih =>
    obtain ⟨i, rest, hp, hit⟩ := descendExcl p gb gl bank slots old h
    have hs : stripSupportPrefix (guardBitsToNibs gb gl) [p] = [i :: rest] := by
      simp [stripSupportPrefix, hp]
    simp only [writeExcl, hp, guardedComplementView, hs, hasRootPath, List.any,
      List.isEmpty, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    apply congrArg (UmemView.capNode gb gl bank)
    funext j
    if same : j = i then
      subst j
      simp only [stepSupport, List.filterMap_cons, ↓reduceIte, List.filterMap_nil]
      exact ih i rest hit
    else
      have hstep : stepSupport j [i :: rest] = [] := by simp [stepSupport, Ne.symm same]
      have kept : guardedComplementView [] (slots j) = slots j := by rw [guardedComplementView]
      simp only [same, ↓reduceIte, hstep, kept]

end Aurora.Core.Umem
