module

public import Aurora.Core.BunchedUmem.GuardedWrite
public import Aurora.Core.SpatialHeap

/-! Physical interpretation of replacing one guarded, exclusive leaf.
The PCM and the spatial program checker share the underlying guarded writer. -/
public section
namespace Aurora.Core.Spatial
open Umem Syntax

@[expose] def replaceLeaf (p : NibPath) (k : ExclKind) (w : UmemView) : UmemView :=
  writeExcl p (some k) w

theorem focus_excl_iff {p : NibPath} {w : UmemView} {k : ExclKind} :
    focus p w = .exclLeaf k ↔ guardedExclAt p w = some k := by
  unfold focus guardedExclAt
  cases resolveGuardedView p w with
  | none => simp [Option.getD]
  | some t => cases t <;> simp [Option.getD]

private theorem focus_sensory_iff {p : NibPath} {w : UmemView} {d : ByteArray} :
    focus p w = .roSensory d ↔ guardedSensoryAt p w = some d := by
  unfold focus guardedSensoryAt
  cases resolveGuardedView p w with
  | none => simp [Option.getD]
  | some t => cases t <;> simp [Option.getD]

theorem replace_split {p : NibPath} {k old : ExclKind} {w f z : UmemView}
    (hs : viewOp w f = some z) (hw : focus p w = .exclLeaf old) :
    viewOp (replaceLeaf p k w) f = some (replaceLeaf p k z) :=
  viewOp_writeExcl p (some k) w f z old (focus_excl_iff.mp hw) hs

theorem focus_replace {p : NibPath} {old : ExclKind} {w : UmemView}
    (hw : focus p w = .exclLeaf old) (k : ExclKind) :
    focus p (replaceLeaf p k w) = .exclLeaf k := by
  have h := guardedReads_writeExcl p (some k) w old (focus_excl_iff.mp hw) p
  rw [ite_eq_left rfl] at h
  exact focus_excl_iff.mpr (congrArg Prod.fst h)

/-- A compressed ancestor may acquire a different child function. Its own
interpretation is insensitive to this change. All observable leaves must agree. -/
theorem models_of_guardedReads_eq {p : NibPath} {w v : UmemView} {s : MachineState}
    (h : guardedReads p v = guardedReads p w) (hr : Models s p (focus p w)) :
    Models s p (focus p v) := by
  cases hv : focus p v with
  | hole => exact .empty _
  | capNode => exact .branch _ _ _ _ _
  | exclLeaf k =>
    have hw : focus p w = .exclLeaf k :=
      focus_excl_iff.mpr ((congrArg Prod.fst h).symm.trans (focus_excl_iff.mp hv))
    rw [hw] at hr
    exact hr
  | roSensory d =>
    have hw : focus p w = .roSensory d :=
      focus_sensory_iff.mpr ((congrArg Prod.snd h).symm.trans (focus_sensory_iff.mp hv))
    rw [hw] at hr
    exact hr

theorem replace_models {p : NibPath} {old : ExclKind} {w : UmemView} {s : MachineState}
    (hw : focus p w = .exclLeaf old) (k : ExclKind) (h : Models s p (.exclLeaf k))
    (hr : ∀ q, q ≠ p → Models s q (focus q w)) :
    concreteUmemHeapModel.realizes s (replaceLeaf p k w) := by
  intro q
  if same : q = p then
    subst q
    rw [focus_replace hw]
    exact h
  else
    apply models_of_guardedReads_eq _ (hr q same)
    rw [replaceLeaf, guardedReads_writeExcl _ _ _ _ (focus_excl_iff.mp hw), ite_eq_right same]

theorem replace_layout (k a : ExclKind) (data extra : UmemView) :
    replaceLeaf (slotPath 0) k (layout (.exclLeaf a) data extra) =
      layout (.exclLeaf k) data extra := by
  unfold replaceLeaf layout node
  change UmemView.capNode 0 0 0 _ = UmemView.capNode 0 0 0 _
  apply congrArg (UmemView.capNode 0 0 0)
  funext i
  if hi : i = 0 then
    subst i
    change UmemView.capNode 0 0 0 _ = UmemView.capNode 0 0 0 _
    apply congrArg (UmemView.capNode 0 0 0)
    funext j
    if hj : j = 0 then
      subst j
      rfl
    else
      have hj' : j ≠ (⟨0, by decide⟩ : Nib) := hj
      simp only [ite_eq_right hj, ite_eq_right hj']
  else
    simp only [ite_eq_right hi]

end Aurora.Core.Spatial
