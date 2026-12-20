module

public import Aurora.Core.SpatialHeap

/-! Constructive allocation witnesses for a single radix path. -/
public section
namespace Aurora.Core.Spatial
open Syntax Umem

@[expose] def singleton : NibPath → ExclKind → UmemView
  | [], k => .exclLeaf k
  | i :: p, k => node fun j => if j = i then singleton p k else .hole

theorem focus_singleton (p : NibPath) (k : ExclKind) :
    focus p (singleton p k) = .exclLeaf k := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    change focus p (if i = i then singleton p k else .hole) = _
    rw [ite_eq_left rfl, ih]

theorem located_singleton {s : MachineState} {a b : NibPath} {k : ExclKind} :
    Models s (a ++ b) (.exclLeaf k) → Located s a (singleton b k) := by
  induction b generalizing a with
  | nil =>
    rw [List.append_nil]
    exact fun hm => located_leaf hm
  | cons i b ih =>
    intro hm
    apply located_node
    intro j
    split
    · subst j
      apply ih
      rw [List.append_assoc]
      exact hm
    · exact located_empty

theorem realizes_singleton {s : MachineState} {p : NibPath} {k : ExclKind}
    (h : Models s p (.exclLeaf k)) :
    concreteUmemHeapModel.realizes s (singleton p k) :=
  located_singleton (a := []) (b := p) h

/-- Allocate two independently modelled roots in disjoint namespaces. -/
theorem singleton_pair {s : MachineState} {i j : Nib} {p q : NibPath} {x y : ExclKind}
    (ne : i ≠ j) (hx : Models s (i :: p) (.exclLeaf x))
    (hy : Models s (j :: q) (.exclLeaf y)) :
    ∃ total, viewOp (singleton (i :: p) x) (singleton (j :: q) y) = some total ∧
      concreteUmemHeapModel.realizes s total := by
  let slots := fun k : Nib =>
    if k = i then singleton p x else if k = j then singleton q y else .hole
  refine ⟨node slots, ?_, ?_⟩
  · apply viewOp_capNode_of_slots
    intro k
    by_cases h : k = i
    · subst k
      simp only [slots, ite_true, ite_eq_right ne, viewOp_hole_right]
    · simp only [slots, ite_eq_right h, viewOp_hole_left]
  · change Located s [] (node slots)
    apply located_node
    intro k
    unfold slots
    split
    · subst k
      exact located_singleton hx
    · split
      · subst k
        exact located_singleton hy
      · exact located_empty

end Aurora.Core.Spatial
