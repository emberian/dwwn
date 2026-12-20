module
public import Aurora.Rewrite.HypergraphRule
public import Aurora.Rewrite.HypergraphFootprint

/-! # Frame laws for a hole in the SSA schedule

A suffix can only inspect the exposed ports of a replacement. Slopes
refer to the final primal valuation, so we separately check that suffix
writes do not change coefficients of earlier tangent instructions.
-/
set_option backward.match.sparseCases false
public section
namespace Aurora.Rewrite.Dpo
open Aurora.Core.Syntax Aurora.Core.OpenHypergraph
variable {Sig : AlgSig} {r : Sig.Regime}

@[expose] def ss (es : List (HEdge Sig)) := slopes ⟨[],es,[],[],[]⟩

theorem tangent_append (a b : List (HEdge Sig)) (v d : RegimeAssign Sig r) :
    tangent r (a ++ b) v d = tangent r b v (tangent r a v d) := by
  simp only [tangent, slopes, List.flatMap_append, List.map_append, List.foldl_append]

theorem tangent_outside {es : List (HEdge Sig)} {i : Nat} (v d : RegimeAssign Sig r)
    (h : i ∉ (ss es).map Slope.dst) : tangent r es v d i = d i := by
  change ((ss es).map (Slope.atPoint r v)).foldl (shear (Sig.ring r)) d i = d i
  generalize ss es = xs at *
  induction xs generalizing d with
  | nil => rfl
  | cons s xs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.map_cons, List.foldl_cons, ih _ h.2]
    exact ite_eq_right h.1

theorem tangent_agree {es : List (HEdge Sig)} {v v' d d' : RegimeAssign Sig r}
    (h : ∀ s ∈ ss es, ∀ w, OSt.resW s = some w → v w = v' w)
    (hd : ∀ s ∈ ss es, d s.src = d' s.src ∧ d s.dst = d' s.dst)
    (i : Nat) (hi : d i = d' i) : tangent r es v d i = tangent r es v' d' i := by
  change ((ss es).map (Slope.atPoint r v)).foldl (shear (Sig.ring r)) d i =
    ((ss es).map (Slope.atPoint r v')).foldl (shear (Sig.ring r)) d' i
  generalize ss es = xs at *
  induction xs generalizing d d' i with
  | nil => exact hi
  | cons s xs ih =>
    have same : s.atPoint r v = s.atPoint r v' := by
      have eq := h s List.mem_cons_self
      rcases s with ⟨t,a,b,c⟩
      cases c with
      | inl c => cases c <;> rfl
      | inr w => simp only [Slope.atPoint, eq w rfl]
    have stepEq (j : Nat) (e : d j = d' j) :
        shear (Sig.ring r) d (s.atPoint r v) j =
          shear (Sig.ring r) d' (s.atPoint r v') j := by
      rw [same]
      unfold shear
      rw [e, show (s.atPoint r v').2.1 = s.src from rfl, (hd s List.mem_cons_self).1]
    rw [List.map_cons, List.map_cons, List.foldl_cons, List.foldl_cons]
    apply ih i (stepEq i hi) (fun t ht => h t (List.mem_cons_of_mem _ ht))
    intro t ht
    have e := hd t (List.mem_cons_of_mem _ ht)
    exact ⟨stepEq _ e.1, stepEq _ e.2⟩

theorem run_outside {es : List (HEdge Sig)} {v u : RegimeAssign Sig r}
    (ev : es.foldlM (step r) v = some u) {w : Nat} (h : w ∉ es.flatMap edgeWrites) :
    u w = v w := by
  induction es generalizing v with
  | nil => cases ev; rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.mem_append, not_or] at h
    rw [List.foldlM_cons] at ev
    obtain ⟨z,hz,ev⟩ := Option.bind_eq_some_iff.mp ev
    exact (ih ev h.2).trans (step_outside hz h.1)

theorem run_agree {es : List (HEdge Sig)} {v v' u : RegimeAssign Sig r}
    (ev : es.foldlM (step r) v = some u) (agree : ∀ i ∈ es.flatMap edgeReads, v i = v' i) :
    ∃ u', es.foldlM (step r) v' = some u' ∧ ∀ i, v i = v' i → u i = u' i := by
  induction es generalizing v v' with
  | nil => cases ev; exact ⟨v', rfl, fun _ e => e⟩
  | cons e es ih =>
    rw [List.foldlM_cons] at ev ⊢
    obtain ⟨z,hz,ev⟩ := Option.bind_eq_some_iff.mp ev
    rw [List.flatMap_cons] at agree
    obtain ⟨y,hy,eq⟩ := step_agree (v' := v') hz (fun i hi => agree i (List.mem_append_left _ hi))
    obtain ⟨u',hu,post⟩ := ih (v' := y) ev
      (fun i hi => eq i (.inl (agree i (List.mem_append_right _ hi))))
    exact ⟨u', Option.bind_eq_some_iff.mpr ⟨y,hy,hu⟩, fun i e => post i (eq i (.inl e))⟩

end Aurora.Rewrite.Dpo
end
