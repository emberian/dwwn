module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Polygraph.CaTTPasting

public section

namespace Aurora.Core.Polygraph

open Aurora.Core
open Aurora.Core.GIDesc
open Aurora.Proof.Soundcalc

/-! ### Definition 40 and Proposition 41

Process the reversed telescope in pairs to get structural recursion on extensions.
At the cutoff the target replaces the last entry, while the source keeps it. -/

@[expose] def boundaryRev (target : Bool) (k : Nat) : CaTTTele → CaTTTele
  | f::(y,A)::rest =>
    let B := boundaryRev target k rest
    if A.dim < k then B ++ [(y,A), f]
    else if target && A.dim == k then B.dropLast ++ [(y,A)] else B
  | base => base

@[expose] def boundaryCtx (target : Bool) (k : Nat) (Γ : CaTTTele) :=
  boundaryRev target k Γ.reverse

abbrev sourceBoundaryCtx := boundaryCtx false
abbrev targetBoundaryCtx := boundaryCtx true
abbrev sourceBoundary (k : Nat) (Γ : CaTTTele) := names (sourceBoundaryCtx k Γ)
abbrev targetBoundary (k : Nat) (Γ : CaTTTele) := names (targetBoundaryCtx k Γ)

theorem boundary_attach (side k Γ x y f A) :
    boundaryCtx side k (attach Γ x y f A) =
      let B := boundaryCtx side k Γ
      if A.dim < k then attach B x y f A
      else if side && A.dim == k then B.dropLast ++ [(y,A)] else B := by
  simp only [boundaryCtx, attach, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append]
  rfl

private theorem boundaryRev_subset (side k) :
    (L : CaTTTele) → ∀ e ∈ boundaryRev side k L, e ∈ L
  | [], _, h => h
  | [_], _, h => h
  | f::(y,A)::rest, e, he => by
    have ih := boundaryRev_subset side k rest e
    rw [boundaryRev] at he
    dsimp only at he
    split at he
    · rcases List.mem_append.mp he with h | h
      · exact .tail _ (.tail _ (ih h))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        exact h.elim (fun h' => .inr (.inl h')) Or.inl
    · split at he
      · rcases List.mem_append.mp he with h | h
        · exact .tail _ (.tail _ (ih (List.dropLast_subset _ h)))
        · rw [List.mem_singleton.mp h]
          exact .tail _ (.head ..)
      · exact .tail _ (.tail _ (ih he))

/-- At height k the current boundary ends in a cell of type A. We can replace
it by any fresh parallel target, including after several successive extensions. -/
private inductive Projected (k : Nat) (B : CaTTTele) : Nat → CaTTTy → Prop where
  | under {x A} : A.dim < k → PsPartial B x A → Projected k B x A
  | level {x A z} : A.dim = k → PsPartial B z A →
      (∀ w, w ∉ names B.dropLast → PsPartial (B.dropLast ++ [(w,A)]) w A) →
      Projected k B x A
  | above {x A s t} : k ≤ A.dim → Projected k B t A →
      Projected k B x (.arr A (.var s) (.var t))

private theorem fresh_boundary {Γ side k w} (h : w ∉ names Γ) :
    w ∉ names (boundaryCtx side k Γ) := by
  intro hw
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hw
  exact h (List.mem_map.mpr ⟨e,List.mem_reverse.mp (boundaryRev_subset side k Γ.reverse e he),rfl⟩)

private theorem projected_boundary {Γ x A} (p : PsPartial Γ x A) (side k) :
    Projected k (boundaryCtx side k Γ) x A := by
  induction p with
  | root x =>
    change Projected k [(x,.star)] x .star
    cases k with
    | zero => exact .level rfl (.root x) (fun w _ => .root w)
    | succ => exact .under (Nat.zero_lt_succ _) (.root _)
  | @extend Γ x A y f _ hy hf hne ih =>
    rw [boundary_attach]
    dsimp only
    have hy' := fresh_boundary (side := side) (k := k) hy
    have hf' := fresh_boundary (side := side) (k := k) hf
    cases ih with
    | under h q =>
      rw [ite_eq_left h]
      cases Nat.eq_or_lt_of_le h with
      | inr lt => exact .under lt (.extend q hy' hf' hne)
      | inl eq =>
        refine .level eq (.extend q hy' hf' hne) ?_
        intro w hw
        simp only [attach, List.dropLast_append_cons, List.dropLast_cons_cons, List.dropLast_singleton] at hw ⊢
        simp only [names, List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton, not_or] at hw
        rw [List.append_assoc]
        exact .extend q hy' hw.1 hw.2
    | level h q rename =>
      rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_of_eq h.symm))]
      apply Projected.above (Nat.le_of_eq h.symm)
      split
      · have hdrop : y ∉ names (boundaryCtx side k Γ).dropLast := by
          simp only [names, List.map_dropLast]
          exact fun hmem => hy' (List.dropLast_subset _ hmem)
        refine .level h (rename y hdrop) ?_
        simpa using rename
      · exact .level h q rename
    | @above _ C _ _ h q =>
      have hn : ¬ C.dim + 1 < k := by omega
      have ne : C.dim + 1 ≠ k := by omega
      simp only [CaTTTy.dim, hn, beq_eq_false_iff_ne.mpr ne, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte]
      exact .above (Nat.le_succ_of_le h) (.above h q)
  | drop _ ih =>
    cases ih with
    | under h q => exact .under (Nat.lt_of_succ_lt h) (.drop q)
    | level h q _ => exact .under (Nat.lt_of_succ_le (Nat.le_of_eq h)) (.drop q)
    | above _ q => exact q

theorem boundaryCtx_wellFormed {Γ} (p : PsValid Γ) (side : Bool) (k : Nat) :
    PsValid (boundaryCtx side k Γ) := by
  cases p with
  | close q =>
    cases projected_boundary q side k with
    | under _ d | level _ d _ => exact .close d

theorem sourceBoundaryCtx_wellFormed {Γ} (p : PsValid Γ) (k : Nat) :
    PsValid (sourceBoundaryCtx k Γ) := boundaryCtx_wellFormed p false k

theorem targetBoundaryCtx_wellFormed {Γ} (p : PsValid Γ) (k : Nat) :
    PsValid (targetBoundaryCtx k Γ) := boundaryCtx_wellFormed p true k

theorem sourceBoundary_isValidPastingScheme {Γ} (h : isValidPsTele Γ = true) (k : Nat) :
    PsValid (sourceBoundaryCtx k Γ) ∧ PsValid (targetBoundaryCtx k Γ) :=
  ⟨sourceBoundaryCtx_wellFormed (isValidPsTele_sound h) k,
   targetBoundaryCtx_wellFormed (isValidPsTele_sound h) k⟩

end Aurora.Core.Polygraph

end
