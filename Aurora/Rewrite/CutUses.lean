module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Rewrite.CutSearch

/-! # Coverage of the two precomputed arrays used by cut search -/

set_option autoImplicit false
public section

namespace Aurora.Rewrite.CutDp
open Aurora.Rewrite.CutAssign

/-- Selector ports are supplied separately from algebraic wires. -/
@[expose] def readsWire {R : Type} (op : PolNodeOp R) (i : Nat) : Prop :=
  match op with
  | .input _ | .const _ => False
  | .scale _ u => u = i
  | .add u v | .sub u v | .mul u v | .mux _ u v => u = i ∨ v = i

private theorem updated {α : Type} (a : Array α) (i j : Nat) (x d : α)
    (hi : i < a.size) :
    (a.setIfInBounds j x).getD i d = if j = i then x else a.getD i d := by
  have hs : i < (a.setIfInBounds j x).size := by rw [Array.size_setIfInBounds]; exact hi
  unfold Array.getD
  rw [dite_eq_left hs, dite_eq_left hi]
  change (a.setIfInBounds j x)[i] = if j = i then x else a[i]
  unfold Array.setIfInBounds
  split
  · rename_i hj
    exact Array.getElem_set hj (by rw [Array.size_set]; exact hi)
  · rename_i hj
    have hne : j ≠ i := fun h => hj (h.symm ▸ hi)
    rw [ite_eq_right hne]

private theorem updated_pair (a : Array Nat) (i u v k : Nat) (hi : i < a.size) :
    ((a.setIfInBounds u k).setIfInBounds v k).getD i 0 =
      if u = i ∨ v = i then k else a.getD i 0 := by
  rw [updated _ _ _ _ _ (by rw [Array.size_setIfInBounds]; exact hi), updated _ _ _ _ _ hi]
  by_cases hv : v = i <;> simp [hv]

/-- Every subsequent write records a later index, so an earlier bound
on the recorded use survives the remaining suffix. -/
private theorem preserve_use {R : Type} (ns : List (PolNode R))
    (a : Array Nat) (i k lo : Nat) (hi : i < a.size)
    (hk : lo ≤ k) (ha : lo ≤ a.getD i 0) :
    lo ≤ (computeLastUse.go k a ns).getD i 0 := by
  induction ns generalizing k a with
  | nil => exact ha
  | cons n ns ih =>
    rw [computeLastUse.go]
    apply ih _ _ (by cases n.op <;> simpa only [Array.size_setIfInBounds] using hi)
      (Nat.le_succ_of_le hk)
    cases n.op <;> simp only [updated_pair a i _ _ k hi, updated a i _ k 0 hi]
    all_goals first | exact ha | (rw [apply_ite (fun n => lo ≤ n)]; simp only [hk, ha, ite_self])

private theorem use_at {R : Type} (ns : List (PolNode R)) (a : Array Nat)
    (k j i : Nat) (nd : PolNode R) (atNode : (ns.drop j).head? = some nd)
    (used : readsWire nd.op i) (hi : i < a.size) :
    k + j ≤ (computeLastUse.go k a ns).getD i 0 := by
  induction ns generalizing k j a with
  | nil => simp only [List.drop_nil, List.head?_nil, reduceCtorEq] at atNode
  | cons n ns ih =>
    rw [computeLastUse.go]
    cases j with
    | succ j =>
      rw [Nat.add_succ, ← Nat.succ_add]
      apply ih _ _ j atNode
      cases n.op <;> simpa only [Array.size_setIfInBounds] using hi
    | zero =>
      have hn : n = nd := Option.some.inj atNode
      subst n
      apply preserve_use _ _ _ _ _ _ (Nat.le_succ _)
      · cases hop : nd.op <;> simp only [hop, readsWire] at used
        all_goals first | contradiction |
          (simp only [updated_pair a i _ _ k hi, updated a i _ k 0 hi,
            used, ↓reduceIte, Nat.add_zero, Nat.le_refl])
      · cases nd.op <;> simpa only [Array.size_setIfInBounds] using hi

/-- Pruning at an earlier step cannot remove an operand still required by
a later consumer (including a repeated operand of the same gate). -/
theorem lastUse_covers {R : Type} (dag : PolDag R) (idx i : Nat)
    (nd : PolNode R) (atNode : (dag.nodes.drop idx).head? = some nd)
    (used : readsWire nd.op i) (lt : i < idx) :
    idx ≤ (computeLastUse dag).getD i 0 := by
  have bound : idx < dag.nodes.length := by
    apply Nat.lt_of_not_ge
    intro h
    rw [List.drop_eq_nil_of_le h] at atNode
    contradiction
  have hi : i < (Array.replicate dag.nodes.length (0 : Nat)).size := by
    rw [Array.size_replicate]
    exact Nat.lt_trans lt bound
  exact (Nat.zero_add idx) ▸ use_at dag.nodes _ 0 idx i nd atNode used hi

private theorem marks (outputs : List Nat) (a : Array Bool) (i : Nat) (hi : i < a.size) :
    (outputs.foldl (fun acc j => acc.setIfInBounds j true) a).getD i false = true ↔
    a.getD i false = true ∨ i ∈ outputs := by
  induction outputs generalizing a with
  | nil => simp
  | cons j js ih =>
    rw [List.foldl_cons, ih _ (by simpa only [Array.size_setIfInBounds] using hi),
      updated a i j true false hi, List.mem_cons]
    by_cases h : j = i
    · subst j; simp
    · simp only [h, Ne.symm h, ↓reduceIte, false_or]

/-- The output marker is independent of output order and multiplicity. -/
theorem outputAt_iff (outputs : List Nat) (n i : Nat) (lt : i < n) :
    (outputFlags outputs n).getD i false = true ↔ i ∈ outputs := by
  have hi : i < (Array.replicate n false).size := by rw [Array.size_replicate]; exact lt
  have h : (Array.replicate n false).getD i false = false := by
    rw [Array.getD, dite_eq_left hi]
    exact Array.getElem_replicate hi
  rw [outputFlags, marks _ _ _ hi, h]
  simp only [Bool.false_eq_true, false_or]

/-- A forced constant must remain live across the input and up to its
consumer. Repeated observations still mark one Boolean output index. -/
theorem cutUse_regressions :
    readsWire (R := Int) (.mul 0 1) 0 ∧
    (computeLastUse forcedConstantDag).getD 0 0 = 2 ∧
    (outputFlags [2, 0, 2] 3).getD 2 false = true ∧
    ¬ readsWire (R := Int) (.mux 7 0 1) 7 := by
  refine ⟨Or.inl rfl, rfl, (outputAt_iff _ _ _ (by decide)).mpr (.head _), ?_⟩
  simp only [readsWire]
  decide

end Aurora.Rewrite.CutDp
end
