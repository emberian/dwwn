module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.DependentTyping.Constructors
-- The kernel reduces the derived operator and grade equalities in the checker tests.
import all Aurora.Core.ABTAndCAM.Kernel
import all Aurora.Core.ModesAndGrades

public section

namespace Aurora.Core.DependentTyping

open Aurora.Core
open Aurora.Core.ABT
/-! ### `ABT` Renaming & Substitution Simplification and Commutation Lemmas -/

theorem rename_ext {ξ₁ ξ₂ : Nat → Nat} (t : ABT) (h : ∀ i, ξ₁ i = ξ₂ i) :
    rename ξ₁ t = rename ξ₂ t := by
  have hfn : ξ₁ = ξ₂ := funext h
  rw [hfn]

theorem subst_ext {σ₁ σ₂ : Nat → ABT} (t : ABT) (h : ∀ i, σ₁ i = σ₂ i) :
    subst σ₁ t = subst σ₂ t := by
  have hfn : σ₁ = σ₂ := funext h
  rw [hfn]

@[simp] theorem rename_id_simp (t : ABT) : rename (fun i => i) t = t :=
  rename_id t

@[simp] theorem rename_add_zero (t : ABT) : rename (· + 0) t = t :=
  (rename_ext t (fun _ => rfl)).trans (rename_id t)

@[simp] theorem liftRen_zero (ξ : Nat → Nat) : liftRen 0 ξ = ξ := by
  funext i; simp [liftRen]

@[simp] theorem liftSubst_zero (σ : Nat → ABT) : liftSubst 0 σ = σ := by
  funext i; simp [liftSubst]

theorem substAt_bvar_lt (c i : Nat) (arg : ABT) (h : i < c) :
    substAt c arg (.bvar i) = .bvar i := by
  simp [substAt, subst, substAtEnv, h]

theorem substAt_bvar_eq (c : Nat) (arg : ABT) :
    substAt c arg (.bvar c) = rename (· + c) arg := by
  simp [substAt, subst, substAtEnv]

theorem substAt0_bvar0 (arg : ABT) :
    substAt 0 arg (.bvar 0) = arg := by
  rw [substAt_bvar_eq, rename_add_zero]

theorem substAt_bvar_gt (c i : Nat) (arg : ABT) (h : c < i) :
    substAt c arg (.bvar i) = .bvar (i - 1) := by
  have hnl : ¬ (i < c) := Nat.not_lt.mpr (Nat.le_of_lt h)
  have hne : i ≠ c := Ne.symm (Nat.ne_of_lt h)
  simp [substAt, subst, substAtEnv, hnl, hne]

theorem substAt_rename_cancel (c : Nat) (arg t : ABT) :
    substAt c arg (rename (liftRen c (· + 1)) t) = t := by
  unfold substAt
  rw [subst_rename]
  refine (subst_ext t ?_).trans (subst_id t)
  intro i
  unfold liftRen substAtEnv
  by_cases hi : i < c
  · simp [hi]
  · have hnl : ¬ ((i - c) + 1 + c < c) := by omega
    have hne : (i - c) + 1 + c ≠ c := by omega
    have hsub : ((i - c) + 1 + c) - 1 = i := by omega
    simp only [hi, hnl, hne, ↓reduceIte, hsub]

theorem substAt0_rename1 (arg t : ABT) :
    substAt 0 arg (rename (· + 1) t) = t := by
  have hEq : rename (· + 1) t = rename (liftRen 0 (· + 1)) t := by simp
  rw [hEq]
  exact substAt_rename_cancel 0 arg t

theorem liftRen_liftRen_shift1 (k c : Nat) :
    liftRen k (liftRen c (· + 1)) = liftRen (c + k) (· + 1) := by
  funext i
  unfold liftRen
  by_cases hik : i < k
  · have hick : i < c + k := by omega
    simp [hik, hick]
  · by_cases hic : i - k < c
    · have hick : i < c + k := by omega
      have hsub : (i - k) + k = i := by omega
      simp [hik, hic, hick, hsub]
    · have hnick : ¬ (i < c + k) := by omega
      have hadd : (i - k - c + 1 + c) + k = i - (c + k) + 1 + (c + k) := by omega
      simp [hik, hic, hnick, hadd]

theorem rename_shift_substAt_ge (c d : Nat) (hcd : c ≤ d) (arg B : ABT) :
    rename (liftRen d (· + 1)) (substAt c arg B) =
      substAt c (rename (liftRen (d - c) (· + 1)) arg) (rename (liftRen (d + 1) (· + 1)) B) := by
  unfold substAt
  rw [rename_subst, subst_rename]
  apply subst_ext
  intro i
  by_cases hic : i < c
  · have hid1 : i < d + 1 := by omega
    have hid : i < d := by omega
    simp [substAtEnv, liftRen, hic, hid1, hid, rename]
  · by_cases hieq : i = c
    · subst hieq
      have hid1 : i < d + 1 := by omega
      simp only [substAtEnv, Nat.lt_irrefl, ↓reduceIte, liftRen, hid1, rename_rename]
      apply rename_ext
      intro x
      by_cases hxd : x < d - i
      · have hxi : x + i < d := by omega
        simp only [hxd, hxi, ↓reduceIte]
      · have hnxi : ¬ (x + i < d) := by omega
        have harith : (x + i - d) + 1 + d = (x - (d - i) + 1 + (d - i)) + i := by omega
        simp only [hxd, hnxi, ↓reduceIte, harith]
    · have hgt : c < i := by omega
      by_cases hid1 : i < d + 1
      · have hi1d : i - 1 < d := by omega
        have hnl : ¬ (i < c) := by omega
        simp only [substAtEnv, liftRen, hid1, hi1d, hnl, hieq, ↓reduceIte, rename]
      · have hni1d : ¬ (i - 1 < d) := by omega
        have hnl : ¬ (i < c) := by omega
        have hnl2 : ¬ ((i - (d + 1) + 1 + (d + 1)) < c) := by omega
        have hne2 : (i - (d + 1) + 1 + (d + 1)) ≠ c := by omega
        have harith : (i - 1 - d) + 1 + d = (i - (d + 1) + 1 + (d + 1)) - 1 := by omega
        simp only [substAtEnv, liftRen, hid1, hni1d, hnl, hieq, hnl2, hne2, ↓reduceIte, rename, harith]

/-- Inserting a binder at or below the substitution cutoff only moves the
cutoff. The replacement already lives outside all these binders. -/
theorem rename_shift_substAt_le (d c : Nat) (hdc : d ≤ c) (arg B : ABT) :
    rename (liftRen d (· + 1)) (substAt c arg B) =
      substAt (c + 1) arg (rename (liftRen d (· + 1)) B) := by
  unfold substAt
  rw [rename_subst, subst_rename]
  apply subst_ext
  intro i
  have shift (j : Nat) (hj : d ≤ j) : liftRen d (· + 1) j = j + 1 := by
    rw [liftRen, ite_eq_right (Nat.not_lt.mpr hj)]
    omega
  by_cases hid : i < d
  · have hi := Nat.lt_of_lt_of_le hid hdc
    simp only [substAtEnv, hi, Nat.lt_succ_of_lt hi, ↓reduceIte, rename, liftRen, hid]
  rw [shift i (Nat.le_of_not_lt hid)]
  rcases Nat.lt_trichotomy i c with h | rfl | h
  · rw [substAtEnv, ite_eq_left h, rename, shift i (Nat.le_of_not_lt hid),
        substAtEnv, ite_eq_left (Nat.succ_lt_succ h)]
  · simp only [substAtEnv, Nat.lt_irrefl, ↓reduceIte, rename_rename]
    apply rename_ext
    intro j
    exact shift (j + i) (Nat.le_trans hdc (Nat.le_add_left _ _))
  · have h' := Nat.succ_lt_succ h
    rw [substAtEnv, ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt h)), ite_eq_right (Ne.symm (Nat.ne_of_lt h)),
        rename, shift (i - 1) (by omega), substAtEnv,
        ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt h')), ite_eq_right (Ne.symm (Nat.ne_of_lt h'))]
    exact congrArg ABT.bvar (by omega)

/-- A shift past the deleted binder loses one position. -/
theorem substAt_rename_shift_gt (c k : Nat) (h : c < k) (arg B : ABT) :
    substAt c arg (rename (· + k) B) = rename (· + (k - 1)) B := by
  unfold substAt
  rw [subst_rename, ← subst_id (rename (· + (k - 1)) B), subst_rename]
  apply subst_ext
  intro i
  have hlt : c < i + k := Nat.lt_of_lt_of_le h (Nat.le_add_left _ _)
  rw [substAtEnv, ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt hlt)), ite_eq_right (Ne.symm (Nat.ne_of_lt hlt))]
  exact congrArg ABT.bvar (by omega)

theorem substAt_substAt0_comm (c : Nat) (u v B : ABT) :
    substAt c u (substAt 0 v B) =
      substAt 0 (substAt c u v) (substAt (c + 1) u B) := by
  unfold substAt
  rw [subst_subst, subst_subst]
  apply subst_ext
  intro i
  cases i with
  | zero =>
    simp only [substAtEnv, Nat.lt_irrefl, ↓reduceIte, Nat.zero_lt_succ, subst]
    rw [rename_add_zero, rename_add_zero]
  | succ j =>
    have hnl0 : ¬ (j + 1 < 0) := by omega
    have hne0 : j + 1 ≠ 0 := by omega
    simp only [substAtEnv, hnl0, hne0, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hjc : j < c
    · have hj1 : j + 1 < c + 1 := by omega
      simp only [hj1, ↓reduceIte, subst, substAtEnv, hnl0, hne0, Nat.add_sub_cancel, hjc]
    · by_cases hjeq : j = c
      · subst hjeq
        have hnl1 : ¬ (j + 1 < j + 1) := Nat.lt_irrefl _
        simp only [hnl1, ↓reduceIte]
        rw [subst_rename]
        have hL0 : subst (substAtEnv j u) (.bvar j) = rename (· + j) u := substAt_bvar_eq j u
        rw [hL0]
        have hId : subst (fun k => substAtEnv 0 (subst (substAtEnv j u) v) (k + (j + 1))) u =
            rename (· + j) u := by
          have hRen : rename (· + j) u = subst (fun k => .bvar (k + j)) u := by
            rw [← subst_id (rename (· + j) u), subst_rename]
          rw [hRen]
          apply subst_ext
          intro x
          have hnx0 : ¬ (x + (j + 1) < 0) := by omega
          have hnxne : x + (j + 1) ≠ 0 := by omega
          have hsub : x + (j + 1) - 1 = x + j := by omega
          simp only [substAtEnv, hnx0, hnxne, ↓reduceIte, hsub]
        exact hId.symm
      · have hgt : c < j := by omega
        have hnl1 : ¬ (j + 1 < c + 1) := by omega
        have hne1 : j + 1 ≠ c + 1 := by omega
        have hnlj : ¬ (j < 0) := by omega
        have hnej : j ≠ 0 := by omega
        simp only [hnl1, hne1, hjc, hjeq, ↓reduceIte, subst, substAtEnv, hnlj, hnej]

/-- Simultaneous 2-variable substitution `body[b/0, a/1] := substAt 0 b (substAt 1 a body)`. -/
@[expose] def subst2ABT (a b body : ABT) : ABT :=
  substAt 0 b (substAt 1 a body)

theorem subst2ABT_bvar0 (a b : ABT) : subst2ABT a b (.bvar 0) = b := by
  simp [subst2ABT, substAt_bvar_lt 1 0 a (by decide), substAt0_bvar0]

theorem subst2ABT_bvar1 (a b : ABT) : subst2ABT a b (.bvar 1) = a := by
  simp [subst2ABT, substAt_bvar_eq 1 a, substAt0_rename1]

@[expose] def pairMotiveABT (q : FIPGrade) (A B C : ABT) : ABT :=
  let pairTerm := mkPair q (rename (· + 2) A) (rename (liftRen 1 (· + 2)) B) (.bvar 1) (.bvar 0)
  substAt 0 pairTerm (rename (liftRen 1 (· + 2)) C)

theorem subst2ABT_pairMotive (q : FIPGrade) (A B C a b : ABT) :
    subst2ABT a b (pairMotiveABT q A B C) = substAt 0 (mkPair q A B a b) C := by
  unfold subst2ABT pairMotiveABT
  rw [substAt_substAt0_comm 1 a _ (rename (liftRen 1 (· + 2)) C),
      substAt_substAt0_comm 0 b _ (substAt 2 a (rename (liftRen 1 (· + 2)) C))]
  have hA : substAt 0 b (substAt 1 a (rename (· + 2) A)) = A := by
    have hEq : rename (· + 2) A = rename (liftRen 1 (· + 1)) (rename (· + 1) A) := by
      rw [rename_rename]
      apply rename_ext
      intro x; dsimp only [liftRen]
      have hnl : ¬ (x + 1 < 1) := by omega
      simp only [hnl, ↓reduceIte]; omega
    rw [hEq, substAt_rename_cancel 1 a (rename (· + 1) A), substAt0_rename1]
  have hB : substAt 0 b (substAt 1 a (mkScope1 (rename (liftRen 1 (· + 2)) B))) = mkScope1 B := by
    unfold substAt mkScope1
    simp only [subst, substKids, liftSubst_substAtEnv 1 0 b, liftSubst_substAtEnv 1 1 a]
    congr 2
    rw [subst_subst, subst_rename]
    refine (subst_ext B ?_).trans (subst_id B)
    intro i
    dsimp only [liftRen]
    cases i with
    | zero => simp [substAtEnv, subst]
    | succ j =>
      have hnl0 : ¬ (j + 1 < 1) := by omega
      have hsub0 : (j + 1) - 1 = j := rfl
      have hnl2 : ¬ (j + 2 + 1 < 2) := by omega
      have hne2 : j + 2 + 1 ≠ 2 := by omega
      have hsub1 : (j + 2 + 1) - 1 = j + 2 := by omega
      have hnl1 : ¬ (j + 2 < 1) := by omega
      have hne1 : j + 2 ≠ 1 := by omega
      have hsub2 : j + 2 - 1 = j + 1 := by omega
      simp only [hnl0, ↓reduceIte, hsub0, substAtEnv, hnl2, hne2, hsub1, subst, hnl1, hne1, hsub2]
  have hPair :
      substAt 0 b (substAt 1 a
        (mkPair q (rename (· + 2) A) (rename (liftRen 1 (· + 2)) B) (.bvar 1) (.bvar 0))) =
      mkPair q A B a b := by
    have hv1 : substAt 0 b (substAt 1 a (.bvar 1)) = a := subst2ABT_bvar1 a b
    have hv0 : substAt 0 b (substAt 1 a (.bvar 0)) = b := subst2ABT_bvar0 a b
    have hexp :
        substAt 0 b (substAt 1 a
          (mkPair q (rename (· + 2) A) (rename (liftRen 1 (· + 2)) B) (.bvar 1) (.bvar 0))) =
        mkPair q (substAt 0 b (substAt 1 a (rename (· + 2) A))) B
          (substAt 0 b (substAt 1 a (.bvar 1)))
          (substAt 0 b (substAt 1 a (.bvar 0))) := by
      unfold mkPair substAt
      simp only [subst, substKids, liftSubst_zero]
      rw [← hB]
      rfl
    rw [hexp, hA, hv1, hv0]
  have hC : substAt 1 b (substAt 2 a (rename (liftRen 1 (· + 2)) C)) = C := by
    unfold substAt
    rw [subst_subst, subst_rename]
    refine (subst_ext C ?_).trans (subst_id C)
    intro i
    dsimp only [liftRen]
    cases i with
    | zero => simp [substAtEnv, subst]
    | succ j =>
      have hnl0 : ¬ (j + 1 < 1) := by omega
      have hsub0 : (j + 1) - 1 = j := rfl
      have hnl2 : ¬ (j + 2 + 1 < 2) := by omega
      have hne2 : j + 2 + 1 ≠ 2 := by omega
      have hsub1 : (j + 2 + 1) - 1 = j + 2 := by omega
      have hnl1 : ¬ (j + 2 < 1) := by omega
      have hne1 : j + 2 ≠ 1 := by omega
      have hsub2 : j + 2 - 1 = j + 1 := by omega
      simp only [hnl0, ↓reduceIte, hsub0, substAtEnv, hnl2, hne2, hsub1, subst, hnl1, hne1, hsub2]
  rw [hPair, hC]

@[expose] def inlMotiveABT (A B C : ABT) : ABT :=
  substAt 0 (mkInl (rename (· + 1) A) (rename (· + 1) B) (.bvar 0))
    (rename (liftRen 1 (· + 1)) C)

@[expose] def inrMotiveABT (A B C : ABT) : ABT :=
  substAt 0 (mkInr (rename (· + 1) A) (rename (· + 1) B) (.bvar 0))
    (rename (liftRen 1 (· + 1)) C)

theorem substAt0_inlMotive (A B C a : ABT) :
    substAt 0 a (inlMotiveABT A B C) = substAt 0 (mkInl A B a) C := by
  unfold inlMotiveABT
  rw [substAt_substAt0_comm 0 a _ (rename (liftRen 1 (· + 1)) C)]
  have hInl : substAt 0 a (mkInl (rename (· + 1) A) (rename (· + 1) B) (.bvar 0)) = mkInl A B a := by
    have hexp : substAt 0 a (mkInl (rename (· + 1) A) (rename (· + 1) B) (.bvar 0)) =
        mkInl (substAt 0 a (rename (· + 1) A)) (substAt 0 a (rename (· + 1) B))
          (substAt 0 a (.bvar 0)) := by
      unfold mkInl substAt
      simp only [subst, substKids, liftSubst_zero]
    rw [hexp, substAt0_rename1, substAt0_rename1, substAt0_bvar0]
  rw [hInl, substAt_rename_cancel 1 a C]

theorem substAt0_inrMotive (A B C b : ABT) :
    substAt 0 b (inrMotiveABT A B C) = substAt 0 (mkInr A B b) C := by
  unfold inrMotiveABT
  rw [substAt_substAt0_comm 0 b _ (rename (liftRen 1 (· + 1)) C)]
  have hInr : substAt 0 b (mkInr (rename (· + 1) A) (rename (· + 1) B) (.bvar 0)) = mkInr A B b := by
    have hexp : substAt 0 b (mkInr (rename (· + 1) A) (rename (· + 1) B) (.bvar 0)) =
        mkInr (substAt 0 b (rename (· + 1) A)) (substAt 0 b (rename (· + 1) B))
          (substAt 0 b (.bvar 0)) := by
      unfold mkInr substAt
      simp only [subst, substKids, liftSubst_zero]
    rw [hexp, substAt0_rename1, substAt0_rename1, substAt0_bvar0]
  rw [hInr, substAt_rename_cancel 1 b C]

end Aurora.Core.DependentTyping

end
