module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Polygraph.CaTTFaces

public section

namespace Aurora.Core.Polygraph

open Aurora.Core
open Aurora.Core.GIDesc
open Aurora.Proof.Soundcalc

/-! ### Context formation, parallel endpoints and dependent argument checking -/

@[expose] def covered (σ : GlobSubst) (A : CaTTTy) : Bool :=
  (freeVarsTy A).all fun x => (lookupCell σ x).isSome

/-- Directed composition uses the support of each *typed* endpoint. Rule (7)
instead takes the union over the complete arrow type, including its domain. -/
@[expose] def admissible (Γ : CaTTTele) : CaTTTy → Bool
  | .star => false
  | .arr A u v =>
    (A.dim + 1 == teleDim Γ &&
      sameVarSet (freeVarsTerm u ++ freeVarsTy A) (sourceBoundary A.dim Γ) &&
      sameVarSet (freeVarsTerm v ++ freeVarsTy A) (targetBoundary A.dim Γ)) ||
    sameVarSet (freeVarsTy (.arr A u v)) (names Γ)

-- These workers run in an already checked ambient telescope. A coherence
-- starts a fresh context check for its binding telescope.
mutual
  @[expose] def inferRaw (Δ : CaTTTele) : CaTTTerm → Option CaTTTy
    | .var x => lookupCell Δ x
    | .coh Γ A σ =>
      if isValidPsTele Γ && ctxRaw [] Γ && tyRaw Γ A && admissible Γ A &&
          covered σ A && argsRaw Δ [] Γ σ then
        some (applyGlobSubstTy σ A)
      else none
  termination_by structural a => a

  @[expose] def tyRaw (Γ : CaTTTele) : CaTTTy → Bool
    | .star => true
    | .arr A s t =>
      tyRaw Γ A && decide (inferRaw Γ s = some A) && decide (inferRaw Γ t = some A)
  termination_by structural a => a

  @[expose] def ctxRaw (prev : CaTTTele) : CaTTTele → Bool
    | [] => true
    | (x,A)::Γ =>
      !(memNat x (names prev)) && tyRaw prev A && ctxRaw (prev ++ [(x,A)]) Γ
  termination_by structural a => a

  @[expose] def argsRaw (Δ : CaTTTele) (prev : GlobSubst) : CaTTTele → GlobSubst → Bool
    | [], [] => true
    | (x,A)::Γ, (y,t)::σ =>
      x == y && covered prev A && decide (inferRaw Δ t = some (applyGlobSubstTy prev A)) &&
        argsRaw Δ (prev ++ [(y,t)]) Γ σ
    | _, _ => false
  termination_by structural _ σ => σ
end

@[expose] def checkCaTTCtx (Γ : CaTTTele) := ctxRaw [] Γ
@[expose] def checkCaTTTy (Γ : CaTTTele) (A : CaTTTy) := checkCaTTCtx Γ && tyRaw Γ A
@[expose] def inferCaTT (Γ : CaTTTele) (t : CaTTTerm) : Option CaTTTy :=
  if checkCaTTCtx Γ then inferRaw Γ t else none
@[expose] def checkTelescopicSubst (Δ Γ : CaTTTele) (σ : GlobSubst) : Bool :=
  checkCaTTCtx Δ && checkCaTTCtx Γ && argsRaw Δ [] Γ σ
@[expose] def checkCaTTTerm (Γ : CaTTTele) (t : CaTTTerm) := (inferCaTT Γ t).isSome
abbrev checkGlobSubst := checkTelescopicSubst

/-! ### Substitution (Lemmas 8–9)

The fusion equation only needs to hold at free variables. In particular a
checked prefix may subsequently be extended without changing an earlier type. -/

private def Fuses (σ τ υ : GlobSubst) (xs : List Nat) : Prop :=
  ∀ x ∈ xs, applyGlobSubstTerm σ (applyGlobSubstTerm τ (.var x)) =
    applyGlobSubstTerm υ (.var x)

private theorem Fuses.left {σ τ υ xs ys} (h : Fuses σ τ υ (xs ++ ys)) :
    Fuses σ τ υ xs := fun x hx => h x (List.mem_append_left _ hx)

private theorem Fuses.right {σ τ υ xs ys} (h : Fuses σ τ υ (xs ++ ys)) :
    Fuses σ τ υ ys := fun x hx => h x (List.mem_append_right _ hx)

mutual
  private theorem fuseTerm (σ τ υ : GlobSubst) (t : CaTTTerm)
      (h : Fuses σ τ υ (freeVarsTerm t)) :
      applyGlobSubstTerm σ (applyGlobSubstTerm τ t) = applyGlobSubstTerm υ t := by
    cases t with
    | var x => exact h x (by simp [freeVarsTerm])
    | coh Γ A ρ =>
      rw [freeVarsTerm] at h
      simp only [applyGlobSubstTerm, fuseSub σ τ υ ρ h.right]

  private theorem fuseSub (σ τ υ : GlobSubst) (ρ : GlobSubst)
      (h : Fuses σ τ υ (freeVarsSub ρ)) :
      composeGlobSubst σ (composeGlobSubst τ ρ) = composeGlobSubst υ ρ := by
    cases ρ with
    | nil => rfl
    | cons a ρ =>
      rcases a with ⟨x,t⟩
      rw [freeVarsSub] at h
      simp only [composeGlobSubst, fuseTerm σ τ υ t h.left, fuseSub σ τ υ ρ h.right]
end

private theorem fuseTy (σ τ υ : GlobSubst) (A : CaTTTy)
    (h : Fuses σ τ υ (freeVarsTy A)) :
    applyGlobSubstTy σ (applyGlobSubstTy τ A) = applyGlobSubstTy υ A := by
  cases A with
  | star => rfl
  | arr A s t =>
    rw [freeVarsTy] at h
    simp only [applyGlobSubstTy, fuseTy σ τ υ A h.left.left, fuseTerm σ τ υ s h.left.right,
      fuseTerm σ τ υ t h.right]

mutual
  @[simp] theorem applyGlobSubstTerm_nil (t : CaTTTerm) : applyGlobSubstTerm [] t = t := by
    cases t with
    | var => rfl
    | coh Γ A σ => rw [applyGlobSubstTerm, composeGlobSubst_nil σ]

  @[simp] theorem composeGlobSubst_nil (σ : GlobSubst) : composeGlobSubst [] σ = σ := by
    cases σ with
    | nil => rfl
    | cons a σ =>
      rcases a with ⟨x,t⟩
      rw [composeGlobSubst, applyGlobSubstTerm_nil t, composeGlobSubst_nil σ]
end

@[simp] theorem applyGlobSubstTy_nil (A : CaTTTy) : applyGlobSubstTy [] A = A := by
  cases A with
  | star => rfl
  | arr A s t =>
    rw [applyGlobSubstTy, applyGlobSubstTy_nil A, applyGlobSubstTerm_nil, applyGlobSubstTerm_nil]

private theorem lookup_append_some {σ : GlobSubst} {x t} (h : lookupCell σ x = some t)
    (τ : GlobSubst) : lookupCell (σ ++ τ) x = some t := by
  induction σ with
  | nil => contradiction
  | cons a σ ih =>
    rcases a with ⟨y,u⟩
    simp only [List.cons_append, lookupCell] at h ⊢
    split at h <;> simp_all

private theorem lookup_compose (σ τ : GlobSubst) (x : Nat) :
    lookupCell (composeGlobSubst σ τ) x = (lookupCell τ x).map (applyGlobSubstTerm σ) := by
  induction τ with
  | nil => rfl
  | cons a τ ih =>
    rcases a with ⟨y,u⟩
    simp only [composeGlobSubst, lookupCell, ih]
    split <;> rfl

private theorem covered_compose (σ τ : GlobSubst) (A : CaTTTy) :
    covered (composeGlobSubst σ τ) A = covered τ A := by
  simp only [covered, lookup_compose, Option.isSome_map]

theorem applyGlobSubstTy_compose (σ τ : GlobSubst) (A : CaTTTy) (h : covered τ A = true) :
    applyGlobSubstTy σ (applyGlobSubstTy τ A) = applyGlobSubstTy (composeGlobSubst σ τ) A := by
  apply fuseTy
  intro x hx
  obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp h x hx)
  simp only [applyGlobSubstTerm, lookup_compose, ht, Option.map_some, Option.getD_some]

theorem applyGlobSubstTy_extend (τ σ : GlobSubst) (A : CaTTTy) (h : covered τ A = true) :
    applyGlobSubstTy τ A = applyGlobSubstTy (τ ++ σ) A := by
  rw [← applyGlobSubstTy_nil (applyGlobSubstTy τ A)]
  apply fuseTy
  intro x hx
  obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp h x hx)
  rw [applyGlobSubstTerm_nil, applyGlobSubstTerm, applyGlobSubstTerm, ht, lookup_append_some ht]

private theorem compose_append (σ τ υ : GlobSubst) :
    composeGlobSubst σ (τ ++ υ) = composeGlobSubst σ τ ++ composeGlobSubst σ υ := by
  induction τ with
  | nil => rfl
  | cons a τ ih =>
    rcases a with ⟨y,u⟩
    rw [List.cons_append, composeGlobSubst, ih, composeGlobSubst, List.cons_append]

private theorem args_lookup {Δ Γ : CaTTTele} {prev σ : GlobSubst} {x A}
    (h : argsRaw Δ prev Γ σ = true) (hx : lookupCell Γ x = some A) :
    inferRaw Δ (applyGlobSubstTerm σ (.var x)) = some (applyGlobSubstTy (prev ++ σ) A) := by
  induction Γ generalizing prev σ with
  | nil => contradiction
  | cons a Γ ih =>
    rcases a with ⟨y,B⟩
    cases σ with
    | nil => contradiction
    | cons b σ =>
      rcases b with ⟨z,t⟩
      simp only [argsRaw, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨rfl,hcov⟩,ht⟩,hr⟩ := h
      rw [lookupCell] at hx
      rw [applyGlobSubstTerm, lookupCell]
      split at hx
      · rename_i he
        cases hx
        rw [ite_eq_left he, Option.getD_some, ← applyGlobSubstTy_extend _ _ _ hcov]
        exact ht
      · rename_i hn
        rw [ite_eq_right hn]
        simpa only [applyGlobSubstTerm, List.append_assoc, List.singleton_append] using ih hr hx

mutual
  private theorem infer_sub (Δ Γ : CaTTTele) (σ : GlobSubst) (hs : argsRaw Δ [] Γ σ = true)
      (t : CaTTTerm) (A : CaTTTy) (ht : inferRaw Γ t = some A) :
      inferRaw Δ (applyGlobSubstTerm σ t) = some (applyGlobSubstTy σ A) := by
    cases t with
    | var x => exact args_lookup hs ht
    | coh Ξ B τ =>
      rw [inferRaw] at ht
      split at ht
      · rename_i h
        cases ht
        rw [Bool.and_eq_true, Bool.and_eq_true] at h
        obtain ⟨⟨hbody,hcov⟩,hargs⟩ := h
        have hcomp := args_sub Δ Γ σ hs [] Ξ τ hargs
        rw [applyGlobSubstTerm, inferRaw, applyGlobSubstTy_compose _ _ _ hcov,
          covered_compose, hbody, hcov]
        change argsRaw Δ [] Ξ (composeGlobSubst σ τ) = true at hcomp
        rw [hcomp]
        rfl
      · contradiction

  private theorem args_sub (Δ Γ : CaTTTele) (σ : GlobSubst) (hs : argsRaw Δ [] Γ σ = true)
      (prev : GlobSubst) (Ξ : CaTTTele) (τ : GlobSubst) (h : argsRaw Γ prev Ξ τ = true) :
      argsRaw Δ (composeGlobSubst σ prev) Ξ (composeGlobSubst σ τ) = true := by
    cases τ with
    | nil => cases Ξ <;> exact h
    | cons a τ =>
      rcases a with ⟨y,t⟩
      cases Ξ with
      | nil => contradiction
      | cons b Ξ =>
        rcases b with ⟨x,A⟩
        simp only [argsRaw, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨he,hcov⟩,ht⟩,hr⟩ := h
        have ht' := infer_sub Δ Γ σ hs t _ ht
        rw [applyGlobSubstTy_compose _ _ _ hcov] at ht'
        have hr' := args_sub Δ Γ σ hs _ Ξ τ hr
        rw [compose_append] at hr'
        simp only [composeGlobSubst, argsRaw, Bool.and_eq_true, decide_eq_true_eq, covered_compose]
        exact ⟨⟨⟨he,hcov⟩,ht'⟩,hr'⟩
end

/-- Finster–Mimram Lemma 8, including nested coherences. -/
theorem inferCaTT_subst_preserves_type {Γ Δ : CaTTTele} {t : CaTTTerm} {A : CaTTTy} {σ : GlobSubst}
    (ht : inferCaTT Γ t = some A) (hs : checkTelescopicSubst Δ Γ σ = true) :
    inferCaTT Δ (applyGlobSubstTerm σ t) = some (applyGlobSubstTy σ A) := by
  simp only [checkTelescopicSubst, Bool.and_eq_true] at hs
  simp only [inferCaTT, hs.1.1, hs.1.2, ↓reduceIte] at ht ⊢
  exact infer_sub Δ Γ σ hs.2 t A ht

/-- Lemma 9, composition of telescope morphisms. -/
theorem checkTelescopicSubst_compose {Ξ Γ Δ : CaTTTele} {σ τ : GlobSubst}
    (hs : checkTelescopicSubst Δ Γ σ = true) (ht : checkTelescopicSubst Γ Ξ τ = true) :
    checkTelescopicSubst Δ Ξ (composeGlobSubst σ τ) = true := by
  simp only [checkTelescopicSubst, Bool.and_eq_true] at hs ht ⊢
  exact ⟨⟨hs.1.1,ht.1.2⟩,args_sub Δ Γ σ hs.2 [] Ξ τ ht.2⟩

private theorem catt_fusion_witness :
    Fuses [(3,.var 4)] [(2,.var 3)] [(2,.var 4)] [2] := by
  intro x hx
  rw [List.mem_singleton.mp hx]
  rfl

end Aurora.Core.Polygraph

end
