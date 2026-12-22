module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ABTAndCAM

/-!
# Free-variable bounds and the substitution of one β step

A β step compares a result against `substAt 0 prod body`. Below the root this
becomes instantiation at a binder depth, and at each occurrence of the bound
variable it becomes a lift of the producer. Both are substitutions that fix
every variable below the depth, so a term whose free variables all lie below
the depth is its own image.
-/

public section

namespace Aurora.MicroKernel.AuroracMicro

open Aurora.Core Aurora.Core.ABT

mutual
  /-- One more than the greatest free de Bruijn index. Zero for a closed term. -/
  @[expose] def freeBound : ABT → Nat
    | .bvar i => i + 1
    | .node _ ks => freeBoundKids ks

  @[expose] def freeBoundKids : {ks : List Nat} → ScopedKids ks → Nat
    | _, .nil => 0
    | _, .cons k b rest => max (freeBound b - k) (freeBoundKids rest)
end

theorem liftSubst_fixes (k d : Nat) (σ : Nat → ABT) (h : ∀ i, i < d → σ i = .bvar i) :
    ∀ i, i < d + k → liftSubst k σ i = .bvar i := by
  intro i hi
  unfold liftSubst
  by_cases hk : i < k
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    rw [h (i - k) (by omega)]
    simp only [rename]
    exact congrArg ABT.bvar (by omega)

mutual
  /-- A substitution that is the identity below a term's free bound fixes the term. -/
  theorem subst_fixes : (t : ABT) → (d : Nat) → (σ : Nat → ABT) →
      (∀ i, i < d → σ i = .bvar i) → freeBound t ≤ d → subst σ t = t
    | .bvar i, d, σ, h, hb => by
      simp only [subst]
      exact h i (by simp only [freeBound] at hb; omega)
    | .node op ks, d, σ, h, hb => by
      simp only [subst]
      exact congrArg (ABT.node op) (substKids_fixes ks d σ h (by simpa only [freeBound] using hb))

  theorem substKids_fixes : {ks : List Nat} → (K : ScopedKids ks) → (d : Nat) → (σ : Nat → ABT) →
      (∀ i, i < d → σ i = .bvar i) → freeBoundKids K ≤ d → substKids σ K = K
    | _, .nil, _, _, _, _ => rfl
    | _, .cons k b rest, d, σ, h, hb => by
      simp only [freeBoundKids] at hb
      have hb' := Nat.max_le.mp hb
      have h1 : freeBound b ≤ d + k := by omega
      simp only [substKids, subst_fixes b (d + k) (liftSubst k σ) (liftSubst_fixes k d σ h) h1,
        substKids_fixes rest d σ h hb'.2]
end

theorem liftSubst_ren (k : Nat) (ξ : Nat → Nat) :
    liftSubst k (fun i => ABT.bvar (ξ i)) = fun i => ABT.bvar (liftRen k ξ i) := by
  funext i
  unfold liftSubst liftRen
  by_cases h : i < k <;> simp [h, rename]

mutual
  theorem rename_eq_subst : (t : ABT) → (ξ : Nat → Nat) →
      rename ξ t = subst (fun i => .bvar (ξ i)) t
    | .bvar _, _ => rfl
    | .node op ks, ξ => congrArg (ABT.node op) (renameKids_eq_substKids ks ξ)

  theorem renameKids_eq_substKids : {ks : List Nat} → (K : ScopedKids ks) → (ξ : Nat → Nat) →
      renameKids ξ K = substKids (fun i => .bvar (ξ i)) K
    | _, .nil, _ => rfl
    | _, .cons k b rest, ξ => by
      simp only [renameKids, substKids, liftSubst_ren, rename_eq_subst b (liftRen k ξ),
        renameKids_eq_substKids rest ξ]
end

/-- What a comparison at a binder depth checks against. Instantiation replaces
variable `depth` by the producer lifted over `depth` binders and lowers the
variables above it. Shifting raises every variable from `depth` on by `lift`. -/
@[expose] def stepSubst (shifting : Bool) (prod : ABT) (depth lift : Nat) : Nat → ABT :=
  if shifting then fun i => .bvar (if i < depth then i else i + lift)
  else substAtEnv depth prod

theorem liftSubst_stepSubst (k : Nat) (shifting : Bool) (prod : ABT) (depth lift : Nat) :
    liftSubst k (stepSubst shifting prod depth lift) = stepSubst shifting prod (depth + k) lift := by
  cases shifting
  · simp only [stepSubst, Bool.false_eq_true, ↓reduceIte, liftSubst_substAtEnv]
  · simp only [stepSubst, ↓reduceIte]
    funext i
    unfold liftSubst
    by_cases hk : i < k
    · have : i < depth + k := by omega
      simp [hk, this]
    · simp only [hk, ↓reduceIte, rename]
      by_cases hd : i - k < depth
      · have : i < depth + k := by omega
        simp only [hd, this, ↓reduceIte]
        exact congrArg ABT.bvar (by omega)
      · have : ¬ i < depth + k := by omega
        simp only [hd, this, ↓reduceIte]
        exact congrArg ABT.bvar (by omega)

theorem stepSubst_below (shifting : Bool) (prod : ABT) (depth lift : Nat) :
    ∀ i, i < depth → stepSubst shifting prod depth lift i = .bvar i := by
  intro i hi
  cases shifting <;> simp [stepSubst, substAtEnv, hi]

theorem stepSubst_shift_zero (prod : ABT) (depth : Nat) :
    ∀ i, stepSubst true prod depth 0 i = .bvar i := by
  intro i
  simp [stepSubst]

/-- At the bound variable, instantiation yields the producer raised from the root. -/
theorem stepSubst_at (prod : ABT) (depth : Nat) :
    stepSubst false prod depth 0 depth = subst (stepSubst true prod 0 depth) prod := by
  have : stepSubst true prod 0 depth = fun i => ABT.bvar (i + depth) := by
    funext i
    simp [stepSubst]
  rw [this, ← rename_eq_subst]
  simp [stepSubst, substAtEnv]

theorem stepSubst_above (prod : ABT) (depth lift i : Nat) (h : depth < i) :
    stepSubst false prod depth lift i = .bvar (i - 1) := by
  have h1 : ¬ i < depth := by omega
  have h2 : i ≠ depth := by omega
  simp [stepSubst, substAtEnv, h1, h2]

theorem stepSubst_raise (prod : ABT) (depth lift i : Nat) (h : depth ≤ i) :
    stepSubst true prod depth lift i = .bvar (i + lift) := by
  have h1 : ¬ i < depth := by omega
  simp [stepSubst, h1]

theorem substAt_zero (prod t : ABT) : substAt 0 prod t = subst (stepSubst false prod 0 0) t := rfl

/-! ## Free variables satisfying a predicate

When every free variable of a term lies at or above a bound, two
substitutions that agree from that bound on have the same effect on it. -/

mutual
  /-- Every free variable of the term satisfies `p`. -/
  @[expose] def AllFree (p : Nat → Prop) : ABT → Prop
    | .bvar i => p i
    | .node _ ks => AllFreeKids p ks

  @[expose] def AllFreeKids (p : Nat → Prop) : {ks : List Nat} → ScopedKids ks → Prop
    | _, .nil => True
    | _, .cons k b rest => AllFree (fun j => k ≤ j → p (j - k)) b ∧ AllFreeKids p rest
end

mutual
  theorem AllFree.mono : (t : ABT) → {p q : Nat → Prop} → (∀ i, p i → q i) →
      AllFree p t → AllFree q t
    | .bvar i, _, _, h, a => h i a
    | .node _ ks, _, _, h, a => AllFreeKids.mono ks h a

  theorem AllFreeKids.mono : {ks : List Nat} → (K : ScopedKids ks) → {p q : Nat → Prop} →
      (∀ i, p i → q i) → AllFreeKids p K → AllFreeKids q K
    | _, .nil, _, _, _, _ => trivial
    | _, .cons k b rest, _, _, h, a =>
      ⟨AllFree.mono b (fun j hj hk => h _ (hj hk)) a.1, AllFreeKids.mono rest h a.2⟩
end

mutual
  /-- Substitutions that agree on the free variables of a term agree on the term. -/
  theorem subst_agree : (t : ABT) → {p : Nat → Prop} → {σ τ : Nat → ABT} →
      (∀ i, p i → σ i = τ i) → AllFree p t → subst σ t = subst τ t
    | .bvar i, _, _, _, h, a => h i a
    | .node op ks, _, _, _, h, a => congrArg (ABT.node op) (substKids_agree ks h a)

  theorem substKids_agree : {ks : List Nat} → (K : ScopedKids ks) → {p : Nat → Prop} →
      {σ τ : Nat → ABT} → (∀ i, p i → σ i = τ i) → AllFreeKids p K →
      substKids σ K = substKids τ K
    | _, .nil, _, _, _, _, _ => rfl
    | _, .cons k b rest, p, σ, τ, h, a => by
      have hb : subst (liftSubst k σ) b = subst (liftSubst k τ) b :=
        subst_agree b (p := fun j => k ≤ j → p (j - k)) (by
          intro j hj
          unfold liftSubst
          by_cases hk : j < k
          · simp [hk]
          · simp only [hk, ↓reduceIte]
            rw [h (j - k) (hj (by omega))]) a.1
      simp only [substKids, hb, substKids_agree rest h a.2]
end

mutual
  theorem allFree_below : (t : ABT) → (b : Nat) → freeBound t ≤ b → AllFree (fun i => i < b) t
    | .bvar i, b, h => by
      simp only [freeBound] at h
      exact (by omega : i < b)
    | .node _ ks, b, h => allFreeKids_below ks b h

  theorem allFreeKids_below : {ks : List Nat} → (K : ScopedKids ks) → (b : Nat) →
      freeBoundKids K ≤ b → AllFreeKids (fun i => i < b) K
    | _, .nil, _, _ => trivial
    | _, .cons k t rest, b, h => by
      simp only [freeBoundKids] at h
      have h' := Nat.max_le.mp h
      refine ⟨?_, allFreeKids_below rest b h'.2⟩
      exact AllFree.mono t (p := fun i => i < b + k) (fun j hj hk => by omega)
        (allFree_below t (b + k) (by omega))
end

end Aurora.MicroKernel.AuroracMicro

end
