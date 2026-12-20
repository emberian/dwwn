module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.DependentTyping.SubstitutionLaws
public import Aurora.Core.ABTAndCAM.CutValue
import all Aurora.Core.ABTAndCAM.Kernel
import all Aurora.Core.ModesAndGrades

public section

namespace Aurora.Core.DependentTyping

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Judge

/-! ## 3. Polarized Telescopes (`BinderSlot`), `UsageGrade ↷ FIPGrade` Algebra, & Fire-Triangle Gate -/

inductive Stratum where
  | zero
  | one
  deriving DecidableEq, Repr, Inhabited

/-- Unified polarized de Bruijn context entry on `ABT`:
- `valVar ty mode grade`: left-hand hypothesis $x :^q_m A$ in $\Gamma$;
- `coVar ty`: right-hand classical continuation hypothesis $\alpha : A^\perp$ in $\Delta$ (mode `.K` only). -/
inductive BinderSlot where
  | valVar (ty : ABT) (mode : AuroraMode) (grade : FIPGrade)
  | coVar  (ty : ABT)
  deriving DecidableEq

abbrev DepCtx := List BinderSlot
abbrev FIPVec := List FIPGrade

@[expose] def zeroFVec (n : Nat) : FIPVec := List.replicate n .zero

@[expose] def unitFVec (n idx : Nat) (g : FIPGrade) : FIPVec :=
  match n with
  | 0 => []
  | m + 1 =>
    match idx with
    | 0 => g :: zeroFVec m
    | j + 1 => .zero :: unitFVec m j g

@[expose] def addFVec : FIPVec → FIPVec → FIPVec
  | [], _ => []
  | _, [] => []
  | g₁ :: r₁, g₂ :: r₂ => g₁.add g₂ :: addFVec r₁ r₂

@[expose] def scaleFVec (u : UsageGrade) (γ : FIPVec) : FIPVec :=
  γ.map u.act

@[expose] def usageOfGrade : FIPGrade → UsageGrade
  | .zero => .zero
  | .uniq | .lin | .linExact => .one
  | .omega => .omega
  | .bot => .bot

@[expose] def subDemand (d' d : FIPGrade) : Bool :=
  match d with
  | .zero     => d' == .zero
  | .lin      => d' == .lin
  | .linExact => d' == .lin || d' == .linExact
  | .uniq     => d' == .lin || d' == .linExact || d' == .uniq
  | .omega    => d' == .zero || d' == .lin || d' == .omega
  | .bot      => false

@[expose] def subFVecB (σ : Stratum) : Nat → FIPVec → FIPVec → Bool
  | 0, [], [] => true
  | n + 1, d' :: γ', d :: γ =>
    (match σ with
     | .zero => d' == .zero && d == .zero
     | .one  => subDemand d' d) && subFVecB σ n γ' γ
  | _, _, _ => false

@[expose] def validFVecB (σ : Stratum) (n : Nat) (γ : FIPVec) : Bool :=
  subFVecB σ n γ γ

/-- Pointwise sub-demand relation `SubFVec σ n γ' γ` across `n` context slots. -/
inductive SubFVec (σ : Stratum) : Nat → FIPVec → FIPVec → Prop where
  | nil : SubFVec σ 0 [] []
  | cons {n : Nat} {d' d : FIPGrade} {γ' γ : FIPVec}
      (hSub : (match σ with
               | .zero => d' == .zero && d == .zero
               | .one  => subDemand d' d) = true)
      (hTail : SubFVec σ n γ' γ) :
      SubFVec σ (n + 1) (d' :: γ') (d :: γ)

@[expose] def ValidFVec (σ : Stratum) (n : Nat) (γ : FIPVec) : Prop :=
  SubFVec σ n γ γ

theorem subFVec_of_bool {σ : Stratum} :
    {n : Nat} → {γ' γ : FIPVec} → subFVecB σ n γ' γ = true → SubFVec σ n γ' γ
  | 0, [], [], _ => .nil
  | _ + 1, _ :: _, _ :: _, h => by
    simp only [subFVecB, Bool.and_eq_true] at h
    exact .cons h.1 (subFVec_of_bool h.2)

theorem subFVecB_of_subFVec {σ : Stratum} {n : Nat} {γ' γ : FIPVec}
    (h : SubFVec σ n γ' γ) : subFVecB σ n γ' γ = true := by
  induction h with
  | nil => rfl
  | cons hHd _ ih =>
    simp only [subFVecB, Bool.and_eq_true]
    exact ⟨hHd, ih⟩

theorem subDemand_refl_iff (d : FIPGrade) : subDemand d d = (d != .bot) := by
  cases d <;> rfl

theorem subDemand_ne_bot {d' d : FIPGrade} (h : subDemand d' d = true) :
    d' ≠ .bot ∧ d ≠ .bot := by
  revert h; cases d' <;> cases d <;> decide

theorem subDemand_refl_of_left {d' d : FIPGrade} (h : subDemand d' d = true) :
    subDemand d' d' = true ∧ subDemand d d = true := by
  revert h; cases d' <;> cases d <;> decide

theorem subDemand_trans {a b c : FIPGrade} :
    subDemand a b = true → subDemand b c = true → subDemand a c = true := by
  cases a <;> cases b <;> cases c <;> decide

theorem subDemand_add_mono {a' a b' b : FIPGrade} :
    subDemand a' a = true → subDemand b' b = true → subDemand (a.add b) (a.add b) = true →
    subDemand (a'.add b') (a.add b) = true := by
  cases a' <;> cases a <;> cases b' <;> cases b <;> decide

theorem subDemand_act_mono {d' d g : FIPGrade}
    (hd : subDemand d' d = true)
    (hOk : subDemand ((usageOfGrade d).act g) ((usageOfGrade d).act g) = true) :
    subDemand ((usageOfGrade d').act g) ((usageOfGrade d).act g) = true := by
  revert hd hOk
  cases d' <;> cases d <;> cases g <;> decide

theorem subDemand_scale_mono {u : UsageGrade} {g' g : FIPGrade}
    (hg : subDemand g' g = true)
    (hOk : subDemand (u.act g) (u.act g) = true) :
    subDemand (u.act g') (u.act g) = true := by
  revert hg hOk
  cases u <;> cases g' <;> cases g <;> decide

theorem subDemand_into_omega_act {g : FIPGrade}
    (hOk : subDemand (UsageGrade.omega.act g) (UsageGrade.omega.act g) = true) :
    subDemand g (UsageGrade.omega.act g) = true := by
  revert hOk
  cases g <;> decide

theorem usageOfGrade_add_act_eq {d₁ d₂ g : FIPGrade}
    (hAdd : subDemand (d₁.add d₂) (d₁.add d₂) = true)
    (hAct : subDemand ((usageOfGrade (d₁.add d₂)).act g) ((usageOfGrade (d₁.add d₂)).act g) = true) :
    (usageOfGrade (d₁.add d₂)).act g = ((usageOfGrade d₁).act g).add ((usageOfGrade d₂).act g) := by
  revert hAdd hAct
  cases d₁ <;> cases d₂ <;> cases g <;> decide

theorem usageOfGrade_act_act_eq {u : UsageGrade} {d g : FIPGrade}
    (hOk : subDemand (u.act d) (u.act d) = true) :
    (usageOfGrade (u.act d)).act g = u.act ((usageOfGrade d).act g) := by
  revert hOk
  cases u <;> cases d <;> cases g <;> decide

theorem subFVec_lengths {σ : Stratum} {n : Nat} {γ' γ : FIPVec}
    (h : SubFVec σ n γ' γ) : γ'.length = n ∧ γ.length = n := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih => exact ⟨congrArg Nat.succ ih.1, congrArg Nat.succ ih.2⟩

theorem subFVec_valid_ends {σ : Stratum} {n : Nat} {γ' γ : FIPVec}
    (h : SubFVec σ n γ' γ) : ValidFVec σ n γ' ∧ ValidFVec σ n γ := by
  induction h with
  | nil => exact ⟨.nil, .nil⟩
  | cons hHd _ ih =>
    cases σ with
    | zero =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hHd
      rcases hHd with ⟨rfl, rfl⟩
      exact ⟨.cons rfl ih.1, .cons rfl ih.2⟩
    | one =>
      obtain ⟨hL, hR⟩ := subDemand_refl_of_left hHd
      exact ⟨.cons hL ih.1, .cons hR ih.2⟩

theorem subFVec_trans {σ : Stratum} {n : Nat} {γ₁ γ₂ γ₃ : FIPVec}
    (h₁ : SubFVec σ n γ₁ γ₂) (h₂ : SubFVec σ n γ₂ γ₃) :
    SubFVec σ n γ₁ γ₃ := by
  induction h₁ generalizing γ₃ with
  | nil => cases h₂; exact .nil
  | cons hHd₁ _ ih =>
    cases h₂ with
    | cons hHd₂ hTl₂ =>
      refine .cons ?_ (ih hTl₂)
      cases σ with
      | zero =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hHd₁ hHd₂ ⊢
        exact ⟨hHd₁.1, hHd₂.2⟩
      | one => exact subDemand_trans hHd₁ hHd₂

theorem subFVec_eq_zeroFVec {n : Nat} {γ' γ : FIPVec}
    (h : SubFVec .zero n γ' γ) : γ' = zeroFVec n ∧ γ = zeroFVec n := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons hHd _ ih =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hHd
    rw [hHd.1, hHd.2, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

theorem validFVec_zeroFVec (σ : Stratum) : (n : Nat) → ValidFVec σ n (zeroFVec n)
  | 0 => .nil
  | n + 1 => .cons (by cases σ <;> rfl) (validFVec_zeroFVec σ n)

theorem validFVec_unitFVec (n idx : Nat) {g : FIPGrade} (hg : g ≠ .bot) :
    ValidFVec .one n (unitFVec n idx g) := by
  induction n generalizing idx with
  | zero => exact .nil
  | succ m ih =>
    cases idx with
    | zero =>
      have hSub : subDemand g g = true := by rw [subDemand_refl_iff]; exact bne_iff_ne.mpr hg
      exact .cons hSub (validFVec_zeroFVec .one m)
    | succ j =>
      exact .cons rfl (ih j)

@[simp] theorem addFVec_zero_left : (n : Nat) → {γ : FIPVec} → γ.length = n →
    addFVec (zeroFVec n) γ = γ
  | 0, [], _ => rfl
  | n + 1, g :: rest, h => by
    simp only [zeroFVec, List.replicate, addFVec, FIPGrade.add_zero_left]
    exact congrArg (g :: ·) (addFVec_zero_left n (Nat.succ.inj h))

@[simp] theorem addFVec_zero_right : (n : Nat) → {γ : FIPVec} → γ.length = n →
    addFVec γ (zeroFVec n) = γ
  | 0, [], _ => rfl
  | n + 1, g :: rest, h => by
    simp only [zeroFVec, List.replicate, addFVec, FIPGrade.zero_add]
    exact congrArg (g :: ·) (addFVec_zero_right n (Nat.succ.inj h))

@[simp] theorem scaleFVec_zero : (n : Nat) → {γ : FIPVec} → γ.length = n →
    scaleFVec .zero γ = zeroFVec n
  | 0, [], _ => rfl
  | n + 1, _ :: _, h => congrArg (FIPGrade.zero :: ·) (scaleFVec_zero n (Nat.succ.inj h))

@[simp] theorem scaleFVec_one : (γ : FIPVec) → scaleFVec .one γ = γ
  | [] => rfl
  | g :: rest => congrArg (g :: ·) (scaleFVec_one rest)

@[simp] theorem scaleFVec_zeroFVec (u : UsageGrade) : (n : Nat) →
    scaleFVec u (zeroFVec n) = zeroFVec n
  | 0 => rfl
  | n + 1 => by
    have hu0 : u.act .zero = .zero := by cases u <;> rfl
    simp only [zeroFVec, List.replicate, scaleFVec, List.map, hu0]
    exact congrArg (FIPGrade.zero :: ·) (scaleFVec_zeroFVec u n)

theorem subFVec_add_mono {σ : Stratum} {n : Nat} {γ₁' γ₁ γ₂' γ₂ : FIPVec}
    (h₁ : SubFVec σ n γ₁' γ₁) (h₂ : SubFVec σ n γ₂' γ₂)
    (hOk : ValidFVec σ n (addFVec γ₁ γ₂)) :
    SubFVec σ n (addFVec γ₁' γ₂') (addFVec γ₁ γ₂) := by
  induction h₁ generalizing γ₂' γ₂ with
  | nil => cases h₂; exact .nil
  | cons hHd₁ _ ih =>
    cases h₂ with
    | cons hHd₂ hTl₂ =>
      cases hOk with
      | cons hOkHd hOkTl =>
        refine .cons ?_ (ih hTl₂ hOkTl)
        cases σ with
        | zero =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hHd₁ hHd₂ ⊢
          rw [hHd₁.1, hHd₁.2, hHd₂.1, hHd₂.2]
          exact ⟨rfl, rfl⟩
        | one => exact subDemand_add_mono hHd₁ hHd₂ hOkHd

theorem subFVec_scale_mono {σ : Stratum} {u : UsageGrade} {n : Nat} {γ' γ : FIPVec}
    (h : SubFVec σ n γ' γ)
    (hOk : ValidFVec σ n (scaleFVec u γ)) :
    SubFVec σ n (scaleFVec u γ') (scaleFVec u γ) := by
  induction h with
  | nil => exact .nil
  | cons hHd _ ih =>
    cases hOk with
    | cons hOkHd hOkTl =>
      refine .cons ?_ (ih hOkTl)
      cases σ with
      | zero =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hHd ⊢
        have hu0 : u.act .zero = .zero := by cases u <;> rfl
        rw [hHd.1, hHd.2, hu0]
        exact ⟨rfl, rfl⟩
      | one => exact subDemand_scale_mono hHd hOkHd

theorem subFVec_act_grade_mono {d' d : FIPGrade} {n : Nat} {γ : FIPVec}
    (hd : subDemand d' d = true)
    (hOk : ValidFVec .one n (scaleFVec (usageOfGrade d) γ)) :
    SubFVec .one n (scaleFVec (usageOfGrade d') γ) (scaleFVec (usageOfGrade d) γ) := by
  induction n generalizing γ with
  | zero =>
    cases γ with
    | nil => exact .nil
    | cons _ _ => cases hOk
  | succ m ih =>
    cases γ with
    | nil => cases hOk
    | cons g rest =>
      cases hOk with
      | cons hOkHd hOkTl =>
        exact .cons (subDemand_act_mono hd hOkHd) (ih hOkTl)

theorem subFVec_into_omega_scale {n : Nat} {γ : FIPVec}
    (hOk : ValidFVec .one n (scaleFVec .omega γ)) :
    SubFVec .one n γ (scaleFVec .omega γ) := by
  induction n generalizing γ with
  | zero =>
    cases γ with
    | nil => exact .nil
    | cons _ _ => cases hOk
  | succ m ih =>
    cases γ with
    | nil => cases hOk
    | cons g rest =>
      cases hOk with
      | cons hOkHd hOkTl =>
        exact .cons (subDemand_into_omega_act hOkHd) (ih hOkTl)

theorem subFVec_zero_add {σ : Stratum} {n : Nat} {γ₁ γ₂ : FIPVec}
    (h₁ : SubFVec σ n (zeroFVec n) γ₁) (h₂ : SubFVec σ n (zeroFVec n) γ₂) :
    SubFVec σ n (zeroFVec n) (addFVec γ₁ γ₂) := by
  induction n generalizing γ₁ γ₂ with
  | zero =>
    cases h₁; cases h₂; exact .nil
  | succ m ih =>
    cases h₁ with
    | @cons _ _ d₁ _ _ hd₁ tl₁ =>
      cases h₂ with
      | @cons _ _ d₂ _ _ hd₂ tl₂ =>
        refine .cons ?_ (ih tl₁ tl₂)
        cases σ with
        | zero =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hd₁ hd₂
          rw [hd₁.2, hd₂.2]; rfl
        | one =>
          revert hd₁ hd₂
          cases d₁ <;> cases d₂ <;> decide

theorem subFVec_append {σ : Stratum} {m n : Nat} {α' α β' β : FIPVec}
    (h₁ : SubFVec σ m α' α) (h₂ : SubFVec σ n β' β) :
    SubFVec σ (m + n) (α' ++ β') (α ++ β) := by
  induction h₁ with
  | nil => simpa using h₂
  | @cons m₀ _ _ _ _ hHd _ ih =>
    have hEq : (m₀ + 1) + n = (m₀ + n) + 1 := by omega
    rw [hEq]
    exact .cons hHd ih

theorem subFVec_split {σ : Stratum} :
    (m : Nat) → {n : Nat} → {γ' γ : FIPVec} →
    SubFVec σ (m + n) γ' γ →
    ∃ α' β' α β, γ' = α' ++ β' ∧ γ = α ++ β ∧ SubFVec σ m α' α ∧ SubFVec σ n β' β
  | 0, _, γ', γ, h =>
    ⟨[], γ', [], γ, rfl, rfl, .nil, by simpa using h⟩
  | m + 1, n, γ', γ, h => by
    have hEq : (m + 1) + n = (m + n) + 1 := by omega
    rw [hEq] at h
    cases h with
    | @cons _ d' d _ _ hHd hTl =>
      obtain ⟨α', β', α, β, rfl, rfl, hA, hB⟩ := subFVec_split m hTl
      exact ⟨d' :: α', β', d :: α, β, rfl, rfl, .cons hHd hA, hB⟩

@[expose] def NoCoVars : DepCtx → Prop
  | [] => True
  | .valVar _ _ _ :: rest => NoCoVars rest
  | .coVar _ :: _ => False

@[expose] def noCoVarsB : DepCtx → Bool
  | [] => true
  | .valVar _ _ _ :: rest => noCoVarsB rest
  | .coVar _ :: _ => false

theorem noCoVars_of_bool {Ξ : DepCtx} (h : noCoVarsB Ξ = true) : NoCoVars Ξ := by
  induction Ξ with
  | nil => trivial
  | cons s rest ih =>
    cases s with
    | valVar _ _ _ => exact ih h
    | coVar _ => cases h

/-! ### Fire-Triangle Substitution Safety Gate (`isSubstSafeABT`) -/

@[expose] def isSubstSafeHead : KernelOp → Option Bool
  | .Shift .upM0K => some true
  | .Shift .upGM0 => some true
  | .Shift .downM0K => some false
  | .Cocase arms => if arms == [0, 1] || arms == [1, 0] then some false else none
  | _ => none

mutual
  @[expose] def isSubstSafeABT : ABT → Bool
    | .bvar _ => true
    | .node op kids =>
      match isSubstSafeHead op with
      | some b => b
      | none   => isSubstSafeKids kids

  @[expose] def isSubstSafeKids : {ks : List Nat} → ScopedKids ks → Bool
    | _, .nil => true
    | _, .cons _ body rest => isSubstSafeABT body && isSubstSafeKids rest
end

/-- Canonical runtime value predicate for producer-focused positive/call-by-need cuts,
shared single-source with `Aurora.Core.Judge.isCutValue`. -/
@[expose] def isInertValABT : ABT → Bool :=
  Aurora.Core.Judge.isCutValue

mutual
  theorem isSubstSafe_rename (ξ : Nat → Nat) :
      (t : ABT) → isSubstSafeABT t = true → isSubstSafeABT (rename ξ t) = true
    | .bvar _, _ => rfl
    | .node op kids, h => by
      rw [rename]
      rw [isSubstSafeABT] at h ⊢
      cases hH : isSubstSafeHead op with
      | some b => rw [hH] at h; exact h
      | none => rw [hH] at h; exact isSubstSafeKids_rename ξ kids h

  theorem isSubstSafeKids_rename (ξ : Nat → Nat) :
      {ks : List Nat} → (kids : ScopedKids ks) →
      isSubstSafeKids kids = true → isSubstSafeKids (renameKids ξ kids) = true
    | _, .nil, _ => rfl
    | _, .cons k body rest, h => by
      simp only [isSubstSafeKids, Bool.and_eq_true, renameKids] at h ⊢
      exact ⟨isSubstSafe_rename (liftRen k ξ) body h.1, isSubstSafeKids_rename ξ rest h.2⟩
end

mutual
  theorem isSubstSafe_subst (σ : Nat → ABT) (hσ : ∀ i, isSubstSafeABT (σ i) = true) :
      (t : ABT) → isSubstSafeABT t = true → isSubstSafeABT (subst σ t) = true
    | .bvar i, _ => hσ i
    | .node op kids, h => by
      rw [subst]
      rw [isSubstSafeABT] at h ⊢
      cases hH : isSubstSafeHead op with
      | some b => rw [hH] at h; exact h
      | none => rw [hH] at h; exact isSubstSafeKids_subst σ hσ kids h

  theorem isSubstSafeKids_subst (σ : Nat → ABT) (hσ : ∀ i, isSubstSafeABT (σ i) = true) :
      {ks : List Nat} → (kids : ScopedKids ks) →
      isSubstSafeKids kids = true → isSubstSafeKids (substKids σ kids) = true
    | _, .nil, _ => rfl
    | _, .cons k body rest, h => by
      have hLift : ∀ j, isSubstSafeABT (liftSubst k σ j) = true := by
        intro j; unfold liftSubst
        by_cases hjk : j < k
        · simp [hjk, isSubstSafeABT]
        · simp only [hjk, ↓reduceIte]
          exact isSubstSafe_rename (· + k) (σ (j - k)) (hσ (j - k))
      simp only [isSubstSafeKids, Bool.and_eq_true, substKids] at h ⊢
      exact ⟨isSubstSafe_subst (liftSubst k σ) hLift body h.1,
             isSubstSafeKids_subst σ hσ rest h.2⟩
end

theorem isSubstSafe_substAt (c : Nat) {arg t : ABT}
    (hArg : isSubstSafeABT arg = true) (hT : isSubstSafeABT t = true) :
    isSubstSafeABT (substAt c arg t) = true := by
  apply isSubstSafe_subst (substAtEnv c arg) _ t hT
  intro i
  unfold substAtEnv
  by_cases hlt : i < c
  · simp only [hlt, ↓reduceIte, isSubstSafeABT]
  · by_cases heq : i = c
    · subst heq
      simp only [Nat.lt_irrefl, ↓reduceIte]
      exact isSubstSafe_rename (· + i) arg hArg
    · simp only [hlt, heq, ↓reduceIte, isSubstSafeABT]

end Aurora.Core.DependentTyping

end
