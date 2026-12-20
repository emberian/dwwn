module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.DependentTyping.Weakening
import all Aurora.Core.ABTAndCAM.Kernel
import all Aurora.Core.ModesAndGrades

public section

namespace Aurora.Core.DependentTyping

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Judge

/-! ### Context & Vector Substitution (`substCtxPrefix`, `substFVecAt`, `substAt_hasType`) -/

@[expose] def substSlot (c : Nat) (arg : ABT) : BinderSlot → BinderSlot
  | .valVar ty m q => .valVar (substAt c arg ty) m q
  | .coVar ty      => .coVar (substAt c arg ty)

@[expose] def substCtxPrefix (arg : ABT) : DepCtx → DepCtx
  | [] => []
  | s :: rest => substSlot rest.length arg s :: substCtxPrefix arg rest

@[simp] theorem substCtxPrefix_length (arg : ABT) (Ξ : DepCtx) :
    (substCtxPrefix arg Ξ).length = Ξ.length := by
  induction Ξ with
  | nil => rfl
  | cons _ rest ih => exact congrArg Nat.succ ih

theorem noCoVars_substCtxPrefix (arg : ABT) {Ξ : DepCtx} (h : NoCoVars Ξ) :
    NoCoVars (substCtxPrefix arg Ξ) := by
  induction Ξ with
  | nil => trivial
  | cons s rest ih =>
    cases s with
    | valVar _ _ _ => exact ih h
    | coVar _ => cases h

theorem eraseCoVars_substCtxPrefix (arg : ABT) (Ξ : DepCtx) :
    eraseCoVarsToZero (substCtxPrefix arg Ξ) = substCtxPrefix arg (eraseCoVarsToZero Ξ) := by
  induction Ξ with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | valVar ty m q =>
      simp only [substCtxPrefix, substSlot, eraseCoVarsToZero, eraseCoVarsToZero_length]
      exact congrArg (_ :: ·) ih
    | coVar _ =>
      simp only [substCtxPrefix, substSlot, eraseCoVarsToZero]
      exact congrArg (BinderSlot.valVar mkUnitTy .M0 .zero :: ·) ih

@[expose] def gradeAt : Nat → FIPVec → FIPGrade
  | _, [] => .zero
  | 0, d :: _ => d
  | c + 1, _ :: rest => gradeAt c rest

@[expose] def substFVecAt (n : Nat) (γ_arg : FIPVec) : Nat → FIPVec → FIPVec
  | _, [] => zeroFVec n
  | 0, d :: rest => addFVec (scaleFVec (usageOfGrade d) γ_arg) rest
  | c + 1, d :: rest => d :: substFVecAt n γ_arg c rest

private theorem gradeAt_zeroFVec : (c k : Nat) → gradeAt c (zeroFVec k) = .zero
  | 0, 0 => rfl
  | _ + 1, 0 => rfl
  | 0, _ + 1 => rfl
  | c + 1, k + 1 => gradeAt_zeroFVec c k

private theorem gradeAt_unitFVec_lt : (c n i : Nat) → (g : FIPGrade) → i < c →
    gradeAt c (unitFVec (c + 1 + n) i g) = .zero
  | 0, _, _, _, h => by omega
  | c + 1, n, 0, _, _ => by
    have h1 : (c + 1 + 1) + n = (c + 1 + n) + 1 := by omega
    rw [h1]; exact gradeAt_zeroFVec c (c + 1 + n)
  | c + 1, n, j + 1, g, h => by
    have h1 : (c + 1 + 1) + n = (c + 1 + n) + 1 := by omega
    rw [h1]; exact gradeAt_unitFVec_lt c n j g (by omega)

theorem gradeAt_unitFVec_eq : (c n : Nat) → (g : FIPGrade) →
    gradeAt c (unitFVec (c + 1 + n) c g) = g
  | 0, n, g => by
    have h1 : (0 + 1) + n = n + 1 := by omega
    rw [h1]; rfl
  | c + 1, n, g => by
    have h1 : (c + 1 + 1) + n = (c + 1 + n) + 1 := by omega
    rw [h1]; exact gradeAt_unitFVec_eq c n g

private theorem gradeAt_unitFVec_gt : (c n i : Nat) → (g : FIPGrade) → c < i →
    gradeAt c (unitFVec (c + 1 + n) i g) = .zero
  | 0, n, j + 1, _, _ => by
    have h1 : (0 + 1) + n = n + 1 := by omega
    rw [h1]; rfl
  | c + 1, n, j + 1, g, h => by
    have h1 : (c + 1 + 1) + n = (c + 1 + n) + 1 := by omega
    rw [h1]; exact gradeAt_unitFVec_gt c n j g (by omega)

private theorem gradeAt_addFVec : (c : Nat) → {γ₁ γ₂ : FIPVec} →
    c < γ₁.length → c < γ₂.length →
    gradeAt c (addFVec γ₁ γ₂) = (gradeAt c γ₁).add (gradeAt c γ₂)
  | _, [], _, h1, _ => by cases h1
  | _, _, [], _, h2 => by cases h2
  | 0, _ :: _, _ :: _, _, _ => rfl
  | c + 1, _ :: r₁, _ :: r₂, h1, h2 =>
    gradeAt_addFVec c (by simpa using h1) (by simpa using h2)

private theorem gradeAt_scaleFVec (u : UsageGrade) : (c : Nat) → {γ : FIPVec} →
    c < γ.length → gradeAt c (scaleFVec u γ) = u.act (gradeAt c γ)
  | _, [], h => by cases h
  | 0, _ :: _, _ => rfl
  | c + 1, _ :: r, h => gradeAt_scaleFVec u c (by simpa using h)

private theorem substFVecAt_zeroFVec : (c n : Nat) → {γ_arg : FIPVec} → γ_arg.length = n →
    substFVecAt n γ_arg c (zeroFVec (c + 1 + n)) = zeroFVec (c + n)
  | 0, n, γ_arg, hLen => by
    have h1 : (0 + 1) + n = n + 1 := by omega
    have h2 : 0 + n = n := by omega
    rw [h1, h2]
    dsimp only [zeroFVec, List.replicate, substFVecAt, usageOfGrade]
    rw [scaleFVec_zero n hLen]
    exact addFVec_zero_left n List.length_replicate
  | c + 1, n, γ_arg, hLen => by
    have h1 : (c + 1 + 1) + n = (c + 1 + n) + 1 := by omega
    have h2 : (c + 1) + n = (c + n) + 1 := by omega
    rw [h1]
    conv => rhs; rw [h2]
    exact congrArg (.zero :: ·) (substFVecAt_zeroFVec c n hLen)

theorem substFVecAt_unitFVec_lt : (c n i : Nat) → (g : FIPGrade) →
    {γ_arg : FIPVec} → γ_arg.length = n → i < c →
    substFVecAt n γ_arg c (unitFVec (c + 1 + n) i g) = unitFVec (c + n) i g
  | 0, _, _, _, _, _, h => by omega
  | c + 1, n, 0, g, γ_arg, hLen, _ => by
    have h1 : (c + 1 + 1) + n = (c + 1 + n) + 1 := by omega
    have h2 : (c + 1) + n = (c + n) + 1 := by omega
    rw [h1]
    conv => rhs; rw [h2]
    exact congrArg (g :: ·) (substFVecAt_zeroFVec c n hLen)
  | c + 1, n, j + 1, g, γ_arg, hLen, hlt => by
    have h1 : (c + 1 + 1) + n = (c + 1 + n) + 1 := by omega
    have h2 : (c + 1) + n = (c + n) + 1 := by omega
    rw [h1]
    conv => rhs; rw [h2]
    exact congrArg (.zero :: ·) (substFVecAt_unitFVec_lt c n j g hLen (by omega))

theorem substFVecAt_unitFVec_eq : (c n : Nat) → (g : FIPGrade) →
    {γ_arg : FIPVec} → γ_arg.length = n →
    substFVecAt n γ_arg c (unitFVec (c + 1 + n) c g) =
      zeroFVec c ++ scaleFVec (usageOfGrade g) γ_arg
  | 0, n, g, γ_arg, hLen => by
    have h1 : (0 + 1) + n = n + 1 := by omega
    rw [h1]
    dsimp only [unitFVec, substFVecAt, zeroFVec, List.replicate, List.nil_append]
    exact addFVec_zero_right n (by simp [scaleFVec, hLen])
  | c + 1, n, g, γ_arg, hLen => by
    have h1 : (c + 1 + 1) + n = (c + 1 + n) + 1 := by omega
    rw [h1]
    exact congrArg (.zero :: ·) (substFVecAt_unitFVec_eq c n g hLen)

private theorem unitFVec_len : (n i : Nat) → (g : FIPGrade) → (unitFVec n i g).length = n
  | 0, _, _ => rfl
  | _ + 1, 0, _ => congrArg Nat.succ List.length_replicate
  | n + 1, i + 1, g => congrArg Nat.succ (unitFVec_len n i g)

theorem substFVecAt_unitFVec_gt : (c n i : Nat) → (g : FIPGrade) →
    {γ_arg : FIPVec} → γ_arg.length = n → c < i →
    substFVecAt n γ_arg c (unitFVec (c + 1 + n) i g) = unitFVec (c + n) (i - 1) g
  | 0, n, j + 1, g, γ_arg, hLen, _ => by
    have h1 : (0 + 1) + n = n + 1 := by omega
    have h2 : 0 + n = n := by omega
    rw [h1, h2]
    dsimp only [unitFVec, substFVecAt, usageOfGrade, Nat.add_sub_cancel]
    rw [scaleFVec_zero n hLen]
    exact addFVec_zero_left n (unitFVec_len n j g)
  | c + 1, n, j + 1, g, γ_arg, hLen, hgt => by
    have h1 : (c + 1 + 1) + n = (c + 1 + n) + 1 := by omega
    have h2 : (c + 1) + n = (c + n) + 1 := by omega
    have hsub : (j + 1) - 1 = (j - 1) + 1 := by omega
    rw [h1, hsub]
    conv => rhs; rw [h2]
    exact congrArg (.zero :: ·) (substFVecAt_unitFVec_gt c n j g hLen (by omega))

theorem addFVec_assoc : {α β δ : FIPVec} →
    α.length = β.length → β.length = δ.length →
    addFVec (addFVec α β) δ = addFVec α (addFVec β δ)
  | [], [], [], _, _ => rfl
  | a :: α, b :: β, d :: δ, h1, h2 => by
    simp only [addFVec, FIPGrade.add_assoc]
    exact congrArg (_ :: ·) (addFVec_assoc (Nat.succ.inj h1) (Nat.succ.inj h2))

theorem addFVec_comm : {α β : FIPVec} → α.length = β.length →
    addFVec α β = addFVec β α
  | [], [], _ => rfl
  | a :: α, b :: β, h => by
    simp only [addFVec, FIPGrade.add_comm a b]
    exact congrArg (_ :: ·) (addFVec_comm (Nat.succ.inj h))

private theorem scaleFVec_usage_add {d₁ d₂ : FIPGrade} {n : Nat} {γ_arg : FIPVec}
    (hAdd : subDemand (d₁.add d₂) (d₁.add d₂) = true)
    (hAct : ValidFVec .one n (scaleFVec (usageOfGrade (d₁.add d₂)) γ_arg)) :
    scaleFVec (usageOfGrade (d₁.add d₂)) γ_arg =
      addFVec (scaleFVec (usageOfGrade d₁) γ_arg) (scaleFVec (usageOfGrade d₂) γ_arg) := by
  induction n generalizing γ_arg with
  | zero =>
    cases γ_arg with
    | nil => rfl
    | cons _ _ => cases hAct
  | succ m ih =>
    cases γ_arg with
    | nil => cases hAct
    | cons g rest =>
      cases hAct with
      | cons hHd hTl =>
        simp only [scaleFVec, List.map, addFVec]
        rw [usageOfGrade_add_act_eq hAdd hHd]
        exact congrArg (_ :: ·) (ih hTl)

private theorem addFVec_four_swap : {α β γ δ : FIPVec} →
    α.length = β.length → β.length = γ.length → γ.length = δ.length →
    addFVec (addFVec α β) (addFVec γ δ) = addFVec (addFVec α γ) (addFVec β δ)
  | [], [], [], [], _, _, _ => rfl
  | a :: α, b :: β, c :: γ, d :: δ, h1, h2, h3 => by
    have h4 : (a.add b).add (c.add d) = (a.add c).add (b.add d) := by
      rw [FIPGrade.add_assoc, FIPGrade.add_assoc, ← FIPGrade.add_assoc b, FIPGrade.add_comm b c, FIPGrade.add_assoc c]
    simp only [addFVec, h4]
    exact congrArg (_ :: ·) (addFVec_four_swap (Nat.succ.inj h1) (Nat.succ.inj h2) (Nat.succ.inj h3))

private theorem substFVecAt_addFVec :
    (c n : Nat) → {γ_arg γ₁ γ₂ : FIPVec} →
    γ_arg.length = n →
    γ₁.length = c + 1 + n →
    γ₂.length = c + 1 + n →
    ValidFVec .one (c + 1 + n) (addFVec γ₁ γ₂) →
    ValidFVec .one n (scaleFVec (usageOfGrade (gradeAt c (addFVec γ₁ γ₂))) γ_arg) →
    substFVecAt n γ_arg c (addFVec γ₁ γ₂) =
      addFVec (substFVecAt n γ_arg c γ₁) (substFVecAt n γ_arg c γ₂)
  | 0, n, _, [], _, _, h1, _, _, _ => by simp at h1; omega
  | 0, n, _, _ :: _, [], _, _, h2, _, _ => by simp at h2; omega
  | 0, n, γ_arg, d₁ :: r₁, d₂ :: r₂, hArg, h1, h2, hValAdd, hValSc => by
    have hr1 : r₁.length = n := by simp at h1; omega
    have hr2 : r₂.length = n := by simp at h2; omega
    have hEqLen : (0 + 1) + n = n + 1 := by omega
    rw [hEqLen] at hValAdd
    cases hValAdd with
    | cons hAddHd _ =>
      dsimp only [addFVec, substFVecAt, gradeAt] at hValSc ⊢
      rw [scaleFVec_usage_add hAddHd hValSc]
      have hSc1 : (scaleFVec (usageOfGrade d₁) γ_arg).length = n := by simp [scaleFVec, hArg]
      have hSc2 : (scaleFVec (usageOfGrade d₂) γ_arg).length = n := by simp [scaleFVec, hArg]
      exact addFVec_four_swap (hSc1.trans hSc2.symm) (hSc2.trans hr1.symm) (hr1.trans hr2.symm)
  | c + 1, n, _, [], _, _, h1, _, _, _ => by simp at h1; omega
  | c + 1, n, _, _ :: _, [], _, _, h2, _, _ => by simp at h2; omega
  | c + 1, n, γ_arg, d₁ :: r₁, d₂ :: r₂, hArg, h1, h2, hValAdd, hValSc => by
    have hEqLen : (c + 1 + 1) + n = (c + 1 + n) + 1 := by omega
    rw [hEqLen] at hValAdd
    cases hValAdd with
    | cons _ hAddTl =>
      dsimp only [addFVec, substFVecAt, gradeAt] at hValSc ⊢
      exact congrArg ((d₁.add d₂) :: ·)
        (substFVecAt_addFVec c n hArg
          (by simp at h1; omega) (by simp at h2; omega) hAddTl hValSc)

private theorem scaleFVec_usage_act {u : UsageGrade} {d : FIPGrade}
    (hOk : subDemand (u.act d) (u.act d) = true) :
    (γ_arg : FIPVec) →
    scaleFVec (usageOfGrade (u.act d)) γ_arg = scaleFVec u (scaleFVec (usageOfGrade d) γ_arg)
  | [] => rfl
  | g :: rest => by
    simp only [scaleFVec, List.map, usageOfGrade_act_act_eq hOk]
    exact congrArg (_ :: ·) (scaleFVec_usage_act hOk rest)

private theorem scaleFVec_addFVec (u : UsageGrade) : {α β : FIPVec} →
    α.length = β.length →
    scaleFVec u (addFVec α β) = addFVec (scaleFVec u α) (scaleFVec u β)
  | [], [], _ => rfl
  | a :: α, b :: β, h => by
    simp only [scaleFVec, List.map, addFVec, UsageGrade.act_distrib_grade_add]
    exact congrArg (_ :: ·) (scaleFVec_addFVec u (Nat.succ.inj h))

private theorem substFVecAt_scaleFVec (u : UsageGrade) :
    (c n : Nat) → {γ_arg γ : FIPVec} →
    γ_arg.length = n →
    γ.length = c + 1 + n →
    ValidFVec .one (c + 1 + n) (scaleFVec u γ) →
    substFVecAt n γ_arg c (scaleFVec u γ) = scaleFVec u (substFVecAt n γ_arg c γ)
  | 0, n, _, [], _, hG, _ => by simp at hG; omega
  | 0, n, γ_arg, d :: rest, hArg, hG, hValSc => by
    have hEqLen : (0 + 1) + n = n + 1 := by omega
    rw [hEqLen] at hValSc
    cases hValSc with
    | cons hHd _ =>
      dsimp only [scaleFVec, List.map, substFVecAt]
      change addFVec (scaleFVec (usageOfGrade (u.act d)) γ_arg) (scaleFVec u rest) =
        scaleFVec u (addFVec (scaleFVec (usageOfGrade d) γ_arg) rest)
      rw [scaleFVec_usage_act hHd γ_arg,
          scaleFVec_addFVec u (by simp [scaleFVec, hArg]; simp at hG; omega)]
  | c + 1, n, _, [], _, hG, _ => by simp at hG; omega
  | c + 1, n, γ_arg, d :: rest, hArg, hG, hValSc => by
    have hEqLen : (c + 1 + 1) + n = (c + 1 + n) + 1 := by omega
    rw [hEqLen] at hValSc
    cases hValSc with
    | cons _ hTl =>
      dsimp only [scaleFVec, List.map, substFVecAt]
      exact congrArg ((u.act d) :: ·)
        (substFVecAt_scaleFVec u c n hArg (by simp at hG; omega) hTl)

theorem validFVec_add_parts {n : Nat} {α β : FIPVec}
    (h : ValidFVec .one n (addFVec α β))
    (hL1 : α.length = n) (hL2 : β.length = n) :
    ValidFVec .one n α ∧ ValidFVec .one n β := by
  induction n generalizing α β with
  | zero =>
    cases α with
    | nil => cases β with | nil => exact ⟨.nil, .nil⟩ | cons _ _ => cases hL2
    | cons _ _ => cases hL1
  | succ m ih =>
    cases α with
    | nil => cases hL1
    | cons a r₁ =>
      cases β with
      | nil => cases hL2
      | cons b r₂ =>
        cases h with
        | cons hHd hTl =>
          have hParts : subDemand a a = true ∧ subDemand b b = true := by
            revert hHd; cases a <;> cases b <;> decide
          obtain ⟨ih1, ih2⟩ := ih hTl (Nat.succ.inj hL1) (Nat.succ.inj hL2)
          exact ⟨.cons hParts.1 ih1, .cons hParts.2 ih2⟩

private theorem validFVec_scale_inner {u : UsageGrade} (hu : u = .one ∨ u = .omega)
    {n : Nat} {γ : FIPVec}
    (h : ValidFVec .one n (scaleFVec u γ)) :
    ValidFVec .one n γ := by
  induction n generalizing γ with
  | zero =>
    cases γ with | nil => exact .nil | cons _ _ => cases h
  | succ m ih =>
    cases γ with
    | nil => cases h
    | cons d rest =>
      cases h with
      | cons hHd hTl =>
        have hd : subDemand d d = true := by
          revert hHd hu; cases u <;> cases d <;> decide
        exact .cons hd (ih hTl)

theorem validFVec_scale_of_substFVecAt :
    (c n : Nat) → {γ_arg γ : FIPVec} →
    γ_arg.length = n →
    γ.length = c + 1 + n →
    ValidFVec .one (c + n) (substFVecAt n γ_arg c γ) →
    ValidFVec .one n (scaleFVec (usageOfGrade (gradeAt c γ)) γ_arg)
  | 0, n, _, [], _, hG, _ => by simp at hG; omega
  | 0, n, γ_arg, d :: rest, hArg, hG, hVal => by
    have h1 : 0 + n = n := by omega
    rw [h1] at hVal
    dsimp only [gradeAt, substFVecAt] at hVal ⊢
    exact (validFVec_add_parts hVal (by simp [scaleFVec, hArg]) (by simp at hG; omega)).1
  | c + 1, n, _, [], _, hG, _ => by simp at hG; omega
  | c + 1, n, γ_arg, _ :: rest, hArg, hG, hVal => by
    have h1 : (c + 1) + n = (c + n) + 1 := by omega
    rw [h1] at hVal
    cases hVal with
    | cons _ hTl =>
      exact validFVec_scale_of_substFVecAt c n hArg (by simp at hG; omega) hTl

theorem subFVec_substFVecAt_valid :
    (c n : Nat) → {γ_arg γ' γ : FIPVec} →
    SubFVec .one (c + 1 + n) γ' γ →
    ValidFVec .one n (scaleFVec (usageOfGrade (gradeAt c γ)) γ_arg) →
    ValidFVec .one (c + n) (substFVecAt n γ_arg c γ) →
    SubFVec .one (c + n) (substFVecAt n γ_arg c γ') (substFVecAt n γ_arg c γ)
  | 0, n, γ_arg, γ', γ, hSub, hScOk, hSubstOk => by
    have h1 : (0 + 1) + n = n + 1 := by omega
    have h2 : 0 + n = n := by omega
    rw [h1] at hSub
    rw [h2] at hSubstOk ⊢
    cases hSub with
    | cons hHd hTl =>
      dsimp only [gradeAt, substFVecAt] at hScOk hSubstOk ⊢
      exact subFVec_add_mono (subFVec_act_grade_mono hHd hScOk) hTl hSubstOk
  | c + 1, n, γ_arg, γ', γ, hSub, hScOk, hSubstOk => by
    have h1 : (c + 1 + 1) + n = (c + 1 + n) + 1 := by omega
    have h2 : (c + 1) + n = (c + n) + 1 := by omega
    rw [h1] at hSub
    rw [h2] at hSubstOk ⊢
    cases hSub with
    | cons hHd hTl =>
      cases hSubstOk with
      | cons _ hSubstTl =>
        exact .cons hHd (subFVec_substFVecAt_valid c n hTl hScOk hSubstTl)

/-! ### Context Lookup Lemmas Under `substCtxPrefix` -/

private theorem rename_shift1_substAt (m : Nat) (arg B : ABT) :
    ABT.rename (· + 1) (substAt m arg B) =
      substAt (m + 1) arg (ABT.rename (· + 1) B) := by
  simpa only [liftRen_zero] using rename_shift_substAt_le 0 m (Nat.zero_le _) arg B

theorem lookup_subst_valVar_lt (arg : ABT) (Ξ_pre Ξ_post : DepCtx) (s_cut : BinderSlot)
    {i : Nat} {A₀ : ABT} {m₀ : AuroraMode} {q₀ : FIPGrade}
    (hlt : i < Ξ_pre.length)
    (hLk : (Ξ_pre ++ [s_cut] ++ Ξ_post)[i]? = some (.valVar A₀ m₀ q₀)) :
    ∃ A₁,
      (substCtxPrefix arg Ξ_pre ++ Ξ_post)[i]? = some (.valVar A₁ m₀ q₀) ∧
      ABT.rename (· + (i + 1)) A₁ = substAt Ξ_pre.length arg (ABT.rename (· + (i + 1)) A₀) := by
  induction Ξ_pre generalizing i with
  | nil => cases hlt
  | cons s rest ih =>
    cases i with
    | zero =>
      simp only [List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at hLk
      subst hLk
      exact ⟨substAt rest.length arg A₀, by simp [substCtxPrefix, substSlot],
             rename_shift1_substAt rest.length arg A₀⟩
    | succ j =>
      simp only [List.cons_append, List.getElem?_cons_succ] at hLk
      obtain ⟨A₁, hLk1, hEq1⟩ := ih (by simp at hlt; omega) hLk
      refine ⟨A₁, by simpa [substCtxPrefix] using hLk1, ?_⟩
      calc ABT.rename (· + (j + 2)) A₁
          = ABT.rename (· + 1) (ABT.rename (· + (j + 1)) A₁) := by
            rw [ABT.rename_rename]; apply rename_ext; intro x; omega
        _ = ABT.rename (· + 1) (substAt rest.length arg (ABT.rename (· + (j + 1)) A₀)) := by
            rw [hEq1]
        _ = substAt (rest.length + 1) arg (ABT.rename (· + 1) (ABT.rename (· + (j + 1)) A₀)) :=
            rename_shift1_substAt rest.length arg _
        _ = substAt (rest.length + 1) arg (ABT.rename (· + (j + 2)) A₀) := by
            congr 1; rw [ABT.rename_rename]; apply rename_ext; intro x; omega

theorem lookup_subst_valVar_gt (arg : ABT) (Ξ_pre Ξ_post : DepCtx) (s_cut : BinderSlot)
    {i : Nat} {A₀ : ABT} {m₀ : AuroraMode} {q₀ : FIPGrade}
    (hgt : Ξ_pre.length < i)
    (hLk : (Ξ_pre ++ [s_cut] ++ Ξ_post)[i]? = some (.valVar A₀ m₀ q₀)) :
    (substCtxPrefix arg Ξ_pre ++ Ξ_post)[i - 1]? = some (.valVar A₀ m₀ q₀) := by
  have h1 : ¬ (i < Ξ_pre.length) := by omega
  have h2 : ¬ (i < (Ξ_pre ++ [s_cut]).length) := by simp; omega
  have h3 : ¬ (i - 1 < (substCtxPrefix arg Ξ_pre).length) := by simp; omega
  rw [List.getElem?_append_right (Nat.not_lt.mp h2)] at hLk
  rw [List.getElem?_append_right (Nat.not_lt.mp h3)]
  have hIdx : (i - 1) - (substCtxPrefix arg Ξ_pre).length = i - (Ξ_pre ++ [s_cut]).length := by
    simp; omega
  rw [hIdx]; exact hLk

theorem lookup_subst_coVar (arg : ABT) (Ξ_pre Ξ_post : DepCtx)
    {A_cut : ABT} {m_cut : AuroraMode} {q_cut : FIPGrade}
    {i : Nat} {A₀ : ABT}
    (hLk : (Ξ_pre ++ [BinderSlot.valVar A_cut m_cut q_cut] ++ Ξ_post)[i]? = some (.coVar A₀)) :
    ∃ j A₁,
      substAt Ξ_pre.length arg (.bvar i) = .bvar j ∧
      (substCtxPrefix arg Ξ_pre ++ Ξ_post)[j]? = some (.coVar A₁) ∧
      ABT.rename (· + (j + 1)) A₁ = substAt Ξ_pre.length arg (ABT.rename (· + (i + 1)) A₀) := by
  by_cases hlt : i < Ξ_pre.length
  · refine ⟨i, ?_⟩
    have hBv : substAt Ξ_pre.length arg (.bvar i) = .bvar i := substAt_bvar_lt _ _ _ hlt
    clear hBv
    induction Ξ_pre generalizing i with
    | nil => cases hlt
    | cons s rest ih =>
      cases i with
      | zero =>
        simp only [List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at hLk
        subst hLk
        exact ⟨substAt rest.length arg A₀, substAt_bvar_lt _ _ _ (by simp),
               by simp [substCtxPrefix, substSlot], rename_shift1_substAt rest.length arg A₀⟩
      | succ k =>
        simp only [List.cons_append, List.getElem?_cons_succ] at hLk
        have hklt : k < rest.length := by simp at hlt; omega
        obtain ⟨A₁, _, hLk1, hEq1⟩ := ih hLk hklt
        refine ⟨A₁, substAt_bvar_lt _ _ _ (by simp; omega),
                by simpa [substCtxPrefix] using hLk1, ?_⟩
        calc ABT.rename (· + (k + 2)) A₁
            = ABT.rename (· + 1) (ABT.rename (· + (k + 1)) A₁) := by
              rw [ABT.rename_rename]; apply rename_ext; intro x; omega
          _ = ABT.rename (· + 1) (substAt rest.length arg (ABT.rename (· + (k + 1)) A₀)) := by
              rw [hEq1]
          _ = substAt (rest.length + 1) arg (ABT.rename (· + (k + 2)) A₀) := by
              rw [rename_shift1_substAt, ABT.rename_rename]
              rfl
  · by_cases heq : i = Ξ_pre.length
    · subst heq
      have hAt : (Ξ_pre ++ [BinderSlot.valVar A_cut m_cut q_cut] ++ Ξ_post)[Ξ_pre.length]? =
          some (.valVar A_cut m_cut q_cut) := by
        rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      rw [hAt] at hLk; cases hLk
    · have hgt : Ξ_pre.length < i := by omega
      have h1 : ¬ (i < (Ξ_pre ++ [BinderSlot.valVar A_cut m_cut q_cut]).length) := by simp; omega
      have h2 : ¬ (i - 1 < (substCtxPrefix arg Ξ_pre).length) := by simp; omega
      rw [List.getElem?_append_right (Nat.not_lt.mp h1)] at hLk
      refine ⟨i - 1, A₀, substAt_bvar_gt _ _ _ hgt, ?_, ?_⟩
      · rw [List.getElem?_append_right (Nat.not_lt.mp h2)]
        have hIdx : (i - 1) - (substCtxPrefix arg Ξ_pre).length =
            i - (Ξ_pre ++ [BinderSlot.valVar A_cut m_cut q_cut]).length := by simp; omega
        rw [hIdx]; exact hLk
      · have hSub := substAt_rename_shift_gt Ξ_pre.length (i + 1) (by omega) arg A₀
        have hAr : (i - 1) + 1 = (i + 1) - 1 := by omega
        rw [hAr, hSub]

private theorem substAt_rename1_comm (c : Nat) (arg C : ABT) :
    substAt (c + 1) arg (ABT.rename (· + 1) C) =
      ABT.rename (· + 1) (substAt c arg C) := by
  unfold substAt
  rw [← liftSubst_substAtEnv 1 c arg]
  exact subst_liftSubst1_shift1 (substAtEnv c arg) C

@[expose] def outSubstFVec (σ : Stratum) (c n : Nat) (γ_arg γ : FIPVec) : FIPVec :=
  match σ with
  | .zero => zeroFVec (c + n)
  | .one  => substFVecAt n γ_arg c γ

theorem addFVec_length_eq : {α β : FIPVec} → {k : Nat} →
    α.length = k → β.length = k → (addFVec α β).length = k
  | [], [], 0, _, _ => rfl
  | _ :: _, _ :: _, _ + 1, h1, h2 =>
    congrArg Nat.succ (addFVec_length_eq (Nat.succ.inj h1) (Nat.succ.inj h2))

private theorem substFVecAt_length :
    (c n : Nat) → {γ_arg γ : FIPVec} →
    γ_arg.length = n → γ.length = c + 1 + n →
    (substFVecAt n γ_arg c γ).length = c + n
  | 0, n, _, [], _, hG => by simp at hG; omega
  | 0, n, γ_arg, d :: rest, hArg, hG => by
    dsimp only [substFVecAt]
    have hR : rest.length = n := by simp at hG; omega
    have hS : (scaleFVec (usageOfGrade d) γ_arg).length = n := by simp [scaleFVec, hArg]
    rw [addFVec_length_eq hS hR]; omega
  | c + 1, n, _, [], _, hG => by simp at hG; omega
  | c + 1, n, γ_arg, _ :: rest, hArg, hG => by
    dsimp only [substFVecAt, List.length_cons]
    rw [substFVecAt_length c n hArg (by simp at hG; omega)]; omega

theorem outSubstFVec_zero (σ : Stratum) (arg : ABT) (Ξ_pre Ξ_post : DepCtx)
    (s_cut : BinderSlot) {γ_arg : FIPVec} (hArgLen : γ_arg.length = Ξ_post.length) :
    outSubstFVec σ Ξ_pre.length Ξ_post.length γ_arg
      (zeroFVec (Ξ_pre ++ [s_cut] ++ Ξ_post).length) =
    zeroFVec (substCtxPrefix arg Ξ_pre ++ Ξ_post).length := by
  cases σ with
  | zero => simp [outSubstFVec, List.length_append]
  | one =>
    have h1 : (Ξ_pre ++ [s_cut] ++ Ξ_post).length = Ξ_pre.length + 1 + Ξ_post.length := by
      simp [List.length_append]; omega
    rw [outSubstFVec, h1, substFVecAt_zeroFVec _ _ hArgLen]; simp [List.length_append]

theorem outSubstFVec_cons (σ : Stratum) (d : FIPGrade) (c n : Nat) (γ_arg γ : FIPVec)
    (hd : (σ == .zero → d = .zero)) :
    outSubstFVec σ (c + 1) n γ_arg (d :: γ) = d :: outSubstFVec σ c n γ_arg γ := by
  cases σ with
  | zero =>
    rw [hd rfl]
    have h1 : (c + 1) + n = (c + n) + 1 := by omega
    rw [outSubstFVec, outSubstFVec, h1]; rfl
  | one => rfl

theorem outSubstFVec_add_split (σ : Stratum) (c n : Nat)
    {γ_arg γ₁ γ₂ : FIPVec}
    (hArgLen : γ_arg.length = n)
    (hL1 : γ₁.length = c + 1 + n)
    (hL2 : γ₂.length = c + 1 + n)
    (hAddOk : ValidFVec σ (c + 1 + n) (addFVec γ₁ γ₂))
    (hSubstOk : ValidFVec σ (c + n) (outSubstFVec σ c n γ_arg (addFVec γ₁ γ₂))) :
    outSubstFVec σ c n γ_arg (addFVec γ₁ γ₂) =
      addFVec (outSubstFVec σ c n γ_arg γ₁) (outSubstFVec σ c n γ_arg γ₂) ∧
    ValidFVec σ (c + n) (outSubstFVec σ c n γ_arg γ₁) ∧
    ValidFVec σ (c + n) (outSubstFVec σ c n γ_arg γ₂) ∧
    (σ = .one → gradeAt c γ₁ ≠ .zero → gradeAt c (addFVec γ₁ γ₂) ≠ .zero) ∧
    (σ = .one → gradeAt c γ₂ ≠ .zero → gradeAt c (addFVec γ₁ γ₂) ≠ .zero) := by
  cases σ with
  | zero =>
    dsimp only [outSubstFVec] at hSubstOk ⊢
    refine ⟨(addFVec_zero_left _ List.length_replicate).symm, hSubstOk, hSubstOk,
            (fun h => by cases h), (fun h => by cases h)⟩
  | one =>
    dsimp only [outSubstFVec] at hSubstOk ⊢
    have hLAdd : (addFVec γ₁ γ₂).length = c + 1 + n := (subFVec_lengths hAddOk).1
    have hScAdd := validFVec_scale_of_substFVecAt c n hArgLen hLAdd hSubstOk
    have hEq := substFVecAt_addFVec c n hArgLen hL1 hL2 hAddOk hScAdd
    rw [hEq] at hSubstOk
    obtain ⟨hV1, hV2⟩ := validFVec_add_parts hSubstOk
      (substFVecAt_length c n hArgLen hL1) (substFVecAt_length c n hArgLen hL2)
    have hGr := gradeAt_addFVec c (by rw [hL1]; omega) (by rw [hL2]; omega)
    refine ⟨hEq, hV1, hV2, ?_, ?_⟩
    · intro _ hne h0
      rw [hGr] at h0
      have : gradeAt c γ₁ = .zero := by
        revert h0; generalize gradeAt c γ₁ = x; generalize gradeAt c γ₂ = y
        cases x <;> cases y <;> decide
      exact hne this
    · intro _ hne h0
      rw [hGr] at h0
      have : gradeAt c γ₂ = .zero := by
        revert h0; generalize gradeAt c γ₁ = x; generalize gradeAt c γ₂ = y
        cases x <;> cases y <;> decide
      exact hne this

theorem outSubstFVec_scale_split (σ : Stratum) (q : FIPGrade) (hq : q ≠ .bot)
    (c n : Nat) {γ_arg γ : FIPVec}
    (hArgLen : γ_arg.length = n)
    (hL : γ.length = c + 1 + n)
    (hScOk : ValidFVec σ (c + 1 + n) (scaleFVec (effUsage σ q) γ))
    (hSubstScOk : ValidFVec σ (c + n) (outSubstFVec σ c n γ_arg (scaleFVec (effUsage σ q) γ))) :
    outSubstFVec σ c n γ_arg (scaleFVec (effUsage σ q) γ) =
      scaleFVec (effUsage σ q) (outSubstFVec (argStratum σ q) c n γ_arg γ) ∧
    ValidFVec (argStratum σ q) (c + n) (outSubstFVec (argStratum σ q) c n γ_arg γ) ∧
    (argStratum σ q = .one → gradeAt c γ ≠ .zero →
     σ = .one ∧ gradeAt c (scaleFVec (effUsage σ q) γ) ≠ .zero) := by
  cases σ with
  | zero =>
    dsimp only [outSubstFVec, effUsage, argStratum] at hSubstScOk ⊢
    exact ⟨(scaleFVec_zeroFVec .zero (c + n)).symm, validFVec_zeroFVec .zero (c + n),
           fun h => by cases h⟩
  | one =>
    cases q with
    | bot => exact absurd rfl hq
    | zero =>
      simp only [outSubstFVec, effUsage, argStratum, usageOfGrade, beq_iff_eq,
        Bool.or_eq_true, reduceCtorEq, false_or, ↓reduceIte] at hSubstScOk ⊢
      rw [scaleFVec_zero _ hL, substFVecAt_zeroFVec _ _ hArgLen]
      exact ⟨(scaleFVec_zeroFVec .zero (c + n)).symm, validFVec_zeroFVec .zero (c + n),
             fun h => by cases h⟩
    | uniq | lin | linExact =>
      simp only [outSubstFVec, effUsage, argStratum, usageOfGrade, beq_iff_eq,
        Bool.or_eq_true, reduceCtorEq, false_or, ↓reduceIte] at hScOk hSubstScOk ⊢
      simp only [scaleFVec_one] at hSubstScOk ⊢
      exact ⟨trivial, hSubstScOk, fun _ hne => ⟨trivial, hne⟩⟩
    | omega =>
      simp only [outSubstFVec, effUsage, argStratum, usageOfGrade, beq_iff_eq,
        Bool.or_eq_true, reduceCtorEq, false_or, ↓reduceIte] at hScOk hSubstScOk ⊢
      have hEq := substFVecAt_scaleFVec .omega c n hArgLen hL hScOk
      rw [hEq] at hSubstScOk
      refine ⟨hEq, validFVec_scale_inner (Or.inr rfl) hSubstScOk, fun _ hne => ⟨trivial, ?_⟩⟩
      rw [gradeAt_scaleFVec .omega c (by rw [hL]; omega)]
      intro hAct0
      exact hne (by revert hAct0; generalize gradeAt c γ = x; cases x <;> decide)

theorem subFVec_live {n : Nat} {γ' γ : FIPVec}
    (sub : SubFVec .one n γ' γ) (c : Nat) :
    gradeAt c γ' ≠ .zero → gradeAt c γ ≠ .zero := by
  induction sub generalizing c with
  | nil => cases c <;> exact fun h => h
  | @cons _ a b _ _ hd _ ih =>
    cases c with
    | zero =>
      intro ha hb
      change b = .zero at hb
      subst b
      exact ha (eq_of_beq hd)
    | succ k => exact ih k

end Aurora.Core.DependentTyping

end
