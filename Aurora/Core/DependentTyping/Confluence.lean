module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.DependentTyping.Development
import all Aurora.Core.ABTAndCAM.Kernel
import all Aurora.Core.ModesAndGrades

/-! # Complete development and confluence for guarded ABT reduction

The development is selected by the source alone. A congruence step on an
already present redex leaves a residual to contract. A contracting step
instead uses parallel substitution on the reducts of the children. -/

public section

namespace Aurora.Core.DependentTyping
open Aurora.Core Aurora.Core.ABT Aurora.Core.Judge

mutual
  /-- **Takahashi Triangle Property (`parRedABT_triangle`):**
  Every one-step parallel reduction `ParRedABT E U a b` reconverges in one parallel step into
  `completeDevABT E U a`. -/
  theorem parRedABT_triangle {E : GlobalEnv} {U : UnfoldSet} {a b : ABT} :
      ParRedABT E U a b → ParRedABT E U b (completeDevABT E U a)
    | .bvar i => .bvar i
    | .congNode op hk => completeDevHead_step op hk (parRedKids_triangle hk)
    | .betaApp q (A := A₀) (body := B₀) (a := a₀) hSafe hBody hArg => by
      have hEq : completeDevABT E U (mkApp q (mkLam q A₀ B₀) a₀) =
          substAt 0 (completeDevABT E U a₀) (completeDevABT E U B₀) := by
        cases q <;> change (if isSubstSafeABT a₀ then _ else _) = _ <;> rw [ite_eq_left hSafe]
      rw [hEq]
      exact ParRedABT.substAt0 (hArg.preserves_isSubstSafe hSafe)
        (parRedABT_triangle hArg) (parRedABT_triangle hBody)
    | .betaCoApp q (negA := A₀) (body := B₀) (th := a₀) hSafe hBody hArg => by
      have hEq : completeDevABT E U (mkCoApp q (mkCoLam q A₀ B₀) a₀) =
          substAt 0 (completeDevABT E U a₀) (completeDevABT E U B₀) := by
        cases q <;> change (if isSubstSafeABT a₀ then _ else _) = _ <;> rw [ite_eq_left hSafe]
      rw [hEq]
      exact ParRedABT.substAt0 (hArg.preserves_isSubstSafe hSafe)
        (parRedABT_triangle hArg) (parRedABT_triangle hBody)
    | .betaCut pol (p := p₀) (A := A₀) (consBody := c₀) hSafe hProd hCons => by
      have hEq : completeDevABT E U (mkCut pol p₀ A₀ c₀) =
          substAt 0 (completeDevABT E U p₀) (completeDevABT E U c₀) := by
        change (if isSubstSafeABT p₀ then _ else _) = _
        rw [ite_eq_left hSafe]
      rw [hEq]
      exact ParRedABT.substAt0 (hProd.preserves_isSubstSafe hSafe)
        (parRedABT_triangle hProd) (parRedABT_triangle hCons)
    | .betaDownUpK hP => by
      have ih := parRedABT_triangle hP
      exact ih
    | .betaDownUpL ht => by
      have ih := parRedABT_triangle ht
      exact ih
    | .betaIProjL hw => by
      have ih := parRedABT_triangle hw
      exact ih
    | .betaIProjR hp => by
      have ih := parRedABT_triangle hp
      exact ih
    | .iotaUnit hBr => by
      have ih := parRedABT_triangle hBr
      exact ih
    | .iotaEqRefl hBr => by
      have ih := parRedABT_triangle hBr
      exact ih
    | .iotaBoolTrue _ hT => by
      have ih := parRedABT_triangle hT
      exact ih
    | .iotaBoolFalse _ hF => by
      have ih := parRedABT_triangle hF
      exact ih
    | .iotaSumInl pol (A := A₀) (B := B₀) (a := a₀) (M := M₀) (lBr := l₀) (rBr := r₀) hSafe ha hl => by
      have hEq : completeDevABT E U (mkSumElim pol (mkInl A₀ B₀ a₀) M₀ l₀ r₀) =
          substAt 0 (completeDevABT E U a₀) (completeDevABT E U l₀) := by
        change (if isSubstSafeABT a₀ then _ else _) = _
        rw [ite_eq_left hSafe]
      rw [hEq]
      exact ParRedABT.substAt0 (ha.preserves_isSubstSafe hSafe)
        (parRedABT_triangle ha) (parRedABT_triangle hl)
    | .iotaSumInr pol (A := A₀) (B := B₀) (b := b₀) (M := M₀) (lBr := l₀) (rBr := r₀) hSafe hb hr => by
      have hEq : completeDevABT E U (mkSumElim pol (mkInr A₀ B₀ b₀) M₀ l₀ r₀) =
          substAt 0 (completeDevABT E U b₀) (completeDevABT E U r₀) := by
        change (if isSubstSafeABT b₀ then _ else _) = _
        rw [ite_eq_left hSafe]
      rw [hEq]
      exact ParRedABT.substAt0 (hb.preserves_isSubstSafe hSafe)
        (parRedABT_triangle hb) (parRedABT_triangle hr)
    | .iotaLetPair pol q (A := A₀) (B := B₀) (a := a₀) (b := b₀) (M := M₀) (body := bd₀)
        hSa hSb ha hb hBody => by
      have hEq : completeDevABT E U (mkLetPair pol (mkPair q A₀ B₀ a₀ b₀) M₀ bd₀) =
          subst2ABT (completeDevABT E U a₀) (completeDevABT E U b₀) (completeDevABT E U bd₀) := by
        cases q <;> change (if isSubstSafeABT a₀ && isSubstSafeABT b₀ then _ else _) = _ <;>
          rw [ite_eq_left (Bool.and_eq_true_iff.mpr ⟨hSa, hSb⟩)]
      rw [hEq]
      exact ParRedABT.subst2 (ha.preserves_isSubstSafe hSa) (hb.preserves_isSubstSafe hSb)
        (parRedABT_triangle ha) (parRedABT_triangle hb) (parRedABT_triangle hBody)
    | .prim64Bin op w₁ w₂ => .refl _
    | .deltaConst sym body envSealed hDef hCl hSafe hAllow => by
      have hEq : completeDevABT E U (.node (.Const sym) .nil) = body := by
        change developConst E U sym = body
        simp [developConst, hDef, hCl, hSafe, hAllow]
      rw [hEq]
      exact .refl body

  theorem parRedKids_triangle {E : GlobalEnv} {U : UnfoldSet}
      {ks : List Nat} {k₁ k₂ : ScopedKids ks} :
      ParRedKids E U k₁ k₂ → ParRedKids E U k₂ (completeDevKids E U k₁)
    | .nil => .nil
    | .cons k hb hr => .cons k (parRedABT_triangle hb) (parRedKids_triangle hr)
end

/-- The source edge is the residual of the reflexive parallel step. -/
theorem parRed_completeDev (E : GlobalEnv) (U : UnfoldSet) (t : ABT) :
    ParRedABT E U t (completeDevABT E U t) :=
  parRedABT_triangle (.refl t)

theorem parRedKids_completeDev (E : GlobalEnv) (U : UnfoldSet)
    {ks : List Nat} (kids : ScopedKids ks) : ParRedKids E U kids (completeDevKids E U kids) :=
  parRedKids_triangle (.refl kids)

/-- Both edges of the triangle, for every immediate reduct of the same source. -/
theorem ParRedABT.triangle {E : GlobalEnv} {U : UnfoldSet} {a b : ABT}
    (h : ParRedABT E U a b) :
    ParRedABT E U a (completeDevABT E U a) ∧ ParRedABT E U b (completeDevABT E U a) :=
  ⟨parRed_completeDev E U a, parRedABT_triangle h⟩

/-- Stability travels along the entire reduction path, including the join. -/
theorem ParStepsABT.preserves_isSubstSafe {E : GlobalEnv} {U : UnfoldSet} {a b : ABT}
    (h : ParStepsABT E U a b) (ha : isSubstSafeABT a = true) : isSubstSafeABT b = true := by
  induction h with
  | refl _ => exact ha
  | step hr _ ih => exact ih (hr.preserves_isSubstSafe ha)

/-- Strip a single parallel step past an arbitrary reduction path. -/
theorem parRed_parSteps_strip {E : GlobalEnv} {U : UnfoldSet} {a b c : ABT}
    (h1 : ParRedABT E U a b) (hs : ParStepsABT E U a c) :
    ∃ d : ABT, ParStepsABT E U b d ∧ ParRedABT E U c d := by
  induction hs generalizing b with
  | refl _ => exact ⟨b, .refl b, h1⟩
  | step hr _ ih =>
    obtain ⟨d, hCd, hRcd⟩ := ih hr.triangle.2
    exact ⟨d, .step h1.triangle.2 hCd, hRcd⟩

/-- Diverging parallel reduction paths join at a common reduct. -/
theorem ParRedABT.confluent {E : GlobalEnv} {U : UnfoldSet} {a b c : ABT}
    (h₁ : ParStepsABT E U a b) (h₂ : ParStepsABT E U a c) :
    ∃ d : ABT, ParStepsABT E U b d ∧ ParStepsABT E U c d := by
  induction h₁ generalizing c with
  | refl _ => exact ⟨c, h₂, .refl c⟩
  | step hr _ ih =>
    obtain ⟨c₁, hs₁, hr₁⟩ := parRed_parSteps_strip hr h₂
    obtain ⟨d, hbd, hc₁d⟩ := ih hs₁
    exact ⟨d, hbd, .step hr₁ hc₁d⟩

theorem parSteps_confluence {E : GlobalEnv} {U : UnfoldSet} {a b c : ABT}
    (h₁ : ParStepsABT E U a b) (h₂ : ParStepsABT E U a c) :
    ∃ d : ABT, ParStepsABT E U b d ∧ ParStepsABT E U c d :=
  ParRedABT.confluent h₁ h₂

/-- Join the two reducts of the middle term to compose conversions. -/
theorem ConvABT.trans {E : GlobalEnv} {U : UnfoldSet} {a b c : ABT}
    (h₁ : ConvABT E U a b) (h₂ : ConvABT E U b c) : ConvABT E U a c := by
  obtain ⟨C₁, ha₁, hb₁⟩ := h₁
  obtain ⟨C₂, hb₂, hc₂⟩ := h₂
  obtain ⟨D, hD₁, hD₂⟩ := ParRedABT.confluent hb₁ hb₂
  exact ⟨D, ha₁.trans hD₁, hc₂.trans hD₂⟩

theorem parSteps_cdIter (E : GlobalEnv) (U : UnfoldSet) :
    (fuel : Nat) → (t : ABT) → ParStepsABT E U t (cdIterABT E U fuel t)
  | 0, t => .refl t
  | fuel + 1, t =>
    .step (parRed_completeDev E U t) (parSteps_cdIter E U fuel (completeDevABT E U t))

/-- Decidable fuel-bounded conversion check via iterated complete development `cdIterABT`:
if `cdIterABT E U fuel A == cdIterABT E U fuel B`, then `ConvABT E U A B` holds immediately! -/
@[expose] def convCheckABT (E : GlobalEnv) (U : UnfoldSet) (fuel : Nat) (A B : ABT) : Bool :=
  cdIterABT E U fuel A == cdIterABT E U fuel B

theorem convCheckABT_sound {E : GlobalEnv} {U : UnfoldSet} {fuel : Nat} {A B : ABT}
    (h : convCheckABT E U fuel A B = true) : ConvABT E U A B := by
  have hEq : cdIterABT E U fuel A = cdIterABT E U fuel B := eq_of_abtEq h
  exact ⟨cdIterABT E U fuel A, parSteps_cdIter E U fuel A, hEq ▸ parSteps_cdIter E U fuel B⟩

end Aurora.Core.DependentTyping
