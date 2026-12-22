module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Rewrite.FutamuraLoop
public import Aurora.Rewrite.SupercompileTerm

/-! # The specialized guest loop collapses to its closed form

`futamura2CompileToTheta` turns the counter and accumulator guest into a
`thetaLoop` whose step adds the static increment once per iteration. For
every increment and every fuel, `supercompileLoop?` accepts that term and
returns a loop-free term with the same `evalSem` behaviour.
-/

public section
namespace Aurora.Rewrite.Futamura
open Aurora.Prelude Aurora.Core Aurora.Core.Syntax Aurora.Rewrite Aurora.Rewrite.Supercompile

set_option backward.match.sparseCases false

/-- For every static increment and fuel: the specializer's loop is accepted,
its static cost grows with the fuel while the residual cost does not, and the
two terms agree on every parameter environment and machine state. -/
theorem cyclicGuest_supercompiles (Sig : AlgSig) (δ : UInt64) (fuel : Nat) :
    ∃ θ θ' : WordLoopTerm Sig,
      futamura2CompileToTheta (Sig := Sig) cyclicCounterAccGuestCode δ fuel = some θ ∧
      supercompileLoop? Sig θ = some θ' ∧
      costDynamicWcet θ = fuel * 4 + 1 ∧
      costDynamicWcet θ' ≤ 2 ∧
      ∀ (φ : PhiEnv (FutamuraPhi Sig)) (st : MachineState),
        evalSem φ .nil st θ' = evalSem φ .nil st θ := by
  have low : (lowerResidualLoopToTheta Sig fuel (cyclicDescriptor δ)).isSome = true := rfl
  obtain ⟨θ, hθ⟩ := Option.isSome_iff_exists.mp low
  have compiled : futamura2CompileToTheta (Sig := Sig) cyclicCounterAccGuestCode δ fuel = some θ := by
    rw [futamura2CompileToTheta, checkedProcessTree_cyclic]
    exact hθ
  suffices facts : (raiseLoop? Sig θ).map (fun r => r.shape) =
        some ⟨.var 2, .var 1, .add (.var 2) (.const 1), .add (.var 3) (.const δ), .var 3⟩ ∧
      costDynamicWcet θ = fuel * 4 + 1 by
    obtain ⟨θ', hθ'⟩ := supercompileLoop?_of_shape Sig facts.1 (affineIncrement?_counting δ _)
    exact ⟨θ, θ', compiled, hθ', facts.2, supercompileLoop?_cost Sig hθ',
      fun φ st => supercompileLoop?_sound_env Sig hθ' φ st⟩
  have parts := hθ
  simp only [lowerResidualLoopToTheta, bind, Option.bind_eq_some_iff, pure, Option.some.injEq]
    at parts
  obtain ⟨ci, _, ca, _, step, hs, rfl⟩ := parts
  simp only [lowerResidualStep, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hs
  obtain ⟨lhs, hl, rhs, hr, nI, hnI, nA, hnA, out, ho, rfl⟩ := hs
  injection hl with hl
  injection hr with hr
  injection hnI with hnI
  injection hnA with hnA
  injection ho with ho
  subst hl hr hnI hnA ho
  refine ⟨?_, rfl⟩
  exact (raiseLoop?_shape Sig fuel ci ca _).trans
    ((raiseStep?_of_tree Sig _ _ rfl).trans (StepTree.equalityExit?_emitted _ _ _ _ _))

end Aurora.Rewrite.Futamura

end
