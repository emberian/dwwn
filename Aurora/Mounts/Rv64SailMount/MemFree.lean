module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lift.MachineTable.Step

/-! Memory independence of register-only step regions. -/

set_option autoImplicit false

public section
namespace Aurora.Mounts.Rv64SailMount

open Aurora.Lift

/-- True iff a `StepRegion` contains zero `letLoad` nodes and zero `.commit` store operations. -/
@[expose] def isMemFreeRegion {Sig : MachineSig} {E : Type} : StepRegion Sig E → Bool
  | .letVal _ _ body       => isMemFreeRegion body
  | .letLoad _ _ _ _       => false
  | .specCapCheck _ body   => isMemFreeRegion body
  | .gammaMux _ a b        => isMemFreeRegion a && isMemFreeRegion b
  | .commit _ stores _ _   => stores.isEmpty

private theorem evalTerm_eq_of_pc_regs {Sig : MachineSig} (v₁ v₂ : Sig.Val)
    (hPc : v₁.pc = v₂.pc) (hRegs : v₁.regs = v₂.regs) (env : List Sig.Word) :
    (t : StepTerm Sig) → evalTerm v₁ env t = evalTerm v₂ env t
  | .reg _ => by simp [evalTerm, hRegs]
  | .pc => by simp [evalTerm, hPc]
  | .const _ => rfl
  | .bvar _ => rfl
  | .un op a => congrArg (Sig.evalOp1 op) (evalTerm_eq_of_pc_regs v₁ v₂ hPc hRegs env a)
  | .bin op a b => by
    simp only [evalTerm, evalTerm_eq_of_pc_regs v₁ v₂ hPc hRegs env a,
      evalTerm_eq_of_pc_regs v₁ v₂ hPc hRegs env b]
  | .select op c₁ c₂ t₁ t₂ => by
    simp only [evalTerm, evalTerm_eq_of_pc_regs v₁ v₂ hPc hRegs env c₁,
      evalTerm_eq_of_pc_regs v₁ v₂ hPc hRegs env c₂,
      evalTerm_eq_of_pc_regs v₁ v₂ hPc hRegs env t₁,
      evalTerm_eq_of_pc_regs v₁ v₂ hPc hRegs env t₂]

private theorem evalPred_eq_of_pc_regs {Sig : MachineSig} (v₁ v₂ : Sig.Val)
    (hPc : v₁.pc = v₂.pc) (hRegs : v₁.regs = v₂.regs) (env : List Sig.Word) :
    (p : StepPred Sig) → evalPred v₁ env p = evalPred v₂ env p
  | .litBool _ => rfl
  | .cmp op a b => by
    simp only [evalPred, evalTerm_eq_of_pc_regs v₁ v₂ hPc hRegs env a,
      evalTerm_eq_of_pc_regs v₁ v₂ hPc hRegs env b]
  | .pnot p => congrArg (!·) (evalPred_eq_of_pc_regs v₁ v₂ hPc hRegs env p)
  | .pand p q => by
    simp only [evalPred, evalPred_eq_of_pc_regs v₁ v₂ hPc hRegs env p,
      evalPred_eq_of_pc_regs v₁ v₂ hPc hRegs env q]
  | .por p q => by
    simp only [evalPred, evalPred_eq_of_pc_regs v₁ v₂ hPc hRegs env p,
      evalPred_eq_of_pc_regs v₁ v₂ hPc hRegs env q]

private theorem commitPtes_nil {Sig : MachineSig} (v : Sig.Val) (env : List Sig.Word) :
    commitPtes v env [] = [] := by
  unfold commitPtes
  cases Sig.storePtes <;> rfl

/-- A register-only region produces the same step and trace on any backing
memory and leaves that memory unchanged. -/
theorem evalStepRegionAux_memFree_agree {Sig : MachineSig} {E : Type}
    (v₁ v₂ : Sig.Val) (hPc : v₁.pc = v₂.pc) (hRegs : v₁.regs = v₂.regs) (hMet : v₁.meter = v₂.meter) :
    (reg : StepRegion Sig E) → isMemFreeRegion reg = true →
    (env : List Sig.Word) → (revSpans : List (Sig.Addr × Nat)) →
    (accCost accCommits : Nat) → (accDoit : Bool) →
    (v₁' : Sig.Val) → (obs : IsaStepObs Sig.Addr) →
    evalStepRegionAux v₁ env revSpans accCost accCommits accDoit reg = (.next v₁', obs) →
    evalStepRegionAux v₂ env revSpans accCost accCommits accDoit reg =
      (.next { v₁' with mem := v₂.mem }, obs) ∧ v₁'.mem = v₁.mem
  | .letVal pol rhs body, hFree, env, revSpans, accCost, accCommits, accDoit, v₁', obs, hStep => by
    unfold evalStepRegionAux at hStep ⊢
    rw [evalTerm_eq_of_pc_regs v₁ v₂ hPc hRegs env rhs] at hStep
    exact evalStepRegionAux_memFree_agree v₁ v₂ hPc hRegs hMet body hFree _ _ _ _ _ v₁' obs hStep
  | .letLoad _ _ _ _, hFree, _, _, _, _, _, _, _, _ => by cases hFree
  | .specCapCheck guard body, hFree, env, revSpans, accCost, accCommits, accDoit, v₁', obs, hStep => by
    unfold evalStepRegionAux at hStep ⊢
    rw [evalPred_eq_of_pc_regs v₁ v₂ hPc hRegs env guard] at hStep
    cases hG : evalPred v₂ env guard with
    | false => rw [hG] at hStep; simp only [Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
    | true =>
      rw [hG] at hStep
      simp only [↓reduceIte] at hStep ⊢
      exact evalStepRegionAux_memFree_agree v₁ v₂ hPc hRegs hMet body hFree _ _ _ _ _ v₁' obs hStep
  | .gammaMux guard a b, hFree, env, revSpans, accCost, accCommits, accDoit, v₁', obs, hStep => by
    simp only [isMemFreeRegion, Bool.and_eq_true] at hFree
    unfold evalStepRegionAux at hStep ⊢
    rw [evalPred_eq_of_pc_regs v₁ v₂ hPc hRegs env guard] at hStep
    cases hG : evalPred v₂ env guard with
    | true =>
      rw [hG] at hStep
      simp only [↓reduceIte] at hStep ⊢
      exact evalStepRegionAux_memFree_agree v₁ v₂ hPc hRegs hMet a hFree.1 _ _ _ _ _ v₁' obs hStep
    | false =>
      rw [hG] at hStep
      simp only [Bool.false_eq_true, ↓reduceIte] at hStep ⊢
      exact evalStepRegionAux_memFree_agree v₁ v₂ hPc hRegs hMet b hFree.2 _ _ _ _ _ v₁' obs hStep
  | .commit writes stores baseCost next, hFree, env, revSpans, accCost, accCommits, accDoit, v₁', obs, hStep => by
    cases stores with
    | cons _ _ => cases hFree
    | nil =>
      unfold evalStepRegionAux at hStep ⊢
      simp only [evalCommitStores, commitPtes_nil] at hStep ⊢
      have hMapEq : writes.map (fun p => (p.1, evalTerm v₁ env p.2)) =
          writes.map (fun p => (p.1, evalTerm v₂ env p.2)) := by
        apply List.map_congr_left
        intro p _
        exact congrArg (Prod.mk p.1) (evalTerm_eq_of_pc_regs v₁ v₂ hPc hRegs env p.2)
      rw [hMapEq, hRegs, hMet, hPc] at hStep
      cases hM : decide (accCost + baseCost + 0 ≤ v₂.meter) with
      | false => rw [hM] at hStep; simp only [Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
      | true =>
        rw [hM] at hStep
        simp only [↓reduceIte] at hStep ⊢
        cases next with
        | envCall _ _ | halt _ | haltWord _ _ | fault _ => cases hStep
        | jump target =>
          dsimp only at hStep ⊢
          rw [evalTerm_eq_of_pc_regs v₁ v₂ hPc hRegs env target] at hStep
          simp only [Prod.mk.injEq, IsaStepOutcome.next.injEq] at hStep
          rcases hStep with ⟨rfl, rfl⟩
          exact ⟨rfl, rfl⟩

end Aurora.Mounts.Rv64SailMount
end
