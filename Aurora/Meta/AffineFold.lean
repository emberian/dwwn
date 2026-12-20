module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Meta.KripkeNbe

/-!
# Size of pure higher-order affine folds

No let insertion is needed when the fold only combines pure persistent
variables. The coefficient changes at compile time, while the residual
code contains a single reference to the input at all iteration counts.
-/

public section
namespace Aurora.Meta.HigherOrderNbe
open Aurora.Core Aurora.Core.Syntax Aurora.Meta.Stage Aurora.Meta.TowerCollapse

variable {Sig : AlgSig} {Φ : IntCtx Sig} {r : Sig.Regime} {s : SecrecyLabel}

@[expose] def affineDoubleHoM (v : PhiVar Φ (.alg r) s) (n : Nat) :
    HoMTerm Sig Φ [] (.polyGen r s (.alg r)) :=
  .foldNat n (.codePhiVar v) (.lam (.codeBin .add 0 0 (.var .here) (.var .here)))

private theorem double_one (v : PhiVar Φ (.alg r) s)
    (g : PolyGen Φ 0 r s (.alg r)) (c b : Sig.Carrier r)
    (h : g.view = some ⟨c, [(v,b)]⟩) :
    PolyGen.bin .add 0 0 g g =
      PolyGen.affine ⟨(Sig.ring r).add c c, [(v,(Sig.ring r).add b b)]⟩ := by
  unfold PolyGen.bin
  rw [h]
  simp only [TypedAffine.add, TypedAffine.merge, TypedAffine.insert, ↓reduceIte]

theorem affineDoubleHoM_residual (v : PhiVar Φ (.alg r) s) (n : Nat) :
    ∃ c b : Sig.Carrier r, evalHoM .nil (affineDoubleHoM v (n+1)) =
      PolyGen.affine (k := 0) ⟨c, [(v,b)]⟩ := by
  induction n with
  | zero =>
    exact ⟨_, _, double_one v (.input v) (Sig.ring r).zero (Sig.ring r).one rfl⟩
  | succ n ih =>
    obtain ⟨c,b,h⟩ := ih
    let g : PolyGen Φ 0 r s (.alg r) := evalHoM .nil (affineDoubleHoM v (n+1))
    exact ⟨_, _, double_one v g c b (by unfold g; rw [h]; rfl)⟩

private theorem affineDoubleHoM_denote (v : PhiVar Φ (.alg r) s) (n : Nat) (φ : PhiEnv Φ) :
    (denoteHoM φ .nil (affineDoubleHoM v n)).value =
      iterateN n (fun x => (Sig.ring r).add x x) (lookupPhi φ v) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun x => (Sig.ring r).add x x) ih

/-- The generated expression reads the given variable exactly once,
independently of the number of doublings. There are no effects. -/
theorem affine_folding_constant_size (v : PhiVar Φ (.alg r) s) (n p : Nat)
    (holder : CommitHolder) (φ : PhiEnv Φ) (st : MachineState) :
    let t := stageHoM p holder (affineDoubleHoM v n)
    t.committedScalarElems = 0 ∧ fullTermAstNodes t ≤ 8 + phiVarNodes v ∧
    evalSem φ .nil st t =
      (.ok (iterateN n (fun x => (Sig.ring r).add x x) (lookupPhi φ v)) st, StepObs.empty) := by
  have hs := (stageHoM_evalSem_sound p holder (affineDoubleHoM v n) φ st).1
  dsimp only
  have shape : ∃ e : Expr Sig Φ [] (.alg r) s,
      stageHoM p holder (affineDoubleHoM v n) = .ret (Nat.le_refl p) e ∧
      1 + fullExprAstNodes e ≤ 8 + phiVarNodes v := by
    cases n with
    | zero =>
      refine ⟨.phiVar v .nil, rfl, ?_⟩
      change 1 + (1 + phiVarNodes v + 1) ≤ _
      omega
    | succ n =>
      unfold stageHoM
      obtain ⟨c,b,h⟩ := affineDoubleHoM_residual v n
      rw [h]
      refine ⟨.algBin .add .nil (.algScale b (.phiVar v .nil)) (.litAlg r c .nil), rfl, ?_⟩
      change 1 + (1 + 1 + (1 + (1 + phiVarNodes v + 1)) + (1+1)) ≤ _
      omega
  obtain ⟨e,he,hd⟩ := shape
  rw [he] at hs ⊢
  change evalExpr φ .nil e = (denoteHoM φ .nil (affineDoubleHoM v n)).value at hs
  erw [← hs.trans (affineDoubleHoM_denote v n φ)]
  exact ⟨rfl, hd, rfl⟩

/-- A scalar coefficient on either side of a quadratic expression
preserves the virtual degree-two wire. No automatic spill is needed. -/
theorem constant_times_quadratic_no_commit (v : PhiVar Φ (.alg r) s) (c : Sig.Carrier r)
    (p : Nat) (holder : CommitHolder) (φ : PhiEnv Φ) (st : MachineState) :
    let x : HoMTerm Sig Φ [] (.polyGen r s (.alg r)) := .codePhiVar v
    let a : HoMTerm Sig Φ [] (.polyGen r s (.alg r)) := .codeConst (.litRing r c)
    let q := HoMTerm.codeBin .mul 1 2 x x
    let l := stageHoM p holder (.codeBin .mul 3 4 a q)
    let h := stageHoM p holder (.codeBin .mul 5 6 q a)
    let y := lookupPhi φ v
    l.committedScalarElems = 0 ∧ h = l ∧
    evalSem φ .nil st l = (.ok ((Sig.ring r).mul c ((Sig.ring r).mul y y)) st, StepObs.empty) :=
  ⟨rfl, rfl, rfl⟩

end Aurora.Meta.HigherOrderNbe
end
