module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ABTAndCAM.Substitution

public section
namespace Aurora.Core.DependentTyping
open Aurora.Core Aurora.Core.ABT

/-! ## 1. Canonical `ABT(KernelOp)` Smart Constructors & `Scope 1` Dependent Spines -/

@[expose] def gradeToCode : FIPGrade → Nat
  | .zero     => 0
  | .uniq     => 1
  | .lin      => 2
  | .linExact => 3
  | .omega    => 4
  | .bot      => 5

@[expose] def gradeOfCode? : Nat → Option FIPGrade
  | 0 => some .zero
  | 1 => some .uniq
  | 2 => some .lin
  | 3 => some .linExact
  | 4 => some .omega
  | 5 => some .bot
  | _ => none

theorem gradeOfCode_gradeToCode (q : FIPGrade) :
    gradeOfCode? (gradeToCode q) = some q := by
  cases q <;> rfl

theorem gradeToCode_inj {q₁ q₂ : FIPGrade} (h : gradeToCode q₁ = gradeToCode q₂) :
    q₁ = q₂ := by
  have h1 := congrArg gradeOfCode? h
  rw [gradeOfCode_gradeToCode, gradeOfCode_gradeToCode] at h1
  exact Option.some.inj h1

/-- Canonical 1-binder scope carrier inside `ABT(KernelOp)` (`.Cocase [1]`). -/
@[expose] def mkScope1 (body : ABT) : ABT :=
  .node (.Cocase [1]) (.cons 1 body .nil)

/-- Closed `Data` tag node used as grade discriminant inside `.Cocase [0, 0, 1]`. -/
@[expose] def mkGradeTagNode (base : Nat) (q : FIPGrade) : ABT :=
  .node (.Data (base + gradeToCode q) 0) .nil

@[expose] def mkUniv (lvl : Nat) (isGhost : Bool := false) : ABT :=
  .node (.Univ lvl isGhost) .nil

@[expose] def mkEq (A u v : ABT) : ABT :=
  .node .Hom (.cons 0 A (.cons 0 u (.cons 0 v .nil)))

@[expose] def mkRefl (A u : ABT) : ABT :=
  .node (.Coh 2) (.cons 0 A (.cons 0 u .nil))

@[expose] def mkCertRing64 (lhs rhs : ABT) : ABT :=
  .node (.CertCut 0) (.cons 0 lhs (.cons 0 rhs .nil))

@[expose] def mkEmptyTy  : ABT := .node (.Data 0 0) .nil
@[expose] def mkUnitTy   : ABT := .node (.Data 1 0) .nil
@[expose] def mkBoolTy   : ABT := .node (.Data 2 0) .nil
@[expose] def mkWord64Ty : ABT := .node (.Data 3 0) .nil
@[expose] def mkNatTy    : ABT := .node (.Data 4 0) .nil

@[expose] def mkSumTy (A B : ABT) : ABT :=
  .node (.Data 10 2) (.cons 0 A (.cons 0 B .nil))

@[expose] def mkSigma (q : FIPGrade) (A B : ABT) : ABT :=
  .node (.Data (100 + gradeToCode q) 2) (.cons 0 A (.cons 0 (mkScope1 B) .nil))

@[expose] def mkStar : ABT := .node (.Con 1 0) .nil
@[expose] def mkBool (b : Bool) : ABT := .node (.Con (if b then 3 else 2) 0) .nil
@[expose] def mkNatZero : ABT := .node (.Con 4 0) .nil
@[expose] def mkNatSucc (n : ABT) : ABT := .node (.Con 5 1) (.cons 0 n .nil)

@[expose] def mkInl (A B a : ABT) : ABT :=
  .node (.Con 10 3) (.cons 0 A (.cons 0 B (.cons 0 a .nil)))

@[expose] def mkInr (A B b : ABT) : ABT :=
  .node (.Con 11 3) (.cons 0 A (.cons 0 B (.cons 0 b .nil)))

@[expose] def mkPair (q : FIPGrade) (A B a b : ABT) : ABT :=
  .node (.Con (100 + gradeToCode q) 4)
    (.cons 0 A (.cons 0 (mkScope1 B) (.cons 0 a (.cons 0 b .nil))))

@[expose] def mkPi (q : FIPGrade) (A B : ABT) : ABT :=
  .node (.Codata (100 + gradeToCode q) 2) (.cons 0 A (.cons 0 (mkScope1 B) .nil))

@[expose] def mkCoPi (q : FIPGrade) (negA negB : ABT) : ABT :=
  .node (.Codata (200 + gradeToCode q) 2) (.cons 0 negA (.cons 0 (mkScope1 negB) .nil))

@[expose] def mkLam (q : FIPGrade) (A body : ABT) : ABT :=
  .node (.Cocase [0, 0, 1])
    (.cons 0 (mkGradeTagNode 100 q) (.cons 0 A (.cons 1 body .nil)))

@[expose] def mkCoLam (q : FIPGrade) (negA body : ABT) : ABT :=
  .node (.Cocase [0, 0, 1])
    (.cons 0 (mkGradeTagNode 200 q) (.cons 0 negA (.cons 1 body .nil)))

@[expose] def mkMu (A cmd : ABT) : ABT :=
  .node (.Cocase [0, 1]) (.cons 0 A (.cons 1 cmd .nil))

@[expose] def mkMuTilde (A cmd : ABT) : ABT :=
  .node (.Cocase [1, 0]) (.cons 1 cmd (.cons 0 A .nil))

@[expose] def mkApp (q : FIPGrade) (f a : ABT) : ABT :=
  .node (.Obs (100 + gradeToCode q) 1) (.cons 0 f (.cons 0 a .nil))

@[expose] def mkCoApp (q : FIPGrade) (coProc thunkArg : ABT) : ABT :=
  .node (.Obs (200 + gradeToCode q) 1) (.cons 0 coProc (.cons 0 thunkArg .nil))

@[expose] def mkIsect (A B : ABT) : ABT :=
  .node (.Isect .ty) (.cons 0 A (.cons 0 (mkScope1 B) .nil))

@[expose] def mkIPairInner (w p : ABT) : ABT :=
  .node (.Con 50 2) (.cons 0 w (.cons 0 p .nil))

@[expose] def mkIPair (A B w p : ABT) : ABT :=
  .node (.Isect .ipair) (.cons 0 (mkIsect A B) (.cons 0 (mkIPairInner w p) .nil))

@[expose] def mkIProjL (m : ABT) : ABT :=
  .node (.Isect .iprojL) (.cons 0 m .nil)

@[expose] def mkIProjR (m : ABT) : ABT :=
  .node (.Isect .iprojR) (.cons 0 m .nil)

@[expose] def mkAbsurd (scrut motive : ABT) : ABT :=
  .node (.ElimPos .pos []) (.cons 0 scrut (.cons 1 motive .nil))

@[expose] def mkUnitElim (scrut motive starBr : ABT) : ABT :=
  .node (.ElimPos .pos [0]) (.cons 0 scrut (.cons 1 motive (.cons 0 starBr .nil)))

@[expose] def mkEqElim (scrutP motive reflBr : ABT) : ABT :=
  .node (.ElimPos .neg [0]) (.cons 0 scrutP (.cons 1 motive (.cons 0 reflBr .nil)))

@[expose] def mkBoolElim (pol : SysDPolarity) (scrut motive tBr fBr : ABT) : ABT :=
  .node (.ElimPos pol [0, 0])
    (.cons 0 scrut (.cons 1 motive (.cons 0 tBr (.cons 0 fBr .nil))))

@[expose] def mkSumElim (pol : SysDPolarity) (scrut motive lBr rBr : ABT) : ABT :=
  .node (.ElimPos pol [1, 1])
    (.cons 0 scrut (.cons 1 motive (.cons 1 lBr (.cons 1 rBr .nil))))

@[expose] def mkLetPair (pol : SysDPolarity) (scrut motive body : ABT) : ABT :=
  .node (.ElimPos pol [2])
    (.cons 0 scrut (.cons 1 motive (.cons 2 body .nil)))

@[expose] def mkShift (adj : ShiftAdj) (t : ABT) : ABT :=
  .node (.Shift adj) (.cons 0 t .nil)

@[expose] def mkCut (pol : SysDPolarity) (prod ty consBody : ABT) : ABT :=
  .node (.Cut pol) (.cons 0 prod (.cons 0 ty (.cons 1 consBody .nil)))

@[expose] def polToCode : SysDPolarity → Nat
  | .pos => 0 | .neg => 1 | .need => 2 | .coneed => 3

@[expose] def mkKCmdCut (pol : SysDPolarity) (prod ty cons : ABT) : ABT :=
  .node (.Obs (300 + polToCode pol) 2) (.cons 0 prod (.cons 0 ty (.cons 0 cons .nil)))

@[expose] def mkRefined (A P : ABT) : ABT :=
  mkIsect A (mkSigma .zero P (rename (· + 2) A))

@[expose] def mkRefineIntro (A P w h : ABT) : ABT :=
  mkIPair A (mkSigma .zero P (rename (· + 2) A)) w
    (mkPair .zero (substAt 0 w P) (rename (· + 1) A) h w)

@[expose] def mkBoolNot (b : ABT) : ABT :=
  mkBoolElim .pos b mkBoolTy (mkBool false) (mkBool true)

end Aurora.Core.DependentTyping
end
