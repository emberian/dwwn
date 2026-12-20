module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Core.Syntax

/-!
# Size of the residual syntax, including proof-relevant context witnesses

Count constructor occurrences in the tree, with no discount for pointer sharing.
In particular a variable at index n takes n+1 constructors, and a linear lookup
also stores the unused suffix of its context. A batch contains its own splits.
Both mux arms count, and loop code is counted once. Literal payloads, implicit
indices and proofs in Prop are not syntax nodes. Separately measure the maximum
combined context width at a term, including the contexts under binders.
-/

public section
namespace Aurora.Meta.TowerCollapse

open Aurora.Core Aurora.Core.Syntax

set_option autoImplicit false
set_option backward.match.sparseCases false

variable {Sig : AlgSig}

@[expose] def unusedCtxNodes {Δ : List (BindEntry Sig)} : UnusedCtx Δ → Nat
  | .nil => 1
  | .cons _ u => 1 + unusedCtxNodes u

@[expose] def splitCtxNodes {Δ₁ Δ₂ Δ : List (BindEntry Sig)} : SplitCtx Δ₁ Δ₂ Δ → Nat
  | .nil => 1
  | .cons _ _ s => 1 + splitCtxNodes s

@[expose] def phiVarNodes {Φ : List (Ty Sig × SecrecyLabel)} {a : Ty Sig} {s : SecrecyLabel} :
    PhiVar Φ a s → Nat
  | .here _ => 1
  | .there x => 1 + phiVarNodes x

@[expose] def deltaVarNodes {Δ : List (BindEntry Sig)} {a : Ty Sig} {s : SecrecyLabel} :
    DeltaVar Δ a s → Nat
  | .here _ _ u => 1 + unusedCtxNodes u
  | .there _ x => 1 + deltaVarNodes x

variable {Φ : List (Ty Sig × SecrecyLabel)} {Δ₁ Δ₂ Δ : List (BindEntry Sig)}
  {a : Ty Sig} {s : SecrecyLabel} {p q : Nat}

theorem unusedCtxNodes_eq (u : UnusedCtx Δ) : unusedCtxNodes u = Δ.length + 1 := by
  induction u with
  | nil => rfl
  | cons _ _ ih => rw [unusedCtxNodes, ih, List.length_cons, Nat.add_comm 1]

theorem splitCtxNodes_eq (sp : SplitCtx Δ₁ Δ₂ Δ) : splitCtxNodes sp = Δ.length + 1 := by
  induction sp with
  | nil => rfl
  | cons _ _ _ ih => rw [splitCtxNodes, ih, List.length_cons, Nat.add_comm 1]

theorem phiVarNodes_le (x : PhiVar Φ a s) : phiVarNodes x ≤ Φ.length := by
  induction x with
  | here => exact Nat.succ_le_succ (Nat.zero_le _)
  | there _ ih =>
    rw [phiVarNodes, List.length_cons, Nat.add_comm 1]
    exact Nat.succ_le_succ ih

theorem deltaVarNodes_eq (x : DeltaVar Δ a s) : deltaVarNodes x = Δ.length + 1 := by
  induction x with
  | here => rw [deltaVarNodes, unusedCtxNodes_eq, List.length_cons, Nat.add_comm 1]
  | there _ _ ih => rw [deltaVarNodes, ih, List.length_cons, Nat.add_comm 1]

@[expose] def fullExprAstNodes {Φ Δ a s} : Expr Sig Φ Δ a s → Nat
  | .litUnit u | .litBool _ u | .litWord _ u | .litAddr _ u | .litCap _ u
  | .litAlg _ _ u => 1 + unusedCtxNodes u
  | .phiVar x u => 1 + phiVarNodes x + unusedCtxNodes u
  | .deltaVar x => 1 + deltaVarNodes x
  | .weakenSec _ x | .wordToAddr x | .addrOffset _ x | .algNeg x
  | .algScale _ x | .inl x | .inr x | .readCommitted x | .virtLift _ x
  | .virtPullbackLin _ x | .forceVirt x => 1 + fullExprAstNodes x
  | .bvBin _ sp x y | .bvUlt sp x y | .algBin _ sp x y | .pair sp x y
  | .virtAdd sp x y | .virtMul sp x y =>
    1 + splitCtxNodes sp + fullExprAstNodes x + fullExprAstNodes y

@[expose] def fullBatchAstNodes {Φ Δ} : RegWriteBatch Sig Φ Δ → Nat
  | .nil u => 1 + unusedCtxNodes u
  | .cons _ sp x xs => 1 + splitCtxNodes sp + fullExprAstNodes x + fullBatchAstNodes xs

@[expose] def fullPcAstNodes : (pc : Option (Expr Sig Φ Δ .addr .pub)) →
    (pc.isNone = true → UnusedCtx Δ) → Nat
  | none, u => 1 + unusedCtxNodes (u rfl)
  | some x, _ => 1 + fullExprAstNodes x

@[expose] def fullTermAstNodes {Φ Δ p q a s} : Term Sig Φ Δ p q a s → Nat
  | .ret _ x | .parkCut _ _ _ _ _ _ _ x => 1 + fullExprAstNodes x
  | .letNeed _ _ sp x k | .letPair _ _ _ _ sp x k | .shiftCommit _ _ _ _ sp x k
  | .memLoad _ _ _ _ sp x k | .specCapCheck _ _ sp x k | .bridgeCut _ _ _ _ _ _ sp x k =>
    1 + splitCtxNodes sp + fullExprAstNodes x + fullTermAstNodes k
  | .letPhi sp x k => 1 + splitCtxNodes sp + fullTermAstNodes x + fullTermAstNodes k
  | .squeezeChallenge _ _ _ k | .readReg _ _ _ k | .readPc _ _ k =>
    1 + fullTermAstNodes k
  | .memStore _ _ sp tq x y k | .fillCut _ _ _ _ sp tq x y k =>
    1 + splitCtxNodes sp + splitCtxNodes tq + fullExprAstNodes x + fullExprAstNodes y +
      fullTermAstNodes k
  | .parCommit sp tq w pc u k =>
    1 + splitCtxNodes sp + splitCtxNodes tq + fullBatchAstNodes w + fullPcAstNodes pc u +
      fullTermAstNodes k
  | .gammaMux sp x t e | .caseSum _ _ _ _ sp x t e | .thetaLoop _ sp x t e =>
    1 + splitCtxNodes sp + fullExprAstNodes x + fullTermAstNodes t + fullTermAstNodes e

/-- Splitting a linear context preserves its length. Expressions and register
batches have no binders, so the maximum is attained at a term. -/
@[expose] def termContextWidth {Φ Δ p q a s} (t : Term Sig Φ Δ p q a s) : Nat :=
  max (Φ.length + Δ.length) (match t with
    | .ret .. | .parkCut .. => 0
    | .letNeed _ _ _ _ k | .letPair _ _ _ _ _ _ k | .shiftCommit _ _ _ _ _ _ k
    | .squeezeChallenge _ _ _ k | .readReg _ _ _ k | .readPc _ _ k
    | .memLoad _ _ _ _ _ _ k | .memStore _ _ _ _ _ _ k | .specCapCheck _ _ _ _ k
    | .parCommit _ _ _ _ _ k | .bridgeCut _ _ _ _ _ _ _ _ k | .fillCut _ _ _ _ _ _ _ _ k =>
      termContextWidth k
    | .letPhi _ t k | .gammaMux _ _ t k | .caseSum _ _ _ _ _ _ t k | .thetaLoop _ _ _ t k =>
      max (termContextWidth t) (termContextWidth k))

end Aurora.Meta.TowerCollapse
