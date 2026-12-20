module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Meta.ContextualFold

/-! # Weakening for continuation migration

Insertion beneath a prefix keeps locally bound parameters in place. Both
migration legs use these laws to execute the original code under an extended
environment without changing its time budget.
-/

public section
namespace Aurora.OS

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Meta.ContextualDeLaM

/-- Shift the tail once, lifting the renaming under every entry of the prefix.
The contextual traversal handles all term constructors and their local binders. -/
@[expose] def insertPhiRen {Sig : AlgSig} {tail : List (Ty Sig × SecrecyLabel)} :
    (pre : List (Ty Sig × SecrecyLabel)) → (ins : Ty Sig × SecrecyLabel) →
    PhiRen (pre ++ tail) (pre ++ ins :: tail)
  | [], (_, _) => .wk
  | (_, _) :: pre, ins => (insertPhiRen pre ins).lift

/-- Insert an unused `Φ`-binding `ins` after prefix `pre` inside a `PhiVar`. -/
@[expose] def weakenPhiVarAt {Sig : AlgSig} :
    (pre : List (Ty Sig × SecrecyLabel)) → (ins : Ty Sig × SecrecyLabel) →
    {tail : List (Ty Sig × SecrecyLabel)} → {ty : Ty Sig} → {sec : SecrecyLabel} →
    PhiVar (pre ++ tail) ty sec → PhiVar (pre ++ ins :: tail) ty sec :=
  fun pre ins {_ _ _} v => (insertPhiRen pre ins).var v

/-- Insert an unused `Φ`-binding `ins` after prefix `pre` inside an `Expr`. -/
@[expose] def weakenPhiExprAt {Sig : AlgSig}
    (pre : List (Ty Sig × SecrecyLabel)) (ins : Ty Sig × SecrecyLabel)
    {tail : List (Ty Sig × SecrecyLabel)} {Δ : List (BindEntry Sig)}
    {ty : Ty Sig} {sec : SecrecyLabel} :
    Expr Sig (pre ++ tail) Δ ty sec → Expr Sig (pre ++ ins :: tail) Δ ty sec :=
  elimBoxExpr copy (insertPhiRen pre ins)

@[expose] def weakenPhiRegBatchAt {Sig : AlgSig}
    (pre : List (Ty Sig × SecrecyLabel)) (ins : Ty Sig × SecrecyLabel)
    {tail : List (Ty Sig × SecrecyLabel)} :
    {Δ : List (BindEntry Sig)} →
    RegWriteBatch Sig (pre ++ tail) Δ → RegWriteBatch Sig (pre ++ ins :: tail) Δ :=
  fun {_} rw => mapWrites copy (insertPhiRen pre ins) rw

/-- Insert an unused `Φ`-binding `ins` after prefix `pre` throughout an entire `Aurora.Core.Syntax.Term`. -/
@[expose] def weakenPhiTermAt {Sig : AlgSig}
    (pre : List (Ty Sig × SecrecyLabel)) (ins : Ty Sig × SecrecyLabel)
    {tail : List (Ty Sig × SecrecyLabel)} {Δ : List (BindEntry Sig)}
    {pIn pOut : Nat} {ty : Ty Sig} {sec : SecrecyLabel} :
    Term Sig (pre ++ tail) Δ pIn pOut ty sec → Term Sig (pre ++ ins :: tail) Δ pIn pOut ty sec :=
  walk copy (insertPhiRen pre ins)

/-- Insert a runtime value `vIns` into `PhiEnv (pre ++ tail)` right after `pre`. -/
@[expose] def insertPhiEnvAt {Sig : AlgSig} :
    (pre : List (Ty Sig × SecrecyLabel)) → {ins : Ty Sig × SecrecyLabel} →
    {tail : List (Ty Sig × SecrecyLabel)} →
    ins.1.denote → PhiEnv (pre ++ tail) → PhiEnv (pre ++ ins :: tail)
  | [], _, _, vIns, env => .cons vIns env
  | _ :: pre', _, _, vIns, .cons v rest => .cons v (insertPhiEnvAt pre' vIns rest)

private theorem pull_insertPhiEnvAt {Sig : AlgSig}
    {tail : List (Ty Sig × SecrecyLabel)} (pre : List (Ty Sig × SecrecyLabel))
    (ins : Ty Sig × SecrecyLabel) (v : ins.1.denote) (φ : PhiEnv (pre ++ tail)) :
    (insertPhiRen pre ins).pull (insertPhiEnvAt pre v φ) = φ := by
  induction pre with
  | nil => cases ins; rfl
  | cons hd pre ih =>
    cases hd
    cases φ with
    | cons x φ =>
      simp only [insertPhiEnvAt, insertPhiRen, PhiRen.pull_lift, ih]

theorem evalExpr_weakenPhiExprAt {Sig : AlgSig}
    (pre : List (Ty Sig × SecrecyLabel)) (ins : Ty Sig × SecrecyLabel)
    {tail : List (Ty Sig × SecrecyLabel)} {Δ : List (BindEntry Sig)}
    {ty : Ty Sig} {sec : SecrecyLabel}
    (vIns : ins.1.denote) (φ : PhiEnv (pre ++ tail)) (δ : DeltaEnv Δ)
    (e : Expr Sig (pre ++ tail) Δ ty sec) :
    evalExpr (insertPhiEnvAt pre vIns φ) δ (weakenPhiExprAt pre ins e) = evalExpr φ δ e := by
  rw [weakenPhiExprAt, elimBoxExpr_sound copy_sound, pull_insertPhiEnvAt]

theorem regWriteIds_weakenPhiRegBatchAt {Sig : AlgSig}
    (pre : List (Ty Sig × SecrecyLabel)) (ins : Ty Sig × SecrecyLabel)
    {tail : List (Ty Sig × SecrecyLabel)} :
    {Δ : List (BindEntry Sig)} → (rw : RegWriteBatch Sig (pre ++ tail) Δ) →
    regWriteIds (weakenPhiRegBatchAt pre ins rw) = regWriteIds rw :=
  fun {_} rw => mapWrites_ids copy (insertPhiRen pre ins) rw

theorem evalRegWriteBatch_weakenPhiRegBatchAt {Sig : AlgSig}
    (pre : List (Ty Sig × SecrecyLabel)) (ins : Ty Sig × SecrecyLabel)
    {tail : List (Ty Sig × SecrecyLabel)} (vIns : ins.1.denote) (φ : PhiEnv (pre ++ tail)) :
    {Δ : List (BindEntry Sig)} → (δ : DeltaEnv Δ) → (rw : RegWriteBatch Sig (pre ++ tail) Δ) →
    evalRegWriteBatch (insertPhiEnvAt pre vIns φ) δ (weakenPhiRegBatchAt pre ins rw) =
      evalRegWriteBatch φ δ rw := by
  intro Δ δ rw
  rw [weakenPhiRegBatchAt, mapWrites_sound copy_sound, pull_insertPhiEnvAt]

/-- Renaming affects neither the list of registers written nor any charged step. -/
theorem costDynamicWcet_rename {Sig : AlgSig} {Φ Ψ : List (Ty Sig × SecrecyLabel)}
    {Δ : List (BindEntry Sig)} {p q : Nat} {ty : Ty Sig} {sec : SecrecyLabel}
    (ρ : PhiRen Φ Ψ) (t : Term Sig Φ Δ p q ty sec) :
    costDynamicWcet (walk copy ρ t) = costDynamicWcet t := by
  induction t generalizing Ψ <;> simp only [walk, copy_term, costDynamicWcet, mapWrites_ids, *]

/-- Inserting a persistent parameter preserves the dynamic budget of every branch. -/
theorem costDynamicWcet_weakenPhiTermAt {Sig : AlgSig}
    (ins : Ty Sig × SecrecyLabel) {tail : List (Ty Sig × SecrecyLabel)} :
    (pre : List (Ty Sig × SecrecyLabel)) →
    {Δ : List (BindEntry Sig)} → {pIn pOut : Nat} → {ty : Ty Sig} → {sec : SecrecyLabel} →
    (t : Term Sig (pre ++ tail) Δ pIn pOut ty sec) →
    costDynamicWcet (weakenPhiTermAt pre ins t) = costDynamicWcet t :=
  fun pre {_ _ _ _ _} t => costDynamicWcet_rename (insertPhiRen pre ins) t

/-- A matching environment insertion preserves the result, machine state and observations. -/
theorem evalSem_weakenPhiTermAt {Sig : AlgSig}
    (ins : Ty Sig × SecrecyLabel) {tail : List (Ty Sig × SecrecyLabel)} :
    (pre : List (Ty Sig × SecrecyLabel)) →
    {Δ : List (BindEntry Sig)} → {pIn pOut : Nat} → {ty : Ty Sig} → {sec : SecrecyLabel} →
    (t : Term Sig (pre ++ tail) Δ pIn pOut ty sec) →
    (vIns : ins.1.denote) → (φ : PhiEnv (pre ++ tail)) → (δ : DeltaEnv Δ) → (st : MachineState) →
    evalSem (insertPhiEnvAt pre vIns φ) δ st (weakenPhiTermAt pre ins t) = evalSem φ δ st t := by
  intro pre Δ p q ty sec t v φ δ st
  rw [weakenPhiTermAt, walk_sound copy_sound, pull_insertPhiEnvAt]

end Aurora.OS
end
