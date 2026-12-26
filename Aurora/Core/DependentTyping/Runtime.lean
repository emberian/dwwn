module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.DependentTyping.SubstitutionLaws
import all Aurora.Core.ABTAndCAM.Kernel
import all Aurora.Core.ModesAndGrades

public section

namespace Aurora.Core.DependentTyping

open Aurora.Core
open Aurora.Core.ABT

/-! ## 2. Untyped Runtime Erasure (`RABT`, `eraseABT`) & Closed `D₃` Completeness Obstruction -/

inductive RABT : Type where
  | rVar     (idx : Nat)
  | rUnit
  | rTag (op : KernelOp)
  | rInvalid
  | rBool    (b : Bool)
  | rWord64  (w : UInt64)
  | rWordBin (op : BinPrim64) (a b : RABT)
  | rLam     (body : RABT)
  | rApp     (f a : RABT)
  | rPair    (a b : RABT)
  | rInl     (a : RABT)
  | rInr     (b : RABT)
  | rLet     (rhs body : RABT)
  | rLetPair (scrut body : RABT)
  | rIf      (cond tBr fBr : RABT)
  | rCaseSum (scrut lBr rBr : RABT)
  | rThunk   (body : RABT)
  | rForce   (th : RABT)
  deriving DecidableEq, Repr, Inhabited

@[expose] def rRename (ξ : Nat → Nat) : RABT → RABT
  | .rVar i          => .rVar (ξ i)
  | .rUnit           => .rUnit
  | .rTag op         => .rTag op
  | .rInvalid        => .rInvalid
  | .rBool b         => .rBool b
  | .rWord64 w       => .rWord64 w
  | .rWordBin o a b  => .rWordBin o (rRename ξ a) (rRename ξ b)
  | .rLam body       => .rLam (rRename (liftRen 1 ξ) body)
  | .rApp f a        => .rApp (rRename ξ f) (rRename ξ a)
  | .rPair a b       => .rPair (rRename ξ a) (rRename ξ b)
  | .rInl a          => .rInl (rRename ξ a)
  | .rInr b          => .rInr (rRename ξ b)
  | .rLet r b        => .rLet (rRename ξ r) (rRename (liftRen 1 ξ) b)
  | .rLetPair s b    => .rLetPair (rRename ξ s) (rRename (liftRen 2 ξ) b)
  | .rIf c t f       => .rIf (rRename ξ c) (rRename ξ t) (rRename ξ f)
  | .rCaseSum s l r  => .rCaseSum (rRename ξ s) (rRename (liftRen 1 ξ) l) (rRename (liftRen 1 ξ) r)
  | .rThunk b        => .rThunk (rRename ξ b)
  | .rForce t        => .rForce (rRename ξ t)

@[expose] def rLiftSubst (k : Nat) (σ : Nat → RABT) (i : Nat) : RABT :=
  if i < k then .rVar i else rRename (· + k) (σ (i - k))

@[expose] def rSubst (σ : Nat → RABT) : RABT → RABT
  | .rVar i          => σ i
  | .rUnit           => .rUnit
  | .rTag op         => .rTag op
  | .rInvalid        => .rInvalid
  | .rBool b         => .rBool b
  | .rWord64 w       => .rWord64 w
  | .rWordBin o a b  => .rWordBin o (rSubst σ a) (rSubst σ b)
  | .rLam body       => .rLam (rSubst (rLiftSubst 1 σ) body)
  | .rApp f a        => .rApp (rSubst σ f) (rSubst σ a)
  | .rPair a b       => .rPair (rSubst σ a) (rSubst σ b)
  | .rInl a          => .rInl (rSubst σ a)
  | .rInr b          => .rInr (rSubst σ b)
  | .rLet r b        => .rLet (rSubst σ r) (rSubst (rLiftSubst 1 σ) b)
  | .rLetPair s b    => .rLetPair (rSubst σ s) (rSubst (rLiftSubst 2 σ) b)
  | .rIf c t f       => .rIf (rSubst σ c) (rSubst σ t) (rSubst σ f)
  | .rCaseSum s l r  => .rCaseSum (rSubst σ s) (rSubst (rLiftSubst 1 σ) l) (rSubst (rLiftSubst 1 σ) r)
  | .rThunk b        => .rThunk (rSubst σ b)
  | .rForce t        => .rForce (rSubst σ t)

@[expose] def rSubst0 (arg body : RABT) : RABT :=
  rSubst (fun | 0 => arg | i + 1 => .rVar i) body

/-- The unary observations for application and coapplication encode
their binder grade relative to different bases. -/
@[expose] def erasedAppSelector (sel : Nat) : Bool :=
  sel == 100 + gradeToCode .zero || sel == 200 + gradeToCode .zero

/-- 1-level non-recursive erasure homomorphism from `(op, erasedKids)` to `RABT`:
for `.Con 50 2` (`mkIPairInner w p`), erases to `ew` (first child), and for `.Con 100 4`
(`mkPair .zero A B a b`), erases the `.zero`-graded first component `ea` and keeps `eb`, giving
`eraseABT (mkRefineIntro A P w h) = eraseABT w` by `rfl` while commuting unconditionally with
every `ABT.rename` and `ABT.subst`! -/
@[expose] def eraseHead (op : KernelOp) (es : List RABT) : RABT :=
  match op with
  | .Prim64 p =>
    match p, es with
    | .lit w, _ => .rWord64 w
    | .bin bop, [ea, eb] => .rWordBin bop ea eb
    | _, _ => .rInvalid
  | .Con tag ar =>
    match ar, es with
    | 0, _ =>
      if tag == 2 then .rBool false
      else if tag == 3 then .rBool true
      else if tag == 4 then .rInl .rUnit
      else if tag == 1 then .rUnit else .rInvalid
    | 1, [en] => if tag == 5 then .rInr en else .rInvalid
    | 2, [ew, _] => if tag == 50 then ew else .rInvalid
    | 3, [_, _, ec] =>
      if tag == 10 then .rInl ec
      else if tag == 11 then .rInr ec
      else .rInvalid
    | 4, [_, _, ea, eb] => if tag == 100 then eb
      else if 101 ≤ tag ∧ tag ≤ 105 then .rPair ea eb else .rInvalid
    | _, _ => .rInvalid
  | .Cocase arms =>
    if arms == [0, 0, 1] then
      match es with
      | [_, _, eBody] => .rLam eBody
      | _ => .rInvalid
    else if arms == [0, 1] then
      match es with
      | [_, cmd] => .rApp (.rTag op) (.rLam cmd)
      | _ => .rInvalid
    else if arms == [1, 0] then
      match es with
      | [cmd, _] => .rApp (.rTag op) (.rLam cmd)
      | _ => .rInvalid
    else .rInvalid
  | .Obs sel ar =>
    match ar, es with
    | 0, [prod] => .rApp (.rTag op) prod
    | 2, [prod, _, cons] => .rApp (.rApp (.rTag op) prod) cons
    | 1, [ef, ea] => .rApp ef (if erasedAppSelector sel then .rUnit else ea)
    | _, _ => .rInvalid
  | .Isect fm =>
    match fm, es with
    | .ty, _ => .rTag op
    | .ipair, [_, ec1] => ec1
    | .iprojL, [em] => em
    | .iprojR, [em] => em
    | _, _ => .rInvalid
  | .ElimPos pol brs =>
    if brs == [0] then
      match pol, es with
      | .neg, [_, _, eRefl] => eRefl
      | .pos, [es0, _, eStar] => .rLet es0 (rRename (· + 1) eStar)
      | _, _ => .rInvalid
    else if brs == [0, 0] then
      match es with
      | [es0, _, eT, eF] => .rIf es0 eT eF
      | _ => .rInvalid
    else if brs == [1, 1] then
      match es with
      | [es0, _, eL, eR] => .rCaseSum es0 eL eR
      | _ => .rInvalid
    else if brs == [2] then
      match es with
      | [es0, _, eBody] => .rLetPair es0 eBody
      | _ => .rInvalid
    else if brs == [] then
      match es with
      | [scrut, _] => .rApp (.rTag op) scrut
      | _ => .rInvalid
    else .rInvalid
  | .Shift adj =>
    match adj, es with
    | .upM0K, [et] => .rThunk et
    | .downM0K, [et] => .rForce et
    | .upGM0, _ => .rUnit
    | _, [et] => et
    | _, _ => .rInvalid
  | .Cut _ =>
    match es with
    | [eProd, _, eCons] => .rLet eProd eCons
    | _ => .rInvalid
  | .Const _ | .Univ _ _ | .Hom | .Data _ _ | .Codata _ _ => .rTag op
  | .Coh n => if n == 2 then .rUnit else .rInvalid
  | .CertCut j => if j == 0 then .rUnit else .rInvalid

mutual
  /-- Structural intermediate representation. Unsupported live heads emit
  `rInvalid`. Use `eraseChecked` for a validated result. -/
  @[expose] def eraseABT : ABT → RABT
    | .bvar i => .rVar i
    -- Avoid even translating an irrelevant argument in the strict evaluator.
    | .node (.Obs sel 1) (.cons 0 f (.cons 0 a .nil)) =>
      .rApp (eraseABT f) (if erasedAppSelector sel then .rUnit else eraseABT a)
    | .node op kids => eraseHead op (eraseKids kids)

  @[expose] def eraseKids : {ks : List Nat} → ScopedKids ks → List RABT
    | _, .nil => []
    | _, .cons _ body rest => eraseABT body :: eraseKids rest
end

/-- The short circuit agrees with the structural erasure used by the proofs. -/
theorem eraseABT_node (op : KernelOp) (ks : ScopedKids op.valence) :
    eraseABT (.node op ks) = eraseHead op (eraseKids ks) := by
  cases op with
  | Obs sel ar =>
    rcases ar with (_ | _ | _)
    · rfl
    · match ks with
      | .cons 0 _ (.cons 0 _ .nil) => rfl
    · rfl
  | _ => rfl

theorem eraseABT_zeroApp (f a : ABT) :
    eraseABT (mkApp .zero f a) = .rApp (eraseABT f) .rUnit ∧
    eraseABT (mkCoApp .zero f a) = .rApp (eraseABT f) .rUnit :=
  ⟨rfl, rfl⟩

private theorem rRename_rRename (ξ₁ ξ₂ : Nat → Nat) :
    (r : RABT) → rRename ξ₁ (rRename ξ₂ r) = rRename (fun i => ξ₁ (ξ₂ i)) r
  | .rVar _ => rfl
  | .rUnit => rfl
  | .rTag _ => rfl
  | .rInvalid => rfl
  | .rBool _ => rfl
  | .rWord64 _ => rfl
  | .rWordBin o a b => by simp [rRename, rRename_rRename ξ₁ ξ₂ a, rRename_rRename ξ₁ ξ₂ b]
  | .rLam bd => by
    have hL : (fun i => liftRen 1 ξ₁ (liftRen 1 ξ₂ i)) = liftRen 1 (fun i => ξ₁ (ξ₂ i)) := by
      funext i; cases i <;> rfl
    simp [rRename, rRename_rRename _ _ bd, hL]
  | .rApp f a => by simp [rRename, rRename_rRename ξ₁ ξ₂ f, rRename_rRename ξ₁ ξ₂ a]
  | .rPair a b => by simp [rRename, rRename_rRename ξ₁ ξ₂ a, rRename_rRename ξ₁ ξ₂ b]
  | .rInl a => by simp [rRename, rRename_rRename ξ₁ ξ₂ a]
  | .rInr b => by simp [rRename, rRename_rRename ξ₁ ξ₂ b]
  | .rLet a bd => by
    have hL : (fun i => liftRen 1 ξ₁ (liftRen 1 ξ₂ i)) = liftRen 1 (fun i => ξ₁ (ξ₂ i)) := by
      funext i; cases i <;> rfl
    simp [rRename, rRename_rRename ξ₁ ξ₂ a, rRename_rRename _ _ bd, hL]
  | .rLetPair s bd => by
    have hL : (fun i => liftRen 2 ξ₁ (liftRen 2 ξ₂ i)) = liftRen 2 (fun i => ξ₁ (ξ₂ i)) := by
      funext i; cases i with | zero => rfl | succ j => cases j <;> rfl
    simp [rRename, rRename_rRename ξ₁ ξ₂ s, rRename_rRename _ _ bd, hL]
  | .rIf c t f => by
    simp [rRename, rRename_rRename ξ₁ ξ₂ c, rRename_rRename ξ₁ ξ₂ t, rRename_rRename ξ₁ ξ₂ f]
  | .rCaseSum s l r => by
    have hL : (fun i => liftRen 1 ξ₁ (liftRen 1 ξ₂ i)) = liftRen 1 (fun i => ξ₁ (ξ₂ i)) := by
      funext i; cases i <;> rfl
    simp [rRename, rRename_rRename ξ₁ ξ₂ s, rRename_rRename _ _ l, rRename_rRename _ _ r, hL]
  | .rThunk b => by simp [rRename, rRename_rRename ξ₁ ξ₂ b]
  | .rForce t => by simp [rRename, rRename_rRename ξ₁ ξ₂ t]

private theorem rSubst_rRename (σ : Nat → RABT) (ξ : Nat → Nat) :
    (r : RABT) → rSubst σ (rRename ξ r) = rSubst (fun i => σ (ξ i)) r
  | .rVar _ => rfl
  | .rUnit => rfl
  | .rTag _ => rfl
  | .rInvalid => rfl
  | .rBool _ => rfl
  | .rWord64 _ => rfl
  | .rWordBin o a b => by simp [rRename, rSubst, rSubst_rRename σ ξ a, rSubst_rRename σ ξ b]
  | .rLam bd => by
    have hL : (fun i => rLiftSubst 1 σ (liftRen 1 ξ i)) = rLiftSubst 1 (fun i => σ (ξ i)) := by
      funext i; cases i <;> rfl
    simp [rRename, rSubst, rSubst_rRename _ _ bd, hL]
  | .rApp f a => by simp [rRename, rSubst, rSubst_rRename σ ξ f, rSubst_rRename σ ξ a]
  | .rPair a b => by simp [rRename, rSubst, rSubst_rRename σ ξ a, rSubst_rRename σ ξ b]
  | .rInl a => by simp [rRename, rSubst, rSubst_rRename σ ξ a]
  | .rInr b => by simp [rRename, rSubst, rSubst_rRename σ ξ b]
  | .rLet a bd => by
    have hL : (fun i => rLiftSubst 1 σ (liftRen 1 ξ i)) = rLiftSubst 1 (fun i => σ (ξ i)) := by
      funext i; cases i <;> rfl
    simp [rRename, rSubst, rSubst_rRename σ ξ a, rSubst_rRename _ _ bd, hL]
  | .rLetPair s bd => by
    have hL : (fun i => rLiftSubst 2 σ (liftRen 2 ξ i)) = rLiftSubst 2 (fun i => σ (ξ i)) := by
      funext i; cases i with | zero => rfl | succ j => cases j <;> rfl
    simp [rRename, rSubst, rSubst_rRename σ ξ s, rSubst_rRename _ _ bd, hL]
  | .rIf c t f => by
    simp [rRename, rSubst, rSubst_rRename σ ξ c, rSubst_rRename σ ξ t, rSubst_rRename σ ξ f]
  | .rCaseSum s l r => by
    have hL : (fun i => rLiftSubst 1 σ (liftRen 1 ξ i)) = rLiftSubst 1 (fun i => σ (ξ i)) := by
      funext i; cases i <;> rfl
    simp [rRename, rSubst, rSubst_rRename σ ξ s, rSubst_rRename _ _ l, rSubst_rRename _ _ r, hL]
  | .rThunk b => by simp [rRename, rSubst, rSubst_rRename σ ξ b]
  | .rForce t => by simp [rRename, rSubst, rSubst_rRename σ ξ t]

private theorem rRename_rSubst (ξ : Nat → Nat) (σ : Nat → RABT) :
    (r : RABT) → rRename ξ (rSubst σ r) = rSubst (fun i => rRename ξ (σ i)) r
  | .rVar _ => rfl
  | .rUnit => rfl
  | .rTag _ => rfl
  | .rInvalid => rfl
  | .rBool _ => rfl
  | .rWord64 _ => rfl
  | .rWordBin o a b => by simp [rRename, rSubst, rRename_rSubst ξ σ a, rRename_rSubst ξ σ b]
  | .rLam bd => by
    have hL : (fun i => rRename (liftRen 1 ξ) (rLiftSubst 1 σ i)) =
        rLiftSubst 1 (fun i => rRename ξ (σ i)) := by
      funext i; cases i with
      | zero => rfl
      | succ j =>
        dsimp only [rLiftSubst, liftRen]
        have hnl : ¬ (j + 1 < 1) := by omega
        simp only [hnl, ↓reduceIte, Nat.add_sub_cancel, rRename_rRename]
        rfl
    simp [rRename, rSubst, rRename_rSubst _ _ bd, hL]
  | .rApp f a => by simp [rRename, rSubst, rRename_rSubst ξ σ f, rRename_rSubst ξ σ a]
  | .rPair a b => by simp [rRename, rSubst, rRename_rSubst ξ σ a, rRename_rSubst ξ σ b]
  | .rInl a => by simp [rRename, rSubst, rRename_rSubst ξ σ a]
  | .rInr b => by simp [rRename, rSubst, rRename_rSubst ξ σ b]
  | .rLet a bd => by
    have hL : (fun i => rRename (liftRen 1 ξ) (rLiftSubst 1 σ i)) =
        rLiftSubst 1 (fun i => rRename ξ (σ i)) := by
      funext i; cases i with
      | zero => rfl
      | succ j =>
        dsimp only [rLiftSubst, liftRen]
        have hnl : ¬ (j + 1 < 1) := by omega
        simp only [hnl, ↓reduceIte, Nat.add_sub_cancel, rRename_rRename]
        rfl
    simp [rRename, rSubst, rRename_rSubst ξ σ a, rRename_rSubst _ _ bd, hL]
  | .rLetPair s bd => by
    have hL : (fun i => rRename (liftRen 2 ξ) (rLiftSubst 2 σ i)) =
        rLiftSubst 2 (fun i => rRename ξ (σ i)) := by
      funext i; cases i with
      | zero => rfl
      | succ j =>
        cases j with
        | zero => rfl
        | succ k =>
          dsimp only [rLiftSubst, liftRen]
          have hnl : ¬ (k + 2 < 2) := by omega
          have hsub : (k + 2) - 2 = k := rfl
          simp only [hnl, ↓reduceIte, hsub, rRename_rRename]
          have hFn : (fun x => liftRen 2 ξ (x + 2)) = (· + 2) ∘ ξ := by
            funext x; dsimp only [liftRen, Function.comp]
            have hx : ¬ (x + 2 < 2) := by omega
            simp [hx]
          rw [hFn]; rfl
    simp [rRename, rSubst, rRename_rSubst ξ σ s, rRename_rSubst _ _ bd, hL]
  | .rIf c t f => by
    simp [rRename, rSubst, rRename_rSubst ξ σ c, rRename_rSubst ξ σ t, rRename_rSubst ξ σ f]
  | .rCaseSum s l r => by
    have hL : (fun i => rRename (liftRen 1 ξ) (rLiftSubst 1 σ i)) =
        rLiftSubst 1 (fun i => rRename ξ (σ i)) := by
      funext i; cases i with
      | zero => rfl
      | succ j =>
        dsimp only [rLiftSubst, liftRen]
        have hnl : ¬ (j + 1 < 1) := by omega
        simp only [hnl, ↓reduceIte, Nat.add_sub_cancel, rRename_rRename]
        rfl
    simp [rRename, rSubst, rRename_rSubst ξ σ s, rRename_rSubst _ _ l, rRename_rSubst _ _ r, hL]
  | .rThunk b => by simp [rRename, rSubst, rRename_rSubst ξ σ b]
  | .rForce t => by simp [rRename, rSubst, rRename_rSubst ξ σ t]

/-- Under a fresh binder, substitution for that binder acts as
the identity on the weakening of any open runtime term. -/
theorem rSubst_shift (τ : Nat → RABT) (h : ∀ i, τ (i + 1) = .rVar i) (e : RABT) :
    rSubst τ (rRename (· + 1) e) = e := by
  rw [rSubst_rRename, show (fun i => τ (i + 1)) = RABT.rVar from funext h]
  have hl (k : Nat) : rLiftSubst k RABT.rVar = RABT.rVar := by
    funext i
    by_cases hi : i < k
    · simp only [rLiftSubst, hi, ↓reduceIte]
    · simp only [rLiftSubst, hi, ↓reduceIte, rRename, Nat.sub_add_cancel (Nat.le_of_not_lt hi)]
  induction e <;> simp only [rSubst, *]

private theorem eraseKids_length : {ks : List Nat} → (kids : ScopedKids ks) →
    (eraseKids kids).length = ks.length
  | _, .nil => rfl
  | _, .cons _ _ rest => congrArg Nat.succ (eraseKids_length rest)

private theorem rRename_lift1_shift1 (ξ : Nat → Nat) (e : RABT) :
    rRename (liftRen 1 ξ) (rRename (· + 1) e) = rRename (· + 1) (rRename ξ e) := by
  rw [rRename_rRename, rRename_rRename]
  rfl

private theorem rSubst_lift1_shift1 (τ : Nat → RABT) (e : RABT) :
    rSubst (rLiftSubst 1 τ) (rRename (· + 1) e) = rRename (· + 1) (rSubst τ e) := by
  rw [rSubst_rRename, rRename_rSubst]
  have hFn : (fun i => rLiftSubst 1 τ (i + 1)) = (fun i => rRename (· + 1) (τ i)) := by
    funext i
    dsimp only [rLiftSubst]
    have hnl : ¬ (i + 1 < 1) := by omega
    simp [hnl]
  rw [hFn]

private theorem list_len0 : {α : Type} → {xs : List α} → xs.length = 0 → xs = []
  | _, [], _ => rfl

private theorem list_len1 : {α : Type} → {xs : List α} → xs.length = 1 → ∃ a, xs = [a]
  | _, [a], _ => ⟨a, rfl⟩

private theorem list_len2 : {α : Type} → {xs : List α} → xs.length = 2 → ∃ a b, xs = [a, b]
  | _, [a, b], _ => ⟨a, b, rfl⟩

private theorem list_len3 : {α : Type} → {xs : List α} → xs.length = 3 → ∃ a b c, xs = [a, b, c]
  | _, [a, b, c], _ => ⟨a, b, c, rfl⟩

private theorem list_len4 : {α : Type} → {xs : List α} → xs.length = 4 → ∃ a b c d, xs = [a, b, c, d]
  | _, [a, b, c, d], _ => ⟨a, b, c, d, rfl⟩

private theorem eraseHead_rename (ξ : Nat → Nat) (op : KernelOp) (es : List RABT)
    (hLen : es.length = op.valence.length) :
    eraseHead op (List.zipWith (fun k r => rRename (liftRen k ξ) r) op.valence es) =
      rRename ξ (eraseHead op es) := by
  cases op with
  | Univ _ _ | Hom | Data _ _ | Codata _ _ | Const _ => rfl
  | Coh n => by_cases hn : n == 2 <;> simp [eraseHead, hn, rRename]
  | CertCut j => by_cases hj : j == 0 <;> simp [eraseHead, hj, rRename]
  | Prim64 p =>
    cases p with
    | lit _ => rfl
    | bin bop =>
      obtain ⟨ea, eb, rfl⟩ := list_len2 hLen
      rfl
  | Con tag ar =>
    rcases ar with (_ | _ | _ | _ | _ | ar5)
    · obtain rfl := list_len0 hLen
      by_cases h2 : tag == 2
      · simp [eraseHead, h2, rRename]
      · by_cases h3 : tag == 3
        · simp [eraseHead, h2, h3, rRename]
        · by_cases h4 : tag == 4 <;> by_cases h1 : tag == 1 <;>
            simp [eraseHead, h2, h3, h4, h1, rRename]
    · obtain ⟨ea, rfl⟩ := list_len1 hLen
      by_cases h5 : tag == 5 <;> simp [KernelOp.valence, eraseHead, h5, rRename]
    · obtain ⟨ea, eb, rfl⟩ := list_len2 hLen
      by_cases h50 : tag == 50 <;> simp [KernelOp.valence, eraseHead, h50, rRename]
    · obtain ⟨ea, eb, ec, rfl⟩ := list_len3 hLen
      by_cases h10 : tag == 10
      · simp [KernelOp.valence, eraseHead, h10, rRename]
      · by_cases h11 : tag == 11 <;> simp [KernelOp.valence, eraseHead, h10, h11, rRename]
    · obtain ⟨ea, eb, ec, ed, rfl⟩ := list_len4 hLen
      by_cases h100 : tag == 100 <;> by_cases hpair : 101 ≤ tag ∧ tag ≤ 105 <;>
        simp [KernelOp.valence, eraseHead, h100, hpair, rRename]
    · rfl
  | Cocase arms =>
    by_cases hArms : (arms == [0, 0, 1]) = true
    · have hEq : arms = [0, 0, 1] := eq_of_beq hArms; subst hEq
      obtain ⟨ea, eb, ec, rfl⟩ := list_len3 hLen
      rfl
    · by_cases hμ : (arms == [0, 1]) = true
      · have eq := eq_of_beq hμ; subst arms
        obtain ⟨ea, eb, rfl⟩ := list_len2 hLen
        simp [KernelOp.valence, eraseHead, rRename]
      · by_cases hμt : (arms == [1, 0]) = true
        · have eq := eq_of_beq hμt; subst arms
          obtain ⟨ea, eb, rfl⟩ := list_len2 hLen
          simp [KernelOp.valence, eraseHead, rRename]
        · simp [eraseHead, hArms, hμ, hμt, rRename]
  | Obs sel ar =>
    rcases ar with (_ | _ | _ | _)
    · obtain ⟨ep, rfl⟩ := list_len1 hLen
      simp [KernelOp.valence, eraseHead, rRename]
    · obtain ⟨ef, ea, rfl⟩ := list_len2 hLen
      by_cases h : erasedAppSelector sel <;>
        simp [KernelOp.valence, eraseHead, h, rRename]
    · obtain ⟨ep, eA, ec, rfl⟩ := list_len3 hLen
      simp [KernelOp.valence, eraseHead, rRename]
    · rfl
  | Isect fm =>
    cases fm with
    | ty => rfl
    | ipair => obtain ⟨ea, eb, rfl⟩ := list_len2 hLen; rfl
    | iprojL => obtain ⟨em, rfl⟩ := list_len1 hLen; rfl
    | iprojR => obtain ⟨em, rfl⟩ := list_len1 hLen; rfl
  | Shift adj =>
    obtain ⟨et, rfl⟩ := list_len1 hLen
    cases adj <;> rfl
  | Cut pol =>
    obtain ⟨ep, eA, ec, rfl⟩ := list_len3 hLen
    rfl
  | ElimPos pol brs =>
    by_cases h0 : (brs == [0]) = true
    · have hEq : brs = [0] := eq_of_beq h0; subst hEq
      obtain ⟨es0, eM, eBr, rfl⟩ := list_len3 hLen
      cases pol with
      | neg | need | coneed => rfl
      | pos =>
        change RABT.rLet (rRename ξ es0) (rRename (· + 1) (rRename ξ eBr)) =
          RABT.rLet (rRename ξ es0) (rRename (liftRen 1 ξ) (rRename (· + 1) eBr))
        rw [rRename_lift1_shift1]
    · by_cases h00 : (brs == [0, 0]) = true
      · have hEq : brs = [0, 0] := eq_of_beq h00; subst hEq
        obtain ⟨es0, eM, eT, eF, rfl⟩ := list_len4 hLen
        simp [KernelOp.valence, eraseHead, rRename]
      · by_cases h11 : (brs == [1, 1]) = true
        · have hEq : brs = [1, 1] := eq_of_beq h11; subst hEq
          obtain ⟨es0, eM, eL, eR, rfl⟩ := list_len4 hLen
          simp [KernelOp.valence, eraseHead, rRename]
        · by_cases h2 : (brs == [2]) = true
          · have hEq : brs = [2] := eq_of_beq h2; subst hEq
            obtain ⟨es0, eM, eBd, rfl⟩ := list_len3 hLen
            simp [KernelOp.valence, eraseHead, rRename]
          · by_cases hNil : (brs == []) = true
            · have eq := eq_of_beq hNil; subst brs
              obtain ⟨es0, eM, rfl⟩ := list_len2 hLen
              simp [KernelOp.valence, eraseHead, rRename]
            · simp [eraseHead, h0, h00, h11, h2, hNil, rRename]

mutual
  theorem eraseABT_rename (ξ : Nat → Nat) :
      (t : ABT) → eraseABT (ABT.rename ξ t) = rRename ξ (eraseABT t)
    | .bvar _ => rfl
    | .node op kids => by
      rw [ABT.rename, eraseABT_node, eraseABT_node, eraseKids_rename ξ kids]
      exact eraseHead_rename ξ op (eraseKids kids) (eraseKids_length kids)

  theorem eraseKids_rename (ξ : Nat → Nat) :
      {ks : List Nat} → (kids : ScopedKids ks) →
      eraseKids (renameKids ξ kids) =
        List.zipWith (fun k r => rRename (liftRen k ξ) r) ks (eraseKids kids)
    | _, .nil => rfl
    | _, .cons k body rest => by
      simp [renameKids, eraseKids, eraseABT_rename (liftRen k ξ) body, eraseKids_rename ξ rest]
end

private theorem rLiftSubst_erase (k : Nat) (σ : Nat → ABT) :
    (fun i => eraseABT (liftSubst k σ i)) = rLiftSubst k (fun i => eraseABT (σ i)) := by
  funext i
  unfold liftSubst rLiftSubst
  by_cases hik : i < k
  · simp only [hik, ↓reduceIte]; rfl
  · simp [hik, eraseABT_rename]

private theorem rRename_id (e : RABT) : rRename (fun i => i) e = e := by
  induction e <;> simp only [rRename, liftRen_id, *]

private theorem eraseHead_subst (τ : Nat → RABT) (op : KernelOp) (es : List RABT)
    (hLen : es.length = op.valence.length) :
    eraseHead op (List.zipWith (fun k r => rSubst (rLiftSubst k τ) r) op.valence es) =
      rSubst τ (eraseHead op es) := by
  have hr0 : rLiftSubst 0 τ = τ := by funext i; simp [rLiftSubst, rRename_id]
  cases op with
  | Univ _ _ | Hom | Data _ _ | Codata _ _ | Const _ => rfl
  | Coh n => by_cases hn : n == 2 <;> simp [eraseHead, hn, rSubst]
  | CertCut j => by_cases hj : j == 0 <;> simp [eraseHead, hj, rSubst]
  | Prim64 p =>
    cases p with
    | lit _ => rfl
    | bin bop =>
      obtain ⟨ea, eb, rfl⟩ := list_len2 hLen
      simp [KernelOp.valence, PrimOp64.arity, eraseHead, hr0, rSubst]
  | Con tag ar =>
    rcases ar with (_ | _ | _ | _ | _ | ar5)
    · obtain rfl := list_len0 hLen
      by_cases h2 : tag == 2
      · simp [eraseHead, h2, rSubst]
      · by_cases h3 : tag == 3
        · simp [eraseHead, h2, h3, rSubst]
        · by_cases h4 : tag == 4 <;> by_cases h1 : tag == 1 <;>
            simp [eraseHead, h2, h3, h4, h1, rSubst]
    · obtain ⟨ea, rfl⟩ := list_len1 hLen
      by_cases h5 : tag == 5 <;> simp [KernelOp.valence, eraseHead, h5, hr0, rSubst]
    · obtain ⟨ea, eb, rfl⟩ := list_len2 hLen
      by_cases h50 : tag == 50 <;> simp [KernelOp.valence, eraseHead, h50, hr0, rSubst]
    · obtain ⟨ea, eb, ec, rfl⟩ := list_len3 hLen
      by_cases h10 : tag == 10
      · simp [KernelOp.valence, eraseHead, h10, hr0, rSubst]
      · by_cases h11 : tag == 11 <;> simp [KernelOp.valence, eraseHead, h10, h11, hr0, rSubst]
    · obtain ⟨ea, eb, ec, ed, rfl⟩ := list_len4 hLen
      by_cases h100 : tag == 100 <;> by_cases hpair : 101 ≤ tag ∧ tag ≤ 105 <;>
        simp [KernelOp.valence, eraseHead, h100, hpair, hr0, rSubst]
    · rfl
  | Cocase arms =>
    by_cases hArms : (arms == [0, 0, 1]) = true
    · have hEq : arms = [0, 0, 1] := eq_of_beq hArms; subst hEq
      obtain ⟨ea, eb, ec, rfl⟩ := list_len3 hLen
      rfl
    · by_cases hμ : (arms == [0, 1]) = true
      · have eq := eq_of_beq hμ; subst arms
        obtain ⟨ea, eb, rfl⟩ := list_len2 hLen
        simp [KernelOp.valence, eraseHead, hr0, rSubst]
      · by_cases hμt : (arms == [1, 0]) = true
        · have eq := eq_of_beq hμt; subst arms
          obtain ⟨ea, eb, rfl⟩ := list_len2 hLen
          simp [KernelOp.valence, eraseHead, hr0, rSubst]
        · simp [eraseHead, hArms, hμ, hμt, rSubst]
  | Obs sel ar =>
    rcases ar with (_ | _ | _ | _)
    · obtain ⟨ep, rfl⟩ := list_len1 hLen
      simp [KernelOp.valence, eraseHead, hr0, rSubst]
    · obtain ⟨ef, ea, rfl⟩ := list_len2 hLen
      by_cases h : erasedAppSelector sel <;>
        simp [KernelOp.valence, eraseHead, hr0, h, rSubst]
    · obtain ⟨ep, eA, ec, rfl⟩ := list_len3 hLen
      simp [KernelOp.valence, eraseHead, hr0, rSubst]
    · rfl
  | Isect fm =>
    cases fm with
    | ty => rfl
    | ipair => obtain ⟨ea, eb, rfl⟩ := list_len2 hLen; simp [KernelOp.valence, eraseHead, hr0]
    | iprojL => obtain ⟨em, rfl⟩ := list_len1 hLen; simp [KernelOp.valence, eraseHead, hr0]
    | iprojR => obtain ⟨em, rfl⟩ := list_len1 hLen; simp [KernelOp.valence, eraseHead, hr0]
  | Shift adj =>
    obtain ⟨et, rfl⟩ := list_len1 hLen
    cases adj <;> simp [KernelOp.valence, eraseHead, hr0, rSubst]
  | Cut pol =>
    obtain ⟨ep, eA, ec, rfl⟩ := list_len3 hLen
    simp [KernelOp.valence, eraseHead, hr0, rSubst]
  | ElimPos pol brs =>
    by_cases h0 : (brs == [0]) = true
    · have hEq : brs = [0] := eq_of_beq h0; subst hEq
      obtain ⟨es0, eM, eBr, rfl⟩ := list_len3 hLen
      cases pol with
      | need | coneed => rfl
      | neg => simp [KernelOp.valence, eraseHead, hr0]
      | pos =>
        simp [KernelOp.valence, hr0, eraseHead, rSubst, rSubst_lift1_shift1]
    · by_cases h00 : (brs == [0, 0]) = true
      · have hEq : brs = [0, 0] := eq_of_beq h00; subst hEq
        obtain ⟨es0, eM, eT, eF, rfl⟩ := list_len4 hLen
        simp [KernelOp.valence, eraseHead, hr0, rSubst]
      · by_cases h11 : (brs == [1, 1]) = true
        · have hEq : brs = [1, 1] := eq_of_beq h11; subst hEq
          obtain ⟨es0, eM, eL, eR, rfl⟩ := list_len4 hLen
          simp [KernelOp.valence, eraseHead, hr0, rSubst]
        · by_cases h2 : (brs == [2]) = true
          · have hEq : brs = [2] := eq_of_beq h2; subst hEq
            obtain ⟨es0, eM, eBd, rfl⟩ := list_len3 hLen
            simp [KernelOp.valence, eraseHead, hr0, rSubst]
          · by_cases hNil : (brs == []) = true
            · have eq := eq_of_beq hNil; subst brs
              obtain ⟨es0, eM, rfl⟩ := list_len2 hLen
              simp [KernelOp.valence, eraseHead, hr0, rSubst]
            · simp [eraseHead, h0, h00, h11, h2, hNil, rSubst]

mutual
  theorem eraseABT_subst (σ : Nat → ABT) :
      (t : ABT) → eraseABT (ABT.subst σ t) = rSubst (fun i => eraseABT (σ i)) (eraseABT t)
    | .bvar _ => rfl
    | .node op kids => by
      rw [ABT.subst, eraseABT_node, eraseABT_node, eraseKids_subst σ kids]
      exact eraseHead_subst (fun i => eraseABT (σ i)) op (eraseKids kids) (eraseKids_length kids)

  theorem eraseKids_subst (σ : Nat → ABT) :
      {ks : List Nat} → (kids : ScopedKids ks) →
      eraseKids (substKids σ kids) =
        List.zipWith (fun k r => rSubst (rLiftSubst k (fun i => eraseABT (σ i))) r) ks (eraseKids kids)
    | _, .nil => rfl
    | _, .cons k body rest => by
      simp [substKids, eraseKids, eraseABT_subst (liftSubst k σ) body,
            rLiftSubst_erase, eraseKids_subst σ rest]
end

/-- **Zero-Cost Kopylov Refinement Erasure (`eraseABT_refineIntro_eq`):**
`mkRefineIntro A P w h` erases definitionally (`rfl`) to `eraseABT w`, and its two `mkIPair`
halves (`w` and `mkPair .zero ... h w`) satisfy `eraseABT w = eraseABT p` **by `rfl`**. -/
theorem eraseABT_refineIntro_eq (A P w h : ABT) :
    eraseABT (mkRefineIntro A P w h) = eraseABT w ∧
    eraseABT (mkPair .zero (substAt 0 w P) (rename (· + 1) A) h w) = eraseABT w ∧
    eraseABT (mkIProjL (mkRefineIntro A P w h)) = eraseABT w :=
  ⟨rfl, rfl, rfl⟩

/-- The existing runtime tree is the carrier of checked erasure. -/
abbrev RawErased := RABT

/-- Only live fields matter here. In particular, an unused certificate in a
grade-zero pair need never be translated. -/
@[expose] def RABT.valid : RABT → Bool
  | .rInvalid => false
  | .rVar _ | .rUnit | .rTag _ | .rBool _ | .rWord64 _ => true
  | .rInl t | .rInr t | .rLam t | .rThunk t | .rForce t => t.valid
  | .rWordBin _ a b | .rPair a b | .rApp a b | .rLet a b | .rLetPair a b =>
    a.valid && b.valid
  | .rIf a b c | .rCaseSum a b c => a.valid && b.valid && c.valid

@[expose] def Erasable (t : ABT) : Prop := (eraseABT t).valid = true

@[expose] def eraseChecked (t : ABT) : Option RawErased :=
  let e := eraseABT t
  if e.valid then some e else none

theorem eraseChecked_eq {t : ABT} {e : RawErased} (h : eraseChecked t = some e) :
    eraseABT t = e := by
  simp only [eraseChecked] at h
  split at h
  · exact Option.some.inj h
  · contradiction

theorem Erasable.checked {t : ABT} (h : Erasable t) :
    eraseChecked t = some (eraseABT t) := by
  simp [eraseChecked, show (eraseABT t).valid = true from h]

theorem eraseChecked_const_injective {s t : SymRef}
    (h : eraseChecked (.node (.Const s) .nil) = eraseChecked (.node (.Const t) .nil)) :
    s = t := by
  change some (RABT.rTag (.Const s)) = some (RABT.rTag (.Const t)) at h
  exact KernelOp.Const.inj (RABT.rTag.inj (Option.some.inj h))

theorem eraseChecked_unsupported : eraseChecked (.node (.Con 999 0) .nil) = none := rfl

theorem eraseChecked_unsupported_four (x y z w : ABT) :
    eraseChecked (.node (.Con 999 4) (.cons 0 x (.cons 0 y (.cons 0 z (.cons 0 w .nil))))) =
      none := rfl

/-! ### Mechanized Closed `D₃ = (λ x. x x x)(λ x. x x x)` Completeness Obstruction on `RABT` -/

@[expose] def rCompleteDev : RABT → RABT
  | .rApp (.rLam body) a => rSubst0 (rCompleteDev a) (rCompleteDev body)
  | .rApp f a            => .rApp (rCompleteDev f) (rCompleteDev a)
  | .rLam body           => .rLam (rCompleteDev body)
  | t                    => t

@[expose] def rCdIter : Nat → RABT → RABT
  | 0, t     => t
  | k + 1, t => rCdIter k (rCompleteDev t)

@[expose] def rL : RABT := .rLam (.rApp (.rApp (.rVar 0) (.rVar 0)) (.rVar 0))
@[expose] def rD3 : RABT := .rApp rL rL

@[expose] def rAppDepth : RABT → Nat
  | .rApp f a => rAppDepth f + rAppDepth a + 1
  | _         => 0

private theorem rCdIter_succ_outer : (k : Nat) → (t : RABT) →
    rCdIter (k + 1) t = rCompleteDev (rCdIter k t)
  | 0, _     => rfl
  | k + 1, t => rCdIter_succ_outer k (rCompleteDev t)

private theorem rCdIter_rD3_shape : (n : Nat) →
    rCdIter (n + 1) rD3 = .rApp (rCdIter n rD3) rL ∧
    ∃ f a, rCdIter n rD3 = .rApp f a
  | 0 => ⟨rfl, rL, rL, rfl⟩
  | n + 1 => by
    obtain ⟨ihEq, f, a, hShape⟩ := rCdIter_rD3_shape n
    refine ⟨?_, rCdIter n rD3, rL, ihEq⟩
    calc rCdIter (n + 2) rD3
        = rCompleteDev (rCdIter (n + 1) rD3) := rCdIter_succ_outer (n + 1) rD3
      _ = rCompleteDev (.rApp (rCdIter n rD3) rL) := by rw [ihEq]
      _ = .rApp (rCompleteDev (rCdIter n rD3)) rL := by rw [hShape]; rfl
      _ = .rApp (rCdIter (n + 1) rD3) rL := by rw [← rCdIter_succ_outer n rD3]

/-- **Closed `D₃` Erased-Conversion Obstruction (`rD3_cdIter_never_converges`):**
`rCompleteDev rD3 = .rApp rD3 rL`, yet `rCdIter fuel` separates `rD3` and `.rApp rD3 rL` at
**every** finite fuel `fuel : Nat`. -/
theorem rD3_cdIter_never_converges (fuel : Nat) :
    rCompleteDev rD3 = .rApp rD3 rL ∧
    rCdIter fuel rD3 ≠ rCdIter fuel (.rApp rD3 rL) := by
  refine ⟨rfl, ?_⟩
  have hStep : rCdIter fuel (.rApp rD3 rL) = rCdIter (fuel + 1) rD3 := rfl
  rw [hStep, (rCdIter_rD3_shape fuel).1]
  intro hEq
  have hSz := congrArg rAppDepth hEq
  change rAppDepth (rCdIter fuel rD3) = rAppDepth (rCdIter fuel rD3) + 0 + 1 at hSz
  omega

end Aurora.Core.DependentTyping

end
