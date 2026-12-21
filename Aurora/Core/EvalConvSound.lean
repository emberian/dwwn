module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.JudgeSpec

/-! # Controlled evaluation refines declarative conversion

Fuel limits the search for a common reduct. Even a partially evaluated
term is convertible to its source. No closure, typing, consistency or
termination assumption about the environment is required.
-/

public section

namespace Aurora.Core.Judge

open Aurora.Core.ABT

private theorem literal_of_read {a : ABT} {w : UInt64} (h : asPrimLit64? a = some w) :
    a = mkPrimLit w := by
  cases a with
  | bvar => cases h
  | node op kids =>
    cases op with
    | Prim64 p =>
      cases p with
      | bin => cases h
      | lit v =>
        cases kids
        exact congrArg mkPrimLit (Option.some.inj (show some v = some w from h))
    | _ => cases h

private theorem prim_sound (E : GlobalEnv) (U : UnfoldSet) (op : BinPrim64)
    (ks : ScopedKids [0, 0]) :
    ConvRel E U (.node (.Prim64 (.bin op)) ks) (evalPrimBinNode op ks) := by
  match ks with
  | .cons _ a (.cons _ b .nil) =>
    simp only [evalPrimBinNode, unpackBinKids]
    cases ha : asPrimLit64? a with
    | none => exact .refl _
    | some x =>
      cases hb : asPrimLit64? b with
      | none => exact .refl _
      | some y =>
        rw [literal_of_read ha, literal_of_read hb]
        exact .prim64Bin op x y

private theorem lookupControlled_exact (E : GlobalEnv) (sym : SymRef) (body : ABT)
    (h : lookupControlled E sym = some body) : E sym.id = some (body, sym.isSealed) := by
  unfold lookupControlled at h
  cases he : E sym.id with
  | none => rw [he] at h; cases h
  | some entry =>
    rcases entry with ⟨t, bit⟩
    rw [he] at h
    dsimp only at h
    split at h
    · rename_i eq
      rw [eq, Option.some.inj h]
    · cases h

private theorem head_sound (E : GlobalEnv) (U : UnfoldSet) (f : ABT → ABT)
    (ih : ∀ t, ConvRel E U t (f t)) (op : KernelOp) (ks : ScopedKids op.valence) :
    ConvRel E U (.node op ks) (evalControlledHead E U f op ks) := by
  cases op with
  | Const sym =>
    cases ks
    simp only [evalControlledHead]
    cases allowed : (if sym.isSealed then U sym.id else true) with
    | false => exact .refl _
    | true =>
      cases he : lookupControlled E sym with
      | none => exact .refl _
      | some body =>
        exact .trans (.deltaUnfold sym body sym.isSealed
          (lookupControlled_exact E sym body he) allowed) (ih body)
  | Cut pol =>
    match ks with
    | .cons _ prod (.cons _ ty (.cons _ body .nil)) =>
      simp only [evalControlledHead, unpackCutKids, substAtFast_eq_substAt]
      split
      · rename_i ok
        exact .trans (.betaCut pol prod ty body ok) (ih _)
      · exact .refl _
  | Prim64 p =>
    cases p with
    | bin op => exact prim_sound E U op ks
    | lit => exact .refl _
  | _ => exact .refl _

private theorem kids_sound (E : GlobalEnv) (U : UnfoldSet) (op : KernelOp)
    (f : ABT → ABT) (ih : ∀ t, ConvRel E U t (f t)) :
    {ks : List Nat} → (i : Nat) → (kids : ScopedKids ks) →
      ConvRelKids E U kids (evalKids op f i kids)
  | _, _, .nil => .nil
  | _, i, .cons k t rest => by
    rw [evalKids]
    refine .cons k ?_ (kids_sound E U op f ih (i + 1) rest)
    split
    · exact ih t
    · exact .refl _

/-- Evaluation, including a fuel stop or a blocked cut, preserves conversion. -/
theorem evalControlled_sound_wrt_convRel (E : GlobalEnv) (U : UnfoldSet) :
    (fuel : Nat) → (t : ABT) → ConvRel E U t (evalControlled E U fuel t)
  | 0, _ => .refl _
  | _ + 1, .bvar _ => .refl _
  | fuel + 1, .node op kids => by
    have ih := evalControlled_sound_wrt_convRel E U fuel
    rw [evalControlled]
    exact .trans (.congNode op (kids_sound E U op _ ih 0 kids)) (head_sound E U _ ih op _)

/-- A successful Boolean conversion check gives a derivation in the same
relation as the certificate checker, including for open terms. -/
theorem convUnder_sound (E : GlobalEnv) (U : UnfoldSet) (fuel : Nat) (a b : ABT)
    (ok : convUnder E U fuel a b = true) : ConvRel E U a b := by
  have eq : evalControlled E U fuel a = evalControlled E U fuel b := eq_of_abtEq ok
  have left := evalControlled_sound_wrt_convRel E U fuel a
  rw [eq] at left
  exact .trans left (.symm (evalControlled_sound_wrt_convRel E U fuel b))

/-- Evaluation preserves the word denotation in every model of the
environment, and a successful Boolean conversion check never identifies two
terms that such a model separates. -/
theorem evalControlled_den_eq (M : WordModel) {E : GlobalEnv} {U : UnfoldSet}
    (sat : M.Satisfies E U) (fuel : Nat) (t : ABT) (ρ : Nat → UInt64) :
    M.den (evalControlled E U fuel t) ρ = M.den t ρ :=
  (ConvRelIn.den_eq M sat (evalControlled_sound_wrt_convRel E U fuel t) ρ).symm

theorem convUnder_den_eq (M : WordModel) {E : GlobalEnv} {U : UnfoldSet}
    (sat : M.Satisfies E U) (fuel : Nat) (a b : ABT)
    (ok : convUnder E U fuel a b = true) (ρ : Nat → UInt64) : M.den a ρ = M.den b ρ :=
  ConvRelIn.den_eq M sat (convUnder_sound E U fuel a b ok) ρ

/-- A stuck producer leaves the body and type untouched in both strict
disciplines. Neither lazy discipline evaluates a discarded producer. The
body contains an observable query, so the read log checks timing too. -/
theorem focused_cut_regression :
    let dead : ABT := .node (.Const ⟨1, false, .M0⟩) .nil
    let result : ABT := .node (.Const ⟨2, false, .M0⟩) .nil
    let E : GlobalEnv := fun i => if i = 2 then some (mkPrimLit 42, false) else none
    let U : UnfoldSet := fun _ => false
    let cut := fun p => ABT.node (.Cut p) (.cons 0 dead (.cons 0 result (.cons 1 result .nil)))
    evalControlled E U 3 (cut .pos) = cut .pos ∧
    evalControlled E U 3 (cut .need) = cut .need ∧
    evalControlled E U 3 (cut .neg) = mkPrimLit 42 ∧
    evalControlled E U 3 (cut .coneed) = mkPrimLit 42 ∧
    Aurora.Proof.PresSquares.recordedReads E U 3 (cut .need) = [1] ∧
    Aurora.Proof.PresSquares.recordedReads E U 3 (cut .neg) = [2] := by
  dsimp only
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem forged_unsealed_const_stays_neutral (id : Nat) (body : ABT) (U : UnfoldSet) (fuel : Nat) :
    let t : ABT := .node (.Const ⟨id, false, .M0⟩) .nil
    evalControlled (fun _ => some (body, true)) U fuel t = t := by
  cases fuel <;> rfl

end Aurora.Core.Judge
