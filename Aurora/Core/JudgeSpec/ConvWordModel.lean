module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.JudgeSpec.ConvDag

/-!
# A word model of `ConvRel`

Every `ABT` denotes a 64-bit word under an environment of words. Variables read
the environment, `Prim64` nodes compute, a `Cut` binds the denotation of its
producer in its consumer body, and every other operator denotes zero. The model
is total and compositional, so it validates congruence under all operators, the
cut rule for every producer (no value restriction is needed here), and the
ring laws of `ℤ/2⁶⁴`.

Consequences: conversion in an environment without definitions preserves the
word a term computes, and distinct literals are never convertible.
-/

public section

namespace Aurora.Core.Judge

open Aurora.Core
open Aurora.Core.ABT

/-- Bind one more word at de Bruijn index zero. -/
@[expose] def wordEnvCons (v : UInt64) (ρ : Nat → UInt64) : Nat → UInt64
  | 0 => v
  | i + 1 => ρ i

/-- Word denotation of a kernel tree. -/
@[expose] def wordDen : ABT → (Nat → UInt64) → UInt64
  | .bvar i => fun ρ => ρ i
  | .node op kids => fun ρ =>
    match op with
    | .Prim64 p =>
      match p, kids with
      | .lit v, .nil => v
      | .bin b, .cons _ a (.cons _ c .nil) => b.eval (wordDen a ρ) (wordDen c ρ)
    | .Cut _ =>
      match kids with
      | .cons _ prod (.cons _ _ (.cons _ body .nil)) =>
        wordDen body (wordEnvCons (wordDen prod ρ) ρ)
    | _ => 0

@[simp] theorem wordDen_bvar (i : Nat) (ρ : Nat → UInt64) : wordDen (.bvar i) ρ = ρ i := rfl

@[simp] theorem wordDen_lit (v : UInt64) (ρ : Nat → UInt64) :
    wordDen (.node (.Prim64 (.lit v)) .nil) ρ = v := rfl

@[simp] theorem wordDen_bin (b : BinPrim64) (l r : ABT) (ρ : Nat → UInt64) :
    wordDen (.node (.Prim64 (.bin b)) (.cons 0 l (.cons 0 r .nil))) ρ =
      b.eval (wordDen l ρ) (wordDen r ρ) := rfl

@[simp] theorem wordDen_cut (pol : SysDPolarity) (prod ty body : ABT) (ρ : Nat → UInt64) :
    wordDen (.node (.Cut pol) (.cons 0 prod (.cons 0 ty (.cons 1 body .nil)))) ρ =
      wordDen body (wordEnvCons (wordDen prod ρ) ρ) := rfl

private theorem liftRen_zero' (ξ : Nat → Nat) : liftRen 0 ξ = ξ := by
  funext i; simp [liftRen]

private theorem liftSubst_zero' (σ : Nat → ABT) : liftSubst 0 σ = σ := by
  funext i
  simp only [liftSubst, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
  exact rename_id (σ i)

private theorem wordEnvCons_liftRen (v : UInt64) (ρ : Nat → UInt64) (ξ : Nat → Nat) :
    (fun i => wordEnvCons v ρ (liftRen 1 ξ i)) = wordEnvCons v (fun i => ρ (ξ i)) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    have h : liftRen 1 ξ (i + 1) = ξ i + 1 := by
      simp [liftRen]
    rw [h]
    rfl

/-- Renaming a tree is the same as reindexing its environment. -/
theorem wordDen_rename : (t : ABT) → (ξ : Nat → Nat) → (ρ : Nat → UInt64) →
    wordDen (ABT.rename ξ t) ρ = wordDen t (fun i => ρ (ξ i))
  | .bvar _, _, _ => rfl
  | .node (.Prim64 (.lit _)) .nil, _, _ => rfl
  | .node (.Prim64 (.bin b)) (.cons _ a (.cons _ c .nil)), ξ, ρ => by
    show b.eval (wordDen (ABT.rename (liftRen 0 ξ) a) ρ) (wordDen (ABT.rename (liftRen 0 ξ) c) ρ) =
      b.eval (wordDen a fun i => ρ (ξ i)) (wordDen c fun i => ρ (ξ i))
    rw [liftRen_zero', wordDen_rename a ξ ρ, wordDen_rename c ξ ρ]
  | .node (.Cut _) (.cons _ prod (.cons _ _ (.cons _ body .nil))), ξ, ρ => by
    show wordDen (ABT.rename (liftRen 1 ξ) body)
        (wordEnvCons (wordDen (ABT.rename (liftRen 0 ξ) prod) ρ) ρ) =
      wordDen body (wordEnvCons (wordDen prod fun i => ρ (ξ i)) fun i => ρ (ξ i))
    rw [liftRen_zero', wordDen_rename prod ξ ρ, wordDen_rename body (liftRen 1 ξ) _,
      wordEnvCons_liftRen]
  | .node (.Univ ..) _, _, _ | .node .Hom _, _, _ | .node (.Coh _) _, _, _
  | .node (.Data ..) _, _, _ | .node (.Con ..) _, _, _ | .node (.ElimPos ..) _, _, _
  | .node (.Codata ..) _, _, _ | .node (.Cocase _) _, _, _ | .node (.Obs ..) _, _, _
  | .node (.Isect _) _, _, _ | .node (.Shift _) _, _, _ | .node (.Const _) _, _, _
  | .node (.CertCut _) _, _, _ => rfl

private theorem wordEnvCons_liftSubst (v : UInt64) (ρ : Nat → UInt64) (σ : Nat → ABT) :
    (fun i => wordDen (liftSubst 1 σ i) (wordEnvCons v ρ)) =
      wordEnvCons v (fun i => wordDen (σ i) ρ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    have h : liftSubst 1 σ (i + 1) = ABT.rename (· + 1) (σ i) := by
      simp [liftSubst]
    rw [h, wordDen_rename]
    rfl

/-- Substituting trees is the same as evaluating them into the environment. -/
theorem wordDen_subst : (t : ABT) → (σ : Nat → ABT) → (ρ : Nat → UInt64) →
    wordDen (ABT.subst σ t) ρ = wordDen t (fun i => wordDen (σ i) ρ)
  | .bvar _, _, _ => rfl
  | .node (.Prim64 (.lit _)) .nil, _, _ => rfl
  | .node (.Prim64 (.bin b)) (.cons _ a (.cons _ c .nil)), σ, ρ => by
    show b.eval (wordDen (ABT.subst (liftSubst 0 σ) a) ρ)
        (wordDen (ABT.subst (liftSubst 0 σ) c) ρ) =
      b.eval (wordDen a fun i => wordDen (σ i) ρ) (wordDen c fun i => wordDen (σ i) ρ)
    rw [liftSubst_zero', wordDen_subst a σ ρ, wordDen_subst c σ ρ]
  | .node (.Cut _) (.cons _ prod (.cons _ _ (.cons _ body .nil))), σ, ρ => by
    show wordDen (ABT.subst (liftSubst 1 σ) body)
        (wordEnvCons (wordDen (ABT.subst (liftSubst 0 σ) prod) ρ) ρ) =
      wordDen body (wordEnvCons (wordDen prod fun i => wordDen (σ i) ρ)
        fun i => wordDen (σ i) ρ)
    rw [liftSubst_zero', wordDen_subst prod σ ρ, wordDen_subst body (liftSubst 1 σ) _,
      wordEnvCons_liftSubst]
  | .node (.Univ ..) _, _, _ | .node .Hom _, _, _ | .node (.Coh _) _, _, _
  | .node (.Data ..) _, _, _ | .node (.Con ..) _, _, _ | .node (.ElimPos ..) _, _, _
  | .node (.Codata ..) _, _, _ | .node (.Cocase _) _, _, _ | .node (.Obs ..) _, _, _
  | .node (.Isect _) _, _, _ | .node (.Shift _) _, _, _ | .node (.Const _) _, _, _
  | .node (.CertCut _) _, _, _ => rfl

/-- The contractum of a cut denotes the body under the producer's word. -/
theorem wordDen_substAt_zero (prod body : ABT) (ρ : Nat → UInt64) :
    wordDen (substAt 0 prod body) ρ = wordDen body (wordEnvCons (wordDen prod ρ) ρ) := by
  unfold substAt
  rw [wordDen_subst]
  congr 1
  funext i
  cases i with
  | zero =>
    have h : substAtEnv 0 prod 0 = ABT.rename (· + 0) prod := by
      simp [substAtEnv]
    rw [h, wordDen_rename]
    rfl
  | succ i =>
    have h : substAtEnv 0 prod (i + 1) = .bvar i := by
      simp [substAtEnv]
    rw [h]
    rfl

/-- Pointwise equality of denotations along a child spine. -/
@[expose] def KidsWordEq : {ks : List Nat} → ScopedKids ks → ScopedKids ks → Prop
  | _, .nil, .nil => True
  | _, .cons _ a r₁, .cons _ b r₂ =>
    (∀ ρ, wordDen a ρ = wordDen b ρ) ∧ KidsWordEq r₁ r₂

/-- The denotation of a node depends only on the denotations of its children. -/
theorem wordDen_congNode : (op : KernelOp) → (k₁ k₂ : ScopedKids op.valence) →
    KidsWordEq k₁ k₂ → ∀ ρ, wordDen (.node op k₁) ρ = wordDen (.node op k₂) ρ
  | .Prim64 (.lit _), .nil, .nil, _, _ => rfl
  | .Prim64 (.bin b), .cons _ a (.cons _ c .nil), .cons _ a' (.cons _ c' .nil), h, ρ => by
    show b.eval (wordDen a ρ) (wordDen c ρ) = b.eval (wordDen a' ρ) (wordDen c' ρ)
    rw [h.1 ρ, h.2.1 ρ]
  | .Cut _, .cons _ p (.cons _ _ (.cons _ b .nil)), .cons _ p' (.cons _ _ (.cons _ b' .nil)),
      h, ρ => by
    show wordDen b (wordEnvCons (wordDen p ρ) ρ) = wordDen b' (wordEnvCons (wordDen p' ρ) ρ)
    rw [h.1 ρ, h.2.2.1 _]
  | .Univ .., _, _, _, _ | .Hom, _, _, _, _ | .Coh _, _, _, _, _
  | .Data .., _, _, _, _ | .Con .., _, _, _, _ | .ElimPos .., _, _, _, _
  | .Codata .., _, _, _, _ | .Cocase _, _, _, _, _ | .Obs .., _, _, _, _
  | .Isect _, _, _, _, _ | .Shift _, _, _, _, _ | .Const _, _, _, _, _
  | .CertCut _, _, _, _, _ => rfl

private theorem u64_sub_as_add_neg (a b : UInt64) : a - b = a + (0 - 1) * b := by
  have e : ((0 - 1 : UInt64) + 1) = 0 := by decide
  have h : (0 - 1 : UInt64) * b + b = 0 := by
    calc (0 - 1 : UInt64) * b + b = b * (0 - 1) + b * 1 := by
          rw [UInt64.mul_comm, UInt64.mul_one]
      _ = b * ((0 - 1) + 1) := by rw [UInt64.mul_add]
      _ = 0 := by rw [e, UInt64.mul_zero]
  rw [UInt64.sub_eq_iff_eq_add, UInt64.add_assoc, h, UInt64.add_zero]

mutual
  /-- Conversion without definitions preserves the word a tree computes, in
  every environment, for every guard profile. The unfolding policy is
  irrelevant: there is nothing to unfold. -/
  theorem convRelIn_wordDen {G : ConvGuard} {E : GlobalEnv} {U : UnfoldSet}
      (hE : ∀ i, E i = none) {a b : ABT} :
      ConvRelIn G E U a b → ∀ ρ, wordDen a ρ = wordDen b ρ
    | .refl _ => fun _ => rfl
    | .symm h => fun ρ => (convRelIn_wordDen hE h ρ).symm
    | .trans h₁ h₂ => fun ρ => (convRelIn_wordDen hE h₁ ρ).trans (convRelIn_wordDen hE h₂ ρ)
    | .congNode op hk => wordDen_congNode op _ _ (convRelKidsIn_wordDen hE hk)
    | .betaCut _ prod _ consBody _ _ => fun ρ => (wordDen_substAt_zero prod consBody ρ).symm
    | .deltaUnfold sym _ _ hDef _ _ => by rw [hE sym.id] at hDef; cases hDef
    | .prim64Bin _ _ _ => fun _ => rfl
    | .prim64AddComm x y _ _ _ => fun ρ => UInt64.add_comm (wordDen x ρ) (wordDen y ρ)
    | .prim64AddAssoc x y z _ _ _ _ => fun ρ =>
      UInt64.add_assoc (wordDen x ρ) (wordDen y ρ) (wordDen z ρ)
    | .prim64AddZero x _ _ => fun ρ => UInt64.add_zero (wordDen x ρ)
    | .prim64MulComm x y _ _ _ => fun ρ => UInt64.mul_comm (wordDen x ρ) (wordDen y ρ)
    | .prim64MulAssoc x y z _ _ _ _ => fun ρ =>
      UInt64.mul_assoc (wordDen x ρ) (wordDen y ρ) (wordDen z ρ)
    | .prim64MulOne x _ _ => fun ρ => UInt64.mul_one (wordDen x ρ)
    | .prim64MulZero x _ _ => fun ρ => by
      show wordDen x ρ * 0 = 0
      exact UInt64.mul_zero
    | .prim64LeftDistrib x y z _ _ _ _ => fun ρ => by
      show wordDen x ρ * (wordDen y ρ + wordDen z ρ) =
        wordDen x ρ * wordDen y ρ + wordDen x ρ * wordDen z ρ
      exact UInt64.mul_add
    | .prim64SubAsAddNeg x y _ _ _ => fun ρ => u64_sub_as_add_neg (wordDen x ρ) (wordDen y ρ)

  theorem convRelKidsIn_wordDen {G : ConvGuard} {E : GlobalEnv} {U : UnfoldSet}
      (hE : ∀ i, E i = none) {ks : List Nat} {k₁ k₂ : ScopedKids ks} :
      ConvRelKidsIn G E U k₁ k₂ → KidsWordEq k₁ k₂
    | .nil => trivial
    | .cons _ hb hr => ⟨convRelIn_wordDen hE hb, convRelKidsIn_wordDen hE hr⟩
end

/-- The kernel relation replayed by conversion tapes preserves words. -/
theorem convRel_wordDen {E : GlobalEnv} {U : UnfoldSet} (hE : ∀ i, E i = none) {a b : ABT}
    (h : ConvRel E U a b) (ρ : Nat → UInt64) : wordDen a ρ = wordDen b ρ :=
  convRelIn_wordDen hE h ρ

/-- Two literals are convertible only when they are the same word. In
particular the conversion relation of the empty environment is not degenerate. -/
theorem convRel_lit_injective {E : GlobalEnv} {U : UnfoldSet} (hE : ∀ i, E i = none)
    {v w : UInt64} (h : ConvRel E U (mkPrimLit v) (mkPrimLit w)) : v = w :=
  convRel_wordDen hE h (fun _ => 0)

theorem convRel_zero_ne_one {E : GlobalEnv} {U : UnfoldSet} (hE : ∀ i, E i = none) :
    ¬ ConvRel E U (mkPrimLit 0) (mkPrimLit 1) :=
  fun h => absurd (convRel_lit_injective hE h) (by decide)

end Aurora.Core.Judge
end
