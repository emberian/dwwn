module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.DependentTyping.Demotion
import all Aurora.Core.ABTAndCAM.Kernel
import all Aurora.Core.ModesAndGrades

public section

namespace Aurora.Core.DependentTyping

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Judge

/-! ### Context & Vector Weakening (`weakenCtxPrefix`, `insertZeroAt`, `weakenAt_hasType`) -/

@[expose] def renameSlot (ξ : Nat → Nat) : BinderSlot → BinderSlot
  | .valVar ty m q => .valVar (ABT.rename ξ ty) m q
  | .coVar ty      => .coVar (ABT.rename ξ ty)

@[expose] def weakenCtxPrefix : DepCtx → DepCtx
  | [] => []
  | s :: rest => renameSlot (liftRen rest.length (· + 1)) s :: weakenCtxPrefix rest

@[simp] theorem weakenCtxPrefix_length (Ξ : DepCtx) :
    (weakenCtxPrefix Ξ).length = Ξ.length := by
  induction Ξ with
  | nil => rfl
  | cons _ rest ih => exact congrArg Nat.succ ih

theorem noCoVars_append {Ξ₁ Ξ₂ : DepCtx} :
    NoCoVars (Ξ₁ ++ Ξ₂) ↔ NoCoVars Ξ₁ ∧ NoCoVars Ξ₂ := by
  induction Ξ₁ with
  | nil => simp [NoCoVars]
  | cons s rest ih =>
    cases s with
    | valVar _ _ _ => exact ih
    | coVar _ => simp [NoCoVars]

theorem eraseCoVars_append (Ξ₁ Ξ₂ : DepCtx) :
    eraseCoVarsToZero (Ξ₁ ++ Ξ₂) = eraseCoVarsToZero Ξ₁ ++ eraseCoVarsToZero Ξ₂ := by
  induction Ξ₁ with
  | nil => rfl
  | cons s rest ih => cases s <;> exact congrArg (_ :: ·) ih

@[expose] def insertZeroAt : Nat → FIPVec → FIPVec
  | 0, γ => .zero :: γ
  | _ + 1, [] => [.zero]
  | c + 1, d :: rest => d :: insertZeroAt c rest

/-- The same insertion acts on both the left and right telescopes.
Crossing a binder shifts its stored type at the previous depth. -/
private inductive Insertion : DepCtx → Nat → DepCtx → Prop where
  | here {Γ : DepCtx} {A : ABT} {m : AuroraMode} {q : FIPGrade} :
      Insertion Γ 0 (.valVar A m q :: Γ)
  | under {Γ Δ : DepCtx} {c : Nat} (h : Insertion Γ c Δ) (s : BinderSlot) :
      Insertion (s :: Γ) (c+1) (renameSlot (liftRen c (· + 1)) s :: Δ)

namespace Insertion
variable {Γ Δ : DepCtx} {c : Nat} {σ : Stratum}

private theorem atPrefix (P S : DepCtx) (A : ABT) (m : AuroraMode) (q : FIPGrade) :
    Insertion (P ++ S) P.length (weakenCtxPrefix P ++ [.valVar A m q] ++ S) := by
  induction P with
  | nil => exact .here
  | cons s _ ih => exact ih.under s

/-- Inserting below a consumer shifts the consumer's stored variable. -/
private theorem underCoVar :
    Insertion [.coVar (.bvar 0), .valVar mkWord64Ty .M0 .lin] 1
      [.coVar (.bvar 1), .valVar mkUnitTy .M0 .zero, .valVar mkWord64Ty .M0 .lin] :=
  atPrefix [.coVar (.bvar 0)] [.valVar mkWord64Ty .M0 .lin] mkUnitTy .M0 .zero

private theorem noCo (w : Insertion Γ c Δ) (h : NoCoVars Γ) : NoCoVars Δ := by
  induction w with
  | here => exact h
  | under _ s ih => cases s with
    | valVar => exact ih h
    | coVar => cases h

private theorem erase (w : Insertion Γ c Δ) :
    Insertion (eraseCoVarsToZero Γ) c (eraseCoVarsToZero Δ) := by
  induction w with
  | here => exact .here
  | under _ s ih =>
    cases s with
    | valVar A m q => exact ih.under (.valVar A m q)
    | coVar => exact ih.under (.valVar mkUnitTy .M0 .zero)

private theorem succ (c i : Nat) :
    liftRen (c+1) (· + 1) (i+1) = liftRen c (· + 1) i + 1 := by
  rw [← liftRen_liftRen_shift1 1 c]
  simp [liftRen]

private theorem underShift (c : Nat) (t : ABT) :
    rename (liftRen (c+1) (· + 1)) (rename (· + 1) t) =
      rename (· + 1) (rename (liftRen c (· + 1)) t) := by
  rw [← liftRen_liftRen_shift1 1 c, rename_liftRen1_shift1]

private theorem shiftSucc (i : Nat) (t : ABT) :
    rename (· + (i+1)) t = rename (· + 1) (rename (· + i) t) := by
  rw [rename_rename]; rfl

/-- A type is stored relative to its tail. Moving its slot and then
lifting the stored type agrees with lifting before inserting. -/
private theorem lookup (w : Insertion Γ c Δ) (slot : ABT → BinderSlot)
    (hs : ∀ ξ A, renameSlot ξ (slot A) = slot (rename ξ A))
    {i : Nat} {A : ABT} (h : Γ[i]? = some (slot A)) :
    ∃ B, Δ[liftRen c (· + 1) i]? = some (slot B) ∧
      rename (· + (liftRen c (· + 1) i + 1)) B =
        rename (liftRen c (· + 1)) (rename (· + (i + 1)) A) := by
  induction w generalizing i with
  | here =>
    rw [liftRen_zero]
    exact ⟨A, h, shiftSucc (i+1) A⟩
  | @under Γ Δ c _ s ih =>
    cases i with
    | zero =>
      have eq : s = slot A := Option.some.inj h
      subst s
      refine ⟨rename (liftRen c (· + 1)) A, ?_, ?_⟩
      · change some (renameSlot _ (slot A)) = _
        rw [hs]
      · exact (underShift c A).symm
    | succ j =>
      obtain ⟨B, hb, he⟩ := ih (i := j) h
      rw [succ]
      refine ⟨B, hb, ?_⟩
      rw [shiftSucc (liftRen c (· + 1) j + 1), he, shiftSucc (j+1), underShift]

private theorem zeros (w : Insertion Γ c Δ) :
    insertZeroAt c (zeroFVec Γ.length) = zeroFVec Δ.length := by
  induction w with
  | here => rfl
  | under _ _ ih => exact congrArg (FIPGrade.zero :: ·) ih

private theorem unit (w : Insertion Γ c Δ) (i : Nat) (g : FIPGrade) :
    insertZeroAt c (unitFVec Γ.length i g) = unitFVec Δ.length (liftRen c (· + 1) i) g := by
  induction w generalizing i with
  | here => rw [liftRen_zero]; rfl
  | @under Γ Δ c w _ ih =>
    cases i with
    | zero => exact congrArg (g :: ·) w.zeros
    | succ j => rw [succ]; exact congrArg (FIPGrade.zero :: ·) (ih j)

private theorem sub (w : Insertion Γ c Δ) {a b : FIPVec} (h : SubFVec σ Γ.length a b) :
    SubFVec σ Δ.length (insertZeroAt c a) (insertZeroAt c b) := by
  induction w generalizing a b with
  | here => exact .cons (by cases σ <;> rfl) h
  | under _ _ ih =>
    cases h with
    | cons hd ht => exact .cons hd (ih ht)

private theorem add (w : Insertion Γ c Δ) {a b : FIPVec}
    (h : ValidFVec σ Γ.length (addFVec a b)) :
    insertZeroAt c (addFVec a b) = addFVec (insertZeroAt c a) (insertZeroAt c b) := by
  induction w generalizing a b with
  | here => rfl
  | under _ _ ih =>
    cases a with
    | nil => cases h
    | cons x a =>
      cases b with
      | nil => cases h
      | cons y b =>
        cases h with
        | cons _ ht => exact congrArg (x.add y :: ·) (ih ht)

private theorem scale (c : Nat) (u : UsageGrade) (a : FIPVec) :
    insertZeroAt c (scaleFVec u a) = scaleFVec u (insertZeroAt c a) := by
  have hz : u.act .zero = .zero := by cases u <;> rfl
  induction c generalizing a with
  | zero => simp [insertZeroAt, scaleFVec, hz]
  | succ c ih =>
    cases a with
    | nil => simp [insertZeroAt, scaleFVec, hz]
    | cons x a => exact congrArg (u.act x :: ·) (ih a)

end Insertion

/- Recurse on the original derivation. Keeping the insertion evidence
separate avoids casting recursive premises along context equations. -/
mutual
  private theorem wkTy {E : GlobalEnv} {U : UnfoldSet} {Γ : DepCtx} {σ : Stratum}
      {m : AuroraMode} {γ : FIPVec} {t A : ABT} :
      HasType E U Γ σ m γ t A → ∀ {c : Nat} {Δ : DepCtx}, Insertion Γ c Δ →
      HasType E U Δ σ m (insertZeroAt c γ)
        (rename (liftRen c (· + 1)) t) (rename (liftRen c (· + 1)) A)
    | .var (σ := σ) (g := g) hn hm hl hs hf hq hg hw, _, _, w => by
      obtain ⟨B, hb, he⟩ := w.lookup (fun A => .valVar A _ _) (fun _ _ => rfl) hl
      have ih := wkTy hw w
      rw [w.zeros, ← he] at ih
      rw [← he]
      cases σ with
      | zero =>
        rw [w.zeros]
        exact .var (g := g) (w.noCo hn) hm hb hs hf hq hg ih
      | one =>
        rw [w.unit]
        exact .var (g := g) (w.noCo hn) hm hb hs hf hq hg ih
    | .univ l g hn hm hg, _, _, w => by rw [w.zeros]; exact .univ l g (w.noCo hn) hm hg
    | .emptyTy hn hm, _, _, w => by rw [w.zeros]; exact .emptyTy (w.noCo hn) hm
    | .unitTy hn hm, _, _, w => by rw [w.zeros]; exact .unitTy (w.noCo hn) hm
    | .boolTy hn hm, _, _, w => by rw [w.zeros]; exact .boolTy (w.noCo hn) hm
    | .word64Ty hn hm, _, _, w => by rw [w.zeros]; exact .word64Ty (w.noCo hn) hm
    | .natTy hn hm, _, _, w => by rw [w.zeros]; exact .natTy (w.noCo hn) hm
    | .star hn hm, _, _, w => by rw [w.zeros]; exact .star (w.noCo hn) hm
    | .boolVal hn hm b, _, _, w => by rw [w.zeros]; exact .boolVal (w.noCo hn) hm b
    | .primLit hn hm x, _, _, w => by rw [w.zeros]; exact .primLit (w.noCo hn) hm x
    | .primBin op ha hb hv, _, _, w => by
      have v := w.sub hv
      rw [w.add hv] at v ⊢
      exact .primBin op (wkTy ha w) (wkTy hb w) v
    | .natZero hn hm, _, _, w => by rw [w.zeros]; exact .natZero (w.noCo hn) hm
    | .natSucc h, _, _, w => .natSucc (wkTy h w)
    | .sumTy hA hB, _, _, w => by
      have a := wkTy hA w
      have b := wkTy hB w
      rw [w.zeros] at a b ⊢
      exact .sumTy a b
    | .inl hA hB ha, _, _, w => by
      have a := wkTy hA w
      have b := wkTy hB w
      rw [w.zeros] at a b
      exact .inl a b (wkTy ha w)
    | .inr hA hB hb, _, _, w => by
      have a := wkTy hA w
      have b := wkTy hB w
      rw [w.zeros] at a b
      exact .inr a b (wkTy hb w)
    | .pi hq hA hB, _, _, w => by
      have a := wkTy hA w
      have b := wkTy hB (w.under _)
      rw [w.zeros] at a ⊢
      simp only [insertZeroAt, w.zeros, ← liftRen_liftRen_shift1] at b
      exact .pi hq a b
    | .lam hq hd hA hB ht, _, _, w => by
      have a := wkTy hA w
      have b := wkTy hB (w.under _)
      have t := wkTy ht (w.under _)
      rw [w.zeros] at a
      simp only [insertZeroAt, w.zeros, ← liftRen_liftRen_shift1] at b t
      exact .lam hq hd a b t
    | .app hq hf ha hs hv, _, _, w => by
      have s := w.sub hs
      have v := w.sub hv
      rw [w.add hv, Insertion.scale] at v ⊢
      rw [Insertion.scale] at s
      rw [rename_substAt0_comm]
      exact .app hq (wkTy hf w) (wkTy ha w) s v
    | .coPi hq hA hB, _, _, w => by
      have a := wkTy hA w
      have b := wkTy hB (w.under _)
      rw [w.zeros] at a ⊢
      simp only [insertZeroAt, w.zeros, ← liftRen_liftRen_shift1] at b
      exact .coPi hq a b
    | .coLam hq hd hA hB ht, _, _, w => by
      have a := wkTy hA w
      have b := wkTy hB (w.under _)
      have t := wkTy ht (w.under _)
      rw [w.zeros] at a
      simp only [insertZeroAt, w.zeros, ← liftRen_liftRen_shift1] at b t
      exact .coLam hq hd a b t
    | .coApp hq hf ha hs hv, _, _, w => by
      have s := w.sub hs
      have v := w.sub hv
      rw [w.add hv, Insertion.scale] at v ⊢
      rw [Insertion.scale] at s
      rw [rename_substAt0_comm]
      exact .coApp hq (wkTy hf w) (wkTy ha w) s v
    | .sigma hq hA hB, _, _, w => by
      have a := wkTy hA w
      have b := wkTy hB (w.under _)
      rw [w.zeros] at a ⊢
      simp only [insertZeroAt, w.zeros, ← liftRen_liftRen_shift1] at b
      exact .sigma hq a b
    | .pair hq hA hB ha hb hs hv, _, _, w => by
      have a := wkTy hA w
      have b := wkTy hB (w.under _)
      have y := wkTy hb w
      have s := w.sub hs
      have v := w.sub hv
      rw [w.zeros] at a
      simp only [insertZeroAt, w.zeros, ← liftRen_liftRen_shift1] at b
      rw [rename_substAt0_comm] at y
      rw [w.add hv, Insertion.scale] at v ⊢
      rw [Insertion.scale] at s
      exact .pair hq a b (wkTy ha w) y s v
    | .letPair hd hq hl hr hA hB hM hs ht hv, c, _, w => by
      have a := wkTy hA w
      have b := wkTy hB (w.under _)
      have m := wkTy hM (w.under _)
      have t := wkTy ht ((w.under _).under _)
      have v := w.sub hv
      rw [w.zeros] at a
      simp only [insertZeroAt, w.zeros, ← liftRen_liftRen_shift1] at b m
      rw [← liftRen_liftRen_shift1 2 c, rename_pairMotive, ← liftRen_liftRen_shift1 1 c] at t
      rw [w.add hv] at v ⊢
      rw [rename_substAt0_comm]
      exact .letPair hd hq hl hr a b m (wkTy hs w) t v
    | .eqTy hA hu hv, _, _, w => by
      have a := wkTy hA w
      have u := wkTy hu w
      have v := wkTy hv w
      rw [w.zeros] at a u v ⊢
      exact .eqTy a u v
    | .refl hA hu, _, _, w => by
      have a := wkTy hA w
      have u := wkTy hu w
      rw [w.zeros] at a u ⊢
      exact .refl a u
    | .certRing64 hL hR hr, c, _, w => by
      have l := wkTy hL w
      have r := wkTy hR w
      rw [w.zeros] at l r ⊢
      refine .certRing64 l r ?_
      obtain ⟨x,y,θ,hs,hx,hy,hp⟩ := hr
      refine ⟨x,y,fun i => rename (liftRen c (· + 1)) (θ i),
        fun i => isSubstSafe_rename _ _ (hs i), ?_, ?_, hp⟩
      · simp only [hx, rename_subst, liftRen_zero]
      · simp only [hy, rename_subst, liftRen_zero]
    | .eqElim hd hA hu hv hp hM hr, _, _, w => by
      have a := wkTy hA w
      have u := wkTy hu w
      have v := wkTy hv w
      have p := wkTy hp w
      have m := wkTy hM (w.under _)
      have r := wkTy hr w
      rw [w.zeros] at a u v p
      simp only [insertZeroAt, w.zeros, ← liftRen_liftRen_shift1] at m
      rw [rename_substAt0_comm] at r ⊢
      exact .eqElim hd a u v p m r
    | .isect hA hB, _, _, w => by
      have a := wkTy hA w
      have b := wkTy hB (w.under _)
      rw [w.zeros] at a ⊢
      simp only [insertZeroAt, w.zeros, ← liftRen_liftRen_shift1] at b
      exact .isect a b
    | .isectIntro hA hB hx hp he, _, _, w => by
      have a := wkTy hA w
      have b := wkTy hB (w.under _)
      have p := wkTy hp w
      rw [w.zeros] at a
      simp only [insertZeroAt, w.zeros, ← liftRen_liftRen_shift1] at b
      rw [rename_substAt0_comm] at p
      exact .isectIntro a b (wkTy hx w) p (by rw [eraseABT_rename, eraseABT_rename, he])
    | .isectProjL h, _, _, w => .isectProjL (wkTy h w)
    | .isectProjR h, _, _, w => by rw [rename_substAt0_comm]; exact .isectProjR (wkTy h w)
    | .absurd hs hC, _, _, w => by
      have a := wkTy hC w
      rw [w.zeros] at a
      simp only [mkAbsurd, rename, renameKids, liftRen_zero, rename_liftRen1_shift1]
      exact .absurd (wkTy hs w) a
    | .unitElim hd hm hs hb hv, _, _, w => by
      have m := wkTy hm (w.under _)
      have b := wkTy hb w
      have v := w.sub hv
      simp only [insertZeroAt, w.zeros, ← liftRen_liftRen_shift1] at m
      rw [w.add hv] at v ⊢
      rw [rename_substAt0_comm] at b ⊢
      exact .unitElim hd m (wkTy hs w) b v
    | .boolIf hC hs ht hf hv, _, _, w => by
      have a := wkTy hC w
      have v := w.sub hv
      rw [w.zeros] at a
      rw [w.add hv] at v ⊢
      simp only [mkBoolElim, rename, renameKids, liftRen_zero, rename_liftRen1_shift1]
      exact .boolIf a (wkTy hs w) (wkTy ht w) (wkTy hf w) v
    | .boolElim hd hm hs ht hf hv, _, _, w => by
      have m := wkTy hm (w.under _)
      have t := wkTy ht w
      have f := wkTy hf w
      have v := w.sub hv
      simp only [insertZeroAt, w.zeros, ← liftRen_liftRen_shift1] at m
      rw [w.add hv] at v ⊢
      rw [rename_substAt0_comm] at t f ⊢
      exact .boolElim hd m (wkTy hs w) t f v
    | .sumElim hd hl hr hA hB hm hs hL hR hv, _, _, w => by
      have a := wkTy hA w
      have b := wkTy hB w
      have m := wkTy hm (w.under _)
      have l := wkTy hL (w.under _)
      have r := wkTy hR (w.under _)
      have v := w.sub hv
      rw [w.zeros] at a b
      simp only [insertZeroAt, w.zeros, ← liftRen_liftRen_shift1] at m
      rw [← liftRen_liftRen_shift1 1 _, rename_inlMotive] at l
      rw [← liftRen_liftRen_shift1 1 _, rename_inrMotive] at r
      rw [w.add hv] at v ⊢
      rw [rename_substAt0_comm]
      exact .sumElim hd hl hr a b m (wkTy hs w) l r v
    | .cut hq hd hA hB hp ht hs hv, _, _, w => by
      have a := wkTy hA w
      have b := wkTy hB (w.under _)
      have t := wkTy ht (w.under _)
      have s := w.sub hs
      have v := w.sub hv
      rw [w.zeros] at a
      simp only [insertZeroAt, w.zeros, ← liftRen_liftRen_shift1] at b t
      rw [w.add hv, Insertion.scale] at v ⊢
      rw [Insertion.scale] at s
      rw [rename_substAt0_comm]
      exact .cut hq hd a b (wkTy hp w) t s v
    | .upM0LTy ha, _, _, w => by
      have a := wkTy ha w
      rw [w.zeros] at a ⊢
      exact .upM0LTy a
    | .upM0L ht, _, _, w => .upM0L (wkTy ht w)
    | .downM0L ha hv, _, _, w => by
      have a := wkTy ha w
      rw [w.zeros] at a
      exact .downM0L a (wkTy hv w)
    | .upM0KTy ha, _, _, w => by
      have a := wkTy ha w
      rw [w.zeros] at a ⊢
      exact .upM0KTy a
    | .upM0K hn ha hp, _, _, w => by
      have a := wkTy ha w
      rw [w.zeros] at a
      exact .upM0K (w.noCo hn) a (wkProd hp w)
    | .coThunkTy ha, _, _, w => by
      have a := wkTy ha w
      rw [w.zeros] at a ⊢
      exact .coThunkTy a
    | .coThunk hn ha hc, _, _, w => by
      have a := wkTy ha w
      rw [w.zeros] at a
      exact .coThunk (w.noCo hn) a (wkCons hc w)
    | .upGM0Ty ha, _, _, w => by
      have a := wkTy ha w
      rw [w.zeros] at a ⊢
      exact .upGM0Ty a
    | .upGM0 ha ht, _, _, w => by
      have a := wkTy ha w
      have t := wkTy ht w
      rw [w.zeros] at a t ⊢
      exact .upGM0 a t
    | .constGlobal hn hm he hf hb ht h, _, _, w => by
      rw [w.zeros, closed_rename_eq _ ht]
      exact .constGlobal (w.noCo hn) hm he hf hb ht h
    | .subUsage ht hs, _, _, w => .subUsage (wkTy ht w) (w.sub hs)
    | .subType ht hs hb, _, _, w => by
      have b := wkTy hb w
      rw [w.zeros] at b
      exact .subType (wkTy ht w) (hs.rename _) b

  private theorem wkProd {E : GlobalEnv} {U : UnfoldSet} {Γ : DepCtx} {σ : Stratum}
      {γ : FIPVec} {P A : ABT} :
      HasKProducer E U Γ σ γ P A → ∀ {c : Nat} {Δ : DepCtx}, Insertion Γ c Δ →
      HasKProducer E U Δ σ (insertZeroAt c γ)
        (rename (liftRen c (· + 1)) P) (rename (liftRen c (· + 1)) A)
    | .valToK hm hv, _, _, w => .valToK hm (wkTy hv w.erase)
    | .forceM0K ha hv, _, _, w => by
      have a := wkTy ha w.erase
      rw [w.zeros] at a
      exact .forceM0K a (wkTy hv w.erase)
    | .mu ha ht, _, _, w => by
      have a := wkTy ha w.erase
      have t := wkCmd ht (w.under _)
      rw [w.zeros] at a
      rw [← liftRen_liftRen_shift1 1 _] at t
      exact .mu a t
    | .subUsage ht hs, _, _, w => .subUsage (wkProd ht w) (w.sub hs)

  private theorem wkCons {E : GlobalEnv} {U : UnfoldSet} {Γ : DepCtx} {σ : Stratum}
      {γ : FIPVec} {C A : ABT} :
      HasKConsumer E U Γ σ γ C A → ∀ {c : Nat} {Δ : DepCtx}, Insertion Γ c Δ →
      HasKConsumer E U Δ σ (insertZeroAt c γ)
        (rename (liftRen c (· + 1)) C) (rename (liftRen c (· + 1)) A)
    | .coVar hl ha, _, _, w => by
      obtain ⟨B, hb, he⟩ := w.lookup BinderSlot.coVar (fun _ _ => rfl) hl
      have a := wkTy ha w.erase
      rw [w.zeros, ← he] at a ⊢
      exact .coVar hb a
    | .muTilde hq hd ha ht, _, _, w => by
      have a := wkTy ha w.erase
      have t := wkCmd ht (w.under _)
      rw [w.zeros] at a
      rw [← liftRen_liftRen_shift1 1 _] at t
      exact .muTilde hq hd a t
    | .subUsage ht hs, _, _, w => .subUsage (wkCons ht w) (w.sub hs)

  private theorem wkCmd {E : GlobalEnv} {U : UnfoldSet} {Γ : DepCtx} {σ : Stratum}
      {γ : FIPVec} {t : ABT} :
      HasKCmd E U Γ σ γ t → ∀ {c : Nat} {Δ : DepCtx}, Insertion Γ c Δ →
      HasKCmd E U Δ σ (insertZeroAt c γ) (rename (liftRen c (· + 1)) t)
    | .cutCmd hp hc hv, _, _, w => by
      have v := w.sub hv
      rw [w.add hv] at v ⊢
      exact .cutCmd (wkProd hp w) (wkCons hc w) v
    | .haltCmd hp, _, _, w => .haltCmd (wkProd hp w)
    | .subUsage ht hs, _, _, w => .subUsage (wkCmd ht w) (w.sub hs)
end

/-- **General Context Weakening (`weakenAt_hasType`):**
Inserting any `.valVar` binder `s_new` at cut depth `Ξ_pre.length` preserves `HasType` with
`.zero` resource demand inserted at `Ξ_pre.length`. -/
theorem weakenAt_hasType {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec} {t A : ABT}
    (h : HasType E U Ξ σ m γ t A)
    (Ξ_pre Ξ_post : DepCtx) (hΞ : Ξ = Ξ_pre ++ Ξ_post)
    {A_new : ABT} {m_new : AuroraMode} {q_new : FIPGrade} :
    let s_new := BinderSlot.valVar A_new m_new q_new
    let Ξ' := weakenCtxPrefix Ξ_pre ++ [s_new] ++ Ξ_post
    let ξ := liftRen Ξ_pre.length (· + 1)
    HasType E U Ξ' σ m (insertZeroAt Ξ_pre.length γ) (ABT.rename ξ t) (ABT.rename ξ A) := by
  subst Ξ
  exact wkTy h (Insertion.atPrefix Ξ_pre Ξ_post A_new m_new q_new)

theorem weakenAt_hasKProducer {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {γ : FIPVec} {P A : ABT}
    (h : HasKProducer E U Ξ σ γ P A)
    (Ξ_pre Ξ_post : DepCtx) (hΞ : Ξ = Ξ_pre ++ Ξ_post)
    {A_new : ABT} {m_new : AuroraMode} {q_new : FIPGrade} :
    let s_new := BinderSlot.valVar A_new m_new q_new
    let Ξ' := weakenCtxPrefix Ξ_pre ++ [s_new] ++ Ξ_post
    let ξ := liftRen Ξ_pre.length (· + 1)
    HasKProducer E U Ξ' σ (insertZeroAt Ξ_pre.length γ) (ABT.rename ξ P) (ABT.rename ξ A) := by
  subst Ξ
  exact wkProd h (Insertion.atPrefix Ξ_pre Ξ_post A_new m_new q_new)

theorem weakenAt_hasKConsumer {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {γ : FIPVec} {C A : ABT}
    (h : HasKConsumer E U Ξ σ γ C A)
    (Ξ_pre Ξ_post : DepCtx) (hΞ : Ξ = Ξ_pre ++ Ξ_post)
    {A_new : ABT} {m_new : AuroraMode} {q_new : FIPGrade} :
    let s_new := BinderSlot.valVar A_new m_new q_new
    let Ξ' := weakenCtxPrefix Ξ_pre ++ [s_new] ++ Ξ_post
    let ξ := liftRen Ξ_pre.length (· + 1)
    HasKConsumer E U Ξ' σ (insertZeroAt Ξ_pre.length γ) (ABT.rename ξ C) (ABT.rename ξ A) := by
  subst Ξ
  exact wkCons h (Insertion.atPrefix Ξ_pre Ξ_post A_new m_new q_new)

theorem weakenAt_hasKCmd {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {γ : FIPVec} {cmd : ABT}
    (h : HasKCmd E U Ξ σ γ cmd)
    (Ξ_pre Ξ_post : DepCtx) (hΞ : Ξ = Ξ_pre ++ Ξ_post)
    {A_new : ABT} {m_new : AuroraMode} {q_new : FIPGrade} :
    let s_new := BinderSlot.valVar A_new m_new q_new
    let Ξ' := weakenCtxPrefix Ξ_pre ++ [s_new] ++ Ξ_post
    let ξ := liftRen Ξ_pre.length (· + 1)
    HasKCmd E U Ξ' σ (insertZeroAt Ξ_pre.length γ) (ABT.rename ξ cmd) := by
  subst Ξ
  exact wkCmd h (Insertion.atPrefix Ξ_pre Ξ_post A_new m_new q_new)

theorem weaken0_hasType {E : GlobalEnv} {U : UnfoldSet}
    {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec} {t A : ABT}
    (A_new : ABT) (m_new : AuroraMode) (q_new : FIPGrade)
    (h : HasType E U Ξ σ m γ t A) :
    HasType E U ((.valVar A_new m_new q_new) :: Ξ) σ m (.zero :: γ)
      (ABT.rename (· + 1) t) (ABT.rename (· + 1) A) := by
  have hw := weakenAt_hasType h [] Ξ rfl (A_new := A_new) (m_new := m_new) (q_new := q_new)
  simpa [weakenCtxPrefix, insertZeroAt] using hw

theorem weakenPrefix_hasType {E : GlobalEnv} {U : UnfoldSet}
    (Ξ_pre : DepCtx) (hNoCoPre : NoCoVars Ξ_pre)
    {Ξ_post : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec} {t A : ABT}
    (h : HasType E U Ξ_post σ m γ t A) :
    HasType E U (Ξ_pre ++ Ξ_post) σ m (zeroFVec Ξ_pre.length ++ γ)
      (ABT.rename (· + Ξ_pre.length) t) (ABT.rename (· + Ξ_pre.length) A) := by
  induction Ξ_pre with
  | nil =>
    simpa [zeroFVec] using h
  | cons s rest ih =>
    cases s with
    | coVar _ => cases hNoCoPre
    | valVar As ms qs =>
      have hw := weaken0_hasType As ms qs (ih hNoCoPre)
      have hRenT : ABT.rename (· + 1) (ABT.rename (· + rest.length) t) =
          ABT.rename (· + (rest.length + 1)) t := by
        rw [ABT.rename_rename]; apply rename_ext; intro x; omega
      have hRenA : ABT.rename (· + 1) (ABT.rename (· + rest.length) A) =
          ABT.rename (· + (rest.length + 1)) A := by
        rw [ABT.rename_rename]; apply rename_ext; intro x; omega
      rw [hRenT, hRenA] at hw
      exact hw

end Aurora.Core.DependentTyping

end
