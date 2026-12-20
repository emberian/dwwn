module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.DependentTyping.Invariants
import all Aurora.Core.ABTAndCAM.Kernel
import all Aurora.Core.ModesAndGrades

public section

namespace Aurora.Core.DependentTyping

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Judge

/-! ## 6. Stratum Demotion (`demote_to_zero`), Weakening (`weakenAt_hasType`), Substitution (`substAt_hasType`), & Type Preservation (`stepABT_preserves_hasType`) -/

private theorem demote_add (n : Nat) :
    addFVec (zeroFVec n) (zeroFVec n) = zeroFVec n :=
  addFVec_zero_left _ List.length_replicate

private theorem demote_scale_right (n : Nat) (q : FIPGrade) :
    addFVec (zeroFVec n) (scaleFVec (effUsage .zero q) (zeroFVec n)) = zeroFVec n := by
  rw [scaleFVec_zeroFVec, demote_add]

private theorem demote_scale_left (n : Nat) (q : FIPGrade) :
    addFVec (scaleFVec (effUsage .zero q) (zeroFVec n)) (zeroFVec n) = zeroFVec n := by
  rw [scaleFVec_zeroFVec, demote_add]

private theorem demote_valid {γ : FIPVec} {n : Nat} (h : γ = zeroFVec n) :
    ValidFVec .zero n γ := by
  rw [h]
  exact validFVec_zeroFVec .zero n

mutual
  /-- **Stratum Demotion (`demote_to_zero`):**
  Every `HasType` (and `HasKProducer`/`HasKConsumer`/`HasKCmd`) derivation at runtime stratum `σ`
  demotes cleanly to contemplative stratum `.zero` with zero runtime demand `zeroFVec Ξ.length`. -/
  theorem demote_to_zero {E : GlobalEnv} {U : UnfoldSet}
      {Ξ : DepCtx} {σ : Stratum} {m : AuroraMode} {γ : FIPVec} {t A : ABT} :
      HasType E U Ξ σ m γ t A →
      HasType E U Ξ .zero m (zeroFVec Ξ.length) t A
    | .var hNoCo hMode hLk hSame hFlow hq _ hWf =>
      .var (g := .zero) hNoCo hMode hLk hSame hFlow hq rfl hWf
    | .univ l isG hNoCo hMode hGM => .univ l isG hNoCo hMode hGM
    | .emptyTy hNoCo hMode => .emptyTy hNoCo hMode
    | .unitTy hNoCo hMode => .unitTy hNoCo hMode
    | .boolTy hNoCo hMode => .boolTy hNoCo hMode
    | .word64Ty hNoCo hMode => .word64Ty hNoCo hMode
    | .natTy hNoCo hMode => .natTy hNoCo hMode
    | .star hNoCo hMode => .star hNoCo hMode
    | .boolVal hNoCo hMode b => .boolVal hNoCo hMode b
    | .primLit hNoCo hMode w => .primLit hNoCo hMode w
    | .primBin (Ξ := Ξ) op ha hb _ => by
      rw [← demote_add Ξ.length]
      exact .primBin op (demote_to_zero ha) (demote_to_zero hb)
        (demote_valid (demote_add Ξ.length))
    | .natZero hNoCo hMode => .natZero hNoCo hMode
    | .natSucc hn => .natSucc (demote_to_zero hn)
    | .sumTy hA hB => .sumTy hA hB
    | .inl hA hB ha => .inl hA hB (demote_to_zero ha)
    | .inr hA hB hb => .inr hA hB (demote_to_zero hb)
    | .pi hq hA hB => .pi hq hA hB
    | .lam hq _ hA hB hBody => .lam (d := .zero) hq rfl hA hB (demote_to_zero hBody)
    | .app (Ξ := Ξ) (q := q) hq hf ha _ _ => by
      have hAd := demote_scale_right Ξ.length q
      rw [← hAd]
      exact .app hq (demote_to_zero hf) (demote_to_zero ha)
        (demote_valid (scaleFVec_zeroFVec _ _)) (demote_valid hAd)
    | .coPi hq hA hB => .coPi hq hA hB
    | .coLam hq _ hA hB hBody => .coLam (d := .zero) hq rfl hA hB (demote_to_zero hBody)
    | .coApp (Ξ := Ξ) (q := q) hq hf ha _ _ => by
      have hAd := demote_scale_right Ξ.length q
      rw [← hAd]
      exact .coApp hq (demote_to_zero hf) (demote_to_zero ha)
        (demote_valid (scaleFVec_zeroFVec _ _)) (demote_valid hAd)
    | .sigma hq hA hB => .sigma hq hA hB
    | .pair (Ξ := Ξ) (q := q) hq hA hB ha hb _ _ => by
      have hAd := demote_scale_left Ξ.length q
      rw [← hAd]
      exact .pair hq hA hB (demote_to_zero ha) (demote_to_zero hb)
        (demote_valid (scaleFVec_zeroFVec _ _)) (demote_valid hAd)
    | .letPair (Ξ := Ξ) hDep hq _ _ hA hB hM hS hBd _ => by
      rw [← demote_add Ξ.length]
      exact .letPair (d_a := .zero) (d_b := .zero) hDep hq rfl rfl hA hB hM
        (demote_to_zero hS) (demote_to_zero hBd) (demote_valid (demote_add Ξ.length))
    | .eqTy hA hu hv => .eqTy hA hu hv
    | .refl hA hu => .refl hA hu
    | .certRing64 hL hR hRing => .certRing64 hL hR hRing
    | .eqElim hDep hA hu hv hP hM hR => .eqElim hDep hA hu hv hP hM (demote_to_zero hR)
    | .isect hA hB => .isect hA hB
    | .isectIntro hA hB hw hp hEr => .isectIntro hA hB (demote_to_zero hw) (demote_to_zero hp) hEr
    | .isectProjL hm => .isectProjL (demote_to_zero hm)
    | .isectProjR hm => .isectProjR (demote_to_zero hm)
    | .absurd hS hC => .absurd (demote_to_zero hS) hC
    | .unitElim (Ξ := Ξ) hDep hM hS hBr _ => by
      rw [← demote_add Ξ.length]
      exact .unitElim hDep hM (demote_to_zero hS) (demote_to_zero hBr)
        (demote_valid (demote_add Ξ.length))
    | .boolIf (Ξ := Ξ) hC hS hT hF _ => by
      rw [← demote_add Ξ.length]
      exact .boolIf hC (demote_to_zero hS) (demote_to_zero hT) (demote_to_zero hF)
        (demote_valid (demote_add Ξ.length))
    | .boolElim (Ξ := Ξ) hDep hM hS hT hF _ => by
      rw [← demote_add Ξ.length]
      exact .boolElim hDep hM (demote_to_zero hS) (demote_to_zero hT) (demote_to_zero hF)
        (demote_valid (demote_add Ξ.length))
    | .sumElim (Ξ := Ξ) hDep _ _ hA hB hM hS hL hR _ => by
      rw [← demote_add Ξ.length]
      exact .sumElim (d_l := .zero) (d_r := .zero) hDep rfl rfl hA hB hM
        (demote_to_zero hS) (demote_to_zero hL) (demote_to_zero hR)
        (demote_valid (demote_add Ξ.length))
    | .cut (Ξ := Ξ) (q := q) hq _ hA hB hp hC _ _ => by
      have hAd := demote_scale_left Ξ.length q
      rw [← hAd]
      exact .cut (d := .zero) hq rfl hA hB (demote_to_zero hp) (demote_to_zero hC)
        (demote_valid (scaleFVec_zeroFVec _ _)) (demote_valid hAd)
    | .upM0LTy hA => .upM0LTy hA
    | .upM0L ht => .upM0L (demote_to_zero ht)
    | .downM0L hA hv => .downM0L hA (demote_to_zero hv)
    | .upM0KTy hA => .upM0KTy hA
    | .upM0K hNoCo hA hP => .upM0K hNoCo hA (demote_to_zero_kProd hP)
    | .coThunkTy hA => .coThunkTy hA
    | .coThunk hNoCo hA hC => .coThunk hNoCo hA (demote_to_zero_kCons hC)
    | .upGM0Ty hA => .upGM0Ty hA
    | .upGM0 hA ht => .upGM0 hA ht
    | .constGlobal hNoCo hMode hDef hFlow hClB hClT hBody =>
      .constGlobal hNoCo hMode hDef hFlow hClB hClT (demote_to_zero hBody)
    | .subUsage ht _ => demote_to_zero ht
    | .subType ht hSub hWfB => .subType (demote_to_zero ht) hSub hWfB

  theorem demote_to_zero_kProd {E : GlobalEnv} {U : UnfoldSet}
      {Ξ : DepCtx} {σ : Stratum} {γ : FIPVec} {P A : ABT} :
      HasKProducer E U Ξ σ γ P A →
      HasKProducer E U Ξ .zero (zeroFVec Ξ.length) P A
    | .valToK (Ξ := Ξ) hm hv => by
      have ih := demote_to_zero hv
      rw [eraseCoVarsToZero_length] at ih
      exact .valToK hm ih
    | .forceM0K (Ξ := Ξ) hA hV => by
      have ih := demote_to_zero hV
      rw [eraseCoVarsToZero_length] at ih
      exact .forceM0K hA ih
    | .mu hA hCmd => .mu hA (demote_to_zero_kCmd hCmd)
    | .subUsage hP _ => demote_to_zero_kProd hP

  theorem demote_to_zero_kCons {E : GlobalEnv} {U : UnfoldSet}
      {Ξ : DepCtx} {σ : Stratum} {γ : FIPVec} {C A : ABT} :
      HasKConsumer E U Ξ σ γ C A →
      HasKConsumer E U Ξ .zero (zeroFVec Ξ.length) C A
    | .coVar hLk hWf => .coVar hLk hWf
    | .muTilde hq _ hA hCmd => .muTilde (d := .zero) hq rfl hA (demote_to_zero_kCmd hCmd)
    | .subUsage hC _ => demote_to_zero_kCons hC

  theorem demote_to_zero_kCmd {E : GlobalEnv} {U : UnfoldSet}
      {Ξ : DepCtx} {σ : Stratum} {γ : FIPVec} {cmd : ABT} :
      HasKCmd E U Ξ σ γ cmd →
      HasKCmd E U Ξ .zero (zeroFVec Ξ.length) cmd
    | .cutCmd (Ξ := Ξ) hP hC _ => by
      rw [← demote_add Ξ.length]
      exact .cutCmd (demote_to_zero_kProd hP) (demote_to_zero_kCons hC)
        (demote_valid (demote_add Ξ.length))
    | .haltCmd hP => .haltCmd (demote_to_zero_kProd hP)
    | .subUsage hCmd _ => demote_to_zero_kCmd hCmd
end

/-! ### Motive Commutation Under Renaming and Substitution -/

theorem rename_liftRen1_shift1 (ξ : Nat → Nat) (t : ABT) :
    ABT.rename (liftRen 1 ξ) (ABT.rename (· + 1) t) =
      ABT.rename (· + 1) (ABT.rename ξ t) := by
  rw [ABT.rename_rename, ABT.rename_rename]
  apply rename_ext
  intro i
  simp [liftRen]

private theorem rename_liftRen2_shift2 (ξ : Nat → Nat) (t : ABT) :
    ABT.rename (liftRen 2 ξ) (ABT.rename (· + 2) t) =
      ABT.rename (· + 2) (ABT.rename ξ t) := by
  rw [ABT.rename_rename, ABT.rename_rename]
  apply rename_ext
  intro i
  have hnl : ¬ (i + 2 < 2) := by omega
  simp [liftRen, hnl]

private theorem rename_liftRen2_liftRen1_shift2 (ξ : Nat → Nat) (t : ABT) :
    ABT.rename (liftRen 1 (liftRen 2 ξ)) (ABT.rename (liftRen 1 (· + 2)) t) =
      ABT.rename (liftRen 1 (· + 2)) (ABT.rename (liftRen 1 ξ) t) := by
  rw [ABT.rename_rename, ABT.rename_rename]
  apply rename_ext
  intro i
  cases i with
  | zero => rfl
  | succ j =>
    have h1 : ¬ (j + 2 + 1 < 1) := by omega
    have h2 : ¬ (j + 2 < 2) := by omega
    have h3 : ¬ (j + 1 < 1) := by omega
    have h4 : ¬ (ξ j + 1 < 1) := by omega
    simp only [liftRen, h1, h2, h3, h4, ↓reduceIte, Nat.add_sub_cancel]

theorem rename_inlMotive (ξ : Nat → Nat) (A B M : ABT) :
    ABT.rename (liftRen 1 ξ) (inlMotiveABT A B M) =
      inlMotiveABT (ABT.rename ξ A) (ABT.rename ξ B) (ABT.rename (liftRen 1 ξ) M) := by
  unfold inlMotiveABT
  rw [rename_substAt0_comm]
  have hArg : ABT.rename (liftRen 1 ξ) (mkInl (ABT.rename (· + 1) A) (ABT.rename (· + 1) B) (.bvar 0)) =
      mkInl (ABT.rename (· + 1) (ABT.rename ξ A)) (ABT.rename (· + 1) (ABT.rename ξ B)) (.bvar 0) := by
    simp only [mkInl, ABT.rename, renameKids, liftRen_zero, rename_liftRen1_shift1]
    rfl
  have hBody : ABT.rename (liftRen 1 (liftRen 1 ξ)) (ABT.rename (liftRen 1 (· + 1)) M) =
      ABT.rename (liftRen 1 (· + 1)) (ABT.rename (liftRen 1 ξ) M) := by
    rw [ABT.rename_rename, ABT.rename_rename]
    apply rename_ext
    intro i
    cases i with
    | zero => rfl
    | succ j =>
      have h1 : ¬ (j + 1 + 1 < 1) := by omega
      have h2 : ¬ (j + 1 < 1) := by omega
      have h3 : ¬ (ξ j + 1 < 1) := by omega
      simp only [liftRen, h1, h2, h3, ↓reduceIte, Nat.add_sub_cancel]
  rw [hArg, hBody]

theorem rename_inrMotive (ξ : Nat → Nat) (A B M : ABT) :
    ABT.rename (liftRen 1 ξ) (inrMotiveABT A B M) =
      inrMotiveABT (ABT.rename ξ A) (ABT.rename ξ B) (ABT.rename (liftRen 1 ξ) M) := by
  unfold inrMotiveABT
  rw [rename_substAt0_comm]
  have hArg : ABT.rename (liftRen 1 ξ) (mkInr (ABT.rename (· + 1) A) (ABT.rename (· + 1) B) (.bvar 0)) =
      mkInr (ABT.rename (· + 1) (ABT.rename ξ A)) (ABT.rename (· + 1) (ABT.rename ξ B)) (.bvar 0) := by
    simp only [mkInr, ABT.rename, renameKids, liftRen_zero, rename_liftRen1_shift1]
    rfl
  have hBody : ABT.rename (liftRen 1 (liftRen 1 ξ)) (ABT.rename (liftRen 1 (· + 1)) M) =
      ABT.rename (liftRen 1 (· + 1)) (ABT.rename (liftRen 1 ξ) M) := by
    rw [ABT.rename_rename, ABT.rename_rename]
    apply rename_ext
    intro i
    cases i with
    | zero => rfl
    | succ j =>
      have h1 : ¬ (j + 1 + 1 < 1) := by omega
      have h2 : ¬ (j + 1 < 1) := by omega
      have h3 : ¬ (ξ j + 1 < 1) := by omega
      simp only [liftRen, h1, h2, h3, ↓reduceIte, Nat.add_sub_cancel]
  rw [hArg, hBody]

theorem rename_pairMotive (ξ : Nat → Nat) (q : FIPGrade) (A B M : ABT) :
    ABT.rename (liftRen 2 ξ) (pairMotiveABT q A B M) =
      pairMotiveABT q (ABT.rename ξ A) (ABT.rename (liftRen 1 ξ) B) (ABT.rename (liftRen 1 ξ) M) := by
  unfold pairMotiveABT
  rw [rename_substAt0_comm]
  have hArg :
      ABT.rename (liftRen 2 ξ)
        (mkPair q (ABT.rename (· + 2) A) (ABT.rename (liftRen 1 (· + 2)) B) (.bvar 1) (.bvar 0)) =
      mkPair q (ABT.rename (· + 2) (ABT.rename ξ A))
        (ABT.rename (liftRen 1 (· + 2)) (ABT.rename (liftRen 1 ξ) B)) (.bvar 1) (.bvar 0) := by
    simp only [mkPair, mkScope1, ABT.rename, renameKids, liftRen_zero,
      rename_liftRen2_shift2, rename_liftRen2_liftRen1_shift2]
    rfl
  rw [hArg, rename_liftRen2_liftRen1_shift2]

theorem subst_liftSubst1_shift1 (σ : Nat → ABT) (t : ABT) :
    ABT.subst (liftSubst 1 σ) (ABT.rename (· + 1) t) =
      ABT.rename (· + 1) (ABT.subst σ t) := by
  rw [ABT.subst_rename, ABT.rename_subst]
  apply subst_ext
  intro i
  have hnl : ¬ (i + 1 < 1) := by omega
  simp [liftSubst, hnl]

private theorem subst_liftSubst2_shift2 (σ : Nat → ABT) (t : ABT) :
    ABT.subst (liftSubst 2 σ) (ABT.rename (· + 2) t) =
      ABT.rename (· + 2) (ABT.subst σ t) := by
  rw [ABT.subst_rename, ABT.rename_subst]
  apply subst_ext
  intro i
  have hnl : ¬ (i + 2 < 2) := by omega
  simp [liftSubst, hnl]

private theorem subst_liftSubst2_liftRen1_shift2 (σ : Nat → ABT) (t : ABT) :
    ABT.subst (liftSubst 1 (liftSubst 2 σ)) (ABT.rename (liftRen 1 (· + 2)) t) =
      ABT.rename (liftRen 1 (· + 2)) (ABT.subst (liftSubst 1 σ) t) := by
  rw [ABT.subst_rename, ABT.rename_subst]
  apply subst_ext
  intro i
  cases i with
  | zero => rfl
  | succ j =>
    have h1 : ¬ (j + 1 < 1) := by omega
    have h2 : ¬ (j + 2 + 1 < 1) := by omega
    have h3 : ¬ (j + 2 < 2) := by omega
    simp only [liftRen, liftSubst, h1, h2, h3, ↓reduceIte, Nat.add_sub_cancel, ABT.rename_rename]
    apply rename_ext
    intro x
    have hx : ¬ (x + 1 < 1) := by omega
    simp only [hx, ↓reduceIte]

theorem subst_inlMotive (σ : Nat → ABT) (A B M : ABT) :
    ABT.subst (liftSubst 1 σ) (inlMotiveABT A B M) =
      inlMotiveABT (ABT.subst σ A) (ABT.subst σ B) (ABT.subst (liftSubst 1 σ) M) := by
  unfold inlMotiveABT
  rw [subst_substAt0_comm]
  have hArg :
      ABT.subst (liftSubst 1 σ) (mkInl (ABT.rename (· + 1) A) (ABT.rename (· + 1) B) (.bvar 0)) =
      mkInl (ABT.rename (· + 1) (ABT.subst σ A)) (ABT.rename (· + 1) (ABT.subst σ B)) (.bvar 0) := by
    simp only [mkInl, ABT.subst, substKids, liftSubst_zero, subst_liftSubst1_shift1]
    rfl
  have hBody :
      ABT.subst (liftSubst 1 (liftSubst 1 σ)) (ABT.rename (liftRen 1 (· + 1)) M) =
      ABT.rename (liftRen 1 (· + 1)) (ABT.subst (liftSubst 1 σ) M) := by
    rw [ABT.subst_rename, ABT.rename_subst]
    apply subst_ext
    intro i
    cases i with
    | zero => rfl
    | succ j =>
      have h1 : ¬ (j + 1 < 1) := by omega
      have h2 : ¬ (j + 1 + 1 < 1) := by omega
      simp only [liftRen, liftSubst, h1, h2, ↓reduceIte, Nat.add_sub_cancel, ABT.rename_rename]
      apply rename_ext
      intro x
      have hx : ¬ (x + 1 < 1) := by omega
      simp only [hx, ↓reduceIte]
  rw [hArg, hBody]

theorem subst_inrMotive (σ : Nat → ABT) (A B M : ABT) :
    ABT.subst (liftSubst 1 σ) (inrMotiveABT A B M) =
      inrMotiveABT (ABT.subst σ A) (ABT.subst σ B) (ABT.subst (liftSubst 1 σ) M) := by
  unfold inrMotiveABT
  rw [subst_substAt0_comm]
  have hArg :
      ABT.subst (liftSubst 1 σ) (mkInr (ABT.rename (· + 1) A) (ABT.rename (· + 1) B) (.bvar 0)) =
      mkInr (ABT.rename (· + 1) (ABT.subst σ A)) (ABT.rename (· + 1) (ABT.subst σ B)) (.bvar 0) := by
    simp only [mkInr, ABT.subst, substKids, liftSubst_zero, subst_liftSubst1_shift1]
    rfl
  have hBody :
      ABT.subst (liftSubst 1 (liftSubst 1 σ)) (ABT.rename (liftRen 1 (· + 1)) M) =
      ABT.rename (liftRen 1 (· + 1)) (ABT.subst (liftSubst 1 σ) M) := by
    rw [ABT.subst_rename, ABT.rename_subst]
    apply subst_ext
    intro i
    cases i with
    | zero => rfl
    | succ j =>
      have h1 : ¬ (j + 1 < 1) := by omega
      have h2 : ¬ (j + 1 + 1 < 1) := by omega
      simp only [liftRen, liftSubst, h1, h2, ↓reduceIte, Nat.add_sub_cancel, ABT.rename_rename]
      apply rename_ext
      intro x
      have hx : ¬ (x + 1 < 1) := by omega
      simp only [hx, ↓reduceIte]
  rw [hArg, hBody]

theorem subst_pairMotive (σ : Nat → ABT) (q : FIPGrade) (A B M : ABT) :
    ABT.subst (liftSubst 2 σ) (pairMotiveABT q A B M) =
      pairMotiveABT q (ABT.subst σ A) (ABT.subst (liftSubst 1 σ) B) (ABT.subst (liftSubst 1 σ) M) := by
  unfold pairMotiveABT
  rw [subst_substAt0_comm]
  have hArg :
      ABT.subst (liftSubst 2 σ)
        (mkPair q (ABT.rename (· + 2) A) (ABT.rename (liftRen 1 (· + 2)) B) (.bvar 1) (.bvar 0)) =
      mkPair q (ABT.rename (· + 2) (ABT.subst σ A))
        (ABT.rename (liftRen 1 (· + 2)) (ABT.subst (liftSubst 1 σ) B)) (.bvar 1) (.bvar 0) := by
    simp only [mkPair, mkScope1, ABT.subst, substKids, liftSubst_zero,
      subst_liftSubst2_shift2, subst_liftSubst2_liftRen1_shift2]
    rfl
  rw [hArg, subst_liftSubst2_liftRen1_shift2]

end Aurora.Core.DependentTyping

end
