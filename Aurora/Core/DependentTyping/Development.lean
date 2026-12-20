module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.DependentTyping.HeadViews
import all Aurora.Core.ABTAndCAM.Kernel
import all Aurora.Core.ModesAndGrades

public section

namespace Aurora.Core.DependentTyping

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Judge

/-! ### Extractor Inversions & Non-Redex Inversion Lemmas on `ParRedABT` -/

private theorem eq_of_asLamBody {q : FIPGrade} {t A B : ABT}
    (h : asLamBody? q t = some (A, B)) : t = mkLam q A B := by
  have eq := HeadView.sound (asLamBodyView q t) h
  exact eq

private theorem eq_of_asCoLamBody {q : FIPGrade} {t A B : ABT}
    (h : asCoLamBody? q t = some (A, B)) : t = mkCoLam q A B := by
  have eq := HeadView.sound (asCoLamBodyView q t) h
  exact eq

private theorem eq_of_asShiftUpK {t P : ABT} (h : asShiftUpK? t = some P) :
    t = mkShift .upM0K P := by
  have eq := HeadView.sound (asShiftUpKView t) h
  exact eq

private theorem eq_of_asShiftUpL {t s : ABT} (h : asShiftUpL? t = some s) :
    t = mkShift .upM0L s := by
  have eq := HeadView.sound (asShiftUpLView t) h
  exact eq

private theorem eq_of_asIPairInner {t T w p : ABT} (h : asIPairInner? t = some (T, w, p)) :
    t = .node (.Isect .ipair) (.cons 0 T (.cons 0 (mkIPairInner w p) .nil)) := by
  have eq := HeadView.sound (asIPairInnerView t) h
  exact eq

private theorem eq_of_asReflABT {t A u : ABT} (h : asReflABT? t = some (A, u)) :
    t = mkRefl A u := by
  have eq := HeadView.sound (asReflABTView t) h
  exact eq

private theorem eq_of_asBoolABT {t : ABT} {b : Bool} (h : asBoolABT? t = some b) :
    t = mkBool b := by
  have eq := HeadView.sound (asBoolABTView t) h
  exact eq

private theorem eq_of_asInlABT {t A B a : ABT} (h : asInlABT? t = some (A, B, a)) :
    t = mkInl A B a := by
  have eq := HeadView.sound (asInlABTView t) h
  exact eq

private theorem eq_of_asInrABT {t A B b : ABT} (h : asInrABT? t = some (A, B, b)) :
    t = mkInr A B b := by
  have eq := HeadView.sound (asInrABTView t) h
  exact eq

private theorem eq_of_asPairABT {t : ABT} {q : FIPGrade} {A B a b : ABT}
    (h : asPairABT? t = some (q, A, B, a, b)) : t = mkPair q A B a b := by
  have eq := HeadView.sound (asPairABTView t) h
  exact eq

private theorem eq_of_asPrimLitABT {t : ABT} {w : UInt64} (h : asPrimLitABT? t = some w) :
    t = mkPrimLit w := by
  have eq := HeadView.sound (asPrimLitABTView t) h
  exact eq

private theorem eq_of_isStarABT {t : ABT} (h : isStarABT t = true) : t = mkStar := by
  unfold isStarABT at h; split at h <;> simp_all [mkStar]

theorem parRedKids_nil_inv {E : GlobalEnv} {U : UnfoldSet} {k₂ : ScopedKids []}
    (h : ParRedKids E U .nil k₂) : k₂ = .nil := by
  cases h; rfl

theorem parRedKids_cons_inv {E : GlobalEnv} {U : UnfoldSet} {k : Nat} {ks : List Nat}
    {b₁ : ABT} {r₁ : ScopedKids ks} {k₂ : ScopedKids (k :: ks)}
    (h : ParRedKids E U (.cons k b₁ r₁) k₂) :
    ∃ b₂ r₂, k₂ = .cons k b₂ r₂ ∧ ParRedABT E U b₁ b₂ ∧ ParRedKids E U r₁ r₂ := by
  cases h with
  | cons _ hb hr => exact ⟨_, _, rfl, hb, hr⟩

private theorem kids0_eq : (ks : ScopedKids []) → ks = .nil
  | .nil => rfl

private theorem kids1_eq {k₀ : Nat} : (ks : ScopedKids [k₀]) → ∃ b₀, ks = .cons k₀ b₀ .nil
  | .cons _ b₀ .nil => ⟨b₀, rfl⟩

private theorem kids2_eq {k₀ k₁ : Nat} : (ks : ScopedKids [k₀, k₁]) →
    ∃ b₀ b₁, ks = .cons k₀ b₀ (.cons k₁ b₁ .nil)
  | .cons _ b₀ (.cons _ b₁ .nil) => ⟨b₀, b₁, rfl⟩

private theorem kids3_eq {k₀ k₁ k₂ : Nat} : (ks : ScopedKids [k₀, k₁, k₂]) →
    ∃ b₀ b₁ b₂, ks = .cons k₀ b₀ (.cons k₁ b₁ (.cons k₂ b₂ .nil))
  | .cons _ b₀ (.cons _ b₁ (.cons _ b₂ .nil)) => ⟨b₀, b₁, b₂, rfl⟩

private theorem kids4_eq {k₀ k₁ k₂ k₃ : Nat} : (ks : ScopedKids [k₀, k₁, k₂, k₃]) →
    ∃ b₀ b₁ b₂ b₃, ks = .cons k₀ b₀ (.cons k₁ b₁ (.cons k₂ b₂ (.cons k₃ b₃ .nil)))
  | .cons _ b₀ (.cons _ b₁ (.cons _ b₂ (.cons _ b₃ .nil))) => ⟨b₀, b₁, b₂, b₃, rfl⟩

theorem parRed_scope1_inv {E : GlobalEnv} {U : UnfoldSet} {B t : ABT}
    (h : ParRedABT E U (mkScope1 B) t) :
    ∃ B', t = mkScope1 B' ∧ ParRedABT E U B B' := by
  cases h with
  | congNode _ hk =>
    obtain ⟨B', r1, rfl, hB, hr1⟩ := parRedKids_cons_inv hk
    cases parRedKids_nil_inv hr1
    exact ⟨B', rfl, hB⟩

private theorem parRed_data0_inv {E : GlobalEnv} {U : UnfoldSet} {d : Nat} {t : ABT}
    (h : ParRedABT E U (.node (.Data d 0) .nil) t) :
    t = .node (.Data d 0) .nil := by
  cases h with
  | congNode _ hk =>
    cases parRedKids_nil_inv hk
    rfl

private theorem parRed_lam_inv {E : GlobalEnv} {U : UnfoldSet} {q : FIPGrade} {A body t : ABT}
    (h : ParRedABT E U (mkLam q A body) t) :
    ∃ A' body', t = mkLam q A' body' ∧ ParRedABT E U A A' ∧ ParRedABT E U body body' := by
  cases h with
  | congNode _ hk =>
    obtain ⟨tg', r1, rfl, htg, hr1⟩ := parRedKids_cons_inv hk
    obtain ⟨A', r2, rfl, hA, hr2⟩ := parRedKids_cons_inv hr1
    obtain ⟨body', r3, rfl, hB, hr3⟩ := parRedKids_cons_inv hr2
    cases parRedKids_nil_inv hr3
    rw [parRed_data0_inv htg]
    exact ⟨A', body', rfl, hA, hB⟩

private theorem parRed_coLam_inv {E : GlobalEnv} {U : UnfoldSet} {q : FIPGrade} {A body t : ABT}
    (h : ParRedABT E U (mkCoLam q A body) t) :
    ∃ A' body', t = mkCoLam q A' body' ∧ ParRedABT E U A A' ∧ ParRedABT E U body body' := by
  cases h with
  | congNode _ hk =>
    obtain ⟨tg', r1, rfl, htg, hr1⟩ := parRedKids_cons_inv hk
    obtain ⟨A', r2, rfl, hA, hr2⟩ := parRedKids_cons_inv hr1
    obtain ⟨body', r3, rfl, hB, hr3⟩ := parRedKids_cons_inv hr2
    cases parRedKids_nil_inv hr3
    rw [parRed_data0_inv htg]
    exact ⟨A', body', rfl, hA, hB⟩

private theorem parRed_upM0K_inv {E : GlobalEnv} {U : UnfoldSet} {P t : ABT}
    (h : ParRedABT E U (mkShift .upM0K P) t) :
    ∃ P', t = mkShift .upM0K P' ∧ ParRedABT E U P P' := by
  cases h with
  | congNode _ hk =>
    obtain ⟨P', r1, rfl, hP, hr1⟩ := parRedKids_cons_inv hk
    cases parRedKids_nil_inv hr1
    exact ⟨P', rfl, hP⟩

private theorem parRed_upM0L_inv {E : GlobalEnv} {U : UnfoldSet} {s t : ABT}
    (h : ParRedABT E U (mkShift .upM0L s) t) :
    ∃ s', t = mkShift .upM0L s' ∧ ParRedABT E U s s' := by
  cases h with
  | congNode _ hk =>
    obtain ⟨s', r1, rfl, hs, hr1⟩ := parRedKids_cons_inv hk
    cases parRedKids_nil_inv hr1
    exact ⟨s', rfl, hs⟩

private theorem parRed_ipair_raw_inv {E : GlobalEnv} {U : UnfoldSet} {T w p t : ABT}
    (h : ParRedABT E U (.node (.Isect .ipair) (.cons 0 T (.cons 0 (mkIPairInner w p) .nil))) t) :
    ∃ T' w' p',
      t = .node (.Isect .ipair) (.cons 0 T' (.cons 0 (mkIPairInner w' p') .nil)) ∧
      ParRedABT E U T T' ∧ ParRedABT E U w w' ∧ ParRedABT E U p p' := by
  cases h with
  | congNode _ hk =>
    obtain ⟨T', r1, rfl, hT, hr1⟩ := parRedKids_cons_inv hk
    obtain ⟨in', r2, rfl, hin, hr2⟩ := parRedKids_cons_inv hr1
    cases parRedKids_nil_inv hr2
    cases hin with
    | congNode _ hkIn =>
      obtain ⟨w', s1, rfl, hw, hs1⟩ := parRedKids_cons_inv hkIn
      obtain ⟨p', s2, rfl, hp, hs2⟩ := parRedKids_cons_inv hs1
      cases parRedKids_nil_inv hs2
      exact ⟨T', w', p', rfl, hT, hw, hp⟩

private theorem parRed_con0_inv {E : GlobalEnv} {U : UnfoldSet} {tag : Nat} {t : ABT}
    (h : ParRedABT E U (.node (.Con tag 0) .nil) t) :
    t = .node (.Con tag 0) .nil := by
  cases h with
  | congNode _ hk =>
    cases parRedKids_nil_inv hk
    rfl

private theorem parRed_refl_inv {E : GlobalEnv} {U : UnfoldSet} {A u t : ABT}
    (h : ParRedABT E U (mkRefl A u) t) :
    ∃ A' u', t = mkRefl A' u' ∧ ParRedABT E U A A' ∧ ParRedABT E U u u' := by
  cases h with
  | congNode _ hk =>
    obtain ⟨A', r1, rfl, hA, hr1⟩ := parRedKids_cons_inv hk
    obtain ⟨u', r2, rfl, hu, hr2⟩ := parRedKids_cons_inv hr1
    cases parRedKids_nil_inv hr2
    exact ⟨A', u', rfl, hA, hu⟩

private theorem parRed_con3_inv {E : GlobalEnv} {U : UnfoldSet} {tag : Nat} {A B a t : ABT}
    (h : ParRedABT E U (.node (.Con tag 3) (.cons 0 A (.cons 0 B (.cons 0 a .nil)))) t) :
    ∃ A' B' a', t = .node (.Con tag 3) (.cons 0 A' (.cons 0 B' (.cons 0 a' .nil))) ∧
      ParRedABT E U A A' ∧ ParRedABT E U B B' ∧ ParRedABT E U a a' := by
  cases h with
  | congNode _ hk =>
    obtain ⟨A', r1, rfl, hA, hr1⟩ := parRedKids_cons_inv hk
    obtain ⟨B', r2, rfl, hB, hr2⟩ := parRedKids_cons_inv hr1
    obtain ⟨a', r3, rfl, ha, hr3⟩ := parRedKids_cons_inv hr2
    cases parRedKids_nil_inv hr3
    exact ⟨A', B', a', rfl, hA, hB, ha⟩

private theorem parRed_pair_inv {E : GlobalEnv} {U : UnfoldSet} {tag : Nat} {A B a b t : ABT}
    (h : ParRedABT E U (.node (.Con tag 4) (.cons 0 A (.cons 0 (mkScope1 B) (.cons 0 a (.cons 0 b .nil))))) t) :
    ∃ A' B' a' b',
      t = .node (.Con tag 4) (.cons 0 A' (.cons 0 (mkScope1 B') (.cons 0 a' (.cons 0 b' .nil)))) ∧
      ParRedABT E U A A' ∧ ParRedABT E U B B' ∧ ParRedABT E U a a' ∧ ParRedABT E U b b' := by
  cases h with
  | congNode _ hk =>
    obtain ⟨A', r1, rfl, hA, hr1⟩ := parRedKids_cons_inv hk
    obtain ⟨sc', r2, rfl, hsc, hr2⟩ := parRedKids_cons_inv hr1
    obtain ⟨a', r3, rfl, ha, hr3⟩ := parRedKids_cons_inv hr2
    obtain ⟨b', r4, rfl, hb, hr4⟩ := parRedKids_cons_inv hr3
    cases parRedKids_nil_inv hr4
    obtain ⟨B', rfl, hB⟩ := parRed_scope1_inv hsc
    exact ⟨A', B', a', b', rfl, hA, hB, ha, hb⟩

theorem parRed_primLit_inv {E : GlobalEnv} {U : UnfoldSet} {w : UInt64} {t : ABT}
    (h : ParRedABT E U (mkPrimLit w) t) : t = mkPrimLit w := by
  cases h with
  | congNode _ hk =>
    cases parRedKids_nil_inv hk
    rfl

/-! ### Unified `completeDevHead_step`, `parRed_completeDev`, Takahashi Triangle, & Confluence -/

private theorem parRedKids_parts {E : GlobalEnv} {U : UnfoldSet}
    {k : Nat} {ks : List Nat} {a b : ABT} {x y : ScopedKids ks}
    (h : ParRedKids E U (.cons k a x) (.cons k b y)) :
    ParRedABT E U a b ∧ ParRedKids E U x y := by
  cases h with
  | cons _ ha hx => exact ⟨ha, hx⟩

private theorem lam_view (q : FIPGrade) (A B : ABT) :
    asLamBody? q (mkLam q A B) = some (A, B) := by
  cases q <;> rfl

private theorem coLam_view (q : FIPGrade) (A B : ABT) :
    asCoLamBody? q (mkCoLam q A B) = some (A, B) := by
  cases q <;> rfl

private theorem pair_view (q : FIPGrade) (A B a b : ABT) :
    asPairABT? (mkPair q A B a b) = some (q, A, B, a, b) := by
  cases q <;> rfl

/-- Unified head-development triangle lemma serving **both** `parRed_completeDev` (`ks₂ = ks₁`)
and `.congNode` inside `parRedABT_triangle` (`0` dependent `split` tactics!). -/
theorem completeDevHead_step {E : GlobalEnv} {U : UnfoldSet}
    (op : KernelOp) {ks₁ ks₂ : ScopedKids op.valence}
    (hk : ParRedKids E U ks₁ ks₂)
    (ihK : ParRedKids E U ks₂ (completeDevKids E U ks₁)) :
    ParRedABT E U (.node op ks₂) (completeDevHead E U op ks₁ (completeDevKids E U ks₁)) := by
  cases op with
  | Univ _ _ | Hom | Coh _ | Data _ _ | Con _ _ | Codata _ _ | Cocase _ | CertCut _ =>
    exact .congNode _ ihK
  | Obs sel ar =>
    cases ar with
    | zero => exact .congNode _ ihK
    | succ ar1 =>
      cases ar1 with
      | succ _ => exact .congNode _ ihK
      | zero =>
        obtain ⟨f₁, a₁, rfl⟩ := kids2_eq ks₁
        obtain ⟨f₂, r1, rfl, hf, hr1⟩ := parRedKids_cons_inv hk
        obtain ⟨a₂, r2, rfl, ha, hr2⟩ := parRedKids_cons_inv hr1
        cases parRedKids_nil_inv hr2
        simp only [completeDevKids] at ihK
        obtain ⟨ihf, ihs1⟩ := parRedKids_parts ihK
        obtain ⟨iha, _⟩ := parRedKids_parts ihs1
        change ParRedABT E U _ (developObs sel f₁ a₁ (completeDevABT E U f₁) (completeDevABT E U a₁))
        unfold developObs
        cases hD1 : decodeGradeAt 100 sel with
        | some q =>
          dsimp only
          cases hLam : asLamBody? q f₁ with
          | none => exact .congNode _ ihK
          | some pAB =>
            rcases pAB with ⟨A₁, B₁⟩
            have hfEq := eq_of_asLamBody hLam
            subst hfEq
            have hCdLam : asLamBody? q (completeDevABT E U (mkLam q A₁ B₁)) =
                some (completeDevABT E U A₁, completeDevABT E U B₁) := by
              exact lam_view q _ _
            rw [hCdLam]; dsimp only
            by_cases hSa : isSubstSafeABT a₁ = true
            · simp only [hSa, ↓reduceIte]
              have hSel := eq_of_decodeGradeAt hD1; subst hSel
              obtain ⟨A₂, B₂, rfl, _, _⟩ := parRed_lam_inv hf
              obtain ⟨_, Bcd, hEqCd, _, hB2_cd⟩ := parRed_lam_inv ihf
              injection hEqCd with _ h1; injection h1 with _ _ _ h2
              injection h2 with _ _ _ h3; injection h3 with _ _ hBcdEq _
              rw [← hBcdEq] at hB2_cd
              exact .betaApp q (ha.preserves_isSubstSafe hSa) hB2_cd iha
            · simp only [hSa, Bool.false_eq_true, ↓reduceIte]
              exact .congNode _ ihK
        | none =>
          dsimp only
          cases hD2 : decodeGradeAt 200 sel with
          | some q =>
            dsimp only
            cases hCoLam : asCoLamBody? q f₁ with
            | none => exact .congNode _ ihK
            | some pAB =>
              rcases pAB with ⟨A₁, B₁⟩
              have hfEq := eq_of_asCoLamBody hCoLam
              subst hfEq
              have hCdLam : asCoLamBody? q (completeDevABT E U (mkCoLam q A₁ B₁)) =
                  some (completeDevABT E U A₁, completeDevABT E U B₁) := by
                exact coLam_view q _ _
              rw [hCdLam]; dsimp only
              by_cases hSa : isSubstSafeABT a₁ = true
              · simp only [hSa, ↓reduceIte]
                have hSel := eq_of_decodeGradeAt hD2; subst hSel
                obtain ⟨A₂, B₂, rfl, _, _⟩ := parRed_coLam_inv hf
                obtain ⟨_, Bcd, hEqCd, _, hB2_cd⟩ := parRed_coLam_inv ihf
                injection hEqCd with _ h1; injection h1 with _ _ _ h2
                injection h2 with _ _ _ h3; injection h3 with _ _ hBcdEq _
                rw [← hBcdEq] at hB2_cd
                exact .betaCoApp q (ha.preserves_isSubstSafe hSa) hB2_cd iha
              · simp only [hSa, Bool.false_eq_true, ↓reduceIte]
                exact .congNode _ ihK
          | none => exact .congNode _ ihK
  | Cut pol =>
    obtain ⟨p₁, A₁, c₁, rfl⟩ := kids3_eq ks₁
    obtain ⟨p₂, r1, rfl, hp, hr1⟩ := parRedKids_cons_inv hk
    obtain ⟨A₂, r2, rfl, _, hr2⟩ := parRedKids_cons_inv hr1
    obtain ⟨c₂, r3, rfl, _, hr3⟩ := parRedKids_cons_inv hr2
    cases parRedKids_nil_inv hr3
    simp only [completeDevKids] at ihK
    obtain ⟨ihp, ihs1⟩ := parRedKids_parts ihK
    obtain ⟨_, ihs2⟩ := parRedKids_parts ihs1
    obtain ⟨ihc, _⟩ := parRedKids_parts ihs2
    change ParRedABT E U _ (developCut pol p₁ (completeDevABT E U p₁) (completeDevABT E U A₁) (completeDevABT E U c₁))
    unfold developCut
    by_cases hSp : isSubstSafeABT p₁ = true
    · simp only [hSp, ↓reduceIte]
      exact .betaCut pol (hp.preserves_isSubstSafe hSp) ihp ihc
    · simp only [hSp, Bool.false_eq_true, ↓reduceIte]
      exact .congNode _ ihK
  | Shift adj =>
    cases adj with
    | downM0K =>
      obtain ⟨in₁, rfl⟩ := kids1_eq ks₁
      obtain ⟨in₂, r1, rfl, hIn, hr1⟩ := parRedKids_cons_inv hk
      cases parRedKids_nil_inv hr1
      simp only [completeDevKids] at ihK
      obtain ⟨ihIn, _⟩ := parRedKids_parts ihK
      change ParRedABT E U _ (developK in₁ (completeDevABT E U in₁))
      unfold developK
      cases hUp : asShiftUpK? in₁ with
      | none => exact .congNode _ ihK
      | some P₁ =>
        have hEq := eq_of_asShiftUpK hUp; subst hEq
        have hCd : asShiftUpK? (completeDevABT E U (mkShift .upM0K P₁)) =
            some (completeDevABT E U P₁) := rfl
        rw [hCd]; dsimp only
        obtain ⟨P₂, rfl, _⟩ := parRed_upM0K_inv hIn
        obtain ⟨Pcd, hEqCd, hP2_cd⟩ := parRed_upM0K_inv ihIn
        injection hEqCd with _ h1; injection h1 with _ _ hPeq _
        rw [← hPeq] at hP2_cd
        exact .betaDownUpK hP2_cd
    | downM0L =>
      obtain ⟨in₁, rfl⟩ := kids1_eq ks₁
      obtain ⟨in₂, r1, rfl, hIn, hr1⟩ := parRedKids_cons_inv hk
      cases parRedKids_nil_inv hr1
      simp only [completeDevKids] at ihK
      obtain ⟨ihIn, _⟩ := parRedKids_parts ihK
      change ParRedABT E U _ (developL in₁ (completeDevABT E U in₁))
      unfold developL
      cases hUp : asShiftUpL? in₁ with
      | none => exact .congNode _ ihK
      | some T₁ =>
        have hEq := eq_of_asShiftUpL hUp; subst hEq
        have hCd : asShiftUpL? (completeDevABT E U (mkShift .upM0L T₁)) =
            some (completeDevABT E U T₁) := rfl
        rw [hCd]; dsimp only
        obtain ⟨T₂, rfl, _⟩ := parRed_upM0L_inv hIn
        obtain ⟨Tcd, hEqCd, hT2_cd⟩ := parRed_upM0L_inv ihIn
        injection hEqCd with _ h1; injection h1 with _ _ hTeq _
        rw [← hTeq] at hT2_cd
        exact .betaDownUpL hT2_cd
    | downPos | upNeg | downNeed | upConeed | upM0L | upM0K | upGM0 | boxDeLaM =>
      exact .congNode _ ihK
  | Isect form =>
    cases form with
    | ty | ipair => exact .congNode _ ihK
    | iprojL =>
      obtain ⟨m₁, rfl⟩ := kids1_eq ks₁
      obtain ⟨m₂, r1, rfl, hm, hr1⟩ := parRedKids_cons_inv hk
      cases parRedKids_nil_inv hr1
      simp only [completeDevKids] at ihK
      obtain ⟨ihm, _⟩ := parRedKids_parts ihK
      change ParRedABT E U _ (developLeft m₁ (completeDevABT E U m₁))
      unfold developLeft
      cases hIp : asIPairInner? m₁ with
      | none => exact .congNode _ ihK
      | some twp =>
        rcases twp with ⟨T₁, w₁, p₁⟩
        have hEq := eq_of_asIPairInner hIp; subst hEq
        have hCd : asIPairInner? (completeDevABT E U (.node (.Isect .ipair) (.cons 0 T₁ (.cons 0 (mkIPairInner w₁ p₁) .nil)))) =
            some (completeDevABT E U T₁, completeDevABT E U w₁, completeDevABT E U p₁) := rfl
        rw [hCd]; dsimp only
        obtain ⟨T₂, w₂, p₂, rfl, _, _, _⟩ := parRed_ipair_raw_inv hm
        obtain ⟨_, wcd, _, hEqCd, _, hw2_cd, _⟩ := parRed_ipair_raw_inv ihm
        injection hEqCd with _ h1; injection h1 with _ _ _ h2
        injection h2 with _ _ hIn _; injection hIn with _ h3
        injection h3 with _ _ hWeq _
        rw [← hWeq] at hw2_cd
        exact .betaIProjL hw2_cd
    | iprojR =>
      obtain ⟨m₁, rfl⟩ := kids1_eq ks₁
      obtain ⟨m₂, r1, rfl, hm, hr1⟩ := parRedKids_cons_inv hk
      cases parRedKids_nil_inv hr1
      simp only [completeDevKids] at ihK
      obtain ⟨ihm, _⟩ := parRedKids_parts ihK
      change ParRedABT E U _ (developRight m₁ (completeDevABT E U m₁))
      unfold developRight
      cases hIp : asIPairInner? m₁ with
      | none => exact .congNode _ ihK
      | some twp =>
        rcases twp with ⟨T₁, w₁, p₁⟩
        have hEq := eq_of_asIPairInner hIp; subst hEq
        have hCd : asIPairInner? (completeDevABT E U (.node (.Isect .ipair) (.cons 0 T₁ (.cons 0 (mkIPairInner w₁ p₁) .nil)))) =
            some (completeDevABT E U T₁, completeDevABT E U w₁, completeDevABT E U p₁) := rfl
        rw [hCd]; dsimp only
        obtain ⟨T₂, w₂, p₂, rfl, _, _, _⟩ := parRed_ipair_raw_inv hm
        obtain ⟨_, _, pcd, hEqCd, _, _, hp2_cd⟩ := parRed_ipair_raw_inv ihm
        injection hEqCd with _ h1; injection h1 with _ _ _ h2
        injection h2 with _ _ hIn _; injection hIn with _ h3
        injection h3 with _ _ _ h4; injection h4 with _ _ hPeq _
        rw [← hPeq] at hp2_cd
        exact .betaIProjR hp2_cd
  | ElimPos pol brs =>
    cases brs with
    | nil => exact .congNode _ ihK
    | cons b0 brs1 =>
      cases b0 with
      | zero =>
        cases brs1 with
        | nil =>
          cases pol with
          | need | coneed => exact .congNode _ ihK
          | pos =>
            obtain ⟨s₁, M₁, br₁, rfl⟩ := kids3_eq ks₁
            obtain ⟨s₂, r1, rfl, hs, hr1⟩ := parRedKids_cons_inv hk
            obtain ⟨M₂, r2, rfl, _, hr2⟩ := parRedKids_cons_inv hr1
            obtain ⟨br₂, r3, rfl, _, hr3⟩ := parRedKids_cons_inv hr2
            cases parRedKids_nil_inv hr3
            simp only [completeDevKids] at ihK
            obtain ⟨_, ihu1⟩ := parRedKids_parts ihK
            obtain ⟨_, ihu2⟩ := parRedKids_parts ihu1
            obtain ⟨ihBr, _⟩ := parRedKids_parts ihu2
            change ParRedABT E U _ (developUnit s₁ (completeDevABT E U s₁) (completeDevABT E U M₁) (completeDevABT E U br₁))
            unfold developUnit
            by_cases hSt : isStarABT s₁ = true
            · simp only [hSt, ↓reduceIte]
              have hsEq := eq_of_isStarABT hSt; subst hsEq
              rw [parRed_con0_inv hs]
              exact .iotaUnit ihBr
            · simp only [hSt, Bool.false_eq_true, ↓reduceIte]
              exact .congNode _ ihK
          | neg =>
            obtain ⟨s₁, M₁, br₁, rfl⟩ := kids3_eq ks₁
            obtain ⟨s₂, r1, rfl, hs, hr1⟩ := parRedKids_cons_inv hk
            obtain ⟨M₂, r2, rfl, _, hr2⟩ := parRedKids_cons_inv hr1
            obtain ⟨br₂, r3, rfl, _, hr3⟩ := parRedKids_cons_inv hr2
            cases parRedKids_nil_inv hr3
            simp only [completeDevKids] at ihK
            obtain ⟨_, ihu1⟩ := parRedKids_parts ihK
            obtain ⟨_, ihu2⟩ := parRedKids_parts ihu1
            obtain ⟨ihBr, _⟩ := parRedKids_parts ihu2
            change ParRedABT E U _ (developRefl s₁ (completeDevABT E U s₁) (completeDevABT E U M₁) (completeDevABT E U br₁))
            unfold developRefl
            cases hRf : asReflABT? s₁ with
            | none => exact .congNode _ ihK
            | some pAu =>
              rcases pAu with ⟨A₁, u₁⟩
              have hsEq := eq_of_asReflABT hRf; subst hsEq
              obtain ⟨A₂, u₂, rfl, _, _⟩ := parRed_refl_inv hs
              exact .iotaEqRefl ihBr
        | cons b1 brs2 =>
          cases b1 with
          | succ _ => exact .congNode _ ihK
          | zero =>
            cases brs2 with
            | cons _ _ => exact .congNode _ ihK
            | nil =>
              obtain ⟨s₁, M₁, t₁, f₁, rfl⟩ := kids4_eq ks₁
              obtain ⟨s₂, r1, rfl, hs, hr1⟩ := parRedKids_cons_inv hk
              obtain ⟨M₂, r2, rfl, _, hr2⟩ := parRedKids_cons_inv hr1
              obtain ⟨t₂, r3, rfl, _, hr3⟩ := parRedKids_cons_inv hr2
              obtain ⟨f₂, r4, rfl, _, hr4⟩ := parRedKids_cons_inv hr3
              cases parRedKids_nil_inv hr4
              simp only [completeDevKids] at ihK
              obtain ⟨_, ihu1⟩ := parRedKids_parts ihK
              obtain ⟨_, ihu2⟩ := parRedKids_parts ihu1
              obtain ⟨ihT, ihu3⟩ := parRedKids_parts ihu2
              obtain ⟨ihF, _⟩ := parRedKids_parts ihu3
              change ParRedABT E U _ (developBool pol s₁ (completeDevABT E U s₁) (completeDevABT E U M₁) (completeDevABT E U t₁) (completeDevABT E U f₁))
              unfold developBool
              cases hBl : asBoolABT? s₁ with
              | none => exact .congNode _ ihK
              | some b =>
                have hsEq := eq_of_asBoolABT hBl; subst hsEq
                cases b with
                | true =>
                  rw [parRed_con0_inv hs]
                  exact .iotaBoolTrue pol ihT
                | false =>
                  rw [parRed_con0_inv hs]
                  exact .iotaBoolFalse pol ihF
      | succ b0' =>
        cases b0' with
        | zero =>
          cases brs1 with
          | nil => exact .congNode _ ihK
          | cons b1 brs2 =>
            cases b1 with
            | zero => exact .congNode _ ihK
            | succ b1' =>
              cases b1' with
              | succ _ => exact .congNode _ ihK
              | zero =>
                cases brs2 with
                | cons _ _ => exact .congNode _ ihK
                | nil =>
                  obtain ⟨s₁, M₁, l₁, r₁, rfl⟩ := kids4_eq ks₁
                  obtain ⟨s₂, w1, rfl, hs, hw1⟩ := parRedKids_cons_inv hk
                  obtain ⟨M₂, w2, rfl, _, hw2⟩ := parRedKids_cons_inv hw1
                  obtain ⟨l₂, w3, rfl, _, hw3⟩ := parRedKids_cons_inv hw2
                  obtain ⟨r₂, w4, rfl, _, hw4⟩ := parRedKids_cons_inv hw3
                  cases parRedKids_nil_inv hw4
                  simp only [completeDevKids] at ihK
                  obtain ⟨ihs, ihu1⟩ := parRedKids_parts ihK
                  obtain ⟨_, ihu2⟩ := parRedKids_parts ihu1
                  obtain ⟨ihL, ihu3⟩ := parRedKids_parts ihu2
                  obtain ⟨ihR, _⟩ := parRedKids_parts ihu3
                  change ParRedABT E U _ (developSum pol s₁ (completeDevABT E U s₁) (completeDevABT E U M₁) (completeDevABT E U l₁) (completeDevABT E U r₁))
                  unfold developSum
                  cases hInl : asInlABT? s₁ with
                  | some tABa =>
                    rcases tABa with ⟨A₁, B₁, a₁⟩
                    have hsEq := eq_of_asInlABT hInl; subst hsEq
                    have hCd : asInlABT? (completeDevABT E U (mkInl A₁ B₁ a₁)) =
                        some (completeDevABT E U A₁, completeDevABT E U B₁, completeDevABT E U a₁) := rfl
                    rw [hCd]; dsimp only
                    by_cases hSa : isSubstSafeABT a₁ = true
                    · simp only [hSa, ↓reduceIte]
                      obtain ⟨A₂, B₂, a₂, rfl, _, _, ha⟩ := parRed_con3_inv hs
                      obtain ⟨_, _, acd, hEqCd, _, _, ha2_cd⟩ := parRed_con3_inv ihs
                      injection hEqCd with _ h1; injection h1 with _ _ _ h2
                      injection h2 with _ _ _ h3; injection h3 with _ _ haEq _
                      rw [← haEq] at ha2_cd
                      exact .iotaSumInl pol (ha.preserves_isSubstSafe hSa) ha2_cd ihL
                    · simp only [hSa, Bool.false_eq_true, ↓reduceIte]
                      exact .congNode _ ihK
                  | none =>
                    dsimp only
                    cases hInr : asInrABT? s₁ with
                    | none => exact .congNode _ ihK
                    | some tABb =>
                      rcases tABb with ⟨A₁, B₁, b₁⟩
                      have hsEq := eq_of_asInrABT hInr; subst hsEq
                      have hCd : asInrABT? (completeDevABT E U (mkInr A₁ B₁ b₁)) =
                          some (completeDevABT E U A₁, completeDevABT E U B₁, completeDevABT E U b₁) := rfl
                      rw [hCd]; dsimp only
                      by_cases hSb : isSubstSafeABT b₁ = true
                      · simp only [hSb, ↓reduceIte]
                        obtain ⟨A₂, B₂, b₂, rfl, _, _, hb⟩ := parRed_con3_inv hs
                        obtain ⟨_, _, bcd, hEqCd, _, _, hb2_cd⟩ := parRed_con3_inv ihs
                        injection hEqCd with _ h1; injection h1 with _ _ _ h2
                        injection h2 with _ _ _ h3; injection h3 with _ _ hbEq _
                        rw [← hbEq] at hb2_cd
                        exact .iotaSumInr pol (hb.preserves_isSubstSafe hSb) hb2_cd ihR
                      · simp only [hSb, Bool.false_eq_true, ↓reduceIte]
                        exact .congNode _ ihK
        | succ b0'' =>
          cases b0'' with
          | succ _ => exact .congNode _ ihK
          | zero =>
            cases brs1 with
            | cons _ _ => exact .congNode _ ihK
            | nil =>
              obtain ⟨s₁, M₁, bd₁, rfl⟩ := kids3_eq ks₁
              obtain ⟨s₂, w1, rfl, hs, hw1⟩ := parRedKids_cons_inv hk
              obtain ⟨M₂, w2, rfl, _, hw2⟩ := parRedKids_cons_inv hw1
              obtain ⟨bd₂, w3, rfl, _, hw3⟩ := parRedKids_cons_inv hw2
              cases parRedKids_nil_inv hw3
              simp only [completeDevKids] at ihK
              obtain ⟨ihs, ihu1⟩ := parRedKids_parts ihK
              obtain ⟨_, ihu2⟩ := parRedKids_parts ihu1
              obtain ⟨ihBd, _⟩ := parRedKids_parts ihu2
              change ParRedABT E U _ (developPair pol s₁ (completeDevABT E U s₁) (completeDevABT E U M₁) (completeDevABT E U bd₁))
              unfold developPair
              cases hPr : asPairABT? s₁ with
              | none => exact .congNode _ ihK
              | some tqABab =>
                rcases tqABab with ⟨q, A₁, B₁, a₁, b₁⟩
                have hsEq := eq_of_asPairABT hPr; subst hsEq
                have hCd : asPairABT? (completeDevABT E U (mkPair q A₁ B₁ a₁ b₁)) =
                    some (q, completeDevABT E U A₁, completeDevABT E U B₁,
                          completeDevABT E U a₁, completeDevABT E U b₁) := by
                  exact pair_view q _ _ _ _
                rw [hCd]; dsimp only
                by_cases hSab : (isSubstSafeABT a₁ && isSubstSafeABT b₁) = true
                · simp only [hSab, ↓reduceIte]
                  simp only [Bool.and_eq_true] at hSab
                  obtain ⟨A₂, B₂, a₂, b₂, rfl, _, _, ha, hb⟩ := parRed_pair_inv hs
                  obtain ⟨_, _, acd, bcd, hEqCd, _, _, ha2_cd, hb2_cd⟩ := parRed_pair_inv ihs
                  injection hEqCd with _ h1; injection h1 with _ _ _ h2
                  injection h2 with _ _ _ h3; injection h3 with _ _ haEq h4
                  injection h4 with _ _ hbEq _
                  rw [← haEq] at ha2_cd; rw [← hbEq] at hb2_cd
                  exact .iotaLetPair pol q (ha.preserves_isSubstSafe hSab.1)
                    (hb.preserves_isSubstSafe hSab.2) ha2_cd hb2_cd ihBd
                · simp only [hSab, Bool.false_eq_true, ↓reduceIte]
                  exact .congNode _ ihK
  | Prim64 prim =>
    cases prim with
    | lit _ => exact .congNode _ ihK
    | bin bop =>
      obtain ⟨a₁, b₁, rfl⟩ := kids2_eq ks₁
      obtain ⟨a₂, r1, rfl, ha, hr1⟩ := parRedKids_cons_inv hk
      obtain ⟨b₂, r2, rfl, hb, hr2⟩ := parRedKids_cons_inv hr1
      cases parRedKids_nil_inv hr2
      change ParRedABT E U _ (developBin bop a₁ b₁ (completeDevABT E U a₁) (completeDevABT E U b₁))
      unfold developBin
      cases hL1 : asPrimLitABT? a₁ with
      | none => exact .congNode _ ihK
      | some w₁ =>
        have haEq := eq_of_asPrimLitABT hL1; subst haEq
        cases hL2 : asPrimLitABT? b₁ with
        | none => exact .congNode _ ihK
        | some w₂ =>
          have hbEq := eq_of_asPrimLitABT hL2; subst hbEq
          rw [parRed_primLit_inv ha, parRed_primLit_inv hb]
          exact .prim64Bin bop w₁ w₂
  | Const sym =>
    rw [kids0_eq ks₁] at hk ihK ⊢
    rw [parRedKids_nil_inv hk]
    change ParRedABT E U _ (developConst E U sym)
    unfold developConst
    cases hDef : E sym.id with
    | none => exact .congNode _ .nil
    | some entry =>
      rcases entry with ⟨body, envSealed⟩
      dsimp only
      by_cases hOk : ((if envSealed then U sym.id else true) && !(summaryOf body).looseB && isSubstSafeABT body) = true
      · simp only [hOk, ↓reduceIte]
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hOk
        exact .deltaConst sym body envSealed hDef hOk.1.2 hOk.2 hOk.1.1
      · simp only [hOk, Bool.false_eq_true, ↓reduceIte]
        exact .congNode _ .nil

end Aurora.Core.DependentTyping

end
