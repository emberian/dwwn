module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.DependentTyping.Grades
public import Aurora.Core.JudgeSpec.ConvDag
import all Aurora.Core.ABTAndCAM.Kernel
import all Aurora.Core.ModesAndGrades

public section

namespace Aurora.Core.DependentTyping

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Judge

/-- Canonical environment-owned global declaration table (`Judge.GlobalEnv`). -/
abbrev GlobalEnv := Aurora.Core.Judge.GlobalEnv

/-! ## 4. Operational Reduction (`StepABT`), Confluent Parallel Reduction (`ParRedABT`), & `ConvABT` -/

/-- Polarized small-step operational reduction on `ABT(KernelOp)`. -/
inductive StepABT (E : GlobalEnv) (U : UnfoldSet) : ABT → ABT → Prop where
  | betaApp (q : FIPGrade) (A body a : ABT) (hSafe : isSubstSafeABT a = true) :
      StepABT E U (mkApp q (mkLam q A body) a) (substAt 0 a body)
  | betaCoApp (q : FIPGrade) (negA body th : ABT) (hSafe : isSubstSafeABT th = true) :
      StepABT E U (mkCoApp q (mkCoLam q negA body) th) (substAt 0 th body)
  | betaCutPos (pol : SysDPolarity) (v A consBody : ABT)
      (hPos : pol.isProducerFocused = true) (hVal : isInertValABT v = true)
      (hSafe : isSubstSafeABT v = true) :
      StepABT E U (mkCut pol v A consBody) (substAt 0 v consBody)
  /-- Producer focus is an evaluation context only until the value gate opens. -/
  | cutProd {pol : SysDPolarity} {p p' A c : ABT}
      (hPos : pol.isProducerFocused = true) (hWork : isInertValABT p = false)
      (h : StepABT E U p p') :
      StepABT E U (mkCut pol p A c) (mkCut pol p' A c)
  | betaCutNeg (pol : SysDPolarity) (p A consBody : ABT)
      (hNeg : pol.isProducerFocused = false) (hSafe : isSubstSafeABT p = true) :
      StepABT E U (mkCut pol p A consBody) (substAt 0 p consBody)
  | betaDownUpK (P : ABT) :
      StepABT E U (mkShift .downM0K (mkShift .upM0K P)) P
  | betaDownUpL (t : ABT) :
      StepABT E U (mkShift .downM0L (mkShift .upM0L t)) t
  | betaIProjL (A B w p : ABT) :
      StepABT E U (mkIProjL (mkIPair A B w p)) w
  | betaIProjR (A B w p : ABT) :
      StepABT E U (mkIProjR (mkIPair A B w p)) p
  | iotaUnit (M starBr : ABT) :
      StepABT E U (mkUnitElim mkStar M starBr) starBr
  | iotaEqRefl (A u M reflBr : ABT) :
      StepABT E U (mkEqElim (mkRefl A u) M reflBr) reflBr
  | iotaBoolTrue (pol : SysDPolarity) (M tBr fBr : ABT) :
      StepABT E U (mkBoolElim pol (mkBool true) M tBr fBr) tBr
  | iotaBoolFalse (pol : SysDPolarity) (M tBr fBr : ABT) :
      StepABT E U (mkBoolElim pol (mkBool false) M tBr fBr) fBr
  | iotaSumInl (pol : SysDPolarity) (A B a M lBr rBr : ABT) (hSafe : isSubstSafeABT a = true) :
      StepABT E U (mkSumElim pol (mkInl A B a) M lBr rBr) (substAt 0 a lBr)
  | iotaSumInr (pol : SysDPolarity) (A B b M lBr rBr : ABT) (hSafe : isSubstSafeABT b = true) :
      StepABT E U (mkSumElim pol (mkInr A B b) M lBr rBr) (substAt 0 b rBr)
  | iotaLetPair (pol : SysDPolarity) (q : FIPGrade) (A B a b M body : ABT)
      (hSafeA : isSubstSafeABT a = true) (hSafeB : isSubstSafeABT b = true) :
      StepABT E U (mkLetPair pol (mkPair q A B a b) M body) (subst2ABT a b body)
  | prim64Bin (op : BinPrim64) (w₁ w₂ : UInt64) :
      StepABT E U (mkPrimBin op (mkPrimLit w₁) (mkPrimLit w₂)) (mkPrimLit (op.eval w₁ w₂))
  | deltaConst (sym : SymRef) (body : ABT) (envSealed : Bool)
      (hDef : E sym.id = some (body, envSealed))
      (hClosed : (summaryOf body).looseB = false)
      (hSafe : isSubstSafeABT body = true)
      (hAllowed : (if envSealed then U sym.id else true) = true) :
      StepABT E U (.node (.Const sym) .nil) body
  | appFun {q : FIPGrade} {f f' a : ABT} (h : StepABT E U f f') :
      StepABT E U (mkApp q f a) (mkApp q f' a)
  | coAppFun {q : FIPGrade} {f f' a : ABT} (h : StepABT E U f f') :
      StepABT E U (mkCoApp q f a) (mkCoApp q f' a)
  | iprojLCong {m m' : ABT} (h : StepABT E U m m') :
      StepABT E U (mkIProjL m) (mkIProjL m')
  | boolElimScrut {pol : SysDPolarity} {s s' M tBr fBr : ABT}
      (h : StepABT E U s s') (hSafe : isSubstSafeABT s' = true) :
      StepABT E U (mkBoolElim pol s M tBr fBr) (mkBoolElim pol s' M tBr fBr)
  | primBinL {op : BinPrim64} {a a' b : ABT} (h : StepABT E U a a') :
      StepABT E U (mkPrimBin op a b) (mkPrimBin op a' b)
  | primBinR {op : BinPrim64} {a b b' : ABT} (h : StepABT E U b b') :
      StepABT E U (mkPrimBin op a b) (mkPrimBin op a b')

mutual
  /-- Orthogonal one-step parallel $\beta\delta\iota$-reduction on `ABT(KernelOp)`. -/
  inductive ParRedABT (E : GlobalEnv) (U : UnfoldSet) : ABT → ABT → Prop where
    | bvar (i : Nat) : ParRedABT E U (.bvar i) (.bvar i)
    | congNode (op : KernelOp) {ks₁ ks₂ : ScopedKids op.valence}
        (hKids : ParRedKids E U ks₁ ks₂) :
        ParRedABT E U (.node op ks₁) (.node op ks₂)
    | betaApp (q : FIPGrade) {A body body' a a' : ABT}
        (hSafe : isSubstSafeABT a = true)
        (hBody : ParRedABT E U body body')
        (hArg : ParRedABT E U a a') :
        ParRedABT E U (mkApp q (mkLam q A body) a) (substAt 0 a' body')
    | betaCoApp (q : FIPGrade) {negA body body' th th' : ABT}
        (hSafe : isSubstSafeABT th = true)
        (hBody : ParRedABT E U body body')
        (hArg : ParRedABT E U th th') :
        ParRedABT E U (mkCoApp q (mkCoLam q negA body) th) (substAt 0 th' body')
    | betaCut (pol : SysDPolarity) {p p' A consBody consBody' : ABT}
        (hSafe : isSubstSafeABT p = true)
        (hProd : ParRedABT E U p p')
        (hCons : ParRedABT E U consBody consBody') :
        ParRedABT E U (mkCut pol p A consBody) (substAt 0 p' consBody')
    | betaDownUpK {P P' : ABT} (hP : ParRedABT E U P P') :
        ParRedABT E U (mkShift .downM0K (mkShift .upM0K P)) P'
    | betaDownUpL {t t' : ABT} (ht : ParRedABT E U t t') :
        ParRedABT E U (mkShift .downM0L (mkShift .upM0L t)) t'
    | betaIProjL {T w w' p : ABT} (hw : ParRedABT E U w w') :
        ParRedABT E U
          (mkIProjL (.node (.Isect .ipair) (.cons 0 T (.cons 0 (mkIPairInner w p) .nil))))
          w'
    | betaIProjR {T w p p' : ABT} (hp : ParRedABT E U p p') :
        ParRedABT E U
          (mkIProjR (.node (.Isect .ipair) (.cons 0 T (.cons 0 (mkIPairInner w p) .nil))))
          p'
    | iotaUnit {M starBr starBr' : ABT} (hBr : ParRedABT E U starBr starBr') :
        ParRedABT E U (mkUnitElim mkStar M starBr) starBr'
    | iotaEqRefl {A u M reflBr reflBr' : ABT} (hBr : ParRedABT E U reflBr reflBr') :
        ParRedABT E U (mkEqElim (mkRefl A u) M reflBr) reflBr'
    | iotaBoolTrue (pol : SysDPolarity) {M tBr tBr' fBr : ABT}
        (hT : ParRedABT E U tBr tBr') :
        ParRedABT E U (mkBoolElim pol (mkBool true) M tBr fBr) tBr'
    | iotaBoolFalse (pol : SysDPolarity) {M tBr fBr fBr' : ABT}
        (hF : ParRedABT E U fBr fBr') :
        ParRedABT E U (mkBoolElim pol (mkBool false) M tBr fBr) fBr'
    | iotaSumInl (pol : SysDPolarity) {A B a a' M lBr lBr' rBr : ABT}
        (hSafe : isSubstSafeABT a = true)
        (ha : ParRedABT E U a a') (hl : ParRedABT E U lBr lBr') :
        ParRedABT E U (mkSumElim pol (mkInl A B a) M lBr rBr) (substAt 0 a' lBr')
    | iotaSumInr (pol : SysDPolarity) {A B b b' M lBr rBr rBr' : ABT}
        (hSafe : isSubstSafeABT b = true)
        (hb : ParRedABT E U b b') (hr : ParRedABT E U rBr rBr') :
        ParRedABT E U (mkSumElim pol (mkInr A B b) M lBr rBr) (substAt 0 b' rBr')
    | iotaLetPair (pol : SysDPolarity) (q : FIPGrade) {A B a a' b b' M body body' : ABT}
        (hSafeA : isSubstSafeABT a = true) (hSafeB : isSubstSafeABT b = true)
        (ha : ParRedABT E U a a') (hb : ParRedABT E U b b') (hBody : ParRedABT E U body body') :
        ParRedABT E U (mkLetPair pol (mkPair q A B a b) M body) (subst2ABT a' b' body')
    | prim64Bin (op : BinPrim64) (w₁ w₂ : UInt64) :
        ParRedABT E U (mkPrimBin op (mkPrimLit w₁) (mkPrimLit w₂)) (mkPrimLit (op.eval w₁ w₂))
    | deltaConst (sym : SymRef) (body : ABT) (envSealed : Bool)
        (hDef : E sym.id = some (body, envSealed))
        (hClosed : (summaryOf body).looseB = false)
        (hSafe : isSubstSafeABT body = true)
        (hAllowed : (if envSealed then U sym.id else true) = true) :
        ParRedABT E U (.node (.Const sym) .nil) body

  inductive ParRedKids (E : GlobalEnv) (U : UnfoldSet) :
      {ks : List Nat} → ScopedKids ks → ScopedKids ks → Prop where
    | nil : ParRedKids E U .nil .nil
    | cons (k : Nat) {ks : List Nat} {b₁ b₂ : ABT} {r₁ r₂ : ScopedKids ks}
        (hHead : ParRedABT E U b₁ b₂)
        (hTail : ParRedKids E U r₁ r₂) :
        ParRedKids E U (.cons k b₁ r₁) (.cons k b₂ r₂)
end

mutual
  theorem ParRedABT.refl {E : GlobalEnv} {U : UnfoldSet} : (t : ABT) → ParRedABT E U t t
    | .bvar i => .bvar i
    | .node op kids => .congNode op (ParRedKids.refl kids)

  theorem ParRedKids.refl {E : GlobalEnv} {U : UnfoldSet} :
      {ks : List Nat} → (kids : ScopedKids ks) → ParRedKids E U kids kids
    | _, .nil => .nil
    | _, .cons k b r => .cons k (ParRedABT.refl b) (ParRedKids.refl r)
end

inductive ParStepsABT (E : GlobalEnv) (U : UnfoldSet) : ABT → ABT → Prop where
  | refl (t : ABT) : ParStepsABT E U t t
  | step {a b c : ABT} : ParRedABT E U a b → ParStepsABT E U b c → ParStepsABT E U a c

theorem ParStepsABT.single {E : GlobalEnv} {U : UnfoldSet} {a b : ABT}
    (h : ParRedABT E U a b) : ParStepsABT E U a b :=
  .step h (.refl b)

theorem ParStepsABT.trans {E : GlobalEnv} {U : UnfoldSet} {a b c : ABT}
    (h₁ : ParStepsABT E U a b) (h₂ : ParStepsABT E U b c) : ParStepsABT E U a c := by
  induction h₁ with
  | refl _ => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

@[expose] def ConvABT (E : GlobalEnv) (U : UnfoldSet) (A B : ABT) : Prop :=
  ∃ C : ABT, ParStepsABT E U A C ∧ ParStepsABT E U B C

theorem ConvABT.refl {E : GlobalEnv} {U : UnfoldSet} (t : ABT) : ConvABT E U t t :=
  ⟨t, .refl t, .refl t⟩

theorem ConvABT.symm {E : GlobalEnv} {U : UnfoldSet} {a b : ABT}
    (h : ConvABT E U a b) : ConvABT E U b a :=
  let ⟨C, h₁, h₂⟩ := h; ⟨C, h₂, h₁⟩

/-- On open as well as closed producers, a focused cut can only advance
the producer or substitute an inert, substitution-safe value. -/
theorem StepABT.focusedCut_iff {E : GlobalEnv} {U : UnfoldSet}
    {pol : SysDPolarity} {p A c t : ABT} (focus : pol.isProducerFocused = true) :
    StepABT E U (mkCut pol p A c) t ↔
      (isInertValABT p = false ∧ ∃ p', StepABT E U p p' ∧ t = mkCut pol p' A c) ∨
      (isInertValABT p = true ∧ isSubstSafeABT p = true ∧ t = substAt 0 p c) := by
  constructor
  · intro h
    cases h with
    | cutProd _ hv hs => exact .inl ⟨hv, _, hs, rfl⟩
    | betaCutPos _ _ _ _ _ hv hs => exact .inr ⟨hv, hs, rfl⟩
    | betaCutNeg _ _ _ _ hn _ => rw [focus] at hn; contradiction
  · rintro (⟨hv, p', hs, rfl⟩ | ⟨hv, hs, rfl⟩)
    · exact .cutProd focus hv hs
    · exact .betaCutPos pol p A c focus hv hs

theorem StepABT.toParRed {E : GlobalEnv} {U : UnfoldSet} {a b : ABT}
    (h : StepABT E U a b) : ParRedABT E U a b := by
  induction h with
  | betaApp q A body a hS => exact .betaApp q hS (.refl body) (.refl a)
  | betaCoApp q negA body th hS => exact .betaCoApp q hS (.refl body) (.refl th)
  | betaCutPos pol v A consBody _ _ hS => exact .betaCut pol hS (.refl v) (.refl consBody)
  | cutProd _ _ _ ih =>
    exact .congNode _ (.cons 0 ih (.cons 0 (.refl _) (.cons 1 (.refl _) .nil)))
  | betaCutNeg pol p A consBody _ hS => exact .betaCut pol hS (.refl p) (.refl consBody)
  | betaDownUpK P => exact .betaDownUpK (.refl P)
  | betaDownUpL t => exact .betaDownUpL (.refl t)
  | betaIProjL A B w p => exact .betaIProjL (.refl w)
  | betaIProjR A B w p => exact .betaIProjR (.refl p)
  | iotaUnit M starBr => exact .iotaUnit (.refl starBr)
  | iotaEqRefl A u M reflBr => exact .iotaEqRefl (.refl reflBr)
  | iotaBoolTrue pol M tBr fBr => exact .iotaBoolTrue pol (.refl tBr)
  | iotaBoolFalse pol M tBr fBr => exact .iotaBoolFalse pol (.refl fBr)
  | iotaSumInl pol A B a M lBr rBr hS => exact .iotaSumInl pol hS (.refl a) (.refl lBr)
  | iotaSumInr pol A B b M lBr rBr hS => exact .iotaSumInr pol hS (.refl b) (.refl rBr)
  | iotaLetPair pol q A B a b M body hSa hSb =>
    exact .iotaLetPair pol q hSa hSb (.refl a) (.refl b) (.refl body)
  | prim64Bin op w₁ w₂ => exact .prim64Bin op w₁ w₂
  | deltaConst sym body envSealed hDef hCl hS hAllow =>
    exact .deltaConst sym body envSealed hDef hCl hS hAllow
  | appFun _ ih => exact .congNode _ (.cons 0 ih (.cons 0 (.refl _) .nil))
  | coAppFun _ ih => exact .congNode _ (.cons 0 ih (.cons 0 (.refl _) .nil))
  | iprojLCong _ ih => exact .congNode _ (.cons 0 ih .nil)
  | boolElimScrut _ _ ih =>
    exact .congNode _ (.cons 0 ih (.cons 1 (.refl _) (.cons 0 (.refl _) (.cons 0 (.refl _) .nil))))
  | primBinL _ ih => exact .congNode _ (.cons 0 ih (.cons 0 (.refl _) .nil))
  | primBinR _ ih => exact .congNode _ (.cons 0 (.refl _) (.cons 0 ih .nil))

theorem StepABT.toConv {E : GlobalEnv} {U : UnfoldSet} {a b : ABT}
    (h : StepABT E U a b) : ConvABT E U a b :=
  ⟨b, .single h.toParRed, .refl b⟩

/-! ### Closure of `ParRedABT` Under `isSubstSafeABT`, Renaming, & Parallel Substitution -/

mutual
  theorem ParRedABT.preserves_isSubstSafe {E : GlobalEnv} {U : UnfoldSet} {a b : ABT} :
      ParRedABT E U a b → isSubstSafeABT a = true → isSubstSafeABT b = true
    | .bvar _, h => h
    | .congNode op hk, h => by
      unfold isSubstSafeABT at h ⊢
      cases hH : isSubstSafeHead op with
      | some b => rw [hH] at h; exact h
      | none => rw [hH] at h; exact ParRedKids.preserves_isSubstSafe hk h
    | .betaApp q (A := A₀) (body := B₀) hSa hBody hArg, h => by
      have hLam : isSubstSafeABT (mkLam q A₀ B₀) = true := by
        simp only [mkApp, isSubstSafeABT, isSubstSafeHead, isSubstSafeKids, Bool.and_eq_true] at h
        exact h.1
      have hB0 : isSubstSafeABT B₀ = true := by
        change isSubstSafeKids (.cons 0 (mkGradeTagNode 100 q) (.cons 0 A₀ (.cons 1 B₀ .nil))) = true at hLam
        simp only [isSubstSafeKids, Bool.and_eq_true] at hLam
        exact hLam.2.2.1
      exact isSubstSafe_substAt 0 (ParRedABT.preserves_isSubstSafe hArg hSa)
        (ParRedABT.preserves_isSubstSafe hBody hB0)
    | .betaCoApp q (negA := A₀) (body := B₀) hSa hBody hArg, h => by
      have hLam : isSubstSafeABT (mkCoLam q A₀ B₀) = true := by
        simp only [mkCoApp, isSubstSafeABT, isSubstSafeHead, isSubstSafeKids, Bool.and_eq_true] at h
        exact h.1
      have hB0 : isSubstSafeABT B₀ = true := by
        change isSubstSafeKids (.cons 0 (mkGradeTagNode 200 q) (.cons 0 A₀ (.cons 1 B₀ .nil))) = true at hLam
        simp only [isSubstSafeKids, Bool.and_eq_true] at hLam
        exact hLam.2.2.1
      exact isSubstSafe_substAt 0 (ParRedABT.preserves_isSubstSafe hArg hSa)
        (ParRedABT.preserves_isSubstSafe hBody hB0)
    | .betaCut _ hSp hProd hCons, h => by
      simp only [mkCut, isSubstSafeABT, isSubstSafeHead, isSubstSafeKids, Bool.and_eq_true] at h
      exact isSubstSafe_substAt 0 (ParRedABT.preserves_isSubstSafe hProd hSp)
        (ParRedABT.preserves_isSubstSafe hCons h.2.2.1)
    | .betaDownUpK _, h => by cases h
    | .betaDownUpL ht, h => by
      simp only [mkShift, isSubstSafeABT, isSubstSafeKids, Bool.and_true] at h
      exact ParRedABT.preserves_isSubstSafe ht h
    | .betaIProjL hw, h => by
      simp only [mkIProjL, mkIPairInner, isSubstSafeABT, isSubstSafeHead, isSubstSafeKids, Bool.and_eq_true] at h
      exact ParRedABT.preserves_isSubstSafe hw h.1.2.1.1
    | .betaIProjR hp, h => by
      simp only [mkIProjR, mkIPairInner, isSubstSafeABT, isSubstSafeHead, isSubstSafeKids, Bool.and_eq_true] at h
      exact ParRedABT.preserves_isSubstSafe hp h.1.2.1.2.1
    | .iotaUnit hBr, h => by
      simp only [mkUnitElim, isSubstSafeABT, isSubstSafeHead, isSubstSafeKids, Bool.and_eq_true] at h
      exact ParRedABT.preserves_isSubstSafe hBr h.2.2.1
    | .iotaEqRefl hBr, h => by
      simp only [mkEqElim, isSubstSafeABT, isSubstSafeHead, isSubstSafeKids, Bool.and_eq_true] at h
      exact ParRedABT.preserves_isSubstSafe hBr h.2.2.1
    | .iotaBoolTrue _ hT, h => by
      simp only [mkBoolElim, isSubstSafeABT, isSubstSafeHead, isSubstSafeKids, Bool.and_eq_true] at h
      exact ParRedABT.preserves_isSubstSafe hT h.2.2.1
    | .iotaBoolFalse _ hF, h => by
      simp only [mkBoolElim, isSubstSafeABT, isSubstSafeHead, isSubstSafeKids, Bool.and_eq_true] at h
      exact ParRedABT.preserves_isSubstSafe hF h.2.2.2.1
    | .iotaSumInl _ hSa ha hl, h => by
      simp only [mkSumElim, isSubstSafeABT, isSubstSafeHead, isSubstSafeKids, Bool.and_eq_true] at h
      exact isSubstSafe_substAt 0 (ParRedABT.preserves_isSubstSafe ha hSa)
        (ParRedABT.preserves_isSubstSafe hl h.2.2.1)
    | .iotaSumInr _ hSb hb hr, h => by
      simp only [mkSumElim, isSubstSafeABT, isSubstSafeHead, isSubstSafeKids, Bool.and_eq_true] at h
      exact isSubstSafe_substAt 0 (ParRedABT.preserves_isSubstSafe hb hSb)
        (ParRedABT.preserves_isSubstSafe hr h.2.2.2.1)
    | .iotaLetPair _ _ hSa hSb ha hb hBody, h => by
      simp only [mkLetPair, isSubstSafeABT, isSubstSafeHead, isSubstSafeKids, Bool.and_eq_true] at h
      exact isSubstSafe_substAt 0 (ParRedABT.preserves_isSubstSafe hb hSb)
        (isSubstSafe_substAt 1 (ParRedABT.preserves_isSubstSafe ha hSa)
          (ParRedABT.preserves_isSubstSafe hBody h.2.2.1))
    | .prim64Bin _ _ _, _ => rfl
    | .deltaConst _ _ _ _ _ hSafe _, _ => hSafe

  theorem ParRedKids.preserves_isSubstSafe {E : GlobalEnv} {U : UnfoldSet}
      {ks : List Nat} {k₁ k₂ : ScopedKids ks} :
      ParRedKids E U k₁ k₂ → isSubstSafeKids k₁ = true → isSubstSafeKids k₂ = true
    | .nil, _ => rfl
    | .cons _ hb hr, h => by
      simp only [isSubstSafeKids, Bool.and_eq_true] at h ⊢
      exact ⟨ParRedABT.preserves_isSubstSafe hb h.1, ParRedKids.preserves_isSubstSafe hr h.2⟩
end

theorem closed_rename_eq (ξ : Nat → Nat) {t : ABT} (hCl : (summaryOf t).looseB = false) :
    rename ξ t = t := by
  have hSub : rename ξ t = subst (fun i => .bvar (ξ i)) t := by
    rw [← subst_id (rename ξ t), subst_rename]
  rw [hSub]
  exact closed_subst_bypass _ t hCl

theorem rename_substAt0_comm (ξ : Nat → Nat) (a body : ABT) :
    rename ξ (substAt 0 a body) = substAt 0 (rename ξ a) (rename (liftRen 1 ξ) body) := by
  unfold substAt
  rw [rename_subst, subst_rename]
  apply subst_ext
  intro i
  cases i with
  | zero =>
    simp only [substAtEnv, Nat.lt_irrefl, ↓reduceIte, liftRen, Nat.zero_lt_one]
    rw [rename_add_zero, rename_add_zero]
  | succ j =>
    have hnl : ¬ (j + 1 < 0) := by omega
    have hne : j + 1 ≠ 0 := by omega
    have hnl1 : ¬ (j + 1 < 1) := by omega
    have hnl2 : ¬ (ξ j + 1 < 0) := by omega
    have hne2 : ξ j + 1 ≠ 0 := by omega
    simp only [substAtEnv, liftRen, hnl, hne, hnl1, hnl2, hne2, ↓reduceIte, Nat.add_sub_cancel, rename]

private theorem rename_subst2_comm (ξ : Nat → Nat) (a b body : ABT) :
    rename ξ (subst2ABT a b body) =
      subst2ABT (rename ξ a) (rename ξ b) (rename (liftRen 2 ξ) body) := by
  unfold subst2ABT
  rw [rename_substAt0_comm]
  congr 1
  unfold substAt
  rw [rename_subst, subst_rename]
  apply subst_ext
  intro i
  cases i with
  | zero => simp [substAtEnv, liftRen, rename]
  | succ j =>
    cases j with
    | zero =>
      simp only [substAtEnv, show ¬ (1 < 1) by decide, ↓reduceIte,
        liftRen, show 1 < 2 by decide, rename_rename]
      apply rename_ext
      intro x
      have hnl : ¬ (x + 1 < 1) := by omega
      simp only [hnl, ↓reduceIte, Nat.add_sub_cancel]
    | succ k =>
      have h1 : ¬ (k + 2 < 1) := by omega
      have h2 : k + 2 ≠ 1 := by omega
      have h3 : ¬ (k + 2 < 2) := by omega
      have h4 : ¬ (ξ k + 2 < 1) := by omega
      have h5 : ξ k + 2 ≠ 1 := by omega
      have h6 : ¬ (k + 1 < 1) := by omega
      have hsub1 : (k + 2) - 1 = k + 1 := rfl
      have hsub2 : (k + 2) - 2 = k := rfl
      have hsub3 : (ξ k + 2) - 1 = ξ k + 1 := rfl
      simp only [substAtEnv, liftRen, h1, h2, h3, h4, h5, h6, ↓reduceIte, hsub1, hsub2, hsub3,
        Nat.add_sub_cancel, rename]

theorem subst_substAt0_comm (σ : Nat → ABT) (a body : ABT) :
    subst σ (substAt 0 a body) = substAt 0 (subst σ a) (subst (liftSubst 1 σ) body) := by
  unfold substAt
  rw [subst_subst, subst_subst]
  apply subst_ext
  intro i
  cases i with
  | zero =>
    simp only [substAtEnv, Nat.lt_irrefl, ↓reduceIte, liftSubst, Nat.zero_lt_one, subst]
    rw [rename_add_zero, rename_add_zero]
  | succ j =>
    have hnl : ¬ (j + 1 < 0) := by omega
    have hne : j + 1 ≠ 0 := by omega
    have hnl1 : ¬ (j + 1 < 1) := by omega
    simp only [substAtEnv, hnl, hne, ↓reduceIte, Nat.add_sub_cancel, liftSubst, hnl1, subst_rename, subst]
    refine ((subst_ext (σ j) ?_).trans (subst_id (σ j))).symm
    intro k
    have hnlk : ¬ (k + 1 < 0) := by omega
    have hnek : k + 1 ≠ 0 := by omega
    simp only [hnlk, hnek, ↓reduceIte]

private theorem subst_subst2_comm (σ : Nat → ABT) (a b body : ABT) :
    subst σ (subst2ABT a b body) =
      subst2ABT (subst σ a) (subst σ b) (subst (liftSubst 2 σ) body) := by
  unfold subst2ABT
  rw [subst_substAt0_comm]
  congr 1
  unfold substAt
  rw [subst_subst, subst_subst]
  apply subst_ext
  intro i
  cases i with
  | zero => simp [substAtEnv, liftSubst, subst]
  | succ j =>
    cases j with
    | zero =>
      have hL : subst (liftSubst 1 σ) (substAtEnv 1 a 1) = rename (· + 1) (subst σ a) := by
        change subst (liftSubst 1 σ) (rename (· + 1) a) = rename (· + 1) (subst σ a)
        rw [subst_rename, rename_subst]
        apply subst_ext
        intro k
        have hnl1 : ¬ (k + 1 < 1) := by omega
        simp only [liftSubst, hnl1, ↓reduceIte, Nat.add_sub_cancel]
      have hR : subst (substAtEnv 1 (subst σ a)) (liftSubst 2 σ 1) = rename (· + 1) (subst σ a) := by
        simp [liftSubst, subst, substAtEnv]
      exact hL.trans hR.symm
    | succ k =>
      have h1 : ¬ (k + 2 < 1) := by omega
      have h2 : k + 2 ≠ 1 := by omega
      have h3 : ¬ (k + 2 < 2) := by omega
      have hsub1 : (k + 2) - 1 = k + 1 := rfl
      have hsub2 : (k + 2) - 2 = k := rfl
      simp only [substAtEnv, h1, h2, ↓reduceIte, hsub1, liftSubst, h3, hsub2, subst_rename, subst]
      have hnl1 : ¬ (k + 1 < 1) := by omega
      simp only [hnl1, ↓reduceIte, Nat.add_sub_cancel]
      have hRen : rename (· + 1) (σ k) = subst (fun x => .bvar (x + 1)) (σ k) := by
        rw [← subst_id (rename (· + 1) (σ k)), subst_rename]
      rw [hRen]
      apply subst_ext
      intro x
      have hx1 : ¬ (x + 2 < 1) := by omega
      have hx2 : x + 2 ≠ 1 := by omega
      simp only [hx1, hx2, ↓reduceIte]
      rfl

mutual
  theorem ParRedABT.rename {E : GlobalEnv} {U : UnfoldSet} (ξ : Nat → Nat) {a b : ABT} :
      ParRedABT E U a b → ParRedABT E U (ABT.rename ξ a) (ABT.rename ξ b)
    | .bvar i => .bvar (ξ i)
    | .congNode op hk => .congNode op (ParRedKids.rename ξ hk)
    | .betaApp q hSa hBody hArg => by
      rw [rename_substAt0_comm]
      simpa only [mkApp, mkLam, mkGradeTagNode, ABT.rename, renameKids, liftRen_zero] using
        ParRedABT.betaApp q (isSubstSafe_rename ξ _ hSa)
          (ParRedABT.rename (liftRen 1 ξ) hBody) (ParRedABT.rename ξ hArg)
    | .betaCoApp q hSa hBody hArg => by
      rw [rename_substAt0_comm]
      simpa only [mkCoApp, mkCoLam, mkGradeTagNode, ABT.rename, renameKids, liftRen_zero] using
        ParRedABT.betaCoApp q (isSubstSafe_rename ξ _ hSa)
          (ParRedABT.rename (liftRen 1 ξ) hBody) (ParRedABT.rename ξ hArg)
    | .betaCut pol hSp hProd hCons => by
      rw [rename_substAt0_comm]
      simpa only [mkCut, ABT.rename, renameKids, liftRen_zero] using
        ParRedABT.betaCut pol (isSubstSafe_rename ξ _ hSp)
          (ParRedABT.rename ξ hProd) (ParRedABT.rename (liftRen 1 ξ) hCons)
    | .betaDownUpK hP => by
      simpa only [mkShift, ABT.rename, renameKids, liftRen_zero] using
        ParRedABT.betaDownUpK (ParRedABT.rename ξ hP)
    | .betaDownUpL ht => by
      simpa only [mkShift, ABT.rename, renameKids, liftRen_zero] using
        ParRedABT.betaDownUpL (ParRedABT.rename ξ ht)
    | .betaIProjL hw => by
      simpa only [mkIProjL, mkIPairInner, ABT.rename, renameKids, liftRen_zero] using
        ParRedABT.betaIProjL (ParRedABT.rename ξ hw)
    | .betaIProjR hp => by
      simpa only [mkIProjR, mkIPairInner, ABT.rename, renameKids, liftRen_zero] using
        ParRedABT.betaIProjR (ParRedABT.rename ξ hp)
    | .iotaUnit hBr => by
      simpa only [mkUnitElim, mkStar, ABT.rename, renameKids, liftRen_zero] using
        ParRedABT.iotaUnit (ParRedABT.rename ξ hBr)
    | .iotaEqRefl hBr => by
      simpa only [mkEqElim, mkRefl, ABT.rename, renameKids, liftRen_zero] using
        ParRedABT.iotaEqRefl (ParRedABT.rename ξ hBr)
    | .iotaBoolTrue pol hT => by
      simpa only [mkBoolElim, mkBool, ABT.rename, renameKids, liftRen_zero] using
        ParRedABT.iotaBoolTrue pol (ParRedABT.rename ξ hT)
    | .iotaBoolFalse pol hF => by
      simpa only [mkBoolElim, mkBool, ABT.rename, renameKids, liftRen_zero] using
        ParRedABT.iotaBoolFalse pol (ParRedABT.rename ξ hF)
    | .iotaSumInl pol hSa ha hl => by
      rw [rename_substAt0_comm]
      simpa only [mkSumElim, mkInl, ABT.rename, renameKids, liftRen_zero] using
        ParRedABT.iotaSumInl pol (isSubstSafe_rename ξ _ hSa)
          (ParRedABT.rename ξ ha) (ParRedABT.rename (liftRen 1 ξ) hl)
    | .iotaSumInr pol hSb hb hr => by
      rw [rename_substAt0_comm]
      simpa only [mkSumElim, mkInr, ABT.rename, renameKids, liftRen_zero] using
        ParRedABT.iotaSumInr pol (isSubstSafe_rename ξ _ hSb)
          (ParRedABT.rename ξ hb) (ParRedABT.rename (liftRen 1 ξ) hr)
    | .iotaLetPair pol q hSa hSb ha hb hBody => by
      rw [rename_subst2_comm]
      simpa only [mkLetPair, mkPair, mkScope1, ABT.rename, renameKids, liftRen_zero] using
        ParRedABT.iotaLetPair pol q (isSubstSafe_rename ξ _ hSa) (isSubstSafe_rename ξ _ hSb)
          (ParRedABT.rename ξ ha) (ParRedABT.rename ξ hb)
          (ParRedABT.rename (liftRen 2 ξ) hBody)
    | .prim64Bin op w₁ w₂ => by
      simpa only [mkPrimBin, mkPrimLit, ABT.rename, renameKids, liftRen_zero] using
        ParRedABT.prim64Bin op w₁ w₂
    | .deltaConst sym body envSealed hDef hCl hSafe hAllow => by
      rw [closed_rename_eq ξ hCl]
      exact .deltaConst sym body envSealed hDef hCl hSafe hAllow

  theorem ParRedKids.rename {E : GlobalEnv} {U : UnfoldSet} (ξ : Nat → Nat)
      {ks : List Nat} {k₁ k₂ : ScopedKids ks} :
      ParRedKids E U k₁ k₂ → ParRedKids E U (renameKids ξ k₁) (renameKids ξ k₂)
    | .nil => .nil
    | .cons k hb hr => .cons k (ParRedABT.rename (liftRen k ξ) hb) (ParRedKids.rename ξ hr)
end

theorem ParStepsABT.rename {E : GlobalEnv} {U : UnfoldSet} (ξ : Nat → Nat) {a b : ABT}
    (h : ParStepsABT E U a b) : ParStepsABT E U (ABT.rename ξ a) (ABT.rename ξ b) := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (hs.rename ξ) ih

theorem ConvABT.rename {E : GlobalEnv} {U : UnfoldSet} (ξ : Nat → Nat) {a b : ABT}
    (h : ConvABT E U a b) : ConvABT E U (ABT.rename ξ a) (ABT.rename ξ b) :=
  let ⟨C, h₁, h₂⟩ := h; ⟨ABT.rename ξ C, h₁.rename ξ, h₂.rename ξ⟩

private theorem liftSubst_parRed {E : GlobalEnv} {U : UnfoldSet} (k : Nat)
    {σ₁ σ₂ : Nat → ABT}
    (hSafe : ∀ i, isSubstSafeABT (σ₁ i) = true)
    (hRed : ∀ i, ParRedABT E U (σ₁ i) (σ₂ i)) :
    (∀ j, isSubstSafeABT (liftSubst k σ₁ j) = true) ∧
    (∀ j, ParRedABT E U (liftSubst k σ₁ j) (liftSubst k σ₂ j)) := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · unfold liftSubst
    by_cases hjk : j < k
    · simp only [hjk, ↓reduceIte, isSubstSafeABT]
    · simp only [hjk, ↓reduceIte, isSubstSafe_rename (· + k) _ (hSafe (j - k))]
  · unfold liftSubst
    by_cases hjk : j < k
    · simp only [hjk, ↓reduceIte]; exact .bvar j
    · simp only [hjk, ↓reduceIte]; exact (hRed (j - k)).rename (· + k)

mutual
  theorem ParRedABT.subst {E : GlobalEnv} {U : UnfoldSet} {σ₁ σ₂ : Nat → ABT}
      (hSafe : ∀ i, isSubstSafeABT (σ₁ i) = true)
      (hRed : ∀ i, ParRedABT E U (σ₁ i) (σ₂ i)) {a b : ABT} :
      ParRedABT E U a b → ParRedABT E U (ABT.subst σ₁ a) (ABT.subst σ₂ b)
    | .bvar i => hRed i
    | .congNode op hk => .congNode op (ParRedKids.subst hSafe hRed hk)
    | .betaApp q hSa hBody hArg => by
      rw [subst_substAt0_comm]
      obtain ⟨hS1, hR1⟩ := liftSubst_parRed 1 hSafe hRed
      simpa only [mkApp, mkLam, mkGradeTagNode, ABT.subst, substKids, liftSubst_zero] using
        ParRedABT.betaApp q (isSubstSafe_subst σ₁ hSafe _ hSa)
          (ParRedABT.subst hS1 hR1 hBody) (ParRedABT.subst hSafe hRed hArg)
    | .betaCoApp q hSa hBody hArg => by
      rw [subst_substAt0_comm]
      obtain ⟨hS1, hR1⟩ := liftSubst_parRed 1 hSafe hRed
      simpa only [mkCoApp, mkCoLam, mkGradeTagNode, ABT.subst, substKids, liftSubst_zero] using
        ParRedABT.betaCoApp q (isSubstSafe_subst σ₁ hSafe _ hSa)
          (ParRedABT.subst hS1 hR1 hBody) (ParRedABT.subst hSafe hRed hArg)
    | .betaCut pol hSp hProd hCons => by
      rw [subst_substAt0_comm]
      obtain ⟨hS1, hR1⟩ := liftSubst_parRed 1 hSafe hRed
      simpa only [mkCut, ABT.subst, substKids, liftSubst_zero] using
        ParRedABT.betaCut pol (isSubstSafe_subst σ₁ hSafe _ hSp)
          (ParRedABT.subst hSafe hRed hProd) (ParRedABT.subst hS1 hR1 hCons)
    | .betaDownUpK hP => by
      simpa only [mkShift, ABT.subst, substKids, liftSubst_zero] using
        ParRedABT.betaDownUpK (ParRedABT.subst hSafe hRed hP)
    | .betaDownUpL ht => by
      simpa only [mkShift, ABT.subst, substKids, liftSubst_zero] using
        ParRedABT.betaDownUpL (ParRedABT.subst hSafe hRed ht)
    | .betaIProjL hw => by
      simpa only [mkIProjL, mkIPairInner, ABT.subst, substKids, liftSubst_zero] using
        ParRedABT.betaIProjL (ParRedABT.subst hSafe hRed hw)
    | .betaIProjR hp => by
      simpa only [mkIProjR, mkIPairInner, ABT.subst, substKids, liftSubst_zero] using
        ParRedABT.betaIProjR (ParRedABT.subst hSafe hRed hp)
    | .iotaUnit hBr => by
      simpa only [mkUnitElim, mkStar, ABT.subst, substKids, liftSubst_zero] using
        ParRedABT.iotaUnit (ParRedABT.subst hSafe hRed hBr)
    | .iotaEqRefl hBr => by
      simpa only [mkEqElim, mkRefl, ABT.subst, substKids, liftSubst_zero] using
        ParRedABT.iotaEqRefl (ParRedABT.subst hSafe hRed hBr)
    | .iotaBoolTrue pol hT => by
      simpa only [mkBoolElim, mkBool, ABT.subst, substKids, liftSubst_zero] using
        ParRedABT.iotaBoolTrue pol (ParRedABT.subst hSafe hRed hT)
    | .iotaBoolFalse pol hF => by
      simpa only [mkBoolElim, mkBool, ABT.subst, substKids, liftSubst_zero] using
        ParRedABT.iotaBoolFalse pol (ParRedABT.subst hSafe hRed hF)
    | .iotaSumInl pol hSa ha hl => by
      rw [subst_substAt0_comm]
      obtain ⟨hS1, hR1⟩ := liftSubst_parRed 1 hSafe hRed
      simpa only [mkSumElim, mkInl, ABT.subst, substKids, liftSubst_zero] using
        ParRedABT.iotaSumInl pol (isSubstSafe_subst σ₁ hSafe _ hSa)
          (ParRedABT.subst hSafe hRed ha) (ParRedABT.subst hS1 hR1 hl)
    | .iotaSumInr pol hSb hb hr => by
      rw [subst_substAt0_comm]
      obtain ⟨hS1, hR1⟩ := liftSubst_parRed 1 hSafe hRed
      simpa only [mkSumElim, mkInr, ABT.subst, substKids, liftSubst_zero] using
        ParRedABT.iotaSumInr pol (isSubstSafe_subst σ₁ hSafe _ hSb)
          (ParRedABT.subst hSafe hRed hb) (ParRedABT.subst hS1 hR1 hr)
    | .iotaLetPair pol q hSa hSb ha hb hBody => by
      rw [subst_subst2_comm]
      obtain ⟨hS2, hR2⟩ := liftSubst_parRed 2 hSafe hRed
      simpa only [mkLetPair, mkPair, mkScope1, ABT.subst, substKids, liftSubst_zero] using
        ParRedABT.iotaLetPair pol q (isSubstSafe_subst σ₁ hSafe _ hSa) (isSubstSafe_subst σ₁ hSafe _ hSb)
          (ParRedABT.subst hSafe hRed ha) (ParRedABT.subst hSafe hRed hb)
          (ParRedABT.subst hS2 hR2 hBody)
    | .prim64Bin op w₁ w₂ => by
      simpa only [mkPrimBin, mkPrimLit, ABT.subst, substKids, liftSubst_zero] using
        ParRedABT.prim64Bin op w₁ w₂
    | .deltaConst sym body envSealed hDef hCl hSb hAllow => by
      rw [closed_subst_bypass σ₂ body hCl]
      exact .deltaConst sym body envSealed hDef hCl hSb hAllow

  theorem ParRedKids.subst {E : GlobalEnv} {U : UnfoldSet} {σ₁ σ₂ : Nat → ABT}
      (hSafe : ∀ i, isSubstSafeABT (σ₁ i) = true)
      (hRed : ∀ i, ParRedABT E U (σ₁ i) (σ₂ i))
      {ks : List Nat} {k₁ k₂ : ScopedKids ks} :
      ParRedKids E U k₁ k₂ → ParRedKids E U (substKids σ₁ k₁) (substKids σ₂ k₂)
    | .nil => .nil
    | .cons k hb hr => by
      obtain ⟨hSk, hRk⟩ := liftSubst_parRed k hSafe hRed
      exact .cons k (ParRedABT.subst hSk hRk hb) (ParRedKids.subst hSafe hRed hr)
end

theorem ParRedABT.substAt0 {E : GlobalEnv} {U : UnfoldSet} {a₁ a₂ b₁ b₂ : ABT}
    (hSafeA : isSubstSafeABT a₁ = true)
    (ha : ParRedABT E U a₁ a₂) (hb : ParRedABT E U b₁ b₂) :
    ParRedABT E U (substAt 0 a₁ b₁) (substAt 0 a₂ b₂) := by
  refine hb.subst (fun i => ?_) (fun i => ?_)
  · cases i with
    | zero =>
      simp only [substAtEnv, Nat.lt_irrefl, ↓reduceIte]
      rw [rename_add_zero]
      exact hSafeA
    | succ _ => rfl
  · cases i with
    | zero =>
      simp only [substAtEnv, Nat.lt_irrefl, ↓reduceIte]
      rw [rename_add_zero, rename_add_zero]
      exact ha
    | succ j => exact .bvar j

theorem ParRedABT.subst2 {E : GlobalEnv} {U : UnfoldSet} {a₁ a₂ b₁ b₂ c₁ c₂ : ABT}
    (hSa : isSubstSafeABT a₁ = true) (hSb : isSubstSafeABT b₁ = true)
    (ha : ParRedABT E U a₁ a₂) (hb : ParRedABT E U b₁ b₂) (hc : ParRedABT E U c₁ c₂) :
    ParRedABT E U (subst2ABT a₁ b₁ c₁) (subst2ABT a₂ b₂ c₂) := by
  apply ParRedABT.substAt0 hSb hb
  refine hc.subst (fun i => ?_) (fun i => ?_)
  · cases i with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => exact isSubstSafe_rename (· + 1) a₁ hSa
      | succ _ => rfl
  · cases i with
    | zero => exact .bvar 0
    | succ j =>
      cases j with
      | zero => exact ha.rename (· + 1)
      | succ k => exact .bvar (k + 1)

theorem ParStepsABT.subst_fixed {E : GlobalEnv} {U : UnfoldSet} (σ : Nat → ABT)
    (hSafe : ∀ i, isSubstSafeABT (σ i) = true) {a b : ABT}
    (h : ParStepsABT E U a b) : ParStepsABT E U (ABT.subst σ a) (ABT.subst σ b) := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (hs.subst hSafe (fun i => .refl (σ i))) ih

theorem ConvABT.subst_fixed {E : GlobalEnv} {U : UnfoldSet} (σ : Nat → ABT)
    (hSafe : ∀ i, isSubstSafeABT (σ i) = true) {a b : ABT}
    (h : ConvABT E U a b) : ConvABT E U (ABT.subst σ a) (ABT.subst σ b) :=
  let ⟨C, h₁, h₂⟩ := h
  ⟨ABT.subst σ C, h₁.subst_fixed σ hSafe, h₂.subst_fixed σ hSafe⟩

theorem ParStepsABT.substAt0_arg {E : GlobalEnv} {U : UnfoldSet} {a₁ a₂ : ABT}
    (hSa : isSubstSafeABT a₁ = true) (ha : ParStepsABT E U a₁ a₂) (B : ABT) :
    ParStepsABT E U (substAt 0 a₁ B) (substAt 0 a₂ B) := by
  induction ha with
  | refl _ => exact .refl _
  | @step x y _ hxy _ ih =>
    have hSy : isSubstSafeABT y = true := hxy.preserves_isSubstSafe hSa
    exact .step (ParRedABT.substAt0 hSa hxy (.refl B)) (ih hSy)

theorem ConvABT.substAt0_arg {E : GlobalEnv} {U : UnfoldSet} {a₁ a₂ : ABT}
    (hSa₁ : isSubstSafeABT a₁ = true) (hSa₂ : isSubstSafeABT a₂ = true)
    (ha : ConvABT E U a₁ a₂) (B : ABT) :
    ConvABT E U (substAt 0 a₁ B) (substAt 0 a₂ B) :=
  let ⟨C, h₁, h₂⟩ := ha
  ⟨substAt 0 C B, h₁.substAt0_arg hSa₁ B, h₂.substAt0_arg hSa₂ B⟩

end Aurora.Core.DependentTyping

end
