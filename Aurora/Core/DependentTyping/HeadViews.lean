module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.DependentTyping.Reduction
import all Aurora.Core.ABTAndCAM.Kernel
import all Aurora.Core.ModesAndGrades

public section

namespace Aurora.Core.DependentTyping

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Judge

/-! ### Takahashi Complete Development (`completeDevABT`), Confluence, & Type-Former Injectivities -/

@[expose] def decodeGradeAt (base n : Nat) : Option FIPGrade :=
  if decide (base ≤ n) && decide (n < base + 6) then gradeOfCode? (n - base) else none

theorem decodeGradeAt_exact (base : Nat) (q : FIPGrade) :
    decodeGradeAt base (base + gradeToCode q) = some q := by
  have hlt : gradeToCode q < 6 := by cases q <;> decide
  have h1 : base ≤ base + gradeToCode q := Nat.le_add_right _ _
  have h2 : base + gradeToCode q < base + 6 := Nat.add_lt_add_left hlt base
  have h3 : (base + gradeToCode q) - base = gradeToCode q := Nat.add_sub_cancel_left _ _
  simp [decodeGradeAt, h1, h2, h3, gradeOfCode_gradeToCode]

theorem eq_of_decodeGradeAt {base n : Nat} {q : FIPGrade}
    (h : decodeGradeAt base n = some q) : n = base + gradeToCode q := by
  unfold decodeGradeAt at h
  by_cases hCond : base ≤ n ∧ n < base + 6
  · simp only [hCond.1, hCond.2, decide_true, Bool.and_self, ↓reduceIte] at h
    have hDiff : n - base < 6 := by omega
    revert h
    generalize hd : n - base = d at hDiff
    have hn : n = base + d := by omega
    subst hn
    cases d with
    | zero => intro h; cases h; rfl
    | succ d1 =>
      cases d1 with
      | zero => intro h; cases h; rfl
      | succ d2 =>
        cases d2 with
        | zero => intro h; cases h; rfl
        | succ d3 =>
          cases d3 with
          | zero => intro h; cases h; rfl
          | succ d4 =>
            cases d4 with
            | zero => intro h; cases h; rfl
            | succ d5 =>
              cases d5 with
              | zero => intro h; cases h; rfl
              | succ _ => omega
  · have hF : (decide (base ≤ n) && decide (n < base + 6)) = false := by
      cases h1 : decide (base ≤ n)
      · rfl
      · cases h2 : decide (n < base + 6)
        · rfl
        · exact absurd ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩ hCond
    simp [hF] at h

@[simp] theorem decodeGradeAt_100_200 (q : FIPGrade) :
    decodeGradeAt 100 (200 + gradeToCode q) = none := by
  cases q <;> rfl


/-- The positive branch carries the exact syntax it recognized. Projection
erases the equality, so the evaluator only needs the payload at runtime. -/
abbrev HeadView {α : Type} (build : α → ABT) (t : ABT) :=
  Option {fields : α // t = build fields}

theorem HeadView.sound {α : Type} {build : α → ABT} {t : ABT}
    {fields : α} (view : HeadView build t)
    (ok : view.map Subtype.val = some fields) : t = build fields := by
  obtain ⟨x, _, rfl⟩ := Option.map_eq_some_iff.mp ok
  exact x.property

@[expose] def asLamBodyView (q : FIPGrade) : (t : ABT) →
    HeadView (fun x : (ABT × ABT) => mkLam q x.1 x.2) t
  | .node (.Cocase [0, 0, 1]) (.cons 0 (.node (.Data tag 0) .nil) (.cons 0 A (.cons 1 body .nil))) =>
    if he : tag = 100 + gradeToCode q then some ⟨(A, body), by rw [he]; rfl⟩ else none
  | _ => none

@[expose] def asLamBody? (q : FIPGrade) (t : ABT) : Option (ABT × ABT) :=
  (asLamBodyView q t).map Subtype.val

@[expose] def asCoLamBodyView (q : FIPGrade) : (t : ABT) →
    HeadView (fun x : (ABT × ABT) => mkCoLam q x.1 x.2) t
  | .node (.Cocase [0, 0, 1]) (.cons 0 (.node (.Data tag 0) .nil) (.cons 0 A (.cons 1 body .nil))) =>
    if he : tag = 200 + gradeToCode q then some ⟨(A, body), by rw [he]; rfl⟩ else none
  | _ => none

@[expose] def asCoLamBody? (q : FIPGrade) (t : ABT) : Option (ABT × ABT) :=
  (asCoLamBodyView q t).map Subtype.val

@[expose] def asShiftUpKView : (t : ABT) →
    HeadView (fun x : ABT => mkShift .upM0K x) t
  | .node (.Shift .upM0K) (.cons 0 P .nil) => some ⟨P, rfl⟩
  | _ => none

@[expose] def asShiftUpK? (t : ABT) : Option ABT :=
  (asShiftUpKView t).map Subtype.val

@[expose] def asShiftUpLView : (t : ABT) →
    HeadView (fun x : ABT => mkShift .upM0L x) t
  | .node (.Shift .upM0L) (.cons 0 t .nil) => some ⟨t, rfl⟩
  | _ => none

@[expose] def asShiftUpL? (t : ABT) : Option ABT :=
  (asShiftUpLView t).map Subtype.val

@[expose] def asIPairInnerView : (t : ABT) →
    HeadView (fun x : (ABT × ABT × ABT) => ABT.node (.Isect .ipair) (.cons 0 x.1 (.cons 0 (mkIPairInner x.2.1 x.2.2) .nil))) t
  | .node (.Isect .ipair) (.cons 0 T (.cons 0 (.node (.Con 50 2) (.cons 0 w (.cons 0 p .nil))) .nil)) =>
    some ⟨(T, w, p), rfl⟩
  | _ => none

@[expose] def asIPairInner? (t : ABT) : Option (ABT × ABT × ABT) :=
  (asIPairInnerView t).map Subtype.val

@[expose] def asReflABTView : (t : ABT) →
    HeadView (fun x : (ABT × ABT) => mkRefl x.1 x.2) t
  | .node (.Coh 2) (.cons 0 A (.cons 0 u .nil)) => some ⟨(A, u), rfl⟩
  | _ => none

@[expose] def asReflABT? (t : ABT) : Option (ABT × ABT) :=
  (asReflABTView t).map Subtype.val

@[expose] def asBoolABTView : (t : ABT) →
    HeadView (fun x : Bool => mkBool x) t
  | .node (.Con 3 0) .nil => some ⟨true, rfl⟩
  | .node (.Con 2 0) .nil => some ⟨false, rfl⟩
  | _ => none

@[expose] def asBoolABT? (t : ABT) : Option Bool :=
  (asBoolABTView t).map Subtype.val

@[expose] def asInlABTView : (t : ABT) →
    HeadView (fun x : (ABT × ABT × ABT) => mkInl x.1 x.2.1 x.2.2) t
  | .node (.Con 10 3) (.cons 0 A (.cons 0 B (.cons 0 a .nil))) => some ⟨(A, B, a), rfl⟩
  | _ => none

@[expose] def asInlABT? (t : ABT) : Option (ABT × ABT × ABT) :=
  (asInlABTView t).map Subtype.val

@[expose] def asInrABTView : (t : ABT) →
    HeadView (fun x : (ABT × ABT × ABT) => mkInr x.1 x.2.1 x.2.2) t
  | .node (.Con 11 3) (.cons 0 A (.cons 0 B (.cons 0 b .nil))) => some ⟨(A, B, b), rfl⟩
  | _ => none

@[expose] def asInrABT? (t : ABT) : Option (ABT × ABT × ABT) :=
  (asInrABTView t).map Subtype.val

@[expose] def asPairABTView : (t : ABT) →
    HeadView (fun x : (FIPGrade × ABT × ABT × ABT × ABT) => mkPair x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) t
  | .node (.Con tag 4) (.cons 0 A (.cons 0 (.node (.Cocase [1]) (.cons 1 B .nil)) (.cons 0 a (.cons 0 b .nil)))) =>
    match he : decodeGradeAt 100 tag with
    | some q => some ⟨(q, A, B, a, b), by rw [eq_of_decodeGradeAt he]; rfl⟩
    | none => none
  | _ => none

@[expose] def asPairABT? (t : ABT) : Option (FIPGrade × ABT × ABT × ABT × ABT) :=
  (asPairABTView t).map Subtype.val

@[expose] def asPrimLitABTView : (t : ABT) →
    HeadView (fun x : UInt64 => mkPrimLit x) t
  | .node (.Prim64 (.lit w)) .nil => some ⟨w, rfl⟩
  | _ => none

@[expose] def asPrimLitABT? (t : ABT) : Option UInt64 :=
  (asPrimLitABTView t).map Subtype.val

@[expose] def isStarABT : ABT → Bool
  | .node (.Con 1 0) .nil => true
  | _ => false

@[expose] def developObs (sel : Nat) (f a cdf cda : ABT) : ABT :=
  match decodeGradeAt 100 sel with
  | some q =>
    match asLamBody? q f, asLamBody? q cdf with
    | some _, some (_, cdBody) =>
      if isSubstSafeABT a then substAt 0 cda cdBody
      else .node (.Obs sel 1) (.cons 0 cdf (.cons 0 cda .nil))
    | _, _ => .node (.Obs sel 1) (.cons 0 cdf (.cons 0 cda .nil))
  | none =>
    match decodeGradeAt 200 sel with
    | some q =>
      match asCoLamBody? q f, asCoLamBody? q cdf with
      | some _, some (_, cdBody) =>
        if isSubstSafeABT a then substAt 0 cda cdBody
        else .node (.Obs sel 1) (.cons 0 cdf (.cons 0 cda .nil))
      | _, _ => .node (.Obs sel 1) (.cons 0 cdf (.cons 0 cda .nil))
    | none => .node (.Obs sel 1) (.cons 0 cdf (.cons 0 cda .nil))

@[expose] def developCut (pol : SysDPolarity) (p cdp cdA cdCons : ABT) : ABT :=
  if isSubstSafeABT p then substAt 0 cdp cdCons
  else .node (.Cut pol) (.cons 0 cdp (.cons 0 cdA (.cons 1 cdCons .nil)))

@[expose] def developK (inner cdInner : ABT) : ABT :=
  match asShiftUpK? inner, asShiftUpK? cdInner with
  | some _, some cdP => cdP
  | _, _ => .node (.Shift .downM0K) (.cons 0 cdInner .nil)

@[expose] def developL (inner cdInner : ABT) : ABT :=
  match asShiftUpL? inner, asShiftUpL? cdInner with
  | some _, some cdT => cdT
  | _, _ => .node (.Shift .downM0L) (.cons 0 cdInner .nil)

@[expose] def developLeft (m cdm : ABT) : ABT :=
  match asIPairInner? m, asIPairInner? cdm with
  | some _, some (_, cdw, _) => cdw
  | _, _ => .node (.Isect .iprojL) (.cons 0 cdm .nil)

@[expose] def developRight (m cdm : ABT) : ABT :=
  match asIPairInner? m, asIPairInner? cdm with
  | some _, some (_, _, cdp) => cdp
  | _, _ => .node (.Isect .iprojR) (.cons 0 cdm .nil)

@[expose] def developUnit (s cds cdM cdBr : ABT) : ABT :=
  if isStarABT s then cdBr
  else .node (.ElimPos .pos [0]) (.cons 0 cds (.cons 1 cdM (.cons 0 cdBr .nil)))

@[expose] def developRefl (s cds cdM cdBr : ABT) : ABT :=
  match asReflABT? s with
  | some _ => cdBr
  | none => .node (.ElimPos .neg [0]) (.cons 0 cds (.cons 1 cdM (.cons 0 cdBr .nil)))

@[expose] def developBool (pol' : SysDPolarity) (s cds cdM cdT cdF : ABT) : ABT :=
  match asBoolABT? s with
  | some true  => cdT
  | some false => cdF
  | none => .node (.ElimPos pol' [0, 0]) (.cons 0 cds (.cons 1 cdM (.cons 0 cdT (.cons 0 cdF .nil))))

@[expose] def developSum (pol' : SysDPolarity) (s cds cdM cdL cdR : ABT) : ABT :=
  match asInlABT? s, asInlABT? cds with
  | some (_, _, a), some (_, _, cda) =>
    if isSubstSafeABT a then substAt 0 cda cdL
    else .node (.ElimPos pol' [1, 1]) (.cons 0 cds (.cons 1 cdM (.cons 1 cdL (.cons 1 cdR .nil))))
  | _, _ =>
    match asInrABT? s, asInrABT? cds with
    | some (_, _, b), some (_, _, cdb) =>
      if isSubstSafeABT b then substAt 0 cdb cdR
      else .node (.ElimPos pol' [1, 1]) (.cons 0 cds (.cons 1 cdM (.cons 1 cdL (.cons 1 cdR .nil))))
    | _, _ => .node (.ElimPos pol' [1, 1]) (.cons 0 cds (.cons 1 cdM (.cons 1 cdL (.cons 1 cdR .nil))))

@[expose] def developPair (pol' : SysDPolarity) (s cds cdM cdBody : ABT) : ABT :=
  match asPairABT? s, asPairABT? cds with
  | some (_, _, _, a, b), some (_, _, _, cda, cdb) =>
    if isSubstSafeABT a && isSubstSafeABT b then subst2ABT cda cdb cdBody
    else .node (.ElimPos pol' [2]) (.cons 0 cds (.cons 1 cdM (.cons 2 cdBody .nil)))
  | _, _ => .node (.ElimPos pol' [2]) (.cons 0 cds (.cons 1 cdM (.cons 2 cdBody .nil)))

@[expose] def developBin (bop : BinPrim64) (a₁ a₂ cda₁ cda₂ : ABT) : ABT :=
  match asPrimLitABT? a₁, asPrimLitABT? a₂ with
  | some w₁, some w₂ => mkPrimLit (bop.eval w₁ w₂)
  | _, _ => .node (.Prim64 (.bin bop)) (.cons 0 cda₁ (.cons 0 cda₂ .nil))

@[expose] def developConst (E : GlobalEnv) (U : UnfoldSet) (sym : SymRef) : ABT :=
  match E sym.id with
  | some (body, envSealed) =>
    if (if envSealed then U sym.id else true) && !(summaryOf body).looseB && isSubstSafeABT body then
      body
    else
      .node (.Const sym) .nil
  | none => .node (.Const sym) .nil

@[expose] def completeDevHead (E : GlobalEnv) (U : UnfoldSet)
    (op : KernelOp) : ScopedKids op.valence → ScopedKids op.valence → ABT :=
  match op with
  | .Obs sel ar =>
    match ar with
    | 1 => fun (.cons 0 f (.cons 0 a .nil)) (.cons 0 cdf (.cons 0 cda .nil)) =>
      developObs sel f a cdf cda
    | ar' => fun _ cdKids => .node (.Obs sel ar') cdKids
  | .Cut pol => fun (.cons 0 p (.cons 0 _ (.cons 1 _ .nil)))
                    (.cons 0 cdp (.cons 0 cdA (.cons 1 cdCons .nil))) =>
    developCut pol p cdp cdA cdCons
  | .Shift adj =>
    match adj with
    | .downM0K => fun (.cons 0 inner .nil) (.cons 0 cdInner .nil) =>
      developK inner cdInner
    | .downM0L => fun (.cons 0 inner .nil) (.cons 0 cdInner .nil) =>
      developL inner cdInner
    | adj' => fun _ cdKids => .node (.Shift adj') cdKids
  | .Isect form =>
    match form with
    | .iprojL => fun (.cons 0 m .nil) (.cons 0 cdm .nil) =>
      developLeft m cdm
    | .iprojR => fun (.cons 0 m .nil) (.cons 0 cdm .nil) =>
      developRight m cdm
    | form' => fun _ cdKids => .node (.Isect form') cdKids
  | .ElimPos pol brs =>
    match brs, pol with
    | [0], .pos => fun (.cons 0 s (.cons 1 _ (.cons 0 _ .nil)))
                       (.cons 0 cds (.cons 1 cdM (.cons 0 cdBr .nil))) =>
      developUnit s cds cdM cdBr
    | [0], .neg => fun (.cons 0 s (.cons 1 _ (.cons 0 _ .nil)))
                       (.cons 0 cds (.cons 1 cdM (.cons 0 cdBr .nil))) =>
      developRefl s cds cdM cdBr
    | [0, 0], pol' => fun (.cons 0 s (.cons 1 _ (.cons 0 _ (.cons 0 _ .nil))))
                          (.cons 0 cds (.cons 1 cdM (.cons 0 cdT (.cons 0 cdF .nil)))) =>
      developBool pol' s cds cdM cdT cdF
    | [1, 1], pol' => fun (.cons 0 s (.cons 1 _ (.cons 1 _ (.cons 1 _ .nil))))
                          (.cons 0 cds (.cons 1 cdM (.cons 1 cdL (.cons 1 cdR .nil)))) =>
      developSum pol' s cds cdM cdL cdR
    | [2], pol' => fun (.cons 0 s (.cons 1 _ (.cons 2 _ .nil)))
                       (.cons 0 cds (.cons 1 cdM (.cons 2 cdBody .nil))) =>
      developPair pol' s cds cdM cdBody
    | brs', pol' => fun _ cdKids => .node (.ElimPos pol' brs') cdKids
  | .Prim64 prim =>
    match prim with
    | .bin bop => fun (.cons 0 a₁ (.cons 0 a₂ .nil)) (.cons 0 cda₁ (.cons 0 cda₂ .nil)) =>
      developBin bop a₁ a₂ cda₁ cda₂
    | .lit w => fun _ cdKids => .node (.Prim64 (.lit w)) cdKids
  | .Const sym => fun .nil .nil =>
    developConst E U sym
  | op' => fun _ cdKids => .node op' cdKids

mutual
  /-- 1-level structurally recursive Takahashi complete development on `ABT(KernelOp)`. -/
  @[expose] def completeDevABT (E : GlobalEnv) (U : UnfoldSet) : ABT → ABT
    | .bvar i => .bvar i
    | .node op kids => completeDevHead E U op kids (completeDevKids E U kids)

  @[expose] def completeDevKids (E : GlobalEnv) (U : UnfoldSet) :
      {ks : List Nat} → ScopedKids ks → ScopedKids ks
    | _, .nil => .nil
    | _, .cons k body rest => .cons k (completeDevABT E U body) (completeDevKids E U rest)
end

@[expose] def cdIterABT (E : GlobalEnv) (U : UnfoldSet) : Nat → ABT → ABT
  | 0, t => t
  | fuel + 1, t => cdIterABT E U fuel (completeDevABT E U t)

end Aurora.Core.DependentTyping

end
