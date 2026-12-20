module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Polygraph.CaTTChecking

public section

namespace Aurora.Core.Polygraph

open Aurora.Core
open Aurora.Core.GIDesc
open Aurora.Proof.Soundcalc

/-! ### Closed typing and rejection tests -/

@[expose] def idSub (Γ : CaTTTele) : GlobSubst := Γ.map fun e => (e.1, .var e.1)
@[expose] def homTy (x y : Nat) : CaTTTy := .arr .star (.var x) (.var y)
@[expose] def oneCellTele : CaTTTele := attach [(0,.star)] 0 1 2 .star
@[expose] def composablePairTele := attach oneCellTele 1 3 4 .star
@[expose] def twoGlobeTele := attach oneCellTele 2 3 4 (homTy 0 1)
@[expose] def verticalTele := attach twoGlobeTele 3 5 6 (homTy 0 1)
@[expose] def whiskerTele := attach twoGlobeTele 1 5 6 .star

@[expose] def compTerm (x y z : Nat) (f g : CaTTTerm) : CaTTTerm :=
  .coh composablePairTele (homTy 0 3) [(0,.var x),(1,.var y),(2,f),(3,.var z),(4,g)]

@[expose] def leftUnitorTy : CaTTTy :=
  let idx : CaTTTerm := .coh [(0,.star)] (homTy 0 0) [(0,.var 0)]
  .arr (homTy 0 1) (compTerm 0 0 1 idx (.var 2)) (.var 2)

@[expose] def whiskerTy : CaTTTy :=
  .arr (homTy 0 5) (compTerm 0 1 5 (.var 2) (.var 6)) (compTerm 0 1 5 (.var 3) (.var 6))

theorem catt_brunerie_subst_attack_rejected :
    let σ : GlobSubst := [(0,.var 1),(1,.var 0),(2,.var 2)]
    applyGlobSubstTy σ (homTy 0 1) = homTy 1 0 ∧
    checkTelescopicSubst oneCellTele oneCellTele σ = false ∧
    inferCaTT oneCellTele (.coh oneCellTele (.arr .star (.var 0) (.var 1)) σ) = none := by
  decide

theorem catt_wrong_dim_twoglobe_rejected :
    isValidPsTele twoGlobeTele = true ∧ teleDim twoGlobeTele = 2 ∧
    checkTelescopicSubst twoGlobeTele twoGlobeTele (idSub twoGlobeTele) = true ∧
    inferCaTT twoGlobeTele (.coh twoGlobeTele (.arr .star (.var 0) (.var 1))
      (idSub twoGlobeTele)) = none := by
  decide

theorem catt_left_unitor_and_vertical_2comp_accepted :
    inferCaTT composablePairTele (compTerm 0 1 3 (.var 2) (.var 4)) = some (homTy 0 3) ∧
    inferCaTT twoGlobeTele (.coh twoGlobeTele (.arr (homTy 0 1) (.var 2) (.var 3))
      (idSub twoGlobeTele)) = some (.arr (homTy 0 1) (.var 2) (.var 3)) ∧
    inferCaTT verticalTele (.coh verticalTele (.arr (homTy 0 1) (.var 2) (.var 5))
      (idSub verticalTele)) = some (.arr (homTy 0 1) (.var 2) (.var 5)) ∧
    inferCaTT whiskerTele (.coh whiskerTele whiskerTy (idSub whiskerTele)) = some whiskerTy ∧
    inferCaTT oneCellTele (.coh oneCellTele leftUnitorTy (idSub oneCellTele)) = some leftUnitorTy := by
  decide

theorem unguarded_inverse_rejected_by_fullBoundary :
    isValidPsTele oneCellTele = true ∧ sourceBoundary 0 oneCellTele = [0] ∧
    targetBoundary 0 oneCellTele = [1] ∧
    inferCaTT oneCellTele (.coh oneCellTele (homTy 1 0) (idSub oneCellTele)) = none := by
  decide

theorem comp_coherence_accepted_by_fullBoundary :
    isValidPsTele composablePairTele = true ∧ sourceBoundary 0 composablePairTele = [0] ∧
    targetBoundary 0 composablePairTele = [3] ∧
    sourceBoundary 1 verticalTele = [0,1,2] ∧ targetBoundary 1 verticalTele = [0,1,5] ∧
    sourceBoundary 1 whiskerTele = [0,1,2,5,6] ∧ targetBoundary 1 whiskerTele = [0,1,3,5,6] :=
  by decide

theorem forked_ctx_rejected_by_pastingScheme :
    isValidPsTele (attach oneCellTele 0 3 4 .star) = false := by decide

theorem catt_coh_subst_witnesses :
    let σ : GlobSubst := [(0,.var 0),(1,.var 3),(2,compTerm 0 1 3 (.var 2) (.var 4))]
    let t : CaTTTerm := .coh oneCellTele (homTy 0 1) (idSub oneCellTele)
    inferCaTT oneCellTele t = some (homTy 0 1) ∧
    checkTelescopicSubst composablePairTele oneCellTele σ = true ∧
    inferCaTT composablePairTele (applyGlobSubstTerm σ t) = some (homTy 0 3) ∧
    checkTelescopicSubst composablePairTele oneCellTele
      (composeGlobSubst σ (idSub oneCellTele)) = true := by
  have ht : inferCaTT oneCellTele (.coh oneCellTele (homTy 0 1) (idSub oneCellTele)) =
      some (homTy 0 1) := by decide
  intro σ t
  have hs : checkTelescopicSubst composablePairTele oneCellTele σ = true := by decide
  exact ⟨ht, hs, inferCaTT_subst_preserves_type ht hs, checkTelescopicSubst_compose hs (by decide)⟩

theorem catt_pasting_witness : PsValid verticalTele ∧
    PsValid (sourceBoundaryCtx 1 verticalTele) ∧ PsValid (targetBoundaryCtx 1 verticalTele) :=
  ⟨isValidPsTele_sound (by decide), sourceBoundary_isValidPastingScheme (by decide) 1⟩

/-- Invalid parallelism, telescopes, missing, reordered and surplus arguments. -/
theorem catt_formation_regressions :
    checkCaTTCtx [(0,.star),(0,.star)] = false ∧
    checkCaTTCtx [(2,homTy 0 1),(0,.star),(1,.star)] = false ∧
    checkCaTTTy oneCellTele (.arr .star (.var 2) (.var 0)) = false ∧
    inferCaTT oneCellTele (.coh oneCellTele (.arr .star (.var 2) (.var 0))
      (idSub oneCellTele)) = none ∧
    checkTelescopicSubst oneCellTele oneCellTele [(0,.var 0),(1,.var 1)] = false ∧
    checkTelescopicSubst oneCellTele oneCellTele [(1,.var 1),(0,.var 0),(2,.var 2)] = false ∧
    checkTelescopicSubst oneCellTele oneCellTele (idSub oneCellTele ++ [(2,.var 2)]) = false := by
  decide

/-- Iterate the unary composition operation inside the image of its arrow. -/
@[expose] def iteratedCell (t : CaTTTerm) : Nat → CaTTTerm
  | 0 => t
  | n+1 => .coh oneCellTele (homTy 0 1) [(0,.var 0),(1,.var 1),(2,iteratedCell t n)]

theorem catt_unbounded_substitution (n : Nat) :
    applyGlobSubstTerm [(2,.var 3)] (iteratedCell (.var 2) n) = iteratedCell (.var 3) n ∧
    2 ∈ freeVarsTerm (iteratedCell (.var 2) n) ∧
    inferCaTT oneCellTele (iteratedCell (.var 2) n) = some (homTy 0 1) := by
  induction n with
  | zero => exact ⟨rfl,.head _,rfl⟩
  | succ n ih =>
    have ht : inferRaw oneCellTele (iteratedCell (.var 2) n) = some (homTy 0 1) := ih.2.2
    refine ⟨?_,?_,?_⟩
    · simp only [iteratedCell, applyGlobSubstTerm, composeGlobSubst, ih.1]
      rfl
    · change 2 ∈ 0 :: 1 :: (freeVarsTerm (iteratedCell (.var 2) n) ++ [])
      exact .tail _ (.tail _ (List.mem_append_left _ ih.2.1))
    · change (if decide (inferRaw oneCellTele (iteratedCell (.var 2) n) = some (homTy 0 1)) &&
        true then some (homTy 0 1) else none) = some (homTy 0 1)
      rw [ht]
      rfl

private theorem catt_open_frontier_witness :
    PsPartial twoGlobeTele 4 (.arr (homTy 0 1) (.var 2) (.var 3)) := by
  have p : PsPartial oneCellTele 2 (homTy 0 1) :=
    .extend (.root 0) (by decide) (by decide) (by decide)
  exact .extend p (by decide) (by decide) (by decide)

/-- Even the base type presupposes a valid context. -/
theorem catt_invalid_ambient_rejected :
    let Γ : CaTTTele := [(0,.star),(0,.star)]
    checkCaTTTy Γ .star = false ∧ inferCaTT Γ (.var 0) = none ∧
    checkTelescopicSubst Γ [] [] = false ∧ checkCaTTTy [] .star = true := by
  decide

/-! ### Declarative globular judgments (Finster–Mimram §§II.C and IV.B)

Contexts and substitutions grow at the right. In the substitution extension
rule the type of the new image is instantiated by the previous images only.
The two support rules compare sets independently of the Boolean recognizer.
As in the algorithm, rule (6) checks parallel endpoints in the full
telescope and compares their typed supports, adding FV(A) to FV(s) and
FV(t). This makes the lower faces of a variable explicit in the support. -/

inductive CaTTBoundary (Γ : CaTTTele) : CaTTTy → Prop where
  | directed {A : CaTTTy} {s t : CaTTTerm} :
      A.dim + 1 = teleDim Γ →
      (∀ x, x ∈ freeVarsTerm s ++ freeVarsTy A ↔ x ∈ sourceBoundary A.dim Γ) →
      (∀ x, x ∈ freeVarsTerm t ++ freeVarsTy A ↔ x ∈ targetBoundary A.dim Γ) →
      CaTTBoundary Γ (.arr A s t)
  | full {A s t} :
      (∀ x, x ∈ freeVarsTy (.arr A s t) ↔ x ∈ names Γ) →
      CaTTBoundary Γ (.arr A s t)

mutual
  inductive CaTTCtxTyping : CaTTTele → Prop where
    | empty : CaTTCtxTyping []
    | snoc {Γ x A} : CaTTCtxTyping Γ → x ∉ names Γ → CaTTTyTyping Γ A →
        CaTTCtxTyping (Γ ++ [(x,A)])

  inductive CaTTTyTyping : CaTTTele → CaTTTy → Prop where
    | star {Γ} : CaTTCtxTyping Γ → CaTTTyTyping Γ .star
    | arr {Γ A s t} : CaTTTyTyping Γ A → CaTTTyping Γ s A → CaTTTyping Γ t A →
        CaTTTyTyping Γ (.arr A s t)

  inductive CaTTTyping : CaTTTele → CaTTTerm → CaTTTy → Prop where
    | var {Δ x A} : CaTTCtxTyping Δ → (x,A) ∈ Δ → CaTTTyping Δ (.var x) A
    | coh {Δ Γ A σ} : PsValid Γ → CaTTTyTyping Γ A → CaTTBoundary Γ A →
        CaTTSubstTyping Δ Γ σ → CaTTTyping Δ (.coh Γ A σ) (applyGlobSubstTy σ A)

  inductive CaTTSubstTyping : CaTTTele → CaTTTele → GlobSubst → Prop where
    | empty {Δ} : CaTTCtxTyping Δ → CaTTSubstTyping Δ [] []
    | snoc {Δ Γ σ x A t} : CaTTSubstTyping Δ Γ σ → x ∉ names Γ → CaTTTyTyping Γ A →
        CaTTTyping Δ t (applyGlobSubstTy σ A) →
        CaTTSubstTyping Δ (Γ ++ [(x,A)]) (σ ++ [(x,t)])
end

private theorem sameVarSet_spec (xs ys : List Nat) :
    sameVarSet xs ys = true ↔ ∀ x, x ∈ xs ↔ x ∈ ys := by
  simp only [sameVarSet, Bool.and_eq_true, List.all_eq_true, memNat_eq_true_iff]
  exact ⟨fun ⟨h,k⟩ x => ⟨h x, k x⟩, fun h => ⟨fun x => (h x).mp, fun x => (h x).mpr⟩⟩

theorem admissible_iff_boundary {Γ A} : admissible Γ A = true ↔ CaTTBoundary Γ A := by
  cases A with
  | star => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | arr A s t =>
    simp only [admissible, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, sameVarSet_spec]
    constructor
    · rintro (⟨⟨hd,hs⟩,ht⟩ | hf)
      · exact .directed hd hs ht
      · exact .full hf
    · intro h
      cases h with
      | directed hd hs ht => exact .inl ⟨⟨hd,hs⟩,ht⟩
      | full hf => exact .inr hf

private theorem lookupCell_mem {α : Type} {Γ : List (Nat × α)} {x A}
    (h : lookupCell Γ x = some A) : (x,A) ∈ Γ := by
  induction Γ with
  | nil => contradiction
  | cons p Γ ih =>
    rcases p with ⟨y,B⟩
    rw [lookupCell] at h
    split at h
    · rename_i e
      cases h
      subst x
      exact .head _
    · exact .tail _ (ih h)

private theorem CaTTCtxTyping.nodup {Γ} (h : CaTTCtxTyping Γ) : (names Γ).Nodup := by
  cases h with
  | empty => exact .nil
  | snoc hΓ hx _ =>
    rw [names, List.map_append, List.nodup_append]
    exact ⟨hΓ.nodup, by simp, fun i hi j hj e => hx (by
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hj
      rwa [← hj, ← e])⟩
termination_by Γ.length
decreasing_by simp

private theorem lookupCell_of_mem {Γ : CaTTTele} {x A}
    (h : (names Γ).Nodup) (hx : (x,A) ∈ Γ) : lookupCell Γ x = some A := by
  induction Γ with
  | nil => contradiction
  | cons p Γ ih =>
    rcases p with ⟨y,B⟩
    obtain ⟨hy,hn⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp hx with he | ht
    · cases he
      simp [lookupCell]
    · have ne : x ≠ y := fun e => hy (List.mem_map.mpr ⟨_,ht,e⟩)
      rw [lookupCell, ite_eq_right ne, ih hn ht]

private theorem sizeOf_snoc {α : Type} [SizeOf α] (xs : List α) (x : α) :
    sizeOf (xs ++ [x]) = sizeOf xs + sizeOf x + 1 := by
  induction xs with
  | nil => simp <;> omega
  | cons _ _ ih => simp [ih] <;> omega

/- Every free variable of a well-typed expression belongs to the ambient context.
In particular the coverage checks in the algorithm are consequences of typing. -/
mutual
  theorem CaTTTyTyping.support {Γ A} (h : CaTTTyTyping Γ A) :
      ∀ x ∈ freeVarsTy A, x ∈ names Γ := by
    cases h with
    | star _ => simp [freeVarsTy]
    | arr hA hs ht =>
      intro x hx
      rw [freeVarsTy, List.mem_append, List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · exact hA.support x hx
      · exact hs.support x hx
      · exact ht.support x hx
  termination_by sizeOf A

  theorem CaTTTyping.support {Γ t A} (h : CaTTTyping Γ t A) :
      ∀ x ∈ freeVarsTerm t, x ∈ names Γ := by
    cases h with
    | var _ hx =>
      intro x h
      rw [freeVarsTerm, List.mem_singleton] at h
      exact List.mem_map.mpr ⟨_,hx,h.symm⟩
    | coh _ hA _ hσ =>
      intro x hx
      rw [freeVarsTerm, List.mem_append] at hx
      rcases hx with hx | hx
      · obtain ⟨ha,hn⟩ := List.mem_filter.mp hx
        simp only [(memNat_eq_true_iff _ _).mpr (hA.support _ ha), Bool.not_true,
          Bool.false_eq_true] at hn
      · exact hσ.support x hx
  termination_by sizeOf t

  theorem CaTTSubstTyping.support {Δ Γ σ} (h : CaTTSubstTyping Δ Γ σ) :
      ∀ x ∈ freeVarsSub σ, x ∈ names Δ := by
    cases h with
    | empty => simp [freeVarsSub]
    | @snoc _ _ σ y _ t hs _ _ ht =>
      have eq : freeVarsSub (σ ++ [(y,t)]) = freeVarsSub σ ++ freeVarsTerm t := by
        clear hs ht
        induction σ with
        | nil => simp [freeVarsSub]
        | cons p σ ih =>
          rcases p with ⟨i,u⟩
          simp only [List.cons_append, freeVarsSub, ih, List.append_assoc]
      intro x hx
      rw [eq, List.mem_append] at hx
      exact hx.elim (hs.support x) (ht.support x)
  termination_by sizeOf σ
  decreasing_by all_goals simp only [sizeOf_snoc, Prod.mk.sizeOf_spec]; omega
end

theorem CaTTSubstTyping.names_eq {Δ Γ σ} (h : CaTTSubstTyping Δ Γ σ) :
    names σ = names Γ := by
  match h with
  | .empty _ => rfl
  | .snoc hs _ _ _ =>
    have he := hs.names_eq
    simp only [names, List.map_append, List.map_cons, List.map_nil] at he ⊢
    rw [he]
termination_by σ.length
decreasing_by simp

private theorem covered_of_typing {Δ Γ σ A} (hs : CaTTSubstTyping Δ Γ σ)
    (hA : CaTTTyTyping Γ A) : covered σ A = true := by
  apply List.all_eq_true.mpr
  intro x hx
  have hx' := hA.support x hx
  rw [← hs.names_eq] at hx'
  clear hs
  induction σ with
  | nil => contradiction
  | cons p σ ih =>
    rcases p with ⟨y,t⟩
    rw [lookupCell]
    split
    · rfl
    · rename_i ne
      exact ih ((List.mem_cons.mp hx').resolve_left ne)

private theorem ctxRaw_snoc {prev Γ : CaTTTele} {x A}
    (h : ctxRaw prev Γ = true) (hx : x ∉ names (prev ++ Γ)) (ha : tyRaw (prev ++ Γ) A = true) :
    ctxRaw prev (Γ ++ [(x,A)]) = true := by
  induction Γ generalizing prev with
  | nil =>
    simp only [List.append_nil] at hx ha
    simp only [List.nil_append, ctxRaw, Bool.and_eq_true, Bool.not_eq_true',
      ← Bool.not_eq_true, memNat_eq_true_iff, hx, ha, not_false_eq_true, and_self]
  | cons p Γ ih =>
    rcases p with ⟨y,B⟩
    simp only [List.cons_append, ctxRaw, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih h.2 (by simpa using hx) (by simpa using ha)⟩

private theorem argsRaw_snoc {Δ prev Γ σ x A t}
    (h : argsRaw Δ prev Γ σ = true) (hc : covered (prev ++ σ) A = true)
    (ht : inferRaw Δ t = some (applyGlobSubstTy (prev ++ σ) A)) :
    argsRaw Δ prev (Γ ++ [(x,A)]) (σ ++ [(x,t)]) = true := by
  induction Γ generalizing prev σ with
  | nil =>
    cases σ with
    | cons => contradiction
    | nil =>
      simp only [List.append_nil] at hc ht
      simp only [List.nil_append, argsRaw, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
        true_and, and_true]
      exact ⟨hc,ht⟩
  | cons p Γ ih =>
    rcases p with ⟨y,B⟩
    cases σ with
    | nil => contradiction
    | cons q σ =>
      rcases q with ⟨z,u⟩
      simp only [List.cons_append, argsRaw, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih h.2 (by simpa using hc) (by simpa using ht)⟩

/- Completeness. The prefix coverage tests follow from support and the fact
that the ordered list of substitution keys is the context's list of names. -/
mutual
  theorem CaTTCtxTyping.checked {Γ} (h : CaTTCtxTyping Γ) : checkCaTTCtx Γ = true := by
    match h with
    | .empty => rfl
    | .snoc hΓ hx hA =>
      exact ctxRaw_snoc hΓ.checked hx (Bool.and_eq_true_iff.mp hA.checked).2
  termination_by sizeOf Γ
  decreasing_by all_goals simp only [sizeOf_snoc, Prod.mk.sizeOf_spec]; omega

  theorem CaTTTyTyping.checked {Γ A} (h : CaTTTyTyping Γ A) : checkCaTTTy Γ A = true := by
    match h with
    | .star hΓ => simp only [checkCaTTTy, hΓ.checked, tyRaw, Bool.and_self]
    | .arr hA hs ht =>
      have hc := hA.checked
      have h1 := hs.checked
      have h2 := ht.checked
      simp only [checkCaTTTy, Bool.and_eq_true] at hc
      simp only [inferCaTT, hc.1, ↓reduceIte] at h1 h2
      simp only [checkCaTTTy, tyRaw, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hc.1,⟨⟨hc.2,h1⟩,h2⟩⟩
  termination_by sizeOf Γ + sizeOf A
  decreasing_by all_goals simp <;> omega

  theorem CaTTTyping.checked {Δ t A} (h : CaTTTyping Δ t A) : inferCaTT Δ t = some A := by
    match h with
    | .var hΔ hx =>
      rw [inferCaTT, ite_eq_left hΔ.checked, inferRaw]
      exact lookupCell_of_mem hΔ.nodup hx
    | .coh hp hA hb hσ =>
      have hc := hA.checked
      have ha := hσ.checked
      simp only [checkCaTTTy, checkTelescopicSubst, Bool.and_eq_true] at hc ha
      rw [inferCaTT, ite_eq_left ha.1.1, inferRaw]
      apply ite_eq_left
      simp only [Bool.and_eq_true]
      exact ⟨⟨⟨⟨⟨(psValid_iff_isValidPsTele _).mp hp,hc.1⟩,hc.2⟩,
        admissible_iff_boundary.mpr hb⟩,covered_of_typing hσ hA⟩,ha.2⟩
  termination_by sizeOf Δ + sizeOf t
  decreasing_by all_goals simp <;> omega

  theorem CaTTSubstTyping.checked {Δ Γ σ} (h : CaTTSubstTyping Δ Γ σ) :
      checkTelescopicSubst Δ Γ σ = true := by
    match h with
    | .empty hΔ => exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hΔ.checked,rfl⟩,rfl⟩
    | .snoc hs hx hA ht =>
      have hc := hA.checked
      have ha := hs.checked
      have hv := ht.checked
      simp only [checkCaTTTy, checkTelescopicSubst, Bool.and_eq_true] at hc ha ⊢
      rw [inferCaTT, ite_eq_left ha.1.1] at hv
      exact ⟨⟨ha.1.1,ctxRaw_snoc hc.1 hx hc.2⟩,argsRaw_snoc ha.2 (covered_of_typing hs hA) hv⟩
  termination_by sizeOf Δ + sizeOf Γ + sizeOf σ
  decreasing_by all_goals simp only [sizeOf_snoc, Prod.mk.sizeOf_spec, List.nil.sizeOf_spec]; omega
end

/- Soundness. Read the remaining telescope from the left, accumulating a
derivation of the prefix. The list worker carries both substitution endpoints. -/
mutual
  private theorem ctxRaw_typed {prev Γ} (p : CaTTCtxTyping prev) (h : ctxRaw prev Γ = true) :
      CaTTCtxTyping (prev ++ Γ) := by
    match Γ with
    | [] => simpa only [List.append_nil] using p
    | (x,A)::Γ =>
      simp only [ctxRaw, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
        memNat_eq_true_iff] at h
      have q := CaTTCtxTyping.snoc p h.1.1 (tyRaw_typed p h.1.2)
      simpa only [List.append_assoc, List.singleton_append] using ctxRaw_typed q h.2
  termination_by sizeOf Γ
  decreasing_by all_goals simp <;> omega

  private theorem tyRaw_typed {Γ A} (p : CaTTCtxTyping Γ) (h : tyRaw Γ A = true) :
      CaTTTyTyping Γ A := by
    match A with
    | .star => exact .star p
    | .arr A s t =>
      simp only [tyRaw, Bool.and_eq_true, decide_eq_true_eq] at h
      exact .arr (tyRaw_typed p h.1.1) (inferRaw_typed p h.1.2) (inferRaw_typed p h.2)
  termination_by sizeOf A
  decreasing_by all_goals simp <;> omega

  private theorem inferRaw_typed {Δ t A} (p : CaTTCtxTyping Δ) (h : inferRaw Δ t = some A) :
      CaTTTyping Δ t A := by
    match t with
    | .var x => exact .var p (lookupCell_mem h)
    | .coh Γ B σ =>
      rw [inferRaw] at h
      split at h
      · rename_i ok
        cases h
        simp only [Bool.and_eq_true] at ok
        obtain ⟨⟨⟨⟨⟨hp,hΓ⟩,hB⟩,hb⟩,_⟩,hσ⟩ := ok
        have q : CaTTCtxTyping Γ := ctxRaw_typed .empty hΓ
        exact .coh (isValidPsTele_sound hp) (tyRaw_typed q hB) (admissible_iff_boundary.mp hb)
          (argsRaw_typed p .empty (.empty p) hΓ hσ)
      · contradiction
  termination_by sizeOf t
  decreasing_by all_goals simp <;> omega

  private theorem argsRaw_typed {Δ prev Γ τ σ} (p : CaTTCtxTyping Δ) (q : CaTTCtxTyping prev)
      (d : CaTTSubstTyping Δ prev τ) (hc : ctxRaw prev Γ = true) (ha : argsRaw Δ τ Γ σ = true) :
      CaTTSubstTyping Δ (prev ++ Γ) (τ ++ σ) := by
    match Γ with
    | [] =>
      match σ with
      | [] => simpa only [List.append_nil] using d
      | _::_ => contradiction
    | (x,A)::Γ =>
      match σ with
      | [] => contradiction
      | (y,t)::σ =>
        simp only [ctxRaw, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
          memNat_eq_true_iff] at hc
        simp only [argsRaw, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ha
        obtain ⟨⟨⟨rfl,_⟩,ht⟩,hs⟩ := ha
        have hA := tyRaw_typed q hc.1.2
        have q' := CaTTCtxTyping.snoc q hc.1.1 hA
        have d' := CaTTSubstTyping.snoc d hc.1.1 hA (inferRaw_typed p ht)
        simpa only [List.append_assoc, List.singleton_append] using
          argsRaw_typed p q' d' hc.2 hs
  termination_by sizeOf Γ + sizeOf σ
  decreasing_by all_goals simp <;> omega
end

theorem checkCaTTCtx_iff_typing {Γ} : checkCaTTCtx Γ = true ↔ CaTTCtxTyping Γ :=
  ⟨fun h => ctxRaw_typed .empty h, CaTTCtxTyping.checked⟩

theorem checkCaTTTy_iff_typing {Γ A} : checkCaTTTy Γ A = true ↔ CaTTTyTyping Γ A := by
  refine ⟨fun h => ?_, CaTTTyTyping.checked⟩
  rw [checkCaTTTy, Bool.and_eq_true] at h
  exact tyRaw_typed (checkCaTTCtx_iff_typing.mp h.1) h.2

theorem checkTelescopicSubst_iff_typing {Δ Γ σ} :
    checkTelescopicSubst Δ Γ σ = true ↔ CaTTSubstTyping Δ Γ σ := by
  refine ⟨fun h => ?_, CaTTSubstTyping.checked⟩
  simp only [checkTelescopicSubst, Bool.and_eq_true] at h
  have p := checkCaTTCtx_iff_typing.mp h.1.1
  exact argsRaw_typed p .empty (.empty p) h.1.2 h.2

theorem inferCaTT_eq_some_iff_typing {Δ t A} :
    inferCaTT Δ t = some A ↔ CaTTTyping Δ t A := by
  refine ⟨fun h => ?_, CaTTTyping.checked⟩
  rw [inferCaTT] at h
  split at h
  · rename_i hΔ
    exact inferRaw_typed (checkCaTTCtx_iff_typing.mp hΔ) h
  · contradiction

theorem CaTTTyping.subst {Γ Δ t A σ} (ht : CaTTTyping Γ t A) (hs : CaTTSubstTyping Δ Γ σ) :
    CaTTTyping Δ (applyGlobSubstTerm σ t) (applyGlobSubstTy σ A) :=
  inferCaTT_eq_some_iff_typing.mp (inferCaTT_subst_preserves_type ht.checked hs.checked)

theorem CaTTSubstTyping.comp {Δ Γ Ξ σ τ} (hs : CaTTSubstTyping Δ Γ σ)
    (ht : CaTTSubstTyping Γ Ξ τ) : CaTTSubstTyping Δ Ξ (composeGlobSubst σ τ) :=
  checkTelescopicSubst_iff_typing.mp (checkTelescopicSubst_compose hs.checked ht.checked)

theorem CaTTTyping.unique {Δ t A B} (p : CaTTTyping Δ t A) (q : CaTTTyping Δ t B) : A = B :=
  Option.some.inj (p.checked.symm.trans q.checked)

/-- Example 45. A coherence indexed by the entire triple must reach the
third target. Both arrows are well-formed and the arguments are valid. -/
theorem catt_partial_composition_rejected :
    let Γ := attach composablePairTele 3 5 6 .star
    isValidPsTele Γ = true ∧ checkTelescopicSubst Γ Γ (idSub Γ) = true ∧
    checkCaTTTy Γ (homTy 0 3) = true ∧
    inferCaTT Γ (.coh Γ (homTy 0 3) (idSub Γ)) = none ∧
    inferCaTT Γ (.coh Γ (homTy 0 5) (idSub Γ)) = some (homTy 0 5) := by
  decide

theorem catt_typing_witness :
    CaTTCtxTyping oneCellTele ∧ CaTTTyTyping oneCellTele leftUnitorTy ∧
    CaTTBoundary oneCellTele leftUnitorTy ∧
    CaTTSubstTyping oneCellTele oneCellTele (idSub oneCellTele) ∧
    CaTTTyping oneCellTele (.coh oneCellTele leftUnitorTy (idSub oneCellTele)) leftUnitorTy :=
  ⟨checkCaTTCtx_iff_typing.mp (by decide), checkCaTTTy_iff_typing.mp (by decide),
    admissible_iff_boundary.mp (by decide), checkTelescopicSubst_iff_typing.mp (by decide),
    inferCaTT_eq_some_iff_typing.mp catt_left_unitor_and_vertical_2comp_accepted.2.2.2.2⟩

end Aurora.Core.Polygraph

end
