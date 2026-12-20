module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Polygraph.CaTT

public section

namespace Aurora.Core.Polygraph

open Aurora.Core
open Aurora.Core.GIDesc
open Aurora.Proof.Soundcalc

@[expose] def sameVarSet (xs ys : List Nat) : Bool :=
  xs.all (fun x => memNat x ys) && ys.all (fun y => memNat y xs)

mutual
  @[expose] def freeVarsTy : CaTTTy → List Nat
    | .star => []
    | .arr A s t => freeVarsTy A ++ freeVarsTerm s ++ freeVarsTerm t

  @[expose] def freeVarsTerm : CaTTTerm → List Nat
    | .var x => [x]
    | .coh Γ A σ =>
      (freeVarsTy A).filter (fun x => !(memNat x (names Γ))) ++ freeVarsSub σ

  @[expose] def freeVarsSub : GlobSubst → List Nat
    | [] => []
    | (_,t)::σ => freeVarsTerm t ++ freeVarsSub σ
end

abbrev CaTTTerm.freeVars := freeVarsTerm

mutual
  @[expose] def applyGlobSubstTerm (σ : GlobSubst) : CaTTTerm → CaTTTerm
    | .var x => (lookupCell σ x).getD (.var x)
    | .coh Γ A τ => .coh Γ A (composeGlobSubst σ τ)

  @[expose] def composeGlobSubst (σ : GlobSubst) : GlobSubst → GlobSubst
    | [] => []
    | (x,t)::τ => (x, applyGlobSubstTerm σ t)::composeGlobSubst σ τ
end

@[expose] def applyGlobSubstTy (σ : GlobSubst) : CaTTTy → CaTTTy
  | .star => .star
  | .arr A s t => .arr (applyGlobSubstTy σ A) (applyGlobSubstTerm σ s) (applyGlobSubstTerm σ t)

abbrev applyGlobSubst := applyGlobSubstTerm

/-! ### Pasting derivations and their executable recognizer (§III.E) -/

@[expose] def attach (Γ : CaTTTele) (x y f : Nat) (A : CaTTTy) : CaTTTele :=
  Γ ++ [(y,A), (f,.arr A (.var x) (.var y))]

inductive PsPartial : CaTTTele → Nat → CaTTTy → Prop where
  | root (x) : PsPartial [(x,.star)] x .star
  | extend {Γ x A y f} : PsPartial Γ x A → y ∉ names Γ → f ∉ names Γ → f ≠ y →
      PsPartial (attach Γ x y f A) f (.arr A (.var x) (.var y))
  | drop {Γ f x y A} : PsPartial Γ f (.arr A (.var x) (.var y)) → PsPartial Γ y A

inductive PsValid : CaTTTele → Prop where
  | close {Γ x} : PsPartial Γ x .star → PsValid Γ

abbrev PsDeriv := PsValid

/-- Search only the iterated targets of the current free output. -/
@[expose] def canExpose (s : Nat) (B : CaTTTy) (x : Nat) (A : CaTTTy) : Bool :=
  (s == x && decide (B = A)) ||
    match A with
    | .arr C (.var _) (.var y) => canExpose s B y C
    | _ => false

private theorem expose_sound {Γ : CaTTTele} {s x : Nat} {A B : CaTTTy}
    (p : PsPartial Γ x A) (h : canExpose s B x A = true) : PsPartial Γ s B := by
  unfold canExpose at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨rfl,rfl⟩ := (show s = x ∧ B = A by simpa using h)
    exact p
  · split at h
    · exact expose_sound (.drop p) h
    · contradiction
termination_by sizeOf A

@[expose] def closePs (x : Nat) : CaTTTy → Nat
  | .arr A _ (.var y) => closePs y A
  | _ => x

@[expose] def psSteps (Γ : CaTTTele) (x : Nat) (A : CaTTTy) : CaTTTele → Bool
  | [] => canExpose (closePs x A) .star x A
  | (y,B)::(f,.arr C (.var s) (.var t))::rest =>
      canExpose s B x A && decide (C = B) && t == y &&
        !(memNat y (names Γ)) && !(memNat f (names Γ)) && !(f == y) &&
        psSteps (attach Γ s y f B) f (.arr B (.var s) (.var y)) rest
  | _ => false

@[expose] def isValidPsTele : CaTTTele → Bool
  | (x,.star)::rest => psSteps [(x,.star)] x .star rest
  | _ => false

private theorem psSteps_sound {Γ : CaTTTele} {x A} (p : PsPartial Γ x A)
    (rest : CaTTTele) (h : psSteps Γ x A rest = true) : PsValid (Γ ++ rest) := by
  unfold psSteps at h
  split at h
  · rw [List.append_nil]
    exact .close (expose_sound p h)
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', ← Bool.not_eq_true, memNat_eq_true_iff] at h
    obtain ⟨⟨⟨⟨⟨⟨hs,rfl⟩,rfl⟩,hy⟩,hf⟩,hne⟩,ht⟩ := h
    simpa only [attach,List.append_assoc,List.cons_append,List.nil_append] using
      psSteps_sound (.extend (expose_sound p hs) hy hf hne) _ ht
  · contradiction
termination_by rest.length

theorem isValidPsTele_sound {Γ} (h : isValidPsTele Γ = true) : PsValid Γ := by
  unfold isValidPsTele at h
  split at h
  · exact psSteps_sound (.root _) _ h
  · contradiction

/-- Dropping a free output consumes no input. The search at the preceding
frontier can follow that same target before testing the next attachment. -/
private theorem psSteps_drop {Γ : CaTTTele} {y A rest} (f x : Nat)
    (h : psSteps Γ y A rest = true) :
    psSteps Γ f (.arr A (.var x) (.var y)) rest = true := by
  unfold psSteps at h
  split at h
  · rw [psSteps, closePs, canExpose, Bool.or_eq_true]
    exact .inr h
  · rw [psSteps]
    simp only [Bool.and_eq_true] at h ⊢
    obtain ⟨⟨⟨⟨⟨⟨hs,hB⟩,ht⟩,hy⟩,hf⟩,hne⟩,hr⟩ := h
    refine ⟨⟨⟨⟨⟨⟨?_,hB⟩,ht⟩,hy⟩,hf⟩,hne⟩,hr⟩
    rw [canExpose, Bool.or_eq_true]
    exact .inr hs
  · contradiction

/-- A derivation of a free output can be replayed before any suffix the
recognizer accepts at that output. -/
private theorem psSteps_complete {Γ : CaTTTele} {x A} (p : PsPartial Γ x A)
    (rest : CaTTTele) (h : psSteps Γ x A rest = true) : isValidPsTele (Γ ++ rest) = true := by
  induction p generalizing rest with
  | root => exact h
  | @extend Γ x A y f _ hy hf hne ih =>
    rw [attach, List.append_assoc]
    apply ih
    rw [List.cons_append, List.cons_append, List.nil_append, psSteps]
    have hs : canExpose x A x A = true := by unfold canExpose; simp
    simp only [hs, h, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true',
      ← Bool.not_eq_true, memNat_eq_true_iff, hy, hf, hne, true_and, not_false_eq_true]
  | @drop Γ f x y A _ ih => exact ih rest (psSteps_drop f x h)

theorem psValid_iff_isValidPsTele (Γ : CaTTTele) : PsValid Γ ↔ isValidPsTele Γ = true := by
  refine ⟨?_, isValidPsTele_sound⟩
  rintro ⟨p⟩
  rw [← List.append_nil Γ]
  apply psSteps_complete p
  simp [psSteps, closePs, canExpose]

end Aurora.Core.Polygraph

end
