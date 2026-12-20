module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Core.GIDesc
public import Aurora.Proof.Soundcalc

public section

namespace Aurora.Core.Polygraph

open Aurora.Core
open Aurora.Core.GIDesc
open Aurora.Proof.Soundcalc

/-! ## 0. Total List/Nat Utilities & Canonical `ExactRat` Error Bounds -/

/-- Decidable membership on `List Nat` (`0 Classical.choice`). -/
@[expose] def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => (x == y) || memNat x ys

theorem memNat_eq_true_iff (x : Nat) : (xs : List Nat) → (memNat x xs = true ↔ x ∈ xs)
  | [] => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | y :: ys => by
    unfold memNat
    rw [Bool.or_eq_true, beq_iff_eq, memNat_eq_true_iff x ys, List.mem_cons]

/-- Duplicate-freeness test on `List Nat`. -/
@[expose] def noDupNat : List Nat → Bool
  | [] => true
  | x :: xs => !(memNat x xs) && noDupNat xs

/-- Disjointness test on two `List Nat`s. -/
@[expose] def disjointNat (xs ys : List Nat) : Bool :=
  xs.all (fun x => !(memNat x ys))

/-- Sum of a `List Nat`. -/
@[expose] def sumListNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumListNat xs

theorem sumListNat_append (xs ys : List Nat) :
    sumListNat (xs ++ ys) = sumListNat xs + sumListNat ys := by
  induction xs with
  | nil => simp [sumListNat]
  | cons a as ih => simp [sumListNat, ih, Nat.add_assoc]

/-- Canonical nonnegative rational RBR error bound unified with `Aurora.Proof.Soundcalc.ExactRat`
(`0` duplicate struct twins). -/
abbrev RatBound := Aurora.Proof.Soundcalc.ExactRat

/-- Closed witness establishing `ExactRat.le ExactRat.zero ExactRat.one`. -/
theorem ratBound_le_witness : ExactRat.le ExactRat.zero ExactRat.one := by
  decide

/-! ## 1. Dependent globular syntax (Finster–Mimram, §§II and IV)

Declarations and substitutions run from oldest to newest. The telescope and return
type of a coherence bind names locally. Only its arguments are instantiated. -/

mutual
  inductive CaTTTy where
    | star
    | arr (dom : CaTTTy) (src tgt : CaTTTerm)

  inductive CaTTTerm where
    | var (id : Nat)
    | coh (ps : List (Nat × CaTTTy)) (retTy : CaTTTy) (sub : List (Nat × CaTTTerm))
end

abbrev CaTTTele := List (Nat × CaTTTy)
abbrev GlobSubst := List (Nat × CaTTTerm)

-- The two nested lists participate in the same structural recursion as their entries.
mutual
  @[expose] def decTy : (a b : CaTTTy) → Decidable (a = b)
    | .star, .star => isTrue rfl
    | .arr d s t, .arr e u v => by
      letI := decTy d e
      letI := decTerm s u
      letI := decTerm t v
      exact decidable_of_iff (d = e ∧ s = u ∧ t = v) (by rw [CaTTTy.arr.injEq])
    | .star, .arr .. | .arr .., .star => isFalse (by intro h; cases h)
  termination_by structural a _ => a

  @[expose] def decTerm : (a b : CaTTTerm) → Decidable (a = b)
    | .var i, .var j => decidable_of_iff (i = j) (by rw [CaTTTerm.var.injEq])
    | .coh Γ A σ, .coh Δ B τ => by
      letI := decTele Γ Δ
      letI := decTy A B
      letI := decSub σ τ
      exact decidable_of_iff (Γ = Δ ∧ A = B ∧ σ = τ) (by rw [CaTTTerm.coh.injEq])
    | .var _, .coh .. | .coh .., .var _ => isFalse (by intro h; cases h)
  termination_by structural a _ => a

  @[expose] def decTele : (a b : CaTTTele) → Decidable (a = b)
    | [], [] => isTrue rfl
    | (x,A)::xs, (y,B)::ys => by
      letI := decTy A B
      letI := decTele xs ys
      exact decidable_of_iff ((x = y ∧ A = B) ∧ xs = ys) (by rw [List.cons.injEq, Prod.mk.injEq])
    | [], _::_ | _::_, [] => isFalse (by intro h; cases h)
  termination_by structural a _ => a

  @[expose] def decSub : (a b : GlobSubst) → Decidable (a = b)
    | [], [] => isTrue rfl
    | (x,t)::xs, (y,u)::ys => by
      letI := decTerm t u
      letI := decSub xs ys
      exact decidable_of_iff ((x = y ∧ t = u) ∧ xs = ys) (by rw [List.cons.injEq, Prod.mk.injEq])
    | [], _::_ | _::_, [] => isFalse (by intro h; cases h)
  termination_by structural a _ => a
end

instance : DecidableEq CaTTTy := decTy
instance : DecidableEq CaTTTerm := decTerm

@[expose] def CaTTTy.dim : CaTTTy → Nat
  | .star => 0
  | .arr A _ _ => A.dim + 1

@[expose] def teleDim : CaTTTele → Nat
  | [] => 0
  | (_, A)::Γ => max A.dim (teleDim Γ)

@[expose] def names {α : Type} (xs : List (Nat × α)) := xs.map Prod.fst

@[expose] def lookupCell {α : Type} : List (Nat × α) → Nat → Option α
  | [], _ => none
  | (x,a)::xs, y => if y = x then some a else lookupCell xs y

abbrev lookupGlobSubst (σ : GlobSubst) (v : Nat) := lookupCell σ v

end Aurora.Core.Polygraph

end
