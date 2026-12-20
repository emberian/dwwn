module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public section

namespace Aurora.Core.Syntax

/-! # Dependent call-by-push-value

Pédrot–Tabareau, Figure 3 and Definition 4. The evaluator computes a deterministic
head step. Conversion is symmetric, transitive, and compatible with every
constructor, including both sorts of types. Constructor injectivity follows
from confluence of parallel contraction, independently of typing.
-/

@[expose] def liftDIndex (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => r n + 1

@[expose] def replaceD {α : Type} (mk : Nat → α) (i : Nat) (x : α) (j : Nat) : α :=
  if j = i then x else mk (if i < j then j - 1 else j)

/-! ## Values and computations (Figure 3)
Types are terms. Both hierarchies have their own successor and U and F
preserve levels. Context entries are types in the *tail* of the context. -/
inductive DCBPVUniv where
  | valUniv (lvl : Nat)
  | compUniv (lvl : Nat)
  deriving DecidableEq

theorem dcbpv_universes_distinct (i j : Nat) :
    DCBPVUniv.valUniv i ≠ DCBPVUniv.compUniv j := by intro h; cases h

mutual
  inductive DCBPVVal where
    | bvar (a : Nat)
    | lit (a : UInt64)
    | thunk (a : DCBPVComp)
    | word
    | univ (a : Nat)
    | U (a : DCBPVComp)
    | eqTy (a : DCBPVVal) (b : DCBPVVal) (c : DCBPVVal)
    | refl
    | sigma (a : DCBPVVal) (b : DCBPVVal)
    | pair (a : DCBPVVal) (b : DCBPVVal)
    | sum (a : DCBPVVal) (b : DCBPVVal)
    | inl (a : DCBPVVal)
    | inr (a : DCBPVVal)
    deriving DecidableEq
  inductive DCBPVComp where
    | ret (a : DCBPVVal)
    | force (a : DCBPVVal)
    | letSync (a : DCBPVComp) (b : DCBPVComp)
    | dlet (a : DCBPVComp) (b : DCBPVComp)
    | univ (a : Nat)
    | F (a : DCBPVVal)
    | pi (a : DCBPVVal) (b : DCBPVComp)
    | lam (a : DCBPVVal) (b : DCBPVComp)
    | app (a : DCBPVComp) (b : DCBPVVal)
    | recPair (a : DCBPVVal) (b : DCBPVComp) (c : DCBPVComp)
    | recSum (a : DCBPVVal) (b : DCBPVComp) (c : DCBPVComp) (d : DCBPVComp)
    | recEq (a : DCBPVVal) (b : DCBPVComp) (c : DCBPVComp)
    deriving DecidableEq
end

mutual
  @[expose] def renDCBPVVal (r : Nat → Nat) : DCBPVVal → DCBPVVal
    | .bvar a => .bvar (r a)
    | .lit a => .lit a
    | .thunk a => .thunk (renDCBPVComp r a)
    | .word => .word
    | .univ a => .univ a
    | .U a => .U (renDCBPVComp r a)
    | .eqTy a b c => .eqTy (renDCBPVVal r a) (renDCBPVVal r b) (renDCBPVVal r c)
    | .refl => .refl
    | .sigma a b => .sigma (renDCBPVVal r a) (renDCBPVVal (liftDIndex r) b)
    | .pair a b => .pair (renDCBPVVal r a) (renDCBPVVal r b)
    | .sum a b => .sum (renDCBPVVal r a) (renDCBPVVal r b)
    | .inl a => .inl (renDCBPVVal r a)
    | .inr a => .inr (renDCBPVVal r a)
  @[expose] def renDCBPVComp (r : Nat → Nat) : DCBPVComp → DCBPVComp
    | .ret a => .ret (renDCBPVVal r a)
    | .force a => .force (renDCBPVVal r a)
    | .letSync a b => .letSync (renDCBPVComp r a) (renDCBPVComp (liftDIndex r) b)
    | .dlet a b => .dlet (renDCBPVComp r a) (renDCBPVComp (liftDIndex r) b)
    | .univ a => .univ a
    | .F a => .F (renDCBPVVal r a)
    | .pi a b => .pi (renDCBPVVal r a) (renDCBPVComp (liftDIndex r) b)
    | .lam a b => .lam (renDCBPVVal r a) (renDCBPVComp (liftDIndex r) b)
    | .app a b => .app (renDCBPVComp r a) (renDCBPVVal r b)
    | .recPair a b c => .recPair (renDCBPVVal r a) (renDCBPVComp r b) (renDCBPVComp r c)
    | .recSum a b c d => .recSum (renDCBPVVal r a) (renDCBPVComp r b) (renDCBPVComp r c) (renDCBPVComp r d)
    | .recEq a b c => .recEq (renDCBPVVal r a) (renDCBPVComp r b) (renDCBPVComp r c)
end

@[expose] def shiftDCBPVVal := renDCBPVVal Nat.succ
@[expose] def shiftDCBPVComp := renDCBPVComp Nat.succ

@[expose] def liftDC (σ : Nat → DCBPVVal) : Nat → DCBPVVal
  | 0 => .bvar 0
  | i+1 => shiftDCBPVVal (σ i)

mutual
  @[expose] def subDCBPVVal (r : Nat → DCBPVVal) : DCBPVVal → DCBPVVal
    | .bvar a => r a
    | .lit a => .lit a
    | .thunk a => .thunk (subDCBPVComp r a)
    | .word => .word
    | .univ a => .univ a
    | .U a => .U (subDCBPVComp r a)
    | .eqTy a b c => .eqTy (subDCBPVVal r a) (subDCBPVVal r b) (subDCBPVVal r c)
    | .refl => .refl
    | .sigma a b => .sigma (subDCBPVVal r a) (subDCBPVVal (liftDC r) b)
    | .pair a b => .pair (subDCBPVVal r a) (subDCBPVVal r b)
    | .sum a b => .sum (subDCBPVVal r a) (subDCBPVVal r b)
    | .inl a => .inl (subDCBPVVal r a)
    | .inr a => .inr (subDCBPVVal r a)
  @[expose] def subDCBPVComp (r : Nat → DCBPVVal) : DCBPVComp → DCBPVComp
    | .ret a => .ret (subDCBPVVal r a)
    | .force a => .force (subDCBPVVal r a)
    | .letSync a b => .letSync (subDCBPVComp r a) (subDCBPVComp (liftDC r) b)
    | .dlet a b => .dlet (subDCBPVComp r a) (subDCBPVComp (liftDC r) b)
    | .univ a => .univ a
    | .F a => .F (subDCBPVVal r a)
    | .pi a b => .pi (subDCBPVVal r a) (subDCBPVComp (liftDC r) b)
    | .lam a b => .lam (subDCBPVVal r a) (subDCBPVComp (liftDC r) b)
    | .app a b => .app (subDCBPVComp r a) (subDCBPVVal r b)
    | .recPair a b c => .recPair (subDCBPVVal r a) (subDCBPVComp r b) (subDCBPVComp r c)
    | .recSum a b c d => .recSum (subDCBPVVal r a) (subDCBPVComp r b) (subDCBPVComp r c) (subDCBPVComp r d)
    | .recEq a b c => .recEq (subDCBPVVal r a) (subDCBPVComp r b) (subDCBPVComp r c)
end

@[expose] def dcSingle (depth : Nat) (arg : DCBPVVal) (i : Nat) : DCBPVVal :=
  replaceD .bvar depth arg i

@[expose] def substDCBPVVal (depth : Nat) (arg : DCBPVVal) := subDCBPVVal (dcSingle depth arg)
@[expose] def substDCBPVComp (depth : Nat) (arg : DCBPVVal) := subDCBPVComp (dcSingle depth arg)

theorem liftDC_single (d : Nat) (v : DCBPVVal) :
    liftDC (dcSingle d v) = dcSingle (d+1) (shiftDCBPVVal v) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [liftDC, dcSingle, replaceD, Nat.succ.injEq, Nat.succ_lt_succ_iff]
    cases Nat.decEq i d with
    | isTrue e => rw [ite_eq_left e, ite_eq_left e]
    | isFalse e =>
      rw [ite_eq_right e, ite_eq_right e]
      cases Nat.decLt d i with
      | isTrue h =>
        rw [ite_eq_left h, ite_eq_left h]
        exact congrArg DCBPVVal.bvar (Nat.sub_add_cancel (Nat.le_trans (Nat.succ_pos d) h))
      | isFalse h => rw [ite_eq_right h, ite_eq_right h]; rfl

private theorem dc_ren_ren_lift (f : (Nat → Nat)) (g : (Nat → Nat)) :
    liftDIndex (fun i => f (g i)) =
      (fun i => (liftDIndex f) (liftDIndex g i)) := by
  funext i
  cases i with
  | zero => rfl
  | succ => rfl

mutual
  theorem dc_ren_ren_val (f : (Nat → Nat)) (g : (Nat → Nat)) :
      (x : DCBPVVal) → renDCBPVVal f (renDCBPVVal g x) = renDCBPVVal (fun i => f (g i)) x
    | .bvar a => rfl
    | .lit a => rfl
    | .thunk a => by simp only [renDCBPVVal, dc_ren_ren_comp _ _ a]
    | .word => rfl
    | .univ a => rfl
    | .U a => by simp only [renDCBPVVal, dc_ren_ren_comp _ _ a]
    | .eqTy a b c => by simp only [renDCBPVVal, dc_ren_ren_val _ _ a, dc_ren_ren_val _ _ b, dc_ren_ren_val _ _ c]
    | .refl => rfl
    | .sigma a b => by simp only [renDCBPVVal, dc_ren_ren_val _ _ a, dc_ren_ren_val _ _ b, dc_ren_ren_lift]
    | .pair a b => by simp only [renDCBPVVal, dc_ren_ren_val _ _ a, dc_ren_ren_val _ _ b]
    | .sum a b => by simp only [renDCBPVVal, dc_ren_ren_val _ _ a, dc_ren_ren_val _ _ b]
    | .inl a => by simp only [renDCBPVVal, dc_ren_ren_val _ _ a]
    | .inr a => by simp only [renDCBPVVal, dc_ren_ren_val _ _ a]
  theorem dc_ren_ren_comp (f : (Nat → Nat)) (g : (Nat → Nat)) :
      (x : DCBPVComp) → renDCBPVComp f (renDCBPVComp g x) = renDCBPVComp (fun i => f (g i)) x
    | .ret a => by simp only [renDCBPVComp, dc_ren_ren_val _ _ a]
    | .force a => by simp only [renDCBPVComp, dc_ren_ren_val _ _ a]
    | .letSync a b => by simp only [renDCBPVComp, dc_ren_ren_comp _ _ a, dc_ren_ren_comp _ _ b, dc_ren_ren_lift]
    | .dlet a b => by simp only [renDCBPVComp, dc_ren_ren_comp _ _ a, dc_ren_ren_comp _ _ b, dc_ren_ren_lift]
    | .univ a => rfl
    | .F a => by simp only [renDCBPVComp, dc_ren_ren_val _ _ a]
    | .pi a b => by simp only [renDCBPVComp, dc_ren_ren_val _ _ a, dc_ren_ren_comp _ _ b, dc_ren_ren_lift]
    | .lam a b => by simp only [renDCBPVComp, dc_ren_ren_val _ _ a, dc_ren_ren_comp _ _ b, dc_ren_ren_lift]
    | .app a b => by simp only [renDCBPVComp, dc_ren_ren_comp _ _ a, dc_ren_ren_val _ _ b]
    | .recPair a b c => by simp only [renDCBPVComp, dc_ren_ren_val _ _ a, dc_ren_ren_comp _ _ b, dc_ren_ren_comp _ _ c]
    | .recSum a b c d => by simp only [renDCBPVComp, dc_ren_ren_val _ _ a, dc_ren_ren_comp _ _ b, dc_ren_ren_comp _ _ c, dc_ren_ren_comp _ _ d]
    | .recEq a b c => by simp only [renDCBPVComp, dc_ren_ren_val _ _ a, dc_ren_ren_comp _ _ b, dc_ren_ren_comp _ _ c]
end

private theorem dc_sub_ren_lift (f : (Nat → DCBPVVal)) (g : (Nat → Nat)) :
    liftDC (fun i => f (g i)) =
      (fun i => (liftDC f) (liftDIndex g i)) := by
  funext i
  cases i with
  | zero => rfl
  | succ => rfl

mutual
  theorem dc_sub_ren_val (f : (Nat → DCBPVVal)) (g : (Nat → Nat)) :
      (x : DCBPVVal) → subDCBPVVal f (renDCBPVVal g x) = subDCBPVVal (fun i => f (g i)) x
    | .bvar a => rfl
    | .lit a => rfl
    | .thunk a => by simp only [subDCBPVVal, renDCBPVVal, dc_sub_ren_comp _ _ a]
    | .word => rfl
    | .univ a => rfl
    | .U a => by simp only [subDCBPVVal, renDCBPVVal, dc_sub_ren_comp _ _ a]
    | .eqTy a b c => by simp only [subDCBPVVal, renDCBPVVal, dc_sub_ren_val _ _ a, dc_sub_ren_val _ _ b, dc_sub_ren_val _ _ c]
    | .refl => rfl
    | .sigma a b => by simp only [subDCBPVVal, renDCBPVVal, dc_sub_ren_val _ _ a, dc_sub_ren_val _ _ b, dc_sub_ren_lift]
    | .pair a b => by simp only [subDCBPVVal, renDCBPVVal, dc_sub_ren_val _ _ a, dc_sub_ren_val _ _ b]
    | .sum a b => by simp only [subDCBPVVal, renDCBPVVal, dc_sub_ren_val _ _ a, dc_sub_ren_val _ _ b]
    | .inl a => by simp only [subDCBPVVal, renDCBPVVal, dc_sub_ren_val _ _ a]
    | .inr a => by simp only [subDCBPVVal, renDCBPVVal, dc_sub_ren_val _ _ a]
  theorem dc_sub_ren_comp (f : (Nat → DCBPVVal)) (g : (Nat → Nat)) :
      (x : DCBPVComp) → subDCBPVComp f (renDCBPVComp g x) = subDCBPVComp (fun i => f (g i)) x
    | .ret a => by simp only [subDCBPVComp, renDCBPVComp, dc_sub_ren_val _ _ a]
    | .force a => by simp only [subDCBPVComp, renDCBPVComp, dc_sub_ren_val _ _ a]
    | .letSync a b => by simp only [subDCBPVComp, renDCBPVComp, dc_sub_ren_comp _ _ a, dc_sub_ren_comp _ _ b, dc_sub_ren_lift]
    | .dlet a b => by simp only [subDCBPVComp, renDCBPVComp, dc_sub_ren_comp _ _ a, dc_sub_ren_comp _ _ b, dc_sub_ren_lift]
    | .univ a => rfl
    | .F a => by simp only [subDCBPVComp, renDCBPVComp, dc_sub_ren_val _ _ a]
    | .pi a b => by simp only [subDCBPVComp, renDCBPVComp, dc_sub_ren_val _ _ a, dc_sub_ren_comp _ _ b, dc_sub_ren_lift]
    | .lam a b => by simp only [subDCBPVComp, renDCBPVComp, dc_sub_ren_val _ _ a, dc_sub_ren_comp _ _ b, dc_sub_ren_lift]
    | .app a b => by simp only [subDCBPVComp, renDCBPVComp, dc_sub_ren_comp _ _ a, dc_sub_ren_val _ _ b]
    | .recPair a b c => by simp only [subDCBPVComp, renDCBPVComp, dc_sub_ren_val _ _ a, dc_sub_ren_comp _ _ b, dc_sub_ren_comp _ _ c]
    | .recSum a b c d => by simp only [subDCBPVComp, renDCBPVComp, dc_sub_ren_val _ _ a, dc_sub_ren_comp _ _ b, dc_sub_ren_comp _ _ c, dc_sub_ren_comp _ _ d]
    | .recEq a b c => by simp only [subDCBPVComp, renDCBPVComp, dc_sub_ren_val _ _ a, dc_sub_ren_comp _ _ b, dc_sub_ren_comp _ _ c]
end

private theorem dc_ren_sub_lift (f : (Nat → Nat)) (g : (Nat → DCBPVVal)) :
    liftDC (fun i => renDCBPVVal f (g i)) =
      (fun i => renDCBPVVal (liftDIndex f) (liftDC g i)) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [liftDC, shiftDCBPVVal, dc_ren_ren_val]
    rfl

mutual
  theorem dc_ren_sub_val (f : (Nat → Nat)) (g : (Nat → DCBPVVal)) :
      (x : DCBPVVal) → renDCBPVVal f (subDCBPVVal g x) = subDCBPVVal (fun i => renDCBPVVal f (g i)) x
    | .bvar a => rfl
    | .lit a => rfl
    | .thunk a => by simp only [renDCBPVVal, subDCBPVVal, dc_ren_sub_comp _ _ a]
    | .word => rfl
    | .univ a => rfl
    | .U a => by simp only [renDCBPVVal, subDCBPVVal, dc_ren_sub_comp _ _ a]
    | .eqTy a b c => by simp only [renDCBPVVal, subDCBPVVal, dc_ren_sub_val _ _ a, dc_ren_sub_val _ _ b, dc_ren_sub_val _ _ c]
    | .refl => rfl
    | .sigma a b => by simp only [renDCBPVVal, subDCBPVVal, dc_ren_sub_val _ _ a, dc_ren_sub_val _ _ b, dc_ren_sub_lift]
    | .pair a b => by simp only [renDCBPVVal, subDCBPVVal, dc_ren_sub_val _ _ a, dc_ren_sub_val _ _ b]
    | .sum a b => by simp only [renDCBPVVal, subDCBPVVal, dc_ren_sub_val _ _ a, dc_ren_sub_val _ _ b]
    | .inl a => by simp only [renDCBPVVal, subDCBPVVal, dc_ren_sub_val _ _ a]
    | .inr a => by simp only [renDCBPVVal, subDCBPVVal, dc_ren_sub_val _ _ a]
  theorem dc_ren_sub_comp (f : (Nat → Nat)) (g : (Nat → DCBPVVal)) :
      (x : DCBPVComp) → renDCBPVComp f (subDCBPVComp g x) = subDCBPVComp (fun i => renDCBPVVal f (g i)) x
    | .ret a => by simp only [renDCBPVComp, subDCBPVComp, dc_ren_sub_val _ _ a]
    | .force a => by simp only [renDCBPVComp, subDCBPVComp, dc_ren_sub_val _ _ a]
    | .letSync a b => by simp only [renDCBPVComp, subDCBPVComp, dc_ren_sub_comp _ _ a, dc_ren_sub_comp _ _ b, dc_ren_sub_lift]
    | .dlet a b => by simp only [renDCBPVComp, subDCBPVComp, dc_ren_sub_comp _ _ a, dc_ren_sub_comp _ _ b, dc_ren_sub_lift]
    | .univ a => rfl
    | .F a => by simp only [renDCBPVComp, subDCBPVComp, dc_ren_sub_val _ _ a]
    | .pi a b => by simp only [renDCBPVComp, subDCBPVComp, dc_ren_sub_val _ _ a, dc_ren_sub_comp _ _ b, dc_ren_sub_lift]
    | .lam a b => by simp only [renDCBPVComp, subDCBPVComp, dc_ren_sub_val _ _ a, dc_ren_sub_comp _ _ b, dc_ren_sub_lift]
    | .app a b => by simp only [renDCBPVComp, subDCBPVComp, dc_ren_sub_comp _ _ a, dc_ren_sub_val _ _ b]
    | .recPair a b c => by simp only [renDCBPVComp, subDCBPVComp, dc_ren_sub_val _ _ a, dc_ren_sub_comp _ _ b, dc_ren_sub_comp _ _ c]
    | .recSum a b c d => by simp only [renDCBPVComp, subDCBPVComp, dc_ren_sub_val _ _ a, dc_ren_sub_comp _ _ b, dc_ren_sub_comp _ _ c, dc_ren_sub_comp _ _ d]
    | .recEq a b c => by simp only [renDCBPVComp, subDCBPVComp, dc_ren_sub_val _ _ a, dc_ren_sub_comp _ _ b, dc_ren_sub_comp _ _ c]
end

private theorem dc_sub_sub_lift (f : (Nat → DCBPVVal)) (g : (Nat → DCBPVVal)) :
    liftDC (fun i => subDCBPVVal f (g i)) =
      (fun i => subDCBPVVal (liftDC f) (liftDC g i)) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [liftDC, shiftDCBPVVal, dc_ren_sub_val, dc_sub_ren_val]

mutual
  theorem dc_sub_sub_val (f : (Nat → DCBPVVal)) (g : (Nat → DCBPVVal)) :
      (x : DCBPVVal) → subDCBPVVal f (subDCBPVVal g x) = subDCBPVVal (fun i => subDCBPVVal f (g i)) x
    | .bvar a => rfl
    | .lit a => rfl
    | .thunk a => by simp only [subDCBPVVal, dc_sub_sub_comp _ _ a]
    | .word => rfl
    | .univ a => rfl
    | .U a => by simp only [subDCBPVVal, dc_sub_sub_comp _ _ a]
    | .eqTy a b c => by simp only [subDCBPVVal, dc_sub_sub_val _ _ a, dc_sub_sub_val _ _ b, dc_sub_sub_val _ _ c]
    | .refl => rfl
    | .sigma a b => by simp only [subDCBPVVal, dc_sub_sub_val _ _ a, dc_sub_sub_val _ _ b, dc_sub_sub_lift]
    | .pair a b => by simp only [subDCBPVVal, dc_sub_sub_val _ _ a, dc_sub_sub_val _ _ b]
    | .sum a b => by simp only [subDCBPVVal, dc_sub_sub_val _ _ a, dc_sub_sub_val _ _ b]
    | .inl a => by simp only [subDCBPVVal, dc_sub_sub_val _ _ a]
    | .inr a => by simp only [subDCBPVVal, dc_sub_sub_val _ _ a]
  theorem dc_sub_sub_comp (f : (Nat → DCBPVVal)) (g : (Nat → DCBPVVal)) :
      (x : DCBPVComp) → subDCBPVComp f (subDCBPVComp g x) = subDCBPVComp (fun i => subDCBPVVal f (g i)) x
    | .ret a => by simp only [subDCBPVComp, dc_sub_sub_val _ _ a]
    | .force a => by simp only [subDCBPVComp, dc_sub_sub_val _ _ a]
    | .letSync a b => by simp only [subDCBPVComp, dc_sub_sub_comp _ _ a, dc_sub_sub_comp _ _ b, dc_sub_sub_lift]
    | .dlet a b => by simp only [subDCBPVComp, dc_sub_sub_comp _ _ a, dc_sub_sub_comp _ _ b, dc_sub_sub_lift]
    | .univ a => rfl
    | .F a => by simp only [subDCBPVComp, dc_sub_sub_val _ _ a]
    | .pi a b => by simp only [subDCBPVComp, dc_sub_sub_val _ _ a, dc_sub_sub_comp _ _ b, dc_sub_sub_lift]
    | .lam a b => by simp only [subDCBPVComp, dc_sub_sub_val _ _ a, dc_sub_sub_comp _ _ b, dc_sub_sub_lift]
    | .app a b => by simp only [subDCBPVComp, dc_sub_sub_comp _ _ a, dc_sub_sub_val _ _ b]
    | .recPair a b c => by simp only [subDCBPVComp, dc_sub_sub_val _ _ a, dc_sub_sub_comp _ _ b, dc_sub_sub_comp _ _ c]
    | .recSum a b c d => by simp only [subDCBPVComp, dc_sub_sub_val _ _ a, dc_sub_sub_comp _ _ b, dc_sub_sub_comp _ _ c, dc_sub_sub_comp _ _ d]
    | .recEq a b c => by simp only [subDCBPVComp, dc_sub_sub_val _ _ a, dc_sub_sub_comp _ _ b, dc_sub_sub_comp _ _ c]
end

-- Use the ordinary eliminator here. Sparse matching introduces a bit test
-- and a transitive choice dependency into typed dependent let reduction.
set_option backward.match.sparseCases false in
@[expose] def stepDCBPV : DCBPVComp → Option DCBPVComp
  | .force (.thunk c) => some c
  | .app (.lam _ c) v => some (substDCBPVComp 0 v c)
  | .app t v => (stepDCBPV t).map fun t' => .app t' v
  | .letSync (.ret v) b | .dlet (.ret v) b => some (substDCBPVComp 0 v b)
  | .letSync s b => (stepDCBPV s).map fun s' => .letSync s' b
  | .dlet s b => (stepDCBPV s).map fun s' => .dlet s' b
  | .recSum (.inl v) _ l _ => some (.app l v)
  | .recSum (.inr v) _ _ r => some (.app r v)
  | .recPair (.pair v w) _ u => some (.app (.app u v) w)
  | .recEq .refl _ u => some u
  | _ => none

theorem letSync_return_beta (v : DCBPVVal) (body : DCBPVComp) :
    stepDCBPV (.letSync (.ret v) body) = some (substDCBPVComp 0 v body) := rfl

theorem dcbpv_open_bvar_decrement_regression :
    stepDCBPV (.letSync (.ret (.lit 0)) (.ret (.bvar 1))) = some (.ret (.bvar 0)) := rfl

theorem dcbpv_capture_regression :
    stepDCBPV (.dlet (.ret (.bvar 0)) (.letSync (.ret (.bvar 0)) (.ret (.bvar 1)))) =
      some (.letSync (.ret (.bvar 0)) (.ret (.bvar 1))) := rfl

theorem dcbpv_letSync_force_thunk_witness :
    let prog : DCBPVComp := .letSync (.force (.thunk (.ret (.lit 99)))) (.ret (.bvar 0))
    match stepDCBPV prog with
    | some mid => stepDCBPV mid = some (.ret (.lit 99))
    | none => False := rfl

private theorem liftDIndex_id : liftDIndex id = id := by
  funext i; cases i <;> rfl
mutual
  theorem dc_ren_id_Val : (v : DCBPVVal) → renDCBPVVal id v = v
    | .bvar a => rfl
    | .lit a => rfl
    | .thunk a => by simp only [renDCBPVVal, dc_ren_id_Comp a]
    | .word => rfl
    | .univ a => rfl
    | .U a => by simp only [renDCBPVVal, dc_ren_id_Comp a]
    | .eqTy a b c => by simp only [renDCBPVVal, dc_ren_id_Val a, dc_ren_id_Val b, dc_ren_id_Val c]
    | .refl => rfl
    | .sigma a b => by simp only [renDCBPVVal, liftDIndex_id, dc_ren_id_Val a, dc_ren_id_Val b]
    | .pair a b => by simp only [renDCBPVVal, dc_ren_id_Val a, dc_ren_id_Val b]
    | .sum a b => by simp only [renDCBPVVal, dc_ren_id_Val a, dc_ren_id_Val b]
    | .inl a => by simp only [renDCBPVVal, dc_ren_id_Val a]
    | .inr a => by simp only [renDCBPVVal, dc_ren_id_Val a]
  theorem dc_ren_id_Comp : (v : DCBPVComp) → renDCBPVComp id v = v
    | .ret a => by simp only [renDCBPVComp, dc_ren_id_Val a]
    | .force a => by simp only [renDCBPVComp, dc_ren_id_Val a]
    | .letSync a b => by simp only [renDCBPVComp, liftDIndex_id, dc_ren_id_Comp a, dc_ren_id_Comp b]
    | .dlet a b => by simp only [renDCBPVComp, liftDIndex_id, dc_ren_id_Comp a, dc_ren_id_Comp b]
    | .univ a => rfl
    | .F a => by simp only [renDCBPVComp, dc_ren_id_Val a]
    | .pi a b => by simp only [renDCBPVComp, liftDIndex_id, dc_ren_id_Val a, dc_ren_id_Comp b]
    | .lam a b => by simp only [renDCBPVComp, liftDIndex_id, dc_ren_id_Val a, dc_ren_id_Comp b]
    | .app a b => by simp only [renDCBPVComp, dc_ren_id_Comp a, dc_ren_id_Val b]
    | .recPair a b c => by simp only [renDCBPVComp, dc_ren_id_Val a, dc_ren_id_Comp b, dc_ren_id_Comp c]
    | .recSum a b c d => by simp only [renDCBPVComp, dc_ren_id_Val a, dc_ren_id_Comp b, dc_ren_id_Comp c, dc_ren_id_Comp d]
    | .recEq a b c => by simp only [renDCBPVComp, dc_ren_id_Val a, dc_ren_id_Comp b, dc_ren_id_Comp c]
end

private theorem liftDC_id : liftDC DCBPVVal.bvar = DCBPVVal.bvar := by
  funext i; cases i <;> rfl
mutual
  theorem dc_sub_id_Val : (v : DCBPVVal) → subDCBPVVal DCBPVVal.bvar v = v
    | .bvar a => rfl
    | .lit a => rfl
    | .thunk a => by simp only [subDCBPVVal, dc_sub_id_Comp a]
    | .word => rfl
    | .univ a => rfl
    | .U a => by simp only [subDCBPVVal, dc_sub_id_Comp a]
    | .eqTy a b c => by simp only [subDCBPVVal, dc_sub_id_Val a, dc_sub_id_Val b, dc_sub_id_Val c]
    | .refl => rfl
    | .sigma a b => by simp only [subDCBPVVal, liftDC_id, dc_sub_id_Val a, dc_sub_id_Val b]
    | .pair a b => by simp only [subDCBPVVal, dc_sub_id_Val a, dc_sub_id_Val b]
    | .sum a b => by simp only [subDCBPVVal, dc_sub_id_Val a, dc_sub_id_Val b]
    | .inl a => by simp only [subDCBPVVal, dc_sub_id_Val a]
    | .inr a => by simp only [subDCBPVVal, dc_sub_id_Val a]
  theorem dc_sub_id_Comp : (v : DCBPVComp) → subDCBPVComp DCBPVVal.bvar v = v
    | .ret a => by simp only [subDCBPVComp, dc_sub_id_Val a]
    | .force a => by simp only [subDCBPVComp, dc_sub_id_Val a]
    | .letSync a b => by simp only [subDCBPVComp, liftDC_id, dc_sub_id_Comp a, dc_sub_id_Comp b]
    | .dlet a b => by simp only [subDCBPVComp, liftDC_id, dc_sub_id_Comp a, dc_sub_id_Comp b]
    | .univ a => rfl
    | .F a => by simp only [subDCBPVComp, dc_sub_id_Val a]
    | .pi a b => by simp only [subDCBPVComp, liftDC_id, dc_sub_id_Val a, dc_sub_id_Comp b]
    | .lam a b => by simp only [subDCBPVComp, liftDC_id, dc_sub_id_Val a, dc_sub_id_Comp b]
    | .app a b => by simp only [subDCBPVComp, dc_sub_id_Comp a, dc_sub_id_Val b]
    | .recPair a b c => by simp only [subDCBPVComp, dc_sub_id_Val a, dc_sub_id_Comp b, dc_sub_id_Comp c]
    | .recSum a b c d => by simp only [subDCBPVComp, dc_sub_id_Val a, dc_sub_id_Comp b, dc_sub_id_Comp c, dc_sub_id_Comp d]
    | .recEq a b c => by simp only [subDCBPVComp, dc_sub_id_Val a, dc_sub_id_Comp b, dc_sub_id_Comp c]
end

theorem dc_cancel_Val (v : DCBPVVal) (x : DCBPVVal) :
    substDCBPVVal 0 v (shiftDCBPVVal x) = x := by
  rw [substDCBPVVal, shiftDCBPVVal, dc_sub_ren_val]
  have e : (fun i => dcSingle 0 v (Nat.succ i)) = DCBPVVal.bvar := by
    funext i; simp [dcSingle, replaceD]
  rw [e, dc_sub_id_Val]

theorem dc_cancel_Comp (v : DCBPVVal) (x : DCBPVComp) :
    substDCBPVComp 0 v (shiftDCBPVComp x) = x := by
  rw [substDCBPVComp, shiftDCBPVComp, dc_sub_ren_comp]
  have e : (fun i => dcSingle 0 v (Nat.succ i)) = DCBPVVal.bvar := by
    funext i; simp [dcSingle, replaceD]
  rw [e, dc_sub_id_Comp]

theorem dc_ren_shift_Val (f : Nat → Nat) (x : DCBPVVal) :
    renDCBPVVal (liftDIndex f) (shiftDCBPVVal x) = shiftDCBPVVal (renDCBPVVal f x) := by
  unfold shiftDCBPVVal
  rw [dc_ren_ren_val, dc_ren_ren_val (f := Nat.succ)]
  rfl

theorem dc_ren_single_Val (f : Nat → Nat) (v : DCBPVVal) (x : DCBPVVal) :
    renDCBPVVal f (substDCBPVVal 0 v x) =
    substDCBPVVal 0 (renDCBPVVal f v) (renDCBPVVal (liftDIndex f) x) := by
  unfold substDCBPVVal
  rw [dc_ren_sub_val, dc_sub_ren_val]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i => simp [dcSingle, replaceD, liftDIndex, renDCBPVVal]

theorem dc_ren_shift_Comp (f : Nat → Nat) (x : DCBPVComp) :
    renDCBPVComp (liftDIndex f) (shiftDCBPVComp x) = shiftDCBPVComp (renDCBPVComp f x) := by
  unfold shiftDCBPVComp
  rw [dc_ren_ren_comp, dc_ren_ren_comp (f := Nat.succ)]
  rfl

theorem dc_ren_single_Comp (f : Nat → Nat) (v : DCBPVVal) (x : DCBPVComp) :
    renDCBPVComp f (substDCBPVComp 0 v x) =
    substDCBPVComp 0 (renDCBPVVal f v) (renDCBPVComp (liftDIndex f) x) := by
  unfold substDCBPVComp
  rw [dc_ren_sub_comp, dc_sub_ren_comp]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i => simp [dcSingle, replaceD, liftDIndex, renDCBPVVal]

theorem dc_sub_shift_Val (f : Nat → DCBPVVal) (x : DCBPVVal) :
    subDCBPVVal (liftDC f) (shiftDCBPVVal x) = shiftDCBPVVal (subDCBPVVal f x) := by
  unfold shiftDCBPVVal
  rw [dc_sub_ren_val, dc_ren_sub_val]
  rfl

theorem dc_sub_single_Val (f : Nat → DCBPVVal) (v : DCBPVVal) (x : DCBPVVal) :
    subDCBPVVal f (substDCBPVVal 0 v x) =
    substDCBPVVal 0 (subDCBPVVal f v) (subDCBPVVal (liftDC f) x) := by
  unfold substDCBPVVal
  rw [dc_sub_sub_val, dc_sub_sub_val]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    rw [liftDC]
    change _ = substDCBPVVal 0 (subDCBPVVal f v) (shiftDCBPVVal (f i))
    rw [dc_cancel_Val]
    simp [dcSingle, replaceD, subDCBPVVal]

theorem dc_sub_shift_Comp (f : Nat → DCBPVVal) (x : DCBPVComp) :
    subDCBPVComp (liftDC f) (shiftDCBPVComp x) = shiftDCBPVComp (subDCBPVComp f x) := by
  unfold shiftDCBPVComp
  rw [dc_sub_ren_comp, dc_ren_sub_comp]
  rfl

theorem dc_sub_single_Comp (f : Nat → DCBPVVal) (v : DCBPVVal) (x : DCBPVComp) :
    subDCBPVComp f (substDCBPVComp 0 v x) =
    substDCBPVComp 0 (subDCBPVVal f v) (subDCBPVComp (liftDC f) x) := by
  unfold substDCBPVComp
  rw [dc_sub_sub_comp, dc_sub_sub_comp]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    rw [liftDC]
    change _ = substDCBPVVal 0 (subDCBPVVal f v) (shiftDCBPVVal (f i))
    rw [dc_cancel_Val]
    simp [dcSingle, replaceD, subDCBPVVal]

inductive DCRed : DCBPVComp → DCBPVComp → Prop where
  | force {c} : DCRed (.force (.thunk c)) c
  | head {t u v} : DCRed t u → DCRed (.app t v) (.app u v)
  | beta {A b v} : DCRed (.app (.lam A b) v) (substDCBPVComp 0 v b)
  | letRet {v b} : DCRed (.letSync (.ret v) b) (substDCBPVComp 0 v b)
  | dletRet {v b} : DCRed (.dlet (.ret v) b) (substDCBPVComp 0 v b)
  | bind {s t b} : DCRed s t → DCRed (.letSync s b) (.letSync t b)
  | dbind {s t b} : DCRed s t → DCRed (.dlet s b) (.dlet t b)
  | pair {v w M f} : DCRed (.recPair (.pair v w) M f) (.app (.app f v) w)
  | inl {v M l r} : DCRed (.recSum (.inl v) M l r) (.app l v)
  | inr {v M l r} : DCRed (.recSum (.inr v) M l r) (.app r v)
  | eq {M f} : DCRed (.recEq .refl M f) f

theorem dcRed_closed_witness : DCRed (.force (.thunk (.ret (.lit 0)))) (.ret (.lit 0)) := .force

theorem stepDCBPV_red {t u} (h : stepDCBPV t = some u) : DCRed t u := by
  unfold stepDCBPV at h
  split at h
  all_goals first
    | (cases h; constructor)
    | (obtain ⟨_, hs, rfl⟩ := Option.map_eq_some_iff.mp h
       exact .bind (stepDCBPV_red hs))
    | (obtain ⟨_, hs, rfl⟩ := Option.map_eq_some_iff.mp h
       exact .dbind (stepDCBPV_red hs))
    | (obtain ⟨_, hs, rfl⟩ := Option.map_eq_some_iff.mp h
       exact .head (stepDCBPV_red hs))
    | cases h
termination_by sizeOf t
decreasing_by
  all_goals
    subst_vars
    simp_all only [DCBPVComp.letSync.sizeOf_spec, DCBPVComp.dlet.sizeOf_spec, DCBPVComp.app.sizeOf_spec]
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left (Nat.succ_pos _)) (Nat.le_add_right _ _)

theorem DCRed.ren (f : Nat → Nat) {t u} (h : DCRed t u) :
    DCRed (renDCBPVComp f t) (renDCBPVComp f u) := by
  induction h <;> simp only [renDCBPVComp, renDCBPVVal, dc_ren_single_Comp] <;> constructor
  all_goals assumption

theorem DCRed.sub (f : Nat → DCBPVVal) {t u} (h : DCRed t u) :
    DCRed (subDCBPVComp f t) (subDCBPVComp f u) := by
  induction h <;> simp only [subDCBPVComp, subDCBPVVal, dc_sub_single_Comp] <;> constructor
  all_goals assumption

theorem DCRed.step {t u} (r : DCRed t u) : stepDCBPV t = some u := by
  induction r with
  | @bind s t b _ ih | @dbind s t b _ ih =>
    cases s <;> first | cases ih | (rw [stepDCBPV, ih] <;> simp)
  | @head s t v _ ih =>
    cases s <;> first | cases ih | (rw [stepDCBPV, ih] <;> simp)
  | _ => rfl

/-- Deterministic head execution. Full conversion is defined separately below. -/
inductive DCSteps : DCBPVComp → DCBPVComp → Prop where
  | refl {t} : DCSteps t t
  | next {t u w} : DCRed t u → DCSteps u w → DCSteps t w

theorem dcSteps_closed_witness : DCSteps (.force (.thunk (.ret (.lit 0)))) (.ret (.lit 0)) :=
  .next .force .refl

theorem DCSteps.advance {t u w} (h : DCSteps t w) (r : DCRed t u)
    (n : stepDCBPV w = none) : DCSteps u w := by
  cases h with
  | refl => rw [r.step] at n; cases n
  | next e h =>
    cases Option.some.inj (r.step.symm.trans e.step)
    exact h

/-! ## Contextual conversion and parallel contraction

The only primitive conversion between different heads is one executable
step. Simultaneous changes of children are shorthand for successive changes
in separate contexts. No let reassociation is used. -/
mutual
  inductive DCValConv : DCBPVVal → DCBPVVal → Prop where
    | refl {x} : DCValConv x x
    | symm {x y} : DCValConv x y → DCValConv y x
    | trans {x y z} : DCValConv x y → DCValConv y z → DCValConv x z
    | thunk {a a₁} : DCConv a a₁ → DCValConv (.thunk a) (.thunk a₁)
    | U {a a₁} : DCConv a a₁ → DCValConv (.U a) (.U a₁)
    | eqTy {a b c a₁ b₁ c₁} : DCValConv a a₁ → DCValConv b b₁ → DCValConv c c₁ → DCValConv (.eqTy a b c) (.eqTy a₁ b₁ c₁)
    | sigma {a b a₁ b₁} : DCValConv a a₁ → DCValConv b b₁ → DCValConv (.sigma a b) (.sigma a₁ b₁)
    | pair {a b a₁ b₁} : DCValConv a a₁ → DCValConv b b₁ → DCValConv (.pair a b) (.pair a₁ b₁)
    | sum {a b a₁ b₁} : DCValConv a a₁ → DCValConv b b₁ → DCValConv (.sum a b) (.sum a₁ b₁)
    | inl {a a₁} : DCValConv a a₁ → DCValConv (.inl a) (.inl a₁)
    | inr {a a₁} : DCValConv a a₁ → DCValConv (.inr a) (.inr a₁)
  inductive DCConv : DCBPVComp → DCBPVComp → Prop where
    | refl {x} : DCConv x x
    | symm {x y} : DCConv x y → DCConv y x
    | trans {x y z} : DCConv x y → DCConv y z → DCConv x z
    | step {x y} : stepDCBPV x = some y → DCConv x y
    | ret {a a₁} : DCValConv a a₁ → DCConv (.ret a) (.ret a₁)
    | force {a a₁} : DCValConv a a₁ → DCConv (.force a) (.force a₁)
    | letSync {a b a₁ b₁} : DCConv a a₁ → DCConv b b₁ → DCConv (.letSync a b) (.letSync a₁ b₁)
    | dlet {a b a₁ b₁} : DCConv a a₁ → DCConv b b₁ → DCConv (.dlet a b) (.dlet a₁ b₁)
    | F {a a₁} : DCValConv a a₁ → DCConv (.F a) (.F a₁)
    | pi {a b a₁ b₁} : DCValConv a a₁ → DCConv b b₁ → DCConv (.pi a b) (.pi a₁ b₁)
    | lam {a b a₁ b₁} : DCValConv a a₁ → DCConv b b₁ → DCConv (.lam a b) (.lam a₁ b₁)
    | app {a b a₁ b₁} : DCConv a a₁ → DCValConv b b₁ → DCConv (.app a b) (.app a₁ b₁)
    | recPair {a b c a₁ b₁ c₁} : DCValConv a a₁ → DCConv b b₁ → DCConv c c₁ → DCConv (.recPair a b c) (.recPair a₁ b₁ c₁)
    | recSum {a b c d a₁ b₁ c₁ d₁} : DCValConv a a₁ → DCConv b b₁ → DCConv c c₁ → DCConv d d₁ → DCConv (.recSum a b c d) (.recSum a₁ b₁ c₁ d₁)
    | recEq {a b c a₁ b₁ c₁} : DCValConv a a₁ → DCConv b b₁ → DCConv c c₁ → DCConv (.recEq a b c) (.recEq a₁ b₁ c₁)
end

mutual
  inductive DCParVal : DCBPVVal → DCBPVVal → Prop where
    | bvar {a} : DCParVal (.bvar a) (.bvar a)
    | lit {a} : DCParVal (.lit a) (.lit a)
    | thunk {a a₁} : DCPar a a₁ → DCParVal (.thunk a) (.thunk a₁)
    | word : DCParVal (.word) (.word)
    | univ {a} : DCParVal (.univ a) (.univ a)
    | U {a a₁} : DCPar a a₁ → DCParVal (.U a) (.U a₁)
    | eqTy {a b c a₁ b₁ c₁} : DCParVal a a₁ → DCParVal b b₁ → DCParVal c c₁ → DCParVal (.eqTy a b c) (.eqTy a₁ b₁ c₁)
    | reflVal : DCParVal (.refl) (.refl)
    | sigma {a b a₁ b₁} : DCParVal a a₁ → DCParVal b b₁ → DCParVal (.sigma a b) (.sigma a₁ b₁)
    | pair {a b a₁ b₁} : DCParVal a a₁ → DCParVal b b₁ → DCParVal (.pair a b) (.pair a₁ b₁)
    | sum {a b a₁ b₁} : DCParVal a a₁ → DCParVal b b₁ → DCParVal (.sum a b) (.sum a₁ b₁)
    | inl {a a₁} : DCParVal a a₁ → DCParVal (.inl a) (.inl a₁)
    | inr {a a₁} : DCParVal a a₁ → DCParVal (.inr a) (.inr a₁)
  inductive DCPar : DCBPVComp → DCBPVComp → Prop where
    | ret {a a₁} : DCParVal a a₁ → DCPar (.ret a) (.ret a₁)
    | force {a a₁} : DCParVal a a₁ → DCPar (.force a) (.force a₁)
    | letSync {a b a₁ b₁} : DCPar a a₁ → DCPar b b₁ → DCPar (.letSync a b) (.letSync a₁ b₁)
    | dlet {a b a₁ b₁} : DCPar a a₁ → DCPar b b₁ → DCPar (.dlet a b) (.dlet a₁ b₁)
    | univ {a} : DCPar (.univ a) (.univ a)
    | F {a a₁} : DCParVal a a₁ → DCPar (.F a) (.F a₁)
    | pi {a b a₁ b₁} : DCParVal a a₁ → DCPar b b₁ → DCPar (.pi a b) (.pi a₁ b₁)
    | lam {a b a₁ b₁} : DCParVal a a₁ → DCPar b b₁ → DCPar (.lam a b) (.lam a₁ b₁)
    | app {a b a₁ b₁} : DCPar a a₁ → DCParVal b b₁ → DCPar (.app a b) (.app a₁ b₁)
    | recPair {a b c a₁ b₁ c₁} : DCParVal a a₁ → DCPar b b₁ → DCPar c c₁ → DCPar (.recPair a b c) (.recPair a₁ b₁ c₁)
    | recSum {a b c d a₁ b₁ c₁ d₁} : DCParVal a a₁ → DCPar b b₁ → DCPar c c₁ → DCPar d d₁ → DCPar (.recSum a b c d) (.recSum a₁ b₁ c₁ d₁)
    | recEq {a b c a₁ b₁ c₁} : DCParVal a a₁ → DCPar b b₁ → DCPar c c₁ → DCPar (.recEq a b c) (.recEq a₁ b₁ c₁)
    | beta {A a b a₁ b₁} : DCPar a a₁ → DCParVal b b₁ →
        DCPar (.app (.lam A a) b) (substDCBPVComp 0 b₁ a₁)
    | forceThunk {a a₁} : DCPar a a₁ →
        DCPar (.force (.thunk a)) (a₁)
    | letRet {a b a₁ b₁} : DCParVal a a₁ → DCPar b b₁ →
        DCPar (.letSync (.ret a) b) (substDCBPVComp 0 a₁ b₁)
    | dletRet {a b a₁ b₁} : DCParVal a a₁ → DCPar b b₁ →
        DCPar (.dlet (.ret a) b) (substDCBPVComp 0 a₁ b₁)
    | pairElim {M a b c a₁ b₁ c₁} : DCParVal a a₁ → DCParVal b b₁ → DCPar c c₁ →
        DCPar (.recPair (.pair a b) M c) (.app (.app c₁ a₁) b₁)
    | inlElim {M R a b a₁ b₁} : DCParVal a a₁ → DCPar b b₁ →
        DCPar (.recSum (.inl a) M b R) (.app b₁ a₁)
    | inrElim {M L a b a₁ b₁} : DCParVal a a₁ → DCPar b b₁ →
        DCPar (.recSum (.inr a) M L b) (.app b₁ a₁)
    | eqElim {M a a₁} : DCPar a a₁ →
        DCPar (.recEq .refl M a) (a₁)
end

theorem dcConv_closed_witness : DCConv (.force (.thunk (.ret (.lit 0)))) (.ret (.lit 0)) :=
  .step rfl

theorem dcValConv_closed_witness :
    DCValConv (.thunk (.force (.thunk (.ret (.lit 0))))) (.thunk (.ret (.lit 0))) :=
  .thunk dcConv_closed_witness

theorem dcPar_closed_witness : DCPar (.force (.thunk (.ret (.lit 0)))) (.ret (.lit 0)) :=
  .forceThunk (.ret .lit)

theorem dcParVal_closed_witness : DCParVal (.thunk (.force (.thunk (.ret (.lit 0)))))
    (.thunk (.ret (.lit 0))) := .thunk dcPar_closed_witness

mutual
  theorem DCParVal.refl : (x : DCBPVVal) → DCParVal x x
    | .bvar _ => .bvar
    | .lit _ => .lit
    | .thunk a => .thunk (DCPar.refl a)
    | .word => .word
    | .univ _ => .univ
    | .U a => .U (DCPar.refl a)
    | .eqTy a b c => .eqTy (DCParVal.refl a) (DCParVal.refl b) (DCParVal.refl c)
    | .refl => .reflVal
    | .sigma a b => .sigma (DCParVal.refl a) (DCParVal.refl b)
    | .pair a b => .pair (DCParVal.refl a) (DCParVal.refl b)
    | .sum a b => .sum (DCParVal.refl a) (DCParVal.refl b)
    | .inl a => .inl (DCParVal.refl a)
    | .inr a => .inr (DCParVal.refl a)
  theorem DCPar.refl : (x : DCBPVComp) → DCPar x x
    | .ret a => .ret (DCParVal.refl a)
    | .force a => .force (DCParVal.refl a)
    | .letSync a b => .letSync (DCPar.refl a) (DCPar.refl b)
    | .dlet a b => .dlet (DCPar.refl a) (DCPar.refl b)
    | .univ _ => .univ
    | .F a => .F (DCParVal.refl a)
    | .pi a b => .pi (DCParVal.refl a) (DCPar.refl b)
    | .lam a b => .lam (DCParVal.refl a) (DCPar.refl b)
    | .app a b => .app (DCPar.refl a) (DCParVal.refl b)
    | .recPair a b c => .recPair (DCParVal.refl a) (DCPar.refl b) (DCPar.refl c)
    | .recSum a b c d => .recSum (DCParVal.refl a) (DCPar.refl b) (DCPar.refl c) (DCPar.refl d)
    | .recEq a b c => .recEq (DCParVal.refl a) (DCPar.refl b) (DCPar.refl c)
end

mutual
  theorem DCParVal.ren (f : Nat → Nat) {x y} :
      DCParVal x y → DCParVal (renDCBPVVal f x) (renDCBPVVal f y)
    | .bvar => .bvar
    | .lit => .lit
    | .thunk ha => .thunk (DCPar.ren f ha)
    | .word => .word
    | .univ => .univ
    | .U ha => .U (DCPar.ren f ha)
    | .eqTy ha hb hc => .eqTy (DCParVal.ren f ha) (DCParVal.ren f hb) (DCParVal.ren f hc)
    | .reflVal => .reflVal
    | .sigma ha hb => .sigma (DCParVal.ren f ha) (DCParVal.ren (liftDIndex f) hb)
    | .pair ha hb => .pair (DCParVal.ren f ha) (DCParVal.ren f hb)
    | .sum ha hb => .sum (DCParVal.ren f ha) (DCParVal.ren f hb)
    | .inl ha => .inl (DCParVal.ren f ha)
    | .inr ha => .inr (DCParVal.ren f ha)
  theorem DCPar.ren (f : Nat → Nat) {x y} :
      DCPar x y → DCPar (renDCBPVComp f x) (renDCBPVComp f y)
    | .ret ha => .ret (DCParVal.ren f ha)
    | .force ha => .force (DCParVal.ren f ha)
    | .letSync ha hb => .letSync (DCPar.ren f ha) (DCPar.ren (liftDIndex f) hb)
    | .dlet ha hb => .dlet (DCPar.ren f ha) (DCPar.ren (liftDIndex f) hb)
    | .univ => .univ
    | .F ha => .F (DCParVal.ren f ha)
    | .pi ha hb => .pi (DCParVal.ren f ha) (DCPar.ren (liftDIndex f) hb)
    | .lam ha hb => .lam (DCParVal.ren f ha) (DCPar.ren (liftDIndex f) hb)
    | .app ha hb => .app (DCPar.ren f ha) (DCParVal.ren f hb)
    | .recPair ha hb hc => .recPair (DCParVal.ren f ha) (DCPar.ren f hb) (DCPar.ren f hc)
    | .recSum ha hb hc hd => .recSum (DCParVal.ren f ha) (DCPar.ren f hb) (DCPar.ren f hc) (DCPar.ren f hd)
    | .recEq ha hb hc => .recEq (DCParVal.ren f ha) (DCPar.ren f hb) (DCPar.ren f hc)
    | .beta ha hb => by
      rw [dc_ren_single_Comp]
      exact .beta (DCPar.ren (liftDIndex f) ha) (DCParVal.ren f hb)
    | .forceThunk ha => .forceThunk (DCPar.ren f ha)
    | .letRet ha hb => by
      rw [dc_ren_single_Comp]
      exact .letRet (DCParVal.ren f ha) (DCPar.ren (liftDIndex f) hb)
    | .dletRet ha hb => by
      rw [dc_ren_single_Comp]
      exact .dletRet (DCParVal.ren f ha) (DCPar.ren (liftDIndex f) hb)
    | .pairElim ha hb hc => .pairElim (DCParVal.ren f ha) (DCParVal.ren f hb) (DCPar.ren f hc)
    | .inlElim ha hb => .inlElim (DCParVal.ren f ha) (DCPar.ren f hb)
    | .inrElim ha hb => .inrElim (DCParVal.ren f ha) (DCPar.ren f hb)
    | .eqElim ha => .eqElim (DCPar.ren f ha)
end

theorem dcPar_lift {f g : Nat → DCBPVVal} (h : ∀ i, DCParVal (f i) (g i)) :
    ∀ i, DCParVal (liftDC f i) (liftDC g i)
  | 0 => .bvar
  | i+1 => DCParVal.ren Nat.succ (h i)

mutual
  theorem DCParVal.sub {f g : Nat → DCBPVVal} (h : ∀ i, DCParVal (f i) (g i)) {x y} :
      DCParVal x y → DCParVal (subDCBPVVal f x) (subDCBPVVal g y)
    | .bvar => h _
    | .lit => .lit
    | .thunk ha => .thunk (DCPar.sub h ha)
    | .word => .word
    | .univ => .univ
    | .U ha => .U (DCPar.sub h ha)
    | .eqTy ha hb hc => .eqTy (DCParVal.sub h ha) (DCParVal.sub h hb) (DCParVal.sub h hc)
    | .reflVal => .reflVal
    | .sigma ha hb => .sigma (DCParVal.sub h ha) (DCParVal.sub (dcPar_lift h) hb)
    | .pair ha hb => .pair (DCParVal.sub h ha) (DCParVal.sub h hb)
    | .sum ha hb => .sum (DCParVal.sub h ha) (DCParVal.sub h hb)
    | .inl ha => .inl (DCParVal.sub h ha)
    | .inr ha => .inr (DCParVal.sub h ha)
  theorem DCPar.sub {f g : Nat → DCBPVVal} (h : ∀ i, DCParVal (f i) (g i)) {x y} :
      DCPar x y → DCPar (subDCBPVComp f x) (subDCBPVComp g y)
    | .ret ha => .ret (DCParVal.sub h ha)
    | .force ha => .force (DCParVal.sub h ha)
    | .letSync ha hb => .letSync (DCPar.sub h ha) (DCPar.sub (dcPar_lift h) hb)
    | .dlet ha hb => .dlet (DCPar.sub h ha) (DCPar.sub (dcPar_lift h) hb)
    | .univ => .univ
    | .F ha => .F (DCParVal.sub h ha)
    | .pi ha hb => .pi (DCParVal.sub h ha) (DCPar.sub (dcPar_lift h) hb)
    | .lam ha hb => .lam (DCParVal.sub h ha) (DCPar.sub (dcPar_lift h) hb)
    | .app ha hb => .app (DCPar.sub h ha) (DCParVal.sub h hb)
    | .recPair ha hb hc => .recPair (DCParVal.sub h ha) (DCPar.sub h hb) (DCPar.sub h hc)
    | .recSum ha hb hc hd => .recSum (DCParVal.sub h ha) (DCPar.sub h hb) (DCPar.sub h hc) (DCPar.sub h hd)
    | .recEq ha hb hc => .recEq (DCParVal.sub h ha) (DCPar.sub h hb) (DCPar.sub h hc)
    | .beta ha hb => by
      rw [dc_sub_single_Comp]
      exact .beta (DCPar.sub (dcPar_lift h) ha) (DCParVal.sub h hb)
    | .forceThunk ha => .forceThunk (DCPar.sub h ha)
    | .letRet ha hb => by
      rw [dc_sub_single_Comp]
      exact .letRet (DCParVal.sub h ha) (DCPar.sub (dcPar_lift h) hb)
    | .dletRet ha hb => by
      rw [dc_sub_single_Comp]
      exact .dletRet (DCParVal.sub h ha) (DCPar.sub (dcPar_lift h) hb)
    | .pairElim ha hb hc => .pairElim (DCParVal.sub h ha) (DCParVal.sub h hb) (DCPar.sub h hc)
    | .inlElim ha hb => .inlElim (DCParVal.sub h ha) (DCPar.sub h hb)
    | .inrElim ha hb => .inrElim (DCParVal.sub h ha) (DCPar.sub h hb)
    | .eqElim ha => .eqElim (DCPar.sub h ha)
end

mutual
  theorem DCValConv.ren (f : Nat → Nat) {x y} :
      DCValConv x y → DCValConv (renDCBPVVal f x) (renDCBPVVal f y)
    | .refl => .refl
    | .symm e => .symm (DCValConv.ren f e)
    | .trans e d => .trans (DCValConv.ren f e) (DCValConv.ren f d)
    | .thunk ha => .thunk (DCConv.ren f ha)
    | .U ha => .U (DCConv.ren f ha)
    | .eqTy ha hb hc => .eqTy (DCValConv.ren f ha) (DCValConv.ren f hb) (DCValConv.ren f hc)
    | .sigma ha hb => .sigma (DCValConv.ren f ha) (DCValConv.ren (liftDIndex f) hb)
    | .pair ha hb => .pair (DCValConv.ren f ha) (DCValConv.ren f hb)
    | .sum ha hb => .sum (DCValConv.ren f ha) (DCValConv.ren f hb)
    | .inl ha => .inl (DCValConv.ren f ha)
    | .inr ha => .inr (DCValConv.ren f ha)
  theorem DCConv.ren (f : Nat → Nat) {x y} :
      DCConv x y → DCConv (renDCBPVComp f x) (renDCBPVComp f y)
    | .refl => .refl
    | .symm e => .symm (DCConv.ren f e)
    | .trans e d => .trans (DCConv.ren f e) (DCConv.ren f d)
    | .step e => .step (DCRed.ren f (stepDCBPV_red e)).step
    | .ret ha => .ret (DCValConv.ren f ha)
    | .force ha => .force (DCValConv.ren f ha)
    | .letSync ha hb => .letSync (DCConv.ren f ha) (DCConv.ren (liftDIndex f) hb)
    | .dlet ha hb => .dlet (DCConv.ren f ha) (DCConv.ren (liftDIndex f) hb)
    | .F ha => .F (DCValConv.ren f ha)
    | .pi ha hb => .pi (DCValConv.ren f ha) (DCConv.ren (liftDIndex f) hb)
    | .lam ha hb => .lam (DCValConv.ren f ha) (DCConv.ren (liftDIndex f) hb)
    | .app ha hb => .app (DCConv.ren f ha) (DCValConv.ren f hb)
    | .recPair ha hb hc => .recPair (DCValConv.ren f ha) (DCConv.ren f hb) (DCConv.ren f hc)
    | .recSum ha hb hc hd => .recSum (DCValConv.ren f ha) (DCConv.ren f hb) (DCConv.ren f hc) (DCConv.ren f hd)
    | .recEq ha hb hc => .recEq (DCValConv.ren f ha) (DCConv.ren f hb) (DCConv.ren f hc)
end

mutual
  theorem DCValConv.sub (f : Nat → DCBPVVal) {x y} :
      DCValConv x y → DCValConv (subDCBPVVal f x) (subDCBPVVal f y)
    | .refl => .refl
    | .symm e => .symm (DCValConv.sub f e)
    | .trans e d => .trans (DCValConv.sub f e) (DCValConv.sub f d)
    | .thunk ha => .thunk (DCConv.sub f ha)
    | .U ha => .U (DCConv.sub f ha)
    | .eqTy ha hb hc => .eqTy (DCValConv.sub f ha) (DCValConv.sub f hb) (DCValConv.sub f hc)
    | .sigma ha hb => .sigma (DCValConv.sub f ha) (DCValConv.sub (liftDC f) hb)
    | .pair ha hb => .pair (DCValConv.sub f ha) (DCValConv.sub f hb)
    | .sum ha hb => .sum (DCValConv.sub f ha) (DCValConv.sub f hb)
    | .inl ha => .inl (DCValConv.sub f ha)
    | .inr ha => .inr (DCValConv.sub f ha)
  theorem DCConv.sub (f : Nat → DCBPVVal) {x y} :
      DCConv x y → DCConv (subDCBPVComp f x) (subDCBPVComp f y)
    | .refl => .refl
    | .symm e => .symm (DCConv.sub f e)
    | .trans e d => .trans (DCConv.sub f e) (DCConv.sub f d)
    | .step e => .step (DCRed.sub f (stepDCBPV_red e)).step
    | .ret ha => .ret (DCValConv.sub f ha)
    | .force ha => .force (DCValConv.sub f ha)
    | .letSync ha hb => .letSync (DCConv.sub f ha) (DCConv.sub (liftDC f) hb)
    | .dlet ha hb => .dlet (DCConv.sub f ha) (DCConv.sub (liftDC f) hb)
    | .F ha => .F (DCValConv.sub f ha)
    | .pi ha hb => .pi (DCValConv.sub f ha) (DCConv.sub (liftDC f) hb)
    | .lam ha hb => .lam (DCValConv.sub f ha) (DCConv.sub (liftDC f) hb)
    | .app ha hb => .app (DCConv.sub f ha) (DCValConv.sub f hb)
    | .recPair ha hb hc => .recPair (DCValConv.sub f ha) (DCConv.sub f hb) (DCConv.sub f hc)
    | .recSum ha hb hc hd => .recSum (DCValConv.sub f ha) (DCConv.sub f hb) (DCConv.sub f hc) (DCConv.sub f hd)
    | .recEq ha hb hc => .recEq (DCValConv.sub f ha) (DCConv.sub f hb) (DCConv.sub f hc)
end

theorem dcPar_one {v w b c} (hv : DCParVal v w) (hb : DCPar b c) :
    DCPar (substDCBPVComp 0 v b) (substDCBPVComp 0 w c) := by
  apply DCPar.sub _ hb
  intro i
  cases i with
  | zero => exact hv
  | succ i => simpa only [dcSingle, replaceD, Nat.succ_ne_zero, Nat.zero_lt_succ,
      ↓reduceIte, Nat.add_sub_cancel] using (DCParVal.bvar (a := i))

/- The parallel moves lemma includes both overlaps of every redex. When
one side merely moves a child, that side can still contract at the root. -/
set_option maxHeartbeats 1800000 in
mutual
  theorem DCParVal.diamond {x y z} : DCParVal x y → DCParVal x z → ∃ w, DCParVal y w ∧ DCParVal z w
    | .bvar, .bvar => ⟨_, .bvar, .bvar⟩
    | .lit, .lit => ⟨_, .lit, .lit⟩
    | .thunk la, .thunk ra => by
      obtain ⟨_, pa, qa⟩ := DCPar.diamond la ra
      exact ⟨_, .thunk pa, .thunk qa⟩
    | .word, .word => ⟨_, .word, .word⟩
    | .univ, .univ => ⟨_, .univ, .univ⟩
    | .U la, .U ra => by
      obtain ⟨_, pa, qa⟩ := DCPar.diamond la ra
      exact ⟨_, .U pa, .U qa⟩
    | .eqTy la lb lc, .eqTy ra rb rc => by
      obtain ⟨_, pa, qa⟩ := DCParVal.diamond la ra
      obtain ⟨_, pb, qb⟩ := DCParVal.diamond lb rb
      obtain ⟨_, pc, qc⟩ := DCParVal.diamond lc rc
      exact ⟨_, .eqTy pa pb pc, .eqTy qa qb qc⟩
    | .reflVal, .reflVal => ⟨_, .reflVal, .reflVal⟩
    | .sigma la lb, .sigma ra rb => by
      obtain ⟨_, pa, qa⟩ := DCParVal.diamond la ra
      obtain ⟨_, pb, qb⟩ := DCParVal.diamond lb rb
      exact ⟨_, .sigma pa pb, .sigma qa qb⟩
    | .pair la lb, .pair ra rb => by
      obtain ⟨_, pa, qa⟩ := DCParVal.diamond la ra
      obtain ⟨_, pb, qb⟩ := DCParVal.diamond lb rb
      exact ⟨_, .pair pa pb, .pair qa qb⟩
    | .sum la lb, .sum ra rb => by
      obtain ⟨_, pa, qa⟩ := DCParVal.diamond la ra
      obtain ⟨_, pb, qb⟩ := DCParVal.diamond lb rb
      exact ⟨_, .sum pa pb, .sum qa qb⟩
    | .inl la, .inl ra => by
      obtain ⟨_, pa, qa⟩ := DCParVal.diamond la ra
      exact ⟨_, .inl pa, .inl qa⟩
    | .inr la, .inr ra => by
      obtain ⟨_, pa, qa⟩ := DCParVal.diamond la ra
      exact ⟨_, .inr pa, .inr qa⟩
  theorem DCPar.diamond {x y z} : DCPar x y → DCPar x z → ∃ w, DCPar y w ∧ DCPar z w
    | .ret la, .ret ra => by
      obtain ⟨_, pa, qa⟩ := DCParVal.diamond la ra
      exact ⟨_, .ret pa, .ret qa⟩
    | .force la, .force ra => by
      obtain ⟨_, pa, qa⟩ := DCParVal.diamond la ra
      exact ⟨_, .force pa, .force qa⟩
    | .letSync la lb, .letSync ra rb => by
      obtain ⟨_, pa, qa⟩ := DCPar.diamond la ra
      obtain ⟨_, pb, qb⟩ := DCPar.diamond lb rb
      exact ⟨_, .letSync pa pb, .letSync qa qb⟩
    | .dlet la lb, .dlet ra rb => by
      obtain ⟨_, pa, qa⟩ := DCPar.diamond la ra
      obtain ⟨_, pb, qb⟩ := DCPar.diamond lb rb
      exact ⟨_, .dlet pa pb, .dlet qa qb⟩
    | .univ, .univ => ⟨_, .univ, .univ⟩
    | .F la, .F ra => by
      obtain ⟨_, pa, qa⟩ := DCParVal.diamond la ra
      exact ⟨_, .F pa, .F qa⟩
    | .pi la lb, .pi ra rb => by
      obtain ⟨_, pa, qa⟩ := DCParVal.diamond la ra
      obtain ⟨_, pb, qb⟩ := DCPar.diamond lb rb
      exact ⟨_, .pi pa pb, .pi qa qb⟩
    | .lam la lb, .lam ra rb => by
      obtain ⟨_, pa, qa⟩ := DCParVal.diamond la ra
      obtain ⟨_, pb, qb⟩ := DCPar.diamond lb rb
      exact ⟨_, .lam pa pb, .lam qa qb⟩
    | .app la lb, .app ra rb => by
      obtain ⟨_, pa, qa⟩ := DCPar.diamond la ra
      obtain ⟨_, pb, qb⟩ := DCParVal.diamond lb rb
      exact ⟨_, .app pa pb, .app qa qb⟩
    | .recPair la lb lc, .recPair ra rb rc => by
      obtain ⟨_, pa, qa⟩ := DCParVal.diamond la ra
      obtain ⟨_, pb, qb⟩ := DCPar.diamond lb rb
      obtain ⟨_, pc, qc⟩ := DCPar.diamond lc rc
      exact ⟨_, .recPair pa pb pc, .recPair qa qb qc⟩
    | .recSum la lb lc ld, .recSum ra rb rc rd => by
      obtain ⟨_, pa, qa⟩ := DCParVal.diamond la ra
      obtain ⟨_, pb, qb⟩ := DCPar.diamond lb rb
      obtain ⟨_, pc, qc⟩ := DCPar.diamond lc rc
      obtain ⟨_, pd, qd⟩ := DCPar.diamond ld rd
      exact ⟨_, .recSum pa pb pc pd, .recSum qa qb qc qd⟩
    | .recEq la lb lc, .recEq ra rb rc => by
      obtain ⟨_, pa, qa⟩ := DCParVal.diamond la ra
      obtain ⟨_, pb, qb⟩ := DCPar.diamond lb rb
      obtain ⟨_, pc, qc⟩ := DCPar.diamond lc rc
      exact ⟨_, .recEq pa pb pc, .recEq qa qb qc⟩
    | .beta la lb, .beta ra rb => by
      obtain ⟨_, pa, qa⟩ := DCPar.diamond la ra
      obtain ⟨_, pb, qb⟩ := DCParVal.diamond lb rb
      exact ⟨_, dcPar_one pb pa, dcPar_one qb qa⟩
    | .beta la lb, .app (.lam _ ra) rb => by
      obtain ⟨_, pa, qa⟩ := DCPar.diamond la ra
      obtain ⟨_, pb, qb⟩ := DCParVal.diamond lb rb
      exact ⟨_, dcPar_one pb pa, .beta qa qb⟩
    | .app (.lam _ la) lb, .beta ra rb => by
      obtain ⟨_, pa, qa⟩ := DCPar.diamond la ra
      obtain ⟨_, pb, qb⟩ := DCParVal.diamond lb rb
      exact ⟨_, .beta pa pb, dcPar_one qb qa⟩
    | .forceThunk la, .forceThunk ra => by
      obtain ⟨_, pa, qa⟩ := DCPar.diamond la ra
      exact ⟨_, pa, qa⟩
    | .forceThunk la, .force (.thunk ra) => by
      obtain ⟨_, pa, qa⟩ := DCPar.diamond la ra
      exact ⟨_, pa, .forceThunk qa⟩
    | .force (.thunk la), .forceThunk ra => by
      obtain ⟨_, pa, qa⟩ := DCPar.diamond la ra
      exact ⟨_, .forceThunk pa, qa⟩
    | .letRet la lb, .letRet ra rb => by
      obtain ⟨_, pa, qa⟩ := DCParVal.diamond la ra
      obtain ⟨_, pb, qb⟩ := DCPar.diamond lb rb
      exact ⟨_, dcPar_one pa pb, dcPar_one qa qb⟩
    | .letRet la lb, .letSync (.ret ra) rb => by
      obtain ⟨_, pa, qa⟩ := DCParVal.diamond la ra
      obtain ⟨_, pb, qb⟩ := DCPar.diamond lb rb
      exact ⟨_, dcPar_one pa pb, .letRet qa qb⟩
    | .letSync (.ret la) lb, .letRet ra rb => by
      obtain ⟨_, pa, qa⟩ := DCParVal.diamond la ra
      obtain ⟨_, pb, qb⟩ := DCPar.diamond lb rb
      exact ⟨_, .letRet pa pb, dcPar_one qa qb⟩
    | .dletRet la lb, .dletRet ra rb => by
      obtain ⟨_, pa, qa⟩ := DCParVal.diamond la ra
      obtain ⟨_, pb, qb⟩ := DCPar.diamond lb rb
      exact ⟨_, dcPar_one pa pb, dcPar_one qa qb⟩
    | .dletRet la lb, .dlet (.ret ra) rb => by
      obtain ⟨_, pa, qa⟩ := DCParVal.diamond la ra
      obtain ⟨_, pb, qb⟩ := DCPar.diamond lb rb
      exact ⟨_, dcPar_one pa pb, .dletRet qa qb⟩
    | .dlet (.ret la) lb, .dletRet ra rb => by
      obtain ⟨_, pa, qa⟩ := DCParVal.diamond la ra
      obtain ⟨_, pb, qb⟩ := DCPar.diamond lb rb
      exact ⟨_, .dletRet pa pb, dcPar_one qa qb⟩
    | .pairElim la lb lc, .pairElim ra rb rc => by
      obtain ⟨_, pa, qa⟩ := DCParVal.diamond la ra
      obtain ⟨_, pb, qb⟩ := DCParVal.diamond lb rb
      obtain ⟨_, pc, qc⟩ := DCPar.diamond lc rc
      exact ⟨_, .app (.app pc pa) pb, .app (.app qc qa) qb⟩
    | .pairElim la lb lc, .recPair (.pair ra rb) _ rc => by
      obtain ⟨_, pa, qa⟩ := DCParVal.diamond la ra
      obtain ⟨_, pb, qb⟩ := DCParVal.diamond lb rb
      obtain ⟨_, pc, qc⟩ := DCPar.diamond lc rc
      exact ⟨_, .app (.app pc pa) pb, .pairElim qa qb qc⟩
    | .recPair (.pair la lb) _ lc, .pairElim ra rb rc => by
      obtain ⟨_, pa, qa⟩ := DCParVal.diamond la ra
      obtain ⟨_, pb, qb⟩ := DCParVal.diamond lb rb
      obtain ⟨_, pc, qc⟩ := DCPar.diamond lc rc
      exact ⟨_, .pairElim pa pb pc, .app (.app qc qa) qb⟩
    | .inlElim la lb, .inlElim ra rb => by
      obtain ⟨_, pa, qa⟩ := DCParVal.diamond la ra
      obtain ⟨_, pb, qb⟩ := DCPar.diamond lb rb
      exact ⟨_, .app pb pa, .app qb qa⟩
    | .inlElim la lb, .recSum (.inl ra) _ rb _ => by
      obtain ⟨_, pa, qa⟩ := DCParVal.diamond la ra
      obtain ⟨_, pb, qb⟩ := DCPar.diamond lb rb
      exact ⟨_, .app pb pa, .inlElim qa qb⟩
    | .recSum (.inl la) _ lb _, .inlElim ra rb => by
      obtain ⟨_, pa, qa⟩ := DCParVal.diamond la ra
      obtain ⟨_, pb, qb⟩ := DCPar.diamond lb rb
      exact ⟨_, .inlElim pa pb, .app qb qa⟩
    | .inrElim la lb, .inrElim ra rb => by
      obtain ⟨_, pa, qa⟩ := DCParVal.diamond la ra
      obtain ⟨_, pb, qb⟩ := DCPar.diamond lb rb
      exact ⟨_, .app pb pa, .app qb qa⟩
    | .inrElim la lb, .recSum (.inr ra) _ _ rb => by
      obtain ⟨_, pa, qa⟩ := DCParVal.diamond la ra
      obtain ⟨_, pb, qb⟩ := DCPar.diamond lb rb
      exact ⟨_, .app pb pa, .inrElim qa qb⟩
    | .recSum (.inr la) _ _ lb, .inrElim ra rb => by
      obtain ⟨_, pa, qa⟩ := DCParVal.diamond la ra
      obtain ⟨_, pb, qb⟩ := DCPar.diamond lb rb
      exact ⟨_, .inrElim pa pb, .app qb qa⟩
    | .eqElim la, .eqElim ra => by
      obtain ⟨_, pa, qa⟩ := DCPar.diamond la ra
      exact ⟨_, pa, qa⟩
    | .eqElim la, .recEq .reflVal _ ra => by
      obtain ⟨_, pa, qa⟩ := DCPar.diamond la ra
      exact ⟨_, pa, .eqElim qa⟩
    | .recEq .reflVal _ la, .eqElim ra => by
      obtain ⟨_, pa, qa⟩ := DCPar.diamond la ra
      exact ⟨_, .eqElim pa, qa⟩
end

theorem DCRed.parallel {x y} : DCRed x y → DCPar x y
  | .force => .forceThunk (.refl _)
  | .beta => .beta (.refl _) (.refl _)
  | .letRet => .letRet (.refl _) (.refl _)
  | .dletRet => .dletRet (.refl _) (.refl _)
  | .head r => .app r.parallel (.refl _)
  | .bind r => .letSync r.parallel (.refl _)
  | .dbind r => .dlet r.parallel (.refl _)
  | .pair => .pairElim (.refl _) (.refl _) (.refl _)
  | .inl => .inlElim (.refl _) (.refl _)
  | .inr => .inrElim (.refl _) (.refl _)
  | .eq => .eqElim (.refl _)

mutual
  theorem DCParVal.conv {x y} : DCParVal x y → DCValConv x y
    | .bvar => .refl
    | .lit => .refl
    | .thunk ha => .thunk (DCPar.conv ha)
    | .word => .refl
    | .univ => .refl
    | .U ha => .U (DCPar.conv ha)
    | .eqTy ha hb hc => .eqTy (DCParVal.conv ha) (DCParVal.conv hb) (DCParVal.conv hc)
    | .reflVal => .refl
    | .sigma ha hb => .sigma (DCParVal.conv ha) (DCParVal.conv hb)
    | .pair ha hb => .pair (DCParVal.conv ha) (DCParVal.conv hb)
    | .sum ha hb => .sum (DCParVal.conv ha) (DCParVal.conv hb)
    | .inl ha => .inl (DCParVal.conv ha)
    | .inr ha => .inr (DCParVal.conv ha)
  theorem DCPar.conv {x y} : DCPar x y → DCConv x y
    | .ret ha => .ret (DCParVal.conv ha)
    | .force ha => .force (DCParVal.conv ha)
    | .letSync ha hb => .letSync (DCPar.conv ha) (DCPar.conv hb)
    | .dlet ha hb => .dlet (DCPar.conv ha) (DCPar.conv hb)
    | .univ => .refl
    | .F ha => .F (DCParVal.conv ha)
    | .pi ha hb => .pi (DCParVal.conv ha) (DCPar.conv hb)
    | .lam ha hb => .lam (DCParVal.conv ha) (DCPar.conv hb)
    | .app ha hb => .app (DCPar.conv ha) (DCParVal.conv hb)
    | .recPair ha hb hc => .recPair (DCParVal.conv ha) (DCPar.conv hb) (DCPar.conv hc)
    | .recSum ha hb hc hd => .recSum (DCParVal.conv ha) (DCPar.conv hb) (DCPar.conv hc) (DCPar.conv hd)
    | .recEq ha hb hc => .recEq (DCParVal.conv ha) (DCPar.conv hb) (DCPar.conv hc)
    | .beta ha hb => .trans (.app (.lam .refl  (DCPar.conv ha))  (DCParVal.conv hb)) (.step rfl)
    | .forceThunk ha => .trans (.force (.thunk  (DCPar.conv ha))) (.step rfl)
    | .letRet ha hb => .trans (.letSync (.ret  (DCParVal.conv ha))  (DCPar.conv hb)) (.step rfl)
    | .dletRet ha hb => .trans (.dlet (.ret  (DCParVal.conv ha))  (DCPar.conv hb)) (.step rfl)
    | .pairElim ha hb hc => .trans (.recPair (.pair  (DCParVal.conv ha)  (DCParVal.conv hb)) .refl  (DCPar.conv hc)) (.step rfl)
    | .inlElim ha hb => .trans (.recSum (.inl  (DCParVal.conv ha)) .refl  (DCPar.conv hb) .refl) (.step rfl)
    | .inrElim ha hb => .trans (.recSum (.inr  (DCParVal.conv ha)) .refl .refl  (DCPar.conv hb)) (.step rfl)
    | .eqElim ha => .trans (.recEq .refl .refl  (DCPar.conv ha)) (.step rfl)
end

/-! ## Confluence and constructor injectivity -/

inductive DCPath {α : Type} (R : α → α → Prop) : α → α → Prop where
  | refl {x} : DCPath R x x
  | next {x y z} : R x y → DCPath R y z → DCPath R x z

def DCCommon {α : Type} (R : α → α → Prop) (x y : α) :=
  ∃ w, DCPath R x w ∧ DCPath R y w

theorem dcPath_closed_witness : DCPath DCPar (.force (.thunk (.ret (.lit 0)))) (.ret (.lit 0)) :=
  .next dcPar_closed_witness .refl

theorem dcCommon_closed_witness : DCCommon DCPar (.force (.thunk (.ret (.lit 0)))) (.ret (.lit 0)) :=
  ⟨_,dcPath_closed_witness,.refl⟩

section
variable {α β : Type} {R : α → α → Prop} {S : β → β → Prop}
  {x y z : α} {f : α → β}

theorem DCPath.trans (h : DCPath R x y) (g : DCPath R y z) : DCPath R x z := by
  induction h with
  | refl => exact g
  | next r _ ih => exact .next r (ih g)

theorem DCPath.map (pres : ∀ {a b}, R a b → S (f a) (f b))
    (h : DCPath R x y) : DCPath S (f x) (f y) := by
  induction h with
  | refl => exact .refl
  | next r _ ih => exact .next (pres r) ih

theorem DCPath.strip (diamond : ∀ {a b c}, R a b → R a c → ∃ t, R b t ∧ R c t)
    (h : DCPath R x y) (g : R x z) : ∃ w, R y w ∧ DCPath R z w := by
  induction h generalizing z with
  | refl => exact ⟨_,g,.refl⟩
  | next r _ ih =>
    obtain ⟨_,a,b⟩ := diamond r g
    obtain ⟨_,c,d⟩ := ih a
    exact ⟨_,c,.next b d⟩

theorem DCPath.confluent (diamond : ∀ {a b c}, R a b → R a c → ∃ t, R b t ∧ R c t)
    (h : DCPath R x y) (g : DCPath R x z) : DCCommon R y z := by
  induction h generalizing z with
  | refl => exact ⟨_,g,.refl⟩
  | next r _ ih =>
    obtain ⟨_,a,b⟩ := g.strip diamond r
    obtain ⟨_,c,d⟩ := ih b
    exact ⟨_,c,.next a d⟩

theorem DCCommon.symm (h : DCCommon R x y) : DCCommon R y x := by
  obtain ⟨_,a,b⟩ := h
  exact ⟨_,b,a⟩

theorem DCCommon.trans (diamond : ∀ {a b c}, R a b → R a c → ∃ t, R b t ∧ R c t)
    (h : DCCommon R x y) (g : DCCommon R y z) : DCCommon R x z := by
  obtain ⟨_,a,b⟩ := h
  obtain ⟨_,c,d⟩ := g
  obtain ⟨_,l,r⟩ := b.confluent diamond c
  exact ⟨_,a.trans l,d.trans r⟩

theorem DCCommon.map (pres : ∀ {a b}, R a b → S (f a) (f b))
    (h : DCCommon R x y) : DCCommon S (f x) (f y) := by
  obtain ⟨_,a,b⟩ := h
  exact ⟨_,a.map pres,b.map pres⟩
end

theorem DCCommon.map2 {A : Type} {B : Type} {T : Type}
    {aR : A → A → Prop} {a a₁ : A}
    {bR : B → B → Prop} {b b₁ : B}
    {R : T → T → Prop} (f : A → B → T)
    (pres : ∀ {a b A B}, aR a A → bR b B → R (f a b) (f A B))
    (ra : ∀ u, aR u u) (ha : DCCommon aR a a₁)
    (rb : ∀ u, bR u u) (hb : DCCommon bR b b₁)
    : DCCommon R (f a b) (f a₁ b₁) := by
  obtain ⟨a₂,la,ua⟩ := ha
  obtain ⟨b₂,lb,ub⟩ := hb
  refine ⟨f a₂ b₂, ?_, ?_⟩
  ·
    refine DCPath.trans (DCPath.map (f := fun _x => f _x b) (fun h => pres h (rb _)) la) ?_
    exact DCPath.map (f := fun _x => f a₂ _x) (fun h => pres (ra _) h) lb
  ·
    refine DCPath.trans (DCPath.map (f := fun _x => f _x b₁) (fun h => pres h (rb _)) ua) ?_
    exact DCPath.map (f := fun _x => f a₂ _x) (fun h => pres (ra _) h) ub

theorem DCCommon.map3 {A : Type} {B : Type} {C : Type} {T : Type}
    {aR : A → A → Prop} {a a₁ : A}
    {bR : B → B → Prop} {b b₁ : B}
    {cR : C → C → Prop} {c c₁ : C}
    {R : T → T → Prop} (f : A → B → C → T)
    (pres : ∀ {a b c A B C}, aR a A → bR b B → cR c C → R (f a b c) (f A B C))
    (ra : ∀ u, aR u u) (ha : DCCommon aR a a₁)
    (rb : ∀ u, bR u u) (hb : DCCommon bR b b₁)
    (rc : ∀ u, cR u u) (hc : DCCommon cR c c₁)
    : DCCommon R (f a b c) (f a₁ b₁ c₁) := by
  obtain ⟨a₂,la,ua⟩ := ha
  obtain ⟨b₂,lb,ub⟩ := hb
  obtain ⟨c₂,lc,uc⟩ := hc
  refine ⟨f a₂ b₂ c₂, ?_, ?_⟩
  ·
    refine DCPath.trans (DCPath.map (f := fun _x => f _x b c) (fun h => pres h (rb _) (rc _)) la) ?_
    refine DCPath.trans (DCPath.map (f := fun _x => f a₂ _x c) (fun h => pres (ra _) h (rc _)) lb) ?_
    exact DCPath.map (f := fun _x => f a₂ b₂ _x) (fun h => pres (ra _) (rb _) h) lc
  ·
    refine DCPath.trans (DCPath.map (f := fun _x => f _x b₁ c₁) (fun h => pres h (rb _) (rc _)) ua) ?_
    refine DCPath.trans (DCPath.map (f := fun _x => f a₂ _x c₁) (fun h => pres (ra _) h (rc _)) ub) ?_
    exact DCPath.map (f := fun _x => f a₂ b₂ _x) (fun h => pres (ra _) (rb _) h) uc

theorem DCCommon.map4 {A : Type} {B : Type} {C : Type} {D : Type} {T : Type}
    {aR : A → A → Prop} {a a₁ : A}
    {bR : B → B → Prop} {b b₁ : B}
    {cR : C → C → Prop} {c c₁ : C}
    {dR : D → D → Prop} {d d₁ : D}
    {R : T → T → Prop} (f : A → B → C → D → T)
    (pres : ∀ {a b c d A B C D}, aR a A → bR b B → cR c C → dR d D → R (f a b c d) (f A B C D))
    (ra : ∀ u, aR u u) (ha : DCCommon aR a a₁)
    (rb : ∀ u, bR u u) (hb : DCCommon bR b b₁)
    (rc : ∀ u, cR u u) (hc : DCCommon cR c c₁)
    (rd : ∀ u, dR u u) (hd : DCCommon dR d d₁)
    : DCCommon R (f a b c d) (f a₁ b₁ c₁ d₁) := by
  obtain ⟨a₂,la,ua⟩ := ha
  obtain ⟨b₂,lb,ub⟩ := hb
  obtain ⟨c₂,lc,uc⟩ := hc
  obtain ⟨d₂,ld,ud⟩ := hd
  refine ⟨f a₂ b₂ c₂ d₂, ?_, ?_⟩
  ·
    refine DCPath.trans (DCPath.map (f := fun _x => f _x b c d) (fun h => pres h (rb _) (rc _) (rd _)) la) ?_
    refine DCPath.trans (DCPath.map (f := fun _x => f a₂ _x c d) (fun h => pres (ra _) h (rc _) (rd _)) lb) ?_
    refine DCPath.trans (DCPath.map (f := fun _x => f a₂ b₂ _x d) (fun h => pres (ra _) (rb _) h (rd _)) lc) ?_
    exact DCPath.map (f := fun _x => f a₂ b₂ c₂ _x) (fun h => pres (ra _) (rb _) (rc _) h) ld
  ·
    refine DCPath.trans (DCPath.map (f := fun _x => f _x b₁ c₁ d₁) (fun h => pres h (rb _) (rc _) (rd _)) ua) ?_
    refine DCPath.trans (DCPath.map (f := fun _x => f a₂ _x c₁ d₁) (fun h => pres (ra _) h (rc _) (rd _)) ub) ?_
    refine DCPath.trans (DCPath.map (f := fun _x => f a₂ b₂ _x d₁) (fun h => pres (ra _) (rb _) h (rd _)) uc) ?_
    exact DCPath.map (f := fun _x => f a₂ b₂ c₂ _x) (fun h => pres (ra _) (rb _) (rc _) h) ud

mutual
  theorem DCValConv.common {x y} : DCValConv x y → DCCommon DCParVal x y
    | .refl => ⟨_,.refl,.refl⟩
    | .symm e => (DCValConv.common e).symm
    | .trans a b => DCCommon.trans DCParVal.diamond (DCValConv.common a) (DCValConv.common b)
    | .thunk ha => DCCommon.map (f := DCBPVVal.thunk) (fun h => .thunk h) (DCConv.common ha)
    | .U ha => DCCommon.map (f := DCBPVVal.U) (fun h => .U h) (DCConv.common ha)
    | .eqTy ha hb hc => DCCommon.map3 DCBPVVal.eqTy DCParVal.eqTy
        DCParVal.refl (DCValConv.common ha)
        DCParVal.refl (DCValConv.common hb)
        DCParVal.refl (DCValConv.common hc)
    | .sigma ha hb => DCCommon.map2 DCBPVVal.sigma DCParVal.sigma
        DCParVal.refl (DCValConv.common ha)
        DCParVal.refl (DCValConv.common hb)
    | .pair ha hb => DCCommon.map2 DCBPVVal.pair DCParVal.pair
        DCParVal.refl (DCValConv.common ha)
        DCParVal.refl (DCValConv.common hb)
    | .sum ha hb => DCCommon.map2 DCBPVVal.sum DCParVal.sum
        DCParVal.refl (DCValConv.common ha)
        DCParVal.refl (DCValConv.common hb)
    | .inl ha => DCCommon.map (f := DCBPVVal.inl) (fun h => .inl h) (DCValConv.common ha)
    | .inr ha => DCCommon.map (f := DCBPVVal.inr) (fun h => .inr h) (DCValConv.common ha)
  theorem DCConv.common {x y} : DCConv x y → DCCommon DCPar x y
    | .refl => ⟨_,.refl,.refl⟩
    | .symm e => (DCConv.common e).symm
    | .trans a b => DCCommon.trans DCPar.diamond (DCConv.common a) (DCConv.common b)
    | .step h => ⟨_,.next (stepDCBPV_red h).parallel .refl,.refl⟩
    | .ret ha => DCCommon.map (f := DCBPVComp.ret) (fun h => .ret h) (DCValConv.common ha)
    | .force ha => DCCommon.map (f := DCBPVComp.force) (fun h => .force h) (DCValConv.common ha)
    | .letSync ha hb => DCCommon.map2 DCBPVComp.letSync DCPar.letSync
        DCPar.refl (DCConv.common ha)
        DCPar.refl (DCConv.common hb)
    | .dlet ha hb => DCCommon.map2 DCBPVComp.dlet DCPar.dlet
        DCPar.refl (DCConv.common ha)
        DCPar.refl (DCConv.common hb)
    | .F ha => DCCommon.map (f := DCBPVComp.F) (fun h => .F h) (DCValConv.common ha)
    | .pi ha hb => DCCommon.map2 DCBPVComp.pi DCPar.pi
        DCParVal.refl (DCValConv.common ha)
        DCPar.refl (DCConv.common hb)
    | .lam ha hb => DCCommon.map2 DCBPVComp.lam DCPar.lam
        DCParVal.refl (DCValConv.common ha)
        DCPar.refl (DCConv.common hb)
    | .app ha hb => DCCommon.map2 DCBPVComp.app DCPar.app
        DCPar.refl (DCConv.common ha)
        DCParVal.refl (DCValConv.common hb)
    | .recPair ha hb hc => DCCommon.map3 DCBPVComp.recPair DCPar.recPair
        DCParVal.refl (DCValConv.common ha)
        DCPar.refl (DCConv.common hb)
        DCPar.refl (DCConv.common hc)
    | .recSum ha hb hc hd => DCCommon.map4 DCBPVComp.recSum DCPar.recSum
        DCParVal.refl (DCValConv.common ha)
        DCPar.refl (DCConv.common hb)
        DCPar.refl (DCConv.common hc)
        DCPar.refl (DCConv.common hd)
    | .recEq ha hb hc => DCCommon.map3 DCBPVComp.recEq DCPar.recEq
        DCParVal.refl (DCValConv.common ha)
        DCPar.refl (DCConv.common hb)
        DCPar.refl (DCConv.common hc)
end

theorem DCValConv.ofPath {x y} (h : DCPath DCParVal x y) : DCValConv x y := by
  induction h with
  | refl => exact .refl
  | next e _ ih => exact .trans e.conv ih

theorem DCValConv.iff_common {x y} : DCValConv x y ↔ DCCommon DCParVal x y := by
  refine ⟨DCValConv.common, ?_⟩
  rintro ⟨_,a,b⟩
  exact .trans (.ofPath a) (.symm (.ofPath b))

private theorem DCValConv.path_lit {a z} (h : DCPath DCParVal (.lit a) z) :
    z = .lit a := by
  generalize ex : DCBPVVal.lit a = x at h
  induction h with
  | refl => rfl
  | next e _ ih => subst_vars; cases e; exact ih rfl

theorem DCValConv.lit_inj {a b} (h : DCValConv (.lit a) (.lit b)) : a = b := by
  obtain ⟨_,l,r⟩ := h.common
  exact DCBPVVal.lit.inj ((path_lit l).symm.trans (path_lit r))

private theorem DCValConv.path_word { z} (h : DCPath DCParVal (.word) z) :
    z = .word := by
  generalize ex : DCBPVVal.word = x at h
  induction h with
  | refl => rfl
  | next e _ ih => subst_vars; cases e; exact ih rfl

private theorem DCValConv.path_univ {a z} (h : DCPath DCParVal (.univ a) z) :
    z = .univ a := by
  generalize ex : DCBPVVal.univ a = x at h
  induction h with
  | refl => rfl
  | next e _ ih => subst_vars; cases e; exact ih rfl

theorem DCValConv.univ_inj {a b} (h : DCValConv (.univ a) (.univ b)) : a = b := by
  obtain ⟨_,l,r⟩ := h.common
  exact DCBPVVal.univ.inj ((path_univ l).symm.trans (path_univ r))

private theorem DCValConv.path_U {a z} (h : DCPath DCParVal (.U a) z) :
    ∃ a₁, z = .U a₁ ∧ DCConv a a₁ := by
  generalize ex : DCBPVVal.U a = x at h
  induction h generalizing a with
  | refl => exact ⟨_, ex.symm, .refl⟩
  | next e _ ih =>
    subst_vars
    cases e with
    | U ha =>
      obtain ⟨_, eq, ka⟩ := ih rfl
      exact ⟨_, eq, .trans ha.conv ka⟩

theorem DCValConv.U_inj {a a₁} (h : DCValConv (.U a) (.U a₁)) :
    DCConv a a₁ := by
  obtain ⟨_,l,r⟩ := h.common
  obtain ⟨_, rfl, la⟩ := path_U l
  obtain ⟨_, eq, ra⟩ := path_U r
  cases eq
  exact la.trans ra.symm

private theorem DCValConv.path_eqTy {a b c z} (h : DCPath DCParVal (.eqTy a b c) z) :
    ∃ a₁ b₁ c₁, z = .eqTy a₁ b₁ c₁ ∧ DCValConv a a₁ ∧ DCValConv b b₁ ∧ DCValConv c c₁ := by
  generalize ex : DCBPVVal.eqTy a b c = x at h
  induction h generalizing a b c with
  | refl => exact ⟨_, _, _, ex.symm, .refl, .refl, .refl⟩
  | next e _ ih =>
    subst_vars
    cases e with
    | eqTy ha hb hc =>
      obtain ⟨_, _, _, eq, ka, kb, kc⟩ := ih rfl
      exact ⟨_, _, _, eq, .trans ha.conv ka, .trans hb.conv kb, .trans hc.conv kc⟩

theorem DCValConv.eqTy_inj {a b c a₁ b₁ c₁} (h : DCValConv (.eqTy a b c) (.eqTy a₁ b₁ c₁)) :
    DCValConv a a₁ ∧ DCValConv b b₁ ∧ DCValConv c c₁ := by
  obtain ⟨_,l,r⟩ := h.common
  obtain ⟨_, _, _, rfl, la, lb, lc⟩ := path_eqTy l
  obtain ⟨_, _, _, eq, ra, rb, rc⟩ := path_eqTy r
  cases eq
  exact ⟨la.trans ra.symm, lb.trans rb.symm, lc.trans rc.symm⟩

private theorem DCValConv.path_sigma {a b z} (h : DCPath DCParVal (.sigma a b) z) :
    ∃ a₁ b₁, z = .sigma a₁ b₁ ∧ DCValConv a a₁ ∧ DCValConv b b₁ := by
  generalize ex : DCBPVVal.sigma a b = x at h
  induction h generalizing a b with
  | refl => exact ⟨_, _, ex.symm, .refl, .refl⟩
  | next e _ ih =>
    subst_vars
    cases e with
    | sigma ha hb =>
      obtain ⟨_, _, eq, ka, kb⟩ := ih rfl
      exact ⟨_, _, eq, .trans ha.conv ka, .trans hb.conv kb⟩

theorem DCValConv.sigma_inj {a b a₁ b₁} (h : DCValConv (.sigma a b) (.sigma a₁ b₁)) :
    DCValConv a a₁ ∧ DCValConv b b₁ := by
  obtain ⟨_,l,r⟩ := h.common
  obtain ⟨_, _, rfl, la, lb⟩ := path_sigma l
  obtain ⟨_, _, eq, ra, rb⟩ := path_sigma r
  cases eq
  exact ⟨la.trans ra.symm, lb.trans rb.symm⟩

/- Value forms never contract at the head. Projecting through the sum
constructor directly keeps the injection inversions purely structural. -/
set_option backward.match.sparseCases false in
private def dcSumComponent (left : Bool) : DCBPVVal → DCBPVVal
  | .sum a b => if left then a else b
  | _ => .word

private theorem DCValConv.sumComponent (left : Bool) {v w} (h : DCValConv v w) :
    DCValConv (dcSumComponent left v) (dcSumComponent left w) := by
  induction h using DCValConv.rec (motive_2 := fun _ _ _ => True) with
  | symm _ ih => exact ih.symm
  | trans _ _ a b => exact a.trans b
  | sum a b _ _ =>
    cases left
    · exact b
    · exact a
  | _ => first | exact .refl | trivial

theorem DCValConv.sum_inj {a b a₁ b₁} (h : DCValConv (.sum a b) (.sum a₁ b₁)) :
    DCValConv a a₁ ∧ DCValConv b b₁ :=
  ⟨h.sumComponent true,h.sumComponent false⟩

theorem DCConv.ofPath {x y} (h : DCPath DCPar x y) : DCConv x y := by
  induction h with
  | refl => exact .refl
  | next e _ ih => exact .trans e.conv ih

theorem DCConv.iff_common {x y} : DCConv x y ↔ DCCommon DCPar x y := by
  refine ⟨DCConv.common, ?_⟩
  rintro ⟨_,a,b⟩
  exact .trans (.ofPath a) (.symm (.ofPath b))

private theorem DCConv.path_univ {a z} (h : DCPath DCPar (.univ a) z) :
    z = .univ a := by
  generalize ex : DCBPVComp.univ a = x at h
  induction h with
  | refl => rfl
  | next e _ ih => subst_vars; cases e; exact ih rfl

theorem DCConv.univ_inj {a b} (h : DCConv (.univ a) (.univ b)) : a = b := by
  obtain ⟨_,l,r⟩ := h.common
  exact DCBPVComp.univ.inj ((path_univ l).symm.trans (path_univ r))

private theorem DCConv.path_F {a z} (h : DCPath DCPar (.F a) z) :
    ∃ a₁, z = .F a₁ ∧ DCValConv a a₁ := by
  generalize ex : DCBPVComp.F a = x at h
  induction h generalizing a with
  | refl => exact ⟨_, ex.symm, .refl⟩
  | next e _ ih =>
    subst_vars
    cases e with
    | F ha =>
      obtain ⟨_, eq, ka⟩ := ih rfl
      exact ⟨_, eq, .trans ha.conv ka⟩

theorem DCConv.F_inj {a a₁} (h : DCConv (.F a) (.F a₁)) :
    DCValConv a a₁ := by
  obtain ⟨_,l,r⟩ := h.common
  obtain ⟨_, rfl, la⟩ := path_F l
  obtain ⟨_, eq, ra⟩ := path_F r
  cases eq
  exact la.trans ra.symm

private theorem DCConv.path_pi {a b z} (h : DCPath DCPar (.pi a b) z) :
    ∃ a₁ b₁, z = .pi a₁ b₁ ∧ DCValConv a a₁ ∧ DCConv b b₁ := by
  generalize ex : DCBPVComp.pi a b = x at h
  induction h generalizing a b with
  | refl => exact ⟨_, _, ex.symm, .refl, .refl⟩
  | next e _ ih =>
    subst_vars
    cases e with
    | pi ha hb =>
      obtain ⟨_, _, eq, ka, kb⟩ := ih rfl
      exact ⟨_, _, eq, .trans ha.conv ka, .trans hb.conv kb⟩

theorem DCConv.pi_inj {a b a₁ b₁} (h : DCConv (.pi a b) (.pi a₁ b₁)) :
    DCValConv a a₁ ∧ DCConv b b₁ := by
  obtain ⟨_,l,r⟩ := h.common
  obtain ⟨_, _, rfl, la, lb⟩ := path_pi l
  obtain ⟨_, _, eq, ra, rb⟩ := path_pi r
  cases eq
  exact ⟨la.trans ra.symm, lb.trans rb.symm⟩

theorem dcbpv_f_univ_inconvertible (i j : Nat) :
    ¬ DCConv (.F (.univ i)) (.univ j) := by
  intro h
  obtain ⟨_,l,r⟩ := h.common
  obtain ⟨_,eq,_⟩ := DCConv.path_F l
  cases eq.symm.trans (DCConv.path_univ r)

theorem dcbpv_u_univ_inconvertible (i j : Nat) :
    ¬ DCValConv (.U (.univ i)) (.univ j) := by
  intro h
  obtain ⟨_,l,r⟩ := h.common
  obtain ⟨_,eq,_⟩ := DCValConv.path_U l
  cases eq.symm.trans (DCValConv.path_univ r)

inductive DCLookup : List DCBPVVal → Nat → DCBPVVal → Prop where
  | here {Γ A} : DCLookup (A::Γ) 0 (shiftDCBPVVal A)
  | there {Γ A B i} : DCLookup Γ i A → DCLookup (B::Γ) (i+1) (shiftDCBPVVal A)

theorem dcLookup_closed_witness : DCLookup [.word] 0 .word := .here

mutual
  inductive DCBPVValTyped : List DCBPVVal → DCBPVVal → DCBPVVal → Prop where
    | var {Γ i A} : DCLookup Γ i A →
        DCBPVValTyped Γ (.bvar i) A
    | word {Γ} : DCBPVValTyped Γ .word (.univ 0)
    | lit {Γ n} : DCBPVValTyped Γ (.lit n) .word
    | univ {Γ i} : DCBPVValTyped Γ (.univ i) (.univ (i+1))
    | U {Γ X i} : DCBPVCompTyped Γ X (.univ i) →
        DCBPVValTyped Γ (.U X) (.univ i)
    | thunk {Γ t X} : DCBPVCompTyped Γ t X →
        DCBPVValTyped Γ (.thunk t) (.U X)
    | eqTy {Γ A v w i} : DCBPVValTyped Γ A (.univ i) →
        DCBPVValTyped Γ v A →
        DCBPVValTyped Γ w A →
        DCBPVValTyped Γ (.eqTy A v w) (.univ i)
    | refl {Γ v A} : DCBPVValTyped Γ v A →
        DCBPVValTyped Γ .refl (.eqTy A v v)
    | sigma {Γ A B i j} : DCBPVValTyped Γ A (.univ i) →
        DCBPVValTyped (A::Γ) B (.univ j) →
        DCBPVValTyped Γ (.sigma A B) (.univ (max i j))
    | pair {Γ A B v w i} : DCBPVValTyped Γ (.sigma A B) (.univ i) →
        DCBPVValTyped Γ v A →
        DCBPVValTyped Γ w (substDCBPVVal 0 v B) →
        DCBPVValTyped Γ (.pair v w) (.sigma A B)
    | sum {Γ A B i j} : DCBPVValTyped Γ A (.univ i) →
        DCBPVValTyped Γ B (.univ j) →
        DCBPVValTyped Γ (.sum A B) (.univ (max i j))
    | inl {Γ A B v i} : DCBPVValTyped Γ v A →
        DCBPVValTyped Γ B (.univ i) →
        DCBPVValTyped Γ (.inl v) (.sum A B)
    | inr {Γ A B v i} : DCBPVValTyped Γ v B →
        DCBPVValTyped Γ A (.univ i) →
        DCBPVValTyped Γ (.inr v) (.sum A B)
    | convVal {Γ X Y t i} : DCValConv X Y → DCBPVValTyped Γ X (.univ i) →
        DCBPVValTyped Γ t Y → DCBPVValTyped Γ t X
  inductive DCBPVCompTyped : List DCBPVVal → DCBPVComp → DCBPVComp → Prop where
    | univ {Γ i} : DCBPVCompTyped Γ (.univ i) (.univ (i+1))
    | F {Γ A i} : DCBPVValTyped Γ A (.univ i) →
        DCBPVCompTyped Γ (.F A) (.univ i)
    | ret {Γ v A} : DCBPVValTyped Γ v A →
        DCBPVCompTyped Γ (.ret v) (.F A)
    | force {Γ v X} : DCBPVValTyped Γ v (.U X) →
        DCBPVCompTyped Γ (.force v) X
    | pi {Γ A X i j} : DCBPVValTyped Γ A (.univ i) →
        DCBPVCompTyped (A::Γ) X (.univ j) →
        DCBPVCompTyped Γ (.pi A X) (.univ (max i j))
    | lam {Γ A X t i} : DCBPVValTyped Γ A (.univ i) →
        DCBPVCompTyped (A::Γ) t X →
        DCBPVCompTyped Γ (.lam A t) (.pi A X)
    | app {Γ A X t v} : DCBPVCompTyped Γ t (.pi A X) →
        DCBPVValTyped Γ v A →
        DCBPVCompTyped Γ (.app t v) (substDCBPVComp 0 v X)
    | letSync {Γ s A b X i} : DCBPVCompTyped Γ s (.F A) →
        DCBPVCompTyped Γ X (.univ i) →
        DCBPVCompTyped (A::Γ) b (shiftDCBPVComp X) →
        DCBPVCompTyped Γ (.letSync s b) X
    | dlet {Γ s A b X i} : DCBPVCompTyped Γ s (.F A) →
        DCBPVCompTyped (A::Γ) X (.univ i) →
        DCBPVCompTyped (A::Γ) b X →
        DCBPVCompTyped Γ (.dlet s b) (.letSync s X)
    | recSum {Γ A B v M l r i} : DCBPVValTyped Γ v (.sum A B) →
        DCBPVCompTyped Γ M (.pi (.sum A B) (.univ i)) →
        DCBPVCompTyped Γ l (.pi A (.app (shiftDCBPVComp M) (.inl (.bvar 0)))) →
        DCBPVCompTyped Γ r (.pi B (.app (shiftDCBPVComp M) (.inr (.bvar 0)))) →
        DCBPVCompTyped Γ (.recSum v M l r) (.app M v)
    | recPair {Γ A B v M f i} : DCBPVValTyped Γ v (.sigma A B) →
        DCBPVCompTyped Γ M (.pi (.sigma A B) (.univ i)) →
        DCBPVCompTyped Γ f (.pi A (.pi B (.app (shiftDCBPVComp (shiftDCBPVComp M)) (.pair (.bvar 1) (.bvar 0))))) →
        DCBPVCompTyped Γ (.recPair v M f) (.app M v)
    | recEq {Γ A v w e M f i} : DCBPVValTyped Γ e (.eqTy A v w) →
        DCBPVCompTyped Γ M (.pi A (.pi (.eqTy (shiftDCBPVVal A) (shiftDCBPVVal v) (.bvar 0)) (.univ i))) →
        DCBPVCompTyped Γ f (.app (.app M v) .refl) →
        DCBPVCompTyped Γ (.recEq e M f) (.app (.app M w) e)
    | convComp {Γ X Y t i} : DCConv X Y → DCBPVCompTyped Γ X (.univ i) →
        DCBPVCompTyped Γ t Y → DCBPVCompTyped Γ t X
end

/-- Both directions of the old one-step conversion API are now derived. -/
theorem DCBPVCompTyped.expand {Γ X Y t i} (e : DCRed X Y) (k : DCBPVCompTyped Γ X (.univ i))
    (h : DCBPVCompTyped Γ t Y) : DCBPVCompTyped Γ t X :=
  .convComp (.step e.step) k h

theorem DCBPVCompTyped.contract {Γ X Y t i} (e : DCRed X Y) (k : DCBPVCompTyped Γ Y (.univ i))
    (h : DCBPVCompTyped Γ t X) : DCBPVCompTyped Γ t Y :=
  .convComp (.symm (.step e.step)) k h

theorem dcbpvValTyped_closed_witness : DCBPVValTyped [] (.lit 0) .word := .lit

theorem dcbpvCompTyped_closed_witness :
    DCBPVCompTyped [] (.dlet (.ret (.lit 3)) (.ret .refl))
      (.letSync (.ret (.lit 3)) (.F (.eqTy .word (.bvar 0) (.bvar 0)))) :=
  .dlet (.ret .lit) (.F (.eqTy .word (.var .here) (.var .here))) (.ret (.refl (.var .here)))

abbrev DCRenTyped (f : Nat → Nat) (Γ Δ : List DCBPVVal) :=
  ∀ i A, DCLookup Γ i A → DCLookup Δ (f i) (renDCBPVVal f A)

theorem dcRenTyped_closed_witness : DCRenTyped id [] [] := by
  intro i A h; cases h

theorem DCRenTyped.lift {f Γ Δ} (h : DCRenTyped f Γ Δ) {A} :
    DCRenTyped (liftDIndex f) (A::Γ) (renDCBPVVal f A::Δ) := by
  intro i B e
  cases e with
  | here => rw [dc_ren_shift_Val]; exact .here
  | there e => rw [dc_ren_shift_Val]; exact .there (h _ _ e)

mutual
  theorem renDCBPVVal_typed {f Γ Δ} (h : DCRenTyped f Γ Δ) {x T} :
      DCBPVValTyped Γ x T → DCBPVValTyped Δ (renDCBPVVal f x) (renDCBPVVal f T)
    | .var a => .var (h _ _ a)
    | .word => .word
    | .lit => .lit
    | .univ => .univ
    | .U a => .U (renDCBPVComp_typed h a)
    | .thunk a => .thunk (renDCBPVComp_typed h a)
    | .eqTy a b c => .eqTy (renDCBPVVal_typed h a) (renDCBPVVal_typed h b) (renDCBPVVal_typed h c)
    | .refl a => .refl (renDCBPVVal_typed h a)
    | .sigma a b => .sigma (renDCBPVVal_typed h a) (renDCBPVVal_typed h.lift b)
    | .pair a b c => by
      have hc := (renDCBPVVal_typed h c)
      simp only [dc_ren_single_Val] at hc
      exact .pair (renDCBPVVal_typed h a) (renDCBPVVal_typed h b) hc
    | .sum a b => .sum (renDCBPVVal_typed h a) (renDCBPVVal_typed h b)
    | .inl a b => .inl (renDCBPVVal_typed h a) (renDCBPVVal_typed h b)
    | .inr a b => .inr (renDCBPVVal_typed h a) (renDCBPVVal_typed h b)
    | .convVal a b c => .convVal (DCValConv.ren f a) (renDCBPVVal_typed h b) (renDCBPVVal_typed h c)
  theorem renDCBPVComp_typed {f Γ Δ} (h : DCRenTyped f Γ Δ) {x T} :
      DCBPVCompTyped Γ x T → DCBPVCompTyped Δ (renDCBPVComp f x) (renDCBPVComp f T)
    | .univ => .univ
    | .F a => .F (renDCBPVVal_typed h a)
    | .ret a => .ret (renDCBPVVal_typed h a)
    | .force a => .force (renDCBPVVal_typed h a)
    | .pi a b => .pi (renDCBPVVal_typed h a) (renDCBPVComp_typed h.lift b)
    | .lam a b => .lam (renDCBPVVal_typed h a) (renDCBPVComp_typed h.lift b)
    | .app a b => by
      rw [dc_ren_single_Comp]
      exact .app (renDCBPVComp_typed h a) (renDCBPVVal_typed h b)
    | .letSync a b c => by
      have hc := (renDCBPVComp_typed h.lift c)
      simp only [dc_ren_shift_Comp] at hc
      exact .letSync (renDCBPVComp_typed h a) (renDCBPVComp_typed h b) hc
    | .dlet a b c => .dlet (renDCBPVComp_typed h a) (renDCBPVComp_typed h.lift b) (renDCBPVComp_typed h.lift c)
    | .recSum a b c d => by
      have hc := (renDCBPVComp_typed h c)
      simp only [renDCBPVComp, renDCBPVVal, liftDIndex, dc_ren_shift_Comp] at hc
      have hd := (renDCBPVComp_typed h d)
      simp only [renDCBPVComp, renDCBPVVal, liftDIndex, dc_ren_shift_Comp] at hd
      exact .recSum (renDCBPVVal_typed h a) (renDCBPVComp_typed h b) hc hd
    | .recPair a b c => by
      have hc := (renDCBPVComp_typed h c)
      simp only [renDCBPVComp, renDCBPVVal, liftDIndex, dc_ren_shift_Comp] at hc
      exact .recPair (renDCBPVVal_typed h a) (renDCBPVComp_typed h b) hc
    | .recEq a b c => by
      have hb := (renDCBPVComp_typed h b)
      simp only [renDCBPVComp, renDCBPVVal, liftDIndex, dc_ren_shift_Val] at hb
      exact .recEq (renDCBPVVal_typed h a) hb (renDCBPVComp_typed h c)
    | .convComp a b c => .convComp (DCConv.ren f a) (renDCBPVComp_typed h b) (renDCBPVComp_typed h c)
end

abbrev DCSubTyped (f : Nat → DCBPVVal) (Γ Δ : List DCBPVVal) :=
  ∀ i A, DCLookup Γ i A → DCBPVValTyped Δ (f i) (subDCBPVVal f A)

theorem dcSubTyped_closed_witness : DCSubTyped DCBPVVal.bvar [] [] := by
  intro i A h; cases h

theorem DCSubTyped.lift {f Γ Δ} (h : DCSubTyped f Γ Δ) {A} :
    DCSubTyped (liftDC f) (A::Γ) (subDCBPVVal f A::Δ) := by
  intro i B e
  cases e with
  | here => rw [dc_sub_shift_Val]; exact .var .here
  | there e =>
    rw [dc_sub_shift_Val]
    exact renDCBPVVal_typed (f := Nat.succ) (fun _ _ q => .there q) (h _ _ e)

mutual
  theorem subDCBPVVal_typed {f Γ Δ} (h : DCSubTyped f Γ Δ) {x T} :
      DCBPVValTyped Γ x T → DCBPVValTyped Δ (subDCBPVVal f x) (subDCBPVVal f T)
    | .var a => h _ _ a
    | .word => .word
    | .lit => .lit
    | .univ => .univ
    | .U a => .U (subDCBPVComp_typed h a)
    | .thunk a => .thunk (subDCBPVComp_typed h a)
    | .eqTy a b c => .eqTy (subDCBPVVal_typed h a) (subDCBPVVal_typed h b) (subDCBPVVal_typed h c)
    | .refl a => .refl (subDCBPVVal_typed h a)
    | .sigma a b => .sigma (subDCBPVVal_typed h a) (subDCBPVVal_typed h.lift b)
    | .pair a b c => by
      have hc := (subDCBPVVal_typed h c)
      simp only [dc_sub_single_Val] at hc
      exact .pair (subDCBPVVal_typed h a) (subDCBPVVal_typed h b) hc
    | .sum a b => .sum (subDCBPVVal_typed h a) (subDCBPVVal_typed h b)
    | .inl a b => .inl (subDCBPVVal_typed h a) (subDCBPVVal_typed h b)
    | .inr a b => .inr (subDCBPVVal_typed h a) (subDCBPVVal_typed h b)
    | .convVal a b c => .convVal (DCValConv.sub f a) (subDCBPVVal_typed h b) (subDCBPVVal_typed h c)
  theorem subDCBPVComp_typed {f Γ Δ} (h : DCSubTyped f Γ Δ) {x T} :
      DCBPVCompTyped Γ x T → DCBPVCompTyped Δ (subDCBPVComp f x) (subDCBPVComp f T)
    | .univ => .univ
    | .F a => .F (subDCBPVVal_typed h a)
    | .ret a => .ret (subDCBPVVal_typed h a)
    | .force a => .force (subDCBPVVal_typed h a)
    | .pi a b => .pi (subDCBPVVal_typed h a) (subDCBPVComp_typed h.lift b)
    | .lam a b => .lam (subDCBPVVal_typed h a) (subDCBPVComp_typed h.lift b)
    | .app a b => by
      rw [dc_sub_single_Comp]
      exact .app (subDCBPVComp_typed h a) (subDCBPVVal_typed h b)
    | .letSync a b c => by
      have hc := (subDCBPVComp_typed h.lift c)
      simp only [dc_sub_shift_Comp] at hc
      exact .letSync (subDCBPVComp_typed h a) (subDCBPVComp_typed h b) hc
    | .dlet a b c => .dlet (subDCBPVComp_typed h a) (subDCBPVComp_typed h.lift b) (subDCBPVComp_typed h.lift c)
    | .recSum a b c d => by
      have hc := (subDCBPVComp_typed h c)
      simp only [subDCBPVComp, subDCBPVVal, liftDC, dc_sub_shift_Comp] at hc
      have hd := (subDCBPVComp_typed h d)
      simp only [subDCBPVComp, subDCBPVVal, liftDC, dc_sub_shift_Comp] at hd
      exact .recSum (subDCBPVVal_typed h a) (subDCBPVComp_typed h b) hc hd
    | .recPair a b c => by
      have hc := (subDCBPVComp_typed h c)
      simp only [subDCBPVComp, subDCBPVVal, liftDC, dc_sub_shift_Comp] at hc
      exact .recPair (subDCBPVVal_typed h a) (subDCBPVComp_typed h b) hc
    | .recEq a b c => by
      have hb := (subDCBPVComp_typed h b)
      simp only [subDCBPVComp, subDCBPVVal, liftDC, dc_sub_shift_Val] at hb
      exact .recEq (subDCBPVVal_typed h a) hb (subDCBPVComp_typed h c)
    | .convComp a b c => .convComp (DCConv.sub f a) (subDCBPVComp_typed h b) (subDCBPVComp_typed h c)
end

theorem dcSingle_typed {Γ v A} (hv : DCBPVValTyped Γ v A) :
    DCSubTyped (dcSingle 0 v) (A::Γ) Γ := by
  intro i B hi
  cases hi with
  | here =>
    change DCBPVValTyped Γ v (substDCBPVVal 0 v (shiftDCBPVVal A))
    rw [dc_cancel_Val]
    exact hv
  | @there _ T _ i h =>
    change DCBPVValTyped Γ _ (substDCBPVVal 0 v (shiftDCBPVVal T))
    rw [dc_cancel_Val]
    simpa only [dcSingle, replaceD, Nat.zero_lt_succ, Nat.succ_ne_zero,
      ↓reduceIte, Nat.add_sub_cancel] using (DCBPVValTyped.var h)

/-! ## Inversion through a spine of conversions

A raw introduction can be used without changing its type. Otherwise,
the *last* conversion furnishes a sorted target. This distinction avoids
assuming an extra well-formedness hypothesis in the head-step theorem. -/

def DCVChange (Γ : List DCBPVVal) (X Y : DCBPVVal) : Prop :=
  X = Y ∨ DCValConv X Y ∧ ∃ i, DCBPVValTyped Γ X (.univ i)

theorem DCVChange.witness : DCVChange [] (.univ 0) (.univ 0) := .inl rfl

theorem DCVChange.conv {Γ X Y} (d : DCVChange Γ X Y) : DCValConv X Y := by
  rcases d with rfl | ⟨d,_⟩
  · exact .refl
  · exact d

theorem DCVChange.more {Γ X Y Z i} (e : DCValConv X Y) (k : DCBPVValTyped Γ X (.univ i))
    (d : DCVChange Γ Y Z) : DCVChange Γ X Z :=
  .inr ⟨e.trans d.conv,_,k⟩

def DCCChange (Γ : List DCBPVVal) (X Y : DCBPVComp) : Prop :=
  X = Y ∨ DCConv X Y ∧ ∃ i, DCBPVCompTyped Γ X (.univ i)

theorem DCCChange.witness : DCCChange [] (.univ 0) (.univ 0) := .inl rfl

theorem DCCChange.conv {Γ X Y} (d : DCCChange Γ X Y) : DCConv X Y := by
  rcases d with rfl | ⟨d,_⟩
  · exact .refl
  · exact d

theorem DCCChange.more {Γ X Y Z i} (e : DCConv X Y) (k : DCBPVCompTyped Γ X (.univ i))
    (d : DCCChange Γ Y Z) : DCCChange Γ X Z :=
  .inr ⟨e.trans d.conv,_,k⟩

private theorem dc_U_sort {Γ T X} (h : DCBPVValTyped Γ (.U X) T) :
    ∃ i, DCBPVCompTyped Γ X (.univ i) := by
  generalize eq : DCBPVVal.U X = t at h
  induction h using DCBPVValTyped.rec (motive_2 := fun _ _ _ _ => True) generalizing X with
  | U k _ => cases eq; exact ⟨_,k⟩
  | convVal _ _ _ _ ih =>
    exact ih eq
  | _ => first | trivial | cases eq

private theorem dc_F_sort {Γ T A} (h : DCBPVCompTyped Γ (.F A) T) :
    ∃ i, DCBPVValTyped Γ A (.univ i) := by
  generalize eq : DCBPVComp.F A = t at h
  induction h using DCBPVCompTyped.rec (motive_1 := fun _ _ _ _ => True) generalizing A with
  | F k _ => cases eq; exact ⟨_,k⟩
  | convComp _ _ _ _ ih =>
    exact ih eq
  | _ => first | trivial | cases eq

private theorem dc_pi_sort {Γ T A X} (h : DCBPVCompTyped Γ (.pi A X) T) :
    ∃ i j, DCBPVValTyped Γ A (.univ i) ∧ DCBPVCompTyped (A::Γ) X (.univ j) := by
  generalize eq : DCBPVComp.pi A X = t at h
  induction h using DCBPVCompTyped.rec (motive_1 := fun _ _ _ _ => True) generalizing A X with
  | pi a b _ _ => cases eq; exact ⟨_,_,a,b⟩
  | convComp _ _ _ _ ih =>
    exact ih eq
  | _ => first | trivial | cases eq

private theorem dc_sigma_sort {Γ T A B} (h : DCBPVValTyped Γ (.sigma A B) T) :
    ∃ i j, DCBPVValTyped Γ A (.univ i) ∧ DCBPVValTyped (A::Γ) B (.univ j) := by
  generalize eq : DCBPVVal.sigma A B = t at h
  induction h using DCBPVValTyped.rec (motive_2 := fun _ _ _ _ => True) generalizing A B with
  | sigma a b _ _ => cases eq; exact ⟨_,_,a,b⟩
  | convVal _ _ _ _ ih =>
    exact ih eq
  | _ => first | trivial | cases eq

private theorem dc_sum_sort {Γ T A B} (h : DCBPVValTyped Γ (.sum A B) T) :
    ∃ i j, DCBPVValTyped Γ A (.univ i) ∧ DCBPVValTyped Γ B (.univ j) := by
  generalize eq : DCBPVVal.sum A B = t at h
  induction h using DCBPVValTyped.rec (motive_2 := fun _ _ _ _ => True) generalizing A B with
  | sum a b _ _ => cases eq; exact ⟨_,_,a,b⟩
  | convVal _ _ _ _ ih =>
    exact ih eq
  | _ => first | trivial | cases eq

private theorem dc_eqTy_sort {Γ T A v w} (h : DCBPVValTyped Γ (.eqTy A v w) T) :
    ∃ i, DCBPVValTyped Γ A (.univ i) ∧ DCBPVValTyped Γ v A ∧ DCBPVValTyped Γ w A := by
  generalize eq : DCBPVVal.eqTy A v w = t at h
  induction h using DCBPVValTyped.rec (motive_2 := fun _ _ _ _ => True) generalizing A v w with
  | eqTy a b c _ _ _ => cases eq; exact ⟨_,a,b,c⟩
  | convVal _ _ _ _ ih =>
    exact ih eq
  | _ => first | trivial | cases eq

private theorem dc_ret_gen {Γ T v} (h : DCBPVCompTyped Γ (.ret v) T) :
    ∃ A, DCBPVValTyped Γ v A ∧ DCCChange Γ T (.F A) := by
  generalize eq : DCBPVComp.ret v = t at h
  induction h using DCBPVCompTyped.rec (motive_1 := fun _ _ _ _ => True) generalizing v with
  | ret a _ => cases eq; exact ⟨_,a,.inl rfl⟩
  | convComp e kT _ _ ih =>
    obtain ⟨_,a,d⟩ := ih eq
    exact ⟨_,a,DCCChange.more e kT d⟩
  | _ => first | trivial | cases eq

private theorem dc_lam_gen {Γ T A b} (h : DCBPVCompTyped Γ (.lam A b) T) :
    ∃ i X, DCBPVValTyped Γ A (.univ i) ∧ DCBPVCompTyped (A::Γ) b X ∧
      DCCChange Γ T (.pi A X) := by
  generalize eq : DCBPVComp.lam A b = t at h
  induction h using DCBPVCompTyped.rec (motive_1 := fun _ _ _ _ => True) generalizing A b with
  | lam k a _ _ => cases eq; exact ⟨_,_,k,a,.inl rfl⟩
  | convComp e kT _ _ ih =>
    obtain ⟨_,_,k,a,d⟩ := ih eq
    exact ⟨_,_,k,a,DCCChange.more e kT d⟩
  | _ => first | trivial | cases eq

private theorem dc_thunk_gen {Γ T b} (h : DCBPVValTyped Γ (.thunk b) T) :
    ∃ X, DCBPVCompTyped Γ b X ∧ DCVChange Γ T (.U X) := by
  generalize eq : DCBPVVal.thunk b = t at h
  induction h using DCBPVValTyped.rec (motive_2 := fun _ _ _ _ => True) generalizing b with
  | thunk a _ => cases eq; exact ⟨_,a,.inl rfl⟩
  | convVal e kT _ _ ih =>
    obtain ⟨_,a,d⟩ := ih eq
    exact ⟨_,a,DCVChange.more e kT d⟩
  | _ => first | trivial | cases eq

private theorem dc_pair_gen {Γ T v w} (h : DCBPVValTyped Γ (.pair v w) T) :
    ∃ A B, DCBPVValTyped Γ v A ∧ DCBPVValTyped Γ w (substDCBPVVal 0 v B) ∧
      DCVChange Γ T (.sigma A B) := by
  generalize eq : DCBPVVal.pair v w = t at h
  induction h using DCBPVValTyped.rec (motive_2 := fun _ _ _ _ => True) generalizing v w with
  | pair _ a b _ _ _ => cases eq; exact ⟨_,_,a,b,.inl rfl⟩
  | convVal e kT _ _ ih =>
    obtain ⟨_,_,a,b,d⟩ := ih eq
    exact ⟨_,_,a,b,DCVChange.more e kT d⟩
  | _ => first | trivial | cases eq

private theorem dc_inl_gen {Γ T v} (h : DCBPVValTyped Γ (.inl v) T) :
    ∃ A B, DCBPVValTyped Γ v A ∧ DCVChange Γ T (.sum A B) := by
  generalize eq : DCBPVVal.inl v = t at h
  induction h using DCBPVValTyped.rec (motive_2 := fun _ _ _ _ => True) generalizing v with
  | inl a _ _ _ => cases eq; exact ⟨_,_,a,.inl rfl⟩
  | convVal e kT _ _ ih =>
    obtain ⟨_,_,a,d⟩ := ih eq
    exact ⟨_,_,a,DCVChange.more e kT d⟩
  | _ => first | trivial | cases eq

private theorem dc_inr_gen {Γ T v} (h : DCBPVValTyped Γ (.inr v) T) :
    ∃ A B, DCBPVValTyped Γ v B ∧ DCVChange Γ T (.sum A B) := by
  generalize eq : DCBPVVal.inr v = t at h
  induction h using DCBPVValTyped.rec (motive_2 := fun _ _ _ _ => True) generalizing v with
  | inr a _ _ _ => cases eq; exact ⟨_,_,a,.inl rfl⟩
  | convVal e kT _ _ ih =>
    obtain ⟨_,_,a,d⟩ := ih eq
    exact ⟨_,_,a,DCVChange.more e kT d⟩
  | _ => first | trivial | cases eq

private theorem dc_refl_gen {Γ T } (h : DCBPVValTyped Γ (.refl) T) :
    ∃ A v, DCBPVValTyped Γ v A ∧ DCVChange Γ T (.eqTy A v v) := by
  generalize eq : DCBPVVal.refl = t at h
  induction h using DCBPVValTyped.rec (motive_2 := fun _ _ _ _ => True) with
  | refl a _ => cases eq; exact ⟨_,_,a,.inl rfl⟩
  | convVal e kT _ _ ih =>
    obtain ⟨_,_,a,d⟩ := ih eq
    exact ⟨_,_,a,DCVChange.more e kT d⟩
  | _ => first | trivial | cases eq

/-- Context conversion at the head uses the identity substitution,
checking index zero at the old type in the new context. -/
theorem dc_context_change {Γ A B i} (e : DCValConv A B) (hA : DCBPVValTyped Γ A (.univ i)) :
    DCSubTyped DCBPVVal.bvar (A::Γ) (B::Γ) := by
  intro k X l
  rw [dc_sub_id_Val]
  cases l with
  | here =>
    have k : DCBPVValTyped (B::Γ) (shiftDCBPVVal A) (.univ i) :=
      renDCBPVVal_typed (f := Nat.succ) (fun _ _ q => .there q) hA
    exact .convVal (DCValConv.ren Nat.succ e) k (.var .here)
  | there h => exact .var (.there h)

theorem dc_ret_inv {Γ v A} (h : DCBPVCompTyped Γ (.ret v) (.F A)) :
    DCBPVValTyped Γ v A := by
  obtain ⟨B,hv,d⟩ := dc_ret_gen h
  rcases d with e | ⟨e,_,k⟩
  · cases e; exact hv
  · obtain ⟨_,ka⟩ := dc_F_sort k
    exact .convVal e.F_inj ka hv

theorem dc_lam_inv {Γ A B t X} (h : DCBPVCompTyped Γ (.lam A t) (.pi B X)) :
    DCBPVCompTyped (B::Γ) t X := by
  obtain ⟨_,Y,ka,hb,d⟩ := dc_lam_gen h
  rcases d with e | ⟨e,_,k⟩
  · cases e; exact hb
  · obtain ⟨eA,eX⟩ := e.pi_inj
    obtain ⟨_,_,_,kx⟩ := dc_pi_sort k
    have g := subDCBPVComp_typed (dc_context_change eA.symm ka) hb
    rw [dc_sub_id_Comp, dc_sub_id_Comp] at g
    exact .convComp eX kx g

theorem dc_thunk_inv {Γ t X} (h : DCBPVValTyped Γ (.thunk t) (.U X)) :
    DCBPVCompTyped Γ t X := by
  obtain ⟨Y,hb,d⟩ := dc_thunk_gen h
  rcases d with e | ⟨e,_,k⟩
  · cases e; exact hb
  · obtain ⟨_,kx⟩ := dc_U_sort k
    exact .convComp e.U_inj kx hb

theorem dc_inl_inv {Γ v A B} (h : DCBPVValTyped Γ (.inl v) (.sum A B)) :
    DCBPVValTyped Γ v A := by
  obtain ⟨_,_,hv,d⟩ := dc_inl_gen h
  rcases d with e | ⟨e,_,k⟩
  · cases e; exact hv
  · obtain ⟨_,_,ka,_⟩ := dc_sum_sort k
    exact .convVal e.sum_inj.1 ka hv

theorem dc_inr_inv {Γ v A B} (h : DCBPVValTyped Γ (.inr v) (.sum A B)) :
    DCBPVValTyped Γ v B := by
  obtain ⟨_,_,hv,d⟩ := dc_inr_gen h
  rcases d with e | ⟨e,_,k⟩
  · cases e; exact hv
  · obtain ⟨_,_,_,kb⟩ := dc_sum_sort k
    exact .convVal e.sum_inj.2 kb hv

theorem dc_pair_inv {Γ v w A B} (h : DCBPVValTyped Γ (.pair v w) (.sigma A B)) :
    DCBPVValTyped Γ v A ∧ DCBPVValTyped Γ w (substDCBPVVal 0 v B) := by
  obtain ⟨_,_,hv,hw,d⟩ := dc_pair_gen h
  rcases d with e | ⟨e,_,k⟩
  · cases e; exact ⟨hv,hw⟩
  · obtain ⟨_,_,ka,kb⟩ := dc_sigma_sort k
    obtain ⟨eA,eB⟩ := e.sigma_inj
    have g := DCBPVValTyped.convVal eA ka hv
    exact ⟨g, .convVal (DCValConv.sub (dcSingle 0 v) eB)
      (subDCBPVVal_typed (dcSingle_typed g) kb) hw⟩

theorem dc_refl_inv {Γ A v w} (h : DCBPVValTyped Γ .refl (.eqTy A v w)) :
    DCBPVValTyped Γ v A ∧ DCBPVValTyped Γ w A ∧ DCValConv v w := by
  obtain ⟨_,_,hv,d⟩ := dc_refl_gen h
  rcases d with e | ⟨e,_,k⟩
  · cases e; exact ⟨hv,hv,.refl⟩
  · obtain ⟨_,_,x,y⟩ := dc_eqTy_sort k
    obtain ⟨_,p,q⟩ := e.eqTy_inj
    exact ⟨x,y,p.trans q.symm⟩

private theorem dc_pair_motive (M : DCBPVComp) (v w : DCBPVVal) :
    substDCBPVComp 0 w (subDCBPVComp (liftDC (dcSingle 0 v))
      (.app (shiftDCBPVComp (shiftDCBPVComp M)) (.pair (.bvar 1) (.bvar 0)))) =
    .app M (.pair v w) := by
  rw [subDCBPVComp, dc_sub_shift_Comp]
  change substDCBPVComp 0 w (.app (shiftDCBPVComp (substDCBPVComp 0 v (shiftDCBPVComp M)))
    (.pair (shiftDCBPVVal v) (.bvar 0))) = _
  rw [dc_cancel_Comp]
  change DCBPVComp.app (substDCBPVComp 0 w (shiftDCBPVComp M))
    (.pair (substDCBPVVal 0 w (shiftDCBPVVal v)) w) = _
  rw [dc_cancel_Comp, dc_cancel_Val]

private theorem dc_eq_result {Γ A v w M i u}
    (h : DCBPVValTyped Γ w A)
    (e : DCBPVValTyped Γ u (.eqTy A v w))
    (m : DCBPVCompTyped Γ M (.pi A (.pi (.eqTy (shiftDCBPVVal A) (shiftDCBPVVal v) (.bvar 0)) (.univ i)))) :
    DCBPVCompTyped Γ (.app (.app M w) u) (.univ i) := by
  have h₁ := DCBPVCompTyped.app m h
  change DCBPVCompTyped Γ (.app M w)
    (.pi (.eqTy (substDCBPVVal 0 w (shiftDCBPVVal A))
      (substDCBPVVal 0 w (shiftDCBPVVal v)) w) (.univ i)) at h₁
  rw [dc_cancel_Val,dc_cancel_Val] at h₁
  exact .app h₁ e

/-- Subject reduction for the executable head relation, including redexes
whose intro and elimination types differ by arbitrary contextual conversion. -/
theorem dc_preservation {Γ x X y} (ht : DCBPVCompTyped Γ x X) (r : DCRed x y) :
    DCBPVCompTyped Γ y X := by
  induction ht using DCBPVCompTyped.rec (motive_1 := fun _ _ _ _ => True) generalizing y with
  | convComp e g _ _ ih => exact .convComp e g (ih r)
  | force h _ => cases r; exact dc_thunk_inv h
  | app h hv ih _ =>
    cases r with
    | head e => exact .app (ih e) hv
    | beta => exact subDCBPVComp_typed (dcSingle_typed hv) (dc_lam_inv h)
  | letSync hs hX hb ih _ _ =>
    cases r with
    | bind r => exact .letSync (ih r) hX hb
    | letRet =>
      have h := subDCBPVComp_typed (dcSingle_typed (dc_ret_inv hs)) hb
      rw [show subDCBPVComp (dcSingle 0 _) (shiftDCBPVComp _) = _ from dc_cancel_Comp _ _] at h
      exact h
  | dlet hs hX hb ih _ _ =>
    cases r with
    | dbind r => exact .expand (.bind r) (.letSync hs .univ hX) (.dlet (ih r) hX hb)
    | dletRet => exact .expand .letRet (.letSync hs .univ hX) (subDCBPVComp_typed (dcSingle_typed (dc_ret_inv hs)) hb)
  | recPair hv _ hf _ _ _ =>
    cases r
    obtain ⟨hv,hw⟩ := dc_pair_inv hv
    have h := DCBPVCompTyped.app (.app hf hv) hw
    rw [dc_pair_motive] at h
    exact h
  | @recSum _ _ _ _ M _ _ _ hv _ hl hr _ _ _ _ =>
    cases r
    · have ha := dc_inl_inv hv
      have h := DCBPVCompTyped.app hl ha
      simp only [substDCBPVComp, subDCBPVComp, subDCBPVVal] at h
      rw [show ∀ v, subDCBPVComp (dcSingle 0 v) (shiftDCBPVComp M) = M from
        fun v => dc_cancel_Comp v M] at h
      exact h
    · have hb := dc_inr_inv hv
      have h := DCBPVCompTyped.app hr hb
      simp only [substDCBPVComp, subDCBPVComp, subDCBPVVal] at h
      rw [show ∀ v, subDCBPVComp (dcSingle 0 v) (shiftDCBPVComp M) = M from
        fun v => dc_cancel_Comp v M] at h
      exact h
  | recEq h m hf _ _ _ =>
    cases r
    obtain ⟨_,hw,eq⟩ := dc_refl_inv h
    exact .convComp (.app (.app .refl eq.symm) .refl) (dc_eq_result hw h m) hf
  | _ => first | trivial | cases r

theorem DCSteps.typed {Γ x X y} (r : DCSteps x y) (ht : DCBPVCompTyped Γ x X) :
    DCBPVCompTyped Γ y X := by
  induction r with
  | refl => exact ht
  | next e _ ih => exact ih (dc_preservation ht e)

theorem DCSteps.conv {x y} (r : DCSteps x y) : DCConv x y := by
  induction r with
  | refl => exact .refl
  | next e _ ih => exact .trans (.step e.step) ih

theorem dcCanonical_inv {Γ t T} (h : DCBPVCompTyped Γ t T) :
    (∀ v A, t = .ret v → DCSteps T (.F A) → DCBPVValTyped Γ v A) ∧
    (∀ A b B X, t = .lam A b → DCSteps T (.pi B X) → DCBPVCompTyped (B::Γ) b X) := by
  constructor
  · intro v A eq d
    subst t
    obtain ⟨_,_,e⟩ := dc_ret_gen h
    rcases e with rfl | ⟨_,_,k⟩
    · cases d with
      | refl => exact dc_ret_inv h
      | next r => cases r
    · exact dc_ret_inv (.convComp d.conv.symm (d.typed k) h)
  · intro A b B X eq d
    subst t
    obtain ⟨_,_,_,_,e⟩ := dc_lam_gen h
    rcases e with rfl | ⟨_,_,k⟩
    · cases d with
      | refl => exact dc_lam_inv h
      | next r => cases r
    · exact dc_lam_inv (.convComp d.conv.symm (d.typed k) h)

theorem stepDCBPV_preserves_typing {Γ x X y} (h : DCBPVCompTyped Γ x X)
    (s : stepDCBPV x = some y) : DCBPVCompTyped Γ y X :=
  dc_preservation h (stepDCBPV_red s)

theorem dcbpv_dependent_return :
    DCBPVCompTyped [] (.ret .refl)
      (.letSync (.ret (.lit 3)) (.F (.eqTy .word (.bvar 0) (.bvar 0)))) :=
  stepDCBPV_preserves_typing dcbpvCompTyped_closed_witness rfl

theorem dcbpv_reuse_dlet :
    DCBPVCompTyped [] (.letSync (.dlet (.ret (.lit 3)) (.ret .refl)) (.ret (.lit 0))) (.F .word) :=
  .letSync (A := .eqTy .word (.lit 3) (.lit 3))
    (.convComp (.symm (.step rfl)) (.F (.eqTy .word .lit .lit)) dcbpvCompTyped_closed_witness)
    (.F .word) (.ret .lit)

theorem dcbpv_recPair_steps :
    let f := DCBPVComp.lam .word (.lam .word (.ret (.bvar 0)))
    let t := DCBPVComp.recPair (.pair (.lit 1) (.lit 2))
      (.lam (.sigma .word .word) (.F .word)) f
    ((stepDCBPV t).bind stepDCBPV).bind stepDCBPV = some (.ret (.lit 2)) := rfl

set_option backward.match.sparseCases false in
@[expose] def DCBPVVal.hasEqHead : DCBPVVal → Bool
  | .eqTy .. => true
  | _ => false

theorem DCValConv.eqHead {v w} (h : DCValConv v w) :
    v.hasEqHead = w.hasEqHead := by
  induction h using DCValConv.rec (motive_2 := fun _ _ _ => True) with
  | symm _ ih => exact ih.symm
  | trans _ _ a b => exact a.trans b
  | _ => first | rfl | trivial

/-- Closed proofs of word equations remain consistent even if a
conversion appears at the root of a derivation. -/
theorem dcbpv_closed_word_equality {v : DCBPVVal} {x y : UInt64}
    (hv : DCBPVValTyped [] v (.eqTy .word (.lit x) (.lit y))) : x = y := by
  suffices ∀ {Γ v T}, DCBPVValTyped Γ v T → Γ = [] →
      DCValConv T (.eqTy .word (.lit x) (.lit y)) → x = y from this hv rfl .refl
  intro Γ v T h
  induction h using DCBPVValTyped.rec (motive_2 := fun _ _ _ _ => True) with
  | var e => intro he; subst_vars; cases e
  | convVal d _ _ _ ih => exact fun e q => ih e (d.symm.trans q)
  | refl =>
    intro _ d
    obtain ⟨_,a,b⟩ := d.eqTy_inj
    exact (a.symm.trans b).lit_inj
  | _ => first | trivial | (intro _ d; cases d.eqHead)

/-- Figure 3 conversion under a thunk changes the right endpoint of an
equality proof. The left endpoint remains the suspended redex. -/
theorem dcbpv_under_thunk :
    DCBPVValTyped [] .refl (.eqTy (.U (.F .word))
      (.thunk (.force (.thunk (.ret (.lit 0))))) (.thunk (.ret (.lit 0)))) :=
  .convVal (.eqTy .refl .refl dcValConv_closed_witness.symm)
    (.eqTy (.U (.F .word)) (.thunk (.force (.thunk (.ret .lit)))) (.thunk (.ret .lit)))
    (.refl (.thunk (.force (.thunk (.ret .lit)))))

theorem dcbpv_conversion_beta :
    DCBPVCompTyped [] (.ret .refl) (.F (.eqTy (.U (.F .word))
      (.thunk (.force (.thunk (.ret (.lit 0))))) (.thunk (.ret (.lit 0))))) :=
  stepDCBPV_preserves_typing
    (x := .force (.thunk (.ret .refl))) (.force (.thunk (.ret dcbpv_under_thunk))) rfl

/-! ## Regularity and subject reduction for full contextual contraction

The head-step theorem does not require well-formedness of unused context
entries. Contextual steps can change an index in a result type supplied by
a free variable, so the full theorem uses the context formation rules of
Figure 3. -/
inductive DCContext : List DCBPVVal → Prop where
  | nil : DCContext []
  | cons {Γ A i} : DCContext Γ → DCBPVValTyped Γ A (.univ i) → DCContext (A::Γ)

theorem dcContext_closed_witness : DCContext [.word] := .cons .nil .word

theorem DCBPVValTyped.weaken {Γ v A} (h : DCBPVValTyped Γ v A) (B) :
    DCBPVValTyped (B::Γ) (shiftDCBPVVal v) (shiftDCBPVVal A) :=
  renDCBPVVal_typed (f := Nat.succ) (fun _ _ q => .there q) h

theorem DCBPVCompTyped.weaken {Γ v A} (h : DCBPVCompTyped Γ v A) (B) :
    DCBPVCompTyped (B::Γ) (shiftDCBPVComp v) (shiftDCBPVComp A) :=
  renDCBPVComp_typed (f := Nat.succ) (fun _ _ q => .there q) h

theorem DCLookup.sort {Γ n A} (l : DCLookup Γ n A) (w : DCContext Γ) :
    ∃ i, DCBPVValTyped Γ A (.univ i) := by
  induction l with
  | here =>
    cases w with
    | @cons _ _ i _ h => exact ⟨i,h.weaken _⟩
  | there _ ih =>
    cases w with
    | cons q =>
      obtain ⟨i,k⟩ := ih q
      exact ⟨i,k.weaken _⟩

mutual
  theorem DCBPVValTyped.sort {Γ t A} :
      DCBPVValTyped Γ t A → DCContext Γ → ∃ i, DCBPVValTyped Γ A (.univ i)
    | .var l, w => l.sort w
    | .word, _ => ⟨_,.univ⟩
    | .lit, _ => ⟨_,.word⟩
    | .univ, _ => ⟨_,.univ⟩
    | .U _, _ => ⟨_,.univ⟩
    | .thunk h, w => by obtain ⟨_,k⟩ := DCBPVCompTyped.sort h w; exact ⟨_,.U k⟩
    | .eqTy .., _ => ⟨_,.univ⟩
    | .refl h, w => by obtain ⟨_,k⟩ := DCBPVValTyped.sort h w; exact ⟨_,.eqTy k h h⟩
    | .sigma .., _ => ⟨_,.univ⟩
    | .pair k _ _, _ => ⟨_,k⟩
    | .sum .., _ => ⟨_,.univ⟩
    | .inl h k, w => by obtain ⟨_,l⟩ := DCBPVValTyped.sort h w; exact ⟨_,.sum l k⟩
    | .inr h k, w => by obtain ⟨_,l⟩ := DCBPVValTyped.sort h w; exact ⟨_,.sum k l⟩
    | .convVal _ k _, _ => ⟨_,k⟩
  theorem DCBPVCompTyped.sort {Γ t X} :
      DCBPVCompTyped Γ t X → DCContext Γ → ∃ i, DCBPVCompTyped Γ X (.univ i)
    | .univ, _ => ⟨_,.univ⟩
    | .F _, _ => ⟨_,.univ⟩
    | .ret h, w => by obtain ⟨_,k⟩ := DCBPVValTyped.sort h w; exact ⟨_,.F k⟩
    | .force h, w => by obtain ⟨_,k⟩ := DCBPVValTyped.sort h w; exact dc_U_sort k
    | .pi .., _ => ⟨_,.univ⟩
    | .lam k h, w => by
      obtain ⟨_,l⟩ := DCBPVCompTyped.sort h (.cons w k)
      exact ⟨_,.pi k l⟩
    | .app h v, w => by
      obtain ⟨_,k⟩ := DCBPVCompTyped.sort h w
      obtain ⟨_,j,_,l⟩ := dc_pi_sort k
      exact ⟨j,subDCBPVComp_typed (dcSingle_typed v) l⟩
    | .letSync _ k _, _ => ⟨_,k⟩
    | .dlet h k _, _ => ⟨_,.letSync h .univ k⟩
    | .recSum (i := i) v m _ _, _ => ⟨i,.app m v⟩
    | .recPair (i := i) v m _, _ => ⟨i,.app m v⟩
    | .recEq e m _, w => by
      obtain ⟨_,k⟩ := DCBPVValTyped.sort e w
      obtain ⟨_,_,_,v⟩ := dc_eqTy_sort k
      exact ⟨_,dc_eq_result v e m⟩
    | .convComp _ k _, _ => ⟨_,k⟩
end

private theorem dc_change_comp {Γ A B i b X} (ka : DCBPVValTyped Γ A (.univ i))
    (p : DCParVal A B) (h : DCBPVCompTyped (A::Γ) b X) :
    DCBPVCompTyped (B::Γ) b X := by
  have h' := subDCBPVComp_typed (dc_context_change p.conv ka) h
  rw [dc_sub_id_Comp,dc_sub_id_Comp] at h'
  exact h'

private theorem dc_change_val {Γ A B i b X} (ka : DCBPVValTyped Γ A (.univ i))
    (p : DCParVal A B) (h : DCBPVValTyped (A::Γ) b X) :
    DCBPVValTyped (B::Γ) b X := by
  have h' := subDCBPVVal_typed (dc_context_change p.conv ka) h
  rw [dc_sub_id_Val,dc_sub_id_Val] at h'
  exact h'

private theorem dcPar_single_index {v w} (p : DCParVal v w) :
    ∀ i, DCParVal (dcSingle 0 v i) (dcSingle 0 w i)
  | 0 => p
  | i+1 => by simpa only [dcSingle, replaceD, Nat.succ_ne_zero, Nat.zero_lt_succ,
      ↓reduceIte, Nat.add_sub_cancel] using (DCParVal.bvar (a := i))

private theorem dc_motive_inl {Γ A B i j k M N l}
    (a : DCBPVValTyped Γ A (.univ i)) (b : DCBPVValTyped Γ B (.univ j))
    (n : DCBPVCompTyped Γ N (.pi (.sum A B) (.univ k))) (e : DCConv N M)
    (h : DCBPVCompTyped Γ l (.pi A (.app (shiftDCBPVComp M) (.inl (.bvar 0))))) :
    DCBPVCompTyped Γ l (.pi A (.app (shiftDCBPVComp N) (.inl (.bvar 0)))) := by
  have m : DCBPVCompTyped (A::Γ) (shiftDCBPVComp N)
      (.pi (.sum (shiftDCBPVVal A) (shiftDCBPVVal B)) (.univ k)) := n.weaken A
  have bx : DCBPVValTyped (A::Γ) (shiftDCBPVVal B) (.univ j) := b.weaken A
  have y : DCBPVCompTyped (A::Γ) (.app (shiftDCBPVComp N) (.inl (.bvar 0))) (.univ k) :=
    .app m (.inl (.var .here) bx)
  exact .convComp (.pi .refl (.app (DCConv.ren Nat.succ e) .refl)) (.pi a y) h

private theorem dc_motive_inr {Γ A B i j k M N r}
    (a : DCBPVValTyped Γ A (.univ i)) (b : DCBPVValTyped Γ B (.univ j))
    (n : DCBPVCompTyped Γ N (.pi (.sum A B) (.univ k))) (e : DCConv N M)
    (h : DCBPVCompTyped Γ r (.pi B (.app (shiftDCBPVComp M) (.inr (.bvar 0))))) :
    DCBPVCompTyped Γ r (.pi B (.app (shiftDCBPVComp N) (.inr (.bvar 0)))) := by
  have m : DCBPVCompTyped (B::Γ) (shiftDCBPVComp N)
      (.pi (.sum (shiftDCBPVVal A) (shiftDCBPVVal B)) (.univ k)) := n.weaken B
  have ax : DCBPVValTyped (B::Γ) (shiftDCBPVVal A) (.univ i) := a.weaken B
  have y : DCBPVCompTyped (B::Γ) (.app (shiftDCBPVComp N) (.inr (.bvar 0))) (.univ k) :=
    .app m (.inr (.var .here) ax)
  exact .convComp (.pi .refl (.app (DCConv.ren Nat.succ e) .refl)) (.pi b y) h

private theorem dc_pair_var (B : DCBPVVal) :
    substDCBPVVal 0 (.bvar 1) (renDCBPVVal (liftDIndex Nat.succ)
      (renDCBPVVal (liftDIndex Nat.succ) B)) = shiftDCBPVVal B := by
  have h := dc_ren_sub_val Nat.succ DCBPVVal.bvar B
  rw [dc_sub_id_Val] at h
  unfold shiftDCBPVVal substDCBPVVal
  rw [dc_sub_ren_val, dc_sub_ren_val, h]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i => simp [liftDIndex,dcSingle,replaceD,renDCBPVVal]

private theorem dc_motive_pair {Γ A B i j k M N f}
    (a : DCBPVValTyped Γ A (.univ i)) (b : DCBPVValTyped (A::Γ) B (.univ j))
    (n : DCBPVCompTyped Γ N (.pi (.sigma A B) (.univ k))) (e : DCConv N M)
    (h : DCBPVCompTyped Γ f (.pi A (.pi B
      (.app (shiftDCBPVComp (shiftDCBPVComp M)) (.pair (.bvar 1) (.bvar 0)))))) :
    DCBPVCompTyped Γ f (.pi A (.pi B
      (.app (shiftDCBPVComp (shiftDCBPVComp N)) (.pair (.bvar 1) (.bvar 0))))) := by
  let U := shiftDCBPVVal (shiftDCBPVVal A)
  let V := renDCBPVVal (liftDIndex Nat.succ) (renDCBPVVal (liftDIndex Nat.succ) B)
  have m : DCBPVCompTyped (B::A::Γ) (shiftDCBPVComp (shiftDCBPVComp N))
      (.pi (.sigma U V) (.univ k)) := (n.weaken A).weaken B
  have ab : DCBPVValTyped (B::A::Γ) (.sigma U V) (.univ (max i j)) :=
    ((DCBPVValTyped.sigma a b).weaken A).weaken B
  have v : DCBPVValTyped (B::A::Γ) (.pair (.bvar 1) (.bvar 0)) (.sigma U V) :=
    .pair ab (.var (.there .here)) (by unfold V; rw [dc_pair_var]; exact .var .here)
  have y : DCBPVCompTyped (B::A::Γ) (.app (shiftDCBPVComp (shiftDCBPVComp N))
      (.pair (.bvar 1) (.bvar 0))) (.univ k) := .app m v
  exact .convComp (.pi .refl (.pi .refl
    (.app (DCConv.ren Nat.succ (DCConv.ren Nat.succ e)) .refl))) (.pi a (.pi b y)) h

private theorem dc_app_index {Γ t u v w A X}
    (g : DCContext Γ) (ft : DCBPVCompTyped Γ t (.pi A X)) (h : DCBPVValTyped Γ v A)
    (fu : DCBPVCompTyped Γ u (.pi A X)) (k : DCBPVValTyped Γ w A) (e : DCParVal v w) :
    DCBPVCompTyped Γ (.app u w) (substDCBPVComp 0 v X) := by
  obtain ⟨_,s⟩ := (DCBPVCompTyped.app ft h).sort g
  exact .convComp (dcPar_one e (.refl X)).conv s (.app fu k)

/- Contextual subject reduction, including both binder annotations and
every dependent eliminator motive. Root contractions can be factored
into the child developments and one of the executable β rules. -/
mutual
  theorem DCBPVValTyped.parallel {Γ v A} : DCBPVValTyped Γ v A → DCContext Γ →
      ∀ {w}, DCParVal v w → DCBPVValTyped Γ w A
    | .var h, _, _, .bvar => .var h
    | .lit, _, _, .lit => .lit
    | .word, _, _, .word => .word
    | .univ, _, _, .univ => .univ
    | .thunk h, g, _, .thunk r => .thunk (DCBPVCompTyped.parallel h g r)
    | .U h, g, _, .U r => .U (DCBPVCompTyped.parallel h g r)
    | .refl h, _, _, .reflVal => .refl h
    | .eqTy a l r, g, _, .eqTy d p q => by
      have a' := DCBPVValTyped.parallel a g d
      exact .eqTy a' (.convVal d.conv.symm a' (DCBPVValTyped.parallel l g p))
        (.convVal d.conv.symm a' (DCBPVValTyped.parallel r g q))
    | .sigma a b, g, _, .sigma p q =>
      .sigma (DCBPVValTyped.parallel a g p)
        (dc_change_val a p (DCBPVValTyped.parallel b (.cons g a) q))
    | .pair (B := B) s v w, g, _, .pair p q => by
      obtain ⟨_,_,_,kb⟩ := dc_sigma_sort s
      have v' := DCBPVValTyped.parallel v g p
      have idx := DCParVal.sub (dcPar_single_index p) (.refl B)
      exact .pair s v' (.convVal idx.conv.symm (subDCBPVVal_typed (dcSingle_typed v') kb)
        (DCBPVValTyped.parallel w g q))
    | .sum a b, g, _, .sum p q =>
      .sum (DCBPVValTyped.parallel a g p) (DCBPVValTyped.parallel b g q)
    | .inl a b, g, _, .inl p => .inl (DCBPVValTyped.parallel a g p) b
    | .inr b a, g, _, .inr p => .inr (DCBPVValTyped.parallel b g p) a
    | .convVal e k h, g, _, p => .convVal e k (DCBPVValTyped.parallel h g p)
  theorem DCBPVCompTyped.parallel {Γ t X} : DCBPVCompTyped Γ t X → DCContext Γ →
      ∀ {u}, DCPar t u → DCBPVCompTyped Γ u X
    | .univ, _, _, .univ => .univ
    | .F h, g, _, .F p => .F (DCBPVValTyped.parallel h g p)
    | .ret h, g, _, .ret p => .ret (DCBPVValTyped.parallel h g p)
    | .force h, g, _, .force p => .force (DCBPVValTyped.parallel h g p)
    | .force h, g, _, .forceThunk p =>
      dc_preservation (.force (DCBPVValTyped.parallel h g (.thunk p))) .force
    | .pi a b, g, _, .pi p q =>
      .pi (DCBPVValTyped.parallel a g p)
        (dc_change_comp a p (DCBPVCompTyped.parallel b (.cons g a) q))
    | .lam a h, g, _, .lam p q => by
      obtain ⟨_,s⟩ := (DCBPVCompTyped.lam a h).sort g
      exact .convComp (.pi p.conv .refl) s
        (.lam (DCBPVValTyped.parallel a g p)
          (dc_change_comp a p (DCBPVCompTyped.parallel h (.cons g a) q)))
    | .app h v, g, _, .app p q => dc_app_index g h v
        (DCBPVCompTyped.parallel h g p) (DCBPVValTyped.parallel v g q) q
    | .app h v, g, _, .beta p q => dc_preservation
        (dc_app_index g h v (DCBPVCompTyped.parallel h g (.lam (.refl _) p))
          (DCBPVValTyped.parallel v g q) q) .beta
    | .letSync h k b, g, _, .letSync p q => by
      obtain ⟨_,s⟩ := h.sort g
      obtain ⟨_,a⟩ := dc_F_sort s
      exact .letSync (DCBPVCompTyped.parallel h g p) k (DCBPVCompTyped.parallel b (.cons g a) q)
    | .letSync h k b, g, _, .letRet p q => by
      obtain ⟨_,s⟩ := h.sort g
      obtain ⟨_,a⟩ := dc_F_sort s
      exact dc_preservation (.letSync (DCBPVCompTyped.parallel h g (.ret p)) k
        (DCBPVCompTyped.parallel b (.cons g a) q)) .letRet
    | .dlet h k b, g, _, .dlet p q => by
      obtain ⟨_,s⟩ := h.sort g
      obtain ⟨_,a⟩ := dc_F_sort s
      exact .convComp (.letSync p.conv .refl) (.letSync h .univ k)
        (.dlet (DCBPVCompTyped.parallel h g p) k (DCBPVCompTyped.parallel b (.cons g a) q))
    | .dlet h k b, g, _, .dletRet p q => by
      obtain ⟨_,s⟩ := h.sort g
      obtain ⟨_,a⟩ := dc_F_sort s
      exact .convComp (.letSync (.ret p.conv) .refl) (.letSync h .univ k)
        (dc_preservation (.dlet (DCBPVCompTyped.parallel h g (.ret p)) k
          (DCBPVCompTyped.parallel b (.cons g a) q)) .dletRet)
    | .recSum h m l r, g, _, .recSum p q u v => by
      obtain ⟨_,s⟩ := h.sort g
      obtain ⟨_,_,a,b⟩ := dc_sum_sort s
      have n := DCBPVCompTyped.parallel m g q
      exact .convComp (.app q.conv p.conv) (.app m h)
        (.recSum (DCBPVValTyped.parallel h g p) n
          (dc_motive_inl a b n q.conv.symm (DCBPVCompTyped.parallel l g u))
          (dc_motive_inr a b n q.conv.symm (DCBPVCompTyped.parallel r g v)))
    | .recSum h m l r, g, _, .inlElim p u =>
      .convComp (.app .refl (.inl p.conv)) (.app m h)
        (dc_preservation (.recSum (DCBPVValTyped.parallel h g (.inl p)) m
          (DCBPVCompTyped.parallel l g u) r) .inl)
    | .recSum h m l r, g, _, .inrElim p u =>
      .convComp (.app .refl (.inr p.conv)) (.app m h)
        (dc_preservation (.recSum (DCBPVValTyped.parallel h g (.inr p)) m
          l (DCBPVCompTyped.parallel r g u)) .inr)
    | .recPair h m f, g, _, .recPair p q u => by
      obtain ⟨_,s⟩ := h.sort g
      obtain ⟨_,_,a,b⟩ := dc_sigma_sort s
      have n := DCBPVCompTyped.parallel m g q
      exact .convComp (.app q.conv p.conv) (.app m h)
        (.recPair (DCBPVValTyped.parallel h g p) n
          (dc_motive_pair a b n q.conv.symm (DCBPVCompTyped.parallel f g u)))
    | .recPair h m f, g, _, .pairElim p q u =>
      .convComp (.app .refl (.pair p.conv q.conv)) (.app m h)
        (dc_preservation (.recPair (DCBPVValTyped.parallel h g (.pair p q)) m
          (DCBPVCompTyped.parallel f g u)) .pair)
    | .recEq h m f, g, _, .recEq p q u => by
      obtain ⟨_,s⟩ := h.sort g
      obtain ⟨_,_,a,b⟩ := dc_eqTy_sort s
      have n := DCBPVCompTyped.parallel m g q
      exact .convComp (.app (.app q.conv .refl) p.conv) (dc_eq_result b h m)
        (.recEq (DCBPVValTyped.parallel h g p) n
          (.convComp (.app (.app q.conv.symm .refl) .refl) (dc_eq_result a (.refl a) n)
            (DCBPVCompTyped.parallel f g u)))
    | .recEq h m f, g, _, .eqElim p =>
      dc_preservation (.recEq h m (DCBPVCompTyped.parallel f g p)) .eq
    | .convComp e k h, g, _, p => .convComp e k (DCBPVCompTyped.parallel h g p)
end

/-- Figure 3 subject reduction, including the contextual closure of
Definition 4. A single path may cross any number of binders. -/
theorem dc_contextual_preservation {Γ t X u} (g : DCContext Γ)
    (h : DCBPVCompTyped Γ t X) (p : DCPath DCPar t u) : DCBPVCompTyped Γ u X := by
  induction p with
  | refl => exact h
  | next r _ ih => exact ih (h.parallel g r)

theorem dc_contextual_value_preservation {Γ v A w} (g : DCContext Γ)
    (h : DCBPVValTyped Γ v A) (p : DCPath DCParVal v w) : DCBPVValTyped Γ w A := by
  induction p with
  | refl => exact h
  | next r _ ih => exact ih (h.parallel g r)

/-- Conversion is genuinely needed in the codomain of this application.
The right endpoint of the equality contains a suspended force. -/
theorem dcbpv_pi_conversion :
    let T := DCBPVVal.eqTy (.U (.F .word))
      (.thunk (.force (.thunk (.ret (.lit 0))))) (.thunk (.ret (.lit 0)))
    let t := DCBPVComp.app (.lam .word (.ret .refl)) (.lit 7)
    DCBPVCompTyped [] t (.F T) ∧ stepDCBPV t = some (.ret .refl) ∧
      DCBPVCompTyped [] (.ret .refl) (.F T) := by
  intro T t
  have k : DCBPVValTyped [.word] T (.univ 0) :=
    .eqTy (.U (.F .word)) (.thunk (.force (.thunk (.ret .lit)))) (.thunk (.ret .lit))
  have h : DCBPVCompTyped [] (.lam .word (.ret .refl)) (.pi .word (.F T)) :=
    .convComp (.pi .refl (.F (.eqTy .refl .refl dcValConv_closed_witness.symm)))
      (.pi .word (.F k)) (.lam .word (.ret (.refl (.thunk (.force (.thunk (.ret .lit)))))))
  have p : DCBPVCompTyped [] t (.F T) := .app h .lit
  exact ⟨p,rfl,stepDCBPV_preserves_typing p rfl⟩

theorem dcbpv_contextual_witness :
    let T := DCBPVComp.pi .word (.F .word)
    let c := DCBPVComp.lam .word (.force (.thunk (.ret (.bvar 0))))
    let d := DCBPVComp.lam .word (.ret (.bvar 0))
    stepDCBPV c = none ∧ DCConv c d ∧ DCBPVCompTyped [] d T := by
  intro T c d
  have p : DCPar c d := .lam .word (.forceThunk (.ret .bvar))
  have h : DCBPVCompTyped [] c T := .lam .word (.force (.thunk (.ret (.var .here))))
  exact ⟨rfl,p.conv,dc_contextual_preservation .nil h (.next p .refl)⟩

end Aurora.Core.Syntax
end
