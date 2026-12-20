module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prelude.Basic

set_option autoImplicit false

public section

namespace Aurora.Choreo
open Aurora.Prelude (CommRingModel)

namespace CommRingAlgebra

variable {R : Type} (C : CommRingModel R)

@[expose] def sub (a b : R) : R :=
  C.add a (C.neg b)

theorem sub_self (a : R) : sub C a a = C.zero :=
  C.add_right_neg a

theorem eq_of_sub_eq_zero {a b : R} (h : sub C a b = C.zero) : a = b := by
  calc
    a = C.add a C.zero := (C.add_zero a).symm
    _ = C.add a (C.add (C.neg b) b) := by rw [C.add_left_neg b]
    _ = C.add (sub C a b) b := (C.add_assoc a (C.neg b) b).symm
    _ = C.add C.zero b := by rw [h]
    _ = b := C.zero_add b

theorem mul_neg_right (a b : R) : C.mul a (C.neg b) = C.neg (C.mul a b) :=
  C.ringMul_neg_right a b

theorem mul_neg_left (a b : R) : C.mul (C.neg a) b = C.neg (C.mul a b) :=
  C.ringMul_neg_left a b

theorem neg_add (a b : R) : C.neg (C.add a b) = C.add (C.neg a) (C.neg b) :=
  C.ringNeg_add_distrib a b

theorem sub_add_cancel_right (x y t : R) :
    sub C (C.add x t) (C.add y t) = sub C x y := by
  dsimp only [sub]
  rw [neg_add C y t, C.add_four_interchange x (C.neg y) t (C.neg t),
      C.add_right_neg t, C.add_zero]

theorem mul_sub_right (a b c : R) :
    C.mul (sub C a b) c = sub C (C.mul a c) (C.mul b c) := by
  dsimp only [sub]
  rw [C.right_distrib, mul_neg_left]

end CommRingAlgebra

/-- Symbolic `VEIL` affine value `constPart + Σ_{(s, κ) ∈ padTerms} κ · pads(s)`. -/
structure HidVal (R : Type) where
  constPart : R
  padTerms  : List (Nat × R)
  deriving DecidableEq, Repr

@[expose] def evalPadTerms {R : Type} (C : CommRingModel R) (pads : Nat → R) :
    List (Nat × R) → R
  | [] => C.zero
  | (slot, κ) :: rest => C.add (C.mul κ (pads slot)) (evalPadTerms C pads rest)

theorem evalPadTerms_append {R : Type} (C : CommRingModel R) (pads : Nat → R) :
    (xs ys : List (Nat × R)) →
    evalPadTerms C pads (xs ++ ys) = C.add (evalPadTerms C pads xs) (evalPadTerms C pads ys)
  | [], ys => (C.zero_add (evalPadTerms C pads ys)).symm
  | (slot, κ) :: xs, ys => by
    simp only [List.cons_append, evalPadTerms, evalPadTerms_append C pads xs ys, C.add_assoc]

theorem evalPadTerms_scale {R : Type} (C : CommRingModel R) (pads : Nat → R) (c : R) :
    (xs : List (Nat × R)) →
    evalPadTerms C pads (xs.map fun p => (p.1, C.mul c p.2)) =
      C.mul c (evalPadTerms C pads xs)
  | [] => (C.mul_zero c).symm
  | (slot, κ) :: xs => by
    simp only [List.map_cons, evalPadTerms, evalPadTerms_scale C pads c xs,
      C.left_distrib, C.mul_assoc]

theorem evalPadTerms_neg {R : Type} (C : CommRingModel R) (pads : Nat → R) :
    (xs : List (Nat × R)) →
    evalPadTerms C pads (xs.map fun p => (p.1, C.neg p.2)) =
      C.neg (evalPadTerms C pads xs)
  | [] => C.neg_zero.symm
  | (slot, κ) :: xs => by
    simp only [List.map_cons, evalPadTerms, evalPadTerms_neg C pads xs,
      CommRingAlgebra.mul_neg_left, CommRingAlgebra.neg_add]

namespace HidVal

@[expose] def eval {R : Type} (C : CommRingModel R) (pads : Nat → R) (h : HidVal R) : R :=
  C.add h.constPart (evalPadTerms C pads h.padTerms)

@[expose] def ofConst {R : Type} (c : R) : HidVal R :=
  { constPart := c, padTerms := [] }

@[expose] def add {R : Type} (C : CommRingModel R) (x y : HidVal R) : HidVal R :=
  { constPart := C.add x.constPart y.constPart
    padTerms  := x.padTerms ++ y.padTerms }

@[expose] def neg {R : Type} (C : CommRingModel R) (x : HidVal R) : HidVal R :=
  { constPart := C.neg x.constPart
    padTerms  := x.padTerms.map fun p => (p.1, C.neg p.2) }

@[expose] def sub {R : Type} (C : CommRingModel R) (x y : HidVal R) : HidVal R :=
  add C x (neg C y)

@[expose] def scale {R : Type} (C : CommRingModel R) (k : R) (x : HidVal R) : HidVal R :=
  { constPart := C.mul k x.constPart
    padTerms  := x.padTerms.map fun p => (p.1, C.mul k p.2) }

theorem eval_ofConst {R : Type} (C : CommRingModel R) (pads : Nat → R) (c : R) :
    (ofConst c).eval C pads = c :=
  C.add_zero c

theorem eval_add {R : Type} (C : CommRingModel R) (pads : Nat → R) (x y : HidVal R) :
    (add C x y).eval C pads = C.add (x.eval C pads) (y.eval C pads) := by
  unfold eval add
  dsimp only
  rw [evalPadTerms_append]
  exact C.add_four_interchange _ _ _ _

theorem eval_neg {R : Type} (C : CommRingModel R) (pads : Nat → R) (x : HidVal R) :
    (neg C x).eval C pads = C.neg (x.eval C pads) := by
  unfold eval neg
  dsimp only
  rw [evalPadTerms_neg, CommRingAlgebra.neg_add]

theorem eval_sub {R : Type} (C : CommRingModel R) (pads : Nat → R) (x y : HidVal R) :
    (sub C x y).eval C pads = CommRingAlgebra.sub C (x.eval C pads) (y.eval C pads) := by
  unfold sub CommRingAlgebra.sub
  rw [eval_add, eval_neg]

theorem eval_scale {R : Type} (C : CommRingModel R) (pads : Nat → R) (k : R) (x : HidVal R) :
    (scale C k x).eval C pads = C.mul k (x.eval C pads) := by
  unfold eval scale
  dsimp only
  rw [evalPadTerms_scale, C.left_distrib]

end HidVal

end Aurora.Choreo

end
