module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.ReedSolomon
public import Aurora.Proof.BridgeCut
public import Aurora.Proof.MoeFold

/-!
# Coefficient multiplication modulo Xⁿ − 1

The coefficient formula is independent of any transform. Evaluating at an
n-th root of unity commutes with this convolution even in rings with zero
divisors. Only the ring construction below needs a separating set of roots.
-/

set_option autoImplicit false

public section

namespace Aurora.Exec.FieldsSoA

open Aurora.Prelude (CommRingModel)
open Aurora.Proof.MBP (finSum mul_finSum finSum_add)
open Aurora.Proof.BridgeCut
open Aurora.Proof.MoeFold (sum_perm_slots)

variable {R : Type} (C : CommRingModel R) {n : Nat}

/-- The ascending monomial convention used by the word kernels. -/
theorem horner_ofFn_eq_finSum (a : Fin n → R) (x : R) :
    horner C x (List.ofFn a) = finSum C (fun i => C.mul (a i) (rpow C x i.val)) := by
  induction n with
  | zero => rw [List.ofFn_zero, horner, finSum]
  | succ n ih =>
    rw [List.ofFn_succ, horner, ih, mul_finSum]
    change C.add (a 0) _ = C.add (C.mul (a 0) (rpow C x 0))
      (finSum C fun i : Fin n => C.mul (a i.succ) (rpow C x (i.val + 1)))
    rw [rpow_zero, C.mul_one]
    apply congrArg (C.add (a 0))
    apply congrArg (finSum C)
    funext i
    rw [rpow, ← C.mul_assoc, C.mul_comm x (a i.succ), C.mul_assoc]

theorem horner_ofFn_zero (x : R) :
    horner C x (List.ofFn (fun _ : Fin n => C.zero)) = C.zero := by
  simp only [horner_ofFn_eq_finSum, C.zero_mul, finSum_zero]

theorem horner_ofFn_one (x : R) (hn : 0 < n) :
    horner C x (List.ofFn (fun i : Fin n => if i.val = 0 then C.one else C.zero)) = C.one := by
  cases n with
  | zero => cases hn
  | succ n =>
    rw [List.ofFn_succ, horner]
    simp only [Fin.val_zero, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte,
      horner_ofFn_zero, C.mul_zero, C.add_zero]

theorem horner_ofFn_add (a b : Fin n → R) (x : R) :
    horner C x (List.ofFn (fun i => C.add (a i) (b i))) =
      C.add (horner C x (List.ofFn a)) (horner C x (List.ofFn b)) := by
  simp only [horner_ofFn_eq_finSum, C.right_distrib, finSum_add]

theorem horner_ofFn_neg (a : Fin n → R) (x : R) :
    horner C x (List.ofFn (fun i => C.neg (a i))) = C.neg (horner C x (List.ofFn a)) := by
  apply C.neg_unique
  rw [← horner_ofFn_add]
  simp only [C.add_left_neg, horner_ofFn_zero]

/-- Coefficient `j` of the ordinary product after reducing modulo `Xⁿ − 1`.
Subtraction in `Fin n` wraps around, including when `j < i`. -/
@[expose] def cyclicMul (a b : Fin n → R) (j : Fin n) : R :=
  finSum C (fun i => C.mul (a i) (b (j - i)))

private theorem cyclic_index (i j : Fin n) : (i + j) - i = j := by
  apply Fin.ext
  rw [Fin.val_sub, Fin.val_add, Nat.add_mod_mod, ← Nat.add_assoc,
    Nat.sub_add_cancel (Nat.le_of_lt i.isLt), Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]

private theorem cyclic_reindex (i j : Fin n) : i + (j - i) = j := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_sub, Nat.add_mod_mod, ← Nat.add_assoc,
    Nat.add_sub_of_le (Nat.le_of_lt i.isLt), Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]

/-- Cyclic convolution becomes pointwise multiplication on any n-th root. -/
theorem horner_cyclicMul (a b : Fin n → R) (x : R) (hx : rpow C x n = C.one) :
    horner C x (List.ofFn (cyclicMul C a b)) =
      C.mul (horner C x (List.ofFn a)) (horner C x (List.ofFn b)) := by
  simp only [horner_ofFn_eq_finSum, cyclicMul, finSum_mul]
  rw [finSum_swap]
  apply congrArg (finSum C)
  funext i
  rw [mul_finSum, ← sum_perm_slots C (fun j => i + j) (fun j => j - i)
    (cyclic_index i) (cyclic_reindex i)]
  apply congrArg (finSum C)
  funext j
  rw [cyclic_index, Fin.val_add, rpow_mod_of_order_dvd C x n _ hx,
    rpow_add, C.mul_four_interchange]

private theorem one_rpow (m : Nat) : rpow C C.one m = C.one := by
  induction m with
  | zero => rfl
  | succ m ih => rw [rpow, ih, C.one_mul]

/-- The zero-frequency slot equals the coefficient sum. -/
theorem horner_ofFn_at_one (a : Fin n → R) :
    horner C C.one (List.ofFn a) = finSum C a := by
  simp only [horner_ofFn_eq_finSum, one_rpow, C.mul_one]

/-- A frequency-domain normalization check independent of the transform.
The DC slot sends the unit polynomial to one and convolution to the product
of the two coefficient sums. -/
theorem cyclicMul_dc (a b : Fin (n + 1) → R) :
    finSum C (fun i : Fin (n + 1) => if i.val = 0 then C.one else C.zero) = C.one ∧
    finSum C (cyclicMul C a b) = C.mul (finSum C a) (finSum C b) := by
  constructor
  · rw [← horner_ofFn_at_one, horner_ofFn_one C C.one (Nat.zero_lt_succ n)]
  · simpa only [horner_ofFn_at_one] using horner_cyclicMul C a b C.one (one_rpow C _)

/-- Ordinary coefficient arithmetic on the cyclic quotient. Separation can
be supplied by an inverse transform. It occurs only in the proofs, so the
ring operations require no choice of evaluation set or interpolation. -/
@[expose] def cyclicRingModel (hn : 0 < n)
    (sep : ∀ a b : Fin n → R, (∀ x, rpow C x n = C.one →
      horner C x (List.ofFn a) = horner C x (List.ofFn b)) → a = b) :
    CommRingModel (Fin n → R) where
  zero := fun _ => C.zero
  one := fun i => if i.val = 0 then C.one else C.zero
  add := fun a b i => C.add (a i) (b i)
  neg := fun a i => C.neg (a i)
  mul := cyclicMul C
  add_assoc a b c := funext fun i => C.add_assoc (a i) (b i) (c i)
  add_comm a b := funext fun i => C.add_comm (a i) (b i)
  zero_add a := funext fun i => C.zero_add (a i)
  add_zero a := funext fun i => C.add_zero (a i)
  add_left_neg a := funext fun i => C.add_left_neg (a i)
  mul_assoc a b c := sep _ _ fun x hx => by
    simp only [horner_cyclicMul C _ _ x hx, C.mul_assoc]
  mul_comm a b := sep _ _ fun x hx => by
    rw [horner_cyclicMul C _ _ x hx, horner_cyclicMul C _ _ x hx, C.mul_comm]
  one_mul a := sep _ _ fun x hx => by
    rw [horner_cyclicMul C _ _ x hx, horner_ofFn_one C x hn, C.one_mul]
  mul_one a := sep _ _ fun x hx => by
    rw [horner_cyclicMul C _ _ x hx, horner_ofFn_one C x hn, C.mul_one]
  zero_mul a := sep _ _ fun x hx => by
    rw [horner_cyclicMul C _ _ x hx, horner_ofFn_zero, C.zero_mul]
  mul_zero a := sep _ _ fun x hx => by
    rw [horner_cyclicMul C _ _ x hx, horner_ofFn_zero, C.mul_zero]
  left_distrib a b c := sep _ _ fun x hx => by
    simp only [horner_cyclicMul C _ _ x hx, horner_ofFn_add, C.left_distrib]
  right_distrib a b c := sep _ _ fun x hx => by
    simp only [horner_cyclicMul C _ _ x hx, horner_ofFn_add, C.right_distrib]

end Aurora.Exec.FieldsSoA
