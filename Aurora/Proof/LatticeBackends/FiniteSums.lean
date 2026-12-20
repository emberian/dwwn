module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.MBP

public section

namespace Aurora.Proof.LatticeBackends

open Aurora.Proof.MBP

universe u

/-! ## 0. Shared Finite-Index & `CommRingModel` Algebra Helpers -/

/-- Ring subtraction `a - b := a + (-b)` over any `CommRingModel R`. -/
@[expose] def ringSub {R : Type u} (C : CommRingModel R) (a b : R) : R :=
  C.ringSub a b

theorem ringSub_self {R : Type u} (C : CommRingModel R) (a : R) :
    ringSub C a a = C.zero :=
  C.ringSub_self a

theorem neg_add_distrib {R : Type u} (C : CommRingModel R) (a b : R) :
    C.neg (C.add a b) = C.add (C.neg a) (C.neg b) :=
  C.ringNeg_add_distrib a b

theorem mul_neg_right {R : Type u} (C : CommRingModel R) (a b : R) :
    C.mul a (C.neg b) = C.neg (C.mul a b) :=
  C.ringMul_neg_right a b

theorem mul_ringSub_right {R : Type u} (C : CommRingModel R) (a b c : R) :
    C.mul a (ringSub C b c) = ringSub C (C.mul a b) (C.mul a c) := by
  unfold ringSub Aurora.Prelude.CommRingModel.ringSub
  rw [C.left_distrib, mul_neg_right]

theorem ringSub_add_cancel {R : Type u} (C : CommRingModel R) (a b c : R) :
    ringSub C (C.add a c) (C.add b c) = ringSub C a b := by
  unfold ringSub Aurora.Prelude.CommRingModel.ringSub
  rw [neg_add_distrib, C.add_four_interchange a (C.neg b) c (C.neg c),
      C.add_right_neg, C.add_zero]

theorem finSum_zero {R : Type u} (C : CommRingModel R) :
    (w : Nat) → finSum C (fun (_ : Fin w) => C.zero) = C.zero
  | 0 => rfl
  | w + 1 => by
    unfold finSum headFin tailFin
    rw [finSum_zero C w, C.zero_add]

theorem finSum_mul_right {R : Type u} (C : CommRingModel R) (c : R) :
    {w : Nat} → (f : Fin w → R) →
      C.mul (finSum C f) c = finSum C (fun i => C.mul (f i) c)
  | 0, _ => C.zero_mul c
  | _ + 1, f => by
    unfold finSum
    rw [C.right_distrib, finSum_mul_right C c (tailFin f)]
    rfl

theorem finSum_sub {R : Type u} (C : CommRingModel R) :
    {w : Nat} → (f g : Fin w → R) →
      finSum C (fun i => ringSub C (f i) (g i)) = ringSub C (finSum C f) (finSum C g)
  | 0, _, _ => by
    unfold finSum ringSub Aurora.Prelude.CommRingModel.ringSub
    rw [C.neg_zero, C.add_zero]
  | _ + 1, f, g => by
    unfold finSum
    have hTail : tailFin (fun i => ringSub C (f i) (g i)) =
        fun j => ringSub C (tailFin f j) (tailFin g j) := rfl
    rw [hTail, finSum_sub C (tailFin f) (tailFin g)]
    unfold ringSub Aurora.Prelude.CommRingModel.ringSub
    rw [neg_add_distrib, C.add_four_interchange]
    rfl

theorem finSum_swap {R : Type u} (C : CommRingModel R) :
    {m n : Nat} → (f : Fin m → Fin n → R) →
      finSum C (fun i => finSum C (fun j => f i j)) =
        finSum C (fun j => finSum C (fun i => f i j))
  | 0, n, _ => by
    change C.zero = finSum C (fun _ : Fin n => C.zero)
    exact (finSum_zero C n).symm
  | m + 1, n, f => by
    change C.add (finSum C (fun j => f ⟨0, Nat.zero_lt_succ m⟩ j))
        (finSum C (fun i' : Fin m => finSum C (fun j => f ⟨i'.val + 1, Nat.succ_lt_succ i'.isLt⟩ j))) =
      finSum C (fun j => C.add (f ⟨0, Nat.zero_lt_succ m⟩ j)
        (finSum C (fun i' : Fin m => f ⟨i'.val + 1, Nat.succ_lt_succ i'.isLt⟩ j)))
    rw [finSum_swap C (fun (i' : Fin m) (j : Fin n) =>
      f ⟨i'.val + 1, Nat.succ_lt_succ i'.isLt⟩ j)]
    exact (finSum_add C (fun j => f ⟨0, Nat.zero_lt_succ m⟩ j)
      (fun j => finSum C (fun i' : Fin m => f ⟨i'.val + 1, Nat.succ_lt_succ i'.isLt⟩ j))).symm

theorem finSum_delta {R : Type u} (C : CommRingModel R) :
    {n : Nat} → (k : Fin n) → (f : Fin n → R) →
      finSum C (fun j : Fin n => if j = k then f j else C.zero) = f k
  | 0, k, _ => Fin.elim0 k
  | n + 1, ⟨0, _⟩, f => by
    unfold finSum headFin tailFin
    have hRest : (fun j : Fin n =>
        if (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩
        then f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ else C.zero) =
      (fun _ : Fin n => C.zero) := by
      funext j
      have hne : (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (n + 1)) ≠ ⟨0, Nat.zero_lt_succ n⟩ := by
        intro h
        have hv : j.val + 1 = 0 := congrArg Fin.val h
        omega
      simp only [hne, ↓reduceIte]
    rw [hRest, finSum_zero C n]
    simp only [↓reduceIte, C.add_zero]
  | n + 1, ⟨k + 1, hk⟩, f => by
    unfold finSum headFin tailFin
    have h0ne : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ ⟨k + 1, hk⟩ := by
      intro h
      have hv : 0 = k + 1 := congrArg Fin.val h
      omega
    simp only [h0ne, ↓reduceIte, C.zero_add]
    have hRest : (fun j : Fin n =>
        if (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (n + 1)) = ⟨k + 1, hk⟩
        then f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ else C.zero) =
      (fun j : Fin n =>
        if j = ⟨k, Nat.lt_of_succ_lt_succ hk⟩
        then f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ else C.zero) := by
      funext j
      by_cases hj : j = ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      · subst hj; simp only [↓reduceIte]
      · have hj' : (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (n + 1)) ≠ ⟨k + 1, hk⟩ := by
          intro h
          apply hj
          exact Fin.ext (Nat.succ.inj (congrArg Fin.val h))
        simp only [hj, hj', ↓reduceIte]
    rw [hRest]
    exact finSum_delta C ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      (fun j : Fin n => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)

/-- Structural maximum over `Fin n → Nat` (`0` for `n = 0`). -/
@[expose] def finMaxNat : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => Nat.max (headFin f) (finMaxNat (tailFin f))

theorem finMaxNat_le_iff {B : Nat} :
    {n : Nat} → (f : Fin n → Nat) → (finMaxNat f ≤ B ↔ ∀ i : Fin n, f i ≤ B)
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => Nat.zero_le B⟩
  | n + 1, f => by
    unfold finMaxNat
    rw [Nat.max_le, finMaxNat_le_iff (tailFin f)]
    constructor
    · intro ⟨h0, htl⟩ ⟨i, hi⟩
      cases i with
      | zero => exact h0
      | succ i' => exact htl ⟨i', Nat.lt_of_succ_lt_succ hi⟩
    · intro hall
      exact ⟨hall ⟨0, Nat.zero_lt_succ n⟩,
        fun j => hall ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩⟩

theorem le_finMaxNat {n : Nat} (f : Fin n → Nat) (i : Fin n) : f i ≤ finMaxNat f :=
  (finMaxNat_le_iff f).mp (Nat.le_refl _) i

/-- Structural sum over `Fin n → Nat`. -/
@[expose] def finSumNat : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => headFin f + finSumNat (tailFin f)

theorem finSumNat_le_mul_bound {B : Nat} :
    {n : Nat} → (f : Fin n → Nat) → (∀ i : Fin n, f i ≤ B) → finSumNat f ≤ n * B
  | 0, _, _ => by simp only [finSumNat, Nat.zero_mul, Nat.le_refl]
  | n + 1, f, h => by
    unfold finSumNat headFin tailFin
    have h0 : f ⟨0, Nat.zero_lt_succ n⟩ ≤ B := h ⟨0, Nat.zero_lt_succ n⟩
    have htl : finSumNat (fun j : Fin n => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) ≤ n * B :=
      finSumNat_le_mul_bound (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
        (fun j => h ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
    rw [Nat.succ_mul, Nat.add_comm (n * B) B]
    exact Nat.add_le_add h0 htl

end Aurora.Proof.LatticeBackends

end
