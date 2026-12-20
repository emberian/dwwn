module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Tactic.Ring
public import Aurora.Core.Syntax
public import Aurora.Proof.MBP
public import Aurora.Proof.BridgeCut
public import Aurora.Proof.MoeFold

/-!
# `AuroraSoundness.CommRingBridge` — Canonical Executable-to-Mathlib Algebra Bridge

Lifts every zero-Mathlib executable `Aurora.Proof.MBP.CommRingModel R` into a full Mathlib
`CommRing R` (`commRingOfModel`), establishing transparent equational bridges for:

1. Ring primitives (`0`, `1`, `+`, `*`, `-`, subtraction);
2. Ring exponentiation (`Aurora.Proof.BridgeCut.rpow C g n = g ^ n`);
3. Finite sums (`Aurora.Proof.MBP.finSum C f = ∑ i : Fin w, f i` in Mathlib `Finset.univ.sum`)
   and inner products (`Aurora.Proof.MBP.vecDot`, `Aurora.Proof.MoeFold.innerVec`);
4. Concrete Mathlib `CommRing` instances for Aurora's shipped executable rings
   (`GF2_64`, `GF2_192`, `Fp61`, `CycloModQ`) with verified characteristic-2 Frobenius identities.
-/

public section

namespace Aurora.Prelude.CommRingModel

universe u

/-- Canonical subtraction `a - b := a + (-b)` on any zero-Mathlib `CommRingModel R`. -/
@[expose] def sub {R : Type u} (C : CommRingModel R) (a b : R) : R :=
  C.add a (C.neg b)

end Aurora.Prelude.CommRingModel

namespace AuroraSoundness

open Aurora.Proof.MBP
open Aurora.Core.Syntax

universe u

/-! ## 1. Lifting Any Zero-Mathlib `CommRingModel R` to Mathlib `CommRing R` -/

/-- Lift any zero-Mathlib `Aurora.Proof.MBP.CommRingModel R` into a full Mathlib `CommRing R`. -/
@[expose, instance_reducible] def commRingOfModel {R : Type u} (C : CommRingModel R) : CommRing R :=
  letI : Zero R := ⟨C.zero⟩
  letI : One R := ⟨C.one⟩
  letI : Add R := ⟨C.add⟩
  letI : Mul R := ⟨C.mul⟩
  letI : Neg R := ⟨C.neg⟩
  letI : Sub R := ⟨C.sub⟩
  { zero := C.zero
    one := C.one
    add := C.add
    mul := C.mul
    neg := C.neg
    sub := C.sub
    add_assoc := C.add_assoc
    zero_add := C.zero_add
    add_zero := C.add_zero
    add_comm := C.add_comm
    neg_add_cancel := C.add_left_neg
    sub_eq_add_neg := fun _ _ => rfl
    mul_assoc := C.mul_assoc
    one_mul := C.one_mul
    mul_one := C.mul_one
    mul_comm := C.mul_comm
    zero_mul := C.zero_mul
    mul_zero := C.mul_zero
    left_distrib := C.left_distrib
    right_distrib := C.right_distrib
    nsmul := nsmulRec
    zsmul := zsmulRec
    npow := npowRec }

section BridgeLemmas

variable {R : Type u} (C : CommRingModel R)

theorem commRingOfModel_zero :
    let _ : CommRing R := commRingOfModel C
    (0 : R) = C.zero := rfl

theorem commRingOfModel_one :
    let _ : CommRing R := commRingOfModel C
    (1 : R) = C.one := rfl

theorem commRingOfModel_add (a b : R) :
    let _ : CommRing R := commRingOfModel C
    a + b = C.add a b := rfl

theorem commRingOfModel_mul (a b : R) :
    let _ : CommRing R := commRingOfModel C
    a * b = C.mul a b := rfl

theorem commRingOfModel_neg (a : R) :
    let _ : CommRing R := commRingOfModel C
    (-a : R) = C.neg a := rfl

theorem commRingOfModel_sub (a b : R) :
    let _ : CommRing R := commRingOfModel C
    a - b = C.sub a b := rfl

/-- Bridge `Aurora.Proof.MBP.finSum` to Mathlib `∑ i : Fin w, f i`. -/
theorem mbp_finSum_eq_univ_sum :
    let _ : CommRing R := commRingOfModel C
    ∀ {w : Nat} (f : Fin w → R),
      Aurora.Proof.MBP.finSum C f = ∑ i : Fin w, f i := by
  intro _ w
  induction w with
  | zero =>
    intro f
    simp [Aurora.Proof.MBP.finSum, commRingOfModel_zero]
  | succ n ih =>
    intro f
    rw [Fin.sum_univ_succ]
    change C.add (headFin f) (Aurora.Proof.MBP.finSum C (tailFin f)) =
      C.add (f 0) (∑ i : Fin n, f i.succ)
    rw [ih (tailFin f)]
    rfl

/-- Bridge `Aurora.Proof.MBP.vecDot` to Mathlib `∑ i : Fin w, u i * v i`. -/
theorem mbp_vecDot_eq_univ_sum {w : Nat} (u v : Fin w → R) :
    let _ : CommRing R := commRingOfModel C
    Aurora.Proof.MBP.vecDot C u v = ∑ i : Fin w, u i * v i := by
  intro _
  exact mbp_finSum_eq_univ_sum C (fun i => u i * v i)

end BridgeLemmas

section Type0BridgeLemmas

variable {R : Type} (C : CommRingModel R)

/-- Bridge `Aurora.Proof.BridgeCut.rpow C g n` to Mathlib `g ^ n` in `commRingOfModel C`. -/
theorem rpow_eq_pow (g : R) (n : Nat) :
    let _ : CommRing R := commRingOfModel C
    Aurora.Proof.BridgeCut.rpow C g n = g ^ n := by
  intro _
  induction n with
  | zero => rfl
  | succ k ih =>
    change C.mul g (Aurora.Proof.BridgeCut.rpow C g k) = g ^ (k + 1)
    rw [ih, pow_succ, commRingOfModel_mul, C.mul_comm]

/-- Bridge `Aurora.Proof.MoeFold.innerVec` to Mathlib `∑ i : Fin n, u i * v i`. -/
theorem moeFold_innerVec_eq_univ_sum {n : Nat} (u v : Fin n → R) :
    let _ : CommRing R := commRingOfModel C
    Aurora.Proof.MoeFold.innerVec C u v = ∑ i : Fin n, u i * v i := by
  intro _
  exact mbp_finSum_eq_univ_sum C (fun i => u i * v i)

end Type0BridgeLemmas

/-! ## 2. Concrete Mathlib `CommRing` Instances for Aurora Executable Rings -/

/-- Mathlib `CommRing` instance for Aurora's binary field `GF2_64`. -/
@[expose, instance_reducible] def commRingGF2_64 : CommRing GF2_64 :=
  commRingOfModel GF2_64.ringModel

/-- Mathlib `CommRing` instance for Aurora's cubic binary extension `GF2_192`. -/
@[expose, instance_reducible] def commRingGF2_192 : CommRing GF2_192 :=
  commRingOfModel GF2_192.ringModel

/-- Mathlib `CommRing` instance for Aurora's prime field `Fp61`. -/
@[expose, instance_reducible] def commRingFp61 : CommRing Fp61 :=
  commRingOfModel Fp61.ringModel

/-- Mathlib `CommRing` instance for Aurora's cyclotomic lattice ring `CycloModQ`. -/
@[expose, instance_reducible] def commRingCycloModQ : CommRing CycloModQ :=
  commRingOfModel CycloModQ.ringModel

/-- Characteristic-2 Frobenius identity `(a + b)^2 = a^2 + b^2` verified in `commRingGF2_64`
using Mathlib `ring`. -/
theorem gf2_64_frobenius_sq (a b : GF2_64) :
    let _ : CommRing GF2_64 := commRingGF2_64
    (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  intro _
  have h2 : ∀ x : GF2_64, x + x = 0 := GF2_64.char2_add_self
  have hExpand : (a + b) ^ 2 = a ^ 2 + b ^ 2 + (a * b + a * b) := by ring
  rw [hExpand, h2 (a * b), add_zero]

/-- Characteristic-2 Frobenius identity `(a + b)^2 = a^2 + b^2` verified in `commRingGF2_192`
using Mathlib `ring`. -/
theorem gf2_192_frobenius_sq (a b : GF2_192) :
    let _ : CommRing GF2_192 := commRingGF2_192
    (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  intro _
  have h2 : ∀ x : GF2_192, x + x = 0 := GF2_192.char2_add_self
  have hExpand : (a + b) ^ 2 = a ^ 2 + b ^ 2 + (a * b + a * b) := by ring
  rw [hExpand, h2 (a * b), add_zero]

/-- `rpow` matches Mathlib `^` concretely in `GF2_192` (`commRingGF2_192`). -/
theorem gf2_192_rpow_eq_pow (g : GF2_192) (n : Nat) :
    let _ : CommRing GF2_192 := commRingGF2_192
    Aurora.Proof.BridgeCut.rpow GF2_192.ringModel g n = g ^ n :=
  rpow_eq_pow GF2_192.ringModel g n

/-- `finSum` matches Mathlib `Finset.univ.sum` concretely in `GF2_64` (`commRingGF2_64`). -/
theorem gf2_64_finSum_eq_univ_sum {w : Nat} (f : Fin w → GF2_64) :
    let _ : CommRing GF2_64 := commRingGF2_64
    Aurora.Proof.MBP.finSum GF2_64.ringModel f = ∑ i : Fin w, f i :=
  mbp_finSum_eq_univ_sum GF2_64.ringModel f

end AuroraSoundness
