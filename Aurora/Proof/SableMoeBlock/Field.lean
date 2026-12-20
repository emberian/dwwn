module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.MoeFold

/-! # Centered integer arithmetic for Sable-style projections

The residue map preserves ring operations on *all* integers. The centered
decoder is a left inverse exactly within the signed interval. For a 16-bit
dot product the same bound applies to every partial sum.
-/

public section

namespace Aurora.Proof.SableMoeBlock

open Aurora.Core.Syntax Aurora.Proof.MBP Aurora.Proof.MoeFold

/-- Strict comparison of twice the magnitude admits both endpoints of the
centered interval for the odd modulus. -/
@[expose] def fitsFp61 (z : Int) : Bool :=
  decide (2 * z.natAbs < fp61Mod)

/-- Euclidean reduction also handles negative inputs. -/
@[expose] def toFp61Signed (z : Int) : Fp61 :=
  ⟨(z % fp61Mod).toNat, by
    apply Int.ofNat_lt.mp
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
    exact Int.emod_lt_of_pos z (by decide)⟩

@[expose] def fromFp61Signed (a : Fp61) : Int :=
  let b : Int := ↑(fp61Mod / 2)
  ((a.val : Int) + b) % fp61Mod - b

theorem toFp61Signed_val (z : Int) :
    ((toFp61Signed z).val : Int) = z % fp61Mod :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))

theorem fromFp61Signed_exact {z : Int} (h : 2 * z.natAbs < fp61Mod) :
    fromFp61Signed (toFp61Signed z) = z := by
  unfold fromFp61Signed
  dsimp only
  rw [toFp61Signed_val, Int.emod_add_emod, Int.emod_eq_of_lt, Int.add_sub_cancel]
  all_goals unfold fp61Mod at *; omega

theorem toFp61Signed_inj_of_abs_lt {x y : Int}
    (hx : 2 * x.natAbs < fp61Mod) (hy : 2 * y.natAbs < fp61Mod) :
    toFp61Signed x = toFp61Signed y ↔ x = y := by
  refine ⟨fun h => ?_, congrArg toFp61Signed⟩
  exact (fromFp61Signed_exact hx).symm.trans
    ((congrArg fromFp61Signed h).trans (fromFp61Signed_exact hy))

theorem toFp61Signed_zero : toFp61Signed 0 = Fp61.zero := rfl
theorem toFp61Signed_one : toFp61Signed 1 = Fp61.one := rfl

theorem toFp61Signed_add (a b : Int) :
    toFp61Signed (a + b) = Fp61.add (toFp61Signed a) (toFp61Signed b) := by
  apply ModRing.mk_eq
  apply Int.ofNat_inj.mp
  change ((toFp61Signed (a+b)).val : Int) =
    ↑(((toFp61Signed a).val + (toFp61Signed b).val) % fp61Mod)
  rw [Int.natCast_emod, Int.natCast_add, toFp61Signed_val, toFp61Signed_val,
    toFp61Signed_val, Int.add_emod a b]

theorem toFp61Signed_mul (a b : Int) :
    toFp61Signed (a * b) = Fp61.mul (toFp61Signed a) (toFp61Signed b) := by
  apply ModRing.mk_eq
  apply Int.ofNat_inj.mp
  change ((toFp61Signed (a*b)).val : Int) =
    ↑(((toFp61Signed a).val * (toFp61Signed b).val) % fp61Mod)
  rw [Int.natCast_emod, Int.natCast_mul, toFp61Signed_val, toFp61Signed_val,
    toFp61Signed_val, Int.mul_emod a b]

theorem toFp61Signed_neg (a : Int) :
    toFp61Signed (-a) = Fp61.neg (toFp61Signed a) := by
  apply ModRing.neg_unique
  change Fp61.add (toFp61Signed (-a)) (toFp61Signed a) = Fp61.zero
  rw [← toFp61Signed_add, Int.add_left_neg, toFp61Signed_zero]

/-- A tail-recursive MAC over a statically shaped row. The integer and
field engines use the same loop, avoiding a stack frame per coordinate. -/
@[expose] def rowDot {R : Type} (C : CommRingModel R) {d : Nat} (x w : Fin d → R) : R :=
  Fin.foldl d (fun a i => C.add a (C.mul (x i) (w i))) C.zero

private theorem dot_aux {R : Type} (C : CommRingModel R) {d : Nat} (x w : Fin d → R) (a : R) :
    Fin.foldl d (fun r i => C.add r (C.mul (x i) (w i))) a = C.add a (innerVec C x w) := by
  induction d generalizing a with
  | zero => exact (C.add_zero _).symm
  | succ d ih =>
    rw [Fin.foldl_succ, ih (fun i => x i.succ) (fun i => w i.succ), C.add_assoc]
    rfl

theorem rowDot_innerVec {R : Type} (C : CommRingModel R) {d : Nat} (x w : Fin d → R) :
    rowDot C x w = innerVec C x w := by
  rw [rowDot, dot_aux, C.zero_add]

@[expose] def sableDot {d : Nat} (x w : Fin d → Int) : Int :=
  rowDot intRingModel x w

@[expose] def sableDotFp61 {d : Nat} (x w : Fin d → Int) : Fp61 :=
  rowDot Fp61.ringModel (fun i => toFp61Signed (x i)) (fun i => toFp61Signed (w i))

theorem sableDot_innerVec {d : Nat} (x w : Fin d → Int) :
    sableDot x w = innerVec intRingModel x w :=
  rowDot_innerVec _ x w

theorem toFp61Signed_dot {d : Nat} (x w : Fin d → Int) :
    toFp61Signed (sableDot x w) = sableDotFp61 x w := by
  rw [sableDot_innerVec, sableDotFp61, rowDot_innerVec]
  induction d with
  | zero => rfl
  | succ d ih =>
    change toFp61Signed (x 0 * w 0 + innerVec intRingModel (tailFin x) (tailFin w)) =
      Fp61.add (Fp61.mul (toFp61Signed (x 0)) (toFp61Signed (w 0)))
        (innerVec Fp61.ringModel (fun i => toFp61Signed (tailFin x i))
          (fun i => toFp61Signed (tailFin w i)))
    rw [toFp61Signed_add, toFp61Signed_mul, ih]

theorem sableDot_bound {d u v : Nat} (x w : Fin d → Int)
    (hx : ∀ i, (x i).natAbs ≤ u) (hw : ∀ i, (w i).natAbs ≤ v) :
    (sableDot x w).natAbs ≤ d * (u * v) := by
  rw [sableDot_innerVec]
  induction d with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    change (x 0 * w 0 + innerVec intRingModel (tailFin x) (tailFin w)).natAbs ≤ _
    rw [Nat.succ_mul, Nat.add_comm (d * (u * v)) (u * v)]
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    rw [Int.natAbs_mul]
    exact Nat.add_le_add (Nat.mul_le_mul (hx 0) (hw 0))
      (ih (tailFin x) (tailFin w) (fun i => hx i.succ) (fun i => hw i.succ))

/-- No limb splits even at maximum width, including the signed minimum -32768. -/
theorem toFp61Signed_dot_exact {d : Nat} (x w : Fin d → Int)
    (hd : d ≤ 262144) (hx : ∀ i, (x i).natAbs ≤ 32768)
    (hw : ∀ i, (w i).natAbs ≤ 32768) :
    (sableDot x w).natAbs ≤ 2^48 ∧ fitsFp61 (sableDot x w) = true ∧
      fromFp61Signed (sableDotFp61 x w) = sableDot x w := by
  have hb : (sableDot x w).natAbs ≤ 2^48 :=
    Nat.le_trans (sableDot_bound x w hx hw) (Nat.mul_le_mul_right _ hd)
  have hs : 2 * (sableDot x w).natAbs < fp61Mod :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hb) (by decide)
  rw [← toFp61Signed_dot]
  exact ⟨hb, decide_eq_true hs, fromFp61Signed_exact hs⟩

theorem sableDot_witness :
    let x := fun i : Fin 2 => if i.val = 0 then (-32768 : Int) else 32767
    let w := fun i : Fin 2 => if i.val = 0 then (32767 : Int) else -32768
    sableDot x w = -2147418112 ∧
      fromFp61Signed (sableDotFp61 x w) = -2147418112 ∧
      fitsFp61 (-1143914305352105984) = true ∧
      fitsFp61 1143914305352105985 = false := by
  decide

/-- Cache a shaped vector before reusing its entries across matrix rows. -/
@[expose] def materializeVec {R : Type} {d : Nat} (x : Fin d → R) : Fin d → R :=
  let a := Array.ofFn x
  fun i => a[i.val]'(by rw [Array.size_ofFn]; exact i.isLt)

theorem materializeVec_eq {R : Type} {d : Nat} (x : Fin d → R) : materializeVec x = x := by
  funext i
  simp only [materializeVec, Array.getElem_ofFn]

end Aurora.Proof.SableMoeBlock
