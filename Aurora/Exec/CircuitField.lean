module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.FieldsSoA.GF64AndGF192
public import Aurora.Proof.JaggedRound

/-!
# Cancellation for the concrete cubic tower

In the polynomial basis over the binary subfield, squaring acts on the high
limbs by (b,c) ↦ (c²,b²+c²). Three steps square each limb three times.
Consequently 192 steps are the identity, while 64 steps rule out nonconstant
idempotents. Factoring off two copies of a nonzero element in its Frobenius
period then gives a unit witness without searching the field.
-/

set_option autoImplicit false
public section
namespace Aurora.Exec.Circuit384

open Aurora.Prelude (CommRingModel)
open Aurora.Proof.JaggedRound (Cancel)
open Aurora.Exec.FieldsSoA

namespace Frobenius

variable {R : Type}

@[expose] def iterate (sq : R → R) : Nat → R → R
  | 0, x => x
  | n+1, x => iterate sq n (sq x)

private theorem iterate_fixed (sq : R → R) (n : Nat) (x : R) (h : sq x = x) :
    iterate sq n x = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate, h, ih]

private theorem factor (C : CommRingModel R) (sq : R → R) (square : ∀ x, sq x = C.mul x x)
    (n : Nat) (x : R) : ∃ b, C.mul (C.mul b x) x = iterate sq (n+1) x := by
  induction n generalizing x with
  | zero =>
    refine ⟨C.one, ?_⟩
    rw [C.one_mul, ← square]
    rfl
  | succ n ih =>
    obtain ⟨b,h⟩ := ih (sq x)
    refine ⟨C.mul b (sq x), ?_⟩
    rw [C.mul_assoc (C.mul b (sq x)), ← square, h]
    rfl

/-- A positive Frobenius period and exactly two idempotents suffice for
cancellation. No inverse operation or finite enumeration is required. -/
theorem cancel (C : CommRingModel R) (sq : R → R) (square : ∀ x, sq x = C.mul x x)
    (n : Nat) (period : ∀ x, iterate sq (n+1) x = x)
    (fixed : ∀ x, sq x = x → x = C.zero ∨ x = C.one) : Cancel C := by
  intro a b x nz eq
  obtain ⟨u,h⟩ := factor C sq square n x
  rw [period] at h
  have idem : sq (C.mul u x) = C.mul u x := by
    rw [square, ← C.mul_assoc, C.mul_comm (C.mul u x) u, C.mul_assoc u, h]
  rcases fixed _ idem with z | inv
  · rw [z,C.zero_mul] at h
    exact False.elim (nz h.symm)
  · have hu : C.mul x u = C.one := (C.mul_comm _ _).trans inv
    have e := congrArg (fun y => C.mul y u) eq
    simpa only [C.mul_assoc,hu,C.mul_one] using e

private theorem add_square (x y : UInt64) :
    gf64SqExec (x ^^^ y) = gf64SqExec x ^^^ gf64SqExec y := by
  simp only [gf64SqExec_eq_mul_self]
  let C := gf64RingModel
  have zero (u : UInt64) : C.add u u = C.zero := C.add_left_neg u
  change C.mul (C.add x y) (C.add x y) = C.add (C.mul x x) (C.mul y y)
  rw [C.right_distrib, C.left_distrib, C.left_distrib, C.mul_comm y x, C.add_assoc,
    ← C.add_assoc (C.mul x y), zero, C.zero_add]

private theorem triple (x : GF192Word) :
    gf192SqExec (gf192SqExec (gf192SqExec x)) =
      ⟨gf64SqN 3 x.w0, gf64SqN 3 x.w1, gf64SqN 3 x.w2⟩ := by
  have flip (a b : UInt64) : b ^^^ (a ^^^ b) = a := by
    rw [UInt64.xor_comm a b, ← UInt64.xor_assoc, UInt64.xor_self, UInt64.zero_xor]
  have flip' (a b : UInt64) : (a ^^^ b) ^^^ a = b := by
    rw [UInt64.xor_comm (a ^^^ b) a, ← UInt64.xor_assoc, UInt64.xor_self, UInt64.zero_xor]
  simp only [gf192SqExec, gf64SqN, add_square, flip, flip']

private theorem sub_add (m n : Nat) (x : UInt64) :
    gf64SqN (m+n) x = gf64SqN m (gf64SqN n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, gf64SqN, ih, gf64SqN]

private theorem block (n : Nat) (x : GF192Word) :
    iterate gf192SqExec (3*n) x =
      ⟨gf64SqN (3*n) x.w0, gf64SqN (3*n) x.w1, gf64SqN (3*n) x.w2⟩ := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, iterate, iterate, iterate, triple, ih]
    have step := sub_add (3*n) 3
    exact (congr (congr (congrArg GF192Word.mk (step x.w0)) (step x.w1)) (step x.w2)).symm

private theorem sub_period (x : UInt64) : gf64SqN (3*64) x = x := by
  rw [show 3*64 = 64+64+64 from rfl, sub_add, sub_add, gf64SqN_64, gf64SqN_64, gf64SqN_64]

theorem period (x : GF192Word) : iterate gf192SqExec (3*64) x = x := by
  rw [block,sub_period,sub_period,sub_period]

theorem fixed (x : GF192Word) (h : gf192SqExec x = x) :
    x = gf192Zero ∨ x = gf192One := by
  have cycle := iterate_fixed gf192SqExec (3*21+1) x h
  rw [iterate,block] at cycle
  have hi : gf64SqN 64 x.w2 = x.w1 := congrArg GF192Word.w1 cycle
  rw [gf64SqN_64] at hi
  have v : gf64SqExec x.w1 ^^^ gf64SqExec x.w2 = x.w2 := congrArg GF192Word.w2 h
  rw [← hi, UInt64.xor_self] at v
  have lo := gf64SqExec_fixed x.w0 (congrArg GF192Word.w0 h)
  have e : x = GF192Word.mk x.w0 0 0 := congr (congrArg (GF192Word.mk x.w0)
    (hi.symm.trans v.symm)) v.symm
  exact lo.imp (fun h0 => e.trans (congrArg (fun a => GF192Word.mk a 0 0) h0))
    (fun h1 => e.trans (congrArg (fun a => GF192Word.mk a 0 0) h1))

end Frobenius

/-- The root bounds for the cubic and masked opening apply to the executed
three-limb multiplication over the 64-bit binary subfield. -/
theorem gf192_cancel : Cancel gf192RingModel :=
  Frobenius.cancel gf192RingModel gf192SqExec gf192SqExec_eq_mul_self 191
    Frobenius.period Frobenius.fixed

end Aurora.Exec.Circuit384
end
