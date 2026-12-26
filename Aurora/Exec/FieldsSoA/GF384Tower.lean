module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/

public import Aurora.Exec.CircuitField
public import Aurora.Exec.FieldsSoA.GF256Tower

/-!
# A quadratic extension of the cubic binary field

Write β = X^63 in the 64-bit subfield and use U² = U + β.
The relative degree of the cubic field is odd, so the absolute trace of
β is still one. We evaluate the trace on one limb and derive the action
of 192 squarings on every element. The field carrier is independent of
the digest representation used by the opening protocol.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

public section
namespace Aurora.Exec.FieldsSoA

open Aurora.Prelude (CommRingModel)
open Aurora.Core.Syntax (GF2_64)
open Aurora.Exec.Circuit384.Frobenius (iterate)
open Aurora.Proof.JaggedRound (Cancel)

/-- The coefficients of 1 and U in the quadratic extension. -/
structure GF384 where
  lo : GF192Word
  hi : GF192Word
  deriving DecidableEq, Repr, Inhabited

local infixl:65 " +ₖ " => gf192RingModel.add
local infixl:70 " *ₖ " => gf192RingModel.mul

@[inline, expose] def gf384Zero : GF384 := ⟨gf192RingModel.zero, gf192RingModel.zero⟩
@[inline, expose] def gf384One  : GF384 := ⟨gf192RingModel.one, gf192RingModel.zero⟩

@[inline, expose] def gf384AddExec (a b : GF384) : GF384 :=
  ⟨a.lo +ₖ b.lo, a.hi +ₖ b.hi⟩

/-- Multiplication by β costs three applications of the subfield shift map. -/
@[inline, expose] def gf192MulBeta (a : GF192Word) : GF192Word :=
  ⟨mulX63Exec a.w0, mulX63Exec a.w1, mulX63Exec a.w2⟩

/-- Three cubic-field multiplications. The high coefficient includes a.hi * b.hi. -/
@[inline, expose] def gf384MulExec (a b : GF384) : GF384 :=
  let p := a.lo *ₖ b.lo
  let q := a.hi *ₖ b.hi
  let r := (a.lo +ₖ a.hi) *ₖ (b.lo +ₖ b.hi)
  ⟨p +ₖ gf192MulBeta q, r +ₖ p⟩

@[inline, expose] def gf384SqExec (a : GF384) : GF384 :=
  let h := gf192SqExec a.hi
  ⟨gf192SqExec a.lo +ₖ gf192MulBeta h, h⟩

private local instance : Std.Associative gf192RingModel.add := ⟨gf192RingModel.add_assoc⟩
private local instance : Std.Commutative gf192RingModel.add := ⟨gf192RingModel.add_comm⟩
private local instance : Std.Associative gf192RingModel.mul := ⟨gf192RingModel.mul_assoc⟩
private local instance : Std.Commutative gf192RingModel.mul := ⟨gf192RingModel.mul_comm⟩

theorem GF384.ext {x y : GF384} (h : x.lo = y.lo) (g : x.hi = y.hi) : x = y := by
  cases x; cases y; cases h; cases g; rfl

private theorem charTwo (x : GF192Word) : x +ₖ x = gf192RingModel.zero :=
  gf192RingModel.add_left_neg x

private def lift64 (w : UInt64) : GF192Word := ⟨w, 0, 0⟩

private theorem beta_spec (a : GF192Word) : gf192MulBeta a = lift64 asBeta64 *ₖ a := by
  have scale (w : UInt64) : mulX63Exec w = gf64MulExec asBeta64 w := by
    apply UInt64.toBitVec_inj.mp
    exact congrArg GF2_64.val ((mulX63Exec_eq_syntax w).trans (gf64MulExec_eq_syntax asBeta64 w))
  have scaled : gf192MulBeta a = gf192ScaleGF64Exec asBeta64 a := by
    simp only [gf192MulBeta, gf192ScaleGF64Exec, scale]
  rw [scaled]
  apply gf192_eq_of_toSyntax
  change toSyntaxGF192 _ = toSyntaxGF192 (gf192MulExec (lift64 asBeta64) a)
  rw [gf192ScaleGF64Exec_eq_syntax, gf192MulExec_eq_syntax] <;> rfl

private theorem lowProd (a b : GF384) :
    (gf384MulExec a b).lo = a.lo *ₖ b.lo +ₖ lift64 asBeta64 *ₖ (a.hi *ₖ b.hi) :=
  congrArg (fun t => a.lo *ₖ b.lo +ₖ t) (beta_spec (a.hi *ₖ b.hi))

private theorem highProd (a b : GF384) :
    (gf384MulExec a b).hi = a.lo *ₖ b.hi +ₖ a.hi *ₖ b.lo +ₖ a.hi *ₖ b.hi := by
  change (a.lo +ₖ a.hi) *ₖ (b.lo +ₖ b.hi) +ₖ a.lo *ₖ b.lo = _
  calc
    (a.lo +ₖ a.hi) *ₖ (b.lo +ₖ b.hi) +ₖ a.lo *ₖ b.lo =
      (a.lo *ₖ b.hi +ₖ a.hi *ₖ b.lo +ₖ a.hi *ₖ b.hi) +ₖ
      (a.lo *ₖ b.lo +ₖ a.lo *ₖ b.lo) := by
        simp only [gf192RingModel.left_distrib, gf192RingModel.right_distrib]
        ac_rfl
    _ = a.lo *ₖ b.hi +ₖ a.hi *ₖ b.lo +ₖ a.hi *ₖ b.hi := by
      rw [charTwo, gf192RingModel.add_zero]

/-- Ring operations on the six-limb carrier, with the optimized product. -/
@[expose] def gf384RingModel : CommRingModel GF384 where
  zero := gf384Zero
  one := gf384One
  add := gf384AddExec
  mul := gf384MulExec
  neg := id
  add_assoc := fun a b c => GF384.ext (gf192RingModel.add_assoc a.lo b.lo c.lo)
    (gf192RingModel.add_assoc a.hi b.hi c.hi)
  add_comm := fun a b => GF384.ext (gf192RingModel.add_comm a.lo b.lo)
    (gf192RingModel.add_comm a.hi b.hi)
  zero_add := fun a => GF384.ext (gf192RingModel.zero_add a.lo) (gf192RingModel.zero_add a.hi)
  add_zero := fun a => GF384.ext (gf192RingModel.add_zero a.lo) (gf192RingModel.add_zero a.hi)
  add_left_neg := fun a => by exact GF384.ext (charTwo a.lo) (charTwo a.hi)
  mul_assoc := fun a b c => by
    apply GF384.ext <;>
      simp only [lowProd, highProd, gf192RingModel.left_distrib, gf192RingModel.right_distrib] <;>
      ac_rfl
  mul_comm := fun a b => by
    apply GF384.ext <;> simp only [lowProd, highProd] <;> ac_rfl
  one_mul := fun a => by
    apply GF384.ext <;> simp only [lowProd, highProd, gf384One, gf192RingModel.one_mul,
      gf192RingModel.zero_mul, gf192RingModel.mul_zero, gf192RingModel.add_zero]
  mul_one := fun a => by
    apply GF384.ext <;> simp only [lowProd, highProd, gf384One, gf192RingModel.mul_one,
      gf192RingModel.mul_zero, gf192RingModel.zero_add, gf192RingModel.add_zero]
  zero_mul := fun a => by
    apply GF384.ext <;> simp only [lowProd, highProd, gf384Zero, gf192RingModel.zero_mul,
      gf192RingModel.mul_zero, gf192RingModel.add_zero]
  mul_zero := fun a => by
    apply GF384.ext <;> simp only [lowProd, highProd, gf384Zero, gf192RingModel.mul_zero,
      gf192RingModel.add_zero]
  left_distrib := fun a b c => by
    apply GF384.ext <;>
      simp only [lowProd, highProd, gf384AddExec, gf192RingModel.left_distrib] <;>
      ac_rfl
  right_distrib := fun a b c => by
    apply GF384.ext <;>
      simp only [lowProd, highProd, gf384AddExec, gf192RingModel.right_distrib,
        gf192RingModel.left_distrib] <;>
      ac_rfl

private theorem sq192 (x : GF192Word) : gf192SqExec x = x *ₖ x :=
  gf192SqExec_eq_mul_self x

theorem gf384SqExec_eq_mul_self (a : GF384) : gf384SqExec a = gf384MulExec a a := by
  apply GF384.ext
  · simp only [gf384SqExec, lowProd, beta_spec, sq192]
  · rw [highProd, gf192RingModel.mul_comm a.hi a.lo, charTwo, gf192RingModel.zero_add]
    exact sq192 a.hi

private theorem square_add192 (x y : GF192Word) :
    gf192SqExec (x +ₖ y) = gf192SqExec x +ₖ gf192SqExec y := by
  simp only [sq192]
  rw [gf192RingModel.right_distrib, gf192RingModel.left_distrib, gf192RingModel.left_distrib,
    gf192RingModel.mul_comm y x, gf192RingModel.add_assoc,
    ← gf192RingModel.add_assoc (x *ₖ y), charTwo, gf192RingModel.zero_add]

private theorem square_mul192 (x y : GF192Word) :
    gf192SqExec (x *ₖ y) = gf192SqExec x *ₖ gf192SqExec y := by
  simp only [sq192]
  exact gf192RingModel.mul_four_interchange x y x y

private theorem square_lift (x : UInt64) :
    gf192SqExec (lift64 x) = lift64 (gf64SqExec x) := by
  have hz : gf64SqExec 0 = 0 := by decide +kernel
  simp only [gf192SqExec, lift64, hz, UInt64.xor_self]

private theorem step_iter {A : Type} (f : A → A) (n : Nat) (x : A) :
    iterate f (n+1) x = f (iterate f n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (f x)

private theorem add_iter {A : Type} (f : A → A) (m n : Nat) (x : A) :
    iterate f (m+n) x = iterate f m (iterate f n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (f x)

private def theta (n : Nat) : UInt64 :=
  iterate (fun w => gf64SqExec w ^^^ asBeta64) n 0

private theorem theta_step (n : Nat) :
    lift64 (theta (n+1)) = lift64 (gf64SqExec (theta n)) +ₖ lift64 asBeta64 := by
  unfold theta
  rw [step_iter]
  simp only [lift64, gf192RingModel, gf192AddExec, UInt64.xor_self]

set_option maxHeartbeats 1000000 in
private theorem theta_trace : theta 192 = 1 := by decide +kernel

/-- After n squarings the coefficient of U has simply been squared n
times. Only the constant coefficient picks up the partial trace. -/
private theorem action (n : Nat) (a : GF384) :
    iterate gf384SqExec n a =
      ⟨iterate gf192SqExec n a.lo +ₖ lift64 (theta n) *ₖ iterate gf192SqExec n a.hi,
       iterate gf192SqExec n a.hi⟩ := by
  induction n with
  | zero =>
    change a = ⟨a.lo +ₖ gf192RingModel.zero *ₖ a.hi, a.hi⟩
    rw [gf192RingModel.zero_mul, gf192RingModel.add_zero]
  | succ n ih =>
    rw [step_iter gf384SqExec, ih, step_iter gf192SqExec n a.lo, step_iter gf192SqExec n a.hi]
    simp only [gf384SqExec, square_add192, square_mul192, square_lift, beta_spec,
      theta_step, gf192RingModel.right_distrib, gf192RingModel.add_assoc]

private theorem conjugate (a : GF384) :
    iterate gf384SqExec 192 a = ⟨a.lo +ₖ a.hi, a.hi⟩ := by
  have p (x : GF192Word) : iterate gf192SqExec 192 x = x :=
    Aurora.Exec.Circuit384.Frobenius.period x
  rw [action, theta_trace, p, p, show lift64 1 = gf192RingModel.one from rfl,
    gf192RingModel.one_mul]

private theorem period384 (a : GF384) : iterate gf384SqExec 384 a = a := by
  rw [show (384 : Nat) = 192 + 192 from rfl, add_iter, conjugate, conjugate]
  simp only [gf192RingModel.add_assoc, charTwo, gf192RingModel.add_zero]

private theorem fixed384 (a : GF384) (h : gf384SqExec a = a) :
    a = gf384Zero ∨ a = gf384One := by
  have fix (n : Nat) : iterate gf384SqExec n a = a := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate, h, ih]
  have lo : a.lo +ₖ a.hi = a.lo := congrArg GF384.lo ((conjugate a).symm.trans (fix 192))
  have hi : a.hi = gf192RingModel.zero := by
    have e := congrArg (fun t => a.lo +ₖ t) lo
    simpa only [← gf192RingModel.add_assoc, charTwo, gf192RingModel.zero_add] using e
  have base : gf192SqExec a.lo = a.lo := by
    have e : gf192SqExec a.lo +ₖ gf192MulBeta (gf192SqExec a.hi) = a.lo :=
      congrArg GF384.lo h
    rwa [hi, beta_spec, sq192 gf192RingModel.zero, gf192RingModel.zero_mul,
      gf192RingModel.mul_zero, gf192RingModel.add_zero] at e
  rcases Aurora.Exec.Circuit384.Frobenius.fixed a.lo base with z | o
  · exact Or.inl (GF384.ext z hi)
  · exact Or.inr (GF384.ext o hi)

theorem gf384_cancel : Cancel gf384RingModel :=
  Aurora.Exec.Circuit384.Frobenius.cancel gf384RingModel gf384SqExec
    gf384SqExec_eq_mul_self 383 period384 fixed384

end Aurora.Exec.FieldsSoA
end
