module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/
public import Aurora.Exec.Clmul64
public import Aurora.Exec.FieldsSoA.Binary64

/-!
# The concrete inverse certificate and cubic extension

The native carryless product, spread-and-reduce square and addition chain
compute exactly the operations certified by the constructive Binary64 model.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

public section
namespace Aurora.Exec.FieldsSoA
open Aurora.Core.Syntax

namespace Binary64

/-- The constructive recurrence is the polynomial-basis computation used
by the syntax evaluator. The bridge is the only place requiring native
word bit operators, and it is independent of the generator certificate. -/
private theorem bit_spec (x : UInt64) (i : Nat) : bit x i = x.toBitVec.getLsbD i :=
  Nat.testBit_eq_decide_div_mod_eq.symm

private theorem low_spec (x : UInt64) : (low x).toBitVec = x.toBitVec >>> 1 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact low_toNat x

private theorem dbl_spec (x : UInt64) : (dbl x).toBitVec = x.toBitVec <<< 1 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  change (dbl x).toNat = x.toNat * 2 % 2^64
  rw [dbl, UInt64.toNat_ofNat', Nat.mul_comm]

private theorem mulX_spec (x : UInt64) : (mulX x).toBitVec = GF2_64.mulX x.toBitVec := by
  rw [mulX, GF2_64.mulX, BitVec.msb_eq_getLsbD_last, bit_spec]
  rw [show 64-1 = 63 from rfl]
  split
  · rw [Aurora.Prelude.boundedXor64_eq_native, UInt64.toBitVec_xor, dbl_spec]; rfl
  · exact dbl_spec x

private theorem aux_spec (n : Nat) (x y : UInt64) :
    (aux n x y).toBitVec = GF2_64.mulAux n x.toBitVec y.toBitVec := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [aux, GF2_64.mulAux, ← aux_mulX, bit_spec, ← low_spec, ← mulX_spec]
    split
    · rw [Aurora.Prelude.boundedXor64_eq_native, UInt64.toBitVec_xor, ih]
    · exact ih _ _

theorem mul_native (x y : UInt64) : mul x y = gf64MulExec x y := by
  apply UInt64.toBitVec_inj.mp
  exact (aux_spec 64 x y).trans (congrArg GF2_64.val (gf64MulExec_eq_syntax x y))

theorem square_native : square = gf64SqExec := by
  funext x
  rw [square_eq, mul_native, gf64SqExec_eq_mul_self]

theorem squares_native : GF64Inverse.squares square = gf64SqN := by
  rw [square_native]
  funext k x
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [gf64SqN, GF64Inverse.squares, ih]

theorem inverse_native : inverse = gf64InvExec := by
  funext x
  rw [inverse, squares_native, square_native, funext (fun a => funext (mul_native a))]
  rfl

end Binary64

/-- Copy the laws while giving compiled code direct access to the native
operations. Substitution occurs in proof fields only, so the projections
on the resulting model reduce without any casts. -/
@[inline, expose] def withNativeOps {R : Type} (C : Aurora.Prelude.CommRingModel R)
    (add mul : R → R → R) (ha : C.add = add) (hm : C.mul = mul) :
    Aurora.Prelude.CommRingModel R where
  zero := C.zero
  one := C.one
  add := add
  mul := mul
  neg := C.neg
  add_assoc := by subst add; exact C.add_assoc
  add_comm := by subst add; exact C.add_comm
  zero_add := by subst add; exact C.zero_add
  add_zero := by subst add; exact C.add_zero
  add_left_neg := by subst add; exact C.add_left_neg
  mul_assoc := by subst mul; exact C.mul_assoc
  mul_comm := by subst mul; exact C.mul_comm
  one_mul := by subst mul; exact C.one_mul
  mul_one := by subst mul; exact C.mul_one
  zero_mul := by subst mul; exact C.zero_mul
  mul_zero := by subst mul; exact C.mul_zero
  left_distrib := by subst add mul; exact C.left_distrib
  right_distrib := by subst add mul; exact C.right_distrib

@[expose] def gf64RingModel : Aurora.Prelude.CommRingModel UInt64 :=
  withNativeOps Binary64.ring (· ^^^ ·) gf64MulExec
    (funext fun x => funext (Aurora.Prelude.boundedXor64_eq_native x))
    (funext fun x => funext (Binary64.mul_native x))

theorem gf64RingModel_eq : gf64RingModel = Binary64.ring := by
  have same {R : Type} (C : Aurora.Prelude.CommRingModel R)
      (add mul : R → R → R) (ha : C.add = add) (hm : C.mul = mul) :
      withNativeOps C add mul ha hm = C := by
    subst add mul
    rfl
  apply same

theorem gf64SqN_64 (x : UInt64) : gf64SqN 64 x = x := by
  rw [← Binary64.squares_native]
  exact Binary64.period x

theorem gf64SqExec_fixed (x : UInt64) (hx : gf64SqExec x = x) : x = 0 ∨ x = 1 :=
  Binary64.fixed x (by rw [Binary64.square_native]; exact hx)

/-- Every nonzero word has a multiplicative inverse given by the fast
Itoh–Tsujii chain. No assumption about the quotient being a field is needed. -/
theorem gf64MulExec_inv_right (a : UInt64) (ha : a ≠ 0) :
    gf64MulExec a (gf64InvExec a) = 1 := by
  rw [← Binary64.mul_native, ← Binary64.inverse_native]
  exact Binary64.mul_inverse a ha

theorem gf64InvExec_zero : gf64InvExec 0 = 0 := gf64InvExec_witness.2.2

open Aurora.Proof.MBP

private local instance : Std.Associative GF2_64.add := ⟨GF2_64.add_assoc⟩
private local instance : Std.Commutative GF2_64.add := ⟨GF2_64.add_comm⟩
private local instance : Std.Associative GF2_64.mul := ⟨GF2_64.mul_assoc⟩
private local instance : Std.Commutative GF2_64.mul := ⟨GF2_64.mul_comm⟩

/-! ## Packed `GF192Word` ($\mathbb{F}_{2^{192}} = \mathbb{F}_{2^{64}}[Z]/(Z^3 + Z + 1)$) -/

/-- Packed 3-limb unboxed $\mathbb{F}_{2^{192}}$ element ($w_0 + w_1 Z + w_2 Z^2$). -/
structure GF192Word where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- Convert `GF192Word` to `Aurora.Core.Syntax.GF2_192`. -/
@[inline, expose] def toSyntaxGF192 (a : GF192Word) : GF2_192 :=
  ⟨⟨a.w0.toBitVec⟩, ⟨a.w1.toBitVec⟩, ⟨a.w2.toBitVec⟩⟩

/-- Convert `Aurora.Core.Syntax.GF2_192` to packed `GF192Word`. -/
@[inline, expose] def ofSyntaxGF192 (a : GF2_192) : GF192Word :=
  ⟨UInt64.ofBitVec a.c0.val, UInt64.ofBitVec a.c1.val, UInt64.ofBitVec a.c2.val⟩

theorem toSyntaxGF192_ofSyntaxGF192 (a : GF2_192) :
    toSyntaxGF192 (ofSyntaxGF192 a) = a := by
  rcases a with ⟨⟨c0⟩, ⟨c1⟩, ⟨c2⟩⟩
  simp [toSyntaxGF192, ofSyntaxGF192]

theorem ofSyntaxGF192_toSyntaxGF192 (a : GF192Word) :
    ofSyntaxGF192 (toSyntaxGF192 a) = a := by
  rcases a with ⟨w0, w1, w2⟩
  simp [toSyntaxGF192, ofSyntaxGF192]

@[inline, expose] def gf192Zero : GF192Word := ⟨0, 0, 0⟩
@[inline, expose] def gf192One  : GF192Word := ⟨1, 0, 0⟩

@[inline, expose] def gf192AddExec (a b : GF192Word) : GF192Word :=
  ⟨a.w0 ^^^ b.w0, a.w1 ^^^ b.w1, a.w2 ^^^ b.w2⟩

/-- Fuse the reduction into the return of clmul64Loop so the Horner loop
never constructs a pair of product halves. Only the public abscissa
controls the number of iterations. -/
@[expose] def reducedProductLoop (publicPoint : Bool) : Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, _, _, _, l, h => reduce128_0x1b l h
  | k+1, a, b, c, l, h =>
    if publicPoint && a == 0 then reduce128_0x1b l h else
    let bit := (a &&& 1) != 0
    reducedProductLoop publicPoint k (a >>> 1) (b <<< 1) ((c <<< 1) ^^^ (b >>> 63))
      (if bit then l ^^^ b else l) (if bit then h ^^^ c else h)

private theorem emptyProduct (n : Nat) (b c l h : UInt64) :
    clmul64Loop n 0 b c l h = (l,h) := by
  induction n generalizing b c with
  | zero => rfl
  | succ n ih => exact ih (b <<< 1) ((c <<< 1) ^^^ (b >>> 63))

theorem reducedProductLoop_correct (publicPoint : Bool) (n : Nat) (a b c l h : UInt64) :
    reducedProductLoop publicPoint n a b c l h = reduce128_0x1b
      (clmul64Loop n a b c l h).1 (clmul64Loop n a b c l h).2 := by
  induction n generalizing a b c l h with
  | zero => rfl
  | succ n ih =>
    rw [reducedProductLoop]
    split
    · rename_i he
      rw [beq_iff_eq.mp (Bool.and_eq_true_iff.mp he).2, emptyProduct]
    · rw [clmul64Loop]
      exact ih _ _ _ _ _

/-- Reduce each Karatsuba term inside its scalar worker. This trades
three extra reductions for avoiding the six heap pairs in the wide product. -/
@[inline, expose] def gf192MulExec (a b : GF192Word) : GF192Word :=
  let p0  := reducedProductLoop false 64 a.w0 b.w0 0 0 0
  let p1  := reducedProductLoop false 64 a.w1 b.w1 0 0 0
  let p2  := reducedProductLoop false 64 a.w2 b.w2 0 0 0
  let p01 := reducedProductLoop false 64 (a.w0 ^^^ a.w1) (b.w0 ^^^ b.w1) 0 0 0
  let p02 := reducedProductLoop false 64 (a.w0 ^^^ a.w2) (b.w0 ^^^ b.w2) 0 0 0
  let p12 := reducedProductLoop false 64 (a.w1 ^^^ a.w2) (b.w1 ^^^ b.w2) 0 0 0
  ⟨p0 ^^^ p12 ^^^ p1 ^^^ p2, p01 ^^^ p0 ^^^ p12, p02 ^^^ p0 ^^^ p1⟩

/-- Fast 3-squaring Frobenius square in $\mathbb{F}_{2^{192}}$ ($Z^4 = Z^2 + Z$). -/
@[inline, expose] def gf192SqExec (a : GF192Word) : GF192Word :=
  let s0 := gf64SqExec a.w0
  let s1 := gf64SqExec a.w1
  let s2 := gf64SqExec a.w2
  ⟨s0, s2, s1 ^^^ s2⟩

/-- Scalar multiplication of a `GF192Word` by a subfield element `s ∈ GF(2^64)` (3 `clmul64`s). -/
@[inline, expose] def gf192ScaleGF64Exec (s : UInt64) (a : GF192Word) : GF192Word :=
  ⟨gf64MulExec s a.w0, gf64MulExec s a.w1, gf64MulExec s a.w2⟩

theorem gf192AddExec_eq_syntax (a b : GF192Word) :
    toSyntaxGF192 (gf192AddExec a b) = GF2_192.add (toSyntaxGF192 a) (toSyntaxGF192 b) := by
  rcases a with ⟨a0, a1, a2⟩
  rcases b with ⟨b0, b1, b2⟩
  simp [toSyntaxGF192, gf192AddExec, GF2_192.add, GF2_64.add]

/-- **Exact 6-`clmul64` Karatsuba Refinement (`gf192MulExec_eq_syntax`):**
Six-product `gf192MulExec` equals `Aurora.Core.Syntax.GF2_192.mul` identically. -/
theorem gf192MulExec_eq_syntax (a b : GF192Word) :
    toSyntaxGF192 (gf192MulExec a b) = GF2_192.mul (toSyntaxGF192 a) (toSyntaxGF192 b) := by
  rcases a with ⟨a0, a1, a2⟩
  rcases b with ⟨b0, b1, b2⟩
  unfold gf192MulExec toSyntaxGF192 GF2_192.mul
  dsimp only
  simp only [reducedProductLoop_correct]
  have hRed : ∀ x y : UInt64,
      (⟨(reduce128_0x1b (clmul64 x y).1 (clmul64 x y).2).toBitVec⟩ : GF2_64) =
        GF2_64.mul ⟨x.toBitVec⟩ ⟨y.toBitVec⟩ := fun x y => (gf64MulExec_eq_syntax x y).symm
  have hAddLift : ∀ x y : UInt64,
      (⟨(x ^^^ y).toBitVec⟩ : GF2_64) = GF2_64.add ⟨x.toBitVec⟩ ⟨y.toBitVec⟩ := by
    intro x y; simp [GF2_64.add]
  change GF2_192.mk
      (GF2_64.add (GF2_64.add (GF2_64.add
        ⟨(reduce128_0x1b (clmul64 a0 b0).1 (clmul64 a0 b0).2).toBitVec⟩
        ⟨(reduce128_0x1b (clmul64 (a1 ^^^ a2) (b1 ^^^ b2)).1 (clmul64 (a1 ^^^ a2) (b1 ^^^ b2)).2).toBitVec⟩)
        ⟨(reduce128_0x1b (clmul64 a1 b1).1 (clmul64 a1 b1).2).toBitVec⟩)
        ⟨(reduce128_0x1b (clmul64 a2 b2).1 (clmul64 a2 b2).2).toBitVec⟩)
      (GF2_64.add (GF2_64.add
        ⟨(reduce128_0x1b (clmul64 (a0 ^^^ a1) (b0 ^^^ b1)).1 (clmul64 (a0 ^^^ a1) (b0 ^^^ b1)).2).toBitVec⟩
        ⟨(reduce128_0x1b (clmul64 a0 b0).1 (clmul64 a0 b0).2).toBitVec⟩)
        ⟨(reduce128_0x1b (clmul64 (a1 ^^^ a2) (b1 ^^^ b2)).1 (clmul64 (a1 ^^^ a2) (b1 ^^^ b2)).2).toBitVec⟩)
      (GF2_64.add (GF2_64.add
        ⟨(reduce128_0x1b (clmul64 (a0 ^^^ a2) (b0 ^^^ b2)).1 (clmul64 (a0 ^^^ a2) (b0 ^^^ b2)).2).toBitVec⟩
        ⟨(reduce128_0x1b (clmul64 a0 b0).1 (clmul64 a0 b0).2).toBitVec⟩)
        ⟨(reduce128_0x1b (clmul64 a1 b1).1 (clmul64 a1 b1).2).toBitVec⟩) = _
  simp only [hRed, hAddLift, GF2_64.right_distrib]
  simp only [GF2_64.left_distrib]
  let m00 := GF2_64.mul ⟨a0.toBitVec⟩ ⟨b0.toBitVec⟩
  let m01 := GF2_64.mul ⟨a0.toBitVec⟩ ⟨b1.toBitVec⟩
  let m02 := GF2_64.mul ⟨a0.toBitVec⟩ ⟨b2.toBitVec⟩
  let m10 := GF2_64.mul ⟨a1.toBitVec⟩ ⟨b0.toBitVec⟩
  let m11 := GF2_64.mul ⟨a1.toBitVec⟩ ⟨b1.toBitVec⟩
  let m12 := GF2_64.mul ⟨a1.toBitVec⟩ ⟨b2.toBitVec⟩
  let m20 := GF2_64.mul ⟨a2.toBitVec⟩ ⟨b0.toBitVec⟩
  let m21 := GF2_64.mul ⟨a2.toBitVec⟩ ⟨b1.toBitVec⟩
  let m22 := GF2_64.mul ⟨a2.toBitVec⟩ ⟨b2.toBitVec⟩
  congr 1
  · calc GF2_64.add (GF2_64.add (GF2_64.add m00
            (GF2_64.add (GF2_64.add m11 m12) (GF2_64.add m21 m22))) m11) m22
        = GF2_64.add (GF2_64.add (GF2_64.add (GF2_64.add m00 m12) m21)
            (GF2_64.add m11 m11)) (GF2_64.add m22 m22) := by ac_rfl
      _ = GF2_64.add (GF2_64.add m00 m12) m21 := by
            rw [GF2_64.char2_add_self, GF2_64.char2_add_self, GF2_64.add_zero, GF2_64.add_zero]
  · have hP01 : GF2_64.add (GF2_64.add (GF2_64.add m00 m01) (GF2_64.add m10 m11)) m00 =
        GF2_64.add (GF2_64.add m01 m10) m11 := by
      calc GF2_64.add (GF2_64.add (GF2_64.add m00 m01) (GF2_64.add m10 m11)) m00
          = GF2_64.add (GF2_64.add (GF2_64.add m01 m10) m11) (GF2_64.add m00 m00) := by ac_rfl
        _ = GF2_64.add (GF2_64.add m01 m10) m11 := by rw [GF2_64.char2_add_self, GF2_64.add_zero]
    rw [hP01]
    calc GF2_64.add (GF2_64.add (GF2_64.add m01 m10) m11)
            (GF2_64.add (GF2_64.add m11 m12) (GF2_64.add m21 m22))
        = GF2_64.add (GF2_64.add (GF2_64.add (GF2_64.add m01 m10) m12) (GF2_64.add m21 m22))
            (GF2_64.add m11 m11) := by ac_rfl
      _ = GF2_64.add (GF2_64.add (GF2_64.add (GF2_64.add m01 m10) m12) m21) m22 := by
            rw [GF2_64.char2_add_self, GF2_64.add_zero]; ac_rfl
  · calc GF2_64.add (GF2_64.add
            (GF2_64.add (GF2_64.add m00 m02) (GF2_64.add m20 m22)) m00) m11
        = GF2_64.add (GF2_64.add (GF2_64.add (GF2_64.add m02 m11) m20) m22)
            (GF2_64.add m00 m00) := by ac_rfl
      _ = GF2_64.add (GF2_64.add (GF2_64.add m02 m11) m20) m22 := by
            rw [GF2_64.char2_add_self, GF2_64.add_zero]

theorem gf192SqExec_eq_mul_self (a : GF192Word) :
    gf192SqExec a = gf192MulExec a a := by
  rw [← ofSyntaxGF192_toSyntaxGF192 (gf192SqExec a),
      ← ofSyntaxGF192_toSyntaxGF192 (gf192MulExec a a)]
  congr 1
  rw [gf192MulExec_eq_syntax]
  rcases a with ⟨a0, a1, a2⟩
  unfold gf192SqExec toSyntaxGF192 GF2_192.mul
  dsimp only
  simp only [gf64SqExec_eq_mul_self]
  have hM : ∀ x y : UInt64,
      (⟨(gf64MulExec x y).toBitVec⟩ : GF2_64) = GF2_64.mul ⟨x.toBitVec⟩ ⟨y.toBitVec⟩ :=
    fun x y => (gf64MulExec_eq_syntax x y).symm
  have hAdd : ∀ x y : UInt64,
      (⟨(x ^^^ y).toBitVec⟩ : GF2_64) = GF2_64.add ⟨x.toBitVec⟩ ⟨y.toBitVec⟩ := by
    intro x y; simp [GF2_64.add]
  rw [hAdd, hM, hM, hM]
  let p00 := GF2_64.mul ⟨a0.toBitVec⟩ ⟨a0.toBitVec⟩
  let p01 := GF2_64.mul ⟨a0.toBitVec⟩ ⟨a1.toBitVec⟩
  let p02 := GF2_64.mul ⟨a0.toBitVec⟩ ⟨a2.toBitVec⟩
  let p11 := GF2_64.mul ⟨a1.toBitVec⟩ ⟨a1.toBitVec⟩
  let p12 := GF2_64.mul ⟨a1.toBitVec⟩ ⟨a2.toBitVec⟩
  let p22 := GF2_64.mul ⟨a2.toBitVec⟩ ⟨a2.toBitVec⟩
  have h10 : GF2_64.mul ⟨a1.toBitVec⟩ ⟨a0.toBitVec⟩ = p01 := GF2_64.mul_comm _ _
  have h20 : GF2_64.mul ⟨a2.toBitVec⟩ ⟨a0.toBitVec⟩ = p02 := GF2_64.mul_comm _ _
  have h21 : GF2_64.mul ⟨a2.toBitVec⟩ ⟨a1.toBitVec⟩ = p12 := GF2_64.mul_comm _ _
  rw [h10, h20, h21]
  congr 1
  · rw [GF2_64.add_assoc, GF2_64.char2_add_self, GF2_64.add_zero]
  · rw [GF2_64.char2_add_self, GF2_64.zero_add, GF2_64.char2_add_self, GF2_64.zero_add]
  · calc GF2_64.add p11 p22
        = GF2_64.add (GF2_64.add p11 p22) (GF2_64.add p02 p02) := by
            rw [GF2_64.char2_add_self, GF2_64.add_zero]
      _ = GF2_64.add (GF2_64.add (GF2_64.add p02 p11) p02) p22 := by ac_rfl

theorem gf192ScaleGF64Exec_eq_syntax (s : UInt64) (a : GF192Word) :
    toSyntaxGF192 (gf192ScaleGF64Exec s a) =
      GF2_192.mul ⟨⟨s.toBitVec⟩, GF2_64.zero, GF2_64.zero⟩ (toSyntaxGF192 a) := by
  rcases a with ⟨a0, a1, a2⟩
  unfold gf192ScaleGF64Exec toSyntaxGF192 GF2_192.mul
  dsimp only
  simp only [GF2_64.zero_mul, GF2_64.add_zero, gf64MulExec_eq_syntax]

theorem gf192_eq_of_toSyntax {a b : GF192Word}
    (h : toSyntaxGF192 a = toSyntaxGF192 b) : a = b := by
  have h' := congrArg ofSyntaxGF192 h
  simpa only [ofSyntaxGF192_toSyntaxGF192] using h'

/-- Lawful `CommRingModel` on packed `GF192Word` transported from `GF2_192.ringModel`. -/
@[expose] def gf192RingModel : CommRingModel GF192Word where
  zero := gf192Zero
  one  := gf192One
  add  := gf192AddExec
  mul  := gf192MulExec
  neg  := fun a => a
  add_assoc := fun a b c => gf192_eq_of_toSyntax (by simp [gf192AddExec_eq_syntax, GF2_192.add_assoc])
  add_comm  := fun a b => gf192_eq_of_toSyntax (by simp [gf192AddExec_eq_syntax, GF2_192.add_comm])
  zero_add  := fun a => gf192_eq_of_toSyntax (by
    rw [gf192AddExec_eq_syntax]
    exact GF2_192.zero_add (toSyntaxGF192 a))
  add_zero  := fun a => gf192_eq_of_toSyntax (by
    rw [gf192AddExec_eq_syntax]
    exact GF2_192.add_zero (toSyntaxGF192 a))
  add_left_neg := fun a => gf192_eq_of_toSyntax (by
    rw [gf192AddExec_eq_syntax]
    exact GF2_192.char2_add_self (toSyntaxGF192 a))
  mul_assoc := fun a b c => gf192_eq_of_toSyntax (by simp [gf192MulExec_eq_syntax, GF2_192.mul_assoc])
  mul_comm  := fun a b => gf192_eq_of_toSyntax (by simp [gf192MulExec_eq_syntax, GF2_192.mul_comm])
  one_mul   := fun a => gf192_eq_of_toSyntax (by
    rw [gf192MulExec_eq_syntax]
    exact GF2_192.one_mul (toSyntaxGF192 a))
  mul_one   := fun a => gf192_eq_of_toSyntax (by
    rw [gf192MulExec_eq_syntax]
    exact GF2_192.mul_one (toSyntaxGF192 a))
  zero_mul  := fun a => gf192_eq_of_toSyntax (by
    rw [gf192MulExec_eq_syntax]
    exact GF2_192.zero_mul (toSyntaxGF192 a))
  mul_zero  := fun a => gf192_eq_of_toSyntax (by
    rw [gf192MulExec_eq_syntax]
    exact GF2_192.mul_zero (toSyntaxGF192 a))
  left_distrib := fun a b c => gf192_eq_of_toSyntax (by
    simp [gf192MulExec_eq_syntax, gf192AddExec_eq_syntax, GF2_192.left_distrib])
  right_distrib := fun a b c => gf192_eq_of_toSyntax (by
    simp [gf192MulExec_eq_syntax, gf192AddExec_eq_syntax, GF2_192.right_distrib])

end Aurora.Exec.FieldsSoA
end
