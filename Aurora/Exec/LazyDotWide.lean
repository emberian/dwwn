module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.Clmul4

/-!
# Delayed polynomial reduction for binary extension fields

As in Dao et al., *Speeding Up Sum-Check Proving*, §3.3, accumulate a whole
linear combination before reducing. XOR cannot overflow, so binary fields
need no periodic flush. The cubic basis permits folding the six Karatsuba
products down to three pairs immediately. In the Artin–Schreier tower,
multiplication by the extension constants is linear too, so retain three
triples of pairs until the final reduction.
-/

set_option autoImplicit false

public section

namespace Aurora.Exec

open FieldsSoA

/-- Three polynomials, each with coefficients in bits 0 through 127.
The hot loops carry these six words as separate scalar parameters. -/
structure GF192Wide where
  l0 : UInt64
  h0 : UInt64
  l1 : UInt64
  h1 : UInt64
  l2 : UInt64
  h2 : UInt64

namespace GF192Wide

@[inline, expose] def add (x y : GF192Wide) : GF192Wide :=
  ⟨x.l0 ^^^ y.l0, x.h0 ^^^ y.h0, x.l1 ^^^ y.l1, x.h1 ^^^ y.h1,
   x.l2 ^^^ y.l2, x.h2 ^^^ y.h2⟩

@[inline, expose] def reduce (x : GF192Wide) : GF192Word :=
  ⟨reduce128_0x1b x.l0 x.h0, reduce128_0x1b x.l1 x.h1, reduce128_0x1b x.l2 x.h2⟩

theorem reduce_add (x y : GF192Wide) :
    (x.add y).reduce = gf192AddExec x.reduce y.reduce := by
  simp only [add, reduce, gf192AddExec, reduce128_0x1b_xor]

/-- Fold by Z³ = Z + 1 on unreduced pairs. -/
@[inline, expose] def mul (a b : GF192Word) : GF192Wide :=
  let p0 := clmul64Fast a.w0 b.w0
  let p1 := clmul64Fast a.w1 b.w1
  let p2 := clmul64Fast a.w2 b.w2
  let p01 := clmul64Fast (a.w0 ^^^ a.w1) (b.w0 ^^^ b.w1)
  let p02 := clmul64Fast (a.w0 ^^^ a.w2) (b.w0 ^^^ b.w2)
  let p12 := clmul64Fast (a.w1 ^^^ a.w2) (b.w1 ^^^ b.w2)
  ⟨p0.1 ^^^ p12.1 ^^^ p1.1 ^^^ p2.1, p0.2 ^^^ p12.2 ^^^ p1.2 ^^^ p2.2,
   p01.1 ^^^ p0.1 ^^^ p12.1, p01.2 ^^^ p0.2 ^^^ p12.2,
   p02.1 ^^^ p0.1 ^^^ p1.1, p02.2 ^^^ p0.2 ^^^ p1.2⟩

theorem reduce_mul (a b : GF192Word) :
    (mul a b).reduce = gf192MulExec a b := by
  simp only [mul, reduce, clmul64Fast_eq_clmul64, reduce128_0x1b_xor,
    gf192MulExec, reducedProductLoop_correct, clmul64]

end GF192Wide

/-! ## Two Artin–Schreier extensions -/

private theorem betaU_add (a b : GF128AS) :
    gf128AsMulBetaX63U (gf128AsAddExec a b) =
      gf128AsAddExec (gf128AsMulBetaX63U a) (gf128AsMulBetaX63U b) := by
  simp only [gf128AsMulBetaX63U_eq_mul, gf128As_left_distrib]

private theorem beta_add (a b : UInt64) :
    mulX63Exec (a ^^^ b) = mulX63Exec a ^^^ mulX63Exec b := by
  have h := congrArg GF128AS.w1 (betaU_add ⟨a,0⟩ ⟨b,0⟩)
  simpa only [gf128AsMulBetaX63U, gf128AsAddExec, UInt64.xor_zero] using h

/-- For one quadratic product the three polynomials are its low product,
high product, and high output coefficient. -/
@[inline, expose] def asWideMul (a b : GF128AS) : GF192Wide :=
  let p0 := clmul64Fast a.w0 b.w0
  let p1 := clmul64Fast a.w1 b.w1
  let p01 := clmul64Fast (a.w0 ^^^ a.w1) (b.w0 ^^^ b.w1)
  ⟨p0.1, p0.2, p1.1, p1.2, p01.1 ^^^ p0.1, p01.2 ^^^ p0.2⟩

@[inline, expose] def asReduce (x : GF192Wide) : GF128AS :=
  let r := x.reduce
  ⟨r.w0 ^^^ mulX63Exec r.w1, r.w2⟩

private theorem xor4 (a b c d : UInt64) :
    (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by ac_rfl

private theorem asReduce_add (x y : GF192Wide) :
    asReduce (x.add y) = gf128AsAddExec (asReduce x) (asReduce y) := by
  simp only [asReduce, GF192Wide.reduce_add, gf192AddExec, gf128AsAddExec, beta_add]
  rw [GF128AS.mk.injEq]
  exact ⟨xor4 _ _ _ _, rfl⟩

private theorem asReduce_mul (a b : GF128AS) :
    asReduce (asWideMul a b) = gf128AsMulExec a b := by
  simp only [asWideMul, clmul64Fast_eq_clmul64, asReduce, GF192Wide.reduce, gf128AsMulExec]

/-- The outer Karatsuba products correspond to the low, high and summed halves. -/
structure GF256Wide where
  lo : GF192Wide
  hi : GF192Wide
  mix : GF192Wide

namespace GF256Wide

@[inline, expose] def add (x y : GF256Wide) : GF256Wide :=
  ⟨x.lo.add y.lo, x.hi.add y.hi, x.mix.add y.mix⟩

@[inline, expose] def mul (a b : GF256Word) : GF256Wide :=
  ⟨asWideMul (gf256Lo a) (gf256Lo b), asWideMul (gf256Hi a) (gf256Hi b),
   asWideMul (gf128AsAddExec (gf256Lo a) (gf256Hi a)) (gf128AsAddExec (gf256Lo b) (gf256Hi b))⟩

@[inline, expose] def reduce (x : GF256Wide) : GF256Word :=
  let q0 := asReduce x.lo
  let lo := gf128AsAddExec q0 (gf128AsMulBetaX63U (asReduce x.hi))
  let hi := gf128AsAddExec (asReduce x.mix) q0
  ⟨lo.w0, lo.w1, hi.w0, hi.w1⟩

theorem reduce_add (x y : GF256Wide) :
    (x.add y).reduce = gf256AddExec x.reduce y.reduce := by
  simp only [reduce, add, asReduce_add, betaU_add]
  simp only [gf256AddExec, gf128AsAddExec]
  rw [GF256Word.mk.injEq]
  exact ⟨xor4 _ _ _ _, xor4 _ _ _ _, xor4 _ _ _ _, xor4 _ _ _ _⟩

theorem reduce_mul (a b : GF256Word) :
    (mul a b).reduce = gf256MulExec a b := by
  simp only [reduce, mul, asReduce_mul, gf256Lo, gf256Hi, gf256MulExec]

end GF256Wide

end Aurora.Exec

end
