module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/
public import Aurora.Prelude.BoundedXor
public import Aurora.Exec.FieldsSoA.GF64Inverse

/-!
# Constructive GF(2^64) arithmetic

For each polynomial a, multiplication by a is a polynomial in the operator
X = multiply by the indeterminate, reducing X^64 to X^4 + X^3 + X + 1.
Those operators commute. Evaluating at 1 gives commutativity and then
associativity of field multiplication. The inverse follows from the 63-step
generator test. No bitwise primitives or finiteness typeclasses are required.

The runtime uses unboxed word kernels. Their equivalence to the arithmetic
below is proved in GF64AndGF192.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option backward.match.sparseCases false
public section

namespace Aurora.Exec.FieldsSoA.Binary64
open Aurora.Prelude Aurora.Prelude.BoundedXor

local infixl:65 " ⊕₆ " => boundedXor64

@[expose] def digit (x i : Nat) : Bool := decide (x / 2^i % 2 = 1)

private theorem digit_succ (x i : Nat) : digit x (i+1) = digit (x / 2) i := by
  rw [digit, digit, Nat.div_div_eq_div_mul, Nat.pow_succ']

private theorem digits_ext (n x y : Nat) (hx : x < 2^n) (hy : y < 2^n)
    (eq : ∀ i, i < n → digit x i = digit y i) : x = y := by
  induction n generalizing x y with
  | zero =>
    exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hx)).trans
      (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hy)).symm
  | succ n ih =>
    have h0 := eq 0 (Nat.zero_lt_succ _)
    simp only [digit,Nat.pow_zero,Nat.div_one] at h0
    have low : x % 2 = y % 2 := by
      rcases Nat.mod_two_eq_zero_or_one x with a | a <;>
        rcases Nat.mod_two_eq_zero_or_one y with b | b <;>
        rw [a,b] at h0 <;> first | exact a.trans b.symm | contradiction
    have high := ih (x / 2) (y / 2)
      ((Nat.div_lt_iff_lt_mul (by decide)).mpr hx)
      ((Nat.div_lt_iff_lt_mul (by decide)).mpr hy)
      (fun i hi => by rw [←digit_succ,←digit_succ]; exact eq _ (Nat.succ_lt_succ hi))
    exact (Nat.mod_add_div x 2).symm.trans (by rw [low, high, Nat.mod_add_div])

private theorem digit_mod (x i n : Nat) (h : i < n) : digit (x % 2^n) i = digit x i := by
  have split : 2^n = 2^i * (2 * 2^(n - (i+1))) := by
    rw [←Nat.mul_assoc, ←Nat.pow_succ, ←Nat.pow_add, Nat.add_sub_of_le h]
  conv => rhs; rw [← Nat.mod_add_div x (2^n)]
  rw [digit, digit]
  conv => rhs; arg 1; lhs; lhs; lhs; rhs; lhs; rw [split]
  rw [Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.mul_assoc,
    Nat.add_mul_mod_self_left]

private theorem digit_xor (x y i w : Nat) (hi : i < w) :
    digit (natXorFuel w x y) i = xor (digit x i) (digit y i) := by
  induction i generalizing w x y with
  | zero =>
    cases w with
    | zero => exact False.elim (Nat.not_lt_zero _ hi)
    | succ w =>
      rw [digit, digit, digit, Nat.pow_zero, Nat.div_one, Nat.div_one, Nat.div_one, natXorFuel,
        Nat.add_mul_mod_self_left]
      rcases Nat.mod_two_eq_zero_or_one x with a | a <;>
        rcases Nat.mod_two_eq_zero_or_one y with b | b <;>
        rw [a,b] <;> rfl
  | succ i ih =>
    cases w with
    | zero => exact False.elim (Nat.not_lt_zero _ hi)
    | succ w =>
      rw [digit_succ, digit_succ, digit_succ, natXorFuel, Nat.add_mul_div_left _ _ (by decide)]
      split <;> rw [show 1/2 = 0 from rfl, Nat.zero_add] <;>
        exact ih _ _ _ (Nat.lt_of_succ_lt_succ hi)

@[expose] def bit (x : UInt64) := digit x.toNat

private theorem ext (x y : UInt64) (h : ∀ i, i < 64 → bit x i = bit y i) : x = y :=
  UInt64.toNat.inj (digits_ext _ _ _ x.toNat_lt y.toNat_lt h)

private theorem bit_xor (x y : UInt64) (i : Nat) (hi : i < 64) :
    bit (x ⊕₆ y) i = xor (bit x i) (bit y i) := by
  rw [boundedXor64_spec]
  change digit (natXorFuel 64 x.toNat y.toNat % 2^64) i = _
  rw [digit_mod _ _ _ hi]
  exact digit_xor _ _ _ _ hi

@[expose] def low (x : UInt64) := UInt64.ofNat (x.toNat / 2)

@[expose] def dbl (x : UInt64) := UInt64.ofNat (2*x.toNat)

theorem low_toNat (x : UInt64) : (low x).toNat = x.toNat / 2 := by
  have bound : x.toNat / 2 < 2^64 := (Nat.div_lt_iff_lt_mul (by decide)).mpr
    (Nat.lt_trans x.toNat_lt (by decide))
  rw [low, UInt64.toNat_ofNat', Nat.mod_eq_of_lt bound]

private theorem bit_dbl_zero (x : UInt64) : bit (dbl x) 0 = false := by
  rw [bit, dbl, UInt64.toNat_ofNat', digit_mod _ _ _ (by decide), digit, Nat.pow_zero,
    Nat.div_one, Nat.mul_mod_right]
  rfl

private theorem bit_dbl_succ (x : UInt64) (i : Nat) (hi : i+1 < 64) :
    bit (dbl x) (i+1) = bit x i := by
  rw [bit, dbl, UInt64.toNat_ofNat', digit_mod _ _ _ hi, digit_succ,
    Nat.mul_div_cancel_left _ (by decide)]
  rfl

private theorem dbl_xor (x y : UInt64) : dbl (x ⊕₆ y) = dbl x ⊕₆ dbl y := by
  apply ext
  intro i hi
  rw [bit_xor _ _ _ hi]
  cases i with
  | zero => rw [bit_dbl_zero, bit_dbl_zero, bit_dbl_zero]; rfl
  | succ i =>
    rw [bit_dbl_succ _ _ hi, bit_dbl_succ _ _ hi, bit_dbl_succ _ _ hi,
      bit_xor _ _ _ (Nat.lt_of_succ_lt hi)]

@[expose] def mulX (x : UInt64) :=
  if bit x 63 then dbl x ⊕₆ 0x1b else dbl x

private theorem mulX_add (x y : UInt64) : mulX (x ⊕₆ y) = mulX x ⊕₆ mulX y := by
  rw [mulX, mulX, mulX, bit_xor _ _ _ (by decide), dbl_xor]
  cases bit x 63 <;> cases bit y 63
  · rfl
  · exact boundedXor64_assoc _ _ _
  · change (dbl x ⊕₆ dbl y) ⊕₆ 0x1b = (dbl x ⊕₆ 0x1b) ⊕₆ dbl y
    rw [boundedXor64_assoc, boundedXor64_assoc, boundedXor64_comm (dbl y)]
  · change (dbl x ⊕₆ dbl y) = (dbl x ⊕₆ 0x1b) ⊕₆ (dbl y ⊕₆ 0x1b)
    rw [boundedXor64_assoc, boundedXor64_comm (0x1b : UInt64), boundedXor64_cancel]

@[expose] def aux : Nat → UInt64 → UInt64 → UInt64
  | 0, _, _ => 0
  | n+1, a, b =>
    let t := mulX (aux n (low a) b)
    if bit a 0 then b ⊕₆ t else t

private theorem aux_zero (n : Nat) (a : UInt64) : aux n a 0 = 0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [aux, ih, show mulX 0 = 0 by rfl, boundedXor64_zero, ite_self]

private theorem interchange (a b c d : UInt64) :
    (a ⊕₆ b) ⊕₆ (c ⊕₆ d) = (a ⊕₆ c) ⊕₆ (b ⊕₆ d) := by
  rw [boundedXor64_assoc, ← boundedXor64_assoc b, boundedXor64_comm b c,
    boundedXor64_assoc c, boundedXor64_assoc a]

private theorem aux_add (n : Nat) (a x y : UInt64) : aux n a (x ⊕₆ y) = aux n a x ⊕₆ aux n a y := by
  induction n generalizing a with
  | zero => exact (boundedXor64_zero 0).symm
  | succ n ih =>
    simp only [aux, ih, mulX_add]
    cases bit a 0
    · rfl
    · exact interchange _ _ _ _

theorem aux_mulX (n : Nat) (a b : UInt64) : aux n a (mulX b) = mulX (aux n a b) := by
  induction n generalizing a with
  | zero => rw [aux, aux]; rfl
  | succ n ih =>
    simp only [aux, ih]
    cases bit a 0
    · rfl
    · exact (mulX_add _ _).symm

private theorem commute (m k : Nat) (a b c : UInt64) :
    aux m a (aux k b c) = aux k b (aux m a c) := by
  induction k generalizing b with
  | zero => exact aux_zero _ _
  | succ k ih =>
    rw [aux, aux]
    cases bit b 0 <;> simp only [Bool.false_eq_true, ↓reduceIte, aux_add, aux_mulX, ih]

private theorem low_no_carry (x : UInt64) : mulX (low x) = dbl (low x) := by
  have h : x.toNat / 2 < 2^63 := (Nat.div_lt_iff_lt_mul (by decide)).mpr x.toNat_lt
  rw [mulX, bit, low_toNat, digit, Nat.div_eq_of_lt h]
  rfl

private theorem restore (x : UInt64) :
    (if bit x 0 then (1 : UInt64) ⊕₆ dbl (low x) else dbl (low x)) = x := by
  apply ext
  intro i hi
  cases i with
  | zero =>
    cases hx : bit x 0 <;> simp only [Bool.false_eq_true, ↓reduceIte, bit_xor _ _ _ hi, bit_dbl_zero] <;> rfl
  | succ i =>
    have hi1 : bit (1 : UInt64) (i+1) = false := by
      rw [bit, digit_succ]
      change digit 0 i = false
      rw [digit, Nat.zero_div]
      rfl
    have shift : bit (dbl (low x)) (i+1) = bit x (i+1) := by
      rw [bit_dbl_succ _ _ hi, bit, bit, low_toNat, digit_succ]
    split
    · rw [bit_xor _ _ _ hi, hi1, Bool.false_xor, shift]
    exact shift

private theorem aux_one (n : Nat) (a : UInt64) (h : a.toNat < 2^n) : aux n a 1 = a := by
  induction n generalizing a with
  | zero => exact (UInt64.toNat.inj (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h))).symm
  | succ n ih =>
    have h' : (low a).toNat < 2^n := by
      rw [low_toNat]
      exact (Nat.div_lt_iff_lt_mul (by decide)).mpr h
    rw [aux, ih (low a) h', low_no_carry]
    exact restore a

@[expose] def mul (a b : UInt64) := aux 64 a b

theorem mul_one (x : UInt64) : mul x 1 = x := aux_one _ _ x.toNat_lt

theorem mul_comm (x y : UInt64) : mul x y = mul y x := by
  have h := commute 64 64 x y 1
  rw [aux_one 64 y y.toNat_lt, aux_one 64 x x.toNat_lt] at h
  exact h

theorem mul_assoc (x y z : UInt64) : mul (mul x y) z = mul x (mul y z) := by
  rw [mul_comm (mul _ _) _]
  exact (commute 64 64 z x y).trans (congrArg (mul x) (mul_comm z y))

theorem mul_add (a b c : UInt64) : mul a (b ⊕₆ c) = mul a b ⊕₆ mul a c :=
  aux_add _ _ _ _

theorem mul_zero (x : UInt64) : mul x 0 = 0 := aux_zero _ _

@[expose] def ring : CommRingModel UInt64 where
  zero := 0
  one := 1
  add := boundedXor64
  neg := id
  mul := mul
  add_assoc := boundedXor64_assoc
  add_comm := boundedXor64_comm
  add_zero := boundedXor64_zero
  zero_add := fun x => (boundedXor64_comm _ _).trans (boundedXor64_zero x)
  add_left_neg := boundedXor64_self
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  mul_one := mul_one
  one_mul := fun x => (mul_comm _ _).trans (mul_one x)
  mul_zero := mul_zero
  zero_mul := fun x => (mul_comm _ _).trans (mul_zero x)
  left_distrib := mul_add
  right_distrib := fun x y z => by rw [mul_comm, mul_add, mul_comm z x, mul_comm z y]

/-- Double within the polynomial basis. Only the bottom five bits participate
in reduction; evaluate exactly those five bits in the structural bit model. -/
@[expose] def reduceLow (x : UInt64) (n : Nat) : UInt64 :=
  UInt64.ofNat (natXorFuel 5 x.toNat n + 32 * (x.toNat / 32))

private theorem xor_div (n x y k : Nat) :
    natXorFuel (n+k) x y =
    natXorFuel k x y + 2^k * natXorFuel n (x / 2^k) (y / 2^k) := by
  induction k generalizing x y with
  | zero => rw [Nat.pow_zero, Nat.div_one, Nat.div_one, Nat.one_mul, natXorFuel, Nat.zero_add, Nat.add_zero]
  | succ k ih =>
    conv => rhs; lhs; rw [natXorFuel]
    rw [Nat.add_succ, natXorFuel, ih, Nat.div_div_eq_div_mul,
      Nat.div_div_eq_div_mul, Nat.pow_succ', Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]

private theorem xor_zero (n x : Nat) (hx : x < 2^n) : natXorFuel n x 0 = x := by
  induction n generalizing x with
  | zero => exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hx)).symm
  | succ n ih =>
    have high : x/2 < 2^n := (Nat.div_lt_iff_lt_mul (by decide)).mpr hx
    rw [natXorFuel, Nat.zero_div, ih _ high]
    refine Eq.trans ?_ (Nat.mod_add_div x 2)
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h] <;> rfl

private theorem reduceLow_eq (x : UInt64) (n : Nat) (hn : n < 32) :
    reduceLow x n = x ⊕₆ UInt64.ofNat n := by
  rw [boundedXor64_spec]
  have lt : x.toNat / 32 < 2^59 := (Nat.div_lt_iff_lt_mul (by decide)).mpr x.toNat_lt
  change reduceLow x n = UInt64.ofNat (natXorFuel (59+5) x.toNat (UInt64.ofNat n).toNat)
  rw [UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hn (by decide)), xor_div,
    Nat.div_eq_of_lt hn, xor_zero _ _ lt]
  rfl

@[expose] def fastX (x : UInt64) : UInt64 :=
  if bit x 63 then reduceLow (dbl x) 27 else dbl x

private theorem fastX_eq (x : UInt64) : fastX x = mulX x := by
  rw [fastX, mulX, reduceLow_eq _ _ (by decide)]
  rfl

/-- Frobenius in radix four. The odd digits of the polynomial square vanish
in characteristic two. This saves 64 full-word products in the certificate. -/
@[expose] def sqAux : Nat → UInt64 → UInt64
  | 0, _ => 0
  | n+1, a =>
    let x := fastX (fastX (sqAux n (low a)))
    if bit a 0 then reduceLow x 1 else x

private theorem sqAux_eq (n : Nat) (a : UInt64) (h : a.toNat < 2^n) :
    sqAux n a = mul a a := by
  induction n generalizing a with
  | zero =>
    have h0 : a = 0 := UInt64.toNat.inj (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h))
    rw [h0, mul_zero]; rfl
  | succ n ih =>
    have h' : (low a).toNat < 2^n := by
      rw [low_toNat]
      exact (Nat.div_lt_iff_lt_mul (by decide)).mpr h
    have rd := restore a
    rw [← low_no_carry] at rd
    have sh (x : UInt64) : mul (mulX x) (mulX x) = mulX (mulX (mul x x)) := by
      rw [mul, aux_mulX]
      change mulX (mul (mulX x) x) = _
      rw [mul_comm, mul, aux_mulX]; rfl
    have cancel (x : UInt64) : mul (1 ⊕₆ x) (1 ⊕₆ x) = mul x x ⊕₆ 1 := by
      rw [mul_add, mul_one, mul_comm, mul_add, mul_one, boundedXor64_assoc,
        ← boundedXor64_assoc x x, boundedXor64_self, boundedXor64_comm (0 : UInt64),
        boundedXor64_zero, boundedXor64_comm]
    rw [sqAux, ih _ h']
    simp only [fastX_eq, reduceLow_eq _ 1 (by decide), ← sh]
    cases hb : bit a 0 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at rd ⊢
    · exact congrArg (fun z => mul z z) rd
    exact (cancel _).symm.trans (congrArg (fun z => mul z z) rd)

@[inline, expose] def square (a : UInt64) := sqAux 64 a

theorem square_eq (x : UInt64) : square x = mul x x := sqAux_eq 64 x x.toNat_lt

@[expose] def inverse (a : UInt64) := GF64Inverse.itoh mul square (GF64Inverse.squares square) a

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
private theorem generator : GF64Inverse.iter ring square 63 0x2000000000000000 = ring.one :=
  by decide +kernel

theorem period (x : UInt64) : GF64Inverse.squares square 64 x = x :=
  GF64Inverse.period ring square square_eq boundedXor64_self
    (show (0 : UInt64) ≠ 1 by decide) _ generator _

theorem fixed (x : UInt64) (h : square x = x) : x = 0 ∨ x = 1 :=
  GF64Inverse.fixed ring square square_eq boundedXor64_self
    (show (0 : UInt64) ≠ 1 by decide) _ generator _ h

theorem mul_inverse (x : UInt64) (hx : x ≠ 0) : mul x (inverse x) = 1 :=
  GF64Inverse.inverse ring square square_eq boundedXor64_self
    (show (0 : UInt64) ≠ 1 by decide) _ generator _ hx

end Aurora.Exec.FieldsSoA.Binary64
end
