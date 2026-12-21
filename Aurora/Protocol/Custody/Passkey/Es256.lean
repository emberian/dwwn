module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
Adapted 2026-12-20 from dregg-winter-workshop (AGPL-3.0-or-later).
-/

/-!
# ES256 verification on the bytes used by a WebAuthn assertion

Derived from `Dsig.Emit.RealCryptoDescriptors`, `Dsig.Emit.Sha256Bytes`,
`Dsig.Emit.P256.Spec`, `Dsig.Emit.P256.ModMul` and `PanZk.Passkey.Cose`.
This is the executable affine, interleaved double-and-add verifier. The
signature input is the SHA-256 digest interpreted as a big-endian integer.
It verifies public data and does not implement secret-key operations.
-/

@[expose] public section
namespace Aurora.Protocol.CustodyAndSettlement.Passkey

/-- §4.2.2 round constants. -/
def shaK : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- §5.3.3 initial hash value. -/
def shaH0 : Vector UInt32 8 :=
  #v[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

def rotr (x : UInt32) (r : UInt32) : UInt32 := (x >>> r) ||| (x <<< (32 - r))

def bigSigma0 (x : UInt32) : UInt32 := rotr x 2 ^^^ rotr x 13 ^^^ rotr x 22
def bigSigma1 (x : UInt32) : UInt32 := rotr x 6 ^^^ rotr x 11 ^^^ rotr x 25
def smallSigma0 (x : UInt32) : UInt32 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
def smallSigma1 (x : UInt32) : UInt32 := rotr x 17 ^^^ rotr x 19 ^^^ (x >>> 10)
def chF (x y z : UInt32) : UInt32 := (x &&& y) ^^^ (~~~x &&& z)
def majF (x y z : UInt32) : UInt32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

/-- One round of §6.2.2 step 3 on `(a, b, c, d, e, f, g, h)`. -/
def roundStep (s : Vector UInt32 8) (k w : UInt32) : Vector UInt32 8 :=
  let t1 := s[7] + bigSigma1 s[4] + chF s[4] s[5] s[6] + k + w
  let t2 := bigSigma0 s[0] + majF s[0] s[1] s[2]
  #v[t1 + t2, s[0], s[1], s[2], s[3] + t1, s[4], s[5], s[6]]

/-- FIPS 180-4 §6.2.2 with an append-only schedule of 64 words. -/
def sha256Compress (hin : Vector UInt32 8) (m : Vector UInt32 16) : Vector UInt32 8 := Id.run do
  let mut ws := m.toArray
  for i in [:48] do
    ws := ws.push (smallSigma1 ws[i + 14]! + ws[i + 9]! + smallSigma0 ws[i + 1]! + ws[i]!)
  let mut s := hin
  for i in [:64] do
    s := roundStep s shaK[i]! ws[i]!
  return Vector.ofFn fun i => hin[i] + s[i]

/-- The `k` big-endian bytes of `n mod 256^k`. -/
def beBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, n => UInt8.ofNat (n / 256 ^ k % 256) :: beBytes k n

/-- The number a big-endian byte string denotes. -/
def beNat (bs : List UInt8) : Nat := bs.foldl (fun acc b => acc * 256 + b.toNat) 0

theorem beNat_append_byte (xs : List UInt8) (b : UInt8) :
    beNat (xs ++ [b]) = beNat xs * 256 + b.toNat := by
  simp only [beNat, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem beNat_bound (xs : List UInt8) : beNat xs < 256 ^ xs.length := by
  suffices bound : ∀ ys : List UInt8, beNat ys.reverse < 256 ^ ys.length by
    simpa only [List.reverse_reverse, List.length_reverse] using bound xs.reverse
  intro ys
  induction ys with
  | nil => exact Nat.zero_lt_one
  | cons b ys ih =>
    rw [List.reverse_cons, beNat_append_byte, List.length_cons, Nat.pow_succ]
    have le := Nat.mul_le_mul_right 256 (Nat.succ_le_of_lt ih)
    rw [Nat.succ_mul] at le
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left b.toNat_lt _) le

/-- FIPS 180-4 §5.1.1: `m ‖ 0x80 ‖ 0^k ‖ (8 |m|)` as 64 big-endian bits, to a multiple of 64
bytes. Messages are below `2^61` bytes. -/
def sha256Pad (m : List UInt8) : List UInt8 :=
  m ++ (0x80 :: (List.replicate ((119 - m.length % 64) % 64) 0 ++ beBytes 8 (8 * m.length)))

/-- The big-endian word of four bytes. -/
def word32 (b0 b1 b2 b3 : UInt8) : UInt32 :=
  UInt32.ofNat (((b0.toNat * 256 + b1.toNat) * 256 + b2.toNat) * 256 + b3.toNat)

/-- FIPS 180-4 §5.2.1: a 64-byte block as sixteen big-endian words. -/
def blockWords (b : List UInt8) : Vector UInt32 16 :=
  Vector.ofFn fun i : Fin 16 =>
    word32 (b.getD (4 * i) 0) (b.getD (4 * i + 1) 0) (b.getD (4 * i + 2) 0) (b.getD (4 * i + 3) 0)

/-- The input is padded to a multiple of 64 once at the SHA-256 boundary. -/
def sha256Iter (h : Vector UInt32 8) (bs : List UInt8) : Vector UInt32 8 := Id.run do
  let mut rem := bs
  let mut state := h
  for _ in [:bs.length / 64] do
    state := sha256Compress state (blockWords (rem.take 64))
    rem := rem.drop 64
  return state

/-- The 32 bytes of a hash value: its words, big-endian. -/
def digestBytes (h : Vector UInt32 8) : List UInt8 :=
  (List.finRange 8).flatMap fun i => beBytes 4 h[i].toNat

/-- FIPS 180-4 SHA-256. -/
def sha256 (m : List UInt8) : List UInt8 := digestBytes (sha256Iter shaH0 (sha256Pad m))

theorem sha256_length (m : List UInt8) : (sha256 m).length = 32 := by
  unfold sha256
  generalize sha256Iter _ _ = state
  rfl

/-- Extended Euclid on `(r0, r1)` with Bézout coefficients `(s0, s1)` of the tracked argument. -/
def xgcd (r0 r1 : Nat) (s0 s1 : Int) : Nat × Int :=
  if _h : r1 = 0 then (r0, s0)
  else xgcd r1 (r0 % r1) s1 (s0 - (r0 / r1 : Nat) * s1)
termination_by r1
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero _h)

/-- `a⁻¹ mod m` when `gcd a m = 1`. -/
def invMod (a m : Nat) : Nat := ((xgcd m (a % m) 0 1).2 % (m : Int)).toNat

/-- A short Weierstrass curve `y² = x³ + a x + b` over `ℤ/p` with base point `(gx, gy)` of order
`n`. Nothing below assumes `p` or `n` prime. -/
structure Curve where
  p : Nat
  n : Nat
  a : Nat
  b : Nat
  gx : Nat
  gy : Nat

/-- `none` is the point at infinity; coordinates are canonical residues. -/
abbrev Point := Option (Nat × Nat)

namespace Curve

variable (C : Curve)

def subP (a b : Nat) : Nat := (a + C.p - b % C.p) % C.p
def mulP (a b : Nat) : Nat := a * b % C.p

/-- The third point of the line with slope `l` through `(x1, y1)` and a point of abscissa `x2`. -/
def lineThird (l x1 y1 x2 : Nat) : Nat × Nat :=
  let x3 := C.subP (C.subP (C.mulP l l) x1) x2
  (x3, C.subP (C.mulP l (C.subP x1 x3)) y1)

/-- The group law. For `x1 = x2` the points are opposite when `y1 + y2 ≡ 0` and otherwise equal
(on the curve), where the tangent slope `(3 x1² + a) / (2 y1)` is used. -/
def pointAdd : Point → Point → Point
  | none, q => q
  | some p, none => some p
  | some (x1, y1), some (x2, y2) =>
    if x1 = x2 then
      if (y1 + y2) % C.p = 0 then none
      else
        let l := C.mulP ((3 * C.mulP x1 x1 + C.a) % C.p) (invMod (C.mulP 2 y1) C.p)
        some (C.lineThird l x1 y1 x2)
    else
      let l := C.mulP (C.subP y2 y1) (invMod (C.subP x2 x1) C.p)
      some (C.lineThird l x1 y1 x2)

def onCurve (x y : Nat) : Bool :=
  decide (x < C.p ∧ y < C.p ∧ y * y % C.p = (C.mulP (C.mulP x x) x + C.a * x + C.b) % C.p)

/-- The table entry for scalar bits `(b1, b2)`. -/
def shamirSel (g q gq : Point) (b1 b2 : Bool) : Point :=
  match b1, b2 with
  | false, false => none
  | true, false => g
  | false, true => q
  | true, true => gq

/-- The accumulator after the `k` most significant of `K` bit positions: at each position one
doubling, then the addition of the selected table entry. -/
def shamir (K : Nat) (g q gq : Point) (b1 b2 : Nat → Bool) : Nat → Point
  | 0 => none
  | k + 1 =>
    let acc := shamir K g q gq b1 b2 k
    C.pointAdd (C.pointAdd acc acc) (shamirSel g q gq (b1 (K - 1 - k)) (b2 (K - 1 - k)))

/-- ECDSA verification with `K`-bit scalars and `e` the digest as an integer: `Q` is a valid
public key, `r, s` are in `[1, n - 1]`, and `R = (e s⁻¹)·G + (r s⁻¹)·Q` is finite with
`x_R mod n = r`. -/
def ecdsaVerify (K : Nat) (Q : Nat × Nat) (e r s : Nat) : Bool :=
  C.onCurve Q.1 Q.2 && decide (1 ≤ r ∧ r < C.n ∧ 1 ≤ s ∧ s < C.n) &&
  let w := invMod s C.n
  let u1 := e * w % C.n
  let u2 := r * w % C.n
  let g : Point := some (C.gx, C.gy)
  match C.shamir K g (some Q) (C.pointAdd g (some Q)) u1.testBit u2.testBit K with
  | none => false
  | some (x, _) => x % C.n == r

/-- Acceptance checks a canonical affine key, two in-range scalars and the
x-coordinate of the finite result of the interleaved multiplication. -/
theorem ecdsaVerify_iff (K : Nat) (Q : Nat × Nat) (e r s : Nat) :
    C.ecdsaVerify K Q e r s = true ↔
      Q.1 < C.p ∧ Q.2 < C.p ∧
      Q.2 * Q.2 % C.p = (C.mulP (C.mulP Q.1 Q.1) Q.1 + C.a * Q.1 + C.b) % C.p ∧
      1 ≤ r ∧ r < C.n ∧ 1 ≤ s ∧ s < C.n ∧
      ∃ x y, let g : Point := some (C.gx, C.gy)
             let w := invMod s C.n
             C.shamir K g (some Q) (C.pointAdd g (some Q))
               (e * w % C.n).testBit (r * w % C.n).testBit K = some (x,y) ∧ x % C.n = r := by
  simp only [ecdsaVerify, onCurve, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  split
  · next h => simp only [h, reduceCtorEq, false_and, exists_false, Bool.false_eq_true]
  · next x y h =>
    have finite : (∃ a b, x = a ∧ y = b ∧ a % C.n = r) ↔ x % C.n = r := by
      constructor
      · rintro ⟨_, _, rfl, rfl, result⟩
        exact result
      · exact fun ok => ⟨x, y, rfl, rfl, ok⟩
    simp only [h, beq_iff_eq, Option.some.injEq, Prod.mk.injEq, and_assoc, finite]

end Curve

def p256P : Nat := 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff
def p256N : Nat := 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551

/-- NIST P-256 (SP 800-186 §3.2.1.3), `a = -3`. -/
def p256 : Curve :=
  { p := p256P, n := p256N, a := p256P - 3
    b := 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b
    gx := 0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296
    gy := 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5 }

/-- FIPS 186-5 §6.4.2 on P-256 with a 256-bit digest `e`. -/
def ecdsaP256Verify (Q : Nat × Nat) (e r s : Nat) : Bool := p256.ecdsaVerify 256 Q e r s

/-- The encoding of the canonical five-member COSE_Key for 32-byte coordinates. -/
def es256Template (x y : List UInt8) : List UInt8 :=
  [0xA5, 0x01, 0x02, 0x03, 0x26, 0x20, 0x01, 0x21, 0x58, 0x20] ++ x ++ [0x22, 0x58, 0x20] ++ y

/-- Accept exactly the ES256 / EC2 / P-256 template characterized by
`PanZk.Passkey.es256Key_iff`. Optional map entries are outside this profile. -/
def es256Key (bs : List UInt8) : Option (Nat × Nat) :=
  let x := (bs.drop 10).take 32
  let y := bs.drop 45
  if x.length = 32 ∧ y.length = 32 ∧ bs = es256Template x y then
    some (beNat x, beNat y)
  else none

theorem es256Key_iff (bs : List UInt8) (qx qy : Nat) :
    es256Key bs = some (qx, qy) ↔
      ∃ x y : List UInt8, x.length = 32 ∧ y.length = 32 ∧ bs = es256Template x y ∧
        beNat x = qx ∧ beNat y = qy := by
  constructor
  · unfold es256Key
    dsimp only
    split
    · next ok =>
      intro h
      exact ⟨_, _, ok.1, ok.2.1, ok.2.2, Prod.mk.inj (Option.some.inj h)⟩
    · intro h
      cases h
  · rintro ⟨x, y, hx, hy, rfl, rfl, rfl⟩
    have getX : ((es256Template x y).drop 10).take 32 = x := by
      change ((x ++ [0x22, 0x58, 0x20]) ++ y).take 32 = x
      rw [List.append_assoc, ← hx, List.take_append_length]
    have getY : (es256Template x y).drop 45 = y := by
      have len : (es256Template x []).length = 45 := by
        simp only [es256Template, List.length_append, List.length_cons, List.length_nil, hx]
      change (([0xA5, 1, 2, 3, 0x26, 0x20, 1, 0x21, 0x58, 0x20] ++ x ++
        [0x22, 0x58, 0x20]) ++ y).drop 45 = y
      rw [← len, es256Template, List.append_nil, List.drop_append_length]
    simp only [es256Key, getX, getY, hx, hy, and_self, ↓reduceIte]

end Aurora.Protocol.CustodyAndSettlement.Passkey
end
