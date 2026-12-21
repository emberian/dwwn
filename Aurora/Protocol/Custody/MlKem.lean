module
/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.

The encapsulation algorithms are adapted from PqTlsn.Spec.MlKem and PqTlsn.Spec.Sha3.

MIT License

Copyright (c) 2026 ember arlynx

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

public import Aurora.Exec.KeccakBytes

/-!
# ML-KEM-1024 encapsulation for Authmesh

The caller supplies exactly 32 fresh, secret random bytes for FIPS 203 Algorithm 17.
This executable reference checks the encapsulation key before reducing any
coefficient. Use a hardened cryptographic backend for secret processing in production.

The cipher uses four polynomials per vector, η₁ = η₂ = 2, dᵤ = 11 and dᵥ = 5.
Matrix sampling squeezes further blocks only on demand and propagates exhaustion.
-/

set_option autoImplicit false

@[expose] public section

namespace Aurora.Protocol.CustodyAndSettlement.MlKem

open Aurora.Exec.KeccakDuplexMerkle

abbrev q : Nat := 3329
abbrev Zq := Fin q
abbrev Poly := Vector Zq 256
abbrev Bytes := List UInt8

/-- Two consecutive little-endian 12-bit coefficients occupy three bytes.
Keep the unreduced values for the FIPS 203 modulus check. -/
def raw12 (bs : ByteArray) (i : Nat) : Nat :=
  let off := 3 * (i / 2)
  let mid := (byteGetD bs (off + 1)).toNat
  if i % 2 = 0 then (byteGetD bs off).toNat + 256 * (mid % 16)
  else mid / 16 + 16 * (byteGetD bs (off + 2)).toNat

def Canonical (ek : Bytes) : Prop := ∀ i < 1024, raw12 ek.toByteArray i < q

def validKey (ek : Bytes) : Bool :=
  let bs := ek.toByteArray
  ek.length == 1568 && (List.range 1024).all fun i => decide (raw12 bs i < q)

theorem validKey_iff (ek : Bytes) : validKey ek = true ↔ ek.length = 1568 ∧ Canonical ek := by
  simp only [validKey, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, Canonical]

/-! ## FIPS 202

H uses the shared multi-block SHA3-256. G, the PRF and the matrix XOF absorb
exactly 64, 33 and 34 bytes. Their final padding bits are in lanes 8, 16 and 20.
-/

def squeeze (s : KState) (count : Nat) : Bytes :=
  let lanes := #[s.a00, s.a01, s.a02, s.a03, s.a04, s.a05, s.a06, s.a07,
    s.a08, s.a09, s.a10, s.a11, s.a12, s.a13, s.a14, s.a15, s.a16, s.a17,
    s.a18, s.a19, s.a20]
  (List.range count).map fun j =>
    ((lanes.getD (j / 8) 0) >>> UInt64.ofNat (8 * (j % 8))).toUInt8

def derive (ek coins : Bytes) : Bytes :=
  let h := hash256ToBytes (sha3_256Bytes ek.toByteArray)
  let s := absorbTailBytesLoop (coins.toByteArray ++ h) 0 0 64 zeroKState
  squeeze (keccakF1600 { s with a08 := 0x8000000000000006 }) 64

def prf (seed : Bytes) (nonce : Nat) : ByteArray :=
  let input := seed.toByteArray.push (UInt8.ofNat nonce)
  let s := absorbTailBytesLoop (input.push 0x1f) 0 0 34 zeroKState
  (squeeze (keccakF1600 { s with a16 := 0x8000000000000000 }) 128).toByteArray

/-- Each SHAKE128 block supplies 112 candidates. Preserve their order and
stop at exactly 256 accepted coefficients. -/
def sampleBlock (block : ByteArray) (acc : Array Zq) : Array Zq := Id.run do
  let mut a := acc
  for i in [:112] do
    if a.size = 256 then break
    let d := raw12 block i
    if hd : d < q then a := a.push ⟨d, hd⟩
  return a

def sampleNttLoop : Nat → KState → Array Zq → Option Poly
  | 0, _, _ => none
  | n+1, s, acc =>
    let a := sampleBlock (squeeze s 168).toByteArray acc
    if h : a.size = 256 then some ⟨a, h⟩
    else sampleNttLoop n (keccakF1600 s) a

/-- Entry (i,j) of Aᵀ uses the stream SHAKE128(ρ ‖ i ‖ j). -/
def sampleNtt (rho : ByteArray) (i j : Nat) : Option Poly :=
  let input := ((rho.push (UInt8.ofNat i)).push (UInt8.ofNat j)).push 0x1f
  let s := absorbTailBytesLoop input 0 0 35 zeroKState
  sampleNttLoop 64 (keccakF1600 { s with a20 := 0x8000000000000000 }) #[]

def matrixT (ek : Bytes) : Option (Vector (Vector Poly 4) 4) :=
  let rho := (ek.drop 1536).toByteArray
  (Vector.range 4).mapM fun i => (Vector.range 4).mapM (sampleNtt rho i)

/-- Algorithm 8 for η = 2 consumes a nibble per coefficient. -/
def noise (seed : Bytes) (nonce : Nat) : Poly :=
  let b := prf seed nonce
  Vector.ofFn fun i =>
    let v := (byteGetD b (i.val / 2)).toNat / 2 ^ (4 * (i.val % 2))
    let x := v % 2 + v / 2 % 2
    let y := v / 4 % 2 + v / 8 % 2
    Fin.ofNat q (x + q - y)

/-! ## FIPS 203 Algorithms 9–12 -/

/-- `BitRev7`. -/
def bitRev7 (i : Nat) : Nat := (List.range 7).foldl (fun acc j => acc + (i / 2 ^ j % 2) * 2 ^ (6 - j)) 0

/-- `ζ^e mod q` with `ζ = 17`. -/
def zetaPow (e : Nat) : Zq := Fin.ofNat q (17 ^ e)

def roots : Vector Zq 128 := Vector.ofFn fun i => zetaPow (bitRev7 i.val)
def gammas : Vector Zq 128 := Vector.ofFn fun i => zetaPow (2 * bitRev7 i.val + 1)

/-- One pass of Algorithm 9 with half-length `len`: block `b = p / (2 len)` uses
`zeta = ζ^BitRev7(128/len + b)`; `f[j] + zeta f[j + len]` and `f[j] - zeta f[j + len]`. -/
def nttLayer (len : Nat) (f : Poly) : Poly :=
  Vector.ofFn fun p =>
    let b := p.val / (2 * len)
    let j := p.val % (2 * len)
    let z := roots.getD (128 / len + b) 0
    if j < len then f[p] + z * f.getD (p.val + len) 0
    else f.getD (p.val - len) 0 - z * f[p]

/-- Algorithm 9. -/
def ntt (f : Poly) : Poly :=
  [128, 64, 32, 16, 8, 4, 2].foldl (fun g len => nttLayer len g) f

/-- One pass of Algorithm 10 with half-length `len`: block `b` uses
`zeta = ζ^BitRev7(256/len - 1 - b)`; `f[j] + f[j + len]` and `zeta (f[j + len] - f[j])`. -/
def invNttLayer (len : Nat) (f : Poly) : Poly :=
  Vector.ofFn fun p =>
    let b := p.val / (2 * len)
    let j := p.val % (2 * len)
    let z := roots.getD (256 / len - 1 - b) 0
    if j < len then f[p] + f.getD (p.val + len) 0
    else z * (f[p] - f.getD (p.val - len) 0)

/-- Algorithm 10, with the final multiplication by `3303 = 128⁻¹ mod q`. -/
def invNtt (f : Poly) : Poly :=
  ([2, 4, 8, 16, 32, 64, 128].foldl (fun g len => invNttLayer len g) f).map (· * 3303)

/-- Algorithm 12: `(a₀ + a₁X)(b₀ + b₁X) mod (X² - γ)`. -/
def baseCaseMultiply (a0 a1 b0 b1 gamma : Zq) : Zq × Zq :=
  (a0 * b0 + a1 * b1 * gamma, a0 * b1 + a1 * b0)

/-- `γ_i = ζ^(2 BitRev7(i) + 1)`. -/
def gamma (i : Nat) : Zq := gammas.getD i 0

/-- Algorithm 11: `MultiplyNTTs`. -/
def multiplyNtts (f g : Poly) : Poly :=
  Vector.ofFn fun p =>
    let i := p.val / 2
    let c := baseCaseMultiply (f.getD (2 * i) 0) (f.getD (2 * i + 1) 0)
      (g.getD (2 * i) 0) (g.getD (2 * i + 1) 0) (gamma i)
    if p.val % 2 = 0 then c.1 else c.2

def polyAdd (f g : Poly) : Poly := Vector.ofFn fun i => f[i] + g[i]

def dotNtt (a b : Vector Poly 4) : Poly :=
  (a.zipWith multiplyNtts b).foldl polyAdd (Vector.replicate 256 0)

/-- Compress and serialize a polynomial, least significant bit first. -/
def encode (d : Nat) (f : Poly) : Bytes :=
  let coeff := f.map fun x => (2 ^ (d + 1) * x.val + q) / (2 * q) % 2 ^ d
  (List.range (32*d)).map fun i =>
    UInt8.ofNat ((List.range 8).foldl (fun acc j =>
      let k := 8*i + j
      acc + ((coeff.getD (k / d) 0) / 2 ^ (k % d) % 2) * 2 ^ j) 0)

/-- Algorithm 14, with the transpose sampled before encryption. -/
def encrypt (ek coins seed : Bytes) (atRows : Vector (Vector Poly 4) 4) : Bytes :=
  let bs := ek.toByteArray
  let tHat : Vector Poly 4 := Vector.ofFn fun i =>
    Vector.ofFn fun j => Fin.ofNat q (raw12 bs (256 * i.val + j.val))
  let yHat := (Vector.range 4).map fun i => ntt (noise seed i)
  let u := atRows.mapIdx fun i row => polyAdd (invNtt (dotNtt row yHat)) (noise seed (4 + i))
  let msg := coins.toByteArray
  let mu : Poly := Vector.ofFn fun i =>
    let bit := (byteGetD msg (i.val / 8)).toNat / 2 ^ (i.val % 8) % 2
    if bit = 0 then 0 else 1665
  let v := polyAdd (polyAdd (invNtt (dotNtt tHat yHat)) (noise seed 8)) mu
  u.toList.flatMap (encode 11) ++ encode 5 v

/-- Deterministic FIPS 203 encapsulation with explicit random input.
Return the shared secret followed by the ciphertext. -/
def encaps1024 (ek coins : Bytes) : Option (Bytes × Bytes) :=
  if validKey ek && coins.length == 32 then
    (matrixT ek).map fun atRows =>
      let kr := derive ek coins
      (kr.take 32, encrypt ek coins (kr.drop 32) atRows)
  else none

theorem encaps1024_iff (ek coins secret ciphertext : Bytes) :
    encaps1024 ek coins = some (secret, ciphertext) ↔
    ek.length = 1568 ∧ Canonical ek ∧ coins.length = 32 ∧
    ∃ rows, matrixT ek = some rows ∧ secret = (derive ek coins).take 32 ∧
      ciphertext = encrypt ek coins ((derive ek coins).drop 32) rows := by
  unfold encaps1024
  split
  · rename_i h
    simp only [Bool.and_eq_true, validKey_iff, beq_iff_eq] at h
    obtain ⟨⟨he, hc⟩, hm⟩ := h
    simp only [he, hc, hm, true_and, Option.map_eq_some_iff, Prod.mk.injEq, eq_comm (a := secret),
      eq_comm (a := ciphertext)]
  · rename_i h
    simp only [Bool.and_eq_true, validKey_iff, beq_iff_eq] at h
    exact ⟨fun hf => (nomatch hf), fun ⟨he, hc, hm, _⟩ => (h ⟨⟨he, hc⟩, hm⟩).elim⟩

theorem encrypt_length (ek coins seed : Bytes) (rows : Vector (Vector Poly 4) 4) :
    (encrypt ek coins seed rows).length = 1568 := by
  simp only [encrypt, List.length_append, List.length_flatMap, encode, List.length_map,
    List.length_range, List.map_const', List.sum_replicate_nat, Vector.length_toList]

theorem derive_length (ek coins : Bytes) : (derive ek coins).length = 64 := by
  simp only [derive, squeeze, List.length_map, List.length_range]

theorem encaps1024_sound {ek coins secret ciphertext : Bytes}
    (h : encaps1024 ek coins = some (secret, ciphertext)) :
    ek.length = 1568 ∧ coins.length = 32 ∧ secret.length = 32 ∧
    ciphertext.length = 1568 ∧ Canonical ek := by
  obtain ⟨he, hc, hm, rows, _, hk, hct⟩ := (encaps1024_iff _ _ _ _).mp h
  refine ⟨he, hm, ?_, ?_, hc⟩
  · rw [hk, List.length_take, derive_length]
    rfl
  · rw [hct, encrypt_length]

end Aurora.Protocol.CustodyAndSettlement.MlKem
end
