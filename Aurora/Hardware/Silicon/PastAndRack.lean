module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.Syntax
public import Aurora.Hardware.Silicon.Arithmetic
public import Aurora.Hardware.Silicon.AnvilTimeline
public import Aurora.Proof.MBP
public import Aurora.Proof.JaggedLayout

public section
namespace Aurora.Hardware

open Aurora.Core
open Aurora.Core.Umem
open Aurora.Core.Syntax
open Aurora.Proof.MBP
open Aurora.Proof.JaggedLayout

/-! ## 3. Tri-Modal `PAST` (`Polymorphic Algebra Systolic Tile`) & In-Situ `FoldAcc` Tap -/

/-- Mode C1 61-bit Solinas prime $p_{61} = 2^{61} - 2^{54} + 1$. -/
@[expose] def p61 : Nat :=
  2 ^ 61 - 2 ^ 54 + 1

/-- 2-add multiplier-free Mode C1 Solinas fold reducing `lo + hi * 2^61` modulo `p61`:
since $2^{61} \equiv 2^{54} - 1 \pmod{p_{61}}$, computes `lo + (hi <<< 54) - hi` (`0` Barrett muls!). -/
@[expose] def solinasFoldP61 (lo hi : Nat) : Nat :=
  lo + (hi <<< 54) - hi

/-- **Mode C1 2-Add Solinas Fold Exactness (`solinasFoldP61_mod_eq`):**
For all `lo hi : Nat`, `(lo + (hi <<< 54) - hi) % p61 = (lo + hi * 2^61) % p61` (`0` Barrett multipliers!). -/
theorem solinasFoldP61_mod_eq (lo hi : Nat) :
    solinasFoldP61 lo hi % p61 = (lo + hi * 2 ^ 61) % p61 := by
  unfold solinasFoldP61 p61
  have hShift : hi <<< 54 = hi * 2 ^ 54 := Nat.shiftLeft_eq hi 54
  rw [hShift]
  have hEq : lo + hi * 2 ^ 61 = (lo + hi * 2 ^ 54 - hi) + hi * (2 ^ 61 - 2 ^ 54 + 1) := by
    have hPow54 : (2 ^ 54 : Nat) = 18014398509481984 := by decide
    have hPow61 : (2 ^ 61 : Nat) = 2305843009213693952 := by decide
    rw [hPow54, hPow61]
    omega
  rw [hEq, Nat.add_mul_mod_self_right]

/-- Mode A deterministic exact Kulisch fixed-point accumulator (`0` intermediate rounding drift). -/
structure KulischAcc where
  exactSum : Int
  deriving DecidableEq, Repr, Inhabited

/-- Exact Kulisch accumulator addition. -/
@[expose] def kulischAdd (a b : KulischAcc) : KulischAcc :=
  ⟨a.exactSum + b.exactSum⟩

/-- Exact Kulisch reduction over a tile stream of fixed-point products. -/
@[expose] def kulischReduce (xs : List Int) : KulischAcc :=
  ⟨xs.foldl (· + ·) 0⟩

private theorem foldl_int_add_shift (init : Int) :
    (xs : List Int) → xs.foldl (· + ·) init = init + xs.foldl (· + ·) 0
  | [] => (Int.add_zero init).symm
  | x :: rest => by
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_int_add_shift (init + x) rest, foldl_int_add_shift x rest, Int.add_assoc]

/-- **Mode A Kulisch Exact Order-Invariance (`kulisch_accum_comm_assoc`):**
Kulisch accumulation is strictly commutative and associative across parallel reduction trees,
guaranteeing `0` floating-point reassociation drift across heterogeneous chips. -/
theorem kulisch_accum_comm_assoc (a b c : KulischAcc) :
    kulischAdd a b = kulischAdd b a ∧
    kulischAdd (kulischAdd a b) c = kulischAdd a (kulischAdd b c) := by
  unfold kulischAdd
  exact ⟨congrArg KulischAcc.mk (Int.add_comm a.exactSum b.exactSum),
         congrArg KulischAcc.mk (Int.add_assoc a.exactSum b.exactSum c.exactSum)⟩

/-- Tree-split invariance of `kulischReduce`: splitting any tile stream into `xs ++ ys` yields the
exact same accumulated fixed-point sum. -/
theorem kulischReduce_append (xs ys : List Int) :
    kulischReduce (xs ++ ys) = kulischAdd (kulischReduce xs) (kulischReduce ys) := by
  unfold kulischReduce kulischAdd
  rw [List.foldl_append, foldl_int_add_shift]

/-! #### 3.1a Exact `8×8` `(8b×8b)` 2D Bit-Brick Array Algebra (`UInt64`, $\mathbb{F}_2[X]$ `CLMUL`, & `4×4` Quadrant Partitioning) -/

/-- Extract byte `i` (`0..7`) of natural number `a` (`(a / 2^(8*i)) % 256`). -/
@[expose] def byteSliceNat (a i : Nat) : Nat :=
  (a / 2 ^ (8 * i)) % 256

/-- Extract byte `i` (`0..7`) of a 64-bit operand `a : BitVec 64` as `UInt8`. -/
@[expose] def byteAt64 (a : BitVec 64) (i : Nat) : UInt8 :=
  UInt8.ofNat (byteSliceNat a.toNat i)

/-- Exact carryless polynomial product in $\mathbb{F}_2[X]$ over the low `w` bits of `y`:
`clmulNat w x y = ⨁_{k < w} (if y.testBit k then x <<< k else 0)`. -/
@[expose] def clmulNat : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | w + 1, x, y =>
    clmulNat w x y ^^^ (if y.testBit w then x <<< w else 0)

/-- Exact 8-bit carryless polynomial product in $\mathbb{F}_2[X]$ (`< 2^15 < 2^16`). -/
@[expose] def clmul8 (x y : Nat) : Nat :=
  clmulNat 8 x y

/-- Exact 64-bit carryless polynomial product in $\mathbb{F}_2[X]$. -/
@[expose] def clmul64 (a b : Nat) : Nat :=
  clmulNat 64 a b

/-- Single bi-modal `(8b×8b) → 16b` `PAST` bit-brick:
- `modeGf2 = false`: exact unsigned integer byte product `x * y`;
- `modeGf2 = true`: exact 8-bit carryless polynomial product `clmul8 x y` in $\mathbb{F}_2[X]$. -/
@[expose] def brick8x8 (modeGf2 : Bool) (x y : UInt8) : UInt16 :=
  if modeGf2 then
    UInt16.ofNat (clmul8 x.toNat y.toNat)
  else
    UInt16.ofNat (x.toNat * y.toNat)

/-- Helper XOR-summing `f 0 ^^^ f 1 ^^^ ... ^^^ f (n - 1)` over `Nat`. -/
@[expose] def xorRangeNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => xorRangeNat n f ^^^ f n

/-- Full `8×8` (`64`-brick) 2D `PAST` bit-brick array recombination:
- `modeGf2 = false`: integer sum `∑_{i<8} ∑_{j<8} (brick8x8 false a_i b_j) · 2^(8*(i+j))`;
- `modeGf2 = true`: carryless XOR sum `⨁_{i<8} ⨁_{j<8} ((brick8x8 true a_i b_j) <<< (8*(i+j)))`. -/
@[expose] def evalBitBrick8x8 (modeGf2 : Bool) (a b : BitVec 64) : Nat :=
  if modeGf2 then
    xorRangeNat 8 fun j =>
      xorRangeNat 8 fun i =>
        (brick8x8 true (byteAt64 a i) (byteAt64 b j)).toNat <<< (8 * (i + j))
  else
    (rtlSumGrid .hanCarlson 128 8 8 fun i j =>
      (brick8x8 false (byteAt64 a i) (byteAt64 b j)).toNat * 2 ^ (8 * (i + j))).toNat

/-- Evaluate one `4×4` (`16`-brick) integer quadrant anchored at byte offsets `(rowOff, colOff)`
within the `8×8` `PAST` brick array (`32b×32b` independent product per quadrant). -/
@[expose] def evalBitBrickQuad4x4 (a b : BitVec 64) (rowOff colOff : Nat) : Nat :=
  sumRangeNat 4 fun i =>
    sumRangeNat 4 fun j =>
      (brick8x8 false (byteAt64 a (rowOff + i)) (byteAt64 b (colOff + j))).toNat * 2 ^ (8 * (i + j))

/-- Evaluate the 8 diagonal `GF(2^8)` carryless bricks `(i = j, i < 8)` in parallel. -/
@[expose] def evalBitBrickDiagGf2_8 (a b : BitVec 64) (i : Fin 8) : UInt16 :=
  brick8x8 true (byteAt64 a i.val) (byteAt64 b i.val)

private theorem byteAt64_toNat (a : BitVec 64) (i : Nat) :
    (byteAt64 a i).toNat = byteSliceNat a.toNat i := by
  unfold byteAt64 byteSliceNat
  rw [UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))

private theorem sumRangeNat_congr {n : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < n → f i = g i) :
    sumRangeNat n f = sumRangeNat n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold sumRangeNat
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

private theorem sumRangeNat_mul_left (c : Nat) (n : Nat) (f : Nat → Nat) :
    sumRangeNat n (fun i => c * f i) = c * sumRangeNat n f := by
  induction n with
  | zero => simp [sumRangeNat]
  | succ m ih =>
    unfold sumRangeNat
    rw [ih, Nat.mul_add]

private theorem sumRangeNat_mul_right (n : Nat) (f : Nat → Nat) (c : Nat) :
    sumRangeNat n (fun i => f i * c) = sumRangeNat n f * c := by
  induction n with
  | zero => simp [sumRangeNat]
  | succ m ih =>
    unfold sumRangeNat
    rw [ih, Nat.add_mul]

private theorem sumRangeNat_byteDecomp (n a : Nat) :
    sumRangeNat n (fun i => byteSliceNat a i * 2 ^ (8 * i)) = a % 2 ^ (8 * n) := by
  induction n with
  | zero =>
    change 0 = a % 1
    exact (Nat.mod_one a).symm
  | succ m ih =>
    unfold sumRangeNat
    rw [ih]
    unfold byteSliceNat
    have hPow : 2 ^ (8 * (m + 1)) = 2 ^ (8 * m) * 256 := by
      have hMul : 8 * (m + 1) = 8 * m + 8 := by omega
      rw [hMul, Nat.pow_add]
    rw [hPow, Nat.mod_mul, Nat.mul_comm (2 ^ (8 * m)) ((a / 2 ^ (8 * m)) % 256)]

private theorem sumRangeNat_byteDecomp_shifted (off n a : Nat) :
    sumRangeNat n (fun i => byteSliceNat a (off + i) * 2 ^ (8 * i)) =
      (a / 2 ^ (8 * off)) % 2 ^ (8 * n) := by
  have hCong :
      sumRangeNat n (fun i => byteSliceNat a (off + i) * 2 ^ (8 * i)) =
      sumRangeNat n (fun i => byteSliceNat (a / 2 ^ (8 * off)) i * 2 ^ (8 * i)) := by
    apply sumRangeNat_congr
    intro i _
    unfold byteSliceNat
    have hExp : 8 * (off + i) = 8 * off + 8 * i := by omega
    rw [hExp, Nat.pow_add, Nat.div_div_eq_div_mul]
  rw [hCong, sumRangeNat_byteDecomp]

private theorem brick8x8_false_toNat (x y : UInt8) :
    (brick8x8 false x y).toNat = x.toNat * y.toNat := by
  unfold brick8x8
  simp only [Bool.false_eq_true, ↓reduceIte, UInt16.toNat_ofNat']
  have hx : x.toNat < 256 := x.toBitVec.isLt
  have hy : y.toNat < 256 := y.toBitVec.isLt
  have hProd : x.toNat * y.toNat < 2 ^ 16 := by
    have h1 : x.toNat ≤ 255 := by omega
    have h2 : y.toNat ≤ 255 := by omega
    have h3 : x.toNat * y.toNat ≤ 255 * 255 := Nat.mul_le_mul h1 h2
    omega
  exact Nat.mod_eq_of_lt hProd

/-- **Exact `8×8` Bit-Brick Integer Multiplication Recombination (`past_8x8_bricks_recombine_u64_mul_exact`):**
At `modeGf2 = false`, summing all `64` `(8b×8b)` bricks weighted by `2^(8*(i+j))` computes the
**exact** 128-bit integer product `a.toNat * b.toNat` over `Nat` for **every** pair of 64-bit
operands `a, b : BitVec 64`. -/
theorem past_8x8_bricks_recombine_u64_mul_exact (a b : BitVec 64) :
    evalBitBrick8x8 false a b = a.toNat * b.toNat := by
  unfold evalBitBrick8x8
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [rtlSumGrid_sound, BitVec.toNat_ofNat]
  have hInner : ∀ i, i < 8 →
      sumRangeNat 8 (fun j => (brick8x8 false (byteAt64 a i) (byteAt64 b j)).toNat * 2 ^ (8 * (i + j))) =
      (byteSliceNat a.toNat i * 2 ^ (8 * i)) *
        sumRangeNat 8 (fun j => byteSliceNat b.toNat j * 2 ^ (8 * j)) := by
    intro i _
    have hCong :
        sumRangeNat 8 (fun j => (brick8x8 false (byteAt64 a i) (byteAt64 b j)).toNat * 2 ^ (8 * (i + j))) =
        sumRangeNat 8 (fun j => (byteSliceNat a.toNat i * 2 ^ (8 * i)) * (byteSliceNat b.toNat j * 2 ^ (8 * j))) := by
      apply sumRangeNat_congr
      intro j _
      rw [brick8x8_false_toNat, byteAt64_toNat, byteAt64_toNat]
      have hPow : 2 ^ (8 * (i + j)) = 2 ^ (8 * i) * 2 ^ (8 * j) := by
        have hE : 8 * (i + j) = 8 * i + 8 * j := by omega
        rw [hE, Nat.pow_add]
      rw [hPow]
      ac_rfl
    rw [hCong, sumRangeNat_mul_left]
  rw [sumRangeNat_congr hInner, sumRangeNat_mul_right,
      sumRangeNat_byteDecomp 8 a.toNat, sumRangeNat_byteDecomp 8 b.toNat,
      Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt]
  have h := Nat.mul_lt_mul_of_lt_of_lt a.isLt b.isLt
  rw [← Nat.pow_add] at h
  exact Nat.mod_eq_of_lt h

private theorem nat_xor_shiftLeft_distrib (a b s : Nat) :
    (a ^^^ b) <<< s = (a <<< s) ^^^ (b <<< s) := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_xor, Nat.testBit_shiftLeft]
  by_cases h : k ≥ s
  · simp [h]
  · simp [h]

private theorem nat_shiftLeft_shiftLeft (a s₁ s₂ : Nat) :
    (a <<< s₁) <<< s₂ = a <<< (s₁ + s₂) := by
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mul_assoc, ← Nat.pow_add]

private theorem clmulNat_lt (w m x y : Nat) (hx : x < 2 ^ m) :
    clmulNat w x y < 2 ^ (m + w) := by
  induction w with
  | zero =>
    unfold clmulNat
    exact Nat.two_pow_pos (m + 0)
  | succ k ih =>
    unfold clmulNat
    have hLeft : clmulNat k x y < 2 ^ (m + (k + 1)) :=
      Nat.lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by omega))
    have hRight : (if y.testBit k then x <<< k else 0) < 2 ^ (m + (k + 1)) := by
      cases y.testBit k
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.two_pow_pos _
      · simp only [↓reduceIte, Nat.shiftLeft_eq]
        have h1 : x * 2 ^ k < 2 ^ m * 2 ^ k := Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos k)
        rw [← Nat.pow_add] at h1
        exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
    exact Nat.xor_lt_two_pow hLeft hRight

private theorem brick8x8_true_toNat (x y : UInt8) :
    (brick8x8 true x y).toNat = clmul8 x.toNat y.toNat := by
  unfold brick8x8
  simp only [↓reduceIte, UInt16.toNat_ofNat']
  have hx : x.toNat < 2 ^ 8 := x.toBitVec.isLt
  exact Nat.mod_eq_of_lt (clmulNat_lt 8 8 x.toNat y.toNat hx)

private theorem clmulNat_xor_left (w x₁ x₂ y : Nat) :
    clmulNat w (x₁ ^^^ x₂) y = clmulNat w x₁ y ^^^ clmulNat w x₂ y := by
  induction w with
  | zero => simp [clmulNat]
  | succ k ih =>
    unfold clmulNat
    rw [ih]
    cases y.testBit k
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.xor_zero]
    · simp only [↓reduceIte, nat_xor_shiftLeft_distrib]
      apply Nat.eq_of_testBit_eq
      intro t
      simp only [Nat.testBit_xor]
      cases (clmulNat k x₁ y).testBit t <;> cases (clmulNat k x₂ y).testBit t <;>
        cases (x₁ <<< k).testBit t <;> cases (x₂ <<< k).testBit t <;> rfl

private theorem clmulNat_shiftLeft_left (w x s y : Nat) :
    clmulNat w (x <<< s) y = (clmulNat w x y) <<< s := by
  induction w with
  | zero => simp [clmulNat]
  | succ k ih =>
    unfold clmulNat
    rw [ih, nat_xor_shiftLeft_distrib]
    cases y.testBit k
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_shiftLeft]
    · simp only [↓reduceIte, nat_shiftLeft_shiftLeft, Nat.add_comm s k]

private theorem clmulNat_add_width (w₁ w₂ x y : Nat) :
    clmulNat (w₁ + w₂) x y = clmulNat w₁ x y ^^^ ((clmulNat w₂ x (y >>> w₁)) <<< w₁) := by
  induction w₂ with
  | zero => simp [clmulNat]
  | succ k ih =>
    have hStep : w₁ + (k + 1) = (w₁ + k) + 1 := by omega
    rw [hStep]
    change clmulNat (w₁ + k) x y ^^^ (if y.testBit (w₁ + k) then x <<< (w₁ + k) else 0) =
      clmulNat w₁ x y ^^^ ((clmulNat k x (y >>> w₁) ^^^ (if (y >>> w₁).testBit k then x <<< k else 0)) <<< w₁)
    rw [ih, nat_xor_shiftLeft_distrib, Nat.xor_assoc]
    have hBit : (y >>> w₁).testBit k = y.testBit (w₁ + k) := by
      rw [Nat.testBit_shiftRight]
    rw [hBit]
    cases y.testBit (w₁ + k)
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_shiftLeft]
    · simp only [↓reduceIte, nat_shiftLeft_shiftLeft, Nat.add_comm k w₁]

private theorem clmulNat_mod_right (w x y : Nat) :
    clmulNat w x (y % 2 ^ w) = clmulNat w x y := by
  suffices ∀ k, k ≤ w → clmulNat k x (y % 2 ^ w) = clmulNat k x y from this w (Nat.le_refl w)
  intro k
  induction k with
  | zero => intro _; rfl
  | succ j ih =>
    intro hLe
    unfold clmulNat
    rw [ih (by omega), Nat.testBit_mod_two_pow]
    have hLt : decide (j < w) = true := decide_eq_true (by omega)
    rw [hLt, Bool.true_and]

private theorem xorRangeNat_congr {n : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < n → f i = g i) :
    xorRangeNat n f = xorRangeNat n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold xorRangeNat
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

private theorem xorRangeNat_shiftLeft (n s : Nat) (f : Nat → Nat) :
    (xorRangeNat n f) <<< s = xorRangeNat n (fun i => f i <<< s) := by
  induction n with
  | zero => simp [xorRangeNat]
  | succ m ih =>
    unfold xorRangeNat
    rw [nat_xor_shiftLeft_distrib, ih]

private theorem clmulNat_xorRange_left (w n : Nat) (f : Nat → Nat) (y : Nat) :
    clmulNat w (xorRangeNat n f) y = xorRangeNat n (fun i => clmulNat w (f i) y) := by
  induction n with
  | zero =>
    unfold xorRangeNat
    induction w with
    | zero => rfl
    | succ k ih =>
      unfold clmulNat
      rw [ih]
      cases y.testBit k <;> simp
  | succ m ih =>
    unfold xorRangeNat
    rw [clmulNat_xor_left, ih]

private theorem xorRangeNat_byteDecomp (n a : Nat) :
    xorRangeNat n (fun i => byteSliceNat a i <<< (8 * i)) = a % 2 ^ (8 * n) := by
  induction n with
  | zero =>
    change 0 = a % 1
    exact (Nat.mod_one a).symm
  | succ m ih =>
    unfold xorRangeNat
    rw [ih]
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
    by_cases h1 : t < 8 * m
    · have h2 : t < 8 * (m + 1) := by omega
      have hGe : ¬ (t ≥ 8 * m) := by omega
      simp [h1, h2, hGe]
    · by_cases h2 : t < 8 * (m + 1)
      · have hGe : t ≥ 8 * m := by omega
        have hSub : t - 8 * m < 8 := by omega
        simp only [h1, decide_false, Bool.false_and, hGe, decide_true, Bool.true_and, h2,
          Bool.false_xor]
        unfold byteSliceNat
        have hDiv : a / 2 ^ (8 * m) = a >>> (8 * m) := (Nat.shiftRight_eq_div_pow a (8 * m)).symm
        rw [hDiv, show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow,
            decide_eq_true hSub, Bool.true_and, Nat.testBit_shiftRight]
        have hAdd : 8 * m + (t - 8 * m) = t := by omega
        rw [hAdd]
      · have hGe : t ≥ 8 * m := by omega
        have hNotSub : ¬ (t - 8 * m < 8) := by omega
        simp only [h1, decide_false, Bool.false_and, hGe, decide_true, Bool.true_and, h2,
          Bool.false_xor]
        unfold byteSliceNat
        rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow,
            decide_eq_false hNotSub, Bool.false_and]

private theorem clmulNat_byte_split_right (n x y : Nat) :
    clmulNat (8 * n) x y =
      xorRangeNat n (fun j => clmul8 x (byteSliceNat y j) <<< (8 * j)) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have hMul : 8 * (m + 1) = 8 * m + 8 := by omega
    rw [hMul, clmulNat_add_width (8 * m) 8 x y, ih]
    change xorRangeNat m (fun j => clmul8 x (byteSliceNat y j) <<< (8 * j)) ^^^
        (clmulNat 8 x (y >>> (8 * m)) <<< (8 * m)) =
      xorRangeNat m (fun j => clmul8 x (byteSliceNat y j) <<< (8 * j)) ^^^
        (clmul8 x (byteSliceNat y m) <<< (8 * m))
    have hShift : y >>> (8 * m) = y / 2 ^ (8 * m) := Nat.shiftRight_eq_div_pow y (8 * m)
    have hMod : clmulNat 8 x (y >>> (8 * m)) = clmul8 x (byteSliceNat y m) := by
      unfold clmul8 byteSliceNat
      rw [hShift, ← clmulNat_mod_right 8 x (y / 2 ^ (8 * m))]
    rw [hMod]

/-- **Exact `8×8` Bit-Brick Carryless $\mathbb{F}_2[X]$ Recombination (`past_8x8_bricks_recombine_gf2_clmul_exact`):**
At `modeGf2 = true`, XOR-summing all `64` `(8b×8b)` carryless bricks shifted by `8*(i+j)` computes
the **exact** 128-bit carryless polynomial product `clmul64 a.toNat b.toNat` in $\mathbb{F}_2[X]$
for **every** pair of 64-bit operands `a, b : BitVec 64`. -/
theorem past_8x8_bricks_recombine_gf2_clmul_exact (a b : BitVec 64) :
    evalBitBrick8x8 true a b = clmul64 a.toNat b.toNat := by
  unfold evalBitBrick8x8 clmul64
  simp only [↓reduceIte]
  change (xorRangeNat 8 fun j =>
      xorRangeNat 8 fun i => (brick8x8 true (byteAt64 a i) (byteAt64 b j)).toNat <<< (8 * (i + j))) =
    clmulNat (8 * 8) a.toNat b.toNat
  rw [clmulNat_byte_split_right 8 a.toNat b.toNat]
  apply xorRangeNat_congr
  intro j _
  have hA : a.toNat = xorRangeNat 8 (fun i => byteSliceNat a.toNat i <<< (8 * i)) := by
    rw [xorRangeNat_byteDecomp 8 a.toNat, Nat.mod_eq_of_lt a.isLt]
  have hRhs :
      clmul8 a.toNat (byteSliceNat b.toNat j) <<< (8 * j) =
      clmul8 (xorRangeNat 8 (fun i => byteSliceNat a.toNat i <<< (8 * i)))
        (byteSliceNat b.toNat j) <<< (8 * j) :=
    congrArg (fun z => clmul8 z (byteSliceNat b.toNat j) <<< (8 * j)) hA
  rw [hRhs]
  unfold clmul8
  rw [clmulNat_xorRange_left, xorRangeNat_shiftLeft]
  apply xorRangeNat_congr
  intro i _
  rw [brick8x8_true_toNat, byteAt64_toNat, byteAt64_toNat,
      clmulNat_shiftLeft_left, nat_shiftLeft_shiftLeft]
  unfold clmul8
  have hExp : 8 * i + 8 * j = 8 * (i + j) := by omega
  rw [hExp]

/-- **Dual Independent `32b×32b` `4×4`-Quadrant Partition & 8-Way Diagonal `GF(2^8)` Exactness
(`past_8x8_quadrants_dual_32x32_and_diag_gf2_8_exact`):**
1. Partitioning the `8×8` brick array into `4×4` quadrants `(0,0)` (`loLo`) and `(4,4)` (`hiHi`)
   computes **two independent `32b×32b` integer products simultaneously** (`aLo * bLo` and
   `aHi * bHi`) with zero cross-quadrant interference, and all four `4×4` quadrants recombine to
   `a.toNat * b.toNat`;
2. Along the diagonal `(i = j, i : Fin 8)` at `modeGf2 = true`, the 8 bricks compute 8
   independent parallel `GF(2^8)` carryless products `clmul8 a_i b_i`. -/
theorem past_8x8_quadrants_dual_32x32_and_diag_gf2_8_exact (a b : BitVec 64) :
    let aLo := a.toNat % 2 ^ 32
    let aHi := a.toNat / 2 ^ 32
    let bLo := b.toNat % 2 ^ 32
    let bHi := b.toNat / 2 ^ 32
    evalBitBrickQuad4x4 a b 0 0 = aLo * bLo ∧
    evalBitBrickQuad4x4 a b 4 4 = aHi * bHi ∧
    evalBitBrickQuad4x4 a b 0 0 +
      (evalBitBrickQuad4x4 a b 0 4 + evalBitBrickQuad4x4 a b 4 0) * 2 ^ 32 +
      evalBitBrickQuad4x4 a b 4 4 * 2 ^ 64 = a.toNat * b.toNat ∧
    (∀ i : Fin 8,
      (evalBitBrickDiagGf2_8 a b i).toNat =
        clmul8 (byteSliceNat a.toNat i.val) (byteSliceNat b.toNat i.val)) := by
  intro aLo aHi bLo bHi
  have hQuad : ∀ ro co,
      evalBitBrickQuad4x4 a b ro co =
      ((a.toNat / 2 ^ (8 * ro)) % 2 ^ 32) * ((b.toNat / 2 ^ (8 * co)) % 2 ^ 32) := by
    intro ro co
    unfold evalBitBrickQuad4x4
    have hInner : ∀ i, i < 4 →
        sumRangeNat 4 (fun j =>
          (brick8x8 false (byteAt64 a (ro + i)) (byteAt64 b (co + j))).toNat * 2 ^ (8 * (i + j))) =
        (byteSliceNat a.toNat (ro + i) * 2 ^ (8 * i)) *
          sumRangeNat 4 (fun j => byteSliceNat b.toNat (co + j) * 2 ^ (8 * j)) := by
      intro i _
      have hCong :
          sumRangeNat 4 (fun j =>
            (brick8x8 false (byteAt64 a (ro + i)) (byteAt64 b (co + j))).toNat * 2 ^ (8 * (i + j))) =
          sumRangeNat 4 (fun j =>
            (byteSliceNat a.toNat (ro + i) * 2 ^ (8 * i)) * (byteSliceNat b.toNat (co + j) * 2 ^ (8 * j))) := by
        apply sumRangeNat_congr
        intro j _
        rw [brick8x8_false_toNat, byteAt64_toNat, byteAt64_toNat]
        have hPow : 2 ^ (8 * (i + j)) = 2 ^ (8 * i) * 2 ^ (8 * j) := by
          have hE : 8 * (i + j) = 8 * i + 8 * j := by omega
          rw [hE, Nat.pow_add]
        rw [hPow]
        ac_rfl
      rw [hCong, sumRangeNat_mul_left]
    rw [sumRangeNat_congr hInner, sumRangeNat_mul_right,
        sumRangeNat_byteDecomp_shifted ro 4 a.toNat,
        sumRangeNat_byteDecomp_shifted co 4 b.toNat]
  have haHiLt : aHi < 2 ^ 32 := by
    dsimp only [aHi]
    have hLt := a.isLt
    have hSplit : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
    rw [hSplit] at hLt
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr hLt
  have hbHiLt : bHi < 2 ^ 32 := by
    dsimp only [bHi]
    have hLt := b.isLt
    have hSplit : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
    rw [hSplit] at hLt
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr hLt
  have hQ00 : evalBitBrickQuad4x4 a b 0 0 = aLo * bLo := by
    rw [hQuad 0 0]; simp [aLo, bLo]
  have hQ44 : evalBitBrickQuad4x4 a b 4 4 = aHi * bHi := by
    rw [hQuad 4 4]
    simp [aHi, bHi, Nat.mod_eq_of_lt haHiLt, Nat.mod_eq_of_lt hbHiLt]
  have hQ04 : evalBitBrickQuad4x4 a b 0 4 = aLo * bHi := by
    rw [hQuad 0 4]
    simp [aLo, bHi, Nat.mod_eq_of_lt hbHiLt]
  have hQ40 : evalBitBrickQuad4x4 a b 4 0 = aHi * bLo := by
    rw [hQuad 4 0]
    simp [aHi, bLo, Nat.mod_eq_of_lt haHiLt]
  refine ⟨hQ00, hQ44, ?_, ?_⟩
  · rw [hQ00, hQ04, hQ40, hQ44]
    have haDecomp : a.toNat = aLo + aHi * 2 ^ 32 := by
      have h := Nat.div_add_mod a.toNat (2 ^ 32)
      dsimp only [aLo, aHi]
      rw [Nat.mul_comm] at h
      omega
    have hbDecomp : b.toNat = bLo + bHi * 2 ^ 32 := by
      have h := Nat.div_add_mod b.toNat (2 ^ 32)
      dsimp only [bLo, bHi]
      rw [Nat.mul_comm] at h
      omega
    have hPow64 : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
    have hMul : a.toNat * b.toNat = (aLo + aHi * 2 ^ 32) * (bLo + bHi * 2 ^ 32) := by
      rw [← haDecomp, ← hbDecomp]
    rw [hMul, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul, hPow64]
    have e1 : aLo * (bHi * 2 ^ 32) = (aLo * bHi) * 2 ^ 32 := by ac_rfl
    have e2 : aHi * 2 ^ 32 * bLo = (aHi * bLo) * 2 ^ 32 := by ac_rfl
    have e3 : aHi * 2 ^ 32 * (bHi * 2 ^ 32) = (aHi * bHi) * (2 ^ 32 * 2 ^ 32) := by ac_rfl
    rw [e1, e2, e3]
    omega
  · intro i
    unfold evalBitBrickDiagGf2_8
    rw [brick8x8_true_toNat, byteAt64_toNat, byteAt64_toNat]

/-- Exact 32-wide integer dot product over doubled `E2M1` signed micro-block lanes (`[-12, +12]`). -/
@[expose] def microBlockDot : List (Int × Int) → Int
  | [] => 0
  | (a, b) :: rest => a * b + microBlockDot rest

private theorem int_mul_bound_144 (a b : Int)
    (haLo : -12 ≤ a) (haHi : a ≤ 12) (hbLo : -12 ≤ b) (hbHi : b ≤ 12) :
    -144 ≤ a * b ∧ a * b ≤ 144 := by
  have h1 : 0 ≤ (12 - a) * (12 - b) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (12 + a) * (12 + b) := Int.mul_nonneg (by omega) (by omega)
  have h3 : 0 ≤ (12 - a) * (12 + b) := Int.mul_nonneg (by omega) (by omega)
  have h4 : 0 ≤ (12 + a) * (12 - b) := Int.mul_nonneg (by omega) (by omega)
  have e1 : (12 - a) * (12 - b) = 144 - 12 * a - 12 * b + a * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have e2 : (12 + a) * (12 + b) = 144 + 12 * a + 12 * b + a * b := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have e3 : (12 - a) * (12 + b) = 144 - 12 * a + 12 * b - a * b := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]; omega
  have e4 : (12 + a) * (12 - b) = 144 + 12 * a - 12 * b - a * b := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub]; omega
  omega

private theorem microBlockDot_bound :
    (lanes : List (Int × Int)) →
    (∀ p, p ∈ lanes → -12 ≤ p.1 ∧ p.1 ≤ 12 ∧ -12 ≤ p.2 ∧ p.2 ≤ 12) →
    -(144 * (lanes.length : Int)) ≤ microBlockDot lanes ∧
      microBlockDot lanes ≤ 144 * (lanes.length : Int)
  | [], _ => ⟨by decide, by decide⟩
  | (a, b) :: rest, hLanes => by
    have hHead := hLanes (a, b) (.head _)
    have hProd := int_mul_bound_144 a b hHead.1 hHead.2.1 hHead.2.2.1 hHead.2.2.2
    have hTail := microBlockDot_bound rest (fun p hp => hLanes p (.tail _ hp))
    unfold microBlockDot
    simp only [List.length_cons]
    omega

/-- **Exact 14-Bit `MXFP4` Micro-Block No-Overflow Bound (`past_mxfp4_microblock_no_overflow`):**
Every 32-wide dot product of doubled `E2M1` signed lanes (`[-12, +12]`) satisfies
`-4608 ≤ microBlockDot lanes ≤ 4608` with `32 * 12 * 12 = 4608 < 2^13 = 8192`, fitting strictly
inside a 14-bit signed two's-complement micro-block accumulator with zero overflow, and column-edge
64-bit `Windowed-Ziv` accumulation stays exact within `2^53`! -/
theorem past_mxfp4_microblock_no_overflow (lanes : List (Int × Int))
    (hLen : lanes.length ≤ 32)
    (hRange : ∀ p : Int × Int, p ∈ lanes → -12 ≤ p.1 ∧ p.1 ≤ 12 ∧ -12 ≤ p.2 ∧ p.2 ≤ 12) :
    -4608 ≤ microBlockDot lanes ∧
    microBlockDot lanes ≤ 4608 ∧
    32 * 12 * 12 = 4608 ∧
    4608 < (2 ^ 13 : Nat) ∧
    (pastBitBrickSchedule .modeA_mxfp4).mxfp4MicroBlocks * 32 =
      (pastBitBrickSchedule .modeA_mxfp4).activeBricks * 4 := by
  have hB := microBlockDot_bound lanes hRange
  have hLenInt : (lanes.length : Int) ≤ 32 := Int.ofNat_le.mpr hLen
  refine ⟨by omega, by omega, by decide, by decide, by decide⟩

/-- Column-edge 64-bit `Windowed-Ziv` exact accumulator receiving signed 14-bit micro-block sums
within `[-4608, +4608]` (`0` mantissa rounding up to `2^39` micro-blocks `< 2^53`). -/
@[expose] def windowedZivAccum (blocks : List Int) : KulischAcc :=
  kulischReduce blocks

/-- **Column-Edge 64-Bit `Windowed-Ziv` Exactness (`past_windowed_ziv_exact_within_53b`):**
Summing `n ≤ 2^39` micro-blocks bounded in `[-4608, +4608]` stays strictly below `2^53`
(`2^39 * 4608 < 2^53`) with exact commutativity and associativity (`0` cross-chip rounding drift). -/
theorem past_windowed_ziv_exact_within_53b (blocks : List Int)
    (hCount : blocks.length ≤ 2 ^ 39)
    (hBound : ∀ b : Int, b ∈ blocks → -4608 ≤ b ∧ b ≤ 4608) :
    -(2 ^ 53 : Int) < (windowedZivAccum blocks).exactSum ∧
    (windowedZivAccum blocks).exactSum < (2 ^ 53 : Int) := by
  have hSum : ∀ bs : List Int, (∀ b, b ∈ bs → -4608 ≤ b ∧ b ≤ 4608) →
      -(4608 * (bs.length : Int)) ≤ (kulischReduce bs).exactSum ∧
        (kulischReduce bs).exactSum ≤ 4608 * (bs.length : Int) := by
    intro bs
    induction bs with
    | nil =>
      intro _
      exact ⟨by decide, by decide⟩
    | cons x xs ih =>
      intro hAll
      have hx := hAll x (.head _)
      have hRest := ih (fun y hy => hAll y (.tail _ hy))
      have hSplit : (kulischReduce (x :: xs)).exactSum = x + (kulischReduce xs).exactSum := by
        unfold kulischReduce
        simp only [List.foldl_cons, Int.zero_add]
        exact foldl_int_add_shift x xs
      rw [hSplit]
      simp only [List.length_cons]
      omega
  have hB := hSum blocks hBound
  have hLenInt : (blocks.length : Int) ≤ (2 ^ 39 : Nat) := Int.ofNat_le.mpr hCount
  have hPow39 : ((2 ^ 39 : Nat) : Int) = 549755813888 := by decide
  have hPow53 : (2 ^ 53 : Int) = 9007199254740992 := by decide
  unfold windowedZivAccum
  rw [hPow39] at hLenInt
  rw [hPow53]
  omega

/-- Montgomery numerator, before exact division and conditional subtraction. -/
@[expose] def montgomeryReduceNum (t q mInv rRadix : Nat) : Nat :=
  t + ((t * mInv) % rRadix) * q

theorem montgomeryReduceNum_divisible (t q mInv rRadix : Nat)
    (hInv : (q * mInv + 1) % rRadix = 0) :
    montgomeryReduceNum t q mInv rRadix % rRadix = 0 := by
  unfold montgomeryReduceNum
  have hMod : (t + ((t * mInv) % rRadix) * q) % rRadix = (t + (t * mInv) * q) % rRadix := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  rw [hMod]
  have hFactor : t + t * mInv * q = t * (q * mInv + 1) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm q mInv, Nat.mul_assoc, Nat.add_comm]
  rw [hFactor, Nat.mul_mod, hInv, Nat.mul_zero, Nat.zero_mod]

/-- A row selects one of two independent RNS lanes. Phase 0 issues a*b on
the diagonal. Phase 1 routes the low half of t into the inverse multiply on
the diagonal and forwards m to the other quadrant in that row for m*q.
This assumes two combinational multiplier delays in the reduction cycle and
independent operand routing. Shared row/column broadcasts alone do not suffice. -/
inductive MontOp where
  | idle | product | inverse | correction
  deriving DecidableEq, Repr

@[expose] def montQuadrant (phase row col : Fin 2) : MontOp :=
  if phase = 0 then (if row = col then .product else .idle)
  else if row = col then .inverse else .correction

@[expose] def montBricks (phase : Fin 2) : Nat :=
  16 * ([montQuadrant phase 0 0, montQuadrant phase 0 1, montQuadrant phase 1 0,
         montQuadrant phase 1 1].filter (· != .idle)).length

structure MontLane where
  a : BitVec 30
  b : BitVec 30
  q : BitVec 30
  inv : BitVec 32

/-- Local coordinates in an independently driven 4-by-4 quadrant. -/
@[expose] def quadMul (x y : Nat) : Nat :=
  evalBitBrickQuad4x4 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) 0 0

private theorem quadMul_eq (x y : Nat) :
    quadMul x y = (x % 2^32) * (y % 2^32) := by
  have h := (past_8x8_quadrants_dual_32x32_and_diag_gf2_8_exact
    (BitVec.ofNat 64 x) (BitVec.ofNat 64 y)).1
  have small : ∀ z : Nat, (z % 2^64) % 2^32 = z % 2^32 :=
    fun z => Nat.mod_mod_of_dvd z (by decide)
  simpa only [quadMul, BitVec.toNat_ofNat, small] using h

@[expose] def runMontOp (lane : MontLane) (t m : Nat) : MontOp → Nat
  | .idle => 0
  | .product => quadMul lane.a.toNat lane.b.toNat
  | .inverse => quadMul t lane.inv.toNat % 2^32
  | .correction => quadMul m lane.q.toNat

@[expose] def montTileNumerator (lanes : Fin 2 → MontLane) (row : Fin 2) : Nat :=
  let issue := runMontOp (lanes row)
  let t := issue 0 0 (montQuadrant 0 row row)
  let m := issue t 0 (montQuadrant 1 row row)
  t + issue t m (montQuadrant 1 row (if row = 0 then 1 else 0))

theorem montTileNumerator_exact (lanes : Fin 2 → MontLane) (row : Fin 2) :
    let x := lanes row
    montTileNumerator lanes row =
      montgomeryReduceNum (x.a.toNat * x.b.toNat) x.q.toNat x.inv.toNat (2^32) := by
  intro x
  have hc : row ≠ (if row = 0 then 1 else 0 : Fin 2) := by
    split <;> omega
  have small : ∀ z : BitVec 30, z.toNat % 2^32 = z.toNat := fun z =>
    Nat.mod_eq_of_lt (Nat.lt_trans z.isLt (by decide))
  have mul : ∀ u v : Nat, ((u % 2^32) * (v % 2^32)) % 2^32 = u*v % 2^32 :=
    fun u v => (Nat.mul_mod u v _).symm
  simp only [montTileNumerator, montQuadrant, hc, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
    runMontOp, quadMul_eq, Nat.mod_mod, small, mul, x, montgomeryReduceNum]

theorem montTileNumerator_divisible (lanes : Fin 2 → MontLane) (row : Fin 2)
    (h : ((lanes row).q.toNat * (lanes row).inv.toNat + 1) % 2^32 = 0) :
    montTileNumerator lanes row % 2^32 = 0 := by
  rw [montTileNumerator_exact]
  exact montgomeryReduceNum_divisible _ _ _ _ h

/-- Slot = (cycle, tile). The two-tile pipeline pins the phases to different tiles. -/
@[expose] def montSlot (pair : Bool) (job : Nat) (phase : Fin 2) : Nat × Nat :=
  if pair then (job + phase.val, phase.val) else (2*job + phase.val, 0)

theorem past_rns30_montgomery_tessellation (pair : Bool) (job k : Nat) (p r : Fin 2) :
    montBricks 0 = (pastBitBrickSchedule .modeC2_rns30_mont).activeBricks ∧
    montBricks 0 = 32 ∧ montBricks 1 = 64 ∧
    (montSlot pair job 1).1 = (montSlot pair job 0).1 + 1 ∧
    (montSlot pair (job+1) 0).1 = (montSlot pair job 0).1 + (if pair then 1 else 2) ∧
    (montSlot pair job p = montSlot pair k r → job = k ∧ p = r) := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩
  · cases pair <;> simp [montSlot]
  · cases pair <;> simp [montSlot] <;> omega
  · cases pair <;> simp only [montSlot, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] <;> omega

theorem mont_single_tile_ii1_overbooks :
    montBricks 0 + montBricks 1 = 96 ∧ 64 < montBricks 0 + montBricks 1 := by decide

/-- Product of multilinear equality factors for a Boolean index, low bit first. -/
@[expose] def eqKernel : List Int → Nat → Int
  | [], _ => 1
  | r :: rs, i => (if i % 2 = 0 then 1-r else r) * eqKernel rs (i/2)

@[expose] def eqTensorFold (rs weights : List Int) : Int :=
  (weights.zipIdx.map fun (w,i) => w * eqKernel rs i).sum

theorem eqTensorFold_constant (r : Int) : eqTensorFold [r] [1,1] = 1 := by
  change (1 * ((1-r)*1) + (1 * (r*1) + 0) : Int) = 1
  simp

theorem eqTensorFold_two_coordinates :
    eqTensorFold [0,1] [3,5,7,11] = 7 ∧ eqTensorFold [1,0] [3,5,7,11] = 5 := by decide

structure PastTileState where
  dmaTrace : List (Int × Nat)
  gemmAcc : KulischAcc
  foldAcc : Option Int
  deriving DecidableEq, Repr, Inhabited

@[expose] def PastTileState.hbmWeightReads (s : PastTileState) := s.dmaTrace.length
@[expose] def PastTileState.sramWeights (s : PastTileState) := s.dmaTrace.map Prod.fst

/-- One transfer event with payload and source index per imported word. -/
@[expose] def dmaLoadWeightTile (weights : List Int) : PastTileState :=
  ⟨weights.zipIdx, ⟨0⟩, none⟩

@[expose] def microphase1ForwardGemm (s : PastTileState) (scale : Int) : PastTileState :=
  { s with gemmAcc := kulischReduce (s.sramWeights.map (· * scale)) }

@[expose] def microphase2EqFoldTap (s : PastTileState) (rs : List Int) : PastTileState :=
  let value := if s.sramWeights.length = 2^rs.length then some (eqTensorFold rs s.sramWeights) else none
  { s with foldAcc := value }

@[expose] def runTwoMicrophasePastPass {k b : Nat}
    (P : F2Mat b k) (M : F2Mat k k) (A : F2Mat k b)
    (weights : List Int) (scale : Int) (rs : List Int) : Option PastTileState :=
  if checkZeroBankConflict P M A then
    some (microphase2EqFoldTap (microphase1ForwardGemm (dmaLoadWeightTile weights) scale) rs)
  else none

theorem past_in_sram_foldTap_zero_extra_hbm_reads {k b : Nat}
    (P : F2Mat b k) (M : F2Mat k k) (A : F2Mat k b)
    (weights : List Int) (scale : Int) (rs : List Int)
    (hz : checkZeroBankConflict P M A = true) :
    ∃ s, runTwoMicrophasePastPass P M A weights scale rs = some s ∧
      s.dmaTrace = (dmaLoadWeightTile weights).dmaTrace ∧
      s.hbmWeightReads = weights.length ∧
      s.gemmAcc = kulischReduce (weights.map (· * scale)) ∧
      s.foldAcc = (if weights.length = 2^rs.length then some (eqTensorFold rs weights) else none) ∧
      (∀ t₁ t₂ : Fin b → Bool, sramBankOf P M A t₁ = sramBankOf P M A t₂ → t₁ = t₂) := by
  refine ⟨microphase2EqFoldTap (microphase1ForwardGemm (dmaLoadWeightTile weights) scale) rs,
    by simp [runTwoMicrophasePastPass, hz], rfl, ?_, ?_, ?_,
    (checkZeroBankConflict_iff_injective P M A).mp hz⟩
  all_goals simp [List.zipIdx_map_fst, microphase2EqFoldTap, microphase1ForwardGemm, dmaLoadWeightTile,
    PastTileState.hbmWeightReads, PastTileState.sramWeights]

/-! ### 4.2 TigerStyle NVMe ZNS `Codeword-IS-Storage` Zone State Machine -/

/-- Lifecycle status of a raw NVMe Zoned Namespaces (ZNS) storage zone. -/
inductive ZnsZoneStatus where
  | openZone
  | fullZone
  | quarantinedEio
  deriving DecidableEq, Repr, Inhabited

/-- TigerStyle NVMe ZNS `Codeword-IS-Storage` zone descriptor with sequential write pointer `wp`,
DMA lease counter, epoch fencing, and sticky post-`EIO` `untrust` quarantine. -/
structure ZnsZone where
  zoneId           : Nat
  capacityBlocks   : Nat
  wp               : Nat
  activeDmaLeases  : Nat
  writerEpoch      : Nat
  anchorEpoch      : Nat
  retentionExpired : Bool
  durableObsDone   : Bool
  status           : ZnsZoneStatus
  untrust          : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Hardware `Zone Append`: advances `wp` strictly monotonically while open and untrusted-free. -/
@[expose] def znsZoneAppend (z : ZnsZone) (blocks : Nat) : Option ZnsZone :=
  if z.status == .openZone && !z.untrust && decide (0 < blocks ∧ z.wp + blocks ≤ z.capacityBlocks) then
    let wp' := z.wp + blocks
    some { z with
      wp     := wp'
      status := if wp' == z.capacityBlocks then .fullZone else .openZone }
  else
    none

/-- Record an NVMe I/O error (`EIO`), permanently latching `untrust := true` and quarantining the zone. -/
@[expose] def znsRecordEio (z : ZnsZone) : ZnsZone :=
  { z with status := .quarantinedEio, untrust := true }

/-- 4-conjunct TigerStyle `Zone Reset` safety guard:
requires `retentionExpired ∧ durableObsDone ∧ activeDmaLeases == 0 ∧ anchorEpoch ≥ minAnchorEpoch`
plus `!untrust`. -/
@[expose] def znsZoneResetGuard (z : ZnsZone) (minAnchorEpoch : Nat) : Bool :=
  z.retentionExpired &&
  z.durableObsDone &&
  (z.activeDmaLeases == 0) &&
  decide (minAnchorEpoch ≤ z.anchorEpoch) &&
  !z.untrust

/-- $O(1)$ hardware `Zone Reset` gated on `znsZoneResetGuard`. -/
@[expose] def znsZoneReset (z : ZnsZone) (minAnchorEpoch : Nat) : Option ZnsZone :=
  if znsZoneResetGuard z minAnchorEpoch then
    some { z with wp := 0, status := .openZone, writerEpoch := z.writerEpoch + 1 }
  else
    none

/-- ZNS operational step actions for multi-step trace reasoning. -/
inductive ZnsAction where
  | append (blocks : Nat)
  | reset  (minAnchorEpoch : Nat)
  | eio
  deriving DecidableEq, Repr

/-- Single ZNS zone state transition (no-op on rejected append/reset, sticky quarantine on `eio`). -/
@[expose] def znsStep (z : ZnsZone) : ZnsAction → ZnsZone
  | .append blocks => (znsZoneAppend z blocks).getD z
  | .reset minEp   => (znsZoneReset z minEp).getD z
  | .eio           => znsRecordEio z

/-- Execute a multi-step ZNS action trace. -/
@[expose] def znsRunTrace (z : ZnsZone) : List ZnsAction → ZnsZone
  | [] => z
  | a :: rest => znsRunTrace (znsStep z a) rest

/-- Every successful `znsZoneAppend` strictly advances the sequential write pointer within capacity. -/
theorem zns_zone_append_monotone_wp (z z' : ZnsZone) (blocks : Nat)
    (hApp : znsZoneAppend z blocks = some z') :
    z.wp < z'.wp ∧ z'.wp ≤ z.capacityBlocks ∧ z.untrust = false := by
  unfold znsZoneAppend at hApp
  cases hCond :
      (z.status == .openZone && !z.untrust &&
        decide (0 < blocks ∧ z.wp + blocks ≤ z.capacityBlocks)) with
  | false => rw [hCond] at hApp; cases hApp
  | true =>
    rw [hCond] at hApp
    simp only [↓reduceIte] at hApp
    injection hApp with hZ'
    subst hZ'
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hCond
    refine ⟨?_, hCond.2.2, hCond.1.2⟩
    dsimp only; omega

/-- Every successful `znsZoneReset` certifies the full 4-conjunct release guard (`activeDmaLeases = 0`,
`minAnchorEpoch ≤ anchorEpoch`, `retentionExpired`, `durableObsDone`, `!untrust`) and resets `wp = 0`. -/
theorem zns_zoneReset_requires_zero_leases_and_epoch (z z' : ZnsZone) (minAnchorEpoch : Nat)
    (hReset : znsZoneReset z minAnchorEpoch = some z') :
    z.activeDmaLeases = 0 ∧
    minAnchorEpoch ≤ z.anchorEpoch ∧
    z.retentionExpired = true ∧
    z.durableObsDone = true ∧
    z.untrust = false ∧
    z'.wp = 0 ∧
    z'.writerEpoch = z.writerEpoch + 1 := by
  unfold znsZoneReset znsZoneResetGuard at hReset
  cases hCond :
      (z.retentionExpired && z.durableObsDone && (z.activeDmaLeases == 0) &&
        decide (minAnchorEpoch ≤ z.anchorEpoch) && !z.untrust) with
  | false => rw [hCond] at hReset; cases hReset
  | true =>
    rw [hCond] at hReset
    simp only [↓reduceIte] at hReset
    injection hReset with hZ'
    subst hZ'
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hCond
    exact ⟨hCond.1.1.2, hCond.1.2, hCond.1.1.1.1, hCond.1.1.1.2, hCond.2, rfl, rfl⟩

private theorem znsStep_preserves_untrust (z : ZnsZone) (a : ZnsAction)
    (hUntrust : z.untrust = true) :
    (znsStep z a).untrust = true := by
  cases a with
  | append blocks =>
    unfold znsStep znsZoneAppend
    rw [hUntrust]
    simp only [Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Option.getD_none]
    exact hUntrust
  | reset minEp =>
    unfold znsStep znsZoneReset znsZoneResetGuard
    rw [hUntrust]
    simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      Option.getD_none]
    exact hUntrust
  | eio =>
    rfl

private theorem znsRunTrace_preserves_untrust (z : ZnsZone) (hUntrust : z.untrust = true) :
    (trace : List ZnsAction) → (znsRunTrace z trace).untrust = true
  | [] => hUntrust
  | a :: rest => znsRunTrace_preserves_untrust (znsStep z a) (znsStep_preserves_untrust z a hUntrust) rest

/-- **Sticky Post-`EIO` Quarantine (`zns_eio_quarantine_sticky`):**
Once an `EIO` occurs (`z₁ := znsRecordEio z₀`), `z₁.untrust = true` and `z₁.status = .quarantinedEio`,
all subsequent `znsZoneAppend` and `znsZoneReset` calls are rejected (`none`), and `untrust = true`
remains permanently latched across any arbitrary trace `trace : List ZnsAction`. -/
theorem zns_eio_quarantine_sticky (z₀ : ZnsZone) (blocks minAnchorEpoch : Nat)
    (trace : List ZnsAction) :
    let z₁ := znsRecordEio z₀
    z₁.untrust = true ∧
    z₁.status = .quarantinedEio ∧
    znsZoneAppend z₁ blocks = none ∧
    znsZoneReset z₁ minAnchorEpoch = none ∧
    (znsRunTrace z₁ trace).untrust = true := by
  refine ⟨rfl, rfl, ?_, ?_, znsRunTrace_preserves_untrust (znsRecordEio z₀) rfl trace⟩
  · unfold znsZoneAppend znsRecordEio
    simp only [Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · unfold znsZoneReset znsZoneResetGuard znsRecordEio
    simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-! ### 4.3 `(t, N)` Hardware RoT `BeltLatch` Quorum Intersection -/

/-- Constructive count of `true` entries in a finite Boolean indicator `Fin n → Bool`. -/
@[expose] def countFin : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, f =>
    (if f ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) +
      countFin (fun j : Fin n => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)

theorem countFin_add_le_add_inter :
    {n : Nat} → (q₁ q₂ : Fin n → Bool) →
    countFin q₁ + countFin q₂ ≤ n + countFin (fun i => q₁ i && q₂ i)
  | 0, _, _ => Nat.le_refl 0
  | n + 1, q₁, q₂ => by
    unfold countFin
    dsimp only
    have ih := countFin_add_le_add_inter
      (fun j : Fin n => q₁ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
      (fun j : Fin n => q₂ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
    have hHead :
        (if q₁ ⟨0, Nat.zero_lt_succ n⟩ = true then 1 else 0) +
        (if q₂ ⟨0, Nat.zero_lt_succ n⟩ = true then 1 else 0) ≤
        1 + (if (q₁ ⟨0, Nat.zero_lt_succ n⟩ && q₂ ⟨0, Nat.zero_lt_succ n⟩) = true then 1 else 0) := by
      cases q₁ ⟨0, Nat.zero_lt_succ n⟩ <;> cases q₂ ⟨0, Nat.zero_lt_succ n⟩ <;> decide
    omega

theorem countFin_pos_imp_exists :
    {n : Nat} → {f : Fin n → Bool} → 0 < countFin f → ∃ i : Fin n, f i = true
  | 0, _, h => by cases h
  | n + 1, f, h => by
    unfold countFin at h
    cases h0 : f ⟨0, Nat.zero_lt_succ n⟩ with
    | true => exact ⟨⟨0, Nat.zero_lt_succ n⟩, h0⟩
    | false =>
      rw [h0] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h
      obtain ⟨j, hj⟩ := countFin_pos_imp_exists h
      exact ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, hj⟩

abbrev Header384 := BitVec 384

@[expose] def QuorumSigned {N : Nat} (q : Fin N → Bool)
    (signedBy : Header384 → Fin N → Bool) (hdr : Header384) : Prop :=
  ∀ i, q i = true → signedBy hdr i = true

@[expose] def HonestNonEquivocation {N : Nat} (honest : Fin N → Bool)
    (signedBy : Header384 → Fin N → Bool) : Prop :=
  ∀ i, honest i = true → ∀ a b, a ≠ b → ¬ (signedBy a i && signedBy b i) = true

set_option exponentiation.threshold 384 in
/-- Three honest blades only sign 7. Blade zero signs both 7 and 8. -/
theorem quorumSigned_witness :
    let signs := fun (h : Header384) (i : Fin 4) =>
      match i.val with | 0 => true | _+1 => decide (h = 7)
    QuorumSigned (fun i => i.val < 3) signs 7 ∧
    HonestNonEquivocation (fun i => decide (i.val ≠ 0)) signs ∧
    signs 7 ⟨0, by decide⟩ = true ∧ signs 8 ⟨0, by decide⟩ = true := by
  intro signs
  refine ⟨?_, ?_, rfl, rfl⟩
  · rintro ⟨n,_⟩ _
    cases n <;> rfl
  · rintro ⟨n,_⟩ hi a b hn both
    cases n with
    | zero => cases hi
    | succ n =>
      change (decide (a = 7) && decide (b = 7)) = true at both
      cases ha : decide (a = 7) with
      | false => rw [ha] at both; cases both
      | true =>
        rw [ha] at both
        have hb : decide (b = 7) = true := both
        exact hn ((of_decide_eq_true ha).trans (of_decide_eq_true hb).symm)

private theorem countFin_add_not :
    {n : Nat} → (f : Fin n → Bool) → countFin f + countFin (fun i => !f i) = n
  | 0, _ => rfl
  | m + 1, f => by
    unfold countFin
    dsimp only
    have hSub := countFin_add_not (fun j : Fin m => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
    have hHead :
        (if f ⟨0, Nat.zero_lt_succ m⟩ = true then 1 else 0) +
        (if (!f ⟨0, Nat.zero_lt_succ m⟩) = true then 1 else 0) = 1 := by
      cases f ⟨0, Nat.zero_lt_succ m⟩ <;> decide
    omega

/-- Generalized Byzantine `(t, f, N)` hardware-RoT intersection: when `N + f < 2 * t` and at most
`f` blades are faulty (`countFin (fun i => !honest i) ≤ f`), any two size-`t` quorums intersect
in at least one honest hardware RoT blade! -/
theorem byzantine_quorum_has_honest_rot_blade {N : Nat} (t f : Nat)
    (hBft : N + f < 2 * t)
    (honest q₁ q₂ : Fin N → Bool)
    (hFaults : countFin (fun i => !honest i) ≤ f)
    (hSize₁ : t ≤ countFin q₁) (hSize₂ : t ≤ countFin q₂) :
    ∃ b : Fin N, honest b = true ∧ q₁ b = true ∧ q₂ b = true := by
  have hInter := countFin_add_le_add_inter q₁ q₂
  have hHonestAdd := countFin_add_not honest
  have hBoth := countFin_add_le_add_inter honest (fun i => q₁ i && q₂ i)
  have hPos : 0 < countFin (fun i => honest i && (q₁ i && q₂ i)) := by omega
  obtain ⟨b, hb⟩ := countFin_pos_imp_exists hPos
  simp only [Bool.and_eq_true] at hb
  exact ⟨b, hb.1, hb.2.1, hb.2.2⟩

theorem hardware_quorum_intersection_prevents_equivocation {N : Nat} (t f : Nat)
    (honest q₁ q₂ : Fin N → Bool) (hBound : N + f < 2*t)
    (hFaults : countFin (fun i => !honest i) ≤ f)
    (h₁ : t ≤ countFin q₁) (h₂ : t ≤ countFin q₂)
    (signedBy : Header384 → Fin N → Bool) (a b : Header384)
    (hne : HonestNonEquivocation honest signedBy)
    (sa : QuorumSigned q₁ signedBy a) (sb : QuorumSigned q₂ signedBy b) :
    (∃ i, honest i = true ∧ q₁ i = true ∧ q₂ i = true) ∧ a = b := by
  have h := byzantine_quorum_has_honest_rot_blade t f hBound honest q₁ q₂ hFaults h₁ h₂
  refine ⟨h, ?_⟩
  obtain ⟨i,hi,hq,hr⟩ := h
  by_cases hab : a = b
  · exact hab
  · exact False.elim (hne i hi a b hab (by rw [sa i hq, sb i hr]; rfl))

end Aurora.Hardware
end
