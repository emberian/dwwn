module
/- Copyright (c) 2026. Released under the GNU Affero General Public License v3.0. -/
public import Aurora.Core.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
public section
namespace Aurora.Exec.FieldsSoA
open Aurora.Core.Syntax

/-- Prime modulus $p_{61} = 2^{61} - 2^{54} + 1 = 2287828610704211969$ as an unboxed `UInt64`. -/
@[inline, expose] def fp61ModU64 : UInt64 := 0x1fc0000000000001

theorem fp61ModU64_toNat : fp61ModU64.toNat = fp61Mod := by decide

/-- Convert canonical `a < fp61ModU64` (or arbitrary `UInt64`) to `Aurora.Core.Syntax.Fp61`. -/
@[inline, expose] def toSyntaxFp61 (a : UInt64) : Fp61 :=
  Fp61.ofNat a.toNat

/-- Convert `Aurora.Core.Syntax.Fp61` to canonical unboxed `UInt64`. -/
@[inline, expose] def ofSyntaxFp61 (a : Fp61) : UInt64 :=
  UInt64.ofNat a.val

/-- Unboxed addition modulo $p_{61}$ for canonical inputs $a, b < p_{61}$. -/
@[inline, expose] def fp61AddExec (a b : UInt64) : UInt64 :=
  let s := a + b
  if s >= fp61ModU64 then s - fp61ModU64 else s

/-- Unboxed subtraction modulo $p_{61}$ for canonical inputs $a, b < p_{61}$. -/
@[inline, expose] def fp61SubExec (a b : UInt64) : UInt64 :=
  if a >= b then a - b else (a + fp61ModU64) - b

/-- Unboxed negation modulo $p_{61}$ for canonical input $a < p_{61}$. -/
@[inline, expose] def fp61NegExec (a : UInt64) : UInt64 :=
  if a == 0 then 0 else fp61ModU64 - a

/-- Exact unreduced product of canonical residues, low limb first. Shared by
the scalar field multiplier and the delayed-reduction dot product. -/
@[inline, expose] def fp61MulWide (a b : UInt64) : UInt64 × UInt64 :=
  let a0 := a &&& 0xFFFFFFFF
  let a1 := a >>> 32
  let b0 := b &&& 0xFFFFFFFF
  let b1 := b >>> 32
  let p00 := a0 * b0
  let p01 := a0 * b1
  let p10 := a1 * b0
  let p11 := a1 * b1
  let mid := p01 + p10
  let midLo := mid <<< 32
  let midHi := mid >>> 32
  let lo := p00 + midLo
  let carry : UInt64 := if lo < p00 then 1 else 0
  let hi := p11 + midHi + carry
  (lo, hi)

/-- Zero-`Nat` allocation-free multiplication modulo $p_{61} = 127 \cdot 2^{54} + 1$ for canonical
inputs $a, b < p_{61}$:
1. 32-bit split computes exact 122-bit product `lo + 2^64 * hi = a * b`;
2. Base-$2^{54}$ split yields `x0 + 2^54 * x1 + 2^108 * x2 = a * b` with `x0, x1 < 2^54`, `x2 ≤ 127^2`;
3. Two exact `UInt64` divisions by `127` exploit $127 \cdot 2^{54} = p_{61} - 1 \equiv -1 \pmod{p_{61}}$
   yielding canonical `pos, q1, q2 <<< 54 < p_{61}` and final answer `pos - q1 - (q2 <<< 54) (mod p_{61})`. -/
@[inline, expose] def fp61MulExec (a b : UInt64) : UInt64 :=
  let prod := fp61MulWide a b
  let lo := prod.1
  let hi := prod.2
  let x0 := lo &&& 0x003FFFFFFFFFFFFF
  let x1 := ((hi &&& 0x00000FFFFFFFFFFF) <<< 10) + (lo >>> 54)
  let x2 := hi >>> 44
  let q2 := x2 / 127
  let r2 := x2 % 127
  let y1 := (r2 <<< 54) + x1
  let q1 := y1 / 127
  let r1 := y1 % 127
  let pos := x0 + (r1 <<< 54)
  fp61SubExec (fp61SubExec pos q1) (q2 <<< 54)

private theorem u64_and_mask_toNat (x : UInt64) (k : Nat) (hk : k ≤ 64) :
    (x &&& UInt64.ofNat (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
  have hMod : (2 ^ k - 1) % 2 ^ 64 = 2 ^ k - 1 := by
    apply Nat.mod_eq_of_lt
    have hPow : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hk
    have hPos : 0 < 2 ^ k := Nat.two_pow_pos k
    omega
  rw [UInt64.toNat_and, UInt64.toNat_ofNat', hMod, Nat.and_two_pow_sub_one_eq_mod]

private theorem u64_and_32_toNat (x : UInt64) :
    (x &&& 0xFFFFFFFF).toNat = x.toNat % 2 ^ 32 := by simpa using u64_and_mask_toNat x 32 (by decide)

private theorem u64_and_54_toNat (x : UInt64) :
    (x &&& 0x003FFFFFFFFFFFFF).toNat = x.toNat % 2 ^ 54 := by simpa using u64_and_mask_toNat x 54 (by decide)

private theorem u64_and_44_toNat (x : UInt64) :
    (x &&& 0x00000FFFFFFFFFFF).toNat = x.toNat % 2 ^ 44 := by simpa using u64_and_mask_toNat x 44 (by decide)

private theorem u64_shr_lit_toNat (x s : UInt64) :
    (x >>> s).toNat = x.toNat / 2 ^ (s.toNat % 64) := by
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]

private theorem u64_shl_lit_toNat (x s : UInt64) :
    (x <<< s).toNat = (x.toNat * 2 ^ (s.toNat % 64)) % 2 ^ 64 := by
  rw [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem fp61AddExec_lt (a b : UInt64) (ha : a.toNat < fp61Mod) (hb : b.toNat < fp61Mod) :
    (fp61AddExec a b).toNat < fp61Mod := by
  unfold fp61AddExec
  dsimp only
  have hSum : (a + b).toNat = a.toNat + b.toNat := by
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt (by unfold fp61Mod at *; omega)
  by_cases hGe : a + b ≥ fp61ModU64
  · simp only [hGe, ↓reduceIte]
    have hGeNat : fp61Mod ≤ (a + b).toNat := by
      have h1 : fp61ModU64.toNat ≤ (a + b).toNat := hGe
      rwa [fp61ModU64_toNat] at h1
    rw [UInt64.toNat_sub_of_le _ _ hGe, fp61ModU64_toNat, hSum]
    unfold fp61Mod at *; omega
  · simp only [hGe, ↓reduceIte]
    have hLtNat : (a + b).toNat < fp61Mod := by
      have h1 : ¬ (fp61ModU64.toNat ≤ (a + b).toNat) := hGe
      rw [fp61ModU64_toNat] at h1
      omega
    exact hLtNat

theorem fp61SubExec_lt (a b : UInt64) (ha : a.toNat < fp61Mod) (hb : b.toNat < fp61Mod) :
    (fp61SubExec a b).toNat < fp61Mod := by
  unfold fp61SubExec
  by_cases hGe : a ≥ b
  · simp only [hGe, ↓reduceIte]
    rw [UInt64.toNat_sub_of_le _ _ hGe]
    omega
  · simp only [hGe, ↓reduceIte]
    have hLt : a.toNat < b.toNat := by
      have h1 : ¬ (b.toNat ≤ a.toNat) := hGe
      omega
    have hAdd : (a + fp61ModU64).toNat = a.toNat + fp61Mod := by
      rw [UInt64.toNat_add, fp61ModU64_toNat]
      exact Nat.mod_eq_of_lt (by unfold fp61Mod at *; omega)
    have hLe : b ≤ a + fp61ModU64 := by
      show b.toNat ≤ (a + fp61ModU64).toNat
      rw [hAdd]; omega
    rw [UInt64.toNat_sub_of_le _ _ hLe, hAdd]
    omega

theorem fp61AddExec_eq_syntax (a b : UInt64) (ha : a.toNat < fp61Mod) (hb : b.toNat < fp61Mod) :
    toSyntaxFp61 (fp61AddExec a b) = Fp61.add (toSyntaxFp61 a) (toSyntaxFp61 b) := by
  apply ModRing.mk_eq
  change (fp61AddExec a b).toNat % fp61Mod = (a.toNat % fp61Mod + b.toNat % fp61Mod) % fp61Mod
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (fp61AddExec_lt a b ha hb)]
  unfold fp61AddExec
  dsimp only
  have hSum : (a + b).toNat = a.toNat + b.toNat := by
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt (by unfold fp61Mod at *; omega)
  by_cases hGe : a + b ≥ fp61ModU64
  · simp only [hGe, ↓reduceIte]
    rw [UInt64.toNat_sub_of_le _ _ hGe, fp61ModU64_toNat, hSum]
    have hGeNat : fp61Mod ≤ a.toNat + b.toNat := by
      have h1 : fp61ModU64.toNat ≤ (a + b).toNat := hGe
      rw [fp61ModU64_toNat, hSum] at h1; exact h1
    have hSub : (a.toNat + b.toNat) = (a.toNat + b.toNat - fp61Mod) + fp61Mod := by omega
    calc a.toNat + b.toNat - fp61Mod
        = (a.toNat + b.toNat - fp61Mod) % fp61Mod := (Nat.mod_eq_of_lt (by omega)).symm
      _ = ((a.toNat + b.toNat - fp61Mod) + fp61Mod) % fp61Mod := (Nat.add_mod_right _ _).symm
      _ = (a.toNat + b.toNat) % fp61Mod := by rw [← hSub]
  · simp only [hGe, ↓reduceIte, hSum]
    have hLtNat : a.toNat + b.toNat < fp61Mod := by
      have h1 : ¬ (fp61ModU64.toNat ≤ (a + b).toNat) := hGe
      rw [fp61ModU64_toNat, hSum] at h1; omega
    exact (Nat.mod_eq_of_lt hLtNat).symm

theorem fp61SubExec_eq_syntax (a b : UInt64) (ha : a.toNat < fp61Mod) (hb : b.toNat < fp61Mod) :
    toSyntaxFp61 (fp61SubExec a b) = Fp61.add (toSyntaxFp61 a) (Fp61.neg (toSyntaxFp61 b)) := by
  apply ModRing.mk_eq
  change (fp61SubExec a b).toNat % fp61Mod =
    (a.toNat % fp61Mod + (fp61Mod - b.toNat % fp61Mod) % fp61Mod) % fp61Mod
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (fp61SubExec_lt a b ha hb),
      Nat.add_mod_mod]
  unfold fp61SubExec
  by_cases hGe : a ≥ b
  · simp only [hGe, ↓reduceIte]
    have hGeNat : b.toNat ≤ a.toNat := hGe
    rw [UInt64.toNat_sub_of_le _ _ hGe]
    have hEq : a.toNat + (fp61Mod - b.toNat) = (a.toNat - b.toNat) + fp61Mod := by omega
    rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · simp only [hGe, ↓reduceIte]
    have hLt : a.toNat < b.toNat := by
      have h1 : ¬ (b.toNat ≤ a.toNat) := hGe
      omega
    have hAdd : (a + fp61ModU64).toNat = a.toNat + fp61Mod := by
      rw [UInt64.toNat_add, fp61ModU64_toNat]
      exact Nat.mod_eq_of_lt (by unfold fp61Mod at *; omega)
    have hLe : b ≤ a + fp61ModU64 := by
      show b.toNat ≤ (a + fp61ModU64).toNat
      rw [hAdd]; omega
    rw [UInt64.toNat_sub_of_le _ _ hLe, hAdd]
    have hEq : a.toNat + (fp61Mod - b.toNat) = a.toNat + fp61Mod - b.toNat := by omega
    rw [hEq, Nat.mod_eq_of_lt (by omega)]

theorem fp61NegExec_eq_syntax (a : UInt64) (ha : a.toNat < fp61Mod) :
    toSyntaxFp61 (fp61NegExec a) = Fp61.neg (toSyntaxFp61 a) := by
  apply ModRing.mk_eq
  change (fp61NegExec a).toNat % fp61Mod = (fp61Mod - a.toNat % fp61Mod) % fp61Mod
  rw [Nat.mod_eq_of_lt ha]
  unfold fp61NegExec
  by_cases h0 : a == 0
  · simp only [h0, ↓reduceIte]
    have ha0 : a.toNat = 0 := by
      have : a = 0 := beq_iff_eq.mp h0
      subst this; rfl
    simp [ha0]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have haPos : 0 < a.toNat := by
      have hNe : a ≠ 0 := fun h => h0 (beq_iff_eq.mpr h)
      cases hEq : a.toNat with
      | zero =>
        exfalso
        apply hNe
        exact UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hEq)
      | succ _ => omega
    have hLe : a ≤ fp61ModU64 := by
      show a.toNat ≤ fp61ModU64.toNat
      rw [fp61ModU64_toNat]; omega
    rw [UInt64.toNat_sub_of_le _ _ hLe, fp61ModU64_toNat]

private theorem fp61Sub_val (x y : UInt64) (hx : x.toNat < fp61Mod) (hy : y.toNat < fp61Mod) :
    (fp61SubExec x y).toNat % fp61Mod = (x.toNat + (fp61Mod - y.toNat)) % fp61Mod := by
  have h := congrArg ModRing.val (fp61SubExec_eq_syntax x y hx hy)
  change (fp61SubExec x y).toNat % fp61Mod =
    (x.toNat % fp61Mod + (fp61Mod - y.toNat % fp61Mod) % fp61Mod) % fp61Mod at h
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.add_mod_mod] at h
  exact h

theorem fp61MulWide_toNat (a b : UInt64) (ha : a.toNat < fp61Mod) (hb : b.toNat < fp61Mod) :
    (fp61MulWide a b).1.toNat + 2 ^ 64 * (fp61MulWide a b).2.toNat = a.toNat * b.toNat := by
  have hpVal : fp61Mod = 127 * 2 ^ 54 + 1 := by decide
  have ha29 : a.toNat / 2 ^ 32 < 2 ^ 29 := by omega
  have hb29 : b.toNat / 2 ^ 32 < 2 ^ 29 := by omega
  let a0 := a &&& 0xFFFFFFFF
  let a1 := a >>> 32
  let b0 := b &&& 0xFFFFFFFF
  let b1 := b >>> 32
  have ha0 : a0.toNat = a.toNat % 2 ^ 32 := u64_and_32_toNat a
  have hb0 : b0.toNat = b.toNat % 2 ^ 32 := u64_and_32_toNat b
  have ha1 : a1.toNat = a.toNat / 2 ^ 32 := u64_shr_lit_toNat a 32
  have hb1 : b1.toNat = b.toNat / 2 ^ 32 := u64_shr_lit_toNat b 32
  have ha0Lt : a0.toNat < 2 ^ 32 := by rw [ha0]; exact Nat.mod_lt _ (by decide)
  have hb0Lt : b0.toNat < 2 ^ 32 := by rw [hb0]; exact Nat.mod_lt _ (by decide)
  have ha1Lt : a1.toNat < 2 ^ 29 := by omega
  have hb1Lt : b1.toNat < 2 ^ 29 := by omega
  have haSplit : a.toNat = a0.toNat + 2 ^ 32 * a1.toNat := by
    rw [ha0, ha1]; have := Nat.div_add_mod a.toNat (2 ^ 32); omega
  have hbSplit : b.toNat = b0.toNat + 2 ^ 32 * b1.toNat := by
    rw [hb0, hb1]; have := Nat.div_add_mod b.toNat (2 ^ 32); omega
  let p00 := a0 * b0
  let p01 := a0 * b1
  let p10 := a1 * b0
  let p11 := a1 * b1
  have hp00Lt : a0.toNat * b0.toNat < 2 ^ 64 := by
    have : a0.toNat * b0.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hp01Lt : a0.toNat * b1.toNat < 2 ^ 61 := by
    have : a0.toNat * b1.toNat ≤ (2 ^ 32 - 1) * (2 ^ 29 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hp10Lt : a1.toNat * b0.toNat < 2 ^ 61 := by
    have : a1.toNat * b0.toNat ≤ (2 ^ 29 - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hp11Lt : a1.toNat * b1.toNat < 2 ^ 58 := by
    have : a1.toNat * b1.toNat ≤ (2 ^ 29 - 1) * (2 ^ 29 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hp00 : p00.toNat = a0.toNat * b0.toNat := by
    rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt hp00Lt
  have hp01 : p01.toNat = a0.toNat * b1.toNat := by
    rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by omega)
  have hp10 : p10.toNat = a1.toNat * b0.toNat := by
    rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by omega)
  have hp11 : p11.toNat = a1.toNat * b1.toNat := by
    rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by omega)
  let mid := p01 + p10
  have hMid : mid.toNat = p01.toNat + p10.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have hMidLt : mid.toNat < 2 ^ 62 := by omega
  let midLo := mid <<< 32
  let midHi := mid >>> 32
  have hMidHi : midHi.toNat = mid.toNat / 2 ^ 32 := u64_shr_lit_toNat mid 32
  have hMidLo : midLo.toNat = (mid.toNat % 2 ^ 32) * 2 ^ 32 := by
    have hShl : midLo.toNat = (mid.toNat * 2 ^ 32) % 2 ^ 64 := u64_shl_lit_toNat mid 32
    rw [hShl]
    have hDiv := Nat.div_add_mod mid.toNat (2 ^ 32)
    have hEq : mid.toNat * 2 ^ 32 = (mid.toNat % 2 ^ 32) * 2 ^ 32 + (mid.toNat / 2 ^ 32) * 2 ^ 64 := by
      omega
    rw [hEq, Nat.add_mul_mod_self_right]
    apply Nat.mod_eq_of_lt
    have : mid.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    omega
  let lo := p00 + midLo
  let carry : UInt64 := if lo < p00 then 1 else 0
  let hi := p11 + midHi + carry
  have hLoCarry : lo.toNat + 2 ^ 64 * carry.toNat = p00.toNat + midLo.toNat := by
    have hSum := UInt64.toNat_add p00 midLo
    have hp00B : p00.toNat < 2 ^ 64 := p00.toBitVec.isLt
    have hmlB : midLo.toNat < 2 ^ 64 := midLo.toBitVec.isLt
    by_cases hWrap : p00.toNat + midLo.toNat < 2 ^ 64
    · have hLoEq : lo.toNat = p00.toNat + midLo.toNat := by
        rw [hSum]; exact Nat.mod_eq_of_lt hWrap
      have hNotLt : ¬ (lo < p00) := by
        show ¬ (lo.toNat < p00.toNat); omega
      simp [carry, hNotLt, hLoEq]
    · have hLoEq : lo.toNat = p00.toNat + midLo.toNat - 2 ^ 64 := by
        have hSub : p00.toNat + midLo.toNat = (p00.toNat + midLo.toNat - 2 ^ 64) + 2 ^ 64 := by omega
        calc lo.toNat = (p00.toNat + midLo.toNat) % 2 ^ 64 := hSum
          _ = ((p00.toNat + midLo.toNat - 2 ^ 64) + 2 ^ 64) % 2 ^ 64 := by rw [← hSub]
          _ = (p00.toNat + midLo.toNat - 2 ^ 64) % 2 ^ 64 := Nat.add_mod_right _ _
          _ = p00.toNat + midLo.toNat - 2 ^ 64 := Nat.mod_eq_of_lt (by omega)
      have hIsLt : lo < p00 := by
        show lo.toNat < p00.toNat; omega
      simp [carry, hIsLt, hLoEq]; omega
  have hCarryLe : carry.toNat ≤ 1 := by
    dsimp only [carry]; split <;> decide
  have hHi : hi.toNat = p11.toNat + midHi.toNat + carry.toNat := by
    have h1 : (p11 + midHi).toNat = p11.toNat + midHi.toNat := by
      rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [UInt64.toNat_add, h1]
    exact Nat.mod_eq_of_lt (by omega)
  have hProd128 : lo.toNat + 2 ^ 64 * hi.toNat = a.toNat * b.toNat := by
    have hMidSplit : mid.toNat = mid.toNat % 2 ^ 32 + 2 ^ 32 * (mid.toNat / 2 ^ 32) := by
      have := Nat.div_add_mod mid.toNat (2 ^ 32); omega
    have hMulExpand : (a0.toNat + 2 ^ 32 * a1.toNat) * (b0.toNat + 2 ^ 32 * b1.toNat) =
        a0.toNat * b0.toNat + 2 ^ 32 * (a0.toNat * b1.toNat + a1.toNat * b0.toNat) +
          2 ^ 64 * (a1.toNat * b1.toNat) := by
      simp only [Nat.add_mul, Nat.mul_add]
      have h1 : a0.toNat * (2 ^ 32 * b1.toNat) = 2 ^ 32 * (a0.toNat * b1.toNat) := by
        rw [Nat.mul_left_comm]
      have h2 : 2 ^ 32 * a1.toNat * b0.toNat = 2 ^ 32 * (a1.toNat * b0.toNat) := by
        rw [Nat.mul_assoc]
      have h3 : 2 ^ 32 * a1.toNat * (2 ^ 32 * b1.toNat) = 2 ^ 64 * (a1.toNat * b1.toNat) := by
        calc 2 ^ 32 * a1.toNat * (2 ^ 32 * b1.toNat)
            = (2 ^ 32 * 2 ^ 32) * (a1.toNat * b1.toNat) := by
                rw [Nat.mul_assoc, Nat.mul_left_comm a1.toNat (2 ^ 32) b1.toNat, ← Nat.mul_assoc]
          _ = 2 ^ 64 * (a1.toNat * b1.toNat) := by rfl
      rw [h1, h2, h3]
      omega
    calc lo.toNat + 2 ^ 64 * hi.toNat
        = (lo.toNat + 2 ^ 64 * carry.toNat) + 2 ^ 64 * p11.toNat + 2 ^ 64 * midHi.toNat := by
            rw [hHi]; omega
      _ = p00.toNat + (mid.toNat % 2 ^ 32) * 2 ^ 32 + 2 ^ 64 * p11.toNat +
            2 ^ 64 * (mid.toNat / 2 ^ 32) := by rw [hLoCarry, hMidLo, hMidHi]
      _ = p00.toNat + 2 ^ 32 * mid.toNat + 2 ^ 64 * p11.toNat := by omega
      _ = a0.toNat * b0.toNat + 2 ^ 32 * (a0.toNat * b1.toNat + a1.toNat * b0.toNat) +
            2 ^ 64 * (a1.toNat * b1.toNat) := by rw [hp00, hMid, hp01, hp10, hp11]
      _ = (a0.toNat + 2 ^ 32 * a1.toNat) * (b0.toNat + 2 ^ 32 * b1.toNat) := hMulExpand.symm
      _ = a.toNat * b.toNat := by rw [← haSplit, ← hbSplit]
  exact hProd128

/-- **Exact Unboxed `Fp61` Multiplication Refinement (`fp61MulExec_eq_syntax`):**
Allocation-free `fp61MulExec` produces the exact canonical residue `< fp61Mod` matching
`Aurora.Core.Syntax.Fp61.mul` for all canonical `a, b < fp61Mod`. -/
theorem fp61MulExec_eq_syntax (a b : UInt64) (ha : a.toNat < fp61Mod) (hb : b.toNat < fp61Mod) :
    toSyntaxFp61 (fp61MulExec a b) = Fp61.mul (toSyntaxFp61 a) (toSyntaxFp61 b) ∧
    (fp61MulExec a b).toNat < fp61Mod := by
  have hpVal : fp61Mod = 127 * 2 ^ 54 + 1 := by decide
  unfold fp61MulExec
  dsimp only
  let lo := (fp61MulWide a b).1
  let hi := (fp61MulWide a b).2
  have hProd128 : lo.toNat + 2 ^ 64 * hi.toNat = a.toNat * b.toNat :=
    fp61MulWide_toNat a b ha hb
  -- Now analyze the base-2^54 decomposition of lo + 2^64 * hi
  let x0 := lo &&& 0x003FFFFFFFFFFFFF
  let x1 := ((hi &&& 0x00000FFFFFFFFFFF) <<< 10) + (lo >>> 54)
  let x2 := hi >>> 44
  have hx0 : x0.toNat = lo.toNat % 2 ^ 54 := u64_and_54_toNat lo
  have hx0Lt : x0.toNat < 2 ^ 54 := by rw [hx0]; exact Nat.mod_lt _ (by decide)
  have hLoShr54 : (lo >>> 54).toNat = lo.toNat / 2 ^ 54 := u64_shr_lit_toNat lo 54
  have hLoShr54Lt : (lo >>> 54).toNat < 2 ^ 10 := by
    have hLoB : lo.toNat < 2 ^ 64 := lo.toBitVec.isLt
    rw [hLoShr54]; omega
  have hHiAnd44 : (hi &&& 0x00000FFFFFFFFFFF).toNat = hi.toNat % 2 ^ 44 := u64_and_44_toNat hi
  have hHiAnd44Lt : (hi &&& 0x00000FFFFFFFFFFF).toNat < 2 ^ 44 := by
    rw [hHiAnd44]; exact Nat.mod_lt _ (by decide)
  have hHiShl10 : ((hi &&& 0x00000FFFFFFFFFFF) <<< 10).toNat = (hi.toNat % 2 ^ 44) * 2 ^ 10 := by
    rw [u64_shl_lit_toNat _ 10]
    change ((hi &&& 0x00000FFFFFFFFFFF).toNat * 2 ^ 10) % 2 ^ 64 = _
    rw [hHiAnd44]
    exact Nat.mod_eq_of_lt (by omega)
  have hx1 : x1.toNat = (hi.toNat % 2 ^ 44) * 2 ^ 10 + lo.toNat / 2 ^ 54 := by
    rw [UInt64.toNat_add, hHiShl10, hLoShr54]
    exact Nat.mod_eq_of_lt (by omega)
  have hx1Lt : x1.toNat < 2 ^ 54 := by omega
  have hx2 : x2.toNat = hi.toNat / 2 ^ 44 := u64_shr_lit_toNat hi 44
  have hBase54 : x0.toNat + 2 ^ 54 * x1.toNat + 2 ^ 108 * x2.toNat = a.toNat * b.toNat := by
    have hLoDiv := Nat.div_add_mod lo.toNat (2 ^ 54)
    have hHiDiv := Nat.div_add_mod hi.toNat (2 ^ 44)
    rw [← hProd128, hx0, hx1, hx2]
    calc lo.toNat % 2 ^ 54 + 2 ^ 54 * ((hi.toNat % 2 ^ 44) * 2 ^ 10 + lo.toNat / 2 ^ 54) +
            2 ^ 108 * (hi.toNat / 2 ^ 44)
        = (2 ^ 54 * (lo.toNat / 2 ^ 54) + lo.toNat % 2 ^ 54) +
            2 ^ 64 * (2 ^ 44 * (hi.toNat / 2 ^ 44) + hi.toNat % 2 ^ 44) := by omega
      _ = lo.toNat + 2 ^ 64 * hi.toNat := by rw [hLoDiv, hHiDiv]
  have hProdBound : a.toNat * b.toNat ≤ (127 * 2 ^ 54) * (127 * 2 ^ 54) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hx2Le : x2.toNat ≤ 127 * 127 := by
    have h1 : 2 ^ 108 * x2.toNat ≤ 127 * 127 * 2 ^ 108 := by
      calc 2 ^ 108 * x2.toNat ≤ x0.toNat + 2 ^ 54 * x1.toNat + 2 ^ 108 * x2.toNat := by omega
        _ = a.toNat * b.toNat := hBase54
        _ ≤ (127 * 2 ^ 54) * (127 * 2 ^ 54) := hProdBound
        _ = 127 * 127 * 2 ^ 108 := by decide
    omega
  let q2 := x2 / 127
  let r2 := x2 % 127
  have hq2 : q2.toNat = x2.toNat / 127 := by rw [UInt64.toNat_div]; rfl
  have hr2 : r2.toNat = x2.toNat % 127 := by rw [UInt64.toNat_mod]; rfl
  have hq2Le : q2.toNat ≤ 127 := by omega
  have hr2Lt : r2.toNat < 127 := by rw [hr2]; exact Nat.mod_lt _ (by decide)
  have hx2Div : 127 * q2.toNat + r2.toNat = x2.toNat := by
    rw [hq2, hr2]; exact Nat.div_add_mod x2.toNat 127
  let y1 := (r2 <<< 54) + x1
  have hr2Shl : (r2 <<< 54).toNat = r2.toNat * 2 ^ 54 := by
    rw [u64_shl_lit_toNat r2 54, show (54 : UInt64).toNat % 64 = 54 by decide]
    exact Nat.mod_eq_of_lt (by omega)
  have hy1 : y1.toNat = r2.toNat * 2 ^ 54 + x1.toNat := by
    rw [UInt64.toNat_add, hr2Shl]
    exact Nat.mod_eq_of_lt (by omega)
  have hy1Lt : y1.toNat < 127 * 2 ^ 54 := by omega
  let q1 := y1 / 127
  let r1 := y1 % 127
  have hq1 : q1.toNat = y1.toNat / 127 := by rw [UInt64.toNat_div]; rfl
  have hr1 : r1.toNat = y1.toNat % 127 := by rw [UInt64.toNat_mod]; rfl
  have hq1Lt : q1.toNat < fp61Mod := by omega
  have hr1Lt : r1.toNat < 127 := by rw [hr1]; exact Nat.mod_lt _ (by decide)
  have hy1Div : 127 * q1.toNat + r1.toNat = y1.toNat := by
    rw [hq1, hr1]; exact Nat.div_add_mod y1.toNat 127
  let pos := x0 + (r1 <<< 54)
  have hr1Shl : (r1 <<< 54).toNat = r1.toNat * 2 ^ 54 := by
    rw [u64_shl_lit_toNat r1 54, show (54 : UInt64).toNat % 64 = 54 by decide]
    exact Nat.mod_eq_of_lt (by omega)
  have hPos : pos.toNat = x0.toNat + r1.toNat * 2 ^ 54 := by
    rw [UInt64.toNat_add, hr1Shl]
    exact Nat.mod_eq_of_lt (by omega)
  have hPosLt : pos.toNat < fp61Mod := by omega
  have hq2Shl : (q2 <<< 54).toNat = q2.toNat * 2 ^ 54 := by
    rw [u64_shl_lit_toNat q2 54, show (54 : UInt64).toNat % 64 = 54 by decide]
    exact Nat.mod_eq_of_lt (by omega)
  have hq2ShlLt : (q2 <<< 54).toNat < fp61Mod := by omega
  have hStep1Lt : (fp61SubExec pos q1).toNat < fp61Mod := fp61SubExec_lt pos q1 hPosLt hq1Lt
  have hFinalLt : (fp61SubExec (fp61SubExec pos q1) (q2 <<< 54)).toNat < fp61Mod :=
    fp61SubExec_lt _ _ hStep1Lt hq2ShlLt
  refine ⟨?_, hFinalLt⟩
  apply ModRing.mk_eq
  change (fp61SubExec (fp61SubExec pos q1) (q2 <<< 54)).toNat % fp61Mod =
    (a.toNat % fp61Mod * (b.toNat % fp61Mod)) % fp61Mod
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  -- Exact algebraic congruence: a*b + q1 + q2*2^54 = pos + (q1 + q2*2^54) * fp61Mod
  have hCong : a.toNat * b.toNat + q1.toNat + (q2 <<< 54).toNat =
      pos.toNat + (q1.toNat + (q2 <<< 54).toNat) * fp61Mod := by
    rw [← hBase54, hPos, hq2Shl, hpVal]
    have hY1' : 127 * q1.toNat + r1.toNat = r2.toNat * 2 ^ 54 + x1.toNat := by
      rw [hy1Div, hy1]
    have hStep : x1.toNat + r2.toNat * 2 ^ 54 = 127 * q1.toNat + r1.toNat := by omega
    calc x0.toNat + 2 ^ 54 * x1.toNat + 2 ^ 108 * x2.toNat + q1.toNat + q2.toNat * 2 ^ 54
        = x0.toNat + 2 ^ 54 * x1.toNat + 2 ^ 108 * (127 * q2.toNat + r2.toNat) +
            q1.toNat + q2.toNat * 2 ^ 54 := by rw [hx2Div]
      _ = x0.toNat + 2 ^ 54 * (x1.toNat + r2.toNat * 2 ^ 54) +
            127 * q2.toNat * 2 ^ 108 + q1.toNat + q2.toNat * 2 ^ 54 := by omega
      _ = x0.toNat + 2 ^ 54 * (127 * q1.toNat + r1.toNat) +
            127 * q2.toNat * 2 ^ 108 + q1.toNat + q2.toNat * 2 ^ 54 := by rw [hStep]
      _ = x0.toNat + r1.toNat * 2 ^ 54 +
            (q1.toNat + q2.toNat * 2 ^ 54) * (127 * 2 ^ 54 + 1) := by omega
  -- Evaluate LHS modulo fp61Mod via fp61Sub_val
  rw [fp61Sub_val (fp61SubExec pos q1) (q2 <<< 54) hStep1Lt hq2ShlLt]
  have hSub1 : (fp61SubExec pos q1).toNat % fp61Mod =
      (pos.toNat + (fp61Mod - q1.toNat)) % fp61Mod := fp61Sub_val pos q1 hPosLt hq1Lt
  have hLhsEq : ((fp61SubExec pos q1).toNat + (fp61Mod - (q2 <<< 54).toNat)) % fp61Mod =
      (pos.toNat + (fp61Mod - q1.toNat) + (fp61Mod - (q2 <<< 54).toNat)) % fp61Mod := by
    rw [← Nat.mod_add_mod, hSub1, Nat.mod_add_mod]
  rw [hLhsEq]
  -- Show both sides are congruent mod fp61Mod by adding (q1 + q2*2^54)
  have hExact : pos.toNat + (fp61Mod - q1.toNat) + (fp61Mod - (q2 <<< 54).toNat) +
      (q1.toNat + (q2 <<< 54).toNat) * fp61Mod =
      a.toNat * b.toNat + 2 * fp61Mod := by omega
  have hMod1 : (pos.toNat + (fp61Mod - q1.toNat) + (fp61Mod - (q2 <<< 54).toNat)) % fp61Mod =
      (pos.toNat + (fp61Mod - q1.toNat) + (fp61Mod - (q2 <<< 54).toNat) +
        (q1.toNat + (q2 <<< 54).toNat) * fp61Mod) % fp61Mod := by
    rw [Nat.add_mul_mod_self_right]
  rw [hMod1, hExact, Nat.add_mul_mod_self_right]

/-- Concrete `Fp61` corner-case multiplication witness: $(-1) \cdot (-1) \equiv 1 \pmod{p_{61}}$. -/
theorem fp61MulExec_minus_one_sq_witness :
    fp61MulExec (fp61ModU64 - 1) (fp61ModU64 - 1) = 1 ∧
    fp61AddExec (fp61ModU64 - 1) 1 = 0 := by
  decide

end Aurora.Exec.FieldsSoA
