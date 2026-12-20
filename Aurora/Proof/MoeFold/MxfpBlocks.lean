module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Core.Syntax
public import Aurora.Core.BunchedUmem
public import Aurora.Proof.LatticeBackends.FiniteSums
public import Aurora.Proof.PresSquares

public section

namespace Aurora.Proof.MoeFold

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Proof.MBP
open Aurora.Proof.PresSquares

/-! ## 1. Finite Sums (Reusing `Aurora.Proof.MBP.finSum`), Counting, Matrix Primitives, & Ring Integer Embedding -/

/-- Inner product `⟨u, v⟩ = ∑_i u_i * v_i` over any `CommRingModel R`. -/
@[expose] def innerVec {R : Type} (C : CommRingModel R) {n : Nat} (u v : Fin n → R) : R :=
  finSum C (fun i => C.mul (u i) (v i))

/-- Count positions in `Fin n` satisfying Boolean predicate `p`. -/
@[expose] def countFin : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | _ + 1, p => (if headFin p then 1 else 0) + countFin (tailFin p)

/-- Embed `Nat` into any `CommRingModel R`. -/
@[expose] def ofNatRing {R : Type} (C : CommRingModel R) : Nat → R
  | 0 => C.zero
  | n + 1 => C.add C.one (ofNatRing C n)

/-- Embed signed `Int` into any `CommRingModel R`. -/
@[expose] def ofIntRing {R : Type} (C : CommRingModel R) (z : Int) : R :=
  if 0 ≤ z then ofNatRing C z.toNat else C.neg (ofNatRing C (-z).toNat)

theorem finSum_zero {R : Type} (C : CommRingModel R) :
    {n : Nat} → finSum C (fun _ : Fin n => C.zero) = C.zero :=
  fun {n} => Aurora.Proof.LatticeBackends.finSum_zero C n

theorem finSum_mul {R : Type} (C : CommRingModel R) (c : R) :
    {n : Nat} → (f : Fin n → R) →
      C.mul (finSum C f) c = finSum C (fun i => C.mul (f i) c) :=
  fun {n} => Aurora.Proof.LatticeBackends.finSum_mul_right C c (w := n)

theorem finSum_swap {R : Type} (C : CommRingModel R) :
    {m n : Nat} → (f : Fin m → Fin n → R) →
      finSum C (fun i => finSum C (fun j => f i j)) =
        finSum C (fun j => finSum C (fun i => f i j)) :=
  fun {m n} => Aurora.Proof.LatticeBackends.finSum_swap C (m := m) (n := n)

theorem finSum_single {R : Type} (C : CommRingModel R) :
    {n : Nat} → (k : Fin n) → (f : Fin n → R) →
      finSum C (fun i => if k = i then f i else C.zero) = f k
  | 0, k, _ => Fin.elim0 k
  | n + 1, ⟨0, _⟩, f => by
    unfold finSum headFin tailFin
    have hTail : (fun j : Fin n =>
        if (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
        then f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ else C.zero) =
        (fun _ : Fin n => C.zero) := by
      funext j
      simp
    simp only [↓reduceIte, hTail, finSum_zero, C.add_zero]
  | n + 1, ⟨k' + 1, hk⟩, f => by
    unfold finSum headFin tailFin
    have hNe0 : (⟨k' + 1, hk⟩ : Fin (n + 1)) ≠ ⟨0, Nat.zero_lt_succ n⟩ := by
      intro h; cases congrArg Fin.val h
    have hTail : (fun j : Fin n =>
        if (⟨k' + 1, hk⟩ : Fin (n + 1)) = ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
        then f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ else C.zero) =
        (fun j : Fin n =>
          if (⟨k', Nat.lt_of_succ_lt_succ hk⟩ : Fin n) = j
          then f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ else C.zero) := by
      funext j
      by_cases hEq : (⟨k', Nat.lt_of_succ_lt_succ hk⟩ : Fin n) = j
      · have hEq' : (⟨k' + 1, hk⟩ : Fin (n + 1)) = ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ := by
          apply Fin.ext; exact congrArg (· + 1) (congrArg Fin.val hEq)
        simp [hEq, hEq']
      · have hNe' : (⟨k' + 1, hk⟩ : Fin (n + 1)) ≠ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ := by
          intro h; apply hEq; apply Fin.ext
          have hv : k' + 1 = j.val + 1 := congrArg Fin.val h
          exact Nat.succ.inj hv
        simp [hEq, hNe']
    simp only [hNe0, ↓reduceIte, C.zero_add, hTail]
    exact finSum_single C ⟨k', Nat.lt_of_succ_lt_succ hk⟩
      (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)

/-! ## 2. Block-32 `MXFP4` (`E2M1 × E8M0`) Dao–Thaler SVO & Sparse MoE Zero-Inactive-Work -/

/-- Exact ×2-scaled 16-entry signed `E2M1` integer mantissa palette representing
`{-6, -4, -3, -2, -1.5, -1, -0.5, -0, +0, +0.5, +1, +1.5, +2, +3, +4, +6}`. -/
@[expose] def e2m1PaletteInt (nib : Fin 16) : Int :=
  match nib.val with
  | 0  => -12
  | 1  => -8
  | 2  => -6
  | 3  => -4
  | 4  => -3
  | 5  => -2
  | 6  => -1
  | 7  => 0
  | 8  => 0
  | 9  => 1
  | 10 => 2
  | 11 => 3
  | 12 => 4
  | 13 => 6
  | 14 => 8
  | _  => 12

/-- Embed `E2M1` palette entry `nib` into any `CommRingModel R`. -/
@[expose] def e2m1Val {R : Type} (C : CommRingModel R) (nib : Fin 16) : R :=
  ofIntRing C (e2m1PaletteInt nib)

/-- One block-32 `MXFP4` tile (`32` 4-bit `E2M1` nibble indices sharing one `E8M0` scale factor). -/
structure Mxfp4Block32 (R : Type) where
  nibs  : Fin 32 → Fin 16
  scale : R

/-- Direct 32-term unpacked field dot product `∑_{i < 32} (scale * palette(nibs i)) * challenges i`. -/
@[expose] def mxfp4UnpackedDot {R : Type} (C : CommRingModel R)
    (blk : Mxfp4Block32 R) (challenges : Fin 32 → R) : R :=
  finSum C (fun i : Fin 32 => C.mul (C.mul blk.scale (e2m1Val C (blk.nibs i))) (challenges i))

/-- Dao–Thaler SVO addition-only bucket accumulation (`32` additions, `0` per-weight field muls!). -/
@[expose] def svoBucket {R : Type} (C : CommRingModel R)
    (nibs : Fin 32 → Fin 16) (challenges : Fin 32 → R) (b : Fin 16) : R :=
  finSum C (fun i : Fin 32 => if nibs i = b then challenges i else C.zero)

/-- Packed `MXFP4` SVO dot product: accumulate into 16 addition-only buckets, combine with the 16
`E2M1` palette constants, and apply 1 block-level `E8M0` scale multiplication. -/
@[expose] def mxfp4SvoDot {R : Type} (C : CommRingModel R)
    (blk : Mxfp4Block32 R) (challenges : Fin 32 → R) : R :=
  C.mul blk.scale (finSum C (fun b : Fin 16 => C.mul (e2m1Val C b) (svoBucket C blk.nibs challenges b)))

/-- **Block-32 `MXFP4` Dao–Thaler SVO Exactness (`mxfp4_block32_svo_exact`):**
Accumulating `challenges : Fin 32 → R` into 16 addition-only buckets by nibble `blk.nibs i`
(`0` per-weight field muls) and scaling once by `blk.scale` equals the full 32-term unpacked
field dot product over **any** `CommRingModel R`. -/
theorem mxfp4_block32_svo_exact {R : Type} (C : CommRingModel R)
    (blk : Mxfp4Block32 R) (challenges : Fin 32 → R) :
    mxfp4SvoDot C blk challenges = mxfp4UnpackedDot C blk challenges := by
  unfold mxfp4SvoDot svoBucket mxfp4UnpackedDot
  rw [mul_finSum C blk.scale]
  have hPush :
      (fun b : Fin 16 =>
        C.mul blk.scale (C.mul (e2m1Val C b)
          (finSum C (fun i : Fin 32 => if blk.nibs i = b then challenges i else C.zero)))) =
      (fun b : Fin 16 =>
        finSum C (fun i : Fin 32 =>
          if blk.nibs i = b
          then C.mul (C.mul blk.scale (e2m1Val C b)) (challenges i)
          else C.zero)) := by
    funext b
    rw [mul_finSum C (e2m1Val C b), mul_finSum C blk.scale]
    congr 1
    funext i
    by_cases hEq : blk.nibs i = b
    · simp only [hEq, ↓reduceIte, C.mul_assoc]
    · simp only [hEq, ↓reduceIte, C.mul_zero]
  rw [hPush, finSum_swap C]
  congr 1
  funext i
  exact finSum_single C (blk.nibs i)
    (fun b => C.mul (C.mul blk.scale (e2m1Val C b)) (challenges i))

/-! ### 2.0b 32-Wide Exact 14-Bit Signed Micro-Blocks (`[-4608, +4608]`) & `Fp61^3` TensorCore `int32` Non-Overflow -/

/-- Exact doubled `E2M1` range bound: every 4-bit nibble maps into `[-12, +12]`. -/
theorem e2m1PaletteInt_bounds (nib : Fin 16) :
    -12 ≤ e2m1PaletteInt nib ∧ e2m1PaletteInt nib ≤ 12 :=
  (by decide : ∀ k : Fin 16, -12 ≤ e2m1PaletteInt k ∧ e2m1PaletteInt k ≤ 12) nib

/-- Exact integer dot product of two 32-wide doubled `E2M1` micro-blocks (`∑_{i<32} (2 x_i)(2 w_i)`),
decoupling `E8M0` scales `S_{g,j}` to the `32×`-smaller block grid so L2 never spills. -/
@[expose] def mxfp4MicroBlockDotInt (xNibs wNibs : Fin 32 → Fin 16) : Int :=
  finSum intRingModel (fun i : Fin 32 => e2m1PaletteInt (xNibs i) * e2m1PaletteInt (wNibs i))

private theorem finSum_int_bounds :
    {n : Nat} → (B : Int) → (f : Fin n → Int) →
    (∀ i : Fin n, -B ≤ f i ∧ f i ≤ B) →
      -((n : Int) * B) ≤ finSum intRingModel f ∧ finSum intRingModel f ≤ (n : Int) * B
  | 0, _, _, _ => by
    simp [finSum, intRingModel]
  | n + 1, B, f, hB => by
    unfold finSum
    have h0 : -B ≤ headFin f ∧ headFin f ≤ B := hB ⟨0, Nat.zero_lt_succ n⟩
    have ih := finSum_int_bounds B (tailFin f) (fun j => hB ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
    change -(((n + 1 : Nat) : Int) * B) ≤ headFin f + finSum intRingModel (tailFin f) ∧
           headFin f + finSum intRingModel (tailFin f) ≤ ((n + 1 : Nat) : Int) * B
    have hStep : ((n + 1 : Nat) : Int) * B = B + (n : Int) * B := by
      have hNat : ((n + 1 : Nat) : Int) = 1 + (n : Int) := by omega
      rw [hNat, Int.add_mul, Int.one_mul]
    rw [hStep]
    exact ⟨by omega, by omega⟩

private theorem e2m1_prod_bounds (a b : Fin 16) :
    -144 ≤ e2m1PaletteInt a * e2m1PaletteInt b ∧ e2m1PaletteInt a * e2m1PaletteInt b ≤ 144 := by
  have ha := e2m1PaletteInt_bounds a
  have hb := e2m1PaletteInt_bounds b
  have hL : 0 ≤ (12 + e2m1PaletteInt a) * (12 + e2m1PaletteInt b) :=
    Int.mul_nonneg (by omega) (by omega)
  have hR : 0 ≤ (12 - e2m1PaletteInt a) * (12 - e2m1PaletteInt b) :=
    Int.mul_nonneg (by omega) (by omega)
  have hM1 : 0 ≤ (12 + e2m1PaletteInt a) * (12 - e2m1PaletteInt b) :=
    Int.mul_nonneg (by omega) (by omega)
  have hM2 : 0 ≤ (12 - e2m1PaletteInt a) * (12 + e2m1PaletteInt b) :=
    Int.mul_nonneg (by omega) (by omega)
  have hE1 : (12 + e2m1PaletteInt a) * (12 + e2m1PaletteInt b) =
      144 + 12 * e2m1PaletteInt a + 12 * e2m1PaletteInt b + e2m1PaletteInt a * e2m1PaletteInt b := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have hc : e2m1PaletteInt a * 12 = 12 * e2m1PaletteInt a := Int.mul_comm _ _
    omega
  have hE2 : (12 - e2m1PaletteInt a) * (12 - e2m1PaletteInt b) =
      144 - 12 * e2m1PaletteInt a - 12 * e2m1PaletteInt b + e2m1PaletteInt a * e2m1PaletteInt b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hc : e2m1PaletteInt a * 12 = 12 * e2m1PaletteInt a := Int.mul_comm _ _
    omega
  have hE3 : (12 + e2m1PaletteInt a) * (12 - e2m1PaletteInt b) =
      144 + 12 * e2m1PaletteInt a - 12 * e2m1PaletteInt b - e2m1PaletteInt a * e2m1PaletteInt b := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub]
    have hc : e2m1PaletteInt a * 12 = 12 * e2m1PaletteInt a := Int.mul_comm _ _
    omega
  have hE4 : (12 - e2m1PaletteInt a) * (12 + e2m1PaletteInt b) =
      144 - 12 * e2m1PaletteInt a + 12 * e2m1PaletteInt b - e2m1PaletteInt a * e2m1PaletteInt b := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
    have hc : e2m1PaletteInt a * 12 = 12 * e2m1PaletteInt a := Int.mul_comm _ _
    omega
  omega

/-- **32-Wide Exact 14-Bit Signed Micro-Block Bound (`mxfp4_microBlock32_dot_bounds`):**
Every 32-wide doubled `E2M1` micro-block dot product `∑_{i<32} (2 x_i)(2 w_i)` lies strictly inside
`[-4608, +4608] ⊂ (-2^13, +2^13)` (exact 14-bit signed integer with zero float rounding/carries). -/
theorem mxfp4_microBlock32_dot_bounds (xNibs wNibs : Fin 32 → Fin 16) :
    -4608 ≤ mxfp4MicroBlockDotInt xNibs wNibs ∧
    mxfp4MicroBlockDotInt xNibs wNibs ≤ 4608 ∧
    -(2 ^ 13 : Int) < mxfp4MicroBlockDotInt xNibs wNibs ∧
    mxfp4MicroBlockDotInt xNibs wNibs < (2 ^ 13 : Int) := by
  have h := finSum_int_bounds 144
    (fun i : Fin 32 => e2m1PaletteInt (xNibs i) * e2m1PaletteInt (wNibs i))
    (fun i => e2m1_prod_bounds (xNibs i) (wNibs i))
  unfold mxfp4MicroBlockDotInt
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Scale-decoupled 32-wide micro-block factoring: block scales `sX, sW` factor outside the
32-wide exact integer micro-block dot product (`32×`-smaller block-scale grid). -/
theorem mxfp4_microBlock32_decoupled_scale_exact (sX sW : Int) (xNibs wNibs : Fin 32 → Fin 16) :
    finSum intRingModel (fun i : Fin 32 =>
      (sX * e2m1PaletteInt (xNibs i)) * (sW * e2m1PaletteInt (wNibs i))) =
      (sX * sW) * mxfp4MicroBlockDotInt xNibs wNibs := by
  unfold mxfp4MicroBlockDotInt
  change finSum intRingModel (fun i : Fin 32 =>
      (sX * e2m1PaletteInt (xNibs i)) * (sW * e2m1PaletteInt (wNibs i))) =
    intRingModel.mul (sX * sW) (finSum intRingModel (fun i : Fin 32 =>
      e2m1PaletteInt (xNibs i) * e2m1PaletteInt (wNibs i)))
  rw [mul_finSum intRingModel (sX * sW)]
  congr 1
  funext i
  exact intRingModel.mul_four_interchange sX (e2m1PaletteInt (xNibs i)) sW (e2m1PaletteInt (wNibs i))

/-- Maximum projection column count (`248,320`, e.g. large-vocab MoE LM head) for 24-limb
`uint8 × int8 -> int32` TensorCore `Fp61^3` limb contraction. -/
@[expose] def tensorCoreMaxCols : Nat := 248320

/-- Single-limb `uint8 × int8 -> int32` TensorCore contraction accumulator for 24-limb `Fp61^3`. -/
@[expose] def tensorCoreLimbAcc {cols : Nat}
    (uLimb : Fin cols → UInt8) (wNib : Fin cols → Fin 16) : Int :=
  finSum intRingModel (fun j : Fin cols => ((uLimb j).toNat : Int) * e2m1PaletteInt (wNib j))

private theorem uint8_e2m1_prod_bounds (u : UInt8) (w : Fin 16) :
    -3060 ≤ (u.toNat : Int) * e2m1PaletteInt w ∧
    (u.toNat : Int) * e2m1PaletteInt w ≤ 3060 := by
  have hu : u.toNat ≤ 255 := by
    have hlt : u.toNat < 256 := u.toBitVec.isLt
    omega
  have hw := e2m1PaletteInt_bounds w
  have hNonNeg : 0 ≤ (u.toNat : Int) := Int.natCast_nonneg _
  have h1 : (u.toNat : Int) * e2m1PaletteInt w ≤ (u.toNat : Int) * 12 := by
    have hD : 0 ≤ (u.toNat : Int) * (12 - e2m1PaletteInt w) :=
      Int.mul_nonneg hNonNeg (by omega)
    rw [Int.mul_sub] at hD; omega
  have h2 : -((u.toNat : Int) * 12) ≤ (u.toNat : Int) * e2m1PaletteInt w := by
    have hD : 0 ≤ (u.toNat : Int) * (e2m1PaletteInt w + 12) :=
      Int.mul_nonneg hNonNeg (by omega)
    rw [Int.mul_add] at hD; omega
  omega

/-- **24-Limb `uint8 × int8 -> int32` TensorCore `Fp61^3` Non-Overflow (`tensorCore_fp61x3_int32_no_overflow`):**
Across up to `tensorCoreMaxCols = 248,320` columns, every `uint8 × int8` (`[0,255] × [-12,+12]`)
limb contraction satisfies `|acc| ≤ 248,320 * 12 * 255 = 759,859,200 < 2^31 - 1`, guaranteeing
**zero `int32` accumulator overflow** on TensorCore hardware! -/
theorem tensorCore_fp61x3_int32_no_overflow {cols : Nat} (hCols : cols ≤ tensorCoreMaxCols)
    (uLimb : Fin cols → UInt8) (wNib : Fin cols → Fin 16) :
    -759859200 ≤ tensorCoreLimbAcc uLimb wNib ∧
    tensorCoreLimbAcc uLimb wNib ≤ 759859200 ∧
    -((2 ^ 31 - 1 : Int)) < tensorCoreLimbAcc uLimb wNib ∧
    tensorCoreLimbAcc uLimb wNib < (2 ^ 31 - 1 : Int) := by
  have h := finSum_int_bounds 3060
    (fun j : Fin cols => ((uLimb j).toNat : Int) * e2m1PaletteInt (wNib j))
    (fun j => uint8_e2m1_prod_bounds (uLimb j) (wNib j))
  unfold tensorCoreLimbAcc
  unfold tensorCoreMaxCols at hCols
  omega

/-- Exact arithmetic check for the `248,320`-column `uint8 × int8` TensorCore `int32` headroom. -/
theorem tensorCore_maxCols_headroom_exact :
    tensorCoreMaxCols * 12 * 255 = 759859200 ∧ 759859200 < 2 ^ 31 - 1 := by
  decide

/-! ### 2.1 Sparse MoE Zero-Inactive-Work (`sparseMoe_active_only_eq_full`) -/

/-- Router sparsity contract: gating weight is identically `0` on every unrouted expert outside
the `Hotwire`-indexed active expert list `active`. -/
@[expose] def RouterSparsity {R : Type} {numExperts : Nat} (C : CommRingModel R)
    (gate : Fin numExperts → R) (active : List (Fin numExperts)) : Prop :=
  ∀ e : Fin numExperts, e ∉ active → gate e = C.zero

/-- Closed concrete witness establishing `RouterSparsity` for a 4-expert MoE with 2 active experts. -/
theorem routerSparsity_concrete_witness :
    let active : List (Fin 4) := [⟨0, by decide⟩, ⟨2, by decide⟩]
    let gate : Fin 4 → Int := fun e => if e.val = 0 ∨ e.val = 2 then 3 else 0
    RouterSparsity intRingModel gate active := by
  dsimp only
  intro e hNot
  rcases e with ⟨v, hv⟩
  match v with
  | 0 => exact False.elim (hNot (.head _))
  | 1 => rfl
  | 2 => exact False.elim (hNot (.tail _ (.head _)))
  | 3 => rfl
  | _ + 4 => omega

/-- Full `E`-expert MoE sum across all experts `0 .. E - 1`. -/
@[expose] def moeFullSum {R : Type} {numExperts : Nat} (C : CommRingModel R)
    (gate expertOut : Fin numExperts → R) : R :=
  finSum C (fun e => C.mul (gate e) (expertOut e))

/-- Active-only MoE sum iterating strictly over `active` (`0` reads and `0` muls on inactive tiles). -/
@[expose] def moeActiveSum {R : Type} {numExperts : Nat} (C : CommRingModel R)
    (gate expertOut : Fin numExperts → R) : List (Fin numExperts) → R
  | [] => C.zero
  | e :: es => C.add (C.mul (gate e) (expertOut e)) (moeActiveSum C gate expertOut es)

private theorem moeActiveSum_eq_filtered_finSum {R : Type} {numExperts : Nat}
    (C : CommRingModel R) (gate expertOut : Fin numExperts → R) :
    (active : List (Fin numExperts)) → ListNodup active →
      moeActiveSum C gate expertOut active =
        finSum C (fun e => if memBool e active then C.mul (gate e) (expertOut e) else C.zero)
  | [], _ => (finSum_zero C).symm
  | a :: as, ⟨hNotIn, hNodup⟩ => by
    unfold moeActiveSum
    rw [moeActiveSum_eq_filtered_finSum C gate expertOut as hNodup]
    have hSplit :
        (fun e : Fin numExperts =>
          if memBool e (a :: as) then C.mul (gate e) (expertOut e) else C.zero) =
        (fun e : Fin numExperts =>
          C.add
            (if a = e then C.mul (gate e) (expertOut e) else C.zero)
            (if memBool e as then C.mul (gate e) (expertOut e) else C.zero)) := by
      funext e
      by_cases hea : a = e
      · subst hea
        have hMemHead : memBool a (a :: as) = true := by simp [memBool]
        have hMemTail : memBool a as = false := by
          cases hM : memBool a as with
          | false => rfl
          | true => exact False.elim (hNotIn ((memBool_eq_true_iff a as).mp hM))
        simp [hMemHead, hMemTail, C.add_zero]
      · have hNe : e ≠ a := fun h => hea h.symm
        have hMemCons : memBool e (a :: as) = memBool e as := by simp [memBool, hNe]
        simp [hea, hMemCons, C.zero_add]
    rw [hSplit, finSum_add C, finSum_single C a]

/-- **Sparse MoE Zero-Inactive-Work Exactness (`sparseMoe_active_only_eq_full`):**
When the router mask zeroes all experts outside the duplicate-free active list `active`, evaluating
strictly over the `k_act` active experts (`moeActiveSum`) equals the full `E`-expert MoE sum
(`moeFullSum`), incurring `0` reads and `0` field multiplications on inactive expert parameters. -/
theorem sparseMoe_active_only_eq_full {R : Type} {numExperts : Nat}
    (C : CommRingModel R) (gate expertOut : Fin numExperts → R)
    (active : List (Fin numExperts))
    (hNodup : ListNodup active)
    (hSparse : RouterSparsity C gate active) :
    moeActiveSum C gate expertOut active = moeFullSum C gate expertOut := by
  rw [moeActiveSum_eq_filtered_finSum C gate expertOut active hNodup]
  unfold moeFullSum
  congr 1
  funext e
  cases hMem : memBool e active with
  | true => simp
  | false =>
    have hNotIn : e ∉ active := fun hIn => by
      have hT := (memBool_eq_true_iff e active).mpr hIn
      rw [hMem] at hT
      cases hT
    simp [hSparse e hNotIn, C.zero_mul]

/-- Inactive expert invariance: modifying any unrouted expert output (`e ∉ active`) leaves
`moeActiveSum` untouched (`0` memory reads from inactive parameter tiles). -/
theorem sparseMoe_inactive_zero_reads {R : Type} {numExperts : Nat}
    (C : CommRingModel R) (gate out₁ out₂ : Fin numExperts → R) :
    (active : List (Fin numExperts)) →
    (∀ e ∈ active, out₁ e = out₂ e) →
      moeActiveSum C gate out₁ active = moeActiveSum C gate out₂ active
  | [], _ => rfl
  | a :: as, hAgree => by
    unfold moeActiveSum
    rw [hAgree a (.head _),
        sparseMoe_inactive_zero_reads C gate out₁ out₂ as (fun e he => hAgree e (.tail _ he))]

/-! ### 6.1 64-Bit `Windowed-Ziv` Deterministic Accumulator (`windowedZiv_fits_int53_exact`) -/

/-- One aligned 32-wide `MXFP4` micro-block inside a 34-bit relative exponent window
(`relShift ≤ 26`, exact integer micro-block dot in `[-4608, +4608]`). -/
structure WindowedZivBlock where
  xNibs    : Fin 32 → Fin 16
  wNibs    : Fin 32 → Fin 16
  relShift : Nat
  hShift   : relShift ≤ 26

/-- Shifted exact integer contribution of one 32-wide micro-block inside the `Windowed-Ziv` window. -/
@[expose] def windowedZivTerm (b : WindowedZivBlock) : Int :=
  mxfp4MicroBlockDotInt b.xNibs b.wNibs * ((Nat.pow 2 b.relShift : Nat) : Int)

/-- Deterministic `Windowed-Ziv` integer accumulator across `kBlocks` aligned 32-wide micro-blocks. -/
@[expose] def windowedZivAcc {kBlocks : Nat} (blocks : Fin kBlocks → WindowedZivBlock) : Int :=
  finSum intRingModel (fun j => windowedZivTerm (blocks j))

private theorem windowedZivTerm_bounds (b : WindowedZivBlock) :
    -(4608 * ((Nat.pow 2 26 : Nat) : Int)) ≤ windowedZivTerm b ∧
    windowedZivTerm b ≤ 4608 * ((Nat.pow 2 26 : Nat) : Int) := by
  have hDot := mxfp4_microBlock32_dot_bounds b.xNibs b.wNibs
  have hPowLe : Nat.pow 2 b.relShift ≤ Nat.pow 2 26 :=
    Nat.pow_le_pow_right (by decide) b.hShift
  have hPowPos : 0 ≤ ((Nat.pow 2 b.relShift : Nat) : Int) := Int.natCast_nonneg _
  have hShiftLe : ((Nat.pow 2 b.relShift : Nat) : Int) ≤ ((Nat.pow 2 26 : Nat) : Int) := by omega
  have hUpper1 : windowedZivTerm b ≤ 4608 * ((Nat.pow 2 b.relShift : Nat) : Int) := by
    unfold windowedZivTerm
    have hD : 0 ≤ (4608 - mxfp4MicroBlockDotInt b.xNibs b.wNibs) *
        ((Nat.pow 2 b.relShift : Nat) : Int) :=
      Int.mul_nonneg (by omega) hPowPos
    rw [Int.sub_mul] at hD; omega
  have hUpper2 : 4608 * ((Nat.pow 2 b.relShift : Nat) : Int) ≤ 4608 * ((Nat.pow 2 26 : Nat) : Int) := by
    have hD : 0 ≤ (4608 : Int) * (((Nat.pow 2 26 : Nat) : Int) - ((Nat.pow 2 b.relShift : Nat) : Int)) :=
      Int.mul_nonneg (by decide) (by omega)
    rw [Int.mul_sub] at hD; omega
  have hLower1 : -(4608 * ((Nat.pow 2 b.relShift : Nat) : Int)) ≤ windowedZivTerm b := by
    unfold windowedZivTerm
    have hD : 0 ≤ (mxfp4MicroBlockDotInt b.xNibs b.wNibs + 4608) *
        ((Nat.pow 2 b.relShift : Nat) : Int) :=
      Int.mul_nonneg (by omega) hPowPos
    rw [Int.add_mul] at hD; omega
  exact ⟨by omega, by omega⟩

/-- **64-Bit `Windowed-Ziv` Deterministic Accumulator Exact Fit (`windowedZiv_fits_int53_exact`):**
Accumulating up to `K_blocks ≤ 8192` aligned 32-wide micro-block dot products (`|dot| ≤ 4608`)
shifted into a 34-bit relative exponent window (`shift ≤ 26`) has exact magnitude
`≤ 8192 * 4608 * 2^26 < 2^52 < 2^53`, fitting losslessly inside a single 64-bit signed integer /
IEEE-754 mantissa without 640-bit Kulisch hardware. -/
theorem windowedZiv_fits_int53_exact {kBlocks : Nat} (hK : kBlocks ≤ 8192)
    (blocks : Fin kBlocks → WindowedZivBlock) :
    (windowedZivAcc blocks).natAbs ≤ 8192 * 4608 * Nat.pow 2 26 ∧
    8192 * 4608 * Nat.pow 2 26 < Nat.pow 2 52 ∧
    Nat.pow 2 52 < Nat.pow 2 53 ∧
    (windowedZivAcc blocks).natAbs < Nat.pow 2 53 := by
  have hBnd := finSum_int_bounds (4608 * ((Nat.pow 2 26 : Nat) : Int))
    (fun j => windowedZivTerm (blocks j))
    (fun j => windowedZivTerm_bounds (blocks j))
  have hArith : 8192 * 4608 * Nat.pow 2 26 < Nat.pow 2 52 ∧ Nat.pow 2 52 < Nat.pow 2 53 := by
    decide
  have hScale : ((kBlocks : Int) * (4608 * ((Nat.pow 2 26 : Nat) : Int))) ≤
      ((8192 * 4608 * Nat.pow 2 26 : Nat) : Int) := by
    have hKInt : (kBlocks : Int) ≤ (8192 : Int) := by omega
    have hPos : 0 ≤ (4608 * ((Nat.pow 2 26 : Nat) : Int)) := by decide
    have hD : 0 ≤ ((8192 : Int) - (kBlocks : Int)) * (4608 * ((Nat.pow 2 26 : Nat) : Int)) :=
      Int.mul_nonneg (by omega) hPos
    rw [Int.sub_mul] at hD
    have hEq : (8192 : Int) * (4608 * ((Nat.pow 2 26 : Nat) : Int)) =
        ((8192 * 4608 * Nat.pow 2 26 : Nat) : Int) := by decide
    omega
  have hAbs : (windowedZivAcc blocks).natAbs ≤ 8192 * 4608 * Nat.pow 2 26 := by
    unfold windowedZivAcc
    omega
  exact ⟨hAbs, hArith.1, hArith.2, by omega⟩

/-- Closed concrete witness for `mxfp4_block32_svo_exact` over `intRingModel`. -/
theorem mxfp4_block32_svo_concrete_witness :
    let blk : Mxfp4Block32 Int :=
      { nibs := fun i => ⟨i.val % 16, Nat.mod_lt _ (by decide)⟩, scale := 4 }
    let ch : Fin 32 → Int := fun i => Int.ofNat (i.val + 1)
    mxfp4SvoDot intRingModel blk ch = mxfp4UnpackedDot intRingModel blk ch :=
  mxfp4_block32_svo_exact intRingModel _ _

end Aurora.Proof.MoeFold

end
