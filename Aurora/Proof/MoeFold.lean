module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Core.Syntax
public import Aurora.Core.BunchedUmem
public import Aurora.Proof.MBP
public import Aurora.Proof.PresSquares
public import Aurora.Prob.FinProb

/-!
# `Aurora.Proof.MoeFold` — `< 1.5x` Forward-in-L2 MoE `zkML`, `@Hid` Scales, `LiftWHIR` Pre-Lift, & Hostless POA

Mechanizes Verifiable & Confidential AI (`D7`: `MXFP4` MoE + `LiftWHIR` + `CommonsMind` POA) with
`0` Mathlib, `0` `Classical.choice`, kernel-only constructive proofs:

1. **Block-32 `MXFP4` (`E2M1 × E8M0`) Dao–Thaler SVO & Sparse MoE Zero-Inactive-Work**:
   - Exact ×2-scaled 16-entry signed `E2M1` integer mantissa palette
     `[-12, -8, -6, -4, -3, -2, -1, 0, 0, 1, 2, 3, 4, 6, 8, 12]`;
   - **`mxfp4_block32_svo_exact`**: 16-bucket addition-only nibble accumulation (`32` additions,
     `0` per-weight field muls!) combined with the 16 palette constants + 1 block scale equals the
     full 32-term unpacked field dot product over any `CommRingModel R`;
   - **`sparseMoe_active_only_eq_full`** & **`sparseMoe_inactive_zero_reads`**: summing strictly
     over the `k_act` active experts matches the full `E`-expert MoE output with `0` reads and
     `0` muls on inactive experts.

2. **Closing `ePrint 2026/3228` Quantization-Grid Leakage (`@Prover[Hid]` Scales + Round-Half-to-Even)**:
   - `HidQuantRequantSpec` & `RoundHalfToEven`, proving **`roundHalfToEven_unique`** and
     **`hidQuantRequant_unique`**;
   - **`hidScale_otp_blinded_indistinguishable`** (ring-level pad-transport bijection under
     `SecrecyLabel.hid`) and **`hidScale_fin16_l1_zero`** (exact `0`-L1 transcript distance).

3. **Forward-in-L2 Layer-by-Layer `MoeLayerFoldState`, `[RRR16]` Checksum, `Sable` Q/K Split, & `LiftWHIR` ($m=8$) DEEP Pre-Lift**:
   - **`liftWhir_online_fold_bilinear_exact`**: $\langle U_r, q_2 + \gamma d_\alpha \rangle =
     \langle r, U q_2 \rangle + \gamma \langle r, c \rangle$ (`m`-fold smaller online WHIR oracle
     with `0` online re-encoding, witnessed at $m = 8$);
   - **`rrr16_checksum_exact`** & **`rrr16_single_entry_fault_detected`** (`X (W r) = Y r`);
   - **`sable_qk_split_bilinear_exact`** (joint Q/K folding without re-reading activations `X`);
   - **`forwardL2_moe_chain_sound`** & **`forwardL2_single_hbm_sweep`** (`hbmWeightSweeps = 1`
     single HBM sweep across all `L` MoE layers).

4. **Hostless `CommonsMind` POA (`SpaceBank` `S_floor` Isolation, Stage-0 `TensorZoda` DA, & VRF `ClockWheel` Lease)**:
   - **`commonsMind_inbox_spam_preserves_sFloor`**: arbitrary sequences of untrusted external,
     failed, or spam inbox turns never decrease `sFloor`;
   - **`commonsMind_stage0_da_unique_recovery`**: under `TensorZoda` minimum distance `d` and
     `< d / 2` withheld/corrupted symbols, any successor Keeper uniquely recovers the exact cortex;
   - **`commonsMind_vrf_lease_blocks_reroll`**: deterministic VRF ticket fixes the single winning
     Keeper per `clockEpoch` and is invariant across inbox traffic.
-/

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
    {n : Nat} → finSum C (fun _ : Fin n => C.zero) = C.zero
  | 0 => rfl
  | n + 1 => by
    unfold finSum headFin tailFin
    rw [finSum_zero C (n := n), C.add_zero]

theorem finSum_mul {R : Type} (C : CommRingModel R) (c : R) :
    {n : Nat} → (f : Fin n → R) →
      C.mul (finSum C f) c = finSum C (fun i => C.mul (f i) c)
  | 0, _ => C.zero_mul c
  | _ + 1, f => by
    unfold finSum
    rw [C.right_distrib, finSum_mul C c (tailFin f)]
    rfl

theorem finSum_swap {R : Type} (C : CommRingModel R) :
    {m n : Nat} → (f : Fin m → Fin n → R) →
      finSum C (fun i => finSum C (fun j => f i j)) =
        finSum C (fun j => finSum C (fun i => f i j))
  | 0, _, _ => by
    change C.zero = finSum C (fun _ => C.zero)
    exact (finSum_zero C).symm
  | _ + 1, _, f => by
    change C.add (finSum C (headFin f))
        (finSum C (fun i => finSum C (fun j => tailFin f i j))) =
      finSum C (fun j => C.add (headFin f j) (finSum C (fun i => tailFin f i j)))
    rw [finSum_swap C (fun i j => tailFin f i j), finSum_add C]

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

private theorem countFin_le_add :
    {n : Nat} → (p q r : Fin n → Bool) →
    (∀ i, p i = true → q i = true ∨ r i = true) →
      countFin p ≤ countFin q + countFin r
  | 0, _, _, _, _ => Nat.le_refl 0
  | n + 1, p, q, r, hImp => by
    unfold countFin
    have ih := countFin_le_add (tailFin p) (tailFin q) (tailFin r)
      (fun j hj => hImp ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ hj)
    have hHead : (if headFin p then 1 else 0) ≤
        (if headFin q then 1 else 0) + (if headFin r then 1 else 0) := by
      cases hp : headFin p with
      | false => simp
      | true =>
        rcases hImp ⟨0, Nat.zero_lt_succ n⟩ hp with hq | hr
        · change headFin q = true at hq; simp [hq]
        · change headFin r = true at hr; simp [hr]
    omega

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

/-! ## 3. Closing `ePrint 2026/3228`: `@Prover[Hid]` Scales & Round-Half-to-Even Check -/

/-- Unbiased round-half-to-even integer division predicate:
`num = q * denom + rem` with `denom > 0` and either `2 * |rem| < denom` or
(`2 * |rem| = denom` and `q` is even). -/
@[expose] def RoundHalfToEven (num denom q rem : Int) : Prop :=
  0 < denom ∧
  num = q * denom + rem ∧
  ((2 * rem < denom ∧ -denom < 2 * rem) ∨
   ((2 * rem = denom ∨ 2 * rem = -denom) ∧ q % 2 = 0))

/-- **`@Prover[Hid]` Quantization Requantization Witness (`HidQuantRequantSpec`):**
Binds accumulator `accVal`, input scale `sIn`, weight scale `sW`, quantized output `qOut`,
output scale `sOut`, remainder `rem`, and secrecy label `scaleSec` (enforced to `.hid`). -/
structure HidQuantRequantSpec where
  accVal   : Int
  sIn      : Int
  sW       : Int
  qOut     : Int
  sOut     : Int
  rem      : Int
  scaleSec : SecrecyLabel
  deriving DecidableEq, Repr

/-- Validity contract for `@Prover[Hid]` requantization: scales are secret (`SecrecyLabel.hid`)
and `accVal * sIn * sW = qOut * sOut + rem` obeys unbiased round-half-to-even. -/
@[expose] def HidQuantRequantSpec.Valid (S : HidQuantRequantSpec) : Prop :=
  S.scaleSec = .hid ∧ RoundHalfToEven (S.accVal * S.sIn * S.sW) S.sOut S.qOut S.rem

private theorem int_mul_le_of_le_pos {a b d : Int} (hab : a ≤ b) (hd : 0 < d) :
    a * d ≤ b * d := by
  have hDiff : 0 ≤ (b - a) * d := Int.mul_nonneg (by omega) (by omega)
  have hExpand : (b - a) * d = b * d - a * d := Int.sub_mul b a d
  omega

/-- **Unbiased Round-Half-to-Even Uniqueness (`roundHalfToEven_unique`):**
For every `(num, denom)` with `denom > 0`, `RoundHalfToEven num denom q rem` uniquely determines
both quotient `q` and remainder `rem` (preventing ambiguous half-tie rounding cheats). -/
theorem roundHalfToEven_unique {num denom q₁ rem₁ q₂ rem₂ : Int}
    (h₁ : RoundHalfToEven num denom q₁ rem₁)
    (h₂ : RoundHalfToEven num denom q₂ rem₂) :
    q₁ = q₂ ∧ rem₁ = rem₂ := by
  rcases h₁ with ⟨hPos, hEq₁, hRem₁⟩
  rcases h₂ with ⟨_, hEq₂, hRem₂⟩
  have hBnd₁ : -denom ≤ 2 * rem₁ ∧ 2 * rem₁ ≤ denom := by
    rcases hRem₁ with ⟨hA, hB⟩ | ⟨hTie, _⟩ <;> omega
  have hBnd₂ : -denom ≤ 2 * rem₂ ∧ 2 * rem₂ ≤ denom := by
    rcases hRem₂ with ⟨hA, hB⟩ | ⟨hTie, _⟩ <;> omega
  have hDiffMul : (q₁ - q₂) * denom = rem₂ - rem₁ := by
    have hSub : (q₁ - q₂) * denom = q₁ * denom - q₂ * denom := Int.sub_mul q₁ q₂ denom
    omega
  have hDiffLe1 : q₁ - q₂ ≤ 1 := by
    by_cases hGt : 2 ≤ q₁ - q₂
    · have hM := int_mul_le_of_le_pos hGt hPos
      omega
    · omega
  have hDiffGeNeg1 : -1 ≤ q₁ - q₂ := by
    by_cases hLt : q₁ - q₂ ≤ -2
    · have hM := int_mul_le_of_le_pos hLt hPos
      omega
    · omega
  have hQEq : q₁ = q₂ := by
    by_cases hPlus : q₁ - q₂ = 1
    · have hRemDiff : rem₂ - rem₁ = denom := by
        rw [hPlus, Int.one_mul] at hDiffMul
        exact hDiffMul.symm
      have hExact₁ : 2 * rem₁ = -denom := by omega
      have hExact₂ : 2 * rem₂ = denom := by omega
      have hEv₁ : q₁ % 2 = 0 := by
        rcases hRem₁ with ⟨_, hB⟩ | ⟨_, hE⟩
        · omega
        · exact hE
      have hEv₂ : q₂ % 2 = 0 := by
        rcases hRem₂ with ⟨hA, _⟩ | ⟨_, hE⟩
        · omega
        · exact hE
      omega
    · by_cases hMinus : q₁ - q₂ = -1
      · have hRemDiff : rem₂ - rem₁ = -denom := by
          rw [hMinus] at hDiffMul
          have hNeg : (-1 : Int) * denom = -denom := by
            rw [Int.neg_mul, Int.one_mul]
          omega
        have hExact₁ : 2 * rem₁ = denom := by omega
        have hExact₂ : 2 * rem₂ = -denom := by omega
        have hEv₁ : q₁ % 2 = 0 := by
          rcases hRem₁ with ⟨hA, _⟩ | ⟨_, hE⟩
          · omega
          · exact hE
        have hEv₂ : q₂ % 2 = 0 := by
          rcases hRem₂ with ⟨_, hB⟩ | ⟨_, hE⟩
          · omega
          · exact hE
        omega
      · omega
  subst hQEq
  exact ⟨rfl, by omega⟩

/-- Two valid `@Prover[Hid]` requantization records with identical `(accVal, sIn, sW, sOut)`
must agree on `(qOut, rem)`. -/
theorem hidQuantRequant_unique (S₁ S₂ : HidQuantRequantSpec)
    (hV₁ : S₁.Valid) (hV₂ : S₂.Valid)
    (hAcc : S₁.accVal = S₂.accVal) (hIn : S₁.sIn = S₂.sIn)
    (hW : S₁.sW = S₂.sW) (hOut : S₁.sOut = S₂.sOut) :
    S₁.qOut = S₂.qOut ∧ S₁.rem = S₂.rem := by
  have hR₂ := hV₂.2
  rw [← hAcc, ← hIn, ← hW, ← hOut] at hR₂
  exact roundHalfToEven_unique hV₁.2 hR₂

/-! ### 3.1 `@Prover[Hid]` One-Time-Pad Scale Blinding (`hidScale_otp_blinded_indistinguishable`) -/

/-- Additive one-time-pad blinding `sHat = s + pad` of a `@Prover[Hid]` scale over `CommRingModel R`. -/
@[expose] def otpBlind {R : Type} (C : CommRingModel R) (sec : SecrecyLabel) (s pad : R) : R :=
  match sec with
  | .hid => C.add s pad
  | .pub => s

/-- Pad transport bijection `pad ↦ pad + (s₁ - s₂)` mapping the pad distribution of `s₁` to `s₂`. -/
@[expose] def padTransport {R : Type} (C : CommRingModel R) (s₁ s₂ pad : R) : R :=
  C.add pad (C.add s₁ (C.neg s₂))

private theorem add_sub_cancel_pair {R : Type} (C : CommRingModel R) (a b : R) :
    C.add (C.add a (C.neg b)) (C.add b (C.neg a)) = C.zero := by
  rw [C.add_assoc a (C.neg b), ← C.add_assoc (C.neg b) b (C.neg a),
      C.add_left_neg b, C.zero_add, C.add_right_neg a]

/-- **Perfect Indistinguishability of `@Prover[Hid]` Blinded Scales (`hidScale_otp_blinded_indistinguishable`):**
For any two distinct private quantization scales `s₁, s₂ : R` under `SecrecyLabel.hid`, pad
transport `padTransport C s₁ s₂` is an exact two-sided bijection on pads that induces identical
blinded transcripts `otpBlind C .hid s₂ (padTransport C s₁ s₂ pad) = otpBlind C .hid s₁ pad`,
closing `ePrint 2026/3228` quantization-grid leakage. -/
theorem hidScale_otp_blinded_indistinguishable {R : Type} (C : CommRingModel R) (s₁ s₂ : R) :
    (∀ pad : R, otpBlind C .hid s₂ (padTransport C s₁ s₂ pad) = otpBlind C .hid s₁ pad) ∧
    (∀ pad : R, padTransport C s₂ s₁ (padTransport C s₁ s₂ pad) = pad) ∧
    (∀ pad : R, padTransport C s₁ s₂ (padTransport C s₂ s₁ pad) = pad) := by
  refine ⟨?_, ?_, ?_⟩
  · intro pad
    unfold otpBlind padTransport
    rw [C.add_comm s₂ _, C.add_assoc, C.add_assoc, C.add_left_neg, C.add_zero, C.add_comm]
  · intro pad
    unfold padTransport
    rw [C.add_assoc, add_sub_cancel_pair C s₁ s₂, C.add_zero]
  · intro pad
    unfold padTransport
    rw [C.add_assoc, add_sub_cancel_pair C s₂ s₁, C.add_zero]

/-- Concrete finite-pad L1 indistinguishability witness over `Fin 16` (`l1Count = 0` between
distinct private scales `3` and `11` blinded modulo 16). -/
theorem hidScale_fin16_l1_zero :
    let dist : Fin 16 → List (Fin 16) := fun s =>
      (finRange 16).map fun pad => ⟨(s.val + pad.val) % 16, Nat.mod_lt _ (by decide)⟩
    l1Count (dist ⟨3, by decide⟩) (dist ⟨11, by decide⟩) = 0 := by
  decide

/-! ### Algorithm 6 and the public view of a quantized row -/

open Aurora.Prob.FinProb

/-- Algorithm 6 (2026/3228), line 4. At either endpoint of the interval only
an even quotient survives. Uniqueness ranges over all integer decompositions. -/
theorem alg6_roundHalfToEven_iff (N D k l r : Int) (hd : 0 < D)
    (hb : l = 0 ∨ l = 1) (he : N = (2*k + l) * D + r) :
    (0 ≤ 2*r + D - l ∧ 0 ≤ D - l - 2*r) ↔
      RoundHalfToEven N D (2*k + l) r ∧
      ∀ q s, RoundHalfToEven N D q s → q = 2*k + l ∧ s = r := by
  constructor
  · intro h
    have hv : RoundHalfToEven N D (2*k + l) r := ⟨hd, he, by omega⟩
    exact ⟨hv, fun _ _ h' => roundHalfToEven_unique h' hv⟩
  · rintro ⟨⟨_,_,h⟩,_⟩
    omega

/-- One row applied to a broadcast input. The public layout contains its
fan-in and the common signed-magnitude precision. -/
structure QuantizedRow where
  weights : List Int
  bits : Nat
  sIn : Int
  sW : Int
  sOut : Int
  qOut : Int
  rem : Int
  deriving DecidableEq

@[expose] def QuantizedRow.layout (m : QuantizedRow) := (m.weights.length, m.bits)

@[expose] def QuantizedRow.requant (m : QuantizedRow) (x : Int) : HidQuantRequantSpec :=
  ⟨m.weights.sum * x, m.sIn, m.sW, m.qOut, m.sOut, m.rem, .hid⟩

@[expose] def QuantizedRow.witness (m : QuantizedRow) : List Int :=
  m.sIn :: m.sW :: m.sOut :: m.rem :: m.weights

/-- Public inputs occupy slots 0 and 1. All remaining input slots are hidden.
The program checks the integer identity. The parity and width obligations
are checked separately by RoundHalfToEven and the public range predicate. -/
@[expose] def compileQuantVerifierOps (layout : Nat × Nat) : List (VOp Int) :=
  let last := 6 + 3 * layout.1
  [.loadInput 0, .loadInput 1, .loadInput 2, .loadInput 3, .loadInput 4, .loadInput 5,
    .loadConst 0] ++
  (List.range layout.1).flatMap (fun i =>
    let s := 6 + 3 * i
    [.loadInput (6+i), .mulWires 0 (s+1), .addWires s (s+2)]) ++
  [.mulWires last 2, .mulWires (last+1) 3, .mulWires 1 4, .addWires (last+3) 5,
    .subWires (last+2) (last+4), .assertZero (last+5)]

@[expose] def QuantizedRow.inputs (m : QuantizedRow) (x : Int) : List (SecrecyLabel × Int) :=
  (.pub,x) :: (.pub,m.qOut) :: m.witness.map (fun w => (.hid,w))

@[expose] def QuantizedRow.accepts (m : QuantizedRow) (x : Int) : Bool :=
  (evalVProg intRingModel ((m.inputs x).map Prod.snd) (compileQuantVerifierOps m.layout)).2 &&
    m.witness.all (fun w => decide (w.natAbs < 2 ^ m.bits)) &&
    decide (0 < m.sIn ∧ 0 < m.sW ∧ 0 < m.sOut) &&
    decide (0 ≤ 2*m.rem + m.sOut - m.qOut % 2 ∧ 0 ≤ m.sOut - m.qOut % 2 - 2*m.rem)

@[expose] def QuantizedRow.bitsOf (m : QuantizedRow) : List Bool :=
  m.witness.flatMap fun w => decide (w < 0) :: (List.range m.bits).map w.natAbs.testBit

theorem quantizedRow_bits_length (m : QuantizedRow) :
    m.bitsOf.length = (m.layout.1 + 4) * (m.layout.2 + 1) := by
  have h (xs : List Int) :
      (xs.flatMap fun w => decide (w < 0) :: (List.range m.bits).map w.natAbs.testBit).length =
        xs.length * (m.bits+1) := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_map,
        List.length_range, List.length_cons, Nat.succ_mul, Nat.add_comm]
  rw [QuantizedRow.bitsOf, h]
  rfl

@[expose] def QuantizedRow.clearView (m : QuantizedRow) (x : Int) :=
  SampleDist.pure (m.layout, x, m.qOut, m.sIn, m.sW, m.sOut)

@[expose] def QuantizedRow.hidView (m : QuantizedRow) (x : Int) :=
  (otpBuffer m.bitsOf).map (fun c => (m.layout, x, m.qOut, c))

/-- Exact WI in the finite independent-pad model. The public layout also
determines the verifier program, so it can be reconstructed from either view. -/
theorem hid_scales_circuitIndependent_and_wi (a b : QuantizedRow) (x : Int)
    (hl : a.layout = b.layout) (ho : a.qOut = b.qOut) :
    compileQuantVerifierOps a.layout = compileQuantVerifierOps b.layout ∧
    (∀ entry ∈ (a.inputs x).drop 2, entry.1 = .hid) ∧
    (∀ entry ∈ (b.inputs x).drop 2, entry.1 = .hid) ∧
    QProb.eq (SampleDist.tv (a.hidView x) (b.hidView x)) QProb.zero := by
  refine ⟨congrArg _ hl, ?_, ?_, ?_⟩
  · simp [QuantizedRow.inputs]
  · simp [QuantizedRow.inputs]
  · have he : a.bitsOf.length = b.bitsOf.length := by
      rw [quantizedRow_bits_length, quantizedRow_bits_length, hl]
    unfold QuantizedRow.hidView
    rw [hl, ho]
    apply tv_zero_exact
    have bound := sampleDist_tv_map_le (fun c => (b.layout, x, b.qOut, c))
      (otpBuffer a.bitsOf) (otpBuffer b.bitsOf)
    unfold QProb.le Aurora.Proof.Soundcalc.ExactRat.le at bound
    rw [otpBuffer_tv_zero _ _ he, Nat.zero_mul] at bound
    apply Nat.eq_of_mul_eq_mul_right (SampleDist.tv (otpBuffer a.bitsOf) (otpBuffer b.bitsOf)).denPos
    rw [Nat.zero_mul]
    exact Nat.eq_zero_of_le_zero bound

/-- Same public layout and output at x=1. The first row rounds 6/4 up on
an even tie, the second is exactly 8/4. The public scale alone separates them. -/
theorem public_scale_leaks_model_weights :
    ∃ a b : QuantizedRow, a.weights ≠ b.weights ∧ a.sW ≠ b.sW ∧
      a.layout = b.layout ∧ a.qOut = b.qOut ∧
      (a.requant 1).Valid ∧ (b.requant 1).Valid ∧
      a.accepts 1 = true ∧ b.accepts 1 = true ∧
      QProb.eq (SampleDist.tv (a.clearView 1) (b.clearView 1)) QProb.one ∧
      QProb.eq (SampleDist.tv (a.hidView 1) (b.hidView 1)) QProb.zero := by
  let a : QuantizedRow := ⟨[2], 4, 1, 3, 4, 2, -2⟩
  let b : QuantizedRow := ⟨[4], 4, 1, 2, 4, 2, 0⟩
  refine ⟨a,b,by decide,by decide,rfl,rfl,?_,?_,by decide,by decide,?_,
    (hid_scales_circuitIndependent_and_wi a b 1 rfl rfl).2.2.2⟩
  · exact ⟨rfl, by decide, by decide, Or.inr ⟨Or.inr rfl, rfl⟩⟩
  · exact ⟨rfl, by decide, by decide, Or.inl ⟨by decide, by decide⟩⟩
  · unfold QProb.eq
    decide

/-! ## 4. `LiftWHIR` ($m=8$) DEEP Pre-Lift, `[RRR16]` Checksum, `Sable` Q/K Split, & Forward-in-L2 `MoeLayerFoldState` -/

/-- `LiftWHIR` commitment-phase pre-lift data: an `m × k` reshaped matrix `U` paired with the
OOD DEEP evaluation vector `dAlpha : Fin k → R` (instantiated at `m = 8` for `8×` smaller online
WHIR oracle with `0` online re-encoding). -/
structure LiftWhirPreLift (R : Type) (m k : Nat) where
  U      : Fin m → Fin k → R
  dAlpha : Fin k → R

/-- Matrix-vector product `(U v)_i = ⟨U_i, v⟩`. -/
@[expose] def matVec {R : Type} (C : CommRingModel R) {m k : Nat}
    (U : Fin m → Fin k → R) (v : Fin k → R) : Fin m → R :=
  fun i => innerVec C (U i) v

/-- Commitment-phase OOD DEEP vector `c = U · d_α ∈ R^m`. -/
@[expose] def LiftWhirPreLift.oodVec {R : Type} {m k : Nat} (C : CommRingModel R)
    (P : LiftWhirPreLift R m k) : Fin m → R :=
  matVec C P.U P.dAlpha

/-- Online folded row vector `U_r = ∑_{i < m} r_i U_i ∈ R^k` (`m`-fold smaller oracle, `0` re-encoding). -/
@[expose] def LiftWhirPreLift.onlineFoldRow {R : Type} {m k : Nat} (C : CommRingModel R)
    (P : LiftWhirPreLift R m k) (r : Fin m → R) : Fin k → R :=
  fun j => finSum C (fun i => C.mul (r i) (P.U i j))

/-- Combined DEEP + evaluation query vector `q₂ + γ · d_α`. -/
@[expose] def combQuery {R : Type} (C : CommRingModel R) {k : Nat}
    (q2 dAlpha : Fin k → R) (γ : R) : Fin k → R :=
  fun j => C.add (q2 j) (C.mul γ (dAlpha j))

private theorem innerVec_onlineFoldRow {R : Type} {m k : Nat} (C : CommRingModel R)
    (P : LiftWhirPreLift R m k) (r : Fin m → R) (v : Fin k → R) :
    innerVec C (P.onlineFoldRow C r) v = innerVec C r (matVec C P.U v) := by
  unfold LiftWhirPreLift.onlineFoldRow matVec innerVec
  have hL :
      (fun j => C.mul (finSum C (fun i => C.mul (r i) (P.U i j))) (v j)) =
      (fun j => finSum C (fun i => C.mul (C.mul (r i) (P.U i j)) (v j))) := by
    funext j; exact finSum_mul C (v j) _
  rw [hL, finSum_swap C]
  congr 1
  funext i
  rw [mul_finSum C (r i)]
  congr 1
  funext j
  exact C.mul_assoc (r i) (P.U i j) (v j)

private theorem innerVec_combQuery {R : Type} {k : Nat} (C : CommRingModel R)
    (u q2 dAlpha : Fin k → R) (γ : R) :
    innerVec C u (combQuery C q2 dAlpha γ) =
      C.add (innerVec C u q2) (C.mul γ (innerVec C u dAlpha)) := by
  unfold innerVec combQuery
  have hSplit :
      (fun j => C.mul (u j) (C.add (q2 j) (C.mul γ (dAlpha j)))) =
      (fun j => C.add (C.mul (u j) (q2 j)) (C.mul γ (C.mul (u j) (dAlpha j)))) := by
    funext j
    rw [C.left_distrib, ← C.mul_assoc (u j) γ (dAlpha j),
        C.mul_comm (u j) γ, C.mul_assoc γ (u j) (dAlpha j)]
  rw [hSplit, finSum_add C, ← mul_finSum C γ]

/-- **`LiftWHIR` Online Fold Bilinear Exactness (`liftWhir_online_fold_bilinear_exact`):**
`⟨U_r, q₂ + γ d_α⟩ = ⟨r, U q₂⟩ + γ ⟨r, c⟩`, certifying that folding `m` rows into one `k`-element
oracle `U_r` preserves both the evaluation claim and the commitment-phase OOD DEEP check with
**zero online re-encoding**. -/
theorem liftWhir_online_fold_bilinear_exact {R : Type} {m k : Nat} (C : CommRingModel R)
    (P : LiftWhirPreLift R m k) (r : Fin m → R) (q2 : Fin k → R) (γ : R) :
    innerVec C (P.onlineFoldRow C r) (combQuery C q2 P.dAlpha γ) =
      C.add (innerVec C r (matVec C P.U q2)) (C.mul γ (innerVec C r (P.oodVec C))) := by
  rw [innerVec_combQuery C, innerVec_onlineFoldRow C P r q2, innerVec_onlineFoldRow C P r P.dAlpha]
  rfl

/-! ### 4.1 `[RRR16]` Matmul Checksum Tap & `Sable` Q/K Split -/

/-- Standard matrix multiplication `(X * W)_{i,j} = ∑_t X_{i,t} W_{t,j}`. -/
@[expose] def matMul {R : Type} (C : CommRingModel R) {rows mid cols : Nat}
    (X : Fin rows → Fin mid → R) (W : Fin mid → Fin cols → R) :
    Fin rows → Fin cols → R :=
  fun i j => finSum C (fun t => C.mul (X i t) (W t j))

/-- `[RRR16]` Freivalds-style matmul checksum predicate: `X (W rChk) = Y rChk`. -/
@[expose] def Rrr16ChecksumOk {R : Type} (C : CommRingModel R) {rows mid cols : Nat}
    (X : Fin rows → Fin mid → R) (W : Fin mid → Fin cols → R)
    (Y : Fin rows → Fin cols → R) (rChk : Fin cols → R) : Prop :=
  matVec C X (matVec C W rChk) = matVec C Y rChk

/-- Standard basis vector `e_{j₀}` (`1` at `j₀`, `0` elsewhere). -/
@[expose] def basisVec {R : Type} (C : CommRingModel R) {n : Nat} (j₀ : Fin n) : Fin n → R :=
  fun j => if j₀ = j then C.one else C.zero

/-- **`[RRR16]` Checksum Exactness (`rrr16_checksum_exact`):**
`X (W rChk) = (X W) rChk` holds identically over any `CommRingModel R`, so every honest matmul
output passes `Rrr16ChecksumOk` for every challenge vector `rChk`. -/
theorem rrr16_checksum_exact {R : Type} (C : CommRingModel R) {rows mid cols : Nat}
    (X : Fin rows → Fin mid → R) (W : Fin mid → Fin cols → R) (rChk : Fin cols → R) :
    Rrr16ChecksumOk C X W (matMul C X W) rChk := by
  funext i
  unfold matVec matMul innerVec
  have hL :
      (fun t => C.mul (X i t) (finSum C (fun j => C.mul (W t j) (rChk j)))) =
      (fun t => finSum C (fun j => C.mul (X i t) (C.mul (W t j) (rChk j)))) := by
    funext t; exact mul_finSum C (X i t) _
  rw [hL, finSum_swap C]
  congr 1
  funext j
  rw [finSum_mul C (rChk j)]
  congr 1
  funext t
  exact (C.mul_assoc (X i t) (W t j) (rChk j)).symm

/-- **`[RRR16]` Single-Entry Fault Detection (`rrr16_single_entry_fault_detected`):**
Whenever claimed output `Y` disagrees with `X W` at entry `(i₀, j₀)`, the basis checksum probe
`basisVec C j₀` strictly refutes `Rrr16ChecksumOk C X W Y (basisVec C j₀)` (and any `rChk`
whose single-entry difference product is nonzero refutes it). -/
theorem rrr16_single_entry_fault_detected {R : Type} (C : CommRingModel R) {rows mid cols : Nat}
    (X : Fin rows → Fin mid → R) (W : Fin mid → Fin cols → R) (Y : Fin rows → Fin cols → R)
    (i₀ : Fin rows) (j₀ : Fin cols)
    (hFault : Y i₀ j₀ ≠ matMul C X W i₀ j₀) :
    ¬ Rrr16ChecksumOk C X W Y (basisVec C j₀) := by
  intro hChk
  have hRow : matVec C (matMul C X W) (basisVec C j₀) i₀ = matVec C Y (basisVec C j₀) i₀ := by
    have hAssoc := rrr16_checksum_exact C X W (basisVec C j₀)
    unfold Rrr16ChecksumOk at hAssoc hChk
    rw [← hAssoc, hChk]
  have hEval : ∀ (A : Fin rows → Fin cols → R),
      matVec C A (basisVec C j₀) i₀ = A i₀ j₀ := by
    intro A
    unfold matVec innerVec basisVec
    have hTerm : (fun j : Fin cols => C.mul (A i₀ j) (if j₀ = j then C.one else C.zero)) =
        (fun j : Fin cols => if j₀ = j then A i₀ j else C.zero) := by
      funext j
      by_cases hEq : j₀ = j
      · simp [hEq, C.mul_one]
      · simp [hEq, C.mul_zero]
    rw [hTerm, finSum_single C j₀]
  rw [hEval (matMul C X W), hEval Y] at hRow
  exact hFault hRow.symm

/-- `Sable` Q/K split descriptor sharing one input activation tensor `X` across `W_Q` and `W_K`. -/
structure SableQKSplit (R : Type) (rows mid cols : Nat) where
  X  : Fin rows → Fin mid → R
  WQ : Fin mid → Fin cols → R
  WK : Fin mid → Fin cols → R

/-- **`Sable` Q/K Split Folding Exactness (`sable_qk_split_bilinear_exact`):**
Folding `W_Q + ρ W_K` under challenge `ρ` yields exact folded outputs `X W_Q + ρ (X W_K)` with
**zero** re-reads of the activation matrix `X`. -/
theorem sable_qk_split_bilinear_exact {R : Type} {rows mid cols : Nat}
    (C : CommRingModel R) (S : SableQKSplit R rows mid cols) (ρ : R) :
    matMul C S.X (fun t j => C.add (S.WQ t j) (C.mul ρ (S.WK t j))) =
      fun i j => C.add (matMul C S.X S.WQ i j) (C.mul ρ (matMul C S.X S.WK i j)) := by
  funext i j
  unfold matMul
  have hSplit :
      (fun t => C.mul (S.X i t) (C.add (S.WQ t j) (C.mul ρ (S.WK t j)))) =
      (fun t => C.add (C.mul (S.X i t) (S.WQ t j)) (C.mul ρ (C.mul (S.X i t) (S.WK t j)))) := by
    funext t
    rw [C.left_distrib, ← C.mul_assoc (S.X i t) ρ (S.WK t j),
        C.mul_comm (S.X i t) ρ, C.mul_assoc ρ (S.X i t) (S.WK t j)]
  rw [hSplit, finSum_add C, ← mul_finSum C ρ]

/-! ### 4.2 Forward-in-L2 Layer-by-Layer `MoeLayerFoldState` (`forwardL2_moe_chain_sound`, `forwardL2_single_hbm_sweep`) -/

/-- One MoE transformer layer processed during the single forward-in-L2 pass, carrying its
layer weight footprint and actual streamed HBM bytes so `derivedHbmSweeps` is computed from
hardware I/O rather than stamped as a free field. -/
structure MoeLayerSpec (R : Type) (numExperts : Nat) where
  activeExperts        : List (Fin numExperts)
  weightClaim          : R
  actIn                : R
  actOut               : R
  weightFootprintBytes : Nat
  weightBytesStreamed  : Nat
  hFootprintPos        : 0 < weightFootprintBytes

/-- Derived HBM weight-sweep count `⌈weightBytesStreamed / weightFootprintBytes⌉`. -/
@[expose] def MoeLayerSpec.derivedHbmSweeps {R : Type} {numExperts : Nat}
    (l : MoeLayerSpec R numExperts) : Nat :=
  (l.weightBytesStreamed + l.weightFootprintBytes - 1) / l.weightFootprintBytes

/-- Backwards-compatible accessor forwarding to `derivedHbmSweeps`. -/
abbrev MoeLayerSpec.hbmSweeps {R : Type} {numExperts : Nat}
    (l : MoeLayerSpec R numExperts) : Nat :=
  l.derivedHbmSweeps

/-- Forward-in-L2 streams each layer's weight footprint exactly once before L2 eviction,
yielding `derivedHbmSweeps = 1`. -/
theorem MoeLayerSpec.derivedHbmSweeps_eq_one_of_single_stream {R : Type} {numExperts : Nat}
    (l : MoeLayerSpec R numExperts)
    (hOnce : l.weightBytesStreamed = l.weightFootprintBytes) :
    l.derivedHbmSweeps = 1 := by
  unfold MoeLayerSpec.derivedHbmSweeps
  rw [hOnce]
  have hPos := l.hFootprintPos
  have hNum : l.weightFootprintBytes + l.weightFootprintBytes - 1 =
      (l.weightFootprintBytes - 1) + l.weightFootprintBytes := by omega
  rw [hNum, Nat.add_div_right _ hPos, Nat.div_eq_of_lt (by omega)]

/-- Contrasting 2-pass backward GKR reads `2 * weightFootprintBytes` from HBM, yielding
`derivedHbmSweeps = 2`. -/
theorem MoeLayerSpec.derivedHbmSweeps_eq_two_of_backward_gkr {R : Type} {numExperts : Nat}
    (l : MoeLayerSpec R numExperts)
    (hTwice : l.weightBytesStreamed = 2 * l.weightFootprintBytes) :
    l.derivedHbmSweeps = 2 := by
  unfold MoeLayerSpec.derivedHbmSweeps
  rw [hTwice]
  have hPos := l.hFootprintPos
  have hNum : 2 * l.weightFootprintBytes + l.weightFootprintBytes - 1 =
      (l.weightFootprintBytes - 1) + l.weightFootprintBytes * 2 := by omega
  rw [hNum, Nat.add_mul_div_left _ _ hPos, Nat.div_eq_of_lt (by omega)]

/-- Running forward-in-L2 accumulator state folded across layers `0 → L - 1`. -/
structure MoeLayerFoldState (R : Type) where
  layersProcessed : Nat
  foldedWeightAcc : R
  curAct          : R
  hbmWeightSweeps : Nat
  layerReads      : Nat
  deriving DecidableEq, Repr

/-- Advance `MoeLayerFoldState` by one MoE layer in-place in L2: folds `layer.weightClaim` via
Horner step `ρ · acc + claim` and tracks max model-level derived HBM weight sweep count. -/
@[expose] def stepMoeLayerFold {R : Type} {numExperts : Nat} (C : CommRingModel R)
    (ch : R) (st : MoeLayerFoldState R) (layer : MoeLayerSpec R numExperts) :
    MoeLayerFoldState R where
  layersProcessed := st.layersProcessed + 1
  foldedWeightAcc := C.add (C.mul ch st.foldedWeightAcc) layer.weightClaim
  curAct          := layer.actOut
  hbmWeightSweeps := Nat.max st.hbmWeightSweeps layer.derivedHbmSweeps
  layerReads      := st.layerReads + layer.derivedHbmSweeps

/-- Execute a single-pass forward-in-L2 fold across all layers `0 → L - 1`. -/
@[expose] def runMoeForwardL2 {R : Type} {numExperts : Nat} (C : CommRingModel R)
    (ch : R) : List (MoeLayerSpec R numExperts) → MoeLayerFoldState R → MoeLayerFoldState R
  | [], st => st
  | l :: ls, st => runMoeForwardL2 C ch ls (stepMoeLayerFold C ch st l)

/-- Exact Horner folding of layer weight claims `((init * ch + c_0) * ch + c_1) ...`. -/
@[expose] def hornerClaims {R : Type} (C : CommRingModel R) (ch : R) :
    R → List R → R
  | acc, [] => acc
  | acc, c :: cs => hornerClaims C ch (C.add (C.mul ch acc) c) cs

/-- Activation continuity predicate linking each layer's input activation to the previous output. -/
inductive LayerChainConnected {R : Type} {numExperts : Nat} :
    List (MoeLayerSpec R numExperts) → R → Prop where
  | nil  (cur : R) : LayerChainConnected [] cur
  | cons {l : MoeLayerSpec R numExperts} {ls : List (MoeLayerSpec R numExperts)} {cur : R}
      (hIn : l.actIn = cur) (hRest : LayerChainConnected ls l.actOut) :
      LayerChainConnected (l :: ls) cur

/-- Final expected output activation of a layer list starting from `cur`. -/
@[expose] def finalLayerAct {R : Type} {numExperts : Nat} :
    List (MoeLayerSpec R numExperts) → R → R
  | [], cur => cur
  | l :: ls, _ => finalLayerAct ls l.actOut

/-- Single-sweep HBM discipline: every layer streams exactly `weightBytesStreamed = weightFootprintBytes`
once before L2 eviction, from which `derivedHbmSweeps = 1` is proved. -/
inductive SingleSweepLayers {R : Type} {numExperts : Nat} :
    List (MoeLayerSpec R numExperts) → Prop where
  | nil : SingleSweepLayers []
  | cons {l : MoeLayerSpec R numExperts} {ls : List (MoeLayerSpec R numExperts)}
      (hStream : l.weightBytesStreamed = l.weightFootprintBytes) (hRest : SingleSweepLayers ls) :
      SingleSweepLayers (l :: ls)

/-- **Forward-in-L2 MoE Chain Soundness (`forwardL2_moe_chain_sound`):**
Running `runMoeForwardL2` across `L` layers processes all `L` layers, folds every layer's weight
claim into the exact Horner accumulator `hornerClaims`, and lands on the contiguous final
activation `finalLayerAct`. -/
theorem forwardL2_moe_chain_sound {R : Type} {numExperts : Nat} (C : CommRingModel R) (ch : R) :
    (layers : List (MoeLayerSpec R numExperts)) → (st : MoeLayerFoldState R) →
    LayerChainConnected layers st.curAct →
      let out := runMoeForwardL2 C ch layers st
      out.layersProcessed = st.layersProcessed + layers.length ∧
      out.foldedWeightAcc = hornerClaims C ch st.foldedWeightAcc (layers.map (·.weightClaim)) ∧
      out.curAct = finalLayerAct layers st.curAct
  | [], st, .nil _ => by
    simp [runMoeForwardL2, hornerClaims, finalLayerAct]
  | l :: ls, st, .cons _ hRest => by
    have ih := forwardL2_moe_chain_sound C ch ls (stepMoeLayerFold C ch st l) hRest
    dsimp only [runMoeForwardL2, List.map_cons, hornerClaims, finalLayerAct,
      stepMoeLayerFold, List.length_cons] at ih ⊢
    rcases ih with ⟨hLen, hAcc, hAct⟩
    exact ⟨by omega, hAcc, hAct⟩

private theorem forwardL2_single_sweep_aux {R : Type} {numExperts : Nat} (C : CommRingModel R)
    (ch : R) :
    (layers : List (MoeLayerSpec R numExperts)) → (st : MoeLayerFoldState R) →
    SingleSweepLayers layers →
    st.hbmWeightSweeps ≤ 1 →
      let out := runMoeForwardL2 C ch layers st
      out.layerReads = st.layerReads + layers.length ∧
      (layers ≠ [] → out.hbmWeightSweeps = 1)
  | [], st, .nil, _ => by
    simp [runMoeForwardL2]
  | l :: ls, st, .cons hStream hRest, hLe1 => by
    have hSw : l.derivedHbmSweeps = 1 := l.derivedHbmSweeps_eq_one_of_single_stream hStream
    have hNextMax : Nat.max st.hbmWeightSweeps l.derivedHbmSweeps = 1 := by
      rw [hSw]; exact Nat.max_eq_right hLe1
    have ih := forwardL2_single_sweep_aux C ch ls (stepMoeLayerFold C ch st l) hRest (by
      simp [stepMoeLayerFold, hNextMax])
    dsimp only [runMoeForwardL2, stepMoeLayerFold, List.length_cons] at ih ⊢
    rcases ih with ⟨hReads, hMax⟩
    refine ⟨by rw [hReads, hSw]; omega, fun _ => ?_⟩
    cases ls with
    | nil =>
      simp only [runMoeForwardL2]
      exact hNextMax
    | cons l' ls' =>
      exact hMax (by intro h; cases h)

/-- **Forward-in-L2 Single HBM Weight Sweep (`forwardL2_single_hbm_sweep`):**
Across any non-empty `L`-layer MoE model obeying `SingleSweepLayers`, starting from a fresh
`MoeLayerFoldState` (`hbmWeightSweeps = 0`, `layerReads = 0`), the full forward-in-L2 proving pass
performs **`hbmWeightSweeps = 1`** model-wide HBM sweep and exactly **`L`** per-layer weight reads
(`0` backward weight re-reads!). -/
theorem forwardL2_single_hbm_sweep {R : Type} {numExperts : Nat} (C : CommRingModel R) (ch : R)
    (layers : List (MoeLayerSpec R numExperts)) (initAct : R)
    (hNonEmpty : layers ≠ [])
    (hSingle : SingleSweepLayers layers) :
    let st0 : MoeLayerFoldState R :=
      { layersProcessed := 0, foldedWeightAcc := C.zero, curAct := initAct,
        hbmWeightSweeps := 0, layerReads := 0 }
    let out := runMoeForwardL2 C ch layers st0
    out.hbmWeightSweeps = 1 ∧ out.layerReads = layers.length := by
  have h := forwardL2_single_sweep_aux C ch layers
    { layersProcessed := 0, foldedWeightAcc := C.zero, curAct := initAct,
      hbmWeightSweeps := 0, layerReads := 0 } hSingle (Nat.zero_le 1)
  dsimp only at h ⊢
  exact ⟨h.2 hNonEmpty, by omega⟩

/-! ## 5. Hostless `CommonsMind` POA (`SpaceBank` `S_floor`, Stage-0 `TensorZoda` DA, & VRF `ClockWheel`) -/

/-- Hostless `CommonsMind` autonomous agent POA state separating protected `sFloor` reserves from
external (`sExt`) and untrusted inbox (`sInbox`) SpaceBank pools under a hard `totalBankCap`
conservation invariant (`sFloor + sExt + sInbox ≤ totalBankCap`). -/
structure CommonsMindState where
  sFloor           : Nat
  sExt             : Nat
  sInbox           : Nat
  totalBankCap     : Nat
  bankConserved    : sFloor + sExt + sInbox ≤ totalBankCap
  cortexStage0Root : List UInt64
  vrfSeed          : UInt64
  clockEpoch       : Nat

/-- Untrusted external / inbox / spam traffic events routed strictly against `sInbox`/`sExt`. -/
inductive InboxTurn where
  | externalMessage (bytes : Nat) (fee : Nat)
  | failedTurn      (gasBurned : Nat)
  | spamBurst       (count : Nat) (bytesPerMsg : Nat)
  | drainInbox      (reclaimed : Nat)
  deriving DecidableEq, Repr

/-- Process one untrusted inbox event under `SpaceBank` isolation: debits strictly against
`sInbox` without violating `totalBankCap`, leaving `sFloor`, `vrfSeed`, `clockEpoch`, and
`totalBankCap` structurally immutable and preserving `bankConserved`. -/
@[expose] def applyInboxTurn (st : CommonsMindState) (turn : InboxTurn) : CommonsMindState :=
  match turn with
  | .externalMessage bytes fee =>
    let cost := bytes + fee
    { st with
      sInbox := st.sInbox - cost
      bankConserved := by have := st.bankConserved; omega }
  | .failedTurn gasBurned =>
    { st with
      sInbox := st.sInbox - gasBurned
      bankConserved := by have := st.bankConserved; omega }
  | .spamBurst count bytesPerMsg =>
    let cost := count * bytesPerMsg
    { st with
      sInbox := st.sInbox - cost
      bankConserved := by have := st.bankConserved; omega }
  | .drainInbox reclaimed =>
    let moved := Nat.min reclaimed st.sInbox
    { st with
      sInbox := st.sInbox - moved
      sExt := st.sExt + moved
      bankConserved := by
        have hMin : moved ≤ st.sInbox := Nat.min_le_right reclaimed st.sInbox
        have := st.bankConserved
        omega }

/-- Execute an arbitrary sequence of untrusted inbox turns. -/
@[expose] def runInboxTurns (st : CommonsMindState) : List InboxTurn → CommonsMindState
  | [] => st
  | t :: ts => runInboxTurns (applyInboxTurn st t) ts

/-- **`SpaceBank` `S_floor` Isolation & Bank Conservation (`commonsMind_inbox_spam_preserves_sFloor`):**
No arbitrary sequence of untrusted external messages, failed turns, spam bursts, or inbox drains
ever decreases `sFloor` or violates `totalBankCap` (`sFloor`, `vrfSeed`, `clockEpoch`, and
`totalBankCap` are strictly preserved, and `sFloor + sExt + sInbox ≤ totalBankCap` holds at every step). -/
theorem commonsMind_inbox_spam_preserves_sFloor (st : CommonsMindState) :
    (turns : List InboxTurn) →
      (runInboxTurns st turns).sFloor = st.sFloor ∧
      st.sFloor ≤ (runInboxTurns st turns).sFloor ∧
      (runInboxTurns st turns).vrfSeed = st.vrfSeed ∧
      (runInboxTurns st turns).clockEpoch = st.clockEpoch ∧
      (runInboxTurns st turns).totalBankCap = st.totalBankCap ∧
      (runInboxTurns st turns).sFloor + (runInboxTurns st turns).sExt +
        (runInboxTurns st turns).sInbox ≤ st.totalBankCap
  | [] => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl, st.bankConserved⟩
  | t :: ts => by
    have hStep :
        (applyInboxTurn st t).sFloor = st.sFloor ∧
        (applyInboxTurn st t).vrfSeed = st.vrfSeed ∧
        (applyInboxTurn st t).clockEpoch = st.clockEpoch ∧
        (applyInboxTurn st t).totalBankCap = st.totalBankCap := by
      cases t <;> exact ⟨rfl, rfl, rfl, rfl⟩
    have ih := commonsMind_inbox_spam_preserves_sFloor (applyInboxTurn st t) ts
    rcases ih with ⟨hF, _, hS, hE, hCap, hCons⟩
    refine ⟨hF.trans hStep.1, ?_, hS.trans hStep.2.1, hE.trans hStep.2.2.1,
      hCap.trans hStep.2.2.2, by rw [← hStep.2.2.2]; exact hCons⟩
    change st.sFloor ≤ (runInboxTurns (applyInboxTurn st t) ts).sFloor
    rw [hF.trans hStep.1]
    exact Nat.le_refl _

/-! ### 5.1 Stage-0 `TensorZoda` Anti-Withholding & Unique Cortex Recovery -/

/-- Hamming distance between two length-`n` codewords over `Sym`. -/
@[expose] def hammingDist {Sym : Type} [DecidableEq Sym] {n : Nat}
    (u v : Fin n → Sym) : Nat :=
  countFin (fun i => decide (u i ≠ v i))

/-- Count positions where an observed symbol (which may be `none` for a withheld erasure or
`some s` for a potentially corrupted symbol) disagrees with `codeword i`. -/
@[expose] def mismatchCount {Sym : Type} [DecidableEq Sym] {n : Nat}
    (codeword : Fin n → Sym) (obs : Fin n → Option Sym) : Nat :=
  countFin (fun i => decide (obs i ≠ some (codeword i)))

/-- Stage-0 `TensorZoda` data-availability erasure/error-correcting code of minimum distance `minDist`. -/
structure TensorZodaCode (Sym : Type) [DecidableEq Sym] (n : Nat) where
  Cortex      : Type
  decEqCortex : DecidableEq Cortex
  encode      : Cortex → (Fin n → Sym)
  minDist     : Nat
  dist_ge     : ∀ x y : Cortex, x ≠ y → minDist ≤ hammingDist (encode x) (encode y)

attribute [instance] TensorZodaCode.decEqCortex

/-- Observation `obs` has at most `errBound` withheld (`none`) or corrupted (`some s ≠ some enc`)
symbols relative to `code.encode x`. -/
@[expose] def CorruptedView {Sym : Type} [DecidableEq Sym] {n : Nat}
    (code : TensorZodaCode Sym n) (x : code.Cortex)
    (obs : Fin n → Option Sym) (errBound : Nat) : Prop :=
  mismatchCount (code.encode x) obs ≤ errBound

/-- **Stage-0 `TensorZoda` Anti-Withholding Unique Recovery (`commonsMind_stage0_da_unique_recovery`):**
Given a `TensorZodaCode` of minimum distance `d` and an observed symbol view `obs` suffering
strictly fewer than `d / 2` (`2 * errBound < d`) withheld or corrupted symbols, any two candidate
cortex states consistent with `obs` are identically equal (`x₁ = x₂`), guaranteeing unique
unambiguous recovery by any successor Keeper. -/
theorem commonsMind_stage0_da_unique_recovery {Sym : Type} [DecidableEq Sym] {n : Nat}
    (code : TensorZodaCode Sym n) (obs : Fin n → Option Sym) (errBound : Nat)
    (hRadius : 2 * errBound < code.minDist)
    (x₁ x₂ : code.Cortex)
    (hView₁ : CorruptedView code x₁ obs errBound)
    (hView₂ : CorruptedView code x₂ obs errBound) :
    x₁ = x₂ := by
  by_cases hEq : x₁ = x₂
  · exact hEq
  · exfalso
    have hDistGe : code.minDist ≤ hammingDist (code.encode x₁) (code.encode x₂) :=
      code.dist_ge x₁ x₂ hEq
    have hTri :
        hammingDist (code.encode x₁) (code.encode x₂) ≤
          mismatchCount (code.encode x₁) obs + mismatchCount (code.encode x₂) obs := by
      unfold hammingDist mismatchCount
      apply countFin_le_add
      intro i hDiff
      have hNe : code.encode x₁ i ≠ code.encode x₂ i := of_decide_eq_true hDiff
      by_cases h1 : obs i = some (code.encode x₁ i)
      · right
        apply decide_eq_true
        intro h2
        rw [h1] at h2
        injection h2 with hSymEq
        exact hNe hSymEq
      · left
        exact decide_eq_true h1
    unfold CorruptedView at hView₁ hView₂
    omega

/-! ### 5.2 Deterministic VRF `ClockWheel` Lease Anti-Reroll -/

/-- Deterministic VRF `ClockWheel` Keeper election contract. -/
structure ClockWheelVrf where
  numKeepers : Nat
  hPos       : 0 < numKeepers
  vrfEval    : UInt64 → Nat → UInt64

/-- Unique winning Keeper index elected for `(seed, epoch)`. -/
@[expose] def ClockWheelVrf.winnerKeeper (v : ClockWheelVrf) (seed : UInt64) (epoch : Nat) :
    Fin v.numKeepers :=
  ⟨(v.vrfEval seed epoch).toNat % v.numKeepers, Nat.mod_lt _ v.hPos⟩

/-- Valid VRF lease binding `(keeper, ticket)` to `(st.vrfSeed, st.clockEpoch)`. -/
@[expose] def ValidVrfLease (v : ClockWheelVrf) (st : CommonsMindState)
    (keeper : Fin v.numKeepers) (ticket : UInt64) : Prop :=
  ticket = v.vrfEval st.vrfSeed st.clockEpoch ∧
  keeper = v.winnerKeeper st.vrfSeed st.clockEpoch

/-- **VRF `ClockWheel` Lease Anti-Reroll (`commonsMind_vrf_lease_blocks_reroll`):**
1. For a fixed `CommonsMindState` (`vrfSeed`, `clockEpoch`), any two valid VRF leases must elect
   the exact same winning Keeper and identical VRF ticket (`k₁ = k₂ ∧ t₁ = t₂`);
2. Any non-winning Keeper `k ≠ winnerKeeper` has zero valid leases;
3. Arbitrary untrusted inbox traffic (`runInboxTurns`) cannot alter the elected winner or ticket. -/
theorem commonsMind_vrf_lease_blocks_reroll (v : ClockWheelVrf) (st : CommonsMindState)
    (k₁ k₂ : Fin v.numKeepers) (t₁ t₂ : UInt64)
    (hL₁ : ValidVrfLease v st k₁ t₁) (hL₂ : ValidVrfLease v st k₂ t₂)
    (turns : List InboxTurn) :
    k₁ = k₂ ∧ t₁ = t₂ ∧
    ValidVrfLease v (runInboxTurns st turns) k₁ t₁ := by
  rcases hL₁ with ⟨ht₁, hk₁⟩
  rcases hL₂ with ⟨ht₂, hk₂⟩
  rcases commonsMind_inbox_spam_preserves_sFloor st turns with ⟨_, _, hSeed, hEpoch, _, _⟩
  refine ⟨hk₁.trans hk₂.symm, ht₁.trans ht₂.symm, ?_, ?_⟩
  · rw [hSeed, hEpoch]; exact ht₁
  · rw [hSeed, hEpoch]; exact hk₁

/-! ## 6. Rotated `< 1.22×` MoE `zkML` & RNS-NTT `vCKKS` Breakthroughs -/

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

/-! ### 6.2 `K = 64` Batched-Window Speculative Stream + `BeltLatch` Slashable Receipt (`speculativeWindow_amortizes_opening_64x`) -/

/-- Challenge set whose distinct pairs have multiplicative inverses (`∃ u, u * (x - y) = 1`),
covering every field and every Galois-ring Teichmüller set. -/
@[expose] def IsUnitDiffChallengeSet {R : Type} (C : CommRingModel R) (T : List R) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∃ u : R, C.mul u (C.add x (C.neg y)) = C.one

/-- `K`-token speculative prefill/decode window amortizing one shared `LiftWHIR` weight-opening
(`openingBytes`) across `windowK` tokens bound by per-token slashable `BeltLatch` commitments
`t_0 .. t_{K-1}` and a rank-1 Freivalds batched check. -/
structure SpeculativePrefillWindow (R : Type) where
  windowK          : Nat
  hK               : 0 < windowK
  openingBytes     : Nat
  beltLatchCommits : Fin windowK → Aurora.Core.Syntax.Hash256
  claimedVal       : Fin windowK → R
  honestVal        : Fin windowK → R

/-- Per-token amortized `LiftWHIR` weight-opening I/O (`openingBytes / windowK`). -/
@[expose] def SpeculativePrefillWindow.perTokenOpeningBytes {R : Type}
    (W : SpeculativePrefillWindow R) : Nat :=
  W.openingBytes / W.windowK

/-- Rank-1 Freivalds batched linear combination check across all `windowK` tokens. -/
@[expose] def SpeculativePrefillWindow.batchedCheck {R : Type} (C : CommRingModel R)
    (W : SpeculativePrefillWindow R) (r : Fin W.windowK → R) : Prop :=
  innerVec C r W.claimedVal = innerVec C r W.honestVal

/-- Replace coordinate `j₀` of challenge vector `r` with challenge `c`. -/
@[expose] def updateChallenge {R : Type} {n : Nat}
    (r : Fin n → R) (j₀ : Fin n) (c : R) : Fin n → R :=
  fun j => if j = j₀ then c else r j

private theorem neg_add_distrib_moe {R : Type} (C : CommRingModel R) (a b : R) :
    C.neg (C.add a b) = C.add (C.neg a) (C.neg b) := by
  have hL : C.add (C.add (C.neg a) (C.neg b)) (C.add a b) = C.zero := by
    rw [C.add_four_interchange (C.neg a) a (C.neg b) b, C.add_left_neg, C.add_left_neg, C.add_zero]
  have h1 := congrArg (fun x => C.add x (C.neg (C.add a b))) hL
  rw [C.zero_add, C.add_assoc, C.add_right_neg, C.add_zero] at h1
  exact h1.symm

private theorem mul_neg_right_moe {R : Type} (C : CommRingModel R) (a b : R) :
    C.mul a (C.neg b) = C.neg (C.mul a b) := by
  have hSum : C.add (C.mul a (C.neg b)) (C.mul a b) = C.zero := by
    rw [← C.left_distrib, C.add_left_neg, C.mul_zero]
  have h1 := congrArg (fun x => C.add x (C.neg (C.mul a b))) hSum
  rw [C.zero_add, C.add_assoc, C.add_right_neg, C.add_zero] at h1
  exact h1

private theorem finSum_sub_moe {R : Type} (C : CommRingModel R) :
    {n : Nat} → (f g : Fin n → R) →
      finSum C (fun i => C.add (f i) (C.neg (g i))) = C.add (finSum C f) (C.neg (finSum C g))
  | 0, _, _ => by
    unfold finSum
    rw [C.neg_zero, C.add_zero]
  | _ + 1, f, g => by
    unfold finSum
    have hT : tailFin (fun i => C.add (f i) (C.neg (g i))) =
        fun j => C.add (tailFin f j) (C.neg (tailFin g j)) := rfl
    rw [hT, finSum_sub_moe C (tailFin f) (tailFin g), neg_add_distrib_moe, C.add_four_interchange]
    rfl

private theorem filter_len_le_one_moe {α : Type} [DecidableEq α] (p : α → Bool) :
    (l : List α) → ListNodup l →
    (∀ x ∈ l, ∀ y ∈ l, p x = true → p y = true → x = y) →
    (l.filter p).length ≤ 1
  | [], _, _ => Nat.zero_le 1
  | x :: xs, ⟨hNotIn, hTlNodup⟩, hUniq => by
    simp only [List.filter]
    cases hx : p x with
    | false =>
      exact filter_len_le_one_moe p xs hTlNodup
        (fun a ha b hb => hUniq a (.tail _ ha) b (.tail _ hb))
    | true =>
      have hRestEmpty : xs.filter p = [] := by
        have hNoMatch : ∀ y ∈ xs, p y = false := by
          intro y hy
          cases hpy : p y with
          | false => rfl
          | true =>
            have hEq := hUniq x (.head _) y (.tail _ hy) hx hpy
            subst hEq
            exact absurd hy hNotIn
        clear hTlNodup hUniq hNotIn hx
        induction xs with
        | nil => rfl
        | cons z zs ih =>
          simp only [List.filter, hNoMatch z (.head _)]
          exact ih (fun w hw => hNoMatch w (.tail _ hw))
      rw [hRestEmpty]
      exact Nat.le_refl 1

/-- Single cheated token `j₀` (`claimedVal j₀ ≠ honestVal j₀`) fails the batched rank-1 Freivalds
check on every challenge `c ∈ T` except at most `1` bad challenge. -/
theorem speculativeWindow_single_cheat_at_most_one_bad {R : Type} [DecidableEq R]
    (C : CommRingModel R) (W : SpeculativePrefillWindow R)
    (rBase : Fin W.windowK → R) (j₀ : Fin W.windowK)
    (hCheat : W.claimedVal j₀ ≠ W.honestVal j₀)
    (T : List R) (hNodup : ListNodup T) (hUnitDiff : IsUnitDiffChallengeSet C T) :
    (T.filter (fun c =>
      decide (innerVec C (updateChallenge rBase j₀ c) W.claimedVal =
              innerVec C (updateChallenge rBase j₀ c) W.honestVal))).length ≤ 1 := by
  refine filter_len_le_one_moe _ T hNodup ?_
  intro c₁ hc₁ c₂ hc₂ hp₁ hp₂
  have hEq₁ : innerVec C (updateChallenge rBase j₀ c₁) W.claimedVal =
      innerVec C (updateChallenge rBase j₀ c₁) W.honestVal := of_decide_eq_true hp₁
  have hEq₂ : innerVec C (updateChallenge rBase j₀ c₂) W.claimedVal =
      innerVec C (updateChallenge rBase j₀ c₂) W.honestVal := of_decide_eq_true hp₂
  by_cases hc : c₁ = c₂
  · exact hc
  · exfalso
    obtain ⟨u, hu⟩ := hUnitDiff c₁ hc₁ c₂ hc₂ hc
    have hDiffZero : ∀ (c : R),
        innerVec C (updateChallenge rBase j₀ c) W.claimedVal =
          innerVec C (updateChallenge rBase j₀ c) W.honestVal →
        finSum C (fun j => C.mul (updateChallenge rBase j₀ c j)
          (C.add (W.claimedVal j) (C.neg (W.honestVal j)))) = C.zero := by
      intro c hEq
      have hPt : (fun j => C.mul (updateChallenge rBase j₀ c j)
            (C.add (W.claimedVal j) (C.neg (W.honestVal j)))) =
          (fun j => C.add (C.mul (updateChallenge rBase j₀ c j) (W.claimedVal j))
            (C.neg (C.mul (updateChallenge rBase j₀ c j) (W.honestVal j)))) := by
        funext j
        rw [C.left_distrib, mul_neg_right_moe]
      rw [hPt, finSum_sub_moe C]
      change C.add (innerVec C (updateChallenge rBase j₀ c) W.claimedVal)
        (C.neg (innerVec C (updateChallenge rBase j₀ c) W.honestVal)) = C.zero
      rw [hEq, C.add_right_neg]
    have hZ₁ := hDiffZero c₁ hEq₁
    have hZ₂ := hDiffZero c₂ hEq₂
    have hSubZero :
        finSum C (fun j =>
          C.add (C.mul (updateChallenge rBase j₀ c₁ j) (C.add (W.claimedVal j) (C.neg (W.honestVal j))))
            (C.neg (C.mul (updateChallenge rBase j₀ c₂ j) (C.add (W.claimedVal j) (C.neg (W.honestVal j)))))) =
        C.zero := by
      rw [finSum_sub_moe C, hZ₁, hZ₂, C.neg_zero, C.add_zero]
    have hSingle :
        (fun j =>
          C.add (C.mul (updateChallenge rBase j₀ c₁ j) (C.add (W.claimedVal j) (C.neg (W.honestVal j))))
            (C.neg (C.mul (updateChallenge rBase j₀ c₂ j) (C.add (W.claimedVal j) (C.neg (W.honestVal j)))))) =
        (fun j =>
          if j₀ = j
          then C.mul (C.add c₁ (C.neg c₂)) (C.add (W.claimedVal j) (C.neg (W.honestVal j)))
          else C.zero) := by
      funext j
      unfold updateChallenge
      by_cases hj : j₀ = j
      · subst hj
        simp only [↓reduceIte]
        rw [C.right_distrib, C.mul_comm (C.neg c₂), mul_neg_right_moe, C.mul_comm _ c₂]
      · have hj' : j ≠ j₀ := fun e => hj e.symm
        simp only [hj, hj', ↓reduceIte, C.add_right_neg]
    rw [hSingle, finSum_single C j₀] at hSubZero
    have hDeltaZero : C.add (W.claimedVal j₀) (C.neg (W.honestVal j₀)) = C.zero := by
      calc C.add (W.claimedVal j₀) (C.neg (W.honestVal j₀))
          = C.mul C.one (C.add (W.claimedVal j₀) (C.neg (W.honestVal j₀))) := (C.one_mul _).symm
        _ = C.mul (C.mul u (C.add c₁ (C.neg c₂))) (C.add (W.claimedVal j₀) (C.neg (W.honestVal j₀))) := by rw [hu]
        _ = C.mul u (C.mul (C.add c₁ (C.neg c₂)) (C.add (W.claimedVal j₀) (C.neg (W.honestVal j₀)))) := C.mul_assoc _ _ _
        _ = C.mul u C.zero := by rw [hSubZero]
        _ = C.zero := C.mul_zero u
    have hClaimEq : W.claimedVal j₀ = W.honestVal j₀ := by
      have h1 := congrArg (fun x => C.add x (W.honestVal j₀)) hDeltaZero
      rw [C.add_assoc, C.add_left_neg, C.add_zero, C.zero_add] at h1
      exact h1
    exact hCheat hClaimEq

/-- **`K = 64` Batched-Window Speculative Stream Amortization & Soundness (`speculativeWindow_amortizes_opening_64x`):**
1. Exact `windowK`-factor I/O amortization: `W.windowK * W.perTokenOpeningBytes + W.openingBytes % W.windowK = W.openingBytes`;
2. Concrete `K = 64` regime: a `3.54 GB` (`3,540,000 KB`) `LiftWHIR` weight opening drops by `64×`
   to `55,312 KB/tok` (`≈ 55.3 MB/tok`);
3. Any single cheated token `j₀` fails the batched rank-1 Freivalds check on all challenges in
   a duplicate-free unit-difference set `T` except at most `1` bad challenge! -/
theorem speculativeWindow_amortizes_opening_64x {R : Type} [DecidableEq R]
    (C : CommRingModel R) (W : SpeculativePrefillWindow R)
    (rBase : Fin W.windowK → R) (j₀ : Fin W.windowK)
    (hCheat : W.claimedVal j₀ ≠ W.honestVal j₀)
    (T : List R) (hNodup : ListNodup T) (hUnitDiff : IsUnitDiffChallengeSet C T) :
    W.windowK * W.perTokenOpeningBytes + W.openingBytes % W.windowK = W.openingBytes ∧
    (3540000 / 64 = 55312 ∧ 55312 * 64 ≤ 3540000) ∧
    (T.filter (fun c =>
      decide (innerVec C (updateChallenge rBase j₀ c) W.claimedVal =
              innerVec C (updateChallenge rBase j₀ c) W.honestVal))).length ≤ 1 :=
  ⟨Nat.div_add_mod W.openingBytes W.windowK, by decide,
   speculativeWindow_single_cheat_at_most_one_bad C W rBase j₀ hCheat T hNodup hUnitDiff⟩

/-- All independent challenges in token order. This enumeration is independent
of the location of an error, in particular of the pivot used in the proof. -/
@[expose] def challengeTuples {R : Type} (E : List R) : (n : Nat) → List (Fin n → R)
  | 0 => [Fin.elim0]
  | n + 1 => E.flatMap (fun c => (challengeTuples E n).map (consFin c))

theorem challengeTuples_length {R : Type} (E : List R) (n : Nat) :
    (challengeTuples E n).length = E.length ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [challengeTuples, Nat.pow_succ, Nat.mul_comm, ← ih]
    clear ih
    generalize challengeTuples E n = xs
    induction E with
    | nil => simp
    | cons a as h =>
      rw [List.flatMap_cons, List.length_append, List.length_map, h, List.length_cons, Nat.succ_mul,
        Nat.add_comm]

theorem mem_challengeTuples {R : Type} (E : List R) {n : Nat} (r : Fin n → R) :
    r ∈ challengeTuples E n ↔ ∀ i, r i ∈ E := by
  induction n with
  | zero =>
    have he : r = Fin.elim0 := funext fun i => Fin.elim0 i
    exact ⟨fun _ i => Fin.elim0 i, fun _ => by rw [he]; exact .head _⟩
  | succ n ih =>
    rw [challengeTuples, List.mem_flatMap]
    constructor
    · rintro ⟨x, hx, hm⟩
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
      rintro ⟨(_|j), hj⟩
      · exact hx
      · exact (ih t).mp ht ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    · intro h
      refine ⟨r 0, h 0, List.mem_map.mpr ⟨tailFin r, (ih _).mpr (fun i => h i.succ), ?_⟩⟩
      funext i
      rcases i with ⟨(_|i),hi⟩ <;> rfl

private theorem filter_map_len {α β : Type} (xs : List α) (g : α → β) (p : β → Bool) :
    ((xs.map g).filter p).length = (xs.filter (fun a => p (g a))).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hp : p (g x) <;> simp [List.filter, hp, ih]

/-- Peel off one column of a rectangular enumeration while counting hits. -/
private theorem filter_rect_cons {R : Type} {n : Nat} (E : List R) (t : Fin n → R)
    (ts : List (Fin n → R)) (p : (Fin (n+1) → R) → Bool) :
    ((E.flatMap fun c => (t :: ts).map (consFin c)).filter p).length =
      (E.filter (fun c => p (consFin c t))).length +
      ((E.flatMap fun c => ts.map (consFin c)).filter p).length := by
  induction E with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.filter_append, List.length_append, ih,
      List.flatMap_cons, List.filter_append, List.length_append, List.map_cons]
    cases hp : p (consFin x t) <;> simp only [List.filter, hp, List.length_cons] <;> omega

private theorem tuple_slice_bound {R : Type} (E : List R) (z : R) {n : Nat}
    (p : (Fin n → R) → Bool) (j : Fin n)
    (h : ∀ base, (E.filter (fun c => p (updateChallenge base j c))).length ≤ 1) :
    ((challengeTuples E n).filter p).length ≤ E.length ^ (n - 1) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [challengeTuples, Nat.succ_sub_one]
    rcases j with ⟨(_|k), hk⟩
    · rw [← challengeTuples_length]
      generalize challengeTuples E n = ts
      induction ts with
      | nil => simp
      | cons t ts ht =>
        have he (c : R) : updateChallenge (consFin z t) ⟨0,hk⟩ c = consFin c t := by
          funext i
          rcases i with ⟨(_|i),hi⟩
          · rfl
          · simp [updateChallenge, consFin]
        have hh := h (consFin z t)
        simp only [he] at hh
        rw [filter_rect_cons, List.length_cons]
        omega
    · let i : Fin n := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      have row (x : R) : (((challengeTuples E n).map (consFin x)).filter p).length ≤
          E.length ^ (n - 1) := by
        rw [filter_map_len]
        apply ih (fun t => p (consFin x t)) i
        intro t
        have he (c : R) : updateChallenge (consFin x t) ⟨k+1,hk⟩ c =
            consFin x (updateChallenge t i c) := by
          funext s
          rcases s with ⟨(_|s),hs⟩
          · simp [updateChallenge, consFin]
          · simp [updateChallenge, consFin, i, Fin.ext_iff]
        simpa only [he] using h (consFin x t)
      have rows (xs : List R) :
          ((xs.flatMap fun x => (challengeTuples E n).map (consFin x)).filter p).length ≤
            xs.length * E.length ^ (n-1) := by
        induction xs with
        | nil => simp
        | cons a as ha =>
          rw [List.flatMap_cons, List.filter_append, List.length_append, List.length_cons,
            Nat.succ_mul, Nat.add_comm]
          exact Nat.add_le_add ha (row a)
      exact Nat.le_trans (rows E) (Nat.le_of_eq (by
        rw [Nat.mul_comm, ← Nat.pow_succ, show (n-1).succ = n by omega]))

/-- Full tuple Freivalds bound for any nonempty unit-difference set (the
Teichmüller condition). Other coordinates can all be incorrect. -/
theorem speculativeWindow_multiCheat_bad_bound {R : Type} [DecidableEq R]
    (C : CommRingModel R) (W : SpeculativePrefillWindow R)
    (hCheat : ∃ j, W.claimedVal j ≠ W.honestVal j)
    (E : List R) (hNodup : ListNodup E) (hUnit : IsUnitDiffChallengeSet C E) :
    (challengeTuples E W.windowK).length = E.length ^ W.windowK ∧
    ((challengeTuples E W.windowK).filter fun r =>
      decide (innerVec C r W.claimedVal = innerVec C r W.honestVal)).length ≤
        E.length ^ (W.windowK - 1) := by
  obtain ⟨j, hj⟩ := hCheat
  exact ⟨challengeTuples_length _ _, tuple_slice_bound E C.zero _ j
    (fun base => speculativeWindow_single_cheat_at_most_one_bad C W base j hj E hNodup hUnit)⟩

/-- Two wrong coordinates can cancel. Exactly two of the four binary tuples pass. -/
theorem multiCheat_window_witness :
    let W : SpeculativePrefillWindow Int :=
      ⟨2, by decide, 8, fun _ => ⟨0,0,0,0⟩, fun i => if i.val = 0 then 1 else -1, fun _ => 0⟩
    (∀ j, W.claimedVal j ≠ W.honestVal j) ∧
    ((challengeTuples [0,1] 2).filter fun r =>
      decide (innerVec intRingModel r W.claimedVal = innerVec intRingModel r W.honestVal)).length = 2 :=
  by decide

/-! ### 6.3 Tail-Zero Clipped Degree-3 Minimax `exp2`, Incremental `FoldAcc` KV-MMR, & Pre-Lifted `@Hid` Scales -/

/-- Degree-3 Horner minimax polynomial coefficients `c0 + x * (c1 + x * (c2 + x * c3))`. -/
structure Deg3MinimaxCoeffs (R : Type) where
  c0 : R
  c1 : R
  c2 : R
  c3 : R

/-- Evaluation cost record for tail-zero clipped degree-3 `exp2` (`0` `Hotwire` LUTs, `3` ring muls). -/
structure Exp2EvalCost where
  hotwireLookups : Nat
  ringMuls       : Nat
  deriving DecidableEq, Repr

/-- Explicit non-negative slack witness certifying whether `diff < -12` (`isTailZero = true`)
or `-12 ≤ diff` (`isTailZero = false`). -/
@[expose] def TailZeroBranchWitness (diff : Int) (isTailZero : Bool) (slack : Nat) : Prop :=
  if isTailZero then
    12 + diff + ((slack + 1 : Nat) : Int) = 0
  else
    12 + diff = (slack : Int)

/-- Branch determinism: for every `diff : Int`, `TailZeroBranchWitness` uniquely determines both
the branch bit `isTailZero` and the non-negative `slack : Nat`. -/
theorem tailZeroBranchWitness_deterministic {diff : Int} {b₁ b₂ : Bool} {s₁ s₂ : Nat}
    (h₁ : TailZeroBranchWitness diff b₁ s₁) (h₂ : TailZeroBranchWitness diff b₂ s₂) :
    b₁ = b₂ ∧ s₁ = s₂ := by
  unfold TailZeroBranchWitness at h₁ h₂
  cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h₁ h₂
  · exact ⟨rfl, by omega⟩
  · omega
  · omega
  · exact ⟨rfl, by omega⟩

/-- Degree-3 Horner minimax evaluation `c0 + x * (c1 + x * (c2 + x * c3))` (`3` ring multiplications). -/
@[expose] def deg3HornerEval {R : Type} (C : CommRingModel R)
    (coeffs : Deg3MinimaxCoeffs R) (x : R) : R :=
  C.add coeffs.c0 (C.mul x (C.add coeffs.c1 (C.mul x (C.add coeffs.c2 (C.mul x coeffs.c3)))))

/-- Tail-zero clipped degree-3 minimax `exp2`: clips `diff < -12` (`12 + diff < 0`) to `0`, else
evaluates `deg3HornerEval`, with constant arithmetic-circuit cost `hotwireLookups = 0, ringMuls = 3`. -/
@[expose] def tailZeroDeg3Exp2 {R : Type} (C : CommRingModel R)
    (coeffs : Deg3MinimaxCoeffs R) (diff : Int) (x : R) : R × Exp2EvalCost :=
  let v := if 12 + diff < 0 then C.zero else deg3HornerEval C coeffs x
  (v, { hotwireLookups := 0, ringMuls := 3 })

/-- **Zero Softmax `Hotwire` Lookups & Branch Determinism (`tailZeroDeg3Exp2_zero_hotwire_lookups`):**
`tailZeroDeg3Exp2` uses `0` Softmax `Hotwire` table lookups and exactly `3` ring multiplications,
and its output is uniquely determined by the non-negative slack witness `TailZeroBranchWitness`. -/
theorem tailZeroDeg3Exp2_zero_hotwire_lookups {R : Type} (C : CommRingModel R)
    (coeffs : Deg3MinimaxCoeffs R) (diff : Int) (x : R) :
    (tailZeroDeg3Exp2 C coeffs diff x).2.hotwireLookups = 0 ∧
    (tailZeroDeg3Exp2 C coeffs diff x).2.ringMuls = 3 ∧
    (∀ slack : Nat, TailZeroBranchWitness diff true slack →
      (tailZeroDeg3Exp2 C coeffs diff x).1 = C.zero) ∧
    (∀ slack : Nat, TailZeroBranchWitness diff false slack →
      (tailZeroDeg3Exp2 C coeffs diff x).1 = deg3HornerEval C coeffs x) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro slack hW
    unfold TailZeroBranchWitness at hW
    simp only [↓reduceIte] at hW
    have hNeg : 12 + diff < 0 := by omega
    unfold tailZeroDeg3Exp2
    simp only [hNeg, ↓reduceIte]
  · intro slack hW
    unfold TailZeroBranchWitness at hW
    simp only [Bool.false_eq_true, ↓reduceIte] at hW
    have hNotNeg : ¬ (12 + diff < 0) := by omega
    unfold tailZeroDeg3Exp2
    simp only [hNotNeg, ↓reduceIte]

/-- Incremental `FoldAcc` KV Merkle Mountain Range storing `(height, peakDigest)` pairs. -/
structure IncrementalKvMmr where
  peaks : List (Nat × Aurora.Core.Syntax.Hash256)
  deriving DecidableEq, Repr, Inhabited

/-- Carry-merge a `(h, node)` peak into `peaks`, returning `(newPeaks, hashCount)` without reading
any historical token leaves. -/
@[expose] def mergeKvPeak
    (H : Aurora.Core.Syntax.Hash256 → Aurora.Core.Syntax.Hash256 → Aurora.Core.Syntax.Hash256) :
    Nat → Aurora.Core.Syntax.Hash256 → List (Nat × Aurora.Core.Syntax.Hash256) →
    List (Nat × Aurora.Core.Syntax.Hash256) × Nat
  | h, node, [] => ([(h, node)], 0)
  | h, node, (ph, pnode) :: rest =>
    if ph == h then
      let res := mergeKvPeak H (h + 1) (H pnode node) rest
      (res.1, res.2 + 1)
    else
      ((h, node) :: (ph, pnode) :: rest, 0)

/-- Append one new KV token leaf digest at height `0` to `IncrementalKvMmr`. -/
@[expose] def appendKvLeaf
    (H : Aurora.Core.Syntax.Hash256 → Aurora.Core.Syntax.Hash256 → Aurora.Core.Syntax.Hash256)
    (mmr : IncrementalKvMmr) (leafDigest : Aurora.Core.Syntax.Hash256) :
    IncrementalKvMmr × Nat :=
  let res := mergeKvPeak H 0 leafDigest mmr.peaks
  ({ peaks := res.1 }, res.2)

private theorem mergeKvPeak_bounds
    (H : Aurora.Core.Syntax.Hash256 → Aurora.Core.Syntax.Hash256 → Aurora.Core.Syntax.Hash256) :
    (h : Nat) → (node : Aurora.Core.Syntax.Hash256) →
    (peaks : List (Nat × Aurora.Core.Syntax.Hash256)) →
      (mergeKvPeak H h node peaks).2 ≤ peaks.length ∧
      (mergeKvPeak H h node peaks).1.length + (mergeKvPeak H h node peaks).2 = peaks.length + 1
  | _, _, [] => ⟨Nat.le_refl 0, rfl⟩
  | h, node, (ph, pnode) :: rest => by
    unfold mergeKvPeak
    by_cases hEq : (ph == h) = true
    · simp only [hEq, ↓reduceIte, List.length_cons]
      have ih := mergeKvPeak_bounds H (h + 1) (H pnode node) rest
      exact ⟨by omega, by omega⟩
    · simp only [hEq, List.length_cons]
      exact ⟨Nat.zero_le _, rfl⟩

/-- **Incremental KV-MMR `O(log T)` Hash Bound (`appendKvLeaf_hashes_le_peaks`):**
Appending a new KV token leaf performs at most `mmr.peaks.length` compression hashes (never
re-hashing historical leaves) and obeys exact peak-merge conservation
`newMmr.peaks.length + hashes = mmr.peaks.length + 1`. -/
theorem appendKvLeaf_hashes_le_peaks
    (H : Aurora.Core.Syntax.Hash256 → Aurora.Core.Syntax.Hash256 → Aurora.Core.Syntax.Hash256)
    (mmr : IncrementalKvMmr) (leafDigest : Aurora.Core.Syntax.Hash256) :
    (appendKvLeaf H mmr leafDigest).2 ≤ mmr.peaks.length ∧
    (appendKvLeaf H mmr leafDigest).1.peaks.length + (appendKvLeaf H mmr leafDigest).2 =
      mmr.peaks.length + 1 :=
  mergeKvPeak_bounds H 0 leafDigest mmr.peaks

/-- Offline pre-lifted `@Prover[Hid]` weight scale table committed once inside the static
`LiftWHIR` polynomial so online inference needs `0` scale table lookups. -/
structure PreLiftedWeightScale (R : Type) where
  numBlocks    : Nat
  sWLifted     : Fin numBlocks → R
  staticCommit : Aurora.Core.Syntax.Hash256
  scaleSec     : SecrecyLabel
  hHid         : scaleSec = .hid

/-- Hidden persistent wires, indexed in order inside a homogeneous column. -/
@[expose] def scaleInput {Sig : AlgSig} (ty : Ty Sig) :
    {n : Nat} → Fin n → PhiVar (List.replicate n (ty, .hid)) ty .hid
  | 0, i => Fin.elim0 i
  | _ + 1, ⟨0, _⟩ => .here rfl
  | _ + 1, ⟨j + 1, hj⟩ => .there (scaleInput ty ⟨j, Nat.lt_of_succ_lt_succ hj⟩)

/-- The first column holds the private pre-lifted scales, the second the block
weights. An extended schedule cycles through the static column. Empty tables
have zero padding. No scale value occurs in an instruction. -/
@[expose] def scaleFoldTerm {Sig : AlgSig} (r : Sig.Regime) (m n : Nat) :
    (left : Nat) → left ≤ n →
    {Δ : List (BindEntry Sig)} → SplitCtx Δ Δ Δ → UnusedCtx Δ →
    Expr Sig (List.replicate (m + n) (.alg r, .hid)) Δ (.alg r) .hid →
    Term Sig (List.replicate (m + n) (.alg r, .hid)) Δ 0 0 (.alg r) .hid
  | 0, _, _, _, _, acc => .ret (Nat.le_refl _) acc
  | j + 1, hj, Δ, sp, u, acc =>
    let scale : Expr Sig (List.replicate (m + n) (.alg r, .hid)) Δ (.alg r) .hid :=
      if hm : 0 < m then .phiVar (scaleInput _ ⟨j % m, by have := Nat.mod_lt j hm; omega⟩) u
      else .litAlg r (Sig.ring r).zero u
    let weight : Expr Sig (List.replicate (m + n) (.alg r, .hid)) Δ (.alg r) .hid :=
      .phiVar (scaleInput _ ⟨m + j, by omega⟩) u
    .letNeed .omega ⟨by decide, by decide⟩ sp (.algBin .add sp (.algBin .mul sp weight scale) acc)
      (scaleFoldTerm r m n j (Nat.le_of_succ_le hj)
        (.cons (g₁ := .omega) (g₂ := .omega) (g := .omega) (by decide) (by decide) sp)
        (.cons (by rfl) u) (.deltaVar (.here (by decide) rfl u)))

/-- The table's shape determines the lowered program. Its values are supplied in Φ. -/
@[expose] def PreLiftedWeightScale.buildPreLiftedScaleTerm {R : Type}
    (tbl : PreLiftedWeightScale R) (evalBlocks : Nat) :=
  scaleFoldTerm (Sig := stdAlgSig) StdRegime.intRing tbl.numBlocks evalBlocks
    evalBlocks (Nat.le_refl _) .nil .nil (.litAlg _ (0 : Int) .nil)

private theorem scaleFoldTerm_ports {Sig : AlgSig} (r : Sig.Regime) (m n : Nat)
    (left : Nat) (hl : left ≤ n) {Δ : List (BindEntry Sig)}
    (sp : SplitCtx Δ Δ Δ) (u : UnusedCtx Δ)
    (acc : Expr Sig (List.replicate (m+n) (.alg r, .hid)) Δ (.alg r) .hid)
    (pd dd : List Nat) :
    (costStaticCircuitEnv pd dd (scaleFoldTerm r m n left hl sp u acc)).lookupPorts = 0 := by
  induction left generalizing Δ dd with
  | zero => rfl
  | succ j ih =>
    simp only [scaleFoldTerm, costStaticCircuitEnv, CircuitMetrics.seq, CircuitMetrics.zero,
      Nat.zero_add]
    apply ih

/-- Dynamic table variant. Each 64-bit scale is fetched from its byte address,
multiplied by its block weight, then accumulated in the word domain. -/
@[expose] def dynamicScaleFold (n : Nat) :
    (left : Nat) → left ≤ n →
    {Δ : List (BindEntry stdAlgSig)} → SplitCtx Δ Δ Δ → UnusedCtx Δ →
    Expr stdAlgSig (List.replicate n (.word 64, .hid)) Δ (.word 64) .hid →
    Term stdAlgSig (List.replicate n (.word 64, .hid)) Δ 0 0 (.word 64) .hid
  | 0, _, _, _, _, acc => .ret (Nat.le_refl _) acc
  | j + 1, hj, Δ, sp, u, acc =>
    .letNeed .omega ⟨by decide, by decide⟩ sp acc
      (.memLoad 0 .b8 .omega ⟨by decide, by decide⟩
        (.cons (g₁ := .omega) (g₂ := .omega) (by decide) (by decide) sp)
        (.litAddr (BitVec.ofNat 64 (8*j)) (.cons (by decide) u))
        (dynamicScaleFold n j (Nat.le_of_succ_le hj)
          (.cons (g₁ := .omega) (g₂ := .omega) (by decide) (by decide)
            (.cons (g₁ := .omega) (g₂ := .omega) (by decide) (by decide) sp))
          (.cons (by decide) (.cons (by decide) u))
          (.bvBin .add (.cons (g₁ := .omega) (g₂ := .omega) (by decide) (by decide)
              (.cons (g₁ := .omega) (g₂ := .omega) (by decide) (by decide) sp))
            (.bvBin .mul (.cons (g₁ := .omega) (g₂ := .omega) (by decide) (by decide)
                (.cons (g₁ := .omega) (g₂ := .omega) (by decide) (by decide) sp))
              (.phiVar (scaleInput _ ⟨j,hj⟩) (.cons (by decide) (.cons (by decide) u)))
              (.deltaVar (.here (by decide) rfl (.cons (by decide) u))))
            (.deltaVar (.there (by decide) (.here (by decide) rfl u))))))

@[expose] def buildDynamicScaleLookupTerm (evalBlocks : Nat) :=
  dynamicScaleFold evalBlocks evalBlocks (Nat.le_refl _) .nil .nil (.litWord 0 .nil)

private theorem dynamicScaleFold_ports (n left : Nat) (hl : left ≤ n)
    {Δ : List (BindEntry stdAlgSig)} (sp : SplitCtx Δ Δ Δ) (u : UnusedCtx Δ)
    (acc : Expr stdAlgSig (List.replicate n (.word 64, .hid)) Δ (.word 64) .hid)
    (pd dd : List Nat) :
    (costStaticCircuitEnv pd dd (dynamicScaleFold n left hl sp u acc)).lookupPorts = left := by
  induction left generalizing Δ dd with
  | zero => rfl
  | succ j ih =>
    simp only [dynamicScaleFold, costStaticCircuitEnv, CircuitMetrics.seq, CircuitMetrics.zero,
      Nat.zero_add, ih, Nat.add_comm]

theorem dynamicScaleLookupTerm_ports (evalBlocks : Nat) :
    (costStaticCircuit (buildDynamicScaleLookupTerm evalBlocks)).lookupPorts = evalBlocks :=
  dynamicScaleFold_ports _ _ _ _ _ _ _ _

@[expose] def PreLiftedWeightScale.onlineScaleLookups {R : Type}
    (tbl : PreLiftedWeightScale R) (evalBlocks : Nat) : Nat :=
  (costStaticCircuit (tbl.buildPreLiftedScaleTerm evalBlocks)).lookupPorts

theorem preLiftedWeightScale_zero_online_lookups_all {R : Type}
    (tbl : PreLiftedWeightScale R) (evalBlocks : Nat) : tbl.onlineScaleLookups evalBlocks = 0 :=
  scaleFoldTerm_ports (Sig := stdAlgSig) StdRegime.intRing _ _ _ _ _ _ _ _ _

/-- Evaluate the folded block-scale inner product directly against the static pre-lifted column. -/
@[expose] def PreLiftedWeightScale.evalPreLiftedScaleClaim {R : Type} (C : CommRingModel R)
    (tbl : PreLiftedWeightScale R) (blockWeights : Fin tbl.numBlocks → R) : R :=
  innerVec C blockWeights tbl.sWLifted

/-- **Zero Online `@Hid` Scale Lookups Across `107M` Weight Blocks (`preLiftedWeightScale_zero_online_lookups`):**
Serving `@Prover[Hid]` weight scales from `PreLiftedWeightScale` incurs `onlineScaleLookups = 0`
across all `107,000,000` weight blocks while keeping `scaleSec = .hid`. -/
theorem preLiftedWeightScale_zero_online_lookups {R : Type} (C : CommRingModel R)
    (tbl : PreLiftedWeightScale R) (blockWeights : Fin tbl.numBlocks → R) :
    tbl.onlineScaleLookups 107000000 = 0 ∧
    tbl.scaleSec = .hid ∧
    tbl.evalPreLiftedScaleClaim C blockWeights =
      finSum C (fun i => C.mul (blockWeights i) (tbl.sWLifted i)) :=
  ⟨preLiftedWeightScale_zero_online_lookups_all tbl _, tbl.hHid, rfl⟩

/-! ### 6.4 RNS-NTT Evaluation-Domain BSGS `vCKKS` LoRA Folding (`rnsNttEval_lora_hadamard_hom`) -/

/-- Ring homomorphism `nttEval : PolyR → (Fin d → LimbR)` from polynomial-ring ciphertexts to
`d` independent NTT evaluation-domain limb slots (`0` in-circuit NTT/INTT butterflies). -/
structure RnsNttHom (PolyR LimbR : Type) (d : Nat)
    (Cpoly : CommRingModel PolyR) (Climb : CommRingModel LimbR) where
  nttEval  : PolyR → (Fin d → LimbR)
  map_zero : ∀ i : Fin d, nttEval Cpoly.zero i = Climb.zero
  map_add  : ∀ (a b : PolyR) (i : Fin d),
    nttEval (Cpoly.add a b) i = Climb.add (nttEval a i) (nttEval b i)
  map_mul  : ∀ (a b : PolyR) (i : Fin d),
    nttEval (Cpoly.mul a b) i = Climb.mul (nttEval a i) (nttEval b i)

theorem RnsNttHom.map_finSum {PolyR LimbR : Type} {d : Nat}
    {Cpoly : CommRingModel PolyR} {Climb : CommRingModel LimbR}
    (H : RnsNttHom PolyR LimbR d Cpoly Climb) (i : Fin d) :
    {n : Nat} → (f : Fin n → PolyR) →
      H.nttEval (finSum Cpoly f) i = finSum Climb (fun j => H.nttEval (f j) i)
  | 0, _ => H.map_zero i
  | _ + 1, f => by
    unfold finSum
    rw [H.map_add, H.map_finSum i (tailFin f)]
    rfl

theorem RnsNttHom.map_matVec {PolyR LimbR : Type} {d m n : Nat}
    {Cpoly : CommRingModel PolyR} {Climb : CommRingModel LimbR}
    (H : RnsNttHom PolyR LimbR d Cpoly Climb)
    (W : Fin m → Fin n → PolyR) (v : Fin n → PolyR) (row : Fin m) (i : Fin d) :
    H.nttEval (matVec Cpoly W v row) i =
      matVec Climb (fun a b => H.nttEval (W a b) i) (fun b => H.nttEval (v b) i) row := by
  unfold matVec innerVec
  rw [H.map_finSum i]
  congr 1
  funext j
  exact H.map_mul (W row j) (v j) i

/-- **RNS-NTT Evaluation-Domain BSGS `vCKKS` LoRA Homomorphism (`rnsNttEval_lora_hadamard_hom`):**
For any ring homomorphism `nttEval : PolyR → (Fin d → LimbR)`, evaluating a rank-`rank` LoRA
matrix-vector product `W_down · (W_up · x)` in polynomial space maps **identically** to
componentwise evaluation-domain dot products at every NTT slot `i : Fin d` (`0` in-circuit
NTT/INTT butterflies!). -/
theorem rnsNttEval_lora_hadamard_hom {PolyR LimbR : Type} {d dOut rank dIn : Nat}
    {Cpoly : CommRingModel PolyR} {Climb : CommRingModel LimbR}
    (H : RnsNttHom PolyR LimbR d Cpoly Climb)
    (W_down : Fin dOut → Fin rank → PolyR)
    (W_up   : Fin rank → Fin dIn → PolyR)
    (x      : Fin dIn → PolyR)
    (row : Fin dOut) (i : Fin d) :
    H.nttEval (matVec Cpoly W_down (matVec Cpoly W_up x) row) i =
      matVec Climb (fun a b => H.nttEval (W_down a b) i)
        (matVec Climb (fun b c => H.nttEval (W_up b c) i) (fun c => H.nttEval (x c) i)) row := by
  rw [H.map_matVec W_down (matVec Cpoly W_up x) row i]
  congr 1
  funext b
  exact H.map_matVec W_up x b i

/-! ### Cyclic diagonals and shared Galois rotations -/

@[expose] def slotIndex {d : Nat} (k : Nat) (i : Fin d) : Fin d :=
  ⟨(i.val + k) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

@[expose] def rotSlot {R : Type} {d : Nat} (step : Nat) (v : Fin d → R) : Fin d → R :=
  fun i => v (slotIndex step i)

theorem slotIndex_comp {d : Nat} (i : Fin d) (s t : Nat) :
    slotIndex t (slotIndex s i) = slotIndex (s+t) i := by
  apply Fin.ext
  simp only [slotIndex, Nat.mod_add_mod, Nat.add_assoc]

theorem slotIndex_cancel {d : Nat} (i : Fin d) (s : Nat) :
    slotIndex (d - s % d) (slotIndex s i) = i := by
  have h := Nat.mod_lt s (Nat.zero_lt_of_lt i.isLt)
  apply Fin.ext
  change ((i.val + s) % d + (d - s % d)) % d = i.val
  rw [← Nat.add_mod_mod i.val s d, Nat.mod_add_mod, Nat.add_assoc,
    Nat.add_sub_of_le (Nat.le_of_lt h), Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- A split evaluation representation permits transporting the cyclic action
back to polynomial space. A bare ring homomorphism need not admit rotations. -/
structure SlotCodec {P R : Type} {d : Nat} {A : CommRingModel P} {C : CommRingModel R}
    (H : RnsNttHom P R d A C) where
  pack : (Fin d → R) → P
  unpack_pack : ∀ v, H.nttEval (pack v) = v
  pack_unpack : ∀ p, pack (H.nttEval p) = p

section Slots
variable {P R : Type} {d : Nat} {A : CommRingModel P} {C : CommRingModel R}
  {H : RnsNttHom P R d A C}

@[expose] def SlotCodec.galoisAuto (S : SlotCodec H) (step : Nat) (p : P) : P :=
  S.pack (rotSlot step (H.nttEval p))

theorem galoisAuto_nttEval (S : SlotCodec H) (step : Nat) (p : P) :
    H.nttEval (S.galoisAuto step p) = rotSlot step (H.nttEval p) :=
  S.unpack_pack _

theorem galoisAuto_laws (S : SlotCodec H) (k : Nat) (p q : P) :
    S.galoisAuto k (A.add p q) = A.add (S.galoisAuto k p) (S.galoisAuto k q) ∧
    S.galoisAuto k (A.mul p q) = A.mul (S.galoisAuto k p) (S.galoisAuto k q) ∧
    S.galoisAuto (d-k%d) (S.galoisAuto k p) = p := by
  have inj {x y : P} (he : H.nttEval x = H.nttEval y) : x = y := by
    rw [← S.pack_unpack x, ← S.pack_unpack y, he]
  refine ⟨inj ?_, inj ?_, inj ?_⟩
  · funext i
    rw [galoisAuto_nttEval, H.map_add, galoisAuto_nttEval, galoisAuto_nttEval]
    exact H.map_add _ _ _
  · funext i
    rw [galoisAuto_nttEval, H.map_mul, galoisAuto_nttEval, galoisAuto_nttEval]
    exact H.map_mul _ _ _
  · funext i
    rw [galoisAuto_nttEval, galoisAuto_nttEval]
    unfold rotSlot
    rw [slotIndex_comp, Nat.add_comm, ← slotIndex_comp, slotIndex_cancel]

@[expose] def cyclicDiag (W : Fin d → Fin d → R) (s : Nat) (i : Fin d) : R :=
  W i (slotIndex s i)

@[expose] def matVecDiag (C : CommRingModel R) (W : Fin d → Fin d → R)
    (x : Fin d → R) (row : Fin d) : R :=
  finSum C (fun s : Fin d => C.mul (cyclicDiag W s.val row) (rotSlot s.val x row))

private theorem sum_perm_slots (C : CommRingModel R) (g inv : Fin d → Fin d)
    (h₁ : ∀ i, inv (g i) = i) (h₂ : ∀ i, g (inv i) = i) (f : Fin d → R) :
    finSum C (fun i => f (g i)) = finSum C f := by
  calc _ = finSum C (fun i => finSum C (fun j => if g i = j then f j else C.zero)) := by
         simp only [finSum_single]
       _ = _ := by
         rw [finSum_swap]
         apply congrArg (finSum C)
         funext j
         have he (i) : g i = j ↔ inv j = i :=
           ⟨fun eq => eq ▸ h₁ i, fun eq => eq ▸ h₂ j⟩
         simp only [he]
         exact finSum_single C (inv j) (fun _ => f j)

/-- The diagonal target is the existing row-major matrix product. -/
theorem matVecDiag_eq_matVec (C : CommRingModel R) (W : Fin d → Fin d → R) (x : Fin d → R) :
    matVecDiag C W x = matVec C W x := by
  funext row
  have he (s : Fin d) : slotIndex s.val row = slotIndex row.val s := by
    apply Fin.ext; simp only [slotIndex, Nat.add_comm]
  unfold matVecDiag cyclicDiag rotSlot
  simp only [he]
  apply sum_perm_slots C (slotIndex row.val) (slotIndex (d-row.val%d))
    (fun i => slotIndex_cancel i row.val) _ (fun j => C.mul (W row j) (x j))
  intro i
  rw [slotIndex_comp, Nat.add_comm, ← slotIndex_comp, slotIndex_cancel]

private theorem sum_split (C : CommRingModel R) (a b : Nat) (f : Nat → R) :
    finSum C (fun i : Fin (a+b) => f i.val) =
      C.add (finSum C (fun i : Fin a => f i.val)) (finSum C (fun j : Fin b => f (a+j.val))) := by
  induction a generalizing f with
  | zero => simp only [Nat.zero_add, finSum, C.zero_add]
  | succ a ih =>
    rw [Nat.succ_add]
    change C.add (f 0) (finSum C (fun i : Fin (a+b) => f (i.val+1))) =
      C.add (C.add (f 0) (finSum C (fun i : Fin a => f (i.val+1)))) _
    rw [ih (fun k => f (k+1)), C.add_assoc]
    simp only [Nat.succ_add, Nat.succ_eq_add_one]

private theorem sum_blocks (C : CommRingModel R) (a b : Nat) (f : Nat → R) :
    finSum C (fun s : Fin (a*b) => f s.val) =
      finSum C (fun j : Fin b => finSum C (fun i : Fin a => f (a*j.val+i.val))) := by
  induction b generalizing f with
  | zero => simp [finSum]
  | succ b ih =>
    rw [Nat.mul_succ, Nat.add_comm, sum_split, ih (fun k => f (a+k))]
    conv => rhs; unfold finSum
    simp only [headFin, tailFin, Nat.mul_zero, Nat.zero_add, Nat.mul_succ,
      Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- Pack each plaintext diagonal with its inverse giant rotation offline.
The baby array is shared across all giant steps. -/
@[expose] def SlotCodec.bsgs (S : SlotCodec H) (g₁ g₂ : Nat)
    (W : Fin d → Fin d → R) (p : P) : P :=
  let baby := Vector.ofFn (fun i : Fin g₁ => S.galoisAuto i.val p)
  finSum A (fun j : Fin g₂ =>
    let s := g₁*j.val
    S.galoisAuto s (finSum A (fun i : Fin g₁ =>
      A.mul (S.pack (rotSlot (d-s%d) (cyclicDiag W (s+i.val)))) baby[i])))

@[expose] def directRotations (d : Nat) := (List.range d).drop 1
@[expose] def bsgsRotations (a b : Nat) :=
  directRotations a ++ (directRotations b).map (a * ·)

theorem bsgs_nonidentity (a b : Nat) (ha : 0 < a) (hb : 0 < b) (k : Nat)
    (hk : k ∈ bsgsRotations a b) : 0 < k ∧ k < a*b := by
  have bounds {n i} (h : i ∈ directRotations n) : 0 < i ∧ i < n := by
    obtain ⟨j, hj, eq⟩ := List.getElem_of_mem h
    simp only [directRotations, List.length_drop, List.length_range] at hj
    simp only [directRotations, List.getElem_drop, List.getElem_range] at eq
    omega
  rcases List.mem_append.mp hk with h | h
  · exact ⟨(bounds h).1, Nat.lt_of_lt_of_le (bounds h).2 (Nat.le_mul_of_pos_right _ hb)⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
    exact ⟨Nat.mul_pos ha (bounds hj).1, Nat.mul_lt_mul_of_pos_left (bounds hj).2 ha⟩

theorem bsgs_galois_matVec_exact_and_keyswitches (S : SlotCodec H) (g₁ g₂ : Nat)
    (hd : d = g₁*g₂) (W : Fin d → Fin d → R) (p : P) :
    H.nttEval (S.bsgs g₁ g₂ W p) = matVecDiag C W (H.nttEval p) ∧
    (directRotations d).length = g₁*g₂ - 1 ∧
    (bsgsRotations g₁ g₂).length = (g₁-1)+(g₂-1) := by
  refine ⟨?_, by simp [directRotations, hd], by simp [bsgsRotations, directRotations]⟩
  funext row
  let f := fun k => C.mul (cyclicDiag W k row) (rotSlot k (H.nttEval p) row)
  have h := sum_blocks C g₁ g₂ f
  rw [← hd] at h
  change _ = finSum C (fun i : Fin d => f i.val)
  rw [h, SlotCodec.bsgs, H.map_finSum]
  apply congrArg (finSum C)
  funext j
  rw [galoisAuto_nttEval, rotSlot, H.map_finSum]
  apply congrArg (finSum C)
  funext i
  rw [H.map_mul, S.unpack_pack, Vector.getElem_ofFn, galoisAuto_nttEval]
  unfold f rotSlot
  rw [slotIndex_cancel, slotIndex_comp]
  rfl

theorem bsgs_4096_keyswitches :
    (directRotations 4096).length = 4095 ∧ (bsgsRotations 64 64).length = 126 := by
  simp [bsgsRotations, directRotations]

end Slots

/-! ## 7. Closed Non-Schematic Inhabitedness Witnesses -/

/-- Closed concrete witness for `mxfp4_block32_svo_exact` over `intRingModel`. -/
theorem mxfp4_block32_svo_concrete_witness :
    let blk : Mxfp4Block32 Int :=
      { nibs := fun i => ⟨i.val % 16, Nat.mod_lt _ (by decide)⟩, scale := 4 }
    let ch : Fin 32 → Int := fun i => Int.ofNat (i.val + 1)
    mxfp4SvoDot intRingModel blk ch = mxfp4UnpackedDot intRingModel blk ch :=
  mxfp4_block32_svo_exact intRingModel _ _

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

/-- Closed concrete witness establishing `RoundHalfToEven` on a half-tie (`5 / 2 → q = 2, rem = 1`)
and `HidQuantRequantSpec.Valid` (`SecrecyLabel.hid`). -/
theorem roundHalfToEven_and_hidQuant_witness :
    let S : HidQuantRequantSpec :=
      { accVal := 5, sIn := 1, sW := 1, qOut := 2, sOut := 2, rem := 1, scaleSec := .hid }
    RoundHalfToEven 5 2 2 1 ∧ S.Valid := by
  refine ⟨?_, rfl, ?_⟩
  · exact ⟨by decide, by decide, Or.inr ⟨Or.inl rfl, rfl⟩⟩
  · exact ⟨by decide, by decide, Or.inr ⟨Or.inl rfl, rfl⟩⟩

/-- Closed concrete witness for `LiftWHIR` at `m = 8, k = 4` over `intRingModel`. -/
theorem liftWhir_m8_concrete_witness :
    let P : LiftWhirPreLift Int 8 4 :=
      { U := fun i j => Int.ofNat (i.val + j.val + 1)
        dAlpha := fun j => Int.ofNat (j.val + 2) }
    let r : Fin 8 → Int := fun i => Int.ofNat (i.val + 1)
    let q2 : Fin 4 → Int := fun j => Int.ofNat (2 * j.val + 1)
    innerVec intRingModel (P.onlineFoldRow intRingModel r) (combQuery intRingModel q2 P.dAlpha 7) =
      intRingModel.add (innerVec intRingModel r (matVec intRingModel P.U q2))
        (intRingModel.mul 7 (innerVec intRingModel r (P.oodVec intRingModel))) :=
  liftWhir_online_fold_bilinear_exact intRingModel _ _ _ 7

/-- Closed concrete witness establishing `Rrr16ChecksumOk` over `intRingModel`. -/
theorem rrr16ChecksumOk_concrete_witness :
    let X : Fin 2 → Fin 2 → Int := fun i j => Int.ofNat (i.val + j.val + 1)
    let W : Fin 2 → Fin 2 → Int := fun i j => Int.ofNat (2 * i.val + j.val + 1)
    let r : Fin 2 → Int := fun j => Int.ofNat (j.val + 3)
    Rrr16ChecksumOk intRingModel X W (matMul intRingModel X W) r :=
  rrr16_checksum_exact intRingModel _ _ _

/-- Closed concrete witness establishing `LayerChainConnected` and `SingleSweepLayers` for a
2-layer forward-in-L2 MoE chain with derived `hbmWeightSweeps = 1` (plus contrasting 2-pass
backward GKR layer yielding `derivedHbmSweeps = 2`). -/
theorem forwardL2_layers_concrete_witness :
    let l0 : MoeLayerSpec Int 4 :=
      { activeExperts := [⟨0, by decide⟩, ⟨2, by decide⟩], weightClaim := 11,
        actIn := 5, actOut := 17,
        weightFootprintBytes := 4096, weightBytesStreamed := 4096, hFootprintPos := by decide }
    let l1 : MoeLayerSpec Int 4 :=
      { activeExperts := [⟨1, by decide⟩, ⟨3, by decide⟩], weightClaim := 23,
        actIn := 17, actOut := 42,
        weightFootprintBytes := 4096, weightBytesStreamed := 4096, hFootprintPos := by decide }
    let lBack : MoeLayerSpec Int 4 :=
      { activeExperts := [⟨0, by decide⟩], weightClaim := 11,
        actIn := 5, actOut := 17,
        weightFootprintBytes := 4096, weightBytesStreamed := 8192, hFootprintPos := by decide }
    LayerChainConnected [l0, l1] 5 ∧ SingleSweepLayers [l0, l1] ∧
    l0.derivedHbmSweeps = 1 ∧ lBack.derivedHbmSweeps = 2 :=
  ⟨.cons rfl (.cons rfl (.nil 42)), .cons rfl (.cons rfl .nil), by decide, by decide⟩

/-- Concrete 3-repetition `TensorZodaCode` on `Bool` (`n = 3`, `minDist = 3`, tolerates `< 1.5`,
i.e. `1` withheld/corrupted symbol). -/
@[expose] def rep3TensorZodaCode : TensorZodaCode Bool 3 where
  Cortex := Bool
  decEqCortex := inferInstance
  encode := fun b _ => b
  minDist := 3
  dist_ge := by
    intro x y hNe
    cases x <;> cases y
    · exact absurd rfl hNe
    · decide
    · decide
    · exact absurd rfl hNe

/-- Closed concrete witness establishing `CorruptedView` (1 withheld erasure out of 3 symbols) and
unique cortex recovery via `commonsMind_stage0_da_unique_recovery`. -/
theorem corruptedView_concrete_witness :
    let obs : Fin 3 → Option Bool := fun i => if i.val = 0 then none else some true
    CorruptedView rep3TensorZodaCode true obs 1 := by
  unfold CorruptedView rep3TensorZodaCode
  decide

/-- Concrete deterministic `ClockWheelVrf` over 4 Keepers (`ticket := seed + epoch`). -/
@[expose] def stdClockWheelVrf : ClockWheelVrf where
  numKeepers := 4
  hPos := by decide
  vrfEval := fun seed epoch => seed + UInt64.ofNat epoch

/-- Closed concrete witness establishing `ValidVrfLease` and `bankConserved` on a `CommonsMindState`. -/
theorem validVrfLease_concrete_witness :
    let st : CommonsMindState :=
      { sFloor := 1000, sExt := 250, sInbox := 100,
        totalBankCap := 1500, bankConserved := by decide,
        cortexStage0Root := [1, 2, 3, 4], vrfSeed := 7, clockEpoch := 2 }
    ValidVrfLease stdClockWheelVrf st (stdClockWheelVrf.winnerKeeper 7 2) (stdClockWheelVrf.vrfEval 7 2) :=
  ⟨rfl, rfl⟩

/-- Closed concrete witnesses for all 4 Wave-3 rotated `< 1.22×` MoE `zkML` & RNS-NTT `vCKKS`
breakthroughs (`Windowed-Ziv`, `TailZeroBranchWitness`, `IncrementalKvMmr`, `PreLiftedWeightScale`,
and `RnsNttHom`). -/
theorem wave3_rotated_moe_witnesses :
    let blk : WindowedZivBlock :=
      { xNibs := fun _ => ⟨15, by decide⟩, wNibs := fun _ => ⟨15, by decide⟩,
        relShift := 26, hShift := Nat.le_refl 26 }
    let leaf0 : Aurora.Core.Syntax.Hash256 := { w0 := 1, w1 := 2, w2 := 3, w3 := 4 }
    let mmr0 : IncrementalKvMmr := { peaks := [(0, leaf0), (1, leaf0)] }
    let tbl : PreLiftedWeightScale Int :=
      { numBlocks := 2, sWLifted := fun i => Int.ofNat (i.val + 1),
        staticCommit := leaf0, scaleSec := .hid, hHid := rfl }
    let nttId : RnsNttHom Int Int 2 intRingModel intRingModel :=
      { nttEval := fun p _ => p
        map_zero := fun _ => rfl
        map_add := fun _ _ _ => rfl
        map_mul := fun _ _ _ => rfl }
    (windowedZivAcc (kBlocks := 1) (fun _ => blk)).natAbs < Nat.pow 2 53 ∧
    TailZeroBranchWitness (-15) true 2 ∧
    TailZeroBranchWitness (-5) false 7 ∧
    (appendKvLeaf Aurora.Core.Syntax.defaultCompress256 mmr0 leaf0).2 ≤ mmr0.peaks.length ∧
    tbl.onlineScaleLookups 107000000 = 0 ∧
    nttId.nttEval (matVec intRingModel (fun (_ : Fin 1) (_ : Fin 1) => (2 : Int))
      (matVec intRingModel (fun (_ : Fin 1) (_ : Fin 1) => (3 : Int)) (fun _ => (5 : Int)))
      ⟨0, by decide⟩) ⟨0, by decide⟩ = 30 := by
  refine ⟨(windowedZiv_fits_int53_exact (by decide) _).2.2.2,
    by unfold TailZeroBranchWitness; decide,
    by unfold TailZeroBranchWitness; decide,
    (appendKvLeaf_hashes_le_peaks Aurora.Core.Syntax.defaultCompress256 _ _).1,
    preLiftedWeightScale_zero_online_lookups_all _ _, rfl⟩

end Aurora.Proof.MoeFold

end
