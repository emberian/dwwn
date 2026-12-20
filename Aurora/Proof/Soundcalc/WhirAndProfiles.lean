module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.Soundcalc.ArithmeticAndBaseFold

public section

set_option exponentiation.threshold 600

namespace Aurora.Proof.Soundcalc

/-! ## 7. `[DKT26]` Linear-`n` Johnson WHIR, `LiftWHIR` (`m = 8`), & `ChaiFan` Refutation -/

/-- `[DKT26]` Theorem 5.12 linear-`n` Johnson correlated-agreement error:
`8 · n · (m + 1/2)³ / (3 · ρ_- · |𝔽|) = n · (2m + 1)³ · ρ_-.den / (3 · ρ_-.num · 2^{fieldBits})`. -/
@[expose] def dkt26JohnsonErr (codeN jbrM : Nat) (rhoMinus : ExactRat) (hRhoNum : 0 < rhoMinus.num)
    (fieldBits : Nat) : ExactRat :=
  let oddCube := Nat.pow (2 * jbrM + 1) 3
  ⟨codeN * oddCube * rhoMinus.den,
   3 * rhoMinus.num * Nat.pow 2 fieldBits,
   Nat.mul_pos (Nat.mul_pos (by decide) hRhoNum) (Nat.pow_pos (by decide))⟩

/-- Concrete WHIR profile under `[DKT26]` proven Johnson decoding. -/
structure WhirParams where
  fieldBits     : Nat
  codeLogN      : Nat
  rateInv       : Nat
  rateInvGt1    : 1 < rateInv := by decide
  integralDim   : Nat.pow 2 codeLogN % rateInv = 0 := by decide
  degreePos     : 0 < Nat.pow 2 codeLogN / rateInv - 1 := by decide
  sqrtRateUB    : ExactRat
  eta           : ExactRat
  jbrM          : Nat
  queries       : Nat
  powBits       : Nat
  deriving Repr

/-- DKT Theorem 5.12 uses maximum degree `D = k - 1` in the reciprocal
factor, while the query factor can conservatively use an upper bound on √(k/n). -/
@[expose] def WhirParams.rhoMinus (p : WhirParams) : ExactRat :=
  let n := Nat.pow 2 p.codeLogN
  ⟨n / p.rateInv - 1, n, Nat.pow_pos (by decide)⟩

@[expose] def whirDkt26Err (p : WhirParams) : ExactRat :=
  dkt26JohnsonErr p.rhoMinus.den p.jbrM p.rhoMinus p.degreePos p.fieldBits

/-- Conservative Johnson per-query factor `1 - δ_LB = sqrtRateUB + η`. -/
@[expose] def whirQueryFactor (p : WhirParams) : ExactRat :=
  p.sqrtRateUB.add p.eta

/-- WHIR query-phase error `(sqrtRateUB + η)^queries / 2^{powBits}` (classical ROM PoW credit). -/
@[expose] def whirQueryErr (p : WhirParams) : ExactRat :=
  applyClassicalGrind ((whirQueryFactor p).pow p.queries) p.powBits

/-- WHIR QROM query-phase error `(sqrtRateUB + η)^queries / 2^{⌊powBits / 2⌋}` (Grover half-credit). -/
@[expose] def whirQueryErrQrom (p : WhirParams) : ExactRat :=
  applyQromGrind ((whirQueryFactor p).pow p.queries) p.powBits

/-- Combined `[DKT26]` Johnson WHIR RBR error (`ε_DKT26 + ε_query`, classical ROM PoW credit). -/
@[expose] def whirTotalErr (p : WhirParams) : ExactRat :=
  (whirDkt26Err p).add (whirQueryErr p)

/-- Combined `[DKT26]` Johnson WHIR QROM RBR error (`ε_DKT26 + ε_query_qrom`, Grover half-credit). -/
@[expose] def whirTotalErrQrom (p : WhirParams) : ExactRat :=
  (whirDkt26Err p).add (whirQueryErrQrom p)

/-- SEAL-parity EVM `Johnson106` WHIR profile (`rate = 1/16`, `√ρ = 1/4`, `η = 1/200`, `m = 25`,
`43` queries, `22b` PoW over `GF(2^192)`). -/
@[expose] def whirEvmJohnson106 : WhirParams where
  fieldBits  := 192
  codeLogN   := 20
  rateInv    := 16
  sqrtRateUB := ExactRat.mkPos 1 4
  eta        := ExactRat.mkPos 1 200
  jbrM       := 25
  queries    := 43
  powBits    := 22

/-- EVM `Johnson128` WHIR profile (`rate = 1/16`, `√ρ = 1/4`, `η = 1/200`, `m = 25`,
`54` queries, `22b` PoW over `GF(2^192)`). -/
@[expose] def whirEvmJohnson128 : WhirParams where
  fieldBits  := 192
  codeLogN   := 20
  rateInv    := 16
  sqrtRateUB := ExactRat.mkPos 1 4
  eta        := ExactRat.mkPos 1 200
  jbrM       := 25
  queries    := 54
  powBits    := 22

/-- **SEAL-Parity EVM `Johnson106` Clearance (`whir_evm_johnson106_clears_106b`):**
Proves `43` queries + `22b` PoW clears `≥ 106` bits RBR under `[DKT26]` linear-`n` Johnson bounds. -/
theorem whir_evm_johnson106_clears_106b :
    whirEvmJohnson106.queries = 43 ∧
    whirEvmJohnson106.powBits = 22 ∧
    106 ≤ secBits (whirTotalErr whirEvmJohnson106) := by
  decide

/-- **EVM `Johnson128` Clearance (`whir_evm_johnson128_clears_128b`):**
Proves `54` queries + `22b` PoW clears `≥ 128` bits RBR under `[DKT26]` linear-`n` Johnson bounds. -/
theorem whir_evm_johnson128_clears_128b :
    128 ≤ secBits (whirTotalErr whirEvmJohnson128) := by
  decide

/-- `LiftWHIR` (`ePrint 2026/1561`) `m`-row DEEP pre-lift parameters over a `[DKT26]` Johnson oracle. -/
structure LiftWhirParams where
  mLift       : Nat
  logK        : Nat
  rateInv     : Nat
  rateInvGt1  : 1 < rateInv := by decide
  fieldBits   : Nat
  sqrtRateUB  : ExactRat
  eta         : ExactRat
  listBoundB  : Nat
  jbrM        : Nat
  queries     : Nat
  powBits     : Nat
  degreePos   : 0 < Nat.pow 2 logK - 1 := by decide
  fieldGtDom  : Nat.pow 2 logK * rateInv < Nat.pow 2 fieldBits := by decide
  deriving Repr

/-- `LiftWHIR` Lemma A.7 charges pairwise collisions on the OOD domain
and the linear row-selection test over the full field. -/
@[expose] def liftWhirDeepPinningErr (p : LiftWhirParams) : ExactRat :=
  let k := Nat.pow 2 p.logK
  let domN := k * p.rateInv
  let pairs := (p.listBoundB * (p.listBoundB - 1)) / 2
  let ood : ExactRat := ⟨pairs * (k - 1), Nat.pow 2 p.fieldBits - domN, Nat.sub_pos_of_lt p.fieldGtDom⟩
  ood.add ⟨p.listBoundB, 2 ^ p.fieldBits, Nat.pow_pos (by decide)⟩

theorem liftWhirDeepPinningErr_includes_batching_term (p : LiftWhirParams) :
    ExactRat.le ⟨p.listBoundB, 2 ^ p.fieldBits, Nat.pow_pos (by decide)⟩ (liftWhirDeepPinningErr p) :=
  ExactRat.le_add_right _ _

/-- A.9 also charges A.5 constraint batching and the folded evaluation.
Together with A.7 the full-field numerator is 2B + 1. -/
@[expose] def liftWhirOuterErr (p : LiftWhirParams) : ExactRat :=
  (liftWhirDeepPinningErr p).add ⟨p.listBoundB + 1, 2 ^ p.fieldBits, Nat.pow_pos (by decide)⟩

/-! ### Eight-row scalar tree

A tree samples three successive scalars. A.9 uses an independent eight-coordinate
row vector. Keep the two experiments and their agreement thresholds separate. -/

/-- The exact domain and radius premises of `reedSolomon_multiword_fold_udr_mca`.
Carrying the agreement prevents using a Johnson query factor for a UDR tree. -/
structure UdrTreeParams where
  n : Nat
  k : Nat
  agreement : Nat
  dimPos : 0 < k := by decide
  dimFits : k ≤ n := by decide
  fits : agreement ≤ n := by decide
  radius : 2 * (n - agreement) < n - (k - 1) := by decide
  deriving Repr

@[expose] def UdrTreeParams.pairExBound (p : UdrTreeParams) : Nat :=
  let height := p.n / (2 * p.agreement - p.k + 1 - p.n)
  p.k * height + (p.n - p.k)

/-- Four, two and one pairs at the successive layers. -/
@[expose] def UdrTreeParams.m8McaErr (p : UdrTreeParams) (fieldBits : Nat) : ExactRat :=
  ⟨7 * p.pairExBound, 2 ^ fieldBits, Nat.pow_pos (by decide)⟩

@[expose] def UdrTreeParams.queryFactor (p : UdrTreeParams) : ExactRat :=
  ⟨p.agreement, p.n, Nat.lt_of_lt_of_le p.dimPos p.dimFits⟩

@[expose] def udrTreeM8 : UdrTreeParams where
  n := 524288
  k := 131072
  agreement := 327680

/-- The least admissible agreement follows from strict uniqueness, including
the degree-minus-one correction. The lower Johnson threshold 270336 fails. -/
theorem udrTreeM8_radius_iff (a : Nat) :
    2 * (udrTreeM8.n - a) < udrTreeM8.n - (udrTreeM8.k - 1) ↔ 327680 ≤ a := by
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro ha
    have bound := Nat.mul_le_mul_left 2 (Nat.sub_le_sub_left (Nat.le_of_lt_succ ha) udrTreeM8.n)
    exact Nat.not_lt_of_ge (Nat.le_trans (by decide) bound) h
  · intro ha
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.sub_le_sub_left ha udrTreeM8.n))
      (by decide)

/-- Budget for the scalar tree MCA and independent position checks only.
The caller supplies the credited grinding bits. No outer test or compiler
guarantee is inferred from these two terms. -/
@[expose] def udrTreeM8Err (fieldBits queries grindCredit : Nat) : ExactRat :=
  (udrTreeM8.m8McaErr fieldBits).add ((udrTreeM8.queryFactor.pow queries).divPow2 grindCredit)

theorem udrTreeM8_query_budget :
    udrTreeM8.queryFactor.eq (ExactRat.mkPos 5 8) ∧
    (udrTreeM8.m8McaErr 192).num = 481039089664 ∧
    secBits (udrTreeM8Err 192 159 20) = 127 ∧ secBits (udrTreeM8Err 192 160 20) = 128 ∧
    secBits (udrTreeM8Err 320 374 11) = 264 ∧ secBits (udrTreeM8Err 320 375 11) = 265 := by
  decide

/-- Independent row weights. Charge the zero leading coordinate separately from
the folded constraint in A.9. For the nonzero fibers LineToAffine costs
B/(q-1), hence (1+B)/q overall. -/
@[expose] def UdrTreeParams.rowErr (p : UdrTreeParams) (bits : Nat) : ExactRat :=
  ⟨1 + p.pairExBound, 2 ^ bits, Nat.pow_pos (by decide)⟩

/-- Use the exact integral agreement implied by the query factor. Outside UDR
the row theorem gives no credit. -/
@[expose] def LiftWhirParams.rowErr (p : LiftWhirParams) : ExactRat :=
  let k := 2 ^ p.logK
  let n := k * p.rateInv
  let f := p.sqrtRateUB.add p.eta
  let a := n * f.num / f.den
  if h : 0 < k ∧ k ≤ n ∧ a ≤ n ∧ 2 * (n - a) < n - (k - 1) then
    UdrTreeParams.rowErr ⟨n, k, a, h.1, h.2.1, h.2.2.1, h.2.2.2⟩ p.fieldBits
  else ExactRat.one

/- Conditional A.9 accounting assumes the joint list bound and inner WHIR
error coverage by DKT + queries. The identity-generator term is separate. -/
@[expose] def LiftWhirParams.rhoMinus (p : LiftWhirParams) : ExactRat :=
  let k := Nat.pow 2 p.logK
  ⟨k - 1, k * p.rateInv, Nat.mul_pos (Nat.pow_pos (by decide))
    (Nat.lt_trans Nat.zero_lt_one p.rateInvGt1)⟩

@[expose] def liftWhirDkt26Err (p : LiftWhirParams) : ExactRat :=
  dkt26JohnsonErr p.rhoMinus.den p.jbrM p.rhoMinus p.degreePos p.fieldBits

/-- LiftWHIR outer tests, proximity and query error with classical PoW credit. -/
@[expose] def liftWhirTotalErr (p : LiftWhirParams) : ExactRat :=
  let qErr := applyClassicalGrind ((p.sqrtRateUB.add p.eta).pow p.queries) p.powBits
  (liftWhirOuterErr p).add (p.rowErr.add ((liftWhirDkt26Err p).add qErr))

/-- Combined `LiftWHIR` QROM RBR error (Grover `⌊powBits / 2⌋` PoW credit): outer tests + `[DKT26]` + query error. -/
@[expose] def liftWhirTotalErrQrom (p : LiftWhirParams) : ExactRat :=
  let qErr := applyQromGrind ((p.sqrtRateUB.add p.eta).pow p.queries) p.powBits
  (liftWhirOuterErr p).add (p.rowErr.add ((liftWhirDkt26Err p).add qErr))

/-- `LiftWHIR` `m = 8` profile over `GF(2^192)` (`k = 2^17` per row, `n = 2^19`, rate `1/4`, `q = 160`, `20b` PoW). -/
@[expose] def liftWhirM8Gf192 : LiftWhirParams where
  mLift      := 8
  logK       := 17
  rateInv    := 4
  fieldBits  := 192
  sqrtRateUB := ExactRat.mkPos 1 2
  eta        := ExactRat.mkPos 1 8
  listBoundB := 64
  jbrM       := 16
  queries    := 160
  powBits    := 20

/-- `LiftWHIR` `m = 8` QROM profile over `GF(2^320)` updated for Grover half-credit
(`k = 2^17` per row, `n = 2^19`, rate `1/4`, `q = 375` UDR queries, `22b` PoW = `11b` Grover credit). -/
@[expose] def liftWhirM8Gf320Qrom : LiftWhirParams where
  mLift      := 8
  logK       := 17
  rateInv    := 4
  fieldBits  := 320
  sqrtRateUB := ExactRat.mkPos 1 2
  eta        := ExactRat.mkPos 1 8
  listBoundB := 64
  jbrM       := 16
  queries    := 375
  powBits    := 22

/-- Both catalog draws use eight independent weights and the same strict UDR
radius. The query factor and the row charge refer to that very threshold. -/
theorem liftWhir_m8_udr_profiles :
    [liftWhirM8Gf192, liftWhirM8Gf320Qrom].all (fun p =>
      decide (p.mLift = 8 ∧ 2 ^ p.logK = udrTreeM8.k ∧
        2 ^ p.logK * p.rateInv = udrTreeM8.n ∧
        (p.sqrtRateUB.add p.eta).eq udrTreeM8.queryFactor ∧
        p.rowErr.eq (udrTreeM8.rowErr p.fieldBits))) = true ∧
    2 * (udrTreeM8.n - udrTreeM8.agreement) < udrTreeM8.n - (udrTreeM8.k - 1) := by
  exact ⟨by decide, udrTreeM8.radius⟩

/-- The interpolation theorem requires `1 ≤ D ≤ n - 2`. -/
private theorem degree_fits (k r : Nat) (hk : 0 < k - 1) (hr : 1 < r) :
    k - 1 ≤ k * r - 2 := by
  have pos : 0 < k := Nat.lt_of_lt_of_le hk (Nat.sub_le _ _)
  have h : k + 1 ≤ k * r := calc
    k + 1 ≤ k + k := Nat.add_le_add_left pos k
    _ = k * 2 := (Nat.mul_two _).symm
    _ ≤ k * r := Nat.mul_le_mul_left k hr
  exact Nat.sub_le_sub_right h 2

/-- Multiplying out the reciprocal degree ratio gives `n² (2m+1)³ / (3 D |F|)`. -/
private theorem dkt26_degree_closed (n k m bits : Nat) (hn : 0 < n) (hk : 0 < k - 1) :
    dkt26JohnsonErr n m ⟨k - 1, n, hn⟩ hk bits =
      ⟨n^2 * (2*m+1)^3, 3 * (k - 1) * 2^bits,
        Nat.mul_pos (Nat.mul_pos (by decide) hk) (Nat.pow_pos (by decide))⟩ := by
  have num : n * (2*m+1)^3 * n = n^2 * (2*m+1)^3 := by
    rw [Nat.pow_two, Nat.mul_assoc, Nat.mul_comm ((2*m+1)^3), ← Nat.mul_assoc]
  unfold dkt26JohnsonErr
  exact congrArg (fun x => ExactRat.mk x (3 * (k - 1) * 2^bits)
    (Nat.mul_pos (Nat.mul_pos (by decide) hk) (Nat.pow_pos (by decide)))) num

theorem whir_degree_bound (p : WhirParams) :
    let n := Nat.pow 2 p.codeLogN
    let k := n / p.rateInv
    k * p.rateInv = n ∧ 0 < k - 1 ∧ k - 1 ≤ n - 2 ∧
    whirDkt26Err p = ⟨n^2 * (2*p.jbrM+1)^3, 3 * (k - 1) * 2^p.fieldBits,
      Nat.mul_pos (Nat.mul_pos (by decide) p.degreePos) (Nat.pow_pos (by decide))⟩ := by
  intro n k
  have fits : k * p.rateInv = n := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero p.integralDim)
  refine ⟨fits, p.degreePos, ?_, dkt26_degree_closed n k _ _ (Nat.pow_pos (by decide)) p.degreePos⟩
  exact Nat.le_trans (degree_fits k p.rateInv p.degreePos p.rateInvGt1) (Nat.le_of_eq
    (congrArg (fun t => t - 2) fits))

theorem liftWhir_degree_bound (p : LiftWhirParams) :
    let k := Nat.pow 2 p.logK
    let n := k * p.rateInv
    0 < k - 1 ∧ k - 1 ≤ n - 2 ∧
    liftWhirDkt26Err p = ⟨n^2 * (2*p.jbrM+1)^3, 3 * (k - 1) * 2^p.fieldBits,
      Nat.mul_pos (Nat.mul_pos (by decide) p.degreePos) (Nat.pow_pos (by decide))⟩ := by
  intro k n
  exact ⟨p.degreePos, degree_fits k p.rateInv p.degreePos p.rateInvGt1,
    dkt26_degree_closed n k _ _ p.rhoMinus.denPos p.degreePos⟩

/-- Add the two full-field tests without introducing another factor of `|F|`. -/
private theorem add_common_den (r : ExactRat) (x y d : Nat) (h : 0 < d) :
    ((r.add ⟨x,d,h⟩).add ⟨y,d,h⟩).eq (r.add ⟨x+y,d,h⟩) := by
  have num : (r.num*d+x*r.den)*d+y*(r.den*d) = (r.num*d+(x+y)*r.den)*d := by
    rw [← Nat.mul_assoc y r.den d, ← Nat.add_mul, Nat.add_assoc, ← Nat.add_mul]
  unfold ExactRat.eq ExactRat.add
  dsimp only
  rw [num, Nat.mul_assoc, Nat.mul_comm d (r.den * d)]

/-- A.7 and A.9 together account for the pairwise OOD term plus `(2B+1)/|F|`. -/
theorem liftWhir_outer_closed (p : LiftWhirParams) :
    let k := Nat.pow 2 p.logK
    let q := Nat.pow 2 p.fieldBits
    let B := p.listBoundB
    let ood : ExactRat := ⟨(B*(B-1)/2) * (k-1), q - k * p.rateInv, Nat.sub_pos_of_lt p.fieldGtDom⟩
    (liftWhirOuterErr p).eq (ood.add ⟨2*B+1, q, Nat.pow_pos (by decide)⟩) := by
  intro k q B ood
  rw [Nat.two_mul, Nat.add_assoc B B 1]
  exact add_common_den ood B (B + 1) q (Nat.pow_pos (by decide))

/-- Check the concrete DKT fractions, including the effect of the reciprocal
on the exception bound. The old rate-only estimate was smaller. -/
theorem johnson_degree_ratio_profiles :
    whirEvmJohnson106.rhoMinus.eq (ExactRat.mkPos 65535 1048576) ∧
    liftWhirM8Gf192.rhoMinus.eq (ExactRat.mkPos 131071 524288) ∧
    liftWhirM8Gf320Qrom.rhoMinus.eq (ExactRat.mkPos 131071 524288) ∧
    liftWhirDkt26Err liftWhirM8Gf192 = ExactRat.mkPos (524288^2 * 35937) (393213 * 2^192) ∧
    (dkt26JohnsonErr 524288 16 (ExactRat.mkPos 1 4) (by decide) 192).lt
      (liftWhirDkt26Err liftWhirM8Gf192) := by
  exact ⟨by decide, by decide, by decide, rfl, by decide⟩

/-- **`LiftWHIR` `m = 8` DEEP List-Pinning Soundness under Grover Half-Credit (`liftWhir_m8_johnson_sound_bits`):**
Under the A.9 and BCS accounting assumptions, proves `≥ 128` bits classical RBR over `GF(2^192)`
and `≥ 265` bits Grover-corrected RBR
(`≥ 128` bits `[CDHZ25]` QROM with 384-bit digests) over `GF(2^320)` at `q = 375` UDR queries. -/
theorem liftWhir_m8_johnson_sound_bits :
    liftWhirM8Gf192.mLift = 8 ∧
    128 ≤ secBits (liftWhirTotalErr liftWhirM8Gf192) ∧
    265 ≤ secBits (liftWhirTotalErrQrom liftWhirM8Gf320Qrom) ∧
    128 ≤ secBits (cdhz25QromTotalErr 384 64 (liftWhirTotalErrQrom liftWhirM8Gf320Qrom)) := by
  have h192 : 128 ≤ secBits (liftWhirTotalErr liftWhirM8Gf192) := by decide
  have h320 : 265 ≤ secBits (liftWhirTotalErrQrom liftWhirM8Gf320Qrom) := by decide
  exact ⟨rfl, h192, h320, (digest384_qrom_q64_clears_128b _ h320).1⟩

/-! ## 7b. Standardized 2-Lane `GF(2^192)^2` (`Qrom128`), `GentleWHIR` (`m0=1, k=4, d=3`), & `Akita + Whiteout` -/

/-- 2-Lane `GF(2^192)^2` (`384`-bit challenge pair, `12 CLMUL`s) `Qrom128` Johnson profile
(`q = 266`, `22b` PoW = `11b` Grover half-credit, `rate = 1/4`, `jbrM = 16`), retiring 40-byte
`GF(2^320)` (`Ext5`) while delivering `> 370b` algebraic challenge-pair RBR. -/
@[expose] def auroraGf192x2Qrom128 : WhirParams where
  fieldBits  := 384
  codeLogN   := 20
  rateInv    := 4
  sqrtRateUB := ExactRat.mkPos 1 2
  eta        := ExactRat.mkPos 1 64
  jbrM       := 16
  queries    := 266
  powBits    := 22

/-- Algebraic sumcheck/folding challenge-pair error `numVars * deg / 2^384` for 2-lane `GF(2^192)^2`. -/
@[expose] def gf192x2AlgebraicRbrErr (numVars deg : Nat) : ExactRat :=
  ⟨numVars * deg, Nat.pow 2 384, Nat.pow_pos (by decide)⟩

/-- **2-Lane `GF(2^192)^2` `Qrom128` Clearance (`aurora_gf192x2_qrom128_retires_gf320`):**
Proves that the 2-lane `GF(2^192)^2` (`384`-bit, `12 CLMUL`) challenge pair delivers `> 370` bits
of algebraic challenge RBR (`377b` at `28` vars, deg `3`), clears `≥ 265` bits Grover-corrected
Johnson RBR at `q = 266, powBits = 22`, and clears `≥ 128` bits `[CDHZ25]` QROM at `Q = 2^64` with
384-bit `Digest48` — retiring 40-byte `GF(2^320)` (`Ext5`). -/
theorem aurora_gf192x2_qrom128_retires_gf320 :
    370 < secBits (gf192x2AlgebraicRbrErr 28 3) ∧
    265 ≤ secBits (whirTotalErrQrom auroraGf192x2Qrom128) ∧
    128 ≤ secBits (cdhz25QromTotalErr 384 64 (whirTotalErrQrom auroraGf192x2Qrom128)) := by
  have hAlg : 371 ≤ secBits (gf192x2AlgebraicRbrErr 28 3) :=
    (pos_le_secBits_iff _ 371 (by decide) (by decide)).mpr (by decide)
  have hRbr : 265 ≤ secBits (whirTotalErrQrom auroraGf192x2Qrom128) :=
    (pos_le_secBits_iff _ 265 (by decide) (by decide)).mpr (by decide)
  exact ⟨hAlg, hRbr, (digest384_qrom_q64_clears_128b _ hRbr).1⟩

/-- `GentleWHIR` (`m0 = 1, k = 4, d = 3`) profile parameters pairing schedule `(m0, kStep, dStep)`
with its `[DKT26]` Johnson WHIR query schedule. -/
structure GentleWhirParams where
  m0    : Nat
  kStep : Nat
  dStep : Nat
  whir  : WhirParams
  deriving Repr

/-- Canonical `GentleWHIR` (`m0 = 1, k = 4, d = 3`) profile over `GF(2^192)` (`rate = 1/16`,
`q = 60` queries, `22b` PoW = `11b` Grover half-credit). -/
@[expose] def gentleWhirM1K4D3Gf192 : GentleWhirParams where
  m0    := 1
  kStep := 4
  dStep := 3
  whir  :=
    { fieldBits  := 192
      codeLogN   := 20
      rateInv    := 16
      sqrtRateUB := ExactRat.mkPos 1 4
      eta        := ExactRat.mkPos 1 200
      jbrM       := 25
      queries    := 60
      powBits    := 22 }

/-- **`GentleWHIR` (`m0 = 1, k = 4, d = 3`) Security Clearance (`gentleWhir_m1_k4_d3_clears_128b`):**
Proves `m0 = 1, kStep = 4, dStep = 3` clears `≥ 128` bits RBR both classically and under Grover
half-credit (`powBits / 2 = 11`). -/
theorem gentleWhir_m1_k4_d3_clears_128b :
    gentleWhirM1K4D3Gf192.m0 = 1 ∧
    gentleWhirM1K4D3Gf192.kStep = 4 ∧
    gentleWhirM1K4D3Gf192.dStep = 3 ∧
    128 ≤ secBits (whirTotalErr gentleWhirM1K4D3Gf192.whir) ∧
    128 ≤ secBits (whirTotalErrQrom gentleWhirM1K4D3Gf192.whir) := by
  decide

/-- Lattice `Akita + Whiteout` extension-challenge folding profile parameters (`ext256` / `ext512`,
`κ ≥ 2` Module-SIS rank). -/
structure AkitaWhiteoutParams where
  challengeBits : Nat
  numVars       : Nat
  maxDegree     : Nat
  rankKappa     : Nat
  ringDimD      : Nat
  deriving DecidableEq, Repr

/-- Algebraic sumcheck/folding error `numVars * maxDegree / 2^{challengeBits}` for `Akita + Whiteout`. -/
@[expose] def akitaWhiteoutAlgebraicErr (p : AkitaWhiteoutParams) : ExactRat :=
  ⟨p.numVars * p.maxDegree, Nat.pow 2 p.challengeBits, Nat.pow_pos (by decide)⟩

/-- `Akita + Whiteout` `ext256` `Everyday80` profile (`256`-bit extension challenge, `28` vars, `κ = 4`). -/
@[expose] def akitaWhiteoutExt256Everyday80 : AkitaWhiteoutParams where
  challengeBits := 256
  numVars       := 28
  maxDegree     := 4
  rankKappa     := 4
  ringDimD      := 256

/-- `Akita + Whiteout` `ext512` `Standard128` profile (`512`-bit extension challenge, `34` vars, `κ = 6`,
`d * κ = 1536 ≥ 1336` Micciancio–Regev `Standard128` floor). -/
@[expose] def akitaWhiteoutExt512Standard128 : AkitaWhiteoutParams where
  challengeBits := 512
  numVars       := 34
  maxDegree     := 4
  rankKappa     := 6
  ringDimD      := 256

set_option maxRecDepth 2048 in
/-- **`Akita + Whiteout` `ext256` (`Everyday80`) & `ext512` (`Standard128`) Clearance (`akitaWhiteout_ext256_ext512_sound_bits`):**
Proves `ext256` clears `≥ 160b` RBR and `≥ 80b` ROM (`Q_RO = 2^64`), and `ext512` clears
`≥ 265b` RBR, `≥ 128b` ROM (`Q_RO = 2^64`), and `d * κ ≥ 1336` for `Standard128`. -/
theorem akitaWhiteout_ext256_ext512_sound_bits :
    160 ≤ secBits (akitaWhiteoutAlgebraicErr akitaWhiteoutExt256Everyday80) ∧
    80 ≤ secBits (romErr (akitaWhiteoutAlgebraicErr akitaWhiteoutExt256Everyday80) 64) ∧
    265 ≤ secBits (akitaWhiteoutAlgebraicErr akitaWhiteoutExt512Standard128) ∧
    128 ≤ secBits (romErr (akitaWhiteoutAlgebraicErr akitaWhiteoutExt512Standard128) 64) ∧
    1336 ≤ akitaWhiteoutExt512Standard128.ringDimD * akitaWhiteoutExt512Standard128.rankKappa := by
  refine ⟨(pos_le_secBits_iff _ 160 (by decide) (by decide)).mpr (by decide),
          (pos_le_secBits_iff _ 80 (by decide) (by decide)).mpr (by decide),
          (pos_le_secBits_iff _ 265 (by decide) (by decide)).mpr (by decide),
          (pos_le_secBits_iff _ 128 (by decide) (by decide)).mpr (by decide),
          by decide⟩

/-- `ChaiFan` (`ePrint 2026/858`) per-query factor `1 - δ/2` at admissible distance
`δ = (1 - 1/rateInv) · (1 - 1/slackDen)`. -/
@[expose] def chaiFanQueryFactor (rateInv slackDen : Nat)
    (hRate : 1 < rateInv) (hSlack : 1 < slackDen) : ExactRat :=
  let num := 2 * rateInv * slackDen - (rateInv - 1) * (slackDen - 1)
  let den := 2 * rateInv * slackDen
  ⟨num, den, Nat.mul_pos (Nat.mul_pos (by decide) (Nat.lt_trans Nat.zero_lt_one hRate))
                         (Nat.lt_trans Nat.zero_lt_one hSlack)⟩

/-- Universal domination lemma: for every rate `1 / rateInv` (`rateInv > 1`), every slack
`slackDen > 1`, and every query count `q ≥ 1`, Unique Decoding has strictly smaller per-query
error than `ChaiFan`, hence `secBits(ChaiFan^q) ≤ secBits(UDR^q)`. -/
theorem chaiFan_strictly_worse_than_udr_universal
    (rateInv slackDen queries : Nat)
    (hRate : 1 < rateInv) (hSlack : 1 < slackDen) (hq : 0 < queries) :
    (udrQueryFactor rateInv hRate).lt (chaiFanQueryFactor rateInv slackDen hRate hSlack) ∧
    secBits ((chaiFanQueryFactor rateInv slackDen hRate hSlack).pow queries) ≤
      secBits ((udrQueryFactor rateInv hRate).pow queries) := by
  have hFactor : (udrQueryFactor rateInv hRate).lt (chaiFanQueryFactor rateInv slackDen hRate hSlack) := by
    unfold ExactRat.lt udrQueryFactor chaiFanQueryFactor
    simp only []
    have h1 : (rateInv - 1) * (slackDen - 1) < (rateInv - 1) * slackDen :=
      Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one hSlack) Nat.zero_lt_one)
        (Nat.sub_pos_of_lt hRate)
    have hadd : (rateInv + 1) + (rateInv - 1) = 2 * rateInv := by
      have hge1 : 1 ≤ rateInv := Nat.le_of_lt hRate
      calc (rateInv + 1) + (rateInv - 1)
          = rateInv + (1 + (rateInv - 1)) := Nat.add_assoc _ _ _
        _ = rateInv + ((rateInv - 1) + 1) := by rw [Nat.add_comm 1 (rateInv - 1)]
        _ = rateInv + rateInv := by rw [Nat.sub_add_cancel hge1]
        _ = 2 * rateInv := by rw [Nat.two_mul]
    have hdiff : (rateInv + 1) * slackDen + (rateInv - 1) * slackDen = 2 * rateInv * slackDen := by
      rw [← Nat.add_mul, hadd]
    have hnum : (rateInv + 1) * slackDen < 2 * rateInv * slackDen - (rateInv - 1) * (slackDen - 1) := by
      apply Nat.lt_sub_of_add_lt
      rw [← hdiff]
      exact Nat.add_lt_add_left h1 _
    have hpos : 0 < 2 * rateInv := Nat.mul_pos (by decide) (Nat.lt_trans Nat.zero_lt_one hRate)
    have hmul := Nat.mul_lt_mul_of_pos_left hnum hpos
    have hl : (rateInv + 1) * (2 * rateInv * slackDen) = (2 * rateInv) * ((rateInv + 1) * slackDen) := by
      rw [Nat.mul_comm (rateInv + 1) (2 * rateInv * slackDen), Nat.mul_assoc,
          Nat.mul_comm slackDen (rateInv + 1), ← Nat.mul_assoc]
    have hr : (2 * rateInv * slackDen - (rateInv - 1) * (slackDen - 1)) * (2 * rateInv) =
              (2 * rateInv) * (2 * rateInv * slackDen - (rateInv - 1) * (slackDen - 1)) :=
      Nat.mul_comm _ _
    rw [hl, hr]
    exact hmul
  have hPow := ExactRat.pow_lt_pow hFactor queries hq
  exact ⟨hFactor, secBits_mono (ExactRat.le_of_lt hPow)⟩

/-- **`ChaiFan` Dominated by Unique Decoding (`chaifan_dominated_by_unique_decoding`):**
Proves across rates `ρ = 1/4` and `ρ = 1/2` that `ChaiFan` achieves `≤` security bits of Unique
Decoding at **every** query count `q ≥ 1` (requiring `≥` queries for every target), and concretely
witnesses strict inferiority at `128b` (`q = 309` at `ρ = 1/2`, `q = 189` at `ρ = 1/4` with
`δ = (1 - ρ)(1 - 2^{-8})`). -/
theorem chaifan_dominated_by_unique_decoding (queries : Nat) (hq : 0 < queries) :
    secBits ((chaiFanQueryFactor 4 256 (by decide) (by decide)).pow queries) ≤
      secBits ((udrQueryFactor 4 (by decide)).pow queries) ∧
    secBits ((chaiFanQueryFactor 2 256 (by decide) (by decide)).pow queries) ≤
      secBits ((udrQueryFactor 2 (by decide)).pow queries) ∧
    (128 ≤ secBits ((udrQueryFactor 2 (by decide)).pow 309) ∧
      secBits ((chaiFanQueryFactor 2 256 (by decide) (by decide)).pow 309) < 128) ∧
    (128 ≤ secBits ((udrQueryFactor 4 (by decide)).pow 189) ∧
      secBits ((chaiFanQueryFactor 4 256 (by decide) (by decide)).pow 189) < 128) := by
  refine ⟨(chaiFan_strictly_worse_than_udr_universal 4 256 queries (by decide) (by decide) hq).2,
          (chaiFan_strictly_worse_than_udr_universal 2 256 queries (by decide) (by decide) hq).2,
          ⟨by decide, by decide⟩,
          ⟨by decide, by decide⟩⟩

/-! ## 8. Theorem-Backed Catalog & Pure Constructive JSON Export (`catalogToJsonString`) -/

/-- One verified security profile row exported into `build/auroradoc/lean_env.json`. -/
structure ProfileRow where
  id          : String
  scheme      : String
  field       : String
  codeLogN    : Nat
  rateInv     : Nat
  queries     : Nat
  powBits     : Nat
  digestBits  : Nat
  qromLogQ    : Nat
  rbrBits     : Nat
  romBits     : Nat
  qromBits    : Nat
  theoremName : String
  verdict     : String
  deriving DecidableEq, Repr, Inhabited

/-- Conservative BCS schedule budget for these profiles. Allow two rounds per
binary level, a separate round per query even when sent together, and four
extra rounds for commitment, OOD sampling, batching and final opening.
A concrete transcript must fit the budget to use the advertised estimate. -/
@[expose] def ProfileRow.bcsRoundBudget (r : ProfileRow) : Nat :=
  2 * r.codeLogN + r.queries + 4

/-- Both side conditions of the 340 prefactor must hold to report QROM bits. -/
@[expose] def ProfileRow.guardQrom (r : ProfileRow) : ProfileRow :=
  if cdhz25RoundsAdmissible r.bcsRoundBudget && decide (24 ≤ r.qromLogQ) then r
  else { r with qromBits := 0 }

/-- Master list of 19 theorem-backed profile rows (all bit counts computed directly by `secBits`,
with Grover `⌊powBits / 2⌋` PoW half-credit enforced on every QROM entry). -/
@[expose] def verifiedCatalog : List ProfileRow :=
  let bf128Err     := baseFoldTotalErr binius64Gf128CeilingProfile
  let bf128Qrom    := baseFoldTotalErrQrom binius64Gf128CeilingProfile
  let bf192Err     := baseFoldTotalErr auroraGf192Everyday80
  let bf192Qrom    := baseFoldTotalErrQrom auroraGf192Everyday80
  let bf192JQrom   := baseFoldJohnsonTotalErrQrom auroraGf192Everyday80Johnson
  let bf256Err     := baseFoldTotalErr auroraGf256Classical128
  let bf256Qrom    := baseFoldTotalErrQrom auroraGf256Classical128
  let bf320Err     := baseFoldTotalErr auroraGf320Qrom128
  let bf320Qrom    := baseFoldTotalErrQrom auroraGf320Qrom128
  let gf192x2Err   := whirTotalErr auroraGf192x2Qrom128
  let gf192x2Qrom  := whirTotalErrQrom auroraGf192x2Qrom128
  let gw192Err     := whirTotalErr gentleWhirM1K4D3Gf192.whir
  let gw192Qrom    := whirTotalErrQrom gentleWhirM1K4D3Gf192.whir
  let ak256Err     := akitaWhiteoutAlgebraicErr akitaWhiteoutExt256Everyday80
  let ak512Err     := akitaWhiteoutAlgebraicErr akitaWhiteoutExt512Standard128
  let batch192     := singleCoinBatchErr 192 1024 32
  let w106Err      := whirTotalErr whirEvmJohnson106
  let w106Qrom     := whirTotalErrQrom whirEvmJohnson106
  let w128Err      := whirTotalErr whirEvmJohnson128
  let w128Qrom     := whirTotalErrQrom whirEvmJohnson128
  let lw192Err     := liftWhirTotalErr liftWhirM8Gf192
  let lw192Qrom    := liftWhirTotalErrQrom liftWhirM8Gf192
  let lw320Err     := liftWhirTotalErr liftWhirM8Gf320Qrom
  let lw320Qrom    := liftWhirTotalErrQrom liftWhirM8Gf320Qrom
  let cfHalfErr    := (chaiFanQueryFactor 2 256 (by decide) (by decide)).pow 309
  let k256Err      := cdhz25QromTotalErr 256 64 bf320Qrom
  let d384Err      := cdhz25QromTotalErr 384 64 bf320Qrom
  let rows : List ProfileRow := [
    { id          := "binius64_gf128_udr_ceiling"
      scheme      := "Binary BaseFold UDR ([DP24]/[CWYZ26])"
      field       := "GF(2^128)"
      codeLogN    := 28
      rateInv     := 4
      queries     := 200
      powBits     := 0
      digestBits  := 256
      qromLogQ    := 64
      rbrBits     := secBits bf128Err
      romBits     := secBits (romErr bf128Err 30)
      qromBits    := secBits (cdhz25QromTotalErr 256 64 bf128Qrom)
      theoremName := "Aurora.Proof.Soundcalc.binius64_gf128_udr_capped_at_100b"
      verdict     := "REJECTED_FOLD_CEILING" }
  , { id          := "aurora_basefold_gf192_everyday80"
      scheme      := "Binary BaseFold UDR ([CWYZ26], Grover pow/2)"
      field       := "GF(2^192) Ext3"
      codeLogN    := 23
      rateInv     := 4
      queries     := 237
      powBits     := 20
      digestBits  := 256
      qromLogQ    := 40
      rbrBits     := secBits bf192Qrom
      romBits     := secBits (romErr bf192Err 64)
      qromBits    := secBits (cdhz25QromTotalErr 256 40 bf192Qrom)
      theoremName := "Aurora.Proof.Soundcalc.aurora_gf192_clears_everyday80"
      verdict     := "PASS_EVERYDAY80" }
  , { id          := "aurora_basefold_gf192_everyday80_johnson"
      scheme      := "Binary BaseFold Johnson ([DKT26]/[CWYZ26], Grover pow/2)"
      field       := "GF(2^192) Ext3"
      codeLogN    := 23
      rateInv     := 4
      queries     := 168
      powBits     := 20
      digestBits  := 256
      qromLogQ    := 40
      rbrBits     := secBits bf192JQrom
      romBits     := secBits (romErr bf192JQrom 64)
      qromBits    := secBits (cdhz25QromTotalErr 256 40 bf192JQrom)
      theoremName := "Aurora.Proof.Soundcalc.aurora_gf192_clears_everyday80"
      verdict     := "PASS_EVERYDAY80_JOHNSON" }
  , { id          := "aurora_gf192x2_qrom128_johnson"
      scheme      := "2-Lane GF(2^192)^2 Johnson QROM128 (12 CLMUL, Grover pow/2)"
      field       := "GF(2^192)^2 (384b Pair)"
      codeLogN    := 20
      rateInv     := 4
      queries     := 266
      powBits     := 22
      digestBits  := 384
      qromLogQ    := 64
      rbrBits     := secBits gf192x2Qrom
      romBits     := secBits (romErr gf192x2Err 64)
      qromBits    := secBits (cdhz25QromTotalErr 384 64 gf192x2Qrom)
      theoremName := "Aurora.Proof.Soundcalc.aurora_gf192x2_qrom128_retires_gf320"
      verdict     := "PASS_QROM128_GF192X2" }
  , { id          := "aurora_gf256_artin_schreier_classical128"
      scheme      := "Artin-Schreier GF(2^256) BaseFold UDR (0-Const-CLMUL)"
      field       := "GF(2^256) Artin-Schreier"
      codeLogN    := 28
      rateInv     := 4
      queries     := 264
      powBits     := 20
      digestBits  := 256
      qromLogQ    := 40
      rbrBits     := secBits bf256Err
      romBits     := secBits (romErr bf256Err 64)
      qromBits    := secBits (cdhz25QromTotalErr 256 40 bf256Qrom)
      theoremName := "Aurora.Proof.Soundcalc.aurora_gf256_clears_classical128"
      verdict     := "PASS_CLASSICAL128" }
  , { id          := "aurora_basefold_gf320_qrom128"
      scheme      := "Binary BaseFold UDR ([CWYZ26], Grover pow/2, legacy Ext5)"
      field       := "GF(2^320) Ext5"
      codeLogN    := 28
      rateInv     := 4
      queries     := 384
      powBits     := 20
      digestBits  := 384
      qromLogQ    := 64
      rbrBits     := secBits bf320Qrom
      romBits     := secBits (romErr bf320Err 64)
      qromBits    := secBits d384Err
      theoremName := "Aurora.Proof.Soundcalc.aurora_gf320_clears_qrom128"
      verdict     := "PASS_QROM128" }
  , { id          := "gentlewhir_m1_k4_d3_gf192"
      scheme      := "GentleWHIR (m0=1, k=4, d=3, [DKT26], Grover pow/2)"
      field       := "GF(2^192) Ext3"
      codeLogN    := 20
      rateInv     := 16
      queries     := 60
      powBits     := 22
      digestBits  := 256
      qromLogQ    := 40
      rbrBits     := secBits gw192Qrom
      romBits     := secBits (romErr gw192Err 30)
      qromBits    := secBits (cdhz25QromTotalErr 256 40 gw192Qrom)
      theoremName := "Aurora.Proof.Soundcalc.gentleWhir_m1_k4_d3_clears_128b"
      verdict     := "PASS_GENTLEWHIR128" }
  , { id          := "akita_whiteout_ext256_everyday80"
      scheme      := "Akita + Whiteout Module-SIS (kappa=4, ext256)"
      field       := "Ext256 (Module-SIS)"
      codeLogN    := 28
      rateInv     := 2
      queries     := 0
      powBits     := 0
      digestBits  := 256
      qromLogQ    := 40
      rbrBits     := secBits ak256Err
      romBits     := secBits (romErr ak256Err 64)
      qromBits    := 0
      theoremName := "Aurora.Proof.Soundcalc.akitaWhiteout_ext256_ext512_sound_bits"
      verdict     := "PASS_AKITA_EVERYDAY80" }
  , { id          := "akita_whiteout_ext512_standard128"
      scheme      := "Akita + Whiteout Module-SIS (kappa=6, d*k=1536, ext512)"
      field       := "Ext512 (Module-SIS)"
      codeLogN    := 34
      rateInv     := 2
      queries     := 0
      powBits     := 0
      digestBits  := 384
      qromLogQ    := 64
      rbrBits     := secBits ak512Err
      romBits     := secBits (romErr ak512Err 64)
      qromBits    := 0
      theoremName := "Aurora.Proof.Soundcalc.akitaWhiteout_ext256_ext512_sound_bits"
      verdict     := "PASS_AKITA_STANDARD128" }
  , { id          := "narrow_gf192_single_coin_1024"
      scheme      := "Single-Coin Powers Claim Batch (K=1024)"
      field       := "GF(2^192) Ext3"
      codeLogN    := 32
      rateInv     := 4
      queries     := 0
      powBits     := 0
      digestBits  := 256
      qromLogQ    := 64
      rbrBits     := secBits batch192
      romBits     := secBits (romErr batch192 64)
      qromBits    := secBits (cdhz25QromTotalErr 256 64 batch192)
      theoremName := "Aurora.Proof.Soundcalc.narrow_field_single_coin_batch_floor"
      verdict     := "REJECTED_BATCH_FLOOR" }
  , { id          := "whir_evm_johnson106_seal"
      scheme      := "WHIR [DKT26] Linear-n Johnson (SEAL Parity)"
      field       := "GF(2^192) Ext3"
      codeLogN    := 20
      rateInv     := 16
      queries     := 43
      powBits     := 22
      digestBits  := 256
      qromLogQ    := 40
      rbrBits     := secBits w106Err
      romBits     := secBits (romErr w106Err 30)
      qromBits    := secBits (cdhz25QromTotalErr 256 40 w106Qrom)
      theoremName := "Aurora.Proof.Soundcalc.whir_evm_johnson106_clears_106b"
      verdict     := "PASS_SEAL106" }
  , { id          := "whir_evm_johnson128"
      scheme      := "WHIR [DKT26] Linear-n Johnson"
      field       := "GF(2^192) Ext3"
      codeLogN    := 20
      rateInv     := 16
      queries     := 54
      powBits     := 22
      digestBits  := 256
      qromLogQ    := 40
      rbrBits     := secBits w128Err
      romBits     := secBits (romErr w128Err 30)
      qromBits    := secBits (cdhz25QromTotalErr 256 40 w128Qrom)
      theoremName := "Aurora.Proof.Soundcalc.whir_evm_johnson128_clears_128b"
      verdict     := "PASS_JOHNSON128" }
  , { id          := "liftwhir_m8_gf192_johnson128"
      scheme      := "LiftWHIR (m=8, UDR, conditional A.9)"
      field       := "GF(2^192) Ext3"
      codeLogN    := 19
      rateInv     := 4
      queries     := liftWhirM8Gf192.queries
      powBits     := 20
      digestBits  := 256
      qromLogQ    := 40
      rbrBits     := secBits lw192Err
      romBits     := secBits (romErr lw192Err 30)
      qromBits    := secBits (cdhz25QromTotalErr 256 40 lw192Qrom)
      theoremName := "Aurora.Proof.Soundcalc.liftWhir_m8_johnson_sound_bits"
      verdict     := "PASS_LIFTWHIR128" }
  , { id          := "liftwhir_m8_gf320_qrom128"
      scheme      := "LiftWHIR (m=8, UDR, conditional A.9, Grover pow/2)"
      field       := "GF(2^320) Ext5"
      codeLogN    := 19
      rateInv     := 4
      queries     := liftWhirM8Gf320Qrom.queries
      powBits     := 22
      digestBits  := 384
      qromLogQ    := 64
      rbrBits     := secBits lw320Qrom
      romBits     := secBits (romErr lw320Err 64)
      qromBits    := secBits (cdhz25QromTotalErr 384 64 lw320Qrom)
      theoremName := "Aurora.Proof.Soundcalc.liftWhir_m8_johnson_sound_bits"
      verdict     := "PASS_LIFTWHIR_QROM128" }
  , { id          := "chaifan_rate_half_dominated"
      scheme      := "ChaiFan (2026/858) vs Unique Decoding"
      field       := "Rate 1/2 Query Term"
      codeLogN    := 20
      rateInv     := 2
      queries     := 309
      powBits     := 0
      digestBits  := 256
      qromLogQ    := 64
      rbrBits     := secBits cfHalfErr
      romBits     := secBits (romErr cfHalfErr 30)
      qromBits    := 0
      theoremName := "Aurora.Proof.Soundcalc.chaifan_dominated_by_unique_decoding"
      verdict     := "REJECTED_DOMINATED_BY_UDR" }
  , { id          := "keccak256_qrom_q64_cliff"
      scheme      := "Salted-Merkle QROM ([CDHZ25], 256b Digest)"
      field       := "GF(2^320) Ext5"
      codeLogN    := 28
      rateInv     := 4
      queries     := 384
      powBits     := 20
      digestBits  := 256
      qromLogQ    := 64
      rbrBits     := secBits bf320Qrom
      romBits     := secBits (romErr bf320Err 64)
      qromBits    := secBits k256Err
      theoremName := "Aurora.Proof.Soundcalc.keccak256_qrom_q64_cliff_le_51b"
      verdict     := "REJECTED_QROM_CLIFF" }
  , { id          := "digest384_qrom_q64_safe"
      scheme      := "Salted-Merkle QROM ([CDHZ25], Digest48, Grover pow/2)"
      field       := "GF(2^320) Ext5"
      codeLogN    := 28
      rateInv     := 4
      queries     := 384
      powBits     := 20
      digestBits  := 384
      qromLogQ    := 64
      rbrBits     := secBits bf320Qrom
      romBits     := secBits (romErr bf320Err 64)
      qromBits    := secBits d384Err
      theoremName := "Aurora.Proof.Soundcalc.digest384_qrom_q64_clears_128b"
      verdict     := "PASS_QROM128" }
  , { id          := "dktz26_binius64_v27_beyond_johnson"
      scheme      := "Binary-Additive Beyond-Johnson ([DKTZ26])"
      field       := "GF(2^128) V_27"
      codeLogN    := 27
      rateInv     := 4
      queries     := 0
      powBits     := 0
      digestBits  := 256
      qromLogQ    := 64
      rbrBits     := secBits dktz26Binius64V27Witness.exceptionalProb
      romBits     := 0
      qromBits    := 0
      theoremName := "Aurora.Proof.Soundcalc.binary_additive_beyond_johnson_unsound_witness"
      verdict     := "REJECTED_BEYOND_JOHNSON" }
  , { id          := "dktz26_sparse_v22_beyond_johnson"
      scheme      := "Binary-Additive Beyond-Johnson ([DKTZ26])"
      field       := "GF(2^192) Sparse V_22"
      codeLogN    := 22
      rateInv     := 2
      queries     := 0
      powBits     := 0
      digestBits  := 256
      qromLogQ    := 64
      rbrBits     := secBits dktz26SparseV22Witness.exceptionalProb
      romBits     := 0
      qromBits    := 0
      theoremName := "Aurora.Proof.Soundcalc.binary_additive_beyond_johnson_unsound_witness"
      verdict     := "REJECTED_BEYOND_JOHNSON" }
  ]
  rows.map ProfileRow.guardQrom

/-- The entire catalog fits the BCS accounting limits, including rejected rows. -/
theorem verifiedCatalog_bcs_rounds_under_512 :
    verifiedCatalog.all (fun r => cdhz25RoundsAdmissible r.bcsRoundBudget &&
      decide (24 ≤ r.qromLogQ)) = true ∧
    cdhz25RoundsAdmissible 511 = true ∧ cdhz25RoundsAdmissible 512 = false := by
  decide

/-- Every transcript fitting its row's schedule has the claimed integer margin. -/
theorem verifiedCatalog_bcs_prefactor (r : ProfileRow) (mem : r ∈ verifiedCatalog) :
    ∀ k ≤ r.bcsRoundBudget, 33 * 320 * (2 ^ r.qromLogQ + k) ^ 2 ≤
      32 * 340 * (2 ^ r.qromLogQ) ^ 2 := by
  intro k within
  have row := List.all_eq_true.mp verifiedCatalog_bcs_rounds_under_512.1 r mem
  obtain ⟨rounds, queries⟩ := Bool.and_eq_true_iff.mp row
  have budget : r.bcsRoundBudget < 512 := of_decide_eq_true rounds
  have logQ : 24 ≤ r.qromLogQ := of_decide_eq_true queries
  exact cdhz25_prefactor_bound _ _ (decide_eq_true (Nat.lt_of_le_of_lt within budget))
    (Nat.pow_le_pow_right (by decide) logQ)

set_option maxRecDepth 2048 in
/-- Rewinding Module-SIS extraction has no straight-line Merkle BCS estimate.
Check presence and classical ROM bits for both rows as well as zero QROM credit. -/
theorem akita_rewinding_catalog_zero_straightline_qrom :
    ((verifiedCatalog.filter (fun r => decide (r.id = "akita_whiteout_ext256_everyday80") ||
      decide (r.id = "akita_whiteout_ext512_standard128"))).map
        (fun r => (r.id, r.romBits, r.qromBits))) =
      [("akita_whiteout_ext256_everyday80", 185, 0),
       ("akita_whiteout_ext512_standard128", 440, 0)] := by
  rfl

@[expose] def jsonQuote (s : String) : String :=
  "\"" ++ s ++ "\""

@[expose] def jsonArray (items : List String) : String :=
  "[" ++ String.intercalate "," items ++ "]"

@[expose] def jsonObj (fields : List (String × String)) : String :=
  let pairs := fields.map fun (k, v) => jsonQuote k ++ ":" ++ v
  "{" ++ String.intercalate "," pairs ++ "}"

/-- Serialize one `ProfileRow` to JSON. -/
@[expose] def ProfileRow.toJsonString (r : ProfileRow) : String :=
  jsonObj [ ("id", jsonQuote r.id)
          , ("scheme", jsonQuote r.scheme)
          , ("field", jsonQuote r.field)
          , ("codeLogN", toString r.codeLogN)
          , ("rateInv", toString r.rateInv)
          , ("queries", toString r.queries)
          , ("powBits", toString r.powBits)
          , ("digestBits", toString r.digestBits)
          , ("qromLogQ", toString r.qromLogQ)
          , ("bcsRoundBudget", toString r.bcsRoundBudget)
          , ("rbrBits", toString r.rbrBits)
          , ("romBits", toString r.romBits)
          , ("qromBits", toString r.qromBits)
          , ("theoremName", jsonQuote r.theoremName)
          , ("verdict", jsonQuote r.verdict) ]

/-- Keep the partial tree budget separate from full protocol rows. -/
@[expose] def udrTreeM8Json : String :=
  let row := fun fieldBits queries credit => jsonObj
    [("fieldBits", toString fieldBits), ("queries", toString queries),
     ("grindCredit", toString credit), ("bits", toString (secBits (udrTreeM8Err fieldBits queries credit)))]
  jsonObj [("n", toString udrTreeM8.n), ("k", toString udrTreeM8.k),
    ("agreement", toString udrTreeM8.agreement), ("pairExBound", toString udrTreeM8.pairExBound),
    ("mcaAndQueries", jsonArray [row 192 160 20, row 320 375 11])]

/-- Serialize all verified `Soundcalc` profile rows to JSON for `DocExtractMain` and `auroradoc`. -/
@[expose] def catalogToJsonString : String :=
  jsonObj [ ("profiles", jsonArray (verifiedCatalog.map ProfileRow.toJsonString))
          , ("udrTreeM8", udrTreeM8Json)
          , ("allowedRegimes", jsonArray [jsonQuote "uniqueDecoding", jsonQuote "provenJohnsonDkt26"]) ]

/-- Sanity theorem: `verifiedCatalog` is nonempty and every row has a nonempty `theoremName`. -/
theorem verifiedCatalog_all_named :
    verifiedCatalog.length = 19 ∧
    verifiedCatalog.all (fun r => !r.theoremName.isEmpty) = true := by
  decide

end Aurora.Proof.Soundcalc

end
