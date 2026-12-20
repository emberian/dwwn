module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.Soundcalc

/-!
# `Aurora.Prelude.Basic` — Canonical Zero-Mathlib Shared Algebraic, Cryptographic, & Operational Bedrock

Single canonical source of truth eliminating duplicate struct twins across the Aurora repository
(`0` Mathlib, `0` `Lean.*` imports, `0 Classical.choice` in `Type` definitions, `0 sorry`):

1. **Constructive Commutative Ring Model (`CommRingModel`) & Derived Ring Algebra**:
   - `CommRingModel (R : Type u)` plus derived subtraction `ringSub`, additive negation
     distribution `ringNeg_add_distrib`, multiplicative negation `ringMul_neg_right` /
     `ringMul_neg_left`, self-cancellation `ringSub_self`, and Boolean multilinear basis helpers
     (`ofBool`, `ofBoolVec`, `eq1`, `eq1_ofBool`, `eq1_sum_bool`).
2. **Unified Exact Nonnegative Rationals (`ExactRat` / `RatBound`)**:
   - Re-exports `Aurora.Proof.Soundcalc.ExactRat` directly as `ExactRat` and `RatBound`, plus
     order reflexivity, transitivity, zero-lower-bound, and additive monotonicity lemmas.
3. **Full-Width Cryptographic Carriers (`Hash256` & QROM-Grade `Digest384`) + Merkle Binding**:
   - `Hash256` (`4 × UInt64`, 256-bit) with `MerkleStep256`, `computeMerkleRoot256`,
     `verifyMerklePath256`, `Hash256Collision`, and constructive `verifyMerklePath256_binding`;
   - `Digest384` (`6 × UInt64`, 384-bit / 48-byte carrier clearing `[CDHZ25]` $Q = 2^{64}$ QROM)
     with `MerkleStep384`, `computeMerkleRoot384`, `verifyMerklePath384`, `Digest384Collision`,
     and constructive `verifyMerklePath384_binding`.
4. **Canonical Operational Observation & Outcome Carriers (`StepObs`, `StepOutcome`, `MachineStepObs`, `MachineStepOutcome`)**:
   - Single-source `MemAccess`, `StepObs`, `TrapReason`, polymorphic `StepOutcome (α State : Type)`,
     and architectural machine-table `MachineStepObs (Addr : Type)` / `MachineStepOutcome (State EnvReq : Type)`.
5. **Master Frame-Invariance Abstraction (`MonotoneRecordedProjection`)**:
   - Reusable recorded-read projection with frame invariance (`recordedProjection_frame_invariant`)
     shared across `PresSquares`, `Soonvar`, `BlenderGrove`, and `ClairvoyantBook`.
-/

public section

namespace Aurora.Prelude

universe u

/-! ## 1. Constructive Commutative Ring Model (`CommRingModel`) & Derived Ring Lemmas -/

/-- Constructive commutative ring dictionary (`0` Mathlib, `0 Classical.choice`). -/
structure CommRingModel (R : Type u) where
  zero          : R
  one           : R
  add           : R → R → R
  mul           : R → R → R
  neg           : R → R
  add_assoc     : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm      : ∀ a b : R, add a b = add b a
  zero_add      : ∀ a : R, add zero a = a
  add_zero      : ∀ a : R, add a zero = a
  add_left_neg  : ∀ a : R, add (neg a) a = zero
  mul_assoc     : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm      : ∀ a b : R, mul a b = mul b a
  one_mul       : ∀ a : R, mul one a = a
  mul_one       : ∀ a : R, mul a one = a
  zero_mul      : ∀ a : R, mul zero a = zero
  mul_zero      : ∀ a : R, mul a zero = zero
  left_distrib  : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : R, mul (add a b) c = add (mul a c) (mul b c)

namespace CommRingModel

variable {R : Type u} (C : CommRingModel R)

/-- Derived ring subtraction `a - b := a + (-b)`. -/
@[expose] def ringSub (a b : R) : R :=
  C.add a (C.neg b)

theorem add_right_neg (a : R) : C.add a (C.neg a) = C.zero := by
  rw [C.add_comm, C.add_left_neg]

theorem neg_zero : C.neg C.zero = C.zero := by
  have h := C.add_left_neg C.zero
  rwa [C.add_zero] at h

theorem neg_unique {x y : R} (h : C.add x y = C.zero) : x = C.neg y := by
  calc x = C.add x C.zero := (C.add_zero x).symm
       _ = C.add x (C.add y (C.neg y)) := by rw [C.add_right_neg]
       _ = C.add (C.add x y) (C.neg y) := (C.add_assoc x y (C.neg y)).symm
       _ = C.add C.zero (C.neg y) := by rw [h]
       _ = C.neg y := C.zero_add (C.neg y)

theorem neg_neg (a : R) : C.neg (C.neg a) = a :=
  (C.neg_unique (C.add_right_neg a)).symm

theorem add_four_interchange (a₁ a₂ b₁ b₂ : R) :
    C.add (C.add a₁ b₁) (C.add a₂ b₂) = C.add (C.add a₁ a₂) (C.add b₁ b₂) := by
  rw [C.add_assoc a₁ b₁ (C.add a₂ b₂),
      ← C.add_assoc b₁ a₂ b₂,
      C.add_comm b₁ a₂,
      C.add_assoc a₂ b₁ b₂,
      ← C.add_assoc a₁ a₂ (C.add b₁ b₂)]

theorem mul_four_interchange (a b c d : R) :
    C.mul (C.mul a b) (C.mul c d) = C.mul (C.mul a c) (C.mul b d) := by
  rw [C.mul_assoc a b (C.mul c d),
      ← C.mul_assoc b c d,
      C.mul_comm b c,
      C.mul_assoc c b d,
      ← C.mul_assoc a c (C.mul b d)]

/-- Negation distributes over ring addition: `-(a + b) = (-a) + (-b)`. -/
theorem ringNeg_add_distrib (a b : R) :
    C.neg (C.add a b) = C.add (C.neg a) (C.neg b) := by
  symm
  apply C.neg_unique
  calc C.add (C.add (C.neg a) (C.neg b)) (C.add a b)
      = C.add (C.add (C.neg a) a) (C.add (C.neg b) b) :=
          C.add_four_interchange (C.neg a) a (C.neg b) b
    _ = C.add C.zero C.zero := by rw [C.add_left_neg, C.add_left_neg]
    _ = C.zero := C.zero_add C.zero

/-- Right-side negation pulls out of ring multiplication: `a * (-b) = -(a * b)`. -/
theorem ringMul_neg_right (a b : R) :
    C.mul a (C.neg b) = C.neg (C.mul a b) := by
  apply C.neg_unique
  rw [← C.left_distrib, C.add_left_neg, C.mul_zero]

/-- Left-side negation pulls out of ring multiplication: `(-a) * b = -(a * b)`. -/
theorem ringMul_neg_left (a b : R) :
    C.mul (C.neg a) b = C.neg (C.mul a b) := by
  rw [C.mul_comm, C.ringMul_neg_right, C.mul_comm]

/-- Self-subtraction cancels to zero: `a - a = 0`. -/
theorem ringSub_self (a : R) : C.ringSub a a = C.zero :=
  C.add_right_neg a

/-- Embed a Boolean bit `{false, true}` into `{0, 1} ⊆ R`. -/
@[expose] def ofBool (b : Bool) : R :=
  if b then C.one else C.zero

/-- Embed a Boolean vector `Fin n → Bool` into `Fin n → R`. -/
@[expose] def ofBoolVec {n : Nat} (x : Fin n → Bool) : Fin n → R :=
  fun t => C.ofBool (x t)

/-- 1-bit multilinear equality kernel `eq₁(r, b) := r` if `b = true`, else `1 - r`. -/
@[expose] def eq1 (r : R) (b : Bool) : R :=
  match b with
  | true  => r
  | false => C.add C.one (C.neg r)

theorem eq1_ofBool (x b : Bool) :
    C.eq1 (C.ofBool x) b = (if x = b then C.one else C.zero) := by
  cases x <;> cases b <;>
    simp only [eq1, ofBool, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      C.neg_zero, C.add_zero, C.add_right_neg]

/-- Partition-of-unity identity: `(1 - r) + r = 1` in every commutative ring `R`. -/
theorem eq1_sum_bool (r : R) :
    C.add (C.eq1 r false) (C.eq1 r true) = C.one := by
  dsimp only [eq1]
  rw [C.add_assoc, C.add_left_neg, C.add_zero]

/-- Sum 2 ring elements indexed by `α ∈ {false, true}`. -/
@[expose] def sumBool1 (g : Bool → R) : R :=
  C.add (g false) (g true)

/-- Sum 4 ring elements indexed by `(α, β) ∈ {false, true}²`. -/
@[expose] def sumBool2 (g : Bool → Bool → R) : R :=
  C.add (C.add (g false false) (g false true)) (C.add (g true false) (g true true))

theorem sumBool2_add (g₁ g₂ : Bool → Bool → R) :
    C.sumBool2 (fun α β => C.add (g₁ α β) (g₂ α β)) =
      C.add (C.sumBool2 g₁) (C.sumBool2 g₂) := by
  dsimp only [sumBool2]
  rw [C.add_four_interchange (g₁ false false) (g₁ false true) (g₂ false false) (g₂ false true),
      C.add_four_interchange (g₁ true false) (g₁ true true) (g₂ true false) (g₂ true true),
      C.add_four_interchange]

theorem mul_sumBool2 (c : R) (g : Bool → Bool → R) :
    C.mul c (C.sumBool2 g) = C.sumBool2 (fun α β => C.mul c (g α β)) := by
  dsimp only [sumBool2]
  rw [C.left_distrib, C.left_distrib, C.left_distrib]

end CommRingModel

/-- Top-level alias for `CommRingModel.ringSub`. -/
abbrev ringSub {R : Type u} (C : CommRingModel R) (a b : R) : R :=
  C.ringSub a b

/-- Top-level alias for `CommRingModel.ringNeg_add_distrib`. -/
theorem ringNeg_add_distrib {R : Type u} (C : CommRingModel R) (a b : R) :
    C.neg (C.add a b) = C.add (C.neg a) (C.neg b) :=
  C.ringNeg_add_distrib a b

/-- Top-level alias for `CommRingModel.ringMul_neg_right`. -/
theorem ringMul_neg_right {R : Type u} (C : CommRingModel R) (a b : R) :
    C.mul a (C.neg b) = C.neg (C.mul a b) :=
  C.ringMul_neg_right a b

/-- Top-level alias for `CommRingModel.ringSub_self`. -/
theorem ringSub_self {R : Type u} (C : CommRingModel R) (a : R) :
    ringSub C a a = C.zero :=
  C.ringSub_self a

/-! ## 2. Unified Exact Nonnegative Rationals (`ExactRat` / `RatBound`) -/

/-- Canonical exact nonnegative rational re-exported from `Aurora.Proof.Soundcalc.ExactRat`. -/
abbrev ExactRat := Aurora.Proof.Soundcalc.ExactRat

/-- Canonical nonnegative rational RBR/probability bound unified with `Aurora.Proof.Soundcalc.ExactRat`
(zero duplicate rational struct twins repo-wide). -/
abbrev RatBound := Aurora.Proof.Soundcalc.ExactRat

private theorem rat_mul_four_swap (p q r s : Nat) :
    (p * q) * (r * s) = (p * r) * (q * s) := by
  rw [Nat.mul_assoc p q (r * s), ← Nat.mul_assoc q r s, Nat.mul_comm q r,
      Nat.mul_assoc r q s, ← Nat.mul_assoc p r (q * s)]

theorem ratBound_le_refl (a : RatBound) : a.le a :=
  Nat.le_refl (a.num * a.den)

theorem ratBound_zero_le (a : RatBound) : Aurora.Proof.Soundcalc.ExactRat.zero.le a := by
  unfold Aurora.Proof.Soundcalc.ExactRat.le Aurora.Proof.Soundcalc.ExactRat.zero
  dsimp only
  rw [Nat.zero_mul]
  exact Nat.zero_le _

theorem ratBound_le_trans {a b c : RatBound} (hab : a.le b) (hbc : b.le c) : a.le c := by
  unfold Aurora.Proof.Soundcalc.ExactRat.le at hab hbc ⊢
  have h₁ : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den :=
    Nat.mul_le_mul_right c.den hab
  have h₂ : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den :=
    Nat.mul_le_mul_right a.den hbc
  have e₁ : (a.num * c.den) * b.den = (a.num * b.den) * c.den := by
    rw [Nat.mul_assoc a.num c.den b.den, Nat.mul_comm c.den b.den,
        ← Nat.mul_assoc a.num b.den c.den]
  have e₂ : (b.num * a.den) * c.den = (b.num * c.den) * a.den := by
    rw [Nat.mul_assoc b.num a.den c.den, Nat.mul_comm a.den c.den,
        ← Nat.mul_assoc b.num c.den a.den]
  have e₃ : (c.num * b.den) * a.den = (c.num * a.den) * b.den := by
    rw [Nat.mul_assoc c.num b.den a.den, Nat.mul_comm b.den a.den,
        ← Nat.mul_assoc c.num a.den b.den]
  have hChain : (a.num * c.den) * b.den ≤ (c.num * a.den) * b.den := by
    rw [e₁, ← e₃]
    exact Nat.le_trans h₁ (by rwa [e₂])
  exact Nat.le_of_mul_le_mul_right hChain b.denPos

theorem ratBound_add_le_add {a₁ b₁ a₂ b₂ : RatBound} (h₁ : a₁.le b₁) (h₂ : a₂.le b₂) :
    (a₁.add a₂).le (b₁.add b₂) := by
  unfold Aurora.Proof.Soundcalc.ExactRat.le at h₁ h₂ ⊢
  unfold Aurora.Proof.Soundcalc.ExactRat.add
  dsimp only
  have t₁ : (a₁.num * b₁.den) * (a₂.den * b₂.den) ≤ (b₁.num * a₁.den) * (a₂.den * b₂.den) :=
    Nat.mul_le_mul_right (a₂.den * b₂.den) h₁
  have t₂ : (a₂.num * b₂.den) * (a₁.den * b₁.den) ≤ (b₂.num * a₂.den) * (a₁.den * b₁.den) :=
    Nat.mul_le_mul_right (a₁.den * b₁.den) h₂
  have eL : (a₁.num * a₂.den + a₂.num * a₁.den) * (b₁.den * b₂.den) =
      (a₁.num * b₁.den) * (a₂.den * b₂.den) + (a₂.num * b₂.den) * (a₁.den * b₁.den) := by
    rw [Nat.right_distrib]
    congr 1
    · exact rat_mul_four_swap a₁.num a₂.den b₁.den b₂.den
    · rw [Nat.mul_comm b₁.den b₂.den, rat_mul_four_swap a₂.num a₁.den b₂.den b₁.den,
          Nat.mul_comm a₁.den b₁.den]
  have eR : (b₁.num * b₂.den + b₂.num * b₁.den) * (a₁.den * a₂.den) =
      (b₁.num * a₁.den) * (a₂.den * b₂.den) + (b₂.num * a₂.den) * (a₁.den * b₁.den) := by
    rw [Nat.right_distrib]
    congr 1
    · rw [Nat.mul_comm b₁.num b₂.den, rat_mul_four_swap b₂.den b₁.num a₁.den a₂.den,
          Nat.mul_comm b₂.den a₁.den, Nat.mul_comm b₁.num a₂.den]
      exact rat_mul_four_swap a₁.den b₂.den a₂.den b₁.num |>.trans
        (by rw [Nat.mul_comm a₁.den a₂.den, Nat.mul_comm b₂.den b₁.num,
                rat_mul_four_swap a₂.den a₁.den b₁.num b₂.den,
                Nat.mul_comm a₂.den b₁.num, Nat.mul_comm a₁.den b₂.den,
                rat_mul_four_swap b₁.num a₂.den b₂.den a₁.den,
                Nat.mul_comm b₁.num b₂.den]
            have hsw : (b₂.den * b₁.num) * (a₂.den * a₁.den) =
                       (b₁.num * a₁.den) * (a₂.den * b₂.den) := by
              rw [Nat.mul_comm b₂.den b₁.num, Nat.mul_comm a₂.den a₁.den,
                  rat_mul_four_swap b₁.num b₂.den a₁.den a₂.den, Nat.mul_comm b₂.den a₂.den]
            exact hsw)
    · rw [rat_mul_four_swap b₂.num b₁.den a₁.den a₂.den, Nat.mul_comm b₂.num a₁.den,
          Nat.mul_comm b₁.den a₂.den]
      have hsw : (a₁.den * b₂.num) * (a₂.den * b₁.den) =
                 (b₂.num * a₂.den) * (a₁.den * b₁.den) := by
        rw [Nat.mul_comm a₁.den b₂.num, rat_mul_four_swap b₂.num a₁.den a₂.den b₁.den]
      exact hsw
  rw [eL, eR]
  exact Nat.add_le_add t₁ t₂

/-- Closed witness establishing `RatBound.le` (`1/4 ≤ 1/2`). -/
theorem ratBound_le_witness :
    (Aurora.Proof.Soundcalc.ExactRat.mkPos 1 4).le (Aurora.Proof.Soundcalc.ExactRat.mkPos 1 2) := by
  decide

/-! ## 3. Full-Width Cryptographic Carriers (`Hash256` & `Digest384`) + Constructive Merkle Binding -/

/-- Unboxed 25-lane `Keccak-f[1600]` state (`a(x + 5*y)` stored as flat `UInt64` fields). -/
structure KState where
  a00 : UInt64
  a01 : UInt64
  a02 : UInt64
  a03 : UInt64
  a04 : UInt64
  a05 : UInt64
  a06 : UInt64
  a07 : UInt64
  a08 : UInt64
  a09 : UInt64
  a10 : UInt64
  a11 : UInt64
  a12 : UInt64
  a13 : UInt64
  a14 : UInt64
  a15 : UInt64
  a16 : UInt64
  a17 : UInt64
  a18 : UInt64
  a19 : UInt64
  a20 : UInt64
  a21 : UInt64
  a22 : UInt64
  a23 : UInt64
  a24 : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- All-zero 25-lane Keccak state. -/
@[inline, expose] def zeroKState : KState :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- 64-bit left rotation by `k` (`j = 64 - k`). -/
@[inline, expose] def rotl64 (x k j : UInt64) : UInt64 :=
  (x <<< k) ||| (x >>> j)

/-- Keccak $\theta$ step over unboxed 25-lane `KState`. -/
@[inline, expose] def thetaS (s : KState) : KState :=
  let c0 := s.a00 ^^^ s.a05 ^^^ s.a10 ^^^ s.a15 ^^^ s.a20
  let c1 := s.a01 ^^^ s.a06 ^^^ s.a11 ^^^ s.a16 ^^^ s.a21
  let c2 := s.a02 ^^^ s.a07 ^^^ s.a12 ^^^ s.a17 ^^^ s.a22
  let c3 := s.a03 ^^^ s.a08 ^^^ s.a13 ^^^ s.a18 ^^^ s.a23
  let c4 := s.a04 ^^^ s.a09 ^^^ s.a14 ^^^ s.a19 ^^^ s.a24
  let d0 := c4 ^^^ rotl64 c1 1 63
  let d1 := c0 ^^^ rotl64 c2 1 63
  let d2 := c1 ^^^ rotl64 c3 1 63
  let d3 := c2 ^^^ rotl64 c4 1 63
  let d4 := c3 ^^^ rotl64 c0 1 63
  ⟨s.a00 ^^^ d0, s.a01 ^^^ d1, s.a02 ^^^ d2, s.a03 ^^^ d3, s.a04 ^^^ d4,
   s.a05 ^^^ d0, s.a06 ^^^ d1, s.a07 ^^^ d2, s.a08 ^^^ d3, s.a09 ^^^ d4,
   s.a10 ^^^ d0, s.a11 ^^^ d1, s.a12 ^^^ d2, s.a13 ^^^ d3, s.a14 ^^^ d4,
   s.a15 ^^^ d0, s.a16 ^^^ d1, s.a17 ^^^ d2, s.a18 ^^^ d3, s.a19 ^^^ d4,
   s.a20 ^^^ d0, s.a21 ^^^ d1, s.a22 ^^^ d2, s.a23 ^^^ d3, s.a24 ^^^ d4⟩

/-- Fused Keccak $\pi \circ \rho$ step over unboxed 25-lane `KState`. -/
@[inline, expose] def rhoPiS (s : KState) : KState :=
  ⟨s.a00, rotl64 s.a06 44 20, rotl64 s.a12 43 21, rotl64 s.a18 21 43, rotl64 s.a24 14 50,
   rotl64 s.a03 28 36, rotl64 s.a09 20 44, rotl64 s.a10 3 61, rotl64 s.a16 45 19, rotl64 s.a22 61 3,
   rotl64 s.a01 1 63, rotl64 s.a07 6 58, rotl64 s.a13 25 39, rotl64 s.a19 8 56, rotl64 s.a20 18 46,
   rotl64 s.a04 27 37, rotl64 s.a05 36 28, rotl64 s.a11 10 54, rotl64 s.a17 15 49, rotl64 s.a23 56 8,
   rotl64 s.a02 62 2, rotl64 s.a08 55 9, rotl64 s.a14 39 25, rotl64 s.a15 41 23, rotl64 s.a21 2 62⟩

/-- Keccak $\chi$ non-linear row step over unboxed 25-lane `KState`. -/
@[inline, expose] def chiS (s : KState) : KState :=
  ⟨s.a00 ^^^ ((~~~s.a01) &&& s.a02),
   s.a01 ^^^ ((~~~s.a02) &&& s.a03),
   s.a02 ^^^ ((~~~s.a03) &&& s.a04),
   s.a03 ^^^ ((~~~s.a04) &&& s.a00),
   s.a04 ^^^ ((~~~s.a00) &&& s.a01),
   s.a05 ^^^ ((~~~s.a06) &&& s.a07),
   s.a06 ^^^ ((~~~s.a07) &&& s.a08),
   s.a07 ^^^ ((~~~s.a08) &&& s.a09),
   s.a08 ^^^ ((~~~s.a09) &&& s.a05),
   s.a09 ^^^ ((~~~s.a05) &&& s.a06),
   s.a10 ^^^ ((~~~s.a11) &&& s.a12),
   s.a11 ^^^ ((~~~s.a12) &&& s.a13),
   s.a12 ^^^ ((~~~s.a13) &&& s.a14),
   s.a13 ^^^ ((~~~s.a14) &&& s.a10),
   s.a14 ^^^ ((~~~s.a10) &&& s.a11),
   s.a15 ^^^ ((~~~s.a16) &&& s.a17),
   s.a16 ^^^ ((~~~s.a17) &&& s.a18),
   s.a17 ^^^ ((~~~s.a18) &&& s.a19),
   s.a18 ^^^ ((~~~s.a19) &&& s.a15),
   s.a19 ^^^ ((~~~s.a15) &&& s.a16),
   s.a20 ^^^ ((~~~s.a21) &&& s.a22),
   s.a21 ^^^ ((~~~s.a22) &&& s.a23),
   s.a22 ^^^ ((~~~s.a23) &&& s.a24),
   s.a23 ^^^ ((~~~s.a24) &&& s.a20),
   s.a24 ^^^ ((~~~s.a20) &&& s.a21)⟩

/-- Keccak $\iota$ round-constant XOR on lane `(0, 0)`. -/
@[inline, expose] def iotaS (s : KState) (rc : UInt64) : KState :=
  { s with a00 := s.a00 ^^^ rc }

/-- Single full `Keccak-f[1600]` round $\iota \circ \chi \circ \pi \circ \rho \circ \theta$. -/
@[inline, expose] def roundS (s : KState) (rc : UInt64) : KState :=
  iotaS (chiS (rhoPiS (thetaS s))) rc

/-- Fully unrolled 24-round FIPS-202 `Keccak-f[1600]` permutation (zero list allocations). -/
@[expose] def keccakF1600 (s : KState) : KState :=
  let s := roundS s 0x0000000000000001
  let s := roundS s 0x0000000000008082
  let s := roundS s 0x800000000000808a
  let s := roundS s 0x8000000080008000
  let s := roundS s 0x000000000000808b
  let s := roundS s 0x0000000080000001
  let s := roundS s 0x8000000080008081
  let s := roundS s 0x8000000000008009
  let s := roundS s 0x000000000000008a
  let s := roundS s 0x0000000000000088
  let s := roundS s 0x0000000080008009
  let s := roundS s 0x000000008000000a
  let s := roundS s 0x000000008000808b
  let s := roundS s 0x800000000000008b
  let s := roundS s 0x8000000000008089
  let s := roundS s 0x8000000000008003
  let s := roundS s 0x8000000000008002
  let s := roundS s 0x8000000000000080
  let s := roundS s 0x000000000000800a
  let s := roundS s 0x800000008000000a
  let s := roundS s 0x8000000080008081
  let s := roundS s 0x8000000000008080
  let s := roundS s 0x0000000080000001
  roundS s 0x8000000080008008

/-- XOR a 64-bit word into rate lane `pos ∈ 0..16` of `KState` (zero allocations). -/
@[inline, expose] def xorRateLaneK (s : KState) (pos : Nat) (w : UInt64) : KState :=
  match pos with
  | 0  => { s with a00 := s.a00 ^^^ w }
  | 1  => { s with a01 := s.a01 ^^^ w }
  | 2  => { s with a02 := s.a02 ^^^ w }
  | 3  => { s with a03 := s.a03 ^^^ w }
  | 4  => { s with a04 := s.a04 ^^^ w }
  | 5  => { s with a05 := s.a05 ^^^ w }
  | 6  => { s with a06 := s.a06 ^^^ w }
  | 7  => { s with a07 := s.a07 ^^^ w }
  | 8  => { s with a08 := s.a08 ^^^ w }
  | 9  => { s with a09 := s.a09 ^^^ w }
  | 10 => { s with a10 := s.a10 ^^^ w }
  | 11 => { s with a11 := s.a11 ^^^ w }
  | 12 => { s with a12 := s.a12 ^^^ w }
  | 13 => { s with a13 := s.a13 ^^^ w }
  | 14 => { s with a14 := s.a14 ^^^ w }
  | 15 => { s with a15 := s.a15 ^^^ w }
  | 16 => { s with a16 := s.a16 ^^^ w }
  | _  => s

/-- Full-width 256-bit cryptographic hash digest (`4 × UInt64`, zero narrow scalar stand-ins). -/
structure Hash256 where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- One binary Merkle sibling-path step carrying a 256-bit sibling digest and side bit. -/
structure MerkleStep256 where
  sibling : Hash256
  isRight : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Domain-separated (`0x01`) 2-to-1 Merkle compression executing a single 1-block `keccakF1600`
over `l (32 B) || r (32 B) || 0x01 (domain) || 0x01 (Keccak pad) || 0x00* || 0x80`. -/
@[inline, expose] def defaultCompress256 (l r : Hash256) : Hash256 :=
  let s : KState :=
    { zeroKState with
      a00 := l.w0
      a01 := l.w1
      a02 := l.w2
      a03 := l.w3
      a04 := r.w0
      a05 := r.w1
      a06 := r.w2
      a07 := r.w3
      a08 := 0x0000000000000101
      a16 := 0x8000000000000000 }
  let out := keccakF1600 s
  ⟨out.a00, out.a01, out.a02, out.a03⟩

/-- Fold a sibling path with explicit projections, shared by both wire formats. -/
@[expose] def computeMerkleRoot {D S : Type} (side : S → Bool) (sibling : S → D)
    (H : D → D → D) : D → List S → D
  | cur, [] => cur
  | cur, step :: rest =>
    let next := if side step then H cur (sibling step) else H (sibling step) cur
    computeMerkleRoot side sibling H next rest

/-- Equality is explicit so a wire format may use its own transparent comparison. -/
@[expose] def verifyMerklePath {D S : Type} (side : S → Bool) (sibling : S → D)
    (eq : D → D → Bool) (H : D → D → D) (leaf expectedRoot : D) (path : List S) : Bool :=
  eq (computeMerkleRoot side sibling H leaf path) expectedRoot

@[expose] def CompressionCollision {D : Type} (H : D → D → D) : Prop :=
  ∃ x₁ y₁ x₂ y₂ : D, (x₁ ≠ x₂ ∨ y₁ ≠ y₂) ∧ H x₁ y₁ = H x₂ y₂

/-- A collision between calls from two specified computations. Limiting the
witness to those inputs is essential for a finite digest type. -/
@[expose] def CollisionBetween {D : Type} (H : D → D → D) (xs ys : List (D × D)) : Prop :=
  ∃ a b c d, (a, b) ∈ xs ∧ (c, d) ∈ ys ∧ (a ≠ c ∨ b ≠ d) ∧ H a b = H c d

theorem collisionBetween_witness :
    CollisionBetween (fun _ _ : Nat => 0) [(0, 1)] [(1, 1)] :=
  ⟨0, 1, 1, 1, List.mem_cons_self, List.mem_cons_self, .inl (by decide), rfl⟩

theorem CollisionBetween.forget {D : Type} {H : D → D → D} {xs ys : List (D × D)}
    (h : CollisionBetween H xs ys) : CompressionCollision H := by
  obtain ⟨a, b, c, d, _, _, ne, he⟩ := h
  exact ⟨a, b, c, d, ne, he⟩

theorem CollisionBetween.mono {D : Type} {H : D → D → D} {xs ys xs' ys' : List (D × D)}
    (h : CollisionBetween H xs ys) (left : ∀ p ∈ xs, p ∈ xs') (right : ∀ p ∈ ys, p ∈ ys') :
    CollisionBetween H xs' ys' := by
  obtain ⟨a, b, c, d, ha, hc, ne, he⟩ := h
  exact ⟨a, b, c, d, left _ ha, right _ hc, ne, he⟩

/-- Ordered compression inputs along one verification path. -/
@[expose] def merkleInputs {D S : Type} (side : S → Bool) (sibling : S → D) (H : D → D → D) :
    D → List S → List (D × D)
  | _, [] => []
  | l, s :: rest =>
    let p := if side s then (l, sibling s) else (sibling s, l)
    p :: merkleInputs side sibling H (H p.1 p.2) rest

private theorem root_binding {D S : Type} [DecidableEq D]
    (side : S → Bool) (sibling : S → D) (H : D → D → D) :
    (p₁ p₂ : List S) →
    p₁.map side = p₂.map side →
    (l₁ l₂ : D) →
    computeMerkleRoot side sibling H l₁ p₁ = computeMerkleRoot side sibling H l₂ p₂ →
    l₁ = l₂ ∨ CollisionBetween H (merkleInputs side sibling H l₁ p₁) (merkleInputs side sibling H l₂ p₂)
  | [], [], _, _, _, hEq => Or.inl hEq
  | [], _ :: _, hDirs, _, _, _ => by cases hDirs
  | _ :: _, [], hDirs, _, _, _ => by cases hDirs
  | s₁ :: r₁, s₂ :: r₂, hDirs, l₁, l₂, hEq => by
    simp only [List.map, List.cons.injEq] at hDirs
    obtain ⟨hDirEq, hRestDirs⟩ := hDirs
    simp only [computeMerkleRoot] at hEq
    rw [hDirEq] at hEq
    let n₁ := if side s₂ then H l₁ (sibling s₁) else H (sibling s₁) l₁
    let n₂ := if side s₂ then H l₂ (sibling s₂) else H (sibling s₂) l₂
    cases root_binding side sibling H r₁ r₂ hRestDirs n₁ n₂ hEq with
    | inr hCol =>
      right
      apply hCol.mono <;> intro p hp <;>
        simp only [merkleInputs, List.mem_cons, hDirEq] <;> right <;>
        cases hSide : side s₂ <;> simpa [n₁, n₂, hSide] using hp
    | inl hNextEq =>
      if hL : l₁ = l₂ then
        exact Or.inl hL
      else
        right
        cases hSide : side s₂ with
        | true =>
          simp only [n₁, n₂, hSide, ↓reduceIte] at hNextEq
          refine ⟨l₁, sibling s₁, l₂, sibling s₂, ?_, ?_, .inl hL, hNextEq⟩ <;>
            simp [merkleInputs, hDirEq, hSide]
        | false =>
          simp only [n₁, n₂, hSide, Bool.false_eq_true, ↓reduceIte] at hNextEq
          refine ⟨sibling s₁, l₁, sibling s₂, l₂, ?_, ?_, .inr hL, hNextEq⟩ <;>
            simp [merkleInputs, hDirEq, hSide]

theorem verifyMerklePath_binding_on_paths {D S : Type} [DecidableEq D]
    (side : S → Bool) (sibling : S → D) (eq : D → D → Bool)
    (correct : ∀ a b, eq a b = true ↔ a = b)
    (H : D → D → D) (l₁ l₂ root : D) (p₁ p₂ : List S)
    (dirs : p₁.map side = p₂.map side)
    (v₁ : verifyMerklePath side sibling eq H l₁ root p₁ = true)
    (v₂ : verifyMerklePath side sibling eq H l₂ root p₂ = true) :
    l₁ = l₂ ∨ CollisionBetween H (merkleInputs side sibling H l₁ p₁) (merkleInputs side sibling H l₂ p₂) :=
  root_binding side sibling H p₁ p₂ dirs l₁ l₂
    (((correct _ _).mp v₁).trans ((correct _ _).mp v₂).symm)

theorem verifyMerklePath_binding {D S : Type} [DecidableEq D]
    (side : S → Bool) (sibling : S → D) (eq : D → D → Bool)
    (correct : ∀ a b, eq a b = true ↔ a = b)
    (H : D → D → D) (l₁ l₂ root : D) (p₁ p₂ : List S)
    (dirs : p₁.map side = p₂.map side)
    (v₁ : verifyMerklePath side sibling eq H l₁ root p₁ = true)
    (v₂ : verifyMerklePath side sibling eq H l₂ root p₂ = true) :
    l₁ = l₂ ∨ CompressionCollision H :=
  (verifyMerklePath_binding_on_paths side sibling eq correct H l₁ l₂ root p₁ p₂ dirs v₁ v₂).imp_right
    CollisionBetween.forget

/-- Fold a binary Merkle sibling path from `leaf` up to its 256-bit root under compression `H`. -/
abbrev computeMerkleRoot256 (H : Hash256 → Hash256 → Hash256) :
    Hash256 → List MerkleStep256 → Hash256 :=
  computeMerkleRoot MerkleStep256.isRight MerkleStep256.sibling H

/-- Full-width 256-bit binary Merkle sibling-path verification against `expectedRoot`. -/
@[expose] def verifyMerklePath256 (H : Hash256 → Hash256 → Hash256)
    (leaf expectedRoot : Hash256) (path : List MerkleStep256) : Bool :=
  verifyMerklePath MerkleStep256.isRight MerkleStep256.sibling (· == ·) H leaf expectedRoot path

/-- Collision predicate for a 256-bit 2-to-1 compression function `H`. -/
@[expose] def Hash256Collision (H : Hash256 → Hash256 → Hash256) : Prop :=
  CompressionCollision H

/-- Constant map used only to witness the generic collision predicate. -/
@[expose] def constZeroCompress256 (_ _ : Hash256) : Hash256 := ⟨0, 0, 0, 0⟩

/-- Closed non-vacuous witness establishing `Hash256Collision` for a constant compression map. -/
theorem hash256Collision_closed_witness :
    Hash256Collision constZeroCompress256 :=
  ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, Or.inl (by decide), rfl⟩

/-- **256-Bit Merkle Binding Soundness (`verifyMerklePath256_binding`):**
If two distinct 256-bit leaves verify against the same `expectedRoot` at the same bit-path
direction sequence, they constructively witness a 256-bit compression collision in `H`. -/
theorem verifyMerklePath256_binding (H : Hash256 → Hash256 → Hash256)
    (l₁ l₂ expectedRoot : Hash256) (p₁ p₂ : List MerkleStep256)
    (hDirs : p₁.map MerkleStep256.isRight = p₂.map MerkleStep256.isRight)
    (hV₁ : verifyMerklePath256 H l₁ expectedRoot p₁ = true)
    (hV₂ : verifyMerklePath256 H l₂ expectedRoot p₂ = true) :
    l₁ = l₂ ∨ Hash256Collision H :=
  verifyMerklePath_binding MerkleStep256.isRight MerkleStep256.sibling (· == ·)
    (fun _ _ => beq_iff_eq) H l₁ l₂ expectedRoot p₁ p₂ hDirs hV₁ hV₂

/-- Full-width 384-bit cryptographic digest (`6 × UInt64 = 48 B`, clearing `[CDHZ25]`
$Q = 2^{64}$ QROM state-restoration collision bounds). -/
structure Digest384 where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  w4 : UInt64
  w5 : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- Exposed word-by-word equality on `Digest384` for transparent kernel reduction. -/
@[expose] def digest384Eq (a b : Digest384) : Bool :=
  decide (a.w0 = b.w0) && decide (a.w1 = b.w1) && decide (a.w2 = b.w2) &&
  decide (a.w3 = b.w3) && decide (a.w4 = b.w4) && decide (a.w5 = b.w5)

theorem digest384Eq_eq_true_iff (a b : Digest384) : digest384Eq a b = true ↔ a = b := by
  cases a; cases b
  simp only [digest384Eq, Bool.and_eq_true, decide_eq_true_eq, Digest384.mk.injEq]
  constructor
  · rintro ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩; exact ⟨h0, h1, h2, h3, h4, h5⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩; exact ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩

/-- Keccak-384 of the two little-endian digests. The 13th rate lane contains
both the opening delimiter and the closing bit of pad10*1. -/
@[expose] def defaultCompress384 (l r : Digest384) : Digest384 :=
  let s := keccakF1600 { zeroKState with
    a00 := l.w0, a01 := l.w1, a02 := l.w2, a03 := l.w3, a04 := l.w4, a05 := l.w5
    a06 := r.w0, a07 := r.w1, a08 := r.w2, a09 := r.w3, a10 := r.w4, a11 := r.w5
    a12 := 0x8000000000000001 }
  ⟨s.a00, s.a01, s.a02, s.a03, s.a04, s.a05⟩

/-- Regression for the supplied pair of two-block inputs. -/
theorem keccak_compress384_resists_arx_shift_attack :
    let z : Digest384 := ⟨0, 0, 0, 0, 0, 0⟩
    let x : Digest384 := ⟨(1 : UInt64) <<< 57, 0, 0, 0, 0, 0⟩
    defaultCompress384 z x ≠ defaultCompress384 x z := by
  decide

/-- Collision predicate for a 384-bit 2-to-1 compression function `H`. -/
@[expose] def Digest384Collision (H : Digest384 → Digest384 → Digest384) : Prop :=
  CompressionCollision H

/-- Constant map used only to witness the generic collision predicate. -/
@[expose] def constZeroCompress384 (_ _ : Digest384) : Digest384 := ⟨0, 0, 0, 0, 0, 0⟩

/-- Closed non-vacuous witness establishing `Digest384Collision` for a constant compression map. -/
theorem digest384Collision_closed_witness :
    Digest384Collision constZeroCompress384 :=
  ⟨⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩,
    Or.inl (by decide), rfl⟩

/-- One binary Merkle sibling-path step carrying a 384-bit sibling digest (`48 B`) and side bit. -/
structure MerkleStep384 where
  sibling : Digest384
  isRight : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Fold a binary Merkle sibling path from `leaf` up to its 384-bit root under compression `H`. -/
abbrev computeMerkleRoot384 (H : Digest384 → Digest384 → Digest384) :
    Digest384 → List MerkleStep384 → Digest384 :=
  computeMerkleRoot MerkleStep384.isRight MerkleStep384.sibling H

/-- Full-width 384-bit QROM-grade binary Merkle sibling-path verification against `expectedRoot`. -/
@[expose] def verifyMerklePath384 (H : Digest384 → Digest384 → Digest384)
    (leaf expectedRoot : Digest384) (path : List MerkleStep384) : Bool :=
  verifyMerklePath MerkleStep384.isRight MerkleStep384.sibling digest384Eq H leaf expectedRoot path

/-- **384-Bit QROM Merkle Binding Soundness (`verifyMerklePath384_binding`):**
If two distinct 384-bit leaves verify against the same `expectedRoot` along matching bit-path
directions, they constructively witness a 384-bit compression collision in `H`. -/
theorem verifyMerklePath384_binding (H : Digest384 → Digest384 → Digest384)
    (l₁ l₂ expectedRoot : Digest384) (p₁ p₂ : List MerkleStep384)
    (hDirs : p₁.map MerkleStep384.isRight = p₂.map MerkleStep384.isRight)
    (hV₁ : verifyMerklePath384 H l₁ expectedRoot p₁ = true)
    (hV₂ : verifyMerklePath384 H l₂ expectedRoot p₂ = true) :
    l₁ = l₂ ∨ Digest384Collision H :=
  verifyMerklePath_binding MerkleStep384.isRight MerkleStep384.sibling digest384Eq
    digest384Eq_eq_true_iff H l₁ l₂ expectedRoot p₁ p₂ hDirs hV₁ hV₂

/-- Concrete positive verification witness for `verifyMerklePath384` under `defaultCompress384`. -/
theorem verifyMerklePath384_valid_witness :
    let leaf : Digest384 := ⟨1, 2, 3, 4, 5, 6⟩
    let sib0 : Digest384 := ⟨10, 20, 30, 40, 50, 60⟩
    let sib1 : Digest384 := ⟨7, 8, 9, 10, 11, 12⟩
    let path : List MerkleStep384 := [⟨sib0, true⟩, ⟨sib1, false⟩]
    let root := computeMerkleRoot384 defaultCompress384 leaf path
    verifyMerklePath384 defaultCompress384 leaf root path = true := by
  intro leaf sib0 sib1 path root
  exact (digest384Eq_eq_true_iff root root).mpr rfl

/-! ## 4. Canonical Operational Observation & Step-Outcome Carriers -/

/-- Recorded memory access event for Constant-Time / DOIT and TLB equivalence proofs. -/
structure MemAccess where
  space     : Nat
  addr      : BitVec 64
  byteCount : Nat
  isWrite   : Bool
  deriving DecidableEq, Repr

/-- Syntactically computed hardware leakage / side-channel observation trace. -/
structure StepObs where
  memAccesses     : List MemAccess
  pcTrace         : List (BitVec 64)
  transcriptCount : Nat
  secretDepBranch : Bool
  deriving DecidableEq, Repr

namespace StepObs

@[expose] def empty : StepObs :=
  { memAccesses := [], pcTrace := [], transcriptCount := 0, secretDepBranch := false }

@[expose] def append (o₁ o₂ : StepObs) : StepObs :=
  { memAccesses     := o₁.memAccesses ++ o₂.memAccesses
    pcTrace         := o₁.pcTrace ++ o₂.pcTrace
    transcriptCount := o₁.transcriptCount + o₂.transcriptCount
    secretDepBranch := o₁.secretDepBranch || o₂.secretDepBranch }

/-- Hardware Data-Operand Independent Timing (`DOIT`) safety computed from branch secrecy labels. -/
@[expose] def isDoitSafe (o : StepObs) : Bool :=
  !o.secretDepBranch

end StepObs

/-- Canonical trap classification for `StepOutcome`. -/
inductive TrapReason where
  | capFault
  | outOfMeter
  | outOfFuel
  | duplicateWrite
  | cutDemandMismatch
  deriving DecidableEq, Repr

/-- Parametric operational evaluation outcome (`ok val st` or `trapped reason st`). -/
inductive StepOutcome (α State : Type) where
  | ok (val : α) (st : State)
  | trapped (reason : TrapReason) (st : State)

/-- Per-step architectural machine-table leakage, capability-gate, and commitment observation. -/
structure MachineStepObs (Addr : Type) where
  pc             : Addr
  memAccesses    : List (Addr × Nat)
  isDoitSafe     : Bool
  specCapSafe    : Bool
  committedCells : Nat := 0
  deriving DecidableEq, Repr

namespace MachineStepObs

/-- Silent constant-time, capability-valid observation at `pc`. -/
@[expose] def silent {Addr : Type} (pc : Addr) : MachineStepObs Addr where
  pc             := pc
  memAccesses    := []
  isDoitSafe     := true
  specCapSafe    := true
  committedCells := 0

/-- True iff an architectural observation is both DOIT-safe and `SpecCapGate`-valid. -/
@[expose] def isClean {Addr : Type} (o : MachineStepObs Addr) : Bool :=
  o.isDoitSafe && o.specCapSafe

end MachineStepObs

/-- Outcome of one architectural machine-table step (`next | envCall | halted | fault`). -/
inductive MachineStepOutcome (State EnvReq : Type) where
  | next    (s : State)
  | envCall (req : EnvReq) (resumeState : State)
  | halted  (finalState : State) (exitCode : Nat)
  | fault   (code : Nat)
  deriving DecidableEq, Repr

namespace MachineStepOutcome

/-- Functorial state projection (`enc <$> outcome`). -/
@[expose] def mapState {S₁ S₂ E : Type} (f : S₁ → S₂) :
    MachineStepOutcome S₁ E → MachineStepOutcome S₂ E
  | .next s        => .next (f s)
  | .envCall req s => .envCall req (f s)
  | .halted s code => .halted (f s) code
  | .fault code    => .fault code

end MachineStepOutcome

/-! ## 5. Master Frame-Invariance Abstraction (`MonotoneRecordedProjection`) -/

/-- Two keyed state maps agree on every key recorded in `keys`. -/
@[expose] def agreesOnKeys {Key Val : Type} (s₁ s₂ : Key → Val) (keys : List Key) : Prop :=
  ∀ k : Key, k ∈ keys → s₁ k = s₂ k

/-- Closed non-vacuous witness establishing `agreesOnKeys`. -/
theorem agreesOnKeys_witness :
    agreesOnKeys (fun _ : Nat => (7 : Nat)) (fun _ : Nat => (7 : Nat)) [0, 1] := by
  intro _ _
  rfl

/-- Functional point update at key `k` with value `v`. -/
@[expose] def updateKey {Key Val : Type} [DecidableEq Key]
    (s : Key → Val) (k : Key) (v : Val) : Key → Val :=
  fun x => if x = k then v else s x

/-- Master recorded-read projection with frame-invariance soundness, shared across
`PresSquares`, `ClairvoyantBook`, `Soonvar`, `BlenderGrove`, and hoisted TLB caches. -/
structure MonotoneRecordedProjection (Key Val α : Type) where
  eval  : (Key → Val) → α × List Key
  sound : ∀ s₁ s₂ : Key → Val, agreesOnKeys s₁ s₂ (eval s₁).2 → (eval s₁).1 = (eval s₂).1

/-- Updating any key outside `(P.eval s).2` leaves the projected result strictly unchanged. -/
theorem monotoneRecordedProjection_frame_invariant {Key Val α : Type} [DecidableEq Key]
    (P : MonotoneRecordedProjection Key Val α) (s : Key → Val) (k : Key) (v : Val)
    (hNotMem : k ∉ (P.eval s).2) :
    (P.eval (updateKey s k v)).1 = (P.eval s).1 := by
  have hAg : agreesOnKeys s (updateKey s k v) (P.eval s).2 := by
    intro x hx
    have hne : x ≠ k := fun h => hNotMem (h ▸ hx)
    simp only [updateKey, hne, ↓reduceIte]
  exact (P.sound s (updateKey s k v) hAg).symm

end Aurora.Prelude

end
