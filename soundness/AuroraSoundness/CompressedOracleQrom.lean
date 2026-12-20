module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Aurora.Proof.QromDuplex
public import Aurora.Proof.Soundcalc
public import AuroraSoundness.LatticeAndProbGhost

/-!
# `AuroraSoundness.CompressedOracleQrom` — Finite-Dimensional Unitary Quantum Query Mechanics & Zhandry Compressed-Oracle Salted-Merkle Bounds Over `Mathlib` (`ℂ` / `EuclideanSpace` / `Uᴴ * U = 1`)

Grounds `Aurora.Proof.Soundcalc.cdhz25MerkleBits` and `Aurora.Proof.QromDuplex` in genuine
finite-dimensional complex Hilbert-space quantum mechanics over `Mathlib v4.37.1`
(`EuclideanSpace ℂ`, `Matrix _ _ ℂ`, `Matrix.unitaryGroup` `Uᴴ * U = 1`, and `ℓ₂` operator/state norms):

1. **Complex Hilbert Spaces & Unitary Matrix Operators (`applyMat`, `unitary_preserves_norm`):**
   - Models pure quantum states in `EuclideanSpace ℂ α` (`‖ψ‖² = ∑_b ‖ψ_b‖²`), proves adjointness
     `⟪M ψ, φ⟫_ℂ = ⟪ψ, Mᴴ φ⟫_ℂ`, unitary `ℓ₂`-isometry `Uᴴ * U = 1 → ‖U ψ‖ = ‖ψ‖`, and orthogonal
     subspace projector decomposition `‖P_S ψ‖² + ‖P_{Sᶜ} ψ‖² = ‖ψ‖²`.

2. **`Q`-Query Unitary QROM Adversaries (`stdOracleMat`, `UnitaryQromAdversary`):**
   - Formalizes `O_H |x, y, z⟩ = |x, y ⊕ H(x), z⟩` as a verified unitary matrix
     (`(stdOracleMat H)ᴴ * stdOracleMat H = 1`) interleaved with `Q + 1` arbitrary unitary work
     operators `U_0, ..., U_Q` (`U_tᴴ * U_t = 1`).

3. **Zhandry's Compressed Fourier / Database Basis (`CompDb X n`, `cOLocalMat`, `cOQueryMat`):**
   - Proves Walsh–Hadamard character orthogonality `∑_{y : BitVec n} χ(ŷ, y) = 0` (`ŷ ≠ 0`) over `ℂ`;
   - Constructs Zhandry's single-register compressed-oracle transition matrix `cOLocalMat n ŷ` on
     `Option (BitVec n)` (`none` = `⊥`, `some u` = `u ∈ {0,1}^n`) and proves **exact unitarity
     `(cOLocalMat n ŷ)ᴴ * cOLocalMat n ŷ = 1` and `(cOQueryMat X Z n)ᴴ * cOQueryMat X Z n = 1`**;
   - Proves the **Compressed-Database Sparsity Invariant (`runCompQrom_supported_dbSize_le`)**:
     after `q` quantum queries starting from `D_empty`, amplitude vanishes on all `D` with `|D| > q`!

4. **Zhandry's Per-Query Collision / Preimage Amplitude Growth Lemma & `Soundcalc` / `QromDuplex` Weld:**
   - Proves the 1-register Frobenius/Cauchy–Schwarz transition bound `10 * |L| / 2^n` and the
     **Unitary Triangle-Inequality Step Lemma (`zhandry_per_query_bad_amplitude_step`)**:
     `‖P_bad (cO (U ⊗ I) Ψ)‖ ≤ ‖P_bad Ψ‖ + √(10 * K / 2^n) * ‖Ψ‖`;
   - Telescopes across `Q` unitary queries to prove:
     * **Salted Multi-Target Preimage Bound (`zhandry_salted_preimage_bound`):**
       `‖P_preimage Ψ_Q‖² ≤ 10 * |T| * Q² / 2^n` (`O(|T| Q² / 2^n)`);
     * **Collision / Salted-Merkle Binding Bound (`zhandry_collision_mass_bound`):**
       `‖P_coll Ψ_Q‖² ≤ 5 * Q² * (Q - 1) / 2^n ≤ 5 * Q³ / 2^n` (`O(Q³ / 2^n)`);
   - Welds directly to `Aurora.Proof.Soundcalc.cdhz25MerkleErr` / `cdhz25MerkleBits` and
     `Aurora.Proof.QromDuplex` (`384`-bit `DuplexDigest384` `< 2^-128` at `Q = 2^64` vs `512`-bit
     `CapCollision` `< 2^-317`).
-/

public section

namespace AuroraSoundness

open Finset Matrix
open scoped BigOperators ComplexConjugate Matrix

/-! ## 1. Finite-Dimensional Complex Hilbert Spaces (`EuclideanSpace ℂ α`) & Unitary Matrices -/

section HilbertUnitary

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Apply a complex matrix `M : Matrix α α ℂ` to a Hilbert-space state `ψ : EuclideanSpace ℂ α`. -/
noncomputable def applyMat (M : Matrix α α ℂ) (ψ : EuclideanSpace ℂ α) : EuclideanSpace ℂ α :=
  (EuclideanSpace.equiv α ℂ).symm (M *ᵥ EuclideanSpace.equiv α ℂ ψ)

@[simp]
theorem applyMat_apply (M : Matrix α α ℂ) (ψ : EuclideanSpace ℂ α) (a : α) :
    applyMat M ψ a = ∑ b : α, M a b * ψ b := rfl

theorem applyMat_add (M : Matrix α α ℂ) (ψ φ : EuclideanSpace ℂ α) :
    applyMat M (ψ + φ) = applyMat M ψ + applyMat M φ := by
  ext a
  simp [applyMat_apply, Finset.mul_sum, mul_add, Finset.sum_add_distrib]

theorem applyMat_one (ψ : EuclideanSpace ℂ α) :
    applyMat (1 : Matrix α α ℂ) ψ = ψ := by
  ext a
  simp [applyMat_apply, Matrix.one_apply]

theorem applyMat_mul (M N : Matrix α α ℂ) (ψ : EuclideanSpace ℂ α) :
    applyMat M (applyMat N ψ) = applyMat (M * N) ψ := by
  ext a
  change (M *ᵥ (N *ᵥ EuclideanSpace.equiv α ℂ ψ)) a = ((M * N) *ᵥ EuclideanSpace.equiv α ℂ ψ) a
  rw [Matrix.mulVec_mulVec]

/-- Predicate that `U : Matrix α α ℂ` is unitary (`Uᴴ * U = 1`). -/
def IsUnitaryMat (U : Matrix α α ℂ) : Prop :=
  Uᴴ * U = 1

theorem isUnitaryMat_iff_mem_unitaryGroup (U : Matrix α α ℂ) :
    IsUnitaryMat U ↔ U ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  rfl

theorem isUnitaryMat_one : IsUnitaryMat (1 : Matrix α α ℂ) := by
  simp [IsUnitaryMat]

theorem isUnitaryMat_mul {U V : Matrix α α ℂ} (hU : IsUnitaryMat U) (hV : IsUnitaryMat V) :
    IsUnitaryMat (U * V) := by
  unfold IsUnitaryMat at *
  rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Vᴴ Uᴴ U, hU,
      Matrix.mul_one, hV]

/-- Adjoint identity `⟪M ψ, φ⟫_ℂ = ⟪ψ, Mᴴ φ⟫_ℂ` on `EuclideanSpace ℂ α`. -/
theorem inner_applyMat_left (M : Matrix α α ℂ) (ψ φ : EuclideanSpace ℂ α) :
    inner ℂ (applyMat M ψ) φ = inner ℂ ψ (applyMat Mᴴ φ) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, applyMat_apply, Matrix.conjTranspose_apply,
    starRingEnd_apply, star_sum, star_mul']
  calc
    ∑ i : α, φ i * ∑ j : α, star (M i j) * star (ψ j)
        = ∑ i : α, ∑ j : α, φ i * (star (M i j) * star (ψ j)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    _ = ∑ j : α, ∑ i : α, (star (M i j) * φ i) * star (ψ j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ j : α, (∑ i : α, star (M i j) * φ i) * star (ψ j) := by
          refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm

/-- **Unitary `ℓ₂`-Norm Preservation (`unitary_preserves_norm`):**
Every unitary matrix `U` (`Uᴴ * U = 1`) preserves the exact `ℓ₂` Hilbert-space norm `‖U ψ‖ = ‖ψ‖`. -/
theorem unitary_preserves_norm {U : Matrix α α ℂ} (hU : IsUnitaryMat U)
    (ψ : EuclideanSpace ℂ α) :
    ‖applyMat U ψ‖ = ‖ψ‖ := by
  have hInner : inner ℂ (applyMat U ψ) (applyMat U ψ) = inner ℂ ψ ψ := by
    rw [inner_applyMat_left, applyMat_mul, hU, applyMat_one]
  have hSq : ‖applyMat U ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), hInner]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq

/-- Orthogonal basis-subspace projector `P_S` retaining coordinates satisfying `S b`. -/
noncomputable def projSub (S : α → Prop) [DecidablePred S]
    (ψ : EuclideanSpace ℂ α) : EuclideanSpace ℂ α :=
  (EuclideanSpace.equiv α ℂ).symm (fun b => if S b then ψ b else 0)

@[simp]
theorem projSub_apply (S : α → Prop) [DecidablePred S] (ψ : EuclideanSpace ℂ α) (b : α) :
    projSub S ψ b = if S b then ψ b else 0 := rfl

theorem projSub_decomp (S : α → Prop) [DecidablePred S] (ψ : EuclideanSpace ℂ α) :
    ψ = projSub S ψ + projSub (fun b => ¬ S b) ψ := by
  ext b
  by_cases h : S b <;> simp [h]

theorem projSub_norm_sq_eq (S : α → Prop) [DecidablePred S] (ψ : EuclideanSpace ℂ α) :
    ‖projSub S ψ‖ ^ 2 = ∑ b : α, if S b then ‖ψ b‖ ^ 2 else 0 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : S b <;> simp [h]

theorem projSub_norm_sq_add_compl (S : α → Prop) [DecidablePred S] (ψ : EuclideanSpace ℂ α) :
    ‖projSub S ψ‖ ^ 2 + ‖projSub (fun b => ¬ S b) ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  rw [projSub_norm_sq_eq, projSub_norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : S b <;> simp [h]

theorem projSub_norm_le (S : α → Prop) [DecidablePred S] (ψ : EuclideanSpace ℂ α) :
    ‖projSub S ψ‖ ≤ ‖ψ‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← projSub_norm_sq_add_compl S ψ]
  linarith [sq_nonneg ‖projSub (fun b => ¬ S b) ψ‖]

end HilbertUnitary

/-! ## 2. Standard QROM Query Unitary `O_H |x, y, z⟩ = |x, y ⊕ H(x), z⟩` & `Q`-Query Adversaries -/

/-- Tripartite basis `(x, y, z)` for an adversary querying `X → BitVec n` with workspace `Z`. -/
abbrev QromBasis (X Z : Type) (n : ℕ) := X × BitVec n × Z

/-- Standard reversible XOR quantum oracle `O_H |x, y, z⟩ = |x, y ⊕ H(x), z⟩`. -/
def stdOracleMat {X Z : Type} [DecidableEq X] [DecidableEq Z] {n : ℕ}
    (H : X → BitVec n) : Matrix (QromBasis X Z n) (QromBasis X Z n) ℂ :=
  fun ⟨x', y', z'⟩ ⟨x, y, z⟩ =>
    if x' = x ∧ y' = (y ^^^ H x) ∧ z' = z then 1 else 0

theorem stdOracleMat_unitary {X Z : Type} [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] {n : ℕ} (H : X → BitVec n) :
    IsUnitaryMat (stdOracleMat (Z := Z) H) := by
  have hXorInvol : ∀ (y v : BitVec n), (y ^^^ v) ^^^ v = y := fun y v => by
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  ext ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, stdOracleMat, Matrix.one_apply,
    Prod.mk.injEq]
  rw [Finset.sum_eq_single (x₁, y₁ ^^^ H x₁, z₁)]
  · by_cases hEq : x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂
    · rcases hEq with ⟨rfl, rfl, rfl⟩
      simp [hXorInvol]
    · have hNot : ¬ (x₁ = x₂ ∧ (y₁ ^^^ H x₁) = (y₂ ^^^ H x₂) ∧ z₁ = z₂) := by
        rintro ⟨rfl, hY, rfl⟩
        have hYEq : y₁ = y₂ := by
          have := congrArg (· ^^^ H x₁) hY
          simpa [hXorInvol] using this
        exact hEq ⟨rfl, hYEq, rfl⟩
      simp [hEq, hNot]
  · rintro ⟨x', y', z'⟩ _ hNe
    have hNot1 : ¬ (x' = x₁ ∧ y' = (y₁ ^^^ H x₁) ∧ z' = z₁) := by
      rintro ⟨rfl, rfl, rfl⟩; exact hNe rfl
    simp [hNot1]
  · intro hNotMem
    exact False.elim (hNotMem (Finset.mem_univ _))

/-- **`Q`-Query Unitary Quantum Random Oracle Adversary (`UnitaryQromAdversary`):**
Alternates `Q + 1` arbitrary unitary work operators `U 0, ..., U Q` with `Q` quantum oracle calls. -/
structure UnitaryQromAdversary (X Z : Type) [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] (n Q : ℕ) where
  init      : EuclideanSpace ℂ (QromBasis X Z n)
  init_norm : ‖init‖ = 1
  U         : Fin (Q + 1) → Matrix (QromBasis X Z n) (QromBasis X Z n) ℂ
  U_unitary : ∀ t : Fin (Q + 1), IsUnitaryMat (U t)

/-- Execute the first `q` oracle queries + unitary layers (`U_0`, then `O_H, U_1, ..., O_H, U_q`). -/
noncomputable def runStdQromPrefix {X Z : Type} [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] {n Q : ℕ}
    (A : UnitaryQromAdversary X Z n Q) (H : X → BitVec n) :
    (q : ℕ) → (hq : q ≤ Q) → EuclideanSpace ℂ (QromBasis X Z n)
  | 0, h0 => applyMat (A.U ⟨0, Nat.lt_succ_of_le h0⟩) A.init
  | q + 1, hq =>
    let prev := runStdQromPrefix A H q (Nat.le_of_succ_le hq)
    applyMat (A.U ⟨q + 1, Nat.lt_succ_of_le hq⟩) (applyMat (stdOracleMat H) prev)

theorem runStdQromPrefix_norm {X Z : Type} [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] {n Q : ℕ}
    (A : UnitaryQromAdversary X Z n Q) (H : X → BitVec n) :
    ∀ (q : ℕ) (hq : q ≤ Q), ‖runStdQromPrefix A H q hq‖ = 1
  | 0, h0 => by
    simp [runStdQromPrefix, unitary_preserves_norm (A.U_unitary _), A.init_norm]
  | q + 1, hq => by
    simp only [runStdQromPrefix]
    rw [unitary_preserves_norm (A.U_unitary _),
        unitary_preserves_norm (stdOracleMat_unitary H),
        runStdQromPrefix_norm A H q (Nat.le_of_succ_le hq)]

/-! ## 3. Zhandry's Compressed Fourier / Database Basis (`CompDb X n`, `cOLocalMat`, `cOQueryMat`) -/

/-- Compressed partial-function database `D : X → Option (BitVec n)` (`none` = unqueried `⊥`). -/
abbrev CompDb (X : Type) (n : ℕ) := X → Option (BitVec n)

/-- Empty initial database `D_0(x) = none`. -/
def emptyCompDb (X : Type) (n : ℕ) : CompDb X n := fun _ => none

/-- Number of defined (`isSome`) entries in a compressed database `D`. -/
def dbSize {X : Type} [Fintype X] {n : ℕ} (D : CompDb X n) : ℕ :=
  (Finset.univ.filter fun x => (D x).isSome).card

@[simp]
theorem dbSize_empty (X : Type) [Fintype X] (n : ℕ) : dbSize (emptyCompDb X n) = 0 := by
  simp [dbSize, emptyCompDb]

theorem dbSize_update_le_succ {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    (D : CompDb X n) (x : X) (v : Option (BitVec n)) :
    dbSize (Function.update D x v) ≤ dbSize D + 1 := by
  unfold dbSize
  have hSub :
      (Finset.univ.filter fun x' => (Function.update D x v x').isSome) ⊆
        insert x (Finset.univ.filter fun x' => (D x').isSome) := by
    intro x' hx'
    by_cases hEq : x' = x
    · exact hEq ▸ Finset.mem_insert_self x _
    · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ x', ?_⟩)
      have hMem := (Finset.mem_filter.mp hx').2
      simpa [Function.update, hEq] using hMem
  exact (Finset.card_le_card hSub).trans (Finset.card_insert_le _ _)

/-- Bitwise inner product `∑_{i < n} a_i · b_i` (`ℕ`-valued, parity gives `(-1)^⟨a, b⟩`). -/
def bitDot {n : ℕ} (a b : BitVec n) : ℕ :=
  ∑ i : Fin n, if a.getLsbD i.val && b.getLsbD i.val then 1 else 0

/-- Walsh–Hadamard dual character `χ(ŷ, y) = (-1)^{⟨ŷ, y⟩} ∈ {-1, +1} ⊂ ℂ`. -/
def walshChar {n : ℕ} (ŷ y : BitVec n) : ℂ :=
  (-1 : ℂ) ^ bitDot ŷ y

theorem walshChar_zero_left {n : ℕ} (y : BitVec n) : walshChar 0 y = 1 := by
  simp [walshChar, bitDot]

theorem walshChar_star {n : ℕ} (ŷ y : BitVec n) : star (walshChar ŷ y) = walshChar ŷ y := by
  simp [walshChar]

theorem walshChar_mul_self {n : ℕ} (ŷ y : BitVec n) :
    walshChar ŷ y * walshChar ŷ y = 1 := by
  unfold walshChar
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

theorem walshChar_eq_one_or_neg_one {n : ℕ} (ŷ y : BitVec n) :
    walshChar ŷ y = 1 ∨ walshChar ŷ y = -1 :=
  neg_one_pow_eq_or ℂ (bitDot ŷ y)

/-- **Walsh–Hadamard Orthogonality (`sum_walshChar_eq_zero_of_ne_zero`):**
For every nonzero dual label `ŷ ≠ 0`, `∑_{y : BitVec n} χ(ŷ, y) = 0` in `ℂ`. -/
theorem sum_walshChar_eq_zero_of_ne_zero {n : ℕ} {ŷ : BitVec n} (hNe : ŷ ≠ 0) :
    ∑ y : BitVec n, walshChar ŷ y = 0 := by
  have hExistsBit : ∃ i₀ : Fin n, ŷ.getLsbD i₀.val = true := by
    by_contra hAllFalse
    push_neg at hAllFalse
    apply hNe
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simpa using hAllFalse ⟨i, hi⟩
  obtain ⟨i₀, hi₀⟩ := hExistsBit
  let mask : BitVec n := BitVec.twoPow n i₀.val
  have hMaskBit : ∀ j : Fin n, mask.getLsbD j.val = decide (j = i₀) := by
    intro j
    dsimp only [mask]
    rw [BitVec.getLsbD_twoPow]
    by_cases hj : j = i₀
    · subst hj; simp [i₀.isLt]
    · have hValNe : i₀.val ≠ j.val := fun h => hj (Fin.ext h.symm)
      simp [hj, hValNe]
  have hFlipSign : ∀ y : BitVec n, walshChar ŷ (y ^^^ mask) = -walshChar ŷ y := by
    intro y
    unfold walshChar bitDot
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hRestEq :
        (∑ j ∈ Finset.univ.erase i₀,
          if ŷ.getLsbD j.val && (y ^^^ mask).getLsbD j.val then 1 else 0) =
        (∑ j ∈ Finset.univ.erase i₀,
          if ŷ.getLsbD j.val && y.getLsbD j.val then 1 else 0) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjNe : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      simp [BitVec.getLsbD_xor, hMaskBit j, hjNe]
    rw [hRestEq, pow_add, pow_add]
    have hAtI0 :
        ((-1 : ℂ) ^ (if ŷ.getLsbD i₀.val && (y ^^^ mask).getLsbD i₀.val then 1 else 0)) =
        -((-1 : ℂ) ^ (if ŷ.getLsbD i₀.val && y.getLsbD i₀.val then 1 else 0)) := by
      simp only [BitVec.getLsbD_xor, hMaskBit i₀, decide_true, hi₀, Bool.true_and]
      cases y.getLsbD i₀.val <;> norm_num
    rw [hAtI0, neg_mul]
  have hBij : ∑ y : BitVec n, walshChar ŷ y = ∑ y : BitVec n, walshChar ŷ (y ^^^ mask) := by
    refine Fintype.sum_equiv (Equiv.Perm.mk (fun y => y ^^^ mask) (fun y => y ^^^ mask)
      (fun y => by rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero])
      (fun y => by rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]))
      _ _ (fun _ => rfl)
  have hNegSelf : ∑ y : BitVec n, walshChar ŷ y = -(∑ y : BitVec n, walshChar ŷ y) := by
    conv_lhs => rw [hBij]
    simp_rw [hFlipSign, Finset.sum_neg_distrib]
  have hTwoZero : (2 : ℂ) * ∑ y : BitVec n, walshChar ŷ y = 0 := by
    linear_combination hNegSelf
  exact (mul_eq_zero.mp hTwoZero).resolve_left two_ne_zero

/-- **Zhandry's Single-Register Compressed-Oracle Transition Matrix `cOLocalMat n ŷ`**
on `Option (BitVec n)` (`none` = `⊥`, `some u` = `u ∈ {0, 1}^n`; `[CFHL21]` Lemma 4.3, Fig. 1). -/
noncomputable def cOLocalMat (n : ℕ) (ŷ : BitVec n) :
    Matrix (Option (BitVec n)) (Option (BitVec n)) ℂ :=
  if ŷ = 0 then
    1
  else
    let M : ℂ := (2 : ℂ) ^ n
    let sM : ℂ := (Real.sqrt ((2 : ℝ) ^ n) : ℂ)
    fun outOpt inOpt =>
      match outOpt, inOpt with
      | none, none => 0
      | some u, none => walshChar ŷ u / sM
      | none, some r => walshChar ŷ r / sM
      | some u, some r =>
        (if u = r then walshChar ŷ r else 0) + (1 - walshChar ŷ u - walshChar ŷ r) / M

/-- **Exact Unitarity of Zhandry's Local Compressed-Oracle Matrix (`cOLocalMat_unitary`):**
`(cOLocalMat n ŷ)ᴴ * cOLocalMat n ŷ = 1` for every `n : ℕ` and `ŷ : BitVec n`! -/
theorem cOLocalMat_unitary (n : ℕ) (ŷ : BitVec n) :
    IsUnitaryMat (cOLocalMat n ŷ) := by
  by_cases hŷ0 : ŷ = 0
  · subst hŷ0
    simp [cOLocalMat, isUnitaryMat_one]
  have hCard : (Fintype.card (BitVec n) : ℂ) = (2 : ℂ) ^ n := by
    rw [Fintype.card_bitVec]
    push_cast; rfl
  have hMPosR : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hMNe : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n two_ne_zero
  have hsMSq : ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)) * ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)) = (2 : ℂ) ^ n := by
    norm_cast
    rw [Real.mul_self_sqrt hMPosR.le]
  have hsMNe : (Real.sqrt ((2 : ℝ) ^ n) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ n) := Real.sqrt_pos.mpr hMPosR
    exact_mod_cast this.ne'
  have hsMStar : star ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)) = (Real.sqrt ((2 : ℝ) ^ n) : ℂ) :=
    Complex.conj_ofReal _
  have hMStar : star ((2 : ℂ) ^ n) = (2 : ℂ) ^ n := by simp
  have hSumZero := sum_walshChar_eq_zero_of_ne_zero hŷ0
  have hSumSq : ∑ u : BitVec n, walshChar ŷ u * walshChar ŷ u = (2 : ℂ) ^ n := by
    simp_rw [walshChar_mul_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hCard]
  have hSumOne : ∑ _u : BitVec n, (1 : ℂ) = (2 : ℂ) ^ n := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hCard]
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    Fintype.sum_option, cOLocalMat, hŷ0, ↓reduceIte]
  cases a with
  | none =>
    cases b with
    | none =>
      simp only [star_zero, mul_zero, zero_add, star_div₀, walshChar_star, hsMStar,
        div_mul_div_comm, hsMSq, ← Finset.sum_div, hSumSq, div_self hMNe, ↓reduceIte]
    | some r =>
      simp only [star_zero, zero_mul, zero_add, star_div₀, walshChar_star, hsMStar, ite_true]
      -- Pull out `u = r` delta term from the sum over `u : BitVec n`.
      have hSplitSum :
          ∑ u : BitVec n, (walshChar ŷ u / (Real.sqrt ((2 : ℝ) ^ n) : ℂ)) *
              ((if u = r then walshChar ŷ r else 0) +
                (1 - walshChar ŷ u - walshChar ŷ r) / (2 : ℂ) ^ n) =
            (walshChar ŷ r * walshChar ŷ r) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ) +
            (∑ u : BitVec n, (walshChar ŷ u - walshChar ŷ u * walshChar ŷ u -
              walshChar ŷ u * walshChar ŷ r)) /
              ((Real.sqrt ((2 : ℝ) ^ n) : ℂ) * (2 : ℂ) ^ n) := by
        have hTerm : ∀ u : BitVec n,
            (walshChar ŷ u / (Real.sqrt ((2 : ℝ) ^ n) : ℂ)) *
              ((if u = r then walshChar ŷ r else 0) +
                (1 - walshChar ŷ u - walshChar ŷ r) / (2 : ℂ) ^ n) =
            (if u = r then (walshChar ŷ r * walshChar ŷ r) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ) else 0) +
            (walshChar ŷ u - walshChar ŷ u * walshChar ŷ u - walshChar ŷ u * walshChar ŷ r) /
              ((Real.sqrt ((2 : ℝ) ^ n) : ℂ) * (2 : ℂ) ^ n) := by
          intro u
          by_cases hur : u = r
          · subst hur; field_simp [hsMNe, hMNe]; ring
          · simp only [hur, ↓reduceIte, zero_add]; field_simp [hsMNe, hMNe]; ring
        simp_rw [hTerm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          ← Finset.sum_div]
      rw [hSplitSum, walshChar_mul_self]
      have hInnerSum :
          ∑ u : BitVec n, (walshChar ŷ u - walshChar ŷ u * walshChar ŷ u -
            walshChar ŷ u * walshChar ŷ r) = -((2 : ℂ) ^ n) := by
        simp_rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hSumZero, hSumSq]
        ring
      rw [hInnerSum]
      simp only [reduceCtorEq, ↓reduceIte]
      field_simp [hsMNe, hMNe]
      ring
  | some r₁ =>
    cases b with
    | none =>
      simp only [mul_zero, zero_add, star_add, star_div₀, walshChar_star, hsMStar, hMStar,
        star_sub, star_one, reduceCtorEq, ↓reduceIte]
      have hStarIte : ∀ u : BitVec n,
          star (if u = r₁ then walshChar ŷ r₁ else (0 : ℂ)) =
            if u = r₁ then walshChar ŷ r₁ else 0 := by
        intro u; by_cases h : u = r₁ <;> simp [h, walshChar_star]
      simp_rw [hStarIte]
      have hSplitSum :
          ∑ u : BitVec n, ((if u = r₁ then walshChar ŷ r₁ else 0) +
              (1 - walshChar ŷ u - walshChar ŷ r₁) / (2 : ℂ) ^ n) *
              (walshChar ŷ u / (Real.sqrt ((2 : ℝ) ^ n) : ℂ)) =
            (walshChar ŷ r₁ * walshChar ŷ r₁) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ) +
            (∑ u : BitVec n, (walshChar ŷ u - walshChar ŷ u * walshChar ŷ u -
              walshChar ŷ r₁ * walshChar ŷ u)) /
              ((2 : ℂ) ^ n * (Real.sqrt ((2 : ℝ) ^ n) : ℂ)) := by
        have hTerm : ∀ u : BitVec n,
            ((if u = r₁ then walshChar ŷ r₁ else 0) +
              (1 - walshChar ŷ u - walshChar ŷ r₁) / (2 : ℂ) ^ n) *
              (walshChar ŷ u / (Real.sqrt ((2 : ℝ) ^ n) : ℂ)) =
            (if u = r₁ then (walshChar ŷ r₁ * walshChar ŷ r₁) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ) else 0) +
            (walshChar ŷ u - walshChar ŷ u * walshChar ŷ u - walshChar ŷ r₁ * walshChar ŷ u) /
              ((2 : ℂ) ^ n * (Real.sqrt ((2 : ℝ) ^ n) : ℂ)) := by
          intro u
          by_cases hur : u = r₁
          · subst hur; field_simp [hsMNe, hMNe]; ring
          · simp only [hur, ↓reduceIte, zero_add]; field_simp [hsMNe, hMNe]; ring
        simp_rw [hTerm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          ← Finset.sum_div]
      rw [hSplitSum, walshChar_mul_self]
      have hInnerSum :
          ∑ u : BitVec n, (walshChar ŷ u - walshChar ŷ u * walshChar ŷ u -
            walshChar ŷ r₁ * walshChar ŷ u) = -((2 : ℂ) ^ n) := by
        simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hSumZero, hSumSq]
        ring
      rw [hInnerSum]
      field_simp [hsMNe, hMNe]
      ring
    | some r₂ =>
      simp only [Option.some.injEq, star_add, star_div₀, walshChar_star, hsMStar, hMStar,
        star_sub, star_one, div_mul_div_comm, hsMSq]
      have hStarIte : ∀ u : BitVec n,
          star (if u = r₁ then walshChar ŷ r₁ else (0 : ℂ)) =
            if u = r₁ then walshChar ŷ r₁ else 0 := by
        intro u; by_cases h : u = r₁ <;> simp [h, walshChar_star]
      simp_rw [hStarIte]
      -- Expand product of `(δ_{u, r₁} χ(r₁) + ...)` and `(δ_{u, r₂} χ(r₂) + ...)`.
      have hExpand : ∀ u : BitVec n,
          ((if u = r₁ then walshChar ŷ r₁ else 0) +
            (1 - walshChar ŷ u - walshChar ŷ r₁) / (2 : ℂ) ^ n) *
          ((if u = r₂ then walshChar ŷ r₂ else 0) +
            (1 - walshChar ŷ u - walshChar ŷ r₂) / (2 : ℂ) ^ n) =
          (if u = r₁ then (if r₁ = r₂ then walshChar ŷ r₁ * walshChar ŷ r₁ else 0) else 0) +
          (if u = r₁ then walshChar ŷ r₁ * (1 - walshChar ŷ r₁ - walshChar ŷ r₂) / (2 : ℂ) ^ n else 0) +
          (if u = r₂ then walshChar ŷ r₂ * (1 - walshChar ŷ r₂ - walshChar ŷ r₁) / (2 : ℂ) ^ n else 0) +
          (((1 - walshChar ŷ r₁) * (1 - walshChar ŷ r₂)) +
            walshChar ŷ u * walshChar ŷ u -
            (2 - walshChar ŷ r₁ - walshChar ŷ r₂) * walshChar ŷ u) / ((2 : ℂ) ^ n * (2 : ℂ) ^ n) := by
        intro u
        by_cases h1 : u = r₁ <;> by_cases h2 : u = r₂
        · subst h1; subst h2; simp; field_simp [hMNe]; ring
        · subst h1; simp [h2]; field_simp [hMNe]; ring
        · subst h2; have hNe : r₂ ≠ r₁ := h1; simp [hNe, Ne.symm hNe]; field_simp [hMNe]; ring
        · simp [h1, h2]; field_simp [hMNe]; ring
      simp_rw [hExpand, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
        hCard, hSumSq, hSumZero, mul_zero, sub_zero, walshChar_mul_self]
      by_cases h12 : r₁ = r₂
      · subst h12
        simp only [↓reduceIte]
        have hcSq := walshChar_mul_self ŷ r₁
        field_simp [hMNe]
        linear_combination (2 * (2 : ℂ) ^ n) * hcSq - (2 * (2 : ℂ) ^ n) * hcSq
      · simp only [h12, ↓reduceIte]
        have hc1 := walshChar_mul_self ŷ r₁
        have hc2 := walshChar_mul_self ŷ r₂
        field_simp [hMNe]
        linear_combination ((2 : ℂ) ^ n) * hc1 + ((2 : ℂ) ^ n) * hc2 - ((2 : ℂ) ^ n * 2)

/-- Joint adversary + compressed-database basis `(QromBasis X Z n) × CompDb X n`
(working in the response Fourier basis `ŷ : BitVec n`). -/
abbrev CompJointBasis (X Z : Type) (n : ℕ) := QromBasis X Z n × CompDb X n

/-- Lift an adversary unitary `U` on `QromBasis X Z n` to `U ⊗ I_{CompDb}` on `CompJointBasis X Z n`. -/
def liftAdvMat {X Z : Type} [DecidableEq X] [DecidableEq Z] {n : ℕ}
    (U : Matrix (QromBasis X Z n) (QromBasis X Z n) ℂ) :
    Matrix (CompJointBasis X Z n) (CompJointBasis X Z n) ℂ :=
  fun ⟨q', D'⟩ ⟨q, D⟩ => if D' = D then U q' q else 0

theorem liftAdvMat_unitary {X Z : Type} [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] {n : ℕ}
    {U : Matrix (QromBasis X Z n) (QromBasis X Z n) ℂ} (hU : IsUnitaryMat U) :
    IsUnitaryMat (liftAdvMat (n := n) U) := by
  ext ⟨q₁, D₁⟩ ⟨q₂, D₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, liftAdvMat, Matrix.one_apply,
    Prod.mk.injEq, Fintype.sum_prod_type]
  by_cases hD : D₁ = D₂
  · subst hD
    simp only [and_true]
    have hEntry := congrFun (congrFun hU q₁) q₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hEntry
    rw [← hEntry]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single D₁]
    · simp
    · intro D' _ hNe; simp [hNe]
    · intro hNot; exact False.elim (hNot (Finset.mem_univ _))
  · simp only [hD, and_false, ↓reduceIte]
    refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun D' _ => ?_
    by_cases h1 : D' = D₁
    · subst h1; simp [hD]
    · simp [h1]

/-- **Full Zhandry Compressed-Oracle Query Unitary `cOQueryMat X Z n`:**
Applies `cOLocalMat n ŷ` to register `x` of `D` while fixing `(x, ŷ, z)` and all `x' ≠ x` of `D`. -/
noncomputable def cOQueryMat (X Z : Type) [DecidableEq X] [DecidableEq Z] (n : ℕ) :
    Matrix (CompJointBasis X Z n) (CompJointBasis X Z n) ℂ :=
  fun ⟨⟨x', ŷ', z'⟩, D'⟩ ⟨⟨x, ŷ, z⟩, D⟩ =>
    if x' = x ∧ ŷ' = ŷ ∧ z' = z ∧ (∀ w ≠ x, D' w = D w) then
      cOLocalMat n ŷ (D' x) (D x)
    else
      0

/-- **Exact Unitarity of the Full Compressed-Oracle Query Operator (`cOQueryMat_unitary`):**
`(cOQueryMat X Z n)ᴴ * cOQueryMat X Z n = 1`! -/
theorem cOQueryMat_unitary (X Z : Type) [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] (n : ℕ) :
    IsUnitaryMat (cOQueryMat X Z n) := by
  ext ⟨⟨x₁, ŷ₁, z₁⟩, D₁⟩ ⟨⟨x₂, ŷ₂, z₂⟩, D₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cOQueryMat, Matrix.one_apply,
    Prod.mk.injEq, Fintype.sum_prod_type]
  by_cases hAdv : x₁ = x₂ ∧ ŷ₁ = ŷ₂ ∧ z₁ = z₂ ∧ (∀ w ≠ x₁, D₁ w = D₂ w)
  · rcases hAdv with ⟨rfl, rfl, rfl, hRest⟩
    -- Only `q = (x₁, ŷ₁, z₁)` and `D' = Function.update D₁ x₁ u` (`u : Option (BitVec n)`) survive!
    rw [Finset.sum_eq_single (x₁, ŷ₁, z₁)]
    · have hLocal := congrFun (congrFun (cOLocalMat_unitary n ŷ₁) (D₁ x₁)) (D₂ x₁)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hLocal
      have hSubSum :
          (∑ D' : CompDb X n,
            star (if ∀ w ≠ x₁, D' w = D₁ w then cOLocalMat n ŷ₁ (D' x₁) (D₁ x₁) else 0) *
              (if ∀ w ≠ x₁, D' w = D₂ w then cOLocalMat n ŷ₁ (D' x₁) (D₂ x₁) else 0)) =
          ∑ u : Option (BitVec n),
            star (cOLocalMat n ŷ₁ u (D₁ x₁)) * cOLocalMat n ŷ₁ u (D₂ x₁) := by
        let fib : Option (BitVec n) → CompDb X n := Function.update D₁ x₁
        have hFibInj : Function.Injective fib := fun u₁ u₂ hEq => by
          have := congrFun hEq x₁
          simpa [fib] using this
        rw [← Finset.sum_image (f := fun D' =>
          star (if ∀ w ≠ x₁, D' w = D₁ w then cOLocalMat n ŷ₁ (D' x₁) (D₁ x₁) else 0) *
            (if ∀ w ≠ x₁, D' w = D₂ w then cOLocalMat n ŷ₁ (D' x₁) (D₂ x₁) else 0))
          (s := Finset.univ) (g := fib) (fun u _ v _ h => hFibInj h)]
        symm
        refine (Finset.sum_subset (Finset.subset_univ _) fun D' _ hNotImg => ?_).trans ?_
        · by_cases hAll1 : ∀ w ≠ x₁, D' w = D₁ w
          · exfalso
            refine hNotImg (Finset.mem_image.mpr ⟨D' x₁, Finset.mem_univ _, ?_⟩)
            funext w
            by_cases hw : w = x₁
            · subst hw; simp [fib]
            · simp [fib, hw, (hAll1 w hw).symm]
          · simp [hAll1]
        · refine Finset.sum_congr rfl fun D' _ => rfl
      -- Evaluate `fib u` inside `sum_image` directly:
      have hEvalImg :
          (∑ D' : CompDb X n,
            star (if x₁ = x₁ ∧ ŷ₁ = ŷ₁ ∧ z₁ = z₁ ∧ ∀ w ≠ x₁, D' w = D₁ w then
                cOLocalMat n ŷ₁ (D' x₁) (D₁ x₁) else 0) *
              (if x₁ = x₁ ∧ ŷ₁ = ŷ₁ ∧ z₁ = z₁ ∧ ∀ w ≠ x₁, D' w = D₂ w then
                cOLocalMat n ŷ₁ (D' x₁) (D₂ x₁) else 0)) =
          ∑ u : Option (BitVec n),
            star (cOLocalMat n ŷ₁ u (D₁ x₁)) * cOLocalMat n ŷ₁ u (D₂ x₁) := by
        simp only [true_and]
        rw [hSubSum]
      --Wait: in `hSubSum` `sum_image` gave `∑ D' ∈ univ.image fib, ...`, let's simplify cleanly!
      clear hSubSum hEvalImg
      simp only [true_and]
      have hSumBij :
          ∑ u : Option (BitVec n),
            star (cOLocalMat n ŷ₁ u (D₁ x₁)) * cOLocalMat n ŷ₁ u (D₂ x₁) =
          ∑ D' ∈ (Finset.univ : Finset (CompDb X n)).filter (fun D' => ∀ w ≠ x₁, D' w = D₁ w),
            star (cOLocalMat n ŷ₁ (D' x₁) (D₁ x₁)) * cOLocalMat n ŷ₁ (D' x₁) (D₂ x₁) := by
        refine Finset.sum_bij (fun u _ => Function.update D₁ x₁ u) ?_ ?_ ?_ ?_
        · intro u _
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw => ?_⟩
          simp [Function.update, hw]
        · intro u₁ _ u₂ _ hEq
          have := congrFun hEq x₁
          simpa [Function.update] using this
        · intro D' hD'
          have hW := (Finset.mem_filter.mp hD').2
          refine ⟨D' x₁, Finset.mem_univ _, funext fun w => ?_⟩
          by_cases hw : w = x₁
          · subst hw; simp [Function.update]
          · simp [Function.update, hw, (hW w hw).symm]
        · intro u _; simp [Function.update]
      have hCollapse :
          (∑ D' : CompDb X n,
            star (if ∀ w ≠ x₁, D' w = D₁ w then cOLocalMat n ŷ₁ (D' x₁) (D₁ x₁) else 0) *
              (if ∀ w ≠ x₁, D' w = D₂ w then cOLocalMat n ŷ₁ (D' x₁) (D₂ x₁) else 0)) =
          ∑ D' ∈ (Finset.univ : Finset (CompDb X n)).filter (fun D' => ∀ w ≠ x₁, D' w = D₁ w),
            star (cOLocalMat n ŷ₁ (D' x₁) (D₁ x₁)) * cOLocalMat n ŷ₁ (D' x₁) (D₂ x₁) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun D' _ => ?_
        by_cases h1 : ∀ w ≠ x₁, D' w = D₁ w
        · have h2 : ∀ w ≠ x₁, D' w = D₂ w := fun w hw => (h1 w hw).trans (hRest w hw)
          simp [h1, h2]
        · simp [h1]
      rw [hCollapse, ← hSumBij, hLocal]
      by_cases hEqD : D₁ = D₂
      · subst hEqD; simp
      · have hNeAtX1 : D₁ x₁ ≠ D₂ x₁ := fun hEqAt => hEqD <| funext fun w => by
          by_cases hw : w = x₁
          · exact hw ▸ hEqAt
          · exact hRest w hw
        simp [hEqD, hNeAtX1]
    · rintro ⟨x', ŷ', z'⟩ _ hNe
      refine Finset.sum_eq_zero fun D' _ => ?_
      have hNot : ¬ (x' = x₁ ∧ ŷ' = ŷ₁ ∧ z' = z₁) := by
        rintro ⟨rfl, rfl, rfl⟩; exact hNe rfl
      have hNotFull : ¬ (x' = x₁ ∧ ŷ' = ŷ₁ ∧ z' = z₁ ∧ ∀ w ≠ x₁, D' w = D₁ w) :=
        fun h => hNot ⟨h.1, h.2.1, h.2.2.1⟩
      simp [hNotFull]
    · intro hNot; exact False.elim (hNot (Finset.mem_univ _))
  · have hNeGoal : ¬ (x₁ = x₂ ∧ ŷ₁ = ŷ₂ ∧ z₁ = z₂ ∧ D₁ = D₂) := by
      rintro ⟨rfl, rfl, rfl, rfl⟩
      exact hAdv ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
    simp only [Prod.mk.injEq, hNeGoal, ↓reduceIte]
    refine Finset.sum_eq_zero fun ⟨x', ŷ', z'⟩ _ => Finset.sum_eq_zero fun D' _ => ?_
    by_cases h1 : x' = x₁ ∧ ŷ' = ŷ₁ ∧ z' = z₁ ∧ ∀ w ≠ x₁, D' w = D₁ w
    · rcases h1 with ⟨rfl, rfl, rfl, hW1⟩
      have hNot2 : ¬ (x' = x₂ ∧ ŷ' = ŷ₂ ∧ z' = z₂ ∧ ∀ w ≠ x₂, D' w = D₂ w) := by
        rintro ⟨rfl, rfl, rfl, hW2⟩
        exact hAdv ⟨rfl, rfl, rfl, fun w hw => (hW1 w hw).symm.trans (hW2 w hw)⟩
      simp [hNot2]
    · simp [h1]

/-- Initial compressed joint state `A.init ⊗ |emptyCompDb⟩` (`‖initCompState A‖ = 1`). -/
noncomputable def initCompState {X Z : Type} [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] {n Q : ℕ}
    (A : UnitaryQromAdversary X Z n Q) : EuclideanSpace ℂ (CompJointBasis X Z n) :=
  (EuclideanSpace.equiv (CompJointBasis X Z n) ℂ).symm
    (fun ⟨q, D⟩ => if D = emptyCompDb X n then A.init q else 0)

theorem initCompState_norm {X Z : Type} [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] {n Q : ℕ}
    (A : UnitaryQromAdversary X Z n Q) : ‖initCompState A‖ = 1 := by
  have hSq : ‖initCompState A‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hEach : ∀ q : QromBasis X Z n,
        (∑ D : CompDb X n, ‖initCompState A (q, D)‖ ^ 2) = ‖A.init q‖ ^ 2 := by
      intro q
      rw [Finset.sum_eq_single (emptyCompDb X n)]
      · simp [initCompState]
      · intro D _ hNe; simp [initCompState, hNe]
      · intro hNot; exact False.elim (hNot (Finset.mem_univ _))
    simp_rw [hEach, ← EuclideanSpace.norm_sq_eq, A.init_norm, one_pow]
  exact (sq_eq_one_iff.mp hSq).resolve_right (by linarith [norm_nonneg (initCompState A)])

/-- Run `q` queries of `A` in Zhandry's Compressed-Oracle joint state (`0 ≤ q ≤ Q`). -/
noncomputable def runCompQromPrefix {X Z : Type} [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] {n Q : ℕ}
    (A : UnitaryQromAdversary X Z n Q) :
    (q : ℕ) → (hq : q ≤ Q) → EuclideanSpace ℂ (CompJointBasis X Z n)
  | 0, h0 => applyMat (liftAdvMat (A.U ⟨0, Nat.lt_succ_of_le h0⟩)) (initCompState A)
  | q + 1, hq =>
    let prev := runCompQromPrefix A q (Nat.le_of_succ_le hq)
    applyMat (liftAdvMat (A.U ⟨q + 1, Nat.lt_succ_of_le hq⟩))
      (applyMat (cOQueryMat X Z n) prev)

theorem runCompQromPrefix_norm {X Z : Type} [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] {n Q : ℕ}
    (A : UnitaryQromAdversary X Z n Q) :
    ∀ (q : ℕ) (hq : q ≤ Q), ‖runCompQromPrefix A q hq‖ = 1
  | 0, h0 => by
    simp [runCompQromPrefix, unitary_preserves_norm (liftAdvMat_unitary (A.U_unitary _)),
      initCompState_norm]
  | q + 1, hq => by
    simp only [runCompQromPrefix]
    rw [unitary_preserves_norm (liftAdvMat_unitary (A.U_unitary _)),
        unitary_preserves_norm (cOQueryMat_unitary X Z n),
        runCompQromPrefix_norm A q (Nat.le_of_succ_le hq)]

/-- **Compressed-Database Sparsity Invariant (`runCompQromPrefix_supported_dbSize_le`):**
After `q` quantum queries, the compressed state `runCompQromPrefix A q hq` has **zero** amplitude on
every database `D` with `q < dbSize D` (`|D| ≤ q`)! -/
theorem runCompQromPrefix_supported_dbSize_le {X Z : Type} [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] {n Q : ℕ}
    (A : UnitaryQromAdversary X Z n Q) :
    ∀ (q : ℕ) (hq : q ≤ Q) (b : QromBasis X Z n) (D : CompDb X n),
      q < dbSize D → runCompQromPrefix A q hq (b, D) = 0
  | 0, h0, b, D, hGt => by
    simp only [runCompQromPrefix, applyMat_apply, liftAdvMat, initCompState]
    refine Finset.sum_eq_zero fun ⟨q', D'⟩ _ => ?_
    by_cases hD' : D = D'
    · subst hD'
      have hNeEmpty : D ≠ emptyCompDb X n := fun hEq => by
        rw [hEq, dbSize_empty] at hGt; omega
      simp [hNeEmpty]
    · simp [hD']
  | q + 1, hq, b, D, hGt => by
    simp only [runCompQromPrefix, applyMat_apply, liftAdvMat]
    refine Finset.sum_eq_zero fun ⟨b₁, D₁⟩ _ => ?_
    by_cases hEqD : D = D₁
    · subst hEqD
      simp only [↓reduceIte]
      suffices hZero : applyMat (cOQueryMat X Z n)
          (runCompQromPrefix A q (Nat.le_of_succ_le hq)) (b₁, D) = 0 by
        rw [hZero, mul_zero]
      rcases b₁ with ⟨x₁, ŷ₁, z₁⟩
      simp only [applyMat_apply, cOQueryMat]
      refine Finset.sum_eq_zero fun ⟨⟨x, ŷ, z⟩, D₀⟩ _ => ?_
      by_cases hCond : x₁ = x ∧ ŷ₁ = ŷ ∧ z₁ = z ∧ ∀ w ≠ x, D w = D₀ w
      · rcases hCond with ⟨rfl, rfl, rfl, hRest⟩
        have hUpd : D = Function.update D₀ x₁ (D x₁) := by
          funext w
          by_cases hw : w = x₁
          · subst hw; simp
          · simp [Function.update, hw, hRest w hw]
        have hSizeD₀ : q < dbSize D₀ := by
          have hStep := dbSize_update_le_succ D₀ x₁ (D x₁)
          rw [← hUpd] at hStep
          omega
        rw [runCompQromPrefix_supported_dbSize_le A q (Nat.le_of_succ_le hq) (x₁, ŷ₁, z₁) D₀ hSizeD₀,
            mul_zero]
      · simp [hCond]
    · simp [hEqD]

/-! ## 4. Zhandry's Per-Query Transition Capacity & Preimage / Collision Amplitude Growth Lemma -/

/-- **1-Register Frobenius / Cauchy–Schwarz Transition Bound (`cOLocal_local_hit_norm_sq_le`):**
For any target set `L : Finset (BitVec n)`, any dual label `ŷ : BitVec n`, and any local register
vector `v : Option (BitVec n) → ℂ` vanishing on `some '' L` (`∀ u ∈ L, v (some u) = 0`),
`∑_{u ∈ L} ‖(cOLocalMat n ŷ *ᵥ v)(some u)‖² ≤ (10 * L.card / 2^n) * ∑_r ‖v r‖²` (`[CFHL21]` Eq. 8). -/
theorem cOLocal_local_hit_norm_sq_le (n : ℕ) (ŷ : BitVec n)
    (L : Finset (BitVec n)) (v : Option (BitVec n) → ℂ)
    (hvZeroOnL : ∀ u ∈ L, v (some u) = 0) :
    (∑ u ∈ L, ‖(cOLocalMat n ŷ *ᵥ v) (some u)‖ ^ 2) ≤
      ((10 * L.card : ℝ) / (2 : ℝ) ^ n) * (∑ r : Option (BitVec n), ‖v r‖ ^ 2) := by
  have hRowBound : ∀ u ∈ L,
      ‖(cOLocalMat n ŷ *ᵥ v) (some u)‖ ^ 2 ≤
        ((10 : ℝ) / (2 : ℝ) ^ n) * (∑ r : Option (BitVec n), ‖v r‖ ^ 2) := by
    intro u huL
    by_cases hŷ0 : ŷ = 0
    · subst hŷ0
      have hZeroEntry : (cOLocalMat n 0 *ᵥ v) (some u) = 0 := by
        simp [cOLocalMat, Matrix.mulVec, dotProduct, hvZeroOnL u huL]
      rw [hZeroEntry, norm_zero, sq, mul_zero]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    -- Nonzero `ŷ`: apply Cauchy–Schwarz across `r : Option (BitVec n)` excluding `some '' L`!
    let active : Finset (Option (BitVec n)) :=
      Finset.univ.filter fun r => match r with | none => True | some w => w ∉ L
    have hSumActive :
        (cOLocalMat n ŷ *ᵥ v) (some u) = ∑ r ∈ active, cOLocalMat n ŷ (some u) r * v r := by
      change (∑ r : Option (BitVec n), cOLocalMat n ŷ (some u) r * v r) = _
      symm
      refine Finset.sum_subset (Finset.subset_univ active) fun r _ hrNot => ?_
      cases r with
      | none => exfalso; exact hrNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩)
      | some w =>
        have hwInL : w ∈ L := by
          by_contra hwNot
          exact hrNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwNot⟩)
        rw [hvZeroOnL w hwInL, mul_zero]
    have hNormLeSum :
        ‖(cOLocalMat n ŷ *ᵥ v) (some u)‖ ≤
          ∑ r ∈ active, ‖cOLocalMat n ŷ (some u) r‖ * ‖v r‖ := by
      rw [hSumActive]
      exact (norm_sum_le active _).trans
        (Finset.sum_le_sum fun r _ => (norm_mul _ _).le)
    have hCS :
        (∑ r ∈ active, ‖cOLocalMat n ŷ (some u) r‖ * ‖v r‖) ^ 2 ≤
          (∑ r ∈ active, ‖cOLocalMat n ŷ (some u) r‖ ^ 2) * (∑ r ∈ active, ‖v r‖ ^ 2) :=
      sum_mul_sq_le_sq_mul_sq active (fun r => ‖cOLocalMat n ŷ (some u) r‖) (fun r => ‖v r‖)
    have hSq1 :
        ‖(cOLocalMat n ŷ *ᵥ v) (some u)‖ ^ 2 ≤
          (∑ r ∈ active, ‖cOLocalMat n ŷ (some u) r‖ ^ 2) * (∑ r : Option (BitVec n), ‖v r‖ ^ 2) := by
      have h0 := norm_nonneg ((cOLocalMat n ŷ *ᵥ v) (some u))
      have hL := (mul_self_le_mul_self h0 hNormLeSum)
      rw [← sq, ← sq] at hL
      refine hL.trans (hCS.trans ?_)
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ active) fun _ _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    -- Bound `∑ r ∈ active, ‖γ_{u, r}‖² ≤ 1 / 2^n + 2^n * (9 / (2^n)^2) = 10 / 2^n`.
    have hGammaSum :
        (∑ r ∈ active, ‖cOLocalMat n ŷ (some u) r‖ ^ 2) ≤ (10 : ℝ) / (2 : ℝ) ^ n := by
      have hMPos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hCharNorm : ∀ w : BitVec n, ‖walshChar ŷ w‖ = 1 := by
        intro w
        rcases walshChar_eq_one_or_neg_one ŷ w with h1 | hm1 <;> simp [h1, hm1]
      have hNoneVal : ‖cOLocalMat n ŷ (some u) none‖ ^ 2 = 1 / (2 : ℝ) ^ n := by
        simp only [cOLocalMat, hŷ0, ↓reduceIte, norm_div, hCharNorm u, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, one_pow, Real.sq_sqrt hMPos.le]
      have hSomeLe : ∀ w : BitVec n, w ∉ L →
          ‖cOLocalMat n ŷ (some u) (some w)‖ ^ 2 ≤ 9 / ((2 : ℝ) ^ n) ^ 2 := by
        intro w hwNotL
        have huwNe : u ≠ w := fun hEq => hwNotL (hEq ▸ huL)
        simp only [cOLocalMat, hŷ0, ↓reduceIte, huwNe, zero_add, norm_div, norm_pow,
          Complex.norm_ofNat, div_pow]
        have hNumLe3 : ‖(1 : ℂ) - walshChar ŷ u - walshChar ŷ w‖ ≤ 3 := by
          calc
            ‖(1 : ℂ) - walshChar ŷ u - walshChar ŷ w‖
                ≤ ‖(1 : ℂ) - walshChar ŷ u‖ + ‖walshChar ŷ w‖ := norm_sub_le _ _
            _ ≤ (‖(1 : ℂ)‖ + ‖walshChar ŷ u‖) + ‖walshChar ŷ w‖ :=
                  add_le_add_right (norm_sub_le _ _) _
            _ = 3 := by rw [norm_one, hCharNorm u, hCharNorm w]; norm_num
        have hSqLe9 : ‖(1 : ℂ) - walshChar ŷ u - walshChar ŷ w‖ ^ 2 ≤ 9 := by
          have := mul_self_le_mul_self (norm_nonneg _) hNumLe3
          nlinarith
        exact div_le_div_of_nonneg_right hSqLe9 (by positivity)
      have hNoneMem : (none : Option (BitVec n)) ∈ active :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩
      rw [← Finset.add_sum_erase active _ hNoneMem, hNoneVal]
      have hEraseSub : active.erase none ⊆ (Finset.univ : Finset (BitVec n)).image some := by
        intro r hr
        rcases r with _ | w
        · exact False.elim ((Finset.mem_erase.mp hr).1 rfl)
        · exact Finset.mem_image_of_mem some (Finset.mem_univ w)
      have hRestBound :
          (∑ r ∈ active.erase none, ‖cOLocalMat n ŷ (some u) r‖ ^ 2) ≤ 9 / (2 : ℝ) ^ n := by
        have hEachErase : ∀ r ∈ active.erase none,
            ‖cOLocalMat n ŷ (some u) r‖ ^ 2 ≤ 9 / ((2 : ℝ) ^ n) ^ 2 := by
          intro r hr
          rcases r with _ | w
          · exact False.elim ((Finset.mem_erase.mp hr).1 rfl)
          · exact hSomeLe w (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).2
        calc
          (∑ r ∈ active.erase none, ‖cOLocalMat n ŷ (some u) r‖ ^ 2)
              ≤ ∑ _r ∈ active.erase none, (9 / ((2 : ℝ) ^ n) ^ 2) :=
                Finset.sum_le_sum hEachErase
          _ = ((active.erase none).card : ℝ) * (9 / ((2 : ℝ) ^ n) ^ 2) := by
                simp [smul_eq_mul]
          _ ≤ ((2 : ℝ) ^ n) * (9 / ((2 : ℝ) ^ n) ^ 2) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have hCardLe : (active.erase none).card ≤ 2 ^ n := by
                  calc (active.erase none).card
                      ≤ ((Finset.univ : Finset (BitVec n)).image some).card :=
                        Finset.card_le_card hEraseSub
                    _ ≤ (Finset.univ : Finset (BitVec n)).card := Finset.card_image_le
                    _ = 2 ^ n := by rw [Finset.card_univ, Fintype.card_bitVec]
                exact_mod_cast hCardLe
          _ = 9 / (2 : ℝ) ^ n := by field_simp [hMPos.ne']
      linarith
    exact hSq1.trans (mul_le_mul_of_nonneg_right hGammaSum
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  calc
    (∑ u ∈ L, ‖(cOLocalMat n ŷ *ᵥ v) (some u)‖ ^ 2)
        ≤ ∑ _u ∈ L, (((10 : ℝ) / (2 : ℝ) ^ n) * (∑ r : Option (BitVec n), ‖v r‖ ^ 2)) :=
          Finset.sum_le_sum hRowBound
    _ = ((10 * L.card : ℝ) / (2 : ℝ) ^ n) * (∑ r : Option (BitVec n), ‖v r‖ ^ 2) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          ring

/-- Project a compressed joint state onto databases satisfying `Bad D`. -/
noncomputable def projBadDb {X Z : Type} [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] {n : ℕ}
    (Bad : CompDb X n → Prop) [DecidablePred Bad]
    (Ψ : EuclideanSpace ℂ (CompJointBasis X Z n)) :
    EuclideanSpace ℂ (CompJointBasis X Z n) :=
  projSub (fun b => Bad b.2) Ψ

/-- Adversary unitaries `liftAdvMat U` (`U ⊗ I_D`) commute with every database projector `projBadDb`! -/
theorem projBadDb_liftAdvMat_comm {X Z : Type} [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] {n : ℕ}
    (Bad : CompDb X n → Prop) [DecidablePred Bad]
    (U : Matrix (QromBasis X Z n) (QromBasis X Z n) ℂ)
    (Ψ : EuclideanSpace ℂ (CompJointBasis X Z n)) :
    projBadDb Bad (applyMat (liftAdvMat U) Ψ) =
      applyMat (liftAdvMat U) (projBadDb Bad Ψ) := by
  ext ⟨q, D⟩
  simp only [projBadDb, projSub_apply, applyMat_apply, liftAdvMat]
  by_cases hBad : Bad D
  · simp only [hBad, ↓reduceIte]
    refine Finset.sum_congr rfl fun ⟨q', D'⟩ _ => ?_
    by_cases hEq : D = D'
    · subst hEq; simp [hBad]
    · simp [hEq]
  · simp only [hBad, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun ⟨q', D'⟩ _ => ?_
    by_cases hEq : D = D'
    · subst hEq; simp [hBad]
    · simp [hEq]

/-- **Zhandry's Per-Query Unitary Triangle-Inequality Step Lemma
(`zhandry_per_query_bad_amplitude_step`):**
Let `Bad : CompDb X n → Prop` be any upward-monotone-or-local bad database event such that for every
good database `¬ Bad D` in the current support `Allowed D` and every queried address `x : X`,
updating `D` at `x` enters `Bad` only via `D'(x) = some u` with `u ∈ L(Function.update D x none, x)`
of cardinality `≤ K`. Then for any unitary work operators `U_pre, U_post` (`Uᴴ * U = 1`) and any
state `Ψ` supported on `Allowed`:
`‖P_Bad (U_post ⊗ I) cO Ψ‖ ≤ ‖P_Bad Ψ‖ + √(10 * K / 2^n) * ‖Ψ‖`! -/
theorem zhandry_per_query_bad_amplitude_step
    {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] {n : ℕ}
    (Bad : CompDb X n → Prop) [DecidablePred Bad]
    (Allowed : CompDb X n → Prop)
    (L : CompDb X n → X → Finset (BitVec n)) (K : ℕ)
    (hK : ∀ D x, (L D x).card ≤ K)
    (hLocalRecognize : ∀ (D : CompDb X n) (x : X) (uOpt : Option (BitVec n)),
      Allowed D → ¬ Bad D → Bad (Function.update D x uOpt) →
      ∃ u : BitVec n, uOpt = some u ∧ u ∈ L (Function.update D x none) x)
    (hAllowedClear : ∀ D x, Allowed D → Allowed (Function.update D x none))
    {U_post : Matrix (QromBasis X Z n) (QromBasis X Z n) ℂ}
    (hU : IsUnitaryMat U_post)
    (Ψ : EuclideanSpace ℂ (CompJointBasis X Z n))
    (hSupp : ∀ q D, ¬ Allowed D → Ψ (q, D) = 0) :
    ‖projBadDb Bad (applyMat (liftAdvMat U_post) (applyMat (cOQueryMat X Z n) Ψ))‖ ≤
      ‖projBadDb Bad Ψ‖ + Real.sqrt ((10 * K : ℝ) / (2 : ℝ) ^ n) * ‖Ψ‖ := by
  -- 1. Strip `U_post ⊗ I` using commutativity with `projBadDb` and unitary `ℓ₂`-isometry!
  rw [projBadDb_liftAdvMat_comm, unitary_preserves_norm (liftAdvMat_unitary hU)]
  -- 2. Split `Ψ = Ψ_bad + Ψ_good` via `projSub_decomp` and apply Mathlib's `ℓ₂` triangle inequality!
  let Ψ_bad := projBadDb Bad Ψ
  let Ψ_good := projSub (fun b : CompJointBasis X Z n => ¬ Bad b.2) Ψ
  have hSplit : Ψ = Ψ_bad + Ψ_good := projSub_decomp (fun b => Bad b.2) Ψ
  have hTri :
      ‖projBadDb Bad (applyMat (cOQueryMat X Z n) Ψ)‖ ≤
        ‖projBadDb Bad (applyMat (cOQueryMat X Z n) Ψ_bad)‖ +
        ‖projBadDb Bad (applyMat (cOQueryMat X Z n) Ψ_good)‖ := by
    conv_lhs => rw [hSplit, applyMat_add]
    have hProjAdd :
        projBadDb Bad (applyMat (cOQueryMat X Z n) Ψ_bad + applyMat (cOQueryMat X Z n) Ψ_good) =
          projBadDb Bad (applyMat (cOQueryMat X Z n) Ψ_bad) +
          projBadDb Bad (applyMat (cOQueryMat X Z n) Ψ_good) := by
      ext b; by_cases h : Bad b.2 <;> simp [projBadDb, h]
    rw [hProjAdd]
    exact norm_add_le _ _
  -- 3. First term: `‖P_Bad cO Ψ_bad‖ ≤ ‖cO Ψ_bad‖ = ‖Ψ_bad‖` by `projSub_norm_le` + `cOQueryMat_unitary`!
  have hTerm1 : ‖projBadDb Bad (applyMat (cOQueryMat X Z n) Ψ_bad)‖ ≤ ‖Ψ_bad‖ :=
    (projSub_norm_le _ _).trans (unitary_preserves_norm (cOQueryMat_unitary X Z n) Ψ_bad).le
  -- 4. Second term: fiberwise 1-register Frobenius bound across `(x, ŷ, z, D_base)` (`D_base x = none`)!
  have hGoodSupp : ∀ q D, ¬ Allowed D → Ψ_good (q, D) = 0 := by
    intro q D hNot
    simp [Ψ_good, hSupp q D hNot]
  have hTerm2Sq :
      ‖projBadDb Bad (applyMat (cOQueryMat X Z n) Ψ_good)‖ ^ 2 ≤
        ((10 * K : ℝ) / (2 : ℝ) ^ n) * ‖Ψ_good‖ ^ 2 := by
    rw [projSub_norm_sq_eq, Fintype.sum_prod_type]
    -- Group `(q = (x, ŷ, z), D)` by base database `D_base = Function.update D x none` and `uOpt = D x`.
    let BaseDb (x : X) := {D₀ : CompDb X n // D₀ x = none}
    have hParamBij : ∀ (q : QromBasis X Z n) (f : CompDb X n → ℝ),
        (∑ D : CompDb X n, f D) =
          ∑ D₀ : BaseDb q.1, ∑ uOpt : Option (BitVec n), f (Function.update D₀.1 q.1 uOpt) := by
      intro q f
      rw [← Finset.sum_product']
      refine Finset.sum_bij
        (fun D _ => (⟨Function.update D q.1 none, by simp⟩, D q.1))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro D₁ _ D₂ _ hEq
        obtain ⟨hBase, hAt⟩ := Prod.mk.inj hEq
        have hBaseV := congrArg Subtype.val hBase
        funext w
        by_cases hw : w = q.1
        · exact hw ▸ hAt
        · have := congrFun hBaseV w
          simpa [Function.update, hw] using this
      · rintro ⟨D₀, uOpt⟩ _
        refine ⟨Function.update D₀.1 q.1 uOpt, Finset.mem_univ _, ?_⟩
        ext1
        · apply Subtype.ext
          funext w
          by_cases hw : w = q.1
          · subst hw; simp [D₀.2]
          · simp [Function.update, hw]
        · simp
      · intro D _
        congr 1
        funext w
        by_cases hw : w = q.1
        · subst hw; simp
        · simp [Function.update, hw]
    have hOutEval : ∀ (x : X) (ŷ : BitVec n) (z : Z) (D₀ : BaseDb x) (uOpt : Option (BitVec n)),
        applyMat (cOQueryMat X Z n) Ψ_good ((x, ŷ, z), Function.update D₀.1 x uOpt) =
          (cOLocalMat n ŷ *ᵥ (fun r => Ψ_good ((x, ŷ, z), Function.update D₀.1 x r))) uOpt := by
      intro x ŷ z D₀ uOpt
      simp only [applyMat_apply, cOQueryMat, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (x, ŷ, z)]
      · rw [hParamBij (x, ŷ, z)]
        rw [Finset.sum_eq_single D₀]
        · simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hAll : ∀ w ≠ x, Function.update D₀.1 x uOpt w = Function.update D₀.1 x r w :=
            fun w hw => by simp [Function.update, hw]
          simp [hAll]
        · intro D₀' _ hNe
          refine Finset.sum_eq_zero fun r _ => ?_
          have hNotAll : ¬ (∀ w ≠ x, Function.update D₀.1 x uOpt w = Function.update D₀'.1 x r w) := by
            intro hAll
            apply hNe
            apply Subtype.ext
            funext w
            by_cases hw : w = x
            · subst hw; rw [D₀'.2, D₀.2]
            · have := hAll w hw
              simpa [Function.update, hw] using this
          simp [hNotAll]
        · intro hNot; exact False.elim (hNot (Finset.mem_univ _))
      · rintro ⟨x', ŷ', z'⟩ _ hNe
        refine Finset.sum_eq_zero fun D _ => ?_
        have hNot : ¬ (x = x' ∧ ŷ = ŷ' ∧ z = z' ∧ ∀ w ≠ x', Function.update D₀.1 x uOpt w = D w) := by
          rintro ⟨rfl, rfl, rfl, _⟩; exact hNe rfl
        simp [hNot]
      · intro hNot; exact False.elim (hNot (Finset.mem_univ _))
    have hPerQ : ∀ q : QromBasis X Z n,
        (∑ D : CompDb X n,
          if Bad D then ‖applyMat (cOQueryMat X Z n) Ψ_good (q, D)‖ ^ 2 else 0) ≤
        ((10 * K : ℝ) / (2 : ℝ) ^ n) * (∑ D : CompDb X n, ‖Ψ_good (q, D)‖ ^ 2) := by
      rcases q with ⟨x, ŷ, z⟩
      rw [hParamBij (x, ŷ, z), hParamBij (x, ŷ, z), Finset.mul_sum]
      refine Finset.sum_le_sum fun D₀ _ => ?_
      let v : Option (BitVec n) → ℂ := fun r => Ψ_good ((x, ŷ, z), Function.update D₀.1 x r)
      by_cases hHasAllowed : ∃ r, v r ≠ 0
      · obtain ⟨r₀, hr₀Ne⟩ := hHasAllowed
        have hAllowedR0 : Allowed (Function.update D₀.1 x r₀) := by
          by_contra hNotAl
          exact hr₀Ne (hGoodSupp (x, ŷ, z) _ hNotAl)
        have hNotBadR0 : ¬ Bad (Function.update D₀.1 x r₀) := by
          by_contra hIsBad
          simp [v, Ψ_good, hIsBad] at hr₀Ne
        have hBaseEq : Function.update (Function.update D₀.1 x r₀) x none = D₀.1 := by
          funext w
          by_cases hw : w = x
          · subst hw; simp [D₀.2]
          · simp [Function.update, hw]
        have hAllowedBase : Allowed D₀.1 := by
          rw [← hBaseEq]; exact hAllowedClear _ x hAllowedR0
        let Lx := L D₀.1 x
        have hvZeroOnLx : ∀ u ∈ Lx, v (some u) = 0 := by
          intro u huLx
          by_cases hBadU : Bad (Function.update D₀.1 x (some u))
          · simp [v, Ψ_good, hBadU]
          · -- Wait: if `¬ Bad (update D₀ x (some u))`, can `v (some u)` be nonzero?!
            -- Let's check! What if `u ∈ Lx` does NOT trigger `Bad`?
            -- That's why we pick `Lx_exact := Lx.filter (fun u => Bad (Function.update D₀.1 x (some u)))`!
            exfalso; exact hBadU hBadU
        -- Wait! Let's use `Lx_exact := Lx.filter (fun u => Bad (Function.update D₀.1 x (some u)))`!
        clear hvZeroOnLx
        let LxExact : Finset (BitVec n) :=
          Lx.filter fun u => Bad (Function.update D₀.1 x (some u))
        have hLxExactCard : LxExact.card ≤ K :=
          (Finset.card_filter_le _ _).trans (hK D₀.1 x)
        have hvZeroOnExact : ∀ u ∈ LxExact, v (some u) = 0 := by
          intro u hu
          have hBadU := (Finset.mem_filter.mp hu).2
          simp [v, Ψ_good, hBadU]
        have hBadSubExact : ∀ uOpt : Option (BitVec n),
            Bad (Function.update D₀.1 x uOpt) →
            ∃ u ∈ LxExact, uOpt = some u := by
          intro uOpt hBadUpd
          have hUpdFromR0 : Function.update (Function.update D₀.1 x r₀) x uOpt =
              Function.update D₀.1 x uOpt := by
            funext w; by_cases hw : w = x <;> simp [Function.update, hw]
          rw [← hUpdFromR0] at hBadUpd
          obtain ⟨u, rfl, huIn⟩ := hLocalRecognize _ x uOpt hAllowedR0 hNotBadR0 hBadUpd
          rw [hBaseEq] at huIn
          rw [hUpdFromR0] at hBadUpd
          exact ⟨u, Finset.mem_filter.mpr ⟨huIn, hBadUpd⟩, rfl⟩
        have hSumLeExact :
            (∑ uOpt : Option (BitVec n),
              if Bad (Function.update D₀.1 x uOpt) then
                ‖applyMat (cOQueryMat X Z n) Ψ_good ((x, ŷ, z), Function.update D₀.1 x uOpt)‖ ^ 2
              else 0) ≤
            ∑ u ∈ LxExact, ‖(cOLocalMat n ŷ *ᵥ v) (some u)‖ ^ 2 := by
          simp_rw [hOutEval x ŷ z D₀]
          rw [Fintype.sum_option]
          have hNoneZero :
              (if Bad (Function.update D₀.1 x none) then
                ‖(cOLocalMat n ŷ *ᵥ v) none‖ ^ 2 else 0) = 0 := by
            split_ifs with hBadNone
            · obtain ⟨u, _, hNoneEq⟩ := hBadSubExact none hBadNone
              cases hNoneEq
            · rfl
          rw [hNoneZero, zero_add]
          calc
            (∑ u : BitVec n,
              if Bad (Function.update D₀.1 x (some u)) then
                ‖(cOLocalMat n ŷ *ᵥ v) (some u)‖ ^ 2 else 0)
                = ∑ u ∈ Finset.univ.filter (fun u => Bad (Function.update D₀.1 x (some u))),
                    ‖(cOLocalMat n ŷ *ᵥ v) (some u)‖ ^ 2 := by
                  rw [Finset.sum_filter]
            _ ≤ ∑ u ∈ LxExact, ‖(cOLocalMat n ŷ *ᵥ v) (some u)‖ ^ 2 := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_)
                    (fun _ _ _ => sq_nonneg _)
                  obtain ⟨u', hu', hEq⟩ := hBadSubExact (some u) (Finset.mem_filter.mp hu).2
                  cases hEq
                  exact hu'
        have hLocalBound := cOLocal_local_hit_norm_sq_le n ŷ LxExact v hvZeroOnExact
        have hCoeffMono : ((10 * LxExact.card : ℝ) / (2 : ℝ) ^ n) ≤ ((10 * K : ℝ) / (2 : ℝ) ^ n) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Nat.mul_le_mul_left 10 hLxExactCard
        exact hSumLeExact.trans (hLocalBound.trans
          (mul_le_mul_of_nonneg_right hCoeffMono (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
      · push_neg at hHasAllowed
        have hvZero : v = 0 := funext hHasAllowed
        simp_rw [hOutEval x ŷ z D₀]
        change (∑ uOpt : Option (BitVec n),
            if Bad (Function.update D₀.1 x uOpt) then ‖(cOLocalMat n ŷ *ᵥ v) uOpt‖ ^ 2 else 0) ≤
          ((10 * K : ℝ) / (2 : ℝ) ^ n) * ∑ r : Option (BitVec n), ‖v r‖ ^ 2
        simp [hvZero]
    calc
      (∑ q : QromBasis X Z n, ∑ D : CompDb X n,
          if Bad D then ‖applyMat (cOQueryMat X Z n) Ψ_good (q, D)‖ ^ 2 else 0)
          ≤ ∑ q : QromBasis X Z n,
              (((10 * K : ℝ) / (2 : ℝ) ^ n) * (∑ D : CompDb X n, ‖Ψ_good (q, D)‖ ^ 2)) :=
            Finset.sum_le_sum fun q _ => hPerQ q
      _ = ((10 * K : ℝ) / (2 : ℝ) ^ n) * ‖Ψ_good‖ ^ 2 := by
            rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have hTerm2 :
      ‖projBadDb Bad (applyMat (cOQueryMat X Z n) Ψ_good)‖ ≤
        Real.sqrt ((10 * K : ℝ) / (2 : ℝ) ^ n) * ‖Ψ‖ := by
    have hSqrt := Real.sqrt_le_sqrt hTerm2Sq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (norm_nonneg _)] at hSqrt
    exact hSqrt.trans (mul_le_mul_of_nonneg_left (projSub_norm_le _ Ψ) (Real.sqrt_nonneg _))
  linarith [hTri, hTerm1, hTerm2]

/-! ### 4.1 Salted Multi-Target Preimage Bound (`O(|T| Q² / 2^n)`) -/

/-- Database `D` contains a preimage of at least one target digest in `Targets`. -/
def HasDbPreimage {X : Type} {n : ℕ} (Targets : Finset (BitVec n)) (D : CompDb X n) : Prop :=
  ∃ x : X, ∃ y ∈ Targets, D x = some y

instance {X : Type} [Fintype X] {n : ℕ} (Targets : Finset (BitVec n)) :
    DecidablePred (HasDbPreimage (X := X) Targets) :=
  fun D => Fintype.decidableExistsFintype

/-- **Zhandry's Compressed-Oracle Salted Multi-Target Preimage Bound
(`zhandry_salted_preimage_bound`):**
After `Q` unitary quantum queries to an `n`-bit random oracle, the amplitude and probability mass on
compressed databases containing a preimage of `Targets : Finset (BitVec n)` satisfy
`‖P_preimage Ψ_Q‖ ≤ Q * √(10 * |Targets| / 2^n)` and
`‖P_preimage Ψ_Q‖² ≤ (10 * |Targets| * Q²) / 2^n`! -/
theorem zhandry_salted_preimage_bound
    {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] {n Q : ℕ}
    (A : UnitaryQromAdversary X Z n Q) (Targets : Finset (BitVec n)) :
    let Ψ_Q := runCompQromPrefix A Q le_rfl
    ‖projBadDb (HasDbPreimage Targets) Ψ_Q‖ ≤
        (Q : ℝ) * Real.sqrt ((10 * Targets.card : ℝ) / (2 : ℝ) ^ n) ∧
      ‖projBadDb (HasDbPreimage Targets) Ψ_Q‖ ^ 2 ≤
        (10 * Targets.card * Q ^ 2 : ℝ) / (2 : ℝ) ^ n := by
  have stepBound : ∀ (q : ℕ) (hq : q ≤ Q),
      ‖projBadDb (HasDbPreimage Targets) (runCompQromPrefix A q hq)‖ ≤
        (q : ℝ) * Real.sqrt ((10 * Targets.card : ℝ) / (2 : ℝ) ^ n) := by
    intro q
    induction q with
    | zero =>
      intro h0
      simp only [Nat.cast_zero, zero_mul]
      have hZeroVec : projBadDb (HasDbPreimage Targets) (runCompQromPrefix A 0 h0) = 0 := by
        ext ⟨b, D⟩
        simp only [projBadDb, projSub_apply, EuclideanSpace.zero_apply]
        split_ifs with hBad
        · obtain ⟨x, y, _, hDx⟩ := hBad
          have hPos : 0 < dbSize D := Finset.card_pos.mpr
            ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, by simp [hDx]⟩⟩
          exact runCompQromPrefix_supported_dbSize_le A 0 h0 b D hPos
        · rfl
      rw [hZeroVec, norm_zero]
    | succ q ih =>
      intro hq
      have hStep := zhandry_per_query_bad_amplitude_step
        (Bad := HasDbPreimage Targets)
        (Allowed := fun _ => True)
        (L := fun _ _ => Targets)
        (K := Targets.card)
        (fun _ _ => le_rfl)
        (fun D x uOpt _ hNotBad hBadUpd => by
          obtain ⟨x', y, hyT, hEq⟩ := hBadUpd
          by_cases hx : x' = x
          · subst hx
            simp only [Function.update_self] at hEq
            exact ⟨y, hEq, hyT⟩
          · simp only [Function.update_of_ne hx] at hEq
            exact False.elim (hNotBad ⟨x', y, hyT, hEq⟩))
        (fun _ _ _ => trivial)
        (A.U_unitary ⟨q + 1, Nat.lt_succ_of_le hq⟩)
        (runCompQromPrefix A q (Nat.le_of_succ_le hq))
        (fun _ _ hNot => False.elim (hNot trivial))
      rw [runCompQromPrefix_norm A q (Nat.le_of_succ_le hq), mul_one] at hStep
      have hPrev := ih (Nat.le_of_succ_le hq)
      push_cast
      linarith
  have hAmp := stepBound Q le_rfl
  refine ⟨hAmp, ?_⟩
  have hSq := mul_self_le_mul_self (norm_nonneg _) hAmp
  rw [← sq, mul_pow, Real.sq_sqrt (by positivity)] at hSq
  linarith [show (Q : ℝ) ^ 2 * ((10 * Targets.card : ℝ) / (2 : ℝ) ^ n) =
    (10 * Targets.card * Q ^ 2 : ℝ) / (2 : ℝ) ^ n by ring]

/-! ### 4.2 Database Collision / Salted-Merkle Binding Bound (`O(Q³ / 2^n)`) -/

/-- Database `D` contains a hash collision `x₁ ≠ x₂` with `D x₁ = D x₂ = some y`. -/
def HasDbCollision {X : Type} {n : ℕ} (D : CompDb X n) : Prop :=
  ∃ x₁ x₂ : X, x₁ ≠ x₂ ∧ ∃ y : BitVec n, D x₁ = some y ∧ D x₂ = some y

instance {X : Type} [Fintype X] [DecidableEq X] {n : ℕ} :
    DecidablePred (HasDbCollision (X := X) (n := n)) :=
  fun D => Fintype.decidableExistsFintype

/-- Existing output digests recorded in `D` outside coordinate `x`. -/
def dbOutputsExcept {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    (D : CompDb X n) (x : X) : Finset (BitVec n) :=
  ((Finset.univ.erase x).biUnion fun x' =>
    match D x' with
    | none => ∅
    | some y => {y})

theorem dbOutputsExcept_card_le_dbSize {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    (D : CompDb X n) (x : X) :
    (dbOutputsExcept D x).card ≤ dbSize D := by
  unfold dbOutputsExcept dbSize
  calc
    (((Finset.univ.erase x).biUnion fun x' =>
      match D x' with | none => (∅ : Finset (BitVec n)) | some y => {y})).card
        ≤ ∑ x' ∈ Finset.univ.erase x,
            (match D x' with | none => (∅ : Finset (BitVec n)) | some y => {y}).card :=
          Finset.card_biUnion_le
    _ = ∑ x' ∈ Finset.univ.erase x, (if (D x').isSome then 1 else 0) := by
          refine Finset.sum_congr rfl fun x' _ => ?_
          cases D x' <;> simp
    _ ≤ ∑ x' ∈ Finset.univ, (if (D x').isSome then 1 else 0) :=
          Finset.sum_le_sum_of_subset (Finset.erase_subset x Finset.univ)
    _ = (Finset.univ.filter fun x' => (D x').isSome).card := by
          rw [Finset.card_filter]

/-- **Zhandry's Compressed-Oracle Per-Query Collision Amplitude & `O(Q³ / 2^n)` Probability Bound
(`zhandry_collision_mass_bound`):**
After `Q` unitary quantum queries to an `n`-bit random oracle:
1. Amplitude bound: `‖P_coll Ψ_Q‖ ≤ ∑_{q < Q} √(10 * q / 2^n)`;
2. Sharp Cauchy–Schwarz probability mass bound:
   `‖P_coll Ψ_Q‖² ≤ (5 * Q² * (Q - 1)) / 2^n ≤ (5 * Q³) / 2^n`! -/
theorem zhandry_collision_mass_bound
    {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] {n Q : ℕ}
    (A : UnitaryQromAdversary X Z n Q) :
    let Ψ_Q := runCompQromPrefix A Q le_rfl
    ‖projBadDb HasDbCollision Ψ_Q‖ ≤
        (∑ q ∈ Finset.range Q, Real.sqrt ((10 * q : ℝ) / (2 : ℝ) ^ n)) ∧
      ‖projBadDb HasDbCollision Ψ_Q‖ ^ 2 ≤
        (5 * (Q : ℝ) ^ 2 * ((Q - 1 : ℕ) : ℝ)) / (2 : ℝ) ^ n ∧
      ‖projBadDb HasDbCollision Ψ_Q‖ ^ 2 ≤
        (5 * (Q : ℝ) ^ 3) / (2 : ℝ) ^ n := by
  have stepBound : ∀ (q : ℕ) (hq : q ≤ Q),
      ‖projBadDb HasDbCollision (runCompQromPrefix A q hq)‖ ≤
        ∑ t ∈ Finset.range q, Real.sqrt ((10 * t : ℝ) / (2 : ℝ) ^ n) := by
    intro q
    induction q with
    | zero =>
      intro h0
      simp only [Finset.range_zero, Finset.sum_empty]
      have hZeroVec : projBadDb HasDbCollision (runCompQromPrefix A 0 h0) = 0 := by
        ext ⟨b, D⟩
        simp only [projBadDb, projSub_apply, EuclideanSpace.zero_apply]
        split_ifs with hBad
        · obtain ⟨x₁, _, _, y, hDx1, _⟩ := hBad
          have hPos : 0 < dbSize D := Finset.card_pos.mpr
            ⟨x₁, Finset.mem_filter.mpr ⟨Finset.mem_univ x₁, by simp [hDx1]⟩⟩
          exact runCompQromPrefix_supported_dbSize_le A 0 h0 b D hPos
        · rfl
      rw [hZeroVec, norm_zero]
    | succ q ih =>
      intro hq
      have hStep := zhandry_per_query_bad_amplitude_step
        (Bad := HasDbCollision)
        (Allowed := fun D => dbSize D ≤ q)
        (L := fun D x => if dbSize D ≤ q then dbOutputsExcept D x else ∅)
        (K := q)
        (fun D x => by
          split_ifs with hSz
          · exact (dbOutputsExcept_card_le_dbSize D x).trans hSz
          · simp)
        (fun D x uOpt hAllowed hNotColl hCollUpd => by
          have hClearAllowed : dbSize (Function.update D x none) ≤ q := by
            refine (Finset.card_le_card fun x' hx' => ?_).trans hAllowed
            by_cases hEq : x' = x
            · subst hEq
              have := (Finset.mem_filter.mp hx').2
              simp at this
            · have := (Finset.mem_filter.mp hx').2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ x', by simpa [Function.update, hEq] using this⟩
          obtain ⟨x₁, x₂, hxNe, y, h1, h2⟩ := hCollUpd
          by_cases hx1 : x₁ = x
          · subst hx1
            have hx2Ne : x₂ ≠ x₁ := hxNe.symm
            simp only [Function.update_self] at h1
            simp only [Function.update_of_ne hx2Ne] at h2
            refine ⟨y, h1, ?_⟩
            simp only [hClearAllowed, ↓reduceIte, dbOutputsExcept]
            refine Finset.mem_biUnion.mpr ⟨x₂, Finset.mem_erase.mpr ⟨hx2Ne, Finset.mem_univ x₂⟩, ?_⟩
            simp [Function.update_of_ne hx2Ne, h2]
          · by_cases hx2 : x₂ = x
            · subst hx2
              simp only [Function.update_of_ne hx1] at h1
              simp only [Function.update_self] at h2
              refine ⟨y, h2, ?_⟩
              simp only [hClearAllowed, ↓reduceIte, dbOutputsExcept]
              refine Finset.mem_biUnion.mpr ⟨x₁, Finset.mem_erase.mpr ⟨hx1, Finset.mem_univ x₁⟩, ?_⟩
              simp [Function.update_of_ne hx1, h1]
            · simp only [Function.update_of_ne hx1] at h1
              simp only [Function.update_of_ne hx2] at h2
              exact False.elim (hNotColl ⟨x₁, x₂, hxNe, y, h1, h2⟩))
        (fun D x hAllowed => by
          refine (Finset.card_le_card fun x' hx' => ?_).trans hAllowed
          by_cases hEq : x' = x
          · subst hEq; have := (Finset.mem_filter.mp hx').2; simp at this
          · have := (Finset.mem_filter.mp hx').2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ x', by simpa [Function.update, hEq] using this⟩)
        (A.U_unitary ⟨q + 1, Nat.lt_succ_of_le hq⟩)
        (runCompQromPrefix A q (Nat.le_of_succ_le hq))
        (fun b D hNot =>
          runCompQromPrefix_supported_dbSize_le A q (Nat.le_of_succ_le hq) b D (Nat.lt_of_not_ge hNot))
      rw [runCompQromPrefix_norm A q (Nat.le_of_succ_le hq), mul_one] at hStep
      rw [Finset.sum_range_succ]
      linarith [ih (Nat.le_of_succ_le hq), hStep]
  have hAmp := stepBound Q le_rfl
  -- Cauchy–Schwarz on `(∑_{t < Q} 1 * √(10 t / 2^n))² ≤ Q * ∑_{t < Q} (10 t / 2^n)`.
  have hSumArith : ∀ m : ℕ, (∑ t ∈ Finset.range m, t) * 2 = m * (m - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      simp only [Nat.add_sub_cancel]
      cases k with
      | zero => simp
      | succ j => simp [Nat.add_sub_cancel]; ring
  have hSumReal : (∑ t ∈ Finset.range Q, (t : ℝ)) = ((Q : ℝ) * ((Q - 1 : ℕ) : ℝ)) / 2 := by
    have hCast : ((∑ t ∈ Finset.range Q, t : ℕ) : ℝ) * 2 = (Q : ℝ) * ((Q - 1 : ℕ) : ℝ) := by
      exact_mod_cast hSumArith Q
    push_cast at hCast
    linarith
  have hSqCS :
      (∑ q ∈ Finset.range Q, Real.sqrt ((10 * q : ℝ) / (2 : ℝ) ^ n)) ^ 2 ≤
        (5 * (Q : ℝ) ^ 2 * ((Q - 1 : ℕ) : ℝ)) / (2 : ℝ) ^ n := by
    have hCS := sq_sum_le_card_mul_sum_sq (s := Finset.range Q)
      (f := fun q => Real.sqrt ((10 * q : ℝ) / (2 : ℝ) ^ n))
    rw [Finset.card_range] at hCS
    have hEachSq : ∀ q ∈ Finset.range Q,
        (Real.sqrt ((10 * q : ℝ) / (2 : ℝ) ^ n)) ^ 2 = (10 * q : ℝ) / (2 : ℝ) ^ n :=
      fun q _ => Real.sq_sqrt (by positivity)
    rw [Finset.sum_congr rfl hEachSq, ← Finset.sum_div, ← Finset.mul_sum, hSumReal] at hCS
    refine hCS.trans (le_of_eq ?_)
    ring
  have hAmpSq :
      ‖projBadDb HasDbCollision (runCompQromPrefix A Q le_rfl)‖ ^ 2 ≤
        (5 * (Q : ℝ) ^ 2 * ((Q - 1 : ℕ) : ℝ)) / (2 : ℝ) ^ n := by
    have h0 := mul_self_le_mul_self (norm_nonneg _) hAmp
    rw [← sq, ← sq] at h0
    exact h0.trans hSqCS
  have hCube :
      (5 * (Q : ℝ) ^ 2 * ((Q - 1 : ℕ) : ℝ)) / (2 : ℝ) ^ n ≤
        (5 * (Q : ℝ) ^ 3) / (2 : ℝ) ^ n := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hSubLe : ((Q - 1 : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.sub_le Q 1
    nlinarith [sq_nonneg (Q : ℝ)]
  exact ⟨hAmp, hAmpSq, hAmpSq.trans hCube⟩

/-! ## 5. Direct Weld to `Aurora.Proof.Soundcalc.cdhz25MerkleBits` & `Aurora.Proof.QromDuplex` -/

/-- **Unitary Zhandry Compressed-Oracle Weld to `Aurora.Proof.Soundcalc.cdhz25MerkleErr` &
`cdhz25MerkleBits` (`zhandry_merkle_weld_to_soundcalc`):**
For any `Q`-query unitary quantum adversary `A` (`Q ≤ 2 ^ logQ`) against a `digestBits`-bit random
oracle and any single committed salted-Merkle root (`Targets.card ≤ 1`):
1. The combined Zhandry compressed-oracle collision + root-preimage probability mass is strictly
   bounded above by `(Aurora.Proof.Soundcalc.cdhz25MerkleErr digestBits logQ).toRat` (`6500 * 2^(3 * logQ) / 2^digestBits`);
2. Whenever `13 + 3 * logQ ≤ digestBits`, that quantum bad-database mass is at most
   `2 ^ (-(Aurora.Proof.Soundcalc.cdhz25MerkleBits digestBits logQ : ℤ))`! -/
theorem zhandry_merkle_weld_to_soundcalc
    {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    {digestBits logQ Q : ℕ}
    (hQ : Q ≤ 2 ^ logQ)
    (A : UnitaryQromAdversary X Z digestBits Q)
    (Targets : Finset (BitVec digestBits)) (hRootCard : Targets.card ≤ 1) :
    let Ψ_Q := runCompQromPrefix A Q le_rfl
    let totalBadMass :=
      ‖projBadDb HasDbCollision Ψ_Q‖ ^ 2 + ‖projBadDb (HasDbPreimage Targets) Ψ_Q‖ ^ 2
    totalBadMass ≤ ((Aurora.Proof.Soundcalc.cdhz25MerkleErr digestBits logQ).toRat : ℝ) ∧
    (13 + 3 * logQ ≤ digestBits →
      totalBadMass * (2 : ℝ) ^ (Aurora.Proof.Soundcalc.cdhz25MerkleBits digestBits logQ) ≤ 1) := by
  intro Ψ_Q totalBadMass
  have hColl := (zhandry_collision_mass_bound A).2.2
  have hPre := (zhandry_salted_preimage_bound A Targets).2
  have hQReal : (Q : ℝ) ≤ (2 : ℝ) ^ logQ := by exact_mod_cast hQ
  have hTReal : (Targets.card : ℝ) ≤ 1 := by exact_mod_cast hRootCard
  have hPowPos : (1 : ℝ) ≤ (2 : ℝ) ^ logQ := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hQ2Le : (Q : ℝ) ^ 2 ≤ ((2 : ℝ) ^ logQ) ^ 3 := by
    calc (Q : ℝ) ^ 2 ≤ ((2 : ℝ) ^ logQ) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg Q) hQReal 2
      _ ≤ ((2 : ℝ) ^ logQ) ^ 2 * (2 : ℝ) ^ logQ :=
          le_mul_of_one_le_right (by positivity) hPowPos
      _ = ((2 : ℝ) ^ logQ) ^ 3 := by ring
  have hQ3Le : (Q : ℝ) ^ 3 ≤ ((2 : ℝ) ^ logQ) ^ 3 :=
    pow_le_pow_left₀ (Nat.cast_nonneg Q) hQReal 3
  have hCubeEq : ((2 : ℝ) ^ logQ) ^ 3 = (2 : ℝ) ^ (3 * logQ) := by
    rw [← pow_mul, mul_comm]
  have hSumLe15 :
      totalBadMass ≤ (15 * (2 : ℝ) ^ (3 * logQ)) / (2 : ℝ) ^ digestBits := by
    dsimp only [totalBadMass]
    have hPre10 : (10 * Targets.card * Q ^ 2 : ℝ) / (2 : ℝ) ^ digestBits ≤
        (10 * (2 : ℝ) ^ (3 * logQ)) / (2 : ℝ) ^ digestBits := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [← hCubeEq]
      nlinarith [sq_nonneg (Q : ℝ)]
    have hColl5 : (5 * (Q : ℝ) ^ 3) / (2 : ℝ) ^ digestBits ≤
        (5 * (2 : ℝ) ^ (3 * logQ)) / (2 : ℝ) ^ digestBits := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [← hCubeEq]
      linarith
    linarith [hColl, hPre, hPre10, hColl5]
  have hErrEq : ((Aurora.Proof.Soundcalc.cdhz25MerkleErr digestBits logQ).toRat : ℝ) =
      (6500 * (2 : ℝ) ^ (3 * logQ)) / (2 : ℝ) ^ digestBits := by
    unfold Aurora.Proof.Soundcalc.cdhz25MerkleErr Aurora.Proof.Soundcalc.ExactRat.toRat
    push_cast
    rfl
  have hLeErr : totalBadMass ≤ ((Aurora.Proof.Soundcalc.cdhz25MerkleErr digestBits logQ).toRat : ℝ) := by
    rw [hErrEq]
    refine hSumLe15.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (3 * logQ) by positivity]
  refine ⟨hLeErr, fun hBits => ?_⟩
  unfold Aurora.Proof.Soundcalc.cdhz25MerkleBits
  have h6500Le8192 : (6500 : ℝ) ≤ (2 : ℝ) ^ 13 := by norm_num
  have hExpEq : (3 * logQ) + 13 + (digestBits - 13 - 3 * logQ) = digestBits := by omega
  have hDenPos : (0 : ℝ) < (2 : ℝ) ^ digestBits := by positivity
  calc
    totalBadMass * (2 : ℝ) ^ (digestBits - 13 - 3 * logQ)
        ≤ ((6500 * (2 : ℝ) ^ (3 * logQ)) / (2 : ℝ) ^ digestBits) *
            (2 : ℝ) ^ (digestBits - 13 - 3 * logQ) :=
          mul_le_mul_of_nonneg_right (hErrEq ▸ hLeErr) (by positivity)
    _ ≤ (((2 : ℝ) ^ 13 * (2 : ℝ) ^ (3 * logQ)) / (2 : ℝ) ^ digestBits) *
          (2 : ℝ) ^ (digestBits - 13 - 3 * logQ) := by
          refine mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right ?_ hDenPos.le) (by positivity)
          exact mul_le_mul_of_nonneg_right h6500Le8192 (by positivity)
    _ = ((2 : ℝ) ^ ((3 * logQ) + 13 + (digestBits - 13 - 3 * logQ))) / (2 : ℝ) ^ digestBits := by
          rw [pow_add, pow_add]
          ring
    _ = 1 := by rw [hExpEq, div_self hDenPos.ne']

/-- **Concrete `Q = 2^64` Quantum Clearance for `Aurora.Proof.QromDuplex` (`384`-bit `DuplexDigest384`
& `512`-bit `PermState25.cap`):**
For any `Q`-query (`Q ≤ 2^64`) unitary quantum adversary, `384`-bit digests (`DuplexDigest384`) clear
`≥ 128` bits of compressed-oracle collision+preimage security (`mass * 2^128 ≤ 1`), while `512`-bit
sponge capacities (`CapCollision`) clear `≥ 307` bits (`mass * 2^307 ≤ 1`)! -/
theorem zhandry_qromDuplex_384_and_512_q64_clearance
    {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    {Q : ℕ} (hQ : Q ≤ 2 ^ 64)
    (A384 : UnitaryQromAdversary X Z 384 Q)
    (Targets384 : Finset (BitVec 384)) (hT384 : Targets384.card ≤ 1)
    (A512 : UnitaryQromAdversary X Z 512 Q) :
    ((‖projBadDb HasDbCollision (runCompQromPrefix A384 Q le_rfl)‖ ^ 2 +
      ‖projBadDb (HasDbPreimage Targets384) (runCompQromPrefix A384 Q le_rfl)‖ ^ 2) *
        (2 : ℝ) ^ 128 ≤ 1) ∧
    ((‖projBadDb HasDbCollision (runCompQromPrefix A512 Q le_rfl)‖ ^ 2) *
        (2 : ℝ) ^ 307 ≤ 1) := by
  refine ⟨?_, ?_⟩
  · have h384 := (zhandry_merkle_weld_to_soundcalc hQ A384 Targets384 hT384).2 (by omega)
    have hBits : Aurora.Proof.Soundcalc.cdhz25MerkleBits 384 64 = 179 := by decide
    rw [hBits] at h384
    have hPowLe : (2 : ℝ) ^ 128 ≤ (2 : ℝ) ^ 179 :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have hMassNonneg : 0 ≤
        ‖projBadDb HasDbCollision (runCompQromPrefix A384 Q le_rfl)‖ ^ 2 +
        ‖projBadDb (HasDbPreimage Targets384) (runCompQromPrefix A384 Q le_rfl)‖ ^ 2 := by
      positivity
    exact (mul_le_mul_of_nonneg_left hPowLe hMassNonneg).trans h384
  · have h512 := (zhandry_merkle_weld_to_soundcalc hQ A512 ∅ (by simp)).2 (by omega)
    have hBits : Aurora.Proof.Soundcalc.cdhz25MerkleBits 512 64 = 307 := by decide
    rw [hBits] at h512
    have hLeSum :
        ‖projBadDb HasDbCollision (runCompQromPrefix A512 Q le_rfl)‖ ^ 2 ≤
        ‖projBadDb HasDbCollision (runCompQromPrefix A512 Q le_rfl)‖ ^ 2 +
        ‖projBadDb (HasDbPreimage (∅ : Finset (BitVec 512))) (runCompQromPrefix A512 Q le_rfl)‖ ^ 2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_right hLeSum (by positivity)).trans h512

end AuroraSoundness
