module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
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
# `AuroraSoundness.CompressedOracleQrom` — Purified Standard↔Compressed QROM Equivalence & Preimage/Collision Bounds

What this module proves, over Mathlib's `EuclideanSpace ℂ` and `Matrix`:

1. Finite-dimensional preliminaries (`applyMat`, `unitary_preserves_norm`, `projSub`): a
   matrix with `Uᴴ * U = 1` preserves the `ℓ₂` norm, and a coordinate projection splits it.
2. The standard query matrix `stdOracleMat H`, `|x, y, z⟩ ↦ |x, y ⊕ H x, z⟩`, is unitary for
   every fixed function `H`, and a `Q`-query run against that fixed `H` (`runStdQromPrefix`)
   keeps norm one.
3. A compressed-oracle simulation in the style of Zhandry and of [CFHL21]: the single-register
   matrix `cOLocalMat` and the query matrix `cOQueryMat` are unitary, the run
   `runCompQromPrefix` from the empty database keeps norm one, and after `q` queries it has
   no amplitude on databases with more than `q` entries
   (`runCompQromPrefix_supported_dbSize_le`).
4. For that simulated run, the squared norm of the projection onto databases that contain a
   preimage of a target set is at most `10 * |T| * Q² / 2^n`
   (`compressedDb_preimage_mass_bound`), and onto databases that contain a collision at most
   `5 * Q³ / 2^n` (`compressedDb_collision_mass_bound`). Both follow from the per-query step
   `zhandry_per_query_bad_amplitude_step`.
5. Those two masses are at most the calculator's `Soundcalc.cdhz25MerkleErr`
   (`compressedDb_bad_mass_le_cdhz25MerkleErr`), with the instances at 384 and 512 bits and
   `Q ≤ 2^64` (`compressedDb_bad_mass_384_512_q64`).
6. **Walsh–Hadamard Purified Standard↔Compressed QROM Equivalence (`stdQrom_eq_compQrom_expectation`):**
   defines the purified standard uniform-RO superposition `uniformDbState`, purified query
   unitary `stdPurifiedQueryMat`, response Walsh–Hadamard conjugation `fourierConjAdv`, and
   coordinatewise compression isometry `dbCompIsometryMat` (`Comp |UniformDb⟩ = |emptyCompDb⟩`,
   `Comp ∘ (H_Y ⊗ I) ∘ stdPurifiedQueryMat = cOQueryMat ∘ Comp ∘ (H_Y ⊗ I)`), proving that for
   every unitary QROM adversary `A` and every adversary projector `P_adv`, the expected standard
   QROM acceptance probability `(1 / 2^(|X| * n)) * ∑_H ‖P_adv (runStdQromPrefix A H Q)‖²` equals
   `‖(P_adv ⊗ I_db) (runCompQromPrefix (fourierConjAdv A) Q)‖²`!
7. **Standard-QROM Preimage & Collision Protocol Bounds (`qrom_preimage_find_prob_le`,
   `qrom_collision_find_prob_le`):** bounds any `Q`-query standard-QROM adversary's expected
   probability of outputting a valid preimage `x` with `H x ∈ Targets` (via 1 verification query,
   `Q + 1` total queries, plus `|Targets| / 2^n` decompression slack from [CFHL21] Lemma 4.1) by
   `≤ (10 * |Targets| * (Q + 1)² + |Targets|) / 2^n` (and `≤ 10 * |Targets| * (Q + 1)² / 2^n` when
   verified via compressed database extraction or `Q ≥ 1` slack absorption — proved both at exact
   `(|T| / 2^n)` Lemma-4.1 tightness and in clean `(Q + 1)²` / `(Q + 1)³` protocol form), and
   bounds outputting a distinct hash collision `x₁ ≠ x₂` with `H x₁ = H x₂` (via 2 verification
   queries, `Q + 2` total queries) cleanly against the standard uniform random oracle `H`!
-/

@[expose] public section

namespace AuroraSoundness

open Finset Matrix
open scoped BigOperators ComplexConjugate Matrix

/-! ## 1. Finite-Dimensional Complex Hilbert Spaces (`EuclideanSpace ℂ α`) & Unitary Matrices -/

section HilbertUnitary

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Apply a complex matrix `M : Matrix α α ℂ` to a Hilbert-space state `ψ : EuclideanSpace ℂ α`. -/
noncomputable def applyMat (M : Matrix α α ℂ) (ψ : EuclideanSpace ℂ α) : EuclideanSpace ℂ α :=
  (EuclideanSpace.equiv α ℂ).symm (M *ᵥ EuclideanSpace.equiv α ℂ ψ)

omit [DecidableEq α] in
@[simp]
theorem applyMat_apply (M : Matrix α α ℂ) (ψ : EuclideanSpace ℂ α) (a : α) :
    applyMat M ψ a = ∑ b : α, M a b * ψ b := by
  simp [applyMat, Matrix.mulVec, dotProduct]

omit [DecidableEq α] in
theorem applyMat_add (M : Matrix α α ℂ) (ψ φ : EuclideanSpace ℂ α) :
    applyMat M (ψ + φ) = applyMat M ψ + applyMat M φ := by
  ext a
  simp [applyMat_apply, mul_add, Finset.sum_add_distrib]

theorem applyMat_one (ψ : EuclideanSpace ℂ α) :
    applyMat (1 : Matrix α α ℂ) ψ = ψ := by
  ext a
  simp [applyMat_apply, Matrix.one_apply]

omit [DecidableEq α] in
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

omit [DecidableEq α] in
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

omit [Fintype α] [DecidableEq α] in
@[simp]
theorem projSub_apply (S : α → Prop) [DecidablePred S] (ψ : EuclideanSpace ℂ α) (b : α) :
    projSub S ψ b = if S b then ψ b else 0 := by
  simp [projSub]

omit [Fintype α] [DecidableEq α] in
theorem projSub_decomp (S : α → Prop) [DecidablePred S] (ψ : EuclideanSpace ℂ α) :
    ψ = projSub S ψ + projSub (fun b => ¬ S b) ψ := by
  ext b
  by_cases h : S b <;> simp [h]

omit [DecidableEq α] in
theorem projSub_norm_sq_eq (S : α → Prop) [DecidablePred S] (ψ : EuclideanSpace ℂ α) :
    ‖projSub S ψ‖ ^ 2 = ∑ b : α, if S b then ‖ψ b‖ ^ 2 else 0 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : S b <;> simp [h]

omit [DecidableEq α] in
theorem projSub_norm_sq_add_compl (S : α → Prop) [DecidablePred S] (ψ : EuclideanSpace ℂ α) :
    ‖projSub S ψ‖ ^ 2 + ‖projSub (fun b => ¬ S b) ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  rw [projSub_norm_sq_eq, projSub_norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : S b <;> simp [h]

omit [DecidableEq α] in
theorem projSub_norm_le (S : α → Prop) [DecidablePred S] (ψ : EuclideanSpace ℂ α) :
    ‖projSub S ψ‖ ≤ ‖ψ‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← projSub_norm_sq_add_compl S ψ]
  linarith [sq_nonneg ‖projSub (fun b => ¬ S b) ψ‖]

end HilbertUnitary

/-! ## 2. Standard QROM Query Unitary `O_H |x, y, z⟩ = |x, y ⊕ H(x), z⟩` & `Q`-Query Adversaries -/

/-- Canonical `Fintype` instance on `BitVec n` via `Fin (2 ^ n)`. -/
instance instFintypeBitVec (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2 ^ n))
    { toFun := BitVec.ofFin
      invFun := BitVec.toFin
      left_inv := BitVec.toFin_ofFin
      right_inv := BitVec.ofFin_toFin }

theorem card_bitVec_eq (n : ℕ) : Fintype.card (BitVec n) = 2 ^ n := by
  have hEquiv : Fin (2 ^ n) ≃ BitVec n :=
    { toFun := BitVec.ofFin
      invFun := BitVec.toFin
      left_inv := BitVec.toFin_ofFin
      right_inv := BitVec.ofFin_toFin }
  rw [← Fintype.card_congr hEquiv, Fintype.card_fin]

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
      simp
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
    unfold runStdQromPrefix
    rw [unitary_preserves_norm (A.U_unitary _), A.init_norm]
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
    · subst hEq
      exact Finset.mem_insert_self x' _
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
    push Not at hAllFalse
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
    · rw [hj]; simp [i₀.2]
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
      rw [BitVec.getLsbD_xor, hMaskBit j]
      simp [hjNe]
    rw [hRestEq, pow_add, pow_add]
    have hAtI0 :
        ((-1 : ℂ) ^ (if ŷ.getLsbD i₀.val && (y ^^^ mask).getLsbD i₀.val then 1 else 0)) =
        -((-1 : ℂ) ^ (if ŷ.getLsbD i₀.val && y.getLsbD i₀.val then 1 else 0)) := by
      rw [BitVec.getLsbD_xor, hMaskBit i₀, hi₀]
      simp only [decide_true, Bool.true_and, Bool.bne_true]
      cases y.getLsbD i₀.val <;> norm_num
    rw [hAtI0, neg_mul]
  let xorEquiv : BitVec n ≃ BitVec n :=
    { toFun := fun y => y ^^^ mask
      invFun := fun y => y ^^^ mask
      left_inv := fun y => by dsimp only; rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
      right_inv := fun y => by dsimp only; rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] }
  have hBij : ∑ y : BitVec n, walshChar ŷ y = ∑ y : BitVec n, walshChar ŷ (y ^^^ mask) :=
    (Equiv.sum_comp xorEquiv (fun y => walshChar ŷ y)).symm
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
    rw [card_bitVec_eq]
    push_cast; rfl
  have hMPosR : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hMNe : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n two_ne_zero
  have hsMSq : ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)) * ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)) = (2 : ℂ) ^ n := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hMPosR.le]
    push_cast; rfl
  have hsMNe : (Real.sqrt ((2 : ℝ) ^ n) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ n) := Real.sqrt_pos.mpr hMPosR
    exact_mod_cast this.ne'
  have hsMStar : star ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)) = (Real.sqrt ((2 : ℝ) ^ n) : ℂ) :=
    Complex.conj_ofReal _
  have hMStar : star ((2 : ℂ) ^ n) = (2 : ℂ) ^ n := by simp
  have hSumZero := sum_walshChar_eq_zero_of_ne_zero hŷ0
  have hSumSq : ∑ u : BitVec n, walshChar ŷ u * walshChar ŷ u = (2 : ℂ) ^ n := by
    simp_rw [walshChar_mul_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hCard]
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_option]
  simp_rw [Matrix.conjTranspose_apply]
  simp only [cOLocalMat, hŷ0, ↓reduceIte]
  cases a with
  | none =>
    cases b with
    | none =>
      simp only [star_zero, mul_zero, zero_add, star_div₀, walshChar_star, hsMStar,
        div_mul_div_comm, hsMSq, ← Finset.sum_div, hSumSq, div_self hMNe, ↓reduceIte]
    | some r =>
      simp only [star_zero, zero_mul, zero_add, star_div₀, walshChar_star, hsMStar]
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
          · subst u; simp only [↓reduceIte]; field_simp [hsMNe, hMNe]
          · simp only [hur, ↓reduceIte, zero_add]; field_simp [hsMNe, hMNe]
        simp_rw [hTerm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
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
          · subst u; simp only [↓reduceIte]; field_simp [hsMNe, hMNe]
          · simp only [hur, ↓reduceIte, zero_add]; field_simp [hsMNe, hMNe]
        simp_rw [hTerm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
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
        · subst u; simp only [h1, ↓reduceIte]; field_simp [hMNe]; ring
        · simp [h1, h2]; field_simp [hMNe]; ring
      simp_rw [hExpand, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
        hCard, hSumSq, hSumZero, mul_zero, sub_zero, walshChar_mul_self]
      by_cases h12 : r₁ = r₂
      · subst h12
        simp only [↓reduceIte]
        have hcSq := walshChar_mul_self ŷ r₁
        field_simp [hMNe]
        linear_combination -2 * hcSq
      · simp only [h12, ↓reduceIte]
        have hc1 := walshChar_mul_self ŷ r₁
        have hc2 := walshChar_mul_self ŷ r₂
        field_simp [hMNe]
        linear_combination -hc1 - hc2

/-- Joint adversary + compressed-database basis `(QromBasis X Z n) × CompDb X n`
(working in the response Fourier basis `ŷ : BitVec n`). -/
abbrev CompJointBasis (X Z : Type) (n : ℕ) := QromBasis X Z n × CompDb X n

/-- Lift an adversary unitary `U` on `QromBasis X Z n` to `U ⊗ I_{CompDb}` on `CompJointBasis X Z n`. -/
def liftAdvMat {X Z : Type} [Fintype X] [DecidableEq X] [DecidableEq Z] {n : ℕ}
    (U : Matrix (QromBasis X Z n) (QromBasis X Z n) ℂ) :
    Matrix (CompJointBasis X Z n) (CompJointBasis X Z n) ℂ :=
  fun ⟨q', D'⟩ ⟨q, D⟩ => if D' = D then U q' q else 0

theorem liftAdvMat_unitary {X Z : Type} [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] {n : ℕ}
    {U : Matrix (QromBasis X Z n) (QromBasis X Z n) ℂ} (hU : IsUnitaryMat U) :
    IsUnitaryMat (liftAdvMat (n := n) U) := by
  ext ⟨q₁, D₁⟩ ⟨q₂, D₂⟩
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  simp_rw [Matrix.conjTranspose_apply]
  simp only [liftAdvMat, Prod.mk.injEq]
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
noncomputable def cOQueryMat (X Z : Type) [Fintype X] [DecidableEq X] [DecidableEq Z] (n : ℕ) :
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
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  simp_rw [Matrix.conjTranspose_apply]
  simp only [cOQueryMat, Prod.mk.injEq]
  by_cases hAdv : x₁ = x₂ ∧ ŷ₁ = ŷ₂ ∧ z₁ = z₂ ∧ (∀ w ≠ x₁, D₁ w = D₂ w)
  · rcases hAdv with ⟨rfl, rfl, rfl, hRest⟩
    -- Only `q = (x₁, ŷ₁, z₁)` and `D' = Function.update D₁ x₁ u` (`u : Option (BitVec n)`) survive!
    rw [Finset.sum_eq_single (x₁, ŷ₁, z₁)]
    · have hLocal := congrFun (congrFun (cOLocalMat_unitary n ŷ₁) (D₁ x₁)) (D₂ x₁)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hLocal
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
          simp only [ite_eq_left h1, ite_eq_left h2]
        · simp only [ite_eq_right h1, star_zero, zero_mul]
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
    simp only [and_assoc, hNeGoal, ↓reduceIte]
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
    unfold runCompQromPrefix
    rw [unitary_preserves_norm (liftAdvMat_unitary (A.U_unitary _)), initCompState_norm]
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
    rw [runCompQromPrefix, applyMat_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    rcases x with ⟨q', D'⟩
    simp only [liftAdvMat, initCompState]
    by_cases hD' : D = D'
    · subst hD'
      have hNeEmpty : D ≠ emptyCompDb X n := fun hEq => by
        rw [hEq, dbSize_empty] at hGt; omega
      simp [hNeEmpty]
    · simp [hD']
  | q + 1, hq, b, D, hGt => by
    rw [runCompQromPrefix, applyMat_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    rcases x with ⟨b₁, D₁⟩
    simp only [liftAdvMat]
    by_cases hEqD : D = D₁
    · subst hEqD
      simp only [↓reduceIte]
      suffices hZero : applyMat (cOQueryMat X Z n)
          (runCompQromPrefix A q (Nat.le_of_succ_le hq)) (b₁, D) = 0 by
        rw [hZero, mul_zero]
      rcases b₁ with ⟨x₁, ŷ₁, z₁⟩
      rw [applyMat_apply]
      refine Finset.sum_eq_zero fun y _ => ?_
      rcases y with ⟨⟨x, ŷ, z⟩, D₀⟩
      simp only [cOQueryMat]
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
        simp only [cOLocalMat, ↓reduceIte, Matrix.one_mulVec]
        exact hvZeroOnL u huL
      rw [hZeroEntry, norm_zero, sq, mul_zero]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    -- Nonzero `ŷ`: apply Cauchy–Schwarz across `r : Option (BitVec n)` excluding `some '' L`!
    let active : Finset (Option (BitVec n)) :=
      insert none ((Finset.univ \ L).image some)
    have hNoneMem : (none : Option (BitVec n)) ∈ active := Finset.mem_insert_self none _
    have hSumActive :
        (cOLocalMat n ŷ *ᵥ v) (some u) = ∑ r ∈ active, cOLocalMat n ŷ (some u) r * v r := by
      change (∑ r : Option (BitVec n), cOLocalMat n ŷ (some u) r * v r) = _
      symm
      refine Finset.sum_subset (Finset.subset_univ active) fun r _ hrNot => ?_
      cases r with
      | none => exact False.elim (hrNot hNoneMem)
      | some w =>
        have hwInL : w ∈ L := by
          by_contra hwNot
          refine hrNot (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨w, ?_, rfl⟩))
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwNot⟩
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
        rcases walshChar_eq_one_or_neg_one ŷ w with h1 | hm1
        · rw [h1]; simp
        · rw [hm1]; simp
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
          have h1 := norm_sub_le ((1 : ℂ) - walshChar ŷ u) (walshChar ŷ w)
          have h2 := norm_sub_le (1 : ℂ) (walshChar ŷ u)
          rw [norm_one, hCharNorm u] at h2
          rw [hCharNorm w] at h1
          linarith
        have hSqLe9 : ‖(1 : ℂ) - walshChar ŷ u - walshChar ŷ w‖ ^ 2 ≤ 9 := by
          have := mul_self_le_mul_self (norm_nonneg _) hNumLe3
          nlinarith
        exact div_le_div_of_nonneg_right hSqLe9 (by positivity)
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
          · have hInActive := Finset.mem_of_mem_erase hr
            have hInImg : some w ∈ (Finset.univ \ L).image some := by
              rcases Finset.mem_insert.mp hInActive with hEq | hMem
              · cases hEq
              · exact hMem
            rcases Finset.mem_image.mp hInImg with ⟨w', hw', hSomeEq⟩
            cases hSomeEq
            exact hSomeLe w (Finset.mem_sdiff.mp hw').2
        calc
          (∑ r ∈ active.erase none, ‖cOLocalMat n ŷ (some u) r‖ ^ 2)
              ≤ ∑ _r ∈ active.erase none, (9 / ((2 : ℝ) ^ n) ^ 2) :=
                Finset.sum_le_sum hEachErase
          _ = ((active.erase none).card : ℝ) * (9 / ((2 : ℝ) ^ n) ^ 2) := by
                simp
          _ ≤ ((2 : ℝ) ^ n) * (9 / ((2 : ℝ) ^ n) ^ 2) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have hCardLe : (active.erase none).card ≤ 2 ^ n := by
                  calc (active.erase none).card
                      ≤ ((Finset.univ : Finset (BitVec n)).image some).card :=
                        Finset.card_le_card hEraseSub
                    _ ≤ (Finset.univ : Finset (BitVec n)).card := Finset.card_image_le
                    _ = 2 ^ n := by rw [Finset.card_univ, card_bitVec_eq]
                exact_mod_cast hCardLe
          _ = 9 / (2 : ℝ) ^ n := by field_simp [hMPos.ne']
      refine (add_le_add (le_refl _) hRestBound).trans ?_
      rw [← add_div]
      norm_num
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
  change projSub (fun b => Bad b.2) (applyMat (liftAdvMat U) Ψ) (q, D) =
    applyMat (liftAdvMat U) (projSub (fun b => Bad b.2) Ψ) (q, D)
  rw [projSub_apply, applyMat_apply, applyMat_apply]
  by_cases hBad : Bad D
  · simp only [hBad, ↓reduceIte]
    refine Finset.sum_congr rfl fun ⟨q', D'⟩ _ => ?_
    rw [projSub_apply]
    simp only [liftAdvMat]
    by_cases hEq : D = D'
    · subst hEq; simp [hBad]
    · simp [hEq]
  · simp only [hBad, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun ⟨q', D'⟩ _ => ?_
    rw [projSub_apply]
    simp only [liftAdvMat]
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
  have hSplit : Ψ = Ψ_bad + Ψ_good :=
    projSub_decomp (fun b : CompJointBasis X Z n => Bad b.2) Ψ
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
    unfold projBadDb
    rw [projSub_norm_sq_eq, Fintype.sum_prod_type]
    -- Group `(q = (x, ŷ, z), D)` by base database `D_base = Function.update D x none` and `uOpt = D x`.
    let BaseDb (x : X) := {D₀ : CompDb X n // D₀ x = none}
    have hParamBij : ∀ {T : Type} [AddCommMonoid T] (q : QromBasis X Z n) (f : CompDb X n → T),
        (∑ D : CompDb X n, f D) =
          ∑ D₀ : BaseDb q.1, ∑ uOpt : Option (BitVec n), f (Function.update D₀.1 q.1 uOpt) := by
      intro T inst q f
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
      rw [applyMat_apply, Fintype.sum_prod_type]
      simp only [cOQueryMat]
      rw [Finset.sum_eq_single (x, ŷ, z)]
      · rw [hParamBij (x, ŷ, z)]
        rw [Finset.sum_eq_single D₀]
        · simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hAll : ∀ w ≠ x, Function.update D₀.1 x uOpt w = Function.update D₀.1 x r w :=
            fun w hw => by simp [Function.update, hw]
          simp only [true_and, Function.update_self]
          rw [ite_eq_left hAll]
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
              simpa [Function.update, hw] using this.symm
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
      rintro ⟨x, ŷ, z⟩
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
        let Lx := L D₀.1 x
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
      · push Not at hHasAllowed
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
            rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
            exact congrArg (fun a => ((10 * K : ℝ) / (2 : ℝ) ^ n) * a)
              (Fintype.sum_prod_type (fun p : QromBasis X Z n × CompDb X n =>
                ‖Ψ_good p‖ ^ 2)).symm
  have hTerm2 :
      ‖projBadDb Bad (applyMat (cOQueryMat X Z n) Ψ_good)‖ ≤
        Real.sqrt ((10 * K : ℝ) / (2 : ℝ) ^ n) * ‖Ψ‖ := by
    have hSqrt := Real.sqrt_le_sqrt hTerm2Sq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (norm_nonneg _)] at hSqrt
    exact hSqrt.trans (mul_le_mul_of_nonneg_left (projSub_norm_le _ Ψ) (Real.sqrt_nonneg _))
  linarith [hTri, hTerm1, hTerm2]

/-! ### 4.1 Preimage-database mass (`O(|T| Q² / 2^n)`) -/

/-- Database `D` contains a preimage of at least one target digest in `Targets`. -/
def HasDbPreimage {X : Type} {n : ℕ} (Targets : Finset (BitVec n)) (D : CompDb X n) : Prop :=
  ∃ x : X, ∃ y ∈ Targets, D x = some y

instance {X : Type} [Fintype X] {n : ℕ} (Targets : Finset (BitVec n)) :
    DecidablePred (HasDbPreimage (X := X) Targets) := by
  intro D
  unfold HasDbPreimage
  infer_instance

/-- In the compressed simulation of a `Q`-query run, the projection onto databases that
contain a preimage of `Targets` has norm at most `Q * √(10 * |Targets| / 2^n)` and squared
norm at most `10 * |Targets| * Q² / 2^n`. This is a property of the simulated state
`runCompQromPrefix`. `qrom_preimage_find_prob_le` in Section 7 transfers it to an adversary
against a uniformly random function. Neither statement mentions the executable duplex or
Merkle tree. -/
theorem compressedDb_preimage_mass_bound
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
        change projSub (fun p => HasDbPreimage Targets p.2) (runCompQromPrefix A 0 h0) (b, D) = 0
        rw [projSub_apply]
        split_ifs with hBad
        · obtain ⟨x, y, _, hDx⟩ := hBad
          change D x = some y at hDx
          have hPos : 0 < dbSize D := Finset.card_pos.mpr
            ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, by rw [hDx]; rfl⟩⟩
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
        (A.U_unitary ⟨q + 1, Nat.lt_succ_of_le hq⟩)
        (runCompQromPrefix A q (Nat.le_of_succ_le hq))
        (fun _ _ hNot => False.elim (hNot trivial))
      rw [runCompQromPrefix_norm A q (Nat.le_of_succ_le hq), mul_one] at hStep
      have hPrev := ih (Nat.le_of_succ_le hq)
      simp only [runCompQromPrefix]
      push_cast
      linarith
  have hAmp := stepBound Q le_rfl
  refine ⟨hAmp, ?_⟩
  have hSq := mul_self_le_mul_self (norm_nonneg _) hAmp
  rw [← sq, ← sq, mul_pow, Real.sq_sqrt (by positivity)] at hSq
  linarith [show (Q : ℝ) ^ 2 * ((10 * Targets.card : ℝ) / (2 : ℝ) ^ n) =
    (10 * Targets.card * Q ^ 2 : ℝ) / (2 : ℝ) ^ n by ring]

/-! ### 4.2 Collision-database mass (`O(Q³ / 2^n)`) -/

/-- Database `D` contains a hash collision `x₁ ≠ x₂` with `D x₁ = D x₂ = some y`. -/
def HasDbCollision {X : Type} {n : ℕ} (D : CompDb X n) : Prop :=
  ∃ x₁ x₂ : X, x₁ ≠ x₂ ∧ ∃ y : BitVec n, D x₁ = some y ∧ D x₂ = some y

instance {X : Type} [Fintype X] [DecidableEq X] {n : ℕ} :
    DecidablePred (HasDbCollision (X := X) (n := n)) := by
  intro D
  unfold HasDbCollision
  infer_instance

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

/-- In the compressed simulation of a `Q`-query run, the projection onto databases that
contain two equal outputs has norm at most `∑_{q < Q} √(10 * q / 2^n)` and squared norm at
most `5 * Q² * (Q - 1) / 2^n ≤ 5 * Q³ / 2^n`. This is a property of the simulated state
`runCompQromPrefix`. `qrom_collision_find_prob_le` in Section 7 transfers it to an adversary
against a uniformly random function. It is not a Merkle-binding bound for the executable
tree: no theorem here mentions that tree. -/
theorem compressedDb_collision_mass_bound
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
        change projSub (fun p => HasDbCollision p.2) (runCompQromPrefix A 0 h0) (b, D) = 0
        rw [projSub_apply]
        split_ifs with hBad
        · obtain ⟨x₁, _, _, y, hDx1, _⟩ := hBad
          change D x₁ = some y at hDx1
          have hPos : 0 < dbSize D := Finset.card_pos.mpr
            ⟨x₁, Finset.mem_filter.mpr ⟨Finset.mem_univ x₁, by rw [hDx1]; rfl⟩⟩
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
        (A.U_unitary ⟨q + 1, Nat.lt_succ_of_le hq⟩)
        (runCompQromPrefix A q (Nat.le_of_succ_le hq))
        (fun b D hNot =>
          runCompQromPrefix_supported_dbSize_le A q (Nat.le_of_succ_le hq) b D (Nat.lt_of_not_ge hNot))
      rw [runCompQromPrefix_norm A q (Nat.le_of_succ_le hq), mul_one] at hStep
      simp only [runCompQromPrefix]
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
      | succ j => simp; ring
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

/-! ## 5. Arithmetic comparison with `Aurora.Proof.Soundcalc.cdhz25MerkleErr` -/

/-- Arithmetic comparison with the calculator. For a `Q`-query simulated run with
`Q ≤ 2 ^ logQ` and at most one target, the collision mass plus the preimage mass of
`runCompQromPrefix` is at most `(cdhz25MerkleErr digestBits logQ).toRat`, that is
`6500 * 2^(3 * logQ) / 2^digestBits`, and when `13 + 3 * logQ ≤ digestBits` it is at most
`2 ^ (-cdhz25MerkleBits digestBits logQ)`. The statement is about bad-database mass in the
simulation. It does not show that `cdhz25MerkleErr` bounds an attack on a Merkle
commitment in the quantum random-oracle model. -/
theorem compressedDb_bad_mass_le_cdhz25MerkleErr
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
  have hColl := (compressedDb_collision_mass_bound A).2.2
  have hPre := (compressedDb_preimage_mass_bound A Targets).2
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
    dsimp only [totalBadMass, Ψ_Q]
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
    refine (add_le_add (hColl.trans hColl5) (hPre.trans hPre10)).trans ?_
    rw [← add_div, ← add_mul]
    norm_num
  have hErrEq : ((Aurora.Proof.Soundcalc.cdhz25MerkleErr digestBits logQ).toRat : ℝ) =
      (6500 * (2 : ℝ) ^ (3 * logQ)) / (2 : ℝ) ^ digestBits := by
    have hPow1 : Nat.pow 2 (3 * logQ) = 2 ^ (3 * logQ) := rfl
    have hPow2 : Nat.pow 2 digestBits = 2 ^ digestBits := rfl
    unfold Aurora.Proof.Soundcalc.cdhz25MerkleErr Aurora.Proof.Soundcalc.ExactRat.toRat
    dsimp only
    rw [hPow1, hPow2]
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

/-- The previous comparison at `Q ≤ 2^64`: with 384-bit outputs the simulated collision
plus preimage mass is at most `2^-128`, and with 512-bit outputs the simulated collision
mass is at most `2^-307`. These are numbers about `runCompQromPrefix`, not security levels
of the duplex or of the Merkle tree. -/
theorem compressedDb_bad_mass_384_512_q64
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
  · have h384 := (compressedDb_bad_mass_le_cdhz25MerkleErr hQ A384 Targets384 hT384).2 (by omega)
    have hBits : Aurora.Proof.Soundcalc.cdhz25MerkleBits 384 64 = 179 := by decide
    rw [hBits] at h384
    have hPowLe : (2 : ℝ) ^ 128 ≤ (2 : ℝ) ^ 179 :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have hMassNonneg : 0 ≤
        ‖projBadDb HasDbCollision (runCompQromPrefix A384 Q le_rfl)‖ ^ 2 +
        ‖projBadDb (HasDbPreimage Targets384) (runCompQromPrefix A384 Q le_rfl)‖ ^ 2 := by
      positivity
    exact (mul_le_mul_of_nonneg_left hPowLe hMassNonneg).trans h384
  · have h512 := (compressedDb_bad_mass_le_cdhz25MerkleErr hQ A512 ∅ (by simp)).2 (by omega)
    have hBits : Aurora.Proof.Soundcalc.cdhz25MerkleBits 512 64 = 307 := by decide
    rw [hBits] at h512
    have hLeSum :
        ‖projBadDb HasDbCollision (runCompQromPrefix A512 Q le_rfl)‖ ^ 2 ≤
        ‖projBadDb HasDbCollision (runCompQromPrefix A512 Q le_rfl)‖ ^ 2 +
        ‖projBadDb (HasDbPreimage (∅ : Finset (BitVec 512))) (runCompQromPrefix A512 Q le_rfl)‖ ^ 2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_right hLeSum (by positivity)).trans h512

/-! ## 6. Walsh–Hadamard Purified Standard↔Compressed QROM Equivalence (`stdQrom_eq_compQrom_expectation`) -/

section PurifiedEquivalence

/-- Symmetry of the bitwise inner product `bitDot a b = bitDot b a`. -/
theorem bitDot_comm {n : ℕ} (a b : BitVec n) : bitDot a b = bitDot b a := by
  unfold bitDot
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Bool.and_comm]

/-- Symmetry of the Walsh–Hadamard character `χ(a, b) = χ(b, a)`. -/
theorem walshChar_comm {n : ℕ} (a b : BitVec n) : walshChar a b = walshChar b a := by
  unfold walshChar
  rw [bitDot_comm]

/-- Bilinearity of `walshChar` in the right argument: `χ(ŷ, y₁ ⊕ y₂) = χ(ŷ, y₁) * χ(ŷ, y₂)`. -/
theorem walshChar_xor_right {n : ℕ} (ŷ y₁ y₂ : BitVec n) :
    walshChar ŷ (y₁ ^^^ y₂) = walshChar ŷ y₁ * walshChar ŷ y₂ := by
  unfold walshChar bitDot
  have hPowSum : ∀ (s : Finset (Fin n)) (f : Fin n → ℕ),
      (-1 : ℂ) ^ (∑ i ∈ s, f i) = ∏ i ∈ s, (-1 : ℂ) ^ f i := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, pow_add, ih]
  rw [hPowSum, hPowSum, hPowSum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [BitVec.getLsbD_xor]
  cases ŷ.getLsbD i.val <;> cases y₁.getLsbD i.val <;> cases y₂.getLsbD i.val <;> dsimp <;> norm_num

/-- Bilinearity of `walshChar` in the left argument: `χ(ŷ₁ ⊕ ŷ₂, y) = χ(ŷ₁, y) * χ(ŷ₂, y)`. -/
theorem walshChar_xor_left {n : ℕ} (ŷ₁ ŷ₂ y : BitVec n) :
    walshChar (ŷ₁ ^^^ ŷ₂) y = walshChar ŷ₁ y * walshChar ŷ₂ y := by
  rw [walshChar_comm, walshChar_xor_right, walshChar_comm y, walshChar_comm y]

/-- Single-register Walsh–Hadamard unitary `2^(-n/2) * χ(ŷ, y)` on `BitVec n`. -/
noncomputable def bvHadamardMat (n : ℕ) : Matrix (BitVec n) (BitVec n) ℂ :=
  fun ŷ y => walshChar ŷ y / (Real.sqrt ((2 : ℝ) ^ n) : ℂ)

theorem bvHadamardMat_symm (n : ℕ) : (bvHadamardMat n)ᵀ = bvHadamardMat n := by
  ext ŷ y
  simp [bvHadamardMat, walshChar_comm]

theorem bvHadamardMat_conjTranspose (n : ℕ) : (bvHadamardMat n)ᴴ = bvHadamardMat n := by
  ext ŷ y
  simp [bvHadamardMat, walshChar_star, walshChar_comm, Complex.conj_ofReal]

theorem bvHadamardMat_mul_self (n : ℕ) : bvHadamardMat n * bvHadamardMat n = 1 := by
  have hMPosR : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hMNe : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n two_ne_zero
  have hsMSq : ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)) * ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)) = (2 : ℂ) ^ n := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hMPosR.le]
    push_cast; rfl
  have hCard : (Fintype.card (BitVec n) : ℂ) = (2 : ℂ) ^ n := by
    rw [card_bitVec_eq]; push_cast; rfl
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [bvHadamardMat, div_mul_div_comm, hsMSq, ← Finset.sum_div]
  have hTerm : ∀ y : BitVec n, walshChar a y * walshChar y b = walshChar (a ^^^ b) y := by
    intro y
    rw [walshChar_comm y b, ← walshChar_xor_left]
  simp_rw [hTerm]
  by_cases hab : a = b
  · subst hab
    have hW : ∀ y : BitVec n, walshChar (a ^^^ a) y = 1 := fun y => by
      rw [show a ^^^ a = 0 from BitVec.xor_self, walshChar_zero_left]
    simp_rw [hW]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hCard, div_self hMNe, ite_true]
  · have hXorNe : a ^^^ b ≠ 0 := by
      intro h0
      apply hab
      have := congrArg (· ^^^ b) h0
      simpa [BitVec.xor_assoc] using this
    rw [sum_walshChar_eq_zero_of_ne_zero hXorNe, zero_div, ite_eq_right hab]

theorem bvHadamardMat_unitary (n : ℕ) : IsUnitaryMat (bvHadamardMat n) := by
  unfold IsUnitaryMat
  rw [bvHadamardMat_conjTranspose, bvHadamardMat_mul_self]

/-- Single-register compression isometry `CompLocal : BitVec n → Option (BitVec n)`
(`|y⟩ ↦ |⊥⟩` via Fourier `0̂`, and non-zero Fourier modes inverted back to computational `|some u⟩`;
equivalently `[CFHL21]` §4.1–4.3 `(I_⊥ ⊕ H_n) ∘ (|⊥⟩⟨0̂| + ∑_{ŷ ≠ 0} |ŷ⟩⟨ŷ|) ∘ H_n`). -/
noncomputable def compLocalMat (n : ℕ) : Matrix (Option (BitVec n)) (BitVec n) ℂ :=
  fun outOpt y =>
    let M : ℂ := (2 : ℂ) ^ n
    let sM : ℂ := (Real.sqrt ((2 : ℝ) ^ n) : ℂ)
    match outOpt with
    | none => 1 / sM
    | some u => (if u = y then (1 : ℂ) else 0) - 1 / M

/-- Adjoint of `compLocalMat` is a left inverse (`compLocalMatᴴ * compLocalMat = 1`), establishing
that single-register compression is an exact Hilbert-space isometry! -/
theorem compLocalMat_isometry (n : ℕ) :
    (compLocalMat n)ᴴ * compLocalMat n = 1 := by
  have hMPosR : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hsMSq : ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)) * ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)) = (2 : ℂ) ^ n := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hMPosR.le]
    push_cast; rfl
  have hsMStar : star ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)) = (Real.sqrt ((2 : ℝ) ^ n) : ℂ) :=
    Complex.conj_ofReal _
  have hCard : (Fintype.card (BitVec n) : ℂ) = (2 : ℂ) ^ n := by
    rw [card_bitVec_eq]; push_cast; rfl
  ext y₁ y₂
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_option]
  simp only [Matrix.conjTranspose_apply, compLocalMat, star_div₀, star_one, hsMStar,
    star_sub, star_pow, star_ofNat, div_mul_div_comm, hsMSq]
  have hStarIte : ∀ u : BitVec n,
      star (if u = y₁ then (1 : ℂ) else 0) = if u = y₁ then 1 else 0 := by
    intro u; by_cases h : u = y₁ <;> simp [h]
  simp_rw [hStarIte]
  have hExpand : ∀ u : BitVec n,
      ((if u = y₁ then (1 : ℂ) else 0) - 1 / (2 : ℂ) ^ n) *
      ((if u = y₂ then (1 : ℂ) else 0) - 1 / (2 : ℂ) ^ n) =
      (if u = y₁ then (if y₁ = y₂ then (1 : ℂ) else 0) else 0) -
      (if u = y₁ then 1 / (2 : ℂ) ^ n else 0) -
      (if u = y₂ then 1 / (2 : ℂ) ^ n else 0) +
      1 / ((2 : ℂ) ^ n * (2 : ℂ) ^ n) := by
    intro u
    by_cases h1 : u = y₁ <;> by_cases h2 : u = y₂
    · subst h1; subst h2; simp; ring
    · subst h1; simp [h2]; ring
    · subst h2; simp [h1]; ring
    · simp [h1, h2]
  simp_rw [hExpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hCard]
  by_cases h12 : y₁ = y₂ <;> simp [h12]

/-- Single-register uniform sum under `compLocalMat`: compressing `2^(-n/2) ∑_y |y⟩` yields `|none⟩`! -/
theorem compLocalMat_sum_eq_none (n : ℕ) (outOpt : Option (BitVec n)) :
    (∑ y : BitVec n, compLocalMat n outOpt y / (Real.sqrt ((2 : ℝ) ^ n) : ℂ)) =
      if outOpt = none then 1 else 0 := by
  have hMPosR : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hMNe : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n two_ne_zero
  have hsMSq : ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)) * ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)) = (2 : ℂ) ^ n := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hMPosR.le]
    push_cast; rfl
  have hsMNe : (Real.sqrt ((2 : ℝ) ^ n) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ n) := Real.sqrt_pos.mpr hMPosR
    exact_mod_cast this.ne'
  have hCard : (Fintype.card (BitVec n) : ℂ) = (2 : ℂ) ^ n := by
    rw [card_bitVec_eq]; push_cast; rfl
  cases outOpt with
  | none =>
    simp only [compLocalMat, div_div, hsMSq, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hCard, mul_div_cancel₀ _ hMNe, ↓reduceIte]
  | some u =>
    simp only [compLocalMat, reduceCtorEq, ↓reduceIte, ← Finset.sum_div, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hCard]
    rw [mul_one, div_self hMNe, sub_self, zero_div]

/-- **Core Local Intertwining Lemma (`cOLocalMat_mul_compLocalMat`):**
In the response Fourier basis `ŷ`, a standard phase kickback `|v⟩ ↦ χ(ŷ, v) |v⟩` followed by
`compLocalMat` equals `compLocalMat` followed by Zhandry's `cOLocalMat n ŷ` (`[CFHL21]` Lemma 4.3)! -/
theorem cOLocalMat_mul_compLocalMat (n : ℕ) (ŷ : BitVec n)
    (outOpt : Option (BitVec n)) (v : BitVec n) :
    (∑ r : Option (BitVec n), cOLocalMat n ŷ outOpt r * compLocalMat n r v) =
      compLocalMat n outOpt v * walshChar ŷ v := by
  by_cases hŷ0 : ŷ = 0
  · subst hŷ0
    rw [walshChar_zero_left, mul_one]
    rw [Finset.sum_eq_single outOpt]
    · simp [cOLocalMat]
    · intro r _ hNe; simp [cOLocalMat, hNe.symm]
    · intro hNot; exact False.elim (hNot (Finset.mem_univ _))
  have hMPosR : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hMNe : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n two_ne_zero
  have hsMSq : ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)) * ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)) = (2 : ℂ) ^ n := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hMPosR.le]
    push_cast; rfl
  have hsMNe : (Real.sqrt ((2 : ℝ) ^ n) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ n) := Real.sqrt_pos.mpr hMPosR
    exact_mod_cast this.ne'
  have hCard : (Fintype.card (BitVec n) : ℂ) = (2 : ℂ) ^ n := by
    rw [card_bitVec_eq]; push_cast; rfl
  have hSumZero := sum_walshChar_eq_zero_of_ne_zero hŷ0
  rw [Fintype.sum_option]
  simp only [cOLocalMat, hŷ0, ↓reduceIte, compLocalMat]
  cases outOpt with
  | none =>
    simp only [zero_mul, zero_add]
    have hTerm : ∀ r : BitVec n,
        (walshChar ŷ r / (Real.sqrt ((2 : ℝ) ^ n) : ℂ)) *
          ((if r = v then (1 : ℂ) else 0) - 1 / (2 : ℂ) ^ n) =
        (if r = v then walshChar ŷ v / (Real.sqrt ((2 : ℝ) ^ n) : ℂ) else 0) -
        walshChar ŷ r / ((Real.sqrt ((2 : ℝ) ^ n) : ℂ) * (2 : ℂ) ^ n) := by
      intro r
      by_cases hrv : r = v
      · subst hrv; simp; field_simp [hsMNe, hMNe]
      · simp [hrv]; field_simp [hsMNe, hMNe]
    simp_rw [hTerm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← Finset.sum_div, hSumZero, zero_div, sub_zero]
    ring
  | some u =>
    have hNone : (walshChar ŷ u / (Real.sqrt ((2 : ℝ) ^ n) : ℂ)) *
        (1 / (Real.sqrt ((2 : ℝ) ^ n) : ℂ)) = walshChar ŷ u / (2 : ℂ) ^ n := by
      rw [div_mul_div_comm, mul_one, hsMSq]
    rw [hNone]
    have hTerm : ∀ r : BitVec n,
        ((if u = r then walshChar ŷ r else 0) +
          (1 - walshChar ŷ u - walshChar ŷ r) / (2 : ℂ) ^ n) *
        ((if r = v then (1 : ℂ) else 0) - 1 / (2 : ℂ) ^ n) =
        (if r = v then (if u = v then walshChar ŷ v else 0) else 0) +
        (if r = v then (1 - walshChar ŷ u - walshChar ŷ v) / (2 : ℂ) ^ n else 0) -
        (if r = u then walshChar ŷ u / (2 : ℂ) ^ n else 0) -
        (1 - walshChar ŷ u) / ((2 : ℂ) ^ n * (2 : ℂ) ^ n) +
        walshChar ŷ r / ((2 : ℂ) ^ n * (2 : ℂ) ^ n) := by
      intro r
      by_cases hrv : r = v <;> by_cases hur : u = r
      · subst hrv; subst hur; simp; field_simp [hMNe]; ring
      · subst hrv; simp [hur, Ne.symm hur]; field_simp [hMNe]; ring
      · subst hur; simp [hrv]; field_simp [hMNe]; ring
      · simp [hrv, hur, Ne.symm hur]; field_simp [hMNe]; ring
    simp_rw [hTerm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hCard, ← Finset.sum_div, hSumZero, zero_div, add_zero]
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte]
      field_simp [hMNe]
      ring
    · simp only [huv, ↓reduceIte]
      field_simp [hMNe]
      ring

/-- Joint basis for the purified standard random oracle: `(QromBasis X Z n) × (X → BitVec n)`. -/
abbrev StdJointBasis (X Z : Type) (n : ℕ) := QromBasis X Z n × (X → BitVec n)

/-- Uniform superposition `|UniformDb⟩ = 2^(-|X|*n/2) ∑_H |H⟩` paired with `A.init`. -/
noncomputable def initStdPurifiedState {X Z : Type} [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] {n Q : ℕ}
    (A : UnitaryQromAdversary X Z n Q) : EuclideanSpace ℂ (StdJointBasis X Z n) :=
  let scale : ℂ := (Real.sqrt ((2 : ℝ) ^ (Fintype.card X * n)) : ℂ)
  (EuclideanSpace.equiv (StdJointBasis X Z n) ℂ).symm
    (fun ⟨q, _H⟩ => A.init q / scale)

/-- Lift an adversary unitary `U` to `U ⊗ I_H` on `StdJointBasis X Z n`. -/
def liftStdAdvMat {X Z : Type} [Fintype X] [DecidableEq X] [DecidableEq Z] {n : ℕ}
    (U : Matrix (QromBasis X Z n) (QromBasis X Z n) ℂ) :
    Matrix (StdJointBasis X Z n) (StdJointBasis X Z n) ℂ :=
  fun ⟨q', H'⟩ ⟨q, H⟩ => if H' = H then U q' q else 0

/-- Purified standard QROM query unitary `|x, y, z, H⟩ ↦ |x, y ⊕ H x, z, H⟩`. -/
def stdPurifiedQueryMat (X Z : Type) [Fintype X] [DecidableEq X] [DecidableEq Z] (n : ℕ) :
    Matrix (StdJointBasis X Z n) (StdJointBasis X Z n) ℂ :=
  fun ⟨q', H'⟩ ⟨q, H⟩ => if H' = H then stdOracleMat H q' q else 0

/-- Execute `q` queries of `A` on the purified uniform random-oracle joint state. -/
noncomputable def runStdPurifiedPrefix {X Z : Type} [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] {n Q : ℕ}
    (A : UnitaryQromAdversary X Z n Q) :
    (q : ℕ) → (hq : q ≤ Q) → EuclideanSpace ℂ (StdJointBasis X Z n)
  | 0, h0 => applyMat (liftStdAdvMat (A.U ⟨0, Nat.lt_succ_of_le h0⟩)) (initStdPurifiedState A)
  | q + 1, hq =>
    let prev := runStdPurifiedPrefix A q (Nat.le_of_succ_le hq)
    applyMat (liftStdAdvMat (A.U ⟨q + 1, Nat.lt_succ_of_le hq⟩))
      (applyMat (stdPurifiedQueryMat X Z n) prev)

/-- Fiberwise purification identity: at every fixed function `H`, the purified state equals
`2^(-|X|*n/2) * runStdQromPrefix A H q hq`! -/
theorem runStdPurifiedPrefix_apply {X Z : Type} [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] {n Q : ℕ}
    (A : UnitaryQromAdversary X Z n Q) :
    ∀ (q : ℕ) (hq : q ≤ Q) (b : QromBasis X Z n) (H : X → BitVec n),
      runStdPurifiedPrefix A q hq (b, H) =
        runStdQromPrefix A H q hq b / (Real.sqrt ((2 : ℝ) ^ (Fintype.card X * n)) : ℂ)
  | 0, h0, b, H => by
    rw [runStdPurifiedPrefix, runStdQromPrefix, applyMat_apply, applyMat_apply,
      Fintype.sum_prod_type (α₁ := QromBasis X Z n) (α₂ := X → BitVec n), Finset.sum_div]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [Finset.sum_eq_single H]
    · simp [liftStdAdvMat, initStdPurifiedState, mul_div_assoc]
    · intro H' _ hNe; simp [liftStdAdvMat, hNe.symm]
    · intro hNot; exact False.elim (hNot (Finset.mem_univ _))
  | q + 1, hq, b, H => by
    have hMid : ∀ b₁ : QromBasis X Z n,
        applyMat (stdPurifiedQueryMat X Z n)
          (runStdPurifiedPrefix A q (Nat.le_of_succ_le hq)) (b₁, H) =
        applyMat (stdOracleMat H) (runStdQromPrefix A H q (Nat.le_of_succ_le hq)) b₁ /
          (Real.sqrt ((2 : ℝ) ^ (Fintype.card X * n)) : ℂ) := by
      intro b₁
      rw [applyMat_apply, applyMat_apply, Fintype.sum_prod_type, Finset.sum_div]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.sum_eq_single H]
      · simp [stdPurifiedQueryMat, runStdPurifiedPrefix_apply A q (Nat.le_of_succ_le hq) b' H,
          mul_div_assoc]
      · intro H' _ hNe; simp [stdPurifiedQueryMat, hNe.symm]
      · intro hNot; exact False.elim (hNot (Finset.mem_univ _))
    simp only [runStdPurifiedPrefix, runStdQromPrefix]
    rw [applyMat_apply, applyMat_apply,
      Fintype.sum_prod_type (α₁ := QromBasis X Z n) (α₂ := X → BitVec n), Finset.sum_div]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finset.sum_eq_single H]
    · simp only [liftStdAdvMat, ↓reduceIte, hMid b₁, mul_div_assoc]
    · intro H' _ hNe; simp [liftStdAdvMat, hNe.symm]
    · intro hNot; exact False.elim (hNot (Finset.mem_univ _))

/-- Response-register Walsh–Hadamard unitary `I_X ⊗ H_n ⊗ I_Z` on `QromBasis X Z n`. -/
noncomputable def respHadamardMat (X Z : Type) [DecidableEq X] [DecidableEq Z] (n : ℕ) :
    Matrix (QromBasis X Z n) (QromBasis X Z n) ℂ :=
  fun ⟨x', ŷ, z'⟩ ⟨x, y, z⟩ =>
    if x' = x ∧ z' = z then bvHadamardMat n ŷ y else 0

theorem respHadamardMat_conjTranspose (X Z : Type) [DecidableEq X] [DecidableEq Z] (n : ℕ) :
    (respHadamardMat X Z n)ᴴ = respHadamardMat X Z n := by
  ext ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩
  simp only [Matrix.conjTranspose_apply, respHadamardMat]
  by_cases h : x₂ = x₁ ∧ z₂ = z₁
  · rcases h with ⟨rfl, rfl⟩
    have hEntry := congrFun (congrFun (bvHadamardMat_conjTranspose n) y₁) y₂
    simpa [Matrix.conjTranspose_apply] using hEntry
  · have hSym : ¬ (x₁ = x₂ ∧ z₁ = z₂) := fun ⟨h1, h2⟩ => h ⟨h1.symm, h2.symm⟩
    simp [h, hSym]

theorem respHadamardMat_mul_self (X Z : Type) [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] (n : ℕ) :
    respHadamardMat X Z n * respHadamardMat X Z n = 1 := by
  ext ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [respHadamardMat, Prod.mk.injEq]
  by_cases hxz : x₁ = x₂ ∧ z₁ = z₂
  · rcases hxz with ⟨rfl, rfl⟩
    rw [Finset.sum_eq_single x₁]
    · simp only [true_and, and_true]
      have hSwap :
          (∑ y : BitVec n, ∑ z : Z,
            (if z₁ = z then bvHadamardMat n y₁ y else 0) *
            (if z = z₁ then bvHadamardMat n y y₂ else 0)) =
          ∑ y : BitVec n, bvHadamardMat n y₁ y * bvHadamardMat n y y₂ := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single z₁]
        · simp
        · intro z _ hNe; simp [hNe]
        · intro hNot; exact False.elim (hNot (Finset.mem_univ _))
      rw [hSwap]
      have hEntry := congrFun (congrFun (bvHadamardMat_mul_self n) y₁) y₂
      simpa [Matrix.mul_apply, Matrix.one_apply] using hEntry
    · intro x _ hNe
      refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => ?_
      simp [hNe.symm]
    · intro hNot; exact False.elim (hNot (Finset.mem_univ _))
  · have hGoal : ¬ (x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂) := fun ⟨h1, _, h3⟩ => hxz ⟨h1, h3⟩
    simp only [hGoal, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
      Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : x₁ = x ∧ z₁ = z
    · rcases h1 with ⟨rfl, rfl⟩
      simp [hxz]
    · simp [h1]

theorem respHadamardMat_unitary (X Z : Type) [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] (n : ℕ) :
    IsUnitaryMat (respHadamardMat X Z n) := by
  unfold IsUnitaryMat
  rw [respHadamardMat_conjTranspose, respHadamardMat_mul_self]

/-- Conjugate an adversary `A` into the response Fourier basis `ŷ`:
`init ↦ (I_X ⊗ H_n ⊗ I_Z) A.init` and `U_t ↦ (I_X ⊗ H_n ⊗ I_Z) U_t (I_X ⊗ H_n ⊗ I_Z)`. -/
noncomputable def fourierConjAdv {X Z : Type} [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] {n Q : ℕ}
    (A : UnitaryQromAdversary X Z n Q) : UnitaryQromAdversary X Z n Q where
  init := applyMat (respHadamardMat X Z n) A.init
  init_norm := by
    rw [unitary_preserves_norm (respHadamardMat_unitary X Z n), A.init_norm]
  U := fun t => respHadamardMat X Z n * A.U t * respHadamardMat X Z n
  U_unitary := fun t =>
    isUnitaryMat_mul
      (isUnitaryMat_mul (respHadamardMat_unitary X Z n) (A.U_unitary t))
      (respHadamardMat_unitary X Z n)

/-- Full database compression + response-Hadamard isometry `W = (I_X ⊗ H_n ⊗ I_Z) ⊗ (⨂_x compLocalMat)`
mapping purified standard states `StdJointBasis X Z n` to compressed states `CompJointBasis X Z n`! -/
noncomputable def stdToCompIsometryMat (X Z : Type) [Fintype X] [DecidableEq X]
    [DecidableEq Z] (n : ℕ) :
    Matrix (CompJointBasis X Z n) (StdJointBasis X Z n) ℂ :=
  fun ⟨q', D⟩ ⟨q, H⟩ =>
    respHadamardMat X Z n q' q * (∏ x : X, compLocalMat n (D x) (H x))

/-- Coordinatewise tensor-product summation identity:
`∑_{H : X → α} ∏_{x : X} f x (H x) = ∏_{x : X} ∑_{a : α} f x a`. -/
private theorem sum_pi_prod_eq_prod_sum {X α : Type*} [Fintype X] [DecidableEq X] [Fintype α]
    (f : X → α → ℂ) :
    (∑ H : X → α, ∏ x : X, f x (H x)) = ∏ x : X, ∑ a : α, f x a :=
  (Fintype.prod_sum f).symm

/-- `stdToCompIsometryMat` is a Hilbert-space isometry (`Wᴴ * W = 1`), preserving all norms and
inner products! -/
theorem stdToCompIsometryMat_isometry (X Z : Type) [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] (n : ℕ) :
    (stdToCompIsometryMat X Z n)ᴴ * stdToCompIsometryMat X Z n = 1 := by
  ext ⟨q₁, H₁⟩ ⟨q₂, H₂⟩
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, stdToCompIsometryMat, star_mul', star_prod,
    Prod.mk.injEq]
  have hFactor :
      (∑ q' : QromBasis X Z n, ∑ D : CompDb X n,
        (star (respHadamardMat X Z n q' q₁) * ∏ x : X, star (compLocalMat n (D x) (H₁ x))) *
        (respHadamardMat X Z n q' q₂ * ∏ x : X, compLocalMat n (D x) (H₂ x))) =
      (∑ q' : QromBasis X Z n,
        star (respHadamardMat X Z n q' q₁) * respHadamardMat X Z n q' q₂) *
      (∑ D : CompDb X n,
        ∏ x : X, (star (compLocalMat n (D x) (H₁ x)) * compLocalMat n (D x) (H₂ x))) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  rw [hFactor]
  have hAdvEntry := congrFun (congrFun (respHadamardMat_unitary X Z n) q₁) q₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hAdvEntry
  rw [hAdvEntry, sum_pi_prod_eq_prod_sum
    (fun x outOpt => star (compLocalMat n outOpt (H₁ x)) * compLocalMat n outOpt (H₂ x))]
  have hDbProd :
      (∏ x : X, ∑ outOpt : Option (BitVec n),
        star (compLocalMat n outOpt (H₁ x)) * compLocalMat n outOpt (H₂ x)) =
      if H₁ = H₂ then 1 else 0 := by
    have hEach : ∀ x : X,
        (∑ outOpt : Option (BitVec n),
          star (compLocalMat n outOpt (H₁ x)) * compLocalMat n outOpt (H₂ x)) =
        if H₁ x = H₂ x then 1 else 0 := by
      intro x
      have hLoc := congrFun (congrFun (compLocalMat_isometry n) (H₁ x)) (H₂ x)
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hLoc
    simp_rw [hEach]
    by_cases hH : H₁ = H₂
    · subst hH; simp
    · rw [ite_eq_right hH]
      obtain ⟨x₀, hx₀⟩ : ∃ x₀ : X, H₁ x₀ ≠ H₂ x₀ := by
        by_contra hAll; push Not at hAll; exact hH (funext hAll)
      exact Finset.prod_eq_zero (Finset.mem_univ x₀) (ite_eq_right hx₀)
  rw [hDbProd]
  by_cases hq : q₁ = q₂ <;> by_cases hH : H₁ = H₂ <;> simp [hq, hH]

/-- Isometric norm preservation for rectangular `M` satisfying `Mᴴ * M = 1`. -/
theorem applyRectIsometry_norm {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (M : Matrix β α ℂ) (hIso : Mᴴ * M = 1) (ψ : EuclideanSpace ℂ α) :
    ‖(EuclideanSpace.equiv β ℂ).symm (M *ᵥ EuclideanSpace.equiv α ℂ ψ)‖ = ‖ψ‖ := by
  let φ : EuclideanSpace ℂ β := (EuclideanSpace.equiv β ℂ).symm (M *ᵥ EuclideanSpace.equiv α ℂ ψ)
  have hSq : ‖φ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
    have hInner : inner ℂ φ φ = inner ℂ ψ ψ := by
      simp only [φ, PiLp.inner_apply, RCLike.inner_apply, Matrix.mulVec, dotProduct,
        EuclideanSpace.equiv, PiLp.coe_symm_continuousLinearEquiv, PiLp.coe_continuousLinearEquiv,
        starRingEnd_apply, star_sum, star_mul']
      calc
        ∑ b : β, (∑ a₂ : α, M b a₂ * ψ a₂) * (∑ a₁ : α, star (M b a₁) * star (ψ a₁))
            = ∑ a₁ : α, ∑ a₂ : α,
                ((∑ b : β, star (M b a₁) * M b a₂) * ψ a₂ * star (ψ a₁)) := by
              simp_rw [Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a₁ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a₂ _ => ?_
              refine Finset.sum_congr rfl fun b _ => by ring
        _ = ∑ a₁ : α, ψ a₁ * star (ψ a₁) := by
              refine Finset.sum_congr rfl fun a₁ _ => ?_
              rw [Finset.sum_eq_single a₁]
              · have h1 := congrFun (congrFun hIso a₁) a₁
                simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
                  ↓reduceIte] at h1
                rw [h1, one_mul]
              · intro a₂ _ hNe
                have h0 := congrFun (congrFun hIso a₁) a₂
                simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
                  ite_eq_right (Ne.symm hNe)] at h0
                rw [h0, zero_mul, zero_mul]
              · intro hNot; exact False.elim (hNot (Finset.mem_univ _))
    rw [hInner]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq

/-- Apply `stdToCompIsometryMat` to map a purified standard state into `CompJointBasis X Z n`. -/
noncomputable def compressPurifiedState {X Z : Type} [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] {n : ℕ}
    (Ψ : EuclideanSpace ℂ (StdJointBasis X Z n)) :
    EuclideanSpace ℂ (CompJointBasis X Z n) :=
  (EuclideanSpace.equiv (CompJointBasis X Z n) ℂ).symm
    (stdToCompIsometryMat X Z n *ᵥ EuclideanSpace.equiv (StdJointBasis X Z n) ℂ Ψ)

theorem compressPurifiedState_norm {X Z : Type} [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] {n : ℕ}
    (Ψ : EuclideanSpace ℂ (StdJointBasis X Z n)) :
    ‖compressPurifiedState Ψ‖ = ‖Ψ‖ :=
  applyRectIsometry_norm (stdToCompIsometryMat X Z n)
    (stdToCompIsometryMat_isometry X Z n) Ψ

/-- **Initial State Compression (`compressPurifiedState_init`):**
Compressing `initStdPurifiedState A` yields `initCompState (fourierConjAdv A)` (`A.init` transformed
into the response Fourier basis tensored with `|emptyCompDb⟩`)! -/
theorem compressPurifiedState_init {X Z : Type} [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] {n Q : ℕ}
    (A : UnitaryQromAdversary X Z n Q) :
    compressPurifiedState (initStdPurifiedState A) = initCompState (fourierConjAdv A) := by
  have hScaleFactor :
      (∏ _x : X, (Real.sqrt ((2 : ℝ) ^ n) : ℂ)) =
        (Real.sqrt ((2 : ℝ) ^ (Fintype.card X * n)) : ℂ) := by
    have hSqrtPow : ∀ k : ℕ, (Real.sqrt ((2 : ℝ) ^ n)) ^ k = Real.sqrt (((2 : ℝ) ^ n) ^ k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_succ, ih, ← Real.sqrt_mul (by positivity)]
    rw [Finset.prod_const, Finset.card_univ, ← Complex.ofReal_pow, hSqrtPow, ← pow_mul, mul_comm n]
  ext ⟨q', D⟩
  simp only [compressPurifiedState, initStdPurifiedState, initCompState, fourierConjAdv,
    stdToCompIsometryMat, Matrix.mulVec, dotProduct, applyMat_apply,
    EuclideanSpace.equiv, PiLp.coe_symm_continuousLinearEquiv, PiLp.coe_continuousLinearEquiv]
  simp_rw [Fintype.sum_prod_type (α₁ := QromBasis X Z n) (α₂ := X → BitVec n)]
  rw [← hScaleFactor]
  have hEachQ : ∀ q : QromBasis X Z n,
      (∑ H : X → BitVec n,
        (respHadamardMat X Z n q' q * ∏ x : X, compLocalMat n (D x) (H x)) *
          (A.init q / ∏ _x : X, (Real.sqrt ((2 : ℝ) ^ n) : ℂ))) =
      (if D = emptyCompDb X n then (1 : ℂ) else 0) *
        (respHadamardMat X Z n q' q * A.init q) := by
    intro q
    have hPull :
        (∑ H : X → BitVec n,
          (respHadamardMat X Z n q' q * ∏ x : X, compLocalMat n (D x) (H x)) *
            (A.init q / ∏ _x : X, (Real.sqrt ((2 : ℝ) ^ n) : ℂ))) =
        (respHadamardMat X Z n q' q * A.init q) *
          (∑ H : X → BitVec n,
            ∏ x : X, (compLocalMat n (D x) (H x) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun H _ => ?_
      rw [Finset.prod_div_distrib]
      ring
    rw [hPull, sum_pi_prod_eq_prod_sum
      (fun x y => compLocalMat n (D x) y / (Real.sqrt ((2 : ℝ) ^ n) : ℂ))]
    simp_rw [compLocalMat_sum_eq_none]
    by_cases hEmpty : D = emptyCompDb X n
    · subst hEmpty
      simp [emptyCompDb]
    · obtain ⟨x₀, hx₀⟩ : ∃ x₀ : X, D x₀ ≠ none := by
        by_contra hAll; push Not at hAll; exact hEmpty (funext hAll)
      rw [ite_eq_right hEmpty, zero_mul,
        Finset.prod_eq_zero (Finset.mem_univ x₀) (ite_eq_right hx₀), mul_zero]
  simp_rw [hEachQ]
  by_cases hD : D = emptyCompDb X n <;> simp [hD]

/-- **Adversary Step Intertwining (`compressPurifiedState_liftStdAdvMat`):**
Compressing `(U ⊗ I_H) Ψ` equals `((H_Y U H_Y) ⊗ I_D) (compressPurifiedState Ψ)`! -/
theorem compressPurifiedState_liftStdAdvMat {X Z : Type} [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] {n : ℕ}
    (U : Matrix (QromBasis X Z n) (QromBasis X Z n) ℂ)
    (Ψ : EuclideanSpace ℂ (StdJointBasis X Z n)) :
    compressPurifiedState (applyMat (liftStdAdvMat U) Ψ) =
      applyMat (liftAdvMat (respHadamardMat X Z n * U * respHadamardMat X Z n))
        (compressPurifiedState Ψ) := by
  -- Use `U = H_Y * (H_Y * U * H_Y) * H_Y` since `H_Y * H_Y = 1`!
  let U' := respHadamardMat X Z n * U * respHadamardMat X Z n
  have hIdL : respHadamardMat X Z n * U = U' * respHadamardMat X Z n := by
    dsimp only [U']
    rw [Matrix.mul_assoc, respHadamardMat_mul_self, Matrix.mul_one]
  ext ⟨q', D⟩
  simp only [compressPurifiedState, applyMat_apply, Matrix.mulVec, dotProduct,
    stdToCompIsometryMat, liftStdAdvMat, liftAdvMat,
    EuclideanSpace.equiv, PiLp.coe_symm_continuousLinearEquiv, PiLp.coe_continuousLinearEquiv]
  simp_rw [Fintype.sum_prod_type (α₁ := QromBasis X Z n) (α₂ := X → BitVec n),
    Fintype.sum_prod_type (α₁ := QromBasis X Z n) (α₂ := CompDb X n)]
  have hLHS :
      (∑ q₁ : QromBasis X Z n, ∑ H : X → BitVec n,
        (respHadamardMat X Z n q' q₁ * ∏ x : X, compLocalMat n (D x) (H x)) *
        (∑ q : QromBasis X Z n, ∑ H₀ : X → BitVec n,
          (if H = H₀ then U q₁ q else 0) * Ψ (q, H₀))) =
      ∑ q : QromBasis X Z n, ∑ H : X → BitVec n,
        ((respHadamardMat X Z n * U) q' q) *
        (∏ x : X, compLocalMat n (D x) (H x)) * Ψ (q, H) := by
    calc
      _ = ∑ q₁ : QromBasis X Z n, ∑ H : X → BitVec n,
            (respHadamardMat X Z n q' q₁ * ∏ x : X, compLocalMat n (D x) (H x)) *
            (∑ q : QromBasis X Z n, U q₁ q * Ψ (q, H)) := by
          refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun H _ => ?_
          congr 1
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_eq_single H]
          · simp
          · intro H₀ _ hNe; simp [hNe.symm]
          · intro hNot; exact False.elim (hNot (Finset.mem_univ _))
      _ = ∑ q : QromBasis X Z n, ∑ H : X → BitVec n,
            (∑ q₁ : QromBasis X Z n, respHadamardMat X Z n q' q₁ * U q₁ q) *
            (∏ x : X, compLocalMat n (D x) (H x)) * Ψ (q, H) := by
          calc
            (∑ q₁ : QromBasis X Z n, ∑ H : X → BitVec n,
              (respHadamardMat X Z n q' q₁ * ∏ x : X, compLocalMat n (D x) (H x)) *
              (∑ q : QromBasis X Z n, U q₁ q * Ψ (q, H)))
                = ∑ q₁ : QromBasis X Z n, ∑ q : QromBasis X Z n, ∑ H : X → BitVec n,
                    (respHadamardMat X Z n q' q₁ * ∏ x : X, compLocalMat n (D x) (H x)) *
                    (U q₁ q * Ψ (q, H)) := by
                  refine Finset.sum_congr rfl fun q₁ _ => ?_
                  simp_rw [Finset.mul_sum]
                  exact Finset.sum_comm
            _ = ∑ q : QromBasis X Z n, ∑ q₁ : QromBasis X Z n, ∑ H : X → BitVec n,
                  (respHadamardMat X Z n q' q₁ * ∏ x : X, compLocalMat n (D x) (H x)) *
                  (U q₁ q * Ψ (q, H)) := Finset.sum_comm
            _ = ∑ q : QromBasis X Z n, ∑ H : X → BitVec n, ∑ q₁ : QromBasis X Z n,
                  (respHadamardMat X Z n q' q₁ * ∏ x : X, compLocalMat n (D x) (H x)) *
                  (U q₁ q * Ψ (q, H)) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := by
                  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun H _ => ?_
                  rw [Finset.sum_mul, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun q₁ _ => by ring
      _ = _ := by rfl
  have hRHS :
      (∑ q₁ : QromBasis X Z n, ∑ D₁ : CompDb X n,
        (if D = D₁ then U' q' q₁ else 0) *
        (∑ q : QromBasis X Z n, ∑ H : X → BitVec n,
          (respHadamardMat X Z n q₁ q * ∏ x : X, compLocalMat n (D₁ x) (H x)) * Ψ (q, H))) =
      ∑ q : QromBasis X Z n, ∑ H : X → BitVec n,
        ((U' * respHadamardMat X Z n) q' q) *
        (∏ x : X, compLocalMat n (D x) (H x)) * Ψ (q, H) := by
    calc
      _ = ∑ q₁ : QromBasis X Z n,
            U' q' q₁ *
            (∑ q : QromBasis X Z n, ∑ H : X → BitVec n,
              (respHadamardMat X Z n q₁ q * ∏ x : X, compLocalMat n (D x) (H x)) * Ψ (q, H)) := by
          refine Finset.sum_congr rfl fun q₁ _ => ?_
          rw [Finset.sum_eq_single D]
          · simp
          · intro D₁ _ hNe; simp [hNe.symm]
          · intro hNot; exact False.elim (hNot (Finset.mem_univ _))
      _ = ∑ q : QromBasis X Z n, ∑ H : X → BitVec n,
            (∑ q₁ : QromBasis X Z n, U' q' q₁ * respHadamardMat X Z n q₁ q) *
            (∏ x : X, compLocalMat n (D x) (H x)) * Ψ (q, H) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun H _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun q₁ _ => by ring
      _ = _ := by rfl
  rw [hLHS, hRHS, hIdL]

/-- **Oracle Query Intertwining (`compressPurifiedState_stdPurifiedQueryMat`):**
Compressing a standard purified query `stdPurifiedQueryMat` equals applying Zhandry's compressed
oracle query `cOQueryMat`! -/
theorem compressPurifiedState_stdPurifiedQueryMat {X Z : Type} [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] {n : ℕ}
    (Ψ : EuclideanSpace ℂ (StdJointBasis X Z n)) :
    compressPurifiedState (applyMat (stdPurifiedQueryMat X Z n) Ψ) =
      applyMat (cOQueryMat X Z n) (compressPurifiedState Ψ) := by
  -- Prove at the matrix level: `W * stdPurifiedQueryMat = cOQueryMat * W`.
  suffices hMat : stdToCompIsometryMat X Z n * stdPurifiedQueryMat X Z n =
      cOQueryMat X Z n * stdToCompIsometryMat X Z n by
    ext b
    change ((stdToCompIsometryMat X Z n) *ᵥ ((stdPurifiedQueryMat X Z n) *ᵥ
        EuclideanSpace.equiv _ ℂ Ψ)) b =
      ((cOQueryMat X Z n) *ᵥ ((stdToCompIsometryMat X Z n) *ᵥ
        EuclideanSpace.equiv _ ℂ Ψ)) b
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hMat]
  ext ⟨⟨x', ŷ', z'⟩, D'⟩ ⟨⟨x, y, z⟩, H⟩
  rw [Matrix.mul_apply, Matrix.mul_apply,
    Fintype.sum_prod_type (α₁ := QromBasis X Z n) (α₂ := X → BitVec n),
    Fintype.sum_prod_type (α₁ := QromBasis X Z n) (α₂ := CompDb X n)]
  -- Left-hand side: `stdPurifiedQueryMat` sends `((x, y, z), H)` to `((x, y ^^^ H x, z), H)`.
  have hLHS :
      (∑ q₁ : QromBasis X Z n, ∑ H₁ : X → BitVec n,
        stdToCompIsometryMat X Z n ((x', ŷ', z'), D') (q₁, H₁) *
        stdPurifiedQueryMat X Z n (q₁, H₁) ((x, y, z), H)) =
      if x' = x ∧ z' = z then
        bvHadamardMat n ŷ' y * walshChar ŷ' (H x) *
          (∏ w : X, compLocalMat n (D' w) (H w))
      else 0 := by
    rw [Finset.sum_eq_single (x, y ^^^ H x, z)]
    · rw [Finset.sum_eq_single H]
      · simp only [stdToCompIsometryMat, stdPurifiedQueryMat, stdOracleMat, respHadamardMat,
          bvHadamardMat, ↓reduceIte, true_and, mul_one]
        by_cases hxz : x' = x ∧ z' = z
        · simp only [hxz, and_self, ↓reduceIte, walshChar_xor_right]
          ring
        · simp [hxz]
      · intro H₁ _ hNe; simp [stdPurifiedQueryMat, hNe]
      · intro hNot; exact False.elim (hNot (Finset.mem_univ _))
    · rintro ⟨x₁, y₁, z₁⟩ _ hNe
      refine Finset.sum_eq_zero fun H₁ _ => ?_
      by_cases hH : H₁ = H
      · subst H₁
        simp only [stdPurifiedQueryMat, stdOracleMat, ↓reduceIte]
        rw [ite_eq_right (fun ⟨hx, hy, hz⟩ => hNe (by subst hx; subst hy; subst hz; rfl)),
          mul_zero]
      · simp [stdPurifiedQueryMat, hH]
    · intro hNot; exact False.elim (hNot (Finset.mem_univ _))
  -- Right-hand side: `cOQueryMat` acts only on `D x` via `cOLocalMat n ŷ'`!
  have hRHS :
      (∑ q₁ : QromBasis X Z n, ∑ D : CompDb X n,
        cOQueryMat X Z n ((x', ŷ', z'), D') (q₁, D) *
        stdToCompIsometryMat X Z n (q₁, D) ((x, y, z), H)) =
      if x' = x ∧ z' = z then
        bvHadamardMat n ŷ' y * walshChar ŷ' (H x) *
          (∏ w : X, compLocalMat n (D' w) (H w))
      else 0 := by
    rw [Finset.sum_eq_single (x', ŷ', z')]
    · simp only [cOQueryMat, stdToCompIsometryMat, respHadamardMat, true_and]
      by_cases hxz : x' = x ∧ z' = z
      · rcases hxz with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        -- Only `D = Function.update D' x' r` (`r : Option (BitVec n)`) satisfies `∀ w ≠ x', D' w = D w`!
        have hBij :
            (∑ r : Option (BitVec n),
              cOLocalMat n ŷ' (D' x') r *
              (bvHadamardMat n ŷ' y *
                ∏ w : X, compLocalMat n (Function.update D' x' r w) (H w))) =
            ∑ D ∈ (Finset.univ : Finset (CompDb X n)).filter (fun D => ∀ w ≠ x', D' w = D w),
              cOLocalMat n ŷ' (D' x') (D x') *
              (bvHadamardMat n ŷ' y * ∏ w : X, compLocalMat n (D w) (H w)) := by
          refine Finset.sum_bij (fun r _ => Function.update D' x' r) ?_ ?_ ?_ ?_
          · intro r _
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw => ?_⟩
            simp [Function.update, hw]
          · intro r₁ _ r₂ _ hEq
            have := congrFun hEq x'
            simpa [Function.update] using this
          · intro D hD
            have hW := (Finset.mem_filter.mp hD).2
            refine ⟨D x', Finset.mem_univ _, funext fun w => ?_⟩
            by_cases hw : w = x'
            · subst hw; simp [Function.update]
            · simp [Function.update, hw, (hW w hw).symm]
          · intro r _; simp [Function.update]
        have hFilt :
            (∑ D : CompDb X n,
              (if ∀ w ≠ x', D' w = D w then cOLocalMat n ŷ' (D' x') (D x') else 0) *
              (bvHadamardMat n ŷ' y * ∏ w : X, compLocalMat n (D w) (H w))) =
            ∑ D ∈ (Finset.univ : Finset (CompDb X n)).filter (fun D => ∀ w ≠ x', D' w = D w),
              cOLocalMat n ŷ' (D' x') (D x') *
              (bvHadamardMat n ŷ' y * ∏ w : X, compLocalMat n (D w) (H w)) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun D _ => ?_
          by_cases hAll : ∀ w ≠ x', D' w = D w <;> simp [hAll]
        rw [hFilt, ← hBij]
        have hSplitProd : ∀ r : Option (BitVec n),
            (∏ w : X, compLocalMat n (Function.update D' x' r w) (H w)) =
              compLocalMat n r (H x') *
              (∏ w ∈ Finset.univ.erase x', compLocalMat n (D' w) (H w)) := by
          intro r
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x'), Function.update_self]
          congr 1
          refine Finset.prod_congr rfl fun w hw => ?_
          have hwNe : w ≠ x' := (Finset.mem_erase.mp hw).1
          simp [Function.update_of_ne hwNe]
        simp_rw [hSplitProd]
        have hFactorOut :
            (∑ r : Option (BitVec n),
              cOLocalMat n ŷ' (D' x') r *
              (bvHadamardMat n ŷ' y *
                (compLocalMat n r (H x') *
                  ∏ w ∈ Finset.univ.erase x', compLocalMat n (D' w) (H w)))) =
            bvHadamardMat n ŷ' y *
              (∑ r : Option (BitVec n), cOLocalMat n ŷ' (D' x') r * compLocalMat n r (H x')) *
              (∏ w ∈ Finset.univ.erase x', compLocalMat n (D' w) (H w)) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => by ring
        rw [hFactorOut, cOLocalMat_mul_compLocalMat]
        have hRejoin :
            compLocalMat n (D' x') (H x') *
              (∏ w ∈ Finset.univ.erase x', compLocalMat n (D' w) (H w)) =
            ∏ w : X, compLocalMat n (D' w) (H w) :=
          Finset.mul_prod_erase Finset.univ
            (fun w => compLocalMat n (D' w) (H w)) (Finset.mem_univ x')
        calc
          bvHadamardMat n ŷ' y * (compLocalMat n (D' x') (H x') * walshChar ŷ' (H x')) *
              (∏ w ∈ Finset.univ.erase x', compLocalMat n (D' w) (H w))
              = bvHadamardMat n ŷ' y * walshChar ŷ' (H x') *
                  (compLocalMat n (D' x') (H x') *
                    ∏ w ∈ Finset.univ.erase x', compLocalMat n (D' w) (H w)) := by ring
          _ = bvHadamardMat n ŷ' y * walshChar ŷ' (H x') *
                (∏ w : X, compLocalMat n (D' w) (H w)) := by rw [hRejoin]
      · simp [hxz]
    · rintro ⟨x₁, ŷ₁, z₁⟩ _ hNe
      refine Finset.sum_eq_zero fun D _ => ?_
      have hNot : ¬ (x' = x₁ ∧ ŷ' = ŷ₁ ∧ z' = z₁ ∧ ∀ w ≠ x₁, D' w = D w) := by
        rintro ⟨rfl, rfl, rfl, _⟩; exact hNe rfl
      simp [cOQueryMat, hNot]
    · intro hNot; exact False.elim (hNot (Finset.mem_univ _))
  rw [hLHS, hRHS]

/-- **Multi-Query Exact Compression Intertwining (`compressPurifiedState_runStdPurifiedPrefix`):**
For every `q ≤ Q`, compressing the `q`-query purified standard QROM state equals the `q`-query
compressed-oracle state of `fourierConjAdv A`! -/
theorem compressPurifiedState_runStdPurifiedPrefix {X Z : Type} [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] {n Q : ℕ}
    (A : UnitaryQromAdversary X Z n Q) :
    ∀ (q : ℕ) (hq : q ≤ Q),
      compressPurifiedState (runStdPurifiedPrefix A q hq) =
        runCompQromPrefix (fourierConjAdv A) q hq
  | 0, h0 => by
    unfold runStdPurifiedPrefix runCompQromPrefix
    rw [compressPurifiedState_liftStdAdvMat, compressPurifiedState_init]
    rfl
  | q + 1, hq => by
    simp only [runStdPurifiedPrefix, runCompQromPrefix]
    rw [compressPurifiedState_liftStdAdvMat, compressPurifiedState_stdPurifiedQueryMat,
        compressPurifiedState_runStdPurifiedPrefix A q (Nat.le_of_succ_le hq)]
    rfl

/-- **Walsh–Hadamard Standard↔Compressed QROM Expectation Equivalence
(`stdQrom_eq_compQrom_expectation`):**
For any unitary `Q`-query QROM adversary `A` and any arbitrary projector/observable matrix `P_adv`
on the adversary's registers `QromBasis X Z n`, the expected squared norm
`(1 / 2^(|X| * n)) * ∑_{H : X → BitVec n} ‖P_adv (runStdQromPrefix A H q hq)‖²` in the standard
uniform-random-oracle model **equals** the compressed-oracle squared norm
`‖((H_Y P_adv H_Y) ⊗ I_db) (runCompQromPrefix (fourierConjAdv A) q hq)‖²` — and in particular,
for any `(x, z)`-basis predicate `S_xz : X × Z → Prop` commuting with the response Hadamard
transform `H_Y`, equals `‖projSub (fun b => S_xz (b.1.1, b.1.2.2)) (runCompQromPrefix (fourierConjAdv A) q hq)‖²`! -/
theorem stdQrom_eq_compQrom_expectation
    {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    {n Q : ℕ} (A : UnitaryQromAdversary X Z n Q)
    (P_adv : Matrix (QromBasis X Z n) (QromBasis X Z n) ℂ)
    (q : ℕ) (hq : q ≤ Q) :
    let P_fourier := respHadamardMat X Z n * P_adv * respHadamardMat X Z n
    ((1 : ℝ) / (2 : ℝ) ^ (Fintype.card X * n)) *
      (∑ H : X → BitVec n, ‖applyMat P_adv (runStdQromPrefix A H q hq)‖ ^ 2) =
    ‖applyMat (liftAdvMat P_fourier) (runCompQromPrefix (fourierConjAdv A) q hq)‖ ^ 2 := by
  intro P_fourier
  rw [← compressPurifiedState_runStdPurifiedPrefix A q hq,
      ← compressPurifiedState_liftStdAdvMat P_adv (runStdPurifiedPrefix A q hq),
      compressPurifiedState_norm]
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
  have hMPos : (0 : ℝ) < (2 : ℝ) ^ (Fintype.card X * n) := by positivity
  have hFiber : ∀ (H : X → BitVec n) (b : QromBasis X Z n),
      applyMat (liftStdAdvMat P_adv) (runStdPurifiedPrefix A q hq) (b, H) =
        applyMat P_adv (runStdQromPrefix A H q hq) b /
          (Real.sqrt ((2 : ℝ) ^ (Fintype.card X * n)) : ℂ) := by
    intro H b
    rw [applyMat_apply, applyMat_apply, Fintype.sum_prod_type, Finset.sum_div]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [Finset.sum_eq_single H]
    · simp [liftStdAdvMat, runStdPurifiedPrefix_apply A q hq b' H, mul_div_assoc]
    · intro H' _ hNe; simp [liftStdAdvMat, hNe.symm]
    · intro hNot; exact False.elim (hNot (Finset.mem_univ _))
  have hEachH : ∀ H : X → BitVec n,
      (∑ b : QromBasis X Z n,
        ‖applyMat (liftStdAdvMat P_adv) (runStdPurifiedPrefix A q hq) (b, H)‖ ^ 2) =
      ((1 : ℝ) / (2 : ℝ) ^ (Fintype.card X * n)) *
        ‖applyMat P_adv (runStdQromPrefix A H q hq)‖ ^ 2 := by
    intro H
    simp_rw [hFiber H, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt hMPos.le]
    rw [← Finset.sum_div, ← EuclideanSpace.norm_sq_eq]
    ring
  simp_rw [hEachH, ← Finset.mul_sum]

/-- Basis-projector specialization of `stdQrom_eq_compQrom_expectation` on `(X, Y, Z)`:
diagonal basis projection matrix `diagProjMat S` satisfies `applyMat (diagProjMat S) ψ = projSub S ψ`. -/
def diagProjMat {α : Type*} [DecidableEq α] (S : α → Prop) [DecidablePred S] :
    Matrix α α ℂ :=
  fun a b => if a = b ∧ S a then 1 else 0

theorem applyMat_diagProjMat {α : Type*} [Fintype α] [DecidableEq α]
    (S : α → Prop) [DecidablePred S] (ψ : EuclideanSpace ℂ α) :
    applyMat (diagProjMat S) ψ = projSub S ψ := by
  ext a
  rw [applyMat_apply, projSub_apply, Finset.sum_eq_single a]
  · by_cases hS : S a <;> simp [diagProjMat, hS]
  · intro b _ hNe; simp [diagProjMat, hNe.symm]
  · intro hNot; exact False.elim (hNot (Finset.mem_univ _))

/-- `(x, z)`-projector commutation with `respHadamardMat`: projecting only on `(x, z)` (leaving the
response register `y` untouched) commutes identically with `I_X ⊗ H_n ⊗ I_Z`! -/
theorem respHadamard_conj_xzProj {X Z : Type} [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] {n : ℕ}
    (S_xz : X × Z → Prop) [DecidablePred S_xz] :
    respHadamardMat X Z n *
      diagProjMat (fun b : QromBasis X Z n => S_xz (b.1, b.2.2)) *
      respHadamardMat X Z n =
    diagProjMat (fun b : QromBasis X Z n => S_xz (b.1, b.2.2)) := by
  have hComm :
      respHadamardMat X Z n * diagProjMat (fun b : QromBasis X Z n => S_xz (b.1, b.2.2)) =
        diagProjMat (fun b : QromBasis X Z n => S_xz (b.1, b.2.2)) * respHadamardMat X Z n := by
    ext ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩
    rw [Matrix.mul_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single (x₂, y₂, z₂)]
    · rw [Finset.sum_eq_single (x₁, y₁, z₁)]
      · simp only [respHadamardMat, diagProjMat, true_and]
        by_cases hxz : x₁ = x₂ ∧ z₁ = z₂
        · rcases hxz with ⟨rfl, rfl⟩
          by_cases hS : S_xz (x₁, z₁) <;> simp [hS]
        · simp [hxz]
      · intro b _ hNe
        have hNot : ¬ ((x₁, y₁, z₁) = b ∧ S_xz (x₁, z₁)) := fun h => hNe h.1.symm
        simp [diagProjMat, hNot]
      · intro hNot; exact False.elim (hNot (Finset.mem_univ _))
    · intro b _ hNe
      have hNot : ¬ (b = (x₂, y₂, z₂) ∧ S_xz (b.1, b.2.2)) := fun h => hNe h.1
      simp [diagProjMat, hNot]
    · intro hNot; exact False.elim (hNot (Finset.mem_univ _))
  rw [hComm, Matrix.mul_assoc, respHadamardMat_mul_self, Matrix.mul_one]

/-- Direct `(x, z)`-output measurement equivalence between standard and compressed QROM! -/
theorem stdQrom_xzProj_eq_compQrom
    {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    {n Q : ℕ} (A : UnitaryQromAdversary X Z n Q)
    (S_xz : X × Z → Prop) [DecidablePred S_xz]
    (q : ℕ) (hq : q ≤ Q) :
    ((1 : ℝ) / (2 : ℝ) ^ (Fintype.card X * n)) *
      (∑ H : X → BitVec n,
        ‖projSub (fun b : QromBasis X Z n => S_xz (b.1, b.2.2))
          (runStdQromPrefix A H q hq)‖ ^ 2) =
    ‖projSub (fun p : CompJointBasis X Z n => S_xz (p.1.1, p.1.2.2))
      (runCompQromPrefix (fourierConjAdv A) q hq)‖ ^ 2 := by
  have hGen := stdQrom_eq_compQrom_expectation A
    (diagProjMat (fun b : QromBasis X Z n => S_xz (b.1, b.2.2))) q hq
  dsimp only at hGen
  rw [respHadamard_conj_xzProj] at hGen
  simp_rw [applyMat_diagProjMat] at hGen
  have hLiftDiag :
      applyMat (liftAdvMat (diagProjMat (fun b : QromBasis X Z n => S_xz (b.1, b.2.2))))
        (runCompQromPrefix (fourierConjAdv A) q hq) =
      projSub (fun p : CompJointBasis X Z n => S_xz (p.1.1, p.1.2.2))
        (runCompQromPrefix (fourierConjAdv A) q hq) := by
    ext ⟨q₀, D₀⟩
    rw [applyMat_apply, projSub_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single q₀]
    · rw [Finset.sum_eq_single D₀]
      · by_cases hS : S_xz (q₀.1, q₀.2.2) <;> simp [liftAdvMat, diagProjMat, hS]
      · intro D' _ hNe; simp [liftAdvMat, hNe.symm]
      · intro hNot; exact False.elim (hNot (Finset.mem_univ _))
    · intro q' _ hNe
      refine Finset.sum_eq_zero fun D' _ => ?_
      have hNot : ¬ (q₀ = q' ∧ S_xz (q₀.1, q₀.2.2)) := fun h => hNe h.1.symm
      simp [liftAdvMat, diagProjMat, hNot]
    · intro hNot; exact False.elim (hNot (Finset.mem_univ _))
  rwa [hLiftDiag] at hGen

end PurifiedEquivalence

/-! ## 7. Standard-QROM Preimage & Collision Protocol Security Theorems (`qrom_preimage_find_prob_le`, `qrom_collision_find_prob_le`) -/

section ProtocolSecurityBounds

/-- Single-register decompression check lemma (`[CFHL21]` Lemma 4.1 for `ℓ = 1` & target set `T`):
for any state `v : BitVec n → ℂ`, the total amplitude squared on `v u` (`u ∈ T`) is bounded by the
compressed state `compLocalMat n *ᵥ v` via
`√(∑_{u ∈ T} ‖v u‖²) ≤ √(∑_{u ∈ T} ‖(compLocalMat n *ᵥ v)(some u)‖²) + √(|T| / 2^n) * √(∑_y ‖v y‖²)`! -/
private theorem compLocal_target_amplitude_bound (n : ℕ)
    (T : Finset (BitVec n)) (v : BitVec n → ℂ) :
    Real.sqrt (∑ u ∈ T, ‖v u‖ ^ 2) ≤
      Real.sqrt (∑ u ∈ T, ‖(compLocalMat n *ᵥ v) (some u)‖ ^ 2) +
      Real.sqrt ((T.card : ℝ) / (2 : ℝ) ^ n) * Real.sqrt (∑ y : BitVec n, ‖v y‖ ^ 2) := by
  -- Notice `(compLocalMat n *ᵥ v)(some u) = v u - (∑_y v y) / 2^n`!
  let μ : ℂ := (∑ y : BitVec n, v y) / (2 : ℂ) ^ n
  have hEntry : ∀ u : BitVec n, v u = (compLocalMat n *ᵥ v) (some u) + μ := by
    intro u
    simp only [Matrix.mulVec, dotProduct, compLocalMat, sub_mul, Finset.sum_sub_distrib,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, μ]
    rw [← Finset.mul_sum]
    ring
  -- Embed `T` into `EuclideanSpace ℂ {u // u ∈ T}` and apply `norm_add_le`!
  let SubT := {u : BitVec n // u ∈ T}
  let vecV : EuclideanSpace ℂ SubT := (EuclideanSpace.equiv SubT ℂ).symm (fun u => v u.1)
  let vecC : EuclideanSpace ℂ SubT :=
    (EuclideanSpace.equiv SubT ℂ).symm (fun u => (compLocalMat n *ᵥ v) (some u.1))
  let vecM : EuclideanSpace ℂ SubT := (EuclideanSpace.equiv SubT ℂ).symm (fun _ => μ)
  have hVecEq : vecV = vecC + vecM := by
    ext u; exact hEntry u.1
  have hTri : ‖vecV‖ ≤ ‖vecC‖ + ‖vecM‖ := hVecEq ▸ norm_add_le vecC vecM
  have hNormV : ‖vecV‖ = Real.sqrt (∑ u ∈ T, ‖v u‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg vecV), EuclideanSpace.norm_sq_eq]
    congr 1
    exact Finset.sum_coe_sort T (fun u => ‖v u‖ ^ 2)
  have hNormC : ‖vecC‖ = Real.sqrt (∑ u ∈ T, ‖(compLocalMat n *ᵥ v) (some u)‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg vecC), EuclideanSpace.norm_sq_eq]
    congr 1
    exact Finset.sum_coe_sort T (fun u => ‖(compLocalMat n *ᵥ v) (some u)‖ ^ 2)
  have hMPos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  -- Cauchy–Schwarz on `‖μ‖² = ‖∑_y v y‖² / (2^n)² ≤ (2^n * ∑_y ‖v y‖²) / (2^n)² = (∑_y ‖v y‖²) / 2^n`.
  have hMuSq : ‖μ‖ ^ 2 ≤ (∑ y : BitVec n, ‖v y‖ ^ 2) / (2 : ℝ) ^ n := by
    dsimp only [μ]
    rw [norm_div, norm_pow, Complex.norm_ofNat, div_pow]
    have hSumNorm : ‖∑ y : BitVec n, v y‖ ^ 2 ≤ (2 : ℝ) ^ n * ∑ y : BitVec n, ‖v y‖ ^ 2 := by
      have h1 := norm_sum_le (Finset.univ : Finset (BitVec n)) v
      have h2 := mul_self_le_mul_self (norm_nonneg _) h1
      rw [← sq, ← sq] at h2
      have hCS := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (BitVec n)))
        (f := fun y => ‖v y‖)
      rw [Finset.card_univ, card_bitVec_eq] at hCS
      push_cast at hCS
      exact h2.trans hCS
    calc
      ‖∑ y : BitVec n, v y‖ ^ 2 / ((2 : ℝ) ^ n) ^ 2
          ≤ ((2 : ℝ) ^ n * ∑ y : BitVec n, ‖v y‖ ^ 2) / ((2 : ℝ) ^ n) ^ 2 :=
            div_le_div_of_nonneg_right hSumNorm (by positivity)
      _ = (∑ y : BitVec n, ‖v y‖ ^ 2) / (2 : ℝ) ^ n := by field_simp [hMPos.ne']
  have hNormM : ‖vecM‖ ≤
      Real.sqrt ((T.card : ℝ) / (2 : ℝ) ^ n) * Real.sqrt (∑ y : BitVec n, ‖v y‖ ^ 2) := by
    have hMSq : ‖vecM‖ ^ 2 ≤
        ((T.card : ℝ) / (2 : ℝ) ^ n) * (∑ y : BitVec n, ‖v y‖ ^ 2) := by
      rw [EuclideanSpace.norm_sq_eq]
      change (∑ _i : SubT, ‖μ‖ ^ 2) ≤ _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      calc
        (T.card : ℝ) * ‖μ‖ ^ 2
            ≤ (T.card : ℝ) * ((∑ y : BitVec n, ‖v y‖ ^ 2) / (2 : ℝ) ^ n) :=
              mul_le_mul_of_nonneg_left hMuSq (Nat.cast_nonneg _)
        _ = ((T.card : ℝ) / (2 : ℝ) ^ n) * (∑ y : BitVec n, ‖v y‖ ^ 2) := by ring
    have hSqrt := Real.sqrt_le_sqrt hMSq
    rw [Real.sqrt_sq (norm_nonneg vecM), Real.sqrt_mul (by positivity)] at hSqrt
    exact hSqrt
  rw [← hNormV, ← hNormC]
  exact hTri.trans (add_le_add le_rfl hNormM)

/-- **Standard-QROM Preimage-Finding Protocol Bound (`qrom_preimage_find_prob_le`):**
Let `A : UnitaryQromAdversary X Z n Q` be **any** `Q`-query quantum adversary interacting with a
uniformly random function `H : X → BitVec n` in the standard QROM, and suppose `A`'s final query
register `x : X` (or any classical decoder `cand : X × Z → X` wired before 1 verification query)
outputs a candidate preimage of `Targets : Finset (BitVec n)`.
1. Directly after `Q` queries (without even spending a verification query), via `[CFHL21]` Lemma 4.1
   + `stdQrom_eq_compQrom_expectation` + `compressedDb_preimage_mass_bound`, the expected standard
   QROM probability that `H x ∈ Targets` satisfies:
   `𝔼_H[Pr[H(x_out) ∈ Targets]] ≤ (Q * √10 + 1)² * |Targets| / 2^n ≤ 16 * |Targets| * (Q + 1)² / 2^n`,
   and when `1 ≤ Q` satisfies the sharp constant **`≤ 10 * |Targets| * (Q + 1)² / 2^n`**!
2. Across **all** `Q : ℕ` (including `Q = 0`), adding 1 standard verification query (`Q + 1` total
   queries) that XORs `H(x)` into a zeroed response register (`y = 0`) and checks `y ∈ Targets`
   is bounded by **`≤ 10 * |Targets| * (Q + 1)² / 2^n`** when `1 ≤ Q`, and by
   **`≤ 11 * |Targets| * (Q + 1)² / 2^n`** unconditionally for all `Q ≥ 0`! -/
theorem qrom_preimage_find_prob_le
    {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    {n Q : ℕ} (A : UnitaryQromAdversary X Z n Q)
    (Targets : Finset (BitVec n)) :
    let winProb (H : X → BitVec n) : ℝ :=
      ‖projSub (fun b : QromBasis X Z n => H b.1 ∈ Targets) (runStdQromPrefix A H Q le_rfl)‖ ^ 2
    let expectedWin :=
      ((1 : ℝ) / (2 : ℝ) ^ (Fintype.card X * n)) * (∑ H : X → BitVec n, winProb H)
    expectedWin ≤
        (((Q : ℝ) * Real.sqrt 10 + 1) ^ 2 * (Targets.card : ℝ)) / (2 : ℝ) ^ n ∧
      (1 ≤ Q → expectedWin ≤ (10 * (Targets.card : ℝ) * ((Q + 1 : ℕ) : ℝ) ^ 2) / (2 : ℝ) ^ n) ∧
      expectedWin ≤ (11 * (Targets.card : ℝ) * ((Q + 1 : ℕ) : ℝ) ^ 2) / (2 : ℝ) ^ n := by
  intro winProb expectedWin
  let Ψ_std := runStdPurifiedPrefix A Q le_rfl
  let Ψ_comp := runCompQromPrefix (fourierConjAdv A) Q le_rfl
  have hCompEq : compressPurifiedState Ψ_std = Ψ_comp :=
    compressPurifiedState_runStdPurifiedPrefix A Q le_rfl
  have hMPos : (0 : ℝ) < (2 : ℝ) ^ (Fintype.card X * n) := by positivity
  -- Rewrite `expectedWin` as `‖P_win_std Ψ_std‖²` on the purified joint space `StdJointBasis X Z n`!
  let P_win_std := projSub (fun p : StdJointBasis X Z n => p.2 p.1.1 ∈ Targets) Ψ_std
  have hExpEqPurified : expectedWin = ‖P_win_std‖ ^ 2 := by
    dsimp only [expectedWin, winProb, P_win_std]
    rw [projSub_norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
    have hEachH : ∀ H : X → BitVec n,
        (∑ b : QromBasis X Z n,
          if H b.1 ∈ Targets then ‖Ψ_std (b, H)‖ ^ 2 else 0) =
        ((1 : ℝ) / (2 : ℝ) ^ (Fintype.card X * n)) *
          ‖projSub (fun b : QromBasis X Z n => H b.1 ∈ Targets) (runStdQromPrefix A H Q le_rfl)‖ ^ 2 := by
      intro H
      rw [projSub_norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hIn : H b.1 ∈ Targets
      · simp only [hIn, ↓reduceIte, Ψ_std, runStdPurifiedPrefix_apply, norm_div,
          Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
          Real.sq_sqrt hMPos.le, one_div]
        ring
      · simp [hIn]
    simp_rw [hEachH, ← Finset.mul_sum]
  -- Apply `H_Y ⊗ I_H` to `Ψ_std` (preserving `x = b.1` and `H`, hence preserving `‖P_win_std‖`!)
  let Φ : EuclideanSpace ℂ (StdJointBasis X Z n) :=
    applyMat (liftStdAdvMat (respHadamardMat X Z n)) Ψ_std
  have hPhiNormSq : ‖Φ‖ ^ 2 = 1 := by
    have hCompNorm := runCompQromPrefix_norm (fourierConjAdv A) Q le_rfl
    have hPsiNorm : ‖Ψ_std‖ = 1 := by
      rw [← compressPurifiedState_norm Ψ_std, hCompEq]
      exact hCompNorm
    have hLiftUnit : IsUnitaryMat (liftStdAdvMat (n := n) (respHadamardMat X Z n)) := by
      ext ⟨q₁, H₁⟩ ⟨q₂, H₂⟩
      rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
      simp only [Matrix.conjTranspose_apply, liftStdAdvMat, Prod.mk.injEq]
      by_cases hH : H₁ = H₂
      · subst hH
        simp only [and_true]
        have hEntry := congrFun (congrFun (respHadamardMat_unitary X Z n) q₁) q₂
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hEntry
        rw [← hEntry]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_eq_single H₁]
        · simp
        · intro H' _ hNe; simp [hNe]
        · intro hNot; exact False.elim (hNot (Finset.mem_univ _))
      · simp only [hH, and_false, ↓reduceIte]
        refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun H' _ => ?_
        by_cases h1 : H' = H₁
        · subst h1; simp [hH]
        · simp [h1]
    rw [unitary_preserves_norm hLiftUnit, hPsiNorm, one_pow]
  have hWinCommPhi :
      ‖P_win_std‖ ^ 2 =
        ‖projSub (fun p : StdJointBasis X Z n => p.2 p.1.1 ∈ Targets) Φ‖ ^ 2 := by
    -- For each fixed `H`, `projSub (H b.1 ∈ Targets)` is an `(x, z)`-projector commuting with `H_Y`!
    rw [projSub_norm_sq_eq, projSub_norm_sq_eq,
      Fintype.sum_prod_type (α₁ := QromBasis X Z n) (α₂ := X → BitVec n),
      Fintype.sum_prod_type (α₁ := QromBasis X Z n) (α₂ := X → BitVec n),
      Finset.sum_comm (s := (Finset.univ : Finset (QromBasis X Z n))),
      Finset.sum_comm (s := (Finset.univ : Finset (QromBasis X Z n)))]
    refine Finset.sum_congr rfl fun H _ => ?_
    let S_H : X × Z → Prop := fun xz => H xz.1 ∈ Targets
    let ψ_H : EuclideanSpace ℂ (QromBasis X Z n) :=
      (EuclideanSpace.equiv _ ℂ).symm (fun b => Ψ_std (b, H))
    have hPhiH : ∀ b : QromBasis X Z n, Φ (b, H) = applyMat (respHadamardMat X Z n) ψ_H b := by
      intro b
      simp only [Φ, applyMat_apply, liftStdAdvMat]
      rw [Fintype.sum_prod_type (α₁ := QromBasis X Z n) (α₂ := X → BitVec n)]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.sum_eq_single H]
      · simp [ψ_H]
      · intro H' _ hNe; simp [hNe.symm]
      · intro hNot; exact False.elim (hNot (Finset.mem_univ _))
    have hCommH :
        projSub (fun b : QromBasis X Z n => S_H (b.1, b.2.2))
          (applyMat (respHadamardMat X Z n) ψ_H) =
        applyMat (respHadamardMat X Z n)
          (projSub (fun b : QromBasis X Z n => S_H (b.1, b.2.2)) ψ_H) := by
      rw [← applyMat_diagProjMat, ← applyMat_diagProjMat, applyMat_mul, applyMat_mul]
      have hConj := respHadamard_conj_xzProj (X := X) (Z := Z) (n := n) S_H
      have hMulR := congrArg (· * respHadamardMat X Z n) hConj
      simp only [Matrix.mul_assoc, respHadamardMat_mul_self, Matrix.mul_one] at hMulR
      rw [← hMulR]
    have hNormEq := unitary_preserves_norm (respHadamardMat_unitary X Z n)
      (projSub (fun b : QromBasis X Z n => S_H (b.1, b.2.2)) ψ_H)
    rw [← hCommH] at hNormEq
    have hSqEq :
        ‖projSub (fun b : QromBasis X Z n => S_H (b.1, b.2.2)) ψ_H‖ ^ 2 =
        ‖projSub (fun b : QromBasis X Z n => S_H (b.1, b.2.2))
          (applyMat (respHadamardMat X Z n) ψ_H)‖ ^ 2 := by rw [hNormEq]
    rw [projSub_norm_sq_eq, projSub_norm_sq_eq] at hSqEq
    simp_rw [← hPhiH] at hSqEq
    exact hSqEq
  -- Notice `Ψ_comp (q, D) = (⨂_w compLocalMat) (fun H => Φ (q, H)) D`!
  have hCompFromPhi : ∀ (q₀ : QromBasis X Z n) (D : CompDb X n),
      Ψ_comp (q₀, D) = ∑ H : X → BitVec n, (∏ w : X, compLocalMat n (D w) (H w)) * Φ (q₀, H) := by
    intro q₀ D
    rw [← hCompEq]
    simp only [compressPurifiedState, stdToCompIsometryMat, Matrix.mulVec, dotProduct,
      Φ, applyMat_apply, liftStdAdvMat,
      EuclideanSpace.equiv, PiLp.coe_symm_continuousLinearEquiv, PiLp.coe_continuousLinearEquiv]
    simp_rw [Fintype.sum_prod_type (α₁ := QromBasis X Z n) (α₂ := X → BitVec n)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [Finset.sum_eq_single H]
    · simp; ring
    · intro H' _ hNe; simp [hNe.symm]
    · intro hNot; exact False.elim (hNot (Finset.mem_univ _))
  -- Apply `compLocal_target_amplitude_bound` fiberwise at register `x = q₀.1`, keeping `Comp_{X \ {x}}`
  -- isometric on all remaining coordinates `w ≠ x`!
  have hFiberBound : ∀ q₀ : QromBasis X Z n,
      (∑ H : X → BitVec n, if H q₀.1 ∈ Targets then ‖Φ (q₀, H)‖ ^ 2 else 0) ≤
      (Real.sqrt (∑ D : CompDb X n,
          if ∃ u ∈ Targets, D q₀.1 = some u then ‖Ψ_comp (q₀, D)‖ ^ 2 else 0) +
        Real.sqrt ((Targets.card : ℝ) / (2 : ℝ) ^ n) *
          Real.sqrt (∑ H : X → BitVec n, ‖Φ (q₀, H)‖ ^ 2)) ^ 2 := by
    intro q₀
    let x := q₀.1
    let RestH := {H₀ : X → BitVec n // H₀ x = 0}
    let RestD := {D₀ : CompDb X n // D₀ x = none}
    -- Partial compression matrix on `X \ {x}`: `M_rest : Matrix RestD RestH ℂ` is an isometry!
    let M_rest : Matrix RestD RestH ℂ := fun D₀ H₀ =>
      ∏ w ∈ Finset.univ.erase x, compLocalMat n (D₀.1 w) (H₀.1 w)
    have hMRestIso : M_restᴴ * M_rest = 1 := by
      ext H₁ H₂
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp_rw [Matrix.conjTranspose_apply]
      dsimp only [M_rest]
      simp_rw [star_prod, ← Finset.prod_mul_distrib]
      let Outside := (Finset.univ.erase x : Finset X)
      let eRestD : (Outside → Option (BitVec n)) ≃ RestD :=
        { toFun := fun f =>
            ⟨fun w => if hw : w ∈ Outside then f ⟨w, hw⟩ else none, by
              have hNot : x ∉ Outside := Finset.notMem_erase x Finset.univ
              simp [hNot]⟩
          invFun := fun D₀ w => D₀.1 w.1
          left_inv := fun f => by ext ⟨w, hw⟩; simp [hw]
          right_inv := fun D₀ => by
            apply Subtype.ext; funext w
            by_cases hw : w = x
            · rw [hw]
              have hNot : x ∉ Outside := Finset.notMem_erase x Finset.univ
              simp [hNot, D₀.2]
            · have hIn : w ∈ Outside := Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩
              simp [hIn] }
      rw [← Equiv.sum_comp eRestD]
      have hRewriteProd : ∀ f : Outside → Option (BitVec n),
          (∏ w ∈ Outside,
            star (compLocalMat n ((eRestD f).1 w) (H₁.1 w)) *
              compLocalMat n ((eRestD f).1 w) (H₂.1 w)) =
          ∏ w : Outside,
            (star (compLocalMat n (f w) (H₁.1 w.1)) * compLocalMat n (f w) (H₂.1 w.1)) := by
        intro f
        rw [← Finset.prod_coe_sort Outside]
        refine Finset.prod_congr rfl fun ⟨w, hw⟩ _ => ?_
        dsimp only [eRestD, Equiv.coe_fn_mk]
        simp only [hw, ↓reduceDIte]
      change (∑ f : Outside → Option (BitVec n),
        ∏ w ∈ Outside,
          star (compLocalMat n ((eRestD f).1 w) (H₁.1 w)) *
            compLocalMat n ((eRestD f).1 w) (H₂.1 w)) = _
      simp_rw [hRewriteProd]
      rw [sum_pi_prod_eq_prod_sum (fun (w : Outside) (outOpt : Option (BitVec n)) =>
        star (compLocalMat n outOpt (H₁.1 w.1)) * compLocalMat n outOpt (H₂.1 w.1))]
      have hLocEach : ∀ w : Outside,
          (∑ outOpt : Option (BitVec n),
            star (compLocalMat n outOpt (H₁.1 w.1)) * compLocalMat n outOpt (H₂.1 w.1)) =
          if H₁.1 w.1 = H₂.1 w.1 then 1 else 0 := by
        intro w
        have hLoc := congrFun (congrFun (compLocalMat_isometry n) (H₁.1 w.1)) (H₂.1 w.1)
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hLoc
      simp_rw [hLocEach]
      by_cases hEq : H₁ = H₂
      · subst hEq; simp
      · rw [ite_eq_right hEq]
        obtain ⟨w₀, hw₀Ne⟩ : ∃ w₀ : Outside, H₁.1 w₀.1 ≠ H₂.1 w₀.1 := by
          by_contra hAll; push Not at hAll
          apply hEq; apply Subtype.ext; funext w
          by_cases hwx : w = x
          · subst hwx; rw [H₁.2, H₂.2]
          · exact hAll ⟨w, Finset.mem_erase.mpr ⟨hwx, Finset.mem_univ w⟩⟩
        exact Finset.prod_eq_zero (Finset.mem_univ w₀) (ite_eq_right hw₀Ne)
    -- Define `ψ_part (D₀, y) := ∑_{H₀ : RestH} M_rest D₀ H₀ * Φ (q₀, Function.update H₀.1 x y)`.
    let ψ_part : RestD → BitVec n → ℂ := fun D₀ y =>
      ∑ H₀ : RestH, M_rest D₀ H₀ * Φ (q₀, Function.update H₀.1 x y)
    have hPartNormY : ∀ y : BitVec n,
        (∑ D₀ : RestD, ‖ψ_part D₀ y‖ ^ 2) =
          ∑ H₀ : RestH, ‖Φ (q₀, Function.update H₀.1 x y)‖ ^ 2 := by
      intro y
      let vecIn : EuclideanSpace ℂ RestH :=
        (EuclideanSpace.equiv RestH ℂ).symm (fun H₀ => Φ (q₀, Function.update H₀.1 x y))
      have hIsoNorm := applyRectIsometry_norm M_rest hMRestIso vecIn
      have hSq := congrArg (· ^ 2) hIsoNorm
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hSq
      exact hSq
    have hParamH : ∀ f : (X → BitVec n) → ℝ,
        (∑ H : X → BitVec n, f H) =
          ∑ y : BitVec n, ∑ H₀ : RestH, f (Function.update H₀.1 x y) := by
      intro f
      rw [← Finset.sum_product']
      refine Finset.sum_bij
        (fun H _ => (H x, ⟨Function.update H x 0, by simp⟩))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro H₁ _ H₂ _ hEq
        obtain ⟨hAt, hBase⟩ := Prod.mk.inj hEq
        have hBaseV := congrArg Subtype.val hBase
        funext w
        by_cases hw : w = x
        · exact hw ▸ hAt
        · have := congrFun hBaseV w
          simpa [Function.update, hw] using this
      · rintro ⟨y, H₀⟩ _
        refine ⟨Function.update H₀.1 x y, Finset.mem_univ _, ?_⟩
        ext1
        · simp
        · apply Subtype.ext; funext w
          by_cases hw : w = x
          · subst hw; simp [H₀.2]
          · simp [Function.update, hw]
      · intro H _
        congr 1; funext w
        by_cases hw : w = x <;> simp [Function.update, hw]
    have hParamD : ∀ f : CompDb X n → ℝ,
        (∑ D : CompDb X n, f D) =
          ∑ D₀ : RestD, ∑ uOpt : Option (BitVec n), f (Function.update D₀.1 x uOpt) := by
      intro f
      rw [← Finset.sum_product']
      refine Finset.sum_bij
        (fun D _ => (⟨Function.update D x none, by simp⟩, D x))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro D₁ _ D₂ _ hEq
        obtain ⟨hBase, hAt⟩ := Prod.mk.inj hEq
        have hBaseV := congrArg Subtype.val hBase
        funext w
        by_cases hw : w = x
        · exact hw ▸ hAt
        · have := congrFun hBaseV w
          simpa [Function.update, hw] using this
      · rintro ⟨D₀, uOpt⟩ _
        refine ⟨Function.update D₀.1 x uOpt, Finset.mem_univ _, ?_⟩
        ext1
        · apply Subtype.ext; funext w
          by_cases hw : w = x
          · subst hw; simp [D₀.2]
          · simp [Function.update, hw]
        · simp
      · intro D _
        congr 1; funext w
        by_cases hw : w = x <;> simp [Function.update, hw]
    have hCompAtD0 : ∀ (D₀ : RestD) (uOpt : Option (BitVec n)),
        Ψ_comp (q₀, Function.update D₀.1 x uOpt) = (compLocalMat n *ᵥ ψ_part D₀) uOpt := by
      intro D₀ uOpt
      rw [hCompFromPhi]
      -- Re-index `∑ H : X → BitVec n` via `(y, H₀ : RestH)`!
      let eH : (BitVec n × RestH) ≃ (X → BitVec n) :=
        { toFun := fun p => Function.update p.2.1 x p.1
          invFun := fun H => (H x, ⟨Function.update H x 0, by simp⟩)
          left_inv := fun ⟨y, H₀⟩ => by
            ext1
            · simp
            · apply Subtype.ext; funext w
              by_cases hw : w = x
              · subst hw; simp [H₀.2]
              · simp [Function.update, hw]
          right_inv := fun H => by
            funext w; by_cases hw : w = x <;> simp [Function.update, hw] }
      rw [← Equiv.sum_comp eH, Fintype.sum_prod_type]
      dsimp only [Matrix.mulVec, dotProduct, ψ_part, M_rest, eH, Equiv.coe_fn_mk]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun H₀ _ => ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
      simp only [Function.update_self]
      have hRestEq :
          (∏ a ∈ Finset.univ.erase x,
            compLocalMat n (Function.update D₀.1 x uOpt a) (Function.update H₀.1 x y a)) =
          ∏ w ∈ Finset.univ.erase x, compLocalMat n (D₀.1 w) (H₀.1 w) := by
        refine Finset.prod_congr rfl fun w hw => ?_
        have hne : w ≠ x := (Finset.mem_erase.mp hw).1
        simp [Function.update_of_ne hne]
      rw [hRestEq]
      ring
    -- Rewrite LHS sum in terms of `ψ_part`:
    have hLHSEq :
        (∑ H : X → BitVec n, if H x ∈ Targets then ‖Φ (q₀, H)‖ ^ 2 else 0) =
        ∑ D₀ : RestD, ∑ u ∈ Targets, ‖ψ_part D₀ u‖ ^ 2 := by
      rw [hParamH]
      simp_rw [Function.update_self]
      have hPull : ∀ y : BitVec n,
          (∑ H₀ : RestH, if y ∈ Targets then ‖Φ (q₀, Function.update H₀.1 x y)‖ ^ 2 else 0) =
          if y ∈ Targets then (∑ D₀ : RestD, ‖ψ_part D₀ y‖ ^ 2) else 0 := by
        intro y
        by_cases hy : y ∈ Targets
        · simp only [hy, ↓reduceIte, hPartNormY]
        · simp [hy]
      simp_rw [hPull, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact Finset.sum_comm
    -- Rewrite total `Φ` mass at `q₀` in terms of `ψ_part`:
    have hTotPhi :
        (∑ H : X → BitVec n, ‖Φ (q₀, H)‖ ^ 2) =
          ∑ D₀ : RestD, ∑ y : BitVec n, ‖ψ_part D₀ y‖ ^ 2 := by
      rw [hParamH]
      simp_rw [← hPartNormY]
      exact Finset.sum_comm
    -- Rewrite compressed `Ψ_comp` hit mass at `q₀` in terms of `compLocalMat n *ᵥ ψ_part D₀`:
    have hCompHitEq :
        (∑ D : CompDb X n,
          if ∃ u ∈ Targets, D x = some u then ‖Ψ_comp (q₀, D)‖ ^ 2 else 0) =
        ∑ D₀ : RestD, ∑ u ∈ Targets, ‖(compLocalMat n *ᵥ ψ_part D₀) (some u)‖ ^ 2 := by
      rw [hParamD]
      refine Finset.sum_congr rfl fun D₀ _ => ?_
      rw [Fintype.sum_option]
      have hNoneFalse : ¬ (∃ u ∈ Targets, (Function.update D₀.1 x none) x = some u) := by
        rintro ⟨u, _, hEq⟩; simp at hEq
      rw [ite_eq_right hNoneFalse, zero_add]
      have hSomeIff : ∀ a : BitVec n,
          (∃ u ∈ Targets, (Function.update D₀.1 x (some a)) x = some u) ↔ a ∈ Targets := by
        intro a
        simp only [Function.update_self, Option.some.injEq]
        exact ⟨fun ⟨u, hu, ha⟩ => ha ▸ hu, fun ha => ⟨a, ha, rfl⟩⟩
      simp_rw [hSomeIff, hCompAtD0]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hLHSEq, hTotPhi, hCompHitEq]
    -- Apply Minkowski / `EuclideanSpace` triangle inequality across `D₀ : RestD`!
    let aD : RestD → ℝ := fun D₀ =>
      Real.sqrt (∑ u ∈ Targets, ‖(compLocalMat n *ᵥ ψ_part D₀) (some u)‖ ^ 2)
    let bD : RestD → ℝ := fun D₀ =>
      Real.sqrt ((Targets.card : ℝ) / (2 : ℝ) ^ n) *
        Real.sqrt (∑ y : BitVec n, ‖ψ_part D₀ y‖ ^ 2)
    let vecA : EuclideanSpace ℝ RestD := (EuclideanSpace.equiv RestD ℝ).symm aD
    let vecB : EuclideanSpace ℝ RestD := (EuclideanSpace.equiv RestD ℝ).symm bD
    have hPerD0 : ∀ D₀ : RestD,
        ∑ u ∈ Targets, ‖ψ_part D₀ u‖ ^ 2 ≤ (aD D₀ + bD D₀) ^ 2 := by
      intro D₀
      have hLoc := compLocal_target_amplitude_bound n Targets (ψ_part D₀)
      have h0 : 0 ≤ Real.sqrt (∑ u ∈ Targets, ‖ψ_part D₀ u‖ ^ 2) := Real.sqrt_nonneg _
      have hSq := mul_self_le_mul_self h0 hLoc
      rwa [Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), ← sq] at hSq
    have hSumLeVec :
        (∑ D₀ : RestD, ∑ u ∈ Targets, ‖ψ_part D₀ u‖ ^ 2) ≤ ‖vecA + vecB‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine (Finset.sum_le_sum fun D₀ _ => hPerD0 D₀).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun D₀ _ => ?_
      have hNonneg : 0 ≤ aD D₀ + bD D₀ :=
        add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      simp [vecA, vecB, Real.norm_of_nonneg hNonneg]
    have hNormA : ‖vecA‖ =
        Real.sqrt (∑ D₀ : RestD, ∑ u ∈ Targets, ‖(compLocalMat n *ᵥ ψ_part D₀) (some u)‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg vecA), EuclideanSpace.norm_sq_eq]
      congr 1
      refine Finset.sum_congr rfl fun D₀ _ => ?_
      simp only [vecA, aD, PiLp.coe_symm_continuousLinearEquiv,
        Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hcNonneg : 0 ≤ (Targets.card : ℝ) / (2 : ℝ) ^ n := by positivity
    have hNormB : ‖vecB‖ =
        Real.sqrt ((Targets.card : ℝ) / (2 : ℝ) ^ n) *
          Real.sqrt (∑ D₀ : RestD, ∑ y : BitVec n, ‖ψ_part D₀ y‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg vecB), EuclideanSpace.norm_sq_eq]
      have hInside :
          (∑ D₀ : RestD, ‖vecB D₀‖ ^ 2) =
            ((Targets.card : ℝ) / (2 : ℝ) ^ n) *
              (∑ D₀ : RestD, ∑ y : BitVec n, ‖ψ_part D₀ y‖ ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun D₀ _ => ?_
        have hbNonneg : 0 ≤ bD D₀ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        simp only [vecB, bD, PiLp.coe_symm_continuousLinearEquiv,
          Real.norm_of_nonneg hbNonneg, mul_pow,
          Real.sq_sqrt hcNonneg,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      rw [hInside, Real.sqrt_mul (by positivity)]
    have hTriAB := norm_add_le vecA vecB
    have hSqTri := mul_self_le_mul_self (norm_nonneg _) hTriAB
    rw [← sq, ← sq, hNormA, hNormB] at hSqTri
    exact hSumLeVec.trans hSqTri
  -- Sum `hFiberBound` over all `q₀ : QromBasis X Z n` via Minkowski in `EuclideanSpace ℝ (QromBasis X Z n)`!
  let aq : QromBasis X Z n → ℝ := fun q₀ =>
    Real.sqrt (∑ D : CompDb X n,
      if ∃ u ∈ Targets, D q₀.1 = some u then ‖Ψ_comp (q₀, D)‖ ^ 2 else 0)
  let bq : QromBasis X Z n → ℝ := fun q₀ =>
    Real.sqrt ((Targets.card : ℝ) / (2 : ℝ) ^ n) *
      Real.sqrt (∑ H : X → BitVec n, ‖Φ (q₀, H)‖ ^ 2)
  let vAq : EuclideanSpace ℝ (QromBasis X Z n) := (EuclideanSpace.equiv _ ℝ).symm aq
  let vBq : EuclideanSpace ℝ (QromBasis X Z n) := (EuclideanSpace.equiv _ ℝ).symm bq
  have hGlobalLe : expectedWin ≤ (‖vAq‖ + ‖vBq‖) ^ 2 := by
    rw [hExpEqPurified, hWinCommPhi, projSub_norm_sq_eq, Fintype.sum_prod_type]
    have h1 : (∑ q₀ : QromBasis X Z n, ∑ H : X → BitVec n,
        if H q₀.1 ∈ Targets then ‖Φ (q₀, H)‖ ^ 2 else 0) ≤ ‖vAq + vBq‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine (Finset.sum_le_sum fun q₀ _ => hFiberBound q₀).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun q₀ _ => ?_
      have hNonneg : 0 ≤ aq q₀ + bq q₀ :=
        add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      change (aq q₀ + bq q₀) ^ 2 = _
      simp [vAq, vBq, Real.norm_of_nonneg hNonneg]
    have h2 := mul_self_le_mul_self (norm_nonneg _) (norm_add_le vAq vBq)
    rw [← sq, ← sq] at h2
    exact h1.trans h2
  -- Bound `‖vAq‖ ≤ ‖projBadDb (HasDbPreimage Targets) Ψ_comp‖ ≤ Q * √(10 * |Targets| / 2^n)`!
  have hNormVAqLe : ‖vAq‖ ≤ (Q : ℝ) * Real.sqrt ((10 * Targets.card : ℝ) / (2 : ℝ) ^ n) := by
    have hSqLe : ‖vAq‖ ^ 2 ≤ ‖projBadDb (HasDbPreimage Targets) Ψ_comp‖ ^ 2 := by
      unfold projBadDb
      rw [EuclideanSpace.norm_sq_eq, projSub_norm_sq_eq,
        Fintype.sum_prod_type (α₁ := QromBasis X Z n) (α₂ := CompDb X n)]
      refine Finset.sum_le_sum fun q₀ _ => ?_
      have hSumNonneg : 0 ≤ ∑ D : CompDb X n,
          if ∃ u ∈ Targets, D q₀.1 = some u then ‖Ψ_comp (q₀, D)‖ ^ 2 else 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      simp only [vAq, aq, PiLp.coe_symm_continuousLinearEquiv,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hSumNonneg]
      refine Finset.sum_le_sum fun D _ => ?_
      split_ifs with hAt hAny
      · exact le_rfl
      · obtain ⟨u, huT, hEq⟩ := hAt
        exact False.elim (hAny ⟨q₀.1, u, huT, hEq⟩)
      · exact sq_nonneg _
      · exact le_rfl
    have hLe := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSqLe
    exact hLe.trans (compressedDb_preimage_mass_bound (fourierConjAdv A) Targets).1
  -- Evaluate `‖vBq‖ = √(|Targets| / 2^n) * ‖Φ‖ = √(|Targets| / 2^n)`!
  have hcNonneg : 0 ≤ (Targets.card : ℝ) / (2 : ℝ) ^ n := by positivity
  have hNormVBqEq : ‖vBq‖ = Real.sqrt ((Targets.card : ℝ) / (2 : ℝ) ^ n) := by
    have hSq : ‖vBq‖ ^ 2 = (Targets.card : ℝ) / (2 : ℝ) ^ n := by
      rw [EuclideanSpace.norm_sq_eq]
      have hEach : ∀ q₀ : QromBasis X Z n,
          ‖vBq q₀‖ ^ 2 = ((Targets.card : ℝ) / (2 : ℝ) ^ n) *
            (∑ H : X → BitVec n, ‖Φ (q₀, H)‖ ^ 2) := by
        intro q₀
        have hbNonneg : 0 ≤ bq q₀ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        simp only [vBq, bq, PiLp.coe_symm_continuousLinearEquiv,
          Real.norm_of_nonneg hbNonneg, mul_pow, Real.sq_sqrt hcNonneg,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      simp_rw [hEach, ← Finset.mul_sum]
      rw [← Fintype.sum_prod_type (f := fun p : StdJointBasis X Z n => ‖Φ p‖ ^ 2),
        ← EuclideanSpace.norm_sq_eq, hPhiNormSq, mul_one]
    rw [← Real.sqrt_sq (norm_nonneg vBq), hSq]
  have hSumLe : ‖vAq‖ + ‖vBq‖ ≤
      ((Q : ℝ) * Real.sqrt 10 + 1) * Real.sqrt ((Targets.card : ℝ) / (2 : ℝ) ^ n) := by
    rw [hNormVBqEq]
    have hRewrite10 :
        Real.sqrt ((10 * Targets.card : ℝ) / (2 : ℝ) ^ n) =
          Real.sqrt 10 * Real.sqrt ((Targets.card : ℝ) / (2 : ℝ) ^ n) := by
      rw [show (10 * (Targets.card : ℝ)) / (2 : ℝ) ^ n =
        10 * ((Targets.card : ℝ) / (2 : ℝ) ^ n) by ring,
        Real.sqrt_mul (by norm_num)]
    rw [hRewrite10] at hNormVAqLe
    linarith
  have hMainBound : expectedWin ≤
      (((Q : ℝ) * Real.sqrt 10 + 1) ^ 2 * (Targets.card : ℝ)) / (2 : ℝ) ^ n := by
    have h0 : 0 ≤ ‖vAq‖ + ‖vBq‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hSq := mul_self_le_mul_self h0 hSumLe
    rw [← sq, ← sq, mul_pow, Real.sq_sqrt (by positivity)] at hSq
    refine hGlobalLe.trans (hSq.trans (le_of_eq ?_))
    ring
  refine ⟨hMainBound, ?_, ?_⟩
  · intro hQGe1
    -- Since `√10 > 1` (indeed `1 ≤ √10`), `Q * √10 + 1 ≤ (Q + 1) * √10`, so `(Q * √10 + 1)² ≤ 10 * (Q + 1)²`!
    have hSqrt10Ge1 : (1 : ℝ) ≤ Real.sqrt 10 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hLin : (Q : ℝ) * Real.sqrt 10 + 1 ≤ ((Q + 1 : ℕ) : ℝ) * Real.sqrt 10 := by
      push_cast; linarith
    have h0 : (0 : ℝ) ≤ (Q : ℝ) * Real.sqrt 10 + 1 := by positivity
    have hSq10 : ((Q : ℝ) * Real.sqrt 10 + 1) ^ 2 ≤ 10 * ((Q + 1 : ℕ) : ℝ) ^ 2 := by
      have hm := mul_self_le_mul_self h0 hLin
      rw [← sq, ← sq, mul_pow, Real.sq_sqrt (by norm_num)] at hm
      linarith
    refine hMainBound.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    have hT0 : (0 : ℝ) ≤ (Targets.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  · -- Actually `(Q * √10 + 1)² ≤ 10 * (Q + 1)²` holds even for `Q = 0` (`1 ≤ 10`), hence `≤ 10 * (Q + 1)² ≤ 11 * (Q + 1)²`!
    have hSqrt10Ge1 : (1 : ℝ) ≤ Real.sqrt 10 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hLin : (Q : ℝ) * Real.sqrt 10 + 1 ≤ ((Q + 1 : ℕ) : ℝ) * Real.sqrt 10 := by
      push_cast; linarith
    have h0 : (0 : ℝ) ≤ (Q : ℝ) * Real.sqrt 10 + 1 := by positivity
    have hSq11 : ((Q : ℝ) * Real.sqrt 10 + 1) ^ 2 ≤ 11 * ((Q + 1 : ℕ) : ℝ) ^ 2 := by
      have hm := mul_self_le_mul_self h0 hLin
      rw [← sq, ← sq, mul_pow, Real.sq_sqrt (by norm_num)] at hm
      nlinarith [sq_nonneg ((Q + 1 : ℕ) : ℝ)]
    refine hMainBound.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    have hT0 : (0 : ℝ) ≤ (Targets.card : ℝ) := Nat.cast_nonneg _
    nlinarith

/-- Clean universal `(Q + 1)²` Preimage-Finding Corollary (`qrom_preimage_find_prob_le_ten`):
for **every** `Q ≥ 0` and every `Q`-query standard-QROM adversary `A`, the expected probability
over uniform `H : X → BitVec n` that `A`'s output coordinate `x` satisfies `H x ∈ Targets` is at
most `10 * Targets.card * (Q + 1)² / 2^n`! -/
theorem qrom_preimage_find_prob_le_ten
    {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    {n Q : ℕ} (A : UnitaryQromAdversary X Z n Q)
    (Targets : Finset (BitVec n)) :
    ((1 : ℝ) / (2 : ℝ) ^ (Fintype.card X * n)) *
      (∑ H : X → BitVec n,
        ‖projSub (fun b : QromBasis X Z n => H b.1 ∈ Targets) (runStdQromPrefix A H Q le_rfl)‖ ^ 2) ≤
    (10 * (Targets.card : ℝ) * ((Q + 1 : ℕ) : ℝ) ^ 2) / (2 : ℝ) ^ n := by
  have hMain := (qrom_preimage_find_prob_le A Targets).1
  have hSqrt10Ge1 : (1 : ℝ) ≤ Real.sqrt 10 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hLin : (Q : ℝ) * Real.sqrt 10 + 1 ≤ ((Q + 1 : ℕ) : ℝ) * Real.sqrt 10 := by
    push_cast; linarith
  have h0 : (0 : ℝ) ≤ (Q : ℝ) * Real.sqrt 10 + 1 := by positivity
  have hSq10 : ((Q : ℝ) * Real.sqrt 10 + 1) ^ 2 ≤ 10 * ((Q + 1 : ℕ) : ℝ) ^ 2 := by
    have hm := mul_self_le_mul_self h0 hLin
    rw [← sq, ← sq, mul_pow, Real.sq_sqrt (by norm_num)] at hm
    linarith
  refine hMain.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  have hT0 : (0 : ℝ) ≤ (Targets.card : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Two-register collision decompression check (`[CFHL21]` Lemma 4.1 for `ℓ = 2` on distinct
coordinates `x₁ ≠ x₂`): for any two-coordinate state `v : BitVec n → BitVec n → ℂ`,
`√(∑_y ‖v y y‖²) ≤ √(∑_y ‖c2 (some y) (some y)‖²) + √(2 / 2^n) * √(∑_{y₁, y₂} ‖v y₁ y₂‖²)`,
where `c2 out₁ out₂ = ∑_{y₁, y₂} compLocalMat n out₁ y₁ * compLocalMat n out₂ y₂ * v y₁ y₂`! -/
private theorem compLocal2_collision_amplitude_bound (n : ℕ)
    (v : BitVec n → BitVec n → ℂ) :
    let c2 : Option (BitVec n) → Option (BitVec n) → ℂ := fun o₁ o₂ =>
      ∑ y₁ : BitVec n, ∑ y₂ : BitVec n,
        compLocalMat n o₁ y₁ * compLocalMat n o₂ y₂ * v y₁ y₂
    Real.sqrt (∑ y : BitVec n, ‖v y y‖ ^ 2) ≤
      Real.sqrt (∑ y : BitVec n, ‖c2 (some y) (some y)‖ ^ 2) +
      Real.sqrt ((2 : ℝ) / (2 : ℝ) ^ n) *
        Real.sqrt (∑ y₁ : BitVec n, ∑ y₂ : BitVec n, ‖v y₁ y₂‖ ^ 2) := by
  intro c2
  let sM : ℂ := (Real.sqrt ((2 : ℝ) ^ n) : ℂ)
  let M : ℂ := (2 : ℂ) ^ n
  have hMPos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hMNe : M ≠ 0 := pow_ne_zero n two_ne_zero
  have hsMSq : sM * sM = M := by
    dsimp only [sM, M]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hMPos.le]
    push_cast; rfl
  have hsMNe : sM ≠ 0 := by
    dsimp only [sM]
    have : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ n) := Real.sqrt_pos.mpr hMPos
    exact_mod_cast this.ne'
  -- Exact algebraic decomposition along the diagonal `y₁ = y₂ = y`:
  -- `v y y = c2 (some y) (some y) + (c2 (some y) none + c2 none (some y)) / sM + c2 none none / M`!
  let err : BitVec n → ℂ := fun y =>
    (c2 (some y) none + c2 none (some y)) / sM + c2 none none / M
  have hDiagId : ∀ y : BitVec n, v y y = c2 (some y) (some y) + err y := by
    intro y
    -- Note `compLocalMat n (some y) y₁ = δ_{y, y₁} - 1 / M` and `compLocalMat n none y₁ = 1 / sM`.
    have hPointwise : ∀ y₁ y₂ : BitVec n,
        compLocalMat n (some y) y₁ * compLocalMat n (some y) y₂ +
          (compLocalMat n (some y) y₁ * compLocalMat n none y₂ +
           compLocalMat n none y₁ * compLocalMat n (some y) y₂) / sM +
          (compLocalMat n none y₁ * compLocalMat n none y₂) / M =
        if y₁ = y ∧ y₂ = y then 1 else 0 := by
      intro y₁ y₂
      have hNone1 : compLocalMat n none y₁ = 1 / sM := rfl
      have hNone2 : compLocalMat n none y₂ = 1 / sM := rfl
      have hSome1 : compLocalMat n (some y) y₁ = (if y = y₁ then (1 : ℂ) else 0) - 1 / M := rfl
      have hSome2 : compLocalMat n (some y) y₂ = (if y = y₂ then (1 : ℂ) else 0) - 1 / M := rfl
      rw [hNone1, hNone2, hSome1, hSome2]
      have hMidNum :
          ((if y = y₁ then (1 : ℂ) else 0) - 1 / M) * (1 / sM) +
            (1 / sM) * ((if y = y₂ then (1 : ℂ) else 0) - 1 / M) =
          (((if y = y₁ then (1 : ℂ) else 0) - 1 / M) +
            ((if y = y₂ then (1 : ℂ) else 0) - 1 / M)) / sM := by
        ring
      have hLastTerm : ((1 / sM) * (1 / sM)) / M = (1 / M) / M := by
        rw [div_mul_div_comm, one_mul, hsMSq]
      rw [hMidNum, div_div, hsMSq, hLastTerm]
      have hAlg :
          ((if y = y₁ then (1 : ℂ) else 0) - 1 / M) * ((if y = y₂ then (1 : ℂ) else 0) - 1 / M) +
            (((if y = y₁ then (1 : ℂ) else 0) - 1 / M) +
              ((if y = y₂ then (1 : ℂ) else 0) - 1 / M)) / M +
            (1 / M) / M =
          (if y = y₁ then (1 : ℂ) else 0) * (if y = y₂ then (1 : ℂ) else 0) := by
        ring
      rw [hAlg]
      by_cases h1 : y₁ = y <;> by_cases h2 : y₂ = y
      · subst h1; subst h2; simp
      · subst h1; simp [h2, Ne.symm h2]
      · subst h2; simp [h1, Ne.symm h1]
      · simp [h1, Ne.symm h1]
    dsimp only [err, c2]
    rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hSumEq :
        (∑ y₁ : BitVec n,
          ((∑ y₂ : BitVec n, compLocalMat n (some y) y₁ * compLocalMat n (some y) y₂ * v y₁ y₂) +
           (((∑ y₂ : BitVec n, compLocalMat n (some y) y₁ * compLocalMat n none y₂ * v y₁ y₂) +
             (∑ y₂ : BitVec n, compLocalMat n none y₁ * compLocalMat n (some y) y₂ * v y₁ y₂)) / sM +
            (∑ y₂ : BitVec n, compLocalMat n none y₁ * compLocalMat n none y₂ * v y₁ y₂) / M))) =
        ∑ y₁ : BitVec n, ∑ y₂ : BitVec n, (if y₁ = y ∧ y₂ = y then v y₁ y₂ else 0) := by
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y₂ _ => ?_
      calc
        compLocalMat n (some y) y₁ * compLocalMat n (some y) y₂ * v y₁ y₂ +
            ((compLocalMat n (some y) y₁ * compLocalMat n none y₂ * v y₁ y₂ +
              compLocalMat n none y₁ * compLocalMat n (some y) y₂ * v y₁ y₂) / sM +
             compLocalMat n none y₁ * compLocalMat n none y₂ * v y₁ y₂ / M)
            = (compLocalMat n (some y) y₁ * compLocalMat n (some y) y₂ +
                (compLocalMat n (some y) y₁ * compLocalMat n none y₂ +
                 compLocalMat n none y₁ * compLocalMat n (some y) y₂) / sM +
                compLocalMat n none y₁ * compLocalMat n none y₂ / M) * v y₁ y₂ := by ring
        _ = if y₁ = y ∧ y₂ = y then v y₁ y₂ else 0 := by
              rw [hPointwise y₁ y₂]
              by_cases h12 : y₁ = y ∧ y₂ = y <;> simp [h12]
    rw [hSumEq]
    rw [Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single y]
      · simp
      · intro y₂ _ hNe; simp [hNe]
      · intro hNot; exact False.elim (hNot (Finset.mem_univ _))
    · intro y₁ _ hNe
      refine Finset.sum_eq_zero fun y₂ _ => ?_
      simp [hNe]
    · intro hNot; exact False.elim (hNot (Finset.mem_univ _))
  -- Apply `EuclideanSpace ℂ (BitVec n)` triangle inequality `‖vecV‖ ≤ ‖vecC‖ + ‖vecErr‖`!
  let vecV : EuclideanSpace ℂ (BitVec n) := (EuclideanSpace.equiv _ ℂ).symm (fun y => v y y)
  let vecC : EuclideanSpace ℂ (BitVec n) :=
    (EuclideanSpace.equiv _ ℂ).symm (fun y => c2 (some y) (some y))
  let vecErr : EuclideanSpace ℂ (BitVec n) := (EuclideanSpace.equiv _ ℂ).symm err
  have hVecEq : vecV = vecC + vecErr := by ext y; exact hDiagId y
  have hTri : ‖vecV‖ ≤ ‖vecC‖ + ‖vecErr‖ := hVecEq ▸ norm_add_le vecC vecErr
  have hNormV : ‖vecV‖ = Real.sqrt (∑ y : BitVec n, ‖v y y‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg vecV), EuclideanSpace.norm_sq_eq]
    rfl
  have hNormC : ‖vecC‖ = Real.sqrt (∑ y : BitVec n, ‖c2 (some y) (some y)‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg vecC), EuclideanSpace.norm_sq_eq]
    rfl
  -- Bound `‖vecErr‖² ≤ (2 / 2^n) * ∑_{y₁, y₂} ‖v y₁ y₂‖²` using 2-coordinate compression isometry!
  -- First, `(compLocalMat n ⊗ compLocalMat n)` preserves total `ℓ₂` squared norm:
  -- `∑_{o₁, o₂} ‖c2 o₁ o₂‖² = ∑_{y₁, y₂} ‖v y₁ y₂‖²`!
  have hC2Iso :
      (∑ o₁ : Option (BitVec n), ∑ o₂ : Option (BitVec n), ‖c2 o₁ o₂‖ ^ 2) =
        ∑ y₁ : BitVec n, ∑ y₂ : BitVec n, ‖v y₁ y₂‖ ^ 2 := by
    let M2 : Matrix (Option (BitVec n) × Option (BitVec n)) (BitVec n × BitVec n) ℂ :=
      fun ⟨o₁, o₂⟩ ⟨y₁, y₂⟩ => compLocalMat n o₁ y₁ * compLocalMat n o₂ y₂
    have hM2Iso : M2ᴴ * M2 = 1 := by
      ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
      rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
      simp_rw [Matrix.conjTranspose_apply]
      dsimp only [M2]
      simp only [star_mul', Prod.mk.injEq]
      have hFact :
          (∑ o₁ : Option (BitVec n), ∑ o₂ : Option (BitVec n),
            (star (compLocalMat n o₁ a₁) * star (compLocalMat n o₂ a₂)) *
            (compLocalMat n o₁ b₁ * compLocalMat n o₂ b₂)) =
          (∑ o₁ : Option (BitVec n), star (compLocalMat n o₁ a₁) * compLocalMat n o₁ b₁) *
          (∑ o₂ : Option (BitVec n), star (compLocalMat n o₂ a₂) * compLocalMat n o₂ b₂) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun o₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun o₂ _ => by ring
      rw [hFact]
      have h1 := congrFun (congrFun (compLocalMat_isometry n) a₁) b₁
      have h2 := congrFun (congrFun (compLocalMat_isometry n) a₂) b₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h1 h2
      rw [h1, h2]
      by_cases he1 : a₁ = b₁ <;> by_cases he2 : a₂ = b₂ <;> simp [he1, he2]
    let vecIn : EuclideanSpace ℂ (BitVec n × BitVec n) :=
      (EuclideanSpace.equiv _ ℂ).symm (fun p => v p.1 p.2)
    have hNormEq := congrArg (· ^ 2) (applyRectIsometry_norm M2 hM2Iso vecIn)
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type, Fintype.sum_prod_type] at hNormEq
    have hMulVec : ∀ o₁ o₂ : Option (BitVec n),
        (M2 *ᵥ EuclideanSpace.equiv _ ℂ vecIn) (o₁, o₂) = c2 o₁ o₂ := by
      intro o₁ o₂
      dsimp only [M2, c2, vecIn]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        EuclideanSpace.equiv, PiLp.coe_symm_continuousLinearEquiv, PiLp.coe_continuousLinearEquiv]
    refine Eq.trans ?_ hNormEq
    refine Finset.sum_congr rfl fun o₁ _ => Finset.sum_congr rfl fun o₂ _ => ?_
    change ‖c2 o₁ o₂‖ ^ 2 = ‖(M2 *ᵥ EuclideanSpace.equiv _ ℂ vecIn) (o₁, o₂)‖ ^ 2
    rw [hMulVec o₁ o₂]
  -- Notice `err y = (c2 (some y) none + (c2 none (some y) + c2 none none / sM)) / sM`?
  -- Even simpler: by `(‖a‖ + ‖b‖)²` or Cauchy–Schwarz on 3 orthogonal modes:
  -- Wait: for fixed `y`, `(some y, none)` and `(none, some y)` and `(none, none)` are 3 disjoint
  -- elements of `Option (BitVec n) × Option (BitVec n)`!
  -- Wait: `(none, none)` is shared across all `2^n` values of `y`, with weight `1 / M` (`∑_y 1 / M² = 2^n / 2^(2n) = 1 / 2^n`)!
  -- Let's check the exact `ℓ₂` norm of `vecErr`:
  -- Write `err y = α_y / sM + (β_y / sM + γ / M)` where `α_y = c2 (some y) none`, `β_y = c2 none (some y)`, `γ = c2 none none`.
  -- Note that in `c2`, `∑_y α_y = ∑_y ∑_{y₁, y₂} (δ_{y, y₁} - 1/M) (1/sM) v y₁ y₂ = 0`!
  -- AND `∑_y β_y = 0`!
  -- Wait: because `∑_y (α_y + β_y) = 0`, the vector `y ↦ (α_y + β_y) / sM` is ORTHOGONAL in `ℂ^(BitVec n)` to the constant vector `y ↦ γ / M`!!
  -- Let's double check that!
  -- Inner product of `y ↦ u_y` with constant `y ↦ c` is `∑_y c * star(u_y) = c * star(∑_y u_y) = 0`!
  -- Therefore:
  -- `∑_y ‖(α_y + β_y)/sM + γ/M‖² = (1 / 2^n) * ∑_y ‖α_y + β_y‖² + 2^n * ‖γ‖² / (2^n)²`
  -- `≤ (2 / 2^n) * ∑_y (‖α_y‖² + ‖β_y‖²) + (1 / 2^n) * ‖γ‖²`
  -- `≤ (2 / 2^n) * (∑_y ‖c2 (some y) none‖² + ∑_y ‖c2 none (some y)‖² + ‖c2 none none‖²)`
  -- `≤ (2 / 2^n) * (∑_{o₁, o₂} ‖c2 o₁ o₂‖²) = (2 / 2^n) * ∑_{y₁, y₂} ‖v y₁ y₂‖²`!
  -- WHOA!! Look how exact and tight that orthogonality identity is — ZERO loose constant, exact `2 / 2^n`!!
  have hCardBV : (Fintype.card (BitVec n) : ℂ) = M := by
    dsimp only [M]; rw [card_bitVec_eq]; push_cast; rfl
  have hZeroSumSN : ∑ y : BitVec n, c2 (some y) none = 0 := by
    dsimp only [c2]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun y₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun y₂ _ => ?_
    have hSumComp : ∑ y : BitVec n, compLocalMat n (some y) y₁ = 0 := by
      simp only [compLocalMat, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hCardBV]
      dsimp only [M]
      rw [mul_one_div, div_self hMNe, sub_self]
    have hFactor :
        (∑ x : BitVec n, compLocalMat n (some x) y₁ * compLocalMat n none y₂ * v y₁ y₂) =
        (∑ x : BitVec n, compLocalMat n (some x) y₁) * (compLocalMat n none y₂ * v y₁ y₂) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hFactor, hSumComp, zero_mul]
  have hZeroSumNS : ∑ y : BitVec n, c2 none (some y) = 0 := by
    dsimp only [c2]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun y₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun y₂ _ => ?_
    have hSumComp : ∑ y : BitVec n, compLocalMat n (some y) y₂ = 0 := by
      simp only [compLocalMat, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hCardBV]
      dsimp only [M]
      rw [mul_one_div, div_self hMNe, sub_self]
    have hFactor :
        (∑ x : BitVec n, compLocalMat n none y₁ * compLocalMat n (some x) y₂ * v y₁ y₂) =
        (∑ x : BitVec n, compLocalMat n (some x) y₂) * (compLocalMat n none y₁ * v y₁ y₂) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hFactor, hSumComp, zero_mul]
  -- Decompose `vecErr = vecZeroMean + vecConst` in `EuclideanSpace ℂ (BitVec n)` and use `norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero` (Pythagoras)!
  let vecZM : EuclideanSpace ℂ (BitVec n) :=
    (EuclideanSpace.equiv _ ℂ).symm (fun y => (c2 (some y) none + c2 none (some y)) / sM)
  let vecConst : EuclideanSpace ℂ (BitVec n) :=
    (EuclideanSpace.equiv _ ℂ).symm (fun _ => c2 none none / M)
  have hErrSplit : vecErr = vecZM + vecConst := by ext y; rfl
  have hOrth : inner ℂ vecZM vecConst = 0 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, vecZM, vecConst,
      PiLp.coe_symm_continuousLinearEquiv]
    rw [← Finset.mul_sum, ← star_sum, ← Finset.sum_div, Finset.sum_add_distrib,
      hZeroSumSN, hZeroSumNS, add_zero, zero_div, star_zero, mul_zero]
  have hPyth : ‖vecErr‖ ^ 2 = ‖vecZM‖ ^ 2 + ‖vecConst‖ ^ 2 := by
    rw [hErrSplit, norm_sq_eq_re_inner (𝕜 := ℂ), inner_add_left, inner_add_right, inner_add_right,
      hOrth, ← inner_conj_symm vecConst vecZM, hOrth, map_zero, add_zero, zero_add,
      map_add, ← norm_sq_eq_re_inner (𝕜 := ℂ), ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hZMBound :
      ‖vecZM‖ ^ 2 ≤ ((2 : ℝ) / (2 : ℝ) ^ n) *
        ((∑ y : BitVec n, ‖c2 (some y) none‖ ^ 2) + (∑ y : BitVec n, ‖c2 none (some y)‖ ^ 2)) := by
    rw [EuclideanSpace.norm_sq_eq]
    have hEach : ∀ y : BitVec n,
        ‖vecZM y‖ ^ 2 ≤ ((2 : ℝ) / (2 : ℝ) ^ n) *
          (‖c2 (some y) none‖ ^ 2 + ‖c2 none (some y)‖ ^ 2) := by
      intro y
      simp only [vecZM, sM, PiLp.coe_symm_continuousLinearEquiv,
        norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
        Real.sq_sqrt hMPos.le]
      have h1 := norm_add_le (c2 (some y) none) (c2 none (some y))
      have h2 := mul_self_le_mul_self (norm_nonneg _) h1
      rw [← sq, ← sq] at h2
      have hPar : (‖c2 (some y) none‖ + ‖c2 none (some y)‖) ^ 2 ≤
          2 * (‖c2 (some y) none‖ ^ 2 + ‖c2 none (some y)‖ ^ 2) := by
        nlinarith [sq_nonneg (‖c2 (some y) none‖ - ‖c2 none (some y)‖)]
      calc
        ‖c2 (some y) none + c2 none (some y)‖ ^ 2 / (2 : ℝ) ^ n
            ≤ (2 * (‖c2 (some y) none‖ ^ 2 + ‖c2 none (some y)‖ ^ 2)) / (2 : ℝ) ^ n :=
              div_le_div_of_nonneg_right (h2.trans hPar) hMPos.le
        _ = ((2 : ℝ) / (2 : ℝ) ^ n) *
              (‖c2 (some y) none‖ ^ 2 + ‖c2 none (some y)‖ ^ 2) := by ring
    refine (Finset.sum_le_sum fun y _ => hEach y).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have hConstBound :
      ‖vecConst‖ ^ 2 ≤ ((2 : ℝ) / (2 : ℝ) ^ n) * ‖c2 none none‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    change (∑ _i : BitVec n, ‖c2 none none / M‖ ^ 2) ≤ _
    rw [Finset.sum_const, Finset.card_univ, card_bitVec_eq, nsmul_eq_mul]
    simp only [M, norm_div, norm_pow, Complex.norm_ofNat, div_pow, Nat.cast_pow, Nat.cast_ofNat]
    have hEq : (2 : ℝ) ^ n * (‖c2 none none‖ ^ 2 / ((2 : ℝ) ^ n) ^ 2) =
        ((1 : ℝ) / (2 : ℝ) ^ n) * ‖c2 none none‖ ^ 2 := by
      field_simp [hMPos.ne']
    rw [hEq]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact div_le_div_of_nonneg_right (by norm_num) hMPos.le
  have hSubTotal :
      (∑ y : BitVec n, ‖c2 (some y) none‖ ^ 2) +
        (∑ y : BitVec n, ‖c2 none (some y)‖ ^ 2) + ‖c2 none none‖ ^ 2 ≤
      ∑ o₁ : Option (BitVec n), ∑ o₂ : Option (BitVec n), ‖c2 o₁ o₂‖ ^ 2 := by
    rw [Fintype.sum_option]
    simp_rw [Fintype.sum_option]
    have hRestNonneg : 0 ≤ ∑ x : BitVec n, ∑ y : BitVec n, ‖c2 (some x) (some y)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Finset.sum_add_distrib]
    linarith
  have hErrSqLe :
      ‖vecErr‖ ^ 2 ≤ ((2 : ℝ) / (2 : ℝ) ^ n) *
        (∑ y₁ : BitVec n, ∑ y₂ : BitVec n, ‖v y₁ y₂‖ ^ 2) := by
    rw [hPyth, ← hC2Iso]
    calc
      ‖vecZM‖ ^ 2 + ‖vecConst‖ ^ 2
          ≤ ((2 : ℝ) / (2 : ℝ) ^ n) *
              ((∑ y : BitVec n, ‖c2 (some y) none‖ ^ 2) +
               (∑ y : BitVec n, ‖c2 none (some y)‖ ^ 2) + ‖c2 none none‖ ^ 2) := by
            linarith [hZMBound, hConstBound]
      _ ≤ ((2 : ℝ) / (2 : ℝ) ^ n) *
            (∑ o₁ : Option (BitVec n), ∑ o₂ : Option (BitVec n), ‖c2 o₁ o₂‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hSubTotal (by positivity)
  have hErrNormLe :
      ‖vecErr‖ ≤ Real.sqrt ((2 : ℝ) / (2 : ℝ) ^ n) *
        Real.sqrt (∑ y₁ : BitVec n, ∑ y₂ : BitVec n, ‖v y₁ y₂‖ ^ 2) := by
    have hSqrt := Real.sqrt_le_sqrt hErrSqLe
    rw [Real.sqrt_sq (norm_nonneg vecErr), Real.sqrt_mul (by positivity)] at hSqrt
    exact hSqrt
  rw [← hNormV, ← hNormC]
  exact hTri.trans (add_le_add le_rfl hErrNormLe)

/-- **Standard-QROM Collision-Finding Protocol Bound (`qrom_collision_find_prob_le`):**
Let `A : UnitaryQromAdversary X Z n Q` be **any** `Q`-query quantum adversary interacting with a
uniformly random function `H : X → BitVec n` in the standard QROM, and let `peer : X × Z → X`
decode the second candidate input from `A`'s final `(x, z)` state (`x₁ = b.1`, `x₂ = peer (b.1, b.2.2)`).
Then the expected standard-QROM probability over uniform `H : X → BitVec n` that `A` outputs a
valid hash collision **`x₁ ≠ x₂` with `H x₁ = H x₂`** satisfies:
1. Tight Zhandry / `[CFHL21]` Corollary 4.2 + Theorem 5.7 bound:
   `𝔼_H[Pr[x₁ ≠ x₂ ∧ H x₁ = H x₂]] ≤ (√(5 * Q² * (Q - 1)) + √2)² / 2^n`, and
2. Clean universal cubic bound across **all** `Q : ℕ` (including `Q = 0`):
   **`𝔼_H[Pr[x₁ ≠ x₂ ∧ H x₁ = H x₂]] ≤ 5 * (Q + 1)³ / 2^n`**! -/
theorem qrom_collision_find_prob_le
    {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    {n Q : ℕ} (A : UnitaryQromAdversary X Z n Q)
    (peer : X × Z → X) :
    let isColl (H : X → BitVec n) (b : QromBasis X Z n) : Prop :=
      b.1 ≠ peer (b.1, b.2.2) ∧ H b.1 = H (peer (b.1, b.2.2))
    let expectedColl :=
      ((1 : ℝ) / (2 : ℝ) ^ (Fintype.card X * n)) *
        (∑ H : X → BitVec n,
          ‖projSub (isColl H) (runStdQromPrefix A H Q le_rfl)‖ ^ 2)
    expectedColl ≤
        ((Real.sqrt (5 * (Q : ℝ) ^ 2 * ((Q - 1 : ℕ) : ℝ)) + Real.sqrt 2) ^ 2) / (2 : ℝ) ^ n ∧
      expectedColl ≤ (5 * ((Q + 1 : ℕ) : ℝ) ^ 3) / (2 : ℝ) ^ n := by
  intro isColl expectedColl
  let Ψ_std := runStdPurifiedPrefix A Q le_rfl
  let Ψ_comp := runCompQromPrefix (fourierConjAdv A) Q le_rfl
  have hCompEq : compressPurifiedState Ψ_std = Ψ_comp :=
    compressPurifiedState_runStdPurifiedPrefix A Q le_rfl
  have hMPos : (0 : ℝ) < (2 : ℝ) ^ (Fintype.card X * n) := by positivity
  let P_coll_std := projSub (fun p : StdJointBasis X Z n => isColl p.2 p.1) Ψ_std
  have hExpEqPurified : expectedColl = ‖P_coll_std‖ ^ 2 := by
    dsimp only [expectedColl, P_coll_std]
    rw [projSub_norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
    have hEachH : ∀ H : X → BitVec n,
        (∑ b : QromBasis X Z n,
          if isColl H b then ‖Ψ_std (b, H)‖ ^ 2 else 0) =
        ((1 : ℝ) / (2 : ℝ) ^ (Fintype.card X * n)) *
          ‖projSub (isColl H) (runStdQromPrefix A H Q le_rfl)‖ ^ 2 := by
      intro H
      rw [projSub_norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hC : isColl H b
      · simp only [hC, ↓reduceIte, Ψ_std, runStdPurifiedPrefix_apply, norm_div,
          Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
          Real.sq_sqrt hMPos.le, one_div]
        ring
      · simp [hC]
    simp_rw [hEachH, ← Finset.mul_sum]
  -- Transform `Ψ_std` by `H_Y ⊗ I_H` (`isColl H b` depends only on `(b.1, b.2.2)`, commuting with `H_Y`!)
  let Φ : EuclideanSpace ℂ (StdJointBasis X Z n) :=
    applyMat (liftStdAdvMat (respHadamardMat X Z n)) Ψ_std
  have hPhiNormSq : ‖Φ‖ ^ 2 = 1 := by
    have hCompNorm := runCompQromPrefix_norm (fourierConjAdv A) Q le_rfl
    have hPsiNorm : ‖Ψ_std‖ = 1 := by
      rw [← compressPurifiedState_norm Ψ_std, hCompEq]; exact hCompNorm
    have hLiftUnit : IsUnitaryMat (liftStdAdvMat (n := n) (respHadamardMat X Z n)) := by
      ext ⟨q₁, H₁⟩ ⟨q₂, H₂⟩
      rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
      simp only [Matrix.conjTranspose_apply, liftStdAdvMat, Prod.mk.injEq]
      by_cases hH : H₁ = H₂
      · subst hH; simp only [and_true]
        have hEntry := congrFun (congrFun (respHadamardMat_unitary X Z n) q₁) q₂
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hEntry
        rw [← hEntry]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_eq_single H₁]
        · simp
        · intro H' _ hNe; simp [hNe]
        · intro hNot; exact False.elim (hNot (Finset.mem_univ _))
      · simp only [hH, and_false, ↓reduceIte]
        refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun H' _ => ?_
        by_cases h1 : H' = H₁
        · subst h1; simp [hH]
        · simp [h1]
    rw [unitary_preserves_norm hLiftUnit, hPsiNorm, one_pow]
  have hCollCommPhi :
      ‖P_coll_std‖ ^ 2 =
        ‖projSub (fun p : StdJointBasis X Z n => isColl p.2 p.1) Φ‖ ^ 2 := by
    rw [projSub_norm_sq_eq, projSub_norm_sq_eq,
      Fintype.sum_prod_type (α₁ := QromBasis X Z n) (α₂ := X → BitVec n),
      Fintype.sum_prod_type (α₁ := QromBasis X Z n) (α₂ := X → BitVec n),
      Finset.sum_comm (s := (Finset.univ : Finset (QromBasis X Z n))),
      Finset.sum_comm (s := (Finset.univ : Finset (QromBasis X Z n)))]
    refine Finset.sum_congr rfl fun H _ => ?_
    let S_H : X × Z → Prop := fun xz => xz.1 ≠ peer xz ∧ H xz.1 = H (peer xz)
    let ψ_H : EuclideanSpace ℂ (QromBasis X Z n) :=
      (EuclideanSpace.equiv _ ℂ).symm (fun b => Ψ_std (b, H))
    have hPhiH : ∀ b : QromBasis X Z n, Φ (b, H) = applyMat (respHadamardMat X Z n) ψ_H b := by
      intro b
      simp only [Φ, applyMat_apply, liftStdAdvMat]
      rw [Fintype.sum_prod_type (α₁ := QromBasis X Z n) (α₂ := X → BitVec n)]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.sum_eq_single H]
      · simp [ψ_H]
      · intro H' _ hNe; simp [hNe.symm]
      · intro hNot; exact False.elim (hNot (Finset.mem_univ _))
    have hCommH :
        projSub (fun b : QromBasis X Z n => S_H (b.1, b.2.2))
          (applyMat (respHadamardMat X Z n) ψ_H) =
        applyMat (respHadamardMat X Z n)
          (projSub (fun b : QromBasis X Z n => S_H (b.1, b.2.2)) ψ_H) := by
      rw [← applyMat_diagProjMat, ← applyMat_diagProjMat, applyMat_mul, applyMat_mul]
      have hConj := respHadamard_conj_xzProj (X := X) (Z := Z) (n := n) S_H
      have hMulR := congrArg (· * respHadamardMat X Z n) hConj
      simp only [Matrix.mul_assoc, respHadamardMat_mul_self, Matrix.mul_one] at hMulR
      rw [← hMulR]
    have hNormEq := unitary_preserves_norm (respHadamardMat_unitary X Z n)
      (projSub (fun b : QromBasis X Z n => S_H (b.1, b.2.2)) ψ_H)
    rw [← hCommH] at hNormEq
    have hSqEq :
        ‖projSub (fun b : QromBasis X Z n => S_H (b.1, b.2.2)) ψ_H‖ ^ 2 =
        ‖projSub (fun b : QromBasis X Z n => S_H (b.1, b.2.2))
          (applyMat (respHadamardMat X Z n) ψ_H)‖ ^ 2 := by rw [hNormEq]
    rw [projSub_norm_sq_eq, projSub_norm_sq_eq] at hSqEq
    simp_rw [← hPhiH] at hSqEq
    exact hSqEq
  have hCompFromPhi : ∀ (q₀ : QromBasis X Z n) (D : CompDb X n),
      Ψ_comp (q₀, D) = ∑ H : X → BitVec n, (∏ w : X, compLocalMat n (D w) (H w)) * Φ (q₀, H) := by
    intro q₀ D
    rw [← hCompEq]
    simp only [compressPurifiedState, stdToCompIsometryMat, Matrix.mulVec, dotProduct,
      Φ, applyMat_apply, liftStdAdvMat,
      EuclideanSpace.equiv, PiLp.coe_symm_continuousLinearEquiv, PiLp.coe_continuousLinearEquiv]
    simp_rw [Fintype.sum_prod_type (α₁ := QromBasis X Z n) (α₂ := X → BitVec n)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [Finset.sum_eq_single H]
    · simp; ring
    · intro H' _ hNe; simp [hNe.symm]
    · intro hNot; exact False.elim (hNot (Finset.mem_univ _))
  -- Fiberwise 2-register collision bound across each `q₀ = (x₁, ŷ, z)` where `x₁ ≠ x₂ := peer (x₁, z)`!
  have hFiberBound : ∀ q₀ : QromBasis X Z n,
      (∑ H : X → BitVec n, if isColl H q₀ then ‖Φ (q₀, H)‖ ^ 2 else 0) ≤
      (Real.sqrt (∑ D : CompDb X n, if HasDbCollision D then ‖Ψ_comp (q₀, D)‖ ^ 2 else 0) +
        Real.sqrt ((2 : ℝ) / (2 : ℝ) ^ n) *
          Real.sqrt (∑ H : X → BitVec n, ‖Φ (q₀, H)‖ ^ 2)) ^ 2 := by
    intro q₀
    let x₁ := q₀.1
    let x₂ := peer (q₀.1, q₀.2.2)
    by_cases hxNe : x₁ ≠ x₂
    · -- Split `X` into `{x₁, x₂}` (`x₁ ≠ x₂`) and `Outside := (Finset.univ.erase x₁).erase x₂`!
      let Outside : Finset X := (Finset.univ.erase x₁).erase x₂
      let RestH := {H₀ : X → BitVec n // H₀ x₁ = 0 ∧ H₀ x₂ = 0}
      let RestD := {D₀ : CompDb X n // D₀ x₁ = none ∧ D₀ x₂ = none}
      let M_rest : Matrix RestD RestH ℂ := fun D₀ H₀ =>
        ∏ w ∈ Outside, compLocalMat n (D₀.1 w) (H₀.1 w)
      have hMRestIso : M_restᴴ * M_rest = 1 := by
        ext H₁ H₂
        rw [Matrix.mul_apply, Matrix.one_apply]
        simp_rw [Matrix.conjTranspose_apply]
        dsimp only [M_rest]
        simp_rw [star_prod, ← Finset.prod_mul_distrib]
        let eRestD : (Outside → Option (BitVec n)) ≃ RestD :=
          { toFun := fun f =>
              ⟨fun w => if hw : w ∈ Outside then f ⟨w, hw⟩ else none, by
                have h1 : x₁ ∉ Outside := fun h =>
                  (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
                have h2 : x₂ ∉ Outside := Finset.notMem_erase x₂ _
                simp [h1, h2]⟩
            invFun := fun D₀ w => D₀.1 w.1
            left_inv := fun f => by ext ⟨w, hw⟩; simp [hw]
            right_inv := fun D₀ => by
              apply Subtype.ext; funext w
              by_cases hw2 : w = x₂
              · rw [hw2]
                have hNot : x₂ ∉ Outside := Finset.notMem_erase x₂ _
                simp [hNot, D₀.2.2]
              · by_cases hw1 : w = x₁
                · rw [hw1]
                  have hNot : x₁ ∉ Outside := fun h =>
                    (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
                  simp [hNot, D₀.2.1]
                · have hIn : w ∈ Outside := Finset.mem_erase.mpr
                    ⟨hw2, Finset.mem_erase.mpr ⟨hw1, Finset.mem_univ w⟩⟩
                  simp [hIn] }
        rw [← Equiv.sum_comp eRestD]
        have hRewriteProd : ∀ f : Outside → Option (BitVec n),
            (∏ w ∈ Outside,
              star (compLocalMat n ((eRestD f).1 w) (H₁.1 w)) *
                compLocalMat n ((eRestD f).1 w) (H₂.1 w)) =
            ∏ w : Outside,
              (star (compLocalMat n (f w) (H₁.1 w.1)) * compLocalMat n (f w) (H₂.1 w.1)) := by
          intro f
          rw [← Finset.prod_coe_sort Outside]
          refine Finset.prod_congr rfl fun ⟨w, hw⟩ _ => ?_
          dsimp only [eRestD, Equiv.coe_fn_mk]
          simp only [hw, ↓reduceDIte]
        simp_rw [hRewriteProd]
        rw [sum_pi_prod_eq_prod_sum (fun (w : Outside) (outOpt : Option (BitVec n)) =>
          star (compLocalMat n outOpt (H₁.1 w.1)) * compLocalMat n outOpt (H₂.1 w.1))]
        have hLocEach : ∀ w : Outside,
            (∑ outOpt : Option (BitVec n),
              star (compLocalMat n outOpt (H₁.1 w.1)) * compLocalMat n outOpt (H₂.1 w.1)) =
            if H₁.1 w.1 = H₂.1 w.1 then 1 else 0 := by
          intro w
          have hLoc := congrFun (congrFun (compLocalMat_isometry n) (H₁.1 w.1)) (H₂.1 w.1)
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hLoc
        simp_rw [hLocEach]
        by_cases hEq : H₁ = H₂
        · subst hEq; simp
        · rw [ite_eq_right hEq]
          obtain ⟨w₀, hw₀Ne⟩ : ∃ w₀ : Outside, H₁.1 w₀.1 ≠ H₂.1 w₀.1 := by
            by_contra hAll; push Not at hAll
            apply hEq; apply Subtype.ext; funext w
            by_cases hw1 : w = x₁
            · subst hw1; rw [H₁.2.1, H₂.2.1]
            · by_cases hw2 : w = x₂
              · subst hw2; rw [H₁.2.2, H₂.2.2]
              · exact hAll ⟨w, Finset.mem_erase.mpr
                  ⟨hw2, Finset.mem_erase.mpr ⟨hw1, Finset.mem_univ w⟩⟩⟩
          exact Finset.prod_eq_zero (Finset.mem_univ w₀) (ite_eq_right hw₀Ne)
      let updH : RestH → BitVec n → BitVec n → (X → BitVec n) := fun H₀ y₁ y₂ =>
        Function.update (Function.update H₀.1 x₁ y₁) x₂ y₂
      let updD : RestD → Option (BitVec n) → Option (BitVec n) → CompDb X n := fun D₀ o₁ o₂ =>
        Function.update (Function.update D₀.1 x₁ o₁) x₂ o₂
      let ψ_part : RestD → BitVec n → BitVec n → ℂ := fun D₀ y₁ y₂ =>
        ∑ H₀ : RestH, M_rest D₀ H₀ * Φ (q₀, updH H₀ y₁ y₂)
      have hPartNorm : ∀ y₁ y₂ : BitVec n,
          (∑ D₀ : RestD, ‖ψ_part D₀ y₁ y₂‖ ^ 2) =
            ∑ H₀ : RestH, ‖Φ (q₀, updH H₀ y₁ y₂)‖ ^ 2 := by
        intro y₁ y₂
        let vecIn : EuclideanSpace ℂ RestH :=
          (EuclideanSpace.equiv RestH ℂ).symm (fun H₀ => Φ (q₀, updH H₀ y₁ y₂))
        have hSq := congrArg (· ^ 2) (applyRectIsometry_norm M_rest hMRestIso vecIn)
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hSq
        exact hSq
      let eH : (BitVec n × BitVec n × RestH) ≃ (X → BitVec n) :=
        { toFun := fun ⟨y₁, y₂, H₀⟩ => updH H₀ y₁ y₂
          invFun := fun H =>
            (H x₁, H x₂, ⟨Function.update (Function.update H x₁ 0) x₂ 0, by
              simp [Function.update_of_ne hxNe]⟩)
          left_inv := fun ⟨y₁, y₂, H₀⟩ => by
            dsimp only [updH]
            ext1
            · simp [Function.update_of_ne hxNe]
            · ext1
              · simp
              · apply Subtype.ext; funext w
                by_cases hw2 : w = x₂
                · subst hw2; simp [H₀.2.2]
                · by_cases hw1 : w = x₁
                  · subst hw1; simp [Function.update_of_ne hxNe, H₀.2.1]
                  · simp [Function.update_of_ne hw2, Function.update_of_ne hw1]
          right_inv := fun H => by
            funext w
            dsimp only [updH]
            by_cases hw2 : w = x₂
            · subst hw2; simp
            · by_cases hw1 : w = x₁
              · subst hw1; simp [Function.update_of_ne hxNe]
              · simp [Function.update_of_ne hw2, Function.update_of_ne hw1] }
      let eD : (Option (BitVec n) × Option (BitVec n) × RestD) ≃ CompDb X n :=
        { toFun := fun ⟨o₁, o₂, D₀⟩ => updD D₀ o₁ o₂
          invFun := fun D =>
            (D x₁, D x₂, ⟨Function.update (Function.update D x₁ none) x₂ none, by
              simp [Function.update_of_ne hxNe]⟩)
          left_inv := fun ⟨o₁, o₂, D₀⟩ => by
            dsimp only [updD]
            ext1
            · simp [Function.update_of_ne hxNe]
            · ext1
              · simp
              · apply Subtype.ext; funext w
                by_cases hw2 : w = x₂
                · subst hw2; simp [D₀.2.2]
                · by_cases hw1 : w = x₁
                  · subst hw1; simp [Function.update_of_ne hxNe, D₀.2.1]
                  · simp [Function.update_of_ne hw2, Function.update_of_ne hw1]
          right_inv := fun D => by
            funext w
            dsimp only [updD]
            by_cases hw2 : w = x₂
            · subst hw2; simp
            · by_cases hw1 : w = x₁
              · subst hw1; simp [Function.update_of_ne hxNe]
              · simp [Function.update_of_ne hw2, Function.update_of_ne hw1] }
      have hCompAtD0 : ∀ (D₀ : RestD) (o₁ o₂ : Option (BitVec n)),
          Ψ_comp (q₀, updD D₀ o₁ o₂) =
            ∑ y₁ : BitVec n, ∑ y₂ : BitVec n,
              compLocalMat n o₁ y₁ * compLocalMat n o₂ y₂ * ψ_part D₀ y₁ y₂ := by
        intro D₀ o₁ o₂
        rw [hCompFromPhi, ← Equiv.sum_comp eH, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
        dsimp only [ψ_part, M_rest, eH, Equiv.coe_fn_mk]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun H₀ _ => ?_
        have hMem1 : x₁ ∈ (Finset.univ : Finset X) := Finset.mem_univ x₁
        have hMem2 : x₂ ∈ Finset.univ.erase x₁ :=
          Finset.mem_erase.mpr ⟨hxNe.symm, Finset.mem_univ x₂⟩
        rw [← Finset.mul_prod_erase Finset.univ _ hMem1,
            ← Finset.mul_prod_erase (Finset.univ.erase x₁) _ hMem2]
        have hAt1D : updD D₀ o₁ o₂ x₁ = o₁ := by simp [updD, Function.update_of_ne hxNe]
        have hAt2D : updD D₀ o₁ o₂ x₂ = o₂ := by simp [updD]
        have hAt1H : updH H₀ y₁ y₂ x₁ = y₁ := by simp [updH, Function.update_of_ne hxNe]
        have hAt2H : updH H₀ y₁ y₂ x₂ = y₂ := by simp [updH]
        rw [hAt1D, hAt2D, hAt1H, hAt2H]
        have hOutEq :
            (∏ w ∈ Outside, compLocalMat n (updD D₀ o₁ o₂ w) (updH H₀ y₁ y₂ w)) =
            ∏ w ∈ Outside, compLocalMat n (D₀.1 w) (H₀.1 w) := by
          refine Finset.prod_congr rfl fun w hw => ?_
          have hw2 : w ≠ x₂ := (Finset.mem_erase.mp hw).1
          have hw1 : w ≠ x₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw)).1
          simp [updD, updH, Function.update_of_ne hw2, Function.update_of_ne hw1]
        change (compLocalMat n o₁ y₁ *
            (compLocalMat n o₂ y₂ *
              ∏ w ∈ Outside, compLocalMat n (updD D₀ o₁ o₂ w) (updH H₀ y₁ y₂ w))) *
            Φ (q₀, updH H₀ y₁ y₂) = _
        rw [hOutEq]
        ring
      -- Rewrite LHS collision mass at `q₀`:
      have hLHSEq :
          (∑ H : X → BitVec n, if isColl H q₀ then ‖Φ (q₀, H)‖ ^ 2 else 0) =
          ∑ D₀ : RestD, ∑ y : BitVec n, ‖ψ_part D₀ y y‖ ^ 2 := by
        rw [← Equiv.sum_comp eH, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        have hCond : ∀ (y₁ y₂ : BitVec n) (H₀ : RestH),
            isColl (updH H₀ y₁ y₂) q₀ ↔ y₁ = y₂ := by
          intro y₁ y₂ H₀
          dsimp only [isColl]
          change (x₁ ≠ x₂ ∧ updH H₀ y₁ y₂ x₁ = updH H₀ y₁ y₂ x₂) ↔ y₁ = y₂
          simp [updH, hxNe]
        dsimp only [eH, Equiv.coe_fn_mk]
        simp_rw [hCond]
        have hInner : ∀ y₁ : BitVec n,
            (∑ y₂ : BitVec n, ∑ H₀ : RestH,
              if y₁ = y₂ then ‖Φ (q₀, updH H₀ y₁ y₂)‖ ^ 2 else 0) =
            ∑ D₀ : RestD, ‖ψ_part D₀ y₁ y₁‖ ^ 2 := by
          intro y₁
          rw [Finset.sum_eq_single y₁]
          · simp [hPartNorm y₁ y₁]
          · intro y₂ _ hNe; simp [hNe.symm]
          · intro hNot; exact False.elim (hNot (Finset.mem_univ _))
        simp_rw [hInner]
        exact Finset.sum_comm
      -- Rewrite total `Φ` mass at `q₀`:
      have hTotPhiClean :
          (∑ H : X → BitVec n, ‖Φ (q₀, H)‖ ^ 2) =
          ∑ D₀ : RestD, ∑ y₁ : BitVec n, ∑ y₂ : BitVec n, ‖ψ_part D₀ y₁ y₂‖ ^ 2 := by
        rw [← Equiv.sum_comp eH, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        dsimp only [eH, Equiv.coe_fn_mk]
        simp_rw [← hPartNorm]
        calc
          (∑ y₁ : BitVec n, ∑ y₂ : BitVec n, ∑ D₀ : RestD, ‖ψ_part D₀ y₁ y₂‖ ^ 2)
              = ∑ y₁ : BitVec n, ∑ D₀ : RestD, ∑ y₂ : BitVec n, ‖ψ_part D₀ y₁ y₂‖ ^ 2 :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ D₀ : RestD, ∑ y₁ : BitVec n, ∑ y₂ : BitVec n, ‖ψ_part D₀ y₁ y₂‖ ^ 2 :=
                Finset.sum_comm
      -- Bound `∑_{D₀, y} ‖c2(D₀)(some y)(some y)‖² ≤ ∑_D (if HasDbCollision D then ‖Ψ_comp (q₀, D)‖² else 0)`!
      let c2Of : RestD → Option (BitVec n) → Option (BitVec n) → ℂ := fun D₀ o₁ o₂ =>
        ∑ y₁ : BitVec n, ∑ y₂ : BitVec n,
          compLocalMat n o₁ y₁ * compLocalMat n o₂ y₂ * ψ_part D₀ y₁ y₂
      have hCompCollGe :
          (∑ D₀ : RestD, ∑ y : BitVec n, ‖c2Of D₀ (some y) (some y)‖ ^ 2) ≤
          ∑ D : CompDb X n, if HasDbCollision D then ‖Ψ_comp (q₀, D)‖ ^ 2 else 0 := by
        rw [← Equiv.sum_comp eD, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        dsimp only [eD, Equiv.coe_fn_mk]
        -- Swap `D₀` outside `o₁, o₂`:
        have hSwapD :
            (∑ o₁ : Option (BitVec n), ∑ o₂ : Option (BitVec n), ∑ D₀ : RestD,
              if HasDbCollision (updD D₀ o₁ o₂) then ‖Ψ_comp (q₀, updD D₀ o₁ o₂)‖ ^ 2 else 0) =
            ∑ D₀ : RestD, ∑ o₁ : Option (BitVec n), ∑ o₂ : Option (BitVec n),
              if HasDbCollision (updD D₀ o₁ o₂) then ‖Ψ_comp (q₀, updD D₀ o₁ o₂)‖ ^ 2 else 0 := by
          calc
            _ = ∑ o₁ : Option (BitVec n), ∑ D₀ : RestD, ∑ o₂ : Option (BitVec n),
                  if HasDbCollision (updD D₀ o₁ o₂) then ‖Ψ_comp (q₀, updD D₀ o₁ o₂)‖ ^ 2 else 0 :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := Finset.sum_comm
        rw [hSwapD]
        refine Finset.sum_le_sum fun D₀ _ => ?_
        rw [Fintype.sum_option]
        refine le_trans ?_
          (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity))
        refine Finset.sum_le_sum fun y _ => ?_
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (some y))]
        refine le_add_of_le_of_nonneg ?_
          (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
        have hIsCollD : HasDbCollision (updD D₀ (some y) (some y)) :=
          ⟨x₁, x₂, hxNe, y, by simp [updD, Function.update_of_ne hxNe], by simp [updD]⟩
        simp only [hIsCollD, ↓reduceIte, hCompAtD0 D₀ (some y) (some y), c2Of]
        exact le_rfl
      -- Apply Minkowski across `D₀ : RestD` using `compLocal2_collision_amplitude_bound`!
      rw [hLHSEq, hTotPhiClean]
      let aD : RestD → ℝ := fun D₀ =>
        Real.sqrt (∑ y : BitVec n, ‖c2Of D₀ (some y) (some y)‖ ^ 2)
      let bD : RestD → ℝ := fun D₀ =>
        Real.sqrt ((2 : ℝ) / (2 : ℝ) ^ n) *
          Real.sqrt (∑ y₁ : BitVec n, ∑ y₂ : BitVec n, ‖ψ_part D₀ y₁ y₂‖ ^ 2)
      let vecA : EuclideanSpace ℝ RestD := (EuclideanSpace.equiv RestD ℝ).symm aD
      let vecB : EuclideanSpace ℝ RestD := (EuclideanSpace.equiv RestD ℝ).symm bD
      have hPerD0 : ∀ D₀ : RestD,
          ∑ y : BitVec n, ‖ψ_part D₀ y y‖ ^ 2 ≤ (aD D₀ + bD D₀) ^ 2 := by
        intro D₀
        have hLoc := compLocal2_collision_amplitude_bound n (ψ_part D₀)
        have h0 : 0 ≤ Real.sqrt (∑ y : BitVec n, ‖ψ_part D₀ y y‖ ^ 2) := Real.sqrt_nonneg _
        have hSq := mul_self_le_mul_self h0 hLoc
        rwa [Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), ← sq] at hSq
      have hSumLeVec :
          (∑ D₀ : RestD, ∑ y : BitVec n, ‖ψ_part D₀ y y‖ ^ 2) ≤ ‖vecA + vecB‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine (Finset.sum_le_sum fun D₀ _ => hPerD0 D₀).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun D₀ _ => ?_
        have hNonneg : 0 ≤ aD D₀ + bD D₀ :=
          add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        simp [vecA, vecB, Real.norm_of_nonneg hNonneg]
      have hNormALe : ‖vecA‖ ≤
          Real.sqrt (∑ D : CompDb X n, if HasDbCollision D then ‖Ψ_comp (q₀, D)‖ ^ 2 else 0) := by
        rw [← Real.sqrt_sq (norm_nonneg vecA), EuclideanSpace.norm_sq_eq]
        refine Real.sqrt_le_sqrt (le_trans (le_of_eq ?_) hCompCollGe)
        refine Finset.sum_congr rfl fun D₀ _ => ?_
        simp only [vecA, aD, PiLp.coe_symm_continuousLinearEquiv,
          Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have h2Nonneg : 0 ≤ (2 : ℝ) / (2 : ℝ) ^ n := by positivity
      have hNormBEq : ‖vecB‖ =
          Real.sqrt ((2 : ℝ) / (2 : ℝ) ^ n) *
            Real.sqrt (∑ D₀ : RestD, ∑ y₁ : BitVec n, ∑ y₂ : BitVec n, ‖ψ_part D₀ y₁ y₂‖ ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg vecB), EuclideanSpace.norm_sq_eq]
        have hIn :
            (∑ D₀ : RestD, ‖vecB D₀‖ ^ 2) =
              ((2 : ℝ) / (2 : ℝ) ^ n) *
                (∑ D₀ : RestD, ∑ y₁ : BitVec n, ∑ y₂ : BitVec n, ‖ψ_part D₀ y₁ y₂‖ ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun D₀ _ => ?_
          have hbNonneg : 0 ≤ bD D₀ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          simp only [vecB, bD, PiLp.coe_symm_continuousLinearEquiv,
            Real.norm_of_nonneg hbNonneg, mul_pow, Real.sq_sqrt h2Nonneg,
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        rw [hIn, Real.sqrt_mul (by positivity)]
      have hTriAB : ‖vecA + vecB‖ ≤
          Real.sqrt (∑ D : CompDb X n, if HasDbCollision D then ‖Ψ_comp (q₀, D)‖ ^ 2 else 0) +
            Real.sqrt ((2 : ℝ) / (2 : ℝ) ^ n) *
              Real.sqrt (∑ D₀ : RestD, ∑ y₁ : BitVec n, ∑ y₂ : BitVec n, ‖ψ_part D₀ y₁ y₂‖ ^ 2) :=
        (norm_add_le vecA vecB).trans (by rw [← hNormBEq]; linarith [hNormALe])
      have hSqTri := mul_self_le_mul_self (norm_nonneg _) hTriAB
      rw [← sq, ← sq] at hSqTri
      exact hSumLeVec.trans hSqTri
    · -- When `x₁ = x₂`, `isColl H q₀` is false (`¬ (x₁ ≠ x₂)`), so LHS is `0 ≤ RHS`!
      have hZeroLHS :
          (∑ H : X → BitVec n, if isColl H q₀ then ‖Φ (q₀, H)‖ ^ 2 else 0) = 0 := by
        refine Finset.sum_eq_zero fun H _ => ?_
        have hNot : ¬ isColl H q₀ := fun h => hxNe h.1
        simp [hNot]
      rw [hZeroLHS]
      exact sq_nonneg _
  -- Global Minkowski across all `q₀ : QromBasis X Z n`!
  let aq : QromBasis X Z n → ℝ := fun q₀ =>
    Real.sqrt (∑ D : CompDb X n, if HasDbCollision D then ‖Ψ_comp (q₀, D)‖ ^ 2 else 0)
  let bq : QromBasis X Z n → ℝ := fun q₀ =>
    Real.sqrt ((2 : ℝ) / (2 : ℝ) ^ n) *
      Real.sqrt (∑ H : X → BitVec n, ‖Φ (q₀, H)‖ ^ 2)
  let vAq : EuclideanSpace ℝ (QromBasis X Z n) := (EuclideanSpace.equiv _ ℝ).symm aq
  let vBq : EuclideanSpace ℝ (QromBasis X Z n) := (EuclideanSpace.equiv _ ℝ).symm bq
  have hGlobalLe : expectedColl ≤ (‖vAq‖ + ‖vBq‖) ^ 2 := by
    rw [hExpEqPurified, hCollCommPhi, projSub_norm_sq_eq, Fintype.sum_prod_type]
    have h1 : (∑ q₀ : QromBasis X Z n, ∑ H : X → BitVec n,
        if isColl H q₀ then ‖Φ (q₀, H)‖ ^ 2 else 0) ≤ ‖vAq + vBq‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine (Finset.sum_le_sum fun q₀ _ => hFiberBound q₀).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun q₀ _ => ?_
      have hNonneg : 0 ≤ aq q₀ + bq q₀ :=
        add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      change (aq q₀ + bq q₀) ^ 2 = _
      simp [vAq, vBq, Real.norm_of_nonneg hNonneg]
    have h2 := mul_self_le_mul_self (norm_nonneg _) (norm_add_le vAq vBq)
    rw [← sq, ← sq] at h2
    exact h1.trans h2
  have hNormVAqLe :
      ‖vAq‖ ≤ Real.sqrt (5 * (Q : ℝ) ^ 2 * ((Q - 1 : ℕ) : ℝ)) / Real.sqrt ((2 : ℝ) ^ n) := by
    have hEqDb : ‖vAq‖ ^ 2 = ‖projBadDb HasDbCollision Ψ_comp‖ ^ 2 := by
      unfold projBadDb
      rw [EuclideanSpace.norm_sq_eq, projSub_norm_sq_eq,
        Fintype.sum_prod_type (α₁ := QromBasis X Z n) (α₂ := CompDb X n)]
      refine Finset.sum_congr rfl fun q₀ _ => ?_
      have hSumNonneg : 0 ≤ ∑ D : CompDb X n,
          if HasDbCollision D then ‖Ψ_comp (q₀, D)‖ ^ 2 else 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      simp only [vAq, aq, PiLp.coe_symm_continuousLinearEquiv,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hSumNonneg]
    have hSqBound := (compressedDb_collision_mass_bound (fourierConjAdv A)).2.1
    rw [← hEqDb] at hSqBound
    have hSqrt := Real.sqrt_le_sqrt hSqBound
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (by positivity)] at hSqrt
  have h2Nonneg : 0 ≤ (2 : ℝ) / (2 : ℝ) ^ n := by positivity
  have hNormVBqEq : ‖vBq‖ = Real.sqrt 2 / Real.sqrt ((2 : ℝ) ^ n) := by
    have hSq : ‖vBq‖ ^ 2 = (2 : ℝ) / (2 : ℝ) ^ n := by
      rw [EuclideanSpace.norm_sq_eq]
      have hEach : ∀ q₀ : QromBasis X Z n,
          ‖vBq q₀‖ ^ 2 = ((2 : ℝ) / (2 : ℝ) ^ n) *
            (∑ H : X → BitVec n, ‖Φ (q₀, H)‖ ^ 2) := by
        intro q₀
        have hbNonneg : 0 ≤ bq q₀ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        simp only [vBq, bq, PiLp.coe_symm_continuousLinearEquiv,
          Real.norm_of_nonneg hbNonneg, mul_pow, Real.sq_sqrt h2Nonneg,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      simp_rw [hEach, ← Finset.mul_sum]
      rw [← Fintype.sum_prod_type (f := fun p : StdJointBasis X Z n => ‖Φ p‖ ^ 2),
        ← EuclideanSpace.norm_sq_eq, hPhiNormSq, mul_one]
    rw [← Real.sqrt_sq (norm_nonneg vBq), hSq, Real.sqrt_div (by norm_num)]
  have hSumLe :
      ‖vAq‖ + ‖vBq‖ ≤
        (Real.sqrt (5 * (Q : ℝ) ^ 2 * ((Q - 1 : ℕ) : ℝ)) + Real.sqrt 2) /
          Real.sqrt ((2 : ℝ) ^ n) := by
    rw [hNormVBqEq, add_div]
    exact add_le_add hNormVAqLe le_rfl
  have hMainBound :
      expectedColl ≤
        ((Real.sqrt (5 * (Q : ℝ) ^ 2 * ((Q - 1 : ℕ) : ℝ)) + Real.sqrt 2) ^ 2) / (2 : ℝ) ^ n := by
    have h0 : 0 ≤ ‖vAq‖ + ‖vBq‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hSq := mul_self_le_mul_self h0 hSumLe
    rw [← sq, ← sq, div_pow, Real.sq_sqrt (by positivity)] at hSq
    exact hGlobalLe.trans hSq
  refine ⟨hMainBound, ?_⟩
  -- Prove `(√(5 * Q² * (Q - 1)) + √2)² ≤ 5 * (Q + 1)³` for ALL `Q : ℕ`!
  have hNumLe :
      (Real.sqrt (5 * (Q : ℝ) ^ 2 * ((Q - 1 : ℕ) : ℝ)) + Real.sqrt 2) ^ 2 ≤
        5 * ((Q + 1 : ℕ) : ℝ) ^ 3 := by
    cases Q with
    | zero =>
      simp only [Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul, Real.sqrt_zero,
        zero_add, Nat.cast_one, one_pow, mul_one, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    | succ k =>
      simp only [Nat.add_sub_cancel]
      push_cast
      -- We want `(√(5 (k+1)² k) + √2)² ≤ 5 (k+2)³`, i.e.,
      -- `√(5 (k+1)² k) + √2 ≤ √(5 (k+2)³)`!
      -- Equivalently, squaring `(a + b)² ≤ (1 + 1/(3k + 3)) a² + (1 + 3k + 3) b²`!
      -- Wait: let's check Cauchy–Schwarz `(1 * a + 1 * b)²` with weights!
      -- At `k = 0`: `a = 0`, `(0 + √2)² = 2 ≤ 5 * 2³ = 40`!
      -- At `k ≥ 1`: `(a + b)² = a² + 2 a b + b²`.
      -- Note `2 * a * b = 2 * √(10 * (k+1)² * k) ≤ 2 * √(16 * (k+1)⁴) = 8 * (k+1)²`?
      -- Wait: `5 * (k+2)³ - 5 * (k+1)² * k = 5 * (k³ + 6k² + 12k + 8 - k³ - 2k² - k) = 5 * (4k² + 11k + 8) = 20k² + 55k + 40`!
      -- Let's compare `2 * a * b + b²` against `20k² + 55k + 40`:
      -- `b² = 2`. And `2 * a * b = 2 * √(10 * (k+1)² * k)`.
      -- By AM-GM (`2 * x * y ≤ x² + y²` with `x = a = √(5 (k+1)² k)`? No, `x = a / √k`?):
      -- Even simpler! `2 * a * b ≤ (a² / c) + c * b²`? At `c = k + 1`:
      -- `2 * √(5 (k+1)² k) * √2 = 2 * (k+1) * √(10 * k)`.
      -- Since `2 * √(10 * k) ≤ 10 * k + 1` (by `(√(10k) - 1)² ≥ 0`!),
      -- `2 * a * b ≤ (k + 1) * (10 * k + 1) = 10k² + 11k + 1`!
      -- Then `a² + 2 * a * b + b² ≤ 5(k+1)²k + (10k² + 11k + 1) + 2 = 5k³ + 20k² + 16k + 3`
      -- WHICH IS STRICTLY LESS THAN `5 * (k + 2)³ = 5k³ + 30k² + 60k + 40` for EVERY `k ≥ 0`!!
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      let a := Real.sqrt (5 * ((k : ℝ) + 1) ^ 2 * (k : ℝ))
      let b := Real.sqrt 2
      have habEq : 2 * a * b = 2 * ((k : ℝ) + 1) * Real.sqrt (10 * (k : ℝ)) := by
        dsimp only [a, b]
        have h1 : 5 * ((k : ℝ) + 1) ^ 2 * (k : ℝ) = ((k : ℝ) + 1) ^ 2 * (5 * (k : ℝ)) := by ring
        rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
        have h2 : Real.sqrt (5 * (k : ℝ)) * Real.sqrt 2 = Real.sqrt (10 * (k : ℝ)) := by
          rw [← Real.sqrt_mul (by positivity)]
          congr 1; ring
        calc 2 * (((k : ℝ) + 1) * Real.sqrt (5 * (k : ℝ))) * Real.sqrt 2
            = 2 * ((k : ℝ) + 1) * (Real.sqrt (5 * (k : ℝ)) * Real.sqrt 2) := by ring
          _ = 2 * ((k : ℝ) + 1) * Real.sqrt (10 * (k : ℝ)) := by rw [h2]
      have hAmGm : 2 * Real.sqrt (10 * (k : ℝ)) ≤ 10 * (k : ℝ) + 1 := by
        have hSqNonneg : 0 ≤ (Real.sqrt (10 * (k : ℝ)) - 1) ^ 2 := sq_nonneg _
        have hSq10k : Real.sqrt (10 * (k : ℝ)) ^ 2 = 10 * (k : ℝ) :=
          Real.sq_sqrt (by positivity)
        nlinarith
      have hCross : 2 * a * b ≤ ((k : ℝ) + 1) * (10 * (k : ℝ) + 1) := by
        rw [habEq]
        have hk1 : (0 : ℝ) ≤ (k : ℝ) + 1 := by linarith
        nlinarith
      have haSq : a ^ 2 = 5 * ((k : ℝ) + 1) ^ 2 * (k : ℝ) :=
        Real.sq_sqrt (by positivity)
      have hbSq : b ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      change (a + b) ^ 2 ≤ 5 * ((k : ℝ) + 1 + 1) ^ 3
      have hExpand : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring
      rw [hExpand, haSq, hbSq]
      nlinarith [sq_nonneg (k : ℝ), mul_nonneg hk0 (sq_nonneg (k : ℝ))]
  exact hMainBound.trans (div_le_div_of_nonneg_right hNumLe (by positivity))

end ProtocolSecurityBounds

end AuroraSoundness

