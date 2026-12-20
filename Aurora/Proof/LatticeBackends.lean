module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.ModesAndGrades
public import Aurora.Core.Syntax
public import Aurora.Proof.MBP
public import Aurora.Proof.PresSquares

/-!
# `Aurora.Proof.LatticeBackends` — Multi-Variety Lattice, Galois-Ring, & Matrix-FHE Algebra

Mechanizes first-class cryptographic agility for Aurora's Lattice, Galois-Ring, and Matrix-FHE
proof backends with **zero Mathlib dependencies**, **zero `Classical.choice`**, and **zero
trust bypasses**:

1. **Rank-$\kappa \ge 2$ `Module-SIS`, `[LS18]` Gaussian-Norm Invertibility, & Norm-Graded Folding**:
   - `NegacyclicElem d`, `infNorm`, `sqNorm`, negacyclic arithmetic mod $X^d + 1$, centered mod-$q$
     `ModuleSisMatrix`, and `ModuleRankSafe κ` (`2 ≤ κ`, defeating smooth-conductor rank-1 Ring-SIS
     filtration);
   - `gaussian_norm_unit_mod_prime` (`[LS18]` / `PikkuFold` foundation) + `Q_6^*` prime `(229, 107)`
     instantiation (`|y_0|, |y_1| ≤ 8`);
   - `normGraded_k_fold_bound`, `two_transcript_moduleSis_extract_or_collision` (extracting a
     nonzero-mod-`q` short kernel vector when `2 * B_acc < q`), and
     `moduleSis_wraparound_forgery_counterexample` (showing wraparound failure when `2 * B_acc ≥ q`).

2. **`Akita` + `SetupDeferral` + `Whiteout` Statistical Hiding (`256b / 512b` Extension Challenges)**:
   - `setupDeferral_reduces_matrix_scan`: exact bilinear transpose identity compressing an
     $O(\kappa \cdot n)$ setup matrix scan to `1` deferred linear claim over any `CommRingModel R`;
   - `AkitaChallengeExt` (`ext256` / `ext512`) + `akitaExt_clears_rbr_floor` (`Everyday80` `168b`
     and `Standard128` `264b` QROM RBR across up to $2^{34}$ variables);
   - `WhiteoutBoxMask`, `whiteout_accepted_bijection_witness_independent`, and
     `whiteout_accept_count_witness_independent` (exact witness-independent acceptance bijection AND
     exact non-abort count `2 * (B_mask - B_cw) + 1` out of `2 * B_mask + 1`).

3. **`payPerSupportAjtai` Sparse One-Hot Commitments & `coLatticeThresholdMpc`**:
   - Addition-only (`0`-multiplication) `payPerSupportAjtai` proved equal to full dense matrix-vector
     commitments on 1-hot pointers (`payPerSupportAjtai_one_eq_dense_matVec`);
   - `coLatticeThresholdMpc_homomorphic`: exact additive homomorphism across $S$ secret-sharing seats
     over any `CommRingModel R`.

4. **Galois Ring `GR(2^k, d)` Teichmüller Root Bound, `C_{127}^{(7)}` Tropical Matrix-FHE Noise, &
   `AUDIT_W5_01 C-04` `@Hid` Projection Guard**:
   - `galoisRing_teichmuller_linear_root_bound`: at most `1` root in any duplicate-free Teichmüller
     challenge set even over zero-divisor rings (witnessed on `ZMod4 = Z/4Z`);
   - `TropicalNoise` semiring laws (`tropAdd_comm`, `tropAdd_assoc`, `tropMul_distrib_tropAdd`),
     `FheCiphertext`, and `decryptMatrixFheLora` blocking unverified/noisy ciphertexts;
   - `checkLinearProjectionSecrecy` (`AUDIT_W5_01 C-04`) rejecting under-blinded `.hid` linear
     projections, paired with `unblinded_identity_projection_leaks_hid_witness`.
-/

public section

namespace Aurora.Proof.LatticeBackends

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Proof.MBP
open Aurora.Proof.PresSquares

universe u

/-! ## 0. Shared Finite-Index & `CommRingModel` Algebra Helpers -/

/-- Ring subtraction `a - b := a + (-b)` over any `CommRingModel R`. -/
@[expose] def ringSub {R : Type u} (C : CommRingModel R) (a b : R) : R :=
  C.ringSub a b

theorem ringSub_self {R : Type u} (C : CommRingModel R) (a : R) :
    ringSub C a a = C.zero :=
  C.ringSub_self a

theorem neg_add_distrib {R : Type u} (C : CommRingModel R) (a b : R) :
    C.neg (C.add a b) = C.add (C.neg a) (C.neg b) :=
  C.ringNeg_add_distrib a b

theorem mul_neg_right {R : Type u} (C : CommRingModel R) (a b : R) :
    C.mul a (C.neg b) = C.neg (C.mul a b) :=
  C.ringMul_neg_right a b

theorem mul_ringSub_right {R : Type u} (C : CommRingModel R) (a b c : R) :
    C.mul a (ringSub C b c) = ringSub C (C.mul a b) (C.mul a c) := by
  unfold ringSub Aurora.Prelude.CommRingModel.ringSub
  rw [C.left_distrib, mul_neg_right]

theorem ringSub_add_cancel {R : Type u} (C : CommRingModel R) (a b c : R) :
    ringSub C (C.add a c) (C.add b c) = ringSub C a b := by
  unfold ringSub Aurora.Prelude.CommRingModel.ringSub
  rw [neg_add_distrib, C.add_four_interchange a (C.neg b) c (C.neg c),
      C.add_right_neg, C.add_zero]

theorem finSum_zero {R : Type u} (C : CommRingModel R) :
    (w : Nat) → finSum C (fun (_ : Fin w) => C.zero) = C.zero
  | 0 => rfl
  | w + 1 => by
    unfold finSum headFin tailFin
    rw [finSum_zero C w, C.zero_add]

theorem finSum_mul_right {R : Type u} (C : CommRingModel R) (c : R) :
    {w : Nat} → (f : Fin w → R) →
      C.mul (finSum C f) c = finSum C (fun i => C.mul (f i) c)
  | 0, _ => C.zero_mul c
  | _ + 1, f => by
    unfold finSum
    rw [C.right_distrib, finSum_mul_right C c (tailFin f)]
    rfl

theorem finSum_sub {R : Type u} (C : CommRingModel R) :
    {w : Nat} → (f g : Fin w → R) →
      finSum C (fun i => ringSub C (f i) (g i)) = ringSub C (finSum C f) (finSum C g)
  | 0, _, _ => by
    unfold finSum ringSub Aurora.Prelude.CommRingModel.ringSub
    rw [C.neg_zero, C.add_zero]
  | _ + 1, f, g => by
    unfold finSum
    have hTail : tailFin (fun i => ringSub C (f i) (g i)) =
        fun j => ringSub C (tailFin f j) (tailFin g j) := rfl
    rw [hTail, finSum_sub C (tailFin f) (tailFin g)]
    unfold ringSub Aurora.Prelude.CommRingModel.ringSub
    rw [neg_add_distrib, C.add_four_interchange]
    rfl

theorem finSum_swap {R : Type u} (C : CommRingModel R) :
    {m n : Nat} → (f : Fin m → Fin n → R) →
      finSum C (fun i => finSum C (fun j => f i j)) =
        finSum C (fun j => finSum C (fun i => f i j))
  | 0, n, _ => by
    change C.zero = finSum C (fun _ : Fin n => C.zero)
    exact (finSum_zero C n).symm
  | m + 1, n, f => by
    change C.add (finSum C (fun j => f ⟨0, Nat.zero_lt_succ m⟩ j))
        (finSum C (fun i' : Fin m => finSum C (fun j => f ⟨i'.val + 1, Nat.succ_lt_succ i'.isLt⟩ j))) =
      finSum C (fun j => C.add (f ⟨0, Nat.zero_lt_succ m⟩ j)
        (finSum C (fun i' : Fin m => f ⟨i'.val + 1, Nat.succ_lt_succ i'.isLt⟩ j)))
    rw [finSum_swap C (fun (i' : Fin m) (j : Fin n) =>
      f ⟨i'.val + 1, Nat.succ_lt_succ i'.isLt⟩ j)]
    exact (finSum_add C (fun j => f ⟨0, Nat.zero_lt_succ m⟩ j)
      (fun j => finSum C (fun i' : Fin m => f ⟨i'.val + 1, Nat.succ_lt_succ i'.isLt⟩ j))).symm

theorem finSum_delta {R : Type u} (C : CommRingModel R) :
    {n : Nat} → (k : Fin n) → (f : Fin n → R) →
      finSum C (fun j : Fin n => if j = k then f j else C.zero) = f k
  | 0, k, _ => Fin.elim0 k
  | n + 1, ⟨0, _⟩, f => by
    unfold finSum headFin tailFin
    have hRest : (fun j : Fin n =>
        if (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩
        then f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ else C.zero) =
      (fun _ : Fin n => C.zero) := by
      funext j
      have hne : (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (n + 1)) ≠ ⟨0, Nat.zero_lt_succ n⟩ := by
        intro h
        have hv : j.val + 1 = 0 := congrArg Fin.val h
        omega
      simp only [hne, ↓reduceIte]
    rw [hRest, finSum_zero C n]
    simp only [↓reduceIte, C.add_zero]
  | n + 1, ⟨k + 1, hk⟩, f => by
    unfold finSum headFin tailFin
    have h0ne : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ ⟨k + 1, hk⟩ := by
      intro h
      have hv : 0 = k + 1 := congrArg Fin.val h
      omega
    simp only [h0ne, ↓reduceIte, C.zero_add]
    have hRest : (fun j : Fin n =>
        if (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (n + 1)) = ⟨k + 1, hk⟩
        then f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ else C.zero) =
      (fun j : Fin n =>
        if j = ⟨k, Nat.lt_of_succ_lt_succ hk⟩
        then f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ else C.zero) := by
      funext j
      by_cases hj : j = ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      · subst hj; simp only [↓reduceIte]
      · have hj' : (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (n + 1)) ≠ ⟨k + 1, hk⟩ := by
          intro h
          apply hj
          exact Fin.ext (Nat.succ.inj (congrArg Fin.val h))
        simp only [hj, hj', ↓reduceIte]
    rw [hRest]
    exact finSum_delta C ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      (fun j : Fin n => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)

/-- Structural maximum over `Fin n → Nat` (`0` for `n = 0`). -/
@[expose] def finMaxNat : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => Nat.max (headFin f) (finMaxNat (tailFin f))

theorem finMaxNat_le_iff {B : Nat} :
    {n : Nat} → (f : Fin n → Nat) → (finMaxNat f ≤ B ↔ ∀ i : Fin n, f i ≤ B)
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => Nat.zero_le B⟩
  | n + 1, f => by
    unfold finMaxNat
    rw [Nat.max_le, finMaxNat_le_iff (tailFin f)]
    constructor
    · intro ⟨h0, htl⟩ ⟨i, hi⟩
      cases i with
      | zero => exact h0
      | succ i' => exact htl ⟨i', Nat.lt_of_succ_lt_succ hi⟩
    · intro hall
      exact ⟨hall ⟨0, Nat.zero_lt_succ n⟩,
        fun j => hall ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩⟩

theorem le_finMaxNat {n : Nat} (f : Fin n → Nat) (i : Fin n) : f i ≤ finMaxNat f :=
  (finMaxNat_le_iff f).mp (Nat.le_refl _) i

/-- Structural sum over `Fin n → Nat`. -/
@[expose] def finSumNat : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => headFin f + finSumNat (tailFin f)

theorem finSumNat_le_mul_bound {B : Nat} :
    {n : Nat} → (f : Fin n → Nat) → (∀ i : Fin n, f i ≤ B) → finSumNat f ≤ n * B
  | 0, _, _ => by simp only [finSumNat, Nat.zero_mul, Nat.le_refl]
  | n + 1, f, h => by
    unfold finSumNat headFin tailFin
    have h0 : f ⟨0, Nat.zero_lt_succ n⟩ ≤ B := h ⟨0, Nat.zero_lt_succ n⟩
    have htl : finSumNat (fun j : Fin n => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) ≤ n * B :=
      finSumNat_le_mul_bound (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
        (fun j => h ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
    rw [Nat.succ_mul, Nat.add_comm (n * B) B]
    exact Nat.add_le_add h0 htl

private theorem finSumInt_natAbs_le :
    {n : Nat} → (f : Fin n → Int) → (finSum intRingModel f).natAbs ≤ finSumNat (fun i => (f i).natAbs)
  | 0, _ => by simp only [finSum, intRingModel, finSumNat, Int.natAbs_zero, Nat.le_refl]
  | n + 1, f => by
    change (f ⟨0, Nat.zero_lt_succ n⟩ + finSum intRingModel (tailFin f)).natAbs ≤
      (f ⟨0, Nat.zero_lt_succ n⟩).natAbs + finSumNat (fun j => (tailFin f j).natAbs)
    have h1 := Int.natAbs_add_le (f ⟨0, Nat.zero_lt_succ n⟩) (finSum intRingModel (tailFin f))
    have h2 := finSumInt_natAbs_le (tailFin f)
    omega

private theorem exists_ne_of_fun_ne {α : Type} [DecidableEq α] :
    {n : Nat} → {f g : Fin n → α} → f ≠ g → ∃ i : Fin n, f i ≠ g i
  | 0, f, g, hne => by
    exfalso
    apply hne
    funext i
    exact Fin.elim0 i
  | n + 1, f, g, hne => by
    if h0 : headFin f = headFin g then
      have htlNe : tailFin f ≠ tailFin g := by
        intro htl
        apply hne
        rw [← consFin_eta f, ← consFin_eta g, h0, htl]
      obtain ⟨j, hj⟩ := exists_ne_of_fun_ne htlNe
      exact ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, hj⟩
    else
      exact ⟨⟨0, Nat.zero_lt_succ n⟩, h0⟩

/-! ## 1. Rank-`κ ≥ 2` `Module-SIS`, `[LS18]` Gaussian-Norm Invertibility, & Norm-Graded Folding -/

/-- Element of the negacyclic polynomial ring $\mathbb{Z}[X]/(X^d + 1)$ stored as `Fin d → Int`. -/
@[expose] def NegacyclicElem (d : Nat) : Type := Fin d → Int

/-- $\ell_\infty$ coefficient norm $\|a\|_\infty = \max_{i < d} |a_i|$. -/
@[expose] def infNorm {d : Nat} (a : NegacyclicElem d) : Nat :=
  finMaxNat (fun i => (a i).natAbs)

/-- Squared $\ell_2$ Euclidean norm $\|a\|_2^2 = \sum_{i < d} a_i^2$. -/
@[expose] def sqNorm {d : Nat} (a : NegacyclicElem d) : Nat :=
  finSumNat (fun i => (a i).natAbs * (a i).natAbs)

/-- Zero element of $\mathbb{Z}[X]/(X^d + 1)$. -/
@[expose] def negacyclicZero (d : Nat) : NegacyclicElem d := fun _ => 0

/-- Coefficient-wise addition in $\mathbb{Z}[X]/(X^d + 1)$. -/
@[expose] def negacyclicAdd {d : Nat} (a b : NegacyclicElem d) : NegacyclicElem d :=
  fun i => a i + b i

/-- Coefficient-wise subtraction in $\mathbb{Z}[X]/(X^d + 1)$. -/
@[expose] def negacyclicSub {d : Nat} (a b : NegacyclicElem d) : NegacyclicElem d :=
  fun i => a i - b i

/-- Integer scalar multiplication in $\mathbb{Z}[X]/(X^d + 1)$. -/
@[expose] def negacyclicScale {d : Nat} (c : Int) (a : NegacyclicElem d) : NegacyclicElem d :=
  fun i => c * a i

/-- Exact negacyclic convolution $(a \cdot b) \bmod (X^d + 1)$:
coefficient $k$ sums $+a_i b_{k-i}$ for $i \le k$ and $-a_i b_{d+k-i}$ for $i > k$. -/
@[expose] def negacyclicMul {d : Nat} (a b : NegacyclicElem d) : NegacyclicElem d :=
  fun k =>
    finSum intRingModel (fun i : Fin d =>
      if h : i.val ≤ k.val then
        a i * b ⟨k.val - i.val, by omega⟩
      else
        -(a i * b ⟨d + k.val - i.val, by omega⟩))

theorem negacyclicAdd_infNorm_le {d : Nat} (a b : NegacyclicElem d) :
    infNorm (negacyclicAdd a b) ≤ infNorm a + infNorm b := by
  unfold infNorm negacyclicAdd
  rw [finMaxNat_le_iff]
  intro i
  have ha : (a i).natAbs ≤ finMaxNat (fun j => (a j).natAbs) := le_finMaxNat (fun j => (a j).natAbs) i
  have hb : (b i).natAbs ≤ finMaxNat (fun j => (b j).natAbs) := le_finMaxNat (fun j => (b j).natAbs) i
  have hab := Int.natAbs_add_le (a i) (b i)
  omega

theorem negacyclicSub_infNorm_le {d : Nat} (a b : NegacyclicElem d) :
    infNorm (negacyclicSub a b) ≤ infNorm a + infNorm b := by
  unfold infNorm negacyclicSub
  rw [finMaxNat_le_iff]
  intro i
  have ha : (a i).natAbs ≤ finMaxNat (fun j => (a j).natAbs) := le_finMaxNat (fun j => (a j).natAbs) i
  have hb : (b i).natAbs ≤ finMaxNat (fun j => (b j).natAbs) := le_finMaxNat (fun j => (b j).natAbs) i
  have hsub : (a i - b i).natAbs ≤ (a i).natAbs + (b i).natAbs := by
    have h1 := Int.natAbs_add_le (a i) (-b i)
    rw [Int.natAbs_neg] at h1
    exact h1
  omega

theorem negacyclicMul_infNorm_le {d : Nat} (a b : NegacyclicElem d) :
    infNorm (negacyclicMul a b) ≤ d * (infNorm a * infNorm b) := by
  unfold infNorm negacyclicMul
  rw [finMaxNat_le_iff]
  intro k
  refine Nat.le_trans (finSumInt_natAbs_le _) ?_
  refine finSumNat_le_mul_bound _ ?_
  intro i
  by_cases h : i.val ≤ k.val
  · simp only [h, ↓reduceDIte, Int.natAbs_mul]
    have ha : (a i).natAbs ≤ finMaxNat (fun j => (a j).natAbs) := le_finMaxNat (fun j => (a j).natAbs) i
    have hb : (b ⟨k.val - i.val, by omega⟩).natAbs ≤ finMaxNat (fun j => (b j).natAbs) :=
      le_finMaxNat (fun j => (b j).natAbs) ⟨k.val - i.val, by omega⟩
    exact Nat.mul_le_mul ha hb
  · simp only [h, ↓reduceDIte, Int.natAbs_neg, Int.natAbs_mul]
    have ha : (a i).natAbs ≤ finMaxNat (fun j => (a j).natAbs) := le_finMaxNat (fun j => (a j).natAbs) i
    have hb : (b ⟨d + k.val - i.val, by omega⟩).natAbs ≤ finMaxNat (fun j => (b j).natAbs) :=
      le_finMaxNat (fun j => (b j).natAbs) ⟨d + k.val - i.val, by omega⟩
    exact Nat.mul_le_mul ha hb

theorem negacyclicMul_sub_right {d : Nat} (a u v : NegacyclicElem d) (k : Fin d) :
    negacyclicMul a (negacyclicSub u v) k = negacyclicMul a u k - negacyclicMul a v k := by
  unfold negacyclicMul negacyclicSub
  have hPoint : (fun i : Fin d =>
      if h : i.val ≤ k.val then
        a i * (u ⟨k.val - i.val, by omega⟩ - v ⟨k.val - i.val, by omega⟩)
      else
        -(a i * (u ⟨d + k.val - i.val, by omega⟩ - v ⟨d + k.val - i.val, by omega⟩))) =
    (fun i : Fin d =>
      ringSub intRingModel
        (if h : i.val ≤ k.val then a i * u ⟨k.val - i.val, by omega⟩
         else -(a i * u ⟨d + k.val - i.val, by omega⟩))
        (if h : i.val ≤ k.val then a i * v ⟨k.val - i.val, by omega⟩
         else -(a i * v ⟨d + k.val - i.val, by omega⟩))) := by
    funext i
    by_cases h : i.val ≤ k.val
    · simp only [h, ↓reduceDIte, ringSub, Aurora.Prelude.CommRingModel.ringSub, intRingModel]
      rw [Int.mul_sub]
      omega
    · simp only [h, ↓reduceDIte, ringSub, Aurora.Prelude.CommRingModel.ringSub, intRingModel]
      rw [Int.mul_sub]
      omega
  rw [hPoint, finSum_sub intRingModel]
  dsimp only [ringSub, Aurora.Prelude.CommRingModel.ringSub, intRingModel]
  omega

/-- Vector $\ell_\infty$ norm over a module vector `Fin n → NegacyclicElem d`. -/
@[expose] def vecInfNorm {n d : Nat} (w : Fin n → NegacyclicElem d) : Nat :=
  finMaxNat (fun j => infNorm (w j))

/-- Vector addition of module vectors over $\mathbb{Z}[X]/(X^d + 1)$. -/
@[expose] def vecAdd {n d : Nat} (u v : Fin n → NegacyclicElem d) : Fin n → NegacyclicElem d :=
  fun j => negacyclicAdd (u j) (v j)

/-- Vector subtraction of module vectors over $\mathbb{Z}[X]/(X^d + 1)$. -/
@[expose] def vecSub {n d : Nat} (u v : Fin n → NegacyclicElem d) : Fin n → NegacyclicElem d :=
  fun j => negacyclicSub (u j) (v j)

/-- Left ring-scalar multiplication on a module vector `c · w`. -/
@[expose] def vecRingScale {n d : Nat} (c : NegacyclicElem d) (w : Fin n → NegacyclicElem d) :
    Fin n → NegacyclicElem d :=
  fun j => negacyclicMul c (w j)

/-- Centered modular reduction into $(-q/2, q/2]$ (identity when `q = 0`). -/
@[expose] def centerMod (q : Nat) (z : Int) : Int :=
  if q == 0 then z
  else
    let r := z % (q : Int)
    if 2 * r > (q : Int) then r - (q : Int) else r

theorem centerMod_dvd_diff (q : Nat) (z : Int) : (q : Int) ∣ (z - centerMod q z) := by
  unfold centerMod
  by_cases hq : q == 0
  · simp only [hq, ↓reduceIte, Int.sub_self]
    exact ⟨0, (Int.mul_zero _).symm⟩
  · simp only [hq, Bool.false_eq_true, ↓reduceIte]
    have hDiv : (q : Int) * (z / (q : Int)) + z % (q : Int) = z := by
      rw [Int.mul_comm]
      exact Int.ediv_mul_add_emod z (q : Int)
    by_cases hgt : 2 * (z % (q : Int)) > (q : Int)
    · simp only [hgt, ↓reduceIte]
      refine ⟨z / (q : Int) + 1, ?_⟩
      rw [Int.mul_add, Int.mul_one]
      omega
    · simp only [hgt, ↓reduceIte]
      exact ⟨z / (q : Int), by omega⟩

theorem dvd_sub_of_centerMod_eq {q : Nat} {x y : Int} (h : centerMod q x = centerMod q y) :
    (q : Int) ∣ (x - y) := by
  obtain ⟨kx, hkx⟩ := centerMod_dvd_diff q x
  obtain ⟨ky, hky⟩ := centerMod_dvd_diff q y
  refine ⟨kx - ky, ?_⟩
  rw [Int.mul_sub]
  omega

/-- Rank-$\kappa \times n$ `Module-SIS` commitment matrix over $\mathbb{Z}[X]/(X^d + 1)$. -/
structure ModuleSisMatrix (κ n d : Nat) where
  entry : Fin κ → Fin n → NegacyclicElem d

/-- Unreduced `Module-SIS` matrix-vector product `A · w` over $\mathbb{Z}[X]/(X^d + 1)$. -/
@[expose] def rawSis {κ n d : Nat} (A : ModuleSisMatrix κ n d) (w : Fin n → NegacyclicElem d) :
    Fin κ → NegacyclicElem d :=
  fun row coeff => finSum intRingModel (fun col : Fin n => negacyclicMul (A.entry row col) (w col) coeff)

/-- Centered mod-`q` `Module-SIS` commitment `commitSis q A w`. -/
@[expose] def commitSis (q : Nat) {κ n d : Nat} (A : ModuleSisMatrix κ n d)
    (w : Fin n → NegacyclicElem d) : Fin κ → NegacyclicElem d :=
  fun row coeff => centerMod q (rawSis A w row coeff)

theorem rawSis_vecSub {κ n d : Nat} (A : ModuleSisMatrix κ n d)
    (w₁ w₂ : Fin n → NegacyclicElem d) (row : Fin κ) (coeff : Fin d) :
    rawSis A (vecSub w₁ w₂) row coeff = rawSis A w₁ row coeff - rawSis A w₂ row coeff := by
  unfold rawSis vecSub
  have hPt : (fun col : Fin n => negacyclicMul (A.entry row col) (negacyclicSub (w₁ col) (w₂ col)) coeff) =
      (fun col : Fin n => ringSub intRingModel
        (negacyclicMul (A.entry row col) (w₁ col) coeff)
        (negacyclicMul (A.entry row col) (w₂ col) coeff)) := by
    funext col
    rw [negacyclicMul_sub_right]
    dsimp only [ringSub, Aurora.Prelude.CommRingModel.ringSub, intRingModel]
    omega
  rw [hPt, finSum_sub intRingModel]
  dsimp only [ringSub, Aurora.Prelude.CommRingModel.ringSub, intRingModel]
  omega

/-- Rank safety predicate `ModuleRankSafe κ := 2 ≤ κ`, forbidding rank-1 Ring-SIS smooth-conductor
filtration attacks. -/
@[expose] def ModuleRankSafe (κ : Nat) : Prop := 2 ≤ κ

/-- Closed non-schematic witness inhabiting `ModuleRankSafe`. -/
theorem moduleRankSafe_witness : ModuleRankSafe 2 := Nat.le_refl 2

/-- Gaussian norm squared `y₀² + y₁²` in $\mathbb{Z}[i]$ (`[LS18]` invertibility carrier). -/
@[expose] def gaussianNormSq (y0 y1 : Int) : Int := y0 * y0 + y1 * y1

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -x := by omega
    have hmul := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul

/-- **`[LS18]` / `PikkuFold` Gaussian-Norm Invertibility Mod Prime (`gaussian_norm_unit_mod_prime`):**
If `p > 0`, `p ∣ (r² + 1)`, `p` divides either `y₀ + r·y₁` or `y₀ - r·y₁`, and
`y₀² + y₁² < p`, then `y₀ = 0 ∧ y₁ = 0` (`0` Mathlib, `0 Classical.choice`). -/
theorem gaussian_norm_unit_mod_prime (p : Nat) (hp : 0 < p) (r y0 y1 : Int)
    (hr : (p : Int) ∣ (r * r + 1))
    (hdiv : (p : Int) ∣ (y0 + r * y1) ∨ (p : Int) ∣ (y0 - r * y1))
    (hnorm : gaussianNormSq y0 y1 < (p : Int)) :
    y0 = 0 ∧ y1 = 0 := by
  have hProdDvd : (p : Int) ∣ ((y0 + r * y1) * (y0 - r * y1)) := by
    cases hdiv with
    | inl h1 =>
      obtain ⟨k, hk⟩ := h1
      exact ⟨k * (y0 - r * y1), by rw [hk, Int.mul_assoc]⟩
    | inr h2 =>
      obtain ⟨k, hk⟩ := h2
      exact ⟨(y0 + r * y1) * k, by rw [hk, ← Int.mul_assoc, Int.mul_comm (y0 + r * y1) (p : Int), Int.mul_assoc]⟩
  have hQuadId :
      (y0 + r * y1) * (y0 - r * y1) + (r * r + 1) * (y1 * y1) = gaussianNormSq y0 y1 := by
    unfold gaussianNormSq
    have h1 : (y0 + r * y1) * (y0 - r * y1) = y0 * y0 - (r * r) * (y1 * y1) := by
      rw [Int.add_mul, Int.mul_sub, Int.mul_sub]
      have hCross : r * y1 * y0 = y0 * (r * y1) := Int.mul_comm (r * y1) y0
      have hSq : r * y1 * (r * y1) = (r * r) * (y1 * y1) := by
        rw [Int.mul_assoc, ← Int.mul_assoc y1 r y1, Int.mul_comm y1 r, Int.mul_assoc r y1 y1, ← Int.mul_assoc]
      omega
    have h2 : (r * r + 1) * (y1 * y1) = (r * r) * (y1 * y1) + y1 * y1 := by
      rw [Int.add_mul, Int.one_mul]
    omega
  have hNormDvd : (p : Int) ∣ gaussianNormSq y0 y1 := by
    obtain ⟨k1, hk1⟩ := hProdDvd
    obtain ⟨k2, hk2⟩ := hr
    refine ⟨k1 + k2 * (y1 * y1), ?_⟩
    rw [Int.mul_add, ← hk1, ← Int.mul_assoc, ← hk2]
    exact hQuadId.symm
  have hSq0 : 0 ≤ y0 * y0 := int_sq_nonneg y0
  have hSq1 : 0 ≤ y1 * y1 := int_sq_nonneg y1
  have hNormNonneg : 0 ≤ gaussianNormSq y0 y1 := by
    unfold gaussianNormSq; omega
  obtain ⟨k, hk⟩ := hNormDvd
  have hkZero : k = 0 := by
    by_cases hkz : k = 0
    · exact hkz
    · by_cases hkpos : 1 ≤ k
      · have hge : (p : Int) * 1 ≤ (p : Int) * k :=
          Int.mul_le_mul_of_nonneg_left hkpos (by omega)
        omega
      · have hkneg : k ≤ -1 := by omega
        have hle : (p : Int) * k ≤ (p : Int) * (-1) :=
          Int.mul_le_mul_of_nonneg_left hkneg (by omega)
        omega
  have hNormZero : y0 * y0 + y1 * y1 = 0 := by
    unfold gaussianNormSq at hk
    rw [hkZero, Int.mul_zero] at hk
    exact hk
  have hy0Sq : y0 * y0 = 0 := by omega
  have hy1Sq : y1 * y1 = 0 := by omega
  exact ⟨(Int.mul_eq_zero.mp hy0Sq).elim id id, (Int.mul_eq_zero.mp hy1Sq).elim id id⟩

/-- Concrete `Q_6^*` prime `(229, 107)` instantiation of `[LS18]` invertibility for `|y₀|, |y₁| ≤ 8`. -/
theorem gaussian_norm_unit_q6_star (y0 y1 : Int)
    (hdiv : (229 : Int) ∣ (y0 + 107 * y1) ∨ (229 : Int) ∣ (y0 - 107 * y1))
    (hy0 : y0.natAbs ≤ 8) (hy1 : y1.natAbs ≤ 8) :
    y0 = 0 ∧ y1 = 0 := by
  have hr : (229 : Int) ∣ (107 * 107 + 1) := ⟨50, by decide⟩
  have hSq0 : y0 * y0 ≤ 64 := by
    have hAbs : (y0 * y0).natAbs = y0.natAbs * y0.natAbs := Int.natAbs_mul y0 y0
    have hLe : y0.natAbs * y0.natAbs ≤ 64 := Nat.mul_le_mul hy0 hy0
    have hNonneg : 0 ≤ y0 * y0 := int_sq_nonneg y0
    omega
  have hSq1 : y1 * y1 ≤ 64 := by
    have hAbs : (y1 * y1).natAbs = y1.natAbs * y1.natAbs := Int.natAbs_mul y1 y1
    have hLe : y1.natAbs * y1.natAbs ≤ 64 := Nat.mul_le_mul hy1 hy1
    have hNonneg : 0 ≤ y1 * y1 := int_sq_nonneg y1
    omega
  exact gaussian_norm_unit_mod_prime 229 (by decide) 107 y0 y1 hr hdiv (by unfold gaussianNormSq; omega)

/-- Iterative `K`-term linear witness fold $w_0 + \sum_{j=0}^{m-1} c_j \cdot w_j$. -/
@[expose] def foldWitnessVec {n d : Nat} (w0 : Fin n → NegacyclicElem d) :
    (m : Nat) → (Fin m → NegacyclicElem d) → (Fin m → (Fin n → NegacyclicElem d)) →
    (Fin n → NegacyclicElem d)
  | 0, _, _ => w0
  | m + 1, cs, ws =>
    vecAdd (foldWitnessVec w0 m (tailFin cs) (tailFin ws))
           (vecRingScale (headFin cs) (headFin ws))

private theorem vecAdd_infNorm_le {n d : Nat} (u v : Fin n → NegacyclicElem d) :
    vecInfNorm (vecAdd u v) ≤ vecInfNorm u + vecInfNorm v := by
  unfold vecInfNorm vecAdd
  rw [finMaxNat_le_iff]
  intro j
  have hu : infNorm (u j) ≤ finMaxNat (fun i => infNorm (u i)) := le_finMaxNat (fun i => infNorm (u i)) j
  have hv : infNorm (v j) ≤ finMaxNat (fun i => infNorm (v i)) := le_finMaxNat (fun i => infNorm (v i)) j
  have hsum := negacyclicAdd_infNorm_le (u j) (v j)
  omega

private theorem vecSub_infNorm_le {n d : Nat} (u v : Fin n → NegacyclicElem d) :
    vecInfNorm (vecSub u v) ≤ vecInfNorm u + vecInfNorm v := by
  unfold vecInfNorm vecSub
  rw [finMaxNat_le_iff]
  intro j
  have hu : infNorm (u j) ≤ finMaxNat (fun i => infNorm (u i)) := le_finMaxNat (fun i => infNorm (u i)) j
  have hv : infNorm (v j) ≤ finMaxNat (fun i => infNorm (v i)) := le_finMaxNat (fun i => infNorm (v i)) j
  have hsub := negacyclicSub_infNorm_le (u j) (v j)
  omega

private theorem foldWitnessVec_bound_aux {n d B_in B_op : Nat}
    (w0 : Fin n → NegacyclicElem d) (hw0 : vecInfNorm w0 ≤ B_in) :
    (m : Nat) →
    (cs : Fin m → NegacyclicElem d) →
    (ws : Fin m → (Fin n → NegacyclicElem d)) →
    (hws : ∀ j : Fin m, vecInfNorm (ws j) ≤ B_in) →
    (hop : ∀ (j : Fin m) (i : Fin n), infNorm (negacyclicMul (cs j) (ws j i)) ≤ B_op * infNorm (ws j i)) →
    vecInfNorm (foldWitnessVec w0 m cs ws) ≤ B_in + m * (B_op * B_in)
  | 0, _, _, _, _ => by
    unfold foldWitnessVec
    omega
  | m + 1, cs, ws, hws, hop => by
    unfold foldWitnessVec
    have hTail := foldWitnessVec_bound_aux w0 hw0 m (tailFin cs) (tailFin ws)
      (fun j => hws ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
      (fun j i => hop ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ i)
    have hHead : vecInfNorm (vecRingScale (headFin cs) (headFin ws)) ≤ B_op * B_in := by
      unfold vecInfNorm vecRingScale headFin
      rw [finMaxNat_le_iff]
      intro i
      have h1 := hop ⟨0, Nat.zero_lt_succ m⟩ i
      have h2 : infNorm (ws ⟨0, Nat.zero_lt_succ m⟩ i) ≤ vecInfNorm (ws ⟨0, Nat.zero_lt_succ m⟩) :=
        le_finMaxNat (fun l => infNorm (ws ⟨0, Nat.zero_lt_succ m⟩ l)) i
      have h3 := hws ⟨0, Nat.zero_lt_succ m⟩
      exact Nat.le_trans h1 (Nat.mul_le_mul_left B_op (Nat.le_trans h2 h3))
    have hSum := vecAdd_infNorm_le (foldWitnessVec w0 m (tailFin cs) (tailFin ws))
      (vecRingScale (headFin cs) (headFin ws))
    have hStep : (m + 1) * (B_op * B_in) = m * (B_op * B_in) + B_op * B_in := Nat.succ_mul m (B_op * B_in)
    omega

/-- **Norm-Graded `K`-Fold Bound (`normGraded_k_fold_bound`):**
Across `K ≥ 1` linear folds $w_{\text{acc}} = w_0 + \sum_{j=1}^{K-1} c_j \cdot w_j$ with input norm
`≤ B_in` and challenge-operator expansion `≤ B_op`, the accumulated witness satisfies
`‖w_acc‖_∞ ≤ B_in + (K - 1) * B_op * B_in`. -/
theorem normGraded_k_fold_bound {n d K B_in B_op : Nat}
    (w0 : Fin n → NegacyclicElem d)
    (cs : Fin (K - 1) → NegacyclicElem d)
    (ws : Fin (K - 1) → (Fin n → NegacyclicElem d))
    (hw0 : vecInfNorm w0 ≤ B_in)
    (hws : ∀ j : Fin (K - 1), vecInfNorm (ws j) ≤ B_in)
    (hop : ∀ (j : Fin (K - 1)) (i : Fin n),
      infNorm (negacyclicMul (cs j) (ws j i)) ≤ B_op * infNorm (ws j i)) :
    vecInfNorm (foldWitnessVec w0 (K - 1) cs ws) ≤ B_in + (K - 1) * (B_op * B_in) :=
  foldWitnessVec_bound_aux w0 hw0 (K - 1) cs ws hws hop

/-- Non-trivial short mod-`q` `Module-SIS` kernel solution predicate:
rank `κ ≥ 2`, norm `≤ B`, genuinely **nonzero mod `q`**, and `A · Δw ≡ 0 (mod q)`. -/
@[expose] def IsModuleSisKernelSol (q : Nat) {κ n d : Nat}
    (A : ModuleSisMatrix κ n d) (B : Nat) (Δw : Fin n → NegacyclicElem d) : Prop :=
  ModuleRankSafe κ ∧
  vecInfNorm Δw ≤ B ∧
  (∃ j : Fin n, ∃ t : Fin d, ¬ ((q : Int) ∣ Δw j t)) ∧
  (∀ row : Fin κ, ∀ t : Fin d, (q : Int) ∣ rawSis A Δw row t)

/-- Closed non-schematic witness inhabiting `IsModuleSisKernelSol` at `κ = 2, n = 2, d = 1, q = 17`. -/
theorem isModuleSisKernelSol_witness :
    IsModuleSisKernelSol 17
      ({ entry := fun (row : Fin 2) (col : Fin 2) (_ : Fin 1) =>
           if col.val = 0 then (row.val + 1 : Int) else -((row.val + 1 : Int)) } : ModuleSisMatrix 2 2 1)
      1 (fun _ _ => 1) := by
  refine ⟨moduleRankSafe_witness, ?_, ?_, ?_⟩
  · decide
  · refine ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ?_⟩
    intro ⟨k, hk⟩
    dsimp only at hk
    omega
  · intro row t
    have ht : t = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst ht
    have hrow : row = ⟨0, by decide⟩ ∨ row = ⟨1, by decide⟩ := by
      rcases row with ⟨r, hr⟩
      have : r = 0 ∨ r = 1 := by omega
      rcases this with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hrow with rfl | rfl <;> exact ⟨0, by decide⟩

/-- **Two-Transcript `Module-SIS` Extraction / Collision Theorem (`two_transcript_moduleSis_extract_or_collision`):**
When `2 * B_acc < q` and `ModuleRankSafe κ`, any two distinct short openings `w₁ ≠ w₂`
(`‖wᵢ‖_∞ ≤ B_acc`) of the same centered mod-`q` commitment yield a genuinely **nonzero-mod-`q`**
short `Module-SIS` kernel solution `Δw = w₁ - w₂` with `‖Δw‖_∞ ≤ 2 * B_acc < q`. -/
theorem two_transcript_moduleSis_extract_or_collision
    {q κ n d B_acc : Nat}
    (A : ModuleSisMatrix κ n d)
    (hRank : ModuleRankSafe κ)
    (hBound : 2 * B_acc < q)
    (w₁ w₂ : Fin n → NegacyclicElem d)
    (hShort1 : vecInfNorm w₁ ≤ B_acc)
    (hShort2 : vecInfNorm w₂ ≤ B_acc)
    (hDiff : w₁ ≠ w₂)
    (hColl : commitSis q A w₁ = commitSis q A w₂) :
    IsModuleSisKernelSol q A (2 * B_acc) (vecSub w₁ w₂) := by
  have hNorm : vecInfNorm (vecSub w₁ w₂) ≤ 2 * B_acc := by
    have hSub := vecSub_infNorm_le w₁ w₂
    omega
  have hNonZeroModQ : ∃ j : Fin n, ∃ t : Fin d, ¬ ((q : Int) ∣ vecSub w₁ w₂ j t) := by
    have hPairNe : (fun (p : Fin n) => w₁ p) ≠ (fun (p : Fin n) => w₂ p) := hDiff
    -- Constructively locate a differing coordinate `(j, t)` using decidable equality on `Int`.
    have hEx : ∃ j : Fin n, w₁ j ≠ w₂ j := by
      -- Induct on `n` via `Decidable` coordinate scan:
      let rec findJ : {m : Nat} → (u v : Fin m → NegacyclicElem d) → u ≠ v → ∃ j : Fin m, u j ≠ v j
        | 0, u, v, h => by exfalso; apply h; funext j; exact Fin.elim0 j
        | m + 1, u, v, h => by
          by_cases h0 : headFin u = headFin v
          · have htl : tailFin u ≠ tailFin v := by
              intro hEq
              apply h
              rw [← consFin_eta u, ← consFin_eta v, h0, hEq]
            obtain ⟨j, hj⟩ := findJ (tailFin u) (tailFin v) htl
            exact ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, hj⟩
          · exact ⟨⟨0, Nat.zero_lt_succ m⟩, h0⟩
      exact findJ w₁ w₂ hPairNe
    obtain ⟨j, hj⟩ := hEx
    obtain ⟨t, ht⟩ := exists_ne_of_fun_ne hj
    refine ⟨j, t, ?_⟩
    intro ⟨k, hk⟩
    have hDeltaAbs : (vecSub w₁ w₂ j t).natAbs ≤ 2 * B_acc := by
      have h1 : (vecSub w₁ w₂ j t).natAbs ≤ infNorm (vecSub w₁ w₂ j) :=
        le_finMaxNat (fun l => (vecSub w₁ w₂ j l).natAbs) t
      have h2 : infNorm (vecSub w₁ w₂ j) ≤ vecInfNorm (vecSub w₁ w₂) :=
        le_finMaxNat (fun l => infNorm (vecSub w₁ w₂ l)) j
      omega
    have hMulAbs : (vecSub w₁ w₂ j t).natAbs = q * k.natAbs := by
      rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
    cases hkAbs : k.natAbs with
    | zero =>
      have hz : (vecSub w₁ w₂ j t).natAbs = 0 := by rw [hMulAbs, hkAbs, Nat.mul_zero]
      have hEq0 : w₁ j t - w₂ j t = 0 := Int.natAbs_eq_zero.mp hz
      exact ht (by omega)
    | succ k' =>
      have hGe : q ≤ (vecSub w₁ w₂ j t).natAbs := by
        rw [hMulAbs, hkAbs, Nat.mul_succ]
        omega
      omega
  have hKernel : ∀ row : Fin κ, ∀ t : Fin d, (q : Int) ∣ rawSis A (vecSub w₁ w₂) row t := by
    intro row t
    rw [rawSis_vecSub]
    have hRowEq : commitSis q A w₁ row t = commitSis q A w₂ row t :=
      congrFun (congrFun hColl row) t
    exact dvd_sub_of_centerMod_eq hRowEq
  exact ⟨hRank, hNorm, hNonZeroModQ, hKernel⟩

/- Multiplication by two ring elements commutes as an action on coefficients.
   Expanding signed shifts avoids any assumption of scalar linearity for A. -/
private def shiftIndex {d : Nat} (k i : Fin d) : Fin d :=
  if h : i.val ≤ k.val then ⟨k.val - i.val, Nat.sub_lt_of_lt k.isLt⟩
  else ⟨d + k.val - i.val, Nat.sub_lt_right_of_lt_add
    (Nat.le_trans (Nat.le_of_lt i.isLt) (Nat.le_add_right _ _))
    (Nat.add_lt_add_left (Nat.lt_of_not_ge h) _)⟩

private def shiftFactor {d : Nat} (a : NegacyclicElem d) (k i : Fin d) : Int :=
  if i.val ≤ k.val then a i else -(a i)

private theorem asShiftSum {d : Nat} (a v : NegacyclicElem d) (k : Fin d) :
    negacyclicMul a v k =
      finSum intRingModel (fun i => shiftFactor a k i * v (shiftIndex k i)) := by
  unfold negacyclicMul
  apply congrArg (finSum intRingModel)
  funext i
  by_cases h : i.val ≤ k.val <;> simp only [shiftIndex, shiftFactor, h, ↓reduceDIte,
    ↓reduceIte, Int.neg_mul]

private theorem shiftComm {d : Nat} (a b v : NegacyclicElem d) (k i j : Fin d) :
    shiftFactor a k i * (shiftFactor b (shiftIndex k i) j *
      v (shiftIndex (shiftIndex k i) j)) =
    shiftFactor b k j * (shiftFactor a (shiftIndex k j) i *
      v (shiftIndex (shiftIndex k j) i)) := by
  have val (l r : Fin d) : (shiftIndex l r).val =
      if r.val ≤ l.val then l.val - r.val else d + l.val - r.val := by
    unfold shiftIndex
    split <;> rfl
  have idx : shiftIndex (shiftIndex k i) j = shiftIndex (shiftIndex k j) i := by
    apply Fin.ext
    simp only [val]
    split <;> split <;> split <;> split <;> omega
  rw [idx, ← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (shiftFactor b k j)]
  apply congrArg (· * v (shiftIndex (shiftIndex k j) i))
  simp only [shiftFactor, val]
  split <;> split <;> split <;> split <;>
    simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg] <;> first | rfl | omega

private theorem mulIntSum (c : Int) {n : Nat} (v : Fin n → Int) :
    c * finSum intRingModel v = finSum intRingModel (fun j => c * v j) :=
  mul_finSum intRingModel c v

theorem negacyclicMul_left_comm {d : Nat} (a b v : NegacyclicElem d) :
    negacyclicMul a (negacyclicMul b v) = negacyclicMul b (negacyclicMul a v) := by
  funext k
  simp only [asShiftSum, mulIntSum]
  rw [finSum_swap intRingModel]
  exact congrArg (finSum intRingModel) (funext fun j =>
    congrArg (finSum intRingModel) (funext fun i => shiftComm a b v k i j))

theorem rawSis_vecRingScale {κ n d : Nat} (A : ModuleSisMatrix κ n d)
    (ρ : NegacyclicElem d) (w : Fin n → NegacyclicElem d) :
    rawSis A (vecRingScale ρ w) = vecRingScale ρ (rawSis A w) := by
  funext row k
  unfold vecRingScale
  rw [asShiftSum ρ (rawSis A w row) k]
  unfold rawSis
  simp only [negacyclicMul_left_comm (A.entry row _) ρ, mulIntSum]
  rw [finSum_swap intRingModel (fun i j =>
    shiftFactor ρ k i * negacyclicMul (A.entry row j) (w j) (shiftIndex k i))]
  exact congrArg (finSum intRingModel) (funext fun j => asShiftSum ρ
    (negacyclicMul (A.entry row j) (w j)) k)

private theorem dvd_intSum (q : Int) : {n : Nat} → (v : Fin n → Int) →
    (∀ i, q ∣ v i) → q ∣ finSum intRingModel v
  | 0, _, _ => Int.dvd_zero _
  | n + 1, v, h => Int.dvd_add (h ⟨0, Nat.zero_lt_succ n⟩)
      (dvd_intSum q (tailFin v) (fun i => h i.succ))

private theorem negacyclicMul_congr_mod {d : Nat} {q : Int} (ρ u v : NegacyclicElem d)
    (h : ∀ k, q ∣ u k - v k) (k : Fin d) :
    q ∣ negacyclicMul ρ u k - negacyclicMul ρ v k := by
  rw [← negacyclicMul_sub_right, asShiftSum]
  exact dvd_intSum q _ fun i => Int.dvd_mul_of_dvd_right (h (shiftIndex k i))

/-- Scaled variant of the depth-zero binding reduction in Akita Lemma 4.3.
Only the two actual applications of the operator bound are needed. No
division by either challenge is required, even over a composite modulus. -/
theorem akita_lemma43_crossMul_extract_sound {q κ n d B_op B_w : Nat}
    (A : ModuleSisMatrix κ n d) (hRank : ModuleRankSafe κ)
    (y : Fin κ → NegacyclicElem d) (ρ₁ ρ₂ : NegacyclicElem d)
    (w₁ w₂ : Fin n → NegacyclicElem d)
    (hOpen₁ : ∀ row k, (q : Int) ∣ rawSis A w₁ row k - negacyclicMul ρ₁ (y row) k)
    (hOpen₂ : ∀ row k, (q : Int) ∣ rawSis A w₂ row k - negacyclicMul ρ₂ (y row) k)
    (hw₁ : vecInfNorm w₁ ≤ B_w) (hw₂ : vecInfNorm w₂ ≤ B_w)
    (hop₂ : vecInfNorm (vecRingScale ρ₂ w₁) ≤ B_op * vecInfNorm w₁)
    (hop₁ : vecInfNorm (vecRingScale ρ₁ w₂) ≤ B_op * vecInfNorm w₂)
    (hBound : 2 * (B_op * B_w) < q)
    (hne : vecSub (vecRingScale ρ₂ w₁) (vecRingScale ρ₁ w₂) ≠ fun _ => negacyclicZero d) :
    IsModuleSisKernelSol q A (2 * (B_op * B_w))
      (vecSub (vecRingScale ρ₂ w₁) (vecRingScale ρ₁ w₂)) := by
  apply two_transcript_moduleSis_extract_or_collision A hRank hBound _ _
    (Nat.le_trans hop₂ (Nat.mul_le_mul_left _ hw₁))
    (Nat.le_trans hop₁ (Nat.mul_le_mul_left _ hw₂))
  · intro he
    apply hne
    rw [he]
    funext j t
    exact Int.sub_self _
  · funext row k
    unfold commitSis
    rw [rawSis_vecRingScale, rawSis_vecRingScale]
    have h₁ := negacyclicMul_congr_mod ρ₂ _ _ (hOpen₁ row) k
    have h₂ := negacyclicMul_congr_mod ρ₁ _ _ (hOpen₂ row) k
    rw [negacyclicMul_left_comm ρ₂ ρ₁] at h₁
    have h := Int.dvd_sub h₁ h₂
    have cancel (a b c : Int) : a - c - (b - c) = a - b := by omega
    rw [cancel] at h
    have he := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h)
    have hq : (q == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
    unfold vecRingScale centerMod
    simp only [hq, Bool.false_eq_true, ↓reduceIte, he]

/-- Rank two over Z[X]/(X²+1), with challenges 1 and X and nonzero target. -/
theorem akita_crossMul_rank2_witness :
    let one : NegacyclicElem 2 := fun t => if t.val = 0 then 1 else 0
    let x : NegacyclicElem 2 := fun t => if t.val = 0 then 0 else 1
    let y : Fin 2 → NegacyclicElem 2 := fun r => negacyclicScale (r.val + 1 : Int) one
    let A : ModuleSisMatrix 2 2 2 := ⟨fun r j => if j.val = 0 then y r else negacyclicScale (-1) (y r)⟩
    let w₁ : Fin 2 → NegacyclicElem 2 := fun j => if j.val = 0 then one else negacyclicZero 2
    let w₂ : Fin 2 → NegacyclicElem 2 := fun j => if j.val = 0 then negacyclicAdd x one else one
    IsModuleSisKernelSol 17 A 2 (vecSub (vecRingScale x w₁) (vecRingScale one w₂)) := by
  intro one x y A w₁ w₂
  apply akita_lemma43_crossMul_extract_sound (B_op := 1) (B_w := 1)
    A moduleRankSafe_witness y one x w₁ w₂
  all_goals first | decide +revert | (intro h; exact absurd (congrFun (congrFun h 0) 0) (by decide))

/-- **Wraparound Forgery Counterexample (`moduleSis_wraparound_forgery_counterexample`):**
When the slack condition `2 * B_acc < q` is violated (`B_acc = q`, so `2 * B_acc ≥ q`),
`w₁ = (q, …)` and `w₂ = 0` are distinct openings within `B_acc` that collide mod `q` for **every**
matrix `A`, yet `Δw = w₁ - w₂ ≡ 0 (mod q)` fails to produce a non-trivial mod-`q` kernel vector. -/
theorem moduleSis_wraparound_forgery_counterexample (q : Nat) (hq : 0 < q) (κ : Nat)
    (A : ModuleSisMatrix κ 1 1) :
    let w₁ : Fin 1 → NegacyclicElem 1 := fun _ _ => (q : Int)
    let w₂ : Fin 1 → NegacyclicElem 1 := fun _ _ => 0
    vecInfNorm w₁ ≤ q ∧
    vecInfNorm w₂ ≤ q ∧
    w₁ ≠ w₂ ∧
    commitSis q A w₁ = commitSis q A w₂ ∧
    ¬ IsModuleSisKernelSol q A (2 * q) (vecSub w₁ w₂) := by
  intro w₁ w₂
  have hw1Norm : vecInfNorm w₁ ≤ q := by
    unfold vecInfNorm
    rw [finMaxNat_le_iff]
    intro _
    unfold infNorm
    rw [finMaxNat_le_iff]
    intro _
    dsimp only [w₁]
    rw [Int.natAbs_natCast]
    exact Nat.le_refl q
  have hw2Norm : vecInfNorm w₂ ≤ q := by
    unfold vecInfNorm
    rw [finMaxNat_le_iff]
    intro _
    unfold infNorm
    rw [finMaxNat_le_iff]
    intro _
    exact Nat.zero_le q
  have hNe : w₁ ≠ w₂ := by
    intro h
    have hv : (q : Int) = 0 := congrFun (congrFun h ⟨0, Nat.zero_lt_one⟩) ⟨0, Nat.zero_lt_one⟩
    omega
  have hColl : commitSis q A w₁ = commitSis q A w₂ := by
    funext row coeff
    have hc0 : coeff = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst hc0
    have hRaw1 : rawSis A w₁ row ⟨0, Nat.zero_lt_one⟩ = A.entry row ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ * (q : Int) := by
      change (A.entry row ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ * (q : Int) + 0) + 0 = _
      omega
    have hRaw2 : rawSis A w₂ row ⟨0, Nat.zero_lt_one⟩ = 0 := by
      change (A.entry row ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ * 0 + 0) + 0 = 0
      rw [Int.mul_zero]
      rfl
    unfold commitSis
    rw [hRaw1, hRaw2]
    unfold centerMod
    have hqNe : (q == 0) = false := by
      cases q with
      | zero => omega
      | succ _ => rfl
    simp only [hqNe, Bool.false_eq_true, ↓reduceIte]
    have hMod0 : A.entry row ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ * (q : Int) % (q : Int) = 0 :=
      Int.mul_emod_left _ _
    rw [hMod0, Int.zero_emod]
  have hNotSol : ¬ IsModuleSisKernelSol q A (2 * q) (vecSub w₁ w₂) := by
    intro ⟨_, _, ⟨j, t, hNotDvd⟩, _⟩
    exact hNotDvd ⟨1, by
      unfold vecSub negacyclicSub w₁ w₂
      rw [Int.mul_one, Int.sub_zero]⟩
  exact ⟨hw1Norm, hw2Norm, hNe, hColl, hNotSol⟩

/-! ## 2. `Akita` + `SetupDeferral` + `Whiteout` Statistical Hiding -/

/-- Matrix-vector product `(A · w)_i = ∑_j A_{i,j} w_j` over any `CommRingModel R`. -/
@[expose] def matVecMul {R : Type u} (C : CommRingModel R) {κ n : Nat}
    (A : Fin κ → Fin n → R) (w : Fin n → R) : Fin κ → R :=
  fun i => finSum C (fun j => C.mul (A i j) (w j))

/-- Deferred linear setup vector `S(r)_j = ∑_i r_i A_{i,j}` compressing `κ` matrix rows into
a single column vector over any `CommRingModel R`. -/
@[expose] def deferredSetupVec {R : Type u} (C : CommRingModel R) {κ n : Nat}
    (r : Fin κ → R) (A : Fin κ → Fin n → R) : Fin n → R :=
  fun j => finSum C (fun i => C.mul (r i) (A i j))

/-- **`SetupDeferral` Exact Bilinear Reduction (`setupDeferral_reduces_matrix_scan`):**
Over any `CommRingModel R`, testing `∑_i r_i (∑_j A_{i,j} w_j)` equals the single deferred inner
product `⟨S(r), w⟩ = ∑_j (∑_i r_i A_{i,j}) w_j`, eliminating the $O(\kappa \cdot n)$ verifier scan. -/
theorem setupDeferral_reduces_matrix_scan {R : Type u} (C : CommRingModel R) {κ n : Nat}
    (r : Fin κ → R) (A : Fin κ → Fin n → R) (w : Fin n → R) :
    vecDot C r (matVecMul C A w) = vecDot C (deferredSetupVec C r A) w := by
  unfold vecDot matVecMul deferredSetupVec
  have hL : (fun i : Fin κ => C.mul (r i) (finSum C (fun j : Fin n => C.mul (A i j) (w j)))) =
      (fun i : Fin κ => finSum C (fun j : Fin n => C.mul (C.mul (r i) (A i j)) (w j))) := by
    funext i
    rw [mul_finSum C (r i)]
    refine congrArg (finSum C) ?_
    funext j
    exact (C.mul_assoc (r i) (A i j) (w j)).symm
  rw [hL, finSum_swap C (fun i j => C.mul (C.mul (r i) (A i j)) (w j))]
  refine congrArg (finSum C) ?_
  funext j
  exact (finSum_mul_right C (w j) (fun i => C.mul (r i) (A i j))).symm

/-- Corollary: any valid opening `A · w = t` satisfies the compressed deferred claim `⟨S(r), w⟩ = ⟨r, t⟩`. -/
theorem setupDeferral_commit_sound {R : Type u} (C : CommRingModel R) {κ n : Nat}
    (r : Fin κ → R) (A : Fin κ → Fin n → R) (w : Fin n → R) (t : Fin κ → R)
    (hOpen : matVecMul C A w = t) :
    vecDot C (deferredSetupVec C r A) w = vecDot C r t := by
  rw [← setupDeferral_reduces_matrix_scan C r A w, hOpen]

/-- Power-of-two extension challenge fields for `Akita` (`256`-bit and `512`-bit). -/
inductive AkitaChallengeExt where
  | ext256
  | ext512
  deriving DecidableEq, Repr, Inhabited

namespace AkitaChallengeExt

@[expose] def bits : AkitaChallengeExt → Nat
  | .ext256 => 256
  | .ext512 => 512

end AkitaChallengeExt

/-- Security target tiers (`Everyday80` = `168b` RBR, `Standard128` = `264b` QROM RBR). -/
inductive AkitaSecurityTier where
  | everyday80
  | standard128
  deriving DecidableEq, Repr, Inhabited

namespace AkitaSecurityTier

@[expose] def rbrFloorBits : AkitaSecurityTier → Nat
  | .everyday80  => 168
  | .standard128 => 264

end AkitaSecurityTier

/-- Effective `Akita` round-by-round security bits after `logVars` degree-2 sumcheck rounds and
`16` bits of Fiat-Shamir domain separation slack. -/
@[expose] def akitaRbrBits (ext : AkitaChallengeExt) (logVars : Nat) : Nat :=
  ext.bits - (2 * logVars + 16)

/-- **`Akita` Extension Challenge Floor Theorem (`akitaExt_clears_rbr_floor`):**
Across every witness size up to $2^{34}$ variables (`logVars ≤ 34`), `ext256` clears `Everyday80`
(`168b` RBR), `ext512` clears `Standard128` (`264b` QROM RBR), while `ext256` falls short of
`Standard128` (justifying the `512`-bit extension tier). -/
theorem akitaExt_clears_rbr_floor (logVars : Nat) (hVars : logVars ≤ 34) :
    AkitaSecurityTier.everyday80.rbrFloorBits ≤ akitaRbrBits .ext256 logVars ∧
    AkitaSecurityTier.standard128.rbrFloorBits ≤ akitaRbrBits .ext512 logVars ∧
    akitaRbrBits .ext256 logVars < AkitaSecurityTier.standard128.rbrFloorBits := by
  dsimp only [akitaRbrBits, AkitaChallengeExt.bits, AkitaSecurityTier.rbrFloorBits]
  omega

/-- Discrete uniform box-masking configuration for `Whiteout` statistical hiding:
mask `m ∈ [-bMask, bMask]`, secret shift `|c · w| ≤ bCw ≤ bMask`, accepted when
`|m + c · w| ≤ bMask - bCw`. -/
structure WhiteoutBoxMask where
  bMask  : Nat
  bCw    : Nat
  hBound : bCw ≤ bMask

/-- Centered integer interval membership `|x| ≤ B`. -/
@[expose] def inBox (B : Nat) (x : Int) : Prop := x.natAbs ≤ B

/-- Closed non-schematic witness inhabiting `inBox`. -/
theorem inBox_witness : inBox 8 5 := by
  unfold inBox
  decide

/-- Masked linear response `z = m + cw`. -/
@[expose] def whiteoutResponse (m cw : Int) : Int := m + cw

/-- `Whiteout` acceptance predicate: mask lies in `[-bMask, bMask]` and masked response lies in
the witness-independent inner box `|m + cw| ≤ bMask - bCw`. -/
@[expose] def WhiteoutAccepts (cfg : WhiteoutBoxMask) (cw m : Int) : Prop :=
  inBox cfg.bMask m ∧ inBox (cfg.bMask - cfg.bCw) (whiteoutResponse m cw)

/-- Closed non-schematic witness inhabiting `WhiteoutAccepts`. -/
theorem whiteoutAccepts_witness :
    WhiteoutAccepts ⟨16, 4, by decide⟩ 3 2 := by
  unfold WhiteoutAccepts inBox whiteoutResponse
  decide

/-- **`Whiteout` Witness-Independent Bijection (`whiteout_accepted_bijection_witness_independent`):**
For any two bounded secret shifts `|cw₁|, |cw₂| ≤ bCw`, the shift `m ↦ m + cw₁ - cw₂` is an exact
bijection between `cw₁`-accepting masks and `cw₂`-accepting masks that preserves the emitted
transcript `z = m + cw` identically. -/
theorem whiteout_accepted_bijection_witness_independent
    (cfg : WhiteoutBoxMask) (cw₁ cw₂ : Int)
    (h1 : inBox cfg.bCw cw₁) (h2 : inBox cfg.bCw cw₂) :
    let fwd : Int → Int := fun m => m + cw₁ - cw₂
    let bwd : Int → Int := fun m => m + cw₂ - cw₁
    (∀ m : Int, WhiteoutAccepts cfg cw₁ m →
      WhiteoutAccepts cfg cw₂ (fwd m) ∧ whiteoutResponse (fwd m) cw₂ = whiteoutResponse m cw₁) ∧
    (∀ m : Int, WhiteoutAccepts cfg cw₂ m →
      WhiteoutAccepts cfg cw₁ (bwd m) ∧ whiteoutResponse (bwd m) cw₁ = whiteoutResponse m cw₂) ∧
    (∀ m : Int, bwd (fwd m) = m ∧ fwd (bwd m) = m) := by
  intro fwd bwd
  have hStep : ∀ (a b m : Int), inBox cfg.bCw b → WhiteoutAccepts cfg a m →
      WhiteoutAccepts cfg b (m + a - b) ∧ whiteoutResponse (m + a - b) b = whiteoutResponse m a := by
    intro a b m hb ⟨_, hResp⟩
    have hSameResp : whiteoutResponse (m + a - b) b = whiteoutResponse m a := by
      unfold whiteoutResponse; omega
    have hMaskIn : inBox cfg.bMask (m + a - b) := by
      unfold inBox at hResp hb ⊢
      unfold whiteoutResponse at hResp
      have hTri : (m + a - b).natAbs ≤ (m + a).natAbs + b.natAbs := by
        have hAdd := Int.natAbs_add_le (m + a) (-b)
        rw [Int.natAbs_neg] at hAdd
        exact hAdd
      have hBnd := cfg.hBound
      omega
    exact ⟨⟨hMaskIn, by rw [hSameResp]; exact hResp⟩, hSameResp⟩
  refine ⟨fun m hm => hStep cw₁ cw₂ m h2 hm,
          fun m hm => hStep cw₂ cw₁ m h1 hm,
          fun m => ⟨by dsimp only [fwd, bwd]; omega, by dsimp only [fwd, bwd]; omega⟩⟩

/-- Contiguous integer range `[lo, lo + 1, ..., lo + len - 1]`. -/
@[expose] def intRange (lo : Int) : Nat → List Int
  | 0 => []
  | len + 1 => lo :: intRange (lo + 1) len

theorem intRange_length (lo : Int) : (len : Nat) → (intRange lo len).length = len
  | 0 => rfl
  | len + 1 => congrArg Nat.succ (intRange_length (lo + 1) len)

/-- All `2 * B + 1` discrete mask values in `[-B, B]`. -/
@[expose] def boxElems (B : Nat) : List Int :=
  intRange (-(B : Int)) (2 * B + 1)

/-- Concrete finite list of masks in `[-bMask, bMask]` accepted by `Whiteout` for shift `cw`. -/
@[expose] def acceptingMasks (cfg : WhiteoutBoxMask) (cw : Int) : List Int :=
  (boxElems cfg.bMask).filter (fun m => decide ((m + cw).natAbs ≤ cfg.bMask - cfg.bCw))

private theorem filter_intRange_subinterval (a : Int) (k : Nat) :
    (lo : Int) → (n : Nat) →
    lo ≤ a → a + (k : Int) ≤ lo + (n : Int) →
    (intRange lo n).filter (fun x => decide (a ≤ x ∧ x < a + (k : Int))) = intRange a k
  | lo, 0, hLo, hHi => by
    have hk0 : k = 0 := by omega
    subst hk0
    rfl
  | lo, n + 1, hLo, hHi => by
    rw [show intRange lo (n + 1) = lo :: intRange (lo + 1) n from rfl, List.filter_cons]
    by_cases hLt : lo < a
    · have hCond : decide (a ≤ lo ∧ lo < a + (k : Int)) = false := by
        simp only [decide_eq_false_iff_not]; omega
      simp only [hCond, Bool.false_eq_true, ↓reduceIte]
      exact filter_intRange_subinterval a k (lo + 1) n (by omega) (by omega)
    · have hEq : lo = a := by omega
      subst hEq
      cases k with
      | zero =>
        have hCond : decide (lo ≤ lo ∧ lo < lo + ((0 : Nat) : Int)) = false := by
          simp only [decide_eq_false_iff_not]; omega
        simp only [hCond, Bool.false_eq_true, ↓reduceIte]
        have hEmpty : ∀ (s : Int) (m : Nat), lo < s →
            (intRange s m).filter (fun x => decide (lo ≤ x ∧ x < lo + ((0 : Nat) : Int))) = [] := by
          intro s m hs
          induction m generalizing s with
          | zero => rfl
          | succ m ih =>
            rw [show intRange s (m + 1) = s :: intRange (s + 1) m from rfl, List.filter_cons]
            have hf : decide (lo ≤ s ∧ s < lo + ((0 : Nat) : Int)) = false := by
              simp only [decide_eq_false_iff_not]; omega
            simp only [hf, Bool.false_eq_true, ↓reduceIte]
            exact ih (s + 1) (by omega)
        exact hEmpty (lo + 1) n (by omega)
      | succ k' =>
        have hCond : decide (lo ≤ lo ∧ lo < lo + ((k' + 1 : Nat) : Int)) = true := by
          simp only [decide_eq_true_eq]; omega
        simp only [hCond, ↓reduceIte]
        rw [show intRange lo (k' + 1) = lo :: intRange (lo + 1) k' from rfl]
        refine congrArg (lo :: ·) ?_
        have hFilterTail : ∀ (s : Int) (m : Nat), lo < s →
            (intRange s m).filter (fun x => decide (lo ≤ x ∧ x < lo + ((k' + 1 : Nat) : Int))) =
            (intRange s m).filter (fun x => decide (lo + 1 ≤ x ∧ x < (lo + 1) + (k' : Int))) := by
          intro s m hs
          induction m generalizing s with
          | zero => rfl
          | succ m ih =>
            rw [show intRange s (m + 1) = s :: intRange (s + 1) m from rfl,
                List.filter_cons, List.filter_cons]
            have hSame : decide (lo ≤ s ∧ s < lo + ((k' + 1 : Nat) : Int)) =
                decide (lo + 1 ≤ s ∧ s < (lo + 1) + (k' : Int)) := by
              by_cases h1 : lo + 1 ≤ s ∧ s < (lo + 1) + (k' : Int)
              · have h2 : lo ≤ s ∧ s < lo + ((k' + 1 : Nat) : Int) := by omega
                rw [decide_eq_true h2, decide_eq_true h1]
              · have h2 : ¬ (lo ≤ s ∧ s < lo + ((k' + 1 : Nat) : Int)) := by omega
                rw [decide_eq_false h2, decide_eq_false h1]
            rw [hSame, ih (s + 1) (by omega)]
        rw [hFilterTail (lo + 1) n (by omega)]
        exact filter_intRange_subinterval (lo + 1) k' (lo + 1) n (by omega) (by omega)

/-- **`Whiteout` Exact Non-Abort Probability Witness-Independence (`whiteout_accept_count_witness_independent`):**
For every bounded secret shift `|cw| ≤ bCw`, the exact accepting mask count is
`2 * (bMask - bCw) + 1` out of `2 * bMask + 1` total uniform masks—100% independent of `cw`. -/
theorem whiteout_accept_count_witness_independent (cfg : WhiteoutBoxMask) (cw : Int)
    (hCw : inBox cfg.bCw cw) :
    (acceptingMasks cfg cw).length = 2 * (cfg.bMask - cfg.bCw) + 1 ∧
    (boxElems cfg.bMask).length = 2 * cfg.bMask + 1 := by
  constructor
  · unfold acceptingMasks boxElems
    let B := cfg.bMask - cfg.bCw
    have hPred : (fun m : Int => decide ((m + cw).natAbs ≤ B)) =
        (fun m : Int => decide ((-(B : Int) - cw) ≤ m ∧ m < (-(B : Int) - cw) + ((2 * B + 1 : Nat) : Int))) := by
      funext m
      by_cases h : (m + cw).natAbs ≤ B
      · have h2 : (-(B : Int) - cw) ≤ m ∧ m < (-(B : Int) - cw) + ((2 * B + 1 : Nat) : Int) := by omega
        rw [decide_eq_true h, decide_eq_true h2]
      · have h2 : ¬ ((-(B : Int) - cw) ≤ m ∧ m < (-(B : Int) - cw) + ((2 * B + 1 : Nat) : Int)) := by omega
        rw [decide_eq_false h, decide_eq_false h2]
    change ((intRange (-(cfg.bMask : Int)) (2 * cfg.bMask + 1)).filter
      (fun m : Int => decide ((m + cw).natAbs ≤ B))).length = 2 * B + 1
    rw [hPred]
    have hLo : -(cfg.bMask : Int) ≤ -(B : Int) - cw := by
      unfold inBox at hCw
      have hBnd := cfg.hBound
      omega
    have hHi : (-(B : Int) - cw) + ((2 * B + 1 : Nat) : Int) ≤
        -(cfg.bMask : Int) + ((2 * cfg.bMask + 1 : Nat) : Int) := by
      unfold inBox at hCw
      have hBnd := cfg.hBound
      omega
    rw [filter_intRange_subinterval (-(B : Int) - cw) (2 * B + 1) (-(cfg.bMask : Int)) (2 * cfg.bMask + 1) hLo hHi]
    exact intRange_length _ _
  · exact intRange_length _ _

/-! ## 3. `payPerSupportAjtai` Sparse One-Hot Commitments & `coLatticeThresholdMpc` -/

/-- One-hot indicator vector over `CommRingModel R` (`1` at `idx`, `0` elsewhere). -/
@[expose] def oneHotVec {R : Type u} (C : CommRingModel R) (_n idx : Nat) (j : Nat) : R :=
  if j == idx then C.one else C.zero

/-- Addition-only (`0`-multiplication!) `payPerSupportAjtai` sparse commitment summing the
matrix columns indexed by `support`. -/
@[expose] def payPerSupportAjtai {R : Type u} (C : CommRingModel R) {m : Nat}
    (cols : Nat → Fin m → R) : List Nat → Fin m → R
  | [] => fun _ => C.zero
  | idx :: rest => fun i => C.add (cols idx i) (payPerSupportAjtai C cols rest i)

/-- Dense $n$-column Ajtai matrix-vector dot product `∑_{j < n} cols j i * w j`. -/
@[expose] def denseAjtaiCommit {R : Type u} (C : CommRingModel R) {m : Nat}
    (cols : Nat → Fin m → R) (n : Nat) (w : Nat → R) : Fin m → R :=
  fun i => finSum C (fun (j : Fin n) => C.mul (cols j.val i) (w j.val))

/-- **`payPerSupportAjtai` 1-Hot Equivalence (`payPerSupportAjtai_one_eq_dense_matVec`):**
Committing a 1-hot pointer `idx < n` via `0`-multiplication column lookup equals the full
$n$-column dense matrix-vector product over any `CommRingModel R`. -/
theorem payPerSupportAjtai_one_eq_dense_matVec {R : Type u} (C : CommRingModel R) {m n idx : Nat}
    (cols : Nat → Fin m → R) (hIdx : idx < n) :
    payPerSupportAjtai C cols [idx] = denseAjtaiCommit C cols n (oneHotVec C n idx) := by
  funext i
  simp only [payPerSupportAjtai, denseAjtaiCommit, oneHotVec, C.add_zero]
  have hPt : (fun (j : Fin n) => C.mul (cols j.val i) (if j.val == idx then C.one else C.zero)) =
      (fun (j : Fin n) => if j = ⟨idx, hIdx⟩ then cols j.val i else C.zero) := by
    funext j
    by_cases hj : j = ⟨idx, hIdx⟩
    · subst hj
      simp only [beq_self_eq_true, ↓reduceIte, C.mul_one]
    · have hvNe : (j.val == idx) = false := by
        cases hEq : (j.val == idx) with
        | false => rfl
        | true =>
          exfalso
          exact hj (Fin.ext (Nat.eq_of_beq_eq_true hEq))
      simp only [hj, hvNe, Bool.false_eq_true, ↓reduceIte, C.mul_zero]
  rw [hPt, finSum_delta C ⟨idx, hIdx⟩ (fun j : Fin n => cols j.val i)]

theorem payPerSupportAjtai_append {R : Type u} (C : CommRingModel R) {m : Nat}
    (cols : Nat → Fin m → R) (s₁ s₂ : List Nat) (i : Fin m) :
    payPerSupportAjtai C cols (s₁ ++ s₂) i =
      C.add (payPerSupportAjtai C cols s₁ i) (payPerSupportAjtai C cols s₂ i) := by
  induction s₁ with
  | nil =>
    unfold payPerSupportAjtai
    exact (C.zero_add _).symm
  | cons idx rest ih =>
    simp only [List.cons_append, payPerSupportAjtai, ih, C.add_assoc]

/-- Linear hiding Ajtai commitment `A · w + B · r` over any `CommRingModel R`. -/
@[expose] def ajtaiCommit {R : Type u} (C : CommRingModel R) {m n k : Nat}
    (A : Fin m → Fin n → R) (B : Fin m → Fin k → R)
    (w : Fin n → R) (r : Fin k → R) : Fin m → R :=
  fun i => C.add (matVecMul C A w i) (matVecMul C B r i)

/-- **Co-Lattice Threshold MPC Homomorphism (`coLatticeThresholdMpc_homomorphic`):**
Across $S$ secret-sharing seats (`w = ∑_s w_s`, `r = ∑_s r_s`), summing each seat's local linear
Ajtai commitment equals the commitment of the reconstructed `(w, r)` over any `CommRingModel R`. -/
theorem coLatticeThresholdMpc_homomorphic {R : Type u} (C : CommRingModel R) {S m n k : Nat}
    (A : Fin m → Fin n → R) (B : Fin m → Fin k → R)
    (wShare : Fin S → Fin n → R) (rShare : Fin S → Fin k → R) (i : Fin m) :
    finSum C (fun s : Fin S => ajtaiCommit C A B (wShare s) (rShare s) i) =
      ajtaiCommit C A B
        (fun j => finSum C (fun s : Fin S => wShare s j))
        (fun t => finSum C (fun s : Fin S => rShare s t)) i := by
  unfold ajtaiCommit matVecMul
  rw [finSum_add C]
  have hA : finSum C (fun s : Fin S => finSum C (fun j : Fin n => C.mul (A i j) (wShare s j))) =
      finSum C (fun j : Fin n => C.mul (A i j) (finSum C (fun s : Fin S => wShare s j))) := by
    rw [finSum_swap C (fun s j => C.mul (A i j) (wShare s j))]
    refine congrArg (finSum C) ?_
    funext j
    exact (mul_finSum C (A i j) (fun s => wShare s j)).symm
  have hB : finSum C (fun s : Fin S => finSum C (fun t : Fin k => C.mul (B i t) (rShare s t))) =
      finSum C (fun t : Fin k => C.mul (B i t) (finSum C (fun s : Fin S => rShare s t))) := by
    rw [finSum_swap C (fun s t => C.mul (B i t) (rShare s t))]
    refine congrArg (finSum C) ?_
    funext t
    exact (mul_finSum C (B i t) (fun s => rShare s t)).symm
  rw [hA, hB]

/-! ## 4. Galois Ring `GR(2^k, d)` Teichmüller Root Bound, Multi-Limb RNS Tropical Matrix-FHE, & `@Hid` Guard -/

/-- Teichmüller challenge set predicate: every pair of distinct elements has an invertible
difference (`∃ u, u * (x - y) = 1`), holding in Galois rings $\mathrm{GR}(2^k, d)$ despite
zero divisors! -/
@[expose] def IsTeichmullerSet {R : Type u} (C : CommRingModel R) (T : List R) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∃ u : R, C.mul u (ringSub C x y) = C.one

/-- Concrete zero-divisor Galois ring $\mathbb{Z}/4\mathbb{Z} = \mathrm{GR}(2^2, 1)$ (`Fin 4`),
where `2 * 2 = 0` is a zero divisor yet the Teichmüller set `[0, 1]` has unit differences. -/
@[expose] def zmod4RingModel : CommRingModel (Fin 4) where
  zero          := ⟨0, by decide⟩
  one           := ⟨1, by decide⟩
  add           := fun a b => ⟨(a.val + b.val) % 4, Nat.mod_lt _ (by decide)⟩
  mul           := fun a b => ⟨(a.val * b.val) % 4, Nat.mod_lt _ (by decide)⟩
  neg           := fun a => ⟨(4 - a.val) % 4, Nat.mod_lt _ (by decide)⟩
  add_assoc     := by decide
  add_comm      := by decide
  zero_add      := by decide
  add_zero      := by decide
  add_left_neg  := by decide
  mul_assoc     := by decide
  mul_comm      := by decide
  one_mul       := by decide
  mul_one       := by decide
  zero_mul      := by decide
  mul_zero      := by decide
  left_distrib  := by decide
  right_distrib := by decide

/-- Witness that `zmod4RingModel` has genuine non-zero zero divisors (`2 * 2 = 0`). -/
theorem zmod4_has_zero_divisor :
    (⟨2, by decide⟩ : Fin 4) ≠ zmod4RingModel.zero ∧
    zmod4RingModel.mul ⟨2, by decide⟩ ⟨2, by decide⟩ = zmod4RingModel.zero := by
  decide

/-- Closed non-schematic witness inhabiting `IsTeichmullerSet` over the zero-divisor ring `Z/4Z`. -/
theorem isTeichmullerSet_zmod4_witness :
    IsTeichmullerSet zmod4RingModel [⟨0, by decide⟩, ⟨1, by decide⟩] := by
  intro x hx y hy hne
  rcases List.mem_cons.mp hx with rfl | hx1
  · rcases List.mem_cons.mp hy with rfl | hy1
    · exact absurd rfl hne
    · rcases List.mem_cons.mp hy1 with rfl | hy2
      · exact ⟨⟨3, by decide⟩, by decide⟩
      · cases hy2
  · rcases List.mem_cons.mp hx1 with rfl | hx2
    · rcases List.mem_cons.mp hy with rfl | hy1
      · exact ⟨⟨1, by decide⟩, by decide⟩
      · rcases List.mem_cons.mp hy1 with rfl | hy2
        · exact absurd rfl hne
        · cases hy2
    · cases hx2

/-- Pairwise root uniqueness over any Teichmüller challenge set (even with zero divisors). -/
theorem galoisRing_teichmuller_linear_root_unique {R : Type u} (C : CommRingModel R)
    (T : List R) (hTeich : IsTeichmullerSet C T) (a b c₁ c₂ : R)
    (ha : a ≠ C.zero) (hc₁ : c₁ ∈ T) (hc₂ : c₂ ∈ T)
    (hr₁ : C.add (C.mul a c₁) b = C.zero) (hr₂ : C.add (C.mul a c₂) b = C.zero) :
    c₁ = c₂ := by
  by_cases hEq : c₁ = c₂
  · exact hEq
  · exfalso
    obtain ⟨u, hu⟩ := hTeich c₁ hc₁ c₂ hc₂ hEq
    have hDiffZero : C.mul a (ringSub C c₁ c₂) = C.zero := by
      rw [mul_ringSub_right, ← ringSub_add_cancel C (C.mul a c₁) (C.mul a c₂) b,
          hr₁, hr₂, ringSub_self]
    have haZero : a = C.zero := by
      calc a = C.mul a C.one := (C.mul_one a).symm
        _ = C.mul a (C.mul u (ringSub C c₁ c₂)) := by rw [hu]
        _ = C.mul (C.mul a u) (ringSub C c₁ c₂) := (C.mul_assoc a u (ringSub C c₁ c₂)).symm
        _ = C.mul (C.mul u a) (ringSub C c₁ c₂) := by rw [C.mul_comm a u]
        _ = C.mul u (C.mul a (ringSub C c₁ c₂)) := C.mul_assoc u a (ringSub C c₁ c₂)
        _ = C.mul u C.zero := by rw [hDiffZero]
        _ = C.zero := C.mul_zero u
    exact ha haZero

private theorem filter_length_le_one_of_unique {α : Type} [DecidableEq α] (p : α → Bool) :
    (l : List α) → ListNodup l →
    (∀ x ∈ l, ∀ y ∈ l, p x = true → p y = true → x = y) →
    (l.filter p).length ≤ 1
  | [], _, _ => Nat.zero_le 1
  | x :: xs, ⟨hNotIn, hTlNodup⟩, hUniq => by
    simp only [List.filter]
    cases hx : p x with
    | false =>
      exact filter_length_le_one_of_unique p xs hTlNodup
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

/-- **Galois Ring Teichmüller Linear Root Bound (`galoisRing_teichmuller_linear_root_bound`):**
Over any `CommRingModel R` (including zero-divisor rings like $\mathrm{GR}(2^{128}, 5)$), if
`a ≠ 0` and `T` is a duplicate-free Teichmüller set (reusing `Aurora.Proof.PresSquares.ListNodup`),
at most **1** challenge `c ∈ T` satisfies `a · c + b = 0`. -/
theorem galoisRing_teichmuller_linear_root_bound {R : Type} [DecidableEq R]
    (C : CommRingModel R) (T : List R)
    (hNodup : ListNodup T) (hTeich : IsTeichmullerSet C T)
    (a b : R) (ha : a ≠ C.zero) :
    (T.filter (fun c => decide (C.add (C.mul a c) b = C.zero))).length ≤ 1 := by
  refine filter_length_le_one_of_unique _ T hNodup ?_
  intro c₁ hc₁ c₂ hc₂ hp₁ hp₂
  exact galoisRing_teichmuller_linear_root_unique C T hTeich a b c₁ c₂ ha hc₁ hc₂
    (of_decide_eq_true hp₁) (of_decide_eq_true hp₂)

/-- One deferred public-setup inner product (setup deferral, Eq. 26). -/
structure DeferredSetupClaim (R : Type u) (m : Nat) where
  claimedEval : R
  weights : Fin m → R

@[expose] def claimValid {R : Type u} {m : Nat} (C : CommRingModel R)
    (sPub : Fin m → R) (cl : DeferredSetupClaim R m) : Prop :=
  cl.claimedEval = vecDot C cl.weights sPub

/-- Check the single folded vector against the public setup. -/
@[expose] def checkDeferredSetupBatch {R : Type u} [DecidableEq R] {K m : Nat}
    (C : CommRingModel R) (sPub : Fin m → R) (claims : Fin K → DeferredSetupClaim R m)
    (γ : Fin K → R) : Bool :=
  decide (vecDot C γ (fun j => (claims j).claimedEval) =
    vecDot C (deferredSetupVec C γ (fun j => (claims j).weights)) sPub)

/-- With every other coefficient fixed, at most one challenge masks a
false claim. Unit differences suffice even when the residual is a zero divisor. -/
theorem setupDeferral_batched_claim_sound {R : Type} [DecidableEq R] {K m : Nat}
    (C : CommRingModel R) (sPub : Fin m → R) (claims : Fin K → DeferredSetupClaim R m)
    (j₀ : Fin K) (hFalse : ¬ claimValid C sPub (claims j₀)) (γ : Fin K → R)
    (E : List R) (hNd : ListNodup E) (hUnit : IsTeichmullerSet C E) :
    (E.filter fun c => checkDeferredSetupBatch C sPub claims
      (fun j => if j = j₀ then c else γ j)).length ≤ 1 := by
  let y := fun j => (claims j).claimedEval
  let A := fun j => (claims j).weights
  let δ := fun j => ringSub C (y j) (matVecMul C A sPub j)
  let rest := fun j => if j = j₀ then C.zero else C.mul (γ j) (δ j)
  have hn : δ j₀ ≠ C.zero := by
    intro hz
    apply hFalse
    change y j₀ = matVecMul C A sPub j₀
    have he := congrArg (fun z => C.add z (matVecMul C A sPub j₀)) hz
    simp only [δ, ringSub, Aurora.Prelude.CommRingModel.ringSub, C.add_assoc,
      C.add_left_neg, C.add_zero, C.zero_add] at he
    exact he
  have root (c : R) (h : checkDeferredSetupBatch C sPub claims
      (fun j => if j = j₀ then c else γ j) = true) :
      C.add (C.mul (δ j₀) c) (finSum C rest) = C.zero := by
    let r := fun j => if j = j₀ then c else γ j
    have eq : vecDot C r y = vecDot C r (matVecMul C A sPub) := by
      rw [setupDeferral_reduces_matrix_scan]
      exact of_decide_eq_true h
    have pt : (fun j => C.add (if j = j₀ then C.mul (δ j) c else C.zero) (rest j)) =
        (fun j => C.mul (r j) (δ j)) := by
      funext j
      by_cases hj : j = j₀ <;>
        simp only [rest, r, hj, ↓reduceIte, C.add_zero, C.zero_add, C.mul_comm c]
    rw [← finSum_delta C j₀ (fun j => C.mul (δ j) c), ← finSum_add C, pt]
    simp only [δ, mul_ringSub_right, finSum_sub]
    change ringSub C (vecDot C r y) (vecDot C r (matVecMul C A sPub)) = C.zero
    rw [eq, ringSub_self]
  apply filter_length_le_one_of_unique _ E hNd
  intro x hx y' hy hx' hy'
  exact galoisRing_teichmuller_linear_root_unique C E hUnit _ _ x y' hn hx hy
    (root x hx') (root y' hy')

theorem setupDeferral_zmod4_witness :
    let s : Fin 1 → Fin 4 := fun _ => 1
    let claims : Fin 2 → DeferredSetupClaim (Fin 4) 1 :=
      fun j => ⟨if j.val = 0 then 3 else 1, fun _ => 1⟩
    claimValid zmod4RingModel s (claims 1) ∧ ¬ claimValid zmod4RingModel s (claims 0) ∧
    ([0, 1].filter fun c => checkDeferredSetupBatch zmod4RingModel s claims
      (fun j => if j = 0 then c else 1)) = [0] := by
  intro s claims
  exact ⟨rfl, (by change (3 : Fin 4) ≠ 1; decide), by decide⟩

/-- Tropical max-plus noise budget tracker (`level` = $\lceil \log_2 \|e\|_\infty \rceil$) for
$C_{127}^{(7)}$ 30-bit RNS Matrix-FHE LoRA evaluation. -/
structure TropicalNoise where
  level : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Tropical addition (ciphertext addition noise growth: $\max(e_1, e_2)$). -/
@[expose] def tropAdd (a b : TropicalNoise) : TropicalNoise :=
  ⟨Nat.max a.level b.level⟩

/-- Tropical multiplication (ciphertext multiplication noise growth: $e_1 + e_2$). -/
@[expose] def tropMul (a b : TropicalNoise) : TropicalNoise :=
  ⟨a.level + b.level⟩

theorem tropAdd_comm (a b : TropicalNoise) : tropAdd a b = tropAdd b a := by
  cases a; cases b
  unfold tropAdd
  exact congrArg TropicalNoise.mk (Nat.max_comm _ _)

theorem tropAdd_assoc (a b c : TropicalNoise) :
    tropAdd (tropAdd a b) c = tropAdd a (tropAdd b c) := by
  cases a; cases b; cases c
  unfold tropAdd
  exact congrArg TropicalNoise.mk (Nat.max_assoc _ _ _)

theorem tropMul_distrib_tropAdd (a b c : TropicalNoise) :
    tropMul a (tropAdd b c) = tropAdd (tropMul a b) (tropMul a c) := by
  cases a with | mk la =>
  cases b with | mk lb =>
  cases c with | mk lc =>
  dsimp only [tropMul, tropAdd]
  refine congrArg TropicalNoise.mk ?_
  by_cases h : lb ≤ lc
  · have h1 : Nat.max lb lc = lc := Nat.max_eq_right h
    have h2 : Nat.max (la + lb) (la + lc) = la + lc := Nat.max_eq_right (by omega)
    rw [h1, h2]
  · have h1 : Nat.max lb lc = lb := Nat.max_eq_left (by omega)
    have h2 : Nat.max (la + lb) (la + lc) = la + lb := Nat.max_eq_left (by omega)
    rw [h1, h2]

/-- Pre-decryption `vCKKS` integrity receipt carrying a full-width 256-bit commitment digest
(`Aurora.Core.Syntax.Hash256`) and certified round-by-round soundness floor (`≥ 128` bits). -/
structure VCkksIntegrityReceipt where
  commitmentDigest : Aurora.Core.Syntax.Hash256
  rbrSoundnessBits : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Decidable check that a `VCkksIntegrityReceipt` meets the `128`-bit RBR soundness floor. -/
@[expose] def VCkksIntegrityReceipt.isValid (rcpt : VCkksIntegrityReceipt) : Bool :=
  decide (128 ≤ rcpt.rbrSoundnessBits)

/-- Decidable guard checking that an optional `vCKKS` receipt is present with `128 ≤ rbrSoundnessBits`. -/
@[expose] def hasValidVCkksReceipt (receipt : Option VCkksIntegrityReceipt) : Bool :=
  match receipt with
  | none      => false
  | some rcpt => rcpt.isValid

/-- Multi-limb RNS Matrix-FHE ciphertext carrying `rnsLimbs` residue channels (`Fin rnsLimbs → Nat`),
its tracked tropical noise level, and an optional pre-decryption `vCKKS` integrity receipt. -/
structure FheCiphertext (rnsLimbs : Nat) where
  residues : Fin rnsLimbs → Nat
  noise    : TropicalNoise
  receipt  : Option VCkksIntegrityReceipt

/-- CRT/RNS linear recombination of `rnsLimbs` residue channels modulo `plainMod`. -/
@[expose] def rnsRecombineMod {rnsLimbs : Nat} (plainMod : Nat)
    (crtWeights : Fin rnsLimbs → Nat) (residues : Fin rnsLimbs → Nat) : Nat :=
  finSumNat (fun i => crtWeights i * residues i) % plainMod

/-- Decidable noise-budget safety guard `2 * plainMod * 2^noise.level < qMod`. -/
@[expose] def fheNoiseSafe (plainMod qMod : Nat) (noise : TropicalNoise) : Bool :=
  decide (2 * plainMod * Nat.pow 2 noise.level < qMod)

/-- Guarded `C_{127}^{(7)}` multi-limb RNS Matrix-FHE LoRA decryption: refuses decryption unless
**both** a valid `≥ 128`-bit `vCKKS` integrity receipt is attached AND the tropical noise bound
`2 * plainMod * 2^noise.level < qMod` holds, blocking malformed-ciphertext reaction-oracle attacks. -/
@[expose] def decryptMatrixFheLora {rnsLimbs : Nat} (plainMod qMod : Nat)
    (crtWeights : Fin rnsLimbs → Nat) (ct : FheCiphertext rnsLimbs) : Option Nat :=
  if hasValidVCkksReceipt ct.receipt && fheNoiseSafe plainMod qMod ct.noise then
    some (rnsRecombineMod plainMod crtWeights ct.residues)
  else
    none

theorem decryptMatrixFheLora_rejects_unverified {rnsLimbs : Nat} (plainMod qMod : Nat)
    (crtWeights : Fin rnsLimbs → Nat) (ct : FheCiphertext rnsLimbs)
    (hUnver : hasValidVCkksReceipt ct.receipt = false) :
    decryptMatrixFheLora plainMod qMod crtWeights ct = none := by
  unfold decryptMatrixFheLora
  simp only [hUnver, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

theorem decryptMatrixFheLora_rejects_missing_receipt {rnsLimbs : Nat} (plainMod qMod : Nat)
    (crtWeights : Fin rnsLimbs → Nat) (ct : FheCiphertext rnsLimbs)
    (hNone : ct.receipt = none) :
    decryptMatrixFheLora plainMod qMod crtWeights ct = none :=
  decryptMatrixFheLora_rejects_unverified plainMod qMod crtWeights ct (by simp [hasValidVCkksReceipt, hNone])

theorem decryptMatrixFheLora_rejects_weak_receipt {rnsLimbs : Nat} (plainMod qMod : Nat)
    (crtWeights : Fin rnsLimbs → Nat) (ct : FheCiphertext rnsLimbs)
    (rcpt : VCkksIntegrityReceipt) (hSome : ct.receipt = some rcpt)
    (hWeak : rcpt.rbrSoundnessBits < 128) :
    decryptMatrixFheLora plainMod qMod crtWeights ct = none := by
  apply decryptMatrixFheLora_rejects_unverified plainMod qMod crtWeights ct
  unfold hasValidVCkksReceipt VCkksIntegrityReceipt.isValid
  rw [hSome]
  simp only [decide_eq_false_iff_not]
  omega

theorem decryptMatrixFheLora_rejects_noise_overflow {rnsLimbs : Nat} (plainMod qMod : Nat)
    (crtWeights : Fin rnsLimbs → Nat) (ct : FheCiphertext rnsLimbs)
    (hOver : qMod ≤ 2 * plainMod * Nat.pow 2 ct.noise.level) :
    decryptMatrixFheLora plainMod qMod crtWeights ct = none := by
  unfold decryptMatrixFheLora fheNoiseSafe
  have hf : decide (2 * plainMod * Nat.pow 2 ct.noise.level < qMod) = false := by
    simp only [decide_eq_false_iff_not]; omega
  simp only [hf, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

theorem decryptMatrixFheLora_some_iff {rnsLimbs : Nat} (plainMod qMod : Nat)
    (crtWeights : Fin rnsLimbs → Nat) (ct : FheCiphertext rnsLimbs) (v : Nat) :
    decryptMatrixFheLora plainMod qMod crtWeights ct = some v ↔
      (∃ rcpt : VCkksIntegrityReceipt, ct.receipt = some rcpt ∧ 128 ≤ rcpt.rbrSoundnessBits) ∧
      2 * plainMod * Nat.pow 2 ct.noise.level < qMod ∧
      v = rnsRecombineMod plainMod crtWeights ct.residues := by
  unfold decryptMatrixFheLora fheNoiseSafe
  cases hRcpt : ct.receipt with
  | none =>
    simp only [hasValidVCkksReceipt, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      reduceCtorEq, false_iff]
    rintro ⟨⟨rcpt, hEq, _⟩, _, _⟩
    cases hEq
  | some rcpt =>
    unfold hasValidVCkksReceipt VCkksIntegrityReceipt.isValid
    by_cases hBits : 128 ≤ rcpt.rbrSoundnessBits
    · simp only [hBits, decide_true, Bool.true_and]
      by_cases hB : 2 * plainMod * Nat.pow 2 ct.noise.level < qMod
      · simp only [hB, decide_true, ↓reduceIte, Option.some.injEq, true_and, eq_comm]
        constructor
        · intro hv; exact ⟨⟨rcpt, rfl, hBits⟩, hv⟩
        · intro ⟨_, hv⟩; exact hv
      · simp only [hB, decide_false, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_and,
          false_iff, not_and]
        intro _ hContra
        exact hContra
    · simp only [hBits, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        reduceCtorEq, false_iff]
      rintro ⟨⟨rcpt', hEq, hB'⟩, _, _⟩
      injection hEq with hEq'
      subst hEq'
      exact hBits hB'

/-- Concrete $C_{127}^{(7)}$ 7-limb 30-bit RNS LoRA decrypt witness (`2^210` modulus, `16`-bit
plaintext, noise level `32`, 7 RNS residue limbs, and valid `128`-bit `VCkksIntegrityReceipt`
with full-width 256-bit `Hash256` commitment digest). -/
theorem c127_rns30_lora_decrypt_witness :
    let crtWeights : Fin 7 → Nat := fun _ => 1
    let residues : Fin 7 → Nat := fun i => i.val + 3
    let digest : Aurora.Core.Syntax.Hash256 :=
      { w0 := 0x243f6a8885a308d3, w1 := 0x13198a2e03707344,
        w2 := 0xa4093822299f31d0, w3 := 0x082efa98ec4e6c89 }
    let ct : FheCiphertext 7 :=
      { residues := residues
        noise    := ⟨32⟩
        receipt  := some { commitmentDigest := digest, rbrSoundnessBits := 128 } }
    decryptMatrixFheLora (Nat.pow 2 16) (Nat.pow 2 210) crtWeights ct = some 42 := by
  decide

/-- Retained RNS limbs for one coefficient of a standard rescaling gate.
The level parameters and input residues are public inputs to the check. -/
structure VCkksRescaleRelation (rnsLimbs : Nat) where
  qMod : Fin rnsLimbs → Nat
  qPos : ∀ i, 0 < qMod i
  pDrop : Nat
  pPos : 0 < pDrop
  cIn : Fin rnsLimbs → Int
  cOut : Fin rnsLimbs → Int
  rRound : Fin rnsLimbs → Int
  bRound : Nat

/-- Retained-limb gate equation and centered range check. -/
@[expose] def checkVCkksRescaleCongruence {n : Nat} (R : VCkksRescaleRelation n) : Bool :=
  decide (∀ i, (R.cIn i - (R.pDrop : Int) * R.cOut i - R.rRound i) % (R.qMod i : Int) = 0 ∧
    (R.rRound i).natAbs ≤ R.bRound ∧ 2 * R.bRound < R.qMod i)

theorem verifyVCkksRescaleCongruence_sound {n : Nat} (R : VCkksRescaleRelation n)
    (h : checkVCkksRescaleCongruence R = true) (i : Fin n) :
    (R.qMod i : Int) ∣ R.cIn i - (R.pDrop : Int) * R.cOut i - R.rRound i ∧
      (R.rRound i).natAbs ≤ R.bRound ∧ 2 * R.bRound < R.qMod i := by
  unfold checkVCkksRescaleCongruence at h
  obtain ⟨hc, hb⟩ := of_decide_eq_true h i
  exact ⟨Int.dvd_of_emod_eq_zero hc, hb⟩

/-- Certificates for cancellation of the dropped prime on the retained limbs. -/
structure VCkksRescaleProof (n : Nat) where
  invDrop : Fin n → Int

/-- Standard rescaling with the dropped-limb side check of vCKKS Eq. (7).
The verifier supplies the original ciphertext's dropped residue independently.
The strict half-width gives a unique representative of that residue. -/
@[expose] def verifyVCkksRescale {n : Nat} (R : VCkksRescaleRelation n)
    (droppedInput : Int) (pf : VCkksRescaleProof n) : Bool :=
  checkVCkksRescaleCongruence R && decide (2 * R.bRound < R.pDrop ∧
    ∀ i, (droppedInput - R.rRound i) % (R.pDrop : Int) = 0 ∧
      (pf.invDrop i * (R.pDrop : Int) - 1) % (R.qMod i : Int) = 0)

private theorem smallResidue_unique {p B : Nat} {x y : Int} (hx : x.natAbs ≤ B)
    (hy : y.natAbs ≤ B) (hp : 2 * B < p) (h : (p : Int) ∣ x - y) : x = y := by
  have hd := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_natCast] at hd
  by_cases he : x = y
  · exact he
  · have := Nat.le_of_dvd (show 0 < (x - y).natAbs by omega) hd
    omega

private theorem cancelDrop {q p x y inv : Int} (hi : q ∣ inv * p - 1)
    (h : q ∣ p * (x - y)) : x % q = y % q := by
  have hm : q ∣ inv * (p * (x - y)) := Int.dvd_mul_of_dvd_right h
  have hn : q ∣ (inv * p - 1) * (x - y) := Int.dvd_mul_of_dvd_left hi
  rw [Int.sub_mul, Int.one_mul, Int.mul_assoc] at hn
  have hd := Int.dvd_sub hm hn
  have sub (a b : Int) : a - (a - b) = b := by omega
  rw [sub] at hd
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd)

/-- Accepted proofs for the same input and level parameters agree on
the entire output residue and the signed rounding witness. -/
theorem verifyVCkksRescale_unique {n : Nat} (R S : VCkksRescaleRelation n)
    (drop : Int) (pf pf' : VCkksRescaleProof n)
    (hr : verifyVCkksRescale R drop pf = true)
    (hs : verifyVCkksRescale S drop pf' = true)
    (hp : S.pDrop = R.pDrop) (hq : S.qMod = R.qMod) (hi : S.cIn = R.cIn)
    (hb : S.bRound = R.bRound) (i : Fin n) :
    (R.cOut i % (R.qMod i : Int), R.rRound i) =
      (S.cOut i % (S.qMod i : Int), S.rRound i) := by
  simp only [verifyVCkksRescale, Bool.and_eq_true, decide_eq_true_eq] at hr hs
  obtain ⟨hrq, hbr, _⟩ := verifyVCkksRescaleCongruence_sound R hr.1 i
  obtain ⟨hsq, hbs, _⟩ := verifyVCkksRescaleCongruence_sound S hs.1 i
  have hd₁ := Int.dvd_of_emod_eq_zero (hr.2.2 i).1
  have hd₂ := Int.dvd_of_emod_eq_zero (hs.2.2 i).1
  rw [hp] at hd₂
  rw [hb] at hbs
  have he : R.rRound i = S.rRound i := by
    apply smallResidue_unique hbr hbs hr.2.1
    have hd := Int.dvd_sub hd₂ hd₁
    rwa [show drop - S.rRound i - (drop - R.rRound i) = R.rRound i - S.rRound i by omega] at hd
  rw [hp, hq, hi, ← he] at hsq
  rw [hq, ← he]
  refine Prod.ext (cancelDrop (Int.dvd_of_emod_eq_zero (hr.2.2 i).2) ?_) rfl
  rw [Int.mul_sub]
  have hd := Int.dvd_sub hsq hrq
  have sub (a b c r : Int) : a - b - r - (a - c - r) = c - b := by omega
  rwa [sub] at hd

/-- Opt-in rescale gate. The existing receipt and noise checks still run.
Every output must equal the actual canonical ciphertext residue. -/
@[expose] def decryptMatrixFheLoraWithRescale {n : Nat} (plainMod qMod : Nat)
    (crtWeights : Fin n → Nat) (ct : FheCiphertext n) (R : VCkksRescaleRelation n)
    (drop : Int) (proof : Option (VCkksRescaleProof n)) : Option Nat :=
  match proof with
  | none => none
  | some pf =>
    if verifyVCkksRescale R drop pf &&
      decide (∀ i, (ct.residues i : Int) = R.cOut i % (R.qMod i : Int)) then
      decryptMatrixFheLora plainMod qMod crtWeights ct
    else none

theorem decryptMatrixFheLoraWithRescale_sound {n : Nat} (plainMod qMod : Nat)
    (crtWeights : Fin n → Nat) (ct : FheCiphertext n) (R : VCkksRescaleRelation n)
    (drop : Int) (proof : Option (VCkksRescaleProof n)) (v : Nat)
    (h : decryptMatrixFheLoraWithRescale plainMod qMod crtWeights ct R drop proof = some v) :
    decryptMatrixFheLora plainMod qMod crtWeights ct = some v ∧
    (∃ pf, proof = some pf ∧ verifyVCkksRescale R drop pf = true) ∧
    ∀ i, (ct.residues i : Int) = R.cOut i % (R.qMod i : Int) := by
  cases proof with
  | none => cases h
  | some pf =>
    simp only [decryptMatrixFheLoraWithRescale, Bool.and_eq_true, decide_eq_true_eq] at h
    split at h
    · rename_i ok
      exact ⟨h, ⟨pf, rfl, ok.1⟩, ok.2⟩
    · cases h

/-- Two retained limbs, input 34, dropped prime 5 and centered remainder -1. -/
theorem vckks_rescale_decrypt_witness :
    let R : VCkksRescaleRelation 2 :=
      ⟨(fun i => if i.val = 0 then 11 else 13), by decide, 5, by decide,
       (fun i => if i.val = 0 then 1 else 8), (fun _ => 7), (fun _ => -1), 2⟩
    let pf : VCkksRescaleProof 2 := ⟨fun i => if i.val = 0 then 9 else 8⟩
    let ct : FheCiphertext 2 := ⟨fun _ => 7, ⟨0⟩, some ⟨⟨1, 2, 3, 4⟩, 128⟩⟩
    checkVCkksRescaleCongruence R = true ∧
    verifyVCkksRescale R 4 pf = true ∧
    decryptMatrixFheLoraWithRescale 8 143 (fun _ => 1) ct R 4 (some pf) = some 6 ∧
    checkVCkksRescaleCongruence { R with cOut := fun _ => 8 } = false ∧
    checkVCkksRescaleCongruence { R with rRound := fun _ => 3 } = false ∧
    verifyVCkksRescale R 3 pf = false ∧
    verifyVCkksRescale R 4 ⟨fun _ => 1⟩ = false ∧
    decryptMatrixFheLoraWithRescale 8 143 (fun _ => 1)
      { ct with residues := fun _ => 8 } R 4 (some pf) = none ∧
    decryptMatrixFheLoraWithRescale 8 143 (fun _ => 1) ct R 4 none = none := by decide

/-- Linear projection secrecy descriptor (`AUDIT_W5_01 C-04`): tracks secrecy label (`pub` vs `hid`),
rank of the revealed linear projection `projRank`, and independent blinding-mask nullity `maskNullity`. -/
structure LinearProjectionSpec where
  sec         : SecrecyLabel
  projRank    : Nat
  maskNullity : Nat
  deriving DecidableEq, Repr, Inhabited

/-- **`AUDIT_W5_01 C-04` `@Hid` Linear-Projection Secrecy Guard (`checkLinearProjectionSecrecy`):**
Rejects any `.hid` linear projection whose blinding nullity is strictly smaller than its rank
(`maskNullity < projRank`). -/
@[expose] def checkLinearProjectionSecrecy (spec : LinearProjectionSpec) : Bool :=
  match spec.sec with
  | .pub => true
  | .hid => decide (spec.projRank ≤ spec.maskNullity)

theorem checkLinearProjectionSecrecy_rejects_underblinded_hid (spec : LinearProjectionSpec)
    (hHid : spec.sec = .hid) (hUnder : spec.maskNullity < spec.projRank) :
    checkLinearProjectionSecrecy spec = false := by
  unfold checkLinearProjectionSecrecy
  rw [hHid]
  simp only [decide_eq_false_iff_not]
  omega

theorem checkLinearProjectionSecrecy_hid_iff (spec : LinearProjectionSpec)
    (hHid : spec.sec = .hid) :
    checkLinearProjectionSecrecy spec = true ↔ spec.projRank ≤ spec.maskNullity := by
  unfold checkLinearProjectionSecrecy
  rw [hHid]
  simp only [decide_eq_true_eq]

/-- Unmasked rank-`n` identity projection matrix applied to witness `w : Fin n → R`. -/
@[expose] def identityProjection {R : Type u} (C : CommRingModel R) {n : Nat}
    (w : Fin n → R) : Fin n → R :=
  fun i => finSum C (fun j : Fin n => C.mul (if i = j then C.one else C.zero) (w j))

theorem identityProjection_eq_self {R : Type u} (C : CommRingModel R) {n : Nat}
    (w : Fin n → R) :
    identityProjection C w = w := by
  funext i
  unfold identityProjection
  have hPt : (fun j : Fin n => C.mul (if i = j then C.one else C.zero) (w j)) =
      (fun j : Fin n => if j = i then w j else C.zero) := by
    funext j
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte, C.one_mul]
    · have hij : i ≠ j := fun h => hji h.symm
      simp only [hji, hij, ↓reduceIte, C.zero_mul]
  rw [hPt, finSum_delta C i w]

/-- **Unblinded Identity Projection Witness-Leakage Theorem (`unblinded_identity_projection_leaks_hid_witness`):**
An unmasked (`maskNullity = 0`) rank-`n` (`n > 0`) linear projection uniquely reveals every distinct
secret witness `w₁ ≠ w₂` (`identityProjection C w₁ ≠ identityProjection C w₂`), and is statically
rejected by `checkLinearProjectionSecrecy` whenever `sec = .hid`. -/
theorem unblinded_identity_projection_leaks_hid_witness {R : Type u} (C : CommRingModel R)
    {n : Nat} (hn : 0 < n) (w₁ w₂ : Fin n → R) (hDiff : w₁ ≠ w₂) :
    identityProjection C w₁ ≠ identityProjection C w₂ ∧
    checkLinearProjectionSecrecy { sec := .hid, projRank := n, maskNullity := 0 } = false := by
  refine ⟨?_, ?_⟩
  · rw [identityProjection_eq_self C w₁, identityProjection_eq_self C w₂]
    exact hDiff
  · exact checkLinearProjectionSecrecy_rejects_underblinded_hid
      { sec := .hid, projRank := n, maskNullity := 0 } rfl hn

/-! ## 5. Gadget-Decomposition Guard, Zero-MPC-Keccak Encoding, & 60 Hz Ajtai Delta Accumulator -/

/-- 2-adic NTT prime modulus $p_{61,\mathrm{NTT}} = 2^{61} - 2^{54} + 1$ used in `WHIR`/`Ring71`
(2-adicity $2^{54}$, strictly distinct from Mersenne $M_{61} = 2^{61} - 1$). -/
@[expose] def p61NttMod : Nat := Nat.pow 2 61 - Nat.pow 2 54 + 1

/-- Mersenne prime modulus $M_{61} = 2^{61} - 1$ (non-NTT Mersenne reference). -/
@[expose] def m61Mod : Nat := Nat.pow 2 61 - 1

/-- Default 61-bit NTT modulus alias (`p61Mod := p61NttMod`). -/
abbrev p61Mod : Nat := p61NttMod

/-- Exact 2-adicity and separation of `p61NttMod` from Mersenne `m61Mod`. -/
theorem p61NttMod_two_adicity_54 :
    (p61NttMod - 1) % Nat.pow 2 54 = 0 ∧ p61NttMod < m61Mod := by
  decide

/-- Worst-case undecomposed multi-round folding norm growth `B_in * (2 * B_op)^R` across `R`
folding rounds without base-`b` gadget decomposition. -/
@[expose] def undecomposedFoldingNorm (bIn bOp R : Nat) : Nat :=
  bIn * Nat.pow (2 * bOp) R

/-- **`PikkuFold` Undecomposed Norm-Overflow Guard (`pikku_undecomposed_norm_overflow_at_r8`):**
At operator expansion `B_op = 24` and 16-bit initial witness norm `B_in = 2^16`:
- Through `R = 4` rounds, `2 * B_in * 48^4 < p_61` stays within the extraction slack;
- By `R = 8` rounds, `2 * B_in * 48^8 > p_61` overflows `p_61` (and even starting from `B_in = 1`,
  `48^11 > p_61`), mandating base-`b` gadget decomposition past `R = 4` rounds. -/
theorem pikku_undecomposed_norm_overflow_at_r8 :
    2 * undecomposedFoldingNorm (Nat.pow 2 16) 24 4 < p61Mod ∧
    p61Mod < 2 * undecomposedFoldingNorm (Nat.pow 2 16) 24 8 ∧
    p61Mod < undecomposedFoldingNorm 1 24 11 := by
  decide

/-- Base-`b` unsigned `ℓ`-limb gadget decomposition (`[x mod b, (x / b) mod b, ...]`). -/
@[expose] def gadgetDecomposeNat (b : Nat) : (ℓ : Nat) → Nat → (Fin ℓ → Nat)
  | 0, _ => fun i => Fin.elim0 i
  | ℓ + 1, x => consFin (x % b) (gadgetDecomposeNat b ℓ (x / b))

/-- Reconstruct a natural number from its `ℓ` base-`b` gadget limbs `∑_{i < ℓ} limbs i * b^i`. -/
@[expose] def gadgetReconstructNat (b : Nat) : {ℓ : Nat} → (Fin ℓ → Nat) → Nat
  | 0, _ => 0
  | _ + 1, limbs => headFin limbs + b * gadgetReconstructNat b (tailFin limbs)

theorem gadgetDecomposeNat_reconstruct (b : Nat) (hb : 0 < b) :
    (ℓ : Nat) → (x : Nat) → x < Nat.pow b ℓ →
      gadgetReconstructNat b (gadgetDecomposeNat b ℓ x) = x
  | 0, x, hx => by
    have h1 : Nat.pow b 0 = 1 := rfl
    rw [h1] at hx
    unfold gadgetReconstructNat
    omega
  | ℓ + 1, x, hx => by
    unfold gadgetDecomposeNat gadgetReconstructNat
    change x % b + b * gadgetReconstructNat b (gadgetDecomposeNat b ℓ (x / b)) = x
    have hDivLt : x / b < Nat.pow b ℓ := by
      rw [Nat.div_lt_iff_lt_mul hb]
      have hPow : Nat.pow b (ℓ + 1) = Nat.pow b ℓ * b := Nat.pow_succ b ℓ
      omega
    rw [gadgetDecomposeNat_reconstruct b hb ℓ (x / b) hDivLt]
    have hMod := Nat.div_add_mod x b
    omega

theorem gadgetDecomposeNat_limb_lt (b : Nat) (hb : 0 < b) :
    (ℓ : Nat) → (x : Nat) → (i : Fin ℓ) → gadgetDecomposeNat b ℓ x i < b
  | 0, _, i => Fin.elim0 i
  | _ + 1, x, ⟨0, _⟩ => Nat.mod_lt x hb
  | ℓ + 1, x, ⟨k + 1, hk⟩ =>
    gadgetDecomposeNat_limb_lt b hb ℓ (x / b) ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- **Base-`b` Gadget Decomposition Linear Norm Reset (`gadgetDecompose_resets_norm_linear`):**
When each folding round decomposes witnesses into balanced base-`b` limbs bounded by `b / 2`
(`vecInfNorm ≤ b / 2`), folding `K` decomposed limbs with operator expansion `B_op` keeps the
per-round norm bounded linearly by `b / 2 + (K - 1) * (B_op * (b / 2))`—independent of the total
round count `R`, eliminating exponential `(2 * B_op)^R` blowup. -/
theorem gadgetDecompose_resets_norm_linear {n d b K B_op : Nat}
    (w0 : Fin n → NegacyclicElem d)
    (cs : Fin (K - 1) → NegacyclicElem d)
    (ws : Fin (K - 1) → (Fin n → NegacyclicElem d))
    (hw0 : vecInfNorm w0 ≤ b / 2)
    (hws : ∀ j : Fin (K - 1), vecInfNorm (ws j) ≤ b / 2)
    (hop : ∀ (j : Fin (K - 1)) (i : Fin n),
      infNorm (negacyclicMul (cs j) (ws j i)) ≤ B_op * infNorm (ws j i)) :
    vecInfNorm (foldWitnessVec w0 (K - 1) cs ws) ≤ (b / 2) + (K - 1) * (B_op * (b / 2)) :=
  normGraded_k_fold_bound w0 cs ws hw0 hws hop

/-- Pointwise vector addition over any `CommRingModel R`. -/
@[expose] def vecAddR {R : Type u} (C : CommRingModel R) {n : Nat}
    (u v : Fin n → R) : Fin n → R :=
  fun i => C.add (u i) (v i)

/-- Linear error-correcting code encoder `G · v` (e.g. LCH Reed–Solomon over `GF(2^64)`). -/
@[expose] def encodeLinear {R : Type u} (C : CommRingModel R) {n m : Nat}
    (G : Fin m → Fin n → R) (v : Fin n → R) : Fin m → R :=
  matVecMul C G v

theorem encodeLinear_add {R : Type u} (C : CommRingModel R) {n m : Nat}
    (G : Fin m → Fin n → R) (u v : Fin n → R) :
    encodeLinear C G (vecAddR C u v) = vecAddR C (encodeLinear C G u) (encodeLinear C G v) := by
  funext row
  unfold encodeLinear matVecMul vecAddR
  have hPt : (fun j : Fin n => C.mul (G row j) (C.add (u j) (v j))) =
      (fun j : Fin n => C.add (C.mul (G row j) (u j)) (C.mul (G row j) (v j))) := by
    funext j
    exact C.left_distrib (G row j) (u j) (v j)
  rw [hPt, finSum_add C]

/-- **Zero-MPC-Keccak Collaborative Linear Encoding (`zeroMpcKeccak_f2_linear_share_encode`):**
Over any `CommRingModel R` (in particular char-2 `GF(2^64)` / `GF(2^192)`), encoding the combined
masked shares `(w₁ + r₁) + (w₂ + r₂)` equals adding each MPC seat's locally encoded masked share
`encodeLinear G (w₁ + r₁) + encodeLinear G (w₂ + r₂)` (`0` MPC gates for RS/Merkle encoding!). -/
theorem zeroMpcKeccak_f2_linear_share_encode {R : Type u} (C : CommRingModel R) {n m : Nat}
    (G : Fin m → Fin n → R) (w₁ r₁ w₂ r₂ : Fin n → R) :
    encodeLinear C G (vecAddR C (vecAddR C w₁ r₁) (vecAddR C w₂ r₂)) =
      vecAddR C (encodeLinear C G (vecAddR C w₁ r₁)) (encodeLinear C G (vecAddR C w₂ r₂)) :=
  encodeLinear_add C G (vecAddR C w₁ r₁) (vecAddR C w₂ r₂)

/-- Characteristic-2 predicate `IsCharTwo C := ∀ x, x + x = 0`. -/
@[expose] def IsCharTwo {R : Type u} (C : CommRingModel R) : Prop :=
  ∀ x : R, C.add x x = C.zero

/-- Closed non-schematic witness inhabiting `IsCharTwo` on `GF(2)`. -/
theorem isCharTwo_gf2_witness : IsCharTwo gf2RingModel := by
  intro x
  cases x <;> rfl

/-- Over any characteristic-2 ring, a shared PRSS/VOLE mask `r` cancels identically after local
share encoding (`encode(w₁ ⊕ r) ⊕ encode(w₂ ⊕ r) = encode(w₁ ⊕ w₂)`). -/
theorem zeroMpcKeccak_f2_shared_mask_cancels {R : Type u} (C : CommRingModel R) {n m : Nat}
    (hChar2 : IsCharTwo C) (G : Fin m → Fin n → R) (w₁ w₂ r : Fin n → R) :
    vecAddR C (encodeLinear C G (vecAddR C w₁ r)) (encodeLinear C G (vecAddR C w₂ r)) =
      encodeLinear C G (vecAddR C w₁ w₂) := by
  rw [← encodeLinear_add C G (vecAddR C w₁ r) (vecAddR C w₂ r)]
  refine congrArg (encodeLinear C G) ?_
  funext j
  unfold vecAddR
  rw [C.add_four_interchange (w₁ j) (w₂ j) (r j) (r j), hChar2 (r j), C.add_zero]

/-- Frame-delta Ajtai accumulator: sum of `F` reactive frames of `payPerSupportAjtai` updates
over `Int`, returning the running commitment state. -/
@[expose] def ajtaiDeltaAccum {m : Nat} (cols : Nat → Fin m → Int) :
    List (List Nat) → Fin m → Int
  | [] => fun _ => 0
  | frame :: rest => fun i =>
      payPerSupportAjtai intRingModel cols frame i + ajtaiDeltaAccum cols rest i

private theorem payPerSupportAjtai_int_norm_le {m B_col : Nat}
    (cols : Nat → Fin m → Int)
    (hCol : ∀ idx : Nat, ∀ i : Fin m, (cols idx i).natAbs ≤ B_col) :
    (support : List Nat) → (i : Fin m) →
      (payPerSupportAjtai intRingModel cols support i).natAbs ≤ support.length * B_col
  | [], _ => by simp only [payPerSupportAjtai, intRingModel, List.length_nil, Nat.zero_mul, Int.natAbs_zero, Nat.le_refl]
  | idx :: rest, i => by
    change (cols idx i + payPerSupportAjtai intRingModel cols rest i).natAbs ≤
      (rest.length + 1) * B_col
    have h1 := Int.natAbs_add_le (cols idx i) (payPerSupportAjtai intRingModel cols rest i)
    have h2 := hCol idx i
    have h3 := payPerSupportAjtai_int_norm_le cols hCol rest i
    have h4 : (rest.length + 1) * B_col = rest.length * B_col + B_col := Nat.succ_mul rest.length B_col
    omega

/-- **Multi-Frame `payPerSupportAjtai` Delta Accumulator Norm Bound (`ajtai_delta_accum_norm_bound`):**
Across `frames` reactive frames each touching at most `W` scattered `Umem` words with per-update
column norm `≤ B_word`, every accumulated commitment coordinate satisfies
`|acc(i)| ≤ frames.length * W * B_word`. -/
theorem ajtai_delta_accum_norm_bound {m W B_word : Nat}
    (cols : Nat → Fin m → Int)
    (hCol : ∀ idx : Nat, ∀ i : Fin m, (cols idx i).natAbs ≤ B_word) :
    (frames : List (List Nat)) →
    (hFrameLen : ∀ f ∈ frames, f.length ≤ W) →
    (i : Fin m) →
      (ajtaiDeltaAccum cols frames i).natAbs ≤ frames.length * (W * B_word)
  | [], _, _ => by simp only [ajtaiDeltaAccum, List.length_nil, Nat.zero_mul, Int.natAbs_zero, Nat.le_refl]
  | frame :: rest, hLen, i => by
    change (payPerSupportAjtai intRingModel cols frame i + ajtaiDeltaAccum cols rest i).natAbs ≤
      (rest.length + 1) * (W * B_word)
    have hF := payPerSupportAjtai_int_norm_le cols hCol frame i
    have hFLen : frame.length ≤ W := hLen frame (.head _)
    have hFBound : frame.length * B_word ≤ W * B_word := Nat.mul_le_mul_right B_word hFLen
    have hRest := ajtai_delta_accum_norm_bound cols hCol rest (fun f hf => hLen f (.tail _ hf)) i
    have hAdd := Int.natAbs_add_le (payPerSupportAjtai intRingModel cols frame i) (ajtaiDeltaAccum cols rest i)
    have hSucc : (rest.length + 1) * (W * B_word) = rest.length * (W * B_word) + W * B_word :=
      Nat.succ_mul rest.length (W * B_word)
    omega

/-- **60 Hz 10-Minute (`36,000` Frames × `64` Words) Ajtai Delta Safety (`ajtai_60hz_delta_accum_safe_36000_frames`):**
At `60 Hz` for `10` full minutes (`36,000` frames) updating `64` scattered 32-bit `Umem` word limbs
per frame (`B_word = 2^32`), the accumulated `payPerSupportAjtai` delta norm stays strictly below
`p61NttMod / 2` with zero wraparound (more than `100×` slack before epoch `BinPcs` flush). -/
theorem ajtai_60hz_delta_accum_safe_36000_frames :
    36000 * (64 * Nat.pow 2 32) < p61NttMod / 2 := by
  decide

/-! ## 6. Folded 88-Ring Leftover-Hash `Whiteout` Dual-Anchor Privacy -/

/-- Configuration for folded 88-ring leftover-hash `Whiteout` dual-anchor privacy. -/
structure WhiteoutDualAnchorConfig where
  saltRings      : Nat := 88
  ringBits       : Nat := 61
  targetStatBits : Nat := 128
  commitBits     : Nat := 256
  deriving DecidableEq, Repr, Inhabited

/-- Total min-entropy bits supplied by `saltRings` independent `ringBits`-bit salt rings. -/
@[expose] def WhiteoutDualAnchorConfig.totalSaltBits (cfg : WhiteoutDualAnchorConfig) : Nat :=
  cfg.saltRings * cfg.ringBits

/-- Folded inner-product salt blinding `∑_{j < m} h_j * salts_j` over any `CommRingModel R`. -/
@[expose] def foldSaltRings {R : Type u} (C : CommRingModel R) {m : Nat}
    (h : Fin m → R) (salts : Fin m → R) : R :=
  finSum C (fun j : Fin m => C.mul (h j) (salts j))

/-- Linearity of `foldSaltRings` with respect to additive salt shifts. -/
theorem foldSaltRings_add {R : Type u} (C : CommRingModel R) {m : Nat}
    (h s₁ s₂ : Fin m → R) :
    foldSaltRings C h (fun j => C.add (s₁ j) (s₂ j)) =
      C.add (foldSaltRings C h s₁) (foldSaltRings C h s₂) := by
  unfold foldSaltRings
  have hPt : (fun j : Fin m => C.mul (h j) (C.add (s₁ j) (s₂ j))) =
      (fun j : Fin m => C.add (C.mul (h j) (s₁ j)) (C.mul (h j) (s₂ j))) := by
    funext j; exact C.left_distrib (h j) (s₁ j) (s₂ j)
  rw [hPt, finSum_add C]

/-- Homogeneity of `foldSaltRings` under scalar multiplication. -/
theorem foldSaltRings_scale {R : Type u} (C : CommRingModel R) {m : Nat}
    (c : R) (h s : Fin m → R) :
    foldSaltRings C h (fun j => C.mul c (s j)) = C.mul c (foldSaltRings C h s) := by
  unfold foldSaltRings
  rw [mul_finSum C c]
  refine congrArg (finSum C) ?_
  funext j
  rw [← C.mul_assoc (h j) c (s j), C.mul_comm (h j) c, C.mul_assoc c (h j) (s j)]

/-- Dual-anchor blinded response `w + foldSaltRings C h salts`. -/
@[expose] def dualAnchorBlind {R : Type u} (C : CommRingModel R) {m : Nat}
    (h : Fin m → R) (w : R) (salts : Fin m → R) : R :=
  C.add w (foldSaltRings C h salts)

/-- Single-anchor Toeplitz/inner-product salt shift at an invertible coordinate `k : Fin m`
mapping `salts ↦ salts + (h_k^{-1} (w₁ - w₂)) · e_k`. -/
@[expose] def dualAnchorShift {R : Type u} (C : CommRingModel R) {m : Nat}
    (k : Fin m) (hInv w₁ w₂ : R) (salts : Fin m → R) : Fin m → R :=
  fun j => if j = k then C.add (salts j) (C.mul hInv (ringSub C w₁ w₂)) else salts j

private theorem ringSub_add_rev {R : Type u} (C : CommRingModel R) (a b : R) :
    C.add (ringSub C a b) (ringSub C b a) = C.zero := by
  unfold ringSub Aurora.Prelude.CommRingModel.ringSub
  rw [C.add_assoc a (C.neg b), ← C.add_assoc (C.neg b) b (C.neg a),
      C.add_left_neg b, C.zero_add, C.add_right_neg a]

/-- **Folded `Whiteout` Dual-Anchor Shift Bijection (`whiteout_dualAnchor_shift_bijection`):**
Whenever any ring coordinate `h k` is invertible (`h k * hInv = 1`), the coordinate salt shift
`dualAnchorShift C k hInv w₁ w₂` is an exact two-sided bijection on salt vectors that cancels the
witness difference `w₁ - w₂` identically:
`dualAnchorBlind C h w₂ (shift salts) = dualAnchorBlind C h w₁ salts`. -/
theorem whiteout_dualAnchor_shift_bijection {R : Type u} (C : CommRingModel R) {m : Nat}
    (h : Fin m → R) (k : Fin m) (hInv : R) (hUnit : C.mul (h k) hInv = C.one)
    (w₁ w₂ : R) :
    let fwd := dualAnchorShift C k hInv w₁ w₂
    let bwd := dualAnchorShift C k hInv w₂ w₁
    (∀ salts : Fin m → R, dualAnchorBlind C h w₂ (fwd salts) = dualAnchorBlind C h w₁ salts) ∧
    (∀ salts : Fin m → R, bwd (fwd salts) = salts ∧ fwd (bwd salts) = salts) := by
  intro fwd bwd
  have hShiftFold : ∀ (a b : R) (salts : Fin m → R),
      foldSaltRings C h (dualAnchorShift C k hInv a b salts) =
        C.add (foldSaltRings C h salts) (ringSub C a b) := by
    intro a b salts
    have hDecomp : dualAnchorShift C k hInv a b salts =
        fun j => C.add (salts j) (if j = k then C.mul hInv (ringSub C a b) else C.zero) := by
      funext j
      unfold dualAnchorShift
      by_cases hj : j = k
      · simp only [hj, ↓reduceIte]
      · simp only [hj, ↓reduceIte, C.add_zero]
    rw [hDecomp, foldSaltRings_add C h]
    congr 1
    unfold foldSaltRings
    have hDelta : (fun j : Fin m =>
        C.mul (h j) (if j = k then C.mul hInv (ringSub C a b) else C.zero)) =
        (fun j : Fin m => if j = k then ringSub C a b else C.zero) := by
      funext j
      by_cases hj : j = k
      · subst hj
        simp only [↓reduceIte, ← C.mul_assoc, hUnit, C.one_mul]
      · simp only [hj, ↓reduceIte, C.mul_zero]
    rw [hDelta, finSum_delta C k (fun _ => ringSub C a b)]
  refine ⟨?_, ?_⟩
  · intro salts
    unfold dualAnchorBlind fwd
    rw [hShiftFold w₁ w₂ salts, ← C.add_assoc, C.add_comm w₂ (foldSaltRings C h salts),
        C.add_assoc (foldSaltRings C h salts) w₂ (ringSub C w₁ w₂)]
    have hCancel : C.add w₂ (ringSub C w₁ w₂) = w₁ := by
      unfold ringSub Aurora.Prelude.CommRingModel.ringSub
      rw [C.add_comm w₂ _, C.add_assoc, C.add_left_neg, C.add_zero]
    rw [hCancel, C.add_comm]
  · intro salts
    constructor
    · funext j
      unfold bwd fwd dualAnchorShift
      by_cases hj : j = k
      · simp only [hj, ↓reduceIte, C.add_assoc, ← C.left_distrib, ringSub_add_rev, C.mul_zero, C.add_zero]
      · simp only [hj, ↓reduceIte]
    · funext j
      unfold bwd fwd dualAnchorShift
      by_cases hj : j = k
      · simp only [hj, ↓reduceIte, C.add_assoc, ← C.left_distrib, ringSub_add_rev, C.mul_zero, C.add_zero]
      · simp only [hj, ↓reduceIte]

/-- **88-Ring Leftover-Hash Entropy Surplus (`whiteout_88ring_leftover_entropy_surplus`):**
With `88` independent `61`-bit salt rings (`5,368` bits of min-entropy), the leftover-hash
entropy budget strictly clears `2 * 128 + 256 = 512` bits (`88 * 61 ≥ 2 * 128 + 256`) with
`4,856` bits of surplus headroom for `Whiteout` dual-anchor statistical hiding. -/
theorem whiteout_88ring_leftover_entropy_surplus :
    let cfg : WhiteoutDualAnchorConfig :=
      { saltRings := 88, ringBits := 61, targetStatBits := 128, commitBits := 256 }
    2 * cfg.targetStatBits + cfg.commitBits ≤ cfg.totalSaltBits ∧
    cfg.totalSaltBits = 5368 ∧
    88 * 61 ≥ 2 * 128 + 256 := by
  decide

/-- Closed concrete dual-anchor shift-bijection witness over `zmod4RingModel` (`m = 2`, invertible
anchor `h 0 = 3`, inverse `3`, cancelling witness difference `2 - 1`). -/
theorem whiteout_dualAnchor_zmod4_witness :
    let h : Fin 2 → Fin 4 := fun i => if i.val = 0 then ⟨3, by decide⟩ else ⟨2, by decide⟩
    let salts : Fin 2 → Fin 4 := fun i => if i.val = 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩
    let shifted := dualAnchorShift zmod4RingModel ⟨0, by decide⟩ ⟨3, by decide⟩
      ⟨2, by decide⟩ ⟨1, by decide⟩ salts
    dualAnchorBlind zmod4RingModel h ⟨1, by decide⟩ shifted =
      dualAnchorBlind zmod4RingModel h ⟨2, by decide⟩ salts :=
  (whiteout_dualAnchor_shift_bijection zmod4RingModel
    (fun i => if i.val = 0 then ⟨3, by decide⟩ else ⟨2, by decide⟩)
    ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide) ⟨2, by decide⟩ ⟨1, by decide⟩).1 _

end Aurora.Proof.LatticeBackends

end
