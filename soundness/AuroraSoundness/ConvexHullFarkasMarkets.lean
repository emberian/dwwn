module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Aurora.Protocol.Markets.PolytopeClearing
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Tactic.FieldSimp
public import Aurora.Protocol.Markets.SplineHull

/-!
# Prices, collateral and separating portfolios

The finite alternative is algebraic, so a rational feasibility problem
has a rational certificate or a rational separating portfolio. For a
compact set of real payoff vectors we obtain a finite support bound
before applying strict separation. Cash is tradable in either direction.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace AuroraSoundness.Markets

section Algebraic

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {ι E : Type} [AddCommGroup E] [Module K E]

private theorem eval_nonneg (s : Finset ι) (a : ι → E) (w : ι → K)
    (hw : ∀ i ∈ s, 0 ≤ w i) (L : E →ₗ[K] K) (hL : ∀ i ∈ s, 0 ≤ L (a i)) :
    0 ≤ L (∑ i ∈ s, w i • a i) := by
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (hL i hi)

/-- Project away one ray. If the lifted representation uses a negative
coefficient on that ray, every separator for the old cone is already
positive on the new ray. In that case the old cone alone suffices. -/
private theorem farkasOn (s : Finset ι) :
    ∀ {V : Type} [AddCommGroup V] [Module K V] (a : ι → V) (p : V),
      (∀ L : V →ₗ[K] K, (∀ i ∈ s, 0 ≤ L (a i)) → 0 ≤ L p) →
      ∃ w : ι → K, (∀ i ∈ s, 0 ≤ w i) ∧ ∑ i ∈ s, w i • a i = p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro V _ _ a p hp
    refine ⟨fun _ => 0, fun _ _ => le_rfl, ?_⟩
    rw [Finset.sum_empty, eq_comm, ← Module.forall_dual_apply_eq_zero_iff K]
    intro L
    refine le_antisymm ?_ (hp L (by simp))
    exact neg_nonneg.mp (show 0 ≤ -L p from hp (-L) (by simp))
  | @insert i s hi ih =>
    intro V _ _ a p hp
    have extend (w : ι → K) (hw : ∀ j ∈ s, 0 ≤ w j)
        (t : K) (ht : 0 ≤ t) (he : t • a i + ∑ j ∈ s, w j • a j = p) :
        ∃ v : ι → K, (∀ j ∈ insert i s, 0 ≤ v j) ∧ ∑ j ∈ insert i s, v j • a j = p := by
      refine ⟨fun j => if j = i then t else w j, ?_, ?_⟩
      · intro j hj
        change 0 ≤ if j = i then t else w j
        split
        · exact ht
        · rename_i h
          exact hw j ((Finset.mem_insert.mp hj).resolve_left h)
      · dsimp only
        rw [Finset.sum_insert hi, ite_eq_left rfl]
        refine Eq.trans (congrArg (t • a i + ·) ?_) he
        exact Finset.sum_congr rfl fun j hj => by
          rw [ite_eq_right (show j ≠ i by rintro rfl; contradiction)]
    let U := Submodule.span K ({a i} : Set V)
    have hzero : U.mkQ (a i) = 0 := by
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact Submodule.mem_span_singleton_self _
    obtain ⟨w, hw, hq⟩ := ih (fun j => U.mkQ (a j)) (U.mkQ p) (by
      intro L hL
      apply hp (L.comp U.mkQ)
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · simp only [LinearMap.comp_apply, hzero, map_zero, le_refl]
      · exact hL j h)
    have hmem : p - ∑ j ∈ s, w j • a j ∈ U := by
      rw [← Submodule.ker_mkQ U, LinearMap.mem_ker, map_sub, map_sum]
      simp only [map_smul, hq, sub_self]
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
    have he := eq_sub_iff_add_eq.mp ht
    rcases le_or_gt 0 t with h | h
    · exact extend w hw t h he
    have hprev : ∀ L : V →ₗ[K] K, (∀ j ∈ s, 0 ≤ L (a j)) → 0 ≤ L p := by
      intro L hL
      rcases le_or_gt 0 (L (a i)) with ha | ha
      · exact hp L (by simpa only [Finset.forall_mem_insert] using And.intro ha hL)
      · rw [← he, map_add, map_smul, smul_eq_mul]
        exact add_nonneg (mul_nonneg_of_nonpos_of_nonpos h.le ha.le)
          (eval_nonneg s a w hw L hL)
    obtain ⟨v, hv, hvp⟩ := ih a p hprev
    exact extend v hv 0 le_rfl (by rw [zero_smul, zero_add, hvp])

/-- Farkas' lemma over an arbitrary linearly ordered field. A negative
linear test on the target that is nonnegative on all generators exists
exactly when no nonnegative combination can represent the target. -/
theorem farkas [Fintype ι] (a : ι → E) (p : E) :
    (∃ w : ι → K, (∀ i, 0 ≤ w i) ∧ ∑ i, w i • a i = p) ↔
      ∀ L : E →ₗ[K] K, (∀ i, 0 ≤ L (a i)) → 0 ≤ L p := by
  constructor
  · rintro ⟨w, hw, rfl⟩ L hL
    exact eval_nonneg _ a w (fun i _ => hw i) L (fun i _ => hL i)
  · intro h
    obtain ⟨w, hw, he⟩ := farkasOn (K := K) Finset.univ a p
      (fun L hL => h L fun i => hL i (Finset.mem_univ i))
    exact ⟨w, fun i => hw i (Finset.mem_univ i), he⟩

/-- A portfolio is a signed linear combination of claims plus a cash
position. Payoff and entry price use exactly the same portfolio. -/
def NoDutchBook (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {E : Type} [AddCommGroup E] [Module K E] (s : Set E) (p : E) : Prop :=
  ∀ (L : E →ₗ[K] K) (cash : K), (∀ y ∈ s, 0 ≤ L y + cash) → 0 ≤ L p + cash

theorem noDutchBook_of_mem {s : Set E} {p : E} (h : p ∈ convexHull K s) :
    NoDutchBook K s p := by
  intro L cash hL
  have ht : s ⊆ {z | -cash ≤ L z} := by
    intro y hy
    change -cash ≤ L y
    linarith [hL y hy]
  have hp : -cash ≤ L p := convexHull_min ht (convex_halfSpace_ge L.isLinear _) h
  linarith

/-- The extra coordinate prices the unit cash claim. This gives both
directions for a finite binary book, including exact rational quotes. -/
theorem finite_noDutchBook_iff [Fintype ι] (a : ι → E) (p : E) :
    NoDutchBook K (Set.range a) p ↔ p ∈ convexHull K (Set.range a) := by
  refine ⟨fun h => ?_, noDutchBook_of_mem⟩
  have hh : ∀ L : E × K →ₗ[K] K, (∀ i, 0 ≤ L (a i, 1)) → 0 ≤ L (p, 1) := by
    intro L hL
    have eval (x : E) :
        (L.comp (LinearMap.inl K E K)) x + L (0, 1) = L (x, 1) := by
      change L (x, 0) + L (0, 1) = L (x, 1)
      rw [← map_add]
      simp
    rw [← eval]
    apply h
    rintro _ ⟨i, rfl⟩
    rw [eval]
    exact hL i
  obtain ⟨w, hw, he⟩ := (farkas (K := K) (fun i => (a i, (1 : K))) (p, 1)).mpr hh
  refine mem_convexHull_of_exists_fintype w a hw ?_ (fun i => Set.mem_range_self i) ?_
  · simpa only [map_sum, map_smul, LinearMap.snd_apply, smul_eq_mul, mul_one] using
      congrArg (LinearMap.snd K E K) he
  · simpa only [map_sum, map_smul, LinearMap.fst_apply] using
      congrArg (LinearMap.fst K E K) he

/-- A support of at most d+1 actual outcome vectors, where d is the
*affine* dimension, with positive masses and exact first moment. -/
def SparsePrice (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {E : Type} [AddCommGroup E] [Module K E] (s : Set E) (p : E) : Prop :=
  ∃ n : ℕ, n ≤ Module.finrank K (vectorSpan K s) + 1 ∧ ∃ (z : Fin n → s) (w : Fin n → K),
    (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • (z i : E) = p

theorem caratheodory [FiniteDimensional K E] (s : Set E) (p : E) :
    p ∈ convexHull K s ↔ SparsePrice K s p := by
  constructor
  · intro h
    obtain ⟨I, inst, z, w, hz, ha, hw, hw1, he⟩ := eq_pos_convex_span_of_mem_convexHull h
    let e := (Fintype.equivFin I).symm
    refine ⟨Fintype.card I, ha.card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_mono (vectorSpan_mono K hz)) 1),
      fun i => ⟨z (e i), hz (Set.mem_range_self _)⟩, fun i => w (e i),
      fun i => hw (e i), (e.sum_comp w).trans hw1, ?_⟩
    exact (e.sum_comp fun i => w i • z i).trans he
  · rintro ⟨n, _, z, w, hw, hw1, he⟩
    exact mem_convexHull_of_exists_fintype w (fun i => (z i : E))
      (fun i => (hw i).le) hw1 (fun i => (z i).property) he

theorem finite_noDutchBook_iff_sparse [FiniteDimensional K E] [Fintype ι] (a : ι → E) (p : E) :
    NoDutchBook K (Set.range a) p ↔ SparsePrice K (Set.range a) p :=
  (finite_noDutchBook_iff a p).trans (caratheodory _ _)

end Algebraic

section Compact

variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- Compactness of the *actual* convex hull, by a finite union of
compact images. No passage to a closure of attainable prices. -/
theorem compact_price_hull {s : Set E} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  classical
  let : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let mix (n : ℕ) (v : (Fin n → s) × Convexity.StdSimplex ℝ (Fin n)) : E :=
    ∑ i, v.2.weights i • (v.1 i : E)
  have eq : convexHull ℝ s = ⋃ n ∈ Set.Iic (Module.finrank ℝ (vectorSpan ℝ s) + 1), Set.range (mix n) := by
    ext p
    constructor
    · intro hp
      obtain ⟨n, hn, z, w, hw, hw1, he⟩ := (caratheodory _ _).mp hp
      let u : Convexity.StdSimplex ℝ (Fin n) :=
        { weights := Finsupp.equivFunOnFinite.symm w
          nonneg i := by simpa using (hw i).le
          total := by simpa [Finsupp.sum_fintype] using hw1 }
      refine Set.mem_iUnion₂.mpr ⟨n, hn, (z, u), ?_⟩
      simpa [mix, u] using he
    · intro hp
      obtain ⟨n, _, ⟨z, u⟩, rfl⟩ := Set.mem_iUnion₂.mp hp
      exact mem_convexHull_of_exists_fintype u.weights (fun i => (z i : E))
        u.weights_nonneg u.total_of_fintype (fun i => (z i).property) rfl
  rw [eq]
  refine (Set.finite_Iic _).isCompact_biUnion fun n _ => isCompact_range ?_
  unfold mix
  fun_prop

variable [T2Space E] [LocallyConvexSpace ℝ E]

/-- An off-hull quote admits a strictly profitable affine trade even
when the payoff set is infinite. Strong separation supplies both the
signed portfolio and its cash position. -/
theorem compact_noDutchBook_iff {s : Set E} (hs : IsCompact s) (p : E) :
    NoDutchBook ℝ s p ↔ p ∈ convexHull ℝ s := by
  refine ⟨fun h => ?_, noDutchBook_of_mem⟩
  by_contra hne
  obtain ⟨L, u, hlt, hgt⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ s) (compact_price_hull hs).isClosed hne
  have bad : 0 ≤ L p + -u := h L.toLinearMap (-u) fun y hy => by
    change 0 ≤ L y + -u
    linarith [hgt y (subset_convexHull ℝ s hy)]
  linarith

theorem compact_noDutchBook_iff_sparse {s : Set E} (hs : IsCompact s) (p : E) :
    NoDutchBook ℝ s p ↔ SparsePrice ℝ s p :=
  (compact_noDutchBook_iff hs p).trans (caratheodory s p)

end Compact

section Spline

open Aurora.Protocol.Markets

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Homogeneous Bernstein polynomial. Both prices and payoffs below
use the executable unit 1/d^p. A real outcome x represents x/d. -/
def bernstein (d x : K) : ℕ → ℕ → K
  | 0, j => if j = 0 then 1 else 0
  | p+1, 0 => (d-x) * bernstein d x p 0
  | p+1, j+1 => x * bernstein d x p j + (d-x) * bernstein d x p (j+1)

/-- Agreement at every grid point, including the endpoints. -/
theorem bernstein_cast (p d x j : ℕ) (hx : x ≤ d) :
    bernstein (d : K) (x : K) p j = (bernsteinNumerator p d x j : K) := by
  induction p generalizing j with
  | zero => simp [bernstein, bernstein_zero]
  | succ p ih =>
    cases j with
    | zero => rw [bernstein, bernstein_succ_zero, Nat.cast_mul, Nat.cast_sub hx, ih]
    | succ j =>
      rw [bernstein, bernstein_succ_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub hx, ih, ih]

theorem bernstein_continuous (p j : ℕ) (d : ℝ) :
    Continuous (fun x : ℝ => bernstein d x p j) := by
  induction p generalizing j with
  | zero => exact continuous_const
  | succ p ih =>
    cases j with
    | zero => exact (continuous_const.sub continuous_id).mul (ih 0)
    | succ j =>
      exact (continuous_id.mul (ih j)).add ((continuous_const.sub continuous_id).mul (ih (j+1)))

def splinePrices (K : Type) [Field K] (c : BSplineHull) : Fin (c.degree + 1) → K :=
  fun j => (c.quote j.val : K)

def splineClaims (c : BSplineHull) (x : K) : Fin (c.degree + 1) → K :=
  fun j => bernstein (c.denominator : K) x c.degree j.val

def splineOutcomes (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c : BSplineHull) : Set (Fin (c.degree + 1) → K) :=
  splineClaims c '' Set.Icc (0 : K) (c.denominator : K)

omit [IsStrictOrderedRing K] in
private theorem bernstein_vanish (p j : ℕ) (d x : K) (h : p < j) :
    bernstein d x p j = 0 := by
  induction p generalizing j with
  | zero => simp [bernstein, Nat.ne_of_gt h]
  | succ p ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [bernstein, ih j (by omega), ih (j+1) (by omega), mul_zero, mul_zero, add_zero]

theorem bernstein_nonneg (p j : ℕ) {d x : K} (h : x ∈ Set.Icc 0 d) :
    0 ≤ bernstein d x p j := by
  induction p generalizing j with
  | zero => rw [bernstein]; split <;> simp
  | succ p ih =>
    cases j with
    | zero => exact mul_nonneg (sub_nonneg.mpr h.2) (ih 0)
    | succ j =>
      exact add_nonneg (mul_nonneg h.1 (ih j))
        (mul_nonneg (sub_nonneg.mpr h.2) (ih (j+1)))

omit [IsStrictOrderedRing K] in
/-- The continuous extension has the same total payout everywhere.
The missing high endpoint of each elevated row contributes zero. -/
theorem bernstein_total (p : ℕ) (d x : K) :
    ∑ j ∈ Finset.range (p+1), bernstein d x p j = d ^ p := by
  induction p with
  | zero => simp [bernstein]
  | succ p ih =>
    have tail : (∑ j ∈ Finset.range (p+1), bernstein d x p (j+1)) +
        bernstein d x p 0 = d ^ p := by
      rw [← Finset.sum_range_succ', Finset.sum_range_succ, ih,
        bernstein_vanish p (p+1) d x (by omega), add_zero]
    rw [Finset.sum_range_succ']
    simp only [bernstein, Finset.sum_add_distrib, ← Finset.mul_sum, ih]
    rw [add_assoc, ← mul_add, tail, pow_succ]
    ring

/-- A constant unit payoff consumes one affine dimension. Thus p+1
support points suffice, exactly the executable gate's support budget. -/
theorem spline_support_bound (c : BSplineHull) :
    Module.finrank K (vectorSpan K (splineOutcomes K c)) + 1 ≤ c.degree + 1 := by
  let total : (Fin (c.degree + 1) → K) →ₗ[K] K := ∑ i, LinearMap.proj i
  have fixed (y : Fin (c.degree + 1) → K) (hy : y ∈ splineOutcomes K c) :
      total y = (c.denominator : K) ^ c.degree := by
    obtain ⟨x, _, rfl⟩ := hy
    simp only [total, LinearMap.sum_apply, LinearMap.proj_apply, splineClaims]
    rw [← Finset.sum_range (bernstein (c.denominator : K) x c.degree)]
    exact bernstein_total _ _ _
  have hle : vectorSpan K (splineOutcomes K c) ≤ LinearMap.ker total := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    change total (u - v) = 0
    rw [map_sub, fixed u hu, fixed v hv, sub_self]
  have hne : LinearMap.ker total ≠ ⊤ := by
    intro he
    let y := fun i : Fin (c.degree+1) => if i = 0 then (1 : K) else 0
    have h : y ∈ LinearMap.ker total := by rw [he]; exact Submodule.mem_top
    have h0 : total y = 0 := h
    simp [total, y] at h0
  have lt := (Submodule.finrank_mono hle).trans_lt (Submodule.finrank_lt hne)
  rw [Module.finrank_fin_fun] at lt
  exact lt

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem cast_atoms (as : List SplineAtom) (f : SplineAtom → ℤ) :
    ((as.map f).sum : K) = ∑ i : Fin as.length, (f as[i.val] : K) := by
  rw [Int.cast_list_sum, List.map_map, ← List.ofFn_getElem_eq_map, Fin.sum_ofFn]
  rfl

/-- Normalize the positive integer multiplicities. Each atom lands on
the continuous curve itself. Duplicate support points retain their
multiplicity, including when the solver splits one mass across entries. -/
theorem checked_spline_mem_hull (c : BSplineHull) (ok : checkBSplineHullNoArbitrage c = true) :
    splinePrices K c ∈ convexHull K (splineOutcomes K c) := by
  obtain ⟨_, _, _, hm, valid, moments⟩ := bSplineHull_certified c ok
  let a := fun i : Fin c.atoms.length => c.atoms[i.val]
  let M := (c.mass : K)
  have hM : 0 < M := by
    change (0 : K) < (c.mass : K)
    exact_mod_cast (show (0 : ℤ) < c.mass from hm)
  have hx (i : Fin c.atoms.length) : (a i).x ≤ c.denominator :=
    (valid _ (List.getElem_mem i.isLt)).1
  let w := fun i => M⁻¹ * ((a i).weight : K)
  let z := fun i => splineClaims c ((a i).x : K)
  have mass : M = ∑ i, ((a i).weight : K) := by
    simpa only [Int.cast_natCast, M, a, BSplineHull.mass] using
      (cast_atoms (K := K) c.atoms (fun b => (b.weight : ℤ)))
  refine mem_convexHull_of_exists_fintype w z ?_ ?_ ?_ ?_
  · intro i
    exact mul_nonneg (inv_nonneg.mpr hM.le) (Nat.cast_nonneg _)
  · unfold w
    rw [← Finset.mul_sum, ← mass, inv_mul_cancel₀ hM.ne']
  · intro i
    exact ⟨((a i).x : K), ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (hx i)⟩, rfl⟩
  · funext j
    have moment : M * (c.quote j.val : K) =
        ∑ i, ((a i).weight : K) * (c.pay (a i).x j.val : K) := by
      have eq := congrArg (fun n : ℤ => (n : K)) (moments j.val j.isLt)
      rw [Int.cast_mul, cast_atoms c.atoms
        (fun b => (b.weight : ℤ) * c.pay b.x j.val)] at eq
      simpa only [Int.cast_mul, Int.cast_natCast, M, a, BSplineHull.mass] using eq
    have pay (i : Fin c.atoms.length) :
        z i j = (c.pay (a i).x j.val : K) := by
      simp only [z, splineClaims, bernstein_cast _ _ _ _ (hx i), BSplineHull.pay, Int.cast_natCast]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pay, w, mul_assoc]
    rw [← Finset.mul_sum, ← moment, ← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul]
    rfl

/-- The integer gate certifies all signed portfolios over either
rational or real outcomes. Cash, shorts and off-grid outcomes are allowed. -/
theorem checked_spline_noDutchBook (c : BSplineHull) (ok : checkBSplineHullNoArbitrage c = true) :
    NoDutchBook K (splineOutcomes K c) (splinePrices K c) :=
  noDutchBook_of_mem (checked_spline_mem_hull c ok)

theorem splineOutcomes_compact (c : BSplineHull) : IsCompact (splineOutcomes ℝ c) := by
  apply isCompact_Icc.image
  exact continuous_pi fun j => bernstein_continuous c.degree j.val c.denominator

/-- Conversely, every arbitrage-free real quote has finite support on
the continuum. Such atoms need not lie on the executable integer grid. -/
theorem spline_noDutchBook_iff_sparse (c : BSplineHull) (p : Fin (c.degree + 1) → ℝ) :
    NoDutchBook ℝ (splineOutcomes ℝ c) p ↔ SparsePrice ℝ (splineOutcomes ℝ c) p :=
  compact_noDutchBook_iff_sparse (splineOutcomes_compact c) p

theorem quadratic_noDutchBook :
    NoDutchBook ℝ (splineOutcomes ℝ quadraticHull) (splinePrices ℝ quadraticHull) :=
  checked_spline_noDutchBook quadraticHull quadraticHull_accepted

end Spline


open Aurora.Protocol.Markets

theorem polySum_eq {n : Nat} (f : Fin n → Int) : polySum f = ∑ i, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [polySum_succ, Fin.sum_univ_succ, ih]

section ClearingBasis

variable {m r n : Nat}

/-- The executable cofactor expansion is the determinant over the integers. -/
theorem polyDet_eq_det (M : Matrix (Fin n) (Fin n) ℤ) :
    polyDet M = M.det := by
  induction n with
  | zero => exact (Matrix.det_fin_zero (A := M)).symm
  | succ n ih =>
    change polySum (fun j : Fin (n+1) =>
      if M 0 j = 0 then 0 else
        (if j.val % 2 = 0 then M 0 j else -M 0 j) *
          polyDet (fun i k : Fin n => M i.succ (polySkip j k))) = M.det
    rw [polySum_eq, Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hz : M 0 j = 0
    · simp [hz]
    have skip : polySkip j = j.succAbove := by
      funext k
      by_cases h : k.castSucc < j
      · rw [Fin.succAbove_of_castSucc_lt _ _ h, polySkip, ite_eq_left (show k.val < j.val from h)]
      · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h), polySkip,
          ite_eq_right (show ¬ k.val < j.val from h)]
    have minor :
        polyDet (fun i k : Fin n => M i.succ (polySkip j k)) =
          (M.submatrix Fin.succ j.succAbove).det := by
      rw [skip]
      exact ih (M.submatrix Fin.succ j.succAbove)
    rw [ite_eq_right hz, minor, neg_one_pow_eq_pow_mod_two]
    rcases Nat.mod_two_eq_zero_or_one j.val with h | h <;> simp [h]

/-- Unimodularity belongs to the chosen active basis. Other minors of
the order matrix need not be unimodular. -/
theorem basisDetUnit_of_accepted (p : PolytopeBook m r n) (c : PolytopeCert m r n)
    (locked : Nat) (ok : checkPolytopeClearingAndEscrow p c locked = true) :
    IsUnit (Matrix.of (polyBasis p c)).det := by
  rw [← polyDet_eq_det]
  change IsUnit (polyDet (polyBasis p c))
  rcases (polytopeClearing_integral p c locked ok).2.2.2 with h | h
  · rw [h]
    exact isUnit_one
  · rw [h]
    exact isUnit_neg_one

theorem basisUnit_of_accepted (p : PolytopeBook m r n) (c : PolytopeCert m r n)
    (locked : Nat) (ok : checkPolytopeClearingAndEscrow p c locked = true) :
    IsUnit (Matrix.of (polyBasis p c)) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (basisDetUnit_of_accepted p c locked ok)

private theorem mulVec_iff_inverse {R : Type*} [CommRing R]
    {B : Matrix (Fin n) (Fin n) R} (unit : IsUnit B.det) (x y : Fin n → R) :
    B.mulVec x = y ↔ x = (B⁻¹).mulVec y := by
  constructor
  · intro h
    rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ unit, Matrix.one_mulVec]
  · intro h
    rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ unit, Matrix.one_mulVec]

/-- The inverse lives over ℤ. Every integral right-hand side gives
a unique integral solution of the selected equations. -/
theorem polytopeBasis_integral_unique (p : PolytopeBook m r n) (c : PolytopeCert m r n)
    (locked : Nat) (ok : checkPolytopeClearingAndEscrow p c locked = true)
    (rhs : Fin n → ℤ) :
    ∃! x : Fin n → ℤ, (Matrix.of (polyBasis p c)).mulVec x = rhs := by
  have inv := mulVec_iff_inverse (basisDetUnit_of_accepted p c locked ok)
  exact ⟨_, (inv _ rhs).mpr rfl, fun y hy => (inv y rhs).mp hy⟩

/-- Each selected order bound fixes either zero or the registered capacity.
Each selected supply equation uses the supply of its own leg. -/
def polyBasisTarget (p : PolytopeBook m r n) (c : PolytopeCert m r n) (i : Fin n) : ℤ :=
  match c.basis i with
  | .inl j => p.supply j
  | .inr k => if c.fill k = 0 then 0 else (p.capacity k : ℤ)

theorem polytopeBasis_fills (p : PolytopeBook m r n) (c : PolytopeCert m r n)
    (locked : Nat) (ok : checkPolytopeClearingAndEscrow p c locked = true) :
    (Matrix.of (polyBasis p c)).mulVec (fun k => (c.fill k : ℤ)) = polyBasisTarget p c := by
  obtain ⟨_, clears, active, _⟩ := polytopeClearing_integral p c locked ok
  funext i
  rw [Matrix.mulVec_apply_eq_sum]
  cases h : c.basis i with
  | inl j =>
    have eq := clears j
    rw [polySum_eq] at eq
    simpa only [Matrix.of_apply, polyBasis, polyBasisTarget, h] using eq
  | inr k =>
    have atBound := active i
    simp only [polyBasisActive, h, decide_eq_true_eq] at atBound
    have eq : (c.fill k : ℤ) = if c.fill k = 0 then 0 else (p.capacity k : ℤ) := by
      split
      · rename_i z
        simp [z]
      · rename_i nz
        rw [atBound.resolve_left nz]
    simpa [Matrix.of_apply, polyBasis, polyBasisTarget, h, ite_mul] using eq

/-- Recover the exact submitted fills using the integral inverse. -/
theorem polytopeBasis_reconstruct (p : PolytopeBook m r n) (c : PolytopeCert m r n)
    (locked : Nat) (ok : checkPolytopeClearingAndEscrow p c locked = true) :
    (fun k => (c.fill k : ℤ)) =
      ((Matrix.of (polyBasis p c))⁻¹).mulVec (polyBasisTarget p c) :=
  (mulVec_iff_inverse (basisDetUnit_of_accepted p c locked ok) _ _).mp
    (polytopeBasis_fills p c locked ok)

/-- The same basis still determines those fills after scalar extension,
in particular over the rationals or reals. -/
theorem polytopeBasis_unique_over {R : Type*} [CommRing R] (f : ℤ →+* R)
    (p : PolytopeBook m r n) (c : PolytopeCert m r n)
    (locked : Nat) (ok : checkPolytopeClearingAndEscrow p c locked = true)
    (x : Fin n → R) :
    ((Matrix.of (polyBasis p c)).map f).mulVec x = f ∘ polyBasisTarget p c ↔
      x = f ∘ (fun k => (c.fill k : ℤ)) := by
  let B := Matrix.of (polyBasis p c)
  have unit : IsUnit (B.map f).det := by
    change IsUnit (f.mapMatrix B).det
    rw [← f.map_det]
    exact (basisDetUnit_of_accepted p c locked ok).map f
  have h : (B.map f).mulVec (f ∘ (fun k => (c.fill k : ℤ))) = f ∘ polyBasisTarget p c := by
    funext i
    rw [← f.map_mulVec]
    exact congrArg f (congrFun (polytopeBasis_fills p c locked ok) i)
  exact (mulVec_iff_inverse unit x _).trans
    (congrArg (x = ·) ((mulVec_iff_inverse unit _ _).mp h).symm).to_iff

end ClearingBasis

section Escrow
open Aurora.Protocol.Markets
variable {m r n : ℕ}
variable (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A constraint is a portfolio (coefficients, cash) paying cash minus
the dot product. The extra ray accounts for unspent collateral. -/
def constraintRay (p : PolytopeBook m r n) : Option (Fin r) → (Fin m → K) × K
  | none => (0, 1)
  | some i => (fun j => (p.A i j : K), (p.b i : K))

def escrowClaim (p : PolytopeBook m r n) (c : PolytopeCert m r n) (locked : ℕ) :
    (Fin m → K) × K :=
  (fun j => (polyExposure p c j : K), (locked : K) - (p.offset : K))

/-- The certified portfolio equals a nonnegative combination of the
original constraint rows and idle cash. The coefficients of the rows
are precisely the executable ratios. -/
theorem executable_farkas_witness (p : PolytopeBook m r n) (c : PolytopeCert m r n)
    (locked : ℕ) (ok : checkPolytopeClearingAndEscrow p c locked = true) :
    ∃ w : Option (Fin r) → K, (∀ i, 0 ≤ w i) ∧
      (∀ i, w (some i) = (c.mult i : K) / c.scale) ∧
      ∑ i, w i • constraintRay K p i = escrowClaim K p c locked := by
  obtain ⟨pos, coeff, budget⟩ := polytopeDual_spec p c locked ok
  simp only [polySum_eq] at coeff budget
  have hs : 0 < (c.scale : K) := by exact_mod_cast pos
  have hcol (j : Fin m) : ∑ i, (c.mult i : K) * (p.A i j : K) =
      (c.scale : K) * (polyExposure p c j : K) := by exact_mod_cast coeff j
  have hcap : ∑ i, (c.mult i : K) * (p.b i : K) + (c.scale : K) * (p.offset : K) ≤
      (c.scale : K) * (locked : K) := by exact_mod_cast budget
  let u := fun i => (c.mult i : K) / c.scale
  have scaled (f : Fin r → K) :
      ∑ i, u i * f i = (∑ i, (c.mult i : K) * f i) / c.scale := by
    simp only [u, div_mul_eq_mul_div, Finset.sum_div]
  let cost := ∑ i, u i * (p.b i : K)
  have hcost : cost ≤ (locked : K) - (p.offset : K) := by
    dsimp only [cost]
    rw [scaled, div_le_iff₀ hs]
    linarith
  let w : Option (Fin r) → K := fun t => match t with
    | none => (locked : K) - (p.offset : K) - cost
    | some i => u i
  refine ⟨w, ?_, fun _ => rfl, ?_⟩
  · rintro (_ | i)
    · exact sub_nonneg.mpr hcost
    · exact div_nonneg (Nat.cast_nonneg _) hs.le
  · rw [Fintype.sum_option]
    apply Prod.ext
    · funext j
      change (LinearMap.fst K (Fin m → K) K (_ + _)) j = _
      simp only [map_add, map_sum, map_smul, LinearMap.fst_apply, constraintRay,
        escrowClaim, w, smul_zero, zero_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [scaled, hcol, mul_div_cancel_left₀ _ hs.ne']
    · change LinearMap.snd K (Fin m → K) K (_ + _) = _
      simp only [map_add, map_sum, map_smul, LinearMap.snd_apply, constraintRay,
        escrowClaim, w, smul_eq_mul, mul_one]
      exact sub_add_cancel _ cost

/-- Evaluation at one outcome, with short exposure on every filled leg. -/
def payoffSlack (y : Fin m → K) : (Fin m → K) × K →ₗ[K] K where
  toFun z := z.2 - ∑ j, z.1 j * y j
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' t a := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_sub, Finset.mul_sum, mul_assoc]

/-- A checked binary market remains covered on the entire rational or
real relaxation. The checker may conservatively refuse a book where only
the binary points are affordable. -/
theorem executable_escrow_relaxation (p : PolytopeBook m r n) (c : PolytopeCert m r n)
    (locked : ℕ) (ok : checkPolytopeClearingAndEscrow p c locked = true)
    (y : Fin m → K) (hy : ∀ i, ∑ j, (p.A i j : K) * y j ≤ (p.b i : K)) :
    (p.offset : K) + ∑ j, (polyExposure p c j : K) * y j ≤ (locked : K) := by
  obtain ⟨w, hw, _, hwc⟩ := executable_farkas_witness K p c locked ok
  have h := (farkas (K := K) (constraintRay K p) (escrowClaim K p c locked)).mp
    ⟨w, hw, hwc⟩ (payoffSlack K y) (by
      rintro (_ | i)
      · simp [constraintRay, payoffSlack]
      · exact sub_nonneg.mpr (hy i))
  change 0 ≤ (locked : K) - (p.offset : K) - ∑ j, (polyExposure p c j : K) * y j at h
  linarith

end Escrow

section AffineEscrow

open Aurora.Protocol.Markets

variable {m r n : ℕ} (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A linear test that prices one unit of idle cash strictly positively
is, after rescaling, evaluation at a single outcome vector. -/
private theorem normalize_test (L : (Fin m → K) × K →ₗ[K] K) (h : 0 < L (0, 1)) :
    ∃ y : Fin m → K, ∀ z, L z = L (0, 1) * payoffSlack K y z := by
  let S := L.comp (LinearMap.inl K (Fin m → K) K)
  let e := fun j : Fin m => (Pi.single j (1 : K) : Fin m → K)
  let t := L (0, 1)
  let y := fun j => -t⁻¹ * S (e j)
  refine ⟨y, ?_⟩
  rintro ⟨x, b⟩
  have decomp : x = ∑ j, x j • e j := by
    funext i
    simp [Finset.sum_apply, e, Pi.single_apply]
  have eval : S x = ∑ j, x j * S (e j) := by
    calc
      S x = S (∑ j, x j • e j) := congrArg S decomp
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]
  have term (j : Fin m) : t * (x j * y j) = -(x j * S (e j)) := by
    calc
      _ = -(t * t⁻¹) * (x j * S (e j)) := by unfold y; ring
      _ = _ := by rw [mul_inv_cancel₀ (show t ≠ 0 from h.ne')]; ring
  have value : L (x, b) = S x + b * t := by
    have decomp' : (x, b) = (x, (0 : K)) + b • ((0, 1) : (Fin m → K) × K) := by simp
    rw [decomp', map_add, map_smul, smul_eq_mul]
    rfl
  change L (x, b) = t * (b - ∑ j, x j * y j)
  rw [value, eval, mul_sub, Finset.mul_sum]
  simp only [term, Finset.sum_neg_distrib]
  ring

/-- Strong affine Farkas duality for the filled book over any ordered
field, including the rationals. Feasibility rules out vacuous coverage.
The implication from coverage concerns all points of the LP relaxation.
Integer-only coverage can require additional valid inequalities. -/
theorem escrow_affine_farkas_iff (p : PolytopeBook m r n) (c : PolytopeCert m r n)
    (locked : ℕ) (feasible : ∃ y : Fin m → K, ∀ i, ∑ j, (p.A i j : K) * y j ≤ (p.b i : K)) :
    (∃ w : Option (Fin r) → K, (∀ i, 0 ≤ w i) ∧
      ∑ i, w i • constraintRay K p i = escrowClaim K p c locked) ↔
    ∀ y : Fin m → K, (∀ i, ∑ j, (p.A i j : K) * y j ≤ (p.b i : K)) →
      (p.offset : K) + ∑ j, (polyExposure p c j : K) * y j ≤ (locked : K) := by
  let a := constraintRay K p
  let b := escrowClaim K p c locked
  have test (y : Fin m → K) (hy : ∀ i, ∑ j, (p.A i j : K) * y j ≤ (p.b i : K)) :
      ∀ i, 0 ≤ payoffSlack K y (a i) := by
    rintro (_ | i)
    · simp [a, constraintRay, payoffSlack]
    · exact sub_nonneg.mpr (hy i)
  rw [farkas (K := K)]
  constructor
  · intro h y hy
    have hp := h (payoffSlack K y) (test y hy)
    change 0 ≤ (locked : K) - (p.offset : K) - ∑ j, (polyExposure p c j : K) * y j at hp
    linarith
  · intro covers
    have tested (y : Fin m → K) (hy : ∀ i, ∑ j, (p.A i j : K) * y j ≤ (p.b i : K)) :
        0 ≤ payoffSlack K y b := by
      change 0 ≤ (locked : K) - (p.offset : K) - ∑ j, (polyExposure p c j : K) * y j
      linarith [covers y hy]
    have positive (L : (Fin m → K) × K →ₗ[K] K) (hL : ∀ i, 0 ≤ L (a i))
        (ht : 0 < L (0, 1)) : 0 ≤ L b := by
      obtain ⟨y, he⟩ := normalize_test K L ht
      rw [he]
      refine mul_nonneg ht.le (tested y fun i => ?_)
      have hi := hL (some i)
      rw [he] at hi
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hi ht)
    intro L hL
    rcases (show 0 ≤ L (0, 1) from hL none).eq_or_lt with h | h
    · -- A zero-cash separator is a recession direction. Add a feasible
      -- evaluation so the normalized test has exactly the same loss.
      obtain ⟨y, hy⟩ := feasible
      let M := payoffSlack K y
      have hm : 0 ≤ M b := tested y hy
      by_contra! bad
      have hb : L b < 0 := bad
      let V := (M b + 1) • L + (-L b) • M
      have hv (z) : V z = (M b + 1) * L z + (-L b) * M z := rfl
      have cash : M (0, 1) = 1 := by simp [M, payoffSlack]
      have pos : 0 < V (0, 1) := by rw [hv, ← h, cash]; linarith
      have hvb := positive V (fun i => by
        rw [hv]
        exact add_nonneg (mul_nonneg (by linarith) (hL i))
          (mul_nonneg (neg_nonneg.mpr hb.le) (test y hy i))) pos
      rw [hv] at hvb
      linarith
    · exact positive L hL h

end AffineEscrow

section JointMarkets
open Aurora.Protocol.Markets
variable {m r n : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {E F : Type} [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]

/-- On the Cartesian product of outcome spaces a portfolio may hold
both families of claims and one cash position. There is no assertion
here about a restricted set of correlated outcome pairs. -/
theorem joint_noDutchBook_iff (s : Set E) (t : Set F) (p : E) (q : F) :
    NoDutchBook K (s ×ˢ t) (p,q) ↔ NoDutchBook K s p ∧ NoDutchBook K t q := by
  constructor
  · intro ok
    exact ⟨fun L b h => ok (L.comp (LinearMap.fst K E F)) b fun y hy => h y.1 hy.1,
      fun L b h => ok (L.comp (LinearMap.snd K E F)) b fun y hy => h y.2 hy.2⟩
  · rintro ⟨leftMarket, rightMarket⟩ L b safe
    let f := L.comp (LinearMap.inl K E F)
    let g := L.comp (LinearMap.inr K E F)
    have splitL (x : E) (y : F) : L (x,y) = f x + g y := by
      change L (x,y) = L (x,0) + L (0,y)
      rw [← map_add]
      simp
    have step (x : E) (hx : x ∈ s) : 0 ≤ g q + (f x + b) := by
      apply rightMarket
      intro y hy
      have h := safe (x,y) ⟨hx,hy⟩
      rw [splitL] at h
      linarith
    have good := leftMarket f (g q + b) fun x hx => by linarith [step x hx]
    rw [splitL]
    linarith

/-- Eligible binary outcomes are computed from the same inequalities
used by the collateral gate. -/
abbrev BinaryWorld (p : PolytopeBook m r n) :=
  {bits : Fin m → Bool // ValidPolyOutcome p (fun j => if bits j then 1 else 0)}

def binaryPayoffs (K : Type) [Field K] (p : PolytopeBook m r n)
    (y : BinaryWorld p) (k : Fin n) : K :=
  ∑ j, (p.legs j k : K) * (if y.val j then 1 else 0)

/-- The collateral test prices an upper bound on liabilities. Market quotes
for individual orders require the separate convex-hull test. This gives
the exact missing condition for arbitrary mixed signed portfolios. -/
theorem checked_joint_pricing (s : BSplineHull) (p : PolytopeBook m r n)
    (c : PolytopeCert m r n) (locked : ℕ) (q : Fin n → K)
    (price : checkBSplineHullNoArbitrage s = true)
    (ok : checkPolytopeClearingAndEscrow p c locked = true) :
    (NoDutchBook K (splineOutcomes K s ×ˢ Set.range (binaryPayoffs K p)) (splinePrices K s, q) ↔
      SparsePrice K (Set.range (binaryPayoffs K p)) q) ∧
    (∀ y : Fin m → K, (∀ i, ∑ j, (p.A i j : K) * y j ≤ (p.b i : K)) →
      (p.offset : K) + ∑ j, (polyExposure p c j : K) * y j ≤ (locked : K)) := by
  classical
  refine ⟨?_, executable_escrow_relaxation K p c locked ok⟩
  have dual := finite_noDutchBook_iff_sparse (K := K) (binaryPayoffs K p) q
  rw [joint_noDutchBook_iff]
  exact ⟨fun h => dual.mp h.2,
    fun h => ⟨checked_spline_noDutchBook (K := K) s price, dual.mpr h⟩⟩

end JointMarkets

end AuroraSoundness.Markets
end
end
