module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Data.Fin.Rev
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Aurora.Proof.MBP
public import Aurora.Proof.JaggedLayout
public import Aurora.Proof.TealLinearLayouts
public import Aurora.Rewrite.PresheafLattices
public import Aurora.Core.OpenHypergraph.Basic
public import AuroraSoundness.CommRingBridge

/-! # State cuts, bank fibers and geometric lower bounds

A cut separates two groups of variables only when no layer straddles it.
In particular, a pair layer may read a matched input and output together.

* Hankel rank and branching-program width: the necessity bound `mbp_cut_rank`, the
  Carlyle–Paz / Fliess sufficiency `carlyle_paz_sufficiency`, and width three for jagged
  interval placement at interleaved cuts (`jagged_width_ge_three`).
* Bank conflicts of linear layouts (`2505.23819`): wavefront counts (Lemma 9.4), the rank bridge
  `f2MatRank_eq_finrank_rowSpan`, the two-phase complement bound and its attainment (Lemma 9.5,
  `twoPhase_finrank_le`, `twoPhase_exists`), soundness and optimality of the executable two-phase
  checker, and surjectivity of layouts as linear maps.
* Geometry of placements: Euclidean perimeters of the integer grid placements of
  `Aurora.Rewrite.Presheaf`, and the weighted Laplacian of its routing netlists and of
  open-hypergraph `HNet`s.
-/

public section
noncomputable section

namespace AuroraSoundness

open Aurora.Proof.MBP Aurora.Proof.JaggedLayout Aurora.Proof.TealLayout
open Module

section Hankel

/-- Carlyle–Paz/Fliess necessity at a finite state cut. -/
theorem hankel_rank_le_width {F α β : Type*} [CommRing F] [Nontrivial F]
    [Finite β] {w : ℕ} (H : Matrix α β F) (L : Matrix α (Fin w) F)
    (R : Matrix (Fin w) β F) (h : H = L * R) : H.rank ≤ w := by
  rw [h]
  exact (Matrix.rank_mul_le_left L R).trans
    (L.rank_le_card_width.trans (Fintype.card_fin w).le)

theorem equality_hankel_rank (F : Type*) [Field F] (k : ℕ) :
    (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) F).rank = 2 ^ k := by
  rw [Matrix.rank_one, Fintype.card_fin]

variable {R : Type*} {n w k : ℕ} (C : CommRingModel R)

private theorem eval_append (p q : List (Layer R n w)) (z : Fin n → Bool) (u : Fin w → R) :
    evalLayersBool C u (p ++ q) z = evalLayersBool C (evalLayersBool C u p z) q z := by
  induction p generalizing u with
  | nil => rfl
  | cons l p ih => cases l <;> exact ih _

private theorem eval_agree (p : List (Layer R n w)) (x y : Fin n → Bool)
    (h : ∀ i ∈ layersVars p, x i = y i) (u : Fin w → R) :
    evalLayersBool C u p x = evalLayersBool C u p y := by
  induction p generalizing u with
  | nil => rfl
  | cons l p ih =>
    have ht : ∀ i ∈ layersVars p, x i = y i :=
      fun i hi => h i (List.mem_append_right _ hi)
    cases l with
    | unary i mat =>
      simp only [evalLayersBool, h i (.head _)]
      exact ih ht _
    | pair i j mat =>
      simp only [evalLayersBool, h i (.head _), h j (.tail _ (.head _))]
      exact ih ht _

/-- Pull the accepting column backwards through the suffix. -/
private theorem suffix_column (q : List (Layer R n w)) (z : Fin n → Bool) (v : Fin w → R) :
    ∃ r : Fin w → R, ∀ u, vecDot C (evalLayersBool C u q z) v = vecDot C u r := by
  let _ := commRingOfModel C
  induction q with
  | nil => exact ⟨v, fun _ => rfl⟩
  | cons l q ih =>
    obtain ⟨r, hr⟩ := ih
    have step (A : Fin w → Fin w → R) :
        ∃ r' : Fin w → R, ∀ u, vecDot C (evalLayersBool C (vecMat C u A) q z) v =
          vecDot C u r' := by
      refine ⟨fun i => ∑ j, A i j * r j, fun u => ?_⟩
      rw [hr, mbp_vecDot_eq_univ_sum, mbp_vecDot_eq_univ_sum]
      have hm (j : Fin w) : vecMat C u A j = ∑ i, u i * A i j :=
        mbp_finSum_eq_univ_sum C (fun i => u i * A i j)
      simp only [hm, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    cases l with
    | unary i mat => exact step (mat (z i))
    | pair i j mat => exact step (mat (z i) (z j))

/-- The factors here come from the actual layer evaluator. A separated schedule
suffices, even if a variable occurs more than once on its own side. -/
theorem mbp_cut_factorization {α β : Type*} (M : MBP R n w)
    (p q : List (Layer R n w)) (splitAt : M.layers = p ++ q)
    (z : α → β → Fin n → Bool) (left : α → Fin n → Bool) (right : β → Fin n → Bool)
    (hp : ∀ a b i, i ∈ layersVars p → z a b i = left a i)
    (hq : ∀ a b i, i ∈ layersVars q → z a b i = right b i) :
    letI := commRingOfModel C
    ∃ L : Matrix α (Fin w) R, ∃ T : Matrix (Fin w) β R,
      Matrix.of (fun a b => evalBool C M (z a b)) = L * T := by
  let _ := commRingOfModel C
  choose r hr using fun b => suffix_column C q (right b) M.v
  refine ⟨Matrix.of (fun a => evalLayersBool C M.u p (left a)),
    Matrix.of (fun i b => r b i), ?_⟩
  ext a b
  simp only [Matrix.of_apply, Matrix.mul_apply, evalBool, splitAt, eval_append]
  rw [eval_agree C p _ _ (hp a b), eval_agree C q _ _ (hq a b), hr]
  exact mbp_vecDot_eq_univ_sum C _ _

/-- The width bound for the packed x-before-y order. -/
theorem mbp_cut_rank [Nontrivial R] (M : MBP R (k + k) w)
    (p q : List (Layer R (k + k) w)) (splitAt : M.layers = p ++ q)
    (hp : ∀ i ∈ layersVars p, i.val < k) (hq : ∀ i ∈ layersVars q, k ≤ i.val)
    (X Y : Fin (2 ^ k) → Fin k → Bool) :
    letI := commRingOfModel C
    (Matrix.of (fun a b => evalBool2 C M (X a) (Y b))).rank ≤ w := by
  let _ := commRingOfModel C
  obtain ⟨L, T, h⟩ := mbp_cut_factorization C M p q splitAt
    (fun a b => packPairVec (X a) (Y b))
    (fun a => packPairVec (X a) (fun _ => false))
    (fun b => packPairVec (fun _ => false) (Y b))
    (by intro a b i hi; simp only [packPairVec, hp i hi, ↓reduceDIte])
    (by intro a b i hi; simp only [packPairVec, Nat.not_lt.mpr (hq i hi), ↓reduceDIte])
  exact hankel_rank_le_width _ L T h

/-- Reindex the columns by the required bit permutation. For both equality
and reversal the resulting matrix is literally the identity. -/
theorem permuted_equality_width [Nontrivial R] (σ : Equiv.Perm (Fin k))
    (M : MBP R (k + k) w) (p q : List (Layer R (k + k) w))
    (splitAt : M.layers = p ++ q) (hp : ∀ i ∈ layersVars p, i.val < k)
    (hq : ∀ i ∈ layersVars q, k ≤ i.val)
    (computes : ∀ x y, evalBool2 C M x y = if x ∘ σ = y then C.one else C.zero) :
    2 ^ k ≤ w := by
  let _ := commRingOfModel C
  let bits : Fin (2 ^ k) ≃ (Fin k → Bool) :=
    Fintype.equivOfCardEq (by simp)
  have bound := mbp_cut_rank C M p q splitAt hp hq bits (fun i => bits i ∘ σ)
  have matrixEq : Matrix.of (fun a b => evalBool2 C M (bits a) (bits b ∘ σ)) =
      (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R) := by
    ext a b
    have he : bits a ∘ σ = bits b ∘ σ ↔ a = b := by
      constructor
      · intro h
        apply bits.injective
        funext i
        obtain ⟨j, rfl⟩ := σ.surjective i
        exact congrFun h j
      · rintro rfl
        rfl
    simp only [Matrix.of_apply, computes, he, Matrix.one_apply]
    rfl
  rw [matrixEq, Matrix.rank_one, Fintype.card_fin] at bound
  exact bound

/-- With paired layers the same relation has a read-once realization at
width one. The test covers every bit, including the empty word. -/
theorem permuted_equality_paired (σ : Equiv.Perm (Fin k)) :
    (bitPermuteMbp C σ).IsReadOnce ∧
    ∀ x y, evalBool2 C (bitPermuteMbp C σ) x y =
      if x ∘ σ = y then C.one else C.zero := by
  refine ⟨bitPermuteMbp_isReadOnce C σ (fun _ _ h => σ.injective h), ?_⟩
  intro x y
  rw [bitPermuteMbp_evalBool]
  have h : ((finRange k).all fun i => x (σ i) == y i) = true ↔ x ∘ σ = y := by
    rw [List.all_eq_true]
    exact ⟨fun he => funext fun i => beq_iff_eq.mp (he i (mem_finRange i)),
      fun he i _ => beq_iff_eq.mpr (congrFun he i)⟩
  change (if ((finRange k).all fun i => x (σ i) == y i) then C.one else C.zero) = _
  simp only [h]

/-- Two concrete schedules, including the lower bound for every x-before-y
realization of the same weight. -/
theorem equality_and_reversal_separation [Nontrivial R] (k : ℕ) :
    ∀ σ ∈ [Equiv.refl (Fin k), Fin.revPerm],
      (bitPermuteMbp C σ).IsReadOnce ∧
      (∀ x y, evalBool2 C (bitPermuteMbp C σ) x y =
        if x ∘ σ = y then C.one else C.zero) ∧
      ∀ (w : ℕ) (M : MBP R (k + k) w) p q, M.layers = p ++ q →
        (∀ i ∈ layersVars p, i.val < k) → (∀ i ∈ layersVars q, k ≤ i.val) →
        (∀ x y, evalBool2 C M x y = evalBool2 C (bitPermuteMbp C σ) x y) → 2 ^ k ≤ w := by
  intro σ _
  obtain ⟨ro, he⟩ := permuted_equality_paired C σ
  refine ⟨ro, he, ?_⟩
  intro w M p q cut hp hq h
  exact permuted_equality_width C σ M p q cut hp hq (fun x y => (h x y).trans (he x y))

end Hankel

section CarlylePaz

/-! ### Carlyle–Paz / Fliess sufficiency

A function whose prefix-cut Hankel matrices all have rank at most `w` is computed by a read-once
unary branching program of width `w`, reading the bits in order. The state after `i` bits is the
coordinate vector of the row of the prefix in a padded basis of the cut-`i` row space; reading
bit `i` shifts that row space into the next one. -/

variable {F : Type} [Field F]

/-- The field operations of `F` as an executable ring model. -/
@[expose] def fieldModel (F : Type) [Field F] : CommRingModel F where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := Neg.neg
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_zero := add_zero
  add_left_neg := neg_add_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  mul_one := mul_one
  zero_mul := zero_mul
  mul_zero := mul_zero
  left_distrib := mul_add
  right_distrib := add_mul

theorem finSum_fieldModel : ∀ {w : ℕ} (f : Fin w → F), finSum (fieldModel F) f = ∑ i, f i
  | 0, f => by
    show (0 : F) = ∑ i : Fin 0, f i
    simp
  | w + 1, f => by
    rw [Fin.sum_univ_succ]
    show f 0 + finSum (fieldModel F) (tailFin f) = _
    rw [finSum_fieldModel]
    rfl

/-- Bits below the cut come from `x`, the others from `z`. -/
@[expose] def cutMerge {n : ℕ} (i : ℕ) (x z : Fin n → Bool) : Fin n → Bool :=
  fun j => if j.val < i then x j else z j

/-- Prefix-cut Hankel matrix at cut `i`. A row index matters only through its bits below `i` and a
column index through its other bits, so repeated rows and columns leave the rank unchanged. -/
@[expose] def hankelAt {n : ℕ} (f : (Fin n → Bool) → F) (i : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) F :=
  Matrix.of fun x z => f (cutMerge i x z)

/-- The row of prefix `x` at cut `i`, as a function of the suffix. -/
@[expose] def cutRow {n : ℕ} (f : (Fin n → Bool) → F) (i : ℕ) (x : Fin n → Bool) :
    (Fin n → Bool) → F :=
  fun z => f (cutMerge i x z)

/-- Row space of the Hankel matrix at cut `i`. -/
@[expose] def cutSpace {n : ℕ} (f : (Fin n → Bool) → F) (i : ℕ) :
    Submodule F ((Fin n → Bool) → F) :=
  Submodule.span F (Set.range (cutRow f i))

theorem finrank_cutSpace {n : ℕ} (f : (Fin n → Bool) → F) (i : ℕ) :
    finrank F (cutSpace f i) = (hankelAt f i).rank := by
  rw [Matrix.rank_eq_finrank_span_row]
  rfl

/-- Fix bit `i` to `β` in the suffix. -/
@[expose] def cutShift {n : ℕ} (i : Fin n) (β : Bool) :
    ((Fin n → Bool) → F) →ₗ[F] ((Fin n → Bool) → F) :=
  LinearMap.funLeft F F (fun z => Function.update z i β)

theorem cutShift_row {n : ℕ} (f : (Fin n → Bool) → F) (i : Fin n) (β : Bool) (x : Fin n → Bool) :
    cutShift i β (cutRow f i.val x) = cutRow f (i.val + 1) (Function.update x i β) := by
  funext z
  simp only [cutShift, LinearMap.funLeft_apply, cutRow]
  congr 1
  funext j
  unfold cutMerge
  by_cases h1 : j.val < i.val
  · have hne : j ≠ i := fun h => by rw [h] at h1; exact lt_irrefl _ h1
    simp [h1, Nat.lt_succ_of_lt h1, hne, Function.update_apply]
  · by_cases h2 : j = i
    · subst h2
      simp
    · have h3 : ¬ j.val < i.val + 1 := fun h => h2 (Fin.ext (by omega))
      simp [h1, h3, h2, Function.update_apply]

theorem cutShift_mem {n : ℕ} (f : (Fin n → Bool) → F) (i : Fin n) (β : Bool)
    {g : (Fin n → Bool) → F} (hg : g ∈ cutSpace f i.val) :
    cutShift i β g ∈ cutSpace f (i.val + 1) := by
  have hle : (cutSpace f i.val).map (cutShift i β) ≤ cutSpace f (i.val + 1) := by
    rw [cutSpace, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    rw [cutShift_row]
    exact Submodule.subset_span ⟨_, rfl⟩
  exact hle (Submodule.mem_map_of_mem hg)

/-- `w` vectors of the cut space: a basis, padded with zeros. -/
@[expose] def cutBasis {n : ℕ} (f : (Fin n → Bool) → F) (w i : ℕ) (k : Fin w) :
    (Fin n → Bool) → F :=
  if h : k.val < finrank F (cutSpace f i) then
    ((Module.finBasis F (cutSpace f i)) ⟨k.val, h⟩ : (Fin n → Bool) → F)
  else 0

theorem cutBasis_mem {n : ℕ} (f : (Fin n → Bool) → F) (w i : ℕ) (k : Fin w) :
    cutBasis f w i k ∈ cutSpace f i := by
  unfold cutBasis
  split
  · exact Submodule.coe_mem _
  · exact Submodule.zero_mem _

theorem span_cutBasis {n : ℕ} (f : (Fin n → Bool) → F) (w i : ℕ)
    (hw : finrank F (cutSpace f i) ≤ w) :
    Submodule.span F (Set.range (cutBasis f w i)) = cutSpace f i := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact cutBasis_mem f w i k
  · intro g hg
    have hsum := (Module.finBasis F (cutSpace f i)).sum_repr ⟨g, hg⟩
    have hg' : g = ((⟨g, hg⟩ : cutSpace f i) : (Fin n → Bool) → F) := rfl
    rw [hg', ← hsum, Submodule.coe_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [Submodule.coe_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j.val, lt_of_lt_of_le j.isLt hw⟩, ?_⟩)
    simp [cutBasis, j.isLt]

theorem exists_cutCoeffs {n : ℕ} (f : (Fin n → Bool) → F) (w i : ℕ)
    (hw : finrank F (cutSpace f i) ≤ w) {g : (Fin n → Bool) → F} (hg : g ∈ cutSpace f i) :
    ∃ c : Fin w → F, ∑ k, c k • cutBasis f w i k = g := by
  rw [← span_cutBasis f w i hw] at hg
  exact (Submodule.mem_span_range_iff_exists_fun F).mp hg

open Classical in
/-- Coordinates of `g` in the padded basis of the cut space (zero when undefined). -/
@[expose] def cutCoeffs {n : ℕ} (f : (Fin n → Bool) → F) (w i : ℕ) (g : (Fin n → Bool) → F) :
    Fin w → F :=
  if h : finrank F (cutSpace f i) ≤ w ∧ g ∈ cutSpace f i then
    Classical.choose (exists_cutCoeffs f w i h.1 h.2)
  else 0

theorem cutCoeffs_spec {n : ℕ} (f : (Fin n → Bool) → F) (w i : ℕ)
    (hw : finrank F (cutSpace f i) ≤ w) {g : (Fin n → Bool) → F} (hg : g ∈ cutSpace f i) :
    ∑ k, cutCoeffs f w i g k • cutBasis f w i k = g := by
  unfold cutCoeffs
  rw [dif_pos ⟨hw, hg⟩]
  exact Classical.choose_spec (exists_cutCoeffs f w i hw hg)

/-- Transition at bit `i`: coordinates of the shifted basis vectors in the next cut space. -/
@[expose] def cutStep {n : ℕ} (f : (Fin n → Bool) → F) (w : ℕ) (i : Fin n) (β : Bool) :
    Fin w → Fin w → F :=
  fun k => cutCoeffs f w (i.val + 1) (cutShift i β (cutBasis f w i.val k))

/-- The layers reading bits `s, s+1, …, n-1` in order. -/
@[expose] def cutLayers {n : ℕ} (f : (Fin n → Bool) → F) (w : ℕ) (s : ℕ) : List (Layer F n w) :=
  if h : s < n then Layer.unary ⟨s, h⟩ (cutStep f w ⟨s, h⟩) :: cutLayers f w (s + 1) else []
termination_by n - s

/-- The Carlyle–Paz realization: start at the coordinates of `f` in the cut-0 space, accept by
evaluating the cut-`n` basis (constant functions) at any suffix. -/
@[expose] def cutMbp {n : ℕ} (f : (Fin n → Bool) → F) (w : ℕ) : MBP F n w where
  u := cutCoeffs f w 0 f
  layers := cutLayers f w 0
  v := fun k => cutBasis f w n k (fun _ => false)

theorem vecMat_fieldModel {w : ℕ} (u : Fin w → F) (A : Fin w → Fin w → F) (l : Fin w) :
    vecMat (fieldModel F) u A l = ∑ k, u k * A k l :=
  finSum_fieldModel _

theorem vecDot_fieldModel {w : ℕ} (u v : Fin w → F) :
    vecDot (fieldModel F) u v = ∑ k, u k * v k :=
  finSum_fieldModel _

private theorem cutLayers_eval {n : ℕ} (f : (Fin n → Bool) → F) (w : ℕ)
    (hRank : ∀ i, i ≤ n → finrank F (cutSpace f i) ≤ w) (x : Fin n → Bool) (s : ℕ) (hs : s ≤ n)
    (u : Fin w → F) (hu : ∑ k, u k • cutBasis f w s k = cutRow f s x) :
    vecDot (fieldModel F) (evalLayersBool (fieldModel F) u (cutLayers f w s) x)
      (fun k => cutBasis f w n k (fun _ => false)) = f x := by
  by_cases h : s < n
  · rw [cutLayers, dif_pos h]
    show vecDot (fieldModel F) (evalLayersBool (fieldModel F)
      (vecMat (fieldModel F) u (cutStep f w ⟨s, h⟩ (x ⟨s, h⟩))) (cutLayers f w (s + 1)) x) _ = f x
    apply cutLayers_eval f w hRank x (s + 1) h
    have hk : ∀ k, ∑ l, cutStep f w ⟨s, h⟩ (x ⟨s, h⟩) k l • cutBasis f w (s + 1) l =
        cutShift ⟨s, h⟩ (x ⟨s, h⟩) (cutBasis f w s k) := fun k =>
      cutCoeffs_spec f w (s + 1) (hRank (s + 1) h) (cutShift_mem f ⟨s, h⟩ _ (cutBasis_mem f w s k))
    calc ∑ l, vecMat (fieldModel F) u (cutStep f w ⟨s, h⟩ (x ⟨s, h⟩)) l • cutBasis f w (s + 1) l
        = ∑ l, ∑ k, (u k * cutStep f w ⟨s, h⟩ (x ⟨s, h⟩) k l) • cutBasis f w (s + 1) l := by
          simp_rw [vecMat_fieldModel, Finset.sum_smul]
      _ = ∑ k, ∑ l, (u k * cutStep f w ⟨s, h⟩ (x ⟨s, h⟩) k l) • cutBasis f w (s + 1) l :=
          Finset.sum_comm
      _ = ∑ k, u k • ∑ l, cutStep f w ⟨s, h⟩ (x ⟨s, h⟩) k l • cutBasis f w (s + 1) l := by
          simp_rw [mul_smul, Finset.smul_sum]
      _ = ∑ k, u k • cutShift ⟨s, h⟩ (x ⟨s, h⟩) (cutBasis f w s k) := by simp_rw [hk]
      _ = cutShift ⟨s, h⟩ (x ⟨s, h⟩) (∑ k, u k • cutBasis f w s k) := by
          rw [map_sum]; simp_rw [map_smul]
      _ = cutRow f (s + 1) x := by
          rw [hu]
          exact (cutShift_row f ⟨s, h⟩ (x ⟨s, h⟩) x).trans (by rw [Function.update_eq_self])
  · have hsn : s = n := by omega
    rw [hsn] at hu
    rw [cutLayers, dif_neg h]
    show vecDot (fieldModel F) u _ = f x
    rw [vecDot_fieldModel]
    have hz := congrFun hu (fun _ => false)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hz
    rw [hz]
    show f (cutMerge n x _) = f x
    congr 1
    funext j
    simp [cutMerge, j.isLt]
termination_by n - s

private theorem cutLayers_vars {n : ℕ} (f : (Fin n → Bool) → F) (w : ℕ) (s : ℕ) :
    ∀ j ∈ layersVars (cutLayers f w s), s ≤ j.val := by
  intro j hj
  by_cases h : s < n
  · rw [cutLayers, dif_pos h] at hj
    rcases List.mem_cons.mp hj with rfl | hj'
    · exact Nat.le_refl _
    · exact Nat.le_of_succ_le (cutLayers_vars f w (s + 1) j hj')
  · rw [cutLayers, dif_neg h] at hj
    cases hj
termination_by n - s

private theorem cutLayers_nodup {n : ℕ} (f : (Fin n → Bool) → F) (w : ℕ) (s : ℕ) :
    VecNodup (layersVars (cutLayers f w s)) := by
  by_cases h : s < n
  · rw [cutLayers, dif_pos h]
    refine .cons (fun hm => ?_) (cutLayers_nodup f w (s + 1))
    have := cutLayers_vars f w (s + 1) _ hm
    simp at this
  · rw [cutLayers, dif_neg h]
    exact .nil
termination_by n - s

/-- **Carlyle–Paz / Fliess sufficiency (`carlyle_paz_sufficiency`).** If every prefix-cut Hankel
matrix of `f` has rank at most `w`, then `f` is computed by a read-once unary MBP of width `w`
(reading the bits in order). With `mbp_cut_rank` this makes the cut rank the exact width. -/
theorem carlyle_paz_sufficiency {n w : ℕ} (f : (Fin n → Bool) → F)
    (hRank : ∀ i, i ≤ n → (hankelAt f i).rank ≤ w) :
    ∃ M : MBP F n w, M.IsReadOnce ∧ ∀ x, evalBool (fieldModel F) M x = f x := by
  have hRank' : ∀ i, i ≤ n → finrank F (cutSpace f i) ≤ w := fun i hi =>
    (finrank_cutSpace f i).trans_le (hRank i hi)
  refine ⟨cutMbp f w, cutLayers_nodup f w 0, fun x => ?_⟩
  apply cutLayers_eval f w hRank' x 0 (Nat.zero_le n)
  have hrow : cutRow f 0 x = f := funext fun z => by
    show f (cutMerge 0 x z) = f z
    congr 1
  have hmem : cutRow f 0 x ∈ cutSpace f 0 := Submodule.subset_span ⟨x, rfl⟩
  rw [hrow] at hmem
  rw [hrow]
  exact cutCoeffs_spec f w 0 (hRank' 0 (Nat.zero_le n)) hmem

end CarlylePaz

section JaggedWidth

/-! ### Jagged interval placement needs width three

`jaggedIntervalMbp` recognizes `x < live ∧ y = off + x` with interleaved bit pairs. At an
interleaved cut after `t` bit pairs the prefix leaves one of three live states (carry, strictly
below), and the three residual functions are independent: the cut Hankel matrix has a
nonsingular `3 × 3` minor. So no schedule of width two separated at that cut computes the
relation. The minor needs one full block of `live` above the cut (`2^t ≤ live`): with
`live < 2^t` the state "no carry, not below" has an empty residual and the rank drops to two
(for example `k = 3, t = 2, off = 1, live = 1`). -/

/-- The `k`-bit vector of `n`, least significant bit first. -/
@[expose] def bitsOf (k n : ℕ) : Fin k → Bool := fun i => decide ((n / 2 ^ i.val) % 2 = 1)

theorem toNatBits_bitsOf : ∀ (k n : ℕ), toNatBits (bitsOf k n) = n % 2 ^ k
  | 0, n => by rw [Nat.pow_zero, Nat.mod_one]; rfl
  | k + 1, n => by
    have ht : tailFin (bitsOf (k + 1) n) = bitsOf k (n / 2) := by
      funext i
      simp only [tailFin, bitsOf]
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
    show (if bitsOf (k + 1) n ⟨0, Nat.zero_lt_succ k⟩ then 1 else 0) +
      2 * toNatBits (tailFin (bitsOf (k + 1) n)) = _
    rw [ht, toNatBits_bitsOf k (n / 2), Nat.pow_succ', Nat.mod_mul]
    simp only [bitsOf, Nat.pow_zero, Nat.div_one]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

private theorem div_pow_add_mul (a X t j : ℕ) (hj : j < t) :
    (a + 2 ^ t * X) / 2 ^ j % 2 = a / 2 ^ j % 2 := by
  have hs : 2 ^ t = 2 ^ j * (2 * 2 ^ (t - j - 1)) := by
    rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
  rw [hs, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j), Nat.mul_assoc,
    Nat.add_mul_mod_self_left]

private theorem div_pow_high (a X t j : ℕ) (ha : a < 2 ^ t) (hj : t ≤ j) :
    (a + 2 ^ t * X) / 2 ^ j = (2 ^ t * X) / 2 ^ j := by
  have hs : 2 ^ j = 2 ^ t * 2 ^ (j - t) := by rw [← Nat.pow_add]; congr 1; omega
  rw [hs, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos t), Nat.div_eq_of_lt ha, Nat.zero_add,
    Nat.mul_div_cancel_left _ (Nat.two_pow_pos t)]

theorem bitsOf_low (k t a X : ℕ) (j : Fin k) (hj : j.val < t) :
    bitsOf k (a + 2 ^ t * X) j = bitsOf k a j := by
  simp only [bitsOf, div_pow_add_mul a X t j.val hj]

theorem bitsOf_high (k t a X : ℕ) (ha : a < 2 ^ t) (j : Fin k) (hj : t ≤ j.val) :
    bitsOf k (a + 2 ^ t * X) j = bitsOf k (2 ^ t * X) j := by
  simp only [bitsOf, div_pow_high a X t j.val ha hj]

/-- Coordinates of `x` and `y` read before an interleaved cut after `t` bit pairs. -/
@[expose] def InterleavedLow (k t : ℕ) (i : Fin (k + k)) : Prop :=
  if i.val < k then i.val < t else i.val - k < t

private theorem nat_mul_lt_of_lt {P a Q : ℕ} (hP : 0 < P) (h : P * a < P * Q) : P * (a + 1) ≤ P * Q :=
  Nat.mul_le_mul_left P (Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left h))

/-- **Width three for jagged placement (`jagged_width_ge_three`).** Let `t` bit pairs be read
before the cut, with `off` and `live` not aligned to `2^t`, their low parts not summing to `2^t`,
and at least one full block of `live` above the cut. Any MBP whose layers split at that cut and
which computes `x < live ∧ y = off + x` has width at least three. -/
theorem jagged_width_ge_three {R : Type*} (C : CommRingModel R) [Nontrivial R] {k w t : ℕ}
    (off live : ℕ) (hFit : off + live ≤ 2 ^ k)
    (hOff : 0 < off % 2 ^ t) (hLive : 0 < live % 2 ^ t)
    (hNe : off % 2 ^ t + live % 2 ^ t ≠ 2 ^ t) (hBig : 2 ^ t ≤ live)
    (M : MBP R (k + k) w) (p q : List (Layer R (k + k) w)) (splitAt : M.layers = p ++ q)
    (hp : ∀ i ∈ layersVars p, InterleavedLow k t i)
    (hq : ∀ i ∈ layersVars q, ¬ InterleavedLow k t i)
    (computes : ∀ x y, evalBool2 C M x y =
      if toNatBits x < live ∧ toNatBits y = off + toNatBits x then C.one else C.zero) :
    3 ≤ w := by
  letI := commRingOfModel C
  have hP : 0 < 2 ^ t := Nat.two_pow_pos t
  set P := 2 ^ t with hPdef
  set Ol := off % P with hOldef
  set Ll := live % P with hLldef
  set A := P * (off / P) with hAdef
  set B := P * (live / P) with hBdef
  have hoff : off = A + Ol := (Nat.div_add_mod off P).symm
  have hlive : live = B + Ll := (Nat.div_add_mod live P).symm
  have hOlP : Ol < P := Nat.mod_lt _ hP
  have hLlP : Ll < P := Nat.mod_lt _ hP
  have hBP : P ≤ B := by
    have : 1 ≤ live / P := (Nat.le_div_iff_mul_le hP).mpr (by rw [Nat.one_mul]; exact hBig)
    calc P = P * 1 := (Nat.mul_one P).symm
      _ ≤ B := Nat.mul_le_mul_left P this
  have htk : t ≤ k := by
    have : 2 ^ t ≤ 2 ^ k := hBig.trans (Nat.le_trans (Nat.le_add_left live off) hFit)
    exact (Nat.pow_le_pow_iff_right (by decide)).mp this
  set Q := 2 ^ (k - t) with hQdef
  have hPQ : 2 ^ k = P * Q := by rw [hPdef, hQdef, ← Nat.pow_add]; congr 1; omega
  have hAP : A + P ≤ P * Q := by
    have h1 : P * (off / P) < P * Q := by omega
    have := nat_mul_lt_of_lt hP h1
    rw [Nat.mul_add, Nat.mul_one] at this
    exact this
  have hBQ : B + P ≤ P * Q := by
    have h1 : P * (live / P) < P * Q := by omega
    have := nat_mul_lt_of_lt hP h1
    rw [Nat.mul_add, Nat.mul_one] at this
    exact this
  have entry : ∀ x y : ℕ, x < 2 ^ k → y < 2 ^ k →
      evalBool C M (packPairVec (bitsOf k x) (bitsOf k y)) =
        if x < live ∧ y = off + x then 1 else 0 := by
    intro x y hx hy
    show evalBool2 C M (bitsOf k x) (bitsOf k y) = _
    rw [computes, toNatBits_bitsOf, toNatBits_bitsOf, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
    rfl
  have entry0 : ∀ x y : ℕ, x < 2 ^ k → live ≤ x →
      evalBool C M (packPairVec (bitsOf k x) (bitsOf k y)) = 0 := by
    intro x y hx hxl
    show evalBool2 C M (bitsOf k x) (bitsOf k y) = _
    rw [computes, toNatBits_bitsOf, Nat.mod_eq_of_lt hx, if_neg (fun h => absurd h.1 (Nat.not_lt.mpr hxl))]
    rfl
  have cut : ∀ (xl yl : Fin 3 → ℕ) (X Y : Fin 3 → ℕ), (∀ a, xl a < P) → (∀ a, yl a < P) →
      (Matrix.of fun a b => evalBool C M
        (packPairVec (bitsOf k (xl a + P * X b)) (bitsOf k (yl a + P * Y b)))).rank ≤ w := by
    intro xl yl X Y hxl hyl
    obtain ⟨L, T, h⟩ := mbp_cut_factorization C M p q splitAt
      (fun a b => packPairVec (bitsOf k (xl a + P * X b)) (bitsOf k (yl a + P * Y b)))
      (fun a => packPairVec (bitsOf k (xl a)) (bitsOf k (yl a)))
      (fun b => packPairVec (bitsOf k (P * X b)) (bitsOf k (P * Y b)))
      (by
        intro a b i hi
        have hl := hp i hi
        obtain ⟨iv, hiv⟩ := i
        simp only [InterleavedLow] at hl
        simp only [packPairVec]
        by_cases hik : iv < k
        · rw [if_pos hik] at hl
          rw [dif_pos hik, dif_pos hik]
          exact bitsOf_low k t _ _ _ hl
        · rw [if_neg hik] at hl
          rw [dif_neg hik, dif_neg hik]
          exact bitsOf_low k t _ _ _ hl)
      (by
        intro a b i hi
        have hl := hq i hi
        obtain ⟨iv, hiv⟩ := i
        simp only [InterleavedLow] at hl
        simp only [packPairVec]
        by_cases hik : iv < k
        · rw [if_pos hik] at hl
          rw [dif_pos hik, dif_pos hik]
          exact bitsOf_high k t _ _ (hxl a) _ (Nat.le_of_not_lt hl)
        · rw [if_neg hik] at hl
          rw [dif_neg hik, dif_neg hik]
          exact bitsOf_high k t _ _ (hyl a) _ (Nat.le_of_not_lt hl))
    exact hankel_rank_le_width _ L T h
  have rank3 : ∀ N : Matrix (Fin 3) (Fin 3) R, N.det = 1 → N.rank = 3 := by
    intro N hN
    rw [Matrix.rank_of_isUnit N ((Matrix.isUnit_iff_isUnit_det N).mpr (by rw [hN]; exact isUnit_one)),
      Fintype.card_fin]
  by_cases hs : Ol + Ll < P
  · have hA2 : A + P + P ≤ P * Q := by
      have h1 : P * (off / P + 1) < P * Q := by rw [Nat.mul_add, Nat.mul_one]; omega
      have := nat_mul_lt_of_lt hP h1
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at this
      exact this
    -- States (no carry, below), (carry, not below), (no carry, not below).
    have hm := cut ![0, P - 1, Ll] ![Ol, Ol - 1, Ll + Ol] ![live / P, 0, 0]
      ![live / P + off / P, off / P + 1, off / P]
      (fun a => by fin_cases a <;> (try simp) <;> omega) (fun a => by fin_cases a <;> (try simp) <;> omega)
    have hN : (Matrix.of fun a b => evalBool C M
        (packPairVec (bitsOf k (![0, P - 1, Ll] a + P * ![live / P, 0, 0] b))
          (bitsOf k (![Ol, Ol - 1, Ll + Ol] a + P * ![live / P + off / P, off / P + 1, off / P] b)))) =
        !![1, 0, 1; 0, 1, 0; 0, 0, 1] := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [Nat.mul_add, ← hAdef, ← hBdef] <;>
        first
        | (rw [entry0] <;> first | rfl | omega)
        | (rw [entry] <;> first
            | omega
            | (split_ifs with hc <;> first | rfl | (exfalso; omega) | (exfalso; exact hc ⟨by omega, by omega⟩)))
    have h3 := rank3 !![1, 0, 1; 0, 1, 0; 0, 0, 1] (by rw [Matrix.det_fin_three]; simp)
    calc 3 = (!![1, 0, 1; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) R).rank := h3.symm
      _ = _ := congrArg Matrix.rank hN.symm
      _ ≤ w := hm
  · have hs' : P < Ol + Ll := by omega
    have hAB2 : A + B + P + P ≤ P * Q := by
      have h1 : P * (off / P + live / P + 1) < P * Q := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
      have := nat_mul_lt_of_lt hP h1
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one] at this
      exact this
    -- States (no carry, below), (carry, not below), (carry, below).
    have hm := cut ![0, P - 1, Ll - 1] ![Ol, Ol - 1, Ll - 1 + Ol - P] ![live / P, 0, live / P]
      ![live / P + off / P, off / P + 1, live / P + off / P + 1]
      (fun a => by fin_cases a <;> (try simp) <;> omega) (fun a => by fin_cases a <;> (try simp) <;> omega)
    have hN : (Matrix.of fun a b => evalBool C M
        (packPairVec (bitsOf k (![0, P - 1, Ll - 1] a + P * ![live / P, 0, live / P] b))
          (bitsOf k (![Ol, Ol - 1, Ll - 1 + Ol - P] a +
            P * ![live / P + off / P, off / P + 1, live / P + off / P + 1] b)))) =
        !![1, 0, 0; 0, 1, 0; 0, 1, 1] := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [Nat.mul_add, ← hAdef, ← hBdef] <;>
        first
        | (rw [entry0] <;> first | rfl | omega)
        | (rw [entry] <;> first
            | omega
            | (split_ifs with hc <;> first | rfl | (exfalso; omega) | (exfalso; exact hc ⟨by omega, by omega⟩)))
    have h3 := rank3 !![1, 0, 0; 0, 1, 0; 0, 1, 1] (by rw [Matrix.det_fin_three]; simp)
    calc 3 = (!![1, 0, 0; 0, 1, 0; 0, 1, 1] : Matrix (Fin 3) (Fin 3) R).rank := h3.symm
      _ = _ := congrArg Matrix.rank hN.symm
      _ ≤ w := hm

/-- **Width three is tight for `jaggedIntervalMbp`.** It has width three, and any MBP computing the
same relation with its layers separated at an interleaved cut (under the conditions of
`jagged_width_ge_three`) has width at least three. -/
theorem jaggedIntervalMbp_width_tight {R : Type*} (C : CommRingModel R) [Nontrivial R] {k w t : ℕ}
    (off live : ℕ) (hFit : off + live ≤ 2 ^ k)
    (hOff : 0 < off % 2 ^ t) (hLive : 0 < live % 2 ^ t)
    (hNe : off % 2 ^ t + live % 2 ^ t ≠ 2 ^ t) (hBig : 2 ^ t ≤ live)
    (M : MBP R (k + k) w) (p q : List (Layer R (k + k) w)) (splitAt : M.layers = p ++ q)
    (hp : ∀ i ∈ layersVars p, InterleavedLow k t i)
    (hq : ∀ i ∈ layersVars q, ¬ InterleavedLow k t i)
    (same : ∀ x y, evalBool2 C M x y = evalBool2 C (jaggedIntervalMbp C off live hFit) x y) :
    3 ≤ w :=
  jagged_width_ge_three C off live hFit hOff hLive hNe hBig M p q splitAt hp hq
    (fun x y => (same x y).trans (jaggedIntervalMbp_evalBool C off live hFit x y))

end JaggedWidth


section BankFibers

open scoped Classical

variable {m : ℕ} {B S : Type*} [AddCommGroup B] [Module (ZMod 2) B]
    [AddCommGroup S] [Module (ZMod 2) S]
    (U : (Fin m → ZMod 2) →ₗ[ZMod 2] B) (P : (Fin m → ZMod 2) →ₗ[ZMod 2] B × S)

/-- The first component of the word address is the bank. Equal bank fibers
can therefore only be larger, with equality exactly at equal ranks. -/
theorem bank_kernel_eq_iff_rank_eq (h : ∀ x, (P x).1 = U x) :
    LinearMap.ker U = LinearMap.ker P ↔
      finrank (ZMod 2) (LinearMap.range P) = finrank (ZMod 2) (LinearMap.range U) := by
  have sub : LinearMap.ker P ≤ LinearMap.ker U := by
    intro x hx
    rw [LinearMap.mem_ker, ← h, LinearMap.mem_ker.mp hx]
    rfl
  have u := U.finrank_range_add_finrank_ker
  have p := P.finrank_range_add_finrank_ker
  constructor
  · intro he
    rw [he] at u
    omega
  · intro he
    exact (Submodule.eq_of_le_of_finrank_eq sub (by omega)).symm

/-- Lemma 9.4 per transaction. Dividing by the full-word kernel counts
distinct words sharing a bank, so broadcasts cost only one access. -/
theorem wavefront_kernel_card (h : ∀ x, (P x).1 = U x) :
    Fintype.card (LinearMap.ker U) =
      2 ^ (finrank (ZMod 2) (LinearMap.range P) - finrank (ZMod 2) (LinearMap.range U)) *
      Fintype.card (LinearMap.ker P) := by
  have sub : LinearMap.ker P ≤ LinearMap.ker U := by
    intro x hx
    rw [LinearMap.mem_ker, ← h, LinearMap.mem_ker.mp hx]
    rfl
  have dim := Submodule.finrank_mono sub
  have u := U.finrank_range_add_finrank_ker
  have p := P.finrank_range_add_finrank_ker
  rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker U),
      Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker P), ZMod.card,
      ← pow_add]
  congr 1
  omega

end BankFibers

section TwoPhaseComplement

/-! ### Two-phase bank complement (`2505.23819` Lemmas 9.5 and 9.6)

A bank-index subspace `H` serves a write phase `U` and a read phase `W` without conflicts when it
meets each of them only in `0`. Its dimension is at most `d - max(dim U, dim W)`, and that bound
is attained. The executable checker of `Aurora.Proof.TealLayout` certifies both properties. -/

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Lemma 9.5, upper bound. -/
theorem twoPhase_finrank_le (U W H : Submodule K V) (hU : H ⊓ U = ⊥) (hW : H ⊓ W = ⊥) :
    finrank K H + max (finrank K U) (finrank K W) ≤ finrank K V := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq H U
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq H W
  rw [hU, finrank_bot] at h1
  rw [hW, finrank_bot] at h2
  have l1 := Submodule.finrank_le (H ⊔ U)
  have l2 := Submodule.finrank_le (H ⊔ W)
  rcases le_total (finrank K U) (finrank K W) with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

private theorem exists_not_mem_union (U W : Submodule K V) (hU : U ≠ ⊤) (hW : W ≠ ⊤) :
    ∃ v : V, v ∉ U ∧ v ∉ W := by
  have outside : ∀ S : Submodule K V, S ≠ ⊤ → ∃ v, v ∉ S := fun S hS => by
    by_contra h
    push_neg at h
    exact hS (eq_top_iff.mpr fun x _ => h x)
  by_cases hUW : U ≤ W
  · obtain ⟨v, hv⟩ := outside W hW
    exact ⟨v, fun h => hv (hUW h), hv⟩
  · by_cases hWU : W ≤ U
    · obtain ⟨v, hv⟩ := outside U hU
      exact ⟨v, hv, fun h => hv (hWU h)⟩
    · obtain ⟨u, huU, huW⟩ := SetLike.not_le_iff_exists.mp hUW
      obtain ⟨w, hwW, hwU⟩ := SetLike.not_le_iff_exists.mp hWU
      refine ⟨u + w, fun h => hwU ?_, fun h => huW ?_⟩
      · simpa using U.sub_mem h huU
      · simpa using W.sub_mem h hwW

private theorem smul_mem_iff_of_ne {U : Submodule K V} {v : V} (hv : v ∉ U) {a : K}
    (h : a • v ∈ U) : a = 0 := by
  by_contra ha
  exact hv (by simpa [smul_smul, inv_mul_cancel₀ ha] using U.smul_mem a⁻¹ h)

private theorem finrank_sup_singleton (U : Submodule K V) {v : V} (hv : v ∉ U) :
    finrank K ↥(U ⊔ K ∙ v) = finrank K U + 1 := by
  have hdis : U ⊓ K ∙ v = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨hxU, hxv⟩ := Submodule.mem_inf.mp hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxv
    rw [smul_mem_iff_of_ne hv hxU, zero_smul]
    exact Submodule.zero_mem _
  have hv0 : v ≠ 0 := fun h0 => hv (h0 ▸ U.zero_mem)
  have h := Submodule.finrank_sup_add_finrank_inf_eq U (K ∙ v)
  rw [hdis, finrank_bot, add_zero, finrank_span_singleton hv0] at h
  exact h

private theorem avoid_step (U W H : Submodule K V) {v : V} (hvU : v ∉ U)
    (hH : H ⊓ (U ⊔ K ∙ v) = ⊥) : (K ∙ v ⊔ H) ⊓ U = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨hxH, hxU⟩ := Submodule.mem_inf.mp hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hxH
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
  have hzU : z ∈ U ⊔ K ∙ v := by
    have hz' : z = (a • v + z) - a • v := by abel
    rw [hz']
    exact Submodule.sub_mem _ (Submodule.mem_sup_left hxU)
      (Submodule.mem_sup_right (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self v)))
  have hz0 : z = 0 := by
    have hzi : z ∈ H ⊓ (U ⊔ K ∙ v) := Submodule.mem_inf.mpr ⟨hz, hzU⟩
    rw [hH] at hzi
    exact (Submodule.mem_bot K).mp hzi
  subst hz0
  rw [add_zero] at hxU ⊢
  rw [smul_mem_iff_of_ne hvU hxU, zero_smul]
  exact Submodule.zero_mem _

/-- Lemma 9.5, existence: some subspace meets `U` and `W` only in `0` and has dimension exactly
`d - max(dim U, dim W)`. Each step adds a vector outside `U ∪ W`, which exists over every field
(two proper subspaces never cover the space). -/
theorem twoPhase_exists (U W : Submodule K V) :
    ∃ H : Submodule K V, H ⊓ U = ⊥ ∧ H ⊓ W = ⊥ ∧
      finrank K H + max (finrank K U) (finrank K W) = finrank K V := by
  suffices key : ∀ k (U W : Submodule K V), finrank K V - max (finrank K U) (finrank K W) = k →
      ∃ H : Submodule K V, H ⊓ U = ⊥ ∧ H ⊓ W = ⊥ ∧ finrank K H = k by
    obtain ⟨H, h1, h2, h3⟩ := key _ U W rfl
    have := Submodule.finrank_le U
    have := Submodule.finrank_le W
    refine ⟨H, h1, h2, ?_⟩
    rw [h3]
    rcases le_total (finrank K U) (finrank K W) with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  intro k
  induction k with
  | zero => intro U W _; exact ⟨⊥, bot_inf_eq _, bot_inf_eq _, by simp⟩
  | succ k ih =>
    intro U W hk
    have hU : U ≠ ⊤ := fun h => by
      rw [h, finrank_top] at hk
      have := le_max_left (finrank K V) (finrank K W)
      omega
    have hW : W ≠ ⊤ := fun h => by
      rw [h, finrank_top] at hk
      have := le_max_right (finrank K U) (finrank K V)
      omega
    obtain ⟨v, hvU, hvW⟩ := exists_not_mem_union U W hU hW
    have dU := finrank_sup_singleton U hvU
    have dW := finrank_sup_singleton W hvW
    obtain ⟨H', h1, h2, h3⟩ := ih (U ⊔ K ∙ v) (W ⊔ K ∙ v) (by
      rw [dU, dW, max_add_add_right]
      omega)
    refine ⟨K ∙ v ⊔ H', avoid_step U W H' hvU h1, avoid_step W U H' hvW h2, ?_⟩
    have hdis : K ∙ v ⊓ H' = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨hxv, hxH⟩ := Submodule.mem_inf.mp hx
      have hxi : x ∈ H' ⊓ (U ⊔ K ∙ v) := Submodule.mem_inf.mpr ⟨hxH, Submodule.mem_sup_right hxv⟩
      rwa [h1] at hxi
    have hv0 : v ≠ 0 := fun h0 => hvU (h0 ▸ U.zero_mem)
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ v) H'
    rw [hdis, finrank_bot, add_zero, finrank_span_singleton hv0, h3] at hsum
    omega

end TwoPhaseComplement

section BooleanBridge

@[expose] def bit2 (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Interpret the executable rectangular Boolean matrix over the prime field. -/
@[expose] def layoutLinear {n m : ℕ} (A : F2Rect n m) :
    (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
  (Matrix.of (fun i j => bit2 (A i j))).mulVecLin

private theorem bit2_sum {m : ℕ} (v : Fin m → Bool) :
    bit2 (finSum gf2RingModel v) = ∑ i, bit2 (v i) := by
  have add : ∀ a b, bit2 (xor a b) = bit2 a + bit2 b := by decide
  induction m with
  | zero => simp [finSum, gf2RingModel, bit2]
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    change bit2 (xor (v 0) (finSum gf2RingModel (tailFin v))) = _
    rw [add, ih]
    rfl

theorem layoutLinear_eval {n m : ℕ} (A : F2Rect n m) (v : Fin m → Bool) :
    layoutLinear A (bit2 ∘ v) = bit2 ∘ f2MatVec A v := by
  funext i
  change (∑ j, bit2 (A i j) * bit2 (v j)) =
    bit2 (finSum gf2RingModel fun j => A i j && v j)
  rw [bit2_sum]
  exact Finset.sum_congr rfl fun j _ => (show ∀ a b, bit2 a * bit2 b = bit2 (a && b)
    from by decide) (A i j) (v j)

private theorem layoutLinear_zero_iff {n m : ℕ} (A : F2Rect n m) (v : Fin m → Bool) :
    layoutLinear A (bit2 ∘ v) = 0 ↔ f2MatVec A v = fun _ => false := by
  rw [layoutLinear_eval, funext_iff, funext_iff]
  simp only [Function.comp_apply, Pi.zero_apply, show ∀ b, bit2 b = 0 ↔ b = false from by decide]

private theorem rank_extend_iff {b s m : ℕ} (B : F2Rect b m) (S : F2Rect s m) :
    f2MatRank b m (f2RectToList B) = f2MatRank (b+s) m (f2RectToList (f2RectVStack B S)) ↔
    finrank (ZMod 2) ((layoutLinear B).prod (layoutLinear S)).range =
      finrank (ZMod 2) (layoutLinear B).range := by
  let U := layoutLinear B
  let V := layoutLinear S
  rw [f2MatRank_vstack_eq_iff_kernel_sub,
    ← bank_kernel_eq_iff_rank_eq U (U.prod V) (fun _ => rfl), LinearMap.ker_prod,
    eq_comm (a := LinearMap.ker U), inf_eq_left]
  constructor
  · intro h x hx
    have cover : ∀ a : ZMod 2, ∃ b : Bool, bit2 b = a := by decide
    choose v hv using fun i => cover (x i)
    have he : x = bit2 ∘ v := (funext hv).symm
    rw [he, LinearMap.mem_ker] at hx ⊢
    exact (layoutLinear_zero_iff S v).mpr (h v ((layoutLinear_zero_iff B v).mp hx))
  · intro h v hv
    exact (layoutLinear_zero_iff S v).mp (LinearMap.mem_ker.mp
      (h (LinearMap.mem_ker.mpr ((layoutLinear_zero_iff B v).mpr hv))))

/-- The executable conflict checker accepts precisely when the Mathlib
rank difference vanishes. This does not assume a faithful thread map. -/
theorem phase_check_iff_finrank {b s k m : ℕ}
    (bank : F2Rect b k) (seg : F2Rect s k) (swiz : F2Rect k k) (phase : F2Rect k m) :
    let A := f2MatMul swiz phase
    let U := layoutLinear (f2MatMul bank A)
    let V := layoutLinear (f2MatMul seg A)
    checkPhaseVectorizedBankConflict bank seg swiz phase = true ↔
      finrank (ZMod 2) (LinearMap.range (U.prod V)) = finrank (ZMod 2) (LinearMap.range U) := by
  let A := f2MatMul swiz phase
  let B := f2MatMul bank A
  let S := f2MatMul seg A
  have stacked : f2MatMul (f2RectVStack bank seg) A = f2RectVStack B S := by
    funext i j
    by_cases hi : i.val < b <;> simp only [f2MatMul, f2RectVStack, hi, ↓reduceDIte, B, S]
  change (f2MatRank b m (f2RectToList B) ==
    f2MatRank (b+s) m (f2RectToList (f2MatMul (f2RectVStack bank seg) A))) = true ↔ _
  rw [stacked, beq_iff_eq]
  exact rank_extend_iff B S

private theorem stack_kernel {b s m : ℕ} (U : F2Rect b m) (V : F2Rect s m) :
    (layoutLinear (f2RectVStack U V)).ker = ((layoutLinear U).prod (layoutLinear V)).ker := by
  rw [LinearMap.ker_prod]
  ext x
  simp only [Submodule.mem_inf, LinearMap.mem_ker]
  have top (i : Fin b) :
      layoutLinear (f2RectVStack U V) x (i.castAdd s) = layoutLinear U x i := by
    simp only [layoutLinear, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      f2RectVStack, Fin.val_castAdd, i.isLt, ↓reduceDIte]
  have bot (j : Fin s) :
      layoutLinear (f2RectVStack U V) x (Fin.natAdd b j) = layoutLinear V x j := by
    simp only [layoutLinear, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      f2RectVStack, Fin.val_natAdd, Nat.not_lt.mpr (Nat.le_add_right b j.val),
      ↓reduceDIte, Nat.add_sub_cancel_left]
  constructor
  · intro h
    exact ⟨funext fun i => (top i).symm.trans (congrFun h _),
      funext fun j => (bot j).symm.trans (congrFun h _)⟩
  · rintro ⟨hU, hV⟩
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact (top j).trans (congrFun hU j)
    · exact (bot j).trans (congrFun hV j)

private theorem same_rank_of_kernel {m : ℕ} {B S : Type*}
    [AddCommGroup B] [Module (ZMod 2) B] [AddCommGroup S] [Module (ZMod 2) S]
    (f : (Fin m → ZMod 2) →ₗ[ZMod 2] B) (g : (Fin m → ZMod 2) →ₗ[ZMod 2] S)
    (h : f.ker = g.ker) :
    finrank (ZMod 2) f.range = finrank (ZMod 2) g.range := by
  have hf := f.finrank_range_add_finrank_ker
  rw [h] at hf
  exact Nat.add_right_cancel (hf.trans g.finrank_range_add_finrank_ker.symm)

/-- The executable pivot count equals Mathlib rank, including singular
rectangular maps. At each step both ranks grow by at most one, and the
kernel test identifies exactly the steps on which they stay constant. -/
theorem f2MatRank_eq_finrank {n m : ℕ} (A : F2Rect n m) :
    f2MatRank n m (f2RectToList A) = finrank (ZMod 2) (layoutLinear A).range := by
  induction n with
  | zero =>
    have h := (layoutLinear A).range.finrank_le
    rw [Module.finrank_pi, Fintype.card_fin] at h
    change 0 = _
    exact (Nat.eq_zero_of_le_zero h).symm
  | succ n ih =>
    let U : F2Rect n m := fun i => A i.castSucc
    let V : F2Rect 1 m := fun _ => A (Fin.last n)
    have hs : A = f2RectVStack U V := by
      funext i j
      unfold f2RectVStack
      split
      · rfl
      · exact congrArg (fun z => A z j) (Fin.ext (by simp only [Fin.val_last]; omega))
    have he := rank_extend_iff U V
    have eq := same_rank_of_kernel _ _ (stack_kernel U V)
    rw [← eq] at he
    have ge := f2MatRank_le_vstack U V
    have le := f2MatRank_snoc_le U V
    have base := ih U
    let f := layoutLinear U
    let g := layoutLinear V
    have hr : (f.prod g).ker = (f.rangeRestrict.prod g).ker := by
      rw [LinearMap.ker_prod, LinearMap.ker_prod, LinearMap.ker_rangeRestrict]
    have upper := (f.rangeRestrict.prod g).range.finrank_le
    rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin,
      ← same_rank_of_kernel _ _ hr, ← eq] at upper
    have sub : (layoutLinear (f2RectVStack U V)).ker ≤ (layoutLinear U).ker := by
      rw [stack_kernel, LinearMap.ker_prod]
      exact inf_le_left
    have lower := Submodule.finrank_mono sub
    have h₁ := (layoutLinear U).finrank_range_add_finrank_ker
    have h₂ := (layoutLinear (f2RectVStack U V)).finrank_range_add_finrank_ker
    rw [hs]
    change finrank (ZMod 2) (layoutLinear (f2RectVStack U V)).range ≤
      finrank (ZMod 2) (layoutLinear U).range + 1 at upper
    omega

open scoped Classical in
/-- The value returned by the executable counter multiplies the number of
threads per word to give the number of threads per bank. -/
theorem executable_wavefront_card {b s m : ℕ} (U : F2Rect b m) (V : F2Rect s m) :
    Fintype.card (layoutLinear U).ker =
      phaseBankConflictWavefronts U (f2RectVStack U V) *
        Fintype.card (layoutLinear (f2RectVStack U V)).ker := by
  rw [phaseBankConflictWavefronts, f2MatRank_eq_finrank, f2MatRank_eq_finrank,
    same_rank_of_kernel _ _ (stack_kernel U V), stack_kernel]
  exact wavefront_kernel_card _ _ (fun _ => rfl)


/-- Span of the rows of a Boolean matrix over $\mathbb{F}_2$. -/
@[expose] def rowSpan {r d : ℕ} (A : F2Rect r d) : Submodule (ZMod 2) (Fin d → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range fun i => bit2 ∘ A i)

/-- The executable echelon rank is the dimension of the row span. -/
theorem f2MatRank_eq_finrank_rowSpan {r d : ℕ} (A : F2Rect r d) :
    f2MatRank r d (f2RectToList A) = finrank (ZMod 2) (rowSpan A) := by
  rw [f2MatRank_eq_finrank]
  unfold layoutLinear
  rw [Matrix.range_mulVecLin]
  have h1 : finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (Matrix.of fun i j => bit2 (A i j)).col)) =
      (Matrix.of fun i j => bit2 (A i j)).rank := by
    rw [Matrix.finrank_span_range_col]
  rw [h1, Matrix.rank_eq_finrank_span_row]
  rfl

theorem rowSpan_vstack {a h d : ℕ} (U : F2Rect a d) (H : F2Rect h d) :
    rowSpan (f2RectVStack U H) = rowSpan U ⊔ rowSpan H := by
  unfold rowSpan
  rw [← Submodule.span_union]
  congr 1
  ext v
  simp only [Set.mem_range, Set.mem_union]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i.val < a
    · exact Or.inl ⟨⟨i.val, hi⟩, by funext j; simp [f2RectVStack, hi]⟩
    · exact Or.inr ⟨⟨i.val - a, by omega⟩, by funext j; simp [f2RectVStack, hi]⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨Fin.castAdd h i, by funext j; simp [f2RectVStack]⟩
    · exact ⟨Fin.natAdd a i, by funext j; simp [f2RectVStack]⟩

/-- **Two-phase checker soundness and optimality (`checkTwoPhaseComplement_sound`, Lemmas 9.5 and
9.6).** An accepted `H` meets the write and read subspaces only in `0`, has dimension
`d - max(dim U, dim V)`, and no subspace avoiding both phases is larger. -/
theorem checkTwoPhaseComplement_sound {a c d : ℕ} (U : F2Rect a d) (V : F2Rect c d)
    (H : List (Fin d → Bool)) (h : checkTwoPhaseComplement U V H = true) :
    rowSpan (listMat H) ⊓ rowSpan U = ⊥ ∧ rowSpan (listMat H) ⊓ rowSpan V = ⊥ ∧
      finrank (ZMod 2) (rowSpan (listMat H)) +
        max (finrank (ZMod 2) (rowSpan U)) (finrank (ZMod 2) (rowSpan V)) = d ∧
      ∀ W : Submodule (ZMod 2) (Fin d → ZMod 2), W ⊓ rowSpan U = ⊥ → W ⊓ rowSpan V = ⊥ →
        finrank (ZMod 2) W ≤ finrank (ZMod 2) (rowSpan (listMat H)) := by
  unfold checkTwoPhaseComplement at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hU, hV⟩, hD⟩ := h
  rw [f2MatRank_eq_finrank_rowSpan, f2MatRank_eq_finrank_rowSpan, rowSpan_vstack] at hU hV
  rw [f2MatRank_eq_finrank_rowSpan, f2MatRank_eq_finrank_rowSpan] at hD
  have hHle : finrank (ZMod 2) (rowSpan (listMat H)) ≤ H.length := by
    unfold rowSpan
    exact (finrank_range_le_card _).trans (by rw [Fintype.card_fin])
  have e1 := Submodule.finrank_sup_add_finrank_inf_eq (rowSpan U) (rowSpan (listMat H))
  have e2 := Submodule.finrank_sup_add_finrank_inf_eq (rowSpan V) (rowSpan (listMat H))
  have i1 : finrank (ZMod 2) ↥(rowSpan U ⊓ rowSpan (listMat H)) = 0 := by omega
  have i2 : finrank (ZMod 2) ↥(rowSpan V ⊓ rowSpan (listMat H)) = 0 := by omega
  have hLen : finrank (ZMod 2) (rowSpan (listMat H)) = H.length := by omega
  refine ⟨?_, ?_, by rw [hLen]; exact hD, fun W hWU hWV => ?_⟩
  · rw [inf_comm]; exact Submodule.finrank_eq_zero.mp i1
  · rw [inf_comm]; exact Submodule.finrank_eq_zero.mp i2
  · have hb := twoPhase_finrank_le (rowSpan U) (rowSpan V) W hWU hWV
    rw [Module.finrank_fin_fun] at hb
    rcases le_total (finrank (ZMod 2) (rowSpan U)) (finrank (ZMod 2) (rowSpan V)) with hm | hm
    · rw [max_eq_right hm] at hb hD; omega
    · rw [max_eq_left hm] at hb hD; omega

private theorem bit2_injective : ∀ a b : Bool, bit2 a = bit2 b → a = b := by decide

private theorem bit2_cover {d : ℕ} (y : Fin d → ZMod 2) : ∃ v : Fin d → Bool, bit2 ∘ v = y := by
  have cover : ∀ a : ZMod 2, ∃ b : Bool, bit2 b = a := by decide
  choose g hg using cover
  exact ⟨g ∘ y, funext fun i => hg (y i)⟩

/-- **Surjectivity in Mathlib terms (`isSurjectiveLayout_iff_surjective_linear`, Def. 4.5).** The
executable gate accepts exactly the layouts whose matrix is onto $\mathbb{F}_2^d$. -/
theorem isSurjectiveLayout_iff_surjective_linear {r t w b d : ℕ}
    (L : F2DistributedLayout r t w b d) :
    isSurjectiveLayout L = true ↔ Function.Surjective (layoutLinear L.toMat) := by
  rw [isSurjectiveLayout_iff_surjective]
  constructor
  · intro h y'
    obtain ⟨y, rfl⟩ := bit2_cover y'
    obtain ⟨vReg, vThr, vWrp, vBlk, hy⟩ := h y
    refine ⟨bit2 ∘ F2DistributedLayout.packCoords vReg vThr vWrp vBlk, ?_⟩
    rw [layoutLinear_eval, ← F2DistributedLayout.apply_eq_toMat, hy]
  · intro h y
    obtain ⟨x', hx'⟩ := h (bit2 ∘ y)
    obtain ⟨x, rfl⟩ := bit2_cover x'
    rw [layoutLinear_eval] at hx'
    have hxy : f2MatVec L.toMat x = y := funext fun i => bit2_injective _ _ (congrFun hx' i)
    obtain ⟨vReg, vThr, vWrp, vBlk, hp⟩ := packCoords_surjective x
    exact ⟨vReg, vThr, vWrp, vBlk, by rw [F2DistributedLayout.apply_eq_toMat, hp, hxy]⟩

/-- No address shear that adds only segment bits to banks can exceed the
target. In particular, extra vector bits outside the projections cannot be
used as sources. The matrix D may mix arbitrary address coordinates. -/
theorem segmentShear_rank_le {b s k m : ℕ} (B : F2Rect b k) (S : F2Rect s k)
    (A : F2Rect k m) (D : F2Rect k s) :
    f2MatRank b m (f2RectToList (f2MatMul B (f2MatMul (segmentShear D S) A))) ≤
      xorSwizzleTarget B S A := by
  let P := f2MatMul (f2RectVStack B S) A
  let W := f2MatMul B (f2MatMul (segmentShear D S) A)
  have stacked : P = f2RectVStack (f2MatMul B A) (f2MatMul S A) := by
    funext i j
    by_cases hi : i.val < b <;> simp only [P, f2MatMul, f2RectVStack, hi, ↓reduceDIte]
  have sub : (layoutLinear P).ker ≤ (layoutLinear W).ker := by
    intro x hx
    have cover : ∀ a : ZMod 2, ∃ t : Bool, bit2 t = a := by decide
    choose v hv using fun i => cover (x i)
    have he : x = bit2 ∘ v := (funext hv).symm
    rw [stacked, stack_kernel, LinearMap.ker_prod, Submodule.mem_inf, he,
      LinearMap.mem_ker, LinearMap.mem_ker, layoutLinear_zero_iff, layoutLinear_zero_iff,
      f2MatVec_mul, f2MatVec_mul] at hx
    rw [he, LinearMap.mem_ker, layoutLinear_zero_iff]
    have fixed : f2MatVec (segmentShear D S) (f2MatVec A v) = f2MatVec A v := by
      let y := f2MatVec A v
      funext i
      have hd : (fun j => segmentShear D S i j && y j) =
          fun j => gf2RingModel.add (f2Identity k i j && y j)
                                    (f2MatMul D S i j && y j) := by
        funext j
        exact gf2RingModel.right_distrib _ _ _
      change finSum gf2RingModel (fun j => segmentShear D S i j && y j) = y i
      rw [hd, finSum_add]
      change xor (f2MatVec (f2Identity k) y i) (f2MatVec (f2MatMul D S) y i) = y i
      rw [f2MatVec_id, f2MatVec_mul, show f2MatVec S y = _ from hx.2, f2MatVec_zero,
        Bool.xor_false]
    unfold W
    rw [f2MatVec_mul, f2MatVec_mul, fixed]
    exact hx.1
  rw [xorSwizzleTarget, f2MatRank_eq_finrank, f2MatRank_eq_finrank]
  apply le_min
  · simpa using (layoutLinear W).range.finrank_le
  · have h := Submodule.finrank_mono sub
    have hP := (layoutLinear P).finrank_range_add_finrank_ker
    have hW := (layoutLinear W).finrank_range_add_finrank_ker
    change finrank (ZMod 2) (layoutLinear W).range ≤ finrank (ZMod 2) (layoutLinear P).range
    omega

/-- A successful certificate dominates every alternative segment shear. -/
theorem certified_swizzle_maximal {b s k m : ℕ} (B : F2Rect b k) (S : F2Rect s k)
    (A : F2Rect k m) (h : checkXorSwizzleOptimal B S A = true) (D : F2Rect k s) :
    let M := synthesizeXorSwizzle b s k m B S A
    f2MatRank b m (f2RectToList (f2MatMul B (f2MatMul (segmentShear D S) A))) ≤
      f2MatRank b m (f2RectToList (f2MatMul B (f2MatMul M A))) :=
  (segmentShear_rank_le B S A D).trans_eq (checkXorSwizzleOptimal_sound B S A h).2.2.symm


end BooleanBridge


section Euclidean

/-- Use the ℓ² metric explicitly. The default function-space metric is ℓ∞. -/
@[expose] def euclideanDistance {d : ℕ} (a b : Fin d → ℝ) : ℝ :=
  dist (WithLp.toLp 2 a : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 b)

@[expose] def trianglePerimeter {d : ℕ} (a b c : Fin d → ℝ) : ℝ :=
  euclideanDistance a b + euclideanDistance b c + euclideanDistance c a

@[expose] def projectedPerimeter {d : ℕ} (a b c : Fin d → ℝ) (i : Fin d) : ℝ :=
  |a i - b i| + |b i - c i| + |c i - a i|

/-- A round trip costs at least twice the direct distance. -/
theorem twice_edge_le_perimeter {d : ℕ} (a b c : Fin d → ℝ) :
    2 * euclideanDistance a b ≤ trianglePerimeter a b c := by
  unfold trianglePerimeter euclideanDistance
  rw [two_mul, add_assoc]
  apply add_le_add_right
  rw [dist_comm]
  exact dist_triangle _ _ _

theorem coordinate_le_euclidean {d : ℕ} (a b : Fin d → ℝ) (i : Fin d) :
    |a i - b i| ≤ euclideanDistance a b := by
  rw [← Real.dist_eq]
  exact PiLp.dist_apply_le (WithLp.toLp 2 a : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 b) i

theorem projectedPerimeter_le {d : ℕ} (a b c : Fin d → ℝ) (i : Fin d) :
    projectedPerimeter a b c i ≤ trianglePerimeter a b c :=
  add_le_add (add_le_add (coordinate_le_euclidean a b i) (coordinate_le_euclidean b c i))
    (coordinate_le_euclidean c a i)

private theorem equal_projection {a b : Fin 2 → ℝ} {i j : Fin 2} (hij : i ≠ j)
    (he : |a i - b i| = euclideanDistance a b) : a j = b j := by
  have sq : euclideanDistance a b ^ 2 =
      (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
    rw [euclideanDistance, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs]
  rw [← he, sq_abs] at sq
  have casesIJ : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
  rcases casesIJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> nlinarith

/-- Nonzero signed area excludes equality on either axis. -/
theorem projectedPerimeter_strict {a b c : Fin 2 → ℝ}
    (area : (b 0 - a 0) * (c 1 - a 1) ≠ (b 1 - a 1) * (c 0 - a 0)) (i : Fin 2) :
    projectedPerimeter a b c i < trianglePerimeter a b c := by
  refine lt_of_le_of_ne (projectedPerimeter_le a b c i) ?_
  intro he
  have ab := coordinate_le_euclidean a b i
  have bc := coordinate_le_euclidean b c i
  have ca := coordinate_le_euclidean c a i
  unfold projectedPerimeter trianglePerimeter at he
  have h (j : Fin 2) (hne : i ≠ j) : a j = b j ∧ c j = a j :=
    ⟨equal_projection hne (by linarith), equal_projection hne (by linarith)⟩
  apply area
  by_cases hi : i = 0
  · obtain ⟨h₁, h₂⟩ := h 1 (by omega)
    rw [← h₁, h₂, sub_self, mul_zero, zero_mul]
  · obtain ⟨h₁, h₂⟩ := h 0 hi
    rw [← h₁, h₂, sub_self, mul_zero, zero_mul]

end Euclidean

section Laplacian

open Matrix
open scoped Matrix

variable {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
    (u v : E → V) (w : E → ℝ)

/-- One row per edge. This convention counts parallel edges separately
and a loop has zero incidence. -/
@[expose] def edgeIncidence : Matrix E V ℝ :=
  Matrix.of fun e i => (if u e = i then 1 else 0) - (if v e = i then 1 else 0)

@[expose] def weightedLaplacian : Matrix V V ℝ :=
  (edgeIncidence u v)ᵀ * Matrix.diagonal w * edgeIncidence u v

theorem weightedLaplacian_psd (hw : ∀ e, 0 ≤ w e) :
    (weightedLaplacian u v w).PosSemidef := by
  have hd : (Matrix.diagonal w).PosSemidef := Matrix.PosSemidef.diagonal hw
  simpa only [weightedLaplacian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hd.conjTranspose_mul_mul_same (edgeIncidence u v)

variable [Fintype V]

theorem weightedLaplacian_energy (x : V → ℝ) :
    x ⬝ᵥ (weightedLaplacian u v w *ᵥ x) =
      ∑ e, w e * (x (u e) - x (v e)) ^ 2 := by
  have row (e : E) : (edgeIncidence u v *ᵥ x) e = x (u e) - x (v e) := by
    simp [Matrix.mulVec, dotProduct, edgeIncidence, sub_mul, Finset.sum_sub_distrib]
  rw [weightedLaplacian, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  apply Finset.sum_congr rfl
  intro e _
  rw [Matrix.mulVec_diagonal, row]
  ring

omit [DecidableEq E] [DecidableEq V] [Fintype V] in
/-- Only crossing edges need a separation hypothesis. -/
theorem laplacian_cut_floor (x : V → ℝ) (side : V → Bool) {δ : ℝ} (hδ : 0 ≤ δ)
    (hw : ∀ e, 0 ≤ w e) (sep : ∀ e, side (u e) ≠ side (v e) → δ ≤ |x (u e) - x (v e)|) :
    δ ^ 2 * (∑ e ∈ Finset.univ.filter (fun e => side (u e) ≠ side (v e)), w e) ≤
      ∑ e, w e * (x (u e) - x (v e)) ^ 2 := by
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro e _
  split
  · next he =>
      have sq := pow_le_pow_left₀ hδ (sep e he) 2
      rw [sq_abs] at sq
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left sq (hw e)
  · exact mul_nonneg (hw e) (sq_nonneg _)

theorem weightedLaplacian_cut_floor (x : V → ℝ) (side : V → Bool) {δ : ℝ} (hδ : 0 ≤ δ)
    (hw : ∀ e, 0 ≤ w e) (sep : ∀ e, side (u e) ≠ side (v e) → δ ≤ |x (u e) - x (v e)|) :
    δ ^ 2 * (∑ e ∈ Finset.univ.filter (fun e => side (u e) ≠ side (v e)), w e) ≤
      x ⬝ᵥ (weightedLaplacian u v w *ᵥ x) := by
  rw [weightedLaplacian_energy]
  exact laplacian_cut_floor u v w x side hδ hw sep

end Laplacian

section GridBridge

/-! ### Integer placements and routing netlists

The Euclidean and Laplacian statements above apply to the integer grid placements of
`Aurora.Rewrite.Presheaf` and to its routing netlists. -/

open Aurora.Rewrite.Presheaf
open Matrix
open scoped Matrix

/-- An integer grid placement as a real point. -/
@[expose] def sitePosReal {d : ℕ} (p : SitePos d) : Fin d → ℝ := fun k => (p k : ℝ)

theorem absDiffInt_cast (x y : ℤ) : ((absDiffInt x y : ℕ) : ℝ) = |(x : ℝ) - y| := by
  unfold absDiffInt
  rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]

theorem sumAxes_cast : ∀ {d : ℕ} (f : Fin d → ℕ), ((sumAxes f : ℕ) : ℝ) = ∑ k, (f k : ℝ)
  | 0, _ => by simp [sumAxes]
  | d + 1, f => by
    rw [Fin.sum_univ_succ]
    show ((f ⟨0, Nat.zero_lt_succ d⟩ + sumAxes (fun j : Fin d => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) : ℕ) : ℝ) = _
    rw [Nat.cast_add, sumAxes_cast]
    rfl

/-- The integer one-axis perimeter of `PresheafLattices` is the projected perimeter of the
real triangle. -/
theorem trianglePerimeter1D_cast {d : ℕ} (a b c : SitePos d) (k : Fin d) :
    ((trianglePerimeter1D (a k) (b k) (c k) : ℕ) : ℝ) =
      projectedPerimeter (sitePosReal a) (sitePosReal b) (sitePosReal c) k := by
  simp only [trianglePerimeter1D, Nat.cast_add, absDiffInt_cast, projectedPerimeter, sitePosReal]

/-- The one-axis integer perimeter never exceeds the Euclidean perimeter of the placement. -/
theorem sitePos_axis_perimeter_le {d : ℕ} (a b c : SitePos d) (k : Fin d) :
    ((trianglePerimeter1D (a k) (b k) (c k) : ℕ) : ℝ) ≤
      trianglePerimeter (sitePosReal a) (sitePosReal b) (sitePosReal c) := by
  rw [trianglePerimeter1D_cast]
  exact projectedPerimeter_le _ _ _ k

/-- On the plane the inequality is strict for every triangle of nonzero signed area, on both
axes. This is the Euclidean counterpart of `trianglePerimeterOct_strict`. -/
theorem sitePos_axis_perimeter_lt (a b c : SitePos 2)
    (area : (b 0 - a 0) * (c 1 - a 1) ≠ (b 1 - a 1) * (c 0 - a 0)) (k : Fin 2) :
    ((trianglePerimeter1D (a k) (b k) (c k) : ℕ) : ℝ) <
      trianglePerimeter (sitePosReal a) (sitePosReal b) (sitePosReal c) := by
  rw [trianglePerimeter1D_cast]
  apply projectedPerimeter_strict
  simp only [sitePosReal]
  exact_mod_cast area

private theorem sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hS : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i _ => hf i
    nlinarith [mul_nonneg (hf a) hS]

/-- The Euclidean distance is at most the $\ell_1$ distance of `PresheafLattices`. -/
theorem euclidean_le_distL1 {d : ℕ} (p q : SitePos d) :
    euclideanDistance (sitePosReal p) (sitePosReal q) ≤ (distL1 p q : ℝ) := by
  rw [distL1, sumAxes_cast]
  simp only [absDiffInt_cast]
  unfold euclideanDistance
  rw [EuclideanSpace.dist_eq]
  have hnn : 0 ≤ ∑ k, |(p k : ℝ) - q k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc Real.sqrt (∑ i, dist ((WithLp.toLp 2 (sitePosReal p)) i) ((WithLp.toLp 2 (sitePosReal q)) i) ^ 2)
      ≤ Real.sqrt ((∑ k, |(p k : ℝ) - q k|) ^ 2) := by
        apply Real.sqrt_le_sqrt
        simp only [Real.dist_eq, sitePosReal]
        exact sum_sq_le_sq_sum _ _ fun _ => abs_nonneg _
    _ = ∑ k, |(p k : ℝ) - q k| := Real.sqrt_sq hnn

/-- The Euclidean perimeter of a placement lies between each one-axis perimeter and the
$\ell_1$ perimeter `trianglePerimeterL1`. -/
theorem sitePos_perimeter_le_L1 {d : ℕ} (a b c : SitePos d) :
    trianglePerimeter (sitePosReal a) (sitePosReal b) (sitePosReal c) ≤
      (trianglePerimeterL1 a b c : ℝ) := by
  unfold trianglePerimeter trianglePerimeterL1
  push_cast
  exact add_le_add (add_le_add (euclidean_le_distL1 a b) (euclidean_le_distL1 b c))
    (euclidean_le_distL1 c a)

theorem distSq_cast {d : ℕ} (p q : SitePos d) :
    ((distSq p q : ℕ) : ℝ) = ∑ k, ((p k : ℝ) - q k) ^ 2 := by
  rw [distSq, sumAxes_cast]
  congr 1
  funext k
  rw [Nat.cast_mul, absDiffInt_cast, abs_mul_abs_self, sq]

theorem laplacianEnergy_cast {d : ℕ} (pos : ℕ → SitePos d) :
    ∀ edges : List WeightedEdge, ((laplacianEnergy pos edges : ℕ) : ℝ) =
      ∑ e : Fin edges.length, ((edges.get e).weight : ℝ) *
        ((distSq (pos (edges.get e).u) (pos (edges.get e).v) : ℕ) : ℝ)
  | [] => by simp [laplacianEnergy]
  | e :: es => by
    show ((laplacianEnergy pos (e :: es) : ℕ) : ℝ) = ∑ i : Fin (es.length + 1),
      (((e :: es).get i).weight : ℝ) *
        ((distSq (pos ((e :: es).get i).u) (pos ((e :: es).get i).v) : ℕ) : ℝ)
    rw [Fin.sum_univ_succ]
    simp only [laplacianEnergy, Nat.cast_add, Nat.cast_mul]
    rw [laplacianEnergy_cast pos es]
    rfl

/-- Endpoints of a routing edge list on a vertex set `Fin N` containing all of them. -/
@[expose] def edgeSrc (edges : List WeightedEdge) (N : ℕ)
    (hN : ∀ e ∈ edges, e.u < N ∧ e.v < N) (e : Fin edges.length) : Fin N :=
  ⟨(edges.get e).u, (hN _ (List.get_mem _ _)).1⟩

@[expose] def edgeDst (edges : List WeightedEdge) (N : ℕ)
    (hN : ∀ e ∈ edges, e.u < N ∧ e.v < N) (e : Fin edges.length) : Fin N :=
  ⟨(edges.get e).v, (hN _ (List.get_mem _ _)).2⟩

/-- **Laplacian bridge (`laplacianEnergy_eq_laplacian`).** The integer routing energy of
`PresheafLattices` is, coordinate by coordinate, the quadratic form of the weighted Laplacian
built from the same edge list. -/
theorem laplacianEnergy_eq_laplacian {d : ℕ} (pos : ℕ → SitePos d) (edges : List WeightedEdge)
    (N : ℕ) (hN : ∀ e ∈ edges, e.u < N ∧ e.v < N) :
    ((laplacianEnergy pos edges : ℕ) : ℝ) =
      ∑ k : Fin d, (fun v : Fin N => (pos v.val k : ℝ)) ⬝ᵥ
        (weightedLaplacian (edgeSrc edges N hN) (edgeDst edges N hN)
          (fun e => ((edges.get e).weight : ℝ)) *ᵥ fun v : Fin N => (pos v.val k : ℝ)) := by
  simp_rw [weightedLaplacian_energy, laplacianEnergy_cast, distSq_cast, Finset.mul_sum]
  rw [Finset.sum_comm]
  rfl

/-- Consequently the routing energy is a positive semidefinite form in the placement. -/
theorem laplacianEnergy_psd {d : ℕ} (pos : ℕ → SitePos d) (edges : List WeightedEdge)
    (N : ℕ) (hN : ∀ e ∈ edges, e.u < N ∧ e.v < N) :
    (weightedLaplacian (edgeSrc edges N hN) (edgeDst edges N hN)
      (fun e => ((edges.get e).weight : ℝ))).PosSemidef :=
  weightedLaplacian_psd _ _ _ fun _ => Nat.cast_nonneg _

/-- Cycle expansion of a net: consecutive pins joined, the last back to the first, weight `q`.
Three pins give the triangle of `HyperPin.gate3`; two pins give the doubled wire of `wire2`. -/
@[expose] def pinCycle (q : ℕ) : List ℕ → List WeightedEdge
  | [] => []
  | p :: ps => List.zipWith (fun a b => (⟨a, b, q⟩ : WeightedEdge)) (p :: ps) (ps ++ [p])

theorem pinCycle_gate3 (q a b c : ℕ) :
    pinCycle q [a, b, c] = (HyperPin.gate3 q a b c).edges := rfl

theorem distSq_comm {d : ℕ} (p q : SitePos d) : distSq p q = distSq q p := by
  unfold distSq absDiffInt
  congr 1
  funext k
  rw [show p k - q k = -(q k - p k) by ring, Int.natAbs_neg]

theorem pinCycle_wire2_energy {d : ℕ} (pos : ℕ → SitePos d) (q a b : ℕ) :
    laplacianEnergy pos (pinCycle q [a, b]) = laplacianEnergy pos (HyperPin.wire2 q a b).edges := by
  show q * distSq (pos a) (pos b) + (q * distSq (pos b) (pos a) + 0) =
    2 * q * distSq (pos a) (pos b) + 0
  rw [distSq_comm (pos b) (pos a)]
  ring

/-- Routing edges of an open-hypergraph netlist: each hyperedge is the cycle on its pins. -/
@[expose] def hnetRoutingEdges {Sig : Aurora.Core.Syntax.AlgSig}
    (net : Aurora.Core.OpenHypergraph.HNet Sig) : List WeightedEdge :=
  net.edges.flatMap fun e => pinCycle 1 (e.srcs ++ e.tgts)

/-- **Laplacian of an `HNet`.** For any placement of the wires of an open-hypergraph netlist, the
routing energy of its cycle expansion is the Laplacian quadratic form, and that form is positive
semidefinite. -/
theorem hnet_routing_energy {Sig : Aurora.Core.Syntax.AlgSig} {d : ℕ}
    (net : Aurora.Core.OpenHypergraph.HNet Sig) (pos : ℕ → SitePos d) (N : ℕ)
    (hN : ∀ e ∈ hnetRoutingEdges net, e.u < N ∧ e.v < N) :
    ((laplacianEnergy pos (hnetRoutingEdges net) : ℕ) : ℝ) =
        ∑ k : Fin d, (fun v : Fin N => (pos v.val k : ℝ)) ⬝ᵥ
          (weightedLaplacian (edgeSrc _ N hN) (edgeDst _ N hN)
            (fun e => (((hnetRoutingEdges net).get e).weight : ℝ)) *ᵥ fun v : Fin N => (pos v.val k : ℝ)) ∧
      (weightedLaplacian (edgeSrc _ N hN) (edgeDst _ N hN)
        (fun e => (((hnetRoutingEdges net).get e).weight : ℝ))).PosSemidef :=
  ⟨laplacianEnergy_eq_laplacian pos _ N hN, laplacianEnergy_psd pos _ N hN⟩

end GridBridge


end AuroraSoundness

end
