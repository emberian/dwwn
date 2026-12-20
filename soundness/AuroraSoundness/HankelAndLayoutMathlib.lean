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
public import AuroraSoundness.CommRingBridge

/-! # State cuts, bank fibers and geometric lower bounds

A cut separates two groups of variables only when no layer straddles it.
In particular, a pair layer may read a matched input and output together.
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


end AuroraSoundness

end
