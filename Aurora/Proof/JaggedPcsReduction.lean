module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.JaggedLayout
import all Aurora.Proof.JaggedLayout
public import Aurora.Proof.MbpScratchRefinement
public import Aurora.Proof.JaggedRound

/-!
# Sparse claims from a single packed opening

Hemo et al., ePrint 2025/917, §3, equations (3)–(5). Table IDs select the
evaluation points and batching scalars. An unaligned height list uses consecutive IDs.
Aligned plans may leave gaps with arbitrary contents. Only live rows are read.

The paper's coordinates are permuted to Aurora's LSB-first convention. The Boolean
weight is an interval lookup. At a general sumcheck point the verifier instead
evaluates its multilinear extension using one width-three program per segment. For shared row and column
points, §6 groups equal-height columns in one width-six program per table.
-/

public section

namespace Aurora.Proof.JaggedPcsReduction

open Aurora.Proof.MBP Aurora.Proof.JaggedLayout
open Aurora.Proof.JaggedRound (cube_add)

universe u
variable {R : Type u} (C : CommRingModel R)

private theorem sum_zero (n : Nat) :
    sumRange C (fun _ => C.zero) n = C.zero := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumRange, ih, C.add_zero]

private theorem sum_add (f g : Nat → R) (n : Nat) :
    sumRange C (fun x => C.add (f x) (g x)) n = C.add (sumRange C f n) (sumRange C g n) := by
  induction n with
  | zero => exact (C.zero_add _).symm
  | succ n ih =>
    simp only [sumRange, ih]
    exact C.add_four_interchange _ _ _ _

private theorem sum_scale (a : R) (f : Nat → R) (n : Nat) :
    C.mul a (sumRange C f n) = sumRange C (fun x => C.mul a (f x)) n := by
  induction n with
  | zero => exact C.mul_zero _
  | succ n ih => rw [sumRange, C.left_distrib, ih, sumRange]

private theorem sum_interval {n : Nat} (off len : Nat) (fit : off + len ≤ n) (f : Nat → R) :
    sumRange C (fun x => f (off + x)) len =
    sumRange C (fun y => if off ≤ y ∧ y < off + len then f y else C.zero) n := by
  let g := fun y => if off ≤ y ∧ y < off + len then f y else C.zero
  have h₁ : sumRange C g off = C.zero := by
    rw [← sum_zero C off]
    apply sumRange_congr
    intro y hy
    exact ite_eq_right (fun h => Nat.not_le_of_gt hy h.1)
  have h₂ : sumRange C (fun x => g (off + len + x)) (n - (off + len)) = C.zero := by
    rw [← sum_zero C (n - (off + len))]
    apply sumRange_congr
    intro x _
    exact ite_eq_right (fun h => Nat.not_lt_of_ge (Nat.le_add_right _ _) h.2)
  change _ = sumRange C g n
  rw [← Nat.add_sub_of_le fit, sumRange_add_split C g (off + len), h₂, C.add_zero,
    sumRange_add_split C g off, h₁, C.zero_add]
  apply sumRange_congr
  intro x hx
  exact (ite_eq_left (And.intro (Nat.le_add_right off x) (Nat.add_lt_add_left hx off))).symm

/-- Transport a live interval to the whole packed domain. No positivity or alignment
hypothesis is needed, and the upper bound is exclusive. -/
theorem jagged_graph_sum {n : Nat} (off len : Nat) (fit : off + len ≤ n) (packed u : Nat → R) :
    sumRange C (fun x => C.mul (u x) (packed (off + x))) len =
    sumRange C (fun y =>
      if off ≤ y ∧ y < off + len then C.mul (u (y - off)) (packed y) else C.zero) n := by
  rw [← sum_interval C off len fit (fun y => C.mul (u (y - off)) (packed y))]
  simp only [Nat.add_sub_cancel_left]

/-! ## The natural order of a packed table and the cube enumerate the same points. -/

private theorem sum_even_odd (f : Nat → R) (n : Nat) :
    sumRange C f (n * 2) =
      C.add (sumRange C (fun i => f (2 * i)) n) (sumRange C (fun i => f (1 + 2 * i)) n) := by
  induction n with
  | zero => exact (C.zero_add _).symm
  | succ n ih =>
    rw [Nat.succ_mul, sumRange, sumRange, ih, sumRange, sumRange, C.add_assoc,
      Nat.mul_comm n 2, Nat.add_comm (2 * n) 1, C.add_four_interchange]

theorem cubeSum1_eq_range (m : Nat) (f : Nat → R) :
    cubeSum1 C (fun x : Fin m → Bool => f (toNatBits x)) = sumRange C f (2 ^ m) := by
  induction m generalizing f with
  | zero => exact (C.zero_add _).symm
  | succ m ih =>
    rw [Nat.pow_succ, sum_even_odd, cubeSum1, ← ih (fun i => f (2 * i)),
      ← ih (fun i => f (1 + 2 * i))]
    simp only [toNatBits, headFin, consFin, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    rfl

/-- Weight of row x in the MLE at r. -/
@[expose] def rowBasis {m : Nat} (r : Fin m → R) (x : Nat) : R :=
  eqBasis C r (fun j => testBitNat x j.val)

theorem mle_eq_range {m : Nat} (f : Nat → R) (r : Fin m → R) :
    mle C (fun x => f (toNatBits x)) r =
      sumRange C (fun i => C.mul (rowBasis C r i) (f i)) (2 ^ m) := by
  rw [mle_eq_cubeSum1, ← cubeSum1_eq_range]
  refine congrArg (cubeSum1 C) ?_
  funext x
  have bits : (fun j : Fin m => testBitNat (toNatBits x) j.val) = x := by
    funext j
    rw [testBitNat_toNatBits, dite_eq_left j.isLt]
  simp only [rowBasis, bits]

/-- The logical table is virtually zero above its height. -/
@[expose] def sparseTable (packed : Nat → R) (p : PlacedSegment) (x : Nat) : R :=
  if x < p.live then packed (p.off + x) else C.zero

/-- Wiring weight when the physical address y lies on the Boolean cube. -/
@[expose] def segmentWeight {m : Nat} (p : PlacedSegment) (r : Fin m → R) (y : Nat) : R :=
  if p.off ≤ y ∧ y < p.off + p.live then rowBasis C r (y - p.off) else C.zero

theorem jagged_segment_mle {m : Nat} (p : PlacedSegment) (fit : p.off + p.live ≤ 2 ^ m)
    (packed : Nat → R) (r : Fin m → R) :
    mle C (fun x => sparseTable C packed p (toNatBits x)) r =
      sumRange C (fun y => C.mul (packed y) (segmentWeight C p r y)) (2 ^ m) := by
  have hl := Nat.le_trans (Nat.le_add_left p.live p.off) fit
  have h : mle C (fun x => sparseTable C packed p (toNatBits x)) r =
      sumRange C (fun x => C.mul (rowBasis C r x) (packed (p.off + x))) p.live := by
    rw [mle_eq_range]
    have hs := sum_interval C 0 p.live (by simpa only [Nat.zero_add] using hl : 0 + p.live ≤ 2 ^ m)
      (fun x => C.mul (rowBasis C r x) (packed (p.off + x)))
    simp only [Nat.zero_add, Nat.zero_le, true_and] at hs
    rw [hs]
    apply sumRange_congr
    intro x _
    unfold sparseTable
    split
    · rfl
    · rw [C.mul_zero]
  rw [h, jagged_graph_sum C p.off p.live fit packed (rowBasis C r)]
  apply sumRange_congr
  intro y _
  unfold segmentWeight
  split
  · rw [C.mul_comm]
  · rw [C.mul_zero]

/-- Weighted sum in planner order. -/
@[expose] def batch (γ : Nat → R) (term : PlacedSegment → R) : List PlacedSegment → R
  | [] => C.zero
  | p :: ps => C.add (C.mul (γ p.segId) (term p)) (batch γ term ps)

@[expose] def sparseClaim {m : Nat} (ps : List PlacedSegment)
    (packed : Nat → R) (r : Nat → Fin m → R) (γ : Nat → R) : R :=
  batch C γ (fun p => mle C (fun x => sparseTable C packed p (toNatBits x)) (r p.segId)) ps

@[expose] def batchWeight {m : Nat} (ps : List PlacedSegment)
    (r : Nat → Fin m → R) (γ : Nat → R) (y : Nat) : R :=
  batch C γ (fun p => segmentWeight C p (r p.segId) y) ps

private theorem batch_reduce {m : Nat} (ps : List PlacedSegment)
    (fits : ∀ p ∈ ps, p.off + p.live ≤ 2 ^ m) (packed : Nat → R) (r : Nat → Fin m → R)
    (γ : Nat → R) :
    sparseClaim C ps packed r γ =
      sumRange C (fun y => C.mul (packed y) (batchWeight C ps r γ y)) (2 ^ m) := by
  unfold sparseClaim batchWeight
  induction ps with
  | nil => simp only [batch, C.mul_zero, sum_zero]
  | cons p ps ih =>
    simp only [batch, C.left_distrib, sum_add]
    rw [jagged_segment_mle C p (fits p (.head _)), ih (fun q h => fits q (.tail _ h)),
      sum_scale]
    refine congrArg (fun a => C.add a _) ?_
    apply sumRange_congr
    intro y _
    rw [← C.mul_assoc, C.mul_comm (γ p.segId), C.mul_assoc]

/-- Equation (3) batched over arbitrary aligned placements and independent row points. -/
theorem jagged_multiSegment_packed_sum_eq {m : Nat} {specs : List JaggedSegmentSpec}
    {ps : List PlacedSegment} (hplan : planJaggedSegments m specs = some ps)
    (packed : Nat → R) (r : Nat → Fin m → R) (γ : Nat → R) :
    sparseClaim C ps packed r γ =
      sumRange C (fun y => C.mul (packed y) (batchWeight C ps r γ y)) (2 ^ m) :=
  batch_reduce C ps (planJaggedSegments_inBounds hplan) packed r γ

/-! ## Evaluate the virtual weight away from Boolean points.

Split the MLE of the binary graph in coordinate order. This is a tensor-product
identity, valid even when neither point is Boolean. -/

private theorem mle_step {n : Nat} (f : (Fin (n+1) → Bool) → R) (r : Fin (n+1) → R) :
    mle C f r =
      C.add (C.mul (C.eq1 (headFin r) false) (mle C (fun x => f (consFin false x)) (tailFin r)))
            (C.mul (C.eq1 (headFin r) true) (mle C (fun x => f (consFin true x)) (tailFin r))) := by
  simp only [mle_eq_cubeSum1, cubeSum1, mul_cubeSum1, eqBasis, headFin, consFin, C.mul_assoc]
  rfl

private theorem mle_empty (f : (Fin 0 → Bool) → R) (r : Fin 0 → R) :
    mle C f r = f emptyFinVec := by
  rw [mle_eq_cubeSum1, cubeSum1, eqBasis, C.one_mul]

private theorem mul_swap (a b c : R) : C.mul a (C.mul b c) = C.mul b (C.mul a c) := by
  rw [← C.mul_assoc, C.mul_comm a b, C.mul_assoc]

private theorem mle_linear {n : Nat} (a b : R) (f g : (Fin n → Bool) → R) (r : Fin n → R) :
    mle C (fun x => C.add (C.mul a (f x)) (C.mul b (g x))) r =
      C.add (C.mul a (mle C f r)) (C.mul b (mle C g r)) := by
  simp only [mle_eq_cubeSum1, C.left_distrib, mul_cubeSum1, cube_add]
  rw [← cube_add, ← cube_add]
  refine congrArg (cubeSum1 C) ?_
  funext x
  rw [mul_swap C _ a, mul_swap C _ b]

/-! ## Evaluating only the live rows

An array represents its zero extension. Once just one row survives, carry
its scalar through the remaining coordinates without allocating more arrays.
For L live rows the successive lengths are ceil(L / 2^j), so a nonempty
segment costs O(L + m) ring operations and O(L) temporary cells. -/

open Aurora.Proof.JaggedRound (bindPairs bindPairs_get affine_pair)

private def liveAt : R ⊕ Array R → Nat → R
  | .inl v, i => if i = 0 then v else C.zero
  | .inr a, i => a.getD i C.zero

private def liveRows (a : Array R) : R ⊕ Array R :=
  if a.size ≤ 1 then .inl (a.getD 0 C.zero) else .inr a

private theorem liveRows_at (a : Array R) (i : Nat) :
    liveAt C (liveRows C a) i = a.getD i C.zero := by
  unfold liveRows
  split
  · cases i with
    | zero => rfl
    | succ i =>
      rw [liveAt, ite_eq_right (Nat.succ_ne_zero _), Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_none (show a.size ≤ i+1 by omega), Option.getD_none]
  · rfl

private def liveStep : R ⊕ Array R → R → R ⊕ Array R
  | .inl v, x => .inl (C.mul (C.eq1 x false) v)
  | .inr a, x => liveRows C (bindPairs C ((a.size + 1) / 2) a x)

private theorem liveStep_at (s : R ⊕ Array R) (x : R) (i : Nat) :
    liveAt C (liveStep C s x) i =
      C.add (C.mul (C.eq1 x false) (liveAt C s (2*i)))
        (C.mul (C.eq1 x true) (liveAt C s (2*i+1))) := by
  cases s with
  | inl v =>
    cases i <;> simp [liveStep, liveAt, Nat.mul_succ, C.mul_zero, C.add_zero]
  | inr a =>
    rw [liveStep, liveRows_at, liveAt, liveAt]
    by_cases hi : i < (a.size + 1) / 2
    · rw [bindPairs_get C _ _ _ i hi, affine_pair]
    · have ho : (bindPairs C ((a.size + 1) / 2) a x).size ≤ i := by
        rw [bindPairs, Array.size_ofFn]
        omega
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none ho,
        Array.getElem?_eq_none (show a.size ≤ 2*i by omega),
        Array.getElem?_eq_none (show a.size ≤ 2*i+1 by omega),
        Option.getD_none, C.mul_zero, C.add_zero]

private def liveMle {m : Nat} (s : R ⊕ Array R) (r : Fin m → R) : R :=
  liveAt C (Fin.foldl m (fun a i => liveStep C a (r i)) s) 0

private theorem liveMle_eq {m : Nat} (s : R ⊕ Array R) (r : Fin m → R) :
    liveMle C s r = mle C (fun y => liveAt C s (toNatBits y)) r := by
  induction m generalizing s with
  | zero => rw [mle_empty]; rfl
  | succ m ih =>
    change liveMle C (liveStep C s (headFin r)) (tailFin r) = _
    rw [ih, mle_step C _ r, ← mle_linear]
    refine congrArg (fun f => mle C f (tailFin r)) ?_
    funext y
    change liveAt C (liveStep C s (headFin r)) (toNatBits y) =
      C.add (C.mul (C.eq1 (headFin r) false) (liveAt C s (0 + 2*toNatBits y)))
        (C.mul (C.eq1 (headFin r) true) (liveAt C s (1 + 2*toNatBits y)))
    rw [liveStep_at, Nat.zero_add, Nat.add_comm 1]

private def liveSegment {m : Nat} (packed : Nat → R) (p : PlacedSegment) (r : Fin m → R) : R :=
  if p.live = 0 then C.zero else
    let a := Array.ofFn fun i : Fin (min p.live (2^m)) => packed (p.off + i.val)
    liveMle C (liveRows C a) r

private theorem liveSegment_eq {m : Nat} (packed : Nat → R) (p : PlacedSegment) (r : Fin m → R) :
    liveSegment C packed p r = mle C (fun y => sparseTable C packed p (toNatBits y)) r := by
  rw [liveSegment]
  split
  · rename_i h
    rw [mle_eq_range C (sparseTable C packed p)]
    simp only [sparseTable, h, Nat.not_lt_zero, ↓reduceIte, C.mul_zero, sum_zero]
  · rw [liveMle_eq]
    refine congrArg (fun f => mle C f r) ?_
    funext y
    rw [liveRows_at, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, sparseTable]
    have := toNatBits_lt_two_pow y
    split <;> split <;> first | rfl | omega

/-- Clip only the logical index to the cube, never the physical offset.
This also preserves the specification on oversized or overlapping placements. -/
def sparseClaimLive {m : Nat} (ps : List PlacedSegment)
    (packed : Nat → R) (r : Nat → Fin m → R) (γ : Nat → R) : R :=
  ps.foldl (fun acc p => C.add acc (C.mul (γ p.segId) (liveSegment C packed p (r p.segId)))) C.zero

@[csimp] theorem sparseClaim_csimp : @sparseClaim = @sparseClaimLive := by
  funext R C m ps packed r γ
  have aux (acc : R) :
      ps.foldl (fun a p => C.add a (C.mul (γ p.segId) (liveSegment C packed p (r p.segId)))) acc =
        C.add acc (sparseClaim C ps packed r γ) := by
    induction ps generalizing acc with
    | nil => exact (C.add_zero _).symm
    | cons p ps ih =>
      rw [List.foldl_cons, ih, C.add_assoc, liveSegment_eq]
      rfl
  rw [sparseClaimLive, aux, C.zero_add]

private def lower {k n : Nat} {α : Type u} (z : Fin (n + k) → α) : Fin k → α :=
  fun i => z ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_left k n)⟩

private def upper {k n : Nat} {α : Type u} (z : Fin (n + k) → α) : Fin n → α :=
  fun i => z ⟨k + i.val, by omega⟩

private theorem mle_split {k n : Nat} (f : (Fin k → Bool) → (Fin n → Bool) → R)
    (z : Fin (n+k) → R) :
    mle C (fun x => f (lower x) (upper x)) z =
      mle C (fun y => mle C (fun x => f x y) (lower z)) (upper z) := by
  induction k with
  | zero =>
    have h₁ : ∀ x : Fin n → Bool, lower (k := 0) x = emptyFinVec := by
      intro x
      funext i
      exact Fin.elim0 i
    have h₂ : ∀ x : Fin n → Bool, upper (k := 0) x = x :=
      fun x => funext fun i => congrArg x (Fin.ext (Nat.zero_add i.val))
    have h₃ : upper (k := 0) z = z := funext fun i => congrArg z (Fin.ext (Nat.zero_add i.val))
    simp only [h₁, h₂, h₃, mle_empty]
    rfl
  | succ k ih =>
    have h₁ : ∀ (b : Bool) (x : Fin (n+k) → Bool),
        lower (n := n) (k := k+1) (consFin b x) = consFin b (lower x) := by
      intro b x
      funext ⟨i, hi⟩
      cases i <;> rfl
    have h₂ : ∀ (b : Bool) (x : Fin (n+k) → Bool),
        upper (n := n) (k := k+1) (consFin b x) = upper x := by
      intro b x
      funext i
      exact congrArg (consFin b x)
        (Fin.ext (Nat.succ_add k i.val) :
          (⟨k+1+i.val, by omega⟩ : Fin ((n+k)+1)) = ⟨k+i.val+1, by omega⟩)
    have h₃ : upper z = upper (n := n) (k := k) (tailFin z) := by
      funext i
      exact congrArg z (Fin.ext (Nat.succ_add k i.val))
    rw [mle_step C _ z]
    simp only [h₁, h₂]
    erw [ih (fun x y => f (consFin false x) y) (tailFin z),
      ih (fun x y => f (consFin true x) y) (tailFin z),
      ← mle_linear, h₃]
    refine congrArg (fun g => mle C g _) ?_
    funext y
    exact (mle_step C (fun x => f x y) (lower z)).symm

theorem mle2_split {m : Nat} (f : (Fin m → Bool) → (Fin m → Bool) → R) (r s : Fin m → R) :
    mle2 C f r s = mle C (fun y => mle C (fun x => f x y) r) s := by
  have h := mle_split C f (packPairVec r s)
  have hl : lower (n := m) (k := m) (packPairVec r s) = r :=
    funext (packPairVec_left r s)
  have hu : upper (n := m) (k := m) (packPairVec r s) = s :=
    funext (packPairVec_right r s)
  rw [hl, hu] at h
  exact h

private theorem sum_hit (u : Nat → R) (n x : Nat) (hx : x < n) :
    sumRange C (fun i => if x = i then u i else C.zero) n = u x := by
  have h := sum_interval C x 1 hx u
  rw [sumRange, sumRange, C.zero_add, Nat.add_zero] at h
  rw [h]
  apply sumRange_congr
  intro i _
  have hiff : x = i ↔ x ≤ i ∧ i < x + 1 := by omega
  simp only [hiff]

private theorem eval_graph_row {m : Nat} (p : PlacedSegment) (r : Fin m → R) (y : Fin m → Bool) :
    mle C (fun x : Fin m → Bool =>
      if toNatBits x < p.live ∧ toNatBits y = p.off + toNatBits x then C.one else C.zero) r =
      segmentWeight C p r (toNatBits y) := by
  rw [mle_eq_range C (fun i =>
    if i < p.live ∧ toNatBits y = p.off + i then C.one else C.zero)]
  unfold segmentWeight
  split
  · rename_i hy
    rw [← sum_hit C (rowBasis C r) (2 ^ m) _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (toNatBits_lt_two_pow y))]
    apply sumRange_congr
    intro i _
    have hiff : (i < p.live ∧ toNatBits y = p.off + i) ↔ toNatBits y - p.off = i := by omega
    simp only [hiff]
    split <;> simp only [C.mul_one, C.mul_zero]
  · rename_i hy
    conv => rhs; rw [← sum_zero C (2 ^ m)]
    apply sumRange_congr
    intro i _
    have hnot : ¬ (i < p.live ∧ toNatBits y = p.off + i) := by omega
    rw [ite_eq_right hnot, C.mul_zero]

/-- One 3 × 3 transition per pair of coordinates. -/
theorem jagged_layer_count {m : Nat} (p : PlacedSegment) (fit : p.off + p.live ≤ 2 ^ m) :
    (jaggedIntervalMbp C p.off p.live fit).layers.length = m := by
  have h : ∀ (i : Nat) (hi : i ≤ m), (finPrefix m i hi).length = i := by
    intro i
    induction i with
    | zero => intro hi; rfl
    | succ i ih =>
      intro hi
      simp only [finPrefix, List.length_append, List.length_cons, List.length_nil, ih]
  unfold jaggedIntervalMbp
  split
  · exact (List.length_map _).trans (h _ _)
  · split <;> exact (List.length_map _).trans (h _ _)

/-- Verifier evaluation on a single planned segment. A failed fit can only
arise for an invalid placement, excluded by the plan in the theorem below. -/
@[expose] def segmentFast {m : Nat} (p : PlacedSegment) (r s : Fin m → R) : R :=
  if h : p.off + p.live ≤ 2 ^ m then
    evalMleFastArray2 C (jaggedIntervalMbp C p.off p.live h) r s
  else C.zero

/-- Measured contraction cost. Each of m layers has nine row-by-matrix
products plus at most three interpolation products per cell. The final dot
product contributes another three. -/
theorem jagged_muls {m : Nat} (p : PlacedSegment) (fit : p.off + p.live ≤ 2 ^ m)
    (r s : Fin m → R) :
    let run := evalMleMeasured C (jaggedIntervalMbp C p.off p.live fit) (packPairVec r s)
    run.value = segmentFast C p r s ∧ run.layerMuls = m * 9 ∧
      run.allMuls ≤ 4 * (m * 9) + 3 ∧ run.rowWrites = (m + 1) * 3 := by
  let M := jaggedIntervalMbp C p.off p.live fit
  have hl : M.layers.length = m := jagged_layer_count C p fit
  have hc : layerMulCount M = m * 9 := by rw [evalMleFastArray_muls_exact, hl]
  have bound := evalMleFastArray_total_muls_le M
  rw [hc] at bound
  dsimp only
  rw [evalMleMeasured_eq, segmentFast, dite_eq_left fit]
  exact ⟨rfl, hc, bound, congrArg (fun t => (t + 1) * 3) hl⟩

theorem segmentFast_eq_mle {m : Nat} (p : PlacedSegment) (fit : p.off + p.live ≤ 2 ^ m)
    (r s : Fin m → R) :
    segmentFast C p r s = mle C (fun y => segmentWeight C p r (toNatBits y)) s := by
  unfold segmentFast
  rw [dite_eq_left fit]
  rw [← evalMleFast2_csimp]
  rw [jaggedIntervalMbp_evalMleFast2_eq_mle2, mle2_split]
  refine congrArg (fun g => mle C g s) ?_
  exact funext (eval_graph_row C p r)

/-- The verifier sees only placements, public points and batch weights. -/
@[expose] def jaggedWeightFast {m : Nat} (ps : List PlacedSegment) (r : Nat → Fin m → R)
    (γ : Nat → R) (s : Fin m → R) : R :=
  batch C γ (fun p => segmentFast C p (r p.segId) s) ps

private theorem weight_fast_aux {m : Nat} (ps : List PlacedSegment)
    (fits : ∀ p ∈ ps, p.off + p.live ≤ 2 ^ m) (r : Nat → Fin m → R)
    (γ : Nat → R) (s : Fin m → R) :
    jaggedWeightFast C ps r γ s = mle C (fun y => batchWeight C ps r γ (toNatBits y)) s := by
  unfold jaggedWeightFast batchWeight
  induction ps with
  | nil =>
    simp only [batch]
    rw [mle_eq_range C (fun _ => C.zero)]
    simp only [C.mul_zero, sum_zero]
  | cons p ps ih =>
    simp only [batch]
    rw [segmentFast_eq_mle C p (fits p (.head _)), ih (fun q h => fits q (.tail _ h))]
    have h := mle_linear C (γ p.segId) C.one
      (fun y => segmentWeight C p (r p.segId) (toNatBits y))
      (fun y => batch C γ (fun q => segmentWeight C q (r q.segId) (toNatBits y)) ps) s
    simp only [C.one_mul] at h
    exact h.symm

theorem jagged_weight_fast_eq_mle {m : Nat} {specs : List JaggedSegmentSpec}
    {ps : List PlacedSegment} (hplan : planJaggedSegments m specs = some ps)
    (r : Nat → Fin m → R) (γ : Nat → R) (s : Fin m → R) :
    jaggedWeightFast C ps r γ s = mle C (fun y => batchWeight C ps r γ (toNatBits y)) s :=
  weight_fast_aux C ps (planJaggedSegments_inBounds hplan) r γ s

/-! ## Independent logical tables and preservation by the planner -/

/-- No rounding between columns. The first row after one table is the first
row of the next, even for zero heights. -/
@[expose] def heightSpecs (heights : List Nat) : List JaggedSegmentSpec :=
  heights.mapIdx (fun i h => ⟨i, h, 0⟩)

private theorem height_plan_aux (cap cur : Nat) (ids : Nat → Nat) (heights : List Nat)
    (fit : cur + heights.sum ≤ cap) :
    ∃ ps, planJaggedAux cur cap (heights.mapIdx (fun i h => ⟨ids i, h, 0⟩)) = some ps := by
  induction heights generalizing cur ids with
  | nil =>
    refine ⟨[], ?_⟩
    simp only [List.sum_nil, Nat.add_zero] at fit
    simp only [List.mapIdx_nil, planJaggedAux, fit, ↓reduceIte]
  | cons h hs ih =>
    rw [List.sum_cons, ← Nat.add_assoc] at fit
    obtain ⟨ps, hp⟩ := ih (cur+h) (fun i => ids (i+1)) fit
    have hf := Nat.le_trans (Nat.le_add_right _ _) fit
    refine ⟨⟨ids 0,cur,h⟩ :: ps, ?_⟩
    simp only [List.mapIdx_cons, planJaggedAux, alignUp, Nat.pow_zero, Nat.mod_one, ↓reduceIte,
      hf, hp, Option.map_some]

/-- The sum of live heights suffices, with no power-of-two padding per table. -/
theorem plan_heights_exists (m : Nat) (heights : List Nat) (fit : heights.sum ≤ 2 ^ m) :
    ∃ ps, planJaggedSegments m (heightSpecs heights) = some ps :=
  height_plan_aux (2 ^ m) 0 id heights (by rwa [Nat.zero_add])

private theorem plan_keys (cap cur : Nat) (specs : List JaggedSegmentSpec) (ps : List PlacedSegment)
    (h : planJaggedAux cur cap specs = some ps) :
    ps.map (fun p => (p.segId,p.live)) = specs.map (fun s => (s.segId,s.live)) := by
  induction specs generalizing cur ps with
  | nil =>
    unfold planJaggedAux at h
    split at h <;> cases h
    rfl
  | cons s specs ih =>
    rw [planJaggedAux] at h
    simp only at h
    split at h
    · cases hp : planJaggedAux (alignUp cur (2 ^ s.alignShift) + s.live) cap specs with
      | none => rw [hp] at h; cases h
      | some qs =>
        rw [hp] at h
        cases h
        rw [List.map_cons, List.map_cons, ih _ _ hp]
    · cases h

theorem plan_heights_exact {m : Nat} {heights : List Nat} {ps : List PlacedSegment}
    (h : planJaggedSegments m (heightSpecs heights) = some ps) :
    ps.map (fun p => (p.segId,p.live)) = heights.mapIdx (fun i h => (i,h)) := by
  rw [plan_keys (2 ^ m) 0 (heightSpecs heights) ps h]
  simp only [heightSpecs, List.mapIdx_eq_zipIdx_map, List.map_map, Function.comp_def]

/-- Extensional packing map. Gaps contribute zero. -/
@[expose] def packTables (ps : List PlacedSegment) (tables : Nat → Nat → R) (y : Nat) : R :=
  match ps.find? (fun p => decide (p.off ≤ y ∧ y < p.off + p.live)) with
  | some p => tables p.segId (y - p.off)
  | none => C.zero

/-- Planner disjointness guarantees readback of every live row, independently
of the order in which other tables are searched. -/
theorem packTables_read {m : Nat} {specs : List JaggedSegmentSpec} {ps : List PlacedSegment}
    (hplan : planJaggedSegments m specs = some ps) (tables : Nat → Nat → R)
    (p : PlacedSegment) (hp : p ∈ ps) (x : Nat) (hx : x < p.live) :
    packTables C ps tables (p.off + x) = tables p.segId x := by
  unfold packTables
  split
  · rename_i q hq
    have hm := List.mem_of_find?_eq_some hq
    have hs := List.find?_some hq
    have hy : q.off ≤ p.off + x ∧ p.off + x < q.off + q.live :=
      of_decide_eq_true hs
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
    have he : i = j := by
      apply Decidable.byContradiction
      intro hn
      apply planJaggedSegments_pairwise_disjoint hplan ⟨i,hi⟩ ⟨j,hj⟩
        (fun e => hn (congrArg Fin.val e)) hx (x₂ := ps[i].off + x - ps[j].off)
      · simp only
        omega
      · simp only
        omega
    subst j
    rw [Nat.add_sub_cancel_left]
  · rename_i hn
    exact False.elim (List.find?_eq_none.mp hn p hp
      (decide_eq_true ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hx _⟩))

/-- Batch of the original logical tables, independent of their physical addresses. -/
@[expose] def logicalClaims {m : Nat} (tables : Nat → Nat → R)
    (r : Nat → Fin m → R) (γ : Nat → R) (keys : List (Nat × Nat)) : R :=
  keys.foldr (fun (i,h) acc => C.add
    (C.mul (γ i) (mle C (fun x => if toNatBits x < h then tables i (toNatBits x) else C.zero)
      (r i))) acc) C.zero

private theorem read_claims {m : Nat} {specs : List JaggedSegmentSpec} {ps : List PlacedSegment}
    (hplan : planJaggedSegments m specs = some ps) (tables : Nat → Nat → R)
    (r : Nat → Fin m → R) (γ : Nat → R) (qs : List PlacedSegment) (sub : qs ⊆ ps) :
    logicalClaims C tables r γ (qs.map (fun p => (p.segId,p.live))) =
      sparseClaim C qs (packTables C ps tables) r γ := by
  unfold logicalClaims sparseClaim
  induction qs with
  | nil => rfl
  | cons p qs ih =>
    have he : ∀ x, sparseTable C (packTables C ps tables) p x =
        if x < p.live then tables p.segId x else C.zero := by
      intro x
      unfold sparseTable
      split
      · exact packTables_read C hplan tables p (sub (.head _)) x ‹_›
      · rfl
    simp only [List.map_cons, List.foldr_cons, batch, he, ih (fun _ h => sub (.tail _ h))]

theorem jagged_heights_packed_sum_eq {m : Nat} {heights : List Nat} {ps : List PlacedSegment}
    (hplan : planJaggedSegments m (heightSpecs heights) = some ps) (tables : Nat → Nat → R)
    (r : Nat → Fin m → R) (γ : Nat → R) :
    logicalClaims C tables r γ (heights.mapIdx (fun i h => (i,h))) =
      sumRange C (fun y => C.mul (packTables C ps tables y) (batchWeight C ps r γ y)) (2 ^ m) := by
  rw [← plan_heights_exact hplan, read_claims C hplan tables r γ ps (fun _ h => h),
    jagged_multiSegment_packed_sum_eq C hplan]

/-! ## End-to-end sparse claim reduction -/

open Aurora.Proof.PresSquares Aurora.Proof.JaggedRound

section Protocol

variable {F : Type} (D : CommRingModel F) {m : Nat} {specs : List JaggedSegmentSpec}
  {ps : List PlacedSegment}

/-- Restrict any linear-addressed table to its Boolean domain. -/
@[expose] def asCube (m : Nat) (t : Nat → F) : Table F m := fun y => t (toNatBits y)

theorem sparseClaim_eq_productSum (hplan : planJaggedSegments m specs = some ps)
    (packed : Nat → F) (r : Nat → Fin m → F) (γ : Nat → F) :
    sparseClaim D ps packed r γ =
      productSum D (asCube m packed) (asCube m (batchWeight D ps r γ)) := by
  rw [jagged_multiSegment_packed_sum_eq D hplan, ← cubeSum1_eq_range]
  rfl

/-- Completeness for every valid plan, packed input, batch and length-m tape.
The sole external opening is the packed MLE at the transcript point. -/
theorem jagged_complete [DecidableEq F] (hplan : planJaggedSegments m specs = some ps)
    (packed : Nat → F) (r : Nat → Fin m → F) (γ : Nat → F)
    (cs : List F) (len : cs.length = m) :
    let p := play (honest D (asCube m packed) (asCube m (batchWeight D ps r γ))) cs
    checkProduct D (sparseClaim D ps packed r γ) (jaggedWeightFast D ps r γ)
      p (mle D (asCube m packed) (point D p)) = true := by
  rw [sparseClaim_eq_productSum D hplan]
  exact jaggedPcs_sumcheck_complete D (asCube m packed) (asCube m (batchWeight D ps r γ))
    (jaggedWeightFast D ps r γ) (jagged_weight_fast_eq_mle D hplan r γ) cs len

/-- Theorem 1.4, counted over every independent uniform tape from a finite
challenge set. A false batch reduces to a correct packed opening with probability
at most 2m / |coins| for nonempty coins, even for an adaptive sender. -/
theorem jagged_sound [DecidableEq F] (dom : Cancel D)
    (hplan : planJaggedSegments m specs = some ps)
    (packed : Nat → F) (r : Nat → Fin m → F) (γ : Nat → F)
    (s : F) (wrong : sparseClaim D ps packed r γ ≠ s)
    (send : Transcript F → F × F) (coins : List F) (nd : coins.Nodup) :
    ((coinDraws coins m).filter (fun cs =>
      checkProduct D s (jaggedWeightFast D ps r γ) (play send cs)
        (mle D (asCube m packed) (point D (play send cs))))).length * coins.length ≤
      2 * m * (coinDraws coins m).length := by
  rw [sparseClaim_eq_productSum D hplan] at wrong
  exact jaggedPcs_sumcheck_sound D dom (asCube m packed) (asCube m (batchWeight D ps r γ))
    (jaggedWeightFast D ps r γ) (jagged_weight_fast_eq_mle D hplan r γ) s wrong send coins nd

end Protocol

/-! ## Fancy Jagged (Hemo et al., §6)

Columns run fastest. The low k bits of x are the column and the remaining
bits are the row. Processing the two disjoint bit ranges in this order
implements the shift for free. Two unary reads per bit keep a trit
(carry plus the input bit, then carry again) and one borrow bit for
x + 1 ≤ height · 2^k. A failed output bit kills the path.
-/

namespace Fancy

@[expose] def state (c b : Nat) : Fin 6 := ⟨(2*c+b) % 6, Nat.mod_lt _ (by decide)⟩

@[expose] def borrow (x b live : Nat) := if x + b ≤ live % 2 then 0 else 1

@[expose] def readInput (live x : Nat) (q : Fin 6) : Option (Fin 6) :=
  some (state (q.val / 2 + x) (borrow x (q.val % 2) live))

@[expose] def readOutput (off y : Nat) (q : Fin 6) : Option (Fin 6) :=
  let t := q.val / 2 + off % 2
  if t % 2 = y then some (state (t / 2) (q.val % 2)) else none

@[expose] def layers {N : Nat} : {n : Nat} → Nat → Nat → (Fin n → Fin N) →
    (Fin n → Fin N) → List (Layer R N 6)
  | 0, _, _, _, _ => []
  | _+1, off, live, l, r =>
    .unary (headFin l) (fun a => deltaToMat C (readInput live (if a then 1 else 0))) ::
    .unary (headFin r) (fun a => deltaToMat C (readOutput off (if a then 1 else 0))) ::
    layers (off/2) (live/2) (tailFin l) (tailFin r)

/-- Both high residuals matter for an empty table or a full address space. -/
@[expose] def finish : Nat → Nat → Nat → Fin 6 → R
  | 0, off, live, q => if off + q.val/2 = 0 ∧ q.val%2 ≤ live then C.one else C.zero
  | n+1, off, live, q => finish n (off/2) (live/2) q

private theorem schedule {N n : Nat} (off live : Nat) (l r : Fin n → Fin N) :
    layersVars (layers C off live l r) = pairCollect l r (finRange n) := by
  induction n generalizing off live with
  | zero => rfl
  | succ n ih =>
    simp only [layers, layersVars, Layer.vars, List.cons_append, List.nil_append,
      ih, finRange, pairCollect]
    generalize finRange n = xs
    congr 2
    induction xs with
    | nil => rfl
    | cons a xs h => simp only [List.map, pairCollect, h]; rfl

private theorem digit (c b a d off live x y : Nat) (ha : a ≤ 1) (hd : d ≤ 1) (hb : b ≤ 1) :
    ((c+a+off%2)%2 = d ∧ y = off/2 + (c+a+off%2)/2 + x ∧
        x + borrow a b live ≤ live/2) ↔
      (d + 2*y = off + c + (a + 2*x) ∧ a + 2*x + b ≤ live) := by
  unfold borrow
  split <;> omega

private theorem run {N n : Nat} (off live : Nat) (l r : Fin n → Fin N) (z : Fin N → Bool)
    (c b : Nat) (hc : c ≤ 1) (hb : b ≤ 1) (ok : Prop) [Decidable ok] :
    vecDot C (evalLayersBool C (optBasisVec C (if ok then some (state c b) else none))
      (layers C off live l r) z) (finish C n off live) =
    if ok ∧ toNatBits (z ∘ r) = off + c + toNatBits (z ∘ l) ∧
        toNatBits (z ∘ l) + b ≤ live then C.one else C.zero := by
  have hq : (state c b).val / 2 = c := by unfold state; dsimp; omega
  have ht : (state c b).val % 2 = b := by unfold state; dsimp; omega
  induction n generalizing off live c b ok with
  | zero =>
    simp only [layers, evalLayersBool, vecDot, optBasisVec, toNatBits, Nat.add_zero, Nat.zero_add]
    by_cases ho : ok
    · simp only [ho, ↓reduceIte, Option.some.injEq, true_and]
      have hit := finSum_single_hit C (state c b) (finish C 0 off live)
      rw [← show (if off + c = 0 ∧ b ≤ live then C.one else C.zero) = finish C 0 off live (state c b)
            from by rw [finish, hq, ht]] at hit
      simp only [eq_comm (a := 0) (b := off+c)]
      rw [← hit]
      refine congrArg (finSum C) ?_
      funext i
      by_cases h : i = state c b
      · simp only [h, ↓reduceIte, C.one_mul]
      · simp only [h, Ne.symm h, ↓reduceIte, C.zero_mul]
    · simp only [ho, ↓reduceIte, reduceCtorEq, C.zero_mul, false_and, finSum_const_zero]
  | succ n ih =>
    let a : Nat := if z (headFin l) then 1 else 0
    let d : Nat := if z (headFin r) then 1 else 0
    have ha : a ≤ 1 := by unfold a; split <;> decide
    have hd : d ≤ 1 := by unfold d; split <;> decide
    let t := c+a+off%2
    let b' := borrow a b live
    have hb' : b' ≤ 1 := by unfold b' borrow; split <;> decide
    have hc' : t/2 ≤ 1 := by unfold t; omega
    have hp : (state (c+a) b').val/2 = c+a := by unfold state; dsimp; omega
    have hs : (state (c+a) b').val%2 = b' := by unfold state; dsimp; omega
    have step : ((if ok then some (state c b) else none).bind (readInput live a)).bind
        (readOutput off d) = (if ok ∧ t%2 = d then some (state (t/2) b') else none) := by
      by_cases ho : ok
      · simp only [ho, ↓reduceIte, Option.bind_some, readInput, hq, ht, readOutput,
          show borrow a b live = b' from rfl, hp, hs, true_and]
        rfl
      · simp [ho]
    rw [layers, evalLayersBool, evalLayersBool, vecMat_optBasisVec_delta,
      vecMat_optBasisVec_delta, step]
    have hf : finish C (n+1) off live = finish C n (off/2) (live/2) := by
      funext i; rw [finish]
    have hj : (state (t/2) b').val/2 = t/2 := by unfold state; dsimp; omega
    have hk : (state (t/2) b').val%2 = b' := by unfold state; dsimp; omega
    rw [hf, ih _ _ _ _ _ _ hc' hb' _ hj hk]
    simp only [toNatBits, and_assoc]
    exact ite_cond_congr (propext (and_congr_right fun _ => digit c b a d off live _ _ ha hd hb))

end Fancy

open Fancy

/-- A single table occupies [off, off + height · 2^k). -/
@[expose] def fancyJaggedTableMbp (n off height k : Nat) : MBP R (n+n) 6 :=
  ⟨optBasisVec C (some (state 0 1)), layers C off (height * 2^k) leftCoord rightCoord,
    finish C n off (height * 2^k)⟩

theorem fancyJaggedTableMbp_readOnce (n off height k : Nat) :
    (fancyJaggedTableMbp C n off height k).IsReadOnce := by
  unfold MBP.IsReadOnce fancyJaggedTableMbp
  rw [schedule]
  exact nodup_pairCollect_lr (nodup_finRange n)

/-- Exhaustive §6 address graph. Division by 2^k decodes the row. -/
@[expose] def fancyJaggedIndicatorMle {n : Nat} (off height k : Nat) (x y : Fin n → R) : R :=
  mle2 C (fun a i =>
    if toNatBits a / 2^k < height ∧
        toNatBits i = off + (2^k * (toNatBits a / 2^k) + toNatBits a % 2^k)
    then C.one else C.zero) x y

theorem fancyJaggedTableMbp_eval {n : Nat} (off height k : Nat) (x y : Fin n → R) :
    evalMleFastArray2 C (fancyJaggedTableMbp C n off height k) x y =
      fancyJaggedIndicatorMle C off height k x y := by
  rw [← evalMleFast2_csimp, mbp_evalMleFast_eq_mle2 C _
    (fancyJaggedTableMbp_readOnce C n off height k)]
  unfold fancyJaggedIndicatorMle
  refine congrArg (fun fn => mle2 C fn x y) ?_
  funext a i
  have h := Fancy.run C off (height * 2^k) leftCoord rightCoord (packPairVec a i)
    0 1 (by decide) (by decide) True
  simp only [Function.comp_def, packPairVec_left, packPairVec_right, ↓reduceIte,
    true_and, Nat.add_zero] at h
  simp only [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), Nat.div_add_mod,
    and_comm (a := toNatBits a < height * 2^k)]
  exact h

namespace Fancy

/-- Concatenate low and high coordinates, LSB first. -/
@[expose] def join {a b n : Nat} (h : b+a = n) {α : Type u} (lo : Fin a → α)
    (hi : Fin b → α) (i : Fin n) : α :=
  if p : i.val < a then lo ⟨i.val,p⟩ else hi ⟨i.val-a,by omega⟩

theorem join_value {a b n : Nat} (h : b+a = n) (lo : Fin a → Bool) (hi : Fin b → Bool) :
    toNatBits (join h lo hi) = toNatBits lo + 2^a * toNatBits hi := by
  subst n
  induction a with
  | zero =>
    have e : join (n := b+0) rfl lo hi = hi := by funext i; simp [join]
    rw [e, toNatBits, Nat.pow_zero, Nat.one_mul, Nat.zero_add]
  | succ a ih =>
    have hd : headFin (join (n := b+(a+1)) rfl lo hi) = headFin lo := by
      simp [headFin, join]
    have tl : tailFin (join (n := b+(a+1)) rfl lo hi) = join rfl (tailFin lo) hi := by
      funext i
      simp [tailFin, join]
    rw [toNatBits, hd, tl, ih, toNatBits, Nat.pow_succ,
      Nat.mul_comm (2^a) 2, Nat.mul_assoc, Nat.mul_add, Nat.add_assoc]

private theorem zero_ext {m k : Nat} (f : Nat → R) (s : Fin m → R) :
    mle C (fun y => f (toNatBits y)) (join (n := k+m) rfl s (C.ofBoolVec (fun _ : Fin k => false))) =
      mle C (fun y => f (toNatBits y)) s := by
  let z := C.ofBoolVec (fun _ : Fin k => false)
  have lo : lower (k := m) (n := k) (join rfl s z) = s := by
    funext i; simp [lower, join]
  have hi : upper (k := m) (n := k) (join rfl s z) = z := by
    funext i; simp [upper, join, Nat.not_lt_of_ge (Nat.le_add_right m i.val)]
  have eta : ∀ x : Fin (k+m) → Bool, join rfl (lower (k := m) x) (upper (k := m) x) = x := by
    intro x
    funext i
    unfold join lower upper
    split
    · rfl
    · exact congrArg x (Fin.ext (by dsimp; omega))
  have e := mle_split C (k := m) (n := k) (fun x y => f (toNatBits (join rfl x y))) (join rfl s z)
  simp only [eta, lo, hi] at e
  have hz : toNatBits (fun _ : Fin k => false) = 0 := by
    clear e eta hi lo z
    induction k with
    | zero => rfl
    | succ k ih => change 0 + 2 * toNatBits (fun _ : Fin k => false) = 0; rw [ih]
  rw [e, mle_agrees_on_bool]
  simp only [join_value, hz, Nat.mul_zero, Nat.add_zero]

end Fancy

/-- Public table metadata. A table may be empty, have a non-power-of-two
height, begin at any offset, or fill the entire packed domain. -/
structure FancyTable (t K : Nat) where
  id : Fin (2^t)
  k : Fin (K+1)
  height : Nat
  off : Nat

section Grouped
variable {m t K : Nat}

@[expose] def FancyTable.segment (p : FancyTable t K) : PlacedSegment :=
  ⟨p.id.val, p.off, p.height * 2^p.k.val⟩

/-- The table-ID selector and the high column bits fixed to zero factor
out of the graph. Omitting the latter would replicate a narrow table. -/
@[expose] def fancySelector (p : FancyTable t K) (tab : Fin t → R) (col : Fin K → R) : R :=
  C.mul (rowBasis C tab p.id.val)
    (eqBasis C (fun j : Fin (K-p.k.val) => col ⟨p.k.val+j.val,by omega⟩) (fun _ => false))

@[expose] def fancyPoint (p : FancyTable t K) (col : Fin K → R) (row : Fin m → R) :
    Fin (p.k.val+m) → R :=
  Fancy.join (Nat.add_comm m p.k.val) (fun j : Fin p.k.val => col ⟨j.val,by omega⟩) row

/-- Physical address y has m bits. Extend by k zeros to reject overflowing
rows without truncating any of the row challenges. -/
@[expose] def fancyTableFast (p : FancyTable t K) (col : Fin K → R) (row s : Fin m → R) : R :=
  evalMleFastArray2 C (fancyJaggedTableMbp C (p.k.val+m) p.off p.height p.k.val)
    (fancyPoint p col row) (Fancy.join rfl s (C.ofBoolVec (fun _ : Fin p.k.val => false)))

theorem fancyTableFast_eq (p : FancyTable t K) (col : Fin K → R) (row s : Fin m → R) :
    fancyTableFast C p col row s =
      mle C (fun y => segmentWeight C p.segment (fancyPoint p col row) (toNatBits y)) s := by
  rw [fancyTableFast, fancyJaggedTableMbp_eval, fancyJaggedIndicatorMle, mle2_split]
  simp only [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos p.k.val), Nat.div_add_mod]
  rw [← Fancy.zero_ext C (k := p.k.val) (segmentWeight C p.segment (fancyPoint p col row)) s]
  refine congrArg (fun fn => mle C fn _) ?_
  exact funext (eval_graph_row C p.segment (fancyPoint p col row))

/-- Each term selects one table regardless of the number of columns. -/
@[expose] def fancyBatch (ps : List (FancyTable t K)) (tab : Fin t → R) (col : Fin K → R)
    (term : FancyTable t K → R) : R :=
  ps.foldr (fun p v => C.add (C.mul (fancySelector C p tab col) (term p)) v) C.zero

@[expose] def fancyWeight (ps : List (FancyTable t K)) (tab : Fin t → R)
    (col : Fin K → R) (row : Fin m → R) (y : Nat) : R :=
  fancyBatch C ps tab col fun p => segmentWeight C p.segment (fancyPoint p col row) y

@[expose] def fancyJaggedWeightFast (ps : List (FancyTable t K)) (tab : Fin t → R)
    (col : Fin K → R) (row s : Fin m → R) : R :=
  fancyBatch C ps tab col fun p => fancyTableFast C p col row s

theorem fancyJaggedWeightFast_eq (ps : List (FancyTable t K)) (tab : Fin t → R)
    (col : Fin K → R) (row s : Fin m → R) :
    fancyJaggedWeightFast C ps tab col row s =
      mle C (fun y => fancyWeight C ps tab col row (toNatBits y)) s := by
  unfold fancyJaggedWeightFast fancyWeight fancyBatch
  induction ps with
  | nil =>
    simp only [List.foldr_nil]
    rw [mle_eq_range C (fun _ => C.zero)]
    simp only [C.mul_zero, sum_zero]
  | cons p ps ih =>
    have e := mle_linear C (fancySelector C p tab col) C.one
      (fun y => segmentWeight C p.segment (fancyPoint p col row) (toNatBits y))
      (fun y => fancyWeight C ps tab col row (toNatBits y)) s
    simp only [C.one_mul] at e
    simp only [List.foldr_cons]
    rw [ih, fancyTableFast_eq]
    exact e.symm

/-- Equation (8) on a row-major packing. Read only live entries of each table. -/
@[expose] def fancyClaim (ps : List (FancyTable t K)) (tab : Fin t → R)
    (col : Fin K → R) (row : Fin m → R) (packed : Nat → R) : R :=
  fancyBatch C ps tab col fun p =>
    sumRange C (fun x => C.mul (rowBasis C (fancyPoint p col row) x)
      (packed (p.off+x))) p.segment.live

theorem fancyClaim_eq_sum (ps : List (FancyTable t K)) (tab : Fin t → R)
    (col : Fin K → R) (row : Fin m → R) (packed : Nat → R)
    (fit : ∀ p ∈ ps, p.off + p.segment.live ≤ 2^m) :
    fancyClaim C ps tab col row packed =
      sumRange C (fun y => C.mul (packed y) (fancyWeight C ps tab col row y)) (2^m) := by
  unfold fancyClaim fancyWeight fancyBatch
  induction ps with
  | nil => simp only [List.foldr_nil, C.mul_zero, sum_zero]
  | cons p ps ih =>
    simp only [List.foldr_cons, C.left_distrib, sum_add]
    rw [ih (fun q h => fit q (.tail _ h)), jagged_graph_sum C p.off p.segment.live
      (fit p (.head _)) packed (rowBasis C (fancyPoint p col row)), sum_scale]
    refine congrArg (fun a => C.add a _) ?_
    apply sumRange_congr
    intro y _
    unfold segmentWeight
    change _ = C.mul _ (C.mul _ (if p.off ≤ y ∧ y < p.off + p.segment.live then _ else _))
    split
    · rw [C.mul_comm _ (packed y), mul_swap]; rfl
    · rw [C.mul_zero, C.mul_zero]

/-- Two unary reads per digit. Count measured array contractions and
interpolation, including the final projection. -/
theorem fancyTable_muls (n off height k : Nat) :
    mleMulCount (fancyJaggedTableMbp C n off height k) = n * 144 + 6 := by
  have h {N d : Nat} (o v : Nat) (l r : Fin d → Fin N) :
      (layers C o v l r).foldr (fun a acc => (1+a.blends)*(6*6) + acc) 6 = d*144+6 := by
    induction d generalizing o v with
    | zero => rfl
    | succ d ih => rw [layers, List.foldr_cons, List.foldr_cons, ih, Layer.blends, Layer.blends]; omega
  exact h _ _ _ _

/-- The measured evaluator returns exactly the arithmetic address graph
extension, including at non-Boolean column, row and address points. -/
theorem fancyTable_measured (off height k : Nat) (x y : Fin m → R) :
    let run := evalMleMeasured C (fancyJaggedTableMbp C m off height k) (packPairVec x y)
    run.value = fancyJaggedIndicatorMle C off height k x y ∧ run.allMuls = m * 144 + 6 := by
  dsimp only
  rw [evalMleMeasured_eq]
  exact ⟨fancyJaggedTableMbp_eval C off height k x y, fancyTable_muls C m off height k⟩

/-- Include table and high-column basis products and two scalar multiplies. -/
@[expose] def fancyMuls (m : Nat) (ps : List (FancyTable t K)) : Nat :=
  ps.foldr (fun p acc => mleMulCount (fancyJaggedTableMbp C (p.k.val+m) p.off p.height p.k.val)
    + t + (K-p.k.val) + 2 + acc) 0

theorem fancyJagged_muls (m : Nat) (ps : List (FancyTable t K)) :
    fancyMuls C m ps ≤ ps.length * (144*(m+K)+t+8) := by
  unfold fancyMuls
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldr_cons, fancyTable_muls, List.length_cons, Nat.succ_mul]
    have := p.k.isLt
    omega

/-- In §6's dense table domain each nonempty table occupies at least
one address. The general theorem above also permits oversized ID spaces. -/
theorem fancyJagged_dense_muls (m : Nat) (ps : List (FancyTable t K))
    (capacity : 2^t ≤ 2^m) :
    fancyMuls C m ps ≤ ps.length * (145*(m+K)+8) := by
  have ht := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp capacity
  exact Nat.le_trans (fancyJagged_muls C m ps) (Nat.mul_le_mul_left _ (by omega))

end Grouped

private theorem join_empty {α : Type u} {b : Nat} (l : Fin 0 → α) (r : Fin b → α) :
    Fancy.join (n := b+0) rfl l r = r := by funext i; simp [Fancy.join]

private theorem join_tail {α : Type u} {a b : Nat} (l : Fin (a+1) → α) (r : Fin b → α) :
    tailFin (Fancy.join (n := b+(a+1)) rfl l r) = Fancy.join rfl (tailFin l) r := by
  funext i; simp [tailFin, Fancy.join]

private theorem basis_join {a b n : Nat} (h : b+a = n)
    (x : Fin a → R) (y : Fin b → R) (u : Fin a → Bool) (v : Fin b → Bool) :
    eqBasis C (Fancy.join h x y) (Fancy.join h u v) =
      C.mul (eqBasis C x u) (eqBasis C y v) := by
  subst n
  induction a with
  | zero => simp only [join_empty, eqBasis, C.one_mul]
  | succ a ih =>
    simp only [eqBasis, join_tail, ih, C.mul_assoc]
    simp [headFin, Fancy.join]

private theorem basis_bits {n : Nat} (z : Fin n → R) (x : Fin n → Bool) :
    rowBasis C z (toNatBits x) = eqBasis C z x := by
  unfold rowBasis
  refine congrArg (eqBasis C z) ?_
  funext i
  rw [testBitNat_toNatBits, dite_eq_left i.isLt]

/-- The weight of each cell is the product of all three equality bases.
In particular the narrower table has zeros in its unused column bits. -/
theorem fancyCell {m t K : Nat} (p : FancyTable t K) (tab : Fin t → R)
    (col : Fin K → R) (row : Fin m → R) (j : Fin p.k.val → Bool) (i : Fin m → Bool) :
    C.mul (fancySelector C p tab col)
      (rowBasis C (fancyPoint p col row) (toNatBits j + 2^p.k.val * toNatBits i)) =
      C.mul (rowBasis C tab p.id.val)
        (C.mul (rowBasis C col (toNatBits j)) (eqBasis C row i)) := by
  have hk : p.k.val ≤ K := Nat.le_of_lt_succ p.k.isLt
  let lo := fun q : Fin p.k.val => col ⟨q.val,by omega⟩
  let hi := fun q : Fin (K-p.k.val) => col ⟨p.k.val+q.val,by omega⟩
  have e : Fancy.join (Nat.sub_add_cancel hk) lo hi = col := by
    funext q
    unfold Fancy.join lo hi
    split
    · rfl
    · exact congrArg col (Fin.ext (by dsimp; omega))
  have hz : ∀ n, toNatBits (fun _ : Fin n => false) = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => change 0 + 2 * toNatBits (fun _ : Fin n => false) = 0; rw [ih]
  have h := basis_join C (Nat.sub_add_cancel hk) lo hi j (fun _ => false)
  rw [e, ← basis_bits, Fancy.join_value, hz, Nat.mul_zero, Nat.add_zero] at h
  rw [← Fancy.join_value (Nat.add_comm m p.k.val) j i, basis_bits, fancyPoint,
    basis_join, h, fancySelector, C.mul_assoc, C.mul_assoc, mul_swap C _ (eqBasis C lo j)]

theorem fancyJagged_complete {F : Type} (D : CommRingModel F) [DecidableEq F] {m t K : Nat}
    (ps : List (FancyTable t K)) (tab : Fin t → F) (col : Fin K → F) (row : Fin m → F)
    (packed : Nat → F) (fit : ∀ p ∈ ps, p.off + p.segment.live ≤ 2^m)
    (cs : List F) (len : cs.length = m) :
    let p := play (honest D (asCube m packed) (asCube m (fancyWeight D ps tab col row))) cs
    checkProduct D (fancyClaim D ps tab col row packed)
      (fancyJaggedWeightFast D ps tab col row) p (mle D (asCube m packed) (point D p)) = true := by
  rw [fancyClaim_eq_sum D ps tab col row packed fit, ← cubeSum1_eq_range]
  exact jaggedPcs_sumcheck_complete D (asCube m packed) (asCube m (fancyWeight D ps tab col row))
    _ (fancyJaggedWeightFast_eq D ps tab col row) cs len

theorem fancyJagged_sound {F : Type} (D : CommRingModel F) [DecidableEq F] (dom : Cancel D)
    {m t K : Nat} (ps : List (FancyTable t K)) (tab : Fin t → F) (col : Fin K → F)
    (row : Fin m → F) (packed : Nat → F) (fit : ∀ p ∈ ps, p.off + p.segment.live ≤ 2^m)
    (s : F) (wrong : fancyClaim D ps tab col row packed ≠ s)
    (send : Transcript F → F × F) (coins : List F) (nd : coins.Nodup) :
    ((coinDraws coins m).filter (fun cs =>
      checkProduct D s (fancyJaggedWeightFast D ps tab col row) (play send cs)
        (mle D (asCube m packed) (point D (play send cs))))).length * coins.length ≤
      2 * m * (coinDraws coins m).length := by
  rw [fancyClaim_eq_sum D ps tab col row packed fit, ← cubeSum1_eq_range] at wrong
  exact jaggedPcs_sumcheck_sound D dom (asCube m packed) (asCube m (fancyWeight D ps tab col row))
    _ (fancyJaggedWeightFast_eq D ps tab col row) s wrong send coins nd

/-- Integer oracle from direct enumeration of the fifteen live cells.
Include an empty table at capacity and a nonzero gap at address zero. -/
@[expose] def fancySelfCheck : Bool :=
  let ps : List (FancyTable 2 2) := [⟨0,1,3,1⟩, ⟨1,2,2,7⟩, ⟨2,0,1,15⟩, ⟨3,2,0,16⟩]
  let tab := fun i : Fin 2 => Int.ofNat (3+i.val)
  let col := fun i : Fin 2 => if i.val = 0 then (7 : Int) else 2
  let row := fun i : Fin 4 => Int.ofNat (2+i.val)
  let s := fun i : Fin 4 => (#[4,3,6,2] : Array Int).getD i.val 0
  let v := fancyJaggedWeightFast intRingModel ps tab col row s
  v == -1058400 && v == mle intRingModel (asCube 4 (fancyWeight intRingModel ps tab col row)) s &&
    fancyClaim intRingModel ps tab col row (fun y => Int.ofNat (y+1)) == -7920

/-- Zero-length, adjacent and partially filled segments in one plan. -/
theorem jagged_plan_witness :
    planJaggedSegments 3 (heightSpecs [3,0,2,1]) =
      some [⟨0,0,3⟩, ⟨1,3,0⟩, ⟨2,3,2⟩, ⟨3,5,1⟩] := by rfl

/-- Exercise the executable verifier on packed buffers whose unused words
are nonzero. The integer oracles use direct basis summation at (5,6,7). -/
@[expose] def checkLayout (specs : List JaggedSegmentSpec) (words : Array Int)
    (expectedClaim expectedWeight expectedOpening : Int) : Bool :=
  match planJaggedSegments 3 specs with
  | none => false
  | some ps =>
    let r := fun i (j : Fin 3) => Int.ofNat (2 + i + j.val)
    let γ := fun i => Int.ofNat (2 * i + 3)
    let tables := fun i x => Int.ofNat (10 * i + x + 1)
    let packed := fun y => words.getD y 0
    let C := intRingModel
    let f := asCube 3 packed
    let g := asCube 3 (batchWeight C ps r γ)
    let fast := jaggedWeightFast C ps r γ
    let p := play (honest C f g) [5,6,7]
    let z := point C (m := 3) p
    let a := mle C f z
    let v := sparseClaim C ps packed r γ
    logicalClaims C tables r γ (specs.map (fun s => (s.segId,s.live))) == expectedClaim &&
      v == expectedClaim && productSum C f g == v &&
      fast z == expectedWeight && mle C g z == expectedWeight &&
      a == expectedOpening && checkProduct C v fast p a &&
      !checkProduct C v fast p.tail a &&
      (expectedWeight == 0 || !checkProduct C v fast p (a + 1))

/-- Cross-check one contiguous layout, its aligned counterpart, an exact fill,
an empty batch, and rejection of an overfull layout. -/
@[expose] def jaggedSelfCheck : Bool :=
  fancySelfCheck &&
  checkLayout (heightSpecs [3,0,2,1]) #[1,2,3,21,22,31,79,79] (-29845) 354448 (-2195) &&
  checkLayout [⟨0,3,0⟩, ⟨1,0,0⟩, ⟨2,2,2⟩, ⟨3,1,0⟩]
    #[1,2,3,79,21,22,31,79] (-29845) 36088 (-3136) &&
  checkLayout (heightSpecs [8]) #[1,2,3,4,5,6,7,8] 75 54096 46 &&
  checkLayout [] (Array.replicate 8 79) 0 0 79 &&
  (planJaggedSegments 3 (heightSpecs [3,0,6])).isNone

end Aurora.Proof.JaggedPcsReduction
end
