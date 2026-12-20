module
/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.LazyDotWide

/-!
# Materialized read-once matrix branching programs

`MBP` registers the array implementation before compiling the binary
entry point. Here we connect it to the exhaustive MLE, count contractions
and row writes, and refine the same evaluator to packed binary field rows.
-/

set_option autoImplicit false

public section
namespace Aurora.Proof.MBP

universe u
variable {R : Type u} {n w : Nat}

section ArrayKernel
variable (C : CommRingModel R)

theorem evalMleFastArray_eq_mle (M : MBP R n w) (h : M.IsReadOnce) (z : Fin n → R) :
    evalMleFastArray C M z = mle C (evalBool C M) z := by
  rw [evalMleFastArray_eq_evalMleFast, mbp_evalMleFast_eq_mle C M h]

end ArrayKernel

@[expose] def evalMleFastArray2 {R : Type u} {k w : Nat} (C : CommRingModel R)
    (M : MBP R (k + k) w) (r s : Fin k → R) : R :=
  evalMleFastArray C M (packPairVec r s)

/-- The binary wrapper was compiled after the unary rewrite. -/
theorem evalMleFast2_csimp : @evalMleFast2 = @evalMleFastArray2 := by
  funext R k w C M r s
  exact (evalMleFastArray_eq_evalMleFast C M (packPairVec r s)).symm

/-! ## Operation counts

A product consumed by the dot fold costs one contraction multiply and one
accumulation. In a unary layer it also needs one interpolation multiply, in
a pair three. We count operations in the ring model and treat user-supplied
matrix and challenge lookups as inputs. This diagnostic pass shares the
column fold with the fast path and is never called from it.
-/

/-- Number of blends per cell, before the row times column multiplication. -/
@[expose] def Layer.blends : Layer R n w → Nat
  | .unary .. => 1
  | .pair .. => 3

/-- Count only the layer contractions, excluding interpolation and final projection. -/
@[expose] def layerMulCount (M : MBP R n w) : Nat :=
  M.layers.foldr (fun _ t => w * w + t) 0

/-- All ring multiplications including interpolation and the final dot product. -/
@[expose] def mleMulCount (M : MBP R n w) : Nat :=
  M.layers.foldr (fun l t => (1 + l.blends) * (w * w) + t) w

structure MeasuredMle (R : Type u) where
  value : R
  layerMuls : Nat
  allMuls : Nat
  rowWrites : Nat

section Measure
variable (C : CommRingModel R)

@[inline, expose] def countedDot (u v : Fin w → R) : R × Nat :=
  dotFold C u v (fun p s => (C.add p s.1, s.2 + 1)) (C.zero, 0)

theorem countedDot_eq (u v : Fin w → R) :
    countedDot C u v = (scratchDot C u v, w) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    unfold countedDot scratchDot dotFold at *
    rw [Fin.foldr_succ, Fin.foldr_succ (fun i s => C.add (C.mul (u i) (v i)) s)]
    rw [ih (fun i => u i.succ) (fun i => v i.succ)]

@[expose] def countedMat (row : Array R) (m : Fin w → Fin w → R) : Array R × Nat :=
  let cells := Array.ofFn fun j => countedDot C (arrayRow C row) (fun i => m i j)
  (cells.map Prod.fst, cells.foldl (fun acc cell => acc + cell.2) 0)

private theorem sum_column_counts {k : Nat} (f : Fin k → R) (q : Nat) :
    (Array.ofFn (fun i => (f i, q))).foldl (fun acc cell => acc + cell.2) 0 = k * q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Array.ofFn_succ, Array.foldl_push, Nat.succ_mul]
    exact congrArg (· + q) (ih fun i => f i.castSucc)

theorem countedMat_eq (row : Array R) (m : Fin w → Fin w → R) :
    countedMat C row m = (vecMatArray C row m, w * w) := by
  simp only [countedMat, countedDot_eq, Array.map_ofFn, sum_column_counts]
  rfl

/-- Combine the column counts as the row is written. The next iteration
retains just the new row and three counters, even on very deep schedules. -/
@[expose] def measureRows (z : Fin n → R) :
    List (Layer R n w) → MeasuredMle (Array R) → MeasuredMle (Array R)
  | [], s => s
  | l :: ls, s =>
    let next := withLayerMatrix C z l (countedMat C s.value)
    measureRows z ls ⟨next.1, s.layerMuls + next.2,
      s.allMuls + (1 + l.blends) * next.2, s.rowWrites + next.1.size⟩

/-- The final dot product adds to the total but not to the contractions. -/
@[expose] def measureLayers (z : Fin n → R) (v : Fin w → R)
    (ls : List (Layer R n w)) (row : Array R) : MeasuredMle R :=
  let s := measureRows C z ls ⟨row, 0, 0, 0⟩
  let out := countedDot C (arrayRow C s.value) v
  ⟨out.1, s.layerMuls, s.allMuls + out.2, s.rowWrites⟩

private theorem measureRows_eq (z : Fin n → R) (ls : List (Layer R n w))
    (s : MeasuredMle (Array R)) (t : Nat) :
    let out := measureRows C z ls s
    (out.value, out.layerMuls, out.allMuls + t, out.rowWrites) =
    (evalLayersMleArray C z ls s.value, s.layerMuls + ls.foldr (fun _ k => w * w + k) 0,
     s.allMuls + ls.foldr (fun l k => (1 + l.blends) * (w * w) + k) t,
     s.rowWrites + ls.length * w) := by
  induction ls generalizing s with
  | nil => simp only [measureRows, evalLayersMleArray, List.foldr_nil,
      List.length_nil, Nat.zero_mul, Nat.add_zero]
  | cons l ls ih =>
    simp only [measureRows, withLayerMatrix_eq, countedMat_eq, ih, evalLayersMleArray,
      List.foldr_cons, List.length_cons, Nat.succ_mul, vecMatArray, Array.size_ofFn,
      Nat.add_assoc]
    rw [Nat.add_comm w (ls.length * w)]

/-- The initial row accounts for another width in writes. -/
@[expose] def evalMleMeasured (M : MBP R n w) (z : Fin n → R) : MeasuredMle R :=
  let init := Array.ofFn M.u
  let t := measureLayers C z M.v M.layers init
  { t with rowWrites := t.rowWrites + init.size }

theorem evalMleMeasured_eq (M : MBP R n w) (z : Fin n → R) :
    evalMleMeasured C M z =
      ⟨evalMleFastArray C M z, layerMulCount M, mleMulCount M, (M.layers.length + 1) * w⟩ := by
  have h := measureRows_eq C z M.layers ⟨Array.ofFn M.u, 0, 0, 0⟩ w
  simp only [Prod.mk.injEq, Nat.zero_add] at h
  obtain ⟨row, layers, total, writes⟩ := h
  simp only [evalMleMeasured, measureLayers, countedDot_eq, row, layers, total, writes,
    Array.size_ofFn, Nat.succ_mul]
  rfl
end Measure

theorem evalMleFastArray_muls_exact (M : MBP R n w) :
    layerMulCount M = M.layers.length * w ^ 2 := by
  unfold layerMulCount
  rw [Nat.pow_two]
  induction M.layers with
  | nil => exact (Nat.zero_mul _).symm
  | cons l ls ih =>
    rw [List.foldr_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem evalMleFastArray_muls_le (M : MBP R n w) {wMax : Nat} (hw : w ≤ wMax) :
    layerMulCount M ≤ M.layers.length * wMax ^ 2 := by
  rw [evalMleFastArray_muls_exact]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw 2)

theorem evalMleFastArray_total_muls_le (M : MBP R n w) :
    mleMulCount M ≤ 4 * layerMulCount M + w := by
  unfold mleMulCount layerMulCount
  induction M.layers with
  | nil => simp
  | cons l ls ih =>
    rw [List.foldr_cons, List.foldr_cons, Nat.mul_add, Nat.add_assoc]
    have h : 1 + l.blends ≤ 4 := by cases l <;> simp [Layer.blends]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ h) ih

/-! ## Packed binary tower

The live row consists of three `Array UInt64` lanes. Form each packed word
once and push all its limbs together. The matrix and challenge are packed
too. Conversion to syntax appears only in the refinement statements.
-/

open Aurora.Exec.FieldsSoA
open Aurora.Core.Syntax (GF2_192)

@[inline, expose] def soaRowOfFn (f : Fin w → GF192Word) : SoA3GF192 :=
  Fin.foldlTR w (fun a i => soa3Push a (f i)) (soa3MkEmpty w)

private theorem pack_eq (f : Fin w → GF192Word) (cap : Nat) :
    Fin.foldl w (fun a i => soa3Push a (f i)) (soa3MkEmpty cap) =
      ⟨Array.ofFn (fun i => (f i).w0), Array.ofFn (fun i => (f i).w1),
       Array.ofFn (fun i => (f i).w2)⟩ := by
  induction w with
  | zero => simp only [Fin.foldl_zero, Array.ofFn_zero]; rfl
  | succ w ih =>
    rw [Fin.foldl_succ_last, ih (fun i => f i.castSucc), Array.ofFn_succ,
      Array.ofFn_succ, Array.ofFn_succ]
    rfl

@[inline, expose] def soaRow (u : SoA3GF192) (i : Fin w) : GF192Word := soa3Get u i.val

theorem soaRow_ofFn (f : Fin w → GF192Word) :
    (soaRow (soaRowOfFn f) : Fin w → GF192Word) = f := by
  funext i
  unfold soaRowOfFn
  rw [← Fin.foldl_eq_foldlTR, pack_eq]
  simp [soaRow, soa3Get, Array.getD]

open Aurora.Exec (GF192Wide)

/-- Matrix interpolation uses the same carryless kernel as contraction,
but must reduce each blend before using it as the next multiplier. -/
@[inline, expose] def interpolationRing : CommRingModel GF192Word :=
  { gf192RingModel with
    mul := fun x y => (GF192Wide.mul x y).reduce
    mul_assoc := by simp only [GF192Wide.reduce_mul]; exact gf192RingModel.mul_assoc
    mul_comm := by simp only [GF192Wide.reduce_mul]; exact gf192RingModel.mul_comm
    one_mul := by simp only [GF192Wide.reduce_mul]; exact gf192RingModel.one_mul
    mul_one := by simp only [GF192Wide.reduce_mul]; exact gf192RingModel.mul_one
    zero_mul := by simp only [GF192Wide.reduce_mul]; exact gf192RingModel.zero_mul
    mul_zero := by simp only [GF192Wide.reduce_mul]; exact gf192RingModel.mul_zero
    left_distrib := by simp only [GF192Wide.reduce_mul]; exact gf192RingModel.left_distrib
    right_distrib := by simp only [GF192Wide.reduce_mul]; exact gf192RingModel.right_distrib }

theorem interpolationRing_eq : interpolationRing = gf192RingModel := by
  simp only [interpolationRing, GF192Wide.reduce_mul]
  rfl

/-- Read the matrix column directly, without allocating a packed copy.
The six wide limbs accumulate with XOR, reducing just once per column. -/
@[inline, expose] def wideDot (u v : Fin w → GF192Word) : GF192Word :=
  (Fin.foldr w (fun i s => (GF192Wide.mul (u i) (v i)).add s)
    (⟨0,0,0,0,0,0⟩ : GF192Wide)).reduce

theorem wideDot_eq (u v : Fin w → GF192Word) :
    wideDot u v = scratchDot gf192RingModel u v := by
  induction w with
  | zero =>
    have h : reduce128_0x1b 0 0 = 0 := by decide
    simp only [wideDot, scratchDot, dotFold, Fin.foldr_zero, GF192Wide.reduce, h]
    rfl
  | succ w ih =>
    unfold wideDot scratchDot dotFold at *
    rw [Fin.foldr_succ, GF192Wide.reduce_add, GF192Wide.reduce_mul, ih,
        Fin.foldr_succ (fun i s => gf192RingModel.add (gf192RingModel.mul (u i) (v i)) s)]
    rfl

@[expose] def evalLayersGF192 (z : Fin n → GF192Word) :
    List (Layer GF192Word n w) → SoA3GF192 → SoA3GF192
  | [], u => u
  | l :: ls, u =>
    let row := withLayerMatrix interpolationRing z l fun m =>
      soaRowOfFn fun j => wideDot (soaRow u) (fun i => m i j)
    evalLayersGF192 z ls row

@[expose] def evalMbpGF192Fast (M : MBP GF192Word n w) (z : Fin n → GF192Word) : GF192Word :=
  let row := evalLayersGF192 z M.layers (soaRowOfFn M.u)
  wideDot (soaRow row) M.v

/-- The corresponding program over the logical ring has the same schedule. -/
@[expose] def Layer.mapEntries {S : Type u} (f : R → S) : Layer R n w → Layer S n w
  | .unary i m => .unary i fun a r c => f (m a r c)
  | .pair i j m => .pair i j fun a b r c => f (m a b r c)

@[expose] def MBP.mapEntries {S : Type u} (f : R → S) (M : MBP R n w) : MBP S n w :=
  ⟨f ∘ M.u, M.layers.map (Layer.mapEntries f), f ∘ M.v⟩

theorem MBP.mapEntries_schedule {S : Type u} (f : R → S) (M : MBP R n w) :
    layersVars (M.mapEntries f).layers = layersVars M.layers := by
  unfold MBP.mapEntries
  induction M.layers with
  | nil => rfl
  | cons l ls ih =>
    cases l <;> simp only [List.map, layersVars, Layer.mapEntries, Layer.vars] at * <;> rw [ih]

private theorem mapBlend (t x y : GF192Word) :
    toSyntaxGF192 (blend gf192RingModel t x y) =
      blend GF2_192.ringModel (toSyntaxGF192 t) (toSyntaxGF192 x) (toSyntaxGF192 y) := by
  change toSyntaxGF192 (gf192AddExec x (gf192MulExec t (gf192AddExec y x))) = _
  rw [gf192AddExec_eq_syntax, gf192MulExec_eq_syntax, gf192AddExec_eq_syntax]
  rfl

private theorem mapMatrix (z : Fin n → GF192Word) (l : Layer GF192Word n w) (i j : Fin w) :
    toSyntaxGF192 (layerMatrix gf192RingModel z l i j) =
      layerMatrix GF2_192.ringModel (toSyntaxGF192 ∘ z) (l.mapEntries toSyntaxGF192) i j := by
  cases l <;> simp only [Layer.mapEntries, layerMatrix, withLayerMatrix, id, mapBlend, Function.comp_apply]

private theorem mapDot (u v : Fin w → GF192Word) :
    toSyntaxGF192 (scratchDot gf192RingModel u v) =
      scratchDot GF2_192.ringModel (toSyntaxGF192 ∘ u) (toSyntaxGF192 ∘ v) := by
  unfold scratchDot dotFold
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [Fin.foldr_succ, Fin.foldr_succ (fun i s =>
      GF2_192.ringModel.add (GF2_192.ringModel.mul ((toSyntaxGF192 ∘ u) i)
        ((toSyntaxGF192 ∘ v) i)) s)]
    exact (gf192AddExec_eq_syntax _ _).trans (congr (congrArg GF2_192.add
      (gf192MulExec_eq_syntax (u 0) (v 0))) (ih (tailFin u) (tailFin v)))

theorem evalLayersGF192_eq (z : Fin n → GF192Word) (ls : List (Layer GF192Word n w))
    (u : Fin w → GF192Word) :
    (toSyntaxGF192 ∘ soaRow (evalLayersGF192 z ls (soaRowOfFn u)) : Fin w → GF2_192) =
      arrayRow GF2_192.ringModel (evalLayersMleArray GF2_192.ringModel (toSyntaxGF192 ∘ z)
        (ls.map (Layer.mapEntries toSyntaxGF192)) (Array.ofFn (toSyntaxGF192 ∘ u))) := by
  induction ls generalizing u with
  | nil => rw [evalLayersGF192, List.map, evalLayersMleArray, soaRow_ofFn, arrayRow_ofFn]
  | cons l ls ih =>
    simp only [evalLayersGF192, interpolationRing_eq, withLayerMatrix_eq, wideDot_eq, soaRow_ofFn, ih, List.map, evalLayersMleArray,
      vecMatArray, arrayRow_ofFn, Function.comp_def, mapDot, mapMatrix]

theorem evalMbpGF192Fast_eq_evalMleFastArray (M : MBP GF192Word n w) (z : Fin n → GF192Word) :
    toSyntaxGF192 (evalMbpGF192Fast M z) =
      evalMleFastArray GF2_192.ringModel (M.mapEntries toSyntaxGF192) (toSyntaxGF192 ∘ z) := by
  simp only [evalMbpGF192Fast, wideDot_eq, mapDot, evalLayersGF192_eq, evalMleFastArray, MBP.mapEntries]

theorem evalMbpGF192Fast_eq_mle (M : MBP GF192Word n w) (h : M.IsReadOnce) (z : Fin n → GF192Word) :
    toSyntaxGF192 (evalMbpGF192Fast M z) =
      mle GF2_192.ringModel (evalBool GF2_192.ringModel (M.mapEntries toSyntaxGF192))
        (toSyntaxGF192 ∘ z) := by
  rw [evalMbpGF192Fast_eq_evalMleFastArray, evalMleFastArray_eq_mle]
  unfold MBP.IsReadOnce
  rw [MBP.mapEntries_schedule]
  exact h

end Aurora.Proof.MBP
end
