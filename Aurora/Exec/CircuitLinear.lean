module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.WhirAlgebra
public import Aurora.Proof.ProvableCircuit

/-!
# Linear evaluations of committed circuit wires

A public affine form splits into a public offset and weighted evaluations at
Boolean points of the same WHIR table. Missing wires contribute zero even
when there are more committed cells for the masks.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false

public section
namespace Aurora.Exec.Circuit384

open Aurora.Prelude Aurora.Exec.FieldsSoA Aurora.Exec.Scaled
open Aurora.Proof.ProvableCircuit
open Aurora.Proof.MBP (consFin emptyFinVec eqBasis)
open Aurora.Proof.JaggedLayout (cubeSum1 mle_eq_cubeSum1)

structure Lin where
  offset : W
  terms : Weights
  deriving Inhabited, Repr, DecidableEq

namespace Lin

@[expose] def eval (l : Lin) (f : Tab) : W :=
  gf192AddExec l.offset (Scaled.total l.terms f)

@[expose] def Fits (l : Lin) (m : Nat) : Prop :=
  ∀ t ∈ l.terms, t.2.length = m

@[expose] def const (x : W) : Lin := ⟨x, []⟩

/-- Low bit first, as in the actual WHIR binding recursion. -/
@[expose] def point : Nat → Nat → List W
  | 0, _ => []
  | m+1, i => (if i % 2 = 0 then gf192Zero else gf192One) :: point m (i/2)

@[expose] def cell (m i : Nat) : Lin :=
  ⟨gf192Zero, [(gf192One, point m i)]⟩

@[expose] def add (a b : Lin) : Lin :=
  ⟨gf192AddExec a.offset b.offset, a.terms ++ b.terms⟩

@[expose] def scale (k : W) (a : Lin) : Lin :=
  ⟨gf192MulExec k a.offset, a.terms.map fun t => (gf192MulExec k t.1, t.2)⟩

theorem point_length (m i : Nat) : (point m i).length = m := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih => rw [point, List.length_cons, ih]

private theorem select_zero (a b : W) : mix gf192Zero a b = a := by
  let C := gf192RingModel
  change C.add a (C.mul C.zero (C.add a b)) = a
  rw [C.zero_mul, C.add_zero]

private theorem select_one (a b : W) : mix gf192One a b = b := by
  let C := gf192RingModel
  change C.add a (C.mul C.one (C.add (C.neg a) b)) = b
  rw [C.one_mul, ← C.add_assoc, C.add_right_neg, C.zero_add]

theorem mle_point (m i : Nat) (f : Tab) (hi : i < 2^m) :
    Scaled.mle (point m i) f = f i := by
  induction m generalizing i f with
  | zero =>
    have h : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    subst i
    rfl
  | succ m ih =>
    rw [Nat.pow_succ] at hi
    have small := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr hi
    have hi' : 2 * (i/2) + i%2 = i :=
      (Nat.add_comm _ _).trans (Nat.mod_add_div i 2)
    rw [point, Scaled.mle]
    rcases Nat.mod_two_eq_zero_or_one i with e | e
    · rw [e, Nat.add_zero] at hi'
      rw [ite_eq_left e, select_zero, ih _ _ small, hi']
    · rw [e] at hi'
      rw [e, ite_eq_right (by decide : ¬ (1 : Nat) = 0), select_one, ih _ _ small, hi']

theorem total_append (a b : Weights) (f : Tab) :
    Scaled.total (a ++ b) f = gf192AddExec (Scaled.total a f) (Scaled.total b f) := by
  induction a with
  | nil => exact (gf192RingModel.zero_add _).symm
  | cons t ts ih =>
    obtain ⟨k, x⟩ := t
    rw [List.cons_append, Scaled.total, Scaled.total, ih]
    exact (gf192RingModel.add_assoc _ _ _).symm

theorem total_scale (k : W) (ws : Weights) (f : Tab) :
    Scaled.total (ws.map fun t => (gf192MulExec k t.1, t.2)) f =
      gf192MulExec k (Scaled.total ws f) := by
  induction ws with
  | nil => exact (gf192RingModel.mul_zero _).symm
  | cons t ts ih =>
    obtain ⟨a, x⟩ := t
    rw [List.map_cons, Scaled.total, Scaled.total, ih]
    let C := gf192RingModel
    change C.add (C.mul (C.mul k a) (Scaled.mle x f)) (C.mul k (Scaled.total ts f)) =
      C.mul k (C.add (C.mul a (Scaled.mle x f)) (Scaled.total ts f))
    rw [C.mul_assoc, C.left_distrib]

@[simp] theorem eval_const (x : W) (f : Tab) : (const x).eval f = x :=
  gf192RingModel.add_zero _

@[simp] theorem eval_cell (m i : Nat) (f : Tab) (hi : i < 2^m) :
    (cell m i).eval f = f i := by
  simp only [eval, cell, Scaled.total, mle_point m i f hi]
  let C := gf192RingModel
  change C.add C.zero (C.add (C.mul C.one (f i)) C.zero) = f i
  rw [C.zero_add, C.add_zero, C.one_mul]

@[simp] theorem eval_add (a b : Lin) (f : Tab) :
    (a.add b).eval f = gf192AddExec (a.eval f) (b.eval f) := by
  simp only [eval, add, total_append]
  exact gf192RingModel.add_four_interchange a.offset (Scaled.total a.terms f) b.offset _

@[simp] theorem eval_scale (k : W) (a : Lin) (f : Tab) :
    (scale k a).eval f = gf192MulExec k (a.eval f) := by
  simp only [eval, scale, total_scale]
  exact (gf192RingModel.left_distrib _ _ _).symm

theorem Fits.const (x : W) (m : Nat) : (Lin.const x).Fits m :=
  fun _ h => False.elim (List.not_mem_nil h)

theorem Fits.cell (m i : Nat) : (Lin.cell m i).Fits m := by
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  exact point_length m i

theorem Fits.add {m : Nat} {a b : Lin} (ha : a.Fits m) (hb : b.Fits m) : (a.add b).Fits m := by
  intro t ht
  exact (List.mem_append.mp ht).elim (ha t) (hb t)

theorem Fits.scale {m : Nat} {a : Lin} (k : W) (ha : a.Fits m) : (Lin.scale k a).Fits m := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact ha u hu

end Lin

@[expose] def evalWords (l : Words Lin) (f : Tab) : Words W :=
  (l.1.eval f, l.2.1.eval f, l.2.2.eval f)

@[expose] def FitsWords (l : Words Lin) (m : Nat) : Prop :=
  l.1.Fits m ∧ l.2.1.Fits m ∧ l.2.2.Fits m

/-- Keep wire rows and masking cells separate. The circuit compiler uses zero
for missing source indices, regardless of the surrounding commitment layout. -/
@[expose] def wireTerm (m n : Nat) (t : Nat × W) : Lin :=
  if t.1 < n then Lin.scale t.2 (Lin.cell m t.1) else Lin.const gf192Zero

/-- Compile the input bank into the offset, retaining the sparse wire bank.
Repeated references add their full contributions. -/
@[expose] def affineForm (m n : Nat) (pub : Array W) (a : SparseAffine W) : Lin :=
  let base := a.inputs.foldr (fun t z => gf192AddExec (evalCoeff gf192RingModel pub t) z) a.offset
  a.wires.foldr (fun t z => Lin.add (wireTerm m n t) z) (Lin.const base)

private theorem wireTerm_fits (m n : Nat) (t : Nat × W) : (wireTerm m n t).Fits m := by
  unfold wireTerm
  split
  · exact Lin.Fits.scale _ (Lin.Fits.cell _ _)
  · exact Lin.Fits.const _ _

theorem affineForm_fits (m n : Nat) (pub : Array W) (a : SparseAffine W) :
    (affineForm m n pub a).Fits m := by
  unfold affineForm
  induction a.wires with
  | nil => exact Lin.Fits.const _ _
  | cons t ts ih => exact Lin.Fits.add (wireTerm_fits _ _ _) ih

private theorem eval_wireTerm (m : Nat) (t : Nat × W) (wit : Array W) (f : Tab)
    (fits : wit.size ≤ 2^m) (bound : ∀ i < wit.size, f i = wit[i]?.getD gf192Zero) :
    (wireTerm m wit.size t).eval f = evalCoeff gf192RingModel wit t := by
  unfold wireTerm evalCoeff
  split
  · rename_i hi
    rw [Lin.eval_scale, Lin.eval_cell _ _ _ (Nat.lt_of_lt_of_le hi fits), bound _ hi]
    rfl
  · rename_i hi
    rw [Lin.eval_const, Array.getElem?_eq_none (Nat.le_of_not_gt hi)]
    exact (gf192RingModel.mul_zero _).symm

theorem eval_affineForm (m : Nat) (pub wit : Array W) (a : SparseAffine W) (f : Tab)
    (fits : wit.size ≤ 2^m) (bound : ∀ i < wit.size, f i = wit[i]?.getD gf192Zero) :
    (affineForm m wit.size pub a).eval f = a.eval gf192RingModel pub wit := by
  let C := gf192RingModel
  let bank := fun (xs : Array W) (ts : List (Nat × W)) =>
    (ts.map (evalCoeff C xs)).foldr C.add C.zero
  have linear (ts : List (Nat × W)) (x : W) :
      (ts.foldr (fun t z => Lin.add (wireTerm m wit.size t) z) (Lin.const x)).eval f =
      C.add (bank wit ts) x := by
    induction ts with
    | nil => rw [List.foldr_nil, Lin.eval_const]; exact (C.zero_add x).symm
    | cons t ts ih =>
      rw [List.foldr_cons, Lin.eval_add, eval_wireTerm _ _ _ _ fits bound, ih]
      exact (C.add_assoc _ _ _).symm
  have pubPart (ts : List (Nat × W)) :
      ts.foldr (fun t z => gf192AddExec (evalCoeff C pub t) z) a.offset =
      C.add (bank pub ts) a.offset := by
    induction ts with
    | nil => exact (C.zero_add _).symm
    | cons t ts ih =>
      rw [List.foldr_cons, ih]
      exact (C.add_assoc _ _ _).symm
  rw [affineForm, SparseAffine.eval_sum]
  dsimp only
  rw [linear, pubPart, ← C.add_assoc, C.add_comm (bank wit a.wires)]

/-- Accumulate the terms of an entire cube. The right subtree supplies
the accumulator to the left subtree. No intermediate row list is copied. -/
@[expose] def sumCube : {k : Nat} → ((Fin k → Bool) → Lin) → Lin → Lin
  | 0, g, acc => Lin.add (g emptyFinVec) acc
  | _+1, g, acc => sumCube (fun y => g (consFin false y))
      (sumCube (fun y => g (consFin true y)) acc)

theorem eval_sumCube {k : Nat} (g : (Fin k → Bool) → Lin) (acc : Lin) (f : Tab) :
    (sumCube g acc).eval f =
      gf192AddExec (cubeSum1 gf192RingModel (fun y => (g y).eval f)) (acc.eval f) := by
  induction k generalizing acc with
  | zero => exact Lin.eval_add _ _ _
  | succ k ih =>
    rw [sumCube, ih, ih, cubeSum1]
    exact (gf192RingModel.add_assoc _ _ _).symm

theorem sumCube_fits {k m : Nat} (g : (Fin k → Bool) → Lin) (acc : Lin)
    (hg : ∀ y, (g y).Fits m) (ha : acc.Fits m) : (sumCube g acc).Fits m := by
  induction k generalizing acc with
  | zero => exact Lin.Fits.add (hg _) ha
  | succ k ih =>
    rw [sumCube]
    exact ih _ _ (fun y => hg (consFin false y)) (ih _ _ (fun y => hg (consFin true y)) ha)

/-! ## Coalescing repeated wire addresses

A wide affine bank can reference the same committed cell many times. Accumulate
the coefficient at the wire's numeric address, and construct its low-bit-first
evaluation point just once. All equivalences here quantify over arbitrary WHIR
tables, including tables whose high half is unrelated to the witness. -/
namespace ColumnBank
open Aurora.Proof.MBP (headFin tailFin)
private abbrev C := gf192RingModel

@[expose] def weights (m : Nat) (bank : Array W) (n : Nat) : Weights :=
  (List.range n).map fun i => (bank[i]?.getD gf192Zero, Lin.point m i)

@[inline, expose] def bump (k : W) (b : Array W) (t : Nat × W) : Array W :=
  let v := if t.2 = gf192One then k else gf192MulExec k t.2
  b.setIfInBounds t.1 (gf192AddExec v (b[t.1]?.getD gf192Zero))

private theorem bump_value (k : W) (b : Array W) (t : Nat × W) :
    bump k b t =
      b.setIfInBounds t.1 (C.add (C.mul k t.2) (b[t.1]?.getD gf192Zero)) := by
  unfold bump
  split
  · rename_i h
    rw [h, show C.mul k gf192One = k from C.mul_one k]
    rfl
  · rfl

private theorem total_step (m : Nat) (b : Array W) (n : Nat) (f : Tab) :
    Scaled.total (weights m b (n+1)) f =
      C.add (Scaled.total (weights m b n) f)
        (C.mul (b[n]?.getD gf192Zero) (Scaled.mle (Lin.point m n) f)) := by
  rw [weights, List.range_succ, List.map_append, Lin.total_append, List.map_singleton,
    Scaled.total, Scaled.total]
  exact congrArg (C.add _) (C.add_zero _)

private theorem total_empty (m n : Nat) (f : Tab) :
    Scaled.total (weights m (Array.replicate n gf192Zero) n) f = gf192Zero := by
  suffices ∀ j, Scaled.total (weights m (Array.replicate n gf192Zero) j) f = gf192Zero from this n
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    have z : (Array.replicate n gf192Zero)[j]?.getD gf192Zero = C.zero := by
      rw [Array.getElem?_replicate]
      split <;> rfl
    rw [total_step, ih, z, C.zero_mul, C.add_zero]

private theorem updated (m : Nat) (b : Array W) (i : Nat) (v : W)
    (hi : i < b.size) (f : Tab) (n : Nat) :
    let b' := b.setIfInBounds i (C.add v (b[i]?.getD gf192Zero))
    Scaled.total (weights m b' n) f =
      C.add (if i < n then C.mul v (Scaled.mle (Lin.point m i) f) else C.zero)
        (Scaled.total (weights m b n) f) := by
  intro b'
  induction n with
  | zero => exact (C.zero_add _).symm
  | succ n ih =>
    rw [total_step, total_step, ih]
    by_cases h : i = n
    · subst n
      rw [ite_eq_right (Nat.lt_irrefl _), C.zero_add, ite_eq_left (Nat.lt_succ_self _)]
      have get : b'[i]?.getD gf192Zero = C.add v (b[i]?.getD gf192Zero) := by
        simp only [b', Array.getElem?_setIfInBounds_self_of_lt hi, Option.getD_some]
      rw [get, C.right_distrib, ← C.add_assoc, C.add_comm _ (C.mul v _), C.add_assoc]
    · have get : b'[n]? = b[n]? := Array.getElem?_setIfInBounds_ne h
      rw [get, C.add_assoc]
      simp only [show i < n+1 ↔ i < n by omega]

private theorem bump_eval (m : Nat) (k : W) (b : Array W) (t : Nat × W) (f : Tab) :
    Scaled.total (weights m (bump k b t) b.size) f =
      C.add (C.mul k ((wireTerm m b.size t).eval f)) (Scaled.total (weights m b b.size) f) := by
  rw [bump_value, wireTerm]
  split
  · rename_i hit
    rw [updated m b t.1 (C.mul k t.2) hit, ite_eq_left hit, Lin.eval_scale, C.mul_assoc]
    have cell : (Lin.cell m t.1).eval f = Scaled.mle (Lin.point m t.1) f := by
      change C.add C.zero (C.add (C.mul C.one (Scaled.mle (Lin.point m t.1) f)) C.zero) = _
      rw [C.zero_add,C.add_zero,C.one_mul]
    rw [cell]
    rfl
  · rename_i miss
    rw [Array.setIfInBounds_def, dite_eq_right miss, Lin.eval_const,
      show gf192Zero = C.zero from rfl, C.mul_zero, C.zero_add]

abbrev Acc := W × Array W

@[expose] def emit (m : Nat) (a : Acc) : Lin := ⟨a.1, weights m a.2 a.2.size⟩

theorem emit_fits (m : Nat) (a : Acc) : (emit m a).Fits m := by
  intro t ht
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
  exact Lin.point_length _ _

@[expose] def appendRow (k : W) (pub : Array W) (row : SparseAffine W) (a : Acc) : Acc :=
  let base := row.inputs.foldr (fun t z => gf192AddExec (evalCoeff gf192RingModel pub t) z) row.offset
  (gf192AddExec (gf192MulExec k base) a.1, row.wires.foldl (bump k) a.2)

private theorem append_eval (m : Nat) (k : W) (pub : Array W) (row : SparseAffine W) (a : Acc) (f : Tab) :
    (appendRow k pub row a).2.size = a.2.size ∧
    (emit m (appendRow k pub row a)).eval f =
      C.add ((Lin.scale k (affineForm m a.2.size pub row)).eval f) ((emit m a).eval f) := by
  rw [Lin.eval_scale]
  suffices ∀ (ts : List (Nat × W)) (b : Array W) (base : W),
      (ts.foldl (bump k) b).size = b.size ∧
      C.add (C.add (C.mul k base) a.1)
          (Scaled.total (weights m (ts.foldl (bump k) b) (ts.foldl (bump k) b).size) f) =
        C.add (C.mul k ((ts.foldr (fun t z => Lin.add (wireTerm m b.size t) z)
          (Lin.const base)).eval f)) (C.add a.1 (Scaled.total (weights m b b.size) f)) from
    this row.wires a.2 _
  intro ts
  induction ts with
  | nil =>
    intro b base
    rw [List.foldl_nil,List.foldr_nil, Lin.eval_const,C.add_assoc]
    exact ⟨rfl,rfl⟩
  | cons t ts ih =>
    intro b base
    have hs : (bump k b t).size = b.size := by rw [bump_value, Array.size_setIfInBounds]
    obtain ⟨sz, ev⟩ := ih (bump k b t) base
    rw [List.foldl_cons, List.foldr_cons, ev, hs, bump_eval, Lin.eval_add]
    refine ⟨sz.trans hs, ?_⟩
    change C.add _ (C.add _ (C.add _ _)) = C.add (C.mul _ (C.add _ _)) _
    have swap (x y z : W) : C.add x (C.add y z) = C.add y (C.add x z) := by
      rw [← C.add_assoc, C.add_comm x y, C.add_assoc]
    rw [C.left_distrib, swap a.1, swap, C.add_assoc]

/-- Traverse the row cube low bit first. The two children use interleaved
row indices, and share all equality factors accumulated so far. -/
@[expose] def accumulate (pub : Array W) (data : Array (GateRow W))
    (select : GateRow W → SparseAffine W) :
    {k : Nat} → (Fin k → W) → Nat → Nat → W → Acc → Acc
  | 0, _, i, _, w, a =>
    match data[i]? with
    | none => a
    | some g => appendRow w pub (select g) a
  | _+1, x, i, stride, w, a =>
    let tail := tailFin x
    let lo := gf192MulExec w (gf192RingModel.eq1 (headFin x) false)
    let hi := gf192MulExec w (gf192RingModel.eq1 (headFin x) true)
    let next := accumulate pub data select tail (i+stride) (stride*2) hi a
    accumulate pub data select tail i (stride*2) lo next

@[expose] def atRow (m n : Nat) (pub : Array W) (data : Array (GateRow W))
    (select : GateRow W → SparseAffine W) (i : Nat) (w : W) : Lin :=
  match data[i]? with
  | none => Lin.const gf192Zero
  | some g => Lin.scale w (affineForm m n pub (select g))

private theorem accumulate_eval (m : Nat) (pub : Array W) (data : Array (GateRow W))
    (select : GateRow W → SparseAffine W) {k : Nat} (x : Fin k → W)
    (i stride : Nat) (w : W) (a : Acc) (f : Tab) :
    (accumulate pub data select x i stride w a).2.size = a.2.size ∧
    (emit m (accumulate pub data select x i stride w a)).eval f =
      C.add (cubeSum1 C fun y =>
        (atRow m a.2.size pub data select (i + stride * cubeIndex y)
          (C.mul w (eqBasis C x y))).eval f) ((emit m a).eval f) := by
  induction k generalizing i stride w a with
  | zero =>
    rw [accumulate, cubeSum1, eqBasis, C.mul_one, show cubeIndex emptyFinVec = 0 from rfl,
      Nat.mul_zero,Nat.add_zero,atRow]
    cases h : data[i]? with
    | none => exact ⟨rfl, by rw [Lin.eval_const]; exact (C.zero_add _).symm⟩
    | some g => exact append_eval _ _ _ _ _ _
  | succ k ih =>
    let lo := C.mul w (C.eq1 (headFin x) false)
    let hi := C.mul w (C.eq1 (headFin x) true)
    let b := accumulate pub data select (tailFin x) (i+stride) (stride*2) hi a
    obtain ⟨s₁,e₁⟩ := ih (tailFin x) (i+stride) (stride*2) hi a
    obtain ⟨s₀,e₀⟩ := ih (tailFin x) i (stride*2) lo b
    refine ⟨s₀.trans s₁, ?_⟩
    change (emit m (accumulate pub data select (tailFin x) i (stride*2) lo b)).eval f = _
    rw [e₀, show b.2.size = a.2.size from s₁, show (emit m b).eval f = _ from e₁,
      ← C.add_assoc, cubeSum1]
    have l (y : Fin k → Bool) :
        i + stride * cubeIndex (consFin false y) = i + stride*2 * cubeIndex y := by
      change i + stride * (0 + 2 * cubeIndex y) = _
      rw [Nat.zero_add, Nat.mul_assoc]
    have r (y : Fin k → Bool) :
        i + stride * cubeIndex (consFin true y) = i+stride + stride*2 * cubeIndex y := by
      change i + stride * (1 + 2 * cubeIndex y) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.mul_assoc]
    have e (v : Bool) (y : Fin k → Bool) :
        C.mul w (eqBasis C x (consFin v y)) =
          C.mul (C.mul w (C.eq1 (headFin x) v)) (eqBasis C (tailFin x) y) :=
      (C.mul_assoc w (C.eq1 (headFin x) v) _).symm
    simp only [l, r, e, lo, hi]

@[expose] def column (m n : Nat) (pub : Array W) (data : Array (GateRow W))
    (select : GateRow W → SparseAffine W) {k : Nat} (x : Fin k → W) : Lin :=
  emit m (accumulate pub data select x 0 1 gf192One (gf192Zero, Array.replicate n gf192Zero))

theorem column_eval (m n : Nat) (pub : Array W) (data : Array (GateRow W))
    (select : GateRow W → SparseAffine W) {k : Nat} (x : Fin k → W) (f : Tab) :
    (column m n pub data select x).eval f =
      (sumCube (fun y => atRow m n pub data select (cubeIndex y) (eqBasis gf192RingModel x y))
        (Lin.const gf192Zero)).eval f := by
  rw [column, (accumulate_eval _ _ _ _ _ _ _ _ _ _).2, eval_sumCube, Lin.eval_const]
  have z : (emit m (gf192Zero, Array.replicate n gf192Zero)).eval f = gf192Zero := by
    simp only [emit, Lin.eval, Array.size_replicate, total_empty]
    exact C.zero_add _
  rw [z]
  simp only [Array.size_replicate, Nat.one_mul, Nat.zero_add, show gf192One = C.one from rfl, C.one_mul]
  rfl

end ColumnBank

/-- When there are more wire references than the combined cost of initializing
and reading a dense coefficient bank, aggregate before emitting the WHIR terms.
Sparse columns continue to pay only for the wire references they contain. -/
@[expose] def linearColumn (m n : Nat) (c : ProvableCircuit W) (pub : Array W)
    (x : Fin c.depth → W) (select : GateRow W → SparseAffine W) : Lin :=
  let data := c.rows.toArray
  let refs := c.rows.foldl (fun r g => r + (select g).wires.length) 0
  if 2*n < refs then ColumnBank.column m n pub data select x else
    sumCube (fun y => ColumnBank.atRow m n pub data select (cubeIndex y) (eqBasis gf192RingModel x y))
      (Lin.const gf192Zero)

namespace ColumnBank
open Aurora.Proof.MBP (headFin tailFin)

/-- Traverse the same low-bit-first tree as sumCube. The right branch
feeds its result to the left branch so the exact order of every term,
including zeros and duplicate addresses, survives the traversal. -/
def collect (m n : Nat) (pub : Array W) (data : Array (GateRow W))
    (select : GateRow W → SparseAffine W) : List W → Nat → Nat → W → Lin → Lin
  | [], i, _, w, acc => Lin.add (atRow m n pub data select i w) acc
  | x::xs, i, stride, w, acc =>
    let hi := gf192MulExec w x
    let lo := gf192AddExec w hi
    let rest := collect m n pub data select xs (i+stride) (stride*2) hi acc
    collect m n pub data select xs i (stride*2) lo rest

private theorem collect_eq (m n : Nat) (pub : Array W) (data : Array (GateRow W))
    (select : GateRow W → SparseAffine W) {k : Nat} (x : Fin k → W)
    (i stride : Nat) (w : W) (acc : Lin) :
    collect m n pub data select (List.ofFn x) i stride w acc =
      sumCube (fun y => atRow m n pub data select (i + stride * cubeIndex y)
        (C.mul w (eqBasis C x y))) acc := by
  induction k generalizing i stride w acc with
  | zero =>
    rw [List.ofFn_zero, collect, sumCube, eqBasis, C.mul_one,
      show cubeIndex emptyFinVec = 0 from rfl, Nat.mul_zero, Nat.add_zero]
  | succ k ih =>
    have l (y : Fin k → Bool) :
        i + stride * cubeIndex (consFin false y) = i + stride*2 * cubeIndex y := by
      change i + stride * (0 + 2 * cubeIndex y) = _
      rw [Nat.zero_add, Nat.mul_assoc]
    have r (y : Fin k → Bool) :
        i + stride * cubeIndex (consFin true y) = i+stride + stride*2 * cubeIndex y := by
      change i + stride * (1 + 2 * cubeIndex y) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.mul_assoc]
    have e (v : Bool) (y : Fin k → Bool) :
        C.mul w (eqBasis C x (consFin v y)) =
          C.mul (C.mul w (C.eq1 (headFin x) v)) (eqBasis C (tailFin x) y) :=
      (C.mul_assoc w (C.eq1 (headFin x) v) _).symm
    have lo : C.mul w (C.eq1 (headFin x) false) =
        gf192AddExec w (gf192MulExec w (headFin x)) := by
      change C.mul w (C.add C.one (headFin x)) = _
      rw [C.left_distrib, C.mul_one]
      rfl
    rw [List.ofFn_succ, collect, sumCube]
    change collect m n pub data select (List.ofFn (tailFin x)) i (stride*2)
      (gf192AddExec w (gf192MulExec w (headFin x)))
      (collect m n pub data select (List.ofFn (tailFin x)) (i+stride) (stride*2)
        (gf192MulExec w (headFin x)) acc) = _
    simp only [ih, l, r, e, lo]
    rfl

end ColumnBank

/-- Sparse columns share equality factors between siblings. Dense columns
continue to coalesce into the indexed coefficient bank. -/
@[expose] def linearColumnFast (m n : Nat) (c : ProvableCircuit W) (pub : Array W)
    (x : Fin c.depth → W) (select : GateRow W → SparseAffine W) : Lin :=
  let data := c.rows.toArray
  let refs := c.rows.foldl (fun r g => r + (select g).wires.length) 0
  if 2*n < refs then ColumnBank.column m n pub data select x else
    ColumnBank.collect m n pub data select (List.ofFn x) 0 1 gf192One (Lin.const gf192Zero)

@[csimp] theorem linearColumn_csimp : @linearColumn = @linearColumnFast := by
  funext m n c pub x select
  simp only [linearColumnFast, ColumnBank.collect_eq, Nat.one_mul, Nat.zero_add,
    show gf192One = gf192RingModel.one from rfl, gf192RingModel.one_mul, linearColumn]

theorem linearColumn_eval (m n : Nat) (c : ProvableCircuit W) (pub : Array W)
    (x : Fin c.depth → W) (select : GateRow W → SparseAffine W) (f : Tab) :
    (linearColumn m n c pub x select).eval f =
      (sumCube (fun y =>
        match c.rows.toArray[cubeIndex y]? with
        | none => Lin.const gf192Zero
        | some g => Lin.scale (eqBasis gf192RingModel x y) (affineForm m n pub (select g)))
        (Lin.const gf192Zero)).eval f := by
  unfold linearColumn
  dsimp only
  split
  · exact ColumnBank.column_eval _ _ _ _ _ _ _
  · rfl

theorem linearColumn_fits (m n : Nat) (c : ProvableCircuit W) (pub : Array W)
    (x : Fin c.depth → W) (select : GateRow W → SparseAffine W) :
    (linearColumn m n c pub x select).Fits m := by
  unfold linearColumn
  dsimp only
  split
  · exact ColumnBank.emit_fits _ _
  apply sumCube_fits _ _ _ (Lin.Fits.const _ _)
  intro y
  unfold ColumnBank.atRow
  split
  · exact Lin.Fits.const _ _
  · exact Lin.Fits.scale _ (affineForm_fits _ _ _ _)

private theorem eval_linearColumn (m : Nat) (c : ProvableCircuit W) (pub wit : Array W)
    (x : Fin c.depth → W) (f : Tab) (fits : wit.size ≤ 2^m)
    (bound : ∀ i < wit.size, f i = wit[i]?.getD gf192Zero)
    (select : GateRow W → SparseAffine W) (proj : Words W → W)
    (zero : proj (gf192Zero,gf192Zero,gf192Zero) = gf192Zero)
    (pick : ∀ g, (select g).eval gf192RingModel pub wit =
      proj (g.eval gf192RingModel pub wit)) :
    (linearColumn m wit.size c pub x select).eval f =
      Aurora.Proof.MBP.mle gf192RingModel
        (fun y => proj (triples gf192RingModel c pub wit y)) x := by
  rw [linearColumn_eval, mle_eq_cubeSum1]
  rw [eval_sumCube, Lin.eval_const]
  refine (gf192RingModel.add_zero _).trans ?_
  apply congrArg (cubeSum1 gf192RingModel)
  funext y
  simp only [triples, tableRow, gateTable, List.getElem?_toArray, List.getElem?_map]
  cases h : c.rows[cubeIndex y]? with
  | none =>
    rw [Lin.eval_const]
    change gf192Zero = gf192RingModel.mul _ (proj (gf192Zero, gf192Zero, gf192Zero))
    rw [zero]
    exact (gf192RingModel.mul_zero _).symm
  | some g =>
    rw [Lin.eval_scale, eval_affineForm _ _ _ _ _ fits bound, pick]
    rfl

/-- The three linear evaluations requested from the committed table. -/
@[expose] def linearColumns (m n : Nat) (c : ProvableCircuit W)
    (pub : Array W) (x : Fin c.depth → W) : Words Lin :=
  (linearColumn m n c pub x GateRow.left, linearColumn m n c pub x GateRow.right,
    linearColumn m n c pub x GateRow.out)

theorem linearColumns_fits (m n : Nat) (c : ProvableCircuit W)
    (pub : Array W) (x : Fin c.depth → W) :
    FitsWords (linearColumns m n c pub x) m :=
  ⟨linearColumn_fits _ _ _ _ _ _, linearColumn_fits _ _ _ _ _ _, linearColumn_fits _ _ _ _ _ _⟩

/-- The weighted WHIR queries give the exact terminal operands of zerocheck
for every sparse circuit and every extension of the wire table. -/
theorem eval_linearColumns (m : Nat) (c : ProvableCircuit W) (pub wit : Array W)
    (τ x : Fin c.depth → W) (f : Tab) (fits : wit.size ≤ 2^m)
    (bound : ∀ i < wit.size, f i = wit[i]?.getD gf192Zero) :
    evalWords (linearColumns m wit.size c pub x) f =
      atColumns gf192RingModel (columns gf192RingModel c pub wit τ) x := by
  exact Prod.ext
    (eval_linearColumn m c pub wit x f fits bound GateRow.left Prod.fst rfl (fun _ => rfl))
    (Prod.ext
      (eval_linearColumn m c pub wit x f fits bound GateRow.right (fun t => t.2.1) rfl (fun _ => rfl))
      (eval_linearColumn m c pub wit x f fits bound GateRow.out (fun t => t.2.2) rfl (fun _ => rfl)))

/-- A nonempty linear combination of opposite corners reads exactly the
intended committed cells, for arbitrary contents of the other addresses. -/
theorem endpoint_witness :
    (Lin.add (Lin.scale gf192One (Lin.cell 2 0)) (Lin.cell 2 3)).Fits 2 ∧
    ∀ f, (Lin.add (Lin.scale gf192One (Lin.cell 2 0)) (Lin.cell 2 3)).eval f =
      gf192AddExec (f 0) (f 3) := by
  refine ⟨Lin.Fits.add (Lin.Fits.scale _ (Lin.Fits.cell _ _)) (Lin.Fits.cell _ _), ?_⟩
  intro f
  rw [Lin.eval_add, Lin.eval_scale, Lin.eval_cell 2 0 f (by decide),
    Lin.eval_cell 2 3 f (by decide), show gf192MulExec gf192One (f 0) = f 0 from
      gf192RingModel.one_mul _]

/-- Non-power-of-two rows and a repeated wire. Address 2 is occupied in
the WHIR table but is outside the two allowed private wires. -/
@[expose] def sparseBoundaryCircuit : ProvableCircuit W :=
  let a : SparseAffine W := ⟨gf192Zero,[(0,gf192One)],[(1,gf192One),(1,gf192One),(2,gf192One)]⟩
  let b : SparseAffine W := ⟨gf192One,[],[(0,gf192One)]⟩
  let z : SparseAffine W := ⟨gf192Zero,[],[]⟩
  ⟨[⟨a,b,z⟩,⟨b,z,a⟩,⟨z,a,b⟩],1⟩

theorem sparse_boundary_witness :
    let x := fun _ : Fin sparseBoundaryCircuit.depth => (⟨7,13,0⟩ : W)
    let l := linearColumns 2 2 sparseBoundaryCircuit #[gf192One] x
    let wit := #[gf192One,gf192Zero]
    let f := fun i : Nat => wit[i]?.getD gf192One
    FitsWords l 2 ∧ l.1.terms.length = 3 ∧
      evalWords l f = atColumns gf192RingModel (columns gf192RingModel sparseBoundaryCircuit #[gf192One] wit x) x := by
  intro x l wit f
  refine ⟨linearColumns_fits _ _ _ _ _, rfl, ?_⟩
  refine eval_linearColumns 2 sparseBoundaryCircuit _ wit x x f (by decide) ?_
  intro i hi
  unfold f
  rw [Array.getElem?_eq_getElem hi]
  rfl

end Aurora.Exec.Circuit384
end

