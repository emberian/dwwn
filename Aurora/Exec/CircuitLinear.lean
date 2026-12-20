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

/-- Boolean row selection is identical to the one in `tableRow`, including
the all-zero extension used when the row count is not a power of two. -/
@[expose] def linearColumn (m n : Nat) (c : ProvableCircuit W) (pub : Array W)
    (x : Fin c.depth → W) (select : GateRow W → SparseAffine W) : Lin :=
  let data := c.rows.toArray
  sumCube (fun y =>
    match data[cubeIndex y]? with
    | none => Lin.const gf192Zero
    | some g => Lin.scale (eqBasis gf192RingModel x y) (affineForm m n pub (select g)))
    (Lin.const gf192Zero)

theorem linearColumn_fits (m n : Nat) (c : ProvableCircuit W) (pub : Array W)
    (x : Fin c.depth → W) (select : GateRow W → SparseAffine W) :
    (linearColumn m n c pub x select).Fits m := by
  apply sumCube_fits _ _ _ (Lin.Fits.const _ _)
  intro y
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
  rw [linearColumn, mle_eq_cubeSum1]
  dsimp only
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

