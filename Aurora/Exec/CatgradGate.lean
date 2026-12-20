module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.OpenHypergraphCsrInterface

set_option autoImplicit false

public section

namespace Aurora.Exec.OpenHypergraph

open Aurora.Prelude

/-! # Polynomial gates and their local pullbacks

The pairing is bilinear over the given commutative ring. A transposed matrix uses
a fresh row-major payload, so the reverse evaluator runs the ordinary matrix gate.
-/

variable {R : Type}

/-- The gate that consumes two residual ports and creates one product witness. -/
@[expose] def isProduct : DiffHgOp R → Bool
  | .mul => true
  | .add | .const _ | .copy _ | .scale _ | .matVec _ _ _ => false

@[expose] def hgInputs : DiffHgOp R → Nat
  | .const _ => 0
  | .copy _ | .scale _ => 1
  | .add | .mul => 2
  | .matVec _ cols _ => cols

@[expose] def hgOutputs : DiffHgOp R → Nat
  | .copy k => k
  | .matVec rows _ _ => rows
  | .const _ | .add | .scale _ | .mul => 1

/-- A nonzero constant has zero derivative but cannot be pulled through a pairing. -/
@[expose] def homogeneousGate : DiffHgOp R → Bool
  | .const _ | .mul => false
  | .copy _ | .add | .scale _ | .matVec _ _ _ => true

variable (C : CommRingModel R)

@[expose] def hgDot (x y : List R) : R :=
  (List.zipWith C.mul x y).foldr C.add C.zero

@[expose] def transposeWeights (rows cols : Nat) (w : Array R) : Array R :=
  ((List.range (cols * rows)).map fun k =>
    w.getD (k % rows * cols + k / rows) C.zero).toArray

/-- Materialize the input once to keep each scalar product linear in the row width. -/
@[expose] def hgMatVec (rows cols : Nat) (w : Array R) (x : List R) : List R :=
  let a := x.toArray
  let js := List.range cols
  (List.range rows).map fun i =>
    (js.map fun j => C.mul (w.getD (i * cols + j) C.zero) (a.getD j C.zero)).foldr C.add C.zero

@[expose] def gate (op : DiffHgOp R) (x : List R) : List R :=
  match op with
  | .const c => [c]
  | .copy k => List.replicate k (x.headD C.zero)
  | .add => [C.add (x.headD C.zero) (x.tail.headD C.zero)]
  | .scale c => [C.mul c (x.headD C.zero)]
  | .mul => [C.mul (x.headD C.zero) (x.tail.headD C.zero)]
  | .matVec r c w => hgMatVec C r c w x

@[expose] def tangentGate (op : DiffHgOp R) (x dx : List R) : List R :=
  match op with
  | .const _ => [C.zero]
  | .mul => [C.add (C.mul (dx.headD C.zero) (x.tail.headD C.zero))
      (C.mul (x.headD C.zero) (dx.tail.headD C.zero))]
  | .copy _ | .add | .scale _ | .matVec _ _ _ => gate C op dx

@[expose] def pullGate (op : DiffHgOp R) (x q : List R) : List R :=
  match op with
  | .const _ => []
  | .copy _ => [q.foldr C.add C.zero]
  | .add => gate C (.copy 2) q
  | .scale c => gate C (.scale c) q
  | .mul => [C.mul (x.tail.headD C.zero) (q.headD C.zero),
      C.mul (x.headD C.zero) (q.headD C.zero)]
  | .matVec r c w => gate C (.matVec c r (transposeWeights C r c w)) q

theorem gate_length (op : DiffHgOp R) (x : List R) :
    (gate C op x).length = hgOutputs op := by
  cases op <;> simp only [gate, hgMatVec, hgOutputs, List.length_replicate,
    List.length_map, List.length_range, List.length_cons, List.length_nil]

theorem tangentGate_length (op : DiffHgOp R) (x dx : List R) :
    (tangentGate C op x dx).length = hgOutputs op := by
  cases op <;> simp only [tangentGate, gate_length, hgOutputs, List.length_cons, List.length_nil]

theorem pullGate_length (op : DiffHgOp R) (x q : List R) :
    (pullGate C op x q).length = hgInputs op := by
  cases op <;> simp only [pullGate, gate_length, hgOutputs, hgInputs, List.length_cons, List.length_nil]

theorem tangentGate_linear (op : DiffHgOp R) (x dx : List R) (h : homogeneousGate op = true) :
    tangentGate C op x dx = gate C op dx := by
  cases op <;> first | rfl | contradiction

private def portSum (is : List Nat) (f : Nat → R) : R :=
  (is.map f).foldr C.add C.zero

private theorem portSum_congr (is : List Nat) {f g : Nat → R}
    (h : ∀ i ∈ is, f i = g i) : portSum C is f = portSum C is g :=
  congrArg (fun l : List R => l.foldr C.add C.zero) (List.map_congr_left h)

private theorem portSum_zero (is : List Nat) :
    portSum C is (fun _ => C.zero) = C.zero := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change C.add C.zero (portSum C is _) = C.zero
    rw [C.zero_add, ih]

private theorem portSum_add (is : List Nat) (f g : Nat → R) :
    portSum C is (fun i => C.add (f i) (g i)) = C.add (portSum C is f) (portSum C is g) := by
  induction is with
  | nil => exact (C.zero_add _).symm
  | cons i is ih =>
    simp only [portSum, List.map_cons, List.foldr_cons] at ih ⊢
    rw [ih, C.add_four_interchange]

private theorem portSum_swap (is js : List Nat) (f : Nat → Nat → R) :
    portSum C is (fun i => portSum C js (f i)) =
      portSum C js (fun j => portSum C is (fun i => f i j)) := by
  induction is with
  | nil => exact (portSum_zero C js).symm
  | cons i is ih =>
    change C.add (portSum C js (f i)) (portSum C is _) =
      portSum C js (fun j => C.add (f i j) (portSum C is (fun k => f k j)))
    rw [ih, portSum_add]

private theorem mul_portSum (a : R) (is : List Nat) (f : Nat → R) :
    C.mul a (portSum C is f) = portSum C is (fun i => C.mul a (f i)) := by
  induction is with
  | nil => exact C.mul_zero _
  | cons i is ih =>
    simp only [portSum, List.map_cons, List.foldr_cons] at ih ⊢
    rw [C.left_distrib, ih]

/-- Successor indexing for tabulation. The bound is explicit so the argument
uses ordinary array access and structural induction on the list spine. -/
private theorem readSucc (a : R) (xs : List R) (i : Nat) (hi : i < xs.length) :
    (a :: xs).toArray.getD (i+1) C.zero = xs.toArray.getD i C.zero := by
  have hl : i + 1 < (a :: xs).toArray.size := by
    rw [List.size_toArray, List.length_cons]
    exact Nat.succ_lt_succ hi
  have hr : i < xs.toArray.size := by rw [List.size_toArray]; exact hi
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hl, Option.getD_some,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hr, Option.getD_some,
    List.getElem_toArray, List.getElem_toArray, List.getElem_cons_succ]

private theorem readTab (f : Nat → R) {i n : Nat} (h : i < n) :
    ((List.range n).map f).toArray.getD i C.zero = f i := by
  induction n generalizing i f with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    cases i with
    | zero => rfl
    | succ i =>
      have hi := Nat.lt_of_succ_lt_succ h
      rw [readSucc _ _ _ _ (by rw [List.length_map, List.length_range]; exact hi)]
      exact ih (f ∘ Nat.succ) hi

private theorem tabRead (xs : List R) :
    (List.range xs.length).map (fun i => xs.toArray.getD i C.zero) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg (List.cons a) (Eq.trans ?_ ih)
    exact List.map_congr_left fun i hi => readSucc C a xs i (List.mem_range.mp hi)

private theorem hgDot_range (x y : List R) (n : Nat) (hx : x.length = n) (hy : y.length = n) :
    hgDot C x y = portSum C (List.range n)
      (fun i => C.mul (x.toArray.getD i C.zero) (y.toArray.getD i C.zero)) := by
  have tx := tabRead C x
  have ty := tabRead C y
  rw [hx] at tx
  rw [hy] at ty
  unfold hgDot portSum
  conv => lhs; rw [← tx, ← ty, List.zipWith_map, List.zipWith_self]

private theorem foldl_add_eq (l : List R) (a : R) :
    l.foldl C.add a = C.add a (l.foldr C.add C.zero) := by
  induction l generalizing a with
  | nil => exact (C.add_zero _).symm
  | cons b l ih => rw [List.foldl_cons, List.foldr_cons, ih, C.add_assoc]

theorem hgDot_eq_foldl (q x : Array R) (h : q.size = x.size) :
    hgDot C q.toList x.toList =
      (List.range x.size).foldl
        (fun acc i => C.add acc (C.mul (q.getD i C.zero) (x.getD i C.zero))) C.zero := by
  rw [hgDot_range C _ _ x.size (by simpa using h) (by simp), portSum,
    Array.toArray_toList, Array.toArray_toList]
  let f := fun i => C.mul (q.getD i C.zero) (x.getD i C.zero)
  have hh := foldl_add_eq C ((List.range x.size).map f) C.zero
  rw [List.foldl_map, C.zero_add] at hh
  exact hh.symm

theorem transposeWeights_getD (rows cols : Nat) (w : Array R) {i j : Nat}
    (hi : i < rows) (hj : j < cols) :
    (transposeWeights C rows cols w).getD (j * rows + i) C.zero =
      w.getD (i * cols + j) C.zero := by
  have h : j * rows + i < cols * rows := by
    apply Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi (j * rows))
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hj
  rw [transposeWeights, readTab C _ h, Nat.mul_add_mod_of_lt hi, Nat.add_comm (j * rows) i,
    Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt hi), Nat.div_eq_of_lt hi, Nat.zero_add]

private theorem hgMatVec_getD (r c : Nat) (w : Array R) (x : List R) {i : Nat} (hi : i < r) :
    (hgMatVec C r c w x).toArray.getD i C.zero =
      portSum C (List.range c) (fun j =>
        C.mul (w.getD (i * c + j) C.zero) (x.toArray.getD j C.zero)) := by
  unfold hgMatVec
  exact readTab C _ hi

theorem hgMatVec_duality (r c : Nat) (w : Array R) (dx q : List R)
    (hdx : dx.length = c) (hq : q.length = r) :
    hgDot C q (hgMatVec C r c w dx) =
      hgDot C (hgMatVec C c r (transposeWeights C r c w) q) dx := by
  rw [hgDot_range C _ _ r hq (by simp only [hgMatVec, List.length_map, List.length_range]),
      hgDot_range C _ _ c (by simp only [hgMatVec, List.length_map, List.length_range]) hdx]
  let term := fun i j => C.mul (q.toArray.getD i C.zero)
      (C.mul (w.getD (i * c + j) C.zero) (dx.toArray.getD j C.zero))
  refine Eq.trans (b := portSum C (List.range r) (fun i => portSum C (List.range c) (term i))) ?_ ?_
  · apply portSum_congr
    intro i hi
    rw [hgMatVec_getD C _ _ _ _ (List.mem_range.mp hi), mul_portSum]
  rw [portSum_swap C _ _ term]
  apply portSum_congr
  intro j hj
  rw [hgMatVec_getD C _ _ _ _ (List.mem_range.mp hj), C.mul_comm, mul_portSum]
  apply portSum_congr
  intro i hi
  unfold term
  rw [transposeWeights_getD C _ _ _ (List.mem_range.mp hi) (List.mem_range.mp hj),
    ← C.mul_assoc, C.mul_comm (q.toArray.getD i C.zero), C.mul_comm _ (dx.toArray.getD j C.zero)]

private theorem two_ports {xs : List R} (h : xs.length = 2) : ∃ a b, xs = [a, b] := by
  cases xs with
  | nil => contradiction
  | cons a xs =>
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (Nat.succ.inj h)
    exact ⟨a, b, rfl⟩

theorem hgDot_copy (q : List R) (d : R) :
    hgDot C q (List.replicate q.length d) = C.mul (q.foldr C.add C.zero) d := by
  induction q with
  | nil => exact (C.zero_mul _).symm
  | cons a q ih =>
    change C.add (C.mul a d) (hgDot C q (List.replicate q.length d)) = _
    rw [List.foldr_cons, C.right_distrib, ih]

/-- One gate preserves the pairing of the incoming cotangent with the forward tangent.
Explicit copy consumes one tangent and sums arbitrarily many demands, including zero. -/
theorem gate_duality (op : DiffHgOp R) (x dx q : List R)
    (hx : x.length = hgInputs op) (hdx : dx.length = hgInputs op) (hq : q.length = hgOutputs op) :
    hgDot C q (tangentGate C op x dx) = hgDot C (pullGate C op x q) dx := by
  cases op with
  | const c =>
    obtain ⟨g, rfl⟩ := List.length_eq_one_iff.mp hq
    change C.add (C.mul g C.zero) C.zero = C.zero
    rw [C.mul_zero, C.add_zero]
  | copy k =>
    obtain ⟨d, rfl⟩ := List.length_eq_one_iff.mp hdx
    change q.length = k at hq
    change hgDot C q (List.replicate k d) = C.add (C.mul (q.foldr C.add C.zero) d) C.zero
    rw [← hq, hgDot_copy, C.add_zero]
  | add =>
    obtain ⟨a, b, rfl⟩ := two_ports hdx
    obtain ⟨g, rfl⟩ := List.length_eq_one_iff.mp hq
    change C.add (C.mul g (C.add a b)) C.zero =
      C.add (C.mul g a) (C.add (C.mul g b) C.zero)
    rw [C.left_distrib, C.add_assoc]
  | scale c =>
    obtain ⟨d, rfl⟩ := List.length_eq_one_iff.mp hdx
    obtain ⟨g, rfl⟩ := List.length_eq_one_iff.mp hq
    change C.add (C.mul g (C.mul c d)) C.zero = C.add (C.mul (C.mul c g) d) C.zero
    rw [← C.mul_assoc, C.mul_comm g c]
  | mul =>
    obtain ⟨a, b, rfl⟩ := two_ports hx
    obtain ⟨u, v, rfl⟩ := two_ports hdx
    obtain ⟨g, rfl⟩ := List.length_eq_one_iff.mp hq
    change C.add (C.mul g (C.add (C.mul u b) (C.mul a v))) C.zero =
      C.add (C.mul (C.mul b g) u) (C.add (C.mul (C.mul a g) v) C.zero)
    rw [C.left_distrib, C.add_assoc, C.mul_comm u b, ← C.mul_assoc, ← C.mul_assoc g,
      C.mul_comm g b, C.mul_comm g a]
  | matVec r c w => exact hgMatVec_duality C r c w dx q hdx hq

end Aurora.Exec.OpenHypergraph

end
