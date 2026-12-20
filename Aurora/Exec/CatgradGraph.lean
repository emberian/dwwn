module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.CatgradGate
public import Aurora.Exec.OpenHypergraphCsr

set_option autoImplicit false

public section

namespace Aurora.Exec.OpenHypergraph

open Aurora.Prelude

/-! # CSR gate traversal and cancellation of internal wires

A gate sees its two ordered port lists. Compilation maps whole rows and re-packs
them in CSR order. For the global adjoint law we count the contribution from
each port. Internal wires occur on both sides and cancel. A wire with no reader
has an explicit zero source in the adjoint. -/

variable {R : Type}

abbrev DiffGraph (R : Type) := CsrOpenHypergraph Unit (DiffHgOp R)

@[expose] def splitPorts : List Nat → List Nat → List (List Nat)
  | [], _ => []
  | k :: ks, vs => vs.take k :: splitPorts ks (vs.drop k)

@[expose] def portRows (ic : IndexedCoproduct) : List (List Nat) :=
  splitPorts ic.lengths.toList ic.values.table.toList

@[expose] def hgEdges (g : DiffGraph R) : List (DiffHgOp R × List Nat × List Nat) :=
  g.x.toList.zip ((portRows g.hs).zip (portRows g.ht))

@[expose] def packRows (n : Nat) (rows : List (List Nat)) : IndexedCoproduct :=
  ⟨(rows.map List.length).toArray, ⟨rows.flatten.toArray, n⟩⟩

@[expose] def packHg (n : Nat) (s t : List Nat)
    (es : List (DiffHgOp R × List Nat × List Nat)) : DiffGraph R :=
  ⟨⟨s.toArray, n⟩, ⟨t.toArray, n⟩, Array.replicate n (), (es.map Prod.fst).toArray,
    packRows n (es.map fun e => e.2.1), packRows n (es.map fun e => e.2.2)⟩

private theorem splitPorts_pack (rows : List (List Nat)) :
    splitPorts (rows.map List.length) rows.flatten = rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.flatten_cons, splitPorts, List.take_left, List.drop_left, ih]

theorem portRows_pack (n : Nat) (rows : List (List Nat)) :
    portRows (packRows n rows) = rows := by
  simp only [portRows, packRows, List.toList_toArray, splitPorts_pack]

theorem hgEdges_pack (n : Nat) (s t : List Nat)
    (es : List (DiffHgOp R × List Nat × List Nat)) :
    hgEdges (packHg n s t es) = es := by
  simp only [hgEdges, packHg, portRows_pack, List.toList_toArray]
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.zip_cons_cons, ih]
    <;> rfl

theorem hgEdge_mem (g : DiffGraph R) (e) (he : e ∈ hgEdges g) : e.1 ∈ g.x.toList :=
  (List.of_mem_zip he).1

@[expose] def validPayload : DiffHgOp R → Bool
  | .matVec r c w => w.size == r * c
  | .const _ | .copy _ | .add | .mul | .scale _ => true

/-- Reject malformed matrix payloads as well as mismatched source and target arities. -/
@[expose] def gateShaped (e : DiffHgOp R × List Nat × List Nat) : Bool :=
  (e.2.1.length == hgInputs e.1 && e.2.2.length == hgOutputs e.1) && validPayload e.1

theorem gateShaped_sizes (e : DiffHgOp R × List Nat × List Nat) (h : gateShaped e = true) :
    e.2.1.length = hgInputs e.1 ∧ e.2.2.length = hgOutputs e.1 := by
  simpa only [Bool.and_eq_true, beq_iff_eq] using (Bool.and_eq_true_iff.mp h).1

@[expose] def writers (g : DiffGraph R) :=
  g.s.table.toList ++ (hgEdges g).flatMap (fun e => e.2.2)

@[expose] def readers (g : DiffGraph R) :=
  g.t.table.toList ++ (hgEdges g).flatMap (fun e => e.2.1)

/-- Collect implicit drops with one bitmap pass over the port lists. -/
@[expose] def droppedWires (g : DiffGraph R) : List Nat :=
  let seen := (readers g).foldl (fun a i => a.setIfInBounds i true) (Array.replicate g.w.size false)
  (writers g).filter fun i => !seen.getD i false

/-- Multiset equality is a certificate for cancellation independently of the scheduler. -/
@[expose] def portBalance (g : DiffGraph R) : Bool :=
  wirePerm g.w.size (writers g) (readers g ++ droppedWires g)

theorem portBalance_perm (g : DiffGraph R) (hb : portBalance g = true) :
    (writers g).Perm (readers g ++ droppedWires g) :=
  wirePerm_sound _ _ _ hb

variable (C : CommRingModel R) (u d : Nat → R)

@[expose] def portPair (ws : List Nat) : R :=
  hgDot C (ws.map u) (ws.map d)

private theorem portPair_cons (i : Nat) (ws : List Nat) :
    portPair C u d (i :: ws) = C.add (C.mul (u i) (d i)) (portPair C u d ws) := rfl

private theorem portPair_append (as bs : List Nat) :
    portPair C u d (as ++ bs) = C.add (portPair C u d as) (portPair C u d bs) := by
  induction as with
  | nil => exact (C.zero_add _).symm
  | cons i is ih =>
    rw [List.cons_append, portPair_cons, portPair_cons, ih, C.add_assoc]

private theorem portPair_perm (as bs : List Nat) (h : as.Perm bs) :
    portPair C u d as = portPair C u d bs := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [portPair_cons, portPair_cons, ih]
  | swap x y l =>
    rw [portPair_cons, portPair_cons, portPair_cons, portPair_cons,
      ← C.add_assoc, C.add_comm (C.mul (u y) (d y)), C.add_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem portPair_zero (ws : List Nat) (h : ∀ w ∈ ws, u w = C.zero) :
    portPair C u d ws = C.zero := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [portPair_cons, h _ List.mem_cons_self, C.zero_mul, C.zero_add]
    exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha))

private theorem sum_edges (es : List (DiffHgOp R × List Nat × List Nat))
    (he : ∀ e ∈ es, portPair C u d e.2.2 = portPair C u d e.2.1) :
    portPair C u d (es.flatMap fun e => e.2.2) =
      portPair C u d (es.flatMap fun e => e.2.1) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.flatMap_cons, List.flatMap_cons, portPair_append, portPair_append,
      he _ List.mem_cons_self, ih (fun a ha => he a (List.mem_cons_of_mem _ ha))]

/-- The local adjoint equalities imply the boundary pairing, even when
the order of CSR rows has no relation to the order of execution. -/
theorem boundary_pairing (g : DiffGraph R) (hb : portBalance g = true)
    (hd : ∀ w ∈ droppedWires g, u w = C.zero)
    (he : ∀ e ∈ hgEdges g, portPair C u d e.2.2 = portPair C u d e.2.1) :
    portPair C u d g.t.table.toList = portPair C u d g.s.table.toList := by
  have h := portPair_perm C u d _ _ (portBalance_perm g hb)
  rw [writers, readers, portPair_append, portPair_append, portPair_zero C u d _ hd,
    C.add_zero, portPair_append, sum_edges C u d _ he] at h
  have cancel (a b c : R) (e : C.add a c = C.add b c) : b = a := by
    have hc := congrArg (fun y => C.add y (C.neg c)) e
    simp only [C.add_assoc, C.add_right_neg, C.add_zero] at hc
    exact hc.symm
  exact cancel _ _ _ h

end Aurora.Exec.OpenHypergraph

end
