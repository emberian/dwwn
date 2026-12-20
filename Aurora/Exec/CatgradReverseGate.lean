module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Exec.CatgradGate
public import Aurora.Proof.MBP

set_option autoImplicit false

public section

namespace Aurora.Exec.OpenHypergraph

open Aurora.Prelude

/-! # Reverse wiring of individual open hypergraph operations

Each decoded CSR row carries its ordered sources and targets. On the reverse leg
the original wire numbers carry cotangents. For a graph with `n` wires, the
second block of `n` numbers holds residual inputs. Two more blocks provide
private scratch indexed by the original gate's targets. Thus the reverse rows
can be generated independently, before scheduling either leg.
-/

abbrev HgEdge (R : Type) := DiffHgOp R × List Nat × List Nat

variable {R : Type} (C : CommRingModel R)

@[expose] def satisfied (v : Nat → R) (e : HgEdge R) : Prop :=
  e.2.2.map v = gate C e.1 (e.2.1.map v)

/-- A signed product with distinct operands, as used in the integer pullback. -/
theorem satisfied_mul_witness :
    satisfied Aurora.Proof.MBP.intRingModel (fun | 0 => -3 | 1 => 5 | _ => -15)
      (.mul, [0, 1], [2]) := rfl

@[expose] def resId (n w : Nat) := n + w

/-- A subtree is represented by its leftmost original target and current sum wire.
Pairing consumes the right subtree's key for scratch, retaining the left key for
the next round. An odd tail passes through unchanged. -/
@[expose] def pairDemands (R : Type) (n : Nat) :
    List (Nat × Nat) → List (HgEdge R) × List (Nat × Nat)
  | [] => ([], [])
  | [x] => ([], [x])
  | x :: y :: xs =>
    let h := pairDemands R n xs
    let w := 2 * n + y.1
    ((.add, [x.2, y.2], [w]) :: h.1, (x.1, w) :: h.2)

private theorem pairDemands_le (R : Type) (n : Nat) :
    ∀ xs, (pairDemands R n xs).2.length ≤ xs.length
  | [] => Nat.le_refl 0
  | [_] => Nat.le_refl 1
  | _ :: _ :: xs => Nat.succ_le_succ (Nat.le.step (pairDemands_le R n xs))

private theorem pairDemands_lt (R : Type) (n : Nat) (x y : Nat × Nat) (xs : List (Nat × Nat)) :
    (pairDemands R n (x :: y :: xs)).2.length < (x :: y :: xs).length :=
  Nat.succ_lt_succ (Nat.lt_succ_of_le (pairDemands_le R n xs))

/-- Sum a copy spider's demands with linear work and logarithmic depth.
The final node writes directly to `dst`. Empty fan-out returns zero. -/
@[expose] def sumDemands (n dst : Nat) : List (Nat × Nat) → List (HgEdge R)
  | [] => [(.const C.zero, [], [dst])]
  | [x] => [(.copy 1, [x.2], [dst])]
  | [x, y] => [(.add, [x.2, y.2], [dst])]
  | x :: y :: z :: xs =>
    let h := pairDemands R n (x :: y :: z :: xs)
    h.1 ++ sumDemands n dst h.2
termination_by xs => xs.length
decreasing_by exact pairDemands_lt R n x y (z :: xs)

/-- Emit the reverse CSR rows. Multiplication splits the demand before
multiplying each copy by the opposite primal residual. A constant consumes
its cotangent without returning a value. -/
@[expose] def reverseGate (n : Nat) (e : HgEdge R) : List (HgEdge R) :=
  let s := e.2.1
  let t := e.2.2
  match e.1 with
  | .const _ => [(.copy 0, t, [])]
  | .copy _ => sumDemands C n (s.headD 0) (t.map fun w => (w, w))
  | .add => [(.copy 2, t, s)]
  | .scale c => [(.scale c, t, s)]
  | .matVec r c w => [(.matVec c r (transposeWeights C r c w), t, s)]
  | .mul =>
    let x := s.headD 0
    let y := s.tail.headD 0
    let g := t.headD 0
    let gx := 2 * n + g
    let gy := 3 * n + g
    [(.copy 2, [g], [gx, gy]), (.mul, [resId n y, gx], [x]), (.mul, [resId n x, gy], [y])]

private def demands (u : Nat → R) (xs : List (Nat × Nat)) : R :=
  (xs.map fun p => u p.2).foldr C.add C.zero

private theorem add_satisfied (u : Nat → R) (x y z : Nat)
    (h : satisfied C u (.add, [x, y], [z])) : u z = C.add (u x) (u y) :=
  (List.cons.inj h).1

private theorem pairDemands_sound (n : Nat) (u : Nat → R) :
    ∀ xs, (∀ e ∈ (pairDemands R n xs).1, satisfied C u e) →
      demands C u (pairDemands R n xs).2 = demands C u xs
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: xs, hs => by
    have h := add_satisfied C u x.2 y.2 (2 * n + y.1) (hs _ List.mem_cons_self)
    have ih := pairDemands_sound n u xs (fun a ha => hs a (List.mem_cons_of_mem _ ha))
    change C.add (u (2 * n + y.1)) (demands C u (pairDemands R n xs).2) =
      C.add (u x.2) (C.add (u y.2) (demands C u xs))
    rw [h, ih, C.add_assoc]

private theorem sumDemands_sound (n dst : Nat) (u : Nat → R) :
    ∀ xs, (∀ e ∈ sumDemands C n dst xs, satisfied C u e) → u dst = demands C u xs
  | [], hs => by
    rw [sumDemands] at hs
    exact (List.cons.inj (hs _ List.mem_cons_self)).1
  | [x], hs => by
    rw [sumDemands] at hs
    change u dst = C.add (u x.2) C.zero
    rw [C.add_zero]
    exact (List.cons.inj (hs _ List.mem_cons_self)).1
  | [x, y], hs => by
    rw [sumDemands] at hs
    change u dst = C.add (u x.2) (C.add (u y.2) C.zero)
    rw [C.add_zero]
    exact add_satisfied C u _ _ _ (hs _ List.mem_cons_self)
  | x :: y :: z :: xs, hs => by
    rw [sumDemands] at hs
    let h := pairDemands R n (x :: y :: z :: xs)
    exact (sumDemands_sound n dst u h.2 (fun a ha => hs a (List.mem_append_right _ ha))).trans
      (pairDemands_sound C n u _ (fun a ha => hs a (List.mem_append_left _ ha)))
termination_by xs => xs.length
decreasing_by exact pairDemands_lt R n x y (z :: xs)

/-- Reading the cotangents of the original source wires in a solution of
the emitted rows gives exactly the algebraic pullback. Only a product needs
the correspondence between primal values and residual ports. -/
theorem reverseGate_sound (n : Nat) (e : HgEdge R) (v u : Nat → R)
    (hs : e.2.1.length = hgInputs e.1) (ht : e.2.2.length = hgOutputs e.1)
    (hr : e.1 = .mul → ∀ w ∈ e.2.1, u (resId n w) = v w)
    (he : ∀ a ∈ reverseGate C n e, satisfied C u a) :
    e.2.1.map u = pullGate C e.1 (e.2.1.map v) (e.2.2.map u) := by
  rcases e with ⟨op, s, t⟩
  cases op with
  | const c =>
    have hz : s = [] := List.length_eq_zero_iff.mp hs
    subst s
    rfl
  | copy k =>
    obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp (show s.length = 1 from hs)
    have h := sumDemands_sound C n w u (t.map fun i => (i,i)) he
    change [u w] = [(t.map u).foldr C.add C.zero]
    rw [h]
    simp only [demands, List.map_map, Function.comp_def]
  | add | scale _ | matVec _ _ _ => exact he _ List.mem_cons_self
  | mul =>
    obtain ⟨g, rfl⟩ := List.length_eq_one_iff.mp (show t.length = 1 from ht)
    cases s with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp
        (Nat.succ.inj (show xs.length + 1 = 2 from hs))
      have hx := hr rfl x List.mem_cons_self
      have hy := hr rfl y (List.mem_cons_of_mem _ List.mem_cons_self)
      have hc : [u (2*n+g), u (3*n+g)] = [u g, u g] := he _ List.mem_cons_self
      have h₁ : [u x] = [C.mul (u (resId n y)) (u (2*n+g))] :=
        he _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have h₂ : [u y] = [C.mul (u (resId n x)) (u (3*n+g))] :=
        he _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      change [u x, u y] = [C.mul (v y) (u g), C.mul (v x) (u g)]
      rw [(List.cons.inj h₁).1, (List.cons.inj h₂).1, (List.cons.inj hc).1,
        (List.cons.inj (List.cons.inj hc).2).1, hx, hy]

end Aurora.Exec.OpenHypergraph

end
