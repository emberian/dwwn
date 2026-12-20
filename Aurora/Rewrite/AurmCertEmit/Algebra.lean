module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Core.JudgeSpec
public import Aurora.Exec.CatgradGate
import all Aurora.Exec.CatgradGate
public import Aurora.Target.TwoStratumReceiver

/-!
# Algebraic meanings of AURM endpoints

The v2 conversion kernel proves word identities. This interpretation also checks the
meaning of the *same* two ABTs in the selected ring. Arbitrary polynomial identities
modulo 2^64 do not transfer to other rings. We generate only schemas with their own
carrier-generic soundness proof, including the actual row-major hypergraph pullback.
-/

public section

namespace Aurora.Rewrite.AurmCertEmit

open Aurora.Core Aurora.Core.Syntax Aurora.Core.ABT Aurora.Core.Judge
open Aurora.Prelude Aurora.Exec.OpenHypergraph

/-- The low ternary digit of a variable identifies its public regime. Literals
carry the full unsigned representative, including every binary basis bit. -/
structure ScalarCodec (R : Type) where
  ring : CommRingModel R
  tag : Fin 3
  encode : R → UInt64
  decode : UInt64 → R
  roundtrip : ∀ x, decode (encode x) = x

namespace ScalarCodec

@[expose] def gf2_64 : ScalarCodec GF2_64 :=
  ⟨GF2_64.ringModel, 0, fun x => UInt64.ofBitVec x.val, fun x => ⟨x.toBitVec⟩, fun _ => rfl⟩

@[expose] def fp61 : ScalarCodec Fp61 :=
  ⟨Fp61.ringModel, 1, fun x => UInt64.ofNat x.val, fun x => Fp61.ofNat x.toNat, by
    rintro ⟨x, hx⟩
    have h : (UInt64.ofNat x).toNat = x :=
      UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hx (by decide))
    simp only [h, Fp61.ofNat, ModRing.ofNat, Nat.mod_eq_of_lt hx]⟩

@[expose] def prim64 : ScalarCodec UInt64 :=
  ⟨Aurora.Target.Receiver.u64RingModel, 2, id, id, fun _ => rfl⟩

variable {R : Type} (s : ScalarCodec R)

@[expose] def slot (i : Nat) : Nat := 3 * i + s.tag.val

/-- Interpret each operator on its evaluated spine. Keeping the operator
case independent of the dependent index allows ordinary equation lemmas
for the structural traversal. -/
@[expose] def readOp : KernelOp → List (Option R) → Option R
  | .Prim64 (.lit w), [] => some (s.decode w)
  | .Prim64 (.bin .add), [a, b] => do return s.ring.add (← a) (← b)
  | .Prim64 (.bin .mul), [a, b] => do return s.ring.mul (← a) (← b)
  | _, _ => none

mutual
  /-- Reject unsupported syntax and variables tagged for a different regime. -/
  @[expose] def readRing (ρ : Nat → R) : ABT → Option R
    | .bvar i => if i % 3 = s.tag.val then some (ρ (i / 3)) else none
    | .node op kids => s.readOp op (readOperands ρ kids)

  @[expose] def readOperands (ρ : Nat → R) : {ks : List Nat} → ScopedKids ks → List (Option R)
    | _, .nil => []
    | _, .cons _ a rest => readRing ρ a :: readOperands ρ rest
end

@[expose] def lit (x : R) : ABT := mkPrimLit (s.encode x)
@[expose] def input (i : Nat) : ABT := .bvar (s.slot i)

private theorem read_input (ρ : Nat → R) (i : Nat) :
    s.readRing ρ (s.input i) = some (ρ i) := by
  have hi := s.tag.isLt
  have tag : (3 * i + s.tag.val) % 3 = s.tag.val := by omega
  have idx : (3 * i + s.tag.val) / 3 = i := by omega
  change (if (3 * i + s.tag.val) % 3 = s.tag.val then
    some (ρ ((3 * i + s.tag.val) / 3)) else none) = _
  rw [ite_eq_left tag, idx]

private theorem read_lit (ρ : Nat → R) (x : R) :
    s.readRing ρ (s.lit x) = some x := by
  exact congrArg some (s.roundtrip x)

private theorem read_mul {ρ : Nat → R} {a b : ABT} {x y : R}
    (ha : s.readRing ρ a = some x) (hb : s.readRing ρ b = some y) :
    s.readRing ρ (mkPrimBin .mul a b) = some (s.ring.mul x y) := by
  change (do return s.ring.mul (← s.readRing ρ a) (← s.readRing ρ b)) = (some _ : Option R)
  rw [ha, hb]
  rfl

private theorem read_add {ρ : Nat → R} {a b : ABT} {x y : R}
    (ha : s.readRing ρ a = some x) (hb : s.readRing ρ b = some y) :
    s.readRing ρ (mkPrimBin .add a b) = some (s.ring.add x y) := by
  change (do return s.ring.add (← s.readRing ρ a) (← s.readRing ρ b)) = (some _ : Option R)
  rw [ha, hb]
  rfl

/-- Factor a common coefficient from two independently addressed inputs. -/
@[expose] def factor (c : R) (i j : Nat) : ABT × ABT :=
  let mul := mkPrimBin .mul (s.lit c)
  let x := s.input i
  let y := s.input j
  (mkPrimBin .add (mul x) (mul y), mul (mkPrimBin .add x y))

theorem factor_sound (c : R) (i j : Nat) (ρ : Nat → R) :
    let value := s.ring.mul c (s.ring.add (ρ i) (ρ j))
    s.readRing ρ (s.factor c i j).1 = some value ∧
    s.readRing ρ (s.factor c i j).2 = some value := by
  have hc := s.read_lit ρ c
  have hi := s.read_input ρ i
  have hj := s.read_input ρ j
  intro value
  constructor
  · unfold value
    rw [s.ring.left_distrib]
    exact s.read_add (s.read_mul hc hi) (s.read_mul hc hj)
  · exact s.read_mul hc (s.read_add hi hj)

@[expose] def sum (is : List Nat) (f : Nat → ABT) : ABT :=
  (is.map f).foldr (mkPrimBin .add) (s.lit s.ring.zero)

private theorem read_sum (ρ : Nat → R) (is : List Nat) {f : Nat → ABT} {g : Nat → R}
    (h : ∀ i ∈ is, s.readRing ρ (f i) = some (g i)) :
    s.readRing ρ (s.sum is f) = some (portSum s.ring is g) := by
  induction is with
  | nil => exact s.read_lit ρ _
  | cons i is ih =>
    exact s.read_add (h i List.mem_cons_self)
      (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

/-- Generate one complete row. The matrix in the reverse pass is the
same transposed payload used by the executable hypergraph gate. -/
@[expose] def row (cols : Nat) (w : Array R) (i base : Nat) : ABT :=
  s.sum (List.range cols) fun j =>
    mkPrimBin .mul (s.lit (w.getD (i * cols + j) s.ring.zero)) (s.input (base + j))

@[expose] def pairings (rows cols : Nat) (w : Array R) : ABT × ABT :=
  let wt := transposeWeights s.ring rows cols w
  (s.sum (List.range rows) fun i =>
    mkPrimBin .mul (s.input (cols + i)) (s.row cols w i 0),
   s.sum (List.range cols) fun j =>
    mkPrimBin .mul (s.row rows wt j cols) (s.input (0 + j)))

/-- Tabulate the tangent followed by the cotangent from the open environment. -/
@[expose] def ports (ρ : Nat → R) (base n : Nat) : List R :=
  (List.range n).map fun i => ρ (base + i)

private theorem read_port (ρ : Nat → R) (base n j : Nat) (hj : j ∈ List.range n) :
    (ports ρ base n).toArray.getD j s.ring.zero = ρ (base + j) := by
  have h : j < (ports ρ base n).toArray.size := by
    rw [List.size_toArray, ports, List.length_map, List.length_range]
    exact List.mem_range.mp hj
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h, Option.getD_some,
    List.getElem_toArray]
  simp only [ports, List.getElem_map, List.getElem_range]

private theorem read_row (ρ : Nat → R) (rows cols : Nat) (w : Array R)
    (i base : Nat) (hi : i < rows) :
    s.readRing ρ (s.row cols w i base) = some
      ((hgMatVec s.ring rows cols w (ports ρ base cols)).toArray.getD i s.ring.zero) := by
  rw [hgMatVec_getD s.ring _ _ _ _ hi]
  apply s.read_sum
  intro j hj
  rw [s.read_port ρ base cols j hj]
  exact s.read_mul (s.read_lit _ _) (s.read_input _ _)

/-- Both decoded endpoints denote the same pairing for every assignment.
The proof computes the reverse value by the actual OpenHypergraph pullback. -/
theorem pairings_sound (rows cols : Nat) (w : Array R) (ρ : Nat → R) :
    let dx := ports ρ 0 cols
    let q := ports ρ cols rows
    let op := DiffHgOp.matVec rows cols w
    let fwd := hgDot s.ring q (gate s.ring op dx)
    let rev := hgDot s.ring (pullGate s.ring op [] q) dx
    s.readRing ρ (s.pairings rows cols w).1 = some fwd ∧
    s.readRing ρ (s.pairings rows cols w).2 = some rev ∧ fwd = rev := by
  intro dx q op fwd rev
  have hd : dx.length = cols := by simp only [dx, ports, List.length_map, List.length_range]
  have hq : q.length = rows := by simp only [q, ports, List.length_map, List.length_range]
  refine ⟨?_, ?_, hgMatVec_duality s.ring rows cols w dx q hd hq⟩
  · unfold fwd
    rw [hgDot_range s.ring _ _ rows hq (gate_length s.ring op dx)]
    apply s.read_sum
    intro i hi
    rw [s.read_port ρ cols rows i hi]
    exact s.read_mul (s.read_input _ _) (s.read_row ρ rows cols w i 0 (List.mem_range.mp hi))
  · unfold rev
    let wt := transposeWeights s.ring rows cols w
    have hr : (pullGate s.ring op [] q).length = cols :=
      gate_length s.ring (.matVec cols rows wt) q
    rw [hgDot_range s.ring _ _ cols hr hd]
    apply s.read_sum
    intro j hj
    rw [s.read_port ρ 0 cols j hj]
    exact s.read_mul (s.read_row ρ cols rows wt j cols (List.mem_range.mp hj)) (s.read_input _ _)

end ScalarCodec
end Aurora.Rewrite.AurmCertEmit
end
