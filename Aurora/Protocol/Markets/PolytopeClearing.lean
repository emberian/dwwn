module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Proof.LatticeBackends.FiniteSums

/-!
# Integral clears and a single collateral account for all the legs

The ledger supplies the book and the amount locked exclusively for its payouts.
The solver supplies fills, a basis of active clearing equations, one feasible
binary outcome, and rational multipliers. Outcomes have their own constraints
`A y ≤ b`. The clearing matrix has one column per order and one row per leg.
Both use arbitrary-precision integers, including signed spread coefficients.
-/

set_option autoImplicit false
@[expose] public section
namespace Aurora.Protocol.Markets

open Aurora.Proof.MBP (intRingModel finSum mul_finSum)
open Aurora.Proof.LatticeBackends (finSum_swap finSum_mul_right)

variable {m r n : Nat}

abbrev polySum (f : Fin n → Int) : Int := finSum intRingModel f

@[simp] theorem polySum_zero (f : Fin 0 → Int) : polySum f = 0 := rfl

@[simp] theorem polySum_succ (f : Fin (n + 1) → Int) :
    polySum f = f 0 + polySum (fun i : Fin n => f i.succ) := rfl

/-- One order can contain a complete set, a signed spread or a general
cover. The fixed cash leg is paid once, independently of the outcome. -/
structure PolytopeBook (m r n : Nat) where
  A : Fin r → Fin m → Int
  b : Fin r → Int
  legs : Fin m → Fin n → Int
  supply : Fin m → Int
  capacity : Fin n → Nat
  offset : Int

structure PolytopeCert (m r n : Nat) where
  fill : Fin n → Nat
  /-- Select supply equations or active bounds on individual orders. -/
  basis : Fin n → Sum (Fin m) (Fin n)
  mult : Fin r → Nat
  scale : Nat
  vertex : Fin m → Int

def polyExposure (p : PolytopeBook m r n) (c : PolytopeCert m r n) (j : Fin m) : Int :=
  polySum fun k => p.legs j k * (c.fill k : Int)

def polyPayout (p : PolytopeBook m r n) (c : PolytopeCert m r n) (y : Fin m → Int) : Int :=
  p.offset + polySum fun j => polyExposure p c j * y j

abbrev ValidPolyOutcome (p : PolytopeBook m r n) (y : Fin m → Int) : Prop :=
  (∀ j, y j = 0 ∨ y j = 1) ∧ (∀ i, polySum (fun j => p.A i j * y j) ≤ p.b i)

/-- In the minor at column j, the k-th column comes from k before j
and from k + 1 thereafter. -/
def polySkip (j : Fin (n + 1)) (k : Fin n) : Fin (n + 1) :=
  if k.val < j.val then k.castSucc else k.succ

/-- Row-zero cofactor expansion, skipping zero entries of sparse rows. -/
def polyDet : {n : Nat} → (Fin n → Fin n → Int) → Int
  | 0, _ => 1
  | n+1, M => polySum fun j : Fin (n+1) =>
    if M 0 j = 0 then 0 else
      (if j.val % 2 = 0 then M 0 j else -M 0 j) *
        polyDet (fun i k : Fin n => M i.succ (polySkip j k))

/-- A bound row is a unit vector. A free fill has no such active equation.
The determinant is computed on rows of this very book. -/
def polyBasis (p : PolytopeBook m r n) (c : PolytopeCert m r n) (i k : Fin n) : Int :=
  match c.basis i with
  | .inl j => p.legs j k
  | .inr l => if k = l then 1 else 0

def polyBasisActive (p : PolytopeBook m r n) (c : PolytopeCert m r n) (i : Fin n) : Bool :=
  match c.basis i with
  | .inl _ => true
  | .inr l => decide (c.fill l = 0 ∨ c.fill l = p.capacity l)

def checkPolytopeBasis (p : PolytopeBook m r n) (c : PolytopeCert m r n) : Bool :=
  decide (∀ k, c.fill k ≤ p.capacity k) &&
  decide (∀ j, polyExposure p c j = p.supply j) &&
  decide (∀ i, polyBasisActive p c i = true) &&
  (let d := polyDet (polyBasis p c)
   decide (d = 1 ∨ d = -1))

/-- The rational dual is mult / scale. Equality of all coefficients
lets the bound cover signed exposures without assuming positive outcomes.
Box constraints, when needed in the dual, are explicit rows of A. -/
def checkPolytopeDual (p : PolytopeBook m r n) (c : PolytopeCert m r n)
    (locked : Nat) : Bool :=
  decide (ValidPolyOutcome p c.vertex) &&
  decide (0 < (c.scale : Int)) &&
  decide (∀ j, polySum (fun i => (c.mult i : Int) * p.A i j) =
    (c.scale : Int) * polyExposure p c j) &&
  decide (polySum (fun i => (c.mult i : Int) * p.b i) + (c.scale : Int) * p.offset ≤
    (c.scale : Int) * (locked : Int))

def checkPolytopeClearingAndEscrow (p : PolytopeBook m r n) (c : PolytopeCert m r n)
    (locked : Nat) : Bool :=
  checkPolytopeBasis p c && checkPolytopeDual p c locked

theorem polytopeClearing_integral (p : PolytopeBook m r n) (c : PolytopeCert m r n)
    (locked : Nat) (ok : checkPolytopeClearingAndEscrow p c locked = true) :
    (∀ k, c.fill k ≤ p.capacity k) ∧
    (∀ j, polySum (fun k => p.legs j k * (c.fill k : Int)) = p.supply j) ∧
    (∀ i, polyBasisActive p c i = true) ∧
    (polyDet (polyBasis p c) = 1 ∨ polyDet (polyBasis p c) = -1) := by
  simp only [checkPolytopeClearingAndEscrow, checkPolytopeBasis,
    Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨caps, clears⟩, active⟩, det⟩, _⟩ := ok
  exact ⟨caps, clears, active, det⟩

theorem polytopeVertex_valid (p : PolytopeBook m r n) (c : PolytopeCert m r n)
    (locked : Nat) (ok : checkPolytopeClearingAndEscrow p c locked = true) :
    ValidPolyOutcome p c.vertex := by
  simp only [checkPolytopeClearingAndEscrow, checkPolytopeDual,
    Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ok.2.1.1.1

theorem polytopeDual_spec (p : PolytopeBook m r n) (c : PolytopeCert m r n)
    (locked : Nat) (ok : checkPolytopeClearingAndEscrow p c locked = true) :
    0 < (c.scale : Int) ∧
    (∀ j, polySum (fun i => (c.mult i : Int) * p.A i j) =
      (c.scale : Int) * polyExposure p c j) ∧
    polySum (fun i => (c.mult i : Int) * p.b i) + (c.scale : Int) * p.offset ≤
      (c.scale : Int) * (locked : Int) := by
  simp only [checkPolytopeClearingAndEscrow, checkPolytopeDual,
    Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨ok.2.1.1.2, ok.2.1.2, ok.2.2⟩

private theorem polySum_mono (f g : Fin n → Int) (h : ∀ i, f i ≤ g i) :
    polySum f ≤ polySum g := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    rw [polySum_succ, polySum_succ]
    exact Int.add_le_add (h 0) (ih _ _ (fun i => h i.succ))

private theorem polySum_scale (d : Int) (f : Fin n → Int) :
    d * polySum f = polySum (fun i => d * f i) :=
  mul_finSum intRingModel d f

/-- The dual prices the actual net exposure of the fills. -/
theorem polytopeEscrow_covers_every_valid_outcome
    (p : PolytopeBook m r n) (c : PolytopeCert m r n) (locked : Nat)
    (ok : checkPolytopeClearingAndEscrow p c locked = true)
    (y : Fin m → Int) (hy : ValidPolyOutcome p y) :
    polyPayout p c y ≤ (locked : Int) := by
  obtain ⟨pos, matchCost, budget⟩ := polytopeDual_spec p c locked ok
  have bound :
      (c.scale : Int) * polySum (fun j => polyExposure p c j * y j) ≤
        polySum (fun i => (c.mult i : Int) * p.b i) := by
    calc
      _ = polySum (fun j => polySum (fun i => (c.mult i : Int) * p.A i j * y j)) := by
        rw [polySum_scale]
        apply congrArg polySum
        funext j
        rw [← Int.mul_assoc, ← matchCost]
        exact finSum_mul_right intRingModel (y j) _
      _ = polySum (fun i => polySum (fun j => (c.mult i : Int) * p.A i j * y j)) :=
        finSum_swap intRingModel (fun j i => (c.mult i : Int) * p.A i j * y j)
      _ ≤ _ := by
        apply polySum_mono
        intro i
        have row := Int.mul_le_mul_of_nonneg_left (hy.2 i) (Int.natCast_nonneg (c.mult i))
        rw [polySum_scale] at row
        simp only [Int.mul_assoc]
        exact row
  apply Int.le_of_mul_le_mul_left _ pos
  rw [polyPayout, Int.mul_add, Int.add_comm]
  exact Int.le_trans (Int.add_le_add bound (Int.le_refl _)) budget

/-- One complete set and one single leg clear. The first constraint
excludes simultaneous winning legs. Each multiplier is 1/2. -/
def polyBookExample : PolytopeBook 2 2 2 where
  A i j := if i.val = 0 ∨ j.val = 0 then 2 else 0
  b _ := 2
  legs j k := if j.val = 0 ∨ k.val = 0 then 1 else 0
  supply j := if j.val = 0 then 2 else 1
  capacity _ := 3
  offset := 2

def polyCertExample : PolytopeCert 2 2 2 where
  fill _ := 1
  basis i := .inl i
  mult _ := 1
  scale := 2
  vertex j := if j.val = 0 then 1 else 0

theorem polytopeExample_accepted :
    checkPolytopeClearingAndEscrow polyBookExample polyCertExample 4 = true := by decide

theorem polytopeExample_tight :
    ValidPolyOutcome polyBookExample polyCertExample.vertex ∧
    polyPayout polyBookExample polyCertExample polyCertExample.vertex = 4 ∧
    checkPolytopeClearingAndEscrow polyBookExample polyCertExample 3 = false ∧
    checkPolytopeClearingAndEscrow polyBookExample { polyCertExample with scale := 0 } 4 = false ∧
    checkPolytopeClearingAndEscrow polyBookExample { polyCertExample with mult := fun _ => 0 } 4 = false := by
  decide

/-- The columns are a spread (1,-1) and a complete set (1,1). -/
def spreadAndSetBook : PolytopeBook 2 2 2 :=
  { polyBookExample with
    legs := fun j k => if j.val = 1 ∧ k.val = 0 then -1 else 1
    supply := fun j => if j.val = 0 then 1 else 0 }

/-- With supply (1,0), twice the supply is cleared by the numerator
(1,1). No integer fill solves the unscaled equations, even with a
different choice of basis, collateral, or dual witness. -/
theorem detTwo_halfIntegral_rejected :
    polyDet (polyBasis spreadAndSetBook polyCertExample) = 2 ∧
    (∀ j, polyExposure spreadAndSetBook polyCertExample j = 2 * spreadAndSetBook.supply j) ∧
    (∀ a b : Int, ¬ (a + b = 1 ∧ -a + b = 0)) ∧
    (∀ (c : PolytopeCert 2 2 2) (locked : Nat),
      checkPolytopeClearingAndEscrow spreadAndSetBook c locked = false) := by
  refine ⟨by decide, by decide, by omega, ?_⟩
  intro c locked
  cases h : checkPolytopeClearingAndEscrow spreadAndSetBook c locked with
  | false => rfl
  | true =>
    have clears := (polytopeClearing_integral spreadAndSetBook c locked h).2.1
    have x := clears 0
    have y := clears 1
    change 1 * (c.fill 0 : Int) + (1 * (c.fill 1 : Int) + 0) = 1 at x
    change -1 * (c.fill 0 : Int) + (1 * (c.fill 1 : Int) + 0) = 0 at y
    simp only [Int.one_mul, Int.neg_one_mul, Int.add_zero] at x y
    omega

/-- Even where doubling the supply happens to make the fills integral
and collateral suffices, that same basis still fails the determinant gate. -/
theorem detTwo_basis_rejected :
    let p := { spreadAndSetBook with supply := fun j => 2 * spreadAndSetBook.supply j }
    let c := { polyCertExample with mult := fun i => if i.val = 0 then 0 else 2 }
    (∀ j, polyExposure p c j = p.supply j) ∧ checkPolytopeDual p c 4 = true ∧
    polyDet (polyBasis p c) = 2 ∧ checkPolytopeClearingAndEscrow p c 4 = false := by
  decide

end Aurora.Protocol.Markets
end
