module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.DreggFi.DreggLend

set_option autoImplicit false

public section

namespace Aurora.Protocol.DreggFiSpine

open Aurora.Prelude
open Aurora.Proof.LatticeBackends
open Aurora.Proof.MBP (headFin tailFin)

/-!
## Scenario margin

Use the worst loss over a nonempty set of attested rows, as in the SPAN
example of Artzner et al., *Coherent Measures of Risk*, §3.1. A row can
also price a basket of scenarios with a common denominator. Worst loss
generally differs from the probability-weighted tail average in Rockafellar
and Uryasev, *Conditional Value-at-Risk for General Loss Distributions*,
Proposition 8. The oracle chooses and signs the rows outside this checker.

Long and short inventories are nonnegative and separately marked. Netting
before applying the haircut would allow equal quantities of the same asset
to evade additive LTV. All coefficients share a unit of account.
-/

structure StressVertex (m : Nat) where
  bid : Fin m → Nat
  ask : Fin m → Nat
  chargeLong : Fin m → Nat
  chargeShort : Fin m → Nat
  allowanceLong : Fin m → Nat
  allowanceShort : Fin m → Nat

structure RiskCone (m S : Nat) where
  vertex : Fin S → StressVertex m

variable {m S : Nat}

@[expose] def coneDot (x p : Fin m → Nat) : Nat :=
  finSumNat fun i => x i * p i

/-- The positive part of one linear excess. For example, charge the value
of a sector above half the portfolio by taking twice the sector weight as
the load and the whole portfolio weight as the allowance, in half units.
Repeating marks with different loads takes the maximum of several pieces. -/
@[expose] def StressVertex.haircut (v : StressVertex m) (long short : Fin m → Nat) : Nat :=
  (coneDot long v.chargeLong + coneDot short v.chargeShort) -
    (coneDot long v.allowanceLong + coneDot short v.allowanceShort)

@[expose] def StressVertex.health (v : StressVertex m) (long short : Fin m → Nat) : Int :=
  (coneDot long v.bid : Int) - ((coneDot short v.ask + v.haircut long short : Nat) : Int)

/-- Each linear piece credits nonnegative collateral value and prices debt
at nonnegative cost. Every debt leg has a positive gross ask. -/
@[expose] def RiskCone.valid (c : RiskCone m S) : Bool :=
  decide (0 < S ∧ S ≤ 32 ∧ ∀ s a,
    let v := c.vertex s
    v.bid a ≤ v.ask a ∧ 0 < v.ask a ∧
      v.chargeLong a ≤ v.bid a ∧ v.allowanceShort a ≤ v.ask a)

@[expose] def coneHealthy (c : RiskCone m S) (long short : Fin m → Nat)
    (threshold : Int) : Bool :=
  c.valid && decide (∀ s, threshold ≤ (c.vertex s).health long short)

/-- Minimal additional cash in the numeraire. Reject malformed frames with
`valid` before using this quantity, including the empty frame. -/
@[expose] def requiredMargin (c : RiskCone m S) (long short : Fin m → Nat) : Nat :=
  finMaxNat fun s =>
    let v := c.vertex s
    coneDot short v.ask + v.haircut long short - coneDot long v.bid

/-- Commit to dimensions, row order, all prices and both sides of each
haircut. The ledger authenticates this digest for a particular oracle slot. -/
@[expose] def coneDigest (H : Compress) (c : RiskCone m S) : Hash256 :=
  let start := H ⟨0x434f4e45,1,0,0⟩ (H (natDigest H m) (natDigest H S))
  (List.finRange S).foldl (fun acc s =>
    let v := c.vertex s
    (List.finRange m).foldl (fun r a =>
      let pair := fun x y => H (natDigest H x) (natDigest H y)
      H r (H (pair (v.bid a) (v.ask a))
        (H (pair (v.chargeLong a) (v.chargeShort a))
           (pair (v.allowanceLong a) (v.allowanceShort a))))) acc) start

theorem coneHealthy_iff {c : RiskCone m S} {long short : Fin m → Nat} {t : Int} :
    coneHealthy c long short t = true ↔
      c.valid = true ∧ ∀ s, t ≤ (c.vertex s).health long short := by
  rw [coneHealthy, Bool.and_eq_true, decide_eq_true_eq]

theorem coneHealthy_margin_iff (c : RiskCone m S) (long short : Fin m → Nat) (cash : Nat) :
    coneHealthy c long short (-(cash : Int)) = true ↔
      c.valid = true ∧ requiredMargin c long short ≤ cash := by
  rw [coneHealthy_iff, requiredMargin, finMaxNat_le_iff]
  constructor
  · intro ⟨ok, h⟩
    exact ⟨ok, fun s => Nat.sub_le_iff_le_add.mpr
      (Int.ofNat_le.mp (Int.le_add_of_neg_le_sub_left (h s)))⟩
  · intro ⟨ok, h⟩
    exact ⟨ok, fun s => Int.neg_le_sub_left_of_le_add
      (Int.ofNat_le.mpr (Nat.sub_le_iff_le_add.mp (h s)))⟩

private theorem chargeLinear (x y : Int) (load limit : Nat) :
    x + ((load - limit : Nat) : Int) ≤ y ↔
      x ≤ y ∧ x + (load : Int) ≤ y + (limit : Int) := by
  constructor
  · intro h
    have bound : (load : Int) ≤ ((load - limit : Nat) : Int) + (limit : Int) :=
      Int.ofNat_le.mpr (Nat.le_add_of_sub_le (Nat.le_refl _))
    refine ⟨Int.le_trans (Int.le_add_of_nonneg_right (Int.natCast_nonneg _)) h, ?_⟩
    apply Int.le_trans (Int.add_le_add_left bound x)
    rw [← Int.add_assoc]
    exact Int.add_le_add_right h _
  · intro ⟨base, stressed⟩
    rcases Nat.le_total load limit with small | large
    · rw [Nat.sub_eq_zero_of_le small, Int.ofNat_zero, Int.add_zero]
      exact base
    · apply Int.le_of_add_le_add_right (b := (limit : Int))
      rw [Int.add_assoc, Int.ofNat_add_ofNat, Nat.sub_add_cancel large]
      exact stressed

/-- Every signed threshold test, including a negative foreclosure trigger,
is exactly two affine inequalities per vertex. No evaluation of a hinge
or selection of a minimizing scenario is needed in a proof circuit. -/
theorem coneHealthy_linear_iff (c : RiskCone m S) (long short : Fin m → Nat) (t : Int) :
    coneHealthy c long short t = true ↔ c.valid = true ∧ ∀ s,
      let v := c.vertex s
      let due := t + (coneDot short v.ask : Int)
      due ≤ (coneDot long v.bid : Int) ∧
      due + ((coneDot long v.chargeLong + coneDot short v.chargeShort : Nat) : Int) ≤
        (coneDot long v.bid : Int) +
          ((coneDot long v.allowanceLong + coneDot short v.allowanceShort : Nat) : Int) := by
  have move (x y : Int) : t ≤ x - y ↔ t + y ≤ x :=
    ⟨Int.add_le_of_le_sub_right, Int.le_sub_right_of_add_le⟩
  rw [coneHealthy_iff]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro s
  rw [StressVertex.health, move, ← Int.ofNat_add_ofNat, ← Int.add_assoc, StressVertex.haircut]
  exact chargeLinear _ _ _ _

/-! ## A finite sublinear margin functional -/

private theorem coneSum_mono : {n : Nat} → (x y : Fin n → Nat) →
    (∀ i, x i ≤ y i) → finSumNat x ≤ finSumNat y
  | 0, _, _, _ => Nat.le_refl _
  | n + 1, x, y, h =>
    Nat.add_le_add (h ⟨0, Nat.zero_lt_succ n⟩)
      (coneSum_mono (tailFin x) (tailFin y)
        (fun j => h ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩))

private theorem coneDot_add : {n : Nat} → (x y p : Fin n → Nat) →
    coneDot (fun i => x i + y i) p = coneDot x p + coneDot y p
  | 0, _, _, _ => rfl
  | n + 1, x, y, p => by
    let first : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
    change (x first + y first) * p first +
        coneDot (fun j => tailFin x j + tailFin y j) (tailFin p) =
      x first * p first + coneDot (tailFin x) (tailFin p) +
        (y first * p first + coneDot (tailFin y) (tailFin p))
    rw [Nat.add_mul, coneDot_add, Nat.add_add_add_comm]

private theorem coneDot_scale (q : Nat) : {n : Nat} → (x p : Fin n → Nat) →
    coneDot (fun i => q * x i) p = q * coneDot x p
  | 0, _, _ => (Nat.mul_zero q).symm
  | n + 1, x, p => by
    let first : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
    change q * x first * p first + coneDot (fun j => q * tailFin x j) (tailFin p) =
      q * (x first * p first + coneDot (tailFin x) (tailFin p))
    rw [Nat.mul_assoc, coneDot_scale, Nat.mul_add]

private theorem coneMax_scale (q : Nat) : {n : Nat} → (f : Fin n → Nat) →
    finMaxNat (fun i => q * f i) = q * finMaxNat f
  | 0, _ => (Nat.mul_zero q).symm
  | _ + 1, f => by
    change max (q * headFin f) (finMaxNat (fun j => q * tailFin f j)) =
      q * max (headFin f) (finMaxNat (tailFin f))
    rw [coneMax_scale, Nat.mul_max_mul_left]

theorem requiredMargin_scale (c : RiskCone m S) (long short : Fin m → Nat) (q : Nat) :
    requiredMargin c (fun i => q * long i) (fun i => q * short i) =
      q * requiredMargin c long short := by
  unfold requiredMargin
  rw [← coneMax_scale]
  apply congrArg finMaxNat
  funext s
  simp only [StressVertex.haircut, coneDot_scale, Nat.mul_sub, Nat.mul_add]

private theorem haircut_add_le (v : StressVertex m) (l₁ d₁ l₂ d₂ : Fin m → Nat) :
    v.haircut (fun i => l₁ i + l₂ i) (fun i => d₁ i + d₂ i) ≤
      v.haircut l₁ d₁ + v.haircut l₂ d₂ := by
  simp only [StressVertex.haircut, coneDot_add]
  rw [Nat.add_add_add_comm, Nat.add_add_add_comm (coneDot l₁ v.allowanceLong),
    Nat.sub_le_iff_le_add, Nat.add_add_add_comm (_ - _) (_ - _)]
  exact Nat.add_le_add (Nat.le_add_of_sub_le (Nat.le_refl _))
    (Nat.le_add_of_sub_le (Nat.le_refl _))

/-- Netting two portfolios in the same frame never increases combined
cash requirements, even when their concentration constraints bind. -/
theorem requiredMargin_subadditive (c : RiskCone m S) (l₁ d₁ l₂ d₂ : Fin m → Nat) :
    requiredMargin c (fun i => l₁ i + l₂ i) (fun i => d₁ i + d₂ i) ≤
      requiredMargin c l₁ d₁ + requiredMargin c l₂ d₂ := by
  unfold requiredMargin
  apply (finMaxNat_le_iff _).mpr
  intro s
  let v := c.vertex s
  have covered (l d : Fin m → Nat) :
      coneDot d v.ask + v.haircut l d ≤ requiredMargin c l d + coneDot l v.bid :=
    Nat.le_add_of_sub_le (le_finMaxNat (fun i =>
      coneDot d (c.vertex i).ask + (c.vertex i).haircut l d - coneDot l (c.vertex i).bid) s)
  dsimp only
  rw [Nat.sub_le_iff_le_add, coneDot_add, coneDot_add, Nat.add_add_add_comm (finMaxNat _)]
  apply Nat.le_trans (Nat.add_le_add_left (haircut_add_le v l₁ d₁ l₂ d₂) _)
  rw [Nat.add_add_add_comm]
  exact Nat.add_le_add (covered l₁ d₁) (covered l₂ d₂)

/-! ## Comparison with the existing additive test -/

/-- The least favorable corner for nonnegative holdings suffices to cover
the full independent haircut box. Columns use the same basis-point scale
as `weightedCollateral` and `totalDebtValue`. -/
@[expose] def coversLtvBox (c : RiskCone m S) (price weights : Fin m → Nat) : Bool :=
  decide (∃ s, ∀ i, (c.vertex s).bid i ≤ price i * weights i ∧
    price i * 10000 ≤ (c.vertex s).ask i)

/-- Including the common worst corner imposes a floor even on hedged
positions. A broad independent box can rule out a small basis bound. -/
theorem requiredMargin_ltv_floor {c : RiskCone m S} {price weights : Fin m → Nat}
    (covered : coversLtvBox c price weights = true) (long short : Fin m → Nat) :
    totalDebtValue short price - weightedCollateral long price weights ≤
      requiredMargin c long short := by
  obtain ⟨s, bounds⟩ := of_decide_eq_true covered
  let v := c.vertex s
  have debt : totalDebtValue short price ≤ coneDot short v.ask := by
    apply coneSum_mono
    intro i
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (bounds i).2
  have assets : coneDot long v.bid ≤ weightedCollateral long price weights := by
    apply coneSum_mono
    intro i
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (bounds i).1
  apply Nat.le_trans _ (le_finMaxNat _ s)
  exact Nat.le_trans
    (Nat.sub_le_sub_right (Nat.le_trans debt (Nat.le_add_right _ (v.haircut long short))) _)
    (Nat.sub_le_sub_left assets _)

@[expose] def basisPosition (a : Fin m) (units : Nat) (i : Fin m) : Nat :=
  if i.val = a.val then units else 0

private theorem coneSum_zero : (n : Nat) → finSumNat (fun _ : Fin n => 0) = 0
  | 0 => rfl
  | n + 1 => (Nat.zero_add _).trans (coneSum_zero n)

theorem coneDot_basis (units : Nat) : {n : Nat} → (a : Fin n) → (p : Fin n → Nat) →
    coneDot (basisPosition a units) p = units * p a
  | 0, a, _ => Fin.elim0 a
  | n + 1, ⟨0, _⟩, p => by
    unfold coneDot basisPosition finSumNat headFin tailFin
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.zero_mul, coneSum_zero, Nat.add_zero]
  | n + 1, ⟨a + 1, ha⟩, p => by
    unfold coneDot basisPosition finSumNat headFin tailFin
    simp only [Nat.zero_ne_add_one, Nat.add_right_cancel_iff, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
    exact coneDot_basis units ⟨a, Nat.lt_of_succ_lt_succ ha⟩ (tailFin p)

/-- `x` units long against `y` short per lot allows rational hedge ratios.
Only adverse spread enters the bound, so an absolute basis cap suffices.
`extra` separately budgets the concentration charge per lot. -/
@[expose] def boundedBasis (c : RiskCone m S) (a b : Fin m) (x y ε extra : Nat) : Bool :=
  decide (∀ s,
    let v := c.vertex s
    y * v.ask b ≤ x * v.bid a + ε ∧
    x * v.chargeLong a + y * v.chargeShort b ≤
      x * v.allowanceLong a + y * v.allowanceShort b + extra)

theorem requiredMargin_basis {c : RiskCone m S} {a b : Fin m} {x y ε extra : Nat}
    (bound : boundedBasis c a b x y ε extra = true) (lots : Nat) :
    requiredMargin c (basisPosition a (lots * x)) (basisPosition b (lots * y)) ≤
      lots * (ε + extra) := by
  have scale (i : Fin m) (u : Nat) :
      basisPosition i (lots * u) = fun j => lots * basisPosition i u j := by
    funext j
    unfold basisPosition
    split
    · rfl
    · exact (Nat.mul_zero _).symm
  rw [scale, scale, requiredMargin_scale]
  apply Nat.mul_le_mul_left
  apply (finMaxNat_le_iff _).mpr
  intro s
  have h := of_decide_eq_true bound s
  simp only [StressVertex.haircut, coneDot_basis]
  rw [Nat.sub_le_iff_le_add', ← Nat.add_assoc]
  exact Nat.add_le_add h.1 (Nat.sub_le_iff_le_add'.mpr h.2)

/-- Two conditional guarantees for the very same checker. Neither requires
the other premise. The second applies to frames admitting small spread
and no residual surcharge on the specified pair. -/
theorem scenarioCone_dominates_additiveLtv_and_frees_hedges (c : RiskCone m S) :
    (∀ price weights long short, coversLtvBox c price weights = true →
      coneHealthy c long short 0 = true →
      totalDebtValue short price ≤ weightedCollateral long price weights) ∧
    (∀ a b x y ε lots, boundedBasis c a b x y ε 0 = true →
      requiredMargin c (basisPosition a (lots * x)) (basisPosition b (lots * y)) ≤ lots * ε) := by
  constructor
  · intro price weights long short covered ok
    have margin := ((coneHealthy_margin_iff c long short 0).mp ok).2
    exact Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero
      (Nat.le_trans (requiredMargin_ltv_floor covered long short) margin))
  · intro a b x y ε lots bound
    exact requiredMargin_basis bound lots

/-- Two correlated collateral assets fall from 80% to 40% of spot in
the second row. A third asset denominates the debt. Four posted units
pass the original 80% test against three borrowed units. -/
@[expose] def jointCrashCone : RiskCone 3 2 :=
  ⟨fun s => ⟨fun i => if s.val = 1 ∧ i.val < 2 then 4000 else 8000,
    fun _ => 10000, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩⟩

theorem scenarioCone_strict_crash :
    let long := fun (i : Fin 3) => if i.val < 2 then 2 else 0
    let short := basisPosition (2 : Fin 3) 3
    coversLtvBox jointCrashCone (fun _ => 1) (fun _ => 8000) = true ∧
    liquidationEligible long short (fun _ => 1) (fun _ => 8000) = false ∧
    coneHealthy jointCrashCone long short 0 = false ∧
    requiredMargin jointCrashCone long short = 14000 ∧
    coneHealthy jointCrashCone long short (-14000) = true ∧
    coneHealthy jointCrashCone long (basisPosition 2 1) 0 = true := by decide

/-- One long asset versus two short units. In the second row the basis
widens by one tick. A matched pair uses the full allowance while any
unmatched long inventory incurs an extra charge. -/
@[expose] def matchedPairCone : RiskCone 2 2 :=
  ⟨fun s => ⟨fun i => if i.val = 0 then 200 - s.val else 100,
    fun i => if i.val = 0 then 200 else 100,
    fun i => if i.val = 0 then 12 else 0, fun _ => 0, fun _ => 0,
    fun i => if i.val = 1 then 6 else 0⟩⟩

theorem scenarioCone_hedge_witness :
    let long := basisPosition (0 : Fin 2) 7
    let short := basisPosition (1 : Fin 2) 14
    boundedBasis matchedPairCone 0 1 1 2 1 0 = true ∧
    boundedBasis matchedPairCone 0 1 1 2 0 0 = false ∧
    requiredMargin matchedPairCone long short = 7 ∧
    coneHealthy matchedPairCone long short (-7) = true ∧
    coneHealthy matchedPairCone long short (-6) = false ∧
    (matchedPairCone.vertex 0).haircut long (basisPosition 1 13) = 6 := by decide

/-- The joint move spares the debt asset's bid. Reversing the hedge
exposes the asymmetric load and allowance on opposite assets. -/
theorem scenarioCone_reverse_stress :
    let row := fun s i => (jointCrashCone.vertex s).health (basisPosition i 1) (fun _ => 0)
    row 0 0 = 8000 ∧ row 0 1 = 8000 ∧ row 1 0 = 4000 ∧ row 1 1 = 4000 ∧
    row 1 2 = 8000 ∧
    (matchedPairCone.vertex 0).haircut (basisPosition 1 2) (basisPosition 0 1) = 0 ∧
    (matchedPairCone.vertex 0).haircut (basisPosition 0 1) (basisPosition 0 1) = 12 ∧
    requiredMargin matchedPairCone (basisPosition 1 2) (basisPosition 0 1) = 0 := by decide

/-- The same attested corner bounds every portfolio, including insolvent
ones, and the two-to-one hedge bound is independent of lot count. -/
theorem scenarioCone_witness_bounds :
    (∀ long short, totalDebtValue short (fun _ => 1) -
      weightedCollateral long (fun _ => 1) (fun _ => 8000) ≤
      requiredMargin jointCrashCone long short) ∧
    (∀ lots, requiredMargin matchedPairCone (basisPosition 0 lots)
      (basisPosition 1 (lots * 2)) ≤ lots) := by
  have hedge := requiredMargin_basis (c := matchedPairCone) (a := 0) (b := 1)
    (x := 1) (y := 2) (ε := 1) (extra := 0) (by decide)
  simp only [Nat.add_zero, Nat.mul_one] at hedge
  exact ⟨requiredMargin_ltv_floor (by decide), hedge⟩

/-- Reject a vacuous or oversized stress set, a crossed quote, a free
debt leg and either source of a negative effective collateral/debt mark. -/
theorem scenarioCone_rejects_malformed :
    let test := fun (S bid ask charge allowance : Nat) =>
      let c : RiskCone 1 S :=
        ⟨fun _ => ⟨fun _ => bid, fun _ => ask, fun _ => charge, fun _ => 0,
          fun _ => 0, fun _ => allowance⟩⟩
      coneHealthy c (fun _ => 0) (fun _ => 0) 0
    test 0 1 1 1 1 = false ∧ test 33 1 1 1 1 = false ∧ test 32 1 1 1 1 = true ∧
    test 1 2 1 1 1 = false ∧ test 1 0 0 0 0 = false ∧
    test 1 1 1 2 0 = false ∧ test 1 1 1 0 2 = false := by decide

end Aurora.Protocol.DreggFiSpine

end
