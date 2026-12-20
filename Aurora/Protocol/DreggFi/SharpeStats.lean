module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prelude.Basic

set_option autoImplicit false
set_option backward.match.sparseCases false

public section

namespace Aurora.Protocol.DreggFiSpine

/-- All rates and the per-period population Sharpe hurdle are in basis points.
The minimum equity uses the oracle's accounting unit. -/
structure SharpeLimits where
  riskFreeBps : Int
  minSharpeBps : Nat
  maxDrawdownBps : Nat
  minAUM : Nat
  deriving DecidableEq, Repr

/-- The return at offset i links exactly observations i and i+1. -/
@[expose] def observationAt : List Int → Nat → Option Int
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, i + 1 => observationAt xs i

/-- The prover chooses a common positive denominator Q for the entire period.
Each signed numerator r represents (new / old - 1 - riskFreeBps / 10000) * Q.
Equity is measured after fees in a portfolio closed to external cash flows. -/
@[expose] def checkExcess (rf : Int) (q : Nat) : List Int → List Int → Bool
  | [_], [] => true
  | a :: b :: xs, r :: rs =>
    decide ((10000 * r + rf * q) * a = (b - a) * q * 10000) &&
      checkExcess rf q (b :: xs) rs
  | _, _ => false

theorem checkExcess_sound (rf : Int) (q : Nat) (xs rs : List Int)
    (ok : checkExcess rf q xs rs = true) :
    xs.length = rs.length + 1 ∧
    ∀ i a b r, observationAt xs i = some a → observationAt xs (i+1) = some b → observationAt rs i = some r →
      (10000 * r + rf * q) * a = (b - a) * q * 10000 := by
  induction rs generalizing xs with
  | nil =>
    cases xs with
    | nil => cases ok
    | cons a xs =>
      cases xs with
      | nil =>
        refine ⟨rfl, fun i _ _ _ _ _ bad => ?_⟩
        rw [observationAt] at bad
        cases bad
      | cons => cases ok
  | cons r rs ih =>
    cases xs with
    | nil => cases ok
    | cons a xs =>
      cases xs with
      | nil => cases ok
      | cons b xs =>
        rw [checkExcess, Bool.and_eq_true, decide_eq_true_eq] at ok
        obtain ⟨len, steps⟩ := ih (b :: xs) ok.2
        refine ⟨congrArg Nat.succ len, ?_⟩
        intro i u v x ca cb cr
        cases i with
        | zero =>
          simp only [observationAt,
            Option.some.injEq] at ca cb cr
          subst u v x
          exact ok.1
        | succ i => exact steps i u v x ca cb cr

/-- Linear high-water scan. Equity remains signed until the minimum test. -/
@[expose] def checkWatermark (minAUM retain : Nat) : Int → List Int → Bool
  | _, [] => true
  | peak, x :: xs =>
    decide (0 < x ∧ (minAUM : Int) ≤ x ∧ (retain : Int) * peak ≤ 10000 * x) &&
      checkWatermark minAUM retain (if peak < x then x else peak) xs

private theorem watermark_all (a k : Nat) (p : Int) (xs : List Int)
    (ok : checkWatermark a k p xs = true) :
    ∀ x ∈ xs, 0 < x ∧ (a : Int) ≤ x ∧ (k : Int) * p ≤ 10000 * x := by
  induction xs generalizing p with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    rw [checkWatermark, Bool.and_eq_true, decide_eq_true_eq] at ok
    intro x hx
    rcases List.mem_cons.mp hx with h | h
    · subst x; exact ok.1
    obtain ⟨hp, ha, hd⟩ := ih _ ok.2 x h
    have le : p ≤ (if p < y then y else p) := by
      split
      · next lt => exact Int.le_of_lt lt
      · exact Int.le_refl _
    exact ⟨hp, ha, Int.le_trans (Int.mul_le_mul_of_nonneg_left le (Int.natCast_nonneg _)) hd⟩

/-- Every earlier high and every strictly later observation pass the bound,
including a high followed by a gradual decline through many intermediate marks. -/
theorem checkWatermark_drawdown (a k : Nat) (p high low : Int) (before rest : List Int)
    (ok : checkWatermark a k p (before ++ high :: rest) = true) (later : low ∈ rest) :
    (k : Int) * high ≤ 10000 * low := by
  induction before generalizing p with
  | nil =>
    rw [List.nil_append, checkWatermark, Bool.and_eq_true] at ok
    have le : high ≤ (if p < high then high else p) := by
      split
      · exact Int.le_refl _
      · next e => exact Int.le_of_not_gt e
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left le (Int.natCast_nonneg _))
      (watermark_all _ _ _ rest ok.2 low later).2.2
  | cons x xs ih =>
    rw [List.cons_append, checkWatermark, Bool.and_eq_true] at ok
    exact ih _ ok.2

/-- n²Q² times population variance. The corresponding scaled mean is sum r. -/
@[expose] def varianceNumerator (rs : List Int) : Int :=
  (rs.length : Int) * (rs.map (fun r => r * r)).sum - rs.sum * rs.sum

/-- Zero variance makes the ratio undefined. Require a nonnegative mean before
squaring. A loose upper bound can only make the hurdle harder to pass. -/
@[expose] def checkSharpeStats (l : SharpeLimits) (equity : List Int)
    (scale : Nat) (returns : List Int) (varianceUpper : Nat) : Bool :=
  let v := varianceNumerator returns
  let s := 10000 * returns.sum
  decide (0 < scale ∧ 2 ≤ returns.length ∧ l.maxDrawdownBps ≤ 10000 ∧
    0 ≤ returns.sum ∧ 0 < v ∧ v ≤ (varianceUpper : Int) ∧
    ((l.minSharpeBps * l.minSharpeBps : Nat) : Int) * varianceUpper ≤ s * s) &&
    checkExcess l.riskFreeBps scale equity returns &&
    checkWatermark l.minAUM (10000 - l.maxDrawdownBps) 0 equity

/-- The semantic bounds use the actual variance and quantify over all pairs
of observations in time order. They contain no auxiliary variance certificate. -/
structure SharpeBounds (l : SharpeLimits) (xs : List Int) (q : Nat) (rs : List Int) : Prop where
  scalePositive : 0 < q
  observations : 2 ≤ rs.length
  adjacent : xs.length = rs.length + 1
  excess : ∀ i a b r, observationAt xs i = some a → observationAt xs (i+1) = some b → observationAt rs i = some r →
    (10000 * r + l.riskFreeBps * q) * a = (b - a) * q * 10000
  positiveEquity : ∀ x ∈ xs, 0 < x ∧ (l.minAUM : Int) ≤ x
  drawdownCap : l.maxDrawdownBps ≤ 10000
  drawdown : ∀ before high rest low, xs = before ++ high :: rest → low ∈ rest →
    ((10000 - l.maxDrawdownBps : Nat) : Int) * high ≤ 10000 * low
  mean : 0 ≤ rs.sum
  variance : 0 < varianceNumerator rs
  sharpeSquared : ((l.minSharpeBps * l.minSharpeBps : Nat) : Int) * varianceNumerator rs ≤
    (10000 * rs.sum) * (10000 * rs.sum)

theorem checkSharpeStats_sound (l : SharpeLimits) (xs : List Int) (q : Nat)
    (rs : List Int) (u : Nat) (ok : checkSharpeStats l xs q rs u = true) :
    SharpeBounds l xs q rs ∧ varianceNumerator rs ≤ (u : Int) := by
  simp only [checkSharpeStats, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨pos, n, d, mean, variance, hu, hs⟩, hr⟩, hw⟩ := ok
  obtain ⟨len, adjacent⟩ := checkExcess_sound _ _ _ _ hr
  refine ⟨⟨pos, n, len, adjacent, ?_, d, ?_, mean, variance,
    Int.le_trans (Int.mul_le_mul_of_nonneg_left hu (Int.natCast_nonneg _)) hs⟩, hu⟩
  · intro x hx
    have h := watermark_all _ _ _ _ hw x hx
    exact ⟨h.1, h.2.1⟩
  · intro before high rest low h later
    subst xs
    exact checkWatermark_drawdown _ _ _ high low before rest hw later

/-- A nonconstant record exactly on the Sharpe and AUM thresholds. -/
theorem sharpeBounds_witness :
    SharpeBounds ⟨0, 10000, 0, 100⟩ [100,110,110] 10 [1,0] :=
  (checkSharpeStats_sound _ _ _ _ 1 (by decide)).1

theorem sharpeStats_rejections :
    checkSharpeStats ⟨0, 0, 10000, 0⟩ [100,90,90] 10 [-1,0] 1 = false ∧
    checkSharpeStats ⟨0, 0, 10000, 0⟩ [100,110,121] 10 [1,1] 1 = false ∧
    checkSharpeStats ⟨0, 0, 999, 0⟩ [100,110,99] 10 [1,-1] 4 = false ∧
    checkSharpeStats ⟨0, 0, 1000, 0⟩ [100,110,99] 10 [1,-1] 4 = true := by
  decide

/-- In the middle period the strategy loses 10% from a 110 peak.
The scaled excess return, drawdown, and minimum equity all hit equality. -/
theorem sharpeDrawdown_boundary :
    let l : SharpeLimits := ⟨0,0,1000,99⟩
    let xs : List Int := [100,110,99]
    let rs : List Int := [1,-1]
    SharpeBounds l xs 10 rs ∧
      ((10000 - l.maxDrawdownBps : Nat) : Int) * 110 ≤ 10000 * 99 ∧
      (l.minAUM : Int) ≤ 99 ∧
      (10000 * (-1) + l.riskFreeBps * 10) * 110 = (99 - 110) * 10 * 10000 := by
  intro l xs rs
  have ok : checkSharpeStats l xs 10 rs 4 = true := by
    change checkSharpeStats ⟨0,0,1000,99⟩ [100,110,99] 10 [1,-1] 4 = true
    decide
  have h := (checkSharpeStats_sound _ _ _ _ _ ok).1
  exact ⟨h,h.drawdown [100] 110 [99] 99 rfl List.mem_cons_self,
    (h.positiveEquity 99 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2,
    h.excess 1 110 99 (-1) rfl rfl rfl⟩

end Aurora.Protocol.DreggFiSpine

end
