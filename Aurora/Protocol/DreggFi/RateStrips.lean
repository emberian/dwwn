module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.DreggFi.FractionalPool
public import Aurora.Protocol.DreggFi.RiskCone
public import Aurora.Protocol.DreggFi.TwoTick

set_option autoImplicit false

public section

namespace Aurora.Protocol.DreggFiSpine

open Aurora.Prelude

/-!
## Floating rates

Madugula, Esteva de la Rosa and Shankar (arXiv:2607.04178, §3.2) price a
zero-recovery loan at (y + p)/(1 - p). The target yield and default forecast
are inputs to that equation. Here we choose a scarcity premium and an upper
tail proxy as local policy. No probabilistic calibration follows from the
integer calculation. Rates, probabilities and price ticks use ray units.

As in Chitra et al. (arXiv:2502.06028, §3.1) and Nechepurenko (arXiv:2608.00647,
eq. 26), remove encumbered cash before computing available liquidity.
-/

/-- Least integer quote meeting a target net yield, for p below one. -/
@[expose] def reverseKelly (targetYield pd : Nat) : Nat :=
  divCeil ((targetYield + pd) * ray) (ray - pd)

theorem reverseKelly_minimal (y pd rate : Nat) (live : pd < ray) :
    reverseKelly y pd ≤ rate ↔ (y + ray) * ray ≤ (rate + ray) * (ray - pd) := by
  have splitYield : (y + pd) * ray + (ray - pd) * ray = (y + ray) * ray := by
    rw [← Nat.add_mul, Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_lt live)]
  rw [reverseKelly, divCeil_le_iff (Nat.sub_pos_of_lt live), ← splitYield,
    Nat.add_mul rate, Nat.mul_comm ray (ray - pd), Nat.add_le_add_iff_right]

private theorem ceil_mono {n n' d d' : Nat} (h : n ≤ n') (hd : d' ≤ d) (pos : 0 < d') :
    divCeil n d ≤ divCeil n' d' := by
  apply (divCeil_le_iff (Nat.lt_of_lt_of_le pos hd)).mpr
  exact Nat.le_trans h (Nat.le_trans ((divCeil_le_iff pos).mp (Nat.le_refl _))
    (Nat.mul_le_mul_left _ hd))

theorem reverseKelly_mono {y y' p p' : Nat} (hy : y ≤ y') (hp : p ≤ p') (live : p' < ray) :
    reverseKelly y p ≤ reverseKelly y' p' :=
  ceil_mono (Nat.mul_le_mul_right ray (Nat.add_le_add hy hp))
    (Nat.sub_le_sub_left hp ray) (Nat.sub_pos_of_lt live)

/-- Round variance/(variance + cushion²) upward by rounding survival down.
The two oracle observations share a squared price unit. A quote must
reject zero cushion or a rounded survival of zero. -/
@[expose] def kellyPd (varianceRay cushionSq : Nat) : Nat :=
  ray - divFloor (cushionSq * ray) (varianceRay + cushionSq)

theorem kellyPd_mono {v v' c : Nat} (hc : 0 < c) (hv : v ≤ v') :
    kellyPd v c ≤ kellyPd v' c :=
  Nat.sub_le_sub_left (Nat.div_le_div_left (Nat.add_le_add_right hv c)
    (Nat.lt_of_lt_of_le hc (Nat.le_add_left _ _))) ray

/-- One-percent per-period scarcity scale at half utilization. -/
@[expose] def scarcityYield (u : Nat) : Nat :=
  divCeil (u * (ray / 100)) (ray - u)

@[expose] def passiveRate (pd u : Nat) : Nat :=
  reverseKelly (scarcityYield u) pd

/-- At fixed cushion, moving up in either risk or utilization weakly raises
the quote. A new book after a shock can have smaller utilization. -/
theorem passiveRate_monotone {v v' c u u' : Nat}
    (hc : 0 < c) (hv : v ≤ v') (hu : u ≤ u') (active : u' < ray)
    (live : kellyPd v' c < ray) :
    passiveRate (kellyPd v c) u ≤ passiveRate (kellyPd v' c) u' :=
  reverseKelly_mono
    (ceil_mono (Nat.mul_le_mul_right (ray / 100) hu)
      (Nat.sub_le_sub_left hu ray) (Nat.sub_pos_of_lt active))
    (kellyPd_mono hc hv) live

/-- The top observable tick is 1 - 10⁻²⁷. With no assets the quotient is
zero. This price convention creates no additional lendable cash. -/
@[expose] def debtUtilization (debt cash : Nat) : Nat :=
  min (ray - 1) (divFloor (debt * ray) (debt + cash))

theorem debtUtilization_lt (debt cash : Nat) : debtUtilization debt cash < ray :=
  Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (by decide : ray - 1 < ray)

/-- Compare actual utilization fractions before rounding to ticks. -/
theorem debtUtilization_mono {b a b' a' : Nat} (total : 0 < b + a) (total' : 0 < b' + a')
    (cross : b * (b' + a') ≤ b' * (b + a)) :
    debtUtilization b a ≤ debtUtilization b' a' := by
  apply Nat.le_min_of_le_of_le (Nat.min_le_left _ _)
  apply Nat.le_trans (Nat.min_le_right _ _)
  apply (Nat.le_div_iff_mul_le total').mpr
  apply Nat.le_of_mul_le_mul_right _ total
  have h := Nat.mul_le_mul_right ray cross
  rw [Nat.mul_right_comm b, Nat.mul_right_comm b'] at h
  rw [Nat.mul_right_comm]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)) h

@[expose] def PoolAsset.utilizationRay (p : PoolAsset) : Nat :=
  debtUtilization p.receivable (p.idleCash - p.reserveBuffer)

@[expose] def floatingBump (index varianceRay cushionSq u spread : Nat) : Nat :=
  divCeil (index * (passiveRate (kellyPd varianceRay cushionSq) u + spread)) ray

theorem floating_accrual_monotone {index v v' c u u' spread : Nat}
    (hc : 0 < c) (hv : v ≤ v') (hu : u ≤ u') (active : u' < ray)
    (live : kellyPd v' c < ray) :
    index + floatingBump index v c u spread ≤ index + floatingBump index v' c u' spread :=
  Nat.add_le_add_left
    (ceil_mono (Nat.mul_le_mul_left index
      (Nat.add_le_add_right (passiveRate_monotone hc hv hu active live) spread))
      (Nat.le_refl ray) (by decide : 0 < ray)) index

/-!
## Rate spread auction and interest allocation

The authenticated book quotes spreads over the passive rate, in whole
multiples of tickRay for this epoch. Positive fills clear at the certified
spread. On an empty market the sentinel price never enters the rate.
The book measures marginal demand. Principal moves only through the
separate, funded deposit and borrow transitions.
-/

structure RateFrame (k : Nat) where
  varianceRay : Nat
  cushionSq : Nat
  tickRay : Nat
  slots : Nat
  grid : Nat
  juniorPremium : Nat
  book : Fin k → FlowOrder
  cert : TwoTickCert
  fills : Fin k → Nat

variable {k : Nat}

@[expose] def RateFrame.spread (r : RateFrame k) : Nat :=
  if r.cert.volume = 0 then 0 else r.cert.priceTick * r.tickRay

@[expose] def RateFrame.rate (r : RateFrame k) (p : PoolAsset) : Nat :=
  passiveRate (kellyPd r.varianceRay r.cushionSq) p.utilizationRay + r.spread

@[expose] def RateFrame.accept (r : RateFrame k) (p : PoolAsset) : Bool :=
  decide (0 < r.cushionSq ∧ 0 < r.tickRay ∧ 0 < r.slots ∧
    kellyPd r.varianceRay r.cushionSq < ray ∧
    r.cert.volume ≤ p.idleCash - p.reserveBuffer) &&
  checkTwoTickClearing r.slots r.grid r.book r.cert r.fills

/-- Every positive fill respects the corresponding signed spread limit
and rate cap. The whole vector maximizes reported surplus over all
rational competitors for the frozen epoch. -/
theorem rateFlow_clears {r : RateFrame k} {p : PoolAsset} (ok : r.accept p = true) :
    (∀ i, r.fills i ≤ (r.book i).cap r.slots ∧
      (0 < r.fills i →
        let limit := passiveRate (kellyPd r.varianceRay r.cushionSq) p.utilizationRay +
          (r.book i).order.limitPrice * r.tickRay
        if (r.book i).order.isBuy then r.rate p ≤ limit else limit ≤ r.rate p)) ∧
    ∀ den x, RationalCompetitor r.slots r.book den x →
      reportedSurplus r.book x ≤ (den : Int) * reportedSurplus r.book r.fills := by
  have checked := (Bool.and_eq_true_iff.mp ok).2
  have facts := checkTwoTickClearing.facts checked
  refine ⟨fun i => ⟨twoTick_rate checked i, fun filled => ?_⟩, twoTick_maximal_surplus checked⟩
  have positive : 0 < r.cert.volume := by
    have lt := ((facts.2.2.2.2.2 i).2.2 filled).1
    have peak := twoTick_lowest_maximizer checked
    cases Nat.eq_zero_or_pos r.cert.volume with
    | inl zero =>
      have bad := peak.2.1 zero
      rw [bad] at lt
      exact False.elim (Nat.lt_irrefl _ lt)
    | inr pos => exact pos
  have limit := ((facts.2.2.2.2.2 i).2.2 filled).2
  dsimp only
  rw [RateFrame.rate, RateFrame.spread, ite_eq_right (Nat.ne_of_gt positive)]
  split at limit
  · next buy =>
    rw [ite_eq_left buy]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ limit) _
  · next sell =>
    rw [ite_eq_right sell]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ limit) _

@[expose] def RateFrame.borrowBump (r : RateFrame k) (p : PoolAsset) : Nat :=
  floatingBump p.borrowIndex r.varianceRay r.cushionSq p.utilizationRay r.spread

/-- Allocate the realized increase in the aggregate receivable. The junior
premium increases the relative weight of junior capital. When both weights
are zero no index is credited and all gain goes to the reserve. -/
@[expose] def RateFrame.juniorIncome (r : RateFrame k) (p : PoolAsset) : Nat :=
  let j := p.juniorDue * (ray + r.juniorPremium)
  divFloor (p.interest (r.borrowBump p) * j) (j + p.seniorDue * ray)

/-- A written-off tranche cannot be revived by an interest distribution. -/
@[expose] def incomeBump (index shares income : Nat) : Nat :=
  if index = 0 then 0 else divFloor (income * ray) shares

@[expose] def RateFrame.seniorBump (r : RateFrame k) (p : PoolAsset) : Nat :=
  incomeBump p.seniorIndex p.seniorShares (p.interest (r.borrowBump p) - r.juniorIncome p)

@[expose] def RateFrame.juniorBump (r : RateFrame k) (p : PoolAsset) : Nat :=
  incomeBump p.juniorIndex p.juniorShares (r.juniorIncome p)

@[expose] def RateFrame.action (r : RateFrame k) (p : PoolAsset) : CashAction :=
  .accrue (r.borrowBump p) (r.seniorBump p) (r.juniorBump p)

@[expose] def RateFrame.settle (r : RateFrame k) (p : PoolAsset) : Option PoolAsset :=
  if r.accept p then p.step (r.action p) else none

private theorem incomeBump_cost (s i q : Nat) :
    divCeil (s * (i + incomeBump i s q)) ray - divCeil (s * i) ray ≤ q := by
  unfold incomeBump
  split
  · rw [Nat.add_zero, Nat.sub_self]
    exact Nat.zero_le _
  · apply Nat.sub_le_iff_le_add.mpr
    rw [Nat.mul_comm s, Nat.mul_comm s i, Nat.add_comm q]
    exact deposit_claim_bound i q s

private theorem incomeBump_no_revival (i s q : Nat) :
    0 < i ∨ incomeBump i s q = 0 := by
  cases Nat.eq_zero_or_pos i with
  | inl h => exact .inr (ite_eq_left h)
  | inr h => exact .inl h

theorem rate_income_funded (r : RateFrame k) (p : PoolAsset) :
    p.seniorCost (r.seniorBump p) + p.juniorCost (r.juniorBump p) ≤
      p.interest (r.borrowBump p) := by
  have le : r.juniorIncome p ≤ p.interest (r.borrowBump p) := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm (p.interest _)]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  exact Nat.le_trans (Nat.add_le_add
    (incomeBump_cost p.seniorShares p.seniorIndex
      (p.interest (r.borrowBump p) - r.juniorIncome p))
    (incomeBump_cost p.juniorShares p.juniorIndex (r.juniorIncome p)))
    (Nat.le_of_eq (Nat.sub_add_cancel le))

/-- Even with integer index increments and both liabilities rounded up
separately, settlement always passes the pool's funding gate. -/
theorem rate_settles {r : RateFrame k} {p : PoolAsset} (ok : r.accept p = true) :
    r.settle p = some (p.accrue (r.borrowBump p) (r.seniorBump p) (r.juniorBump p)) := by
  rw [RateFrame.settle, ite_eq_left ok, RateFrame.action, PoolAsset.step]
  exact ite_eq_left ⟨incomeBump_no_revival _ _ _, incomeBump_no_revival _ _ _,
    rate_income_funded r p⟩

/-- A successful public transition uses the clearing quote for the
actual debt index. Its zero-recovery expected payoff covers the target. -/
theorem rate_settlement_price {r : RateFrame k} {p z : PoolAsset}
    (ok : r.settle p = some z) :
    r.accept p = true ∧
    z.borrowIndex = p.borrowIndex + divCeil (p.borrowIndex * r.rate p) ray ∧
    (scarcityYield p.utilizationRay + ray) * ray ≤
      (r.rate p + ray) * (ray - kellyPd r.varianceRay r.cushionSq) := by
  have good : r.accept p = true := by
    unfold RateFrame.settle at ok
    split at ok
    · assumption
    · cases ok
  have facts := of_decide_eq_true (Bool.and_eq_true_iff.mp good).1
  rw [rate_settles good] at ok
  cases ok
  exact ⟨good,rfl,(reverseKelly_minimal _ _ _ facts.2.2.2.1).mp (Nat.le_add_right _ _)⟩

/-- Two actual successful settlements, holding the initial index, cushion
and market spread fixed. The variance and utilization may rise together. -/
theorem rate_settlement_monotone {p p' z z' : PoolAsset} {r r' : RateFrame k}
    (ok : r.settle p = some z) (ok' : r'.settle p' = some z')
    (index : p.borrowIndex = p'.borrowIndex) (cushion : r.cushionSq = r'.cushionSq)
    (spread : r.spread = r'.spread)
    (variance : r.varianceRay ≤ r'.varianceRay)
    (util : p.utilizationRay ≤ p'.utilizationRay) :
    z.borrowIndex ≤ z'.borrowIndex := by
  obtain ⟨accepted, changed, _⟩ := rate_settlement_price ok'
  have facts := of_decide_eq_true (Bool.and_eq_true_iff.mp accepted).1
  rw [(rate_settlement_price ok).2.1, changed, RateFrame.rate, RateFrame.rate,
    index, cushion, spread]
  exact floating_accrual_monotone facts.1 variance util (debtUtilization_lt _ _)
    facts.2.2.2.1

/-- The rate changes the public book only through the funded accrual
rule. Settlement preserves solvency and certifies the auction allocation. -/
theorem rate_settlement_sound {r : RateFrame k} {p z : PoolAsset}
    (initial : p.solvent) (ok : r.settle p = some z) :
    z.solvent ∧ ∀ den x, RationalCompetitor r.slots r.book den x →
      reportedSurplus r.book x ≤ (den : Int) * reportedSurplus r.book r.fills := by
  have accepted := (rate_settlement_price ok).1
  rw [RateFrame.settle, ite_eq_left accepted] at ok
  exact ⟨dreggLend_fractional_balance_sheet_solvent initial ok, (rateFlow_clears accepted).2⟩

/-!
## Fixed-maturity paired claims

Nadkarni and Viswanath (arXiv:2505.22784, Definitions 3–5) separate
principal from earned yield until T. Here the senior index capitalizes
yield. One in-vault lot holds *both* rights and escrows the underlying
shares. A paired merge cancels both rights at any time. Separate terminal
payouts use the index at T and require an actual funded redemption.
-/

structure StripLot where
  shares : Nat
  maturity : Nat
  strikeIndex : Nat
  deriving DecidableEq, Repr

@[expose] def stripDigest (H : Compress) (lot : Option StripLot) : Hash256 :=
  match lot with
  | none => ⟨0x5354524950,0,0,0⟩
  | some l => H (H ⟨0x5354524950,1,0,0⟩ (natDigest H l.shares))
      (H (natDigest H l.maturity) (natDigest H l.strikeIndex))

@[expose] def lockedShares (lot : Option StripLot) : Nat :=
  match lot with
  | none => 0
  | some l => l.shares

@[expose] def splitSenior (now maturity index amount free : Nat) (lot : Option StripLot) :
    Option (Nat × Option StripLot) :=
  if lot = none ∧ now < maturity ∧ 0 < index ∧ 0 < amount ∧ amount ≤ free then
    some (free - amount, some ⟨amount,maturity,index⟩)
  else none

@[expose] def mergeSenior (free : Nat) (lot : Option StripLot) :
    Option (Nat × Option StripLot) :=
  match lot with
  | none => none
  | some l => some (free + l.shares, none)

theorem splitSenior_reversible {now maturity index amount free remaining : Nat}
    {before after : Option StripLot}
    (ok : splitSenior now maturity index amount free before = some (remaining,after)) :
    now < maturity ∧ before = none ∧ after = some ⟨amount,maturity,index⟩ ∧
    remaining + lockedShares after = free ∧
    mergeSenior remaining after = some (free,before) := by
  unfold splitSenior at ok
  split at ok
  · next h =>
    cases ok
    refine ⟨h.2.1,h.1,rfl,Nat.sub_add_cancel h.2.2.2.2,?_⟩
    rw [mergeSenior, Nat.sub_add_cancel h.2.2.2.2, h.1]
  · cases ok

/-- A senior loss cuts the principal claim after exhausting the yield.
Both legs are expressed in asset atoms. Round the underlying once. -/
@[expose] def StripLot.pt (l : StripLot) (index : Nat) : Nat :=
  min (divFloor (l.shares * l.strikeIndex) ray) (divFloor (l.shares * index) ray)

@[expose] def StripLot.yt (l : StripLot) (index : Nat) : Nat :=
  divFloor (l.shares * index) ray - l.pt index

theorem pt_plus_yt_recombines_exact (l : StripLot) (index : Nat) :
    l.pt index + l.yt index = divFloor (l.shares * index) ray :=
  Nat.add_sub_of_le (Nat.min_le_right _ _)

theorem senior_loss_hits_yield_first (l : StripLot) (index : Nat)
    (loss : index ≤ l.strikeIndex) :
    l.pt index = divFloor (l.shares * index) ray ∧ l.yt index = 0 := by
  have pt : l.pt index = divFloor (l.shares * index) ray :=
    Nat.min_eq_right (Nat.div_le_div_right (Nat.mul_le_mul_left _ loss))
  exact ⟨pt, by rw [StripLot.yt, pt, Nat.sub_self]⟩

@[expose] def stripValue (index : Nat) (lot : Option StripLot) : Nat :=
  match lot with
  | none => 0
  | some l => l.pt index + l.yt index

theorem stripValue_exact (index : Nat) (lot : Option StripLot) :
    stripValue index lot = divFloor (lockedShares lot * index) ray := by
  cases lot with
  | none => rw [stripValue, lockedShares, Nat.zero_mul]; rfl
  | some l => exact pt_plus_yt_recombines_exact l index

/-- Pledging the paired legs reproduces the same risk decision as pledging
the *same lot* of unstripped shares. The cone still charges concentration
on the combined long portfolio, even for a nonlinear haircut. -/
theorem pt_yt_accepted_in_riskCone {m S : Nat} (c : RiskCone m S)
    (long short index : Fin m → Nat) (lots : Fin m → Option StripLot) (t : Int) :
    coneHealthy c (fun a => long a + stripValue (index a) (lots a)) short t =
    coneHealthy c (fun a => long a + divFloor (lockedShares (lots a) * index a) ray) short t := by
  simp only [stripValue_exact]

/-- The enclosing transaction consumes the entire lot and pays out these
two amounts on success. The slot and pool header come from the ledger. -/
@[expose] def StripLot.exercise (l : StripLot) (slot : Nat) (p : PoolAsset) :
    Option (PoolAsset × Nat × Nat) :=
  if slot = l.maturity then
    (p.step (.redeem false l.shares)).map fun z => (z,l.pt p.seniorIndex,l.yt p.seniorIndex)
  else none

theorem strip_exercise_funded {l : StripLot} {slot pt yt : Nat} {p z : PoolAsset}
    (ok : l.exercise slot p = some (z,pt,yt)) :
    slot = l.maturity ∧ p.step (.redeem false l.shares) = some z ∧
    pt = l.pt p.seniorIndex ∧ yt = l.yt p.seniorIndex ∧
    pt + yt = divFloor (l.shares * p.seniorIndex) ray := by
  unfold StripLot.exercise at ok
  split at ok
  · next h =>
    obtain ⟨_, redeem, eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    exact ⟨h,redeem,rfl,rfl,pt_plus_yt_recombines_exact _ _⟩
  · cases ok

/-- The pool burns the full locked lot and loses exactly the payout in cash. -/
theorem strip_exercise_exact {l : StripLot} {slot pt yt : Nat} {p z : PoolAsset}
    (ok : l.exercise slot p = some (z,pt,yt)) :
    z.seniorShares + l.shares = p.seniorShares ∧
      z.idleCash + (pt + yt) = p.idleCash := by
  obtain ⟨_,redeem,_,_,paid⟩ := strip_exercise_funded ok
  rw [PoolAsset.step] at redeem
  split at redeem
  · next funded =>
    cases redeem
    rw [paid]
    exact ⟨Nat.sub_add_cancel funded.1, Nat.sub_add_cancel funded.2.2⟩
  · cases redeem

/-- Marking the free and locked lots separately can only decrease the
number of collateral atoms. Combining claims creates no rounding gain. -/
theorem strip_split_no_extraction {now maturity index amount free remaining : Nat}
    {before after : Option StripLot}
    (ok : splitSenior now maturity index amount free before = some (remaining,after))
    (mark : Nat) :
    divFloor (remaining * mark) ray + stripValue mark after ≤ divFloor (free * mark) ray := by
  have conservation := (splitSenior_reversible ok).2.2.2.1
  have bound := (shareRounding_split [remaining,lockedShares after] mark ray_pos).1
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    conservation] at bound
  rw [stripValue_exact]
  exact bound

/-- A 10% default proxy and 50% utilization give an 11/90 quote.
One unit of loss reduces PT and entirely removes YT. -/
theorem rate_strip_witness :
    let l : StripLot := ⟨10,8,ray⟩
    kellyPd 1 9 = ray / 10 ∧
    passiveRate (kellyPd 1 9) (ray / 2) = divCeil (11 * ray) 90 ∧
    splitSenior 1 8 ray 10 15 none = some (5,some l) ∧
    splitSenior 1 8 ray 1 5 (some l) = none ∧
    mergeSenior 5 (some l) = some (15,none) ∧
    l.pt (ray * 9 / 10) = 9 ∧ l.yt (ray * 9 / 10) = 0 ∧
    l.pt (ray * 11 / 10) = 10 ∧ l.yt (ray * 11 / 10) = 1 := by decide

/-- Half utilized, with a 1% base and two 1% spread ticks. The junior
tranche has one quarter of principal but earns one of three interest
atoms after the premium and integer allocation. -/
theorem rate_flow_witness :
    let p : PoolAsset := ⟨100,100,150,50,0,ray,ray,ray⟩
    let r : RateFrame 3 := ⟨0,1,ray / 100,1,6,ray,twoTickTieBook,
      ⟨2,5,1,6⟩,fun i => if i.val = 1 then 0 else 1⟩
    r.accept p = true ∧ r.rate p = 3 * ray / 100 ∧
    r.settle p = some (p.accrue (3 * ray / 100) (2 * ray / 150) (ray / 50)) ∧
    p.seniorCost (r.seniorBump p) = 2 ∧ p.juniorCost (r.juniorBump p) = 1 ∧
    (StripLot.mk 10 8 ray).exercise 8 p = some (p.redeem false 10,10,0) ∧
    (StripLot.mk 10 8 ray).exercise 7 p = none := by
  intro p r
  have accepted : r.accept p = true :=
    Bool.and_eq_true_iff.mpr ⟨by decide +revert,twoTick_tie_accepted⟩
  rw [rate_settles accepted]
  refine ⟨accepted, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> clear accepted
  · decide +revert
  · have db : r.borrowBump p = 3 * ray / 100 := by decide +revert
    have ds : r.seniorBump p = 2 * ray / 150 := by clear db; decide +revert
    have dj : r.juniorBump p = ray / 50 := by clear db ds; decide +revert
    rw [db,ds,dj]
  · decide +revert
  · decide +revert
  · rw [StripLot.exercise, ite_eq_left rfl, PoolAsset.step, ite_eq_left (by decide +revert)]
    apply congrArg some
    exact Prod.ext rfl (Prod.ext (by decide +revert) (by decide +revert))

/-- No filled order means no spread. Bad risk input or insufficient
survival probability prevents settlement, even with an empty book. -/
theorem rate_empty_market_witness :
    let p : PoolAsset := ⟨50,50,80,20,0,ray,ray,ray⟩
    let r : RateFrame 0 := ⟨0,1,ray / 100,1,2,ray,Fin.elim0,⟨2,0,0,2⟩,Fin.elim0⟩
    p.solvent ∧ r.accept p = true ∧ r.rate p = ray / 100 ∧
    {r with cushionSq := 0}.settle p = none ∧
    {r with varianceRay := ray}.settle p = none := by
  intro p r
  refine ⟨by decide +revert,Bool.and_eq_true_iff.mpr ⟨by decide +revert,?_⟩,
    by decide +revert,?_,?_⟩
  · apply checkTwoTickClearing.iff_scan.mpr
    exact ⟨by decide +revert,rfl,by decide +revert⟩
  · rw [RateFrame.settle, ite_eq_right (by decide +revert)]
  · rw [RateFrame.settle, ite_eq_right (by decide +revert)]

end Aurora.Protocol.DreggFiSpine

end
