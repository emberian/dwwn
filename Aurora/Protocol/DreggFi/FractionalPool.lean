module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.DreggFi.ShareMath
public import Aurora.Protocol.DreggFi.SeniorShares

set_option autoImplicit false

public section

namespace Aurora.Protocol.DreggFiSpine

/-! One public balance sheet per underlying asset. Deposit and redemption
are priced by the funded tranche index. Unsolicited token transfers never
enter an exchange-rate denominator. Bootstrap uses the one virtual asset
per million shares quote from Morpho Blue SharesMathLib. Neither side of
that quote is live debt, circulating shares or seizable capital. -/

structure PoolAsset where
  idleCash : Nat
  scaledDebt : Nat
  seniorShares : ShareAmount
  juniorShares : ShareAmount
  reserveBuffer : Nat
  borrowIndex : Nat
  seniorIndex : Nat
  juniorIndex : Nat
  deriving DecidableEq, Repr

abbrev SharePoolHeader (m : Nat) := Fin m → PoolAsset

inductive CashAction where
  | deposit (junior : Bool) (amount : Nat)
  | redeem (junior : Bool) (shares : Nat)
  | borrow (amount : Nat)
  | repay (scaled : Nat)
  | accrue (borrowBump seniorBump juniorBump : Nat)
  | foreclose (scaled proceeds : Nat)
  deriving DecidableEq, Repr

namespace PoolAsset

@[expose] def virtualShares : Nat := 10^6

@[expose] def empty : PoolAsset :=
  ⟨0, 0, 0, 0, 0, ray, divFloor ray virtualShares, divFloor ray virtualShares⟩

variable (p : PoolAsset)

@[expose] def receivable := divFloor (p.scaledDebt * p.borrowIndex) ray
@[expose] def seniorDue := divCeil (seniorValueRay p.seniorIndex p.seniorShares) ray
@[expose] def juniorDue := divCeil (p.juniorShares * p.juniorIndex) ray
@[expose] def liabilities := p.seniorDue + p.juniorDue + p.reserveBuffer
@[expose] def solvent : Prop := p.liabilities ≤ p.idleCash + p.receivable
instance : Decidable p.solvent := Nat.decLe p.liabilities (p.idleCash + p.receivable)

@[expose] def shareIndex (junior : Bool) := if junior then p.juniorIndex else p.seniorIndex
@[expose] def shares (junior : Bool) := if junior then p.juniorShares else p.seniorShares
@[expose] def mintShares (junior : Bool) (q : Nat) := divFloor (q * ray) (p.shareIndex junior)
@[expose] def redeemCash (junior : Bool) (s : Nat) := divFloor (s * p.shareIndex junior) ray
@[expose] def borrowUnits (q : Nat) := divCeil (q * ray) p.borrowIndex
@[expose] def repayCash (s : Nat) := divCeil (s * p.borrowIndex) ray

@[expose] def deposit (junior : Bool) (q : Nat) : PoolAsset :=
  let s := p.mintShares junior q
  if junior then {p with idleCash := p.idleCash + q, juniorShares := p.juniorShares + s}
  else {p with idleCash := p.idleCash + q, seniorShares := p.seniorShares + s}

@[expose] def redeem (junior : Bool) (s : Nat) : PoolAsset :=
  let q := p.redeemCash junior s
  if junior then {p with idleCash := p.idleCash - q, juniorShares := p.juniorShares - s}
  else {p with idleCash := p.idleCash - q, seniorShares := p.seniorShares - s}

@[expose] def borrow (q : Nat) : PoolAsset :=
  {p with idleCash := p.idleCash - q, scaledDebt := p.scaledDebt + p.borrowUnits q}

@[expose] def repay (s : Nat) : PoolAsset :=
  {p with idleCash := p.idleCash + p.repayCash s, scaledDebt := p.scaledDebt - s}

/-- Only the change in conservatively marked receivables is distributable. -/
@[expose] def interest (b : Nat) :=
  divFloor (p.scaledDebt * (p.borrowIndex + b)) ray - p.receivable

@[expose] def seniorCost (s : Nat) :=
  divCeil (p.seniorShares * (p.seniorIndex + s)) ray - p.seniorDue

@[expose] def juniorCost (j : Nat) :=
  divCeil (p.juniorShares * (p.juniorIndex + j)) ray - p.juniorDue

@[expose] def accrue (b s j : Nat) : PoolAsset :=
  {p with
    borrowIndex := p.borrowIndex + b
    seniorIndex := p.seniorIndex + s
    juniorIndex := p.juniorIndex + j
    reserveBuffer := p.reserveBuffer + (p.interest b - (p.seniorCost s + p.juniorCost j))}

/-- Write off the change in booked receivables. A borrower's rounded
obligation can exceed that change by one. Only the amount actually paid
is collected and its excess over the book change is credited to reserves. -/
@[expose] def remaining (scaled : Nat) := divFloor ((p.scaledDebt - scaled) * p.borrowIndex) ray
@[expose] def loss (scaled proceeds : Nat) := p.receivable - (p.remaining scaled + proceeds)
@[expose] def gain (scaled proceeds : Nat) := p.remaining scaled + proceeds - p.receivable
@[expose] def surviving (scaled proceeds : Nat) := p.liabilities - p.loss scaled proceeds

/-- Allocate the surviving book senior-first, equivalently charging loss
against reserves, then junior and finally senior. -/
@[expose] def seniorTarget (scaled proceeds : Nat) :=
  min p.seniorDue (p.surviving scaled proceeds)

@[expose] def juniorTarget (scaled proceeds : Nat) :=
  min p.juniorDue (p.surviving scaled proceeds - p.seniorTarget scaled proceeds)

/-- Select the largest affordable index no greater than the old index.
Keeping the share counts unchanged avoids touching every private vault. -/
@[expose] def fitIndex (s i target : Nat) : Nat :=
  if divCeil (s * i) ray ≤ target then i else divFloor (target * ray) s

@[expose] def foreclose (scaled proceeds : Nat) : PoolAsset :=
  let z := {p with
    idleCash := p.idleCash + proceeds
    scaledDebt := p.scaledDebt - scaled
    seniorIndex := fitIndex p.seniorShares p.seniorIndex (p.seniorTarget scaled proceeds)
    juniorIndex := fitIndex p.juniorShares p.juniorIndex (p.juniorTarget scaled proceeds)}
  {z with reserveBuffer := p.surviving scaled proceeds - (z.seniorDue + z.juniorDue) +
    p.gain scaled proceeds}

/-- Local liquidity, share supply, writedown and earned-interest guards.
A zero index denotes a wiped series. Its old claims cannot be revived.
Authorization, auction proceeds and individual balances are checked at
the vault boundary. -/
@[expose] def step : CashAction → Option PoolAsset
  | .deposit t q =>
    if 0 < p.shareIndex t ∧ 0 < p.mintShares t q then some (p.deposit t q) else none
  | .redeem t s =>
    if s ≤ p.shares t ∧ 0 < p.redeemCash t s ∧ p.redeemCash t s ≤ p.idleCash then
      some (p.redeem t s) else none
  | .borrow q =>
    if 0 < q ∧ q ≤ p.idleCash ∧ 0 < p.borrowIndex then some (p.borrow q) else none
  | .repay s =>
    if 0 < s ∧ s ≤ p.scaledDebt ∧ 0 < p.borrowIndex then some (p.repay s) else none
  | .accrue b s j =>
    if (0 < p.seniorIndex ∨ s = 0) ∧ (0 < p.juniorIndex ∨ j = 0) ∧
        p.seniorCost s + p.juniorCost j ≤ p.interest b then some (p.accrue b s j) else none
  | .foreclose s q =>
    if 0 < s ∧ s ≤ p.scaledDebt ∧ q ≤ p.repayCash s then some (p.foreclose s q) else none

end PoolAsset

open PoolAsset

theorem fitIndex_exact (s i target : Nat) :
    let j := fitIndex s i target
    j ≤ i ∧ divCeil (s * j) ray ≤ target ∧
      ∀ k, k ≤ i → divCeil (s * k) ray ≤ target → k ≤ j := by
  unfold fitIndex
  split
  · next enough => exact ⟨Nat.le_refl _, enough, fun _ hk _ => hk⟩
  · next cut =>
    have first : s * divFloor (target * ray) s ≤ target * ray := Nat.mul_div_le _ _
    have second := Nat.lt_of_not_ge (fun h => cut ((divCeil_le_iff ray_pos).mpr h))
    have pos : 0 < s := Nat.pos_of_ne_zero fun h => by
      rw [h, Nat.zero_mul] at second
      exact Nat.not_lt_zero _ second
    refine ⟨Nat.le_of_mul_le_mul_left (Nat.le_trans first (Nat.le_of_lt second)) pos,
      (divCeil_le_iff ray_pos).mpr first, fun k _ bound => ?_⟩
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [Nat.mul_comm]
    exact (divCeil_le_iff ray_pos).mp bound

/-- Exact reserve reconciliation even when no integer ray index pays
the entire target. Every unallocatable atom returns to the buffer. -/
theorem foreclosure_exact (p : PoolAsset) (scaled proceeds : Nat) :
    let z := p.foreclose scaled proceeds
    z.liabilities = p.surviving scaled proceeds + p.gain scaled proceeds ∧
    z.seniorDue ≤ p.seniorTarget scaled proceeds ∧
    z.juniorDue ≤ p.juniorTarget scaled proceeds := by
  intro z
  have senior : z.seniorDue ≤ p.seniorTarget scaled proceeds :=
    (fitIndex_exact p.seniorShares p.seniorIndex _).2.1
  have junior : z.juniorDue ≤ p.juniorTarget scaled proceeds :=
    (fitIndex_exact p.juniorShares p.juniorIndex _).2.1
  have funded : z.seniorDue + z.juniorDue ≤ p.surviving scaled proceeds := by
    apply Nat.le_trans (Nat.add_le_add senior junior)
    exact (Nat.le_sub_iff_add_le' (Nat.min_le_right p.seniorDue _)).mp (Nat.min_le_right _ _)
  refine ⟨?_, senior, junior⟩
  change z.seniorDue + z.juniorDue +
    (p.surviving scaled proceeds - (z.seniorDue + z.juniorDue) + p.gain scaled proceeds) = _
  rw [← Nat.add_assoc, Nat.add_sub_of_le funded]

theorem senior_tranche_insulated_up_to_junior_plus_buffer (p : PoolAsset)
    (scaled proceeds : Nat) (h : p.loss scaled proceeds ≤ p.reserveBuffer + p.juniorDue) :
    (p.foreclose scaled proceeds).seniorIndex = p.seniorIndex ∧
    (p.foreclose scaled proceeds).seniorDue = p.seniorDue := by
  have bound : p.seniorDue ≤ p.surviving scaled proceeds := by
    apply Nat.le_sub_of_add_le
    rw [liabilities, Nat.add_assoc, Nat.add_comm p.juniorDue]
    exact Nat.add_le_add_left h _
  have fully : divCeil (p.seniorShares * p.seniorIndex) ray ≤ p.seniorTarget scaled proceeds :=
    Nat.le_min_of_le_of_le (Nat.le_refl _) bound
  have kept : (p.foreclose scaled proceeds).seniorIndex = p.seniorIndex := ite_eq_left fully
  exact ⟨kept, congrArg (fun i => divCeil (p.seniorShares * i) ray) kept⟩

/-- Each increase in senior or junior liability is covered by the
deposit. This holds for arbitrary old shares and any incoming split. -/
theorem deposit_funded (p : PoolAsset) (t : Bool) (q : Nat) :
    (p.deposit t q).liabilities ≤ p.liabilities + q := by
  unfold liabilities
  rw [Nat.add_right_comm _ p.reserveBuffer q]
  cases t with
  | false =>
    apply Nat.add_le_add_right
    rw [Nat.add_right_comm]
    exact Nat.add_le_add_right (deposit_claim_bound p.seniorShares q p.seniorIndex) p.juniorDue
  | true =>
    apply Nat.add_le_add_right
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (deposit_claim_bound p.juniorShares q p.juniorIndex) p.seniorDue

theorem redeem_funded (p : PoolAsset) (t : Bool) (s : Nat) (funded : s ≤ p.shares t) :
    (p.redeem t s).liabilities + p.redeemCash t s ≤ p.liabilities := by
  unfold liabilities
  rw [Nat.add_right_comm _ _ (p.redeemCash t s)]
  cases t with
  | false =>
    apply Nat.add_le_add_right
    rw [Nat.add_right_comm]
    exact Nat.add_le_add_right (redeem_claim_bound p.seniorShares s p.seniorIndex funded) p.juniorDue
  | true =>
    apply Nat.add_le_add_right
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (redeem_claim_bound p.juniorShares s p.juniorIndex funded) p.seniorDue

/-- Exact income budget. Floors and ceilings here are applied to the
whole pool at both endpoints, including any pre-existing remainders. -/
private theorem book_growth {s t j k b r : Nat} (hs : s ≤ t) (hj : j ≤ k)
    (h : t - s + (k - j) ≤ r) :
    t + k + (b + (r - (t - s + (k - j)))) = s + j + b + r := by
  have pair : t + k = (s + j) + (t - s + (k - j)) := by
    rw [Nat.add_add_add_comm, Nat.add_sub_of_le hs, Nat.add_sub_of_le hj]
  rw [← Nat.add_sub_of_le h]
  rw [Nat.add_sub_cancel_left, ← Nat.add_assoc, ← Nat.add_assoc, Nat.add_right_comm (s + j), pair]

theorem accrue_funded (p : PoolAsset) (b s j : Nat)
    (budget : p.seniorCost s + p.juniorCost j ≤ p.interest b) :
    (p.accrue b s j).liabilities = p.liabilities + p.interest b ∧
    (p.accrue b s j).receivable = p.receivable + p.interest b := by
  have hs := divCeil_mono ray (Nat.mul_le_mul_left p.seniorShares (Nat.le_add_right p.seniorIndex s))
  have hj := divCeil_mono ray (Nat.mul_le_mul_left p.juniorShares (Nat.le_add_right p.juniorIndex j))
  have hb := divFloor_mono ray (Nat.mul_le_mul_left p.scaledDebt (Nat.le_add_right p.borrowIndex b))
  exact ⟨book_growth (b := p.reserveBuffer) (r := p.interest b) hs hj budget, (Nat.add_sub_of_le hb).symm⟩

theorem foreclosure_solvent (p : PoolAsset) (s q : Nat) (initial : p.solvent) :
    (p.foreclose s q).solvent := by
  rw [solvent, (foreclosure_exact p s q).1]
  change (p.liabilities - (p.receivable - (p.remaining s + q))) +
    (p.remaining s + q - p.receivable) ≤ p.idleCash + q + p.remaining s
  rw [Nat.add_right_comm p.idleCash q, Nat.add_assoc]
  rcases Nat.le_total (p.remaining s + q) p.receivable with loss | gain
  · rw [Nat.sub_eq_zero_of_le loss, Nat.add_zero, Nat.sub_le_iff_le_add, Nat.add_assoc,
      Nat.add_sub_of_le loss]
    exact initial
  · rw [Nat.sub_eq_zero_of_le gain, Nat.sub_zero]
    have funded := Nat.add_le_add_right (show p.liabilities ≤ p.idleCash + p.receivable from initial)
      (p.remaining s + q - p.receivable)
    rw [Nat.add_assoc, Nat.add_sub_of_le gain] at funded
    exact funded

/-- Solvency is inductive. No branch tests the postcondition. In
particular, borrowing only requires liquidity for the actual draw. -/
theorem dreggLend_fractional_balance_sheet_solvent {p z : PoolAsset} {op : CashAction}
    (initial : p.solvent) (ok : p.step op = some z) : z.solvent := by
  unfold solvent at initial ⊢
  cases op <;> rw [step] at ok <;> split at ok <;> cases ok
  · rename_i t q _
    have h := Nat.le_trans (deposit_funded p t q) (Nat.add_le_add_right initial q)
    rw [Nat.add_right_comm p.idleCash] at h
    cases t <;> exact h
  · rename_i t s h
    have balance := Nat.le_trans (redeem_funded p t s h.1) initial
    have left := Nat.le_sub_of_add_le balance
    rw [Nat.sub_add_comm h.2.2] at left
    cases t <;> exact left
  · rename_i q h
    apply Nat.le_trans initial
    have balance := Nat.add_le_add_left
      (borrow_receivable_bound p.scaledDebt q p.borrowIndex h.2.2) (p.idleCash - q)
    rw [← Nat.add_assoc, Nat.add_right_comm, Nat.sub_add_cancel h.2.1] at balance
    exact balance
  · rename_i s h
    apply Nat.le_trans initial
    have balance := Nat.add_le_add_left
      (repay_receivable_bound p.scaledDebt s p.borrowIndex h.2.1) p.idleCash
    rw [← Nat.add_assoc, Nat.add_right_comm] at balance
    exact balance
  · rename_i b s j h
    have ⟨book, assets⟩ := accrue_funded p b s j h.2.2
    rw [book, assets, ← Nat.add_assoc]
    exact Nat.add_le_add_right initial _
  · exact foreclosure_solvent p _ _ initial

/-- Every admissible sequence preserves the balance sheet. An invalid
action is a no-op, including attempts to withdraw illiquid receivables. -/
@[expose] def PoolAsset.run : PoolAsset → List CashAction → PoolAsset
  | p, [] => p
  | p, op :: ops => ((p.step op).getD p).run ops

theorem fractional_solvent_forever (p : PoolAsset) (ops : List CashAction) (initial : p.solvent) :
    (p.run ops).solvent := by
  induction ops generalizing p with
  | nil => exact initial
  | cons op ops ih =>
    rw [PoolAsset.run]
    apply ih
    cases h : p.step op with
    | none => exact initial
    | some z => exact dreggLend_fractional_balance_sheet_solvent initial h

/-- A reconciled external transfer belongs in the reserve, never in the
rate numerator. The deposit transition commutes with reconciliation.
Thus even a first depositor cannot change a later depositor's issue
quantity by transferring tokens directly, regardless of donation size. -/
@[expose] def PoolAsset.absorbDonation (p : PoolAsset) (n : Nat) :=
  {p with idleCash := p.idleCash + n, reserveBuffer := p.reserveBuffer + n}

theorem donation_neutral (p : PoolAsset) (n q s : Nat) (t : Bool) :
    (p.absorbDonation n).mintShares t q = p.mintShares t q ∧
    (p.absorbDonation n).redeemCash t s = p.redeemCash t s ∧
    (p.absorbDonation n).step (.deposit t q) =
      (p.step (.deposit t q)).map (fun z => z.absorbDonation n) ∧
    ((p.absorbDonation n).solvent ↔ p.solvent) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [step, step]
    change (if 0 < p.shareIndex t ∧ 0 < p.mintShares t q then
      some ((p.absorbDonation n).deposit t q) else none) = _
    split
    · cases t <;> simp only [Option.map_some, deposit, absorbDonation, ↓reduceIte,
        Bool.false_eq_true, Nat.add_right_comm p.idleCash n q] <;> rfl
    · rfl
  · change p.seniorDue + p.juniorDue + (p.reserveBuffer + n) ≤
      p.idleCash + n + p.receivable ↔ p.liabilities ≤ p.idleCash + p.receivable
    rw [← Nat.add_assoc, Nat.add_right_comm p.idleCash, Nat.add_le_add_iff_right]
    exact Iff.rfl

theorem virtual_bootstrap (q : Nat) (t : Bool) :
    0 < virtualShares ∧ empty.mintShares t q = q * virtualShares ∧
    empty.redeemCash t (q * virtualShares) = q := by
  let i := divFloor ray virtualShares
  have rate : empty.shareIndex t = i := by cases t <;> rfl
  have positive : 0 < i := by decide
  have scale : virtualShares * i = ray := by decide
  refine ⟨by decide, ?_, ?_⟩
  · rw [mintShares, rate, divFloor, ← scale, ← Nat.mul_assoc, Nat.mul_div_cancel _ positive]
  · rw [redeemCash, rate, Nat.mul_assoc, scale, divFloor, Nat.mul_div_cancel _ ray_pos]

theorem empty_solvent : PoolAsset.empty.solvent := by decide

/-- Both tranches are funded. Draw 90% of all deposits, accrue nine
units, repay eleven, redeem ten, then test the exact senior loss cliff. -/
theorem fractional_utilization_witness :
    let senior := empty.deposit false 90
    let pool := senior.deposit true 10
    let drawn := pool.borrow 90
    let earned := drawn.accrue (ray / 10) (10^19) (10^20)
    let repaid := earned.repay 10
    let due := repaid.redeem false (10 * virtualShares)
    empty.step (.deposit false 90) = some senior ∧
    senior.step (.deposit true 10) = some pool ∧
    pool.step (.borrow 90) = some drawn ∧ drawn.solvent ∧
    drawn.idleCash = 10 ∧ drawn.receivable = 90 ∧
    drawn.step (.redeem false (11 * virtualShares)) = none ∧
    drawn.step (.accrue (ray / 10) (10^19) (10^20)) = some earned ∧ earned.reserveBuffer = 7 ∧
    earned.step (.repay 10) = some repaid ∧
    repaid.step (.redeem false (10 * virtualShares)) = some due ∧
    due.step (.foreclose 80 70) = some (due.foreclose 80 70) ∧
    due.loss 80 70 = due.reserveBuffer + due.juniorDue ∧
    (due.foreclose 80 70).seniorDue = 81 ∧ (due.foreclose 80 70).juniorDue = 0 ∧
    (due.foreclose 80 69).seniorDue = 80 ∧ (due.foreclose 80 69).solvent := by decide

end Aurora.Protocol.DreggFiSpine

end
