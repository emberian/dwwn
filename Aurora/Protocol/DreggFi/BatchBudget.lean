module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.DreggFi.FractionalPool
public import Aurora.Protocol.DreggFi.VaultAndBdlop

set_option autoImplicit false

public section

namespace Aurora.Protocol.DreggFiSpine

/-!
# Simultaneous settlement at frozen indices

Axient §4.8 rounds every payout down and every obligation up. One signed
floor covers both directions because floor(-x) = -ceil(x). Apply this once
*per column* before adding. Netting a fractional debt increase against a
fractional share issue before rounding can lose a unit of pool backing.
-/

/-- Cash from the vault's perspective. Positive debt creates a receivable.
Positive shares create a liability. A deposit has negative cash, a redemption
negative shares. Positive surplus remains in the pool. -/
@[expose] def withinBudget (p : PoolAsset) (cash debt senior junior : Int) : Bool :=
  decide (cash ≤ debt * p.borrowIndex / (ray : Int) +
    ((-senior) * p.seniorIndex / (ray : Int) + (-junior) * p.juniorIndex / (ray : Int)))

/-- Accrual and write-offs use separate transitions between retail batches. -/
@[expose] def frozenTerms (p z : PoolAsset) : Bool :=
  decide (p.borrowIndex = z.borrowIndex ∧ p.seniorIndex = z.seniorIndex ∧
    p.juniorIndex = z.juniorIndex ∧ p.reserveBuffer = z.reserveBuffer)

private theorem rayFloor_add (x y : Int) :
    x / (ray : Int) + y / (ray : Int) ≤ (x + y) / (ray : Int) := by
  have pos : 0 < (ray : Int) := by decide
  rw [Int.le_ediv_iff_mul_le pos, Int.add_mul]
  exact Int.add_le_add (Int.ediv_mul_le _ (Int.ne_of_gt pos)) (Int.ediv_mul_le _ (Int.ne_of_gt pos))

private theorem signedIndex_add (i : Nat) (x y : Int) :
    x * i / (ray : Int) + y * i / (ray : Int) ≤ (x + y) * i / (ray : Int) := by
  rw [Int.add_mul]
  exact rayFloor_add _ _

private theorem pairColumns (a b c d : Int) :
    a + b + (c + d) = a + c + (b + d) := by
  rw [Int.add_assoc, Int.add_left_comm b c, ← Int.add_assoc]

private theorem withinBudget_add {p : PoolAsset} {c b s j c' b' s' j' : Int}
    (one : withinBudget p c b s j = true)
    (two : withinBudget p c' b' s' j' = true) :
    withinBudget p (c+c') (b+b') (s+s') (j+j') = true := by
  have h := Int.add_le_add (of_decide_eq_true one) (of_decide_eq_true two)
  rw [pairColumns, pairColumns (_ / _) (_ / _) (_ / _) (_ / _)] at h
  rw [withinBudget, decide_eq_true_eq, Int.neg_add, Int.neg_add]
  exact Int.le_trans h (Int.add_le_add (signedIndex_add _ _ _)
    (Int.add_le_add (signedIndex_add _ _ _) (signedIndex_add _ _ _)))

private theorem debitCovered (qty units i d : Nat) (pos : 0 < d) (enough : units * i ≤ qty * d) :
    -(qty : Int) ≤ -(units : Int) * i / (d : Int) := by
  rw [Int.le_ediv_iff_mul_le (Int.ofNat_lt.mpr pos), Int.neg_mul, Int.neg_mul]
  exact Int.neg_le_neg (Int.ofNat_le.mpr enough)

private theorem budgetDebt (p : PoolAsset) (c b : Int) (h : c ≤ b * p.borrowIndex / (ray : Int)) :
    withinBudget p c b 0 0 = true := by
  simp only [withinBudget, decide_eq_true_eq, Int.zero_mul, Int.neg_zero, Int.zero_ediv, Int.add_zero]
  exact h

private theorem budgetSenior (p : PoolAsset) (c s : Int)
    (h : c ≤ -s * p.seniorIndex / (ray : Int)) : withinBudget p c 0 s 0 = true := by
  simp only [withinBudget, decide_eq_true_eq, Int.zero_mul, Int.neg_zero, Int.zero_ediv,
    Int.add_zero, Int.zero_add]
  exact h

private theorem budgetJunior (p : PoolAsset) (c j : Int)
    (h : c ≤ -j * p.juniorIndex / (ray : Int)) : withinBudget p c 0 0 j = true := by
  simp only [withinBudget, decide_eq_true_eq, Int.zero_mul, Int.neg_zero, Int.zero_ediv, Int.zero_add]
  exact h

private theorem redeemPriced (s i d : Nat) :
    (divFloor (s*i) d : Int) ≤ -(-(s : Int)) * i / (d : Int) := by
  rw [Int.neg_neg]
  exact Int.le_refl _

/-- Local budget pricing accepts both sides of the public conversion rules,
including an inexact final payment. The usual funding and ownership guards
are still required. -/
theorem withinBudget_conversions (p : PoolAsset) (q s : Nat) (index : 0 < p.borrowIndex) :
    withinBudget p q (p.borrowUnits q) 0 0 = true ∧
    withinBudget p (-(p.repayCash s : Int)) (-(s : Int)) 0 0 = true ∧
    withinBudget p (-(q : Int)) 0 (p.mintShares false q) 0 = true ∧
    withinBudget p (-(q : Int)) 0 0 (p.mintShares true q) = true ∧
    withinBudget p (p.redeemCash false s) 0 (-(s : Int)) 0 = true ∧
    withinBudget p (p.redeemCash true s) 0 0 (-(s : Int)) = true := by
  refine ⟨budgetDebt p _ _ ?_, budgetDebt p _ _ (debitCovered _ _ _ _ ray_pos
    (divCeil_covers _ ray_pos)), budgetSenior p _ _ (debitCovered _ _ _ _ ray_pos
    (Nat.div_mul_le_self ..)), budgetJunior p _ _ (debitCovered _ _ _ _ ray_pos
    (Nat.div_mul_le_self ..)), budgetSenior p _ _ (redeemPriced s p.seniorIndex ray),
    budgetJunior p _ _ (redeemPriced s p.juniorIndex ray)⟩
  exact (Int.le_ediv_iff_mul_le (Int.ofNat_lt.mpr ray_pos)).mpr
    (Int.ofNat_le.mpr (divCeil_covers _ index))

variable {w n d : Nat}

/-- Any number of individually priced legs can settle simultaneously. The
pool need not order the legs or fund a transient prefix of the batch. -/
theorem withinBudget_netFlow (p : PoolAsset) (legs : List (BdlopLeg w n d))
    (c b s j : Fin w) (priced : ∀ l ∈ legs, withinBudget p (l.1 c) (l.1 b) (l.1 s) (l.1 j) = true) :
    withinBudget p (netFlow legs c) (netFlow legs b) (netFlow legs s) (netFlow legs j) = true := by
  induction legs with
  | nil =>
    simp only [netFlow, List.map_nil, List.sum_nil, withinBudget, Int.zero_mul, Int.neg_zero]
    decide
  | cons l ls ih =>
    exact withinBudget_add (priced l List.mem_cons_self)
      (ih fun r hr => priced r (List.mem_cons_of_mem _ hr))

/-- With no net change of debt or claims, no split-and-merge sequence can
extract cash. This statement also covers mixed-tranche, mixed-debt loops. -/
theorem withinBudget_roundTrip (p : PoolAsset) (legs : List (BdlopLeg w n d))
    (c b s j : Fin w) (priced : ∀ l ∈ legs, withinBudget p (l.1 c) (l.1 b) (l.1 s) (l.1 j) = true)
    (debt : netFlow legs b = 0) (senior : netFlow legs s = 0) (junior : netFlow legs j = 0) :
    netFlow legs c ≤ 0 := by
  have h := of_decide_eq_true (withinBudget_netFlow p legs c b s j priced)
  rw [debt, senior, junior] at h
  simp only [Int.zero_mul, Int.neg_zero, Int.zero_ediv, Int.add_zero] at h
  exact h

/-- The offset is zero for a receivable and ray − 1 for either liability.
For liabilities, reverse the endpoints so the signed delta prices a burn. -/
private theorem shiftFloor (old new i offset : Nat) :
    (((offset + old * i) / ray : Nat) : Int) +
      (((new : Int) - old) * i) / (ray : Int) ≤ (((offset + new * i) / ray : Nat) : Int) := by
  have h := rayFloor_add ((offset : Int) + (old : Int) * i) (((new : Int) - old) * i)
  rw [Int.sub_mul, Int.add_assoc, Int.add_comm ((old : Int) * i) (_ - _),
    Int.sub_add_cancel] at h
  rw [Int.sub_mul]
  exact h

/-- The change in the sum of the two liabilities cannot consume more than
the separately priced claims. Add the same reserve to both sides. -/
private theorem shiftLiabilities (p z : PoolAsset) (terms : frozenTerms p z = true) :
    (z.liabilities : Int) +
      ((((p.seniorShares : Int) - z.seniorShares) * p.seniorIndex) / (ray : Int) +
       (((p.juniorShares : Int) - z.juniorShares) * p.juniorIndex) / (ray : Int)) ≤ p.liabilities := by
  obtain ⟨_, hs, hj, hr⟩ := of_decide_eq_true terms
  change ((z.seniorDue : Int) + z.juniorDue + z.reserveBuffer) + _ ≤
    (p.seniorDue : Int) + p.juniorDue + p.reserveBuffer
  rw [← hr, Int.add_right_comm, pairColumns]
  apply Int.add_le_add_right
  unfold PoolAsset.seniorDue PoolAsset.juniorDue
  rw [← hs, ← hj]
  exact Int.add_le_add (shiftFloor _ _ _ (ray - 1)) (shiftFloor _ _ _ (ray - 1))

private theorem shiftReceivable (p z : PoolAsset) (terms : frozenTerms p z = true) :
    (p.receivable : Int) + (((z.scaledDebt : Int) - p.scaledDebt) * p.borrowIndex) / (ray : Int) ≤
      z.receivable := by
  have h := shiftFloor p.scaledDebt z.scaledDebt p.borrowIndex 0
  rw [Nat.zero_add, Nat.zero_add] at h
  unfold PoolAsset.receivable
  rw [← (of_decide_eq_true terms).1]
  exact h

/-- A batch preserves backing using only the old balance sheet, fixed quotes,
per-vault pricing and four signed column totals. No check of the successor's
solvency and no private account roster occur in these premises. -/
theorem batchBudget_solvent (p z : PoolAsset) (legs : List (BdlopLeg w n d)) (c b s j : Fin w)
    (initial : p.solvent) (terms : frozenTerms p z = true)
    (priced : ∀ l ∈ legs, withinBudget p (l.1 c) (l.1 b) (l.1 s) (l.1 j) = true)
    (cash : netFlow legs c = (p.idleCash : Int) - z.idleCash)
    (debt : netFlow legs b = (z.scaledDebt : Int) - p.scaledDebt)
    (senior : netFlow legs s = (z.seniorShares : Int) - p.seniorShares)
    (junior : netFlow legs j = (z.juniorShares : Int) - p.juniorShares) : z.solvent := by
  have h := of_decide_eq_true (withinBudget_netFlow p legs c b s j priced)
  rw [cash, debt, senior, junior, Int.neg_sub, Int.neg_sub] at h
  have old : (p.liabilities : Int) ≤ (p.idleCash : Int) + p.receivable := Int.ofNat_le.mpr initial
  have le := Int.le_trans (shiftLiabilities p z terms) (Int.le_trans old
    (Int.add_le_add_right (Int.le_add_of_sub_left_le h) (p.receivable : Int)))
  rw [Int.add_assoc (z.idleCash : Int), Int.add_comm _ (p.receivable : Int),
    ← Int.add_assoc (p.receivable : Int), ← Int.add_assoc (z.idleCash : Int)] at le
  apply Int.ofNat_le.mp
  exact Int.le_trans ((Int.add_le_add_iff_right _).mp le)
    (Int.add_le_add_left (shiftReceivable p z terms) _)

/-- Three simultaneous legs draw ten cash, deposit two senior and deposit
two junior. The batch ends at two-thirds utilization. The junior depositor
mints one share at 1.5, and borrowing one more unit for the same seven
debt shares fails. Reversing the debt costs eleven, so a closed loop loses
one unit even before accounting for gas or interest. -/
theorem batchBudget_witness :
    let p : PoolAsset := ⟨11, 0, 6, 3, 0, 3*ray/2, ray, 3*ray/2⟩
    let z := {p with idleCash := 5, scaledDebt := 7, seniorShares := 8, juniorShares := 4}
    let leg := fun (cash debt senior junior : Int) =>
      (((fun i => if i.val = 0 then cash else if i.val = 1 then debt else
        if i.val = 2 then senior else junior), fun _ _ => 0) : BdlopLeg 4 1 1)
    let ls := [leg 10 7 0 0, leg (-2) 0 2 0, leg (-2) 0 0 1]
    let loop := [leg 10 7 0 0, leg (-11) (-7) 0 0]
    let priced := fun (l : BdlopLeg 4 1 1) => withinBudget p (l.1 0) (l.1 1) (l.1 2) (l.1 3)
    p.solvent ∧ frozenTerms p z = true ∧
    (∀ l ∈ ls, priced l = true) ∧
    netFlow ls 0 = (p.idleCash : Int) - z.idleCash ∧
    netFlow ls 1 = (z.scaledDebt : Int) - p.scaledDebt ∧
    netFlow ls 2 = (z.seniorShares : Int) - p.seniorShares ∧
    netFlow ls 3 = (z.juniorShares : Int) - p.juniorShares ∧
    z.solvent ∧ 2 * z.idleCash = z.receivable ∧
    withinBudget p 11 7 0 0 = false ∧ withinBudget p (-1) 0 0 1 = false ∧
    (∀ l ∈ loop, priced l = true) ∧ netFlow loop 1 = 0 ∧ netFlow loop 2 = 0 ∧
    netFlow loop 3 = 0 ∧ netFlow loop 0 = -1 := by decide

/-- Replay a public draw from its actual quote through the batch theorem.
The reverse leg pays the rounded obligation, including the fractional carry. -/
theorem batchBudget_replay :
    let p : PoolAsset := ⟨11, 0, 6, 3, 0, 3*ray/2, ray, 3*ray/2⟩
    let s := p.borrowUnits 10
    let leg := fun (cash debt : Int) =>
      (((fun i => if i.val = 0 then cash else if i.val = 1 then debt else 0),
        fun _ _ => 0) : BdlopLeg 4 1 1)
    let draw := leg 10 s
    let loop := [draw, leg (-(p.repayCash s : Int)) (-(s : Int))]
    (p.borrow 10).solvent ∧
    withinBudget p (netFlow loop 0) (netFlow loop 1) (netFlow loop 2) (netFlow loop 3) = true ∧
    netFlow loop 0 ≤ 0 := by
  -- Inline the fixture so each theorem application is closed on its own.
  letI p : PoolAsset := ⟨11, 0, 6, 3, 0, 3*ray/2, ray, 3*ray/2⟩
  letI s := p.borrowUnits 10
  letI leg := fun (cash debt : Int) =>
    (((fun i => if i.val = 0 then cash else if i.val = 1 then debt else 0),
      fun _ _ => 0) : BdlopLeg 4 1 1)
  letI draw := leg 10 s
  letI loop := [draw, leg (-(p.repayCash s : Int)) (-(s : Int))]
  haveI quote := withinBudget_conversions p 10 s (by decide +revert)
  letI valid := fun (l : BdlopLeg 4 1 1) => withinBudget p (l.1 0) (l.1 1) (l.1 2) (l.1 3) = true
  haveI drawOk : ∀ l ∈ [draw], valid l := by
    intro l h
    rw [List.mem_singleton.mp h]
    exact quote.1
  haveI both : ∀ l ∈ loop, valid l := by
    intro l h
    rcases List.mem_cons.mp h with eq | tail
    · rw [eq]; exact quote.1
    · rw [List.mem_singleton.mp tail]; exact quote.2.1
  exact ⟨batchBudget_solvent p _ [draw] 0 1 2 3 (by decide +revert) rfl drawOk rfl (by
      change (s : Int) + 0 = ((0 + s : Nat) : Int) - 0
      rw [Nat.zero_add, Int.add_zero, Int.sub_zero]) rfl rfl,
    withinBudget_netFlow p loop 0 1 2 3 both,
    withinBudget_roundTrip p loop 0 1 2 3 both (by
      change (s : Int) + (-(s : Int) + 0) = 0
      rw [Int.add_zero, Int.add_right_neg]) rfl rfl⟩

end Aurora.Protocol.DreggFiSpine

end
