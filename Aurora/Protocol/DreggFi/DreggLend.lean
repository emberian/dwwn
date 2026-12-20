module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.DreggFi.VaultAndBdlop
public import Aurora.Protocol.DreggFi.TwoTick

set_option autoImplicit false

public section

namespace Aurora.Protocol.DreggFiSpine

open Aurora.Prelude
open Aurora.Protocol.CustodyAndDreggFi
open Aurora.Proof.LatticeBackends

/-! ## Private lending

The ledger fixes the complete account roster and verifies each old digest.
The host authenticates prices, weights, slots, frozen order keys and signatures
on this transition. A margin call is permission to clear, not a guarantee of
a bidder, a price, or full debt recovery. The reserve is *available cash*,
so the coverage test is deliberately stronger than including receivables. -/

structure LendPool (m k : Nat) where
  users : Fin k → Account m
  reserve : Account m

structure RiskMarks (m : Nat) where
  markPrice : Fin m → Nat
  ltvBps : Fin m → Nat
  now : Nat
  expirySlot : Nat

structure Liquidation (m k : Nat) where
  good : Fin m
  quote : Fin m
  slots : Nat
  grid : Nat
  orders : Fin k → FlowOrder
  cert : TwoTickCert
  fills : Fin k → Nat

inductive LendAction (m k : Nat) where
  | borrow (user : Fin k) (asset : Fin m) (qty : Nat)
  | repay (user : Fin k) (asset : Fin m) (qty : Nat)
  | fundYield (user : Fin k) (asset : Fin m) (qty : Nat)
  | pledge (user : Fin k) (asset : Fin m) (qty : Nat)
  | release (user : Fin k) (asset : Fin m) (qty : Nat)
  | liquidate (batch : Liquidation m k)
  | offset (user : Fin k) (asset : Fin m)

structure LendStep (m k n d : Nat) where
  marks : RiskMarks m
  action : LendAction m k
  signatures : Fin k → List Hash256
  reserveSignatures : List Hash256
  slack : Fin m → Nat
  masks : Fin (k+1) → Fin n → NegacyclicElem d
  debtMasks : Fin (k+k) → Fin n → NegacyclicElem d

section Lending
variable {κ m k n d : Nat}

@[expose] def weightedCollateral (collateral price weights : Fin m → Nat) :=
  finSumNat fun i => collateral i * price i * weights i

@[expose] def totalDebtValue (debt price : Fin m → Nat) :=
  finSumNat fun i => debt i * price i * 10000

@[expose] def liquidationEligible (collateral debt markPrice ltvBps : Fin m → Nat) : Bool :=
  decide (weightedCollateral collateral markPrice ltvBps < totalDebtValue debt markPrice)

theorem dreggLend_no_unliquidatable_bad_debt (s : Account m) (r : RiskMarks m)
    (underwater : weightedCollateral s.collateral r.markPrice r.ltvBps <
      totalDebtValue s.debt r.markPrice)
    (blocked : liquidationEligible s.collateral s.debt r.markPrice r.ltvBps = false) : False :=
  Bool.noConfusion ((decide_eq_true underwater).symm.trans blocked)

@[expose] def totalDebt (s : LendPool m k) (a : Fin m) :=
  ((List.finRange k).map fun i => (s.users i).debt a).sum

@[expose] def addAt (v : Fin m → Nat) (i : Fin m) (x : Nat) (j : Fin m) :=
  if j = i then v j + x else v j

@[expose] def subAt (v : Fin m → Nat) (i : Fin m) (x : Nat) (j : Fin m) :=
  if j = i then v j - x else v j

/-- Only actual sale proceeds reduce debt. Excess belongs to the debtor. -/
@[expose] def Liquidation.repaid (b : Liquidation m k) (s : LendPool m k) (i : Fin k) :=
  if (b.orders i).order.isBuy then 0
  else min ((s.users i).debt b.quote) (b.fills i * b.cert.priceTick)

@[expose] def liquidationResult (H : Compress) (s : LendPool m k) (b : Liquidation m k) :
    LendPool m k :=
  let users := fun i =>
    let u := s.users i
    let price := b.fills i * b.cert.priceTick
    if (b.orders i).order.isBuy then
      refresh H {u with cash := addAt (subAt u.cash b.quote price) b.good (b.fills i)}
    else
      refresh H {u with
        cash := addAt u.cash b.quote (price - b.repaid s i)
        debt := subAt u.debt b.quote (b.repaid s i)
        collateral := subAt u.collateral b.good (b.fills i)}
  let receipts := ((List.finRange k).map (b.repaid s)).sum
  ⟨users, refresh H {s.reserve with cash := addAt s.reserve.cash b.quote receipts}⟩

@[expose] def reserveChange (x y : Account m) (a : Fin m) : Int :=
  ((y.cash a + y.collateral a : Nat) : Int) - (x.cash a + x.collateral a : Nat)

/-- Incidence on the actual pool and vault balances, in each asset's own units. -/
@[expose] def ledgerDelta (s z : LendPool m k) (a : Fin m) : Int :=
  reserveChange s.reserve z.reserve a +
    ((List.finRange k).map fun i => reserveChange (s.users i) (z.users i) a).sum

/-- The reserve price of a forced sale is at least 95% of the marked ratio,
with no division or rounding of the ratio itself. -/
@[expose] def minLiquidationPriceFloorBps : Nat := 9500

/-- Ceil to the smallest whole unit. A single indivisible lot may cover
more than half the debt, but never permits adding a second such lot. -/
@[expose] def closeLimit (units : Nat) : Nat := (units + 1) / 2

@[expose] def saleWithinLimits (goodMark quoteMark collateral debt qty ask fill tick : Nat) : Bool :=
  decide (0 < goodMark ∧ 0 < quoteMark ∧ 0 < debt ∧ qty ≤ collateral ∧
    goodMark * minLiquidationPriceFloorBps ≤ ask * quoteMark * 10000 ∧
    qty ≤ closeLimit collateral ∧ qty * ask ≤ max (closeLimit debt) ask ∧
    fill * tick ≤ max (closeLimit debt) tick)

/-- A buyer signs its exact order. Foreclosure uses the standing recovery
quorum, so the debtor need not cooperate after a mark change. -/
@[expose] def checkLiquidation (H : Compress) (s : LendPool m k) (r : RiskMarks m)
    (signers : Fin k → List Hash256) (b : Liquidation m k) : Bool :=
  checkTwoTickClearing b.slots b.grid b.orders b.cert b.fills &&
  decide (b.good ≠ b.quote ∧ 0 < b.cert.volume ∧ 0 < b.cert.priceTick ∧
    (∀ a, ledgerDelta s (liquidationResult H s b) a = 0) ∧
    ∀ i, let u := s.users i
         let o := (b.orders i).order
         o.orderId = u.vault.vaultId ∧
         (0 < o.quantity →
           if o.isBuy then
             ownerAuthorized H u (signers i) = true ∧ o.quantity * o.limitPrice ≤ u.cash b.quote
           else u.vault.custody.authorizes (signers i) = true ∧
             u.vault.custody.programPda ∈ signers i ∧ u.vault.custody.peerOrRecoveryKey ∈ signers i ∧
             accountOk H u = true ∧
             liquidationEligible u.collateral u.debt r.markPrice r.ltvBps = true ∧
             saleWithinLimits (r.markPrice b.good) (r.markPrice b.quote) (u.collateral b.good)
               (u.debt b.quote) o.quantity o.limitPrice (b.fills i) b.cert.priceTick = true))

/-- Apply the order guard to the *executed* price and quantity. Even if the
operator and the delegated key both consent, the seller keeps the mark floor
and the cap on unit outflow and on gross proceeds at the clearing price. -/
theorem checkLiquidation.seller_protection {H : Compress} {s : LendPool m k}
    {r : RiskMarks m} {signers : Fin k → List Hash256} {b : Liquidation m k}
    (ok : checkLiquidation H s r signers b = true) (i : Fin k)
    (sell : (b.orders i).order.isBuy = false) (filled : 0 < b.fills i) :
    let u := s.users i
    u.vault.custody.programPda ∈ signers i ∧ u.vault.custody.peerOrRecoveryKey ∈ signers i ∧
    r.markPrice b.good * minLiquidationPriceFloorBps ≤ b.cert.priceTick * r.markPrice b.quote * 10000 ∧
    b.fills i ≤ closeLimit (u.collateral b.good) ∧
    b.fills i * b.cert.priceTick ≤ max (closeLimit (u.debt b.quote)) b.cert.priceTick := by
  obtain ⟨cleared, checked⟩ := Bool.and_eq_true_iff.mp ok
  have fillLe := Nat.le_trans (twoTick_rate cleared i) (Nat.min_le_left _ _)
  have pos := Nat.lt_of_lt_of_le filled fillLe
  have order := ((of_decide_eq_true checked).2.2.2.2 i).2 pos
  have limit := (((checkTwoTickClearing.facts cleared).2.2.2.2.2 i).2.2 filled).2
  simp only [sell, Bool.false_eq_true, ↓reduceIte] at limit order
  obtain ⟨_, pda, peer, _, _, guardSale⟩ := order
  obtain ⟨_, _, _, _, floorPrice, cap, _, capQuote⟩ := of_decide_eq_true guardSale
  exact ⟨pda, peer, Nat.le_trans floorPrice (Nat.mul_le_mul_right 10000
      (Nat.mul_le_mul_right _ limit)), Nat.le_trans fillLe cap, capQuote⟩

/-- A price of one for the audit's 100,000-to-one pair fails, even at a single
lot. At the exact price floor 42 lots fit the debt cap, 43 do not. -/
theorem liquidation_price_and_close_witness :
    saleWithinLimits 100000 1 100 8000001 1 1 1 1 = false ∧
    saleWithinLimits 100000 1 100 8000001 100 1 100 1 = false ∧
    saleWithinLimits 100000 1 100 8000001 42 95000 42 95000 = true ∧
    saleWithinLimits 100000 1 100 8000001 43 95000 43 95000 = false ∧
    saleWithinLimits 100000 1 100 8000001 42 95000 42 100000 = false ∧
    saleWithinLimits 1 1 100 1000 51 1 51 1 = false := by decide

theorem dreggLend_zeroBonus_liquidation_optimal (H : Compress) (s : LendPool m k)
    (r : RiskMarks m) (signers : Fin k → List Hash256) (b : Liquidation m k)
    (ok : checkLiquidation H s r signers b = true) :
    (∀ c f, checkTwoTickClearing b.slots b.grid b.orders c f = true → b.cert = c ∧ b.fills = f) ∧
    (∀ den x, RationalCompetitor b.slots b.orders den x →
      reportedSurplus b.orders x ≤ (den : Int) * reportedSurplus b.orders b.fills) ∧
    ((List.finRange k).map fun i => goodFlow (b.orders i) (b.fills i)).sum = 0 ∧
    ((List.finRange k).map fun i => quoteFlow b.cert (b.orders i) (b.fills i)).sum = 0 ∧
    (∀ a, ledgerDelta s (liquidationResult H s b) a = 0) ∧
    ∀ i, (b.orders i).order.isBuy = false →
      ((liquidationResult H s b).users i).cash b.quote + b.repaid s i =
        (s.users i).cash b.quote + b.fills i * b.cert.priceTick := by
  have clear := (Bool.and_eq_true_iff.mp ok).1
  obtain ⟨g,q⟩ := twoTick_conserves clear
  refine ⟨fun _ _ h => twoTick_unique_fills clear h, twoTick_maximal_surplus clear, g, q,
    (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2).2.2.2.1, ?_⟩
  intro i sell
  simp only [liquidationResult, sell, Bool.false_eq_true, ↓reduceIte, refresh, addAt,
    Liquidation.repaid, Nat.add_assoc, Nat.sub_add_cancel (Nat.min_le_right _ _)]

/-- A funded bilateral change. Withdrawing collateral or borrowing must
pass the *resulting* health test. Repayment remains possible underwater. -/
@[expose] def lendProposal (H : Compress) (s : LendPool m k) (op : LendStep m k n d) :
    Bool × LendPool m k :=
  let retail := fun (i : Fin k) (q : Nat) (funds : Bool) (u : Account m)
      (bank : Fin m → Nat) (risk : Bool) =>
    (funds && decide (0 < q) && ownerAuthorized H (s.users i) (op.signatures i) &&
      (!risk || !liquidationEligible u.collateral u.debt op.marks.markPrice op.marks.ltvBps),
      (⟨fun j => if j = i then refresh H u else s.users j,
        refresh H {s.reserve with cash := bank}⟩ : LendPool m k))
  let bank := s.reserve.cash
  match op.action with
  | .liquidate b =>
    (checkLiquidation H s op.marks op.signatures b, liquidationResult H s b)
  | .offset i a =>
    let u := s.users i
    let q := min (u.collateral a) (u.debt a)
    let next := refresh H {u with collateral := subAt u.collateral a q, debt := subAt u.debt a q}
    (decide (0 < q) && liquidationEligible u.collateral u.debt op.marks.markPrice op.marks.ltvBps,
      ⟨fun j => if j = i then next else s.users j,
        refresh H {s.reserve with cash := addAt bank a q}⟩)
  | .borrow i a q =>
    let u := s.users i
    retail i q (decide (q ≤ bank a))
      {u with cash := addAt u.cash a q, debt := addAt u.debt a q} (subAt bank a q) true
  | .repay i a q =>
    let u := s.users i
    retail i q (decide (q ≤ u.cash a ∧ q ≤ u.debt a))
      {u with cash := subAt u.cash a q, debt := subAt u.debt a q} (addAt bank a q) false
  | .fundYield i a q =>
    let u := s.users i
    retail i q (decide (q ≤ u.cash a)) {u with cash := subAt u.cash a q} (addAt bank a q) false
  | .pledge i a q =>
    let u := s.users i
    retail i q (decide (q ≤ u.cash a))
      {u with cash := subAt u.cash a q, collateral := addAt u.collateral a q} bank false
  | .release i a q =>
    let u := s.users i
    retail i q (decide (q ≤ u.collateral a))
      {u with cash := addAt u.cash a q, collateral := subAt u.collateral a q} bank true

/-- Paying into the reserve cannot require its owner's cooperation. All
paths still authenticate the opening, even those that only credit cash. -/
@[expose] def reserveAdmits (H : Compress) (s : LendPool m k) (op : LendStep m k n d) : Bool :=
  match op.action with
  | .repay .. | .offset .. | .liquidate .. => accountOk H s.reserve
  | .borrow .. | .fundYield .. | .pledge .. | .release .. => ownerAuthorized H s.reserve op.reserveSignatures

/-- Overlapping units can be extinguished at par without an auction or
bidder. The debtor receives no cash, and the same amount enters the reserve.
Market closure, stale roots and an invalid balance proof remain separate
reasons for the ledger to reject a proposal. -/
theorem dreggLend_offset_progress (H : Compress) (s : LendPool m k) (op : LendStep m k n d)
    (i : Fin k) (a : Fin m) (act : op.action = .offset i a)
    (underwater : weightedCollateral (s.users i).collateral op.marks.markPrice op.marks.ltvBps <
      totalDebtValue (s.users i).debt op.marks.markPrice)
    (posted : 0 < (s.users i).collateral a) (owed : 0 < (s.users i).debt a) :
    let u := s.users i
    let z := (lendProposal H s op).2
    let q := min (u.collateral a) (u.debt a)
    (lendProposal H s op).1 = true ∧ reserveAdmits H s op = accountOk H s.reserve ∧
    (z.users i).cash = u.cash ∧ z.reserve.cash a = s.reserve.cash a + q ∧
    (z.users i).collateral a + q = u.collateral a ∧
    (z.users i).debt a + q = u.debt a ∧ (z.users i).debt a < u.debt a ∧
    ((z.users i).debt a = 0 ∨ (z.users i).collateral a = 0) := by
  have pos := Nat.lt_min.mpr ⟨posted, owed⟩
  have yes : liquidationEligible (s.users i).collateral (s.users i).debt
      op.marks.markPrice op.marks.ltvBps = true := decide_eq_true underwater
  dsimp only
  rw [lendProposal, act, reserveAdmits, act]
  simp only [yes, decide_eq_true pos, Bool.true_and, ↓reduceIte, subAt, addAt, refresh]
  refine ⟨True.intro, True.intro, True.intro, True.intro, Nat.sub_add_cancel (Nat.min_le_left _ _),
    Nat.sub_add_cancel (Nat.min_le_right _ _), Nat.sub_lt owed pos, ?_⟩
  rcases Nat.le_total ((s.users i).collateral a) ((s.users i).debt a) with le | le
  · exact Or.inr (by rw [Nat.min_eq_left le, Nat.sub_self])
  · exact Or.inl (by rw [Nat.min_eq_right le, Nat.sub_self])

/-- Blinding witnesses are transient. Assets are never collapsed into a
single marked scalar in either balance check. -/
@[expose] def settlementLegs (s z : LendPool m k) (op : LendStep m k n d) :
    List (BdlopLeg m n d) :=
  (reserveChange s.reserve z.reserve, op.masks 0) ::
    (List.finRange k).map fun i => (reserveChange (s.users i) (z.users i), op.masks i.succ)

@[expose] def coverageLegs (z : LendPool m k) (op : LendStep m k n d) :
    List (BdlopLeg m n d) :=
  -- Split the funded amount into k independently blinded flow-capped legs.
  -- A single negative aggregate would spuriously impose a 64-bit *pool* cap.
  let chunk := flowCap
  let funding := fun (i : Fin k) (a : Fin m) =>
    min chunk (z.reserve.cash a - op.slack a - i.val * chunk)
  ((List.finRange k).map fun i => (fun a => -(funding i a : Int), op.debtMasks (i.castAdd k))) ++
    (List.finRange k).map fun i => (fun a => ((z.users i).debt a : Int), op.debtMasks (i.natAdd k))

@[expose] def checkLendArithmetic (H : Compress) (check : List (BdlopLeg m n d) → Bool)
    (s : LendPool m k) (op : LendStep m k n d) : Bool :=
  let p := lendProposal H s op
  let z := p.2
  p.1 && settleOpen op.marks.now op.marks.expirySlot &&
    reserveAdmits H s op &&
    decide ((s.reserve.vault.vaultId :: (List.finRange k).map fun i =>
      (s.users i).vault.vaultId).Nodup ∧
      (∀ i, accountOk H (s.users i) = true) ∧
      (∀ a, 0 < op.marks.markPrice a ∧ op.marks.ltvBps a ≤ 10000)) &&
    check (settlementLegs s z op) &&
    check (coverageLegs z op) &&
    decide (∀ a, totalDebt z a + op.slack a = z.reserve.cash a)

/-- Dimension-independent local arithmetic relation for circuit tests.
No public receiver or state transition accepts this alone. -/
@[expose] def checkLendOpeningRelation (H : Compress) (A : ModuleSisMatrix κ (m+n) d) (B : Nat)
    (s : LendPool m k) (op : LendStep m k n d) : Bool :=
  checkLendArithmetic H (checkBdlopOpening A B) s op

/-- Reject noncanonical openings before using their fixed-width hashes.
This relation is evaluated under authenticated roles and a frozen oracle. -/
@[expose] def LendPool.wire (s : LendPool m k) : Bool :=
  wireAccount s.reserve && (List.finRange k).all fun i => wireAccount (s.users i)

@[expose] def checkDreggLendStep (H : Compress) (A : ModuleSisMatrix κ (m+n) d) (B : Nat)
    (s : LendPool m k) (op : LendStep m k n d) : Bool :=
  (s.wire && (lendProposal H s op).2.wire &&
    decide (op.marks.expirySlot < 2^128 ∧ ∀ i, op.marks.markPrice i < 2^128)) &&
    checkLendArithmetic H (checkBdlopBatch A B) s op

theorem checkDreggLendStep.canonical (H : Compress) (A : ModuleSisMatrix κ (m+n) d)
    (B : Nat) (s : LendPool m k) (op : LendStep m k n d)
    (ok : checkDreggLendStep H A B s op = true) :
    s.wire = true ∧ (lendProposal H s op).2.wire = true ∧
    op.marks.expirySlot < 2^128 ∧ ∀ i, op.marks.markPrice i < 2^128 := by
  have h := (Bool.and_eq_true_iff.mp ok).1
  exact ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1,
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2,
    of_decide_eq_true (Bool.and_eq_true_iff.mp h).2⟩

/-- Acceptance enforces the shortness of every blinding polynomial, on both
the transfer batch and the independent proof of debt coverage. -/
theorem checkDreggLendStep.facts (H : Compress) (A : ModuleSisMatrix κ (m+n) d)
    (B : Nat) (s : LendPool m k) (op : LendStep m k n d)
    (ok : checkDreggLendStep H A B s op = true) :
    let z := (lendProposal H s op).2
    (lendProposal H s op).1 = true ∧ op.marks.now < op.marks.expirySlot ∧
    reserveAdmits H s op = true ∧
    (∀ a, totalDebt z a + op.slack a = z.reserve.cash a) ∧
    (∀ i, vecInfNorm (op.masks i) ≤ B) ∧ (∀ i, vecInfNorm (op.debtMasks i) ≤ B) := by
  replace ok := (Bool.and_eq_true_iff.mp ok).2
  simp only [checkLendArithmetic, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨valid,live⟩,reserve⟩,_⟩,transfers⟩,funds⟩,slack⟩ := ok
  refine ⟨valid, of_decide_eq_true live, reserve, slack, ?_, ?_⟩
  · have h := checkBdlopBatch.short A B _ transfers
    intro i
    cases i using Fin.cases with
    | zero => exact (of_decide_eq_true (h _ List.mem_cons_self)).1
    | succ i =>
      exact (of_decide_eq_true (h _ (List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)))).1
  · have h := checkBdlopBatch.short A B _ funds
    intro i
    induction i using Fin.addCases with
    | left j =>
      exact (of_decide_eq_true (h _ (List.mem_append_left _
        (List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩)))).1
    | right j =>
      exact (of_decide_eq_true (h _ (List.mem_append_right _
        (List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩)))).1

/-- Unconditional coverage by an exact private slack opening, even for a
degenerate matrix. The second conclusion is the binding reduction on the
actual delta of *all* inputs, including the pool vault. -/
theorem dreggLend_step_sound (H : Compress) (A : ModuleSisMatrix κ (m+n) d) (B : Nat)
    (s : LendPool m k) (op : LendStep m k n d)
    (ok : checkDreggLendStep H A B s op = true) :
    let z := (lendProposal H s op).2
    let legs := settlementLegs s z op
    (∀ a, totalDebt z a ≤ z.reserve.cash a) ∧
    ((∀ a, netFlow legs a = 0) ∨
      ∃ diff, IsModuleSisKernelSol qBdlop A (legs.length * flowCap) diff ∧ 2 * vecInfNorm diff < qBdlop) := by
  replace ok := (Bool.and_eq_true_iff.mp ok).2
  simp only [checkLendArithmetic, Bool.and_eq_true, decide_eq_true_eq] at ok
  refine ⟨fun a => Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (ok.2 a)), ?_⟩
  · rcases bdlop_batch_conservation_or_msis_collision A B _ ok.1.1.2 with h | h
    · exact .inl h
    · exact .inr ⟨_, h⟩

@[expose] def runLendSchedule (H : Compress) (A : ModuleSisMatrix κ (m+n) d) (B : Nat)
    (s : LendPool m k) (ops : List (LendStep m k n d)) :=
  ops.foldl (fun p op => if checkDreggLendStep H A B p op then (lendProposal H p op).2 else p) s

theorem dreggLend_hidden_pool_solvent_forever (H : Compress) (A : ModuleSisMatrix κ (m+n) d)
    (B : Nat) (s : LendPool m k) (ops : List (LendStep m k n d))
    (initial : ∀ a, totalDebt s a ≤ s.reserve.cash a) :
    let z := runLendSchedule H A B s ops
    ∀ a, totalDebt z a ≤ z.reserve.cash a := by
  induction ops generalizing s with
  | nil => exact initial
  | cons op ops ih =>
    unfold runLendSchedule
    rw [List.foldl_cons]
    split
    · next h => exact ih _ (dreggLend_step_sound H A B s op h).1
    · exact ih s initial


/-- The liquidation theorem applies on the actual accepted transition path. -/
theorem dreggLend_liquidation_gate (H : Compress) (A : ModuleSisMatrix κ (m+n) d)
    (B : Nat) (s : LendPool m k) (op : LendStep m k n d) (b : Liquidation m k)
    (ok : checkDreggLendStep H A B s op = true) (act : op.action = .liquidate b) :
    checkLiquidation H s op.marks op.signatures b = true ∧
    (lendProposal H s op).2 = liquidationResult H s b ∧
    ∀ den x, RationalCompetitor b.slots b.orders den x →
      reportedSurplus b.orders x ≤ (den : Int) * reportedSurplus b.orders b.fills := by
  replace ok := (Bool.and_eq_true_iff.mp ok).2
  simp only [checkLendArithmetic, Bool.and_eq_true, lendProposal, act] at ok
  have valid := ok.1.1.1.1.1.1
  exact ⟨valid, by rw [lendProposal, act], (dreggLend_zeroBonus_liquidation_optimal _ _ _ _ _ valid).2.1⟩

/-- Only this aggregate digest crosses the state boundary. No account vector,
leg commitment, debtor identifier or per-user liquidation threshold is returned. -/
@[expose] def lendRoot (H : Compress) (s : LendPool m k) : Hash256 :=
  (List.finRange k).foldl (fun acc i => H acc (commitBonsaiVault H (s.users i).vault))
    (H (H (natDigest H k) (natDigest H m)) (commitBonsaiVault H s.reserve.vault))

/-- The admission digest fixes every limit, rate, order key, pair and grid.
The assigned keys, rather than slot positions, settle ties. -/
@[expose] def actionDigest (H : Compress) (act : LendAction m k) : Hash256 :=
  let encode := fun (tag : UInt64) (ns : List Nat) =>
    ns.foldl (fun h x => H h (natDigest H x)) ⟨0x4c454e44,tag,0,0⟩
  match act with
  | .borrow i a q => encode 0 [i.val,a.val,q]
  | .repay i a q => encode 1 [i.val,a.val,q]
  | .offset i a => encode 7 [i.val,a.val]
  | .fundYield i a q => encode 2 [i.val,a.val,q]
  | .pledge i a q => encode 3 [i.val,a.val,q]
  | .release i a q => encode 4 [i.val,a.val,q]
  | .liquidate b =>
    (List.finRange k).foldl (fun acc i =>
      let o := (b.orders i).order
      H acc (H ⟨o.orderId,o.revenueCap,o.isBuy.toNat.toUInt64,0⟩
        (encode 6 [o.limitPrice,o.quantity,(b.orders i).maxRatePerSlot])))
      (encode 5 [b.good.val,b.quote.val,b.slots,b.grid,k])

/-- The adapter authenticates the signers for the exact old/new roots and
the oracle frame. Only their digest enters the statement. -/
@[expose] def lendFrame (H : Compress) (op : LendStep m k n d) : Hash256 :=
  let r := op.marks
  let keys := fun (xs : List Hash256) => xs.foldl H (natDigest H xs.length)
  let oracle := (List.finRange m).foldl (fun acc a =>
    H acc (H (natDigest H (r.markPrice a)) (natDigest H (r.ltvBps a))))
    (H (natDigest H r.now) (natDigest H r.expirySlot))
  H (H oracle (actionDigest H op.action)) ((List.finRange k).foldl (fun acc i => H acc (keys (op.signatures i)))
    (keys op.reserveSignatures))

end Lending

private theorem lendHealthAccept : (decide (4 ≤ 10) && decide (0 < 4) &&
        (!true || !liquidationEligible (m := 1) (fun _ => 8) (addAt (fun _ => 0) 0 4)
          (fun _ => 1) (fun _ => 5000))) = true := by decide

private theorem lendHealthReject : (decide (5 ≤ 10) && decide (0 < 5) &&
        (!true || !liquidationEligible (m := 1) (fun _ => 8) (addAt (fun _ => 0) 0 5)
          (fun _ => 1) (fun _ => 5000))) = false := by decide

/-- Four units borrowed against eight at 50% LTV. Equality is healthy.
One extra unit would fail even with a correctly adjusted reserve opening. -/
theorem lend_borrow_witness (H : Compress) :
    let keys : ThreeKeyCustody := ⟨⟨0,0,0,0⟩,⟨1,0,0,0⟩,⟨2,0,0,0⟩⟩
    let sigs := [keys.ownerKey,keys.peerOrRecoveryKey]
    let wallet := fun (id : UInt64) (cash posted : Nat) =>
      let v : BonsaiVault := ⟨id,keys,default,default,0,0,0,default⟩
      refresh H (⟨v,fun _ => cash,fun _ => posted,fun _ => 0,0,0,0⟩ : Account 1)
    let pool : LendPool 1 1 := ⟨fun _ => wallet 0 0 8, wallet 1 10 0⟩
    let A : ModuleSisMatrix 2 (1+1) 1 :=
      ⟨fun i j _ => if i.val = j.val then 1 else 2⟩
    let borrow := fun q => (⟨⟨fun _ => 1,fun _ => 5000,1,2⟩,
      .borrow 0 0 q,fun _ => sigs,sigs,fun _ => 10 - 2*q,
      fun _ _ _ => 1, fun _ _ _ => -1⟩ : LendStep 1 1 1 1)
    checkLendOpeningRelation H A 1 pool (borrow 4) = true ∧
    checkLendOpeningRelation H A 1 pool (borrow 5) = false ∧
    (lendProposal H pool (borrow 4)).2.reserve.cash 0 = 6 ∧
    checkDreggLendStep H A 1 pool (borrow 4) = false := by
  intro keys sigs wallet pool A borrow
  have valid : keys.valid = true := by
    rw [ThreeKeyCustody.valid, decide_eq_true_eq]
    exact ⟨fun e => absurd (congrArg Hash256.w0 e) (by decide : (0 : UInt64) ≠ 1),
      fun e => absurd (congrArg Hash256.w0 e) (by decide : (0 : UInt64) ≠ 2),
      fun e => absurd (congrArg Hash256.w0 e) (by decide : (1 : UInt64) ≠ 2)⟩
  have signed (id : UInt64) (cash posted : Nat) : ownerAuthorized H (wallet id cash posted) sigs = true := by
    rw [ownerAuthorized, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨accountOk_refresh _ _, (parties_quorum (wallet id cash posted).vault valid).2⟩,
      List.mem_cons_self⟩
  have ok : checkLendOpeningRelation H A 1 pool (borrow 4) = true := by
    simp only [checkLendOpeningRelation, checkLendArithmetic, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨?_, rfl⟩,signed 1 10 0⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simp only [lendProposal, borrow, pool, signed, Bool.and_true]
      dsimp +instances only [wallet, refresh]
      exact lendHealthAccept
    · exact ⟨show [(1 : UInt64),0].Nodup by decide, fun _ => accountOk_refresh _ _, fun _ => (show 0 < 1 ∧ 5000 ≤ 10000 by decide)⟩
    · rfl
    · rfl
    · intro a
      have ha : a = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a.isLt))
      subst a
      rfl
  refine ⟨ok, ?_, ?_⟩
  · have bad : (lendProposal H pool (borrow 5)).1 = false := by
      simp only [lendProposal, borrow, pool, signed, Bool.and_true]
      dsimp +instances only [wallet, refresh]
      exact lendHealthReject
    simp only [checkLendOpeningRelation, checkLendArithmetic, bad, Bool.false_and]
  · refine ⟨rfl, ?_⟩
    apply Bool.eq_false_iff.mpr
    intro accepts
    replace accepts := (Bool.and_eq_true_iff.mp accepts).2
    simp only [checkLendArithmetic, Bool.and_eq_true] at accepts
    have agg := (Bool.and_eq_true_iff.mp accepts.1.2).2
    have dim := (of_decide_eq_true (Bool.and_eq_true_iff.mp agg).1).2.2.1
    exact (by decide : ¬ 256 ≤ 1) dim

set_option maxRecDepth 2048 in
/-- Same-asset audit regression. Successful arithmetic admission requires
no signer on either side. The entire 80-unit debt is extinguished and the
former collateral appears exactly once, in the reserve. -/
theorem dreggLend_offset_witness (H : Compress) :
    let keys : ThreeKeyCustody := ⟨⟨0,0,0,0⟩,⟨1,0,0,0⟩,⟨2,0,0,0⟩⟩
    let wallet := fun (id : UInt64) (cash posted loan : Nat) =>
      let v : BonsaiVault := ⟨id,keys,default,default,0,0,0,default⟩
      refresh H (⟨v,fun _ => cash,fun _ => posted,fun _ => loan,0,0,0⟩ : Account 1)
    let pool : LendPool 1 1 := ⟨fun _ => wallet 0 0 100 80, wallet 1 80 0 0⟩
    let A : ModuleSisMatrix 2 (1+1) 1 :=
      ⟨fun i j _ => if i.val = j.val then 1 else 2⟩
    let op : LendStep 1 1 1 1 := ⟨⟨fun _ => 1,fun _ => 7000,1,2⟩,
      .offset 0 0,fun _ => [],[],fun _ => 160,fun _ _ _ => 1,fun _ _ _ => -1⟩
    let z := (lendProposal H pool op).2
    checkLendOpeningRelation H A 1 pool op = true ∧
    (z.users 0).debt 0 = 0 ∧ (z.users 0).collateral 0 = 20 ∧
    (z.users 0).cash 0 = 0 ∧ z.reserve.cash 0 = 160 := by
  intro keys wallet pool A op z
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  simp only [checkLendOpeningRelation, checkLendArithmetic, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨?_, rfl⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp only [lendProposal, op, pool, wallet, refresh]
    rfl
  · exact accountOk_refresh _ _
  · exact ⟨show [(1 : UInt64),0].Nodup by decide, fun _ => accountOk_refresh _ _,
      fun _ => (show 0 < 1 ∧ 7000 ≤ 10000 by decide)⟩
  · have legs : settlementLegs pool z op =
        ([(fun _ => 80, fun _ _ => 1),(fun _ => -80, fun _ _ => 1)] : List (BdlopLeg 1 1 1)) := by
      change [(reserveChange pool.reserve z.reserve, op.masks 0),
        (reserveChange (pool.users 0) (z.users 0), op.masks 1)] = _
      rw [List.cons.injEq]
      constructor
      · refine Prod.ext ?_ rfl
        funext i
        have h : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
        subst i
        rfl
      · apply congrArg (fun y => [y])
        refine Prod.ext ?_ rfl
        funext i
        have h : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
        subst i
        rfl
    rw [legs]
    unfold A
    decide
  · rfl
  · intro a
    have ha : a = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a.isLt))
    subst a
    rfl

/-- Reject the one-tick WBTC sale even on a forged below-market book with
otherwise admissible per-order quantities. -/
theorem checkLiquidation.reject_below_mark {m k : Nat} {H : Compress} {s : LendPool m k}
    {r : RiskMarks m} {signers : Fin k → List Hash256} {b : Liquidation m k} (i : Fin k)
    (sell : (b.orders i).order.isBuy = false) (filled : 0 < b.fills i)
    (mark : r.markPrice b.good = 100000) (unit : r.markPrice b.quote = 1)
    (cheap : b.cert.priceTick = 1) :
    checkLiquidation H s r signers b = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have price := (checkLiquidation.seller_protection ok i sell filled).2.2.1
  rw [mark,unit,cheap] at price
  exact (by decide : ¬ 100000 * minLiquidationPriceFloorBps ≤ 1 * 1 * 10000) price

end Aurora.Protocol.DreggFiSpine

end
