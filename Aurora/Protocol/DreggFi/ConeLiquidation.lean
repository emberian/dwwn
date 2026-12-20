module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.DreggFi.RiskCone
public import Aurora.Protocol.DreggFi.FractionalPool
public import Aurora.OS.Soonvar.LVarAndWheel

set_option autoImplicit false
set_option backward.match.sparseCases false

public section

namespace Aurora.Protocol.DreggFiSpine

open Aurora.Prelude
open Aurora.OS.Soonvar (SoonvarContract SoonvarState natMaxLattice ClockWheel
  sealBlindedPort settleOrSlashPendingCut validFillAction equalDigest_iff)

/-!
Liquidation has two independent events. An authenticated mark releases a
sell order. A funded auction can then execute it. Neither a gap nor an
empty book implies any particular price, liquidity or execution time.
As in Axient §§6 and 8, separate execution from absorption of a loss.
Here the executor receives no fraction of either the price or the lot.
-/

structure SoftDeleverageBand (m : Nat) where
  good : Fin m
  quote : Fin m
  crit : Int
  warn : Int
  maxRatePerSlot : Nat
  limitPrice : Nat
  deriving DecidableEq, Repr

inductive SalePhase where
  | quiet | soft | hard
  deriving DecidableEq, Repr

variable {m S n : Nat}

/-- A malformed cone must never be interpreted as a crash. -/
@[expose] def salePhase (c : RiskCone m S) (long short : Fin m → Nat)
    (b : SoftDeleverageBand m) : Option SalePhase :=
  if c.valid = true ∧ b.good ≠ b.quote ∧ 0 < b.maxRatePerSlot ∧ b.crit < b.warn then
    if coneHealthy c long short b.warn then some .quiet
    else if coneHealthy c long short b.crit || decide (1 < long b.good) then some .soft else some .hard
  else none

/-- The debt is already valued at the current borrow index. Floor
division makes the whole submitted quantity affordable at the signed ask,
allowing a single indivisible unit when even one unit exceeds half the debt. -/
@[expose] def offeredLots (lots debt ask : Nat) :=
  min lots (min (closeLimit lots) (max 1 (closeLimit debt / ask)))

/-- One slot. Even after a long absence the soft order has no catch-up
allowance. Only the final indivisible lot can trigger a full write-off.
The attested price floor still applies to this last unit. -/
@[expose] def saleOrder (id : UInt64) (b : SoftDeleverageBand m) (lots debt : Nat)
    (phase : SalePhase) : FlowOrder :=
  match phase with
  | .quiet => ⟨⟨0,0,false,id,0⟩,0⟩
  | .soft => ⟨⟨b.limitPrice,offeredLots lots debt b.limitPrice,false,id,0⟩,b.maxRatePerSlot⟩
  | .hard => ⟨⟨b.limitPrice,lots,false,id,0⟩,lots⟩

@[expose] def bandPayload (H : Compress) (id : UInt64) (b : SoftDeleverageBand m)
    (rate : Nat) : Hash256 :=
  let signed := fun v : Int => H ⟨(decide (v < 0)).toNat.toUInt64,0,0,0⟩ (natDigest H v.natAbs)
  let pair := fun a d => H (natDigest H a) (natDigest H d)
  H (H ⟨0x42414e44,id,0,0⟩ (natDigest H m))
    (H (pair b.good.val b.quote.val)
      (H (signed b.crit) (H (signed b.warn) (pair rate b.limitPrice))))

@[expose] def bandCommit (H : Compress) (id : UInt64) (b : SoftDeleverageBand m)
    (salt : Hash256) : Hash256 :=
  (sealBlindedPort H (bandPayload H id b b.maxRatePerSlot) salt 0x53454c4c).commitment

/-- Reconstruct the one-slot pending cut from the authenticated mandate.
The adapter escrows one keeper bond per scheduled attempt and authenticates
the program key, current account and oracle frame together. The bond is
returned on a successful opening and is separate from auction proceeds. -/
@[expose] def pendingBand (H : Compress) (c : RiskCone m S) (now : Nat)
    (u : Account m) (b : SoftDeleverageBand m) : SoonvarState Nat :=
  let contract : SoonvarContract Nat := {
    refineOk := fun q => decide (q = b.maxRatePerSlot ∧ 0 < q)
    payloadDigest := bandPayload H u.vault.vaultId b
    pinnedVk := u.vault.custody.programPda
    causalMinEra := u.lastSlot + 1
    openEra := now
    expiryEra := now + 1
    skewDelta := 0
    bounty := 0
    griefBond := 1
    blindedPort := ⟨u.vault.mandateDigest, 0x53454c4c⟩
    coupledLockHash := H (commitBonsaiVault H u.vault) (coneDigest H c)
    guardThreshold := b.maxRatePerSlot }
  ⟨contract, 0, false, .openPending, 0, 0, 1, 0, 0, 0⟩

@[expose] def openBand (H : Compress) (c : RiskCone m S) (now : Nat)
    (u : Account m) (b : SoftDeleverageBand m) (salt : Hash256) : SoonvarState Nat :=
  settleOrSlashPendingCut H natMaxLattice (ClockWheel.empty (Token := UInt64) now)
    (pendingBand H c now u b)
    (.fill b.maxRatePerSlot u.vault.custody.programPda
      (H (commitBonsaiVault H u.vault) (coneDigest H c)) salt)

theorem band_fires {H : Compress} {c : RiskCone m S} {now : Nat}
    {u : Account m} {b : SoftDeleverageBand m} {salt : Hash256}
    (fresh : u.lastSlot < now) (rate : 0 < b.maxRatePerSlot)
    (commit : u.vault.mandateDigest = bandCommit H u.vault.vaultId b salt) :
    let cut := openBand H c now u b salt
    cut.status = .filled ∧ cut.frozen = true ∧
      cut.currentBound = b.maxRatePerSlot ∧ cut.solverPayout = 1 := by
  have ok : validFillAction H natMaxLattice (ClockWheel.empty (Token := UInt64) now)
      (pendingBand H c now u b) b.maxRatePerSlot u.vault.custody.programPda
      (H (commitBonsaiVault H u.vault) (coneDigest H c)) salt = true := by
    simp only [validFillAction, pendingBand, Bool.and_eq_true, decide_eq_true_eq,
      equalDigest_iff, ClockWheel.empty, Aurora.OS.Soonvar.causalEpochMono,
      Aurora.OS.Soonvar.clockWheelExpired, Nat.mul_zero, Nat.add_zero, Bool.not_eq_true']
    have ge : natMaxLattice.le 0 b.maxRatePerSlot := natMaxLattice.bot_join _
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro,decide_eq_true ge⟩,rfl⟩,⟨Nat.zero_lt_one,True.intro⟩⟩,
      ⟨True.intro,rate⟩⟩,True.intro⟩,True.intro⟩,decide_eq_true (Nat.succ_le_of_lt fresh)⟩,
      decide_eq_true (Nat.le_refl now)⟩,decide_eq_false (Nat.not_succ_le_self now)⟩,commit.symm⟩
  simp only [openBand, settleOrSlashPendingCut, ok, ↓reduceIte]
  exact ⟨rfl,rfl,natMaxLattice.bot_join _,rfl⟩

/-- Release does not need a counterparty. It discloses no other orders. -/
@[expose] def releaseBand (H : Compress) (c : RiskCone m S) (now : Nat)
    (u : Account m) (b : SoftDeleverageBand m) (salt : Hash256)
    (long short : Fin m → Nat) : Option (SalePhase × FlowOrder) :=
  if u.lastSlot < now ∧ (openBand H c now u b salt).status = .filled then
    match salePhase c long short b with
    | some .soft => some (.soft, saleOrder u.vault.vaultId b (u.collateral b.good) (short b.quote) .soft)
    | some .hard => some (.hard, saleOrder u.vault.vaultId b (u.collateral b.good) (short b.quote) .hard)
    | _ => none
  else none

/-- At the lower boundary the release is still soft. At the upper
boundary the book receives nothing. -/
theorem softBand_releases {H : Compress} {c : RiskCone m S} {now : Nat}
    {u : Account m} {b : SoftDeleverageBand m} {salt : Hash256} {long short : Fin m → Nat}
    (fresh : u.lastSlot < now) (commit : u.vault.mandateDigest = bandCommit H u.vault.vaultId b salt)
    (terms : b.good ≠ b.quote ∧ 0 < b.maxRatePerSlot ∧ b.crit < b.warn)
    (lower : coneHealthy c long short b.crit = true)
    (upper : coneHealthy c long short b.warn = false) :
    let order := saleOrder u.vault.vaultId b (u.collateral b.good) (short b.quote) .soft
    releaseBand H c now u b salt long short = some (.soft, order) ∧
    order.cap 1 = min (offeredLots (u.collateral b.good) (short b.quote) b.limitPrice) b.maxRatePerSlot ∧
    order.order.isBuy = false ∧ order.order.limitPrice = b.limitPrice := by
  have fired := (band_fires (c := c) fresh terms.2.1 commit).1
  refine ⟨?_, ?_, rfl, rfl⟩
  · rw [releaseBand, ite_eq_left ⟨fresh, fired⟩, salePhase,
      ite_eq_left ⟨(coneHealthy_iff.mp lower).1, terms⟩, upper, lower]
    rfl
  · rw [FlowOrder.cap, Nat.mul_one]
    rfl

theorem gap_releases_full_lot {H : Compress} {c : RiskCone m S} {now : Nat}
    {u : Account m} {b : SoftDeleverageBand m} {salt : Hash256} {long short : Fin m → Nat}
    (fresh : u.lastSlot < now) (commit : u.vault.mandateDigest = bandCommit H u.vault.vaultId b salt)
    (terms : b.good ≠ b.quote ∧ 0 < b.maxRatePerSlot ∧ b.crit < b.warn)
    (valid : c.valid = true) (gap : coneHealthy c long short b.crit = false)
    (finalLot : long b.good ≤ 1) :
    let order := saleOrder u.vault.vaultId b (u.collateral b.good) (short b.quote) .hard
    releaseBand H c now u b salt long short = some (.hard, order) ∧
    order.cap 1 = u.collateral b.good := by
  have fired := (band_fires (c := c) fresh terms.2.1 commit).1
  have below : coneHealthy c long short b.warn = false := by
    apply Bool.eq_false_iff.mpr
    intro high
    have crit := coneHealthy_iff.mpr ⟨valid,
      fun s => Int.le_trans (Int.le_of_lt terms.2.2) ((coneHealthy_iff.mp high).2 s)⟩
    exact Bool.noConfusion (gap.symm.trans crit)
  refine ⟨?_, ?_⟩
  · rw [releaseBand, ite_eq_left ⟨fresh, fired⟩, salePhase,
      ite_eq_left ⟨valid, terms⟩, below, gap, decide_eq_false (Nat.not_lt_of_ge finalLot)]
    rfl
  · rw [FlowOrder.cap, Nat.mul_one]
    exact Nat.min_eq_left (Nat.le_refl _)


/-- No assumption on the number of lots or on having visited the warning
band. A jump below critical always releases a capped order. Only a final
unit is eligible for the write-off branch. -/
theorem gap_releases {H : Compress} {c : RiskCone m S} {now : Nat}
    {u : Account m} {b : SoftDeleverageBand m} {salt : Hash256} {long short : Fin m → Nat}
    (fresh : u.lastSlot < now) (commit : u.vault.mandateDigest = bandCommit H u.vault.vaultId b salt)
    (terms : b.good ≠ b.quote ∧ 0 < b.maxRatePerSlot ∧ b.crit < b.warn)
    (valid : c.valid = true) (gap : coneHealthy c long short b.crit = false) :
    let lots := u.collateral b.good
    let order := saleOrder u.vault.vaultId b lots (short b.quote)
    (long b.good ≤ 1 ∧ releaseBand H c now u b salt long short = some (.hard, order .hard) ∧
      (order .hard).cap 1 = lots) ∨
    (1 < long b.good ∧ releaseBand H c now u b salt long short = some (.soft, order .soft) ∧
      (order .soft).cap 1 ≤ min (closeLimit lots) b.maxRatePerSlot) := by
  intro lots order
  rcases Nat.lt_or_ge 1 (long b.good) with more | last
  · have below : coneHealthy c long short b.warn = false := by
      apply Bool.eq_false_iff.mpr
      intro high
      have h := coneHealthy_iff.mpr ⟨valid,fun i =>
        Int.le_trans (Int.le_of_lt terms.2.2) ((coneHealthy_iff.mp high).2 i)⟩
      exact Bool.noConfusion (gap.symm.trans h)
    have fired := (band_fires (c := c) fresh terms.2.1 commit).1
    refine .inr ⟨more,?_,?_⟩
    · rw [releaseBand,ite_eq_left ⟨fresh,fired⟩,salePhase,ite_eq_left ⟨valid,terms⟩,
        below,gap,decide_eq_true more]
      rfl
    · rw [FlowOrder.cap,Nat.mul_one]
      exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _)
        (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)),Nat.min_le_right _ _⟩
  · exact .inl ⟨last,gap_releases_full_lot fresh commit terms valid gap last⟩

/-- The adapter fixes the full book, signer set, slot and escrow for each
bid. Only the seller's account is opened here. The other side of each
fill must settle atomically against its pre-funded reservation. -/
structure ConeSale (m n : Nat) where
  band : SoftDeleverageBand m
  salt : Hash256
  signers : List Hash256
  grid : Nat
  book : Fin n → FlowOrder
  cert : TwoTickCert
  fills : Fin n → Nat
  seller : Fin n

@[expose] def ConeSale.proceeds (x : ConeSale m n) :=
  x.fills x.seller * x.cert.priceTick

/-- The caller values any further pledged share and strip inventory at
the same authenticated indices. Free wallet cash is outside this lien. -/
@[expose] def saleLong (u : Account m) (extraLong : Fin m → Nat) (a : Fin m) :=
  u.collateral a + extraLong a

@[expose] def saleShort (pool : SharePoolHeader m) (u : Account m) (a : Fin m) :=
  (pool a).repayCash (u.debt a)

namespace ConeSale
variable (x : ConeSale m n)

@[expose] def soft (c : RiskCone m S) (pool : SharePoolHeader m) (u : Account m)
    (extraLong : Fin m → Nat) :=
  coneHealthy c (saleLong u extraLong) (saleShort pool u) x.band.crit ||
    decide (1 < saleLong u extraLong x.band.good)

/-- Burn only the scaled units the sale funds. A final foreclosure
retires the whole lien, including the unpaid part. -/
@[expose] def units (p : PoolAsset) (u : Account m) (isSoft : Bool) :=
  if isSoft then min (u.debt x.band.quote) (divFloor (x.proceeds * ray) p.borrowIndex)
  else u.debt x.band.quote

@[expose] def paid (p : PoolAsset) (u : Account m) (isSoft : Bool) :=
  if isSoft then p.repayCash (x.units p u true)
  else min (p.repayCash (u.debt x.band.quote)) x.proceeds

@[expose] def action (p : PoolAsset) (u : Account m) (isSoft : Bool) : CashAction :=
  if isSoft then .repay (x.units p u true)
  else .foreclose (u.debt x.band.quote) (x.paid p u false)

@[expose] def returned (H : Compress) (now : Nat) (u : Account m)
    (p : PoolAsset) (isSoft : Bool) : Account m :=
  refresh H {u with
    lastSlot := now
    cash := addAt u.cash x.band.quote (x.proceeds - x.paid p u isSoft)
    collateral := subAt u.collateral x.band.good (x.fills x.seller)
    debt := subAt u.debt x.band.quote (x.units p u isSoft)}

/-- An underfunded final sale requires exhaustion of this collateral
and all other pledged assets. Multi-lien liquidation must first resolve
competing liens. A partial fill cannot write off the residual debt. -/
@[expose] def allowLoss (u : Account m) (extraLong : Fin m → Nat) : Bool :=
  decide (x.fills x.seller = u.collateral x.band.good ∧
    ∀ a, (a ≠ x.band.good → u.collateral a = 0) ∧ extraLong a = 0 ∧
      (a ≠ x.band.quote → u.debt a = 0))

/-- Both close limits apply to the entire submitted quantity. The
signed ask must cover the collateral at 95% of the gross ask ratio in
*every* attested scenario, even when the stressed bid has fallen to zero. -/
@[expose] def saleBounded (c : RiskCone m S) (pool : SharePoolHeader m) (u : Account m) :=
  let g := x.band.good
  let q := x.band.quote
  let o := x.book x.seller
  decide (u.vault.custody.programPda ∈ x.signers ∧ u.vault.custody.peerOrRecoveryKey ∈ x.signers ∧
    ∀ j, saleWithinLimits ((c.vertex j).ask g) ((c.vertex j).ask q)
      (u.collateral g) ((pool q).repayCash (u.debt q))
      o.order.quantity o.order.limitPrice (x.fills x.seller) x.cert.priceTick = true)

@[expose] def accepted (H : Compress) (c : RiskCone m S) (pool : SharePoolHeader m)
    (now : Nat) (u : Account m) (extraLong : Fin m → Nat) : Bool :=
  let s := x.soft c pool u extraLong
  let p := pool x.band.quote
  decide (accountOk H u = true ∧ u.vault.custody.authorizes x.signers = true ∧
    releaseBand H c now u x.band x.salt (saleLong u extraLong) (saleShort pool u) =
      some (if s then .soft else .hard, x.book x.seller) ∧
    checkTwoTickClearing 1 x.grid x.book x.cert x.fills = true ∧
    (∀ j, j ≠ x.seller → (x.book j).order.isBuy = true) ∧
    0 < x.fills x.seller ∧ 0 < x.cert.priceTick ∧ 0 < p.borrowIndex ∧
    x.saleBounded c pool u = true ∧
    (s = true ∨ p.repayCash (u.debt x.band.quote) ≤ x.proceeds ∨
      x.allowLoss u extraLong = true))

end ConeSale

@[expose] def clearConeSale (H : Compress) (c : RiskCone m S) (pool : SharePoolHeader m)
    (now : Nat) (u : Account m) (extraLong : Fin m → Nat) (x : ConeSale m n) :
    Option (Account m × PoolAsset) :=
  let s := x.soft c pool u extraLong
  let p := pool x.band.quote
  if x.accepted H c pool now u extraLong then
    (p.step (x.action p u s)).map (fun z => (x.returned H now u p s, z))
  else none

section Settlement
variable {H : Compress} {c : RiskCone m S} {pool : SharePoolHeader m} {now : Nat}
  {u v : Account m} {extraLong : Fin m → Nat} {x : ConeSale m n} {z : PoolAsset}

theorem clearConeSale.facts (ok : clearConeSale H c pool now u extraLong x = some (v,z)) :
    let s := x.soft c pool u extraLong
    let p := pool x.band.quote
    x.accepted H c pool now u extraLong = true ∧
    p.step (x.action p u s) = some z ∧ v = x.returned H now u p s := by
  unfold clearConeSale at ok
  dsimp only at ok
  split at ok
  · next accepted =>
    obtain ⟨w, step, eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    exact ⟨accepted,step,rfl⟩
  · cases ok

theorem clearConeSale_price (ok : clearConeSale H c pool now u extraLong x = some (v,z)) (j : Fin S) :
    let a := x.band.good
    let q := x.band.quote
    let debt := (pool q).repayCash (u.debt q)
    (c.vertex j).ask a * minLiquidationPriceFloorBps ≤
      (x.book x.seller).order.limitPrice * (c.vertex j).ask q * 10000 ∧
    (x.book x.seller).order.quantity ≤ closeLimit (u.collateral a) ∧
    (x.book x.seller).order.quantity * (x.book x.seller).order.limitPrice ≤
      max (closeLimit debt) (x.book x.seller).order.limitPrice ∧
    x.fills x.seller ≤ closeLimit (u.collateral a) ∧
    x.proceeds ≤ max (closeLimit debt) x.cert.priceTick := by
  have facts := of_decide_eq_true (clearConeSale.facts ok).1
  have bounded := of_decide_eq_true facts.2.2.2.2.2.2.2.2.1
  obtain ⟨_,_,_,_,price,limit,quote,gross⟩ := of_decide_eq_true (bounded.2.2 j)
  have qty := Nat.le_trans (twoTick_rate facts.2.2.2.1 x.seller) (Nat.min_le_left _ _)
  exact ⟨price, limit, quote, Nat.le_trans qty limit, gross⟩

/-- The realized uniform payment covers the same floor as the ask. -/
theorem clearConeSale_execution_floor (ok : clearConeSale H c pool now u extraLong x = some (v,z))
    (j : Fin S) :
    (c.vertex j).ask x.band.good * minLiquidationPriceFloorBps ≤
      x.cert.priceTick * (c.vertex j).ask x.band.quote * 10000 := by
  have facts := of_decide_eq_true (clearConeSale.facts ok).1
  have order := facts.2.2.1
  have sell : (x.book x.seller).order.isBuy = false := by
    unfold releaseBand at order
    split at order
    · split at order
      · rw [← (Prod.mk.inj (Option.some.inj order)).2]; rfl
      · rw [← (Prod.mk.inj (Option.some.inj order)).2]; rfl
      · cases order
    · cases order
  have limit := (((checkTwoTickClearing.facts facts.2.2.2.1).2.2.2.2.2 x.seller).2.2
    facts.2.2.2.2.2.1).2
  rw [sell, ite_eq_right Bool.false_ne_true] at limit
  exact Nat.le_trans (clearConeSale_price ok j).1
    (Nat.mul_le_mul_right 10000 (Nat.mul_le_mul_right _ limit))

theorem clearConeSale_solvent (initial : (pool x.band.quote).solvent)
    (ok : clearConeSale H c pool now u extraLong x = some (v,z)) :
    z.solvent :=
  dreggLend_fractional_balance_sheet_solvent initial (clearConeSale.facts ok).2.1

theorem clearConeSale_eligible (ok : clearConeSale H c pool now u extraLong x = some (v,z)) :
    u.vault.mandateDigest = bandCommit H u.vault.vaultId x.band x.salt ∧
    c.valid = true ∧ x.band.good ≠ x.band.quote ∧ 0 < x.band.maxRatePerSlot ∧
    x.band.crit < x.band.warn ∧
    coneHealthy c (saleLong u extraLong) (saleShort pool u) x.band.warn = false := by
  have released := (of_decide_eq_true (clearConeSale.facts ok).1).2.2.1
  unfold releaseBand at released
  split at released
  · next live =>
    have fired := live.2
    have allowed : validFillAction H natMaxLattice (ClockWheel.empty (Token := UInt64) now)
        (pendingBand H c now u x.band) x.band.maxRatePerSlot u.vault.custody.programPda
        (H (commitBonsaiVault H u.vault) (coneDigest H c)) x.salt = true := by
      apply Decidable.byContradiction
      intro denied
      have denied := Bool.eq_false_iff.mpr denied
      simp only [openBand, settleOrSlashPendingCut, denied, Bool.false_eq_true, ↓reduceIte] at fired
      cases fired
    have sealed := (equalDigest_iff _ _).mp (Bool.and_eq_true_iff.mp allowed).2
    refine ⟨sealed.symm, ?_⟩
    if terms : c.valid = true ∧ x.band.good ≠ x.band.quote ∧ 0 < x.band.maxRatePerSlot ∧
        x.band.crit < x.band.warn then
      refine ⟨terms.1,terms.2.1,terms.2.2.1,terms.2.2.2,?_⟩
      apply Bool.eq_false_iff.mpr
      intro healthy
      rw [salePhase, ite_eq_left terms, ite_eq_left healthy] at released
      cases released
    else
      rw [salePhase, ite_eq_right terms] at released
      cases released
  · cases released

theorem clearConeSale_market (ok : clearConeSale H c pool now u extraLong x = some (v,z)) :
    u.vault.custody.authorizes x.signers = true ∧
    checkTwoTickClearing 1 x.grid x.book x.cert x.fills = true ∧
    (∀ cert fills, checkTwoTickClearing 1 x.grid x.book cert fills = true →
      x.cert = cert ∧ x.fills = fills) ∧
    ∀ den y, RationalCompetitor 1 x.book den y →
      reportedSurplus x.book y ≤ (den : Int) * reportedSurplus x.book x.fills := by
  have facts := of_decide_eq_true (clearConeSale.facts ok).1
  have clearing := facts.2.2.2.1
  exact ⟨facts.2.1, clearing, fun _ _ other => twoTick_unique_fills clearing other,
    twoTick_maximal_surplus clearing⟩

theorem clearConeSale_no_replay (ok : clearConeSale H c pool now u extraLong x = some (v,z)) :
    u.lastSlot < now ∧ v.lastSlot = now ∧
    ∀ (next : SharePoolHeader m) (marks : RiskCone m S) (more : Fin m → Nat)
      (y : ConeSale m n), clearConeSale H marks next now v more y = none := by
  obtain ⟨accepted,_,out⟩ := clearConeSale.facts ok
  have released := (of_decide_eq_true accepted).2.2.1
  have time : v.lastSlot = now := by rw [out]; rfl
  refine ⟨?_,time,?_⟩
  · unfold releaseBand at released
    split at released
    · next live => exact live.1
    · cases released
  · intro next marks more y
    have no : y.accepted H marks next now v more = false := by
      apply Bool.eq_false_iff.mpr
      intro bad
      have again := (of_decide_eq_true bad).2.2.1
      rw [releaseBand, time, ite_eq_right (fun h => Nat.lt_irrefl now h.1)] at again
      cases again
    rw [clearConeSale]
    simp only [no, Bool.false_eq_true, ↓reduceIte]

/-- Both branches pay the exact uniform price. The seller keeps every
unit left after the rounded repayment. No liquidation bonus is debited. -/
theorem clearConeSale_zero_bonus (ok : clearConeSale H c pool now u extraLong x = some (v,z)) :
    let s := x.soft c pool u extraLong
    let p := pool x.band.quote
    let q := x.band.quote
    let a := x.band.good
    v.cash q + x.paid p u s = u.cash q + x.fills x.seller * x.cert.priceTick ∧
    v.collateral a + x.fills x.seller = u.collateral a ∧
    v.debt q + x.units p u s = u.debt q ∧
    z.idleCash = p.idleCash + x.paid p u s := by
  obtain ⟨accepted,step,out⟩ := clearConeSale.facts ok
  have facts := of_decide_eq_true accepted
  have order := facts.2.2.1
  have sold := Nat.le_trans (twoTick_rate facts.2.2.2.1 x.seller) (Nat.min_le_left _ _)
  have lots : (x.book x.seller).order.quantity ≤ u.collateral x.band.good := by
    unfold releaseBand at order
    split at order
    · split at order
      · rw [← (Prod.mk.inj (Option.some.inj order)).2]
        exact Nat.min_le_left _ _
      · rw [← (Prod.mk.inj (Option.some.inj order)).2]
        exact Nat.le_refl _
      · cases order
    · cases order
  have cap := Nat.le_trans sold lots
  let p := pool x.band.quote
  let s := x.soft c pool u extraLong
  have paid : x.paid p u s ≤ x.proceeds := by
    cases s
    · exact Nat.min_le_right _ _
    · apply (divCeil_le_iff ray_pos).mpr
      exact Nat.le_trans (Nat.mul_le_mul_right p.borrowIndex (Nat.min_le_right _ _))
        (Nat.div_mul_le_self _ _)
  have units : x.units p u s ≤ u.debt x.band.quote := by
    cases s
    · exact Nat.le_refl _
    · exact Nat.min_le_left _ _
  dsimp only
  rw [out]
  refine ⟨?_,?_,?_,?_⟩
  · simp only [ConeSale.returned,refresh,addAt,↓reduceIte]
    change u.cash x.band.quote + (x.proceeds - x.paid p u s) + x.paid p u s =
      u.cash x.band.quote + x.proceeds
    rw [Nat.add_assoc, Nat.sub_add_cancel paid]
  · simp only [ConeSale.returned, refresh, subAt, ↓reduceIte, Nat.sub_add_cancel cap]
  · simp only [ConeSale.returned, refresh, subAt, ↓reduceIte]
    exact Nat.sub_add_cancel units
  · change p.step (x.action p u s) = some z at step
    change z.idleCash = p.idleCash + x.paid p u s
    cases hs : s <;> rw [hs, ConeSale.action] at step
    · change p.step (.foreclose _ _) = some z at step
      rw [PoolAsset.step] at step
      split at step
      · cases step; rfl
      · cases step
    · change p.step (.repay _) = some z at step
      rw [PoolAsset.step] at step
      split at step
      · cases step; rfl
      · cases step

theorem softDeleverageBound (ok : clearConeSale H c pool now u extraLong x = some (v,z))
    (soft : x.soft c pool u extraLong = true) :
    x.fills x.seller ≤ min (u.collateral x.band.good) x.band.maxRatePerSlot ∧
    x.band.limitPrice ≤ x.cert.priceTick ∧
    v.debt x.band.quote < u.debt x.band.quote := by
  obtain ⟨accepted,step,_⟩ := clearConeSale.facts ok
  have facts := of_decide_eq_true accepted
  have order := facts.2.2.1
  rw [soft, ite_eq_left rfl] at order
  have sell : x.book x.seller = saleOrder u.vault.vaultId x.band (u.collateral x.band.good)
      (saleShort pool u x.band.quote) .soft := by
    unfold releaseBand at order
    split at order
    · split at order
      · exact (Prod.mk.inj (Option.some.inj order)).2.symm
      · cases order
      · cases order
    · cases order
  have clear := facts.2.2.2.1
  have cap := twoTick_rate clear x.seller
  rw [sell, Nat.mul_one] at cap
  have atPrice := (((checkTwoTickClearing.facts clear).2.2.2.2.2 x.seller).2.2
    facts.2.2.2.2.2.1).2
  rw [sell, saleOrder, ite_eq_right (by decide : ¬false = true)] at atPrice
  have limited : x.fills x.seller ≤ min (u.collateral x.band.good) x.band.maxRatePerSlot :=
    Nat.le_min.mpr ⟨Nat.le_trans (Nat.le_trans cap (Nat.min_le_left _ _)) (Nat.min_le_left _ _),
      Nat.le_trans cap (Nat.min_le_right _ _)⟩
  refine ⟨limited, atPrice, ?_⟩
  have debt := (clearConeSale_zero_bonus ok).2.2.1
  rw [soft] at debt step
  rw [ConeSale.action, ite_eq_left rfl, PoolAsset.step] at step
  split at step
  · next good =>
    exact Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right good.1) debt
  · cases step

/-- Gap close-out, including rounding on both sides of the book. Any
shortfall is the change in aggregate floor-valued debt less proceeds.
The target claims are clipped in priority order. Whole-index remainders
go to the reserve, so the sum of actual claims and reserve stays exact. -/
theorem hardForeclosure_waterfall_exact
    (ok : clearConeSale H c pool now u extraLong x = some (v,z))
    (gap : x.soft c pool u extraLong = false) :
    let p := pool x.band.quote
    let q := x.band.quote
    let debt := u.debt q
    let paid := min (p.repayCash debt) x.proceeds
    v.debt q = 0 ∧ v.cash q + paid = u.cash q + x.fills x.seller * x.cert.priceTick ∧
    (x.proceeds < p.repayCash debt → x.allowLoss u extraLong = true) ∧
    z = p.foreclose debt paid ∧
    z.liabilities = p.surviving debt paid + p.gain debt paid ∧
    z.seniorDue ≤ p.seniorTarget debt paid ∧ z.juniorDue ≤ p.juniorTarget debt paid ∧
    (p.loss debt paid ≤ p.reserveBuffer + p.juniorDue →
      z.seniorIndex = p.seniorIndex ∧ z.seniorDue = p.seniorDue) := by
  obtain ⟨accepted,step,out⟩ := clearConeSale.facts ok
  have protection := (of_decide_eq_true accepted).2.2.2.2.2.2.2.2.2
  have paid := (clearConeSale_zero_bonus ok).1
  rw [gap] at step out protection paid
  rw [ConeSale.action, ite_eq_right (by decide : ¬false = true), PoolAsset.step] at step
  split at step
  · cases step
    obtain ⟨all,senior,junior⟩ := foreclosure_exact (pool x.band.quote)
      (u.debt x.band.quote) (x.paid (pool x.band.quote) u false)
    refine ⟨?_,paid,?_,rfl,all,senior,junior,
      senior_tranche_insulated_up_to_junior_plus_buffer _ _ _⟩
    · rw [out]
      change subAt u.debt x.band.quote (u.debt x.band.quote) x.band.quote = 0
      rw [subAt, ite_eq_left rfl, Nat.sub_self]
    · intro low
      rcases protection with impossible | enough | exhausted
      · cases impossible
      · exact False.elim (Nat.not_le_of_gt low enough)
      · exact exhausted
  · cases step

end Settlement

namespace LiquidationExample

@[expose] def band : SoftDeleverageBand 2 := ⟨0,1,0,3,1,1⟩

@[expose] def cone : RiskCone 2 1 :=
  ⟨fun _ => ⟨fun _ => 1, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩⟩

@[expose] def pool : SharePoolHeader 2 := fun _ => ⟨2,5,3,3,1,ray,ray,ray⟩

@[expose] def keys : ThreeKeyCustody := ⟨⟨0,0,0,0⟩,⟨1,0,0,0⟩,⟨2,0,0,0⟩⟩

@[expose] def wallet (H : Compress) (debt : Nat) : Account 2 :=
  let v : BonsaiVault := ⟨0,keys,bandCommit H 0 band default,default,0,0,0,default⟩
  refresh H ⟨v,fun _ => 0,fun a => if a.val = 0 then (if debt = 5 then 1 else 3) else 0,
    fun a => if a.val = 1 then debt else 0,0,0,0⟩

@[expose] def sale (phase : SalePhase) (amount : Nat) : ConeSale 2 2 :=
  ⟨band,default,[keys.programPda,keys.peerOrRecoveryKey],2,
    fun i => if i.val = 0 then saleOrder 0 band (if phase = .hard then 1 else 3)
      (if phase = .hard then 5 else 2) phase
             else ⟨⟨1,amount,true,1,0⟩,amount⟩,
    ⟨1,1,amount,2⟩,fun _ => amount,0⟩

/-- Even a deeply undercollateralized account must sell in capped lots
until the last unit, which still clears at the signed reservation price. -/
theorem gap_final_limit :
    let hard := {band with limitPrice := 3}
    let one := fun a : Fin 2 => if a.val = 0 then 1 else 0
    let debt := fun a : Fin 2 => if a.val = 1 then 5 else 0
    salePhase cone one debt hard = some .hard ∧
    (saleOrder 0 hard 1 5 .hard).order.limitPrice = 3 ∧
    salePhase cone (fun a => 3 * one a) debt hard = some .soft ∧
    (saleOrder 0 {hard with maxRatePerSlot := 100} 3 12 .soft).cap 1 = 2 ∧
    (saleOrder 0 {hard with maxRatePerSlot := 100} 100 5 .soft).order.quantity = 1 ∧
    ((pool 1).foreclose 5 3).juniorDue = 2 ∧
    ((pool 1).foreclose 5 3).seniorDue = 3 ∧
    ((pool 1).foreclose 5 3).reserveBuffer = 0 := by decide

/-- A soft sale burns one unit. Selling the last atom at a gap charges
the remaining claim shortfall first to reserve and junior capital. -/
theorem band_and_gap_witness (H : Compress) :
    let extra := fun _ : Fin 2 => 0
    let advance := fun debt => clearConeSale H cone pool 1 (wallet H debt) extra
    (pool 1).solvent ∧
    advance 2 (sale .soft 1) = some
      ((sale .soft 1).returned H 1 (wallet H 2) (pool 1) true, (pool 1).repay 1) ∧
    advance 5 (sale .hard 1) = some
      ((sale .hard 1).returned H 1 (wallet H 5) (pool 1) false, (pool 1).foreclose 5 1) ∧
    ((pool 1).foreclose 5 1).juniorDue = 0 ∧
    ((pool 1).foreclose 5 1).seniorDue = 3 ∧
    ((pool 1).foreclose 5 1).reserveBuffer = 0 ∧
    advance 5 (sale .hard 3) = none := by
  intro extra advance
  have auth : keys.authorizes [keys.programPda,keys.peerOrRecoveryKey] = true := by
    rw [ThreeKeyCustody.authorizes, Bool.and_eq_true, ThreeKeyCustody.valid, decide_eq_true_eq,
      decide_eq_true_eq]
    exact ⟨⟨fun e => absurd (congrArg Hash256.w0 e) (by decide : (0 : UInt64) ≠ 1),
      fun e => absurd (congrArg Hash256.w0 e) (by decide : (0 : UInt64) ≠ 2),
      fun e => absurd (congrArg Hash256.w0 e) (by decide : (1 : UInt64) ≠ 2)⟩,
      .inr ⟨List.mem_cons_self,.inr (List.mem_cons_of_mem _ List.mem_cons_self)⟩⟩
  have inBand : (sale .soft 1).soft cone pool (wallet H 2) extra = true := by
    change (sale .soft 1).soft cone pool (wallet (fun a _ => a) 2) (fun _ => 0) = true
    decide
  have below : (sale .hard 1).soft cone pool (wallet H 5) extra = false := by
    change (sale .hard 1).soft cone pool (wallet (fun a _ => a) 5) (fun _ => 0) = false
    decide
  have soft : (sale .soft 1).accepted H cone pool 1 (wallet H 2) extra = true := by
    apply decide_eq_true
    refine ⟨accountOk_refresh _ _, auth, ?_, ?_, by decide, by decide,
      by decide, by decide, ?_, .inl ?_⟩
    · rw [inBand,ite_eq_left rfl]
      have below : coneHealthy cone (saleLong (wallet H 2) extra)
          (saleShort pool (wallet H 2)) band.warn = false := by
        change coneHealthy cone (saleLong (wallet (fun a _ => a) 2) (fun _ => 0))
          (saleShort pool (wallet (fun a _ => a) 2)) band.warn = false
        decide
      have opened := (softBand_releases (H := H) (c := cone) (now := 1) (u := wallet H 2)
        (b := band) (salt := default) (long := saleLong (wallet H 2) extra)
        (short := saleShort pool (wallet H 2)) Nat.zero_lt_one rfl (by decide) (by
          change coneHealthy cone (saleLong (wallet (fun a _ => a) 2) (fun _ => 0))
            (saleShort pool (wallet (fun a _ => a) 2)) band.crit = true
          decide) below).1
      have eq : saleShort pool (wallet H 2) band.quote = 2 := by
        change (pool 1).repayCash 2 = 2
        decide
      rw [eq] at opened
      exact opened
    · rfl
    · apply decide_eq_true
      exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
        fun _ => (show saleWithinLimits 1 1 3 ((pool 1).repayCash 2) 1 1 1 1 = true by decide)⟩
    · exact inBand
  have gap : (sale .hard 1).accepted H cone pool 1 (wallet H 5) extra = true := by
    apply decide_eq_true
    refine ⟨accountOk_refresh _ _, auth, ?_, ?_, by decide, by decide,
      by decide, by decide, ?_, .inr (.inr rfl)⟩
    · rw [below,ite_eq_right Bool.false_ne_true]
      exact (gap_releases_full_lot (H := H) (c := cone) (now := 1) (u := wallet H 5)
        (b := band) (salt := default) (long := saleLong (wallet H 5) extra)
        (short := saleShort pool (wallet H 5)) Nat.zero_lt_one rfl (by decide)
          (by decide) (by
            change coneHealthy cone (saleLong (wallet (fun a _ => a) 5) (fun _ => 0))
              (saleShort pool (wallet (fun a _ => a) 5)) band.crit = false
            decide) (Nat.le_refl 1)).1
    · rfl
    · apply decide_eq_true
      exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
        fun _ => (show saleWithinLimits 1 1 1 ((pool 1).repayCash 5) 1 1 1 1 = true by decide)⟩
  refine ⟨by decide,?_,?_,by decide,by decide,by decide,?_⟩
  · unfold advance clearConeSale
    dsimp only
    rw [ite_eq_left soft, inBand]
    rfl
  · unfold advance clearConeSale
    dsimp only
    rw [ite_eq_left gap, below]
    have act : (sale .hard 1).action (pool 1) (wallet H 5) false = .foreclose 5 1 := by
      unfold ConeSale.action
      rw [ite_eq_right Bool.false_ne_true]
      have paid : (sale .hard 1).paid (pool 1) (wallet H 5) false = 1 := by
        rw [ConeSale.paid, ite_eq_right Bool.false_ne_true]
        exact Nat.min_eq_right (by decide : 1 ≤ (pool 1).repayCash 5)
      rw [paid]
      rfl
    rw [show (sale .hard 1).band.quote = 1 from rfl, act]
    rfl
  · have reject : (sale .hard 3).accepted H cone pool 1 (wallet H 5) extra = false := by
      apply Bool.eq_false_iff.mpr
      intro ok
      have cap := twoTick_rate (of_decide_eq_true ok).2.2.2.1 0
      exact absurd (show 3 ≤ 1 from cap) (by decide)
    unfold advance clearConeSale
    rw [ite_eq_right (Bool.eq_false_iff.mp reject)]

end LiquidationExample

end Aurora.Protocol.DreggFiSpine

end
