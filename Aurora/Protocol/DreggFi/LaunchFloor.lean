module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.DreggFi.Harberger
public import Aurora.Protocol.DreggFi.FractionalPool

set_option autoImplicit false

public section

namespace Aurora.Protocol.DreggFiSpine

open Aurora.Prelude
open Aurora.Protocol.CustodyAndDreggFi
open Aurora.Proof.LatticeBackends

/-! ## Segregated launch reserve

Unburned launch tokens are the only claimants of a dedicated, fully funded
DreggLend reserve. The payment asset is a senior share. Its exact claim
per token is the reserve share count divided by outstanding tokens. Only
sold units exist. At clearing the seed and the full sale proceeds move out
of LaunchState.reserve and into this dedicated senior account. The same
holder-only redemption routine is used in either representation. This
guarantee is denominated in shares. Their external exchange rate may fall.

This adapter consumes *paid* interest and the manager's paid rent for the
floor's LP position (Adams et al., am-AMM §2). The ledger fixes the active
lease and authenticates slots and transaction signatures. No forecasts of
future rent, unrealized LP marks, or defaultable loans enter redemption value. -/

/-- A stale launch price can dilute accrued interest. Compare before division. -/
@[expose] def floorMintOk (value supply minted hardCap price qty : Nat) : Bool :=
  decide (0 < qty ∧ minted + qty ≤ hardCap ∧ value ≤ price * supply)

private theorem floorQuote_cross {v c w d : Nat} (scale : Nat)
    (hc : 0 < c) (hd : 0 < d) (h : v * d ≤ w * c) :
    floorQuote scale v c ≤ floorQuote scale w d := by
  apply (Nat.le_div_iff_mul_le hd).mpr
  apply Nat.le_of_mul_le_mul_right _ hc
  calc
    _ = floorQuote scale v c * c * d := Nat.mul_right_comm _ _ _
    _ ≤ scale * v * d := Nat.mul_le_mul_right d (Nat.div_mul_le_self _ _)
    _ ≤ scale * w * c := by
      rw [Nat.mul_assoc, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ h

private theorem floorQuote_mint {v c p : Nat} (scale x : Nat) (hc : 0 < c)
    (price : v ≤ p * c) :
    floorQuote scale v c ≤ floorQuote scale (v + x * p) (c + x) := by
  apply floorQuote_cross scale hc (Nat.lt_of_lt_of_le hc (Nat.le_add_right _ _))
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm v x, Nat.mul_assoc x]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left x price) _

/-- Rounding down a burn leaves at least the pro-rata backing for survivors. -/
theorem floorQuote_burn {v c x : Nat} (scale : Nat) (live : x < c) :
    floorQuote scale v c ≤ floorQuote scale (v - floorQuote x v c) (c - x) := by
  apply floorQuote_cross scale (Nat.lt_of_le_of_lt (Nat.zero_le _) live) (Nat.sub_pos_of_lt live)
  rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_comm v x]
  exact Nat.sub_le_sub_left (Nat.div_mul_le_self _ _) _

/-- The backing stores no wallet snapshot. Attach the current venue for
settlement and erase that reference before storing the backing again. -/
structure FloorState (m n : Nat) (V M : Type) where
  venue : V
  senior : Account m
  price : Nat
  market : M
  terms : LeaseTerms
  lease : LeaseState n
  closingQuote : Nat × Nat

abbrev FloorLaunch (m n : Nat) := FloorState m n (LaunchState m n) PoolAsset
abbrev FloorBacking (m n : Nat) := FloorState m n Unit Unit

@[expose] def FloorState.attach {m n : Nat} {V M W P : Type}
    (s : FloorState m n V M) (v : W) (market : P) : FloorState m n W P :=
  ⟨v,s.senior,s.price,market,s.terms,s.lease,s.closingQuote⟩

inductive FloorAction (m n p d : Nat) where
  | mint (qty : Fin n → Nat) (sigs : Fin n → List Hash256)
  | subscribe (qty : Fin n → Nat) (sigs : Fin n → List Hash256)
  | trade (ask bid : Fin n) (qty cost : Nat) (sigs : List Hash256)
  | interest (rateRay : Nat) (op : LendStep m n p d)
  | accrue (borrowBump seniorBump juniorBump : Nat)
  | rent (msg : LeaseAction n)
  | burn (i : Fin n) (qty : Nat) (sigs : List Hash256)

section
variable {m n p d κ : Nat} (H : Compress) (t : LaunchTerms m n)

@[expose] def FloorLaunch.pool (s : FloorLaunch m n) : LendPool m n :=
  ⟨s.venue.wallets, s.senior⟩

@[expose] def FloorLaunch.supply (s : FloorLaunch m n) : Nat :=
  s.venue.minted - s.venue.burned

@[expose] def floorValue (s : FloorLaunch m n) : ShareAmount := s.senior.cash t.payment

/-- At zero supply there are no claims. Keep the final pre-burn quote for
comparisons across retirement. No further action can revive a retired series. -/
@[expose] def intrinsicFloor (scale : Nat) (s : FloorLaunch m n) : Nat :=
  if 0 < s.supply then floorQuote scale (floorValue t s) s.supply
  else floorQuote scale s.closingQuote.1 s.closingQuote.2

@[expose] def floorCash (s : FloorLaunch m n) : Nat :=
  leaseTotal s.lease + floorValue t s + finSumNat (fun i => (s.venue.wallets i).cash t.payment)

/-- Only spendable launch tokens count. No debt or collateral in this new
asset is admissible in the closed launch venue. -/
@[expose] def floorLedgerOk (s : FloorLaunch m n) : Bool :=
  decide (s.venue.raised = true ∧ s.venue.reserve = 0 ∧ s.market.solvent ∧
    0 < s.market.seniorIndex ∧ floorCash t s ≤ s.market.seniorShares ∧
    wireAccount s.senior = true ∧ (∀ i, wireAccount (s.venue.wallets i) = true) ∧
    t.good ≠ t.payment ∧ s.venue.burned ≤ s.venue.minted ∧
    finSumNat (fun i => (s.venue.wallets i).cash t.good) = s.supply ∧
    (∀ i, (s.venue.wallets i).collateral t.good = 0 ∧ (s.venue.wallets i).debt t.good = 0) ∧
    (s.senior.vault.vaultId :: (List.finRange n).map fun i =>
      (s.venue.wallets i).vault.vaultId).Nodup)

/-- Transfer locked cash once, at the uniform auction price. The new
program-owned compartment starts empty and has no other withdrawal API.
The adapter supplies separate prepaid manager balances in the same share asset. -/
@[expose] def attachFloorReserve (s z : LaunchState m n) (c : TwoTickCert)
    (bank : Account m) (market : PoolAsset) (terms : LeaseTerms) (deposits : Fin n → ShareAmount) :
    Option (FloorLaunch m n) :=
    let reserve := refresh H {bank with cash := addAt bank.cash t.payment z.reserve}
    let u : FloorLaunch m n :=
      ⟨{z with reserve := 0}, reserve, c.priceTick, market, terms, startLease terms deposits 0, (0,0)⟩
    if 0 < u.supply ∧ z.minted ≤ t.hardCap ∧ accountOk H bank = true ∧
        (∀ i, wireAccount (s.wallets i) = true) ∧
        (∀ a, bank.cash a = 0 ∧ bank.collateral a = 0 ∧ bank.debt a = 0) ∧
        floorLedgerOk t u = true ∧ leaseTermsOk terms = true then some u
    else none

@[expose] def openFloorLaunch (now : Nat) (s : LaunchState m n) (orders : Fin n → FlowOrder)
    (salts : Fin n → Hash256) (c : TwoTickCert) (f : Fin n → Nat)
    (bank : Account m) (market : PoolAsset) (terms : LeaseTerms) (deposits : Fin n → ShareAmount) :
    Option (FloorLaunch m n) :=
  match clearLaunch H t now s orders salts c f with
  | none => none
  | some z =>
    attachFloorReserve H t s z c bank market terms deposits

theorem openFloorLaunch_funded {now : Nat} {s : LaunchState m n} {orders : Fin n → FlowOrder}
    {salts : Fin n → Hash256} {c : TwoTickCert} {f : Fin n → Nat} {bank : Account m}
    {market : PoolAsset} {terms : LeaseTerms} {deposits : Fin n → ShareAmount} {u : FloorLaunch m n}
    (ok : openFloorLaunch H t now s orders salts c f bank market terms deposits = some u) :
    checkTwoTickClearing (t.clearAt - t.bidEnd) t.grid orders c f = true ∧
    u.venue.minted ≤ t.hardCap ∧ floorLedgerOk t u = true ∧ 0 < u.supply ∧
    floorValue t u = t.floorReserve + c.volume * c.priceTick ∧
    ∃ z, clearLaunch H t now s orders salts c f = some z ∧
      poolReserve t u.venue + floorValue t u = poolReserve t z := by
  unfold openFloorLaunch at ok
  cases clear : clearLaunch H t now s orders salts c f with
  | none => rw [clear] at ok; cases ok
  | some z =>
    rw [clear] at ok
    dsimp only [attachFloorReserve] at ok
    split at ok
    · next h =>
      cases ok
      obtain ⟨live,cap,_,_,empty,ledger,_⟩ := h
      have funded := launch_cutoff H t clear
      refine ⟨funded.1,cap,ledger,live,?_,z,rfl,?_⟩
      · simp only [floorValue, refresh, addAt, ↓reduceIte, (empty t.payment).1, Nat.zero_add]
        exact funded.2.2.2.1
      · simp only [floorValue, poolReserve, refresh, addAt, ↓reduceIte, (empty t.payment).1, Nat.zero_add]
    · cases ok

/-- When the book is extended, all subscribers receive the same fraction
of their previous position at the same frozen auction price. There is no
first-come right to the remaining cap. -/
@[expose] def mintFloor (s : FloorLaunch m n) (q : Fin n → Nat)
    (sigs : Fin n → List Hash256) : Option (FloorLaunch m n) :=
  let x := finSumNat q
  if floorMintOk (floorValue t s) s.supply s.venue.minted t.hardCap s.price x = true ∧
      ∀ i, q i * s.supply = (s.venue.wallets i).cash t.good * x ∧
        q i * s.price ≤ (s.venue.wallets i).cash t.payment ∧
        (0 < q i → ownerAuthorized H (s.venue.wallets i) (sigs i) = true) then
    let wallets := fun i =>
      let u := s.venue.wallets i
      refresh H {u with cash := addAt (subAt u.cash t.payment (q i * s.price)) t.good (q i)}
    some {s with
      venue := {s.venue with wallets, minted := s.venue.minted + x}
      senior := refresh H {s.senior with cash := addAt s.senior.cash t.payment (x * s.price)}}
  else none

/-- The launch is the sole LP in this lease. Sweep each slot's actual rebate
into reserve cash and remove it from the lease ledger in the same step. -/
@[expose] def floorRent (s : FloorLaunch m n) (msg : LeaseAction n) : FloorLaunch m n :=
  let z := leaseStep s.terms s.lease msg.bid msg.quote
  {s with lease := {z with lpAssets := s.lease.lpAssets}
          senior := refresh H {s.senior with
            cash := addAt s.senior.cash t.payment (seatRent s.lease.active)}}

theorem floorRent_paid (s : FloorLaunch m n) (msg : LeaseAction n) :
    let z := floorRent H t s msg
    floorValue t z = floorValue t s + seatRent s.lease.active ∧
    leaseTotal z.lease + seatRent s.lease.active = leaseTotal s.lease ∧
    floorCash t z = floorCash t s := by
  let z := floorRent H t s msg
  have paid : leaseTotal z.lease + seatRent s.lease.active = leaseTotal s.lease := by
    rw [← amAmm_rent_conserved s.terms s.lease msg.bid msg.quote]
    unfold leaseTotal
    rw [Nat.add_assoc]
    rfl
  have cash : floorValue t z = floorValue t s + seatRent s.lease.active :=
    by simp only [z, floorRent, floorValue, refresh, addAt, ↓reduceIte]
  refine ⟨cash,paid,?_⟩
  change floorCash t z = _
  rw [floorCash, floorCash, cash, ← Nat.add_assoc, Nat.add_right_comm _ _ (seatRent s.lease.active), paid]
  rfl

variable (A : ModuleSisMatrix κ (m+p) d) (B : Nat)

/-- The interest base includes all past paid yield. The distribution is
accepted only through a funded, authenticated DreggLend transfer. -/
@[expose] def fundFloor (s : FloorLaunch m n) (r : Nat)
    (op : LendStep m n p d) : Option (FloorLaunch m n) :=
  match op.action with
  | .fundYield _ a q =>
    if a = t.payment ∧ q = divFloor (floorValue t s * r) ray ∧
        checkDreggLendStep H A B s.pool op = true then
      let z := (lendProposal H s.pool op).2
      some {s with venue := {s.venue with wallets := z.users}, senior := z.reserve}
    else none
  | .borrow .. => none
  | .repay .. => none
  | .pledge .. => none
  | .release .. => none
  | .liquidate .. => none
  | .offset .. => none

theorem fundFloor_exact {s z : FloorLaunch m n} {r : Nat} {op : LendStep m n p d}
    (ok : fundFloor H t A B s r op = some z) :
    checkDreggLendStep H A B s.pool op = true ∧
    z.venue.minted = s.venue.minted ∧ z.supply = s.supply ∧ z.market = s.market ∧
    floorValue t z = floorValue t s + divFloor (floorValue t s * r) ray ∧
    ∀ a, totalDebt z.pool a ≤ z.senior.cash a := by
  unfold fundFloor at ok
  cases act : op.action <;> rw [act] at ok <;> dsimp only at ok
  case borrow | repay | pledge | release | liquidate | offset => cases ok
  case fundYield i a q =>
    split at ok
    · next h =>
      cases ok
      obtain ⟨rfl,rfl,check⟩ := h
      refine ⟨check,rfl,rfl,rfl,?_,(dreggLend_step_sound _ _ _ _ _ check).1⟩
      simp only [floorValue, lendProposal, act, FloorLaunch.pool, refresh, addAt, ↓reduceIte]
    · cases ok

@[expose] def burnFloor (s : FloorLaunch m n) (i : Fin n) (x : Nat)
    (sigs : List Hash256) : Option (FloorLaunch m n) :=
  (redeemLaunch H t {s.venue with reserve := floorValue t s} i x sigs).map fun z =>
    let reserve := refresh H {s.senior with cash := fun a =>
      if a = t.payment then z.reserve else s.senior.cash a}
    {s with
      venue := {z with reserve := 0}
      senior := reserve
      closingQuote := (floorValue t s, s.supply)}

/-- Every payment comes from segregated cash. Neither issuer cooperation
nor an external buyer is needed at redemption. -/
theorem burnFloor_exact {s z : FloorLaunch m n} {i : Fin n} {x : Nat} {sigs : List Hash256}
    (ok : burnFloor H t s i x sigs = some z) :
    let due := x * floorValue t s / s.supply
    z.supply + x = s.supply ∧
    (z.venue.wallets i).cash t.good + x = (s.venue.wallets i).cash t.good ∧
    (z.venue.wallets i).cash t.payment = (s.venue.wallets i).cash t.payment + due ∧
    floorValue t z + due = floorValue t s ∧ (x = s.supply → floorValue t z = 0) := by
  obtain ⟨u,step,eq⟩ := Option.map_eq_some_iff.mp ok
  cases eq
  obtain ⟨_,supply,goods,payment,value,last,_⟩ := redeemLaunch_exact H t step
  refine ⟨supply,goods,payment,?_,?_⟩
  · simp only [floorValue, refresh, ↓reduceIte]
    exact value
  · simp only [floorValue, refresh, ↓reduceIte]
    exact last

/-- An optional follow-on subscription is repriced to the least integral
price that still covers the current floor. All holders must opt in. -/
@[expose] def nextSubscription (s : FloorLaunch m n) : FloorLaunch m n :=
  {s with price := max s.price (divCeil (floorValue t s) s.supply)}

/-- Bilateral secondary transfer. The reserve is absent from both legs. -/
@[expose] def floorSwap (s : FloorLaunch m n) (ask bid : Fin n) (x cost : Nat)
    (keys : List Hash256) : Option (Fin n → Account m) :=
  let a := s.venue.wallets ask
  let b := s.venue.wallets bid
  if ask ≠ bid ∧ t.good ≠ t.payment ∧ 0 < x ∧ x ≤ a.cash t.good ∧
      0 < cost ∧ cost ≤ b.cash t.payment ∧ ownerAuthorized H a keys = true ∧
      ownerAuthorized H b keys = true then
    some fun i =>
      if i = ask then refresh H {a with cash := addAt (subAt a.cash t.good x) t.payment cost}
      else if i = bid then refresh H {b with cash := addAt (subAt b.cash t.payment cost) t.good x}
      else s.venue.wallets i
  else none

/-- Only the segregated balance earns the redemption claim. In particular,
the issuer need not keep a second copy of the seed after the sweep. -/
@[expose] def floorMove (s : FloorLaunch m n) : FloorAction m n p d → Option (FloorLaunch m n)
  | .mint q sigs => mintFloor H t s q sigs
  | .subscribe q sigs => mintFloor H t (nextSubscription t s) q sigs
  | .trade ask bid qty cost sigs =>
    (floorSwap H t s ask bid qty cost sigs).map fun w => {s with venue := {s.venue with wallets := w}}
  | .interest r op => fundFloor H t A B s r op
  | .accrue b sr jr =>
      (s.market.step (.accrue b sr jr)).map fun pool => {s with market := pool}
  | .rent msg => some (floorRent H t s msg)
  | .burn i qty sigs => burnFloor H t s i qty sigs

/-- Rejected updates are inert. The independent balance checks include
the manager's deposits and the issuer. There is no price postcondition. -/
@[expose] def commitFloor (s : FloorLaunch m n) (a : FloorAction m n p d) : Option (FloorLaunch m n) :=
  if 0 < s.supply then
    match floorMove H t A B s a with
    | some z => if floorLedgerOk t z = true ∧ floorCash t z = floorCash t s then some z else none
    | none => none
  else none

@[expose] def floorStep (s : FloorLaunch m n) (a : FloorAction m n p d) : FloorLaunch m n :=
  (commitFloor H t A B s a).getD s

@[expose] def floorSchedule (s : FloorLaunch m n) (ops : List (FloorAction m n p d)) :=
  ops.foldl (floorStep H t A B) s

private theorem mintFloor_safe (scale : Nat) {s z : FloorLaunch m n}
    {q : Fin n → Nat} {sigs : Fin n → List Hash256} (live : 0 < s.supply)
    (ok : mintFloor H t s q sigs = some z) :
    z.venue.minted ≤ t.hardCap ∧ s.market.seniorIndex ≤ z.market.seniorIndex ∧
    intrinsicFloor t scale s ≤ intrinsicFloor t scale z := by
  unfold mintFloor at ok
  dsimp only at ok
  split at ok
  · next h =>
    cases ok
    obtain ⟨_,cap,price⟩ := of_decide_eq_true h.1
    refine ⟨cap,Nat.le_refl _,?_⟩
    have grow := floorQuote_mint scale (finSumNat q) live price
    have pos : 0 < s.venue.minted - s.venue.burned + finSumNat q :=
      Nat.lt_of_lt_of_le live (Nat.le_add_right _ _)
    have supply : s.venue.minted + finSumNat q - s.venue.burned = s.supply + finSumNat q :=
      Nat.sub_add_comm (Nat.le_of_lt (Nat.lt_of_sub_pos live))
    rw [intrinsicFloor, ite_eq_left live, intrinsicFloor]
    simp only [FloorLaunch.supply, supply, pos, ↓reduceIte, floorValue, refresh, addAt]
    exact grow
  · cases ok

private theorem burnFloor_safe (scale : Nat) {s z : FloorLaunch m n}
    {i : Fin n} {x : Nat} {sigs : List Hash256} (live : 0 < s.supply)
    (ok : burnFloor H t s i x sigs = some z) :
    z.venue.minted = s.venue.minted ∧ s.market.seniorIndex ≤ z.market.seniorIndex ∧
    intrinsicFloor t scale s ≤ intrinsicFloor t scale z := by
  obtain ⟨u,step,eq⟩ := Option.map_eq_some_iff.mp ok
  cases eq
  obtain ⟨same,_,_,_,_,_,le⟩ := redeemLaunch_exact H t step
  refine ⟨same,Nat.le_refl _,?_⟩
  rw [intrinsicFloor, ite_eq_left live, intrinsicFloor]
  split
  · next hz =>
    simp only [floorValue, refresh, ↓reduceIte]
    exact floorQuote_cross scale live hz le
  · exact Nat.le_refl _

private theorem floorMove_safe (scale : Nat) {s z : FloorLaunch m n}
    {a : FloorAction m n p d} (live : 0 < s.supply) (cap : s.venue.minted ≤ t.hardCap)
    (ok : floorMove H t A B s a = some z) :
    z.venue.minted ≤ t.hardCap ∧ s.market.seniorIndex ≤ z.market.seniorIndex ∧
    intrinsicFloor t scale s ≤ intrinsicFloor t scale z := by
  cases a with
  | mint q sigs => exact mintFloor_safe H t scale live ok
  | subscribe q sigs => exact mintFloor_safe H t scale (s := nextSubscription t s) live ok
  | trade ask bid qty cost sigs =>
    obtain ⟨_,_,e⟩ := Option.map_eq_some_iff.mp ok
    cases e
    exact ⟨cap,Nat.le_refl _,Nat.le_refl _⟩
  | interest r op =>
    obtain ⟨_,mints,supply,market,value,_⟩ := fundFloor_exact H t A B (r := r) (op := op) ok
    rw [mints, market, intrinsicFloor, intrinsicFloor, supply, value, ite_eq_left live, ite_eq_left live]
    exact ⟨cap,Nat.le_refl _,Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))⟩
  | accrue b sr jr =>
    simp only [floorMove, PoolAsset.step] at ok
    split at ok
    · cases ok
      exact ⟨cap,Nat.le_add_right _ _,Nat.le_refl _⟩
    · cases ok
  | rent msg =>
    simp only [floorMove, Option.some.injEq] at ok
    subst z
    refine ⟨cap,Nat.le_refl _,?_⟩
    have after : 0 < (floorRent H t s msg).supply := live
    rw [intrinsicFloor, ite_eq_left live, intrinsicFloor, ite_eq_left after, (floorRent_paid H t s msg).1]
    exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  | burn i qty sigs =>
    obtain ⟨mints,growth⟩ := burnFloor_safe H t scale (i := i) (x := qty) (sigs := sigs) live ok
    exact ⟨mints.symm ▸ cap,growth⟩

theorem floorStep_safe (scale : Nat) (s : FloorLaunch m n)
    (a : FloorAction m n p d) (cap : s.venue.minted ≤ t.hardCap)
    (ledger : floorLedgerOk t s = true) :
    let z := floorStep H t A B s a
    z.venue.minted ≤ t.hardCap ∧ floorLedgerOk t z = true ∧ floorCash t z = floorCash t s ∧
    s.market.seniorIndex ≤ z.market.seniorIndex ∧ intrinsicFloor t scale s ≤ intrinsicFloor t scale z := by
  dsimp only [floorStep, commitFloor]
  split
  · next live =>
    cases ok : floorMove H t A B s a with
    | none => exact ⟨cap,ledger,rfl,Nat.le_refl _,Nat.le_refl _⟩
    | some z =>
      dsimp only
      split
      · next h =>
        obtain ⟨cap',growth⟩ := floorMove_safe H t A B scale live cap ok
        exact ⟨cap',h.1,h.2,growth⟩
      · exact ⟨cap,ledger,rfl,Nat.le_refl _,Nat.le_refl _⟩
  · exact ⟨cap,ledger,rfl,Nat.le_refl _,Nat.le_refl _⟩

/-- Any scale, any segment of a valid history. A final burn pays the
entire remaining pot and locks in the retiring quote. Mint capacity is
cumulative, so burning cannot reopen the issue. -/
theorem intrinsicFloor_monotone_nondecreasing (scale : Nat) (s : FloorLaunch m n)
    (ops : List (FloorAction m n p d)) (cap : s.venue.minted ≤ t.hardCap)
    (ledger : floorLedgerOk t s = true) :
    let z := floorSchedule H t A B s ops
    z.venue.minted ≤ t.hardCap ∧ floorLedgerOk t z = true ∧ floorCash t z = floorCash t s ∧
    s.market.seniorIndex ≤ z.market.seniorIndex ∧ intrinsicFloor t scale s ≤ intrinsicFloor t scale z := by
  induction ops generalizing s with
  | nil => exact ⟨cap,ledger,rfl,Nat.le_refl _,Nat.le_refl _⟩
  | cons a ops ih =>
    obtain ⟨c,l,cash,index,floor⟩ := floorStep_safe H t A B scale s a cap ledger
    obtain ⟨c',l',cash',index',floor'⟩ := ih _ c l
    exact ⟨c',l',cash'.trans cash,Nat.le_trans index index',Nat.le_trans floor floor'⟩

/-- The underlying, ray-scaled senior claim grows too. This covers funded
index accruals. Losses that reach the senior tranche are outside this venue. -/
theorem intrinsicFloor_seniorValueRay (s : FloorLaunch m n)
    (ops : List (FloorAction m n p d)) (cap : s.venue.minted ≤ t.hardCap)
    (ledger : floorLedgerOk t s = true) (live : 0 < s.supply)
    (openEnd : 0 < (floorSchedule H t A B s ops).supply) :
    let z := floorSchedule H t A B s ops
    seniorValueRay s.market.seniorIndex (floorValue t s) / s.supply ≤
      seniorValueRay z.market.seniorIndex (floorValue t z) / z.supply := by
  let z := floorSchedule H t A B s ops
  obtain ⟨_,_,_,index,grow⟩ :=
    intrinsicFloor_monotone_nondecreasing H t A B s.market.seniorIndex s ops cap ledger
  rw [intrinsicFloor, ite_eq_left live, intrinsicFloor, ite_eq_left openEnd,
    floorQuote, floorQuote, Nat.mul_comm _ (floorValue t s), Nat.mul_comm _ (floorValue t z)] at grow
  exact Nat.le_trans grow (Nat.div_le_div_right (Nat.mul_le_mul_left _ index))

end

/-- A live reserve takes a prepaid bid, collects one slot after the delay,
and accrues a funded senior index bump. This arithmetic fixture reads
only amounts. Compression outputs are unobserved by these actions. -/
theorem floorSchedule_witness :
    let H : Compress := default
    let t : LaunchTerms 2 1 := ⟨0,1,0,8,2,3,4,6,12,4⟩
    let wallet := fun (id : UInt64) (v w : Nat) =>
      let k : Hash256 := ⟨id,0,0,0⟩
      let b : BonsaiVault := ⟨id,⟨⟨4,0,0,0⟩,k,⟨5,0,0,0⟩⟩, default,k,0,0,0,k⟩
      refresh H (⟨b, fun a => if a.val = 0 then v else w,
        fun _ => 0, fun _ => 0, 0,0,0⟩ : Account 2)
    let terms : LeaseTerms := ⟨1,1,1,0,50⟩
    let s : FloorLaunch 2 1 :=
      ⟨⟨fun _ => wallet 0 4 8, fun _ => none, 4,true,0,0⟩, wallet 1 0 4, 1,
        ⟨10,10,20,0,0,ray,ray,ray⟩, terms, startLease terms (fun _ => 5) 0, (0,0)⟩
    let A : ModuleSisMatrix 2 (2+1) 1 := ⟨fun i j _ => if i.val = j.val then 1 else 2⟩
    let z := floorSchedule H t A 1 s
      [.rent ⟨some ⟨⟨0,3⟩,1⟩,none⟩, .rent ⟨none,none⟩, .accrue ray (ray / 2) 0]
    floorLedgerOk t s = true ∧ s.venue.minted ≤ t.hardCap ∧
    floorValue t z = 7 ∧ z.market.seniorIndex = 15*10^26 ∧
    intrinsicFloor t 100 s = 100 ∧ intrinsicFloor t 100 z = 175 ∧
    floorCash t z = floorCash t s := by
  decide

/-- A stale-price follow-on mint would reduce backing by 50 basis points
of a quote unit. A partial burn keeps the fractional surplus in reserve. -/
theorem floor_dilution_rejected :
    floorMintOk 201 100 100 200 2 100 = false ∧
    floorQuote 1000 401 200 = 2005 ∧ floorQuote 1000 201 100 = 2010 ∧
    floorQuote 3 7 4 = 5 ∧ floorQuote 1000 (7 - 5) (4 - 3) = 2000 := by decide

end Aurora.Protocol.DreggFiSpine
end
