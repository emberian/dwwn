module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.DreggFi.RiskCone
public import Aurora.Protocol.DreggFi.FractionalPool
public import Aurora.Proof.PresSquares.Receiver

set_option autoImplicit false
public section

namespace Aurora.Protocol.DreggFiSpine

open Aurora.Prelude
open Aurora.Protocol.CustodyAndDreggFi
open Aurora.Proof.PresSquares

/-!
# Public LPs and private quotes

A cohort subscribes in one senior share denomination. Trading starts only
after subscription closes. This keeps LP ownership fractions constant across
all trades and makes the peak meaningful without cash-flow adjustments.
Both accounts use share units in the fixed asset registry. No borrowing or
pledging inside this pool. Marks incorporate the current senior index in a
common fixed scale, including across slots.

Like the funded notes of *Graph-free uniform-price clearing and conditional
auction locks*, each successful operation must atomically consume the
previous ledger openings. The adapter pins asset identities, slots, oracle
and stress frames and signer sets for these exact transitions. The manager
is the peer, never the pool owner. Separate owner recovery is outside this
delegation. As in the HumidiFi Litepaper, a manager may revise quotes with
inventory and new information. The safety proof trusts no quoting strategy.
-/

structure PropAmmMandate (m : Nat) where
  base : MandateSpec
  subscription : Fin m
  opens : Nat
  maxStressBps : Nat
  deriving DecidableEq

structure PropClaim where
  walletId : UInt64
  owner : Hash256
  units : ShareAmount
  deriving DecidableEq

structure PropVault (m : Nat) where
  pool : Account m
  policy : PropAmmMandate m
  claims : List PropClaim

structure PropFrame (m n : Nat) where
  slot : Nat
  header : SharePoolHeader m
  spot : Fin m → Nat
  /-- Per-share bids, asks and charges, in the same scale as `seniorIndex * spot`. -/
  cone : RiskCone m n

/-- Inventory skew steepens the ask as the outgoing inventory runs low.
The private coefficients can change on each fill. -/
structure PropCurve where
  anchor : Nat
  impact : Nat
  skew : Nat
  scale : Nat

structure PropOrder (m : Nat) where
  quote : MandateQuote m
  curve : PropCurve

variable {m n : Nat}

@[expose] def PropFrame.price (f : PropFrame m n) (a : Fin m) :=
  seniorValueRay (f.header a).seniorIndex 1 * f.spot a

@[expose] def PropVault.supply (s : PropVault m) := (s.claims.map PropClaim.units).sum

@[expose] def PropVault.shareOnly (s : PropVault m) : Bool :=
  decide (∀ a, s.pool.debt a = 0 ∧ s.pool.collateral a = 0)

@[expose] def PropVault.configured (H : Compress) (s : PropVault m) : Bool :=
  let p := s.policy
  decide (s.pool.vault.mandateDigest = mandateDigest H p.base ∧
    p.base.allowWithdraw = false ∧ p.opens < p.base.expirySlot ∧
    p.base.maxDrawdownBps < 10000 ∧ p.base.oracleBandBps < 10000 ∧ p.maxStressBps < 10000)

/-- A depositor buys one unit per senior share while the portfolio holds
only the subscription asset. No external price is needed for issuance. -/
@[expose] def propDeposit (H : Compress) (now : Nat) (s : PropVault m) (lp : Account m)
    (ms ls : List Hash256) (amount : ShareAmount) : Option (PropVault m × Account m) :=
  let a := s.policy.subscription
  if now < s.policy.opens ∧ s.configured H = true ∧ s.shareOnly = true ∧
      ownerAuthorized H s.pool ms = true ∧ ownerAuthorized H lp ls = true ∧
      s.pool.vault.vaultId ≠ lp.vault.vaultId ∧ 0 < amount ∧ amount ≤ lp.cash a ∧
      (∀ i, s.pool.cash i = if i = a then s.supply else 0) then
    some ({s with pool := refresh H {s.pool with cash := addAt s.pool.cash a amount}
                  claims := ⟨lp.vault.vaultId,lp.vault.custody.ownerKey,amount⟩ :: s.claims},
      refresh H {lp with cash := subAt lp.cash a amount})
  else none

theorem propDeposit_funded {H : Compress} {now : Nat} {s z : PropVault m}
    {lp u : Account m} {ms ls : List Hash256} {amount : ShareAmount}
    (ok : propDeposit H now s lp ms ls amount = some (z,u)) :
    now < s.policy.opens ∧ ownerAuthorized H s.pool ms = true ∧ ownerAuthorized H lp ls = true ∧
    z.supply = amount + s.supply ∧
    z.claims = ⟨lp.vault.vaultId,lp.vault.custody.ownerKey,amount⟩ :: s.claims ∧
    z.pool.cash s.policy.subscription = z.supply ∧
    ∀ a, z.pool.cash a + u.cash a = s.pool.cash a + lp.cash a := by
  unfold propDeposit at ok
  dsimp only at ok
  split at ok
  · rename_i gate
    cases ok
    obtain ⟨openTime,_,_,poolAuth,lpAuth,_,_,funded,inv⟩ := gate
    refine ⟨openTime,poolAuth,lpAuth,rfl,rfl,?_,?_⟩
    · change addAt s.pool.cash s.policy.subscription amount s.policy.subscription = amount + s.supply
      rw [addAt, ite_eq_left rfl, inv, ite_eq_left rfl, Nat.add_comm]
    · intro a
      simp only [refresh, addAt, subAt]
      split
      · rename_i e
        subst a
        rw [Nat.add_assoc, Nat.add_sub_of_le funded]
      · rfl
  · cases ok

/-- The holder identifies a particular occurrence in the authenticated list.
Round down in each asset. The residual stays with the remaining claims.
There is no delegated withdrawal operation. -/
@[expose] def propRedeem (H : Compress) (now : Nat) (s : PropVault m) (lp : Account m)
    (ms ls : List Hash256) (left right : List PropClaim) (c : PropClaim) :
    Option (PropVault m × Account m) :=
  if s.policy.base.expirySlot ≤ now ∧ s.shareOnly = true ∧
      ownerAuthorized H s.pool ms = true ∧ ownerAuthorized H lp ls = true ∧
      s.pool.vault.vaultId ≠ lp.vault.vaultId ∧
      c.walletId = lp.vault.vaultId ∧ c.owner = lp.vault.custody.ownerKey ∧
      0 < c.units ∧ s.claims = left ++ c :: right then
    let pay := fun a => c.units * s.pool.cash a / s.supply
    some ({s with pool := refresh H {s.pool with cash := fun a => s.pool.cash a - pay a}
                  claims := left ++ right},
      refresh H {lp with cash := fun a => lp.cash a + pay a})
  else none

theorem propRedeem_burn {H : Compress} {now : Nat} {s z : PropVault m}
    {lp u : Account m} {ms ls : List Hash256} {left right : List PropClaim} {c : PropClaim}
    (ok : propRedeem H now s lp ms ls left right c = some (z,u)) :
    s.policy.base.expirySlot ≤ now ∧ ownerAuthorized H s.pool ms = true ∧
    c.walletId = lp.vault.vaultId ∧ c.owner = lp.vault.custody.ownerKey ∧
    z.supply + c.units = s.supply ∧ z.supply < s.supply ∧
    ∀ a, u.cash a = lp.cash a + c.units * s.pool.cash a / s.supply ∧
      z.pool.cash a + u.cash a = s.pool.cash a + lp.cash a := by
  unfold propRedeem at ok
  split at ok
  · rename_i gate
    cases ok
    obtain ⟨expired,_,auth,_,_,wid,owner,pos,splitClaims⟩ := gate
    have burned : ((left ++ right).map PropClaim.units).sum + c.units = s.supply := by
      rw [PropVault.supply, splitClaims, List.map_append, List.map_append, List.map_cons,
        List.sum_append, List.sum_append, List.sum_cons, Nat.add_assoc, Nat.add_comm _ c.units]
    refine ⟨expired,auth,wid,owner,burned,
      Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right pos) burned,?_⟩
    intro a
    have le : c.units ≤ s.supply := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq burned)
    have enough := Nat.div_le_of_le_mul (Nat.mul_le_mul_right (s.pool.cash a) le)
    refine ⟨rfl,?_⟩
    dsimp only [refresh]
    rw [Nat.add_comm (lp.cash a), ← Nat.add_assoc, Nat.sub_add_cancel enough]
  · cases ok

/-- Exact ceiling of the inventory-adjusted price times quantity. -/
@[expose] def PropOrder.matchesCurve (w : PropOrder m) (s : Account m) : Bool :=
  let c := w.curve
  let q := w.quote
  let num := q.qtyOut * (c.anchor + c.impact * q.qtyOut + c.skew * s.cash q.take)
  let den := c.scale + c.skew * s.cash q.give
  decide (0 < c.scale ∧ num ≤ q.qtyIn * den ∧ q.qtyIn * den < num + den)

/-- Cash NAV in marked senior share units. The pool is unlevered. -/
@[expose] def propNav (price : Fin m → Nat) (x : Account m) :=
  markedAssets price x.cash x.collateral

@[expose] def propSwap (H : Compress) (f : PropFrame m n) (s : PropVault m)
    (t : Account m) (ms ts : List Hash256) (w : PropOrder m) :
    Option (PropVault m × Account m) :=
  match mandateSwap H f.slot f.price s.policy.base s.pool t ms ts w.quote with
  | none => none
  | some (pool,u) =>
    if s.policy.opens ≤ f.slot ∧ s.configured H = true ∧ s.shareOnly = true ∧
        0 < s.supply ∧ w.matchesCurve s.pool = true ∧ f.cone.valid = true ∧
        (∀ a, s.pool.cash a + t.cash a ≤ (f.header a).seniorShares) ∧
        (∀ i, ((propNav f.price pool * (10000 - s.policy.maxStressBps) : Nat) : Int) ≤
          (f.cone.vertex i).health pool.cash pool.debt * 10000) then
      some ({s with pool},u)
    else none

private theorem sum_absent (a : Fin m) (x : Nat) (is : List (Fin m)) (absent : a ∉ is) :
    (is.map fun i => if i = a then x else 0).sum = 0 := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have ne : i ≠ a := fun e => absent (List.mem_cons.mpr (.inl e.symm))
    rw [List.map_cons, List.sum_cons, ite_eq_right ne, Nat.zero_add]
    exact ih fun h => absent (List.mem_cons_of_mem _ h)

private theorem sum_point (a : Fin m) (x : Nat) (is : List (Fin m))
    (nd : is.Nodup) (member : a ∈ is) :
    (is.map fun i => if i = a then x else 0).sum = x := by
  induction is with
  | nil => exact False.elim (List.not_mem_nil member)
  | cons i is ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.sum_cons]
    if eq : i = a then
      subst i
      rw [ite_eq_left rfl, sum_absent _ _ _ absent, Nat.add_zero]
    else
      rw [ite_eq_right eq, Nat.zero_add]
      exact ih tail ((List.mem_cons.mp member).resolve_left (Ne.symm eq))

private theorem sum_plus (f g : Fin m → Nat) (is : List (Fin m)) :
    (is.map (fun i => f i + g i)).sum = (is.map f).sum + (is.map g).sum := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [Nat.add_assoc, Nat.add_left_comm (g i), ← Nat.add_assoc]

/-- The marked loss is derived from the two asset movements, even when
other assets in the LP's portfolio have different prices and indices. -/
private theorem prop_nav_change (price : Fin m → Nat) (s : Account m) (q : MandateQuote m)
    (paid : q.qtyOut ≤ s.cash q.give) (diff : q.give ≠ q.take) :
    markedAssets price (q.makerCash s) s.collateral + q.qtyOut * price q.give =
      propNav price s + q.qtyIn * price q.take := by
  have row (a : Fin m) :
      (q.makerCash s a + s.collateral a) * price a +
        (if a = q.give then q.qtyOut * price q.give else 0) =
      (s.cash a + s.collateral a) * price a +
        (if a = q.take then q.qtyIn * price q.take else 0) := by
    unfold MandateQuote.makerCash
    if hg : a = q.give then
      subst a
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right diff, Nat.add_zero,
        ← Nat.add_mul, Nat.add_right_comm, Nat.sub_add_cancel paid]
    else
      rw [ite_eq_right hg, ite_eq_right hg, Nat.add_zero]
      if ht : a = q.take then
        subst a
        rw [ite_eq_left rfl, ite_eq_left rfl, ← Nat.add_mul, Nat.add_right_comm]
      else rw [ite_eq_right ht, ite_eq_right ht, Nat.add_zero]
  have sum := congrArg (fun g => ((List.finRange m).map g).sum) (funext row)
  rw [sum_plus, sum_plus, sum_point _ _ _ (List.nodup_finRange m) (List.mem_finRange _),
    sum_point _ _ _ (List.nodup_finRange m) (List.mem_finRange _)] at sum
  exact sum

/-- The independent obligations carried by a successful fill. Stress is the
worst permitted loss over the supplied vertices, including concentration
haircuts. This entails a loss cap at any quantile supported on those vertices.
It does not imply an unconditional bound on future oracle moves. -/
structure PropProtection (f : PropFrame m n) (s z : PropVault m) (t u : Account m)
    (ms ts : List Hash256) (q : MandateQuote m) : Prop where
  active : s.policy.opens ≤ f.slot ∧ f.slot < s.policy.base.expirySlot
  fixed : z.policy = s.policy ∧ z.claims = s.claims ∧
    z.pool.vault.custody = s.pool.vault.custody ∧ z.pool.vault.vaultId = s.pool.vault.vaultId
  funded : 0 < s.supply
  confined : s.policy.base.allowWithdraw = false ∧
    z.pool.cash = q.makerCash s.pool ∧ u.cash = q.takerCash t ∧ z.shareOnly = true
  authorized : s.pool.vault.custody.authorizes ms = true ∧
    s.pool.vault.custody.programPda ∈ ms ∧ s.pool.vault.custody.peerOrRecoveryKey ∈ ms ∧
    t.vault.custody.ownerKey ∈ ts
  fair : let out := q.qtyOut * f.price q.give
         let inn := q.qtyIn * f.price q.take
         (out - inn + (inn - out)) * 10000 ≤ out * s.policy.base.oracleBandBps
  navChange : propNav f.price z.pool + q.qtyOut * f.price q.give =
    propNav f.price s.pool + q.qtyIn * f.price q.take
  loss : (propNav f.price s.pool - propNav f.price z.pool) * 10000 ≤
    q.qtyOut * f.price q.give * s.policy.base.oracleBandBps
  peak : quotePeak f.price s.pool ≤ z.pool.highWater
  draw : quotePeak f.price s.pool * (10000 - s.policy.base.maxDrawdownBps) ≤
    propNav f.price z.pool * 10000
  strict : s.policy.base.maxDrawdownBps < 10000 ∧ s.policy.maxStressBps < 10000
  stress : f.cone.valid = true ∧ ∀ i,
    ((propNav f.price z.pool * (10000 - s.policy.maxStressBps) : Nat) : Int) ≤
      (f.cone.vertex i).health z.pool.cash z.pool.debt * 10000
  authorizedSupply : ∀ a, z.pool.cash a + u.cash a ≤ (f.header a).seniorShares
  metered : z.pool.usedNotional ≤ s.policy.base.maxNotionalPerSlot
  conserved : ∀ idx : Fin m → Nat, ∀ a,
    seniorValueRay (idx a) (z.pool.cash a) + seniorValueRay (idx a) (u.cash a) =
    seniorValueRay (idx a) (s.pool.cash a) + seniorValueRay (idx a) (t.cash a)

private theorem loss_of_fair {before after out inn bps : Nat}
    (change : after + out = before + inn)
    (fair : (out - inn + (inn - out)) * 10000 ≤ out * bps) :
    (before - after) * 10000 ≤ out * bps := by
  have eq : before - after = out - inn := by
    rw [← Nat.add_sub_add_right before inn after, ← change, Nat.add_sub_add_left]
  rw [eq]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) fair

private theorem propSwap_facts {H : Compress} {f : PropFrame m n} {s z : PropVault m}
    {t u : Account m} {ms ts : List Hash256} {w : PropOrder m}
    (ok : propSwap H f s t ms ts w = some (z,u)) :
    mandateSwap H f.slot f.price s.policy.base s.pool t ms ts w.quote = some (z.pool,u) ∧
      z.policy = s.policy ∧ z.claims = s.claims ∧ s.policy.opens ≤ f.slot ∧
      s.configured H = true ∧ s.shareOnly = true ∧ 0 < s.supply ∧
      w.matchesCurve s.pool = true ∧ f.cone.valid = true ∧
      (∀ a, s.pool.cash a + t.cash a ≤ (f.header a).seniorShares) ∧
      (∀ i, ((propNav f.price z.pool * (10000 - s.policy.maxStressBps) : Nat) : Int) ≤
        (f.cone.vertex i).health z.pool.cash z.pool.debt * 10000) := by
  unfold propSwap at ok
  split at ok
  · cases ok
  · rename_i pool recipient sw
    split at ok
    · rename_i gate
      cases ok
      exact ⟨sw,rfl,rfl,gate⟩
    · cases ok

/-- The private anchor and impact determine gross price, the inventory skew
uses both reserves, and rounding the bill always favors the LPs. -/
theorem propSwap_curve_price {H : Compress} {f : PropFrame m n} {s z : PropVault m}
    {t u : Account m} {ms ts : List Hash256} {w : PropOrder m}
    (ok : propSwap H f s t ms ts w = some (z,u)) :
    let c := w.curve
    let q := w.quote
    let num := q.qtyOut * (c.anchor + c.impact * q.qtyOut + c.skew * s.pool.cash q.take)
    let den := c.scale + c.skew * s.pool.cash q.give
    0 < c.scale ∧ 0 < den ∧ q.qtyIn = divCeil num den := by
  intro c q num den
  have curve := (propSwap_facts ok).2.2.2.2.2.2.2.1
  obtain ⟨scale,upper,lower⟩ := of_decide_eq_true curve
  have positive : 0 < den := Nat.lt_of_lt_of_le scale (Nat.le_add_right _ _)
  refine ⟨scale,positive,Nat.le_antisymm ?_ ((divCeil_le_iff positive).mpr upper)⟩
  apply Nat.le_of_not_gt
  intro lt
  have h := Nat.mul_le_mul_right den (Nat.succ_le_of_lt lt)
  rw [Nat.succ_mul] at h
  exact Nat.not_le_of_gt lower (Nat.le_trans (Nat.add_le_add_right (divCeil_covers num positive) den) h)

/-- Quantifies over arbitrary (even colluding) manager and taker inputs.
No assumption that the curve tracks fair value appears in the premises. -/
theorem propAmm_no_toxic_drain {H : Compress} {f : PropFrame m n} {s z : PropVault m}
    {t u : Account m} {ms ts : List Hash256} {w : PropOrder m}
    (ok : propSwap H f s t ms ts w = some (z,u)) :
    PropProtection f s z t u ms ts w.quote := by
  obtain ⟨sw,policy,claims,started,cfg,shares,funded,_,valid,supply,risk⟩ := propSwap_facts ok
  obtain ⟨_,_,_,dd,_,stress⟩ := of_decide_eq_true cfg
  have details :
      checkMandate H f.slot f.price s.policy.base s.pool w.quote = true ∧
      s.pool.vault.custody.authorizes ms = true ∧
      z.pool.vault.custody = s.pool.vault.custody ∧ z.pool.vault.vaultId = s.pool.vault.vaultId := by
    unfold mandateSwap at sw
    split at sw
    · rename_i g
      have same := congrArg Prod.fst (Option.some.inj sw)
      dsimp only at same
      rw [← same]
      exact ⟨g.1,g.2.2.2.2.2.1,rfl,rfl⟩
    · cases sw
  obtain ⟨_,_,_,_,_,_,_,_,_,paid,diff,_⟩ := checkMandate.facts details.1
  obtain ⟨_,ban,live,_,_,_,_,_,meter,high,draw,fair,give,take,debt,coll,pda,peer,owner,balanced⟩ :=
    mandate_breach_unconstructable sw
  have change : propNav f.price z.pool + w.quote.qtyOut * f.price w.quote.give =
      propNav f.price s.pool + w.quote.qtyIn * f.price w.quote.take := by
    unfold propNav
    rw [give, coll]
    exact prop_nav_change _ _ _ paid diff
  refine ⟨⟨started,live⟩,⟨policy,claims,details.2.2⟩,funded,⟨ban,give,take,?_⟩,
    ⟨details.2.1,pda,peer,owner⟩, fair, change, loss_of_fair change fair, ?_,
    Nat.le_trans draw (Nat.mul_le_mul_right 10000 (Nat.sub_le _ _)),
    ⟨dd,stress⟩,⟨valid,risk⟩,fun a => Nat.le_trans (Nat.le_of_eq (balanced a)) (supply a),
    meter,senior_swap_conserves sw⟩
  · simp only [PropVault.shareOnly, debt, coll]
    exact shares
  · rw [high]
    exact Nat.le_max_left _ _

/-- Every accepted prefix retains the same LP register and a fraction of
the opening peak. Changing taker, signer list, time or curve cannot reset
the peak. The bound also holds starting at any suffix of a longer trace. -/
theorem propAmm_drawdown_forever {H : Compress} {s : Nat → PropVault m}
    {f : Nat → PropFrame m n} (k : Nat)
    (run : ∀ j, j ≤ k → ∃ t ms ts w u,
      propSwap H (f j) (s j) t ms ts w = some (s (j+1),u)) :
    (s (k+1)).claims = (s 0).claims ∧ (s (k+1)).policy = (s 0).policy ∧
    quotePeak (f 0).price (s 0).pool ≤ (s (k+1)).pool.highWater ∧
    quotePeak (f 0).price (s 0).pool * (10000 - (s 0).policy.base.maxDrawdownBps) ≤
      propNav (f k).price (s (k+1)).pool * 10000 := by
  induction k with
  | zero =>
    obtain ⟨_,_,_,_,_,ok⟩ := run 0 (Nat.le_refl 0)
    have h := propAmm_no_toxic_drain ok
    exact ⟨h.fixed.2.1,h.fixed.1,h.peak,h.draw⟩
  | succ k ih =>
    obtain ⟨claims,policy,peak,_⟩ := ih fun j hj => run j (Nat.le_succ_of_le hj)
    obtain ⟨_,_,_,_,_,ok⟩ := run (k+1) (Nat.le_refl _)
    have h := propAmm_no_toxic_drain ok
    refine ⟨h.fixed.2.1.trans claims,h.fixed.1.trans policy,Nat.le_trans (Nat.le_trans peak (Nat.le_max_left _ _)) h.peak,?_⟩
    rw [← policy]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans peak (Nat.le_max_left _ _))) h.draw


/-! ## Public statement and private opening

The adapter pins the public policy, authenticates signer digests and uses
these roots for a compare-and-replace. The state digest commits the complete
LP register and immutable extension of the underlying mandate. Signatures
are over the exact transition including the frame. Verifier soundness here
is conditional on the backend's witness pullback, as for lending. -/

@[expose] def propRoot (H : Compress) (s : PropVault m) : Hash256 :=
  let p := s.policy
  let seed := [m,p.subscription.val,p.opens,p.maxStressBps,s.claims.length].foldl
    (fun h k => H h (natDigest H k)) ⟨0x50524f504c50,1,0,0⟩
  let roster := s.claims.foldl (fun h c =>
    H h (H ⟨c.walletId,0,0,0⟩ (H c.owner (natDigest H c.units)))) seed
  H (commitBonsaiVault H s.pool.vault) (H (mandateDigest H p.base) roster)

@[expose] def propLedger (H : Compress) (s : PropVault m) (t : Account m) :=
  H (propRoot H s) (commitBonsaiVault H t.vault)

structure PropStatement (m n : Nat) where
  previous : Hash256
  successor : Hash256
  policy : PropAmmMandate m
  frame : PropFrame m n
  signers : Hash256

structure PropOpening (m : Nat) where
  maker : PropVault m
  taker : Account m
  ms : List Hash256
  ts : List Hash256
  order : PropOrder m

@[expose] def PropOpening.signers (w : PropOpening m) (H : Compress) : Hash256 :=
  let keys := fun (xs : List Hash256) => xs.foldl H (natDigest H xs.length)
  H (keys w.ms) (keys w.ts)

/-- All natural inputs to `propRoot`, including the underlying account and
mandate, must round-trip through the two limbs of `natDigest`. Both asset
indices in a quote are below `m`, itself checked by `wireAccount`. -/
@[expose] def wirePropVault (s : PropVault m) : Bool :=
  let p := s.policy
  wireAccount s.pool && decide (p.subscription.val < 2^128 ∧ p.opens < 2^128 ∧
    p.maxStressBps < 2^128 ∧ p.base.maxNotionalPerSlot < 2^128 ∧
    p.base.expirySlot < 2^128 ∧ p.base.maxDrawdownBps < 2^128 ∧
    p.base.oracleBandBps < 2^128 ∧ s.claims.length < 2^128 ∧
    ∀ c ∈ s.claims, c.units < 2^128)

/-- Arithmetic remains exact. Even ordinary positions can exceed the wire
limit when a spot price is multiplied by the full senior index and share
count. Fix the numeraire scale before trading. A peak or slot meter reaching
2^128 rejects the opening, without clipping the new state or its digest.
The typed public frame is supplied directly, outside these hashes. -/
@[expose] def checkPropOpening (H : Compress) (x : PropStatement m n) (w : PropOpening m) : Bool :=
  wirePropVault w.maker && wireAccount w.taker &&
    decide (w.ms.length < 2^128 ∧ w.ts.length < 2^128) &&
    match propSwap H x.frame w.maker w.taker w.ms w.ts w.order with
    | none => false
    | some (z,u) =>
      wirePropVault z && wireAccount u &&
        decide (x.policy = w.maker.policy ∧ x.signers = w.signers H ∧
          x.previous = propLedger H w.maker w.taker ∧ x.successor = propLedger H z u)

theorem propOpening_bounded {H : Compress} {x : PropStatement m n} {w : PropOpening m}
    (ok : checkPropOpening H x w = true) :
    wirePropVault w.maker = true ∧ wireAccount w.taker = true ∧
    w.ms.length < 2^128 ∧ w.ts.length < 2^128 ∧
    ∃ z u, propSwap H x.frame w.maker w.taker w.ms w.ts w.order = some (z,u) ∧
      wirePropVault z = true ∧ wireAccount u = true ∧
      x.policy = w.maker.policy ∧ x.signers = w.signers H ∧
      x.previous = propLedger H w.maker w.taker ∧ x.successor = propLedger H z u := by
  unfold checkPropOpening at ok
  obtain ⟨pre,post⟩ := Bool.and_eq_true_iff.mp ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at pre
  refine ⟨pre.1.1,pre.1.2,pre.2.1,pre.2.2,?_⟩
  split at post
  · cases post
  · rename_i z u success
    simp only [Bool.and_eq_true, decide_eq_true_eq] at post
    exact ⟨z,u,success,post.1.1,post.1.2,post.2⟩

/-- The peak includes the entire pre-fill portfolio at the new slot's mark,
even for a favorable fill after a large change in lending index. -/
theorem propOpening_peak_fits {H : Compress} {x : PropStatement m n} {w : PropOpening m}
    (ok : checkPropOpening H x w = true) :
    quotePeak x.frame.price w.maker.pool < 2^128 := by
  obtain ⟨_,_,_,_,_,_,success,bounded,_⟩ := propOpening_bounded ok
  have wire := (Bool.and_eq_true_iff.mp bounded).1
  exact Nat.lt_of_le_of_lt (propAmm_no_toxic_drain success).peak
    (of_decide_eq_true wire).2.2.2.1

@[expose] def propPresentation (m n : Nat) (H : Compress) : PresObj where
  Stmt := PropStatement m n
  Wit _ := PropOpening m
  Meaning x := ∃ w, checkPropOpening H x w = true

@[expose] def propRealization (m n : Nat) (H : Compress) : Realizes (propPresentation m n H) where
  valid x w := checkPropOpening H x w = true
  exactMeaning _ := Iff.rfl

theorem propReceiver_protected {Q : PresObj} (q : Realizes Q) (H : Compress)
    (x : PropStatement m n) (y : Q.Stmt) (pull : Q.Wit y → Option (PropOpening m))
    (verified : Pulls (propRealization m n H) q x y pull) (accepted : Q.Meaning y) :
    ∃ w : PropOpening m, ∃ z u, x.policy = w.maker.policy ∧ x.signers = w.signers H ∧
      x.previous = propLedger H w.maker w.taker ∧ x.successor = propLedger H z u ∧
      PropProtection x.frame w.maker z w.taker u w.ms w.ts w.order.quote := by
  obtain ⟨w,ok⟩ := (propRealization m n H).exactMeaning x |>.mp (verified.meaning accepted)
  change checkPropOpening H x w = true at ok
  obtain ⟨_,_,_,_,z,u,success,_,_,policy,sigs,before,after⟩ := propOpening_bounded ok
  exact ⟨w,z,u,policy,sigs,before,after,propAmm_no_toxic_drain success⟩

/-- One cohort, a loss exactly on both limits, and a full in-kind exit.
The bid on the second asset falls to zero under stress. The taker receives
10 shares for 9, leaving 90 and 9 in the pool. Another identical loss at
a later slot would violate the drawdown cap. -/
@[expose] def propLifecycle (H : Compress) : Bool :=
  let x := mandateLeaf H (0 : Fin 2)
  let y := mandateLeaf H (1 : Fin 2)
  let p : PropAmmMandate 2 := ⟨⟨H x y,10,100,1000,5,false⟩,0,2,1000⟩
  let vertex : StressVertex 2 := ⟨fun i => if i.val = 0 then 1 else 0,fun _ => 1,
    fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩
  let f : PropFrame 2 1 := ⟨2,fun _ => ⟨100,0,100,0,0,ray,1,1⟩,
    fun _ => 1,⟨fun _ => vertex⟩⟩
  let wallet := fun (id : UInt64) (a b : Nat) =>
    let v : BonsaiVault := ⟨id,⟨⟨0,0,0,0⟩,⟨id,0,0,0⟩,⟨4,0,0,0⟩⟩,
      mandateDigest H p.base,default,0,0,0,default⟩
    refresh H (⟨v,fun i => if i.val = 0 then a else b,fun _ => 0,fun _ => 0,
      0,0,0⟩ : Account 2)
  let auth : UInt64 → List Hash256 := fun id => [⟨0,0,0,0⟩,⟨id,0,0,0⟩]
  let initial : PropVault 2 := ⟨wallet 1 0 0,p,[]⟩
  let q : PropOrder 2 := ⟨⟨0,1,10,9,[⟨y,true⟩],[⟨x,false⟩]⟩,⟨170,1,1,100⟩⟩
  match propDeposit H 1 initial (wallet 2 100 0) (auth 1) (auth 2) 100 with
  | none => false
  | some (s,lp) =>
    match propSwap H f s (wallet 3 0 18) (auth 4) (auth 3) q with
    | none => false
    | some (z,t) =>
      let q' : PropOrder 2 := {q with curve := ⟨152,1,1,100⟩}
      let repeatLoss := propSwap H {f with slot := 3} z t (auth 4) (auth 3) q'
      match propRedeem H 5 z lp (auth 1) (auth 2) [] [] ⟨2,⟨2,0,0,0⟩,100⟩ with
      | none => false
      | some (endPool,holder) =>
        repeatLoss.isNone && decide (endPool.supply = 0 ∧ holder.cash 0 = 90 ∧ holder.cash 1 = 9)

theorem propAmm_lifecycle_witness (H : Compress) : propLifecycle H = true := by
  unfold propLifecycle propDeposit
  dsimp only
  rw [ite_eq_left (by
    simp only [ownerAuthorized, accountOk_refresh]
    simp only [PropVault.configured, PropVault.shareOnly, PropVault.supply,
      Bool.and_eq_true, decide_eq_true_eq, ThreeKeyCustody.authorizes, ThreeKeyCustody.valid,
      List.mem_cons, List.not_mem_nil, refresh, ne_eq, Hash256.mk.injEq]
    simp only [and_true, true_and, or_true, true_or, or_false, forall_const]
    exact of_decide_eq_true rfl)]
  dsimp only
  unfold propSwap mandateSwap
  rw [ite_eq_left (by
    simp only [accountOk_refresh, checkMandate, Bool.and_eq_true, decide_eq_true_eq, mandateMember,
      verifyMerklePath256, verifyMerklePath, beq_iff_eq, computeMerkleRoot, Bool.false_eq_true, ↓reduceIte]
    simp only [refresh, ThreeKeyCustody.authorizes, ThreeKeyCustody.valid, Bool.and_eq_true,
      decide_eq_true_eq, List.mem_cons, List.not_mem_nil, ne_eq, Hash256.mk.injEq]
    simp only [and_true, true_and, or_true, true_or, or_false]
    dsimp +instances only [quoteMeter, quotePeak, quoteEquity,indexedPathOk]
    unfold MandateQuote.makerCash
    dsimp +instances only
    decide +revert)]
  dsimp only
  rw [ite_eq_left (by
    simp only [PropVault.configured, PropVault.shareOnly, refresh, decide_eq_true_eq,
      true_and, and_true, forall_const]
    dsimp +instances only [PropOrder.matchesCurve, propNav, PropVault.supply]
    unfold MandateQuote.makerCash
    dsimp +instances only
    decide +revert)]
  dsimp only
  unfold propRedeem
  rw [ite_eq_left (by
    simp only [ownerAuthorized,accountOk_refresh]
    simp only [PropVault.shareOnly,refresh,ThreeKeyCustody.authorizes, ThreeKeyCustody.valid,
      Bool.and_eq_true, decide_eq_true_eq,List.mem_cons,List.not_mem_nil,ne_eq,Hash256.mk.injEq,
      and_true,true_and,or_true,true_or,or_false,forall_const,List.nil_append]
    exact of_decide_eq_true rfl)]
  dsimp only
  rw [ite_eq_right (by
    intro h
    obtain ⟨_,_,_,_,_,_,_,draw,_⟩ := checkMandate.facts h.1
    exact absurd draw (by
      unfold quotePeak quoteEquity MandateQuote.makerCash
      dsimp +instances only [refresh]
      decide +revert))]
  rw [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨rfl,?_⟩
  dsimp +instances only [refresh, MandateQuote.makerCash, PropVault.supply]
  decide +revert
end Aurora.Protocol.DreggFiSpine
end
