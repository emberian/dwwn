module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.Pool5

public section
namespace Aurora.Protocol.CustodyAndSettlement
open Aurora.Prelude (Hash256)

/-! ## Batch clearing and settlement -/

/-- The ledger fixes each order's identity and registered revenue cap
before execution. Limit and quantity must fit the committed wire format. -/
structure DarkCowOrder where
  limitPrice : Nat
  quantity : Nat
  isBuy : Bool
  orderId : UInt64
  revenueCap : UInt64
  deriving DecidableEq, Repr

structure DarkCowClearing where
  clearPrice : Nat
  buyOrders : List (DarkCowOrder × Nat)
  sellOrders : List (DarkCowOrder × Nat)
  deriving DecidableEq, Repr

/-- Pre-clearing escrow, supplied by the ledger independently of the solver. -/
structure DarkCowBatch where
  epoch : UInt64
  operatorId : UInt64
  orderHash : Hash256
  maxBatchRevenue : Nat
  slashBond : Nat
  deriving DecidableEq

@[expose] def DarkCowClearing.orders (clr : DarkCowClearing) :=
  clr.buyOrders.map Prod.fst ++ clr.sellOrders.map Prod.fst

/-- Split the unsigned ID interval in half, stopping at singleton
buckets. This structural radix sort visits at most 64 levels per order and
does not require a choice-based termination proof. -/
@[expose] def sortById {α : Type} (key : α → UInt64) : Nat → Nat → List α → List α
  | 0, _, xs => xs
  | n+1, lo, xs =>
    match xs with
    | [] => []
    | [x] => [x]
    | _::_::_ =>
      let mid := lo + 2^n
      let left := fun o : α => decide ((key o).toNat < mid)
      sortById key n lo (xs.filter left) ++ sortById key n mid (xs.filter fun o => !left o)

theorem sortById_spec {α : Type} (key : α → UInt64) (n lo : Nat) (xs : List α)
    (bounds : ∀ o ∈ xs, lo ≤ (key o).toNat ∧ (key o).toNat < lo + 2^n) :
    (sortById key n lo xs).Perm xs ∧
      (sortById key n lo xs).Pairwise (fun x y => (key x).toNat ≤ (key y).toNat) := by
  induction n generalizing lo xs with
  | zero =>
    rw [sortById]
    exact ⟨.refl _, List.pairwise_of_forall_mem_list fun a ha b hb => by
      exact Nat.le_trans (Nat.le_of_lt_succ (bounds a ha).2) (bounds b hb).1⟩
  | succ n ih =>
    match xs with
    | [] => exact ⟨.refl _, .nil⟩
    | [x] => exact ⟨.refl _, List.pairwise_singleton _ _⟩
    | x::y::ys =>
      rw [sortById]
      let mid := lo + 2^n
      let left := fun o : α => decide ((key o).toNat < mid)
      let xs := x::y::ys
      obtain ⟨lp,ls⟩ := ih lo (xs.filter left) (by
        intro o h
        obtain ⟨mem,test⟩ := List.mem_filter.mp h
        exact ⟨(bounds _ mem).1,of_decide_eq_true test⟩)
      obtain ⟨rp,rs⟩ := ih mid (xs.filter fun o => !left o) (by
        intro o h
        obtain ⟨mem,test⟩ := List.mem_filter.mp h
        have hi := (bounds _ mem).2
        rw [Nat.pow_succ, Nat.mul_two, ← Nat.add_assoc] at hi
        simp only [left, Bool.not_eq_true', decide_eq_false_iff_not] at test
        exact ⟨Nat.le_of_not_lt test, hi⟩)
      refine ⟨(lp.append rp).trans (List.filter_append_perm left xs),
        List.pairwise_append.mpr ⟨ls,rs,?_⟩⟩
      intro a ha b hb
      have h := (List.mem_filter.mp (lp.subset ha)).2
      have k := (List.mem_filter.mp (rp.subset hb)).2
      simp only [left, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h k
      exact Nat.le_trans (Nat.le_of_lt h) (Nat.le_of_not_lt k)

@[expose] def sortIds := sortById DarkCowOrder.orderId

/-- Both the arrival stream and the two-sided clearing are committed in ID order.
The ledger rejects repeated IDs. The preimage has no side-count prefix. -/
@[expose] def canonicalOrders (xs : List DarkCowOrder) := sortIds 64 0 xs

theorem canonicalOrders_spec (xs : List DarkCowOrder) :
    (canonicalOrders xs).Perm xs ∧
      (canonicalOrders xs).Pairwise (fun x y => x.orderId.toNat ≤ y.orderId.toNat) :=
  sortById_spec DarkCowOrder.orderId 64 0 xs fun x _ => ⟨Nat.zero_le _, x.orderId.toNat_lt⟩

private theorem strictIds (xs : List DarkCowOrder) (h : (xs.map DarkCowOrder.orderId).Nodup) :
    (canonicalOrders xs).Pairwise fun a b => a.orderId.toNat < b.orderId.toNat := by
  obtain ⟨perm,sorted⟩ := canonicalOrders_spec xs
  have diff : (canonicalOrders xs).Pairwise (fun a b => a.orderId ≠ b.orderId) :=
    List.pairwise_map.mp ((perm.map DarkCowOrder.orderId).nodup_iff.mpr h)
  exact (sorted.and diff).imp fun h => Nat.lt_of_le_of_ne h.1 (fun e => h.2 (UInt64.toNat_inj.mp e))


@[expose] def darkCowCommit (H : Hash256 → Hash256 → Hash256) (epoch op : UInt64)
    (orders : List DarkCowOrder) : Hash256 :=
  (canonicalOrders orders).foldl (fun acc o =>
    H acc (H ⟨o.orderId, UInt64.ofNat o.limitPrice, UInt64.ofNat o.quantity, o.revenueCap⟩
      ⟨if o.isBuy then 1 else 0, 0, 0, 0x434F574F52444552⟩))
    ⟨epoch, op, 0, 0x434F574241544348⟩

theorem darkCowCommit_permutation (H : Hash256 → Hash256 → Hash256) (epoch op : UInt64)
    (xs ys : List DarkCowOrder) (unique : (xs.map DarkCowOrder.orderId).Nodup)
    (perm : xs.Perm ys) : darkCowCommit H epoch op xs = darkCowCommit H epoch op ys := by
  have hp : (canonicalOrders xs).Perm (canonicalOrders ys) :=
    (canonicalOrders_spec xs).1.trans (perm.trans (canonicalOrders_spec ys).1.symm)
  have e := List.Perm.eq_of_pairwise (fun a b _ _ ab ba => False.elim ((Nat.lt_asymm ab ba)))
    (strictIds xs unique) (strictIds ys ((perm.map _).nodup_iff.mp unique)) hp
  unfold darkCowCommit
  rw [e]

@[expose] def batchMatches (H : Hash256 → Hash256 → Hash256)
    (b : DarkCowBatch) (orders : List DarkCowOrder) : Bool :=
  orders.all (fun o => decide (o.limitPrice < u64Ceiling ∧ o.quantity < u64Ceiling)) &&
  decide (orders.map DarkCowOrder.orderId).Nodup &&
  (darkCowCommit H b.epoch b.operatorId orders == b.orderHash) &&
  decide ((orders.map (fun o => o.revenueCap.toNat)).sum ≤ b.maxBatchRevenue ∧
    b.maxBatchRevenue ≤ b.slashBond)

/-- Identifiable abort is an authenticated MPC output in the ledger. Consume
the escrow once, charge the named operator and preserve the order commitment. -/
structure DarkCowAbort where
  epoch : UInt64
  operatorId : UInt64
  orderHash : Hash256

@[expose] def slashDarkCowAbort (H : Hash256 → Hash256 → Hash256) (b : DarkCowBatch)
    (orders : List DarkCowOrder) (event : DarkCowAbort) : Option (Nat × DarkCowBatch) :=
  if batchMatches H b orders && (event.epoch == b.epoch) &&
      (event.operatorId == b.operatorId) && (event.orderHash == b.orderHash) && b.slashBond != 0
  then some (b.slashBond, { b with slashBond := 0 }) else none

theorem darkCow_abort_penalty (H : Hash256 → Hash256 → Hash256) (b : DarkCowBatch)
    (orders : List DarkCowOrder) (e : DarkCowAbort) (fee : Nat) (next : DarkCowBatch)
    (ok : slashDarkCowAbort H b orders e = some (fee,next)) :
    (orders.map (fun o => o.revenueCap.toNat)).sum ≤ b.maxBatchRevenue ∧
    b.maxBatchRevenue ≤ fee ∧ e.operatorId = b.operatorId ∧ next.orderHash = b.orderHash ∧
    slashDarkCowAbort H next orders e = none := by
  unfold slashDarkCowAbort at ok
  split at ok
  · rename_i h
    simp only [batchMatches, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    cases ok
    exact ⟨h.1.1.1.1.2.1, h.1.1.1.1.2.2, h.1.1.2, rfl, by simp [slashDarkCowAbort]⟩
  · cases ok

@[expose] def buyOrderSlackOk (p : Nat) (pair : DarkCowOrder × Nat) : Bool :=
  let (o, f) := pair
  o.isBuy && decide (f ≤ o.quantity ∧ (0 < f → p ≤ o.limitPrice) ∧
    (p < o.limitPrice → f = o.quantity))

@[expose] def sellOrderSlackOk (p : Nat) (pair : DarkCowOrder × Nat) : Bool :=
  let (o, f) := pair
  !o.isBuy && decide (f ≤ o.quantity ∧ (0 < f → o.limitPrice ≤ p) ∧
    (o.limitPrice < p → f = o.quantity))

@[expose] def checkDarkCowClearing (H : Hash256 → Hash256 → Hash256) (b : DarkCowBatch)
    (clr : DarkCowClearing) : Bool :=
  (listSumNat (clr.buyOrders.map Prod.snd) == listSumNat (clr.sellOrders.map Prod.snd)) &&
  clr.buyOrders.all (buyOrderSlackOk clr.clearPrice) &&
  clr.sellOrders.all (sellOrderSlackOk clr.clearPrice) && batchMatches H b clr.orders

theorem checkDarkCowClearing_supply_eq_demand (H : Hash256 → Hash256 → Hash256)
    (b : DarkCowBatch) (clr : DarkCowClearing) (ok : checkDarkCowClearing H b clr = true) :
    listSumNat (clr.buyOrders.map Prod.snd) = listSumNat (clr.sellOrders.map Prod.snd) ∧
    (∀ o f, (o,f) ∈ clr.buyOrders → f ≤ o.quantity ∧ (0 < f → clr.clearPrice ≤ o.limitPrice) ∧
      (clr.clearPrice < o.limitPrice → f = o.quantity)) ∧
    (∀ o f, (o,f) ∈ clr.sellOrders → f ≤ o.quantity ∧ (0 < f → o.limitPrice ≤ clr.clearPrice) ∧
      (o.limitPrice < clr.clearPrice → f = o.quantity)) ∧
    darkCowCommit H b.epoch b.operatorId clr.orders = b.orderHash ∧ b.maxBatchRevenue ≤ b.slashBond := by
  simp only [checkDarkCowClearing, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    batchMatches, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨h, buys⟩, sells⟩, hb⟩ := ok
  refine ⟨h, ?_, ?_, hb.1.2, hb.2.2⟩
  · intro o f hm
    have hf := buys (o,f) hm
    simp only [buyOrderSlackOk, Bool.and_eq_true, decide_eq_true_eq] at hf
    exact hf.2
  · intro o f hm
    have hf := sells (o,f) hm
    simp only [sellOrderSlackOk, Bool.and_eq_true, decide_eq_true_eq] at hf
    exact hf.2

theorem darkCow_zero_trade_rejected (H : Hash256 → Hash256 → Hash256) (b : DarkCowBatch) :
    let buy : DarkCowOrder := ⟨100,10,true,0,1000⟩
    let sell : DarkCowOrder := ⟨1,10,false,1,10⟩
    buyOrderSlackOk 50 (buy,0) = false ∧ sellOrderSlackOk 50 (sell,0) = false ∧
    checkDarkCowClearing H b ⟨50,[(buy,0)],[(sell,0)]⟩ = false := by
  intro buy sell
  have hb : buyOrderSlackOk 50 (buy,0) = false := by decide
  exact ⟨hb, by decide, by simp [checkDarkCowClearing, hb]⟩

/-- Rolling `PendingCut` partial fill splitting `totalQty` into `(filled, residual)`. -/
@[expose] def rollPendingCutPartialFill (totalQty fillQty : Nat) : Option (Nat × Nat) :=
  if fillQty ≤ totalQty then some (fillQty, totalQty - fillQty) else none

/-- Rolling `PendingCut` partial fills conserve total order quantity identically. -/
theorem rollPendingCutPartialFill_conserves_quantity (totalQty fillQty filled residual : Nat)
    (hOk : rollPendingCutPartialFill totalQty fillQty = some (filled, residual)) :
    filled + residual = totalQty := by
  unfold rollPendingCutPartialFill at hOk
  by_cases hLe : fillQty ≤ totalQty
  · simp only [hLe, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hOk
    omega
  · simp only [hLe, ↓reduceIte] at hOk
    cases hOk

/-- Positive residuals retain the order identity, side, limit and cap. Only
the remaining quantity is eligible for inclusion in the next batch. -/
@[expose] def DarkCowClearing.residuals (clr : DarkCowClearing) : List DarkCowOrder :=
  (clr.buyOrders ++ clr.sellOrders).filterMap fun (o,f) => do
    let (_,r) ← rollPendingCutPartialFill o.quantity f
    if r == 0 then none else some { o with quantity := r }

/-- Consume an accepted clearing and recommit its unfilled orders under the
next epoch. Reject epoch rollover instead of reusing an old domain. -/
@[expose] def applyDarkCowClearing (H : Hash256 → Hash256 → Hash256)
    (b : DarkCowBatch) (clr : DarkCowClearing) : Option (List DarkCowOrder × DarkCowBatch) :=
  if checkDarkCowClearing H b clr && b.epoch != 0xffffffffffffffff then
    let xs := clr.residuals
    some (xs, { b with epoch := b.epoch + 1, orderHash := darkCowCommit H (b.epoch+1) b.operatorId xs })
  else none

theorem applyDarkCowClearing_roll (H : Hash256 → Hash256 → Hash256)
    (b : DarkCowBatch) (clr : DarkCowClearing) (xs : List DarkCowOrder) (next : DarkCowBatch)
    (ok : applyDarkCowClearing H b clr = some (xs,next)) :
    next.epoch = b.epoch + 1 ∧ next.orderHash = darkCowCommit H next.epoch next.operatorId xs ∧
    (∀ o f, (o,f) ∈ clr.buyOrders ++ clr.sellOrders → f ≤ o.quantity ∧
      (f < o.quantity → {o with quantity := o.quantity - f} ∈ xs)) ∧
    (∀ r ∈ xs, ∃ o f, (o,f) ∈ clr.buyOrders ++ clr.sellOrders ∧
      f + r.quantity = o.quantity ∧ r.quantity > 0 ∧ r = {o with quantity := r.quantity}) := by
  unfold applyDarkCowClearing at ok
  split at ok
  · rename_i test
    cases ok
    have h := checkDarkCowClearing_supply_eq_demand H b clr (Bool.and_eq_true_iff.mp test).1
    refine ⟨rfl, rfl, ?_, ?_⟩
    · intro o f hm
      have le : f ≤ o.quantity := by
        rcases List.mem_append.mp hm with m | m
        · exact (h.2.1 o f m).1
        · exact (h.2.2.1 o f m).1
      refine ⟨le, fun lt => List.mem_filterMap.mpr ⟨(o,f), hm, ?_⟩⟩
      simp [rollPendingCutPartialFill, le, Nat.ne_of_gt (Nat.sub_pos_of_lt lt)]
    · intro r hr
      obtain ⟨⟨o,f⟩,hm,he⟩ := List.mem_filterMap.mp hr
      refine ⟨o,f,hm,?_⟩
      simp only [rollPendingCutPartialFill] at he
      split at he
      · rename_i bound
        simp only [bind, Option.bind, beq_iff_eq] at he
        split at he
        · contradiction
        · cases he
          dsimp only
          exact ⟨by omega, by omega, rfl⟩
      · cases he
  · cases ok

theorem darkCow_interleaved_partial_fill (H : Hash256 → Hash256 → Hash256) :
    let x : DarkCowOrder := ⟨10,1,true,1,1⟩
    let y : DarkCowOrder := ⟨10,2,false,2,1⟩
    let z : DarkCowOrder := ⟨10,3,true,3,1⟩
    let b : DarkCowBatch := ⟨1,7,darkCowCommit H 1 7 [x,y,z],3,3⟩
    let clr : DarkCowClearing := ⟨10,[(x,1),(z,1)],[(y,2)]⟩
    checkDarkCowClearing H b clr = true ∧ clr.residuals = [{z with quantity := 2}] := by
  intro x y z b clr
  refine ⟨?_,rfl⟩
  have same := darkCowCommit_permutation H 1 7 [x,z,y] [x,y,z] (by decide)
    ((List.Perm.swap y z []).cons x)
  simp only [checkDarkCowClearing, batchMatches, b, clr, DarkCowClearing.orders,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, same, beq_self_eq_true]
  rfl

end Aurora.Protocol.CustodyAndSettlement
end
