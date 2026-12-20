module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.DreggFi.DarkVenues
public import Aurora.Protocol.DreggFi.SeniorShares
public import Aurora.Protocol.Custody.JortsAndPir

set_option autoImplicit false

public section

namespace Aurora.Protocol.DreggFiSpine

open Aurora.Prelude
open Aurora.Proof.MBP (consFin)

/-!
A copy group submits **one** bid to a covered two-tick auction. Splitting
that bid into individual orders would let a manager win a marginal tie
ahead of followers. Instead all vaults commit the same roster, share
allocations, batch slot, pair and limits. The master signs the execution.
Each follower uses its program and registered peer under P12.

The external ledger authenticates the current slot, transaction signers,
asset registry (including the payment share token), pool and strategy
anchor. It replaces this whole pool atomically. These guarantees concern
fills through this mandate, not unrelated outside trades by the manager.
-/

/-- The opening is the lending ledger itself. User zero provides cover.
The tail is the master followed by one or more followers. -/
abbrev CopyLedger (m n : Nat) := LendPool m (n + 3)

structure CopyMandate (m n : Nat) where
  good : Fin m
  payment : Fin m
  start : Nat
  clearAt : Nat
  grid : Nat
  ask : FlowOrder
  bid : FlowOrder
  vaultId : Fin (n + 2) → UInt64
  allocation : Fin (n + 2) → ShareAmount

structure CopyBatch (n : Nat) where
  cert : TwoTickCert
  signatures : Fin (n + 3) → List Hash256

variable {m n : Nat}

@[expose] def CopyMandate.book (p : CopyMandate m n) (j : Fin 2) : FlowOrder :=
  if j.val = 0 then p.ask else p.bid

@[expose] def CopyMandate.total (p : CopyMandate m n) : Nat :=
  ((List.finRange (n + 2)).map p.allocation).sum

@[expose] def copyLots (allocation total : ShareAmount) (volume : Nat) :=
  allocation * volume / total

/-- Only whole lots are eligible. Settlement checks exact division for
every member and refuses the entire batch if anyone would lose dust. -/
@[expose] def CopyMandate.award (p : CopyMandate m n) (volume : Nat) (i : Fin (n + 2)) :=
  copyLots (p.allocation i) p.total volume

@[expose] def CopyMandate.digest (p : CopyMandate m n) (H : Compress)
    (root : Hash256) (master : UInt64) : Hash256 :=
  let order := fun (o : FlowOrder) =>
    H ⟨o.order.orderId, o.order.revenueCap, o.order.isBuy.toNat.toUInt64, 0⟩
      (H (natDigest H o.maxRatePerSlot)
        (H (natDigest H o.order.limitPrice) (natDigest H o.order.quantity)))
  let header := [m, n, p.good.val, p.payment.val, p.start, p.clearAt, p.grid].foldl
    (fun acc v => H acc (natDigest H v)) (H ⟨0x434f5059424944, master, 0, 0⟩ root)
  (List.finRange (n + 2)).foldl (fun acc i =>
    H acc (H ⟨p.vaultId i, 0, 0, 0⟩ (natDigest H (p.allocation i))))
    (H header (H (order p.ask) (order p.bid)))

/-- Signatures are per transition. Mandates are in the authenticated
pre-state, so a solver cannot choose the roster after seeing the price. -/
@[expose] def checkCopyRow (H : Compress) (now : Nat) (expected : Hash256)
    (total : ShareAmount) (p : CopyMandate m n) (s : CopyLedger m n)
    (b : CopyBatch n) (i : Fin (n + 2)) : Bool :=
  let u := s.users i.succ
  let signers := b.signatures i.succ
  let c := u.vault.custody
  let q := copyLots (p.allocation i) total b.cert.volume
  accountOk H u && c.authorizes signers &&
    decide (u.vault.vaultId = p.vaultId i ∧ u.vault.mandateDigest = expected ∧
      c.programPda ∈ signers ∧ (if i.val = 0 then c.ownerKey else c.peerOrRecoveryKey) ∈ signers ∧
      u.lastSlot < now ∧ p.allocation i ≤ u.cash p.payment ∧
      q * b.cert.priceTick ≤ p.allocation i ∧ 0 < q ∧
      q * total = p.allocation i * b.cert.volume)

@[expose] def copyMemberReady (H : Compress) (now : Nat) (root : Hash256)
    (master : UInt64) (p : CopyMandate m n) (s : CopyLedger m n)
    (b : CopyBatch n) (i : Fin (n + 2)) : Bool :=
  checkCopyRow H now (p.digest H root master) p.total p s b i

/-- Full seller inventory and pooled bid limit must be funded from
spendable cash. No borrowing against post-trade proceeds. -/
@[expose] def checkCopyBatch (H : Compress) (now : Nat) (root : Hash256) (master : UInt64)
    (p : CopyMandate m n) (s : CopyLedger m n) (b : CopyBatch n) : Bool :=
  let expected := p.digest H root master
  let total := p.total
  checkTwoTickClearing (now - p.start) p.grid p.book b.cert (fun _ => b.cert.volume) &&
  ownerAuthorized H (s.users 0) (b.signatures 0) &&
  decide (p.start < now ∧ now = p.clearAt ∧ p.good ≠ p.payment ∧
    0 < b.cert.priceTick ∧ 0 < b.cert.volume ∧ 0 < p.total ∧
    p.ask.order.isBuy = false ∧ p.bid.order.isBuy = true ∧
    p.ask.order.orderId = (s.users 0).vault.vaultId ∧
    p.bid.order.orderId = master ∧ p.vaultId 0 = master ∧
    p.ask.order.quantity ≤ (s.users 0).cash p.good ∧
    p.bid.order.quantity * p.bid.order.limitPrice ≤ p.total ∧
    (s.reserve.vault.vaultId :: (List.finRange (n + 3)).map fun j =>
      (s.users j).vault.vaultId).Nodup ∧
    ∀ i, checkCopyRow H now expected total p s b i = true)

@[expose] def copyResult (H : Compress) (now : Nat) (p : CopyMandate m n)
    (s : CopyLedger m n) (c : TwoTickCert) : CopyLedger m n :=
  let seller := s.users 0
  let paid := refresh H {seller with
    cash := addAt (subAt seller.cash p.good c.volume) p.payment (c.volume * c.priceTick)}
  let total := p.total
  let buyers := fun i =>
    let u := s.users i.succ
    let q := copyLots (p.allocation i) total c.volume
    refresh H {u with
      cash := addAt (subAt u.cash p.payment (q * c.priceTick)) p.good q
      lastSlot := now, usedNotional := q * c.priceTick}
  ⟨consFin paid buyers, s.reserve⟩

@[expose] def settleCopyBatch (H : Compress) (now : Nat) (root : Hash256) (master : UInt64)
    (p : CopyMandate m n) (s : CopyLedger m n) (b : CopyBatch n) : Option (CopyLedger m n) :=
  if checkCopyBatch H now root master p s b then some (copyResult H now p s b.cert) else none

/-- Consequences for actual account deltas, including both sides of
the trade and the program's inability to authorize a member by itself. -/
structure CopyExecution (H : Compress) (now : Nat) (root : Hash256) (master : UInt64)
    (p : CopyMandate m n) (s : CopyLedger m n) (b : CopyBatch n) (z : CopyLedger m n) : Prop where
  slot : now = p.clearAt
  identity : (s.users (0 : Fin (n + 2)).succ).vault.vaultId = master
  price : 0 < b.cert.priceTick
  volume : 0 < b.cert.volume
  weight : 0 < p.total
  clearing : checkTwoTickClearing (now - p.start) p.grid p.book b.cert (fun _ => b.cert.volume) = true
  allocated : ((List.finRange (n + 2)).map (p.award b.cert.volume)).sum = b.cert.volume
  cover : ownerAuthorized H (s.users 0) (b.signatures 0) = true ∧
    b.cert.volume ≤ p.ask.order.quantity ∧ p.ask.order.quantity ≤ (s.users 0).cash p.good ∧
    (z.users 0).cash p.good + b.cert.volume = (s.users 0).cash p.good ∧
    (z.users 0).cash p.payment = (s.users 0).cash p.payment + b.cert.volume * b.cert.priceTick
  member : ∀ i : Fin (n + 2),
    let u := s.users i.succ
    let v := z.users i.succ
    let q := p.award b.cert.volume i
    let sig := b.signatures i.succ
    u.vault.vaultId = p.vaultId i ∧ u.vault.mandateDigest = p.digest H root master ∧
    u.vault.custody.authorizes sig = true ∧ u.vault.custody.programPda ∈ sig ∧
    (if i.val = 0 then u.vault.custody.ownerKey else u.vault.custody.peerOrRecoveryKey) ∈ sig ∧
    u.lastSlot < now ∧ v.lastSlot = now ∧ accountOk H v = true ∧
    0 < q ∧ q * p.total = p.allocation i * b.cert.volume ∧
    v.cash p.good = u.cash p.good + q ∧
    v.cash p.payment + q * b.cert.priceTick = u.cash p.payment ∧
    v.debt = u.debt ∧ v.collateral = u.collateral
  protectedReserve : z.reserve = s.reserve ∧ ∀ a, totalDebt z a = totalDebt s a


private theorem allocation_sum (p : CopyMandate m n) (v : Nat) (positive : 0 < p.total)
    (exactLots : ∀ i, p.award v i * p.total = p.allocation i * v) :
    ((List.finRange (n + 2)).map (p.award v)).sum = v := by
  have weighted (l : List (Fin (n + 2))) :
      (l.map (p.award v)).sum * p.total = (l.map p.allocation).sum * v := by
    induction l with
    | nil => rw [List.map_nil, List.sum_nil, List.map_nil, List.sum_nil, Nat.zero_mul, Nat.zero_mul]
    | cons i is ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
        Nat.add_mul, Nat.add_mul, exactLots, ih]
  apply Nat.eq_of_mul_eq_mul_right positive
  rw [weighted, Nat.mul_comm v]
  rfl

variable {H : Compress} {now : Nat} {root : Hash256} {master : UInt64}
  {p : CopyMandate m n} {s z : CopyLedger m n} {b : CopyBatch n}

/-- Check a single member without trusting a caller-supplied share total
or digest. The full batch computes those two values once for all rows. -/
theorem copyFill_member_ready
    (ok : settleCopyBatch H now root master p s b = some z) (i : Fin (n + 2)) :
    copyMemberReady H now root master p s b i = true := by
  unfold settleCopyBatch at ok
  split at ok
  · next gate =>
    simp only [checkCopyBatch, Bool.and_eq_true, decide_eq_true_eq] at gate
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rows⟩ := gate
    exact rows i
  · cases ok

/-- The member quantifier includes the master and every follower. All
receive strictly positive fills in the same slot at the unique two-tick
price, each exactly proportional to their committed share allocation.
If even one division would round, this theorem rules out settlement. -/
theorem proRata_copyFill_no_frontrun
    (ok : settleCopyBatch H now root master p s b = some z) :
    CopyExecution H now root master p s b z := by
  unfold settleCopyBatch at ok
  split at ok
  · next gate =>
    cases ok
    simp only [checkCopyBatch, Bool.and_eq_true, decide_eq_true_eq] at gate
    obtain ⟨⟨tick, signed⟩, _, slot, distinct, price, vol, positive, _, _, _, _, id,
      funded, _, _, all⟩ := gate
    simp only [checkCopyRow, Bool.and_eq_true, decide_eq_true_eq] at all
    have cap : b.cert.volume ≤ p.ask.order.quantity :=
      Nat.le_trans (twoTick_rate tick 0) (Nat.min_le_left _ _)
    refine ⟨slot, (all 0).2.1.trans id, price, vol, positive, tick,
      allocation_sum p _ positive (fun i => ?_), ⟨signed, cap, funded, ?_, ?_⟩,
      fun i => ?_, rfl, fun a => ?_⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := all i
      exact h
    · change addAt (subAt _ p.good _) p.payment _ p.good + _ = _
      rw [addAt, ite_eq_right distinct, subAt, ite_eq_left rfl, Nat.sub_add_cancel (Nat.le_trans cap funded)]
    · change addAt (subAt _ p.good _) p.payment _ p.payment = _
      rw [addAt, ite_eq_left rfl, subAt, ite_eq_right (Ne.symm distinct)]
    · obtain ⟨⟨_, auth⟩, vid, mandate, pda, key, time, cash, bound, pos, lots⟩ := all i
      refine ⟨vid, mandate, auth, pda, key, time, rfl, accountOk_refresh _ _, pos, lots,
        ?_, ?_, rfl, rfl⟩
      · change addAt (subAt _ p.payment _) p.good _ p.good = _
        rw [CopyMandate.award, addAt, ite_eq_left rfl, subAt, ite_eq_right distinct]
      · change addAt (subAt _ p.payment _) p.good _ p.payment + _ = _
        rw [CopyMandate.award, addAt, ite_eq_right (Ne.symm distinct), subAt, ite_eq_left rfl,
          Nat.sub_add_cancel (Nat.le_trans bound cash)]
    · unfold totalDebt
      apply congrArg List.sum
      apply congrArg (fun f => (List.finRange (n + 3)).map f)
      funext j
      cases j using Fin.cases <;> rfl
  · cases ok

/-- The solver cannot choose a different volume, price, or resulting
state by changing its certificate or signature ordering. -/
theorem copyFill_unique {b' : CopyBatch n} {z' : CopyLedger m n}
    (left : settleCopyBatch H now root master p s b = some z)
    (right : settleCopyBatch H now root master p s b' = some z') :
    b.cert = b'.cert ∧ z = z' := by
  have he := (twoTick_unique_fills (proRata_copyFill_no_frontrun left).clearing
    (proRata_copyFill_no_frontrun right).clearing).1
  refine ⟨he, ?_⟩
  unfold settleCopyBatch at left right
  split at left <;> cases left
  split at right <;> cases right
  rw [he]

/-- The last-slot meter belongs to the authenticated account, so the
same mandate cannot execute a second time, even with fresh signatures. -/
theorem copyFill_consumed (ok : settleCopyBatch H now root master p s b = some z)
    (later : Nat) (next : CopyBatch n) :
    settleCopyBatch H later root master p z next = none := by
  cases h : settleCopyBatch H later root master p z next with
  | none => rfl
  | some z' =>
    have first := proRata_copyFill_no_frontrun ok
    have second := proRata_copyFill_no_frontrun h
    obtain ⟨_, _, _, _, _, _, post, _⟩ := first.member 0
    obtain ⟨_, _, _, _, _, pre, _⟩ := second.member 0
    rw [post, first.slot, second.slot] at pre
    exact (Nat.lt_irrefl _ pre).elim

/-- A member can compare the actual credit in its vault with the
master's credit directly, without trusting the total volume. -/
theorem copyFill_pairwise
    (ok : settleCopyBatch H now root master p s b = some z) (i j : Fin (n + 2)) :
    let received := fun (k : Fin (n + 2)) =>
      (z.users k.succ).cash p.good - (s.users k.succ).cash p.good
    received i * p.allocation j = received j * p.allocation i := by
  have done := proRata_copyFill_no_frontrun ok
  obtain ⟨_, _, _, _, _, _, _, _, _, li, gi, _⟩ := done.member i
  obtain ⟨_, _, _, _, _, _, _, _, _, lj, gj, _⟩ := done.member j
  dsimp only
  rw [gi, gj, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  apply Nat.eq_of_mul_eq_mul_right done.weight
  rw [Nat.mul_right_comm _ (p.allocation j), li, Nat.mul_right_comm (p.award _ j), lj,
    Nat.mul_right_comm, Nat.mul_right_comm (p.allocation j), Nat.mul_comm (p.allocation i)]

private theorem copySum_add {k : Nat} (f g h : Fin k → Nat) (eq : ∀ i, f i + g i = h i)
    (l : List (Fin k)) :
    (l.map f).sum + (l.map g).sum = (l.map h).sum := by
  induction l with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.add_assoc, Nat.add_left_comm _ (g i), ih, ← Nat.add_assoc, eq]

private theorem copySum_mul {k : Nat} (f : Fin k → Nat) (c : Nat) (l : List (Fin k)) :
    (l.map fun i => f i * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => exact (Nat.zero_mul _).symm
  | cons i is ih => rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih, Nat.add_mul]

-- Derive the head/tail enumeration directly from the constructive fold.
-- The standard extensional proof of List.finRange_succ uses choice.
private theorem copyRange_cons {k : Nat} :
    List.finRange (k + 1) = 0 :: (List.finRange k).map Fin.succ := by
  have commute {α β : Type} (g : α → β) (r : Nat) (f : Fin r → α) :
      (List.ofFn f).map g = List.ofFn (fun i => g (f i)) := by
    induction r with
    | zero => rfl
    | succ r ih =>
      unfold List.ofFn
      rw [Fin.foldr_succ, Fin.foldr_succ (n := r), List.map_cons]
      exact congrArg (List.cons _) (ih (fun i => f i.succ))
  unfold List.finRange
  rw [commute, List.ofFn, Fin.foldr_succ]
  rfl

/-- Conservation is over the actual lending users, including the seller.
It holds for every asset and therefore for every senior share index, even
if the lender accrues between enrollment and the clearing slot. -/
theorem copyFill_share_conservation
    (ok : settleCopyBatch H now root master p s b = some z) (a : Fin m) (index : Nat) :
    let balance := fun (pool : CopyLedger m n) =>
      ((List.finRange (n + 3)).map fun j => (pool.users j).cash a).sum
    balance z = balance s ∧
    seniorValueRay index (balance z) = seniorValueRay index (balance s) := by
  intro balance
  suffices same : balance z = balance s from ⟨same, congrArg (seniorValueRay index) same⟩
  have done := proRata_copyFill_no_frontrun ok
  obtain ⟨_, _, _, sold, paid⟩ := done.cover
  simp only [balance, copyRange_cons (k := n + 2), List.map_cons, List.map_map,
    Function.comp_def, List.sum_cons]
  if g : a = p.good then
    subst a
    have buys := copySum_add (fun i : Fin (n + 2) => (s.users i.succ).cash p.good)
      (p.award b.cert.volume) (fun i => (z.users i.succ).cash p.good)
      (fun i => by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, gain, _⟩ := done.member i
        exact gain.symm) (List.finRange _)
    rw [done.allocated] at buys
    rw [← buys, Nat.add_comm _ b.cert.volume, ← Nat.add_assoc, sold]
  else if q : a = p.payment then
    subst a
    have costs := copySum_add (fun i : Fin (n + 2) => (z.users i.succ).cash p.payment)
      (fun i => p.award b.cert.volume i * b.cert.priceTick) (fun i => (s.users i.succ).cash p.payment)
      (fun i => by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, cost, _⟩ := done.member i
        exact cost) (List.finRange _)
    rw [copySum_mul, done.allocated] at costs
    rw [paid, Nat.add_assoc, Nat.add_comm (b.cert.volume * b.cert.priceTick), costs]
  else
    unfold settleCopyBatch at ok
    split at ok
    · cases ok
      have same (j : Fin (n + 3)) : ((copyResult H now p s b.cert).users j).cash a =
          (s.users j).cash a := by
        cases j using Fin.cases with
        | zero =>
          change addAt (subAt _ p.good _) p.payment _ a = _
          rw [addAt, ite_eq_right q, subAt, ite_eq_right g]
        | succ i =>
          change addAt (subAt _ p.payment _) p.good _ a = _
          rw [addAt, ite_eq_right g, subAt, ite_eq_right q]
      simp only [same]
    · cases ok


private def copyWitnessMandate : CopyMandate 2 0 :=
    ⟨0, 1, 0, 1, 4, ⟨⟨2, 3, false, 0x8000000000000000, 0⟩, 3⟩, ⟨⟨3, 3, true, 1, 0⟩, 3⟩,
      fun i => if i.val = 0 then 1 else 2, fun i => if i.val = 0 then 3 else 6⟩

private theorem copyWitnessClearing :
    checkTwoTickClearing 1 4 copyWitnessMandate.book ⟨2, 2, 3, 4⟩ (fun _ => 3) = true := by
  unfold checkTwoTickClearing
  exact Bool.and_eq_true_iff.mpr ⟨rfl, decide_eq_true ⟨rfl, by decide⟩⟩

/-- Three units sell for six shares. The master receives one unit, the
follower receives two. The follower's owner key is absent. -/
theorem copyFill_funded_witness (H : Compress) (root : Hash256) :
    ∃ (p : CopyMandate 2 0) (s z : CopyLedger 2 0) (b : CopyBatch 0),
      settleCopyBatch H 1 root 1 p s b = some z ∧ b.cert.priceTick = 2 ∧
      (z.users 1).cash p.good = 1 ∧ (z.users 2).cash p.good = 2 ∧
      (z.users 0).cash p.payment = 6 ∧
      (s.users 2).vault.custody.ownerKey ∉ b.signatures 2 := by
  let p := copyWitnessMandate
  let keys : ThreeKeyCustody := ⟨⟨0,0,0,0⟩,⟨1,0,0,0⟩,⟨2,0,0,0⟩⟩
  let wallet := fun (id : UInt64) (goods shares : Nat) =>
    let v : BonsaiVault := ⟨id, keys, p.digest H root 1, default, 0, 0, 0, default⟩
    refresh H (⟨v, fun a => if a.val = 0 then goods else shares,
      fun _ => 0, fun _ => 0, 0, 0, 0⟩ : Account 2)
  let s : CopyLedger 2 0 := ⟨consFin (wallet 0x8000000000000000 3 0) (fun i => wallet (p.vaultId i) 0 (p.allocation i)),
    wallet 3 0 0⟩
  let b : CopyBatch 0 := ⟨⟨2, 2, 3, 4⟩, fun j =>
    [keys.programPda, if j.val = 2 then keys.peerOrRecoveryKey else keys.ownerKey]⟩
  have valid : keys.valid = true := by
    rw [ThreeKeyCustody.valid, decide_eq_true_eq]
    exact ⟨fun e => absurd (congrArg Hash256.w0 e) (by decide : (0 : UInt64) ≠ 1),
      fun e => absurd (congrArg Hash256.w0 e) (by decide : (0 : UInt64) ≠ 2),
      fun e => absurd (congrArg Hash256.w0 e) (by decide : (1 : UInt64) ≠ 2)⟩
  have auth (j : Fin 3) : keys.authorizes (b.signatures j) = true := by
    rw [ThreeKeyCustody.authorizes, valid, Bool.true_and, decide_eq_true_eq]
    refine .inr ⟨List.mem_cons_self, ?_⟩
    if e : j.val = 2 then
      exact .inr (List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl (ite_eq_left e).symm)))
    else
      exact .inl (List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl (ite_eq_right e).symm)))
  have absent : keys.ownerKey ∉ [keys.programPda,keys.peerOrRecoveryKey] := by
    rw [ThreeKeyCustody.valid, decide_eq_true_eq] at valid
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact fun e => e.elim (Ne.symm valid.1) valid.2.2
  refine ⟨p, s, copyResult H 1 p s b.cert, b, ?_, rfl, ?_, ?_, ?_, absent⟩
  · unfold settleCopyBatch
    apply ite_eq_left
    simp only [checkCopyBatch, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨?_, ?_⟩, by decide, rfl, by decide, by decide, by decide, by decide,
      rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _, ?_, fun i => ?_⟩
    · exact copyWitnessClearing
    · rw [ownerAuthorized, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨accountOk_refresh _ _, auth 0⟩, List.mem_cons_of_mem _ List.mem_cons_self⟩
    · exact show [(3 : UInt64),0x8000000000000000,1,2].Nodup by decide
    · simp only [checkCopyRow, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨accountOk_refresh _ _, auth i.succ⟩, rfl, rfl, List.mem_cons_self, ?_,
        Nat.zero_lt_succ 0, Nat.le_refl _, ?_, ?_, ?_⟩
      · change (if i.val = 0 then keys.ownerKey else keys.peerOrRecoveryKey) ∈ b.signatures i.succ
        cases i using Fin.cases with
        | zero => exact List.mem_cons_of_mem _ List.mem_cons_self
        | succ j =>
          have e : j = 0 := by revert j; decide
          subst j
          exact List.mem_cons_of_mem _ List.mem_cons_self
      all_goals revert i; decide
  · change 0 + p.award 3 0 = 1
    decide
  · change 0 + p.award 3 1 = 2
    decide
  · change 0 + 3 * 2 = 6
    decide

/-! ## Transaction authentication

The public adapter pins the current lending root and program authority,
the chain/venue domain, and the registered keys. Instantiate `verify`
with `Aurora.Protocol.CustodyAndDreggFi.verifyJortsKeccakWire`; key
registration and one-time leaf allocation belong to custody. The private
batch contains only a clearing certificate and signature bytes. The
program contributes its PDA only on this guarded transition.
-/

open Aurora.Protocol.CustodyAndDreggFi (JortsProfile)

structure CopySigningKey where
  profile : JortsProfile
  seed : ByteArray
  root : ByteArray

structure CopyAuthority where
  domain : Hash256
  program : Hash256
  previous : Hash256
  directory : Hash256 → Option CopySigningKey
  verify : JortsProfile → ByteArray → ByteArray → Hash256 → ByteArray → Bool

structure SignedCopyBatch (n : Nat) where
  cert : TwoTickCert
  wire : Fin (n + 3) → ByteArray

/-- The seller and master require the owner. The LP uses its registered peer. -/
@[expose] def copySigner (s : CopyLedger m n) (i : Fin (n + 3)) : Hash256 :=
  let k := (s.users i).vault.custody
  if i.val < 2 then k.ownerKey else k.peerOrRecoveryKey

@[expose] def SignedCopyBatch.recover (w : SignedCopyBatch n) (a : CopyAuthority)
    (s : CopyLedger m n) : CopyBatch n :=
  ⟨w.cert, fun i => [a.program, copySigner s i]⟩

/-- All keys sign the same exact transition. The old/new roots cover all
vault commitments and the reserve. The signed terms include both Flow
orders, every member's allocation and the inception anchor. -/
@[expose] def copyPayload (H : Compress) (a : CopyAuthority) (now : Nat)
    (root : Hash256) (master : UInt64) (p : CopyMandate m n) (c : TwoTickCert)
    (z : CopyLedger m n) : Hash256 :=
  let execution := [now, c.priceTick, c.refTick, c.volume, c.gridSize].foldl
    (fun h x => H h (natDigest H x)) (p.digest H root master)
  H execution (H a.previous (lendRoot H z))

@[expose] def copyDomainTag : Hash256 := ⟨0x434f505946494c4c, 1, 0, 0⟩

@[expose] def copyMessage (H : Compress) (a : CopyAuthority) (now : Nat)
    (root : Hash256) (master : UInt64) (p : CopyMandate m n) (c : TwoTickCert)
    (z : CopyLedger m n) : Hash256 :=
  H (H copyDomainTag (H a.domain a.program)) (copyPayload H a now root master p c z)

@[expose] def CopyAuthority.accepts (a : CopyAuthority) (id msg : Hash256) (wire : ByteArray) :
    Bool :=
  match a.directory id with
  | none => false
  | some key => a.verify key.profile key.seed key.root msg wire

/-- Refuse every scalar that would alias a two-word digest input.
Only products in exact arithmetic may exceed the serialization width. -/
@[expose] def wireCopyTerms (now : Nat) (p : CopyMandate m n) (c : TwoTickCert) : Bool :=
  let order := fun (o : FlowOrder) =>
    decide (o.order.limitPrice < 2^128 ∧ o.order.quantity < 2^128 ∧ o.maxRatePerSlot < 2^128)
  order p.ask && order p.bid &&
    decide (m < 2^128 ∧ n + 3 < 2^128 ∧ p.start < 2^128 ∧ p.clearAt < 2^128 ∧
      p.grid < 2^128 ∧ now < 2^128 ∧ c.priceTick < 2^128 ∧ c.refTick < 2^128 ∧
      c.volume < 2^128 ∧ c.gridSize < 2^128 ∧ ∀ i, p.allocation i < 2^128)

@[expose] def wireCopyLedger (s : CopyLedger m n) : Bool :=
  wireAccount s.reserve && decide (∀ i, wireAccount (s.users i) = true)

@[expose] def settleSignedCopy (H : Compress) (a : CopyAuthority) (now : Nat)
    (root : Hash256) (master : UInt64) (p : CopyMandate m n) (s : CopyLedger m n)
    (w : SignedCopyBatch n) : Option (CopyLedger m n) :=
  if wireCopyTerms now p w.cert = true ∧ wireCopyLedger s = true then
    match settleCopyBatch H now root master p s (w.recover a s) with
    | none => none
    | some z =>
      let message := copyMessage H a now root master p w.cert z
      if wireCopyLedger z = true ∧ a.previous = lendRoot H s ∧ accountOk H s.reserve = true ∧
          ∀ i, (s.users i).vault.custody.programPda = a.program ∧
            a.accepts (copySigner s i) message (w.wire i) = true then
        some z
      else none
  else none

structure CopyAuthenticated (H : Compress) (a : CopyAuthority) (now : Nat)
    (root : Hash256) (master : UInt64) (p : CopyMandate m n) (s : CopyLedger m n)
    (w : SignedCopyBatch n) (z : CopyLedger m n) : Prop where
  current : a.previous = lendRoot H s
  reserve : accountOk H s.reserve = true
  endorsement : ∀ i, (s.users i).vault.custody.programPda = a.program ∧
    ∃ key, a.directory (copySigner s i) = some key ∧
      a.verify key.profile key.seed key.root (copyMessage H a now root master p w.cert z)
        (w.wire i) = true

theorem signedCopy_checked {a : CopyAuthority} {w : SignedCopyBatch n}
    (ok : settleSignedCopy H a now root master p s w = some z) :
    (wireCopyTerms now p w.cert = true ∧ wireCopyLedger s = true) ∧
    wireCopyLedger z = true ∧ settleCopyBatch H now root master p s (w.recover a s) = some z ∧
    CopyAuthenticated H a now root master p s w z := by
  unfold settleSignedCopy at ok
  split at ok
  · rename_i inputs
    cases step : settleCopyBatch H now root master p s (w.recover a s) with
    | none => rw [step] at ok; cases ok
    | some result =>
      rw [step] at ok
      dsimp only at ok
      split at ok
      · next guard =>
        cases ok
        obtain ⟨outputs, prior, reserve, endorsements⟩ := guard
        refine ⟨inputs, outputs, rfl, prior, reserve, fun i => ⟨(endorsements i).1, ?_⟩⟩
        have sig := (endorsements i).2
        unfold CopyAuthority.accepts at sig
        cases e : a.directory (copySigner s i) with
        | none => rw [e] at sig; cases sig
        | some key => rw [e] at sig; exact ⟨key, rfl, sig⟩
      · cases ok

  · cases ok

theorem signedCopy_sound {a : CopyAuthority} {w : SignedCopyBatch n}
    (ok : settleSignedCopy H a now root master p s w = some z) :
    CopyExecution H now root master p s (w.recover a s) z ∧
    CopyAuthenticated H a now root master p s w z := by
  obtain ⟨_, _, step, verified⟩ := signedCopy_checked ok
  exact ⟨proRata_copyFill_no_frontrun step, verified⟩

/-- A missing registration rejects even an otherwise valid fill. -/
theorem signedCopy_unregistered {a : CopyAuthority} {w : SignedCopyBatch n}
    (i : Fin (n + 3)) (absent : a.directory (copySigner s i) = none) :
    settleSignedCopy H a now root master p s w = none := by
  cases h : settleSignedCopy H a now root master p s w with
  | none => rfl
  | some z =>
    obtain ⟨_, key, _⟩ := ((signedCopy_sound h).2.endorsement i).2
    rw [absent] at key
    cases key


/-- The caller can apply a signed copy to a solvent lending ledger without
repricing debt or spending any reserve. It authenticates positive consideration
for the enrolled master against the current public root. -/
theorem signedCopy_lending {a : CopyAuthority} {w : SignedCopyBatch n}
    (ok : settleSignedCopy H a now root master p s w = some z) :
    a.previous = lendRoot H s ∧ accountOk H z.reserve = true ∧
    (s.users (0 : Fin (n + 2)).succ).vault.vaultId = master ∧
    0 < w.cert.volume * w.cert.priceTick ∧
    ((∀ x, totalDebt z x ≤ z.reserve.cash x) ↔ (∀ x, totalDebt s x ≤ s.reserve.cash x)) := by
  obtain ⟨accepted, authenticated⟩ := signedCopy_sound ok
  rw [accepted.protectedReserve.1]
  refine ⟨authenticated.current, authenticated.reserve, accepted.identity,
    Nat.mul_pos accepted.volume accepted.price, ?_⟩
  simp only [accepted.protectedReserve.2]

/-- The three compression inputs on the path from the registered
domain and program to the signed message. -/
@[expose] def copyDomainCalls (H : Compress) (a : CopyAuthority) (payload : Hash256) :=
  let id := H a.domain a.program
  [(a.domain, a.program), (copyDomainTag, id), (H copyDomainTag id, payload)]

theorem copyMessage_domain_bound {a a' : CopyAuthority} {c c' : TwoTickCert}
    {z' : CopyLedger m n}
    (same : copyMessage H a now root master p c z = copyMessage H a' now root master p c' z') :
    (a.domain = a'.domain ∧ a.program = a'.program) ∨
    CollisionBetween H (copyDomainCalls H a (copyPayload H a now root master p c z))
      (copyDomainCalls H a' (copyPayload H a' now root master p c' z')) := by
  let id := H a.domain a.program
  let id' := H a'.domain a'.program
  if t : H copyDomainTag id = H copyDomainTag id' then
    if e : id = id' then
      if d : a.domain = a'.domain then
        if g : a.program = a'.program then exact .inl ⟨d,g⟩
        else exact .inr ⟨_,_,_,_,List.mem_cons_self,List.mem_cons_self,.inr g,e⟩
      else exact .inr ⟨_,_,_,_,List.mem_cons_self,List.mem_cons_self,.inl d,e⟩
    else
      exact .inr ⟨_,_,_,_,List.mem_cons_of_mem _ List.mem_cons_self,
        List.mem_cons_of_mem _ List.mem_cons_self,.inr e,t⟩
  else
    exact .inr ⟨_,_,_,_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),.inl t,same⟩


/-- Every natural number serialized for a signed batch can be recovered
exactly from the two limbs passed to the compressor. This includes all
private portfolio columns on both sides of the atomic ledger write. -/
theorem signedCopy_wire_roundTrip {a : CopyAuthority} {w : SignedCopyBatch n}
    (ok : settleSignedCopy H a now root master p s w = some z) :
    let word := fun (v : Nat) =>
      let h := natDigest (fun _ block => block) v
      h.w0.toNat + 2^64 * h.w1.toNat = v
    let order := fun (o : FlowOrder) =>
      word o.order.limitPrice ∧ word o.order.quantity ∧ word o.maxRatePerSlot
    let account := fun (u : Account m) =>
      word u.lastSlot ∧ word u.usedNotional ∧ word u.highWater ∧
      ∀ i, word (u.cash i) ∧ word (u.collateral i) ∧ word (u.debt i)
    let ledger := fun (pool : CopyLedger m n) =>
      account pool.reserve ∧ ∀ j, account (pool.users j)
    word m ∧ word n ∧ word (n + 3) ∧ word p.good.val ∧ word p.payment.val ∧
    order p.ask ∧ order p.bid ∧ word p.start ∧ word p.clearAt ∧ word p.grid ∧
    word now ∧ word w.cert.priceTick ∧ word w.cert.refTick ∧ word w.cert.volume ∧
    word w.cert.gridSize ∧ (∀ i, word (p.allocation i)) ∧ ledger s ∧ ledger z := by
  intro word order account ledger
  have decode {v : Nat} (h : v < 2^128) : word v := digest128_roundTrip v h
  have wallet (u : Account m) (h : wireAccount u = true) : account u := by
    obtain ⟨_, slot, meter, peak, assets⟩ := of_decide_eq_true h
    exact ⟨decode slot, decode meter, decode peak, fun i =>
      ⟨decode (assets i).1, decode (assets i).2.1, decode (assets i).2.2⟩⟩
  have pool (r : CopyLedger m n) (h : wireCopyLedger r = true) : ledger r := by
    simp only [wireCopyLedger, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨wallet _ h.1, fun i => wallet _ (h.2 i)⟩
  obtain ⟨⟨terms, before⟩, after, _⟩ := signedCopy_checked ok
  simp only [wireCopyTerms, Bool.and_eq_true, decide_eq_true_eq] at terms
  obtain ⟨⟨ask, bid⟩, assets, count, start, slot, grid, time, price, ref, volume, ticks, allocations⟩ := terms
  exact ⟨decode assets, decode (Nat.lt_of_le_of_lt (Nat.le_add_right n 3) count),
    decode count, decode (Nat.lt_trans p.good.isLt assets), decode (Nat.lt_trans p.payment.isLt assets),
    ⟨decode ask.1, decode ask.2.1, decode ask.2.2⟩, ⟨decode bid.1, decode bid.2.1, decode bid.2.2⟩,
    decode start, decode slot, decode grid, decode time, decode price, decode ref,
    decode volume, decode ticks, fun i => decode (allocations i), pool _ before, pool _ after⟩

end Aurora.Protocol.DreggFiSpine

end
