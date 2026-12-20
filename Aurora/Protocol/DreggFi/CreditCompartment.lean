module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.DreggFi.Receipts
public import Aurora.Core.Syntax

set_option autoImplicit false

public section
namespace Aurora.Protocol.DreggFiSpine

open Aurora.Prelude
open Aurora.Core.Syntax (PendingCutVal)

/-! A single private, fixed-denomination facility. The ledger supplies the
current slot, epoch, authenticated states and signers for this exact action.
The junior vault is a dedicated free-cash account disjoint from senior assets.
All compartments share one authenticated credit registry. A ledger update
must consume its previous registry and private vault images atomically. -/

/-- Application output of the pinned receipt verifier. The adapter checks
the notary roster, request, response binding (including a deferred commitment
where needed), complete HTTP success and customer identity. It extracts
consecutive, closed settlement periods in a fixed denomination. -/
structure PqtlsnCashFlow where
  session : Hash256
  serverId : Hash256
  templateDigest : Hash256
  denomination : Hash256
  customer : Hash256
  observedSlot : Nat
  netFlows : List Nat
  deriving DecidableEq

/-- Authentication and application-specific extraction are external.
A caller cannot select the verifier or supply an unchecked plaintext amount. -/
abbrev PqtlsnCashVerifier := List UInt8 → Option PqtlsnCashFlow

structure CreditTerms where
  serverId : Hash256
  templateDigest : Hash256
  denomination : Hash256
  maxAge : Nat
  maxTenor : Nat
  advanceBps : Nat
  minCleanCount : Nat

@[expose] def creditDrawLimit (advanceBps q idle : Nat) (netFlows : List Nat) : Bool :=
  decide (0 < q ∧ q ≤ idle ∧ 0 < advanceBps ∧ advanceBps ≤ 10000 ∧
    2 ≤ netFlows.length ∧ netFlows.all (fun x => decide (q * 10000 ≤ x * advanceBps)) = true)

@[expose] def creditPayment (now expirySlot due cash offered : Nat) : Option Nat :=
  if now < expirySlot ∧ 0 < offered ∧ offered ≤ due ∧ offered ≤ cash then some offered else none

/-- Domain separation keeps the durable tag independent of the loan and epoch. -/
@[expose] def creditRevocation (H : Compress) (seed : Hash256) : Hash256 :=
  H ⟨0x44454641554c54,0,0,0⟩ seed

@[expose] def defaultNullifier (H : Compress) (seed : Hash256) (now expirySlot due : Nat) :
    Option Hash256 :=
  if expirySlot ≤ now ∧ 0 < due then some (creditRevocation H seed) else none

/-- The counter stays inside the authenticated opening. Only a one-time
padded digest of the new credential is emitted on full repayment. -/
@[expose] def cleanCreditDigest (H : Compress) (seed : Hash256) (count : Nat) : Hash256 :=
  H ⟨0x434c45414e,0,0,0⟩ (H seed (natDigest H count))

@[expose] def maskCreditReceipt (pad x : Hash256) : Hash256 :=
  ⟨pad.w0 + x.w0, pad.w1 + x.w1, pad.w2 + x.w2, pad.w3 + x.w3⟩

@[expose] def unmaskCreditReceipt (msg x : Hash256) : Hash256 :=
  ⟨msg.w0 - x.w0, msg.w1 - x.w1, msg.w2 - x.w2, msg.w3 - x.w3⟩

/-- A permutation matching every receipt byte for any pair of histories.
Requires fresh independent uniform private pads. No timing, traffic or
vault-root privacy follows from this statement. -/
theorem cleanCredit_receipt_unlinkable (x y pad : Hash256) :
    let pad' := unmaskCreditReceipt (maskCreditReceipt pad x) y
    maskCreditReceipt pad' y = maskCreditReceipt pad x ∧
    unmaskCreditReceipt (maskCreditReceipt pad' y) x = pad := by
  intro p
  have h : maskCreditReceipt p y = maskCreditReceipt pad x := by
    simp only [p, maskCreditReceipt, unmaskCreditReceipt, UInt64.sub_add_cancel]
  rw [h]
  exact ⟨rfl, by simp only [maskCreditReceipt, unmaskCreditReceipt, UInt64.add_sub_cancel]⟩

/-- Evolving per-session consumption (Bowe and Miers, §1.3) is distinct
from identity revocation. A pruned window cannot implement permanent bans. -/
structure CreditRegistry where
  usedSessions : List Hash256
  revoked : List Hash256
  window : TachyonWindow

/-- The registry is authenticated independently of this private opening.
The positive payload locks a receipt session and deadline. The negative
plug is the remaining principal. Partial payments refine the demand. -/
structure CreditCompartment where
  junior : Account 1
  borrower : Account 1
  seed : Hash256
  cleanCount : Nat
  pending : Option (PendingCutVal (Hash256 × Nat) Nat)
  writtenOff : Nat

@[expose] def CreditCompartment.due (s : CreditCompartment) : Nat :=
  match s.pending with
  | none => 0
  | some cut => cut.expectedPlug.getD 0

@[expose] def CreditCompartment.expirySlot (s : CreditCompartment) : Nat :=
  match s.pending with
  | none => 0
  | some cut => cut.payload.2

@[expose] def CreditCompartment.session (s : CreditCompartment) : Hash256 :=
  match s.pending with
  | none => default
  | some cut => cut.payload.1

@[expose] def CreditCompartment.customer (s : CreditCompartment) (H : Compress) : Hash256 :=
  H ⟨0x43555354,0,0,0⟩ (H s.borrower.vault.custody.ownerKey s.seed)

/-- Commits to the economic projection of the cut, including the active
bit. Runtime scheduling metadata cannot change the payoff. -/
@[expose] def creditRoot (H : Compress) (s : CreditCompartment) : Hash256 :=
  let accounts := H (commitBonsaiVault H s.junior.vault) (commitBonsaiVault H s.borrower.vault)
  let lock := H (H ⟨0x435245444954,s.pending.isSome.toNat.toUInt64,0,0⟩ s.session)
    (H (natDigest H s.expirySlot) (natDigest H s.due))
  H (H accounts lock) (H (cleanCreditDigest H s.seed s.cleanCount) (natDigest H s.writtenOff))

structure CreditFrame where
  prior : Hash256
  slot : Nat
  epoch : UInt64
  borrowerSigners : List Hash256
  juniorSigners : List Hash256

inductive CreditOrder where
  | draw (receipt : List UInt8) (amount expirySlot : Nat)
  | pay (amount : Nat) (pad : Hash256)
  | tick

inductive CreditEvent where
  | idle
  | issued
  | partialPayment
  | clean (receipt : Hash256)
  | defaulted (tag : Hash256)
  deriving DecidableEq

@[expose] def CreditEvent.defaultTag : CreditEvent → Option Hash256
  | .defaulted nf => some nf
  | .idle | .issued | .partialPayment | .clean _ => none

/-- Consumers must distinguish a masked clean receipt from the durable
revocation tag, even when the two 32-byte values happen to be equal. -/
@[expose] def CreditEvent.cleanReceipt : CreditEvent → Option Hash256
  | .clean receipt => some receipt
  | .idle | .issued | .partialPayment | .defaulted _ => none

theorem CreditEvent.outcomes (e : CreditEvent) (h : Hash256) :
    (e.cleanReceipt = some h ↔ e = .clean h ∧ e.defaultTag = none) ∧
    (e.defaultTag = some h ↔ e = .defaulted h ∧ e.cleanReceipt = none) := by
  cases e <;> simp only [cleanReceipt, defaultTag, reduceCtorEq, Option.some.injEq,
    CreditEvent.clean.injEq, CreditEvent.defaulted.injEq, and_true, iff_self, and_self]

structure CreditState where
  line : CreditCompartment
  registry : CreditRegistry

/-- Every natural in a committed opening fits the two-limb digest.
Reserve room for *both* terminal outcomes while a loan is outstanding.
An overflow at maturity must never strand a repayment or suppress default. -/
@[expose] def wireCredit (u : CreditCompartment) : Bool :=
  wireAccount u.junior && wireAccount u.borrower &&
  decide (u.cleanCount + u.pending.isSome.toNat < 2^128 ∧ u.expirySlot < 2^128 ∧
    u.junior.cash 0 + u.due < 2^128 ∧ u.due + u.writtenOff < 2^128)

@[expose] def creditFrameValid (H : Compress) (s : CreditState) (f : CreditFrame) : Bool :=
  wireCredit s.line && decide (creditRoot H s.line = f.prior ∧ s.registry.window.epoch.toNat ≤ f.epoch.toNat ∧
    s.line.junior.vault.vaultId ≠ s.line.borrower.vault.vaultId) &&
    accountOk H s.line.junior && accountOk H s.line.borrower

@[expose] def creditEligible (H : Compress) (t : CreditTerms) (s : CreditState)
    (f : CreditFrame) (r : PqtlsnCashFlow) (q expiry : Nat) : Bool :=
  wireCredit s.line && ownerAuthorized H s.line.junior f.juniorSigners &&
  ownerAuthorized H s.line.borrower f.borrowerSigners &&
  decide (s.line.pending.isNone = true ∧ r.serverId = t.serverId ∧
    r.templateDigest = t.templateDigest ∧ r.denomination = t.denomination ∧
    r.customer = s.line.customer H ∧ r.observedSlot ≤ f.slot ∧ f.slot ≤ r.observedSlot + t.maxAge ∧
    f.slot < expiry ∧ expiry ≤ f.slot + t.maxTenor ∧ r.session ∉ s.registry.usedSessions ∧
    t.minCleanCount ≤ s.line.cleanCount ∧ creditRevocation H s.line.seed ∉ s.registry.revoked ∧
    s.line.borrower.cash 0 + q < 2^128 ∧ expiry < 2^128 ∧
    s.line.cleanCount + 1 < 2^128 ∧ q + s.line.writtenOff < 2^128) &&
  creditDrawLimit t.advanceBps q (s.line.junior.cash 0) r.netFlows

@[expose] def CreditState.issue (s : CreditState) (H : Compress)
    (session : Hash256) (q expiry : Nat) : CreditState :=
  let u := s.line
  let cut : PendingCutVal (Hash256 × Nat) Nat :=
    { slotIdx := u.borrower.vault.vaultId.toNat, gen := u.cleanCount
      payload := (session, expiry), demandTag := 0x4352, expectedPlug := some q, demandWords := none }
  ⟨{u with
      junior := refresh H {u.junior with cash := fun _ => u.junior.cash 0 - q}
      borrower := refresh H {u.borrower with cash := fun _ => u.borrower.cash 0 + q}
      pending := some cut},
    {s.registry with usedSessions := session :: s.registry.usedSessions}⟩

@[expose] def CreditState.collect (s : CreditState) (H : Compress) (q : Nat) : CreditState :=
  let u := s.line
  let paid := q = u.due
  ⟨{u with
      junior := refresh H {u.junior with cash := fun _ => u.junior.cash 0 + q}
      borrower := refresh H {u.borrower with cash := fun _ => u.borrower.cash 0 - q}
      pending := if paid then none
        else u.pending.map fun c => {c with expectedPlug := some (u.due - q)}
      cleanCount := if paid then u.cleanCount + 1 else u.cleanCount},
    s.registry⟩

/-- A duplicate burn is idempotent. A stale epoch is refused by the frame
check. Revocations stay live after the next window rotation. -/
@[expose] def CreditState.forfeit (s : CreditState) (H : Compress)
    (epoch : UInt64) (tag : Hash256) : CreditState :=
  let u := s.line
  let spent := tachyonEpochNullifier H tag u.session epoch
  let w := s.registry.window.advance epoch
  ⟨{u with pending := none, writtenOff := u.due + u.writtenOff},
    {s.registry with
      revoked := tag :: s.registry.revoked
      window := (w.burn epoch epoch spent).getD w}⟩

@[expose] def creditTrade (H : Compress) (t : CreditTerms) (verify : PqtlsnCashVerifier)
    (s : CreditState) (f : CreditFrame) (o : CreditOrder) : CreditState × CreditEvent :=
  match o with
  | .tick => (s, .idle)
  | .draw bytes q expiry =>
    match verify bytes with
    | none => (s, .idle)
    | some r =>
      if creditEligible H t s f r q expiry then
        (s.issue H r.session q expiry, .issued)
      else (s, .idle)
  | .pay offer pad =>
    if ownerAuthorized H s.line.borrower f.borrowerSigners then
      match creditPayment f.slot s.line.expirySlot s.line.due (s.line.borrower.cash 0) offer with
      | none => (s, .idle)
      | some q =>
        let z := s.collect H q
        (z, if q = s.line.due then
          .clean (maskCreditReceipt pad (cleanCreditDigest H z.line.seed z.line.cleanCount))
          else .partialPayment)
    else (s, .idle)

/-- At the exclusive cutoff an uncured balance overrides every order,
including a late payment. No cooperation by the borrower is needed. -/
@[expose] def creditStep (H : Compress) (t : CreditTerms) (verify : PqtlsnCashVerifier)
    (s : CreditState) (f : CreditFrame) (o : CreditOrder) : CreditState × CreditEvent :=
  if creditFrameValid H s f then
    match defaultNullifier H s.line.seed f.slot s.line.expirySlot s.line.due with
    | none => creditTrade H t verify s f o
    | some nf => (s.forfeit H f.epoch nf, .defaulted nf)
  else (s, .idle)

section CreditProofs

variable {H : Compress} {t : CreditTerms} {verify : PqtlsnCashVerifier}
  {s : CreditState} {f : CreditFrame} {r : PqtlsnCashFlow} {q expiry : Nat}

theorem creditEligible_funded (ok : creditEligible H t s f r q expiry = true) :
    s.line.pending = none ∧ 0 < q ∧ q ≤ s.line.junior.cash 0 ∧
    r.customer = s.line.customer H ∧ r.session ∉ s.registry.usedSessions ∧
    creditRevocation H s.line.seed ∉ s.registry.revoked ∧
    f.slot < expiry ∧ 2 ≤ r.netFlows.length ∧
    ∀ x ∈ r.netFlows, q * 10000 ≤ x * t.advanceBps := by
  simp only [creditEligible, creditDrawLimit, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨_, idle, _, _, _, customer, _, _, live, _, fresh, _, clean, _⟩,
    pos, funded, _, _, periods, flows⟩ := ok
  exact ⟨Option.isNone_iff_eq_none.mp idle, pos, funded, customer, fresh, clean,
    live, periods, fun x hx => of_decide_eq_true (List.all_eq_true.mp flows x hx)⟩

theorem creditEligible_no_replay (H : Compress) (t : CreditTerms) (s : CreditState)
    (f : CreditFrame) (r : PqtlsnCashFlow) (q expiry q' expiry' : Nat) :
    creditEligible H t (s.issue H r.session q expiry) f r q' expiry' = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact (creditEligible_funded h).2.2.2.2.1 List.mem_cons_self

private theorem creditTrade_no_default (H : Compress) (t : CreditTerms)
    (verify : PqtlsnCashVerifier) (s : CreditState) (f : CreditFrame) (o : CreditOrder) :
    (creditTrade H t verify s f o).2.defaultTag = none := by
  cases o with
  | tick => rfl
  | draw bytes q expiry =>
    rw [creditTrade]
    split
    · rfl
    · split <;> rfl
  | pay offer pad =>
    rw [creditTrade]
    split
    · split
      · rfl
      · dsimp only
        split <;> rfl
    · rfl

/-- Exactly the open, unpaid loans at or beyond the exclusive deadline
disclose the deterministic tag. This holds even with no signer or order. -/
theorem defaultNullifier_iff_uncured_past_expiry
    (t : CreditTerms) (verify : PqtlsnCashVerifier) (o : CreditOrder)
    (valid : creditFrameValid H s f = true) (nf : Hash256) :
    (creditStep H t verify s f o).2.defaultTag = some nf ↔
      s.line.expirySlot ≤ f.slot ∧ 0 < s.line.due ∧ nf = creditRevocation H s.line.seed := by
  rw [creditStep, ite_eq_left valid, defaultNullifier]
  if due : s.line.expirySlot ≤ f.slot ∧ 0 < s.line.due then
    rw [ite_eq_left due]
    exact ⟨fun h => ⟨due.1, due.2, (Option.some.inj h).symm⟩, fun h => by rw [h.2.2]; rfl⟩
  else
    rw [ite_eq_right due]
    change (creditTrade H t verify s f o).2.defaultTag = some nf ↔ _
    rw [creditTrade_no_default]
    exact ⟨(fun h => nomatch h), fun h => False.elim (due ⟨h.1,h.2.1⟩)⟩

theorem creditPay_clean_once (t : CreditTerms) (verify : PqtlsnCashVerifier) (pad : Hash256)
    (valid : creditFrameValid H s f = true)
    (auth : ownerAuthorized H s.line.borrower f.borrowerSigners = true)
    (paid : creditPayment f.slot s.line.expirySlot s.line.due (s.line.borrower.cash 0)
      s.line.due = some s.line.due) :
    let p := creditStep H t verify s f (.pay s.line.due pad)
    p.1.line.cleanCount = s.line.cleanCount + 1 ∧ p.1.line.pending = none ∧
    p.2 = .clean (maskCreditReceipt pad (cleanCreditDigest H s.line.seed (s.line.cleanCount + 1))) ∧
    p.1.line.borrower.cash 0 + s.line.due = s.line.borrower.cash 0 ∧
    p.1.line.junior.cash 0 = s.line.junior.cash 0 + s.line.due ∧
    creditPayment f.slot p.1.line.expirySlot p.1.line.due (p.1.line.borrower.cash 0) s.line.due = none := by
  have live := paid
  unfold creditPayment at live
  split at live
  · next h =>
    have early : ¬(s.line.expirySlot ≤ f.slot ∧ 0 < s.line.due) := fun late =>
      Nat.not_le_of_gt h.1 late.1
    simp only [creditStep, valid, defaultNullifier, early, ↓reduceIte, creditTrade, auth, paid,
      CreditState.collect, true_and]
    exact ⟨Nat.sub_add_cancel h.2.2.2,rfl,by
      simp only [creditPayment, CreditCompartment.expirySlot, Nat.not_lt_zero, false_and,
        ↓reduceIte]⟩
  · cases live

/-- Dual accounting. A default transfers remaining principal into a
cumulative junior loss. Only the two compartment vaults exchange cash. -/
@[expose] def CreditState.accounting (b : CreditState) : Nat × Nat :=
  (b.line.junior.cash 0 + b.line.due + b.line.writtenOff,
    b.line.junior.cash 0 + b.line.borrower.cash 0)

private theorem creditIssue_accounting (H : Compress) (session : Hash256) (expiry : Nat)
    (empty : s.line.pending = none) (funded : q ≤ s.line.junior.cash 0) :
    (s.issue H session q expiry).accounting = s.accounting := by
  simp only [CreditState.accounting, CreditState.issue, CreditCompartment.due, Option.getD,
    refresh, empty, Nat.add_zero, Nat.sub_add_cancel funded]
  rw [Nat.add_comm (s.line.borrower.cash 0) q, ← Nat.add_assoc, Nat.sub_add_cancel funded]

private theorem creditCollect_accounting (H : Compress)
    (due : q ≤ s.line.due) (cash : q ≤ s.line.borrower.cash 0) :
    (s.collect H q).accounting = s.accounting := by
  have bal : (s.collect H q).line.due = s.line.due - q := by
    unfold CreditState.collect
    dsimp only
    split
    · next h => rw [h, Nat.sub_self]; rfl
    · next h =>
      cases he : s.line.pending with
      | none =>
        have hz : s.line.due = 0 := by rw [CreditCompartment.due, he]
        exact False.elim (h ((Nat.eq_zero_of_le_zero (hz ▸ due)).trans hz.symm))
      | some cut => rfl
  rw [CreditState.accounting, bal]
  change (s.line.junior.cash 0 + q + (s.line.due - q) + s.line.writtenOff,
    s.line.junior.cash 0 + q + (s.line.borrower.cash 0 - q)) = s.accounting
  rw [Nat.add_assoc _ q, Nat.add_sub_of_le due, Nat.add_assoc _ q, Nat.add_sub_of_le cash]
  rfl

private theorem creditStep_accounting (H : Compress) (t : CreditTerms)
    (verify : PqtlsnCashVerifier) (s : CreditState) (f : CreditFrame) (o : CreditOrder) :
    (creditStep H t verify s f o).1.accounting = s.accounting := by
  unfold creditStep
  split
  · split
    · cases o with
      | tick => rfl
      | draw bytes q expiry =>
        rw [creditTrade]
        split
        · rfl
        · split
          · next h =>
            have a := creditEligible_funded h
            exact creditIssue_accounting H _ _ a.1 a.2.2.1
          · rfl
      | pay offer pad =>
        rw [creditTrade]
        split
        · rw [creditPayment]
          if h : f.slot < s.line.expirySlot ∧ 0 < offer ∧ offer ≤ s.line.due ∧
              offer ≤ s.line.borrower.cash 0 then
            rw [ite_eq_left h]
            exact creditCollect_accounting H h.2.2.1 h.2.2.2
          else rw [ite_eq_right h]
        · rfl
    · simp only [CreditState.accounting, CreditState.forfeit, CreditCompartment.due,
        Nat.add_zero, Nat.add_assoc]
  · rfl

end CreditProofs

@[expose] def runCredit {α : Type} (H : Compress) (t : CreditTerms)
    (verify : PqtlsnCashVerifier) (s : α × CreditState)
    (orders : List (CreditFrame × CreditOrder)) : α × CreditState :=
  orders.foldl (fun b a => (b.1, (creditStep H t verify b.2 a.1 a.2).1)) s

/-- Every new unit lent comes from junior cash. The full arbitrary ambient
pool is preserved across issues, partial or final payments and defaults.
The two additional equations preclude funding by a phantom receivable
or by creating cash inside the compartment. -/
theorem seniorGeneralPool_zero_unbacked_exposure {α : Type} (H : Compress)
    (t : CreditTerms) (verify : PqtlsnCashVerifier) (s : α × CreditState)
    (orders : List (CreditFrame × CreditOrder)) :
    let z := runCredit H t verify s orders
    z.1 = s.1 ∧
    z.2.line.junior.cash 0 + z.2.line.due + z.2.line.writtenOff =
      s.2.line.junior.cash 0 + s.2.line.due + s.2.line.writtenOff ∧
    z.2.line.junior.cash 0 + z.2.line.borrower.cash 0 =
      s.2.line.junior.cash 0 + s.2.line.borrower.cash 0 := by
  induction orders generalizing s with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons a orders ih =>
    let p := (creditStep H t verify s.2 a.1 a.2).1
    have inv := creditStep_accounting H t verify s.2 a.1 a.2
    have tail := ih (s.1,p)
    exact ⟨tail.1, tail.2.1.trans (congrArg Prod.fst inv),
      tail.2.2.trans (congrArg Prod.snd inv)⟩


/-- Any accepted draw names a pinned, unspent receipt. Both parties
authorize the same action and the junior vault actually pays principal. -/
theorem creditDraw_verified {H : Compress} {t : CreditTerms} {verify : PqtlsnCashVerifier}
    {s : CreditState} {f : CreditFrame} {bytes : List UInt8} {q expiry : Nat}
    (accepted : (creditStep H t verify s f (.draw bytes q expiry)).2 = .issued) :
    let z := (creditStep H t verify s f (.draw bytes q expiry)).1
    ∃ r, verify bytes = some r ∧ creditEligible H t s f r q expiry = true ∧
      r.session ∈ z.registry.usedSessions ∧ z.line.due = q ∧ z.line.expirySlot = expiry ∧
      z.line.junior.cash 0 + q = s.line.junior.cash 0 ∧
      z.line.borrower.cash 0 = s.line.borrower.cash 0 + q := by
  unfold creditStep at *
  split at accepted
  · next valid =>
    rw [ite_eq_left valid]
    split at accepted
    · simp only [creditTrade] at accepted ⊢
      split at accepted
      · cases accepted
      · next r hv =>
        split at accepted
        · next ok =>
          rw [ite_eq_left ok]
          exact ⟨r,hv,ok,List.mem_cons_self,rfl,rfl,Nat.sub_add_cancel
            (creditEligible_funded ok).2.2.1,rfl⟩
        · cases accepted
    · cases accepted
  · cases accepted

private theorem forfeit_burn (w : TachyonWindow) (epoch : UInt64) (spent : Hash256)
    (mono : w.epoch.toNat ≤ epoch.toNat) :
    let live := w.advance epoch
    let z := (live.burn epoch epoch spent).getD live
    z.epoch = epoch ∧ spent ∈ z.exits ∧ z.burn epoch epoch spent = none := by
  intro live z
  have current : live.epoch = epoch := by
    rcases Nat.lt_or_eq_of_le mono with h | h
    · rw [show live = ⟨epoch,[]⟩ by exact ite_eq_left h]
    · have he := UInt64.toNat_inj.mp h
      simp only [live, TachyonWindow.advance, he, Nat.lt_irrefl, ↓reduceIte]
  have fixed : live.advance epoch = live := by
    rw [TachyonWindow.advance, current, ite_eq_right (Nat.lt_irrefl _)]
  if mem : spent ∈ live.exits then
    have denied : live.burn epoch epoch spent = none := by
      simp only [TachyonWindow.burn, fixed, mem, not_true_eq_false, and_false, ↓reduceIte]
    have zEq : z = live := by dsimp only [z]; rw [denied]; rfl
    rw [zEq]
    exact ⟨current,mem,denied⟩
  else
    have success : live.burn epoch epoch spent = some ⟨epoch,spent :: live.exits⟩ := by
      simp only [TachyonWindow.burn, fixed, current, mem, not_false_eq_true, and_self, ↓reduceIte]
    have zEq : z = ⟨epoch,spent :: live.exits⟩ := by dsimp only [z]; rw [success]; rfl
    rw [zEq]
    exact ⟨rfl,List.mem_cons_self,(tachyon_single_epoch _ _ _ _ _ success).2.1⟩

theorem creditDefault_burn_and_revoke {H : Compress} {t : CreditTerms} {verify : PqtlsnCashVerifier}
    {s : CreditState} {f : CreditFrame} {o : CreditOrder} {nf : Hash256}
    (event : (creditStep H t verify s f o).2 = .defaulted nf) :
    let z := (creditStep H t verify s f o).1
    let spent := tachyonEpochNullifier H nf s.line.session f.epoch
    nf = creditRevocation H s.line.seed ∧ z.line.pending = none ∧
    z.line.writtenOff = s.line.due + s.line.writtenOff ∧ nf ∈ z.registry.revoked ∧
    z.registry.window.epoch = f.epoch ∧ spent ∈ z.registry.window.exits ∧
    z.registry.window.burn f.epoch f.epoch spent = none := by
  have valid : creditFrameValid H s f = true := by
    unfold creditStep at event
    split at event
    · assumption
    · cases event
  have overdue := (defaultNullifier_iff_uncured_past_expiry t verify o valid nf).mp
    (by rw [event]; rfl)
  have frame := valid
  simp only [creditFrameValid, Bool.and_eq_true, decide_eq_true_eq] at frame
  rw [creditStep, ite_eq_left valid, defaultNullifier,
    ite_eq_left (And.intro overdue.1 overdue.2.1), ← overdue.2.2]
  exact ⟨rfl,rfl,rfl,List.mem_cons_self,forfeit_burn _ _ _ frame.1.1.2.2.1⟩


private theorem creditStep_registry (H : Compress) (t : CreditTerms) (verify : PqtlsnCashVerifier)
    (s : CreditState) (f : CreditFrame) (o : CreditOrder) :
    let z := (creditStep H t verify s f o).1
    (∀ id ∈ s.registry.usedSessions, id ∈ z.registry.usedSessions) ∧
    (∀ tag ∈ s.registry.revoked, tag ∈ z.registry.revoked) := by
  unfold creditStep
  split
  · split
    · cases o with
      | tick => exact ⟨fun _ h => h,fun _ h => h⟩
      | draw bytes q expiry =>
        rw [creditTrade]
        split
        · exact ⟨fun _ h => h,fun _ h => h⟩
        · split
          · exact ⟨fun _ h => List.mem_cons_of_mem _ h,fun _ h => h⟩
          · exact ⟨fun _ h => h,fun _ h => h⟩
      | pay q pad =>
        rw [creditTrade]
        split
        · split <;> exact ⟨fun _ h => h,fun _ h => h⟩
        · exact ⟨fun _ h => h,fun _ h => h⟩
    · exact ⟨fun _ h => h,fun _ h => List.mem_cons_of_mem _ h⟩
  · exact ⟨fun _ h => h,fun _ h => h⟩

/-- Even after arbitrary repayments and epoch rotations, no compartment
using this registry can reuse a spent statement or a revoked credential. -/
theorem creditRegistry_no_readmission {α : Type} (H : Compress)
    (t : CreditTerms) (verify : PqtlsnCashVerifier) (s : α × CreditState)
    (orders : List (CreditFrame × CreditOrder)) (other : CreditCompartment)
    (p : CreditTerms) (f : CreditFrame) (r : PqtlsnCashFlow) (q expiry : Nat) :
    let z := runCredit H t verify s orders
    creditEligible H p ⟨other,z.2.registry⟩ f r q expiry = true →
      r.session ∉ s.2.registry.usedSessions ∧ creditRevocation H other.seed ∉ s.2.registry.revoked := by
  induction orders generalizing s with
  | nil =>
    intro z ok
    have accepted := creditEligible_funded ok
    exact ⟨accepted.2.2.2.2.1,accepted.2.2.2.2.2.1⟩
  | cons a rest ih =>
    intro z ok
    have later := ih (s.1,(creditStep H t verify s.2 a.1 a.2).1) ok
    have step := creditStep_registry H t verify s.2 a.1 a.2
    exact ⟨fun h => later.1 (step.1 _ h),fun h => later.2 (step.2 _ h)⟩


/-- Ten units of dedicated junior funding. The pinned statement reports
two completed periods of 20 and 16. At a 50% advance the line can draw
eight units. Exercise both a full cure and a partial cure followed by
a signature-free tick exactly at expiry. -/
theorem creditCompartment_witness :
    ∃ (H : Compress) (t : CreditTerms) (verify : PqtlsnCashVerifier)
        (s : CreditState) (openFrame cureFrame lateFrame : CreditFrame),
    let d := creditStep H t verify s openFrame (.draw [1] 8 9)
    let cured := creditStep H t verify d.1 cureFrame (.pay 8 default)
    let part := creditStep H t verify d.1 cureFrame (.pay 3 default)
    let lost := creditStep H t verify part.1 lateFrame .tick
    d.2 = .issued ∧ d.1.line.junior.cash 0 = 2 ∧ d.1.line.borrower.cash 0 = 8 ∧
    cured.1.line.cleanCount = 1 ∧ cured.1.line.due = 0 ∧ cured.1.line.junior.cash 0 = 10 ∧
    part.2 = .partialPayment ∧ part.1.line.due = 5 ∧ lateFrame.borrowerSigners = [] ∧
    lost.2 = .defaulted (creditRevocation H s.line.seed) ∧ lost.1.line.writtenOff = 5 ∧
    creditRevocation H s.line.seed ∈ lost.1.registry.revoked := by
  let H : Compress := fun x y => ⟨x.w0 + y.w0, x.w1 + y.w1, x.w2 + y.w2, x.w3 + y.w3⟩
  let keys := fun id : UInt64 =>
    (⟨⟨0,id,0,0⟩,⟨1,id,0,0⟩,⟨2,id,0,0⟩⟩ : ThreeKeyCustody)
  let sigs := fun id => [(keys id).ownerKey,(keys id).peerOrRecoveryKey]
  let wallet := fun (id : UInt64) (cash : Nat) =>
    let v : BonsaiVault := ⟨id,keys id,default,default,0,0,0,default⟩
    refresh H (⟨v,fun _ => cash,fun _ => 0,fun _ => 0,0,0,0⟩ : Account 1)
  let s : CreditState := ⟨⟨wallet 2 10,wallet 1 0,⟨7,0,0,0⟩,0,none,0⟩,⟨[],[],⟨1,[]⟩⟩⟩
  let t : CreditTerms := ⟨⟨3,0,0,0⟩,⟨4,0,0,0⟩,⟨5,0,0,0⟩,2,7,5000,0⟩
  let r : PqtlsnCashFlow :=
    ⟨⟨6,0,0,0⟩, t.serverId,t.templateDigest,t.denomination,s.line.customer H,2,[20,16]⟩
  let verify : PqtlsnCashVerifier := fun b => if b = [1] then some r else none
  let u := s.issue H r.session 8 9
  let part := u.collect H 3
  let f : CreditFrame := ⟨creditRoot H s.line,3,1,sigs 1,sigs 2⟩
  let g : CreditFrame := ⟨creditRoot H u.line,8,1,sigs 1,[]⟩
  let k : CreditFrame := ⟨creditRoot H part.line,9,2,[],[]⟩
  have valid (id) : (keys id).valid = true := by
    rw [ThreeKeyCustody.valid, decide_eq_true_eq]
    exact ⟨fun e => absurd (congrArg Hash256.w0 e) (by decide : (0 : UInt64) ≠ 1),
      fun e => absurd (congrArg Hash256.w0 e) (by decide : (0 : UInt64) ≠ 2),
      fun e => absurd (congrArg Hash256.w0 e) (by decide : (1 : UInt64) ≠ 2)⟩
  have signed (id cash) : ownerAuthorized H (wallet id cash) (sigs id) = true := by
    rw [ownerAuthorized, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨accountOk_refresh _ _,
      (parties_quorum (wallet id cash).vault (valid id)).2⟩,List.mem_cons_self⟩
  have eligible : creditEligible H t s f r 8 9 = true := by
    rw [creditEligible, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨⟨⟨⟨rfl,signed 2 10⟩,signed 1 0⟩,rfl,rfl,rfl,rfl,rfl,by decide,by decide,
      by decide,by decide,List.not_mem_nil,Nat.le_refl _,List.not_mem_nil,
      by decide,by decide,by decide,by decide⟩,rfl⟩
  have a : creditFrameValid H s f = true := by
    rw [creditFrameValid, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨rfl,rfl,Nat.le_refl _,by decide⟩,accountOk_refresh _ _⟩,accountOk_refresh _ _⟩
  have b : creditFrameValid H u g = true := by
    rw [creditFrameValid, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨rfl,rfl,Nat.le_refl _,by decide⟩,accountOk_refresh _ _⟩,accountOk_refresh _ _⟩
  have c : creditFrameValid H part k = true := by
    rw [creditFrameValid, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨rfl,rfl,by decide,by decide⟩,accountOk_refresh _ _⟩,accountOk_refresh _ _⟩
  have orig : creditStep H t verify s f (.draw [1] 8 9) = (u,.issued) := by
    have no : defaultNullifier H s.line.seed f.slot s.line.expirySlot s.line.due = none := rfl
    have cert : verify [1] = some r := rfl
    simp only [creditStep, a, no, creditTrade, cert, eligible, ↓reduceIte]
    rfl
  have auth : ownerAuthorized H u.line.borrower g.borrowerSigners = true := by
    rw [ownerAuthorized, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨accountOk_refresh _ _,
      (parties_quorum u.line.borrower.vault (valid 1)).2⟩,List.mem_cons_self⟩
  have early (q : Nat) :
      creditStep H t verify u g (.pay q default) =
        creditTrade H t verify u g (.pay q default) := by
    rw [creditStep, ite_eq_left b]
    rfl
  have late : creditStep H t verify part k .tick =
      (part.forfeit H k.epoch (creditRevocation H s.line.seed),
       .defaulted (creditRevocation H s.line.seed)) := by
    rw [creditStep, ite_eq_left c]
    rfl
  refine ⟨H,t,verify,s,f,g,k,?_⟩
  rw [orig]
  dsimp only
  have paid := creditPay_clean_once t verify default b auth rfl
  have small : creditStep H t verify u g (.pay 3 default) = (part,.partialPayment) := by
    rw [early, creditTrade, ite_eq_left auth]
    rfl
  rw [small]
  dsimp only
  rw [late]
  have closed : (creditStep H t verify u g (.pay u.line.due default)).1.line.due = 0 := by
    rw [CreditCompartment.due, paid.2.1]
  exact ⟨rfl,rfl,rfl,paid.1,closed,
    paid.2.2.2.2.1,rfl,rfl,rfl,rfl,rfl,List.mem_cons_self⟩


private theorem wireCash {a : Account 1} (H : Compress) {cash : Nat}
    (valid : wireAccount a = true) (bound : cash < 2^128) :
    wireAccount (refresh H {a with cash := fun _ => cash}) = true := by
  have h := of_decide_eq_true valid
  exact decide_eq_true ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,fun i => ⟨bound,(h.2.2.2.2 i).2⟩⟩

private theorem creditIssue_wire {H : Compress} {t : CreditTerms} {s : CreditState}
    {f : CreditFrame} {r : PqtlsnCashFlow} {q expiry : Nat}
    (ok : creditEligible H t s f r q expiry = true) :
    wireCredit (s.issue H r.session q expiry).line = true := by
  have funded := (creditEligible_funded ok).2.2.1
  simp only [creditEligible, wireCredit, Bool.and_eq_true, decide_eq_true_eq] at ok ⊢
  obtain ⟨⟨⟨⟨⟨⟨j,b⟩,_⟩,_⟩,_⟩, _, _, _, _, _, _, _, _, _, _, _, _, cash, term, cnt, loss⟩,_⟩ := ok
  have idle := ((of_decide_eq_true j).2.2.2.2 0).1
  exact ⟨⟨wireCash H j (Nat.lt_of_le_of_lt (Nat.sub_le _ q) idle),wireCash H b cash⟩,
    cnt,term,show s.line.junior.cash 0 - q + q < 2^128 by rw [Nat.sub_add_cancel funded]; exact idle,loss⟩

private theorem creditCollect_wire {s : CreditState} {q : Nat}
    (H : Compress) (valid : wireCredit s.line = true) (pos : 0 < q) (amt : q ≤ s.line.due) :
    wireCredit (s.collect H q).line = true := by
  simp only [wireCredit, Bool.and_eq_true, decide_eq_true_eq] at valid ⊢
  obtain ⟨⟨j,b⟩,cnt,term,ret,loss⟩ := valid
  have cash := ((of_decide_eq_true b).2.2.2.2 0).1
  refine ⟨⟨wireCash H j (Nat.lt_of_le_of_lt (Nat.add_le_add_left amt _) ret),
    wireCash H b (Nat.lt_of_le_of_lt (Nat.sub_le _ q) cash)⟩,?_⟩
  cases he : s.line.pending with
  | none =>
    have zero : s.line.due = 0 := by rw [CreditCompartment.due, he]
    exact False.elim (Nat.not_lt_zero _ (zero ▸ Nat.lt_of_lt_of_le pos amt))
  | some cut =>
    have hcnt : s.line.cleanCount + 1 < 2^128 := by rw [he] at cnt; exact cnt
    have eq : (s.collect H q).line.due = s.line.due - q := by
      unfold CreditState.collect
      dsimp only
      split
      · next h => rw [h,Nat.sub_self]; rfl
      · rw [he]; rfl
    rw [eq]
    have ct : (s.collect H q).line.cleanCount + (s.collect H q).line.pending.isSome.toNat < 2^128 ∧
        (s.collect H q).line.expirySlot < 2^128 := by
      unfold CreditState.collect
      dsimp only
      split
      · exact ⟨hcnt,Nat.two_pow_pos _⟩
      · rw [he]
        rw [CreditCompartment.expirySlot, he] at term
        exact ⟨hcnt,term⟩
    exact ⟨ct.1,ct.2,show s.line.junior.cash 0 + q + (s.line.due - q) < 2^128 by
      rw [Nat.add_assoc, Nat.add_sub_of_le amt]; exact ret,
      Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.sub_le _ q) _) loss⟩


/-- All successor openings keep the same width invariant, including the
counter increment, cash receipts and accumulated junior writeoffs. -/
theorem creditStep_wire {H : Compress} {s : CreditState} {f : CreditFrame}
    (t : CreditTerms) (verify : PqtlsnCashVerifier) (o : CreditOrder)
    (valid : creditFrameValid H s f = true) :
    wireCredit s.line = true ∧ wireCredit (creditStep H t verify s f o).1.line = true := by
  have old := valid
  simp only [creditFrameValid, Bool.and_eq_true] at old
  have wire := old.1.1.1
  refine ⟨wire,?_⟩
  rw [creditStep, ite_eq_left valid]
  split
  · cases o with
    | tick => exact wire
    | draw bytes q expiry =>
      rw [creditTrade]
      split
      · exact wire
      · split
        · next ok => exact creditIssue_wire ok
        · exact wire
    | pay q pad =>
      rw [creditTrade]
      split
      · rw [creditPayment]
        if h : f.slot < s.line.expirySlot ∧ 0 < q ∧ q ≤ s.line.due ∧
            q ≤ s.line.borrower.cash 0 then
          rw [ite_eq_left h]
          exact creditCollect_wire H wire h.2.1 h.2.2.1
        else rw [ite_eq_right h]; exact wire
      · exact wire
  · simp only [wireCredit, Bool.and_eq_true, decide_eq_true_eq] at wire ⊢
    obtain ⟨ac,cnt,_,ret,loss⟩ := wire
    exact ⟨ac,Nat.lt_of_le_of_lt (Nat.le_add_right _ _) cnt,Nat.two_pow_pos _,
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) ret,
      show 0 + (s.line.due + s.line.writtenOff) < 2^128 by rw [Nat.zero_add]; exact loss⟩


end Aurora.Protocol.DreggFiSpine

end
