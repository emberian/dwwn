module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.DreggFiSpine

set_option autoImplicit false
set_option backward.match.sparseCases false

public section
namespace Aurora.Protocol.DreggFiSpine

open Aurora.Prelude Aurora.Protocol.CustodyAndDreggFi Aurora.Proof.LatticeBackends

variable {κ m k n r d : Nat}

structure SignedFloor (m k r d : Nat) where
  nonce : UInt64
  action : FloorAction m k r d
  proofs : Fin k → List Endorsement
  bankProofs : List Endorsement
  oracle : ByteArray

@[expose] def floorFields (op : FloorAction m k r d) : List Nat :=
  match op with
  | .mint q _ => 1 :: (List.finRange k).map q
  | .subscribe q _ => 2 :: (List.finRange k).map q
  | .burn i x _ => [3,i.val,x]
  | .trade i j x y _ => [4,i.val,j.val,x,y]
  | .interest rate l =>
    match l.action with
    | .fundYield i b q => [5,rate,i.val,b.val,q,l.marks.now,l.marks.expirySlot]
    | _ => []
  | .accrue b i j => [6,b,i,j]
  | .rent request =>
    let bid := request.bid.elim [0] fun b => [1,b.seat.manager.val,b.seat.rate,b.slots]
    let quote := request.quote.elim [0] fun q => [1,q.1.val,q.2.1,q.2.2]
    7 :: (bid ++ quote)

@[expose] def floorIntent (t : LaunchTerms m k) (s : SharedFloor m k n) (op : FloorAction m k r d) :=
  launchFields t ++ [k,s.backing.price,s.ledger.venue.supply,s.rentThrough] ++ floorFields op

/-- The reserve commitment and the complete bounded action are common
to all endorsers. The per-wallet signature adds the ledger, nonce and slot. -/
@[expose] def floorMessage (t : LaunchTerms m k) (s : SharedFloor m k n) (op : FloorAction m k r d) :=
  let H := defaultCompress256
  H (commitBonsaiVault H s.backing.senior.vault) (decisionHash H 0x464c4f4f52 (floorIntent t s op))

@[expose] def authorizeFloor (a : VenueAuthority) (now : UInt64) (t : LaunchTerms m k)
    (s : SharedFloor m k n) (tx : SignedFloor m k r d) : Bool :=
  let fields := floorIntent t s tx.action
  let message := floorMessage t s tx.action
  let signed := fun i keys =>
    checkEndorsements a tx.nonce now (s.ledger.venue.wallets i) message keys (tx.proofs i)
  let owner := fun i => signed i [a.program,(s.ledger.venue.wallets i).vault.custody.ownerKey]
  boundedFields fields && match tx.action with
  | .mint q keys | .subscribe q keys =>
    (List.finRange k).all fun i => decide (q i = 0) || signed i (keys i)
  | .trade i j _ _ _ => owner i && owner j
  | .burn i _ keys => signed i keys
  | .interest _ op =>
    match op.action with
    | .fundYield i _ _ =>
      decide (op.marks.now = now.toNat) && signed i (op.signatures i) &&
        checkEndorsements a tx.nonce now s.backing.senior message op.reserveSignatures tx.bankProofs
    | _ => false
  | .accrue .. => true
  | .rent req =>
    decide (s.rentThrough < now.toNat) &&
      req.bid.elim true (fun b => owner b.seat.manager) && req.quote.elim true (fun q => owner q.1)

/-- Accrual is subject to the very same clock, oracle and rate book as
every other lender. An unapproved bump cannot change the header. -/
@[expose] def floorCredit (a : VenueAuthority) (now : UInt64) (p : SharePolicy κ m n r d)
    (t : LaunchTerms m k) (s : SharedFloor m k n) (tx : SignedFloor m k r d) :
    Option (ShareLedger m) :=
  match tx.action with
  | .accrue .. =>
    (settleVenue a now p t (s.nonce,s.project t)
      ⟨tx.nonce,.lending (.resetRate t.payment),tx.proofs,tx.oracle⟩).map fun out => out.1.2.credit
  | _ => some s.ledger.credit

@[expose] def installFloor (s : SharedFloor m k n) (v : FloorLaunch m k) (credit : ShareLedger m)
    (now : UInt64) (op : FloorAction m k r d) : SharedFloor m k n :=
  ⟨s.nonce + 1,{s.ledger with venue := v.venue, credit},v.attach () (),
    match op with | .rent _ => now.toNat | _ => s.rentThrough⟩

/-- The fixed matrix is for paid transfer legs. The share policy contains
the distinct matrix for the lender's private credit relation. -/
@[expose] def settleSharedFloor (a : VenueAuthority) (now : UInt64) (p : SharePolicy κ m n r d)
    (A : ModuleSisMatrix κ (m+r) d) (B : Nat) (t : LaunchTerms m k) (s : SharedFloor m k n)
    (tx : SignedFloor m k r d) : Option (SharedFloor m k n) :=
  if tx.nonce = s.nonce ∧ s.nonce.toNat + 1 < 2^64 ∧ s.valid t = true ∧
      authorizeFloor a now t s tx = true then
    (floorCredit a now p t s tx).bind fun c =>
      (commitFloor defaultCompress256 t A B (s.current t) tx.action).bind fun v =>
        let z := installFloor s v c now tx.action
        if v.market = c.header t.payment ∧ z.valid t = true then some z else none
  else none

theorem settleSharedFloor_checked {a : VenueAuthority} {now : UInt64} {p : SharePolicy κ m n r d}
    {A : ModuleSisMatrix κ (m+r) d} {B : Nat} {t : LaunchTerms m k} {s z : SharedFloor m k n}
    {tx : SignedFloor m k r d} (ok : settleSharedFloor a now p A B t s tx = some z) :
    authorizeFloor a now t s tx = true ∧ tx.nonce = s.nonce ∧ z.nonce.toNat = s.nonce.toNat + 1 ∧
    sharedSafe t (z.project t) = true ∧ floorLedgerOk t (z.current t) = true ∧
    ∀ scale, intrinsicFloor t scale (s.current t) ≤ intrinsicFloor t scale (z.current t) := by
  unfold settleSharedFloor at ok
  split at ok
  · next h =>
    obtain ⟨c,_,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨v,hv,out⟩ := Option.bind_eq_some_iff.mp rest
    dsimp only at out
    split at out
    · next final =>
      cases out
      obtain ⟨eq,valid⟩ := final
      obtain ⟨nonce,room,old,auth⟩ := h
      simp only [SharedFloor.valid, Bool.and_eq_true] at old valid
      refine ⟨auth,nonce,?_,valid.1.1.1,valid.1.1.2,fun scale => ?_⟩
      · change (s.nonce + 1).toNat = _
        rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt room]
      · have cap := (of_decide_eq_true old.1.1.1).1
        have growth := (floorStep_safe defaultCompress256 t A B scale (s.current t) tx.action
          cap old.1.1.2).2.2.2.2
        rw [floorStep, hv, Option.getD_some] at growth
        have installed : (installFloor s v c now tx.action).current t = v := by
          change v.attach v.venue (c.header t.payment) = v
          rw [← eq]
          rfl
        rw [installed]
        exact growth
    · cases out
  · cases ok

private theorem subscriptions_signed_iff (q : Fin k → Nat) (signed : Fin k → Bool) :
    ((List.finRange k).all fun i => decide (q i = 0) || signed i) = true ↔
      ∀ i, 0 < q i → signed i = true := by
  rw [List.all_eq_true]
  constructor
  · intro h i pos
    exact (Bool.or_eq_true_iff.mp (h i (List.mem_finRange i))).resolve_left
      (fun e => Nat.ne_of_gt pos (of_decide_eq_true e))
  · intro h i _
    rcases Nat.eq_zero_or_pos (q i) with zero | pos
    · exact Bool.or_eq_true_iff.mpr (.inl (decide_eq_true zero))
    · exact Bool.or_eq_true_iff.mpr (.inr (h i pos))

private theorem posted_signed_iff {α : Type} (x : Option α) (signed : α → Bool) :
    x.elim true signed = true ↔ (∀ y, x = some y → signed y = true) := by
  cases x with
  | none => exact ⟨fun _ _ h => (nomatch h), fun _ => rfl⟩
  | some y =>
    exact ⟨fun ok _ e => (Option.some.inj e) ▸ ok, fun h => h y rfl⟩

/-- Characterize the authorization boundary separately from execution.
Only subscribers with a positive allocation must sign. An interest transfer
binds both vaults at the attested slot. Rent bids and fee quotes are
independently optional, and every supplied message needs its own signer.
Accrual authority is checked by the signed lender transaction below. -/
theorem authorizeFloor_iff (a : VenueAuthority) (now : UInt64) (t : LaunchTerms m k)
    (s : SharedFloor m k n) (tx : SignedFloor m k r d) :
    let msg := floorMessage t s tx.action
    let signed := fun i keys =>
      checkEndorsements a tx.nonce now (s.ledger.venue.wallets i) msg keys (tx.proofs i) = true
    let owner := fun i => signed i [a.program,(s.ledger.venue.wallets i).vault.custody.ownerKey]
    authorizeFloor a now t s tx = true ↔
      (∀ word ∈ floorIntent t s tx.action, word < 2^128) ∧
      match tx.action with
      | .mint q keys | .subscribe q keys => ∀ i, 0 < q i → signed i (keys i)
      | .trade i j .. => owner i ∧ owner j
      | .burn i _ keys => signed i keys
      | .interest _ op =>
        match op.action with
        | .fundYield i _ _ =>
          op.marks.now = now.toNat ∧ signed i (op.signatures i) ∧
          checkEndorsements a tx.nonce now s.backing.senior msg
            op.reserveSignatures tx.bankProofs = true
        | _ => False
      | .accrue .. => True
      | .rent req =>
        s.rentThrough < now.toNat ∧
        (∀ b, req.bid = some b → owner b.seat.manager) ∧
        (∀ q, req.quote = some q → owner q.1) := by
  dsimp only
  unfold authorizeFloor
  rw [Bool.and_eq_true, boundedFields, List.all_eq_true]
  apply and_congr
  · simp only [decide_eq_true_eq]
  · cases act : tx.action with
    | mint q keys | subscribe q keys => exact subscriptions_signed_iff q _
    | burn => exact Iff.rfl
    | trade => exact Bool.and_eq_true_iff
    | accrue => exact ⟨fun _ => True.intro,fun _ => rfl⟩
    | interest _ op =>
      dsimp only
      cases op.action <;> simp only [Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
    | rent req =>
      simp only [Bool.and_eq_true, posted_signed_iff, decide_eq_true_eq, and_assoc]

private theorem floor_owner_proof {a : VenueAuthority} {nonce now : UInt64}
    {w : Account m} {msg : Hash256} {proofs : List Endorsement}
    (auth : checkEndorsements a nonce now w msg [a.program,w.vault.custody.ownerKey] proofs = true) :
    ∃ e ∈ proofs, e.key = w.vault.custody.ownerKey ∧
      e.verifies (signedMessage a nonce now w.vault msg) = true := by
  obtain ⟨program,valid,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp auth).1
  have other := (of_decide_eq_true valid).1
  apply signed_role_verified _ _ _ _ _ _ _ auth _ (List.mem_cons_of_mem _ List.mem_cons_self)
  exact fun eq => other (program.trans eq.symm)

/-- Both owners endorsed the same exact quantity and payment. Each wire
also binds its own prior vault commitment and the consumed ledger nonce. -/
theorem signedFloor_trade_both_owners {a : VenueAuthority} {now : UInt64}
    {p : SharePolicy κ m n r d} {A : ModuleSisMatrix κ (m+r) d} {B : Nat}
    {t : LaunchTerms m k} {s z : SharedFloor m k n} {tx : SignedFloor m k r d}
    {i j : Fin k} {qty cost : Nat} {keys : List Hash256}
    (ok : settleSharedFloor a now p A B t s tx = some z)
    (act : tx.action = .trade i j qty cost keys) :
    let signed := fun u =>
      let v := (s.ledger.venue.wallets u).vault
      ∃ e ∈ tx.proofs u, e.key = v.custody.ownerKey ∧
        e.verifies (signedMessage a s.nonce now v (floorMessage t s tx.action)) = true
    signed i ∧ signed j := by
  obtain ⟨auth,nonce,_⟩ := settleSharedFloor_checked ok
  have roles := ((authorizeFloor_iff a now t s tx).mp auth).2
  rw [act] at roles
  dsimp only
  rw [← nonce, act]
  exact ⟨floor_owner_proof roles.1, floor_owner_proof roles.2⟩

/-- The signed rate reset is mandatory for an index bump. The oracle wire
covers the current header, the selected payment asset and its rate book. -/
theorem signedFloor_accrual_oracle {a : VenueAuthority} {now : UInt64}
    {p : SharePolicy κ m n r d} {A : ModuleSisMatrix κ (m+r) d} {B : Nat}
    {t : LaunchTerms m k} {s z : SharedFloor m k n} {tx : SignedFloor m k r d}
    {borrow senior junior : Nat} (ok : settleSharedFloor a now p A B t s tx = some z)
    (act : tx.action = .accrue borrow senior junior) :
    let c := s.ledger.credit
    let frame := c.epoch p c.header (p.now + 1)
    checkOracle a tx.nonce now (c.oracleMessage p defaultCompress256 frame
      (.resetRate t.payment)) tx.oracle = true := by
  unfold settleSharedFloor at ok
  split at ok
  · obtain ⟨_,credit,_⟩ := Option.bind_eq_some_iff.mp ok
    rw [floorCredit, act] at credit
    obtain ⟨⟨state,permit⟩,accepted,_⟩ := Option.map_eq_some_iff.mp credit
    have signed := (settleVenue_checked accepted).1
    simp only [authorizeVenue, Bool.and_eq_true] at signed
    exact signed.2
  · cases ok

end Aurora.Protocol.DreggFiSpine
end
