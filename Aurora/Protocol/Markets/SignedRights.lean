module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.Pool5
import all Aurora.Prelude.Basic

/-!
# Issuer liabilities and bearer redemptions

A book is the projection of the ledger onto one sub-asset. Its debits, the
collateral lock and the set of live Pool5 leaves come from the authenticated
ledger transition. The arithmetic checker enforces conservation independently
of how the market allocates those leaves and balances.

At freeze the live leaves become immutable. A cumulative debit on the
corresponding L1 cell allows partial redemption without rewriting a note
or requiring the issuer to sign again.
-/

set_option autoImplicit false

public section
namespace Aurora.Protocol.Markets

open Aurora.Prelude (Hash256 defaultCompress256)
open Aurora.Protocol.CustodyAndSettlement (Pool5Note Pool5Spend NullifierLedger pool5SpendOk
  Pool5JoinSplitTx applyPool5JoinSplit)

structure SubAssetId where
  issuerAccount : Hash256
  termsDigest : Hash256
  collateralAsset : Hash256
  unitCollateralCap : UInt64
  deriving DecidableEq

/-- The first eleven bytes of the leftmost block are ASCII DRGRIGHT/v1 in
little-endian order. All fields of the descriptor enter the Pool5 asset tag.
The home cell keeps the full descriptor, so comparing terms there needs no
assumption about digest uniqueness. -/
@[expose] def SubAssetId.poolAsset (a : SubAssetId) : Hash256 :=
  defaultCompress256
    (defaultCompress256 ⟨0x5448474952475244, 0x31762f, 0, a.unitCollateralCap⟩ a.issuerAccount)
    (defaultCompress256 a.termsDigest a.collateralAsset)

/-- The home address and the descriptor are both authenticated, so a
different issuer cannot move the negative side of a right to its own port. -/
structure OwingPort where
  account : Hash256
  right : SubAssetId
  owing : Nat
  lockedCollateral : Nat
  frozen : Bool
  deriving DecidableEq

@[expose] def OwingPort.signed (p : OwingPort) : Int := -(p.owing : Int)

inductive BearerSource where
  | account (owner : Hash256) (right : SubAssetId) (amount : UInt64)
  | shielded (leaf : UInt32) (note : Pool5Note)
  deriving DecidableEq

@[expose] def BearerSource.isRight (a : SubAssetId) : BearerSource → Bool
  | .account _ id _ => decide (id = a)
  | .shielded _ n => n.assetId == a.poolAsset

@[expose] def BearerSource.amount : BearerSource → Nat
  | .account _ _ n => n.toNat
  | .shielded _ n => n.amount.toNat

structure BearerCell where
  source : BearerSource
  redeemed : Nat
  deriving DecidableEq

/-- A public account has one balance for this asset. A Pool5 leaf is
identified by the same index used in its spend tag. -/
@[expose] def BearerCell.key (c : BearerCell) : Sum Hash256 UInt32 :=
  match c.source with
  | .account who _ _ => .inl who
  | .shielded idx _ => .inr idx

@[expose] def BearerCell.owner (c : BearerCell) : Hash256 :=
  match c.source with
  | .account who _ _ => who
  | .shielded _ n => n.owner

@[expose] def BearerCell.balance (c : BearerCell) : Nat := c.source.amount - c.redeemed

@[expose] def BearerCell.check (a : SubAssetId) (c : BearerCell) : Bool :=
  (c.owner != a.issuerAccount) && c.source.isRight a && decide (c.redeemed ≤ c.source.amount)

structure SignedBook where
  home : OwingPort
  claims : List BearerCell
  deriving DecidableEq

@[expose] def SignedBook.bearerTotal (s : SignedBook) : Nat := (s.claims.map BearerCell.balance).sum

@[expose] def SignedBook.signedNet (s : SignedBook) : Int := s.home.signed + (s.bearerTotal : Int)

@[expose] def SignedBook.bound (a : SubAssetId) (s : SignedBook) : Bool :=
  (s.home.account == a.issuerAccount) && decide (s.home.right = a) &&
  decide (s.claims.map BearerCell.key).Nodup && s.claims.all (BearerCell.check a)

structure SignedBatchDelta where
  asset : SubAssetId
  before : SignedBook
  after : SignedBook
  /-- Negative on issuance, positive on retirement. -/
  issuerDelta : Int
  deriving DecidableEq

@[expose] def checkSignedStructure (d : SignedBatchDelta) : Bool :=
  !d.before.home.frozen && !d.after.home.frozen &&
  d.before.claims.all (fun c => c.redeemed == 0) &&
  d.after.claims.all (fun c => c.redeemed == 0) &&
  d.before.bound d.asset && d.after.bound d.asset

/-- Check the change on each side of the ledger separately. In particular
the post-state supply equality follows from the checks on the two changes.
All sums, differences and products use widened arithmetic. -/
@[expose] def checkSignedBatch (d : SignedBatchDelta) : Bool :=
  checkSignedStructure d &&
  decide (d.before.bearerTotal = d.before.home.owing) &&
  decide (d.before.home.owing * d.asset.unitCollateralCap.toNat ≤ d.before.home.lockedCollateral) &&
  decide (d.after.home.owing * d.asset.unitCollateralCap.toNat ≤ d.after.home.lockedCollateral) &&
  decide (d.after.home.signed = d.before.home.signed + d.issuerDelta) &&
  decide ((d.after.bearerTotal : Int) + d.issuerDelta = (d.before.bearerTotal : Int))

theorem signedBatch_conserves_net_zero_and_backing (d : SignedBatchDelta)
    (ok : checkSignedBatch d = true) :
    d.before.signedNet = 0 ∧ d.after.signedNet = 0 ∧
    d.before.home.owing * d.asset.unitCollateralCap.toNat ≤ d.before.home.lockedCollateral ∧
    d.after.home.owing * d.asset.unitCollateralCap.toNat ≤ d.after.home.lockedCollateral ∧
    d.after.home.owing = d.after.bearerTotal ∧ d.after.home.account = d.asset.issuerAccount ∧
    d.after.home.right = d.asset ∧ (d.after.claims.map BearerCell.key).Nodup ∧
    (∀ c ∈ d.after.claims, c.owner ≠ d.asset.issuerAccount ∧
      c.source.isRight d.asset = true ∧ 0 ≤ (c.balance : Int)) ∧
    d.issuerDelta + ((d.after.bearerTotal : Int) - d.before.bearerTotal) = 0 := by
  simp only [checkSignedBatch, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨shape, net⟩, pre⟩, post⟩, changeHome⟩, changeBearers⟩ := ok
  have bound := (Bool.and_eq_true_iff.mp shape).2
  simp only [SignedBook.bound, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, BearerCell.check, bne_iff_ne] at bound
  obtain ⟨⟨⟨who, right⟩, unique⟩, external⟩ := bound
  unfold OwingPort.signed at changeHome
  refine ⟨?_, ?_, pre, post, by omega, who, right, unique, ?_, by omega⟩
  · unfold SignedBook.signedNet OwingPort.signed
    omega
  · unfold SignedBook.signedNet OwingPort.signed
    omega
  · intro c hc
    exact ⟨(external c hc).1.1, (external c hc).1.2, by omega⟩

/-- One signed entry per actual ledger cell, including each individual
shielded leaf. Different leaves may pay the same owner. -/
@[expose] def SignedBook.entries (s : SignedBook) : List (Hash256 × Int) :=
  (s.home.account, s.home.signed) :: s.claims.map (fun c => (c.owner, (c.balance : Int)))

theorem signedBatch_entries (d : SignedBatchDelta) (ok : checkSignedBatch d = true) :
    (d.after.entries.map Prod.snd).sum = 0 ∧
    ∀ e ∈ d.after.entries, e.2 < 0 →
      e.1 = d.asset.issuerAccount ∧ e.2 = -(d.after.bearerTotal : Int) := by
  obtain ⟨_, net, _, _, debt, owner, _⟩ := signedBatch_conserves_net_zero_and_backing d ok
  constructor
  · have total (cs : List BearerCell) :
        ((cs.map (fun c => (c.owner, (c.balance : Int)))).map Prod.snd).sum =
          ((cs.map BearerCell.balance).sum : Nat) := by
      induction cs with
      | nil => rfl
      | cons c cs ih =>
        simp only [List.map_cons, List.sum_cons, ih, Int.natCast_add]
    rw [SignedBook.entries, List.map_cons, List.sum_cons, total]
    exact net
  · intro e he neg
    rcases List.mem_cons.mp he with h | h
    · subst e
      exact ⟨owner, congrArg (fun n : Nat => -(n : Int)) debt⟩
    · obtain ⟨c, _, rfl⟩ := List.mem_map.mp h
      exact absurd neg (Int.not_lt.mpr (Int.natCast_nonneg c.balance))

/-! ## Installation on authenticated accounts and the Pool5 ledger -/

/-- A ledger-supplied verifier of a grant by this account for the exact
batch and companion JoinSplit. A transfer with no change to the home port
requires no issuer approval. -/
abbrev DebitAuthority := Hash256 → SignedBatchDelta → Pool5JoinSplitTx → Bool

@[expose] def SignedBook.ordinary (s : SignedBook) (who : Hash256) : Nat :=
  ((s.claims.find? (fun c => decide (c.key = .inl who))).map BearerCell.balance).getD 0

@[expose] def checkDebitAuthority (auth : DebitAuthority) (d : SignedBatchDelta)
    (tx : Pool5JoinSplitTx) : Bool :=
  (decide (d.before.home = d.after.home) || auth d.asset.issuerAccount d tx) &&
  d.before.claims.all fun c => match c.source with
    | .account who _ _ => decide (c.balance ≤ d.after.ordinary who) || auth who d tx
    | .shielded _ _ => true

@[expose] def SignedBook.liveNotes (s : SignedBook) : List (UInt32 × Pool5Note) :=
  s.claims.filterMap fun c => match c.source with
    | .account _ _ _ => none
    | .shielded idx n => some (idx, n)

@[expose] def spentNotes (tx : Pool5JoinSplitTx) : List (UInt32 × Pool5Note) :=
  tx.inputs.map fun p => (p.leafIdx, p.note)

/-- Retain every unspent leaf, then append the newly installed notes in
their authenticated insertion order. The JoinSplit checks matching lengths,
spend keys, membership, nullifiers and the updated root. -/
@[expose] def advanceNotes (s : SignedBook) (tx : Pool5JoinSplitTx) : List (UInt32 × Pool5Note) :=
  let spent := spentNotes tx
  s.liveNotes.filter (fun p => !(spent.contains p)) ++
    tx.insertions.zipWith (fun slot out => (slot.1, out.1)) tx.outputs

@[expose] def checkNoteTransition (d : SignedBatchDelta) (tx : Pool5JoinSplitTx) : Bool :=
  (tx.assetId == d.asset.poolAsset) && decide (tx.inputs.map Pool5Spend.leafIdx).Nodup &&
    (spentNotes tx).all (fun p => d.before.liveNotes.contains p) &&
    decide (d.after.liveNotes = advanceNotes d.before tx)

/-- Install both changes or neither. The ledger supplies the current book,
the current pool and the actual resulting collateral lock. The JoinSplit's
public ports move these same rights between notes and ordinary accounts,
so they must not also create a separate balance outside the book. -/
@[expose] def applySignedBatch (current : SignedBook) (pool : NullifierLedger)
    (lockedAfter : Nat) (auth : DebitAuthority) (d : SignedBatchDelta) (tx : Pool5JoinSplitTx) :
    Option (SignedBook × NullifierLedger) :=
  if decide (d.before = current) && (lockedAfter == d.after.home.lockedCollateral) &&
      checkSignedBatch d && checkDebitAuthority auth d tx && checkNoteTransition d tx
  then (applyPool5JoinSplit pool tx).map fun next => (d.after, next)
  else none

theorem applySignedBatch_authorized (current next : SignedBook) (pool pool' : NullifierLedger)
    (lockedAfter : Nat) (auth : DebitAuthority) (d : SignedBatchDelta) (tx : Pool5JoinSplitTx)
    (run : applySignedBatch current pool lockedAfter auth d tx = some (next, pool')) :
    d.before = current ∧ d.after = next ∧ checkSignedBatch d = true ∧
    lockedAfter = next.home.lockedCollateral ∧
    (current.home ≠ next.home → auth d.asset.issuerAccount d tx = true) ∧
    (∀ c ∈ current.claims, ∀ who a q, c.source = .account who a q →
      next.ordinary who < c.balance → auth who d tx = true) ∧
    (∀ p ∈ spentNotes tx, p ∈ current.liveNotes) ∧
    next.liveNotes = advanceNotes current tx ∧ applyPool5JoinSplit pool tx = some pool' := by
  unfold applySignedBatch at run
  split at run
  · rename_i gate
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, checkDebitAuthority,
      checkNoteTransition, List.all_eq_true, List.contains_iff_mem, Bool.or_eq_true] at gate
    obtain ⟨⟨⟨⟨same, lock⟩, accepted⟩, ⟨issuer, grants⟩⟩, ⟨⟨⟨_, _⟩, spent⟩, live⟩⟩ := gate
    subst current
    cases step : applyPool5JoinSplit pool tx with
    | none => rw [step] at run; cases run
    | some ledger =>
      rw [step] at run
      cases run
      refine ⟨rfl, rfl, accepted, lock, issuer.resolve_left, ?_, spent, live, rfl⟩
      intro c mem who a q source debit
      have grant := grants c mem
      simp only [source, Bool.or_eq_true, decide_eq_true_eq] at grant
      exact grant.resolve_left (Nat.not_le.mpr debit)
  · cases run

theorem applySignedBatch_frozen_rejected (current : SignedBook) (pool : NullifierLedger)
    (lockedAfter : Nat) (auth : DebitAuthority) (d : SignedBatchDelta) (tx : Pool5JoinSplitTx)
    (frozen : current.home.frozen = true) :
    applySignedBatch current pool lockedAfter auth d tx = none := by
  cases run : applySignedBatch current pool lockedAfter auth d tx with
  | none => rfl
  | some result =>
    obtain ⟨next, pool'⟩ := result
    obtain ⟨same, _, ok, _⟩ := applySignedBatch_authorized _ _ _ _ _ _ _ _ run
    simp only [checkSignedBatch, checkSignedStructure, Bool.and_eq_true, Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨⟨⟨shape, _⟩, _⟩, _⟩, _⟩, _⟩ := ok
    rw [same, frozen] at shape
    exact absurd shape.1.1.1.1.1 (by decide)

/-! ## Redemption on the frozen ledger -/

@[expose] def SignedBook.checkFrozen (a : SubAssetId) (s : SignedBook) : Bool :=
  s.home.frozen && s.bound a && decide (s.home.owing = s.bearerTotal) &&
    decide (s.home.owing * a.unitCollateralCap.toNat ≤ s.home.lockedCollateral)

@[expose] def SignedBook.freeze (s : SignedBook) : SignedBook :=
  {s with home := {s.home with frozen := true}}

/-- No additional funding or sorting is needed between the accepted live
transition and the first unilateral redemption. -/
theorem signedBatch_freeze_valid (d : SignedBatchDelta) (ok : checkSignedBatch d = true) :
    d.after.freeze.checkFrozen d.asset = true := by
  obtain ⟨_, _, _, backed, supply, _⟩ := signedBatch_conserves_net_zero_and_backing d ok
  simp only [checkSignedBatch, checkSignedStructure, Bool.and_eq_true] at ok
  have bound : d.after.bound d.asset = true := ok.1.1.1.1.1.2
  simp only [SignedBook.checkFrozen, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨rfl, bound⟩, supply⟩, backed⟩

/-- Both replacements and the transfer are installed atomically by the vault. -/
structure TwoAccountFrozenUnwind where
  home : OwingPort
  bearer : BearerCell
  recipient : Hash256
  collateralAsset : Hash256
  paid : Nat
  deriving DecidableEq

/-- Only the home and selected holder's current cells need to be opened.
The authenticated request binds the previous redemption count. No other
holder or issuer supplies a signature. -/
@[expose] def twoAccountFrozenUnwind (a : SubAssetId) (h : OwingPort) (c : BearerCell)
    (caller : Hash256) (expectedRedeemed k : Nat) : Option TwoAccountFrozenUnwind :=
  if (expectedRedeemed == c.redeemed) &&
    (h.frozen && (h.account == a.issuerAccount) && decide (h.right = a) &&
      (caller == c.owner) && c.check a && decide (k ≤ c.balance) && decide (k ≤ h.owing) &&
      decide (h.owing * a.unitCollateralCap.toNat ≤ h.lockedCollateral)) then
    let pay := k * a.unitCollateralCap.toNat
    some ⟨{ h with owing := h.owing - k, lockedCollateral := h.lockedCollateral - pay },
      { c with redeemed := c.redeemed + k }, caller, a.collateralAsset, pay⟩
  else none

/-- The note stays under its immutable root at freeze. Its authenticated
index identifies the cumulative L1 debit, so a second partial redemption
can only spend the remaining balance. The frozen pool admits no JoinSplits. -/
@[expose] def unwindPool5 (a : SubAssetId) (h : OwingPort) (c : BearerCell)
    (frozenPool : NullifierLedger) (p : Pool5Spend) (expectedRedeemed k : Nat) :
    Option TwoAccountFrozenUnwind :=
  if decide (c.source = .shielded p.leafIdx p.note) &&
      pool5SpendOk defaultCompress256 frozenPool a.poolAsset p
  then twoAccountFrozenUnwind a h c p.note.owner expectedRedeemed k
  else none

theorem twoAccountFrozenUnwind_no_replay (a : SubAssetId) (h : OwingPort) (c : BearerCell)
    (caller : Hash256) (nonce k : Nat) (out : TwoAccountFrozenUnwind)
    (run : twoAccountFrozenUnwind a h c caller nonce k = some out) (pos : 0 < k) :
    twoAccountFrozenUnwind a out.home out.bearer caller nonce k = none := by
  unfold twoAccountFrozenUnwind at run
  split at run
  · rename_i gate
    have count : nonce = c.redeemed := eq_of_beq (Bool.and_eq_true_iff.mp gate).1
    cases run
    have stale : (nonce == c.redeemed + k) = false := by
      simp only [beq_eq_false_iff_ne]
      omega
    simp only [twoAccountFrozenUnwind, stale, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · cases run

/-- The lists on either side of the selected cell are a frame for the
proof. Neither is an input to the redemption. They can contain arbitrary
previously redeemed public balances and Pool5 notes. -/
theorem twoAccountFrozenUnwind_complete_and_solvent (a : SubAssetId) (h : OwingPort)
    (c : BearerCell) (left right : List BearerCell) (k : Nat)
    (valid : (SignedBook.mk h (left ++ c :: right)).checkFrozen a = true)
    (afford : k ≤ c.balance) :
    ∃ out, twoAccountFrozenUnwind a h c c.owner c.redeemed k = some out ∧
      out.recipient = c.owner ∧ out.collateralAsset = a.collateralAsset ∧
      out.paid = k * a.unitCollateralCap.toNat ∧
      out.home.lockedCollateral + out.paid = h.lockedCollateral ∧
      out.home.owing + k = h.owing ∧ out.bearer.balance + k = c.balance ∧
      out.bearer.source = c.source ∧
      out.home.owing * a.unitCollateralCap.toNat ≤ out.home.lockedCollateral ∧
      (SignedBook.mk out.home (left ++ out.bearer :: right)).signedNet = 0 ∧
      (SignedBook.mk out.home (left ++ out.bearer :: right)).checkFrozen a = true := by
  simp only [SignedBook.checkFrozen, SignedBook.bound, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, List.all_append, List.all_cons,
    SignedBook.bearerTotal, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at valid
  obtain ⟨⟨⟨frozen, ⟨⟨⟨owner, id⟩, unique⟩, ⟨pl, hc, pr⟩⟩⟩, net⟩, backing⟩ := valid
  have enough : k ≤ h.owing := by omega
  have covered := Nat.le_trans (Nat.mul_le_mul_right a.unitCollateralCap.toNat enough) backing
  have still : (h.owing - k) * a.unitCollateralCap.toNat ≤
      h.lockedCollateral - k * a.unitCollateralCap.toNat := by
    rw [Nat.sub_mul]
    omega
  have debited : ({ c with redeemed := c.redeemed + k } : BearerCell).balance + k = c.balance := by
    unfold BearerCell.balance at afford ⊢
    dsimp only
    omega
  have checked : ({ c with redeemed := c.redeemed + k } : BearerCell).check a = true := by
    simp only [BearerCell.check, BearerCell.owner, Bool.and_eq_true, decide_eq_true_eq] at hc ⊢
    unfold BearerCell.balance at afford
    exact ⟨hc.1, by omega⟩
  simp only [twoAccountFrozenUnwind, frozen, owner, decide_eq_true id, hc, decide_eq_true afford,
    decide_eq_true enough, decide_eq_true backing, beq_self_eq_true, Bool.true_and, ↓reduceIte]
  refine ⟨_, rfl, rfl, rfl, rfl, Nat.sub_add_cancel covered, Nat.sub_add_cancel enough,
    debited, rfl, still, ?_, ?_⟩
  · simp only [SignedBook.signedNet, OwingPort.signed, SignedBook.bearerTotal,
      List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    omega
  · simp only [SignedBook.checkFrozen, SignedBook.bound, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq, List.all_append, List.all_cons, SignedBook.bearerTotal,
      List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    exact ⟨⟨⟨trivial, ⟨⟨⟨trivial, id⟩, unique⟩, pl, checked, pr⟩⟩, by omega⟩, still⟩

/-- Instantiate the two-cell theorem with an actual authenticated, unspent
Pool5 input at the freeze checkpoint, including the leaf index and owner. -/
theorem unwindPool5_complete_and_solvent (a : SubAssetId) (h : OwingPort)
    (frozenPool : NullifierLedger) (p : Pool5Spend) (redeemed k : Nat)
    (left right : List BearerCell)
    (spend : pool5SpendOk defaultCompress256 frozenPool a.poolAsset p = true)
    (valid : (SignedBook.mk h (left ++ ⟨.shielded p.leafIdx p.note, redeemed⟩ :: right)).checkFrozen a = true)
    (afford : k ≤ p.note.amount.toNat - redeemed) :
    ∃ out, unwindPool5 a h ⟨.shielded p.leafIdx p.note, redeemed⟩ frozenPool p redeemed k = some out ∧
      out.recipient = p.note.owner ∧ out.paid = k * a.unitCollateralCap.toNat ∧
      out.home.owing + k = h.owing ∧ out.bearer.balance + k = p.note.amount.toNat - redeemed ∧
      out.home.owing * a.unitCollateralCap.toNat ≤ out.home.lockedCollateral ∧
      (SignedBook.mk out.home (left ++ out.bearer :: right)).checkFrozen a = true := by
  obtain ⟨out, run, recipient, _, pay, _, debt, burned, _, backed, _, post⟩ :=
    twoAccountFrozenUnwind_complete_and_solvent a h ⟨.shielded p.leafIdx p.note, redeemed⟩
      left right k valid afford
  refine ⟨out, ?_, recipient, pay, debt, burned, backed, post⟩
  simp only [unwindPool5, spend]
  exact run

/-! ## Full-width LP ownership -/

structure DarkLadderBin where
  ownerKey : Hash256
  binTick : Int
  side : Bool
  liquidity : UInt64
  deriving DecidableEq

/-- Tick and entry side remain separate from all four owner limbs. -/
@[expose] def DarkLadderBin.positionKey (b : DarkLadderBin) : Hash256 × Int × Bool :=
  (b.ownerKey, b.binTick, b.side)

theorem darkLadderOwnerKey_injective (b c : DarkLadderBin) (same : b.positionKey = c.positionKey) :
    b.ownerKey = c.ownerKey ∧ b.binTick = c.binTick ∧ b.side = c.side :=
  ⟨congrArg Prod.fst same, congrArg (fun p => p.2.1) same, congrArg (fun p => p.2.2) same⟩

/-- Withdraw from exactly the selected position, preserving ownership of any remainder. -/
@[expose] def DarkLadderBin.withdraw (b : DarkLadderBin) (caller : Hash256)
    (tick : Int) (side : Bool) (k : UInt64) : Option DarkLadderBin :=
  if decide (b.positionKey = (caller, tick, side)) && decide (k ≤ b.liquidity)
  then some { b with liquidity := b.liquidity - k } else none

theorem darkLadderOwnerKey_high_limb :
    let lp : DarkLadderBin := ⟨⟨7, 1, 2, 3⟩, -23, true, 5⟩
    lp.withdraw ⟨7, 1, 2, 4⟩ (-23) true 3 = none ∧
      lp.withdraw lp.ownerKey (-23) true 3 = some {lp with liquidity := 2} := by
  decide +kernel

/-- Three distinct bearer cells, including a two-unit Pool5 note, against a
ten-unit issuance fully backed by thirty collateral units. -/
@[expose] def signedBatchExample : SignedBatchDelta :=
  let a : SubAssetId := ⟨⟨1, 0, 0, 0⟩, ⟨2, 0, 0, 0⟩, ⟨3, 0, 0, 0⟩, 3⟩
  let h : OwingPort := ⟨a.issuerAccount, a, 0, 0, false⟩
  let claims : List BearerCell :=
    [⟨.account ⟨4, 0, 0, 0⟩ a 3, 0⟩, ⟨.account ⟨4, 0, 0, 1⟩ a 5, 0⟩,
      ⟨.shielded 9 ⟨a.poolAsset, 2, ⟨5, 0, 0, 0⟩, ⟨6, 0, 0, 0⟩⟩, 0⟩]
  ⟨a, ⟨h, []⟩, ⟨{h with owing := 10, lockedCollateral := 30}, claims⟩, -10⟩

theorem signedBatchExample_ok : checkSignedBatch signedBatchExample = true := by
  simp only [signedBatchExample, checkSignedBatch, checkSignedStructure, SignedBook.bound,
    List.all_cons, BearerCell.check, BearerSource.isRight, beq_self_eq_true]
  decide +kernel

theorem signedBatchExample_rejects :
    let d := signedBatchExample
    let h := d.after.home
    let dup : BearerCell := ⟨.account ⟨4, 0, 0, 1⟩ d.asset 1, 0⟩
    checkSignedBatch {d with after := ⟨{h with lockedCollateral := 29}, d.after.claims⟩} = false ∧
    checkSignedStructure {d with after := ⟨h, dup :: d.after.claims⟩} = false ∧
    checkSignedBatch {d with issuerDelta := -9} = false := by
  simp only [signedBatchExample, checkSignedBatch, checkSignedStructure, SignedBook.bound,
    List.all_cons, BearerCell.check, BearerSource.isRight, beq_self_eq_true]
  decide +kernel

/-- Redeem the two-unit note. Both public holders retain their full cover,
and the same redemption request is stale. -/
theorem signedBatchExample_redemption :
    let d := signedBatchExample
    let c : BearerCell := ⟨.shielded 9 ⟨d.asset.poolAsset, 2, ⟨5, 0, 0, 0⟩, ⟨6, 0, 0, 0⟩⟩, 0⟩
    let left := d.after.claims.take 2
    ∃ out, twoAccountFrozenUnwind d.asset d.after.freeze.home c c.owner 0 2 = some out ∧
      out.paid = 6 ∧ out.home.lockedCollateral = 24 ∧ out.home.owing = 8 ∧
      out.bearer.balance = 0 ∧
      (SignedBook.mk out.home (left ++ [out.bearer])).checkFrozen d.asset = true ∧
      twoAccountFrozenUnwind d.asset out.home out.bearer c.owner 0 2 = none := by
  intro d c left
  have valid : (SignedBook.mk d.after.freeze.home (left ++ [c])).checkFrozen d.asset = true :=
    signedBatch_freeze_valid signedBatchExample signedBatchExample_ok
  obtain ⟨out, run, _, _, paid, debit, owed, burned, _, _, _, post⟩ :=
    twoAccountFrozenUnwind_complete_and_solvent d.asset d.after.freeze.home c left [] 2 valid
      (Nat.le_refl 2)
  change out.paid = 6 at paid
  change out.home.lockedCollateral + out.paid = 30 at debit
  change out.home.owing + 2 = 10 at owed
  change out.bearer.balance + 2 = 2 at burned
  exact ⟨out, run, paid, by omega, by omega, by omega, post,
    twoAccountFrozenUnwind_no_replay _ _ _ _ _ _ _ run (by decide)⟩

end Aurora.Protocol.Markets
end
