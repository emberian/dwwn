module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.DreggFi.PublicBalance
public import Aurora.Protocol.DreggFi.BatchBudget
public import Aurora.Protocol.DreggFi.LendVault
public import Aurora.Proof.PresSquares.Receiver

set_option autoImplicit false
set_option backward.match.sparseCases false

public section

namespace Aurora.Protocol.DreggFiSpine

open Aurora.Prelude
open Aurora.Protocol.CustodyAndDreggFi
open Aurora.Proof.LatticeBackends

open Aurora.Proof.PresSquares

/-!
A retail round freezes indices. An owner can submit a vector of instructions
and gets one final margin check. The public header is shared across local
proofs. The only private portfolio in the opening belongs to that owner.
Cash in an account is freely spendable. Only pledged inventory and funded
senior positions count toward margin. Junior first-loss claims do not.
-/

inductive VaultInstruction (m : Nat) where
  | trade (asset : Fin m) (op : CashAction)
  | pledge (asset : Fin m) (qty : Nat)
  | release (asset : Fin m) (qty : Nat)
  | split (asset : Fin m) (shares maturity : Nat)
  | merge (asset : Fin m)
  | mature (asset : Fin m)
  | offset (asset : Fin m)

structure LocalLendTransition (m n d : Nat) where
  old : LendVault m
  instructions : List (VaultInstruction m)
  newSalt : Hash256
  mask : Fin n → NegacyclicElem d
  endorsements : List UInt8

structure LendPacket (κ d : Nat) where
  id : UInt64
  previous : Hash256
  successor : Hash256
  commitment : EphemeralCommit κ d

/-- Transaction-bound authenticated signer recovery supplied by the custody adapter. -/
abbrev RecoverSigners := Hash256 → List UInt8 → List Hash256

variable {κ m n d S : Nat}

/-- Keep the signed encoding injective before compression. An arithmetic
witness may use unbounded intermediate values, but no field is truncated. -/
@[expose] def LendVault.wire (v : LendVault m) : Bool :=
  wireAccount v.wallet && (List.finRange m).all fun a =>
    decide (v.senior a < 2^128 ∧ v.junior a < 2^128) &&
    match v.strips a with
    | none => true
    | some l => decide (l.shares < 2^128 ∧ l.maturity < 2^128 ∧ l.strikeIndex < 2^128)

@[expose] def PoolAsset.wire (p : PoolAsset) : Bool :=
  decide (0 < p.borrowIndex) &&
    [p.idleCash,p.scaledDebt,p.seniorShares,p.juniorShares,p.reserveBuffer,
      p.borrowIndex,p.seniorIndex,p.juniorIndex].all fun q => decide (q < 2^128)

@[expose] def LendEpoch.wire (e : LendEpoch m S) : Bool :=
  decide (0 < m ∧ m < 2^128 ∧ e.slot < e.expiry ∧ e.expiry < 2^128) && e.cone.valid &&
  (List.finRange m).all fun a =>
    (e.before a).wire && (e.after a).wire && (List.finRange S).all fun i =>
      let v := e.cone.vertex i
      [v.bid a,v.ask a,v.chargeLong a,v.chargeShort a,v.allowanceLong a,v.allowanceShort a].all
        fun q => decide (q < 2^128)

@[expose] def LendVault.digest (v : LendVault m) (H : Compress) : Hash256 :=
  let root := (List.finRange m).foldl (fun h a =>
    H h (H (H (natDigest H (v.senior a)) (natDigest H (v.junior a)))
      (stripDigest H (v.strips a)))) (H ⟨0x4c454e4456,1,0,0⟩ (portfolioRoot H v.wallet))
  commitBonsaiVault H {v.wallet.vault with portfolioDigest := root}

@[expose] def poolHeaderDigest (H : Compress) (pool : SharePoolHeader m) : Hash256 :=
  (List.finRange m).foldl (fun h a =>
    let p := pool a
    [p.idleCash, p.scaledDebt, p.seniorShares, p.juniorShares, p.reserveBuffer,
      p.borrowIndex, p.seniorIndex, p.juniorIndex].foldl
      (fun acc x => H acc (natDigest H x)) h) (H ⟨0x4c454e4448,1,0,0⟩ (natDigest H m))

/-- The closing certificate for a retail batch commits to both headers
and the complete oracle frame. Rate resets and losses are separate epochs. -/
@[expose] def LendEpoch.clearingCert (e : LendEpoch m S) (H : Compress) : Hash256 :=
  H (H (H ⟨0x4c454e4443,1,0,0⟩ e.domain) (coneDigest H e.cone))
    (H (H (natDigest H e.slot) (natDigest H e.expiry))
      (H (poolHeaderDigest H e.before) (poolHeaderDigest H e.after)))

@[expose] def LendPacket.message (x : LendPacket κ d) (H : Compress) (cert : Hash256) :=
  let seed := H (H ⟨0x4c454e4450,x.id,0,0⟩ cert) (H x.previous x.successor)
  (List.finRange κ).foldl (fun acc i => (List.finRange d).foldl (fun h t =>
    let z := x.commitment i t
    H h (H ⟨(decide (z < 0)).toNat.toUInt64,0,0,0⟩ (natDigest H z.natAbs))) acc)
    (H seed (H (natDigest H κ) (natDigest H d)))

namespace LendVault

@[expose] def changeShares (u : LendVault m) (a : Fin m) (jr : Bool) (qty : Nat) :=
  if jr then {u with junior := fun i => if i = a then qty else u.junior i}
  else {u with senior := fun i => if i = a then qty else u.senior i}

/-- Use the same conversion functions and guards as the public journal.
The final batch header, not a sequence of temporary public reserves, absorbs
the signed sum. In particular it cannot underflow on simultaneous draws. -/
@[expose] def trade (u : LendVault m) (a : Fin m) (p : PoolAsset) (op : CashAction) :
    Option (LendVault m) := do
  guard (p.step op).isSome
  let w := u.wallet
  let owned := fun jr : Bool => if jr then u.junior a else u.senior a
  match op with
  | .deposit jr q =>
    guard (q ≤ w.cash a)
    let v := u.changeShares a jr (owned jr + p.mintShares jr q)
    return {v with wallet := {w with cash := subAt w.cash a q}}
  | .redeem jr s =>
    guard (s ≤ owned jr)
    let v := u.changeShares a jr (owned jr - s)
    return {v with wallet := {w with cash := addAt w.cash a (p.redeemCash jr s)}}
  | .borrow q =>
    return {u with wallet := {w with
      cash := addAt w.cash a q, debt := addAt w.debt a (p.borrowUnits q)}}
  | .repay s =>
    let q := p.repayCash s
    guard (s ≤ w.debt a ∧ q ≤ w.cash a)
    return {u with wallet := {w with cash := subAt w.cash a q, debt := subAt w.debt a s}}
  | .accrue .. | .foreclose .. => none

/-- Burn as many scaled debt units as the frozen collateral can repay.
Cash is rounded up exactly once. Nothing is released to a keeper or borrower. -/
@[expose] def offsetUnits (u : LendVault m) (p : PoolAsset) (a : Fin m) : Nat :=
  min (u.wallet.debt a) (divFloor (u.wallet.collateral a * ray) p.borrowIndex)

@[expose] def offset (u : LendVault m) (e : LendEpoch m S) (a : Fin m) :
    Option (LendVault m) :=
  let p := e.before a
  let units := u.offsetUnits p a
  let due := p.repayCash units
  if e.cone.valid = true ∧ u.healthy {e with after := e.before} = false ∧
      0 < units ∧ due ≤ u.wallet.collateral a ∧ (p.step (.repay units)).isSome = true then
    some {u with wallet := {u.wallet with
      collateral := subAt u.wallet.collateral a due, debt := subAt u.wallet.debt a units}}
  else none

theorem offset_exact {u v : LendVault m} {e : LendEpoch m S} {a : Fin m}
    (ok : u.offset e a = some v) :
    let p := e.before a
    let units := u.offsetUnits p a
    v.wallet.cash = u.wallet.cash ∧ v.wallet.debt a < u.wallet.debt a ∧
    v.wallet.debt a + units = u.wallet.debt a ∧
    v.wallet.collateral a + p.repayCash units = u.wallet.collateral a := by
  unfold offset at ok
  dsimp only at ok
  split at ok
  · next gate =>
    cases ok
    have bound : u.offsetUnits (e.before a) a ≤ u.wallet.debt a := Nat.min_le_left _ _
    simp only [subAt, ↓reduceIte]
    exact ⟨True.intro, Nat.sub_lt (Nat.lt_of_lt_of_le gate.2.2.1 bound) gate.2.2.1,
      Nat.sub_add_cancel bound, Nat.sub_add_cancel gate.2.2.2.1⟩
  · cases ok

@[expose] def instruct (u : LendVault m) (e : LendEpoch m S) (op : VaultInstruction m) :
    Option (LendVault m) := do
  let w := u.wallet
  match op with
  | .trade a t => u.trade a (e.before a) t
  | .offset a => u.offset e a
  | .pledge a q =>
    guard (0 < q ∧ q ≤ w.cash a)
    return {u with wallet := {w with
      cash := subAt w.cash a q, collateral := addAt w.collateral a q}}
  | .release a q =>
    guard (0 < q ∧ q ≤ w.collateral a)
    return {u with wallet := {w with
      cash := addAt w.cash a q, collateral := subAt w.collateral a q}}
  | .split a s t =>
    let (free,lot) ← splitSenior e.slot t (e.before a).seniorIndex s (u.senior a) (u.strips a)
    return {u with senior := fun i => if i = a then free else u.senior i
                   strips := fun i => if i = a then lot else u.strips i}
  | .merge a =>
    let (free,lot) ← mergeSenior (u.senior a) (u.strips a)
    return {u with senior := fun i => if i = a then free else u.senior i
                   strips := fun i => if i = a then lot else u.strips i}
  | .mature a =>
    let l ← u.strips a
    let (_,pt,yt) ← l.exercise e.slot (e.before a)
    let cash := addAt w.cash a (pt + yt)
    return {u with wallet := {w with cash}, strips := fun i => if i = a then none else u.strips i}

/-- No instruction can swap the vault identity, change its mandate, or
reset its receipt cursor. The outer transaction re-salts the result. -/
theorem instruct_preserves_vault {u v : LendVault m} (e : LendEpoch m S)
    (op : VaultInstruction m) (ok : u.instruct e op = some v) :
    v.wallet.vault = u.wallet.vault := by
  cases op with
  | trade a act =>
    change u.trade a (e.before a) act = some v at ok
    unfold trade at ok
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp ok
    cases act with
    | deposit _ _ | redeem _ _ | repay _ =>
      obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp h
      cases out
      rfl
    | borrow => cases h; rfl
    | accrue | foreclose => cases h
  | offset a =>
    change u.offset e a = some v at ok
    unfold offset at ok
    dsimp only at ok
    split at ok
    · cases ok; rfl
    · cases ok
  | pledge _ _ | release _ _ | split _ _ _ | merge _ =>
    rw [instruct] at ok
    obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp ok
    cases out
    rfl
  | mature a =>
    rw [instruct] at ok
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp h
    cases out
    rfl

end LendVault

/-- Four independent blocks. Pool idle cash changes with the opposite sign
from participant cash. Debt and share counts have the same orientation. -/
abbrev lendWidth (m : Nat) := (m+m)+(m+m)

@[expose] def lendColumns (cash debt senior junior : Fin m → Int) :
    Fin (lendWidth m) → Int :=
  Fin.addCases (motive := fun _ => Int)
    (Fin.addCases (motive := fun _ => Int) cash debt)
    (Fin.addCases (motive := fun _ => Int) senior junior)

@[expose] def headerDelta (e : LendEpoch m S) :=
  lendColumns (fun a => ((e.before a).idleCash : Int) - (e.after a).idleCash)
    (fun a => ((e.after a).scaledDebt : Int) - (e.before a).scaledDebt)
    (fun a => ((e.after a).seniorShares : Int) - (e.before a).seniorShares)
    (fun a => ((e.after a).juniorShares : Int) - (e.before a).juniorShares)

@[expose] def vaultDelta (u v : LendVault m) :=
  lendColumns (reserveChange u.wallet v.wallet)
    (fun a => (v.wallet.debt a : Int) - u.wallet.debt a)
    (fun a => (v.seniorTotal a : Int) - u.seniorTotal a)
    (fun a => (v.junior a : Int) - u.junior a)

@[expose] def costedLeg (pool : SharePoolHeader m)
    (l : BdlopLeg (lendWidth m) n d) : Bool :=
  decide (∀ a : Fin m, withinBudget (pool a)
    (l.1 ((a.castAdd m).castAdd (m+m))) (l.1 ((a.natAdd m).castAdd (m+m)))
    (l.1 ((a.castAdd m).natAdd (m+m))) (l.1 ((a.natAdd m).natAdd (m+m))) = true)

/-- All metadata except portfolio, slot and salt stays with the old vault.
An underwater borrower can still post more collateral or pay down debt. -/
@[expose] def localResult (H : Compress) (e : LendEpoch m S) (w : LocalLendTransition m n d) :
    Option (LendVault m) := do
  guard (w.old.wire && e.wire)
  guard (w.old.wallet.lastSlot < e.slot ∧ e.slot < e.expiry ∧
    w.old.wallet.vault.salt ≠ w.newSalt ∧ w.instructions.isEmpty = false)
  let u ← w.instructions.foldlM (fun v op => v.instruct e op) w.old
  let v : LendVault m := {u with wallet := refresh H {u.wallet with
    vault := {w.old.wallet.vault with salt := w.newSalt}, lastSlot := e.slot}}
  guard v.wire
  guard (v.healthy e || w.instructions.all (fun
    | .trade _ (.repay _) | .pledge .. | .offset .. => true
    | _ => false))
  return v

@[expose] def localPacket (H : Compress) (A : ModuleSisMatrix κ (lendWidth m+n) d)
    (w : LocalLendTransition m n d) (v : LendVault m) : LendPacket κ d :=
  ⟨w.old.wallet.vault.vaultId, w.old.digest H, v.digest H,
    bdlopValueBalanceCommit A (vaultDelta w.old v) w.mask⟩

@[expose] def samePacket (x y : LendPacket κ d) : Bool :=
  decide (x.id = y.id ∧ x.previous = y.previous ∧ x.successor = y.successor) &&
    (List.finRange κ).all fun i => (List.finRange d).all fun t =>
      decide (x.commitment i t = y.commitment i t)

theorem samePacket_eq {x y : LendPacket κ d} (ok : samePacket x y = true) : x = y := by
  rw [samePacket, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨a,b,c⟩,h⟩ := ok
  have eq : x.commitment = y.commitment := funext fun i => funext fun t =>
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i
      (List.mem_finRange i)) t (List.mem_finRange t))
  cases x
  cases y
  dsimp only at a b c eq
  cases a
  cases b
  cases c
  cases eq
  rfl

/-- The recovery quorum may submit only a single deterministic netting
instruction. A mixed batch still requires the account owner. -/
@[expose] def localAuthorized (H : Compress) (auth : RecoverSigners) (e : LendEpoch m S)
    (x : LendPacket κ d) (w : LocalLendTransition m n d) : Bool :=
  let who := auth (x.message H (e.clearingCert H)) w.endorsements
  let keys := w.old.wallet.vault.custody
  (decide (who = [keys.programPda,keys.ownerKey]) && ownerAuthorized H w.old.wallet who) ||
    match w.instructions with
    | [.offset _] => accountOk H w.old.wallet && keys.authorizes who &&
        decide (who = [keys.programPda,keys.peerOrRecoveryKey])
    | _ => false

/-- An operator acting without the borrower may authorize exactly one
same-asset offset. It cannot add a release, withdrawal or second instruction. -/
theorem localAuthorized.offset_only {H : Compress} {auth : RecoverSigners}
    {e : LendEpoch m S} {x : LendPacket κ d} {w : LocalLendTransition m n d}
    (ok : localAuthorized H auth e x w = true)
    (absent : w.old.wallet.vault.custody.ownerKey ∉ auth (x.message H (e.clearingCert H)) w.endorsements) :
    let keys := w.old.wallet.vault.custody
    (∃ a, w.instructions = [.offset a]) ∧
    auth (x.message H (e.clearingCert H)) w.endorsements = [keys.programPda,keys.peerOrRecoveryKey] := by
  unfold localAuthorized at ok
  dsimp only at ok
  rcases Bool.or_eq_true_iff.mp ok with owner | forced
  · exact False.elim (absent (of_decide_eq_true (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp owner).2).2))
  · split at forced
    · next a h => exact ⟨⟨a,h⟩, of_decide_eq_true (Bool.and_eq_true_iff.mp forced).2⟩
    · cases forced

@[expose] def checkLocalLendTransition (H : Compress) (auth : RecoverSigners)
    (A : ModuleSisMatrix κ (lendWidth m+n) d) (B : Nat) (e : LendEpoch m S)
    (x : LendPacket κ d) (w : LocalLendTransition m n d) : Bool :=
  match localResult H e w with
  | none => false
  | some v =>
    let l := (vaultDelta w.old v, w.mask)
    samePacket x (localPacket H A w v) && shortLeg B l && costedLeg e.before l &&
      localAuthorized H auth e x w

@[expose] def localLendPresentation (H : Compress) (auth : RecoverSigners)
    (A : ModuleSisMatrix κ (lendWidth m+n) d) (B : Nat) (e : LendEpoch m S) : PresObj where
  Stmt := LendPacket κ d
  Wit _ := LocalLendTransition m n d
  Meaning x := ∃ w, checkLocalLendTransition H auth A B e x w = true

@[expose] def localLendRealization (H : Compress) (auth : RecoverSigners)
    (A : ModuleSisMatrix κ (lendWidth m+n) d) (B : Nat) (e : LendEpoch m S) :
    Realizes (localLendPresentation H auth A B e) where
  valid x w := checkLocalLendTransition H auth A B e x w = true
  exactMeaning _ := Iff.rfl

end Aurora.Protocol.DreggFiSpine

end
