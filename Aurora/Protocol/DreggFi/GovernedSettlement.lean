module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Evolution.RatchetGate
public import Aurora.Protocol.DreggFiSpine

set_option autoImplicit false

public section
namespace Aurora.Protocol.DreggFiSpine

open Aurora.Prelude
open Aurora.Protocol.CustodyAndDreggFi

open Aurora.Evolution Aurora.OS Aurora.Core Aurora.Core.Umem Aurora.Core.Syntax Aurora.Core.Judge

variable {κ m k n r d : Nat}

theorem settleVote_paid {s z : SharedLedger m k n} {now : Nat} {i j : Fin k}
    {es : List (CoveredEpoch n)} {sig : ByteArray} {v : Option (FutarchyDecisionPermit n)}
    {H : Compress} (ok : settleVote H s now i j es sig = some (z,v)) :
    ∃ p q recipient, s.live i = some (.proposal p recipient) ∧
      z.live i = some (.pending q recipient) ∧
      q.funds.principal + decisionToll p.policy es = p.funds.principal ∧
      requiredActive q.claims ≤ q.funds.principal ∧
      (z.venue.wallets j).cash p.funds.asset =
        (s.venue.wallets j).cash p.funds.asset + decisionToll p.policy es ∧
      v.isSome = checkCoveredDecision p.policy es ∧
      ∀ receipt, v = some receipt → receipt.policy = p.policy ∧ receipt.epochs = es ∧
        receipt.previous = commitBonsaiVault H (s.venue.wallets i).vault ∧
        receipt.lockRoot = decisionDigest defaultCompress256 p := by
  unfold settleVote at ok
  split at ok
  · next p recipient live =>
    dsimp only at ok
    split at ok
    · cases h : clearDecision (commitBonsaiVault H (s.venue.wallets i).vault) now p es sig with
      | none => rw [h] at ok; cases ok
      | some pair =>
        obtain ⟨q, receipt⟩ := pair
        rw [h] at ok
        cases ok
        obtain ⟨paid,funded,_,result,issued⟩ := clearDecision_paid h
        refine ⟨p,q,recipient,live,ite_eq_left rfl,paid,funded,?_,result,?_⟩
        · simp only [SharedLedger.setLock, SharedLedger.replace, refresh, addAt, ↓reduceIte]
        · intro u hu
          obtain ⟨_,_,hp,he,_,_,_,_,_,old,lock⟩ := voteDecision_funded (issued u hu)
          exact ⟨hp, he, old, lock⟩
    · cases ok
  · cases ok

/-- Build the transaction from the witnessed window. The authorization
comes from the signed book, checked against the actual registered escrow. -/
@[expose] def voteTx (nonce now : UInt64) (i j : Fin k) (es : List (CoveredEpoch n))
    (sig : ByteArray) : SignedVenue m k n r d κ :=
  ⟨nonce, .vote now.toNat i j es sig, fun _ => [], ByteArray.empty⟩

theorem signedVote_settles {a : VenueAuthority} {now : UInt64} {policy : SharePolicy κ m n r d}
    {t : LaunchTerms m k} {s z : UInt64 × SharedLedger m k n} {i j : Fin k}
    {es : List (CoveredEpoch n)} {sig : ByteArray} {v : Option (FutarchyDecisionPermit n)}
    (ok : settleVenue a now policy t s (voteTx s.1 now i j es sig) = some (z,v)) :
    settleVote defaultCompress256 s.2 now.toNat i j es sig = some (z.2,v) := by
  unfold settleVenue at ok
  dsimp only at ok
  split at ok
  · split at ok
    · next result permit step =>
      split at ok
      · cases ok
        rw [voteTx, proposeVenue] at step
        exact step
      · cases ok
    · cases ok
  · cases ok

section SharedCopy

/-- A ledger-pinned signing directory and exact pre-state. The mandate
binds the inception roster and performance thresholds. The transaction
cannot select the hash, signature verifier, program or commitment root. -/
@[expose] def copyAdapter (a : VenueAuthority) (keys : Hash256 → Option CopySigningKey)
    (p : CopyLedger m k) : CopyAuthority :=
  ⟨a.ledgerId, a.program, lendRoot defaultCompress256 p, keys, verifyJortsKeccakWire⟩

/-- Registered share assets are the spendable wallet columns. The
separate protected reserve is read-only. Live locks remain segregated. -/
@[expose] def settleSharedCopy (a : VenueAuthority) (keys : Hash256 → Option CopySigningKey)
    (now : UInt64) (t : LaunchTerms m (k+3)) (reserve : Account m)
    (s : SharedLedger m (k+3) n) (x : SharpeStatement m) (w : ZkSharpeCert m)
    (p : CopyMandate m k) (b : SignedCopyBatch k) : Option (SharedLedger m (k+3) n) :=
  let pool : CopyLedger m k := ⟨s.venue.wallets, reserve⟩
  match settleCertifiedCopy defaultCompress256 (copyAdapter a keys pool) now.toNat x w p pool b with
  | none => none
  | some z =>
    let updated := {s with venue := {s.venue with wallets := z.users}}
    if sharedSafe t s && ledgerOpen s && sharedSafe t updated && ledgerOpen updated
    then some updated else none

theorem settleSharedCopy_sound {a : VenueAuthority} {keys : Hash256 → Option CopySigningKey}
    {now : UInt64} {t : LaunchTerms m (k+3)} {reserve : Account m}
    {s z : SharedLedger m (k+3) n} {x : SharpeStatement m} {w : ZkSharpeCert m}
    {p : CopyMandate m k} {b : SignedCopyBatch k}
    (ok : settleSharedCopy a keys now t reserve s x w p b = some z) :
    let pool : CopyLedger m k := ⟨s.venue.wallets, reserve⟩
    let auth := copyAdapter a keys pool
    let root := copyStrategyRoot defaultCompress256 x
    x.stop = now.toNat ∧ VerifiedTrackRecord defaultCompress256 x w ∧
    sharedSafe t z = true ∧ z.live = s.live ∧ z.credit = s.credit ∧
    ∃ result : CopyLedger m k, result.users = z.venue.wallets ∧
      CopyExecution defaultCompress256 now.toNat root x.anchor.master p pool (b.recover auth pool) result ∧
      CopyAuthenticated defaultCompress256 auth now.toNat root x.anchor.master p pool b result := by
  unfold settleSharedCopy at ok
  dsimp only at ok
  split at ok
  · cases ok
  · next result fill =>
    split at ok
    · next guard =>
      cases ok
      obtain ⟨time,record,_,_,exec,authenticated⟩ := certifiedCopy_sound fill
      exact ⟨time,record,(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp guard).1).2,
        rfl,rfl,result,rfl,exec,authenticated⟩
    · cases ok

end SharedCopy

variable {Sig : AlgSig} [DigestRegime Sig] {Φ : List (Ty Sig × SecrecyLabel)}
  {Δ : List (BindEntry Sig)} {pIn pOut : Nat} {retTy : Ty Sig} {sec : SecrecyLabel}
  {FloorInv : retTy.denote → ObsState → Prop}
  (old : UpgradeBundle Sig Φ Δ pIn pOut retTy sec)

/-- The installation boundary consumes one signed ledger operation. It never
accepts a caller-supplied permit. A rejected market or kernel still pays for
the scored book. A failed ledger validation yields no transition at all. -/
@[expose] def settleRatchet (a : VenueAuthority) (now : UInt64) (policy : SharePolicy κ m n r d)
    (t : LaunchTerms m k) (s : UInt64 × SharedLedger m k n)
    (i j : Fin k) (es : List (CoveredEpoch n)) (sig : ByteArray)
    (model : ExecModel) (budget : Nat) (claim : RatchetCostClaim)
    (sub : RatchetSubmission FloorInv old) (registered : FutarchyPolicy) (generation : Nat)
    (parameters : Hash256) :
    Option ((UInt64 × SharedLedger m k n) × Option GovernanceInstall) :=
  (settleVenue a now policy t s (voteTx s.1 now i j es sig)).map fun (z,v) =>
    (z, v.bind (RatchetGate old model budget claim sub registered now.toNat generation parameters))

theorem settleRatchet_sound {a : VenueAuthority} {now : UInt64} {policy : SharePolicy κ m n r d}
    {t : LaunchTerms m k} {s z : UInt64 × SharedLedger m k n} {i j : Fin k}
    {es : List (CoveredEpoch n)} {sig : ByteArray} {model : ExecModel} {budget generation : Nat}
    {claim : RatchetCostClaim} {sub : RatchetSubmission FloorInv old}
    {registered : FutarchyPolicy} {parameters : Hash256} {out : GovernanceInstall}
    (ok : settleRatchet old a now policy t s i j es sig model budget claim sub
      registered generation parameters = some (z,some out)) :
    z.1.toNat = s.1.toNat + 1 ∧ sharedSafe t z.2 = true ∧
    out.code = termStructuralDigest sub.candidate.term ∧ out.parameters = parameters ∧
    out.generation = generation + 1 ∧ checkCoveredDecision registered es = true ∧
    (∃ cert : ParetoRatchetCert FloorInv old sub.candidate,
      sub.evidence = some cert ∧ 0 < claim.requiredDrop ∧
      bundleMeasure canonicalCostWeights sub.candidate + claim.requiredDrop ≤
        bundleMeasure canonicalCostWeights old) ∧
    ∃ p q recipient, s.2.live i = some (.proposal p recipient) ∧
      z.2.live i = some (.pending q recipient) ∧ p.policy = registered ∧
      q.funds.principal + decisionToll registered es = p.funds.principal ∧
      (z.2.venue.wallets j).cash p.funds.asset =
        (s.2.venue.wallets j).cash p.funds.asset + decisionToll registered es := by
  obtain ⟨⟨state, ticket⟩, h, eq⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨sameState, installed⟩ := Prod.mk.inj eq
  change state = z at sameState
  subst state
  obtain ⟨v, received, kernel⟩ := Option.bind_eq_some_iff.mp installed
  subst ticket
  have gate := RatchetGate_sound old kernel
  have verified := settleVenue_checked h
  obtain ⟨p,q,recipient,live,pending,paid,_,payment,_,issued⟩ :=
    settleVote_paid (signedVote_settles h)
  have event := issued v rfl
  have policyEq := event.1.symm.trans gate.1
  have win := gate.2.2.2.1
  rw [event.2.1] at win
  rw [policyEq] at paid payment
  rw [gate.2.2.2.2.2.1]
  exact ⟨verified.2.2.2.2.2, verified.2.2.2.1, rfl,rfl,rfl,win,gate.2.2.2.2.2.2.2,
    p,q,recipient,live,pending,policyEq,paid,payment⟩

end Aurora.Protocol.DreggFiSpine

end
