module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.DreggFi.CoveredDecision
public import Aurora.Protocol.DreggFi.ZkSharpe
public import Aurora.Protocol.DreggFi.CopyVault
public import Aurora.Protocol.DreggFi.LaunchFloor
public import Aurora.Protocol.DreggFi.BatchOrigin

set_option autoImplicit false
set_option backward.match.sparseCases false

public section
namespace Aurora.Protocol.DreggFiSpine

open Aurora.Prelude
open Aurora.Protocol.CustodyAndDreggFi

/-! A managed copy order can spend only on the same certified strategy and
the current reporting horizon. The ledger supplies the policy, frames,
directory and inception registry entry. No account list, position or
signature is an input to the public track-record statement. -/

variable {m n : Nat}

/-- Bind the risk policy as well as the roster in every signed mandate.
The ledger fixes the frame sequence and authenticates the inception root. -/
@[expose] def copyStrategyRoot (H : Compress) (x : SharpeStatement m) :=
  let l := x.limits
  let tag : Hash256 := ⟨0x534841525045, (decide (l.riskFreeBps < 0)).toNat.toUInt64,0,0⟩
  [l.riskFreeBps.natAbs, l.minSharpeBps, l.maxDrawdownBps, l.minAUM].foldl
    (fun r v => H r (natDigest H v)) (H tag x.anchor.root)

@[expose] def copyPolicyFits (l : SharpeLimits) :=
  decide (l.riskFreeBps.natAbs < 2^128 ∧ l.minSharpeBps < 2^128 ∧
    l.maxDrawdownBps < 2^128 ∧ l.minAUM < 2^128)

/-- The master is first at enrollment. Compare the exact final pre-trade
vault, including the portfolio digest and salt, with the signed pool. -/
@[expose] def masterSnapshot (row : EquitySnapshot m) : Option BonsaiVault :=
  match row.accounts.head? with
  | some (.vault a _) => some a.vault
  | _ => none

@[expose] def currentCopyMaster (s : CopyLedger m n) :=
  (s.users (0 : Fin (n+2)).succ).vault

/-- The horizon ends at the batch slot. Both checkers use the same registry
entry. The verifier and signed previous root come from the custody adapter. -/
@[expose] def settleCertifiedCopy (H : Compress) (a : CopyAuthority) (now : Nat)
    (x : SharpeStatement m) (w : ZkSharpeCert m) (p : CopyMandate m n)
    (s : CopyLedger m n) (b : SignedCopyBatch n) : Option (CopyLedger m n) :=
  if x.stop = now ∧ checkZkSharpeCert H x w = true ∧ copyPolicyFits x.limits = true ∧
      (∀ row ∈ w.history, row.epoch = now → masterSnapshot row = some (currentCopyMaster s)) then
    settleSignedCopy H a now (copyStrategyRoot H x) x.anchor.master p s b
  else none

theorem certifiedCopy_sound {H : Compress} {a : CopyAuthority} {now : Nat}
    {x : SharpeStatement m} {w : ZkSharpeCert m} {p : CopyMandate m n}
    {s z : CopyLedger m n} {b : SignedCopyBatch n}
    (ok : settleCertifiedCopy H a now x w p s b = some z) :
    x.stop = now ∧ VerifiedTrackRecord H x w ∧ copyPolicyFits x.limits = true ∧
    (∃ row ∈ w.history, row.epoch = now ∧ masterSnapshot row = some (currentCopyMaster s)) ∧
    CopyExecution H now (copyStrategyRoot H x) x.anchor.master p s (b.recover a s) z ∧
    CopyAuthenticated H a now (copyStrategyRoot H x) x.anchor.master p s b z := by
  unfold settleCertifiedCopy at ok
  split at ok
  · next gate =>
    have cert := zkSharpe_trackRecord_sound gate.2.1
    obtain ⟨row, member, stamp⟩ := cert.epoch x.stop cert.horizon.1 (Nat.le_refl _)
    have time := stamp.trans gate.1
    exact ⟨gate.1, cert, gate.2.2.1, ⟨row, member, time, gate.2.2.2 row member time⟩,
      signedCopy_sound ok⟩
  · cases ok

/-- The transfer has an inception-complete record through the clearing
slot, or there is a collision at two compression calls from these openings. -/
theorem certifiedCopy_enrolled {H : Compress} {a : CopyAuthority} {now : Nat}
    {x : SharpeStatement m} {w : ZkSharpeCert m} {p : CopyMandate m n}
    {s z : CopyLedger m n} {b : SignedCopyBatch n} {ids : List ManagedAccount}
    (enrolled : x.anchor.opening H ids = x.anchor.root)
    (ok : settleCertifiedCopy H a now x w p s b = some z) :
    (∀ e, x.anchor.inception.toNat ≤ e → e ≤ now →
      ∃ row ∈ w.history, row.epoch = e ∧ row.identities = ids ∧
        ∀ u ∈ row.accounts, EquityOpening.check H e (x.frame e) u = true) ∨
    CollisionBetween H (x.anchor.calls H ids) (x.anchor.calls H w.ids) := by
  unfold settleCertifiedCopy at ok
  split at ok
  · next gate =>
    rw [← gate.1]
    exact (zkSharpe_no_survivorship_cherrypick enrolled gate.2.1).imp And.right id
  · cases ok

end Aurora.Protocol.DreggFiSpine

end
