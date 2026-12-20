module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.DreggFiSpine
public import Aurora.Protocol.DreggFi.LaunchChecks

set_option autoImplicit false
public section
namespace Aurora.Protocol.DreggFiSpine
open Aurora.Prelude

/-- The original one-coefficient and single-limb-sized inputs never
reach production settlement, for any commitment matrix. -/
theorem balance_wire_limits :
    bdlopParameters 2 2 1 1 1 = false ∧ bdlopParameters 2 2 256 1 (2^50) = false ∧
    shortLeg 1 ((fun _ => (p61First : Int), fun _ _ => 1) : BdlopLeg 1 2 1) = false ∧
    2 * batchCap * max flowCap maskCap < min p61First p61Second := by
  exact ⟨by decide, by decide, by decide, bdlop_crt_room.1⟩

/-- A valid quorum and an otherwise well-formed account do not bypass
the debt or time gates. At maturity all free and pledged units return. -/
theorem debt_and_maturity_witness (H : Compress) :
    let c : ThreeKeyCustody := ⟨⟨1,0,0,0⟩, ⟨2,0,0,0⟩, ⟨3,0,0,0⟩⟩
    let v : BonsaiVault := ⟨4,c,default,default,0,0,0,default⟩
    let u := fun d => refresh H (⟨v,fun _ => 7,fun _ => 11,fun _ => d,0,0,0⟩ : Account 1)
    let pair := [c.ownerKey,c.peerOrRecoveryKey]
    recoverAccount H 10 10 (u 1) pair = none ∧
    recoverAccount H 9 10 (u 0) pair = none ∧
    (recoverAccount H 10 10 (u 0) pair).map (fun z => z.2 0) = some 18 := by
  intro c v u pair
  have hc : c.valid = true := by
    rw [ThreeKeyCustody.valid, decide_eq_true_eq]
    exact ⟨fun e => absurd (congrArg Hash256.w0 e) (by decide : (1 : UInt64) ≠ 2),
      fun e => absurd (congrArg Hash256.w0 e) (by decide : (1 : UInt64) ≠ 3),
      fun e => absurd (congrArg Hash256.w0 e) (by decide : (2 : UInt64) ≠ 3)⟩
  refine ⟨recovery_blocked _ _ _ _ _ (.inl rfl),
    recovery_blocked _ _ _ _ _ (.inr (by decide)), ?_⟩
  have h := (p13_parties_recover_without_program H (u 0) 10 10 hc
    (accountOk_refresh _ _) rfl (Nat.le_refl _)).2
  exact congrArg (Option.map (fun z : Account 1 × (Fin 1 → Nat) => z.2 0)) h

/-- A claimed delegation is insufficient even with the correct slot and
a valid price attestation. An authenticated taker must also be present. -/
theorem swap_needs_attestation {κ m k n r d : Nat} (a : VenueAuthority) (now : UInt64)
    (p : SharePolicy κ m n r d) (t : LaunchTerms m k)
    (s : UInt64 × SharedLedger m k n) (tx : SignedVenue m k n r d κ)
    (clock : Nat) (marks : Fin m → Nat) (spec : MandateSpec)
    (i j : Fin k) (ms ts : List Hash256) (q : MandateQuote m)
    (swap : tx.op = .swap clock marks spec i j ms ts q)
    (out : UInt64 × SharedLedger m k n) (permit : Option (FutarchyDecisionPermit n))
    (ok : settleVenue a now p t s tx = some (out,permit)) :
    let msg := swapDigest i j marks spec q
    clock = now.toNat ∧ checkOracle a tx.nonce now msg tx.oracle = true ∧
    checkEndorsements a tx.nonce now (s.2.venue.wallets i) msg ms (tx.proofs i) = true ∧
    checkEndorsements a tx.nonce now (s.2.venue.wallets j) msg ts (tx.proofs j) = true := by
  have h := (settleVenue_checked ok).1
  simp only [authorizeVenue, swap, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1,h.1.1.2,h.1.2,h.2⟩

end Aurora.Protocol.DreggFiSpine
end
