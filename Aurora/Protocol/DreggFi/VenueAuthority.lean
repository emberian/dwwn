module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.DreggFi.VaultAndBdlop
public import Aurora.Protocol.Custody.JortsAndPir

set_option autoImplicit false
set_option backward.match.sparseCases false
public section
namespace Aurora.Protocol.DreggFiSpine
open Aurora.Prelude Aurora.Protocol.CustodyAndDreggFi
open Aurora.Exec.KeccakDuplexMerkle (hash256ToBytes)

/-- Pinned at enrollment, independent of transaction payloads. -/
structure VenueAuthority where
  ledgerId : Hash256
  program : Hash256
  oracleSeed : Hash256
  oracleRoot : Hash256
  recoveryAfterSlot : UInt64
  deriving DecidableEq

structure Endorsement where
  seed : Hash256
  root : Hash256
  wire : ByteArray

@[expose] def Endorsement.key (e : Endorsement) := defaultCompress256 e.seed e.root

@[expose] def Endorsement.verifies (e : Endorsement) (msg : Hash256) :=
  verifyJortsKeccakWire .std128Jorts (hash256ToBytes e.seed) (hash256ToBytes e.root) msg e.wire

@[expose] def signedMessage (a : VenueAuthority) (nonce now : UInt64)
    (v : BonsaiVault) (action : Hash256) : Hash256 :=
  let H := defaultCompress256
  H (H a.ledgerId ⟨0x44574649534947,v.vaultId,nonce,now⟩)
    (H (commitBonsaiVault H v) action)

@[expose] def checkEndorsements {m : Nat} (a : VenueAuthority) (nonce now : UInt64)
    (s : Account m) (action : Hash256) (roles : List Hash256) (proofs : List Endorsement) : Bool :=
  let c := s.vault.custody
  let msg := signedMessage a nonce now s.vault action
  decide (c.programPda = a.program ∧ c.valid = true ∧ roles.Nodup ∧ roles.length ≤ 2 ∧
    proofs.length ≤ 2 ∧ (roles ≠ [] → a.program ∈ roles ∨
      (s.hasDebt = false ∧ a.recoveryAfterSlot.toNat ≤ now.toNat))) &&
    roles.all fun id => decide (id = a.program) ||
      (decide (id = c.ownerKey ∨ id = c.peerOrRecoveryKey) &&
        proofs.any fun e => decide (e.key = id) && e.verifies msg)

@[expose] def oracleMessage (a : VenueAuthority) (nonce now : UInt64) (frame : Hash256) :=
  defaultCompress256 (defaultCompress256 a.ledgerId ⟨0x4f5241434c45,nonce,now,0⟩) frame

@[expose] def checkOracle (a : VenueAuthority) (nonce now : UInt64)
    (frame : Hash256) (wire : ByteArray) : Bool :=
  verifyJortsKeccakWire .std128Jorts (hash256ToBytes a.oracleSeed)
    (hash256ToBytes a.oracleRoot) (oracleMessage a nonce now frame) wire

theorem signed_role_verified {m : Nat} (a : VenueAuthority) (nonce now : UInt64)
    (s : Account m) (action : Hash256) (roles : List Hash256) (proofs : List Endorsement)
    (ok : checkEndorsements a nonce now s action roles proofs = true)
    (id : Hash256) (member : id ∈ roles) (other : id ≠ a.program) :
    ∃ e ∈ proofs, e.key = id ∧ e.verifies (signedMessage a nonce now s.vault action) = true := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 id member
  simp only [decide_eq_false other, Bool.false_or, Bool.and_eq_true, List.any_eq_true,
    decide_eq_true_eq] at h
  exact h.2

/-- Recovery is a ledger transition. The payout is addressed to the existing
owner, never to a caller-selected key. Both parties sign the old commitment
and the fixed maturity. No alternative portfolio digest is accepted. -/
@[expose] def sweepOwner {m : Nat} (a : VenueAuthority) (now nonce : UInt64)
    (old : Hash256) (s : Account m) (proofs : List Endorsement) :
    Option (UInt64 × Account m × Hash256 × (Fin m → Nat)) := do
  let c := s.vault.custody
  let roles := [c.ownerKey, c.peerOrRecoveryKey]
  let intent := defaultCompress256 ⟨0x5357454550,a.recoveryAfterSlot,0,0⟩ c.ownerKey
  guard (wireAccount s = true ∧ nonce.toNat + 1 < 2^64 ∧
    commitBonsaiVault defaultCompress256 s.vault = old)
  let (z, amount) ← recoverAccount defaultCompress256 now.toNat a.recoveryAfterSlot.toNat s roles
  guard (checkEndorsements a nonce now s intent roles proofs)
  return (nonce+1,z,c.ownerKey,amount)

theorem sweepOwner_no_escape {m : Nat} (a : VenueAuthority) (now nonce : UInt64)
    (old : Hash256) (s : Account m) (proofs : List Endorsement)
    (blocked : s.hasDebt = true ∨ now.toNat < a.recoveryAfterSlot.toNat) :
    sweepOwner a now nonce old s proofs = none := by
  unfold sweepOwner
  dsimp only
  rw [recovery_blocked _ s _ _ _ blocked]
  cases guard (f := Option) (wireAccount s = true ∧ nonce.toNat + 1 < 2^64 ∧
    commitBonsaiVault defaultCompress256 s.vault = old) <;> rfl

end Aurora.Protocol.DreggFiSpine
end
