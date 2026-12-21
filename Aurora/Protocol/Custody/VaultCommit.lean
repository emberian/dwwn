module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Prelude.Basic
public import Aurora.Protocol.Pool5
public import Aurora.Exec.KeccakBytes
public import Aurora.Proof.LatticeBackends.GadgetsAndPrivacy

set_option autoImplicit false

public section

namespace Aurora.Protocol.VaultCommit

open Aurora.Prelude
open Aurora.Protocol.CustodyAndSettlement
open Aurora.Proof.LatticeBackends
open Aurora.Exec.KeccakDuplexMerkle (hash256ToBytes)

/-- Non-custodial 2-of-3 `[programPda, ownerKey, peerOrRecoveryKey]` vault authority (`passwap` P12/P13). -/
structure ThreeKeyCustody where
  programPda        : Hash256
  ownerKey          : Hash256
  peerOrRecoveryKey : Hash256
  deriving DecidableEq, Repr

/-- The private opening of a vault. Its public image is the 32-byte `commitBonsaiVault`. -/
structure BonsaiVault where
  vaultId           : UInt64
  custody           : ThreeKeyCustody
  mandateDigest     : Hash256
  portfolioDigest   : Hash256
  mmrCursor         : UInt64
  spentWindowBitmap : UInt64
  tachyonEpoch      : UInt64
  salt              : Hash256
  deriving DecidableEq, Repr

/-! ## One private vault opening and one 32-byte public image

Use `defaultCompress256` for Keccak. As in Pool5, H is explicit so checker
correctness does not depend on a global injectivity assumption. -/

@[expose] def commitBonsaiVault (H : Hash256 → Hash256 → Hash256) (v : BonsaiVault) : Hash256 :=
  let c := v.custody
  let keys := H (H ⟨0x424f4e534149, 1, 0, 0⟩ c.programPda) (H c.ownerKey c.peerOrRecoveryKey)
  let state := H ⟨v.vaultId, v.mmrCursor, v.spentWindowBitmap, v.tachyonEpoch⟩ v.salt
  H (H keys state) (H v.mandateDigest v.portfolioDigest)

theorem commitBonsaiVault_bytes (H : Hash256 → Hash256 → Hash256) (v : BonsaiVault) :
    (hash256ToBytes (commitBonsaiVault H v)).size = 32 := by
  unfold hash256ToBytes
  dsimp only
  simp only [ByteArray.size_push]
  decide

@[expose] def ThreeKeyCustody.valid (c : ThreeKeyCustody) : Bool :=
  decide (c.programPda ≠ c.ownerKey ∧ c.programPda ≠ c.peerOrRecoveryKey ∧
    c.ownerKey ≠ c.peerOrRecoveryKey)

/-- The adapter supplies authenticated signers for this exact transition.
Counting keys by membership prevents duplicate signatures from inflating the quorum. -/
@[expose] def ThreeKeyCustody.authorizes (c : ThreeKeyCustody) (signers : List Hash256) : Bool :=
  c.valid && decide ((c.ownerKey ∈ signers ∧ c.peerOrRecoveryKey ∈ signers) ∨
    (c.programPda ∈ signers ∧ (c.ownerKey ∈ signers ∨ c.peerOrRecoveryKey ∈ signers)))

theorem p12_no_vault_moves_on_program_alone (v : BonsaiVault) (signers : List Hash256)
    (onlyPda : ∀ k ∈ signers, k = v.custody.programPda) :
    v.custody.authorizes signers = false := by
  have denied : v.custody.authorizes signers = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    simp only [ThreeKeyCustody.authorizes, ThreeKeyCustody.valid, Bool.and_eq_true,
      decide_eq_true_eq] at yes
    obtain ⟨⟨hp, hq, _⟩, (⟨ho, _⟩ | ⟨_, ho | hr⟩)⟩ := yes
    · exact hp (onlyPda _ ho).symm
    · exact hp (onlyPda _ ho).symm
    · exact hq (onlyPda _ hr).symm
  exact denied

/-- Quorum arithmetic alone does not authorize an account recovery. -/
theorem parties_quorum (v : BonsaiVault)
    (valid : v.custody.valid = true) :
    let s := [v.custody.ownerKey, v.custody.peerOrRecoveryKey]
    v.custody.programPda ∉ s ∧ v.custody.authorizes s = true := by
  intro s
  have auth : v.custody.authorizes s = true := by
    rw [ThreeKeyCustody.authorizes, valid, Bool.true_and, decide_eq_true_eq]
    exact .inl ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
  refine ⟨?_, auth⟩
  rw [ThreeKeyCustody.valid, decide_eq_true_eq] at valid
  simp only [s, List.mem_cons, List.not_mem_nil, or_false]
  exact fun h => h.elim valid.1 valid.2.1

/-! ## Account opening
Cash, pledged collateral and debt per asset, with a usage meter. All of it is
committed under the same salt-bearing vault. Asset indices refer to a fixed
registry. -/

abbrev Compress := Hash256 → Hash256 → Hash256

/-- The same two-word input wiring is used for value execution and for
tracing a compressor's hardware observations. -/
@[expose] def digest128 {α : Type} (compress : Hash256 → Hash256 → α) (lo hi : UInt64) : α :=
  compress ⟨0x4e4154313238,0,0,0⟩ ⟨lo,hi,0,0⟩

/-- Signed inputs are limited to 128 bits by the wire checker. The natural
carrier is used for exact arithmetic outside the two-limb hash circuit. -/
@[expose] def natDigest (H : Compress) (n : Nat) : Hash256 :=
  digest128 H (UInt64.ofNat n) (UInt64.ofNat (n >>> 64))

theorem digest128_doit (trace : Hash256 → Hash256 → StepObs)
    (safe : ∀ l r, (trace l r).isDoitSafe = true ∧ (trace l r).transcriptCount = 1)
    (lo hi : UInt64) :
    (digest128 trace lo hi).isDoitSafe = true ∧ (digest128 trace lo hi).transcriptCount = 1 :=
  safe _ _

/-- Project the actual payload passed to compression and decode its two limbs.
No injectivity assumption about the hash is involved. -/
theorem digest128_roundTrip (n : Nat) (ok : n < 2^128) :
    let payload := natDigest (fun _ block => block) n
    payload.w0.toNat + 2^64 * payload.w1.toNat = n := by
  change (UInt64.ofNat n).toNat + 2^64 * (UInt64.ofNat (n >>> 64)).toNat = n
  rw [Nat.shiftRight_eq_div_pow]
  have high : n / 2^64 < 2^64 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)).mpr ok
  rw [UInt64.toNat_ofNat_of_lt' high]
  exact Nat.mod_add_div n (2^64)

theorem natDigest_binding (H : Compress) (n k : Nat) (hn : n < 2^128) (hk : k < 2^128)
    (same : natDigest H n = natDigest H k) : n = k ∨ Hash256Collision H := by
  let payload := natDigest (fun _ r => r)
  if eq : payload n = payload k then
    let read := fun p : Hash256 => p.w0.toNat + 2^64 * p.w1.toNat
    exact .inl ((digest128_roundTrip n hn).symm.trans
      ((congrArg read eq).trans (digest128_roundTrip k hk)))
  else
    exact .inr ⟨⟨0x4e4154313238,0,0,0⟩,payload n,⟨0x4e4154313238,0,0,0⟩,payload k,.inr eq,same⟩

structure Account (m : Nat) where
  vault : BonsaiVault
  cash : Fin m → Nat
  collateral : Fin m → Nat
  debt : Fin m → Nat
  lastSlot : Nat
  usedNotional : Nat
  highWater : Nat

section Accounts
variable {m : Nat}

@[expose] def wireAccount (s : Account m) : Bool :=
  decide (m < 2^128 ∧ s.lastSlot < 2^128 ∧ s.usedNotional < 2^128 ∧ s.highWater < 2^128 ∧
    ∀ a, s.cash a < 2^128 ∧ s.collateral a < 2^128 ∧ s.debt a < 2^128)

@[expose] def portfolioRoot (H : Compress) (s : Account m) : Hash256 :=
  let meter := H (H (natDigest H m) (natDigest H s.lastSlot))
    (H (natDigest H s.usedNotional) (natDigest H s.highWater))
  (List.finRange m).foldl (fun acc a =>
    H acc (H (natDigest H (s.cash a))
      (H (natDigest H (s.collateral a)) (natDigest H (s.debt a)))))
    (H ⟨0x504f525446,0,0,0⟩ meter)

@[expose] def refresh (H : Compress) (s : Account m) : Account m :=
  let p := portfolioRoot H s
  let salt := H (H ⟨0x524553414c54, s.vault.vaultId, 0, 0⟩ s.vault.salt)
    (H s.vault.portfolioDigest p)
  {s with vault := {s.vault with portfolioDigest := p, salt := salt}}

@[expose] def accountOk (H : Compress) (s : Account m) : Bool :=
  s.vault.portfolioDigest == portfolioRoot H s

theorem accountOk_refresh (H : Compress) (s : Account m) : accountOk H (refresh H s) = true :=
  beq_iff_eq.mpr rfl

@[expose] def ownerAuthorized (H : Compress) (s : Account m) (signers : List Hash256) : Bool :=
  accountOk H s && s.vault.custody.authorizes signers && decide (s.vault.custody.ownerKey ∈ signers)

@[expose] def settleOpen (now expiry : Nat) := decide (now < expiry)
@[expose] def refundOpen (now expiry : Nat) := decide (expiry ≤ now)

theorem exclusive_cutoff (now expiry : Nat) : settleOpen now expiry = !refundOpen now expiry := by
  rcases Nat.lt_or_ge now expiry with h | h
  · rw [settleOpen, refundOpen, decide_eq_true h, decide_eq_false (Nat.not_le_of_gt h)]
    rfl
  · rw [settleOpen, refundOpen, decide_eq_false (Nat.not_lt_of_ge h), decide_eq_true h]
    rfl

@[expose] def Account.hasDebt (s : Account m) : Bool :=
  (List.finRange m).any fun a => decide (0 < s.debt a)

/-- Only the fixed owner can receive an off-program sweep. The ledger pins
the recovery slot. Expiry never cancels an unpaid claim. -/
@[expose] def recoverAccount (H : Compress) (now recoveryAfterSlot : Nat)
    (s : Account m) (signers : List Hash256) : Option (Account m × (Fin m → Nat)) :=
  if accountOk H s = true ∧ s.hasDebt = false ∧ recoveryAfterSlot ≤ now ∧
      s.vault.custody.valid = true ∧ s.vault.custody.ownerKey ∈ signers ∧
      s.vault.custody.peerOrRecoveryKey ∈ signers then
    some (refresh H {s with cash := fun _ => 0, collateral := fun _ => 0},
      fun a => s.cash a + s.collateral a)
  else none

theorem p13_parties_recover_without_program (H : Compress) (s : Account m)
    (now recoveryAfterSlot : Nat) (valid : s.vault.custody.valid = true)
    (bound : accountOk H s = true) (free : s.hasDebt = false) (due : recoveryAfterSlot ≤ now) :
    let keys := [s.vault.custody.ownerKey, s.vault.custody.peerOrRecoveryKey]
    s.vault.custody.programPda ∉ keys ∧
    recoverAccount H now recoveryAfterSlot s keys =
      some (refresh H {s with cash := fun _ => 0, collateral := fun _ => 0},
        fun a => s.cash a + s.collateral a) := by
  refine ⟨(parties_quorum s.vault valid).1, ?_⟩
  unfold recoverAccount
  exact ite_eq_left ⟨bound,free,due,valid,List.mem_cons_self,
    List.mem_cons_of_mem _ List.mem_cons_self⟩

theorem recovery_blocked (H : Compress) (s : Account m) (now slot : Nat)
    (keys : List Hash256) (blocked : s.hasDebt = true ∨ now < slot) :
    recoverAccount H now slot s keys = none := by
  unfold recoverAccount
  apply ite_eq_right
  intro h
  exact blocked.elim (fun debt => Bool.noConfusion (debt.symm.trans h.2.1))
    (Nat.not_lt_of_ge h.2.2.1)

end Accounts

end Aurora.Protocol.VaultCommit

end
