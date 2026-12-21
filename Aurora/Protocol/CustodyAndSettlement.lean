module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.Pool5
public import Aurora.Protocol.Custody.JortsAndPir
public import Aurora.Protocol.Custody.AuthmeshDecision
public import Aurora.Protocol.Custody.CutTheHash
public import Aurora.Protocol.Custody.KeygateAndPtlc
public import Aurora.Protocol.Custody.VaultSharesAndSurb
public import Aurora.Protocol.Custody.CredibleDarkCow
public import Aurora.Protocol.Naming.ObliviousDirectoryAndProfiles
public import Aurora.Protocol.Transport.HornetOnionAndPqtlsn
public import Aurora.Protocol.Agency.VeriFssDoramAndCommonsMind

/-!
# Custody and settlement

The executable opening barrier checks distinct parties and blinded affine tags.
The two-phase distribution model makes the binding, authentication and circuit
assumptions explicit. Its conditional result requires positive survival.

Authmesh checks the registered holder, grant attenuation, expiry and replay state.
Its evidence can confirm directory-backed ML-KEM shares, a WebAuthn assertion
or a one-transaction Jorts signature over the same invocation.

The Jorts wire verifier checks all four profiles with a 32-bit counter.
The legacy Standard128 pair-compressor interface uses a 64-bit counter.
The two-slot log checkpoints each consumed leaf before release.
XOR retrieval assumes two non-colluding replicas. The one-mirror profile
uses split cyclotomic coordinates and explicit key-switch phase laws. Header redaction uses
an independent one-time pad. PTLC extraction has a linear worst-case norm bound.

Ledger inputs anchor note roots, spend locks, batch commitments, escrow and
attributed evidence. Clearing commits by order ID and rolls residual quantities.
The single-item auction model bounds shill revenue on finite product priors.
Reply blocks use encrypt-then-MAC with epoch replay state.
-/

public section
namespace Aurora.Protocol

open Aurora.Prelude Transport Transport.Streaming Naming

/-- The provider-specific parser must check the server identity, request,
and account ownership in the authenticated response. The notary committee
attests to the request-bound ciphertext digest before any local opening.
The signed receipt is the digest, not an arbitrary client identifier. -/
@[expose] def attestedAuthority (a : Authority) (H : Compress) (p : Notaries)
    (s : Stream) (vs : Votes) (k : Hash256) (cts : List ByteArray)
    (aead : Hash256 → Nat → ByteArray → Option ByteArray)
    (owns : Provider → String → Handshake → List ByteArray → Bool) : Authority :=
  { a with verifyAttestation := fun provider label receipt =>
      decide (receipt = digest H s) && quorum p receipt vs &&
        (localSse H aead s k cts).any (owns provider label s.hello) }

theorem web_lookup_requires_signed_stream (a : Authority) (H : Compress) (p : Notaries)
    (s : Stream) (vs : Votes) (k : Hash256) (cts : List ByteArray)
    (aead : Hash256 → Nat → ByteArray → Option ByteArray)
    (owns : Provider → String → Handshake → List ByteArray → Bool)
    (provider : Provider) (label : String) (receipt : Hash256)
    (b : PetnameBook) (d : ObliviousDirectory) (query : Hash256 → Option Naming.Opening)
    (answer : Answer)
    (ok : resolve b (attestedAuthority a H p s vs k cts aead owns) receipt
      (.webAttested provider label) d query = some answer) :
    receipt = digest H s ∧ quorum p receipt vs = true ∧
      ∃ body, localSse H aead s k cts = some body ∧ owns provider label s.hello body = true := by
  unfold resolve at ok
  split at ok
  · next h =>
    have admitted := (Bool.and_eq_true_iff.mp h).2
    simp only [Authority.admit, attestedAuthority, Bool.and_eq_true, decide_eq_true_eq] at admitted
    obtain ⟨⟨bound,signed⟩,opened⟩ := admitted
    refine ⟨bound,signed,?_⟩
    cases e : localSse H aead s k cts with
    | none => simp [e] at opened
    | some body => exact ⟨body,rfl,by simpa [e] using opened⟩
  · cases ok

end Aurora.Protocol
end
