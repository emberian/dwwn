module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
Adapted 2026-12-20 from dregg-winter-workshop (AGPL-3.0-or-later).
-/

public import Aurora.Protocol.Custody.Passkey.Json
public import Aurora.Protocol.Custody.Passkey.Es256
-- Execute the signed assertion regression during elaboration.
meta import Aurora.Protocol.Custody.Passkey.Es256
meta import Aurora.Protocol.Custody.Passkey.Json

/-!
# WebAuthn assertion verification

Adapted from `PanZk.Passkey.Relation` and `PanZk.Passkey.Sha256`. The relying
party supplies the statement. A credential is bound at registration by the
commitment to its canonical COSE_Key and a 32-byte blind.

Client data must satisfy both the limited byte comparison of WebAuthn §5.8.1.2
and the JSON reading of §7.2. An origin or challenge repeated after the prefix
therefore fails, even if the second key uses JSON escapes. The standalone
relation retains PanZk's zero-counter mode. Authmesh additionally enforces
strict advancement for authorizations.
-/

@[expose] public section
namespace Aurora.Protocol.CustodyAndSettlement.Passkey

/-- RFC 4648 Table 2, the URL- and filename-safe alphabet. -/
def b64urlChar (v : Nat) : UInt8 :=
  if v < 26 then UInt8.ofNat (0x41 + v)
  else if v < 52 then UInt8.ofNat (0x61 + v - 26)
  else if v < 62 then UInt8.ofNat (0x30 + v - 52)
  else if v = 62 then 0x2D
  else 0x5F

/-- RFC 4648 §5 without padding: three bytes to four characters, and a final one or two bytes to
two or three. -/
def base64url : List UInt8 → List UInt8
  | a :: b :: c :: r =>
    let n := (a.toNat * 256 + b.toNat) * 256 + c.toNat
    [b64urlChar (n / 262144 % 64), b64urlChar (n / 4096 % 64), b64urlChar (n / 64 % 64),
      b64urlChar (n % 64)] ++ base64url r
  | [a, b] =>
    let n := (a.toNat * 256 + b.toNat) * 4
    [b64urlChar (n / 4096 % 64), b64urlChar (n / 64 % 64), b64urlChar (n % 64)]
  | [a] =>
    let n := a.toNat * 16
    [b64urlChar (n / 64 % 64), b64urlChar (n % 64)]
  | [] => []

/-- The UTF-8 encoding of a scalar value (RFC 3629 §3). -/
def utf8Encode (c : Nat) : List UInt8 :=
  if c < 0x80 then [UInt8.ofNat c]
  else if c < 0x800 then [UInt8.ofNat (0xC0 + c / 64), UInt8.ofNat (0x80 + c % 64)]
  else if c < 0x10000 then
    [UInt8.ofNat (0xE0 + c / 4096), UInt8.ofNat (0x80 + c / 64 % 64), UInt8.ofNat (0x80 + c % 64)]
  else
    [UInt8.ofNat (0xF0 + c / 262144), UInt8.ofNat (0x80 + c / 4096 % 64),
      UInt8.ofNat (0x80 + c / 64 % 64), UInt8.ofNat (0x80 + c % 64)]

def hexLower (v : Nat) : UInt8 := if v < 10 then UInt8.ofNat (0x30 + v) else UInt8.ofNat (0x61 + v - 10)

/-- One code point of `CCDToString`, §5.8.1.1. -/
def ccdChar (c : Nat) : List UInt8 :=
  if c = 0x22 then [0x5C, 0x22]
  else if c = 0x5C then [0x5C, 0x5C]
  else if c = 0x20 ∨ c = 0x21 ∨ (0x23 ≤ c ∧ c ≤ 0x5B) ∨ (0x5D ≤ c ∧ c ≤ 0x10FFFF) then utf8Encode c
  else [0x5C, 0x75, hexLower (c / 4096 % 16), hexLower (c / 256 % 16), hexLower (c / 16 % 16),
    hexLower (c % 16)]

/-- `CCDToString` of §5.8.1.1, on a string given as its code points. -/
def ccdToString (s : List Nat) : List UInt8 := [0x22] ++ s.flatMap ccdChar ++ [0x22]

def ascii (s : String) : List UInt8 := s.toUTF8.toList

/-- The code points of an ASCII byte string. -/
def codePoints (bs : List UInt8) : List Nat := bs.map UInt8.toNat

/-- The byte string `expected` of §5.8.1.2 for type `"webauthn.get"`, the given challenge and
origin, and no `topOrigin` (steps 2–10 and 12). -/
def limitedExpected (challenge : List UInt8) (origin : List Nat) : List UInt8 :=
  ascii "{\"type\":" ++ ccdToString (Json.key "webauthn.get") ++
  ascii ",\"challenge\":" ++ ccdToString (codePoints (base64url challenge)) ++
  ascii ",\"origin\":" ++ ccdToString origin ++
  ascii ",\"crossOrigin\":" ++ ascii "false"

/-- §5.8.1.2, steps 13–15: `expected` is a prefix and is followed by `}` or `,`. -/
def limitedVerify (cdj challenge : List UInt8) (origin : List Nat) : Bool :=
  let e := limitedExpected challenge origin
  cdj.take e.length == e && (cdj[e.length]? == some 0x7D || cdj[e.length]? == some 0x2C)

/-- The client data checks of §7.2, read both ways (see the module header). -/
def clientDataOk (cdj challenge : List UInt8) (origin : List Nat) : Bool :=
  limitedVerify cdj challenge origin &&
  match Json.parse cdj with
  | some (.obj ms) =>
    Json.uniqueStr ms (Json.key "type") (Json.key "webauthn.get") &&
    Json.uniqueStr ms (Json.key "challenge") (codePoints (base64url challenge)) &&
    Json.uniqueStr ms (Json.key "origin") (origin.flatMap Json.utf16) &&
    Json.uniqueBool ms (Json.key "crossOrigin") false &&
    Json.absent ms (Json.key "topOrigin")
  | _ => false

/-! ## Authenticator data (§6.1) -/

def rpIdHash (ad : List UInt8) : List UInt8 := ad.take 32

def flags (ad : List UInt8) : UInt8 := ad.getD 32 0

/-- The signature counter, a 32-bit big-endian number. -/
def signCount (ad : List UInt8) : Nat := beNat ((ad.drop 33).take 4)

/-- Persisting the four signed bytes in the credential's UInt32 never wraps. -/
theorem signCount_toUInt32 (ad : List UInt8) :
    (UInt32.ofNat (signCount ad)).toNat = signCount ad := by
  apply UInt32.toNat_ofNat_of_lt'
  change beNat ((ad.drop 33).take 4) < 256 ^ 4
  exact Nat.lt_of_lt_of_le (beNat_bound _) (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))

def flagUP : UInt8 := 0x01
def flagUV : UInt8 := 0x04
def flagBE : UInt8 := 0x08
def flagBS : UInt8 := 0x10
def flagAT : UInt8 := 0x40
def flagED : UInt8 := 0x80

def hasFlag (ad : List UInt8) (f : UInt8) : Bool := flags ad &&& f != 0

/-- §6.1: AT says attested credential data follows the counter, ED that extensions do. An
assertion's authenticator data carries no attested credential data, and has extensions exactly
when it is longer than the 37 bytes of `rpIdHash ‖ flags ‖ signCount`. -/
def authDataShapeOk (ad : List UInt8) : Bool :=
  !hasFlag ad flagAT && (hasFlag ad flagED == decide (37 < ad.length))

/-- §7.2 on the signature counter, with the strict policy. -/
def counterOk (count stored : Nat) : Bool := (count == 0 && stored == 0) || stored < count

/-! ## The relation -/

structure Statement where
  rpId : List UInt8
  /-- The challenge bytes the RP issued. -/
  challenge : List UInt8
  /-- Origin pinned at the relying party. -/
  origin : String
  /-- The counter stored for the credential: a 32-bit number, as the authenticator's (§6.1). -/
  storedSignCount : UInt32
  requireUV : Bool
  /-- `SHA-256(credentialPublicKey ‖ blind)`, stored by the RP at registration. -/
  keyCommitment : Vector UInt8 32

structure Assertion where
  authData : List UInt8
  clientDataJSON : List UInt8
  /-- The COSE_Key bytes of the credential public key. -/
  credentialPublicKey : List UInt8
  blind : List UInt8
  /-- The signature `(r, s)`; its DER encoding is not part of the relation. -/
  sigR : Nat
  sigS : Nat

/-- The code points of the expected origin. -/
def Statement.originCps (st : Statement) : List Nat := st.origin.toList.map Char.toNat

/-- The message the authenticator signs, §6.3.3: `authData ‖ SHA-256(clientDataJSON)`. -/
def signedMessage (a : Assertion) : List UInt8 := a.authData ++ sha256 a.clientDataJSON

/-- FIPS 180-4 hashes messages below `2^64` bits: `sha256` writes the bit count in 64 bits, so it
is SHA-256 only on messages below `2^61` bytes. The relation hashes the RP ID, the
clientDataJSON, the signed message and the committed key with its blinding bytes, and requires
all four below that. -/
def hashLengthsOk (st : Statement) (a : Assertion) : Bool :=
  decide (st.rpId.length < 2 ^ 61) && decide (a.clientDataJSON.length < 2 ^ 61) &&
  decide (a.authData.length + 32 < 2 ^ 61) && decide ((a.credentialPublicKey ++ a.blind).length < 2 ^ 61)

theorem hashLengthsOk_iff (st : Statement) (a : Assertion) :
    hashLengthsOk st a = true ↔ st.rpId.length < 2 ^ 61 ∧ a.clientDataJSON.length < 2 ^ 61 ∧
      (signedMessage a).length < 2 ^ 61 ∧ (a.credentialPublicKey ++ a.blind).length < 2 ^ 61 := by
  simp only [hashLengthsOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc,
    signedMessage, List.length_append, sha256_length]

/-- The signed counter does not include any extension bytes after the four octets. -/
theorem signCount_wire (rp : List UInt8) (f a b c d : UInt8) (extensions : List UInt8)
    (h : rp.length = 32) :
    signCount ((rp ++ [f]) ++ (a :: b :: c :: d :: extensions)) =
      ((a.toNat * 256 + b.toNat) * 256 + c.toNat) * 256 + d.toNat := by
  have len : (rp ++ [f]).length = 33 := by rw [List.length_append, h]; rfl
  rw [signCount, ← len, List.drop_append_length]
  change beNat [a,b,c,d] = _
  simp only [beNat, List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add]

/-- An assertion verifies for a statement. -/
def verifies (st : Statement) (a : Assertion) : Bool :=
  decide (37 ≤ a.authData.length) &&
  authDataShapeOk a.authData &&
  hashLengthsOk st a &&
  clientDataOk a.clientDataJSON st.challenge st.originCps &&
  rpIdHash a.authData == sha256 st.rpId &&
  hasFlag a.authData flagUP &&
  (!st.requireUV || hasFlag a.authData flagUV) &&
  (!hasFlag a.authData flagBS || hasFlag a.authData flagBE) &&
  counterOk (signCount a.authData) st.storedSignCount.toNat &&
  a.blind.length == 32 &&
  sha256 (a.credentialPublicKey ++ a.blind) == st.keyCommitment.toList &&
  match es256Key a.credentialPublicKey with
  | some q => ecdsaP256Verify q (beNat (sha256 (signedMessage a))) a.sigR a.sigS
  | none => false

/-- A checked assertion, including the exact signature input and the stored commitment. -/
structure Verified (st : Statement) (a : Assertion) : Prop where
  authSize : 37 ≤ a.authData.length
  authShape : authDataShapeOk a.authData = true
  hashSizes : hashLengthsOk st a = true
  client : clientDataOk a.clientDataJSON st.challenge st.originCps = true
  rp : rpIdHash a.authData = sha256 st.rpId
  present : hasFlag a.authData flagUP = true
  uv : (!st.requireUV || hasFlag a.authData flagUV) = true
  backup : (!hasFlag a.authData flagBS || hasFlag a.authData flagBE) = true
  counter : counterOk (signCount a.authData) st.storedSignCount.toNat = true
  blind : a.blind.length = 32
  commitment : sha256 (a.credentialPublicKey ++ a.blind) = st.keyCommitment.toList
  signature : ∃ q, es256Key a.credentialPublicKey = some q ∧
    ecdsaP256Verify q (beNat (sha256 (signedMessage a))) a.sigR a.sigS = true

theorem verifies_iff (st : Statement) (a : Assertion) :
    verifies st a = true ↔ Verified st a := by
  simp only [verifies, Bool.and_eq_true, and_assoc, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨size, shape, lengths, client, rp, up, uv, backup, count, blind, key, sig⟩
    refine ⟨size, shape, lengths, client, rp, up, uv, backup, count, blind, key, ?_⟩
    split at sig
    · next q eq => exact ⟨q, eq, sig⟩
    · cases sig
  · rintro ⟨size, shape, lengths, client, rp, up, uv, backup, count, blind, key, q, eq, sig⟩
    refine ⟨size, shape, lengths, client, rp, up, uv, backup, count, blind, key, ?_⟩
    rw [eq]
    exact sig

theorem verifies_sound (st : Statement) (a : Assertion) (ok : verifies st a = true) :
    Verified st a := (verifies_iff st a).mp ok

/-- The signature verifies under exactly the coordinates in the committed COSE bytes. -/
theorem verifies_coordinates (st : Statement) (a : Assertion) (ok : verifies st a = true) :
    ∃ x y : List UInt8, x.length = 32 ∧ y.length = 32 ∧ a.credentialPublicKey = es256Template x y ∧
      sha256 (es256Template x y ++ a.blind) = st.keyCommitment.toList ∧
      ecdsaP256Verify (beNat x, beNat y) (beNat (sha256 (signedMessage a))) a.sigR a.sigS = true := by
  have facts := verifies_sound st a ok
  obtain ⟨⟨qx,qy⟩, key, sig⟩ := facts.signature
  obtain ⟨x, y, hx, hy, eq, rfl, rfl⟩ := (es256Key_iff _ _ _).mp key
  exact ⟨x, y, hx, hy, eq, by rw [← eq]; exact facts.commitment, sig⟩

/-- Accepted scalars are strictly positive and canonical modulo the P-256 order. -/
theorem verifies_scalar_bounds (st : Statement) (a : Assertion) (ok : verifies st a = true) :
    1 ≤ a.sigR ∧ a.sigR < p256.n ∧ 1 ≤ a.sigS ∧ a.sigS < p256.n := by
  obtain ⟨q, _, sig⟩ := (verifies_sound st a ok).signature
  obtain ⟨_, _, _, loR, hiR, loS, hiS, _⟩ :=
    (p256.ecdsaVerify_iff 256 q _ _ _).mp sig
  exact ⟨loR, hiR, loS, hiS⟩

/-- All five facts come from a single, duplicate-preserving parse. -/
theorem clientData_fields (cdj challenge : List UInt8) (origin : List Nat)
    (ok : clientDataOk cdj challenge origin = true) :
    ∃ ms, Json.parse cdj = some (.obj ms) ∧
      Json.named ms (Json.key "type") = [.str (Json.key "webauthn.get")] ∧
      Json.named ms (Json.key "challenge") = [.str (codePoints (base64url challenge))] ∧
      Json.named ms (Json.key "origin") = [.str (origin.flatMap Json.utf16)] ∧
      Json.named ms (Json.key "crossOrigin") = [.bool false] ∧
      Json.named ms (Json.key "topOrigin") = [] := by
  unfold clientDataOk at ok
  obtain ⟨_, fields⟩ := Bool.and_eq_true_iff.mp ok
  split at fields
  · next ms h =>
    refine ⟨ms, h, ?_⟩
    simp only [Bool.and_eq_true, and_assoc, Json.uniqueStr_iff, Json.uniqueBool_iff,
      Json.absent, List.isEmpty_iff] at fields
    exact fields
  · cases fields

/-- The signed client data carries a unique origin and challenge under the JSON reading. -/
theorem verifies_client_binding (st : Statement) (a : Assertion) (ok : verifies st a = true) :
    ∃ ms, Json.parse a.clientDataJSON = some (.obj ms) ∧
      Json.named ms (Json.key "origin") =
        [.str ((st.origin.toList.map Char.toNat).flatMap Json.utf16)] ∧
      Json.named ms (Json.key "challenge") = [.str (codePoints (base64url st.challenge))] := by
  obtain ⟨ms, parse, _, challenge, origin, _⟩ :=
    clientData_fields _ _ _ (verifies_sound st a ok).client
  exact ⟨ms, parse, origin, challenge⟩

theorem origin_replay_rejected (st other : Statement) (a : Assertion)
    (ok : verifies st a = true)
    (different : st.originCps.flatMap Json.utf16 ≠ other.originCps.flatMap Json.utf16) :
    verifies other a = false := by
  cases h : verifies other a with
  | false => rfl
  | true =>
    obtain ⟨ms, parse, first, _⟩ := verifies_client_binding st a ok
    obtain ⟨ms', parse', second, _⟩ := verifies_client_binding other a h
    rw [parse] at parse'
    cases parse'
    rw [first] at second
    exact absurd (Json.Value.str.inj (List.cons.inj second).1) different

theorem cross_origin_rejected (st : Statement) (a : Assertion) (ms : List (List Nat × Json.Value))
    (parse : Json.parse a.clientDataJSON = some (.obj ms))
    (cross : Json.uniqueBool ms (Json.key "crossOrigin") true = true) :
    verifies st a = false := by
  cases h : verifies st a with
  | false => rfl
  | true =>
    obtain ⟨_, parse', _, _, _, same, _⟩ := clientData_fields _ _ _ (verifies_sound st a h).client
    rw [parse] at parse'
    cases parse'
    rw [Json.uniqueBool_iff, same] at cross
    cases cross

end Aurora.Protocol.CustodyAndSettlement.Passkey
end

/-! The software authenticator vector from `PanZk.Passkey.Vectors.valid_a`.
These executable checks exercise the signature, hash, parser and RP checks together. -/

namespace Aurora.Protocol.CustodyAndSettlement.Passkey

private def expected : Statement where
  rpId := ascii "example.com"
  challenge := beBytes 32 0x16c2dec9c888ca7641a56f64fc114f4571cce75c207dd22adf252735c6a6c918
  origin := "https://example.com"
  storedSignCount := 41
  requireUV := true
  keyCommitment := #v[0x23, 0xd2, 0x43, 0xbf, 0xd3, 0xcd, 0xb1, 0x52,
                      0x03, 0x0f, 0xcf, 0xd9, 0xd8, 0x80, 0x6e, 0x5d,
                      0x05, 0x83, 0x98, 0xa2, 0xe4, 0x82, 0x16, 0xda,
                      0xb3, 0xf3, 0x28, 0xe5, 0x76, 0xea, 0x30, 0x32]

private def assertion : Assertion where
  authData := beBytes 32 0xa379a6f6eeafb9a55e378c118034e2751e682fab9f2d30ab13d2125586ce1947 ++
    [0x1d, 0, 0, 0, 42]
  clientDataJSON := ascii ("{\"type\":\"webauthn.get\",\"challenge\":\"" ++
    "FsLeyciIynZBpW9k_BFPRXHM51wgfdIq3yUnNcamyRg\",\"origin\":\"https://example.com\"," ++
    "\"crossOrigin\":false}")
  credentialPublicKey := es256Template
    (beBytes 32 0xf8f13697e42392a80e21b1274431239a49cd28b64f4489337edd8523336043b9)
    (beBytes 32 0x8e94927250ae2178cfe0a1bbe946c4ed8c5f7675233fd18a65efbe81558cea38)
  blind := beBytes 32 0x9757304a0e8eada8606a093f2c43b0e825f520de83948ca88c1a84a8e4789bd9
  sigR := 0x5f9e851a09056469aa8f5f4cc59ca0aac2affa75caf0f422d1a1b41eba68b9a7
  sigS := 0x60fdda753356b6f530fb434968a38c70d260bbe43d38d86d90ea18af595f07ec

private def duplicateOrigin := assertion.clientDataJSON.dropLast ++
  ascii ",\"\\u006frigin\":\"https://other.example\"}"

#guard limitedVerify duplicateOrigin expected.challenge expected.originCps
#guard !clientDataOk duplicateOrigin expected.challenge expected.originCps
#guard verifies expected assertion
#guard !verifies { expected with origin := "https://other.example" } assertion
#guard !verifies { expected with rpId := ascii "other.example" } assertion
#guard !verifies { expected with challenge := [] } assertion
#guard !verifies { expected with storedSignCount := 42 } assertion
#guard !verifies expected { assertion with sigS := assertion.sigS + 1 }

end Aurora.Protocol.CustodyAndSettlement.Passkey
