#!/usr/bin/env python3
# /// script
# requires-python = ">=3.11"
# dependencies = ["pycryptodome>=3.20"]
# ///
"""Emit an end-to-end WebAuthn test for the Authmesh dispatcher.

Run on a build host after building Aurora.Protocol.Custody.AuthmeshDecision.

    set -o pipefail
    uv run tools/check_authmesh_passkey.py | lake env lean --stdin

An ephemeral software authenticator signs the independently encoded invocation
and each policy-negative assertion. Only the public inputs and signatures are
sent to Lean. The test also consumes the accepted invocation and checks replay.
"""

import base64
import json
import struct
from hashlib import sha256

from Crypto.Hash import SHA256, keccak
from Crypto.PublicKey import ECC
from Crypto.Random import get_random_bytes
from Crypto.Signature import DSS


def challenge(domain: int = 2, nonce: int = 6) -> bytes:
    """Encode the narrowed grant and the call in the selected Authmesh domain."""
    named = struct.pack("<BQ", 2, 71) + (42).to_bytes(50, "little")
    parent = struct.pack("<6QBQ", 2, 7, 15, 0, 100, 10, 1, 71)
    child = struct.pack("<6Q", 2, 7, 2, 4, 96, 9) + named
    frame_challenge = struct.pack("<4Q", 1, 2, 3, 4)
    call = struct.pack("<4Q", 7, 1, 9, nonce)
    message = b"AM\x01" + bytes([domain]) + frame_challenge + parent + child + named + call
    return keccak.new(digest_bits=256, data=message).digest()


def cose_bytes(key: ECC.EccKey) -> bytes:
    """CTAP2 canonical EC2 / ES256 / P-256 public key."""
    x, y = key.pointQ.xy
    return (bytes.fromhex("a5010203262001215820") + int(x).to_bytes(32, "big")
            + bytes.fromhex("225820") + int(y).to_bytes(32, "big"))


def assertion(key: ECC.EccKey, label: str, issued: bytes, *, count=42, flags=5,
              origin="https://example.com", rp="example.com", cross=False,
              extra="") -> str:
    encoded = base64.urlsafe_b64encode(issued).rstrip(b"=").decode("ascii")
    client = json.dumps(dict(type="webauthn.get", challenge=encoded, origin=origin,
                             crossOrigin=cross), separators=(",", ":"))
    client_data = (client[:-1] + extra + "}").encode()
    auth_data = sha256(rp.encode()).digest() + struct.pack(">BI", flags, count)
    digest = SHA256.new(auth_data + sha256(client_data).digest())
    signature = DSS.new(key, "fips-186-3").sign(digest)
    DSS.new(key.public_key(), "fips-186-3").verify(digest, signature)
    return f"""
def {label} : Assertion where
  authData := {list(auth_data)}
  clientDataJSON := {list(client_data)}
  credentialPublicKey := publicKey
  blind := registrationBlind
  sigR := 0x{signature[:32].hex()}
  sigS := 0x{signature[32:].hex()}
"""


DRIVER = """import Aurora.Protocol.Custody.AuthmeshDecision
open Aurora.Protocol.CustodyAndSettlement Aurora.Protocol.CustodyAndSettlement.Passkey

namespace AuthmeshPasskeyTest
set_option exponentiation.threshold 400

def obj : AuthmeshObject := ⟨71, 42⟩
def parent : AuthmeshGrant := ⟨2, 7, .bushel 71, 15, 0, 100, 10⟩
def frame : AuthmeshFrame := ⟨parent, 7, obj, 1, 9, ⟨1, 2, 3, 4⟩, 5⟩
def call : AuthmeshCall :=
  ⟨{parent with scope := .named obj, mask := 2, offset := 4, capacity := 96, expiry := 9}, 6⟩
"""

CHECKS = """
def accept (a : Assertion) := verifyAuthmeshDecision frame call (.passkey st) (.assertion a)

#guard authmeshChallenge frame call == st.challenge
#guard accept valid
#guard accept extensionMember
#guard !accept crossed
#guard !accept wrongOrigin
#guard !accept wrongRp
#guard !accept wrongChallenge
#guard !accept duplicate
#guard !accept stale
#guard !accept missingPresence
#guard !accept missingVerification
#guard !accept {valid with sigR := valid.sigR + 1}
#guard !accept {valid with blind := registrationBlind.map (· ^^^ 1)}
#guard !verifyAuthmeshDecision frame {call with nonce := 7} (.passkey st) (.assertion valid)
#guard !verifyAuthmeshDecision frame {call with child := {call.child with capacity := 95}}
  (.passkey st) (.assertion valid)
#guard (match consumeAuthmesh frame call (.passkey st) (.assertion valid) with
  | some (next, .passkey credential) =>
    next.last == 6 && credential.storedSignCount == 42 &&
    !verifyAuthmeshDecision next call (.passkey credential) (.assertion valid) &&
    !verifyAuthmeshDecision frame call (.passkey credential) (.assertion valid)
  | _ => false)
end AuthmeshPasskeyTest
"""


def main():
    issued = challenge()
    key = ECC.generate(curve="P-256")
    public_key = cose_bytes(key.public_key())
    blind = get_random_bytes(32)
    commitment = sha256(public_key + blind).digest()
    print(DRIVER)
    print(f"""def publicKey : List UInt8 := {list(public_key)}
def registrationBlind : List UInt8 := {list(blind)}
def st : Statement where
  rpId := ascii "example.com"
  challenge := {list(issued)}
  origin := "https://example.com"
  storedSignCount := 41
  requireUV := true
  keyCommitment := #v{list(commitment)}""")
    print(assertion(key, "valid", issued))
    print(assertion(key, "extensionMember", issued, extra=',"other_keys":[1,false]'))
    print(assertion(key, "crossed", issued, cross=True))
    print(assertion(key, "wrongOrigin", issued, origin="https://other.example"))
    print(assertion(key, "wrongRp", issued, rp="other.example"))
    print(assertion(key, "wrongChallenge", bytes(32)))
    print(assertion(key, "duplicate", issued, extra=r',"\u006frigin":"https://other.example"'))
    print(assertion(key, "stale", issued, count=41))
    print(assertion(key, "missingPresence", issued, flags=4))
    print(assertion(key, "missingVerification", issued, flags=1))
    print(CHECKS)


if __name__ == "__main__":
    main()
