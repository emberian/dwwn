#!/usr/bin/env python3
# /// script
# requires-python = ">=3.11"
# dependencies = ["pycryptodome>=3.20"]
# ///
"""Test all four Jorts profiles at the Authmesh boundary.

    set -o pipefail
    uv run tools/check_authmesh_jorts.py | lake env lean --stdin
"""

from check_authmesh_passkey import challenge
from check_jorts import HEX_DECODER, PROFILES, test_key

DRIVER = """import Aurora.Protocol.Custody.AuthmeshDecision
open Aurora.Protocol.CustodyAndSettlement Aurora.Exec.KeccakDuplexMerkle
set_option exponentiation.threshold 400

""" + HEX_DECODER + """
def checkDecision (p : JortsProfile) (seed root msg sig : ByteArray) (nonce : UInt64)
    (fits : Bool) : IO Unit := do
  let parent : AuthmeshGrant := ⟨2, 7, .bushel 71, 15, 0, 100, 10⟩
  let f : AuthmeshFrame := ⟨parent, 7, ⟨71,42⟩, 1, 9, ⟨1,2,3,4⟩, 0⟩
  let c : AuthmeshCall :=
    ⟨{parent with scope := .named f.target, mask := 2, offset := 4, capacity := 96, expiry := 9}, nonce⟩
  let k := AuthmeshKey.jorts p seed root
  let e := AuthmeshEvidence.signature sig
  let m := authmeshMessage f c 3
  unless m == hash256OfBytes msg && verifyJortsKeccakWire p seed root m sig do
    throw (IO.userError "invalid reference invocation")
  unless verifyAuthmeshDecision f c k e == fits do
    throw (IO.userError "incorrect envelope limit")
  if fits then
    let lookup := fun id : UInt64 => if id == 7 then some (0,k) else none
    let some (next, _) := invokeAuthmesh lookup f c e | throw (IO.userError "commit failed")
    if authmeshTxBytes c sig >= 1232 ||
       (invokeAuthmesh (fun _ => none) f c e).isSome ||
       (invokeAuthmesh (fun _ => some (c.nonce,k)) f c e).isSome ||
       verifyAuthmeshDecision next c k e ||
       verifyAuthmeshDecision f {c with nonce := nonce+1} k e ||
       verifyAuthmeshDecision {f with era := 8} c k e ||
       verifyAuthmeshDecision f c k (.signature (sig.set! p.chainsOff (sig[p.chainsOff]! ^^^ 1))) ||
       verifyAuthmeshDecision f c k (.shares []) then
      throw (IO.userError "accepted replay, alteration or profile substitution")
  IO.println s!"{repr p} ({authmeshTxBytes c sig} bytes) accepted = {fits}"

#eval show IO Unit from do"""


def main():
    print(DRIVER)
    for name, *params, length in PROFILES:
        seed, root, sign = test_key(*params, domain=b"authmesh")
        nonce = 0x2D5 + 1 if params[-1] else 1
        message = challenge(domain=3, nonce=nonce)
        wire = sign(message)
        if len(wire) != length:
            raise ValueError(f"wrong {name} reference size")
        args = " ".join(f'(hex "{field.hex()}")' for field in (seed, root, message, wire))
        print(f"  checkDecision {name} {args} {nonce} {str(245 + 107 + 8 + length < 1232).lower()}")


if __name__ == "__main__":
    main()
