#!/usr/bin/env python3
# /// script
# requires-python = ">=3.11"
# dependencies = ["pycryptodome>=3.20"]
# ///
"""Exercise a swap and off-program recovery using five independent synthetic Jorts leaves.

On a build host, run
    lake build Aurora.Testing.ChameleanGen.DreggFi
    uv run tools/check_dreggfi_wire.py

Lean computes the protocol messages from the current ledger. Python signs
each once. A second Lean invocation submits those wires and verifies both the
ledger effects and rejection on changed inputs. The fixture contains only
public test seeds, roots and signatures.
"""
import argparse
import json
import subprocess

from check_jorts import HEX_DECODER, PROFILES, test_key

ROLES = ("maker", "taker", "oracle", "owner", "peer")
PROFILE = next(params for name, *params in PROFILES if name == "std128Jorts")

PREAMBLE = """import Aurora.Protocol.DreggFiSpine
import Aurora.Protocol.DreggFi.VenueAuthority
import Aurora.Testing.ChameleanGen.DreggFi
open Aurora.Testing.ChameleanGen (emptyTestCredit testVenuePolicy)
open Aurora.Protocol.DreggFiSpine Aurora.Protocol.CustodyAndDreggFi
open Aurora.Prelude Aurora.Exec.KeccakDuplexMerkle
set_option autoImplicit false
""" + HEX_DECODER


def run_lean(command: list[str], source: str) -> list[str]:
    result = subprocess.run(command, input=source, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, check=False)
    if result.returncode:
        raise RuntimeError(result.stdout)
    return result.stdout.splitlines()


def signing_digests(lines: list[str]) -> dict[str, bytes]:
    messages = {}
    for line in lines:
        if line.startswith("sign "):
            _, name, values = line.split(maxsplit=2)
            if name in messages:
                raise ValueError(f"Repeated request for the {name} key")
            messages[name] = bytes(json.loads(values))
    if set(messages) != set(ROLES) or len(set(messages.values())) != 4 or messages["owner"] != messages["peer"]:
        raise ValueError(f"Expected three swap messages and a common recovery message, got {lines!r}")
    return messages


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runner", help="executable reading Lean source on stdin")
    args = parser.parse_args()
    runner = [args.runner] if args.runner else ["lake", "env", "lean", "--stdin"]
    *params, size = PROFILE
    signers = {}
    source = PREAMBLE
    for name in ROLES:
        seed, root, signers[name] = test_key(*params, domain=b"venue/" + name.encode())
        source += f'def {name}Seed := hash256OfBytes (hex "{seed.hex()}")\n'
        source += f'def {name}Root := hash256OfBytes (hex "{root.hex()}")\n'
    source += SETUP
    messages = signing_digests(run_lean(runner, source + REQUESTS))
    for name, sign in signers.items():
        wire = sign(messages[name])
        if len(wire) != size:
            raise ValueError(f"Wrong {name} signature size")
        source += f'def {name}Sig := hex "{wire.hex()}"\n'
    lines = run_lean(runner, source + VERIFY)
    if "DreggFi signed swap passed" not in lines:
        raise RuntimeError(f"Missing success marker in {lines!r}")
    print("\n".join(lines))


SETUP = """
def h : Compress := defaultCompress256
def pda : Hash256 := ⟨8,0,0,0⟩
def leaf0 := mandateLeaf h (0 : Fin 3)
def leaf1 := mandateLeaf h (1 : Fin 3)
def rule : MandateSpec := ⟨h leaf0 leaf1, 100, 0, 0, 30, false⟩
def marks (_ : Fin 3) : Nat := 1
def order (qty : Nat) : MandateQuote 3 :=
  ⟨0,1,qty,qty,[⟨leaf1,true⟩],[⟨leaf0,false⟩]⟩
def wallet (id : UInt64) (owner peer : Hash256) (asset : Fin 3) : Account 3 :=
  let v : BonsaiVault := ⟨id,⟨pda,owner,peer⟩,mandateDigest h rule,default,0,0,0,⟨id,1,2,3⟩⟩
  refresh h ⟨v,fun a => if a = asset then 100 else 0,fun _ => 0,fun _ => 0,0,0,0⟩
def makerId := h makerSeed makerRoot
def takerId := h takerSeed takerRoot
def pair (i : Fin 2) :=
  if i.val = 0 then wallet 1 ⟨10,0,0,0⟩ makerId 0 else wallet 2 takerId ⟨11,0,0,0⟩ 1
def ms := [pda,makerId]
def ts := [pda,takerId]
def emitRequest (key : String) (msg : Hash256) :=
  IO.println s!"sign {key} {(hash256ToBytes msg).data.toList}"
def policy : VenueAuthority := ⟨⟨86,0,0,0⟩,pda,oracleSeed,oracleRoot,15⟩
def terms : LaunchTerms 3 2 := ⟨2,1,1,1,15,20,25,6,100,1⟩
def initial : SharedLedger 3 2 4 :=
  ⟨beginLaunch pair, emptyTestCredit 3 policy.ledgerId ⟨pda,⟨12,0,0,0⟩,⟨13,0,0,0⟩⟩, fun _ => none⟩
def creditPolicy := testVenuePolicy 3 10
def swap (prices : Fin 3 → Nat) (qty : Nat) : VenueOp 3 2 4 2 256 :=
  .swap 10 prices rule 0 1 ms ts (order qty)
def recoverable := wallet 1 (h ownerSeed ownerRoot) (h peerSeed peerRoot) 0
def recoverState := initial.replace 0 recoverable
def recoveryMessage := signedMessage policy 12 15 recoverable.vault
  (h ⟨0x5357454550,policy.recoveryAfterSlot,0,0⟩ recoverable.vault.custody.ownerKey)
def frame := swapDigest (0 : Fin 2) 1 marks rule (order 7)
"""

REQUESTS = """
#eval show IO Unit from do
  emitRequest "maker" (signedMessage policy 9 10 (pair 0).vault frame)
  emitRequest "taker" (signedMessage policy 9 10 (pair 1).vault frame)
  emitRequest "oracle" (oracleMessage policy 9 10 frame)
  emitRequest "owner" recoveryMessage
  emitRequest "peer" recoveryMessage
"""

VERIFY = """
def makerWire : Endorsement := ⟨makerSeed,makerRoot,makerSig⟩
def takerWire : Endorsement := ⟨takerSeed,takerRoot,takerSig⟩

def tx : SignedVenue 3 2 4 2 256 :=
  ⟨9,swap marks 7,fun i => if i.val = 0 then [makerWire] else [takerWire],oracleSig⟩

#eval show IO Unit from do
  let member := checkEndorsements policy 9 10
  unless member (pair 0) frame ms [makerWire] &&
      member (pair 1) frame ts [takerWire] &&
      checkOracle policy 9 10 frame oracleSig do
    throw (IO.userError "A valid wire was rejected")
  let run := settleVenue policy 10 creditPolicy terms
  let prior := ((9 : UInt64),initial)
  let some (after,none) := run prior tx
    | throw (IO.userError "Valid signed swap was rejected")
  let maker := after.2.venue.wallets 0
  let taker := after.2.venue.wallets 1
  unless after.1 == 10 && maker.cash 0 == 93 && maker.cash 1 == 7 &&
      taker.cash 0 == 7 && taker.cash 1 == 93 &&
      maker.vault.salt != (pair 0).vault.salt && taker.vault.salt != (pair 1).vault.salt &&
      accountOk h maker && accountOk h taker do
    throw (IO.userError "Incorrect ledger result")
  let changed := swapDigest (0 : Fin 2) 1 marks rule (order 8)
  let otherMarks := swapDigest (0 : Fin 2) 1 (fun _ => 2) rule (order 7)
  let otherChain := {policy with ledgerId := default}
  let wrongOpening := initial.replace 0 {pair 0 with cash := fun _ => 100}
  let parties : List Endorsement := [⟨ownerSeed,ownerRoot,ownerSig⟩, ⟨peerSeed,peerRoot,peerSig⟩]
  let recover := fun time => settleRecovery policy time terms
  let some (swept,recipient,paid) := recover 15 (12,recoverState) 0 parties
    | throw (IO.userError "Mature off-program recovery failed")
  unless swept.1 == 13 && recipient == recoverable.vault.custody.ownerKey &&
      paid 0 == 100 && (swept.2.venue.wallets 0).cash 0 == 0 do
    throw (IO.userError "Wrong sweep result")
  let lien := recoverState.replace 0 (refresh h {recoverable with debt := fun _ => 1})
  let cases := [
    ("indebted recovery", (recover 15 (12,lien) 0 parties).isSome),
    ("early recovery", (recover 14 (12,recoverState) 0 parties).isSome),
    ("unsigned recovery", (recover 15 (12,recoverState) 0 []).isSome),
    ("single party", (recover 15 (12,recoverState) 0 (parties.take 1)).isSome),
    ("sweep replay", (recover 15 swept 0 parties).isSome),
    ("wrong opening", (run (9,wrongOpening) tx).isSome),
    ("wrong program", (settleVenue {policy with program := default} 10
      creditPolicy terms prior tx).isSome),
    ("same request twice", (run after tx).isSome),
    ("changed nonce", (run after {tx with nonce := after.1}).isSome),
    ("reused nonce on new balances", (run (9,after.2) tx).isSome),
    ("public keys alone", (run prior {tx with proofs := fun _ => []}).isSome),
    ("missing oracle", (run prior {tx with oracle := ByteArray.empty}).isSome),
    ("unregistered oracle", (settleVenue {policy with oracleRoot := makerRoot} 10
      creditPolicy terms prior tx).isSome),
    ("changed quantity", (run prior {tx with op := swap marks 8}).isSome),
    ("changed prices", (run prior {tx with op := swap (fun _ => 2) 7}).isSome),
    ("wrong chain", (settleVenue otherChain 10 creditPolicy terms prior tx).isSome),
    ("old state", member maker frame ms [makerWire]),
    ("nonce", checkEndorsements policy 10 10 (pair 0) frame ms [makerWire]),
    ("slot", checkEndorsements policy 9 11 (pair 0) frame ms [makerWire]),
    ("ledger", checkEndorsements otherChain 9 10 (pair 0) frame ms [makerWire]),
    ("action", member (pair 0) changed ms [makerWire]),
    ("marks", member (pair 1) otherMarks ts [takerWire]),
    ("missing signature", member (pair 0) frame ms []),
    ("wrong signer", member (pair 1) frame ts [makerWire]),
    ("truncated signature", member (pair 1) frame ts [{takerWire with wire := takerSig.extract 0 64}]),
    ("oracle action", checkOracle policy 9 10 changed oracleSig),
    ("oracle marks", checkOracle policy 9 10 otherMarks oracleSig),
    ("oracle root", checkOracle {policy with oracleRoot := takerRoot} 9 10 frame oracleSig),
    ("oracle nonce", checkOracle policy 10 10 frame oracleSig),
    ("oracle ledger", checkOracle otherChain 9 10 frame oracleSig),
    ("oracle wire", checkOracle policy 9 10 frame makerSig)]
  for (name, accepted) in cases do
    if accepted then throw (IO.userError s!"Should reject {name}")
  IO.println s!"Verified five Standard128 wires, rejected {cases.length} mutations"
  IO.println "DreggFi signed swap passed"
"""


if __name__ == "__main__":
    main()
