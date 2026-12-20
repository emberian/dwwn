#!/usr/bin/env python3
# /// script
# requires-python = ">=3.11"
# dependencies = ["pycryptodome>=3.20"]
# ///
"""Verify signed governance settlement, both conditional parents and certified copy fills.

Run `lake env uv run tools/check_decision.py` after building Aurora.Protocol.DreggFi.GovernedSettlement.
The signer uses one synthetic leaf per fixture. Only the Lean implementation
encodes the attested terms, computes payouts and decides admission.
"""
import json
import subprocess

from check_jorts import HEX_DECODER, PROFILES, test_key

HEADER = """import Aurora.Protocol.DreggFi.GovernedSettlement
open Aurora.Prelude Aurora.Exec.KeccakDuplexMerkle Aurora.Protocol.DreggFiSpine
open Aurora.OS Aurora.Core.Judge Aurora.Evolution DecisionExample
""" + HEX_DECODER + """
def H := defaultCompress256
def s : Account 1 := refresh H ⟨⟨0,⟨⟨1,0,0,0⟩,default,⟨2,0,0,0⟩⟩,
  default,default,0,0,0,default⟩,fun _ => 0,fun _ => 0,fun _ => 0,0,0,0⟩
def old := commitBonsaiVault H s.vault
def action : GovernanceAction := ⟨witnessOldBundle.codeDigest,witnessNewBundle.codeDigest,default,0⟩
def es := [epoch 5,epoch 6]
def lock (seed root : ByteArray) : DecisionLock 1 2 :=
  let p := {terms action with oracleRoot := hash256OfBytes root, oracleSeed := hash256OfBytes seed}
  {offer action with policy := p}
def votes (e : DecisionLock 1 2) := voteMessage e.policy old (decisionDigest H e) es
def pending (e : DecisionLock 1 2) : DecisionLock 1 2 := {e with funds := {e.funds with principal := 5}}
def active : DecisionCertificate 2 := ⟨1,some 1,ByteArray.empty⟩
def missing : DecisionCertificate 2 := ⟨1,none,ByteArray.empty⟩
def off : DecisionCertificate 2 := ⟨0,none,ByteArray.empty⟩
def install (p : FutarchyPolicy) (gen : Nat) (v : FutarchyDecisionPermit 2) :=
  RatchetGate witnessOldBundle .kernelOnly 10
    ⟨bundleMeasure canonicalCostWeights witnessOldBundle,5,10,witnessNewBundle.codeDigest⟩
    ⟨witnessNewBundle,some paretoRatchetCert_nontrivial_witness⟩ p 7 gen default v

def copyTerms : CopyMandate 2 0 :=
  ⟨0,1,1,2,4,⟨⟨2,3,false,0,0⟩,3⟩,⟨⟨3,3,true,1,0⟩,3⟩,
    fun i => if i.val = 0 then 1 else 2, fun i => if i.val = 0 then 3 else 6⟩
def copyTick : TwoTickCert := ⟨2,2,3,4⟩
def copyKeys (id : UInt64) : ThreeKeyCustody :=
  ⟨⟨100,0,0,0⟩, ⟨10+id,0,0,0⟩, ⟨20+id,0,0,0⟩⟩
def baseRecord : SharpeStatement 2 :=
  ⟨⟨default,0,1,inceptionRoot H default 0 1 [.bonsai 1]⟩,2,⟨0,10000,0,100⟩,
    fun _ => ⟨fun _ => 1,default,0,default,0,0,0⟩⟩
def wallet (id : UInt64) (g q : Nat) : Account 2 :=
  let mandate := copyTerms.digest H (copyStrategyRoot H baseRecord) 1
  let v : BonsaiVault := ⟨id, copyKeys id, mandate, default, 0, 0, 0, default⟩
  refresh H ⟨v,fun i => if i.val = 0 then g else q,fun _ => 0,fun _ => 0,0,0,0⟩
def masterAt (e : Nat) := wallet 1 0 (if e = 0 then 100 else 110)
def record : SharpeStatement 2 :=
  {baseRecord with frame := fun e =>
    {baseRecord.frame e with chainRoot := commitBonsaiVault H (masterAt e).vault}}
def cert : ZkSharpeCert 2 :=
  ⟨[.bonsai 1], [0,1,2].map (fun e => ⟨e,[.vault (masterAt e) []]⟩),10,[1,0],1⟩
def coverPool : CopyLedger 2 0 :=
  ⟨fun i => if i.val = 0 then wallet 0 3 0 else if i.val = 1 then masterAt 2 else wallet 2 0 6,
    wallet 3 0 0⟩
def copyAuth : VenueAuthority := ⟨default,(copyKeys 0).programPda,default,default,0⟩
def fillDigest :=
  copyMessage H (copyAdapter copyAuth (fun _ => none) coverPool) 2
    (copyStrategyRoot H record) 1 copyTerms copyTick (copyResult H 2 copyTerms coverPool copyTick)
def runCopy (keys : Hash256 → Option CopySigningKey) (sig : Fin 3 → ByteArray) : Bool := Id.run do
  let credit : ShareLedger 2 :=
    ⟨fun _ => PoolAsset.empty, fun _ => none, default, fun _ => 0, fun _ => 0, copyKeys 3⟩
  let initial : SharedLedger 2 3 2 := ⟨beginLaunch coverPool.users,credit,fun _ => none⟩
  let run := settleSharedCopy copyAuth keys 2 ⟨0,1,0,8,2,3,4,6,10,0⟩ coverPool.reserve
  let b : SignedCopyBatch 0 := ⟨copyTick,sig⟩
  let some z := run initial record cert copyTerms b | return false
  if (z.venue.wallets 0).cash 1 != 6 || (z.venue.wallets 1).cash 0 != 1 ||
      (z.venue.wallets 2).cash 0 != 2 then return false
  if (run z record cert copyTerms b).isSome then return false
  if (run initial record cert copyTerms {b with wire := fun _ => ByteArray.empty}).isSome then return false
  let weaker := {record with limits := {record.limits with minSharpeBps := 0}}
  return (run initial weaker cert copyTerms b).isNone

def testPolicy : SharePolicy 2 1 2 2 256 where
  matrix := ⟨fun i j t => Int.ofNat (1 + i.val + 2*j.val + t.val)⟩
  maskBound := 1
  now := 7
  cone := ⟨fun _ => ⟨fun _ => 1, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩⟩
  check := fun _ _ _ => false
  checkSale := fun _ _ _ => false
  rateBook := fun _ => ⟨0,1,1,1,1,0,
    fun i => ⟨⟨0,0,false,UInt64.ofNat i.val,0⟩,0⟩,⟨1,0,0,1⟩,fun _ => 0⟩
  auth := fun _ _ => []

def ledgerTest (e : DecisionLock 1 2) (sig : ByteArray) (passes : Bool) : Bool := Id.run do
  let a : VenueAuthority :=
    ⟨e.policy.ledgerId,s.vault.custody.programPda,e.policy.oracleSeed,e.policy.oracleRoot,0⟩
  let credit : ShareLedger 1 :=
    ⟨fun _ => PoolAsset.empty, fun _ => none, a.ledgerId, fun _ => 0, fun _ => 0, s.vault.custody⟩
  let wallets := fun i : Fin 3 =>
    if i.val = 0 then s else
    let id := UInt64.ofNat i.val
    let custody := {s.vault.custody with ownerKey := ⟨id+3,0,0,0⟩}
    refresh H {s with vault := {s.vault with vaultId := id, custody := custody}}
  let t : LaunchTerms 1 3 := ⟨0,0,0,8,2,3,4,6,10,0⟩
  let initial : SharedLedger 1 3 2 :=
    ⟨beginLaunch wallets, credit, fun i => if i.val = 0 then some (.proposal e 2) else none⟩
  let run := fun state => settleRatchet witnessOldBundle a 7 testPolicy t state 0 1 es sig
    .kernelOnly 10 ⟨bundleMeasure canonicalCostWeights witnessOldBundle,5,10,witnessNewBundle.codeDigest⟩
    ⟨witnessNewBundle,some paretoRatchetCert_nontrivial_witness⟩ e.policy 0 default
  let some (next,installed) := run (0,initial) | return false
  let some (.pending q _) := next.2.live 0 | return false
  if (run next).isSome || next.1 != 1 || q.funds.principal != 5 then return false
  if (next.2.venue.wallets 1).cash 0 != 147 then return false
  return installed.isSome == passes

def voteTest (e : DecisionLock 1 2) (sig : ByteArray) : Bool := Id.run do
  if !ledgerTest e sig true then return false
  let some (q,v) := voteDecision old 7 e es sig | return false
  let some (charged, some _) := clearDecision old 7 e es sig | return false
  if charged.funds.principal != 5 then return false
  if q.funds.principal != 5 || (install e.policy 0 v).isNone then return false
  if (install e.policy 1 v).isSome || (install e.policy 0 {v with signature := ByteArray.empty}).isSome
    then return false
  if (voteDecision default 7 e es sig).isSome || (voteDecision old 7 e es ByteArray.empty).isSome
    then return false
  let changed := {e with policy := {e.policy with ledgerId := ⟨1,0,0,0⟩}}
  if (voteDecision old 7 changed es sig).isSome then return false
  let swapped := {e with claimsVault := 3}
  return (voteDecision old 7 swapped es sig).isNone

def rejectionTest (e : DecisionLock 1 2) (sig : ByteArray) : Bool := Id.run do
  if !ledgerTest e sig false then return false
  let some (q, none) := clearDecision old 7 e es sig | return false
  return q.funds.principal == 5 && (voteDecision old 7 e es sig).isNone &&
    (clearDecision old 7 e es ByteArray.empty).isNone

def resolveTest (e : DecisionLock 1 2) (sig : ByteArray) (c : DecisionCertificate 2)
    (due : Option Nat) : Bool :=
  let cert := {c with signature := sig}
  let check := settleDecision H 11 (pending e) s
  (check cert).map Prod.snd == due &&
  (check {cert with actual := c.actual + 1}).isNone &&
  (check {cert with result := some 2}).isNone &&
  (check {cert with signature := ByteArray.empty}).isNone &&
  (settleDecision H 12 (pending e) s cert).isNone
"""


def lean(body: str) -> str:
    result = subprocess.run(
        ["lean", "--stdin"], input=HEADER + body, capture_output=True, text=True, check=False
    )
    if result.returncode:
        raise RuntimeError(result.stdout + result.stderr)
    return result.stdout


def main():
    params = next(p[1:-1] for p in PROFILES if p[0] == "std128Jorts")
    data = []
    program = []
    for name in ("vote", "rejection", "active", "missing", "off"):
        seed, root, sign = test_key(*params, domain=f"decision-{name}".encode())
        lock = f'(lock (hex "{seed.hex()}") (hex "{root.hex()}"))'
        if name == "rejection":
            lock = f"({{ {lock} with policy := {{ {lock}.policy with hurdle := 2 }} }} : DecisionLock 1 2)"
        expr = f"votes {lock}" if name in ("vote", "rejection") else f"resolutionMessage old 11 (pending {lock}) {name}"
        program.append(f'#eval IO.println (hash256ToBytes ({expr})).data.toList\n')
        data.append((name, lock, sign))
    digests = [bytes(json.loads(line)) for line in lean("".join(program)).splitlines() if line.startswith("[")]
    tests = ["#eval show IO Unit from do"]
    for (name, lock, sign), digest in zip(data, digests, strict=True):
        sig = f'(hex "{sign(digest).hex()}")'
        if name == "vote":
            expr = f"voteTest {lock} {sig}"
        elif name == "rejection":
            expr = f"rejectionTest {lock} {sig}"
        else:
            due = {"active": "(some 5)", "missing": "none", "off": "(some 0)"}[name]
            expr = f"resolveTest {lock} {sig} {name} {due}"
        tests.append(f'  unless {expr} do throw (IO.userError "decision {name} failed")')
        tests.append(f'  IO.println "decision {name} passed"')
    # Independent, single-use owner keys for cover and master, and the follower peer.
    digest = bytes(json.loads(lean("#eval IO.println (hash256ToBytes fillDigest).data.toList").strip()))
    directory = "none"
    wires = "ByteArray.empty"
    for i, identity in enumerate((10, 11, 22)):
        seed, root, sign = test_key(*params, domain=f"copy-{identity}".encode())
        key = f'⟨.std128Jorts, hex "{seed.hex()}", hex "{root.hex()}"⟩'
        directory = f"if id = ⟨{identity},0,0,0⟩ then some {key} else {directory}"
        wires = f'if i.val = {i} then hex "{sign(digest).hex()}" else {wires}'
    tests.append(f'  unless runCopy (fun id => {directory}) (fun i => {wires}) do throw (IO.userError "copy failed")')
    tests.append('  IO.println "certified P12 copy passed"')
    print(lean("\n".join(tests)), end="")


if __name__ == "__main__":
    main()
