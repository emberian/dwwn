/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
import Aurora.Target.AgaveAprofFixture

/-!
Generate a signed-statement proof packet for the vault transaction harness.

    lake build Aurora.Target.AgaveAprofFixture
    lake env lean --run tools/GenerateVaultProof.lean 25 6 1 2 3 4 11 22 33 44 packet.bin

Ten decimal u64 arguments encode the amount, decimals, old root (4) and new
portfolio (4). For the VM gate, a final `--mutations` argument also writes
a changed SealC response to `packet.bin.seal` and a changed authentication
path to `packet.bin.path`, a changed fold to `packet.bin.fold` and an altered
wire claim to `packet.bin.claim`. All carry newly computed, valid checksums.
The output is the LE24 claim followed by the complete APRF.
This fixture uses deterministic public test cells and salt. For an independent
witness, supply an APRF binary witness file after the output path (u64 cell
count, that many cells and four salt words, all little-endian).
-/

open Aurora.Exec Aurora.Exec.WitnessFree Aurora.Exec.FieldsSoA Aurora.Target.ChainPackage

private def readWord (s : String) : IO UInt64 := do
  let some n := s.toNat? | throw (IO.userError "expected an unsigned decimal word")
  unless n < 2^64 do throw (IO.userError "public word exceeds UInt64")
  return n.toUInt64

private def loadWitness (path : String) : IO DynamicWitness := do
  let bytes ← IO.FS.withFile path .read fun f => f.read (8 * (whirPlan.dataRows + 5) + 1).toUSize
  let some (n::rest) := bytesToWordsLEArray bytes
    | throw (IO.userError "expected a binary witness")
  unless n.toNat ≤ whirPlan.dataRows && rest.length == n.toNat + 4 do
    throw (IO.userError "bad witness length")
  let [a,b,c,d] := rest.drop n.toNat | throw (IO.userError "bad witness salt")
  return ⟨rest.take n.toNat, ⟨a,b,c,d⟩⟩

private def fixture : DynamicWitness :=
  ⟨[0x8000000000000011, 3, 5, 7, 11, 0x12345678abcdefff, 17, 19, 23, 29, 31, 37],
   ⟨0x16f3b2e901ac3497, 0xab88e672108d5f40, 0x90fbcade10804355, 0x73a16cff98da9e72⟩⟩

private def writeMutations (words : List UInt64) (claim : GF192Word) (raw : ByteArray)
    (out : String) : IO Unit := do
  let stmt := vaultStatement words claim
  let some p := readPublic stmt raw | throw (IO.userError "generated proof did not parse")
  let badSeal := { p with msg := { p.msg with z := {p.msg.z with w0 := p.msg.z.w0 ^^^ 1} } }
  -- Opening word 97 is the low limb of the first authentication sibling.
  let some limb := p.op[97]? | throw (IO.userError "generated opening has no path")
  let path := { p with op := p.op.set 97 (limb ^^^ 1) }
  let some coeff := p.op[109]? | throw (IO.userError "generated opening has no fold")
  let fold := { p with op := p.op.set 109 (coeff ^^^ 1) }
  let badClaim := { p with msg := { p.msg with claim := {claim with w0 := claim.w0 ^^^ 1} } }
  for (suffix, changed) in [(".seal", badSeal), (".path", path), (".fold", fold),
      (".claim", badClaim)] do
    let bad := encodeAprof (changed.bundle stmt.digest)
    unless bad.size == raw.size && (readPublic stmt bad).isSome && !verifyWitnessFree stmt bad do
      throw (IO.userError s!"{suffix} test failed to isolate an inner equation")
    IO.FS.writeBinFile (out ++ suffix) (vaultProofPacket claim bad)

def main (args : List String) : IO Unit := do
  let mutations := args.getLast? == some "--mutations"
  let args := if mutations then args.dropLast else args
  let out :: opt := args.drop 10
    | throw (IO.userError "expected amount decimals oldRoot[4] newPortfolio[4] output [witness] [--mutations]")
  let wit ← match opt with
    | [] => pure fixture
    | [path] => loadWitness path
    | _ => throw (IO.userError "unexpected trailing arguments")
  let words ← (args.take 10).mapM readWord
  let some (claim, raw) := makeVaultProof words wit.privCells wit.hidingSalt
    | throw (IO.userError "the vault APRF prover rejected the input")
  IO.FS.writeBinFile out (vaultProofPacket claim raw)
  if mutations then writeMutations words claim raw out
