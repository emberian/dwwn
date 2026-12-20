/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
import Aurora.Target.AgaveOpening
import Aurora.Target.AgaveCursorSerialization

/-!
Replay the actual signed transaction fixtures produced by check_agave_vault.rs.
Exercise the mounted VM directly on loader bytes, bypassing neither the cursor
nor the account guards. Successful CPI is tested separately by CheckAgaveVault
using the ancestor's CPI handler and SPL program image.

    lake env lean --run tools/CheckAgaveMutations.lean vault.so basic.avt extended.avt
-/

open Aurora.Target.ChainPackage Aurora.Mounts.SvmMount
open Aurora.Target.ChainPackage.AgaveCursor

private abbrev Parser := StateT ByteArray (Except String)

private def takeBytes (n : Nat) : Parser ByteArray := do
  let xs ← get
  if xs.size < n then throw "truncated AVT2 packet"
  set (xs.extract n xs.size)
  return xs.extract 0 n

private def sizeField : Parser Nat := do
  return (loadLE64 (← takeBytes 8) 0 8).toNat

private def account (key flags : ByteArray) : Parser (ByteArray × ByteArray) := do
  let lamports ← takeBytes 8
  let owner ← takeBytes 32
  let executable ← takeBytes 1
  let data ← takeBytes (← sizeField)
  return (flags ++ executable ++ zeroBytes 4 ++ key ++ owner ++ lamports, data)

private structure Case where
  tag : UInt64
  ixAt : Nat
  rows : Rows
  before : ByteArray
  after : ByteArray

private def parse : Parser (List Case) := do
  unless (← takeBytes 4) == "AVT2".toUTF8 do throw "expected AVT2"
  let program ← takeBytes 32
  let n ← sizeField
  unless n == 12 || n == 16 do throw "expected two complete rotations"
  let mut packets := []
  for _ in [:n] do
    let ix ← takeBytes (← sizeField)
    if ix.size < 8 then throw "short instruction"
    unless (← sizeField) == 8 do throw "expected eight accounts"
    let mut pre := []
    let mut post := []
    for _ in [:8] do
      let key ← takeBytes 32
      let writable ← takeBytes 1
      let signer ← takeBytes 1
      pre := (← account key (signer ++ writable)) :: pre
      post := (← account key (signer ++ writable)) :: post
    let rows := pre.reverse
    let y := 8 + (encodeRows rows).size
    let p : Case := ⟨loadLE64 ix 0 8, y, rows, parameters rows ix program,
      parameters post.reverse ix program⟩
    packets := p :: packets
  unless (← get).isEmpty do throw "trailing AVT2 data"
  return packets.reverse

private def entry (text : Array UInt64) (b : ByteArray) : SvmV3State :=
  let regs := fun r : SvmReg =>
    if r = 1 then inputRegionStart else if r = 10 then stackRegionStart + 4096 else 0
  vaultState text 0 1400000 regs b (zeroBytes 4096)

private def run (text : Array UInt64) (b : ByteArray) : IO (UInt64 × ByteArray) := do
  let some ans := runVault 1400000 (entry text b) | throw (IO.userError "fault, timeout or unexpected CPI")
  return ans

private def reject (text : Array UInt64) (b : ByteArray) (want : UInt64) (label : String) :
    IO Unit := do
  let (status, after) ← run text b
  unless status == want && after == b do
    throw (IO.userError s!"{label} expected {want}, got {status}, memory preserved {after == b}")

/-- Exercise the two paid commitment sites in the loaded transaction.
One CU below the exact cost must fail. The accepted result must match both
the protocol's digest and the root in the LiteSVM transaction snapshot. -/
private def checkCommitment (p : Case) (next : Bool) (s : SvmV3State) : IO SvmV3State := do
  let steps := if next then 259 else 257
  let cost := if next then 1078 else 1076
  unless s.cu ≥ cost && s.regs 8 == inputRegionStart + 96 &&
      s.regs 7 == inputRegionStart + UInt64.ofNat p.ixAt do
    throw (IO.userError "commitment ABI mismatch")
  let some t := runSvmSteps steps s | throw (IO.userError "commitment execution fault")
  let v := Bonsai.statement next p.before 96 p.ixAt
  let digest := Aurora.Exec.KeccakDuplexMerkle.hash256ToBytes
    (Aurora.Protocol.DreggFiSpine.commitBonsaiVault Aurora.Prelude.defaultCompress256 v)
  let snapshot := if next then p.after else p.before
  unless t.pc.toNat == s.pc.toNat + (bonsaiCode next).length && t.cu + cost == s.cu &&
      t.regs 0 == 0 && t.mem.stack.extract 3968 4000 == digest &&
      digest == snapshot.extract 336 368 && t.mem.bytes (.input 0) == p.before &&
      t.mem.stack.extract 4000 4096 == s.mem.stack.extract 4000 4096 &&
      (runSvmSteps steps {s with cu := cost - 1}).isNone do
    throw (IO.userError "commitment root, frame or metering mismatch")
  return t

/-- Check entry through acceptance of the entire linked verifier without
skipping the preceding cursor, seven hashes or live-slot comparison. -/
private def proofPhase (text : Array UInt64) (p : Case) : IO Unit := do
  let lo := verifierBegin text.size
  let hi := verifierEnd text.size
  let some atRoot := AprofFrame.run VaultAbi.openingPc 1400000 (entry text p.before)
    | throw (IO.userError "opening preflight failure")
  let afterRoot ← checkCommitment p false atRoot
  let some u := AprofFrame.run lo afterRoot.cu afterRoot
    | throw (IO.userError "pre-verification fault")
  unless u.pc.toNat == lo && u.cu > 0 && (u.mem.bytes (.input 0)) == p.before &&
      u.regs 7 == inputRegionStart + UInt64.ofNat p.ixAt do
    throw (IO.userError "pre-verification register or account mismatch")
  let some t := AprofFrame.run hi u.cu u
    | throw (IO.userError "proof fault")
  unless t.pc.toNat == hi && t.regs 7 == u.regs 7 &&
      t.mem.stack.extract 4032 4096 == u.mem.stack.extract 4032 4096 &&
      (t.mem.bytes (.input 0)) == p.before do
    throw (IO.userError "proof failed to reach the CPI continuation with intact account pointers")
  -- Recover the state pointer from the cursor table immediately after APRF.
  let some atNext := runSvmSteps 2 t | throw (IO.userError "state pointer reload failed")
  let _ ← checkCommitment p true atNext
  IO.println s!"proof accepted at PC {hi}, {1400000 - t.cu} CU from entry, both Bonsai roots matched"

private def check (text : Array UInt64) (path : String) : IO Unit := do
  let raw ← IO.FS.readBinFile path
  let .ok (packets, _) := parse.run raw | throw (IO.userError "unreadable AVT2")
  let mut changes := 0
  let mut writes := 0
  for p in packets do
    let b := p.before
    let y := p.ixAt
    unless y > 32767 do throw (IO.userError "cursor failed to reach the far records")
    let mut start := 8
    for (_,data) in p.rows do
      -- A duplicate is an eight-byte marker. Stop the mapping right there.
      reject text ((b.set! start 0).extract 0 (start+8)) agaveStatusInvalidAccountData "duplicate"
      start := start + stride data.size
      changes := changes + 1
    if p.tag == 2 || p.tag == 3 then
      let (status, after) ← run text b
      unless status == 0 && after == p.after do throw (IO.userError "upload or repin did not match LiteSVM")
      writes := writes + 1
    if p.tag == 0 || p.tag == 3 then
      reject text (b.set! 9 0) agaveStatusMissingSignature "state signature"
      changes := changes + 1
    if p.tag == 1 then
      proofPhase text p
      let stateLen := (loadLE64 b 88 8).toNat
      let auth := 8 + stride stateLen
      reject text (b.set! (auth+1) 0) agaveStatusMissingSignature "owner signature"
      changes := changes + 1
      for (pos, len) in [(48,32),(96+48,96),(96+272,128),(auth+8,32),(y+32,32),(y+96,24)] do
        for i in [pos:pos+len] do
          let bad := b.set! i (b.get! i ^^^ 128)
          reject text bad agaveStatusInvalidAccountData s!"byte {i}"
          changes := changes + 1
      for i in [96+24,96+40] do
        reject text (storeLE64 b i 0xffffffffffffffff 8) agaveStatusInvalidAccountData "counter overflow"
        changes := changes + 1
      -- Corrupt the first byte of the proof after the successful live-slot gate.
      let index := 96 + VaultAbi.payload
      reject text (b.set! index (b.get! index ^^^ 1)) agaveStatusInvalidProof "APRF magic"
      changes := changes + 1
  IO.println s!"{path} passed {changes} atomic refusals and {writes} exact writebacks"

def main (args : List String) : IO Unit := do
  let file :: traces := args | throw (IO.userError "expected ELF and one or more AVT2 captures")
  if traces.isEmpty then throw (IO.userError "missing AVT2 capture")
  let elf ← IO.FS.readBinFile file
  unless compileBonsaiVault == some elf do throw (IO.userError "ELF differs from the compiler output")
  let some img := loadStrictSbpfV3 elf | throw (IO.userError "strict load failed")
  let text := img.words.toArray
  for trace in traces do check text trace
