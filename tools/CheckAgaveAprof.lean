/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
import Aurora.Target.BonsaiVaultElf

/-!
    lake build Aurora.Target.BonsaiVaultElf Aurora.Target.AgaveAprofFixture
    lake env lean --run tools/GenerateVaultProof.lean 25 6 1 2 3 4 11 22 33 44 packet.bin --mutations
    lake env lean --run tools/CheckAgaveAprof.lean 25 6 1 2 3 4 11 22 33 44 packet.bin

Run the reloaded sBPF verifier from the first proof instruction to either
an error EXIT or the continuation preceding the CPI. Optionally pass the CLI
ELF as a final argument to require byte-for-byte identity. The four
transformed fixtures preserve APRF framing and recompute the checksum. Their failing instruction must be in the expected verifier block.
-/

open Aurora.Target.ChainPackage Aurora.Target.SbpfV3 Aurora.Mounts.SvmMount

private def result (text : Array UInt64) (pub packet : ByteArray) : IO SvmV3State := do
  let image := storeLE64 (zeroBytes (88 + VaultAbi.stateSize)) 80 (UInt64.ofNat VaultAbi.stateSize) 8
  let data := packet.copySlice 24 image (88 + VaultAbi.payload) agaveAprofBytes ++
    pub ++ packet.extract 0 24
  let input : InputRegion := ⟨0,data,data.size,true,0⟩
  let frame := storeLE64 (ByteArray.mk (Array.replicate 4096 0xa5)) 4088 inputRegionStart 8
  let s : SvmV3State :=
    { prog := {text}
      cu := 1400000, pc := UInt64.ofNat (verifierBegin text.size), frames := []
      mem := {SvmMemory.empty with stack := frame, inputs := #[input]}
      regs := fun r => match r.val with
      | 6 => inputRegionStart
      | 7 => 0x40002ffff
      | 8 => inputRegionStart + UInt64.ofNat (88 + VaultAbi.payload)
      | 9 => inputRegionStart + UInt64.ofNat (88 + VaultAbi.stateSize)
      | 10 => stackRegionStart + 4096
      | _ => 0 }
  let some t := AprofFrame.run (verifierEnd text.size) 1400000 s | throw (IO.userError "VM did not halt")
  unless (t.mem.bytes (.input 0)) == data && t.mem.stack.extract 3584 4096 == frame.extract 3584 4096 do
    throw (IO.userError "verifier changed account data or caller stack")
  for i in [6,7,9,10] do
    unless s.regs i == t.regs i do throw (IO.userError s!"clobbered r{i.val}")
  return t

private def readWord (s : String) : IO UInt64 := do
  let some n := s.toNat? | throw (IO.userError "expected an unsigned decimal word")
  unless n < 2^64 do throw (IO.userError "public word exceeds UInt64")
  return n.toUInt64

def main (args : List String) : IO Unit := do
  let path :: files := args.drop 10 | throw (IO.userError "expected ten public words and the packet filename")
  let some built := compileBonsaiVault | throw (IO.userError "vault failed compilation")
  let elf ← match files with
    | [] => pure built
    | [file] => IO.FS.readBinFile file
    | _ => throw (IO.userError "expected at most one ELF")
  unless elf == built do throw (IO.userError "unexpected verifier bytes")
  let some img := loadStrictSbpfV3 elf | throw (IO.userError "not a loadable v3 ELF")
  unless verifierIsolated img.words do throw (IO.userError "uncertified verifier interval")
  let pub := ByteArray.mk ((← (args.take 10).mapM readWord).flatMap wordToBytesLE).toArray
  let text := img.words.toArray
  let claim := verifierBegin text.size + Aprof.parse.length
  let pathCheck := claim + Aprof.transcript.length
  let roundCheck := pathCheck + Aprof.authenticate.length
  let sealCheck := roundCheck + Aprof.round.length
  let foldCheck := sealCheck + Aprof.sealCheck.length
  let cases := [("", 0, verifierEnd text.size, verifierEnd text.size + 1),
    (".claim", 1, claim, claim+Aprof.checkClaim.length),
    (".path", 1, pathCheck, roundCheck), (".seal", 1, sealCheck, foldCheck),
    (".fold", 1, foldCheck, verifierBegin text.size + verifyAgaveAprof.length)]
  for (suffix, status, lo, hi) in cases do
    let packet ← IO.FS.readBinFile (path ++ suffix)
    unless packet.size == 24 + agaveAprofBytes do throw (IO.userError "wrong packet size")
    let t ← result text pub packet
    unless t.regs 0 == status.toUInt64 && lo ≤ t.pc.toNat && t.pc.toNat < hi do
      throw (IO.userError s!"{suffix} unexpected r0={t.regs 0} at pc={t.pc}, expected status {status} in [{lo},{hi})")
    IO.println s!"PASS {path}{suffix}, status={status}, pc={t.pc}, CU={1400000-t.cu}"
