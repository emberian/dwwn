/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
import Aurora.Target.ProvisionedPortal

/-!
    lake build Aurora.Target.ProvisionedPortal
    lake env lean --run tools/CheckCancunConstructor.lean out
    uv run tools/check_portal_evm.py --artifacts out --constructors out

Emit real constructor bytes and deployment gas prices. Py-EVM exercises each
through a signed creation transaction, including the boundary-sized programs.
-/

open Aurora.Target.ChainPackage Aurora.Mounts.JauneEvmMount

private def payload (n : Nat) : List UInt8 := (List.range n).map UInt8.ofNat

private def checkFrame (init runtime : List UInt8) (gas : Nat) : IO Unit := do
  let frame := startFrame init [] gas (fun _ => 0) (fun _ => 0)
  let run := fun s => settleCancunCreate (runCancunFuel 12 s)
  let some (bytes, _, 0) := run frame | throw (IO.userError "exact deposit failed")
  unless bytes == runtime do throw (IO.userError "wrong code returned")
  unless (run {frame with gasRem := gas - 1}).isNone do
    throw (IO.userError "insufficient gas accepted")
  let valued := {frame with world := {frame.world with callvalue := 1}}
  let .halted out 1 := runCancunFuel 12 valued | throw (IO.userError "missing value revert")
  unless out.world.reverted && out.world.returnData.isEmpty do
    throw (IO.userError "wrong value revert")

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected an output directory")
  let dir := System.FilePath.mk path
  IO.FS.createDirAll dir
  for n in [0, 1, 31, 32, 33, 255, 256, 257, 471, 24575, 24576] do
    let runtime := payload n
    let some init := emitCancunDeployInitcode runtime
      | throw (IO.userError s!"failed to emit for {n} bytes")
    let gas := deployInitcodeGas n
    if n ≤ 471 then checkFrame init runtime gas
    IO.FS.writeBinFile (dir / s!"create_{n}.bin") ⟨init.toArray⟩
    IO.FS.writeFile (dir / s!"create_{n}.gas") (toString gas)
  let pad := List.replicate (49152 - 24576 - 20) (0x5b : UInt8)
  let some maximal := emitCancunDeployWithPrefix pad (payload 24576)
    | throw (IO.userError "failed at the EIP-3860 limit")
  unless maximal.length == 49152 &&
      (emitCancunDeployWithPrefix (0x5b :: pad) (payload 24576)).isNone &&
      (emitCancunDeployInitcode (payload 24577)).isNone &&
      (emitCancunDeployInitcode [0xef]).isNone &&
      (emitCancunDeployWithPrefix [0x5b] [0xef,0]).isNone do
    throw (IO.userError "incorrect constructor admission checks")
  IO.FS.writeBinFile (dir / "create_49152_init.bin") ⟨maximal.toArray⟩
  let guardCode := nonpayableGuard ++ [0x00]
  let root := BitVec.ofNat 256 (2^255 + 17)
  let admin := BitVec.ofNat 160 (2^159 + 13)
  unless (emitBoundPortalInit root 0 guardCode).isNone &&
      (emitBoundPortalInit 0 admin guardCode).isNone &&
      (emitBoundPortalInit root admin [0]).isNone do
    throw (IO.userError "unguarded or zero-pin deployment accepted")
  let some configured := emitBoundPortalInit root admin guardCode
    | throw (IO.userError "failed to emit high-bit deployment pins")
  IO.FS.writeBinFile (dir / "create_pins.bin") ⟨configured.toArray⟩
  IO.FS.writeFile (dir / "create_pins.gas") (toString (boundPortalGas guardCode.length))
  IO.println "PASS constructor lengths, forbidden prefix, value and code deposit"
