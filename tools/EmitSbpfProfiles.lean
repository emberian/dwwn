/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
import Aurora.Target.SbpfShell

/-! Generate executables for the signed double-squeeze test.

    lake env lean --run tools/EmitSbpfProfiles.lean build/chain/profiles
    cargo +nightly -Zscript tools/check_sbpf_shell.rs build/chain --profiles build/chain/profiles

Only the statement shape and hash profile are static. The Rust gate supplies
the proof words and independently computes all four expected challenge limbs.
-/

open Aurora.Target.ChainPackage Aurora.Target.ChainPackage.SbpfShell Aurora.Target.SbpfV3

def main (args : List String) : IO Unit := do
  let [out] := args | throw (IO.userError "expected a profile directory")
  let dir : System.FilePath := out
  IO.FS.createDirAll dir
  for (profile, name) in [(Profile.keccak256, "keccak"), (.blake3, "blake3"), (.core, "core")] do
    let some code := compileTwoStratumToSbpf (squeezeExample 11) profile
      | throw (IO.userError s!"cannot compile {name} double squeeze")
    let elf := emitStrictSbpfV3Elf [] code
    IO.FS.writeBinFile (dir / (name ++ ".so")) elf
