/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
import Aurora.Target.CancunShell
import Aurora.Target.CancunDeploy

/-! Emit closed programs and separate calldata for signed differential tests.

    lake build Aurora.Target.CancunShell Aurora.Target.CancunDeploy
    lake env lean --run tools/CheckCancunShell.lean out
    uv run tools/check_portal_evm.py --artifacts out --shells out
-/

open Aurora.Target.ChainPackage

private def write (dir : System.FilePath) (name : String) (bs : List UInt8) : IO Unit :=
  IO.FS.writeBinFile (dir / name) ⟨bs.toArray⟩

private def contract (dir : System.FilePath) (name : String) (code : List UInt8) : IO Unit := do
  let some init := emitCancunDeployInitcode code
    | throw (IO.userError s!"{name} constructor rejected")
  if code.isEmpty then throw (IO.userError s!"{name} emitted empty runtime")
  write dir s!"{name}.bin" code
  write dir s!"{name}.init" init

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected an output directory")
  let dir := System.FilePath.mk path
  IO.FS.createDirAll dir
  for (name, code, good, bad) in cancunShellVectors do
    contract dir name code
    write dir s!"{name}.ok" good
    write dir s!"{name}.bad" bad
  for (name, cpu) in [("native", false), ("core", true)] do
    let expected := challengeAnswer cpu
    IO.FS.writeFile (dir / s!"{name}.challenge") (toString expected)
    let program := squeezeExample cpu (expected ^^^ 1)
    let some image := CancunShell.generate cpu program
      | throw (IO.userError s!"{name} wrong-answer control failed to compile")
    contract dir s!"{name}_wrong" image.code
  IO.println "Emitted Cancun shell programs, openings, and wrong-challenge controls"
