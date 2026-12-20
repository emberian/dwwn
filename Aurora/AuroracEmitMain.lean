/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
import Aurora.MicroKernel.AuroracMicro

open Aurora.MicroKernel.AuroracMicro

def main (args : List String) : IO UInt32 := do
  let [path] := args | do
    IO.eprintln "Usage: aurorac-emit-golden <out-dir>"
    return 2
  let dir : System.FilePath := path
  IO.FS.createDirAll dir
  let mut manifest := ""
  for (file, bytes, expected) in goldenVectors do
    let verdict := verifyAurmBundle bytes
    if verdict != expected then
      throw (IO.userError s!"Unexpected verifier result for {file}")
    IO.FS.writeBinFile (dir / file) bytes
    let result := if verdict then "ACCEPT" else "REJECT"
    let line := s!"{file}\t{result}"
    IO.println line
    manifest := manifest ++ line ++ "\n"
  IO.FS.writeFile (dir / "manifest.tsv") manifest
  return 0
