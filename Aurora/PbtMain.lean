module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Testing.ChameleanGen
public import Aurora.Testing.AurmVectors
public import Aurora.Testing.JudgeBook
public import Aurora.Core.JudgeSpec.ObjectRules
public import Aurora.Surface.CodeHandle

public section

/-- Run one positive, one guaranteed refusal and one arbitrary bit flip
per trial. The latter gets its verdict from the byte verifier. -/
private def aurmVectors (dir : System.FilePath) (seed : UInt64) : IO UInt32 := do
  unless Aurora.Core.Judge.ObjectRules.registrySmoke do
    IO.eprintln "Object-language registry failed its conversion, typing or cut checks"
    return 1
  unless Aurora.Surface.Core.codeHandleSmoke do
    IO.eprintln "Code handles, their word images and the conversion tape over the interning arena disagree"
    return 1
  for (name, ok) in Aurora.Testing.JudgeBook.probes do
    unless ok do
      IO.eprintln s!"Upgrade book: {name}"
      return 1
  match Aurora.Testing.AurmVectors.vectors seed 320 with
  | .error msg =>
    IO.eprintln msg
    return 1
  | .ok rows =>
    IO.FS.createDirAll dir
    let mut manifest := ""
    for (file, bytes, expected) in rows do
      IO.FS.writeBinFile (dir / file) bytes
      let result := if expected then "ACCEPT" else "REJECT"
      let line := s!"{file}\t{result}"
      IO.println line
      manifest := manifest ++ line ++ "\n"
    IO.FS.writeFile (dir / "manifest.tsv") manifest
    return 0

/-- Executable entry point exported to Lake. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["--aurm-vectors", dir, "--seed", s] =>
    let some n := s.toNat? | return 2
    aurmVectors dir n.toUInt64
  | ["--aurm-vectors", dir] => aurmVectors dir 0x517cc1b727220a95
  | "--aurm-vectors" :: _ =>
    IO.eprintln "usage: aurora-pbt --aurm-vectors DIR [--seed N]"
    return 2
  | _ => Aurora.Testing.ChameleanGen.main args

end
