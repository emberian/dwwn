/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
import Aurora.OS.Blender.GroveWire

/-!
`aurora-grove` reads one request on standard input and prints which blocks
are admitted, which edges are live and where each vertex is placed.
`aurora-grove keygen` and `aurora-grove sign` make keys and signatures for it.
The protocol is described in `Aurora.OS.Blender.GroveWire`.
-/

open Aurora.OS.BlenderGrove.GroveWire in
def main (args : List String) : IO UInt32 := do
  let answer ← match args with
    | [] => pure run
    | ["keygen"] => pure keygen
    | ["sign"] => pure sign
    | _ =>
      IO.eprintln "usage: aurora-grove [keygen|sign] < request"
      return 2
  let output := answer (← (← IO.getStdin).readToEnd)
  IO.print output
  return if output == refusal then 1 else 0
