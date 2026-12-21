/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
import Aurora.OS.Blender.GroveWire

/-!
`aurora-grove` reads one request on standard input and prints which blocks
are admitted, which edges are live and where each vertex is placed. The
protocol is described in `Aurora.OS.Blender.GroveWire`.
-/

def main : IO UInt32 := do
  let input ← (← IO.getStdin).readToEnd
  IO.print (Aurora.OS.BlenderGrove.GroveWire.run input)
  return 0
