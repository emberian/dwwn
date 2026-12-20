/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
import Aurora.Target.AgaveGf192
import Aurora.Exec.FieldsSoA.GF64AndGF192

/-! Run with `lake env lean --run tools/CheckAgaveGf192.lean`.
Append `--full` to cover the complete Cartesian product of the boundary vectors.
Check the mounted word stream against GF192Word arithmetic, including output
aliases, the exact dynamic cost, and preservation of every non-scratch byte. -/

open Aurora.Target.ChainPackage Aurora.Target.SbpfV3 Aurora.Mounts.SvmMount
open Aurora.Exec.FieldsSoA Aurora.Lift

private def put (buf : ByteArray) (offset : UInt16) (w : GF192Word) : ByteArray :=
  let n := offset.toNat - 61440
  storeLE64 (storeLE64 (storeLE64 buf n w.w0 8) (n+8) w.w1 8) (n+16) w.w2 8

private def check (buf : ByteArray) (code : List SbpfInsn) (cost : Nat)
    (dst : UInt16) (expected : GF192Word) : IO Unit := do
  let regs := fun r : SvmReg => if r = 10 then stackRegionStart + 4096
    else 0xbafed00100000000 + UInt64.ofNat r.val
  let text := (code.map encodeInsnWord).toArray
  let start : SvmV3State := ⟨regs, 0, [], { SvmMemory.empty with stack := buf }, cost, {text}⟩
  let some finish := runSvmSteps cost start
    | throw <| IO.userError "unexpected program termination"
  unless finish.pc.toNat == code.length && finish.cu == 0 do
    throw <| IO.userError s!"bad control flow, pc={finish.pc} cu={finish.cu}"
  for r in [6:11] do
    let i : SvmReg := Fin.ofNat 16 r
    unless finish.regs i == regs i do throw <| IO.userError s!"clobbered r{r}"
  let want := put buf dst expected
  let got := finish.mem.stack
  let scratch := 4096 - 3000
  unless got.extract 0 scratch == want.extract 0 scratch &&
      got.extract (scratch+64) 4096 == want.extract (scratch+64) 4096 do
    let i := dst.toNat - 61440
    throw <| IO.userError s!"bad result {repr expected}, got {loadLE64 got i 8}, {loadLE64 got (i+8) 8}, {loadLE64 got (i+16) 8}"

private def values : List GF192Word :=
  [gf192Zero, gf192One, ⟨0,1,0⟩, ⟨0,0,1⟩,
   ⟨0x8000000000000000, 0x4000000000000000, 0x2000000000000000⟩,
   ⟨0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff⟩,
   ⟨0xed938fa30a1d88bb, 0xdeac010000000001, 0xabcdefffffffffff⟩]

def main (args : List String) : IO Unit := do
  let a : UInt16 := 0 - 256
  let b : UInt16 := 0 - 192
  let mut total := 0
  let xs := if args == ["--full"] then values else values.drop 6
  for x in xs do
    for y in xs do
      let frame := put (put (zeroBytes 4096) a x) b y
      for dst in [a, b, a+8, b-8, 0-24] do
        check frame (gfMulCode dst a b) 4677 dst (gf192MulExec x y)
        check frame (gfSquareCode dst a) 2334 dst (gf192SqExec x)
        total := total + 2
      for dst in [a,b,0-24] do
        check frame (gfAddCode dst a b) 12 dst (gf192AddExec x y)
        total := total + 1
      for n in [0,1,4,5,31,63,64,89] do
        let scalar := UInt64.ofNat (y.w0.toNat % 2^(min n 64))
        check frame (gfScaleCode b a b n) (if n = 0 then 25 else 28 + 36 * min n 64) b
          (gf192ScaleGF64Exec scalar x)
        total := total + 1
  IO.println s!"PASS {total} mounted field kernels"
