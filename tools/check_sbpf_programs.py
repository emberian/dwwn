#!/usr/bin/env python3
"""Emit mounted sBPF tests for register and stack allocation.

Run on a build host after building Aurora.Target.LiveSlotSound

    python3 tools/check_sbpf_programs.py | lake env lean --stdin

Every accepted program is checked against an independently computed Python
claim. Mutating only the claim must give status zero. Wrong-length inputs must
also return zero, even if no operation tries to load the missing word.
"""

from random import Random

from vop_oracle import evaluate


DRIVER = """import Aurora.Target.LiveSlotSound
open Aurora.Target.SbpfV3 Aurora.Core.Syntax
def runCase (id : Nat) (ops : List (VOp UInt64)) (xs : List UInt64) : IO Unit := do
  let some code := compileVProgLiveSlots xs.length ops
    | throw (IO.userError s!"Program {id} failed to compile")
  let run := runMountedSbpf (code.map encodeInsnWord)
  if run xs != some 1 || run (xs.set (xs.length-1) (xs.getLast! ^^^ 1)) != some 0 ||
      run xs.dropLast != some 0 || run (xs ++ [0]) != some 0 then
    throw (IO.userError s!"Verdict, fault or arity mismatch in program {id}")
  if (code.filterMap frameOffset?).isEmpty then
    throw (IO.userError s!"Expected a high-pressure program at index {id}")

def checkWidth (n : Nat) : IO Unit := do
  let ops := (List.range n).map VOp.loadInput ++ (List.range n).map VOp.assertZero
  let some code := compileVProgLiveSlots n ops
    | throw (IO.userError s!"Live width {n} failed to compile")
  let run := runMountedSbpf (code.map encodeInsnWord)
  let xs := List.replicate n 0
  -- Each live value beyond register capacity is spilled and reloaded once.
  if (code.filterMap frameOffset?).length != 2 * (n-3) || run xs != some 1 ||
      !((List.range n).all fun i => run (xs.set i 1) == some 0) then
    throw (IO.userError s!"Incorrect spills or verdict at live width {n}")

#eval [0,1,2,3,4,5,14].forM checkWidth
#eval show IO Unit from do
  if !liveSlotStressCheck then throw (IO.userError "Long accumulator failed")
  let some code := compileVProgLiveSlots 3 []
    | throw (IO.userError "Empty program failed to compile")
  let run := runMountedSbpf (code.map encodeInsnWord)
  if run [0] != some 0 || run [1,2,3,4] != some 0 || run [1,2,3] != some 1 then
    throw (IO.userError "Unused parameters changed the ABI")
"""


def cases():
    rng = Random(216)
    for test in range(40):
        n = 1 + test % 18
        inputs = [rng.getrandbits(64) for _ in range(n)]
        ops = [("loadInput", i) for i in range(n)]
        for _ in range(25):
            i = rng.randrange(len(ops))
            j = rng.randrange(len(ops))
            k = rng.getrandbits(64)
            ops.append(rng.choice([
                ("scaleWire", k, i), ("loadConst", k), ("negWire", i),
                ("subWires", i, j), ("addWires", i, j), ("mulWires", i, j),
            ]))

        # Keep all intermediates live at the cut before this reduction.
        for i in range(len(ops) - 1):
            ops.append(("addWires", len(ops) - 1, i))
        tape, _ = evaluate(ops, inputs, 2**64)
        end = len(ops)
        ops.extend([("loadInput", n), ("subWires", end - 1, end), ("assertZero", end + 1)])
        yield ops, inputs + [tape[-1]]


if __name__ == "__main__":
    print(DRIVER)
    for index, (program, words) in enumerate(cases()):
        source = ", ".join("." + " ".join(map(str, op)) for op in program)
        print(f"#eval runCase {index} [{source}] {words}")
