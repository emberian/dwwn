#!/usr/bin/env python3
# /// script
# requires-python = ">=3.12"
# dependencies = ["py-evm==0.12.1b1", "eth-hash[pycryptodome]"]
# ///
"""Compare the stack scheduler, the mounted VM and Py-EVM on generated VOp programs.

With Aurora.Target.EvmStackSched built, run on a Lean build host

    uv run --python 3.12 tools/check_cancun_programs.py emit | lake env lean --stdin > cases.txt
    uv run --python 3.12 tools/check_cancun_programs.py check < cases.txt

The driver streams raw compiler output and mounted verdicts. Python derives
the expected answers directly from the same seeded source programs.
"""

import argparse
import random
import sys

from check_cancun_evm import P, check_case, pack
from vop_oracle import evaluate


def programs():
    yield 0, [], []
    yield 3, [], []
    yield 1, [("loadInput", 0), ("negWire", 0), ("assertZero", 1)], []
    yield 1, [("loadInput", 0), ("assertZero", 0), ("loadConst", 3 * P), ("assertZero", 1)], []
    large = 2**257 + 121
    yield 0, [("loadConst", large), ("loadConst", large % P),
              ("subWires", 0, 1), ("assertZero", 2)], []
    yield 0, [("loadConst", 1), ("assertZero", 0)], []
    yield 2, [("loadInput", 0), ("loadInput", 1), ("negWire", 0),
              ("addWires", 2, 1), ("assertZero", 3)], [[0, 1], [P - 1, P - 1]]
    for i, j in [(1, 2), (2, 1)]:
        yield 1, [("loadInput", 0), ("negWire", 0), ("loadConst", 0),
                  ("subWires", i, j), ("assertZero", 3)], []

    # Repeated uses must share the operand. Regenerating both subtrees
    # would exceed the code limit even at the smaller depth.
    for op in ("addWires", "mulWires"):
        for depth in (13, 32):
            ops = [("loadInput", 0)] + [(op, i, i) for i in range(depth)]
            want = evaluate(ops, [7], P)[0][-1]
            ops += [("loadConst", want), ("subWires", depth, depth + 1), ("assertZero", depth + 2)]
            yield 1, ops, [[7], [8]]

    # Each input to a level feeds both an addition and a multiplication.
    # No operand pair has equal indices. Expanding the two trees at each
    # use costs exponentially many bytes even with an i == j shortcut.
    for depth in (8, 16, 32, 64, 96):
        ops = [("loadInput", 0), ("loadInput", 1)]
        for k in range(depth):
            i = 2 * k
            ops.extend([("mulWires", i, i + 1), ("addWires", i, i + 1)])
        i = 2 * depth
        ops.append(("addWires", i, i + 1))
        want = evaluate(ops, [7, 11], P)[0][-1]
        ops.extend([("loadInput", 2), ("subWires", i + 2, i + 3), ("assertZero", i + 4)])
        yield 3, ops, [[7, 11, want], [7, 11, (want + 1) % P]]

    # A difference consumed by arithmetic and by a direct equality test.
    yield 2, [("loadInput", 0), ("loadInput", 1), ("subWires", 0, 1),
              ("assertZero", 2), ("addWires", 2, 1), ("subWires", 3, 0),
              ("assertZero", 4)], [[7, 7], [8, 7], [7, 8]]

    # Reachable DUP depths and expressions deeper than DUP16.
    for depth in (12, 13, 14, 15, 16, 17, 32, 50):
        ops = [("loadInput", 0)] + [("addWires", 0, i) for i in range(depth)]
        ops += [("loadInput", 1), ("subWires", depth, depth + 1), ("assertZero", depth + 2)]
        yield 2, ops, [[1, depth + 1], [1, depth], [P - 1, P - depth - 1]]

    # PUSH0 and the least positive value needing each PUSH1..PUSH32.
    for v in [0] + [1 << (8 * i) for i in range(32)]:
        yield 1, [("loadInput", 0), ("loadConst", v), ("subWires", 0, 1),
                  ("assertZero", 2)], [[v], [(v - 1) % P]]
    for n in (4, 16, 17, 24):
        yield n, [("loadInput", n - 1), ("loadInput", 0), ("subWires", 0, 1),
                  ("assertZero", 2)], [[0] * (n - 1) + [1], [0] * (n - 1) + [P]]

    # Generate shared expressions and synthesize one accepting witness per program.
    rng = random.Random(572)
    for _ in range(20):
        n = rng.randrange(1, 6)
        witness = [rng.randrange(P) for _ in range(n)]
        ops = [("loadInput", i) for i in range(n)]
        for _ in range(8):
            a = len(ops) - 1
            b = rng.randrange(len(ops))
            c = rng.choice([0, 1, P - 1, P, 2**256 + 1, rng.randrange(P)])
            ops.append(rng.choice([
                ("mulWires", a, b), ("scaleWire", c, a), ("negWire", a),
                ("addWires", a, b), ("subWires", a, b), ("loadConst", c),
            ]))
        tape, _ = evaluate(ops, witness, P)
        j = len(tape)
        ops += [("loadConst", tape[-1]), ("subWires", j, j - 1), ("assertZero", j + 1)]
        yield n, ops, [witness]


def suite():
    rng = random.Random(573)
    for n, ops, special in programs():
        vectors = special + [[0] * n, [P - 1] * n, [rng.randrange(P) for _ in range(n)],
                             [1] * n, [P] * n, [0] * max(0, n - 1), [0] * (n + 1)]
        yield n, ops, [list(xs) for xs in dict.fromkeys(map(tuple, vectors))], P, None

    # Use the exported Lean stress programs, retaining an independent
    # construction for the Python oracle and the source-size bound.
    fib = [("loadInput", 0), ("loadInput", 1)]
    fib += [("addWires", i, i + 1) for i in range(20)] + [("assertZero", 21)]
    yield 2, fib, [[0, 0], [1, 1], [P, 0]], P, "(fibProg 20)"
    for depth, modulus in ((1024, P), (32, 17)):
        acc = [("loadInput", 0), ("loadInput", 1)]
        acc += [("addWires", i + 1, 0) for i in range(depth)]
        acc += [("loadConst", depth + 1), ("subWires", depth + 1, depth + 2),
                ("assertZero", depth + 3)]
        yield 2, acc, [[1, 1], [1, 2], [1 + modulus, 1]], modulus, f"(accProg {depth})"

    # Exercise reduction of wide constants and the raw range guard, even
    # when all inputs are canonical in the default arithmetic profile.
    for modulus in (2, 17, 65537, 2**61 - 1, 2**255 - 19):
        ops = [("loadInput", 0), ("loadInput", 1), ("mulWires", 0, 1),
               ("scaleWire", 3 * modulus + 1, 2), ("negWire", 3),
               ("loadConst", modulus - 1), ("subWires", 4, 5), ("assertZero", 6)]
        yield 2, ops, [[1, 1], [modulus - 1, modulus - 1], [1, 0], [1, modulus + 1]], modulus, None


DRIVER = """import Aurora.Target.EvmStackSched
open Aurora.Target.JauneEvm Aurora.Core.Syntax
def hexBytes (bs : List UInt8) : String :=
  let digits := "0123456789abcdef".toList
  String.join (bs.map fun b => String.ofList [digits[b.toNat / 16]!, digits[b.toNat % 16]!])
def runCase (i n modulus : Nat) (p : List (VOp Nat)) (inputs : List (List Nat)) : IO Unit := do
  match compileEvmStack n p modulus with
  | none => throw <| IO.userError s!"Program {i} failed to compile"
  | some bs =>
    let words := inputs.map fun xs => xs.flatMap fun x =>
      Aurora.Mounts.JauneEvmMount.wordToBytes32BE (BitVec.ofNat 256 x)
    let partials : List (List UInt8) := [List.replicate (32*n+1) 0] ++
      (if n == 0 then [] else [List.replicate (32*n-1) 0])
    let marks := String.ofList ((words ++ partials).map fun xs =>
      match runMountedEvm bs xs with | none => 'x' | some true => '1' | some false => '0')
    let plan := StackSched.body n p modulus
    let expectedGas := StackSched.successGas plan
    let rejectGas := 19 + StackMount.bodyGas plan.ops +
      Aurora.Mounts.JauneEvmMount.calcMemoryGasCost (StackSched.scratchSize plan.slots) + 22
    IO.println s!"{i} {marks} {expectedGas} {rejectGas} {plan.peakDepth} {hexBytes bs}"
"""


def emit():
    print(DRIVER)
    for i, (n, ops, vectors, modulus, source) in enumerate(suite()):
        syntax = ", ".join("." + " ".join(map(str, op)) for op in ops)
        expr = source or f"[{syntax}]"
        print(f"#eval runCase {i} {n} {modulus} {expr} {vectors}")


def checks(n, ops, vectors, modulus):
    for xs in vectors:
        yield pack(*xs), len(xs) == n and all(x < modulus for x in xs) and evaluate(ops, xs, modulus)[1]
    yield bytes(32 * n + 1), False
    if n:
        yield bytes(32 * n - 1), False


def check():
    count = 0
    cases = list(suite())
    shared = []
    paid = 0
    for i, (line, case) in enumerate(zip(sys.stdin, cases, strict=True)):
        index, marks, expected_gas, reject_gas, peak, runtime = line.split()
        if int(index) != i:
            raise AssertionError(f"Expected program {i}, got {index}")
        code = bytes.fromhex(runtime)
        n, ops, witnesses, modulus, source = case
        if source is not None:
            if len(code) >= 6000 or int(peak) >= 32:
                raise AssertionError(f"{source} exceeds schedule budget at {len(code)} B, depth {peak}")
            print(f"{source} {len(code)} B, peak {peak}, gas {expected_gas}/{reject_gas}")
        if not code.startswith(b"\x34\x15"):
            raise AssertionError(f"Program {i} is payable")
        limit = min(24576, 204 * len(ops) + 37 * n + 94)
        if len(code) > limit:
            raise AssertionError(f"Program {i} size {len(code)} exceeds linear bound {limit}")
        if n == 3 and ops[2:4] == [("mulWires", 0, 1), ("addWires", 0, 1)]:
            shared.append(((len(ops) - 6) // 2, len(code)))
            if not evaluate(ops, witnesses[0], P)[1] or evaluate(ops, witnesses[1], P)[1]:
                raise AssertionError("Shared DAG positive/negative pair lost its expected verdict")
        for j, (mark, (data, expected)) in enumerate(zip(marks, checks(n, ops, witnesses, modulus), strict=True)):
            label = f"program {i}, input {j}"
            if mark != str(int(expected)):
                raise AssertionError(f"{label} expected {expected}, mounted VM returned {mark}")
            used = check_case(code, data, expected, label)
            price = int(expected_gas if expected else reject_gas)
            if used != price:
                raise AssertionError(f"{label} expected {price} gas but consumed {used}")
            if expected:
                check_case(code, data, False, label + " with value", value=1)
                paid += 1
            count += 1
    if [depth for depth, _ in shared] != [8, 16, 32, 64, 96]:
        raise AssertionError("Incomplete shared-expression coverage")
    print(f"{count} differential cases + {paid} value refusals across {len(cases)} programs")
    print(f"Shared DAG depth and encoded bytes {shared}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["emit", "check"])
    if parser.parse_args().action == "emit":
        emit()
    else:
        check()
