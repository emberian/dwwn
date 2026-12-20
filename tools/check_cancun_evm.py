#!/usr/bin/env python3
# /// script
# requires-python = ">=3.12"
# dependencies = ["py-evm==0.12.1b1", "eth-hash[pycryptodome]"]
# ///
"""Check aurora-compile --target evm-cancun in Py-EVM.

    uv run --python 3.12 tools/check_cancun_evm.py out/aurora_verifier_cancun.evm.bin

Pass a .hex file or pipe hex to "-" to test the same raw runtime.
Gas is direct execution only, excluding creation and transaction charges.
"""

import argparse
import hashlib
import random
import sys
from collections import defaultdict
from pathlib import Path

from eth.consensus.context import ConsensusContext
from eth.db.atomic import AtomicDB
from eth.db.chain import ChainDB
from eth.exceptions import InsufficientStack, OutOfGas, Revert
from eth.vm.chain_context import ChainContext
from eth.vm.forks.cancun import CancunVM
from eth.vm.forks.cancun.headers import CancunBlockHeader


P = 2**251 - 9
ACCOUNT = b"\x11" * 20
HEADER = CancunBlockHeader(difficulty=0, block_number=1, gas_limit=30_000_000, timestamp=1)


def pack(*words):
    return b"".join(w.to_bytes(32, "big") for w in words)


def accepts(data):
    if len(data) != 128:
        return False
    a, b, c, d = (int.from_bytes(data[i:i + 32], "big") for i in range(0, 128, 32))
    return max(a, b, c, d) < P and a * b % P == c and (3 * a + 5 * b) % P == d


def corpus():
    rng = random.Random(27)
    pairs = [(7, 11), (0, 0), (P - 1, P - 1), (P - 1, 0)]
    pairs.extend((rng.randrange(P), rng.randrange(P)) for _ in range(250))
    for a, b in pairs:
        c, d = a * b % P, (3 * a + 5 * b) % P
        yield "valid", pack(a, b, c, d)
        yield "wrong-product", pack(a, b, (c + 1) % P, d)
        yield "wrong-affine", pack(a, b, c, (d + 1) % P)
        for index, name in enumerate("abcd"):
            words = [a, b, c, d]
            words[index] += P
            yield f"range-{name}", pack(*words)
    for n in range(257):
        yield "random-bytes", rng.randbytes(n)


def execute(code, data, supplied, value=0):
    db = AtomicDB()
    vm = CancunVM(HEADER, ChainDB(db), ChainContext(1), ConsensusContext(db))
    return vm.execute_bytecode(
        origin=ACCOUNT, gas_price=0, gas=supplied, to=ACCOUNT, sender=ACCOUNT,
        value=value, data=data, code=code,
    )


def check_case(code, data, expected, label, supplied=1_000_000, *, value=0):
    result = execute(code, data, supplied, value)
    if expected:
        matches = result.is_success and result.output == pack(1)
    else:
        matches = result.is_error and isinstance(result.error, Revert) and result.output == b""
    if not matches:
        status = type(result.error).__name__ if result.is_error else "success"
        raise AssertionError(
            f"{label} expected {'word 1' if expected else 'empty REVERT'}, "
            f"got {status} output={result.output.hex()}, calldata={data.hex()}"
        )
    return result.get_gas_used()


def check_operand_depths(code):
    """Probe the same operand requirements as StackMount.checkLayout on Cancun."""
    # Keep the emitted PC-relative exit. Without a verdict its JUMPI underflows.
    suffix = code[-17:]
    empty = execute(suffix, b"", 100_000)
    if not empty.is_error or not isinstance(empty.error, InsufficientStack):
        raise AssertionError("Exit without a condition did not underflow")
    required = {
        0x50: 1, 0x15: 1, 0x35: 1, 0x51: 1,  # POP, ISZERO, CALLDATALOAD, MLOAD
        0x52: 2, 0x14: 2, 0x10: 2, 0x16: 2, 0x18: 2, 0x03: 2,  # MSTORE, EQ, LT, AND, XOR, SUB
        0x08: 3, 0x09: 3,  # ADDMOD, MULMOD
    }
    for i in range(1, 17):
        required[0x7f + i] = i       # DUPi
        required[0x8f + i] = i + 1   # SWAPi
    for op, arity in required.items():
        for depth in sorted({0, arity - 1, arity}):
            # Force a true verdict after the instruction, isolating the operation
            # from the suffix even when it consumes the entire incoming stack.
            body = b"\x5f" * depth + bytes([op, 0x60, 1])
            label = f"opcode {op:#x}, depth {depth}"
            if depth == arity:
                check_case(body + suffix, b"", True, label)
            else:
                result = execute(body + suffix, b"", 100_000)
                if not result.is_error or not isinstance(result.error, InsufficientStack):
                    raise AssertionError(f"{label} expected stack underflow")
    print(f"{len(required)} opcode arity boundaries + missing exit condition matched")


def check_runtime(code):
    if not code.startswith(b"\x34\x15"):
        raise AssertionError("Missing entry CALLVALUE ISZERO")
    gas = defaultdict(list)
    for value in (1, 1 << 255):
        check_case(code, pack(7, 11, 77, 76), False, f"value {value}", value=value)
    for i, (kind, data) in enumerate(corpus()):
        expected = accepts(data)
        if expected != (kind == "valid"):
            raise AssertionError(f"Unexpected oracle result for {kind} #{i}")
        gas[kind].append(check_case(code, data, expected, f"{kind} #{i}"))
    total = sum(map(len, gas.values()))
    if total != 2035 or len(gas["valid"]) != 254:
        raise AssertionError(f"Unexpected corpus size {total}")

    # Missing and extra bytes that would pass both equations after EVM
    # zero-padding or ignoring a suffix. Random bytes rarely isolate this guard.
    for n in (96, 127, 129, 160):
        gas["length-only"].append(check_case(code, bytes(n), False, f"zeroes[{n}]"))

    # Replay at the exact measured cost, including the memory expansion
    # and explicit REVERT paths, then remove a single unit of gas.
    for data in (pack(7, 11, 77, 76), pack(7, 11, 76, 76), b""):
        ok = accepts(data)
        used = check_case(code, data, ok, "meter")
        check_case(code, data, ok, "exact budget", used)
        if not isinstance(execute(code, data, used - 1).error, OutOfGas):
            raise AssertionError(f"Expected OutOfGas with {used - 1} gas")

    print(f"runtime={len(code)} bytes sha256={hashlib.sha256(code).hexdigest()}")
    print(f"{total} corpus cases + 4 length + 2 value probes matched, execution gas per group")
    for kind, costs in gas.items():
        print(f"  {kind:14} {len(costs):3} cases   {min(costs)}..{max(costs)}")
    if len(code) > 140 or max(map(max, gas.values())) >= 260:
        raise AssertionError("Cancun runtime must fit 140 bytes and use <260 gas")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("runtime", type=Path, help="raw .bin, .hex, or '-' for hex on stdin")
    args = parser.parse_args()
    if args.runtime == Path("-"):
        code = bytes.fromhex(sys.stdin.read())
    elif args.runtime.suffix == ".hex":
        code = bytes.fromhex(args.runtime.read_text())
    else:
        code = args.runtime.read_bytes()
    check_runtime(code)
    check_operand_depths(code)


if __name__ == "__main__":
    main()
