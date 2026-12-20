#!/usr/bin/env python3
# /// script
# requires-python = ">=3.12"
# dependencies = ["py-evm==0.12.1b1", "eth-hash[pycryptodome]"]
# ///
"""Independent Cancun replay of aurora-compile --stmt outputs.

Use the 'emit' action on the compiler host, then 'check' on a Py-EVM host.
Each opening or transcript family runs against a single compiled image.
"""

import argparse
import json
import subprocess
from pathlib import Path

from eth_hash.auto import keccak
from check_cancun_evm import P, check_case, pack

FIXTURES = Path(__file__).parent / "fixtures"
RUNTIME = "aurora_verifier_cancun.evm.bin"


def le(*words):
    return b"".join(i.to_bytes(8, "little") for i in words)


def packet(public, proof):
    return le(len(public), len(proof)) + le(*public) + le(*proof)


def limbs(raw):
    return [int.from_bytes(raw[i:i+8], "little") for i in range(0, len(raw), 8)]


def squeeze(words, cursor):
    # Small frame counts occupy one limb, zero occupies no limbs.
    def nat(x):
        return [1, x] if x else [0]
    data = b"AURFS001" + le(*nat(cursor), *nat(len(words)), *words)
    return keccak(data)


def programs():
    for name in ("bound", "guarded", "word"):
        yield name, json.loads((FIXTURES / f"compile-{name}.json").read_text())
    yield "mod17", {"arity": 2, "modulusP": 17, "ops": [
        ["loadInput", 0], ["loadInput", 1], ["mulWires", 0, 0],
        ["subWires", 2, 1], ["assertZero", 3]]}
    # Independently assemble a four-word public claim as a p251 residue.
    # Both challenge values contribute through all 256 bits.
    ops = [["loadInput", i] for i in range(6)] + [["addWires", 0, 1]]
    acc, nxt = 5, 7
    for lane in (4, 3, 2):
        ops.extend([["scaleWire", 2**32, acc], ["scaleWire", 2**32, nxt],
                    ["addWires", nxt + 1, lane]])
        acc, nxt = nxt + 2, nxt + 3
    ops.extend([["subWires", 6, acc], ["assertZero", nxt]])
    yield "wide", {"arity": 6, "pubWords": 4, "proofWords": 17,
                   "shell": [["absorbProofSlice", 0, 17], ["squeezeChallenge256", 23],
                             ["squeezeChallenge256", 24], ["absorbPublicSlice", 0, 4]],
                   "sources": [["squeezedChallenge", 0], ["squeezedChallenge", 1]] +
                              [["authenticatedCalldata", i] for i in range(4)],
                   "ops": ops}


def emit(directory, compiler):
    directory.mkdir(parents=True, exist_ok=True)
    for name, program in programs():
        source = directory / f"{name}.json"
        source.write_text(json.dumps(program))
        subprocess.run([compiler, "--stmt", source, "--target", "evm-cancun",
                        "--out-dir", directory / name], check=True)


def examples(name):
    if name == "bound":
        sib = [85, 102, 119, 136]
        for leaf in ([7, 11, 77, 76], [8, 11, 88, 79], [1, 2, 2, 13]):
            root = limbs(keccak(le(*leaf, *sib) + b"\x01"))
            good = packet(root, leaf + sib)
            yield good, True
            yield good[:-1], False
            yield good + b"\0", False
            yield le(5, 7) + good[16:], False
            for other in ([1, 2, 2, 13], [7, 11, 77, 76], [7, 11, 76, 76]):
                yield packet(root, other + sib), leaf == other
            for i in range(8):
                changed = (leaf + sib).copy()
                changed[i] ^= 1
                yield packet(root, changed), False
        wrong = [7, 11, 76, 76] + sib
        yield packet(limbs(keccak(le(*wrong) + b"\x01")), wrong), False
    elif name == "wide":
        for seed in (0, 7, 197):
            ws = list(range(seed, seed + 17))
            first = squeeze(ws + [23], 0)
            second = squeeze(ws + [23] + limbs(first) + [24], 1)
            total = (int.from_bytes(first, "little") + int.from_bytes(second, "little")) % P
            claim = limbs(total.to_bytes(32, "little"))
            yield packet(claim, ws), True
            yield packet(claim, ws[::-1]), False
            for i in range(4):
                wrong = claim.copy()
                wrong[i] ^= 1
                yield packet(wrong, ws), False
    elif name == "guarded":
        for selector in (0, 1, 7):
            for result in (29, 397, (1 + 4 * (99 + selector * (7 - 99))) % P):
                yield pack(1, selector, result), (selector, result) in ((0, 397), (1, 29))
    elif name == "word":
        for x in (0, 3, P - 1):
            yield pack(x, 4, (11 * x) % P), True
            yield pack(x, 4, (11 * x + 1) % P), False
    elif name == "mod17":
        for x in range(19):
            yield pack(x, x*x % 17), x < 17
            yield pack(x, x*x % 17 + 17), False


def check(directory):
    for name, _ in programs():
        code = (directory / name / RUNTIME).read_bytes()
        trials = list(examples(name))
        for i, (payload, ok) in enumerate(trials):
            check_case(code, payload, ok, f"{name} #{i}")
        check_case(code, trials[0][0], False, name, value=1)
        print(f"{name} {len(code)} bytes, {len(trials)} verdicts and value refusal passed")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("action", choices=["emit", "check"])
    p.add_argument("directory", type=Path)
    p.add_argument("--compiler", default=".lake/build/bin/aurora-compile")
    args = p.parse_args()
    if args.action == "emit":
        emit(args.directory, args.compiler)
    else:
        check(args.directory)
