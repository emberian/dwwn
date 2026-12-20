#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""Run with a built aurora-compile and Node on the build host."""

import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from check_circuit384 import statement_bytes


FIXTURES = Path(__file__).parent / "fixtures"


def fixture(name):
    return json.loads((FIXTURES / f"compile-{name}.json").read_text())


def generate(compiler, directory, key, target, doc, *, reject=False):
    path = directory / key
    if isinstance(doc, bytes):
        src = path.with_suffix(".bin")
        src.write_bytes(doc)
    else:
        src = path.with_suffix(".json")
        src.write_text(json.dumps(doc))
    proc = subprocess.run(
        [compiler, "--stmt", src, "--target", target, "--out-dir", path],
        text=True, capture_output=True, timeout=120,
    )
    if proc.returncode != int(reject):
        raise AssertionError((key, proc.returncode, proc.stdout, proc.stderr))
    if reject:
        if path.exists() and any(path.iterdir()):
            raise AssertionError(f"Compilation leaked artifacts for {key}")
    else:
        plan = (path / "aurora_plan.txt").read_text()
        if "price=" not in plan or "mask=" not in plan:
            raise AssertionError(f"Missing replay data for {key}")
    return path


def run_wasm(directory, checks):
    runner = """
const bytes = require('node:fs').readFileSync(process.argv[1]);
const m = new WebAssembly.Instance(new WebAssembly.Module(bytes));
const f = m.exports.aurora_verify;
for (const [args, expected] of JSON.parse(process.argv[2])) {
    if (args.length !== f.length || f(...args.map(BigInt)) !== expected)
        throw Error('Bad verifier verdict or arity on ' + args);
}
"""
    # Decimal strings preserve all input bits across Node's JSON parser.
    cases = [([str(x) for x in data], verdict) for data, verdict in checks]
    subprocess.run(["node", "-e", runner, directory / "aurora_verifier.wasm", json.dumps(cases)],
                   check=True, timeout=15)


def test(compiler, directory):
    def emit(*args, **kwargs):
        return generate(compiler, directory, *args, **kwargs)

    word = fixture("word")
    raw = emit("word", "wasm", word)
    run_wasm(raw, [
        ([3, 4, 33], 1), ([3, 4, 34], 0),
        ([2**64 - 1, 7, 2**64 - 14], 1), ([0, 4, 0], 1),
    ])
    loop = fixture("guarded")
    guarded = emit("guarded", "wasm", loop)
    run_wasm(guarded, [
        ([1, 1, 29], 1), ([1, 0, 397], 1), ([1, 0, 29], 0),
        ([1, 1, 397], 0), ([1, 7, (397 - 368 * 7) % 2**64], 0),
    ])
    print("V8 checked word wraparound, both branches and selector 7")

    field = dict(fixture("gf192"), shell=[])
    binary = statement_bytes(field)
    a = emit("field-json", "evm-eip8288", field)
    b = emit("field-bin", "evm-eip8288", binary)
    c = emit("field-high", "evm-eip8288", dict(field, pubInputs=[[0, 0, 7]]))
    artifact = "aurora_verifier_eip8288.evm.bin"
    code = (a / artifact).read_bytes()
    if not code or code != (b / artifact).read_bytes() or code == (c / artifact).read_bytes():
        raise AssertionError("Circuit statement encodings disagree or high limbs were lost")
    print("GF192 statement JSON/binary agreement and high-limb change passed")

    opening = fixture("bound")
    malformed = {
        "read": dict(word, ops=[["assertZero", 9]]),
        "short": dict(word, arity=2),
        "tag": dict(word, ops=[["unknown"]]),
        "shape": dict(word, ops=[["loadInput", 0, 1]]),
        "large": dict(word, ops=[["loadConst", 2**64]]),
        "mixed": dict(loop, ops=word["ops"]),
        "no-steps": dict(loop, guardedLoop=[1, 3]),
        "threshold": dict(word, modulusP=2**256),
        "missing-source": dict(opening, sources=opening["sources"][:-1]),
        "limb": dict(opening, sources=opening["sources"][:-1] + [["verifiedMerkleLeaf", 0, 4]]),
        "expanded": dict(opening,
                         shell=opening["shell"] + [["squeezeChallenge256", 1]] * 170),
        "short-path": dict(opening, proofWords=7),
        "missing-public": dict(opening, pubWords=3),
        "squeeze": dict(opening, sources=opening["sources"][:-1] + [["squeezedChallenge", 1]]),
        "wrong-bank": dict(opening, sources=opening["sources"][:-1] + [["authenticatedCalldata", 0]]),
    }
    for name, doc in malformed.items():
        emit(name, "evm-cancun", doc, reject=True)
    bad_shell = [{"checkBoundary": [[1, 0, 0, 0], [0, 0, 0, 0]]}]
    for name, doc in (("static-shell", dict(field, shell=bad_shell)),
                      ("field-index", dict(field, numWires=1)),
                      ("field-truncated", binary[:-1]), ("field-extra", binary + b"\0")):
        emit(name, "evm-eip8288", doc, reject=True)
    print(f"Rejected {len(malformed) + 4} malformed statements without emitting any files")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, default=Path(".lake/build/bin/aurora-compile"))
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as out:
        test(args.compiler, Path(out))
