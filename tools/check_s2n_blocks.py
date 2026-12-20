#!/usr/bin/env python3
"""Reassemble the pinned s2n-bignum x86 objects and check the Lean cut points.

Run after building Aurora.Mounts.VerifiedElfMount.S2nBlocks on Linux x86-64.
    lake env python3 tools/check_s2n_blocks.py path/to/s2n-bignum
Pass a local git checkout of https://github.com/awslabs/s2n-bignum containing
the pinned revision. Source and proof literals come from that commit, even if
the checkout differs. No upstream binary is executed.
"""
import argparse
from pathlib import Path
import re
import subprocess
import tempfile

PIN = "662afc22c16f59e8c75d58b126958dc07be496a3"

CHECK = """
import Aurora.Mounts.VerifiedElfMount.S2nBlocks

open Aurora.Mounts.VerifiedElfMount

def check (dir : System.FilePath) (sym : String) (size : Nat) (cuts : List Nat)
    (expected : ByteArray) (ops : List (X86Instr × Nat)) : IO Unit := do
  let obj ← IO.FS.readBinFile (dir / (sym ++ ".o"))
  let hol ← IO.FS.readBinFile (dir / (sym ++ ".hol"))
  let some fn := extractElf64FuncBytes obj sym
    | throw (IO.userError s!"{sym} missing or malformed")
  unless fn.bytes.size == size && fn.bytes.data == hol.data do
    throw (IO.userError s!"{sym} differs from the HOL Light byte literal")
  for pc in cuts do
    unless s2nBlockAt fn pc expected ops do
      throw (IO.userError s!"{sym} invalid block at offset {pc}")
  IO.println s!"{sym} {size} bytes match, {cuts.length} cut points decoded"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected fixture directory")
  check dir "bignum_montmul_p256" 582 [541] p256SelectBytes p256SelectOps
  check dir "word_divstep59" 3359 divstepXorPcs
    divstepXorBytes divstepXorOps
"""


def check(repo: Path, tmp: Path) -> None:
    def read(path: str) -> bytes:
        return subprocess.check_output(["git", "-C", repo, "show", f"{PIN}:{path}"])

    header = "_internal_s2n_bignum_x86.h"
    (tmp / header).write_bytes(read(f"include/{header}"))
    for folder, sym in [("p256", "bignum_montmul_p256"), ("generic", "word_divstep59")]:
        (tmp / f"{sym}.S").write_bytes(read(f"x86/{folder}/{sym}.S"))
        subprocess.run(["cc", "-c", f"{sym}.S", "-o", f"{sym}.o"], cwd=tmp, check=True)
        proof = read(f"x86/proofs/{sym}.ml").decode()
        block = proof.split("define_assert_from_elf", 1)[1].split("];;", 1)[0]
        literal = re.sub(r"\(\*.*?\*\)", "", block, flags=re.S).split("[", 1)[1]
        (tmp / f"{sym}.hol").write_bytes(
            bytes(int(b, 16) for b in literal.split(";") if b.strip())
        )
    (tmp / "Check.lean").write_text(CHECK)
    subprocess.run(["lean", "--run", tmp / "Check.lean", tmp], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="s2n-blocks-") as directory:
        check(args.checkout.resolve(), Path(directory))
