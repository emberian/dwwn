#!/usr/bin/env python3
"""Compare the register cut points in JadeBlocks.lean to assembled libjade.

Pass a checkout of formosa-crypto/formosa-libjade at the pinned revision.
Requires GNU binutils for x86-64. No dependency on the Jasmin compiler.
"""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import tempfile

REVISION = "c9d8d2900b3c9fde6b343d297aa939cad3fa618f"
SOURCE = "asm/mlkem/avx2/mlkem768_avx2_sct.s"
SHA256 = "96555b008b199904bda2fbb94e7a0adebf41b03ec579a3d8a54335ee441cd4ff"
LEAN = Path(__file__).resolve().parents[1] / "Aurora/Mounts/VerifiedElfMount/JadeBlocks.lean"


def fixture(text, name):
    literal = re.search(rf"def {name} : ByteArray := ⟨#\[([^\]]+)\]⟩", text)
    if not literal:
        raise ValueError(f"missing byte literal {name}")
    return bytes(int(s.strip(), 0) for s in literal[1].split(","))


def check(root, lean):
    src = (root / SOURCE).read_bytes()
    if hashlib.sha256(src).hexdigest() != SHA256:
        raise ValueError(f"expected {SOURCE} at {REVISION}")
    lines = src.splitlines(keepends=True)
    with tempfile.TemporaryDirectory() as directory:
        def assemble(data):
            obj = Path(directory) / "mlkem.o"
            raw = Path(directory) / "text.bin"
            subprocess.run(["as", "--64", "-o", obj, "-"], input=data, check=True)
            subprocess.run(["objcopy", "-j", ".text", "-O", "binary", obj, raw], check=True)
            return raw.read_bytes()

        whole = assemble(src)
        for name, start, end in [("jadeMulCode", 6231, 6242),
                                 ("jadeNttCode", 6243, 6258),
                                 ("jadeKeccakCode", 10327, 10329)]:
            expected = fixture(lean, name)
            if assemble(b"".join(lines[start - 1:end])) != expected:
                raise ValueError(f"{name} disagrees with {SOURCE}:{start}-{end}")
            if expected not in whole:
                raise ValueError(f"{name} missing in full .text")
            print(f"{name}: {len(expected)} bytes at .text+{whole.index(expected):#x}")
        full = fixture(lean, "jadeMulCode") + fixture(lean, "jadeNttCode")
        if full not in whole:
            raise ValueError("missing contiguous butterfly in full .text")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    check(parser.parse_args().checkout, LEAN.read_text(encoding="utf-8"))
