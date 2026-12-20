#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""Cross-assemble the HS handler and compare its relocation-free text to the Lean image."""

import os
from pathlib import Path
import re
import struct
import subprocess
import tempfile


def check(root: Path) -> None:
    lean = (root / "Aul4/Kernel/TrapAsm.lean").read_text()
    cells = lean.split("def trapText : List UInt64 :=", 1)[1].split("]", 1)[0]
    image = b"".join(struct.pack("<Q", int(x, 16)) for x in re.findall(r"0x[0-9a-fA-F]+", cells))
    # The final cell holds just SRET. The upper half is zero padding.
    if len(image) != 56 or image[52:] != bytes(4):
        raise SystemExit("expected 13 uncompressed instructions and four bytes of padding")
    with tempfile.TemporaryDirectory() as tmp:
        obj = Path(tmp) / "traps_rv64.o"
        subprocess.run(
            [os.getenv("CLANG", "clang"), "-target", "riscv64", "-march=rv64i_zicsr",
             "-c", root / "c99/traps_rv64.S", "-o", obj],
            check=True,
        )
        dump = subprocess.check_output(
            ["readelf", "-W", "-r", "-x", ".text", obj],
            env={**os.environ, "LC_ALL": "C"}, text=True,
        )
    if "There are no relocations" not in dump:
        raise SystemExit("relocations would change the handler after assembly")
    rows = re.findall(r"^\s*0x[0-9a-f]+ ((?:[0-9a-f]{8} ){1,4})", dump, re.M)
    actual = bytes.fromhex("".join(rows))
    if actual != image[:52]:
        raise SystemExit(f"traps_rv64 text mismatch\nobject {actual.hex()}\nLean   {image[:52].hex()}")
    print("traps_rv64 OK (52 bytes, no relocations)")


if __name__ == "__main__":
    check(Path(__file__).resolve().parents[1])
