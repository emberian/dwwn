#!/usr/bin/env python3
# /// script
# requires-python = ">=3.11"
# dependencies = ["pycryptodome>=3.20"]
# ///
"""Emit a differential test for the Lean Jorts wire verifier.

Run on a build host after building Aurora.Protocol.Custody.JortsAndPir.

    set -o pipefail
    uv run tools/check_jorts.py | lake env lean --stdin

The Python side signs a synthetic leaf with fixed test inputs and arbitrary
siblings. The Lean side checks full wires and rejects single-field changes.
"""
import struct
from collections.abc import Callable

from Crypto.Hash import keccak


# Profile name, ID, node bytes, chains, radix, target, height, signature bytes.
PROFILES = [
    ("ev80_1tx", 1, 20, 32, 32, 640, 10, 868),
    ("std128Jorts", 2, 32, 64, 16, 560, 10, 2408),
    ("std128Guard", 3, 32, 64, 16, 560, 0, 2084),
    ("cat1_1tx", 4, 16, 32, 16, 240, 10, 696),
]


def digest(data: bytes) -> bytes:
    return keccak.new(digest_bits=256, data=data).digest()


def test_key(pid: int, n: int, count: int, radix: int, target: int, height: int,
             *, domain: bytes = b"") -> tuple[bytes, bytes, Callable[[bytes], bytes]]:
    """Synthetic single-use leaf. Publish its commitment before computing a message."""
    leaf = 0x2D5 if height else 0  # Both orientations along the path.
    seed = digest(domain + bytes([pid]) + b"pk-seed")[:n]
    salt = digest(domain + bytes([pid]) + b"salt")[:n]

    def frame(role: int, key: int = leaf, i: int = 0, j: int = 0) -> bytes:
        return struct.pack("<BBxxIII", pid, role, key, i, j) + seed

    chains = []
    for i in range(count):
        nodes = [digest(domain + b"key-test" + bytes([pid, i]))[:n]]
        for j in range(radix - 1):
            nodes.append(digest(frame(1, leaf, i, j) + nodes[-1])[:n])
        chains.append(nodes)
    root = digest(frame(2) + b"".join(c[-1] for c in chains))[:n]
    path = []
    for level in range(height):
        sibling = digest(domain + bytes([pid, level]) + b"path")[:n]
        path.append(sibling)
        pos = leaf >> level
        children = sibling + root if pos & 1 else root + sibling
        root = digest(frame(3, 0, level, pos >> 1) + children)[:n]

    used = False

    def sign(message: bytes) -> bytes:
        nonlocal used
        if used or len(message) != 32:
            raise ValueError("each synthetic leaf signs one 32-byte digest")
        used = True
        bound = digest(frame(5) + root + salt + message)
        for counter in range(1 << (22 if pid == 4 else 24)):
            code = digest(frame(4, leaf, 0, counter) + bound)[:n]
            value = int.from_bytes(code, "little")
            digits = []
            for _ in range(count):
                value, digit = divmod(value, radix)
                digits.append(digit)
            if sum(digits) == target:
                break
        else:
            raise RuntimeError("test signer exceeded its counter bound")
        header = struct.pack("<I", leaf) if height else b""
        header += struct.pack("<I", counter) + salt
        nodes = b"".join(c[d] for c, d in zip(chains, digits, strict=True))
        return header + nodes + b"".join(path)

    return seed, root, sign


def vector(pid: int, n: int, count: int, radix: int, target: int, height: int):
    seed, root, sign = test_key(pid, n, count, radix, target, height)
    message = digest(bytes([pid]) + b"message")
    return seed, root, message, sign(message)


HEX_DECODER = """def hex (s : String) : ByteArray := Id.run do
  let v := s.toList.toArray
  let f := fun c : Char => if c.toNat ≤ 57 then c.toNat - 48 else c.toNat - 87
  let mut b := ByteArray.empty
  for i in [0:v.size/2] do
    b := b.push (UInt8.ofNat (16 * f v[2*i]! + f v[2*i+1]!))
  return b
"""


DRIVER = """import Aurora.Protocol.Custody.JortsAndPir
open Aurora.Protocol.CustodyAndSettlement Aurora.Exec.KeccakDuplexMerkle

""" + HEX_DECODER + """
def checkWire (p : JortsProfile) (seed root msg sig : ByteArray) : IO Unit := do
  let m := hash256OfBytes msg
  let check := verifyJortsKeccakWire p seed root m
  unless check sig do throw (IO.userError s!"Rejected valid {repr p} wire")
  let offsets := [p.leafBytes, p.leafBytes + 4, p.chainsOff, p.pathOff - 1] ++
    (if p.height = 0 then [] else [0, p.pathOff, p.wireBytes - 1])
  for offset in offsets do
    let changed := sig.set! offset (sig[offset]! ^^^ 1)
    if check changed then throw (IO.userError s!"Accepted mutated {repr p} byte {offset}")
  if check (sig.push 0) || check (sig.extract 0 (p.wireBytes - 1)) ||
     verifyJortsKeccakWire p seed root default sig ||
     verifyJortsKeccakWire p (seed.push 0) root m sig ||
     verifyJortsKeccakWire p seed (root.push 0) m sig then
    throw (IO.userError s!"Accepted wrong length or replay in {repr p}")
  IO.println s!"{repr p} ({sig.size} bytes) passed"

#eval show IO Unit from do"""


def main():
    lines = [DRIVER]
    for name, *params, length in PROFILES:
        fields = vector(*params)
        if len(fields[-1]) != length:
            raise ValueError(f"wrong {name} reference length")
        args = " ".join(f'(hex "{data.hex()}")' for data in fields)
        lines.append(f"  checkWire {name} {args}")
    print("\n".join(lines))


if __name__ == "__main__":
    main()
