#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""Independent Keccak leaf vectors and parent-domain checks for both rates.

On Linux run this after building the Merkle modules. Supply --source verifier.c
to include an emitted APRF verifier, and --simd on x86-64 with AVX2 and PCLMUL.
The Python reference derives the rotation schedule and round constants from
their recurrences and first checks standard SHA3 outputs against hashlib.
"""
import argparse
import ctypes
import hashlib
from pathlib import Path
import struct
import subprocess
import tempfile

MASK = (1 << 64) - 1


def rotate(x, n):
    n %= 64
    return ((x << n) | (x >> (64 - n))) & MASK


def permute(a):
    lfsr = 1
    for _ in range(24):
        parity = [a[x] ^ a[x+5] ^ a[x+10] ^ a[x+15] ^ a[x+20] for x in range(5)]
        for i in range(25):
            a[i] ^= parity[(i-1) % 5] ^ rotate(parity[(i+1) % 5], 1)
        x, y, saved = 1, 0, a[1]
        for t in range(24):
            x, y = y, (2*x + 3*y) % 5
            i = x + 5*y
            a[i], saved = rotate(saved, (t+1)*(t+2)//2), a[i]
        for i in range(0, 25, 5):
            row = a[i:i+5]
            for x in range(5):
                a[i+x] = row[x] ^ (~row[(x+1) % 5] & row[(x+2) % 5])
        for j in range(7):
            if lfsr & 1:
                a[0] ^= 1 << ((1 << j)-1)
            lfsr = ((lfsr << 1) & 255) ^ (0x71 if lfsr & 128 else 0)


def sponge(words, bits, suffix, capacity):
    rate = 25 - 2 * (bits // 64)
    a = [0] * 25
    for i, word in enumerate(words):
        a[i % rate] ^= word
        if i % rate == rate-1:
            permute(a)
    a[len(words) % rate] ^= suffix
    a[rate-1] ^= 1 << 63
    a[rate] ^= capacity
    permute(a)
    return a[:bits//64]


def leaf(words, bits):
    return sponge(words, bits, 0x100, 0x100)


def parent(words, bits):
    return sponge(words, bits, 0x101 if bits == 256 else 1, 0)


def pack(words):
    return struct.pack(f"<{len(words)}Q", *words)


def payload(n):
    return [((i+1) * 0x9e3779b97f4a7c15) & MASK for i in range(n)]


def vectors():
    for bits, rate in ((256, 17), (384, 13)):
        for n in (0, 1, rate-1, rate, rate+1, 2*rate-1, 2*rate):
            words = payload(n)
            sha3 = getattr(hashlib, f"sha3_{bits}")(pack(words)).digest()
            if pack(sponge(words, bits, 6, 0)) != sha3:
                raise ValueError(("SHA3 reference", bits, n))
            yield bits, words, leaf(words, bits)


def lean_vectors():
    code = ["module", "import all Aurora.Prelude.Basic", "import all Aurora.Exec.KeccakBytes",
            "import all Aurora.Exec.KeccakDuplexMerkle.DuplexSponge", "import all Aurora.Exec.FlatHeap256",
            "import all Aurora.Exec.KeccakDuplexMerkle.Merkle384",
            "open Aurora.Prelude Aurora.Exec.KeccakDuplexMerkle",
            "set_option maxHeartbeats 2000000", "set_option maxRecDepth 16384"]
    for bits, words, expected in vectors():
        literal = ','.join(map(str, words))
        digest = ','.join(map(str, expected))
        code.append(f'example : keccakLeafHash{bits} #[{literal}] = ⟨{digest}⟩ := by decide +kernel')
    for bits in (256, 384):
        n = bits//64
        words = payload(2*n)
        left = ','.join(map(str, words[:n]))
        right = ','.join(map(str, words[n:]))
        digest = ','.join(map(str, parent(words, bits)))
        code.append(f'example : keccakCompress{bits} ⟨{left}⟩ ⟨{right}⟩ = ⟨{digest}⟩ := by decide +kernel')
    return '\n'.join(code) + '\n'


def check_c(src, root):
    adapter = root / "oracle.c"
    adapter.write_text('''#include "verify.c"
void framed_leaf(U *o, const U *v, size_t n) { putH(o, hash(v,n)); }
void framed_parent(U *o, const U *v) {
    H a,b;
    for(unsigned i=0;i<4;++i) { a.x[i]=v[i]; b.x[i]=v[4+i]; }
    putH(o,parent(a,b));
}
void framed_whir(U *o, const uint8_t *v, unsigned count) {
    D384 d=whir_row384(v,count);
    for(unsigned i=0;i<6;++i)o[i]=d.x[i];
}
void framed_whir_parent(U *o, const U *v) {
    D384 a,b;
    for(unsigned i=0;i<6;++i){ a.x[i]=v[i]; b.x[i]=v[6+i]; }
    D384 d=whir_parent384(&a,&b);
    for(unsigned i=0;i<6;++i)o[i]=d.x[i];
}
''')
    (root / "verify.c").write_bytes(src.read_bytes())
    lib = root / "oracle.so"
    subprocess.run(["gcc", "-std=c99", "-O2", "-Wall", "-Werror", "-fPIC", "-shared",
                    adapter, "-o", lib], check=True)
    c = ctypes.CDLL(str(lib))
    u = ctypes.c_uint64
    p = ctypes.POINTER(u)
    c.framed_leaf.argtypes = (p, p, ctypes.c_size_t)
    c.framed_leaf.restype = c.framed_parent.restype = None
    c.framed_parent.argtypes = (p, p)
    out = (u * 4)()
    for bits, words, expected in vectors():
        if bits != 256:
            continue
        c.framed_leaf(out, (u * len(words))(*words), len(words))
        if list(out) != expected:
            raise ValueError(("C leaf", len(words)))
    c.framed_parent(out, (u * 8)(*payload(8)))
    if list(out) != parent(payload(8), 256):
        raise ValueError("C parent")
    c.framed_whir.argtypes = (p, ctypes.c_void_p, ctypes.c_uint)
    c.framed_whir.restype = c.framed_whir_parent.restype = None
    c.framed_whir_parent.argtypes = (p, p)
    out = (u * 6)()
    # Four symbols plus the WHIR tag exactly fill the first 13-word block.
    for count in range(17):
        row = payload(3 * count)
        c.framed_whir(out, pack(row), count)
        if list(out) != leaf([0x57485232, *row], 384):
            raise ValueError(("C WHIR row", count))
    c.framed_whir_parent(out, (u * 12)(*payload(12)))
    if list(out) != parent(payload(12), 384):
        raise ValueError("C WHIR parent")
    print("PASS emitted C leaves, WHIR rows and both parents")


def check_simd(root):
    src = Path("c99/aurora_simd_mimd_engine.c")
    binary = root / "simd"
    subprocess.run(["gcc", "-std=c99", "-O2", "-Wall", "-Werror", "-mavx2", "-mpclmul",
                    "-pthread", src, "-o", binary], check=True)
    subprocess.run([binary, "verify"], check=True)
    actual = subprocess.check_output([binary, "vectors"], text=True).splitlines()
    words = payload(64)
    nodes = [None]*16 + [leaf(words[i:i+4], 256) for i in range(0,64,4)]
    for i in range(15,0,-1):
        nodes[i] = parent(nodes[2*i] + nodes[2*i+1], 256)
    if list(map(int, actual[21:145])) != [x for d in nodes[1:] for x in d]:
        raise ValueError("SIMD heap")
    print("PASS all 124 SIMD commitment words")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path)
    parser.add_argument("--simd", action="store_true")
    args = parser.parse_args()
    subprocess.run(["lake", "env", "lean", "--stdin"], text=True, input=lean_vectors(), check=True)
    print("PASS 14 Lean leaf vectors and both parent vectors")
    with tempfile.TemporaryDirectory() as tmp:
        if args.source:
            check_c(args.source, Path(tmp))
        if args.simd:
            check_simd(Path(tmp))


if __name__ == '__main__':
    main()
