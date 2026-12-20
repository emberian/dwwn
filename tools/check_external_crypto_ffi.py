#!/usr/bin/env python3
"""Rebuild the four ELF adapters and compare both paths with native AVX2.

Run on Linux x86-64 with GNU binutils. Block inputs are the upstream live
registers, so a direct assembly caller controls even the non-argument YMMs.
"""
from pathlib import Path
import re
from subprocess import run
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
MASK = 2**64 - 1
SAVED = [3, 5, 12, 13, 14, 15]
SCRATCH = [1, 2, 6, 7, 8, 9, 10, 11]
REG = ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi"] + [
    f"r{i}" for i in range(8, 16)
]


def cases(seed):
    g = [(0x13579BDEFC012345 * (i + seed)) & MASK for i in range(16)]
    y = [(0xF023D5E690810ABB * (i + seed)) & MASK for i in range(16)]
    pick = (1, 2, 9, 11) if g[6] >> 63 else (12, 13, 14, 15)
    a, b, c, d = (g[i] for i in pick)
    ntt = sum((((y[3] >> j) + (y[9] >> j) - (y[6] >> j)) & 0xFFFF) << j
              for j in range(0, 64, 16))
    return g, y, {
        "p256_select": a ^ b ^ c ^ d,
        "divstep59_update": g[6] ^ g[8],
        "mlkem768_ntt": ntt,
        "keccak4x_chi": (~y[10] & y[8]) ^ y[0] ^ y[6],
    }


def caller():
    yield ".text\n.globl _start\n_start:"
    for seed in (0, 4, 9):
        g, y, projections = cases(seed)
        for name, value in projections.items():
            for n in (0, 1, MASK):
                for i in range(16):
                    yield f"movabs ${y[i]}, %rax"
                    yield f"vmovq %rax, %xmm{i}"
                    yield f"vpbroadcastq %xmm{i}, %ymm{i}"
                for i in SAVED + SCRATCH:
                    yield f"movabs ${n if i == 7 else g[i]}, %{REG[i]}"
                yield f"call aurora_{name}"
                for i in SCRATCH:
                    yield f"test %{REG[i]}, %{REG[i]}\njnz bad"
                for i in range(16):
                    yield f"vptest %ymm{i}, %ymm{i}\njnz bad"
                for i in SAVED + [0]:
                    expected = g[i] if i else (value if n else 0)
                    yield f"movabs ${expected}, %rcx\ncmp %rcx, %{REG[i]}\njne bad"
    yield "xor %edi, %edi\njmp exit\nbad: mov $1, %edi\nexit: mov $60, %eax\nsyscall"
    yield '.section .note.GNU-stack,"",@progbits\n'


def main():
    lean = (ROOT / "Aurora/Mounts/ExternalCryptoFfi.lean").read_text()
    literal = re.search(r"def image : ByteArray := ByteArray.mk \(\[([^\]]+)\]", lean)
    expected = bytes(int(s, 0) for s in literal[1].split(","))
    with TemporaryDirectory() as tmp:
        obj = Path(tmp) / "adapters.o"
        test = Path(tmp) / "caller.o"
        exe = Path(tmp) / "check"
        run(["as", "--64", "-o", obj, ROOT / "tools/external_crypto_ffi.S"], check=True)
        if obj.read_bytes() != expected:
            raise ValueError("ELF differs from ExternalCryptoFfi.image")
        run(["as", "--64", "-o", test, "-"], input="\n".join(caller()).encode(), check=True)
        run(["ld", "-o", exe, test, obj], check=True)
        run([exe], check=True)
    print("Exact ELF match and 36 native projections, callee-save and wipe checks passed")


if __name__ == "__main__":
    main()
