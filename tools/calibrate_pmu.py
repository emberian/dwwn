#!/usr/bin/env python3
"""
Deterministic PMU Hardware-Counter & Work-Slop / Per-Op-Slop Roofline Calibrator.

Compiles a self-contained (<140-line) portable C99 micro-kernel suite (`-O3 -march=native`)
for 4 core Aurora primitives:
  1. `gf2_192_karatsuba_mul`  — SoA3 GF(2^192) cubic-tower Karatsuba mul + batch XOR
  2. `keccak_f1600_perm`      — 24-round Keccak-f[1600] sponge permutation (136 B rate absorb)
  3. `mbp_sparse_u64_layer`   — width-3 Read-Once MBP sparse layer contraction step
  4. `capnode16_radix_walk`   — 4-hop 16-ary guarded CapNode16 suffix walk + SpaceBank check

When `--ssh-host <host>` (or env `AURORA_BENCH_HOST`) is provided, compiles and executes
remotely over SSH under Linux `perf stat -x, -e instructions:u,cycles:u,cache-misses:u`
(with optional `--cpu <core>` pinning via `taskset`). Otherwise runs locally in offline mode.

Compares measured counters against `Aurora.Core.CostModel`'s `C_theory` hardware roofline
to compute exact `workSlopRatio` and `perOpSlopRatio`, emitting hygiene-clean
`build/auroradoc/pmu_calibration.json` (zero hostnames, zero user paths, zero wall timestamps).
"""

from __future__ import annotations

import argparse
import functools
import hashlib
import json
import os
import platform
import re
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "tools"))

from auroradoc.validate import scan_text_for_hygiene_leaks  # noqa: E402

DEFAULT_OUT = REPO_ROOT / "build" / "auroradoc" / "pmu_calibration.json"
LEAN_ENV_PATH = REPO_ROOT / "build" / "auroradoc" / "lean_env.json"

# No arguments selects binary preflight output. Timed invocations take the
# kernel ID and the total number of individual operations. The GF table packs
# both operands by limb in iteration order, including setup in the PMU counts.
# The three contiguous coefficient arrays follow FieldsSoA.GF192Word.
# GF192Wide.mul folds the six full-width products by Z³=Z+1 before
# GF192Wide.reduce folds each high half twice by x⁶⁴=x⁴+x³+x+1.
# The second overflow fold is final because its input has degree at most 3.
# Four independent sponges advance in lockstep on the SIMD path. The compiler
# lowers the fixed rotation counts and row wiring to immediate operations.
BENCH_C99_SOURCE = r"""#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef uint64_t U;
#if defined(__PCLMUL__) || defined(__VPCLMULQDQ__)
#include <immintrin.h>
#elif defined(__ARM_FEATURE_CRYPTO) && defined(__aarch64__)
#include <arm_neon.h>
#endif
#if defined(__VPCLMULQDQ__) && defined(__AVX512BW__)
typedef __m512i G; typedef U V __attribute__((vector_size(32)));
#define LOAD(x) _mm512_maskz_expandloadu_epi64(0x55,(x))
#else
typedef U G,V;
#define LOAD(x) (*(x))
#endif
typedef struct { G lo,hi; } Pair; /* Only the low 64 bits of each 128-bit lane are used. */
static inline Pair mul(G a,G b) {
#if defined(__VPCLMULQDQ__) && defined(__AVX512BW__)
    G p=_mm512_clmulepi64_epi128(a,b,0); return (Pair){p,_mm512_bsrli_epi128(p,8)};
#elif defined(__PCLMUL__) && defined(__x86_64__)
    __m128i p=_mm_clmulepi64_si128(_mm_cvtsi64_si128(a),_mm_cvtsi64_si128(b),0);
    return (Pair){_mm_cvtsi128_si64(p),_mm_cvtsi128_si64(_mm_srli_si128(p,8))};
#elif defined(__ARM_FEATURE_CRYPTO) && defined(__aarch64__)
    poly128_t p=vmull_p64(a,b); return (Pair){p,p>>64};
#else
    Pair p={0,0};
    for(int i=0;i<64;i++) if((b>>i)&1) { p.lo^=a<<i; if(i) p.hi^=a>>(64-i); }
    return p;
#endif
}
static U run_gf2_192(U iters) {
    enum { LANES=sizeof(V)/8 }; static U tbl[2][3][1024];
    const U modulus[4]={0x1b,0x1b,0x1b,0x1b};
    for (U t=0;t<1024;t++) for(int s=0;s<2;s++) {
        U i=s?(t*7+13)&1023:t; U (*limb)[1024]=tbl[s];
        limb[0][t]=0x9e3779b97f4a7c15ULL*(i+1); limb[1][t]=0xbf58476d1ce4e5b9ULL^(i*1315423911ULL);
        limb[2][t]=0x94d049bb133111ebULL*(i+1);
    }
    G acc[3]={0}, m=LOAD(modulus);
    for (U t=0; t<(iters?iters:1024); t+=LANES) {
#define LIMB(s,k) LOAD(&tbl[s][k][t&1023])
        G a=LIMB(0,0), b=LIMB(0,1), c=LIMB(0,2), d=LIMB(1,0), e=LIMB(1,1), f=LIMB(1,2);
        Pair p=mul(a,d), q=mul(b,e), r=mul(c,f), x=mul(a^b,d^e), y=mul(a^c,d^f), z=mul(b^c,e^f);
        G lo[]={p.lo^z.lo^q.lo^r.lo, x.lo^p.lo^z.lo, y.lo^p.lo^q.lo};
        G hi[]={p.hi^z.hi^q.hi^r.hi, x.hi^p.hi^z.hi, y.hi^p.hi^q.hi};
        for(int k=0;k<3;k++) {
            Pair u=mul(hi[k],m); G out=lo[k]^u.lo^mul(u.hi,m).lo;
            acc[k]^=out; if(!iters) fwrite(&out,sizeof(G),1,stdout);
        }
    }
    U words[3][sizeof(G)/8], checksum=7; memcpy(words,acc,sizeof words);
    for(int k=0;k<3;k++) for(int j=0;j<LANES;j++) checksum^=words[k][j*2];
    return checksum;
}
#define ROTL(x,k) (((x)<<(k)) | ((x)>>(64-(k))))
#define R(i,k) ROTL((a[i]^d[(i)%5]),k)
#define ROW(i,x,y,z,u,v) do { V p=x,q=y,r=z,s=u,t0=v; b[i]=p^(~q&r); b[i+1]=q^(~r&s); \
    b[i+2]=r^(~s&t0); b[i+3]=s^(~t0&p); b[i+4]=t0^(~p&q); } while(0)
static U run_keccak(U iters) {
    static const uint64_t rc[24] = {
        0x0000000000000001ULL,0x0000000000008082ULL,0x800000000000808aULL,0x8000000080008000ULL,0x000000000000808bULL,0x0000000080000001ULL,
        0x8000000080008081ULL,0x8000000000008009ULL,0x000000000000008aULL,0x0000000000000088ULL,0x0000000080008009ULL,0x000000008000000aULL,
        0x000000008000808bULL,0x800000000000008bULL,0x8000000000008089ULL,0x8000000000008003ULL,0x8000000000008002ULL,0x8000000000000080ULL,
        0x000000000000800aULL,0x800000008000000aULL,0x8000000080008081ULL,0x8000000000008080ULL,0x0000000080000001ULL,0x8000000080008008ULL };
    enum { N=sizeof(V)/8 }; V a[25]={0}, inc; U lanes[N], out=0;
    for(int j=0;j<N;j++) lanes[j]=iters?(U)j:0x1fULL<<(8*j);
    memcpy(&inc,lanes,sizeof inc);
    for (U t=0;t<(iters?iters:1);t+=N) {
        a[0]^=inc+t; a[16]^=(U)(0x8000000000000000ULL | (iters!=0));
        for(int r=0;r<24;r++) {
            V c[5],d[5],b[25];
            for(int i=0;i<5;i++) c[i]=a[i]^a[i+5]^a[i+10]^a[i+15]^a[i+20];
            for(int i=0;i<5;i++) d[i]=c[(i+4)%5]^ROTL(c[(i+1)%5],1);
            ROW(0, a[0]^d[0],R(6,44),R(12,43),R(18,21),R(24,14));
            ROW(5, R(3,28),R(9,20),R(10,3),R(16,45),R(22,61));
            ROW(10,R(1,1),R(7,6),R(13,25),R(19,8),R(20,18));
            ROW(15,R(4,27),R(5,36),R(11,10),R(17,15),R(23,56));
            ROW(20,R(2,62),R(8,55),R(14,39),R(15,41),R(21,2));
            b[0]^=rc[r]; memcpy(a,b,sizeof a);
        }
    }
    if(!iters) fwrite(a,sizeof(V),17,stdout);
    V checksum=a[0]^a[1]^a[24]; memcpy(lanes,&checksum,sizeof lanes);
    for(int j=0;j<N;j++) out^=lanes[j];
    return out;
}
typedef struct { U chal,m0[3][3],m1[3][3]; } MbpLayer3;
static U run_mbp_sparse(U iters) {
    static MbpLayer3 ls[1024]; U v[3]={1,2,3};
    for (U i=0;i<1024;i++) {
        ls[i].chal=0x517cc1b727220a95ULL*(i+3);
        for(int r=0;r<3;r++) for(int c=0;c<3;c++) {
            ls[i].m0[r][c]=(r==c)?1:(i+r+c)&3; ls[i].m1[r][c]=((r+1)%3==c)?1:(i*3+r)&3;
        }
    }
    for(U t=0;t<iters;t++) {
        const MbpLayer3 *L=&ls[t&1023]; U r=L->chal, n[3]={0};
        for(int i=0;i<3;i++) for(int j=0;j<3;j++) n[j]+=v[i]*((1-r)*L->m0[i][j]+r*L->m1[i][j]);
        memcpy(v,n,sizeof v);
    }
    return v[0]^v[1]^v[2];
}
typedef struct { uint32_t bank_id,guard; uint16_t kind[16]; uint32_t target[16]; } CapNode16;
static U run_capnode16(U iters) {
    static CapNode16 nodes[4096]; static uint8_t bank_alive[256]; U acc=0;
    memset(bank_alive,1,sizeof bank_alive);
    for(uint32_t i=0;i<4096;i++) {
        nodes[i].bank_id=i&255; nodes[i].guard=(i>>8)&15;
        for(uint32_t s=0;s<16;s++) {
            nodes[i].kind[s]=i<3072?1:2; nodes[i].target[s]=i<3072?(i*17+s*31+1024)&4095:0x10000+i*16+s;
        }
    }
    for(U t=0;t<iters;t++) {
        uint32_t cur=t&1023, path=t*2654435761ULL;
        for(int hop=0;hop<4;hop++) {
            const CapNode16 *nd=&nodes[cur]; uint32_t nib=(path>>(hop*4))&15;
            if(!bank_alive[nd->bank_id] || ((nd->guard^(cur>>8))&15)) { cur=0; break; }
            if(nd->kind[nib]==2) { acc^=nd->target[nib]; break; }
            cur=nd->target[nib]&4095;
        }
        acc+=cur;
    }
    return acc;
}
int main(int argc, char **argv) {
    if(argc==1) { putchar(sizeof(V)/8); putchar(*(uint8_t*)&(U){1}); run_gf2_192(0); run_keccak(0); return 0; }
    if(argc!=3) return 2;
    U n=strtoull(argv[2],NULL,10), out; if(!n || n%4) return 2;
    if(!strcmp(argv[1],"gf2_192_karatsuba_mul")) out=run_gf2_192(n);
    else if(!strcmp(argv[1],"keccak_f1600_perm")) out=run_keccak(n);
    else if(!strcmp(argv[1],"mbp_sparse_u64_layer")) out=run_mbp_sparse(n);
    else if(!strcmp(argv[1],"capnode16_radix_walk")) out=run_capnode16(n);
    else return 3;
    printf("kernel=%s iters=%llu checksum=%016llx\n",argv[1],(unsigned long long)n,(unsigned long long)out);
}
"""

assert len(BENCH_C99_SOURCE.strip().splitlines()) < 140, (
    f"C99 benchmark exceeds 140 lines: {len(BENCH_C99_SOURCE.strip().splitlines())}"
)

# Theoretical straight-line C_theory baselines grounded in Aurora.Core.CostModel
# (Zen5_1T: 1 raw CLMUL GOPS, 3200 MB/s Keccak, 960 GB/s L2 SRAM, 4.0 GHz ref clock).
KERNEL_SPECS: list[dict[str, Any]] = [
    {
        "id": "gf2_192_karatsuba_mul",
        "title": "GF(2^192) SoA3 Cubic-Tower Karatsuba + Batch XOR",
        "costModelRef": "Aurora.Core.CostModel.hardwareProfiles.Zen5_1T",
        "workloadIds": ["shielded_d16_spend", "solana_whole_slot_804tx"],
        "defaultIters": 4_000_000,
        "bytesTouchedPerOp": 48,        # 24 B a + 24 B b read (L1 streaming), 24 B acc in-reg
        "theoryBytesPerOp": 48,
        "theoryMinInsnsPerOp": 34,      # 6 input XOR + 6 clmul + 7 wide XOR + 3*(2 clmul + 2 XOR) + 3 acc XOR
        "theoryRooflineCyclesPerOp": 16.0,  # ~4.0 ns @ 4.0 GHz from CostModel.lean Zen5_1T
        "theoryNotes": (
            "GF192Wide.mul and reduce over GF(2^64)[Z]/(Z^3+Z+1), base modulus x^64+x^4+x^3+x+1. "
            "Six Karatsuba products and two folds per coefficient. The reference is the Zen5_1T "
            "scalar Ext3 budget at 4 GHz. Counts include table setup and batch XOR."
        ),
    },
    {
        "id": "keccak_f1600_perm",
        "title": "Keccak-f[1600] 24-Round Sponge Permutation",
        "costModelRef": "Aurora.Core.CostModel.hardwareProfiles.Zen5_1T",
        "workloadIds": ["shielded_d16_spend", "lair_60hz_reactive_turn"],
        "defaultIters": 400_000,
        "bytesTouchedPerOp": 200,       # 1600-bit state (136 B rate absorb + 64 B capacity)
        "theoryBytesPerOp": 200,
        "theoryMinInsnsPerOp": 1680,    # 24 rounds * ~70 scalar 64-bit ops (theta/rho/pi/chi/iota)
        "theoryRooflineCyclesPerOp": 450.0,  # scalar reference at 4.0 GHz
        "theoryNotes": "Throughput per permutation over independent streams. Ratios use the 450-cycle scalar reference for a 136-byte block. The Zen5_1T model separately specifies 3200 MB/s for SIMD.",
    },
    {
        "id": "mbp_sparse_u64_layer",
        "title": "Width-3 Read-Once MBP Sparse Layer Step",
        "costModelRef": "Aurora.Proof.MBP.evalMleFast",
        "workloadIds": ["solana_whole_slot_804tx", "qwen4_35b_a3b_mxfp4_moe"],
        "defaultIters": 4_000_000,
        "bytesTouchedPerOp": 152,       # chal (8B) + M0[3][3] (72B) + M1[3][3] (72B)
        "theoryBytesPerOp": 152,
        "theoryMinInsnsPerOp": 42,      # 3x3 interpolated matrix-vector contraction
        "theoryRooflineCyclesPerOp": 14.0,  # ~3.5 ns @ 4.0 GHz L1/L2 bound
        "theoryNotes": "Width-three unary MBP control over UInt64. Each layer uses 9 contraction multiplications and 18 interpolation multiplications.",
    },
    {
        "id": "capnode16_radix_walk",
        "title": "4-Hop 16-Ary Guarded CapNode16 Suffix Walk",
        "costModelRef": "Aurora.OS.resolveCap",
        "workloadIds": ["aul4_hoisted_tlb_guest_loop", "lair_60hz_reactive_turn"],
        "defaultIters": 2_000_000,
        "bytesTouchedPerOp": 416,       # 4 hops * 104 B CapNode16 struct + SpaceBank alive check
        "theoryBytesPerOp": 416,
        "theoryMinInsnsPerOp": 56,      # 4 hops * (bank check + guard prefix + nibble index + target load)
        "theoryRooflineCyclesPerOp": 32.0,  # 4 dependent L2 pointer-chase hops (~8 cycles/hop)
        "theoryNotes": "4-hop dependent CapNode16 suffix walk with SpaceBank liveness & guard prefix check (512 KiB L2 table).",
    },
]


def _load_cost_model_profiles() -> dict[str, dict[str, Any]]:
    """Read hardwareProfiles from build/auroradoc/lean_env.json if available."""
    if not LEAN_ENV_PATH.exists():
        return {}
    try:
        data = json.loads(LEAN_ENV_PATH.read_text(encoding="utf-8"))
        profs = (data.get("costCatalog") or {}).get("hardwareProfiles") or []
        return {str(p.get("id")): p for p in profs if p.get("id")}
    except Exception:
        return {}


def _sanitize_arch_profile(raw_arch: str, cpu_model: str, has_pmu: bool, cpu_pin: int | None) -> str:
    """Convert raw uname/lscpu strings into a hygiene-safe generic architecture profile label."""
    arch = "x86_64" if "x86_64" in raw_arch or "amd64" in raw_arch else (
        "arm64" if "arm64" in raw_arch or "aarch64" in raw_arch else "unknown"
    )
    m = cpu_model.lower()
    if "ryzen" in m and ("ai 9" in m or "9950" in m or "9900" in m or "9700" in m or "hx" in m or "370" in m):
        uarch = "zen5"
    elif "zen 5" in m or "zen5" in m:
        uarch = "zen5"
    elif "apple m4" in m:
        uarch = "m4max"
    elif "apple m" in m:
        uarch = "apple-silicon"
    elif "intel" in m:
        uarch = "x86-intel"
    elif "amd" in m:
        uarch = "amd64"
    else:
        uarch = "generic"

    mode = "pmu" if has_pmu else "local"
    pin_tag = "1c" if cpu_pin is not None or has_pmu else "1c"
    return f"{arch}-{uarch}-{pin_tag}-{mode}"


def _parse_perf_csv(stderr_text: str) -> dict[str, int]:
    """Parse `perf stat -x, -e instructions:u,cycles:u,cache-misses:u` CSV output."""
    out: dict[str, int] = {}
    for line in stderr_text.splitlines():
        parts = [p.strip() for p in line.split(",")]
        if len(parts) < 3:
            continue
        val_str, _, event = parts[0], parts[1], parts[2]
        if not val_str or val_str.startswith("<"):
            continue
        clean_num = re.sub(r"[^0-9]", "", val_str)
        if not clean_num:
            continue
        ev_low = event.lower()
        if "instructions" in ev_low:
            out["instructions"] = int(clean_num)
        elif "cycles" in ev_low:
            out["cycles"] = int(clean_num)
        elif "cache-misses" in ev_low:
            out["cacheMisses"] = int(clean_num)
    return out


def _parse_kernel_stdout(stdout_text: str) -> tuple[int, str]:
    """Parse `kernel=... iters=... checksum=...` line from benchmark binary."""
    m = re.search(r"iters=(\d+)\s+checksum=([0-9a-fA-F]+)", stdout_text)
    if not m:
        raise RuntimeError(f"Unexpected benchmark output: {stdout_text!r}")
    return int(m.group(1)), m.group(2).lower()


@functools.cache
def _gf_reference(i: int) -> int:
    """Independent bit-serial polynomial multiplication on the preflight inputs."""
    def operand(index: int) -> tuple[int, int, int]:
        mask = (1 << 64) - 1
        lo = (0x9E3779B97F4A7C15 * (index + 1)) & mask
        mid = 0xBF58476D1CE4E5B9 ^ (index * 1315423911)
        hi = (0x94D049BB133111EB * (index + 1)) & mask
        return lo, mid, hi

    def base_mul(a: int, b: int) -> int:
        result = 0
        while b:
            if b & 1:
                result ^= a
            b >>= 1
            a <<= 1
            if a >> 64:
                a ^= (1 << 64) | 0x1B
        return result

    # Schoolbook convolution and descending polynomial division provide a
    # check independent of the C kernel's folded Karatsuba identities.
    poly = [0] * 5
    for j, a in enumerate(operand(i)):
        for k, b in enumerate(operand((7 * i + 13) % 1024)):
            poly[j + k] ^= base_mul(a, b)
    for k in (4, 3):
        poly[k - 3] ^= poly[k]
        poly[k - 2] ^= poly[k]
    return poly[0] | (poly[1] << 64) | (poly[2] << 128)


def _gf_checksum(iters: int) -> str:
    """Every pair of complete table passes cancels under the batch XOR."""
    total = 7
    for i in range(iters % 2048):
        p = _gf_reference(i % 1024)
        total ^= (p ^ (p >> 64) ^ (p >> 128)) & ((1 << 64) - 1)
    return f"{total:016x}"


def _check_kernels(data: bytes) -> int:
    """Check every lane of the actual benchmark binary before starting perf."""
    if len(data) < 2 or data[0] not in (1, 4) or data[1] not in (0, 1):
        raise RuntimeError("Invalid self-test header")
    lanes = data[0]
    # A VPCLMUL product occupies one 128-bit lane per 64-bit limb.
    stride = 2 if lanes == 4 else 1
    products = 1024 * 3 * stride
    if len(data) != 2 + 8 * products + 136 * lanes:
        raise RuntimeError("Invalid self-test length")
    words = struct.unpack_from(("<" if data[1] else ">") + f"{products + 17 * lanes}Q", data, 2)

    # Each test sponge absorbs j zero bytes with SHAKE256 domain separation
    # and padding in one 136-byte block. Compare the entire first squeeze.
    for j in range(lanes):
        got = struct.pack("<17Q", *words[products + j::lanes])
        if got != hashlib.shake_256(bytes(j)).digest(136):
            raise RuntimeError(f"SHAKE256 known-answer test failed for lane {j}")

    # Compare the three limbs individually. A final XOR can mask repeated
    # reduction errors. Preflight and timed runs use the same table.
    for i in range(1024):
        batch, lane = divmod(i, lanes)
        base = (batch * 3 * lanes + lane) * stride
        got = sum(words[base + k * lanes * stride] << (64 * k) for k in range(3))
        if got != _gf_reference(i):
            raise RuntimeError(f"GF(2^192) reference mismatch at product {i}")
    return lanes


def _benchmark(
    binary: str, ssh: list[str], cpu_pin: int | None, has_perf: bool, iters_scale: float,
) -> list[dict[str, Any]]:
    if cpu_pin is not None and not has_perf:
        raise RuntimeError("Pinned calibration requires Linux perf hardware counters")
    pin = ["taskset", "-c", str(cpu_pin)] if cpu_pin is not None else []
    preflight = subprocess.run([*ssh, *pin, binary], stdout=subprocess.PIPE, check=True)
    lanes = _check_kernels(preflight.stdout)
    print(f"[OK] SHAKE256 KAT ({lanes} streams), 1024 GF(2^192) products")
    perf = ["perf", "stat", "-x,", "-e", "instructions:u,cycles:u,cache-misses:u", "--"] if has_perf else []
    results = []
    for spec in KERNEL_SPECS:
        # Count individual operations and issue whole SIMD batches only.
        requested = max(10_000, round(spec["defaultIters"] * iters_scale))
        iters = ((requested + 3) // 4) * 4
        cmd = [*ssh, *pin, *perf, binary, spec["id"], str(iters)]
        t0 = time.perf_counter()
        proc = subprocess.run(cmd, capture_output=True, text=True)
        if proc.returncode:
            detail = proc.stderr.strip() or f"exit status {proc.returncode}"
            raise RuntimeError(f"Cannot measure {spec['id']}: {detail}")
        wall_ms = (time.perf_counter() - t0) * 1000.0
        ran_iters, checksum = _parse_kernel_stdout(proc.stdout)
        if ran_iters != iters:
            raise RuntimeError(f"Unexpected iteration count for {spec['id']}")
        counters = _parse_perf_csv(proc.stderr) if has_perf else {}
        if has_perf and not (
            counters.get("instructions") and counters.get("cycles") and "cacheMisses" in counters
        ):
            raise RuntimeError(f"Missing hardware counters for {spec['id']}: {proc.stderr}")
        record = _build_kernel_record(spec, iters, checksum, counters, wall_ms, has_perf)
        record["parallelLanes"] = lanes if spec["id"] in ("gf2_192_karatsuba_mul", "keccak_f1600_perm") else 1
        if spec["id"] == "gf2_192_karatsuba_mul":
            if checksum != _gf_checksum(iters):
                raise RuntimeError("Timed GF(2^192) batch XOR differs from the reference")
            record["implementation"] = "SoA3 VPCLMULQDQ" if lanes == 4 else "SoA3 scalar"
            record["preflight"] = "All 1024 input pairs checked against bit-serial GF64 schoolbook convolution"
        if record["parallelLanes"] > 1:
            record["title"] += f" ({lanes}-way throughput)"
        results.append(record)
    return results


def _run_remote_ssh(
    ssh_host: str,
    cpu_pin: int | None,
    iters_scale: float,
    arch_override: str | None,
) -> dict[str, Any]:
    """Compile and run C99 micro-kernels remotely over SSH under `perf stat`."""
    ssh_base = [
        "ssh",
        "-o", "ServerAliveInterval=15",
        "-o", "ServerAliveCountMax=3",
        "-o", "BatchMode=yes",
        ssh_host,
    ]
    # Probe remote arch & compiler
    probe_cmd = (
        "uname -m; "
        "grep -m1 'model name' /proc/cpuinfo 2>/dev/null || lscpu | grep -m1 'Model name' || true; "
        "command -v perf >/dev/null && echo HAS_PERF || echo NO_PERF; "
        "command -v taskset >/dev/null && echo HAS_TASKSET || echo NO_TASKSET"
    )
    probe_res = subprocess.run(ssh_base + [probe_cmd], capture_output=True, text=True, check=True)
    probe_lines = [ln.strip() for ln in probe_res.stdout.splitlines() if ln.strip()]
    raw_arch = probe_lines[0] if probe_lines else "x86_64"
    cpu_model = next((ln for ln in probe_lines if "model name" in ln.lower()), "")
    has_perf = "HAS_PERF" in probe_lines
    has_taskset = "HAS_TASKSET" in probe_lines

    if cpu_pin is not None and not has_taskset:
        raise RuntimeError("CPU pinning requested but taskset is unavailable")
    arch_profile = arch_override or _sanitize_arch_profile(raw_arch, cpu_model, has_perf, cpu_pin)
    # Concurrent calibrations must never replace or remove one another's binaries.
    remote_dir = subprocess.check_output(
        ssh_base + ["mktemp -d /tmp/aurora-pmu.XXXXXXXX"], text=True,
    ).strip()
    if not re.fullmatch(r"/tmp/aurora-pmu\.[a-zA-Z0-9]{8}", remote_dir):
        raise RuntimeError("Unexpected benchmark directory")
    binary = f"{remote_dir}/bench"
    try:
        compile_cmd = f"cc -O3 -march=native -std=c99 -Wall -Wextra -x c -o {binary} -"
        subprocess.run(ssh_base + [compile_cmd], input=BENCH_C99_SOURCE, text=True, check=True)
        results = _benchmark(binary, ssh_base, cpu_pin, has_perf, iters_scale)
    finally:
        subprocess.run(ssh_base + [f"rm -f {binary} && rmdir {remote_dir}"], check=True)
    return {
        "mode": "ssh_linux_perf" if has_perf else "ssh_wall_fallback",
        "archProfile": arch_profile,
        "hasHardwarePmu": has_perf,
        "cpuPinned": cpu_pin is not None and has_taskset,
        "compilerFlags": "-O3 -march=native -std=c99",
        "kernels": results,
    }


def _run_local(iters_scale: float, arch_override: str | None, cpu_pin: int | None = None) -> dict[str, Any]:
    """Compile and execute C99 micro-kernels locally (using Linux perf if present, else wall-clock)."""
    raw_arch = platform.machine()
    cpu_model = platform.processor() or raw_arch
    has_perf = (
        sys.platform.startswith("linux")
        and subprocess.run(["which", "perf"], capture_output=True).returncode == 0
    )
    arch_profile = arch_override or _sanitize_arch_profile(raw_arch, cpu_model, has_perf, cpu_pin)

    with tempfile.TemporaryDirectory(prefix="aurora_pmu_") as td:
        src_path = Path(td) / "bench.c"
        bin_path = Path(td) / "bench"
        src_path.write_text(BENCH_C99_SOURCE, encoding="utf-8")
        cc = "cc"
        flags = ["-O3", "-std=c99", "-Wall", "-Wextra"]
        if raw_arch in ("x86_64", "amd64"):
            flags.append("-march=native")
        else:
            flags.append("-mcpu=native")
        subprocess.run([cc, *flags, "-o", str(bin_path), str(src_path)], check=True)

        results = _benchmark(str(bin_path), [], cpu_pin, has_perf, iters_scale)

    return {
        "mode": "local_linux_perf" if has_perf else "local_offline_wall",
        "archProfile": arch_profile,
        "hasHardwarePmu": has_perf,
        "cpuPinned": cpu_pin is not None,
        "compilerFlags": " ".join(flags),
        "kernels": results,
    }


def _build_kernel_record(
    spec: dict[str, Any],
    iters: int,
    checksum: str,
    counters: dict[str, int],
    wall_ms: float,
    has_pmu: bool,
) -> dict[str, Any]:
    """Compute deterministic per-op metrics, WorkSlop, and PerOpSlop against CostModel C_theory."""
    theory_insns = float(spec["theoryMinInsnsPerOp"])
    theory_cycles = float(spec["theoryRooflineCyclesPerOp"])
    theory_bytes = int(spec["theoryBytesPerOp"])
    bytes_per_op = int(spec["bytesTouchedPerOp"])
    theory_cpi = theory_cycles / max(1.0, theory_insns)

    if has_pmu:
        insns_total = int(counters["instructions"])
        cycles_total = int(counters["cycles"])
        misses_total = int(counters["cacheMisses"])
        insns_per_op = insns_total / iters
        cycles_per_op = cycles_total / iters
        misses_per_1k = (misses_total * 1000.0) / iters
        ipc = insns_total / max(1, cycles_total)
        measured_cpi = cycles_total / max(1, insns_total)
        # Exact factorization: workSlopRatio * perOpSlopRatio == cycles_per_op / theory_cycles
        work_slop = insns_per_op / theory_insns
        per_op_slop = measured_cpi / theory_cpi
        roofline_ratio = cycles_per_op / theory_cycles
        # Derive deterministic ns/op at 4.0 GHz pinned reference clock
        ns_per_op_4ghz = cycles_per_op / 4.0
    else:
        # Offline fallback without Linux PMU: estimate from deterministic wall time @ 4.0 GHz equiv
        ns_per_op_4ghz = (wall_ms * 1e6) / iters
        cycles_per_op = ns_per_op_4ghz * 4.0
        insns_per_op = theory_insns
        insns_total = int(round(insns_per_op * iters))
        cycles_total = int(round(cycles_per_op * iters))
        misses_total = 0
        misses_per_1k = 0.0
        ipc = insns_per_op / max(1e-6, cycles_per_op)
        work_slop = bytes_per_op / max(1, theory_bytes)
        roofline_ratio = cycles_per_op / theory_cycles
        per_op_slop = roofline_ratio / max(1e-6, work_slop)

    return {
        "id": spec["id"],
        "title": spec["title"],
        "costModelRef": spec["costModelRef"],
        "workloadIds": list(spec["workloadIds"]),
        "iterations": iters,
        "checksum": checksum,
        "bytesTouchedPerOp": bytes_per_op,
        "theoryBytesPerOp": theory_bytes,
        "theoryMinInsnsPerOp": int(theory_insns),
        "theoryRooflineCyclesPerOp": round(theory_cycles, 2),
        "instructionsTotal": insns_total,
        "cyclesTotal": cycles_total,
        "cacheMissesTotal": misses_total,
        "instructionsPerOp": round(insns_per_op, 2),
        "cyclesPerOp": round(cycles_per_op, 2),
        "cacheMissesPer1kOps": round(misses_per_1k, 4),
        "ipc": round(ipc, 3),
        "nsPerOpAt4GHz": round(ns_per_op_4ghz, 2),
        "workSlopRatio": round(work_slop, 3),
        "perOpSlopRatio": round(per_op_slop, 3),
        "totalRooflineRatio": round(roofline_ratio, 3),
        "theoryNotes": spec["theoryNotes"],
    }


def calibrate(
    ssh_host: str | None,
    cpu_pin: int | None,
    iters_scale: float,
    arch_override: str | None,
    offline_local: bool,
) -> dict[str, Any]:
    """Run calibration and assemble hygiene-checked PMU calibration JSON payload."""
    if ssh_host and not offline_local:
        run_data = _run_remote_ssh(ssh_host, cpu_pin, iters_scale, arch_override)
    else:
        run_data = _run_local(iters_scale, arch_override, cpu_pin)

    cost_profiles = _load_cost_model_profiles()
    ref_prof = cost_profiles.get("Zen5_1T") or {
        "id": "Zen5_1T",
        "label": "AMD Zen 5 (1T core, AVX-512 VPCLMUL/GFNI)",
        "dramBandwidthGBs": 60,
        "l2SramBandwidthGBs": 960,
        "clmulGops": 1,
        "hashMBs": 3200,
    }

    kernels = run_data["kernels"]
    geo_work = 1.0
    geo_per_op = 1.0
    for k in kernels:
        geo_work *= max(0.01, float(k["workSlopRatio"]))
        geo_per_op *= max(0.01, float(k["perOpSlopRatio"]))
    n_k = max(1, len(kernels))
    geo_work = geo_work ** (1.0 / n_k)
    geo_per_op = geo_per_op ** (1.0 / n_k)

    payload: dict[str, Any] = {
        "schemaVersion": "1.0",
        "generatedAt": None,  # Deterministic output: zero wall-clock timestamps
        "archProfile": run_data["archProfile"],
        "mode": run_data["mode"],
        "hasHardwarePmu": run_data["hasHardwarePmu"],
        "cpuPinned": run_data["cpuPinned"],
        "cpuId": cpu_pin if run_data["cpuPinned"] else None,
        "compilerFlags": run_data["compilerFlags"],
        "c99Lines": len(BENCH_C99_SOURCE.strip().splitlines()),
        "costModelProfileRef": {
            "id": ref_prof.get("id", "Zen5_1T"),
            "label": ref_prof.get("label", ""),
            "dramBandwidthGBs": ref_prof.get("dramBandwidthGBs", 60),
            "l2SramBandwidthGBs": ref_prof.get("l2SramBandwidthGBs", 960),
            "clmulGops": ref_prof.get("clmulGops", 1),
            "hashMBs": ref_prof.get("hashMBs", 3200),
        },
        "summary": {
            "kernelCount": len(kernels),
            "geomeanWorkSlopRatio": round(geo_work, 3),
            "geomeanPerOpSlopRatio": round(geo_per_op, 3),
            "geomeanTotalRooflineRatio": round(geo_work * geo_per_op, 3),
            "identityCheck": "workSlopRatio * perOpSlopRatio == cyclesPerOp / theoryRooflineCyclesPerOp",
        },
        "kernels": kernels,
    }
    return payload


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Run deterministic Aurora PMU roofline calibration against Aurora.Core.CostModel."
    )
    parser.add_argument(
        "--ssh-host",
        default=os.environ.get("AURORA_BENCH_HOST"),
        help="Remote Linux SSH host alias for hardware `perf stat` capture (or set AURORA_BENCH_HOST).",
    )
    parser.add_argument(
        "--cpu",
        type=int,
        default=None,
        help="Optional Linux CPU core index for `taskset -c <cpu>` isolation.",
    )
    parser.add_argument(
        "--arch-profile",
        default=None,
        help="Explicit sanitized architecture profile label (e.g. x86_64-zen5-1c-pmu).",
    )
    parser.add_argument(
        "--iters-scale",
        type=float,
        default=1.0,
        help="Iteration multiplier for quick smoke runs (default 1.0).",
    )
    parser.add_argument(
        "--offline-local",
        action="store_true",
        help="Force local offline execution without SSH.",
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=DEFAULT_OUT,
        help="Output JSON path (default build/auroradoc/pmu_calibration.json).",
    )
    args = parser.parse_args(argv)

    payload = calibrate(
        ssh_host=args.ssh_host,
        cpu_pin=args.cpu,
        iters_scale=args.iters_scale,
        arch_override=args.arch_profile,
        offline_local=args.offline_local,
    )
    rendered = json.dumps(payload, indent=2, ensure_ascii=False) + "\n"
    leaks = scan_text_for_hygiene_leaks(rendered, str(args.out))
    if leaks:
        print("[FAIL] Hygiene leak detected in PMU calibration output:\n" + "\n".join(leaks), file=sys.stderr)
        return 1

    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(rendered, encoding="utf-8")
    sm = payload["summary"]
    print(
        f"[OK] Wrote {args.out} ({payload['archProfile']}, mode={payload['mode']}, "
        f"{sm['kernelCount']} kernels, geomean WorkSlop={sm['geomeanWorkSlopRatio']}x, "
        f"PerOpSlop={sm['geomeanPerOpSlopRatio']}x)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
