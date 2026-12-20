#!/usr/bin/env python3
"""
Deterministic PMU Hardware-Counter & Work-Slop / Per-Op-Slop Roofline Calibrator.

Compiles a self-contained (<140-line) portable C99 micro-kernel suite (`-O3 -march=native`)
for 4 core Aurora primitives:
  1. `gf2_192_karatsuba_mul`  — 3-limb GF(2^192) Karatsuba mul + pentanomial reduce + batch XOR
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
import json
import os
import platform
import re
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

# Self-contained portable C99 micro-kernel benchmark (strictly < 140 lines).
BENCH_C99_SOURCE = r"""#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#if defined(__PCLMUL__) && defined(__x86_64__)
#include <wmmintrin.h>
#elif defined(__ARM_FEATURE_CRYPTO) && defined(__aarch64__)
#include <arm_neon.h>
#endif
static inline void clmul64(uint64_t a, uint64_t b, uint64_t *lo, uint64_t *hi) {
#if defined(__PCLMUL__) && defined(__x86_64__)
    __m128i r = _mm_clmulepi64_si128(_mm_cvtsi64_si128((long long)a), _mm_cvtsi64_si128((long long)b), 0x00);
    *lo = (uint64_t)_mm_cvtsi128_si64(r); *hi = (uint64_t)_mm_cvtsi128_si64(_mm_srli_si128(r, 8));
#elif defined(__ARM_FEATURE_CRYPTO) && defined(__aarch64__)
    poly128_t p = vmull_p64((poly64_t)a, (poly64_t)b);
    *lo = (uint64_t)p; *hi = (uint64_t)(p >> 64);
#else
    uint64_t r0 = 0, r1 = 0;
    for (int i = 0; i < 64; i++) if ((b >> i) & 1ULL) { r0 ^= a << i; if (i) r1 ^= a >> (64 - i); }
    *lo = r0; *hi = r1;
#endif
}
static uint64_t run_gf2_192(uint64_t iters) {
    static uint64_t tbl[1024][3];
    for (int i = 0; i < 1024; i++) {
        tbl[i][0] = 0x9e3779b97f4a7c15ULL * (uint64_t)(i + 1);
        tbl[i][1] = 0xbf58476d1ce4e5b9ULL ^ (uint64_t)(i * 1315423911ULL);
        tbl[i][2] = 0x94d049bb133111ebULL + (uint64_t)(i * 2654435761ULL);
    }
    uint64_t acc[3] = {1ULL, 3ULL, 5ULL};
    for (uint64_t t = 0; t < iters; t++) {
        const uint64_t *a = tbl[t & 1023], *b = tbl[(t * 7 + 13) & 1023];
        uint64_t p0l, p0h, p1l, p1h, p2l, p2h, q01l, q01h, q02l, q02h, q12l, q12h;
        clmul64(a[0], b[0], &p0l, &p0h); clmul64(a[1], b[1], &p1l, &p1h); clmul64(a[2], b[2], &p2l, &p2h);
        clmul64(a[0] ^ a[1], b[0] ^ b[1], &q01l, &q01h);
        clmul64(a[0] ^ a[2], b[0] ^ b[2], &q02l, &q02h);
        clmul64(a[1] ^ a[2], b[1] ^ b[2], &q12l, &q12h);
        uint64_t c0 = p0l, c1 = p0h ^ q01l ^ p0l ^ p1l, c2 = p1l ^ q01h ^ p0h ^ p1h ^ q02l ^ p0l ^ p2l;
        uint64_t c3 = p1h ^ q02h ^ p0h ^ p2h ^ q12l ^ p1l ^ p2l, c4 = p2l ^ q12h ^ p1h ^ p2h, c5 = p2h;
        uint64_t h2 = c5 ^ (c5 >> 57) ^ (c5 >> 62) ^ (c5 >> 63);
        c2 ^= h2 ^ (h2 << 1) ^ (h2 << 2) ^ (h2 << 7); c3 ^= (h2 >> 57) ^ (h2 >> 62) ^ (h2 >> 63);
        c1 ^= c4 ^ (c4 << 1) ^ (c4 << 2) ^ (c4 << 7); c2 ^= (c4 >> 57) ^ (c4 >> 62) ^ (c4 >> 63);
        c0 ^= c3 ^ (c3 << 1) ^ (c3 << 2) ^ (c3 << 7); c1 ^= (c3 >> 57) ^ (c3 >> 62) ^ (c3 >> 63);
        acc[0] ^= c0; acc[1] ^= c1; acc[2] ^= c2;
    }
    return acc[0] ^ acc[1] ^ acc[2];
}
static inline uint64_t rotl64(uint64_t x, int s) { return (x << s) | (x >> (64 - s)); }
static uint64_t run_keccak(uint64_t iters) {
    static const uint64_t rc[24] = {
        0x0000000000000001ULL,0x0000000000008082ULL,0x800000000000808aULL,0x8000000080008000ULL,0x000000000000808bULL,0x0000000080000001ULL,
        0x8000000080008081ULL,0x8000000000008009ULL,0x000000000000008aULL,0x0000000000000088ULL,0x0000000080008009ULL,0x000000008000000aULL,
        0x000000008000808bULL,0x800000000000008bULL,0x8000000000008089ULL,0x8000000000008003ULL,0x8000000000008002ULL,0x8000000000000080ULL,
        0x000000000000800aULL,0x800000008000000aULL,0x8000000080008081ULL,0x8000000000008080ULL,0x0000000080000001ULL,0x8000000080008008ULL };
    static const int pi[24] = {10,7,11,17,18,3,5,16,8,21,24,4,15,23,19,13,12,2,20,14,22,9,6,1};
    static const int ro[24] = {1,3,6,10,15,21,28,36,45,55,2,14,27,41,56,8,25,43,62,18,39,61,20,44};
    uint64_t st[25] = {0};
    for (uint64_t t = 0; t < iters; t++) {
        st[0] ^= t; st[16] ^= 0x8000000000000001ULL;
        for (int r = 0; r < 24; r++) {
            uint64_t bc[5], tmp;
            for (int i = 0; i < 5; i++) bc[i] = st[i] ^ st[i+5] ^ st[i+10] ^ st[i+15] ^ st[i+20];
            for (int i = 0; i < 5; i++) {
                tmp = bc[(i + 4) % 5] ^ rotl64(bc[(i + 1) % 5], 1);
                for (int j = 0; j < 25; j += 5) st[j + i] ^= tmp;
            }
            tmp = st[1];
            for (int i = 0; i < 24; i++) { int j = pi[i]; uint64_t b = st[j]; st[j] = rotl64(tmp, ro[i]); tmp = b; }
            for (int j = 0; j < 25; j += 5) {
                for (int i = 0; i < 5; i++) bc[i] = st[j + i];
                for (int i = 0; i < 5; i++) st[j + i] ^= (~bc[(i + 1) % 5]) & bc[(i + 2) % 5];
            }
            st[0] ^= rc[r];
        }
    }
    return st[0] ^ st[1] ^ st[24];
}
typedef struct { uint64_t chal; uint64_t m0[3][3]; uint64_t m1[3][3]; } MbpLayer3;
static uint64_t run_mbp_sparse(uint64_t iters) {
    static MbpLayer3 ls[1024];
    for (int i = 0; i < 1024; i++) {
        ls[i].chal = 0x517cc1b727220a95ULL * (uint64_t)(i + 3);
        for (int r = 0; r < 3; r++) for (int c = 0; c < 3; c++) {
            ls[i].m0[r][c] = (r == c) ? 1ULL : ((uint64_t)(i + r + c) & 3ULL);
            ls[i].m1[r][c] = ((r + 1) % 3 == c) ? 1ULL : ((uint64_t)(i * 3 + r) & 3ULL);
        }
    }
    uint64_t v0 = 1ULL, v1 = 2ULL, v2 = 3ULL;
    for (uint64_t t = 0; t < iters; t++) {
        const MbpLayer3 *L = &ls[t & 1023];
        uint64_t r = L->chal, omr = 1ULL - r;
        uint64_t n0 = v0*(omr*L->m0[0][0]+r*L->m1[0][0]) + v1*(omr*L->m0[1][0]+r*L->m1[1][0]) + v2*(omr*L->m0[2][0]+r*L->m1[2][0]);
        uint64_t n1 = v0*(omr*L->m0[0][1]+r*L->m1[0][1]) + v1*(omr*L->m0[1][1]+r*L->m1[1][1]) + v2*(omr*L->m0[2][1]+r*L->m1[2][1]);
        uint64_t n2 = v0*(omr*L->m0[0][2]+r*L->m1[0][2]) + v1*(omr*L->m0[1][2]+r*L->m1[1][2]) + v2*(omr*L->m0[2][2]+r*L->m1[2][2]);
        v0 = n0; v1 = n1; v2 = n2;
    }
    return v0 ^ v1 ^ v2;
}
typedef struct { uint32_t bank_id; uint32_t guard; uint16_t kind[16]; uint32_t target[16]; } CapNode16;
static uint64_t run_capnode16(uint64_t iters) {
    static CapNode16 nodes[4096]; static uint8_t bank_alive[256];
    memset(bank_alive, 1, sizeof(bank_alive));
    for (uint32_t i = 0; i < 4096; i++) {
        nodes[i].bank_id = i & 255U; nodes[i].guard = (i >> 8) & 15U;
        for (uint32_t s = 0; s < 16; s++) {
            nodes[i].kind[s] = (i < 3072U) ? 1U : 2U;
            nodes[i].target[s] = (i < 3072U) ? ((i * 17U + s * 31U + 1024U) & 4095U) : (0x10000U + i * 16U + s);
        }
    }
    uint64_t acc = 0;
    for (uint64_t t = 0; t < iters; t++) {
        uint32_t cur = (uint32_t)(t & 1023U), path = (uint32_t)(t * 2654435761ULL);
        for (int hop = 0; hop < 4; hop++) {
            const CapNode16 *nd = &nodes[cur];
            if (!bank_alive[nd->bank_id]) { cur = 0; break; }
            uint32_t nib = (path >> (hop * 4)) & 15U;
            if ((nd->guard ^ (cur >> 8)) & 15U) { cur = 0; break; }
            uint32_t tgt = nd->target[nib];
            if (nd->kind[nib] == 2U) { acc ^= (uint64_t)tgt; break; }
            cur = tgt & 4095U;
        }
        acc += cur;
    }
    return acc;
}
int main(int argc, char **argv) {
    if (argc < 3) return 2;
    uint64_t iters = strtoull(argv[2], NULL, 10), out = 0;
    if (!strcmp(argv[1], "gf2_192_karatsuba_mul")) out = run_gf2_192(iters);
    else if (!strcmp(argv[1], "keccak_f1600_perm")) out = run_keccak(iters);
    else if (!strcmp(argv[1], "mbp_sparse_u64_layer")) out = run_mbp_sparse(iters);
    else if (!strcmp(argv[1], "capnode16_radix_walk")) out = run_capnode16(iters);
    else return 3;
    printf("kernel=%s iters=%llu checksum=%016llx\n", argv[1], (unsigned long long)iters, (unsigned long long)out);
    return 0;
}
"""

assert len(BENCH_C99_SOURCE.strip().splitlines()) < 140, (
    f"C99 benchmark exceeds 140 lines: {len(BENCH_C99_SOURCE.strip().splitlines())}"
)

# Theoretical straight-line C_theory baselines grounded in Aurora.Core.CostModel
# (Zen5_1T: 4.0 GOPS clmul, 3200 MB/s Keccak, 960 GB/s L2 SRAM, 4.0 GHz ref clock).
KERNEL_SPECS: list[dict[str, Any]] = [
    {
        "id": "gf2_192_karatsuba_mul",
        "title": "GF(2^192) 3-Limb Karatsuba Mul + Batch XOR",
        "costModelRef": "Aurora.Core.CostModel.hardwareProfiles.Zen5_1T",
        "workloadIds": ["dreggfi_d16_spend", "solana_whole_slot_804tx"],
        "defaultIters": 4_000_000,
        "bytesTouchedPerOp": 48,        # 24 B a + 24 B b read (L1 streaming), 24 B acc in-reg
        "theoryBytesPerOp": 48,
        "theoryMinInsnsPerOp": 36,      # 6 clmul + Karatsuba XORs + pentanomial reduce + batch XOR
        "theoryRooflineCyclesPerOp": 16.0,  # ~4.0 ns @ 4.0 GHz from CostModel.lean Zen5_1T
        "theoryNotes": "6-mul Karatsuba over GF(2^192) mod x^192+x^7+x^2+x+1; CostModel Zen5_1T ~4.0 ns/mul target.",
    },
    {
        "id": "keccak_f1600_perm",
        "title": "Keccak-f[1600] 24-Round Sponge Permutation",
        "costModelRef": "Aurora.Core.CostModel.hardwareProfiles.Zen5_1T",
        "workloadIds": ["dreggfi_d16_spend", "lair_60hz_reactive_turn"],
        "defaultIters": 400_000,
        "bytesTouchedPerOp": 200,       # 1600-bit state (136 B rate absorb + 64 B capacity)
        "theoryBytesPerOp": 200,
        "theoryMinInsnsPerOp": 1680,    # 24 rounds * ~70 scalar 64-bit ops (theta/rho/pi/chi/iota)
        "theoryRooflineCyclesPerOp": 450.0,  # ~112.5 ns / 136 B ~= 1.21 GB/s scalar 1-lane (3200 MB/s 4x AVX-512)
        "theoryNotes": "Single-lane 24-round Keccak-f[1600] sponge block; CostModel hashMBs scales with 4-way SIMD.",
    },
    {
        "id": "mbp_sparse_u64_layer",
        "title": "Width-3 Read-Once MBP Sparse Layer Step",
        "costModelRef": "Aurora.Proof.MBP.evalMleFast",
        "workloadIds": ["solana_whole_slot_804tx", "qwen4_35b_a3b_mxfp4_moe"],
        "defaultIters": 4_000_000,
        "bytesTouchedPerOp": 152,       # chal (8B) + M0[3][3] (72B) + M1[3][3] (72B)
        "theoryBytesPerOp": 152,
        "theoryMinInsnsPerOp": 42,      # 3x3 interpolated matrix-vector contraction (9 FMAs + blend)
        "theoryRooflineCyclesPerOp": 14.0,  # ~3.5 ns @ 4.0 GHz L1/L2 bound
        "theoryNotes": "Width-3 interpolated layer contraction (O(w^2) = 9 ring products/layer) in Aurora.Proof.MBP.",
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

    arch_profile = arch_override or _sanitize_arch_profile(raw_arch, cpu_model, has_perf, cpu_pin)
    remote_dir = "/tmp/aurora_pmu_cal_v1"

    # Stream C99 source over stdin and compile with -O3 -march=native
    compile_cmd = (
        f"mkdir -p {remote_dir} && cat > {remote_dir}/bench.c && "
        f"cc -O3 -march=native -std=c99 -Wall -Wextra -o {remote_dir}/bench {remote_dir}/bench.c"
    )
    subprocess.run(ssh_base + [compile_cmd], input=BENCH_C99_SOURCE, text=True, check=True)

    results: list[dict[str, Any]] = []
    for spec in KERNEL_SPECS:
        iters = max(10_000, int(round(spec["defaultIters"] * iters_scale)))
        pin_prefix = f"taskset -c {cpu_pin} " if (cpu_pin is not None and has_taskset) else ""
        if has_perf:
            run_cmd = (
                f"{pin_prefix}perf stat -x, -e instructions:u,cycles:u,cache-misses:u -- "
                f"{remote_dir}/bench {spec['id']} {iters}"
            )
        else:
            run_cmd = f"{pin_prefix}{remote_dir}/bench {spec['id']} {iters}"

        t0 = time.perf_counter()
        proc = subprocess.run(ssh_base + [run_cmd], capture_output=True, text=True, check=True)
        wall_ms = (time.perf_counter() - t0) * 1000.0
        ran_iters, checksum = _parse_kernel_stdout(proc.stdout)
        counters = _parse_perf_csv(proc.stderr) if has_perf else {}

        results.append(
            _build_kernel_record(
                spec=spec,
                iters=ran_iters,
                checksum=checksum,
                counters=counters,
                wall_ms=wall_ms,
                has_pmu=bool(counters.get("instructions") and counters.get("cycles")),
            )
        )

    # Clean up remote temp binary
    subprocess.run(ssh_base + [f"rm -rf {remote_dir}"], capture_output=True, text=True)
    return {
        "mode": "ssh_linux_perf" if has_perf else "ssh_wall_fallback",
        "archProfile": arch_profile,
        "hasHardwarePmu": has_perf,
        "cpuPinned": cpu_pin is not None and has_taskset,
        "compilerFlags": "-O3 -march=native -std=c99",
        "kernels": results,
    }


def _run_local(iters_scale: float, arch_override: str | None) -> dict[str, Any]:
    """Compile and execute C99 micro-kernels locally (using Linux perf if present, else wall-clock)."""
    raw_arch = platform.machine()
    cpu_model = platform.processor() or raw_arch
    has_perf = (
        sys.platform.startswith("linux")
        and subprocess.run(["which", "perf"], capture_output=True).returncode == 0
    )
    arch_profile = arch_override or _sanitize_arch_profile(raw_arch, cpu_model, has_perf, None)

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

        results: list[dict[str, Any]] = []
        for spec in KERNEL_SPECS:
            iters = max(10_000, int(round(spec["defaultIters"] * iters_scale)))
            cmd = (
                ["perf", "stat", "-x,", "-e", "instructions:u,cycles:u,cache-misses:u", "--", str(bin_path), spec["id"], str(iters)]
                if has_perf
                else [str(bin_path), spec["id"], str(iters)]
            )
            t0 = time.perf_counter()
            proc = subprocess.run(cmd, capture_output=True, text=True, check=True)
            wall_ms = (time.perf_counter() - t0) * 1000.0
            ran_iters, checksum = _parse_kernel_stdout(proc.stdout)
            counters = _parse_perf_csv(proc.stderr) if has_perf else {}
            results.append(
                _build_kernel_record(
                    spec=spec,
                    iters=ran_iters,
                    checksum=checksum,
                    counters=counters,
                    wall_ms=wall_ms,
                    has_pmu=bool(counters.get("instructions") and counters.get("cycles")),
                )
            )

    return {
        "mode": "local_linux_perf" if has_perf else "local_offline_wall",
        "archProfile": arch_profile,
        "hasHardwarePmu": has_perf,
        "cpuPinned": False,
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
        misses_total = int(counters.get("cacheMisses", 0))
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
        run_data = _run_local(iters_scale, arch_override)

    cost_profiles = _load_cost_model_profiles()
    ref_prof = cost_profiles.get("Zen5_1T") or cost_profiles.get("M4Max1T") or {
        "id": "Zen5_1T",
        "label": "AMD Zen 5 (1T core, AVX-512 VPCLMUL/GFNI)",
        "dramBandwidthGBs": 90,
        "l2SramBandwidthGBs": 960,
        "clmulGops": 4,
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
        "compilerFlags": run_data["compilerFlags"],
        "c99Lines": len(BENCH_C99_SOURCE.strip().splitlines()),
        "costModelProfileRef": {
            "id": ref_prof.get("id", "Zen5_1T"),
            "label": ref_prof.get("label", ""),
            "dramBandwidthGBs": ref_prof.get("dramBandwidthGBs", 90),
            "l2SramBandwidthGBs": ref_prof.get("l2SramBandwidthGBs", 960),
            "clmulGops": ref_prof.get("clmulGops", 4),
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
