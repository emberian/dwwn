#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""Run on a Linux build host. Print a Markdown report to stdout."""
import os
import pathlib
import platform
import subprocess
import tempfile

P = 127 * 2**54 + 1
SEEDS = (1, 1117, 587)
SIZES = (16, 18, 20)
WINDOWS = (0, 4, 5)
EVENTS = ("instructions:u", "cycles:u", "cache-misses:u")
SOURCE = pathlib.Path(__file__).resolve().parents[1] / "c99/spliteq_svo_bench.c"
FLAGS = "-O3 -march=native -std=c99 -Wall -Wextra -Werror"


def oracle(m, seed):
    """Independently fold *both* factors and evaluate at 0,1,2 in Python."""
    def draw():
        nonlocal seed
        mask = 2**64 - 1
        seed ^= (seed << 13) & mask
        seed ^= seed >> 7
        seed ^= (seed << 17) & mask
        return seed

    n = 1 << m
    data = bytes(draw() & 255 for _ in range((n+1)//2))
    palette = (0, 1, 2, 3, 4, 6, 8, 12, 0, -1, -2, -3, -4, -6, -8, -12)
    q = [palette[(data[i//2] >> (4*(i % 2))) & 15] for i in range(n)]
    eq = [1]
    for _ in range(m):
        w = draw() % P
        eq = [z*f % P for f in (1-w, w) for z in eq]
    lines = []
    for _ in range(m):
        v0 = v1 = v2 = 0
        c = draw() % P
        for i in range(n//2):
            a, b = q[2*i], q[2*i+1]
            x, y = eq[2*i], eq[2*i+1]
            v0 += a*x
            v1 += b*y
            v2 += (2*b-a)*(2*y-x)
            q[i] = ((1-c)*a + c*b) % P
            eq[i] = ((1-c)*x + c*y) % P
        g2 = (v2 - 2*v1 + v0)//2
        lines.append(f"{v0 % P} {(v1-v0-g2) % P} {g2 % P}")
        n //= 2
    lines.append(str(q[0]*eq[0] % P))
    return ("\n".join(lines) + "\n").encode()


def run(binary, cpu, m, k, seed, expected, measure):
    cmd = [binary, str(m), str(k), str(seed)]
    if measure:
        cmd = ["taskset", "-c", str(cpu), "perf", "stat", "-x,", "--no-big-num",
               "-e", ",".join(EVENTS), "--"] + cmd
    result = subprocess.run(cmd, capture_output=True, env=dict(os.environ, LC_ALL="C"))
    errors = result.stderr.decode()
    if result.returncode or result.stdout != expected:
        raise RuntimeError(f"m={m} k={k} seed={seed}\n{errors}\n"
                           f"expected {expected!r}, got {result.stdout!r}")
    if not measure:
        return
    counts = {}
    heap = None
    for line in errors.splitlines():
        if line.startswith("HEAP "):
            heap = tuple(map(int, line.split()[1:]))
        row = line.split(",")
        if len(row) >= 5 and row[2] in EVENTS:
            if float(row[4]) != 100:
                raise RuntimeError(f"PMU counter multiplexed: {line}")
            counts[row[2]] = int(row[0])
    # At the measured sizes the first dense suffix table dominates all Eq scratch.
    q = 8 << (m-k)
    if heap != (q, q//2, q + q//2) or set(counts) != set(EVENTS):
        raise RuntimeError(errors)
    return tuple(counts[name] for name in EVENTS), heap


def collect(binary, cpu):
    subprocess.run(["gcc", *FLAGS.split(), str(SOURCE), "-o", binary], check=True)
    for m in range(7):
        for seed in (0, 1, 2**64-1):
            expected = oracle(m, seed)
            for k in range(min(m, 5)+1):
                run(binary, cpu, m, k, seed, expected, False)
    samples = {}
    for m in SIZES:
        for i, seed in enumerate(SEEDS):
            expected = oracle(m, seed)
            for k in WINDOWS[i:] + WINDOWS[:i]:
                samples[m, k, seed] = run(binary, cpu, m, k, seed, expected, True)
    return samples


def report(samples, cpu):
    model = next(line.split(":", 1)[1].strip()
                 for line in pathlib.Path("/proc/cpuinfo").read_text().splitlines()
                 if line.startswith("model name"))
    compiler = subprocess.check_output(["gcc", "--version"], text=True).splitlines()[0]
    print(f"""# Split equality and signed E2M1 sumcheck

All {len(samples)} measured transcripts matched byte for byte, including every power
coefficient and the final claim. An independent Python oracle folds Q and
the entire equality table separately, evaluates each polynomial at 0, 1 and
2, then interpolates. It also checked m = 0 through 6, all supported window
sizes at each m, and seeds 0, 1 and 2⁶⁴−1.

This C99 benchmark covers the linear relation eq(w, x) Q(x) over Fp61.
Q contains doubled E2M1 mantissas in OCP sign-bit order with no block scales.
The least significant coordinate and low nibble come first. Each packed
round scans the bytes once, accumulates one seven-bin histogram per low
prefix in each row with the right equality weights, and multiplies the
row sums by the left weights. Previous challenges fold the prefix totals.
One further packed pass builds Q at the cut. All dense rounds rebuild a
suffix equality table and fold Q in place. k = 0 expands Q before round 1.

## Measured ratios

Each ratio divides the sum of the three baseline counts by the sum at k.
A cycle ratio above 1 means fewer cycles. Cache events are machine-specific
and can vary with concurrent work.

| m | k | Instructions | Cycles | Cache misses |
|--:|--:|--:|--:|--:|""")
    for m in SIZES:
        totals = {k: tuple(map(sum, zip(*(samples[m, k, s][0] for s in SEEDS))))
                  for k in WINDOWS}
        for k in WINDOWS[1:]:
            ratios = " | ".join(f"{a/b:.3f}×" for a, b in zip(totals[0], totals[k]))
            print(f"| {m} | {k} | {ratios} |")

    print("""
## Peak table bytes

These are instrumented heap payload sizes. Live field bytes include Q and
all simultaneous equality tables. Packed input stays live throughout.
Allocator metadata, stack, code and I/O buffers are excluded. The fixed
stack arrays for 32 seven-bin histograms and 32 prefix totals occupy
2,048 bytes at source level. The last column projects Q alone to a 24-byte
field element. The PMU run used 8-byte Fp61.

| m | k | Packed | Q | Eq | Live field | With packed | Q at 24 B |
|--:|--:|--:|--:|--:|--:|--:|--:|""")
    for m in SIZES:
        for k in WINDOWS:
            q, eq, live = samples[m, k, SEEDS[0]][1]
            packed = 1 << (m-1)
            print(f"| {m} | {k} | {packed} | {q} | {eq} | {live} | {packed+live} | {3*q} |")
    print(f"""
At m = 25 a 24-byte Q table occupies 768 MiB initially and 384 MiB after
one fold. The four-fold cut gives 48 MiB (16× smaller than initial, 8×
smaller than round 1). The five-fold cut gives 24 MiB. Actual cache
residency depends on other live allocations and the hardware.

## Raw user-mode counters

{model}, Linux {platform.release()}, CPU {cpu}. {compiler}.
Reproduce on a Linux build host with `python3 tools/spliteq_svo_bench.py`.
The driver uses `{FLAGS}` and pins each run to the first allowed CPU.
It rotates the order of k across seeds. Each sample uses
`perf stat -x, --no-big-num -e {','.join(EVENTS)}` on one complete process,
including startup, xorshift64 input generation, proving and transcript output.
The oracle runs outside the counters.

| m | k | Seed | instructions:u | cycles:u | cache-misses:u |
|--:|--:|--:|--:|--:|--:|""")
    for (m, k, seed), (events, _) in sorted(samples.items()):
        print(f"| {m} | {k} | {seed} | " + " | ".join(map(str, events)) + " |")


if __name__ == "__main__":
    if platform.system() != "Linux":
        raise SystemExit("Run this benchmark on a Linux build host.")
    pin = min(os.sched_getaffinity(0))
    with tempfile.TemporaryDirectory() as directory:
        report(collect(str(pathlib.Path(directory) / "bench"), pin), pin)
