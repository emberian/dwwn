#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""Measure the phase boundaries of aurora-bench on Linux with perf, timers or Callgrind.

Run from the repository root after building aurora-bench. In perf mode each READY and
DONE is a barrier. The child flushes its line, then waits for "go". A fresh
counter set attaches to the blocked child for each measurement. This avoids
subtracting whole-process counters to estimate a small verifier cost.
"""
import argparse
import contextlib
from functools import partial
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import select
import signal
from statistics import median
import subprocess
import sys
from tempfile import NamedTemporaryFile, TemporaryDirectory

EVENTS = ("instructions:u", "cycles:u", "cache-misses:u")
PHASES = ("commit-gentle", "prove-gentle", "verify-gentle",
          "commit-lift", "prove-lift", "verify-lift", "prove-full")


def parse_counts(log):
    counts = {}
    for line in log.splitlines():
        row = line.split(",")
        if len(row) >= 5 and row[2] in EVENTS:
            if row[2] in counts or not row[0].isdigit() or float(row[4]) != 100:
                raise RuntimeError(f"Missing, duplicate or multiplexed PMU event\n{log}")
            counts[row[2]] = int(row[0])
    if counts.keys() != set(EVENTS) or not all(counts[k] for k in EVENTS[:2]):
        raise RuntimeError(f"Incomplete PMU counts\n{log}")
    return counts


def gate(write_fd, ack_fd, command):
    os.write(write_fd, command + b"\n")
    # Some perf versions terminate the acknowledgement with a NUL.
    if not select.select([ack_fd], [], [], 10)[0] or os.read(ack_fd, 32).strip(b"\0") != b"ack\n":
        raise RuntimeError(f"perf did not acknowledge {command!r}")


def expect(proc, line):
    actual = proc.stdout.readline().strip()
    if actual != line:
        raise RuntimeError(f"Expected {line!r}, got {actual!r}")


def resume(proc):
    proc.stdin.write("go\n")
    proc.stdin.flush()


def measure(proc, phase):
    expect(proc, f"READY {phase}")
    with contextlib.ExitStack() as stack:
        control, send = os.pipe()
        recv, ack = os.pipe()
        stack.callback(os.close, send)
        stack.callback(os.close, recv)
        try:
            perf = subprocess.Popen(
                ["perf", "stat", "-D", "-1", "--control", f"fd:{control},{ack}",
                 "-x,", "--no-big-num", "-e", ",".join(EVENTS), "-p", str(proc.pid)],
                pass_fds=(control, ack), stderr=subprocess.PIPE, text=True,
                env=dict(os.environ, LC_ALL="C"))
        finally:
            os.close(control)
            os.close(ack)
        try:
            gate(send, recv, b"enable")
            resume(proc)
            expect(proc, f"DONE {phase} 0 true")
            gate(send, recv, b"disable")
        finally:
            # Finish only our perf stat process. The benchmark remains blocked.
            perf.send_signal(signal.SIGINT)
            try:
                _, log = perf.communicate(timeout=10)
            except subprocess.TimeoutExpired:
                perf.kill()
                perf.wait()
                raise
            if perf.returncode not in (0, -signal.SIGINT, 128 + signal.SIGINT):
                raise RuntimeError(f"perf failed on {phase}\n{log}")
        counts = parse_counts(log)
        resume(proc)
        return counts


def trial(args, m):
    cmd = ["taskset", "-c", str(args.cpu), args.binary, "--pmu",
           str(m), str(args.queries), str(args.verify_reps)]
    with subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) as proc:
        try:
            counts = {phase: measure(proc, phase) for phase in PHASES}
            result = proc.stdout.readline().split()
            if len(result) != 4 or result[0] != "RESULT" or result[3] != "true":
                raise RuntimeError(f"Failed verification or unexpected bench result {result!r}")
            sizes = [int(x) for x in result[1:3]]
            if min(sizes) <= 0 or proc.stdout.read().strip() or proc.wait():
                raise RuntimeError(f"Invalid benchmark output for m={m}")
            return {"bytes": sizes, "counts": counts}
        finally:
            if proc.poll() is None:
                proc.kill()


def report(args, data):
    samples = data["trials"]
    model = data["model"]
    version = subprocess.check_output(["perf", "version"], text=True).strip()
    summary = []
    details = []
    for m, trials in samples.items():
        gentle, lift = trials[0]["bytes"]
        if any(t["bytes"] != [gentle, lift] for t in trials):
            raise RuntimeError(f"Proof sizes changed between trials at m={m}")
        counts = {}
        for phase in PHASES:
            n = args.verify_reps if phase.startswith("verify-") else 1
            values = [median(t["counts"][phase][event] for t in trials) / n for event in EVENTS]
            counts[phase] = values
            details.append(f"| {m} | {phase} | " + " | ".join(f"{v:,.0f}" for v in values) + " |")

        def ratio(a, b):
            return " / ".join(f"{x/y:.2f}×" for x, y in zip(counts[a][:2], counts[b][:2]))

        summary.append(f"| {m} | {1 << m:,} | {gentle:,} | {lift:,} | "
                       f"{ratio('prove-gentle', 'prove-lift')} | "
                       f"{ratio('prove-gentle', 'verify-gentle')} | "
                       f"{ratio('prove-lift', 'verify-lift')} | "
                       f"{ratio('prove-full', 'verify-gentle')} |")

    return f"""# GentleWHIR and LiftWHIR scaling

Both verifiers accepted at every size. Each run requested {args.queries} queries per stage,
up to four folds per stage and eight interleaved rows for LiftWHIR.
The query count is a benchmark parameter and carries no security-level claim.

## Proof sizes and work ratios

Each cell with two ratios gives **instructions / cycles**. Ratios divide
the median cost of the first operation by that of the second. The online
comparison excludes initial commitment on both sides. The full GentleWHIR
prover includes commitment.

| m | Elements | Gentle bytes | Lift bytes | Gentle online / Lift online | Gentle online / verify | Lift online / verify | Gentle full / verify |
|--:|--:|--:|--:|--:|--:|--:|--:|
{chr(10).join(summary)}

## Median counters per operation

{model}, Linux {platform.release()}, CPU {args.cpu}, {version}.
Each size ran in {args.repeat} fresh processes. Each verifier ran {args.verify_reps} times
per process and its counters were divided by that number before rounding.
Each commitment and proof ran once per process. The benchmark reports proof
lengths in bytes after the measured phases.

The driver attached `perf stat -p PID -D -1 --control` to the waiting benchmark
at each phase. It enabled counting before release and disabled it at the next
barrier. Counts include the benchmark's two short barrier operations. Process
startup, input preparation and the driver's own work are excluded. All three
events ran without multiplexing. Shared system load can affect cycles and misses.

| m | Phase | instructions:u | cycles:u | cache-misses:u |
|--:|:--|--:|--:|--:|
{chr(10).join(details)}

## Reproduce on Linux

Build `aurora-bench`, then run from the repository root on an available CPU.

```sh
python3 tools/scalable_whir_bench.py --m {' '.join(map(str, samples))} --queries {args.queries} --repeat {args.repeat} --verify-reps {args.verify_reps} --cpu {args.cpu}
```
"""


def timed_trial(args, m, prefix=()):
    """Use the executable's internal monotonic timers, outside all perf gates."""
    result = subprocess.run(
        ["taskset", "-c", str(args.cpu), *prefix, args.binary, "--m", str(m), "--queries", str(args.queries)],
        check=True, stdout=subprocess.PIPE, text=True)
    phases = re.findall(r"^  (\S+) (\d+) µs$", result.stdout, flags=re.MULTILINE)
    counts = {name: int(value) for name, value in phases}
    sizes = re.search(r"GentleWHIR (\d+) bytes, LiftWHIR (\d+) bytes", result.stdout)
    if (tuple(name for name, _ in phases) != PHASES or not sizes or min(counts.values()) <= 0 or
            min(map(int, sizes.groups())) <= 0 or
            f"m={m} N={1 << m} q={args.queries}\n" not in result.stdout or
            "Both proofs accepted." not in result.stdout or
            (m == 10 and "Packed jagged claim verified" not in result.stdout)):
        raise RuntimeError(f"Incomplete benchmark output at m={m}\n{result.stdout}")
    return {"bytes": list(map(int, sizes.groups())), "microseconds": counts}


def measure_symbol(binary):
    # The compiler may mangle the module prefix. Ambiguity or inlining
    # invalidates attribution, so never fall back to whole-process counts.
    symbols = subprocess.check_output(["nm", "--defined-only", binary], text=True)
    matches = re.findall(r" [tT] (\S*WhirBench_measure___redArg)$", symbols, re.M)
    if len(matches) != 1:
        raise RuntimeError("Expected one unstripped WhirBench.measure function")
    return matches[0]


def read_dumps(base, symbol):
    """Require exactly one ordered measurement per phase, with no tail activity."""
    def summary(path, part):
        header = path.read_text().splitlines()
        counts = [line[9:] for line in header if line.startswith("summary: ")]
        if ("events: Ir" not in header or f"part: {part}" not in header or
                len(counts) != 1 or not counts[0].isdigit() or
                (path != base and f"desc: Trigger: --dump-after={symbol}" not in header)):
            raise RuntimeError(f"Invalid Callgrind measurement in {path.name}")
        return int(counts[0])

    dumps = [base.with_suffix(f".{i}") for i in range(1, len(PHASES) + 1)]
    if set(base.parent.glob(f"{base.name}.*")) != set(dumps):
        raise RuntimeError("Mismatch between Callgrind dumps and benchmark phases")
    values = [summary(path, i) for i, path in enumerate(dumps, 1)]
    if min(values) <= 0 or summary(base, len(PHASES) + 1) != 0:
        raise RuntimeError("Empty phase or nonzero Callgrind tail")
    return dict(zip(PHASES, values))


def instruction_trial(args, m, symbol):
    with TemporaryDirectory() as tmp:
        base = Path(tmp) / "dumps"
        run = timed_trial(args, m, ["valgrind", "--quiet", "--tool=callgrind",
            "--collect-atstart=no", f"--toggle-collect={symbol}", f"--dump-after={symbol}",
            f"--callgrind-out-file={base}"])
        return {"bytes": run["bytes"], "Ir": read_dumps(base, symbol)}


def metric_table(data, key):
    lines = ["| m | Gentle commit | Gentle online | Gentle verify | Lift commit | Lift online | Lift verify | Gentle full |",
             "|--:|--:|--:|--:|--:|--:|--:|--:|"]
    for m, runs in data["trials"].items():
        values = [median(run[key][p] for run in runs) for p in PHASES]
        lines.append(f"| {m} | " + " | ".join(f"{t:,}" for t in values) + " |")
    return "\n".join(lines)


def comparison_table(data, before, key):
    if any(data[k] != before[k] for k in ("queries", "cpu", "model", "repeat", "requested", "tool")):
        raise ValueError("Use matching trial parameters, tool and CPU for comparisons")
    lines = ["| m | Phase | Before | After | Before / after |", "|--:|:--|--:|--:|--:|"]
    for m, runs in data["trials"].items():
        prior = before["trials"][str(m)]
        if len(runs) != data["repeat"] or len(prior) != before["repeat"]:
            raise ValueError(f"Incomplete comparison at m={m}")
        for p in ("prove-gentle", "prove-lift", "verify-gentle", "verify-lift"):
            old, new = (median(r[key][p] for r in trials) for trials in (prior, runs))
            lines.append(f"| {m} | {p} | {old:,} | {new:,} | {old/new:.2f}× |")
    return "\n".join(lines)


def phase_report(args, data):
    samples = data["trials"]
    rows = []
    key, mode = ("Ir", "callgrind") if args.callgrind else ("microseconds", "timings")
    for m, runs in samples.items():
        gb, lb = runs[0]["bytes"]
        if any(run["bytes"] != [gb, lb] for run in runs):
            raise RuntimeError(f"Proof sizes changed between trials at m={m}")
        t = {p: median(run[key][p] for run in runs) for p in PHASES}
        g, l = t["prove-gentle"], t["prove-lift"]
        rows.append(f"| {m} | {1 << int(m):,} | {gb:,} | {lb:,} | {g/l:.2f}× | "
                    f"{g/t['verify-gentle']:.2f}× | {l/t['verify-lift']:.2f}× | "
                    f"{t['prove-full']/t['verify-gentle']:.2f}× |")
    unit = "Callgrind instruction references (Ir)" if args.callgrind else "elapsed time (µs)"
    note = ("Each count includes one call to the measurement function, including timer and "
            "result handling. Instrumented times are discarded." if args.callgrind else
            "Monotonic timers exclude input setup, serialization and tamper checks. "
            "Shared load can affect these times.")
    text = f"""# GentleWHIR and LiftWHIR scaling

Both verifiers accepted at every size. Tamper and domain checks passed.
Each run requested {args.queries} queries per stage. The benchmark does not establish a security level.
Online proving excludes the initial commitment. Full GentleWHIR includes it.

## Wire sizes and cost ratios

| m | Elements | Gentle bytes | Lift bytes | Gentle online / Lift online | Gentle online / verify | Lift online / verify | Gentle full / verify |
|--:|--:|--:|--:|--:|--:|--:|--:|
{chr(10).join(rows)}

## Median {unit}

{metric_table(data, key)}

Each size ran in {args.repeat} fresh {"process" if args.repeat == 1 else "processes"} on CPU {args.cpu} of
{data['model']}, Linux {platform.release()}. {note}
"""
    if args.baseline:
        table = comparison_table(data, json.loads(args.baseline.read_text()), key)
        text += f"""
## Change in median {unit}

Ratios above 1 indicate lower cost in the current build.

{table}
"""
    return text + f"""
## Reproduce

```sh
python3 tools/scalable_whir_bench.py --{mode} --m {' '.join(map(str, samples))} --queries {args.queries} --repeat {args.repeat} --cpu {args.cpu}
```
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", default=".lake/build/bin/aurora-bench")
    parser.add_argument("--m", nargs="+", type=int, default=[10, 12, 14, 16], choices=range(10, 19))
    parser.add_argument("--queries", type=int, default=256,
                        help="Requested queries per stage, capped at the row count (default 256)")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--callgrind", action="store_true", help="Count instrumented user instructions")
    parser.add_argument("--baseline", type=Path, help="Matching --timings or --callgrind JSON for comparison")
    mode.add_argument("--timings", action="store_true", help="Use monotonic CLI timings without PMU access")
    parser.add_argument("--repeat", type=int, help="Trials per size (default 1 for Callgrind, else 3)")
    parser.add_argument("--verify-reps", type=int, default=8)
    parser.add_argument("--cpu", type=int, help="CPU index (default first allowed CPU)")
    parser.add_argument("--out", type=Path, help="Markdown report (default stdout)")
    parser.add_argument("--json", type=Path, help="Also write raw phase counters and proof sizes")
    args = parser.parse_args()
    if platform.system() != "Linux":
        parser.error("Run on a Linux host")
    if args.repeat is None:
        args.repeat = 1 if args.callgrind else 3
    if args.baseline and not (args.callgrind or args.timings):
        parser.error("--baseline requires --timings or --callgrind")
    paths = [p.resolve() for p in (args.baseline, args.out, args.json, Path(args.binary)) if p]
    if len(paths) != len(set(paths)):
        parser.error("Use distinct files for the binary, baseline, Markdown and JSON")
    allowed = os.sched_getaffinity(0)
    if args.cpu is None:
        args.cpu = min(allowed)
    if args.cpu not in allowed:
        parser.error("CPU outside current affinity")
    if args.queries > 65536:
        parser.error("Query count exceeds the CLI maximum of 65536")
    if min(args.repeat, args.verify_reps, args.queries) < 1:
        parser.error("Repetitions and query count must be positive")
    samples = {}
    model = next((line.split(":", 1)[1].strip()
                  for line in Path("/proc/cpuinfo").read_text().splitlines()
                  if line.startswith("model name")), platform.machine())
    data = {"queries": args.queries, "verify_reps": 1 if args.timings or args.callgrind else args.verify_reps,
            "cpu": args.cpu, "model": model, "requested": args.m, "repeat": args.repeat, "trials": samples,
            "binary_sha256": hashlib.sha256(Path(args.binary).read_bytes()).hexdigest(),
            "tool": "timings" if args.timings else "perf"}
    run = timed_trial if args.timings else trial
    if args.callgrind:
        data["tool"] = subprocess.check_output(["valgrind", "--version"], text=True).strip() + "/callgrind"
        data["symbol"] = measure_symbol(args.binary)
        run = partial(instruction_trial, symbol=data["symbol"])

    for m in dict.fromkeys(args.m):
        print(f"Measuring m={m}, q={args.queries}", file=sys.stderr, flush=True)
        samples[m] = []
        for _ in range(args.repeat):
            samples[m].append(run(args, m))
            if hashlib.sha256(Path(args.binary).read_bytes()).hexdigest() != data["binary_sha256"]:
                raise RuntimeError("Benchmark binary changed during measurement")
            if args.json:
                args.json.parent.mkdir(parents=True, exist_ok=True)
                with NamedTemporaryFile(mode="w", dir=args.json.parent, delete=False) as temp:
                    temp.write(json.dumps(data, indent=2) + "\n")
                Path(temp.name).replace(args.json)
    text = (phase_report if args.timings or args.callgrind else report)(args, data)
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(text)
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
