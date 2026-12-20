#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""Build, check, and measure the C loop kernels on Linux x86-64."""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import platform
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory

SOURCE = Path(__file__).resolve().parents[1] / "c99/aurora_simd_mimd_engine.c"
FLAGS = "-std=c99 -O3 -march=native -mpclmul -mavx2 -pthread -Wall -Wextra -Werror"
SANITIZE = "-O1 -g -fno-omit-frame-pointer -fsanitize=address,undefined -fno-sanitize-recover=all"
EVENTS = ("instructions:u", "cycles:u")
SIZES = {1: [2**16, 2**18, 2**20], 2: [2**14, 2**16], 3: [1_000_000]}
KERNELS = {1: "GF(2¹⁹²) fold and Gruen accumulation", 2: "Keccak Merkle commitment",
           3: "Guarded memory scan over 64 programs"}
THREADS = (1, 4, 8, 16, 24)


# Print one decimal word per line, including every internal heap node.
# Import the implementations used by the interpreter as well as their public APIs.
ORACLE = r"""
import Aurora.Exec.SimdMimdIsaFastpath
open Aurora.Exec.LoopOpt Aurora.Exec.FieldsSoA Aurora.Exec.KeccakDuplexMerkle

def word (i : Nat) := UInt64.ofNat (i+1) * 0x9e3779b97f4a7c15
def triple (s i : Nat) : GF192Word :=
  ⟨word (s+3*i), word (s+3*i+1), word (s+3*i+2)⟩
def emitGF (a : GF192Word) : IO Unit := do
  for x in [a.w0,a.w1,a.w2] do IO.println x

#eval do
  let c := auroraLoopOptSimdMimdContract
  let t := soa3OfWords ((Array.range 11).map (triple 0))
  let r := triple 77 0
  let (out, g0, g2) := c.fusedFoldAndGruen t r (triple 33) (triple 55)
  unless tiledGruen t r (triple 33) (triple 55) 2 = (g0,g2) do
    throw (IO.userError "tile mismatch")
  let weights := soa3OfWords ((Array.range 5).map (triple 33))
  unless c.soa3DotSimd4 weights (c.soa3FoldLayerSimd4 t r) = g0 do
    throw (IO.userError "folded dot mismatch")
  for i in [0:soa3Size out] do emitGF (soa3Get out i)
  emitGF g0
  emitGF g2
  let payload := fun i => #[word (4*i), word (4*i+1), word (4*i+2), word (4*i+3)]
  let batches := (List.range 4).map fun j =>
    let i := 4*j
    Vec4.mk (payload i) (payload (i+1)) (payload (i+2)) (payload (i+3))
  let tree := commitLeafPackets c batches
  let leaves := (Array.range 16).map fun i => keccakLeafHash256 (payload i)
  unless (buildMerkleTree256 (merkleSubtreeRoots256 leaves 4 2)).root = tree.root do
    throw (IO.userError "Merkle frontier mismatch")
  for d in tree.nodes.toList.drop 1 do
    for x in [d.w0,d.w1,d.w2,d.w3] do IO.println x
  let mem := (Array.range 14).map word
  for i in [0:16] do
    let regs := Vec4.mk (word (4*i+1)) (word (4*i+2)) (word (4*i+3)) (word (4*i+4))
    let some v := hoistedWindowScan4 13 0x400000008 mem regs
      | throw (IO.userError "unexpected fault")
    for x in [v.l0,v.l1,v.l2,v.l3] do IO.println x

def checksum (d w : UInt64) := (d ^^^ w) * 1099511628211
def gfChecksum (d : UInt64) (x : GF192Word) := checksum (checksum (checksum d x.w0) x.w1) x.w2

-- Two tiles, a scalar epilogue and an unpaired input row.
#eval do
  let n := 2051
  let t := soa3OfWords ((Array.range n).map (triple 0))
  let (out, a, b) := unfusedFoldThenGruen t (triple (7*n) 0) (triple (3*n)) (triple (5*n))
  let d := (soa3ToWords out).foldl gfChecksum 0
  IO.println (gfChecksum (gfChecksum d a) b)

-- Eight leaves in each of four subtrees exercise packed parent hashing.
#eval do
  let leaves := (Array.range 32).map fun i =>
    keccakLeafHash256 #[word (4*i), word (4*i+1), word (4*i+2), word (4*i+3)]
  let tree := buildMerkleTree256 leaves
  let step (d : UInt64) (h : Aurora.Prelude.Hash256) := [h.w0,h.w1,h.w2,h.w3].foldl checksum d
  IO.println ((tree.nodes.toList.drop 1).foldl step 0)
"""


def crosscheck():
    """Compare every native output word with the executable proofs."""
    with TemporaryDirectory() as tmp:
        binary = Path(tmp) / "engine"
        subprocess.run(["gcc", *FLAGS.split(), str(SOURCE), "-o", binary], check=True)
        actual = subprocess.check_output([binary, "vectors"], text=True).splitlines()
        lean = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=SOURCE.parents[1],
                              input=ORACLE, text=True, stdout=subprocess.PIPE)
        if lean.returncode:
            raise RuntimeError(lean.stdout)
        expected = lean.stdout.splitlines()
        if len(actual) != 209 or len(expected) != len(actual) + 2:
            raise ValueError(f"Expected 209 words and two Lean checksums, got {len(actual)} C and {len(expected)} Lean")
        for i, (a, b) in enumerate(zip(actual, expected)):
            if a != b:
                raise ValueError(f"Word {i}: C returned {a}, Lean returned {b}")
        for (k, n), reference in zip([(1, 2051), (2, 32)], expected[-2:]):
            result = sample(binary, (k, n, 3, 4), 1, None)
            if int(result["digest"], 16) != int(reference):
                raise ValueError(f"Checksum mismatch for kernel {k}, N={n}")
    print("Lean and T3 agree on 21 field words, 124 heap words, 64 registers and two larger checksums.")


def cases():
    for k, sizes in SIZES.items():
        for size in sizes:
            tiers = [0, 2, 3] if k == 2 else [0, 1, 2, 3]
            for tier in tiers:
                for threads in THREADS if tier == 3 else (1,):
                    yield k, size, tier, threads


def repetitions(k, size, tier):
    if k == 1:
        return 1 if tier < 2 else 2**21 // size
    if k == 2:
        return 2**17 // size
    return 2


def counts(log):
    totals = {}
    for line in log.splitlines():
        row = line.split(",")
        if len(row) >= 5 and row[2] in EVENTS:
            if row[2] in totals or not row[0].isdigit() or float(row[4]) != 100:
                raise RuntimeError(f"Invalid or multiplexed PMU event\n{log}")
            totals[row[2]] = int(row[0])
    if set(totals) != set(EVENTS) or min(totals.values()) <= 0:
        raise RuntimeError(f"Missing PMU event\n{log}")
    return totals


def sample(binary, case, reps, fifo):
    cmd = [str(binary), "bench", *map(str, case), str(reps)]
    env = dict(os.environ, LC_ALL="C")
    env.pop("AURORA_PERF_CTL", None)
    env.pop("AURORA_PERF_ACK", None)
    if fifo:
        ctl, ack = fifo
        env.update(AURORA_PERF_CTL=str(ctl), AURORA_PERF_ACK=str(ack))
        cmd = ["perf", "stat", "--delay=-1", f"--control=fifo:{ctl},{ack}",
               "-x,", "--no-big-num", "-e", ",".join(EVENTS), "--", *cmd]
    result = subprocess.run(cmd, env=env, text=True, capture_output=True, timeout=120)
    if result.returncode:
        raise RuntimeError(f"Benchmark {case} failed\n{result.stderr}\n{result.stdout}")
    trial = json.loads(result.stdout)
    if not math.isfinite(trial["seconds"]) or trial["seconds"] <= 0 or not trial["digest"]:
        raise ValueError(f"Invalid benchmark output for {case}: {trial}")
    if fifo:
        trial.update(counts(result.stderr))
    return trial


def check_digests(rows, seen):
    for row in rows:
        k, n, tier, threads = row["case"]
        for trial in row["trials"]:
            digest = trial["digest"]
            if seen.setdefault((k, n), digest) != digest:
                raise ValueError(f"Digest mismatch in kernel {k}, N={n}, T{tier}, {threads} threads")


def build_and_check(binary, source, sanitized=False):
    flags = FLAGS.split() + (SANITIZE.split() if sanitized else [])
    subprocess.run(["gcc", *flags, str(source), "-o", str(binary)], check=True)
    return subprocess.check_output([binary, "verify"], text=True).strip()


def run(args):
    cpu = next(line.split(":", 1)[1].strip() for line in
               Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name"))
    rows = []
    data = dict(label=args.label, cpu=cpu, cpus=len(os.sched_getaffinity(0)),
                kernel=platform.release(), source=hashlib.sha256(args.engine.read_bytes()).hexdigest(),
                gcc=subprocess.check_output(["gcc", "--version"], text=True).splitlines()[0],
                flags=FLAGS, repeat=args.repeat, rows=rows)
    partial = args.output.with_suffix(".partial.json")
    partial.parent.mkdir(parents=True, exist_ok=True)
    if args.resume and partial.exists():
        previous = json.loads(partial.read_text())
        if any(previous[key] != data[key] for key in data if key != "rows") or (
                ("perf" in previous) != args.perf):
            raise ValueError("Source, host, compiler or benchmark settings changed since interruption")
        rows.extend(previous["rows"])
        if [tuple(row["case"]) for row in rows] != list(cases())[:len(rows)]:
            raise ValueError("Checkpoint is not a prefix of this benchmark")
    with TemporaryDirectory() as tmp:
        binary = Path(tmp) / "engine"
        fifo = None
        if args.perf:
            data["perf"] = subprocess.check_output(["perf", "version"], text=True).strip()
            fifo = (Path(tmp) / "ctl", Path(tmp) / "ack")
            for path in fifo:
                os.mkfifo(path)
            data["sanitizer_flags"] = SANITIZE
            data["sanitizer_verify"] = build_and_check(binary, args.engine, sanitized=True)
        data["verify"] = build_and_check(binary, args.engine)
        print(data["verify"], file=sys.stderr, flush=True)
        seen = {}
        check_digests(rows, seen)
        for case in list(cases())[len(rows):]:
            reps = repetitions(*case[:3])
            trials = [sample(binary, case, reps, fifo) for _ in range(args.repeat)]
            row = dict(case=case, reps=reps, trials=trials)
            check_digests([row], seen)
            rows.append(row)
            if args.resume:
                staging = partial.with_suffix(".tmp")
                staging.write_text(json.dumps(data))
                staging.replace(partial)
            print(f"{case} {median(t['seconds'] for t in trials)*1000:.4f} ms",
                  file=sys.stderr, flush=True)
    return json.dumps(data, indent=2) + "\n"


def render_host(data):
    events = EVENTS if "perf" in data else ()
    lines = [f"## {data['cpu']} ({data['label']})", "",
             f"Linux {data['kernel']}, {data['cpus']} logical CPUs available. "
             f"{data['gcc']}. Each row uses {data['repeat']} trials."]
    if events:
        lines += [f"{data['perf']}. The differential checks also passed with "
                  f"`{data['sanitizer_flags']}`."]
    rows = {tuple(r["case"]): r for r in data["rows"]}
    if set(rows) != set(cases()) or len(rows) != len(data["rows"]):
        raise ValueError("Missing or duplicate benchmark case")
    if data["cpus"] < max(THREADS):
        lines += [f"Runs above {data['cpus']} threads oversubscribe the available logical CPUs."]
    for k, sizes in SIZES.items():
        lines += ["", f"### {KERNELS[k]}", "",
                  "| N | Tier | Threads | Reps | Wall (ms) | Range (ms) | vs T0 | vs T3 1T |"
                  + "".join(f" {event} |" for event in events),
                  "|---:|:---|" + "---:|" * (6 + len(events))]
        for size in sizes:
            times = {}
            for key, row in rows.items():
                if key[:2] == (k, size):
                    if len(row["trials"]) != data["repeat"]:
                        raise ValueError("Incomplete trial series")
                    times[key[2:]] = median(t["seconds"] for t in row["trials"])
            for (tier, threads), seconds in sorted(times.items()):
                row = rows[k, size, tier, threads]
                reps = row["reps"]
                sample_ms = [1000*t["seconds"] for t in row["trials"]]
                scale = f"{times[3, 1]/seconds:.2f}×" if tier == 3 else "—"
                counters = [median(t[e] for t in row["trials"])/reps for e in events]
                lines.append(f"| {size:,} | T{tier} | {threads} | {reps} | "
                             f"{seconds*1000:.4f} | {min(sample_ms):.4f}–{max(sample_ms):.4f} | "
                             f"{times[0, 1]/seconds:.2f}× | {scale} |"
                             + "".join(f" {c:,.0f} |" for c in counters))
    return lines


def report(inputs, archive=None):
    runs = [json.loads(path.read_text()) for path in inputs]
    seen = {}
    for data in runs:
        if data["source"] != hashlib.sha256(SOURCE.read_bytes()).hexdigest() or data["flags"] != FLAGS:
            raise ValueError("Cannot compare different sources or build flags")
        check_digests(data["rows"], seen)
    lines = ["# Loop fusion and multicore scaling", "",
             "N counts input field elements, Merkle leaves or steps per program. "
             "The scan runs 64 programs. T0 is the scalar reference. T1 fuses the fold "
             "or hoists the window check. T2 runs four lanes per group. T3 distributes "
             "the vector work among pthread workers. The scan has 16 independent groups, "
             "so at most 16 workers can process programs concurrently. Merkle has no separate T1.", "",
             "The fold takes coefficient pairs and computes `even + r·odd`. For a table of "
             "evaluations the odd slot must first be converted to a difference. The two weighted "
             "sums use the locked loop contract. The scan uses region 4 and one shared read-only "
             "window with 64 distinct initial registers. The Merkle kernel hashes four-word leaves "
             "and reduces disjoint complete subtrees, rounding the number of subtrees up to a power of two.", "",
             "T0 and T1 use bit-serial field multiplication. T2 also introduces carryless "
             "hardware products and delayed XOR reduction, so T2/T0 combines several optimizations. "
             "The differential tests include N = 65,539. The coefficient fold drops the last unpaired "
             "element. The Merkle builder uses the first 65,536 leaves, matching the Lean heap.", "",
             "Each leaf uses the finalization tag in capacity lane 17 as well as the rate padding. "
             "The Lean cross-check compares all 209 output words for the three small fixtures, "
             "then checks the complete-output checksums for a 2,051-element fold and a 32-leaf tree.", "",
             "The native field loop assigns contiguous 1,024-row tiles round-robin and XORs "
             "worker sums. The Lean proofs cover delayed reduction and permutation of those sums. "
             "The native kernels are checked against scalar C and executable Lean. The timing "
             "region excludes worker creation, warmup and output comparisons.", "",
             "The engine ran its differential checks before timing. Output digests "
             "agree for every tier, thread count and trial at each size across hosts.", "",
             "Each row reports the median and range of independent process trials. After one untimed warmup, each trial "
             "averages the indicated number of repetitions. Speedups divide baseline "
             "wall time by row wall time. The operating system schedules the workers, "
             "so shared load and core placement can affect scaling."]
    if archive:
        lines.insert(2, "**The main results use the current leaf encoding.** "
                     "Hardware counter access closed during the refresh. The appendix preserves "
                     "the earlier complete PMU run with its own source hash.\n")
    if archive or any("perf" in data for data in runs):
        lines += ["", "Counters are median user-mode totals across all threads per repetition, "
                  "rounded to whole events. The engine enables `perf stat` after setup and "
                  "disables it after timing via acknowledged FIFO commands. Counts include "
                  "timer and control overhead. Both events ran without multiplexing."]
    for data in runs:
        lines += ["", *render_host(data)]
    if archive:
        pmu = json.loads((archive / "pmu.json").read_text())
        old_hash = hashlib.sha256((archive / "engine.c").read_bytes()).hexdigest()
        if "perf" not in pmu or pmu["source"] != old_hash or pmu["flags"] != FLAGS:
            raise ValueError("Missing PMU data or mismatched archived engine")
        check_digests(pmu["rows"], {})
        lines += ["", "## Appendix · Earlier PMU measurements", "",
                  f"The archived engine has SHA-256 `{old_hash}`. Its leaf hash used only "
                  "the rate padding and produced different Merkle roots. Its field and window "
                  "kernel source is unchanged. All measurements below belong to this earlier "
                  "binary. Compare tiers within one run.", "", *render_host(pmu)]
    lines += ["", "## Reproduction", "",
              f"Engine SHA-256 `{runs[0]['source']}`. GCC flags `{FLAGS}`.", "",
              "Run the corresponding command on each Linux x86-64 host. Gather the JSON "
              "files in one checkout to produce the tables.", "", "```sh"]
    lines += ["# After building Aurora.Exec.SimdMimdIsaFastpath on Linux x86-64",
              "python3 tools/bench_fusion_simd_mimd.py crosscheck", ""]
    files = []
    for i, data in enumerate(runs, start=1):
        files.append(f"run{i}.json")
        perf = " --perf" if "perf" in data else ""
        lines.append(f"python3 tools/bench_fusion_simd_mimd.py run --label {data['label']}"
                     f"{perf} --repeat {data['repeat']} --output {files[-1]}")
    extra = ""
    if archive:
        extra = "--pmu-archive build/fusion-simd-mimd/archive "
        lines += ["# On a host with permission to count user-space hardware events",
                  f"python3 tools/bench_fusion_simd_mimd.py run --label {pmu['label']} --perf "
                  f"--resume --repeat {pmu['repeat']} --engine build/fusion-simd-mimd/archive/engine.c "
                  "--output build/fusion-simd-mimd/archive/pmu.json"]
    lines += [f"python3 tools/bench_fusion_simd_mimd.py report {' '.join(files)} {extra}"
              "--output build/fusion-simd-mimd/report.md", "```", ""]
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="mode", required=True)
    sub.add_parser("crosscheck", help="Compare T3 with the built Lean modules")
    measure = sub.add_parser("run", help="Build and execute the full matrix on one host")
    measure.add_argument("--engine", type=Path, default=SOURCE, help="C source for replaying archived measurements")
    measure.add_argument("--label", required=True, help="Short public identifier")
    measure.add_argument("--perf", action="store_true", help="Run sanitizer checks and collect PMU totals")
    measure.add_argument("--resume", action="store_true",
                         help="Save each completed row and resume from OUTPUT.partial.json")
    measure.add_argument("--repeat", type=int, default=3, help="Independent process trials")
    render = sub.add_parser("report", help="Compare host results and write Markdown")
    render.add_argument("--pmu-archive", type=Path, help="Append an earlier run with pmu.json and engine.c")
    render.add_argument("inputs", type=Path, nargs="+")
    for command in (measure, render):
        command.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if args.mode in ("run", "crosscheck") and (platform.system(), platform.machine()) != ("Linux", "x86_64"):
        parser.error("Compile and execute the engine on Linux x86-64")
    if args.mode == "crosscheck":
        return crosscheck()
    if args.mode == "run":
        if args.repeat < 1 or not args.label.isalnum():
            parser.error("Use positive repetitions and an alphanumeric label")
        content = run(args)
    else:
        content = report(args.inputs, args.pmu_archive)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(content)


if __name__ == "__main__":
    main()
