#!/usr/bin/env python3
"""Check the two clocked-target primitives emitted by aurora-compile --target circt-sv."""
import argparse
from pathlib import Path
import subprocess
import tempfile


BRICK = r"""
#include "Vaurora_past_brick.h"
#include <cstdio>

int main() {
    Vaurora_past_brick t;
    for (int gf = 0; gf < 2; gf++) {
        for (int x = 0; x < 256; x++) {
            for (int y = 0; y < 256; y++) {
                int p = 0;
                for (int i = 0; i < 8; i++)
                    if ((y >> i) & 1) p ^= x << i;
                t.x = x;
                t.y = y;
                t.mode_gf2 = gf;
                t.eval();
                if (t.product != (gf ? p : x*y)) {
                    std::fprintf(stderr, "brick mismatch gf=%d x=%d y=%d got=%d\n",
                                 gf, x, y, t.product);
                    return 1;
                }
            }
        }
    }
}
"""

FIFO = r"""
#include "Vqsag_async_fifo_gray.h"
#include <deque>
#include <cstdio>

int main() {
    Vqsag_async_fifo_gray t;
    std::deque<int> q;
    t.rst_n = t.wclk = t.rclk = 0;
    t.eval();
    t.wclk = t.rclk = 1;
    t.eval();
    t.wclk = t.rclk = 0;
    t.rst_n = 1;
    t.eval();
    unsigned n = 1;
    int reads = 0, writes = 0;
    for (int i = 0; i < 40000; i++) {
        n = 1664525*n + 1013904223;
        // Hold the final hundred edges for draining and pointer propagation.
        bool w = i < 39900 && (n >> 31);
        t.wdata = i;
        t.winc = (n >> 30) & 1;
        t.rinc = i >= 39900 || ((n >> 29) & 1);
        t.eval();
        if (!t.rempty && (q.empty() || q.front() != t.rdata)) {
            std::fprintf(stderr, "FIFO head mismatch on edge %d\n", i);
            return 1;
        }
        if (w && t.winc && !t.wfull) {
            if (q.size() >= 8) return 2;
            q.push_back(i);
            writes++;
        }
        if (!w && t.rinc && !t.rempty) {
            q.pop_front();
            reads++;
        }
        t.wclk = w;
        t.rclk = !w;
        t.eval();
        t.wclk = t.rclk = 0;
        t.eval();
    }
    std::printf("FIFO writes=%d reads=%d\n", writes, reads);
    return !q.empty() || reads != writes || reads < 5000;
}
"""


def check(top: str, harness: str, src: Path, work: Path) -> None:
    # Copy only the compiler output into a fresh synthesis working directory.
    name = top + ".sv"
    (work / name).write_bytes((src / name).read_bytes())
    def run(*cmd: str) -> None:
        subprocess.run(cmd, check=True, cwd=work)

    run("verilator", "--lint-only", name)
    run("yosys", "-q", "-p", f"read_verilog -sv {name}; synth -top {top}; check -assert")
    (work / "test.cpp").write_text(harness)
    run("verilator", "--cc", "--exe", "--build", "-j", "2", name, "test.cpp")
    run(str(work / "obj_dir" / ("V" + top)))
    print(top, "PASS")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dir", type=Path, help="Use an existing circt-sv output directory")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        src = args.dir or root
        if not args.dir:
            subprocess.run([".lake/build/bin/aurora-compile", "--target", "circt-sv",
                            "--out-dir", str(src)], check=True)
        for top, harness in (("aurora_past_brick", BRICK), ("qsag_async_fifo_gray", FIFO)):
            work = root / top
            work.mkdir()
            check(top, harness, src, work)


if __name__ == "__main__":
    main()
