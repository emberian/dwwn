#!/usr/bin/env python3
"""Check Lean open hypergraphs against a dense Jacobian and optionally Rust.

Build Aurora.Exec.CatgradTiledOptic and Aurora.Proof.OcpMxfp4AndTopK first,
then run this script from the project root. For upstream layer checks
add --open-hypergraphs PATH --catgrad PATH pointing at the two checkouts.
The Rust adapter links the former crate and includes the latter's SSA module
directly, so no tensor backend is needed. All arithmetic is exact.
"""
import argparse
from collections import Counter
import json
import operator
from pathlib import Path
import random
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
P = 2**61 - 2**54 + 1
MASK = 2**64 - 1


def gf64(a, b):
    # Schoolbook polynomial multiplication followed by long division.
    r = 0
    while b:
        r ^= a << ((b & -b).bit_length() - 1)
        b &= b - 1
    while r > MASK:
        r ^= (2**64 + 0x1B) << (r.bit_length() - 65)
    return r


def gf192(a, b):
    z = [0] * 5
    for i in range(3):
        for j in range(3):
            z[i+j] ^= gf64((a >> (64*i)) & MASK, (b >> (64*j)) & MASK)
    for i in (4, 3):  # Z^3 = Z + 1
        z[i-3] ^= z[i]
        z[i-2] ^= z[i]
    return sum(z[i] << (64*i) for i in range(3))


def quadratic(a, b, bits, mul, beta):
    mask = 2**bits - 1
    a0, a1, b0, b1 = a & mask, a >> bits, b & mask, b >> bits
    top = mul(a1, b1)
    return ((mul(a1, b0) ^ mul(a0, b1) ^ top) << bits) ^ mul(a0, b0) ^ mul(beta, top)


def gf128(a, b):
    return quadratic(a, b, 64, gf64, 2**63)


def gf256(a, b):
    return quadratic(a, b, 128, gf128, 2**127)


def mx(code):
    # Signed E2M1 doubled, i.e. integer values at E8M0 scale 128.
    return (1 if code < 8 else -1) * (0, 1, 2, 3, 4, 6, 8, 12)[code % 8]


RINGS = {
    "fp61": (P, int, lambda a, b: (a+b) % P, lambda a, b: (a*b) % P),
    "gf192": (2**192, int, operator.xor, gf192),
    "gf256": (2**256, int, operator.xor, gf256),
    "mx": (16, mx, operator.add, operator.mul),
}


def graph(rng, ring, case):
    bound = RINGS[ring][0]

    def vector(n):
        return [rng.randrange(bound) for _ in range(n)]

    n = rng.randint(2, 5)
    live = list(range(n))
    edges = []
    size = n

    def emit(tag, inputs, outputs, params=()):
        nonlocal size
        ins = [live.pop(rng.randrange(len(live))) for _ in range(inputs)]
        outs = list(range(size, size+outputs))
        size += outputs
        live.extend(outs)
        edges.append(dict(tag=tag, src=ins, dst=outs, params=list(params)))

    # Include rectangular matrices and multiple paths from one input.
    k = rng.randint(2, 6)
    emit("copy", 1, k)
    emit("scale", 1, 1, vector(1))
    emit("add", 2, 1)
    r, c = rng.randint(2, 4), rng.randint(1, min(len(live), 3))
    emit("mat", c, r, vector(r*c))
    nonlinear = case % 3 == 1
    if nonlinear:
        emit("mul", 2, 1)
    if case % 3 == 2:
        emit("const", 0, 1, vector(1))
    for _ in range(rng.randint(2, 9)):
        if len(live) == 1 or (len(live) < 7 and rng.random() < .25):
            emit("copy", 1, rng.randint(1, 4))
        elif rng.random() < .3:
            r, c = rng.randint(1, 4), rng.randint(1, min(len(live), 4))
            emit("mat", c, r, vector(r*c))
        elif rng.random() < .6:
            emit("mul" if nonlinear and rng.random() < .5 else "add", 2, 1)
        else:
            emit("scale", 1, 1, vector(1))
    if case % 7 == 0:
        emit("copy", 1, 0)
    if case % 11 == 0:
        emit("mat", 0, 2)
    if case % 13 == 0 and live:
        emit("mat", 1, 0)
    if case % 17 == 0 and live:
        live.pop()  # affine drop
    if case % 5 == 4:
        # Closed cycle alongside a schedulable component. Ownership remains valid.
        count = rng.randint(1, 5)
        for i in range(count):
            edges.append(dict(tag="scale", src=[size+i],
                              dst=[size+(i+1) % count], params=vector(1)))
        size += count
    rng.shuffle(live)
    rng.shuffle(edges)
    perm = list(range(size))
    rng.shuffle(perm)

    def rename(values):
        return [perm[i] for i in values]

    for e in edges:
        e["src"], e["dst"] = rename(e["src"]), rename(e["dst"])
    return dict(ring=ring, wires=size, inputs=rename(range(n)), outputs=rename(live),
                edges=edges, x=vector(n), dx=vector(n), q=vector(len(live)),
                tile=rng.randint(1, 5))


def stress_graph(ring):
    # One odd-width broadcast into a wide wave, then a deep chain on one lane.
    # IDs are deliberately reversed relative to topological order.
    width = 65
    edges = [dict(tag="copy", src=[0], dst=list(range(1, width+1)), params=[])]
    for i in range(width):
        edges.append(dict(tag="scale", src=[i+1], dst=[i+1+width], params=[1+i % 15]))
    last = 2 * width
    for _ in range(97):
        edges.append(dict(tag="scale", src=[last], dst=[last+1], params=[3]))
        last += 1
    return dict(ring=ring, wires=last+1, inputs=[0], outputs=[last, *range(width+1, 2*width)],
                edges=edges[::-1], x=[5], dx=[7], q=[1+i % 15 for i in range(width)], tile=8)


def strict_monogamy(g):
    sources = g["inputs"] + [w for e in g["edges"] for w in e["dst"]]
    targets = g["outputs"] + [w for e in g["edges"] for w in e["src"]]
    wires = list(range(g["wires"]))
    return sorted(sources) == wires == sorted(targets)


def schedule(g):
    # Dense readiness scan independent of the CSR dependency construction.
    pending = dict(enumerate(g["edges"]))
    available = set(g["inputs"])
    layers = []
    while pending:
        ready = [i for i, e in pending.items() if set(e["src"]) <= available]
        if not ready:
            return None
        layers.append(ready)
        for i in ready:
            available.update(pending.pop(i)["dst"])
    return layers


def jacobian(g, layers):
    _, decode, add, mul = RINGS[g["ring"]]
    n = len(g["inputs"])

    def dot(a, b):
        acc = 0
        for x, y in zip(a, b, strict=True):
            acc = add(acc, mul(x, y))
        return acc

    # Each wire holds a primal followed by a whole row of the dense Jacobian.
    def plus(a, b):
        return [add(x, y) for x, y in zip(a, b, strict=True)]

    def scale(c, a):
        return [mul(c, x) for x in a]

    env = {w: [decode(g["x"][i])] + [int(i == j) for j in range(n)]
           for i, w in enumerate(g["inputs"])}
    for layer in layers:
        for i in layer:
            e = g["edges"][i]
            args = [env[w] for w in e["src"]]
            tag, count = e["tag"], len(e["dst"])
            params = list(map(decode, e["params"]))
            if tag == "const":
                out = [[params[0]] + [0]*n]
            elif tag == "copy":
                out = [args[0]] * count
            elif tag == "scale":
                out = [scale(params[0], args[0])]
            elif tag == "add":
                out = [plus(*args)]
            elif tag == "mul":
                a, b = args
                out = [[mul(a[0], b[0])] + plus(scale(b[0], a[1:]), scale(a[0], b[1:]))]
            elif tag == "mat":
                # Matrix times augmented Jacobian, including empty rows.
                out = []
                for row in range(count):
                    r = [0]*(n+1)
                    for j, a in enumerate(args):
                        r = plus(r, scale(params[row*len(args)+j], a))
                    out.append(r)
            else:
                raise ValueError(tag)
            env.update(zip(e["dst"], out, strict=True))
    y = [env[w][0] for w in g["outputs"]]
    jac = [env[w][1:] for w in g["outputs"]]
    dx, q = (list(map(decode, g[k])) for k in ("dx", "q"))
    dy = [dot(row, dx) for row in jac]
    grad = [dot(q, [row[i] for row in jac]) for i in range(n)]
    residuals = [env[w][0] for e in g["edges"] if e["tag"] == "mul" for w in e["src"]]
    if dot(q, dy) != dot(grad, dx):
        raise AssertionError("Jacobian duality")
    linear = not residuals and all(e["tag"] != "const" for e in g["edges"])
    if linear:
        if dot(q, y) != dot(grad, list(map(decode, g["x"]))):
            raise AssertionError("homogeneous pullback")
    return dict(ready=True, y=y, jvp=dy, vjp=grad, forward=y+residuals, residualCount=len(residuals),
                verifier=grad if linear else None,
                tiled=y, sequential=y, tiledForward=y+residuals, tiledReverse=grad)


RUST = r"""
use std::io::{self, BufRead};
use open_hypergraphs::lax::{Hyperedge, NodeId, OpenHypergraph};
use serde_json::Value;
#[allow(dead_code)]
#[path = "ssa.rs"]
mod ssa;

fn ports(xs: &Value) -> Vec<NodeId> {
    xs.as_array().unwrap().iter().map(|x| NodeId(x.as_u64().unwrap() as usize)).collect()
}

fn main() {
    for line in io::stdin().lock().lines() {
        let g: Value = serde_json::from_str(&line.unwrap()).unwrap();
        let mut f = OpenHypergraph::empty();
        for _ in 0..g["wires"].as_u64().unwrap() { f.new_node(()); }
        f.sources = ports(&g["inputs"]);
        f.targets = ports(&g["outputs"]);
        for (i, e) in g["edges"].as_array().unwrap().iter().enumerate() {
            f.new_edge(i, Hyperedge { sources: ports(&e["src"]), targets: ports(&e["dst"]) });
        }
        let strict = f.to_strict();
        let mono = strict.is_monogamous();
        let result = ssa::parallel_ssa(strict).ok().map(|layers| {
            layers.into_iter().filter(|l| !l.is_empty()).map(|l| {
                l.into_iter().map(|e| e.edge_id.0).collect::<Vec<_>>()
            }).collect::<Vec<_>>()
        });
        println!("{}", serde_json::to_string(&(mono, result)).unwrap());
    }
}
"""


def run(cmd, rows, cwd):
    lines = "".join(json.dumps(row) + "\n" for row in rows)
    proc = subprocess.run(cmd, input=lines, text=True, stdout=subprocess.PIPE, cwd=cwd)
    if proc.returncode:
        raise RuntimeError(f"{cmd} exited {proc.returncode}\n{proc.stdout[-3000:]}")
    return [json.loads(line) for line in proc.stdout.splitlines()]


def rust_layers(graphs, hg, catgrad):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "src").mkdir()
        (root / "Cargo.toml").write_text(f"""
[package]
name = "catgrad-diffo"
edition = "2021"
version = "0.0.0"
[dependencies]
open-hypergraphs = {{ path = {json.dumps(str(hg.resolve()))} }}
serde_json = "1"
""")
        (root / "src/main.rs").write_text(RUST)
        (root / "src/ssa.rs").symlink_to((catgrad / "catgrad/src/ssa/mod.rs").resolve())
        rows = [dict(wires=g["wires"], inputs=g["inputs"], outputs=g["outputs"],
                     edges=[dict(src=e["src"], dst=e["dst"]) for e in g["edges"]])
                for g in graphs]
        return run(["cargo", "run", "--quiet", "--jobs", "2"], rows, root)


def check_layers(g, want, found):
    if want is None:
        if found is not None:
            raise AssertionError(f"accepted cycle {found}")
        return
    if found is None or [sorted(l) for l in found] != want:
        raise AssertionError(f"expected layers {want}, got {found}")
    for layer in found:
        reads, writes = set(), set()
        for i in layer:
            e = g["edges"][i]
            for dest, wires in ((reads, e["src"]), (writes, e["dst"])):
                for w in wires:
                    if w in reads or w in writes:
                        raise AssertionError(f"hazard on wire {w} in {layer}")
                    dest.add(w)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=230501041)
    parser.add_argument("--cases", type=int, default=1024,
                        help="random graphs, every fifth one cyclic, plus five fixed fixtures")
    parser.add_argument("--open-hypergraphs", type=Path)
    parser.add_argument("--catgrad", type=Path)
    opts = parser.parse_args()
    if bool(opts.open_hypergraphs) != bool(opts.catgrad):
        parser.error("supply both upstream paths")
    if opts.cases < 1:
        parser.error("--cases must be positive")
    rng = random.Random(opts.seed)
    graphs = [graph(rng, list(RINGS)[i % len(RINGS)], i) for i in range(opts.cases)]
    graphs.extend(stress_graph(ring) for ring in RINGS)
    graphs.append(dict(ring="gf192", wires=0, inputs=[], outputs=[], edges=[],
                       x=[], dx=[], q=[], tile=1))
    refs = [schedule(g) for g in graphs]
    if opts.catgrad:
        rust = rust_layers(graphs, opts.open_hypergraphs, opts.catgrad)
        for g, ref, (mono, found) in zip(graphs, refs, rust, strict=True):
            if mono != strict_monogamy(g):
                raise AssertionError(f"Rust strict monogamy mismatch {g}")
            check_layers(g, ref, found)
        print(f"Rust parallel_ssa and strict monogamy matched on {len(graphs)} graphs")
    lean = run(["lake", "env", "lean", "--run", "tools/CheckCatgrad.lean"], graphs, ROOT)
    counts = Counter()
    for i, (g, ref, result) in enumerate(zip(graphs, refs, lean, strict=True)):
        try:
            if not result["affine"] or result["strict"] != strict_monogamy(g):
                raise AssertionError("incorrect wire ownership")
            check_layers(g, ref, result["layers"])
            if ref is None:
                if result["compiled"] or result["y"] is not None:
                    raise AssertionError("cycle evaluated or compiled")
                counts["cyclic"] += 1
                continue
            for key, expected in jacobian(g, ref).items():
                if result[key] != expected:
                    raise AssertionError(f"{key} expected {expected}, got {result[key]}")
            counts[g["ring"]] += 1
            counts["nonlinear" if result["residualCount"] else "zero-residual"] += 1
        except (AssertionError, KeyError) as err:
            raise AssertionError(f"seed {opts.seed} case {i} {json.dumps(g)}") from err
    print(f"Lean SSA, optics and dense Jacobian matched on {len(lean)} graphs, {dict(counts)}")


if __name__ == "__main__":
    main()
