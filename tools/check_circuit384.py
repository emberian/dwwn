#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""Compare the emitted C99 circuit receiver with aurora-prove and aurora-verify.

Use on Linux with built aurora-prove and aurora-verify binaries and GCC. A
statement names its query budget: logQueries 8 opens 256 rows per stage (the
shipped profile, and the default when the field is omitted), 2 opens four (the
test profile). Test randomness is reproducible and unsuitable for private
inputs outside this harness.

  (no option)  four sparse circuits at both profiles, with an independent
               Python transcript oracle, paired rejections, all four boundary
               tags, and every bit flip and truncation in C
  --quick      the same without the exhaustive C loops
  --profiles   one circuit at each logQueries from 0 to 8
  --workloads  the five shipped workloads at both profiles, the proof book included
  --large      a depth-11 statement and the 16,384-wire, 16,384-row maximum
  --boundary   16,384 wires, 16,384 public inputs and 8,193 rows
  --stack      frame sizes, the call-graph bound and the buffer sizes

The last five modes print one AGREE line per case. It records the honest
verdict of both verifiers, the bit positions flipped (every bit of a proof up
to 64 KiB, an odd stride giving at least 20,000 flips of a larger one), how
many of those each verifier rejected, the C truncation count, and the paired
rejections of truncated and extended proofs and of statements that differ
only in logQueries. The C loops run twice, the second time under the address
and undefined-behaviour sanitizers. Lean runs its own loop, the tamper suite
of aurora-verify. Each loop is split into --jobs interleaved processes, which
together visit exactly the positions listed.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import ctypes
from functools import lru_cache
import json
import os
from pathlib import Path
import random
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import threading
import time

from check_leaf_frames import leaf, pack, parent, permute


ZERO = [0, 0, 0]
ONE = [1, 0, 0]
# Reader cap of both verifiers and the worst case at 256 rows per stage.
LIMIT = 2097152
PROOF_MAX = 8 * (166 + (34 + 199*256) + 3 * (34 + 151*256))
# Caps of a statement: wires, inputs and rows, then 64-bit words.
BANK, WORDS = 16384, 1048576
SHIPPED, TEST = 8, 2
BOUNDARY_TAGS = dict(checkBoundary=1, checkAuthenticatedInput=3,
                     checkVirtualWire=4, checkSharedNode=5)


def run(*args, expected=0, cwd=None):
    proc = subprocess.run(args, capture_output=True, text=True, cwd=cwd)
    if proc.returncode != expected:
        raise RuntimeError((args, expected, proc.returncode, proc.stdout, proc.stderr))
    return proc.stdout


def profile(k):
    """The CLI refuses a statement below the shipped budget unless asked."""
    return ["--test-profile"] if k < SHIPPED else []


def unpack(data):
    return struct.unpack(f"<{len(data) // 8}Q", data)


def flip(data, index, mask=1):
    return data[:index] + bytes([data[index] ^ mask]) + data[index+1:]


def mul64(a, b):
    """Polynomial long multiplication with reduction after each shift."""
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a >> 64:
            a ^= (1 << 64) | 0x1b
    return result


def mul192(a, b):
    coeff = [0] * 5
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            coeff[i + j] ^= mul64(x, y)
    # Z^3 = Z + 1
    for i in (4, 3):
        coeff[i - 2] ^= coeff[i]
        coeff[i - 3] ^= coeff[i]
    return coeff[:3]


def check(actual, expected, label):
    if actual != expected:
        raise AssertionError((label, actual, expected))


def flatten(vectors):
    return [x for xs in vectors for x in xs]


def add(*vectors):
    out = list(ZERO)
    for v in vectors:
        for i in range(3):
            out[i] ^= v[i]
    return out


def step(seed, label, data):
    """Absorb the full previous digest and length-delimited frame, then squeeze."""
    payload = [0x324653525541, label, len(data), *seed, *data]
    st = [0] * 25
    for i, x in enumerate(payload):
        st[i % 17] ^= x
        if i % 17 == 16:
            permute(st)
    st[len(payload) % 17] ^= 6
    st[17] ^= 6
    permute(st)
    return st[:6]


def statement_bytes(s):
    """Tags 4 and 5 have no JSON spelling. Only this binary writer makes them."""
    words = [0x33534D54525541, s["numWires"], len(s["pubInputs"]),
             len(s["rows"]), len(s["shell"]), s.get("logQueries", SHIPPED),
             *flatten(s["pubInputs"])]
    for op in s["shell"]:
        (key, arg), = op.items()
        if key == "verifyMerkle256":
            src, root, path = arg
            words.extend([2, *src, *root, len(path)])
            for sibling, right in path:
                words.extend([*sibling, int(right)])
        else:
            words.extend([BOUNDARY_TAGS.get(key, key), *flatten(arg)])
    for row in s["rows"]:
        for key in ("left", "right", "out"):
            a = row[key]
            inputs, wires = a.get("inputs", []), a.get("wires", [])
            words.extend([*a.get("offset", ZERO), len(inputs), len(wires)])
            for index, k in inputs + wires:
                words.extend([index, *k])
    return pack(words)


def set_log_queries(data, k):
    return data[:40] + pack([k]) + data[48:]


def depth_of(s):
    """Cubic rounds and WHIR variables of a statement."""
    d = (max(1, len(s["rows"])) - 1).bit_length()
    logq = s.get("logQueries", SHIPPED)
    return d, max(8, logq + 5, 1 + (s["numWires"] + 3*d + 6).bit_length())


def witness_bytes(w):
    xs = w["privWires"]
    return pack([0x32544957525541, len(xs), *flatten(xs), *w["hidingSalt"]])


def affine(a, public, private):
    acc = a.get("offset", ZERO)
    for key, values in (("inputs", public), ("wires", private)):
        for i, k in a.get(key, []):
            acc = add(acc, mul192(k, values[i]))
    return acc


def circuit(rng, count, n, k=SHIPPED):
    """A chain of sparse rows with full-width extension-field coefficients."""
    def vector(k=3):
        return [rng.getrandbits(64) for _ in range(k)]

    public, private, rows = [vector(), vector()], [], []
    if count == 1:
        # The small example in docs/CIRCUIT_APRF.md.
        public, private = [[6, 0, 0]], [[3, 0, 0], [2, 0, 0]]
        rows.append(dict(left=dict(wires=[[0, ONE]]), right=dict(wires=[[1, ONE]]),
                         out=dict(inputs=[[0, ONE]])))
    elif count:
        private = [vector() for _ in range(n-count)]
        for i in range(count):
            # Include every initial wire in the first row. Later rows depend
            # on the result of the previous gate and another indexed input.
            terms = list(range(len(private))) if not i else [len(private)-1, 0]
            left = dict(offset=vector(), inputs=[[0, vector()]],
                        wires=[[j, vector()] for j in terms])
            right = dict(inputs=[[1, vector()]], wires=[[i % len(private), vector()]])
            out = dict(offset=vector(), inputs=[[i % 2, vector()]])
            product = mul192(affine(left, public, private), affine(right, public, private))
            private.append(add(product, affine(out, public, private)))
            out["wires"] = [[len(private)-1, ONE]]
            rows.append(dict(left=left, right=right, out=out))

    shell = []
    if count > 1:
        x, y, z = vector(4), vector(4), vector(4)
        digest = parent(z + parent(x + y, 256), 256)
        shell = [dict(checkBoundary=[x, x]), dict(checkAuthenticatedInput=[y, y]),
                 dict(verifyMerkle256=[x, digest, [[y, True], [z, False]]])]
    check(len(private), n, "wire count")
    return (dict(numWires=n, pubInputs=public, rows=rows, shell=shell, logQueries=k),
            dict(privWires=private, hidingSalt=vector(6)))


def mix(a, b, x):
    return add(a, mul192(add(a, b), x))


def fold(values, xs):
    for x in xs:
        values = [mix(a, b, x) for a, b in zip(values[::2], values[1::2])]
    return values


def basis(point):
    """Boolean equality weights in low-variable-first order."""
    coeffs = [ONE]
    for x in point:
        hi = [mul192(x, c) for c in coeffs]
        coeffs = [add(a, b) for a, b in zip(coeffs, hi)] + hi
    return coeffs


def cubic_message(cols, masks):
    """Expand the products of three lines directly, across all row pairs."""
    g0, g2, g3 = masks
    for i in range(0, len(cols[0]), 2):
        w, a, b, c = [col[i] for col in cols]
        dw, da, db, dc = [add(col[i], col[i+1]) for col in cols]
        q1 = add(mul192(da, b), mul192(a, db), dc)
        q2 = mul192(da, db)
        g0 = add(g0, mul192(w, add(mul192(a, b), c)))
        g2 = add(g2, mul192(w, q2), mul192(dw, q1))
        g3 = add(g3, mul192(dw, q2))
    return g0 + g2 + g3


def linear_weights(s, size, xs, weight, e, beta):
    """Expand the six batched linear claims to a dense table of coefficients."""
    out = [ZERO] * size
    bs = [ONE]
    for _ in range(5):
        bs.append(mul192(bs[-1], beta))
    e2 = mul192(e, e)
    last = mul192(e2, bs[5])
    factors = [add(bs[0], mul192(e, bs[3])), add(bs[1], mul192(e, bs[4])),
               add(bs[2], mul192(weight, last))]
    for a, row in zip(basis(xs), s["rows"]):
        for k, b in zip(("left", "right", "out"), factors):
            scale = mul192(a, b)
            for i, c in row[k].get("wires", []):
                out[i] = add(out[i], mul192(scale, c))
    base = s["numWires"] + 3*len(xs)
    out[base:base+7] = bs[:5] + [bs[5], mul192(bs[5], e)]
    for x in reversed(xs):
        base -= 3
        x2 = mul192(x, x)
        out[base:base+3] = [last, mul192(last, add(x, x2)),
                            mul192(last, add(x, mul192(x, x2)))]
        last = mul192(last, x)
    return out


def opening_check(s, table, messages, opening, response, seed):
    """Reconstruct each masked message from the wire assignment and fresh pads."""
    d = len(messages)
    columns = [[affine(row[k], s["pubInputs"], table) for row in s["rows"]]
               for k in ("left", "right", "out")]
    for a, b, c in zip(*columns):
        check(mul192(a, b), c, "clear constraint")
    tau = [step(seed, 0x544155, [i])[:3] for i in range(d)]
    cols = [basis(tau)] + [col + [ZERO]*((1 << d)-len(col)) for col in columns]
    mask, xs = ZERO, []
    start = s["numWires"]
    for i, msg in enumerate(messages):
        pads = table[start:start+3]
        check(msg, cubic_message(cols, pads), f"masked cubic {i}")
        seed = step(seed, 0x43554249, msg)
        x = seed[:3]
        xs.append(x)
        cols = [fold(col, [x]) for col in cols]
        u, v, t = pads
        start += 3
        mask = add(u, mul192(x, add(mask, v, t, mul192(x, add(v, mul192(x, t))))))
    weight, a, b, c = (col[0] for col in cols)
    pa, pb, pc, u, v, n0, n1 = table[start:start+7]
    hats = [add(a, pa), add(b, pb), add(c, pc)]
    cross = add(mul192(a, pb), mul192(b, pa), mul192(pa, pb), pc)
    check(opening, flatten(hats) + add(mask, mul192(weight, cross)), "masked opening")
    k0 = add(mul192(weight, mul192(u, v)), n0)
    k1 = add(mul192(weight, add(mul192(u, b), mul192(v, a))), n1)
    e_seed = step(seed, 0x5345414C, opening + k0 + k1)
    ra, rb = add(u, mul192(e_seed[:3], a)), add(v, mul192(e_seed[:3], b))
    check(response, k0 + k1 + ra + rb, "masked product response")
    seed = step(e_seed, 0x42415443, ra + rb)
    return seed, linear_weights(s, len(table), xs, weight, e_seed[:3], seed[:3])


def quadratic_message(weights, table):
    g0, g2 = ZERO, ZERO
    for i in range(0, len(table), 2):
        g0 = add(g0, mul192(weights[i], table[i]))
        g2 = add(g2, mul192(add(weights[i], weights[i+1]), add(table[i], table[i+1])))
    return g0 + g2


@lru_cache(None)
def normalizer(j):
    """Inverse of the j-th subspace polynomial at the next basis vector."""
    x = 1 << (j + 1)
    for i in range(j):
        x = mul64(mul64(x, x) ^ x, normalizer(i))
    x ^= mul64(x, x)
    y = 1
    for bit in bin((1 << 64) - 2)[2:]:
        y = mul64(y, y)
        if bit == "1":
            y = mul64(y, x)
    check(mul64(x, y), 1, "normalization")
    return y


def deep_point(z, n):
    point = []
    for j in range(n):
        point.append(z)
        z = [mul64(x, normalizer(j)) for x in add(mul192(z, z), z)]
    return point


def code_row(table, width, n, index):
    """Directly evaluate the MLE at a shifted LCH point, without an FFT."""
    values = table
    for x in deep_point([index, 0, 0], n):
        values = [mix(values[start+i], values[start+width+i], x)
                  for start in range(0, len(values), 2*width) for i in range(width)]
    return values


def row_hash(row):
    return leaf([0x57485232, *flatten(row)], 384)


def row_hash_salted(salt, *rows):
    return leaf([0x57485233, *salt, *(x for r in rows for x in flatten(r))], 384)


def derive_salt(master, stage_idx, row_idx):
    return step(master, 0x534C5433, [stage_idx, row_idx])


def commitment(tables, salts, width, n, height):
    half = 1 << height
    table_rows = [[code_row(t, width, n, half+i) for i in range(half)] for t in tables]
    rows = [[tr[i] for tr in table_rows] for i in range(half)]
    nodes = [None] * half + [row_hash_salted(salts[i], *rows[i]) for i in range(half)]
    for i in range(half-1, 0, -1):
        nodes[i] = parent(nodes[2*i] + nodes[2*i+1], 384)
    return rows, nodes


def siblings(nodes, indices):
    frontier = {len(nodes)//2 + i for i in indices}
    aux = []
    while frontier != {1}:
        for i in sorted(frontier):
            if i ^ 1 not in frontier:
                aux.extend(nodes[i ^ 1])
        frontier = {i//2 for i in frontier}
    return aux


def check_transcript(s, w, raw):
    """Independently check the commitments, samples and opening of an honest proof."""
    if len(raw) >= LIMIT or len(raw) % 8:
        raise ValueError("invalid proof size")
    words, pos, fields = list(unpack(raw)), 0, {}
    queries = 1 << s.get("logQueries", SHIPPED)

    def take(label, count):
        nonlocal pos
        fields[label] = 8 * pos
        pos += count
        if pos > len(words):
            raise ValueError(("short proof", label))
        return words[pos-count:pos]

    check(take("magic", 1), [0x335046525541], "proof magic")
    digest = step([0]*6, 0x53544D54, unpack(statement_bytes(s)))
    check(take("statement", 6), digest, "public statement")
    root = take("root", 6)
    d, m = depth_of(s)
    table = list(w["privWires"])
    table.extend(step(w["hidingSalt"], 0x504144, [i])[:3] for i in range(len(table), 1 << m))
    mask_table = [step(w["hidingSalt"], 0x4D41534B, [i])[:3] for i in range(1 << m)]
    messages = [take(f"cubic {i}", 9) for i in range(d)]
    opening = take("hats and correction", 12)
    response = take("response", 12)
    seed, weights = opening_check(s, table, messages, opening, response,
                                  step(digest, 0x524F4F54, root))
    sigma = take("mask eval", 3)
    expected_sigma = ZERO
    for wt, mv in zip(weights, mask_table):
        expected_sigma = add(expected_sigma, mul192(wt, mv))
    check(sigma, expected_sigma, "companion mask evaluation")
    seed = step(seed, 0x4D534B, sigma)
    gamma = [seed[0], seed[1], seed[2] or 1]
    rate, stage_idx = 2, 0
    while m:
        k = min(4, m)
        n, height, width = m-k, m-k+rate, 1 << k
        prefix = f"stage {stage_idx} "
        salts = [derive_salt(w["hidingSalt"], stage_idx, i) for i in range(1 << height)]
        tables = [table, mask_table] if stage_idx == 0 else [table]
        rows, nodes = commitment(tables, salts, width, n, height)
        check(nodes[1], root, prefix + "shifted root")
        if stage_idx == 0:
            table = [add(a, mul192(gamma, b)) for a, b in zip(table, mask_table)]
        rs = []
        for i in range(k):
            label = prefix + f"sumcheck {i}"
            pair = take(label, 6)
            check(pair, quadratic_message(weights, table), label)
            seed = step(seed, 0x53554348, pair)
            rs.append(seed[:3])
            table = fold(table, [seed[:3]])
            weights = fold(weights, [seed[:3]])
        root = take(prefix + "folded root", 6)
        draw = step(seed, 0x4F4F44, root)
        z = [draw[0], draw[1], draw[2] or 1]
        ood = take(prefix + "ood", 3)
        check(ood, fold(table, deep_point(z, n))[0], prefix + "OOD answer")
        query_seed = step(draw, 0x594F4F44, ood)
        # The schedule opens the full budget, or every row of a smaller domain.
        # Row i is drawn from its own stratum of equal width.
        count = min(queries, 1 << height)
        block = (1 << height) // count
        indices = [i*block + step(query_seed, 0x515259, [i])[0] % block for i in range(count)]
        answers = []
        for j, i in enumerate(indices):
            expected_row = [x for col in rows[i] for x in flatten(col)]
            check(take(prefix + f"row {j}", 3 * len(tables) * width), expected_row, prefix + "RS row")
            y = fold(rows[i][0], rs)[0]
            if stage_idx == 0:
                y = add(y, mul192(gamma, fold(rows[i][1], rs)[0]))
            answers.append(y)
        for j, i in enumerate(indices):
            check(take(prefix + f"salt {j}", 6), salts[i], prefix + "leaf salt")
        check(take(prefix + "indices", count), indices, prefix + "Fiat–Shamir positions")
        aux = siblings(nodes, indices)
        check(take(prefix + "count", 1), [len(aux)//6], prefix + "digest count")
        if aux:
            check(take(prefix + "siblings", len(aux)), aux, prefix + "Steiner path")
        if n:
            seed = step(query_seed, 0x424154, flatten(answers))
            # The new constraints are the out-of-domain value followed by
            # the folded query responses, in the order sampled.
            coeff = ONE
            points = [deep_point(z, n)]
            points.extend(deep_point([(1 << height)+i, 0, 0], n) for i in indices)
            for pt in points:
                coeff = mul192(coeff, seed[:3])
                weights = [add(wt, mul192(coeff, b)) for wt, b in zip(weights, basis(pt))]
        m, rate, stage_idx = n, rate+1, stage_idx+1
    check(root, row_hash(table), "terminal commitment")
    check(pos, len(words), "end of proof")
    return fields


FLIP_C = r'''#include "verify.c"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
/* flip STATEMENT PROOF STRIDE CUT SHARD SHARDS: flip every STRIDE-th bit of
   the proof and verify each prefix whose length is a multiple of CUT bytes,
   taking every SHARDS-th of these cases from number SHARD on. A prefix is
   checked in an exact-size heap copy, so a sanitizer sees any read past its
   end. The harness may allocate. The receiver does not. */
static uint8_t *slurp(const char *path,size_t *n) {
  FILE *fp=fopen(path,"rb");
  if(!fp)exit(66);
  fseek(fp,0,SEEK_END);
  long size=ftell(fp);
  rewind(fp);
  uint8_t *p=malloc(size?(size_t)size:1);
  if(!p||fread(p,1,(size_t)size,fp)!=(size_t)size)exit(74);
  fclose(fp);
  *n=(size_t)size;
  return p;
}
int main(int argc,char **argv) {
  if(argc!=7)return 64;
  size_t sn,pn;
  uint8_t *stmt=slurp(argv[1],&sn),*proof=slurp(argv[2],&pn);
  size_t stride=strtoul(argv[3],NULL,10),cut=strtoul(argv[4],NULL,10);
  size_t shard=strtoul(argv[5],NULL,10),shards=strtoul(argv[6],NULL,10);
  unsigned long tried=0,rejected=0,cuts=0,short_rejected=0;
  int (*verify_fn)(const uint8_t *,size_t,const uint8_t *,size_t)=
    (sn>=48 && le(stmt+40)==APRF_LOG_QUERIES)?aurora_verify_circuit384
                                             :aurora_verify_circuit384_allow_test;
  if(verify_fn!=aurora_verify_circuit384 && !aurora_verify_circuit384(stmt,sn,proof,pn)) {
    puts("shipped verifier accepted non-shipped logQueries");
    return 1;
  }
  if(!stride||!cut||!shards||verify_fn(stmt,sn,proof,pn)) {
    puts("honest proof rejected");
    return 1;
  }
  for(size_t pos=shard*stride;pos<8*pn;pos+=shards*stride,tried++) {
    proof[pos>>3]^=(uint8_t)(1u<<(pos&7));
    if(verify_fn(stmt,sn,proof,pn))rejected++;
    else printf("ACCEPTED flip of byte %lu bit %u\n",(unsigned long)(pos>>3),(unsigned)(pos&7));
    proof[pos>>3]^=(uint8_t)(1u<<(pos&7));
  }
  for(size_t len=shard*cut;len<pn;len+=shards*cut,cuts++) {
    uint8_t *copy=malloc(len?len:1);
    if(!copy)exit(71);
    memcpy(copy,proof,len);
    if(verify_fn(stmt,sn,copy,len))short_rejected++;
    else printf("ACCEPTED truncation to %lu bytes\n",(unsigned long)len);
    free(copy);
  }
  if(verify_fn(stmt,sn,proof,pn)) {
    puts("honest proof rejected after the loops");
    return 1;
  }
  printf("flips %lu rejected %lu truncations %lu rejected %lu\n",
         tried,rejected,cuts,short_rejected);
  return 0;
}
'''

PROBE_C = r'''#include "verify.c"
/* Paint the stack below this frame, verify, then find the deepest byte that
   was written. Both helpers have the same frame, at the same depth. */
#define PAINT 65536u
static APRF_NOINLINE void paint(void) {
  volatile uint8_t pad[PAINT];
  for(size_t i=0;i<PAINT;i++)pad[i]=0xA5;
}
static APRF_NOINLINE size_t painted(void) {
  volatile uint8_t pad[PAINT];
  size_t i=0;
  while(i<PAINT&&pad[i]==0xA5)i++;
  return PAINT-i;
}
size_t aurora_probe(const uint8_t *stmt,size_t sn,const uint8_t *proof,size_t pn,int *rc) {
  int shipped=(sn>=48 && le(stmt+40)==APRF_LOG_QUERIES);
  paint();
  *rc=shipped?aurora_verify_circuit384(stmt,sn,proof,pn)
             :aurora_verify_circuit384_allow_test(stmt,sn,proof,pn);
  return painted();
}
size_t aurora_scratch_bytes(void) { return sizeof(AuroraCircuit384Scratch); }
size_t aurora_proof_limit(void) { return APRF_PROOF_LIMIT; }
size_t aurora_proof_max(void) { return APRF_PROOF_MAX; }
'''

EXAMPLE = dict(numWires=2, pubInputs=[[6, 0, 0]], shell=[],
               rows=[dict(left=dict(wires=[[0, ONE]]), right=dict(wires=[[1, ONE]]),
                          out=dict(inputs=[[0, ONE]]))])


class Tools:
    """The two Lean commands, the emitted C in four builds, and scratch space."""

    def __init__(self, args, root):
        self.root, self.cc, self.jobs = root, args.cc, args.jobs
        self.prover, self.verifier = args.bin_dir / "aurora-prove", args.bin_dir / "aurora-verify"
        shm = Path("/dev/shm")
        self.scratch = Path(tempfile.mkdtemp(prefix="circuit384-", dir=shm if shm.is_dir() else None))
        js = root / "example.json"
        js.write_text(json.dumps(EXAMPLE))
        run(self.prover, "--dynamic-stmt", js, "--emit-stmt", root / "example.bin",
            "--emit-c99", root / "verify.c")
        (root / "flip.c").write_text(FLIP_C)
        (root / "probe.c").write_text(PROBE_C)
        flags = [self.cc, "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"]
        print(" ".join(flags), flush=True)
        run(*flags, "-DAURORA_APROF_MAIN", root / "verify.c", "-o", root / "verify")
        run(*flags, "-ffreestanding", "-fPIC", "-shared", root / "verify.c", "-o", root / "verify.so")
        run(*flags, root / "flip.c", "-o", root / "flip")
        run(self.cc, "-std=c99", "-O1", "-g", "-Wall", "-Wextra", "-Werror",
            "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
            root / "flip.c", "-o", root / "flip-san")
        # The probe reads its own painted frame, which the compiler cannot see.
        run(self.cc, "-std=c99", "-O2", "-fPIC", "-shared", root / "probe.c", "-o", root / "probe.so")
        lib = ctypes.CDLL(str(root / "verify.so"))
        self.verify = lib.aurora_verify_circuit384
        self.verify_allow_test = lib.aurora_verify_circuit384_allow_test
        self.verify_scratch = lib.aurora_verify_circuit384_with_scratch
        self.verify_allow_test_scratch = lib.aurora_verify_circuit384_allow_test_with_scratch
        for fn in (self.verify, self.verify_allow_test):
            fn.argtypes = (ctypes.c_void_p, ctypes.c_size_t) * 2
            fn.restype = ctypes.c_int
        for fn in (self.verify_scratch, self.verify_allow_test_scratch):
            fn.argtypes = (*((ctypes.c_void_p, ctypes.c_size_t) * 2), ctypes.c_void_p)
            fn.restype = ctypes.c_int
        self.probe = ctypes.CDLL(str(root / "probe.so"))
        self.probe.aurora_probe.argtypes = (*self.verify.argtypes, ctypes.POINTER(ctypes.c_int))
        for name in ("aurora_probe", "aurora_scratch_bytes", "aurora_proof_limit", "aurora_proof_max"):
            getattr(self.probe, name).restype = ctypes.c_size_t
        check(self.probe.aurora_proof_limit(), LIMIT, "reader cap printed from Lean")
        check(self.probe.aurora_proof_max(), PROOF_MAX, "worst-case proof size printed from Lean")

    def close(self):
        shutil.rmtree(self.scratch, ignore_errors=True)

    def lean(self, stmt, proof):
        """Exit status of aurora-verify. One is a rejection; anything else is a fault."""
        return subprocess.run([self.verifier, "--test-profile", "--dynamic-stmt", stmt,
                               "--proof", proof], capture_output=True).returncode

    def both_reject(self, data, proof, label):
        if self.verify(data, len(data), proof, len(proof)) == 0:
            raise AssertionError(("C accepted", label))
        if self.verify_allow_test(data, len(data), proof, len(proof)) == 0:
            raise AssertionError(("C allow_test accepted", label))
        name = threading.get_ident()
        stmt, bad = self.scratch / f"bad-{name}.bin", self.scratch / f"bad-{name}.aprf"
        stmt.write_bytes(data)
        bad.write_bytes(proof)
        if subprocess.run([self.root / "verify", "--dynamic-stmt", stmt, "--proof", bad]).returncode == 0:
            raise AssertionError(("C driver accepted", label))
        if subprocess.run([self.root / "verify", "--test-profile", "--dynamic-stmt", stmt,
                           "--proof", bad]).returncode == 0:
            raise AssertionError(("C driver --test-profile accepted", label))
        rc = self.lean(stmt, bad)
        if rc != 1:
            raise AssertionError(("Lean did not reject", label, rc))

    def painted(self, data, raw):
        """Deepest stack byte the receiver wrote. The first call also pays for
        symbol binding and the thread-local scratch, so it is discarded."""
        rc = ctypes.c_int(1)
        used = [self.probe.aurora_probe(data, len(data), raw, len(raw), ctypes.byref(rc))
                for _ in range(3)][1:]
        check(rc.value, 0, "probe verdict")
        return max(used)


def odd_stride(units, wanted):
    """Largest odd stride that still visits at least `wanted` of `units`."""
    stride = max(1, units // wanted)
    return stride if stride % 2 else stride - 1


def lean_flips(t, stmt, proof, stride):
    """Number of flips aurora-verify rejected. It fails on the first one accepted."""
    def shard(i):
        out = run(t.verifier, "--test-profile", "--tamper-suite", "--dynamic-stmt", stmt,
                  "--proof", proof, "--flip-start", str(i*stride),
                  "--flip-stride", str(t.jobs*stride))
        return int(re.search(r"^PASS (\d+) single-bit proof mutations rejected", out, re.M)[1])

    with ThreadPoolExecutor(t.jobs) as pool:
        return sum(pool.map(shard, range(t.jobs)))


def c_flips(t, stmt, proof, stride, cut):
    """Run both builds of the C loop. Returns (flips, rejected, truncations, rejected)."""
    def shard(job):
        tool, i = job
        out = run(t.root / tool, stmt, proof, str(stride), str(cut), str(i),
                  str(t.jobs)).strip().splitlines()
        m = re.fullmatch(r"flips (\d+) rejected (\d+) truncations (\d+) rejected (\d+)", out[-1])
        if not m or len(out) != 1:
            raise AssertionError((tool, out[:8]))
        return tuple(map(int, m.groups()))

    counts = []
    with ThreadPoolExecutor(t.jobs) as pool:
        for tool in ("flip", "flip-san"):
            parts = pool.map(shard, [(tool, i) for i in range(t.jobs)])
            counts.append(tuple(map(sum, zip(*parts))))
    check(counts[1], counts[0], "sanitizer build counts")
    return counts[0]


def agree(t, name, stmt, proof):
    """One row of the agreement table for a statement and its honest proof."""
    data, raw = stmt.read_bytes(), proof.read_bytes()
    k = unpack(data[40:48])[0]
    began = time.perf_counter()
    check(t.lean(stmt, proof), 0, name + " Lean verdict")
    lean_seconds = time.perf_counter() - began
    began = time.perf_counter()
    if k == SHIPPED:
        check(t.verify(data, len(data), raw, len(raw)), 0, name + " C verdict")
        c_seconds = time.perf_counter() - began
        check(t.verify_allow_test(data, len(data), raw, len(raw)), 0, name + " C allow_test verdict")
        run(t.root / "verify", "--dynamic-stmt", stmt, "--proof", proof)
    else:
        check(t.verify_allow_test(data, len(data), raw, len(raw)), 0, name + " C allow_test verdict")
        c_seconds = time.perf_counter() - began
        if t.verify(data, len(data), raw, len(raw)) == 0:
            raise AssertionError((name + " C shipped accepted non-shipped profile", k))
        run(t.root / "verify", "--dynamic-stmt", stmt, "--proof", proof, expected=2)
        run(t.root / "verify", "--test-profile", "--dynamic-stmt", stmt, "--proof", proof)
    small = len(raw) <= 65536
    stride = 1 if small else odd_stride(8*len(raw), 20000)
    cut = 1 if small else odd_stride(len(raw), 4096)
    flips, c_rejected, cuts, short_rejected = c_flips(t, stmt, proof, stride, cut)
    tried = len(range(0, 8*len(raw), stride))
    check(flips, tried, name + " C flips visited")
    check(cuts, len(range(0, len(raw), cut)), name + " C truncations visited")
    check((c_rejected, short_rejected), (flips, cuts), name + " C mutation counts")
    lean_rejected = lean_flips(t, stmt, proof, stride)
    check(lean_rejected, tried, name + " Lean mutation counts")
    paired = 0
    for label, bad in (("last byte removed", raw[:-1]), ("last word removed", raw[:-8]),
                       ("half", raw[:len(raw)//16*8]), ("one appended word", raw + bytes(8)),
                       ("one appended byte", raw + b"\0")):
        t.both_reject(data, bad, f"{name}: {label}")
        paired += 1
    for other in sorted({(k + 1) % 9, (k + 8) % 9, SHIPPED if k != SHIPPED else TEST}):
        t.both_reject(set_log_queries(data, other), raw, f"{name}: logQueries {k} read as {other}")
        paired += 1
    print(f"AGREE {name}: logQueries={k} bytes={len(raw)} lean=accept c=accept "
          f"flips={tried} stride={stride} c_rejected={c_rejected} "
          f"lean_rejected={lean_rejected} "
          f"c_truncations={cuts} c_truncations_rejected={short_rejected} "
          f"paired_rejections={paired} stack_painted={t.painted(data, raw)} "
          f"lean_verify_s={lean_seconds:.3f} c_verify_s={c_seconds:.4f}", flush=True)


def negatives(t, s, w, raw, fields):
    """Both implementations must reject corruption in each independent section."""
    root, P = t.root, profile(s["logQueries"])
    stmt = statement_bytes(s)
    labels = []

    def reject(data, proof, label):
        labels.append(label)
        t.both_reject(data, proof, label)

    # Includes a non-codeword row (change one symbol) at every queried position,
    # and distinct modifications of the OOD answer and the folded commitment.
    for label, offset in fields.items():
        reject(stmt, flip(raw, offset), label)
        if label.endswith("indices") and fields[label.replace("indices", "count")] - offset >= 16:
            a, b = raw[offset:offset+8], raw[offset+8:offset+16]
            reject(stmt, raw[:offset] + b + raw[offset+8:], "duplicate query")
            reject(stmt, raw[:offset] + b + a + raw[offset+16:], "reordered queries")
        if label.endswith("folded root"):
            x, y = raw[offset:offset+48], raw[offset+48:offset+72]
            reject(stmt, raw[:offset] + y + x + raw[offset+72:], "OOD before folded root")
        if label.endswith("count"):
            reject(stmt, raw[:offset] + b"\xff"*8 + raw[offset+8:], "excess sibling count")
            end = offset + 8 + 48*unpack(raw[offset:offset+8])[0]
            reject(stmt, raw[:offset] + pack([(end - offset) // 48 + 1]) + raw[offset+8:end]
                   + bytes(48) + raw[end:], "one unused sibling")
    for key in ("hats and correction", "response"):
        for i in (1, 2, 3):
            reject(stmt, flip(raw, fields[key]+24*i), f"{key} field {i}")
    reject(stmt, raw[:-1], "partial word")
    reject(stmt, raw[:-8], "missing word")
    reject(stmt, raw + bytes(8), "extra word")
    reject(stmt, raw.ljust(LIMIT, b"\0"), "proof size cap")
    reject(stmt[:-1], raw, "short statement")
    reject(stmt + bytes(8), raw, "extra statement word")
    reject(stmt.ljust((WORDS + 1)*8, b"\0"), raw, "statement size cap")
    reject(flip(stmt, 6*8), raw, "changed public input")
    reject(flip(stmt, len(stmt)-1), raw, "changed coefficient" if s["rows"] else "public high limb")
    # The budget is a statement word. Every other value changes the digest,
    # and nine is above the largest admitted exponent.
    for other in range(10):
        if other != s["logQueries"]:
            reject(set_log_queries(stmt, other), raw, f"logQueries {other}")

    bad_stmt, witness = root / "bad.bin", root / "witness.bin"
    witness.write_bytes(witness_bytes(w))

    def reject_inputs(data, priv, label):
        bad_stmt.write_bytes(data)
        witness.write_bytes(priv)
        try:
            run(t.prover, *P, "--dynamic-stmt", bad_stmt, "--dynamic-wit", witness,
                "--out", root / "invalid.aprof", expected=1)
        except RuntimeError as exc:
            raise AssertionError(("prover failed to reject", label)) from exc

    if s["rows"]:
        reject_inputs(stmt, flip(witness_bytes(w), 16+24*(s["numWires"]-1)),
                      "unsatisfied last gate")
    reject_inputs(stmt, witness_bytes(w)[:-8], "short witness")
    reject_inputs(stmt, witness_bytes(w) + bytes(8), "trailing witness word")
    if s["rows"]:
        # Oversized dimensions must be rejected before allocation.
        for key, value in (("numWires", BANK + 1), ("pubInputs", [s["pubInputs"][0]]*(BANK + 1)),
                           ("rows", [s["rows"][-1]]*(BANK + 1))):
            changed = dict(s, **{key: value})
            data = statement_bytes(changed)
            reject(data, raw, "oversized " + key)
            reject_inputs(data, witness_bytes(w), "oversized " + key)
    if s["shell"]:
        src, digest, path = s["shell"][-1]["verifyMerkle256"]
        bad_ops = [dict(checkBoundary=[src, [0]*4]), dict(checkAuthenticatedInput=[src, [0]*4]),
                   dict(verifyMerkle256=[src, digest, [[path[0][0], False], path[1]]])]
        for op in bad_ops:
            changed = statement_bytes(dict(s, shell=[op]))
            reject(changed, raw, "failed " + next(iter(op)))
            reject_inputs(changed, witness_bytes(w), "failed " + next(iter(op)))
        # The zero coefficient keeps the equation unchanged. Admission must
        # still reject a reference beyond the declared bank.
        for key, limit in (("inputs", len(s["pubInputs"])), ("wires", s["numWires"])):
            first = s["rows"][0]
            left = dict(first["left"])
            left[key] = [*left[key], [limit, ZERO]]
            changed = statement_bytes(dict(s, rows=[dict(first, left=left), *s["rows"][1:]]))
            reject(changed, raw, "out-of-scope " + key)
            reject_inputs(changed, witness_bytes(w), "out-of-scope " + key)
    return len(labels)


def trial(t, args, rng, count, n, k):
    root, P = t.root, profile(k)
    s, w = circuit(rng, count, n, k)
    js, jw = root / "statement.json", root / "witness.json"
    stmt, wit, proof = root / "statement.bin", root / "witness.bin", root / "proof.aprof"
    js.write_text(json.dumps(s))
    jw.write_text(json.dumps(w))
    run(t.prover, *P, "--dynamic-stmt", js, "--dynamic-wit", jw, "--out", proof, "--emit-stmt", stmt)
    data, raw = stmt.read_bytes(), proof.read_bytes()
    check(data, statement_bytes(s), "statement serialization")
    run(t.verifier, *P, "--dynamic-stmt", js, "--proof", proof)
    run(t.verifier, *P, "--dynamic-stmt", js, "--dynamic-wit", jw, "--proof", proof, expected=2)
    # Public serialization alone must produce the identical statement.
    copy = root / "statement-only.bin"
    run(t.prover, *P, "--dynamic-stmt", js, "--emit-stmt", copy)
    check(copy.read_bytes(), data, "public serialization without a witness")
    if k == SHIPPED:
        # An omitted field means the shipped budget.
        js.write_text(json.dumps({key: v for key, v in s.items() if key != "logQueries"}))
        run(t.prover, "--dynamic-stmt", js, "--emit-stmt", copy)
        check(copy.read_bytes(), data, "omitted logQueries")
    else:
        # Below the shipped budget both Lean and C commands reject unless test profile is named.
        run(t.verifier, "--dynamic-stmt", stmt, "--proof", proof, expected=1)
        run(t.prover, "--dynamic-stmt", js, "--emit-stmt", copy, expected=1)
        run(root / "verify", "--dynamic-stmt", stmt, "--proof", proof, expected=2)
        if t.verify(data, len(data), raw, len(raw)) == 0:
            raise AssertionError(("aurora_verify_circuit384 accepted test profile", k))
        check(t.verify_allow_test(data, len(data), raw, len(raw)), 0,
              "aurora_verify_circuit384_allow_test acceptance")
        scratch = ctypes.create_string_buffer(t.probe.aurora_scratch_bytes())
        if t.verify_scratch(data, len(data), raw, len(raw), scratch) == 0:
            raise AssertionError(("aurora_verify_circuit384_with_scratch accepted test profile", k))
        check(t.verify_allow_test_scratch(data, len(data), raw, len(raw), scratch), 0,
              "aurora_verify_circuit384_allow_test_with_scratch acceptance")
    run(t.prover, *P, "--legacy-contraction", "--dynamic-stmt", js,
        "--dynamic-wit", jw, "--out", proof, expected=2)
    run(t.verifier, *P, "--legacy-contraction", "--dynamic-stmt", js, "--proof", proof, expected=2)
    run(root / "verify", "--legacy-contraction", "--dynamic-stmt", stmt, "--proof", proof,
        expected=64)

    for fresh in (False, True):
        if fresh:
            w["hidingSalt"] = [rng.getrandbits(64) for _ in range(6)]
        wit.write_bytes(witness_bytes(w))
        run(t.prover, *P, "--dynamic-stmt", stmt, "--dynamic-wit", wit, "--out", proof)
        run(t.verifier, *P, "--dynamic-stmt", stmt, "--proof", proof)
        run(root / "verify", *P, "--dynamic-stmt", stmt, "--proof", proof)
        bs = proof.read_bytes()
        if k == SHIPPED:
            check(t.verify(data, len(data), bs, len(bs)), 0, "C API acceptance")
        else:
            if t.verify(data, len(data), bs, len(bs)) == 0:
                raise AssertionError(("C shipped API accepted non-shipped profile", k))
        check(t.verify_allow_test(data, len(data), bs, len(bs)), 0, "C allow_test API acceptance")
        check(stmt.read_bytes(), data, "statement unchanged")
        positions = check_transcript(s, w, bs)
        if fresh:
            if bs[56:104] == raw[56:104]:
                raise AssertionError("fresh salt left the committed root unchanged")
        else:
            check(bs, raw, "binary and JSON proof parity")
            fields = positions

    paired = negatives(t, s, w, raw, fields)
    print(f"PASS rows={count} wires={n} logQueries={k} bytes={len(raw)} both salts, "
          f"{paired} paired rejections", flush=True)
    if not args.quick:
        proof.write_bytes(raw)
        flips, rejected, cuts, short = c_flips(t, stmt, proof, 1, 1)
        check((rejected, short), (flips, cuts), "C mutation counts")
        print(f"PASS C rejected {flips} one-bit flips and {cuts} truncations, "
              "with and without sanitizers", flush=True)


def boundary_kinds(t, rng):
    """All four boundary tags. Two of them exist only in the binary format."""
    s, w = circuit(rng, 5, 8, TEST)
    x = [rng.getrandbits(64) for _ in range(4)]
    s["shell"] = [{key: [x, x]} for key in BOUNDARY_TAGS]
    stmt, wit, proof = t.root / "kinds.bin", t.root / "kinds-wit.bin", t.root / "kinds.aprof"
    data = statement_bytes(s)
    stmt.write_bytes(data)
    wit.write_bytes(witness_bytes(w))
    run(t.prover, "--test-profile", "--dynamic-stmt", stmt, "--dynamic-wit", wit, "--out", proof)
    raw = proof.read_bytes()
    check(t.lean(stmt, proof), 0, "Lean verdict on four boundary kinds")
    if t.verify(data, len(data), raw, len(raw)) == 0:
        raise AssertionError("C shipped API accepted logQueries=2 on boundary kinds")
    check(t.verify_allow_test(data, len(data), raw, len(raw)), 0, "C verdict on four boundary kinds")
    for key in (*BOUNDARY_TAGS, 0, 6):
        op = {key: [x, x if isinstance(key, int) else [0]*4]}
        label = f"unsupported shell tag {key}" if isinstance(key, int) else f"unequal {key}"
        t.both_reject(statement_bytes(dict(s, shell=[op])), raw, label)
    print("PASS boundary tags 1, 3, 4 and 5 accepted when equal; unequal digests and "
          "tags 0 and 6 rejected by both", flush=True)


def profiles(t, rng):
    for k in range(SHIPPED + 1):
        s, w = circuit(rng, 5, 8, k)
        stmt, wit, proof = (t.root / f"q{k}.{ext}" for ext in ("stmt.bin", "wit.bin", "aprf"))
        stmt.write_bytes(statement_bytes(s))
        wit.write_bytes(witness_bytes(w))
        run(t.prover, "--test-profile", "--dynamic-stmt", stmt, "--dynamic-wit", wit, "--out", proof)
        check_transcript(s, w, proof.read_bytes())
        agree(t, f"5 rows, 8 wires, logQueries {k}", stmt, proof)


def workloads(t):
    for label, P in (("shipped", []), ("test", ["--test-profile"])):
        out = t.root / label
        print(run(t.prover, *P, "--all-workloads", "--out-dir", out), end="", flush=True)
        for name in ("w1", "w2", "w3", "factor", "book"):
            agree(t, f"{name} {label}", out / f"{name}.stmt.bin", out / f"{name}.aprf")


def maximum(rng):
    """As many wires and rows as a statement may have. Every row is present
    and 4,096 gates are spread over the whole range, the first and last rows
    and the last wire included."""
    def vector(k=3):
        return [rng.getrandbits(64) for _ in range(k)]

    n = BANK
    public = [vector(), vector()]
    active = sorted({0, 1, n//2 - 1, n//2, n-1, *rng.sample(range(n), 4091)})
    free = n - len(active)
    private = [vector() for _ in range(free)]
    rows = [dict(left={}, right={}, out={}) for _ in range(n)]
    for j, r in enumerate(active):
        left = dict(wires=[[rng.randrange(free), vector()]])
        right = dict(wires=[[rng.randrange(free), vector()]])
        if j < 2:
            left.update(offset=vector(), inputs=[[j, vector()]])
        private.append(mul192(affine(left, public, private), affine(right, public, private)))
        rows[r] = dict(left=left, right=right, out=dict(wires=[[free + j, ONE]]))
    s = dict(numWires=n, pubInputs=public, rows=rows, shell=[], logQueries=SHIPPED)
    check(len(statement_bytes(s)) <= 8*WORDS, True, "statement word limit")
    return s, dict(privWires=private, hidingSalt=vector(6))


def wide(rng):
    """As many public inputs as a statement may have. A single gate at row
    n/2 tests the last active bit of the cubic rounds and the last wire."""
    n = BANK
    at_end = [[n-1, ONE]]
    final = dict(left=dict(wires=at_end), right=dict(wires=at_end), out=dict(inputs=at_end))
    x = [0xffffffffffffffff, 0x8000000000000000, 1]
    s = dict(numWires=n, pubInputs=[ZERO]*(n-1) + [mul192(x, x)], shell=[], logQueries=SHIPPED,
             rows=[dict(left={}, right={}, out={})]*(n//2) + [final])
    return s, dict(privWires=[ZERO]*(n-1) + [x], hidingSalt=[rng.getrandbits(64) for _ in range(6)])


def large(t, name, s, w):
    """Prove once at the shipped budget, time both commands, then compare."""
    slug = name.split()[0]
    stmt, wit, proof = (t.root / f"{slug}.{ext}" for ext in ("stmt.bin", "wit.bin", "aprf"))
    stmt.write_bytes(statement_bytes(s))
    wit.write_bytes(witness_bytes(w))
    d, m = depth_of(s)
    began = time.perf_counter()
    run(t.prover, "--dynamic-stmt", stmt, "--dynamic-wit", wit, "--out", proof)
    prove = time.perf_counter() - began
    began = time.perf_counter()
    run(t.verifier, "--dynamic-stmt", stmt, "--proof", proof)
    verify = time.perf_counter() - began
    print(f"TIME {name}: wires={s['numWires']} inputs={len(s['pubInputs'])} rows={len(s['rows'])} "
          f"cubic_rounds={d} whir_variables={m} statement_bytes={stmt.stat().st_size} "
          f"proof_bytes={proof.stat().st_size} prove_s={prove:.2f} verify_s={verify:.2f} "
          f"uptime={run('uptime').strip()}", flush=True)
    agree(t, name, stmt, proof)
    # A witness that breaks the last gate must not yield a proof.
    last = max(i for row in s["rows"] for i, _ in row["out"].get("wires", []) + row["left"].get("wires", []))
    wit.write_bytes(flip(witness_bytes(w), 16 + 24*last))
    run(t.prover, "--dynamic-stmt", stmt, "--dynamic-wit", wit, "--out", t.root / "invalid.aprf",
        expected=1)
    wit.write_bytes(witness_bytes(w))


def stack(t):
    """Per-function frames and the heaviest call chain, from GCC's own
    accounting of the optimized freestanding build."""
    work = t.root / "stack"
    work.mkdir(exist_ok=True)
    run(t.cc, "-std=c99", "-O2", "-ffreestanding", "-fstack-usage", "-fcallgraph-info=su",
        "-c", t.root / "verify.c", "-o", "verify.o", cwd=work)
    undefined = [line.split()[-1] for line in run("nm", "-u", work / "verify.o").splitlines()]
    text = next(work.glob("*.ci")).read_text()
    frames, calls = {}, {}
    for title, label in re.findall(r'node: \{ title: "([^"]+)" label: "([^"]*)"', text):
        size = re.search(r"(\d+) bytes \(([\w,]+)\)", label)
        # "dynamic,bounded" is a frame that pushes call arguments. Its figure
        # is the bound. Plain "dynamic" would be an unbounded adjustment.
        if size and size[2] not in ("static", "dynamic,bounded"):
            raise AssertionError(("unbounded frame", title, label))
        frames[title] = int(size[1]) if size else None
    for src, dst in re.findall(r'edge: \{ sourcename: "([^"]+)" targetname: "([^"]+)"', text):
        calls.setdefault(src, set()).add(dst)
    external = sorted(name for name, size in frames.items() if size is None)
    active = []

    def deepest(name):
        if name in active:
            raise AssertionError(("recursion", active, name))
        active.append(name)
        best = max((deepest(callee) for callee in sorted(calls.get(name, ()))),
                   key=lambda chain: chain[0], default=(0, []))
        active.pop()
        return (frames.get(name) or 0) + best[0], [name, *best[1]]

    entry = next(name for name in frames if name.split(":")[-1] == "aurora_verify_circuit384")
    total, chain = deepest(entry)
    short = [f"{name.split(':')[-1]} {frames[name]}" for name in chain]
    print(f"STACK call-graph bound {total} bytes: " + " > ".join(short), flush=True)
    print(f"STACK functions={len(frames)} largest frames: " + ", ".join(
        f"{name.split(':')[-1]} {size}" for name, size in
        sorted(frames.items(), key=lambda item: -(item[1] or 0))[:6]), flush=True)
    print(f"STACK calls outside the translation unit: {external or 'none'}; "
          f"undefined symbols in the object: {undefined or 'none'}", flush=True)
    print(f"STATIC scratch={t.probe.aurora_scratch_bytes()} bytes (thread-local in the "
          f"four-argument entry point, caller-provided in the five-argument one); "
          f"driver proof buffer={t.probe.aurora_proof_max()} bytes; "
          f"driver statement buffer={8*WORDS} bytes; reader cap={t.probe.aurora_proof_limit()} bytes",
          flush=True)
    return total


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--bin-dir", type=Path, default=Path(".lake/build/bin"))
    parser.add_argument("--cc", default="gcc")
    parser.add_argument("--seed", type=int, default=20261221)
    parser.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 2) // 2),
                        help="processes run at once in each mutation loop")
    parser.add_argument("--keep", type=Path, help="write proofs and the emitted C here and keep them")
    cases = parser.add_mutually_exclusive_group()
    cases.add_argument("--quick", action="store_true", help="skip exhaustive C bit flips and truncations")
    cases.add_argument("--profiles", action="store_true", help="one circuit at each logQueries 0..8")
    cases.add_argument("--workloads", action="store_true", help="the five shipped workloads, both profiles")
    cases.add_argument("--large", action="store_true", help="depth-11 and maximum statements")
    cases.add_argument("--boundary", action="store_true", help="16,384 public inputs and 16 WHIR folds")
    cases.add_argument("--stack", action="store_true", help="stack bound and buffer sizes only")
    args = parser.parse_args()
    if not sys.platform.startswith("linux"):
        parser.error("use a Linux build host for the compiled differential test")
    rng = random.Random(args.seed)
    print(f"seed={args.seed}", flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        root = args.keep.resolve() if args.keep else Path(tmp)
        root.mkdir(parents=True, exist_ok=True)
        t = Tools(args, root)
        try:
            stack(t)
            if args.stack:
                return
            if args.profiles:
                profiles(t, rng)
            elif args.workloads:
                workloads(t)
            elif args.large:
                large(t, "depth11 (300 rows, 700 wires)", *circuit(rng, 300, 700))
                large(t, "maximum (16,384 rows, 16,384 wires)", *maximum(rng))
            elif args.boundary:
                large(t, "wide (8,193 rows, 16,384 wires, 16,384 inputs)", *wide(rng))
            else:
                for k in (TEST, SHIPPED):
                    for count, n in [(5, 8), (17, 127), (1, 2), (0, 0)]:
                        trial(t, args, rng, count, n, k)
                boundary_kinds(t, rng)
        finally:
            t.close()


if __name__ == "__main__":
    main()
