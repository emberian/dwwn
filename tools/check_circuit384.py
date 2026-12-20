#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""Exercise the circuit APRF CLI, an independent transcript oracle and emitted C99.

Use on Linux with built aurora-prove and aurora-verify binaries. Test randomness
is reproducible and unsuitable for private inputs outside this harness.
"""
import argparse
import ctypes
from functools import lru_cache
import json
from pathlib import Path
import random
import struct
import subprocess
import sys
import tempfile

from check_leaf_frames import leaf, pack, parent, permute


ZERO = [0, 0, 0]
ONE = [1, 0, 0]
LIMIT = 46080


def run(*args, expected=0):
    proc = subprocess.run(args, capture_output=True, text=True)
    if proc.returncode != expected:
        raise RuntimeError((args, expected, proc.returncode, proc.stdout, proc.stderr))
    return proc.stdout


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
    words = [0x32534D54525541, s["numWires"], len(s["pubInputs"]),
             len(s["rows"]), len(s["shell"]), *flatten(s["pubInputs"])]
    for op in s["shell"]:
        if "checkBoundary" in op:
            words.extend([1, *flatten(op["checkBoundary"])])
        else:
            src, root, path = op["verifyMerkle256"]
            words.extend([2, *src, *root, len(path)])
            for sibling, right in path:
                words.extend([*sibling, int(right)])
    for row in s["rows"]:
        for key in ("left", "right", "out"):
            a = row[key]
            inputs, wires = a.get("inputs", []), a.get("wires", [])
            words.extend([*a.get("offset", ZERO), len(inputs), len(wires)])
            for index, k in inputs + wires:
                words.extend([index, *k])
    return pack(words)


def witness_bytes(w):
    xs = w["privWires"]
    return pack([0x32544957525541, len(xs), *flatten(xs), *w["hidingSalt"]])


def affine(a, public, private):
    acc = a.get("offset", ZERO)
    for key, values in (("inputs", public), ("wires", private)):
        for i, k in a.get(key, []):
            acc = add(acc, mul192(k, values[i]))
    return acc


def circuit(rng, count, n):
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
        shell = [dict(checkBoundary=[x, x]),
                 dict(verifyMerkle256=[x, digest, [[y, True], [z, False]]])]
    check(len(private), n, "wire count")
    return (dict(numWires=n, pubInputs=public, rows=rows, shell=shell),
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


def commitment(table, width, n, height):
    half = 1 << height
    rows = [code_row(table, width, n, half+i) for i in range(half)]
    nodes = [None] * half + [row_hash(row) for row in rows]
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

    def take(label, count):
        nonlocal pos
        fields[label] = 8 * pos
        pos += count
        if pos > len(words):
            raise ValueError(("short proof", label))
        return words[pos-count:pos]

    check(take("magic", 1), [0x325046525541], "proof magic")
    digest = step([0]*6, 0x53544D54, unpack(statement_bytes(s)))
    check(take("statement", 6), digest, "public statement")
    root = take("root", 6)
    d = (max(1, len(s["rows"])) - 1).bit_length()
    m = max(8, 1 + (s["numWires"] + 3*d + 6).bit_length())
    table = list(w["privWires"])
    table.extend(step(w["hidingSalt"], 0x504144, [i])[:3] for i in range(len(table), 1 << m))
    messages = [take(f"cubic {i}", 9) for i in range(d)]
    opening = take("hats and correction", 12)
    response = take("response", 12)
    seed, weights = opening_check(s, table, messages, opening, response,
                                  step(digest, 0x524F4F54, root))
    rate = 2
    while m:
        k = min(4, m)
        n, height, width = m-k, m-k+rate, 1 << k
        prefix = f"stage {rate-2} "
        rows, nodes = commitment(table, width, n, height)
        check(nodes[1], root, prefix + "shifted root")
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
        block = 1 << (height-2)
        indices = [i*block + step(query_seed, 0x515259, [i])[0] % block for i in range(4)]
        answers = []
        for i in indices:
            check(take(prefix + f"row {i}", 3*width), flatten(rows[i]), prefix + "RS row")
            answers.append(fold(rows[i], rs)[0])
        check(take(prefix + "indices", 4), indices, prefix + "Fiat–Shamir positions")
        aux = siblings(nodes, indices)
        check(take(prefix + "count", 1), [len(aux)//6], prefix + "digest count")
        if aux:
            check(take(prefix + "siblings", len(aux)), aux, prefix + "Steiner path")
        if n:
            seed = step(query_seed, 0x424154, flatten(answers))
            # The new constraints are the out-of-domain value followed by
            # the four folded query responses, in the order sampled.
            coeff = ONE
            points = [deep_point(z, n)]
            points.extend(deep_point([(1 << height)+i, 0, 0], n) for i in indices)
            for pt in points:
                coeff = mul192(coeff, seed[:3])
                weights = [add(wt, mul192(coeff, b)) for wt, b in zip(weights, basis(pt))]
        m, rate = n, rate+1
    check(root, row_hash(table), "terminal commitment")
    check(pos, len(words), "end of proof")
    return fields


def compile_verifier(root, cc):
    flags = [cc, "-std=c99", "-O2", "-Wall", "-Werror"]
    print(" ".join(flags), flush=True)
    src = root / "verify.c"
    run(*flags, "-DAURORA_APROF_MAIN", src, "-o", root / "verify")
    run(*flags, "-ffreestanding", "-fPIC", "-shared", src, "-o", root / "verify.so")
    verify = ctypes.CDLL(str(root / "verify.so")).aurora_verify_circuit384
    verify.argtypes = (ctypes.c_void_p, ctypes.c_size_t) * 2
    verify.restype = ctypes.c_int
    return verify


def exhaustive(verify, stmt, raw):
    buf = (ctypes.c_uint8 * len(raw)).from_buffer_copy(raw)
    for pos in range(len(raw)):
        if verify(stmt, len(stmt), buf, pos) == 0:
            raise AssertionError(("C accepted truncation", pos))
        for bit in range(8):
            buf[pos] ^= 1 << bit
            if verify(stmt, len(stmt), buf, len(raw)) == 0:
                raise AssertionError(("C accepted mutated proof", pos, bit))
            buf[pos] ^= 1 << bit
    check(verify(stmt, len(stmt), buf, len(raw)), 0, "C re-verify after flips")


def negatives(root, prover, verifier, verify, s, w, raw, fields):
    """Both implementations must reject corruption in each independent section."""
    stmt = statement_bytes(s)
    bad_stmt, bad_proof = root / "bad.bin", root / "bad.aprof"
    labels = []

    def reject(data, proof, label):
        labels.append(label)
        if verify(data, len(data), proof, len(proof)) == 0:
            raise AssertionError(("C accepted", label))
        bad_stmt.write_bytes(data)
        bad_proof.write_bytes(proof)
        try:
            run(verifier, "--dynamic-stmt", bad_stmt, "--proof", bad_proof, expected=1)
        except RuntimeError as exc:
            raise AssertionError(("Lean failed to reject", label)) from exc

    # Includes a non-codeword row (change one symbol) at every queried position,
    # and distinct modifications of the OOD answer and the folded commitment.
    for label, offset in fields.items():
        reject(stmt, flip(raw, offset), label)
        if label.endswith("indices"):
            a, b = raw[offset:offset+8], raw[offset+8:offset+16]
            reject(stmt, raw[:offset] + b + raw[offset+8:], "duplicate query")
            reject(stmt, raw[:offset] + b + a + raw[offset+16:], "reordered queries")
        if label.endswith("folded root"):
            x, y = raw[offset:offset+48], raw[offset+48:offset+72]
            reject(stmt, raw[:offset] + y + x + raw[offset+72:], "OOD before folded root")
        if label.endswith("count"):
            reject(stmt, raw[:offset] + b"\xff"*8 + raw[offset+8:], "excess sibling count")
    for key in ("hats and correction", "response"):
        for i in (1, 2, 3):
            reject(stmt, flip(raw, fields[key]+24*i), f"{key} field {i}")
    reject(stmt, raw[:-1], "partial word")
    reject(stmt, raw[:-8], "missing word")
    reject(stmt, raw + bytes(8), "extra word")
    reject(stmt, raw.ljust(LIMIT, b"\0"), "proof size cap")
    reject(stmt[:-1], raw, "short statement")
    reject(stmt + bytes(8), raw, "extra statement word")
    reject(stmt.ljust(65537*8, b"\0"), raw, "statement size cap")
    reject(flip(stmt, 5*8), raw, "changed public input")
    reject(flip(stmt, len(stmt)-1), raw, "changed coefficient" if s["rows"] else "public high limb")

    witness = root / "witness.bin"
    witness.write_bytes(witness_bytes(w))

    def reject_inputs(data, priv, label):
        bad_stmt.write_bytes(data)
        witness.write_bytes(priv)
        try:
            run(prover, "--dynamic-stmt", bad_stmt, "--dynamic-wit", witness,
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
        for key, value in (("numWires", 4097), ("pubInputs", [s["pubInputs"][0]]*4097),
                           ("rows", [s["rows"][-1]]*4097)):
            changed = dict(s, **{key: value})
            data = statement_bytes(changed)
            reject(data, raw, "oversized " + key)
            reject_inputs(data, witness_bytes(w), "oversized " + key)
    if s["shell"]:
        _, merkle = s["shell"]
        src, digest, path = merkle["verifyMerkle256"]
        bad_ops = [dict(checkBoundary=[src, [0]*4]),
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


def trial(root, args, rng, count, n, verify):
    prover, verifier = args.bin_dir / "aurora-prove", args.bin_dir / "aurora-verify"
    s, w = circuit(rng, count, n)
    js, jw = root / "statement.json", root / "witness.json"
    stmt, wit, proof = root / "statement.bin", root / "witness.bin", root / "proof.aprof"
    js.write_text(json.dumps(s))
    jw.write_text(json.dumps(w))
    emit = ["--emit-c99", root / "verify.c"] if verify is None else []
    run(prover, "--dynamic-stmt", js, "--dynamic-wit", jw, "--out", proof,
        "--emit-stmt", stmt, *emit)
    if verify is None:
        verify = compile_verifier(root, args.cc)
    data, raw = stmt.read_bytes(), proof.read_bytes()
    check(data, statement_bytes(s), "statement serialization")
    run(verifier, "--dynamic-stmt", js, "--proof", proof)
    run(verifier, "--dynamic-stmt", js, "--dynamic-wit", jw, "--proof", proof, expected=2)
    # Public serialization alone must produce the identical statement.
    copy = root / "statement-only.bin"
    run(prover, "--dynamic-stmt", js, "--emit-stmt", copy)
    check(copy.read_bytes(), data, "public serialization without a witness")
    run(prover, "--dynamic-stmt", js, "--dynamic-wit", jw,
        "--derive-stmt", root / "derived.bin", expected=2)

    run(prover, "--legacy-contraction", "--dynamic-stmt", js,
        "--dynamic-wit", jw, "--out", proof, expected=2)
    run(verifier, "--legacy-contraction", "--dynamic-stmt", js, "--proof", proof, expected=2)
    run(root / "verify", "--legacy-contraction", "--dynamic-stmt", stmt, "--proof", proof,
        expected=64)

    for fresh in (False, True):
        if fresh:
            w["hidingSalt"] = [rng.getrandbits(64) for _ in range(6)]
        wit.write_bytes(witness_bytes(w))
        run(prover, "--dynamic-stmt", stmt, "--dynamic-wit", wit, "--out", proof)
        run(verifier, "--dynamic-stmt", stmt, "--proof", proof)
        run(root / "verify", "--dynamic-stmt", stmt, "--proof", proof)
        bs = proof.read_bytes()
        check(verify(data, len(data), bs, len(bs)), 0, "C API acceptance")
        check(stmt.read_bytes(), data, "statement unchanged")
        positions = check_transcript(s, w, bs)
        if fresh:
            if bs[56:104] == raw[56:104]:
                raise AssertionError("fresh salt left the committed root unchanged")
        else:
            check(bs, raw, "binary and JSON proof parity")
            fields = positions

    paired = negatives(root, prover, verifier, verify, s, w, raw, fields)
    print(f"PASS rows={count} wires={n} bytes={len(raw)} both salts, {paired} paired rejections",
          flush=True)
    if not args.quick:
        exhaustive(verify, data, raw)
        print(f"PASS C rejected {8*len(raw)} one-bit flips and {len(raw)} truncations", flush=True)
    if args.lean_flips:
        # Reuse the first salt so the two exhaustive loops test identical bytes.
        proof.write_bytes(raw)
        output = run(verifier, "--tamper-suite", "--dynamic-stmt", stmt, "--proof", proof)
        check(output.strip(), f"PASS {8*len(raw)} single-bit proof mutations rejected",
              "Lean mutation count")
        print(f"PASS Lean rejected the same {8*len(raw)} proof bit flips", flush=True)
    return verify


def boundary(root, args):
    """Exercise all 14 WHIR challenges without rebuilding a 16,384-cell FFT in Python."""
    prover, verifier = args.bin_dir / "aurora-prove", args.bin_dir / "aurora-verify"
    n = 4096
    at_end = [[n-1, ONE]]
    final = dict(left=dict(wires=at_end), right=dict(wires=at_end), out=dict(inputs=at_end))
    empty = dict(left={}, right={}, out={})
    x = [0xffffffffffffffff, 0x8000000000000000, 1]
    public = [ZERO]*(n-1) + [mul192(x, x)]
    # d=12. A single nontrivial row at index 2048 tests the last active bit.
    s = dict(numWires=n, pubInputs=public, rows=[empty]*2048+[final], shell=[])
    w = dict(privWires=[ZERO]*(n-1)+[x], hidingSalt=list(range(6)))
    data = statement_bytes(s)
    stmt, wit, proof = root / "boundary.bin", root / "boundary-wit.bin", root / "boundary.aprof"
    stmt.write_bytes(data)
    wit.write_bytes(witness_bytes(w))
    run(prover, "--dynamic-stmt", stmt, "--dynamic-wit", wit, "--out", proof,
        "--emit-c99", root / "verify.c")
    verify = compile_verifier(root, args.cc)
    run(verifier, "--dynamic-stmt", stmt, "--proof", proof)
    raw = proof.read_bytes()
    check(verify(data, len(data), raw, len(raw)), 0, "full-size C verification")
    for offset in (104 + 11*72, len(raw)-1):
        bad = flip(raw, offset)
        proof.write_bytes(bad)
        run(verifier, "--dynamic-stmt", stmt, "--proof", proof, expected=1)
        if verify(data, len(data), bad, len(bad)) == 0:
            raise AssertionError(("C accepted a boundary mutation", offset))
    wit.write_bytes(flip(witness_bytes(w), 16 + 24*(n-1)))
    run(prover, "--dynamic-stmt", stmt, "--dynamic-wit", wit, "--out", proof, expected=1)
    print(f"PASS 4096 wires, 4096 inputs, 2049 rows, 14 WHIR folds, bytes={len(raw)}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path, default=Path(".lake/build/bin"))
    parser.add_argument("--cc", default="gcc")
    parser.add_argument("--seed", type=int, default=20261220)
    cases = parser.add_mutually_exclusive_group()
    cases.add_argument("--quick", action="store_true", help="skip exhaustive C bit flips and truncations")
    cases.add_argument("--boundary", action="store_true", help="run only the 14-fold boundary case")
    cases.add_argument("--lean-flips", action="store_true",
                       help="exhaustively match Lean and C proof flips on the five-row circuit")
    args = parser.parse_args()
    if not sys.platform.startswith("linux"):
        parser.error("use a Linux build host for the compiled differential test")
    rng = random.Random(args.seed)
    print(f"seed={args.seed}", flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        if args.boundary:
            return boundary(Path(tmp), args)
        verify = None
        for count, n in [(5, 8), (17, 127), (1, 2), (0, 0)]:
            verify = trial(Path(tmp), args, rng, count, n, verify)
            if args.lean_flips:
                break


if __name__ == "__main__":
    main()
