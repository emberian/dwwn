#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""Differential checks for DreggFi governance, track records, floors and provenance.

Build Aurora.Protocol.DreggFi.FutarchySharpeProvenance first. Run
python3 tools/dreggfi_moonshot_checks.py --lean on the build machine.
Use --reference-only to run just the exact Python oracles and their controls.
"""
from __future__ import annotations

import argparse
import json
import subprocess
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import ceil, floor, isqrt, lcm
from pathlib import Path
from statistics import mean, pvariance
from typing import Iterator

if __package__:
    from .dreggfi_diffo import Case, Order, clear, spline
else:
    from dreggfi_diffo import Case, Order, clear, spline


def cone_cases() -> Iterator[Case]:
    """Invert the cubic moment map on grid 3 over the whole price simplex."""
    for x, y, z in combinations(range(30), 3):
        _, b, c, d = price = [x, y-x-1, z-y-1, 29-z]
        # The price distribution is binomial(3, K/3) mixed over K in {0,1,2,3}.
        # Recover E[K^j] from the factorial moments of that distribution.
        m1 = F(b + 2*c + 3*d, 27)
        m2 = F(c + 3*d, 9)
        m3 = F(d)
        w3 = (m3 - 3*m2 + 2*m1) / 6
        w2 = (m2 - m1) / 2 - 3*w3
        w1 = m1 - 2*w2 - 3*w3
        weights = [1-w1-w2-w3, w1, w2, w3]
        # Negative weights certify infeasibility. Try to fool the checker by
        # dropping just these atoms and retaining every positive component.
        mass = lcm(*(w.denominator for w in weights))
        atoms = [(t, int(w * mass)) for t, w in enumerate(weights) if w > 0]
        reconstruction = [sum(w * spline(3, t)[i] for t, w in atoms) for i in range(4)]
        possible = min(weights) >= 0
        if possible != (reconstruction == [v * sum(w for _, w in atoms) for v in price]):
            raise ValueError(f"moment inversion disagrees with Bernstein expansion: {price}")
        yield [*price, *(v for atom in atoms for v in atom)], [int(possible)]
    for count in range(6):
        yield [27, 0, 0, 0] + [0, 1] * count, [int(1 <= count <= 4)]
    yield [27, 0, 0, 0, 0, 1, 3, 0], [0]


def regret(depth: int, reference: int, report: int) -> int:
    """Expected excess square loss over a two-point fair outcome law."""
    if depth == 0:
        return 0
    fair, quote = F(reference, depth), F(report, depth)
    lo = floor(fair)
    outcomes = ((lo, lo + 1 - fair), (lo + 1, fair - lo))
    loss = depth * sum(p * ((quote-y)**2 - (fair-y)**2) for y, p in outcomes)
    if loss != depth * (quote-fair)**2 or (report != reference and loss <= 0):
        raise ValueError("improper score")
    return ceil(loss)


def score_cases() -> Iterator[Case]:
    def costs(yes, no):
        # Same fair mean with asymmetric outcome masses of one and two.
        return [regret(*yes), regret(*no), *(3*(x-r)**2 for _, r, x in (yes, no))]

    for cy, cn, y, n, hurdle in product(range(5), range(5), range(-4, 5), range(-4, 5), (0, 1, 2)):
        yes, no = (cy, cy - 2, y), (cn, 3 - cn, n)
        ok = cy > 0 and cn > 0 and F(y, cy) >= F(n, cn) + hurdle
        yield [*yes, *no, hurdle], [int(ok), *costs(yes, no)]
    # Exact one-unit hurdle miss beyond binary64 precision.
    p = 2**128
    for gap in (-1, 0, 1):
        yes, no = (p, 0, p + gap), (p, p, 0)
        yield [*yes, *no, 1], [int(gap >= 0), *costs(yes, no)]


def decision_cases() -> Iterator[Case]:
    """Exact expected KPI, in unscaled units. Late reports oppose the first."""
    def row(v, stake, tail, reject, depth, fault):
        weights = (v * stake, tail)
        yes = F(2 * weights[0], sum(weights))
        no = F(3 * 2 * reject**3, 4 * 2**3)
        ok = fault in (0, 1, 7, 8, 9) and 0 < depth <= min(sum(weights), 4) and yes >= no + 1
        # The bill uses the scaled metric (grid^3 = 8) on both branches.
        toll = ceil(sum(weights) * (8 * yes - 2)**2) + ceil(4 * (8 * no - 2)**2)
        budget = 4 + toll - int(fault == 7)
        funded = ok and fault == 0
        # Even an otherwise valid vote cannot be installed without a signature.
        return [v, stake, tail, reject, depth, budget, fault], [
            int(ok), int(funded), 4 if funded else 0, 0]

    for v, stake, tail, reject, depth in product((1, 2), (1, 3), (1, 2), range(3), (0, 1, 4, 5)):
        yield row(v, stake, tail, reject, depth, 0)
    # Early vote, repeated or missing epoch, wrong mark, substituted volume,
    # inconsistent tick, short collateral, wrong proposer and wrong bond asset.
    for fault in range(10):
        yield row(1, 3, 1, 1, 2, fault)


def sharpe_cases() -> Iterator[Case]:
    """Compare to rational population variance and every ordered peak/trough pair."""
    series = [(100, 110, 99, 120), (100, 110, 110), (100, 110, 121), (100, 99, 97),
              (99, 100, 98, 102, 97, 108), (2**80, 2**80 + 1, 2**80 + 2)]
    for equity, rf in product([*series, *product((2, 3, 4, 5), repeat=4)], (-25, 0, 100)):
        raw = [F(b-a, a) - F(rf, 10000) for a, b in zip(equity, equity[1:])]
        n = len(raw)
        q = lcm(*(r.denominator for r in raw))
        returns = [int(r*q) for r in raw]
        mu, var = mean(raw), pvariance(raw)
        v = int(var * (n*q)**2)
        sharpe = isqrt(floor((10000 * mu)**2 / var)) if var else 0
        drawdown = max(F(a-b, a) for i, a in enumerate(equity) for b in equity[i:])
        d = ceil(10000 * drawdown)
        aum = min(equity)
        # The bound is a witness. Conservative slack may reject a strategy
        # whose exact variance would just satisfy the requested threshold.
        for s, limit, minimum, cap in (
            (sharpe, d, aum, v), (sharpe+1, d, aum, v), (0, d, aum+1, v),
            (0, max(0, d-1), aum, v), (0, 10001, aum, v),
            (0, d, aum, max(0, v-1)), (sharpe, d, aum, v+1), (0, d, aum, v+1)
        ):
            upper = F(cap, (n*q)**2)
            ok = (mu >= 0 and 0 < var <= upper and mu**2 >= F(s, 10000)**2 * upper
                  and minimum <= aum and drawdown <= F(limit, 10000) <= 1)
            yield [rf, s, limit, minimum, q, cap, len(equity), *equity, *returns], [int(ok)]
    # Tamper with a return, the series length, the scale and the equity path.
    for eq, q, returns in (
        ([100, 110, 110], 10, [2, 0]), ([100, 110, 110], 10, [1]),
        ([100, 110, 110], 10, [1, 0, 0]), ([100, 110, 110], 0, [1, 0]),
        ([10, 0, 0], 10, [-10, 12]), ([10, -1, 0], 10, [-11, -10]), ([], 1, [])
    ):
        yield [0, 0, 10000, 0, q, 10000, len(eq), *eq, *returns], [0]


def record_cases() -> Iterator[Case]:
    """A substituted roster can still have valid performance numbers."""
    for epoch, fault in product(range(3), range(13)):
        aum = [120 if i == 0 else 130 for i in range(3)]
        for i in range(3):
            if fault != 4 and not (fault == 1 and i == epoch):
                aum[i] -= 20
        # Gross values must fit the 128-bit wire format, even when the
        # out-of-range cash and debt cancel in the net equity (fault 11).
        if fault == 12:
            aum[epoch] += 2**128
        expected = [F(1, 12 if fault == 4 else 10), F(0)]
        realized = [F(b-a, a) for a, b in zip(aum, aum[1:])]
        result = [int(fault == 0), int(realized == expected)]
        if fault == 0:
            # Compare the opened CEX bytes via native XOR to little-endian wire fields.
            for word in (0, 0, 0, 0, 0x455155495459, epoch, 0, 20):
                result.extend(word.to_bytes(8, "little"))
        yield [epoch, fault], result


def copy_cases() -> Iterator[Case]:
    # Include fractional fills that must reject, plus a bid with enough money
    # at the sale price but inadequate cover for its limit.
    splits = ((3, 3, 6), (3, 6, 3), (4, 6, 6), (4, 3, 9), (3, 4, 5), (3, 2, 4))
    for (v, a, b), fault in product(splits, range(5)):
        x, y = F(v*a, a+b), F(v*b, a+b)
        ok = not fault and a+b >= 3*v and x.denominator == y.denominator == 1
        # Neither replay nor a request missing its signature bytes can clear.
        expected = [1, 0, 2*v, int(x), int(a-2*x), int(y), int(b-2*y), 2, 2, 0, 0]
        yield [v, a, b, fault], expected if ok else [0]


def floor_cases() -> Iterator[Case]:
    """Mint acceptance is equivalent to no dilution under exact rational pricing."""
    for value, supply, price, qty in product(range(1, 32), range(1, 9), range(5), range(5)):
        minted = supply + 1  # one prior burn never frees cap
        cap = 10
        old = F(value, supply)
        new = F(value + qty*price, supply + qty)
        ok = 0 < qty <= cap - minted and new >= old
        # Exercise both fractional redemptions and redemption of the last token.
        burn = min(supply, qty + 1)
        paid = floor(old * burn)
        if burn < supply and F(value - paid, supply - burn) < old:
            raise ValueError("redemption diluted remaining tokens")
        if burn == supply and value != paid:
            raise ValueError("last token left a stranded balance")
        yield [value, supply, minted, cap, price, qty, burn], [int(ok), floor(10000*old), paid]
    # A price adequate at launch (6/3) dilutes after a unit of rent (7/3).
    yield [7, 3, 3, 5, 2, 1, 2], [0, 23333, 4]


def floor_trace_cases() -> Iterator[Case]:
    """The senior pool permits 10% interest from 20% debt growth, then no more."""
    for rent, qty, burn, mode in product((0, 1, 2), (1, 3), (2, 4, 5), range(3)):
        value, supply, cash = 12 + rent, 4, 112 - 4 * 3
        # Mode 0 lacks the owner's signature. Mode 1 retains the launch
        # price. Mode 2 consents to repricing and a bilateral secondary trade.
        price = ceil(F(value, supply)) if mode == 2 else 3
        minted = mode != 0 and qty <= 2 and F(value, supply) <= price
        if minted:
            supply += qty
            value += price * qty
            cash -= price * qty
        sold = int(mode == 2)
        cash += 5 * sold
        last = F(value, supply)
        if mode != 0 and burn <= supply - sold:
            paid = floor(burn * last)
            value -= paid
            cash += paid
            supply -= burn
        quote = F(value, supply) if supply else last
        total = value + cash + (100 - 5 * sold)
        if quote < last or total != 212 + rent:
            raise ValueError("floor trace control failed")
        yield [rent, qty, burn, mode], [
            int(minted), supply, value, cash, floor(10000 * quote), 11 * 10**26, total, sold]


def possible_origins(book: tuple[Order, ...]) -> Case:
    """Enumerate lot pairings, unioning all possible sources of each payout."""
    cert, fills = clear(book, 1, 3)
    price = cert[0]
    buys, sells = [], []
    # Each slot has a distinct private source and a shared predecessor.
    sources = [{o.key, 5 * (o.key % 2)} for o in book]
    edges = [[set(), set()] for _ in book]
    for i, (order, fill) in enumerate(zip(book, fills)):
        if order.buy:
            buys.extend([i] * fill)
            if order.tick * order.quantity > price * fill:
                edges[i][1].update(sources[i])
        else:
            sells.extend([i] * fill)
            if order.quantity > fill:
                edges[i][0].update(sources[i])
    for assignment in permutations(sells):
        for buyer, seller in zip(buys, assignment):
            edges[buyer][0].update(sources[seller])
            if price:
                edges[seller][1].update(sources[buyer])
    # A bitmap captures the full cone, including empty payouts and
    # overlapping histories. This suffices for any later exclusion set.
    masks = [sum(1 << k for k in cone) for pair in edges for cone in pair]
    args = [*cert, *(x for o, f in zip(book, fills) for x in (*o, f))]
    return args, masks


def origin_cases() -> Iterator[Case]:
    # Frozen priority differs from input order.
    choices = tuple(product(range(2), range(3), (1, 2)))
    for specs in product(choices, repeat=3):
        yield possible_origins(tuple(Order(k, *spec, 2) for k, spec in zip((3, 1, 2), specs)))
    # Same orders, same tick. Compare all possible matches in one pool to two
    # independent covered sub-clearings. Source 4 is admitted only to the second.
    for p, x, y in product(range(3), (1, 2), (1, 2)):
        first = (Order(1, 1, 2, x, 2), Order(2, 0, p, x, 2))
        second = (Order(3, 1, 2, y, 2), Order(4, 0, p, y, 2))
        pooled = possible_origins(first + second)
        clean = possible_origins(first)
        peer = possible_origins(second)
        if not pooled[1][0] & (1 << 4) or clean[1][0] & (1 << 4):
            raise ValueError("origin isolation control failed")
        yield from (pooled, clean, peer)


def association_cases() -> Iterator[Case]:
    """A disputed peer cannot contaminate a separate, valid sub-clearing."""
    for dirty, peer, fault in product(range(2), range(2), range(10)):
        # Shared price mismatch, reused lock, stale epoch and underfunding
        # invalidate the batch. Proof-only faults leave the batch intact.
        batch = fault not in (1, 2, 3, 4)
        clean = {1, 7 if dirty else 3} <= set(range(4))
        yield [dirty, peer, fault], [int(batch), int(clean and not fault)]


FAMILIES = {
    "cone": cone_cases, "score": score_cases, "decision": decision_cases,
    "sharpe": sharpe_cases, "record": record_cases, "copy": copy_cases,
    "floor": floor_cases, "trace": floor_trace_cases,
    "origin": origin_cases, "association": association_cases,
}


def run(lean: bool) -> dict:
    cases = [(tag, args, expected) for tag, family in FAMILIES.items() for args, expected in family()]
    counts = {tag: sum(t == tag for t, _, _ in cases) for tag in FAMILIES}
    for tag in FAMILIES:
        if tag != "origin" and {r[0] for t, _, r in cases if tag == t} != {0, 1}:
            raise ValueError(f"missing positive or negative controls for {tag}")
    if not lean:
        return {"mode": "reference-only", "cases": counts}
    stdin = "".join(f"{tag} {' '.join(map(str, row))}\n" for tag, row, _ in cases)
    result = subprocess.run(
        ["lake", "env", "lean", "--run", "tools/DreggFiMoonshotChecks.lean"],
        input=stdin, text=True, stdout=subprocess.PIPE, cwd=Path(__file__).resolve().parents[1])
    if result.returncode:
        raise RuntimeError(result.stdout[-2000:])
    lines = result.stdout.splitlines()
    if len(lines) != len(cases):
        raise ValueError(f"expected {len(cases)} rows, received {len(lines)}: {lines[:3]}")
    for idx, ((tag, row, expected), line) in enumerate(zip(cases, lines)):
        if list(map(int, line.split())) != expected:
            raise ValueError(f"{tag} row {idx}, input {row}: Lean {line}, Python {expected}")
    return {"mode": "lean", "cases": counts, "agreements": len(cases)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--reference-only", action="store_true")
    mode.add_argument("--lean", action="store_true")
    print(json.dumps(run(parser.parse_args().lean)))
