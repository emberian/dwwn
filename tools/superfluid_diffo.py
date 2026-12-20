#!/usr/bin/env python3
"""Compare exact market oracles and SciPy optimization with Lean.

    lake build Aurora.Protocol.DreggFi.SuperfluidAmmAndFlow
    python3 tools/superfluid_diffo.py --driver lake env lean --run tools/CheckSuperfluid.lean

When the solver and Lean run on different machines, use --emit to generate
the driver's input and --compare PATH to validate its output. All modes use
the same deterministic corpus. --reference-only does not count as agreement.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction as Q
from itertools import pairwise, product
from math import ceil, lcm
from pathlib import Path
import random
import subprocess
import sys
from typing import NamedTuple

import numpy as np
from scipy.optimize import linprog, minimize


class Leg(NamedTuple):
    weights: tuple[int, ...]
    intercept: int
    slope: int
    cap: int

    def utility(self, x):
        return self.intercept * x - self.slope * x * x / 2

    def best(self, price):
        """Argmax of the single-order payoff, including a possible flat interval."""
        cost = sum(w * p for w, p in zip(self.weights, price, strict=True))
        margin = self.intercept - cost
        if not self.slope and margin == 0:
            return Q(0), Q(self.cap)
        if self.slope:
            x = min(Q(self.cap), max(Q(0), margin / self.slope))
        else:
            x = Q(self.cap if margin > 0 else 0)
        return x, x


def optimum(book, fills):
    """Independent primal QP, then support-plane LP over *all* balanced allocations."""
    weights = np.array([o.weights for o in book], dtype=float).T
    a, b = (np.array(values, dtype=float) for values in zip(*[o[1:3] for o in book]))
    bounds = [(0, o.cap) for o in book]
    x = np.array(fills, dtype=float)
    if np.linalg.norm(weights @ x) > 1e-8:
        raise ValueError(f"unbalanced oracle {book} {fills}")
    # Remove dependent equalities (e.g. all ring columns sum to zero).
    _, _, v = np.linalg.svd(weights, full_matrices=False)
    w = v[:np.linalg.matrix_rank(weights)]

    def objective(y):
        return (b * y / 2 - a) @ y

    qp = minimize(objective, np.zeros_like(x), jac=lambda y: b * y - a, bounds=bounds,
                  constraints={"type": "eq", "fun": lambda y: w @ y, "jac": lambda y: w},
                  method="SLSQP", options={"ftol": 1e-9})
    tangent = b * x - a
    lp = linprog(tangent, A_eq=weights, b_eq=np.zeros(len(weights)), bounds=bounds)
    if (not qp.success or not lp.success or abs(qp.fun - objective(x)) > 1e-6
            or abs(lp.fun - tangent @ x) > 1e-6):
        raise ValueError(f"optimizer disagreement {book} {fills}: QP={qp}, LP={lp}")


def market(tag, book, prices, fills, den):
    """Check payoffs with fractions, including infeasible and suboptimal submissions."""
    xs = [Q(f, den) for f in fills] if den else []
    valid = den > 0
    if tag == "flow":
        valid &= prices[0] > 0 and all(o.cap and o.slope for o in book)
        legs = [(int(o.weights[0] > 0), o.intercept - o.slope * o.cap
                 if o.weights[0] > 0 else -o.intercept, o.slope, o.cap) for o in book]
    else:
        legs = [(*o.weights, o.intercept, o.slope, o.cap) for o in book]
    if valid:
        ps = [Q(p, den) for p in prices]
        valid = all(sum(x * o.weights[j] for x, o in zip(xs, book)) == 0 for j in range(len(ps)))
        for o, x in zip(book, xs):
            lo, hi = o.best(ps)
            valid &= lo <= x <= hi
    expected = [int(valid)]
    if valid:
        scaled = 2 * den**2 * sum(o.utility(x) for o, x in zip(book, xs))
        if scaled.denominator != 1:
            raise ValueError("welfare not integral at twice the squared scale")
        expected.append(scaled.numerator)
    row = [len(book), den, *prices] if tag == "flow" else [len(book), den, len(prices), *prices]
    return tag, row + [v for o, x in zip(legs, fills) for v in (*o, x)], expected


def proposals(tag, book, ps, xs, *, funded=False):
    optimum(book, xs)
    d = lcm(*(x.denominator for x in [*ps, *xs]))
    price = [int(p * d) for p in ps]
    fill = [int(x * d) for x in xs]
    baseline = market(tag, book, price, fill, d)
    if baseline[-1][0] != 1:
        raise ValueError(f"failed to generate a clearing: {baseline}")
    yield baseline
    if tag == "flow":
        yield from delivery_cases(baseline[1], book, ps[0], xs)
    elif funded:
        yield from rebalance_cases(baseline[1], book, ps, xs)
    # Equal roots as non-reduced fractions. Mutations include preserving balance
    # but losing optimality, and changing just one leg or one asset's dual price.
    for scale in (0, 3, 2**65 + 3):
        yield market(tag, book, [p*scale for p in price], [x*scale for x in fill], d*scale)
    yield market(tag, book, price, [0]*len(fill), d)
    for j in range(len(fill)):
        changed = fill.copy()
        changed[j] += 1
        yield market(tag, book, price, changed, d)
    for j in range(len(price)):
        changed = price.copy()
        changed[j] += 1
        yield market(tag, book, changed, fill, d)


def delivery_cases(header, book, price, rates):
    """Find the shortest settlement interval with integral goods and quote atoms."""
    ticks = 5
    bills = [x * price / ticks for x in rates]
    horizon = lcm(*(x.denominator for x in rates + bills))

    def trial(slots, shave=False, inflate=False):
        data, receipts = [], []
        valid = slots > 0
        before = [0, 0]
        for i, (o, rate, bill) in enumerate(zip(book, rates, bills)):
            limit = slots * o.cap
            side = o.weights[0]
            if side == 1:
                limit = ceil(Q(limit * o.intercept, ticks))
            budget = limit - int(i == 0 and shave)
            goods = int(slots * rate)
            quote = int(slots * bill) + int(i == 0 and inflate)
            valid &= budget >= limit and goods == slots * rate and quote == slots * bill
            data.extend([budget, goods, quote])
            g, q = (0, budget) if side == 1 else (budget, 0)
            before[0] += g
            before[1] += q
            receipts.extend([g+side*goods, q-side*quote])
        if valid and (min(receipts) < 0 or [sum(receipts[::2]), sum(receipts[1::2])] != before):
            raise ValueError(f"unfunded settlement {header}")
        return "delivery", [*header, slots, ticks, *data], [1, *receipts] if valid else [0]

    yield trial(horizon)
    yield trial(horizon - 1)
    yield trial(horizon, shave=True)
    yield trial(horizon, inflate=True)


def rebalance_cases(header, book, prices, rates):
    """Settle a rational triangular trade with offsetting portfolio orders."""
    deltas = []
    for order, x in zip(book, rates):
        goods = [w * x for w in order.weights]
        bill = sum(p * g for p, g in zip(prices, goods))
        deltas.extend([-bill, *goods])
    slots = lcm(*(x.denominator for x in deltas))
    width = len(prices) + 1
    cash = [64 + int(x * slots) for x in deltas]
    if min(cash) < 0 or any(sum(cash[i::width]) != len(book) * 64 for i in range(width)):
        raise ValueError(f"unfunded basket {header}")
    yield "rebalance", [*header, slots, 1, *cash], [1, *cash]
    yield "rebalance", [*header, slots, 0, *cash], [0]  # missing owner
    yield "rebalance", [*header, slots-1, 1, *cash], [0]
    for a in range(width):
        # Still conserves every column. The recipients do not match the signed orders.
        altered = cash.copy()
        altered[a] += 1
        altered[a+width] -= 1
        yield "rebalance", [*header, slots, 1, *altered], [0]


def flow_cases():
    """Interpolate excess demand between *all* adjacent knots, retaining flat roots."""
    rng = random.Random(314159)
    books = [[(1, 8, 1, 2), (-1, 1, 1, 2)],   # interval of full-volume roots
             [(1, 1, 1, 1), (-1, 5, 2, 1)],   # interval of zero-volume roots
             [(1, 2, 2, 4), (-1, 1, 3, 5)]]   # interior, x = 9/5
    for n in range(2, 8):
        for _ in range(20):
            books.append([(1 if i % 2 else -1, rng.randrange(1, 12),
                           rng.randrange(1, 5), rng.randrange(1, 6)) for i in range(n)])
    for rows in books:
        book = [Leg((side,), lo + s*q if side > 0 else -lo, s, q) for side, lo, s, q in rows]
        knots = sorted({Q(x) for _, lo, s, q in rows for x in (lo, lo + s*q)})

        def rates(p):
            return [o.best([p])[0] for o in book]

        def net(p):
            return sum(o.weights[0] * x for o, x in zip(book, rates(p)))

        roots = {p for p in knots if net(p) == 0}
        for p, q in pairwise(knots):
            u, v = net(p), net(q)
            if u > 0 > v:
                roots.add(p + (q - p) * u / (u - v))
            if u == v == 0:
                roots.add((p + q) / 2)
        if not roots or len({tuple(rates(p)) for p in roots}) != 1:
            raise ValueError(f"missing or ambiguous allocation {book} {roots}")
        for p in sorted(roots):
            yield from proposals("flow", book, [p], rates(p))
    for lo, slope, cap in [(3, 0, 2), (3, 1, 0)]:
        yield market("flow", [Leg((1,), lo + slope*cap, slope, cap)], [4], [0], 1)
    yield market("flow", [Leg((-1,), -1, 1, 1)], [0], [0], 1)


def basket_cases():
    """Mixed linear and curved portfolios. Use rational prices and sized basket legs."""
    # A zero-cap leg can have strictly positive margin without any trade.
    blocked = [Leg((1, -1), 30, 0, 0), Leg((-1, 1), -4, 0, 3)]
    yield market("basket", blocked, [-3, 1], [0, 0], 1)
    yield market("basket", blocked, [-3, 1], [1, 1], 1)
    for m in range(3, 7):
        ring = [tuple(int(i == (j+1) % m) - int(i == j) for i in range(m)) for j in range(m)]
        spread = [tuple(2*int(i == 0) - int(i in (1, 2)) for i in range(m))]
        spread.append(tuple(-x for x in spread[0]))
        for d, linear, skew in product((1, 2, 3), (True, False), (True, False)):
            # A basket of two goods for one, paired with a reverse spread.
            ps = [Q(i-2, d) for i in range(m)]
            book, xs = [], []
            for i, w in enumerate(ring + spread):
                size = 2 if i % 2 and skew else 1
                weight = tuple(t * d * size for t in w)
                x = Q(2, d * size)
                cost = sum(a * p for a, p in zip(weight, ps))
                slope = 0 if linear else d * size * (i+1)
                # The first and final legs can hit a cap with positive surplus.
                upper = x.denominator == 1 and i in (0, m+1)
                a = cost + slope * x + int(upper)
                book.append(Leg(weight, int(a), slope, int(x) if upper else 4))
                xs.append(x)
            # One strictly unprofitable leg priced out at the optimum.
            book.append(Leg(ring[0], -4, 0, 3))
            xs.append(Q(0))
            funded = m == 3 and d == 3 and not linear and skew
            yield from proposals("basket", book, ps, xs, funded=funded)


def cap(radius, plane, x):
    """Normalize by the radius, then evaluate the expanded sphere identity."""
    if radius <= 0 or sum(x) > plane:
        return False
    y = [Q(v, radius) for v in x]
    return (all(0 <= f <= 1 for f in y)
            and sum(f * (2 - f) for f in y) == len(x)-1)


def orbital_cases():
    """Seat a tick exactly on the cap, then rotate a pair of healthy reserves."""
    # Rational points on t² + (n−1)u² = R² via stereographic projection.
    for n in range(3, 9):
        a, b = next((a, b) for b in range(2, 20) for a in range(1, b)
                    if 0 < b*b - (n-1)*a*a < 2*a*b)
        for c in (7, 11):
            scale = c*c + 1
            radius = (b*b + (n-1)*a*a) * scale
            high = radius - (b*b - (n-1)*a*a) * scale
            u = 2*a*b
            low = radius - u*scale
            for bad in (0, n//2, n-1):
                i, j = (bad+1) % n, (bad+2) % n
                origin = [low]*n
                origin[bad] = high
                plane = sum(origin)
                # cos θ = (c²−1)/(c²+1), sin θ = 2c/(c²+1).
                post = origin.copy()
                post[i] += u*(2+2*c)
                post[j] -= u*(2*c-2)
                headroom = sum(post) - plane
                if (min(post) <= 0 or not cap(radius, plane, origin)
                        or cap(radius, plane, post) or not cap(radius, plane+headroom, post)):
                    raise ValueError(f"invalid sphere rotation {origin}, {post}")

                def trial(x, y, extra, corrupt=False, limit=plane):
                    wallet = [max(0, v-w) for w, v in zip(x, y)]
                    change = [max(0, w-v) for w, v in zip(x, y)]
                    change[j] += int(corrupt)
                    row = [n, radius, limit, extra, bad, high, low, c-1, u, i, j,
                           *x, *wallet, *y, *change]

                    def isolated(z):
                        return (limit == sum(origin) and z[bad] == high and cap(radius, limit+extra, z)
                                and all(0 < v < radius for k, v in enumerate(z) if k != bad))

                    balanced = all(a+b == c+d for a,b,c,d in zip(x, wallet, y, change))
                    ok = isolated(x) and isolated(y) and balanced
                    flags = [ok, cap(radius, limit, y), isolated(y), extra >= headroom]
                    return "orbital", row, [*map(int, flags), *post]

                yield trial(origin, post, 0)
                yield trial(origin, post, headroom - 1)
                yield trial(origin, post, headroom)
                yield trial(post, origin, headroom)
                yield trial(origin, post, headroom, corrupt=True)
                yield trial(origin, post, headroom, limit=plane+1)
                off = post.copy()
                off[i] -= 1
                yield trial(origin, off, headroom)
                moved = origin.copy()
                moved[bad], moved[j] = moved[j], moved[bad]
                yield trial(origin, moved, headroom)


def lease_oracle(delay, funds, events):
    """Use an absolute calendar of dated, prepaid manager rights.

    Recompute free balances from all dated debits. A replacement can only
    displace dates after the locked window. Compare the entire ending state.
    """
    calendar = {}
    none = (0, 0)
    low, high, increment, initial = 5, 100, 2, 37

    def free():
        return [v - sum(r for owner, r in calendar.values() if owner == i)
                for i, v in enumerate(funds, start=1)]

    for now, (who, rate, slots, author, f, g) in enumerate(events):
        start = now + delay
        if (who and rate >= calendar.get(start, none)[1] + increment
                and slots >= delay and slots * rate <= free()[who-1]):
            calendar = {t: seat for t, seat in calendar.items() if t < start}
            calendar.update(dict.fromkeys(range(start, start+slots), (who, rate)))
        manager = calendar.get(now+1, none)[0]
        fees = (f, g) if author and author == manager and low <= f <= high and low <= g <= high else (low, low)
    end = len(events)
    assets = initial + sum(r for t, (_, r) in calendar.items() if t < end)
    locked = [calendar.get(t, none) for t in range(end, end+delay)]
    tail = [seat for t, seat in calendar.items() if t >= end+delay]
    if len(set(tail)) > 1 or min(free()) < 0:
        raise ValueError(f"bad lease reference {events}")
    return [assets, *fees, *free(), *(x for entry in locked for x in entry),
            *(tail[0] if tail else none), len(tail)]


def lease_cases():
    rng = random.Random(9265)
    noop = (0, 0, 0, 0, 0, 0)
    for k, funds in product(range(1, 6), ((100, 200, 150), (20, 12, 18))):
        fixed = [(1, 3, k+2, 1, 5, 100), (2, 4, k, 1, 6, 99),
                 (2, 5, k, 2, 5, 101), (1, 9, k-1, 1, 5, 100)]
        # Exercise deposits around the available cash limit and signer changes.
        funds_edge = [(2, funds[1] // k, k, 3, 5, 99), (1, funds[0] // k + 1, k, 2, 8, 10)]
        traces = [fixed + [noop]*(2*k+1), funds_edge + [noop]*(2*k)]
        for _ in range(5):
            traces.append([(rng.randrange(4), rng.randrange(1, 9), rng.randrange(1, k+4),
                            rng.randrange(4), rng.choice([4, 5, 6, 100]), rng.choice([5, 12, 100, 101]))
                           for _ in range(10)])
        for trace in traces:
            for end in range(1, len(trace)+1):
                events = trace[:end]
                row = [k, *funds, *(x for e in events for x in e)]
                yield "lease", row, lease_oracle(k, funds, events)


def segment_cases():
    """Check the mixed torus via collinearity in the centered reserve space."""
    def parallel(x, y):
        u = [a - Q(sum(x), len(x)) for a in x]
        v = [a - Q(sum(y), len(y)) for a in y]
        dot = sum(a*b for a, b in zip(u, v))
        return dot > 0 and all(dot*a == sum(t*t for t in u)*b for a, b in zip(u, v))

    # Includes a normalized false rim (3, 17), and opposite oriented spreads
    # (17, 9) that pass an unsigned squared torus test.
    ticks = [(3, [2, 1, 1]), (17, [16, 5, 5]), (9, [2, 5, 5]), (11, [4, 5, 5])]
    for (r, inner), (s, rim), rotate in product(ticks, ticks, range(3)):
        y = rim[rotate:] + rim[:rotate]
        if not cap(r, sum(inner), inner) or not cap(s, sum(y), y):
            raise ValueError(f"invalid segment input {inner} {y}")
        for at_bound, offset, corrupt in [(False, 0, 0), (True, 0, 0), (False, 1, 0), (False, 0, 1)]:
            total = [a+b for a, b in zip(inner, y)]
            total[0] += corrupt
            ok = (not at_bound and not offset and not corrupt and parallel(inner, y)
                  and Q(sum(y), s) <= Q(sum(inner), r))
            row = [r, sum(inner)+int(not at_bound), s, sum(y)+offset, *total, *inner, *y]
            spread = sum((a-b)**2 for k, a in enumerate(total) for b in total[:k])
            yield "segment", row, [int(ok), int(ok), spread]


def swap_cases():
    """Compare exact maximal constant-product output and authorized fee disposition."""
    for active, buy, gross in product((0, 1), (0, 1), (1, 99, 100, 1999, 2000, 2003, 2**65)):
        # A single K=1 bid and a quote signed by the first manager.
        x, y, pay, get = 301, 911, gross + 3, 5
        bps = (100 if buy else 7) if active else 5
        charge = gross * bps // 10000
        amount = gross - charge
        out = int(Q(y * amount, x + amount))
        payout = charge if active else 0
        row = [active, buy, x, y, pay, get, gross, out]
        yield "swap", row, [1, x+gross-payout, y-out, pay-gross, get+out, active, payout]
        for idx, value in [(4, gross-1), (7, out-1), (7, out+1)]:
            bad = row.copy()
            bad[idx] = value
            yield "swap", bad, [0]


def discovery_cases():
    """Compare covered aggregate decoding to the clear sum, including an empty book."""
    for qty, n in product((1, 4), range(3)):
        choices = [(4, 4), (3, 0), (0, -4), (-4, -4), (1, 2), (5, 0)]
        for curves in product(choices, repeat=n):
            valid = all(-4 <= b <= a <= 4 for a, b in curves)
            result = [sum(a for a, _ in curves), sum(b for _, b in curves) - qty]
            yield "discovery", [qty, *(x for pair in curves for x in pair)], [1, *result] if valid else [0]


def prop_cases():
    """Single LP funds 100 and redeems in kind after a private-curve quote.

    Under the stress vertex only asset zero retains value. Both spot marks
    are one. Vary the stress haircut to separate it from the drawdown gate.
    """
    for qty, paid, stress in [(10, 9, 1000), (10, 10, 1000), (10, 11, 1000),
                              (10, 11, 5000), (5, 4, 5000), (20, 18, 5000),
                              (8, 8, 5000), (20, 20, 5000)]:
        anchor = 200 * paid // qty - qty
        good, quote = 100 - qty, paid
        nav = good + quote
        fair = abs(Q(paid, qty) - 1) <= Q(1, 10)
        healthy = Q(good, nav) >= 1 - Q(stress, 10000)
        ok = fair and nav >= 99 and healthy and ceil(Q(qty * (anchor + qty), 200)) == paid
        row = [qty, paid, stress, anchor, 1, 0]
        yield "prop", row, [1, good, quote, qty, 30-paid, 0] if ok else [0]
        if ok:
            for i, value in [(3, 0), (4, 0), (5, 1)]:
                bad = row.copy()
                bad[i] = value
                yield "prop", bad, [0]


def evaluate(args):
    groups = (flow_cases, basket_cases, orbital_cases, segment_cases,
              lease_cases, swap_cases, discovery_cases, prop_cases)
    cases = [case for gen in groups for case in gen()]
    counts = Counter(tag for tag, _, _ in cases)
    accepted = Counter(tag for tag, _, x in cases if tag != "lease" and x[0])
    for tag in ("flow", "delivery", "basket", "rebalance", "orbital", "segment", "swap", "discovery", "prop"):
        if not 0 < accepted[tag] < counts[tag]:
            raise ValueError(f"missing positive or negative cases for {tag}")
    corpus = "".join(tag + " " + " ".join(map(str, row)) + "\n" for tag, row, _ in cases)
    if args.emit:
        sys.stdout.write(corpus)
        return
    if args.reference_only:
        print(f"Reference only: {dict(counts)}, accepted {dict(accepted)}")
        return
    if args.compare:
        out = args.compare.read_text()
    else:
        if not args.driver:
            raise ValueError("--driver requires a command")
        out = subprocess.run(args.driver, text=True, check=True, input=corpus, stdout=subprocess.PIPE).stdout
    replies = out.splitlines()
    if len(replies) != len(cases):
        raise ValueError(f"expected {len(cases)} replies, received {len(replies)}: {replies[:3]}")
    for idx, ((tag, row, expected), actual) in enumerate(zip(cases, replies), start=1):
        if [int(x) for x in actual.split()] != expected:
            raise ValueError(f"{idx}: {tag} {row} expected {expected}, Lean returned {actual}")
    print(f"{len(replies)} Lean agreements: {dict(counts)}, accepted {dict(accepted)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    options = parser.add_mutually_exclusive_group(required=True)
    options.add_argument("--reference-only", action="store_true")
    options.add_argument("--emit", action="store_true", help="write driver input to stdout")
    options.add_argument("--compare", type=Path, help="compare a driver output file")
    options.add_argument("--driver", nargs=argparse.REMAINDER, help="execute a Lean driver command")
    evaluate(parser.parse_args())
