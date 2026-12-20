#!/usr/bin/env python3
"""Small exhaustive DreggFi books and state transitions.

Run this file with --driver PATH for the Lean differential or --reference-only
to exercise the independent exhaustive oracle without a compiled executable.
"""
from __future__ import annotations

import argparse
import json
from itertools import islice, product
from math import comb, gcd, isqrt
from pathlib import Path
from typing import Callable, Iterator, NamedTuple


class Order(NamedTuple):
    key: int
    buy: int
    tick: int
    quantity: int
    rate: int


Case = tuple[list[int], list[int]]


def clear(book: tuple[Order, ...], slots: int, grid: int) -> tuple[list[int], tuple[int, ...]]:
    """Solve by enumeration. Maximize reported surplus, then volume, then sealed priority.

    Allow every balanced half-lot allocation, even those without a common
    settlement price. Tie-break by the independent frozen key for each side.
    This oracle does not construct fills from the marginal tick.
    """
    caps = [min(o.quantity, o.rate * slots) for o in book]
    signs = [1 if o.buy else -1 for o in book]
    priority = sorted(range(len(book)), key=lambda i: book[i].key)

    def value(xs):
        delta = [s * f for s, f in zip(signs, xs)]
        surplus = sum(o.tick * f for o, f in zip(book, delta))
        return surplus, sum(xs), tuple(xs[i] for i in priority)

    competitors = product(*(range(2 * cap + 1) for cap in caps))
    winner = max((xs for xs in competitors if sum(s * x for s, x in zip(signs, xs)) == 0),
                 key=value)
    if any(x % 2 for x in winner):
        raise ValueError(f"fractional vertex for {book}: {winner}")
    fills = tuple(x // 2 for x in winner)
    volume = sum(fills) // 2
    # Cheapest tick at which every allocated seller accepts, or no-trade sentinel.
    price = max((o.tick for o, f in zip(book, fills) if not o.buy and f), default=grid)
    # d is the lower weighted median after combining orders on both sides,
    # at offset equal to total buy capacity (strict demand excludes ties).
    bids = sum(q for o, q in zip(book, caps) if o.buy)
    ticks = sorted(o.tick for o, q in zip(book, caps) for _ in range(q))
    ref = ticks[bids - 1] if bids else 0
    # Independently check maximal volume and lowest maximizing price.
    # A positive maximum can first appear only at a supply jump. Exhaust
    # small grids, then use that independent event set for full-width ticks.
    candidates = range(grid) if grid <= 4096 else sorted({0, *(o.tick for o in book if not o.buy)})
    matched = [min(sum(q for o, q in zip(book, caps) if o.buy and o.tick >= t),
                   sum(q for o, q in zip(book, caps) if not o.buy and o.tick <= t))
               for t in candidates]
    if volume != max(matched) or price != (candidates[matched.index(volume)] if volume else grid):
        raise ValueError(f"wrong volume/price for {book} at {slots}: {fills}")
    return [price, ref, volume, grid], fills


def receipts(book, fills, price):
    """Net changes to prefunded holdings, with one quote unit per tick per lot."""
    holdings, issued = [], []
    for o, fill in zip(book, fills):
        good, quote = (0, o.quantity * o.tick) if o.buy else (o.quantity, 0)
        delta = fill if o.buy else -fill
        holdings.append((good, quote))
        issued.append((good + delta, quote - delta * price))
    if (any(min(pair) < 0 for pair in issued)
            or list(map(sum, zip(*holdings))) != list(map(sum, zip(*issued)))):
        raise ValueError(f"unfunded or unbalanced settlement: {book} {fills} {price}")
    return [x for before, after in zip(holdings, issued) for x in (*before, *after)]


def auction_cases() -> Iterator[Case]:
    def check(book, slots=1, grid=3):
        certificate, winner = clear(book, slots, grid)

        def row(fills, cert):
            return [slots, grid, *cert, *(x for o, f in zip(book, fills) for x in (*o, f))]

        valid = row(winner, certificate)
        yield valid, [1, *receipts(book, winner, certificate[0])]
        for xs in product(*(range(o.quantity + 1) for o in book)):
            if xs != winner:
                yield row(xs, certificate), [0]
        # Independently corrupt price, reference, volume, grid, and an order ID.
        for index in range(2, 6):
            bad = valid.copy()
            bad[index] += 1
            yield bad, [0]
        if len(book) >= 2:
            bad = valid.copy()
            bad[6] = bad[12]
            yield bad, [0]

    # Every possible three-slot book on this grid; key order differs from input order.
    choices = tuple(product(range(2), range(3), (1, 2)))
    for orders in product(choices, repeat=3):
        yield from check(tuple(Order(key, *o, 2) for key, o in zip((30, 10, 20), orders)))
    for slots, bid_rate, ask_rate in product(range(3), repeat=3):
        yield from check((Order(1, 1, 2, 3, bid_rate), Order(2, 0, 1, 3, ask_rate)), slots)
    # Published five-order trace. The third buyer has exactly the second buyer's terms.
    example = (Order(1, 1, 7, 2, 2), Order(2, 1, 5, 3, 3), Order(3, 1, 5, 3, 3),
               Order(4, 0, 2, 4, 4), Order(5, 0, 3, 1, 1))
    if clear(example, 1, 64) != ([3, 5, 5, 64], (2, 3, 0, 4, 1)):
        raise ValueError("auction-locks five-order control failed")
    yield from check(example, grid=64)
    # These cases never allocate a table with one entry per tick. Challenge
    # the top tick, lowest-price tie, rationed marginal bid and zero sentinel.
    top = 2**64 - 1
    for ask, bid in ((top, top), (0, top), (top, top - 1)):
        yield from check((Order(top, 1, bid, 1, 1), Order(0, 0, ask, 1, 1),
                          Order(top - 1, 1, bid, 1, 1)), grid=top + 1)


def fault_cases() -> Iterator[Case]:
    for principal, tab, bond, signed, independent, mismatch in product(
            range(5), range(4), range(4), range(2), range(2), range(2)):
        args = [principal, tab, bond, signed, independent, mismatch]
        if not (signed and independent and mismatch):
            yield args, [0]
            continue
        recovered = min(principal, tab + bond)
        tab_left = max(0, tab - principal)
        yield args, [1, recovered, principal - recovered, tab_left, tab + bond - recovered - tab_left]


def liquidation_cases() -> Iterator[Case]:
    # Include non-integral collateral values. Flooring each asset before summation
    # changes the decision near the threshold when fractional values add up.
    for c, e, d, f, p, q, w, v in product(range(3), range(3), range(3), range(3),
                                          (1, 2), (1, 2), (0, 5000, 10000), (0, 5000, 10000)):
        headroom = p * (c * w - 10000 * d) + q * (e * v - 10000 * f)
        yield [c, e, d, f, p, q, w, v], [int(headroom < 0)]


def lend_cases() -> Iterator[Case]:
    # Full debit, sale, repayment, change, and reserve. No bank co-signature.
    for c, debt, qty, tick in product(range(4), range(6), range(4), (1, 2, 3)):
        offer = (c + 1) // 2
        fill = min(offer, qty)
        cost = fill * tick
        paid = min(debt, cost)
        close = (debt + 1) // 2
        slack = 6 + paid - (debt - paid)
        for now, margin in ((2, slack), (2, slack + 1), (3, slack)):
            ok = (c < 2 * debt and fill > 0 and margin == slack and now < 3
                  and (offer == 1 or offer * tick <= close))
            outcome = ([1, c - fill, debt - paid, cost - paid, fill, 12 - cost, 6 + paid]
                       if ok else [0, c, debt, 0, 0, 12, 6])
            yield [c, debt, qty, tick, margin, now], outcome


def offset_cases() -> Iterator[Case]:
    for posted, debt in [*product(range(8), repeat=2), (100, 80), (100, 70), (100, 71)]:
        ok = 7 * posted < 10 * debt and posted > 0
        paid = min(posted, debt) if ok else 0
        yield [posted, debt], [int(ok), posted - paid, debt - paid, 0, debt + paid]


def foreclosure_cases() -> Iterator[Case]:
    # The first row matches the reported foreclosure. Single-lot controls
    # distinguish price protection from the two close-factor checks.
    yield [100, 8_000_001, 100_000, 1, 100, 2], [0]
    yield [100, 8_000_001, 100_000, 1, 1, 2], [0]
    for posted, debt, mark, ask, qty, role in product(
            (1, 4, 5), (1, 4, 20, 100), (1, 20), (1, 18, 19, 20), (1, 2, 3), (1, 2)):
        ok = (role == 2 and 4 * posted * mark < 5 * debt and 20 * ask >= 19 * mark
              and 2 * qty <= posted + 1 and (qty == 1 or 2 * qty * ask <= debt + 1))
        yield [posted, debt, mark, ask, qty, role], [int(ok)]


def balance_cases() -> Iterator[Case]:
    # Independent per-coordinate conservation; opposite net flows in different
    # assets do not cancel, even if their scalar sum is zero.
    for b, x, y, r, u, v, s in product((0, 1), *(range(-1, 2) for _ in range(6))):
        ok = max(abs(r), abs(s)) <= b and (x + u, y + v) == (0, 0)
        yield [b, x, y, r, u, v, s], [int(ok)]
    for n, sign in product((2**48 - 1, 2**48, 2**48 + 1, 2**64 - 1, 2**64, 2**64 + 1), (-1, 1)):
        x = sign * n
        yield [1, x, -x, 1, -x, x, -1], [int(n <= 2**48)]


def expiry_cases() -> Iterator[Case]:
    for now, expiry in product((0, 1, 2, 3, 2**64 - 1), repeat=2):
        yield [now, expiry], [int(now < expiry), int(now >= expiry)]


def mandate_cases() -> Iterator[Case]:
    # Marks (2,1), cash (4,2), collateral (1,0), debt (0,1), previous slot 1.
    # Quote at a 25% band with a 20% drawdown budget and 10-unit slot limit.
    for now, qty, incoming, used, peak in product(range(4), range(6), range(12),
                                                  (0, 3, 6), (0, 12, 15)):
        value = 2 * qty
        remaining = 10 - (used if now == 1 else 0)
        nav = 11 - value + incoming
        ok = (1 <= now < 3 and 0 < qty <= 4 and max(value, incoming) <= remaining
              and 3 * value <= 4 * incoming <= 5 * value and 5 * nav >= 4 * max(11, peak))
        args = [now, qty, incoming, used, peak]
        yield [*args, 0, 1, 1], [int(ok)]
        if ok:
            # Each negative control differs from an accepted row in just one gate.
            for flags in ((1, 1, 1), (0, 0, 1), (0, 1, 0)):
                yield [*args, *flags], [0]


def custody_cases() -> Iterator[Case]:
    for keys in product(range(3), repeat=3):
        for length in range(4):
            for signers in product(range(4), repeat=length):
                ok = len(set(keys)) == 3 and len(set(signers).intersection(keys)) >= 2
                yield [*keys, *signers], [int(ok)]


def window_cases() -> Iterator[Case]:
    # Use a set of spent absolute positions as an oracle for both sliding
    # and marking. Exercise the high bit, shift by 64, and cursor overflow.
    masks = (*range(16), 1 << 63, 2**64 - 1, 2**64 - 2, 2**63 - 1)
    for cursor, mask in product((0, 2, 2**64 - 64, 2**64 - 1), masks):
        spent = {cursor + bit for bit in range(64) if mask & (1 << bit)}
        for index in (0, cursor, cursor + 1, cursor + 2, cursor + 63, cursor + 64):
            if index >= 2**64:
                continue
            ok = cursor <= index < cursor + 64 and index not in spent
            yield [0, cursor, mask, index], ([1, cursor, mask + (1 << (index - cursor))] if ok else [0])
        for step in (0, 1, 2, 3, 4, 63, 64, 65):
            new = cursor + step
            ok = new < 2**64 and spent.issuperset(range(cursor, new))
            word = sum(1 << (i - new) for i in spent if i >= new)
            yield [1, cursor, mask, step], ([1, new, word] if ok else [0])


def spline(grid: int, t: int) -> list[int]:
    # Closed form of a single cubic span clamped at both ends.
    return [comb(3, i) * (grid - t)**(3-i) * t**i for i in range(4)]


def spline_cases() -> Iterator[Case]:
    for grid in range(4):
        for t, claims, actual, target in product(range(grid + 1), product(range(3), repeat=4),
                                                  range(2), range(2)):
            weights = spline(grid, t)
            active = max(claims)
            deposit = active + 1
            total = sum(q * w for q, w in zip(claims, weights))
            resolved = -(-total // grid**3) if grid else 0
            if resolved > active or (grid and len(set(claims)) == 1 and resolved != active):
                raise ValueError(f"complete-set backing violation: {claims}, {weights}")
            live = actual == target and grid > 0
            paid = resolved if live else 0
            refund = deposit if actual != target else 0
            yield [*claims, grid, t, actual, target, deposit], [
                int(live), paid, refund, active, resolved, *weights]


def price_cases() -> Iterator[Case]:
    # Every integer point on the four-claim simplex at scale 8, tested against
    # all one- and two-atom certificates on the grid with weights one or two.
    prices = [(a, b, c, 8-a-b-c) for a in range(9) for b in range(9-a) for c in range(9-a-b)]
    atom = tuple(product(range(3), (1, 2)))
    for count in (1, 2):
        for atoms in product(atom, repeat=count):
            mass = sum(w for _, w in atoms)
            totals = [sum(w * spline(2, t)[i] for t, w in atoms) for i in range(4)]
            for price in prices:
                ok = [mass * p for p in price] == totals
                yield [*price, *(x for pair in atoms for x in pair)], [int(ok)]
    for count in range(6):
        yield [8, 0, 0, 0] + [0, 1] * count, [int(1 <= count <= 4)]
    yield [8, 0, 0, 0, 0, 1, 2, 0], [0]


FAMILIES = {
    "auction": auction_cases,
    "liquidation": liquidation_cases,
    "balance": balance_cases,
    "lend": lend_cases,
    "offset": offset_cases,
    "foreclosure": foreclosure_cases,
    "expiry": expiry_cases,
    "mandate": mandate_cases,
    "fault": fault_cases,
    "custody": custody_cases,
    "window": window_cases,
    "spline": spline_cases,
    "price": price_cases,
}


def check_crt_moduli(call: Callable[[dict], dict] | None) -> list[int]:
    """Verify both 61-bit prime certificates and compare the compiled CRT parameters."""
    first, second = 2**61 - 2**54 + 1, 2**61 - 11 * 2**49 + 1
    limbs = [first, second, first * second]
    if call is not None:
        reply = call({"op": "dreggfi", "tag": "crt", "rows": [[]]})
        if reply.get("status") != "ok" or reply.get("result") != [limbs]:
            raise ValueError(f"unexpected DreggFi CRT parameters: {reply!r}")
    # Lucas criterion. Check every prime divisor of p-1 with a single base,
    # including completeness of the supplied factorization.
    for p, factors in ((first, (2, 127)), (second, (2, 5, 19, 43))):
        remaining = p - 1
        if p.bit_length() != 61 or remaining % 2**49 or pow(3, remaining, p) != 1:
            raise ValueError(f"invalid NTT modulus or generator: {p}")
        for f in factors:
            if f < 2 or any(f % i == 0 for i in range(2, isqrt(f) + 1)) or remaining % f:
                raise ValueError(f"invalid prime factor {f} for {p}")
            if pow(3, (p - 1) // f, p) == 1:
                raise ValueError(f"incomplete order of generator 3 for {p}")
            while remaining % f == 0:
                remaining //= f
        if remaining != 1:
            raise ValueError(f"incomplete certificate for {p}")
    if gcd(first, second) != 1 or 2 * 2**11 * 2**48 >= min(first, second):
        raise ValueError("invalid CRT separation or batch bound")
    return limbs


def audit_dreggfi(call: Callable[[dict], dict] | None) -> dict:
    """In differential mode every expected row must match a compiled Lean result."""
    moduli = check_crt_moduli(call)
    totals, accepted = {}, {}
    for tag, generate in FAMILIES.items():
        totals[tag] = accepted[tag] = 0
        cases = generate()
        while batch := list(islice(cases, 128)):
            if call is not None:
                reply = call({"op": "dreggfi", "tag": tag, "rows": [row for row, _ in batch]})
                if not isinstance(reply, dict):
                    raise ValueError(f"malformed DreggFi {tag} reply at {totals[tag]}: {reply!r}")
                observed = reply.get("result")
                if reply.get("status") != "ok" or not isinstance(observed, list) or len(observed) != len(batch):
                    raise ValueError(f"DreggFi {tag} batch at {totals[tag]} refused/truncated: {reply!r}")
                for index, ((row, expected), actual) in enumerate(zip(batch, observed), totals[tag]):
                    if json.dumps(actual) != json.dumps(expected):
                        raise ValueError(f"DreggFi {tag} row {index}: Python {expected}, Lean {actual}, input {row}")
            totals[tag] += len(batch)
            accepted[tag] += sum(expected[0] for _, expected in batch)
        if not 0 < accepted[tag] < totals[tag]:
            raise ValueError(f"expected both decisions for {tag}: {accepted[tag]}/{totals[tag]}")
    count = sum(totals.values())
    report = {"crtModuli": moduli, "corpusSize": count, "perTarget": totals, "accepted": accepted}
    if call is None:
        return {"mode": "reference-only", **report}
    return {"passed": True, "agreements": count, **report}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    options = parser.add_mutually_exclusive_group(required=True)
    options.add_argument("--reference-only", action="store_true")
    options.add_argument("--driver", type=Path, help="path to aurora-pbt")
    args = parser.parse_args()
    if args.reference_only:
        print(json.dumps(audit_dreggfi(None), indent=2))
    else:
        from diffo_harness import LeanDiffoDriver
        driver = LeanDiffoDriver(args.driver)
        try:
            print(json.dumps(audit_dreggfi(driver.call), indent=2))
        finally:
            driver.close()
