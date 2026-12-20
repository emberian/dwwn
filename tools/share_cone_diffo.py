#!/usr/bin/env python3
"""Exact small-domain reference and Lean differential for fractional lending.

Run python3 tools/share_cone_diffo.py --reference-only for the Python invariants.
On a Linux build host with the lending modules built, use --lean to compare each
row with the live definitions. Set LEAN_PATH for a prebuilt import tree, or
leave it unset to use the Lake environment. The temporary Lean program decodes inputs,
invokes those definitions, and serializes the observed outputs.

Run --lean --only production_shape separately for two degree-256 commitment
checks. Those interpreted convolutions can take several minutes.
"""
from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
from fractions import Fraction
from itertools import product
from math import ceil, floor
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import NamedTuple

RAY = 10**27
OFF = 10**6


def check(ok, *case):
    if not ok:
        raise ValueError(f"failed arithmetic invariant for {case}")


def rounding():
    # All three-way splits of totals up to 8. Merging parts must not give
    # less cash on redemption or cost more on repayment.
    for den in (*range(1, 9), RAY):
        for idx in (*range(1, 9), RAY // OFF, RAY - 1, RAY + 1, RAY * 3 // 2):
            price = Fraction(idx, den)
            for total in range(9):
                for a in range(total + 1):
                    for b in range(total - a + 1):
                        c = total - a - b
                        parts = (a, b, c)
                        received = sum(floor(q * price) for q in parts)
                        charged = sum(ceil(q * price) for q in parts)
                        whole = total * price
                        check(received <= floor(whole) <= ceil(whole) <= charged,
                              parts, price)
                        minted = sum(floor(q / price) for q in parts)
                        owed = sum(ceil(q / price) for q in parts)
                        check(floor(minted * price) <= total <= ceil(owed * price),
                              parts, price)
                        yield (den, idx, *parts), (received, charged, floor(whole), ceil(whole),
                                                   minted, owed)


ROUNDING = """
  | [den, idx, a, b, c] =>
    let parts := [a, b, c]
    let sumAt := fun (f : Nat → Nat → Nat) (n d : Nat) =>
      (parts.map fun q => f (q * n) d).sum
    let whole := (a + b + c) * idx
    [sumAt divFloor idx den, sumAt divCeil idx den, divFloor whole den,
     divCeil whole den, sumAt divFloor den idx, sumAt divCeil den idx]
"""


class Pool(NamedTuple):
    idle: int
    debt: int
    senior: int
    junior: int
    buffer: int
    borrow_idx: int
    senior_idx: int
    junior_idx: int

    def marks(self):
        return (floor(Fraction(self.debt * self.borrow_idx, RAY)),
                ceil(Fraction(self.senior * self.senior_idx, RAY)),
                ceil(Fraction(self.junior * self.junior_idx, RAY)))

    def slack(self):
        receivable, senior, junior = self.marks()
        return self.idle + receivable - (senior + junior + self.buffer)


def settle(p, op, amount, x, y):
    """Use rational exchange prices and allocate actual losses one layer at a time."""
    cash, debt, sr, jr, buf, ib, isr, ijr = p
    b, s, j = (Fraction(index, RAY) for index in (ib, isr, ijr))
    if op in (0, 1):
        price = (s, j)[x]
        if price == 0:
            return None
        if op == 0:
            shares = floor(amount / price)
            if not shares:
                return None
            cash += amount
        else:
            payout = floor(amount * price)
            if amount > (sr, jr)[x] or not 0 < payout <= cash:
                return None
            shares = -amount
            cash -= payout
        return Pool(cash, debt, sr if x else sr + shares, jr + shares if x else jr,
                    buf, ib, isr, ijr)
    if op == 2:
        if not 0 < amount <= cash or b == 0:
            return None
        return p._replace(idle=cash - amount, debt=debt + ceil(amount / b))
    if op == 3:
        if not 0 < amount <= debt or b == 0:
            return None
        return p._replace(idle=cash + ceil(amount * b), debt=debt - amount)
    if op == 4:
        if (not s and x) or (not j and y):
            return None
        z = p._replace(borrow_idx=ib + amount, senior_idx=isr + x, junior_idx=ijr + y)
        surplus = z.slack() - p.slack()
        return z._replace(buffer=buf + surplus) if surplus >= 0 else None
    if op != 5:
        raise ValueError(op)
    if not 0 < amount <= debt or x > ceil(amount * b):
        return None
    rec, senior, junior = p.marks()
    loss = rec - (floor((debt - amount) * b) + x)
    # Pay losses out of buffer first, then junior, then senior. At each
    # index reset, transfer unrepresentable fractional ticks to the buffer.
    left = max(0, loss - buf)
    buf = max(0, buf - loss)
    for is_junior, due, count in ((True, junior, jr), (False, senior, sr)):
        hit = min(left, due)
        if hit:
            target = due - hit
            index = floor(Fraction(target, count) * RAY)
            buf += target - ceil(Fraction(index * count, RAY))
            if is_junior:
                ijr = index
            else:
                isr = index
            left -= hit
    z = Pool(cash + x, debt - amount, sr, jr, buf, ib, isr, ijr)
    check(z.slack() == p.slack() - left, p, z)
    check(loss > junior + p.buffer or z.senior_idx == p.senior_idx, p, z)
    return z


def headers(only_solvent=True):
    for fields in product(range(3), repeat=5):
        for indices in product((RAY, 13 * RAY // 10 + 1),
                               (RAY // OFF, 3 * RAY // 2), (0, RAY, RAY // 3)):
            p = Pool(*fields, *indices)
            if not only_solvent or p.slack() >= 0:
                yield p
    # A write-down greater than one unit per tick makes index dust visible.
    yield Pool(0, 5, 2 * RAY + 1, 2, 0, RAY, 1, RAY)
    yield Pool(0, 5, 2, 2 * RAY + 1, 0, RAY, RAY, 1)
    yield Pool(1, 0, 0, 0, 0, 0, RAY, 0)


def valuation():
    choices = set()
    for p in headers(only_solvent=False):
        solvent = p.slack() >= 0
        choices.add(solvent)
        yield p, (*p.marks(), int(solvent))
    check(len(choices) == 2, choices)


VALUATION = """
  | [idle, debt, sr, jr, buf, ib, isr, ijr] =>
    let p : PoolAsset := ⟨idle, debt, sr, jr, buf, ib, isr, ijr⟩
    [p.receivable, p.seniorDue, p.juniorDue, (decide p.solvent).toNat]
"""


def actions():
    for q in range(4):
        for junior in range(2):
            yield (0, q, junior, 0)
            yield (1, q, junior, 0)
        yield (2, q, 0, 0)
        yield (3, q, 0, 0)
        for proceeds in range(5):
            yield (5, q, proceeds, 0)
    for bumps in product((0, 1, RAY // 2), repeat=3):
        yield (4, *bumps)


def accounting():
    controls = {i: set() for i in range(6)}
    for p in headers():
        for action in actions():
            z = settle(p, *action)
            op = action[0]
            controls[op].add(z is not None)
            if z is not None:
                check(z.slack() >= 0, p, action, z)
                if op < 4:
                    check(z.slack() >= p.slack(), p, action, z)
                elif op == 4:
                    check(z.slack() == p.slack(), p, action, z)
            yield (*p, *action), ((1, *z) if z is not None else (0,))
    check(all(len(flags) == 2 for flags in controls.values()), controls)


ACCOUNTING = """
  | [idle, debt, sr, jr, buf, ib, isr, ijr, op, q, x, y] =>
    let p : PoolAsset := ⟨idle, debt, sr, jr, buf, ib, isr, ijr⟩
    let act : CashAction :=
      match op with
      | 0 => .deposit (x == 1) q
      | 1 => .redeem (x == 1) q
      | 2 => .borrow q
      | 3 => .repay q
      | 4 => .accrue q x y
      | _ => .foreclose q x
    match p.step act with
    | none => [0]
    | some z =>
      [1, z.idleCash, z.scaledDebt, z.seniorShares, z.juniorShares,
       z.reserveBuffer, z.borrowIndex, z.seniorIndex, z.juniorIndex]
"""


def utilization():
    # Deposit into a new market, fully redeem after repayment. Includes
    # every utilization from zero to full at these deposit sizes.
    for junior, cash in product(range(2), range(1, 12)):
        for borrowed in range(1, cash + 1):
            yield (junior, cash, borrowed), (cash * OFF, cash - borrowed, borrowed,
                                              cash, 0, 0, 0, 0)


UTILIZATION = """
  | [junior, cash, borrowed] =>
    let trace : Option (List Int) := do
      let p ← PoolAsset.empty.step (.deposit (junior == 1) cash)
      let shares := if junior == 1 then p.juniorShares else p.seniorShares
      let q ← p.step (.borrow borrowed)
      let r ← q.step (.repay borrowed)
      let z ← r.step (.redeem (junior == 1) shares)
      return [shares, q.idleCash, q.scaledDebt, r.idleCash, z.idleCash,
        z.scaledDebt, z.seniorShares, z.juniorShares]
    trace.getD [0]
"""


def rates():
    last_at_util = {}
    for cushion in range(1, 6):
        for variance in range(7):
            pd = ceil(Fraction(RAY * variance, variance + cushion))
            prev = -1
            for u in (*range(10), RAY // 3, RAY // 2, 9 * RAY // 10, RAY - 1):
                util = Fraction(u, RAY)
                target = ceil(RAY * util / (100 * (1 - util)))
                # Required gross return in surviving states, then strip principal.
                rate = ceil((RAY + target) / (1 - Fraction(pd, RAY))) - RAY
                check(rate >= max(prev, last_at_util.get((cushion, u), -1)),
                      variance, cushion, u, rate)
                prev = last_at_util[cushion, u] = rate
                index = RAY * 4 // 3
                bump = ceil(Fraction(index * (rate + 2), RAY))
                yield (variance, cushion, u, index), (pd, rate, bump)


RATES = """
  | [variance, cushion, util, idx] =>
    let pd := kellyPd variance cushion
    [pd, passiveRate pd util, floatingBump idx variance cushion util 2]
"""


def rate_flow():
    # One-lot spread market. Bids of 1 cannot cross the ask of 2. Bids of
    # 3 trade at the seller's price. A harness mutation changes the certificate.
    for cash, debt, buffer in product((0, 1, 3, 100), (0, 1, 5, 100), (0, 1)):
        funds = cash + debt - buffer
        if funds < 0:
            continue
        available = max(0, cash - buffer)
        total = debt + available
        u = min(RAY - 1, floor(Fraction(debt * RAY, total))) if total else 0
        for bid, premium, jr, bad in product((1, 3), (0, RAY), sorted({0, funds // 3, funds}), range(2)):
            sr = funds - jr
            args = (cash, debt, sr, jr, buffer, bid, premium, bad)
            if bad or (bid == 3 and not available):
                yield args, (0, u)
                continue
            service = ceil(Fraction(u * (RAY // 100), RAY - u))
            rate = service + (2 * RAY // 100 if bid == 3 else 0)
            earned = floor(Fraction(rate * debt, RAY))
            weighted = jr * (1 + premium // RAY)
            junior = floor(Fraction(earned * weighted, sr + weighted)) if funds else 0
            senior = earned - junior
            ds = floor(Fraction(senior * RAY, sr)) if sr else 0
            dj = floor(Fraction(junior * RAY, jr)) if jr else 0
            reserve = buffer + earned - ceil(Fraction(ds * sr, RAY)) - ceil(Fraction(dj * jr, RAY))
            check(reserve >= buffer, args)
            yield args, (1, u, RAY + rate, RAY + ds, RAY + dj, reserve)


RATE_FLOW = """
  | [cash,debt,sr,jr,buf,bid,premium,bad] =>
    let p : PoolAsset := ⟨cash,debt,sr,jr,buf,ray,ray,ray⟩
    let book := fun (i : Fin 2) =>
      if i.val == 0 then (⟨⟨2,1,false,0,0⟩,1⟩ : FlowOrder)
      else ⟨⟨bid,1,true,1,0⟩,1⟩
    let cert : TwoTickCert :=
      if bid == 1 then ⟨4+bad,1,0,4⟩ else ⟨2+bad,2,1,4⟩
    let r : RateFrame 2 := ⟨0,1,ray / 100,1,4,premium,book,cert,fun _ => cert.volume⟩
    match r.settle p with
    | none => [0,p.utilizationRay]
    | some z => [1,p.utilizationRay,z.borrowIndex,z.seniorIndex,z.juniorIndex,z.reserveBuffer]
"""


def exercise():
    for shares, mark, cash, slot in product(range(6), (RAY // 2, RAY, 2 * RAY), range(7), range(3)):
        amount = floor(Fraction(shares * mark, RAY))
        if slot == 1 and 0 < amount <= cash and shares <= 4:
            result = (1, cash - amount, 4 - shares, min(shares, amount), max(0, amount - shares))
        else:
            result = (0,)
        yield (shares, mark, cash, slot), result


EXERCISE = """
  | [shares, mark, cash, slot] =>
    let p : PoolAsset := ⟨cash,8,4,0,0,ray,mark,ray⟩
    match (StripLot.mk shares 1 ray).exercise slot p with
    | none => [0]
    | some (z,pt,yt) => [1,z.idleCash,z.seniorShares,pt,yt]
"""


def strips():
    marks = (0, 1, RAY // OFF, RAY // 3, RAY - 1, RAY, RAY + 1, RAY * 7 // 4)
    for shares, strike, at_maturity in product((*range(8), OFF + 1), marks, marks):
        principal = Fraction(shares * strike, RAY)
        payout = Fraction(shares * at_maturity, RAY)
        pt = floor(min(principal, payout))
        # The yield leg receives the remaining whole units including any carry.
        yt = floor(payout - pt)
        check(pt + yt == floor(payout), shares, strike, at_maturity)
        yield (shares, strike, at_maturity), (pt, yt, floor(payout))


STRIPS = """
  | [shares, strike, mark] =>
    let lot : StripLot := ⟨shares, 20, strike⟩
    [lot.pt mark, lot.yt mark, stripValue mark (some lot)]
"""


def split_merge():
    for now, mat, index, amount, free, active in product(
            range(3), range(3), (0, RAY, RAY + 1), range(4), range(4), range(2)):
        ok = not active and now < mat and index and 0 < amount <= free
        result = (1, free - amount, amount, free, 0) if ok else (0,)
        yield (now, mat, index, amount, free, active), result


SPLIT_MERGE = """
  | [now, mat, idx, amount, free, active] =>
    let lot : Option StripLot := if active == 1 then some ⟨2,3,ray⟩ else none
    match splitSenior now mat idx amount free lot with
    | none => [0]
    | some (left, locked) =>
      match mergeSenior left locked with
      | none => [2]
      | some (back, rest) => [1, left, lockedShares locked, back, lockedShares rest]
"""


def vertex(bid, ask, cl=(0, 0), cs=(0, 0), al=(0, 0), allow_short=(0, 0)):
    return bid, ask, cl, cs, al, allow_short


def stress_health(v, long, short):
    # Rewrite the positive-part concentration charge as two linear constraints.
    bid, ask, cl, cs, al, allow_short = v
    uncharged = sum(l * b - s * a for l, s, b, a in zip(long, short, bid, ask))
    charged = sum(l * (b - c + k) - s * (a + d - h)
                  for l, s, b, a, c, d, k, h in zip(long, short, bid, ask, cl, cs, al, allow_short))
    return min(uncharged, charged)


def cones():
    ltv = vertex((6, 6), (10, 10))
    crash = vertex((4, 4), (10, 10))
    concentrated = vertex((6, 7), (8, 9), (1, 3), (2, 1), (2, 1), (1, 2))
    spot = vertex((7, 6), (7, 6))
    hedges = [(spot, vertex((5, 5 + e), (5, 5 + e))) for e in range(3)]
    strict = False
    for rows in ((ltv, crash), (ltv, concentrated), *hedges):
        encoded = tuple(value for row in rows for pair in row for value in pair)
        for a, b, c, d in product(range(3), repeat=4):
            long, short = (a, b), (c, d)
            h = min(stress_health(row, long, short) for row in rows)
            margin = max(0, -h)
            if rows[0] == ltv:
                additive = 6 * (a + b) - 10 * (c + d)
                check(h <= additive, long, short, rows)
                strict |= rows[1] == crash and a * b > 0 and h < 0 <= additive
            elif b == c == 0 and a == d:
                check(margin == a * (rows[1][1][1] - 5), long, short, rows)
            for threshold in sorted({0, h, h + 1}):
                # Signed thresholds travel on a Nat-only wire.
                yield (*encoded, *long, *short, threshold + 100), (
                    int(h >= threshold), margin)
    check(strict, "missing strict dominance witness")
    # A malformed second row must not let a zero portfolio pass at threshold 0.
    for invalid in (vertex((3, 1), (2, 1)), vertex((0, 1), (0, 1)),
                    vertex((1, 1), (1, 1), cl=(2, 0)),
                    vertex((1, 1), (1, 1), allow_short=(0, 2))):
        encoded = tuple(value for row in (spot, invalid) for pair in row for value in pair)
        yield (*encoded, 0, 0, 0, 0, 100), (0, 0)


CONES = """
  | [b0,b1,a0,a1,c0,c1,d0,d1,k0,k1,h0,h1,
     b2,b3,a2,a3,c2,c3,d2,d3,k2,k3,h2,h3,l0,l1,s0,s1,t] =>
    let pair := fun (u v : Nat) (i : Fin 2) => if i.val == 0 then u else v
    let x : StressVertex 2 :=
      ⟨pair b0 b1, pair a0 a1, pair c0 c1, pair d0 d1, pair k0 k1, pair h0 h1⟩
    let y : StressVertex 2 :=
      ⟨pair b2 b3, pair a2 a3, pair c2 c3, pair d2 d3, pair k2 k3, pair h2 h3⟩
    let c : RiskCone 2 2 := ⟨fun i => if i.val == 0 then x else y⟩
    [(coneHealthy c (pair l0 l1) (pair s0 s1) ((t : Int) - 100)).toNat,
     requiredMargin c (pair l0 l1) (pair s0 s1)]
"""


def bands():
    for lots, debt, crit, warn, cap in product(range(6), range(6), range(4), range(4), range(4)):
        health = lots - debt
        if not cap or crit >= warn:
            result = (0,)
        elif health < crit and lots <= 1:
            result = (3, lots)
        elif health < warn:
            result = (2, min((lots + 1) // 2, cap, max(1, (debt + 1) // 4)))
        else:
            result = (1, 0)
        yield (lots, debt, crit, warn, cap), result


BANDS = """
  | [lots, debt, crit, warn, cap] =>
    let c : RiskCone 2 1 := ⟨fun _ => ⟨fun _ => 1, fun _ => 1, fun _ => 0,
      fun _ => 0, fun _ => 0, fun _ => 0⟩⟩
    let b : SoftDeleverageBand 2 := ⟨0, 1, crit, warn, cap, 2⟩
    let l := fun i : Fin 2 => if i.val == 0 then lots else 0
    let s := fun i : Fin 2 => if i.val == 1 then debt else 0
    match salePhase c l s b with
    | none => [0]
    | some phase =>
      let tag : Int := match phase with | .quiet => 1 | .soft => 2 | .hard => 3
      [tag, (saleOrder 0 b lots debt phase).cap 1]
"""


def draws():
    for periods in range(4):
        for flows in product(range(4), repeat=periods):
            for bps, amount, cash in product((0, 1, 3333, 5000, 10000, 10001), range(4), range(4)):
                cap = min(Fraction(min(flows, default=0) * bps, 10000), cash)
                ok = periods >= 2 and 0 < bps <= 10000 and 0 < amount <= cap
                yield (bps, amount, cash, *flows), (int(ok),)


DRAWS = """
  | bps :: amount :: cash :: flows => [(creditDrawLimit bps amount cash flows).toNat]
"""


def payments():
    for now, expiry, due, cash, offered in product(range(4), repeat=5):
        live = now < expiry
        pay = offered if live and 0 < offered <= min(due, cash) else 0
        default = not live and due > 0
        check(not (pay and default), now, expiry, due, cash, offered)
        yield (now, expiry, due, cash, offered), (int(pay > 0), pay, int(default))


PAYMENTS = """
  | [now, expiry, due, cash, offered] =>
    let p := creditPayment now expiry due cash offered
    let h : Compress := fun tag seed => ⟨tag.w0, seed.w0, seed.w1, seed.w2⟩
    let nf := defaultNullifier h ⟨1,2,3,4⟩ now expiry due
    let status : Int := match nf with
      | none => 0
      | some x => if x == ⟨0x44454641554c54,1,2,3⟩ then 1 else 2
    [p.isSome.toNat, p.getD 0, status]
"""


def histories():
    # An authenticated draw at slot 1, an optional partial payment, an expiry
    # tick and a replay/new draw after the window rotates. Terms allow 3 units.
    for amount, paid, now, valid, fresh, required in product(
            range(1, 5), range(5), (2, 3, 4), range(2), range(2), range(2)):
        issued = bool(valid and amount <= 3)
        q = amount if issued else 0
        payment = paid if now < 3 and 0 < paid <= q else 0
        loss = q - payment
        clean = int(issued and payment == q)
        next_draw = int(not loss and (fresh or not issued) and clean >= required)
        # A paid facility cannot be charged twice. An expired partial payment
        # writes off only the outstanding balance. Tags survive epoch rollover.
        yield (amount, paid, now, valid, fresh, required), (
            int(issued), payment, clean, loss, int(loss > 0), next_draw,
            4 - loss - next_draw, loss + next_draw)


HISTORIES = """
  | [amount, paid, now, valid, fresh, required] =>
    let h : Compress := fun x y => ⟨x.w0 + y.w0, x.w1 + y.w1, x.w2 + y.w2, x.w3 + y.w3⟩
    let k : ThreeKeyCustody := ⟨⟨1,0,0,0⟩, ⟨2,0,0,0⟩, ⟨3,0,0,0⟩⟩
    let account := fun (id : UInt64) (cash : Nat) =>
      let v : BonsaiVault := ⟨id,k,default,default,0,0,0,default⟩
      refresh h (⟨v,fun _ => cash,fun _ => 0,fun _ => 0,0,0,0⟩ : Account 1)
    let s : CreditState := ⟨⟨account 0 4,account 1 0,default,0,none,0⟩,⟨[],[],⟨0,[]⟩⟩⟩
    let t : CreditTerms := ⟨default,default,default,10,10,5000,0⟩
    let verify := fun (ok : Nat) (id : UInt64) => fun (_ : List UInt8) =>
      if ok == 1 then some (⟨⟨id,0,0,0⟩,default,default,default,s.line.customer h,1,[8,6]⟩
        : PqtlsnCashFlow) else none
    let signed := [k.ownerKey, k.peerOrRecoveryKey]
    let frame := fun (u : CreditState) (slot : Nat) (e : UInt64) =>
      (⟨creditRoot h u.line,slot,e,signed,signed⟩ : CreditFrame)
    let (a,_) := creditStep h t (verify valid 1) s (frame s 1 0) (.draw [] amount 3)
    let (b,_) := creditStep h t (verify 0 0) a (frame a now 0) (.pay paid default)
    let (c,_) := creditStep h t (verify 0 0) b (frame b 4 0) .tick
    let t' := {t with minCleanCount := required}
    let (d,_) := creditStep h t' (verify 1 (fresh+1).toUInt64) c (frame c 5 1) (.draw [] 1 7)
    [a.line.pending.isSome.toNat, (b.line.junior.cash 0 : Int) - a.line.junior.cash 0,
     c.line.cleanCount, c.line.writtenOff, d.registry.revoked.length, d.line.due,
     d.line.junior.cash 0, d.line.borrower.cash 0]
"""


def budgets():
    # Floor each signed term separately. Flooring the marked total once
    # can admit extra withdrawals when several positions have remainders.
    caught = False
    for ib, si, ji in ((3 * RAY // 2,) * 3, (5 * RAY // 4, 7 * RAY // 10, RAY + 1),
                       (RAY, RAY // OFF, 0)):
        for debt, sr, jr in product(range(-2, 3), repeat=3):
            d, s, j = Fraction(debt * ib, RAY), Fraction(sr * si, RAY), Fraction(jr * ji, RAY)
            limit = floor(d) - ceil(s) - ceil(j)
            for cash in range(-4, 5):
                caught |= limit < cash <= floor(d - s - j)
                yield (ib, si, ji, cash + 4, debt + 2, sr + 2, jr + 2), (int(cash <= limit),)
    check(caught, "missing signed rounding carry")


BUDGETS = """
  | [ib,si,ji,c,d,s,j] =>
    let p : PoolAsset := ⟨0,0,0,0,0,ib,si,ji⟩
    [(withinBudget p ((c : Int)-4) ((d : Int)-2) ((s : Int)-2) ((j : Int)-2)).toNat]
"""


def batches():
    # Borrow, deposit senior, deposit junior. One column per asset and
    # position type. Asset 1 always has a draw of 2 and deposits of 1 and 2.
    # The identity matrix is a transparent serialization fixture only.
    for q, senior, junior in product(range(1, 5), range(1, 4), range(2, 5)):
        debt = ceil(Fraction(2 * q, 3))
        shares = floor(Fraction(2 * junior, 3))
        net = q - senior - junior
        totals = (net, -1, debt, 2, senior, 1, shares, 1)
        initial = Pool(5, 0, 5, 0, 0, 3 * RAY // 2, RAY, 3 * RAY // 2)
        final = initial._replace(idle=5 - net, debt=debt, senior=5 + senior, junior=shares)
        check(final.slack() >= initial.slack(), q, senior, junior)
        for fault in range(10):
            yield (q, senior, junior, fault), (int(fault == 0), 0, 1, 1, *totals)


BATCHES = """
  | [q,s,j,fault] =>
    let pair := fun (x y : Int) (a : Fin 2) => if a.val == 0 then x else y
    let p : PoolAsset := ⟨5,0,5,0,0,3*ray/2,ray,3*ray/2⟩
    let leg := fun (cash debt sr jr : Fin 2 → Int) (mask : Int) =>
      ((lendColumns cash debt sr jr,fun _ _ => mask) : BdlopLeg (lendWidth 2) 1 1)
    let z := pair 0 0
    let borrower := leg (pair q 2) (pair (p.borrowUnits q) (p.borrowUnits 2)) z z 1
    let senior := leg (pair (-(s : Int)) (-1)) z (pair (p.mintShares false s) 1) z (-1)
    let junior := leg (pair (-(j : Int)) (-2)) z z (pair (p.mintShares true j) 1) 1
    let legs := [borrower, senior, junior]
    let matrix : Aurora.Proof.LatticeBackends.ModuleSisMatrix 9 (lendWidth 2 + 1) 1 :=
      ⟨fun i k _ => if i.val == k.val then 1 else 0⟩
    let cs := (match fault with
      | 7 => [borrower, senior]
      | 8 => borrower :: legs
      | 9 => []
      | _ => legs).map (commitLeg matrix)
    let after := fun a : Fin 2 =>
      if a.val == 0 then
        let u := ((p.borrow q).deposit false s).deposit true j
        {u with
          idleCash := u.idleCash + (fault == 1).toNat
          scaledDebt := u.scaledDebt + (fault == 2).toNat
          seniorShares := u.seniorShares + (fault == 3).toNat
          juniorShares := u.juniorShares + (fault == 4).toNat}
      else ((p.borrow 2).deposit false 1).deposit true 2
    let cone : RiskCone 2 1 := ⟨fun _ => ⟨fun _ => 1, fun _ => 1, fun _ => 0,
      fun _ => 0, fun _ => 0, fun _ => 0⟩⟩
    let e : LendEpoch 2 1 := ⟨fun _ => p, after, cone, 1, 2, default⟩
    let mask : Int := if fault == 5 then 0 else if fault == 6 then 4 else 1
    let ok := aggregateEquation matrix 1 cs (headerDelta e) (fun _ _ => mask)
    let live := publicBalance matrix 1 cs (headerDelta e) (fun _ _ => mask)
    let priced := legs.all (costedLeg e.before)
    let bounded := legs.all (shortLeg 1)
    [Int.ofNat ok.toNat, live.toNat, priced.toNat, bounded.toNat] ++
      (List.finRange (lendWidth 2)).map (netFlow legs)
"""


def sale_limits():
    # Compare the exact 95% ratio including an equality and a one-tick miss.
    # Half of each indivisible inventory rounds up. The first lot is exempt
    # from the debt cap, but every multi-lot execution must respect it.
    prices = ((0, 1, 1), (1, 0, 1), (1, 1, 0), (1, 1, 1), (3, 2, 1),
              (3, 2, 2), (20, 19, 1), (20, 1, 18), (20, 1, 19))
    for (good, quote, ask), lots, debt, qty in product(
            prices, range(6), (0, 1, 3, 4, 7, 8, 75, 76), range(4)):
        fair = good > 0 and quote > 0 and ask >= Fraction(19 * good, 20 * quote)
        cap = ceil(Fraction(debt, 2))
        order = debt > 0 and qty <= ceil(Fraction(lots, 2)) and (qty <= 1 or qty * ask <= cap)
        for fill, tick in product(range(qty + 1), (ask, ask + 1)):
            execution = fill <= 1 or fill * tick <= cap
            yield (good, quote, lots, debt, qty, ask, fill, tick), (int(fair and order and execution),)


SALE_LIMITS = """
  | [good,quote,lots,debt,qty,ask,fill,tick] =>
    [(saleWithinLimits good quote lots debt qty ask fill tick).toNat]
"""


def sales():
    # Funded one-bid sales at the seller's limit, including requests that
    # exceed the close limit or would prematurely trigger a write-off.
    # A second row can veto the signed limit (4). A valid owner quorum
    # missing the program key (5) cannot authorize a forced sale.
    for lots, debt, index, bid, fault in product(
            range(1, 5), range(1, 5), (RAY, 3 * RAY // 2, 3 * RAY), range(2), range(6)):
        pool = Pool(4, debt, 2, 1, 1, index, RAY, RAY)
        price = Fraction(index, RAY)
        due = ceil(price * debt)
        extra = int(fault == 3)
        health = (lots + extra) * bid - due
        soft = health >= 0 or lots + extra > 1
        tick = 2
        cap = min((lots + 1) // 2, 2, max(1, (due + 1) // 4)) if soft else lots
        for qty in range(1, 1 + min(lots, 2)):
            args = (lots, debt, index, bid, fault, qty, tick)
            proceeds = qty * tick
            blocked = (health >= 2 or fault in (1, 2, 4, 5) or qty > cap
                       or cap * tick > max((due + 1) // 2, tick))
            if soft:
                units = min(debt, floor(proceeds / price))
                paid = ceil(price * units)
                new = settle(pool, 3, units, 0, 0)
            else:
                units = debt
                paid = min(due, proceeds)
                blocked |= paid < due and (qty < lots or extra > 0)
                new = settle(pool, 5, units, paid, 0)
            if blocked or new is None:
                yield args, (0,)
            else:
                check(new.slack() >= 0 and proceeds >= paid, args)
                yield args, (1, lots - qty, debt - units, proceeds - paid, new.idle, new.debt,
                             new.senior_idx, new.junior_idx, new.buffer)


SALES = """
  | [lots,debt,idx,bid,fault,qty,tick] =>
    let h : Compress := fun x y => ⟨x.w0 + y.w0, x.w1 + y.w1, x.w2 + y.w2, x.w3 + y.w3⟩
    let k : ThreeKeyCustody := ⟨⟨1,0,0,0⟩, ⟨2,0,0,0⟩, ⟨3,0,0,0⟩⟩
    let b : SoftDeleverageBand 2 := ⟨0,1,0,2,2,2⟩
    let v : BonsaiVault := ⟨0,k,bandCommit h 0 b default,default,0,0,0,default⟩
    let pair := fun (x y : Nat) (i : Fin 2) => if i.val == 0 then x else y
    let u := refresh h (⟨v,pair 0 0,pair lots 0,pair 0 debt,0,0,0⟩ : Account 2)
    let c : RiskCone 2 2 := ⟨fun row =>
      let mark := if row.val == 1 && fault == 4 then 3 else 1
      ⟨pair bid 1,pair mark 1,pair 0 0,pair 0 0,pair 0 0,pair 0 0⟩⟩
    let p : PoolAsset := ⟨4,debt,2,1,1,idx,ray,ray⟩
    let book := fun i : Fin 2 =>
      if i.val == 0 then saleOrder 0 b lots (p.repayCash debt)
        (if lots + (fault == 3).toNat > 1 || (lots + (fault == 3).toNat) * bid ≥ p.repayCash debt
         then .soft else .hard)
      else ⟨⟨3,qty,true,1,0⟩,qty⟩
    let auth := if fault == 2 then [k.programPda]
      else if fault == 5 then [k.ownerKey,k.peerOrRecoveryKey]
      else [k.programPda,k.peerOrRecoveryKey]
    let x : ConeSale 2 2 := ⟨b,default,auth,4,book,⟨tick,tick,qty,4⟩,fun _ => qty,0⟩
    let now := if fault == 1 then 0 else 1
    match clearConeSale h c (fun _ => p) now u (pair (fault == 3).toNat 0) x with
    | none => [0]
    | some (a,z) => [1,a.collateral 0,a.debt 1,a.cash 1,z.idleCash,z.scaledDebt,
                      z.seniorIndex,z.juniorIndex,z.reserveBuffer]
"""


def profiles():
    # The production profile must reject the small serialization fixture
    # even when its arithmetic checks out.
    cap = 2**48
    for rank, masks, degree, bound, size in product(
            (1, 2, 3), (1, 2, 3), (1, 255, 256, 512), (0, 1, cap, cap + 1),
            (0, 1, 2048, 2049)):
        live = (rank >= 2 and masks >= 2 and degree >= 256 and
                0 < bound <= cap and 0 < size <= 2048)
        yield (rank, masks, degree, bound, size), (int(live),)
    for value, blind in product((0, cap - 1, cap, cap + 1, 2**64), (0, 1, 2)):
        yield (value, blind), (int(value <= cap and blind <= 1),)


PROFILES = """
  | [rank,masks,degree,bound,size] => [(bdlopParameters rank masks degree bound size).toNat]
  | [val,blind] =>
    let l : BdlopLeg 2 1 1 :=
      (fun a => if a.val == 0 then val else -(val : Int), fun _ _ => -(blind : Int))
    [(shortLeg 1 l).toNat]
"""


def production_shape():
    # One nonzero aggregate at the minimum production dimensions, plus
    # a structurally identical case with a mismatched public transfer.
    for total in (4, 5):
        yield (total,), (int(total == 4),)


PRODUCTION_SHAPE = """
  | [total] =>
    let matrix : Aurora.Proof.LatticeBackends.ModuleSisMatrix 2 (1+2) 256 :=
      ⟨fun i k t => ((i.val + 3) * (k.val + 1) + t.val : Nat)⟩
    let l : BdlopLeg 1 2 256 := (fun _ => 5, fun i _ => i.val)
    let r : BdlopLeg 1 2 256 := (fun _ => -1, fun _ t => t.val % 2)
    let mask := fun (i : Fin 2) (t : Fin 256) => ((i.val + t.val % 2 : Nat) : Int)
    [(publicBalance matrix 1 ([l,r].map (commitLeg matrix)) (fun _ => total) mask).toNat]
"""


# Each table supplies the module, reference rows and a direct Lean adapter.
TABLES = {
    "production_shape": ("PublicBalance", production_shape, PRODUCTION_SHAPE),
    "profiles": ("VaultAndBdlop", profiles, PROFILES),
    "budgets": ("BatchBudget", budgets, BUDGETS),
    "batches": ("LocalLend", batches, BATCHES),
    "rounding": ("ShareMath", rounding, ROUNDING),
    "valuation": ("FractionalPool", valuation, VALUATION),
    "accounting": ("FractionalPool", accounting, ACCOUNTING),
    "utilization": ("FractionalPool", utilization, UTILIZATION),
    "rate_flow": ("RateStrips", rate_flow, RATE_FLOW),
    "exercise": ("RateStrips", exercise, EXERCISE),
    "rates": ("RateStrips", rates, RATES),
    "split_merge": ("RateStrips", split_merge, SPLIT_MERGE),
    "strips": ("RateStrips", strips, STRIPS),
    "cones": ("RiskCone", cones, CONES),
    "sale_limits": ("DreggLend", sale_limits, SALE_LIMITS),
    "sales": ("ConeLiquidation", sales, SALES),
    "bands": ("ConeLiquidation", bands, BANDS),
    "draws": ("CreditCompartment", draws, DRAWS),
    "payments": ("CreditCompartment", payments, PAYMENTS),
    "histories": ("CreditCompartment", histories, HISTORIES),
}


def probe_source(tables):
    modules = sorted({TABLES[name][0] for name in tables})
    code = [f"import Aurora.Protocol.DreggFi.{module}" for module in modules]
    code.append("open Aurora.Protocol.DreggFiSpine")
    for name in tables:
        code.append(f"private def read_{name} : List Nat → List Int{TABLES[name][2]}  | _ => []")
    code.append("private def probe : List Nat → List Int")
    for i, name in enumerate(tables):
        code.append(f"  | {i} :: args => read_{name} args")
    code.append("  | _ => []")
    code.append("""
def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some args := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "malformed row")
    let row := probe args
    if row.isEmpty then throw (IO.userError "wrong tag or arity")
    IO.println (String.intercalate " " (row.map toString))
""")
    return "\n".join(code)


def run_lean(tables, cases):
    if sys.platform == "darwin":
        raise SystemExit("Use --lean on a Linux build host.")
    data = "".join(" ".join(map(str, (tag, *args))) + "\n" for tag, args, _ in cases)
    with TemporaryDirectory() as tmp:
        probe = Path(tmp) / "Probe.lean"
        probe.write_text(probe_source(tables), encoding="utf-8")
        cmd = ["lean"] if os.getenv("LEAN_PATH") else ["lake", "env", "lean"]
        result = subprocess.run([*cmd, "--run", str(probe)], text=True, input=data,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        diagnostics = "\n".join(line for line in result.stdout.splitlines()
                                if line and line[0] not in "-0123456789")
        raise RuntimeError(f"Lean probe failed ({result.returncode})\n{diagnostics[:3000]}")
    rows = result.stdout.splitlines()
    if len(rows) != len(cases):
        raise ValueError(f"expected {len(cases)} rows, got {len(rows)}. First rows {rows[:5]}")
    for i, ((tag, args, expected), actual) in enumerate(zip(cases, rows)):
        if actual != " ".join(map(str, expected)):
            raise ValueError(f"{tables[tag]} row {i}, input {args}, "
                             f"Python expected {expected}, Lean returned {actual!r}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--reference-only", action="store_true")
    modes.add_argument("--lean", action="store_true")
    parser.add_argument("--only", nargs="+", choices=TABLES)
    args = parser.parse_args()
    fast = [name for name in TABLES if name != "production_shape"]
    tables = list(dict.fromkeys(args.only or fast))
    counts, cases = {}, []
    for tag, name in enumerate(tables):
        before = len(cases)
        cases.extend((tag, row, expected) for row, expected in TABLES[name][1]())
        counts[name] = len(cases) - before
        check(counts[name] > 0, name)
    report = {"mode": "reference-only", "corpusSize": len(cases), "perTarget": counts}
    if args.lean:
        run_lean(tables, cases)
        report.update(mode="lean", agreements=len(cases))
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
