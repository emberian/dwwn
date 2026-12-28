#!/usr/bin/env python3
"""Exercise the ordered issuer, indexed verifier and durable local receiver."""

from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
import json
from pathlib import Path
import sqlite3
import subprocess
import sys
import tempfile

BIN = Path(__file__).resolve().parents[1] / ".lake" / "build" / "bin"


def run(tool, *args, accepted=True):
    result = subprocess.run([BIN / tool, *args], capture_output=True, text=True)
    want = 0 if accepted else 1
    if result.returncode != want:
        raise RuntimeError(f"{tool} {args} returned {result.returncode}, expected {want}\n"
                           f"{result.stdout}{result.stderr}")
    return result.stdout


def recovery(root, receipts):
    """Use independent processes, including exits on either side of COMMIT."""
    script = Path(__file__).with_name("fifo_receiver.py").resolve()
    ap, ax = receipts["alice"]
    bp, bx = receipts["bob"]

    def invoke(path, *args, accepted=True):
        result = subprocess.run([sys.executable, script, path, *args],
                                capture_output=True, text=True, timeout=60)
        if result.returncode != (0 if accepted else 1):
            raise RuntimeError(f"Unexpected receiver result {result.returncode} "
                               f"{result.stdout} {result.stderr}")
        if accepted and result.stdout:
            return json.loads(result.stdout)

    def install(path, accepted=True):
        invoke(path, "install", "--alice-pin", ap, "--bob-pin", bp, accepted=accepted)

    def require(condition, reason):
        if not condition:
            raise RuntimeError(reason)

    def rows(path):
        with closing(sqlite3.connect(path)) as db:
            return [entry[0] for entry in db.execute("SELECT payment FROM journal ORDER BY seq")]

    def crash(path, side, extension=None):
        # Terminate this test client inside the real transaction, or after
        # commit before printing its reply. Do not run the context cleanup.
        program = """
import os, sys
from pathlib import Path
sys.path.insert(0, sys.argv[1])
import fifo_receiver as receiver
path = Path(sys.argv[2])
with receiver.transaction(path) as db:
    if len(sys.argv) == 7:
        answer = receiver.advance(db, path.parent, Path(sys.argv[5]), Path(sys.argv[6]))
        expected = "advanced"
    else:
        answer = receiver.claim(db, path.parent, "alice", Path(sys.argv[3]))
        expected = "committed"
    if answer["status"] != expected:
        raise RuntimeError(answer)
    if sys.argv[4] == "before":
        os._exit(80)
os._exit(81)
"""
        result = subprocess.run([sys.executable, "-c", program, script.parent,
                                 path, ax, side, *(extension or ())], timeout=60)
        require(result.returncode == (80 if side == "before" else 81),
                f"Failed to reach the {side} commit cut")

    db = root / "receiver.db"
    invoke(db, "claim", "alice", ax, accepted=False)
    invoke(db, "status", "alice", ax, accepted=False)
    require(not db.exists(), "A claim created an uninitialized receiver")
    install(db)
    invoke(db, "claim", "alice", bx, accepted=False)
    crash(db, "before")
    require(not rows(db), "An uncommitted debit survived an interrupted client")
    unclaimed = dict(status="unclaimed", holder="alice", seq=None)
    require(invoke(db, "status", "alice", ax) == unclaimed and not rows(db),
            "Checking a lost pre-commit reply created a payment")
    crash(db, "after")
    recorded = dict(status="recorded", holder="alice", seq=1, proceeds=1, refund=1)
    require(invoke(db, "status", "alice", ax) == recorded, "Lost the committed reply")
    committed = rows(db)
    require(len(committed) == 1, "Lost the committed debit with its reply")
    install(db, accepted=False)
    answer = invoke(db, "claim", "bob", bx)
    require(answer == dict(status="committed", seq=2, holder="bob", proceeds=0, refund=20),
            f"Other holder affected by lost reply {answer}")
    invoke(db, "claim", "alice", bx, accepted=False)
    answer = invoke(db, "claim", "alice", ax)
    require(answer == dict(status="acknowledged", seq=1, holder="alice", proceeds=1, refund=1),
            f"Incorrect retry {answer}")
    both = rows(db)
    require(len(both) == 2 and both[:1] == committed and all(len(r) == 288 for r in both),
            "Retry changed the payment log")
    # A second issuer can make another valid pair for this row. Its proof
    # must not replace the installation's original pin, even on a retry.
    new_pin, new_proof = root / "new.pin", root / "new.proof"
    run("aurora-prove", "--fifo-exit-demo", "alice", "--emit-pin", new_pin, "--out", new_proof)
    run("aurora-verify", "--fifo-exit-demo", "alice", "--pin", new_pin, "--proof", new_proof)
    invoke(db, "claim", "alice", new_proof, accepted=False)
    invoke(db, "status", "alice", new_proof, accepted=False)
    invoke(db, "status", "alice", bx, accepted=False)
    require(invoke(db, "status", "alice", ax) == recorded, "Receipt lookup changed after Bob")

    # A concurrent writer has already staged Alice's real instruction.
    # A status check can read the prior commit before this writer finishes.
    pending = root / "pending.db"
    install(pending)
    with closing(sqlite3.connect(pending, isolation_level=None)) as writer:
        writer.execute("BEGIN IMMEDIATE")
        writer.execute("INSERT INTO journal VALUES (1, ?)", (committed[0],))
        writer.execute("UPDATE head SET count = 1")
        require(invoke(pending, "status", "alice", ax) == unclaimed, "Read a pending payment")
        writer.commit()
    require(invoke(pending, "status", "alice", ax) == recorded, "Missed the published payment")
    print("PASS holder status uses the committed journal without claiming")
    print("PASS interrupted commit, lost reply, interleaved payment and independent pin")

    race = root / "race.db"
    install(race)
    with ThreadPoolExecutor(max_workers=4) as pool:
        calls = [pool.submit(invoke, race, "claim", h, receipts[h][1])
                 for h in ("bob", "alice", "alice", "bob")]
        replies = [job.result() for job in calls]
    raced = rows(race)
    require(sorted(raced) == sorted(both), "Concurrent claims changed a payout")
    for holder, row, amounts in [("alice", both[0], (1, 1)), ("bob", both[1], (0, 20))]:
        pair = [r for r in replies if r["holder"] == holder]
        require(sorted(r["status"] for r in pair) == ["acknowledged", "committed"],
                "Competing writers paid twice")
        require(all(r["seq"] == raced.index(row) + 1 and
                    (r["proceeds"], r["refund"]) == amounts for r in pair),
                "Racing reply disagrees with its committed instruction")
    print("PASS four competing clients committed each of two distinct payments once")

    # The second batch cannot pay an old position twice, even if the
    # receiver lost the first reply and the operator restarts at the cut.
    later = root / "growing.db"
    install(later)
    cp, cx = root / "carol.pin", root / "carol.proof"
    run("aurora-prove", "--fifo-exit-demo", "carol", "--emit-pin", cp, "--out", cx)
    run("aurora-verify", "--fifo-exit-demo", "carol", "--pin", cp, "--proof", cx)
    extend = ("advance", "--carol-pin", cp, "--proof", cx)
    # The existing operator checks this exact JSON object before it installs.
    old_log = root / "committed"
    old_log.write_bytes(committed[0])
    compact = run("aurora-verify", "--fifo-advance-demo", "--pin", cp,
                  "--proof", cx, "--committed", old_log)
    require(json.loads(compact) == {"height": 2}, "Incompatible extension reply")
    retry = run("aurora-verify", "--fifo-exit-demo", "alice", "--pin", ap,
                "--proof", ax, "--committed", old_log)
    require(set(json.loads(retry)) == {"fresh", "instruction"}, "Incompatible receipt reply")
    crash(later, "after")
    issued = invoke(later, "inspect")
    require((issued["height"], issued["locked"], issued["positions"], issued["nextLeaf"],
             issued["firstNoteSpent"], issued["committed"], issued["pinned"]) ==
            (1, 30, 2, 1, False, 1, True), "First checkpoint is not the funded settlement")
    invoke(later, "advance", "--carol-pin", cp, "--proof", ax, accepted=False)
    invoke(later, "claim", "carol", cx, accepted=False)
    invoke(later, "status", "carol", cx, accepted=False)
    crash(later, "before", (cp, cx))
    invoke(later, "claim", "carol", cx, accepted=False)
    require(rows(later) == committed and invoke(later, "inspect") == issued,
            "Rejected or interrupted extension affected a payment or the note root")
    crash(later, "after", (cp, cx))
    rotated = invoke(later, "inspect")
    require((rotated["height"], rotated["locked"], rotated["positions"], rotated["nextLeaf"],
             rotated["firstNoteSpent"], rotated["committed"], rotated["pinned"]) ==
            (2, 27, 3, 2, True, 1, True) and rotated["root"] != issued["root"],
            "A committed extension did not spend and replace the first note")
    require(rows(later) == committed, "Advancing paid a claim without a request")
    invoke(later, *extend, accepted=False)
    invoke(later, "claim", "alice", cx, accepted=False)
    invoke(later, "claim", "carol", ax, accepted=False)
    require(invoke(later, "status", "carol", cx) == dict(unclaimed, holder="carol"),
            "Equal amounts confused Carol with Alice")
    require(invoke(later, "status", "alice", ax) == recorded and rows(later) == committed,
            "Looking up an old claim after rotation changed the journal")
    new = invoke(later, "claim", "carol", cx)
    require(invoke(later, "status", "carol", cx) == dict(new, status="recorded"),
            "Carol's payment did not have its own record")
    require(new == dict(status="committed", holder="carol", seq=2, proceeds=1, refund=1),
            f"Wrong new entitlement {new}")
    require(invoke(later, "claim", "alice", ax) == answer, "Original acknowledgement changed")
    require(invoke(later, "claim", "bob", bx) ==
            dict(status="committed", holder="bob", seq=3, proceeds=0, refund=20),
            "Pre-migration receipt failed after further settlement")
    require(invoke(later, "claim", "carol", cx) == dict(new, status="acknowledged"),
            "New holder was paid twice")
    paid = rows(later)
    require(len(paid) == 3 and paid[::2] == both and paid[1] != paid[0],
            "The second settlement changed old positions or confused equal amounts")

    # Advancing after both earlier claims must yield the same payouts.
    require(invoke(race, *extend) == dict(status="advanced", height=2, committed=2),
            "A fully paid journal did not advance")
    require(invoke(race, "claim", "carol", cx) == dict(new, seq=3), "New payment not appended")
    require(sorted(rows(race)) == sorted(paid), "Payout set depends on claim order")
    overlap = root / "concurrent-extension.db"
    install(overlap)
    with ThreadPoolExecutor(max_workers=3) as pool:
        one = pool.submit(invoke, overlap, "claim", "alice", ax)
        install_next = pool.submit(invoke, overlap, *extend)
        two = pool.submit(invoke, overlap, "claim", "bob", bx)
        cut = install_next.result()
        require(cut["height"] == 2 and cut["committed"] in (0, 1, 2), "Invalid extension result")
        require({one.result()["seq"], two.result()["seq"]} == {1, 2}, "Payment sequence skipped")
    require(invoke(overlap, "claim", "carol", cx) == dict(new, seq=3)
            and sorted(rows(overlap)) == sorted(paid), "Extension lost a concurrent payment")
    require(invoke(overlap, "inspect") == dict(rotated, committed=3),
            "Concurrent settlement produced a different note ledger")
    print("PASS signed extension, crash on either side of installation, old and new receipts")
    print("PASS concurrent settlement and claims preserve the same three payments")

    # Substitute the other real root, keeping the payment records intact.
    with closing(sqlite3.connect(db, isolation_level=None)) as conn:
        conn.execute("UPDATE head SET pool_root = ?", (bytes.fromhex(rotated["root"]),))
        invoke(db, "inspect", accepted=False)
        invoke(db, "status", "alice", ax, accepted=False)
        invoke(db, *extend, accepted=False)
        invoke(db, "claim", "bob", bx, accepted=False)
        require(rows(db) == both, "A mismatched checkpoint changed the journal")
        conn.execute("UPDATE head SET pool_root = ?", (bytes.fromhex(issued["root"]),))
    require(invoke(db, "inspect") == dict(issued, committed=2), "Restored checkpoint mismatch")
    print("PASS note issuance, replacement and stale root refusal")

    # Exercise both original schemas on disk. The older format had no
    # stored root. A failed or interrupted adoption must leave it unchanged.
    for height in (1, 2):
        prior = root / f"prior-{height}.db"
        old_payments = committed if height == 1 else paid[:2]
        pairs = [("alice", ap.read_bytes()), ("bob", bp.read_bytes())]
        if height == 2:
            pairs.append(("carol", cp.read_bytes()))
        with closing(sqlite3.connect(prior, isolation_level=None)) as conn:
            conn.execute("CREATE TABLE installation (holder TEXT PRIMARY KEY, pin BLOB UNIQUE NOT NULL)")
            conn.executemany("INSERT INTO installation VALUES (?, ?)", pairs)
            conn.execute("CREATE TABLE journal (seq INTEGER PRIMARY KEY, payment BLOB UNIQUE NOT NULL)")
            conn.executemany("INSERT INTO journal VALUES (?, ?)", enumerate(old_payments, 1))
            conn.execute("CREATE TABLE head (count INTEGER NOT NULL)")
            conn.execute("INSERT INTO head VALUES (?)", (len(old_payments),))
            if height == 2:
                conn.execute("ALTER TABLE head ADD COLUMN height INTEGER NOT NULL DEFAULT 2")
        before = invoke(prior, "inspect")
        require(before == dict(issued if height == 1 else rotated, committed=height, pinned=False),
                "Unexpected original journal")
        original = prior.read_bytes()
        require(invoke(prior, "status", "alice", ax) == recorded
                and invoke(prior, "status", "bob", bx) == dict(unclaimed, holder="bob")
                and prior.read_bytes() == original, "Status changed a legacy checkpoint")
        invoke(prior, "claim", "alice", bx, accepted=False)
        if height == 1:
            crash(prior, "before", (cp, cx))
        require(invoke(prior, "inspect") == before, "Failed operation published a checkpoint")
        require(invoke(prior, "claim", "alice", ax) == answer and rows(prior) == old_payments,
                "A receipt changed during checkpoint adoption")
        require(invoke(prior, "inspect") == dict(before, pinned=True), "Missing adopted checkpoint")
        if height == 1:
            invoke(prior, *extend)
        require(invoke(prior, "claim", "bob", bx)["refund"] == 20, "Lost the other old payout")
    print("PASS both original journal formats adopt the funded root without another payment")

    with closing(sqlite3.connect(db, isolation_level=None)) as conn:
        def replace(row):
            conn.execute("UPDATE journal SET payment = ? WHERE seq = 1", (row,))
        for damaged in (committed[0][:-1], committed[0][:-1] + bytes([committed[0][-1] ^ 1])):
            replace(damaged)
            invoke(db, "status", "bob", bx, accepted=False)
            invoke(db, "claim", "bob", bx, accepted=False)
            require(rows(db) == [damaged, both[1]], "Failed recovery changed the log")
        replace(committed[0])
        conn.execute("DELETE FROM journal WHERE seq = 2")
        invoke(db, "claim", "bob", bx, accepted=False)
    print("PASS truncated, changed and missing payment records refused")


def main():
    with tempfile.TemporaryDirectory(dir=".") as scratch:
        root = Path(scratch)
        receipts = {}
        for who, amounts in [("alice", (1, 1)), ("bob", (0, 20))]:
            pin, proof = root / f"{who}.pin", root / f"{who}.proof"
            run("aurora-prove", "--fifo-exit-demo", who, "--emit-pin", pin, "--out", proof)
            if pin.stat().st_size != 288 or proof.stat().st_size == 0:
                raise RuntimeError("Incomplete receipt")
            receipts[who] = pin, proof
            answer = run("aurora-verify", "--fifo-exit-demo", who, "--pin", pin, "--proof", proof)
            if f"proceeds={amounts[0]} refund={amounts[1]} replay=refused" not in answer:
                raise RuntimeError(f"Unexpected payment: {answer}")
            print(answer.strip())

        def refuse(who, pin, proof):
            run("aurora-verify", "--fifo-exit-demo", who, "--pin", pin, "--proof", proof,
                accepted=False)

        pin, proof = receipts["alice"]
        other_pin, other_proof = receipts["bob"]
        refuse("bob", pin, proof)
        refuse("alice", other_pin, proof)
        refuse("alice", pin, other_proof)
        raw = proof.read_bytes()
        changed = root / "changed"
        for data in (raw[:-1], raw + b"\x00", bytes([raw[0] ^ 1]) + raw[1:],
                     raw[:-1] + bytes([raw[-1] ^ 1])):
            changed.write_bytes(data)
            refuse("alice", pin, changed)
        roots = pin.read_bytes()
        for i in range(0, len(roots), 48):
            changed.write_bytes(roots[:i] + bytes([roots[i] ^ 1]) + roots[i + 1:])
            refuse("alice", changed, proof)
        print("PASS mismatched holders, substituted pins, and altered proofs refused")
        recovery(root, receipts)


if __name__ == "__main__":
    main()
