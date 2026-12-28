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

    def crash(path, side):
        # Terminate this test client inside the real transaction, or after
        # commit before printing its reply. Do not run the context cleanup.
        program = """
import os, sys
from pathlib import Path
sys.path.insert(0, sys.argv[1])
import fifo_receiver as receiver
path = Path(sys.argv[2])
with receiver.transaction(path) as db:
    answer = receiver.claim(db, path.parent, "alice", Path(sys.argv[3]))
    if answer["status"] != "committed":
        raise RuntimeError(answer)
    if sys.argv[4] == "before":
        os._exit(80)
os._exit(81)
"""
        result = subprocess.run([sys.executable, "-c", program, script.parent,
                                 path, ax, side], timeout=60)
        require(result.returncode == (80 if side == "before" else 81),
                f"Failed to reach the {side} commit cut")

    db = root / "receiver.db"
    invoke(db, "claim", "alice", ax, accepted=False)
    require(not db.exists(), "A claim created an uninitialized receiver")
    install(db)
    invoke(db, "claim", "alice", bx, accepted=False)
    crash(db, "before")
    require(not rows(db), "An uncommitted debit survived an interrupted client")
    crash(db, "after")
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

    with closing(sqlite3.connect(db, isolation_level=None)) as conn:
        def replace(row):
            conn.execute("UPDATE journal SET payment = ? WHERE seq = 1", (row,))
        for damaged in (committed[0][:-1], committed[0][:-1] + bytes([committed[0][-1] ^ 1])):
            replace(damaged)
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
