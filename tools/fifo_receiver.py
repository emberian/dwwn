#!/usr/bin/env python3
"""Single-host FIFO demo. Keep the database, its directory and the pins private.

The installation owns the prior history and pins. A claim supplies just a demo
holder name and the receipt. The committed instruction is the local payout.
"""
import argparse
from contextlib import closing, contextmanager
import json
import os
from pathlib import Path
import sqlite3
import struct
import subprocess
import sys
import tempfile

VERIFY = Path(__file__).resolve().parents[1] / ".lake/build/bin/aurora-verify"
HOLDERS = ("alice", "bob")
RECORD = struct.Struct("<36Q")  # Receipt.fields, six rows of six words


@contextmanager
def transaction(path):
    # Never initialize a missing journal on a retry. Hold the write lock from
    # the first read until after the decision and its payment have committed.
    with closing(sqlite3.connect(path.resolve().as_uri() + "?mode=rw", uri=True,
                                 isolation_level=None, timeout=30)) as db:
        db.execute("PRAGMA synchronous=FULL")
        db.execute("BEGIN IMMEDIATE")
        try:
            yield db
            db.commit()
        except BaseException:
            db.rollback()
            raise


def install(path, files):
    pins = []
    for name in files:
        with name.open("rb") as source:
            pin = source.read(RECORD.size + 1)
        if len(pin) != RECORD.size or pin in pins:
            raise ValueError("Expected distinct 288-byte settlement pins")
        pins.append(pin)
    # Publish a closed database atomically. An interrupted installation
    # cannot expose a half-created schema or overwrite a prior settlement.
    with tempfile.TemporaryDirectory(dir=path.parent) as temp:
        staged = Path(temp) / "new.db"
        staged.touch(mode=0o600, exist_ok=False)
        with transaction(staged) as db:
            db.execute("CREATE TABLE installation (holder TEXT PRIMARY KEY, pin BLOB UNIQUE NOT NULL)")
            db.executemany("INSERT INTO installation VALUES (?, ?)", zip(HOLDERS, pins, strict=True))
            db.execute("CREATE TABLE journal (seq INTEGER PRIMARY KEY, payment BLOB UNIQUE NOT NULL)")
            db.execute("CREATE TABLE head (count INTEGER NOT NULL)")
            db.execute("INSERT INTO head VALUES (0)")
        os.link(staged, path)


def claim(db, directory, holder, proof):
    """Run inside one transaction. Only its caller may deliver the reply."""
    pins = dict(db.execute("SELECT holder, pin FROM installation"))
    entries = list(db.execute("SELECT seq, payment FROM journal ORDER BY seq"))
    if (pins.keys() != set(HOLDERS) or any(len(p) != RECORD.size for p in pins.values())
            or len(entries) > len(HOLDERS)
            or list(db.execute("SELECT count FROM head")) != [(len(entries),)]
            or any(seq != i or len(row) != RECORD.size
                   for i, (seq, row) in enumerate(entries, 1))):
        raise ValueError("Incomplete installation or payment history")
    payments = [row for _, row in entries]
    with tempfile.TemporaryDirectory(dir=directory) as temp:
        pin = Path(temp) / "settlement.pin"
        log = Path(temp) / "committed"
        pin.write_bytes(pins[holder])
        log.write_bytes(b"".join(payments))
        result = subprocess.run([VERIFY, "--fifo-exit-demo", holder, "--pin", pin,
                                 "--proof", proof, "--committed", log],
                                capture_output=True, timeout=30, check=True)
    decision = json.loads(result.stdout)
    fresh = decision["fresh"]
    row = RECORD.pack(*decision["instruction"])
    if type(fresh) is not bool or fresh == (row in payments):
        raise ValueError("Inconsistent receiver decision")
    if fresh:
        seq = len(entries) + 1
        db.execute("INSERT INTO journal VALUES (?, ?)", (seq, row))
        db.execute("UPDATE head SET count = ?", (seq,))
    else:
        seq = payments.index(row) + 1
    # The amount in the second word of each asset row is a UInt64.
    assets = struct.iter_unpack("<6Q", row)
    *_, output_asset, input_asset = assets
    return dict(status="committed" if fresh else "acknowledged", seq=seq,
                holder=holder, proceeds=output_asset[1], refund=input_asset[1])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("database", type=Path)
    commands = parser.add_subparsers(dest="action", required=True)
    init = commands.add_parser("install", help="retain both original settlement pins once")
    for holder in HOLDERS:
        init.add_argument(f"--{holder}-pin", type=Path, required=True)
    request = commands.add_parser("claim", help="commit or acknowledge a verified payment")
    request.add_argument("holder", choices=HOLDERS)
    request.add_argument("proof", type=Path)
    args = parser.parse_args()
    if args.action == "install":
        install(args.database, [args.alice_pin, args.bob_pin])
        return
    with transaction(args.database) as db:
        reply = claim(db, args.database.parent, args.holder, args.proof)
    print(json.dumps(reply))


if __name__ == "__main__":
    try:
        main()
    except (OSError, sqlite3.Error, ValueError, subprocess.SubprocessError,
            KeyError, TypeError, struct.error) as exc:
        print(f"FIFO receiver refused the request ({type(exc).__name__})", file=sys.stderr)
        sys.exit(1)
