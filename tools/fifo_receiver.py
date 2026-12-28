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
ROOT = struct.Struct("<4Q")
RECORD = struct.Struct("<36Q")  # Receipt.fields, six rows of six words


@contextmanager
def transaction(path, *, read_only=False):
    # Never initialize a missing journal on a retry. Hold the write lock from
    # the first read until after the decision and its payment have committed.
    mode = "ro" if read_only else "rw"
    with closing(sqlite3.connect(path.resolve().as_uri() + f"?mode={mode}", uri=True,
                                 isolation_level=None, timeout=30)) as db:
        if read_only:
            # Keep one committed view while the verifier checks the receipt.
            # No writer reservation, checkpoint adoption or journal append.
            db.execute("BEGIN")
        else:
            db.execute("PRAGMA synchronous=FULL")
            db.execute("BEGIN IMMEDIATE")
        try:
            yield db
            db.commit()
        except BaseException:
            db.rollback()
            raise


def read_pin(path):
    with path.open("rb") as source:
        pin = source.read(RECORD.size + 1)
    if len(pin) != RECORD.size:
        raise ValueError("Expected a 288-byte settlement pin")
    return pin


def install(path, files):
    pins = [read_pin(name) for name in files]
    if len(set(pins)) != len(pins):
        raise ValueError("Expected distinct settlement pins")
    root = checked_root(verify(path.parent, [], "--fifo-inspect-demo", "--through", "1"), 1)
    # Publish a closed database atomically. An interrupted installation
    # cannot expose a half-created schema or overwrite a prior settlement.
    with tempfile.TemporaryDirectory(dir=path.parent) as temp:
        staged = Path(temp) / "new.db"
        staged.touch(mode=0o600, exist_ok=False)
        with transaction(staged) as db:
            db.execute("CREATE TABLE installation (holder TEXT PRIMARY KEY, pin BLOB UNIQUE NOT NULL)")
            db.executemany("INSERT INTO installation VALUES (?, ?)", zip(HOLDERS, pins, strict=True))
            db.execute("CREATE TABLE journal (seq INTEGER PRIMARY KEY, payment BLOB UNIQUE NOT NULL)")
            db.execute("CREATE TABLE head (count INTEGER NOT NULL, height INTEGER NOT NULL, pool_root BLOB NOT NULL)")
            db.execute("INSERT INTO head VALUES (0, 1, ?)", (root,))
            db.execute("PRAGMA user_version = 1")
        os.link(staged, path)


def checkpoint(db):
    pins = dict(db.execute("SELECT holder, pin FROM installation"))
    entries = list(db.execute("SELECT seq, payment FROM journal ORDER BY seq"))
    # The original journal stored only the count, adding height at the
    # second batch. Never interpret a damaged current row as an old one.
    version = db.execute("PRAGMA user_version").fetchone()[0]
    head = list(db.execute("SELECT * FROM head"))
    if version == 0 and head in ([(len(entries),)], [(len(entries), 2)]):
        height, root = len(head[0]), None
    elif version == 1 and len(head) == 1 and len(head[0]) == 3:
        count, height, root = head[0]
        if (count != len(entries) or height not in (1, 2)
                or not isinstance(root, bytes) or len(root) != ROOT.size):
            raise ValueError("Invalid settlement checkpoint")
    else:
        raise ValueError("Invalid settlement schema or record count")
    expected = HOLDERS if height == 1 else (*HOLDERS, "carol")
    if (pins.keys() != set(expected) or any(len(p) != RECORD.size for p in pins.values())
            or len(entries) > len(expected)
            or any(seq != i or len(row) != RECORD.size
                   for i, (seq, row) in enumerate(entries, 1))):
        raise ValueError("Incomplete installation or payment history")
    return height, root, pins, [row for _, row in entries]


def verify(directory, payments, *mode, roots=None, proof=None):
    with tempfile.TemporaryDirectory(dir=directory) as temp:
        log = Path(temp) / "committed"
        log.write_bytes(b"".join(payments))
        command = [VERIFY, *mode, "--committed", log]
        if roots is not None:
            pin = Path(temp) / "settlement.pin"
            pin.write_bytes(roots)
            command.extend(["--with-checkpoint", "--pin", pin, "--proof", proof])
        result = subprocess.run(command, capture_output=True, timeout=30, check=True)
    return json.loads(result.stdout)


def checked_root(state, height, saved=None):
    root = ROOT.pack(*state["root"])
    if state["height"] != height or (saved is not None and saved != root):
        raise ValueError("Settlement differs from the installed note ledger")
    return root


def bind_root(db, height, saved, verified):
    # Only after the signed replay and the complete old payment prefix
    # agree. These schema changes roll back with an interrupted operation.
    if saved is None:
        if height == 1:
            db.execute("ALTER TABLE head ADD COLUMN height INTEGER NOT NULL DEFAULT 1")
        db.execute("ALTER TABLE head ADD COLUMN pool_root BLOB")
        db.execute("UPDATE head SET pool_root = ?", (verified,))
        db.execute("PRAGMA user_version = 1")


def inspect(db, directory):
    height, saved, _, payments = checkpoint(db)
    state = verify(directory, payments, "--fifo-inspect-demo", "--through", str(height))
    root = checked_root(state, height, saved)
    return dict(state, root=root.hex(), pinned=saved is not None, committed=len(payments))


def advance(db, directory, pin_file, proof):
    """Operator transition. Keep the paid prefix and both original pins."""
    height, saved, pins, payments = checkpoint(db)
    pin = read_pin(pin_file)
    if height != 1 or pin in pins.values():
        raise ValueError("Expected a new receipt at the first settlement")
    change = verify(directory, payments, "--fifo-advance-demo", roots=pin, proof=proof)
    old = checked_root(change["before"], height, saved)
    new = checked_root(change["after"], 2)
    if change["height"] != 2 or old == new:
        raise ValueError("Expected the replacement note at the second settlement")
    bind_root(db, height, saved, old)
    db.execute("UPDATE head SET height = 2, pool_root = ?", (new,))
    db.execute("INSERT INTO installation VALUES ('carol', ?)", (pin,))
    return dict(status="advanced", height=2, committed=len(payments))


def claim(db, directory, holder, proof, *, read_only=False):
    """Check the same receipt in either mode. Only a writer can adopt or append."""
    height, saved, pins, payments = checkpoint(db)
    decision = verify(directory, payments, "--fifo-exit-demo", holder, "--through", str(height),
                      roots=pins[holder], proof=proof)
    root = checked_root(decision["checkpoint"], height, saved)
    fresh = decision["fresh"]
    row = RECORD.pack(*decision["instruction"])
    if type(fresh) is not bool or fresh == (row in payments):
        raise ValueError("Inconsistent receiver decision")
    append = bytes(decision["append"])
    if append != (row if fresh else b""):
        raise ValueError("Journal append differs from the verified payment")
    if read_only and fresh:
        return dict(status="unclaimed", holder=holder, seq=None)
    if not read_only:
        bind_root(db, height, saved, root)
    if fresh:
        seq = len(payments) + 1
        db.execute("INSERT INTO journal VALUES (?, ?)", (seq, append))
        db.execute("UPDATE head SET count = ?", (seq,))
        status = "committed"
    else:
        seq = payments.index(row) + 1
        status = "recorded" if read_only else "acknowledged"
    # The amount in the second word of each asset row is a UInt64.
    assets = struct.iter_unpack("<6Q", row)
    *_, output_asset, input_asset = assets
    return dict(status=status, seq=seq,
                holder=holder, proceeds=output_asset[1], refund=input_asset[1])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("database", type=Path)
    commands = parser.add_subparsers(dest="action", required=True)
    init = commands.add_parser("install", help="retain both original settlement pins once")
    for holder in HOLDERS:
        init.add_argument(f"--{holder}-pin", type=Path, required=True)
    commands.add_parser("inspect", help="replay the note ledger and verify the payment history")
    extend = commands.add_parser("advance", help="install the second signed settlement")
    extend.add_argument("--carol-pin", type=Path, required=True)
    extend.add_argument("--proof", type=Path, required=True)
    for name, description in (("claim", "commit or acknowledge a verified payment"),
                              ("status", "check one receipt without recording a payment")):
        request = commands.add_parser(name, help=description)
        request.add_argument("holder", choices=(*HOLDERS, "carol"))
        request.add_argument("proof", type=Path)
    args = parser.parse_args()
    if args.action == "install":
        install(args.database, [args.alice_pin, args.bob_pin])
        return
    read_only = args.action == "status"
    with transaction(args.database, read_only=read_only) as db:
        if args.action == "inspect":
            reply = inspect(db, args.database.parent)
        elif args.action == "advance":
            reply = advance(db, args.database.parent, args.carol_pin, args.proof)
        else:
            reply = claim(db, args.database.parent, args.holder, args.proof, read_only=read_only)
    print(json.dumps(reply))


if __name__ == "__main__":
    try:
        main()
    except (OSError, sqlite3.Error, ValueError, subprocess.SubprocessError,
            KeyError, TypeError, struct.error) as exc:
        print(f"FIFO receiver refused the request ({type(exc).__name__})", file=sys.stderr)
        sys.exit(1)
