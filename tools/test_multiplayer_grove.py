#!/usr/bin/env python3
"""Exercise the authenticated Grove HTTP protocol against independent journals."""
from __future__ import annotations

import hashlib
import json
import shutil
import sqlite3
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
from http.client import HTTPConnection
from http.server import ThreadingHTTPServer
from itertools import permutations
from pathlib import Path
from threading import Thread

if __package__:
    from . import multiplayer_grove as wire
    from .multiplayer_grove import Grove, GroveError
    from .serve_auroradoc import AuroradocHandler
else:
    import multiplayer_grove as wire
    from multiplayer_grove import Grove, GroveError
    from serve_auroradoc import AuroradocHandler


class QuietHandler(AuroradocHandler):
    def log_message(self, *args):
        pass


def hash_json(*args):
    raw = json.dumps(args, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha384(raw).hexdigest()


def envelope(actor, state, op, **fields):
    clock = state["clock"].copy()
    clock[actor] += 1
    return dict(op=op, clock=clock, basis=state["basis"], **fields)


class Workspaces(unittest.TestCase):
    """Copies of one fresh workspace. Making keys is the slow part of opening one,
    and these keys sign nothing that matters, so the copies may share them."""

    @classmethod
    def setUpClass(cls):
        d = tempfile.TemporaryDirectory()
        cls.addClassCleanup(d.cleanup)
        cls.template = Path(d.name) / "template"
        Grove(cls.template)

    def workspace(self, path):
        if not path.exists():
            shutil.copytree(self.template, path)
        return Grove(path, now=lambda: self.now)


class Multiplayer(Workspaces):
    def setUp(self):
        d = tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.directory = Path(d.name)
        self.now = 100
        self.server = ThreadingHTTPServer(("127.0.0.1", 0), QuietHandler)
        self.addCleanup(self.server.server_close)
        self.open("initial")
        t = Thread(target=self.server.serve_forever, args=(0.01,))
        t.start()
        self.addCleanup(t.join)
        self.addCleanup(self.server.shutdown)

    def open(self, subdir):
        path = self.directory / subdir
        self.server.grove = self.workspace(path)
        self.tokens = json.loads((path / "keys.json").read_text())

    def call(self, actor, route="state", payload=None, status=200):
        client = HTTPConnection(*self.server.server_address, timeout=5)
        try:
            headers = {"Authorization": "Bearer " + self.tokens.get(actor, "unknown")}
            client.request("GET" if payload is None else "POST", "/__auroradoc/grove/" + route,
                           None if payload is None else json.dumps(payload), headers)
            response = client.getresponse()
            result = json.loads(response.read())
            self.assertEqual(response.status, status, result)
            return result
        finally:
            client.close()

    def run_orders(self, first):
        """The 30 deliveries whose first editor is `first`, on a server of their own."""
        states = []
        for order in permutations("ABCD"):
            if order[0] != first:
                continue
            for pos in range(5):
                self.open(f"{''.join(order)}{pos}")
                # All authors saw D's first grade. The owner revokes it
                # concurrently with D's second grade and its tombstone.
                grade = envelope("D", self.call("D"), "color", rgb=[100, 200, 300])
                self.call("D", "edit", grade)
                offline = {a: self.call(a) for a in self.tokens if a != "seal"}
                requests = {
                    "A": envelope("A", offline["A"], "trim", frames=[50, 200]),
                    "B": envelope("B", offline["B"], "move", track="credits", frames=[30, 70]),
                    "C": envelope("C", offline["C"], "license", principal=750, expiryEra=120),
                    "D": envelope("D", offline["D"], "color", rgb=[15, 25, 35]),
                    "owner": envelope("owner", offline["owner"], "revoke", target="D"),
                }
                for who in (*order[:pos], "owner", *order[pos:]):
                    req = requests[who]
                    if who == "D":
                        forged = dict(req, clock=dict(req["clock"], owner=1))
                        self.assertEqual(self.call("D", "edit", forged, 409)["error"], "forged clock")
                    self.call(who, "revoke" if who == "owner" else "edit", req)
                self.assertEqual(self.call("D", "edit", requests["D"])["status"], "privateDraft")
                private = self.call("D")
                self.assertFalse(private["publish"])
                self.assertNotIn("tree", private)
                self.assertEqual(private["privateDrafts"][0]["add"]["rgb"], [15, 25, 35])
                live = self.call("owner")
                states.append(((order, pos), {k: v for k, v in live.items() if k != "basis"}))
        return states

    def test_all_24_orders_and_every_revoke_position(self):
        def independent(first):
            case = Multiplayer()
            try:
                case.setUp()
                return case.run_orders(first)
            finally:
                case.doCleanups()

        with ThreadPoolExecutor(4) as pool:
            states = [s for group in pool.map(independent, "ABCD") for s in group]
        runs, reference = len(states), states[0][1]
        for where, canonical in states:
            self.assertEqual(canonical, reference, where)
        self.assertEqual(runs, 120)
        scene = reference["tree"]["media"]
        self.assertEqual({e["uid"] for e in scene["edges"] if "rgb" in e}, {"D:1"})
        self.assertNotIn("D:1", scene["tombstones"])
        self.assertEqual(scene["playback"]["clips"][0]["samples"], [100000, 400000])
        self.assertEqual(scene["playback"]["clips"][0]["ripple"], -90)
        self.assertEqual(scene["playback"]["captionGhosts"][0]["track"], "credits")
        self.assertEqual(scene["playback"]["attachmentHoles"][0]["expected"], "SourceInterval")
        self.assertEqual(scene["grove"]["holes"], [dict(parent="clip", position=1, expected="Caption")])
        self.assertEqual(reference["tree"]["rights"]["C:1"]["manifest"]["exitCapsule"]["principal"], 750)

    def test_concurrent_conflicts_commute(self):
        states = []
        for order in ("AB", "BA"):
            self.open(order)
            requests = {
                "A": envelope("A", self.call("A"), "insert", parent="clip", position=1, child="timeline"),
                "B": envelope("B", self.call("B"), "insert", parent="credits", position=0, child="caption"),
            }
            for actor in order:
                self.call(actor, "edit", requests[actor])
            states.append(self.call("owner")["tree"]["media"])
        self.assertEqual(*states)
        forest = states[0]["grove"]
        self.assertEqual(forest["localConflicts"][0]["alternatives"], ["0:5", "A:1"])
        self.assertEqual(forest["relocationRefs"], ["0:5", "B:1"])
        self.assertEqual(forest["unicycleCuts"], {"clip": "0:1"})
        self.assertTrue(next(m for m in forest["markings"] if m["uid"] == "A:1")["wrongSort"])

    def test_forest_and_typed_repair(self):
        def change(op, **kw):
            return self.call("A", "edit", envelope("A", self.call("A"), op, **kw))["id"]

        def forest():
            return self.call("A")["tree"]["media"]["grove"]

        # Parallel edges from one parent are local, never relocation.
        parallel = change("insert", parent="clip", position=1, child="caption")
        self.assertFalse(forest()["relocationRefs"])
        self.assertEqual(forest()["localConflicts"][0]["alternatives"], ["0:5", parallel])
        third = change("insert", parent="credits", position=0, child="caption")
        self.assertEqual(forest()["relocationRefs"], ["0:5", parallel, third])
        wrong = change("insert", parent="clip", position=1, child="timeline")
        marks = forest()["markings"]
        self.assertTrue(next(m for m in marks if m["uid"] == wrong)["wrongSort"])
        # timeline -> clip -> timeline. The minimum entering edge is 0:1.
        self.assertEqual(forest()["unicycleCuts"], {"clip": "0:1"})
        extra = change("insert", parent="credits", position=10**9, child="clip")
        self.assertTrue(forest()["nodes"]["credits"]["wrongArity"])
        self.assertFalse(forest()["unicycleCuts"])
        for uid in (extra, wrong, third, parallel):
            change("remove", edge=uid)
        self.assertFalse(forest()["localConflicts"])
        self.assertFalse(forest()["unicycleCuts"])
        self.assertFalse(forest()["relocationRefs"])

    def test_authority_and_blinded_merkle_siblings(self):
        self.call("unknown", status=403)
        self.call("D", "revoke", envelope("D", self.call("D"), "revoke", target="A"), 403)
        a = self.call("A")
        req = envelope("A", a, "trim", frames=[3, 4])
        self.call("B", "edit", req, 400)
        foreign = envelope("B", a, "move", track="clip", frames=[0, 15])
        self.call("B", "edit", foreign, 409)
        self.call("A", "edit", dict(req, actor="D"), 403)
        self.call("A", "edit", dict(req, frames=[True, 11]), 400)
        self.call("A", "edit", req)
        self.call("A", "edit", dict(req, frames=[1, 2]), 409)
        self.propose()
        self.call("A", "fork_frustum", {"visible": ["rights"]}, 403)
        view = self.call("A", "fork_frustum", {"visible": ["media"]})
        dark = view["tree"]["rights"]
        self.assertEqual(list(dark), ["blindSibling"])
        self.assertEqual(len(bytes.fromhex(dark["blindSibling"])), 48)
        full = self.call("owner")
        self.assertEqual(dark["blindSibling"], hash_json("rights", full["tree"]["rights"]))
        root = hash_json("branch", hash_json("media", view["tree"]["media"]), dark["blindSibling"])
        self.assertEqual(root, full["root"])
        self.assertEqual(view["root"], root)
        self.assertNotIn("principal", json.dumps(view))

    def propose(self):
        self.call("C", "edit", envelope("C", self.call("C"), "license", principal=750, expiryEra=120))
        return self.call("owner")["tree"]["rights"]["C:1"]

    def remove_shards(self, retained):
        # Simulate loss on disk. No full preview may hide in the log.
        with closing(sqlite3.connect(self.server.grove.path)) as db, db:
            data = json.loads(db.execute("SELECT payload FROM checkpoint").fetchone()[0])
            self.assertNotIn("preview", data["events"]["C:1"])
            chunks = data["cuts"]["C:1"]["chunks"]
            for i in range(3):
                if i not in retained:
                    chunks[i] = None
            db.execute("UPDATE checkpoint SET payload=?", (json.dumps(data),))

    def test_offline_pay_after_restart_with_each_provider_missing(self):
        for i, pair in enumerate(([1, 0], [2, 0], [2, 1])):
            self.open(str(i))
            preview = self.call("owner")["tree"]["media"]
            cut = self.propose()
            self.call("A", "edit", envelope("A", self.call("A"), "trim", frames=[100, 150]))
            self.remove_shards(pair)
            self.open(str(i))
            pay = dict(cut="C:1", root=cut["root"], action="pay", providers=pair)
            self.call("C", "settle_cut", pay, 403)
            self.call("owner", "settle_cut", dict(pay, root="stale"), 409)
            self.call("owner", "settle_cut", dict(pay, providers=[0, 0]), 409)
            self.call("owner", "settle_cut", dict(pay, providers=[0, 1, 2]), 409)
            with ThreadPoolExecutor(2) as pool:
                a, b = pool.map(lambda _: self.call("owner", "settle_cut", pay), range(2))
            self.assertEqual(a, b)
            self.assertEqual((a["paid"], a["refunded"]), (750, 0))
            self.assertEqual(a["previewRevision"], hash_json("media", preview))
            self.open(str(i))
            tree = self.call("owner")["tree"]
            self.assertNotEqual(tree["media"], preview)
            self.assertEqual(tree["rights"]["C:1"]["approved"], preview)
            self.assertEqual(tree["rights"]["C:1"]["receipt"], a)
            self.assertEqual(tree["rights"]["balances"], {"C": 10**9 - 750, "studio": 750})
            self.assertEqual(tree["rights"]["C:1"]["escrow"], 0)
            self.now = 121
            self.call("owner", "settle_cut", dict(pay, action="refund"), 409)
            self.now = 100

    def test_revoked_preview_cannot_be_paid(self):
        # A second removal masks the first removal's loss in the rendered
        # graph, so checking just playback or the set of dead edges fails.
        for scenario in ("grade", "removal", "redundantRemoval"):
            self.open(scenario)
            self.now = 100
            actor = "D" if scenario == "grade" else "A"
            revoke = envelope("owner", self.call("owner"), "revoke", target=actor)
            second = envelope("B", self.call("B"), "remove", edge="0:5")
            if actor == "D":
                edit = envelope(actor, self.call(actor), "color", rgb=[8, 12, 9])
            else:
                edit = envelope(actor, self.call(actor), "remove", edge="0:5")
            self.call(actor, "edit", edit)
            if scenario == "redundantRemoval":
                self.call("B", "edit", second)
            before = self.call("C")
            cut = self.propose()
            self.assertEqual(cut["manifest"]["exitCapsule"]["frontier"], before["clock"])
            self.call("owner", "revoke", revoke)
            self.open(scenario)
            tree = self.call("owner")["tree"]
            self.assertNotIn(actor + ":1", tree["media"]["provenance"])
            if scenario == "redundantRemoval":
                for field in ("tombstones", "edges", "playback"):
                    self.assertEqual(tree["media"][field], before["tree"]["media"][field])
            self.assertEqual(tree["rights"]["C:1"]["status"], "unavailable")
            pay = dict(cut="C:1", root=cut["root"], action="pay", providers=[1, 2])
            self.assertEqual(self.call("owner", "settle_cut", pay, 409)["error"], "preview grant revoked")
            self.assertEqual(tree, self.call("owner")["tree"])
            self.now = 120
            self.assertEqual(self.call("owner", "settle_cut", dict(pay, action="refund"))["refunded"], 750)

    def test_finalized_receipt_survives_later_revocation(self):
        revoke = envelope("owner", self.call("owner"), "revoke", target="D")
        self.call("D", "edit", envelope("D", self.call("D"), "color", rgb=[8, 12, 9]))
        cut = self.propose()
        pay = dict(cut="C:1", root=cut["root"], action="pay", providers=[1, 2])
        receipt = self.call("owner", "settle_cut", pay)
        self.call("owner", "revoke", revoke)
        self.open("initial")
        self.assertEqual(receipt, self.call("owner", "settle_cut", pay))
        tree = self.call("owner")["tree"]
        self.assertEqual(tree["rights"]["C:1"]["status"], "finalized")
        self.assertNotIn("D:1", tree["media"]["provenance"])
        self.assertIn("D:1", tree["rights"]["C:1"]["approved"]["provenance"])

    def test_restore_authenticates_history(self):
        self.propose()
        with closing(sqlite3.connect(self.server.grove.path)) as db, db:
            data = json.loads(db.execute("SELECT payload FROM checkpoint").fetchone()[0])
            data["balances"]["studio"] += 1
            db.execute("UPDATE checkpoint SET payload=?", (json.dumps(data),))
        self.call("owner", status=409)
        with self.assertRaisesRegex(GroveError, "unauthenticated checkpoint"):
            self.open("initial")

    def test_cold_refund_without_proposer_or_providers(self):
        cut = self.propose()
        refund = dict(cut="C:1", root=cut["root"], action="refund")
        self.call("owner", "settle_cut", refund, 409)
        self.remove_shards([])
        self.now = 120
        self.open("initial")
        self.call("owner", "settle_cut", dict(refund, action="pay", providers=[0, 1]), 409)
        result = self.call("owner", "settle_cut", refund)
        self.assertEqual((result["paid"], result["refunded"], result["refundTo"]), (0, 750, "C"))
        self.open("initial")
        self.assertEqual(result, self.call("owner", "settle_cut", refund))
        self.assertEqual(self.call("owner")["tree"]["rights"]["balances"], {"C": 10**9, "studio": 0})


class Authority(Workspaces):
    """Blocks a role signs with its own key, without asking the server first."""

    def setUp(self):
        d = tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.now = 100
        self.grove = self.workspace(Path(d.name) / "w")
        with closing(sqlite3.connect(self.grove.path)) as db:
            self.data = self.grove.restore(db)
        self.key = {a: s["public"] for a, s in self.grove.signers.items()}
        self.grants = self.data["grants"]

    def sign(self, actor, *blocks):
        return range(*wire.append_signed(self.data, self.grove.signers, actor, list(blocks)))

    def decide(self):
        """The admitted journal indices and the live edge identifiers."""
        rows = [r.split() for r in wire.ask_grove("\n".join(wire.render(self.data["blocks"])) + "\n").splitlines()]
        return ({int(r[1]) for r in rows if r[0] == "A" and r[2] == "1"},
                {int(r[1]) for r in rows if r[0] == "L"})

    def color(self, actor, uid, under, preds=()):
        e = wire.edge(uid, "clip", 2, "neutral")
        return wire.insert_block(self.key[actor], under, e, preds)

    def test_opening_is_admitted(self):
        admitted, live = self.decide()
        self.assertEqual(admitted, set(range(len(self.data["blocks"]))))
        self.assertEqual(live, {wire.uid_number(e["uid"]) for e in wire.INITIAL})

    def test_revoked_holder_names_another_holders_grant(self):
        a_insert = self.grants["A"]["insert"]
        before, = self.sign("D", self.color("D", "D:1", self.grants["D"]["insert"]))
        revoked = self.sign("owner", *(wire.revoke_block(self.key["owner"], g, [before])
                                       for g in self.grants["D"].values()))
        settled, live = self.decide()
        self.assertLessEqual({before, *revoked}, settled)
        self.assertIn(wire.uid_number("D:1"), live)
        attempts = self.sign(
            "D",
            self.color("D", "D:2", self.grants["D"]["insert"]),
            self.color("D", "D:3", self.grants["D"]["insert"], [before]),
            self.color("D", "A:4", a_insert),
            self.color("D", "D:5", a_insert),
            self.color("D", "D:6", 0),
            wire.remove_block(self.key["D"], self.grants["A"]["remove"], "0:1"),
            wire.remove_block(self.key["D"], self.grants["D"]["remove"], "0:1", [before]),
        )
        self.assertEqual(self.decide(), (settled, live))
        self.assertEqual(len(attempts), 7)
        # The grant itself is good: its holder can use it for the same edge.
        mine, = self.sign("A", self.color("A", "A:4", a_insert))
        self.assertEqual(self.decide(), (settled | {mine}, live | {wire.uid_number("A:4")}))

    def test_revoked_holder_issues_itself_a_grant(self):
        rights = wire.INSERT | wire.REMOVE | wire.ISSUE
        own, = self.sign("owner", wire.grant_block(self.key["owner"], 0, self.key["D"], wire.ANYWHERE, rights))

        def self_issue(parent, uid, preds=()):
            grant, = self.sign("D", wire.grant_block(self.key["D"], parent, self.key["D"],
                                                     wire.ANYWHERE, wire.INSERT, preds))
            edit, = self.sign("D", self.color("D", uid, grant))
            return {grant, edit}

        early = self_issue(own, "D:1")
        self.assertLessEqual(early, self.decide()[0])
        settled, live = self.decide()
        # The owner cuts off every grant it issued to D and had not seen D's
        # self-issued one, so that one falls with its parent.
        revoked = self.sign("owner", *(wire.revoke_block(self.key["owner"], g)
                                       for g in (own, *self.grants["D"].values())))
        settled = settled - early | set(revoked)
        live = live - {wire.uid_number("D:1")}
        self.assertEqual(self.decide(), (settled, live))
        for uid, parent in (("D:2", own), ("D:3", self.grants["D"]["insert"]),
                            ("D:4", self.grants["A"]["insert"]), ("D:5", 0)):
            self_issue(parent, uid, [revoked[0]])
            self.assertEqual(self.decide(), (settled, live), uid)

    def test_revocation_by_a_non_authority_has_no_effect(self):
        grant = self.grants["A"]["insert"]
        edit, = self.sign("A", self.color("A", "A:1", grant))
        settled, live = self.decide()
        self.assertIn(edit, settled)
        for actor in ("A", "B", "D"):
            self.sign(actor, wire.revoke_block(self.key[actor], grant))
            self.assertEqual(self.decide(), (settled, live), actor)
        revocation, = self.sign("owner", wire.revoke_block(self.key["owner"], grant))
        self.assertEqual(self.decide(), (settled - {edit} | {revocation}, live - {wire.uid_number("A:1")}))

    def test_grant_confines_its_holder(self):
        settled, live = self.decide()
        # Reusing the identifier of an edge would block it, so an editor may not
        # insert in a namespace that is not its own.
        self.sign("A", self.color("A", "0:1", self.grants["A"]["insert"]),
                  self.color("A", "B:1", self.grants["A"]["insert"]),
                  self.color("A", "A:1", self.grants["A"]["remove"]),
                  wire.remove_block(self.key["A"], self.grants["A"]["insert"], "A:1"),
                  wire.grant_block(self.key["A"], self.grants["A"]["insert"], self.key["B"],
                                   wire.ANYWHERE, wire.INSERT))
        self.assertEqual(self.decide(), (settled, live))

    def test_tampered_signature(self):
        settled, live = self.decide()
        edit, = self.sign("A", self.color("A", "A:1", self.grants["A"]["insert"]))
        good = dict(self.data["blocks"][edit])
        self.assertEqual(self.decide(), (settled | {edit}, live | {wire.uid_number("A:1")}))

        def rejected(**change):
            self.data["blocks"][edit] = {**good, **change}
            self.assertEqual(self.decide(), (settled, live), change.keys())

        sig = good["sig"]
        for at in (0, 8, 80, len(sig) - 1):
            rejected(sig=sig[:at] + format(int(sig[at], 16) ^ 1, "x") + sig[at + 1:])
        rejected(sig="-")
        rejected(sig=sig[:-2])
        rejected(sig=self.data["blocks"][0]["sig"])
        # The same signature under another key, grant, edge or history.
        rejected(author=self.key["B"], under=self.grants["B"]["insert"])
        rejected(body=[0, wire.uid_number("A:2"), *good["body"][2:]])
        rejected(preds=[1])
        self.data["blocks"][edit] = good
        self.assertIn(edit, self.decide()[0])
        # Without its signed genesis block the scene has no owner.
        root = self.data["blocks"][0]
        self.data["blocks"][0] = {**root, "sig": sig}
        self.assertEqual(self.decide(), (set(), set()))


if __name__ == "__main__":
    unittest.main(verbosity=2)
