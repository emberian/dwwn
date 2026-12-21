"""A single documentary workspace for the auroradoc server.

Start with --grove-dir outside the source tree. Give each participant only their
own token from keys.json. Use a trusted link (e.g. loopback or a TLS proxy).
GET state with Authorization: Bearer <token>. Save clock and basis together.
POST edit or revoke with that basis, a clock incremented only at the caller,
and the operation fields. The same envelope can travel offline and be retried.
See test_multiplayer_grove.py for complete wire examples.

Which edits survive a revocation, which edges are live and where the
decomposition places each vertex are decided by the Lean executable
`aurora-grove` (build it with `lake build aurora-grove`, or point the
environment variable AURORA_GROVE at the binary). This file only sequences
requests, keeps the journal and renders the answers.

The local journal simulates licensing in integer credits. Provider indices model
availability of three stored shards, and server Unix seconds are the era clock.
Authenticated checkpoints cover the journal, escrow and terminal playback.
Shard bytes can disappear independently and are checked against the signed
manifest on retrieval. Keys and rollback protection are local trust assumptions.
No external payments or storage services are contacted.
"""
from __future__ import annotations

import hashlib
import hmac
import json
import os
import secrets
import sqlite3
import subprocess
import time
from collections import defaultdict
from contextlib import closing
from functools import lru_cache
from pathlib import Path
from threading import Lock

ACTORS = ("A", "B", "C", "D", "owner")
SCHEMA = {
    "timeline": ("Film", ["Clip", "Track", "Clip"]),
    "clip": ("Clip", ["Source", "Caption", "Grade"]),
    "credits": ("Track", ["Caption"]),
    "outro": ("Clip", []),
    "caption": ("Caption", []),
    "rushes": ("Source", []),
    "neutral": ("Grade", []),
}


def edge(uid, parent, position, child, **payload):
    return dict(uid=uid, parent=parent, position=position, child=child, **payload)


INITIAL = [
    edge("0:1", "timeline", 0, "clip"), edge("0:2", "timeline", 1, "credits"),
    edge("0:3", "timeline", 2, "outro"), edge("0:4", "clip", 0, "rushes", frames=[0, 240]),
    edge("0:5", "clip", 1, "caption", frames=[75, 90], source="clip"),
    edge("0:6", "clip", 2, "neutral", rgb=[256, 256, 256]),
]


def encode(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()


def digest(*parts):
    return hashlib.sha384(encode(parts)).hexdigest()


def require(condition, message="malformed request", status=400):
    if not condition:
        raise GroveError(status, message)


class GroveError(Exception):
    def __init__(self, status, message):
        super().__init__(message)
        self.status = status


def grove_binary():
    path = os.environ.get("AURORA_GROVE") or str(
        Path(__file__).resolve().parent.parent / ".lake" / "build" / "bin" / "aurora-grove")
    require(os.access(path, os.X_OK), "aurora-grove is not built: run `lake build aurora-grove`", 503)
    return path


@lru_cache(maxsize=4096)
def ask_grove(request):
    done = subprocess.run([grove_binary()], input=request.encode(), capture_output=True, timeout=60)
    require(done.returncode == 0 and not done.stdout.startswith(b"X"), "aurora-grove refused the journal", 500)
    return done.stdout.decode()


def grove_state(events, frontier=None):
    """Admission, live edges and placements for a journal, as decided in Lean.

    Each initial edge and each edit becomes one block per inserted or removed
    edge. A block points at every block of every event in its causal history,
    so a revocation observes exactly the events its author had seen. A grant
    is the index of the editing actor, and the owner revokes by that index.
    Edge identifiers are ranked in string order, which keeps "least UID" the
    same on both sides. With a frontier, later edits are left out and every
    revocation is still applied.
    """
    events = [e for e in events if e["op"] != "license" and (
        e["op"] == "revoke" or frontier is None or e["clock"][e["actor"]] <= frontier[e["actor"]])]
    uids = {e["uid"] for e in INITIAL} | {e["id"] for e in events}
    uids.update(u for e in events for u in e.get("remove", []))
    uid_rank = {u: i for i, u in enumerate(sorted(uids))}
    uid_name = sorted(uids)
    vertex = {v: i for i, v in enumerate(SCHEMA)}
    vertex_name = list(SCHEMA)
    genesis = len(ACTORS)
    lines, first_block, blocks_of, clock_of = [], {}, {}, {}

    def insert(author, grant, e, preds):
        lines.append(" ".join(map(str, ("E", author, grant, 0, uid_rank[e["uid"]], vertex[e["parent"]],
                                        e["position"], vertex[e["child"]], *preds))))

    for e in INITIAL:
        insert(ACTORS.index("owner"), genesis, e, ())
    for evt in events:
        author = ACTORS.index(evt["actor"])
        # The server only accepts an event whose causal history it already holds.
        preds = [k for other, blocks in blocks_of.items()
                 if before(clock_of[other], evt["clock"]) for k in blocks]
        start = len(lines)
        if evt["op"] == "revoke":
            lines.append(" ".join(map(str, ("R", author, ACTORS.index(evt["target"]), *preds))))
        else:
            if "add" in evt:
                insert(author, author, evt["add"], preds)
            for u in evt.get("remove", []):
                lines.append(" ".join(map(str, ("E", author, author, 1, uid_rank[u], 0, 0, 0, *preds))))
        require(len(lines) > start, "empty edit", 500)
        first_block[start] = evt["id"]
        blocks_of[evt["id"]] = range(start, len(lines))
        clock_of[evt["id"]] = evt["clock"]

    admitted, live, placements = set(), set(), {}
    for line in ask_grove("\n".join(lines) + "\n").splitlines():
        tag, *fields = line.split()
        if tag == "A" and fields[1] == "1" and int(fields[0]) in first_block:
            admitted.add(first_block[int(fields[0])])
        elif tag == "L":
            live.add(uid_name[int(fields[0])])
        elif tag == "P":
            cut = uid_name[int(fields[2])] if fields[1] == "unicycle" else None
            placements[vertex_name[int(fields[0])]] = (fields[1], cut)
    return dict(admitted=admitted, live=live, placements=placements)


def decompose(edges, placements):
    """Normalized marked forest, with shared nodes stored once by UID.

    The placement of each vertex comes from `GroveIndex.placement` in
    Blender/Decomposition.lean: a vertex with divergent parents is shared, and
    each remaining cycle is cut at its least edge. Parallel arcs across that
    cut still get individual references. A vertex without a placement has no
    live edge and is a root.
    """
    slots = defaultdict(list)
    for e in edges:
        slots[e["parent"], e["position"]].append(e)
    shared = {v for v, (kind, _) in placements.items() if kind == "shared"}
    cuts = {v: cut for v, (kind, cut) in placements.items() if kind == "unicycle"}
    inline = {v for v, (kind, _) in placements.items() if kind == "ordinary"}

    holes, conflicts, refs, marks, nodes = [], [], [], [], {}
    for v, (kind, inputs) in SCHEMA.items():
        positions = sorted(set(range(len(inputs))) | {p for u, p in slots if u == v})
        nodes[v] = dict(synth=kind, wrongArity=len(positions) != len(inputs), slots=[])
        for p in positions:
            expected = inputs[p] if p < len(inputs) else None
            location = dict(parent=v, position=p, expected=expected)
            branches = slots[v, p]
            if not branches:
                holes.append(location)
            if len(branches) > 1:
                conflicts.append(dict(**location, alternatives=[e["uid"] for e in branches]))
            nodes[v]["slots"].append([e["uid"] for e in branches])
            for e in branches:
                u = e["child"]
                tag = "relocationRef" if u in shared else "unicycleRef" if u in cuts else "via"
                if u in shared:
                    refs.append(e["uid"])
                actual = SCHEMA[u][0] if tag == "via" else None
                marks.append(dict(**location, uid=e["uid"], child=u, tag=tag, synth=actual,
                                  wrongSort=expected is not None and actual not in (None, expected)))
    roots = sorted(SCHEMA.keys() - inline)
    return dict(roots=roots, nodes=nodes, holes=holes, localConflicts=conflicts,
                relocationRefs=refs, unicycleCuts=cuts, markings=marks)


def playback(edges):
    """24 fps, 48 kHz PCM, up to 12 frames of overlap with a 96-frame outro."""
    spans = [e for e in edges if e["child"] == "rushes" and "frames" in e]
    captions = [e for e in edges if e["child"] == "caption" and "frames" in e]
    clips, ghosts, holes = [], [], []
    for e in spans:
        start, end = e["frames"]
        overlap = min(12, end - start)
        clips.append(dict(uid=e["uid"], source="clip", playable=[start, end],
                          samples=[start * 2000, end * 2000], overlap=overlap,
                          outroStart=end - start - overlap, ripple=end - start - overlap - 228))
    for c in captions:
        lo, hi = c["frames"]
        for s in spans or [None]:
            start, end = s["frames"] if s else (0, 0)
            valid = start <= lo < hi <= end
            placement = dict(uid=c["uid"], source=c["source"], frames=[lo, hi],
                             track=c["parent"], span=s and s["uid"],
                             attached=[lo - start, hi - start] if valid else None)
            ghosts.append(placement)
            if not valid:
                holes.append(dict(**placement, expected="SourceInterval"))
    return dict(clips=clips, captionGhosts=ghosts, attachmentHoles=holes)


def before(left, right):
    return left != right and all(left[k] <= right[k] for k in ACTORS)


def media(events, frontier=None):
    # At settlement replay the original media frontier, but apply *all*
    # revocations known now. Include deletion provenance even when another
    # remover independently tombstoned the same edge.
    state = grove_state(events, frontier)
    provenance = {}
    added = {e["uid"]: e for e in INITIAL}
    removed = set()
    for evt in events:
        if evt["id"] not in state["admitted"] or evt["op"] == "revoke":
            continue
        # Canonical operation identity excludes transport credentials.
        provenance[evt["id"]] = digest("patch", evt["clock"], evt.get("add"), evt.get("remove"))
        if "add" in evt:
            added[evt["id"]] = dict(**evt["add"], grant=["owner", evt["actor"]])
        removed.update(evt.get("remove", []))
    live = [added[k] for k in sorted(state["live"])]
    return dict(edges=live, tombstones=sorted(removed), provenance=provenance,
                grove=decompose(live, state["placements"]), playback=playback(live))


def current_preview(store, events):
    capsule = store["manifest"]["exitCapsule"]
    replay = media(events, capsule["frontier"])
    return digest("media", replay) == capsule["previewRevision"]


def make_patch(actor, uid, req, observed):
    op = req["op"]
    grants = {"A": ("trim", "insert", "remove"), "B": ("move", "insert", "remove"),
              "D": ("color",), "C": ("license",), "owner": ("revoke", "color")}
    require(op in grants[actor], "missing grant", 403)
    if op == "revoke":
        require(req["target"] in ("A", "B", "D"))
        return dict(target=req["target"])
    if op == "license":
        require(type(req["principal"]) is int and 0 < req["principal"] <= 10**9)
        require(type(req["expiryEra"]) is int and 0 < req["expiryEra"] < 2**63)
        return dict(principal=req["principal"], expiryEra=req["expiryEra"],
                    preview=observed)
    edges = observed["edges"]
    if op == "insert":
        parent, pos, child = req["parent"], req["position"], req["child"]
        require(parent in SCHEMA and child in SCHEMA and type(pos) is int and 0 <= pos < 2**32)
        return dict(add=edge(uid, parent, pos, child))
    if op == "remove":
        require(any(e["uid"] == req["edge"] for e in edges), "unobserved edge", 409)
        return dict(remove=[req["edge"]])
    if op == "color":
        rgb = req["rgb"]
        require(isinstance(rgb, list) and len(rgb) == 3 and
                all(type(n) is int and 0 <= n <= 512 for n in rgb))
        new = edge(uid, "clip", 2, "neutral", rgb=rgb)
    else:
        frames = req["frames"]
        require(isinstance(frames, list) and len(frames) == 2 and
                all(type(n) is int for n in frames) and 0 <= frames[0] < frames[1] <= 240)
        if op == "trim":
            new = edge(uid, "clip", 0, "rushes", frames=frames)
        else:
            track = req["track"]
            require(track in ("clip", "credits"))
            new = edge(uid, track, int(track == "clip"), "caption", frames=frames, source="clip")
    return dict(add=new, remove=[e["uid"] for e in edges if e["child"] == new["child"]])


def xor(left, right):
    return bytes(a ^ b for a, b in zip(left, right, strict=True))


def park(event, frontier):
    raw = encode(event["preview"])
    mid = (len(raw) + 1) // 2
    a, b = raw[:mid], raw[mid:].ljust(mid, b"\0")
    chunks = [a.hex(), b.hex(), xor(a, b).hex()]
    capsule = dict(cut=event["id"], principal=event["principal"], refundTo=event["actor"],
                   payTo="studio", asset="credits", frontier=frontier,
                   expiryEra=event["expiryEra"], previewRevision=digest("media", event["preview"]))
    manifest = dict(exitCapsule=capsule, k=2, n=3, length=len(raw),
                    fundedRetentionThroughEra=event["expiryEra"] + 60,
                    chunkRoots=[digest("chunk", i, v) for i, v in enumerate(chunks)])
    return dict(manifest=manifest, root=digest("manifest", manifest), chunks=chunks,
                status="pending", escrow=event["principal"])


def reconstruct(store, indices):
    m = store["manifest"]
    require(isinstance(indices, list) and all(type(i) is int and 0 <= i < m["n"] for i in indices))
    require(len(set(indices)) >= m["k"], "provider quorum unavailable", 409)
    parts = {}
    for i in indices:
        chunks = store.get("chunks")
        require(isinstance(chunks, list) and i < len(chunks), "missing shard", 409)
        chunk = chunks[i]
        require(digest("chunk", i, chunk) == m["chunkRoots"][i], "invalid shard", 409)
        parts[i] = bytes.fromhex(chunk)
    for i in (0, 1):
        if i not in parts:
            parts[i] = xor(parts[1-i], parts[2])
    scene = json.loads((parts[0] + parts[1])[:m["length"]])
    require(digest("media", scene) == m["exitCapsule"]["previewRevision"], "stale preview", 409)
    return scene


def public_cuts(data):
    return {k: {field: v for field, v in c.items() if field != "chunks"}
            for k, c in data["cuts"].items()}


class Grove:
    """One journal per workspace. Transitions serialize through durable commit."""
    Error = GroveError

    def __init__(self, directory: Path, now=time.time):
        directory.mkdir(mode=0o700, parents=True, exist_ok=True)
        self.path = directory / "checkpoint.sqlite"
        fresh = not self.path.exists()
        keys = directory / "keys.json"
        if not keys.exists():
            require(fresh, "missing checkpoint keys", 409)
            with os.fdopen(os.open(keys, os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o600), "w") as f:
                json.dump({a: secrets.token_hex(32) for a in (*ACTORS, "seal")}, f, indent=2)
        self.keys = json.loads(keys.read_text())
        require(len({self.keys[a] for a in (*ACTORS, "seal")}) == len(ACTORS) + 1, "duplicate key")
        self.now = now
        self.lock = Lock()
        # Keep checkpoints private even if the containing directory already existed.
        self.path.touch(mode=0o600, exist_ok=True)
        with closing(sqlite3.connect(self.path)) as db, db:
            db.execute("CREATE TABLE IF NOT EXISTS checkpoint (id INTEGER PRIMARY KEY, payload BLOB)")
            if fresh:
                initial = dict(events={}, cuts={}, balances={"C": 10**9, "studio": 0})
                db.execute("INSERT INTO checkpoint VALUES (1, ?)", (self.checkpoint(initial),))
            self.restore(db)

    def seal(self, *data):
        return hmac.digest(self.keys["seal"].encode(), encode(data), "sha384").hex()

    def checkpoint_tag(self, data):
        # chunkRoots authenticate each individual shard on retrieval. Loss
        # of provider bytes must not disable the independently funded exit.
        return self.seal("checkpoint", {**data, "cuts": public_cuts(data)})

    def checkpoint(self, data):
        return encode(dict(**data, checkpointSeal=self.checkpoint_tag(data)))

    def restore(self, db):
        row = db.execute("SELECT payload FROM checkpoint WHERE id=1").fetchone()
        require(row, "missing checkpoint", 409)
        data = json.loads(row[0])
        tag = data.pop("checkpointSeal", None)
        require(isinstance(tag, str) and hmac.compare_digest(
            tag.encode(), self.checkpoint_tag(data).encode()), "unauthenticated checkpoint", 409)
        return data

    def request(self, auth, route, req):
        require(isinstance(req, dict))
        actor = next((a for a in ACTORS if hmac.compare_digest(
            auth.encode(), ("Bearer " + self.keys[a]).encode())), None)
        require(actor, "unknown grant", 403)
        with self.lock, closing(sqlite3.connect(self.path)) as db, db:
            if route not in ("state", "fork_frustum"):
                db.execute("BEGIN IMMEDIATE")
            data = self.restore(db)
            if route in ("state", "fork_frustum"):
                return self.view(data, actor, req["visible"] if route == "fork_frustum" else None)
            if route == "settle_cut":
                result = self.settle(data, actor, req)
            else:
                require(route in ("edit", "revoke") and (route == "revoke") == (req["op"] == "revoke"))
                result = self.deliver(data, actor, req)
            db.execute("UPDATE checkpoint SET payload=? WHERE id=1", (self.checkpoint(data),))
            return result

    def view(self, data, actor, visible):
        events = list(data["events"].values())
        clock = dict.fromkeys(ACTORS, 0)
        for e in events:
            a = e["actor"]
            clock[a] = max(clock[a], e["clock"][a])
        if any(e.get("target") == actor for e in events):
            admitted = grove_state(events)["admitted"]
            drafts = [e for e in events if e["actor"] == actor and e["id"] not in admitted
                      and e["op"] != "license"]
            return dict(publish=False, reason="grant revoked", privateDrafts=drafts,
                        rebase="submit the draft to a current editor for review")
        scene = media(events)
        licenses = public_cuts(data)
        for cut in licenses.values():
            if cut["status"] == "pending" and not current_preview(cut, events):
                cut.update(status="unavailable", reason="preview grant revoked")
        licenses["balances"] = data["balances"]
        public = dict(media=scene, rights=licenses)
        permitted = {"media", "rights"} if actor in ("owner", "C") else {"media"}
        if visible is not None:
            require(isinstance(visible, list) and set(visible) <= permitted, "outside frustum", 403)
            permitted = set(visible)
            # The rights archive contains approved historical playback.
            require("rights" not in permitted or "media" in permitted,
                    "historical playback requires media", 403)
        hashes = {name: digest(name, value) for name, value in public.items()}
        tree = {name: value if name in permitted else {"blindSibling": hashes[name]}
                for name, value in public.items()}
        return dict(clock=clock, basis=self.seal("basis", actor, clock), tree=tree,
                    root=digest("branch", hashes["media"], hashes["rights"]))

    def deliver(self, data, actor, req):
        # Verify the exact frontier issued to this actor before any mutation.
        # A signed old basis is usable offline, but cannot be reused for a
        # different event or combined with a forged peer coordinate.
        require(req.get("actor", actor) == actor, "wrong actor", 403)
        stamp = req["clock"]
        require(isinstance(stamp, dict) and stamp.keys() == set(ACTORS) and
                all(type(n) is int and 0 <= n < 2**63 for n in stamp.values()) and stamp[actor] > 0)
        prev = {**stamp, actor: stamp[actor] - 1}
        require(isinstance(req["basis"], str) and hmac.compare_digest(
            req["basis"].encode(), self.seal("basis", actor, prev).encode()), "forged clock", 409)
        uid = f"{actor}:{stamp[actor]}"
        if uid in data["events"]:
            event = data["events"][uid]
            require(event["request"] == digest("request", req), "dot already used", 409)
        else:
            events = list(data["events"].values())
            history = [e for e in events if before(e["clock"], stamp)]
            require(all(before(e["clock"], stamp) for e in events if e["actor"] == actor), "stale dot", 409)
            patch = make_patch(actor, uid, req, media(history))
            event = dict(id=uid, actor=actor, clock=stamp, op=req["op"], request=digest("request", req),
                         **patch)
            if event["op"] == "license":
                require(event["expiryEra"] > self.now(), "license window closed", 409)
                require(data["balances"][actor] >= event["principal"], "insufficient credits", 409)
                data["balances"][actor] -= event["principal"]
                data["cuts"][uid] = park(event, prev)
                del event["preview"]
                for pair in ([0, 1], [0, 2], [1, 2]):
                    reconstruct(data["cuts"][uid], pair)
            data["events"][uid] = event
        merged = event["op"] == "license" or uid in grove_state(list(data["events"].values()))["admitted"]
        return dict(id=uid, status="merged" if merged else "privateDraft")

    def settle(self, data, actor, req):
        require(actor in ("owner", "C"), "missing settlement grant", 403)
        store = data["cuts"].get(req["cut"])
        require(store, "unknown cut", 404)
        manifest = store["manifest"]
        capsule = manifest["exitCapsule"]
        require(req["root"] == store["root"] == digest("manifest", manifest), "stale root", 409)
        action = req["action"]
        require(action in ("pay", "refund"))
        require(actor == "owner" or action == "refund", "owner approval required", 403)
        if "receipt" in store:
            require(store["receipt"]["action"] == action, "already terminal", 409)
            return store["receipt"]
        now = int(self.now())
        require((action == "refund") == (now >= capsule["expiryEra"]), "outside window", 409)
        if action == "pay":
            # Freeze the approved historical playback, even if today's edit
            # has moved on. The receipt and export share this exact revision.
            require(current_preview(store, data["events"].values()), "preview grant revoked", 409)
            store["approved"] = reconstruct(store, req["providers"])
        require(store["escrow"] == capsule["principal"], "escrow mismatch", 409)
        destination = capsule["payTo"] if action == "pay" else capsule["refundTo"]
        data["balances"][destination] += store["escrow"]
        store.update(escrow=0, status="finalized" if action == "pay" else "refunded")
        receipt = dict(**capsule, era=now, action=action, root=store["root"],
                       paid=capsule["principal"] if action == "pay" else 0,
                       refunded=capsule["principal"] if action == "refund" else 0)
        store["receipt"] = dict(**receipt, seal=self.seal("receipt", receipt))
        return store["receipt"]
