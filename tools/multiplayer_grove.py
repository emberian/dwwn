"""A single documentary workspace for the auroradoc server.

Start with --grove-dir outside the source tree. Give each participant only their
own token from keys.json. Use a trusted link (e.g. loopback or a TLS proxy).
GET state with Authorization: Bearer <token>. Save clock and basis together.
POST edit or revoke with that basis, a clock incremented only at the caller,
and the operation fields. The same envelope can travel offline and be retried.
See test_multiplayer_grove.py for complete wire examples.

Who may do what, which edits survive a revocation, which edges are live and
where the decomposition places each vertex are decided by the Lean executable
`aurora-grove` (build it with `lake build aurora-grove`, or point the
environment variable AURORA_GROVE at the binary). It verifies the signature of
every block each time it is asked. This file only sequences requests, keeps the
journal of signed blocks and renders the answers.

The server holds the signing keys of all roles (signers.json) and signs on
behalf of the role whose bearer token a request carries.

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


def run_grove(request, *command):
    done = subprocess.run([grove_binary(), *command], input=request.encode(), capture_output=True, timeout=60)
    require(done.returncode == 0, "aurora-grove refused the journal", 500)
    return done.stdout.decode()


ask_grove = lru_cache(maxsize=256)(run_grove)


# A Standard128 Jorts key has 1024 leaves, each good for one signature.
SIGNATURES_PER_KEY = 1024
SIGNERS = ("owner", "A", "B", "D")  # C only offers licenses, which are not blocks.
INSERT, REMOVE, ISSUE = 1, 2, 4
ANYWHERE = (0, 0, 0)


def new_signers():
    signers = {}
    for actor in SIGNERS:
        secret = secrets.token_hex(32)
        public, leaves = run_grove(secret, "keygen").split()
        signers[actor] = dict(secret=secret, public=public, leaves=leaves)
    return signers


def namespace(name):
    raw = name.encode()
    require(len(raw) <= 8)
    return int.from_bytes(raw.ljust(8, b"\0"), "big")


def uid_number(uid):
    """An edge identifier as the number Lean sees. The part before the colon is
    the namespace a grant can be confined to. Numbers keep the string order, so
    "least UID" means the same on both sides."""
    space, name = uid.split(":")
    raw = name.encode()
    require(len(raw) <= 32)
    return namespace(space) << 400 | int.from_bytes(raw.ljust(32, b"\0"), "big")


VERTEX = {v: i for i, v in enumerate(SCHEMA)}


# A block is one line of the `aurora-grove` protocol before its references are
# numbered. `under` is the journal index of the grant it names, `preds` are the
# indices of the blocks its author had seen.
def block(kind, author, under, body=(), preds=()):
    return dict(sig="-", kind=kind, author=author, under=under, body=list(body), preds=list(preds))


def grant_block(author, under, grantee, scope, mask, preds=()):
    return block("D", author, under, (grantee, *scope, mask), preds)


def insert_block(author, under, e, preds=()):
    return block("E", author, under, (0, uid_number(e["uid"]), VERTEX[e["parent"]],
                                      e["position"], VERTEX[e["child"]]), preds)


def remove_block(author, under, uid, preds=()):
    return block("E", author, under, (1, uid_number(uid), 0, 0, 0), preds)


def revoke_block(author, under, preds=()):
    return block("R", author, under, (), preds)


def render(blocks, chosen=None):
    """The chosen blocks as request lines. They must include whatever they name."""
    chosen = range(len(blocks)) if chosen is None else chosen
    line = {k: i for i, k in enumerate(chosen)}
    rows = []
    for k in chosen:
        b = blocks[k]
        under = () if b["under"] is None else (line[b["under"]],)
        rows.append(" ".join(map(str, (b["sig"], b["kind"], b["author"], *under, *b["body"],
                                       *(line[p] for p in b["preds"])))))
    return rows


def append_signed(data, signers, actor, blocks):
    """Sign new blocks with the actor's key and append them to the journal.

    Each signature consumes one leaf of the key. The leaf counter is part of the
    checkpoint, which is committed before a signature leaves the server."""
    key, used = signers[actor], data["leaves"][actor]
    require(used + len(blocks) <= SIGNATURES_PER_KEY, "signing key used up", 409)
    start = len(data["blocks"])
    # Only the new blocks are to be signed. Old signatures are not looked at.
    request = render([dict(b, sig="00") for b in data["blocks"]] + blocks)
    signed = run_grove("\n".join((f'{key["secret"]} {key["leaves"]} {used}', *request)), "sign")
    for i, row in enumerate(signed.splitlines()):
        index, sig = row.split()
        require(int(index) == start + i, "aurora-grove signed the wrong block", 500)
        blocks[i]["sig"] = sig
    require(all(b["sig"] != "-" for b in blocks), "aurora-grove left a block unsigned", 500)
    data["leaves"][actor] = used + len(blocks)
    data["blocks"].extend(blocks)
    return [start, start + len(blocks)]


def new_journal(signers):
    """The owner's opening blocks: the scene, the grants and the first film.

    An editor may insert edges only in its own namespace, because reusing the
    identifier of a foreign edge would block that edge. It may remove any edge.
    The owner acts directly under the genesis block."""
    data = dict(events={}, cuts={}, balances={"C": 10**9, "studio": 0}, blocks=[],
                leaves=dict.fromkeys(SIGNERS, 0), spans={}, grants={"owner": dict(insert=0, remove=0)})
    owner = signers["owner"]["public"]
    opening = [block("G", owner, None, (secrets.randbits(128),))]
    for actor in SIGNERS[1:]:
        key = signers[actor]["public"]
        data["grants"][actor] = dict(insert=len(opening), remove=len(opening) + 1)
        opening += [grant_block(owner, 0, key, (1, namespace(actor), 0), INSERT),
                    grant_block(owner, 0, key, ANYWHERE, REMOVE)]
    first = len(opening)
    opening += [insert_block(owner, 0, e) for e in INITIAL]
    append_signed(data, signers, "owner", opening)
    data["spans"][""] = [first, len(opening)]
    return data


def event_blocks(data, signers, evt):
    """One block per inserted or removed edge, or per revoked grant. Each names
    every block of the latest events its author had seen, so a revocation
    observes exactly the events in its causal history."""
    seen = [e for e in data["events"].values() if e["op"] != "license" and before(e["clock"], evt["clock"])]
    latest = [e for e in seen if not any(before(e["clock"], f["clock"]) for f in seen)]
    preds = [k for e in latest for k in range(*data["spans"][e["id"]])]
    author, grants = signers[evt["actor"]]["public"], data["grants"]
    if evt["op"] == "revoke":
        return [revoke_block(author, g, preds) for g in sorted(set(grants[evt["target"]].values()))]
    mine = grants[evt["actor"]]
    blocks = [insert_block(author, mine["insert"], evt["add"], preds)] if "add" in evt else []
    return blocks + [remove_block(author, mine["remove"], u, preds) for u in evt.get("remove", [])]


def grove_state(data, events, frontier=None):
    """Admission, live edges and placements for some events of a journal, as
    decided in Lean from the signed blocks.

    The events must include their causal history. With a frontier, later edits
    are left out of the graph and every revocation still counts."""
    events = [e for e in events if e["op"] != "license"]
    shown = [e for e in events if e["op"] == "revoke" or frontier is None
             or e["clock"][e["actor"]] <= frontier[e["actor"]]]
    spans = data["spans"]
    opening = spans[""]
    chosen = [*range(opening[1]), *sorted(k for e in events for k in range(*spans[e["id"]]))]
    line = {k: i for i, k in enumerate(chosen)}
    request = render(data["blocks"], chosen)
    if frontier is not None:
        visible = [k for span in (opening, *(spans[e["id"]] for e in shown)) for k in range(*span)]
        request.append(" ".join(("V", *(str(line[k]) for k in visible))))
    uid_name = {uid_number(u): u for u in (*(e["uid"] for e in INITIAL), *(e["id"] for e in events))}
    vertex_name = list(SCHEMA)

    accepted, live, placements = set(), set(), {}
    for row in ask_grove("\n".join(request) + "\n").splitlines():
        tag, *fields = row.split()
        if tag == "A" and fields[1] == "1":
            accepted.add(chosen[int(fields[0])])
        elif tag == "L":
            live.add(uid_name[int(fields[0])])
        elif tag == "P":
            cut = uid_name[int(fields[2])] if fields[1] == "unicycle" else None
            placements[vertex_name[int(fields[0])]] = (fields[1], cut)
    admitted = {e["id"] for e in shown if accepted.issuperset(range(*spans[e["id"]]))}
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


def media(data, events, frontier=None):
    # At settlement replay the original media frontier, but apply *all*
    # revocations known now. Include deletion provenance even when another
    # remover independently tombstoned the same edge.
    state = grove_state(data, events, frontier)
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


def current_preview(store, data):
    capsule = store["manifest"]["exitCapsule"]
    replay = media(data, data["events"].values(), capsule["frontier"])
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
        signers = directory / "signers.json"
        if not signers.exists():
            require(fresh, "missing signing keys", 409)
            made = new_signers()
            with os.fdopen(os.open(signers, os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o600), "w") as f:
                json.dump(made, f)
        self.signers = json.loads(signers.read_text())
        initial = new_journal(self.signers) if fresh else None
        self.now = now
        self.lock = Lock()
        # Keep checkpoints private even if the containing directory already existed.
        self.path.touch(mode=0o600, exist_ok=True)
        with closing(sqlite3.connect(self.path)) as db, db:
            db.execute("CREATE TABLE IF NOT EXISTS checkpoint (id INTEGER PRIMARY KEY, payload BLOB)")
            if fresh:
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
        require("blocks" in data, "checkpoint predates signed blocks", 409)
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
            admitted = grove_state(data, events)["admitted"]
            drafts = [e for e in events if e["actor"] == actor and e["id"] not in admitted
                      and e["op"] != "license"]
            return dict(publish=False, reason="grant revoked", privateDrafts=drafts,
                        rebase="submit the draft to a current editor for review")
        scene = media(data, events)
        licenses = public_cuts(data)
        for cut in licenses.values():
            if cut["status"] == "pending" and not current_preview(cut, data):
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
            patch = make_patch(actor, uid, req, media(data, history))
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
            else:
                blocks = event_blocks(data, self.signers, event)
                require(blocks, "empty edit", 500)
                data["spans"][uid] = append_signed(data, self.signers, actor, blocks)
            data["events"][uid] = event
        merged = event["op"] == "license" or uid in grove_state(data, data["events"].values())["admitted"]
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
            require(current_preview(store, data), "preview grant revoked", 409)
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
