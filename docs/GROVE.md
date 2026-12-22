# Run the Grove documentary workspace

Build the Grove decision procedure once, then start a private workspace with Python 3.11 or later from the repository root.

```sh
lake build aurora-grove
```

The server asks `.lake/build/bin/aurora-grove` (or the binary named by `AURORA_GROVE`) who may do what, which edits survive a revocation, which edges are live and where each vertex is placed. It verifies the signature of every block in the journal each time. Those answers come from `Aurora/OS/Blender/{GroveCalculus,GroveHistory,GroveAuthority,GroveWire,Decomposition}.lean`. Without the binary the server answers 503.

```sh
python3 tools/serve_auroradoc.py --host 127.0.0.1 --port 8437 --grove-dir "$HOME/.aurora-film"
```

The first start creates `keys.json` (bearer tokens), `signers.json` (signing keys) and `checkpoint.sqlite`. Keep all three private. Give each collaborator only their own bearer token over a trusted link. The `seal` entry and `signers.json` belong to the server. Making the signing keys takes a few seconds. The other documentation routes on the same port have separate access rules. For remote use, expose only the Grove paths through a TLS proxy.

## Try a disconnected edit

Run this example once in another terminal on a fresh workspace. It uses all five roles locally so you can see which decisions each role is allowed to make.

```python
from pathlib import Path
from urllib.request import Request, urlopen
import json
import time

keys = json.loads((Path.home() / ".aurora-film/keys.json").read_text())
base = "http://127.0.0.1:8437/__auroradoc/grove/"

def call(role, route="state", **body):
    data = json.dumps(body).encode() if body else None
    headers = {"Authorization": "Bearer " + keys[role], "Content-Type": "application/json"}
    with urlopen(Request(base + route, data=data, headers=headers), timeout=5) as response:
        return json.load(response)

def offline(role, op, **fields):
    snapshot = call(role)
    clock = snapshot["clock"]
    clock[role] += 1
    return dict(clock=clock, basis=snapshot["basis"], op=op, **fields)

trim = offline("A", "trim", frames=[50, 200])
caption = offline("B", "move", track="credits", frames=[30, 70])
grade = offline("D", "color", rgb=[30, 40, 50])
revoke = offline("owner", "revoke", target="D")
license_offer = offline("C", "license", principal=750, expiryEra=int(time.time()) + 300)

cut = call("C", "edit", **license_offer)["id"]
call("B", "edit", **caption)
call("owner", "revoke", **revoke)
call("A", "edit", **trim)
print(call("D", "edit", **grade))  # privateDraft
fork = call("A", "fork_frustum", visible=["media"])["tree"]
print(fork["media"]["playback"]["attachmentHoles"])
print(fork["rights"])  # one 48-byte sibling digest

proposal = call("owner")["tree"]["rights"][cut]
receipt = call("owner", "settle_cut", cut=cut, root=proposal["root"],
               action="pay", providers=[0, 2])
print(receipt["paid"], receipt["previewRevision"])
```

The caption now starts before the clip. Its ghost retains the original source interval and a typed hole identifies the missing attachment. D can still read the private color correction. The license covers the revision C saw before the trim. Inspect `tree.rights[cut].approved` as the owner to compare the paid cut with current playback.

## Protocol and recovery

* `GET state` returns a role-specific projection. A writable snapshot includes a clock and a server-authenticated basis. Save them together before disconnecting. Increment only your own counter. Retry the same envelope for the same operation. Fetch a new basis before authoring another one.
* `POST edit` accepts the role-specific operations above. A and B can also use `insert` with `parent`, `position`, and `child`, or `remove` with an observed edge ID. Inspect `tree.media.grove` for typed holes, alternatives, relocation references, cycle cuts, and markings.
* `POST revoke` allows the owner to revoke A, B, or D. Earlier contributions survive. Concurrent contributions become private drafts. A pending license whose source operations lose authorization becomes unavailable.
* `POST fork_frustum` narrows the returned tree to a list of visible branches. A client can recompute the root from authorized content and blind siblings. The owner and C can see rights together with media.
* `POST settle_cut` uses the cut ID and its manifest root. Before expiry the owner can pay with two distinct available providers. To try recovery instead, omit the payment and, at or after expiry, use `call("owner", "settle_cut", cut=cut, root=proposal["root"], action="refund")`. C can also request the refund. No provider is required. Repeating a terminal action returns the original receipt.

Restart with the same directory to resume. The server uses one authenticated SQLite checkpoint, simulated credits, Unix seconds, and three local shards with XOR parity. It cannot detect rollback to a previously valid checkpoint in isolation. The Lean proofs cover general threshold striping with honest surviving providers and skew-safe expiry. For the film example the Python server keeps the journal, the licenses and the rendering, and takes every Grove decision from the Lean executable.

## Who may do what

The journal is a list of signed blocks. The first is the genesis block, whose author is the scene owner. Every other block names by digest the blocks its author had seen, and is one of:

* a **grant**: a grantee key, rights (insert, remove, issue further grants, over all edge identifiers, one namespace or one identifier) and the grant it is issued under
* an **edit**: one inserted or removed edge, and the grant it is made under
* a **revocation**: the grant it cuts off

`aurora-grove` keeps a block only if its Jorts signature verifies under its author's key and it holds every block the new one names. It admits an edit or a grant if the author is the grantee of the grant named, the rights permit the operation, the same holds at every step up to the genesis block, and every revocation in force against that chain points, by digest, at the operation. A revocation is in force if its author issued the grant or one above it. Revoking a grant therefore also cuts off what was delegated below it, except what the revocation had already seen. Nothing undoes a revocation. Access returns with a new grant.

The owner's opening blocks give A, B and D two grants each: insert edges in their own namespace (`A:...`), and remove any edge. Inserting is confined because an edge whose identifier is reused for other coordinates is blocked, so an unconfined insert right would amount to a remove right. A grant does not confine where in the tree an edge is inserted.

The theorems are in `GroveAuthority.lean`: `revoked_holder_cannot_act`, `powerless_revocation_ignored`, `admitted_within_every_grant`, `no_backdating`, `rejection_permanent` and `GroveReplica.converge`. They hold for every digest function, up to a pair of colliding blocks. That nobody can sign for a key without holding it is an assumption about Jorts and is not proved.

## Trust in this demo

One server sequences all requests, derives each block's causal predecessors from the clock it sealed for the author, and holds the signing keys of all roles. It signs for the role whose bearer token a request carries. The signatures protect the journal from anyone without `signers.json`. They do not protect a role from the server. In a deployment without that server each author signs and publishes its own blocks. That delivery layer is not part of this demo.

A signing key has 1024 leaves and each signs one block, so a role can make at most 1024 blocks before the server answers `signing key used up`. Restoring an older checkpoint while continuing to sign would use a leaf twice, which can reveal enough to forge signatures under that key. Workspaces written before blocks were signed cannot be resumed.

Run `python3 tools/test_multiplayer_grove.py` for the delivery, authorization, receipt, and crash-recovery cases.
