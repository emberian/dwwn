# Run the Grove documentary workspace

Build the Grove decision procedure once, then start a private workspace with Python 3.11 or later from the repository root.

```sh
lake build aurora-grove
```

The server asks `.lake/build/bin/aurora-grove` (or the binary named by `AURORA_GROVE`) which edits survive a revocation, which edges are live and where each vertex is placed. Those answers come from `Aurora/OS/Blender/{GroveCalculus,Decomposition,GroveWire}.lean`. Without the binary the server answers 503.

```sh
python3 tools/serve_auroradoc.py --host 127.0.0.1 --port 8437 --grove-dir "$HOME/.aurora-film"
```

The first start creates `keys.json` and `checkpoint.sqlite`. Keep both private. Give each collaborator only their own bearer token over a trusted link. The `seal` entry belongs to the server. The other documentation routes on the same port have separate access rules. For remote use, expose only the Grove paths through a TLS proxy.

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

Trust in this demo: one server sequences all requests and derives each event's causal predecessors from the clock it sealed for the author. The Lean rule then admits an edit under a revoked grant only if the revocation's block points, by digest, at that edit. A deployment without the sequencing server would have each author sign and publish its own blocks; that delivery layer is not part of this demo.

Run `python3 tools/test_multiplayer_grove.py` for the delivery, receipt, and crash-recovery cases.
