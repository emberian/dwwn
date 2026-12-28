# Verifying a compact tree receipt

The pocket profile exercises the arbitrary-key tree on a sequence of withdrawals.
It fixes four registered routers, a balance of 100 and a left-associated tree.
Each item supplies a router and an unsigned 64-bit serial. The debit is one
plus the serial modulo eight. The profile checks the committed multiplication
rows and RAM handoffs. It does not authenticate a wallet signature.

```sh
lake build aurora-prove aurora-verify aurora-carry-bench
.lake/build/bin/aurora-prove --pocket-tree cold:1,diagonal:2,hot:3,upper:4,cold:5 --emit-stmt pocket.stmt --out pocket.proof
.lake/build/bin/aurora-verify --pocket-tree pocket.stmt --proof pocket.proof
```

The example ends at 80 with one same-key merge. Supply the expected public
statement from the application. Verifying an arbitrary pair of files only
checks the statement contained in that pair.

## Bytes on the wire

All integers are little-endian 64-bit words. The public file has a profile tag,
the leaf count, then one record per withdrawal in order. A record contains the
index into `pocketKeys` (cold, hot, diagonal, upper), the serial, and the six
commitment words. The profile reconstructs the statements, ports, RAM and tree
shape. The registry, refinement proofs, witness tables and salt sources stay local.

The proof file has a format tag, then a byte length and leaf proof for every
leaf in left-to-right order. Each compact leaf has the outer messages, three
evaluations, inner messages, one pair per ambient variable and a 24-byte
evaluation followed by one WHIR stream. The remainder has a merge count,
merge records in postorder, a root round count and the root pairs. Each merge
has two rounds per matrix variable and one field value. The reader rejects
trailing words and the per-word format tag.

## Other registries and layouts

For arbitrary admitted keys and tree shapes use `witnessLeaf` and
`SourceTree.prove`, then `Shared.proveTree` and `TreeWire.encode TreeWire.compact`.
The receiver calls `TreeWire.verify` with its own registry and ordered
`PublicTree`. The application supplies this public tree, including the roots.
`TreeWire.verify_sound` ties successful decoding to that exact tree and
retains the single-opening, algebraic, merge and sparse-root exceptions.
`TreeWire.decode_encode` proves exact recovery of accepted compact packets
and the root receipt. `TreeWire.verify_complete` verifies the honest sender's
serialized output when the leaf count is at most 2^64 and the typed
completeness hypotheses hold.

`SourceTree.switch` proves that each locally admitted witness yields the
same deferred claim in both formats. The public trees coincide. With a
compatible RAM boundary and nondegenerate proposals for each format,
both typed root checks accept and return that boundary. The charge absorbed
at joins changes, so regenerate the receipt when switching formats. The
per-word APIs remain available as `Leaf`, `Tree`, `makeLeaf`, `proveTree`
and `decideRoot`. The two formats have separate readers.

## Matched runs

```sh
for profile in repeat mixed; do
  for format in per-word compact; do
    /usr/bin/time -f 'peak_KiB=%M' .lake/build/bin/aurora-carry-bench --tree "$profile" "$format" 8
  done
done
```

Each process uses the same five serials and deterministic benchmark salts.
The prover time includes commitments, leaf proofs, proposal and serialization.
The receiver time includes both decoders and the full root check. Peak RSS
includes the runtime and both phases. The key material column counts the
registered router words once for reference. They are already installed in the
receiver and are excluded from transferred bytes.

## Redeeming a FIFO receipt after migration

The old implementation keeps an ordered list of entitlements. The new one
uses indexed lookup. Alice receives one base unit and one unit of cash back.
Bob's order gets a full refund of 20 cash units.

Run the sender and receiver in separate processes in a fresh directory or
choose fresh output paths. The script runs both holders and refusal cases.

```sh
lake build aurora-prove aurora-verify
bin=.lake/build/bin
"$bin/aurora-prove" --fifo-exit-demo alice --emit-pin alice.pin --out alice.proof
"$bin/aurora-verify" --fifo-exit-demo alice --pin alice.pin --proof alice.proof
python3 tools/test_fifo_receipt.py
```

The sender runs the signed example and issues a proof from the old table.
The receiver installs the indexed representation, checks the old proof,
collects and checks that the same claim now fails. Each invocation starts
from the fixture again. It makes no external transfer or persistent update.

In an application, call [Receipt.issue](../Aurora/Protocol/Custody/FifoClaimReceipt.lean)
on the trusted settlement table. Keep the original 288-byte pin with the
holder through migration. Obtain this pin from the authenticated settlement.
A proof accompanied by a replacement pin cannot establish that the sender
used the original commitments.

The receiver reconstructs six pairs of field elements from the position
and expected payment. They cover the instance and format, height and
funding identifier, owner commitment, collection tag, proceeds and output
asset, refund and input asset. Positions, heights and amounts must fit
unsigned 64-bit words for this encoding. The scalar read proof checks
committed data. The market supplies the entitlement, the holder supplies
the key, and the live ledger supplies spent status. Keep the receipt
private. No confidentiality claim follows from this format.

`Receipt.redeem` returns the new state and the two-asset payment together.
Persist the state and the transfer atomically. The original collection
path remains available to holders without a tree receipt.
