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
choose fresh output paths. The script also exercises a second batch and recovery across restarts.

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

## Recovering a lost reply

The local receiver records each **payment instruction** in a private SQLite
database. The database is the payout ledger for this demo. It sends no funds
to an external account. Run the following from the repository root with
Python 3.10 or later, using a new private directory for the demonstration.

```sh
set -e
umask 077
mkdir fifo-example
for who in alice bob; do
  .lake/build/bin/aurora-prove --fifo-exit-demo "$who" \
    --emit-pin "fifo-example/$who.pin" --out "fifo-example/$who.proof"
done
db=fifo-example/settlement.db
python3 tools/fifo_receiver.py "$db" install \
  --alice-pin fifo-example/alice.pin --bob-pin fifo-example/bob.pin
python3 tools/fifo_receiver.py "$db" inspect
python3 tools/fifo_receiver.py "$db" status alice fifo-example/alice.proof
python3 tools/fifo_receiver.py "$db" claim alice fifo-example/alice.proof
python3 tools/fifo_receiver.py "$db" status alice fifo-example/alice.proof
python3 tools/fifo_receiver.py "$db" claim bob fifo-example/bob.proof
python3 tools/fifo_receiver.py "$db" claim alice fifo-example/alice.proof
```

Use `status` after a lost reply if you only want to check the payment.
Before Alice collects, it returns `unclaimed` with no sequence number or
amounts. After commit it returns `recorded` with the original sequence,
proceeds and refund. It checks her proof against the installed pin and
verifies the complete journal in a read-only transaction. It leaves even
an older database unchanged. A refusal or read error leaves the outcome
unknown. A concurrent payment can commit after this snapshot.

Alice's two `claim` replies have the same sequence number, proceeds and refund.
The first says `committed`. The last says `acknowledged`, even after Bob
has collected. A missing database or a second installation at the same path
is refused. A retry still needs the proof for the original pin.

The writer takes a transaction lock **before** reading the journal. It passes
the original pin and the complete committed instructions to `aurora-verify`
with `--committed FILE`. Each record contains the 36 little-endian words of
`Receipt.fields` in order. The verifier checks each record against its row
in the signed example and restores the spent ledger from those positions.
On a fresh decision the writer appends that instruction and advances the
record count in one transaction. It replies only after commit. A retry
reads the existing record number without appending. The journal stores
neither the holder's opening key nor the proof.

[Journal.decision](../Aurora/Protocol/Custody/FifoClaimJournal.lean)
applies to any reachable installation and history of successful collections.
It relates the answer to redemption on the original installed ledger.
`Journal.resume_honest` connects this result to the original issuance.
For an authorized, initially unspent claim with in-range fields, six seeds
and nonzero merge proposals, the same issued bytes work after every such
history. A previously collected position always gets an acknowledgement.
The host must preserve one authoritative database and the original pins.
A complete rollback or a second copy of the database can erase the evidence
of payment. The formal result assumes a serialized, complete committed
history. The command starts from a signed two-holder fixture with test keys.
Its names are unsuitable for authenticating real clients.

## Settling another batch with outstanding claims

The same database can advance once to the next signed settlement in the
example. The operator obtains Carol's original pin from the issuer. It is
an input to installation only. A holder can never supply a replacement
pin in a claim. Continue in the private directory from the preceding example.

```sh
.lake/build/bin/aurora-prove --fifo-exit-demo carol \
  --emit-pin fifo-example/carol.pin --out fifo-example/carol.proof
python3 tools/fifo_receiver.py "$db" advance \
  --carol-pin fifo-example/carol.pin --proof fifo-example/carol.proof
python3 tools/fifo_receiver.py "$db" inspect
python3 tools/fifo_receiver.py "$db" claim carol fifo-example/carol.proof
python3 tools/fifo_receiver.py "$db" claim alice fifo-example/alice.proof
```

The advance changes the installed height from one to two, preserves the
payment log and adds Carol's pin in one transaction. It pays nobody.
Carol's order receives one base unit and one cash unit back. Alice receives
the original acknowledgement with its original sequence number. You can
also postpone Bob's first claim until after Carol collects. His cash refund
is still 20. Journal sequence numbers record the order of payments,
independent of the positions in the settlement table.

The [second batch](../Aurora/Protocol/Custody/FifoFunded.lean) uses a fresh
order reservation, replaces a Pool5 note and retires one ordinary right. The book owes nine rights
instead of ten, so its collateral lock falls from 30 to 27. The holder and
issuer both authorize that change in the example. Stale opening packets,
a missing grant and an incorrect lock all fail. The fixture uses synthetic
signers. It exercises the signed market circuit and ledger checks locally.

[Journal.advance_restore](../Aurora/Protocol/Custody/FifoClaimExtension.lean)
shows that extending a recovered ledger agrees with recovering the same
committed prefix on the extended ledger. The
[wire result](../Aurora/Protocol/Custody/FifoJournalWire.lean) also covers
the bytes the host actually stores. For every original position, the same
log and request produce the same fresh decision, acknowledgement or refusal.
New positions can become payable only after the advance.

## Checking the note ledger

`inspect` reads the local payment log, replays the signed market and
compares the resulting Pool5 root with the one saved by the receiver. It
returns the root as hex in little-endian word order. The signers and
amounts belong to the example. A holder's proof alone cannot set the root.

| Checkpoint | Open book | Next leaf | Note at leaf 0 spent | Locked | Payout positions |
|---|---|---:|---|---:|---:|
| First settlement | Ordinary balances 3 and 5, note of 2 at leaf 0 | 1 | No | 30 | 2 |
| Second settlement | Ordinary balances 3 and 4, note of 2 at leaf 1 | 2 | Yes | 27 | 3 |

The two-unit note and the three payout instructions have separate spend
tags. Collecting a payout advances the journal count without changing
the note root. Advancing the settlement updates the root, height and new
pin atomically without appending a payment. A missing or mismatched root
in a database that already recorded one stops inspection and payment.

Older local databases stored the payment records but no note root.
Inspection reports `pinned: false` for those files. The first successful
claim, acknowledgement or advance checks the original ordered payments
and their initial collection status against the signed replay, validates
the entire log, and stores the new root with the transaction. This checks
continuity of payouts. It cannot establish that a previous installation
held a particular note root that it never recorded.

The [reconciliation proof](../Aurora/Protocol/Custody/FifoClaimContinuity.lean)
preserves responses to all requests, including refusals. For an authentic
history it also transfers the committed payments. The verifier's
`--with-checkpoint` response carries the exact append bytes from
`Journal.updateLog`. The writer checks them against the instruction and
stores 288 bytes for a new payment or zero bytes for an acknowledgement.
The ordinary receipt command still returns its original fields.
