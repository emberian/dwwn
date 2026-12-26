# Circuit proofs with APRF

The public statement fixes a sparse circuit, a vector of public field elements, the
number of private wires, and optional boundary checks. Each row asserts
`left × right = out` in GF(2¹⁹²). Verification takes the statement and proof.
Use a statement supplied independently by the application. Substituting a
statement supplied with an untrusted proof can change what is being checked.

This profile is experimental. Keep sensitive data out of test vectors. The wire
omits the private assignment, salt, pad bank and clear terminal factors. A
complete privacy guarantee would also need to cover the commitment and every
queried row. The digest width alone gives no end-to-end security level.
See the [verification report](CIRCUIT_APRF_AUDIT.md) for the extraction bound,
remaining assumptions and conformance results.

## Prove and verify a multiplication

Save this public statement as `circuit.json`. It requires that the product of
private wires 0 and 1 equal public input 0.

```json
{
  "numWires": 2,
  "pubInputs": [[6, 0, 0]],
  "rows": [
    {
      "left":  {"wires":  [[0, [1, 0, 0]]]},
      "right": {"wires":  [[1, [1, 0, 0]]]},
      "out":   {"inputs": [[0, [1, 0, 0]]]}
    }
  ]
}
```

Save the witness as `witness.json`. The example salt is public test data.
Use a fresh, independently sampled 48-byte salt for each new proof. Changing
the salt or swapping these two factors leaves the public statement unchanged.

```json
{
  "privWires": [[3, 0, 0], [2, 0, 0]],
  "hidingSalt": [1, 2, 3, 4, 5, 6]
}
```

Build and run the Lean executables on Linux. The first command after the
build exports the public statement to binary without reading a witness.

```sh
lake build aurora-prove aurora-verify
bin=.lake/build/bin
"$bin/aurora-prove" --dynamic-stmt circuit.json --emit-stmt circuit.bin --emit-c99 verifier.c
"$bin/aurora-prove" --dynamic-stmt circuit.bin --dynamic-wit witness.json --out proof.aprof
"$bin/aurora-verify" --dynamic-stmt circuit.json --proof proof.aprof
```

To try rejection, change the public input to `[7, 0, 0]` and run the last
command again. The original proof must fail. The prover also rejects the
original witness paired with this changed statement. The circuit CLI
returns 0 for success, 1 for invalid input or proof, and 2 for incorrect
usage. The public statement is always required for a circuit proof.
The [shipped workloads](APROF.md) are statements of the same proof system.

## Query budget

A statement carries `logQueries`, from 0 to 8. Each WHIR stage opens
`2^logQueries` rows, or the whole folded domain once that is smaller. Omitting
the field selects the shipped profile, 8, which opens 256 rows. The value 2
opens four rows and is meant for tests: its sampling charge is `(5/8)^4`. The
budget is part of the statement digest, so the proof bytes cannot lower it.
Both commands refuse a statement below 8 unless `--test-profile` is given.
The C receiver has no such option: it verifies at the budget the statement
names, so check that word when the statement comes from elsewhere.

## C99 verifier

Use the **binary** public statement and the same proof file.

```sh
gcc -std=c99 -O2 -Wall -Werror -DAURORA_APROF_MAIN verifier.c -o verify
./verify --dynamic-stmt circuit.bin --proof proof.aprof
```

Compile without `AURORA_APROF_MAIN` for the freestanding API. Lengths count
bytes. Zero means acceptance. Treat any other return value as rejection.

```c
int aurora_verify_circuit384(const uint8_t *stmt, size_t stmtlen,
                             const uint8_t *proof, size_t prooflen);
```

For nested calls, or concurrent calls on platforms lacking thread-local
storage, use `aurora_verify_circuit384_with_scratch`. Include the emitted
source in the translation unit to access `AuroraCircuit384Scratch`. Pass a
distinct pointer to this storage as the fifth argument for each active
call. The storage must be disjoint from the input buffers. It is 21,608 bytes
on x86-64 and does not depend on the proof. The receiver allocates nothing.

## Statement and witness format

Lean reads UTF-8 JSON from filenames ending in `.json` and binary otherwise.
A field element is an array of three unsigned 64-bit decimal integers in
coefficient order. The field is the cubic extension defined by
`Z³ + Z + 1` over the binary field defined by `X⁶⁴ + X⁴ + X³ + X + 1`.
Addition uses bitwise XOR.

* `pubInputs` and `privWires` use independent zero-based index spaces.
  The private vector length must equal `numWires`.
* Each row has exactly three affine forms named `left`, `right`, and `out`.
  Each form is the sum of `offset` and indexed terms in `inputs` and `wires`.
  Each term is `[index, coefficient]`. Omitted offsets are zero. Omitted
  term lists are empty. Indices must be in bounds even with a zero coefficient.
* The optional `shell` array contains checks in execution order. Each element
  is `{"checkBoundary":[expected,actual]}`,
  `{"checkAuthenticatedInput":[expected,actual]}` or
  `{"verifyMerkle256":[leaf,root,path]}`. Each digest is four words.
  The two boundary digests must be equal. Every path element is
  `[siblingDigest,isRight]` in leaf-to-root order. A true Boolean puts
  the sibling on the right. Paths may contain at most 64 siblings.

Binary files consist of little-endian 64-bit words. All counts occupy one word.
Field and digest limbs follow the JSON order, with no nested size words unless
listed below. Trailing bytes invalidate a file.

| Object | Words in order |
| --- | --- |
| Statement | `0x33534D54525541`, wire count, input count, row count, shell count, `logQueries`, public inputs, shell operations, rows |
| Boundary check | `1` committed cell, `3` authenticated input, `4` virtual wire or `5` shared node, then expected digest, actual digest |
| Merkle check | `2`, leaf, root, path length, then each sibling followed by 0 or 1 |
| Row | Left, right, output affine forms |
| Affine form | Offset, input term count, wire term count, then input terms and wire terms |
| Term | Index, coefficient |
| Witness | `0x32544957525541`, wire count, private wires, six salt words |

The CLI and generated C verifier allow 16,384 wires, 16,384 public inputs,
16,384 rows, and 1,048,576 words for the binary statement. The JSON statement
and witness limits are 32 MiB and 2 MiB. A proof must be shorter than
2,097,152 bytes. The fixed-buffer proof bound is 1,337,712 bytes at the
shipped budget and 23,280 at the test budget.

## Authenticated Pool5 JoinSplit

Use [fullJoinSplitStatement](../Aurora/Exec/InCircuitJoinSplit.lean) in Lean
to verify a private two-input, two-output opening. Build the statement locally
from the trusted depth, public header and query budget. A verifier needs no
transaction, note amounts, paths or separately computed path roots.

| Public slots | Contents |
| --- | --- |
| 0–3 | Root |
| 4–11 | Two distinct nullifiers |
| 12–19 | Two output commitments |
| 20–22 | Public deposit, withdrawal and relayer fee |
| 23–26 | Asset identifier |

Each digest uses four little-endian limbs. The circuit derives each input
owner from a spending key and checks a quaternary path under the same root.
The low two bits of the leaf index select a child at each level. Its remaining
bits must be zero at the end of the path. The nullifier uses the same index,
key and note commitment. The balance circuit and the four commitments
share all 256 private amount bits. A rank-one equation multiplies the
difference of two public nullifier limbs by its inverse and requires one.
The verifier selects the limb and coefficient from the header and pins the
asset used by all commitments to its public limbs.

The ledger still checks spent status, pending locks, the authenticated leaf
count, deposits and output installation. The small `w2` workload does not
provide this opening proof. The [Pool5 transition](../Aurora/Protocol/Pool5.lean)
uses depth 16. Smaller depths describe different checkpoints for testing.

For depth `d`, the statement uses `771046 + 80898*d` rows and
`770880 + 78850*d` wires. A permutation contributes 38,400 rows. At depth
four, the 28 permutations plus the other constraints require 1,094,638 rows.
The typed API supports 2,097,082 rows or wires, 536,870,912 statement words
and at most 1,920,392 proof bytes at 256 queries. These large statements
exceed the file-oriented transport limits above.

Run the native benchmark on Linux with a depth from 1 through 16. It uses
public test data and a deterministic benchmark salt. It times the byte prover
and verifier separately and checks rejection of trailing bytes.

```sh
lake build aurora-bench
ulimit -s 524288
.lake/build/bin/aurora-bench --joinsplit 4
```

One Linux run at depth four and 256 queries per stage produced a
1,052,968-byte proof. Proving took 2,690.13 s and verification took
175.86 s. These timings exclude circuit and witness construction. The
verifier accepted the proof and rejected an appended byte. The stack
setting above reproduces that run.

The accepted-bytes theorem retains the proof system's explicit failure
set and reference-distribution bound, including the proximity term. At the
larger dimensions the first-stage companion-mask charge in the
[Mathlib analysis](../soundness/AuroraSoundness/ExecWhirSoundness.lean)
is bounded by 2⁻¹⁵¹ for 13–18 remaining variables and by 2⁻¹⁶³ through 12.

## Differential checks

```sh
python3 tools/check_circuit384.py --bin-dir .lake/build/bin
```

The test generates sparse circuits, evaluates the gates independently in
Python, and compares the masked cubic and product messages to the proof.
It reconstructs the salted commitment, the batched linear weights, each
WHIR sumcheck, and the shifted Reed–Solomon rows using direct multilinear
evaluation. It derives each stage's query indices only after absorbing
the folded root and the out-of-domain answer.

The suite checks Lean and C rejection for changed public data, malformed
lengths, swapped query positions, and altered proof fields. The default run
also tests every single-bit change and every truncation of one proof per
circuit and profile in C, a second time under the address and undefined
behaviour sanitizers. `--quick` skips those two exhaustive loops. Use `--seed N`
to select another reproducible test set.

The other modes compare the two verifiers on the same honest and modified
proofs. Every bit is flipped in a proof up to 64 KiB. Larger proofs are
sampled at an odd stride giving at least 20,000 flips.

| Option | Statements |
| --- | --- |
| `--profiles` | One five-row circuit at each `logQueries` from 0 to 8 |
| `--workloads` | The five shipped workloads at both profiles, the [proof book](../Aurora/Lithium/ZkBook/Constraints.lean) included |
| `--boundary` | 16,384 wires, 16,384 public inputs, 8,193 rows and 16 WHIR folds |
| `--large` | A 300-row circuit, then the maximum of 16,384 wires and 16,384 rows |
| `--stack` | No proof: GCC frame sizes, the call-graph bound and buffer sizes |

To exercise a particular proof with the compiled Lean verifier alone, use the
command below. The verifier first accepts the original file, then flips bits
in memory and requires rejection: every bit of a proof up to 8 KiB, about
eight thousand evenly spaced bits of a larger one.

```sh
.lake/build/bin/aurora-verify --tamper-suite --dynamic-stmt circuit.bin --proof proof.aprof
```
