# APRF proofs

## Circuit statements

For new proofs, use the [circuit profile](CIRCUIT_APRF.md). The verifier
takes the public circuit, its inputs and the proof. Changing the prover’s
salt leaves the statement unchanged. Supply a statement from a trusted
source. Keep the witness file private.

```sh
lake build aurora-prove aurora-verify
bin=.lake/build/bin
"$bin/aurora-prove" --dynamic-stmt circuit.bin --dynamic-wit witness.bin --out circuit.aprof --emit-c99 verifier.c
"$bin/aurora-verify" --dynamic-stmt circuit.bin --proof circuit.aprof
gcc -std=c99 -O2 -Wall -Werror -DAURORA_APROF_MAIN verifier.c -o verify
./verify --dynamic-stmt circuit.bin --proof circuit.aprof
```

For embedding, compile the generated C without `AURORA_APROF_MAIN` and
call the binary circuit verifier. The lengths count bytes. Zero means
acceptance. Treat every other return value as rejection.

```c
int aurora_verify_circuit384(const uint8_t *stmt, size_t stmtlen,
                             const uint8_t *proof, size_t prooflen);
```

For a reentrant call, include the generated translation unit and pass a
distinct `AuroraCircuit384Scratch` as the last argument to
`aurora_verify_circuit384_with_scratch`. The scratch memory must not
overlap either byte buffer. The four-argument convenience function uses
thread-local storage where supported and static storage otherwise.

Both drivers accept only circuit proofs with `--dynamic-stmt`. The C
driver reads the binary statement. To convert a JSON statement, use
`aurora-prove --dynamic-stmt circuit.json --emit-stmt circuit.bin`.

Regenerate old test vectors after upgrading the leaf hash. Word-oriented
leaf hashes absorb the leaf delimiter into the first capacity lane at
finalization. Internal-node compression and standard byte-oriented
Keccak hashes are unchanged.

## Historical conformance vectors

The two commands exercise three closed statements with three parameter sets.
They use deterministic data, including masks and seed material. Keep private
witnesses out of these profiles. The receiver's `.hid` policy checks do not
turn a publicly reproducible fixture into a private execution.

```sh
lake build aurora-prove aurora-verify Aurora.Exec.AprofContract
.lake/build/bin/aurora-prove --all-workloads --out-dir build/proofs --emit-c99 build/verifier.c
.lake/build/bin/aurora-verify build/proofs/*.aprof
.lake/build/bin/aurora-verify --tamper-suite build/proofs
python3 tools/check_aprof.py build/proofs build/verifier.c --lean .lake/build/bin/aurora-verify
```

Run the last command on a Linux x86 machine with GCC and PCLMUL.
The generated C exports `aurora_verify_aprof(buf,len)`. Zero means acceptance.
Define `AURORA_APROF_MAIN` to enable a file-reading driver. The verifier itself
requires no heap or system calls.

### Fixture wire format

All integers are little endian. The five leading bytes are `41 50 52 46 01`.
Every frame contains an unsigned 8-bit tag, a 16-bit payload length in bytes,
then exactly that many bytes. Every frame occurs once in order. No trailing data
is allowed. The receiver requires fewer than 46080 bytes.

| Tag | Payload | Bytes |
| --- | --- | ---: |
| 1 | Workload number, backend number | 2 |
| 2 | Digest of the profile IDs and executed trace | 32 |
| 3 | Backend root | 32 |
| 4 | Claim, constant, quadratic and cubic coefficients | 96 |
| 5 | SealC mask, cross term and masked point | 72 |
| 6 | Backend opening | variable |
| 7 | Hash of the tagged receiver envelope | 32 |

Regenerate closed fixtures after this change to frame 7. It commits to the
backend family and variant, assumption, extractor, secrecy label, VOLE
verdict, challenge width, layout, optional lattice parameters, and the
statement and payload digests. The payload preimage contains a domain word,
the four root words and three length-delimited sections in order — opening,
sumcheck round and SealC mask. The C generator derives each fixture's
parameter prefix from the same Lean serializer. The C verifier recomputes
both digests using the supplied proof fields. This change only affects the
closed fixture profile.

The sumcheck takes the product of two affine lines. At zero the inputs
are the even and odd 16-bucket contractions of the trace. At one the
inputs are the first three words of the statement and commitment hashes.
The cubic coefficient is zero in this profile. The verifier reconstructs
the linear coefficient and checks the product at a duplex challenge.

* **W1** runs a chain of three RV64 XORI instructions. Each instruction
  commits its result before the next consumes it. The receiver verifies
  three characteristic-two addition constraints.
* **W2** spends two Pool5 notes and appends two commitments at the
  authenticated leaf count. Each of the 16 levels hashes the seven-byte
  `DRGQN5K` prefix and four 32-byte children in one Keccak-256 block, as in
  the Ethereum Pool5 wallet. Aurora uses its own note and nullifier formats.
  The trace includes the original root, indexed nullifiers, output commitments
  and both totals. The fixture checks the updated root and verifies that a
  seven-day reclaim and a JoinSplit exclude each other in either order.
  The ledger adapter must authenticate the initial root and count, back
  public deposits and settle withdrawals and fees atomically with the update.
* **W3** computes a 32-entry signed integer dot, compares the bucketed
  result, rounds the scaled value to even and checks a two-column
  Freivalds projection. The trace records the masked scale.

### Fixture opening profiles

**M1** interleaves 16 polynomials with eight coefficients each over a
common 16-point subfield domain. Each authenticated row contains all 16
symbols. The payload has a query index, two adjacent rows, three shared
siblings, eight folded
coefficients and one evaluation. The C evaluator computes each 16-coefficient block at
`r`, checks all eight folded coefficients, then evaluates their polynomial
at `r^16`. It regenerates each leaf and retains a Merkle frontier. Both
queried rows must agree with the folded polynomial. The two queries and
256-bit root are fixture parameters.

**M2** uses the ring modulo 65537 and X⁴ + 1. Each trace word selects
one column by position and value. The payload is two target ring elements
followed by one box-masked response element per trace word. Rank two times
degree four is below the default admission threshold in FoldCore.

**M3** expands seeds with domain-separated Keccak leaf hashes. Two
coefficients and the three IT-MAC tags authenticate the two contracted
inputs and their product. The envelope has no Merkle path.

The fixture verifier in Lean selects a closed statement by ID, regenerates its
transcript, compares the complete encoding and evaluates the shell and
wire constraints. The C verifier parses and checks these fields with
separate arithmetic. Keep fixture replay separate from dynamic statement
verification. No concrete hiding, knowledge extraction, or production
security level follows from these tests.
