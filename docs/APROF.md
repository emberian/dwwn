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

Regenerate old statements and proofs after an upgrade: the statement header
now carries the query budget and has a new magic word. Word-oriented
leaf hashes absorb the leaf delimiter into the first capacity lane at
finalization. Internal-node compression and standard byte-oriented
Keccak hashes are unchanged.

## Shipped workloads

Five workloads are statements of the same circuit proof. There is no second
proof format, and verification does not run the prover.

```sh
lake build aurora-prove aurora-verify Aurora.Exec.AprofContract
.lake/build/bin/aurora-prove --all-workloads --out-dir build/proofs
.lake/build/bin/aurora-verify --workload-dir build/proofs
.lake/build/bin/aurora-verify --tamper-suite --workload-dir build/proofs
python3 tools/check_circuit384.py --workloads
```

The prover writes `NAME.stmt.bin` and `NAME.aprf` with a fresh salt for each
workload. The last command compares Lean with the generated C on a Linux host.

* **w1** runs a chain of three RV64 XORI instructions, each committing its
  result before the next consumes it.
* **w2** spends two Pool5 notes and appends two commitments at the
  authenticated leaf count.
* **w3** computes a 32-entry signed integer dot, compares the bucketed result,
  rounds the scaled value to even and checks a Freivalds projection.
* **factor** proves knowledge of two private factors with a public product
  and sum.
* **book** proves a [rooted goal](../Aurora/Lithium/ZkBook/Sample.lean): a
  conversion over a partly hidden arena, a refutation of a public formula and
  a derivation that joins them. `aurora-verify --workload-dir` also checks its
  proof against the statement computed from the goal.

The first three are deterministic programs on public cells. A receiver
program compiles to its statement in
[WorkloadStatements.lean](../Aurora/Exec/WorkloadStatements.lean), where
`receiverCase_proves` covers every execution, salt and profile.
