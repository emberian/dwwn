# Circuit APRF verification report

20 December 2026 · Brick 1, round 2 · Lean 4.37.1

**Verdict.** The circuit prover and witness-free verifier work end to end.
The implementation proves completeness and accounts for extraction failures.
The four-query profile measured here does not establish 128-bit end-to-end security.
The full concrete dependency closure also fails the strict no-choice check.
Use this as a conformance and proof-development profile.

**Since this report (21 December).** The shipped profile opens 256 rows per
stage and the four-query one is kept for tests. The query budget is a word of
the statement. The nine fixed workload replays were replaced by four
statements of this proof system. The C receiver follows the statement's
budget. The validation table below records the 20 December four-query run.
Current sizes and options are in the CLI guide.

See the [CLI guide](CIRCUIT_APRF.md) for the JSON example, binary format and
standalone C99 invocation.

## What changed

| Area | Implementation and evidence |
| --- | --- |
| Public statement | `CircuitDynamicStatement` fixes sparse gates, public inputs, wire count and supported shell checks. `ValidCircuitWitness` checks the exact arity and every row. `valid_change_salt` is independent of the commitment, mode and salt. |
| Commitment and query order | The prover materializes the wire and mask bank once, commits the interleaved code on a shifted additive coset and absorbs the 384-bit root before separation. The receiver replays the masked cubic and checks a batch of six linear constraints on that same bank. |
| WHIR | Every stage fixes the new root before the out-of-domain point, then fixes the answer before the four distinct query positions. The receiver checks the Steiner frontier, folds the authenticated symbols and carries the resulting constraints forward. It checks the final constant directly. |
| Extraction | The prefix records both compression calls and row preimages. `extractCircuitWitness384` reconstructs the table from this prefix at the announced root, then extracts the declared number of private wires. It never reads the witness or the prover’s later responses. |
| Duplex | `CircuitFS.step_eq_runDuplex` connects the six returned lanes and exact length-delimited frame to the proof model. Final leaf blocks use a capacity marker at both Merkle widths. The byte-oriented standard hash functions keep their original padding. |
| Runtime | The CLI uses the indexed byte reader, incremental sender, shared table materialization and the 384-bit opening path. The older dynamic contraction interface and its derivation switch were removed. The nine fixed workloads still exercise their separate conformance format. |

The statement accepts boundary equality and 256-bit Merkle inclusion checks.
It rejects unsupported shell operations. Receiver compilation uses the
product-wire arity. The public compiler contract is in
[AprofContract.lean](../Aurora/Exec/AprofContract.lean).
In a separately maintained Solana target, `AgaveAprofProtocol` still defines
an older plaintext transport. The circuit commands and the generated C
circuit entry point do not call that target.

## What Lean establishes

* [CircuitDynamic](../Aurora/Exec/CircuitDynamic.lean) proves
  `proveCircuitDynamic384_complete` for every satisfying assignment and
  every salt. The prover checks the public relation, then constructs the
  opening without a verifier-success filter. `CircuitWire` proves a
  round trip for those bytes and a maximum encoded length of 1,190,088 bytes
  at 256 rows per stage and 20,808 at four. The receiver rejects proofs of
  2,097,152 bytes or more.
* [WitnessFreeReceiver](../Aurora/Exec/WitnessFreeReceiver.lean) connects
  proof production and verification to the actual CLI byte APIs.
  The translated ideal pads preserve the cubic messages, blinded opening,
  product coefficients and both responses at fixed public coins.
  The proof does not establish a distribution on expanded salts realizing
  that bijection, or hiding of the joint view with the root and all queried rows.
* [CircuitExtraction](../Aurora/Exec/CircuitExtraction.lean) establishes
  exact wire recovery on honest logs or two distinct observed inputs with the
  same digest. The reconstructed witness uses an arbitrary zero salt because
  the relation concerns the wires. The decoded table retains the actual
  padding. Re-encoding checks joint row agreement, with missing rows counted
  as errors. Recovery within the radius is proved when a complete aligned
  interpolation block remains. Success of the fallback for every scattered
  error pattern remains open.
* [CircuitKnowledgeWire](../Aurora/Exec/CircuitKnowledgeWire.lean) proves
  `verifyCircuitBytes384_cover`. Acceptance yields a valid extracted
  assignment, an algebraic exception or a recursive opening exception.
  This covers missing decoder output, explicit collision evidence,
  sumcheck hits and propagated false constraints. It identifies events
  without assigning random-oracle probabilities to deterministic executions.

## Reading the error budget

For depth `d`, the interactive error charge before the PCS term is
`(d + 3d + 2 + 5) / 2^192`. The four terms come from separation, masked
cubic rounds, the product response, and batching. The proof uses the
concrete field cancellation law and a prefix-indexed knowledge ghost.
The sender may adapt to earlier draws.

At each of four equally sized strata the sampler uses a full 64-bit word.
If a candidate agrees at at most 5/8 of all positions, the independent
four-hit bound is `(5/8)^4 = 625/4096`. The count does not assume a 5/8
cap in each individual stratum. `CircuitProximity` also gives a tighter
bound from the observed prefix and independent resampling. Both forms
retain explicit charges for sampling bias, unmatched rows, high
agreement and incorrect constraints on the next candidate.

[CircuitSecurity](../Aurora/Exec/CircuitSecurity.lean) distinguishes three
uses of that calculation.

1. `verified_branch384` identifies the actual accepting tape and counts the
   exceptional set for a fixed strategy under the reference experiment.
2. `measured_wire_bound384` and `measured_extraction384` carry the observed
   distribution through the comparison. They charge excess tape density
   and public replay mismatches. These terms can be large. For example a
   single fixed proof selects one tape among at least `2^384` possibilities.
   At `Q = 2^64`, even `340 Q²` times its reference mass is tiny compared
   with a point mass of one. The theorem `single_proof_replay_cost` shows
   that any such singleton spends at least 1/2 of replay cost, so it cannot
   establish the small transfer allowance.
3. `verifyCircuitDynamic384_knowledge` is conditional on the displayed
   transfer budget. The calculator uses a state-restoration multiplier of
   `340 Q²` and separate `6500 Q³ / 2^b` allowances for 512 and 384 bits.
   These are targets for a reduction. No theorem here derives such a
   transfer for arbitrary quantum provers or proves a measurement and
   disturbance bound for the entire log.
4. [CircuitRom](../Aurora/Exec/CircuitRom.lean) removes the transfer premise
   for a classical adversary, for the circuit rounds only. The replies at the
   separation, cubic, line and batching addresses are modelled as a lazily
   sampled random function of the statement and the public messages so far.
   An adversary makes any number of adaptive queries and then names the WHIR
   stages. `circuit_rounds_rom_knowledge` bounds the fraction of reply tapes
   with an accepted branch whose commitment-time log does not extract a valid
   witness by `max d 5 / 2^192` per query plus the fraction with a WHIR loss
   (a passing stage list for a linear claim that is false on the extracted
   table). At `d = 12` and `2^64` queries the first term is `3 / 2^126`.
   The WHIR term is not bounded there: the challenges drawn inside the stages
   are still computed by the concrete duplex. Chaining-digest collisions and
   a statement chosen after seeing replies are outside that model.

The two width allowances together are below `2^-128` at `Q = 2^64`.
The four-query worst-case charge alone exceeds one after amplification,
even at `Q = 1`. A production profile needs a justified query schedule,
a quantitative recursive proximity reduction and a matching oracle
experiment. The nominal error formula cannot certify the shipped schedule.

## Validation results

| Linux check | Result |
| --- | --- |
| Sparse circuits | Four shapes, including empty and non-power-of-two rows. Two salts per statement. Python independently reconstructed the masked messages, linear weights, shifted roots, OOD answers, indices and sibling frontiers. |
| Differential corruption | C rejected 171,520 one-bit mutations and 21,440 truncations. Both verifiers rejected the same 41,216 flips of a 5,152-byte proof, a subset of the C total. They also agreed on 255 targeted negative cases. |
| Boundary | 4,096 private wires, 4,096 public inputs, 2,049 rows, 14 WHIR folds. Both accepted the 11,880-byte proof and rejected its tested modifications. |
| Prefix decoder | Eleven table cases including 16,384 field elements. At 64 and 128 rows, the tested erasure limits were 24 and 48. One more erasure, a missing parent log or the wrong root caused refusal. |
| Conformance vectors | All nine fixtures passed. Lean rejected 63 frame-tag and 63 payload changes. C rejected 59,744 flips per tested configuration. |
| C portability | GCC 14 and Clang 19 freestanding links had no unresolved symbols. GCC call-graph bounds reached 2,400 bytes for circuit verification and 2,696 bytes for fixtures. The reentrant API takes caller-provided scratch space, which is separate from the stack. |
| Proof dependency tests | The unmodified interactive replay theorem compiled. Independently omitting the zerocheck or the WHIR check broke the same proof. The tests assemble the isolated source in memory. |
| Focused audit | The statement ratchet checked 32 earlier circuit theorems with zero final findings. Kernel replay checked 179 proofs with zero P0/P1 findings and 53 P2 advisories, comprising 46 direct-premise coverage flags and seven duplication notices. The focused verifier mutation pass refuted one of five variants and left four inconclusive. |

The standard scoped linter passed on a 169-module proof snapshot with 3,834
user theorems. A second check with refreshed fixture dependencies and C
emitter passed on 158 modules with 3,747 user theorems. These runs overlap.
Standard lint permits the usual Lean proposition axioms. Its result does
not certify zero transitive `Classical.choice`. A strict scan passed 608
selected exports of `WordDuplex`, `QromDuplex`, `Binary64` and
`GF64Inverse`. The broader QROM namespace includes seven choice-dependent
native hash examples and helpers. The Circuit384 namespace scan through
`AprofContract` before the singleton cost regression found 287 of 817 exports
depending on choice. Paths include
native word operations in Keccak and field arithmetic, a GF64 multiplication
proof, and well-founded recursion in the Steiner traversal.

Checks used staged Linux modules and warm dependencies while the shared
repository was changing. The all-bit Lean run used a freshly linked verifier
with those objects. There was no successful clean whole-repository build
and lint run for this snapshot. Whole-project lint stopped loading an
unavailable `Aurora.Core.ScopedFoldEngine` build artifact. The focused ratchet compares a
mid-build snapshot of the new statements. Its scope excludes retired APIs.

## Reproduce on a Linux build host

```sh
lake build Aurora.Exec.AprofContract Aurora.Exec.EmitC99AprofVerifier aurora-prove aurora-verify aurora-lint
lake env .lake/build/bin/aurora-lint --modules Aurora.Exec.AprofContract Aurora.Exec.EmitC99AprofVerifier
lake env .lake/build/bin/aurora-lint --no-choice --namespace Aurora.Exec.Circuit384 Aurora.Exec.AprofContract
lake env python3 tools/check_circuit384_mutations.py .
lake env lean --run tools/CheckCircuitExtraction.lean
python3 tools/check_circuit384.py
python3 tools/check_circuit384.py --profiles
python3 tools/check_circuit384.py --workloads
python3 tools/check_circuit384.py --boundary
```

Run the strict command independently when automating these checks. It returns
failure until the concrete choice dependencies are eliminated.
