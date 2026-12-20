# Compile a verifier from a statement

Run these commands from the project root on a Linux build host.

```sh
lake build aurora-compile
bin=.lake/build/bin/aurora-compile
"$bin" --stmt tools/fixtures/compile-word.json --target wasm --out-dir build/word
"$bin" --stmt tools/fixtures/compile-guarded.json --target c99 --out-dir build/loop
"$bin" --stmt tools/fixtures/compile-bound.json --target evm-cancun --out-dir build/opening
"$bin" --stmt tools/fixtures/compile-gf192.json --target evm-eip8288 --out-dir build/field
```

With a compiled CLI and Node available, run
`python3 -B tools/check_compile_statements.py` to exercise the examples,
compare circuit encodings and check malformed inputs.

## Word programs

The [three-input example](../tools/fixtures/compile-word.json) checks
`a*b + 7*a = c`. It accepts `[3,4,33]` and rejects `[3,4,34]`.
`arity` declares the number of input words, including unused positions.
`ops` is a JSON array. Each entry starts with the name of a verifier
operation. All integer operands are unsigned decimal JSON numbers.

| Operation | Effect |
| --- | --- |
| `["loadInput", i]` | Append input `i` |
| `["loadConst", k]` | Append a 64-bit literal |
| `["negWire", i]` | Append the additive inverse of wire `i` |
| `["scaleWire", k, i]` | Append literal `k` times wire `i` |
| `["addWires", i, j]` | Append the sum |
| `["subWires", i, j]` | Append wire `i` minus wire `j` |
| `["mulWires", i, j]` | Append the product |
| `["assertZero", i]` | Require wire `i` to be zero without allocating a wire |

Inputs and wires are separate zero-based indices. All arguments of a wire
operation must already exist. The input format accepts at most 4,096 inputs,
65,536 instructions and 4 MiB of JSON. Individual targets have further size
and resource constraints. For example, the Wasm emitter checks the engine's
parameter and local limits before writing files.

Optional `maxDeg` and `width` set the degree cap and frontier limit, defaulting
to 2 and 6. The arena shares common subexpressions before selecting cuts.
The reported mask indexes that graph. A search failure stops compilation.
A placement certifies a legal graph under the requested cap. It does not
change the arithmetic ring.

Ordinary C99, Wasm, sBPF and RTL word operations wrap at 64 bits. Cancun
interprets the same source in modular arithmetic. `modulusP` selects an
explicit Cancun modulus in the open interval (1, 2²⁵⁶). The parser checks
the range only. Supply a prime for field semantics.

## Guarded loops

Instead of `ops`, provide `"guardedLoop": [steps, yes, no]` with arity 3.
The inputs are the initial value, selector and output claim. The selector
must be 0 or 1. Every iteration adds `yes` for selector 1 or `no` for selector
0. The [four-step example](../tools/fixtures/compile-guarded.json) accepts
`[1,1,29]` and `[1,0,397]`. The selector does not change during the loop.
The step count can range from 0 through 65,536.

## Shell-bound programs

The [opening example](../tools/fixtures/compile-bound.json) checks a product
and an affine relation on the four limbs of a Merkle-authenticated leaf.
The public statement supplies an independent expected root. The untrusted proof
contains the leaf and one right sibling. Their values are supplied to the
compiled program at execution time. Substituting a different root changes the
statement. A caller must authenticate its public inputs.

Add all four fields below to a word program with `ops`. Supply no runtime
word values in the program description.

| Field | Meaning |
| --- | --- |
| `pubWords` | Public vector length in 64-bit words |
| `proofWords` | Proof vector length in 64-bit words |
| `shell` | Ordered absorption, challenge and opening operations |
| `sources` | Exactly `arity` entries, one for each `loadInput` slot |

The two input banks together may contain at most 65,536 words. The
compiler also limits the transcript and the total number of words supplied
to challenge squeezes to 65,536 each, including repeated absorptions. These
are admission limits. The machine may impose tighter limits on code size
and scratch space.

The shell accepts the following operations.

- `["absorbPublicSlice", start, count]` and
  `["absorbProofSlice", start, count]` read contiguous words in the selected bank.
- `["squeezeChallenge256", tag]` appends a 64-bit tag and derives a full
  Keccak-256 challenge from the framed transcript.
- `["verifyMerkle256Dyn", leaf, root, siblings, directions]` reads offsets
  in words. The expected root comes from the public bank. The leaf and
  contiguous siblings come from the proof bank. Each digest occupies four
  words. Directions are at most 64 JSON Booleans in leaf-to-root order.
  A true direction places that sibling on the right.

Source indices are zero-based. `["authenticatedCalldata", i]` refers to a
public word covered by an absorbed slice. `["verifiedMerkleLeaf", i, j]`
selects limb `j` of opening `i`. `["squeezedChallengeLimb", i, j]` selects
one limb of challenge `i`. Limb indices lie in 0 through 3. The full
`["squeezedChallenge", i]` is available for Cancun. A single limb cannot
stand in for a full challenge.

## Sparse binary-field circuits

The compiler also accepts the [existing circuit statement](CIRCUIT_APRF.md)
in JSON or binary form. Use a `.json` suffix for JSON. The public inputs,
offsets and sparse coefficients retain all three field limbs. The statement's
closed boundary or Merkle checks run during admission. Invalid statements
fail before generation. For runtime proof openings use a shell-bound program.

The [field example](../tools/fixtures/compile-gf192.json) checks
`(Z² * w₀) * w₁ = 6Z²`. Inputs `[3,0,0]` and `[2,0,0]` satisfy this row.
The generated EIP-8288 verifier takes the assignment in private wire order.
It verifies the clear assignment and requires a VM with the binary-field
extension. Use the proving commands in the circuit guide for an APRF proof.
