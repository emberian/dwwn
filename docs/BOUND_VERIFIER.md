# Running a shell-bound verifier

Import `Aurora.Target.BoundKernels` for mounted execution or
`Aurora.Target.BoundReceiver` for interpretation alone. Both use the
`Aurora.Target.ChainPackage` namespace.

## Select the input contract

Use [`--stmt`](COMPILE_STATEMENTS.md) to compile a file. An opening program
fixes the *shape* of two banks. Each call supplies both banks. A public
root is part of the statement and must come from the application. Allowing a
prover to choose an unchecked root would let it authenticate its own data.

The instruction packet starts with the public and proof word counts, then
the two banks. Encode each word as eight little-endian bytes. The sBPF
instruction wrapper adds its own ABI framing. Both mounted programs check
packet layout and execute the Merkle and transcript operations themselves.

- `.authenticatedCalldata i` reads a public word covered by an explicit
  `.absorbPublicSlice`.
- `.verifiedMerkleLeaf i j` selects lane `j` of a verified opening. The
  root comes from the public bank, the leaf and siblings from the proof.
- Each squeeze appends its tag before hashing the framed transcript with
  Keccak-256. All four digest limbs join the next transcript.
  `.squeezedChallenge i` converts the full little-endian digest to a Cancun
  residue. For 64-bit arithmetic, select explicit
  `.squeezedChallengeLimb i j` sources. Digest width alone gives no entropy
  guarantee for a caller-chosen transcript.

The raw arithmetic kernel has a different ABI. It accepts both
`[7,11,77,76]` and `[1,2,2,13]`. The bound program below rejects the second
leaf under the first root, even though its arithmetic is valid.

```lean
import Aurora.Target.BoundKernels
open Aurora.Core.Syntax Aurora.Target.Receiver Aurora.Target.ChainPackage

def verify (root leaf : Hash256) : Option Bool :=
  runBoundCancun (digestLanes root) (demoProofWords leaf)
    (openedProductFold 3 5) 1000000

def root : Hash256 := defaultCompress256 ⟨7,11,77,76⟩ demoSib0
#eval verify root ⟨7,11,77,76⟩  -- some true
#eval verify root ⟨1,2,2,13⟩    -- some false
#eval verify (defaultCompress256 ⟨8,11,88,79⟩ demoSib0) ⟨8,11,88,79⟩ -- some true
```

`none` denotes compilation or execution failure. `some false` is a verifier
rejection. `evalTwoStratumBound` is the source interpreter. Its resolution
does not run before mounted execution.

## Compile and replay

Run on a configured Linux build host from the project root.

```sh
lake exe aurora-compile --self-test --target evm-cancun --out-dir build/verifier
uv run --python 3.12 tools/check_cancun_evm.py build/verifier/aurora_verifier_cancun.evm.bin
uv run --python 3.12 tools/check_cancun_programs.py emit | lake env lean --stdin > build/verifier/programs.txt
uv run --python 3.12 tools/check_cancun_programs.py check < build/verifier/programs.txt
python3 tools/check_compile_statements.py
uv run --python 3.12 tools/check_bound_programs.py emit build/openings
uv run --python 3.12 tools/check_bound_programs.py check build/openings
python3 tools/check_sbpf_programs.py | lake env lean --stdin
python3 tools/test_aurora_superopt.py
python3 tools/aurora_superopt.py
```

The four-word Cancun runtime checks `CALLVALUE == 0` before reading its
inputs. It is 118 bytes. Direct execution uses 220 gas for a returned word
one and 207 for an empty arithmetic revert. These figures exclude deployment
and transaction charges. `StackSched.successGas` accounts for scratch memory
expansion as well as the successful instruction path.

The scheduler shares arithmetic wires with multiple consumers in scratch
memory from byte 128. It can regenerate small constants and input loads or
use `DUP1` for two identical operands. `StackSched.runtime_linear` bounds
the bytes before the EIP-170 check by `94 + 37 * arity + 204 * prog.length`.
A test that feeds each result into both an addition and a multiplication
uses 285 bytes at depth 8 and 2,749 at depth 96. `compileEvmStack` returns
`none` when the checked schedule exceeds the code or stack budget.

For sBPF, `compileVProgLiveSlots_total` gives sufficient bounds of at most
4,096 inputs, live width below 512 words and `8 * ops.length + 5 ≤ 1400000`.
The raw ABI passes the input word count in r2, saturated at 4,097. Three register slots precede stack spills.
The 1,029-operation test stays in registers. For C99, WAT and Wasm binary
rendering construct a `NativeVerifier` with `NativeVerifier.check arity ops`.
The arity remains explicit even when a parameter is unused. Scope checking
does not imply a particular host engine accepts the parameter count.

For a bound sBPF statement, use `aurora_bound_verifier.so` with the
instruction packet. Its text is `aurora_bound_verifier.sbpf.bin` and
uses Agave status 0 on acceptance. The raw arithmetic image
`aurora_verifier.sbpf.bin` expects a pointer and a word count and returns
1 on acceptance. Keep these calling conventions separate.

## Consume cut search results

Use `searchMinBackendCostCuts dag cap width commitOutputs spec` from
`Aurora.Rewrite.CutSearch`. Match `.verifiedCandidate mask cert` for the
mask, replay, output coverage and width proofs. On `.unknown reason` no
mask is available. Retry `.widthExceeded` with a larger width.

The degree bound applies to both the raw gate and the outgoing wire.
`checkCutFeasible` checks this bound, scope, graph identity and polarity.
Legalizing an uncut graph can require additional commitments.
`checkCutAssign` additionally checks cost dominance when the consumer
requires a directed rewrite.

Access `cert.rbrDelta` for the extra error budget. Its numerator is
`max(0, degreeAfter − degreeBefore)` and its denominator is
`2 ^ spec.challengeBits`. A decrease gives no credit against later rounds.

Import `Aurora.Rewrite.CutLowering` to lower the checked graph to Core.
`Lower.inputs` takes separate algebraic and Boolean environments. A mux
selector has Core type `.bool`, even when it shares a numeric index with
an algebraic input. Repeated references share one port. The theorem
`lowerCutAssign_all_inputs` covers arbitrary well-typed caller environments.
For example, selecting between 10 and 20 can produce only 10 or 20.

For the selected backend, price takes priority over cell count.
For example, the TensorZoda prices on `tensorTradeoff` are 101 for
one commitment and 73 for three commitments. The cheaper plan wins.
`searchMinBackendCostCuts_optimal` in `Aurora.Rewrite.CutOptimal` compares
the winning plan with every feasible mask satisfying the output policy.
