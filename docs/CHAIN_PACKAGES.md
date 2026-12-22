# Chain packages

Run the compiler on Linux from the project root. The outputs below are raw binary files.

```sh
lake build Aurora.Target.ChainPackage aurora-compile
lake exe aurora-compile --self-test --target sbpfv3-elf --out-dir build/chain
lake exe aurora-compile --target evm-deploy --demo-portal --out-dir build/chain
```

## Solana vault

`aurora_bonsai_vault.so` expects eight distinct accounts in the order below.
The program walks the aligned v1 records using r7, saving each address
in the stack frame. It rejects a duplicate before reading its length.
Instruction data can begin well beyond byte 32,767.

| Index | Account | Requirements |
|---|---|---|
| 0 | Vault state | Writable and owned by this program. Must also sign initialization and claim changes. |
| 1 | Owner | Signs every request. |
| 2 | Token authority PDA | Derived from the state public key and a one-byte bump. |
| 3 | Source | Writable on settlement. Token-2022 account controlled by account 6. |
| 4 | Mint | Initialized Token-2022 mint with matching decimals. |
| 5 | Destination | Writable on settlement. Token-2022 account owned by the recovery party. |
| 6 | Multisig | Initialized Token-2022 2-of-3, in order PDA, owner, recovery key. |
| 7 | Token program | Executable SPL Token-2022 program. |

Create the state with a new signing keypair using the System Program.
The token PDA is a separate address. The implementation accepts the base
Token-2022 account sizes of 165, 82 and 355 bytes for token accounts, mint
and multisig respectively. It does not handle extensions with larger records.

All instruction words are little-endian u64s. Keys and digests occupy 32 raw
bytes each unless otherwise indicated. The first word is the operation tag.

| Tag | Length | Fields after the tag |
|---|---:|---|
| 0 initialize | 144 | Bump, vault ID, mandate digest, portfolio digest, salt, 24-byte expected claim |
| 1 settle | 112 | Positive amount, decimals, old root, proposed portfolio digest, 24-byte expected claim |
| 2 upload | 528 | Zero-based chunk number and exactly 512 bytes |
| 3 pin claim | 32 | 24-byte expected claim for the next statement |

Initialization requires an all-zero state, the owner signature and the
state signature. It verifies the derived PDA and the distinct multisig keys,
stores the keys and asset accounts, computes `commitBonsaiVault` and sets
the version to 1. Reinitialization fails. Claim changes require both signatures
and clear the upload mask. The signed owner may overwrite uploaded chunks.

| State offset | Contents |
|---:|---|
| 0, 8, 16 | Version, bump, vault ID |
| 24, 32, 40 | MMR cursor, spent bitmap, epoch |
| 48, 80, 112 | PDA, owner, recovery key |
| 144, 176, 208, 240 | Mandate digest, portfolio digest, salt, committed vault root |
| 272, 304, 336, 368 | Source, mint, destination and multisig addresses |
| 400, 424 | Three claim words and upload mask |
| 512 | Start of the staged proof |

**Choose the verification profile at account creation.**

- A 2,560-byte state requires chunks 0–3. Upload the 1,812-byte gentle
  WHIR APRF v1 proof, followed by 236 zero bytes. The signed statement
  covers amount, decimals, old root and proposed portfolio. The expected
  claim is pinned independently of the uploaded bytes. The verifier checks
  the GF(2¹⁹²) contraction, compressed sumcheck, SealC response and authenticated
  opening in the VM. The two parity contractions are public.
- A 3,584-byte state additionally requires chunks 4 and 5. They contain
  a 120-byte Scaled384 public statement, a 784-byte terminal opening and
  120 zero bytes. The new portfolio digest must equal Keccak-256 of those
  same 120 public bytes. A shorter upload cannot select the base profile.
  This terminal stage reveals all four table entries.

The claim and proof generator is a test fixture with deterministic default
cells and salt. The arithmetic proof authenticates the indicated contraction.
The mandate is committed as a digest. The token program enforces transfer
authority. This example does not evaluate a lending or portfolio-risk policy.

On successful verification the program invokes `TransferChecked` with the
owner signature and PDA signer seeds. Only after successful CPI does it
advance the epoch and cursor by one, store the portfolio and root, and clear
the upload mask. It rejects counter overflow. Staged bytes remain in the
account and must all be uploaded again before reuse. The owner and recovery
key can also authorize a token transfer independently of this program.

The outer EXIT returns 0 on success. Missing signatures return `8 << 32`,
bad accounts, incomplete staging or stale pins return `4 << 32`, and failed
proof checks return 1. A failed CPI aborts the transaction. Request sufficient
compute units for the selected profile. The signed gate requests 1,400,000.

### What the proofs cover

`compileVaultElf` uses the checked live-slot plan and reserves caller stack
space. `compileBonsaiVault` reloads the actual strict ELF image, checks the
instruction stream and verifies account isolation of the linked proof code.
The mounted proofs cover entry, custody, commitments, live-slot checks,
cryptographic subroutines, CPI arguments and writeback. LiteSVM verifies
transaction signatures and the ancestor VM replays the resulting authenticated
account metadata through its own loader, CPI handler and deserializer. These
tests cover the composition with SPL. The complete eight-account transaction
does not yet have a single end-to-end Lean equivalence theorem.

## Cancun

Deploy `aurora_portal_init.bin` as creation data. The constructor installs
`aurora_portal_runtime.bin`, saves the supplied root in slot 0 and the
supplied administrator in slot 1, and leaves the epoch at zero in slot 2.
The creator and the administrator can be different. This also works when
a factory deploys the contract. Both creation and calls revert on nonzero
ETH transfers.

For a deployment with your own values, pass a nonzero 20-byte admin
address and a nonzero 32-byte root. Keep the private key outside the
compiler. The test flag `--demo-portal` uses a publicly known administrator
and test tree, exclusively for private VM tests.

```sh
lake exe aurora-compile --target evm-deploy --out-dir out \
  --admin "$ADMIN_ADDRESS" --initial-root "$INITIAL_ROOT"
```

Each update carries exactly 192 bytes. There is no function selector.

| Bytes | Contents |
|---|---|
| 0–31 | Current leaf |
| 32–63 | Lower sibling, placed on the right |
| 64–95 | Upper sibling, placed on the left |
| 96–127 | Proposed leaf |
| 128–159 | Current epoch, big-endian uint256 |
| 160–191 | Proposed root |

For both leaves the runtime computes `H(upper, H(leaf, lower))`, with
`H(left, right) = Keccak256(left || right || 0x01)`. It compares the old
opening to slot 0 and the new opening to the proposed root. The new leaf
must differ from the old one. A leaf holds four little-endian u64s.
The bound receiver checks `c = a*b` and `d = 3*a + 5*b + r` on the new
leaf using p251 arithmetic. Here `r` is the first eight digest bytes,
read little-endian, of Keccak-256 on the concatenation of ASCII
`AURFS001`, little-endian u64 words `[0,1,5]`, the old leaf, and the
little-endian u64 domain tag `0x4155524f5241`. The inputs
are small enough that no reduction modulo p251 is possible in these
equations. An arithmetic result exceeding u64 fails the comparison.

Only the configured administrator can update the root. On acceptance
the contract writes the proposed root and increments the epoch, rejecting
overflow. The relations are evaluated on transaction data. The constructor
stores no list of approved future updates.

`deployInitcode_returns_exact_runtime` covers the nonpayable installer
and code deposit. The maximum runtime is 24,576 bytes and it must not
start with `0xef`. The maximum initcode is 49,152 bytes.
`boundPortalGas` includes initializer storage writes, execution and
200 gas per deposited byte. Add the transaction's intrinsic charges and
the two-gas-per-word initcode charge for a direct creation transaction.

The same target also writes `aurora_steiner384_init.bin` and
`aurora_steiner384_runtime.bin` plus a valid packet in
`aurora_steiner384_input.bin`. This stateless verifier checks an ordered
flat Merkle multiproof. Its height-two test tree opens leaves 0, 1 and 3,
then supplies leaf 2 as the only auxiliary digest. Each digest contains
six big-endian u64 words. The deployed bytecode runs Keccak-f[1600] at
the Keccak-384 rate and compares all six lanes to the pinned root. A valid
opening returns the 32-byte word one. A bad opening reverts.

## Reproduce the VM checks

Run the signed Solana tests first. The two AVT2 files capture successful
instructions plus pre- and post-accounts for the independent replays.

```sh
lake build Aurora.Target.AgaveAprofFixture Aurora.Target.AgaveWhir384Source
cargo +nightly -Zscript tools/check_agave_vault.rs build/chain/aurora_bonsai_vault.so \
  build/chain/basic.avt build/chain/extended.avt
lake env lean --run tools/CheckAgaveMutations.lean build/chain/aurora_bonsai_vault.so \
  build/chain/basic.avt build/chain/extended.avt
lake env lean --run tools/CheckVaultLive.lean
lake env lean --run tools/GenerateVaultProof.lean 25 6 1 2 3 4 11 22 33 44 build/chain/packet.bin --mutations
lake env lean --run tools/CheckAgaveAprof.lean 25 6 1 2 3 4 11 22 33 44 \
  build/chain/packet.bin build/chain/aurora_bonsai_vault.so
```

Set `AR_LEAN_SVM` to an ar-lean-svm checkout (tested at revision
`1a8ed54`). The replay uses the same Token-2022 v11 binary shipped with
LiteSVM 0.18.3 and checks its hash.

```sh
root="$PWD"
(
  cd "$AR_LEAN_SVM" || exit 1
  lake build Svm.Exec.Runtime
  for capture in basic extended; do
    lake env lean --run "$root/tools/CheckAgaveVault.lean" \
      "$root/build/chain/aurora_bonsai_vault.so" "$root/build/chain/$capture.avt" \
      "${CARGO_HOME:-$HOME/.cargo}"/registry/src/*/litesvm-0.18.3/src/programs/elf/spl_token_2022-11.0.0.so
  done
)
```

Run the Cancun tests using the private-chain demo deployment.

```sh
lake env lean --run tools/CheckCancunConstructor.lean build/chain
lake env lean --run tools/CheckCancunShell.lean build/chain
uv run tools/check_portal_evm.py --artifacts build/chain --constructors build/chain --shells build/chain
lake env lean --run tools/CheckCancunKeccakF.lean build/chain
uv run tools/check_cancun_keccak.py build/chain
```

The tests run locally in private VM instances. Py-EVM compares five
sequential updates through both direct creation and factory creation.
It checks the entire storage trie after signed calls and the state root
after altered messages. The one-bit caller test keeps transaction origin
unchanged. The constructor suite checks exact gas and one unit less for
each boundary artifact.

## Scaled384 terminal openings on Solana

The standalone program checks one terminal WHIR opening against a pinned
multilinear evaluation claim. It shares the verifier block used by the
extended Bonsai vault. The standalone account records whether the opening
has been consumed. It has no token accounts or transfer instructions.
Each honest terminal row exposes all four entries of its evaluation table.
Use public data for this two-variable profile.

Build and run the signed gate on a Linux host with a v3-capable LiteSVM.
The test installs the emitted ELF with `LiteSVM::add_program`, funds a fee
payer and creates each state account using a signed System Program transaction.
The seeds below generate different tables, public points and proofs.

```sh
lake build Aurora.Target.AgaveWhir384Source aurora-compile
lake exe aurora-compile --target sbpfv3-whir384 --out-dir build/chain
lake env lean --run tools/GenerateWhir384.lean build/chain/whir-a.bin 137
lake env lean --run tools/GenerateWhir384.lean build/chain/whir-b.bin 31337
WHIR384_TRACE=build/chain/whir.trace cargo +nightly -Zscript tools/check_whir384.rs \
  build/chain/aurora_whir384.so \
  build/chain/whir-a.bin build/chain/whir-b.bin
lake env lean --run tools/CheckWhir384.lean build/chain/whir.trace
```

The final command replays each submitted proof and the account’s actual
public bytes through `Wire.readStages` and `Scaled384.verifyScheduled`, checking
its verdict against the signed transaction result.

For a deployment on a private cluster supporting strict sBPFv3, deploy
`build/chain/aurora_whir384.so` with the cluster's program loader. Create a
rent-exempt, 160-byte account owned by that program. Use the same two
accounts in order on both calls, the writable state and the signing authority.
Use a compute budget of at least 410,000 units for the standalone verification.
The gate requests 1,400,000 units and checks that signed transactions fit
within 1,232 bytes.

| Call | Instruction data | Required state and effect |
|---|---|---|
| Initialize | u64 0, then 120 public bytes | All 160 bytes must be zero. The state keypair must also sign. Store u64 1, the public bytes, then the authority key. |
| Verify | u64 1, then 784 proof bytes | Require flag 1 and the recorded authority. Check the opening, then set only the flag to 2. |

All u64 words are little-endian. A fixture concatenates the public and
proof bytes, without the two instruction tags. The public part is a 48-byte
commitment root, two 24-byte GF(2¹⁹²) coordinates and a 24-byte claimed
evaluation. Trust in this claim comes from the signatures on initialization.
The verifier recomputes challenges and all six lanes of each digest. A
rejected transaction leaves the state unchanged.

The geometry is `Scaled384.verifyScheduled 2 2 3 4` with one table, coefficient
one and a single equality weight at the two public coordinates. The first
seed is `CircuitFS.step root 0x5641554c54 (limbs x ++ limbs y ++ limbs claim)`.
The 98 proof words follow `Circuit384.Wire.stageWords` in
[the circuit stage codec](../Aurora/Exec/CircuitStageCodec.lean).

| Word indices | Contents |
|---|---|
| 0–11 | Two sumcheck pairs, each containing g₀ and g₂ |
| 12–20 | Six-word child root and three-word out-of-domain answer |
| 21–68 | Four queried rows of four extension-field elements each |
| 69–73 | Four derived query indices and sibling count 4 |
| 74–97 | Four six-word sibling digests |

[WhirSource.accepted_geometry](../Aurora/Target/AgaveWhir384Source.lean)
proves the exact compressed size from the source verifier. Each of the four
strata selects one member of a pair among eight leaves. Once those four
pairs are complete, the upper two levels need no auxiliary digests.
[AgaveWhir384](../Aurora/Target/AgaveWhir384.lean) implements this schedule
in sBPF, including the four row folds, the two sumcheck rounds and the
terminal constant check. Larger recursive circuit proofs use additional
stages outside this standalone profile.

## Standalone Solana verifiers

The default `--target sbpfv3-elf` build also writes two stateless programs.
Each takes zero instruction accounts. Send the corresponding `.ix` file as
raw instruction data. Agave supplies the account count, instruction length
and program ID outside that file. All fields below use little-endian u64 words.

### Bound verifier

`aurora_bound_verifier.so` accepts a public statement and an untrusted
opening. The caller must authenticate the public statement. The verifier
checks the relationship between that statement and the proof. It holds no
root in storage, so a different valid statement may use a different root.

| Words of `aurora_bound_verifier.ix` | Contents |
|---|---|
| 0–1 | Public and proof word counts, both 8 |
| 2–5 | Public Merkle root |
| 6–9 | Public challenge, all four limbs |
| 10–13 | Leaf words a, b, c, d |
| 14–17 | Right sibling digest |

The VM computes Keccak-256 on the leaf bytes, the sibling bytes and one byte
`0x01`, in that order. It also computes a challenge over ASCII `AURFS001`
followed by words `[0, 1, 5, a, b, c, d, 19]`. It compares both digests to
the public words and checks `c = a*b` and `d = 3*a + 5*b` in UInt64 arithmetic.
The fixture uses `[7, 11, 77, 76]` and sibling `[85, 102, 119, 136]`.

For other statements, [compileTwoStratumToSbpf](../Aurora/Target/SbpfShell.lean)
takes a `BoundTwoStratumProg UInt64` with a dynamic shell. Public and proof
slices, query directions and algebraic source indices belong to the
statement shape. At each squeeze the program absorbs the tag before hashing,
then absorbs all four digest limbs. Select individual lanes with
`squeezedChallengeLimb`. The UInt64 backend rejects a request for a full
256-bit challenge as a single coefficient.

### Flat Merkle multiproof

`aurora_merkle384.so` pins a height-two tree and the ordered query indices
0, 1 and 3. Its 192-byte instruction contains three 48-byte leaf digests
in query order followed by the one remaining sibling digest, leaf 2. The
program computes the three internal nodes with Keccak-f[1600] and the
104-byte Keccak-384 rate. To compile a different tree, supply the height,
sorted indices and root to [compileSbpfMerkle384](../Aurora/Target/SbpfMerkle384.lean).

### Signed transaction checks

Run these commands after generating both programs. The optional profile
fixtures exercise two consecutive squeezes, including a full absorption
block. The Rust test computes the expected challenge bytes independently.

```sh
lake env lean --run tools/EmitSbpfProfiles.lean build/chain/profiles
cargo +nightly -Zscript tools/check_sbpf_shell.rs build/chain --profiles build/chain/profiles
```

Keccak-256 is the default. BLAKE3 needs Agave's `blake3_syscall_enabled`
feature, which the harness activates for that profile. The core profile
uses the 128-byte rate and SHA-3 padding of `defaultSponge` and executes
the permutation in sBPF. Choose the same profile when producing and checking
the proof.
