# Verifying an AURM v2 bundle

Build `aurorac-emit-golden` and `aurora-pbt`, then run `CC=clang sh c99/check_aurm.sh build/aurm` from the project root. The script checks the executable's static footprint and allocator imports, then compares its verdicts with Lean. It leaves the verifier and test inputs under `build/aurm`.

The randomized suite runs Clang with address and undefined behavior sanitizers. Each of 320 trials emits a valid certificate, a directed rejection and a bit flip whose verdict comes from Lean. Set `AURM_SEED` to repeat a run. To inspect a trial, use its `valid_N.aurm`, `invalid_N.aurm` and `flip_N.aurm` files in the `random` directory.

## Select the rule table

The default command accepts flag 0 and checks the exact two rules of `trustedKernelRules`. The conversion endpoints determine the ground fact. The second rule reverses that fact and spends one unit of Löb budget.

```sh
build/aurm/aurorac-micro build/aurm/valid_0.aurm
```

For flag 1, choose the expected ordered theory independently of the input. In Lean use `computeRulesDigest384 rules`, `encodeAurmWithRuleDigest b` and `verifyAurmBundleWithRuleDigest expectedRuleDigest bytes`. For the C verifier pass the 48 digest bytes as 96 hexadecimal characters. For example, the three rules of `eqRuleSet` derive equality by transitivity.

```sh
pin=a05ad952b1988f9f22b0808b719fe24d1be2e074b97222386f42549fea7ad6914e542977b91c4bb91654eff45662d3bd
build/aurm/aurorac-micro --rule-digest "$pin" build/aurm/pinned/eq_trans.aurm
```

Both commands accept a path or `-` for stdin. Exit status 0 means acceptance, 1 means rejection and 2 indicates invalid arguments or a failed verdict write. Supplying a digest requires flag 1. Omitting it requires flag 0.

## Reproduce a pin

Use Keccak-384 with a 104-byte rate, the 24-round Keccak-f[1600] permutation and suffix byte `0x01`. Concatenate the following before hashing.

1. The eight ASCII bytes `AURMRUL2`.
2. The little-endian u32 length in bytes of the following section, including its count.
3. The complete v2 rule section, starting with the little-endian u16 rule count. In order, each entry includes its u32 ID, u8 minimum trust, u16 Löb cost, u8 premise count, premise schemas and conclusion schema. A metavariable has tag 0 and a u16 ID. A symbol has tag 1, a u32 ID, a u8 arity and its child schemas in order. All multibyte integers are little-endian.

Serialize `Digest384.w0` through `w5` as six little-endian u64 words. The pin binds this table only. The verifier replays both tapes. Interpreting the final judgement also requires soundness of the selected rules at the declared trust level. A consumer expecting a specific goal pins it as described below.

## Check a goal you already have

Acceptance by the two commands above means the file contains a valid conversion between two terms of its own choosing, under definitions of its own choosing. A one-step reflexivity bundle is accepted. To check a claim of your own, pin it.

```sh
build/aurm/aurorac-micro --goal "$lhs" "$rhs" "$env" "$trust" bundle.aurm
```

`lhs`, `rhs` and `env` are 48-byte digests as 96 hexadecimal characters. `trust` is one digit, 0 to 4. The verifier replays the bundle, computes the digests of the two terms the conversion tape ended on and of the definitions it was allowed to unfold, and accepts only if all three equal yours and the bundle's own trust ceiling is at most `trust`. With the built-in rules the derivation must also conclude the conversion fact for that pair. `--print-goal` prints the four arguments for a bundle it accepts. `--goal` and `--print-goal` may follow `--rule-digest`.

The digests do not depend on how a bundle numbers its nodes. Each is Keccak-384 as described under "Reproduce a pin", with a different eight-byte prefix.

1. A term: prefix `AURMTRM2`, then the node's header exactly as it appears on the wire (the u16 field count, the fields, the weight, the hidden byte and the arity byte, without scopes or child handles), then the 48-byte digests of its children in order. The u32 length counts the header and the child digests.
2. The environment: prefix `AURMENV2`, then for each definition its little-endian u32 symbol, its sealed byte, its unfold byte and the digest of its body. In this mode definitions must appear in strictly increasing symbol order, so one environment has one digest. The empty environment has length zero.

From C use `aurm_verify_goal` with an `AurmGoal`, or `aurm_verify_claim` to receive what a bundle establishes.

## Work bound

A beta step compares the result against the substituted body by walking the shared graph, and a congruence sweep compares nodes child by child. Each such step is allowed `4 * (edges + nodes) + 16` calls, where `edges` and `nodes` count the bundle's own CAM section. A step that runs out is refused. Parsing refuses duplicate nodes through a hash table. The whole run is bounded by the tape length times the arena size.

Three facts keep ordinary steps far inside the allowance, however much the graph shares.

1. A subterm none of whose free variables reaches the binder depth is unchanged, and the arena has no duplicate nodes, so the comparison is one handle test.
2. A subterm all of whose free variables lie beyond the bound variable has the same image at every depth. One record per node answers every later visit.
3. Any other subterm is recorded at the depth of its last successful comparison. A body that meets such a node at one depth costs one call per edge.

A correct step can still be refused: when one large subterm that contains both the bound variable's index and a more distant variable is reused at several binder depths in alternation, each visit evicts the other's record.

## Embedding the verifier

Compile `aurorac_micro.c` with `-DAURM_NO_MAIN` and include `aurorac_micro.h`. The caller supplies one `AurmCtx` per concurrent verification. Reuse it immediately after acceptance or refusal. No initialization, allocation or cleanup function is needed.

```c
int check(AurmCtx *ctx, const uint8_t *bytes, size_t len) {
    return aurm_verify_bytes(ctx, bytes, len, NULL);
}
```

The return value is 1 for acceptance and 0 for rejection. For flag 1, replace `NULL` with the pointer to the 48-byte binary digest stored separately from the context. Input can be shared read-only between calls, or staged directly in the calling context's `input` array. Treat the rest of the context as private scratch storage.

## Capacity and quota

The CAM and conversion tape each permit 1,024 entries. The 16,384-byte input limit and the declared arena budget apply independently. The polynomial pool holds 1,024 terms of degree at most 16 with 16-bit atom handles. Its logical charge rose from 32,768 to 49,152 bytes. Producers with tightly sized budgets should recompute `AurmBundle.usedArenaBytes` before encoding. The C verifier shares scratch space across disjoint phases. The footprint check adds the executable's `.text` and `.rodata` to `sizeof(AurmCtx)` and requires a total below 153,600 bytes. This total excludes call frames. Allow additional stack for recursive descent, especially when using the CLI, which also places the context on the stack.
