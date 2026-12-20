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

Serialize `Digest384.w0` through `w5` as six little-endian u64 words. The pin binds this table only. The verifier replays both tapes. Interpreting the final judgement also requires soundness of the selected rules at the declared trust level. A consumer expecting a specific goal must check that goal separately.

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
