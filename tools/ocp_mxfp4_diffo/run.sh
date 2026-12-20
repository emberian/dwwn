#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0
# Build Aurora.Proof.OcpMxfp4AndTopK first, then run this on a Linux build host.
set -euo pipefail
cd "$(dirname "$0")/../.."
src=tools/ocp_mxfp4_diffo
out=build/ocp-mxfp4-diffo
mkdir -p "$out"
tmp=$(mktemp -d "$out"/test.XXXXXX)
trap 'rm -rf "$tmp"' EXIT
"${CC:-cc}" -std=c99 -O2 -Wall -Wextra -Werror -pedantic \
    -fsanitize=undefined -fno-sanitize-recover=all "$src/oracle.c" -o "$tmp/oracle"
{
    printf '# OCP MXFP4 differential test\n\n'
    lake env lean --run "$src/Driver.lean" | "$tmp/oracle"
    cat <<'REPORT'
The Lean driver emitted packed payloads, unscaled dots, signs and all nine
64-bit magnitude words in units of 2⁻²⁵⁶. The C99 oracle independently
checked both codecs, lane order on 16 distinct bytes and a parity probe,
each dot, the exact sum, span-44 admission and accumulator, and the raw BF16 words for direct rounding and dispatch.

- All 16² nibble pairs and all 255² valid scale pairs for each of ±4608.
- All 511 scale pairs containing byte 255 for each sign, a late NaN on a zero dot, and both length mismatches.
- Every span from 0 to 508, mixed packed lanes, both signed zeros, and 64, 65 and 8192 blocks.
- Carry and borrow chains through seven full low words on both signs.
- Ties and neighbors at underflow, the normal boundary, ordinary values, a binade carry and overflow.
- After ±4608 × 2⁵⁰⁸ cancel, a residual of one unit rounds to +0 alone.
  Added at the midpoint 1 + 2⁻⁸, the same unit changes 0x3f80 to 0x3f81.

The Lean router test independently counted ranks on all 43,670 score, mask,
pivot and count combinations for up to four scores in {−1, 0, 1}, including
the first invalid pivot and count. It also checked equal-score masks at
256 → 8 and 32768 → 512. Both routers rejected an incorrect selected pivot,
an extra bit, a boundary swap at fixed count, a wrong count and wrong mask lengths.

The checked sparse MoE reduction returned −18,432 for alternating maximal
block dots with nonzero gates and rejected the substituted ninth expert.

Reproduce with `bash tools/ocp_mxfp4_diffo/run.sh` after building
`Aurora.Proof.OcpMxfp4AndTopK` and `Aurora.Proof.OcpStableTopK`. The C99 build
enables undefined-behavior checks.
REPORT
    printf '\n- %s\n- %s\n' "$(lean --version)" "$("${CC:-cc}" --version | head -1)"
} > "$tmp/report.md"
mv "$tmp/report.md" "$out/report.md"
cat "$out/report.md"
