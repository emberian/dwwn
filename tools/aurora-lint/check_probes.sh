#!/bin/sh
# Regression inputs for aurora-lint's statement-shape checks.
# Run from the repository root on a build host, after `lake build aurora-lint`.
set -eu
LINT="${AURORA_LINT:-.lake/build/bin/aurora-lint}"
D=tools/aurora-lint
"$LINT" --self-test
"$LINT" --probe "$D/slop_probe.lean" --expect "$D/slop_probe.expect" > /dev/null
"$LINT" --strict-telescopes --probe "$D/slop_probe.lean" --expect "$D/slop_probe.strict.expect" > /dev/null
"$LINT" --probe "$D/clean_probe.lean"
"$LINT" --strict-telescopes --probe "$D/clean_probe.lean"
echo "aurora-lint probes: slop caught, clean passes"
