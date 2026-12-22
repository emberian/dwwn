#!/bin/sh
# Run from the project root after building aurorac-emit-golden and aurora-pbt.
set -eu
dir=${1:-"$(mktemp -d)"}
bin=${2:-"$dir/aurorac-micro"}
mkdir -p "$dir"
"${CC:-cc}" -O2 -Wall -Wextra -Werror -std=c99 c99/aurorac_micro.c -o "$bin"
# Inspect the standalone library object before the linker adds CRT state.
"${CC:-cc}" -O2 -Wall -Wextra -Werror -std=c99 -DAURM_NO_MAIN -c \
    c99/aurorac_micro.c -o "$dir/aurm.o"
nm "$dir/aurm.o" > "$dir/library-symbols.txt"
if grep -E '[[:space:]][BbCcDdGgSs][[:space:]]' "$dir/library-symbols.txt"; then
    echo 'Unexpected writable static storage' >&2
    exit 1
fi
nm -u "$bin" > "$dir/imports.txt"
if grep -E '[[:space:]]_?(malloc|calloc|realloc|free)(@|$)' "$dir/imports.txt"; then
    echo 'Unexpected allocator import' >&2
    exit 1
fi
strip "$bin"
size "$bin"
wc -c "$bin"
static=$(size "$bin" | awk 'NR == 2 { print $4 }')
test "$static" -lt 153600
test "$(wc -c < "$bin")" -lt 153600
# Keep instrumentation out of the measured production image. On minimal
# Linux hosts the Lean toolchain ships Clang without compiler-rt, so use
# the system sanitizer runtimes with the same Clang instrumentation.
sanitize() {
    set -- -O2 -Wall -Wextra -Werror -std=c99 -fsanitize=undefined,address \
        -fno-sanitize-recover=all -fno-omit-frame-pointer -no-pie "$@"
    if command -v clang >/dev/null; then
        clang "$@"
    else
        "$(lean --print-prefix)/bin/clang" -isystem "$(cc -print-file-name=include)" \
            "$@" -fno-sanitize-link-runtime -lasan -lubsan
    fi
}
# Keep sanitizer findings distinct from the normal REJECT exit code.
export ASAN_OPTIONS="${ASAN_OPTIONS:+$ASAN_OPTIONS:}halt_on_error=1:exitcode=87"
export UBSAN_OPTIONS="${UBSAN_OPTIONS:+$UBSAN_OPTIONS:}halt_on_error=1:exitcode=86"
sanitize -DAURM_NO_MAIN -pthread c99/aurorac_micro.c c99/test_aurm_ctx.c -o "$dir/ctx-test"
ctx_bytes=$("$dir/ctx-test" --size)
code_bytes=$(size -A "$bin" | awk '
    $1 == ".text" { t = $2 }
    $1 == ".rodata" { r = $2 }
    END { if (!t || !r) exit 1; print t + r }
')
footprint=$((code_bytes + ctx_bytes))
echo "text + rodata ($code_bytes) + AurmCtx ($ctx_bytes) = $footprint bytes"
test "$footprint" -lt 153600

check_set() (
    dir=$1
    total=$2
    shift 2
    mkdir -p "$dir"
    if [ "${1:-}" = --aurm-vectors ]; then
        .lake/build/bin/aurora-pbt --aurm-vectors "$dir" --seed "${AURM_SEED:-20261220}" > "$dir/lean.tsv"
    elif [ "${1:-}" = --certify-live ]; then
        .lake/build/bin/aurorac-emit-golden --certify-live "$dir" > "$dir/lean.tsv"
    else
        .lake/build/bin/aurorac-emit-golden "$dir" "$@" > "$dir/lean.tsv"
    fi
    cmp "$dir/manifest.tsv" "$dir/lean.tsv"
    count=0
    accepted=0
    rejected=0
    while read -r file expected; do
        rc=0
        if [ "${1:-}" = --pinned ]; then
            "$bin" --rule-digest "$pin" "$dir/$file" > "$dir/verdict" || rc=$?
        else
            "$bin" "$dir/$file" > "$dir/verdict" || rc=$?
        fi
        case "$expected/$rc" in
            ACCEPT/0) accepted=$((accepted + 1)) ;;
            REJECT/1) rejected=$((rejected + 1)) ;;
            *) echo "$file expected $expected, got exit $rc" >&2; exit 1 ;;
        esac
        printf '%s\n' "$expected" | cmp - "$dir/verdict"
        if [ "${1:-}" != --aurm-vectors ]; then
            printf '%s\t%s\n' "$file" "$expected"
        fi
        count=$((count + 1))
    done < "$dir/manifest.tsv"
    test "$count" -eq "$total"
    if [ "${1:-}" = --aurm-vectors ]; then
        test "$accepted" -ge 320 && test "$rejected" -ge 320 || exit 1
    fi
    echo "$count/$count matched in $dir ($accepted accepted, $rejected rejected)"
)
check_set "$dir" 8
check_set "$dir/extra" 22 --extra
echo "30/30 Lean and C99 verdicts matched"

# Keep the 30-file acceptance suite stable and run policy regressions separately.
check_set "$dir/policy" 35 --policy
check_set "$dir/wide" 4 --extended
# Certificates built from an equality-saturation merge log: the fee program,
# a product expanded before cancelling, eleven seeded programs, two refusals.
check_set "$dir/saturate" 15 --saturate

# Independent Keccak-384 known answer for the three-rule equality theory.
pin=a05ad952b1988f9f22b0808b719fe24d1be2e074b97222386f42549fea7ad6914e542977b91c4bb91654eff45662d3bd
check_set "$dir/pinned" 6 --pinned
eqfile="$dir/pinned/eq_trans.aurm"
"$dir/ctx-test" "$dir/valid_1.aurm" "$eqfile" "$pin"
reject_pin() {
    want=$1
    shift
    rc=0
    "$bin" "$@" "$eqfile" > "$dir/verdict" || rc=$?
    test "$rc" -eq "$want"
}
reject_pin 1
reject_pin 1 --rule-digest "${pin%?}0"
reject_pin 2 --rule-digest "${pin%?}"
reject_pin 2 --rule-digest "${pin%?}x"
"$bin" --rule-digest "$pin" - < "$eqfile" > "$dir/verdict"
printf 'ACCEPT\n' | cmp - "$dir/verdict"

# Caller-pinned goals. --print-goal prints the four arguments of --goal for
# the bundle it accepted: the digests of both endpoints and of the
# environment, and the trust ceiling. The same bundle must then satisfy that
# goal, and no bundle may satisfy another one's endpoints, the mirrored pair,
# a different environment, or a lower ceiling than it was replayed under.
goal_rc() {
    want=$1
    shift
    rc=0
    "$bin" "$@" > "$dir/verdict" || rc=$?
    test "$rc" -eq "$want"
}
g0=$("$bin" --print-goal "$dir/valid_0.aurm")
g1=$("$bin" --print-goal "$dir/valid_1.aurm")
test "$g0" != "$g1"
goal_rc 0 --goal $g0 "$dir/valid_0.aurm"
goal_rc 0 --goal $g0 - < "$dir/valid_0.aurm"
goal_rc 1 --goal $g1 "$dir/valid_0.aurm"
goal_rc 1 --goal $g0 "$dir/valid_1.aurm"
set -- $g0
empty_env=$3
goal_rc 1 --goal "$2" "$1" "$3" "$4" "$dir/valid_0.aurm"
set -- $("$bin" --print-goal "$dir/valid_2.aurm")
test "$3" != "$empty_env"
goal_rc 0 --goal "$1" "$2" "$3" 0 "$dir/valid_2.aurm"
goal_rc 1 --goal "$1" "$2" "$empty_env" 0 "$dir/valid_2.aurm"
set -- $("$bin" --print-goal "$dir/extra/exact_lob.aurm")
test "$4" = 1
goal_rc 0 --goal "$1" "$2" "$3" 1 "$dir/extra/exact_lob.aurm"
goal_rc 0 --goal "$1" "$2" "$3" 4 "$dir/extra/exact_lob.aurm"
goal_rc 1 --goal "$1" "$2" "$3" 0 "$dir/extra/exact_lob.aurm"
goal_rc 2 --goal "$1" "$2" "$3" 5 "$dir/extra/exact_lob.aurm"
goal_rc 2 --goal "$1" "$2" "$dir/extra/exact_lob.aurm"
goal_rc 1 --print-goal "$dir/bad_4.aurm"
set -- $("$bin" --rule-digest "$pin" --print-goal "$eqfile")
goal_rc 0 --rule-digest "$pin" --goal "$1" "$2" "$3" "$4" "$eqfile"
goal_rc 1 --goal "$1" "$2" "$3" "$4" "$eqfile"
echo "17/17 goal pin checks passed"

# Exercise the program-derived conversion path and both cross-layout pins.
# Two IPC layouts, twelve program-derived examples and nine regime checks.
check_set "$dir/live" 23 --certify-live
for expected in 16 24; do
    for actual in 16 24; do
        rc=0
        .lake/build/bin/aurorac-emit-golden --verify-ipc "$expected" \
            "$dir/live/ipc_offset$actual.aurm" > "$dir/live/pin" || rc=$?
        if [ "$expected" = "$actual" ]; then
            test "$rc" -eq 0
            printf 'ACCEPT\n' | cmp - "$dir/live/pin"
        else
            test "$rc" -eq 1
            printf 'REJECT\n' | cmp - "$dir/live/pin"
        fi
    done
done
echo "4/4 external IPC layout checks passed"

# Replay all 320 valid bundles, 320 directed refusals and 320 arbitrary
# bit flips under ASan and UBSan. A sanitizer failure must never count as
# a rejection, even if its exit code also happens to be 1.
bin="$dir/aurorac-micro-sanitized"
sanitize c99/aurorac_micro.c -o "$bin"
echo "AURM sanitizer seed ${AURM_SEED:-20261220}"
check_set "$dir/random" 960 --aurm-vectors
