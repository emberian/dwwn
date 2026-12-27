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
# Linux hosts the Lean toolchain ships Clang without compiler-rt, and a
# system Clang may also lack it, so use the system sanitizer runtimes with
# the same Clang instrumentation unless a system Clang links them itself.
printf 'int main(void) { return 0; }\n' > "$dir/sanitize-probe.c"
system_clang_sanitizes=0
if command -v clang >/dev/null && clang -fsanitize=undefined,address \
        "$dir/sanitize-probe.c" -o "$dir/sanitize-probe" 2>/dev/null; then
    system_clang_sanitizes=1
fi
sanitize() {
    set -- -O2 -Wall -Wextra -Werror -std=c99 -fsanitize=undefined,address \
        -fno-sanitize-recover=all -fno-omit-frame-pointer -no-pie "$@"
    if [ "$system_clang_sanitizes" = 1 ]; then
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
    while read -r file expected lhs rhs env trust; do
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
            claim_rc=0
            if [ "${1:-}" = --pinned ]; then
                "$bin" --rule-digest "$pin" --print-goal "$dir/$file" > "$dir/claim" || claim_rc=$?
            else
                "$bin" --print-goal "$dir/$file" > "$dir/claim" || claim_rc=$?
            fi
            if [ "$lhs" != "-" ]; then
                test "$claim_rc" -eq 0
                printf '%s %s %s %s\n' "$lhs" "$rhs" "$env" "$trust" | cmp - "$dir/claim"
                goal_check_rc=0
                if [ "${1:-}" = --pinned ]; then
                    "$bin" --rule-digest "$pin" --goal "$lhs" "$rhs" "$env" "$trust" \
                        "$dir/$file" > "$dir/goal_verdict" || goal_check_rc=$?
                else
                    "$bin" --goal "$lhs" "$rhs" "$env" "$trust" \
                        "$dir/$file" > "$dir/goal_verdict" || goal_check_rc=$?
                fi
                test "$goal_check_rc" -eq 0
                printf 'ACCEPT\n' | cmp - "$dir/goal_verdict"
            else
                test "$claim_rc" -eq 1
                printf 'REJECT\n' | cmp - "$dir/claim"
            fi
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

# Caller-pinned goals. Expected goal tuples come strictly from Lean's
# verifyAurmClaim manifest (never from C99's own --print-goal output).
# Every accepted claim bundle's --print-goal output is compared byte-for-byte
# against Lean's verifyAurmClaim, and --goal must reject a one-nibble change
# of either endpoint digest or the environment digest, and a lower trust
# ceiling than the bundle was replayed under.
lean_goal() {
    awk -F '\t' -v f="$2" '
        $1 == f && $3 != "-" { print $3, $4, $5, $6; found = 1; exit }
        END { if (!found) exit 1 }
    ' "$1"
}
flip_low_nibble() {
    prefix=${1%?}
    last=${1#"$prefix"}
    if [ "$last" = 0 ]; then
        printf '%s1' "$prefix"
    else
        printf '%s0' "$prefix"
    fi
}
flip_high_nibble() {
    suffix=${1#?}
    first=${1%"$suffix"}
    if [ "$first" = 0 ]; then
        printf '1%s' "$suffix"
    else
        printf '0%s' "$suffix"
    fi
}
goal_checks=0
goal_rc() {
    want=$1
    shift
    goal_checks=$((goal_checks + 1))
    rc=0
    "$bin" "$@" > "$dir/verdict" || rc=$?
    test "$rc" -eq "$want"
    case "$want" in
        0) printf 'ACCEPT\n' | cmp - "$dir/verdict" ;;
        1) printf 'REJECT\n' | cmp - "$dir/verdict" ;;
    esac
}
goal_pairs=0
same_goal() {
    want=$1
    shift
    got=$("$bin" "$@")
    test "$want" = "$got"
    goal_pairs=$((goal_pairs + 1))
}
g0=$(lean_goal "$dir/manifest.tsv" "valid_0.aurm")
g1=$(lean_goal "$dir/manifest.tsv" "valid_1.aurm")
same_goal "$g0" --print-goal "$dir/valid_0.aurm"
same_goal "$g1" --print-goal "$dir/valid_1.aurm"
test "$g0" != "$g1"
goal_rc 0 --goal $g0 "$dir/valid_0.aurm"
goal_rc 0 --goal $g0 - < "$dir/valid_0.aurm"
goal_rc 1 --goal $g1 "$dir/valid_0.aurm"
goal_rc 1 --goal $g0 "$dir/valid_1.aurm"
set -- $g0
empty_env=$3
goal_rc 1 --goal "$2" "$1" "$3" "$4" "$dir/valid_0.aurm"
goal_rc 1 --goal "$(flip_low_nibble "$1")" "$2" "$3" "$4" "$dir/valid_0.aurm"
goal_rc 1 --goal "$(flip_high_nibble "$1")" "$2" "$3" "$4" "$dir/valid_0.aurm"
goal_rc 1 --goal "$1" "$(flip_low_nibble "$2")" "$3" "$4" "$dir/valid_0.aurm"
goal_rc 1 --goal "$1" "$(flip_high_nibble "$2")" "$3" "$4" "$dir/valid_0.aurm"
goal_rc 1 --goal "$1" "$2" "$(flip_low_nibble "$3")" "$4" "$dir/valid_0.aurm"
goal_rc 1 --goal "$1" "$2" "$(flip_high_nibble "$3")" "$4" "$dir/valid_0.aurm"
goal_rc 2 --goal "$1" "$2" "$3" f "$dir/valid_0.aurm"

g2=$(lean_goal "$dir/manifest.tsv" "valid_2.aurm")
same_goal "$g2" --print-goal "$dir/valid_2.aurm"
set -- $g2
test "$3" != "$empty_env"
goal_rc 0 --goal "$1" "$2" "$3" 0 "$dir/valid_2.aurm"
goal_rc 1 --goal "$1" "$2" "$empty_env" 0 "$dir/valid_2.aurm"
goal_rc 1 --goal "$(flip_low_nibble "$1")" "$2" "$3" "$4" "$dir/valid_2.aurm"
goal_rc 1 --goal "$1" "$(flip_low_nibble "$2")" "$3" "$4" "$dir/valid_2.aurm"
goal_rc 1 --goal "$1" "$2" "$(flip_low_nibble "$3")" "$4" "$dir/valid_2.aurm"

glob=$(lean_goal "$dir/extra/manifest.tsv" "exact_lob.aurm")
same_goal "$glob" --print-goal "$dir/extra/exact_lob.aurm"
set -- $glob
test "$4" = 1
goal_rc 0 --goal "$1" "$2" "$3" 1 "$dir/extra/exact_lob.aurm"
goal_rc 0 --goal "$1" "$2" "$3" 4 "$dir/extra/exact_lob.aurm"
goal_rc 1 --goal "$1" "$2" "$3" "$(flip_low_nibble "$4")" "$dir/extra/exact_lob.aurm"
goal_rc 1 --goal "$(flip_low_nibble "$1")" "$2" "$3" "$4" "$dir/extra/exact_lob.aurm"
goal_rc 1 --goal "$1" "$(flip_low_nibble "$2")" "$3" "$4" "$dir/extra/exact_lob.aurm"
goal_rc 1 --goal "$1" "$2" "$(flip_low_nibble "$3")" "$4" "$dir/extra/exact_lob.aurm"
goal_rc 2 --goal "$1" "$2" "$3" 5 "$dir/extra/exact_lob.aurm"
goal_rc 2 --goal "$1" "$2" "$3" a "$dir/extra/exact_lob.aurm"
goal_rc 2 --goal "$1" "$2" "$dir/extra/exact_lob.aurm"
goal_rc 1 --print-goal "$dir/bad_4.aurm"

geq=$(lean_goal "$dir/pinned/manifest.tsv" "eq_trans.aurm")
same_goal "$geq" --rule-digest "$pin" --print-goal "$eqfile"
set -- $geq
goal_rc 0 --rule-digest "$pin" --goal "$1" "$2" "$3" "$4" "$eqfile"
goal_rc 1 --goal "$1" "$2" "$3" "$4" "$eqfile"
goal_rc 1 --rule-digest "$pin" --goal "$(flip_low_nibble "$1")" "$2" "$3" "$4" "$eqfile"
goal_rc 1 --rule-digest "$pin" --goal "$1" "$(flip_low_nibble "$2")" "$3" "$4" "$eqfile"
goal_rc 1 --rule-digest "$pin" --goal "$1" "$2" "$(flip_low_nibble "$3")" "$4" "$eqfile"
echo "$goal_pairs Lean and C99 goal tuples matched; $goal_checks goal pin checks passed"

.lake/build/bin/aurorac-emit-golden --check-sharing 30 > /dev/null
.lake/build/bin/aurorac-emit-golden --check-sharing 63 > /dev/null
echo "2/2 shared-DAG goal checks (depth 30 and depth 63) passed"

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
