#!/bin/sh
set -eu

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

expect() {
    want=$1
    bytes=$2
    shift 2
    status=0
    "$@" >"$work/stdout" 2>"$work/stderr" || status=$?
    printf '%b' "$bytes" >"$work/expected"
    if [ "$want" != "$status" ] || [ -s "$work/stderr" ] ||
       ! cmp "$work/expected" "$work/stdout"; then
        echo "Unexpected output or status $status for $*" >&2
        cat "$work/stderr" >&2
        exit 1
    fi
}

scripted() {
    expect "$3" "$4" env GNOSIS_CASE="$1" "$RANDOM_SUM_TEST_BIN" "$2"
}

: "${RANDOM_SUM_BIN:=build/random-sum}"
: "${RANDOM_SUM_TEST_BIN:=build/random-sum-test}"

scripted normal 0 0 '0\n'
scripted normal 1 0 '7\n'
scripted normal 3 0 '14\n'
scripted high 2 0 '4294967294\n'
scripted low 2 0 '-4294967296\n'
scripted cancel 2 0 '0\n'
scripted short 3 0 '14\n'
scripted prefix-error 3 1 '1'
for failure in open-error alloc-first alloc-second draw-first draw-second draw-last \
               close-error write-error zero-write; do
    scripted "$failure" 3 1 ''
done

expect 0 '0\n' "$RANDOM_SUM_BIN" 0
expect 2 '' "$RANDOM_SUM_BIN"
expect 2 '' "$RANDOM_SUM_BIN" 1 2
for invalid in '' -1 +2 1x ' 3' 4294967296; do
    expect 2 '' "$RANDOM_SUM_BIN" "$invalid"
done

# Exercise the real RNG and check the exact shape of its single output line.
"$RANDOM_SUM_BIN" 3 >"$work/stdout"
LC_ALL=C grep -Ex '0|-?[1-9][0-9]*' "$work/stdout" >"$work/number"
test "$(wc -l <"$work/number")" -eq 1
cmp "$work/number" "$work/stdout"
status=0
"$RANDOM_SUM_BIN" 3 >&- || status=$?
test "$status" = 1
echo "Random sum LLVM integration tests passed."
