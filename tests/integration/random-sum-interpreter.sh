#!/bin/sh
set -eu

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

run_case() {
    want=$1
    shift
    status=0
    lake exe gnosis-run "$@" >"$work/stdout" 2>"$work/stderr" || status=$?
    printf '%b' "$want" >"$work/expected"
    if [ "$status" != 0 ] || [ -s "$work/stderr" ] ||
       ! cmp "$work/expected" "$work/stdout"; then
        echo "Interpreter case failed: $*" >&2
        cat "$work/stderr" >&2
        exit 1
    fi
}

run_case '0\n' 0
run_case '7\n' 1 7
run_case '14\n' 3 7 2 5
run_case '0\n' 2 2147483647 -2147483647
run_case '0\n' 3 2147483647 -2147483647 0

lake exe gnosis-verify 3 1 7 2 5 >"$work/tampered" 2>&1 && {
    echo 'A changed exit claim was not rejected' >&2
    exit 1
}

echo 'Random sum typed interpreter tests passed.'
