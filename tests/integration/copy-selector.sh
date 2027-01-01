#!/bin/sh
set -eu
catdir="$1/cat"
lib=libraries/cli/Cli
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

spec="$catdir/cat.spec"
prove() {
    src=$1
    shift
    .lake/build/bin/gnosis-workflow --prove "$src" "$spec" \
        "$catdir/cat.bind" "$catdir/cat.proof" \
        --cli "$lib.impl" "$lib.spec" "$lib.bind" "$lib.proof" \
        --lemmas libraries/reasoning/Flow.spec libraries/reasoning/Flow.proof \
        --import libraries/streams/History.spec -- "$@"
}

prove "$catdir/cat.impl" -- -notes - '' dup dup >"$tmp/proof"
grep -F 'PASS selector first=2 count=5 ' "$tmp/proof"
grep -F 'proved selection and copy for all 5-operand lists after --' "$tmp/proof"

# Reading an operand is legal. It must block the generalization even
# when both branches happen to select the same suffix.
sed 's/Cli.first args/if argByte 2 2 < 0 then Cli.first args else Cli.first args/' \
    "$catdir/cat.impl" >"$tmp/peek.impl"
if prove "$tmp/peek.impl" >"$tmp/missing" 2>&1; then
    echo 'accepted a selector that observes an unspecified byte' >&2
    exit 1
fi
grep -F 'unspecified byte 2 of argument 2' "$tmp/missing"
spec="$tmp/exact.spec"
sed 's/prefix "-n"/"-notes"/;s/prefix "n"/"normal"/' "$catdir/cat.spec" >"$spec"
prove "$tmp/peek.impl" -- -notes - '' dup dup >"$tmp/peek"
grep -F 'PASS selector first=2 count=5 ' "$tmp/peek"
if grep -Fq 'proved selection and copy for all' "$tmp/peek"; then exit 1; fi
printf 'PASS copy invocation checks the read boundary before generalizing\n'

# A valid selector cannot establish a contract outside its count bound.
spec="$tmp/narrow.spec"
sed 's/count < 2147483647/count < 2/' "$catdir/cat.spec" >"$spec"
if prove "$catdir/cat.impl" -- a b >"$tmp/narrow" 2>&1; then exit 1; fi
grep -F 'selected operand count outside the copy contract' "$tmp/narrow"
prove "$catdir/cat.impl" -- --help >"$tmp/one"
grep -F 'PASS selector first=2 count=1 ' "$tmp/one"

# The copy theorem starts after selection. Check the review counterexample
# against the actual invocation obligation as well.
spec="$catdir/cat.spec"
sed 's/Cli.first args/1/' "$catdir/cat.impl" >"$tmp/first.impl"
if cmp -s "$catdir/cat.impl" "$tmp/first.impl"; then exit 1; fi
if prove "$tmp/first.impl" >"$tmp/first" 2>&1; then
    echo 'accepted wrong operand selection in ordinary proof checking' >&2
    exit 1
fi
grep -F 'entry witness' "$tmp/first"
if .lake/build/bin/gnosis-workflow --check-selector "$tmp/first.impl" \
    --cli "$lib.impl" "$lib.spec" "$lib.bind" "$lib.proof" -- -- -notes >"$tmp/first" 2>&1; then
    echo 'accepted wrong operand selection on the concrete invocation' >&2
    exit 1
fi
grep -F 'selector disagrees with the first operand' "$tmp/first"

# All reviewed executions still succeed. A selector that changes the
# result at a different argument count must fail the universal check.
sed 's/Cli.first args/if (argc - 7) = 0 then 1 else Cli.first args/' \
    "$catdir/cat.impl" >"$tmp/seven.impl"
if prove "$tmp/seven.impl" >"$tmp/seven" 2>&1; then
    echo 'accepted an incorrect selector for seven arguments' >&2
    exit 1
fi
grep -F 'cannot establish the first operand' "$tmp/seven"
grep -F 'R checked selection and run' "$tmp/proof"
