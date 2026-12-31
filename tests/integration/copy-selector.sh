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
        --import libraries/streams/History.spec -- "$@"
}

prove "$catdir/cat.impl" -- -notes - '' dup dup >"$tmp/proof"
grep -F 'PASS selector first=2 count=5 ' "$tmp/proof"
grep -F 'proved selection and copy for all 5-operand lists after --' "$tmp/proof"

# Reading an operand is legal. It must block the generalization even
# when both branches happen to select the same suffix.
sed 's/Cli.first args/if argByte 2 0 < 0 then Cli.first args else Cli.first args/' \
    "$catdir/cat.impl" >"$tmp/peek.impl"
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
if prove "$tmp/first.impl" -- -notes >"$tmp/first" 2>&1; then
    echo 'accepted wrong operand selection' >&2
    exit 1
fi
grep -F 'selector disagrees with the first operand' "$tmp/first"
