#!/bin/sh
set -eu

checker=.lake/build/bin/logic-check
examples=logic/Examples/Certificates

expect_status() {
    expected=$1
    shift
    status=0
    output=$("$checker" "$@" 2>/dev/null) || status=$?
    if [ "$expected" -ne 0 ] && [ -n "$output" ]; then
        echo "CLI regression: unexpected output on failure for $*" >&2
        exit 1
    fi
    if [ "$status" -ne "$expected" ]; then
        echo "CLI regression: expected status $expected, got $status: $*" >&2
        exit 1
    fi
}

expect_status 0 "$examples/identity-claim.json" "$examples/identity.json"
expect_status 0 "$examples/tensor-claim.json" "$examples/tensor.json"
expect_status 1 "$examples/invalid-duplication-claim.json" "$examples/invalid-duplication.json"
expect_status 1 "$examples/tensor-claim.json" "$examples/identity.json"
expect_status 1 "$examples/identity-claim.json" lean-toolchain
expect_status 2 lean-toolchain "$examples/identity.json"
expect_status 2 "$examples/nonexistent-claim.json" "$examples/identity.json"
expect_status 2
expect_status 0 --help
expect_status 0 --first-order "$examples/first-order-claim.json" "$examples/first-order.json"
expect_status 0 --first-order "$examples/first-order-claim.json" "$examples/first-order-references.json"
expect_status 1 --first-order "$examples/first-order-claim.json" "$examples/first-order-invalid-variable.json"
expect_status 2 --first-order "$examples/first-order-ill-typed-claim.json" "$examples/first-order.json"
expect_status 1 --first-order "$examples/first-order-claim.json" "$examples/identity.json"
expect_status 2 --first-order "$examples/identity-claim.json" "$examples/first-order.json"
reasoning=$(mktemp -d)
trap 'rm -f "$reasoning"/*.txt; rmdir "$reasoning"' EXIT
lake env lean -DautoImplicit=false -DwarningAsError=true --run logic/Tests/ReasoningFiles.lean "$reasoning"
for name in generic mutual coinduction rule ref boxed; do
    expect_status 0 --reasoning "$reasoning/$name-claim.txt" "$reasoning/$name.txt"
done
expect_status 1 --reasoning "$reasoning/unboxed-claim.txt" "$reasoning/unboxed.txt"
expect_status 1 --reasoning "$reasoning/unboxed-claim.txt" "$reasoning/boxed.txt"
for name in cycle stale wrong-sort unbound wrong-index; do
    expect_status 1 --reasoning "$reasoning/ref-claim.txt" "$reasoning/$name.txt"
done
expect_status 1 --reasoning "$reasoning/mutual-claim.txt" "$reasoning/skipped.txt"
expect_status 1 --reasoning "$reasoning/mutual-claim.txt" "$reasoning/coinduction.txt"
expect_status 1 --reasoning "$reasoning/rule-claim.txt" "$reasoning/missing.txt"
expect_status 1 --reasoning "$reasoning/generic-claim.txt" "$reasoning/mutual.txt"
expect_status 2 --reasoning "$reasoning/unbound.txt" "$reasoning/generic.txt"
for text in '0' '1 1' '00 1 1' '0  1 1' '1junk'; do
    printf '%s\n' "$text" > "$reasoning/malformed.txt"
    expect_status 1 --reasoning "$reasoning/generic-claim.txt" "$reasoning/malformed.txt"
done
lake env lean -DautoImplicit=false -DwarningAsError=true --run logic/Tests/QuantifiedFiles.lean "$reasoning"
for name in poly self pair name name2 older recent unit different scheme; do
    expect_status 0 --quantified "$reasoning/$name-claim.txt" "$reasoning/$name.txt"
done
for name in freecut dup; do
    expect_status 1 --quantified "$reasoning/$name-claim.txt" "$reasoning/$name.txt"
done
for name in truncated trailing; do
    expect_status 1 --quantified "$reasoning/pair-claim.txt" "$reasoning/$name.txt"
done
for name in depth oversize; do
    expect_status 2 --quantified "$reasoning/unit-claim.txt" "$reasoning/$name.txt"
done
expect_status 1 --quantified "$reasoning/name-claim.txt" "$reasoning/wrong-variable.txt"
expect_status 1 --quantified "$reasoning/unit-claim.txt" "$reasoning/unrelated.txt"
expect_status 1 --quantified "$reasoning/unit-claim.txt" "$reasoning/different.txt"
expect_status 1 --quantified "$reasoning/recent-claim.txt" "$reasoning/older.txt"
expect_status 1 --quantified "$reasoning/self-claim.txt" "$reasoning/poly.txt"
expect_status 1 --quantified "$reasoning/unit-claim.txt" "$reasoning/generic.txt"
expect_status 1 --reasoning "$reasoning/generic-claim.txt" "$reasoning/unit.txt"
expect_status 2 --quantified "$reasoning/generic-claim.txt" "$reasoning/unit.txt"
expect_status 2 --quantified "$reasoning/invalid.txt" "$reasoning/unit.txt"
echo "Certificate CLI regressions passed."

# Ignore whitespace and key order, never silently drop human-readable fields.
sed 's/"index": *0/"index":0,"name":"other"/g' "$examples/identity-claim.json" > "$reasoning/extra.txt"
expect_status 2 "$reasoning/extra.txt" "$examples/identity.json"
sed '1s/{/{"ignored":true,/' "$examples/identity.json" > "$reasoning/extra.txt"
expect_status 1 "$examples/identity-claim.json" "$reasoning/extra.txt"
sed '1s/{/{"ignored":true,/' "$examples/first-order-claim.json" > "$reasoning/extra.txt"
expect_status 2 --first-order "$reasoning/extra.txt" "$examples/first-order.json"
echo 'PASS unexpected JSON fields rejected in claims and evidence'
