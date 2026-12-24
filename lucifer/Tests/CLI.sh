#!/bin/sh
set -eu

checker=.lake/build/bin/lucifer-check
examples=lucifer/Examples/Certificates

expect_status() {
    expected=$1
    shift
    status=0
    "$checker" "$@" >/dev/null 2>&1 || status=$?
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
echo "Certificate CLI regressions passed."
