#!/bin/sh
# The reader theorem assumes the driver has reached the loop. Independently
# check that the concrete whole-driver test detects faults outside that loop.
set -eu
root=$1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir "$work/cat" "$work/wc"
cp "$root/cat/cat.impl" "$work/cat/cat.impl"
reject_driver() {
    sed "$2" "$root/wc/wc.impl" >"$work/wc/wc.impl"
    if cmp -s "$root/wc/wc.impl" "$work/wc/wc.impl"; then
        echo "wc mutation did not apply to $1" >&2
        exit 1
    fi
    if "${LAKE:-lake}" env lean -DautoImplicit=false -DwarningAsError=true \
        --run tests/integration/StreamBlocks.lean "$work" >"$work/run" 2>&1; then
        echo "whole-driver test accepted $1" >&2
        exit 1
    fi
    if ! grep -Fq 'incorrect requests wc word crossing reads' "$work/run"; then
        cat "$work/run" >&2
        exit 1
    fi
    echo "PASS wc block replay detects $1"
}
reject_driver 'skipped reader' 's/val more = ref true/val more = ref false/'
reject_driver 'incorrect word output' 's/streamPutInt 1 (!words)/streamPutInt 1 (!lines)/'
reject_driver 'missing release' 's/bufferFree buffer;/();/'
