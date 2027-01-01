#!/bin/sh
# Check the reviewed driver executions and the independent block evaluator.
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
    if .lake/build/bin/gnosis-workflow --prove "$work/wc/wc.impl" "$root/wc/wc.spec" \
        "$root/wc/wc.bind" "$root/wc/wc.proof" --cli libraries/cli/Cli.impl \
        libraries/cli/Cli.spec libraries/cli/Cli.bind libraries/cli/Cli.proof \
        --lemmas libraries/reasoning/Flow.spec libraries/reasoning/Flow.proof >"$work/run" 2>&1; then
        echo "ordinary proof checking accepted $1" >&2
        exit 1
    fi
    grep -Fq 'entry witness' "$work/run" || { cat "$work/run" >&2; exit 1; }
    echo "PASS wc reviewed entry rejects $1"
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

# A read failure is absent from the concrete examples. Show that
# the symbolic proof is what catches a status error on this path.
wc="$root/wc/wc"
sed 's/if !readError then (reportError (!index); status := 1)/if !readError then (reportError (!index); status := 0)/' \
    "$wc.impl" >"$work/wc/wc.impl"
for ext in spec proof; do
    sed '/^paths$/,$d' "$wc.$ext" >"$work/wc/wc.$ext"
done
prove_status() {
    .lake/build/bin/gnosis-workflow --prove "$work/wc/wc.impl" "$1.spec" \
        "$wc.bind" "$1.proof" --cli libraries/cli/Cli.impl libraries/cli/Cli.spec \
        libraries/cli/Cli.bind libraries/cli/Cli.proof \
        --lemmas libraries/reasoning/Flow.spec libraries/reasoning/Flow.proof
}
prove_status "$work/wc/wc" >"$work/run" 2>&1 || { cat "$work/run" >&2; exit 1; }
if prove_status "$wc" >"$work/run" 2>&1; then
    echo "accepted a read failure returning success" >&2
    exit 1
fi
grep -Fq "fact 'counted': path [readFailed]: expected status 1, got 0" "$work/run" ||
    { cat "$work/run" >&2; exit 1; }
echo "PASS wc path proof detects a read failure missed by all concrete examples"

# Keep the complete stdin proof. Changing the next cursor can skip
# a middle operand without disturbing any of the earlier obligations.
for ext in spec proof; do
    sed '/^fold$/,$d' "$wc.$ext" >"$work/wc/wc.$ext"
done
sed 's/index := !index + 1/index := !index + 2/' "$wc.impl" >"$work/wc/wc.impl"
prove_status "$work/wc/wc" >"$work/run" 2>&1 || { cat "$work/run" >&2; exit 1; }
if prove_status "$wc" >"$work/run" 2>&1; then
    echo "accepted an operand loop which skips every other input" >&2
    exit 1
fi
grep -Fq "fact 'records'" "$work/run" || { cat "$work/run" >&2; exit 1; }
echo "PASS operand induction detects a skipped input missed by the stdin proof"

# The universal parser check also covers commands absent from the scripts.
# Keep the controller, proofs and client programs unchanged.
lib=libraries/cli/Cli
sed 's/cli_pos := !cli_pos + 1/cli_pos := !cli_pos + 2/' "$lib.impl" >"$work/bad.impl"
if cmp -s "$work/bad.impl" "$lib.impl"; then exit 1; fi
for name in cat wc; do
    client="$root/$name/$name"
    set --
    if [ "$name" = cat ]; then set -- --import libraries/streams/History.spec; fi
    if .lake/build/bin/gnosis-workflow --prove "$client.impl" "$client.spec" \
        "$client.bind" "$client.proof" --cli "$work/bad.impl" "$lib.spec" \
        "$lib.bind" "$lib.proof" --lemmas libraries/reasoning/Flow.spec libraries/reasoning/Flow.proof "$@" >"$work/run" 2>&1; then
        echo "accepted changed option loop for $name" >&2
        exit 1
    fi
    grep -Fq 'option loop differs' "$work/run" || { cat "$work/run" >&2; exit 1; }
    echo "PASS $name rejects a changed option loop outside entry witnesses"
done
