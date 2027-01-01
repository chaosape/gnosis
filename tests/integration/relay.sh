#!/bin/sh
set -eu
wf=.lake/build/bin/gnosis-workflow
src=examples/relay/relay
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
c=$tmp/relay
build/relay >"$tmp/out"
printf 'A\n' | cmp - "$tmp/out"
rc=0
build/relay >&- || rc=$?
test "$rc" = 2
if test -c /dev/full; then
    rc=0
    build/relay >/dev/full || rc=$?
    test "$rc" = 2
fi
"${CC:-cc}" -std=c11 -Wall -Wextra -Werror -Iruntime build/relay.o tests/integration/relay.c -o "$tmp/replay"
"$tmp/replay"
.lake/build/bin/gnosis-compile "$src.impl" "$tmp/plain.ll"
cmp build/relay.ll "$tmp/plain.ll"
echo 'PASS two helper calls, private buffer and failure count across 256 native schedules'

restore_client() {
    for role in impl spec bind proof; do cp "$src.$role" "$c.$role"; done
}
prove() {
    "$wf" --prove "$c.impl" "$c.spec" "$c.bind" "$c.proof"
}
expect_failure() {
    if prove >"$tmp/log" 2>&1; then echo "accepted mutation, expected $1"; exit 1; fi
    grep -Fq "$1" "$tmp/log" || { echo "expected $1"; cat "$tmp/log"; exit 1; }
}
reject() {
    restore_client
    sed "$2" "$src.$1" >"$c.$1"
    if cmp -s "$src.$1" "$c.$1"; then echo "mutation failed"; exit 1; fi
    expect_failure "$3"
}
# The first helper releases buffer 2 on success. Only buffer 1
# remains available to the second helper from the original transfer.
reject spec '/step emit via offer(1, 2).accepted/s/finish(1)/finish(2)/' 'previously released handle'
reject spec '/offer(1, 2).accepted via finish(1).failed/d' 'missing helper case finish.failed'
reject spec '/offer(1, 2).failed via finish(1).failed/d' 'missing helper case finish.failed'
reject spec '/via finish(1).failed/s/finish(1)/finish(3)/' 'missing helper case'
reject spec '/offer(1, 2).failed via finish(1).accepted/s/\[bufferFree 2\]/[bufferFree 1]/' 'stale buffer'
reject spec '/finish done/s/\[bufferFree 3\]/[]/' 'live'
reject proof '/show finish by/d' 'expected proofs'
reject proof '/establish \[offer/s/offer, finish/offer/' 'finish'
# The same signature and behavior with a different name must fail.
restore_client
sed -e '/^fun gnosis_main/i\fun other (ticket : i64) (byte : i64) : i32 = if streamPutByte 1 byte < 0 then ~1 else (bufferFree ticket; 0)' \
    -e 's/val last = newline/val last = other/' "$src.impl" >"$c.impl"
expect_failure 'edge emit'
echo 'PASS per-prefix reply coverage, retired loans, private cleanup, proof replay and target identity'

# Cite an additional silent helper twice. Every invocation must still
# consume exactly one proof marker and receive live inputs.
restore_client
sed -e '/^fun gnosis_main/i\fun borrow (h : i64) (k : i64) : i32 = 0' \
    -e '/val last = newline/i\          val checkOne = borrow (!ticket) 0\n          val checkTwo = borrow (!ticket) 0' \
    "$src.impl" >"$c.impl"
sed -e '/^helpers$/a\  def inspect = arguments h 0 takes [h]\n    case ok [] returns 0 leaves [h]\n  end' \
    -e 's/via finish(1)/via inspect(1).ok via inspect(1).ok via finish(1)/' "$src.spec" >"$c.spec"
echo 'bind inspect = borrow : i64 -> i64 -> i32' >>"$c.bind"
sed -e 's/establish \[offer, finish\]/establish [inspect, offer, finish]/' \
    -e '/show offer by/i\  show inspect by inspect' "$src.proof" >"$c.proof"
prove >"$tmp/log" 2>&1 || { cat "$tmp/log"; exit 1; }
sed 's/via inspect(1).ok via inspect(1).ok/via inspect(1).ok/' "$c.spec" >"$tmp/skip"
cp "$tmp/skip" "$c.spec"
expect_failure 'edge emit'
echo 'PASS repeated silent contracts require one marker per invocation'
