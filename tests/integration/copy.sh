#!/bin/sh
set -eu
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
src=examples/copy/copy
c=$tmp/copy
printf '\000\377A\n\200\001z' >"$tmp/in"
build/copy <"$tmp/in" >"$tmp/out"
cmp "$tmp/in" "$tmp/out"
build/copy </dev/null
rc=0
build/copy <&- || rc=$?
test "$rc" = 1
for data in a ab; do
    rc=0
    printf %s "$data" | build/copy >/dev/full || rc=$?
    test "$rc" = 1
done
"${CC:-cc}" -std=c11 -Wall -Wextra -Werror -Iruntime build/copy.o tests/integration/copy.c -o "$tmp/replay"
"$tmp/replay"
echo 'PASS all 256 byte values, mixed transfers, partial output, refusals and terminal failures'

prove() {
    .lake/build/bin/gnosis-workflow --prove "$c.impl" "$c.spec" "$c.bind" "$c.proof"
}
reset_case() {
    for role in impl spec bind proof; do cp "$src.$role" "$c.$role"; done
}
reject() {
    if prove >"$tmp/log" 2>&1; then echo "accepted mutation, expected $1"; exit 1; fi
    grep -Fq "$1" "$tmp/log" || { echo "expected $1"; cat "$tmp/log"; exit 1; }
    reset_case
}
reset_case
build_protocol() {
    .lake/build/bin/gnosis-workflow --build "$c.impl" "$c.spec" "$c.bind" "$c.proof" "$tmp/checked.ll" >"$tmp/claims"
}
build_protocol
grep -Fq 'every completed file trace with modeled buffer and byte services' "$tmp/claims"
grep -Fq 'every legal prefix between calls admits a completion' "$tmp/claims"
cmp "$tmp/checked.ll" build/copy.ll
# A two-byte allocation can retain an older second byte. It is hidden
# immediately when a subsequent read reports one, EOF or an error.
sed '/observe/s/bufferByte 1 0/bufferByte 1 1/' "$src.spec" >"$c.spec"
reject 'exceeds latest readable prefix'
sed '/invariant single/s/readable \[1 = 1\]/readable [1 = 2]/' "$src.proof" >"$c.proof"
reject 'unjustified readable prefix'
for branch in eof error; do
    sed "/step read .*\.$branch/s/to done/to single/" "$src.spec" >"$c.spec"
    reject 'unjustified readable prefix'
done
sed '/step read .*short/s/short to/short [bufferFree 1] to/' "$src.spec" >"$c.spec"
sed '/invariant single/s/owns \[2\]/owns [retired]/' "$src.proof" >"$c.proof"
reject 'unjustified readable prefix'
sed '/observe/s/as b/as x/' "$src.spec" >"$c.spec"
reject "expected 'x'"
sed '/observe/ s/observe single bufferByte 1 0 as b \[streamPutByte 1 b/step single [bufferByte 1 0 = 255, streamPutByte 1 255/' "$src.spec" >"$c.spec"
reject 'uncovered reply'
sed '/observe .* = ~1/d' "$src.spec" >"$c.spec"
sed '/returns count/s/, streamPutByte = ~1//' "$c.spec" >"$tmp/omitted"
cp "$tmp/omitted" "$c.spec"
reject 'uncovered reply'
echo 'PASS stale and impossible windows, fabricated byte and uncovered continuation rejected'

sed '/step tail/s/streamWrite 1 1 1 1/streamWrite 1 1 2 1/' "$src.spec" >"$c.spec"
reject 'exceeds latest readable prefix'
sed '/at tail/s/, 0//; /step tail .* = 0/d' "$src.spec" >"$c.spec"
reject 'reply policy omits'
sed '/step tail/s/streamWrite 1 1 1 1/streamWrite 1 1 0 1/' "$src.spec" >"$c.spec"
reject 'repeats'
sed '/invariant tail/s/pending 1 1 1/pending 1 0 1/' "$src.proof" >"$c.proof"
reject 'pending range'
sed '/returns count/s/, streamWrite = 0//' "$src.spec" >"$c.spec"
reject 'incorrect failure count'
sed '/conserves/s/0 to 1/0 to 2/' "$src.spec" >"$c.spec"
reject 'descriptor'
sed 's/streamPutByte 1 b/streamPutByte 1 255/' "$src.impl" >"$c.impl"
reject 'edge single'
echo 'PASS missing partial outcomes, bad offsets, status, descriptors and constant output rejected'

# A caller can lend a second buffer to the same helper before observing
# the first. This client intentionally consumes extra input, so it makes
# no byte conservation claim. The original short-read fact must survive
# all four replies to the intervening call.
sed -e '/val data :/a\    val other : i64 ref = ref ~1' \
    -e '/then data := bufferNew 2/a\      else if !other < 0 then other := bufferNew 2' \
    -e 's/if n > 0 then phase := n else (/if n > 0 then (phase := n; if n = 1 then (let val ignored = fill (!other) 2 in if ignored < 0 then failed := !failed + 1 else () end) else ()) else (/' \
    -e '/bufferFree (!data)/a\    bufferFree (!other);' "$src.impl" >"$c.impl"
sed -e '/^executions$/,/^end$/ {s/bufferNew 2 = 1,/bufferNew 2 = 1, bufferNew 2 = 2,/;s/bufferByte 1 0/streamRead 0 2 2 = 0, bufferByte 1 0/;s/bufferFree 1/bufferFree 1, bufferFree 2/;}' \
    -e '/^    replies bufferNew/d' \
    -e '/at both replies/i\    at reserve replies bufferNew [~1, 1]\n    at second replies bufferNew [~1, 2]' \
    -e '/step reserve .* = 1/s/to read/to second\n    step second [bufferNew 2 = ~1] to second\n    step second [bufferNew 2 = 2] to read/' \
    -e '/step read .*short/c\    step read via receive(1).short via receive(2).full to single\n    step read via receive(1).short via receive(2).short to single\n    step read via receive(1).short via receive(2).error to single\n    step read via receive(1).short via receive(2).eof to single' \
    -e '/finish done/s/bufferFree 1/bufferFree 1, bufferFree 2/' \
    -e '/conserves/d' "$src.spec" >"$c.spec"
sed -e 's/ pending .*//' -e 's/owns \[2\]/owns [2, 2]/' \
    -e 's/phase = i32 \([0-9]\), data =/phase = i32 \1, other = i64 2, data =/' \
    -e '/rank /s/both, reserve/both, second, reserve/' \
    -e '/invariant reserve/s/other = i64 2/other = i64 ~1/' \
    -e '/invariant reserve/a\  invariant second [running = true, failed = count, phase = i32 0, other = i64 ~1, data = i64 1] owns [2]' \
    "$src.proof" >"$c.proof"
build_protocol
if grep -Fq 'every completed file trace' "$tmp/claims"; then
    echo 'offered byte conservation guarantee without a descriptor policy'
    exit 1
fi
sed 's/via receive(2)/via receive(1)/g' "$c.spec" >"$tmp/alias"
cp "$tmp/alias" "$c.spec"
reject 'unjustified readable prefix'
echo 'PASS second-handle helper preserves a pending byte, same-handle overwrite rejected'
