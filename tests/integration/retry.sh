#!/bin/sh
# The example schedule never fails. The induction must catch bad
# transitions that occur only when a byte has to be retried.
set -eu
wf=.lake/build/bin/gnosis-workflow
src=examples/retry/retry
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
printf 'OK\n' >"$tmp/expected"
build/retry >"$tmp/out"
cmp "$tmp/out" "$tmp/expected"
"${CC:-cc}" -Wl,--wrap=write build/retry.o build/stream-faults.o build/libgnosis-linux.a -o "$tmp/faults"
GNOSIS_WRITE_TEST=third "$tmp/faults" arbitrary arguments >"$tmp/out"
cmp "$tmp/out" "$tmp/expected"
.lake/build/bin/gnosis-compile "$src.impl" "$tmp/plain.ll"
cmp build/retry.ll "$tmp/plain.ll"

prove() {
    "$wf" --prove "$tmp/retry.impl" "$tmp/retry.spec" "$tmp/retry.bind" "$tmp/retry.proof"
}
reset_client() {
    for role in impl spec bind proof; do cp "$src.$role" "$tmp/retry.$role"; done
}
reject() {
    reset_client
    sed "$2" "$src.$1" >"$tmp/retry.$1"
    if cmp -s "$src.$1" "$tmp/retry.$1"; then echo "mutation failed"; exit 1; fi
    if prove >"$tmp/log" 2>&1; then echo "accepted $2"; exit 1; fi
    grep -Fq "$3" "$tmp/log" || { cat "$tmp/log"; exit 1; }
}
reject proof 's/second  \[running = true,  phase = i32 1/second  [running = true,  phase = i32 0/' 'invariant mismatch'
reject proof 's/done    \[running = false/done    [running = true/' 'guard must be false'
reject proof '/^loops$/,$d' 'unexpected end of source'
reject spec 's/after \[\] returns 0/after [] returns 1/' 'expected status 1'
reject spec '/finish done/i\    step hidden [] to done' 'unreachable state hidden'
reject spec '/finish done/i\    step first [] to trap' 'no exit from trap'
reject spec 's/75 = ~1/76 = ~1/' 'uncovered reply'
reject spec '/step second .*75 = ~1/d' 'uncovered reply'
reject spec '/replies streamPutByte/d' 'undeclared reply'
reject spec 's/\[~1, 0\]/[~1, 0, 1]/' 'uncovered reply'
reject spec '/replies streamPutByte/a\    replies streamPutInt [~1, 0]' 'unused reply'
reject spec '/replies streamPutByte/p' 'duplicate reply'
reject bind '/bind retries/d' 'bind every execution claim'
reject impl 's/75 < 0 then ()/75 < 0 then phase := 2/' 'edge second to second'
# Keep that exact implementation and remove just the induction claim.
for role in spec proof; do sed '/^loops$/,$d' "$src.$role" >"$tmp/retry.$role"; done
sed '/bind retries/d' "$src.bind" >"$tmp/retry.bind"
prove >"$tmp/log" 2>&1 || { cat "$tmp/log"; exit 1; }
echo 'PASS loop induction detects a skipped retry missed by the execution example'

# A second call has to offer both answers after each first answer.
reset_client
sed '/if !phase = 0 then (/a\        streamPutByte 1 42;' "$src.impl" >"$tmp/retry.impl"
sed -e 's/streamPutText 1 "OK"/streamPutText 1 "*OK"/' \
    -e '/step first /{s/\[streamPutByte/[streamPutByte 1 42 = 0, streamPutByte/;p;s/42 = 0/42 = ~1/;}' \
    "$src.spec" >"$tmp/two"
cp "$tmp/two" "$tmp/retry.spec"
prove >"$tmp/log" 2>&1 || { cat "$tmp/log"; exit 1; }
sed '/42 = ~1, streamPutByte 1 79 = ~1/d' "$tmp/two" >"$tmp/retry.spec"
if prove >"$tmp/log" 2>&1; then echo 'accepted a missing reply after failure'; exit 1; fi
grep -q 'uncovered reply' "$tmp/log" || { cat "$tmp/log"; exit 1; }
echo 'PASS loop coverage preserves all replies before the current request'

# Removing a reply from the contract as well as all its edges gives
# a different, provable property. It must invalidate a reviewed build.
reset_client
"$wf" --interface "$src.spec" "$src.bind" >"$tmp/review.json"
sed -e 's/replies streamPutByte \[~1, 0\]/replies streamPutByte [0]/' \
    -e '/step .* = ~1/d' "$src.spec" >"$tmp/retry.spec"
prove >"$tmp/log" 2>&1 || { cat "$tmp/log"; exit 1; }
if "$wf" --prove "$tmp/retry.impl" "$tmp/retry.spec" "$tmp/retry.bind" "$tmp/retry.proof" \
    --against "$tmp/review.json" >"$tmp/log" 2>&1; then
    echo 'accepted a weaker reply policy against the original review'
    exit 1
fi
grep -q 'reviewed specification, binding or dependency text has changed' "$tmp/log"
echo 'PASS reviewed loop policy rejects a provable restriction of the permitted replies'
