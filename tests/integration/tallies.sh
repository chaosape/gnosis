#!/bin/sh
set -eu
wf=.lake/build/bin/gnosis-workflow
src=examples/tallies/tallies
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
c=$tmp/tallies

build/tallies >"$tmp/out"
printf '\n' | cmp - "$tmp/out"
"${CC:-cc}" -std=c11 -Wall -Wextra -Werror -Iruntime build/tallies.o tests/integration/tallies.c -o "$tmp/replay"
"$tmp/replay"
.lake/build/bin/gnosis-compile "$src.impl" "$tmp/plain.ll"
cmp build/tallies.ll "$tmp/plain.ll"

restore_client() {
    for role in impl spec bind proof; do cp "$src.$role" "$c.$role"; done
}
prove() {
    "$wf" --prove "$c.impl" "$c.spec" "$c.bind" "$c.proof"
}
expect_failure() {
    if prove >"$tmp/log" 2>&1; then echo "accepted mutation, expected $1"; exit 1; fi
    grep -Fq "$1" "$tmp/log" || { cat "$tmp/log"; exit 1; }
}
reject() {
    restore_client
    sed "$2" "$src.$1" >"$c.$1"
    if cmp -s "$src.$1" "$c.$1"; then echo "mutation failed"; exit 1; fi
    expect_failure "$3"
}
reject proof 's/errors = count, attempts = measure writes/errors = measure writes, attempts = count/' 'edge emit'
reject proof 's/measure writes/measure missing/' 'unknown measure'
reject proof 's/offsets \[requests = 1\]/offsets [requests = 0]/' 'balance requests fails'
reject proof 's/requests = 1, writes = 1/requests = 1, requests = 1/' 'duplicate offset'
reject proof 's/owns live/owns empty/' 'buffer ownership differs'
reject spec 's/balance writes = count/balance writes = refusals/' 'balance writes fails'
reject spec 's/balance writes = count + 1/balance writes = count + 2/' 'incorrect initial or final offset'
reject spec 's/measure writes =/measure requests =/' 'duplicate measure'
reject spec 's/balance writes = count/balance writes = missing/' 'unknown measure'
reject impl 's/errors := !errors + 1/errors := !errors + 2/' 'edge emit'
reject impl 's/!errors$/!denied/' 'expected the count'
reject impl 's/denied := !denied + 1/denied := !denied + 0/' 'edge reserve'

# The allocator has produced only handle 1. Make the script and the
# executable agree on a bad release and require the SL check to catch it.
restore_client
sed 's/bufferFree (!handle)/bufferFree 2/' "$src.impl" >"$c.impl"
sed 's/bufferFree 1/bufferFree 2/g' "$src.spec" >"$c.spec"
expect_failure 'invalid resource transition'

# Count accepted writes separately. At every join, the number of
# attempts is the sum of the successes and failures.
restore_client
sed -e '/measure writes/a\    measure successes = count streamPutByte = 0 mod i32' \
    -e 's/balance writes = count + 1/balance writes = count + successes/' "$src.spec" >"$c.spec"
sed 's/, writes = 1//' "$src.proof" >"$c.proof"
prove >"$tmp/log" 2>&1 || { cat "$tmp/log"; exit 1; }
sed 's/count + successes/count + count/' "$c.spec" >"$tmp/bad.spec"
cp "$tmp/bad.spec" "$c.spec"
expect_failure 'balance writes fails'
echo 'PASS independent counters, join equations, live buffer across calls and failure results'
