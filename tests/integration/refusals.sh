#!/bin/sh
set -eu
wf=.lake/build/bin/gnosis-workflow
src=examples/refusals/refusals
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
c=$tmp/refusals
build/refusals
"${CC:-cc}" -std=c11 -Wall -Wextra -Werror build/refusals.o tests/integration/refusal-count.c -o "$tmp/replay"
"$tmp/replay"
.lake/build/bin/gnosis-compile "$src.impl" "$tmp/plain.ll"
cmp build/refusals.ll "$tmp/plain.ll"

prove() {
    "$wf" --prove "$c.impl" "$c.spec" "$c.bind" "$c.proof"
}
restore_client() {
    for role in impl spec bind proof; do cp "$src.$role" "$c.$role"; done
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
reject spec 's/~1, 1/~1, 1, 2/' 'uncovered reply'
reject spec '/step .* = ~1/d' 'no edge contains the counted event'
reject spec 's/bufferNew = ~1 mod/bufferNew = 1 mod/' 'edge waiting'
reject spec 's/ mod i32//' 'mod'
reject spec 's/returns count .*$/returns 0/' 'count requires'
reject spec 's/ buffer 8 start/ start/' 'owns requires'
reject proof 's/owns retired/owns empty/' 'buffer ownership differs'
reject impl 's/then refused/then 0/' 'edge waiting'
reject impl 's/n + 1/n + 0/' 'edge waiting'
# The immediate example alone cannot observe this arithmetic bug.
for role in spec proof; do sed '/^loops$/,$d' "$src.$role" >"$c.$role"; done
sed '/bind failures/d' "$src.bind" >"$c.bind"
prove >"$tmp/log" 2>&1 || { cat "$tmp/log"; exit 1; }

# A matching trace and correct result still cannot excuse a leak.
restore_client
sed 's/bufferFree h; //' "$src.impl" >"$c.impl"
sed 's/, bufferFree 1//g' "$src.spec" >"$c.spec"
sed 's/owns retired/owns live/' "$src.proof" >"$c.proof"
expect_failure 'live buffer on return'
echo 'PASS counted protocols check linked calls, modular updates and buffer release'

# Move ownership across the loop boundary. The real free now occurs
# after the loop, and the unfiltered counter includes the final success.
restore_client
sed -e 's/(bufferFree h; 0)/0/' \
    -e 's/else waiting := false/else (attempts := !attempts + 1; waiting := false)/' \
    -e '/^    !attempts$/i\    bufferFree 1;' "$src.impl" >"$c.impl"
sed -e 's/returns 0/returns 1/' \
    -e '/step waiting .*bufferFree 1/s/, bufferFree 1//' \
    -e 's/after \[\]/after [bufferFree 1]/' \
    -e 's/count bufferNew = ~1/count bufferNew/' "$src.spec" >"$c.spec"
sed 's/owns retired/owns live/' "$src.proof" >"$c.proof"
prove >"$tmp/log" 2>&1 || { cat "$tmp/log"; exit 1; }
sed 's/bufferFree 1/bufferFree 2/g' "$c.impl" >"$tmp/bad.impl"
sed 's/bufferFree 1/bufferFree 2/g' "$c.spec" >"$tmp/bad.spec"
cp "$tmp/bad.impl" "$c.impl"
cp "$tmp/bad.spec" "$c.spec"
expect_failure 'invalid resource transition'
echo 'PASS live ownership crosses the loop boundary and the exit must free the actual handle'
