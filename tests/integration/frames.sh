#!/bin/sh
set -eu
wf=.lake/build/bin/gnosis-workflow
src=examples/frames/frames
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
c=$tmp/frames
build/frames >"$tmp/out"
printf 'A\n' | cmp - "$tmp/out"
"${CC:-cc}" -std=c11 -Wall -Wextra -Werror -Iruntime build/frames.o tests/integration/frames.c -o "$tmp/replay"
"$tmp/replay"
.lake/build/bin/gnosis-compile "$src.impl" "$tmp/plain.ll"
cmp build/frames.ll "$tmp/plain.ll"
"$wf" --interface "$src.spec" "$src.bind" >"$tmp/review"
echo 'PASS two callers and 512 native combinations of allocation and output failures'

restore_client() {
    for role in impl spec bind proof; do cp "$src.$role" "$c.$role"; done
}
prove() {
    "$wf" --prove "$c.impl" "$c.spec" "$c.bind" "$c.proof" "$@"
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
restore_client
prove --against "$tmp/review" >"$tmp/log"
grep -Fq 'R checked helper send' "$tmp/log"
reject bind 's/finish : i64 -> i64/finish : i32/' 'i64'
reject bind 's/finish :/keepSecond :/' 'unexpected bufferFree'
reject proof '/show send by/d' 'show'
reject proof 's/establish \[send\]/establish []/' 'send'
reject proof 's/owns \[8, retired, 16\]/owns [8, 12, 16]/' 'incorrect buffer layout'
reject spec 's/takes \[h\]/takes [h, h]/' 'duplicate handle'
reject spec 's/failed \(.*\) leaves \[h\]/failed \1 leaves []/' 'wrong handles'
reject spec '/case failed /s/returns ~1/returns 0/' 'wrong return'
reject spec '/step alternate via send(3).failed/d' 'missing helper case'
reject spec '/step second .* = ~1/d' 'uncovered reply'
reject spec '/at second /s/~1, //; /step second .* = ~1/d' 'reply policy omits'
reject spec 's/arguments h 10/arguments h 11/' 'expected streamPutByte'
reject spec 's/buffers 16/buffers 15/' 'invalid buffer size'
reject spec 's/step primary via send(1).accepted \[bufferFree 2\]/step primary via send(1).accepted [bufferFree 1]/' 'stale buffer'
reject spec 's/step primary via send(1).accepted \[bufferFree 2\]/step primary via send(1).accepted/' 'incorrect buffer layout'

# Even identical calls cannot stand in for the contracted function.
restore_client
sed -e '/^fun keepSecond/i\fun imitation (ticket : i64) (byte : i64) : i32 = if streamPutByte 1 byte < 0 then ~1 else (bufferFree ticket; 0)' \
    -e 's/val r = finish/val r = imitation/' "$src.impl" >"$c.impl"
expect_failure 'edge primary'

# Agree on the same illegal release in the ML, entry examples and
# contract. The helper still cannot take the caller's other handle.
restore_client
sed 's/bufferFree ticket; 0/bufferFree ticket; bufferFree 2; 0/' "$src.impl" >"$c.impl"
sed -e 's/bufferFree 1, bufferFree 2/bufferFree 1, bufferFree 2, bufferFree 2/' \
    -e 's/bufferFree 3, bufferFree 1/bufferFree 3, bufferFree 2, bufferFree 1/' \
    -e 's/bufferFree h/bufferFree h, bufferFree 2/' "$src.spec" >"$c.spec"
expect_failure 'helper cannot release unowned'

# Both the caller and its claimed trace try to use the transferred
# identity after a successful callee release.
restore_client
sed 's/bufferFree scratch; 0/bufferFree ticket; 0/' "$src.impl" >"$c.impl"
sed -e 's/bufferFree 1, bufferFree 2/bufferFree 1, bufferFree 1/' \
    -e '/step primary via send(1).accepted/s/bufferFree 2/bufferFree 1/' "$src.spec" >"$c.spec"
expect_failure 'stale buffer'

# Remove an error outcome from both policies and all corresponding
# helper edges. The model still allows that result at the call site.
restore_client
sed -e '/case failed/d' -e '/via send(.*).failed/d' \
    -e '0,/replies streamPutByte/s/\[~1, 0\]/[0]/' \
    -e '/at third replies/a\    at primary replies streamPutByte [0]\n    at alternate replies streamPutByte [0]' "$src.spec" >"$c.spec"
expect_failure 'reply policy omits'
echo 'PASS R helper imports, complete replies, caller frames, transfer and stale-handle checks'

# All branches at this state use the same substitution. On failure
# no buffer is released, so changing the argument leaves the calls
# identical. Both the branch coverage and the invocation must match.
reject spec '/step alternate via send(3).failed/s/send(3)/send(1)/' 'missing helper case'
reject spec '/step alternate/s/send(3)/send(2)/' 'missing live handle'
reject spec '/step primary/s/send(1)/send(0)/' 'positive handle'
reject spec 's/takes \[h\]/takes []/' 'must be taken'
reject spec 's/bufferFree h/bufferFree other/' 'declared handle'
reject spec 's/arguments h 10/arguments h h/' 'duplicate helper parameter'
reject spec '/step primary/s/send(1)/send(2)/; /step primary via send(2).accepted/s/bufferFree 2/bufferFree 1/' 'arguments or body'

# One named parameter in each argument position. The second input
# is returned unchanged. Failure returns both in exchanged order.
restore_client
sed -e 's/(byte : i64)/(loan : i64)/' -e 's/streamPutByte 1 byte/streamPutByte 1 10/' \
    -e 's/finish ticket 10/finish ticket scratch/' "$src.impl" >"$c.impl"
sed -e 's/arguments h 10 takes \[h\]/arguments h k takes [h, k]/' \
    -e 's/leaves \[h\]/leaves [k, h]/' -e 's/leaves \[\]/leaves [k]/' \
    -e 's/send(1)/send(1, 2)/' -e 's/send(3)/send(3, 1)/' "$src.spec" >"$c.spec"
prove >"$tmp/log" 2>&1 || { cat "$tmp/log"; exit 1; }
cp "$c.spec" "$tmp/pair"
sed 's/send(1, 2)/send(1, 1)/' "$tmp/pair" >"$c.spec"
expect_failure 'aliased helper handles'
sed 's/send(1, 2)/send(1, 3)/' "$tmp/pair" >"$c.spec"
expect_failure 'missing live handle'
sed 's/leaves \[k\]/leaves [h]/' "$tmp/pair" >"$c.spec"
expect_failure 'wrong handles'
# Swapping actual arguments does not change the set of live handles.
# The verified function must still be called with the right tuple.
sed 's/send(3, 1)/send(1, 3)/; /step alternate via send(1, 3).accepted/s/bufferFree 1/bufferFree 3/' \
    "$tmp/pair" >"$c.spec"
expect_failure 'arguments or body'
echo 'PASS abstract substitution, exchange, alias rejection and retired arguments'

# Consume both inputs on success. The caller no longer performs a
# release. Exact accounting includes both actions in their issued order.
sed -e 's/bufferFree ticket; 0/bufferFree ticket; bufferFree loan; 0/' \
    -e 's/bufferFree scratch; //g' "$c.impl" >"$tmp/release"
cp "$tmp/release" "$c.impl"
sed -e 's/bufferFree h\]/bufferFree h, bufferFree k]/' -e 's/leaves \[k\]/leaves []/' \
    -e '/via send/s/ \[bufferFree .\] to/ to/' "$tmp/pair" >"$c.spec"
prove >"$tmp/log" 2>&1 || { cat "$tmp/log"; exit 1; }

# Both callers now supply identity 1. Replacing the formal argument
# with 1 in the body passes those executions yet fails the universal proof.
restore_client
sed -e 's/keepFirst (!right) (!ticket)/keepFirst (!ticket) (!right)/' "$src.impl" >"$c.impl"
sed -e 's/0, bufferFree 3, bufferFree 1/0, bufferFree 1, bufferFree 3/' \
    -e '/step alternate/s/send(3)/send(1)/' \
    -e '/step alternate via send(1).accepted/s/bufferFree 1/bufferFree 3/' "$src.spec" >"$c.spec"
prove >"$tmp/log" 2>&1 || { cat "$tmp/log"; exit 1; }
sed 's/bufferFree ticket; 0/bufferFree 1; 0/' "$c.impl" >"$tmp/fixed"
cp "$tmp/fixed" "$c.impl"
expect_failure 'expected bufferFree'
# The same function satisfies the strictly narrower concrete contract.
sed -e 's/arguments h 10/arguments 1 10/' -e 's/\[h\]/[1]/g' \
    -e 's/bufferFree h/bufferFree 1/' -e 's/send(1)/send/' "$c.spec" >"$tmp/concrete"
cp "$tmp/concrete" "$c.spec"
prove >"$tmp/log" 2>&1 || { cat "$tmp/log"; exit 1; }
echo 'PASS universal helper proof rejects specialization to all observed inputs'

# After consuming a symbolic handle, a later request still has to
# cover all replies for that exact prefix. Both results end the call.
restore_client
sed 's/bufferFree ticket; 0/bufferFree ticket; if streamPutByte 1 byte < 0 then 0 else 0/' \
    "$src.impl" >"$c.impl"
sed -e 's/0, bufferFree 1, bufferFree 2/0, bufferFree 1, streamPutByte 1 10 = 0, bufferFree 2/' \
    -e 's/0, bufferFree 3, bufferFree 1/0, bufferFree 3, streamPutByte 1 10 = ~1, bufferFree 1/' \
    -e '/case accepted/s/bufferFree h\]/bufferFree h, streamPutByte 1 10 = 0]/' \
    -e '/case accepted/a\    case lastError [streamPutByte 1 10 = 0, bufferFree h, streamPutByte 1 10 = ~1] returns 0 leaves []' \
    -e '/step primary via send(1).accepted/a\    step primary via send(1).lastError [bufferFree 2] to done' \
    -e '/step alternate via send(3).accepted/a\    step alternate via send(3).lastError [bufferFree 1] to done' \
    "$src.spec" >"$c.spec"
prove >"$tmp/log" 2>&1 || { cat "$tmp/log"; exit 1; }
sed '/lastError/d' "$c.spec" >"$tmp/missing"
cp "$tmp/missing" "$c.spec"
expect_failure 'uncovered reply to streamPutByte in helper send'
echo 'PASS response coverage after a symbolic release'

# Reuse the unary output helper in the counter example. No handles
# cross its interface. The caller owns the allocation throughout.
other=examples/tallies/tallies
cp "$other.impl" "$c.impl"
cat "$other.bind" >"$c.bind"
echo 'bind emitByte = newline : i32 -> i32' >>"$c.bind"
cat >"$tmp/contract" <<'SPEC'
helpers
  def emitByte = argument 1 takes []
    replies streamPutByte [~1, 0]
    case failed [streamPutByte 1 10 = ~1] returns ~1 leaves []
    case accepted [streamPutByte 1 10 = 0] returns 0 leaves []
  end
end
SPEC
sed -e '/^loops$/,$d' "$other.spec" >"$c.spec"
cat "$tmp/contract" >>"$c.spec"
sed -n '/^loops$/,$p' "$other.spec" | sed -e 's/buffer 8 start/buffers 8 start/' \
    -e 's/step emit \[streamPutByte 1 10 = ~1\]/step emit via emitByte.failed/' \
    -e 's/step emit \[streamPutByte 1 10 = 0\]/step emit via emitByte.accepted/' >>"$c.spec"
sed -e '/^loops$/i\helpers\n  establish [emitByte]\n  show emitByte by emitByte\nend' \
    -e 's/owns empty/owns []/; s/owns live/owns [8]/' "$other.proof" >"$c.proof"
prove >"$tmp/log" 2>&1 || { cat "$tmp/log"; exit 1; }
# A borrowed handle must really exist, even if it is never accessed.
sed -e 's/takes \[\]/takes [2]/' -e 's/leaves \[\]/leaves [2]/' "$c.spec" >"$tmp/borrow"
cp "$tmp/borrow" "$c.spec"
expect_failure 'missing live handle'
echo 'PASS unary helper reuse with independent counters and a caller-owned buffer'
