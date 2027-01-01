#!/bin/sh
set -eu
wf=.lake/build/bin/gnosis-workflow
src=examples/drain/drain
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
c=$tmp/drain
printf '\000\377abc' | build/drain >"$tmp/out"
test ! -s "$tmp/out"
build/drain </dev/null
rc=0
build/drain <&- || rc=$?
test "$rc" = 1
"${CC:-cc}" -std=c11 -Wall -Wextra -Werror -Iruntime build/drain.o tests/integration/drain.c -o "$tmp/replay"
"$tmp/replay"
echo 'PASS binary input, EOF, closed stdin and 512 short/full read schedules'
prove() {
    "$wf" --prove "$c.impl" "$c.spec" "$c.bind" "$c.proof"
}
expect_failure() {
    if prove >"$tmp/log" 2>&1; then echo "accepted mutation, expected $1"; exit 1; fi
    grep -Fq "$1" "$tmp/log" || { echo "expected $1"; cat "$tmp/log"; exit 1; }
}
for role in impl spec bind proof; do cp "$src.$role" "$c.$role"; done
# A constant that happens to match the only caller is insufficient.
sed 's/streamRead 0 h 2/streamRead 0 1 2/' "$src.spec" >"$c.spec"
expect_failure 'owned handle'
sed '/case full/s/leaves \[h\]/leaves []/' "$src.spec" >"$c.spec"
expect_failure 'wrong handles'
sed '/step read/s/receive(1)/receive(2)/' "$src.spec" >"$c.spec"
expect_failure 'missing live handle'
sed '/case short/d; /step read .*short/d; /replies streamRead/s/, 1,/,/' "$src.spec" >"$c.spec"
expect_failure 'reply policy omits'
sed 's/bufferNew 2/bufferNew 1/g' "$src.spec" >"$c.spec"
sed 's/bufferNew 2/bufferNew 1/g' "$src.impl" >"$c.impl"
sed 's/owns \[2\]/owns [1]/' "$src.proof" >"$c.proof"
expect_failure 'exceeds its allocation'
echo 'PASS helper input ownership, reply coverage and actual allocation size'

# Independently exercise direct caller reads with the same specification.
plain=$tmp/plain
sed -e '/^helpers$/,/^end$/d' \
    -e 's/via receive(1).full/[streamRead 0 1 2 = 2]/' \
    -e 's/via receive(1).short/[streamRead 0 1 2 = 1]/' \
    -e 's/via receive(1).eof/[streamRead 0 1 2 = 0]/' \
    -e 's/via receive(1).error/[streamRead 0 1 2 = ~1]/' "$src.spec" >"$plain.spec"
sed '/^fun fill /,/^  end$/d; s/fill (!data) 2/streamRead 0 (!data) 2/' "$src.impl" >"$plain.impl"
sed '/^helpers$/,/^end$/d' "$src.proof" >"$plain.proof"
sed '/^bind receive /d' "$src.bind" >"$plain.bind"
src=$plain
for role in impl spec bind proof; do cp "$src.$role" "$c.$role"; done
prove >"$tmp/log" 2>&1 || { cat "$tmp/log"; exit 1; }
# Delete the edge and its policy entry together. Neither can hide a
# reply admitted by the underlying SL service.
for n in '~1' 0 1 2; do
    sed -e "s/returns count streamRead = ~1 mod i32/returns count streamRead mod i32/" -e "/step read .* = $n\]/d" -e "/replies streamRead/s/ $n, / /" \
        -e "/replies streamRead/s/\\[$n, /[/" -e "/replies streamRead/s/, $n\\]/]/" \
        "$src.spec" >"$c.spec"
    expect_failure 'reply policy omits'
done
sed -e '/step read .* = 1\]/d' -e '/replies streamRead/s/, 1,/, 3,/' "$src.spec" >"$c.spec"
expect_failure 'uncovered reply'
sed 's/\[~1, 0, 1, 2\]/[~1, 0, 1, 2, 3]/; /step read .* = 2\]/a\    step read [streamRead 0 1 2 = 3] to read' \
    "$src.spec" >"$c.spec"
expect_failure 'invalid streamRead count'

# Agree on an oversized request in every source file, including the
# required executions. Reject before allocating a table of replies.
for n in 0 3 9223372036854775807; do
    sed "s/streamRead 0 1 2/streamRead 0 1 $n/g" "$src.spec" >"$c.spec"
    sed "s/streamRead 0 (!data) 2/streamRead 0 (!data) $n/" "$src.impl" >"$c.impl"
    expect_failure 'within its allocation'
done
cp "$src.impl" "$c.impl"
sed '/step read/s/streamRead 0 1/streamRead 0 2/' "$src.spec" >"$c.spec"
expect_failure 'live buffer'
sed '/step reserve .* = 1\]/s/ = 1\]/ = 1, bufferFree 1]/' "$src.spec" >"$c.spec"
sed 's/owns \[2\]/owns [retired]/' "$src.proof" >"$c.proof"
expect_failure 'live buffer'
echo 'PASS pool read bounds, reply domain, absent and retired buffers'

# Read into a loan before passing it to both helpers. The first
# helper must preserve any received bytes in handle 1. The second
# helper releases it on success and returns it unchanged on error.
src=examples/relay/relay
cp "$src.bind" "$c.bind"
sed 's/if !private < 0 then private := bufferNew 16/if !private < 0 then (private := bufferNew 16; if !private < 0 then () else (let val n = streamRead 0 (!ticket) 1 in () end))/' \
    "$src.impl" >"$c.impl"
sed -e 's/bufferNew 16 = 3\]/bufferNew 16 = 3, streamRead 0 1 1 = 1]/' \
    "$src.spec" >"$tmp/with-read"
sed -e '/at third replies/a\    at third replies streamRead [~1, 0, 1]' \
    -e '/step third .* = 3,/a\    step third [bufferNew 16 = 3, streamRead 0 1 1 = ~1] to emit\n    step third [bufferNew 16 = 3, streamRead 0 1 1 = 0] to emit' \
    "$tmp/with-read" >"$c.spec"
cp "$src.proof" "$c.proof"
prove >"$tmp/log" 2>&1 || { cat "$tmp/log"; exit 1; }
echo 'PASS loan of a buffer containing arbitrary input through two verified helpers'

# Make the read itself a verified call between the two releases.
# The ticket is live after either outcome of offer. Scratch is not.
sed -e '/^fun gnosis_main/i\fun fill (data : i64) (size : i64) : i32 = let val n = streamRead 0 data size in if n < 0 then ~1 else 0 end' \
    -e '/val last = newline/i\          val input = fill (!ticket) 1' "$src.impl" >"$c.impl"
sed -e '/^helpers$/a\  def readOne = arguments h 1 takes [h]\n    replies streamRead [~1, 0, 1]\n    case byte [streamRead 0 h 1 = 1] returns 0 leaves [h]\n    case eof [streamRead 0 h 1 = 0] returns 0 leaves [h]\n    case error [streamRead 0 h 1 = ~1] returns ~1 leaves [h]\n  end' \
    -e '/^    streamPutByte 1 10 =/s/streamPutByte/streamRead 0 1 1 = 1, streamPutByte/' \
    -e '/at third replies/a\    at emit replies streamRead [~1, 0, 1]' "$src.spec" |
    awk '/step emit/ {
        for (i = 1; i <= 3; i++) {
            x = $0
            sub(/via finish/, "via readOne(1)." (i == 1 ? "byte" : i == 2 ? "eof" : "error") " via finish", x)
            print x
        }
        next
    } { print }' >"$c.spec"
echo 'bind readOne = fill : i64 -> i64 -> i32' >>"$c.bind"
sed -e 's/establish \[offer, finish\]/establish [readOne, offer, finish]/' \
    -e '/show offer by/i\  show readOne by readOne' "$src.proof" >"$c.proof"
prove >"$tmp/log" 2>&1 || { cat "$tmp/log"; exit 1; }
cp "$c.spec" "$tmp/three"
sed 's/readOne(1)/readOne(2)/g' "$tmp/three" >"$c.spec"
expect_failure 'previously released handle'
sed '/offer(1, 2).accepted via readOne(1).byte via finish(1).failed/d' "$tmp/three" >"$c.spec"
expect_failure 'missing helper case finish.failed'
echo 'PASS input between helper calls preserves the remaining ownership obligations'

# Exercise sequential reads in one branch. All nine pairs are
# required, including an error after an earlier successful read.
sed 's/let val n = streamRead/let val first = streamRead 0 data size val n = streamRead/' \
    "$c.impl" >"$tmp/double"
cp "$tmp/double" "$c.impl"
awk '
    /case .*streamRead 0 h/ {
        for (i = 1; i <= 3; i++) {
            x = $0
            sub(/case /, "case prior" i, x)
            sub(/\[streamRead/, "[streamRead 0 h 1 = " (i == 1 ? 1 : i == 2 ? 0 : "~1") ", streamRead", x)
            print x
        }
        next
    }
    /step emit/ {
        for (i = 1; i <= 3; i++) {
            x = $0
            sub(/readOne\(1\)\./, "readOne(1).prior" i, x)
            print x
        }
        next
    }
    { sub(/streamRead 0 1 1 = 1,/, "streamRead 0 1 1 = 1, streamRead 0 1 1 = 1,"); print }
' "$tmp/three" >"$c.spec"
prove >"$tmp/log" 2>&1 || { cat "$tmp/log"; exit 1; }
sed '/prior1error/d' "$c.spec" >"$tmp/omitted"
cp "$tmp/omitted" "$c.spec"
expect_failure 'uncovered reply to streamRead in helper readOne'
echo 'PASS two reads in one helper require every pair of replies'
