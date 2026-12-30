#!/bin/sh
set -eu

root=$PWD
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
export WF=$root/.lake/build/bin/gnosis-workflow
export RUNTIME=$root/build/libgnosis-linux.a
export LIB=$tmp/lib
export CLANG=${CLANG:-$(command -v clang || printf '%s/bin/clang' "$(lean --print-prefix)")}
export OUT=$tmp/out
export REVIEW="--against $tmp/approved.json"
mkdir "$LIB"
cp libraries/streams/Writer.spec libraries/streams/Writer.bind "$LIB"
cp -R tests/integration/stream-client "$tmp/client"
cd "$tmp/client"
set -- "$LIB/Writer.spec" "$LIB/Writer.bind"
"$WF" --interface Copy.spec Copy.bind --writer "$@" >"$tmp/approved.json"
"$WF" --check-caller Copy.impl Copy.spec Copy.bind Copy.proof --writer "$@" --against "$tmp/approved.json"

# The provider implementation and proof are not available here.
make -s "$OUT/client.o"
grep -q '^declare i32 @Streams.Writer.send(i64, i64)' "$OUT/client.ll"
grep -q 'call i32 @Streams.Writer.send(' "$OUT/client.ll"
cp -p "$OUT/client.o" "$tmp/original.o"
printf 'AB\000CD\377xyz\n' >"$tmp/data"
cat >"$tmp/inputs" <<'EOF'
scenarios copy capacity 8
case binary = [stdin [0, 255, 65]]
case partial = [file [65, 66, 67], file [68]] with writeError 2
case noProgress = [stdin [65]] with zeroWrite 0
EOF
cat >"$tmp/replies" <<'EOF'
replies copy
case binary = [read 3 [1, 2]]
case partial = [read 3 [2, error]]
case noProgress = [read 1 [0]]
EOF
for variant in "$root/libraries/streams/Writer" Countdown; do
    cp "$variant.impl" "$LIB/Writer.impl"
    cp "$variant.proof" "$LIB/Writer.proof"
    "$WF" --check-writer "$LIB/Writer.impl" "$@" "$LIB/Writer.proof"
    "$WF" --replay-streams Copy.impl "$tmp/inputs" "$tmp/replies" \
        --writer "$LIB/Writer.impl" "$@" "$LIB/Writer.proof"
    make -sj2 all check
    make -sq all
    cmp "$tmp/original.o" "$OUT/client.o"
    test ! "$OUT/client.o" -nt "$tmp/original.o"
    "$OUT/copy" <"$tmp/data" >"$tmp/actual"
    cmp "$tmp/data" "$tmp/actual"
    "$WF" --build Copy.impl Copy.spec Copy.bind Copy.proof "$tmp/combined.ll" \
        --writer "$LIB/Writer.impl" "$@" "$LIB/Writer.proof" --against "$tmp/approved.json"
    if test "$variant" != Countdown; then
        cp "$OUT/writer.ll" "$tmp/previous.ll"
    fi
done

reject() {
    message=$1
    shift
    status=0
    "$@" >"$tmp/log" 2>&1 || status=$?
    if test "$status" -ne 1 || ! grep -Fq "$message" "$tmp/log"; then
        cat "$tmp/log" >&2
        echo "expected rejection for $message" >&2
        exit 1
    fi
}

# A blocked writer may fail with pending bytes. The join case only has
# evidence that the prior input ran to completion.
sed 's/ensures drained : not stopped io/ensures drained : failed io/' Copy.spec >"$tmp/False.spec"
reject "obligation 'drained'" "$WF" --check-caller Copy.impl "$tmp/False.spec" Copy.bind Copy.proof \
    --writer "$@"
sed 's/mp (second prior) running/mp (second later) running/' Copy.proof >"$tmp/Bad.proof"
reject "lemma 'kept': join" "$WF" --check-caller Copy.impl Copy.spec Copy.bind "$tmp/Bad.proof" \
    --writer "$@"

reject 'writer IR differs' "$WF" --check-link Copy.impl Copy.spec Copy.bind Copy.proof \
    "$OUT/client.ll" "$tmp/previous.ll" --writer "$LIB/Writer.impl" "$@" "$LIB/Writer.proof"
printf '\n' >>"$LIB/Writer.spec"
reject 'text has changed' "$WF" --check-caller Copy.impl Copy.spec Copy.bind Copy.proof \
    --writer "$@" --against "$tmp/approved.json"
cp "$tmp/combined.ll" "$tmp/old.ll"
reject 'writer control differs' "$WF" --build Copy.impl Copy.spec Copy.bind Copy.proof \
    "$tmp/combined.ll" --writer "$LIB/Writer.impl" "$@" "$root/libraries/streams/Writer.proof"
cmp "$tmp/combined.ll" "$tmp/old.ll"
echo 'PASS separate writer replacement, fresh verification, stale IR and stale review rejection'
