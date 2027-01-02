#!/bin/sh
set -eu
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
bin=$PWD/.lake/build/bin
check=$bin/gnosis-file-check
expect() {
    code=$1
    shift
    result=0
    "$check" "$@" >"$work/log" 2>&1 || result=$?
    if test "$code" != "$result"; then
        cat "$work/log"
        echo "expected $code, got $result for $*" >&2
        exit 1
    fi
}
for app in retry refusals tallies frames relay drain copy; do
    p=examples/$app/$app
    "$bin/gnosis-workflow" --interface "$p.spec" "$p.bind" >"$work/$app.review"
    "$bin/gnosis-replay" --file-proof --loops "$work/$app.review" "$p.impl" "$p.proof" \
        "build/$app.ll" >"$work/$app.file"
    expect 0 --loops "$p.spec" "build/$app.ll" "$work/$app.file"
    grep -q 'accepted loops claims' "$work/log"
done

# The last example is a closed byte-conserving protocol. Change the
# implementation of its private read helper without changing its calls.
grep -q 'continuations between calls' "$work/log"
sed 's/icmp eq i64 \(%t[0-9]*\), 2/icmp eq i64 2, \1/' build/copy.ll >"$work/equal.ll"
if cmp -s "$work/equal.ll" build/copy.ll; then exit 1; fi
expect 0 --compare "$work/equal.ll" --loops examples/copy/copy.spec build/copy.ll "$work/copy.file"
grep -q 'same completed interactions' "$work/log"
sed 's/icmp eq i64 \(%t[0-9]*\), 2/icmp eq i64 \1, 1/' build/copy.ll >"$work/short.ll"
expect 1 --compare "$work/short.ll" --loops examples/copy/copy.spec build/copy.ll "$work/copy.file"
grep -q 'edge read to both' "$work/log"

p=examples/retry/retry
cert=$work/retry.file
ir=build/retry.ll
# This branch still works on immediate success. It advances on -1,
# violating the self edge that must leave the first byte pending.
sed 's/icmp slt i32 \(%t[0-9]*\), 0/icmp slt i32 \1, -1/' "$ir" >"$work/bad.ll"
"$bin/gnosis-replay" --file-proof "$work/retry.review" "$p.impl" "$p.proof" "$ir" >"$work/finite"
expect 0 --executions "$p.spec" "$work/bad.ll" "$work/finite"
expect 1 --loops "$p.spec" "$work/bad.ll" "$cert"
grep -q 'edge first to first: invariant fails' "$work/log"
expect 1 --compare "$work/bad.ll" --loops "$p.spec" "$ir" "$cert"
expect 1 --loops "$p.spec" "$ir" "$work/finite"
expect 3 --fuel 1 --loops "$p.spec" "$ir" "$cert"
grep -q 'IR slice fuel exhausted' "$work/log"
sed '/step first .*~1/d' "$p.spec" >"$work/bad.spec"
expect 1 --loops "$work/bad.spec" "$ir" "$cert"
grep -q 'uncovered reply' "$work/log"
sed 's/after \[\] returns 0/after [] returns 1/' "$p.spec" >"$work/bad.spec"
expect 1 --loops "$work/bad.spec" "$ir" "$cert"
grep -q 'wrong loop status' "$work/log"
for change in 's/label 0/label 888/' 's/running = true/running = false/' \
    's/phase = i32 1/phase = count/' '/premise writes/d' '/show retries/d' \
    's/show retries/show wrong/' '/compose by/d' 's/compose by replay ".*/compose by replay "0"/'; do
    sed "$change" "$cert" >"$work/bad"
    expect 1 --loops "$p.spec" "$ir" "$work/bad"
done
# Both are real R trees. Swapping their obligations must fail.
awk '
  /  compose / { composition = $0; next }
  /  premise / { premise = $0; next }
  /  show / {
    sub("show retries by", "compose by")
    print
    print premise
    sub("compose by", "show retries by", composition)
    print composition
    next
  }
  {print}
' "$cert" >"$work/bad"
expect 1 --loops "$p.spec" "$ir" "$work/bad"
grep -q 'R rejected loop composition' "$work/log"

# A different layout, guard, and R proof under one unchanged spec.
other=examples/retry/countdown
api=examples/retry/output
"$bin/gnosis-workflow" --build "$other.impl" "$p.spec" "$p.bind" "$other.proof" "$work/count.ll"
"$bin/gnosis-replay" --file-proof --loops "$work/retry.review" "$other.impl" "$other.proof" \
    "$work/count.ll" >"$work/count.file"
expect 1 --compare "$work/count.ll" --loops "$p.spec" "$ir" "$cert"
expect 0 --compare "$work/count.ll" --using "$work/count.file" \
    --api "$api.spec" "$api.bind" "$api.proof" --loops "$p.spec" "$ir" "$cert"
grep -q 'both decoded files' "$work/log"
grep -q 'Examples.Retry.Output' "$work/log"
if grep -q 'same completed interactions' "$work/log"; then exit 1; fi
expect 1 --using "$work/count.file" --loops "$p.spec" "$ir" "$cert"

# Both files prove a disjunction, using different alternatives. Even
# though the immediate branch allows the faulty file, the comparison
# cannot transfer the original refusal guarantee to that file.
sed -n '/^  def writes/,/^  end/p' "$p.spec" | sed -e 's/def writes/def immediate/' \
    -e 's/\[~1, 0\]/[0]/' -e '/= ~1/d' >"$work/extra"
sed '/^  ensures retries/,$d' "$p.spec" >"$work/either.spec"
cat "$work/extra" >>"$work/either.spec"
printf '%s\n' '  ensures retries : (writes or immediate)' end >>"$work/either.spec"
"$bin/gnosis-workflow" --interface "$work/either.spec" "$p.bind" >"$work/either.review"
sed 's/by writes/by left writes/' "$p.proof" >"$work/left.proof"
sed 's/\[writes\]/[immediate]/; s/by writes/by right immediate/' "$p.proof" >"$work/right.proof"
for side in left right; do
    "$bin/gnosis-replay" --file-proof --loops "$work/either.review" "$p.impl" "$work/$side.proof" \
        "$ir" >"$work/$side.file"
done
expect 0 --loops "$work/either.spec" "$work/bad.ll" "$work/right.file"
expect 1 --compare "$work/bad.ll" --using "$work/right.file" --loops "$work/either.spec" "$ir" "$work/left.file"
grep -q 'loop premise mismatch' "$work/log"

a=libraries/devices/BufferSlot
b=libraries/devices/Newline
together() {
    expect "$1" --api "$a.spec" "$a.bind" "$a.proof" --api "$2" "$b.bind" "$b.proof" \
        --loops examples/tallies/tallies.spec build/tallies.ll "$work/tallies.file"
}
together 0 "$b.spec"
sed '/step refused/d' "$b.spec" >"$work/line.spec"
together 1 "$work/line.spec"
grep -q 'Newline: no closed API simulation' "$work/log"
expect 1 --api "$api.spec" "$api.bind" "$api.proof" --api "$a.spec" "$a.bind" "$a.proof" \
    --loops "$p.spec" "$ir" "$cert"
grep -q 'each device needs an established execution' "$work/log"

reject() {
    sed "$2" "$work/$1.file" >"$work/bad"
    expect 1 --loops "examples/$1/$1.spec" "build/$1.ll" "$work/bad"
    grep -q "$3" "$work/log"
}
reject tallies 's/errors = count/errors = measure writes/g' 'invariant fails'
reject frames 's/owns \[8, 12\]/owns [8]/' 'incorrect buffer layout'
reject copy '/rank/d' 'progress requires a rank'
reject copy 's/pending 1 1 1/pending 1 0 1/' 'incorrect pending range'
echo 'PASS independent loop replay, replacement, devices, IR branches and resource invariants'
