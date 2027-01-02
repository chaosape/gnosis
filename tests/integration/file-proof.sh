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
for app in views emit; do
    p=examples/$app/$app
    "$bin/gnosis-replay" --file-proof --memory "$p.impl" "$p.spec" "$p.bind" "$p.proof" \
        "build/$app.ll" >"$work/$app.file"
    expect 0 --memory "$p.spec" "build/$app.ll" "$work/$app.file"
done
spec=examples/emit/emit.spec
cert=$work/emit.file
ir=build/emit.ll
# Flip both operands and the predicate. A second, different IR
# must establish the very same interactions and heap transitions.
sed 's/icmp sgt i64 \(%t[0-9]*\), 0/icmp slt i64 0, \1/' "$ir" >"$work/other.ll"
if cmp -s "$ir" "$work/other.ll"; then exit 1; fi
expect 0 --compare "$work/other.ll" --memory "$spec" "$ir" "$cert"
grep -q 'both decoded files' "$work/log"
sed 's/ = sub i64 \(%t[0-9]*\), 1/ = sub i64 \1, 2/' "$ir" >"$work/wrong.ll"
expect 1 --compare "$work/wrong.ll" --memory "$spec" "$ir" "$cert"
grep -q 'wrong call or reply' "$work/log"
sed 's/returns 1 clean/returns 0 clean/' "$spec" >"$work/wrong.spec"
expect 1 --memory "$work/wrong.spec" "$ir" "$cert"
grep -q 'wrong heap result' "$work/log"
for change in 's/malloc \[i64 8\] = i64 4294967296/malloc [i64 8] = i64 42/' \
              's/heap_enter \[i64/heap_enter [i32/' '/heap_free/d' \
              '/^  premise empty/,/]]$/d' 's/premise sent/premise empty/' \
              '/^  show/d' '/^  show/p' 's/show results/show unknown/'; do
    sed "$change" "$cert" >"$work/bad"
    expect 1 --memory "$spec" "$ir" "$work/bad"
done
# A valid R tree for another theorem does not prove this one.
sed '/^  show/,$d' "$cert" >"$work/bad"
sed -n '/^  show/,$ { s/show both/show results/; p; }' "$work/views.file" >>"$work/bad"
expect 1 --memory "$spec" "$ir" "$work/bad"
grep -q 'R rejected' "$work/log"
sed 's/replay "/replay "12345678901 /' "$cert" >"$work/bad"
expect 3 --memory "$spec" "$ir" "$work/bad"
sed 's/i64 8/i64 10000000000000000000/' "$cert" >"$work/bad"
expect 3 --memory "$spec" "$ir" "$work/bad"
grep -q 'ABI decimal limit' "$work/log"
awk 'BEGIN {
    print "file memory premise empty [["
    for (i=0; i<10000; i++) print "gnosis_heap_enter [i64 8] = unit,"
    print "gnosis_heap_enter [i64 8] = unit]] show results by replay \"1\" end"
}' >"$work/bad"
expect 3 --memory "$spec" "$ir" "$work/bad"
grep -q 'ABI event limit' "$work/log"
expect 3 --fuel 1 --memory "$spec" "$ir" "$cert"
expect 2 --fuel 0 --memory "$spec" "$ir" "$cert"
echo 'PASS file memory claims, replacement, stale claims, altered ABI evidence and R tree rejection'

for app in copy initial; do
    p=examples/$app/$app
    "$bin/gnosis-workflow" --interface "$p.spec" "$p.bind" >"$work/review"
    ir=build/copy.ll
    if test "$app" = initial; then
        ir=$work/initial.ll
        "$bin/gnosis-workflow" --build "$p.impl" "$p.spec" "$p.bind" "$p.proof" "$ir" >"$work/log"
    fi
    cert=$work/$app.file
    "$bin/gnosis-replay" --file-proof "$work/review" "$p.impl" "$p.proof" "$ir" >"$cert"
    mkdir "$work/$app"
    cp "$ir" "$p.spec" "$cert" "$work/$app"
    (cd "$work/$app" && CLANG=/missing "$check" --executions "$app.spec" "$app.ll" "$app.file")
    expect 3 --fuel 1 --executions "$p.spec" "$ir" "$cert"
    expect 1 --executions "$p.spec" "$ir" "$work/emit.file"
done
sed 's/prefix "A"/any/g' "$p.spec" >"$work/wrong.spec"
expect 1 --executions "$work/wrong.spec" "$ir" "$cert"
grep -q 'unspecified bytes' "$work/log"
for change in '/^    \[\],$/d' '/^    \[\],$/p' 's/i64 65,/i64 66,/' \
              's/show empty/show output/' 's/gnosis_arg_byte/gnosis_fake/'; do
    sed "$change" "$cert" >"$work/bad"
    expect 1 --executions "$p.spec" "$ir" "$work/bad"
done
sed 's/returns 2/returns 3/' "$p.spec" >"$work/wrong.spec"
expect 1 --executions "$work/wrong.spec" "$ir" "$cert"
grep -q 'wrong return status' "$work/log"
echo 'PASS standalone executions, exact pattern coverage, changed status and unspecified suffix rejection'

# Link the service part of a checked file to the reviewed API theories.
# An independently provable retry model can still disagree with this IR.
a=libraries/devices/Indicator
slot=libraries/devices/BufferSlot
line=libraries/devices/Newline
expect 0 --api "$a.spec" "$a.bind" "$a.proof" --executions "$p.spec" "$ir" "$cert"
grep -q 'Checked service paths for Devices.Indicator' "$work/log"
sed 's/= ~1 to/= ~2 to/' "$a.spec" >"$work/refusal.spec"
expect 1 --api "$work/refusal.spec" "$a.bind" "$a.proof" --executions "$p.spec" "$ir" "$cert"
grep -q 'no matching service path' "$work/log"
expect 1 --api "$a.spec" "$a.bind" "$a.proof" --api "$slot.spec" "$slot.bind" "$slot.proof" \
    --executions "$p.spec" "$ir" "$cert"
grep -q 'each device needs an established execution' "$work/log"

# The service paths in the two heap implementations are shared.
sed 's/ 65 =/ 1 =/; /step accept/a\
  step two : ready put 1 2 = 0 to ready' "$a.spec" >"$work/int.spec"
sed 's/streamPutByte/streamPutInt/' "$a.bind" >"$work/int.bind"
expect 0 --compare "$work/other.ll" --api "$work/int.spec" "$work/int.bind" "$a.proof" \
    --memory examples/emit/emit.spec build/emit.ll "$work/emit.file"
grep -q 'both decoded files' "$work/log"
sed '/step two/d' "$work/int.spec" >"$work/one.spec"
expect 1 --api "$work/one.spec" "$work/int.bind" "$a.proof" \
    --memory examples/emit/emit.spec build/emit.ll "$work/emit.file"
grep -q 'no matching service path' "$work/log"

p=examples/tallies/tallies
"$bin/gnosis-workflow" --interface "$p.spec" "$p.bind" >"$work/review"
"$bin/gnosis-replay" --file-proof "$work/review" "$p.impl" "$p.proof" build/tallies.ll >"$work/tallies.file"
joint() {
    expect "$1" --api "$2.spec" "$2.bind" "$2.proof" --api "$3.spec" "$3.bind" "$3.proof" \
        --executions "$p.spec" build/tallies.ll "$work/tallies.file"
}
joint 0 "$line" "$slot"
joint 0 "$slot" "$line"
joint 1 "$line" "$line"
grep -q 'duplicate API namespace' "$work/log"
joint 1 "$line" "$a"
grep -q 'overlapping API operation bindings' "$work/log"
expect 1 --api "$slot.spec" "$slot.bind" "$slot.proof" --executions "$p.spec" build/tallies.ll "$work/tallies.file"
grep -q 'each service call must belong to exactly one API' "$work/log"
echo 'PASS file and device paths, shared heap transcript, exact replies, active and disjoint operation bindings'
