#!/bin/sh
set -eu
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
bin=.lake/build/bin
check=$bin/gnosis-replay
wf=$bin/gnosis-workflow
expect() {
    rc=$1
    shift
    status=0
    "$@" >"$work/log" 2>&1 || status=$?
    if test "$rc" != "$status"; then cat "$work/log"; echo "expected $rc for $*" >&2; exit 1; fi
}
for name in copy buffers; do
    p=examples/$name/$name
    "$wf" --interface "$p.spec" "$p.bind" >"$work/review"
    CLANG=/missing "$check" "$work/review" "$p.impl" "$p.proof" "build/$name.ll"
    printf '\n' | cat "build/$name.ll" - > "$work/different.ll"
    expect 1 "$check" "$work/review" "$p.impl" "$p.proof" "$work/different.ll"
    grep -q 'differs from checked program' "$work/log"
    if test "$name" = copy; then
        expect 3 "$check" --fuel 1 "$work/review" "$p.impl" "$p.proof" "build/$name.ll"
        grep -q 'fuel exhausted' "$work/log"
    fi
done
head -c 8388609 /dev/zero >"$work/large"
expect 3 "$check" "$work/large" a b c
expect 3 "$wf" --interface "$work/large" "$p.bind"
echo 'PASS independent release replay, artifact mismatch, execution budget and input limit'

api=libraries/devices/Request
"$wf" --api "$api.spec" "$api.proof"
sed 's/= ~1 to failed/= ~1 to invalid/' "$api.spec" >"$work/bad.spec"
expect 1 "$wf" --api "$work/bad.spec" "$api.proof"
sed 's/submit 1 = true/submit 1 = 2/' "$api.spec" >"$work/bad.spec"
expect 1 "$wf" --api "$work/bad.spec" "$api.proof"
sed 's/pair success failure/pair success success/' "$api.proof" >"$work/bad.proof"
expect 1 "$wf" --api "$api.spec" "$work/bad.proof"
echo 'PASS API invariant, operation typing and distinct path claims'

provider=libraries/devices/Poller
bind_api() {
    "$wf" --api "$api.spec" "$1" "$api.proof" --provider "$2" "$provider.proof"
}
bind_api "$api.bind" "$provider.spec" >"$work/log"
grep -Fq 'Devices.Poller refines Devices.Request for finite modeled traces' "$work/log"
# Both providers below still prove their own two paths. One changes an
# answer. The other adds a behavior outside either sample path.
sed 's/check = ~1/check = ~2/' "$provider.spec" >"$work/wrong.spec"
"$wf" --api "$work/wrong.spec" "$provider.proof" >"$work/log"
expect 1 bind_api "$api.bind" "$work/wrong.spec"
grep -Fq 'provider step fail has no matching API step' "$work/log"
sed '/step start/a\  step extra : queued check = ~1 to done' "$provider.spec" >"$work/extra.spec"
"$wf" --api "$work/extra.spec" "$provider.proof" >"$work/log"
expect 1 bind_api "$api.bind" "$work/extra.spec"
grep -Fq 'provider step extra has no matching API step' "$work/log"
sed 's/state free = idle/state free = ready/' "$api.bind" >"$work/wrong.bind"
expect 1 bind_api "$work/wrong.bind" "$provider.spec"
grep -Fq 'initial states disagree' "$work/log"
sed '/state working/d' "$api.bind" >"$work/wrong.bind"
expect 1 bind_api "$work/wrong.bind" "$provider.spec"
grep -Fq 'map every provider state' "$work/log"
sed 's/operation enqueue : \[i64\]/operation enqueue : [i32]/' "$provider.spec" >"$work/narrow.spec"
expect 1 bind_api "$api.bind" "$work/narrow.spec"
grep -Fq 'signatures disagree' "$work/log"
sed '/bind collect/d' "$api.bind" >"$work/wrong.bind"
expect 1 bind_api "$work/wrong.bind" "$provider.spec"
grep -Fq 'signatures disagree' "$work/log"
# A missing provider or a misplaced external binding cannot skip simulation.
expect 1 "$wf" --api "$api.spec" "$api.bind" "$api.proof"
sink=libraries/devices/Indicator
"$wf" --api "$sink.spec" "$sink.bind" "$sink.proof" >"$work/log"
grep -Fq 'put = streamPutByte (gnosis_stream_put_byte)' "$work/log"
grep -Fq 'External behavior is assumed' "$work/log"
sed 's/streamPutByte/streamClose/' "$sink.bind" >"$work/wrong.bind"
expect 1 "$wf" --api "$sink.spec" "$work/wrong.bind" "$sink.proof"
grep -Fq 'signature mismatch' "$work/log"
sed 's/streamPutByte/noSuchOp/' "$sink.bind" >"$work/wrong.bind"
expect 1 "$wf" --api "$sink.spec" "$work/wrong.bind" "$sink.proof"
grep -Fq 'unknown stream operation' "$work/log"
echo 'PASS API simulation, complete signatures, unmatched replies and external assumption reporting'
initial=examples/initial/initial
"$wf" --build "$initial.impl" "$initial.spec" "$initial.bind" "$initial.proof" "$work/initial.ll"
connect_program() {
    "$wf" --api "$1" "$sink.bind" "$sink.proof" --program "$2.impl" "$2.spec" "$2.bind" "$2.proof" "$3"
}
connect_program "$sink.spec" "$initial" "$work/initial.ll"
expect 1 connect_program "$sink.spec" "$initial" build/copy.ll
grep -q 'supplied IR differs' "$work/log"
# The API proof alone permits a different refusal. The client needs the exact reply.
sed 's/65 = ~1/65 = ~2/' "$sink.spec" >"$work/other.spec"
"$wf" --api "$work/other.spec" "$sink.bind" "$sink.proof" >"$work/log"
expect 1 connect_program "$work/other.spec" "$initial" "$work/initial.ll"
grep -q "fact 'refused': no matching API path" "$work/log"
# An argument-only case cannot certify device use, even with unused device cases.
cp "$initial.impl" "$work/silent.impl"
sed '/ensures output/d' "$initial.spec" >"$work/silent.spec"
sed '/bind output/d' "$initial.bind" >"$work/silent.bind"
sed 's/missing, accepted, refused/missing/; /show output/d' "$initial.proof" >"$work/silent.proof"
expect 1 connect_program "$sink.spec" "$work/silent" "$work/initial.ll"
grep -q 'no established execution invokes the API' "$work/log"
# The first matching transition leads nowhere. A later one accepts the full schedule.
sed 's/api \[ready\]/api [ready, dead, middle, last]/
    /step refuse/a\
  step wrong : ready put 1 79 = 0 to dead\
  step first : ready put 1 79 = 0 to middle\
  step next : middle put 1 75 = 0 to last\
  step finish : last put 1 10 = 0 to ready
' "$sink.spec" >"$work/ordered.spec"
# The example execution succeeds, but there is no continuation for refusals.
expect 1 connect_program "$work/ordered.spec" examples/retry/retry build/retry.ll
grep -q "fact 'writes': no closed API simulation" "$work/log"
sed 's/next : middle/next : ready/' "$work/ordered.spec" >"$work/disconnected.spec"
expect 1 connect_program "$work/disconnected.spec" examples/retry/retry build/retry.ll
grep -q "fact 'once': no matching API path" "$work/log"
echo 'PASS API paths for actual execution claims, replies, nondeterminism, order, activity and IR'

a=examples/retry/output
p=examples/retry/retry
other=examples/retry/countdown
check_output() {
    "$wf" --api "$1" "$a.bind" "$a.proof" --program "$2.impl" "$p.spec" "$p.bind" "$2.proof" "$3"
}
check_output "$a.spec" "$p" build/retry.ll
"$wf" --build "$other.impl" "$p.spec" "$p.bind" "$other.proof" "$work/other.ll"
check_output "$a.spec" "$other" "$work/other.ll"
# Keep the ordinary execution and the device's delayed path intact.
# Refusing the final byte now resets the device before the next retry.
sed 's/retryEnd : afterK send 1 10 = ~1 to afterK/retryEnd : afterK send 1 10 = ~1 to ready/' \
    "$a.spec" >"$work/lost.spec"
"$wf" --api "$work/lost.spec" "$a.bind" "$a.proof" >"$work/log"
expect 1 check_output "$work/lost.spec" "$p" build/retry.ll
grep -q "fact 'writes': no closed API simulation" "$work/log"
# The first matching edge can reach a state with no continuation.
sed '/step sendO/i\  step abandon : ready send 1 79 = 0 to complete' "$a.spec" >"$work/choice.spec"
check_output "$work/choice.spec" "$p" build/retry.ll
sed 's/api \[ready/api [x1,x2,x3,x4,ready/' "$a.spec" >"$work/large.spec"
expect 3 check_output "$work/large.spec" "$p" build/retry.ll
grep -q 'API simulation budget exceeded' "$work/log"
# The simulation must account for both surrounding calls. The device
# starts outside the loop relation and only allows close after exit.
w=$work/bracket
sed '/^  in$/a\    streamPutByte 1 60;
    /^    0$/i\    streamPutByte 1 62;
' "$p.impl" > "$w.impl"
sed 's/before \[\]/before [streamPutByte 1 60 = 0]/
    s/after \[\]/after [streamPutByte 1 62 = 0]/
    s/1 "OK"/1 "<OK"/
    s/1 10 = 0\] returns/1 10 = 0, streamPutByte 1 62 = 0] returns/' "$p.spec" >"$w.spec"
sed 's/api \[ready/api [begin, ready/;s/initial ready/initial begin/;s/path \[sendO/path [open, sendO/
    /step sendO/i\  step open : begin send 1 60 = 0 to ready\n  step close : complete send 1 62 = 0 to complete
' "$a.spec" >"$w.device"
"$wf" --build "$w.impl" "$w.spec" "$p.bind" "$p.proof" "$w.ll"
"$wf" --api "$w.device" "$a.bind" "$a.proof" --program "$w.impl" "$w.spec" "$p.bind" "$p.proof" "$w.ll"
echo 'PASS finite loop simulation, retries and alternative device successors for both clients'


p=examples/buffers/buffers
sed -e 's/if second < 0 then/case second < 0 of false => (bufferFree second; bufferFree (!first); 0) | true =>/' \
    -e '/else (bufferFree second/d' "$p.impl" >"$work/case.impl"
"$wf" --build "$work/case.impl" "$p.spec" "$p.bind" "$p.proof" "$work/case.ll"
"$check" "$work/review" "$work/case.impl" "$p.proof" "$work/case.ll"
cmp build/buffers.ll "$work/case.ll"
cat >"$work/match.impl" <<'ML'
namespace Test.Match
import Gnosis.Stream
fun gnosis_main (argc : i32) : i32 =
  case streamPutByte 1 65 of ~1 => 1 | 0 => 2 | _ =>
    case argc of 0 => 3 | 1 => 0 | _ => 4
ML
"$bin/gnosis-compile" "$work/match.impl" "$work/match.ll"
test "$(grep -c 'call .*gnosis_stream_put_byte' "$work/match.ll")" -eq 1
for rule in 's/1 => 0/0 => 0/' 's/1 => 0/2147483648 => 0/' 's/ | _ => 4//'; do
    sed "$rule" "$work/match.impl" >"$work/bad.impl"
    expect 1 "$bin/gnosis-compile" "$work/bad.impl" "$work/bad.ll"
done
echo 'PASS typed case analysis, single evaluation, coverage, duplicates and literal range'

p=examples/views/views
mem() { "$wf" --memory "$1" "$p.spec" "$p.bind" "$p.proof"; }
mem "$p.impl"
# The memory verifier uses the common ML declaration and type rules.
sed -e 's/val p =/val p : ptr =/' -e 's/val upper =/val upper : i32 =/' -e 's/val answer =/val answer : i64 =/' \
    "$p.impl" >"$work/typed.impl"
mem "$work/typed.impl" >"$work/log"
grep -Fq 'checked ML' "$work/log"
# Read the two bytes back and store them through the bytes-typed operand.
sed '/val answer =/i\    val pair : bytes = readBytes r 2\n    val _ = writeBytes r pair' "$p.impl" >"$work/pair.impl"
mem "$work/pair.impl"
sed 's/val answer =/val answer : i32 =/' "$p.impl" >"$work/wrong.impl"
expect 1 mem "$work/wrong.impl"
grep -Fq 'incorrect type annotation' "$work/log"
sed 's/store32 alias/store64 alias/' "$p.impl" >"$work/wrong.impl"
expect 1 mem "$work/wrong.impl"
grep -Fq 'expected i64 for store64, got i32' "$work/log"
sed '/import Gnosis.Memory/d' "$p.impl" >"$work/wrong.impl"
expect 1 mem "$work/wrong.impl"
sed '/val answer =/i\    val unused = 1' "$p.impl" >"$work/wrong.impl"
expect 1 mem "$work/wrong.impl"
grep -Fq 'straight-line memory calls' "$work/log"
expect 1 "$bin/gnosis-compile" "$p.impl" "$work/heap.ll"
grep -Fq 'no native lowering' "$work/log"
test ! -e "$work/heap.ll"
for rule in 's/offset p 4/offset p 5/' '/store64 p/d' 's/writeBytes r/writeBytes q/' \
  's/free r/free alias/' 's/free r/free high/' 's/store32 alias/store64 alias/' \
  's/1, 2/1, 3/' 's/1, 2/256, 2/' 's/malloc 8/malloc 11/' 's/store64 p x/store64 p upper/'; do
    sed "$rule" "$p.impl" > "$work/bad.impl"
    expect 1 mem "$work/bad.impl"
done
sed '/free r/d' "$p.impl" > "$work/leak.impl"
expect 1 mem "$work/leak.impl"
grep -q 'live allocation' "$work/log"
sed 's/calloc 2 4/calloc 18446744073709551615 2/' "$p.impl" > "$work/large.impl"
expect 3 mem "$work/large.impl"
sed 's/replaceLow/other/' "$p.bind" > "$work/bad.bind"
expect 1 "$wf" --memory "$p.impl" "$p.spec" "$work/bad.bind" "$p.proof"
sed 's/pair positive negative/pair positive positive/' "$p.proof" > "$work/bad.proof"
expect 1 "$wf" --memory "$p.impl" "$p.spec" "$p.bind" "$work/bad.proof"
echo 'PASS aliases, overlapping views, stale references, bounds, initialization, cleanup and proof replay'
