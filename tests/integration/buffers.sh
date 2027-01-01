#!/bin/sh
set -eu
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
wf=.lake/build/bin/gnosis-workflow
src=examples/buffers/buffers
client=$work/client
copy_client() {
    for kind in impl spec bind proof; do
        cp "$src.$kind" "$client.$kind"
    done
}
build_client() {
    "$wf" --build "$client.impl" "$client.spec" "$client.bind" "$client.proof" "$work/out.ll" "$@"
}
reject_client() {
    copy_client
    sed "$2" "$src.$1" > "$client.$1"
    if cmp -s "$src.$1" "$client.$1"; then
        echo "mutation did not apply: $2" >&2
        exit 1
    fi
    echo preserved > "$work/out.ll"
    if build_client >"$work/log" 2>&1; then
        echo "accepted mutation: $2" >&2
        exit 1
    fi
    grep -Fq "$3" "$work/log" || { cat "$work/log" >&2; exit 1; }
    grep -qx preserved "$work/out.ll"
}
copy_client
"$wf" --interface "$client.spec" "$client.bind" > "$work/review.json"
build_client --against "$work/review.json"
clang=${CLANG:-$(command -v clang || printf '%s/bin/clang' "$(lean --print-prefix)")}
"$clang" -Wno-override-module -c "$work/out.ll" -o "$work/client.o"
"${CC:-cc}" "$work/client.o" build/libgnosis-linux.a -o "$work/client"
"$work/client"
"${CC:-cc}" -std=c11 -Wall -Wextra -Werror -UNDEBUG "$work/client.o" \
    tests/integration/buffer-refusals.c -o "$work/refusals"
"$work/refusals"
echo 'PASS native buffer client, retries and cleanup on both exits'

# Proof changes may choose a different depth, but cannot change the
# return condition, service or reviewed execution obligations.
sed -i 's/replay 24/replay 30/' "$client.proof"
build_client --against "$work/review.json" >/dev/null
sed -i '/witness .* = ~1, bufferNew 8/d' "$client.spec"
if build_client --against "$work/review.json" >"$work/log" 2>&1; then exit 1; fi
grep -Fq 'reviewed specification' "$work/log"
reject_client impl 's/while !first < 0 do first := bufferNew 8/()/' 'unsafe block'
reject_client impl 's/then (bufferFree (!first); 1)/then 1/' 'unsafe block'
reject_client impl 's/bufferFree second;/();/' 'unsafe block'
reject_client impl 's/bufferFree second;/bufferFree (!first);/' 'unsafe block'
reject_client impl 's/bufferFree second;/bufferFree 17;/' 'unsafe block'
reject_client impl 's/bufferFree second; bufferFree (!first)/bufferFree (!first); bufferFree second/' 'unsafe block'
reject_client impl 's/bufferFree (!first); 0/bufferFree (!first); 1/' 'unsafe block'
reject_client impl 's/first := bufferNew 8/first := bufferNew 7/' 'unsafe block'
reject_client proof '/head single/d' 'unsafe block'
reject_client proof 's/first : i64 = 1/first : i64 = 2/' 'unsafe block'
reject_client proof 's/returns post/returns false/' 'unsafe block'
reject_client proof 's/continues false/continues empty/' 'R control edge'
reject_client proof "s/unchanged, impossible/impossible/" "R control edge"
reject_client proof "s/intro h h/intro h absurd h/" "R rejected lemma"
reject_client proof "/edges by/d" "expected 'edges'"
reject_client proof 's/replay 24/replay 1/' 'required execution'
reject_client spec 's/uninit 8, retired/retired, uninit 4/' 'unsafe block'
reject_client spec 's/bufferFree 2, bufferFree 1/bufferFree 1, bufferFree 1/' 'illegal service witness'
reject_client spec 's/bufferFree 2, bufferFree 1/bufferFree 2, bufferFree 1, bufferNew 8 = ~1/' 'required execution'
reject_client spec '/returns 0 at done/d' 'missing execution witness'
reject_client bind 's/gnosis_main/another/' 'expected the specified contract'
# A currently unreachable body vacuously satisfies the return clauses.
# Check it fails specifically on witness replay.
reject_client impl 's/while !first < 0 do first := bufferNew 8/while true do ()/' 'required execution'
echo 'PASS rejected invalid entry, control evidence, witnesses, skipped work, bad cleanup and divergence'

# A service with a larger size limit could grant this extra request.
# All the reviewed scripts are legal but only exercise refusal.
copy_client
sed -i '/^  let val first/i\  let val ignored = bufferNew 9 in
$a\  end' "$client.impl"
sed -i 's/witness 0 \[/witness 0 [bufferNew 9 = ~1, /' "$client.spec"
if build_client >"$work/log" 2>&1; then exit 1; fi
grep -Fq 'unsafe block' "$work/log"
echo 'PASS rejected reliance on refusal above the declared size limit'

# A different source and a different control proof use exactly the
# same contract. Test an ordinary helper, scoped bindings and a genuine
# R implication between two separately certified blocks.
copy_client
sed -i '/fun gnosis_main/i fun check (x : i32) : i32 = let val y = x + 1 in y - 1 end
s/else (bufferFree second; bufferFree (!first); 0)/else (bufferFree second; bufferFree (!first); check 0)/' "$client.impl"
sed -i '/^  let val first/i\  (();
$s/end/end)/' "$client.impl"
sed -i '/^  block empty/i\  seq\n    block empty continues empty returns false
/^  replay/i\  end' "$client.proof"
build_client --against "$work/review.json" >/dev/null
# Both blocks pass in isolation. No proof may connect empty to false.
sed -i 's/block empty continues false/block false continues false/' "$client.proof"
if build_client >"$work/log" 2>&1; then exit 1; fi
grep -Fq 'R control edge' "$work/log"
echo 'PASS separate block contracts, local writes and caller frames'
