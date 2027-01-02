#!/bin/sh
# Count zeros, 255 bytes, and overlapping pairs of consecutive zeros.
set -eu
wf=.lake/build/bin/gnosis-workflow
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cat >"$tmp/scan.spec" <<'EOF'
namespace Binary
import Gnosis.Scan
spec stats
  def zeroByte (b : byte) : prop = b in [0]
  def seen (prior : bytes) : prop = previous zeroByte prior default false
  forall input : bytes
  requires length input < 9223372036854775808
  ensures zeros = count b in input where zeroByte b
  ensures high = count b in input where b = 255
  ensures pairs = count b in input where (seen prior and b = 0)
end
EOF
cat >"$tmp/scan.bind" <<'EOF'
namespace Binary
bind stats = gnosis_main : i32 -> i32 loop reading
EOF
cat >"$tmp/scan.proof" <<'EOF'
namespace Binary
import Gnosis.Scan
proof stats
  show counts by induction input
    case empty => add [] set seen false
    case step =>
      when [0] =>
        if seen then add [zeros,pairs] set seen true
        else add [zeros] set seen true
      when [255] => add [high] set seen false
      otherwise => add [] set seen false
  end
end
EOF
cat >"$tmp/scan.impl" <<'EOF'
namespace Binary
import Gnosis.Stream
fun gnosis_main (count : i32) : i32 =
  let
    val capacity : i64 = 2
    val buffer = bufferNew capacity
    val input = 0
    val readError = ref false
    val reading = ref true
    val zeros : i64 ref = ref 0
    val high : i64 ref = ref 0
    val pairs : i64 ref = ref 0
    val seen = ref false
  in
    while !reading do
      let
        val block = buffer
        val remaining = ref (streamRead input block capacity)
        val offset : i64 ref = ref 0
      in
        reading := !remaining > 0;
        readError := !remaining < 0;
        while !remaining > 0 do
          let val byte = bufferByte block (!offset) in
            (if byte = 0 then (
              if !seen then pairs := !pairs + 1 else ();
              zeros := !zeros + 1;
              seen := true
            ) else (
              seen := false;
              if byte = 255 then high := !high + 1 else ()
            ));
            offset := !offset + 1;
            remaining := !remaining - 1
          end
      end;
    bufferFree buffer;
    streamPutInt 1 (!zeros); streamPutText 1 ",";
    streamPutInt 1 (!high); streamPutText 1 ",";
    streamPutInt 1 (!pairs)
  end
EOF

"$wf" --build "$tmp/scan.impl" "$tmp/scan.spec" "$tmp/scan.bind" "$tmp/scan.proof" "$tmp/scan.ll"
clang=${CLANG:-$(command -v clang || printf '%s/bin/clang' "$(lean --print-prefix)")}
"$clang" "$tmp/scan.ll" build/libgnosis-linux.a -o "$tmp/scan"
printf '\377\000\000\000\001\000' | "$tmp/scan" >"$tmp/out"
printf '4,1,2' >"$tmp/expected"
cmp "$tmp/expected" "$tmp/out"
sed 's/add \[zeros,pairs\]/add [zeros]/' "$tmp/scan.proof" >"$tmp/bad.proof"
if "$wf" --prove "$tmp/scan.impl" "$tmp/scan.spec" "$tmp/scan.bind" "$tmp/bad.proof" >"$tmp/log" 2>&1; then
    exit 1
fi
grep -q 'step case' "$tmp/log"
printf 'PASS independent byte scan, overlapping matches and false certificate rejection\n'

# Prove a second driver with no example scripts. It has no outer loop.
# It releases its two-byte buffer before making any output request.
sed '/^import Gnosis.Scan$/a\
cli\
  flag "-p" = "--pairs"\
  operands 0\
  ensures parsing : admitted -> parsed\
end' "$tmp/scan.spec" >"$tmp/client.spec"
cat >>"$tmp/client.spec" <<'EOF'
paths
  flags [pairs]
  block stats 0 1 2 error interrupted
  def absent = operands 0 [bufferNew 2 = ~1] returns 7
  def present = operands 0 forall [failed]
    [bufferNew 2 = 1, stats, bufferFree 1] ++
    when pairs [streamPutInt 1 pairs = if failed then ~1 else 0] ++
    when not pairs [streamPutInt 1 high = if failed then ~1 else 0]
    returns if failed then ~1 else 0
  ensures result : (present and absent)
end
EOF
sed '/^import Gnosis.Scan$/a\
cli\
  show parsing by intro h mp Cli.parse (mp Cli.review h)\
end' "$tmp/scan.proof" >"$tmp/client.proof"
cat >>"$tmp/client.proof" <<'EOF'
paths
  establish [absent, present]
  show result by pair present absent
end
EOF
sed '/^import Gnosis.Stream$/a\
import Gnosis.Cli
/^  let$/a\
    val cmd = Cli.command "binary" "Count." [flag "p" "pairs" "Overlapping pairs."]\
    val args = Cli.parse cmd count\
    val selected = Cli.present args "pairs"
s/^    while !reading do/    if buffer < 0 then 7 else (while !reading do/
 /streamPutInt 1 (!zeros)/,$d' "$tmp/scan.impl" >"$tmp/client.impl"
cat >>"$tmp/client.impl" <<'EOF'
    if selected then streamPutInt 1 (!pairs) else streamPutInt 1 (!high))
  end
EOF
prove_paths() {
    "$wf" --prove "$tmp/client.impl" "$1" "$tmp/scan.bind" "$tmp/client.proof" \
        --cli libraries/cli/Cli.impl libraries/cli/Cli.spec libraries/cli/Cli.bind libraries/cli/Cli.proof
}
prove_paths "$tmp/client.spec" >"$tmp/paths"
grep -q "R checked entry path claim result" "$tmp/paths"
"$wf" --interface "$tmp/client.spec" "$tmp/scan.bind" >"$tmp/client.json"
"$wf" --build "$tmp/client.impl" "$tmp/client.spec" "$tmp/scan.bind" "$tmp/client.proof" "$tmp/client.ll" \
    --cli libraries/cli/Cli.impl libraries/cli/Cli.spec libraries/cli/Cli.bind libraries/cli/Cli.proof \
    --against "$tmp/client.json" >"$tmp/build"
.lake/build/bin/gnosis-replay --file-proof --scan "$tmp/client.json" "$tmp/client.impl" \
    "$tmp/client.proof" "$tmp/client.ll" --cli libraries/cli/Cli.impl libraries/cli/Cli.spec \
    libraries/cli/Cli.bind libraries/cli/Cli.proof >"$tmp/client.scan"
.lake/build/bin/gnosis-file-check --scan "$tmp/client.spec" "$tmp/client.ll" "$tmp/client.scan"
.lake/build/bin/gnosis-file-check --scan-cli "$tmp/client.spec" "$tmp/client.ll" "$tmp/client.scan"
.lake/build/bin/gnosis-file-check --scan-cli "$tmp/client.spec" "$tmp/client.ll" "$tmp/client.scan" \
    --argv -pp --pairs
if .lake/build/bin/gnosis-replay --driver "$tmp/client.json" "$tmp/client.impl" \
        "$tmp/client.proof" "$tmp/client.ll" --cli libraries/cli/Cli.impl libraries/cli/Cli.spec \
        libraries/cli/Cli.bind libraries/cli/Cli.proof >"$tmp/log" 2>&1; then exit 1; fi
grep -q 'driver needs a nonempty operand fold' "$tmp/log"
echo 'PASS direct IR scan proof for a binary reader without example scripts'
reject_path() {
    sed "$1" "$tmp/client.spec" >"$tmp/incorrect.spec"
    if prove_paths "$tmp/incorrect.spec" >"$tmp/log" 2>&1; then
        echo "accepted incorrect path $1" >&2
        exit 1
    fi
    grep -Fq "$2" "$tmp/log" || { cat "$tmp/log"; exit 1; }
}
reject_path 's/absent = operands 0/absent = operands 1/' 'no admitted argument vector'
reject_path 's/, stats, bufferFree 1/, stats/' 'live buffer on return'
reject_path 's/, stats, bufferFree 1/, bufferFree 1, stats/' 'invalid resource transition'
reject_path 's/1 pairs = if/1 high = if/' "fact 'present'"
reject_path 's/then ~1 else 0/then ~2 else 0/' 'invalid resource transition'
printf 'PASS symbolic entry claims on independent binary counters, dead domains and invalid service traces\n'
