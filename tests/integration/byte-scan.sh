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
