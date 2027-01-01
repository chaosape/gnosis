#!/bin/sh
set -eu
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cp build/copy.ll build/copy.o build/copy "$work/"
reject() {
    if sh compiler/check-link.sh "$work/copy" build cc >"$work/log" 2>&1; then
        echo "accepted substituted $1" >&2
        exit 1
    fi
    grep -q 'differ' "$work/log" || { cat "$work/log"; exit 1; }
}
cp build/buffers.o "$work/copy.o"
reject object
cp build/copy.o "$work/copy.o"
cp build/buffers "$work/copy"
reject executable
echo 'PASS rejected swapped object and executable'

# Match both signed endpoints and evaluate a nested case on the launcher
# count, which excludes the executable's name.
cat > "$work/dispatch.impl" <<'ML'
namespace Test.Dispatch
import Gnosis.Stream
fun gnosis_main (argc : i32) : i32 =
  let val code : i64 = ~9223372036854775808 in
    case code of
      9223372036854775807 => 1
    | ~9223372036854775808 => (case argc of 1 => 0 | _ => 2)
    | _ => 3
  end
ML
.lake/build/bin/gnosis-compile "$work/dispatch.impl" "$work/dispatch.ll"
sh compiler/linux-entry.sh "$work/dispatch.ll" "$work/dispatch.o"
cc "$work/dispatch.o" build/libgnosis-linux.a -o "$work/dispatch"
rc=0
"$work/dispatch" || rc=$?
test "$rc" = 2
"$work/dispatch" one
rc=0
"$work/dispatch" one two || rc=$?
test "$rc" = 2
echo 'PASS nested i64 and i32 dispatch with signed boundary patterns'
