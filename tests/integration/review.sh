#!/bin/sh
set -eu
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
bin=.lake/build/bin
wf=$bin/gnosis-workflow
expect_failure() {
    pattern=$1
    shift
    if "$@" >"$work/log" 2>&1; then echo "unexpected success: $*" >&2; exit 1; fi
    grep -Fq "$pattern" "$work/log" || { cat "$work/log" >&2; exit 1; }
}
src=examples/copy/copy
cp "$src.impl" "$work/x.impl"
ln -s x.impl "$work/alias"
for output in x.impl ./x.impl alias; do
    expect_failure 'separate output' "$bin/gnosis-compile" "$work/x.impl" "$work/$output"
    cmp "$work/x.impl" "$src.impl"
done
cp libraries/cli/Cli.impl "$work/provider"
expect_failure 'separate output' "$bin/gnosis-compile" "$work/x.impl" "$work/provider" --cli "$work/provider"
cmp "$work/provider" libraries/cli/Cli.impl
"$wf" --interface "$src.spec" "$src.bind" >"$work/pinned"
for name in main gnosis_buffer_free gnosis_arg_byte gnosis_format_decimal _start; do
    sed "3a fun $name (n : i32) : i32 = 7" "$src.impl" > "$work/x.impl"
    expect_failure 'reserved native symbol' "$wf" --prove "$work/x.impl" "$src.spec" "$src.bind" "$src.proof"
    expect_failure 'reserved native symbol' "$wf" --build "$work/x.impl" "$src.spec" "$src.bind" "$src.proof" "$work/app.ll" --against "$work/pinned"
    expect_failure 'reserved native symbol' "$bin/gnosis-compile" "$work/x.impl" "$work/app.ll"
    test ! -e "$work/app.ll"
done
test "$(nm -g --defined-only -P build/copy.o | cut -d' ' -f1)" = gnosis_main
echo 'PASS source preservation, native symbol ownership and Linux entry exports'

sed 's/if n = 1 then phase := 3 else phase := 0/if n = 1 then phase := 3 else (phase := 0; running := false)/' "$src.impl" >"$work/short.impl"
sed 's/both \[streamWrite 1 1 0 2 = 2\] to read/both [streamWrite 1 1 0 2 = 2] to done/' "$src.spec" >"$work/short.spec"
expect_failure 'successful copy must finish with input EOF' "$wf" --build "$work/short.impl" "$work/short.spec" "$src.bind" "$src.proof" "$work/short.ll"
echo 'PASS conservation alone cannot certify early success'

cat >"$work/x.impl" <<'END'
namespace Check.Probe
import Gnosis.Stream
fun gnosis_main (n : i32) : i32 = (bufferFree 1; 0)
END
cat >"$work/x.spec" <<'END'
namespace Check.Probe
executions
  def alone = runs [[]] [bufferFree 1] returns 0
  ensures outcome : alone
end
END
printf 'namespace Check.Probe\nbind outcome = gnosis_main : i32 -> i32\n' >"$work/x.bind"
cat >"$work/x.proof" <<'END'
namespace Check.Probe
executions
  establish [alone]
  show outcome by alone
end
END
expect_failure 'invalid memory transition' "$wf" --build "$work/x.impl" "$work/x.spec" "$work/x.bind" "$work/x.proof" "$work/app.ll"
test ! -e "$work/app.ll"
echo 'PASS a matching program and impossible free cannot establish runs'
sed 's/tail, both/both, tail/' "$src.proof" > "$work/rank.proof"
expect_failure 'rank does not decrease' "$wf" --prove "$src.impl" "$src.spec" "$src.bind" "$work/rank.proof"
sed 's/bufferNew = ~1, streamRead = 1/streamRead = 1/' "$src.spec" >"$work/rank.spec"
expect_failure 'rank does not decrease' "$wf" --prove "$src.impl" "$work/rank.spec" "$src.bind" "$src.proof"
echo 'PASS conditional progress rejects a reversed rank and unbounded refusal loop'
