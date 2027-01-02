#!/bin/sh
set -eu
client=$1
bin=.lake/build/bin
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
replay() {
    "$bin"/gnosis-replay "$@" --cli libraries/cli/Cli.impl libraries/cli/Cli.spec \
        libraries/cli/Cli.bind libraries/cli/Cli.proof --lemmas \
        libraries/reasoning/Flow.spec libraries/reasoning/Flow.proof
}
for app in wc cat; do
    p=$client/$app/$app
    replay --file-proof "$client/review/$app.json" "$p.impl" "$p.proof" "$client/build/$app.ll" >"$work/$app.file"
    "$bin/gnosis-file-check" --executions "$p.spec" "$client/build/$app.ll" "$work/$app.file"
    replay "$client/review/$app.json" "$p.impl" "$p.proof" "$client/build/$app.ll"
    # Replace just the execution section. Every selected execution must
    # still be established from reviewed inputs and the actual program.
    replay --section "$client/review/$app.json" "$p.impl" "$p.proof" "$client/build/$app.ll" >"$work/section"
    sed -e '/^executions$/r '"$work/section" -e '/^executions$/,/^end$/d' "$p.proof" >"$work/export.proof"
    replay "$client/review/$app.json" "$p.impl" "$work/export.proof" "$client/build/$app.ll"
    replay --section "$client/review/$app.json" "$p.impl" "$work/export.proof" "$client/build/$app.ll" >"$work/second"
    cmp "$work/section" "$work/second"
    for key in $(awk '$1 == "show" {print $2}' "$work/section"); do
        replay --claim "$key" "$client/review/$app.json" "$p.impl" "$p.proof" "$client/build/$app.ll" >"$work/goal"
        replay --proof "$key" "$client/review/$app.json" "$p.impl" "$work/export.proof" "$client/build/$app.ll" >"$work/tree"
        "$bin/logic-check" --reasoning "$work/goal" "$work/tree" | grep -qx accepted
    done
    if replay --proof missing "$client/review/$app.json" "$p.impl" "$p.proof" "$client/build/$app.ll" >"$work/log" 2>&1; then exit 1; fi
    grep -q 'unknown claim' "$work/log"
    if replay "$client/review/$app.json" "$p.impl" "$p.proof" "$client/build/$app.o" >"$work/log" 2>&1; then exit 1; fi
done
sed 's/gnosis_arg_byte \[i32 1, i64 2\] = i64 ~1/gnosis_arg_byte [i32 1, i64 2] = i64 0/' \
    "$work/cat.file" >"$work/wrong.file"
if "$bin/gnosis-file-check" --executions "$client/cat/cat.spec" "$client/build/cat.ll" \
        "$work/wrong.file" >"$work/log" 2>&1; then exit 1; fi
grep -q 'tape disagrees' "$work/log"
p=$client/wc/wc
sed 's/reading/scanning/g' "$p.impl" >"$work/changed.impl"
sed 's/reading/scanning/g' "$p.bind" >"$work/changed.bind"
"$bin/gnosis-workflow" --interface "$p.spec" "$work/changed.bind" >"$work/changed.json"
"$bin/gnosis-workflow" --build "$work/changed.impl" "$p.spec" "$work/changed.bind" "$p.proof" "$work/changed.ll" \
    --cli libraries/cli/Cli.impl libraries/cli/Cli.spec libraries/cli/Cli.bind libraries/cli/Cli.proof \
    --lemmas libraries/reasoning/Flow.spec libraries/reasoning/Flow.proof --against "$work/changed.json" > "$work/log"
grep -q 'scanning loop' "$work/log"
replay "$work/changed.json" "$work/changed.impl" "$p.proof" "$work/changed.ll"
if replay "$client/review/wc.json" "$work/changed.impl" "$p.proof" "$work/changed.ll" > "$work/log" 2>&1; then exit 1; fi
grep -q 'expected one loop guarded by reading' "$work/log"
echo 'PASS release replay on both utilities and a renamed scan guard with exact binding selection'

# Reverse all six declarations in the reader. Keep the contract,
# binding, review and proof byte for byte unchanged.
awk '
  /val readError = ref false/ { record = 1 }
  record {
    row[++n] = $0
    if (/val gap = ref true/) {
      for (i = n; i; --i) print row[i]
      record = 0
    }
    next
  }
  { print }
  END { if (record || n != 6) exit 1 }
' "$p.impl" >"$work/layout.impl"
build_layout() {
    "$bin/gnosis-workflow" --build "$1" "$p.spec" "$p.bind" "${2:-$p.proof}" "$work/layout.ll" \
        --cli libraries/cli/Cli.impl libraries/cli/Cli.spec libraries/cli/Cli.bind libraries/cli/Cli.proof \
        --lemmas libraries/reasoning/Flow.spec libraries/reasoning/Flow.proof --against "$client/review/wc.json"
}
build_layout "$work/layout.impl" >"$work/log"
"$bin/gnosis-file-check" --compare "$work/layout.ll" --executions "$p.spec" \
    "$client/build/wc.ll" "$work/wc.file"
replay "$client/review/wc.json" "$work/layout.impl" "$p.proof" "$work/layout.ll"
sed 's/val words : i64 ref = ref 0/val words : i64 ref = ref 1/' "$work/layout.impl" >"$work/bad.impl"
if build_layout "$work/bad.impl" >"$work/log" 2>&1; then exit 1; fi
grep -q 'initial values' "$work/log"
echo 'PASS same wc proof for reversed declarations and rejection of a changed counter'

# Replace both unconditional assignments with nested decisions. The
# same byte induction and the same outer fold must justify this code.
sed '/reading := !remaining > 0;/c\
                  if !remaining > 0 then () else (\
                    reading := false;\
                    if !remaining < 0 then readError := true else ()\
                  );
      /readError := !remaining < 0;/d' "$p.impl" >"$work/branch.impl"
build_layout "$work/branch.impl" >"$work/log"
"$bin/gnosis-file-check" --compare "$work/layout.ll" --executions "$p.spec" \
    "$client/build/wc.ll" "$work/wc.file"
replay "$client/review/wc.json" "$work/branch.impl" "$p.proof" "$work/layout.ll"
for variant in 's/reading := false/reading := true/' 's/readError := true/readError := false/' \
    's/if !remaining > 0 then ()/if !remaining > 0 then reading := false/'; do
    sed "$variant" "$work/branch.impl" >"$work/bad.impl"
    if build_layout "$work/bad.impl" >"$work/log" 2>&1; then exit 1; fi
    grep -q 'reader invariant failed' "$work/log"
done
echo 'PASS same wc proof under branching control and rejection of wrong data, EOF and failure states'

# The incoming error bit can hold either value when the body always
# overwrites it before exit. Keep the reviewed spec and binding fixed.
sed 's/readError := !remaining < 0;/if !remaining > 0 then readError := true else readError := !remaining < 0;/' \
    "$p.impl" >"$work/overwrite.impl"
sed '/^proof tally$/a\
  invariant reading' "$p.proof" >"$work/guard.proof"
build_layout "$work/overwrite.impl" "$work/guard.proof" >"$work/log"
replay "$client/review/wc.json" "$work/overwrite.impl" "$work/guard.proof" "$work/layout.ll"
if build_layout "$work/overwrite.impl" >"$work/log" 2>&1; then exit 1; fi
grep -q 'reader invariant failed on a positive read' "$work/log"
sed 's/invariant reading/invariant (reading and readError)/' "$work/guard.proof" >"$work/unreachable.proof"
if build_layout "$work/overwrite.impl" "$work/unreachable.proof" >"$work/log" 2>&1; then exit 1; fi
grep -q 'reader invariant failed at entry' "$work/log"
sed 's/else readError := !remaining < 0/else if !remaining < 0 then readError := true else ()/' \
    "$work/overwrite.impl" >"$work/stale.impl"
if build_layout "$work/stale.impl" "$work/guard.proof" >"$work/log" 2>&1; then exit 1; fi
grep -q 'reader invariant failed at EOF' "$work/log"
echo 'PASS supplied R invariant, entry, preservation and rejection of stale errors at EOF'
