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
reader_file() {
    replay --file-proof --scan "$client/review/wc.json" "$1" "${3:-$p.proof}" "$2"
}
wc_ir=$client/build/wc.ll
reader_file "$p.impl" "$wc_ir" >"$work/wc.scan"
check_scan() {
    "$bin/gnosis-file-check" --scan "$p.spec" "$1" "$2"
}
check_scan "$wc_ir" "$work/wc.scan"
"$bin/gnosis-file-check" --scan-cli "$p.spec" "$wc_ir" "$work/wc.scan" >"$work/flags"
grep -q '8 flag sets' "$work/flags"
reject_invocation() {
    why=$1
    contract=$2
    program=$3
    shift 3
    if "$bin/gnosis-file-check" --scan-cli "$contract" "$program" "$work/wc.scan" \
            --argv "$@" >"$work/log" 2>&1; then
        echo "unexpected acceptance of $program $*" >&2
        exit 1
    fi
    grep -Fq "$why" "$work/log" || { cat "$work/log"; exit 1; }
}
reject_invocation 'not admitted' "$p.spec" "$wc_ir" --not-found
reject_invocation 'outside selected operand domains' "$p.spec" "$wc_ir" source.txt
# Changing the short spelling does not affect the empty invocation.
sed '/icmp eq i64 .* 108$/s/, 108$/, 107/' "$wc_ir" >"$work/short.ll"
check_scan "$work/short.ll" "$work/wc.scan"
reject_invocation 'wrong request' "$p.spec" "$work/short.ll" -l
sed '/^paths$/,/^end$/s/argByte cursor 1 = ~1/argByte cursor 1 = ~2/g' \
    "$p.spec" >"$work/operand.spec"
reject_invocation 'invalid argument reply' "$work/operand.spec" "$wc_ir" -
echo 'PASS scan CLI checks all flag sets, selected domains and argument replies'
reject_scan() {
    if check_scan "$1" "$2" >"$work/log" 2>&1; then
        echo "unexpected acceptance of $1 and $2" >&2
        exit 1
    fi
}
# None of the example tapes exercise carriage return. Every byte case
# is required for the induction, even on a one-byte final read.
sed '/icmp eq i64 .* 13$/s/, 13$/, 14/' "$wc_ir" >"$work/cr.ll"
"$bin/gnosis-file-check" --executions "$p.spec" "$work/cr.ll" "$work/wc.file"
reject_scan "$work/cr.ll" "$work/wc.scan"
grep -q 'byte 13' "$work/log"
sed 's/@gnosis_stream_put_int(i32 1,/@gnosis_stream_put_int(i32 2,/' "$wc_ir" >"$work/output.ll"
reject_scan "$work/output.ll" "$work/wc.scan"
sed 's/when \[10\] => if gap then add \[lines, bytes\]/when [10] => if gap then add [bytes]/' \
    "$work/wc.scan" >"$work/step.scan"
reject_scan "$wc_ir" "$work/step.scan"
grep -q 'case for byte 10' "$work/log"
sed 's/slots \[[0-9]*, [0-9]*,/slots [0, 0,/' "$work/wc.scan" >"$work/alias.scan"
reject_scan "$wc_ir" "$work/alias.scan"
grep -q 'aliased reader slots' "$work/log"
sed 's/by replay .*/by replay "0"/' "$work/wc.scan" >"$work/tree.scan"
reject_scan "$wc_ir" "$work/tree.scan"
# Even a matching spec and file cannot omit the release. Also reject
# a packet with two names for the refusal path and no successful read.
sed 's/^    \[bufferFree 1\]$/    []/' "$p.spec" >"$work/leak.spec"
sed '/call void @gnosis_buffer_free(/d' "$wc_ir" >"$work/leak.ll"
if "$bin/gnosis-file-check" --scan "$work/leak.spec" "$work/leak.ll" "$work/wc.scan" >"$work/log" 2>&1; then exit 1; fi
grep -q 'live buffer on return' "$work/log"
sed '/^  def counted =/,/^    returns if /c\
  def counted = operands any [bufferNew 65536 = ~1, reportError 0] returns 1' "$p.spec" >"$work/idle.spec"
if "$bin/gnosis-file-check" --scan "$work/idle.spec" "$wc_ir" "$work/wc.scan" >"$work/log" 2>&1; then exit 1; fi
grep -q 'no established premise reads input' "$work/log"
echo 'PASS standalone scan induction rejects byte, output, table, slot and R errors, leaks and refusal-only claims'
compare_scan() {
    reader_file "$1" "$work/layout.ll" "${2:-$p.proof}" >"$work/layout.scan"
    "$bin/gnosis-file-check" --compare "$work/layout.ll" --using "$work/layout.scan" \
        --scan "$p.spec" "$wc_ir" "$work/wc.scan"
}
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
compare_scan "$work/layout.impl"
"$bin/gnosis-file-check" --compare "$work/layout.ll" --using "$work/layout.scan" \
    --scan-cli "$p.spec" "$wc_ir" "$work/wc.scan" --argv -lwc --words -- - >"$work/mixed"
grep -q 'Compared buffer and output outcomes' "$work/mixed"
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
compare_scan "$work/branch.impl"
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
compare_scan "$work/overwrite.impl" "$work/guard.proof"
# An invariant excluding the initial state is vacuous. The default
# invariant would also exclude an intermediate state of this reader.
sed 's/^  invariant running$/  invariant (running and readError)/' "$work/layout.scan" >"$work/never.scan"
reject_scan "$work/layout.ll" "$work/never.scan"
grep -q 'reader invariant failed at entry' "$work/log"
sed 's/^  invariant running$/  invariant (readError -> bottom)/' "$work/layout.scan" >"$work/strict.scan"
reject_scan "$work/layout.ll" "$work/strict.scan"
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
