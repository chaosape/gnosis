#!/bin/sh
# Exercise the same fold with binary data, one column and a two-byte buffer.
set -eu
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
bin=$PWD/build/pairs
wf=.lake/build/bin/gnosis-workflow
src=examples/pairs/pairs

sed 's/combined := !combined + !pairs/combined := !combined + !zeros/' \
    "$src.impl" >"$work/bad.impl"
if "$wf" --prove "$work/bad.impl" "$src.spec" "$src.bind" "$src.proof" \
    --cli libraries/cli/Cli.impl libraries/cli/Cli.spec libraries/cli/Cli.bind \
    libraries/cli/Cli.proof >"$work/log" 2>&1; then
    echo 'incorrect binary aggregate accepted' >&2
    exit 1
fi
grep -Fq "fact 'counts'" "$work/log" || { cat "$work/log" >&2; exit 1; }

reject_spec() {
    sed "$1" "$src.spec" >"$work/bad.spec"
    if "$wf" --prove "$src.impl" "$work/bad.spec" "$src.bind" "$src.proof" \
        --cli libraries/cli/Cli.impl libraries/cli/Cli.spec libraries/cli/Cli.bind \
        libraries/cli/Cli.proof >"$work/log" 2>&1; then
        echo "incorrect entry contract accepted: $1" >&2
        exit 1
    fi
    grep -Fq "$2" "$work/log" || { cat "$work/log" >&2; exit 1; }
}
reject_spec 's/missing argument INPUT/missing argument FILE/' "fact 'missing'"
reject_spec 's/streamPutText 1 "Options:" = 0/streamPutText 1 "Options:" = ~1/' 'failed streamPutByte'
reject_spec 's/] ++ lf returns 1/] ++ lf returns 0/' "fact 'broken'"
reject_spec '/def missing = runs/a\    bufferNew 2 = 1,' "fact 'missing'"

reject_spec 's/on failure 1/on failure 0/' "fact 'early'"
reject_spec 's/diagnostic to 2 returns 1/diagnostic to 2 returns 0/' "fact 'early'"

# Both files can agree on different behavior. A reviewed interface still
# has to reject an unapproved change to the label on the totals row.
"$wf" --interface "$src.spec" "$src.bind" >"$work/review.json"
grep -Fq 'operand fold claims' "$work/review.json"
for ext in impl spec; do
    sed 's/",all"/",sum"/' "$src.$ext" >"$work/changed.$ext"
done
changed() {
    "$wf" --prove "$work/changed.impl" "$work/changed.spec" "$src.bind" "$src.proof" \
        --cli libraries/cli/Cli.impl libraries/cli/Cli.spec libraries/cli/Cli.bind \
        libraries/cli/Cli.proof "$@"
}
changed >"$work/log" 2>&1 || { cat "$work/log" >&2; exit 1; }
if changed --against "$work/review.json" >"$work/log" 2>&1; then
    echo "accepted an unreviewed total label" >&2
    exit 1
fi
grep -Fq 'reviewed specification, binding or dependency text has changed' "$work/log"
cd "$work"
# Count across reads within a file, never between two files.
printf '\000\000\000' >a
printf '\000\377\000\000' >'-b'
printf '\000' >'two words'
printf '2,a\n1,-b\n0,two words\n3,all\n' >expected
"$bin" -- a -b 'two words' >out
cmp expected out

printf '1,-\n0,-\n1,all\n' >expected
printf '\000\000' | "$bin" - - >out
cmp expected out
printf '2,a\n2,all\n' >expected
if "$bin" absent a >out 2>err; then exit 1; fi
test -s err
cmp expected out
if "$bin" >out 2>err; then exit 1; fi
grep -Fq "missing argument INPUT" err
test ! -s out
printf 'PASS independent binary fold, split pairs, reset, labels, diagnostics and totals\n'
