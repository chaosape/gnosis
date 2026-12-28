#!/bin/sh
set -eu

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

impl=examples/random-sum/randomSum.impl
spec=examples/random-sum/randomSum.spec
bind=examples/random-sum/randomSum.bind
proof=examples/random-sum/randomSum.proof

lake exe gnosis-workflow "$impl" "$spec" "$bind" "$proof" \
    >"$work/accepted" 2>"$work/stderr"
test ! -s "$work/stderr"
grep -q 'accepted random_sum' "$work/accepted"

rejects() {
    label=$1
    shift
    status=0
    lake exe gnosis-workflow "$@" >"$work/stdout" 2>"$work/stderr" || status=$?
    if [ "$status" = 0 ]; then
        echo "Workflow accepted invalid input: $label" >&2
        exit 1
    fi
    test -s "$work/stderr"
}

cp "$spec" "$work/spec"
sed -i 's/(entry random_sum)/(entry other)/' "$work/spec"
rejects 'implementation entry' "$impl" "$work/spec" "$bind" "$proof"

cp "$bind" "$work/bind"
sed -i 's/((count u32))/((count i64))/' "$work/bind"
rejects 'binding signature' "$impl" "$spec" "$work/bind" "$proof"

cp "$proof" "$work/proof"
sed -i '0,/(exit 0)/s//(exit 2)/' "$work/proof"
rejects 'expected exit' "$impl" "$spec" "$bind" "$work/proof"

cp "$proof" "$work/proof"
sed -i '0,/(draws 7 2 5)/s//(draws 7 2 6)/' "$work/proof"
rejects 'draw sequence' "$impl" "$spec" "$bind" "$work/proof"

cp "$proof" "$work/proof"
sed -i '0,/(stdout 49 52 10)/s//(stdout 49 52 11)/' "$work/proof"
rejects 'stdout bytes' "$impl" "$spec" "$bind" "$work/proof"

cp "$proof" "$work/proof"
sed -i '0,/(case normal$/s//(case unknown/' "$work/proof"
rejects 'case identification' "$impl" "$spec" "$bind" "$work/proof"

cp "$proof" "$work/proof"
sed -i '/  (case write-error$/,/^    (stdout))$/d' "$work/proof"
rejects 'missing failure case' "$impl" "$spec" "$bind" "$work/proof"

cp "$proof" "$work/proof"
sed -i '0,/  (case normal-zero$/s//  (case normal/' "$work/proof"
rejects 'duplicate case name' "$impl" "$spec" "$bind" "$work/proof"

# The proof cannot weaken the audited contract to match a trivial program.
# This implementation returns zero immediately and never writes stdout.
cat >"$work/trivial.impl" <<'EOF'
(program (entry random_sum)
  (fn random_sum ((count u32)) i32
    (return (i32 0))))
EOF
sed -E -e 's/^    \(exit .*\)$/    (exit 0)/' \
       -e 's/^(    \(stdout)[^)]*(.*)$/\1\2/' \
       "$proof" >"$work/trivial.proof"
status=0
lake exe gnosis-workflow "$work/trivial.impl" "$spec" "$bind" \
    "$work/trivial.proof" >"$work/trivial.stdout" 2>"$work/trivial.stderr" ||
    status=$?
if [ "$status" = 0 ] ||
    ! grep -q 'disagrees with the audited contract' "$work/trivial.stderr"; then
    echo 'Workflow trusted proof expectations over the audited contract' >&2
    exit 1
fi

echo 'Random sum four-file workflow tests passed.'
