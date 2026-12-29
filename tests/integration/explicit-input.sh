#!/bin/sh
set -eu

bin=.lake/build/bin
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

expect_exit() {
    expected=$1
    shift
    actual=0
    "$@" >"$work/log" 2>&1 || actual=$?
    if [ "$actual" -ne "$expected" ]; then
        cat "$work/log" >&2
        echo "$* returned $actual, expected $expected" >&2
        exit 1
    fi
}

expect_exit 2 "$bin/gnosis-compile" "$work/missing.ll"
test ! -e "$work/missing.ll"
expect_exit 2 "$bin/gnosis-run" 3
expect_exit 2 "$bin/gnosis-verify" 3 0

cat >"$work/input.impl" <<'EOF'
(program (entry checkInput)
  (fn checkInput ((n u32)) i32
    (ite (binary u32Eq n (u32 7)) (return (i32 0)) (return (i32 1)))))
EOF
expect_exit 0 "$bin/gnosis-run" --impl "$work/input.impl" 7
expect_exit 1 "$bin/gnosis-run" --impl "$work/input.impl" 6
expect_exit 0 "$bin/gnosis-verify" --impl "$work/input.impl" 6 1
expect_exit 1 "$bin/gnosis-verify" --impl "$work/input.impl" 6 0
expect_exit 0 "$bin/gnosis-compile" "$work/input.impl" "$work/input.ll"
grep -q '^define i32 @checkInput(' "$work/input.ll"
echo 'PASS explicit implementation required by compiler and scripted tools'
