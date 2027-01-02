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

# Every installed tool can describe its input format without opening files.
for tool in logic-check gnosis-prove gnosis-run gnosis-compile gnosis-verify \
            gnosis-workflow gnosis-replay gnosis-file-check; do
    expect_exit 0 "$bin/$tool" --help
    grep -q "^usage: $tool " "$work/log"
done

# Both replay front ends parse the same bounded decimal option.
for tool in gnosis-replay gnosis-file-check; do
    for bad in 0 10001 000001 bad; do
        expect_exit 2 "$bin/$tool" --fuel "$bad"
        grep -q 'expected fuel in 1..10000' "$work/log"
    done
done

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

# An unused parameter still has a type. Reject it before interpreting the body.
cat >"$work/wrong.impl" <<'EOF2'
(program (entry ignored)
  (fn ignored ((flag bool)) i32 (return (i32 0))))
EOF2
expect_exit 1 "$bin/gnosis-verify" --impl "$work/wrong.impl" 7 0
expect_exit 1 "$bin/gnosis-run" --impl "$work/wrong.impl" 7
for bad in 4294967296 2147483648 -2147483649; do
    expect_exit 2 "$bin/gnosis-verify" --impl "$work/input.impl" 7 "$bad"
    expect_exit 2 "$bin/gnosis-verify" --impl "$work/input.impl" 7 0 "$bad"
done
expect_exit 0 "$bin/gnosis-verify" --impl "$work/input.impl" 7 0 -2147483648 2147483647
cat >"$work/out.impl" <<'EOF2'
(program (entry output)
  (fn output ((n u32)) i32
    (effect (stdoutWrite (decimal (i64 5))) (return (i32 0)))))
EOF2
printf '5\n' > "$work/expected"
printf '5\n\000' > "$work/extra"
expect_exit 1 "$bin/gnosis-verify" --impl "$work/out.impl" 0 0
expect_exit 1 "$bin/gnosis-verify" --impl "$work/out.impl" 0 0 --stdout "$work/extra"
expect_exit 0 "$bin/gnosis-verify" --impl "$work/out.impl" 0 0 --stdout "$work/expected"
echo 'PASS independent stdout, entry types and signed input bounds'

# The command-line publisher must keep a previous good artifact on rejection.
cp "$work/input.ll" "$work/original.ll"
if CLANG=false "$bin/gnosis-compile" "$work/out.impl" "$work/input.ll" > "$work/log" 2>&1; then
    echo 'published rejected IR' >&2
    exit 1
fi
cmp "$work/original.ll" "$work/input.ll"
sed "s/checkInput/checkInput'/g; s/((n u32))/((n' u32))/; s/u32Eq n /u32Eq n' /" \
    "$work/input.impl" > "$work/prime.impl"
expect_exit 0 "$bin/gnosis-compile" "$work/prime.impl" "$work/prime.ll"
grep -Fq "define i32 @\"checkInput'\"(i32 %arg.0)" "$work/prime.ll"
echo 'PASS LLVM names and failed publication'

# decimal 5 encodes two bytes including LF. Compare exact, partial and
# oversized drops in the interpreter, replay checker and linked module.
clang=${CLANG:-$(lean --print-prefix)/bin/clang}
cat >"$work/main.c" <<'EOF2'
#include <stdint.h>
extern int32_t checkLength(uint32_t);
int main(void) { return checkLength(0); }
EOF2
for n in 0 1 2 3 9223372036854775807; do
    expected=0
    if [ "$n" = 0 ]; then expected=2; elif [ "$n" = 1 ]; then expected=1; fi
    cat > "$work/drop.impl" <<EOF2
(program (entry checkLength)
  (fn checkLength ((n u32)) i32
    (ite (binary i64Eq (bytesLength (bytesDrop (decimal (i64 5)) (i64 $n))) (i64 $expected))
      (return (i32 0)) (return (i32 1)))))
EOF2
    expect_exit 0 "$bin/gnosis-run" --impl "$work/drop.impl" 0
    expect_exit 0 "$bin/gnosis-verify" --impl "$work/drop.impl" 0 0
    expect_exit 0 "$bin/gnosis-compile" "$work/drop.impl" "$work/drop.ll"
    expect_exit 0 "$clang" "$work/drop.ll" "$work/main.c" -o "$work/drop"
    expect_exit 0 "$work/drop"
done
echo 'PASS interpreted and native byte drops'
