#!/bin/sh
set -eu
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
wf=.lake/build/bin/gnosis-workflow
build/heap-test
for op in uninitialized overflow limit offset bounds base partial leak stale grow double; do
    status=0
    build/heap-test "$op" 2>"$work/error" || status=$?
    test "$status" = 125 && grep -q 'invalid heap operation' "$work/error" || exit 1
done

check() {
    "$1" "$2" >"$work/out" 2>"$work/result"
    printf %s "$3" | cmp - "$work/out"
    printf '%s\n' "$4" | cmp - "$work/result"
}
check build/views 4294967299 '' 4294967809
check build/views -1 '' -4294966783
check build/emit 0 '' 0
check build/emit 2 21 0

# Both size operands carry unsigned bit patterns, even when LLVM prints
# a negative i64 literal. Multiplying by zero must issue a fresh block.
v=examples/views/views
sed '/val p = malloc/i\    val a = calloc 18446744073709551615 0\n    val b = calloc 0 9223372036854775808\n    val _ = free a\n    val _ = free b' "$v.impl" >"$work/zero.impl"
"$wf" --memory "$work/zero.impl" "$v.spec" "$v.bind" "$v.proof" --emit "$work/zero.ll"
sh compiler/linux-entry.sh --heap "$work/zero.ll" "$work/zero.o"
"${CC:-cc}" "$work/zero.o" build/heap-main.o build/heap.o -o "$work/zero"
check "$work/zero" -1 '' -4294966783
check "$work/zero" 4294967299 '' 4294967809
# Fail the second POSIX stdout write inside the real stream runtime.
cat >"$work/refuse.c" <<'END'
#include <unistd.h>
#include <errno.h>
ssize_t __real_write(int, const void *, size_t);
ssize_t __wrap_write(int fd, const void *data, size_t n) {
    static int calls;
    if (fd == 1 && ++calls == 2) { errno = EIO; return -1; }
    return __real_write(fd, data, n);
}
END
"${CC:-cc}" -Wl,--wrap=write "$work/refuse.c" build/emit.o \
    build/heap-main.o build/heap.o build/libgnosis-linux.a -o "$work/refuse"
check "$work/refuse" 2 2 1

# Compare all service arguments and replies, including silent ABI calls,
# at the boundary of the same compiled application object.
"${LAKE:-lake}" env lean -DautoImplicit=false -DwarningAsError=true --run \
    tests/integration/HeapTrace.lean "$work" emit views
observe() {
    app=$1
    shift
    "${CC:-cc}" -std=c11 -Wall -Wextra -Werror -Iruntime "$work/observe.c" "@$work/observe.flags" \
        "$@" "build/$app.o" build/heap-main.o build/heap.o build/libgnosis-linux.a -o "$work/observed"
}
compare() {
    "$work/observed" "$1" >"$work/out" 2>"$work/tape"
    printf %s "$2" | cmp - "$work/out"
    cmp "$work/$3" "$work/tape"
}
observe views
compare 4294967299 '' positive
compare -1 '' negative
observe emit
compare 0 '' empty
compare 2 21 sent
observe emit -Wl,--wrap=write "$work/refuse.c"
compare 2 2 refused
echo 'PASS native service calls, arguments, replies and results match all five decoded runs'

p=examples/emit/emit
memory() { "$wf" --memory "$p.impl" "$p.spec" "$p.bind" "$p.proof" "$@"; }
CLANG=false memory --check build/emit.ll
sed 's/gnosis_heap_enter(i64 8)/gnosis_heap_enter(i64 9)/' build/emit.ll >"$work/edit.ll"
if memory --check "$work/edit.ll" >"$work/log" 2>&1; then exit 1; fi
grep -q 'differs from generated file' "$work/log"
cp build/emit.ll "$work/good.ll"
if CLANG=false memory --emit "$work/good.ll" >"$work/log" 2>&1; then exit 1; fi
grep -q 'Clang rejected' "$work/log"
cmp build/emit.ll "$work/good.ll"
cp "$p.impl" "$work/in.impl"
if "$wf" --memory "$work/in.impl" "$p.spec" "$p.bind" "$p.proof" --emit "$work/in.impl" >"$work/log" 2>&1; then exit 1; fi
grep -q 'separate output' "$work/log"
cmp "$p.impl" "$work/in.impl"
echo 'PASS heap ABI, checked IR replay, immutable inputs, refusal and native cleanup'
