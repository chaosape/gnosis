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
cat >"$work/refuse.c" <<'END'
#include "streams.h"
int32_t __real_gnosis_stream_put_int(int32_t, int64_t);
int32_t __wrap_gnosis_stream_put_int(int32_t fd, int64_t n) {
    if (n == 1) return -1;
    return __real_gnosis_stream_put_int(fd, n);
}
END
"${CC:-cc}" -Iruntime -Wl,--wrap=gnosis_stream_put_int "$work/refuse.c" build/emit.o \
    build/heap-main.o build/heap.o build/libgnosis-linux.a -o "$work/refuse"
check "$work/refuse" 2 2 1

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
