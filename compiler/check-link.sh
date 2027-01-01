#!/bin/sh
# Reconstruct a closed Linux application on this host. Check the exact
# inputs and output. This is a reproducibility test, not a linker proof.
set -eu
entry=gnosis_main
if test "${1:-}" = --heap; then entry=gnosis_heap_main; shift; fi
test "$#" -ge 3 || { echo 'usage: check-link.sh [--heap] APP RUNTIME_DIR CC [LDFLAGS...]' >&2; exit 2; }
app=$1
rt=$2
shift 2
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
archive=$rt/libgnosis-linux.a
if test "$entry" = gnosis_heap_main; then
    sh "$(dirname "$0")/linux-entry.sh" --heap "$app.ll" "$work/app.o"
    set -- "$@" "$work/app.o" "$rt/heap-main.o" "$rt/heap.o"
else
    sh "$(dirname "$0")/linux-entry.sh" "$app.ll" "$work/app.o"
    set -- "$@" "$work/app.o"
fi
cmp "$work/app.o" "$app.o"
printf '%s\n' entry.o streams.o services.o >"$work/expected"
"${AR:-ar}" t "$archive" >"$work/actual"
cmp "$work/expected" "$work/actual"
while read -r member; do
    "${AR:-ar}" p "$archive" "$member" >"$work/$member"
    cmp "$rt/$member" "$work/$member"
done <"$work/expected"
# Use the same object/archive order as the build. Honour make's library flags.
set -f
"$@" "$archive" ${LDLIBS:-} -o "$work/program"
cmp "$work/program" "$app"
"${NM:-nm}" -g -P "$app" >"$work/symbols"
awk -v symbol="$entry" '$1=="main" && $2=="T" {launcher++}
     $1==symbol && $2=="T" {entry++}
     $1 ~ /^gnosis_/ && $2=="U" {unresolved++}
     END {exit !(launcher==1 && entry==1 && !unresolved)}' "$work/symbols"
echo "PASS reproduced object, runtime archive members and linked executable for $app"
