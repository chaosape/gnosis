#!/bin/sh
# Compile a single closed Linux application. Only the verified application
# entry may resolve outside this object. The runtime supplies main.
set -eu
entry=gnosis_main
if test "${1:-}" = --heap; then entry=gnosis_heap_main; shift; fi
test "$#" = 2 || { echo 'usage: linux-entry.sh [--heap] APPLICATION.ll APPLICATION.o' >&2; exit 2; }
test ! "$1" -ef "$2" || { echo 'expected separate object output' >&2; exit 2; }
work=$(mktemp -d "$(dirname "$2")/.entry.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
"${CLANG:-clang}" -Wno-override-module -c "$1" -o "$work/code.o"
"${OBJCOPY:-objcopy}" --keep-global-symbol="$entry" "$work/code.o" "$work/local.o"
"${NM:-nm}" -g --defined-only -P "$work/local.o" > "$work/exports"
awk -v entry="$entry" 'NR != 1 || $1 != entry || $2 != "T" {exit 1} END {if (NR != 1) exit 1}' "$work/exports" ||
    { echo "expected exactly one application export, $entry" >&2; exit 1; }
mv -- "$work/local.o" "$2"
