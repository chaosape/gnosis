#!/bin/sh
# Compile a single closed Linux application. Only the verified application
# entry may resolve outside this object. The runtime supplies main.
set -eu
test "$#" = 2 || { echo 'usage: linux-entry.sh APPLICATION.ll APPLICATION.o' >&2; exit 2; }
test ! "$1" -ef "$2" || { echo 'expected separate object output' >&2; exit 2; }
work=$(mktemp -d "$(dirname "$2")/.entry.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
"${CLANG:-clang}" -Wno-override-module -c "$1" -o "$work/code.o"
"${OBJCOPY:-objcopy}" --keep-global-symbol=gnosis_main "$work/code.o" "$work/local.o"
"${NM:-nm}" -g --defined-only -P "$work/local.o" > "$work/exports"
awk 'NR != 1 || $1 != "gnosis_main" || $2 != "T" {exit 1} END {if (NR != 1) exit 1}' "$work/exports" ||
    { echo 'expected exactly one application export, gnosis_main' >&2; exit 1; }
mv -- "$work/local.o" "$2"
