#!/bin/sh
set -eu
wf=.lake/build/bin/gnosis-workflow
cc=.lake/build/bin/gnosis-compile
lib=libraries/cli/Cli
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
clang=${CLANG:-$(command -v clang || printf '%s/bin/clang' "$(lean --print-prefix)")}

"$wf" --check-cli "$lib.impl" "$lib.spec" "$lib.bind" "$lib.proof"
cat >"$tmp/demo.impl" <<'EOF'
namespace Test.Options
import Gnosis.Cli
import Gnosis.Stream
fun gnosis_main (n : i32) : i32 =
  let
    val opts = [flag "v" "verbose", value "o" "output-file", flag "q" "quiet"]
    val parsed = Cli.parse opts n
    val file = Cli.value parsed "output-file"
    val i = ref (Cli.first parsed)
    val left = ref (Cli.remaining parsed)
    val offset : i64 ref = ref 0
  in
    if Cli.invalid parsed then 2
    else (
      if Cli.present parsed "verbose" then streamPutText 1 "v" else ();
      if Cli.present parsed "quiet" then streamPutText 1 "q" else ();
      if Cli.present parsed "output-file" then (
        streamPutText 1 "=";
        while argByte file (!offset) > 0 do (
          streamPutByte 1 (argByte file (!offset)); offset := !offset + 1
        )
      ) else ();
      while !left > 0 do (
        streamPutText 1 "|"; offset := 0;
        while argByte (!i) (!offset) > 0 do (
          streamPutByte 1 (argByte (!i) (!offset)); offset := !offset + 1
        );
        i := !i + 1; left := !left - 1
      );
      0
    )
  end
EOF
build() {
    "$cc" "$1" "$tmp/demo.ll" --cli "$lib.impl"
    "$clang" "$tmp/demo.ll" build/libgnosis-linux.a -o "$tmp/demo"
}
build "$tmp/demo.impl"
"${LAKE:-lake}" env lean -DautoImplicit=false -DwarningAsError=true --run verifier/Tests/Cli.lean "$tmp/demo"
expect() {
    want=$1
    shift
    printf '%s' "$want" >"$tmp/expected"
    "$tmp/demo" "$@" >"$tmp/out" 2>"$tmp/err"
    cmp "$tmp/expected" "$tmp/out"
    test ! -s "$tmp/err"
}
bad() {
    status=0
    "$tmp/demo" "$@" >"$tmp/out" 2>"$tmp/err" || status=$?
    test "$status" = 2
    test ! -s "$tmp/out"
}
expect ''
expect 'vq=A B|x|y' -vqvo 'A B' x y
expect 'q=-v|--unknown' --quiet --output-file -v -- --unknown
expect 'v=--|-' -o -- -v -
expect 'v=|first|--quiet' -v -o '' first --quiet
expect 'q=last' --output-file first -qo last
expect '|-|-v' - -v
expect '||-v' '' -v
expect 'v||--|--quiet' --verbose -- '' -- --quiet
expect 'v' -vvvvv --verbose -v
expect "$(printf '=\377|\200')" -o "$(printf '\377')" "$(printf '\200')"
bad --output-file
bad -vqo
bad -ov
bad -vxo file
bad --output-file=file
bad --ver
bad ---quiet
bad -z
bad "-$(printf '\377')"

# Empty declarations still honor -- and preserve positional arguments.
sed -e 's/val opts = .*/val opts = []/' -e 's/Cli.value parsed "output-file"/0/' \
    -e 's/Cli.present parsed "[^"]*"/false/g' "$tmp/demo.impl" >"$tmp/empty.impl"
build "$tmp/empty.impl"
expect '|--verbose' -- --verbose
expect '|file|-v' file -v
bad -v

reject_source() {
    sed "$1" "$tmp/demo.impl" >"$tmp/bad.impl"
    if "$cc" "$tmp/bad.impl" "$tmp/bad.ll" --cli "$lib.impl" >"$tmp/log" 2>&1; then exit 1; fi
    grep -Fq "$2" "$tmp/log" || { cat "$tmp/log"; exit 1; }
}
reject_source 's/flag "q"/flag "v"/' 'duplicate option'
reject_source 's/"quiet"/"verbose"/g' 'duplicate option'
reject_source 's/flag "q"/flag "--"/' 'short option'
reject_source 's/flag "q" "quiet"/flag "q" "-quiet"/' 'invalid option'
reject_source 's/Cli.value parsed "output-file"/Cli.value parsed "quiet"/' 'takes no value'
reject_source 's/Cli.present parsed "verbose"/Cli.present parsed "bad"/' 'undeclared option'
reject_source 's/Cli.first parsed/!cli_index/' 'reserved'
reject_source 's/Cli.first parsed/Cli.first wrong/' "expected 'parsed'"
reject_source '/import Gnosis.Cli/d' 'expected namespace'
if "$cc" "$tmp/demo.impl" "$tmp/bad.ll" >"$tmp/log" 2>&1; then exit 1; fi

for ext in impl spec bind proof; do cp "$lib.$ext" "$tmp/Cli.$ext"; done
reject_case() {
    sed "$2" "$lib.$1" >"$tmp/Cli.$1"
    if "$wf" --check-cli "$tmp/Cli.impl" "$tmp/Cli.spec" "$tmp/Cli.bind" "$tmp/Cli.proof" >"$tmp/log" 2>&1; then
        echo "accepted invalid CLI $1"
        exit 1
    fi
    grep -Fq "$3" "$tmp/log" || { cat "$tmp/log"; exit 1; }
    cp "$lib.$1" "$tmp/Cli.$1"
}
reject_case impl 's/byte := 0/byte := false/' 'implementation'
reject_case impl 's/cli_pos := 1/cli_pos := false/' 'implementation'
reject_case impl 's/then 3 else 4/then 2 else 4/' 'incorrect CLI case'
reject_case spec 's/takeTwo/takeOne/' 'incorrect CLI case'
reject_case bind 's/last, nextArg/nextArg, last/' 'binding'
reject_case proof '/case flag.*nextChar/d' 'incorrect CLI case'
reject_case proof 's/\[true\]/[false]/' 'incorrect CLI case'
reject_case proof 's/flag       last/flag       any/' 'overlapping'
printf 'PASS CLI flags, values, operand order, empty table and invalid sources and proofs\n'

# A function with the old hook name has no implicit effect. The actual
# entry makes ordinary unary calls, then shifts the view exactly once.
cat >"$tmp/unary.impl" <<'EOF2'
namespace Test.Calls
import Gnosis.Stream
fun gnosis_inputs (ignored : i32) : i32 = 0
fun inc (n : i32) : i32 = n + 1
fun twice (n : i32) : i32 =
  let val a = inc n in inc a end
fun gnosis_main (argc : i32) : i32 =
  let
    val n = twice argc
    val bad = selectInputs ~2
    val count = selectInputs 2
    val again = selectInputs 1
  in
    if n = 4 then
      if bad = ~1 then
        if count = 1 then
          if again = ~1 then
            if argEquals 1 "second" then 0 else 6
          else 5
        else 4
      else 3
    else 2
  end
EOF2
"$cc" "$tmp/unary.impl" "$tmp/unary.ll"
"$clang" "$tmp/unary.ll" build/libgnosis-linux.a -o "$tmp/unary"
"$tmp/unary" first second
for edit in 's/twice argc/twice true/' 's/inc n/inc ~2147483649/' 's/inc a/inc true/'; do
    sed "$edit" "$tmp/unary.impl" >"$tmp/illtyped.impl"
    if "$cc" "$tmp/illtyped.impl" "$tmp/illtyped.ll" >"$tmp/log" 2>&1; then exit 1; fi
    grep -Eq "expected i32 argument|literal out of range for i32" "$tmp/log"
done
echo 'PASS unary bindings, tail calls, signed literals and explicit one-shot selection'

# The explicit input selector uses the same library. Its return
# value reindexes argv for the next entry. A count of zero is legal.
cat >"$tmp/inputs.impl" <<'EOF'
namespace Test.Inputs
import Gnosis.Stream
import Gnosis.Cli
fun gnosis_inputs (argc : i32) : i32 =
  let
    val opts = [value "o" "output"]
    val args = Cli.parse opts argc
  in
    if Cli.invalid args then 0 else Cli.first args
  end

fun copyInputs (count : i32) : i32 =
  if count = 0 then streamPutText 1 "empty"
  else if argEquals 1 "first" then
    if argEquals 2 "second" then streamPutText 1 "ordered" else 2
  else 2

fun gnosis_main (argc : i32) : i32 =
  let val first = gnosis_inputs argc in
    if first = ~1 then 0
    else
      let val count = selectInputs first in
        if count < 0 then 1
        else copyInputs count
      end
  end
EOF
build "$tmp/inputs.impl"
expect 'empty' --
expect 'empty' -o name
expect 'ordered' --output -- -- first second
expect 'ordered' first second
# Diagnose an obsolete implicit hook. Extra stream declarations are
# permitted before the final driver and still require bindings in a proof.
sed '/^fun gnosis_main /,$d;s/fun copyInputs /fun gnosis_main /' "$tmp/inputs.impl" >"$tmp/old.impl"
if "$cc" "$tmp/old.impl" "$tmp/old.ll" --cli "$lib.impl" >"$tmp/log" 2>&1; then exit 1; fi
grep -Fq 'explicit gnosis_main driver' "$tmp/log"
sed '/^fun gnosis_main /i\
fun identity (n : i32) : i32 = n' "$tmp/inputs.impl" >"$tmp/multi.impl"
build "$tmp/multi.impl"
expect 'ordered' -- first second
# Recheck the generated selector at the source and both modeled targets.
# A required value can itself be "--". Only the next "--" ends parsing.
sed 's/\[value "o" "output"\]/Cli.command "test" "Select files." [flag "v" "verbose" "Verbose.", value "o" "output" "OUT" "Output.", many "FILE" "Input files."]/' \
    "$tmp/inputs.impl" >"$tmp/selector.impl"
selection() {
    input=$1
    shift
    "$wf" --check-selector "$tmp/$input.impl" --cli "$lib.impl" "$lib.spec" "$lib.bind" "$lib.proof" -- "$@"
}
selection selector | grep -F 'PASS selector first=1 count=0 probes=0'
selection selector --output -- -- first second | grep -F 'PASS selector first=4 count=2 '
selection selector -vv -- -notes '' copy copy | grep -F 'PASS selector first=3 count=4 '
selection selector -- | grep -F 'PASS selector first=2 count=0 '
sed 's/Cli.first args/1/' "$tmp/selector.impl" >"$tmp/wrong.impl"
if selection wrong -- -notes >"$tmp/log" 2>&1; then exit 1; fi
grep -F 'selector disagrees with the first operand' "$tmp/log"
if selection selector --help >"$tmp/log" 2>&1; then exit 1; fi
if selection selector --unknown >"$tmp/log" 2>&1; then exit 1; fi
if selection inputs >"$tmp/log" 2>&1; then exit 1; fi
grep -F 'requires Cli.command' "$tmp/log"
# A selector returning an out-of-range start cannot reach copyInputs.
for index in 0 2; do
    sed "s/else Cli.first args/else $index/" "$tmp/inputs.impl" >"$tmp/range.impl"
    build "$tmp/range.impl"
    status=0
    "$tmp/demo" >"$tmp/out" || status=$?
    test "$status" = 1
    test ! -s "$tmp/out"
done
printf 'PASS Linux input selection, argument reindexing and range checks\n'

# Command groups own no positionals. A leaf controls its own flags,
# positional arity and help. Argument indices refer to the original argv.
commands=tests/integration/Commands.impl
build "$commands"
tree=tests/integration/Commands
"$wf" --interface "$tree.spec" "$tree.bind" >"$tmp/tree.json"
"$wf" --build "$commands" "$tree.spec" "$tree.bind" "$tree.proof" "$tmp/tree.ll" \
    --cli "$lib.impl" "$lib.spec" "$lib.bind" "$lib.proof" --against "$tmp/tree.json" >"$tmp/log"
grep -Fq 'R checked CLI exit claim startup' "$tmp/log"
grep -Fq "admitted command paths reach the checked parser cursor, count and option slots" "$tmp/log"
cmp "$tmp/demo.ll" "$tmp/tree.ll"
# A nested parser proof must stand on its own. Remove all concrete runs
# and keep just the command grammar, exit policy and R proof.
for ext in spec proof; do
    sed '/^executions$/,/^end$/d' "$tree.$ext" >"$tmp/dispatch.$ext"
done
sed '/^bind listing /d' "$tree.bind" >"$tmp/dispatch.bind"
"$wf" --prove "$commands" "$tmp/dispatch.spec" "$tmp/dispatch.bind" "$tmp/dispatch.proof" \
    --cli "$lib.impl" "$lib.spec" "$lib.bind" "$lib.proof" >"$tmp/log"
grep -Fq 'admitted command paths reach the checked parser cursor' "$tmp/log"
grep -Fq 'named operand indices and lengths' "$tmp/log"
if grep -q 'execution claim listing' "$tmp/log"; then exit 1; fi
echo 'PASS nested command arrival and exits without any concrete execution claims'
reject_tree() {
    for role in spec proof bind; do cp "$tree.$role" "$tmp/tree.$role"; done
    cp "$lib.impl" "$tmp/tree.impl"
    sed "$2" "$tmp/tree.$1" >"$tmp/change"
    if cmp -s "$tmp/change" "$tmp/tree.$1"; then echo "unused tree mutation $2"; exit 1; fi
    mv "$tmp/change" "$tmp/tree.$1"
    if "$wf" --prove "$commands" "$tmp/tree.spec" "$tmp/tree.bind" "$tmp/tree.proof" \
        --cli "$tmp/tree.impl" "$lib.spec" "$lib.bind" "$lib.proof" >"$tmp/log" 2>&1; then
        echo "accepted incorrect tree $2"; exit 1
    fi
    grep -Fq "$3" "$tmp/log" || { cat "$tmp/log"; exit 1; }
}
reject_tree spec 's/operands 1 to 2/operands 1 to 3/' 'CLI behavior differs'
reject_tree spec 's/on failure 1/on failure 0/' "fact 'early'"
reject_tree spec 's/diagnostic to 2/diagnostic to 1/' 'must go to stderr'
reject_tree bind '/bind startup/d' 'bind each command claim'
reject_tree proof '/^exits$/,$d' 'unexpected end of source'
reject_tree impl 's/cli_offset = 48/cli_offset = 49/' "fact 'early'"
reject_tree impl 's/cli_byte = 39/cli_byte = 38/' "fact 'early'"
echo 'PASS universal CLI tree, checked emission and altered diagnostic proofs'

"${LAKE:-lake}" env lean -DautoImplicit=false -DwarningAsError=true --run verifier/Tests/Cli.lean commands "$tmp/demo"
expect 'list' remote list
expect 'list!' remote list --verbose
expect 'addn' remote add name
expect 'addnu' remote add name url
expect 'add--' remote add -- -v --help
expect 'showoab!' show -vo output a b
expect 'showab-' show a b -v
expect 'show-' show -- --help
expect 'show-x' show --output -- x
expect 'show-x' show -o --usage x
expect 'show-' show -- --usage
expect 'showa-' show a --usage
# The explicit synopsis is shared by standalone usage and both help forms.
page() {
    file=$1
    shift
    "$tmp/demo" "$@" --help >"$tmp/$file" 2>"$tmp/err"
    test ! -s "$tmp/err"
    "$tmp/demo" "$@" -h >"$tmp/short" 2>"$tmp/err"
    test ! -s "$tmp/err"
    cmp "$tmp/$file" "$tmp/short"
    "$tmp/demo" "$@" --usage >"$tmp/usage" 2>"$tmp/err"
    test ! -s "$tmp/err"
    head -n 1 "$tmp/$file" | cmp "$tmp/usage" -
}
page root
page group remote
page leaf remote add
page show show
grep -Fqx 'usage: tool [-h] [--usage] {show,remote} ...' "$tmp/root"
grep -Fqx '  show    Show files.' "$tmp/root"
grep -Fqx '  remote  Manage remotes.' "$tmp/root"
grep -Fqx 'usage: tool remote [-h] [--usage] {add,list} ...' "$tmp/group"
grep -Fqx "Run 'tool remote COMMAND --help' for help with a command." "$tmp/group"
grep -Fqx 'usage: tool remote add [-h] [--usage] [--] NAME [URL]' "$tmp/leaf"
grep -Fqx '  tool remote add origin https://example.org' "$tmp/leaf"
grep -Fqx 'URL is optional for local names.' "$tmp/leaf"
cat >"$tmp/expected" <<'HELP'
usage: tool show [-v] [-o PATH] [-h] [--usage] [--] FILE...

Show files. List them in the order given.

Arguments:
  FILE  Files to show.

Options:
  -v, --verbose      Show details.
  -o, --output PATH  Write output to PATH.
  -h, --help         Show this help and exit.
      --usage        Show the usage line and exit.

Examples:
  tool show -vo result.txt a b
HELP
cmp "$tmp/expected" "$tmp/show"
if grep -Fq -- '--output' "$tmp/group" "$tmp/leaf"; then exit 1; fi
"$tmp/demo" show -vh --bogus >"$tmp/out" 2>"$tmp/err"
cmp "$tmp/show" "$tmp/out"
test ! -s "$tmp/err"
if "$tmp/demo" remote --usage >/dev/full 2>"$tmp/err"; then exit 1; fi
reject_args() {
    reason=$1
    shift
    status=0
    "$tmp/demo" "$@" >"$tmp/out" 2>"$tmp/err" || status=$?
    test "$status" = 1
    test ! -s "$tmp/out"
    grep -Fq "$reason" "$tmp/err"
    grep -Fq 'usage: tool' "$tmp/err"
    grep -Fq " --help' for more information." "$tmp/err"
}
reject_args "missing command"
reject_args "unknown command 'rem'" rem
reject_args "missing command" remote
reject_args "unknown command 'remove'" remote remove
reject_args "missing argument NAME" remote add
cat >"$tmp/expected" <<'ERROR'
usage: tool remote add [-h] [--usage] [--] NAME [URL]
tool remote add: missing argument NAME
Try 'tool remote add --help' for more information.
ERROR
cmp "$tmp/expected" "$tmp/err"
reject_args "too many arguments, unexpected 'extra'" remote add name url extra
reject_args "too many arguments, unexpected 'name'" remote list name
reject_args "invalid option '--output'" remote list --output
reject_args "invalid option '-vx'" show -vx
reject_args "missing argument FILE" show --verbose
reject_args "missing value for --output PATH" show -o
reject_args "missing value for --output PATH" show --output
reject_args "use a separate value for --output PATH" show -voout
reject_args "unknown command 'bad????'" remote "$(printf "bad\033\012'\377")"
reject_args "unknown command '123456789012345678901234567890123456789012345678...'" \
    1234567890123456789012345678901234567890123456789
reject_command() {
    sed "$1" "$commands" >"$tmp/bad-command.impl"
    if "$cc" "$tmp/bad-command.impl" "$tmp/bad.ll" --cli "$lib.impl" >"$tmp/log" 2>&1; then exit 1; fi
    grep -Fq "$2" "$tmp/log" || { cat "$tmp/log"; exit 1; }
}
reject_command 's/command "list"/command "add"/' 'duplicate command'
reject_command 's/flag "v"/flag "h"/' 'reserved help option'
reject_command 's/"verbose"/"usage"/' 'reserved usage option'
reject_command 's/epilog /epilog "extra", epilog /' 'duplicate command epilog'
reject_command 's/example "-vo result.txt a b"/example " "/' 'nonempty description'
reject_command 's/optional "URL"/optional "NAME"/' 'duplicate operand'
reject_command 's/argument "NAME"/many "NAME"/' 'variadic operand must be last'
reject_command 's/argument "NAME"/optional "NAME"/; s/optional "URL"/argument "URL"/' 'required operand after optional'
reject_command 's/selected args "remote add"/selected args "missing"/' 'undeclared command'
reject_command 's/count args "FILE"/count args "PATH"/' 'undeclared operand'
reject_command 's/command "show"/flag "x" "extra" "Extra.", command "show"/' 'leaf commands'
printf 'PASS command dispatch, generated help, argument counts and invalid declarations\n'

# Usage wrapping must agree on every output path. Use a long option
# to force an indented description and multiple values to test key lookup.
cat >"$tmp/archive.impl" <<'EOF'
namespace Example.Test
import Gnosis.Stream
import Gnosis.Cli

fun gnosis_main (argc : i32) : i32 =
  let
    val cmd = Cli.command "archive" "Bundle multiple sets of files into one archive. Extract a named bundle or list all members of a file." [
      value "d" "destination" "DIRECTORY" "Store each file in the named directory, while preserving existing permissions and filenames.",
      value "e" "exclude-pattern" "GLOB" "Ignore inputs matching a glob.",
      value "f" "filename" "PATH" "Choose a destination.",
      value "u" "user" "USER" "Use the given user.",
      value "g" "group" "GROUP" "Use the given group.",
      value "r" "retry" "SECONDS" "Retry a failed connection.",
      flag "k" "keep-existing-output-files" "Keep existing files when extracting in an occupied directory.",
      argument "INPUT" "Input archive.",
      argument "OUTPUT" "Output archive."
    ]
    val args = Cli.parse cmd argc
  in
    0
  end
EOF
build "$tmp/archive.impl"
"$tmp/demo" --usage >"$tmp/usage"
cat >"$tmp/expected" <<'EOF'
usage: archive [-d DIRECTORY] [-e GLOB] [-f PATH] [-u USER] [-g GROUP]
       [-r SECONDS] [-k] [-h] [--usage] [--] INPUT OUTPUT
EOF
cmp "$tmp/expected" "$tmp/usage"
"$tmp/demo" --help >"$tmp/help"
head -n 2 "$tmp/help" | cmp "$tmp/usage" -
awk 'length > 80 {exit 1}' "$tmp/help"
grep -Fxq '  -k, --keep-existing-output-files' "$tmp/help"
grep -Fxq '                              preserving existing permissions and filenames.' "$tmp/help"
for option in missing retry; do
    if test "$option" = missing; then
        set -- input
        diagnostic='missing argument OUTPUT'
    else
        set -- -d here --retry
        diagnostic='missing value for --retry SECONDS'
    fi
    if "$tmp/demo" "$@" >"$tmp/out" 2>"$tmp/err"; then exit 1; fi
    test ! -s "$tmp/out"
    head -n 2 "$tmp/err" | cmp "$tmp/usage" -
    grep -Fxq "archive: $diagnostic" "$tmp/err"
done
printf 'PASS wrapped usage, aligned help and targeted error messages\n'
