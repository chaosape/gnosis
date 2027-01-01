import Verifier.CliProjection
import Verifier.CliScan
import Verifier.CliPolicy

namespace CliTests
open Gnosis.Verifier.Cli

section
open Gnosis.Language Gnosis.Language.Cli

-- Corrupt the generated assignments after parsing. The zero case alone
-- cannot see a wrong present index or a truncated variadic length.
private def slice (index count : Expr) (absent : Int32) : Stmt :=
  let i := operandSlot 0 true
  let n := operandSlot 0 false
  .ite (.var "cli_invalid") (.return (.i32Lit 1))
    (.local i .i32 (.i32Lit absent) (.local n .i32 (.i32Lit 0)
      (.seq (.ite (.unary .i32SgtZero (.var "cli_left"))
        (.seq (.assign i index) (.assign n count)) (.discard .unit))
        (.return (.var i)))))

private def acceptsSlice (i n : Expr) (absent : Int32 := 0) :=
  let c := Command.mk "run" "" [] [.mk "FILE" .many ""] [] [] none
  (OptionCode.Projection.check (.mk "run" [] "") c (slice i n absent)).toOption.isSome

#guard acceptsSlice (.var "cli_index") (.var "cli_left")
#guard !acceptsSlice (.var "cli_index") (.var "cli_left") 1
#guard !acceptsSlice (.i32Lit 1) (.var "cli_left")
#guard !acceptsSlice (.var "cli_index") (.i32Lit 1)
end

private def impl := include_str "../../libraries/cli/Cli.impl"
private def spec := include_str "../../libraries/cli/Cli.spec"
private def binding := include_str "../../libraries/cli/Cli.bind"
private def proof := include_str "../../libraries/cli/Cli.proof"

private def options : Options :=
  [.mk 'v' "verbose" false 1, .mk 'o' "output-file" true 2, .mk 'q' "quiet" false 3]

private def raw (s : String) := s.toUTF8.data.toList

private def check : Except String Bool := do
  let v <- verify impl spec binding proof
  let parse := fun args => walk v.select options (args.map raw) []
  let result := parse ["-vo","-q","--output-file","","--","--verbose","file"]
  let expected := Result.mk [("verbose",none), ("output-file",some (raw "-q")), ("output-file",some [])]
    [raw "--verbose", raw "file"]
  return result == some expected && parse [] == some (.mk [] []) &&
    parse ["-","--"] == some (.mk [] [raw "-",raw "--"]) &&
    parse ["--quiet","--",""] == some (.mk [("quiet",none)] [[]]) &&
    parse ["--output-file"] == none && parse ["-ov","file"] == none &&
    parse ["-v?"] == none && parse ["--verboseX"] == none &&
    walk v.select options [[45,111],[255],[128]] [] ==
      some (.mk [("output-file",some [255])] [[128]])

#guard check.toOption == some true

private def ascii (arg : Arg) := String.ofList (arg.map (fun c => Char.ofNat c.toNat))

private def display (r : Result) : String :=
  let present := fun key => r.hits.any (fun hit => hit.1 == key)
  let output := match r.hits.reverse.lookup "output-file" with
    | some (some bytes) => "=" ++ ascii bytes
    | _ => ""
  (if present "verbose" then "v" else "") ++
    (if present "quiet" then "q" else "") ++ output ++
    String.join (r.operands.map fun arg => "|" ++ ascii arg)

/-- Differential test for the native client built by integration/cli.sh.
Only ASCII samples are passed through the text process API. The shell
checks raw bytes separately. -/
def compareNative (bin : String) : IO Unit := do
  let .ok v := verify impl spec binding proof | throw (IO.userError "CLI proof failed")
  let samples := ["", "-", "--", "file", "two words", "-v", "-q", "-o", "-vvq", "-qvo",
    "-ov", "-vx", "--verbose", "--quiet", "--output-file", "--output-file=x", "---"]
  for x in samples do
    for y in samples do
      let args := [x, y, "-q", "end"]
      let (code, expected) : Prod UInt32 String :=
        match walk v.select options (args.map raw) [] with
        | none => (2, "")
        | some result => (0, display result)
      let out <- IO.Process.output {cmd := bin, args := args.toArray}
      unless out.exitCode == code && out.stdout == expected && out.stderr.isEmpty do
        throw (IO.userError s!"CLI disagreement on {repr args}, expected {code} {repr expected}, got {out.exitCode} {repr out.stdout}")
  IO.println s!"PASS native and reference CLI agree on {samples.length ^ 2} argument vectors"

private def commands : Except String Gnosis.Language.Cli.Command := do
  let (_,tokens) <- Gnosis.Language.Tokens.splitHeader
    (include_str "../../tests/integration/Commands.impl")
  let "command" :: rest := tokens.dropWhile (fun t => t != "command")
    | throw "missing command declaration"
  let (root,_) <- Gnosis.Language.Cli.Command.parse.run rest
  return root

-- The reviewed tree names no display strings, file labels or examples.
private def arguments := "cli
  case \"show\"
    flag \"-v\" = \"--verbose\"
    value \"-o\" = \"--output\"
    operands 1 or more
  end
  case \"remote\"
    case \"add\" operands 1 to 2 end
    case \"list\" flag \"-v\" = \"--verbose\" operands 0 end
  end
end"

private def matchesPolicy (text : String) : Bool :=
  match commands with
  | .error _ => false
  | .ok c => (Grammar.check text (some c)).toOption.isSome

#guard matchesPolicy arguments
#guard !matchesPolicy (arguments.replace "value" "flag")
#guard !matchesPolicy (arguments.replace "1 to 2" "1 to 3")
#guard !matchesPolicy (arguments.replace "add" "list")
#guard !matchesPolicy (arguments.replace "remote" "local")
#guard !matchesPolicy (arguments.replace "1 or more" "1")
#guard !matchesPolicy "cli operands 0 or more end"

private def examples : Except String Bool := do
  let v <- verify impl spec binding proof
  let root <- commands
  let parse := fun args => invoke v.select root (args.map raw)
  return parse ["remote","add","name"] ==
      some (["remote","add"], .mk [] [raw "name"]) &&
    parse ["show","-vo","--","file"] ==
      some (["show"], .mk [("verbose",none),("output",some (raw "--"))] [raw "file"]) &&
    parse ["show","--help"] == none && parse ["remote","list","--usage"] == none &&
    parse ["show","--usage","file"] == none && parse ["remote","add"] == none &&
    parse ["show","-o","--usage","file"] ==
      some (["show"], .mk [("output",some (raw "--usage"))] [raw "file"]) &&
    parse ["remote","list","-o","file"] == none && parse ["missing"] == none

#guard examples.toOption == some true

private def summary (path : List String) (r : Result) : String :=
  let first := fun bytes => ascii (bytes.take 1)
  let output := match r.hits.reverse.lookup "output" with
    | some (some bytes) => first bytes
    | _ => ""
  path.getLast?.getD "" ++ output ++ String.join (r.operands.map first) ++
    (if r.hits.any (fun hit => hit.1 == "verbose") then "!" else "")

/-- Exercise all three leaves of Commands.impl, including the indexing
shift after a nested command and the absence of sibling options. -/
def compareCommands (bin : String) : IO Unit := do
  let .ok v := verify impl spec binding proof | throw (IO.userError "CLI proof failed")
  let .ok root := commands | throw (IO.userError "invalid command example")
  let paths := [["show"], ["remote","add"], ["remote","list"]]
  let suffixes := [[], ["arg"], ["--verbose"], ["--","-v"], ["-v","arg"], ["-o","out"],
    ["-vo","out","a","b"], ["-o","a","--output","b","file"], ["name","url"],
    ["one","two","three"], ["--output"], ["-x"], ["--","--help"]]
  for path in paths do
    for rest in suffixes do
      let args := path ++ rest
      let out <- IO.Process.output {cmd := bin, args := args.toArray}
      let agrees := match invoke v.select root (args.map raw) with
        | none => out.exitCode == 1 && out.stdout.isEmpty && !out.stderr.isEmpty
        | some (selected,r) =>
          out.exitCode == 0 && out.stdout == summary selected r && out.stderr.isEmpty
      unless agrees do
        throw (IO.userError s!"command disagreement on {repr args}, got {out.exitCode} {repr out.stdout}")
  IO.println s!"PASS native and reference dispatch agree on {paths.length * suffixes.length} argument vectors"

end CliTests

def main (args : List String) : IO Unit := do
  match args with
  | [bin] => CliTests.compareNative bin
  | ["commands", bin] => CliTests.compareCommands bin
  | _ => throw (IO.userError "expected [commands] and the path to the native test client")
