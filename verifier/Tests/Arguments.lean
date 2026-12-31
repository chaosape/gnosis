import Verifier.OptionLookup
import Verifier.SelectorTrace

namespace Gnosis.Verifier.Stream.Statement.Argv.Tests
open Gnosis.Language Gnosis.Libraries
open Gnosis.Libraries.Arguments (View)
open Gnosis.Verifier.Cli (launch)

private def argv : View := .mk [[], [45,45], [255,128], [45,45,104]] (by
  intro w hit bad
  have ok : [[], [45,45], [255,128], [45,45,104]].all
      (fun a : List UInt8 => !(a.contains 0)) = true := by decide
  have h := List.all_eq_true.mp ok w hit
  simp at h
  exact h bad)

#guard value argv 0 0 == -1
#guard value argv 1 0 == -1
#guard value argv 2 0 == 45
#guard value argv 2 1 == 45
#guard value argv 2 2 == -1
#guard value argv 3 0 == 255
#guard value argv 3 1 == 128
#guard value argv 5 0 == -1
#guard value argv Int32.minValue 0 == -1
#guard value argv Int32.maxValue 0 == -1
#guard value argv 2 Int64.minValue == -1
#guard value argv 2 Int64.maxValue == -1
#guard Cli.Selector.accepts argv (call 3 1 128)
#guard !Cli.Selector.accepts argv (call 3 1 (-128))
#guard !Cli.Selector.accepts argv (call 0 0 45)
#guard !Cli.Selector.accepts argv (.mk .argByte [.i32 2, .i32 0] (.i64 45))
#guard !Cli.Selector.accepts argv (.mk .putByte [.i32 2, .i64 0] (.i64 45))
#guard (Cli.Selector.fromWords [[0]]).toOption.isNone

example : launch argv (-1) = .exit 0 := rfl
example : launch argv 0 = .exit 1 := rfl
example : launch argv 6 = .exit 1 := rfl
example : launch argv 5 = .start (Cli.suffix argv 4) 0 := rfl
example : launch argv 2 = .start (Cli.suffix argv 1) 3 := rfl

example (e : Object.Data) :
    Not (Api.Provable Arguments.theory Arguments.stepSlot
      (.fork (Arguments.code argv) (.fork e .leaf))) := by
  intro h
  cases ((Arguments.exact ..).mp h).1

private def test (i : Int32) :=
  ML.matchArg "matched" (.i32Lit i) ['-', '-'] (.return (.i32Lit 1)) (.return (.i32Lit 0))

example (rest : Calls) :
    Runs argv .i32 (test 2) (.mk []) (probes argv 2 0 2 ++ rest) (.returned (.i32 1)) rest :=
  (compare literal argv ['-', '-'] (by decide) rest _ rest).mpr (.intro rfl rfl)

example :
    Runs argv .i32 (test 4) (.mk []) (probes argv 4 0 2 ++ []) (.returned (.i32 0)) [] :=
  (compare literal argv ['-', '-'] (by decide) [] _ []).mpr (.intro rfl rfl)

-- A forged end marker after "--" would change the answer for "--h".
example (z : EvalResult) : Not (Runs argv .i32 (test 4) (.mk [])
    ([call 4 0 45, call 4 1 45, call 4 2 (-1)] ++ []) z []) := by
  intro h
  have eq := valid.mp ((consumed.mp h).2 _ (.tail _ (.tail _ (.head _))))
  exact (by decide : Not ((-1 : Int64) = value argv 4 2)) eq

end Gnosis.Verifier.Stream.Statement.Argv.Tests

namespace Gnosis.Verifier.Cli.Lookup.Tests
open Gnosis.Language.Cli (OptionDecl tableReady)
open Gnosis.Libraries.Arguments (View)

private def verbose : OptionDecl := .mk (some 'v') "verbose" false 1
private def output : OptionDecl := .mk (some 'o') "output" true 2
private def usage : OptionDecl := .mk none "usage" false 3
private def opts : Options := [verbose, output, usage]

#guard tableReady opts
#guard !(tableReady [verbose, {output with short := some 'v'}])
#guard !(tableReady [verbose, {output with long := "verbose"}])
#guard !(tableReady [verbose, {output with number := 1}])
#guard !(tableReady [{output with number := 0}])
#guard !(tableReady [{output with number := 2^63}])
#guard !(tableReady [{output with long := String.singleton (Char.ofNat 233)}])
#guard assignments opts (shortHit 118) == (2,1)
#guard assignments opts (shortHit 111) == (3,2)
#guard assignments opts (shortHit 255) == (4,0)

private def names : List Arg :=
  [[45,45,117,115,97,103,101], [45,45,117,115,97,103,101,120]]

private def args : View := .mk names (by
  intro w hit bad
  have ok : names.all (fun a => !(a.contains 0)) = true := by decide
  have h := List.all_eq_true.mp ok w hit
  simp at h
  exact h bad)

#guard assignments opts (longHit args 1) == (2,3)
#guard assignments opts (longHit args 2) == (4,0)

end Gnosis.Verifier.Cli.Lookup.Tests
