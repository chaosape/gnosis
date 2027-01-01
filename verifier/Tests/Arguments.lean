import Verifier.FoldProof
import Verifier.InputEffects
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

private def raw : Cli.Driver.State := .mk false argv (by unfold Cli.fits; decide)

#guard (Cli.Driver.advance raw 0).1 == -1
#guard (Cli.Driver.advance raw 1).1 == 4
#guard (Cli.Driver.advance raw 2).1 == 3
#guard (Cli.Driver.advance raw 5).1 == 0
#guard (Cli.Driver.advance raw 6).1 == -1
#guard (Cli.Driver.advance (Cli.Driver.advance raw 2).2 1).1 == -1

example : Cli.Driver.Selection argv (Cli.suffix argv 1) 2 3 :=
  Cli.Driver.selection (by unfold Cli.fits; decide) rfl

example : Cli.Driver.permits raw 6 (.i32 (-1)) (Arguments.code argv) :=
  (Cli.Driver.permits_iff ..).mpr (.intro rfl rfl)

example : Cli.Driver.permits (Cli.Driver.advance raw 2).2 1 (.i32 (-1))
    (InputView.code true (argv.words.drop 1)) :=
  (Cli.Driver.permits_iff ..).mpr (.intro rfl rfl)

-- Reject a forged count, a retained raw view and a malformed successor.
example (d : Object.Data) : Not (Cli.Driver.permits raw 2 (.i32 4) d) := by
  intro h
  have eq : Value.i32 4 = .i32 3 := ((Cli.Driver.permits_iff ..).mp h).1
  exact (by decide : Not ((4 : Int32) = 3)) (Value.i32.inj eq)

example : Not (Cli.Driver.permits raw 2 (.i32 3) (Arguments.code argv)) := by
  intro h
  have eq := ((Cli.Driver.permits_iff ..).mp h).2
  cases (Object.Data.fork.inj eq).1

example : Not (Cli.Driver.permits raw 2 (.i32 3) .leaf) := by
  intro h
  cases ((Cli.Driver.permits_iff ..).mp h).2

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

namespace Gnosis.Verifier.Stream.EntryCase.Tests
open Gnosis.Language

-- A third command can use the same mechanism without a copy or scan loop.
private def echo := "namespace Test.Echo
import Gnosis.Stream
fun gnosis_main (n : i32) : i32 = streamPutInt 1 (argByte n 0)"

private def checks (rows : String) : Bool := Id.run do
  let .ok p := ML.parseProgram echo | return false
  match typed : checkProgram p with
  | .error _ => return false
  | .ok () =>
    let spec := "namespace Test.Echo cli operands 0 or more " ++ rows ++ " end"
    match EntryCase.check spec typed 100 with
    | .ok c => return !c.rows.isEmpty
    | .error _ => return false

private def first := "witness [\"a\"] [streamPutInt 1 97 = 0] returns 0 "
#guard checks (first ++ "witness [] [streamPutInt 1 ~1 = ~1] returns ~1")
#guard !(checks (first ++ "witness [\"b\"] [streamPutInt 1 97 = 0] returns 0"))
#guard !(checks "witness [] [argByte 0 0 = 97, streamPutInt 1 97 = 0] returns 0")
#guard !(checks "witness [] [streamPutInt 1 18446744073709551615 = 0] returns 0")
#guard !(checks "witness [] [streamPutInt 1 ~1 = 0] returns 4294967296")
#guard !(checks "witness [] [streamPutInt 1 ~1 = 0, reportError 1] returns 0")

end Gnosis.Verifier.Stream.EntryCase.Tests

namespace Gnosis.Verifier.LinkProof.Tests
open Gnosis.Language
open Cli.OptionCode (projects)

private def checkText (term : String) (goal := "admitted -> parsed") :=
  let spec := "cli operands 0 or more ensures parsing : " ++ goal ++ " end"
  let proof := "cli show parsing by " ++ term ++ " end"
  (check (Cli.Grammar.claims spec) proof [parsing]).toOption.isSome

#guard checkText "intro xs mp Cli.parse (mp Cli.review xs)"
#guard checkText "intro input first (pair (mp Cli.parse (mp Cli.review input)) input)"
#guard !(checkText "intro xs mp Cli.parse xs")
#guard !(checkText "intro xs mp Cli.parse (mp Cli.review other)")
#guard !(checkText "intro xs xs" "admitted -> admitted")
#guard !(checkText "intro xs xs show parsing by intro xs xs")
#guard !(checkText "intro xs intro xs xs")
#guard !(checkText "intro xs mp Cli.parse (mp Cli.review xs) junk")

-- Reply-dependent extra reads must be safe for both branches. Dead
-- branches require proof from the parser frame, never a sampled path.
private def pick := Stmt.return (.var "cli_index")
private def wrong := Stmt.return (.i32Lit 1)
private def guardByte := Expr.unary .i64SltZero (.stream .argByte [.i32Lit 2,.i64Lit 0])
#guard (projects [] [] (.ite guardByte pick pick)).isSome
#guard (projects [] [] (.ite guardByte wrong pick)).isNone
#guard (projects [] [] (.ite (.var "cli_invalid") wrong pick)).isSome
#guard (projects [] [] (.local "cli_index" .i32 (.i32Lit 1) pick)).isNone
#guard (projects [] [] (.seq (.assign "cli_index" (.i32Lit 1)) pick)).isNone

end Gnosis.Verifier.LinkProof.Tests

namespace Gnosis.Verifier.LinkProof.Tests

private def submit (defs claims terms : String) :=
  let spec := "cli operands 0 or more " ++ defs ++ " " ++ claims ++ " end"
  let proof := "cli " ++ terms ++ " end"
  (check (Cli.Grammar.claims spec) proof [parsing]).toOption.isSome

private def macroDef := "def implies[P,Q] = P -> Q"
private def renamed := "ensures exit : implies[admitted,parsed]"
private def composed := "show exit by intro x let y = mp Cli.review x in mp Cli.parse y"

#guard submit macroDef renamed composed
#guard submit macroDef (renamed ++ " ensures echo : accepted -> accepted")
    ("show echo by intro a a " ++ composed)
#guard !(submit macroDef (renamed ++ " ensures missing : admitted") composed)
#guard !(submit macroDef (renamed ++ " ensures assumption : admitted")
    (composed ++ " show assumption by Cli.review"))
#guard !(submit "def implies[P,Q] = P -> P" renamed "show exit by intro x x")
#guard !(submit "def admitted = bottom" "ensures parsing : admitted -> parsed"
    "show parsing by intro x absurd x")
#guard !(submit "def implies[P,P] = P" renamed composed)
#guard !(submit macroDef renamed ("lemma bad[P,Q] : P -> Q by intro p p " ++ composed))
#guard !(submit macroDef renamed (composed ++ " " ++ composed))

end Gnosis.Verifier.LinkProof.Tests

namespace Gnosis.Verifier.Stream.Symbolic.Tests
open Gnosis.Language

-- A block can be any proved statement. The surrounding code must
-- establish its precondition and use the actual returned value.
private def tick : Summary :=
  .mk (.assign "x" (.i32Lit 9))
    [("x", .lit (.i32 0))] [("x", .lit (.i32 9))] [] []

private def test (s : Stmt) (t : Trace) (k : Int32) :=
  (check (.mk "entry" [] "Test") [] tick s t k 64).toOption.isSome

private def localTick (i : Int32) : Stmt :=
  .local "x" .i32 (.i32Lit i) (.seq tick.code (.return (.var "x")))

#guard test (localTick 0) [.block] 9
#guard !(test (localTick 1) [.block] 9)
#guard !(test (localTick 0) [] 9)
#guard !(test (localTick 0) [.block, .block] 9)
#guard !(test (localTick 0) [.block] 0)

-- The same summary may occur in different slots. Each edge must
-- consume the requested segment exactly and preserve the continuation.
private def edge (out : Int32) (t : Trace) :=
  (change (.mk "entry" [] "Test") {tick with parts := [tick.main]} tick.code
    tick.before [("x", .lit (.i32 out))] t).toOption.isSome

#guard edge 9 [.part 0]
#guard edge 9 [.block]
#guard !(edge 9 [.part 1])
#guard !(edge 9 [.part 0,.part 0])
#guard !(edge 8 [.part 0])
#guard !(edge 9 [.suffix])
#guard Echo.status 0 (Echo.failed (fun i => i == 1) 0 [65,66,67]) == -1
#guard Echo.status (-2) (Echo.failed (fun i => i == 3) 0 [65,66,67]) == -2

private def tested (n : Nat) (flag : Bool) (fees : Charge) :=
  let g := [("x",Term.charge n flag fees)]
  let action := Stmt.ite (.unary .i32LtZero (.var "x")) (.assign "x" (.i32Lit 1))
    (.assign "x" (.i32Lit 0))
  (change (.mk "entry" [] "Test") tick action g
    [("x",.lit (.i32 (if flag then 1 else 0)))] []).toOption.isSome

#guard tested 2 true (.add (.bit 1) (.bit 0))
#guard tested 2 false (.set (.bit 1) 0)
#guard !(tested 2 true (.bit 1))
#guard !(tested 2 false (.add (.bit 0) (.bit 0)))
#guard !(tested 0 true .zero)
#guard Charge.value (fun i => i == 1) (.set (.bit 1) 0) == -1
#guard Charge.value (fun _ => true) (.add (.bit 1) (.bit 0)) == -2

private def shadow : Stmt :=
  .local "x" .i32 (.i32Lit 3)
    (.seq (.local "x" .i32 (.i32Lit 0) tick.code) (.return (.var "x")))

#guard test shadow [.block] 3
#guard !(test shadow [.block] 9)
#guard !(test (.return (.var "unknown")) [] 3)

private def clean (t : Trace) :=
  (Resource.check 64 .empty t).toOption.isSome

#guard clean [Resource.allocate 64 1, .block, Resource.free]
#guard clean [Resource.allocate 64 (-1)]
#guard !(clean [Resource.allocate 64 1, .block])
#guard !(clean [Resource.allocate 64 (-1), .block, Resource.free])
#guard !(clean [Resource.allocate 64 1, Resource.free, .block])
#guard !(clean [Resource.allocate 64 1, Resource.free, Resource.free])
#guard !(clean [Resource.allocate 32 1, .block, Resource.free])
#guard !(clean [Resource.allocate 64 1, .block, .block, Resource.free])
#guard !(clean [.call .putByte [.lit (.i32 1), .lit (.i64 256)] (.lit (.i32 0))])
#guard !(clean [.call .putInt [.lit (.i32 1), .long "value"] (.lit (.i32 0))])

end Gnosis.Verifier.Stream.Symbolic.Tests

namespace Gnosis.Verifier.Stream.OutputTrace.Tests

#guard decimal 0 == [48]
#guard decimal (-105) == [45,49,48,53]
#guard decimal Int64.minValue == "-9223372036854775808".toUTF8.data.toList
#guard decimal Int64.maxValue == "9223372036854775807".toUTF8.data.toList

example : Send [49,50,51] (-1) [49,50] :=
  .progress (part := [49]) (by decide) (.progress (part := [50]) (by decide) .error)

example : Not (Send [49,50,51] 0 [49]) := by
  rw [Send.exact, Outcome]
  simp

example : Not (Send [10] (-1) [10]) := by
  rw [Send.exact, Outcome]
  simp

#guard complete [.offer 1 [49,50] 0, .report 2, .offer 1 [10] 0] ==
  some [.accepted 1 [49,50], .report 2, .accepted 1 [10]]
#guard complete [.offer 1 [49,50] (-1), .offer 1 [10] 0] == none

private def attempted : List Request := [.offer 1 [49,50] (-1), .report 2, .offer 1 [10] 0]

example : Permitted attempted (encode [.accepted 1 [49], .report 2, .accepted 1 [10]]) := by
  apply (agreement ..).mpr
  exact .offer (.progress (part := [49]) (by decide) .error)
    (.report (.offer (.progress (part := [10]) (by decide) .done) .nil))

example : Not (Permitted attempted (encode [.report 2, .accepted 1 [], .accepted 1 [10]])) := by
  rw [agreement]
  intro p
  cases p

example : Not (Permitted attempted (encode [.accepted 1 [49,50], .report 2, .accepted 1 [10]])) := by
  rw [agreement]
  intro p
  cases p with
  | offer h _ =>
    rw [Send.exact, Outcome] at h
    simp at h

example : Not (Permitted [.report 2] (.fork (.fork .leaf .leaf) .leaf)) := by
  rw [decode]
  intro h
  let .intro _ (.intro eq trace) := h
  cases trace
  cases eq

end Gnosis.Verifier.Stream.OutputTrace.Tests

namespace Gnosis.Verifier.Stream.ServiceTrace.Tests

-- A descriptor operation cannot disappear between the three projections.
example : Not (Routed [.mk .close [.i32 3] (.i32 0)]) := by
  intro h
  rcases h _ (.head _) with op | op | op <;> contradiction

end Gnosis.Verifier.Stream.ServiceTrace.Tests
