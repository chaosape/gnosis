import Verifier.ProgramEmbedding
import Verifier.StreamGuarantee

open Gnosis.Verifier.Stream
open Gnosis.Verifier.Stream.Copy

-- Verify the grammar boundaries even when no downstream repo is present.
#guard (parseBinding "bind sample = gnosis_main : i32 -> i32").toOption.isSome
#guard (parseSpecification "bind sample = gnosis_main : i32 -> i32").toOption.isNone
#guard (parseProof "proof sample case empty = []").toOption.isNone
#guard (parseSpecification "spec sample = streamCopy 1 case empty = [stdin []]").toOption.isNone

-- The left premise uses the whole frame here. Its context is a multiset,
-- so the action on the right consumes the empty context.
private def rightAction : Sequent := .mk .after (.tensor (.pack .after) .action)

#guard (Tree.check (.tensorR .after (.collect .after) .action) rightAction).toOption.isSome
#guard (Tree.check (.tensorR .empty .action (.collect .after)) rightAction).toOption.isNone
#guard (Tree.check (.tensorR .after (.collect .after) (.collect .after)) rightAction).toOption.isNone

open Gnosis.Verifier.Reason

-- A missing induction hypothesis cannot be supplied by a label in the spec.
private def tailEq : Formula := .eq (.append (.var 1) (.var 2)) (.var 0)
private def stepEq : Formula :=
  .eq (.append (.append (.var 3) (.var 1)) (.var 2)) (.append (.var 3) (.var 0))
private def stepProof : Evidence := .rewrite (.assoc (.use (.name "ih") .done))

#guard (stepProof.check [("ih",tailEq)] stepEq).toOption.isSome
#guard (stepProof.check [] stepEq).toOption.isNone
#guard (stepProof.check [("ih",stepEq)] stepEq).toOption.isNone
#guard (Evidence.check [("ih",tailEq)] stepEq (.rewrite (.assoc .done))).toOption.isNone

-- Reorder the alternatives, including the guards inside a conjunction.
private def fileCase := Formula.conj Policy.files Policy.hasArgs
private def stdCase := Formula.conj Policy.stdin Policy.noArgs
#guard (Policy.check (.disj (.disj fileCase stdCase) Policy.noMemory)).toOption.isSome
#guard (Policy.check (.disj fileCase stdCase)).toOption.isNone
#guard (Policy.check (.disj Policy.sessions Policy.stdin)).toOption.isNone

-- A different predicate and a different induction invariant.
private def other := "spec demo def eq (a : bytes) (b : bytes) : prop = a = b " ++
  "def same (s : stream) : prop = eq (received s) (received s) " ++
  "forall count calls io requires count < 20 requires allocationFailure 4 calls io " ++
  "ensures result : runs count calls (if failed io then 1 else 0) ensures same : same io end"
private def reflexive : Induction := .mk .refl .refl .refl .refl .refl
#guard (do
  let s <- parseSpecification other
  let f <- predicateAt s.definitions "same"
  let _ <- reflexive.check f
  return ()).toOption.isSome
#guard (reflexive.check tailEq).toOption.isNone
#guard (parseSpecification (other.replace "eq (received s)" "eq (failed s)")).toOption.isNone
#guard (parseSpecification (other.replace "a = b" "eq a b")).toOption.isNone

-- A closed R query over the SL machine, including a negative trace.
open Gnosis.Verifier Gnosis.Language.ProgramMachine

example (a : Gnosis.Libraries.Object.Data) :
    ApiEmbedding.Proved (ProgramEmbedding.run 0 a [] a) :=
  (ProgramEmbedding.run_iff ..).mpr (.stop a)

example : Not (ApiEmbedding.Proved
    (ProgramEmbedding.run 0 .leaf [] (.fork .leaf .leaf))) := by
  intro d
  cases (ProgramEmbedding.run_iff ..).mp d

-- The same cases through the full quoted SL judgment.
example (a : Gnosis.Libraries.Object.Data) : ProgramEmbedding.quotedRun 0 a [] a :=
  (ProgramEmbedding.quotedRun_iff ..).mpr (.stop a)

example : Not (ProgramEmbedding.quotedRun 0 .leaf [] (.fork .leaf .leaf)) := by
  intro d
  cases (ProgramEmbedding.quotedRun_iff ..).mp d

example (g h : Linear.Context) (a : Linear.Atom) (act : Linear.Atom)
    (closed : Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.CutFree .empty [] act) :
    rightAction.holds g (a :: h) act := by
  apply (rightAction.holds_iff ..).mpr
  have d := Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Derives.tensorR
    (Delta := []) (Linear.collect (a :: h)) closed
  rw [List.append_nil] at d
  exact d

-- Three independent contracts in one file. Two apply to the Linux entry,
-- and the third uses a function with a different buffer size. Resolution
-- must use names even when the three files have different orders.
namespace MultipleBindings
open Gnosis.Language

private def source := Source.formatProgram
  { entry := "gnosis_main"
    functions := [Function.mk "small" [("count", .i32)] .i32 (mainBody 4),
                  Function.mk "gnosis_main" [("count", .i32)] .i32 (mainBody 8)] }

private def contractBlock (name : String) (capacity limit : Nat) (extra : String := "") :=
  s!"spec {name} def cap : nat = {capacity} " ++
  s!"forall count calls io requires count < {limit} " ++
  "requires allocationFailure cap calls io " ++
  "or (count = 0 and bufferedInputs cap 0 1 calls io) " ++
  "or (0 < count and bufferedInputs cap 1 count calls io) " ++
  "ensures status : runs count calls (if failed io then 1 else 0) " ++ extra ++ " end\n"

private def specs :=
  contractBlock "other" 4 10 ++ contractBlock "normal" 8 20 ++
  contractBlock "bounded" 8 1
    ("ensures buffers : memorySteps calls (received io) (accepted io) " ++
     "(fun G H action => { G ; [] |- action ** pack G } and { H ; [] |- action ** pack H })")

private def mapping := "bind normal = gnosis_main : i32 -> i32\n" ++
  "bind bounded = gnosis_main : i32 -> i32\n" ++
  "bind other = small : i32 -> i32\n"

private def buffers :=
  "show buffers by apply memorySteps split " ++
  "tensorR [] (action) (collect G) tensorR [] (action) (collect H) end"

private def proofs :=
  "proof bounded show status by bufferedCopy " ++ buffers ++ " end\n" ++
  "proof other show status by bufferedCopy end\n" ++
  "proof normal show status by bufferedCopy end\n"

private def accepts (impl spec bind proof : String) : Bool :=
  (Gnosis.Verifier.Stream.Copy.verify impl spec bind proof).toOption.isSome

#guard accepts source specs mapping proofs
#guard !accepts source specs (mapping ++ mapping) proofs
#guard !accepts source (specs ++ specs) mapping proofs
#guard !accepts source specs mapping (proofs ++ proofs)
#guard !accepts source specs mapping (proofs.replace "proof other" "proof normal")
#guard !accepts source (specs.replace "spec other" "spec bounded") mapping proofs
#guard !accepts source specs (mapping.replace "bounded =" "normal =") proofs
#guard !accepts source specs (mapping.replace "bounded = gnosis_main" "bounded = small") proofs
#guard !accepts source specs (mapping.replace "bounded = gnosis_main" "bounded = unknown") proofs
#guard !accepts source specs (mapping.replace "other = small" "other = gnosis_main") proofs
#guard !accepts source specs (mapping.replace "small : i32" "small : i64") proofs
#guard !accepts source specs mapping (proofs.replace buffers "")
#guard !accepts source specs mapping (proofs.replace "collect H" "collect G")
#guard !accepts source specs mapping
  ((proofs.replace "proof bounded" "proof swapped").replace "proof normal" "proof bounded"
    |>.replace "proof swapped" "proof normal")
#guard !accepts source specs mapping (proofs.replace "other show status by bufferedCopy" "other show status by refl")
#guard !accepts source specs mapping (proofs.replace "proof other show status by bufferedCopy end" "")
#guard !accepts source "" "" ""
#guard !accepts source (specs.replace (contractBlock "other" 4 10) "") mapping proofs
#guard !accepts source (specs.replace (contractBlock "other" 4 10) "")
  (mapping.replace "bind other = small : i32 -> i32" "")
  (proofs.replace "proof other show status by bufferedCopy end" "")
#guard (parseBindings (mapping ++ "trailing")).toOption.isNone

-- ML declarations are separate from the binding order. Select the
-- Linux entry even when a different declaration appears first.
#guard (do
  let p <- Source.parseProgram "fun small (n : i32) : i32 = n fun gnosis_main (n : i32) : i32 = 0"
  checkProgram p
  return (p.entry, p.functions.map Function.name)).toOption ==
    some ("gnosis_main", ["small", "gnosis_main"])

end MultipleBindings

namespace Imports

private def fromStream := "namespace Base.Flags import Gnosis.Stream " ++
  "def bad (s : stream) : prop = failed s"
private def client := "namespace Client import Results import Gnosis.Stream " ++
  "spec test forall count calls io requires count < 1 " ++
  "requires allocationFailure 4 calls io ensures outcome : Results.ok io end"
private def dependent := "namespace Results import Base.Flags " ++
  "def ok (s : stream) : prop = not Base.Flags.bad s"
private def cycle := "namespace Base.Flags import Results def bad (s : stream) : prop = ok s"
private def collision := "namespace Other import Gnosis.Stream def ok (s : stream) : prop = failed s"
private def imports := [dependent, fromStream]

#guard (parseSpecifications client imports).toOption.isSome
#guard (parseSpecifications client imports.reverse).toOption.isSome
#guard (parseSpecifications client [dependent]).toOption.isNone
#guard (parseSpecifications client [dependent, cycle]).toOption.isNone
#guard (parseSpecifications client (fromStream :: imports)).toOption.isNone
#guard (parseSpecifications client (collision :: imports)).toOption.isNone
#guard (parseSpecifications (client.replace "Results.ok" "Base.Flags.bad") imports).toOption.isNone
#guard (parseSpecifications (client.replace "import Gnosis.Stream" "") imports).toOption.isNone
#guard (parseSpecifications client [dependent, fromStream ++ " proof extra end"]).toOption.isNone
#guard (parseSpecifications client [dependent, fromStream.replace "Base.Flags" "Gnosis.Stream"]).toOption.isNone
private def both := client.replace "import Results" "import Results import Other"
#guard (parseSpecifications both (collision :: imports)).toOption.isSome
#guard (parseSpecifications (both.replace "Results.ok" "ok") (collision :: imports)).toOption.isNone
#guard (parseBindings "import A bind A.s = B.f : i32 -> i32").toOption.isNone
#guard (parseProofs "import A proof B.s end").toOption.isNone
#guard (parseProofs "namespace A proof s show openFile by apply Gnosis.Stream.descriptors end").toOption.isNone
#guard (parseBindings "import A import B bind A.s = B.f : i32 -> i32").toOption.isSome
#guard (Gnosis.Language.Source.parseProgram
  "namespace Example fun f (x : i32) : i32 = streamClose x").toOption.isNone
end Imports

namespace ControlSafety
open Gnosis.Language

-- A rejected trace cannot gain authorization by changing the SL derivation.
example : Not (Descriptors [allocate 8 1, openFile 1 3, receive 8 4 0, closeFile 3 0, release]) := by
  rw [descriptors_iff]
  intro eq
  cases eq

example : Not (Descriptors [allocate 8 1, openFile 1 3, release]) := by
  rw [descriptors_iff]
  intro eq
  cases eq

example : Not (Descriptors [allocate 8 1, closeFile 0 0, release]) := by
  rw [descriptors_iff]
  intro eq
  cases eq

example : Descriptors [allocate 8 1, openFile 1 3, receive 8 3 0, closeFile 3 (-1), report 1, release] :=
  (descriptors_iff _).mpr rfl

example : Not (Flow.Quoted (.seq (.atom 1) (.atom 2)) (.pair (.atom 2) (.atom 1))) := by
  rw [Flow.quoted_iff]
  intro bad
  exact absurd (show (2 : Nat) = 1 from bad.1) (by decide)

example : Not (Flow.Quoted (.loop (.atom 1)) (.pair (.atom 1) (.atom 1))) := by
  rw [Flow.quoted_iff]
  intro bad
  cases bad.2

-- The logical trace retains the decision to continue or finish.
example : Flow.Quoted (.loop (.atom 1)) (.pair (.atom 1) .stop) :=
  (Flow.quoted_iff ..).mpr (.intro rfl trivial)

example (a b c : Stmt) : SameControl (.seq (.seq a b) c) (.seq a (.seq b c)) := by
  unfold SameControl
  simp only [script, Flow.associate]
  generalize Flow.associate (script a) = x
  induction x <;> simp_all [Flow.append]

end ControlSafety

namespace SessionProofs
open Protocol

-- A short write followed by zero leaves exactly the unsent suffix.
-- The caller must report the failure and still release its buffer.
private def partialResult : Result :=
  {received := [65,66], accepted := [65], pending := [66], failed := true, stopped := true}

private def shortCalls : Calls :=
  [allocate 2 1, receive 2 0 2, send 0 2 1, send 1 1 0, report 0, release]

private theorem partialSession : Admitted 2 0 shortCalls partialResult := by
  have rest : Drains 1 [66] [send 1 1 0, report 0, release] [release] [] [66] :=
    (Base.stop (by decide) (by decide)).proves
  have write : Drains 0 [65,66] [send 0 2 1, send 1 1 0, report 0, release] [release] [65] [66] :=
    (Next.step (bs := [65,66]) (k := 1) (out := []) (by decide) (by decide)).proves rest
  have input : Single 2 0 [receive 2 0 2, send 0 2 1, send 1 1 0, report 0, release]
      [release] partialResult :=
    Next.stdin.proves ((Next.abort (bs := [65,66]) (pending := [66])
      (by decide) (by decide) (by decide)).proves write)
  exact (Next.initial rfl).proves ((Next.stop (r := partialResult) rfl).proves input)

example : Descriptors shortCalls := partialSession.descriptors
example : Safe 2 .empty shortCalls := partialSession.safe
example : Session 2 0 shortCalls partialResult := partialSession.claim

example : Admitted 8 3 [allocate 8 (-1), report 0] {failed := true} :=
  (Next.noMemory 8 3).proves (Base.done 0 []).proves

-- A completed input can still fail at close.
example : Single 8 1 [openFile 1 3, receive 8 3 0, closeFile 3 (-1), report 1] []
    {failed := true} :=
  (Next.closeError (i := 1) (fd := 3) (r := {}) (by decide) (by decide)).proves
    (Base.eof 8 1 3 _).proves

example (t : Logic.Reasoning.BinderTrial.Bits) : Not (Protocol.Allowed 5 t) := noInvariant _

-- Joining after a stopped transfer would lose its pending byte.
example (tail : Calls) (b : Result) (a : Node) :
    Not (Join a (.input 2 1 shortCalls tail partialResult) (.inputs 2 2 1 tail [] b)) := by
  intro h
  cases h with
  | next running => cases running

example : Not (Admitted 8 0 [allocate 8 (-1)] {failed := true}) := by
  intro h
  have bad : Session 8 0 [allocate 8 (-1)] {failed := true} := h.claim
  cases bad

-- A zero reply cannot turn a nonempty request into a drained one.
example (out : Gnosis.Verifier.Stream.Copy.Data) :
    Not (Drains 0 [65] [send 0 1 0, report 0] [] out []) := by
  intro h
  have bad : Drain 0 [65] [send 0 1 0, report 0] [] out [] := h.claim
  generalize hx : [send 0 1 0, report 0] = xs at bad
  cases bad with
  | @step _ k _ _ _ _ _ pos le _ =>
    simp only [List.length_cons, List.length_nil] at le
    have one : k = 1 := by omega
    subst k
    cases hx

example (r : Result) : Not (Admitted 8 1
    [allocate 8 1, openFile 1 3, receive 8 3 0, closeFile 4 0, release] r) := by
  intro h
  cases (descriptors_iff _).mp h.descriptors

-- The stage guard excludes other valid judgments. A raw leaf is
-- not an encoding of any of the five kinds of node.
example : Not (Supported (query .session (Logic.Reasoning.Higher.Horn.encode origin.code))) := by
  intro h
  let .intro a (.intro eq (.intro kind _)) := (ground_iff ..).mp h
  rw [<- code_injective eq] at kind
  contradiction

example (l : Layer) :
    Not (Supported (query l (Logic.Reasoning.Higher.Horn.encode .tip))) := by
  intro h
  let .intro a (.intro eq _) := (ground_iff ..).mp h
  cases a <;> cases eq

-- The same short write and zero retry must have a joint proof for
-- the selected program, with an error result and no leftover calls.
private def request : Joint.Request := .mk "gnosis_main" 0 shortCalls 1 []

private def complete := Joint.Combined Authorized (Gnosis.Verifier.Stream.Copy.program 2)
  2 0 shortCalls partialResult

example : complete request := by
  have path : EntryPath (Gnosis.Verifier.Stream.Copy.program 2) 0 shortCalls 1 :=
    partialSession.entryPath (body := mainBody 2) rfl rfl (by decide) (by decide)
  exact (Joint.introduce partialSession path partialSession.descriptors).combine (by decide)

private theorem correctRequest {call} (h : complete call) : request = call :=
  h.entry.project.2.1

example : Not (complete {request with entry := "other"}) := by
  intro h
  exact absurd (congrArg Joint.Request.entry (correctRequest h))
    (show Not ("gnosis_main" = "other") by decide)

-- Counts remain distinct even when the interpreter's i32 values coincide.
example : Not (complete {request with count := 4294967296}) := by
  intro h
  cases congrArg Joint.Request.count (correctRequest h)

example : Not (complete {request with calls := []}) := by
  intro h
  cases congrArg Joint.Request.calls (correctRequest h)

example : Not (complete {request with status := 0}) := by
  intro h
  cases congrArg Joint.Request.status (correctRequest h)

example : Not (complete {request with rest := [release]}) := by
  intro h
  cases congrArg Joint.Request.rest (correctRequest h)

-- An equal byte count does not permit a different sequence.
example : Not (Logic.Reasoning.Higher.Derives .free []
    (Joint.accounting {received := [65,66], accepted := [66,65]})) := by
  intro h
  cases (Joint.accounting_iff.mp h).balance

-- Stale data is inside the allocation, but outside the latest read.
example (w : Window) : Not (Gnosis.Verifier.Stream.Copy.Allowed 8 (.live 2 1)
    (send 1 2 1) w) := by
  intro h
  generalize hx : send 1 2 1 = op at h
  cases h <;> cases hx

end SessionProofs

namespace Disconnected
open Gnosis.Libraries
open Logic.Reasoning.Higher

-- Each step is individually possible, but the second one starts
-- from false instead of true. No choice of table can bridge this gap.
private def leaf (_ : Unit) (a b : Bool) := a = false /\ b = true
private def twice : Control.Script Unit := .seq (.atom ()) (.atom ())
private def state (b : Bool) : Object.Data := if b then .leaf else .fork .leaf .leaf

example : Not (exists t, Execution.Evidence.Valid leaf (Flow.PathWitness.number twice) state t /\
    Derives .free [] (Flow.PathWitness.goal t (twice.code (Flow.PathWitness.number twice))
      (state false) (state true))) := by
  have inj : Function.Injective state := by intro a b; cases a <;> cases b <;> simp [state]
  rw [Flow.PathWitness.exact leaf inj (Flow.PathWitness.separates twice)]
  intro h
  let .intro m (.intro a b) := Flow.seq.mp h
  have bad := (Flow.atom.mp a).2.symm.trans (Flow.atom.mp b).1
  contradiction

end Disconnected
