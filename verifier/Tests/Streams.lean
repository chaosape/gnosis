import Verifier.ProgramEmbedding
import Verifier.StreamReplacement
import Verifier.WriterReuse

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

private def matchesReview (spec bind : String) (edit : String -> String := id) : Bool :=
  (do
    let original <- Interface.resolve specs mapping
    let candidate <- Interface.resolve spec bind
    candidate.compareReview (edit original.render) >>= fun _ => pure () :
    Except String Unit).toOption.isSome

#guard matchesReview specs mapping
#guard !matchesReview specs (mapping.replace "bounded = gnosis_main" "bounded = small")
#guard !matchesReview (specs.replace "count < 20" "count < 19") mapping
#guard !matchesReview specs (mapping ++ " ")
#guard !matchesReview specs mapping (fun s => s.replace "process status" "new meaning")
#guard !matchesReview specs mapping (fun _ => "{}")
#guard (do
  let i <- Interface.resolve specs mapping
  let v <- i.verify source proofs
  return i.exports.length == 3 && v.toInterface.render == i.render :
  Except String Bool).toOption == some true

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

-- Change the typed implementation, preserving the contract and binding.
-- The copied first pass and the remaining loop are checked separately.
private def change (fromStmt toStmt : Stmt) (s : Stmt) : Stmt :=
  if s = fromStmt then toStmt else
  match s with
  | .bind x e t => .bind x e (change fromStmt toStmt t)
  | .local x ty e t => .local x ty e (change fromStmt toStmt t)
  | .effect e t => .effect e (change fromStmt toStmt t)
  | .ite c t u => .ite c (change fromStmt toStmt t) (change fromStmt toStmt u)
  | .whileDo c t u => .whileDo c (change fromStmt toStmt t) u
  | .seq t u => .seq (change fromStmt toStmt t) (change fromStmt toStmt u)
  | t => t

private def separate (body : Stmt) (guard : Expr := writeCond) :=
  change (loop writeCond writeBody)
    (.ite guard (.seq body (loop writeCond writeBody)) (.discard .unit)) (mainBody 8)

private def checkVariant (body : Stmt) (rule : String := "bufferedCopy peel") : Bool :=
  let impl := Source.formatProgram
    { entry := "gnosis_main", functions := [Function.mk "gnosis_main" [("count", .i32)] .i32 body] }
  accepts impl (contractBlock "normal" 8 20) "bind normal = gnosis_main : i32 -> i32"
    ("proof normal show status by apply " ++ rule ++ " end")

#guard checkVariant (separate writeBody)
#guard !checkVariant (separate writeBody) "bufferedCopy"
#guard !checkVariant (separate writeBody (.unary .i64SgtZero (.var "n")))
#guard !checkVariant (separate (.discard .unit))
#guard !checkVariant (change finish (.discard .unit) (separate writeBody))
#guard !checkVariant (change (.assign "offset" (.binary .i64Add (.var "offset") (.var "k")))
    (.assign "offset" (.binary .i64Add (.var "offset") (.i64Lit 1))) (separate writeBody))
private def stale := match writeBody with
  | .bind x _ rest => Stmt.bind x (.stream .write
      [.i32Lit 1, .var "buffer", .var "offset", .var "capacity"]) rest
  | t => t
#guard !checkVariant (change writeBody stale (separate writeBody))

-- Both algorithms implement the same read, write, cleanup and status protocol.
private def nextPending := Stmt.assign "pending" (.binary .i64Sub (.var "pending") (.var "k"))
private def moveOffset := Stmt.assign "offset" (.binary .i64Add (.var "offset") (.var "k"))
private def recompute := change nextPending
  (.assign "pending" (.binary .i64Sub (.var "n") (.var "offset"))) writeBody
private def recert := "writeLoop invariant n = offset + pending " ++
  "submit offset = offset length = pending " ++
  "case positive => offset := offset + k pending := n - offset case blocked => pending := 0 end"

private def countdown := match writeBody with
  | .bind x _ rest => Stmt.bind x (.stream .write
      [.i32Lit 1, .var "buffer", .binary .i64Sub (.var "n") (.var "pending"), .var "pending"])
        (change (.seq moveOffset nextPending) nextPending rest)
  | t => t
private def single := "writeLoop invariant n = sent + pending " ++
  "submit offset = n - pending length = pending " ++
  "case positive => pending := pending - k case blocked => pending := 0 end"

#guard checkVariant (mainWith recompute 8) recert
#guard checkVariant (change writeBody recompute (separate writeBody))
  (recert.replace "writeLoop" "writeLoop peel")
#guard !checkVariant (separate recompute) (recert.replace "writeLoop" "writeLoop peel")
#guard !checkVariant (mainWith recompute 8) (recert.replace "offset + pending" "offset + 9223372036854775808")
#guard checkVariant (mainWith countdown 8) single
#guard checkVariant (mainWith countdown 8) (single.replace "sent + pending" "pending + (sent - 0)")
#guard !checkVariant (mainWith countdown 8) recert
#guard !checkVariant (mainWith recompute 8) "bufferedCopy"
#guard !checkVariant (mainWith countdown 8) "bufferedCopy"
#guard !checkVariant (mainWith countdown 8) (single.replace "sent +" "offset +")
#guard !checkVariant (mainWith countdown 8) (single.replace "sent +" "k +")
#guard !checkVariant (mainWith countdown 8) (single.replace "n - pending" "sent")
#guard !checkVariant (mainWith countdown 8) (single.replace "n - pending" "k")
#guard !checkVariant (mainWith countdown 8) (single.replace "n - pending" "unknown")
#guard !checkVariant (mainWith countdown 8) (single.replace "case blocked => pending := 0" "")
#guard !checkVariant (mainWith countdown 8) (single.replace "blocked" "positive")
#guard !checkVariant (mainWith countdown 8) (single.replace "0 end" "0 case blocked => pending := 0 end")
#guard !checkVariant (change finish (.discard .unit) (mainWith countdown 8)) single
#guard !checkVariant (change (loop writeCond countdown)
  (loop (.unary .i64SgtZero (.var "n")) countdown) (mainWith countdown 8)) single

-- Even matching code and evidence must satisfy all the symbolic equations.
#guard !checkVariant (change nextPending (.assign "pending" (.var "n")) (mainWith countdown 8))
  (single.replace "pending - k" "n")
#guard !checkVariant (change (.assign "pending" (.i64Lit 0)) (.assign "pending" (.var "k"))
  (mainWith countdown 8)) (single.replace ":= 0" ":= k")
#guard !checkVariant (change moveOffset (.assign "offset" (.var "k")) (mainWith recompute 8))
  (recert.replace "offset + k" "k")
private def badSend (pos size : Expr) := match countdown with
  | .bind x _ rest => Stmt.bind x (.stream .write [.i32Lit 1, .var "buffer", pos, size]) rest
  | t => t
#guard !checkVariant (mainWith (badSend (.var "offset") (.var "pending")) 8)
  (single.replace "n - pending" "offset")
#guard !checkVariant (mainWith (badSend (.binary .i64Sub (.var "n") (.var "pending")) (.var "n")) 8)
  (single.replace "length = pending" "length = n")

private def replacementSource := Source.formatProgram
  { entry := "gnosis_main"
    functions := [Function.mk "small" [("count", .i32)] .i32 (mainWith recompute 4),
                  Function.mk "gnosis_main" [("count", .i32)] .i32 (mainWith countdown 8)] }

private def replacementProof :=
  (proofs.replace "other show status by bufferedCopy" ("other show status by apply " ++ recert)).replace
    "by bufferedCopy" ("by apply " ++ single)

#guard (do
  let i <- Interface.resolve specs mapping
  let old <- i.verify source proofs
  let fresh <- i.verify replacementSource replacementProof
  discard (fresh.toInterface.compareReview old.toInterface.render)
  return () : Except String Unit).toOption.isSome

#guard !accepts replacementSource specs mapping proofs
#guard !accepts source specs mapping replacementProof

-- Use the ML parser to check two independent provider functions.
private def writerSource := "namespace Lib import Gnosis.Stream
fun sendBytes (buffer : i64) (n : i64) : i32 =
  let
    val status = ref 0
    val offset : i64 ref = ref 0
    val pending = ref n
  in
    while !pending > 0 do
      let val k = streamWrite 1 buffer (n - !pending) (!pending)
      in
        if k > 0 then pending := !pending - k
        else (reportError 0; status := 1; pending := 0)
      end;
    !status
  end"

private def writerTwo :=
  (writerSource.replace "n - !pending" "!offset").replace "pending := !pending - k"
    "(offset := !offset + k; pending := n - !offset)"

private def checkWriter (s evidence : String) :=
  (Writer.Standalone.check "Lib.sendBytes" s
    ("namespace Lib import Gnosis.Stream proof sendBytes show execution by apply Gnosis.Stream." ++
      evidence ++ " end")).toOption.isSome

#guard checkWriter writerSource single
#guard checkWriter writerTwo recert
#guard !checkWriter writerSource recert
#guard !checkWriter writerTwo single
#guard !checkWriter (writerSource.replace "namespace Lib" "namespace Misc") single
#guard !checkWriter (writerSource.replace "sendBytes" "wrong") single
#guard !checkWriter (writerSource.replace "buffer : i64" "buffer : i32") single
#guard !checkWriter (writerSource.replace "(n : i64)" "(n : i64) (m : i64)") single
#guard !checkWriter (writerSource ++ " fun other (n : i32) : i32 = n") single
#guard !checkWriter (writerSource.replace "reportError 0;" "") single
#guard !checkWriter (writerSource.replace "reportError 0;" "reportError 0; reportError 0;") single
#guard !checkWriter (writerSource.replace "status := 1" "status := 0") single
#guard !checkWriter (writerSource.replace "!status" "(bufferFree buffer; !status)") single
#guard !checkWriter (writerSource.replace "streamWrite 1" "streamWrite 2") single
#guard !checkWriter (writerSource.replace "end;" "end; bufferFree buffer;") single
#guard !checkWriter writerSource (single.replace "pending - k" "pending + k")

-- The replacement path gets the previously proved interface and a
-- standalone writer. There is no new whole-program proof argument.
private def swap (provider evidence replacement : String) : Bool :=
  (do
    let original <- verify source specs mapping proofs
    let w <- Writer.Standalone.check "Lib.sendBytes" provider
      ("namespace Lib import Gnosis.Stream proof sendBytes show execution by apply Gnosis.Stream." ++
        evidence ++ " end")
    discard <| Writer.relink original.toInterface (Writer.client original)
      w.cert.block (Writer.certified w.valid) replacement
    return () : Except String Unit).toOption.isSome

private def withWriter (block : Stmt) (cap : Nat := 8) :=
  Source.formatProgram
  { entry := "gnosis_main"
    functions := [Function.mk "small" [("count", .i32)] .i32 (mainWith block 4),
                  Function.mk "gnosis_main" [("count", .i32)] .i32 (mainWith block cap)] }

#guard swap writerSource single (withWriter countdown)
#guard swap writerTwo recert (withWriter recompute)
#guard !swap writerTwo recert (withWriter countdown)
#guard !swap writerSource single replacementSource
#guard !swap writerSource single (withWriter countdown 4)
#guard !swap writerSource single (Source.formatProgram
  { entry := "gnosis_main"
    functions := [Function.mk "small" [("count", .i32)] .i32 (mainWith countdown 4),
                  Function.mk "gnosis_main" [("count", .i32)] .i32
                    (change finish (.discard .unit) (mainWith countdown 8))] })
#guard !swap writerSource single (withWriter
  (.seq countdown (.discard (.stream .freeBuffer [.var "buffer"]))))
#guard !swap writerSource single ((withWriter countdown).replace "small" "extra")
#guard !swap writerSource single ((withWriter countdown).replace "gnosis_main" "missing")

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

-- Descriptor zero may be acquired by an API and must then be closed.
-- Reading from borrowed stdin does not create the obligation.
example : Flow.Run Descriptor.Tick ResourcePlan.Machine.script
    (.live .start [allocate 8 1, openFile 1 0, receive 8 0 0, closeFile 0 (-1), report 1, release])
    .complete := by
  rw [Descriptor.exact, descriptors_iff]
  rfl

example : Not (Flow.Run Descriptor.Tick ResourcePlan.Machine.script
    (.live .start [allocate 8 1, openFile 1 0, receive 8 0 0, release]) .complete) := by
  rw [Descriptor.exact, descriptors_iff]
  intro h
  cases h

example : Not (Flow.Run Descriptor.Tick ResourcePlan.Machine.script
    (.live .start [allocate 8 1, receive 8 0 0, closeFile 0 0, release]) .complete) := by
  rw [Descriptor.exact, descriptors_iff]
  intro h
  cases h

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

private theorem completePartial : complete request := by
  have path : EntryPath (Gnosis.Verifier.Stream.Copy.program 2) 0 shortCalls 1 :=
    partialSession.entryPath (body := mainBody 2) rfl rfl (by decide) (by decide)
  exact (Joint.introduce partialSession path partialSession.descriptors).combine (by decide)

private def uniform := UniformCopy.Checked Authorized (Gnosis.Verifier.Stream.Copy.program 2)
  2 0 shortCalls partialResult

example : uniform request := UniformCopy.combined_iff.mpr completePartial

example : Not (uniform {request with status := 0}) := by
  intro h
  cases congrArg Joint.Request.status (UniformCopy.project h).2.1

-- Even allowing every extra relation cannot manufacture a missing report.
example : Not (LocalEvidence.Supported (withFacts (fun _ _ => True))
    (query .session (Logic.Reasoning.Higher.Horn.encode
      (Node.session 8 0 [allocate 8 (-1)] {failed := true}).code))) := by
  intro h
  have bad : Admitted 8 0 [allocate 8 (-1)] {failed := true} :=
    (conservative (extra := fun _ _ => True)).mp h
  cases (show Session 8 0 [allocate 8 (-1)] {failed := true} from bad.claim)

-- The start window and call suffix come from the same node.
example : Not (ResourcePlan.Pre 2
    (.drain 1 [66] [send 1 1 0, report 0, release] [release] [] [66])
    (.live (.live 2 0) [send 1 1 0, report 0, release] [] [] [])) := by
  intro h
  let .intro _ (.intro _ (.intro _ (.intro _ (.intro eq _)))) := h
  cases eq

example : Not (ResourcePlan.Pre 2
    (.drain 1 [66] [send 1 1 0, report 0, release] [release] [] [66])
    (.live (.live 2 1) [send 1 1 0, release] [] [] [])) := by
  intro h
  let .intro _ (.intro _ (.intro _ (.intro _ (.intro eq _)))) := h
  cases eq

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

-- A successful first read hands off to a shorter read. Both writes
-- start at offset zero. The suffix after EOF is still the caller's.
private def retry := [receive 2 0 1, send 0 1 1, receive 2 0 0, release]

example : EntryPath (Gnosis.Verifier.Stream.Copy.program 2) 0
    (allocate 2 1 :: receive 2 0 2 :: send 0 2 2 :: retry) 0 := by
  have last : Reading 2 0 0 retry [release] (copied [3]) := by
    have one : Drains 0 [3] [send 0 1 1, receive 2 0 0, release] [receive 2 0 0, release] [3] [] :=
      (Next.step (bs := [3]) (k := 1) (out := []) (by decide) (by decide)).proves
        (Base.done 1 _).proves
    exact (Join.more (bs := [3]) (r := {}) (by decide) (by decide)).proves one
      (Base.eof 2 0 0 _).proves
  have first : Drains 0 [1,2] (send 0 2 2 :: retry) retry [1,2] [] :=
    (Next.step (bs := [1,2]) (k := 2) (out := []) (by decide) (by decide)).proves
      (Base.done 2 _).proves
  have reads := (Join.more (bs := [1,2]) (cap := 2) (by decide) (by decide)).proves first last
  have inputs := (Join.next (n := 0) (a := copied [1,2,3]) rfl).proves
    (Next.stdin.proves reads) (Base.doneInputs 2 1 [release]).proves
  have session : Admitted 2 0 (allocate 2 1 :: receive 2 0 2 :: send 0 2 2 :: retry)
      (copied [1,2,3]) := (Next.initial rfl).proves inputs
  exact session.entryPath (body := mainBody 2) rfl rfl (by decide) (by decide)

example (w : WriteInduction.Params) : Not (Control.beginAt Strategy.standard 2 w
    (.reads 2 0 0 retry [release] (copied [3])) (.continued (w.frame.reading 0 true), [])) := by
  intro h
  cases Prod.mk.inj h.2.2.2 |>.2

example (u : Resource.Cursor) (v : Descriptor.Cursor) :
    Not ((ResourcePlan.sum (ResourcePlan.machine 2 Authorized) Descriptor.machine).step ()
      (.inl u) (.inr v)) := fun h => h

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

private def rows : LocalEvidence.Facts :=
  fun _ => Flow.Uniform.Row leaf (Flow.PathWitness.number twice) state

example : Not (LocalEvidence.Supported rows (Flow.Uniform.goal 11
    (twice.code (Flow.PathWitness.number twice)) (state false) (state true))) := by
  have inj : Function.Injective state := by intro a b; cases a <;> cases b <;> simp [state]
  rw [Flow.Uniform.exact (step := leaf) inj (Flow.PathWitness.separates twice) (fun _ => Iff.rfl)]
  intro h
  let .intro m (.intro a b) := Flow.seq.mp h
  have bad := (Flow.atom.mp a).2.symm.trans (Flow.atom.mp b).1
  contradiction

-- A direct row justifies one loop iteration. The bounded expansion
-- of the instruction block cannot itself appeal to the loop.
example : LocalEvidence.Supported rows (Flow.Uniform.goal 11
    ((Control.Script.loop (.atom ())).code (Flow.PathWitness.number twice))
    (state false) (state true)) :=
  Flow.Uniform.introduce (step := leaf) (state := state) (label := Flow.PathWitness.number twice)
    (s := .loop (.atom ())) (x := false) (y := true) (fun _ h => h)
    (Flow.more (Flow.atom.mpr (.intro rfl rfl)) Flow.done)

example : Not (Flow.Uniform.Straight (.loop twice)) := fun h => h

-- Rank zero cannot assert an arbitrary exit. A valid one-pass
-- invariant describes exactly the two endpoints of the permitted row.
example : Not (Flow.Obligations.valid leaf (fun _ _ _ _ _ => True) (.loop (.atom ()))) := by
  intro h
  rcases h.2 0 false true trivial with eq | more
  . cases eq
  let .intro m (.intro _ (.intro lt _)) := more
  exact Nat.not_lt_zero m lt

private def once : Flow.Obligations.Invariants Unit Bool :=
  fun _ _ n a b => (n = 0 /\ a = b) \/ (n = 1 /\ a = false /\ b = true)

example : Flow.Obligations.valid leaf once (.loop (.atom ())) := by
  refine .intro trivial ?_
  intro n x y h
  rcases h with eq | step
  . exact .inl eq.2
  . exact .inr (.intro 0 (.intro y (.intro (by rw [step.1]; decide)
      (.intro step.2 (.inl (.intro rfl rfl))))))

-- Identical loops at different positions can carry different
-- annotations. Their table order is irrelevant. No duplicate or
-- missing entry, extra label, or path to a mere instruction is legal.
private def repeated : Control.Script Unit :=
  .seq (.loop (.atom ())) (.loop (.loop (.atom ())))

private def indexed : Flow.Obligations.Table Nat :=
  [([.right, .body], 3), ([.left], 1), ([.right], 2)]

#guard Flow.Obligations.check repeated indexed
#guard Flow.Obligations.check repeated indexed.reverse
#guard !Flow.Obligations.check repeated indexed.tail
#guard !Flow.Obligations.check repeated (([.left], 4) :: indexed)
#guard !Flow.Obligations.check repeated (([.left, .body], 3) :: indexed.tail)
#guard !Flow.Obligations.check repeated (([.right], 3) :: indexed.tail)
#guard Flow.Obligations.check twice ([] : Flow.Obligations.Table Nat)
#guard (Flow.Obligations.sites (script (mainBody 8))).length == 3

end Disconnected

namespace StreamBoundaries
open Gnosis.Verifier.Stream.Copy.Environment

private def first : List Event :=
  [.mk (allocate 8 1) .skip,
   .mk (receive 8 0 3) (.read [65,0,66]),
   .mk (send 0 3 1) (.write [65])]

private theorem partialWrite : Run 8 (.start 0) first (.writing .stdin 1 0 [66]) :=
  .cons .stdin (.cons (.chunk (b := 65) (bs := [0,66]) (by decide))
    (.cons (.sent (k := 1) (by decide) (by decide)) .nil))

example : first.flatMap output ++ (first.flatMap lost ++ live (.writing .stdin 1 0 [66])) =
    first.flatMap input := partialWrite.balance

example : Safe 8 .empty (calls first) := partialWrite.safe

example : exists h, Path 8 Authorized (calls first) [] [] [] [] h [65,0,66] [65] /\
    Storage 8 h [65,0,66] [65] (.writing .stdin 1 0 [66]) :=
  partialWrite.memory authorize (by decide)

example : Run 8 (.start 0) (first ++ [.mk (send 1 2 0) (.stop [0,66]),
    .mk (report 0) .fault, .mk release .skip]) .done :=
  partialWrite.append (.cons (.blocked (by decide)) (.cons .report (.cons .free .nil)))

example : Run 8 (.start 0) (first ++ [.mk (send 1 2 2) (.write [0,66]),
    .mk (receive 8 0 0) .skip, .mk release .skip]) .done :=
  partialWrite.append (.cons (.sent (k := 2) (by decide) (by decide))
    (.cons .eof (.cons .free .nil)))

example (t : Environment.State) : Not (Step 8 (.writing .stdin 1 0 [66])
    (.mk (receive 8 0 0) .skip) t) := by intro h; cases h

example (e : Event) (t : Environment.State) : Not (Step 8 .done e t) := by intro h; cases h

example (t : Environment.State) : Not (Step 8 (.closing 0 0 3) (.mk release .skip) t) := by
  intro h
  cases h

example (p : Gnosis.Language.Program) (s : Specification) (v : VerifiedContract p s)
    (capacity : s.capacity = 8) :
    Waiting p 0 (calls first) (send 1 2 0) := by
  have run : Run s.capacity (.start 0) first (.writing .stdin 1 0 [66]) := by
    rw [capacity]
    exact partialWrite
  exact (v.boundary v.safeSizes.2.2.1 run).waiting _ _ (.blocked (r := 0) (by decide))

end StreamBoundaries
