import Verifier.EntryAgreement
import Verifier.StatementCoverage
import Verifier.BufferEffects

namespace Gnosis.Verifier.Stream.Statement.Tests
open Gnosis.Language Gnosis.Language.ProgramLogic Gnosis.Libraries Gnosis.Libraries.Object

private def p : Program := {entry := "test", functions := []}
private def close : StreamCall := .mk .close [.i32 3] (.i32 (-1))
private def report : StreamCall := .mk .report [.i32 3] .unit

/- A direct SL derivation. The skipped
statement would consume a reply if the return did not short circuit. -/
private def early : Stmt :=
  .seq (.return (.i64Lit 7)) (.discard (.stream .report [.i32Lit 3]))

theorem skips (env : EvalEnv) (cs : Calls) :
    Finishes .i64 early env cs (.returned (.i64 7)) cs := by
  refine bounded.mpr (.intro 3 ?_)
  unfold Derives
  rw [ApiEmbedding.quoted_iff, Api.adequate]
  apply Statements.seqAt.mpr
  refine .intro (valueCode (.i64 7)) (.intro (Embedded.calls cs) (.inr (.intro rfl (.intro rfl ?_))))
  apply Statements.returnAt.mpr
  refine .intro (ApiCode.int64 7) (.intro rfl ?_)
  apply Statements.eval.mpr
  refine .intro (Evaluation.table []) (.intro ((Lexical.rows_iff ..).mpr
    (.intro [] (.intro rfl (fun _ h => nomatch h)))) ?_)
  exact (Evaluation.literal (rows := []) (n := 0) (w := valueCode (.i64 7))
    (s := Embedded.calls cs) (t := Embedded.calls cs) (v := valueCode (.i64 7))).mpr
      (.intro rfl rfl)

example : Not (Finishes .i64 early {} [report] (.returned (.i64 7)) []) := by
  intro h
  cases (unique (skips {} [report]) h).2

private def loop : Stmt :=
  .whileDo (.unary .i32LtZero (.stream .close [.i32Lit 3]))
    (.return (.boolLit true))
    (.effect (.stream .report [.i32Lit 3]) (.return (.boolLit false)))

example : Not (Fragment true loop) := by simp [loop, Fragment]
private theorem scope : Supported loop := by simp [loop, Supported, StreamOnly, StreamArgs]

example : Derives .bool 8 loop {} [close, report] (.returned (.bool true)) [report] :=
  (atFuel scope p _).mpr (by
    simp only [Primitive.Success, loop, evalStmt, evalStmt.loop, evalExpr, evalExprList, runBind, runPure]
    rfl)

example : Derives .bool 8 loop {} [.mk .close [.i32 3] (.i32 0), report]
    (.returned (.bool false)) [] :=
  (atFuel scope p _).mpr (by
    simp only [Primitive.Success, loop, evalStmt, evalStmt.loop, evalExpr, evalExprList, runBind, runPure]
    rfl)

example : Not (exists z rest, Derives .bool 8 loop {} [report, close] z rest) :=
  (failure scope p .bool 8 {} {remainingCalls := [report, close]}).mpr (by
    simp only [loop, evalStmt, evalStmt.loop, evalExpr, evalExprList, runBind, runPure]
    exact .intro _ (.intro _ rfl))

example : Not (exists z rest, Derives .bool 1 loop {} [close] z rest) :=
  (failure scope p .bool 1 {} {remainingCalls := [close]}).mpr (by
    simp only [loop, evalStmt, evalStmt.loop]
    exact .intro _ (.intro _ rfl))

/- Two visits update an older local through an inner scope. The
shadowing binding on the final visit must disappear on scope exit. -/
private def mutate : Stmt :=
  .whileDo (.unary .i32SgtZero (.var "x"))
    (.bind "saved" (.var "x") (.assign "x" (.binary .i32Sub (.var "saved") (.i32Lit 1))))
    (.local "x" .i32 (.i32Lit 7) (.assign "x" (.i32Lit 9)))

private def shadow (v : Int32) : EvalEnv := .mk [("x", .i32 v), ("x", .i32 23)]

example : Derives .unit 6 mutate (shadow 2) [close] (.continued (shadow 0)) [close] := by
  apply (atFuel (by simp [mutate, Supported, StreamOnly]) p _).mpr
  simp only [Primitive.Success, mutate, evalStmt, evalStmt.loop, evalExpr, runBind]
  rfl

example : Not (Lexical.Write (store (shadow 2)) (stringCode "x") (valueCode (.i32 0))
    (store (.mk [("x",.i32 2), ("x",.i32 0)]))) := by
  rw [write]
  simp [shadow, EvalEnv.assign, EvalEnv.assign.go, store_inj]

example : Not (Operators.Accept (Evaluation.lookup (stringCode "x") (valueCode (.i32 9)))) := by
  simp [accept_iff, Evaluation.lookup, Evaluation.unary, Evaluation.binary, taggedCode, tagCode]

example : Not (Operators.Accept (Evaluation.binary (Embedded.bin .i32Add)
    (valueCode (.i32 2)) (valueCode (.i32 2)) (valueCode (.i32 5)))) := by
  intro bad
  let .intro u (.intro val step) := (binary_iff ..).mp bad
  rw [<- value_injective val] at step
  simp [Binary, Word.add32_iff] at step

-- Test the linked slot directly, with no well-formedness premise on out.
example (b : Bool) (out : Data) :
    Operators.Accept (Evaluation.unary (Embedded.un .boolNot) (valueCode (.bool b)) out) <->
      out = valueCode (.bool (!b)) := by
  simp [unary_iff, Primitive.Unary]

example (out : Data) :
    Not (Operators.Accept (Evaluation.unary (Embedded.un .boolNot) (valueCode (.i32 0)) out)) := by
  simp [unary_iff, Primitive.Unary]

example (out : Data) : Not (Operators.Accept
    (Evaluation.unary (Embedded.un .ptrIsNull) .leaf out)) := by
  rw [accept_iff]
  simp [Evaluation.unary, Evaluation.binary, taggedCode, tagCode]
  intro op a v _ eq
  cases a <;> cases eq

example (word : Data) :
    Not (Scalar.Signed 31 (.fork (.fork .leaf .leaf) .leaf) word) := by
  rw [Scalar.signed]
  intro h
  let .intro i (.intro _ (.intro _ (.intro val _))) := h
  cases i with
  | ofNat n =>
    have nonneg : Not (Int.ofNat n < 0) := by change Not ((n : Int) < 0); omega
    simp only [Scalar.signedCode, nonneg, ite_false] at val
    cases val
  | negSucc n => simp [Scalar.signedCode, natCode] at val

example (word : Data) : Not (Scalar.Unsigned 32 (natCode (2^32)) word) := by
  rw [Scalar.unsigned]
  intro h
  let .intro i (.intro lt (.intro val _)) := h
  exact (Nat.ne_of_lt lt) (Scalar.code_inj val.symm)

-- Width boundaries use language arithmetic, without materializing
-- enormous unary encodings by reduction.
example : Operators.Accept (Evaluation.binary (Embedded.bin .i32Add)
    (valueCode (.i32 Int32.maxValue)) (valueCode (.i32 1)) (valueCode (.i32 Int32.minValue))) := by
  apply (binary_iff ..).mpr
  exact .intro _ (.intro rfl (.intro _ (.intro rfl ((Word.add32_iff ..).mpr (by decide)))))

example : Operators.Accept (Evaluation.unary (Embedded.un .i64Neg)
    (valueCode (.i64 Int64.minValue)) (valueCode (.i64 Int64.minValue))) := by
  apply (unary_iff ..).mpr
  exact .intro _ (.intro rfl (by rw [Primitive.Unary]; decide))

example : Operators.Accept (Evaluation.binary (Embedded.bin .u32Sub)
    (valueCode (.u32 0)) (valueCode (.u32 1)) (valueCode (.u32 4294967295))) := by
  apply (binary_iff ..).mpr
  exact .intro _ (.intro rfl (by rw [Binary]; decide))

example : Operators.Accept (Evaluation.binary (Embedded.bin .i64Ule)
    (valueCode (.i64 (-1))) (valueCode (.i64 1)) (valueCode (.bool false))) := by
  apply (binary_iff ..).mpr
  exact .intro _ (.intro rfl (by rw [Binary]; decide))

-- The new unary frame contains only its argument. The return value
-- is bound in the original environment, where x still has value 2.
private def unaryCall (body : Stmt) : Stmt :=
  .invoke (.mk "inc" "x" none) (.i32Lit 7) .unit "v" body
    (.return (.binary .i32Add (.var "v") (.var "x")))

example : Derives .i32 6 (unaryCall (.return (.binary .i32Add (.var "x") (.i32Lit 1))))
    (shadow 2) [] (.returned (.i32 10)) [] := by
  apply (atFuel (by simp [unaryCall, Supported, StreamOnly]) p _).mpr
  simp only [Primitive.Success, unaryCall, evalStmt, evalExpr, runBind, runPure]
  rfl

example : Not (exists z rest, Derives .i32 6 (unaryCall (.return (.var "missing")))
    (shadow 2) [] z rest) := by
  apply (failure (by simp [unaryCall, Supported, StreamOnly]) p .i32 6 (shadow 2) {}).mpr
  simp only [unaryCall, evalStmt, evalExpr, runBind, runPure]
  exact .intro _ (.intro _ rfl)

private def call (body : Stmt) : Stmt :=
  .invoke (.mk "pick" "x" "y") (.i64Lit 4) (.i64Lit 9) "answer" body
    (.return (.binary .i32Add (.var "answer") (.var "x")))

example : Derives .i32 6 (call (.return (.i32Lit 3))) (shadow 2) []
    (.returned (.i32 5)) [] := by
  apply (atFuel (by simp [call, Supported, StreamOnly]) p _).mpr
  simp only [Primitive.Success, call, evalStmt, evalExpr, runBind, runPure]
  rfl

example : Not (exists z rest, Derives .i32 6 (call (.discard .unit)) (shadow 2) [] z rest) := by
  apply (failure (by simp [call, Supported, StreamOnly]) p .i32 6 (shadow 2) {}).mpr
  simp only [call, evalStmt, evalExpr, runBind, runPure]
  exact .intro _ (.intro _ rfl)

example : Not (exists z rest, Derives .i32 6 (.return (.boolLit true)) {} [] z rest) :=
  (failure (by trivial) p .i32 6 {} {}).mpr (by
    simp only [evalStmt, evalExpr, runBind, runPure]
    exact .intro _ (.intro _ rfl))

example : Not (Supported (.return (.builtin .rngOpen []))) := by simp [Supported, StreamOnly]

example : Not (Api.Holds Statements.Completion.theory Statements.Completion.natural
    (.fork (.fork .leaf .leaf) .leaf)) := by
  rw [Statements.Completion.natural_iff]
  intro h
  let .intro n eq := h
  cases n <;> cases eq

private def program (body : Stmt) : Program :=
  { entry := "first"
    functions := [.mk "first" [] .i64 early, .mk "second" [] .bool body] }

example : Corresponds (program loop) := coveredEntry rfl

-- Reject a legacy service even in an unused function and a dead operand.
example : covers (program (.ite (.boolLit true) (.return (.boolLit false))
    (.discard (.stream .report [.builtin .rngOpen []])))) = false := rfl

example : covers (program (call .unresolved)) = false := rfl

example : Returns (program loop) [] [report] (.i64 7) [report] :=
  .intro (.mk "first" [] .i64 early) (.intro rfl (.intro rfl (skips {} [report])))

example (v : Value) : Not (Returns (program loop) [.i64 5] [] v []) := by
  intro h
  let .intro fn (.intro hit (.intro arity _)) := h
  have same : some (Function.mk "first" [] .i64 early) = some fn := hit
  rw [<- Option.some.inj same] at arity
  cases arity

section
open Buffers
open Gnosis.Libraries.Memory (Heap)
open Gnosis.Language.Memory (transition_iff)

private def lifetime : Stmt :=
  .bind "h" (.stream .newBuffer [.i64Lit 4])
    (.ite (.unary .i64SltZero (.var "h"))
      (.return (.boolLit false))
      (.effect (.stream .freeBuffer [.var "h"]) (.return (.boolLit true))))

private theorem supportedLifetime : Supported lifetime := by
  simp [lifetime, Supported, StreamOnly, StreamArgs]

-- The report lies outside this API and must be left untouched.
example : Buffers.Runs 4 [] [none] .bool lifetime {}
    [request 4 1, release 1, report] (.returned (.bool true)) [report] := by
  apply ((agreement 4).exact ..).mpr
  constructor
  . apply bounded.mpr
    refine .intro 9 ((atFuel supportedLifetime p _).mpr ?_)
    simp only [Primitive.Success, lifetime, evalStmt, evalExpr, evalExprList, runBind, runPure]
    rfl
  . let live : Heap := [some (List.replicate 4 none)]
    refine .intro [request 4 1, release 1] (.intro rfl (.cons (t := live) ?_ (.cons ?_ (.nil _))))
    . exact .alloc (n := 4) (id := 1) (by decide) (by decide) (by decide)
        ((transition_iff .rfl .rfl).mpr rfl)
    . exact .free (id := 1) (by decide) ((transition_iff .rfl .rfl).mpr rfl)

example : Buffers.Runs 4 [] [] .bool lifetime {}
    [request 4 (-1), release 1] (.returned (.bool false)) [release 1] := by
  apply ((agreement 4).exact ..).mpr
  constructor
  . apply bounded.mpr
    refine .intro 9 ((atFuel supportedLifetime p _).mpr ?_)
    simp only [Primitive.Success, lifetime, evalStmt, evalExpr, evalExprList, runBind, runPure]
    rfl
  . exact .intro [request 4 (-1)] (.intro rfl (.cons (.refused .rfl .rfl) (.nil _)))

-- The reply script alone can make a double free appear to succeed.
private def twice : Stmt :=
  .effect (.stream .freeBuffer [.i64Lit 1]) (.discard (.stream .freeBuffer [.i64Lit 1]))

example : Finishes .unit twice {} [release 1, release 1] (.continued {}) [] := by
  apply bounded.mpr
  refine .intro 7 ((atFuel (by simp [twice, Supported, StreamOnly, StreamArgs]) p _).mpr ?_)
  simp only [Primitive.Success, twice, evalStmt, evalExpr, evalExprList, runBind, runPure]
  rfl

example (limit : Nat) (h t : Heap) (z : EvalResult) :
    Not (Buffers.Runs limit h t .unit twice {} [release 1, release 1] z []) :=
  noDoubleFree 1 [] [] [] []

example (t : Heap) : Not (Buffers.Step 3 [] (request 4 1) t) := by
  intro hit
  have bad := (fresh hit (by decide)).2.1
  exact (by decide : Not ((4 : Int64).toInt.toNat <= 3)) bad

example (t : Heap) : Not (Buffers.Step 4 [] (request 4 2) t) := by
  intro hit
  have bad := (fresh hit (by decide)).2.2.1
  exact (by decide : Not ((2 : Int64).toInt.toNat = (Libraries.Memory.next []).id)) bad

end
end Gnosis.Verifier.Stream.Statement.Tests
