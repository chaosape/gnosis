import Verifier.EntryAgreement
import Verifier.ExpressionDepth

namespace Gnosis.Verifier.Stream.Tests
open Gnosis.Language

private def env : EvalEnv := {locals := [("x", .i64 3), ("x", .i64 5)]}

example : Local.Read env "x" (.i64 3) := (Local.read_iff ..).mpr rfl
example : Not (Local.Read env "x" (.i64 5)) := by
  rw [Local.read_iff]
  decide
example : Not (Local.Read env "z" .unit) := by rw [Local.read_iff]; decide
example : Local.Write env "x" (.i64 7) {locals := [("x", .i64 7), ("x", .i64 5)]} :=
  (Local.write_iff ..).mpr rfl
example : Not (Local.Write env "x" (.i64 7) {locals := [("x", .i64 3), ("x", .i64 7)]}) := by
  intro h
  have e := (Local.write_iff ..).mp h
  cases e

example : Word.Add32 2147483647 1 (-2147483648) := (Word.add32_iff ..).mpr (by decide)
example : Word.Add64 9223372036854775807 1 (-9223372036854775808) :=
  (Word.sub64_iff ..).mpr (by decide)
example : Not (Word.Add64 6 1 6) := by rw [Word.add64_iff]; decide

private def close : StreamCall := .mk .close [.i32 5] (.i32 (-1))
private def report : StreamCall := .mk .report [.i32 5] .unit

example : Primitive.Take [close, report] .close [.i32 5] (.i32 (-1)) [report] :=
  (Primitive.take_iff ..).mpr rfl
example : Not (Primitive.Take [report, close] .close [.i32 5] (.i32 (-1)) [report]) := by
  rw [Primitive.take_iff]
  decide
example : Not (Primitive.Take [close] .close [.i32 4] (.i32 (-1)) []) := by
  rw [Primitive.take_iff]
  decide
example : Not (Primitive.Take [close] .close [.i32 5] (.i32 0) []) := by
  rw [Primitive.take_iff]
  decide
example : Not (Primitive.Reply .close [.i32 5] {remainingCalls := [.mk .close [.i32 5] .unit]}
    .unit {}) := fun h => by cases h.1

/- Consume a single failing close and compare its returned status. -/
example : Calculates (.unary .i32LtZero (.stream .close [.i32Lit 5])) env
    [close, report] (.bool true) [report] := by
  exact .lt32 (y := -1) (.call (.cons .i32 .nil) rfl) rfl

/- The inner call supplies the argument of the outer one. -/
private def openFile : StreamCall := .mk .openInput [.i32 1] (.i32 5)
private def nested : Expr := .stream .report [.stream .openInput [.i32Lit 1]]

private theorem nestedOk : Calculates nested env [openFile, report, close] .unit [close] := by
  apply Calculates.invoke (values := [.i32 5])
  . exact .cons (.call (.cons .i32 .nil) rfl) .nil
  . rfl

example : Not (Calculates nested env [report, openFile, close] .unit [close]) := by
  intro ok
  let .intro n h := ok
  have bigger := (weaken (svc := noService) env (Nat.le_add_left n 5)).1 _ _ _ _ h
  rw [Nat.add_comm 5 n] at bigger
  simp [nested, Expression, Arguments, Primitive.Reply, Primitive.take_iff,
    report, openFile, and_assoc] at bigger

example (cs rest : Calls) (v : Value) :
    Not (Calculates (.stream .report [.builtin .rngOpen []]) env cs v rest) := by
  intro h
  exact ((Calculates.usingService noService ..).mp h).1.1

private def inc : Nat -> Expr
  | 0 => .var "x"
  | n+1 => .binary .i64Add (inc n) (.i64Lit 1)

private theorem deep (n : Nat) :
    Expression noService env (n+1) (inc n) {} (.i64 (3 + Int64.ofNat n)) {} := by
  induction n with
  | zero => exact .intro ((Local.read_iff ..).mpr rfl) rfl
  | succ n ih =>
    refine .intro _ (.intro _ (.intro ih (.intro (.i64 1) (.intro {}
      (.intro (.intro rfl rfl) (.intro ?_ rfl))))))
    refine .intro _ (.intro rfl ((Word.add64_iff ..).mpr ?_))
    rw [Int64.ofNat_add, Int64.add_assoc]
    rfl

example (p : Program) :
    Evaluates p (.discard (inc 20)) env [] (.continued env) [] := by
  apply Runs.sound
  apply Flow.atom.mpr
  exact .discard (Calculates.quoted (.intro _ (deep 20)))

/- Depth is a property of the syntax. The same nested calls succeed
at five and cannot succeed one level earlier. -/
example : Embedded.Eval env 5 nested [openFile, report, close] .unit [close] :=
  (Embedded.atDepth ..).mpr (.intro (Nat.le_refl _) nestedOk.quoted)

example (v : Value) (rest : Calls) :
    Not (Embedded.Eval env 4 nested [openFile, report, close] v rest) := by
  intro h
  have le : 5 <= 4 := ((Embedded.atDepth ..).mp h).1
  omega

private def emptyProgram : Program := {entry := "test", functions := []}

-- A missing outer reply is an error after a successful inner call.
example : Not (exists v rest, QuotedExpression nested env [openFile] v rest) := by
  apply (Embedded.rejected emptyProgram env nested {remainingCalls := [openFile]}
    (by simp [nested, StreamOnly, StreamArgs]) 5 (Nat.le_refl _)).mpr
  exact .intro "missing stream evidence for reportError" (.intro {} rfl)

-- A mistyped operand cannot be repaired with additional fuel.
example : Not (exists v rest, QuotedExpression (.binary .i32Sub .unit (.i32Lit 1)) env [] v rest) := by
  apply (Embedded.rejected emptyProgram env _ {} (by simp [StreamOnly]) 2 (Nat.le_refl _)).mpr
  exact .intro _ (.intro {} rfl)

open Gnosis.Libraries Gnosis.Language.ProgramLogic
private def forged := Evaluation.lookup (stringCode "x") (valueCode (.i64 5))

-- A raw table lookup can find a forged row. The environment check must
-- reject that same row, even though an older binding has this value.
example : Evaluation.Eval [forged] 1 (Embedded.code (.var "x"))
    .leaf (valueCode (.i64 5)) .leaf :=
  Evaluation.read.mpr (.intro rfl (.head _))

example : Not (Embedded.Checked env [forged]) := by
  intro ok
  let .intro v (.intro eq hit) := Embedded.validRead.mp (ok forged (.head _))
  rw [Local.read_iff, <- value_injective eq] at hit
  revert hit
  decide

example (cs rest : Calls) : Not (QuotedExpression (.var "x") env cs (.i64 5) rest) := by
  intro h
  let .intro n path := (quotedExpression_iff ..).mp h
  cases n with
  | zero => cases path
  | succ => rw [Expression, Local.read_iff] at path; exact absurd path.1 (by decide)

-- Two individually justified steps cannot be spliced at a different state.
private def tick (i x y : Nat) := x + i = y
private def gap : Execution.Proof tick :=
  .pair 1 (.atom 1 0 1 rfl) (.atom 1 2 3 rfl)
example : Not (Flow.Linked (.seq (.atom 1) (.atom 1)) gap 0 3) := by
  rw [Flow.linked_iff]
  simp [gap, Execution.Connects]

private def readGuard := Expr.unary .i64SgtZero
  (.stream .read [.i32Lit 0, .i64Lit 1, .i64Lit 4])
private def readCall (n : Int64) : StreamCall := .mk .read [.i32 0, .i64 1, .i64 4] (.i64 n)
private def loopBody := Stmt.discard (.stream .report [.i32Lit 5])
private def loopStmt := Stmt.whileDo readGuard loopBody (.discard .unit)

-- Both tests consume a reply. The false test leaves the sentinel intact.
private theorem guardPath :
    Runs emptyProgram loopStmt env [readCall 1, report, readCall 0, close] (.continued env) [close] := by
  refine (Iterates.step (mid := env) (more := [readCall 0, close])
    (afterTest := [report, readCall 0, close]) ?_ ?_ (Iterates.done ?_)).runs
  . exact .gt64 (y := 1) (.call (.cons .i32 (.cons .i64 (.cons .i64 .nil))) rfl) rfl
  . exact .discard (v := .unit) (.call (.cons .i32 .nil) rfl)
  . exact .gt64 (y := 0) (.call (.cons .i32 (.cons .i64 (.cons .i64 .nil))) rfl) rfl

example : Not (Runs emptyProgram loopStmt env [readCall 1, report, readCall 0, close]
    (.continued env) [readCall 0, close]) := by
  intro bad
  cases (guardPath.unique bad).2

example : Runs emptyProgram loopStmt env [readCall 1, report, readCall 0, close]
    (.continued env) [close] := by
  apply (Runs.bounded (tail := false) (by
    simp [loopStmt, readGuard, loopBody, Fragment, StreamOnly, StreamArgs]) ..).mpr
  refine .intro 10 ?_
  simp only [Primitive.Success, loopStmt, evalStmt.eq_9, evalStmt.loop.eq_2, loopBody, evalStmt.eq_2]
  rfl

-- Allocation failure has a terminating path. Even a smaller fuel value
-- cannot produce status zero or return before consuming the diagnostic.
private def refused : Calls := [Copy.allocate 4 (-1), Copy.report 0]

example : Executes (Copy.program 4) 0 refused 1 /\
    forall fuel v t, executeWithFuel (Copy.program 4) [.i32 0] {} fuel refused = (.returned v, t) ->
      v = .i32 1 /\ t = {} := by
  have session : Copy.Session 4 0 refused {failed := true} := .noMemory
  have path : Copy.EntryPath (Copy.program 4) 0 refused 1 :=
    session.entryPath (body := Copy.mainBody 4) rfl rfl (by decide) (by decide)
  have ok : Copy.SupportedEntry (Copy.program 4) :=
    .intro _ (.intro rfl (Copy.mainFragment 4))
  exact .intro path.sound (path.allReturns ok)

end Gnosis.Verifier.Stream.Tests
