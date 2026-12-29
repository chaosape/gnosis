import Verifier.ExpressionAgreement

/-! The control layer requires an SL derivation quoted in higher-order R.
Interpreter comparison is separate from construction of the derivation. -/
namespace Gnosis.Verifier.Stream
open Gnosis.Language

def QuotedExpression (e : Expr) (env : EvalEnv) (cs : Calls) (v : Value) (rest : Calls) :=
  exists n, Embedded.Eval env n e cs v rest

theorem quotedExpression_iff (e : Expr) (env : EvalEnv) (cs : Calls) (v : Value) (rest : Calls) :
    QuotedExpression e env cs v rest <-> Calculates e env cs v rest :=
  exists_congr (fun n => Embedded.eval_iff env n e {remainingCalls := cs} v rest)

theorem Calculates.quoted {e env cs v rest} (h : Calculates e env cs v rest) :
    QuotedExpression e env cs v rest :=
  (quotedExpression_iff ..).mpr h

theorem QuotedExpression.exact (p : Program) (e : Expr) (env : EvalEnv) (cs : Calls)
    (v : Value) (rest : Calls) : QuotedExpression e env cs v rest <->
      StreamOnly e /\ Eventually p e env cs v rest :=
  (quotedExpression_iff ..).trans (Calculates.exact p ..)

theorem QuotedExpression.sound {e env cs v rest} (h : QuotedExpression e env cs v rest)
    (p : Program) : Eventually p e env cs v rest :=
  ((QuotedExpression.exact p ..).mp h).2

namespace Embedded

/-- Compare the full initial and final states, even for nonempty histories. -/
theorem exact (p : Program) (env : EvalEnv) (n : Nat) (e : Expr)
    (s : RuntimeState) (v : Value) (t : RuntimeState) :
    (Eval env n e s.remainingCalls v t.remainingCalls /\ Consumes s t) <->
    StreamOnly e /\ Primitive.Success (evalExpr {} p env n e) s v t := by
  rw [(exactEvaluation p env n).1, <- (restrict env n interpreterService).1, eval_iff]
  constructor
  . intro h
    rw [h.2.frame]; exact h.1
  . intro h
    have frame := (consumes env n).1 _ _ _ _ h
    exact .intro (by rw [<- frame.frame]; exact h) frame

theorem exactArgs (p : Program) (env : EvalEnv) (n : Nat) (es : List Expr)
    (s : RuntimeState) (vs : List Value) (t : RuntimeState) :
    (Args env n es s.remainingCalls vs t.remainingCalls /\ Consumes s t) <->
    StreamArgs es /\ Primitive.Success (evalExprList {} p env n es) s vs t := by
  rw [(exactEvaluation p env n).2, <- (restrict env n interpreterService).2, args_iff]
  constructor
  . intro h
    rw [h.2.frame]; exact h.1
  . intro h
    have frame := (consumes env n).2 _ _ _ _ h
    exact .intro (by rw [<- frame.frame]; exact h) frame

/-- At the supplied depth, lack of a successful derivation is exactly
interpreter failure. This includes insufficient fuel. A negative return
code from a device is a value and can have a successful derivation. -/
theorem failure (p : Program) (env : EvalEnv) (n : Nat) (e : Expr) (s : RuntimeState)
    (scope : StreamOnly e) :
    (Not (exists v rest, Eval env n e s.remainingCalls v rest)) <->
    exists msg t, (evalExpr {} p env n e).run s = (.error msg,t) := by
  constructor
  . intro no
    cases eq : (evalExpr {} p env n e).run s with
    | mk r t =>
      cases r with
      | error msg => exact .intro msg (.intro t rfl)
      | ok v =>
        have pair := (exact p env n e s v t).mpr (.intro scope eq)
        exact (no (.intro v (.intro _ pair.1))).elim
  . intro failed h
    let .intro msg (.intro t err) := failed
    let .intro v (.intro rest proof) := h
    have step := (eval_iff env n e s v rest).mp proof
    have done := ((exact p env n e s v {s with remainingCalls := rest}).mp
      (.intro proof ((consumes env n).1 _ _ _ _ step))).2
    rw [Primitive.Success, err] at done
    cases done

end Embedded
end Gnosis.Verifier.Stream
