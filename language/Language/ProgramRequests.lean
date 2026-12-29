import Language.ProgramEval

namespace Gnosis.Language.ProgramMachine

open Logic.HigherOrder.Nominal.Inductive.Mutual.Nested
open Gnosis.Libraries
open Gnosis.Libraries.Object
open Gnosis.Libraries.Api
open Gnosis.Language.ProgramLogic

open Services (v0 v1 v2 v3 v4 v5)
local macro "reduce_request" : tactic =>
  `(tactic|
    (unfold Request
     first
       | (conv => lhs; unfold Api.Holds; rw [program_requestSlot])
       | (unfold Api.Holds; rw [program_requestSlot])
     simp [requestBody, nullaryRequest, allocNodeExpression, rngOpenExpression, exists1, exists2, readRequest, storeRequest, releaseRequest, builtinExpr,
       exists3, exists4, exists5, Run.test, Run.pair, Run.existsValue, Run.choice, Run.invoke,
       Expr.get, Expr.getLit, Services.leaf, Services.fork, Services.quote, Services.pair,
       Services.cons, Services.nil, Services.pack3, Services.pack4, Services.tagTerm,
       Services.event, Services.some, Body.tag, v0, v1, v2, v3, v4, v5, Api.bind, single,
       EvalAt, evalCode, someValue, taggedCode, tagEq, numEq, pack4Data, rExprCode,
       rExprListCode, builtinTag, and_assoc]))

variable (env label v : Data)

theorem request_rngDraw (x : RExpr) :
    Request (.builtin .rngDraw [x]) env label v <->
      exists a r, label = taggedCode 2 (.fork a r) /\ v = taggedCode 6 r /\
        EvalAt x env (taggedCode 2 a) := by
  reduce_request

theorem request_rngClose (x : RExpr) :
    Request (.builtin .rngClose [x]) env label v <->
      exists a r, label = taggedCode 8 (.fork a r) /\ v = taggedCode 2 r /\
        EvalAt x env (taggedCode 2 a) := by
  reduce_request

theorem request_loadValue (x : RExpr) :
    Request (.builtin .loadValue [x]) env label v <->
      exists a r, label = taggedCode 5 (.fork a r) /\ v = taggedCode 2 r /\
        EvalAt x env (taggedCode 5 a) := by
  reduce_request

theorem request_loadNext (x : RExpr) :
    Request (.builtin .loadNext [x]) env label v <->
      exists a r, label = taggedCode 6 (.fork a r) /\ v = taggedCode 5 r /\
        EvalAt x env (taggedCode 5 a) := by
  reduce_request

theorem request_stdoutWrite (x : RExpr) :
    Request (.builtin .stdoutWrite [x]) env label v <->
      exists a r, label = taggedCode 9 (.fork a r) /\ v = taggedCode 3 r /\
        EvalAt x env (taggedCode 7 a) := by
  reduce_request

theorem request_storeValue (x y : RExpr) :
    Request (.builtin .storeValue [x, y]) env label v <->
      exists a b, label = taggedCode 3 (.fork a b) /\ v = valueCode .unit /\
        EvalAt x env (taggedCode 5 a) /\ EvalAt y env (taggedCode 2 b) := by
  reduce_request

theorem request_storeNext (x y : RExpr) :
    Request (.builtin .storeNext [x, y]) env label v <->
      exists a b, label = taggedCode 4 (.fork a b) /\ v = valueCode .unit /\
        EvalAt x env (taggedCode 5 a) /\ EvalAt y env (taggedCode 5 b) := by
  reduce_request

theorem request_releaseNode (x : RExpr) :
    Request (.builtin .releaseNode [x]) env label v <->
      exists a, label = taggedCode 7 a /\ v = valueCode .unit /\
        EvalAt x env (taggedCode 5 a) := by
  reduce_request

theorem request_rngOpen :
    Request (.builtin .rngOpen []) env label v <->
      exists a b, label = taggedCode 0 (.fork a b) /\ v = taggedCode 2 a := by
  reduce_request

theorem request_allocNode :
    Request (.builtin .allocNode []) env label v <->
      (label = taggedCode 1 .leaf /\ v = taggedCode 5 .leaf) \/
      exists a, label = taggedCode 1 (.fork .leaf a) /\ v = taggedCode 5 a := by
  reduce_request

theorem noVariableRequest (i : Nat) :
    Not (Request (.var i) env label v) := by
  reduce_request

def reply : Event -> Value
  | .rngOpen n _ | .rngClose _ n | .loadValue _ n => .i32 n
  | .alloc p => .ptr (p.getD Ptr.null)
  | .draw _ r => .draw r
  | .loadNext _ p => .ptr p
  | .storeValue .. | .storeNext .. | .release .. => .unit
  | .stdoutWrite _ n => .i64 n

def applyCode (op : Builtin) (args : Data) : Data :=
  taggedCode 9 (.fork (.fork .leaf (natCode (builtinTag op))) args)

def oneArg (e : RExpr) (env : Data) (op : Builtin) (a : Value) : Prop :=
  exists x, rExprCode e = applyCode op (.fork x .leaf) /\
    Api.Holds ProgramMachine.program evalSlot (evalCode x env (valueCode a))

def twoArgs (e : RExpr) (env : Data) (op : Builtin) (a b : Value) : Prop :=
  exists x y, rExprCode e = applyCode op (.fork x (.fork y .leaf)) /\
    Api.Holds ProgramMachine.program evalSlot (evalCode x env (valueCode a)) /\
    Api.Holds ProgramMachine.program evalSlot (evalCode y env (valueCode b))

/-- Which operands the instruction must evaluate before emitting an event.
Only the service relation decides whether the environment can supply the reply. -/
def Matches (e : RExpr) (env : Data) : Event -> Prop
  | .rngOpen .. => rExprCode e = rngOpenExpression
  | .alloc .. => rExprCode e = allocNodeExpression
  | .draw h _ => oneArg e env .rngDraw (.i32 h)
  | .rngClose h _ => oneArg e env .rngClose (.i32 h)
  | .loadValue p _ => oneArg e env .loadValue (.ptr p)
  | .loadNext p _ => oneArg e env .loadNext (.ptr p)
  | .storeValue p n => twoArgs e env .storeValue (.ptr p) (.i32 n)
  | .storeNext p q => twoArgs e env .storeNext (.ptr p) (.ptr q)
  | .release p => oneArg e env .releaseNode (.ptr p)
  | .stdoutWrite bs _ => oneArg e env .stdoutWrite (.bytes bs)

private theorem pullResult {P Q : Data -> Prop} {R : Prop} :
    (exists x, P x /\ R /\ Q x) <-> (exists x, P x /\ Q x) /\ R := by
  constructor
  . intro h
    let .intro x (.intro p (.intro r q)) := h
    exact .intro (.intro x (.intro p q)) r
  . intro h
    let .intro (.intro x (.intro p q)) r := h
    exact .intro x (.intro p (.intro r q))

set_option maxHeartbeats 2000000 in
theorem request_iff (e : RExpr) (ev : Event) :
    Request e env (eventCode ev) v <-> Matches e env ev /\ v = valueCode (reply ev) := by
  reduce_request
  cases ev
  case' alloc p => cases p
  all_goals
    simp [eventCode, ApiCode.event, tagCode, Matches, oneArg, twoArgs, applyCode,
      reply, evalCode, someValue, taggedCode, valueCode, rngOpenExpression,
      allocNodeExpression, rExprCode, rExprListCode, builtinTag, ApiCode.option,
      and_assoc, pullResult]
  all_goals first | (intro _; rfl) | simp only [<- and_assoc, exists_and_right]

end Gnosis.Language.ProgramMachine
