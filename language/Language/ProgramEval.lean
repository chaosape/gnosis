import Language.ProgramEnv

namespace Gnosis.Language.ProgramMachine

open Logic.HigherOrder.Nominal.Inductive.Mutual.Nested
open Gnosis.Libraries
open Gnosis.Libraries.Object
open Gnosis.Libraries.Api
open Gnosis.Language.ProgramLogic

open Services (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10)

def EvalAt (e : RExpr) (env v : Data) :=
  Api.Holds ProgramMachine.program evalSlot (evalCode (rExprCode e) env v)

def Request (e : RExpr) (env label result : Data) :=
  Api.Holds ProgramMachine.program requestSlot (pack4Data (rExprCode e) env label result)

theorem tagEq (n m : Nat) : tagCode n = tagCode m <-> n = m :=
  Iff.intro (fun h => tagCode_injective h) (congrArg tagCode)

theorem numEq (n m : Nat) : natCode n = natCode m <-> n = m :=
  ApiCorrespondence.nat_eq n m

local instance : Inhabited Data where
  default := .leaf

local macro "reduce_eval" : tactic =>
  `(tactic|
    (unfold EvalAt
     first
       | (conv => lhs; unfold Api.Holds; rw [program_evalSlot])
       | (unfold Api.Holds; rw [program_evalSlot])
     simp [evalBody, evalVariableBody, evalConstantBody, computedBody, literalBody,
       unaryPattern, u32Pattern, drawPattern, constantPattern, builtinExpr,
       exists1, exists2, exists3, Run.test, Run.pair, Run.existsValue, Run.choice, Run.invoke,
       Expr.get, Expr.getLit, Services.leaf, Services.fork, Services.quote, Services.pair,
       Services.cons, Services.nil, Services.pack3, Services.tagTerm, Services.nonnegativeInt,
       Services.negativeInt, Services.some, Body.tag, v0, v1, v2, v3, Api.bind, single,
       evalCode, someValue, taggedCode, tagEq, numEq, pack3Data, rExprCode,
       rExprListCode, unOpTag, binOpTag, builtinTag, and_assoc]))

variable (env v : Data)

set_option maxHeartbeats 1000000 in
theorem evalVar (i : Nat) : EvalAt (.var i) env v <-> Lookup env i v := by
  reduce_eval
  rfl

set_option maxHeartbeats 1000000 in
theorem evalLtZero (e : RExpr) :
    EvalAt (.unary .i32LtZero e) env v <->
      ((exists x, EvalAt e env (taggedCode 2 (.fork (.fork .leaf .leaf) x))) /\
        v = valueCode (.bool true)) \/
      ((exists x, EvalAt e env (taggedCode 2 (.fork .leaf x))) /\
        v = valueCode (.bool false)) := by
  reduce_eval
  simp [and_comm]

set_option maxHeartbeats 1200000 in
theorem evalBoolNot (e : RExpr) :
    EvalAt (.unary .boolNot e) env v <->
      (v = valueCode (.bool false) /\ EvalAt e env (valueCode (.bool true))) \/
      (v = valueCode (.bool true) /\ EvalAt e env (valueCode (.bool false))) := by
  reduce_eval

set_option maxHeartbeats 1200000 in
theorem evalU32Zero (e : RExpr) :
    EvalAt (.binary .u32Eq e (.u32Lit 0)) env v <->
      (v = valueCode (.bool true) /\ EvalAt e env (valueCode (.u32 0))) \/
      (v = valueCode (.bool false) /\ exists x, EvalAt e env (taggedCode 4 (.fork .leaf x))) := by
  reduce_eval
  rfl

set_option maxHeartbeats 1200000 in
theorem evalI32 (x : Int32) :
    EvalAt (.i32Lit x) env v <-> v = valueCode (.i32 x) := by
  reduce_eval
  rfl

set_option maxHeartbeats 1200000 in
theorem evalI64 (x : Int64) :
    EvalAt (.i64Lit x) env v <-> v = valueCode (.i64 x) := by
  reduce_eval
  rfl

set_option maxHeartbeats 1200000 in
theorem evalNull : EvalAt .null env v <-> v = valueCode (.ptr Ptr.null) := by
  reduce_eval

set_option maxHeartbeats 1200000 in
theorem evalPtrNull (e : RExpr) :
    EvalAt (.unary .ptrIsNull e) env v <->
      (v = valueCode (.bool true) /\ EvalAt e env (valueCode (.ptr Ptr.null))) \/
      (v = valueCode (.bool false) /\ exists x, EvalAt e env (taggedCode 5 (.fork .leaf x))) := by
  reduce_eval

set_option maxHeartbeats 1200000 in
theorem evalDrawOk (e : RExpr) :
    EvalAt (.builtin .drawIsOk [e]) env v <->
      (v = valueCode (.bool true) /\ exists x, EvalAt e env (taggedCode 6 (.fork .leaf x))) \/
      (v = valueCode (.bool false) /\ EvalAt e env (valueCode (.draw .error))) := by
  reduce_eval
  rfl

set_option maxHeartbeats 1200000 in
theorem evalDrawValue (e : RExpr) :
    EvalAt (.builtin .drawValue [e]) env v <->
      exists x, v = taggedCode 2 x /\ EvalAt e env (taggedCode 6 (.fork .leaf x)) := by
  reduce_eval

set_option maxHeartbeats 1200000 in
theorem evalNoOpen : Not (EvalAt (.builtin .rngOpen []) env v) := by
  reduce_eval

set_option maxHeartbeats 1200000 in
theorem evalNoAlloc : Not (EvalAt (.builtin .allocNode []) env v) := by
  reduce_eval

set_option maxHeartbeats 1200000 in
theorem evalDecr (e : RExpr) :
    EvalAt (.binary .u32Sub e (.u32Lit 1)) env v <->
      exists x, v = taggedCode 4 x /\ EvalAt e env (taggedCode 4 (.fork .leaf x)) := by
  reduce_eval

def isService : Builtin -> Bool
  | .rngOpen | .rngDraw | .rngClose | .allocNode | .releaseNode | .loadValue
  | .storeValue | .loadNext | .storeNext | .stdoutWrite | .memory _ => true
  | _ => false

/- An external call cannot skip the service step by taking the pure
evaluation branch, regardless of its argument list. -/
set_option maxHeartbeats 1500000 in
theorem serviceNotPure (op : Builtin) (args : List RExpr) (service : isService op = true) :
    Not (EvalAt (.builtin op args) env v) := by
  reduce_eval
  cases op <;> simp_all [isService]
  rename_i memory
  cases memory <;> simp_all

end Gnosis.Language.ProgramMachine
