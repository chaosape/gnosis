import Language.ProgramRuns
import Language.ProgramRequests

namespace Gnosis.Language.ProgramMachine

open Logic.HigherOrder.Nominal.Inductive.Mutual.Nested
open Gnosis.Libraries
open Gnosis.Libraries.Object
open Gnosis.Libraries.Api
open Gnosis.Language.ProgramLogic

open Services (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10)

private theorem notLegacy (tag : Nat) (arg env state label out : Data)
    (n : Not (tag = 20)) (m : Not (tag = 21)) :
    Not (Api.Holds ProgramLogic.program controlSlot (transitionCode
      (runningCodeRaw (taggedCode tag arg) env state) label out)) := by
  unfold Api.Holds
  rw [program_control]
  simp [localNullBody, rngOpenBody, ProgramLogic.exists4, ProgramLogic.exists6,
    Run.test, Run.pair, Run.choice, Run.existsValue, Expr.get, Body.runningCode,
    Body.localNullControl, Body.rngOpenControl, Body.tag, Services.pack3, Services.pack4,
    Services.pair, Services.fork, Services.tagTerm, Services.quote, Expr.getLit, v4, v6,
    single, Api.bind, runningCodeRaw, transitionCode, taggedCode, tagEq, n, m]

def At (stmt : RStmt) (k env : Data) (s : ApiState) (label out : Data) :=
  Step (runningCode (statementControl stmt k) env s) label out

def External (s : ApiState) (label next : Data) :=
  Api.Holds Services.program Services.stepSlot
    (Services.triple (ApiCode.state s) label next)

def resume (body : RStmt) (k env state : Data) :=
  runningCodeRaw (statementControl body k) env state

local instance : Inhabited Data where
  default := .leaf

local macro "simplify_rules" : tactic =>
  `(tactic|
     simp [bindRequest, effectRequest, exists2, exists4, exists5, exists6, exists7, exists8,
       exists9, exists10, Run.test, Run.pair, Run.existsValue, Run.choice, Run.invoke,
       Expr.get, Expr.getLit, Services.leaf, Services.fork, Services.quote, Services.pair,
       Services.cons, Services.nil, Services.pack3, Services.pack4, Services.tagTerm,
       Services.event, Services.some, Services.negativeInt, Services.nonnegativeInt,
       Body.tag, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, Api.bind, single,
       evalCode, EvalAt, someValue, taggedCode, tagEq, numEq, pack4Data, pack3Data, Request,
       runningExpr, transitionExpr, statementControlExpr, unitControlExpr, sequenceContExpr,
       whileContExpr, returnedExpr, failedExpr, transitionCode, runningCode, runningCodeRaw,
       runningOutcome, failedCode, failedOutcome, returnedCode, returnedOutcome, statementControl, unitControl, noEvent,
       sequenceCont, whileCont, scopeCont, envBind, rStmtCode, service_iff, External, resume,
       Services.triple, and_assoc])

local macro "reduce_step" : tactic =>
  `(tactic|
    (unfold At Step
     conv => lhs; unfold Api.Holds; rw [program_execSlot]
     unfold execBody
     rw [Run.choice, Run.invoke, initial_iff]
     refine (or_iff_right (notLegacy 40 _ _ _ _ _ (by decide) (by decide))).trans ?_
     simplify_rules))



variable (k env : Data) (s : ApiState) (label out : Data)
set_option maxHeartbeats 2400000

theorem local_iff (name : String) (ty : Ty) (e : RExpr) (body : RStmt) :
    At (.local name ty e body) k env s label out <->
      exists v, label = noEvent /\
        out = resume body (scopeCont k) (envBind (stringCode name) v env) (ApiCode.state s) /\
        EvalAt e env v := by
  reduce_step

theorem ite_iff (e : RExpr) (yes no : RStmt) :
    At (.ite e yes no) k env s label out <->
      (label = noEvent /\ out = resume yes k env (ApiCode.state s) /\
        EvalAt e env (valueCode (.bool true))) \/
      (label = noEvent /\ out = resume no k env (ApiCode.state s) /\
        EvalAt e env (valueCode (.bool false))) := by
  reduce_step

theorem seq_iff (first second : RStmt) :
    At (.seq first second) k env s label out <->
      label = noEvent /\ out = resume first (sequenceCont second k) env (ApiCode.state s) := by
  reduce_step

theorem while_iff (e : RExpr) (body after : RStmt) :
    At (.whileDo e body after) k env s label out <->
      (label = noEvent /\ out = resume body (whileCont e body after k) env (ApiCode.state s) /\
        EvalAt e env (valueCode (.bool true))) \/
      (label = noEvent /\ out = resume after k env (ApiCode.state s) /\
        EvalAt e env (valueCode (.bool false))) := by
  reduce_step

theorem return_iff (e : RExpr) :
    At (.return e) k env s label out <->
      exists v, label = noEvent /\ out = returnedCode v env s /\ EvalAt e env v := by
  reduce_step

theorem assign_iff (i : Nat) (e : RExpr) :
    At (.assign i e) k env s label out <->
      exists v next, label = noEvent /\ out = runningCode (unitControl k) next s /\
        EvalAt e env v /\ Update env i v next := by
  unfold Update
  reduce_step

theorem effect_iff (e : RExpr) (body : RStmt) :
    At (.effect e body) k env s label out <->
      (exists v, label = noEvent /\ out = resume body k env (ApiCode.state s) /\
        EvalAt e env v) \/
      (exists next tag payload v, label = .fork tag payload /\
        out = resume body k env next /\ Request e env (.fork tag payload) v /\
        External s (.fork tag payload) next) := by
  reduce_step

def bound (name : String) (body : RStmt) (k env v next : Data) :=
  resume body (scopeCont k) (envBind (stringCode name) v env) next

theorem bind_iff (name : String) (e : RExpr) (body : RStmt) :
    At (.bind name e body) k env s label out <->
      (exists v, label = noEvent /\ out = bound name body k env v (ApiCode.state s) /\
        EvalAt e env v) \/
      (exists t tag payload v, label = .fork tag payload /\
        out = bound name body k env v t /\ Request e env (.fork tag payload) v /\
        External s (.fork tag payload) t) := by
  unfold bound
  reduce_step

/-- A completed statement resumes its continuation. In the scope
case the remaining environment is the updated tail. -/
theorem unit_iff :
    Step (runningCode (unitControl k) env s) label out <->
      (exists stmt rest, k = taggedCode 100 (.fork stmt rest) /\ label = noEvent /\
        out = runningCode (taggedCode 40 (.fork stmt rest)) env s) \/
      (exists test body after rest,
        k = taggedCode 101 (.fork test (.fork body (.fork after rest))) /\ label = noEvent /\
        out = runningCode (taggedCode 40 (.fork
          (taggedCode 26 (.fork test (.fork body after))) rest)) env s) \/
      (k = .leaf /\ label = noEvent /\ out = failedCode (stringCode "fell through") env s) \/
      (exists rest name v tail, k = scopeCont rest /\ env = envBind name v tail /\
        label = noEvent /\ out = runningCode (unitControl rest) tail s) := by
  unfold Step
  conv => lhs; unfold Api.Holds; rw [program_execSlot]
  unfold execBody
  rw [Run.choice, Run.invoke, initial_iff]
  refine (or_iff_right (notLegacy 41 _ _ _ _ _ (by decide) (by decide))).trans ?_
  simplify_rules

theorem leaveScope_iff (name v : Data) :
    Step (runningCode (unitControl (scopeCont k)) (envBind name v env) s) label out <->
      label = noEvent /\ out = runningCode (unitControl k) env s := by
  rw [unit_iff]
  simp [scopeCont, taggedCode, tagEq, envBind, and_assoc]

theorem finishWhile_iff (e : RExpr) (body after : RStmt) :
    Step (runningCode (unitControl (whileCont e body after k)) env s) label out <->
      label = noEvent /\ out = runningCode (statementControl (.whileDo e body after) k) env s := by
  rw [unit_iff]
  simp [whileCont, taggedCode, tagEq, scopeCont, and_assoc]
  intro _; rfl

theorem finishSequence_iff (second : RStmt) :
    Step (runningCode (unitControl (sequenceCont second k)) env s) label out <->
      label = noEvent /\ out = runningCode (statementControl second k) env s := by
  rw [unit_iff]
  simp [sequenceCont, taggedCode, tagEq, scopeCont, and_assoc]
  intro _; rfl

end Gnosis.Language.ProgramMachine
