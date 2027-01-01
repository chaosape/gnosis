import Language.Resolution
import Language.Interpreter
import Compiler.Modules

/-! First lowering pass. Erase the proof-facing copy of each callee
and its formal names. The remaining call uses only a symbol, arguments,
a return slot and a continuation. Execution now gets the callee's frame
and code from the table. Expressions and local values are unchanged. -/
namespace Gnosis.Compiler.Dispatch
open Gnosis.Language
open Gnosis.Language.Linking

def erase : Stmt -> Stmt
  | .invoke t a b x _ k => .invoke (.mk t.name "" (t.second.map fun _ => "")) a b x .unresolved (erase k)
  | .bind x e k => .bind x e (erase k)
  | .local x ty e k => .local x ty e (erase k)
  | .effect e k => .effect e (erase k)
  | .seq a b => .seq (erase a) (erase b)
  | .ite e a b => .ite e (erase a) (erase b)
  | .whileDo e a b => .whileDo e (erase a) (erase b)
  | s => s

def lowerFunction (f : Function) : Function := { f with body := erase f.body }

def lower (p : Program) : Program :=
  { p with functions := p.functions.map lowerFunction }

theorem lookup (p : Program) (name : String) :
    lookupFunction (lower p) name = (lookupFunction p name).map lowerFunction := by
  simp only [lookupFunction, lower, List.find?_map, Function.comp_def, lowerFunction]

theorem genErase (s : Stmt) (locals : List (Prod String Local)) :
    genStmt locals (erase s) = genStmt locals s := by
  induction s generalizing locals <;> simp only [erase, genStmt, *]
  case invoke t _ _ _ _ _ _ _ =>
    cases t with
    | mk _ _ second => cases second <;> rfl

theorem genLower (f : Function) : genFunction (lowerFunction f) = genFunction f := by
  simp only [genFunction, lowerFunction, genErase]

theorem definitionsLower (fs : List Function) :
    definitions (fs.map lowerFunction) = definitions fs := by
  induction fs with
  | nil => rfl
  | cons a as ih => simp only [List.map, definitions, genLower, ih]

/-- The target executes a call by name, with no access to the source table. -/
def evalStmt (script : Script) (program : Program) (resultType : Ty)
    (env : EvalEnv) :
    Nat -> Stmt -> Eval EvalResult
  | 0, _ => failEval "statement fuel exhausted"
  | fuel + 1, statement =>
      match statement with
      | .discard value => do
          discard <| evalExpr script program env fuel value
          pure (.continued env)
      | .bind name value body => do
          let evaluated <- evalExpr script program env fuel value
          let result <- evalStmt script program resultType (env.bind name evaluated) fuel body
          pure result.leaveScope
      | .local name ty initial body => do
          let evaluated <- evalExpr script program env fuel initial
          let checked <- requireValue ty evaluated
          let result <- evalStmt script program resultType (env.bind name checked) fuel body
          pure result.leaveScope
      | .assign name value => do
          let evaluated <- evalExpr script program env fuel value
          match env.assign name evaluated with
          | none => failEval s!"assignment to undeclared variable {name}"
          | some updated => pure (.continued updated)
      | .effect value body => do
          let _ <- evalExpr script program env fuel value
          evalStmt script program resultType env fuel body
      | .return value => do
          let evaluated <- evalExpr script program env fuel value
          let checked <- requireValue resultType evaluated
          pure (.returned checked)
      | .ite condition thenBranch elseBranch => do
          let conditionValue <- evalExpr script program env fuel condition
          match conditionValue with
          | .bool true => evalStmt script program resultType env fuel thenBranch
          | .bool false => evalStmt script program resultType env fuel elseBranch
          | _ => failEval "condition is not Boolean"
      | .whileDo condition body after =>
          let rec loop (remaining : Nat) (current : EvalEnv) : Eval EvalResult :=
            match remaining with
            | 0 => failEval "loop fuel exhausted"
            | remaining + 1 => do
                let conditionValue <- evalExpr script program current fuel condition
                match conditionValue with
                | .bool true =>
                    let result <- evalStmt script program resultType current fuel body
                    match result with
                    | .continued updated => loop remaining updated
                    | .returned value => pure (.returned value)
                | .bool false => evalStmt script program resultType current fuel after
                | _ => failEval "loop condition is not Boolean"
          loop fuel env
      | .seq first second => do
          let result <- evalStmt script program resultType env fuel first
          match result with
          | .returned value => pure (.returned value)
          | .continued updated => evalStmt script program resultType updated fuel second
      | .invoke t a b x _ next => do
          let left <- evalExpr script program env fuel a
          let right <- evalExpr script program env fuel b
          match lookupFunction program t.name with
          | none => failEval s!"missing function {t.name}"
          | some fn =>
            let args := [left,right]
            let fresh : EvalEnv := .mk ((fn.params.zip args).map (fun e => (e.1.1, e.2)))
            let result <- evalStmt script program fn.result fresh fuel fn.body
            match result with
            | .continued _ => failEval s!"function {t.name} fell through"
            | .returned v =>
              let r <- evalStmt script program resultType (env.bind x v) fuel next
              pure r.leaveScope
      | .unresolved => failEval "unresolved import"

def executeWithFuel (program : Program) (entryArgs : List Value)
    (script : Script) (fuel : Nat) (calls : List StreamCall := []) :
    Prod Outcome RuntimeState :=
  let action : Eval Value := do
      match lookupFunction program program.entry with
      | none => failEval s!"entry function {program.entry} is missing"
      | some fn =>
          if fn.params.length != entryArgs.length then
            failEval s!"wrong argument count for {fn.name}"
          else
            let initial : EvalEnv :=
              { locals := (fn.params.zip entryArgs).map (fun entry => (entry.1.1, entry.2)) }
            let result <- evalStmt script program fn.result initial fuel fn.body
            match result with
            | .returned value => pure value
            | .continued _ => failEval s!"function {fn.name} fell through"
  let (result, state) := action.run { remainingCalls := calls }
  match result with
  | .ok value => (.returned value, state)
  | .error message => (.failed message, state)

private theorem expressions (script : Script) (p : Program) (fuel : Nat) :
    (forall env e, evalExpr script (lower p) env fuel e = evalExpr script p env fuel e) /\
    (forall env args, evalExprList script (lower p) env fuel args =
      evalExprList script p env fuel args) := by
  induction fuel with
  | zero =>
    constructor
    . intro _ _; rfl
    . intro _ args; cases args <;> rfl
  | succ fuel ih =>
    constructor
    . intro env e
      cases e <;> simp only [evalExpr, ih.1, ih.2]
    . intro env args
      cases args <;> simp only [evalExprList, ih.1, ih.2]

variable {p : Program}

theorem statement (checked : checkProgram p = .ok ()) (script : Script) (fuel : Nat)
    (ty : Ty) (env : EvalEnv) {s : Stmt} (ok : Resolved p s) :
    evalStmt script (lower p) ty env fuel (erase s) = Language.evalStmt script p ty env fuel s := by
  induction fuel generalizing ty env s with
  | zero => rw [evalStmt.eq_1, Language.evalStmt.eq_1]
  | succ fuel ih =>
    have expr := (expressions script p fuel).1
    cases s <;> simp only [Resolved] at ok
    case invoke t a b x f k =>
      have found := lookup p t.name
      rw [ok.1] at found
      have sub : Resolved p f := resolved checked ok.1
      simp only [erase, evalStmt, Language.evalStmt, expr, found, Option.map, lowerFunction,
        ih .i32 _ sub, ih ty _ ok.2]
      cases t with
      | mk name first second => cases second <;> rfl
    case whileDo cond body after =>
      rw [erase, evalStmt.eq_9, Language.evalStmt.eq_9]
      suffices all : forall n e, evalStmt.loop script (lower p) ty fuel cond (erase body) (erase after) n e =
          Language.evalStmt.loop script p ty fuel cond body after n e from all fuel env
      intro n
      induction n with
      | zero => intro e; rw [evalStmt.loop.eq_1, Language.evalStmt.loop.eq_1]
      | succ n more =>
        intro e
        simp only [evalStmt.loop, Language.evalStmt.loop, expr, ih ty _ ok.1, ih ty _ ok.2, more]
        rfl
    case ite =>
      simp only [erase, evalStmt, Language.evalStmt, expr, ih ty _ ok.1, ih ty _ ok.2]
      rfl
    case seq =>
      simp only [erase, evalStmt, Language.evalStmt, ih ty _ ok.1, ih ty _ ok.2]
      rfl
    all_goals simp only [erase, evalStmt, Language.evalStmt, expr] <;> try rfl
    all_goals simp only [ih ty _ ok]

theorem execution (checked : checkProgram p = .ok ()) (args : List Value) (script : Script)
    (fuel : Nat) (calls : List StreamCall) :
    executeWithFuel (lower p) args script fuel calls =
      Language.executeWithFuel p args script fuel calls := by
  unfold executeWithFuel Language.executeWithFuel
  have entry := lookup p p.entry
  cases h : lookupFunction p p.entry with
  | none =>
    simp only [show (lower p).entry = p.entry from rfl, entry, h, Option.map]
    rfl
  | some f =>
    rw [h] at entry
    have step := fun env => statement checked script fuel f.result env (resolved checked h)
    simp only [show (lower p).entry = p.entry from rfl, entry, Option.map, lowerFunction, step]
    rfl

/-- The existing emitter gives precisely the same result when given
the erased table after source validation, including generation errors. -/
theorem compilation (p : Program) :
    compileProgram p = (do
      validate p
      return moduleHeader ++ (<- definitions (lower p).functions)) := by
  simp only [compileProgram, lower, definitionsLower]

end Gnosis.Compiler.Dispatch
