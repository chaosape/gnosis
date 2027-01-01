import Verifier.FiniteService

/-! A local expression may inspect its own bindings and perform nested
requests. The checker never guesses an untracked caller value. -/
namespace Gnosis.Verifier.Stream.Statement.Finite
open Gnosis.Language Gnosis.Libraries

variable {S : Type} {d : Table S} {step : S -> StreamCall -> S -> Prop}
  {env : EvalEnv} {p : Program} {s : S}

def extend (env tail : EvalEnv) : EvalEnv := .mk (env.locals ++ tail.locals)

theorem lookup {x : String} {v : Value} (tail : EvalEnv) (h : env.lookup? x = some v) :
    (extend env tail).lookup? x = some v := by
  simp only [extend, EvalEnv.lookup?, List.find?_append] at *
  cases hit : env.locals.find? (fun entry => entry.1 == x) <;> rw [hit] at h
  . cases h
  . exact h

private def applyOp (m : Eval Value) (q : Value -> Bool) :=
  match m.run {} with
  | (.ok v,_) => q v
  | _ => false

private theorem unary {op : UnOp} {a : Value} {q : Value -> Bool}
    (h : applyOp (evalUnary op a) q = true) :
    exists v, evalUnary op a = pure v /\ q v = true := by
  cases op <;> cases a <;> first | contradiction | exact .intro _ (.intro rfl h)

private theorem binary {op : BinOp} {x y : Value} {q : Value -> Bool}
    (h : applyOp (evalBinary op x y) q = true) :
    exists v, evalBinary op x y = pure v /\ q v = true := by
  cases op <;> cases x <;> cases y <;> first | contradiction | exact .intro _ (.intro rfl h)

abbrev Test (S A : Type) := A -> S -> Bool
def pass {A : Type} (q : Test S A) (a : A) (s : S) := q a s = true
def allowed (d : Table S) (s : S) := d.allowed s = true

mutual
def expr (d : Table S) (env : EvalEnv) (s : S) (e : Expr) (q : Test S Value) : Bool :=
  match e with
  | .var x => (env.lookup? x).any (fun v => q v s)
  | .unit => q .unit s
  | .boolLit b => q (.bool b) s
  | .i32Lit x => q (.i32 x) s
  | .i64Lit x => q (.i64 x) s
  | .u32Lit x => q (.u32 x) s
  | .null => q (.ptr Ptr.null) s
  | .unary op a => expr d env s a fun x u => applyOp (evalUnary op x) (fun v => q v u)
  | .binary op a b => expr d env s a fun x u =>
    expr d env u b fun y t => applyOp (evalBinary op x y) (fun v => q v t)
  | .stream op es => args d env s es fun vs u => d.request u op vs q
  | .builtin .. => false

def args (d : Table S) (env : EvalEnv) (s : S) (es : List Expr) (q : Test S (List Value)) : Bool :=
  match es with
  | [] => q [] s
  | e :: rest => expr d env s e fun v t => args d env t rest fun vs u => q (v::vs) u
end

mutual
theorem expr_safe (service : Covers d.moves step) (tail : EvalEnv) {s : S}
    {e : Expr} {q : Test S Value} (before : allowed d s) (ok : expr d env s e q = true) :
    SafeExpr step (allowed d) p (extend env tail) s e (pass q) := by
  cases e <;> rw [expr] at ok
  case var x =>
    cases found : env.lookup? x with
    | none => simp [found] at ok
    | some v =>
      rw [found] at ok
      exact .value (v := v) before (by intro n; rw [evalExpr, lookup tail found]) ok
  case unary op a =>
    exact .unary (expr_safe service tail before ok) (fun _ _ _ hit => unary hit)
  case binary op a b =>
    refine .binary (right := fun x _ => pass (fun y t =>
      applyOp (evalBinary op x y) (fun v => q v t))) (expr_safe service tail before ok) ?_ ?_
    . exact fun _ _ hu got => expr_safe service tail hu got
    . exact fun _ _ _ _ _ _ _ got => binary got
  case stream op es =>
    apply SafeExpr.stream (args_safe service tail before ok)
    . exact fun _ _ _ got => (request_safe service got).1
    . intro vs t v u _ got hit
      exact .intro (service.typed hit) ((request_safe service got).2 v u hit)
  case builtin => contradiction
  all_goals exact .value before (fun _ => rfl) ok

theorem args_safe (service : Covers d.moves step) (tail : EvalEnv) {s : S}
    {es : List Expr} {q : Test S (List Value)} (before : allowed d s)
    (ok : args d env s es q = true) :
    SafeArgs step (allowed d) p (extend env tail) s es (pass q) := by
  cases es <;> rw [args] at ok
  . exact .nil before ok
  . refine .cons (expr_safe service tail before ok) ?_
    intro v t hu got
    exact args_safe (q := fun vs u => q (v::vs) u) service tail hu got
end

end Gnosis.Verifier.Stream.Statement.Finite
